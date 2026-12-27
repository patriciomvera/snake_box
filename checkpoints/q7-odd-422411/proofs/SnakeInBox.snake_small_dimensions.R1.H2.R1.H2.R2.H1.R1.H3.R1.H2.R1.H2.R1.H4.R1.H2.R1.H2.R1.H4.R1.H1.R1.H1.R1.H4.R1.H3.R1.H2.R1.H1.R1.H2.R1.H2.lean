import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119857237147676) (lf 141838208024582) (lf 141838208024582)) (lf 1417385) (lf 5436416071) (lf 132506990739664)) (node (node (lf 87420906365067) (lf 136354877866086) (lf 87420906365067) (lf 87420906365067)) (lf 1360147563826987022) (lf 7583965257) (lf 139104597278908)) (node (lf 30238650327047) (lf 1499191) (lf 14430052505) (lf 3309875)) (node (lf 120409073868947) (lf 68723570860061) (lf 1982691) (lf 3342697))) (node (node (node (lf 11208351879) (lf 136350046027806) (lf 11208351879) (lf 11208351879)) (lf 126455112851590) (lf 50033081278475) (lf 133605898215603)) (node (lf 114908697059469) (lf 106114751766673) (lf 50033618231379) (lf 1056833)) (node (lf 118208171532423) (lf 35737953558553) (lf 120410684874907) (lf 3473729)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 62129454243881) (lf 3375481))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 15906480331) (lf 139104664576213)) (node (lf 3422724115) (lf 63225878470707) (lf 981902380739747986) (lf 3178773)) (node (lf 10268893321) (lf 136901614280857) (lf 8389369885) (lf 3457359)) (node (lf 10805829775) (lf 35737953509409) (lf 1080992019110232232) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 126457662455886) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 100949364644900102929432590) (lf 16712114361)) (node (lf 86321931657363) (lf 3825639475) (lf 1745045) (lf 3195173)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 778271) (lf 3244381)) (node (lf 2214830097) (lf 56630687948871) (lf 7449927759) (lf 100065759117336)))) (node (node (node (node (lf 9799024774) (lf 136349911810076) (lf 9799024774) (lf 9799024774)) (lf 1368103) (lf 7047028745) (lf 1085497268139327664)) (node (node (lf 113810124972175) (lf 2031736) (lf 113810124972175) (lf 113810124972175)) (lf 4362477613) (lf 132505178595533) (lf 1056879)) (node (lf 84023517438318590189256710) (lf 1396146674501828646) (lf 136353804878024) (lf 3473719)) (node (lf 8043618172539944263818) (lf 68723839311917) (lf 61029808365639) (lf 3375473))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 113813212455051) (lf 133605831098546)) (node (lf 97316510998665) (lf 132504104607913) (lf 63227757748243) (lf 3219847)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 120960977551514) (lf 3178821)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 13282160193960348811304) (lf 3539321))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 3959775243) (lf 14027432077) (lf 139104664330421)) (node (lf 3422773267) (lf 11289920815357093109778) (lf 1744981) (lf 3375385)) (node (lf 12416393365) (lf 136901614182553) (lf 139103053766861) (lf 3342673)) (node (lf 720663361889681550) (lf 11806492703664302850080) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 918828891648401546) (lf 136353267253326) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 114363102478534) (lf 68727329235005)) (node (lf 117108525703317) (lf 7852204085) (lf 1540282755446358086) (lf 3326245)) (node (lf 50031738707979) (lf 103916399648923) (lf 6376054863) (lf 3408225)) (node (lf 4362346513) (lf 118211393167559) (lf 62129856913489) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 105563719991326) (lf 1543626759) (lf 1543626759)) (lf 3691307015) (lf 13490512009) (lf 63228563054643)) (node (node (lf 927820697673220230) (lf 138554572243056) (lf 927820697673220230) (lf 927820697673220230)) (lf 4362477585) (lf 132505178595473) (lf 8658067577)) (node (lf 118207768879251) (lf 12416639155) (lf 51133398278219) (lf 3391803)) (node (lf 51129237069845) (lf 103916399665309) (lf 128108608643271) (lf 3539313))) (node (node (node (lf 92919001325703) (lf 1490998) (lf 92919001325703) (lf 92919001325703)) (lf 7046766601) (lf 119860459298954) (lf 66528306159669)) (node (lf 6493974569610265067656) (lf 1080969475564863656) (lf 133605092925651) (lf 3293443)) (node (lf 7896026205551422750854) (lf 66524816023577) (lf 6241869901) (lf 3293509)) (node (lf 18144022421519) (lf 1532087) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 13624369291) (lf 119859653066816) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 8707854109071898132620) (lf 1135043461982617780)) (node (lf 10403111059) (lf 133602945163411) (lf 6241820693) (lf 3244315)) (node (lf 1269787) (lf 1531963) (lf 139103053652125) (lf 3359063)) (node (lf 2214846493) (lf 178126521466952) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 43432789811215) (lf 126458467762266) (lf 43432789811215) (lf 43432789811215)) (lf 3288653839) (lf 113813011087502) (lf 14020102025498824769596)) (node (lf 17044108140563) (lf 12685058227) (lf 14430134471) (lf 3244331)) (node (lf 120407194837147) (lf 35738222026805) (lf 1585337443887579216) (lf 3539297)) (node (lf 88521223381137) (lf 127008023109831) (lf 62129722499121) (lf 131951596797976)))) (node (node (node (node (lf 4764917767) (lf 126454441230366) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1646729) (lf 1666395090623021106)) (node (lf 44532435656719) (lf 62126769446957) (lf 1080978823360118928) (lf 1056889)) (node (lf 118207768879239) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3350935)) (node (lf 103914654638221) (lf 106115557138589) (lf 127558852591782) (lf 3277173))) (node (node (node (lf 1138699) (lf 105565599039546) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 6241787981) (lf 13724936103172250435636)) (node (lf 7674638256168252850312) (lf 32439284441139) (lf 133605361377491) (lf 3482023)) (node (lf 84122774184073) (lf 136901614297257) (lf 8389369941) (lf 3342663)) (node (lf 10551960966121102950414) (lf 1581121) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 95117487743115) (lf 133053792796736) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 61028331806791) (lf 1693423836756607032)) (node (lf 14161240211) (lf 1089971177462849682) (lf 16443416787) (lf 3473695)) (node (lf 50029859676187) (lf 32439015923739) (lf 1135028616763637916) (lf 3539287)) (node (lf 2214846481) (lf 14228750536) (lf 138554371571884) (lf 136349106503696))) (node (node (node (lf 5301723147) (lf 138553095848026) (lf 5301723147) (lf 5301723147)) (lf 7449436199) (lf 7583965263) (lf 139104664395965)) (node (lf 47832447000599) (lf 16443187381) (lf 118211594469526) (lf 3522863)) (node (lf 120407060603019) (lf 33539064504349) (lf 1859683) (lf 3457383)) (node (lf 864779649745649816) (lf 963883583378350214) (lf 111225898279995991730552880) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 7047028807) (lf 132506990739632)) (node (node (lf 113809185431691) (lf 138553901154406) (lf 113809185431691) (lf 113809185431691)) (lf 1360147563826954254) (lf 5436416017) (lf 139104060407996)) (node (lf 47830836371463) (lf 31339772796967) (lf 16711868569) (lf 3359031)) (node (lf 120409073868939) (lf 35738221977629) (lf 1892455) (lf 3244397))) (node (node (node (lf 13355835527) (lf 138549069316126) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1486230763086635018) (lf 134156727894226)) (node (lf 97316511015049) (lf 132504104607917) (lf 63227757764691) (lf 3162371)) (node (lf 118209782210711) (lf 66524816023607) (lf 120960977617098) (lf 3506497)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 5033385995) (lf 1523770) (lf 5033385995) (lf 5033385995)) (lf 15637749897) (lf 13758980237) (lf 139104664576181)) (node (lf 1812127763) (lf 63225610002451) (lf 1089988771796639890) (lf 3277077)) (node (lf 12416393367) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3490127)) (node (lf 87421577519247) (lf 11806492703664571351088) (lf 1117020816129196200) (lf 83572547584016))) (node (node (node (lf 112710479126669) (lf 1687630) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 100949364644899552838074382) (lf 16712016057)) (node (lf 99516339626131) (lf 4094074931) (lf 16443482325) (lf 3227941)) (node (lf 50029859659787) (lf 12685107379) (lf 6376087639) (lf 3342685)) (node (lf 4362346525) (lf 12027664488512367419398) (lf 909415) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 3691323431) (lf 14027399367) (lf 1990771)) (node (node (lf 113810124955787) (lf 2064508) (lf 113810124955787) (lf 113810124955787)) (lf 7583703085) (lf 114912858316945) (lf 1056863)) (node (lf 84023517546404981246148614) (lf 1396146674501828630) (lf 117661972889752) (lf 3506487)) (node (lf 8043618171440365453450) (lf 68723839311901) (lf 13208364209916567371814) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 120410282221707) (lf 2007157)) (node (lf 114910844559501) (lf 132503030800529) (lf 12470512451469814947858) (lf 3227907)) (node (lf 7896026205551489900690) (lf 66524816023605) (lf 120410617757850) (lf 3195205)) (node (lf 8117414157133615890572) (lf 1581243) (lf 13282196222757367775272) (lf 3187075))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 1342104577746755594) (lf 15906611405) (lf 1135043461982863572)) (node (lf 5570256915) (lf 133602945179827) (lf 6241820755) (lf 3424537)) (node (lf 10805780617) (lf 7084382990303170461848) (lf 121510733389981) (lf 3162451)) (node (lf 1318945) (lf 869298094524989600) (lf 68727060930605) (lf 102264245534736))) (node (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (lf 3288686631) (lf 936862535504150670) (lf 68726792364093)) (node (lf 954862087250813074) (lf 4094074901) (lf 1540282755446358038) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 12550824091) (lf 6376054815) (lf 3440993)) (node (lf 88521357631641) (lf 127007486189767) (lf 62129856913457) (lf 119856968712216)))) (node (node (node (node (lf 2617368583) (lf 113260301500446) (lf 2617368583) (lf 2617368583)) (lf 6912663591) (lf 1712329) (lf 1666395641519816786)) (node (node (lf 927828394321764490) (lf 136355683172466) (lf 927828394321764490) (lf 927828394321764490)) (lf 7583834161) (lf 132505178579089) (lf 1056893)) (node (lf 87421443301511) (lf 12416639143) (lf 12765570287955625001034) (lf 3440955)) (node (lf 51131384569877) (lf 139100906021045) (lf 128108608643239) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 11879653543) (lf 1679437) (lf 68727597867093)) (node (lf 7674566190327676371080) (lf 1080969475564863632) (lf 118211795902611) (lf 3326211)) (node (lf 1253401) (lf 101717107974297) (lf 8389369947) (lf 3342661)) (node (lf 17044242358287) (lf 1532063) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 13624500363) (lf 126456722931776) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 1695823) (lf 2039929)) (node (lf 12013723795) (lf 133603213598867) (lf 7852433429) (lf 3359007)) (node (lf 17044376608787) (lf 33539064487979) (lf 1135028616763703500) (lf 3408215)) (node (lf 35736342749209) (lf 1679561) (lf 132507057627309) (lf 126453501706256))) (node (node (node (lf 5301739535) (lf 1785946) (lf 5301739535) (lf 5301739535)) (lf 7449485351) (lf 1712209) (lf 14020102025498287898684)) (node (lf 17044108140551) (lf 12148170901) (lf 14430134423) (lf 3309867)) (node (lf 102814874558611) (lf 35738222026797) (lf 1585337443887579168) (lf 3162467)) (node (lf 106113677893785) (lf 118211393151111) (lf 62129454063665) (lf 136349643374616)))) (node (node (node (node (lf 9597689991) (lf 1294366) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 15638012041) (lf 134706483716307)) (node (lf 44533509529617) (lf 35737416572945) (lf 1080978823360086160) (lf 8658034753)) (node (lf 118209782161559) (lf 1515577) (lf 121510733439179) (lf 3375425)) (node (lf 103914386137229) (lf 139101174472885) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 1812062219) (lf 113262180548666) (lf 1812062219) (lf 1812062219)) (lf 11879653513) (lf 7315628109) (lf 139104933028083)) (node (lf 7674638256168252833928) (lf 63225610018867) (lf 120410953375891) (lf 3514795)) (node (lf 101715094462613) (lf 136901614297241) (lf 6241820701) (lf 3293515)) (node (lf 10551960965571011592206) (lf 35738222010417) (lf 136905372803241) (lf 3441023))) (node (node (node (lf 112709673787531) (lf 136352327729216) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 44535523106831) (lf 1693423836756508728)) (node (lf 14161436819) (lf 1089973376486105234) (lf 14295916693) (lf 3490079)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 778331) (lf 3359067)) (node (lf 4362346527) (lf 1630279) (lf 7584211047) (lf 138548129792016))) (node (node (node (lf 2080497671) (lf 1884262) (lf 2080497671) (lf 2080497671)) (lf 7449436175) (lf 5436465169) (lf 139104127525053)) (node (lf 30238650327059) (lf 12685058197) (lf 16711868629) (lf 3244337)) (node (lf 120409073885339) (lf 68723570860085) (lf 23757373539) (lf 3539303)) (node (lf 864779649745617040) (lf 1035941177416278150) (lf 132507057856721) (lf 102265050841116))))) (node (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 7047094345) (lf 132506990543024)) (node (node (lf 87420906365063) (lf 1966192) (lf 87420906365063) (lf 87420906365063)) (lf 1360147563424301070) (lf 7583965201) (lf 1139544861982818492)) (node (lf 47832447049751) (lf 31339772796951) (lf 16711852185) (lf 3408183)) (node (lf 6862900449933387776138) (lf 68723839311925) (lf 61029942616103) (lf 3309933))) (node (node (node (lf 11208417415) (lf 102266795671606) (lf 11208417415) (lf 11208417415)) (lf 3825541159) (lf 1486237360156401674) (lf 134156727894194)) (node (lf 114908697059465) (lf 132503030833297) (lf 63228026216531) (lf 3187075)) (node (lf 118209782145159) (lf 66524279136297) (lf 990912328639266970) (lf 3522881)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 14832771277) (lf 139104933028053)) (node (lf 3422740499) (lf 63225878437907) (lf 1089990970819895442) (lf 3211543)) (node (lf 101715094446217) (lf 136902151184553) (lf 139103053766869) (lf 3539279)) (node (lf 10671579287) (lf 11806492703664571351072) (lf 1117024664621220008) (lf 85771570872336))) (node (node (node (lf 112711552868493) (lf 131955220676686) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 114912858300615) (lf 136905574121656)) (node (lf 117108525670547) (lf 7852171315) (lf 14832803989) (lf 3260709)) (node (lf 50031738740763) (lf 12685107371) (lf 6376087631) (lf 3318163)) (node (lf 2214797329) (lf 12027736546106405347334) (lf 909391) (lf 105563317338136)))) (node (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (lf 6912548903) (lf 1646791) (lf 64329148555315)) (node (node (lf 113810124955783) (lf 133057014022256) (lf 113810124955783) (lf 113810124955783)) (lf 4362477609) (lf 132505178595529) (lf 909407)) (node (lf 87421443301523) (lf 1396146674501730326) (lf 136353670561944) (lf 3522871)) (node (lf 8043618172539877081226) (lf 106115557187741) (lf 13208364209916567142438) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 119858981978166) (lf 84122371432583) (lf 84122371432583)) (lf 7046832169) (lf 120410416439435) (lf 68727597867123)) (node (lf 114910844559497) (lf 132504104607889) (lf 12470512453668838203410) (lf 3260675)) (node (lf 7896026202252887867526) (lf 35737953443865) (lf 1810525) (lf 3227973)) (node (lf 1302559) (lf 1581239) (lf 13282196226605859799080) (lf 3219847))) (node (node (node (lf 11476787339) (lf 113262583201856) (lf 11476787339) (lf 11476787339)) (lf 12483657899) (lf 14832738445) (lf 1135043461982863540)) (node (lf 10403094675) (lf 133603213615283) (lf 7852433491) (lf 3490073)) (node (lf 12416393353) (lf 9150449853405433594024) (lf 139103053766813) (lf 3277139)) (node (lf 18144022470673) (lf 630857) (lf 1639371844329504812) (lf 105562780467216))) (node (node (node (lf 17043571204107) (lf 119861129461846) (lf 17043571204107) (lf 17043571204107)) (lf 3288686607) (lf 114363102478478) (lf 14020102025498824900700)) (node (lf 954862087519248530) (lf 7852236853) (lf 1540282755446259734) (lf 3309863)) (node (lf 87421711769747) (lf 846779546229620890) (lf 6375989279) (lf 3490145)) (node (lf 88521357631633) (lf 113812943986823) (lf 62129856716849) (lf 126454038577176)))) (node (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (lf 6912532487) (lf 15638077641) (lf 1666395641519816754)) (node (node (lf 927828394321764486) (lf 138554706460786) (lf 927828394321764486) (lf 927828394321764486)) (lf 7583703057) (lf 132505178546321) (lf 8658067521)) (node (lf 118208171548823) (lf 12282388631) (lf 12765570287955625000986) (lf 3506491)) (node (lf 103914386186389) (lf 139100906021037) (lf 127558852821190) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 12416524455) (lf 5436448843) (lf 68727597867061)) (node (lf 7674638247921714299016) (lf 1080969475564830864) (lf 133605361361107) (lf 3350935)) (node (lf 10330428900450345598996) (lf 136901614297269) (lf 6241869853) (lf 3162439)) (node (lf 10551960966121102983190) (lf 1499295) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 7453250302387237781643) (lf 1572928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094009387) (lf 44535523139655) (lf 1693423836756607080)) (node (lf 14161207443) (lf 837769598330101906) (lf 1745107) (lf 3408159)) (node (lf 17044376608779) (lf 33539064487963) (lf 995415378645057692) (lf 3424599)) (node (lf 2214846489) (lf 1745097) (lf 138554573168812) (lf 1179664))) (node (node (node (lf 2080497675) (lf 131956025983066) (lf 2080497675) (lf 2080497675)) (lf 7449485327) (lf 5436465229) (lf 139104664527069)) (node (lf 30238650343447) (lf 16443154611) (lf 14430036119) (lf 3359023)) (node (lf 120407060603027) (lf 35738222026781) (lf 12987084340327048937504) (lf 3309923)) (node (lf 106113677893777) (lf 127007486173319) (lf 111225898279995991999184944) (lf 138548666662936)))) (node (node (node (node (lf 13355786375) (lf 131951999451166) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 1663051) (lf 134706483716275)) (node (lf 79724190736521) (lf 62126769446953) (lf 1080978823225868432) (lf 1056881)) (node (lf 118208171532435) (lf 35737953558581) (lf 121510733439131) (lf 3408193)) (node (lf 121508719730837) (lf 106115557073053) (lf 1908841) (lf 3342709))) (node (node (node (lf 2885804043) (lf 117660227125306) (lf 2885804043) (lf 2885804043)) (lf 15637815465) (lf 14027432139) (lf 136905641320661)) (node (lf 1204243) (lf 63225878454323) (lf 133605092909203) (lf 3547567)) (node (lf 10268893333) (lf 106115288703129) (lf 8389369933) (lf 3342667)) (node (lf 88521357615255) (lf 35738222010401) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 95118293049483) (lf 138551351017536) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 100949364644900102929465414) (lf 16712114409)) (node (lf 7748434236364146507923) (lf 1089973376620322962) (lf 1810645) (lf 3522847)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 778327) (lf 3391835)) (node (lf 2214830105) (lf 47834058006599) (lf 7584211023) (lf 85772107743256))) (node (node (node (lf 5301723143) (lf 131956831289446) (lf 5301723143) (lf 5301723143)) (lf 7449403407) (lf 7583965261) (lf 139104597410012)) (node (lf 47830836371475) (lf 16443220149) (lf 14430150809) (lf 3162419)) (node (lf 120407194820755) (lf 33539064438813) (lf 23757471843) (lf 3211625)) (node (lf 368681) (lf 1035945575462789254) (lf 132507057856689) (lf 105563585773596))))) (node (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (lf 12081004712) (lf 5436416009) (lf 132506722107568)) (node (node (lf 113809185431687) (lf 1982578) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 101553901283135817486237712) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 31339772698647) (lf 16711753881) (lf 3424567)) (node (lf 8043618172539944263826) (lf 35738221912093) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 13355901063) (lf 105565330604086) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 120410416455883) (lf 134156727763122)) (node (lf 97317584773263) (lf 106114751733905) (lf 50033618214931) (lf 3195139)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 120960977617050) (lf 3547567)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 3959791659) (lf 15906513101) (lf 139104933028021)) (node (lf 5570224147) (lf 11289920813158069854226) (lf 1089990970954113170) (lf 3277079)) (node (lf 10268876937) (lf 136902151184537) (lf 121510733455517) (lf 3211601)) (node (lf 10671546511) (lf 11806492703664571285536) (lf 1941613) (lf 86871082516496))) (node (node (node (lf 112711552966797) (lf 133054732320846) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 113813078204559) (lf 2072701)) (node (lf 99516339658901) (lf 4094107701) (lf 1761367) (lf 3309861)) (node (lf 50031738707987) (lf 12685107355) (lf 6376087583) (lf 3375457)) (node (lf 4362346521) (lf 12027736550504451858438) (lf 1974385) (lf 113259898847256)))) (node (node (node (node (lf 2617319431) (lf 102265185058846) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 15638012103) (lf 64329148424243)) (node (node (lf 711647915559436422) (lf 136355548954736) (lf 711647915559436422) (lf 711647915559436422)) (lf 7583703081) (lf 114912858284177) (lf 210015311741022)) (node (lf 100615582834835) (lf 1396146124410372118) (lf 1794139) (lf 3359035)) (node (lf 1286173) (lf 139101174472891) (lf 13208364209366475784230) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 126456051843126) (lf 92918464454791) (lf 92918464454791)) (lf 7046897705) (lf 113263389532298) (lf 66528306159701)) (node (lf 114910844690577) (lf 864788446778294416) (lf 120410953392339) (lf 3285391)) (node (lf 7896026205551489900678) (lf 66524816023593) (lf 6241869909) (lf 3260741)) (node (lf 18144022454287) (lf 1581215) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 13624270987) (lf 117660629778496) (lf 13624270987) (lf 13624270987)) (lf 12483649674) (lf 15906480269) (lf 1117027414004367540)) (node (lf 14161191059) (lf 133603213631667) (lf 7852499029) (lf 3522841)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 139103053717661) (lf 3293523)) (node (lf 35736342749213) (lf 696393) (lf 139104396091597) (lf 113259361976336))) (node (node (node (lf 2080514063) (lf 1753174) (lf 2080514063) (lf 2080514063)) (lf 7449485355) (lf 114363102445710) (lf 14020102025498824900668)) (node (lf 1237015) (lf 12416622771) (lf 12617996332616565440534) (lf 3162411)) (node (lf 87421711769739) (lf 1548349) (lf 6241787937) (lf 3514795)) (node (lf 88521357598865) (lf 127008023060679) (lf 62129722695729) (lf 1245208)))) (node (node (node (node (lf 2617434119) (lf 119857371365406) (lf 2617434119) (lf 2617434119)) (lf 10847144912192706764806) (lf 1908937) (lf 1666395641519685682)) (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 941365585509941392) (lf 8658034801)) (node (lf 100615582834823) (lf 12282290327) (lf 12765570287955624935450) (lf 3522875)) (node (lf 103914386186381) (lf 139100906021021) (lf 127558852821158) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 138550679928886) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 6241755211) (lf 13724936101522781667380)) (node (lf 7674638256168252850316) (lf 1466419) (lf 120410819158163) (lf 3449251)) (node (lf 10330428900450345598984) (lf 101717107875993) (lf 68725718605853) (lf 3211591)) (node (lf 10551960966121102983182) (lf 105565600006302) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 131954281152576) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 44535523139599) (lf 13872528070710125199416)) (node (lf 12013756563) (lf 1089973376620331187) (lf 14832804051) (lf 3440927)) (node (lf 32437673631771) (lf 33539064422427) (lf 1135028616763703452) (lf 3490135)) (node (lf 35736342749201) (lf 1745101) (lf 131957301805228) (lf 131951059927056))) (node (node (node (lf 43432789794827) (lf 136354072559706) (lf 43432789794827) (lf 43432789794827)) (lf 2886000655) (lf 5436465225) (lf 139104664527037)) (node (lf 47830836387863) (lf 12685090997) (lf 118211661586583) (lf 3457327)) (node (lf 102814874558603) (lf 68723839311931) (lf 1585337443887480864) (lf 3424615)) (node (lf 106113677861009) (lf 127008023044231) (lf 111225898279995991998988336) (lf 86871887822876)))) (node (node (node (node (lf 10134610055) (lf 133051511095326) (lf 10134610055) (lf 10134610055)) (lf 100066833784966) (lf 50033081294923) (lf 134706483585203)) (node (lf 97316511015053) (lf 91882494649641645356941328) (lf 1728595) (lf 8657969217)) (node (lf 118209782145171) (lf 35737953558569) (lf 121510733373595) (lf 3440961)) (node (lf 121508719730829) (lf 139101174472877) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 5033287691) (lf 119859250413626) (lf 5033287691) (lf 5033287691)) (lf 12416524425) (lf 14832738507) (lf 136905641320629)) (node (lf 1812111379) (lf 32439284424723) (lf 133605361344659) (lf 3383707)) (node (lf 101715094462601) (lf 136902151184565) (lf 6241755165) (lf 3359055)) (node (lf 10805829783) (lf 35738221944865) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 112710479093899) (lf 119860592590926) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 100949364644900102929465358) (lf 136905641238713)) (node (lf 10182981059645553156114) (lf 1482805) (lf 2007253) (lf 3178789)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 778319) (lf 3490139)) (node (lf 35736342732817) (lf 56630687899719) (lf 925807) (lf 86871619387416))) (node (node (node (lf 5301854223) (lf 133056342933606) (lf 5301854223) (lf 5301854223)) (lf 1360147563826987046) (lf 5436448785) (lf 139104597409980)) (node (lf 47832446984211) (lf 9002857885867424759956) (lf 16711868617) (lf 3277107)) (node (lf 120407194820747) (lf 68723570860077) (lf 1884387) (lf 3309929)) (node (lf 160532187676712) (lf 1646665) (lf 132506789224625) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226614a82930f99 0x226e2ed85dd10c1 0x11b244ec41307b1 0x21f244fc4710816) (w 0x1b4a450c5e30bbe 0x228e38d86d38f6e 0x6d2452c7b70e35 0x1af439248a782ca)) (q (w 0xf2435d87228e4b 0x1e943d148a98db6 0x195c456c71f1157 0x104c28648af8792) (w 0x22ce28083d89163 0x1daa37ac7b70de9 0x15dc3d1c7a30f4a 0x15842bb48b58cb2))) (q (q (w 0x167c32a48b783b6 0x22ee36987669173 0x22f635f87b50d1d 0x1d9a45fc7b70f41) (w 0x1edc3da48c18f6e 0x231634787671187 0x1edc38748c78aee 0x207424287c68e1f)) (q (w 0x232e35c87789193 0x1c0a461c8c30f41 0x10542e248bf917e 0x233e11b85c4919b) (w 0x11bc44ec43d1139 0x122c24783d891a3 0x235621483d891a7 0x1b7246bc0510011)))) (q (q (q (w 0x84c13f48d98d7a 0x237614983c891b7 0x1f0246fc7bf0d1d 0x1b7636e868f0d7a) (w 0x11ba470c375100d 0x7942bb48e387b6 0x5940db48e5890a 0x11c2474c1db11cf)) (q (w 0x1d9c2bb48d191a2 0x23b6169800891d7 0x23be43683f110e1 0x1b7c37ec7ab0df9) (w 0xc22478c1ff058e 0xddc1e148f38646 0x181c223860291eb 0x75407a81b891ef))) (q (q (w 0x23ee17782d491f3 0x7fa47ec70f0e35 0x227247fc6af0dca 0x18ec313490189aa) (w 0xf1c45181b89207 0x1abc39783d0920b 0x241e19e82068e5f 0x24263d887b30ed1)) (q (w 0x53a35fc6bf0f5d 0x1dbc3b64337866e 0x15d4486c7231217 0x1d063c68740921f) (w 0x81a3a1c76f0e85 0x1adc38349118736 0x15d2383c30d0d6f 0x1ecc38e49139176))))) (q (q (q (q (w 0x1edc3ad471d8f62 0x1c4248ac7670eb7 0x245e36a87118f66 0x24660b6816f0011) (w 0x1ba41e886b50e65 0x24761f884689237 0x1a3a48fc4bb0011 0xd0c48347bb8f76)) (q (w 0x15242138528920f 0x22ce27e88b29243 0x22491c6b90ded 0x1c0c349258116) (w 0x5fc00441878312 0x1edc381418982fa 0x249e45f830c8e07 0x1c6a494c8ad0cb1))) (q (q (w 0x24b6186892b8e06 0x1c2a497c2b706b9 0x1b6c18689318d76 0x1d563d287549267) (w 0x24de27689358dae 0x1e843a8c7b70ea1 0x24ee35b86d69273 0x24f636d8931061d)) (q (w 0x1ef249fc0d10261 0x1bde34786f70f1a 0x1af437c478d8506 0x25062a483d88df3) (w 0x1ec24a1c7510ecd 0x1aec36d49458f66 0x1aec3b685748db7 0xb2435786fe8d77)))) (q (q (q (w 0x1ca41e846af8dca 0x177c2f185a88dcb 0x7fc35a86e88dff 0x1ba606a85268d6b) (w 0x1aa635486e103fd 0x22370c90d078d 0x18ec3124947885a 0x1d9c3db873e9293)) (q (w 0x252e3d9875c8e7f 0x1a7c42d494d8ea6 0x1d0436c494f8d2e 0x1a8434c885a8db3) (w 0x13940ce80ec92a3 0x13c04740ed85f6 0x148a047c46f08d2 0xdd4405419d885a))) (q (q (w 0x22943da495386ee 0x200a452c68f078e 0x222a4aac84106ea 0x21324abc8050716) (w 0x22a40dc49598bca 0x256e2b0881a9153 0x25762a883a50351 0x257e11982370c0d)) (q (w 0x200a4b0c5db1109 0x258e420881902ae 0x6e23dfc76f0f7d 0x1a6444746dd8dba) (w 0x105c30349658d3a 0x10f424e49678826 0x25a623784710826 0x22124b5c6b90f15)))))) (q (q (q (q (q (w 0xfd4237496d8bbe 0x804102834e92df 0x25c614883c8869f 0x1e4a3cbc7a50f2d) (w 0x111c2ec47b78f6e 0x25d6303860312e7 0x21ba4bbc5c30c0d 0x8e415749798aba)) (q (w 0x25f625783d892f7 0x249235fc6bf0f25 0x24964ad8793811a 0x218a4bfc7a10cb5) (w 0x47400449818abe 0x11cc23749838242 0xf1447e835c930b 0x26263d586a2930f))) (q (q (w 0x262e0ff80010dbe 0x1e524c6c62f0cb1 0xc8c42a47958f66 0x24c8c889131f) (w 0xff2351c6a50d46 0x9c23746a58816 0xc3445f865a9327 0x11c4352846c932b)) (q (w 0xc8419187f28d4b 0x265e47e835e8fe7 0x20a24ccc55f10cd 0x157c434499b8abe) (w 0x267e2ad8872933b 0x1c5a4d0c48d07b1 0xc9c32c46bd8d7a 0x268e109858e8e2f)))) (q (q (q (w 0xf22384c6b90e11 0x1ae439049a58646 0x1a2c1ba89868d73 0x1ae635c878a8e43) (w 0x1e2e315836f0d01 0x2042390c2c10e41 0x15144a049878646 0x224d3c5231283)) (q (w 0x137c32749a9804e 0x26b6495830a9357 0x149a4d7c62b0d01 0xbf433e49b18302) (w 0x1c243bc49b38d06 0x1c26346858f0612 0x1a0c33e82fd0c9d 0x26d6160835c8ef3))) (q (q (w 0x11ba4dbc4d90985 0x16c430049b9891a 0x26f610983089377 0x1a0a4dfc2870c0d) (w 0x157c43049c189c6 0x1d2e3d5874a9387 0x1f5a1c7c38f0d01 0x216a4e2c2930522)) (q (w 0xfac23749c7864e 0x13e420683fa9393 0x272e25c852a87f7 0x11c23bbc7a50eed) (w 0x249c32b49cd87e2 0x9401484f8924f 0x274626e83d8939f 0x11a24e9c4450826))))) (q (q (q (q (w 0xf4c21749d587d2 0x276621383d893af 0x1804302823d0b85 0x277626f83d893b7) (w 0xf624efc3f309f1 0x135c1ec49e1881a 0x1a0413285d693c7 0x80415949e58cfa)) (q (w 0x262439442b3856a 0x262a15ac3d10002 0x1942394c2b9057e 0x279e33c898985fa) (w 0x19f248dc91b03fd 0x1a8442e49e989be 0x10341fc49eb8d26 0x27be370857293db))) (q (q (w 0x155e2ab83d70ab1 0x1e3a2acc4850aed 0x138c311478f8ede 0x27ce25a852713e3) (w 0x1f224fac40d09f1 0x1abc0ff49f780de 0x27e645d85728d5f 0x10fc29349fb836a)) (q (w 0x3dc0da49fd8a56 0xb3c31449ff8ad6 0x280e3d986d49403 0x230e34788c30cb1) (w 0x23142b94a058c5a 0x281e4a587b8918b 0x282620a840b0b31 0x10ba505c2650cf9)))) (q (q (q (w 0x2836293852300a2 0x283e185893b0371 0x284617a861f0c9d 0x24a634d89290789) (w 0x181a509c44b0bb1 0x250c2bb4a158b5e 0x280c3ae4a1789da 0x129c25082b48ebb)) (q (w 0xa1c2ce8606894f 0xcc41e4865b1407 0x18041308a129433 0x22ec2bb4a1b8c0e) (w 0x28760ab81b49177 0x2ec05b801b006d 0x287e1f884f88037 0x28862378021011d))) (q (q (w 0x288e028804b08d9 0x289628a89150ae5 0x108c35987190e79 0x1e3c3b64a278002) (w 0xb3e16786248edb 0x53a3c7c9310ead 0x24ec185493181d2 0x22ee45d81b49453)) (q (w 0x24de08289370369 0x28ae10d85b30b2d 0x882516c4770aed 0x1efc3ab4a2f8466) (w 0x1a3a3dfc4ed0d1e 0x15044624a318f72 0x28d629988c49467 0x1a3c3d887b30f71))))))) (q (q (q (q (q (q (w 0xf42336c66d0f63 0xb40a747338e66 0x1c7638e86728f67 0x1ed63da88c10ae1) (w 0x1efa3abc76f0ead 0x1af43e047b9820a 0x230634783610f7f 0x1f04386c7270e19)) (q (w 0x231251bc68f0616 0x8c2344a3983ce 0x1c341874a3b88da 0x11a451d83fc947b) (w 0x290623c85f6947f 0x1e6a521c1050369 0xf4431b87310eca 0x1dac3aa84ea948b))) (q (q (w 0x16dc10d8596948f 0x18fc16586249493 0x1cb639683d09497 0x16542cb802907f1) (w 0x29361fa859a87f3 0x233e2ca88cf0b35 0x19f2527c02108dd 0x8dc2e04a518c76)) (q (w 0x18fc165862694a7 0x295e19d850a94ab 0x143252cc1650a2d 0xf4252dc4f90236) (w 0xbd432847318e62 0x195252ec6230c52 0x1ed43474a5f8f46 0x1d7e3b7875e8f6b)))) (q (q (q (w 0x1a3a530c1830a55 0x41418547bf8f7e 0x29962a2867c94c7 0x14523dfc7bf06b9) (w 0x1802503c68f140e 0x1c40db4a678b5e 0x29ae19083c894d3 0x22e24f3c4e313cd)) (q (w 0x1a8445b48b98d2e 0x23e62b088f8916f 0x1c5a033c06712b9 0x159c45347178d32) (w 0x239634e88e4914f 0x23a22acc69d0ab1 0x157450b48e98ac2 0x27be35089ee92bb))) (q (q (w 0x22ea50bc55b1469 0x156c51248bb8ac2 0x23ae34d88ea944b 0x2358c6b10001) (w 0x1a9c00046b38d66 0x1aae35580008d4f 0x7fa000c6ad0001 0x1b8c0ff46ad8dbe)) (q (w 0x7fe37381fe8dbf 0x1a3a1e8c72b07a1 0x1ef434746e38f82 0x1b2e3d286ca8d1f) (w 0x1b3a366c76f0d99 0x1eac3b946cf8e4e 0x1c9e3d587348dcf 0x1a9a377c7ab0ddd))))) (q (q (q (q (w 0x1eb41e846a78f5a 0x1aae3cf86aa87a3 0x1cb236fc79f0dbd 0x1e1c000472b8f3e) (w 0x1cb63b2873a8003 0x1ac239ac7650e9d 0x1d9439846b18eca 0x1ace38c86b28e63)) (q (w 0x23d238cc4d91421 0x15ac521473b8d2a 0x1d963498a168e9f 0x25da3b7c56b0f71) (w 0x1dce2ec82610402 0x18123c3c3750789 0x169448d479f8896 0x22f438d45a58b46))) (q (q (w 0x1eae35887008f4b 0x28fa3d6c42b0a51 0x5643a747b9884e 0x1f062e789da8f7b) (w 0x18a247ac4d713e1 0x6da4bbc62509b2 0x10c236cc4630db2 0x11bc23489f1809e)) (q (w 0x181c13085d89423 0x3f43594a178c02 0x1ad251ac1b90206 0x1c741e34a438712) (w 0x29be06a84c094db 0xf22538c0db0981 0x22b432d4a738f4a 0xa1c2ce8a758792)))) (q (q (q (w 0x81a53bc6050c02 0x127c3134a798546 0x286a53ec2b714f7 0xa1c5364a7f8b5e) (w 0x16bc30086070b8e 0x2a06220868294db 0x1a0c2d9825f055d 0x2a0e2e786010c0a)) (q (w 0x2a1608f81250011 0x13e2543c3f70011 0x1b6c0da4a8987ee 0x1c941e24a8b91be) (w 0xcfc1a28206951b 0x2a3e3d283c4868b 0x13c00183fd08dd 0x2a4e26c86809523))) (q (q (w 0x196254ac0f909d5 0x1c943d083c50f16 0x1e1254bc7590ea2 0x16a23c2c5cd0e62) (w 0x184a54cc6a90efa 0xe6410345898b12 0x172c2e4891a8c27 0x172e32289e48b93)) (q (w 0x17e254dc1510a51 0x145254ec3c90d72 0x13e229bc1590a6e 0x1cdc1f34a9f8046) (w 0x2a860f189ee87cf 0x1ed62ee84790f69 0xf62551c22f0b51 0x27a2552c54f0aa2)))))) (q (q (q (q (q (w 0xa9410349e989ba 0x1de2554c2ab154f 0x79c1e249e993d2 0x17363c185cc9557) (w 0xfbc3c1c5b10b29 0x2abe1f78594955b 0x105630284150c05 0x18da558c2ad0c0d)) (q (w 0x188a559c65b05d2 0x86c2cc4ab58962 0x2ad63208ab48437 0x1662559cab30ca9) (w 0x190c3124ab787de 0x10e421b845c9573 0x2af619781fe9577 0x2afe1e985b1142d))) (q (q (w 0x13a427680c70959 0x2b0e220842e9583 0x1962562c1710a4d 0x22551c6551546) (w 0x1d842a14ac781aa 0x110c059472b8e56 0x2a260928a888ec3 0x15ca564caad07b1)) (q (w 0x1662484c6711212 0xfbc2d889f5062e 0x2b2e01c86a2862f 0x15ca566c3670d05) (w 0xdd45504a47948e 0x2b3e03b82b49543 0xf22568c9130369 0x4440044ad38e36)))) (q (q (q (w 0x37256bc11915ab 0x3642614ad981c2 0x5444974adb8a52 0x229256ec5270c4e) (w 0xf842744adf86ee 0xcbc14e83c295c3 0x19c431a86330b92 0x10742944ae38ce6)) (q (w 0x364217852895cb 0x2b9e50684c3000e 0xf12574c395040d 0xf62575c8c30f16) (w 0x1992576c54b0a8e 0xf14338831b0c56 0x1dc43b48725128a 0x16bc53684730aea))) (q (q (w 0xb16162861694db 0x87a35dc6bb11bd 0x173c33e4aef8052 0x165c577859495e3) (w 0x2bce2dc83d895df 0xf62567c475159d 0x165257ac4ff09f6 0x16d45574af78b6a)) (q (w 0x165420683f8955f 0x141c28283d895f3 0x2bf607b88ba95f7 0xf1256dcadb0a45) (w 0x5d42934aff86ee 0x2c0e1bb83c69603 0x2c1632383350cc9 0x191c583c3930d01))))) (q (q (q (q (w 0x1cf6359873c9613 0x81a585c59d0b19 0xe941034b0d8c8e 0x11cc3034b0f8746) (w 0x2b862528ae09623 0x2afa589c37714d9 0xdac16a4abf8826 0x189c17780d70622)) (q (w 0x11042914b158cca 0x15245284b178896 0x2c6e07784f89633 0x2c7625c8b1715e9) (w 0x2a6a58fc44507b1 0x2c7458c4a9b8a5a 0x1cf42124b1995ea 0x2c7603080b08e7b))) (q (q (w 0x2942590c5d10cfd 0x2504591c3d90b9e 0x29c43124b25896a 0xfc42ca4a718c46) (w 0x11a42068a3e964f 0x2cae2138ada9653 0x289c39c83cd07c9 0x6402180c30d66)) (q (w 0x13ac27485130a2a 0x2cb60418008879b 0xf62597c64507b1 0xf5c59545cb8b96) (w 0x2cc657685289657 0x13ac274801907c9 0xf3625283cc9667 0xf22026c04d08d9)))) (q (q (q (w 0x19c22f5c65b0bd6 0x1e8c2b94b358c5a 0x2cde1e887368f47 0x1552488c39f1221) (w 0x183c1854b3987aa 0x2cf608281b89677 0x274259fc021043d 0x18f43114b41887e)) (q (w 0x18025a2c4b11687 0x16bc48e8b478882 0x12244d04b498912 0x12342dc8a169343) (w 0x12344ea4b4b87b2 0x2d3625a862293ab 0x11ba5a7c2390c0d 0x27c61f8891d13e2))) (q (q (w 0x2d461e983d70a11 0x28425a9c105114d 0x11043b94b5587d2 0x2d5e17882d48ee7) (w 0x276a5a3cb47142d 0x288c00447738ee6 0x278e21f89e296b3 0x1d9c3a8875b0799)) (q (w 0x1cc43cd43cd8ae6 0x2d763b6857696b7 0x2c02526c21d1499 0xfd42cc4b01897e) (w 0x13542624b5f843a 0x3640688a1e96c3 0x165420b88ce96c7 0x297e52f8576919f)))))))) (q (q (q (q (q (q (q (w 0x1de61eb85cf0ef1 0x87a57bc3eb15ed 0x111c1ec4b658466 0x16dc19c866496cf) (w 0x2dae1eb85d696d3 0x15dc32d85f30791 0x22f448588ab0e36 0x17e22f9c8df0f76)) (q (w 0x2db624285590eda 0x13aa5b7c3ed08dd 0x5b40e44b71894a 0x2dd625284e896e7) (w 0x2dde1e9840d1421 0x13ba5bcc62d1251 0x19fa5bdc513129a 0xf644888b7d8896))) (q (q (w 0x137420b85bb0cba 0x1a042e78b2e96ff 0x16e42dd89110d06 0x2e0607a8a0e965f) (w 0xd7a5c1c6430d01 0x112c3004b858d7a 0x17441a24b8787b2 0x2e2e32e86009713)) (q (w 0x2cba5c6c5cf0cfa 0x98433f4b2f96fe 0x2e3e2a0890896ff 0x172631a86330b91) (w 0x2b1a5c8c15b0a29 0x1bbc1254b93804a 0x2040044b958d5a 0x13e4233852a972f)))) (q (q (q (w 0xcc441a4b998976 0x14cc4878b029737 0x11c42458430921f 0xfcc2908470973b) (w 0x13544684b9f93be 0x2c0a5d0c9df07e6 0x584359471d8e3a 0xe141e24ba382ba)) (q (w 0xba43384ba58656 0x1ab2174c385078a 0x2c0a5d3c289051a 0x1ac25d4c377132e) (w 0x2a825d5c15f02c6 0xca41e24aa18a6a 0xa340ff4bad86e2 0x845b24baf8512))) (q (q (w 0x137c26a862296cb 0x160458a85269763 0x130258ac5af0b2a 0xbc43404bb389aa) (w 0x22de4a188b6976b 0x29ba5dbc03f144d 0x24542894a6f89aa 0x253427449158ae6)) (q (w 0x2d6c559494d8a32 0x2ee61ce861296b7 0x6aa5ddc6a111bd 0x6a066c1a7019a) (w 0x6e05d82430836 0x2ef6166863f0c49 0x284a5dfc25f0c09 0x159c0db4a138cf6))))) (q (q (q (q (w 0xfac1ec4bc182b2 0x1fda5e2c9211787 0x21c2354bc783c2 0x21c2374bc987e6) (w 0x149a5e6c3f31797 0x12c2924bcf9282 0x10b4234847113a6 0x1674104899497a3)) (q (w 0xf1a5e9c5950b36 0x24b41e44997932e 0x14a426b8b1e925b 0x9741034b1f8a56) (w 0x2406480846e97ab 0x18a25ebc4b90c51 0x2f6625c862305ea 0x18a25edc2551315))) (q (q (w 0x2f6625c8bd905aa 0x87a496c3211259 0x2f762ca859b046e 0x77e1ba81df078d) (w 0x277a5efc4bd0b01 0x9243584be189aa 0x1af41e1835f175e 0x1dec15f82b90e4a)) (q (w 0x1a34345858f0e12 0x1e4c4c0468b8426 0x2f8e20b85988e13 0x27d429389fd13a1) (w 0x1c26384895a97cb 0x21ba5f3c3f10b35 0x15744928be9823a 0x21ba492c95b1302)))) (q (q (q (w 0x267c384817d1732 0x24944ad89810aba 0xfdc34589c28e13 0x2f6427c857907b6) (w 0x2c39089990972 0x2672345c3751336 0xc8419187e70a06 0x20ec3ff81e30d16)) (q (w 0x157c0048b9f1336 0x5c40a883b3076a 0x21544cf81c902fe 0x21bc4ad8709075e) (w 0x102c58f468b8aba 0x5fc390c47108da 0x26040908009085a 0x256c4bc899f0e12))) (q (q (w 0x2fa40e4468b8d16 0x256c384868b02fa 0x2f72345c55d133e 0x6244cf470987e2) (w 0x8344c5492592b6 0x112c2aa420d842a 0x19924bcc6810cfe 0x185a4ccc2db05ea)) (q (w 0x2e7c4cf499b8582 0x1a2c4ad81bd124a 0x24962168720837b 0x2f9425d8ba10012) (w 0x270e37786ac933b 0x9fa5ccc7950c2d 0xb041844b9f8df2 0x1a2c0df899c97d3)))))) (q (q (q (q (q (w 0x29aa0dec95b037a 0x6f44cf41bf8526 0x27344808a1e837b 0xfc42cc490187e2) (w 0x6f60de8980933b 0x260601080230b35 0xf624cfc41707b1 0x104c5aa4a6b9242)) (q (w 0xa445814b5587a6 0x256c0e081bc97d7 0x6f62ae886f0d16 0x7060b8854d0a51) (w 0x298426184d70a51 0xc003812c8d17 0x298626b84c292b7 0x2f3a4dcc3ed1371))) (q (q (w 0x2f3a5f6c3d9096a 0x2a4e1ea85451526 0x25ba5f7c5af0b2d 0xfac5f14bf1811a) (w 0x2fd6218847097e7 0x16025fbc265040d 0x103c1fe4bf98c16 0x2ff620683fc97f7)) (q (w 0x1802167c63b059d 0x1fc3e34bff8b72 0x1bc3e74c0180e6 0x1b72600cc011026) (w 0x4142754c0380fe 0x301e03180ba980b 0x302640881d90f99 0x20ec40981570ffd)))) (q (q (q (w 0x20740ab88069817 0x4145074c0d908a 0x21f41f08462981f 0xa4c4264c1190ca) (w 0x213403f88109827 0x305e35886f2982b 0x306628e84d70989 0xaa3d1c7a30cb1)) (q (w 0xf844274c1b87ea 0x135c260484f90a6 0x19344e0864e983b 0x11ec24288648c9b) (w 0x14cc29a880a9383 0x308625e83fa983f 0x307c400854110f1 0x308e5d88a5c983f))) (q (q (w 0x129a612c63b0cfd 0x175a20fc421083e 0x1086340867f0896 0x155253dc62b14f5) (w 0x138c55284451282 0x199420b8a52984f 0x30a62ef85f894a7 0x126624c83d30935)) (q (w 0x17d224dc4790ae9 0x178c1498c2b8b3e 0x30be1558206985b 0x309e33f8c270d05) (w 0x612618c5af0c05 0x1a8451c418580a2 0x1822619c1bd1473 0x12541ec4c358472))))) (q (q (q (q (w 0x30e61d18680986f 0x198c12084170b89 0x30ee028818c8b8b 0x2dea61ec43f1421) (w 0x36c16d4c3f894a 0x205230fc2f50c3e 0x10c444f48158236 0x16ec4ba4c4187a6)) (q (w 0xec41da880e9887 0x76c0f487c6988b 0x176c45e87a0988f 0x19241ec4c499172) (w 0x1a0422389dc8c93 0x277620989d3184e 0x312e1e983d70a15 0x3062537c4f314dd))) (q (q (w 0xeb44184c1981b2 0x30266238c08989b 0x2c0a532c64114c9 0x159c52c4b038d2a) (w 0x313e2468bfe94b3 0x301259ac6911669 0x158c5b84c058ad6 0x14de2b3853696e3)) (q (w 0x239a534c56d14d1 0x159457045678ace 0x2b862098b7691cf 0x2cf25bbc6911749) (w 0x15845dd4b3d8ad6 0x126e34e849a974b 0x2aaa5ddc6971859 0x8046214aab8d42)))) (q (q (q (w 0x310e34b8c48985b 0x1ee2502c6911409 0x1a743da47b987a6 0x243e2ad890e8f6b) (w 0x2dea4a6c5631299 0x1a541744b7b8ac6 0x297e34c8a5e85d3 0x29da51ac56b1469)) (q (w 0x1a6c54b4a778d36 0x286634d8a18952f 0x2521e6c55b0799 0x4ba049c0930006) (w 0x2a5204ac12b000a 0x158c5ba412b8aba 0x126e2af849a825f 0x2ea254ac55b1541))) (q (q (w 0x1a545f54aa18d2a 0x6fe34f81be96eb 0x243a3dac55f0f69 0x1a5456f490f8d42) (w 0x158e2b18c3e95bf 0x29b2589c6a11625 0x147c2184a6d8d42 0x1944312451f80a2)) (q (w 0x7c54f4ba992ee 0x2fae19686ac953f 0x220a61fc52d0a4d 0x1ff2624c86b07c2) (w 0x167c44b4c5183ba 0x25043d64c539106 0x2344dc47ad97da 0x315e1ef84a698ab))))))) (q (q (q (q (q (q (w 0x224a17ec2fd0cc9 0x2222449c87f0b3e 0x285a62cc87b0b3e 0xda62dc601089e) (w 0x20543ef441b8836 0x17443268b20902b 0x2244316888c98bb 0x318625c862298bf)) (q (w 0x5560aa81530d65 0x19fa631c17b0a51 0x3064340464d8c9a 0x10344e84c658e32) (w 0x2dac3274c6789f2 0x2ba25b5c4210c9a 0x127c61f4ae98726 0x1afe35f8b34987f))) (q (q (w 0x1ec634887b11669 0x29ee28a8a7b0ce1 0x237c45e875f0f5e 0xc9c07c8994966b) (w 0x31a6160830a932b 0x20a2505ca0b0d01 0x180a635c8610426 0x181a33bc6650cee)) (q (w 0xaa42dd8c6d93ba 0x2cbe5978c6c98df 0x17f633f85fd0cc9 0x2002636c5e310f5) (w 0x6dc2b38c7182ae 0x17f62fe8b2e98e7 0x17f263ac5af15dd 0x2cbc1518c6f161a)))) (q (q (q (w 0x2012488c9110bfb 0x18ec3324b0d82ae 0x31be0b28c70965f 0x244415485bb0ced) (w 0x19de5c485fd8bfa 0x2c821a2c3450bf9 0xa8c2fe86030cbe 0xd1633b8345073e)) (q (w 0x17f608280f50fd1 0x1f0a32fc5351009 0x19de40281e103ba 0x1fda3f4c699118d) (w 0x1fea488c15b02ca 0x3dc41e4b8982b2 0x20aa41ec7e3101e 0x206c2fe87e101ee))) (q (q (w 0x84c07a87ec8bfb 0x2e7e5cf86e29057 0x31c641a82131101 0x2f9263bc4910c0d) (w 0x15b436c4c798972 0xf8403f84628db3 0x4141864c7b8bc6 0x9fc01e8bda98fb)) (q (w 0xa4c1e34c7f8506 0x320e15f830e9903 0x14da642c1190011 0x137c32545378eba) (w 0x68403185528c97 0x1bc4544c87834a 0x12944cd4c898522 0x271444c88569337))))) (q (q (q (q (w 0x322e109887a9133 0x2152646c2831062 0x218a647c88b0e76 0x8e41584c918bca) (w 0x1a7c34d888e8563 0x29ce1918a729927 0x2da64ac6cb0ed5 0x6da64bc26704c2)) (q (w 0x1cc264cc16500de 0xcc45554c9b8a72 0x290e1c28a429557 0x1cca64ec03d0495) (w 0xa0a64fc53d0a72 0x326a64ec27f193a 0x12fc4d84c9b8a7a 0x3286043896e9363))) (q (q (w 0x328e041842d08d9 0x1a8a3c2c2590f09 0x16bc3324ca582c2 0x173636f85cc994f) (w 0x2a3a5c2cb850dc5 0x1302547c56103b6 0x29ea654c62912ee 0x7fa53dc9451296)) (q (w 0x4043514cab9936 0x32be20a8940995b 0x2e42658c5b70afd 0x133431c4cb38a6a) (w 0x32d627081aa8c73 0x26d265bc63b0d01 0x299a65cc7710d7a 0x100c2d64cbb88e6)))) (q (q (q (w 0xf622d6c58b0b1e 0x32f630289670896 0xc2265fc2ad18ed 0x3292660c3250416) (w 0x330e3568ca582ba 0x1ca2656c0fb1959 0x91c12482110416 0x1ab4373857a998b)) (q (w 0x33262e783d8998f 0x1862665c6451341 0x1e742bd86150c72 0x186635686b50dce) (w 0x28244dd46398416 0x15ec31886148f3b 0x1ac22bdc77503fe 0x9fa3bac07b00ea))) (q (q (w 0x36c16a4ccd848e 0x33463208680999f 0x17dc2fa84050b55 0x32f212dc25704b6) (w 0x1dd40ff45ab89ba 0x14cc0b28a7a997b 0x334e64d8bae94f7 0x24be0b2892f14f5)) (q (w 0x2bca53dc63d1699 0x174e30286070ba6 0x174c579c493186d 0x2d3603080b68ba7) (w 0x30de3028415184d 0x2cbc65b84171549 0x2ae61658ab899ab 0x335e2d884950c0d)))))) (q (q (q (q (q (w 0x33662ef829315bd 0x2ca66dc07f0acd 0x27e464c4cdd8282 0x1fe266fc6930a66) (w 0x1eac16447f98646 0x225c29988768f57 0x2ea65d4888699c3 0x1e841e286690cb1)) (q (w 0x33962d98c7699c7 0x20c2673c1810011 0x1b440b54ce98646 0x1ac45d7416b8d56) (w 0x1eae06487aa8da3 0xf22675c1051061 0x28a43a74ced8536 0x2cdc1f24a29820a))) (q (q (w 0x24160378904966f 0x268a677c38b0ffd 0x1fc4314cf187c2 0x99412f8c3099e7) (w 0x27e64fc8b3c99eb 0x1b722e9c2a50ba5 0x33de4088959182a 0x300a482c2911209)) (q (w 0x1bcc1254c038bca 0x27043ea46f38d62 0x20142a0888a9383 0x33ee2dd820699f3) (w 0x33f62f285e310c1 0x20c24fdc15913f5 0x1ec5d549f993f2 0x3406191888899ff)))) (q (q (q (w 0x199426e84170a15 0x16ec15586069a07 0x2e6c3f04d058922 0x271c3f24b9b8fe6) (w 0x1fc0dc47f38fe6 0x341e14988a4938f 0x1e32684c63b110d 0x2bba3c6c5e30426)) (q (w 0x14d44624aef8466 0x42c35386c49a17 0x1b161ed812e8217 0x21924fdc53513f5) (w 0x1f22686c5e50bbe 0x2c42687c7d90646 0x2aa43034b118b3a 0x2b0e0298ac29a23))) (q (q (w 0x1f32520c2931481 0x126a689c84d00e6 0x1f423b6ca410eda 0x125a68ac7db0a66) (w 0xe2c4484497888a 0x243446e4d17900e 0x32c3514d198936 0x1e422b85170a26)) (q (w 0xddc445445780fa 0x347603787d49a37 0xf1a68fc1651515 0x1c4438d835f04de) (w 0x1efa137c6d50da6 0x32643ea4d21856e 0x348e2008ac09933 0x2a8255ec7751579))))) (q (q (q (q (w 0x9bc2b3827504f6 0x159a550c37702ca 0x2b7c5c286db04da 0x5941bb8aa111be) (w 0x34966528ba69543 0x20b2693c10510dd 0x31f2436c86d020a 0xd04103492b9256)) (q (w 0x2d361528b4c9a53 0x24ae350892b0791 0x10d428b4d2b83b6 0x28c435d894b086b) (w 0x9cc3834d2d8a62 0x87460d47078dae 0x306e0168117010e 0x632673c18319cd))) (q (q (w 0x2d32697c003000a 0x33461d4d318922 0x39c0a74d3388a2 0x39c1d181a49a6b) (w 0x34e62d986069a6f 0x1a6c2ef829314e5 0x33961558ce49a77 0x1dd45d580fd1515)) (q (w 0xb7c5d74d3d80f6 0x2a8634a8aa09a7f 0x1ca26a0c0570165 0x1a7c6834d43848e) (w 0x1ca614487289a0f 0x1efa699cd33034d 0x7a43e24d458582 0x11dc2b84d4783c6)))) (q (q (q (w 0x352e14988849a93 0x353635083230cb5 0x68a6a7c4791109 0x1fe44044d5193a6) (w 0x20a419188688ff3 0xd242db86649aa7 0x35560f187fe8693 0x25d26abc2a50fb1)) (q (w 0x21ca6acc60304ca 0x68a6adc88b0a66 0x1ac26aec3a904c6 0x19926afc16702d2) (w 0x128c15a4d618c7e 0x13ac62b84ec9ac7 0x1ccc2d18ab298af 0x34f4359852f0f36))) (q (q (w 0x6c407e8765118a 0x1e8403d807518ae 0x178c3dd8755117a 0x15c40d7843498af) (w 0x252c62b8531118a 0x178c45e8a310ece 0x10d60e887fc835f 0x21ea62bc5350ff9)) (q (w 0x317269ec86311ce 0xd144444d65873e 0x1a4c6b3c88b110a 0x326440d4d698d32) (w 0x244c5e04c999086 0x7643ea4d6b8a6a 0x7440ec87c49adb 0x359e34c8d669adf))))))))) (q (q (q (q (q (q (q (q (w 0x35c644282950fa9 0x208a6b9c1d90f95 0x1f1a6bac84b0ace 0x203a5e3cd6f178e) (w 0x28726b7c83b00fe 0x32644394d7783a2 0x35e634e88849933 0x215a66fc1d919bd)) (q (w 0x1f926bdc7f103ce 0x1f7a6bec1db03aa 0x1f726bfc1db03ce 0x1fda6c0c1d503a2) (w 0x36066c087df03ba 0x360e3ff854110d5 0xf962f183e509d9 0x36160ec81e50fbd))) (q (q (w 0x36143e381d50f85 0x1fc40ee88068f8f 0x361e2cc88409b0b 0x36260fa82a10795) (w 0x2cbc5d885bf0a15 0x300c6058a8a8b7f 0x362e2678b5a9817 0x229a6b2c2051ac9)) (q (w 0x32826c6cb71126a 0x11e44634d8f88e6 0x35d66ba88789b23 0x36226c9cbb90795) (w 0x11043024d89873a 0xab46cac9f1123a 0x1bc68a4d978922 0x366e25e80089b33)))) (q (q (q (w 0x1bc3e881650f95 0x14326cec1b9036a 0x5e42924d9f87ae 0x2244502888c9b43) (w 0x368e1f888ce911b 0x1be41428041036d 0x1d446f86e30db6 0x2236446888e9b4b)) (q (w 0x10824bfc8bd12fd 0x10342864b7f96fe 0x18ec5294da789f2 0x36a62cf897e94a7) (w 0x6926d5c3f111a1 0xf6c52d41f583ea 0xaa42d9897494b7 0x12046c549758402))) (q (q (w 0x231462187a108fa 0x362e2cf88bd0fd2 0x27b601384f513d9 0x23126c9c1f31b25) (w 0xa41104cf999f2 0xa5614a8b6c9b5b 0x36be50e88a71001 0x31e26d8c62d1885)) (q (w 0x10fc28f4db382fe 0x106e121841a8a3f 0x35da659c55b1965 0xd146b24d778ac2) (w 0x15a62b48c7a9acb 0x28b246ec69f11b9 0x1a5c6154a2d8abe 0x31ee34c8d489857))))) (q (q (q (q (w 0x3172678c5e119e1 0x15ac6074c5d840a 0x337e2ad8cde981f 0x24da520c5e51481) (w 0x75c482456b8ad6 0x24de0eb8c88920b 0x2b4245ac6991169 0x1a745b645618ac2)) (q (w 0x2a3e3508a8e95a3 0x1db20fec1fd04b5 0x1a8468c425b8bba 0x27ee2ad89fa8edb) (w 0x9ba2b6c56d1805 0x156c6b5426f8d12 0x1a2634489f896db 0x115a1f2c5e507c9))) (q (q (w 0x156c49744578aca 0x24be34f8ae28acb 0x28b22adc55b1a15 0x176c61549f98d32) (w 0x157e2af8c7a945b 0x3232520c69f1481 0x1a6c5394ae398da 0x96e34f825a94e7)) (q (w 0x2db24fdc1d113f5 0x15743444b6d83a2 0xf9634683e48abb 0x156a2b2c6930ac9) (w 0x11ec22f468983a2 0x300e275886e8d1b 0x2012615ccb31009 0xb440c24c7b82b6)))) (q (q (q (w 0x322631485270a46 0x32364bf8a0518a5 0x342e401815b10e1 0x226c43e85e110c9) (w 0x25fc64688929137 0x176c6d4488d911a 0x32366c588829127 0x1d6c1ae8a7d1721)) (q (w 0x12e42914a7d8e1e 0xe040ab835c9a33 0x1f2c0378bc09a93 0x29726b5c83f0ff6) (w 0x23d625c8c8911ea 0x211a644cd6b101d 0x212c42288411b62 0x35f46bf88109ad7))) (q (q (w 0x21746d888589aff 0x7960f287cc90b3 0x66605c81990169 0x2166429885910ad) (w 0x36a641c81e70fc5 0x235e29388d70a45 0x206440f8db11045 0x290c5d788a49b63)) (q (w 0x290e4628c9f1936 0x7fc621862f0e61 0x225423e848106e6 0x33643f48d071106) (w 0x76c1da8db09b6b 0xed440e4db19b6a 0x19542d18a4303b6 0x36c4448887d18be)))))) (q (q (q (q (q (w 0x2164446832f0656 0x228445e87a11ad6 0x210242cc3b1075a 0x323466c866b1776) (w 0x22f468388c50f12 0x19ae1d688550c16 0x28b42fc84810b91 0x22f43c4859f1886)) (q (w 0x22361da88188b93 0xcbc2e483b51045 0x19ac0ed888d1126 0x22841d688550526) (w 0x2cc22e4c3b110b2 0x1724442466b82f2 0x21661d688548b93 0x1a165dd85c70d09))) (q (q (w 0x1a12446c3e914d5 0x23143c4862b0a5a 0x1a161b788bd1886 0x210440c8d1f10e1) (w 0x1a163428d06945b 0x14a424f852d148d 0x2d746144a478a56 0x1a16342887a94d7)) (q (w 0x206a0f2c1e50fc9 0x2eee0ed8b5d876a 0x317e07081f1029d 0x1a1221ac4351021) (w 0xeb42e488551142 0x22141d688551776 0x3bc54588148b93 0x205625886268d0b)))) (q (q (q (w 0x17aa5ddc1f10341 0x1dc43b587251156 0x17b42f48a748bd7 0x21422f5c5eb0aee) (w 0x17ac2f945ed98ae 0x78c0ed87f68bd7 0x76c42a4435886a 0x204a53ac81b0be7)) (q (w 0x149a62bc84d03b6 0x76c40c4c8d8a9a 0x76c40d4d6b90a6 0x25fc1b985a49b63) (w 0x1c6c1988aab175a 0x172444445a5917a 0xb4425f86288b93 0x1e963d289709557))) (q (q (w 0x40c07e83df0569 0x1321efcb71025e 0x356c462404d80a6 0xcbc2d18a4280a7) (w 0x18b45028b770caa 0x22f438d87bb1156 0x6bc2b34db58bc6 0xf7c4094db7903e)) (q (w 0x336c40c43df91ce 0x28441ef884110c2 0x211a1efc12f07b6 0x1de41ef887f1b6e) (w 0x14c42398d5b076a 0x23143f4852d0a5e 0x1d5c36d803910de 0x17241d88c6d11be))))) (q (q (q (q (w 0x14e636805287bf 0x21fe41c8d1f1021 0x215450c88b30fdd 0x1c6c3dd88ab0ef2) (w 0x11cc462852d117a 0xeb40298c6d0fd2 0x48c51648e78b92 0x239c1ef412381de)) (q (w 0x239e5b083fa87bf 0x169640785a50fbd 0x169468f8a190fc5 0x3bc08d812310fe) (w 0x22f438d87bb1156 0x11cc46285310a5e 0xcbc67641238fd2 0x208c0d78d748b4b))) (q (q (w 0x28b63e083d890ff 0x33b663687651115 0x174410382ab1931 0x28b420b86010c0e) (w 0x1fa42398ced1572 0x237c36d857f0b92 0x15fc1da8bb118da 0x21fa1efc3b107be)) (q (w 0x336c433487f876a 0x207a433cd3d103e 0xf6c035812f0ace 0x207e4338a110d4a) (w 0x33b63ef84fd1459 0x33b240fc81f10dd 0x21540358a190ace 0x2152676cb5508da)))) (q (q (q (w 0x28bc18c831b0792 0x28b420b8607050e 0x239c1fd80db0966 0x207c0918a2f99da) (w 0x11cc1da87790862 0x14c2b985770a5a 0x1e843b3871b0b92 0x237c3ab86db117a)) (q (w 0xf7c42183ad18da 0x21fc4414ced8762 0x36940d78a3490ff 0x1b6c1f085871026) (w 0x28443be8aa311be 0x19541ed83d10e66 0x18ac27483d307fe 0x25dc312849f145a))) (q (q (w 0x21fc00482d10c52 0x17242f3886f076a 0x11cc36d860b0afe 0x15cc29785310aee) (w 0x237c3ab87650ece 0x33b463688bd0f42 0x29720d7c3b107be 0x27d22c3c009097a)) (q (w 0x48c2c38a2d1b36 0x11cc0d783b51762 0x15fc1ef85c90aee 0x31b445e876719da) (w 0x276a0d7c3ad0762 0x284423483d30882 0xf5c2448a2c87bf 0x6be0d788728b0f))))))) (q (q (q (q (q (q (w 0x2ebc52187351a45 0x2b7c29c8b77051a 0x22f438d88c7118a 0x2baa312c8df0eae) (w 0x242239ac8bd0e36 0x19ec657487f8c5a 0x130c1ea877292ef 0x290e63688c708e6)) (q (w 0x290c257899f142d 0x17240d780070856 0x267e63688c708e6 0x334a50bcdb51115) (w 0x21044418b0316ee 0x211c31288949487 0x13a42008a43142e 0x1c6c46388c510de))) (q (q (w 0x31b445e88df0eae 0x14a424f899f123e 0x31b4462852d0a4e 0xeb41d888550a1e) (w 0x46c6014895835e 0x257c110491f81de 0x285e17a8bb4933f 0xc6406d8aeb85b6)) (q (w 0xcc43f7891f133e 0x149c39a849f0636 0x2314463852d08e6 0x237c3ab81af10aa) (w 0xec42e4889518da 0x290c4274895875a 0x20ea48fc86f07c2 0x251c624884d0c4a)))) (q (q (q (w 0x1d5c2748401123e 0x237c46288c70e36 0x31b4437850f117a 0x213e427884c8c4b) (w 0x12fc25c83b10c49 0xeb42938529093e 0x18960d788950c16 0x189448fc52d1189)) (q (w 0xa1c581462598da 0x22942de89be9487 0x1a042e8836f040e 0x267c18c87190cfa) (w 0x1eb442787350636 0x3bc2748529085a 0x237c3ab886f09d6 0x149c24f83ad0972))) (q (q (w 0x11cc004857f1572 0x189429384bf118e 0x247c2e481af112a 0x268423445bd98da) (w 0x5e46368cf88c4b 0x18b44a98b8e8e33 0x222c4218855100a 0x1c640048175110e)) (q (w 0x16f41d6805319ce 0x1c6612988f080a7 0x1724236812311cd 0x16f40c6804b1876) (w 0xeb41da88c708e6 0x211a091c8730762 0x1de43528d3d103e 0x11cc091886f10e6))))) (q (q (q (q (w 0x231c36d87570a5a 0x14c2e488df118a 0xed40c6804b1876 0x48e63685bd0762) (w 0x10c4395881f1085 0x13a41e983ff0996 0x1b6c43783db07fa 0x10e423988df0eae)) (q (w 0x21bc433884287fb 0xf7c46f87570db6 0x61c0c788c507fa 0x11cc0298667000e) (w 0xed42de8123118e 0x31b443985c90762 0x1de42188a2e831f 0x172400380531086))) (q (q (w 0x22f43d0871b031e 0x231429688df0db6 0x48c06888c708e6 0xec41d683b50b7a) (w 0x2292091cc6d10e6 0xdbc1d387311a7e 0x1a0442784010ba2 0x26dc26484e90cfa)) (q (w 0x288c2918adb093e 0x21bc004805102f2 0x11cc46f87570a5a 0x16f446288c70872) (w 0xeb402981230b92 0x267c18c418f8762 0x35c42a87350636 0x231c296847301a2)))) (q (q (q (w 0x17242de818f118a 0x1a920c7c3ad00a6 0x63a1fec0510096 0xcc439a418f98da) (w 0x1a16077868519ee 0xc6c1b78c650631 0xa1c42a8735114a 0x1a1420b899f0c0e)) (q (w 0xf642738151075a 0x6245ac8a0d095e 0xbdc1d346858ef2 0x369c18c84df0d02) (w 0x27a4459899f0ba2 0x35c06880d902ea 0x14b423987790d0a 0xec42de88c5118e))) (q (q (w 0x14c091818f075a 0x18a2029cc6d0b92 0x148a06cc0d701b2 0x13a42b9849f0a5a) (w 0x1b5c36987550ece 0x5fc40d807f036e 0x218c1f0815100a2 0x21bc004887b07fa)) (q (w 0x206a091c1af0b7a 0x15cc3b888d9036a 0x14b42a48c6701de 0x1440bc852311ea) (w 0x12e40c48a010012 0x6bc06c81510246 0x14e2de80530afe 0x48e0f481e70f85)))))) (q (q (q (q (q (w 0x14c1da83ad14e9 0x1ff40f087cc80a7 0x1244237418f9a8e 0x7860298888835f) (w 0x328a2dec4a91ac5 0xe9c34046858922 0x13144ef47ad9416 0xc62262c00517c2)) (q (w 0x2f9c31085990b8a 0x1f0e32088148b8b 0x1a2a40ac04f08dd 0x148a345c0070306) (w 0x1fba40fca0d0856 0x10b4345484781ea 0x247421f89f08d17 0x219e2208528909f))) (q (q (w 0x166244ac21311e5 0x12d450648f18042 0x22c0e448f587ae 0x20cc44a887c923f) (w 0x267e0018430912b 0x26de2bf8bf10011 0x30b2500c5af15f1 0x31d42d785970466)) (q (w 0x2be61248d42945f 0x209a5acc0cf01d5 0x31ec4394b8f8fe6 0x1d3411488fe976b) (w 0x12ac58182e904a6 0x12ae1e28671099a 0x21cc266ccdb10c5 0x6f40b2851491ff)))) (q (q (q (w 0x30b6453875d1807 0x81a61dc1db10a1 0x7a43e742418482 0x7a442847cf909a) (w 0x7a43ea4c498fa2 0x205a63dc85518cb 0x79c3f748179876 0x31c2554c3b90aa)) (q (w 0x229c601837706be 0x251440d885502ca 0x1c9446c86bd0eb6 0x15cc3b887670ed2) (w 0x12ae4398a75037a 0x1da60de8d211669 0x181256fc1bd15bd 0x6f44624a439486))) (q (q (w 0x84c37b8284966b 0x244c53446f7837a 0x1e7a489c1bd08f6 0x14b459a479f888a) (w 0x1e7c27e855294d3 0x7643ea87ef055a 0x2152534ca6903aa 0x24ba3b4c76906ee)) (q (w 0x24be44288890abe 0x83e192820f0619 0x204c3f381d50ae5 0x2e5c0e44325837a) (w 0x1b5438885649807 0x20c41918c8e8acb 0x206c1da88551112 0x1b8c3b4872502ca))))) (q (q (q (q (w 0xa1c29681bd13d6 0x13742a984450b56 0x24ba3b4c8630bca 0xddc4a2890b0e4a) (w 0x215451888df0dc6 0x1da40de8d0d13d6 0x25fa3b4c52d10c6 0x205c1da882d0646)) (q (w 0x1804143859d13de 0x214443b852d0b56 0x1da44394817837a 0xa4c0f3890e8ed3) (w 0x22143f7847910aa 0x29fc4318873121f 0x154c22287690a06 0x7b400d492f89ba))) (q (q (w 0xa1c14886090faa 0x21543f781e715be 0x140c487401b99fa 0x112c22285570036) (w 0x218c26e8553089a 0x21cc3b48503125e 0x182c29684e70956 0x29a440d401b93d6)) (q (w 0x6e00d8693075e 0x218c00d87b51109 0x207200dcc910a5a 0x23143da87f103aa) (w 0x6c44544ab837a 0x6f45c888048037 0x155e0de8a311296 0x1da64a78c9310ad)))) (q (q (q (w 0x1f9a487c1bd1179 0x24cc0da492f9472 0xf4c59c4933837a 0x28e619586ac929f) (w 0x29a642881e31001 0x215a59cc2930785 0x7925c8c69d0d42 0x324459a41238246)) (q (w 0x1e7c27e855483cb 0x7945e38d81055a 0x179c333852d1ace 0x35544264c8f875e) (w 0x19546ab82069927 0x1644311862b0c86 0x28b4300859d0b66 0x13e44e984dd0b56))) (q (q (w 0x324c2ab847b093e 0x231448587a10ae2 0x112c4a888df117a 0x4542968c910aaa) (w 0x6c26e894f0a1a 0x25444628435037a 0x155e0de852d1922 0x21444008375102d)) (q (w 0x15542258c910aae 0x155e26e89d312a2 0x14b446288b31875 0x15444a881bd1922) (w 0x201a2abc5570036 0x324c3da885703c6 0x1da468681bd118a 0x22141498a94902f)))))))) (q (q (q (q (q (q (q (w 0x215a45ec855100a 0x14b440b48e191c2 0x24bc42648178aae 0x23144598d7b0f6a) (w 0x1da429681bd1a1a 0x6c40b85510aae 0x155c647801a8aaf 0x1ffc3da88068ed3)) (q (w 0x23141d7881b03a2 0x1da44b281bd1a1a 0x1f1a3b4c5570a5a 0x14b41d788c51562) (w 0x143420b88b11922 0x199c6b381bd09ba 0x22cc2ab801b0bce 0x1f1e3b4801b0aa2))) (q (q (w 0x242c1d784ab0649 0x6f44b28d0d11be 0x1da42a888b30f8e 0xc9600d85570a5a) (w 0xbc41d3825f0b55 0xd44533857f1292 0x111400d863b12f2 0xc9426e85550896)) (q (w 0x56c53e44ab917a 0x155e0de8767100a 0x15cc2b884791b09 0x155c6bc81bd10c6) (w 0x140c29684ab068a 0x18ec26e897906de 0x1552255c3250036 0x7744f782870f3e)))) (q (q (q (w 0x25e41b7852d1002 0x1fac00d863b09ba 0x6f442883250a06 0x155c14988748aaf) (w 0xdbc296885113de 0x6c31d84dd12f2 0x140c3f5880103ba 0x7760de83250956)) (q (w 0x7741a287b510e9 0xc9429684ab10be 0x13fc00d8aa50036 0x6f4452401b864a) (w 0xc96677886a83bb 0xeac255c01b1085 0x203c29b8c888aaf 0x14de41f884b0ff6))) (q (q (w 0x1f223b4c3b31085 0x1da23e3c7d30426 0x27ac0f247698036 0xecc53a41e58a5a) (w 0x155c0f2801b1086 0x7961d588428037 0x16622abc07f1035 0x1b8442a47eb846a)) (q (w 0x2062370c1bd0aea 0x20ca40bc2131056 0x29da452c87d0426 0xc8c458c4450896) (w 0x40407d8ace917b 0x6d45e0855f0aea 0x1c6c39186d31216 0x2db22afc1bd02b2))))) (q (q (q (q (w 0x16cc303847300fe 0xf141b78b21040e 0x244c3ea8aa90abe 0x1f0c166881b02b2) (w 0x22f42aa84c909c6 0x2014191852d0766 0x10d44a888551112 0x218c255801b0766)) (q (w 0x22c426e8554859b 0xb3443b88510646 0xb3625583b3086a 0xa6414e83830d59) (w 0x1c9465683c9078a 0x15845b6877100ee 0x22140ac84790936 0x222419188051036))) (q (q (w 0xa664a8843510aa 0x214443a83230ed9 0x218c14c843510ee 0x20c429682cd0ed2) (w 0x20140f18854859b 0x11144a78a2c8707 0xb342bf8ab50aaa 0xecc14c455f8036)) (q (w 0x1dac455865a8533 0x21d42cf83230936 0xa6443b885110e2 0x157c431838312a2) (w 0x20c429684ab059a 0x1bd42ab82828533 0xc8c64883c90e36 0xb341438966859b)))) (q (q (q (w 0x16c42cc8209059b 0x25441d9888907de 0x1db4442455790c6 0x155c444855f8646) (w 0xa64552852d10c6 0x155e41884ab0036 0xecc43d82130599 0x222400d8aa512a2)) (q (w 0x12ac2ab829910c6 0x2224296855e8533 0xa66418829910c6 0xa6425583b31b61) (w 0x6f4503429990aa 0x12ac1d58298859b 0x19dc4e086e08533 0x2cba2abc8991722))) (q (q (w 0x157e10385bb186a 0xac411f80bb0aad 0x8fe0fc85b7165e 0x8fc2bf83631291) (w 0x11343b4855f15d2 0x19ec1c98395088a 0x13744bc855506de 0xa6431d84ab0a5a)) (q (w 0xeac14c85030036 0x154457a423f8956 0xec400d8299047e 0x6f43d1401b8956) (w 0x6d60de81b4847f 0x13a20dcc1bd0371 0x6f42bb4299837a 0x12ae0de85728563)))))) (q (q (q (q (q (w 0x6ea0dbc1bd036d 0x6f447241bb837a 0x145e0de851689d3 0x144a28ac1bd0a29) (w 0x6f42ba4513837a 0x157e0de85708aaf 0x13ba276c1bd09d9 0x6f427544ef837a)) (q (w 0x14660de851889d7 0x117a2b0c1bd11d5 0x6f4230445f837a 0x11760de845c88c3) (w 0x1b72231c1bd08c5 0x6f44544571837a 0x15d60de8a0e8ae7 0x15622bbc1bd13dd))) (q (q (w 0x6f45024559837a 0x19ee0de8a1c8cef 0x230a36ec1bd146d 0x6f437146e1837a) (w 0x1bd60de87ba8dc7 0x237a3b4c1bd1461 0x6f4347476d837a 0x1e8e0de88c08d1f)) (q (w 0x2a2a3ddc1bd1581 0x6f455d48a9837a 0x22f60de8b129163 0x2cca460c1bd14d9) (w 0x6f460848c3837a 0x231e0de88c6918b 0x22d246fc1bd14bd 0x6f435d48b5837a)))) (q (q (q (w 0x23960de8c428d77 0x31ca336c1bd0cd9 0x6f43d848eb837a 0x244e0de8ad08f63) (w 0x29ca3dfc1bd0f7d 0x6f43f4492f837a 0x25460de8cd88fd3 0x1e324b2c1bd173d)) (q (w 0x6f4696478d837a 0x27be0de8b8493d7 0x24da482c1bd1209 0x6f45504937837a) (w 0x281e0de8d3a940b 0x341a507c1bd1701 0x6f46a24a1d837a 0x28de0de8d8a9463))) (q (q (w 0xa5252fc1bd1931 0x6f44494295837a 0x1a360de868c9127 0x3672536c1bd1b5d) (w 0x6f44bf4a73837a 0x29f60de8c0a92ff 0x29aa519c1bd1465 0x6f443f4a6b837a)) (q (w 0x14e0de805290ff 0x24223d2c1bd0f49 0x6f42e44909837a 0x2a2e0de8d908b93) (w 0x347a2f5c1bd0bd5 0x6f44e34aa1837a 0x291e0de8a46938f 0x245239ac1bd0e69))))) (q (q (q (q (w 0x6f40f04915837a 0x7863ab84ec837b 0x13ba558c31111f5 0x229c5c44abb926a) (w 0x1bc0dc4ac1836a 0x2b46213891c959f 0x6da589c0570345 0x55c0ef88a39146)) (q (w 0x2cce041846e83bf 0x1e242ab843b0bed 0x118221dc47d0ece 0x33c0d445f780fe) (w 0x2e060ab81b696db 0x2e1600180070251 0x2e2636987670561 0x2e4626580cb0569))) (q (q (w 0x134626880bf0569 0x10400b822517b5 0x6dc14182810186 0xb9c46c86f90372) (w 0x2f0625d8a1e973f 0x155a5edc5d1177d 0x98450a473f8e7e 0x2e7c1e34c0b94ce)) (q (w 0x6d25cfc7250792 0x2fe0788135017e 0x7fc18e83710785 0x84412382490d62) (w 0x1be414182810416 0x2bcc0594c118e4a 0x157a61ac13901d2 0x310e34c876d1216)))) (q (q (q (w 0x6aa639c9d30175 0x23643714c898156 0x350264cc1bb191f 0x51c05d4ca38106) (w 0x32be03181478346 0x334e02b816f0345 0x1d6466cc8d90371 0x339e00a8b9099b7)) (q (w 0x11aa50ec5df1439 0x1a8442a4ced8a3e 0x33de3ab812e99df 0x1a0267cc4a50a31) (w 0x98c05d4d0785ee 0x1d7428c4d1f84be 0x1d1446c81b68ebb 0x2d3e2dd8b4e9a43))) (q (q (w 0x2db60ba8b6d0a4d 0x2ca2691c93509d5 0x284457a8bfd133e 0x2ca65cd8b8e933f) (w 0x54427589350369 0x110458b8529093e 0x2e3e160830e926b 0x2e6e1ea83d70b95)) (q (w 0x2832048c0910391 0x173c5064d2d887a 0x3486690845e9a77 0x1b6269ec5b90c0d) (w 0x148c5e7841d02a2 0x17441d286828db3 0x5943ae85669a7f 0x2b4e4878ad29a83))))))) (q (q (q (q (q (q (w 0x28ea6a1c06f036d 0x25043404d45887e 0x355648b835e9a8f 0x29b65368ac1107d) (w 0x1a3a560c52d0aad 0x354c426496b92d6 0x74e0e989fe9aa7 0x1da26abc75709dd)) (q (w 0x1fc0dd4b999732 0x358e24886048377 0xcda546ca8d0dc5 0x12aa018c031022e) (w 0x2846a843378a66 0x18c24980ba9acf 0x35e607081a29aeb 0xbdc17e4d7b8012))) (q (q (w 0xcfe19f8d6085fb 0x11b423784271785 0x15145cd4bc391a6 0x2e6e24285568a8b) (w 0xac2357c2e30d5d 0x191c2104d6188f2 0x8b454c4421840a 0x2a6626e850a8c8f)) (q (w 0x1804143859d115d 0x2d9423748af8c0a 0x3616044846e96cb 0x135430189671991) (w 0x16ec59786270472 0x178c46d42398c76 0x33266b8828291b7 0x28626b8c9d308d1)))) (q (q (q (w 0x191a50cc71b0f42 0x150435d4d8b84ae 0x7843b64d918d26 0x366e2f083e103c3) (w 0x262a2eec5dd1515 0x8ac006825705d6 0x4dc1e480bf026a 0xa6c51c40bf8372)) (q (w 0x8ae1e383c5052e 0x1b9214bc4a70531 0x2d0214dc47f0906 0xbae236846f081a) (w 0x8562be82150b1d 0x61629181850a4d 0xf1223fc1cf0f0d 0x33bc3b440bf817e))) (q (q (w 0x212419188388907 0x200452c87fa894f 0x994509457d8fee 0x200651e86e28b1f) (w 0x9fa3d1c2c10f45 0x245c6a4427f8526 0x13b43c78c689427 0x1ae635c8a408f1f)) (q (w 0xf1a51ec37103fd 0x10f43b048a39146 0x1ba606886e88ec3 0x3202520c0f51541) (w 0x7c403446b98d72 0x53c20c89d080d3 0x2be0578c8893a3 0x2786332864513c1))))) (q (q (q (q (w 0x118a4e4c8d31391 0x75c5674a5980fe 0x2a2e20e8a9a83af 0x2cf254dc1f70175) (w 0x16aa5a0c1051576 0x2ffc15945ab93a6 0x30fc275426184c2 0xace37a8755166a)) (q (w 0x4a261fc29310a9 0x1db2094caf515f6 0x345c1e34c8999de 0x304c4324d1790ae) (w 0x202c5c088229827 0x323c2b3480b9096 0x329c282834a991f 0x80410285d30c7a))) (q (q (w 0x33660358cd89b3b 0x369619a863f194d 0x329c26f89670a15 0x36d607c84ec9b5f) (w 0xff26dbc9d308d5 0x10f423743fd8006 0x284c33d4db988e2 0x8846d68a4e9427)) (q (w 0x15f41c08878949f 0x1c444a5835d0a2e 0x15f663788eb0daa 0x2caa43cc8d914bd) (w 0x259c1ec48eb8a92 0xf543228d469b5b 0xf542578bce9a8f 0x2d401681f89b77)))) (q (q (q (w 0x21c4dc41f9816e 0x2a0654089a69b7b 0x36fe32084b50c4d 0xf2a6e0c3af1035) (w 0x20126e1c2a70686 0x188a6e2c81b03a2 0x7dc6e14dc78c76 0x1de62a487789b87)) (q (w 0x320234ac69515fd 0x17942fb4aff8d3e 0x32060f68cd28bef 0xcda5cdc69d1735) (w 0x179452c43378d26 0x334e34e8d6094b3 0x207a029c69900a5 0xf4c459419d833a))) (q (q (w 0x10ee34e843a903f 0x28fa2d2c69b0b49 0x226c4624a3f9522 0xa5634e8294918b) (w 0x2422535c69d14d5 0x178c37b49098d26 0x8fe34c823e8def 0x1ae20efc1cf03bd)) (q (w 0xf544e446b98d42 0x28ce3498a329393 0x2a72348c69110fd 0x173c341469f8d3e) (w 0x2a460f88cae90ff 0x17aa54eccef1a2d 0x171450f45eb8d42 0x30d60f88c348b8b)))))) (q (q (q (q (q (w 0x24d2657c6a11669 0x1a6c45749358896 0x1a6e34d8734915f 0x1cd61dc8cef078d) (w 0x9fa029c65300a5 0x177c14a427f8bbe 0x1a5e34b8892852b 0x17122eec69d0bb9)) (q (w 0x1a6434445c587e2 0x1bc14888a28d13 0x28546ce89729127 0x2b2c35648a39862) (w 0x2b2e11f888892e7 0x345e340844b1849 0x191a4c3c9871019 0x5f45434d618512))) (q (q (w 0x12e46d98c7909f2 0x36764e9891c950f 0xd9e1b386790a4d 0x36ce38489811b55) (w 0x2d9e44f8b6708d9 0xa7e36f86fb053d 0x23a21cdc39b1705 0x6aa2b2c3770aca)) (q (w 0x11e0c68187008e 0x1b820c3cd5d0349 0x59441d46df864e 0x210a37dc81310be) (w 0x2e0e439881382ca 0x254e421895310a9 0x21d4422856510ad 0xb4c31445659122)))) (q (q (q (w 0x11ec35d4d5d897a 0xb843d54dc983b2 0x3736187830d1b97 0x2fde65b8bf714a1) (w 0x10d26e7c56710e5 0x20826e8c1cb034e 0x129c4124dd3930e 0x215c191888e894f)) (q (w 0x17744474dd59066 0x376636d81b69baf 0x2942328c4df0ca1 0x1a526edccb704ca) (w 0x159440e4ddd8646 0x2e265c481b69bbf 0x21aa088c11118bd 0x190c61c4de18a66))) (q (q (w 0x11e02381a49873 0xa626f0cde110bd 0xa443e84de387c2 0x379e28187ee9bcb) (w 0x29862948a610a55 0x19aa38ec3770e39 0x41440c466b885a 0x274c5c34de9905e)) (q (w 0x11dc64f4b8789ba 0x1ab26f5c4ab0562 0x8a433982e904b2 0x27521e3c3c7078a) (w 0x19ce1f489a1102a 0x2056552887f07b1 0x222243fc5af170d 0x269642a8831134a))))) (q (q (q (q (w 0x22ba612cc25110d 0x24443fd48af8646 0x566637883f02b2 0x2132488c5d11375) (w 0x2212637c7ff06ea 0xaa469c4c3f987e 0x26d43c5899a9bdb 0x1a0a3c5c7950e22)) (q (w 0x73c4034def86de 0xbe468341cf903a 0x341e6eb886885f3 0x375e36987670955) (w 0x30826f8c1e90fb1 0x33343564c21800a 0x333618e831f174e 0x37ce12480790ded))) (q (q (w 0x13aa641c0ff1905 0x37d63a887031676 0x37de03588d11801 0x37e661884471429) (w 0x34f61ec89a11a79 0x6a2a7c54f19a1 0x1a0c2a4843f123a 0x27c400d4cd18b9e)) (q (w 0x273c18b821e9bf7 0x190c3408dfb0972 0x24442cc895f040e 0x33441ec83ef0b62) (w 0x25d453c491193ba 0x19b6349866c939f 0x1f92349cc3318a1 0x17b253cc7dd03c6)))) (q (q (q (w 0x1a4e53c869303ce 0x376c65b82cf074d 0x101c26842cf9572 0x29e63a18462874f) (w 0x31d2619c4b9153d 0x33465f78c310466 0x37ee3df8cc513dd 0x37f631d8afb1a05)) (q (w 0x7224cdc62d1335 0x69a6ffc0850226 0x1c02b80eb05f6 0x177c4b58c289c03) (w 0xa440378b9e92d7 0x220c1c588029853 0x27144508ad29c07 0x285c5be8afa9c0b))) (q (q (w 0x345a5bec2f505e2 0x274c6a24d178c76 0x111c2208a3a9a8b 0x2bec31d8d450cfa) (w 0x18ee0028b7d05b6 0x25b46ef89130fa9 0x329c6fb8c09138a 0x16742bf85911836)) (q (w 0x21641d6866514e2 0x45c18c863b076a 0x109c1eb83b10676 0x29c656f888a9227) (w 0x1d944254b7d98da 0x2df66368b7d107e 0x27140438a9103f1 0x347c1d441f9850e)))))))))) (q (q (q (q (q (q (q (w 0x72c6238dd1005a 0x293430081f916fa 0x34bc489861d0cba 0x28ec21384410886) (w 0x18ec1da8859075a 0xcec18c82cb0762 0x25b446341f9822e 0xed4604847319de)) (q (w 0x7e424589a1075a 0x30a437141f987ae 0x37441438b7c8597 0x28ec22084430c0a) (w 0x160452685c10912 0x34bc1e98859075a 0xbd417886650762 0x7e416d8b2b0406))) (q (q (w 0xc6431d83b5000a 0x2bec1d8833b022e 0x7e46a28afa83f3 0x846dc8afa83f3) (w 0x74a0fcc1f90052 0xed45d3881d194a 0xa4c3f88845175a 0x1b8c56986db0e4a)) (q (w 0x2c1d68cef1912 0x13b407b8c4483a7 0x21c17ac46f07b6 0x231c27484730f96) (w 0x21bc67788450fc6 0x3224485875703f2 0x27fa274c3b1075a 0x2bac18c45c1994a)))) (q (q (q (w 0x11bc65b80290c3b 0x231c59a84730a5a 0x264c00283ad19de 0xeb467788c708e6) (w 0x7c010861c8053 0x2cd42968029196e 0x141d68cef06de 0x330c4ff40298762)) (q (w 0xa34144861d975a 0x28740ee87f1103a 0x2faa31dc6e30e4a 0x208c3fa89ff194a) (w 0xdcc17383770052 0x13a40e983b50c76 0x7e443788590016 0xeb46778c890db6))) (q (q (w 0xc6c0e940298762 0x7e443788590052 0x187440e40298762 0x2d7a0e9c7f1108a) (w 0x17045d344e98b5e 0x1a541b888230fea 0x15c403a80be8b83 0x1c943f1883d101e)) (q (w 0x16ac343461d8dc6 0x18742e085d10cc2 0xa3414481d3040e 0x2b4c46e836f050e) (w 0xc6c19a8339151a 0x7e443788590016 0x1c9464486db0d9a 0xec41d68cef0dc6))))) (q (q (q (q (w 0x11cc3ab82f483a7 0xeb467788c7174a 0x2114274884085eb 0x25ba19ac5df0bc6) (w 0xbd22e0ca6b08e6 0x203c0dc806b066a 0x21bc42c87e3107a 0x170217ac1f90762)) (q (w 0x21641498b5f0b3a 0x12d431e8626866b 0x7c18a8db907b2 0xc565af85b507ea) (w 0x170640e8afd0fe1 0x35fc2938151066a 0xf6425a850513a6 0x25bc6dc886f08e6))) (q (q (w 0x16d41d68cef1202 0x13a41fa8b5f076a 0xa543ea4335862a 0x14146bf8885052b) (w 0x170230ec3ad07b2 0x35fc18c831b0d3e 0x11cc0a8862103f2 0x109c51d85290a46)) (q (w 0x2164437861d1a8a 0xcd40438c331132 0xeb4677896d062a 0x167427485b5149a) (w 0x16045af83b5043a 0x17142624315949a 0xcd610e8003150a 0x284424e808708e1)))) (q (q (q (w 0x7e428583d70862 0x2d7c2da83f50006 0xc562748315066a 0xcd61d683b51afd) (w 0x25ec18c85bf1331 0x984510801f055e 0xfb42dc89b91b7a 0x145a583d91a7a)) (q (w 0x1ee40fc83b1075a 0x33ea130c3150afe 0x74c0c286650746 0x25043228bdb09aa) (w 0xcd41d880051a8e 0xf5418a8c6d03f2 0x7c4c942af84c2 0x176452182f4893b))) (q (q (w 0x1b8c10286db0e4a 0x33bc44582db0eda 0xec40028859075a 0x31b43dc81f9066a) (w 0xc6453d82af062a 0x293c130849d0afe 0x28ec1578b470b76 0x7e419a81d3062a)) (q (w 0x74e1da831518da 0x2b8428583d7133d 0x74e18a81f903a6 0x307c29b857d1035) (w 0x3ac18c81a3056e 0xec452586631a5e 0x2d842bf860114a2 0x109c2208443066a)))))) (q (q (q (q (q (w 0x23401081fb083a 0x13fc24f89e300d6 0x2f3451d8af50a06 0x4944ef8be11742) (w 0xc541d6800503a6 0x74c2448af483a7 0x231c18a8c6c83f7 0x11cc0fd81f9066a)) (q (w 0x74e1d68cef03a6 0x110452882950ac9 0x199457a89e30b3a 0xc644b4861f00d6) (w 0x7ee25c84ff075a 0x8245298d990505 0x1b8c59a81fb0df2 0xec41da84b91192))) (q (q (w 0xfcc4e283ad19de 0x11cc51d812513be 0xc540e988a10052 0x7ec4ec84c483f7) (w 0x4945f084731476 0x74c450802909fe 0xeb467788c7062a 0x7ee18a81d31142)) (q (w 0x33bc0fd831b1c09 0x7ee18a81d3075a 0x21c130c1251741 0xc5445081fb0052) (w 0x7e2014c85903a6 0xa601483350a06 0x22cc46987611791 0x2f840e5802d010e)))) (q (q (q (w 0xed460441d3822e 0xccc69a41f9875a 0x3a426e80ae83f7 0x18412f80b311a6) (w 0xfb428440af963a 0x864018802b01d2 0x10d40fd80af040e 0x21c01681d3076a)) (q (w 0xa41d681cb03f2 0x26841ef40af822e 0x74e09289de822f 0x33ba057c0af0669) (w 0x30f423441f99ad2 0x16c026805483f7 0x1360418a230852 0x2b4a02dc3ad0869))) (q (q (w 0x338a10cc2930bbe 0xa563ac87510e4a 0xabe5ab89e70c4d 0xb6e0b780810391) (w 0x2d9217ac90d0d29 0xfc45938be70bfe 0x2cfc0128ba0862b 0x6a012cbe70e12)) (q (w 0x229a199c9d3109e 0x47450f433581ea 0x2340458009097a 0x7b416d44c59b56) (w 0x164406984f885b7 0x2f9a274c6230c4e 0x17c446f45098412 0x2eb466145378bde))))) (q (q (q (q (w 0x7360e68d428acb 0x318a2bec0f5138d 0xcb456945b58a9a 0x31c28c432d851a) (w 0x1db43af815f1152 0x51e0f881468b77 0x34aa2e0c4c90e65 0x1cfc22f45c584fa)) (q (w 0x14ac293841d0a5a 0x1d9c56085228bdf 0x6dc69086d3083a 0x1a0a2f7c5ef02a2) (w 0x245c5c045f19586 0x9642e6461d9a92 0x1176288845c84b3 0x34aa288c52d0d35))) (q (q (w 0x1014323461f8646 0x14e414d82b08c43 0xddc39185771216 0xcc434d429b9606) (w 0x191e1e987c08c77 0x2b72330c15b0ff9 0x19ca331c8870972 0x14c4372467387aa)) (q (w 0x11742af469f8a5e 0x118c10a841e88bb 0x15bc37286e708ae 0x232c22e847708ea) (w 0x3224347875f1216 0x8561f084a1094a 0x5bc64084e11c01 0x30441df89ee88af)))) (q (q (q (w 0x5a603c824902d2 0x1a7c28984550abd 0xa6400c83dd0d46 0x1d9c3ab875f09d6) (w 0x1b8c487876d02d2 0x345c44341698d42 0x5a40b382cc87bb 0x274c22b445d8d42)) (q (w 0xf641f48d8488af 0x9ac1ad44a191a6 0x2bd2350c2c117d2 0x2f5c44346e78a96) (w 0x1fc407c88328e7f 0x1a6634c82b08ec3 0x7e206dc0db0a4d 0x1c0c36441f98d3a))) (q (q (w 0x28bc19f85808d3b 0x221a19fc3ad0b5e 0x15e430885818c52 0x2bbc2cb4579893e) (w 0xde415e835c8c53 0xde64818886857b 0x23323e0c01b14a1 0x17fe2ca846f0bfe)) (q (w 0x221a464cdd90ed9 0x73c0ee49039842 0x7e4422885711c2 0x179403f88c89227) (w 0x281441d48c983f2 0x245e464886b10be 0x20c24b4c1f91671 0x3164442496f8e9e))))))) (q (q (w 0x10b45768da09327 0xb0413b88009333 0x221a13bc1f90f46 0x18fc44344b98972) (w 0x190e32188868c7f 0x221a311c623110d 0x182c32746278c4e 0x200647688868c9f)) (q (w 0xf2230dc61b110d 0x7e41e143c983f2 0xb6630582d88787 0x12aa158c1f90561) (w 0x190444344ab83f2 0xc83 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,1094496220117393614),(18,8523413693780991590568),(20,136903090692231),(24,6752269527285920596103),(35,4462669911486872350414054800654482),(38,936862535705043083),(41,126456119214201),(45,100615918420001),(51,9334975834338937225364),(52,61661563205473305934012554),(71,7674777888648294695046),(72,510079659085119510680716787846),(73,113260302041231),(74,963870386419859607),(87,113811735502881),(95,435608955239042165295211332876884611612682),(102,8117414157133615882380),(108,133605830647955),(109,990912326558498963),(118,121508719665298),(133,25993897478173524536410118),(136,64986551913254707258335368),(139,74962293182698312127078598),(145,105563317993505),(148,9187397369902893514886),(149,1540278906819895321),(151,1540294300586926150),(163,544756487922148345432622899340),(170,1841989291971141638),(172,8043618172539943247899),(180,18278730856742878284272524070423371794),(181,27202970889757340920266758),(194,66499000698567076326113426),(195,5111711971772808855189187672096916),(196,120407194820742),(199,105563586428961),(204,62871116281940435107168392),(206,120960977617035),(215,1085481322938507406),(218,1288047087694594070),(219,1288047087694594062),(220,1288047087694561294),(221,1288072926217846806),(222,1117019163707097216),(223,11806425149669825052697),(224,1139531115805270173),(230,1288046537804562449),(231,8855148809891133005857),(233,968389382498607239),(235,1288065229636419601),(238,4722861914566810796064),(239,316932297278558078622482178062),(240,576521231281995798),(242,1581114),(250,66498041368780108440174737),(252,129),(253,995415378376646854),(254,7464818089662154145023577603678253),(255,222104838832168),(262,3800263490556664102922),(263,11437526317883373985814),(266,55499163363610038131991249900016361505),(268,576522879072927776),(269,1044962120432017577),(277,960738189273935717818408632337),(284,9335174031211085840553),(287,544999332760715296),(288,128105521250476),(300,4132561606655254863912),(301,4169450600000951689248),(304,968387731620216967),(311,86744523027300971893227546),(315,34760675863359421203791887),(319,1360149214235279398),(330,849265557188229541828342775840),(331,846778493143672122828983975942),(332,188022327492678),(333,960680160723661546297292488721),(335,33852284366665173325643792),(343,614091709883496945490031198354),(344,23622975520),(345,66194370797596881138745366),(346,3099395317538511470598),(350,11585073224685896048666),(354,13651113095329265180691),(357,4722861914564931608593),(358,4722861929412298424346),(359,626472924476808984062875590812),(364,819754100241612915),(365,716158662482206859),(372,114859759342597481028821024),(373,121509995208846),(378,13023964301730452537376),(380,139102986379445),(382,136904768463029),(394,72846304045475188767637681),(395,8892371093253520957623),(402,9298086840439994327101),(406,4722861914565535596569),(409,1094501717876883671),(410,86441553675610017862246425),(411,193522435842080),(415,9298280541963484143797),(418,139104932995265),(420,1121530463137374361),(423,1116994424628682904),(435,9335156003616356540603),(444,1139547609016713330),(449,12886179873),(455,1139544860908855483),(461,1139544311153041589),(467,230281330858954635311359008774),(481,1441187618913452080),(483,7870515857365493512154195773849632),(484,1441187618644951072),(486,316947410437921443199033393184),(488,216059672625224),(494,1139547608681250930),(495,74962293182698311858643142),(498,103375185354134245290983430),(499,14462706768234112671750),(508,8560329705974331457736),(509,8486470663288824971398),(510,1035945575932190859),(522,132506990485680),(525,128103306305670),(527,27506272503543844001349638),(528,1139547611030061237),(538,105563720744993),(541,15200626083972870701088),(555,63172277749126624051339403),(558,18278751149057513518244026639180029985),(559,12322920481182758551566),(560,12322920481182758518798),(561,12322920480632667160590),(575,96718788228419618752159773),(577,27918860398),(587,995410430440046736),(588,131955422773392),(589,1585329197416046624),(590,114363102060679),(592,7933054828629254725777),(595,9150449853955188408377),(597,23623073824),(604,120410953375858),(610,8966158069548493430943),(614,10552465401716840595487),(616,28110329535413350150782982),(628,73753441163577923699622035),(629,188022327492630),(630,188022327394326),(631,1540278906820018198),(644,1040455773166624807),(648,76469022698138223675637792),(649,1558296054712647754),(650,1558296054712647706),(651,1558296054712582170),(652,1558295504352788506),(655,14832722075),(667,4464634545524208705568),(674,1139547611030315221),(679,1139544310683238557),(683,1585337443753263136),(684,193521630052369),(685,576521231550119965),(686,55010220384028987591221262),(687,193522637176912),(688,1855549572299366432),(689,34760011924705551143452694),(690,435582698625236506348740110273687230554118),(691,10551947470165694996494),(692,12322888959833657655327),(693,3210048751038095417370),(694,576504185160458262),(696,4722861896422922567694),(697,316932297167877614730114940942),(698,16926990841650492131688462),(699,414366903872913440),(700,97863179329587),(701,1000367381845531651190460612648),(702,10551893424771143295001),(704,124258908258418),(707,76473708761179823164465352),(708,111829918476953286232129607),(711,15906611389),(722,11806461178465904492561),(725,16175046832),(726,7302553858654636839461814853238822),(730,1139531115805499549),(733,38689684921232599860633619),(734,34759827421229969580310534),(735,626472924476808980763803721880),(736,224314666877000),(738,274848985256260000613321138191),(740,1117024664419754112),(741,9335174029560409325768),(742,4132561606655254822952),(745,1121528812594897041),(750,7583948832),(757,544997681681334304),(758,981890282352779328),(759,4442367676705900554255658402439182),(760,9335043406478376927403),(761,12885172255),(763,1504246261309030431),(766,963870386419859479),(767,614088083290492036487918715022),(777,869298643475431581),(780,7504798598752878630140239046606888),(781,134705409843314),(782,37781108803955435071840270),(783,36573216069575573567225887),(784,33853797224876791600390188),(785,134155586912370),(786,1085484072322023622),(787,134154512908402),(788,1044962122311057585),(796,61479310120983581738122350168600051751),(797,76472675203013759916572697),(799,136905640812658),(800,139104664330354),(801,139104664068210),(803,9335169526511208890573),(804,1139545409590984885),(805,138555110105330),(806,9335169527061367193780),(807,1117027411990839411),(808,138555110105268),(815,10469744731),(816,7084252335878412132379),(817,777500097263769103972054827067),(821,986402131270672523),(822,563013732478582876),(825,1085485721589457035),(827,563016481593212984),(829,10551803340134145040406),(834,1085487920612253835),(836,544996034158518301),(837,8929210537655454359691),(838,12322920480632666726414),(839,28455207022),(840,4612231017210392838176),(841,8043645193037928054817),(842,11806479192865622130720),(843,66528037625912),(844,193522167316512),(845,76472675203013759916769312),(846,2547993),(847,213311497658440),(848,777520040665260331767880409137),(849,213856219643910),(850,8486466158039661658246),(851,216055242899462),(852,216057524879400),(853,218254266155014),(854,213308745809960),(855,34456636623030742931537938),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,3449143),(860,4169450592853186543648),(861,576521231617622048),(862,3547451),(863,13688047119174080364604),(866,1540340481685938263),(869,3449113),(870,3514649),(871,3547417),(872,2398310943702107897862),(873,3383583),(876,344402313536241508678005260225543256924174),(877,3514655),(878,4722861909618672943126),(879,4722911482203613880345),(880,576527280542433336),(881,28992077934),(882,213310893555784),(883,1121517817948725405),(884,120960977133715),(887,3186987),(889,2140020494574620327942),(890,28186771566),(891,576517380843585550),(892,3547439),(893,8043708259925788049435),(894,3186995),(895,1621356895795740712),(897,3383607),(899,10588931028657937719318),(900,8523413693780991590534),(902,3547447),(903,3383611),(904,3416379),(907,1693419988129865753),(908,282266651374322594358569009170),(910,316950432973831394360954322976),(912,986402131404865678),(914,3547457),(915,3187015),(916,160950038792310310146978955270),(917,37480131907821365445066780),(918,3318091),(919,220457719136328),(920,222656742391880),(921,224306009833544),(922,1441187618913386528),(925,11806479192865622130736),(926,3320756248072293531654),(927,1017933926738837618),(928,3481935),(929,3514703),(933,3187027),(935,10551929453568162258970),(936,3383639),(938,3449175),(939,3514711),(941,3383643),(942,1292583126337929242),(943,3514715),(944,8855256894083166822423),(946,68726859456544),(948,27918336110),(950,28723642478),(951,4722861926662109847583),(953,76171477306276165937881288),(954,222653185146895),(955,3449191),(956,9335169527061702992077),(961,1085494518957547718),(962,4132561611054912176177),(963,96718788228419618752167965),(965,8458391268877788209022059355234330),(966,576517380843634702),(967,34759827362673827502284822),(969,113810124980367),(970,3416435),(971,3449203),(974,1085497268072161446),(975,132505983885488),(977,38689869474233485082574874),(978,4722861914566542229521),(981,34456525915544701768908806),(982,76473561092630749182853276),(984,4612231017211601059900),(985,55616491349509745386070151),(986,7584055375),(987,3383667),(988,8486488679886492393677),(989,103375628089504463476916294),(990,86441553801710807428620317),(991,4722861911817964634138),(992,76473745663678469111472334),(993,1139544310817661106),(995,1035927979517337616),(999,927847086018904097),(1012,66527836110880),(1013,1044962120432033961),(1017,1116998270905163831),(1020,9150404801458388541468),(1024,842271545871089778),(1029,708177871660773688811612012558),(1033,102260688543771),(1034,9335137985368885264541),(1035,8486213926214093299735),(1039,14430052505),(1045,8486186851288941322263),(1054,7896044219949998620695),(1059,83566574952471),(1063,8523391177432659263695),(1068,1499200),(1075,1067474072664383642),(1078,8043744286519219970071),(1084,15975862254816424230944),(1087,1121528813870358728),(1094,76472638732920062094139546),(1097,38688024574631287741169681),(1098,767595368392434643754484768818),(1100,131954281414705),(1101,131956832059503),(1102,14228791499),(1103,113813011112078),(1104,16108011631),(1105,5111783787710920978880936709324945),(1106,1080990366620844071),(1107,10551947470165694996502),(1108,4722861896422922600470),(1109,3449209),(1110,3088705),(1111,596758433233301089616807780384),(1112,12322920488329584156742),(1113,14430077081),(1114,544999331955408928),(1115,188571613405215),(1116,1693419988130340967),(1117,4722726788434101485590),(1118,616566985867709920896671506464),(1119,3088695),(1120,616566985867709920896671514656),(1121,103375185313601849316196424),(1122,827016490278240978391219650574),(1123,70376126808096),(1124,43432857034778),(1125,3481959),(1126,1117024664621293736),(1127,1117024664487215302),(1128,116562125701262),(1129,116562259992721),(1130,954876934080757899),(1131,990912328638808198),(1132,3547423),(1133,1360143716006101034),(1134,1441214007528063008),(1135,544999333566218272),(1136,8855301932278463569979),(1137,114363101986887),(1138,66528239034471),(1139,599232500292500697545736077446),(1140,10551947473466041819150),(1141,9335142492817743012045),(1143,8043712770668483002454),(1144,1044962120431689863),(1145,11437526296992653131814),(1146,1094495670428672206),(1147,132506722082992),(1148,1288059732078305294),(1149,837771247731761298),(1150,2629947),(1151,10552519508134287638559),(1152,1040449725315334286),(1153,8486470661086043594866),(1154,4722659249832853684241),(1155,106115288629401),(1156,563013731270230048),(1157,3514721),(1158,2892097),(1159,27717009518),(1160,76473524293739636361691324),(1161,594269254159224484082467323952),(1162,4722780864068645896224),(1163,623987673857896919474481913882),(1164,87421711769734),(1165,3099395317540793450536),(1166,1040449725382910154),(1167,7637672709877644050571),(1168,1139531116141191322),(1169,3481903),(1170,986402128183541899),(1171,316949224343213723158590046230),(1172,4464634519132641361952),(1173,215421213946507966182341214239),(1174,316932297130984129881297854486),(1175,4464607497534541529120),(1176,64382089016960390979043464),(1177,16926990787607296603275286),(1178,71636935409356817899446294),(1179,4722659247633830428689),(1180,3088727),(1181,2547999),(1182,1292563332980850710),(1183,7896026205551691227270),(1184,139103053766856),(1185,2892119),(1186,3416445),(1187,986402131471908998),(1188,1139547611231699122),(1189,3416411),(1190,3357699279667662995482),(1191,121510666248348),(1192,563012080190840864),(1193,1135012671697158205),(1194,8486340029205837258813),(1195,138548934615101),(1196,113262583472192),(1197,963870386017198219),(1198,4722758340022389440534),(1199,132505111175335),(1200,16107036775),(1201,8486340030308973068315),(1202,576521228664520742),(1203,16174882992),(1204,1441214007528095800),(1205,576522881690370096),(1206,1966191),(1207,10552357313124948500506),(1208,11806492703664302718993),(1209,5128429063863818928134),(1210,1135039612752240809),(1211,9335137990317962666160),(1212,9335151499467107565724),(1213,864792845160382608),(1214,986406530055766216),(1215,576527280139731000),(1216,127008760782983),(1217,118208171532426),(1218,113812742193233),(1219,7084369466306188484638),(1220,1135043461982617789),(1221,1918659564040838266886),(1222,13872528070710057934904),(1223,105561236906039),(1224,136352327213111),(1225,136355549855849),(1226,38690090808156164995727385),(1227,316932297315501115712523730970),(1228,8080619774019407945867),(1229,916113412467674390415538610231),(1230,1044962121573064870),(1231,9187514496482379686092),(1232,132505379938511),(1233,13208364209366475784247),(1234,96723216019022086517686304),(1235,1139531116342493384),(1236,109411541598346),(1237,136355885498548),(1238,1445686270402904086),(1239,139102986403957),(1240,1094495670428459155),(1241,139104060407989),(1242,11585073225236054728730),(1243,8375758671996754477194),(1244,1085481323139809415),(1245,1085497268072218825),(1246,1396172513092231218),(1247,132506722107441),(1248,131955220938833),(1249,164380478373928),(1250,131951059542065),(1251,1288072926284996630),(1252,1040445326866129038),(1253,1094495120404332698),(1254,1040449725315760270),(1255,9298244507666356797617),(1256,66800678634040638034854036),(1257,1810641),(1258,1085485721589465289),(1259,113263322407050),(1261,9150670557827942711496),(1262,16980254908),(1263,968389382498336903),(1264,9335174025161289031864),(1265,121510196502728),(1266,1139544862251253964),(1267,136355885326525),(1268,1139547061408858332),(1269,4722861928861602676762),(1270,13826056343),(1271,4722861911817964568602),(1272,8523377664984039940300),(1273,1094498968963555482),(1274,118211594494102),(1275,819734300642762767),(1276,1585333594590093344),(1277,576510782163099670),(1278,120410617782426),(1280,9187564043226314358990),(1281,132505110650929),(1282,4612095881731566207007),(1283,544997681681326112),(1284,127007620407462),(1285,139104597278893),(1286,990912328639299788),(1287,16926990841650492131713038),(1288,981899081869263046),(1289,37781108803955435071840278),(1290,1121528813870252208),(1291,139102986346675),(1292,124528251687765580307496985),(1293,1135039612819579088),(1294,62126769537056),(1295,1040449725517127830),(1297,114363102093451),(1298,4722780864068645552154),(1299,2878034390303264292870),(1300,26296202859679909463449626),(1301,1085494518957400233),(1302,76473708761179823500034248),(1303,9298280541963484414134),(1304,38689869474234035106930714),(1305,68726858973213),(1306,123623216985036756824997898),(1307,316950131222090942203613208608),(1308,14315218372491477352488),(1309,114363102478471),(1310,14905261979072161218600),(1311,8486466158589753491595),(1312,316945898874669916708350976025),(1314,37481017459623294560436276),(1315,66196141802131443171983382),(1316,1121523315976364201),(1318,1040455772629557383),(1320,1139547611231781084),(1322,1121529911972389045),(1323,9187442435589269823671),(1324,1504245711217672223),(1325,74961333870937287085711431),(1326,9298276039463033012434),(1327,10552519497145816055840),(1328,8929210537655118545042),(1329,11437373169657520209951),(1330,1139544312226996437),(1331,1121528814205984976),(1332,981890282352754721),(1334,86446239720617418101612566),(1335,14631461015),(1336,9297654444846712487968),(1337,86446239720610821031845910),(1338,12886196257),(1339,72846488431799445993488416),(1340,15827801854637481967630),(1342,4178636939805184104245473610817558),(1343,9298280541963484373200),(1344,76472675644421508376887484),(1345,626470506182420868841535438992),(1346,118209782145162),(1347,8966158071747717619862),(1348,1040449725516931207),(1349,120402764980251),(1350,4722861914566810861600),(1351,495431697165647903),(1352,544756488992145071750031548561),(1353,1139531116543705242),(1354,409863304178434077),(1355,103674724075314191601696800),(1356,121510397804696),(1357,62871263855890825760309384),(1358,792357796324581029851909455904),(1359,118211594018951),(1360,38689684921224353523425302),(1361,931039717589282765553613455432),(1362,139103053611165),(1363,1085466478122434705),(1364,132503232192657),(1365,1094498968963309715),(1366,1085494518957662409),(1367,1121523315976626377),(1368,102266997989522),(1369,931043344366755122988932989012),(1370,1139544311555875029),(1371,1044962121573015718),(1372,1139544311555612853),(1373,1292580927314640918),(1374,299601136654793800024525520911),(1375,138554640228553),(1378,990912328638914717),(1379,116008611299462),(1380,8892371099301170544844),(1381,1116956485436768288),(1382,1139540462862295195),(1383,1288047087694561297),(1384,8523382168583667310797),(1385,4722861914566542360608),(1386,968358042658750598),(1387,118207768879242),(1388,63475173277808086433841299),(1389,8929215044004330766538),(1390,777500098112323837167787278395),(1391,4612181450124486377504),(1392,14631428297),(1393,1360213543517290510),(1394,120960977158219),(1395,73148129640483477639512268),(1396,139100906021032),(1398,121510733349021),(1400,1139544862318362829),(1401,132505379938449),(1402,16711868620),(1403,1121523315976560841),(1404,2176963526717664985094),(1405,16711778457),(1407,1441214007528095776),(1408,1094495670428213395),(1409,11806479192865622065184),(1410,1139547610493149365),(1411,1139544860908806325),(1412,1139547609687875765),(1413,13208918155969268596774),(1414,85765866643483),(1415,139100905865373),(1416,132502963167313),(1417,66496823744058005491163275),(1418,616567892931486965282325020870),(1419,130306826453197),(1420,1139547611231641815),(1421,118211594469399),(1422,53199119357155448965939336),(1423,986403230916870298),(1424,1139544862318100653),(1425,76473745663681218024734920),(1426,76473745663681217957617864),(1427,1044962122311327951),(1428,1116998272919207993),(1430,932325396946477190),(1431,1139547611231748280),(1432,986399382491603098),(1433,936862535235281035),(1434,70376126906400),(1435,30830707804499984368852998),(1437,93696068076206599713513494),(1438,10551929453568162258958),(1440,26297162157928485549760526),(1441,1121529913046376658),(1442,1121529913046393045),(1443,1135039612819472587),(1444,9187564043225576104141),(1445,9298280541962209190092),(1446,72845455256526777952116878),(1447,1121528812326559913),(1448,16644751565),(1449,86441553801713007995387935),(1450,119861197529289),(1451,851282596369686674),(1452,954879131560116373),(1453,7626502961104250170341420549374024),(1454,1499166),(1455,1044962121035997319),(1456,133055538421906),(1457,1040449725315375251),(1459,1067469673812541582),(1460,1121530463137489065),(1461,76473708765688919074701484),(1462,8117553784115227156620),(1463,936862535436583047),(1464,1540294300586926102),(1465,5903674262249538740366),(1466,11806479192865621934097),(1467,11806479223652350337056),(1468,37783396492972694723559456),(1469,27808651550416138681237526),(1471,1139544862250991793),(1472,10551803340134145040398),(1473,119859249930267),(1474,963857191877664907),(1475,132506722214088),(1476,4722726788434101485582),(1477,1121531013564825808),(1478,9335174030110165172429),(1479,11437499272096353927190),(1480,28110587807869520008265734),(1481,116009685147786),(1482,2140056523923073073162),(1483,716152614832693382),(1484,4722888963655721435186),(1485,1585329197415661585),(1486,65894168840374084862853258),(1487,1072094763705943442778539417614),(1488,968387729405624455),(1489,1842004685268148230),(1490,235302870851615),(1491,213309618290737),(1492,9298276030114096889970),(1493,1824007878944710662),(1495,222105711312945),(1496,16309305557),(1497,119861130453138),(1498,119857236893723),(1499,2878034390303264333830),(1500,106115557032093),(1501,56825306493165181198278796),(1502,1121529913046163637),(1503,1085497266528559277),(1504,8523382168583599734931),(1505,8523382166934332252302),(1506,76473081472792229632860314),(1507,86871888756769),(1509,936862535235281031),(1510,968388282986668167),(1511,1139531116342476954),(1512,986403781008212107),(1513,571996609764141094017264181270),(1514,130304208887976),(1516,73450582456316567458594962),(1517,1139543210836074669),(1518,1040455772025569414),(1519,124808999886995),(1521,127007083511974),(1522,986406529988247702),(1523,1040455773166624934),(1524,11437499272096421175334),(1526,9335146996416699236506),(1527,1121528813870399654),(1528,1040445877024710791),(1529,127007486189734),(1530,8043712773423704948874),(1531,9335174031209676570792),(1532,1859699),(1533,1049465171377447046),(1534,126458200121478),(1535,1121528814205796553),(1536,113260302041103),(1537,48362899542837422411882630),(1538,1540278906819895327),(1539,62871706577752443885592712),(1540,105563720646689),(1541,1121528813870252205),(1542,8855274911783164182555),(1543,26296202859679909463449614),(1544,8782600304279088732794036334772238),(1545,1080977173152120881),(1546,927847086958313487),(1547,164378196393990),(1548,133055739748507),(1549,8523328107792261324935),(1550,995415378779332754),(1551,138553096110173),(1553,1135043461848514770),(1554,1139547610761625714),(1555,1139540462124204220),(1556,130870942835198173093552145),(1557,1558331239084736571),(1558,27808651527885493341773846),(1559,1085466478122467473),(1560,1121528814205984944),(1561,1094495120403849351),(1562,596734554919356978718689050764),(1563,1139543212715114672),(1564,1139544311152943261),(1565,12886147105),(1567,16107700273),(1568,981898531710288010),(1569,66527836209232),(1572,981890281547448353),(1573,14362976408),(1574,1581110),(1575,1121528814205788361),(1576,864776894657339417),(1577,9298276032309361516649),(1578,1085481323139948679),(1579,927847086958428193),(1581,1135039612819472525),(1582,9335169527061702738093),(1583,55616380669045303061651592),(1584,1099011914909573335),(1586,9664208929),(1587,995413729243398294),(1588,11437499272096421175318),(1589,1035941176207327271),(1590,1884271),(1591,7600923335263932358715),(1592,1117019163639873575),(1593,8154253602084701175944),(1594,9187564043226314096808),(1595,1085495067438088337),(1596,1094495120403939478),(1597,12886081569),(1598,11437373169657520111647),(1599,6125560065549484678394083299966982),(1601,11437373171306787553299),(1602,968358042658816138),(1603,5111707026057354508643886771110033),(1604,28724166766),(1605,15435489319),(1606,1139531116342124698),(1607,38689684921224353523425294),(1608,1687663),(1609,927847086824210465),(1610,2892057),(1611,8744693534779314937998),(1612,4722861895872831209486),(1613,222659493994568),(1614,91284894135800281652625446),(1615,224308761436232),(1616,1040445877024596103),(1617,62871780292669494613074056),(1618,1751932692720738310),(1619,1121530463808970936),(1620,8966135553199758000274),(1621,4612104892778641981480),(1622,1751930493697449994),(1623,60479314075680),(1624,136904835883177),(1625,1558295504352665629),(1626,8117526762517664342156),(1627,1139547611231649980),(1628,13023919262985399754778),(1629,1121528814205984849),(1630,1918659564041710747663),(1631,1085495067438227601),(1632,1396182408629731369),(1634,265742618007527463),(1635,459421591307386920),(1636,11142914363603357581326),(1637,9335174032310597722319),(1638,960732748443412460455709827110),(1639,950361788171845811),(1640,9187564045975429071030),(1641,193521630437408),(1642,9335174031207529119901),(1643,1085494517279621265),(1644,1950137255880548374),(1645,1544752266454679566),(1646,62870046267198069988769932),(1647,562999985160052753),(1648,1135043460169924701),(1650,1085494517682217105),(1651,230281935322067132098109628426),(1652,100063678832697),(1653,100061396852759),(1654,8154397743114857177230),(1656,13208332681419566997559),(1657,13824679951),(1658,1121528813870096557),(1659,1932107468168159302),(1660,12765664862997775466522),(1662,15436726383),(1663,1824007878944710671),(1664,136343804387383),(1665,9187577548526832779416),(1666,1121528812259319953),(1667,1117024662808625184),(1668,139104933027954),(1669,8486484144393913065499),(1670,16107815023),(1671,9150404794861318774800),(1672,1085495067505229969),(1673,927847086018789391),(1674,1135026962529230864),(1676,1094495670428688586),(1677,138542827675707),(1678,9663930383),(1681,157785757728790),(1682,19647221518752542554808326),(1683,117651435413527),(1684,1121498023584923801),(1685,26296534905579585715617823),(1686,8117553796213345206475),(1688,72845418363038630533013646),(1689,321263112565330333312722423503567937839244),(1690,55617266144289887205113992),(1691,76472675473257231524511897),(1692,1085494517749383337),(1693,76473450488742895968469198),(1695,1139543211641249949),(1696,27506087995559712257204238),(1697,1288047087694594065),(1699,1139547609620979900),(1701,16106659889),(1702,1693419987324641335),(1703,16106790991),(1704,7711459685072970612876),(1705,9150512907648506642489),(1706,1292566082363932698),(1707,1932092074401251350),(1708,1135039612819316912),(1709,16913219677),(1710,1094498968694907027),(1711,1824007880823758854),(1712,33853797224871844670505009),(1713,1085497266461343889),(1714,1139543762806513837),(1715,63172277740117775260721295),(1717,1035933478015516705),(1718,9663946783),(1719,927843788423381007),(1720,121509928059078),(1721,837748699420696607),(1722,72845344589573134576918664),(1723,1288061931101593622),(1724,66496823744058005826723980),(1725,544741980111323183732053065862),(1726,105563317084191),(1727,105563720712225),(1728,86871888822305),(1729,1135020366264770638),(1730,936862535235395729),(1731,8560181065193173598266),(1732,869295894763380881),(1733,33853797224871844402069553),(1734,34759975013187609233186838),(1735,1040445323107950673),(1736,563010431929810973),(1737,7121271971551621914777),(1738,72846304009446391815987376),(1739,72846304009446391748763793),(1741,576517382991372310),(1742,1040453024387555530),(1743,136353200799896),(1745,9150666051479267893455),(1746,9187573055923462529205),(1747,9150553451042148909206),(1748,864793393237540897),(1749,1040449725651345550),(1750,132505379897520),(1751,75264524642103368145567896),(1752,10603733025),(1753,8523413693781327339702),(1754,1540278906014588953),(1755,995409330659967118),(1756,113813212414094),(1757,1139531116678127770),(1758,1085481323139833991),(1759,1139544311086096562),(1760,1581086),(1761,869298093518168209),(1762,10604478497),(1763,1139547611231699154),(1764,4722861929411492700177),(1765,34456525938062699905761286),(1766,6287829244992428595538186706436102),(1767,10552519427318371049486),(1769,9150449851754554531870),(1770,9150666030035837517881),(1771,157788509274144),(1773,1139547611231649965),(1774,96718677800160054364004384),(1776,1135026966689980494),(1777,1540287703248683087),(1778,981863889644298289),(1779,16711868440),(1780,8486322015906839584791),(1781,15054128501592961966112),(1782,1085494517749522601),(1783,139104060407869),(1784,1116971880478679073),(1785,4722830397065933545483),(1786,124825907931285499985453078),(1788,1121528813870227632),(1789,38689684781612766618509338),(1790,76473745663670222505738424),(1791,5903674260600472608903),(1793,9298194926832661831741),(1794,72544035327740376324177952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196a32cc1f90cb1 0x7e432a465b83f2 0x195e0fc86568cab 0x221a258c4b1110d) (w 0x182c26144b5896a 0x131e30584c68987 0x221a25fc4bf110d 0x7e42fa44bd897a)) (q (w 0x19be0fc866e8beb 0x157a2abc1f90aad 0x7e4338455f83f2 0xb7630582dc8ce3) (w 0x221a16bc60b05ad 0xb4c443463d8c7a 0xb46168888685a7 0x17e21e2c1f90789))) (q (q (w 0x7e42b845f983f2 0x15ce0fc85728ae3 0x26aa476c9cb110d 0x7e44c649ab8c16) (w 0x25760fc895c931b 0x221a4e5c1f91669 0x297444349d993e6 0x1b760fc86dc93e7)) (q (w 0x22ea4ffca51110d 0x295444348bb83f2 0x28960fc8a249443 0x221a3b7c1f90edd) (w 0x7e44874a43956a 0x1b860fc86e0921f 0x1b8a525c1f91545 0x7e437a46e383f2)))) (q (q (q (w 0x1da60fc87688deb 0x1a3a3b6c1f90ed9 0x7e4559468f83f2 0x29465328886949f) (w 0x221a454c1f91151 0x182c5734a53968a 0x297658c888694ab 0x2b6a532cadd110d)) (q (w 0x2c944434a6b8c16 0x27a630589e894f7 0x221a551cbb1110d 0x7e41e64ab39602) (w 0x2ad65ec8886879b 0x24b2463c1f9118d 0x2ef4443492d83f2 0x2b0e5f688869583))) (q (q (w 0x2f4a56dc1f916b5 0x182c60c4add83f2 0x25264a4888695cf 0x1aea575cc61110d) (w 0x182c62e46bb83f2 0x26560fc899495df 0x2daa326c60b0c99 0x2cbc4434afd8c16)) (q (w 0x1efe0fc87be9603 0x77258ccc79110d 0x32dc44341dd83f2 0x2cae66a8886964b) (w 0x221a55ccab9110d 0x7e40fe4b2f9952 0x26c64d8888683fb 0x27ea4b2c1f912c9))))) (q (q (q (q (w 0x7e44b849fb83f2 0x1e360fc878c92e3 0x27aa2b6c1f90ad9 0x7e44f749eb83f2) (w 0x24160fc890493df 0x28c249bc1f9126d 0x7e451b4a3183f2 0x2cd63058d64946f)) (q (w 0x25fa2dfc5bf110d 0x7e453e497f83f2 0x1e960fc87a494fb 0x221a2e4c1f90b91) (w 0x1f0c4434aab9556 0x2a860fc8aa08f87 0x1de2523c1f9148d 0x182c47347798c16))) (q (q (w 0x24560fc891491cf 0x1a2a0dec1f90379 0x364443468b8c16 0x6e00d888681b3) (w 0x221a37bc1f90ded 0x346444348f591ea 0xb360fc82cc9673 0x2b4a59fc1f9173d)) (q (w 0x7e46084ad383f2 0x2d6e6e38886968b 0x11fa591cb23110d 0x8e4443447f83f2) (w 0x77e0fc81de8473 0x29023d1c1f90f45 0x7e43c34a4183f2 0x2fe0fc80be8f0f)))) (q (q (q (w 0x366a115c1f90455 0x7e44934b6583f2 0x156e0fc855a924f 0x3262159c1f90565) (w 0x7e40f04b6b83f2 0x2df66d2888683c3 0x192a451c8a3110d 0x182c475464b8c16)) (q (w 0x2d863058b6091d7 0x2e62543ca87110d 0x36fc4434b9983f2 0x224e0fc8892973f) (w 0x29825a1cb43110d 0x7e45c4460b8c16 0x2e266ed888694c3 0x221a1cdc39b110d))) (q (q (w 0x2fdc4434bad9872 0x2a360fc8a8c9763 0x1b7a38ec1f90e39 0x7e464746df83f2) (w 0x2f260fc8dea977b 0x375a5e9cd5d110d 0x7e41e34bd783f2 0x26960fc89a4878f)) (q (w 0x221a5ecc1f91be5 0x244444343338666 0x153e2a788869223 0xb2a196c1f90659) (w 0x37f444342cb83f2 0x2fae0fc8dfa97c3 0x221a274c4e9110d 0xabc44344c5898a)))))) (q (q (q (q (q (w 0x8660fc8218855f 0x37225f6c1f91c09 0x7e44b54bf783f2 0x30460fc8c2892d7) (w 0x221a2b2c1f90ac9 0xb3c4434c199846 0xa560fc8294859f 0x17ba610cc33110d)) (q (w 0x7e42dd45ef83f2 0x265e0fc89968b77 0x85214dc1f90535 0x1f0444341f983f2) (w 0x1f0668787cc842b 0x22223e6c8e11089 0x18b432b4887925e 0x308e281888891c3))) (q (q (w 0x1a0c34085cf0c91 0x30a607181a88c93 0x1fbc186869d0269 0x6340d3469d9062) (w 0x1ac4c2418d819a 0x30ce16086dc930b 0x30e6313862b0dc1 0x1bd261ec3d31b3d)) (q (w 0x33e25b8cb710eaa 0x1a8c0b181b7007e 0x1fa44e584010d3e 0x1b6c5b880fd0206) (w 0xac2622c76d0ebe 0x12e46964c478ece 0x24646bd4c599672 0xf5c27289d09233)))) (q (q (q (w 0x317646c86e289cb 0x1c7614385c70e39 0x63c42a88af1111 0xa9415189bb154a) (w 0x19043158c371342 0x25da457cd0913ce 0x279e5c48c2504be 0x11ec3e04c618ba2)) (q (w 0x167411f88df1aa6 0x263c11f4c638c02 0x63c33f862b1112 0x174415282a304be) (w 0x174420a854d0a5a 0x11cc62144159282 0x63c46f888898f3 0x180c2398af30b3a))) (q (q (w 0xe7c12f862b17b6 0x10543418d3f1416 0x17444f385d114a2 0xa1c039878c882b) (w 0x1254152860880e7 0x16e44e98600892b 0x180a46fc5d11282 0x1744341825f0cba)) (q (w 0xf0a46fc8df1416 0x1c9444483230d42 0x195a4f3c6bd0e1a 0x25dc1918a0b0c56) (w 0xdbc4f387a91112 0x97c2e886030b3a 0x215420a88df15de 0xe544218415166a))))) (q (q (q (q (w 0x105620a88df15de 0x237e42d81e31011 0x2bba4bbc3a515dd 0xf6420b860904be) (w 0x17444e984dd16a2 0x279e10289ab1416 0x294610283950c99 0x1b8259acdf110b5)) (q (w 0x178c4294c818bca 0xf644d086e11376 0x19fc320862b03d2 0x3266035878c991f) (w 0x1b844dd85e30fa5 0x1f3c64783d91342 0x19fc320862b1902 0xa8c59a89e70ba2))) (q (q (w 0x30dc2e886830aa2 0xa8c61b4c818ba2 0x32040c74c8f8ba2 0x174461b4c81991e) (w 0x32066408ca9854a 0x189c06984e50d25 0x190433e84d7055e 0x324c2f28bbf15e6)) (q (w 0x97c1a6818f1ac6 0x32041ca83a5073e 0x804102830113ce 0xd360e584150ba2) (w 0x124c2f288b30d25 0x63c6b18bbf1926 0xe7c12f83a50ba2 0x105c3004493882a)))) (q (q (q (w 0xccc32089a113b6 0x2bbc341867f0036 0xd3424986018ba2 0x15fc597434d882a) (w 0x69c552879d15de 0xecc0b7805d05aa 0x63a249c5d1040a 0x2410f84931952)) (q (w 0x323c20a86010402 0x237a249c3010396 0x93c1348061131e 0xecc00385d1054a) (w 0x692300cc8f069a 0x3840b6806713a2 0x1fcc18d8601031e 0x19e0e58c8f069a))) (q (q (w 0x1f3c4ac847b1885 0x34fc2968aa518aa 0x1f040c78b3503d2 0x18061a68301191e) (w 0xb458e83b30315 0x18041528dff010a 0x105403384930006 0xd340e58c8f0fe6)) (q (w 0x2dc01a8c2680cf 0xa9404080590162 0x26c57140598ba2 0x1b8c62186f90132) (w 0x2a943ce88530bc6 0x5bc02e81a70a5a 0x1f040c78b3503d2 0x434004821f00b2))))))) (q (q (q (q (q (q (w 0x174410080670226 0x72c647834d0fe6 0x17cc6e940678602 0x19c1808c8f069a) (w 0x17b44ac8c7880cf 0x63c1918d63177e 0xe9420a85d111be 0x19c1a6839f04be)) (q (w 0x20e40f187fa80cf 0x200c0fc845c8133 0x32ca04dc5e503c6 0x26c3fe885303f2) (w 0x21bc04dc5e514d2 0x1d045c482150a5a 0x17943b4894b0d1e 0x2ed451841f99926))) (q (q (w 0x324c2f2809903f2 0x10542e8818f1ac6 0xe9467a836f068a 0x7e6033839504be) (w 0x14b404d88b310dd 0x9a403286831926 0x1641d98099049e 0x1a3c3a084350396)) (q (w 0x33f461d87691296 0x63c1528d631862 0x1054033834503f2 0x16e424a40598ba2) (w 0x1945528d3e80cb 0x16463280658ba2 0x19c1a2885500ce 0x2fe41008c7480b3)))) (q (q (q (w 0x313c67e89ca80cf 0x14b44e98c0b154a 0x25dc02c85d11a7e 0x7e629689ca8137) (w 0x1641d285d10d06 0x324435d421598da 0x20544dd84731342 0x14b42a78059042a)) (q (w 0x17441d2809b0d06 0x8561cf8c8e8137 0x93e3d4865b1111 0x218c32e8c4f170d) (w 0x1cc3ea42698ba2 0x9a42e88c370ba6 0xe54341867f0c8a 0x20e2039c5d11086))) (q (q (w 0x2944253836f151a 0x21ea134c5d115de 0x164180826900e6 0x1862039cc6d042a) (w 0x1e1c18e831f0646 0x1c4c38787970e36 0x200c4298375136a 0x94433385e31a16)) (q (w 0x105410a809b00b2 0x21ca134c0730582 0x1af41ba89b502b6 0x105403982690dc6) (w 0x26c402821510aa 0x9a6330885080e7 0x18ac33e852d0aad 0x1c8c455890b0cae))))) (q (q (q (q (w 0x129c41c83c50e3e 0xd36301859d1092 0x1c8c1cfc90b0aad 0x155c0ad8cb8874b) (w 0xe941e288510ffa 0xc8c0ad887688bb 0x1af44da82690ff2 0xc0422e85570ee2)) (q (w 0x2f6c239834d0a5a 0x2944577836f04be 0x1cc20a809b00ce 0xc042e88059042a) (w 0x195c45683c482b7 0x19c0ad89e8869b 0x19e2e8830100e6 0x2e22039c3230699))) (q (q (w 0x1cc42a415b8b56 0x167410a80591112 0x30921a6c5d10c06 0x11764e985d117b6) (w 0xd36033834d1712 0x1644578c631111 0x276c2968215054a 0x19c4a78c25088a)) (q (w 0x105433f84e30aaa 0x17441a6825f0d06 0x56a1a6c3010136 0x11cc1d2415b84be) (w 0x56c2538605078a 0x97c1ca85d11072 0xd746a6826882b7 0x1dac44486bd1156)))) (q (q (q (w 0x14b40ad85570ee2 0xadc2398059042a 0x180c2ce84d70c4e 0x26c30284450aaa) (w 0x174433e8b2104be 0x19c1a6862b082a 0x117433e409b8602 0xd34315809b0ba2)) (q (w 0x8544c8409b80ce 0x174404d836f184a 0x14b4565415b80ce 0x19fc612862b02b6) (w 0x19c04d836f0d06 0x2f8a02cc5d100b2 0x9dc5b54067881a 0x7543f7409b8bbe))) (q (q (w 0x85620c80b282b7 0x1a820adc15b1b81 0x56c61d425f877e 0x1fbc0f38c5084d3) (w 0x82c147828283cf 0x177c0d88cad0d5a 0x214c0f18802851f 0xe9669181b8869b)) (q (w 0x1cfc06c80d31631 0x129446140d9956a 0x2172206c69f0e4e 0x312468a853303d2) (w 0xb5e17882d6882b 0x186220cc6bf1335 0x250c34c445d86e6 0x125619183c48927)))))) (q (q (q (q (q (w 0x1556316859d0cad 0x17b637187250785 0x180624a890d0955 0x302224dc52d0935) (w 0x24e432d4603965a 0x2354312464589d6 0x234c23546578ce6 0x5943ae465d8106)) (q (w 0x1f443e58a730cc3 0x1a4e03785708cff 0x214441c8661114d 0x1bd43aa84ea8cc3) (w 0x127c077886f18da 0xf5c5fa46bf89e6 0x12d41ec47138982 0x12746dc8bf91412))) (q (q (w 0x1c4c2cdc01f0b36 0x35435f8009003e 0x11c235fcb9309e6 0xc1d6842d0c06) (w 0x12402881a28c07 0x180e3018bb28e27 0x1b544a5851910e5 0x19823aeca6d02b2)) (q (w 0x7c41b7867f120a 0x1443ae87130352 0x127c077841d0092 0x206c5c28603075a) (w 0xec426084db183a 0x198606a84f30d7e 0x2dd41b7854f1115 0x1b4c38d8855120a)))) (q (q (q (w 0x19fe1d68a730faa 0x210a3aec08308e1 0x9ba33fc75d0cfe 0x2154421880506ea) (w 0x29b40ac88a90ebb 0x131c1d886610cfe 0x180c1d680ef0982 0x35440d84f30d7e)) (q (w 0x11c4035857082b3 0x12d4312896d01de 0x13cc06a881b0c06 0x56635f8159085a) (w 0x3540ac84d50985 0x355c3b6415989e6 0x13bc0358cda898f 0x10b41ed849f0e42))) (q (q (w 0x3022301c51d10de 0x19ac20584111946 0xeb430181cb00b6 0x10d455d81b48817) (w 0x102c294815102f2 0x10b41ed83ad093e 0x13dc40d80ef10de 0x7c4589440b82b2)) (q (w 0x3542058bb28823 0x9c004815909ee 0x1f520acc0d502b2 0x252205c81b159e) (w 0x7c0138db915f6 0x2560ac80d50262 0x3bc444849309d5 0x1274239886f093e))))) (q (q (q (q (w 0x2540ac80d50262 0x124e6b6881a812b 0x13544694095812a 0x354098849d012a) (w 0x34542ab409582b2 0x155e45b84ea82b3 0x1a4a301c1f30345 0x252330c7d303b2)) (q (w 0x374c10c409589e6 0x1db233fc81d1022 0x1a4e277875712da 0x311a35fc3b50129) (w 0x146c60e479d8ea2 0x13ac239879c8a37 0x13cc437812d093a 0x1afc06a849f01de))) (q (q (w 0x166e2cd8430825b 0x1e761eb84270981 0x4b4089894714dd 0x1c82096c09501aa) (w 0x71604a81c5038e 0x3543c9812d0e41 0x13bc43741c7812a 0x127c07783db09ee)) (q (w 0x70c09684708f27 0x5fc4d481c7012a 0x29bc04a80d5038e 0x11c45c9859a825b) (w 0x2b1c04680271b72 0x1d5c0954027812a 0x9c63687ef0eda 0x2b1c090811310de)))) (q (q (q (w 0x1afc4188095093e 0x278c26d8712804f 0x48c0f3848f0942 0x11c42378db9075e) (w 0x72c35f895b09ee 0x254013808b025a 0x1d7c2898a688257 0x25b44f2876d183e)) (q (w 0x1c4c1d7818f0922 0x22c0e58471083a 0xf6c24886928387 0x71c1d78c7a838f) (w 0xf5c26d84d90386 0x127c07784c1183a 0x454437802701aa 0x70e09680950256))) (q (q (w 0x29a20e2c42d0389 0x1d4c04c894b1856 0x1c4c3c983af0766 0x70c26d846d08de) (w 0x4540e284c1183a 0x127c013808b0256 0x4b40e5809501aa 0x1f1c24288a4804f)) (q (w 0x13d427e88d0812b 0x10b40bc852a8257 0xc3c1608d72825b 0x198453988310426) (w 0x1bd435b876d0db6 0x203c1098b8e8387 0x1adc0e18819101a 0x228415781c38dea)))))))) (q (q (q (q (q (q (q (w 0x180c6a8838d123a 0x4b40f983ad0342 0x4aa096c05f0852 0x195c32e812d0096) (w 0x140c45984fd0852 0x3bc01384f5027a 0xeb400181270262 0x2d5c4c48626825b)) (q (w 0xeb400d80470742 0xa9c3098046838b 0x362405980b1088a 0x5dc0bc804b00be) (w 0xe841ce85d4838f 0x157a214c04708a2 0x1db448584290a5a 0x10a64e084991136))) (q (q (w 0x7142148bf9119d 0x5dc0bc805100be 0x13f428181f3038e 0x242c2af41779166) (w 0x14b44e08d0d0eda 0x716459805f0c06 0x81c0e282a71535 0x6846a88399073a)) (q (w 0x504459805f02ee 0x27b4279813d0286 0xc09381f30262 0x15209ec12d075a) (w 0x203a02ac42b049a 0x6c5b586dd0582 0x3bc18d813b008e 0xf2c1d08d588283)))) (q (q (q (w 0x50e0f983430552 0x2ea40e1817900a9 0x17c6ba80930afe 0x16cc1218cfd1166) (w 0xf2c1d085030286 0xd0c15483ab05aa 0x7cc1d682030402 0x2fe40bc801a80ab)) (q (w 0x17c5ee81a10356 0x140c45985010b86 0x24e073800313da 0x22cc5c3805f0355) (w 0x81c049850101ce 0x7cc1d68d930546 0x504418405f9772 0x5e40588c011922))) (q (q (w 0x1740d081510096 0x4fc48382a30756 0x1545dc805f0276 0x49c0f9812d027a) (w 0x3bc1d680030262 0x11ec2304055990a 0x4d41d3813680bb 0x15fc39f405f8872)) (q (w 0x115408384ec8127 0x11dc1668517083e 0x1db43af87570ade 0x4b62788bfc824f) (w 0x304459e8c4d10a9 0x14b45cd877111b2 0x14ac25c852910de 0xc1c569413b83b2))))) (q (q (q (q (w 0x4fe5a48af4827b 0x50657681750349 0x2c020a1c7770de9 0xde42db84f10fd6) (w 0xe541c98363040e 0x70e12a8b9482ef 0x7166848af115e9 0x6da0e3c6711115)) (q (w 0x7120ecc07702c6 0x2bcc30242018036 0x90e25d8be48407 0x319a126c4911799) (w 0x319a151c55309ae 0x35540da42a992fa 0xe9e5c884ea859b 0xc3c63e803b1b95))) (q (q (w 0x2364386874f167a 0x10a631e850a883f 0x10ae2df8cb11601 0x1156298852f1489) (w 0xf6c1f8876f10dd 0x12ee08f8bc0891f 0x20cc4478ddd1089 0x2a32260c89110ae)) (q (w 0x243c38d8aff1baa 0x21946a9821889af 0x20c45038d0689e7 0x1f403c86a289eb) (w 0x23240208cac80f3 0x1f41d9881c80fb 0x1e41428353108a 0x24bc06282e3174e)))) (q (q (q (w 0x223c6ea830d0612 0x13cc27a8833114a 0x1a3c49186f50d6e 0x1f645083b909ae) (w 0x13d61a983b31089 0x145a27bc3b30f99 0x13040b888750a22 0x13dc0f683b30392)) (q (w 0x44351803f0076 0x21f404484f50dee 0x1c6c3b4894b17da 0xc3407780c5121e) (w 0xb8c5d388a51baa 0x135c37a86b7112a 0x20cc450892f0772 0x1040db403f911e))) (q (q (w 0x19fc6568775050a 0xb8c5d38baf007e 0x1b6c44a830d018a 0x135c49786b71246) (w 0x229437a868f0eda 0x375444788331142 0x2f7c004403f8772 0x368c4808083010e)) (q (w 0x2cf4077886f143e 0x1db436d88330ae2 0x32b417186ac8983 0x9c403a830d0612) (w 0xa244e2828d0982 0x1bd426b892f0d6e 0xee46ea888f1066 0x3bc480403f807e)))))) (q (q (q (q (q (w 0x25b401f43b990de 0x13060f68b72807f 0x2b4c03d8271083d 0x13d608285710dc6) (w 0x13de0dc8cff0369 0x222a9cbf91401 0x50c2c5456f897e 0x764656869e8287)) (q (w 0x231c4e586db08ee 0x11dc1f341d98eda 0x40422f84630d4e 0xf9e3b685710e86) (w 0x6d2231caab0011 0x2ada2cdc30b1276 0x9b45c045b7882e 0x244c4f786db0b7f))) (q (q (w 0x201c422881d0eda 0x73e42b81cf0f9a 0x2072049c0d70125 0x19c22e1c80703a2) (w 0xadc4a286270c56 0x41433d8a130daa 0x116c46343818702 0x97a2eac57103c2)) (q (w 0x7240358b450782 0x2240e4425f8396 0x101422a41ef83de 0x196c255833705ca) (w 0x1b4c45587670cb2 0x6d445d859b0dae 0x1b8c386830c8c07 0x184e41988a1114a)))) (q (q (q (w 0x15fa02dc1ad00b5 0xd1419f465d939e 0xb3e1d682ce867f 0x29f22adc1d10ab5) (w 0xba45d74661835a 0x9ec13a899685d3 0x288a338c26f036e 0x1f3444987d711a6)) (q (w 0x5441d68857103a 0x11c41ed82988cf7 0x12c437849f085a 0x19ec2ef86f50eaa) (w 0x12d40bc83ad086a 0x19ee25c83b1076a 0x12c33d89a108d9 0x77a33dc4b5085a))) (q (q (w 0x210c40287d50522 0xfac33588551036 0x1a141da83b1075a 0x1ac29584b50c4a) (w 0x2e02349c42d0e42 0x1ff42f186bf98ba 0x1c4e42988111072 0x2e0446c826f0dc5)) (q (w 0xb2a3a9c15706ea 0x1f1440187938bc6 0x1f2c3c988408f8b 0x1c4c40d87c50ea6) (w 0xd5c1404713886a 0x1be40db87538e6a 0x322437186db0e4a 0x1c4c2a68a1a8f27))))) (q (q (q (q (w 0x1c84035869317f6 0xc34289a10c4a 0x23b41da83b1075a 0x10b4294852b096a) (w 0x206c09d87d48d27 0x10b40358083110a 0x10b4349896d0e42 0x10b444f413b876a)) (q (w 0x1c52349c13b0096 0x544421835d073e 0x269c4a9852d086a 0x189c15b8473075a) (w 0x11b422283d909c6 0x614349842d0096 0xed41d8800702f2 0x215209dc13b0cf6))) (q (q (w 0xe7e40d87d51126 0x2dd4391890b0561 0x21542368c6508e6 0x12bc32b467b875a) (w 0x3bc30583f1143e 0x12c045881b120a 0x222c42a83770cf6 0x4ec34283ad000e)) (q (w 0x1a143ea8843085a 0x195c26a8bd08cf7 0x1a2c33d469387e2 0x182a33dc13b0d26) (w 0x10b400384e707fa 0x77442a468b8276 0x254c154879f050e 0x6e4077866b0a52)))) (q (q (q (w 0x1db436d881b1812 0x1ac025808b18da 0x21bc4ea8685075a 0xaa6216867b0d16) (w 0x26640c78c6d118d 0x11b423989a1095e 0x21bc4ea8685075a 0xaa4216867b0d16)) (q (w 0x287440e42a98762 0x5fc1d6867b9022 0x224c50e87d68d17 0x1a2e42a868b02a2) (w 0xaa450e896d039d 0xeb44a9817f02a2 0xeb40bf843510b2 0x16e02d8b5c839f))) (q (q (w 0x1ff233dc9530cf5 0x177c50e88390d7e 0x77c3eb46bf875a 0x1afc42b8845100e) (w 0x20c04588990cf6 0x254c02d82a900d6 0x55c4f7405b875a 0x73c02d892483bf)) (q (w 0x73e209846880b7 0x182c216866b07d2 0x5e409d842d000e 0x1ac0418cc88553) (w 0xec4154805a8cd7 0x250444681ce80b7 0x1c30585291b76 0x73e02d813b085a))))))) (q (q (q (q (q (q (w 0x25041f4841319d9 0x309c1b7868a8553 0x227c5b389a111a6 0x148c25784351446) (w 0xed41d6842d0552 0x73c025817900b6 0x1a1421a839e8553 0xeb4340836f13ca)) (q (w 0x23ac0bc8151076a 0x16c2918a6b09b2 0x73c216813b0552 0x4ec44f89408277) (w 0x16c21681cf0096 0x4ee2bf80d880b7 0x20c40828abb0e9d 0x210c6ee8888839f))) (q (q (w 0xaa6445883110aa 0x2ff46db460b8e4a 0xb0468e861c8cf7 0x20c4421881b100a) (w 0x20c249461d9116 0x1aea345c9250116 0x3674636846908e6 0x1a2c21685290a5a)) (q (w 0x1aec04a866a8d7f 0x1be434589250106 0x20e02d8c6d0dc6 0x1be457182870f3d) (w 0xf640418c6d0dc6 0x14b46ce86bf07d2 0x2494035805b0a52 0x10b429584af085a)))) (q (q (q (w 0x25624f8b408107 0x35c41ed8b411061 0x21bc345892500d6 0x14a424f808300b6) (w 0x22c40d842d0a56 0x36444114083924a 0x350c3ea408b8fee 0x269c3b686db0116)) (q (w 0x1a9423989a1095e 0x1a145e3889f08da 0x5e40a8842d0006 0x31b4041817f0096) (w 0x4144fb81b68117 0x3641fe452b8db6 0x16c04181830afe 0x19ae02d883087fb))) (q (q (w 0x9b463f8cc11845 0x1e8c1608a31057a 0x210c40287ef0426 0x19ac07d80f510f6) (w 0x6dc0088ceb10de 0x1b6c37c870d0d7a 0xff43b686e31152 0x60c636817902a2)) (q (w 0xc3a335c05b0106 0x26c421468b8586 0xa2c15e828e8137 0x6c45718843100a) (w 0x1b8c37c86bd0136 0x19ac41885c307fa 0xe4636808b1036 0x60c0bc815100b6))))) (q (q (q (q (w 0x1fea045c08302fe 0x26e5b5827703a2 0x5fc0bc8685178d 0x54404d41b18106) (w 0x6c42e185df0306 0x20c4082817902fe 0x10b404589cd10de 0x26e02d80830096)) (q (w 0x138c27288fb0c4d 0x36045e184b5033a 0x60c0bc8007178e 0x16c02589cd127e) (w 0x10b40e5800302fe 0x206a0d8c08b0106 0x20c0bf81b10136 0x20c0bf881a8137))) (q (q (w 0x1db429588a88363 0x5445e189a112da 0x22c4e6886f08da 0x16c041804b085a) (w 0x20120e8c1b10136 0x210c418888b0702 0x12d44d3819d0a5a 0x227c0c1817903a2)) (q (w 0x16c02589cd10de 0x20c21681b10136 0x127c0e7419d8116 0xf6c44f8151134e) (w 0x21bc0d8809b08e2 0x12c216808b139a 0x18720e7c08300b6 0x414454896d0d0a)))) (q (q (q (w 0x5e40a881cf1062 0x6c404d817f0306 0x22c4e6886f033a 0x16c041804b085a) (w 0x11dc1768d8a80b7 0x1b844bf8a8f15a6 0x149a041c1db118e 0xb0c15a408b8972)) (q (w 0x2e4204dc30b131a 0xec00a84010872 0x23e43a782b11396 0x1b6c487876703aa) (w 0x1db43ab80f909d6 0xc8c59d865882ff 0xe2419786ac833b 0x1c6c5bb81dd15a6))) (q (q (w 0x1041ae41b1921e 0xc1445441cf86b6 0x14c426841d18f7e 0x12ac1588407001a) (w 0x1b344858137026a 0xc2c2cd803b0e16 0x9de07a81d5141e 0xac4006816300bd)) (q (w 0x4dc0da88f90956 0x75436686db1216 0x183c512400d81ea 0x1cbc16481630a62) (w 0x1b0436186fd0d46 0x3c06084d301be 0x75409b81350812 0x26c3d540c185ca)))))) (q (q (q (q (q (w 0x58c0098531080a 0x6d447c84ab0562 0x1b2436786d30ee2 0x196c18682e50182) (w 0x343d3870b0e2e 0x360ea80f504ee 0x1d1c0368077090d 0x14c434f83d10d46)) (q (w 0x35b46e040138a5e 0x30608684c08137 0x1db20b1c4790bdd 0x7562f083e114f2) (w 0x166a145c76719a5 0xa3e160832701ea 0xad64da88fd0929 0xb261d18aa50c91))) (q (q (w 0x11d422f84370d75 0x34e2176c76d0e86 0x17e2182c2070556 0xe061498b3f0f22) (w 0x36221e8c0f50ad9 0x27ba1a7c3ad069e 0x1b8c35e835d15f2 0x1d9c6ad855e87fb)) (q (w 0x2bcc58f8d0d121e 0x22cc239848b087a 0x3b40cd81470a02 0x1540a7819501d2) (w 0xcc1a183a10222 0x72c0ad82a71b86 0x1840a481aa80ab 0x51e02a8bb881db)))) (q (q (q (w 0xf2c19e8055040d 0x10de0ad81cb028e 0x10dc40f8aed01d9 0x72c0a383cb02b6) (w 0x6340a68c7281db 0x51e003820700c2 0x22cc0a689d3180d 0xcf40a38149008e)) (q (w 0x1540e5815b0796 0xeac02a8bb901da 0x3b608c87b2808f 0xbfc32582eb0035) (w 0x3340d0855101ae 0x2b428188b30282 0x44401a80a30152 0x288c00d40ad81ce))) (q (q (w 0x192c17f411193a6 0x5e4552811105ba 0x6840d585030a02 0x3b4056800900ae) (w 0x81c1d6833d01ce 0x1540e5815b0756 0x1545dc80470542 0x331c30a40479b8a)) (q (w 0x4ac48040559982 0x11e0238492815b 0x11a076c59915c5 0x7a43ed4047875e) (w 0x11c63d411190ba 0xefc1fe87ca8257 0x3b20a0c291051a 0xc8c0a0897f0b3a))))) (q (q (q (q (w 0x84035800b10aa 0x179437186f90046 0x3b659a88310f9e 0x25fc1ab859d1b0d) (w 0xa0442a83230bda 0x8c010806b0f1a 0x23da010c6e30df2 0x2154191897f0b3a)) (q (w 0x3b401082871132 0x1f3c2f28831166a 0xed41d988b3008e 0x86042808d0a06) (w 0x172011cb6109f1 0x179419187c11a26 0x2ac469a82d480bb 0x214c0f487d2811b))) (q (q (w 0x19f439d8c5281db 0x1114143862b10fa 0x19644bf8af3088e 0x18c19180b30162) (w 0x22041a688531082 0x243c3d0871b0396 0x436381088283 0x139c4de830d018a)) (q (w 0x236c01e89910426 0x1c3437c80470f1a 0x42667e88310dc6 0x51e05c84490161) (w 0x2c02381090281 0x51c1438cfd1062 0x140c27e88b30396 0xecc1da8133035a)))) (q (q (q (w 0x845d0812b005a 0x169c63f41098242 0xc342f682e3018a 0xc8c479897f110a) (w 0x1c344448af310aa 0x18c37180b30df2 0x11c543818b1922 0x72400580050006)) (q (w 0xed4418850309fa 0xa1c1fb802b0412 0x2e84095802d028e 0x841d981091166) (w 0x254a015c1210396 0x28c45cc836f135e 0x324c04c85e50582 0xac0118ae702e2))) (q (q (w 0x4241fb84f9093e 0x20c41d981511742 0x72c01083b50392 0x860908005008e) (w 0x84015c0471875 0x2662bf89f28043 0x84084c04714e9 0x90a095c0090043)) (q (w 0x4ac099c11d02fa 0x1404598412b8212 0x72c08a81c9009e 0x4ae084812b04d2) (w 0x79c0c781151805 0x4cc01080470256 0x4240c481090396 0x11c1c1412b8042))))))))) (q (q (q (q (q (q (q (q (w 0x1af4386825e8283 0x526469846c828f 0x5f602384fd1875 0x8416d84c10011) (w 0x13425041898112 0x1360c4898311a6 0x2cc05b823b006d 0x2de08a8268806f)) (q (w 0x24620c4c16d1af1 0x8416d81cb00c6 0x21540a386e28317 0x5b442181479922) (w 0x62c00d8009017a 0x20c401080470056 0x13405b82db076a 0xae0a0812b02fa))) (q (q (w 0xf644fa81470979 0x20c402380bd02da 0x27d41ec4147876a 0x840a380088317) (w 0x36a2026c2db009a 0x2dc023804d1166 0xae015814102fa 0x1c22026c16f123d)) (q (w 0x1e340768a1f17be 0x2de02380210602 0xa1c44c879f1b59 0x72427e806b016e) (w 0xed4418800902da 0x45401081cb009a 0x24205bc0470246 0x2401081cb02da)))) (q (q (q (w 0x11c09181150042 0x2cd402e86768123 0x118422589c114ce 0x2a943a181110546) (w 0xf6c1f7876d092e 0x20c403588e70046 0x5bc1da81c90bca 0x6c3e78091000e)) (q (w 0x45401081cb016e 0x17b2003c0470246 0x21542818b350646 0x9941d485cf1132) (w 0xed441887cf0bca 0x68c0d382fb06de 0x48c08a81c9008a 0x5bc0958007008e))) (q (q (w 0x5040e5802b0122 0x18ac4c886e080bb 0x17940e28af1166a 0x12641da88310f9e) (w 0x114027805d08a2 0x4540e5816f0392 0x1c04880470246 0x2de015812b0282)) (q (w 0x243c3b384150abd 0x11cc02387cf0bca 0x114027805d08a2 0x4540e5816f0392) (w 0x1c04880470246 0x446015812b0282 0x2bc405b85031355 0x17422884990222))))) (q (q (q (q (w 0x68c0d382fb009e 0x48c08a81c9008a 0x5bc0958007008e 0x5040e5802b0122) (w 0xac02381231166 0xa1c3028898808b 0x13c64c846c809f 0x113c224891d01da)) (q (w 0x22cc00481890886 0x11402683b51062 0xac0918115000e 0x8402381cb0282) (w 0xef461940078256 0x1c53a40219462 0xb641b64007808e 0x1c1d981088057))) (q (q (w 0xb427080ea800f 0xa1c1b78b1d0356 0x7b400383c9078a 0x1c6a022c061010a) (w 0x1161038045121e 0x21ac37b80790d59 0xddc1b98353051a 0xae42f18a8d15a6)) (q (w 0x2bcc03e4047857e 0xdbc1438b250172 0x178c2c18a8d15a6 0x2eb43e18045005e) (w 0xc2400d82b7008e 0x5c41da800717d2 0x2140f681210392 0x1b8a017c2130bc6)))) (q (q (q (w 0xbe2f1802f0e1a 0xff41dd8de71349 0x54400583af000e 0x243c38d831f0642) (w 0x7241da8ba1005e 0x2404281ed0242 0x21541da88310bc6 0x2d34182402f875e)) (q (w 0x17745d68473110a 0x14544318d5b118e 0x1db43af8151000e 0x7240b88ba10036) (w 0x13e424f808503da 0x8c439812107ee 0x4840e4817107ee 0xbc43d808503da))) (q (q (w 0x2145d08c910012 0xecc42180090242 0x18c22581a28047 0x80c303841707b2) (w 0xa1c61f802f95e6 0x33c37186f915c6 0xed467e83fb0966 0x1ac0b681ed000a)) (q (w 0x11608e84c10112 0x1c023c5dd1099 0x321c2db8aa4809b 0xa0c1b78209034a) (w 0x1be40268293143a 0x1c68688850dc6 0x5b40f68133075e 0x474260808900d6)))))) (q (q (q (q (q (w 0x272a027c0cf0966 0x68c02ec52d1922 0x33c027802f013e 0x5b40f680070966) (w 0x11408e84c10112 0x682027c3af0046 0xbc0318aa905e2 0x174c617402f8316)) (q (w 0x3946d38af3142a 0x181a048c0e101c6 0x68c16b809f09d2 0xbc26e84df034a) (w 0x7b404880dd1ace 0x5b426083b3076a 0x27940c3402f823a 0x137426f81a505e2))) (q (q (w 0xb5c00d409187ae 0x62c03181a30342 0x1f9a048c0dd0122 0x13438d81bf0bba) (w 0x2440708831121e 0x13c0178d0d110a 0xecc1da8007008a 0x5b40f68133075e)) (q (w 0x8c08e84c10112 0xbe10a80368047 0x7b401781ed08ad 0x45402b80810006) (w 0x20c2011c02305b6 0xd7c160816116ba 0x2212017c249039e 0xde143829318ee)))) (q (q (q (w 0xa4c022cb3f0dc5 0x2eca027c5df009b 0x264461c4091800e 0x157c6ad83791112) (w 0x218c4398831024e 0xed4648876d1216 0x2de0038a7510de 0x26dc067c3f51739)) (q (w 0xc597857f016e 0xed41d9808d010a 0x37fc0b8809102a2 0x78c40281cb000e) (w 0x44c42a8c65005a 0x3282046cc3b14ea 0x2fa2048c003019e 0x1b8c518870d077a))) (q (q (w 0x33e43d8c6d0426 0x324401080ff02d1 0x1294067809110c6 0x5440b88873011a) (w 0xed441880851bfe 0x78c40283b31086 0x21bc61d885518ca 0x21653a81cb000e)) (q (w 0x1294010816702d1 0xd6a010c00710de 0x1ab466682470606 0xc741de8b4500f2) (w 0x1e637c83c1063e 0x82c10887290785 0x1e436e830d06aa 0x1c6c3b4871102ce))))) (q (q (q (q (w 0x236371870d121e 0x127c36e82b7016d 0x1da4388816900f2 0x218c64880210dc6) (w 0x20c41d9884310e6 0x1c4378a75076a 0xef4185402190aa 0x8464182bf17d6)) (q (w 0x3244371870d011a 0x210c1da883110c6 0xb6c07780390766 0x215463281e3100a) (w 0x21cc003886f14ea 0x29fc2b182ae8043 0xf6c20e82c90a5a 0x11b410384111776))) (q (q (w 0x33946988c3508de 0x31b44b689c90922 0x15c003886f0396 0x2eea01cc02701de) (w 0x1e65ab82d505e6 0x3a409c88d30165 0x18ac33c81c6811b 0x189a048c36f0a5a)) (q (w 0x10445dd809116e2 0xe43b48945011a 0x2044398021004e 0x15c03c82db01de) (w 0xecc042800902de 0x72c003886f076a 0x31940f1880514ea 0x13aa010cc3b10aa)))) (q (q (q (w 0x3bc2938027893e 0x1db43ab816f05b6 0x24010805b1922 0x31940f18805010a) (w 0x1c53a886f10aa 0xd420980b28073 0x204010803915da 0x2014042800900ae)) (q (w 0x30ec42a8c6503c6 0x36b2010ca750396 0x2eec0d2844d09ba 0x90201ac16d01c2) (w 0x28462f860705ee 0x181201cc263013a 0x624639858f014a 0xa4c44280350072))) (q (q (w 0x32443718b45050e 0x5b406081ef00d6 0x210c01080bd021a 0x20141da83b31062) (w 0x29d461d8c6503c6 0x3542010c1cb10aa 0xd60708c5f01a2 0x7e00f8b970261)) (q (w 0x22142948d5b0f69 0x234c579889d10c6 0x53c4e980e9032a 0x2c405d8035003e) (w 0xcc1d08007075a 0xe641038343054e 0xd60e58021073a 0x189c4398d5b0831))))))) (q (q (q (q (q (q (w 0xf6426a80398a4e 0x2d5c00f81990826 0xeb4418800710de 0x222c1c6884306de) (w 0xe6410382a70742 0xe203cc021073a 0x194403c80d301aa 0x18c0a78afb1112)) (q (w 0xd40cf819b032e 0x222c10383430066 0xe841cc839d1086 0x21bc0e5836f071a) (w 0x841d68831000e 0x21ec5f988628067 0x14b447283d90f6a 0xbfc0fa862b09be))) (q (q (w 0x1406980d1043e 0x53c1568885075a 0x2a457d888901ce 0x81c0e5833d0796) (w 0x840198dc300c2 0x2dbc431403580c6 0x14b426e87b507b2 0x1e623788628073)) (q (w 0xe40d281510376 0xd400481131036 0x1b6c3ab84ed07b6 0x25b40a7876d01de) (w 0xab404f80a9110a 0xcf407383cb0156 0x15c0318061040e 0x370c003886f0396)))) (q (q (q (w 0x337201ac0210066 0x123c676401f803e 0xb4051881b0cf6 0x20c400f814f075e) (w 0x147c156896d075a 0x7c3da8862803f 0x2eec0d5852d13a6 0x81c15680e7110a)) (q (w 0x1c0e58d890796 0xd401080331b86 0x274c0a68a9a803f 0xd40e581ab005b) (w 0x7c19e82070542 0xe601080331b86 0x12c1ed88f10011 0x14b43a181a708c2))) (q (q (w 0x1a5c3da876d10f6 0x218c44288cd1a1a 0x1ac23988d315e6 0x3a40a28b1d0176) (w 0x222410382a10072 0x7c18d8347067a 0x840198dc30396 0xa84016401f806a)) (q (w 0xb66e1833d040e 0xbfc4b68b710c7d 0x274410382ad16a2 0x4140168d890796) (w 0x35c068881b10e6 0x3345dd816d02ea 0x370c01a801f01c2 0x1c43781cb0066))))) (q (q (q (q (w 0x56c01083ad1062 0x8f42cc401f8042 0x18d4655402d8466 0x8400f809a8067) (w 0x7c1d78dc4803f 0x164103401f8042 0xab42a68a5e8043 0xe841e58b7f0d02)) (q (w 0x32b466086ac806b 0x28c415e803d06fa 0x35dc5c081570f46 0x40439e40398582) (w 0x7640ae816107ce 0x3244464807f0ada 0x20c400f8db310c6 0x139c1d7881b075a))) (q (q (w 0x22cc21984fd17f2 0x356a025c1e50b06 0x178c336812d162e 0x171c3168a3b08d2) (w 0x12244ed888b0ee6 0x22cc28188890b0e 0x15e025887b0a02 0x201415681511521)) (q (w 0x14b401c87d51192 0x1c3435e847308f6 0x1b8c46389cb11b2 0x210c02b886319fa) (w 0xeb4418801f0756 0x140c44483af1036 0x201202bc04b1166 0x7dc42180350072)))) (q (q (q (w 0x14b444587d5071e 0x236438686bd090a 0x272c315862d0636 0x239434b86e3118e) (w 0x21ec02b888512c2 0xeb4418801f0096 0x140c44483af1036 0x3640bd808a806b)) (q (w 0x28cc2968d5b100a 0xe6445801f1396 0x15fc01a83ad18da 0x14d41d088048097) (w 0x36452f88731b86 0x14b41cd82070756 0x178c3b689cb0db6 0x20c400f804b00b2))) (q (q (w 0x15fc01a83af075a 0x4644ef404b90f6 0x25842bf803880af 0x199c51b408190f6) (w 0x12c44289610102 0x22241d6801f10f6 0x2a82025c0350a06 0x109c6e7408183b2)) (q (w 0x2b448e88b300d6 0x231c2ee847310c6 0x12c1d7881b003e 0x2163b686db1086) (w 0x20c402c839b040d 0x164458d408d875a 0x2ce40a88b471152 0xe46ad84b90116)))))) (q (q (q (q (q (w 0x11cc2968ded011a 0xeb400f88c71396 0x12c01a83af1036 0x2b5201cc085110a) (w 0x2b450f86931842 0x2164b684b91922 0x37b40468cdf1115 0x365c45987d50912)) (q (w 0xccc43983af1036 0x25b4648804b006a 0x12c01a8039010a 0x292a01ac3ab1086) (w 0x22243158adb0bd2 0xe843bf8b250d02 0x14b46ad85310e62 0x13ac25583370996))) (q (q (w 0x22ac3aa87670802 0x1b5c36988bb0ad6 0x210c5a98aa102ca 0x7c4fd88050756) (w 0x20c401a886f020a 0x21cc1d7881b075a 0x31b455040398b06 0x7c01c83ab1086)) (q (w 0x20c401a886f020a 0x21cc1d7881b075a 0x14b43c58d5a8073 0x2d4c0b28c2d0daa) (w 0xe425283ab1086 0x21bc082801f10e6 0x206c1d68831006a 0x9e41874039875e)))) (q (q (q (w 0x1b5c38886b706c2 0x7c3a788a90daa 0x206c01a886f020a 0x20c442182c1075e) (w 0xd142eb404b875a 0x3a4133844f0c9e 0x6940d386830d02 0x20140f983a11a6e)) (q (w 0x206c025815102ae 0x35da025c843075e 0x14b42a6880517ae 0x21bc082801f0096) (w 0xe41d7881b006a 0x12e1d688311086 0x1c34042c27d061d 0x7c25589cb0ee2))) (q (q (w 0x20c401a886f020a 0x2cf41d7881b075a 0x21bc42182c117ae 0x20c41d7881b006a) (w 0x339a048c01f075a 0x301404dc2b10802 0x303c01d81050f1e 0x1c2c48587571452)) (q (w 0x210c00f82c114c6 0xebc40d83ad1062 0x24429e803510de 0x1db204ec04b1116) (w 0x11cc03c4085810a 0x13b415883db08b6 0x1b5c36987550ece 0x21203cc06b003e))))) (q (q (q (q (w 0x26c27640858e16 0x2143ab890b180a 0x7c03c874f02c2 0x206c01a886f020a) (w 0x20c442182c1075e 0x222c048853d075a 0x100415840858096 0x20c204dcc9f09da)) (q (w 0x1ad204fc3ad0422 0x2e8c4da837f06f6 0xc3c112809b013e 0x1c4435b87550ece) (w 0x2cf436a86d70da6 0x222c048809d010a 0x7c42182c10096 0x20c401a886f020a))) (q (q (w 0xeac1d7881b075a 0xe9403c874e8097 0x2c1ff8c9f1746 0x10b43ce800907b2) (w 0x14a4431849f096a 0x7c2b68ab30a4e 0x2014296886f020a 0x206c1d688310a82)) (q (w 0xeac4218035075e 0x2cda03cc0390096 0x178c45d856b0802 0x22a4004800b0ada) (w 0x1e40a8817902ea 0x150429e8539100a 0xd44378105003e 0xebc40d83ad1062)))) (q (q (q (w 0x37b404640798072 0x2164b68c6d08e6 0x41400f88a91176 0xeb4418803510de) (w 0x14b402583af1036 0x26e2046c0791116 0x186c4b68c6d1302 0x2340a88c8d0566)) (q (w 0x15b4431805b0012 0x7c559893507b2 0x206c1d68831020a 0xe43408683075e) (w 0x222c02583a10a9e 0xd4437852d00f2 0x20140ab808c80f3 0x206c1d5884300f2))) (q (q (w 0xf941594079875e 0x1cdc3a684ad079e 0x54406586a70002 0x13ac276803b002a) (w 0x23643a88b3d0e9e 0x7c25587710ece 0x20c401a886f020a 0x143c1d7881b075a)) (q (w 0xd603c80390096 0xe64638b1112fd 0x27fa025c17f0edd 0x2b4448e8d5b0882) (w 0x12ac158852d08e6 0x3d40dc86d30ece 0x1ac5fc84c51036 0x2bd427d8db91b66)))))))) (q (q (q (q (q (w 0xeb4418801f07e2 0x370203cc0350fde 0x7c1d588431482 0x21cc41880350fde) (w 0x2361d6807918da 0x206c16080f5061d 0xeac1d7884301b2 0x84c04686e30e1a)) (q (w 0x1e42bf887b18da 0xd43f783ad1062 0x20c40258dc080f3 0x1e41d6886f0fde) (w 0xebc43c404b806a 0x13543b883db162a 0xac44ae863d09ba 0xeac50a84731342))) (q (q (w 0x16bc5fc865d197e 0x31b41a28a2f067e 0x3e400f804b12da 0xd43f7807910de) (w 0x102a025c3ad1062 0x15f46e0407991b2 0x20c400f876d0db6 0x218c01a87ef075a)) (q (w 0x180a025c04b1922 0x3413b81650582 0x7c1d7881b01ea 0x22241d68831064e) (w 0x3601a87ef0096 0x101421c86690e55 0x1c5c32d84ab099e 0x1b4c16688ab0ece)))) (q (q (q (w 0x24cc0da8cc50dae 0x3d419388bb0b36 0x81c1a7840a811b 0x31b43d4897511b2) (w 0x7c36f871712da 0x206c07a804b1112 0xd43f783ad1062 0x1b2413e890e8123)) (q (w 0x1b0406f81350d3a 0xc9c00f807b194a 0x20c407a804b1112 0x57401a87ef075a) (w 0x12ac007805e813b 0x1d9c09b830d0d32 0x1b5c36986cb0d6e 0x18cc04e400f864e))) (q (q (w 0x201444580910c6a 0x2340b0800f0372 0x3d40258889001a 0x1fbc1d688311036) (w 0x7d202fc01f006a 0x32342a68a9316b2 0x3c205805f0742 0x7c046815102c2)) (q (w 0x21cc402804b1112 0x20c440d80f5001a 0x79401a87ef075a 0x3244f7400d875e) (w 0x91c37f80df0dba 0xcc3bf86690d86 0x8c4398872b0e5e 0x196c2038439099e))))) (q (q (q (q (w 0x4dc34c84ab0e2e 0x1b243b387a1026a 0x23e46e0400f864e 0x1c0c487830d04fa) (w 0x7c287800f0da6 0x1fbc0258889064e 0xb7c1d68831006a 0xcd46e0400f801a)) (q (w 0xd43f7801f0da6 0x3c43983ad1062 0x1dfc37f86dc8067 0x115411887310582) (w 0x196c20484390a5e 0x1a6419b84ab0e2e 0x1b243b387a1026e 0x7c00788730066))) (q (q (w 0x22241d68831064e 0xb7c01a87ef0096 0x3702006c1e5001a 0x20c4006800f81ea) (w 0x3601a87ef075a 0x1fbc1d6800f1061 0xb9436e400f806a 0x1dfc3cd86ff0c6e)) (q (w 0x325409b40338e62 0xcc20284090562 0xebc67280788067 0x25b46368c910f52) (w 0x88c019897f0cb6 0xc9c3158a0b040e 0x1fbc0258889001e 0x7c1d68831006a)))) (q (q (q (w 0x14b41cd853f0a76 0xce00685411116 0xcc36f80851169 0xc9c29685411116) (w 0x1fbc0258889001a 0x7c1d68831006a 0x21bc1ed8db48067 0x8242ce899d0b32)) (q (w 0x1d44455830d0cb6 0x1dc43b3876b0e1a 0x272c2558c6d1922 0x222400783270066) (w 0x20c401a87ef0096 0x21ba019c01f075a 0x1c346fa830d0a12 0x31b464887710ece))) (q (q (w 0xc9c4e584ab047e 0x1fbc0258889001e 0x7c1d68831006a 0x26d202fc03317f2) (w 0x1c4409a81910326 0x31a438587050d9a 0x3c019805f03ca 0x12c4448327001a)) (w 0xeb441880350fde 0xdbc24a400d803e 0x1dc431587250d02 0x7c2b1116a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,193),(7,626464155262953613249353277472),(9,2271860159962345261262194862055430),(13,995415378846400626),(15,33),(16,1139543208956854327),(17,118208171581585),(18,8523413693780991590568),(19,188030649032726),(20,136903090692231),(21,465521978768795551508016021619),(22,127006882013353),(23,1414193508939948043),(24,6752269527285920596103),(27,1044948922734747697),(28,8892123343590257000480),(31,614090802672497257325397278751),(34,4058576456582307241998),(35,927847083938414624),(38,4169459592353645060110),(39,508942494168506382),(41,126456119214201),(42,61483082651646043738673885312767639596),(43,968389382498361479),(44,139104395567159),(45,14698537099),(46,14832746528),(50,9335174030107010637969),(51,15503794342),(52,61661563205473305934012554),(57,36574286156377732552253472),(62,74962256289203565623779360),(64,33248817702640527289352223),(65,299615343488754342955644813343),(69,990912328974418034),(71,7674777888648294695046),(73,8486488680432690946162),(74,63774047033422727061168142),(76,9298276032315267891314),(77,1010265470147132339188943552534),(86,1040449725315358862),(87,113811735502881),(95,53174921293809348404454691480333893642),(108,8338914727845095194738),(109,990912326558498963),(133,25993897478173524536410118),(139,74962293182698312127078598),(148,9187397369902893514886),(151,1540294300586926150),(157,8486488680434771607666),(158,33247858363856254948081687),(159,1121528813870309583),(161,495453140528414758),(164,954876934013198478),(170,1841989291971141638),(172,106394770266964405961097232),(177,542281209981985928487714938894),(181,27202970889757340920266758),(187,76473745609623726764548210),(194,66499000698567076326113426),(197,968390482211733654),(198,4462669911486872350414054800588938),(206,931024605758256125914135322646),(215,1085481322938507406),(216,117270416733633489748230176),(218,1288047087694594070),(219,1288047087694594062),(220,1288047087694561294),(222,136354878382214),(223,11806425149669825052697),(224,1139531115805270173),(225,2250764014361141116938),(226,9335174030110165229682),(230,1288046537804562449),(231,1414163272303001611),(232,272364944707050416030632632346),(233,968389382498607239),(234,463918595677175822),(235,1288065229636419601),(238,495431697165582368),(239,4058553944632155430941),(240,60478978572310),(252,14831960096),(253,995415378376646854),(254,911232676665532743879649370157),(255,222104838832168),(256,76473745654661374050680946),(262,3800263490556664102922),(263,11437526317883373985814),(268,62126769504288),(269,1044962120432017577),(277,117277610963797497126060049),(284,9335174030107346280562),(294,1085485721588998279),(295,237511155449912),(300,4132561606655254863912),(301,4169450600000951689248),(304,968387731620216967),(311,86744523027300971893227546),(319,1360149214235279398),(325,226506979270688),(327,299616248301339463385859964953),(330,103670001262959565684015136),(331,846778493143672122828983975942),(332,188022327492678),(333,117270416481403871927992337),(335,33852284366665173325643792),(340,96723363845181756778397728),(345,8080367519106376925206),(346,299616248522722925113529073690),(354,13651113095329265180691),(356,1139543210299138205),(357,495431695286394897),(359,76473745587108477003858034),(360,100617327632498),(361,102816350888050),(365,716158662482206859),(372,1000370411501929859599521161248),(373,121509995208846),(374,495439394887696398),(378,13023964301730452537376),(380,139102986379445),(382,136904768463029),(394,72846304045475188767637681),(395,8892371093253520957623),(402,9298086840439994327101),(406,495431695890382873),(409,1040453024588947570),(411,193522435842080),(420,1121530463137374361),(435,9335156003616356540603),(444,1139547609016713330),(448,279807698175818435467558510606),(463,7084261372214456352794),(467,6936814367593119171712497632755718),(476,1040445322906222615),(482,1441187618913452064),(483,960756330244797690802749276192),(484,1441187618644951072),(486,34760380864092824857591840),(488,355814609279770649),(494,1139547608681250930),(495,74962293182698311858643142),(508,8560329705974331457736),(518,846785747252068704455485931592),(525,128103306305670),(527,71946777681972486200700469567958466566),(528,1139547611030061237),(532,9187582048277229666418),(533,76473745533045489326555250),(538,105563720744993),(541,15200626083972870701088),(558,503638508511097501599067267999990800597032),(561,8338914710249687531634),(575,11806208973589243486237),(577,27918860398),(583,8523328116585467928607),(586,11806461178467179749408),(589,1585388572453232672),(590,114363102060679),(595,9150449853955188408377),(597,23623073824),(600,118211795902578),(602,120410819158130),(604,120410953375858),(605,8523382168583600005267),(607,120410684416114),(609,963886882650996851),(610,8523364152535822884978),(611,495443793270063126),(614,10552465401716840595487),(619,614090802119094934014599331872),(629,188022327492630),(630,188022327394326),(631,1540278906820018198),(633,614090802635648843658031538208),(634,2312467067921468126577799649820703),(635,14943150779228091572246),(648,76469022698138223675637792),(649,1558296054712647754),(651,1558296054712582170),(652,1558295504352788506),(653,995413179554685074),(667,4464634545524208705568),(674,1139547611030315221),(679,1139527816330846322),(681,9187564043225508986995),(682,13873000950870357991480),(683,3210102807979733803030),(684,193521630052369),(685,60479246688285),(686,55010220384028987591221262),(688,1855549572299366432),(690,53170438334111096570304130470648160262),(691,10551947470165694996494),(692,12322888959833657655327),(694,43432857034774),(695,986404326132990066),(696,495413553277353998),(697,19647110820264355939139598),(698,16926990841650492131688462),(699,414366903872913440),(700,97863179329587),(701,1000367381845531651190460612648),(704,124258908258418),(707,76473708761179823164465352),(708,111829918476953286232129607),(717,16926990841650492131721238),(722,11806461178465904492561),(725,16175046832),(726,7302553858654636839461814853238822),(730,1139531115805499549),(733,4058693564466270035987),(734,34759827421229969580310534),(735,86440373038946707107471389),(736,224314666877000),(738,274848985256260000613321138191),(740,136355549855927),(741,9335174029560409325768),(742,4132561606655254822952),(745,1121528812594897041),(746,4058675552816539623446),(750,7583948832),(757,544997681681334304),(759,542281209871170356056636514318),(760,9335043406478376927403),(761,12885172255),(762,13577312605488510992432),(763,1504246261309030431),(766,963870386419859479),(767,614088083290492036487918715022),(768,4464526432741584461856),(773,130875518249295030963847200),(777,8855473083357954768918),(780,7504798598752878630140239046606888),(781,134705409843314),(783,36573216069575573567225887),(784,33853797224876791600390188),(785,134155586912370),(786,1085484072322023622),(787,134154512908402),(788,1044962122311057585),(796,61479310120983581738122350168600051751),(797,76472675203013759916572697),(798,136905641074802),(799,136905640812658),(800,139104664330354),(801,139104664068210),(802,4464580488033217216534),(803,9335169526511208890573),(804,9335137989766931775669),(806,9335169523759611019379),(810,206716307144808),(811,8892299034010014236811),(812,206716307144760),(813,206716307046456),(815,10469744731),(816,62266542601570839607631894),(817,777500097263769103972054827067),(823,1711436585663037500),(824,33550089841283957222793242),(825,1085485721589457035),(831,74962256118053584033284126),(836,544996034158518301),(837,11437499269896189689875),(838,12322920480632666726414),(839,3473518),(840,4612231017210392838176),(842,11806479192865622130720),(844,193522167316512),(845,76472675203013759916769312),(847,213311497658440),(848,777520040665260331767880409137),(849,213856219643910),(851,216055242899462),(852,216057524879400),(853,218254266155014),(854,213308745809960),(855,34456636623030742931537938),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,3449143),(860,4169450592853186543648),(862,3547451),(866,1540340481685938263),(872,2398310943702107897862),(873,3383583),(876,344402313536241508678005260225543256924174),(877,3514655),(878,495426749027729430),(880,66528239009848),(881,3539054),(882,213310893555784),(883,1121517817948725405),(884,120960977133715),(887,3186987),(889,2140020494574620327942),(890,3440750),(891,56628540162062),(892,3547439),(893,8043708259925788049435),(895,1621356895795740712),(897,3383607),(899,10588931028657937719318),(900,8523413693780991590534),(902,3547447),(903,3383611),(904,3416379),(908,282266651374322594358569009170),(910,71635385522569407101362208),(914,3547457),(915,3187015),(917,37480131907821365445066780),(918,3318091),(920,222656742391880),(921,224306009833544),(922,1441187618913386528),(925,11806479192865622130736),(927,1017933926738837618),(928,3481935),(929,3514703),(933,3187027),(935,10551929453568162258970),(936,3383639),(937,6491118822200121287219812470317070),(938,3449175),(939,3514711),(941,3383643),(942,86747511944829247800213530),(943,3514715),(944,8855256894083166822423),(946,68726859456544),(950,3506286),(954,222653185146895),(955,3449191),(956,9335169526510470668403),(961,1085494518957547718),(962,4132561611054912176177),(963,11806208973589243494429),(966,56628540211214),(969,475402222943967896214251495438),(970,3416435),(971,3449203),(975,132505983885488),(977,4243246565351491977242),(978,495431696897015825),(982,76473561092630749182853276),(984,4612231017211601059900),(987,3383667),(988,8486488679886492393677),(989,103375628089504463476916294),(990,86441553801710807428620317),(991,495428948319420442),(992,9150449851753615007760),(993,1139528917520367730),(1012,66527836110880),(1024,842271545871089778),(1029,708177871660773688811612012558),(1033,102260688543771),(1034,9335137985368885264541),(1035,8486213926214093299735),(1045,8486186851288941322263),(1054,7896044219949998620695),(1059,83566574952471),(1063,8523391177432659263695),(1075,1067474072664383642),(1078,8043744286519219970071),(1087,1121528813870358728),(1091,9150080492256767639584),(1104,16108011631),(1105,5111783787106088958546264502444146),(1106,1080990366620844071),(1108,495413553277386774),(1109,3449209),(1112,12322920488329584156742),(1113,14430077081),(1114,544999331955408928),(1116,1693419988130340967),(1117,360305564456271894),(1118,616566985867709920896671506464),(1119,3088695),(1120,616566985867709920896671514656),(1121,103375185313601849316196424),(1122,827016490278240978391219650574),(1123,7382630432),(1124,43432857034778),(1125,3481959),(1128,116562125701262),(1129,116562259992721),(1131,990912328638808198),(1132,3547423),(1133,1360143716006101034),(1134,1441214007528063008),(1136,13872514559911175979064),(1137,114363101986887),(1140,10551947473466041819150),(1141,9335038907277064642675),(1143,8043712770668483002454),(1145,11437526296992653131814),(1146,990912328840626290),(1151,10552519508134287638559),(1152,1040449725315334286),(1153,8486470661086043594866),(1154,292766963208470545),(1156,563013731270230048),(1157,3514721),(1159,3383406),(1160,76473450461718548955234418),(1162,414381199000682528),(1163,623987673857896919474481913882),(1165,3099395317540793450536),(1168,1139531116141191322),(1169,3481903),(1171,36574286156372784414244886),(1172,4464634519132641361952),(1173,215421213946507966182341214239),(1174,19647073926779507122053142),(1175,4464607497534541529120),(1176,64382089016960390979043464),(1179,292764764185214993),(1181,2547999),(1182,1292563332980850710),(1184,139103053766856),(1186,3416445),(1188,1139547610090455154),(1190,3357699279667662995482),(1192,563012080190840864),(1193,1135012671697158205),(1194,8486340029205837258813),(1195,138548934615101),(1199,132505111175335),(1201,8486340030308973068315),(1202,60476361097254),(1203,16174882992),(1204,1441214007528095800),(1205,62129386946608),(1206,1966191),(1207,10552357313124948500506),(1208,1441187618644819985),(1209,5128429063863818928134),(1212,9335151499467107565724),(1213,864792845160382608),(1214,986406530055766216),(1215,66527836307512),(1216,127008760782983),(1218,113812741693455),(1219,7084369466306188484638),(1221,1918659564040838266886),(1222,1693419988063002680),(1223,105561236906039),(1224,136352327213111),(1225,136355549855849),(1226,4464580488031405129753),(1227,19647258443765338347929626),(1230,1044962121573064870),(1231,9187514496482379686092),(1232,132505379938511),(1233,13208364209366475784247),(1234,11807033205447031390240),(1235,1139531116342493384),(1237,136355884990579),(1238,1445686270402904086),(1240,990912327095312498),(1241,139104060407989),(1243,8375758671996754477194),(1244,1085481323139809415),(1247,132506722107441),(1249,164380478373928),(1251,1288072926284996630),(1253,7382728736),(1257,1810641),(1258,1085485721589465289),(1259,113263322407050),(1260,1017933926604423282),(1261,9150670557827942711496),(1262,16980254908),(1263,968389382498336903),(1264,9335174025161289031864),(1266,1139544862251253964),(1269,495445991957463066),(1271,495428948319354906),(1272,8523377664984039940300),(1273,9298276030116244635762),(1274,118211594494102),(1276,1585333594590093344),(1278,120410617782426),(1279,1139547610761887858),(1281,132505110650929),(1282,4612095881731566207007),(1283,544997681681326112),(1286,990912328639299788),(1288,981899081869263046),(1290,1121528813870252208),(1291,139102986346675),(1292,124528251687765580307496985),(1293,1135039612819579088),(1294,62126769537056),(1295,1040449725517127830),(1296,1121511768218574962),(1297,114363102093451),(1298,414381199000338458),(1299,2878034390303264292870),(1300,26296202859679909463449626),(1301,1085494518957400233),(1302,76473708761179823500034248),(1303,9298280541963484414134),(1305,68726858973213),(1306,123623216985036756824997898),(1307,37481165033591829437407264),(1308,14315218372491477352488),(1310,14905261979072161218600),(1311,8486466158589753491595),(1313,1139534964968824946),(1315,8080583716077746520086),(1316,1121523315976364201),(1317,113652309244507547402813512),(1318,1040455772629557383),(1319,113652751979878864227467348),(1321,1121520566459342962),(1322,66499000716595771708375155),(1323,9187442435589269823671),(1324,1504245711217672223),(1325,74961333870937287085711431),(1326,1139547609620996210),(1327,10552519497145816055840),(1328,360305564456271886),(1329,11437373169657520209951),(1330,777500097263769101223275757627),(1331,1121528814205984976),(1336,9297654444846712487968),(1338,12886196257),(1339,72846488431799445993488416),(1341,76473745654661923538010226),(1344,76472675644421508376887484),(1345,626470506182420868841535438992),(1346,118209782145162),(1348,1040449725516931207),(1349,120402764980251),(1350,495431697165647904),(1351,495431697165647903),(1353,1139531116543705242),(1354,409863304178434077),(1355,103674724075314191601696800),(1356,121510397804696),(1358,792357796324581029851909455904),(1359,118211594018951),(1360,4058693556219932827670),(1361,15168348274),(1362,139103053611165),(1363,1085466478122434705),(1365,1017933924591100018),(1366,1085494518957662409),(1367,1121523315976626377),(1369,990912325082046578),(1372,1139534962821079154),(1374,299601136654793800024525520911),(1375,138554640228553),(1376,1121520564580032626),(1377,9335038901779036323954),(1378,990912328638914717),(1380,8892371099301170544844),(1382,1139540462862295195),(1384,8523382168583667310797),(1385,495431696897146912),(1387,118207768879242),(1388,63475173277808086433841299),(1390,69823804902845401987997718),(1391,4612181450124486377504),(1392,14631428297),(1394,120960977158219),(1396,139100906021032),(1397,1099002568590942322),(1398,121510733349021),(1399,9335169526508390031475),(1400,1139544862318362829),(1401,132505379938449),(1402,16711868620),(1403,1121523315976560841),(1405,16711778457),(1406,76473708756653131980701811),(1407,1441214007528095776),(1408,1139547610493157490),(1409,11806479192865622065184),(1410,1139547610493149365),(1411,1139544860908806325),(1412,1139547609687875765),(1413,13208918155969268596774),(1414,85765866643483),(1415,139100905865373),(1419,130306826453197),(1420,986406526230118514),(1425,76473745654662473360932978),(1426,1139547609687883890),(1427,1044962122311327951),(1428,1116998272919207993),(1429,9335174000970690699378),(1433,936862535235281035),(1436,990912328974811250),(1438,10551929453568162258958),(1439,130870278549740190469185550),(1441,1121520566325100658),(1443,1135039612819472587),(1445,9298280541962209190092),(1447,1121528812326559913),(1450,119861197529289),(1453,1139547610090717298),(1454,1499166),(1455,1044962121035997319),(1457,1040449725315375251),(1458,56630687948822),(1460,1121530463137489065),(1462,8117553784115227156620),(1463,936862535436583047),(1467,11806479223652350337056),(1468,37783396492972694723559456),(1469,27808651550416138681237526),(1470,9187564043223428407410),(1472,10551803340134145040398),(1473,119859249930267),(1475,132506722214088),(1476,1139547609687761010),(1477,1121531013564825808),(1478,9335174030110165172429),(1487,1139531116543623282),(1489,1842004685268148230),(1490,235302870851615),(1491,213309618290737),(1493,1824007878944710662),(1494,1139531664151781490),(1495,222105711312945),(1496,9335174018562608398450),(1497,119861130453138),(1499,2878034390303264333830),(1502,4058693556219932827662),(1505,8523382166934332252302),(1506,76473081472792229632860314),(1508,1837662170402906144),(1509,936862535235281031),(1511,1139531116342476954),(1513,1017931725836279922),(1514,130304208887976),(1515,19260997664),(1516,463914196288331787),(1520,76473745564587181741637746),(1523,1040455773166624934),(1524,11437499272096421175334),(1527,1121528813870399654),(1528,1040445877024710791),(1529,127007486189734),(1531,495446541847486481),(1532,1859699),(1533,1049465171377447046),(1535,1121528814205796553),(1536,113260302041103),(1538,1540278906819895327),(1540,105563720646689),(1541,1121528813870252205),(1542,8855274911783164182555),(1544,15975375799527758094353),(1545,1080977173152120881),(1546,927847086958313487),(1547,164378196393990),(1548,1135043460707532914),(1549,8523328107792261324935),(1552,986406525491798130),(1554,1139547610761625714),(1556,66497856869814173953056908),(1559,1085466478122467473),(1566,16644677784),(1568,981898531710288010),(1570,299616250183069518730073735199),(1573,14362976408),(1579,927847086958428193),(1580,8117553798962124275826),(1581,1135039612819472525),(1584,9335174030110097776754),(1588,11437499272096421175318),(1589,1035941176207327271),(1590,1884271),(1591,7600923335263932358715),(1592,1117019163639873575),(1594,9187564043226314096808),(1595,1085495067438088337),(1598,11437373169657520111647),(1599,6125560065549484678394083299966982),(1601,11437373171306787553299),(1604,28724166766),(1605,15435489319),(1606,1139531116342124698),(1608,1687663),(1611,8744693534779314937998),(1613,222659493994568),(1614,91284894135800281652625446),(1616,1040445877024596103),(1618,1751932692720738310),(1619,1121530463808970936),(1622,1751930493697449994),(1623,60479314075680),(1626,8117526762517664342156),(1629,1121528814205984849),(1630,1918659564041710747663),(1637,9335174032310597722319),(1638,960732748443412460455709827110),(1639,950361788171845811),(1640,9187564045975429071030),(1643,1085494517279621265),(1644,1950137255880548374),(1648,1135043460169924701),(1650,1085494517682217105),(1652,100063678832697),(1656,13208332681419566997559),(1657,13824679951),(1658,1121528813870096557),(1659,1932107468168159302),(1660,12765664862997775466522),(1662,15436726383),(1664,136343804387383),(1665,9187577548526832779416),(1666,1121528812259319953),(1668,139104933027954),(1670,16107815023),(1672,1085495067505229969),(1677,138542827675707),(1678,9663930383),(1682,19647221518752542554808326),(1683,117651435413527),(1684,1121498023584923801),(1685,26296534905579585715617823),(1689,321263112565330333312722423503567937839244),(1691,76472675473257231524511897),(1692,1085494517749383337),(1693,76473450488742895968469198),(1695,1139543211641249949),(1696,27506087995559712257204238),(1697,1288047087694594065),(1699,1139547609620979900),(1701,16106659889),(1703,16106790991),(1705,9150512907648506642489),(1709,16913219677),(1711,1824007880823758854),(1712,33853797224871844670505009),(1717,1035933478015516705),(1719,927843788423381007),(1726,105563317084191),(1727,105563720712225),(1729,1135020366264770638),(1730,936862535235395729),(1734,34759975013187609233186838),(1735,1040445323107950673),(1738,72846304009446391815987376),(1745,9150666051479267893455),(1749,1040449725651345550),(1751,75264524642103368145567896),(1752,10603733025),(1754,1540278906014588953),(1756,113813212414094),(1757,1139531116678127770),(1758,1085481323139833991),(1762,10604478497),(1766,6287829244992428595538186706436102),(1770,9150666030035837517881),(1774,96718677800160054364004384),(1776,1135026966689980494),(1777,1540287703248683087),(1778,981863889644298289),(1779,16711868440),(1780,8486322015906839584791),(1783,139104060407869),(1788,1121528813870227632),(1793,9298194926832661831741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269432d84731405 0x242c38d87a10d32 0xc04634870b0e06 0x7c2f588850ca6) (w 0x196a019c00d10aa 0x1c6c3d089a51406 0xd6329800d003e 0x16a2025c2230dfd)) (q (w 0x210c5f482270b0a 0x1dfc0258207160e 0x10e4445873100b2 0x1a64315862d080a) (w 0x242c32c865b131a 0x1c7c39187031156 0x17ac442852d0e36 0x12e0068855003e))) (q (q (w 0x242c01a84730d31 0xd600f870b0e06 0x17ac44289670c91 0xa1c0068855003e) (w 0x29dc43385d880bf 0x18b40bd88b508e6 0x222c6ad89570552 0x2214296820500be)) (q (w 0x215424a836f0bd6 0x194c180804b134a 0xdb202fc00d003e 0x178c02a8bd5056e) (w 0x1e8423987b714ee 0xe140bd8659116a 0x356c4ab82a90c5a 0xdbc10380591116)))) (q (q (q (w 0x12c4d2849504ae 0x17ac44280350ca6 0xc040068855003e 0x34e4636403580be) (w 0x194c18089a5050e 0x222a02ac00d003e 0x11cc45a862d001e 0x2214296803500aa)) (q (w 0x215400f804b0bd6 0x95c48d4035801a 0x18c43178405045a 0x25fc5468ad30872) (w 0x7c01a87e90dc2 0x22a201ac00d10aa 0xadc2bc404b82be 0x1561098cf1061e))) (q (q (w 0x2de202fc5111395 0xbd419b407986ee 0x2365d68206810b 0x18b41e68589025d) (w 0x1d442998765094a 0x24619b87670f6e 0x1adc3aa819d09d5 0x311467b409d9156)) (q (w 0x10e41d3409f974a 0x1d5c20080150076 0x78445485711396 0x2d0a00ac8c70eda) (w 0x1bec48b40a1896a 0x4bc200840c8147 0x1db44e588c70eae 0x11cc1438a14814b))))) (q (q (q (q (w 0x33d426e8cb48153 0x752030c0610ba6 0x16f403b81b70086 0x1d0445884771bc6) (w 0x231c08188d90eaa 0x1b8c37a868f1396 0x2ae1f085e116ca 0x27ac67c8bb7036d)) (q (w 0x2c63b6875f0db6 0x167432d88bf17d1 0x2de0828d8c8167 0x21ba05dc04f10a9) (w 0x176c41740a5814a 0x20bc41a8a371066 0x32e3de88088183 0x1b8a066c1051151))) (q (q (w 0x5d456c40cf8c16 0x34625f82d1021e 0x85a069cb77174d 0x16a4317837100e6) (w 0x1e043998ba70dd6 0x5c35986a30d4e 0x6452c4017851a 0x15ec39686b1084a)) (q (w 0x5e00b828506b2 0x81a039c0811061 0x204c46440818592 0x35643981ad14ea) (w 0x29c0c640d790c6 0x213c2ff8b3300c6 0x12441f889f11b2a 0x18c04f886e80c7)))) (q (q (q (w 0xb2c3fd87cb161e 0x6b441c88490d12 0x27e5fc80d71456 0x3bc03589010149) (w 0x29e2c18aa1177a 0x27e06b80d5013e 0x365406ec473118d 0x2fe42c180a5062a)) (q (w 0x27e06a809f10c6 0x3540d680a31099 0x35405388428147 0x324404fc09f0146) (w 0xdbc031808e8147 0x159c530826f08e6 0x18e1f88165035a 0x23e03581af1a39))) (q (q (w 0x23c2b380630eb9 0x293451583f110aa 0x1b14234406382ca 0x1b5c20e84730eaa) (w 0x5942b38d4114c2 0xf6c4a640a5894a 0x29403a808f144e 0x289407e81030a62)) (q (w 0x18c43784a51b1a 0x3545fc884302ca 0x297a031c0a3013e 0xb244d5409f8eba) (w 0x2fe45568aa50d02 0x28a41b78c6f10de 0x20a46a982c1056a 0x213441d86fb10d2)))))) (q (q (q (q (q (w 0x1f8a051c0d5035a 0x365407a84891166 0x21241f8831515ba 0x26fc1e440a5904a) (w 0x191438f84730b3a 0x414424809d0aae 0x29443784a510de 0x28c41c8825094e)) (q (w 0x26ca052cbf900c6 0x1642fd82070b56 0x2c9c4188d950b66 0x28f206acbf9062a) (w 0x1ac411585a506e6 0x2dc41840df8d46 0x28c05280d510de 0x2814445406380c6))) (q (q (w 0x29642180a390aa 0x1dd4380406380c6 0x38e2d9821a81ab 0x2a52072cae11549) (w 0x1d7440288e904ea 0xfac55289cb01cf 0x3ae0b2852d03f6 0x2a0c30289b3154d)) (q (w 0x3b60718a110b9e 0x594073865f1395 0xdbc1cf40e79086 0x2a0c1ec854f01ff) (w 0xb2469f820719ca 0x3ac07683eb01ce 0x35c0d6884302ca 0x27c4e540e780c6)))) (q (q (q (w 0x5940d6852d154a 0x27c07f8680813f 0x123424889a10c82 0x6b4421816501ce) (w 0x18e42a806301ae 0x18c04fc1ad076d 0x2ca031c873014a 0x2965f38b270412)) (q (w 0x18a059c1ad18ad 0x34343f440638be6 0x39e0b288c881af 0x35a075c4230b75) (w 0x21dc43a80ed88f2 0x18c44240ff90be 0x15b40d9804e8213 0x12142b0410d9192))) (q (q (w 0x29e22980a68223 0x39e43480e71091 0x7fc39680eb0ee9 0x1d4195832f06e6) (w 0x2ef44f58219143a 0x177441d86fb1a1a 0x42407f81ad01ce 0x3f44c540e780c6)) (q (w 0x1ac077890110de 0x2a84195832f06e6 0xa4c3c9807b00ea 0x22244b68219143a) (w 0x39c03188851086 0x18e2f9885510e6 0x1c45fb8a8b0d19 0x1d0c41d87cb1192))))) (q (q (q (q (w 0x57400b40718eda 0x15c43b6874302c2 0xa2414686e30df2 0x5e4fc82ed1192) (w 0x1fec4a985410f61 0x5c43540e79096 0x173200bc90f0ece 0x2ddc3d8866f0a7a)) (q (w 0xa2400b83770c5a 0x1be43928753051a 0x5e48787af0dc6 0x21ac65280d315bd) (w 0x1c9400b807f00f6 0x232424187950dc6 0x18bc16240178bca 0x1a8c39988a9018e))) (q (q (w 0x1e5435686b5194a 0x120403d807506e6 0x120c195832f08fa 0x86406b804f143a) (w 0x329451c40c79a1a 0x40c14682890106 0x17942ea88c90f26 0x1eea041c5dd00fe)) (q (w 0x2ebc3a58c9b0802 0xcac3ab8539174e 0x2a3c5d28adf195e 0x272069c377118e) (w 0x1fc405409d820a 0x1b6c44487b110d6 0x17206bc1ad0eda 0xf6202ec1ad14ea)))) (q (q (q (w 0x6466b81550b82 0xbb459f8a59050e 0x14a4330807f083a 0x242c0a8807113f2) (w 0x2e9446487790e86 0x21243fd86e301ce 0x1c602e80631076 0x24146828912e5)) (q (w 0x40c18c81dd043a 0x285c1b780ef01fa 0x1a0433082df05f2 0x12dc26c886f0f5a) (w 0x2952073c063095e 0x1de450680e71592 0x360a073cbf900c6 0x35c4448583002e))) (q (q (w 0x143c03880e712a6 0x1c62f3805d00c6 0x2041ea8aad14a9 0x2065fc87791a7e) (w 0x272c64d877f1495 0x243c3d0862d0b06 0x2e9448589f91092 0x179c41d88491096)) (q (w 0x35e5fc8a2b0102 0x22244318583002d 0x1c404085e70a1e 0x18c02e8bf91456) (w 0x18c02e807101ae 0x1de44be8a0c802f 0x18c1548bf9155a 0x5c487871b00ba))))))) (q (q (q (q (q (q (w 0x283426a8a5480e3 0x1c6c03882a90ef2 0x1740318017121e 0x20ec0768844802f) (w 0x1fc6a5879280bb 0x1c4063886480e3 0x324400b888900ba 0x5e42a81ad14ea)) (q (w 0x77459f83871979 0x1c6081857080bb 0x1dd463f86ed042d 0x12ec004408180f6) (w 0x772063ca4d00b6 0x1a8a040c7930102 0x2e9c017877500e2 0x2f404083bb175e))) (q (q (w 0x1af437c85830012 0x2fe452683010dc6 0x16c34d832b065e 0x10143c2402f8a5a) (w 0x2b7c29c86550cde 0x1e8444583770c5a 0xbc21c890f0f5e 0x1d9c2f388c70956)) (q (w 0x21bc4448843121e 0x18c5fc8017018e 0x95c3188620805f 0x24bc24a86e112fe) (w 0x160c41284a7118e 0x20c419180a480e3 0x21bc04e8830814b 0x1c437a8bf9014a)))) (q (q (q (w 0x22243718725005e 0xa62017c0170bce 0x11bc39583db0946 0x12ac21d84730902) (w 0x1d5c4878767118e 0x1e4c1ba806b0eda 0xa4c50e884312a2 0x21bc031850f110a)) (q (w 0x2fe400b802f1b46 0x19541ff86fe805f 0x81c315877d0592 0x2bbc34086a9100a) (w 0x1c61b7837306ea 0x13241ec8bc50f05 0x143c402872b02ea 0x9ec4cb409d8cce))) (q (q (w 0x1cd438d86d31702 0x1cc45d780d782ae 0x2934004809d0a76 0x9d406b40e780b6) (w 0x5d413781b7100a 0xf6425b8bcf02a2 0x10e403880e707fe 0x1ea425586990a5a)) (q (w 0x29340048a2b0ee2 0x1c63bc805b17f2 0x6dc0dc81031949 0x34da073cba704ea) (w 0x5d42a68b6d00d2 0xdd45778805040e 0x2364073873506de 0x28ac3bc80710e4a))))) (q (q (q (q (w 0x16c5fc8a4d0012 0x326c3bf86fe80d3 0x1ea434c8655080a 0x39c58140718ee2) (w 0x1a44038872511b2 0x1a444583770c5a 0xcbc198832b0fde 0x1a65fc80c710de)) (q (w 0x274143837501ad 0x10e42ce84050c0e 0x12ac34c865b08e6 0x39a038c7710f52) (w 0x23641e283c906e2 0x222c3bc80710e4a 0x16c03480790012 0x31c4378843149a))) (q (q (w 0x1a64b6888917f2 0x5c444802f19d2 0x414019407180c6 0x29443780711062) (w 0x18c01780691086 0x29d45fc80171112 0x1ac04a4017835a 0x1894236852507b6)) (q (w 0xf5c21384890a96 0x5e00b8854805f 0x1fc47a8a5b0db1 0x1a625c83171282) (w 0x16c25c8a85143d 0xdd40e8847e80e3 0x1e6487871b02ae 0x22a429681510115)))) (q (q (q (w 0x2acc46b40959396 0x3bc5eb89c6813b 0x2742968aed13ea 0x1f7204ec4b91512) (w 0x55c1988b190236 0x254c4648a8d02a2 0x222400b806300d2 0x1a664888631086)) (q (w 0x18c034809d10c5 0x160c0414069802e 0x210c034886f10c6 0x353c2f740699112) (w 0x3434431809d80fe 0x20c43140c78972 0x18c2c180c710de 0x1a44218889002e))) (q (q (w 0x21ba034c1ad14ea 0x1a404f40839632 0xc642c9803680d3 0x2aac168810f0102) (w 0x1f546508009017a 0x16c2c187ef0596 0x31e37186f90602 0x3ae45481510565)) (q (w 0xc6c197832b018d 0x222a063c63b0d36 0x11cc29680c701a6 0x31e28788c71396) (w 0x6e427683db011d 0x1dc43b388d90ea2 0xde01b87d481a7 0xdd406b8bd7039a)))))) (q (q (q (q (q (w 0x250440285b102ae 0x2206bc52d0a9a 0x2b0c25f85b116be 0x3b602d89210a4e) (w 0xf6410383eb01c5 0x173c2e886430c82 0x19c2071c6830d02 0x3b40a880e306de)) (q (w 0x236407340d781ae 0x24242bb87710c6a 0x1f52071c3770956 0x34c48286991b1e) (w 0xa44652829a81a7 0x1fbc60d87d5073e 0x2400580d301ee 0x14b42a088051566))) (q (q (w 0x35c445837701c6 0x21bc02d8843018e 0x1a403181ad00e2 0x1fea063c0171112) (w 0x3284004805d1566 0xcbc19587cb0776 0x21142f5855915fe 0x231c23986e300b6)) (q (w 0x14b448787670e36 0x21bc07580fd1396 0xcac04040d380e2 0x22142f58293065e) (w 0x34c040c6e30df2 0x1c443780eb01fa 0x25b418080630b06 0x31c444801700d2)))) (q (q (q (w 0x2bc068800880e3 0x6b40388d7f086a 0x18c034805b002e 0x24239849c802f) (w 0x3bc0a88b631176 0x5e00b809e80c7 0x252034c10501d5 0xfc425c84f901de)) (q (w 0x256034886e80e3 0x1d4a00bc01710a9 0x81a04fc1b71a4a 0x254444540318062) (w 0x21cc2ad8804815f 0x1db436d88fe818f 0x346421801719fa 0x2322069c37503bd))) (q (q (w 0x35e4218863161a 0x14a421780030379 0x153443188c902a2 0x5c068877901ae) (w 0x1cc43940d19062 0x33f442188630602 0x1e44024073802e 0xdbc4c88a8c81af)) (q (w 0x127c30b862b0d02 0x33f437a8797141a 0x38c2a680d681c7 0x1cc3bc88430582) (w 0x1ce00b80d119fa 0x161c21880dd08d9 0x1e4a068c0031372 0x1ac04385671bca))))) (q (q (q (q (w 0x31b464486db01a2 0x1cc00b888900a6 0xf62068c8311086 0x1fbc4ea858709fa) (w 0x45a06bc165051e 0x6a206ec4fd08ce 0xf64024805101d2 0x1262c38aa50862)) (q (w 0x37402486731881 0xdbc14787ef01ae 0xdd44028165056a 0x21bc4398165056a) (w 0x5c4448873016e 0x12642180d100e6 0xb240f880e90061 0xa643f7849f030a))) (q (q (w 0x276c1ed8a190ba2 0x11bc516886f1282 0x124412680871b7a 0x14c00282cb0faa) (w 0x1d5c48781ad1062 0x98402940318eda 0x2de191805e810f 0x31b444480170062)) (q (w 0xc60398049002e 0x22244428a071061 0x12400b85c88093 0x96433740318062) (w 0x1ce018888a8093 0x14f4195832f0091 0x2b7c6578a8d0f5e 0x179c6368377121e)))) (q (q (q (w 0x210c03988890c5a 0x14dc4424049802e 0x2b7c444862d0cde 0x243c3d7888b06ee) (w 0x5c42180491142 0x16fc06940318062 0x2152024c76d0db6 0xf6c5e540318062)) (q (w 0x21bc2b482991076 0x14a4045849f083a 0x14b423987cb0a4e 0x14c25588c70596) (w 0x1d0c48787671082 0x17a039c76d0eae 0x21240188073094e 0x28dc4244073802e))) (q (q (w 0x1cc42540d1908a 0x34e4d0846e80e7 0x22a04cc5470131 0xcac04f40d783f2) (w 0x100439584cf0dc2 0x40c293849f0532 0xacc29684390366 0x35c43788c70956)) (q (w 0x1d9c38d81570a1e 0x1db43ab86db121e 0x1cc44486e30df2 0x35e0188b8302a2) (w 0x3760ea81b316c9 0x20e07781050105 0x1e6452785a30d3d 0x146400086a30996)))))))) (q (q (q (q (q (q (q (w 0x11b420e85bb0a2e 0x35bc03a87cb0922 0x243c3d081ad1a86 0x6dc008806b0ebe) (w 0x2104454876d0db6 0x211451b88408003 0xc4424883f0002 0x28b2000c01701ae)) (q (w 0x290c4d0811707d2 0x232443140e38afe 0xc5fd8d1081cf 0xf7c323846d0862) (w 0x15fc55c87d50922 0x1b6c0db8d4300d6 0xe07380e30eda 0x6c41883230d35))) (q (q (w 0x27ac4fc82968037 0x37a441483e100ee 0x6c437886d0e9e 0x1d5c4878767035a) (w 0x1db436d81b70022 0x5c01880031152 0x1b603680de8037 0x1a6451f83ff0025)) (q (w 0x11b432384310956 0x3f403687c90922 0x38c437886d0e9e 0x6dc03580110036) (w 0x22a438d87670db6 0x179c001890f0eda 0x39a001c031002e 0x25bc437401381ae)))) (q (q (q (w 0x6dc03580868037 0x2212036c76d0db6 0x21bc07e8081146e 0x4c454830100da) (w 0xc400088890006 0x2af2036c0d7002e 0x287410c837106e6 0x10fc0f88d3280ef)) (q (w 0x1fb41b784410886 0x125446981491006 0x20bc3e9807901ea 0x28dc487871b035a) (w 0x4440358b5507b2 0x15fc5218885121e 0x444480030062 0x1b6c0db88a90026))) (q (q (w 0x35c00b806d0eda 0x1d3c06088328027 0xc018801310de 0x1b6c06b80011112) (w 0x222c00b806d0eda 0x19045b78a2c8003 0x2aac001c6230012 0x1244236857f0a42)) (q (w 0x350c6b787cb00b6 0x4e0db806b035a 0x342036c1d30011 0x1cc3b686db0026) (w 0x35c00b884b1082 0x276a009c0310002 0x27d44a08c591a76 0xf3c2a140738972))))) (q (q (q (q (w 0xcbc2438baf00ba 0x12ac02f84390656 0x1acc3a48763118e 0x1cc43780fd0eea) (w 0x6dc6a1801100ea 0x1d9c36d80ef10d2 0x1db437188a91192 0x1762f3850f121e)) (q (w 0x12d451683ed0011 0x1f54248846f0006 0x1b6c0db8d4300d6 0x16c2bf8aab0eda) (w 0x37bc3df405d80ba 0x10bc39f8b17056e 0x269c02889410afe 0x3bc58c84b913ea))) (q (q (w 0x269c028806d1152 0x12e458c89f50126 0x2212028c8a901de 0x21bc07e888900ee) (w 0x22a436d81b700a2 0x4c445805d0eda 0x406b8031002e 0x1b6c09d801a8027)) (q (w 0x400980d70eda 0x1b42000c0170062 0x2a3419580530016 0x5840ae887715be) (w 0x6da005c37702ca 0x31417082c701aa 0x2a3445487bf0db6 0x210c1bb800b0eda)))) (q (q (q (w 0xc41808001002e 0x2e0008667019e 0x5ac296838b078d 0x30c08185290d46) (w 0x3745b2841d0086 0x243c3d7871b0a1e 0x15fc60c401382a2 0x1a8c5d781b08037)) (q (w 0x1c6c5bb80750eea 0x2644044043921e 0x1fbc1988a8c80a3 0x2c64045811b00a2) (w 0x27a028c1510972 0x27ca029c1b30206 0x199c2bf89d9004e 0xcac029876d0eae))) (q (q (w 0x1c6c36d86f91112 0x243c3b686e3151a 0x5440ab805110de 0x2c0188667002e) (w 0x9e000884306ee 0x6e25c86670035 0x8a407e82e10e31 0x2a3445487bf13de)) (q (w 0x9c00d886f15be 0x5c180884306ee 0x6e00580010062 0xc400580170275) (w 0x83c357400b8036 0x1b7435b83890192 0x21bc08286f5151a 0x212401880010016)))))) (q (q (q (q (q (w 0x129c41280171082 0x33443740278036 0x6c41280270016 0x22246ee88308017) (w 0x6c005890f0e36 0x600b8c6d0002 0x2152005cbd7036d 0x642a81db0002)) (q (w 0x5e31f83410cc9 0xa2a00dc29d0791 0xc7c00d4027921e 0xc62e982068037) (w 0x21aa028c11f1205 0x1b6c26640538eca 0x17643988430eda 0x21fa036c50310dd))) (q (q (w 0x13c436c407389fe 0x1de55783db1282 0x17bc2918473168d 0x1cc2d784f100f3) (w 0x16bc5fc859500ee 0x31845b4820680e7 0x286a03bcb7d1a12 0x1ca040c5af13a6)) (q (w 0x402e855300fe 0x3034005407390c6 0x21e0d6852d0a9a 0x2212049c07f0701) (w 0x11e4049409980e6 0x1652049c59d0132 0x2cfc3a285f707b6 0x1fc44284790526)))) (q (q (q (w 0x1ce039809317f2 0x17540818ba31791 0x1cc43140939122 0x2c5c65d85ee80e7) (w 0x27425c8af500fe 0x329a04cc0010972 0xf6430d8c4b0676 0x20403c88f507f2)) (q (w 0x2afc2d7807700fe 0x134442407980ee 0x264000807900fe 0x136431805d00e6) (w 0x2e0d689630015 0x1ce00084ff1281 0xdbc4aa8d471029 0x642b2810a80f3))) (q (q (w 0x14a400cc41d14b2 0x5840ae828d0512 0x1e4c38d874302a2 0x243c3b688c90ada) (w 0x210c18084e700e6 0x75443d407380fe 0x5440fc8529083a 0x1fc039886f1192)) (q (w 0x584180801880e7 0xa243cf852902ba 0x1d0c0a88287051a 0x23242b687930e36) (w 0xf6403f890f0eda 0x427384ff09f6 0x220a00cc05d1086 0x2b940ea40819792))))) (q (q (q (q (w 0x272c040852d0133 0x5440b08a350103 0x1d9c36d807f1192 0x64437890f0eda) (w 0x13402e884300e6 0x14b42a6800a8033 0x1fc407985648017 0x1e4c149828d0512)) (q (w 0x140c03f88c90ada 0x210c000890f0e36 0x43443e40738032 0x64039886f0156) (w 0x14a200cc863009a 0x544049841d010e 0x1d9c2ee81b7118a 0x1db43a186db121e))) (q (q (w 0x27f4092812880e7 0x24e25c80879632 0x2ce450684411715 0x1b4c3b384ab0a5a) (w 0x2bac0498151036e 0x17bc42284730afe 0x6b425c805102c6 0x212c2a48afa8127)) (q (w 0x20f40a880130a52 0x7545b288c9083a 0x6b4420809310de 0x6b4043401380fe) (w 0x346c1ae40878972 0x29742bf8581056e 0x6dc36a87110972 0x1fc028808702a2)))) (q (q (q (w 0xce458040518026 0x2c8c1d185b91762 0x1a042bf88f5059e 0x181a005cd090016) (w 0x2bb42dc8bff0e3a 0x7e404c40878a5a 0x2e8c04080730016 0x15b43b381510206)) (q (w 0x144437890f1192 0x134000807f0026 0x2e431805d0032 0xc6c1b78b2b18dd) (w 0x20c2009c219143a 0x54437400b8016 0x15c44c288c6802b 0x1dc2026c48f0033))) (q (q (w 0x13742558dab19b2 0x16c031808b0a5a 0x14625c8a1f01de 0x2f9c59382370049) (w 0x21c43b28882804b 0x84c03d8dcc80bb 0x94c379403b8076 0x6cc37b878d0082)) (q (w 0x6e2020c0fb0202 0x236438681b50076 0x18e27186268077 0x2b4421384451671) (w 0x25246678b5a80e7 0x24e2cf89948103 0x21ba04ccdb50fdd 0x745fd409d800e))))))) (q (q (q (q (q (q (w 0x41c63f401d8172 0x2ae109830f1906 0xf40e140b986a6 0x306420878d11b6) (w 0xb041b980ab0c31 0x6c10c82e70182 0x243c38d8293143a 0x1e5c371870d0df2)) (q (w 0x2cac4bc40ab8dea 0x287410c836f0636 0x2f8459240c19a12 0x287410c836f0636) (w 0x92c0628c168187 0xc3401e801104aa 0x1e3446d8be90612 0xdc431c40c58426))) (q (q (w 0x2104160837317d2 0x3261498969018a 0x31614980c512d1 0x320c18780110d45) (w 0x186435682130f1a 0xc740e7835b048e 0xa4c06483bd063e 0x1fd2064c2c1013a)) (q (w 0x25440df80ab00da 0x336487871b0ca6 0x320c08381cf0d45 0x2e2067cccd061e) (w 0x2b4c46d82e7063e 0x1b8c38686f903ba 0xf6c20e84708173 0x6e4277851300d6)))) (q (q (q (w 0x1d9c46c87510eb6 0x1acc5e440d18ee2 0x1cea06acc83020e 0x1c9438686bd0d42) (w 0x84418740d786ee 0xa4c2fa40dd820e 0x6c18e845c81bf 0x22f2073c219143a)) (q (w 0x3442a40e98a66 0x34000881a81db 0x1fbc055806c81e7 0x344508855110a) (w 0x281c0df88890ca6 0x2154487871b110a 0x2ae333800d1142 0x21ec06483230189))) (q (q (w 0x1be4487871b110a 0x1e5c37186bd0e1a 0x199c07688a10dea 0xaa2055c0ab1086) (w 0xc040068885019a 0x3b4450890f0e36 0x272064c8430156 0x35c1bb8213019e)) (q (w 0xb04445887b0192 0x1af407680ab1086 0x228437186f90e1a 0x32647585ca8157) (w 0x33644282931349 0x25b4487871b0602 0x1c6c0738884819f 0x1bd43cb82c1121e))))) (q (q (q (q (w 0x160c067865312da 0x2ac00680ed0cce 0x2bc44240ab9086 0x210c05580ed019f) (w 0x136c07084c28157 0x3862a68c8d034a 0x1082055c01f0155 0xc044a4808105e2)) (q (w 0x36e457a40e78156 0x126c4ff40ff87e2 0x1ae439185c71216 0x171c12d410395fe) (w 0xdbc5928c250a5a 0x3ec63f41038206 0x2bd41eb84c48213 0x1c6c06680ec8217))) (q (q (w 0x34180896d121e 0xdbc1ee410d803e 0x2214061c0c3143a 0x341db810b10aa) (w 0x39c2bf80ab0602 0x11c42b40e7821a 0x4a085c00d01ce 0x39c08588850206)) (q (w 0x4340558843001a 0x33c4214013803e 0x210a009c0ed0026 0x7c00940ab815e) (w 0x124400e8d848027 0x1534072401d98ee 0x76044801c815f 0x22644480b701d9)))) (q (q (q (w 0x21cc0f5817101c1 0x18041e687ef06de 0xd4052886f01f2 0xce1808bf90066) (w 0xf640f580ef1261 0xfac437809909da 0xb411d899d07b6 0x34e44af8a8312f6)) (q (w 0x81c2398ce50b66 0x2bc5d68a97001e 0x22244c880590066 0x16c2b78a64801f) (w 0xd4239887317e2 0x12ac34c852d0a6a 0x1c8c315870f1216 0xdd43c389290e36))) (q (q (w 0x2644444800f100a 0x32442f185e51086 0x4c006808918da 0x232007c0f301da) (w 0x3a016c0af19ca 0x2bd45f0400f803e 0xbbc1788a1707ba 0x36ba019c9490102)) (q (w 0x173c11a8afb15ea 0x165c6688c750c52 0x2a456940358b5e 0x29741004081918e) (w 0x744eb4089827e 0x7b416d80790382 0x357c40d88710046 0x9c45d787a3013e)))))) (q (q (q (q (q (w 0x200c1b8828704d6 0x84c10880ef0fa6 0x1e943c38a8d15a6 0x243c38d8be918d2) (w 0x1b8c38688d90df2 0x3c421801310aa 0xeec0e7401d801a 0x41c64180b90d46)) (q (w 0x1fbc666850310de 0x1c3437c8213061e 0xc8416086e30d7a 0x215400e887b0047) (w 0xcc0078843001a 0x7600783010afe 0x2c0418d808110a9 0x742d7803517f2))) (q (q (w 0x3c0098301001a 0xce6f3886e803b 0xd203ccc6d0039 0x4c007830117f2) (w 0x13545c38b22811b 0xadc104837900ce 0x2c0418d8a6318fa 0x27e044886f0b5e)) (q (w 0x2bc43a88afb0131 0xf241ed8b870e36 0x824139859900ce 0x16bc580831b1a12) (w 0x34a2033c08910de 0x3e415b87ef0472 0xc6c02c830d0612 0xf244b880368133)))) (q (q (q (w 0x19c04c87030e36 0x2244378c9110aa 0x16bc0468b010636 0x4c006801d00f2) (w 0x2bc2007c01f001e 0xaa200ec3d3170e 0x243c38d8301001a 0x8c06b4037801e)) (q (w 0x210c42a888b10f6 0x3c00686e3006e 0x73c64186a28047 0x35c1bb8213199a) (w 0x215406e888b10f6 0x8c04e88430582 0x1b8c37c870d0d7a 0x8e636800f001a))) (q (q (w 0x11b41ed8b0b168d 0x222a033c9a101a6 0x1d944394079801e 0x26843dc8b4a8113) (w 0x35404d89ca811b 0x218c35a821317b2 0x1b8c386876710f6 0xa34144876d0eae)) (q (w 0x1c6c34a831d15be 0x284437808d121e 0x4c2bf830101b2 0x3c03c8023006e) (w 0x1e404480ed1086 0xda011cc6d003e 0x2040764037803e 0x20601b80230026))))) (q (q (q (q (w 0x1fec41f8ac5076d 0x2e1c30d8a330eca 0x20418d8ca7157e 0x2fe42d7800d1096) (w 0x8c0078013145e 0x1f6a040c0370602 0x2b4c4b882871146 0x1c6c5178bf90d2a)) (q (w 0xa1c5384099921e 0x2afc31e83d91bf2 0x20404c831b194e 0x28bc5fc80ed001a) (w 0xc04011800f0026 0x165a01bc01f006e 0x2fa410488890aaa 0x1c6c38f87031156))) (q (q (w 0x34045fc80230d2a 0x210c076800f1116 0x14b43314081803e 0x24a425588730c56) (w 0x1c8c387890b010a 0x22241918ddd0e36 0x1c9c461409986ee 0x101414c86e508b2)) (q (w 0x93c5328699093e 0x21cc315870f1216 0x14b414a85390a7a 0x24a438d87230e4a) (w 0xc8c6ee8601010a 0xddc04c886f1112 0x160c076884300f2 0x7c0118081006e)))) (q (q (q (w 0x12dc232852480f3 0x150446040819342 0x268425a8526810b 0x2acc1db89b702e2) (w 0x14b42a0805b100a 0x3a445e8bf910e6 0x28bc42a88431116 0xc040068c91003e)) (q (w 0x4c03c8037001e 0x4e418800f8046 0x32200fc05b08c5 0x2d7400940239282) (w 0x4a000c00d0002 0x103c4f04037876a 0x524237842707b2 0x1ac03787d511a6))) (q (q (w 0x3410c87930636 0x1514442829312da 0x206c07688430002 0x1e644280ed0156) (w 0x21cc058840107c5 0x16841ab858d12d6 0x1ddc10681ff12ca 0x1dd435387370dea)) (q (w 0xca04cc07500f6 0x57445480fd01e2 0x21ea019c96d0002 0x1e4c17383730132) (w 0x341498a1d0432 0x25b4019888508a6 0x206c03c80ed1086 0x4014801e8067))))))))) (q (q (q (q (q (q (q (q (w 0x304442401f8afe 0x7c076857f1546 0x3b442180cf0002 0x222a00fc0130066) (w 0x1e4c03580ff0046 0x34442829312a2 0x45fc8af712da 0xcc05388728067)) (q (w 0x222a019c96d1086 0x1e4c03580ff0186 0x4006829312a2 0x25b40198843110a) (w 0xde200fc01f01da 0x16c00482d1097e 0x274c0fd40338052 0x81c5808b890b22))) (q (q (w 0x2d6c1bc8a210622 0xce6848b690066 0x29d200fc01f1035 0x7e00f8079801a) (w 0x21bc3f780f701d5 0x14b45c68af515f6 0x31b446389cb08e6 0x26ca04cc001003e)) (q (w 0x2a944cf82070b9e 0x31c2488d0500ca 0x7c04c8ae114be 0x31b4000876d0db6) (w 0x1ba406d831880cb 0x2014110808702ea 0x12418d84911a0a 0xb2c56f86950faa)))) (q (q (q (w 0x3442a888b0012 0x16c00f80130052 0x4636890f0e36 0x222a024c0651086) (w 0x19463680490112 0x165418989e08093 0x16bc4758bf917de 0x332c3434065827e)) (q (w 0x81c2e88c0b19ea 0x2b845c38bf91492 0x1962d78b0500ca 0x316c10382fd1851) (w 0x20140ba80811816 0x215444588bd0a82 0x1654004887f1086 0x16c5fc8a4915ee))) (q (q (w 0x12403285af0052 0x340008013003e 0x210c05188728103 0x1240328081010f) (w 0x7c0098001001a 0x268458b8a6680cb 0x12fc313863d1696 0x16c004807705a2)) (q (w 0x135452b40298052 0x16bc0198b0115c2 0x340438029027e 0x12403280130052) (w 0x11b2000c01f0002 0x440d401f968e 0x10a4653400180f2 0x4c1da80008053))))) (q (q (q (q (w 0x4e68680268003 0x9e2158d031761 0x4007800d0015 0x206c00080ed1922) (w 0x21aa000c03700f2 0x2005c7ff1466 0x2644470400f86a2 0x20c4444888b1326)) (q (w 0xce450890f0f42 0x201bc3930001 0x200400040498722 0x1de0c1800080cb) (w 0x203cc1810001 0xda4000408182f6 0x2260b98000810f 0x204cc36d0001))) (q (q (w 0x3c125409b872e 0x2961d880008147 0x2053c3b30001 0xd8c00040a986d6) (w 0x2be1b280008157 0x2058c2d30001 0x2c2400040b9872a 0x31e56680008187)) (q (w 0x3272064cac10001 0x26c400040cf801e 0x35e574800081ab 0x206cc3670001) (w 0x5dc00040db97a6 0x3862da800081bb 0x13d2072c00f083d 0xac00040e7801e)))) (q (q (q (w 0xae00780408003 0xea020c00f0d5d 0x15342f8400f801e 0x20c201dc09b01c2) (w 0x12e460c409b81f6 0x62c4a08a8081c3 0x147459240e993ea 0x1cd442a40f1810e)) (q (w 0x21346a9805e81e7 0x3c45ad40f790d2 0x4445440f19292 0x463b686db036e) (w 0x1de03c80770011 0x1adc18488170db9 0xfc03e40798dea 0x375463e40f990ae))) (q (q (w 0x2bf207ec81d114a 0x2be057864d04ba 0x2bc019c00d0065 0x15c401581b6815f) (w 0x7fc11780de8057 0x2bf432682510b8e 0x1ec03a80bd0d62 0xdbc173804f0002)) (q (w 0x1e2442a84d70432 0x19fc07c88a1121e 0x22e2057c0af001a 0x167c18781430c1a) (w 0x214c42d81050426 0x1adc48787a11022 0x31206fc8a10dea 0x76c40c8821130e)))))) (q (q (q (q (q (w 0x1c6c49186b701be 0x2284487868f0dea 0x1adc07e8831013a 0x2bc04e88310dea) (w 0xce019800d1142 0x2be12a89c3019d 0x248c12288db10f5 0x31645082930d1e)) (q (w 0x1dfc0ff821303f9 0x405e86b118fe 0xcc329801b018a 0x864173836f0e36) (w 0x2cfc03a807b143a 0xa4c34789230dc6 0x3b4450890f0f12 0xce442881b1062))) (q (q (w 0xc22062c6ef0145 0xca067c2bb063a 0x1dd2019c00d14ea 0x22245d788f30586) (w 0x1a3c49186f711b6 0x37e37a86b7019e 0x31b43b686db0055 0xac13688868057)) (q (w 0x21ec06fcc6d01be 0x215440d88311916 0x341443140f9801a 0x1fc03787d5040e) (w 0x1b43f640fd8056 0x15b41e8810500db 0x30443e98d0510c2 0x1b8c02c80fd040e)))) (q (q (q (w 0x206c07ec83118da 0xcc00680f910aa 0x2e9c656830c81f3 0x30546a980cf125e) (w 0x1d403f86f50d6e 0xc8c3d086588207 0x26c0218854820f 0x10e015807b18da)) (q (w 0xc32085c49111c5 0x1adc445898f0086 0x22241098c6d0dea 0x41e31681068087) (w 0x10c440888310a6 0x206c636890f001a 0x21ba086c0f91062 0x446082810f95ea))) (q (q (w 0x1bd435b8213061e 0x8bc63e41138bc6 0x162c2d6840307c6 0x45610985e31346) (w 0x45e239849102b1 0x43e2f184c7021d 0x1b208cc11708dd 0x1b6c2b88b3d01ea)) (q (w 0x34143e9406d8eda 0x46e03f806f10c2 0x18443ea810b021d 0x1acc3bf8739022a) (w 0x44408982c30eea 0x194c2f3806707ae 0x1bd435b868f1196 0x1fc03d806b0426))))) (q (q (q (q (w 0x218c033c06f00ea 0x42e636802b00fe 0x1b60858c6d00d9 0x2d4002814b0835) (w 0x2f541338c970002 0xa9400f860504ca 0x21843e982070922 0x1ac03f806f0236)) (q (w 0x3e440d810b00da 0x164188033021a 0xf041148253053d 0x302404b878d0dee) (w 0x82036c5e7001a 0x2cc4c880671a0a 0x1b403f800d1812 0x84c186830f0576))) (q (q (w 0x1adc04e8831020a 0x35aa010cc6d0dea 0x140198021001a 0x31435640059036) (w 0x9fc015825500ea 0x215450e88dd063e 0x1a3c491890f0e36 0x2592010c2131142)) (q (w 0x1a2a019c5e30426 0xbac061406781f6 0x3412a80f280db 0x1ec35586f10146) (w 0x206c01e821300ce 0x243c38d80330f1a 0x21ec63686f50d6e 0x1d43688854807b)))) (q (q (q (w 0xb7c033802b00f6 0x84c63686f50d6e 0x1401e800d1036 0x3712015c83110f6) (w 0x91415b80990092 0x35ac1098033061e 0x1bd435b809d020a 0x20c440d8c6d001a)) (q (w 0x2152002c0050056 0x35ac1098c7d0782 0x31b437a86b7013a 0x20c4002800d1036) (w 0x15427740058056 0xc741838c7e8057 0x2bfc14980338036 0x228443e885311ba))) (q (q (w 0x9fc0578afe807b 0x172024c2930036 0xf43e9824d00ee 0x248c487871b10c2) (w 0x350c00888c90d1e 0x544454876d0db6 0x154085804280ab 0x1b6c3a7886f001a)) (q (w 0x544454809b0eda 0x82021c00518da 0x10c4428855019e 0x21bc00680550426) (w 0x544454874f0136 0x1adc3b686db000a 0x8640d8c6d0dea 0x145c29a80891005))))))) (q (q (q (q (q (q (w 0x1dc20e88ef0012 0x934236846f1446 0x1f4c006803d0922 0x3f201ec15110c2) (w 0x215424880df00da 0x122021c2130faa 0x10c4428855019e 0xf4109800d10c6)) (q (w 0x6dc437809b00d6 0x22a46a188c90022 0x243c38d81510e9e 0x1b8c38688d90df2) (w 0x206c636876d0ebe 0x1641880050042 0x304c46e80331439 0x21bc480884d10ca))) (q (q (w 0x22a43a780ef01f6 0x1c6c03f807b00d6 0x1b8c37c88d9121e 0x8607f8da28023) (w 0xce3bf81fd03fd 0x217c000803b0ffd 0x1dd427b80bd02a6 0xc741b784210066)) (q (w 0x23745038a1d0036 0x1fc426886509e6 0x236448787890e36 0x60d981510dc6) (w 0x21cc01dcbab0065 0x6c57b8023063a 0x33446e8a07143a 0x4010888510aa)))) (q (q (q (w 0x2fe400285830022 0x1e2438d807b00d6 0x1d3c1dc4001921e 0x8e37188d91152) (w 0x21a40818271125d 0xc3201ec07f109a 0x26944c8804384e2 0xd401e80230366)) (q (w 0x1b8c38d870d0002 0x1ac5fc8005121e 0x2644695886e8003 0x23c42a803507e2) (w 0x9f413a8c9112da 0x345fc80050002 0x8e4c087088003 0x2ec44240218042))) (q (q (w 0x4f4141403d801a 0x222414380388093 0x243c38d89a51322 0xf40068bf9006a) (w 0x21bc01180ac8073 0x8e07a81050fde 0x1560dc87070ae5 0x324442a89910046)) (q (w 0xf401a800d0072 0x206c5fc80050002 0x12a460240019062 0x1d5c3c480330eea) (w 0x1db4487831f063a 0x281c2ef8219143a 0x3b46a580488047 0x324437186f90ae2))))) (q (q (q (q (w 0x41c444403399e6 0x28bc44580ed121e 0x140198c9117f2 0x15c2019c81b0002) (w 0x2fe44b680211a4e 0x22140118854806b 0xd45fc802110de 0x3400280330b06)) (q (w 0x217430f88968043 0x2144048885a8047 0xe630f8876806b 0x11bc20e83db16f5) (w 0x1ac068811708da 0xc8c495403d80de 0xe4252803d19c2 0x4142298023006a))) (q (q (w 0x242488ca08047 0x264402a40358fb2 0x25201cc57110aa 0x34aa01ecbf9004a) (w 0x9d442a80499322 0x41401c803d04fa 0x2fe4517802510de 0x9f413a8022807b)) (q (w 0xf44378105002a 0x40108a2f0072 0x2fe4012886f020a 0x206c00680050066) (w 0x1082000c0a51062 0x45c00f4005806e 0x3b46d88000802b 0x4c2794001814e)))) (q (q (q (w 0x861f0802a8027 0x15b2011cd09004d 0x35f44188863108e 0x2b4a012c0a51036) (w 0x184a003c293000e 0x92013c2190ec2 0x84c0494025814e 0x209c42b885310b6)) (q (w 0x9e59480270fca 0xf72015c0ab0f85 0xce0008af501ba 0x1f9441380f50031) (w 0x1c1f880a51022 0x294594888512da 0x1b8a003c033004a 0x214c07a8019801e))) (q (q (w 0x29440887e5104e 0x2ac1ee40338002 0x2bac0608032806f 0x290c442896d1a12) (w 0x1e00080070afe 0x1c594821910a9 0x142003c0a5110a 0x17c410403d8002)) (q (w 0x152028c13f007a 0x3bc028881b011e 0x29441884b9143e 0x2772028c3f10002) (w 0xae00089a10056 0x30f442a805113e1 0xac052813f1652 0x7ea028c025000e)))))) (q (q (q (q (q (w 0x7145ad8a5d09e2 0x17e0008a431342 0x1cfc0018a9f00c9 0x17c071805b0972) (w 0x15fc52180db1342 0x94000800700a2 0x312c54c85ca8007 0x8c1a5823517e6)) (q (w 0x40028025014a 0x13441340078006 0x20ca028c0a51022 0x86440e405f8432) (w 0x21bc028805f01ce 0x1c594896d0bfa 0x401280a50006 0x279428d8a46800f))) (q (q (w 0x2c45d980f11242 0x21bc684894916b6 0x294003857f0bfa 0x9c0018001004a) (w 0x294001886f000e 0xdbc54988d0800f 0xf14035815107b6 0x1c6c0dc81b509da)) (q (w 0x1c2c38186db0eae 0x9c04f8830804f 0x3424653831b014a 0x4012886f10aa) (w 0x2c940558378804f 0x2b842858b8709aa 0x17f42d7881b004e 0x1c00080a50006)))) (q (q (q (w 0x2a45cf4027804a 0x14600083d91586 0x1442e780c71241 0x407340519282) (w 0x19e13a85c480bf 0x294418805f00aa 0x17f443788551036 0x29400180271652)) (q (w 0xd2c4d08b4e804f 0x2940648aa30046 0x1c0018001004a 0xca003c0270afe) (w 0x17c40d402398da 0x1c59480231062 0xc437802718da 0x2212001cd7f014a))) (q (q (w 0x20c43f783210432 0x7a003c855014a 0xc84073401f80d6 0x409f886f0047) (w 0x9e05288310fde 0x1f5402a8491003d 0xc6c49b80271062 0x2afc2d7813f0052)) (q (w 0x215440d8001014a 0x1c001813f0bfa 0x2ce200fc025014a 0x3084213846b13a6) (w 0x1cfc0328af507e6 0x284046805b0002 0x9400080070afe 0xca003c01f0006))))) (q (q (q (q (w 0xc8410c4027803e 0xce00c87ec8053 0x31fa036c0010052 0x1d41948389041a) (w 0x287402586f900f6 0x1b8c2b8832d0432 0x1f84417882d106e 0x31fa025c29300da)) (q (w 0xb9c41580fb063e 0x11437c807b1062 0x12c3718219143a 0x12e14988a1014a) (w 0x12c3ef80291019 0x2944508027110a 0x1e003801f0006 0x7c42985e3004d))) (q (q (w 0x46c01887d2804f 0x42b8800f03ae 0x211c014c6e311b2 0x42bf80c914a6) (w 0x32452980308097 0x1f24682857f0002 0x1c052804b0596 0x206c012801f004e)) (q (w 0xca003c01f18da 0x443780230002 0x9d413e892c8047 0x1fb4190803180aa) (w 0x17f440d80230bc6 0x9c0038831014a 0x92003c0a5003e 0x17c418401f807a)))) (q (q (q (w 0x2ca400f802390de 0x7e42a80a5000e 0x1432013c06b0231 0x3bc50f8b550962) (w 0x1d9c44280270ae2 0xfc448782190f4a 0x1d405f40278002 0x1f8438d86c911b2)) (q (w 0x39c48786e30ae2 0x7c013886f0bfa 0x2940038b290006 0x7e42a8001004a) (w 0x20c404780f500a9 0x9e05283f10fde 0x17f43f780311061 0x7c2ef803f004e))) (q (q (w 0x9405280071652 0x20da00fc81b10aa 0xc34012c82d0eca 0x1c34569857104e2) (w 0x1e2013c0a50dc6 0x20c400080fb0082 0x2a34144828d004e 0xc2bf80e115a6)) (q (w 0x1c00f88551652 0x2ca40118001014a 0xe052800710aa 0x20bc3f680f50061) (w 0x215459480030bc6 0x206c0528007003e 0xe053881b1afa 0x1e00085e30031)))))))) (q (q (q (q (q (w 0x34001401990f6 0x214c08280068007 0x177c3b2401f904e 0x8e42b885d10a2) (w 0x9e08285df0099 0xc6109804111e5 0x1d644e3893b0041 0x4082800f0ef6)) (q (w 0x861918c70801f 0x2bec1a485491761 0xc00080051a12 0x342400e8afa8067) (w 0x762d780030002 0x20400086e70115 0x2d6c2838a7a807b 0xa01fc0010006))) (q (q (w 0x26b41e440418a06 0x2a7401383248097 0x1ec072827103ba 0x243c37185710e36) (w 0x10443781050ada 0xce019896d0002 0x222c40289570109 0x76019801d00ab)) (q (w 0x20c4b680810565 0xf443780010102 0xbc57d4033803a 0x1a2017c0810006) (w 0x21bc019802f1922 0x2bea00ec01d007a 0x44a48003006e 0x380c57f402f8afe)))) (q (q (q (w 0x243c003871b10fa 0x31b4020886f020a 0x62017c01d005e 0x401780810106) (w 0x3c4314019803a 0x104437808d10f6 0x15fc0508019007e 0x3e0008855003a)) (q (w 0x228c0f88061185d 0xc00085af002e 0x3e00788308033 0x2e4612844b15f5) (w 0x34241a482071712 0x160008003000a 0x21aa00ec00f0045 0x4142b68891004e))) (q (q (w 0x7fc27b88728047 0x9c40ee80230712 0xc7436d807b01ca 0x32243718571063e) (w 0x104437810501ce 0x74002896d0002 0x81a002c00f000a 0x5c68480590692)) (q (w 0x5e00180010b5e 0x1400b805510a9 0x1bc00a8c00803b 0x243c2b8876700d6) (w 0x34746ad855c802b 0x41400e8019002a 0x16bc00b804110de 0x1a002c00f000a))))) (q (q (q (w 0x1ec43d82130212 0x11418f831d1246 0x31b410c8a1d0d1e 0x1442a88850526) (w 0x7c2828028801f 0x3c020886f020a 0x142bf8c6d0192 0x206c41880010006)) (q (w 0x40388046800b 0x3e4b68857012a 0x444280710025 0x375401384f28027) (w 0x21bc08280e70ada 0x25b400780010026 0x1ec01d8010801f 0x13c00d8877063a))) (q (q (w 0x135c2c18a070432 0x221448787890e36 0x20c44b6800f10aa 0x36ec488400f800a) (w 0x4600080a90156 0x2e7c31380d91221 0x4600084b90022 0x34a009cc9101ed)) (w 0x4c02883d507d6 0x4142b6803900d6 0x3c002801110de 0x23))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,152),(2,1121501872546627616),(3,463901000336662550),(5,9298086840442141917216),(6,193),(7,72544072437430998911942687),(8,5132021624217795456312907045011487),(16,74961887138071785360515111),(18,9298140897931321327648),(21,1139543211306000591),(22,626470506182362302251948712050),(24,51510039290508993122417079980552159250),(26,614091105789508485208031035408),(28,74960484613546887071580174),(33,11437233557518913028111),(36,614076291134916351591383875615),(37,19647110851799450076315670),(38,69823103530217548321906710),(41,9298086815152099409952),(43,968389382498361479),(44,139104395567159),(45,14698537099),(46,9298194960918059466784),(49,995412629731557490),(50,98415552807026),(51,33550901520539550855979023),(57,8523382168583600185458),(62,74962256289203565623779360),(64,14698127515),(65,8080367521303252688919),(67,12685041819),(69,990912328974418034),(82,183),(83,159),(88,12013690994),(91,9334597497329447002144),(101,5801383212056397883288890477117471),(106,120960977100914),(107,16980091048),(109,124259243548786),(112,9298276030116714438770),(115,282283577627132338570562633759),(116,76472638732920062295376022),(117,8080169348074697908246),(219,1288047087694594062),(372,1000370411501929859599521161248),(409,1040453024588947570),(577,27918860398),(586,11806461178467179749408),(604,120410953375858),(607,120410684416114),(694,43432857034774),(698,16926990841650492131688462),(717,16926990841650492131721238),(786,1085484072322023622),(811,8892299034010014236811),(859,3449143),(877,3514655),(890,3440750),(927,1017933926738837618),(992,9150449851753615007760),(1113,14430077081),(1124,43432857034778),(1159,3383406),(1160,76473450461718548955234418),(1162,414381199000682528),(1171,36574286156372784414244886),(1175,4464607497534541529120),(1182,1292563332980850710),(1186,3416445),(1215,66527836307512),(1251,1288072926284996630),(1263,968389382498336903),(1276,1585333594590093344),(1295,1040449725517127830),(1313,1139534964968824946),(1338,12886196257),(1345,626470506182420868841535438992),(1387,118207768879242),(1397,1099002568590942322),(1401,132505379938449),(1467,11806479223652350337056),(1493,1824007878944710662),(1505,8523382166934332252302),(1536,113260302041103),(1589,1035941176207327271),(1590,1884271),(1604,28724166766),(1608,1687663),(1705,9150512907648506642489),(1709,16913219677),(1712,33853797224871844670505009),(1738,72846304009446391815987376),(1776,1135026966689980494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x21a46a98043125d 0x1bd435b856d0072 0x2dc44440139922 0x1442a8c91002b) (w 0x35c1558a82802f 0x13f4488802b1b2a 0x419980031166 0x5e008800f002e)) (q (w 0x1f0443b802d0195 0x322407386db0646 0x12200cc0590002 0x6400dc27d04ea) (w 0x41401c801300de 0x2154008801710de 0x46418800f000a 0x54404088c90015))) (q (q (w 0x442a80130106 0x2e0088c91000a 0x400580731165 0x4c42a400b8006) (w 0x12fc03180d4802f 0x1f6401a8bc30162 0x3aa00cc05b0002 0x64191810500ce)) (q (w 0x1ac037801710aa 0x2c43781050072 0x2e418800f000a 0x222c5bb8d6112fd) (w 0x243c3b3871b13f2 0xba200cc92f0646 0x217c6f0886b1756 0x243c38d81b70032)))) (q (q (q (w 0x66648892f0202 0x6403f805310bd 0x215400988891922 0x120c64489450db6) (w 0x179c2c180051922 0x4e008800b001e 0x127c4398d5b1229 0x195c20e8ad7143e)) (q (w 0x4c1f884fd0c4a 0x44005800f0006 0x6c082804c8017 0x5c42a81050072) (w 0x14005886f020a 0x24f44e3400b9062 0x20c04380e8801f 0x12e4007801181de))) (q (q (w 0x22009c2b70002 0x213402d8ad713be 0xc42982130026 0x15d2004c0010972) (w 0x3e03f800f0042 0x2bcc04586750c11 0x30040a882870b3a 0x15d42cd804b124e)) (q (w 0x3c6a98c6b10d2 0xadc575862b1486 0x442bf80010e7e 0x439f8a430972) (w 0x1cfc004807d0afe 0x15fc0008a4301b6 0x192004c00b000a 0x1cfc004805b00ae))))) (q (q (q (w 0x15fc00180010972 0x31b407540038016 0x2c001886f020a 0xc8c44040039062) (w 0x41442a800701ce 0x21bc4188c6d0002 0x15fc000800301c2 0x52001c0050016)) (q (w 0x14005885518da 0x10c01c40079062 0x1adc00080308013 0xa3400480fb00ba) (w 0xc8c49784950512 0x243c38d88551112 0xc00386f50d6e 0x94002800b18da))) (w 0x2c6368003000e 0x29c53a80a51036 0x1a 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h53 h59 h61 h95 h108 h112 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3951,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z906 82),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z328,Z4156,Z328,Z328⟩,(R (R u23 Z1153 23) u31 31),(R u48 Z2028 48),(R (R Z3226 u125 125) u128 128)⟩,⟨Z529,Z1341,(R u108 Z2258 108),Z3560⟩,⟨Z663,Z1510,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z966 u81 81) u87 87),Z1867,Z2958⟩,⟨Z383,Z1222,Z2065,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z556,Z1400,Z2320,Z3617⟩,⟨Z718,Z1542,Z2654,Z3858⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z2997⟩,⟨(R u1 Z414 1),Z1248,(R Z2112 u97 97),Z3412⟩,⟨(R u108 Z600 108),Z1436,(R u48 Z2345 48),Z3684⟩,⟨(R u95 Z758 95),Z1623,(R Z2696 u114 114),Z3886⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R u82 Z1115 82),Z1983,(R u108 Z3113 108)⟩,⟨Z486,(R u18 Z1290 18),(R u108 (R u98 Z2158 98) 108),Z3489⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R u63 (R u48 Z2392 48) 63),Z3745⟩,⟨(R u48 Z792 48),Z1763,(R u63 Z2823 63),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3959,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z917,(R u34 Z1815 34),(R Z2911 u128 128)⟩,⟨⟨Z335,(R (R Z4160 u53 53) u117 117),Z335,Z335⟩,(R u23 Z1184 23),Z2040,(R u63 Z3234 63)⟩,⟨Z534,(R (R Z1363 u31 31) u59 59),(R (R u108 Z2270 108) u112 112),Z3577⟩,⟨Z668,Z1515,Z2606,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),Z1882,(R (R Z2964 u123 123) u125 125)⟩,⟨Z391,Z1226,Z2080,Z3320⟩,⟨Z560,Z1406,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z722,Z1548,(R Z2670 u50 50),Z3864⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1037 23),(R u98 Z1944 98),Z3010⟩,⟨(R u1 Z423 1),(R Z1260 u17 17),Z2117,Z3432⟩,⟨(R u108 Z607 108),Z1440,Z2363,Z3696⟩,⟨(R Z772 u111 111),(R Z1631 u31 31),Z2767,Z3901⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4112,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,(R (R Z2005 u111 111) u119 119),Z3196⟩,⟨Z498,(R u18 Z1303 18),(R (R Z2191 u44 44) u59 59),Z3496⟩,⟨Z638,Z1479,(R u63 Z2399 63),Z3759⟩,⟨(R u48 Z797 48),Z1777,Z2865,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3966,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z934 23),(R u98 Z1829 98),Z2932⟩,⟨⟨(R Z349 u87 87),Z4164,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1190 23),Z2047,(R u63 Z3265 63)⟩,⟨Z542,(R u95 Z1368 95),Z2281,Z3591⟩,⟨Z678,Z1532,Z2623,Z3832⟩⟩,⟨⟨⟨Z175,(R (R Z4045 u53 53) u117 117),Z175,Z175⟩,(R u18 Z986 18),(R (R Z1903 u97 97) u117 117),Z2969⟩,⟨Z400,(R Z1230 u87 87),Z2093,Z3325⟩,⟨Z564,Z1413,(R u48 Z2331 48),Z3639⟩,⟨Z729,(R u127 (R u95 Z1592 95) 127),Z2679,Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4069,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,Z1955,(R Z3017 u114 114)⟩,⟨(R u65 Z443 65),Z1277,(R u34 Z2135 34),Z3445⟩,⟨Z618,Z1447,Z2375,Z3716⟩,⟨(R u48 Z781 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2794,Z3908⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,(R u23 Z1135 23),(R (R Z2010 u111 111) u119 119),(R Z3200 u61 61)⟩,⟨Z513,(R u82 Z1319 82),(R u108 Z2198 108),Z3521⟩,⟨Z648,Z1501,(R u48 (R Z2456 u44 44) 48),Z3764⟩,⟨Z814,Z1789,Z2875,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u108 (R u98 Z1840 98) 108),(R (R Z2938 u59 59) u61 61)⟩,⟨Z362,Z1197,(R Z2061 u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z547,(R Z1391 u123 123),(R Z2302 u61 61),Z3613⟩,⟨Z711,Z1538,(R (R Z2645 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨Z194,Z4050,Z194,Z194⟩,(R u82 Z1007 82),(R u34 Z1916 34),(R Z2991 u50 50)⟩,⟨Z404,Z1236,Z2102,Z3335⟩,⟨Z593,Z1429,(R u48 Z2341 48),Z3651⟩,⟨(R Z749 u31 31),Z1606,Z2690,Z3882⟩⟩,⟨⟨⟨Z276,Z4076,Z276,Z276⟩,(R u18 Z1089 18),Z1964,(R (R Z3094 u44 44) u59 59)⟩,⟨(R u65 Z450 65),(R Z1285 u81 81),(R u98 Z2151 98),Z3464⟩,⟨Z622,Z1464,(R Z2379 u112 112),Z3724⟩,⟨(R u48 Z786 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u114 114) u117 117),Z3916⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4132,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1142 23),(R u48 Z2019 48),Z3222⟩,⟨Z522,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z653,Z1506,Z2488,Z3789⟩,⟨(R Z826 u112 112),(R Z1794 u97 97),Z2884,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z330,Z4157,Z330,Z330⟩,(R (R u23 Z1154 23) u31 31),(R u48 Z2029 48),(R (R Z3227 u125 125) u128 128)⟩,⟨Z530,Z1343,(R u108 Z2259 108),Z3572⟩,⟨Z664,Z1512,Z2594,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R (R Z1875 u33 33) u53 53),(R (R Z2959 u123 123) u125 125)⟩,⟨Z385,Z1223,Z2067,Z3317⟩,⟨Z557,Z1401,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z719,Z1545,Z2655,Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4060 u53 53) u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z2998⟩,⟨(R u1 Z417 1),Z1251,(R Z2114 u97 97),Z3417⟩,⟨(R u108 Z601 108),Z1437,Z2354,Z3686⟩,⟨Z761,(R Z1628 u31 31),(R Z2697 u114 114),Z3895⟩⟩,⟨⟨⟨Z288,(R (R Z4109 u53 53) u117 117),Z288,Z288⟩,(R u82 Z1119 82),Z1984,(R u108 Z3117 108)⟩,⟨Z491,(R u18 Z1293 18),(R u98 Z2160 98),Z3491⟩,⟨Z633,(R u95 Z1474 95),(R u63 Z2394 63),Z3749⟩,⟨(R u48 Z793 48),(R Z1768 u33 33),(R u63 (R u23 Z2824 23) 63),Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u23 Z922 23),(R u98 Z1826 98),Z2912⟩,⟨⟨Z341,(R (R Z4161 u53 53) u117 117),Z341,Z341⟩,(R u23 Z1186 23),Z2041,(R u63 Z3235 63)⟩,⟨Z536,(R (R Z1364 u31 31) u59 59),(R (R u108 Z2271 108) u112 112),Z3578⟩,⟨Z669,Z1516,(R Z2616 u59 59),Z3829⟩⟩,⟨⟨⟨Z139,Z4039,Z139,Z139⟩,(R u18 Z982 18),Z1887,Z2965⟩,⟨Z395,Z1227,(R Z2088 u33 33),Z3321⟩,⟨Z561,Z1407,(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨Z723,(R u127 (R u95 Z1583 95) 127),(R Z2671 u50 50),Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1048 u17 17) u53 53),(R u98 Z1948 98),(R Z3012 u114 114)⟩,⟨(R u1 Z424 1),Z1265,(R u34 Z2122 34),Z3434⟩,⟨(R u108 Z609 108),Z1441,Z2364,Z3697⟩,⟨Z777,(R Z1658 u128 128),Z2768,Z3902⟩⟩,⟨⟨⟨Z300,Z4113,Z300,Z300⟩,(R u23 Z1130 23),(R Z2006 u111 111),Z3197⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),(R (R Z2193 u44 44) u59 59),Z3500⟩,⟨Z643,(R u95 Z1485 95),(R u63 Z2401 63),Z3760⟩,⟨Z804,Z1778,Z2866,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3969,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u23 Z935 23),(R u108 (R u98 Z1836 98) 108),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z350 u87 87),Z4165,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u23 Z1191 23),Z2053,(R u63 (R u48 Z3267 48) 63)⟩,⟨Z543,(R u95 Z1372 95),(R Z2297 u61 61),Z3593⟩,⟨Z690,Z1533,Z2624,Z3833⟩⟩,⟨⟨⟨Z184,Z4046,Z184,Z184⟩,(R u82 Z997 82),Z1905,Z2977⟩,⟨Z401,(R Z1232 u87 87),Z2094,Z3327⟩,⟨Z565,Z1423,(R u48 Z2332 48),Z3641⟩,⟨Z735,(R u127 (R u95 Z1595 95) 127),Z2680,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4073,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),Z1958,Z3071⟩,⟨(R u65 Z446 65),Z1280,(R u34 Z2137 34),Z3460⟩,⟨Z619,Z1452,(R Z2376 u112 112),Z3718⟩,⟨Z783,(R u98 Z1735 98),Z2795,Z3912⟩⟩,⟨⟨⟨(R u23 Z310 23),(R (R Z4128 u53 53) u117 117),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1136 23),Z2011,(R Z3201 u61 61)⟩,⟨Z517,(R u82 Z1322 82),(R u108 Z2200 108),Z3524⟩,⟨Z650,Z1502,(R u48 (R Z2458 u44 44) 48),Z3765⟩,⟨Z815,Z1790,Z2878,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3976 u53 53) u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z952,(R u98 Z1841 98),Z2946⟩,⟨Z373,Z1199,(R Z2062 u112 112),(R u63 Z3271 63)⟩,⟨Z548,Z1394,Z2307,Z3614⟩,⟨Z714,Z1539,(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4053,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1008 82),(R u34 Z1922 34),Z2992⟩,⟨Z405,Z1239,Z2103,Z3337⟩,⟨Z594,Z1430,(R u48 Z2342 48),Z3668⟩,⟨(R Z750 u31 31),Z1617,Z2691,Z3883⟩⟩,⟨⟨⟨Z277,Z4077,Z277,Z277⟩,(R u18 Z1094 18),Z1965,(R (R Z3096 u44 44) u59 59)⟩,⟨(R u65 Z452 65),(R Z1286 u81 81),(R u98 Z2152 98),Z3465⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3733⟩,⟨(R u48 Z787 48),Z1746,(R u63 Z2811 63),Z3917⟩⟩,⟨⟨⟨(R u23 Z317 23),(R (R Z4153 u53 53) u117 117),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1145 23),(R u48 Z2020 48),Z3223⟩,⟨Z524,(R u82 Z1331 82),(R u108 Z2252 108),Z3547⟩,⟨Z654,Z1507,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3792⟩,⟨(R Z828 u112 112),(R Z1795 u97 97),Z2897,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3956 u53 53) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z331,(R (R Z4158 u53 53) u117 117),Z331,Z331⟩,(R (R u23 Z1155 23) u31 31),(R u48 Z2031 48),(R Z3228 u125 125)⟩,⟨Z531,Z1344,(R u108 Z2265 108),Z3574⟩,⟨Z665,Z1513,Z2601,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z972 18),(R (R Z1877 u33 33) u53 53),(R (R Z2960 u123 123) u125 125)⟩,⟨Z386,Z1224,Z2076,Z3318⟩,⟨Z558,Z1403,(R Z2324 u111 111),Z3619⟩,⟨Z720,Z1546,Z2656,Z3861⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4061,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R u98 Z1942 98),Z3003⟩,⟨(R u1 Z420 1),Z1254,(R Z2115 u97 97),Z3424⟩,⟨Z605,Z1438,Z2361,Z3688⟩,⟨(R u95 Z762 95),(R Z1629 u31 31),(R Z2699 u114 114),Z3896⟩⟩,⟨⟨⟨Z289,Z4110,Z289,Z289⟩,(R u82 Z1120 82),Z1985,(R (R Z3119 u123 123) u128 128)⟩,⟨Z492,(R u18 Z1297 18),(R u98 Z2161 98),Z3493⟩,⟨Z634,(R u95 Z1475 95),(R u63 Z2396 63),Z3756⟩,⟨(R u48 Z795 48),(R Z1769 u33 33),(R u63 (R u23 Z2826 23) 63),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3964,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z924 23),(R u108 (R u98 Z1827 98) 108),Z2921⟩,⟨⟨Z344,Z4162,Z344,Z344⟩,(R u23 Z1187 23),Z2043,(R u63 Z3244 63)⟩,⟨Z539,(R (R Z1366 u31 31) u59 59),(R (R u108 Z2275 108) u112 112),Z3579⟩,⟨Z670,Z1529,(R Z2619 u59 59),Z3830⟩⟩,⟨⟨⟨Z172,Z4040,Z172,Z172⟩,(R u18 Z983 18),Z1893,Z2966⟩,⟨Z398,Z1228,(R Z2089 u33 33),Z3323⟩,⟨Z562,Z1411,Z2329,Z3635⟩,⟨Z724,(R u127 (R u95 Z1586 95) 127),(R Z2673 u50 50),Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4067,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1071 u81 81) u87 87) u117 117),(R u98 Z1949 98),(R Z3013 u114 114)⟩,⟨(R u65 Z437 65),Z1268,(R u34 Z2125 34),Z3437⟩,⟨(R u108 Z611 108),Z1442,Z2365,Z3703⟩,⟨Z779,(R u34 Z1719 34),(R (R Z2776 u50 50) u53 53),Z3903⟩⟩,⟨⟨⟨Z302,Z4114,Z302,Z302⟩,(R u23 Z1132 23),(R (R Z2008 u111 111) u119 119),(R Z3198 u61 61)⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R (R Z2195 u44 44) u59 59),Z3505⟩,⟨Z645,(R Z1498 u125 125),(R u63 Z2402 63),Z3762⟩,⟨Z805,Z1779,Z2869,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3970,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z936 23),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z351 u87 87),Z4166,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u23 Z1192 23),Z2056,(R u63 Z3268 63)⟩,⟨Z545,(R u95 Z1379 95),(R Z2299 u61 61),Z3595⟩,⟨Z703,Z1535,(R (R Z2641 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,(R u82 Z998 82),(R u34 Z1906 34),Z2978⟩,⟨Z402,(R Z1233 u87 87),Z2096,Z3328⟩,⟨(R Z588 u44 44),Z1424,(R u48 Z2333 48),Z3642⟩,⟨(R Z747 u31 31),(R u127 (R u95 Z1598 95) 127),Z2681,Z3880⟩⟩,⟨⟨⟨Z244,(R (R Z4074 u53 53) u117 117),Z244,Z244⟩,(R u18 Z1081 18),Z1959,(R (R Z3092 u44 44) u59 59)⟩,⟨(R u65 Z447 65),(R Z1282 u81 81),(R u108 (R u98 Z2145 98) 108),Z3462⟩,⟨Z620,Z1453,(R Z2377 u112 112),Z3719⟩,⟨(R u48 Z784 48),(R u98 Z1736 98),(R (R Z2801 u114 114) u117 117),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4129,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u23 Z1139 23),(R u48 Z2013 48),Z3220⟩,⟨Z518,(R u82 Z1323 82),(R u108 Z2205 108),Z3536⟩,⟨Z651,Z1503,(R u48 Z2459 48),Z3773⟩,⟨Z817,Z1791,Z2881,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3977,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,Z1852,Z2947⟩,⟨Z380,Z1200,(R Z2063 u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z551,Z1395,Z2309,Z3615⟩,⟨Z716,Z1540,Z2647,Z3849⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4054,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z2994⟩,⟨Z406,Z1242,Z2106,Z3339⟩,⟨(R u108 Z595 108),Z1432,(R u48 Z2343 48),Z3670⟩,⟨Z751,Z1618,Z2692,Z3884⟩⟩,⟨⟨⟨Z281,Z4078,Z281,Z281⟩,(R u82 Z1109 82),Z1979,(R u108 Z3111 108)⟩,⟨Z455,(R Z1287 u81 81),(R u108 (R u98 Z2154 98) 108),Z3467⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3735⟩,⟨(R u48 Z790 48),Z1751,(R u63 Z2814 63),Z3918⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4154,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u23 Z1148 23),(R u48 Z2025 48),(R (R Z3224 u125 125) u128 128)⟩,⟨Z525,(R u82 Z1332 82),(R u108 Z2253 108),Z3553⟩,⟨Z657,Z1508,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3794⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),Z2898,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3957,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1812 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z333,(R (R Z4159 u53 53) u117 117),Z333,Z333⟩,Z1182,Z2034,(R Z3229 u128 128)⟩,⟨Z532,Z1349,(R u108 Z2269 108),Z3575⟩,⟨Z667,Z1514,Z2604,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4035,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),Z1880,(R (R Z2961 u123 123) u125 125)⟩,⟨Z387,Z1225,Z2077,Z3319⟩,⟨Z559,Z1404,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z721,Z1547,Z2665,Z3863⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1025 23),(R u98 Z1943 98),Z3004⟩,⟨(R u1 Z421 1),(R Z1259 u17 17),(R Z2116 u97 97),Z3427⟩,⟨(R u108 Z606 108),Z1439,Z2362,Z3690⟩,⟨(R u95 Z767 95),(R Z1630 u31 31),Z2753,Z3897⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,(R u82 Z1121 82),Z1997,Z3177⟩,⟨Z497,(R u18 Z1299 18),Z2170,Z3495⟩,⟨Z637,(R u95 Z1476 95),(R u63 Z2398 63),Z3758⟩,⟨(R u48 Z796 48),(R Z1770 u33 33),Z2859,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3965,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,(R u98 Z1828 98),Z2922⟩,⟨⟨(R Z347 u87 87),Z4163,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u23 Z1189 23),Z2044,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63)⟩,⟨Z541,(R (R Z1367 u31 31) u59 59),Z2276,Z3589⟩,⟨Z671,Z1530,(R Z2620 u59 59),Z3831⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,(R u18 Z985 18),(R (R Z1901 u97 97) u117 117),Z2968⟩,⟨Z399,(R Z1229 u87 87),Z2091,Z3324⟩,⟨Z563,Z1412,(R u48 Z2330 48),Z3637⟩,⟨Z726,(R u127 (R u95 Z1589 95) 127),Z2678,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4068,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1075 u81 81) u87 87) u117 117),(R u98 Z1950 98),(R Z3015 u114 114)⟩,⟨(R u65 Z441 65),Z1274,(R u34 Z2134 34),Z3439⟩,⟨Z612,Z1444,Z2374,Z3704⟩,⟨Z780,(R u34 Z1720 34),Z2793,Z3906⟩⟩,⟨⟨⟨(R u23 Z308 23),(R (R Z4119 u53 53) u117 117),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u23 Z1133 23),(R (R Z2009 u111 111) u119 119),(R Z3199 u61 61)⟩,⟨Z512,(R u82 Z1316 82),(R Z2196 u59 59),Z3517⟩,⟨Z646,Z1500,(R u48 Z2450 48),Z3763⟩,⟨Z808,Z1780,Z2872,(R (R Z3935 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3971,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z941 u17 17),(R u108 (R u98 Z1839 98) 108),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,Z1196,(R Z2059 u112 112),(R u63 Z3269 63)⟩,⟨Z546,(R u95 Z1384 95),(R Z2300 u61 61),Z3596⟩,⟨Z705,Z1536,(R (R Z2642 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4049,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R Z2990 u50 50)⟩,⟨Z403,Z1235,Z2097,Z3333⟩,⟨(R Z590 u44 44),Z1428,Z2339,Z3644⟩,⟨(R Z748 u31 31),(R u95 (R Z1600 u87 87) 95),Z2682,Z3881⟩⟩,⟨⟨⟨Z275,Z4075,Z275,Z275⟩,(R u18 Z1087 18),Z1962,(R Z3093 u59 59)⟩,⟨(R u65 Z449 65),(R Z1283 u81 81),(R u98 Z2148 98),Z3463⟩,⟨Z621,Z1455,(R Z2378 u112 112),Z3722⟩,⟨Z785,(R u98 Z1739 98),(R (R Z2802 u114 114) u117 117),Z3914⟩⟩,⟨⟨⟨Z315,Z4131,Z315,Z315⟩,(R u23 Z1141 23),(R u48 Z2016 48),Z3221⟩,⟨Z519,(R u82 Z1325 82),Z2211,Z3540⟩,⟨Z652,Z1504,(R u48 (R Z2460 u44 44) 48),Z3787⟩,⟨Z820,Z1792,Z2883,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3978,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z964 u81 81) u87 87),Z1854,Z2948⟩,⟨Z382,Z1208,Z2064,(R u63 Z3273 63)⟩,⟨Z554,Z1399,Z2311,Z3616⟩,⟨Z717,Z1541,Z2652,Z3854⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4055,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z2995⟩,⟨(R u1 Z411 1),Z1247,Z2109,Z3341⟩,⟨Z599,Z1433,(R u48 Z2344 48),Z3680⟩,⟨(R u95 Z756 95),Z1620,Z2693,Z3885⟩⟩,⟨⟨⟨Z282,Z4104,Z282,Z282⟩,(R u82 Z1113 82),Z1982,Z3112⟩,⟨(R Z484 u2 2),Z1288,(R u108 (R u98 Z2157 98) 108),Z3488⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3739⟩,⟨Z791,Z1754,(R u63 (R u23 Z2815 23) 63),Z3919⟩⟩,⟨⟨⟨(R u23 Z320 23),Z4155,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R u23 Z1151 23) u31 31),(R u48 Z2026 48),(R (R Z3225 u125 125) u128 128)⟩,⟨Z528,Z1337,(R u108 Z2257 108),Z3559⟩,⟨Z659,Z1509,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3799⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,Z2904,Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
