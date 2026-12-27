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
private def s2561585 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858445107246) (lf 90119) (lf 90119)) (lf 3825606697) (lf 128656552321162) (lf 1908921)) (node (node (lf 43432789794827) (lf 15704342606) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 14832804051) (lf 3277107)) (node (lf 118209782161559) (lf 3691307031) (lf 68725987057741) (lf 3359079)) (node (lf 8117414157133615939724) (lf 1441187618913386528) (lf 1630361895557480490) (lf 10469621788))) (node (node (node (lf 4764852231) (lf 12214640694) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 15906513101) (lf 3350935)) (node (node (lf 936845490254872712) (lf 126458467762266) (lf 936845490254872712) (lf 936845490254872712)) (lf 62126769446953) (lf 12617969311018801217558) (lf 3506497)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 1859683) (lf 3441009)) (node (lf 35736342732825) (lf 125358554317000) (lf 110016824868412175078228012) (lf 524318))) (node (node (node (lf 10268778631) (lf 128655343566906) (lf 10268778631) (lf 10268778631)) (lf 102816082649227) (lf 62127843434569) (lf 3375389)) (node (node (lf 12013723795) (lf 1876080) (lf 12013723795) (lf 12013723795)) (lf 102816485367955) (lf 14564384981) (lf 3293515)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 1941733) (lf 3375485)) (node (lf 368681) (lf 7047028807) (lf 64329148424243) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 639043) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 120410953375891) (lf 3162407)) (node (lf 954862087519248530) (lf 7852204085) (lf 121510733439179) (lf 3473755)) (node (lf 51131384569877) (lf 68723570860085) (lf 127558852591782) (lf 117657945423896)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 16443662549) (lf 15435874339)))) (node (node (node (node (lf 155659) (lf 126455514972206) (lf 155659) (lf 155659)) (lf 7046766601) (lf 6241755211) (lf 68726792364093)) (node (node (lf 11745222795) (lf 119861129461846) (lf 11745222795) (lf 11745222795)) (lf 96768768688294) (lf 16443449557) (lf 3211577)) (node (lf 963853893275631750) (lf 101717107859607) (lf 121510733389981) (lf 3342697)) (node (lf 17044242358287) (lf 680003) (lf 129758144512202) (lf 10469810204))) (node (node (node (lf 9597689991) (lf 12214730806) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 15906480269) (lf 3383707)) (node (node (lf 1812127763) (lf 14630748250) (lf 1812127763) (lf 1812127763)) (lf 97318457409704) (lf 118211661586583) (lf 3195205)) (node (lf 7969822190145161560200) (lf 12416639157) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 10805813401) (lf 43435608825863) (lf 130307430383788) (lf 14630469662))) (node (node (node (lf 1138699) (lf 548928) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 14027423944) (lf 3359007)) (node (node (lf 14161436819) (lf 1876092) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 14564384921) (lf 3457359)) (node (lf 120407060603019) (lf 102816351084699) (lf 7047274567) (lf 3506557)) (node (lf 1417385) (lf 7047159881) (lf 134706483716307) (lf 1335360))) (node (node (node (lf 13624369291) (lf 1876035) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 981902380739747986) (lf 3162411)) (node (lf 30238650343447) (lf 12685058227) (lf 990912328639266970) (lf 3318163)) (node (lf 121506840682651) (lf 68723839311917) (lf 62129454243881) (lf 128653061865496)) (node (lf 127004935774343) (lf 58829979639883) (lf 942167) (lf 917539)))) (node (node (node (node (lf 1335431) (lf 11677958190) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 5436448781) (lf 1711436585126035516)) (node (node (lf 11879587983) (lf 126458199326806) (lf 11879587983) (lf 11879587983)) (lf 96218677297294) (lf 9003002018649834406036) (lf 3506491)) (node (lf 84626873552489231146975240) (lf 101167352135830) (lf 121510263619740) (lf 3506539)) (node (lf 1288046537603203086) (lf 696393) (lf 1941613) (lf 10469900316))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 90068884478223274941366282) (lf 1504246261309063238) (lf 3277077)) (node (node (lf 5570256915) (lf 15704342624) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 118211594469526) (lf 3342661)) (node (lf 32437673631771) (lf 12416622745) (lf 1089999767986790562) (lf 3162487)) (node (lf 417827) (lf 127008023060679) (lf 1657386792527921232) (lf 15435874334))) (node (node (node (lf 5033287691) (lf 786496) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 63228026183699) (lf 3490079)) (node (node (lf 86321931657363) (lf 15436054630) (lf 86321931657363) (lf 86321931657363)) (lf 8929043885775664726162) (lf 1794139) (lf 3277139)) (node (lf 837755303000948874) (lf 103366643761306) (lf 13208337187768711561254) (lf 10200793112)) (node (lf 1876141) (lf 14564270279) (lf 134156727894226) (lf 1335374))) (node (node (node (lf 11610988683) (lf 16241279043) (lf 11610988683) (lf 11610988683)) (lf 15906218125) (lf 5973385299) (lf 3326251)) (node (lf 30238650327047) (lf 12685058197) (lf 1810525) (lf 3473761)) (node (lf 121508719730843) (lf 103916399599773) (lf 15638257833) (lf 10469228572)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 712759) (lf 1015843)))) (node (node (node (node (lf 89070240874630) (lf 12214452278) (lf 89070240874630) (lf 89070240874630)) (lf 12416524425) (lf 14832738507) (lf 3227907)) (node (node (lf 936836692953890952) (lf 14362312790) (lf 936836692953890952) (lf 936836692953890952)) (lf 35737416622121) (lf 5973401623) (lf 3375425)) (node (lf 84122774184073) (lf 1515577) (lf 1585320401323098144) (lf 3342701)) (node (lf 53328528793629) (lf 1876169) (lf 68726792478765) (lf 1335326))) (node (node (node (lf 13355901063) (lf 12483035194) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 1712209) (lf 3277079)) (node (node (lf 10403094675) (lf 15435874405) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3424585)) (node (lf 50029859659795) (lf 33539064422427) (lf 893029) (lf 3342711)) (node (lf 1466531) (lf 117661167575174) (lf 1990771) (lf 1015838))) (node (node (node (lf 9597722763) (lf 15704342592) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 118211795902611) (lf 3227941)) (node (node (lf 117108525670547) (lf 16241279088) (lf 117108525670547) (lf 117108525670547)) (lf 4094074931) (lf 1558296054712647754) (lf 3211609)) (node (lf 8043618171440365453450) (lf 35738222026805) (lf 127008828350631) (lf 102264782405656)) (node (lf 30239724216359) (lf 15638077641) (lf 2007157) (lf 14631067738))) (node (node (node (lf 13758603405) (lf 786510) (lf 13758603405) (lf 13758603405)) (lf 1360113478899417126) (lf 5973385237) (lf 3506479)) (node (lf 100615582834835) (lf 3825655859) (lf 53332555816989) (lf 3162467)) (node (lf 121508719730829) (lf 35738221944865) (lf 58830516477995) (lf 100066027552796)) (node (lf 1384489) (lf 129206375243915) (lf 2007225) (lf 11677466670))))) (node (node (node (node (node (lf 155655) (lf 11677728814) (lf 155655) (lf 155655)) (lf 3288670217) (lf 128657491845258) (lf 1777849)) (node (node (lf 25840603750407) (lf 917582) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510351) (lf 16443416787) (lf 3309875)) (node (lf 118209782145171) (lf 11437233557518980268054) (lf 68725987057693) (lf 3178857)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 130307900334283) (lf 117658213859356))) (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 14027432077) (lf 3482023)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 11216124826914795126824) (lf 119311441748167) (lf 3522881)) (node (lf 7969714099905612644488) (lf 35737953443865) (lf 63229100089443) (lf 3457393)) (node (lf 53328528777241) (lf 1630279) (lf 130307900154029) (lf 548894))) (node (node (node (lf 11342651529) (lf 12483166266) (lf 11342651529) (lf 11342651529)) (lf 129205167055019) (lf 62128917192783) (lf 3391773)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 133603213615283) (lf 119311441764505) (lf 3342667)) (node (lf 102814874558611) (lf 103916399648939) (lf 2007269) (lf 3391869)) (node (lf 10773348927599370633250) (lf 4899528713) (lf 7718330451) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 133605092909203) (lf 3211559)) (node (lf 1237015) (lf 4094074901) (lf 121510733373595) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 127008761233574) (lf 119856968712216)) (node (lf 127005338443943) (lf 1663051) (lf 16443662517) (lf 15436374118)))) (node (node (node (node (lf 9518817198302440800262) (lf 128654538260526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 7315497035) (lf 1711436585663037532)) (node (node (lf 11745222791) (lf 14362083414) (lf 11745222791) (lf 11745222791)) (lf 792729753094504590) (lf 16443482325) (lf 3359035)) (node (lf 1253401) (lf 100617327796375) (lf 121510666338508) (lf 3359083)) (node (lf 1288047087694594070) (lf 811075) (lf 129758144512170) (lf 15369207836))) (node (node (node (lf 10134560903) (lf 133053121708086) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 8707854109071898132620) (lf 3424519)) (node (node (lf 3422740499) (lf 827488) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 118761685926086) (lf 3227973)) (node (lf 1269787) (lf 101717107875993) (lf 133606435250403) (lf 3277173)) (node (lf 10805805208) (lf 47834057990151) (lf 62129722695729) (lf 786462))) (node (node (node (lf 1006739467) (lf 639040) (lf 1006739467) (lf 1006739467)) (lf 8633859947400709554314) (lf 1728595) (lf 3408159)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 14564368537) (lf 3490127)) (node (lf 120409073885339) (lf 846779546229620890) (lf 7047274535) (lf 3539325)) (node (lf 1482921) (lf 5973286921) (lf 134706483716275) (lf 548899))) (node (node (node (lf 13624500363) (lf 15435874371) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 1089988771796639890) (lf 3195179)) (node (lf 47830836387863) (lf 12148170901) (lf 120960977617050) (lf 3375457)) (node (lf 86322065875085) (lf 68723839311901) (lf 62129453998121) (lf 10201464856)) (node (lf 100617059360903) (lf 50033081278475) (lf 942135) (lf 1335408)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 7315628109) (lf 3162371)) (node (node (lf 14026907785) (lf 128657222615126) (lf 14026907785) (lf 14026907785)) (lf 1450033) (lf 1761367) (lf 3522875)) (node (lf 84628054144109948558278664) (lf 828762948696850582) (lf 53332555800657) (lf 3539307)) (node (lf 1318945) (lf 11953940565911115726914) (lf 68727060930667) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 12482887738) (lf 11208351879) (lf 11208351879)) (lf 90068884532266470469812234) (lf 1504246261309063182) (lf 3326229)) (node (node (lf 5570453523) (lf 917600) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 1777753) (lf 3162439)) (node (lf 50029859676187) (lf 12416524441) (lf 1876069) (lf 3211639)) (node (lf 811043) (lf 118210990497927) (lf 1657386792527921200) (lf 15704342558))) (node (node (node (lf 2885902347) (lf 827456) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 102158438002440724053245970) (lf 3522847)) (node (node (lf 99516071190675) (lf 15704391786) (lf 99516071190675) (lf 99516071190675)) (lf 8929061900174174208146) (lf 51133398278171) (lf 3342675)) (node (lf 981870491076804746) (lf 846779546229620890) (lf 128108608643271) (lf 10939990040)) (node (lf 1876149) (lf 15638012103) (lf 134156727894194) (lf 14362001443))) (node (node (node (lf 13758472331) (lf 1015875) (lf 13758472331) (lf 13758472331)) (lf 1433647) (lf 7852433491) (lf 3359023)) (node (lf 47830836371463) (lf 16443220149) (lf 53332555817045) (lf 3490145)) (node (lf 121508719763613) (lf 103916332548268) (lf 15638012073) (lf 10469269532)) (node (lf 6715398561535624495238) (lf 99740291233316286277107722) (lf 1684408939645157430) (lf 1335420)))) (node (node (node (node (lf 1006706695) (lf 117659958689846) (lf 1006706695) (lf 1006706695)) (lf 15637881001) (lf 15906480331) (lf 3260675)) (node (node (lf 936845489046913160) (lf 14630518874) (lf 936845489046913160) (lf 936845489046913160)) (lf 62125695688745) (lf 5839151175) (lf 3408193)) (node (lf 101715094462613) (lf 35737953558581) (lf 1585320401323032608) (lf 3285391)) (node (lf 35736342749209) (lf 1745101) (lf 68727060930637) (lf 11677319198))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 53331750412365) (lf 3424537)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 102816619602099) (lf 53332287332377) (lf 3162443)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 958565) (lf 3449251)) (node (lf 1859747) (lf 126457260597382) (lf 7852679267) (lf 11677319203))) (node (node (node (lf 10403029131) (lf 917568) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 133605361361107) (lf 3260709)) (node (node (lf 99516339658901) (lf 1015920) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 1558296054712647706) (lf 3277145)) (node (lf 981886983751221386) (lf 35738222026797) (lf 127558852821190) (lf 10201071640)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 68727329415253) (lf 786467))) (node (node (node (lf 918828892453707914) (lf 827470) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 7852499029) (lf 3522863)) (node (lf 118207768879251) (lf 3825655847) (lf 68725718605909) (lf 3195235)) (node (lf 6936696433977169445004) (lf 35737953509409) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 3288670247) (lf 129207314768011) (lf 16443580601) (lf 11677491246))))) (node (node (node (node (node (lf 286727) (lf 11677769774) (lf 286727) (lf 286727)) (lf 7046832169) (lf 1679437) (lf 15638143161)) (node (node (lf 43432789794823) (lf 16241279054) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 14295916693) (lf 3359031)) (node (lf 118209782145159) (lf 101717107957927) (lf 105180088500219139439820828) (lf 3211625)) (node (lf 8117414157133615890572) (lf 581699) (lf 130307900334251) (lf 119857237147676))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 15906611405) (lf 3514795)) (node (node (lf 1543675923) (lf 14630649946) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 119311441748119) (lf 3547567)) (node (lf 7969822190145161576596) (lf 11511025036863824265240) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 53330676293661) (lf 47834058006599) (lf 130307833233612) (lf 639006))) (node (node (node (lf 13490135177) (lf 133053390143546) (lf 13490135177) (lf 13490135177)) (lf 129204361715851) (lf 62128917192781) (lf 3490077)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 133602810945683) (lf 14564384969) (lf 3359055)) (node (lf 120407060603027) (lf 103916399648923) (lf 1892455) (lf 3416479)) (node (lf 1417379) (lf 5973352521) (lf 7718330419) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 133605361344659) (lf 3309863)) (node (lf 17044108140563) (lf 7852236853) (lf 120410684874907) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 1908841) (lf 10201333784)) (node (lf 100616656707719) (lf 50033081294923) (lf 1103514964915290292) (lf 15704342563)))) (node (node (node (node (lf 1138823) (lf 11677859886) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 6241787981) (lf 1711436585663037500)) (node (node (lf 95667109314694) (lf 14362124374) (lf 95667109314694) (lf 95667109314694)) (lf 96768768688270) (lf 14832803989) (lf 3391803)) (node (lf 31337759301641) (lf 828762948696850582) (lf 121510666338460) (lf 3391851)) (node (lf 1288047087694594062) (lf 598083) (lf 129758144315562) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 12214829110) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 44535523139599) (lf 3293449)) (node (node (lf 5570224147) (lf 1876064) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 118761685926038) (lf 3260741)) (node (lf 17044376608787) (lf 12416639145) (lf 1053968771944571042) (lf 3309941)) (node (lf 319523) (lf 56630151012359) (lf 62129722499121) (lf 827422))) (node (node (node (lf 1812062219) (lf 14362001472) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 63228026200147) (lf 3440927)) (node (node (lf 29138736029715) (lf 15435956326) (lf 29138736029715) (lf 29138736029715)) (lf 133603213598867) (lf 14564270233) (lf 3539279)) (node (lf 120409073868947) (lf 103366643826858) (lf 6913024071) (lf 3383707)) (node (lf 1876137) (lf 99135754527527676485877768) (lf 134706483585203) (lf 1335363))) (node (node (node (lf 7453250302387237781643) (lf 15704342595) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 1089990970819895442) (lf 3244331)) (node (lf 47832447000599) (lf 16443154611) (lf 120960977551514) (lf 3408225)) (node (lf 121506572230805) (lf 95509714816837451367415836) (lf 13282128667113555558440) (lf 133051108442136)) (node (lf 127005875364007) (lf 58829174300683) (lf 843863) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 12214337590) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 7315496973) (lf 3187075)) (node (node (lf 14027202697) (lf 14362214486) (lf 14027202697) (lf 14027202697)) (lf 35737416622125) (lf 5973401683) (lf 3326269)) (node (lf 84628054252200188107210772) (lf 101167352037526) (lf 53332555735073) (lf 3244397)) (node (lf 18144022470681) (lf 1679561) (lf 62129722712141) (lf 10469998620))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 1504246261309030414) (lf 3162391)) (node (node (lf 82814444134824463330082835) (lf 16241279072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225878437907) (lf 53332287348821) (lf 3211591)) (node (lf 50031738724379) (lf 833265998702641304) (lf 827491) (lf 3252619)) (node (lf 1368227) (lf 127007083520135) (lf 1657386792527724592) (lf 917534))) (node (node (node (lf 5033385995) (lf 1876032) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 120410953392339) (lf 3178789)) (node (node (lf 117108257235091) (lf 133056611369066) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 51133398212635) (lf 3359063)) (node (lf 981886983818403986) (lf 102816283967642) (lf 128108608643239) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 13490512009) (lf 134156727763122) (lf 14362632278))) (node (node (node (lf 95118293049483) (lf 14362001486) (lf 95118293049483) (lf 95118293049483)) (lf 26941189349391) (lf 6241853525) (lf 3408175)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 53332555817037) (lf 3514795)) (node (lf 121506572181645) (lf 103915929829532) (lf 1049465172316979368) (lf 10940022812)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 2007273) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 119858981978166) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 13758980237) (lf 3293443)) (node (node (lf 936845490254889100) (lf 14630559834) (lf 936845490254889100) (lf 936845490254889100)) (lf 62126769446959) (lf 5839151127) (lf 3440961)) (node (lf 119307280507029) (lf 35737953558569) (lf 1585320401054597152) (lf 3375473)) (node (lf 53328528793625) (lf 1876173) (lf 68727060930605) (lf 12214255646))) (node (node (node (lf 40133852209159) (lf 15369453626) (lf 40133852209159) (lf 40133852209159)) (lf 129205167038635) (lf 62127843434573) (lf 3522841)) (node (node (lf 14161191059) (lf 15705350250) (lf 14161191059) (lf 14161191059)) (lf 100617462112403) (lf 53332287234073) (lf 3195211)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 1876195) (lf 3187075)) (node (lf 368675) (lf 1646665) (lf 7852679251) (lf 11678277678))) (node (node (node (lf 11476770955) (lf 16241279040) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 133604958691475) (lf 3309861)) (node (node (lf 117108525703317) (lf 16241361010) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 1558296054712582170) (lf 3359067)) (node (lf 1286173) (lf 35738222026781) (lf 127558852821158) (lf 10201096216)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 68727329415221) (lf 1335392))) (node (node (node (lf 1171471) (lf 1876046) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 7852433429) (lf 3211569)) (node (lf 100615582834823) (lf 3825655831) (lf 68725718605853) (lf 3309923)) (node (lf 8117288054694580748428) (lf 1441187618913452080) (lf 1630362445917470762) (lf 10469507100)) (node (lf 3825541159) (lf 128657491853515) (lf 16443449529) (lf 11677581358))))) (node (node (node (node (node (lf 548871) (lf 15369355310) (lf 548871) (lf 548871)) (lf 7046897705) (lf 5436448843) (lf 134155989614776)) (node (node (lf 43433863667727) (lf 1015886) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 14832836821) (lf 3522871)) (node (lf 819738705199775878) (lf 101717107957911) (lf 121510733455517) (lf 3309929)) (node (lf 18144022454287) (lf 614467) (lf 129207851638955) (lf 10469769244))) (node (node (node (lf 79187223900077411688054791) (lf 128655075131446) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 32438747488267) (lf 14832738445) (lf 3547567)) (node (node (lf 1812111379) (lf 133055537627226) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 119311441649815) (lf 3178821)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 53330676293657) (lf 56630151028807) (lf 130307833233580) (lf 14362001438))) (node (node (node (lf 900812294652502150) (lf 12483264570) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 62128917192777) (lf 3522845)) (node (node (lf 14161240211) (lf 1015909) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 119311441666201) (lf 3408207)) (node (lf 102814874558603) (lf 103916399583387) (lf 7047274595) (lf 3473789)) (node (lf 1482915) (lf 7047094345) (lf 7718199347) (lf 524323))) (node (node (node (lf 11476885643) (lf 786499) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 1089990970954121427) (lf 3326247)) (node (lf 17044108140551) (lf 12416622771) (lf 120960977617098) (lf 3244381)) (node (lf 103914654638235) (lf 68723839311925) (lf 62129454243913) (lf 126454038577176)) (node (lf 127005875314855) (lf 58829174317131) (lf 942183) (lf 15704809578)))) (node (node (node (node (lf 1204359) (lf 133052584837166) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 7315529805) (lf 1711436585662906428)) (node (node (lf 10805698697) (lf 15369683030) (lf 10805698697) (lf 10805698697)) (lf 96768768655502) (lf 16443416725) (lf 3473723)) (node (lf 48932092846103) (lf 101167352135846) (lf 121510666272924) (lf 3457387)) (node (lf 1288047087694561294) (lf 630857) (lf 129207784521898) (lf 128653330300956))) (node (node (node (lf 13355786375) (lf 12482773050) (lf 13355786375) (lf 13355786375)) (lf 90067113590792198824411146) (lf 43435743043599) (lf 3424531)) (node (node (lf 3422773267) (lf 15435874400) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 118761685827734) (lf 3293509)) (node (lf 17044376608779) (lf 12416639129) (lf 1089997568963535010) (lf 3342709)) (node (lf 352291) (lf 98531217821732469624815622) (lf 62129454063665) (lf 1875998))) (node (node (node (lf 2885804043) (lf 14630469696) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 63228026216531) (lf 3473695)) (node (node (lf 10182981059645553156114) (lf 133056342933606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 6863008549520194945170) (lf 977398781112287384) (lf 3162451)) (node (lf 120409073868939) (lf 103366643826842) (lf 6912794663) (lf 85772107743256)) (node (lf 1482925) (lf 14027399367) (lf 133605898215603) (lf 639011))) (node (node (node (lf 10537246859) (lf 917571) (lf 10537246859) (lf 10537246859)) (lf 15906349229) (lf 1744981) (lf 3309867)) (node (lf 47830836371475) (lf 12685090997) (lf 120410617757850) (lf 3440993)) (node (lf 103914386186381) (lf 103916399665309) (lf 15638257865) (lf 10201563160)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 843831) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 14027432139) (lf 3195139)) (node (node (lf 792721504878035080) (lf 133055269191766) (lf 792721504878035080) (lf 792721504878035080)) (lf 62125695688749) (lf 5973401671) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 1585320401323098192) (lf 3309933)) (node (lf 35736342749213) (lf 1745097) (lf 68726792478797) (lf 286750))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 1504245711217672206) (lf 3211543)) (node (node (lf 10134659219) (lf 1015904) (lf 10134659219) (lf 10134659219)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3342663)) (node (lf 32437673615379) (lf 1531963) (lf 860261) (lf 3277175)) (node (lf 1400995) (lf 127008023044231) (lf 1657386792259289136) (lf 16241279006))) (node (node (node (lf 5033517067) (lf 15435874368) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 133605092925651) (lf 3195173)) (node (node (lf 99516339626131) (lf 15704490090) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 50033349713947) (lf 3178841)) (node (lf 981886983818403978) (lf 1548349) (lf 128108608413863) (lf 100065759117336)) (node (lf 1368103) (lf 14564335817) (lf 133605831098546) (lf 14630469667))) (node (node (node (lf 11611119757) (lf 14630469710) (lf 11611119757) (lf 11611119757)) (lf 26941189316623) (lf 7852466261) (lf 3457327)) (node (lf 84023517546404981246148614) (lf 1499191) (lf 68725987057755) (lf 3539297)) (node (lf 121508719730837) (lf 35738222010417) (lf 1925227) (lf 95667980976156)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 2007257) (lf 102266258800686)))) (node (node (node (node (lf 2617368583) (lf 12214599734) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 14832771277) (lf 3326211)) (node (node (lf 936845490254889096) (lf 15369715802) (lf 936845490254889096) (lf 936845490254889096)) (lf 62126769446957) (lf 5839052823) (lf 3473729)) (node (lf 88520954929289) (lf 35737953558553) (lf 12986944727638820388896) (lf 3408241)) (node (lf 53330676293663) (lf 1876181) (lf 110016382146554406048989228) (lf 12482723870))) (node (node (node (lf 1188989886728839174) (lf 126456320278586) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 129204227498123) (lf 53331750412361) (lf 3293467)) (node (node (lf 10403111059) (lf 917605) (lf 10403111059) (lf 10403111059)) (lf 133602945179827) (lf 12691760790363645214744) (lf 3244363)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 1908965) (lf 3219847)) (node (lf 434211) (lf 5973286983) (lf 7852679219) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 1015872) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 133605361377491) (lf 3326245)) (node (lf 954862087250813074) (lf 3825639445) (lf 1558295504352788506) (lf 3391835)) (node (lf 51131384569883) (lf 68723839311931) (lf 1044962122311188646) (lf 10201186328)) (node (lf 100617059377319) (lf 15638012041) (lf 13724904574675183108148) (lf 1335397))) (node (node (node (lf 25840603750411) (lf 15435874382) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 14564368595) (lf 3162419)) (node (lf 118207768879239) (lf 3691405335) (lf 68725987057749) (lf 3342691)) (node (lf 8117414157133615939732) (lf 1441187618913452064) (lf 1630362445917274154) (lf 10469531676)) (node (lf 7046766631) (lf 119860459298954) (lf 1908953) (lf 117659421818926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c246fc5390b41 0xf5c1d048e18886 0x1c063a6870091c7 0x1a64472c74d0c91) (w 0x1a62474c18b11cf 0x4fc0c548eb8e9a 0x1a8e31386a291db 0x19441c186250d41)) (q (w 0x23c609f883891df 0xe82479c52b0ab5 0x1d3433948f5898e 0x23e60cf851c91ef) (w 0x63c47dc8e50dd5 0x1a2e3a6868a91fb 0xc4247fc8eb0ce5 0x1d3438e49018632))) (q (q (w 0x241621583a09207 0x241e07c82cb0621 0x1c52484c6270ca5 0xe4c2d086ab0e6a) (w 0x242e12182908b43 0xc42486c22106a1 0x23dc38e490f8592 0x244e14e83829223)) (q (w 0x245633b87250c9d 0xc4248bc35d0f21 0x4fc0c6491981c6 0x9ea48ec19f1237) (w 0x7bc2b0491f8452 0x6e416680189243 0x195439e867e9247 0xdf233fc1c3056e)))) (q (q (q (w 0x1942c6492586be 0x24540c64927851a 0x674074818e9253 0x24b617382ce9257) (w 0xcec497c68b0d31 0x67c1af837f1263 0x1b9c39a86aa9267 0x1572282c5050726)) (q (w 0x239c0c746e783da 0x1d1437649358702 0x24e628d89378e86 0x1d0249dc7d50031) (w 0x1bd4379493d8c52 0x146c4a0c6a1127f 0x1b2639286c89287 0x19e4365c6f50d95))) (q (q (w 0x19224a3c435128b 0x23ec28d4949927a 0x1d0c3a2869a9297 0x5140a48018929b) (w 0x25463a686dc929f 0x189434849538dd6 0x1a363a2868c92ab 0x255437149578c96)) (q (w 0x1f144a7883692ab 0x1f663ec801892b3 0x25640a58143028e 0x256e4a8874092b3) (w 0x624aec7f30031 0x1f7400c47c98f92 0x1f163e280188fbb 0x197c1c986210d61))))) (q (q (q (q (w 0x23d626188f492bf 0x19da4b0c45f0955 0x1a7c13e86778c46 0x18a4339827c92c7) (w 0x55c00981548ce7 0x55e3a6868482ab 0x1b52342c2ab0679 0x240c32446d58e9a)) (q (w 0x16dc313872892cb 0x21342f8881492cf 0x1e742f887a692d3 0x1f063e0801892d7) (w 0xa324b6c6270cf5 0x17c4416496f846e 0x25ce0f6831692e3 0x1d0a4bac6d50dd5))) (q (q (w 0x189432849778e8a 0x1a2439f86568c4b 0x1f540ea46518386 0x1a9c1c94689911e) (w 0x23243f981d48fab 0x70c310865e8fe7 0xe4c16f86b10c43 0x197e2a185d285bf)) (q (w 0x19c1a649798a7a 0x23dc375497b869e 0x25fe4a0838092fb 0xc5a4c0c4610959) (w 0x16324c1c1b50372 0x17a442e49858486 0x24f43624987909a 0x2626295858a927b)))) (q (q (q (w 0xa3a4c5c9630701 0x1d34362498d83da 0x10d44c8c6eb131f 0x26563a286de9327) (w 0x193a4cbc52b0bad 0x266e21a89998d92 0xbc4246817701c1 0x266e4cd818e81c3)) (q (w 0xa424cec1ed0ac1 0xd743ca499f83da 0xd7442249a186be 0xdac40849a38f26) (w 0x23bc0c749a58eee 0xc963288324934f 0x62328c7bd0031 0x1f4400c49839306))) (q (q (w 0x1e1c099889a8fa3 0x14f42a185d09353 0x9f448a818e9357 0x26be22c84ac935b) (w 0x6d40fa49b18986 0x17b42f3889683eb 0x3e416383109367 0x26de3118722936b)) (q (w 0x26e6034858d0a61 0x1e1c45b84fd1135 0x984137858c9377 0x150421085a8937b) (w 0x27063a6870a937f 0x270e02e8063012d 0xd3a4e2c8eb0e15 0x25341bf49c7858e)))))) (q (q (q (q (q (w 0x272e4e087409393 0x273617382ef069d 0x273e1bf892f0679 0x19544e8c73d0c25) (w 0x8ac4e9c1c30016 0x23fc1c049d58446 0xaac18649d784f6 0x1854309800a861b)) (q (w 0x18a4385857c8c27 0x1c2e4bb871e8c2b 0x19d24ecc25f0499 0x120428849db8e8a) (w 0x277e497833e93bb 0x14ba313c6270d25 0x1d02297c1bb0a7a 0x1a42c746938d16))) (q (q (w 0x16442c549e180ce 0x18324f1c60d0442 0x1942c749e58b22 0x240c36249e780c6) (w 0x188e311869e9207 0x1c8a4f4c2210521 0x53427546238c46 0x27ae392870e8e47)) (q (w 0x27b613082670519 0x15fa4f7c2b30679 0x1d1438649f18452 0x27d6153828e93e7) (w 0x1c32488c91104f5 0x1cf4367470d93b6 0x1cf435d46cf8d4e 0xe4c1f786a70d77)))) (q (q (q (w 0xf541e9821e93b7 0x27e62c9861093ef 0x16d24fdc45f09dd 0xd943be49fd8b26) (w 0xdc01d84b093ff 0x280e24383a09403 0x16d2502c4810741 0x259c33d4a079222)) (q (w 0x259e10681f48cf7 0x282e18b8a098622 0x18423a9c7530031 0x1a9a314c6290e82) (w 0x27461c9800b13a2 0x283615682b113a5 0xd52507c2c9062d 0x257c0e14a118592))) (q (q (w 0x1fd418f875492bf 0x14b629e852c9427 0x146250ac3d10771 0xe6c2874a1792fe) (w 0x1bd4393450d8a1a 0x286622f84ac8a1f 0x13ac50dc48b0ba1 0x109c04d4a1d88b6)) (q (w 0x23ec28c4a1f883e 0x4ac2788a218316 0x288e22f89fb09ce 0x2896277841909d5) (w 0x175a513c0eb0315 0x15642974a298592 0x28b615e83109457 0x2742517c7450c95))))) (q (q (q (q (w 0x1742518c3e507d6 0x255c19f4a338a56 0x139c0348400946b 0xdac1bf4a3789d6) (w 0x136431486dc9473 0x12a425384908c53 0x28ee2c9857a8923 0x28f601783d5008d)) (q (w 0x1b7a51fc4990a31 0x137447686df945e 0x4cc26e4a2f827e 0x1c943704a4187d2) (w 0xfa42c084d90e1e 0x6411b81d48e1f 0xd32392c1ef03c6 0x1472521c2ed05e6))) (q (q (w 0x291e0c68a4591f6 0xffa524c1310315 0x11a525c3a108aa 0x2936050809d0052) (w 0x1462527c4f709b9 0x1bca528c4db12a6 0xb242e9450f8a1e 0xdfc19084be94a7)) (q (w 0x18443a187450d36 0x197436c81c306ce 0x1abc35486e90e7e 0xde43084a558726) (w 0x111c2d84a578a36 0x117c4004a598ace 0x29764c8843094b7 0x29140c54a5f8a3a)))) (q (q (q (w 0x298e22185b094c3 0x1fd2532c19d0f35 0x1bc0364a678bde 0x29ae1238a1094d3) (w 0x1ffa536c4f71021 0x82c0fa4a6f8bda 0x29ce537880894e3 0x1d343758a6d0a31)) (q (w 0x1462324c8ed0c92 0x17842e84a6d8dda 0x1e6c32487f694eb 0x79419583148c93) (w 0x29e6224809a94ef 0x29d2358c6b10725 0x6743244a7b8a56 0x172c18746498f36))) (q (q (w 0x29fe4a6861094fb 0x2a061af81a706fe 0x30408382c90c91 0x130c40185d50eaa) (w 0x12ac07184b30912 0x295c2da44c38962 0x295e12389228c93 0x2a0e16780130491)) (q (w 0x20041dd84c314dd 0xeec25544c39012 0x2a1e3498610950b 0x53c3fb8365067a) (w 0x4ac15580c50032 0x253e3de894f0eee 0x1752544c8fb0315 0x13c42458811129e))))))) (q (q (q (q (q (q (w 0x164426184ef09ce 0x12245428a728987 0x130e26185830ba2 0x160e37b86a31471) (w 0x12b2343c6a50d0d 0x17bc3fa84c1020a 0x12ac01c84ac9517 0x2a2e5458808951b)) (q (w 0x2a3e3aa832f0c0d 0x130e2618a8b14e5 0xcf22c1c5830a31 0x143c28b4a8b86ca) (w 0xd343fb4a918b62 0x130e53d84c29527 0x27253dca8d1509 0x2a1603e81930526))) (q (q (w 0x63254aca671011 0x4fc53048fb91f6 0x38c3aa879b033a 0x12ac25884b30992) (w 0xe418a4a978fee 0x2a5c54cc3bb0076 0x29bc3fe8443065a 0x2a5415f82c903aa)) (q (w 0x202440688070f7a 0xc3c10780a09537 0xa4c2f181d5065a 0x110c28d85b50326) (w 0x1bb438f8a670ffa 0x176430587430e8a 0x16443de8a9b0baa 0x203421485a30842)))) (q (q (q (w 0xe8440884f71012 0x16d254dc8070986 0xdc0fa4a9d8886 0x200a54fc30f0622) (w 0x139c4004a9b9536 0xe84212841b1536 0x2a0a54dc8070986 0x157401d81e714ae)) (q (w 0xbb40ea85710ab6 0x14ac2e885d70b1e 0xe8420d85a31536 0x130e40387bd0986) (w 0x2a0e1af8a870675 0x163c3fb82210ff2 0x164415585cf0592 0x254c28d4a878986))) (q (q (w 0x4fc0cf84db1537 0x2a8e0cf879a9543 0x1d0c3a286ed0a36 0x1fe427b85d90c16) (w 0xd5c1af8a92954b 0x69c2b28a8e9527 0x145c28d85b10966 0x1d0c3a286ed0e3e)) (q (w 0x174c2c28a930c22 0x110c54387f9154a 0x204427b8a950ffa 0x29ba3a1c80d0b22) (w 0x1fda543c3a108ae 0x1d0c4014a8f86a2 0x1d0c20d8a868e87 0x1d0e40484c3100e))))) (q (q (q (q (w 0x29ba543c0f50315 0x130c3a1880108be 0x1cf435347439012 0x24b2353c3930df2) (w 0x17642e98607060a 0x1d2400c860b048e 0x157437a83b70946 0x145c2b286f30ab6)) (q (w 0x13dc3fe84431522 0x200420d858f1022 0x115c231845f0742 0x130c2c888070f7a) (w 0xc42182c7430a56 0x17e423486f98186 0x163a54ac4830b9a 0x2a96314826507c6))) (q (q (w 0x1fdc1cd835f0b52 0x174c06482c908d2 0x134427b87f9152a 0x1fd42258591100e) (w 0xc5a553c7ff0be2 0x7c416485630072 0x13b403380190492 0x106c21285a30b1e)) (q (w 0x14ac22d84650742 0x200455388109553 0x1ffc2f887f51552 0x130c40387bd060a) (w 0xc1640687430a56 0xa7c102847714a9 0x16c42da860b0792 0x1bcc37a87270e92)))) (q (q (q (w 0x110c3fc8aa30a36 0x115c1d084050ffa 0x20143dd87fb0ffe 0x13dc2618591100e) (w 0x7541af8aa494ab 0xb2415f85710fee 0x2a543fc85d30c0e 0x12e43fa8755065e)) (q (w 0x13dc52a84930be2 0x164440387bd09a2 0x1d0c29584c30896 0x17c43fa4a558966) (w 0x1ef422f8aa90ffe 0x130e3a184c3100e 0x20341828a551021 0xc1640184c31002))) (q (q (w 0x15c4261c1e70ab9 0x178c15f85d28e87 0x1aae355839294ab 0x2a562d8870b0c15) (w 0x2a962ae803b0771 0x2aa62b28aa78ab6 0x1e6a555c13f0f35 0x38c0958a6514c2)) (q (w 0x6454b84b114d6 0x1d5425987bd0776 0x17bc3fa8a7b0992 0xd7c3fc4a659012) (w 0x40c5324a978676 0x17bc3fa83bb0962 0x17f41894a659012 0xf8c2c643138baa)))))) (q (q (q (q (q (w 0x2a5c4708221155b 0x1bd43a686910d8a 0x13dc28b86f30dd6 0xc4c15588110886) (w 0x12c41d18a0f0fee 0x1fd45328a01020a 0x110c40483050bde 0x203453d84b30ffa)) (q (w 0x1e6c0718a228627 0x29ec25983bb0962 0xc6451c87f88d8b 0x1b145008105062a) (w 0x68c40485ef0fea 0x1a8453d84c90eaa 0x12cc28b86f30dea 0x20443fe8a7b0886))) (q (q (w 0x139c27885090eee 0xe84189880107ea 0xc4e401880d100e 0xd02362c5fd0621) (w 0xc4c53946f3827e 0x15d610885748627 0x1d362f182bf0ba9 0xe4a511c13f09b9)) (q (w 0x178c2ea46af8d5e 0x38c329818e94cb 0x1b3c1c946538d4a 0x2a5e4c9851c8d9f) (w 0x1b8a557c4c114f5 0x2abc53946e38dea 0x53c27743138626 0x1b7647586dc94e7)))) (q (q (q (w 0x1ac1ff48eb86fe 0xc3a557c58b0b12 0x30400c4ab183ae 0x15745538a01095a) (w 0x175c2e885f70bea 0x14ac2c4806b0f7a 0xc4e18283131312 0xe0a3dec3a30869)) (q (w 0xdc1874ab3863e 0x1a41ff4ab58622 0x14b60dd852c956f 0x7ca169c1b905a5) (w 0x150c2f241f3836a 0x14c60dd85308bcb 0x922168c1b905a1 0x6dc1264249836e))) (q (q (w 0x92e0db824a849b 0xb3a0fbc1b503ed 0x15042d442cf8372 0x16962a085a48b53) (w 0x24b22d3c5410b4d 0x6dc4ec492d8372 0x8c60d7823093b3 0xfca1d7c385075d)) (q (w 0xe1c1f843f3870e 0xfbe1c383ee87e3 0x15b2119c1af0465 0x14ec2ef456d8a6e) (w 0xae60d882b88bbf 0x76a15bc1b1056d 0x14e42cf41db835a 0x114e1c484528b3f))))) (q (q (q (q (w 0x772117c1af045d 0x6cc29341dd835a 0x14960d985248a4f 0x26c20d9c1b30a51) (w 0x3f453b452981f6 0x19fe0d8867e9363 0x26e2392c1b70e49 0x6bc4ea49b98376)) (q (w 0x28c61c38a3093ab 0x2a30ec61d0015 0x185c005461f8c3e 0x186630c800a8c2f) (w 0x9a005c61b0015 0x18bc05a40278c56 0x186e32a81c2816b 0x70a315c6570385))) (q (q (w 0x196c0e1462f8cb2 0x70e32e81c28cab 0xe4a32bc6a90725 0x1ae41e643938d5a) (w 0x196639b85f2879b 0x17ca32dc7330be5 0x1cc42f9465d8e72 0x190e3a286428be7)) (q (w 0x9a31dc73b0c75 0x1cec05a40278e76 0xf3639d83cc816b 0x18f2322c6f50c89) (w 0x1a94323463d8d4a 0x1a9639e86b28c8f 0x198231ac73d0c69 0x1cf433446618e7a)))) (q (q (q (w 0x17ce39e85f28cd3 0x19aa354c73f0df5 0x1cfc35e466b8e7e 0x185e39f86168d5b) (w 0x195a315c73f0c55 0x1cd430c46578e7e 0x18be39a862e8c33 0x2a355c7350d55)) (q (w 0x1c6c32a400b8e36 0xe4e38d83928cab 0x18fa316c6e90c59 0x1ba4360463f8dd2) (w 0x1876374861c8d67 0x18ca357c6e90d5d 0x1a5c33346338d2e 0x19c634b86708ccf))) (q (q (w 0x187a34ac6970d29 0x6d400c461f8d2e 0x71e0e38018836b 0x620ddc1bb0031) (w 0x6e400c41b7836e 0x7160e280188373 0x6234bc7cd0031 0x1e6400c46b98fbe)) (q (w 0x1b063f180188d7b 0x62374c7ef0031 0x1dd400c46f58fd6 0x663f380188df7) (w 0x752008c01103a9 0x5c0ea4015802a 0x7561c58526802f 0x6ca292c38b0a49)))))))) (q (q (q (q (q (q (q (w 0x14d40ea41b38716 0x149629a852483ab 0x14c20d9c5350365 0x19c4dc45278a7a) (w 0x1c6e0f882ce8a63 0x2a2a398c9950d8d 0xc1c4964733826a 0x1cde349860c8e6b)) (q (w 0x6e239cc02d03e9 0xdfa39dc0150022 0x19c125473d86ba 0x3c0618a0a8e7f) (w 0xd3c130824a8e8b 0x4c063877586aa 0xce619c857e8f33 0x6323e6c6230b69))) (q (q (w 0x187434147df8dbe 0x1f8e0eb83148d07 0x175a3f3c4811435 0x6323f5c5d30906) (w 0x24b621b87ef9332 0x187a4dcc2211525 0x286e0c780f301de 0x137253bc3690c41)) (q (w 0x13f409a861112b6 0xe944e84a8b86ca 0x188c1c043ab8756 0x13f45204ab986be) (w 0x2af64db85b49577 0x28ec2d885211551 0x1b1c4c789f30e3a 0x30c2344aa98b26)))) (q (q (q (w 0x2b060648468957f 0x2b0e0ea861f0dfd 0xe02562c3570c21 0x4432847cd8f9a) (w 0x1752563c015002e 0x15541874ac98896 0x240615589009597 0x2b3608181050ca1)) (q (w 0x1ddc1af814b0fed 0x12c2567ca3906fe 0x25dc3074ad1876e 0x28c62288a3095a7) (w 0x136256ac4db09ba 0xe8c2184ad78e62 0x182c49e843095b3 0x18a249ec59307d2))) (q (q (w 0x136a314c59307d2 0x1b2421b4adb8dbe 0x2b7e473837e95bb 0x2b862d889030861) (w 0x12aa571c18b0f35 0x9942d44ad995b2 0x12ba573c58f15cb 0xcc0da4ae981c6)) (q (w 0x2466155891895d7 0x1c5a576c6af0e0d 0x1c5e12d859f0d5e 0x2a34577c0bf0ca1) (w 0x1a43284af1895a 0x2a3427384eb017e 0x2bd622a8af3895a 0x2bde2ce859b12bd))))) (q (q (q (q (w 0x16c257cc9770c19 0x189c3994afb8b26 0x2bf6095818a8e67 0xf8c57fc12b09d9) (w 0x2c0e1f184e69603 0x16da582c44b0959 0x136a583c3830c46 0x1d12584c13309fa)) (q (w 0x2e406f47458192 0x12c2585c1850302 0x201c5634b0d806a 0x1b3e3678452958f) (w 0x145a587c021075d 0xf8c26c4b11927e 0xc4c295844b0b12 0x2c560d3837e9627))) (q (q (w 0x182a58bc9770c15 0x112c2554b198b26 0x238426c8b1b8746 0x12ac061846c963b) (w 0x7456a4b1f895e 0x1c542cf4ad5831a 0x1c5622584da8b3f 0x2b5609f8ad511d9)) (q (w 0x2aba590c3b10ab5 0x7c42b14b23872a 0x2c3c2184b25876e 0x2c8c5894b0f8866) (w 0x2b0a591c4d10a56 0x15ec02680210162 0x10c421984dd09b2 0x1bac4c789511382)))) (q (q (q (w 0x2c3a561c3e90a2e 0x1b4435a84530722 0x2c6058800b0c2e 0x137426c804d0042) (w 0x263c4a884310866 0x1622593c5170dd6 0x4042574b298a56 0x103420484309657)) (q (w 0xe8422d8312965b 0x5243284b2f900e 0x2cc627384ed08c2 0x10d4218805107e5) (w 0x2cce0828ad080a3 0x15ea571c0e315c5 0x2bca59ac4130812 0x18843844af388be))) (q (q (w 0x2cbe1fa8b2e966f 0x2ce64fd81490a21 0x183c59dc9370a31 0x2cfe4a08518967b) (w 0xec447983dd0955 0xe5c59c4b418626 0x117c18983fb072a 0x2d0e0a489fa9673)) (q (w 0x2d160a783fb09d9 0xc1413283950b51 0x2d1e2958b290b1e 0x19440f883b50ac5) (w 0x15725a4c52b0596 0x2aba5a5c56307a6 0x2d362958b290832 0xb425a7c3b7095d)))))) (q (q (q (q (q (w 0x2d461aa835105d2 0xd425a9c94b0315 0x2d5e1238b55828e 0x2d6605f80c50621) (w 0x13ac2ea812b0d09 0xffc009846896b7 0x1e66064879896bb 0x10f45afc59b0b61)) (q (w 0xe5c1d88b1e96c3 0x2c160718b0496c7 0x136a5b2c2c9061d 0x2b6c0c54b05960a) (w 0x2d9e310872e95b7 0xe825b4c31906fd 0x2b925b5c5090a0e 0x2b962c4858f084a))) (q (q (w 0x2db6317866d0461 0x1f525b7c5ff0ac1 0x12ba5b8c0510d76 0x2bb42b643b38766) (w 0x2dce48185b495db 0x2dd628d89370c21 0x7ca5bbc50306ca 0x2de62ae855b0076)) (q (w 0xc5c18a82e705a5 0x2df6221880c96f7 0xef45bb8b6b0eed 0x19b41f6856d045e) (w 0x18bc51d857d0e12 0x9542ee85bb0c42 0x16d43058611040a 0x201440385930b62)))) (q (q (q (w 0x26dc37589c10f76 0x146c37689770de2 0x13142574b7f89e2 0x13041d04b818762) (w 0x15bc5904b83898a 0x2e160828b4e9643 0x163c23080670ca1 0xe841fa84e709da)) (q (w 0x12aa5c3c8071642 0xe8432883b108c2 0x2e2640383f507f6 0x14c43fb859116ed) (w 0x11843bb8651029e 0x2e2427384ed1662 0x17ac3fa8b85170e 0x2004407880715ea))) (q (q (w 0x2e1e3ff88030886 0x70c4d2829f0701 0x2040f8861d1662 0x284c19080e501ce) (w 0x62c0c685610646 0x2424251812b159e 0x1bdc27384ed0d46 0x132447c83f50eaa)) (q (w 0x2e1c25985ff1706 0x110c0cf85e90ffe 0x2014403880d0ff2 0x200c40787bb0ff6) (w 0x284e40888010f36 0x2e1e27f84b50a2d 0x2e262ad83d1154d 0x2e2e26684cb0741))))) (q (q (q (q (w 0x20225c6c5e90ffd 0x203c5098b8f8bce 0x121c20f88e29427 0x2e460cf87f891c7) (w 0x2b661f184e115b1 0x2a4c1af894f151d 0x16142d48611137a 0x13c44088591084a)) (q (w 0x14c4578458595ca 0x183a298c80709de 0x1fdc1af833b0b7e 0x14c42308651048e) (w 0x2b942c2858d0442 0x1fd45c287f915b2 0x25dc2f485eb0ffe 0x1bac3768627131e))) (q (q (w 0x203c5c8851b0dee 0x203422184f11022 0x18c014808c8a63 0xe04149809d0142) (w 0x6743fc81ab134a 0x109c28487550b1a 0x2e0c26483f5084a 0x17a437b87ff0d46)) (q (w 0x14c425988e30a2e 0x110c278880f100e 0x203c5c78803101a 0xa6400879b1426) (w 0x2bb2298c35f06fd 0x16c42da83c9040a 0x12bc2ab83148b0b 0x284e0a284ea929f)))) (q (q (q (w 0x2cc41fb865108c2 0x26942818b74951f 0xe840cf8a8f0eee 0x2e1457a8b210ff2) (w 0x17a42f587ff0fea 0x201c40684430b26 0xe02547c811101e 0x2c0c52f4a9386be)) (q (w 0x2bd625983a30946 0x1ffc2d885650ab6 0x147437885e9136e 0x2e32581c4430966) (w 0x2c0c0ce87550992 0x203c547880d0b26 0x2e3c408880b0a4e 0x1e6c4018801101e))) (q (q (w 0x2dfc4064a8f8052 0x203c2a28b7d1722 0x203c5c788111016 0x200c4008029151e) (w 0x31416840298f36 0x8ba547c34d06a2 0x156a581c61b0cd2 0x17a44074b318aca)) (q (w 0x120c2ab860696eb 0xcbc25684af062a 0x2d5c0464b7f8202 0x2694023809b0fee) (w 0x9bc135827106be 0x16442d486110392 0xf325c6c7f91022 0x16ac086842f097a))))))) (q (q (q (q (q (q (w 0x2b54527837f0c22 0xd7c54988ed123a 0x242435186ef027e 0x25dc37589510dee) (w 0x13dc221851b0dda 0x4ac4e38650821b 0xd5c4d284db16ae 0x204430586110b7a)) (q (w 0x62a2d5c5eb0fea 0xe8c47049c7960a 0x112c26b8ad58956 0x40c16380ca960b) (w 0x91c328845901b2 0x2e3408687f70b1a 0x11242378b7f0eaa 0x1eec40288070742))) (q (q (w 0x13445b186ed12ee 0x4ac2f38809170a 0x13641f181330eee 0x1fd43cd89c7160a) (w 0x263c37b89090bd6 0x146c3758951101e 0x204427b880d0886 0x1ffc3fc8aa30052)) (q (w 0xc5a06cc80316ea 0x1944081810d858e 0x16242c68559048e 0x1fdc58f85ab0b22) (w 0xf8c06c813f0736 0x1e6c4e38b0509b2 0x17ac40487f5170a 0x263c4a889770bce)))) (q (q (q (w 0x1bdc37586ed1212 0x1fe42218aa30a36 0x13445ba87ff101a 0xa440884f7101e) (w 0xbcc2f240d99006 0x16ae021812688df 0x28ea55ccab90b6d 0x1c742dd8b059382)) (q (w 0x110c2c985b1152a 0xfa44078565101a 0x2a5601484f71016 0x27cc5b1c5bb0af5) (w 0xe8c49e88e10d8e 0x110c2c988090ab6 0x13dc54a880d0bce 0xfa4293880f1022))) (q (q (w 0x200c01480d91016 0x24f62268a3081b3 0x45c08982dd019d 0x38c3cd8133030e) (w 0x183c31887d50786 0x114400586130962 0x13422585bd089a 0x293c26c83a30042)) (q (w 0x25444bb84310866 0x1bac376863d131e 0x1fec40285170dee 0x17a43ff84f70f76) (w 0xf320c3c4b3101e 0x18bc01e83a90ad6 0x8c433686190d56 0x183c1a0859d06c2))))) (q (q (q (q (w 0x11442e384d70c16 0x1fec40285bd089a 0xf61f583e90f76 0x136a1d4c35f142d) (w 0x2e0c202803d1556 0x1ffc2648755100e 0x189c377880f0bd2 0x25dc37589510dee)) (q (w 0xa427b85170dda 0x162201ec0d90966 0x164418a84b10ab2 0x16f426b860b15c6) (w 0x1fd42f487ff0896 0x2b1a1e1c3e30bd6 0xc5418881e70576 0xf36123823d159a))) (q (q (w 0x16341a885911589 0xf0c26d812b079a 0x1fe401e81a70fee 0x1bdc4848603101a) (w 0x1bb44bb86eb12a2 0x202c1f184b30a2e 0x1fd45be818707d2 0x13243aa84f70bd6)) (q (w 0x17a43ff8b83080a 0xa406c8807101e 0xf64a984dc8053 0x2e3c40180291021) (w 0x128c1894029901e 0x23cc29583d11712 0x61e36285d281b3 0x1bac1f1895109b1)))) (q (q (q (w 0x110c2e785170b12 0x13dc301880d0622 0xc142f787f50966 0x131418984a50896) (w 0x36440485ed0ffe 0xc4c52d80290bfe 0x20242f687ff098a 0x36601485ff01b2)) (q (w 0x10cc2db8a850a35 0x105c36489b70dda 0x2abc3708995083a 0xc14589844307c6) (w 0x14ac2b7880d168e 0x159440884f709a2 0xc4c1e984aa8787 0x29ac56683108627))) (q (q (w 0x4ac09f87f70592 0x24244a8879b138e 0x2a8c28d86f70dd6 0x180440687f90886) (w 0x204427b80d90052 0xf0c40485ef0fea 0xf0c4048a6f0052 0x272430743c38052)) (q (w 0xb2411e834c879b 0xd5c5b4831087d7 0xb24535834f159a 0x271c095813f0fee) (w 0x11364a880290f36 0x23cc1d883051645 0x11343fa85ef1012 0x1bac351890912a2)))))) (q (q (q (q (q (w 0xa4551851b0dee 0x1bc438e8648860b 0x1b244c7859112ee 0xe544708aaf0d8e) (w 0x2d1c1d18aa707c6 0x17b440488f30a56 0x1fe422183050ffe 0x134427b83c3101a)) (q (w 0xc1640880d90052 0x2d1a189c45f0625 0x17b4404856f165e 0x299a189c3130ffe) (w 0x2d042568809159a 0xf0e579845f1672 0x2d24226c4650bad 0x7c45a383fb0ca2))) (q (q (w 0x2024295855d154e 0x1ffc2f885ed0fea 0xc1440083130786 0xa4401881101b2) (w 0x110c2c98a9081b3 0xc4e2b2880d060b 0x1eec3fd8b7d164d 0x1baa1e1c0290b72)) (q (w 0xc1428b8547160a 0xd7c47544d78886 0xf0c26b880c8ad7 0x12cc40583e90926) (w 0x164c56143c389ee 0x17b440684f70886 0x1fec40883c30ffe 0x200c01485b90f76)))) (q (q (q (w 0xf0e25980d91016 0x2544470849b09b1 0x110c28b86eb131e 0x263c4a88b1c8937) (w 0x146c30cc6eb09af 0x20343fc84431546 0x204427b880b07d2 0x125456b88e08c63)) (q (w 0x1ffc406849b092e 0xfa440884f70c62 0x36440183c31016 0x177c1c8856c8787) (w 0x14b439587050a8a 0x9542e886550c56 0x184410285d905ca 0x26dc4bb85b50c16))) (q (q (w 0xc1428b86f10dda 0xc162dc84430b26 0x203224dc0e90315 0x202c3dd8805060a) (w 0x2044014845f0966 0x15f44dc86108c63 0x1bac37689c112ee 0x164c18285170b9e)) (q (w 0x20343fc85210886 0x201440883131712 0x12cc014880b0f76 0x18c43ff85ed1012) (w 0x200c06c83c31002 0x18c607184b08627 0x4ac2598af514c2 0x1e6c0ce8b7d09d6))))) (q (q (q (q (w 0x192622f84c90eaa 0xe94353c6a703a9 0xe962c98ae11476 0x1b1607e81f10629) (w 0x5240a284cf0ca2 0x23ae0a4817c8ddf 0x1bba4dcc93f0e21 0x28dc27583950736)) (q (w 0x271e0d3851c8ddf 0x1c44266893f0eaa 0xf8c1fb8a3b0742 0x7c4328814909da) (w 0x11fc23285cf061e 0x2e243fc85210dde 0x201c22185ff0c06 0x17c43fa84b31016))) (q (q (w 0x19243ff85ed1012 0xc4c27885030eee 0x200c06c83c31002 0xc4e408880d0052) (w 0x27ec4d2814915e1 0x263c4bb8ad90c22 0x2a8c28d86eb0dda 0x204422185930ff2)) (q (w 0x192657984f108be 0x2032377c41f0741 0x1842324c80b0c92 0xf8c1af84e709e2) (w 0x14841648a3b0fee 0x17d43fc85d10baa 0x25dc38e89c10052 0x164c22185b10e3e)))) (q (q (q (w 0x271a3bbc565101a 0xcbc3aa87f90972 0x271e0f8830e934b 0x2bfa4e4cacb0ba5) (w 0xd7c308833d09e2 0x272415582c90fee 0xf8c4d285f50ff2 0x116c1d08405074a)) (q (w 0x24fc4bb8b870eee 0x1c9c38f86271382 0x164c2d887290e3a 0x15942b7880d0886) (w 0x16e43fd8805100e 0xd3a1d2c8090052 0xd7c3fb87778592 0x1a8c1bf8acf06ae))) (q (q (w 0x1d543fc86f7034e 0xa418c832f134a 0xc440f88aee8eab 0x2a9c1d185cb0ac2) (w 0xfdc1ca8aa911c2 0x139c51b84eb07c6 0x1612403c4431016 0x26dc470858587ce)) (q (w 0x1d1c25a8497131e 0x13c430583050e82 0x1eec3fd8805100e 0x17b440485f10fea) (w 0x202c2c984430ffe 0x2e1c2c243058bb2 0x26dc49f88e10942 0x1d1c3a4898f0daa))))))))) (q (q (q (q (q (q (q (q (w 0x16162c984430e82 0xd5c1af897b0fed 0x38c32885850c1a 0x156c18883a3076a) (w 0x11942e485cd154e 0x17643fc83050896 0x110c2c987550c0e 0xe9440487fb100a)) (q (w 0x1ffc2f685f10fea 0x202c40880290c92 0xf0c4008313101a 0x2bea014c80301b2) (w 0xb0c2ea40d98886 0x2b042e943058bc6 0xb2454f43138ba2 0xf0e2958b20874b))) (q (q (w 0x9222c2c00d020d 0x18ac33e464984ca 0x2dac27642a38546 0x19f609f81908ca3) (w 0x188206ac0d50195 0x63a36ac29f0542 0xb5c33f475581ea 0x1abc39685de8f77)) (q (w 0x1fde20c8a028e5b 0x1cb2401cb670bbd 0x29aa172c2e508ee 0x40c2564805829e) (w 0x115c53a480788c6 0x1844172860a9013 0x11940a684ee85cb 0x203623184ac9017)))) (q (q (q (w 0xd52408c2e9059d 0x106450249a5859a 0x2816287851c9393 0xfbc2bd4a318b62) (w 0x296e116858087df 0x11b2509c4651425 0x8b44e94a6788fe 0x29be28785b6845b)) (q (w 0xcfa542c923069d 0xaac187495592aa 0xa601487fc9523 0x15f254ac48b08dd) (w 0x30c0da4aa38442 0x7bc2964aa9806e 0x20b2555c243051e 0x13dc1d44ac189ee))) (q (q (w 0x104423c82de8753 0x5940b1820104ae 0xb7e0cf879c84af 0x285a23cc5030b05) (w 0x2a5a2c1c36b0a06 0x12b425884b30746 0x2b1612183549587 0x2b1e27b89431525)) (q (w 0x1842565c52b0b1d 0x29fc5494acd86ca 0x2b3e043881894ff 0x187a56bc2590c21) (w 0xdfa56cc1370276 0xb843074ae386ce 0x186a577c36706fe 0xa42578c2950532))))) (q (q (q (q (w 0x2bce0f785630b0e 0x2bd609c813d0c39 0x2bfe1ac832106fd 0x2c1614a82990385) (w 0x2c4e1a882e906a9 0x208c00b80150f81 0x14845984b1d8022 0x122423f85d09647)) (q (w 0x2cbe045828e964f 0xd42598c24500d9 0xf428b4b398486 0x14ac593403d827e) (w 0x2d0623f8468964f 0x28aa5a3c0b30cfd 0x27641484a2b8b72 0x31c27349d9851e))) (q (q (w 0x24dc3064b4989da 0x78c2ae4b678a3a 0x2afe23f8abe96d3 0x14645bac95309b1) (w 0x162c20d83fe96fb 0x10ca5c3c58f16ff 0x208c58e4b899322 0x2e36166834e963b)) (q (w 0x28f25c7c14302fd 0x28f604c809d042a 0x61206bc0d7171d 0x293205cc1810172) (w 0x2e3e050821d07be 0x20625c8c21103ed 0x14ac5734b938886 0x248c2264ae79652)))) (q (q (q (w 0x178c2e94b958f82 0x78c1444b978586 0xd44062834c9733 0xa3401982889737) (w 0x2e7e099818c973b 0x2e8618a8603095d 0x2e8e18f84c90ec9 0x2e962558aa9095d)) (q (w 0x244233dc67b04f9 0x13aa488c9fd0452 0xe025d3c3a1090e 0xba41ba49df93be) (w 0x6e25d5c2671753 0x12043774bad8182 0xb3a377c4ef09da 0x2ebe2eb85d105da))) (q (q (w 0x12c425683d10775 0x175a5d9c4611763 0xbb42eb4bb588be 0x274a5dbc45f0ba2) (w 0xb3c2eb4bb984a6 0x2d425ddc45f176e 0x28945d34bbd8482 0x2efe0f68314974f)) (q (w 0x2f060db81b50521 0x156c2b1821103e5 0x2e8e5d1881e83e7 0x16225e1c4250b51) (w 0x1582324c58f0c92 0xec41d04bc587ba 0x27f4287851e978f 0x2ace14e8ab28a3f)))))) (q (q (q (q (q (w 0x16a247fc8ff04f1 0xd42b14bc984de 0xec45d34bcb8066 0x12ba5d3c4b1095a) (w 0xe42b14bcd8762 0x11ac24084ec979f 0x30c2ea4bd194e6 0x162c20d858e97a7)) (q (w 0x22542f688cc8837 0x2f5e2f7881497ab 0x17bc43f4bd990ae 0x17bc4574bdb9032) (w 0x17bc4664bdd903e 0x110c5184bdf9052 0x110c5c4851c9463 0x2f861b587869713))) (q (q (w 0x206a5f1c0870f4d 0x20925f2c5ed0bde 0x2f965f288910be2 0x1e025f3c9b70b65) (w 0x2fa641987a50262 0x210c3da81310f21 0x2fb6281851897d7 0x22225f7c0e9134d)) (q (w 0x10ca5f8c81d0be2 0xa744254bf38886 0x163c2728ab697eb 0xd4255bc3490836) (w 0x2f2620d858b1792 0x2fde42580870f41 0x174c2e88ab71791 0x16445b988e0956f)))) (q (q (q (w 0x110c2c7858b07c6 0x8bc30e866e96e7 0x5400886e897f3 0x443e24bfb918a) (w 0xa225fec83d002a 0x5400881b7036a 0x30063d7801497ff 0x1af2601c7af0021)) (q (w 0x2baa600cc031802 0x2bae146828900c2 0x2baa5fec01717f9 0x5c5ff4c039736) (w 0x300e601835097ff 0x1ebc5ff8c05846a 0x1ebc00b8c00980f 0x302600b87c89803))) (q (q (w 0x215411a82410022 0x4400a8c089817 0x3f418b4c0990aa 0xfa44274c0d83d6) (w 0x304606484ee981f 0x158a609cb4b0771 0x14ac2ae4c158a56 0x3066177834c982f)) (q (w 0x306e109820d0511 0x11a260ec3a30ac5 0x8e44ec4c1f8902 0x27b41a84c218522) (w 0xb9c60c4c23846a 0x13dc27c87949833 0x12b42fe85d0984b 0x188437f81d4984f))))) (q (q (q (q (w 0x30ae1f484309853 0x2ec2616c3e90865 0x28942004c2f88c6 0x2b743704c3189de) (w 0xc5a56ec4d90746 0x140c4544c3383d6 0x27ea612cc250f0a 0x2241464c3580ca)) (q (w 0x90c5c34c378482 0x2b262ec8ac8970f 0xe661cc853f154d 0x15f24ddcc251375) (w 0x31c2ea4c398a42 0x164c3d94c3b971a 0x12b45468106987b 0x2f2c0f7828e987f))) (q (q (w 0x7860f08b2e9883 0x310e04580890d79 0xa3a622c08b050d 0x1ee2623c031006e) (w 0x9946004c4989ee 0x7240e78c069897 0x13b2603c26f04d6 0x313e1fd8c4d8292)) (q (w 0x13dc28187a90ee2 0x1ac2c44c5189e2 0x110c28d4c538b16 0xa3c031824c98ab) (w 0x3166022812298af 0x137262dc06902a1 0x52c2754c5d87d2 0x2c7c00783ba98bf)))) (q (q (q (w 0x13419f4c6188da 0x8a447b868b04f6 0x3196114857c98c7 0x270a633c5ed0f4d) (w 0x13dc3d44c698326 0xf741e888f298d7 0xb3c009864898db 0x295c60081e703c6)) (q (w 0x14ac2e885d70bc6 0x31be2b8855c8c93 0x9c413781830ee1 0x1ee42c885a91516) (w 0xee400784689517 0xedc23186bc98e3 0xe841fa8c7098e7 0x11941fd86bc98e3))) (q (q (w 0xa745b94b5d96ba 0x26a5b9c7ab0f42 0x2b9a63ac2790526 0x17841ca83b516ba) (w 0x2ca42b88c4a95cf 0xe846388aa70836 0x14ac3d78c7315ce 0x1922573c5e30bc2)) (q (w 0x30042b8855d0076 0x19262958b2904ca 0xec0f18a570491 0x14ac60085710aba) (w 0xec16586bc9897 0x1b32638c55d16f2 0x60c47087710e66 0x1af406280bb0f56))))))) (q (q (q (q (q (q (w 0x2ee15587a50746 0x3c01c8315059d 0x31c42ab85fb0176 0x98411e82390f3e) (w 0x1ea43da8c4b0392 0xf8c1fa8419083a 0x1ebc1d0841b0c92 0x14ac2eb85e30bc2)) (q (w 0x19262f8879c8177 0xed43d386bd0596 0x2b9c2eb80bb0762 0x192205dc7b90a56) (w 0x192629585d3057e 0xb3c399c6010629 0x2a9c2e885d30192 0x8f455b4ae78a56))) (q (q (w 0x15c43248c0115ce 0xed401d8039154e 0x31cc06487a70d7a 0x14ac05d85d10ba6) (w 0xa345b9879a8177 0x9ac4f387a50746 0x2ec11f87b50b16 0x1a45e446498a56)) (q (w 0x1e7a573c58f156f 0x31441108a571506 0x1eac3d085910836 0xaac3248c530b52) (w 0x2ec00687b90a56 0x82c107809a8c93 0x17460089bf14af 0xec45ae49bf84ca)))) (q (q (q (w 0x1ebc2c7841b0742 0x1fac2eb80bb001a 0x26fa541c52b0c92 0x15740358b2913ce) (w 0x2a0c11f8c010ae2 0x19242e985e30176 0x295460040bb8a56 0x34122823f03e6)) (q (w 0x23cc29585630422 0x7bc35e46498176 0x17442e982490192 0x30044dfc5e3172e) (w 0x14ac2b1821104ca 0x2a0e32480bb11e6 0x14ac2b181cf137d 0x7ca4dfc6490176))) (q (q (w 0x11a400785fb0622 0x300411c84830b9a 0x2aa44798211137e 0x192429580bb0ac6) (w 0x1c6e38d86bc8bf7 0x25b43724b5d8192 0x2f2c01684d918ea 0x118c3d586bd1892)) (q (w 0x105c1fa87a90bf6 0x174c3f5856f0742 0x75c3d7844b16ba 0x2ca41f186490442) (w 0x8e43cd82631506 0x8444df8c01047a 0x2ec479852b0ac6 0x3c16581f2805b))))) (q (q (q (q (w 0x175a0f9c5630e36 0x8e411e81f3005a 0x84432489bf1802 0x2ec479852b0ac6) (w 0x7b460382ce805b 0x20244b545fb839e 0x2ec479856f0742 0x1ebc295802d0836)) (q (w 0x7cc0348a8a8c93 0x1ea432482c90f3e 0x17442fd845b090a 0xe842f087e70fd6) (w 0x1ebc2d481cf0ade 0x162c05d856311e6 0xb42c783e30836 0x15bc1d041f38a56))) (q (q (w 0x3242e885e10bf7 0x106c05d88f30f5e 0x7ce0f9852b005a 0x106c0f987eb0bf5) (w 0x14ac05d88f3005a 0x1a40ad402d8f5e 0xc3c0458bac8177 0xb4a0f9c28f062a)) (q (w 0xfa446b45fb8192 0x1d7c25c88748c93 0x1e6e08186bc8e37 0x26fe25583d314f5) (w 0x2a0e3b684b91169 0xb4a545c0630511 0x2d7618a830f0182 0xa3a493c245124d)))) (q (q (q (w 0xb43db4a8b9516 0xa3a603c7b116e7 0x126a108c2170422 0x9045d6449b832a) (w 0x26ea624c34f06a2 0x772625c4f109d6 0x1c143308657000e 0x14dc0ff856d0e06)) (q (w 0x314656787f4800f 0x1ea5c9cb931051 0x8842c64c7180be 0x31d606d812898e7) (w 0x20a463bc4430a39 0x2e260438b8898f3 0x15d255fc4a5157d 0xdbc06b45758a7e))) (q (q (w 0x1cee00b873a81af 0x1b3a619c1051865 0x14ec39646cf8712 0x2fe60d78bf88e5b) (w 0x2bda2c1c1a50b05 0xb3461d4af78a72 0x2ef60098bbc9877 0x2c325fec83d17f9)) (q (w 0x7ac5bd4b0d8062 0x34007815098f7 0x23cc2958aa498fb 0xec2ab8b90954b) (w 0x222c5bb88989723 0x112c5d84c7f8f06 0x320e17483109903 0x27e2642c3bb095d)))))) (q (q (q (q (q (w 0x712643c6ed12ee 0xafc1658c09046e 0x322e2c9857c9913 0x14ba646c06715d5) (w 0x1ac1244c8f8b9e 0x15b2124c58b0b12 0xafc2934b37966e 0x162c20d85a89923)) (q (w 0x325600b8bc09927 0x13ba609cc130ac5 0x137a64bc5270b9e 0xfa42c04c9987d2) (w 0x327605f81529937 0x11a64fc0bf020d 0x2fc1a743df87be 0x1cfe39f834e9943))) (q (q (w 0x2d92651c1010621 0x6ea652c3a50416 0x14f40088015002e 0x32a615d873a994f) (w 0x54655c0170369 0x32be24185e4995b 0xbd2658c2531605 0xd3a659c4850906)) (q (w 0x209a608c14d1822 0x32d62c88593130a 0x2a3265bc45f0ba1 0x321c62a4cb988be) (w 0x187a65dc503190f 0x52c2764cbd81ce 0x33064db85b6997f 0x27f2661c3fb14e5)))) (q (q (q (w 0x32a2385c9f90e16 0x33161aa835106e2 0x331e1b782bb0695 0xd32664c08b0521) (w 0x271c54f4ccb8592 0xdc18849c79952 0xc42666c2c916ca 0x333e01b81e51952)) (q (w 0x1af2668c6d50d61 0x334e01880bf00c2 0x12b425883d11405 0x3356152828c9407) (w 0x15823cdcc330f35 0x33662968cd7876e 0x336e01980310629 0x179266ec0890521))) (q (q (w 0x27b266fc2c90576 0xa42670c35500c2 0x51c6634ce383d6 0x3386670834c998f) (w 0x162a672c089133d 0xc3a673cc9304d6 0x40c1884ce98576 0x33b60f6830e99d7)) (q (w 0xc4418a81e71951 0x136c564860e99df 0x33c60a68aea9593 0x1e74679c5ef0f61) (w 0x1edc01687b299eb 0x306460d8ca699ef 0xca41968ca699f3 0x19c03589fa99f7))))) (q (q (q (q (w 0x33fe24f818e99fb 0x6da5cdc2351735 0x1f42680c0170022 0x21f400b80150022) (w 0x341615e830e9a07 0x246c683c1310f09 0xfa444d4d09831a 0x4fc6834d0b90f2)) (q (w 0x28be1f48a2e9a0f 0x233a686c2210511 0x3a43b04d0f8bde 0x443ee4d1181ea) (w 0x1dea689c015002e 0x3ac41a4d158266 0x206a68bc7590f3e 0x3446688875701d6))) (q (q (w 0x34664138c2d1031 0x9ea689c8ad1a25 0x44360497d92fa 0x346e45d8015002e) (w 0x10ca5fdc01717f5 0x15fa4a2c27b128a 0x280c2754d1d87c6 0x258268fc45f144a)) (q (w 0x25821eec3d307ba 0x26fa1ebc3cf07ae 0x1fdc3f389610aa6 0x28944fd83dd0742) (w 0x23f21eec45f09d6 0x10da690cc55010e 0x323c1aa4d23810e 0x29cc0a782470b1e)))) (q (q (q (w 0xd542c38a28991f 0x34960a6880b08ca 0x21e2693c5f914a5 0x9e2694c7ab010e) (w 0x28044854d2b8442 0xe02696c45f161a 0x66c1bf4d2f853a 0x339c5ce4d31863e)) (q (w 0x18842ce860c973b 0x6cc2e986ff0bb2 0x14c1184d338a42 0xc4269ac33b067a) (w 0x2f4a69bc2cb17a6 0x10a42d44bd3975a 0x152c0ff856c8853 0xcc419481069a73))) (q (q (w 0x26b269dc013001a 0x21c33e4d3d810e 0x34fe36f8b088cfb 0x5fc0bd80790a15) (w 0x17ac2f888969a83 0x35162c98c649a87 0x27404c82150551 0xaa616485d4842b)) (q (w 0x3246a3c0c10959 0x352e4aa84dc9a93 0x3536138826b0139 0x21d26a7ca6310e9) (w 0x354e2da8d518886 0x1e9a6aacd511129 0x35664458d57833e 0x13fc3574d5b909a)))))))) (q (q (q (q (q (q (q (w 0x357e6ab83809abb 0xd9c53b4d618d46 0x90c6738c0294ef 0x358e1ab835f106a) (w 0x8f449d89b1138d 0x26d4447858b18a6 0x271e6aa85b69363 0x300a5afc44516bd)) (q (w 0x162c6498ce704de 0x88468e4d558486 0x359636a872e9a3b 0x2aa26b3cd570705) (w 0x188c6b34d6992f6 0xb342264d6b8b66 0x222c2a389c69adb 0x35be34f89b7112a))) (q (q (w 0x2a4a6b8c04f0465 0x35d644c8d739aae 0x2aa4649806b191d 0xe945b2890f0392) (w 0x1d142344d779452 0x294c5148d770bc2 0x35542f789b31036 0x359c18c8d75106a)) (q (w 0x222c2a285211ade 0x21d26b7c893109a 0x183427b85ad00a2 0x34d416d860f1aeb) (w 0x1bfc35986710daa 0x151c2a68b5f0dfa 0x179c4bb89b70366 0x1a6c34f868b131e)))) (q (q (q (w 0x222c3e9888d0d32 0x355441a8d63053e 0x22546b7829d0ffe 0x22642908893109a) (w 0x2d7c6ba8aee9aef 0x1a2c4db86c90e82 0xb5c1708d350d1e 0x1bfc35986710daa)) (q (w 0x151c2a681b30dfa 0x20d46bb837f0bce 0x1ffc6b18d551aae 0x224c6b7829d053e) (w 0x222c29087d3111a 0x6ce44a8899109a 0xd7c549851513f1 0x1c744fe87410d32))) (q (q (w 0x1a3e6a889fc8a2b 0x28a44878d6916c9 0x2a4c1ab88350592 0x359c18c8d570702) (w 0x206c2d987290d46 0x222c29085ef0a8e 0x225444c8593109a 0x1ace0d98523112e)) (q (w 0x35a628084ff0d61 0x1a7c4db80d910e9 0xb846b285de9adf 0x25dc28d860d09fe) (w 0x16c4393871f127e 0x1f4c446837f1aa2 0x1c9e6b78d570b26 0x243c5b282411551))))) (q (q (q (q (w 0x20d46018a291a4e 0x206c393835706be 0xa743ff85ef0a8e 0x148c44b86b30526) (w 0x213444585210366 0x324a0d9c8951132 0xcec291c24f0442 0xfec2c746b39a6a)) (q (w 0x9e46b8827c9acb 0x35762808d5c9ae3 0x162a629c59118a5 0x16446bac6890472) (w 0x34cc30681f91aef 0x174c15685d90bc6 0xaac2e288970cb6 0x1f4c44688950d66))) (q (q (w 0x19c435488930a42 0x1a2c0d985250dfe 0x1ffc34d89770d32 0xa3c01a8c128d67) (w 0x278c19d4d338ac6 0x1a2c29085c50b76 0x171634d89770d32 0xb3c11081cf1925)) (q (w 0x174415580c90676 0x34ac2c549e38ba6 0x18342ae859103ae 0xbdc4f185d90bea) (w 0x1acc2e288970cb6 0x1a6c47b868b12ee 0x224c44885210d32 0x20d40d985250d52)))) (q (q (q (w 0x222c41a835f1ae6 0x75c63786888b8b 0x16742c58d71047a 0x224c44885210b22) (w 0x6cc29286ff0ce2 0x35726b9c895066e 0x24ea6bcc5b5088e 0x206c3b089b50d8a)) (q (w 0x18845ab831d0646 0xd9c1b583690f06 0x359c18c838106ae 0x26d66ab87d3111a) (w 0x35c419482bb1561 0x206c306859d1ae6 0x1bfc33885eb0b76 0x225419b81b30a4a))) (q (q (w 0x14844498d550ffe 0x35cc6bc86109563 0x1ffc5588897172e 0x223443188951aaa) (w 0x149437e88930a42 0x18046744ab18366 0x35ac2ae881b1ae6 0x7f40ff81d703b2)) (q (w 0xda43ff86211ae2 0x2ac444a8d5506ce 0x1a7c47b8977136e 0xcdc4da86990d36) (w 0x1f4c446888b0b8a 0x19c444988910a42 0x7660d985250dfe 0x22546aa829d0ffd)))))) (q (q (q (q (q (w 0x1acc14e88948b8b 0x2d72359c1d906be 0x196c0f68ab18b72 0xdfc18c831b1036) (w 0x1b543ff82d51aae 0x22344458895053a 0x1acc674c8910fa6 0x7642e2883506be)) (q (w 0x224c29286ff0d52 0x24ea0ecc1b30a42 0x2efc0f68c471516 0x111c1038b368a4b) (w 0x22346b389fd0b66 0x21d22e2c5930fa6 0x7c0ee46b398aa 0xd3a00fc27904f6))) (q (q (w 0x1a9a6b9c1430582 0x140427f85bb088e 0x26dc4fc860d13fa 0xe0434d869f12ee) (w 0x6cc44688631aae 0x1a9a6bcc1d90b26 0x140427f85bb0792 0x16bc4fc860d0a3a)) (q (w 0x1a846b78977127e 0x6cc44688630d36 0xb8461446a78b26 0xf2428e4c298b76) (w 0x33a26b7c4470b62 0x13fc6b78d690cae 0x26dc49f86b30a02 0x30a430687470e92)))) (q (q (q (w 0xa7c15086a706fe 0x218c4458d571af2 0x164c0d987d3111a 0x20d41af81d9112a) (w 0x1a7c4db868e99d3 0x294c40d468f9116 0x16ec6148897063a 0x14843e9888d0bb2)) (q (w 0x34741a84c298366 0x13dc444814b09da 0x25dc614860b09e2 0x171438e871f1382) (w 0xda43c1868f1ace 0x35e41ab836706d6 0x1a3e2c981b31116 0x1c7e67481d9112a))) (q (q (w 0x3574383856d1a9d 0x26dc49f86b31ade 0x30a430687470e92 0x223443186a706fe) (w 0xa8414f81d90b26 0x33a438f888b1aae 0xc3a353c8950366 0x7b4614cca90c02)) (q (w 0x17ac40d87430dce 0x1b5411a86ff03aa 0x1a9c1ab83671806 0x223c446871f0526) (w 0x6cc44885210fa6 0x7620d9cce9112a 0x1ffc14e8ce90d1e 0x6ce44c88950366))))) (q (q (q (q (w 0x15945d68c530b65 0x157418a830f0072 0x2f8c43a41d98ac6 0x9e42918d708d1f) (w 0x1a9e5f988748a47 0x7620d9c1b31099 0x76637381ed0c02 0x178c18781df0d11)) (q (w 0xcec15585d30bf2 0x1a9a38fc2210472 0xa342c7807d07c6 0x22444d9871f19ce) (w 0x1a2c4c789b703b2 0x20d41c086990d3e 0x355c44c8d551ac6 0xe460941d99116))) (q (q (w 0x1b9c0f687330ac6 0x13fc22189da8d4f 0x15c4edc4f70a02 0x15f44fc89fd14b2) (w 0x27044bb89b71476 0x2a4c28a869b0d3e 0x33825f1c59306be 0x2aa43448c538482)) (q (w 0x349c187831103be 0x26cc5cb8a290592 0x1a9c4488be3106a 0x22646ab81d91126) (w 0x6cc44688631116 0x78c6ba41d9909a 0x178c306855d0b22 0x22444f185d90bea)))) (q (q (q (w 0x1a2c4bb85ef1a86 0x20d41c086990d36 0x226440d8d551ac6 0x276a353c88b1aae) (w 0x276e4fc89fd1ade 0x25dc4db893f00ae 0x1a7c3508a3b0afa 0x145454989c10d36)) (q (w 0x6cc446886306be 0x145644c85931116 0x25dc4db893f13b5 0xe0434d869f0d42) (w 0x7bc2ae49db8b26 0x51c6b589230aca 0xd346588783063a 0xd5c1b3836b06a2))) (q (q (w 0x15f402b822113b6 0x1f4c44688631476 0x164c6ab82730366 0x2cda5f1cd43106a) (w 0x16cc18e831b06d2 0x1c746b383811ade 0x1c444e086a3127e 0x22342a28be30e26)) (q (w 0x2f8e2c98d570fa6 0x14545f185ef1121 0x22646ab86a71126 0x24ea353c81b1116) (w 0x1a9a5f1c34f0286 0x275a0ecc84d03b2 0x2242347c35f0d1e 0x75c2b2854b0aba))))))) (q (q (q (q (q (q (w 0x26dc13c89c70d4f 0x88434c869f11ee 0x26ca4e3c5910b16 0x9e400f81d716ca) (w 0x2bda658c2f711ee 0x1bac28c84bd0976 0xc8c30d86611962 0xd9c30489b10ec2)) (q (w 0x271c6b383810632 0x162c110868f106a 0x223443185910b3a 0x222c6ab87ff0fa6) (w 0x1a7c4db8d528d1f 0x52c52788888ec3 0x163c5e483e30256 0x198465849b19116))) (q (q (w 0x88413c81fd0c36 0x223447b89511362 0x146257bc3190fa6 0x3574357860b08ee) (w 0x16d410384450386 0x1c743a08d6f0b66 0x20d43c18af70dd6 0x2a4c1b3836b06d2)) (q (w 0x1a3c3b08d670702 0x2234431888b1aae 0x76442687ff0fa6 0x1d8634c8d5e8d1f) (w 0x9e417d89c71acd 0x222c2c8858b0442 0x34ac64949c791ee 0x2de42ae81c903ae)))) (q (q (q (w 0x16cc6b0872895ef 0x23dc4e38af70aca 0x17bc448888b0ffe 0x1bc0bd49c79036) (w 0x222c4e3876099c3 0x15c411e86888ec3 0x23dc4a88af71362 0x50c1a749c78ffe)) (q (w 0xec4918be295ef 0x1a242b8855b0aba 0x19d44ca89b1047a 0xbec30d86690a46) (w 0x271c34c8d67063a 0x17bc6a18891172e 0xda441a878316ae 0xd5c1b3835f06d6))) (q (q (w 0x1f4c446888b0ec2 0x1a3c40d88930ffe 0x148e0ec884d1126 0x52c44483e910e9) (w 0xd5c1b583510f06 0x15c110868f93b6 0x22344318a3b0afa 0x145441a85930366)) (q (w 0x332a3b0c88b1aae 0x2cdc13c89b30442 0xd5c1b383690d4e 0xe042d98d6f040e) (w 0x25b449f871d1ace 0x1c4c38889c10d46 0x355c28a88350ec2 0x164c3e9888d1116))))) (q (q (q (q (w 0x148c0ec87ff109a 0x1a3e6ab868e8d4f 0x15f402b88350442 0x22344318a3b1a8a) (w 0xe023b0c5930366 0xc6c6ab85c506d2 0x2704351871d1ace 0x17bc44587610e26)) (q (w 0x213429186a71036 0x7a0ecc1d90ffe 0x226200fc61b0cc2 0x38c0c541d983b2) (w 0x33c07181108a47 0xad41038209062e 0x15b425f82ab055e 0x1c1c31986d91a6a))) (q (q (w 0x35746b486570cde 0x16741e4850309fe 0x16d428e851b0b36 0x1a7431d835f1572) (w 0x1a8449f869f136e 0x15c461440cf9526 0xe8c4c2899d04d6 0x1f45f9843507c6)) (q (w 0x90c485828910ea 0x355c6a880cf106a 0x26cc29781ed1116 0x223c4468863112e) (w 0x1ffc449898f0d16 0x44611c8cfa819f 0x82627f8b7110e9 0x146c2b385490b36)))) (q (q (q (w 0x218c5638ab90b6a 0x26dc44882af911a 0x2a4c350893f0d3e 0x224c295888b1aae) (w 0x8222e2c88b1aa2 0x159c2a4859b09ee 0x218c2db85b50a36 0x26dc49f8d51111a)) (q (w 0xe04104c69f0d42 0x20d41218ccb06ae 0x22444458d570b8a 0x224c4c780cf0a56) (w 0x14ac44840cf8ffe 0x21d22e2c5ef1a86 0x1a9411383f3161e 0x1aac3ea82790d7e))) (q (q (w 0x166c1e484ff000e 0x2ae42da851d0a36 0x23dc4468863158e 0x24fc34f89b7131e) (w 0x222c6ab8a930d42 0x26cc40d80cf1aa2 0x89e44985c51116 0x3574003866f1ae1)) (q (w 0x166c2ce83c909fe 0x16dc2da851d0a36 0x1a7c35089b7127e 0x21d41df80508c67) (w 0x146c27b85011ad2 0x1b0c44688630a3a 0x77400082328d3b 0x19b43308d711962)))))) (q (q (q (w 0x16dc103862f0c36 0xc6434e86f1136e 0xe041c1836706d2 0x22344318633136a) (w 0x224c4c788f70fa6 0x20d44458d571036 0x14bc44582271aa2 0x171440d80cf1366)) (q (w 0x263c15740cf9126 0x1a8449f869f136e 0x355c4488d511526 0x224c067852b1116) (w 0x333465081ba844f 0xd5c18c897b121e 0x82416483810706 0x222c6ab8227106a))) (q (q (w 0x263c067852b1122 0x226444985c51036 0x1c8a067c1d9109a 0x356428a41d988ca) (w 0x1a3c4454209906a 0x164c2be822100ae 0x6cc44688631476 0x270406782091132)) (q (w 0x182428d4057909a 0x355c1c08d510b6a 0x1a6442688991116 0x15e02b871d0dd6) (w 0x2a2c147808b1275 0x19f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,31738066279019207557824551),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,1053922586415644778),(15,411078048925814595148352666896638757109794),(19,127242025229758921382625287),(20,1425454),(22,133606435250206),(30,240188176272918691969226989599),(40,827043686533867342118183862342),(43,117655328178224),(88,30510117960608411251356660745974163549692723544070),(90,127242468005662085500534803),(92,8117414157133615882380),(93,981896331680506002),(103,7895999193300513996886),(106,64383048328715367900954771),(107,8117409665079062012051),(108,111225787599529900205940815),(112,121508719665298),(134,842273746773524627),(136,8670992133476010287275),(170,119859250954395),(171,3383607),(195,8966135552647921811606),(217,14362107990),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(234,194621209362531),(236,1094495670428459155),(237,10846928735012546469894),(238,10847144912192706764806),(240,96768768680071),(249,6789226074625692450954),(250,1035923583082487942),(251,1035927981128999046),(264,128104850071694),(266,7674629255567074508940),(278,145657469730894100294040714567449183404038),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(292,8707921672960638042284),(293,1053937981860438154),(294,1053944578930204810),(299,212523165492200682788326650029407069528578917757329434),(337,277328793864097632646026559522),(340,1099011913835569335),(347,11289920813158069854226),(348,11289920815357093109778),(359,837769598330101906),(360,1089971177462849682),(361,1089973376486105234),(367,819708462857895969),(370,63140865383266934065693321275441217602),(386,133604757168309),(390,828762947891413043),(393,9003105606939157643476),(402,247605237042488134778759692312),(412,109411771653769707727052827),(457,14794739153262386675778),(460,127008962789590),(466,73450729886136926427529384),(468,309514329630174497402702397472),(469,16617114724944771795730637837180223498),(471,12027736550504451858438),(473,972895730502123655),(481,1094503917571203273),(486,37783211921949166198521888),(491,1094495120404390089),(494,8966167083895043580058),(495,1049431082355728518),(501,8966176069101918019757),(503,7343049349592778218679346689310730),(504,12175328513094859710474),(505,12175328519691929477130),(525,129207784546474),(532,15906209933),(550,1094498968963268755),(553,12470512451469814947858),(567,134706416484541),(572,37782510927659966457446429),(584,73752592532275843088703636),(589,10551785325185745502233),(609,1044962122311065769),(619,8377170021389043374715695199281226),(642,2028478672963555933725056765018140),(646,14832844956),(647,3023201),(655,2535581007247682056356713288040480),(657,1288112508703596570),(658,571992982470421144289934458966),(659,16242262243),(660,118211795427475),(662,15705358563),(663,16242229475),(664,11806479192865622130720),(693,12802603372845937917984),(694,1621353597059530792),(698,128108541313191),(705,4612122915974116933661),(706,819738705199775883),(719,14610325769466728251436),(720,2515288693821595292415957181939756),(722,15906717900),(723,15906717868),(724,15906472108),(725,7969822195093433688214),(738,1058470721363820599),(751,1675403390463148084),(754,134706416484532),(761,1751962934055714870),(765,1089987120784113843),(777,14351864145614343323654),(778,1860046026913366058),(779,14499438098204019736582),(780,7160225445169943149278860122120266),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,3023169),(786,3514655),(787,3547451),(788,309519165923766794971811274812),(789,14499591230488700059682),(790,3318025),(791,14647165183078376472610),(792,118211594469399),(794,3186967),(797,3449113),(798,3547417),(799,3318043),(801,3416349),(802,3514653),(803,3547421),(804,1053910488633172043),(808,8412701696994047139994),(809,1950141653927059470),(810,14794739135668052885538),(811,14499591248083033849922),(812,1801502529956790326),(813,1765473732937826358),(814,1837531326975754294),(815,133606032556210),(816,3186983),(819,3350823),(820,3186987),(821,3219755),(824,3350827),(825,1860013037537509390),(827,3481903),(829,34155991687194967395319822),(830,86441553765684210439544854),(831,282280554095039643588122443794),(833,11326598117525976858630),(834,1414228693312036890),(835,3547447),(836,963869287847886934),(837,3383611),(838,3416379),(841,3121467),(842,3350845),(843,80273610948675),(849,3547457),(850,3187015),(852,3219811),(853,14647165200672710262850),(854,3219787),(855,14942313105852063088706),(856,15052993570294320398402),(857,106393367841511005443768352),(860,80273610948709),(861,3187019),(862,80273610948638),(864,1035908187906162790),(866,1040432681274515591),(868,3481935),(869,3514703),(871,282280555275775397087943393298),(874,123616834470152191827386402),(878,2842945),(879,2842911),(881,3514715),(883,1044962122311065775),(884,1089951383434608754),(887,8412701700842472407194),(889,11584965138294637936671),(890,80273610948720),(892,950360688727310483),(893,702641815480746012),(896,3383655),(901,37783101309053563100954672),(902,2973999),(903,32342381650910976496230442),(906,1558361475721682970),(907,2271899778577775247328590166507581),(909,963853889651286094),(911,427435032919996547369821147523202693955643),(913,990912328639144083),(914,69823878608786598065922194),(915,291302477584231965642934744574133545697329),(918,35365286459720864111280180),(920,2842959),(921,128105386918038),(922,837771247530205330),(923,1418702609883955260),(924,1035923583082487945),(925,1026919683100868776),(926,11806208973589243494429),(927,70729097265498520043225259),(929,127008761110697),(930,1035943925054292115),(934,133604757135541),(937,684627416971264024),(938,10551929453568162258958),(954,8633918497494601515146),(955,1094478076094898330),(972,1053958323832209555),(973,64986515114354246910296094),(989,282280554205729115229634494482),(990,1504311682318065678),(992,819735405792378934),(994,837749804301860922),(996,80273610948672),(998,34156139261156903793066016),(1000,80273610948686),(1002,14315123807345938333762),(1004,981864992377716826),(1006,80273610948704),(1007,1562766664964194318),(1009,101167351906343),(1011,133605831188693),(1013,133605831123122),(1015,1508723469435748366),(1017,98967590600828),(1019,1026942225639629000),(1025,289712427268365146958739079202),(1026,8966176086144348250251),(1027,1094493471136735379),(1028,133605831139541),(1029,1094495119531794579),(1030,1094493471136465043),(1032,851282596369686674),(1135,13429788191944845393964),(1136,12322934001327489499206),(1137,125359158403281),(1138,3383583),(1139,2629919),(1140,1445673074652561430),(1141,66499000473371151367766155),(1142,10551947470165694996502),(1143,1292568830941724704),(1144,837722313356206107),(1145,1094503917638443206),(1146,1026940026482163865),(1147,3383599),(1148,12986944725439260139551),(1149,1589788262728417294),(1150,1589788262728384526),(1151,1445681871819456550),(1152,100615380738099),(1153,3023183),(1154,584376615431939793531317059724),(1155,1094475876802961555),(1156,3547423),(1157,1058448728514674830),(1158,103366643630123),(1159,1094477526137757846),(1160,309519165923712734181814820878),(1161,11806425149669892284448),(1162,2482463),(1163,702623118883528763),(1164,101167351095319),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1167,11142315338119512449038),(1168,1044962120431952007),(1169,1094477525801844870),(1170,11806479192865622130736),(1171,1062978716488294539),(1172,1364608281359892494),(1173,10551974489564368805902),(1174,23879015370781403396653070),(1175,2629947),(1176,1445688469694595114),(1177,309514328670813196232205615135),(1178,19647258394216945615552526),(1179,3121505),(1180,1715924790516776992),(1181,963850593868234838),(1182,2332724719933924086383570313297926),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,24181431311148993462222862),(1187,1364634672860545038),(1188,3121439),(1189,1292586425543950368),(1190,3121473),(1191,70428452361209932601024662),(1192,3383643),(1193,2892123),(1194,1562782060006162458),(1195,2580767),(1196,707150362641645626),(1197,3121499),(1198,80273610948732),(1199,2028448957264014187371642338213922),(1200,1094495120471548102),(1201,1445681871819423758),(1202,3023135),(1203,1035929630799093894),(1204,14362787904),(1205,14362787870),(1206,3547439),(1207,792729753295634571),(1208,12214829143),(1209,1040432131183337622),(1210,2892119),(1211,3416445),(1212,16309330098),(1213,103366643826827),(1214,1589797059895312398),(1215,1589806406616612896),(1216,986407080079573139),(1217,824241204979908742),(1218,1062978718233223343),(1219,16242098240),(1220,1094504467595583658),(1221,19647258394225192422604814),(1222,1040432131049119886),(1223,3383631),(1224,2892111),(1225,1589814654229069838),(1226,3416411),(1227,1094503917571162290),(1228,2744607),(1229,24181431293125797785813006),(1230,1044962120432017583),(1231,1040432130981970062),(1232,85766269542459),(1233,8929061886975671803965),(1234,1094477525197996179),(1235,19647110820264355939139598),(1236,981870487116439579),(1237,16309330130),(1238,14508844000472858901004302),(1239,972895731307430035),(1241,16242098279),(1243,3481969),(1244,2974049),(1245,14631010397),(1246,129206173802669),(1247,1049465171511795922),(1248,3383659),(1249,792727553399939208),(1250,2974017),(1252,1026942225236975816),(1253,3121515),(1254,102816753819802),(1255,19647258443769736931311642),(1256,2028448957264014187361744988487686),(1257,2028404384168011861222355525255174),(1258,2170465435547780508135207559380998),(1259,19647258394225192691040270),(1260,8633913992245169733770),(1261,1393950400318465135298120220238428231199621130),(1262,121510196510876),(1263,19647258443765338347929626),(1264,129207784136843),(1265,6369280803736710307912736110510139),(1266,1711498158918238268),(1267,129207784038539),(1268,96218408665131),(1269,3481963),(1270,103915594293390),(1271,11585073225236054728730),(1272,13355929156954310008879),(1273,3416427),(1274,96218610188430),(1275,7416487435123968778406),(1276,14020088508102268911676),(1277,1094495120404332698),(1278,13577366650333239574576),(1279,702630265642000443),(1280,118211594215559),(1281,8412710711340798935190),(1282,1661881594719895584),(1283,34156139261147557071765518),(1284,69519986937908557633470598),(1285,8486326530506415587462),(1286,16616688732438838669006218255830958086),(1287,1094477526070509718),(1288,1094477526070542490),(1289,1094495670428213395),(1290,119311374540934),(1291,29319845722916825407553568),(1292,1094495120471548054),(1293,8296213655892576140887563882840074),(1294,1094498968963555482),(1295,995408229403050120),(1296,29319845722898681519357974),(1297,12765561280205473407007),(1298,120410617782426),(1299,10551929440923711389721),(1300,1094498968359362743),(1301,124807925784691),(1302,828762948898046099),(1303,264946977058585753522872246294),(1304,34156139369260888915304480),(1305,1099011915513651410),(1306,1292566082363932698),(1307,1053963273782313164),(1308,11806479192865420607517),(1309,13356005721448725102666),(1310,7674741838960152133772),(1311,12986944727638752886807),(1312,104576031414278396255133725),(1313,134702725243050),(1314,1292586425275514912),(1315,29319698112917294823981070),(1316,10551803340134145040406),(1317,68916704768357243251392650),(1318,62871522110316105037971596),(1319,12765709902292852490266),(1320,29319845736440270149648410),(1321,1099011914909311159),(1322,133605830877365),(1323,936841642433953932),(1324,13577312604388663763017),(1325,13355924648406880313355),(1326,1589814654229102662),(1327,29319698112943136233275424),(1328,29319698112917294823981078),(1329,13577312604388730871887),(1330,133604757119154),(1331,1089990971155439762),(1332,7453250304037310546059),(1333,8966176068551893532811),(1334,1873550777474809888),(1335,1589832797848731696),(1336,1035925232752582790),(1337,986403780672577675),(1338,133605831123154),(1339,123617277192009961460531234),(1340,7527172398765525008520),(1341,1035946675981140168),(1342,9039999095634050605222),(1343,309517654212968340240143351840),(1344,309517654397557380915957006361),(1345,1089954680358510679),(1346,8965964399367460831366),(1347,10551929453568162258970),(1348,1589788262728417302),(1349,96768768655499),(1350,118761685926023),(1351,8929070911221921120426),(1352,101167352037427),(1353,11806479192865622065184),(1354,134706416558269),(1355,29319698112943135964528654),(1356,1035937878814163127),(1357,1562802403186180128),(1358,13577312604388260962352),(1359,8486331036855090659496),(1360,240188176272891670370858786847),(1361,1630397080600928354),(1362,8966176093294126874824),(1363,1044962122311319752),(1364,116009685147786),(1365,68613440138143526198296711),(1366,129758144053323),(1367,1062978719844090060),(1368,6863017558368784269427),(1369,96718234826095207838384153),(1370,101167352135815),(1371,8670987639772255961227),(1372,309519165813032273038830600224),(1373,104576695564619044209549341),(1374,1914091971287842864),(1375,119861331779735),(1376,819708464737247286),(1377,532377691032703401500782886926),(1378,1058448728716075162),(1379,309514329630138468605683433504),(1380,7708172377343631389729685710012442),(1381,1094503917571096746),(1382,14020088505352482938909),(1383,819684822149750799),(1384,1040449725516660871),(1385,1878069771875614780),(1386,827009236169938983353821290570),(1387,14020088496554242351149),(1388,123615100291544634567647238),(1389,27808651527870649867649046),(1390,60147454136610015368790030),(1391,1292568831210225696),(1392,34156139369251542462447686),(1393,11806479192865420779552),(1394,129207784677578),(1395,1058470169796755595),(1396,118761685827607),(1397,792729753094414482),(1398,259998239548057189669654773800),(1399,114859759342597481028821024),(1400,117269494144196338226946082),(1401,71032915212461105579409543),(1402,122407096840658888262115334),(1403,846779546229514387),(1404,1878069771875745852),(1405,13577366650333239771216),(1406,1288114707726852118),(1407,11806208973589042167833),(1408,120960976511003),(1409,2028384577127457100133599765872650),(1410,122105197422654854925770786),(1411,34155991687204313848217632),(1412,12765709898993713274909),(1413,544757697290793403921059741836),(1414,118211594018951),(1415,827042477460455760500823244872),(1416,1932097572630626384),(1417,102816485294234),(1418,11806353092076122865689),(1419,1878069771875745884),(1420,14020088509751939129436),(1421,118761684885575),(1422,819754099772031030),(1423,8929206035155875692742),(1424,127008761372873),(1425,127006881423459),(1426,1040455773166428295),(1427,1094503917571219669),(1428,1094504467595583690),(1429,972895730301067417),(1430,1504253408134668358),(1431,96768768655495),(1432,71031845175179849388621963),(1433,1040449725516931207),(1434,1630361895557636173),(1435,259998239548003133278107533346),(1436,1058449279075868826),(1437,1715924790516842528),(1438,37783211944482009621430304),(1439,1445708812874612768),(1440,981904030141407378),(1441,8966104026352293486731),(1442,1058466873409495179),(1443,282280555164959807612756787240),(1444,120960977551507),(1445,127008761258150),(1446,8966180598543021744346),(1447,1040450275608019079),(1448,8929066404872709161106),(1449,29319845686869884500394006),(1450,846779545692643467),(1451,1058449279075721355),(1452,101167351947411),(1453,777500098112323837167787278395),(1454,8929061902373466046630),(1455,13577366650333038387277),(1456,13577366650333038239821),(1457,13355969693751284949066),(1458,1094477526137757862),(1459,309520072655047510439846445088),(1460,1044962122311000233),(1461,1026942225773822109),(1462,2150183021712667094620374800023562),(1463,127008157253798),(1464,454634856505781752285016908601761049657410),(1465,129208119345182),(1466,1589821252104241226),(1467,37782916796570231252451357),(1468,8560329705972183711912),(1469,8929061901822569136274),(1470,29319845736440270149992480),(1471,8670987648019666911370),(1472,127008023060630),(1473,125358889951436),(1474,1040450275608289415),(1475,8670987648018593210506),(1476,279803768576604378913216659487),(1477,125358889861273),(1478,1094478076094660755),(1479,8597119583838906024076),(1480,128106460790951),(1481,100062068351030),(1482,601707171482019217629267410998),(1483,133605830910133),(1484,1040428282691272873),(1485,846779546028318867),(1486,1058470168991449223),(1487,10551947455322220896270),(1488,968382783818088598),(1489,8006855301971831169081),(1490,972895730300936330),(1491,69823878784448976383066262),(1492,103915862720668),(1493,103915862761628),(1494,98416425255046),(1495,8966135548799832473746),(1496,1035946125889290374),(1497,8486488680432355401862),(1498,1094498968963571890),(1499,1094498968963571893),(1500,16616688737389691836617105506075492358),(1501,73450582456316567458594962),(1502,8929066404873044705419),(1503,1040432681274695830),(1504,788210208669253766),(1505,15906611372),(1506,1040450824424702118),(1507,8523422700980582056135),(1508,1058470169796755610),(1509,127008760782983),(1510,1040450275608436886),(1511,1040455769877831815),(1512,599229175598864247485581377675),(1513,9003105565702706249862),(1514,15436791920),(1515,12214657088),(1516,15436529728),(1517,15436529742),(1518,15436529760),(1519,15436529776),(1520,702630267789516861),(1522,15436791990),(1523,1914091971288039472),(1524,102265051004955),(1525,102265051283483),(1526,12987070831177165439005),(1527,160949132097932079029763121166),(1528,119861130215514),(1529,12322934001327489499150),(1530,62127641862191),(1531,4295352335),(1532,163425616307353245215308726278),(1533,8929251051358054056050),(1534,837768498281513018),(1535,8412526042313250930856),(1536,98967590600734),(1537,846779546095444138),(1538,846779546095444141),(1539,129200267509790),(1540,98967590600768),(1541,6899893027719043416128),(1542,824256600088977543),(1543,981843547941068864),(1544,986399381686542483),(1545,1040455773099180166),(1546,1094503917571063974),(1547,1094503917638443174),(1548,102816753819818),(1549,101716571013289),(1550,127008760971335),(1551,995415378779332754),(1552,6862977020473640075402),(1553,842269349196808334),(1554,119857237205085),(1555,8966135551550222180502),(1557,12322906976431257542726),(1558,12322906976431257542670),(1559,8966153565944704819334),(1560,1053962723422060682),(1561,968374537145409671),(1562,8966104026349072146571),(1563,102816149790859),(1564,1630427866926506026),(1565,1099011912359174291),(1566,1053911039865626654),(1567,7969961829223346929810),(1568,1040455770549117063),(1569,96217066496030),(1570,792729753094504583),(1571,96768768532615),(1572,6936818041062713122950),(1573,115459191160925),(1574,990912328102027403),(1575,1058466873409249419),(1576,819750793317179407),(1577,842270998598623371),(1578,12987016787981905813536),(1579,70729023428980979902275750),(1580,7969898751338826875028),(1581,914332989407846546),(1582,12765628834750780792858),(1583,990912328639144093),(1584,599232500292505206097327055048),(1585,124825538748690652589318155),(1586,13355929156955920621615),(1587,14362140702),(1588,792727551990628385),(1589,981853444753825822),(1590,1094503917571219657),(1591,127008760996006),(1592,918845935957803149),(1593,129758144315435),(1594,65288783476248604570755208),(1595,12987016787981637378080),(1596,106392187177827745319534624),(1597,73146875099735434166681735),(1598,102265051635847),(1599,64683287219969702352085024),(1600,1035946121862627411),(1601,851281496925184150),(1602,8486475169636828758150),(1603,309519165923789313519502458912),(1604,601694174053664785228046057536),(1605,13356005721448725102634),(1606,792729752087707787),(1607,8671005662967865237643),(1608,1053967119656853683),(1609,129207784276138),(1610,564555066033151200969620537478),(1611,8634098664021563957402),(1612,12765628834200420999194),(1613,13355924648408021327914),(1614,981870491076845706),(1615,819740354534367366),(1616,846779546229465235),(1617,968375087236792473),(1618,73450729886136926427553966),(1619,124806650757288),(1620,8412557571359201657000),(1621,68915413320611904489603206),(1622,8412526040113757872262),(1623,134706416476340),(1625,7859263338288086687922),(1626,500184299868763656465291255862),(1627,1099011914909573335),(1628,1094495120471548039),(1629,309519165923789306371401580573),(1630,1012654900665982928595003260938),(1631,990912328102273181),(1632,1914091971019407408),(1633,1058466323049701515),(1634,68915671624569631903293594),(1635,6899906541816393212043),(1636,96218677297287),(1637,1094478076094898346),(1638,1094477526137757831),(1639,68915671629080378624761991),(1640,18777373889419200718953653516160606242),(1641,85222285762590),(1642,96218878656654),(1643,1044962121572728967),(1644,8634121186418619629703),(1645,101167351849095),(1646,96218677297291),(1647,1103498469489172659),(1648,6936696433977169445003),(1649,824254950485901447),(1650,1040432130981970059),(1651,129207784317098),(1653,968375087236792467),(1654,1040432681274720431),(1655,69823878640316744065187990),(1656,8080516174183870578843),(1657,15435489310),(1658,15436529694),(1659,127001244287006),(1660,8375664084311025746090),(1661,124806986391724),(1662,1094495120404078731),(1663,10551929462364255281166),(1664,8412526040113959207050),(1665,98967590600782),(1666,828762948898177171),(1667,981870484633411611),(1668,86446239585456102966550542),(1669,119853948862539),(1670,96768768655403),(1671,133056342933559),(1672,963870386016215063),(1673,98967590600800),(1674,6862891406993494630427),(1675,963872585039691799),(1676,100953939833753197487767566),(1677,1035926881885814886),(1679,8966144560948835467414),(1680,279803768724178316658479456278),(1681,12322780866295170981919),(1682,73450914497694500866375827),(1683,1094498966815842487),(1684,6442835983),(1686,73450914497709894297575559),(1687,11806425149670160719904),(1688,11806208974138932191257),(1689,8523413693229155344550),(1690,777516413555760094553181634604),(1691,1099011912090706067),(1692,197919140020263),(1693,101716973510795),(1694,23878056036510077672480790),(1695,10588994098295986184221),(1696,65894279435249244284600468),(1697,16242098231),(1698,109412398870107956040917039),(1699,972895731106341011),(1700,118761685672083),(1701,27808651491857247890653210),(1702,1067467472507240590),(1706,129207784399023),(1707,963823652343128097),(1709,14362001441),(1710,122408351372412926619615298),(1714,1058470171944239243),(1716,123315045737123898500644930),(1718,1094498968963342483),(1719,111234162421339913628229664),(1720,747805852612901954708832616486),(1721,846779546430840979),(1723,581900130668954163450116677718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561585,get4 s2561585 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561585 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa32104c4130b41 0xabe4f38227848a 0x17642f18d770c19 0x7b440d8d4313c6) (w 0xcdc44c8d3303c6 0x1a6c4bb86990d16 0xcec67d8a908a2b 0x7b414482210472)) (q (w 0x1a2c28a85c51036 0x284c3c145158d32 0x13c427b85031112 0x18442d6851a8b43) (w 0x24fc3a085a10b5b 0x19b469a86910d16 0x350c17c831b0c5e 0x7bc0f6893b1036))) (q (q (w 0x1f4c44682af1a66 0x224c150829f0526 0xa743ff888b1aae 0x2d72304c89906be) (w 0x206c0f685251a0a 0xc6430485c50a56 0x224c149851506fe 0xa743ff888b1aae)) (q (w 0x21341af833700ae 0x168430845159132 0x2e742c5893b0b22 0x1a6c34589770e3e) (w 0x149644c888b0d32 0x24ec16586f90bad 0xdfc18c81f303d6 0x222c6ab82af0a4a)))) (q (q (q (w 0x7ca292c89906be 0x4461448a8b0222 0x1826044806f1661 0x1e0c49d814907f6) (w 0x13dc28185a11112 0x25dc49f85ac8c67 0x6ea2d6c69b0d42 0x16442ec89271a6e)) (q (w 0x1aca347c6110c1e 0xc643478749127e 0x7ac31985ad06fe 0x26cc40d85250222) (w 0xd7c28a88910bde 0x355c44c88930526 0x15c14e87ff1116 0x4ac47d4111909a))) (q (q (w 0x110c2d089a50a36 0x21d43d381bb0a5e 0x7ac03e808903da 0x1714144828d1036) (w 0x44441a8d550486 0xa4c44588991aae 0x213402b829d0ffe 0x7bc49d41119126)) (q (w 0x35bc57640cf819e 0x26dc49f850109fe 0x1c9c34f86a10b5a 0x164c1af85eb06fe) (w 0x222c44c881b1aae 0x218c2a28d3303da 0x1ffc1508293111a 0x4444268057053a))))) (q (q (q (q (w 0x88457584ec8a2b 0x28ec2be888907c6 0x270427884f70b42 0xd7c1bf86990b5a) (w 0x222c44c8d570b26 0x6cc28a88911366 0x15c14e87ff0526 0x2d9a28ac111109a)) (q (w 0x1cbc1c883c90bbe 0x1b5459b85af0723 0x164c2f5831b0e4e 0x7b444588991036) (w 0x1f4c44685451a66 0x1ffc150829f0526 0xdec1bb8111053a 0x7ca292c84d00ae))) (q (q (w 0x2244b741f39516 0x168449c89f88b8b 0x295434485c51276 0x16bc0f981eb03be) (w 0x206c44588990e4e 0x22442f789b30bce 0xc641bb837b0a4a 0xa743ff82930a2a)) (q (w 0x1456088884d00ae 0x222406783e31899 0x13c427b85a11476 0x1a642d68c7f1382) (w 0xd7c393837f0b5e 0x222c44c8d570b26 0xa743ff82930366 0x16e4296884d00ae)))) (q (q (q (w 0x4442bb85150a4e 0x14960f681f28367 0xc6c36a8391166d 0x1c9c2d785251036) (w 0xc641bb837b0b26 0x15140d9888b1132 0x1454293852d0b72 0xa7c14987d3111a)) (q (w 0x15c14e87ff0542 0x6ce0888577109a 0x175c11a80c71349 0x350c5cb82cd0d12) (w 0x33c0f181ed1036 0x7ca1bdcc371a66 0x28a4693890f1552 0x22442f789b31036))) (q (q (w 0x1e0a0f9cc3706f6 0xd5c1b5834f0286 0x27e42d7893886f7 0x355c2d0837b0e4e) (w 0xb342dc888b1132 0x149c61b852d019e 0x213414e87ff03e6 0x4442bb80570526)) (q (w 0x35a202bc1b3106a 0x1adc1d740cf8c3e 0xfec64741118c3e 0x336c0f5828e8367) (w 0xcfc580858083e7 0x22521bdc68b1382 0x4ec309405780ae 0x14560f18c6e8723)))))) (q (q (q (q (q (w 0x11a22cfc62f0b3d 0xa322d0c5d70fd6 0x265456445ad8526 0x1bac62a45af92ee) (w 0xa2a344c8e50c67 0x214309428b8442 0x741e289d08d1f 0x1044025847d014a)) (q (w 0x62c28c851b0c1e 0x1d040b28163031a 0x1a2c3228625127e 0x4c4281833d0d22) (w 0x13dc5a9404b86ca 0x111466840a5827e 0x1916472818c8823 0xcf2116c2250459))) (q (q (w 0xe4234ec37f05f2 0x13dc3074391826e 0x20c03f861c8d4f 0x1ade06482ce8d67) (w 0x16d42d983c70ad9 0x1e9a38fc25504b6 0x245413d47279a22 0x13dc09f85ae8e5f)) (q (w 0x1f4e2958c128ec3 0x1d8609f86850ec1 0x1ffe34c869b0d16 0x12fa40dc3e91445) (w 0x163236cc6570db2 0x15fa445c25f04d6 0x8a42c98c6313b6 0xa741c086991382)))) (q (q (q (w 0x8a419d488d86be 0xcec05787ba91f7 0x10fc2184939867e 0x1b0c35883f3074e) (w 0x25be2b286e69277 0x1a2c47689190679 0x4fc1c0869911ca 0x130e10d84c29233)) (q (w 0x6024d2c4430b6d 0xbbc18749b18352 0x21c48d49b585d2 0x274616b8b46938f) (w 0x2d724edc3e913e1 0x1a0c15c49e383be 0xdbc1b88b1c8573 0x23f647e851c8d07))) (q (q (w 0x33124f8c24116a9 0x9841ba4a91828e 0x1842564c34f06aa 0xc6c58286af081e) (w 0x2bf60718afc95db 0x24560c7891504fd 0xa2580c0870f01 0x75c13b8b31851e)) (q (w 0xae213bc29300fa 0x2a22057c1b1015e 0xae65288519093a 0xae424a849915b5) (w 0x263c67f84348573 0x2d1e37b86eb1212 0x147424c84971335 0x168c2c6499b968e))))) (q (q (q (q (w 0x2d1e1b587808b47 0x33225aacc230051 0x17a43c94b5d8486 0x2e7611e85a296cf) (w 0x28825f1c5f1103d 0x15c42b04a218266 0x318e0418af49853 0xe82637c48b19bd)) (q (w 0x8d466a4c7f8ae6 0x2b3e567879c991f 0x124c68880ed0ea1 0x32c6043818e81db) (w 0x77c1474cc981d6 0x546804cd1854e 0x34060f48b4a99d3 0x2312510c4f91441))) (q (q (w 0x1cfc1a649ab9356 0x2fee4628bfa8e7f 0x163254ec29d1539 0x6d41874d1d87f6) (w 0x34ce2f388ae9a57 0x2a7469ac50f18a9 0x31542878a629a9f 0x354e14e8bf69aa3)) (q (w 0x29be2218a6f18a9 0x29ba6abc3e9149d 0x31ac3dc4d59853a 0x357e278818298d7) (w 0x35863c8836b11b5 0x358e3c881331149 0x359e62a89411225 0x35ae39d8ce906a9)))) (q (q (q (w 0x19126bac909173d 0xae2322c6990256 0xc6418a42b9827e 0x35de13e838303ae) (w 0x1a441c08275067d 0x79c5b242758d42 0x183c20787169af3 0xd9c057440f8c16)) (q (w 0x35ee11d83508e2f 0x35f61bf89131ac1 0x35fe0a7814d0fa1 0x2ea6c0c07902f9) (w 0x5f205cc42b0172 0x34aa6c1c50701ba 0x17b441f4d2b8372 0xae627b82b89b0b))) (q (q (w 0x34f21f8c05507e1 0x19ca6c3c2fb05fa 0x19ce4d386990602 0x16aa6c4cd870706) (w 0x13dc44345ab8656 0x363656085189b17 0x1a7231bc63701ed 0x192c472868d0d32)) (q (w 0xc9c15f8ca28d3b 0x364603780989b1f 0x6026c9c20d0ab9 0x3e435e40b98172) (w 0x3643da4d9581fa 0x17ac6034d978aca 0x24f426d4c078bde 0xdbc600493d89ba))))))) (q (q (q (q (q (q (w 0x164c4414d9986e2 0x250462a4d9b9102 0x1e041b78d029b3b 0x25c64b888989b3f) (w 0x5400880170df5 0x22442f488ce9b43 0x2d9c3c148919366 0x132c06e81249367)) (q (w 0x4400b86f48997 0x6943c04b67802a 0x1ce610787389b47 0x36961b9826d02f9) (w 0x1df26d3c5ef10ad 0x8a43794da98332 0x290627c8a408de7 0x1f226d5c95b0c15))) (q (q (w 0x97c6744dad828e 0x5c2f586e89b5f 0x36c658e8011002a 0x1edc6d9c5eb0f39) (w 0x17ac2f388249b6b 0x36dc687882a9b6f 0x36e6098818c9a1f 0x6646bacd750dc9)) (q (w 0x5c2d04a419482 0x252c5cf4dbb8e76 0x1cec2d04dbd89f2 0x210c11488d29b7f) (w 0x211c48d87b89b83 0x1ecc6cb87b89b87 0x35d66ba8aba9b2f 0x371641980870f3d)))) (q (q (q (w 0x29226e3c5e71195 0x301c3ce4dc98332 0x8842c88a069b97 0x2ad407c81b4940f) (w 0x216a55ac311061e 0x1d6a6e6c76b034e 0x1d426e7c19f033a 0x1d9a6e8c19f034e)) (q (w 0x36fa6e9c7570bde 0x1f626dfc017194e 0x375600b80150022 0x1d3a6ebcc9d0621) (w 0x1dc26ecc19d0332 0x37666ec87510346 0x37525b3c8c116cd 0x9945944dd5913e))) (q (q (w 0x140c4434ddb9596 0x140c3c84ddd8f02 0xfc0894ddf91b6 0x22242f688a0807f) (w 0x22642f688d08227 0x2d065a0874c9113 0x18426f0cd9b110d 0x289a6f1c8871b36)) (q (w 0x123406f4de58256 0x283a246c17b0302 0x2fc2774de78062 0x12c401d8bb09bd3) (w 0x370c4544deb862a 0x37b62ac84b09b87 0x37be08181050375 0x23f26f8c12b14c1))))) (q (q (q (q (w 0x233247ec0870886 0x37d646c8df38bce 0x37de43f85e71109 0x163a6fccdc711a9) (w 0x446554dfb848e 0x179c3d84cab802a 0xe42538a149bfb 0x1dec0998836942b)) (q (w 0x28b607c8a2c9bff 0x1e9a700c03b03e9 0x23b43c24e038bd2 0x85c2ae4e059492) (w 0x24a413d4e0783ce 0x36863c58da09253 0x2252704c2471a55 0x2292705c76b0972))) (q (q (w 0x17b43c14e0d93f2 0x12e441a4e0f8f1a 0x12e43c148358eb2 0x10846a64e118e9e) (w 0x11a2d2c5a70b4a 0xf6e04b809d07b6 0x10a21efc21d07bd 0x14fc1ee442984e2)) (q (w 0x35361b78d7287bb 0x3b22e2c2a50b89 0x30465040ed85ee 0x34961668d249943) (w 0x320a5e9c00f17a5 0x14dc59b4c8385de 0x2c0e0d78b02966f 0x8222cfc5390b3d)))) (q (q (q (w 0x66402542098a72 0x1c7e0e0871e8097 0x2882506c1b11419 0x69423c4a218332) (w 0x35ce0cc8dbc88f3 0x37aa132c26519d1 0x22c22fdc3110bf6 0x9bc6494dbd8b26)) (q (w 0x5c0da8c129c27 0x6e270ac011002a 0x13dc28c4e17858e 0x386e0ca87869c33) (w 0x257a574c3a315d1 0xcfa2b4c5690ace 0x72c4f1495f8442 0x387622f84e693c7))) (q (q (w 0xd9470fc1310679 0x198c00181dc9c43 0xe0d8862b0cfe 0xc29a853918c9) (w 0x9fc12a82d903f6 0x8a448f86f3067e 0x193c34689f30cee 0xa22001c13f0c96)) (q (w 0xc4e341b198ae 0xb1c6754003810e 0xc3c140834c83f7 0x14d611a8ce885b3) (w 0x30d262bc2cb19d5 0x30d667e828d15d6 0x324a113c089044d 0x40c4c04c93836e)))))) (q (q (q (q (q (w 0x373c6e887a09303 0x26c03781aa9c47 0x83c0fa4e25813e 0x9e46a9827e83eb) (w 0x20bc0d387589aa7 0xb245048a0e9c4f 0xb1c0818a0a9413 0x38ae49f8c769c53)) (q (w 0x1ed24d8c06f1361 0x2cec3534e2d833e 0x3245bd4e2f89ee 0x13dc4fc4e31862e) (w 0x38d62218c2a9c67 0x6643be81431b59 0xd5c4eb4dad8f42 0x38de1aa834f0442))) (q (q (w 0xd441a782c7036d 0x38ee0a387709c73 0x16da47fc8ff0701 0x188c4894a05940a) (w 0x3440d481209c7b 0x36a66d487a09c7f 0x5ea6b2c2451ac9 0x67c3b84e418352)) (q (w 0x1e926d4cda9034a 0x1ec2721c84b033e 0x1af2722c857033e 0x39263e48e47833e) (w 0x36a46d681431c8d 0x391e17581829b5b 0x16dc1ad83590ad1 0x1c545d845698702)))) (q (q (q (w 0x2d4c37580e312a2 0x15a2725c44318aa 0x239434c864f136e 0x1136165844c8ad3) (w 0x3212398c7311855 0x3216236839708fe 0x2ec2640c0e31901 0x339c1574c85990a)) (q (w 0x4fc3dc42af848a 0x1ac0098bd099cf 0x1be271cce3906a2 0x140c3be46f98192) (w 0xa4c5754e4d90be 0x31406385d69c9f 0x394e2438a7a9ca3 0x39563d98c5d0f49))) (q (q (w 0x36b66d481471b59 0x215272bc7e70a15 0x1d8272cc7af033e 0x347a72dc68d06be) (w 0x240419e4e5d8206 0x2406350869106fe 0x14d272fc19b0ebd 0x14d614782910426)) (q (w 0xd52730c03b095d 0x118c2eb4e638482 0x53c5e84e658596 0xfdc2734bd18026) (w 0x39a625184e69ccf 0x13b25d9c1031765 0x258a735c3f7029e 0x1c8a4b1c913053a))))) (q (q (q (q (w 0x399c51b472388c2 0x39b614e85b29ccf 0x1e943c08e211065 0x28dc1fd84e69cdf) (w 0x276403384e89ce3 0x34361498d0c9ce7 0x1602568c0e315a1 0x3b43934e758452)) (q (w 0x1c9e2c98b1681db 0x2c5e1cd845b146d 0x324e0dd81c51925 0x26404f826900f5) (w 0x9a61b589f880f7 0x12aa5e3cbc712c1 0x188c1be4e77879e 0x39e6095833c86fb))) (q (q (w 0x204a73dc0bd01bd 0x39f641688291572 0x22a2398c73118b9 0x39fe46b888718ba) (w 0x228a740c41907f9 0x39fc26d8e0d9c1a 0x1952741c977132a 0x94429d86d10402)) (q (w 0x11cc2298a9315de 0x12ba368c37f0c1e 0x1b42742c0350062 0x4fc26d40b38166) (w 0x209c2f788ca9d0f 0x20742f788a09d13 0x390e72188789d17 0x3a36458819f10b1)))) (q (q (q (w 0x1cc2747c19f109d 0x2ac33f4731827e 0xa7c16b82fd1d23 0xdfc476833d0402) (w 0x1a8c48486271526 0x4fc1af8de30e96 0x21ec44188771096 0x256c4fc4e938f4a)) (q (w 0x342c3d5835f1446 0x2144459889b1162 0x38c37189009d2b 0x3a3e74787a89d2f) (w 0x3a1a746ce8d0f65 0x317274cc9510896 0x6543d04e9b92a2 0x1d3a0cac77d0eb6))) (q (q (w 0xd946a54e9d8336 0x69c3b44135826a 0x110c28f4d4b90b2 0x200a1d4c3a910b6) (w 0x1fa445f84730b32 0x27e435386110402 0x11ce1af8aef0a62 0x216c4fc85930671)) (q (w 0xfa426c83a908e6 0x254437b86a318ba 0x1bb44bb86eb1382 0xd7c70643a98a32) (w 0x2c443a44473909e 0x229423984430a3f 0x221c7218e929623 0xcfc05686d09d27)))))))) (q (q (q (q (q (q (q (w 0x4fc4768e8706be 0xea43d987e510b2 0x2424313895112ee 0x1bdc37586ed0d46) (w 0x147c4fc46d18a32 0xd7c0cf87b50886 0x1e84221803c8a3f 0x3a341f4851f10b6)) (q (w 0x1ed201ecb110da2 0x317228fc8a51036 0x27044a883e90672 0x34c407488e88673) (w 0x206e34285ae8da3 0x2c461ca83970a15 0x24e274fc5ef11a1 0x3a8635185310c4e))) (q (q (w 0x395a751ce8f1135 0x2d365a6852b084a 0x122c31386850ba9 0x1844285874b0902) (w 0x1a162788591084a 0x1a6434d868b1035 0x395e18c85309037 0xa434c88e5138d)) (q (w 0xcf449785309d4b 0x3a9e0438028925f 0x255609f89551d0d 0x378a754c5ef1039) (w 0x30aa755c84b06be 0x12ac4c78ead8746 0x18a44fc844b0e82 0x1bb462a4eaf8886)))) (q (q (q (w 0x3ace1e48b369d63 0x3a0c19f80b30679 0x315437b86ed0c4e 0x1b3a059cc55126e) (w 0x136428d8eb5887e 0x1a643508951127e 0x2bbc10088029d6f 0x11dc75b85311526)) (q (w 0x165c2cc83e90752 0x3ad22cbc6110c1e 0x146c75ac4710876 0x1d244a8893f09b2) (w 0xfa41d485970e82 0x3641028eb28753 0x1bac38e89fd0a2e 0x21442c983390886))) (q (q (w 0x1f1c425885b10b2 0x8161af836106c6 0xea431380ab0679 0x67c372864b11da) (w 0x1ed428f813f1cb6 0x216c2dc87e9117e 0x2ca19cc4931d5e 0x1ecc09f819f1036)) (q (w 0x16e43f288d310b2 0x3641d18b228167 0x27044db8c2b0af6 0x110c3a08747131e) (w 0xd8e1f489f90b26 0x3a4c19cc3390165 0x15145a682051d2a 0x8162dc84f10926))))) (q (q (q (q (w 0x31721d4c0c10e69 0x2722cbc5931b56 0x1d7c0d4812502ea 0x1f4071810f0872) (w 0x146428d83190526 0x14c4549891d11da 0x396c40d864b0dda 0x1e94721835f027e)) (q (w 0x5d627888791096 0xce624983391d29 0x3a8239ac32f1945 0x315456386f70542) (w 0x388c563829f0886 0x1eac60384430e6a 0x25546e587b50f5a 0x16342c482210b9e))) (q (q (w 0x120428584250832 0x13c419c8a7b0896 0x5d458882050b72 0x256c62e43398a1a) (w 0x31cc4aa474793f2 0x2cc53d844b1392 0x214409f86850e8e 0xce442a885b0f42)) (q (w 0x2c4410284f10926 0x1cb2059c50d02ea 0x11dc28583a7080a 0xf43f387310b2e) (w 0x16e4278852d10b2 0x216c22188571092 0xce63d0813f10a2 0x1bac39a8dcf18a9)))) (q (q (q (w 0x3a1c57289510b9e 0xce453d844b1392 0x215c42885ef102a 0xd8442a885b0f42) (w 0x2c440ba80b306be 0x13c424982050a1a 0x5d634687608167 0x3a469042058c96)) (q (w 0x30f43da4339833a 0x24fc7478c548d0b 0x226c5a684730e92 0x2cc452887709e2) (w 0xa7c63989388ec3 0x2a4c29884730542 0x17bc351862712ee 0x227428d86f70dda))) (q (q (w 0x3a3c427835f114a 0x12044e4850b084a 0x227c2dc84f114f6 0x110c58887611142) (w 0x2cc45288771136 0x67c54d8a228167 0x235c1f487b90ec3 0x13c445b8b4d0886)) (q (w 0x236c42f88a9110e 0x2a843dc47e58166 0x22dc53d84430896 0x221c45484f11622) (w 0x1f9405988db10be 0x1f960cb8e9c8167 0x2cea01ec03d1d29 0x212c3af8eab034e)))))) (q (q (q (q (q (w 0x36f4459495590f2 0x132401e895492b7 0x16e42788493169a 0x29b24aac0b30966) (w 0x212c3d28e431cb6 0x124c01e887910ee 0x2cc25985b909e2 0xcec17c8938807b)) (q (w 0x1844100825918e6 0x1a8c31389770a62 0x2cf437b86ed0a76 0x27261af8519142e) (w 0x249c0f98c571925 0xc64459829d0052 0x207c54985310526 0x4fc0cd86d11036))) (q (q (w 0x21443d5876506be 0x142c21284f11136 0x272240dc4c9090e 0x13c42598419084a) (w 0x20543018dea9393 0x3a1c2f780e30896 0x213c3d0885711da 0x1bac48489511392)) (q (w 0x206c71185190dee 0x13c44aa84c9007a 0x121c28584b30b72 0x164c4ed403d8166) (w 0x21dc22188a49037 0x147e28f88d292ab 0xa24e4c3e91475 0x271c3d549db977e)))) (q (q (q (w 0x339c73f4a239136 0x146437589511152 0x12cc264876f034e 0x30843f94a6d89e2) (w 0x112c0f5874d19a2 0x3a1c03e800d0052 0x370c09f8e4b138e 0x242445488db0f72)) (q (w 0x146437589510dee 0x221c2f7882d034e 0x13c4264876f066e 0x29b45a688d10966) (w 0xf405988b710be 0x2ce6a588b0807b 0x1eaa30cc61918a9 0x36a44288787032e))) (q (q (w 0x2ebc06085d694db 0x3ec0914aa1895a 0x110c3da4b2381a2 0x4141d94b3b8f4a) (w 0x18ce4a886328767 0x216a603cda31095 0x110c6e64917922e 0x1d440d08770987b)) (q (w 0x221a0cac1950fca 0x398450441a1968e 0x3a7c41647e5941e 0x1dac18f8828968f) (w 0x328e4a68d2e98e7 0x1cea673c5ef0f19 0x30fa6a5c2c3046a 0x27c45424d479a8e))))) (q (q (q (q (w 0x368e07f8b4e950b 0xd3a6d4c19f0f3d 0x2cba6a5c3511a96 0x248c3ba4b2f83de) (w 0x10cc75a85189b57 0x265436486eb09b2 0x36f6325864f11ca 0x12b4257844b15b9)) (q (w 0x7c40828a0e95bb 0x19c0a181b69b87 0x25a725cccb0eee 0x36a441c42198432) (w 0x67c5eb4da9905e 0x2f5e5ee8e4519ea 0x61a72dce231a25 0x27ac4e44187957e))) (q (q (w 0x50c0dd4e618dc2 0x3a4e4f88a851cff 0x27f274ac44311a5 0x24fc38e8c5506f2) (w 0xde622187111382 0x27f40298e9b0e39 0x1bfc33886d5045e 0xde451d857f03aa)) (q (w 0x164c221836906ce 0x210c41c83e906c6 0x210441d8847105e 0x9cc2a287c31066) (w 0xa7c09e8b029d37 0xe040c5857d0636 0x1a8c48489c106fe 0x329c3a5874103f2)))) (q (q (q (w 0x3a4c1ab83711bc6 0xc142568a8d01c6 0x220443d852104e6 0x2c0e44188871b36) (w 0x18042b882f51a05 0xedc490816d046a 0x3a76749834f069a 0xd543a082210c29)) (q (w 0x3a741ab81711bc6 0x1e9458185cf0b92 0x22046cd88191c86 0x3a6c29088871096) (w 0x27e230ac4f10b72 0x22c445989c91396 0x36f40c749cb916e 0xa3c0dd807d0146))) (q (q (w 0x22fc3da82a7186e 0x18662dc84930c32 0x1f42ec85350c0d 0x24244bb818f0d4e) (w 0x234c62a86f70dda 0x18641f488d70f66 0x10c09446198a7a 0x18647118b038666)) (q (w 0xdc40b98ca71396 0x15642a9835702ee 0x2a3425580e31d26 0x14842788305095a) (w 0x15c417a8ca68c33 0x24840b682350c02 0x3a4c1a7834d076e 0x6ea0b6c5c90b9e))))))) (q (q (q (q (q (q (w 0x904392857119b2 0xdbc1b8835519d2 0x118c2e7816d02e2 0x186430a416d8a7a) (w 0x13c42dc8e9b02da 0x18661db89208c2b 0xd0c00a82a71731 0x186474981bb06e2)) (q (w 0x17dc2ff85d5059a 0x5b4182853d0c2a 0x185627885b91d36 0xaa40f685f916c9) (w 0x16e474d816d0c2a 0x366c2be416d89e2 0x30a230ac8871102 0x7bc2b1472583c6))) (q (q (w 0x6dc1a64c29876e 0x2a1466cc9230286 0x14546b549f193e2 0x30a44f8817106e2) (w 0x1f9c5cb850b073a 0x16e42788e9b02da 0x1c2a0b6c50d007a 0x272414e844306f2)) (q (w 0x20bc42188390052 0x2a164198841108e 0xd341a881471245 0x181c1998c3e9ad7) (w 0x3284125897b0b96 0x36f62568305194e 0x8ec4918af7036d 0x2a347258d6b1b7a)))) (q (q (q (w 0x148454284ab0aa6 0x13c401e850d02da 0x69c59f8ab295ef 0x212c44188190ebe) (w 0x27144894b3f90f2 0x21444598ba31392 0x39fa6b5c8b71162 0xfa474a4dbd828e)) (q (w 0x353a73fc437086a 0x1ee43da8e938d0a 0x263c73f808717ee 0xe8c6b585190dd6) (w 0x41c24684b10326 0x287a74ac4b3167e 0x92c12f81c9008e 0x4c166808d06a6))) (q (q (w 0x392c0148dbd1d2a 0x1324182852109e2 0x92e29e8b83084e 0x1ed20b4c1690131) (w 0x3a563dc87b31392 0x1bac48489c11962 0x64c6b585190dee 0xa459f8169091a)) (q (w 0x2c3425880e30056 0x92c00783b71b86 0x13245c188e3084e 0x2c441828af70966) (w 0x5b42908a850a7a 0x92e278803d0a1a 0x209c46983390ed1 0x1c3c45887b30673))))) (q (q (q (q (w 0x2bde4bd81ba8ed3 0x3a140158169069d 0x2cc28c402b969e 0x256c45b40b39162) (w 0x5a4711851882d3 0x1bac05983e90af6 0x136c370895113d6 0x8843b440b38256)) (q (w 0x132459f80b306a6 0x370c014802b0966 0x142c20f842715ee 0x112c23184810b9e) (w 0x5b42908a850496 0xae278803d0a1a 0x2ce62e83391ca9 0x1d2c3518e431a5d))) (q (q (w 0x212c44187fd1bc6 0x351c00987748497 0x18c10a4339987e 0x142c1aa841f042b) (w 0x118c24085cf0376 0x148401e8a850672 0xc3a19ccb0309e2 0xd4e1648cfb03ce)) (q (w 0xf42908a850672 0x2cf446b433989e2 0x175411085d91936 0x146437589c106aa) (w 0x1f41d18e7e8af7 0xd0c083806d0962 0xd5c2bd82cd1246 0x15ee28c86eb131e)))) (q (q (q (w 0xfa442c8d2f11a5 0x1a8c2bd844b16fa 0x148471185190dee 0x34bc46d457b86ae) (w 0x15ec4e5476990be 0xce425984c9167e 0x5e40b883571d02 0xd4c014817302ee)) (q (w 0xac1b8836f194e 0xf42868521150a 0x158219cc16d09e2 0x15c419c83b703d2) (w 0xac1b78371194e 0xf42788521150a 0x135a015c16d0a1a 0x353c38e8e270992))) (q (q (w 0xa74221859313fa 0x210c41c802907d2 0x20cc4208847105e 0x51c0a187d08673) (w 0x135e65189f886a7 0x181a2bdc14719b1 0x15c461f85cd1b26 0x82c1078a1e8b9b)) (q (w 0x8ec67485710aba 0xd3c1a8892300c6 0xce45cb839d0af6 0x2e942b1420f89e2) (w 0x83e107800d076e 0x4c1aa8b030b99 0x2e5c6d58015042a 0x1d0c00a421586e2)))))) (q (q (q (q (q (w 0xdc45cb82151b56 0x2e942b8855e842b 0x85400683b70022 0x5c40bb837102e6) (w 0x109c20f839d041e 0x5de2788339172e 0x2fba107c57b1b55 0x1eac3b2829d010e)) (q (w 0x214440f88b31746 0x17360748cb0842b 0x1ff641487b50ed6 0xb7412d82fb003d) (w 0x359c6a78d2f0a6e 0x256e0d6829d14de 0x256c2af8ead10b1 0x1ff42218d5303ae))) (q (q (w 0x1a8c4b68909131e 0x85428c86f70dd6 0x64c67481f90ae2 0xd4424682210476) (w 0x1514107857b0026 0x12cc0148b3f172e 0x852107c4c91c96 0x21443d587650336)) (q (w 0x14644a980b2842b 0x2cfc09582151c46 0xc0468c40b38966 0x157c6cb80871a42) (w 0x354a180c44303ae 0x26dc3fe8301121a 0x1bc44b68909131e 0x85428c86f70dd6)))) (q (q (q (w 0x2cfc059848d0326 0x3c1db8dc30052 0x109c1ce84f1041e 0x2ce26484b3172e) (w 0x1ff469789f910b1 0x1a8c48489770ed2 0x388c28c86f70dda 0x13242598029042a)) (q (w 0x61c514420f8496 0xd5c10781878592 0x142c19c81770166 0x13c40b6802b0fce) (w 0x3152015c50d007a 0x3a3c69a40b3927e 0x7bc2b0856514c6 0x2a8a0b6c9f1076e))) (q (q (w 0x14544e082890a42 0x37543a0829303c6 0xdbc1b88e0d0e16 0x228c2c9816d06ae) (w 0x353a0b6c8a50886 0x5b440081779d1e 0x228c45285931136 0x21dc4548837109e)) (q (w 0x143401e84f10056 0x23842a689c88057 0x3154375898f1382 0x13c4417879f033e) (w 0x210c419884107d2 0x204a0b6c839108e 0x5b441f420f8bde 0x92e12081b682db))))) (q (q (q (q (w 0x16c428d85491c89 0x26dc36486eb1856 0x1b844a885930886 0xc061f484d917be) (w 0x14645ef87270dd9 0x174453d85d90966 0x2d1c74483010896 0x2f6c2968bdd17ae)) (q (w 0xc060158b1109e2 0x392c0b8824b06a9 0x2820b8c2c91866 0x329472581f502e6) (w 0x1f94693810516ca 0x61c2968e6502e2 0xf4286816d0602 0x1f9c2858427083e))) (q (q (w 0x5c20b6c02b0a5a 0x22842868ea91cca 0x14b401e816d106e 0x5dc44d402b8056) (w 0x164c43b84f1109e 0x229401588011152 0x300a015c16d1146 0x5b61bf829306ae)) (q (w 0x5c621284191309 0x20fa0bbc4811ca5 0x2d3401e8187841e 0x21c4be41f58056) (w 0x38dc0958928841f 0x2f746e58087033e 0x2f645ed8bdf053a 0x8840148a7b0b9e)))) (q (q (q (w 0x372c1078c548603 0x2f6410a829d1ba2 0x12cc2648b3f17be 0x88401484f10602) (w 0x7d40b885890b1a 0x5dc2858419084a 0x7d6588802b169a 0x83e14e8dc504f5)) (q (w 0x85618a81eb1a55 0x33ec66681fb1c11 0x37bc4c14301973a 0x83c01482451866) (w 0x88453d88070b9e 0x37bc10a4339905e 0x152c5024215848a 0x854014829d04f2))) (q (q (w 0x12cc30185f71a6e 0x110c37b896d0672 0x20e46d4884318aa 0x13c4419883f105e) (w 0x8842c481f5007a 0x142c20c84250b1a 0x2c440158b4d02ee 0x10642c4858d0602)) (q (w 0x2c440bb850b084a 0xae0fa802b169a 0xe0a01ec2451bdd 0x301c43c416d82da) (w 0x1e440d288b283eb 0x85616f881e834b 0x332a16fc14702f5 0x3182180c77700ce))))))))) (q (q (q (q (q (q (q (q (w 0x5de0158a7b02ee 0xc5c6198103036d 0xc6415589ce8673 0x12360f68bbf062e) (w 0x378a2afc03119c5 0xa34014457b92ee 0x3444076879c8b63 0x4d627e813481db)) (q (w 0x1c9e18985e31b75 0x1da63c68365107d 0x1f960c588ed1a29 0x16dc2da825b166d) (w 0xa7433989129003 0x24360cf88b48ce7 0x21c14e8d870ce5 0x24a61b5860e8ce7))) (q (q (w 0x186c097812d0d1d 0xbf418d818b031e 0xbfc17e89ce825b 0x268c098869d1492) (w 0x10d2097c8450f26 0x6a43c9468f95d2 0x24fc28d850312b7 0x110c46e81930d42)) (q (w 0x25f644288d9116a 0x21744be8a3912b5 0x4b24adc8dd0326 0x4b618e85031296) (w 0x4b428d829f12fd 0x6a43c9836b0a06 0x1fb443888c312b6 0x110c46e819310ba)))) (q (q (q (w 0x1edc44288d9116a 0x211403e8c8e92b7 0x1a8c4c78531086a 0x31324bec6f70dd6) (w 0x115437483a107ee 0x13dc3c988a708c2 0x25f428d84f10a06 0x231418c83331b62)) (q (w 0xa422183b10746 0x343c6a188d90ce6 0x221417b8db510ba 0x1ba41528a8a92fb) (w 0x87405e8b911b62 0x25f409381250c0e 0x2d3c4ad88c5195e 0x23643398029095e))) (q (q (w 0x343c6a184c9095a 0x221417b8db510ba 0x1ba44bd812e92fb 0xbac06980db05e2) (w 0x2d3c4be8331024a 0x21746a184c91a1e 0x34e17b8db512b6 0x22141bf8d9d11b1)) (q (w 0x229c03a88ea825f 0x13c428184f70f26 0x211403a82de85e3 0xd5c1b5835f0f26) (w 0x46c6d882f1025e 0x231418c83310666 0x1ba44ad885d05ee 0x350c06980ff01f6))))) (q (q (q (q (w 0x21140a38c4880eb 0xd5c1b5835f0f26 0xb7e1b78c488237 0x3ec374895b19c1) (w 0xbc66a180d301fe 0x2dac475c06f02f9 0xbc417986070ade 0xb7c42280a5114e)) (q (w 0x3ec37480e3118a 0xa422180d301fe 0x217468788d90ce6 0x36c44282f71b6a) (w 0x350c264807512b6 0xbc627b88a680eb 0x1d4095814916a6 0x3ec37480e31b6a))) (q (q (w 0x236422180d301fe 0x1d644282f71a86 0x1bc42ce829f1579 0x140c0978c55025a) (w 0x110c3f688711186 0x89c46a412d910a 0x25dc1c089f90526 0x315437b86ed0d46)) (q (w 0x236433980290236 0x3ec37488851b6a 0x350c42e80d301fe 0xa9c6d8412f85ee) (w 0x5f408c8097054a 0x229c0a4806f0112 0x1d409784f109ee 0xa408d812d0f26)))) (q (q (q (w 0x3fc37488d90ce6 0x221446280d301f6 0x36d44ad885d1a86 0x1d646e88b505ee) (w 0x217403a890d1b69 0x12f4358407585ee 0x29dc46e40d38976 0x29dc20480d28237)) (q (w 0x10cc698851d18aa 0xa8436486990dd6 0x63c4d3864f11ca 0x4b618f844301d2) (w 0x315453b8b2d01a5 0x1a643758d310a3a 0xb546d8412f8886 0x283442280af191e))) (q (q (w 0x23940ab818b0606 0x9dc14781e3025e 0x2314149829f0542 0xc7c33980291a1e) (w 0x214040807d01d2 0x237442e8e23025a 0x1d43b688b511b2 0x221446188710fda)) (q (w 0x34a097c2f71b6a 0x23544c2884515b2 0x16d44fe85910816 0xf8c3f688711186) (w 0x24fc0c5851d0e52 0x1a6435086a311ca 0x1c5c18141578706 0x1a1c69885310316)))))) (q (q (q (q (q (w 0x4bc36686a31212 0x3a4217815704ee 0x19cc014831f0886 0x388c09680850102) (w 0x22d446c88dd10ba 0x21c43f680750eda 0xbdc6da88851186 0x9dc0578302825f)) (q (w 0x14c41c1818b06ce 0x1a8c48486871a62 0x2c3a057c31f01d2 0x12f428086570d6a) (w 0x1bdc28e8c550976 0x21409780af0d9a 0x388c221812d0102 0x22d446c88dd10ba))) (q (q (w 0x1fb443888c31b6a 0x22142f885ef05ee 0xa203ac0750eda 0x4b614980af8a4a) (w 0xe04697837f0632 0x7f416e8324825f 0x9f41c0838304b6 0x26dc33b86990b66)) (q (w 0x55e14e864f11ca 0xa2460982390a4d 0x149213bc2a5165e 0x9dc5fd832d054e) (w 0x9de03a882b03da 0x63a181c1d711fd 0x23944c783258d1e 0x167604388848817)))) (q (q (q (w 0x26ba343c2bd19d5 0xa7442e468f8206 0x304c12285268d6b 0x2efc18780fd175a) (w 0x21c01481ed133e 0x224403a882b110a 0x22d40cf885c8e2f 0xe04697812c921b)) (q (w 0x211454988dc825b 0xa4c15282a71952 0xcbc0f68525061e 0x231403a882b10ba) (w 0xb74222880092b7 0x55c48981ff000e 0x256c40786b5135a 0x23944db8699025a))) (q (q (w 0x1fb4461818f0c9e 0x2174486832f11b2 0x4b603a882b116a 0x1edc096807d0e2d) (w 0x12d425c84b70bda 0x124c4488499116a 0x1d44158a83065e 0x146c20985b4825b)) (q (w 0x55e22286eb0e3a 0x63401180a901ed 0x23dc2ce818f04fa 0x18d41c9815711ca) (w 0x42c25f86d70db6 0x67c09688711186 0x22d43db807510ba 0x104e2ce87b68727))))) (q (q (q (q (w 0x34bc35883230235 0x230c34c81571226 0x22d442e87ed10e2 0x34e42228cc08237) (w 0xe0c38187d50d3e 0x39c08780530c26 0x9f40c6827b01ca 0x239447b8413031e)) (q (w 0x230c1c9876d0236 0x21740cf87ed10e2 0x221208dc8b50f6e 0x21c21a41578886) (w 0x10ec27a851a8727 0x46e08d88d88827 0xc4425682ed195d 0x18d611c8288897f))) (q (q (w 0x1ba236bc93f1201 0x153459a46db8206 0x1b542b4454d965a 0x1bac28d854d01a6) (w 0x193c47289f30d92 0x153622184bb0c96 0x10c42b4c54914c5 0x1c444e086cb0e3a)) (q (w 0x1ac42ca83e70afe 0x63c0c5808515b2 0x12ec25e84430a9a 0x1fb443888c3110a) (w 0x2364467885d116a 0x23721f3c2d50442 0x1a0415b833b06be 0x189c0c780850016)))) (q (q (q (w 0x298437b81371212 0xf9c442844311f2 0x211446a8bfb05aa 0x8841208245046e) (w 0x21c454581df051a 0x1ba404480490fda 0x217471181050206 0x1edc080876d116a)) (q (w 0x1d441585251122 0x112215bc8d901c6 0x13c44fc43e7882e 0x1a2c0c187410a9b) (w 0xd7c025833b0f26 0x2354110805d00ce 0xbac157828d11ba 0x230c42282d305d2))) (q (q (w 0x217445a87ed10e2 0xc4415588d90a5e 0x1d44158525056e 0x90414645958026) (w 0x165604485950d03 0x2242381c99917e5 0xaf403a882b0bf6 0x7ac2ca81b503f6)) (q (w 0x224415b8311062a 0x1edc03a882b0a4a 0x165608286da856f 0x110c2fdcab911b9) (w 0x32a446c88450db7 0x2674392825f0aca 0xc3c5d680390abe 0x23142ca889103da))))))) (q (q (q (q (q (q (w 0xadc14980751056 0x22d442e87b7033e 0x9146724717910a 0x22440f68c130a4e) (w 0x243600680751056 0x149c37385650db5 0x267c1208245108a 0xadc14988d90112)) (q (w 0x22d442e87b7033e 0x1d44158717110a 0x1a8c54988448db7 0xb66176872905b2) (w 0x179446a844313fa 0xabc23788d911ba 0x12a44df83970c0e 0x1d441584a70776))) (q (q (w 0x1edc0cf82b70526 0x3444288b510ba 0x1b6c2978717121a 0x27f423782d885db) (w 0x237446a8483195e 0x20ac30382af0956 0x67c15b829300ea 0x1c5c486885d0f6e)) (q (w 0x110c17686db0a5e 0xfa16cc885116a 0x70c30e862d014e 0xc8c042825b0ace) (w 0x63c2da85b705ba 0x18f44db83810706 0x1bdc37886a31212 0x110c0cf8a6111f2)))) (q (q (q (w 0xb7c2fd8844807f 0x62c0af812b0f26 0x1a8c4848bfb0702 0x16dc5378729054a) (w 0x12cc16c8565042e 0x21c44618443007e 0x67c15b82930fda 0x221445a885d0f6e)) (q (w 0x4043b68049001a 0x20ac0718717121a 0x236436d88cf00ea 0x27e40a48d5e807f) (w 0x1e4c4bb88a700de 0xd7c025869b1232 0xabc46e88d51526 0xba417586e9108a))) (q (q (w 0x21c446186870576 0x67c15b82930fda 0x7ac45a885d0f6e 0x2efc448852f062a) (w 0x20ac01f83110556 0x2fea0afc8d900ea 0xc540ef815f054a 0x1d441582b7007e)) (q (w 0xfc1948276807f 0x57e44880751056 0x1d441583170b2a 0xade072861e84ef) (w 0xfc19482d304ed 0x1d441586e903d6 0x2a044c082f084ef 0x235437385931122))))) (q (q (q (q (w 0x8e442282770a4e 0x217445a8237046a 0xcb41948bfb0632 0x1d4415832f0eda) (w 0x236401f86010c06 0x3154442423791ba 0x9da16cc4f705a7 0x229c0af89810b8a)) (q (w 0x14c4350893f05b2 0xca45fd8319108a 0xcbc3b681a7065a 0x217445a80751056) (w 0x237446c803f0c06 0x9de0a58cc482bf 0x9dc3c9850305a5 0x1a8449f82d9114e))) (q (q (w 0x237411b815f02da 0xcbc3b681a711b2 0x231401f8319065a 0x1d4415885d116a) (w 0x57e10989e2807f 0x4043db8e23134d 0x22d403a882b01c6 0x67c3db416d90ba)) (q (w 0xb4e397818e846f 0x1edc01f859d101d 0x34009810885b3 0x217411b88b485bf) (w 0x4b447e888485d7 0x203c07182eb0f6e 0x9e2176c8b5007e 0xbb446c42f183fa)))) (q (q (q (w 0x12ec08d42ed912e 0xfc40788b5097a 0x4541718b048237 0x146427f88dc88df) (w 0xb640c788e50dd6 0xbac45a87b701c6 0x24d412982d28907 0xc841918b050386)) (q (w 0x5b4237837e894f 0x21743f688c3094e 0x4043b6803f101e 0x18ec03a882b05da) (w 0x63c47286990c9a 0x1edc17580e305b2 0x1abc21f888482db 0x1464206848302da))) (q (q (w 0x22d443888c30a3a 0xb640c788e50dd6 0x5b63db82eb01c6 0x5b408d86b511b1) (w 0x20ac17681010eda 0x5b601f880f00ea 0x14c01181fd1771 0x63413e827b0152)) (q (w 0xb74484896d031e 0x8c029861e85b3 0x63413e827b0152 0x21c47288f71962) (w 0xe0416c86cc8047 0xe8c34c83930706 0x21c446184af0816 0x12cc0b6885d0fda)))))) (q (q (q (q (q (w 0x203c043812d112e 0x146a096c7b7007e 0x1d145d842eb9322 0x2a4c46f42ed801e) (w 0x164c46e440b8452 0x203c35a83371ae2 0x102c42287e3007e 0x18841c786690e32)) (q (w 0x96c00f88010c36 0x16d418c82dd040e 0x25b44db83830702 0x147437b86f10d46) (w 0x20ac3f688c3140a 0x5b442e88b500ea 0xfc40788d90d6a 0x81e1038b36871f))) (q (q (w 0xe3a00fc2f1003d 0x151446c88b502ae 0x22d4221812c82af 0xfc40788d90d6a) (w 0xe02096c88502ae 0x55e351838305b2 0x39408a80a70315 0x1a8c4b68d76814f)) (q (w 0xbc625f860685b3 0xbc41e985750629 0xe3e264832f095e 0x21c0ab86f70a39) (w 0x21c446187b70236 0x203c35a885d0fda 0x236445a88850886 0x4b4448838f0eda)))) (q (q (q (w 0x1d4415803f02da 0xfe45a885d046e 0x46e09188e30141 0x63a096c0131919) (w 0x21c496416d9212 0xe3e2218a96846f 0x2b92205c36b1a5d 0xa7450b440d89c2)) (q (w 0x120e27b84d888df 0xd52253c0890f91 0x30c225fc2c7017e 0x10d22cac14d0186) (w 0x398455d459d9206 0x17ee08287c88bcb 0x6d22a6c3570a99 0xc5418881eb058e))) (q (q (w 0x19a62fc85d48c5b 0x10ca35ac99509b1 0xcb418846db9206 0x1c5e0f685628dd3) (w 0xc4238cc9b91391 0x9b4050472f864e 0x1b7c26f474584ce 0x540088c948dbf)) (q (w 0xccc1988ce88edb 0x119e63084668f6f 0x246a3f1c7ef0865 0x20da3f6c13f0dbe) (w 0x1b423f2ce050fca 0x214440f87651352 0x2006278851a8fdf 0x2c1a368c19b0da1))))) (q (q (q (q (w 0x50c2d0480f853a 0x211627e85ae9057 0x289a42ec23919a9 0x12740c548718336) (w 0x225e099849a910b 0x27c0b580310245 0x5f204fc0410142 0x17c4413412381a2)) (q (w 0x31c0e3416b9126 0xbec13c4893860a 0x229e351896d0706 0x352a45ac0871b11) (w 0xbf41ab818b0256 0x1a8c48483830702 0x1f43de85609187 0x78c5cc8291042e))) (q (q (w 0x231627b8c548f7b 0x1ac2467c0c905a1 0x1ac246ac4b5096e 0x274a46ec441087a) (w 0x80c00d825505c6 0x45c1c180a7022a 0x316c275401b831e 0x2ba421b40a789ce)) (q (w 0x80e0cb873c822f 0x32a45b382ef0621 0x27b212ac1df1182 0x1a64472818d00fa) (w 0x65c18883191472 0x236c09583450f6a 0x9541b8879110b6 0xb8c5088df485c7)))) (q (q (q (w 0x9560f6825504c2 0x9540f687771be9 0x332c0f68df485c7 0x50c0a386f48e7b) (w 0x95411a873c91bf 0x240e6658df48e7b 0xca4316490d80ce 0x7b439e8b67121a)) (q (w 0x956171825503be 0x954171c24119b9 0x267a316c62d0e7b 0x149c6fa890d9796) (w 0xcb45b38235141e 0xb1c37a82bb0c5a 0x1bd45ae82550e7a 0xc5c39e8255058e))) (q (q (w 0x6c1bf425584aa 0x18b61ab8ade8037 0x1cf6194832d16cd 0x66c4adc8e906fd) (w 0xd543da83570256 0xc1c18c80e3069a 0x216c39e823504aa 0x22ca39ec32f0ed6)) (q (w 0x14b4514497d833e 0x90c5b281ed1552 0x12fc37a497f8482 0x1cf412a8ccd12fe) (w 0x40c08286f49323 0x26a62f488949347 0x264446c82551346 0x9046728df491b3)))))))) (q (q (q (q (q (q (w 0x1cf639e8b6511b2 0x23624c8c08911b1 0x23a2340c9910d02 0x65c1aa83810256) (w 0x99c5b38cc70f22 0x38c1ab86810526 0xc2c3da88d90482 0x216c39e81df04aa)) (q (w 0x7b446c82411206 0x373c42842558e7a 0x9e614e82788d03 0x388239ecd3f112d) (w 0x179c01f48d992ae 0x264622584de9207 0x34ba4d7c6231539 0x1b6c2da49b98d32))) (q (q (w 0x5343cc8c308db7 0x26bc69749bf8026 0x272e0d48c58935f 0x242a4e7c2211289) (w 0x274e121828d0416 0x2245cc852f170d 0x27ae4e98243054e 0x2cc24f6c14302f5)) (q (w 0x13ba50fc293053a 0x22ba4eec4ed13ba 0x6743b34a819206 0x1a02541c7b1115e) (w 0x388c3b287ab0336 0xe044a686a68d03 0x2a8e14e89fc950b 0x15c55dc5e9007d)))) (q (q (q (w 0x2af670b82c9020a 0x16ca56fc5e910e9 0x2ba63da87b90d0a 0x213257bc41d18e1) (w 0x2e2c0844b038bd2 0x5a47364b079706 0x22ca588c8511166 0xdac26b4b2d9c16)) (q (w 0x1ec4520878c966b 0x29064818df91142 0x53c71c84a514e5 0x35841c04b3f801a) (w 0xa7442f4b4d90b6 0x2fd44414b8791b6 0x1ec40438a409723 0x29360d58a4c9483))) (q (q (w 0x1e943d58d590f41 0x28844524b9d8f6a 0x21425d1c8b30f22 0x32c447e88e51372) (w 0x21e451088769373 0x28865d189b90f02 0x2e763d58c6b1739 0x215a5d1cd211bed)) (q (w 0x239448186991a5e 0x13dc5d14bb99962 0x2ee4443887710f2 0x22425d1cb9d1bea) (w 0x6ac3a24bb994f6 0x15841dc8101008e 0xb245d481c91772 0x31ac3d547458616))))) (q (q (q (q (w 0x32c44cc8d2297df 0x2fd614e8a849333 0x1eac3d087b90f52 0x2fd443b4bfb8f6a) (w 0x220c44388791096 0x149c556899897eb 0x29ec25587430746 0x2fec5fa8abb00ae)) (q (w 0x1d141b88cc50b52 0x340718357068a 0x17d42fb85430bb2 0xe6c73883970892) (w 0x2af415d8caf19be 0x28f21a2c2c918de 0x15c08084ab0356 0x18402d81471576))) (q (q (w 0x17d41a283508beb 0x337c1cb839b0892 0x2af42fb82bb195e 0x1d0c5dc43458592) (w 0x91c11d85270e76 0xe5c2fb8543068a 0x2af415d8caf19be 0x51c47543458592)) (q (w 0xb8a2fac19314da 0x2e8a171cabd0616 0x2c1c30385650ae2 0x38c1cf839b198a) (w 0x33121cfc35106ae 0x159429f8ba30ae2 0x2d9a3a2c35106ae 0x87c6008d031372)))) (q (q (q (w 0x37c0be808f0122 0x28542b088910202 0xe7c3a286070966 0xd5c01480e309da) (w 0x37d2048c35106e2 0x11bc3d0439f9372 0x37da237c7b50f56 0x15844dcc46f073e)) (q (w 0x1d1430384b3142a 0x28f61a8835701c6 0x181c29f8c7f1989 0x29cc5e88507094a) (w 0x2442788a3d0a12 0x1840328029001a 0x404526409180b2 0x27745e88395083e))) (q (q (w 0x39fc452450d8a1a 0x1bac6f18b1118aa 0xe8c4bb89b70d92 0x158c325864f11ca) (w 0x149c5ce8ba3031e 0x12cc510846e947b 0x26ec51e85650c0e 0x7244de850d09da)) (q (w 0xd140488bab1752 0x38c15d82c70592 0x1f4014830b060e 0xd5c171805900ca) (w 0x24655e806106a2 0x37408e8cdf0c0d 0x1304303446f860e 0x11bc08480df091e)))))) (q (q (q (q (q (w 0x3418382bb058e 0x2c7c448446f957a 0x284286c4490736 0x15c410e82170776) (w 0x14fc2ff8cc50ae6 0xb2427685f508de 0x1640308065001a 0x2445368193157a)) (q (w 0x4a40bb810880b3 0x15cc2b8821d0ca2 0x38429f85ff198a 0x404340446f86a2) (w 0x181c50a85611122 0x29b402c8a9508de 0x1841a880910326 0xc1c16382c900ca))) (q (q (w 0x16655e800d0616 0x5e445687f700d9 0x2465368e230bea 0x221c43c84f710ed) (w 0x13c42758bef073e 0xd441ab80911372 0x29046fb40918966 0x2f8442841799206)) (q (w 0x26e40bc88b7073f 0x51c4f089bb14da 0x130406f8091029e 0x38c08084a5098a) (w 0x22b2048c52f0966 0x24444841799cb2 0x2460148a150ac2 0x337c1a2848f0be9)))) (q (q (q (w 0xb8c0148abd18de 0x87410b8096868b 0x29b40a38cc500de 0x29e2237c53f0326) (w 0x85c328805f07ee 0x33143a28573043a 0x123e237853f0052 0x6aa1ecc3d907cd)) (q (w 0xf6404e809b023e 0x2eac5d4826d00da 0x38c1648351091e 0x47e55e805905c6) (w 0xa4c21c85b71699 0xf7c0d580970132 0x26dc34c80570202 0x62c32788e51576))) (q (q (w 0x53c02d8147173a 0x1594237811f0256 0x2af400680e30592 0x47e02c82e30052) (w 0x16408f80910c0d 0xc1c15d82c70592 0xd141718abd0616 0x1ee45f78e9280b3)) (q (w 0x1ed43d287ab0f42 0x37dc47e8a808123 0x29b2048c0911bea 0x37c04881931a82) (w 0x2cfc44881010982 0x38c303855d0966 0x1432048c5270052 0x174031809b0dde))))) (q (q (q (q (w 0x85c00683bb00d6 0x1cec2b98571043a 0x1ac048853f0bfe 0xd0c1a4823b048e) (w 0xb24171834500b2 0xc2c18382bb058e 0x51c4dd4059957a 0x91c5734091829e)) (q (w 0x3403883da8137 0x47e121858a81bf 0x1f8a10ec4970869 0x2214584426d87d2) (w 0xaee4a888e50266 0x184415d802d0d09 0x2aec34c869b12ee 0x19c6eb402d89fa))) (q (q (w 0x1dec3bb8ccb0592 0x34bc18c8a9306ae 0xb8e3c88d7d053a 0xb541108b050605) (w 0x28443598357136a 0x4e416487771592 0x289c3f2818f0256 0x3ac171869911ca)) (q (w 0x1dcc3bf87890ee2 0x6543bc874f0efa 0xc0e2688abb0be2 0x1e843d8836b0059) (w 0xb62f686990576 0x124c4b5812f0f69 0x1fa409787be860f 0x14ec2ef872b0caa)))) (q (q (w 0x2bbc308825d08fa 0x1d040b281631252 0xc1c09982bb0c82 0x80427e85e90be2) (w 0xc1e51c836b0702 0x184412e847d1005 0x5940b1892915de 0x4cc15d86410e82)) (w 0xc1c3f087b11172 0xdac51c83810402 0x4ce27e85ed0bd2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(3,31738066279019207557824551),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,1053922586415644778),(13,239478555724302879372056982676053456799775627191435274),(15,411078048925822023393198867443441444667426),(17,8377647825138995449960361045000223),(19,127242025229758921382625287),(20,1425454),(21,133605495619799),(22,11843372695308571246621),(30,71032767692543465094471831),(31,1982578),(37,2535548817783202240660741470543901),(40,827043686533867342118183862342),(43,1753174),(44,102816619585687),(58,16241279031),(61,62871669612204502398615688),(72,102814740209757),(77,129207784398987),(79,534852967607878815681713741959),(82,309514329630138465305336471574),(83,8117553796211801292946),(87,1040432681274703918),(88,30510117960608411251356660745974163549692723544070),(89,15827815375333176762400),(90,127242468005662085500534803),(92,39216688545572550453213186462837874828),(93,981896331680506002),(103,20771215915288153484462596383238602758),(105,123314123386405014953541657),(106,64383048328715367900954771),(107,8117409665079062012051),(108,111225787599529900205940815),(111,53199119393185895722107019),(112,121508719665298),(118,117659959230487),(134,842273746773524627),(136,2069018727022511956627962493747206),(137,126458468679770),(139,100953275899578734174461966),(141,4624936612328584705021965742735496),(143,1062978719843836079),(145,66496823744058005826723980),(150,96768768565387),(151,96722588789153246367678496),(153,96718677665064160573259805),(154,4612095886679368613917),(170,119859250954395),(171,71946493676246668789299004826024402958),(175,8929061901823307538601),(180,15704367200),(181,128657223237738),(182,1950076232918024206),(184,1058467422225785007),(186,1032515439619671655611281924127),(187,8486497689285307326664),(188,1876001),(195,126456320933946),(202,10470228001),(208,85767141990461),(210,85769423691809),(216,8633913992795529773222),(217,1058472370967634059),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(234,194621209362531),(236,1094495670428459155),(237,10846928735012546469894),(238,10847144912192706764806),(240,96768768680071),(249,828762948562706567),(250,10469621793),(251,1035927981128999046),(253,968376736571383955),(257,11806208973589243486237),(258,710651029405472784137509625887),(259,31738066224965565326655522),(260,307042076882487431396084695084),(263,91280762078642418556985386),(264,128104850071694),(266,100059920646177),(268,6826088033726422433932),(270,12322825909438941618190),(275,129204428857483),(278,17780452848009533727295386665674227718),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(283,23879015370789649801011226),(292,8707921672960638042284),(293,842269349062525062),(294,1053944578930204810),(298,102816619552880),(299,212523165492200682788326650029407069528578917757329434),(306,1067478468093370536),(308,114852565058373786924490781),(310,264946674421302465400494309390),(314,1059696320886729280101571313679),(315,68916852234211894783967389),(316,11142342363015744405542),(325,792729752825872427),(337,277328793864097632646026559522),(340,1099011913835569335),(343,129207784300683),(347,1012654900665982928595003195398),(348,37782510941182860168790047),(349,124826202971104286670577693),(359,837769598330101906),(360,1089971177462849682),(361,14508844018487257410486286),(364,1072111387911702669827462397966),(367,117657945956491),(369,53174048996727493512685607422120951836),(370,63140865383266934065693321275441217602),(373,1508759207657734176),(374,8486470648443270512787),(376,73148572348830995663216790),(384,1094478076094898315),(385,47153715338168932556464156),(386,133604757168309),(390,828762947891413043),(393,9003105606939157643476),(402,6775032974612055878588697816588302),(412,64986515114354248252702858),(425,842259452384034894),(433,4685546137609459657245335354990652),(444,7362824205291480153206371719323709),(445,1022604971449958754996294475818),(446,1661864000654606384),(455,34155733468823776454246414),(456,117570471193471488694116358),(457,12322785372643577421855),(460,127008962789590),(463,85770296361021),(466,73450729886136926427529384),(468,102266997989527),(469,16617114724944771795730637837180223498),(471,12027736550504451858438),(473,972895730502393991),(481,1094503917571203273),(486,37783211921949166198521888),(491,1094495120404390089),(493,53198934889711962890010758),(494,1094502817254269082),(501,8966176069101918019757),(503,7343049349592778218679346689310730),(504,12175328513094859710491),(505,12175328519691929477130),(517,96718677764131256539545629),(518,1058470172078858451),(519,517249969260297448407461202620828797698114),(520,153824247165813226898073070772647151149090),(521,12986944727088460570656),(525,129207784546474),(532,1941645),(550,1094498968963309715),(553,12470512451469814947858),(563,73148498570862451714842824),(569,114856586921469712085499963),(572,4612122915974116999197),(577,12765709902292852555850),(582,4685689757393953241241532473016346),(584,73752592532275843088703636),(589,10551785325185745502233),(595,788210208736329792),(607,842273747041968275),(609,1040455771153162409),(613,7859141725703172726934),(619,309519165923766780676683456544),(642,2028478672963555933725056765018140),(647,3023201),(650,127008761045161),(655,104580717454738217274826811),(657,1288112508703596570),(658,1040432681274704047),(659,16242262243),(660,118211795427475),(662,15705358563),(663,16242229475),(664,11806479192865622130720),(666,68915671633582329186009230),(678,14020520895449146466411),(687,824254950485975175),(692,111225344855151933546684487),(693,12802603372845937917984),(694,1621353597059530792),(698,128108541313191),(701,1878129693648601148),(705,4612122915974116933661),(706,819738705199775883),(714,8634062617628936134794),(715,309520072839559989372977274906),(718,1661872248266997774),(719,277331515939561726010775109666),(720,8966135553199758000274),(721,1058458625931321514),(722,130307832676494),(723,15906717868),(724,15906472108),(725,7969817691493806317718),(726,96218677100593),(727,1032515441575152628765896966170),(728,96768432914478),(738,11745468555),(742,86441110935733452277014553),(754,309519165923793816569373777949),(761,1751962934055714870),(762,990894732291956769),(765,7932924193449842917440),(772,8670879537986022883467),(777,14351864145614343323654),(778,1630431714545877034),(779,14499438098204019736582),(780,1044962121572802695),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,3023169),(786,3514655),(787,3547451),(788,309519165923766794971811274812),(789,14499591230488700059682),(790,1292637001266692128),(791,14647165183078376472610),(792,118211594469399),(793,12802549347244810297376),(794,1058442681200779430),(795,118477903405421912725274630),(797,3449113),(798,3547417),(799,3318043),(801,3416349),(802,1445740694684819470),(803,3547421),(804,1053910488633172043),(808,8412701696994047139994),(809,1950141653927059470),(810,14794739135668052885538),(811,14499591248083033849922),(812,1801502529956790326),(813,1765473732937826358),(814,1837531326975754294),(815,133606032556210),(816,3186983),(819,3350823),(820,133604757151922),(821,3219755),(824,3350827),(825,34155069282441135797829663),(827,3481903),(829,34155991687194967395319822),(830,86441553765684210439544854),(831,282280554095039643588122443794),(832,1245217),(833,6973711533059362496566),(834,128651249950750),(835,968375087236817043),(836,10588940058399664103456),(837,3383611),(838,3416379),(839,972895731307700371),(841,3121467),(842,3350845),(843,80273610948675),(846,86742825904327642453377050),(849,3547457),(850,3187015),(851,14020088509750865256508),(852,3219811),(853,14647165200672710262850),(854,3219787),(855,14942313105852063088706),(856,15052993570294320398402),(858,1878051628255952970),(859,950361788171845811),(860,80273610948709),(861,3187019),(862,80273610948638),(864,1035908187906162790),(866,1040432681274515591),(868,3481935),(869,3514703),(871,282280555275775397087943393298),(872,2398346975798534291481),(874,123616834470152191827386402),(875,874040981626041832441477595162),(876,247614909629780805311978291224),(877,34156139261164601313984526),(878,2842945),(879,1292583126337929242),(881,3514715),(883,1044962122311065775),(884,100617260703894),(887,8412701700842472407194),(889,94904624852840169098043423),(890,80273610948720),(892,116010826260627),(893,702641815480746012),(896,3383655),(897,10588940058398791647246),(901,37783101309053563100954672),(902,2973999),(903,32342381650910976496230442),(906,1558361475721682970),(907,1040455772025577647),(908,106692315775975040398090319),(909,963853889651286094),(911,13578424996245335941165),(913,990912328974688403),(914,127006881996969),(915,601707776203323071161389383848),(918,35365286459720864111280180),(919,824258249557745814),(920,264946977058590268120166260767),(921,128105386918038),(922,118209782366361),(923,1418702609883955260),(924,126455515504777),(925,1026919683100868776),(926,37782289539703984942719001),(927,8633923006042299809964),(929,127008761110697),(931,309519165923766794971609792538),(934,133604757135541),(937,684627416971264024),(938,10551929453568162258958),(944,240188176272882659873069162527),(948,8486340029207381065789),(950,8412526041763293757582),(954,8633918497494601515146),(955,1094478076094898330),(972,1053958323832209555),(973,64986515114354246910296094),(987,1026922431410167961),(989,282280554205729115229634494482),(990,100953829121806994521063503),(992,819735405792378934),(994,837749804301860922),(996,80273610948672),(998,34156139261156903793066016),(1000,80273610948686),(1001,8966176092743229816966),(1002,14315123807345938333762),(1004,981864992377716826),(1006,80273610948704),(1007,1562766664964194318),(1009,24181431311140196295327758),(1010,86446239720617418101612566),(1011,133605831188693),(1013,133605831123122),(1014,27506087995559712257204238),(1015,539796869009287016404792639519),(1017,98967590600828),(1019,1026942225639629000),(1022,86444911401897537581735968),(1023,794830952076878642830650073119),(1024,1585388571379499040),(1026,8966176086144348250251),(1027,1094493471136735379),(1028,133605831139541),(1029,1094495119531794579),(1030,1094493471136465043),(1031,34155991687204313848209440),(1032,851282596369686674),(1037,896306371543924372040243961903),(1045,601707171445247329423250923675),(1050,7896044216647773003834),(1058,1032515441575152628214060523546),(1070,129204361732238),(1080,10551929459065653248025),(1092,15436791932),(1093,129206173704365),(1094,20771479611373918284407259527203119136),(1096,16242229462),(1097,8965959892469365686406),(1099,10551947467966604615705),(1107,130868618297737561342558240),(1114,23878683261842879380979743),(1121,589409439432289817642180869007072496451615),(1122,106390084321065885076414496),(1127,1089987120515678387),(1130,123314123386405015691821122),(1132,10588994080701652656157),(1134,123314603015258981840576578),(1135,842259452384034928),(1136,12322934001327489499206),(1137,125359158403281),(1138,3383583),(1139,2629919),(1140,1445673074652561430),(1141,8117288054694580748427),(1142,10551947470165694996502),(1143,1292568830941724704),(1144,837722313356206107),(1145,1094503917638443206),(1146,1026940026482163865),(1147,3383599),(1148,12986944725439260139551),(1149,11585037196439035723823),(1150,279803768576604364068803043350),(1151,19647258394225192691089440),(1152,1059731987518848873676346228762),(1153,1982567),(1154,584376615431939793531317059724),(1155,1094475876802961555),(1156,3547423),(1157,1058448728514674830),(1158,8523413676186657964167),(1159,1094477526137757846),(1160,309519165923712734181814820878),(1161,11806425149669892284448),(1162,14206428078128464511811598),(1163,85769423659067),(1164,3732416480631746550397719739105311),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1167,11142315338119512449038),(1168,1044962120431952007),(1169,1094477525801844870),(1170,11806479192865622130736),(1171,1062978716488294539),(1172,14020088509750529499165),(1173,10551974489564368805902),(1174,23879015370781403396653070),(1175,309504657079788838461712367642),(1176,1445688469694595114),(1177,309514328670813196232205615135),(1178,19647258394216945615552526),(1179,3121505),(1180,52174511276858908223245567086349860904),(1181,4549806655356813774617112663118893514687528970),(1182,57491443542417847953778846112267059206),(1183,3514721),(1184,2892097),(1185,1445708812874547232),(1186,24181431311148993462222862),(1187,1364634672860545038),(1188,3121439),(1189,1292586425543950368),(1190,3121473),(1191,70428452361209932601024662),(1192,3383643),(1193,2892123),(1194,119853277724753),(1195,2580767),(1196,707150362641645626),(1197,19647258430245742634549270),(1198,80273610948732),(1199,1414224295265525786),(1200,1094495120471548102),(1201,34154552733070276633559054),(1202,3023135),(1203,1035929630799093894),(1204,14362787904),(1205,14362787870),(1206,3547439),(1207,1040455771018879081),(1208,14362787964),(1209,1040432131183337622),(1210,2892119),(1211,3416445),(1212,16309330098),(1213,103366643826827),(1214,61577013501983),(1215,73449143452635238231269527),(1216,986407080079843475),(1217,824241204979908742),(1218,1062978718233223343),(1219,16242098240),(1220,1094504467595583658),(1221,19647258394225192422604814),(1222,1040432131049119886),(1223,3383631),(1224,1558361475654434842),(1225,1589814654229069838),(1226,3416411),(1227,1094503917571162290),(1228,23879015370789649801011222),(1229,29319661219454985995280398),(1230,1044962120432017583),(1231,1040432130981970062),(1232,85766269542459),(1233,968374535333167216),(1234,13577312602189237706800),(1235,19647110820264355939139598),(1236,14362239088),(1237,15369650290),(1238,14508844000472858901004302),(1239,279807093454649707523289243680),(1240,8117414155484147163275),(1241,133055269535772),(1242,103916131229862),(1243,3481969),(1245,14631010397),(1246,129206173802669),(1247,1053962721878720659),(1248,3383659),(1249,792727553399939208),(1250,2974017),(1251,86441553765684210439553055),(1252,109412398870107956041179215),(1253,7969898749689559433364),(1254,102816753819802),(1255,51684530623402246461054990),(1256,282280555164973319511150526504),(1257,1058448728514699406),(1258,2170465435547780508135207559380998),(1259,19647258394225192691040270),(1260,8633913992245169733770),(1261,1040432681274490926),(1262,986400482137440410),(1263,19647258443765338347929626),(1264,129207784136843),(1265,8929061902373466005673),(1266,1711498158918238268),(1267,129207784038539),(1268,96218408665131),(1269,8929282597447173267625),(1270,56826413324833400558870668),(1271,11585073225236054728730),(1272,8965964399368870273158),(1273,3416427),(1274,96218610188430),(1275,7416487435123968778406),(1276,14020088508102268911676),(1277,1094495120404332698),(1278,13577366650333239574576),(1279,702630265642000443),(1280,118211594215559),(1281,8412710711340798935190),(1282,34155991763778153507848224),(1283,71635164107590728847581198),(1284,73450729886136376067539078),(1285,8486326530506415587462),(1286,2028404386284037923462673126735878),(1287,1094477526070509718),(1288,1094477526070542490),(1289,1094495670428213395),(1290,14564253847),(1291,29319845722916825407553568),(1292,1094495120471548054),(1293,8296213655892576140887563882840074),(1294,1094498968963555482),(1295,747675611052908593),(1297,86446239315251122252668960),(1298,120410617782426),(1300,1094498968359362743),(1301,124807925784691),(1302,828762948898070675),(1303,264946977058585753522872246294),(1304,34156139369260888915304480),(1305,1099011915513651410),(1306,1292566082363932698),(1307,1053963273782313164),(1308,11806479192865420607517),(1309,13356005721448725102666),(1311,12986944727638752886807),(1313,134702725243050),(1314,1292586425275514912),(1315,29319698112917294823981070),(1316,10551803340134145040406),(1317,68916704768357243251392650),(1319,12765709902292852490266),(1320,29319845736440270149648410),(1321,1099011914909311159),(1322,133605830877365),(1323,936841642433953932),(1324,13577312604388663763017),(1325,13355924648406880313355),(1326,1589814654229102662),(1327,29319698112943136233275424),(1328,29319698112917294823981078),(1329,13577312604388730871887),(1330,133604757119154),(1331,1089990971155439762),(1332,7453250304037310546059),(1333,8966176068551893532811),(1334,1277985),(1335,34155991763780352463994912),(1336,1035925232752582790),(1337,986403780672577675),(1338,133605831123154),(1339,123617277192009961460531234),(1341,1035946675981140168),(1342,9039999095634050605222),(1343,309517654212968340240143351840),(1345,126454038577185),(1346,309520072249192106574746091552),(1347,10551929453568162258970),(1348,1589788262728417302),(1349,96768768655499),(1350,118761685926023),(1351,8929070911221921120426),(1352,68915671624569631903293579),(1353,11806479192865622065184),(1355,29319698112943135964528654),(1356,1035937878814163127),(1357,1562802403186180128),(1358,111225344855148633803726895),(1359,8486331036855090659496),(1360,73450582442805770187129014),(1361,111225787599529898595065903),(1362,8966176093294126874824),(1363,1044962122311319752),(1364,116009685147786),(1365,68613440138143526198296711),(1367,1062978719844090060),(1368,6863017558368784269427),(1369,96718234826095207838384153),(1370,828762948696744074),(1371,8670987639772255961227),(1372,309519165813032273038830600224),(1373,1982551),(1375,119861331779735),(1376,819708464737247286),(1377,532377691032703401500782886926),(1378,1058448728716075162),(1379,309514329630138468605683433504),(1380,842272098311438490),(1381,1094503917571096746),(1382,14020088505352482938909),(1383,100059182391311),(1384,1040449725516537879),(1385,1878069771875614780),(1386,827009236169938983353821290570),(1387,14020088496554242351149),(1388,123615100291544634567647238),(1389,27808651527870649867649046),(1390,534855082268526168386226962446),(1391,14362239054),(1392,34156139369251542462447686),(1393,11806479192865420779552),(1394,129207784677578),(1396,1657453312712507422),(1397,792729753094414482),(1398,2329486767356351424437063343924869841002446768916767563810),(1399,114859759342597481028821024),(1400,117269494144196338226946082),(1401,71032915212461105579409543),(1402,122407096840658888262115334),(1403,111611974221965),(1404,1878069771875745852),(1405,13577366650333239771216),(1406,1288114715712815135),(1407,11806208973589042167833),(1408,702587382473654287),(1409,14362239040),(1410,122105197422654854925770786),(1411,8412692690891015602310),(1412,12765709898993713274909),(1413,544757697290793403921059741836),(1414,118211594018951),(1415,827042477460455760500823244872),(1417,102816485294234),(1418,11806353092076122865689),(1419,1094503367077224661),(1420,14020088509751939129436),(1421,118761684885575),(1422,819754099772031030),(1423,8929206035155875692742),(1424,127008761372873),(1425,65289927079803932852248712),(1426,1040455773166428295),(1427,1094503917571219669),(1428,1094504467595583690),(1429,972895730301067417),(1430,117657945636953),(1431,127005405601927),(1432,96768164479022),(1433,1040449725516931207),(1434,309519165923766780675810918429),(1435,31738066224962816010682402),(1436,1058449279075868826),(1437,6510223390),(1438,37783211944482009621430304),(1440,73450287299403638893879442),(1441,8966104026352293486731),(1442,1058466873409495179),(1443,15436529788),(1444,120960977551507),(1445,127008761258150),(1446,1441237650182111264),(1447,1040450275608019079),(1448,8929066404872709161106),(1449,29319845686869884500394006),(1450,842268248410013742),(1451,1058449279075721355),(1452,101167351947411),(1453,777500098112323837167787278395),(1454,1058448728514674823),(1455,13577366650333038387277),(1456,13577366650333038239821),(1457,13355969693751284949066),(1458,1094477526137757862),(1459,98967590600816),(1460,1044962122311000233),(1461,1026942225773822109),(1462,2150183021712667094620374800023562),(1463,127008157253798),(1464,454634856505781752285016908601761049657410),(1465,129208119345182),(1466,1589821252104241226),(1467,37782916796570231252451357),(1468,8560329705972183711912),(1469,8929061901822569136274),(1470,29319845736440270149992480),(1471,8670987648019666911370),(1472,127008023060630),(1473,125358889951436),(1474,1040450275608289415),(1475,8321900591),(1476,279803768576604378913216659487),(1477,125358889861273),(1478,1094478076094660755),(1479,8597119583838906024076),(1480,5234892847),(1481,100062068351030),(1482,601707171482019217629267410998),(1483,133605830910133),(1484,1040428282691272873),(1485,846779546028318867),(1487,10551947455322220896270),(1488,968382783818088598),(1490,972895730300936330),(1491,69823878784448976383066262),(1493,103915862761628),(1494,98416425255046),(1495,8966135548799832473746),(1496,1035946125889290374),(1497,8486488680434569994374),(1498,1094498968963571890),(1499,1094498968963571893),(1501,73450582456316567458594962),(1502,8929066404873044705419),(1503,1040432681274695830),(1504,788210208669253766),(1505,15906611372),(1506,1040450824424702118),(1507,601708682971479263127449272524),(1508,1058470169796755610),(1509,127008760782983),(1510,1040450275608436886),(1511,1040455769877831815),(1513,1099011909875818634),(1514,15436791920),(1515,15436529697),(1516,15436529728),(1517,15436529742),(1518,15436529760),(1519,15436529776),(1521,12214599767),(1522,15436791990),(1523,1914091971288039472),(1524,102265051004955),(1525,102265051283483),(1526,12987070831177165439005),(1527,14630494238),(1528,119861130215514),(1529,12322934001327489499150),(1530,8043302876579119882272),(1531,4295352335),(1532,163425616307353245215308726278),(1534,837768498281513018),(1535,8412526042313250930856),(1537,846779546095444138),(1538,846779546095444141),(1540,98967590600768),(1541,6899893027719043416128),(1542,824256600088977543),(1543,981843547941068864),(1544,986399381686542483),(1545,1040455773099180166),(1546,1094503917571063974),(1547,1094503917638443174),(1548,102816753819818),(1549,101716571013289),(1550,127008760971335),(1551,995415378779332754),(1552,6862977020473640075402),(1553,842269349196808334),(1554,119857237205085),(1555,8966135551550222180502),(1556,1040455773166362759),(1557,12322906976431257542726),(1558,12322906976431257542670),(1559,8966153565944704819334),(1560,1053962723422060682),(1561,968374537145409671),(1562,73450324183863695800156299),(1563,102816149790859),(1564,1630427866926506026),(1565,1099011912359174291),(1566,684600475110727713),(1567,7969961829223346929810),(1568,1040455770549117063),(1569,96217066496030),(1570,792729753094504583),(1571,96768768532615),(1572,6936818041062713122950),(1573,115459191160925),(1574,990912328102027403),(1575,1058466873409249419),(1576,819750793317179407),(1577,842270998598623371),(1578,12987016787981905813536),(1579,1094492919300546707),(1582,12765628834750780792858),(1583,990912328639144093),(1585,1002758937318736161087940681743),(1586,13355929156955920621615),(1587,14362140702),(1588,792727551990628385),(1589,119853277749278),(1590,1094503917571219657),(1593,819738702581866553),(1594,65288783476248604570755208),(1595,12987016787981637378080),(1596,106392187177827745319534624),(1597,73146875099735434166681735),(1598,102265051635847),(1600,1035946120788467735),(1601,103916131229846),(1602,73148498570861897797746822),(1603,309519165923789313519502458912),(1604,601694174053664785228046057536),(1605,13356005721448725102634),(1607,102816082665614),(1608,1053967119656853683),(1609,129202415288454),(1611,8634098664021563957402),(1612,12765628834200420999194),(1613,13355924648408021327914),(1614,981870491076845706),(1615,819740354534367366),(1616,103366643605651),(1619,124806650757288),(1620,8412557571359201657000),(1621,1026919682631073959),(1622,8412526040113757872262),(1624,10551893420373096783894),(1625,7859263338288086687922),(1626,500184299868763656465291255862),(1627,1099011914909573335),(1628,1094495120471548039),(1629,309519165923789306371401580573),(1630,1012654900665982928595003260938),(1631,990912328102273181),(1633,1058466323049701515),(1634,68915671624569631903293594),(1636,86441406191725022686732313),(1637,1094478076094898346),(1638,1094477526137757831),(1639,68915671629080378624761991),(1640,100617059377294),(1641,85222285762590),(1643,1044962121572728967),(1645,101167351849095),(1646,96218677297291),(1651,126454306627612),(1652,1026919682631098536),(1653,968375087236792467),(1654,1040432681274720431),(1655,69823878640316744065187990),(1656,8080516174183870578843),(1657,15435489310),(1658,15436529694),(1659,127001244287006),(1660,8375664084311025746090),(1661,124806986391724),(1662,1094495120404078731),(1663,10551929462364255281166),(1664,1040455772226789511),(1665,98967590600782),(1666,828762948898177171),(1667,981870484633411611),(1668,86446239585456102966550542),(1669,119853948862539),(1670,96218407903275),(1673,98967590600800),(1675,963872585039691799),(1677,1035926881885814886),(1678,1062978719373934731),(1679,8966144560948835467414),(1680,279803768724178316658479456278),(1681,12322780866295170981919),(1682,8966176086144348250259),(1683,1094498966815842487),(1684,6442835983),(1685,828762946549137542),(1686,73450914497709894297575559),(1687,11806425149670160719904),(1688,11806208974138932191257),(1689,15435980896),(1691,1099011912090706067),(1692,197919140020263),(1693,101716973510795),(1694,23878056036510077672480790),(1698,109412398870107956040917039),(1699,7969961829223347151000),(1700,118761685672083),(1701,73450656103665879947215002),(1702,102816485187731),(1703,279807093454708262015361998880),(1704,34156139369260889183739936),(1705,1360149213027319846),(1706,129207784399023),(1707,104576695564622343550132250),(1709,14362001441),(1710,122408351372412926619615298),(1712,85769423691837),(1713,981870488190181403),(1714,1058470171944280203),(1715,279803768724178326555694850080),(1716,123315045737123898500644930),(1718,1094498968963342483),(1719,111234162421339913628229664),(1721,3579078221848289452046),(1722,309517351944682983435171766286),(1724,8966158054153451397289),(1725,846779545893945483),(1726,11806618804453869215776),(1727,986391133134307406),(1728,8117490718327281238164),(1729,66196547657538609962229900),(1730,126456320155706),(1731,23878388113937700028153887),(1733,53332555817038),(1734,106392187177829395190956064),(1735,1094492919233421465),(1736,7674566196924746129544),(1738,824242854582894622),(1740,851283145185796126),(1741,128651249950798),(1742,11843318655411913613344),(1743,6973711527561803710492),(1744,810742502202245148),(1745,1040450275608043655),(1746,544750745893543643508466991252),(1747,15435563063),(1748,12482723873),(1750,842258351462817825),(1751,1026919682966642856),(1752,8929251052458102587560),(1753,12214755358),(1755,15436529779),(1756,10551803340134145040398),(1757,601707776203323071159241900200),(1758,1022419930287661190),(1759,73450656238788712510881960),(1760,1053944574902657067),(1761,8966158069546815512711),(1762,102258474082319),(1763,128658296430698),(1764,10551974491763392094230),(1766,83570400698401),(1768,83569393803297),(1769,126456052252696),(1772,85772108308513),(1773,1094503917571096749),(1774,85768417288270),(1775,85769423954013),(1776,15704367182),(1777,1711496507435892796),(1778,10552235715935009497113),(1779,8965959893569615552647),(1780,986403780672282771),(1781,8486470663287348846742),(1782,8523418197380820164758),(1783,1022435325195247754),(1784,46849454574777929994330134),(1785,15435980912),(1787,16242229326),(1789,1058470170803527819),(1790,15435980830),(1791,8043618171433854951451),(1792,1035937327380496551),(1793,14362239006),(1795,1040455771018895529),(1797,963853890657984601),(1798,114856586921469712085499964),(1799,126458199769116),(1800,7895909108658951888924),(1801,1067482319471222954),(1802,69823878815973622005727400),(1803,842273747645841542),(1804,12987070831177367224352),(1805,702614320642777113),(1806,1094495670428688586),(1807,11584825526706189361181),(1808,11585118260681968443421),(1810,7674638251770004988040),(1812,69521167570066619963170950),(1813,15827815375332908326944),(1814,61579161247777),(1815,37783211944481459865616416),(1816,8929174493463661822102),(1817,114852565058373787260248124),(1818,100949475383920686996774982),(1819,463043377573595008880301309966),(1821,842258351797813276),(1822,13614206068893428342816),(1823,6789108968389319221384),(1824,6936682921528952782988),(1825,639009),(1826,126450683093025),(1827,66497856869826268782346380),(1828,657601420891791393),(1829,8965964399369407144070),(1830,85768417288256),(1831,788223403681267761),(1832,133605830647955),(1835,11806749441829015871520),(1837,810742502202212385),(1838,73450656243292862095245459),(1839,684590028676145183),(1841,842270998598467723),(1842,1094498968694874259),(1843,1053963273782313099),(1844,8117553800062038524103),(1845,990912328303599755),(1846,13577312604388730609711),(1847,11585393033590585540658),(1849,38884381549102805915778324874065657998),(1850,13355924648406880313391),(1851,972895731106586825),(1852,1414215499172503602),(1853,954879131560116373),(1854,460568704576237018929451892768),(1855,100953939450947229094297614),(1857,126039150752886889338339354),(1858,118761685377159),(1859,12765561280206010277919),(1860,128658296979562),(1861,126458468417626),(1862,15704342561),(1864,282280554095039643588122443799),(1866,13356496605560697380894),(1867,859185698018648258062359674903),(1868,15237960914989107077151),(1873,14630469665),(1874,97022716900882642953830431),(1875,95662813470735),(1880,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561585 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c5298135105d 0x2624594852b0442 0x58e2c9885a826b 0x16442ec813510b2) (w 0x4d627e86110c1e 0x176442c8b1910b5 0x31c72885d50a56 0xb243bb830102a6)) (q (w 0x4d41ab8365105e 0x1e8442b82bb0e82 0x13f40168133102a 0x17b455d85f102ba) (w 0x2ec0c1402d89a2 0xc4c242845d0902 0x1fb205dc52b1466 0xf8c3d0844b17ee))) (q (q (w 0x62c24e84de8267 0xd0434886250dc6 0x4fc09985d70556 0x8e411e8029105e) (w 0x1d0c52a8dbb0267 0x2ca4295822107c6 0x16440b188591312 0x20542688abb0926)) (q (w 0x215c3d088550be2 0x88409941358bda 0x36ec6ed83e30f42 0x29543a188550926) (w 0x13442f888150a56 0x4ce55d85ed10ae 0x212c1d182370051 0xe842b788f30dce)))) (q (q (q (w 0x2ec41785e1027e 0x106c138826f07d6 0x376c1f181330b16 0x14ac3a18a551b76) (w 0x20542688abb0926 0x215c3d088550be2 0xae442840bb8bda 0x302c1b88cca8267)) (q (w 0x2d9419683291b7e 0x16820aec85503da 0x332c0a182211872 0x2aec16484930eee) (w 0x8de1968d7882c7 0x97639f836f1811 0xcbc4848de50eb5 0x392c0b18ccd0e26))) (q (q (w 0x8dc12e83710eee 0x4cc41782c902ba 0x215c09a80bb10b2 0x124c3be88150f42) (w 0x13442f68abb0be2 0x62c3da40bb805a 0x4ce35189091226 0x8846458c9b1105)) (q (w 0x124c2d085211996 0x1ddc0a184d10592 0x23a448941359576 0x1c4c09a88d30f66) (w 0xc6450780e30266 0xa40dd8ccd03e2 0x4ac0a182350b42 0xfac3bb83011996))))) (q (q (q (q (w 0xb24268849306e2 0x314c64e41339576 0x2394291413592e6 0xb8c19786990622) (w 0x4ac09a80290606 0x134409987711592 0xb240e780bb005a 0x14b441541339576)) (q (w 0x383c1b883eb0eee 0x4cc55d82c90926 0xa2099c02d09a2 0x1afc1f84135854a) (w 0x1aac26c84db0b26 0x111c25a849505ca 0x146c28c8c55088a 0x17a437286f70e96))) (q (q (w 0x13dc2f88821102e 0xa4690881882bb 0x24240c5812b1a96 0x72455d882902ba) (w 0x1de41b8879d03a2 0x4cc40f84f7005a 0xa640ab41638be2 0x352c577861b0052)) (q (w 0x62435189770c26 0x1bdc37680550256 0x127451f8b7d14a2 0x58c077849901e6) (w 0x2aec05d881f09ee 0x1e7412781d10392 0xdc441087bf102e 0xb42f881330ef2)))) (q (q (q (w 0x16cc1e3820681e7 0x8cc2c98aa30267 0x198c33681dd0002 0xd9c0fe862b0c5e) (w 0x244c69782d3135a 0x1a6432789b7053a 0x20620b1c18f11ca 0x63c67f8499071e)) (q (w 0x17c440f815d1212 0x17c43ce85f11052 0x1f40f189f482bb 0x17c4628849317ca) (w 0xe0c4e28c8a83fb 0x32cc14983191052 0xd3423482211556 0x209c62889f11876))) (q (q (w 0x2e5c18285210a56 0x2c7434185e30586 0x2f940ae807d03fa 0x17c4249879d0ef2) (w 0x2d920aecabb09a2 0x14b40f681fd99f6 0x30c3748726846f 0x28a42d087eb0a86)) (q (w 0x36f212ec2c914a6 0x242c5628e0f03d6 0xb2424982370a56 0x21c43f42379576) (w 0x2aec2f6852b0f62 0xa741b7879084e3 0x75c0f388ff19d2 0x36fa15dc22106ae)))))) (q (q (q (q (q (w 0x283c4da82df0656 0x1dd450882bb16ca 0xb2439f80290926 0x2afc30343039576) (w 0xbbc5218c830e9a 0x7f40f385551b7e 0x1cfc2968303068e 0x1f411b802904e2)) (q (w 0x14f455d82c90926 0xa434c82e2846f 0x1dc40c781ed11ca 0xc446de80e31c1e) (w 0x2aec1648493199a 0x2aec12e823719f6 0x2aec12e81fd0926 0x273467442718926))) (q (q (w 0xaec3d842e3841a 0x25fc0718029122a 0x7f40eb82e30622 0x9c43bb8a110442) (w 0xb2412e853d046e 0x2aec24980f302ba 0x2ec01684d10bda 0x181c69b8b40805b)) (q (w 0x79c2aa8ca70bc6 0xafc18740f399f6 0x7f650a856082bb 0x29f430342378ae2) (w 0x36fc2b88315046e 0x3cc67d883d02ba 0x5766e2816281e7 0x8de2f8830f1025)))) (q (q (q (w 0x20ca12ecd211065 0xa4292829314de 0x20e407184f704ba 0x204c30385650e66) (w 0x2aec2e588430be2 0x5b212ec5ed107e 0x16cc4cf872900fa 0x5b6292829304be)) (q (w 0x15940b6815d0051 0x17b441f85f11026 0x93c41d87c30f3e 0x20fc42180e303fa) (w 0x37140ab415d8bda 0x5b614e85b30e52 0x164c12e815d0629 0x17c440982371086))) (q (q (w 0x2aec29588410f3e 0x15f20aec5ed107e 0x27040c7801b009e 0x1bac35189090c7a) (w 0x13dc41a85190dee 0x1d6441d88310f86 0x345c18c85931072 0x204c079815d065e)) (q (w 0x14ac42084d10be2 0x20fc3cf85211576 0x124c05d802d0bda 0x1c4a00dc02d1086) (w 0x20cc6e289c902ae 0x20ec41887c30f3e 0x14ac4208521053a 0xa42f6883f1576))))) (q (q (q (q (w 0x2ec00d81ed1086 0x17b441f85f11026 0x231441c401b805a 0x20cc6e281570dee) (w 0x20ec41887c30f3e 0x210c3738029053a 0x17c440985ed107e 0x1f0c0b6879e81e7)) (q (w 0x30820aec83b1062 0x7b4609800d1796 0x348c1f18dda82db 0x164c366849f1082) (w 0x37140ae815702c6 0x20cc0b68029053a 0x15942b88bfd049e 0x6c4218a5501e6))) (q (q (w 0x1e7c3e188311076 0x124c0168813107e 0x2ec2f68abb0be2 0x1ec415c88ae8037) (w 0x3140db402d8bda 0x2ffc0ef81b08177 0x44c01688d081e7 0x2364524402d8bda)) (q (w 0x3a1c2e086a682bb 0x26544bb833d02c7 0x246c09f864b0d1a 0x155c2ba41b189ee) (w 0x8de02c831483fb 0x2f4c69b82e3062d 0x1ddc50882610592 0x283a127c2a9018e)))) (q (q (q (w 0x379a12ec03b0072 0x18042b040338066 0x340a138cd270a5a 0x2734181c261065a) (w 0x21c40958a110eee 0xa4489869911ca 0x1e940cd82711216 0x3f4082875f10ea)) (q (w 0x333418c825d141e 0x9c642588830066 0xfac183c3710f01 0x2e94443871b08f2) (w 0x180c19788791a06 0xc6412e800d0652 0x9c40f2884b199a 0xc4c2968d268627))) (q (q (w 0x9c6666827103e2 0x32b4629824f0389 0xb244b383290bf2 0x93e106887d04e2) (w 0x1c6c1808583060d 0x15643cc84af0fa2 0x294c15488870a56 0x17e41978879195a)) (q (w 0x21f413883290c06 0x25cc014829d041a 0x212c18482c9049e 0x984650424f9106) (w 0x1c3430a4307897e 0x135a189c88304f2 0x21dc3d284fd032e 0x8841aa832b9afe))))))) (q (q (q (q (q (q (w 0x220c6cf88870626 0x1e02189c3571102 0xdc41aa88870656 0xc041ab83130476) (w 0x14842958aa91102 0x220c1648a530552 0xa40f381d71096 0x35fc5fa42a983da)) (q (w 0xd5c1b8835503ea 0xc1c3e883010476 0xaa42ec85e3195a 0x9c40f681e70052) (w 0xb24127831110fa 0xe04727802883eb 0x62c47286991a5e 0xd4c3c087a5032e))) (q (q (w 0xb2425f83550256 0x1e920cbc0e31096 0x31a43e889071cbe 0x1ce4538829d11fe) (w 0x65c110897f0052 0x212c441827106ae 0xb24127831103ae 0x32843e841f583ea)) (q (w 0xc440fa82a992f6 0x7d613882c9049e 0xd5c1778303032d 0x7d45078b650552) (w 0x65e13882c91106 0x9841718ca70cbd 0xbbc10682c91422 0x332c65081b683eb)))) (q (q (q (w 0xc5c0fa8776849f 0x33c20fac2c90622 0x8dc1874271868e 0xe845c183b2846f) (w 0x79419682368553 0x42622f810885c7 0x422132c54104c9 0x37b4296410988ca)) (q (w 0x3702181cbb508be 0x67c45b4313853a 0x17ac03a432b90be 0xd160098bd280eb) (w 0x38a21d9c3271459 0x3c5d943c7801e 0x93e180824e87b3 0x37a180c0130b29))) (q (q (w 0x6bc5b640df8392 0x27e0d4809e87bf 0xa321bbc37715d9 0x4c61a43e78486) (w 0xbb608182ec87e3 0x32e21b1c4f706c5 0x12cc63b445d8992 0x11be0a78e6288d3)) (q (w 0x7f223cc703031d 0x5743d841fd87a6 0x1e9a1e9c78d11a2 0x17b43c1889902ba) (w 0x164c5bb43d387a6 0x1dea242c44308fb 0x13c428184ed12b2 0x2954481448f89a2))))) (q (q (q (q (w 0x127663387b0892b 0x36121fec41707f9 0xea42ea44a5805a 0x41408181c48753) (w 0x376470d87648a1b 0x15ce3ef84da8a77 0x15d61af87ff1525 0x8161af82051239)) (q (w 0x20722cac5a9155d 0x6122e0c76301d2 0x16e0ad815500b6 0x2e620aacda502fd) (w 0xa20c2cb69042e 0x18cc26d45df991e 0x18be09f8c988c57 0x18ce6838a351a11))) (q (q (w 0x37a31ec9e102b5 0xb342eb40df8356 0xf8448242cd88c6 0x56e030815a87c3) (w 0x177a320c6491151 0x29b2324c07d010e 0x14c232fc1930302 0xd7c368466d85fa)) (q (w 0x1c0e4c680288d67 0x38fa386c2a5044d 0x110c3c0471b81f6 0x1cae47a8b228e4f) (w 0x1ce63da80871105 0x32a359c6b310a1 0xdac42340cb81f6 0x5fa39fc9a10ef6)))) (q (q (q (w 0x362c43b405b80b6 0x16cc2218de08e8b 0xd7c53f47998b6e 0x1624132858e8fbf) (w 0x146461e851684cb 0x103620685d08fd7 0x1fb642d84431095 0x210a3ffc3fb1685)) (q (w 0x8e42d148038886 0x2fc0dd85d68b47 0xfec25684eb175a 0x20ae70e845f151a) (w 0x35a241ac24519b9 0x21d628c851d087e 0x184457782590c35 0x22161c0837f0402))) (q (q (w 0x25dc4f98b630c19 0x23a61fa8b8291b3 0xaac5da852d1056 0x3874275812b067a) (w 0x32e2482c45f1176 0xfec06081b91706 0x4ac4fd8d1f144a 0x175429682ab067a)) (q (w 0x13c430785d90ba2 0x1a3445d845f120a 0xf246b4490592ee 0x8c62a8c771572) (w 0x24fc34c829d0886 0x241e1af8d2f0d42 0xcec029825107bd 0x241ef4967867a)))))) (q (q (q (q (q (w 0xf1412b40098cfe 0xf166668a0884af 0x253a1efc0d113d9 0x37fa33fc101065e) (w 0xd74425494f9a0e 0x194215498d8f02 0xdf61be85b49343 0x1b124dac29d0b69)) (q (w 0x95c28c46c5865e 0x1bac1c0837f0a36 0x192c47286430d32 0x27ec01549b986ba) (w 0x27b60078c2e938b 0x25ca4fac44b09b1 0x394250ac2cb017e 0x25040974a218a56))) (q (q (w 0x2c32516c519144f 0x248c5624a3d88be 0x113c2288110947f 0x317426c8021009a) (w 0x263c4a88c2d0862 0x281c2c7404d87d2 0x17fc2ad444f8b12 0x2c9c63683a08b1f)) (q (w 0x290609f84de940f 0x32a2526c601046d 0x14fc18a83170436 0x25f64be87b494e3) (w 0x239e29888e711d9 0x15a53cc00f18f5 0xa7450244a5894a 0x31c06181f4940b)))) (q (q (q (w 0x29f61648a290b42 0x201e62b8603100d 0x1cfc01482931809 0xdfc6be838306ae) (w 0x2a06481878c94ff 0x3a9c0c64a9583e2 0x1bdc6428909177e 0x2442f48c5500ae)) (q (w 0x1e0454a86fb029e 0x16411b87910f0e 0xb243c98a6d0ee2 0x2c044c54a958256) (w 0x8ec14e835106ae 0x2efc67786fb0052 0x75c3be878b03e2 0x1e4411b8a9500b2))) (q (q (w 0x2a041638a6d0ee2 0x29b415d4a818592 0x73c1208029153e 0x1e2c56483550396) (w 0x2a044bd82370efa 0x2443938b528577 0xaec0958dad1c76 0xdc07187910f0e)) (q (w 0xaee11b8a810622 0x1e0c1ba874d1575 0x2aa40fd83071942 0xc4401b82bb0df6) (w 0x383a15dc2371502 0x33ac07c8e11145a 0x1cfc3c887870622 0x28b2183c2bb0efa))))) (q (q (q (q (w 0x240c6a4878d0966 0x1e1c18382cb1366 0xaec3be873f0f22 0x2d6437c8c4b14da) (w 0x7ac0968d2a860f 0xe0469782930052 0xcf4345869914da 0x1e4418883150556)) (q (w 0xaec3bd877d0e7e 0xa2516c12b060e 0x34bc149812d825a 0x62c3b84a818702) (w 0x1bec540869911ca 0xaec3be873f0f22 0x28b4071812b060e 0x28b615d8c7d14da))) (q (q (w 0x2a563c089070051 0x1dfc3b987890112 0x1df43ca87910f0e 0x24642d680289557) (w 0x1e3c3c289bb09ae 0x10a4039858d13ba 0x1cfc3ca879100da 0x1df453687711556)) (q (w 0x1ce15d877b145a 0x10a63c6852d0929 0x33b409782ab1261 0x171412280150852) (w 0x1cfc3c8878b19a2 0x1df453687711556 0x10a611082bb0ef6 0x2a5224ac9070f01)))) (q (q (q (w 0x1dcc3c480730852 0x1dc43ca87910efe 0x1dec3c3877d14da 0x1e2424a40738576) (w 0x1e543c8877f0ee6 0x1df453682bb0ef6 0x1d32214c7710f0e 0x240c3c28e0f08be)) (q (w 0x54149878d1232 0x33442e2828d133e 0x1cc03584290052 0x1dc4555873f0f16) (w 0xaec3bd877d14da 0xf4c2b28c1680e7 0x4141558ab91366 0xc54187829301c6))) (q (q (w 0xa40f581f313b2 0x336c3c08443120e 0x29b43b880730df6 0x1e2415d877b060e) (w 0x1e443c3877f0ee6 0x1e32039c77d0f2a 0x2ae40148af30a92 0x2384483807d0746)) (q (w 0x13b41f1878117e6 0x2b1c28d878509e2 0x1e1c3bf87730f12 0x24fc34c898f0f22) (w 0x1df43ca8a930d42 0x1e1c393833718fa 0x117c02b428d8f22 0x309462585f100ea)))))))) (q (q (q (q (q (q (q (w 0x31f4146878f13f2 0x1cc3bc87910f0e 0x1a6c4bb835f066e 0xa363be87951526) (w 0x31dc04083bf019d 0x1e045f988e1010a 0x1e242788b4907c6 0x1e443c3877f0ee6)) (q (w 0x1e02067c0a30f2a 0x263c06782bb98aa 0x2a4c350893f0d32 0x1e1c3c887950efa) (w 0x15d44f78792819f 0x1bec0678785129e 0x2a4c34c868b051a 0xcdc03987790f0e))) (q (q (w 0x33e3be879506be 0x192c29882fd0fc9 0x17ac3c981750d36 0x1cc3bc87870f0a) (w 0x1df43ca835f066e 0x3ec2648a18851b 0xf4e2f88782860f 0x1de4368874f060e)) (q (w 0x1df43ca835f00e6 0xf741e94307851a 0x1444243848b0c0e 0xc1c09584eb144a) (w 0xa34039877908ca 0xf4e03a8778860f 0x339a183c30700e6 0xa418386fb165e)))) (q (q (q (w 0x1e440678293053a 0x33e3be80730ef2 0x1e4c23182c514c9 0x1de42f885eb00ae) (w 0x29b40678770860f 0x30940ec8074819f 0x1cc3bc878709e2 0xa4562878e8853)) (q (w 0xd3c1ab8d2f13f2 0x121e3be87950f22 0x25dc243892300e9 0x146c37b86ed0d46) (w 0x1cc3bc87870852 0x33c3bd8a6d001e 0xc1c4918ac88853 0x121e007877900ea))) (q (q (w 0x1e1c245c7270f21 0x12b2214c429092b 0x1d402b85d50bee 0x31405f80c70be2) (w 0x1d603987790852 0x117c4b08a0116dd 0x2dbc5464429876e 0x1dd22bac3b71402)) (q (w 0x163c49088f30b9e 0x35443c045ad8bfe 0x30542b2878f0b26 0x54c2d68ba50ac2) (w 0x1e543c8878714da 0x15d421489bb076e 0x15c3c9878d0df6 0x1de42f885eb0bde))))) (q (q (q (q (w 0x33c3bd80750853 0x2c426c407580e6 0x2e0c4b040b1949e 0x26ec05840cf87ee) (w 0xe8c01080cf0f0a 0x263c4a8843117e6 0x1e543bf87730f16 0x1e4c3c384430092)) (q (w 0x117c625402187c6 0x29b462a40b1984a 0x1a401086eb0162 0x1e0403a87910f0e) (w 0x1e4c2f880570bde 0x8603987790bd6 0x30dc14982a71185 0xa3454089fa819f))) (q (q (w 0xa4067873f0ef6 0x1e4c3c587710ce6 0x1bdc35180210bd6 0x17c402b8a6d18aa) (w 0x1df403a80730ef2 0x1d63c387810f22 0x1d42788e1d1849 0x17ac02b87930042)) (q (w 0x1cc3bc87870be2 0xa4c14e85b08043 0xa461b877a80e7 0xe0c6be85310526) (w 0x8418c877d0f2a 0x1a8449f82ba80eb 0x1e1c5368075019f 0xc1c214428d8f22)))) (q (q (q (w 0x78215dc0210652 0xc1e01083350426 0x36843c08d9d14fd 0x1e443c3832d066b) (w 0x15d601083190efa 0x15d418383330669 0xc643be87910f0e 0xa3453682bb0042)) (q (w 0x25dc4fc878e860f 0x2e6c34d8357137a 0x1df43ca879114fe 0x1bec53680210632) (w 0xf4a19ac28d060e 0xdd46d08c3b065a 0xaec18386fb066a 0xa3614680210bf2))) (q (q (w 0xc643c38d670f01 0xa34014877d0042 0xdfa146ca6d0f22 0xc643c88787019e) (w 0xa343be873f0042 0x19240c640cf94da 0x1e0453f869911ca 0x1e2c194832d0022)) (q (w 0x4ac01083190efa 0x5443b886fb14da 0x1e1c61284ed1692 0x54421480cf09e2) (w 0x1e1c61284ed1692 0x1e4a146c0cf09e2 0x3dc02b89ef1c3a 0x187c31c80d311aa)))))) (q (q (q (q (q (w 0x23e400e80ab0016 0x24fc0c6818b067a 0x1a6435088e50d16 0x1dc439f877b00ea) (w 0x1e24024814f092a 0x14043be877f0ee6 0x3094276812b0f2a 0x29b406784f10f0e)) (q (w 0x8346d0400b851a 0xaec067cc8f0a6a 0x1f8c03e80870052 0xf8c010878b0f02) (w 0x1c9c00580690ee2 0xa207bc7910f0e 0x1f8c03e8087019e 0xf8c3c584950f02))) (q (q (w 0x3dc4e687710016 0x22d43c040cf8042 0xa414e87710ef2 0x1ac1a883751846) (w 0x33c0958065139a 0x1df4010800b14da 0xcbc06f40f78f22 0xd441ba826701ee)) (q (w 0x2734005806b00ca 0x8453680cf0256 0x263c3248bf281bf 0x368453f86990f02) (w 0x1df43c88787065a 0x273400583e30632 0x8453680cf0256 0x2c428d40f78ee2)))) (q (q (q (w 0x352416880b18916 0x1a8449f85f100ae 0x273456486030f0e 0x8453680cf0256) (w 0x1bea146c0f70ef2 0xa46d081e1090e 0xe0c6be8a7f0526 0x273406f80f7051a)) (q (w 0x1df453680cf0256 0x1e4a067c0210632 0x27bc27184e516b6 0x842fc812b02b2) (w 0x1dec3be873f0016 0x2c402b40df819e 0x1a8449f87870be2 0x1df4067873f06fe))) (q (q (w 0x2032058c0210632 0x37c05840f7868a 0x17ac02b879301ee 0x1a2c30185f90be2) (w 0x33c39f837f0d32 0x1de401083190efa 0x14345d040b194da 0x31dc1d18e11174a)) (q (w 0xf8c301879111c2 0xca41968da10016 0x24fc34c898f034e 0xcbc3a78b150d42) (w 0x8418c87870162 0x1e043be80cf0e7e 0x3642a38b0e8043 0x1f543c786a51476))))) (q (q (q (q (w 0x13fc1df849707f6 0x238463b8c250a02 0x24fc3c0844318aa 0x1a844c789c1136e) (w 0x29b403a86990d3e 0x1e5400583e30042 0x1dfc3c487870f22 0x8601b8bce8017)) (q (w 0x1d6489894118ed 0x28ca058ce130b15 0xd7c34e40cf8bee 0xbfc17e892e81bf) (w 0x3de1af80df11da 0x1bb20acc0e914c1 0x27b2146c769120a 0xaee5d785d70182))) (q (q (w 0xe5c260845714f5 0xc1e73b8a7a85a3 0x13c4284828d0a2d 0x2e0c1fa88d11c3a) (w 0x21fc22188bb0966 0xaec2968bdf0bde 0x17ac01f833708be 0xa3617b85f100ae)) (q (w 0x271462a83e314b9 0x1b0407d81451506 0x13c41ca85110ffe 0x32e44158a7b0746) (w 0x14b41468a1912c2 0xcdc43f82bb0886 0x17c402b845f17be 0x22bc2f5803f05ee)))) (q (q (q (w 0x17c402b82d10bde 0x22ba146c5eb007e 0xcd62f782bb9c8a 0x27e415082f912cd) (w 0x2b1c1bf8aef1a5e 0x17bc45c8bdf06be 0xbdc1468e8b09ee 0x1a8c313897710ae)) (q (w 0xcd462a86f70dda 0x2344457844309ee 0x17bc43f8e8b17be 0x391a146c2f7051a) (w 0x1862167c2cf1022 0x22343e443458bfe 0x1bd435c86970032 0xea430343d392ba))) (q (q (w 0x10a622f80a68753 0x10ca243c1ef16b9 0x13ac1f184f105d6 0x200427342eb89de) (w 0x1f8c47283e30dd6 0xbae175812b031a 0x290a198c33105e9 0x36c198448b8486)) (q (w 0x125619783108663 0x34a24bc2e712e5 0x7b408642b7856e 0x2a4c36e8a4e8a1b) (w 0xd341338cf88a2f 0x14d60f6828919da 0x215410982a51951 0x15d612181ed0512))))))) (q (q (q (q (q (q (w 0x15d466d80891a55 0xb1e0f6890b058e 0x2fc2af89e10f91 0xb1c4b98ac50a6a) (w 0xca460442c78486 0x7b41448c1b054a 0x265c4c3453599da 0x1f2406181ed0672)) (q (w 0x30e4b98535048a 0xe46198c15130d 0x30e0f689730186 0x322229ac2a51811) (w 0x14941448c410436 0x9ac4c4421b83da 0x86c10b8daf1812 0x215460b852b057e))) (q (q (w 0x2eb210dc0c303da 0xb9c5bd8cdb106a 0x7b442a873b057a 0xa94163821b0186) (w 0xb1c10d815f133e 0xaf42fd8b7a8abf 0x57c2af82451b5e 0x30c16381ed10aa)) (q (w 0xcb439d42bd8436 0x149414482e70472 0x30c10d8987057a 0x30e3fc81ed10aa) (w 0x304c21b8981181d 0x30c42c81ed1096 0x86e3fc87170746 0x214438e80d910bd)))) (q (q (q (w 0x216c425821b131e 0x149412681c50c0a 0x1f414180631796 0x149c373856510b2) (w 0x213a06cc7f90186 0x1a042778443014a 0x12a43d0885f10a2 0x7b44258c130202)) (q (w 0x149c42d80e30e2e 0x2dec00687f90186 0x2764009806700d6 0x30c0f6882f01b2) (w 0x381c62340d98ff2 0xd246548a711892 0x215406c82350686 0x30c29386e703da))) (q (q (w 0xce460940d98ff2 0x21541948daf1516 0x1c5c4b9803903da 0x149c06c8ced0986) (w 0x304a06cc7f90186 0x243425381ed0206 0x3644cf80c30a4e 0xb9c29a421b8ff2)) (q (w 0x61410d8bbf12e6 0x7b429380d90512 0x33b206cc0c30ff2 0xa9c60482bf0652) (w 0x86e06c87f9054a 0x63c0c9817b0329 0x164c2be87131212 0x984131885b10be))))) (q (q (q (q (w 0x884292885919f6 0x30c50a87a100fa 0x25cc05b80f901c6 0xb2c19c8c130a42) (w 0xa2454580d90f92 0x86c59781ed051e 0x40c3e440d98ff2 0x15341a8421b820a)) (q (w 0x15f41f1822109da 0x33b2126c5931476 0x305401f42618556 0x13cc27a87d484c7) (w 0x141c5c18bc68507 0x2ed401f42bd8a12 0x5d60ba803e858f 0x273a19cc5d7007d))) (q (q (w 0xd0e2c4858b07c6 0x234a21bc9ed007d 0xd7c19e44a787d2 0xdbc65344c3827e) (w 0x14d60448a688a0f 0xfa2a6c19908f9 0x117c01f455f9312 0xafe15f803e88bf)) (q (w 0xfa161c2c3007d 0x178c01f42c5858a 0x15f62e9803e8aeb 0xfa2c5c5d1007d) (w 0x14ac01f45ad8baa 0x1746491803e8a57 0xfa293c5b90a4d 0x173c01f45cb8b96)))) (q (q (q (w 0x17262e4803e8b9f 0xfa236c5b908d9 0x116c01f445788ae 0x11ae2dc846a88b7) (w 0xfa232c465007d 0xb2401f446388c6 0x174e2f0803e8593 0xfa165c2cb007d)) (q (w 0x16e429745d593f6 0x175e514803e8a5f 0xfa2f0ca1d007d 0x283c01f45e394d6) (w 0x17ee3a6803e8bf3 0xfa31cc5b9163d 0x1f9c01f464991e6 0x1ae6404803e8d3b))) (q (q (w 0xfa1e1c3c3007d 0x258401f46dd9652 0x1c9e5ad803e8df7 0xfa1d2c3a5007d) (w 0x284c01f474d9016 0x1da65dd803e8e9f 0x2dea3b9cbb7007d 0x2e5c01f477b8b72)) (q (w 0x1e262dc8bbc8f07 0xfa3c7cb95007d 0x2e3401f4793984e 0x1f9661d803e8f2b) (w 0xfa3f3caa5007d 0x32dc01f47f99972 0x2026666803e9003 0xfa405ca53007d)))))) (q (q (q (q (q (w 0x2d9401f480d9996 0xc16182803e9023 0xfa42acbaf007d 0x243c01f48c399fa) (w 0x240e696803e91e7 0xfa1f5c3eb007d 0xf5c01f43dd87ba 0x241668f803e87af)) (q (w 0xfa483cd27007d 0x35b401f490d9a4a 0x248652a803e921f 0xfa2d0c5a1007d) (w 0x2b2c01f45af8b5e 0x7660ec803e9247 0x36c2497cd8f007d 0x16e444849318b72))) (q (q (w 0x25862dc8df69123 0xfa4c3c5b913c5 0x399401f49899412 0x1136226803e9367) (w 0x32124dec5b91c61 0xfc401f49cd8b72 0x273e72e803e87e3 0xfa4eece51007d)) (q (w 0x370c01f402b8056 0x27b64f8803e93c7 0xfa4f7caa1007d 0x387401f49f1962e) (w 0x2826725803e93f7 0xfa507cd4b007d 0x284401f4a13978e 0x57e2dc815e9423)))) (q (q (q (w 0xfa178c5b905e1 0x16e45474a159b7e 0x19a6334803e943b 0xfa233c5b908cd) (w 0x16e44f548939126 0x25fe4bf803e93d7 0xfa514cc17007d 0x65c01f47778eee)) (q (w 0x2116422803e832f 0xfa0fac1f5007d 0x16e45a8424f849e 0x28ce2dc8a66945b) (w 0xfa181c303007d 0x42401f445d88ba 0xce019803e8213 0xfa4bcc979007d))) (q (q (w 0x29d401f425d84ba 0x20ae415803e9487 0xfa4e2c9c5007d 0xb3401f47ff8ffe) (w 0x1036206803e859b 0xfa1e2c3c5007d 0x10a401f4205840a 0x2886510803e8853)) (q (w 0x29e2503ca07007d 0xea401f4a538b72 0x28fe51f803e8753 0xfa402c805007d) (w 0x16e44674a199432 0x201e403803e8b73 0xfa168c2d1007d 0x33c01f48cf94fa))))) (q (q (q (q (w 0x28f651e803e819f 0xfa3e9c7d3007d 0xaf401f4997932e 0xaf648b8842807f) (w 0x1e8441786f310b1 0xd7c1be46f3909e 0x245e45988b702d2 0x1e563ca824b06a1)) (q (w 0x263c02683c11855 0x146c2c986eb1aa2 0x20744148827105a 0x205c3df881f1032) (w 0x30c2026c5e70bd6 0x12cc3034a5588be 0xa9c152801494cb 0x257e313895e94cf))) (q (q (w 0x1042099c1330b69 0x110c52f4411888e 0x20a471a881894d3 0x2140c84a6b904e) (w 0xa4205881494e3 0x20520b8c17114eb 0x20a40b8882704d2 0x1a8c4118b83105a)) (q (w 0x146437689770dee 0x1de426487570346 0x5c640f84b309e2 0x2c243e087231039) (w 0x16f44a88c37165e 0x2fb41498b3d0dd6 0x20b41b585830a06 0x5c43bc84b31b6e)))) (q (q (q (w 0x207c3ce84c90a76 0x29d44144171902a 0x20b45f686f70d46 0x13243ab881f0346) (w 0x5c60b887790966 0x189c2df8e210f39 0x2fb428186f7167a 0x12cc0d1882d06ca)) (q (w 0x207c0b888130ef2 0x5c4264875682e3 0x68e2f4805682e3 0x2e0c235417182e2) (w 0x6040bf841d017a 0x11fc0b8814b1046 0x5f420e8b82817b 0x11fc05e836f1cf6))) (q (q (w 0x52c4118cbf18be 0x13145b540bd82e2 0x5c441181a3017a 0x68a05ec1a30992) (w 0x2b443e042698992 0x60409581470316 0x5c406b8a3300f2 0x386437b89091b6e)) (q (w 0x2f440e882d1706 0x35e411881f0966 0x5c406b80791615 0x67426088231706) (w 0x207c3ab85e900ae 0x107665a802881af 0x2df441483e31a5e 0x38bc30888150b7a))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc35184f706ae 0x11ae70c86ed12ee 0xa4c0eb8b8f0ac1 0xe4c13d827f0746) (w 0x16340148221010e 0x2064221804d130a 0x109420c84271052 0x2e0c23580d711c6)) (q (w 0x1bac6db896d131e 0x20b427b8e190dee 0x1d5c0ce85e900ae 0x208c05e881d04d2) (w 0x1363ce881f0966 0x2f666484b91489 0xdca06bc2151029 0xfa436d421584ce))) (q (q (w 0xaac2d642698b26 0xdce3418b3884f7 0x3552235caf90d35 0xf445e2447f8a56) (w 0x1b6e2c8858c8983 0x34bc14e8be70d3d 0x2774060890491c7 0x2e0a3b4c769058e)) (q (w 0x261622f8a251046 0x146a522c4431051 0x207c06b8a4514ba 0x261437d83a31032) (w 0x13ac2ea84f107c6 0x2a245f6498588be 0x1de4095879d105a 0x38c06b8c5f09d6)))) (q (q (q (w 0x207c259845f0962 0x297641187690df6 0x12c401781ab0131 0x62c0c680e300fa) (w 0x1bac472879d01ae 0x1fe422e84b30a32 0x14443c7841f084e 0x2614095814b029e)) (q (w 0x208c3b4845f01ae 0xbe40f869d09e2 0x206440f8a4514bd 0xe8c3c787f90966) (w 0x13ac52e83e3029e 0x35c3b4802f13f6 0x14b2017c45f1046 0x208c25883b711d2))) (q (q (w 0x1fe44fd802f08be 0x1bac63c8818884f 0x1e740c588e5103e 0x1fe4259842701c6) (w 0x117c275812b01ae 0x2b3c4ec87f4884f 0x2064181892d00fa 0xf4424483a107ea)) (q (w 0x12c450c85ad0746 0x76405f80c50f3a 0x4ac03484270f82 0x35c4fd84eb07c6) (w 0x9ea0ecc45f1046 0xd9459e833d0bb2 0x9ee41680d71026 0xedc3fa8b5d0a59))))) (q (q (q (q (w 0x35c1d1838f159e 0x28045a986311032 0x1d340a781bb0f3a 0x1de44e2812b04f6) (w 0xbc22f8b6b0fee 0x1bdc313844309e2 0x208c0ec881f18ee 0x131406b84b31032)) (q (w 0x2b34416427b9052 0x29242c8864b12ee 0x204c3ce87790b1a 0x1f0466187ff1186) (w 0x13c406b84e3017e 0x286407187f903b2 0x103a1e8c45f04f6 0x146c28c8c550976))) (q (q (w 0x20a2207c6eb0e82 0x20b4207898f11c2 0x13c406b88171042 0x20642bb83a303b2) (w 0x1bec29583bb077a 0x6ec07d875707c6 0x2eb42d685d9005e 0x28641e885d507f6)) (q (w 0x207c22f827b0ff2 0x2424524879c87a3 0x13c406b860f0e96 0x1de41b28a1901c6) (w 0x14b41d8882d16d6 0x208c13d86fb005e 0x12c3ce442783b2 0x109c2ec85ad0556)))) (q (q (q (w 0x205c3df88211026 0x207c5b5877908be 0xbc29683b1105a 0x764411827b0df6) (w 0xa443fa41d987a2 0x230c1f180651332 0xc043ce87c114e6 0xf44296855903b2)) (q (w 0x1fe4017845f01ae 0x286407186fb0746 0x15a017c81904f6 0x76641185e91706) (w 0x75c13e829d1029 0x25b43fa8acf0ac2 0x9ee06b8c770dee 0x9ec1d18acf0869))) (q (q (w 0x110c6db87f50bfe 0x207c63b86eb131e 0x206425980d71052 0xf8c3418c1084f7) (w 0x29ac52f87c1103a 0x156c14983a3186e 0x164c518856513fa 0x209c2938c290a2a)) (q (w 0x26dc375898f0886 0x20644148c770de2 0x36f41b943d181ae 0x90c6aa84870f7a) (w 0x31dc375898f07a2 0x20646db88290886 0x12cc267882d01ae 0xe6c1ca881f02e2)))))) (q (q (q (q (q (w 0x5c40d4827b03b2 0x5243e0404d809a 0x94c1184373828a 0x31742e3833d0682) (w 0x18743378ac11d0e 0x1bac072862712a2 0x110c63b8a610dee 0x206404280811052)) (q (w 0x4fc06b88170f7e 0x204c0d184c90eae 0x207c139879d009a 0x3632118c27b0966) (w 0x8c448d88e50dd6 0x1e7440f80d70966 0x2052118c04d1026 0x10aa1e8c0d71526))) (q (q (w 0x259c1fa85bf13ca 0x39a2213c821104e 0x149c46c858f07c6 0x1e421385770b26) (w 0x205457f835f0542 0x1d5c139882d07a2 0x189c0b885090992 0x1a8c41486ed12ee)) (q (w 0x68c5c9851d0dee 0x12cc06b81d904f6 0x8c440e8db7103e 0xdca026c04d1026) (w 0x13420b86ef068a 0x9ec1ca88231b6e 0x8c440e81d902e2 0x8443b6404d8346)))) (q (q (q (w 0x76629e839882e3 0xcb41948cfb1c29 0x27fc42f41d983b2 0x21c3d742318e7e) (w 0x14f408f80290686 0x179c68d427b8a82 0x1b9c0e981cd03a2 0x14fc29e85eb1046)) (q (w 0x25e435b89aa8687 0x414529434583a6 0x74429e82488733 0x200455742498a82) (w 0x1b9c68d85ed111e 0x74c1248343068a 0x7442a181cd0a7a 0x9262a0853f073a))) (q (q (w 0x14c428c831914c9 0x1d2c3a486a3127e 0x227c27b817913f2 0x346c2f6888f1002) (w 0x22b429f85430a7a 0x30243f9835f1182 0x20f40e881d3039a 0xe761a18249117a)) (q (w 0xd0c1ce86e70689 0x22321a2c53f0a7a 0x22f41a2802902f2 0x14cc41e87f30492) (w 0x74c0e68c0910d2 0x92646088ad03a2 0x40419784c905e1 0x244c3118aa2868b))))) (q (q (q (q (w 0x150c30383190fe6 0x74c0e68c090a7e 0x23221cec8c103a2 0x31dc37889b71546) (w 0x22f40bc839d0966 0x22b443e844304f6 0x734604829d0492 0xa446081d103a6)) (q (w 0xdac4f6878a82f3 0x21f43f9836306ae 0x22ec4008c29113e 0x208c2f885ef111e) (w 0x47c1a188bd1016 0x15042a1853d02f2 0x7440e981cd1812 0x47e12488c1115a))) (q (q (w 0x146a0bcce490fb9 0x4fc36f41cd96ea 0x1a40be41d191da 0xc2c2d0405f80be) (w 0x74e0d488ea80d3 0x8c6118873f105d 0x92645481d1108d 0x9ee0c9805f14d9)) (q (w 0x217a1a1c28d030d 0x216442d882f08fa 0x12821b1c77d10a2 0xc3a1cec51d12ea) (w 0x29441643d18632 0x35c40f881d1026 0x11b401544278f3a 0x47c5c18c3e890f)))) (q (q (q (w 0xe6c28484868913 0xe8608f83a08943 0x292a267c11f11e9 0x47c00b44e3823e) (w 0x5608f8014802f 0x2e0a008c11f0021 0x47c5b54533823e 0x14fe08f8b8a8a7b)) (q (w 0x2e9a2a0c11f0e75 0x47c6544543823e 0x171e08f8cc48b1f 0x280a311c11f199d) (w 0x47c4824631823e 0x1a0e08f8ce88cdf 0x194234ec11f1261 0x47c4e74651823e))) (q (q (w 0x1b7e08f8a0e8d6f 0x1eda377c11f1425 0x47c08d473b823e 0x1cfe08f876c8237) (w 0x9da3a4c11f1429 0x47c6d74277823e 0x1db608f8a908e9b 0x32aa079c11f01e5)) (q (w 0x47c583478b823e 0xaa608f82a88f1f 0x281a1f0c11f07c1 0x47c01f47af823e) (w 0x1ede08f8a66807f 0x1da2395c11f0e55 0x47c0b84769823e 0x5c62f88056823f))))))) (q (q (q (q (q (q (w 0xdfa3dec45f00ad 0xddc35887f594ee 0xdde14c87410d32 0x73c1948623046d) (w 0x208e51d88728fef 0x219a41ec5f110c5 0xe1c5204869833e 0xe1c241487d8712)) (q (w 0x17bc43544838712 0x212443487a2911f 0x88c1b3813290d3 0x229c38e83810706) (w 0x164c38989c10d46 0x1f2c1c583871476 0x21cc2f7886f053a 0x98a434c84910d2))) (q (q (w 0x6dc34183b703d2 0xe8420d8247047a 0x1e0c1e186b9059a 0x21b429585f110c6) (w 0x1fec43485eb111e 0x21a6470886683d3 0x223e51d87110d96 0x1da42958e7510d9)) (q (w 0x26544f9887d10ca 0xe1c1c28d230d8e 0x17ac3d188310716 0xbdc3fd81e90686) (w 0x21a20f4c861107a 0x2384430483d8d92 0x120c37086c910d3 0x21bc1c3838510e6)))) (q (q (q (w 0x14ac23f87688907 0x1c443658868913f 0x21cc44f886d1476 0xe1c1c2848310ca) (w 0x17ac43782f70716 0x17bc43585f110c6 0x208a0f4c86703d2 0x238436389f30716)) (q (w 0x120e1c2838710ce 0xe8422dc45b1485 0xfec34b81f11696 0x1d0c490826507ea) (w 0x120c436852b089a 0x218c2f6886b10c2 0x120e43781e9102e 0x1d0c34b83fb04c9))) (q (q (w 0x17ec599852b089a 0x21a60f4881708be 0x1e8c4188dc90efd 0x1a5c07188050ffe) (w 0xf6422f88671762 0x29a234bc1e9102e 0x1174259875d034e 0x21241c383850ff2)) (q (w 0x69e437848310ce 0x1a5c3aec82310d9 0x1b3448484830716 0x219c47086c713e6) (w 0x69c1c2886f070e 0x69c434875c834f 0x1b1c4f984830716 0x21bc1c3886711c2))))) (q (q (q (q (w 0x14ca0d3c861070a 0xe1c0e6448387ea 0x4ac3bb41cd8712 0x13dc0e6438986ae) (w 0x219c43984431ba2 0x21944248735032e 0x205c164886f034e 0x223c43641cd83d2)) (q (w 0xe142f6886b0a56 0x21cc437838b070e 0x205c0e688cf10c6 0x73643081a703d2) (w 0xe1443e883d0dc1 0x20c40d38865070e 0x1e8c4378861039a 0x7361ae8e1e834f))) (q (q (w 0xd760d385e710d5 0x138e1fa84e309d5 0x2e04328853d07f6 0xb6414e886e8d2f) (w 0xe1469180870d9a 0x21243d1819f070e 0x21840f4881710ce 0xe1c1c2899885b3)) (q (w 0x219c42487a3033e 0xb6616c80e310c2 0x1c742c08d0d0b6d 0x110c363898f13e6) (w 0xe14437886111c2 0x7b4433838b070e 0x15dc29386e70aca 0x1fec0f48817034e)))) (q (q (q (w 0x21ba1c5c35d05b2 0x1b34430875d91c2 0x1dde4338387070a 0xe161c383850eb9) (w 0xb5443782071349 0x1d341c0835b0706 0xa3c418815f0526 0x1f2c03e899f1216)) (q (w 0x21243d1819f071a 0x1a8c1c5886d0a8a 0xe144c7871d0eee 0xb643fd835d03da) (w 0x69c0f4881710ce 0x1504149863482bf 0xc64173832d0706 0x63c0718973177e))) (q (q (w 0x21243d1819f02be 0x7a440b81ed10ce 0x21b41ae82d90ff6 0x1ddc48486a30716) (w 0xb8c341415f90c2 0x144451b41a78fee 0x20409e818c83d3 0x57c0728cbc827b)) (q (w 0x47c1b786de85b3 0x141c36f411f8422 0xf0402a81108423 0xe3c52380a9004a) (w 0x110c0438b8911fa 0xb8c008405582be 0x202410982188223 0x256a10cc0110066)))))) (q (q (q (q (q (w 0x260c0cd83d101c6 0x168439a8753036a 0x4ac6de86bd0f92 0xb240a3814b0286) (w 0x5bc1b783710432 0x59e406835702ce 0x6320b7c2a51889 0x188c0db421991de)) (q (w 0x150a173c247047a 0xbb617684610206 0x115432883f50741 0x2e1459981f10982) (w 0x263c08b8cb086bb 0xe8208bc08711ca 0x2d240a8438588aa 0x2f04753415189da))) (q (q (w 0xe1e03e87d10d7a 0xe2e48589d303ed 0x1cfa03dc1ab00f5 0x90c4e98c231626) (w 0xb9c4d18314871b 0x6da1e8c1fb048e 0x116406a44c188c6 0x142c240863081ab)) (q (w 0x120651a818a88b3 0xe7a283c5711451 0x16861ab88b713da 0x188e1d087af1799) (w 0x13062568b4f0981 0x2d3c1db85ff0c91 0x188c22b84ac8c6b 0x248400a46238f5e)))) (q (q (q (w 0x141a324c52b0e86 0x14ac4f3801514ae 0x18cc2b988368a0f 0x2fdc47187388ae7) (w 0x29b4118894f0ae6 0x15941678b731376 0x72c2ba8b790afa 0x192442a844b0a0e)) (q (w 0x162401485910842 0x91411f8247138a 0x4c4f0805d07f2 0x14ac311841b0442) (w 0x130423180ce80bb 0x106c31a805d036e 0xb1a02ec52b0c46 0x174461866f0176))) (q (q (w 0x14ac31a86230836 0x2ee27b8a5080bb 0x33e44a801b11b5 0x57c0c78c630315) (w 0x1306264876a859f 0x1472088c7f70221 0xeaa10ec6cd043a 0x26cc0dc43ab82be)) (q (w 0x17bc02b802f058e 0x2ac2283c5ed0bce 0xedc13145739a0a 0x22ca2bec635006e) (w 0x1dac41487391256 0x66c0c545898f6a 0x323c08f885b0256 0x1e442b085890052))))) (q (q (q (q (w 0x278c41483b7112e 0x2a3208fc7b50ed6 0x22cc2ff84f713ea 0x192c4ca83b70ac2) (w 0x220c1f488db023e 0x38c01880ff006e 0x47e2be88d3114a 0x13dc5be84c91b99)) (q (w 0x112c5a788db0966 0xfa41db811f0962 0x22cc2be88d3114a 0x386446d411f9106) (w 0x1ff42c4c8e50dd6 0x12cc26487b5033e 0xa445988a510b6 0x18ce4be885a8c47))) (q (q (w 0x18d61b8823d1439 0x1bd41968329002d 0xf4611e824707a2 0xedc0f881051741) (w 0x17ac6f988290c93 0x229405d88da8ea7 0x12cc225845f1166 0x7d425784b10256)) (q (w 0x15f45ef825d020a 0x14ac55b40bb8ea6 0x18423a9c2471246 0x6946b0818d1292) (w 0x167a3aec8db0f6a 0x1d740b28aef082a 0x25dc3218d610fd2 0x236c51c82010c96)))) (q (q (q (w 0x239434c8b4d0f22 0x1bd20b2c7b5031a 0x59220ac14d029e 0x1a645a6875d04b2) (w 0x5963da818d11ca 0x2cf42ec85bf0b59 0x13c446d804b06ca 0x12cc29983f502a2)) (q (w 0x22fc3f48013095a 0x210c06380c5017e 0x1e444598199029a 0x9660af87b5028a) (w 0x22545ea85e91441 0x377c28c425984b2 0x167e47286eb06cb 0x2bfc19f82010459))) (q (q (w 0x1a8c31382030702 0x1bdc1b2420382be 0x39c42d82bd0406 0x4ac45f87e90146) (w 0x1e440cc814d1086 0x62a101c7b5028a 0x12b425982030b3e 0x31c05f812b11a6)) (q (w 0x1ed40a287910332 0x1b42101c8b304b2 0x22ca116c85b057a 0x22fc3f488db0096) (w 0x210c15987910f6a 0x20a40af814d028a 0x189439c8db88097 0x28846e0833f0d22)))))))) (q (q (q (q (q (q (w 0x1e4442187b50256 0x216c0d2814d057a 0x12b20d2c029028a 0x17a444a82030982) (w 0x6960d280c7017e 0x179c22682590a59 0x22ca101cbdf119a 0x6663c887b50332)) (q (w 0x17c444a84c91431 0x12c414822d0ed6 0x2fc09581a512e6 0x80c3da814d018a) (w 0x14ac200404b828a 0x113451284ef018b 0x696025801308ca 0x225423089a30a85))) (q (q (w 0x20a40d285e90407 0x3120d2c04b0026 0x11943b485d5144a 0xbdc2f885eb112a) (w 0x3160258013034a 0x2f545ef8df30d6d 0x80449c41a58096 0x1a8c313838106fe)) (q (w 0x17a41018828845b 0x3140d242038bd6 0x12c0098202818b 0x9543ba4203834a) (w 0x17c452a889484b3 0xce429582591052 0x3c10185d108ca 0x3140d2804b0026)))) (q (q (q (w 0x1e440cc815c801f 0x22cc59687ea8097 0x12e02587b4818b 0x18c20aecbeb02c9) (w 0x255c0e6419981f6 0x250c29841a59b92 0xcbc55a41cd89ee 0x21c2101c2cb0026)) (q (w 0x201c44a8b2d0b12 0x216c0cf82030ed6 0x22cc3da800f114a 0x20a42f8889484b3) (w 0x3ec25642b384b2 0x265420384dc857b 0x2b6c5a9864b0d9e 0x12ec25e84f70316))) (q (q (w 0x3ec3b588db033a 0x28c25984ad01c6 0x22cc3da88a5117e 0x3c15984630926) (w 0x3a42c4818a8147 0x132415e42cb833a 0x118c05182cb0ed6 0x229412c88290566)) (q (w 0x28e45987b5001e 0x275212cc4630195 0x57c30e42b382be 0xd960af861e8597) (w 0x1aaa200c15f1435 0x57c357440782be 0x13760af87d48983 0x195a2c4c15f0d61))))) (q (q (q (q (w 0x57c309459f82be 0x185e0af86168c27 0x1cb2172c15f05c9 0x57c5b8461d82be) (w 0x14160af85048c3f 0x2b62318c15f15e9 0x57c5fc465782be 0x1aae0af8d5c8d23)) (q (w 0x2232357c15f1ad1 0x57c49d46b182be 0x1b3e0af8a0c8d6f 0x8221c8c15f0721) (w 0x57c0ab420982be 0x34e0af80d282af 0x1b62011c15f0045 0x57c46a46d982be))) (q (q (w 0x1d760af88dc8e5b 0x95a208c15f0821 0x57c43a425782be 0x1dde0af89b88eeb) (w 0xada141c15f0505 0x57c20742b782be 0x57e0af8376881f 0x1ed2067c337019d)) (q (w 0x2c142f982fd059e 0xe044428aef06fe 0x124c01487e9117e 0x15141ab885b059f) (w 0xfa408b87b486ef 0x220c01484d10c46 0x216c1678d611412 0x47c29588d306ee)))) (q (q (q (w 0x45e27b84d10a8a 0x26242f18afd0f69 0x14b41e380bb0376 0x1a9a05dc11717be) (w 0x112c2ec84db0712 0x45e27b85d71016 0xf8c1f486dd11a5 0x1bfc53b885a859f)) (q (w 0x160434181d503f2 0x1fa445f82210476 0x7e64e088d306a2 0xb3c0fc82470abd) (w 0x37ec46941f98b22 0x7e21bbc3e307d2 0x1a9c1ab8a4f0256 0x112c2c585d90c16))) (q (q (w 0x1bd4441837716fa 0x20a45ef85ef023e 0x2ec3c182cd022e 0x242435184f709a2) (w 0x25dc37589510dee 0x33c46d8e190dda 0x166410082a28177 0xd5c308838106fe)) (q (w 0x47c42d879515de 0x317409585f1112a 0x220c5ef847f11a6 0x2ec13982551052) (w 0x1bb4351895112ee 0x13dc70c86f70dd6 0x13443f488bf11b6 0x2ec716885a8177)))))) (q (q (q (q (w 0xf341ab834e819f 0x16b446d85d909ee 0x216c4148d47063e 0x237c08bc76b1b9a) (w 0xf4425341f9951a 0x65c50880291332 0x38c46f81f904aa 0x12ac2568a8d0746)) (q (w 0x192a0fcc7b51b9a 0x234c65883e90d6a 0x38c08283d10f6a 0x260a151c2550052) (w 0xc5c25780670076 0x118c22582a303ea 0x95a01dc1970592 0x28e41c0851b0c8e))) (q (q (w 0x1e4434d86ed0dca 0x4ac0b385af09b6 0xec4068a1106ae 0x22fc16488db09ee) (w 0x3734259885b0fd2 0x8ba01dc44b1c16 0xe0c615825302be 0x1a8c364870f162a)) (q (w 0x1b94370895103aa 0x130426c86710dfa 0x234c20283e901a6 0xe8c1d8805d0742) (w 0x12cc3f488bf095e 0x13dc18f84bd0976 0x1bd402481070a8a 0x20a422b84630896)))) (q (q (q (w 0x382c01d88db17be 0xcdc42d8dcd0ed6 0x13447058bdf023e 0x284201dc8830076) (w 0xdd4110815f82ce 0x724071824f122a 0xe941e281d70396 0xa418c88091022)) (q (w 0x59e42d819b04aa 0x414127862d1961 0x794700422f81c6 0x8bc18b84af1416) (w 0xa40cd873902ce 0x2f7c12a82c910b6 0x7d20f2c7b51106 0x8be117837f0c8a))) (w 0x1222151c4150cdd 0x19bc512810501fe 0x1bbc00f08be 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(3,31738066279019207557824551),(4,18943649122957368540276134029824450600),(5,1277980),(7,14698045552),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,1053922586415644778),(13,562999987039322144),(15,411078048925822023393198867443441444667426),(16,127008760848519),(17,1022662088029581465168818470943),(19,127242025229758921382625287),(20,1425454),(21,121510666362994),(22,8486484176278743638048),(23,986406528108871734),(25,842273745229897842),(29,522467219468821130265733324889),(30,71032767692543465094471831),(31,8523391177982414659698),(37,5755947162527412404246),(38,119309226369078),(40,827043686533867342118183862342),(42,153825078034754829045910159355506726273055),(43,1753174),(44,102816619585687),(45,544759510679549847462585991314),(46,1058472920454709362),(47,8117481711128026448011),(52,559614792110191595643278082162),(57,765690009562390577),(58,279803768576604373966018437152),(61,62871669594187904865878152),(72,102814740209757),(77,129207784398987),(79,65289668897444495090720903),(81,80821755969562),(82,309514329630138465305336471574),(83,8117553796211801292946),(87,1040432681274703918),(88,129207784415402),(89,15827815375333176762400),(90,127242468005662085500534803),(92,39216688545572550453213186462837874828),(93,56521488429089210382352416),(94,240186664709775253519741476889),(97,1058472918306521134),(98,12987471681782182281295),(101,64987511238522682488291475),(103,6899595755504054001752),(105,15052993577442018426905),(106,64987621918987124745617555),(107,12214255649),(108,127005874454574),(111,86745039536134485736423450),(112,121508719665298),(118,117659959230487),(121,70729023460508926341406892),(123,309512515282083773737479692314),(132,8080624247379177029746),(134,842273746773524627),(136,102816619528327),(137,126458468679770),(139,294039692281846613399790546137680842596443),(141,547222696003848361992449523848),(143,69823509831537705486270576),(145,66496823744058005826723980),(150,96767426256942),(151,96722588789153246367678496),(153,7464206541237453734074509424951330),(154,11879686190),(158,10551947481160811274251),(168,8117553791813754781834),(170,66497783078335928956305556),(171,8782530966035846037480816169443342),(172,240186966941122062539573903385),(173,981886983751221391),(174,460560846853674537453625802766),(175,842273747042017394),(177,517286689366230118061172669833153459150879),(178,386271146091111965913837158414),(179,4665417253727139539183267016286222),(180,15704367200),(181,128657223237738),(182,69823804974938738677637293),(183,788225053955506311),(184,1753143),(186,1032479775902164654429017956383),(187,8486497689285307326664),(188,80273610948641),(194,1040455770481967273),(195,126456320933946),(202,10470228001),(203,102816619053134),(204,8154429269961918849171),(208,85767141990461),(209,1753203),(210,29318849468124207614500886),(211,842273747176349831),(216,2535585955985303143781221217329166),(217,1058472370967634059),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(225,14905419600110310195234),(226,95117554827398),(227,99515601338502),(230,309514329630138468605683499040),(232,27506087995559712257204246),(233,8117274542246364086411),(234,194621209362531),(236,1040449174083395756),(237,10846928735012546469894),(238,10847144912192706764806),(240,96768768680071),(242,69521204589657751945084953),(244,8634062631376791371932),(249,828762948562706567),(250,842273745968218226),(251,1035927981128999046),(252,35893517124248853252432887625984778331),(253,968376736571383955),(254,15637995687),(257,100615582802034),(258,309519467786282299260091490318),(259,31738066224965565326655522),(260,37480722275694266527842348),(263,91280762078642418556985386),(264,562081301574764766021884788850),(266,103916332548273),(268,19647110820264355939172366),(269,968374535333167168),(270,1069686582993754852333218693134),(275,129204428857483),(278,71946777714161043026866710741162213408),(279,2397584670460901643574700667139311738175086606),(280,12483526717),(281,10994736881380184383498),(283,102816686727334),(292,539798076754199746246133145622),(293,842269349062525062),(294,7708211984171665776226566818062434),(295,6936818045460558168178),(298,102816619552880),(299,3166841946426044148029137236295895989476368410),(300,64986330538815023928729714),(302,896319142465953906),(304,1040432681274695731),(305,1058472919313989746),(306,1058470170803470504),(308,309519165923762285324668370958),(310,264946674421302465400494309390),(312,8080525187430506422427),(314,1059696320886729280101571313679),(315,8080516178031825715357),(316,11142342363015744405542),(317,990903528384978977),(321,14315123814493904920648),(325,792729752825872427),(326,15435522103),(337,66196621566108245106245744),(340,968390481808908423),(343,129207784300683),(345,264949393471234821048244518918),(347,16617317561419300461217300369379508230),(348,37782510941182860168790047),(349,15435874337),(350,972895731106128019),(351,100617462112370),(353,102816485367922),(354,99517816004722),(355,1017933926738837618),(356,102816619585650),(357,1823976541990764550),(358,1017931725836279922),(359,71335146266497111399456843),(360,126458267345010),(361,14508844018487257410486286),(364,15089589791725851959306),(367,117657945956491),(369,102816619503751),(370,7707625168855826912316079257256008),(371,71031291813405979613388946),(373,542281209391555010140188172302),(374,8080642278821660410003),(376,70125667499463421895819379),(384,1053962721878532243),(385,70730241089731879131857010),(386,115461271756914),(387,1035946675981140177),(390,828762947891413043),(393,8633913931764177690667),(402,6775032974612055878588697816588302),(405,8321769503),(408,9002857884217955819673),(410,15435489313),(412,124258908258418),(417,126456320933943),(418,1044953323332116595),(425,842259452384034894),(430,581901642010853752857947226247),(433,8633913981794037268512),(434,1841990940500246534),(441,8080493645739030790198),(443,8080642262876124233840),(444,7362824205291480153206371719323709),(445,1022604971449958754996294475818),(446,34156139261156903793131568),(450,986406530055766216),(451,80273610948623),(453,71032878246906568029356166),(454,1058448728514576526),(455,34155733468823776454246414),(456,14351832620417824284678),(457,12322785372643577421855),(460,7932937721842857205875),(462,240186967199498103152342990870),(463,85770296361021),(464,14228750536),(466,69520134538887693346340978),(468,73753035258635561605455986),(469,2028456387322359838346022978994186),(471,12027736550504451858438),(473,100617461899411),(481,1058472920455127154),(483,8486470650642897944723),(486,37783211921949166198521888),(489,579400069269878802641844559904),(491,986406529921523826),(492,1035948325248360595),(493,53198934889711962890010758),(494,1049459124130234482),(495,56826413324833400894414988),(496,39216931939441972540383522010923368584),(499,1058448728581857422),(501,8670816494190054449266),(503,7343049349592778218679346689310730),(504,8080642274973436698738),(505,12175328519691929477130),(510,128657491894475),(512,1012721393541430119660534218762),(515,1787984033285242952),(517,96718677764131256539545629),(518,9003069578142340046962),(519,560806112226162714636802317919660936527897),(520,2292159902540046377447467346436130),(521,12986944727088460570656),(522,986391133134307440),(525,129207784546474),(526,500184299868538469886584078382),(531,8043618185728982695958),(532,66499000721085074328666226),(539,1035946121862733938),(550,1017933924591100018),(551,581900130225930512271197724686),(553,12470512451469814947858),(555,118211795902578),(556,995415378846384278),(557,124259512524914),(558,986406526162886770),(559,120410953375858),(561,118211661160562),(562,120410684416114),(563,69521278381151396816289907),(564,12987485171139580911648),(565,1445724207648178236),(566,981901281160478835),(567,986391134678147211),(569,114856586921469712085499963),(572,279803768244540444497489870862),(574,309519165923789306921090285597),(575,1058472918575865970),(576,18136064199188913963876374),(577,1058466323519693003),(578,309519165923789306371334471709),(579,8154442783510117376146),(581,1103511113872875695),(582,4685689757393953241241532473016346),(583,542278794823679445675146977338),(584,73752592532275843088703636),(586,100617260572822),(587,8523229028602338467990),(589,10551785325185745502233),(590,15436791838),(592,8154429270511741804690),(594,1035947775425462304),(607,842273747041968275),(608,1824012830304206920),(609,94905288935630121780789279),(613,7859141725703172726934),(615,119311441690777),(619,309519165923766780676683456544),(622,1747451636638908488),(625,581898317464849823625718743178),(642,247617025508246573941046968348),(643,1017933921571094631),(646,8523238035801190350995),(647,3023201),(650,127008761045161),(651,2535541388329872973888874172645402),(655,104580717454738217274826811),(657,1288112508703596570),(658,1040432681274704047),(659,15705333875),(660,118211795427475),(661,129208120270962),(662,15705358563),(663,15436898419),(664,11806479192865622130720),(665,14564384972),(666,7453272829182474403979),(669,85772107784223),(670,121510733349021),(671,14564294809),(672,98968060395688),(673,8523382168583801094294),(678,309519165923789306921090277405),(687,1062978720179241074),(692,111225344855151933546684487),(693,12802603372845937917984),(694,1621353597059530792),(697,6863017558367844589683),(698,16443154546),(701,1878129693648601148),(702,1058472920454586482),(705,4612122915974116933661),(706,819738705199775883),(708,1837523629186318408),(709,134155586912370),(711,842273747646120104),(714,1058470171877408940),(715,309520072839559989372977274906),(718,1661872248266997774),(719,1769969634775760968),(720,6899870487177092399165),(721,1058458625931337901),(722,130307832676494),(723,15906717868),(724,15906472108),(725,7969817691493806317718),(726,134154512908402),(728,96768432914478),(732,950359589014364275),(736,8043600154838469697559),(738,11745468555),(739,6899906535768945041562),(740,134705409843314),(741,134705409581170),(742,86441110935733452277014553),(743,124808731189362),(744,842271545871089778),(745,16443416690),(746,986406529451376754),(747,1017928977057505394),(751,102815948193838),(752,1017933926604423282),(753,8670811988389457387634),(754,309519165923793816569373777949),(761,1751962934055714870),(762,990894732291956769),(764,842273746773524594),(765,115461003321458),(772,8670879537986022883467),(777,1751918947952836614),(778,1630431714545877034),(779,1769933346462318598),(780,1044962121572802695),(781,14315123789751604543522),(782,4317051569790144544820),(783,55497419007053436558229603100800909382),(784,15089887040847405711394),(785,65894464024299267087532111),(786,3514655),(787,3547451),(788,309519165923766794971811274812),(789,279803768724232379098615513114),(791,104576031409769848825667615),(792,14942272545964605792262),(793,917537),(794,71031291804397131225342067),(795,118477903405421912725274630),(796,8043753311868605218931),(797,3449113),(798,8670987648018525937810),(799,3318043),(800,1053962167894270027),(801,3416349),(802,1445740694684819470),(804,127008022913159),(808,986399382491603098),(809,1950141653927059470),(810,14794739135668052885538),(811,15089702383366206349318),(812,1801502529956790326),(813,1765473732937826358),(814,1837531326975754294),(815,990895282450432033),(816,3186983),(819,3350823),(820,115461137514610),(821,3219755),(822,96718677547955176427749399),(823,986406526230118514),(825,34155069282441135797829663),(827,3481903),(829,34155991687194967395319822),(830,86441553765684210439544854),(831,8597223188624259342489),(832,1245217),(833,98967590625448),(834,128651249950750),(835,968375087236817043),(836,10588940058399664103456),(837,3383611),(838,3416379),(839,972895731307700371),(840,17531121683048928624328710),(841,3121467),(842,3350845),(843,71032915284528044258312342),(846,819754099772031091),(849,3547457),(850,3187015),(851,14020088509750865256508),(852,3219811),(853,14942425704640249831496),(854,3219787),(855,15053106169082507141192),(856,2535581007247792759326507889188896),(857,37782473903561930608689177),(859,555396320233986056471815510634630555992074),(860,124259244089458),(861,3187019),(862,80273610948638),(864,1035908187906162790),(866,127005875183751),(868,3481935),(869,3514703),(871,247605841542286926641138581510),(872,2398346975798534291481),(874,123616834470152191827386402),(875,874040981626041832441477595162),(876,30226429398166602210934808),(877,129206173646957),(878,1062978720179503218),(879,6936818041063652671602),(881,3514715),(883,1044962122311065775),(884,100617260703894),(887,69823546729544850863652978),(889,94909310897861863928119343),(890,80273610948720),(892,116010826260627),(893,986407080079966322),(896,3383655),(897,1040432131048849454),(901,37783101309053563100954672),(902,129204361732235),(903,32342381650910976496230442),(906,1558361475721682970),(907,1040455772025577647),(908,106692315775975040398090319),(909,7932928700348475007112),(911,13578424996245335941165),(913,990912328974688403),(914,127006881996969),(915,777500097263769101223275757627),(917,64987289796530653948436616),(918,15052993577442018517068),(919,824258249557745814),(920,264946977058590268120166260767),(921,128105386918038),(922,118209782366361),(923,1418702609883955260),(924,7516577807),(925,101716369694873),(926,37782289539703984942719001),(927,810744151738220686),(929,127008761110697),(930,119853277749326),(931,309519165923766794971609792538),(932,8043744285425212391538),(934,98967926169768),(935,990912325082046578),(937,1058472918575571058),(938,10551929453568162258958),(942,15053052125886106181711),(944,240188176272882659873069162527),(948,8338914727845095194738),(950,6899906535768945041547),(953,1017933926738862194),(954,1010265462141132823407404638240),(955,47688082829932397421023843468236267546),(957,6863013045421294633075),(961,124257364779122),(964,6899902034917157068915),(965,98967590600871),(967,977393279460065414),(969,8338896710697739272306),(970,6936818041062712983666),(972,13577857542692421771312),(973,64986515114354246910296094),(987,98967926202507),(989,282280554205729115229634494482),(990,120410684145750),(992,819735405792378934),(994,837749804301860922),(996,80273610948672),(998,34156139261156903793066016),(1000,80273610948686),(1001,8671010163816297185394),(1004,981864992377716826),(1006,80273610948704),(1007,37782916774043986778521632),(1009,24181431311140196295327758),(1010,1098981675721973874),(1011,8671014676764995158130),(1014,6510223424),(1015,539796869009287016404792639519),(1017,98967590600828),(1018,8296297847301297351307029624668192),(1019,102816619602055),(1020,986407080079450226),(1023,8670956121169920614514),(1024,1099002568590942322),(1025,837722862441324602),(1026,8670956105778502656114),(1028,842274297670066290),(1030,846779546565165170),(1031,34155991687204313848209440),(1032,842274297670320242),(1037,896306371543924372040243961903),(1045,8670960626972531286130),(1050,129204361674891),(1058,1032495794575179479080858001434),(1066,8338874179505261527154),(1070,129204361732238),(1090,64475265903537215234865257122017591328),(1092,15436791932),(1093,129206173704365),(1096,15436791923),(1097,6899897520321339637874),(1103,71032915284528045936205938),(1114,23878683261842879380979743),(1121,986406527370879090),(1122,106390084321065885076414496),(1127,8338910223695779127410),(1138,3383583),(1139,309512515282083774287235506198),(1142,10551947470165694996502),(1144,837722313356206107),(1145,842274297670189170),(1147,3383599),(1148,12986944725439260139551),(1149,11585037196439035723823),(1150,279803768576604364068803043350),(1151,19647258394225192691089440),(1152,1059731987518848873676346228762),(1153,71032472544640484764606578),(1155,1017916332539568242),(1156,3547423),(1157,1058448728514674830),(1158,8670956105778502721650),(1159,1017933924859535474),(1160,309519165923712734181814820878),(1161,11806425149669892284448),(1162,14206428078128464511811598),(1163,70725702582641667231645744),(1164,3732416480631746550397719739105311),(1165,10551947470165694996494),(1166,86441775180659589822799886),(1167,11142315338119512449038),(1168,124257096343666),(1169,1058472919582457970),(1170,11806479192865622130736),(1171,1062978716488294539),(1172,14020088509750529499165),(1174,23879015370781403396653070),(1175,968374537346556018),(1177,309514328670813196232205615135),(1178,19647258394216945615552526),(1179,3121505),(1180,52174511276858908223245567086349860904),(1182,57491443542417847953778846112267059206),(1183,3514721),(1184,2892097),(1186,24181431311148993462222862),(1187,1364634672860545038),(1189,1292586425543950368),(1190,3121473),(1191,981886983817388059),(1192,3383643),(1193,2892123),(1194,119853277724753),(1195,2580767),(1196,707150362641645626),(1197,19647258430245742634549270),(1198,80273610948732),(1199,1950152650922614810),(1200,15435980878),(1201,34154552733070276633559054),(1202,3023135),(1204,14362787904),(1205,14362787870),(1206,3547439),(1207,1040455771018879081),(1208,14362787964),(1209,1040432131183337622),(1211,3416445),(1213,103366643826827),(1214,7516725281),(1215,56524071293057989585592434),(1216,986407080079843475),(1219,6863017558368448749683),(1221,19647258394225192422604814),(1222,85767141957691),(1223,3383631),(1224,1558361475654434842),(1225,1589814654229069838),(1226,3416411),(1227,1058472920119394418),(1228,23879015370789649801011222),(1229,29319661219454985995280398),(1230,1044962120432017583),(1231,1040432130981970062),(1232,71334740861516985543000203),(1233,968374535333167216),(1235,19647110820264355939139598),(1236,14362239088),(1238,14508844000472858901004302),(1239,279807093454649707523289243680),(1240,8117414155484147163275),(1242,13577312604387119996975),(1243,3481969),(1245,14631010397),(1246,7785363769252576936051),(1247,1053962721878720659),(1248,3383659),(1249,792727553399939208),(1250,995413728706117746),(1251,86441553765684210439553055),(1252,109412398870107956041179215),(1253,7969898749689559433364),(1254,69521278376613707965841523),(1256,282280555164973319511150526504),(1259,19647258394225192691040270),(1260,8633913992245169733770),(1261,1040432681274490926),(1262,124255217016946),(1263,19647258443765338347929626),(1264,129207784136843),(1268,96218408665131),(1269,8670951602178338660467),(1270,6936818041062914310258),(1271,68312278770055771986509938),(1272,1053963273782337650),(1273,3416427),(1275,7416487435123968778406),(1276,14020088508102268911676),(1277,990912328974811250),(1278,13577366650333239574576),(1280,118211594215559),(1282,279805884528870633537433624608),(1288,842273747041992818),(1291,29319845722916825407553568),(1292,986407080079573106),(1294,6936818044912748806259),(1295,747675611052908593),(1296,1058472916428152946),(1297,86446239315251122252668960),(1298,120410617782426),(1299,106696226800973937059004448),(1300,1058473471284396146),(1301,124807925784691),(1302,6899902032168378056819),(1303,264946977058585753522872246294),(1304,34156139369260888915304480),(1305,981904029939548275),(1307,1053963273782313164),(1308,11806479192865420607517),(1309,13356005721448725102666),(1310,986406525491798130),(1311,71031291772857637833588850),(1315,29319698112917294823981070),(1316,10551803340134145040406),(1318,128105655492774),(1319,12765709902292852490266),(1320,29319845736440270149648410),(1322,8634062633022300176498),(1324,13577312604388663763017),(1325,13355924648406880313355),(1328,29319698112917294823981078),(1329,13577312604388730871887),(1334,1277985),(1335,34155991763780352463994912),(1336,10551893411576601034759),(1337,986403780672577675),(1339,123617277192009961460531234),(1346,309520072249192106574746091552),(1347,10551929453568162258970),(1349,96768768655499),(1350,118761685926023),(1353,11806479192865622065184),(1355,29319698112943135964528654),(1356,1035937878814163127),(1357,1562802403186180128),(1358,111225344855148633803726895),(1359,8486331036855090659496),(1361,111225787599529898595065903),(1363,1044962122311319752),(1364,116009685147786),(1369,96718234826095207838384153),(1372,309519165813032273038830600224),(1376,819708464737247286),(1377,532377691032703401500782886926),(1378,1058448728716075162),(1379,309514329630138468605683433504),(1383,100059182391311),(1385,1878069771875614780),(1386,827009236169938983353821290570),(1387,14020088496554242351149),(1390,534855082268526168386226962446),(1391,14362239054),(1392,34156139369251542462447686),(1393,11806479192865420779552),(1394,129207784677578),(1396,1657453312712507422),(1397,792729753094414482),(1399,114859759342597481028821024),(1400,117269494144196338226946082),(1403,111611974221965),(1404,1878069771875745852),(1405,13577366650333239771216),(1407,11806208973589042167833),(1409,14362239040),(1410,122105197422654854925770786),(1417,102816485294234),(1420,14020088509751939129436),(1421,118761684885575),(1424,127008761372873),(1425,65289927079803932852248712),(1426,1040455773166428295),(1429,972895730301067417),(1430,117657945636953),(1431,127005405601927),(1432,96768164479022),(1433,1040449725516931207),(1434,309519165923766780675810918429),(1435,31738066224962816010682402),(1436,1058449279075868826),(1437,6510223390),(1442,1058466873409495179),(1443,15436529788),(1444,120960977551507),(1446,1441237650182111264),(1447,1040450275608019079),(1449,29319845686869884500394006),(1450,842268248410013742),(1451,1058449279075721355),(1455,13577366650333038387277),(1456,13577366650333038239821),(1459,98967590600816),(1465,129208119345182),(1467,37782916796570231252451357),(1471,8670987648019666911370),(1472,127008023060630),(1474,1040450275608289415),(1475,8321900591),(1480,5234892847),(1481,100062068351030),(1484,1040428282691272873),(1487,10551947455322220896270),(1488,968382783818088598),(1493,103915862761628),(1494,98416425255046),(1496,1035946125889290374),(1503,1040432681274695830),(1505,15906611372),(1508,1058470169796755610),(1509,127008760782983),(1514,15436791920),(1515,15436529697),(1516,15436529728),(1517,15436529742),(1518,15436529760),(1519,15436529776),(1521,12214599767),(1522,15436791990),(1524,102265051004955),(1525,102265051283483),(1526,12987070831177165439005),(1527,14630494238),(1528,119861130215514),(1529,12322934001327489499150),(1531,4295352335),(1534,837768498281513018),(1537,846779546095444138),(1542,824256600088977543),(1545,1040455773099180166),(1548,102816753819818),(1550,127008760971335),(1551,995415378779332754),(1552,6862977020473640075402),(1556,1040455773166362759),(1557,12322906976431257542726),(1558,12322906976431257542670),(1560,1053962723422060682),(1561,968374537145409671),(1563,102816149790859),(1568,1040455770549117063),(1569,96217066496030),(1574,990912328102027403),(1575,1058466873409249419),(1578,12987016787981905813536),(1582,12765628834750780792858),(1583,990912328639144093),(1586,13355929156955920621615),(1589,119853277749278),(1593,819738702581866553),(1594,65288783476248604570755208),(1595,12987016787981637378080),(1600,1035946120788467735),(1603,309519165923789313519502458912),(1608,1053967119656853683),(1609,129202415288454),(1611,8634098664021563957402),(1615,819740354534367366),(1619,124806650757288),(1624,10551893420373096783894),(1629,309519165923789306371401580573),(1631,990912328102273181),(1633,1058466323049701515),(1636,86441406191725022686732313),(1640,100617059377294),(1641,85222285762590),(1643,1044962121572728967),(1654,1040432681274720431),(1656,8080516174183870578843),(1657,15435489310),(1658,15436529694),(1659,127001244287006),(1661,124806986391724),(1664,1040455772226789511),(1666,828762948898177171),(1669,119853948862539),(1673,98967590600800),(1678,1062978719373934731),(1680,279803768724178316658479456278),(1681,12322780866295170981919),(1684,6442835983),(1685,828762946549137542),(1687,11806425149670160719904),(1688,11806208974138932191257),(1689,15435980896),(1692,197919140020263),(1693,101716973510795),(1694,23878056036510077672480790),(1698,109412398870107956040917039),(1702,102816485187731),(1703,279807093454708262015361998880),(1704,34156139369260889183739936),(1705,1360149213027319846),(1706,129207784399023),(1707,104576695564622343550132250),(1709,14362001441),(1712,85769423691837),(1713,981870488190181403),(1714,1058470171944280203),(1715,279803768724178326555694850080),(1719,111234162421339913628229664),(1721,3579078221848289452046),(1722,309517351944682983435171766286),(1725,846779545893945483),(1726,11806618804453869215776),(1727,986391133134307406),(1728,8117490718327281238164),(1729,66196547657538609962229900),(1731,23878388113937700028153887),(1736,7674566196924746129544),(1738,824242854582894622),(1740,851283145185796126),(1741,128651249950798),(1745,1040450275608043655),(1747,15435563063),(1748,12482723873),(1753,12214755358),(1755,15436529779),(1756,10551803340134145040398),(1758,1022419930287661190),(1760,1053944574902657067),(1762,102258474082319),(1763,128658296430698),(1769,126456052252696),(1774,85768417288270),(1775,85769423954013),(1776,15704367182),(1777,1711496507435892796),(1780,986403780672282771),(1781,8486470663287348846742),(1783,1022435325195247754),(1784,46849454574777929994330134),(1785,15435980912),(1790,15435980830),(1793,14362239006),(1798,114856586921469712085499964),(1803,842273747645841542),(1804,12987070831177367224352),(1808,11585118260681968443421),(1810,7674638251770004988040),(1813,15827815375332908326944),(1817,114852565058373787260248124),(1819,463043377573595008880301309966),(1822,13614206068893428342816),(1824,6936682921528952782988),(1825,639009),(1830,85768417288256),(1835,11806749441829015871520),(1837,810742502202212385),(1843,1053963273782313099),(1845,990912328303599755),(1846,13577312604388730609711),(1847,11585393033590585540658),(1849,38884381549102805915778324874065657998),(1852,1414215499172503602),(1853,954879131560116373),(1854,460568704576237018929451892768),(1855,100953939450947229094297614),(1857,126039150752886889338339354),(1858,118761685377159),(1859,12765561280206010277919),(1860,128658296979562),(1861,126458468417626),(1862,15704342561),(1864,282280554095039643588122443799),(1866,13356496605560697380894),(1867,859185698018648258062359674903),(1868,15237960914989107077151),(1873,14630469665),(1874,97022716900882642953830431),(1875,95662813470735),(1880,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561585 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac08a81610a31 0x126c32688e50c76 0x67c18f80e90da2 0xb240828316822b) (w 0x45422e876a82c3 0xddc095814b0f22 0x1fe425988b310b6 0x117c50081611052)) (q (w 0x1edc61b41158f6a 0xe8c4cc80291626 0x25f408384cf0956 0xf8c50888830f6a) (w 0x13bc51280e31186 0x45420a82a30dea 0x456007845f10b6 0x183c3c8835713d9))) (q (q (w 0x1ce423b80291252 0x1d04615843f0db2 0x2b7437089510d92 0x236c08584f709b2) (w 0x124c45f80bb0076 0xe8c31988b310b6 0x234c1f483a1080a 0x115c44183bb00ba)) (q (w 0x229425784ad0896 0xb2439a4161822a 0xec40f2876b17be 0x2f7a0b0c4af02c2) (w 0x12bc0b0811f04ba 0x12cc05d4161822a 0x22cc08a88a502c2 0x327c08b41618c66)))) (q (q (q (w 0x2ec08f81610076 0x4544528bdf1166 0x155430341178c66 0x1edc3c18c190aea) (w 0x92c0448c370522 0x47c08b80fb0dea 0x45e08a816117be 0x45c25980cf1165)) (q (w 0x188a067c115114a 0x45e0678883022a 0x11c42c882cf09b1 0x146c21f86d905ca) (w 0x26544bb86eb0826 0x1ed4658864b11ca 0x38c24988bf0216 0x358c051410b89ee))) (q (q (w 0xec3da810703f2 0x2ec44188db0216 0x2f7c08f88b30c66 0x5840678029022e) (w 0x196201dc115114a 0xc840b386550a8a 0x24d41178201052a 0x1ed439c83570336)) (q (w 0x40412780290ed6 0xec17b8255020a 0x216c0b080e31106 0xee24987e9117e) (w 0x307a051c2f70685 0x67405e40bb890e 0x33e0e78634817b 0x1fba016c02d00ad))))) (q (q (q (q (w 0x17ac40a410b8a76 0x20b42a6881e822b 0x45e41388130ef2 0x1e843dc840b0ee1) (w 0x36dc3b48be4823f 0x59e2f6805682c3 0x1da20cdc45f09d5 0x179c468419d859a)) (q (w 0x7e60cf885e83cb 0x12b2117c32b0f71 0x3a4124425d8992 0x1dbc3dc822f0896) (w 0x2d3c1db84c90962 0x3a12151c82d168e 0x7ac18a89d90c06 0x190415142cf801a))) (q (q (w 0x2d1c1db84b108be 0x2762151c887059e 0x341518031006e 0xcb461085408063) (w 0x2e8415f8315006a 0x2d1c0828c3303d6 0xc600680310afa 0x263c13e854f0869)) (q (w 0xa8e394871d12da 0x152c2a4894704f9 0x1942151c2a30b6e 0x4ac10c42cf8292) (w 0xb2418c8b871c6e 0x211c0cb808710be 0x75c5c389ac8657 0xcac479881101c6)))) (q (q (q (w 0xcae4238197010e 0x1f41f38ea7032d 0x1a6447287b9031a 0xd5c133812b06fe) (w 0x217c11e83eb1422 0xcdc19580288687 0x202412783108657 0x264419c43778592)) (q (w 0xa4c1f3852d0c82 0x22a44ca86990702 0x11bc030864b11ca 0x12fc095895d0316) (w 0x38c4bf83571422 0x2024188837719da 0xe26195885f0592 0x2ec445486411321))) (q (q (w 0x25cc44c81eb0606 0x38c07589510bf2 0x4ac1bf895b0d32 0xd0c1a68a1106ae) (w 0xcb43f9876f046a 0xe2418c8329065e 0x221c195885f0592 0x1eea181c22f0f72)) (q (w 0xc32100c20104a2 0x1a641bf833d0632 0x63432588e50d1a 0xcae1f68a5a84a3) (w 0x14e19d80530679 0x1ee219dc52b10a9 0x14fc09441f983f2 0xc9c17a41298666)))))) (q (q (q (q (q (w 0x110c17542f581b6 0xcce2c98d50864f 0xd0e27b894b1235 0x2d3a1c4c2451a39) (w 0x81a1dbc0ff0992 0xe0c63b82dd0792 0xf1634c86eb0702 0xdb21e8c497177d)) (q (w 0x34c15b8695037e 0x6fe07384f709ea 0xebc1f286a509b9 0x1bac4c784350866) (w 0xdfc14f81bf0a36 0x63c073810f0706 0x1a8c484813d1236 0x110c6b984bd0976))) (q (q (w 0x15b41048a62837f 0xf121f2c2a1053e 0xe042db85b504b6 0x2394002869907ca) (w 0x1a94382818d075e 0x13742cf84f709aa 0x10cc61684130a36 0x1b3437b8729086a)) (q (w 0x110c25e84bb037e 0x30ac10485b4800b 0xdb20dfc6cd0e52 0xe0c190810f11da) (w 0x6fc35189090702 0x16dc4b2818a821f 0xb641b2856d0272 0xebc08781bd0382)))) (q (q (q (w 0x167c35286950e0a 0x13e427a828301a6 0x110c25e84bb09ee 0x43e00280850102) (w 0x6f628d89531279 0x2d606680b50c99 0x33609e82d90315 0x29dc0e18ad71269)) (q (w 0x25dc472869915de 0xb2a0e0c18f0c96 0x39c15b420981ca 0xdb64ce802884b7) (w 0xebe73f89550869 0xf96427813f105d 0xa21f3c6170c6d 0x17ac40f43ed853a))) (q (q (w 0x10562f580d68827 0x16b20fcc4f703f1 0xe82162c2c50aea 0xfdc32844718762) (w 0x121e1fc888a88ef 0x1a02244c4c90d01 0x84c3a644978082 0x35a24dc28f0522)) (q (w 0xaec34085ef065e 0x125c07f8127169e 0x1a0426481930d02 0x11840a284e881ff) (w 0x125c6268178892f 0x2e0224bca6d01fe 0x17ac15d80d70202 0x14f40a489c50bce))))) (q (q (q (q (w 0x29b434080ff02f2 0x133c4e544a7892e 0x129c07d80d10a7a 0x29b434084970a12) (w 0x60406d8214892f 0x12aa253c06f03a6 0x25c1e784a709c2 0x133c1d080450132)) (q (w 0x1bc03283f71b06 0xfde53686810326 0x142429e80450e55 0x5fc1748154897f) (w 0x34423080cb097e 0x3fc0c983f702f2 0x5e2065ca6d0d02 0x125c0658149028a))) (q (q (w 0x1362065c0ff14da 0x1b1c4ca862f17de 0x11b20a2cc2b07d2 0xe6c20f84230246) (w 0x3740e981788247 0x48c1d084590d1e 0x40453680ff0326 0xe6c22441558d02)) (q (w 0x554063846d02ff 0x10e40a28e8d00ba 0x390c0658ea31b52 0xf3c07f83bb0746) (w 0x128c22586810202 0x556340810104ba 0x3ec25485eb0675 0x3fc1dd815501ae)))) (q (q (q (w 0x11b20e9c681079e 0x11241cd8123018e 0x64c0e984ad00ba 0x3fc1dd8a6d0d02) (w 0x48e0658489079e 0x29c41be82a10d9d 0x5a445982f9044a 0xcf419f88ab0f56)) (q (w 0x74e1f4835f149e 0x4fc26989f90f69 0x3ec0bc804903a6 0x26544bb84ad01c6) (w 0x1b1c22589090c4e 0x3a3461581450d9a 0x8bc1af84890246 0x3a8c6d486810872))) (q (q (w 0x3fc1d18e430196 0x12aa091c15501ae 0x74e2f5815588ae 0x31d212ec2870051) (w 0x2563db80951a76 0xfa40fb855f1d19 0x4ac03384df050e 0x464224817d0842)) (q (w 0x25404b8043008a 0x390c34081930112 0x33da0fbca6d00de 0xa1e3da8bef0c52) (w 0x1a6449282f90985 0x192c472829d0d1a 0xa8430d42e98cfa 0x3a3448b8613044a))))))) (q (q (q (q (q (q (w 0x248c17c82ad0562 0x29c4261833f00ce 0x2424313817d00be 0x7dc04b86e50232) (w 0xba40148089012a 0x4fc3ed88ab1166 0x8bc1af8287033e 0x64c31c80bb0146)) (q (w 0x390c0658ea30872 0x1243408b2b01ae 0x3fc0bc8a6d00de 0x112c25780e31b52) (w 0x74c09184890956 0x48c2448b2b01ae 0x3ec25740bb8d02 0x1a0409184890176))) (q (q (w 0x5f406384ac8177 0x272c04983a1083e 0x34407d81931646 0x3a340fc87308127) (w 0x1a0424480928247 0x40408a409394da 0x456065846d095a 0x108408a86dd0245)) (q (w 0xf3c1dd83a1082e 0x36a434084390746 0x32c4288e431d46 0x3fc04980bb0f42) (w 0x18a474641158912 0x16c21083570dba 0x11408c83a100be 0xa403e8095012e)))) (q (q (q (w 0x1b94484867d0322 0x64c11784f71d0e 0x21447218ea31b52 0x2ec42d87a107ca) (w 0x3fc049817900de 0x32c015868114da 0x12ac22584af01c6 0x36a414681150912)) (q (w 0x122408a8b2b01ae 0x122408a86390d02 0xe5c0bf405f8196 0x3ec21b405f80be) (w 0x2640ad84a68127 0xeec1ea80958142 0x40420a4097895e 0x11439580bb939a))) (q (q (w 0x3fc0158177072a 0x64c34084c914da 0x2ee07f80ba822b 0x14a45d889cb08cd) (w 0x3fc05d80fb01a2 0x2ee34084c914da 0x12b41d080c71b01 0x48e07d80d10a52)) (q (w 0x35a05dc0cb0175 0x1bc04b81010bde 0x45405d809302f2 0xaec53680cb01fe) (w 0x64c02f86810992 0x25603780948127 0x27404689730829 0x3240bd82ef042a))))) (q (q (q (q (w 0x64c2568125018e 0x4c049805f01fe 0xac26480d101f6 0x14a406583a100f2) (w 0x25e26389ca8027 0x25c00984c90245 0x29b406880fb0326 0xbc40fe877a8027)) (q (w 0x25e0808b2b065e 0x2ee00985eb01ae 0xbc2064c0cb0056 0x40408ac32f0cfe) (w 0x25608c80948247 0x10aa08cc49102a9 0x49408c83a10b4a 0x99c00a82f305de))) (q (q (w 0x2744918043008a 0x16c0ad80670132 0x17c0c9817d04f6 0x5e403780930196) (w 0x32453680ff0026 0x64c04a405b8176 0x4c0bc80cb00be 0x29b402d80c901fe)) (q (w 0x2841098126812b 0x268404e40bb8086 0x2ec00a821504de 0x25425783b10742) (w 0x1bc049805f0326 0x32407f801302f2 0x29b402d80dd01b6 0xe8413580b88127)))) (q (q (q (w 0x2740218045002a 0x24c32f815b0132 0x32402d80db01ba 0x64c536817900de) (w 0x4c02f80cb01fe 0x3642009c6810992 0x5e402283d700ca 0x175451281990a7a)) (q (w 0x64c0a5845f0336 0x4c536868101fe 0x16e0158180808b 0x17440a180d104b1) (w 0x1a0400980ff02f2 0x1d4c19a405f94da 0x17c0a385e301ae 0xaea049c01314da))) (q (q (w 0xe842f783e10762 0x2842158217099e 0x3740af80d70326 0xdbc00a80430bea) (w 0x114015865f06e2 0x29b402f806f028e 0x214204ac6810026 0x1b1c14e89771c66)) (q (w 0x25421c8c2d04d2 0x3a3475186330b4e 0x1f429a80290126 0x8bc1b883571c86) (w 0x114036802b0cbe 0x4c02f806f028e 0xdbc0bd406d94da 0x1c2c117409581b6)))))) (q (q (q (q (q (w 0x197c043835717de 0x390c01583e9128a 0x26414984390c66 0xa400a80431386) (w 0x88411d824100c6 0x24c74680451d46 0x17c0a3806f012a 0x64c009868114da)) (q (w 0x10c1fe809880c7 0x541b8805a8133 0x18c03680650132 0x51c0378093012a) (w 0x4c0c9804500be 0x35ea022ca6d0d02 0xdc41ef8179028e 0x4c07f819300ee))) (q (q (w 0x16aa02dca6d0d02 0x11424484150202 0x29b40a38095002a 0x16c0c980130d02) (w 0x1c6c109811a802b 0x2540be80170086 0x5e40a180fb01a2 0x4c07f8193002a)) (q (w 0x5602d8a6d0d02 0xe8400b82c101a9 0x3ec06889cb0086 0x5e4267872b0286) (w 0x16c00a806f00f2 0x3fc0c9868114da 0x13c473340138026 0x22a42c1889a802b)))) (q (q (q (w 0xa2021c785109e 0x1c940144045846a 0x17e1ad838080b7 0x1bac57f86210ee9) (w 0x239414a82990d32 0x3ac0438cc9126a 0xe34014406386be 0x8441b886de80cb)) (q (w 0x24e23f802880db 0x210c3f488bf00c5 0x226a031c0eb11fa 0x3c37a409591e2) (w 0x6bc0d6827e8133 0x460088c128173 0x149205dc49b177d 0x121441440c9865e))) (q (q (w 0x20644098779104e 0x3462f682ba8197 0x35624c849f152d 0x37613f831304f9) (w 0x2ea075c48d0051 0x210205dc1ed07a2 0x123207fc8391aae 0xc64130411981c6)) (q (w 0x192c34688e70986 0x4fc1af811911da 0x3d402e80568233 0xf44cf411b81c6) (w 0xf142db403d8176 0x1cb432e41258886 0xd6c1ac81250daa 0x13d44db8699025e))))) (q (q (q (q (w 0x2d4c530864f11ca 0x4fc17b854511da 0x1f405d41278886 0xfa400187e30052) (w 0x55609f82f70a8a 0x56e03e80e30175 0x5de21d85010a35 0x18840bdc0d30ee9)) (q (w 0x262a0bfc1770642 0xc8c19081dd160a 0x5dc15b87748303 0x60429886a1127e) (w 0xb6430b82cb0cc6 0x1f020c0c35f01ce 0xec4230853d189e 0x6462578b4f095a))) (q (q (w 0x66662784e30ca1 0x2fca092c71d0249 0x113c0ab83e30d9a 0x1f0c41d8dc5053a) (w 0x17c092419f8886 0x27841ee405f8d32 0xb1c1858bad1452 0x496295805d0afa)) (q (w 0x52427584770709 0x7de25489bc83a7 0x1a64375817f0a61 0x267c03589d883f3) (w 0x1ddc0718a4883fb 0xd7c0988503091a 0x7b42b98d2a8423 0x1cb426081c08427)))) (q (q (q (w 0x70624c84b50a26 0x276210ac0df0315 0xa40f6899f1186 0x117c175807d1b8a) (w 0xa740ab42179066 0x1dda11ac029010e 0x2fac0538db909e2 0x1fa445f800f0f22)) (q (w 0x8ee04382eb0886 0x220c114829d13bd 0x8ec4408be9131a 0x6e40dd82c684b3) (w 0x3c6078818e84c3 0x9ae0d682790fd1 0x4fc1c8889d0c35 0x25dc0b184c284f3))) (q (q (w 0x1a6434d868b12a2 0x11ac1bf416386be 0x826073820884f7 0x30cc18a82bf0935) (w 0xa8a143c10503d6 0x1cba156c29d010e 0xd9436942b1857e 0x399c0dc42e988a6)) (q (w 0x28f414342ef8672 0xc4e6b281b685e7 0x315425984f11055 0xa84004433598ee) (w 0x2a4c69782d7053e 0x239434686990986 0x239c47684810c96 0x2402004c13f06be)))))))) (q (q (q (q (q (q (q (w 0x2ac100433b8c4a 0x130c19f85311526 0x192c472868d0d32 0xa2055c13f06be) (w 0x2be432542018116 0x4141fd87c486b3 0xdf633785d507b2 0x15021c2c7770319)) (q (w 0xc4418a82bf03be 0x25b405c8156871b 0xc36186833c8737 0x1b5422882b50169) (w 0x162415b8613019a 0x6f408784f50506 0x1425d8081010a 0x8e43414005897a))) (q (q (w 0x46475381b0816b 0x110c46d884306be 0xd7c0b1812e819b 0x220c41988870e8a) (w 0x3364aa80cd021f 0xd7c08c8ea5025d 0x21e444d88b71166 0x34c3ac41639072)) (q (w 0x2d8414986d50192 0x6c63e1883b0b6e 0x2cdc0dec2a10705 0x15140d883c9040e) (w 0x6c609783690f86 0x149414483290169 0x16dc57d82931082 0x2d60f685650ae2)))) (q (q (q (w 0xe8c01e807d071d 0x2d4373899d0a4e 0x25dc57782350362 0x1bc437686a3136e) (w 0x210c27b851b0dee 0x20ec3e18837108e 0xd0c08c8ea68363 0x8d645288db040f)) (q (w 0x56e530815b148d 0x12cc00281230edd 0x46446387f102b6 0x1609f84930a8a) (w 0x2b1c47287f100bd 0x14014829d138e 0x2140c740058a8a 0x8e609d865705b2))) (q (q (w 0x34c11c85230919 0x22743eb81230ec6 0xf0435743c58966 0xa7401183931572) (w 0x146c0bb83c50052 0x23944c7893f11f2 0xd7c09786990d42 0x143eb889d1152)) (q (w 0x21da002c1b1046a 0x140d1410f821e 0x160b180cd021e 0x204a066c5eb1725) (w 0x17ac416410f8bd6 0x12b44a887148363 0x146c071804d0dd6 0x13dc05285eb00ae))))) (q (q (q (q (w 0x9e211ac13f0572 0x17ac40e43c18636 0x33408781b1046a 0x20ca002c0050826) (w 0x1ce410240cd9006 0x43e46d81190052 0x4bc0d8c1750d35 0x43c221888706be)) (q (w 0xa211ac955019a 0x83c2958a6f12de 0xda411988410daa 0x4bc09e89c915de) (w 0x25b448489c112ee 0x1bac37681d50d46 0x146c354866b0dee 0x13dc00d865b0cba))) (q (q (w 0x1f0c42388331086 0x83e17b85451076 0x1dbc46384bd0505 0x4040528a6116a6) (w 0x235a119c13f01c6 0x8cc02e8155040e 0x124c17b85450be6 0x4641f68ac682ab)) (q (w 0x3540ad8ea68233 0x55409380570932 0x46444388c70fe2 0x43e107810f027e) (w 0xefc1e48afb00a1 0x62a028c6ad0b3e 0x126404284dd0722 0x14432d821d096e)))) (q (q (q (w 0x23e428d817709fe 0x23944c789b7127e 0x1a6434f86a10d46 0x22a4452835f025e) (w 0x20dc3eb889d10ee 0xbdc0b18235021e 0x293a028c0050a8a 0x23b421682fd0ad6)) (q (w 0x110c46d80df123a 0x2534298410f827e 0x23b408d82fd1bc6 0x221c1af813f01be) (w 0x2554066810f0e8a 0xc740de40df9726 0x70c38f8884821f 0x2bbc31886130e0e))) (q (q (w 0x21407841198272 0x3fc08d8b5281e3 0x4f408780f10232 0x24244a889b712ee) (w 0x1bac37886ed0d46 0x204c27b851b0dee 0x1f0c42388331086 0x209a07fc5451076)) (q (w 0x13dc3a3805700ba 0x20a4071835f0572 0x4fc213882d1032 0x73417e80a4821f) (w 0x106c122895c8233 0x1ae44f783a108c6 0x10c2093c52b0786 0x49c32082491636)))))) (q (q (q (q (q (w 0x19cc36480290062 0x23b4530864f0966 0x512093c119027e 0x12b4257844b0746) (w 0x3a446b876f0992 0x46409380e30236 0x236c443811912e2 0x37c07f810f0232)) (q (w 0x2eb4231833881ff 0xe8420d82450fb2 0xf0c02e857d0d72 0x24dc239410f8a56) (w 0x9c39041198a36 0xefc1e58d6f010a 0xc6c17d86d904f2 0x9e1af85311a62))) (q (q (w 0x3c46b786570b11 0x1a6434f88e5136e 0xf02013c8f9004e 0x1a8c484853101e2) (w 0x13fc10a80270dee 0xa8414f81190a02 0x43c45185930f9a 0x22743eb86730052)) (q (w 0x124c41b835f114a 0x8840448072804f 0xbfc23189330fb2 0x12b43e6802905fa) (w 0x13242c986b1169e 0x38c08d85c11146 0x229440e889d004e 0x22a45f8883706be)))) (q (q (q (w 0x1406f80ff10ee 0x3dc40f400580a2 0x20e444d8095116e 0x20fa002c051000a) (w 0xca434340278bce 0x37e07186d680a3 0x10da078c5e71141 0xef41dd40f78206)) (q (w 0xadc25786d901ff 0x315406f80a4821f 0x13dc6f981278886 0x9c09f81e506be) (w 0x3204317414592c2 0x556472895111da 0x1407880050289 0x1bdc484832481e3))) (q (q (w 0x29ba0a2c6eb131e 0x91430380730aca 0x2ff464985750652 0x1f442e8cd1050e) (w 0x56e4218c55028a 0xf8c07185a30719 0x253a0b1c433031e 0xe320dec12b0c12)) (q (w 0x21741fc81bd0a46 0x58c03e82871926 0x263c0ad85330c06 0x315437b86eb1212) (w 0x56e421884709ee 0x37140b1c29d0545 0x56a0dec8431066 0x6f401484a501ee))))) (q (q (q (q (w 0x56e41f8833019a 0x145c6498293044d 0x81403e842d050e 0x6f609f844311b6) (w 0x163421a85910ad1 0x193c1f189b70d92 0x70e09f891d0fc6 0x12ec484842f037d)) (q (w 0x29845a98249097a 0x38c225876f11da 0xe342fd892f06b6 0x1cc67d8ca71232) (w 0x70c03e885d19a2 0xc46498245055e 0x6fe46888db027e 0x13dc0ba86ed0a35))) (q (q (w 0x3dc0de81bf06be 0x324c1228072837b 0x1f434d82871526 0x221c1af820502ea) (w 0x6f607b81bd1106 0x110c14e82a300bd 0x81433b80b911b6 0x271c043864f11ca)) (q (w 0xd7c0d88a92837f 0x6fc441829d110e 0x22220d8c1bd0052 0x6c40dec0570572) (w 0x56e078800502b6 0xccc28d85470e31 0x334420884709ee 0x6c641f88331086)))) (q (q (q (w 0x3ce3db85c501e5 0x193c22586c915a9 0x43a0dfc8ed0492 0x31dc25981bf01c6) (w 0x231c24981550dd6 0x20404280310fe2 0x1d843f184f309ea 0x235c32088db0886)) (q (w 0x3a5c517410f827e 0x49c09f88d30a3e 0x4fc087835f09ee 0xc465410f8362) (w 0x1b2406e8e7f0a9e 0x271c043864f0cee 0x6c417b810f0052 0x130c16b8e908007))) (q (q (w 0x2424313853111da 0x1d2c150829f0d46 0xd7c6cd89f90fbe 0x220c43d88870e8a) (w 0x6c417b80031102 0x140ad81b1037a 0x249c3ec400381e2 0xa4c18c859103e6)) (q (w 0x25dc54985310c22 0x315437b86ed0d46 0x1cc55c40dd86be 0x37bc2b282450112) (w 0x15d4194838d0c0e 0xe9c203410f839e 0xfcc36486bf086a 0x49e0c784790c9e))))))) (q (q (q (q (q (q (w 0x4fe42e8cd10e7d 0x43c093815580fa 0x1d8a087c577113a 0x173c63b849504b6) (w 0x38c0c48ac3028a 0x229444e87d7021e 0x8e435b41278276 0x1bdc3758909131e)) (q (w 0x12cc2648c770ec6 0x22743eb813b024e 0x37ba093c577114a 0x62c087833b0092) (w 0x30cc07f410f86be 0xe8c36585cf0c3e 0x38c2578901095a 0x15dc44e88a1021e))) (q (q (w 0x37427f850106be 0x3fe454887701ee 0x12cc63b80df14c1 0x2554450812701fe) (w 0x37427f850106be 0x22a443b88a501ee 0xa1c01a8ba081bb 0xabc3ec810503d6)) (q (w 0x20dc01680f701ba 0x21dc45282ad0052 0x187206ec8a112aa 0x18346b7853105c2) (w 0x23944bb89b70d32 0x63c0a2864b0c9e 0x15e42a840df86be 0x1ca438e822d0e02)))) (q (q (q (w 0xe9c52c81db15c2 0xb2c26e86650ace 0xa7c15082ad0722 0x3fe09b813b0f9a) (w 0x1c740738d6f0db1 0x12cc4c780df028a 0x2141d683af071e 0x5fc3b140df8926)) (q (w 0x239419d86eb0202 0x22743eb818b12b6 0xef454c410f86be 0x12bc3b186d9065e) (w 0x20463b84b3056e 0xcec480818d127e 0x37c07f810f01c6 0x13fc3e682a1053e))) (q (q (w 0xd7c08c85930a02 0x20dc17b84931152 0x22744aa8877114a 0x37445188a10fae) (w 0x1407880030226 0x344c194838c8007 0xa403e885d19a2 0x38c0558a231236)) (q (w 0x22cc2f388b70012 0x22bc41c82f70aee 0x226c43c88ab000a 0xa844e840098006) (w 0x89434689190986 0x12040e8864b0632 0xd7c17b88ed11ce 0x18bc05682e881bb))))) (q (q (q (q (w 0x246c09e86e3010a 0x37407180ab1202 0x22dc1af874709f6 0x124c45587db05ee) (w 0x59c685889b10f2 0x244588d331166 0xc41c88af012a 0x146db4003800a)) (q (w 0x5d475840098006 0x2f7c5a3835f09ee 0x24745818717b6 0xc5ee8003000a) (w 0x7c466b4003800a 0xe6441a87c48013 0x123a04ac46103da 0x146c1f184b3170a))) (q (q (w 0x1b3437b843311f2 0x254014829d02ae 0x210c3e1883b064e 0x267c0818312812b) (w 0xa41cc80bb007a 0x211c04a807d1b8a 0x25600180cd1066 0x1c5c05a83a30b39)) (q (w 0x55c39440ab8dce 0xa4056c29d1546 0x2d63e1883b0156 0x19c19984f109d1) (w 0x7f44ec856503ee 0x7b43738717133e 0x2d403e8dc50052 0x2544208527108e)))) (q (q (q (w 0xc06688431066 0x49410b40958346 0xa40b68bfc816b 0x14ac3a1819f1242) (w 0xe44ce40dd9066 0x25cc300832f0212 0x2ac19385cf19da 0x325c2ba82f48157)) (q (w 0x3cc1ab82311826 0x1f3400682df00ce 0x267c0fe8a1f13b2 0x7b4055807d0176) (w 0x210442385931066 0x210c06680b501ba 0xa46e280ac80cf 0x374420884700ce))) (q (q (w 0x210c0668095016a 0x19e001883b0f86 0x2fac04ac3850f21 0x13c429e815c8157) (w 0x2fac6ef8164815b 0x1a34302830c816b 0x4ac5c2818d0c96 0x74c0cc80991346)) (q (w 0x15bc2bb80ad016a 0xa2056c8db06be 0x2b403e8087007a 0x2b9427640ad8aaa) (w 0x324c1fd89e101bb 0x2b600780ad164a 0x14f462a8231144d 0x20d410940df89e2)))))) (q (q (q (q (q (w 0x1ca2078c3990c02 0x2ae42db88c70736 0x3c207fc087053a 0x110c07f802903da) (w 0xf2056c565015a 0xe6437386f50112 0x23942ec840e8213 0x38c1848cb10c0e)) (q (w 0x13141d88b810ac2 0x43e2bb84f10a7a 0x21c3b580b5189e 0x1bd40848029068a) (w 0x10fc00788bf11b6 0x44e00485770886 0x313c16783bd021d 0xd14043876b016a))) (q (q (w 0x1bd41fd81090052 0x15dc00788bf11b6 0x1f417540b58012 0x1b9c4ce803d03ee) (w 0x1aec26e410983da 0xefc20483f308ea 0xe4c21988f90a36 0x324c36686f70092)) (q (w 0xc9c29b84610736 0xa4043829d01fe 0x2408980b50212 0x15dc03384d1015a) (w 0x1f40fe40ad8006 0x52429e893509d2 0x2a2c07187910526 0x1bd43bd835f0422)))) (q (q (q (w 0x3c3f488bf11b6 0x12b205ac1ed0ade 0x10d425986cd0ca6 0x39ca084c443071e) (w 0x42403e899f03fa 0xe8c0fb80b501be 0x149c0f683990e2e 0x14f405540b58ade)) (q (w 0x2ae45f87e909e2 0x1fa45f58ddf0129 0x7c43bd4095917e 0x42600780991346) (w 0x602087c1f70ac5 0x74c08440e581ca 0x21c2b780ab012a 0x19c05680b50052))) (q (q (w 0x110c07f41138006 0x159405a80290226 0x2d605680670006 0xa5465888e503f1) (w 0x1244eb80e50532 0x236c084876b06be 0xbdc3f488bf1b82 0x156a072c0870a8a)) (q (w 0xe6c36683930746 0x110c14e80ff0a6e 0xa41a2808701ca 0x2b405a85270dce) (w 0x2b60d180670006 0x2d64c084831691 0x39630785bf1cdd 0x2fa2084c4f10a7a))))) (q (q (q (q (w 0x2812089c12b0332 0x183c01486af088e 0x2ec1b283e7056e 0x38c00e85bf056a) (w 0x62c19e807d009e 0x424089818d067e 0xbdc2b2856f16be 0x239424987cf10f6)) (q (w 0x1a6c4bb86990d16 0xd7c097869f136e 0xc24303401d910e 0xec45c085d90ac2) (w 0x13c4084860f098a 0x3774072404f910e 0x13c05a8c93189e 0x1a2c4bb801d0012))) (q (q (w 0xd7c09786990d36 0x104200ec883110e 0x2bec3cc84ff0bba 0x26dc2b28de30c1a) (w 0x1a6c34f86e712ee 0x1ac42c9812f0052 0x149c440888706be 0x1f3c441887b003a)) (q (w 0x19c00180ad0346 0x236c1088028803b 0x1e4412c87e9117e 0x49422f803f01be) (w 0xe5c26286ee809f 0x7b40fe40ad872a 0xc9c03e80870052 0x13c4fd8e670132)))) (q (q (q (w 0x2b4092845f1666 0x98c01c8732809f 0xfec64981f11452 0x1d0c226892104ca) (w 0xa942a040398a56 0x18042928ced057e 0xd44ec40ad8ae2 0x2b44ce83b9001a)) (q (w 0x2aa056c03903da 0x52423b40ab81be 0x28404e8041011a 0x704031876b0352) (w 0x1bdc10e8439087e 0xa6414a8079045a 0x2541af89d70526 0x1fa445f88db1b82))) (q (q (w 0x18e2028029010e 0x14dc1cd86f70439 0x236221829d01fe 0x2ac4f883a100c6) (w 0xbdc0568029010e 0x74027803900ae 0x24d2031c00300ce 0x2a2c1498a170932)) (q (w 0x27646d809906be 0x274221899318a9 0x76464b8cec813b 0xa3c4ec825f0292) (w 0x27403e81fd133e 0x7b402b84f10a22 0x25cc19782de813b 0x11942e781bb19da))))))))) (q (q (q (q (q (q (q (q (w 0xe8c1da809d146e 0xe5c1ca86e7133a 0x70428c409d8ade 0x8b437b821d02ee) (w 0xd7c4eb8299052a 0x1fa445f88db1b82 0x35469040a1810e 0x28604380a10886)) (q (w 0xdfc20089571271 0xdec38986990656 0xa6414a81d5045a 0xd7c35589d70dfa) (w 0x234c46d8dc10d5e 0x13c404387e9117e 0xa4043808d0142 0xe403183bd013a))) (q (q (w 0x13c02b854505ee 0x13e0018067003a 0xb6c0ea805307dd 0x101c30e86fd0d7e) (w 0x35bc28084ff0d56 0x26dc49f8de30c1a 0x1a8434589c112ee 0x4bc34c869b0d3e)) (q (w 0x220c443835f1b36 0xe4027888110f6 0x13442a28067003a 0x13140a2401d8006) (w 0x110c278853d18aa 0x1774190827a809f 0x1abc04b86d50ece 0x14e0e983bd098a)))) (q (q (q (w 0x14a031c32d130d 0x321c3e6878d09e2 0x23441af859308fa 0xe643608d651b8e) (w 0xc1ec80270a5e 0x110c2f387e11172 0xfca029c01d1be6 0x1b0c62a813b0812)) (q (w 0x1bdc0c6891f17e6 0x239447b898f0046 0x21c14e805f0736 0x22e43f080530052) (w 0x9c26885e71be6 0x744488003003a 0x3892013c01d12c2 0x1bec18387b707aa))) (q (q (w 0x4043c78a550742 0x19bc1be8a25020a 0x117c2fd82d101ee 0x12cc3fc82ee80a7) (w 0x117c5a98a6109e2 0x38c3c98dea80bf 0x19e09f852d00be 0xc9c03e80530256)) (q (w 0x15c22f80f70bf6 0x20fc42180cd0bda 0x21432b806680a7 0x1974221832700fa) (w 0x124c17b87e1119a 0x19e22f85fb01ee 0x19bc4d187ff01e5 0x942046c45f0bf6))))) (q (q (q (q (w 0x52404c89a303d6 0x236c1af808d0256 0xc22f8327012a 0x1ffc1c3408d804e) (w 0x230c1858290812b 0x2542968a55058e 0x19bc5128511020a 0x117c16880f709d6)) (q (w 0x110c3c8409580fa 0x38c0a481a500be 0x4ac22f8bb10a0e 0x17e29682c70556) (w 0x1fe408285fd1bd5 0x554296880100be 0x17ec033808d012a 0x9c029845f01ee))) (q (q (w 0x1f3202fc003003a 0x9141c480730b22 0xafc1c6830f1552 0x4fc42e85fb0652) (w 0x4ac39b833c80cf 0x162c27582ab0bb2 0x1cb41ce408d8672 0x4dc0c486570756)) (q (w 0xcf204bc081010a 0x192c36a868d05ae 0x29840c5895b0e5a 0x12647158900813b) (w 0x112c04b809d01c6 0x13c427f8501011a 0x232c2c98c870f9a 0x22241af80670a5a)))) (q (q (q (w 0x22e43f0899b00fa 0x15c5ea85ed0886 0x9c00e805300be 0x17f418a40538006) (w 0xc9c421405f9402 0x21c41f816708be 0x26641d186fa80cf 0xf8c07181050f1e)) (q (w 0x117c277866f144a 0x27ec1f18d228143 0xaa425885090746 0x8ec0a480991346) (w 0x4ac0c6864f0d92 0x3dc16883270142 0x19e033808708be 0x21c4cd844317a9))) (q (q (w 0x14c014806700ae 0x14e0018027003a 0x1f4432587ff0af5 0x38c08284f1031e) (w 0x4ac5f4866f0336 0x2ae1f8802880cf 0xe0469787d10526 0x239419d8699020a)) (q (w 0xd7c4418067031a 0x2202033c833110e 0xa43e886b10ffe 0x2fa43378095020a) (w 0x3dc419887b0256 0x1a4c19e40ad910e 0x176415584f10c1e 0x366c4008339011a)))))) (q (q (q (q (q (w 0x2ee443845f0a5a 0x2ec4256805f0b59 0x62c19e80e30556 0x9d434c86250d16) (w 0x2ec0aa80291a5e 0x221c1af8067015a 0x117c07b85fb1106 0x14c43f81671066)) (q (w 0x76001801d004e 0x1f7410986031301 0x3c42ae803d0112 0x1d72013c39903da) (w 0x177457d85b30daa 0x1b9c30685650bb6 0x9c458852702d2 0x25dc43c88ab0fb6))) (q (q (w 0x4bc34f89b70d36 0x20e400188b706be 0x22c2013c01d1166 0x38c09587870d2e) (w 0x32c40c68db9123e 0x9c0148d29053a 0x4bc34c88e511ee 0xc45988b706be)) (q (w 0x68c00e88791072 0x3882013c01d1a66 0x10f430e850505b6 0x1f7201ec47b0882) (w 0x14e0f68b2f1516 0xa4c0298aa30051 0x1c9c232803d13fa 0x27e430684f10bb2)))) (q (q (q (w 0x1a7c3458977136e 0xd7c09786990d36 0x22c445988b702d2 0x22ac41c84d10072) (w 0x121c5e1403d90f2 0xfc41c480a70a22 0x117c17987dd0ffe 0xc2c044828a80a7)) (q (w 0x37ac1168105175a 0x1d2c18c8293053e 0x13c4306827b0fbe 0x2004163808d0bb2) (w 0xbdc029852d02d2 0x3dc22f88b31156 0x20e445b835f05a2 0x2843228d2e80a7))) (q (q (w 0xd7c02980291a52 0x21e441c80f7116e 0x22bc0b388b3007a 0xc00e8027007a) (w 0x9e2978160803b 0x9142c38de9036d 0x12ac03e8a2b0522 0x149c19384ad151a)) (q (w 0xe2438685a8807b 0xe842b786190376 0x1bdc098895e80a7 0x109462a87790b1a) (w 0x17e40c84f10942 0xdc04589e90901 0x4ac0c8837301c6 0x2ddc2c88388806f))))) (q (q (q (q (w 0x13b401b877902a2 0x115402983f500be 0x20b41af803d08c2 0x206402688291726) (w 0x1a01bc5271026 0x166c62a83c909fe 0x26bc0a280551316 0x124c04380ff053a)) (q (w 0x112403d403d86be 0x13ac51280470a7a 0x12b403e80bf01f6 0x35946498461064e) (w 0x13ac23087c0808f 0x45c29e837303a6 0x2c8428a8c29008e 0x2e4c01e8029006e))) (q (q (w 0x1efc026882d1052 0x151400188191026 0x9c0d185eb003a 0x10a2013c01d0006) (w 0x256405f8b5309e2 0x174c3778a250256 0x1bec07185530752 0x117c2688a190ff2)) (q (w 0x3a46f840378ed2 0x14cc3ac803d944a 0x33401b84b30992 0x12a01bc02f08be) (w 0xfc2ec83cd05f2 0x154c73383a909e2 0x1fe437d80e30376 0x3c295845f1432)))) (q (q (q (w 0x1b42007c8db06be 0x1dac023ca250256 0xd7c00784c90a66 0x6ea007c45f11b6) (w 0x4ac05f8b53002a 0xea42e986ef144a 0x286437d80e30aa6 0x1dba00ac52b08be)) (q (w 0x12cc2648533007a 0xc622f8031002a 0x298200ac7f90029 0x1bdc09586a30cda) (w 0x12cc2998c77144a 0x19cc0148031002a 0x3e22f800f0886 0xbe451286271cf1))) (q (q (w 0x183413d86ef0e96 0x154c1d485d90ba6 0xd7c22f8a190df6 0x14cc023875e8063) (w 0xd7c6cd80310992 0x14ac01b800f110e 0xc22f802f0ed2 0x3b2007c027003a)) (q (w 0xdcc20b809d013e 0x13ac2738a370256 0xde14987bf1042 0x15943518e570c0d) (w 0x126463b8a310dee 0x112c2e48097013a 0x13c427f8501006e 0x32c2c98c870f9a))))))) (q (q (q (q (q (q (w 0x1efc410852b02d6 0x204c414882d06be 0x20645c980571336 0x176456986ec806f) (w 0xf6278840d18aa 0x11e42a8a2109d5 0x28a42b28a1f1cf9 0x11c2328c9303de)) (q (w 0xd7c4148d65007a 0x2a9a01ec813105a 0x28c43578565077a 0x274077849906ca) (w 0x1404046844b012e 0x321c3e684f109fe 0x208401e816b0b26 0x20a4416835f0f7e))) (q (q (w 0x204042807d1026 0x15c4cd8acf0052 0x1ca01ec8191726 0x1bdc14f822d0442) (w 0x12cc2c98c770f9a 0xf4295803702d6 0x208402b899b00fa 0x20a4416835f1726)) (q (w 0x15c2f888131032 0x9c00e8003001e 0xde0178be4801f 0xf628e8e1912a9) (w 0x20b427b862b1051 0x115423840478896 0x356a025c4ad095e 0x35c029c0130be2)))) (q (q (q (w 0x19e1d1856080bf 0x1c4203dc4610579 0x77c01440819c56 0x25e12280288117) (w 0xa204ec2430051 0x7bc014409f83d6 0x29e14480288143 0xa2056c2910051)) (q (w 0x7b401440bb8482 0x33614280288197 0xa2044c0890051 0xa9c01440d583c6) (w 0x396140802881bf 0xa2077c2730749 0x2e6401440f38f12 0x3fe601802881f7))) (q (q (w 0xa2082caeb0051 0x242c0144109981a 0x45e61980288227 0xa208cca8b0051) (w 0x1b9c0144125933e 0x4de4818028824f 0xa209dc273153d 0x33c4014413f8f36)) (q (w 0x55e0f9802882a3 0xa20adc273078d 0x1b7c014415d844e 0x59e28a802882c3) (w 0xa20b6cc290051 0x18640144175965e 0x64639f80288303 0xa20cccb390051))))) (q (q (q (q (w 0x954014419f958a 0x6a613989be834b 0xa20d8c46f0051 0x33b401441bd84e2) (w 0x70661b8028837f 0xa20e1cc430051 0x78401441d1906a 0x6160c2802883ab)) (q (w 0xa20ecc48b0051 0x28fc01441db9882 0x7866aa802883bf 0xa20f1c50d0051) (w 0x1edc01441e58496 0x7b63ca802883d7 0xa20f7c89f0051 0x5bc014406d80da))) (q (q (w 0x7ce13982ec82df 0xa20fbc38b0051 0x27ac01441f98b42 0x81624d802883fb) (w 0xa2064c0c90051 0x18c01440f181e2 0x81e109802880c7 0xa2107c3990051)) (q (w 0x254014415582aa 0x8461798028812b 0x356a014c2870051 0x329c00842138026) (w 0x85654d8c5c8023 0x1e7a10bc2570a35 0x8764178839004e 0x1e2a112cb7f1245)))) (q (q (q (w 0x154c255420d841a 0x8b66d4821c844f 0x4ca118c5e90425 0x75c03342338b22) (w 0x20bc007883880cf 0x213c0f78968846b 0x214442f87ed014a 0x17ac0f781708473)) (q (w 0x8e400282f70146 0x33dc11a811b05ee 0x1605185eb0aee 0x2944b48769109d) (w 0x7be428885f0fda 0x8e6459867310f1 0x8d400281ef001e 0xbdc2bb8cf70236))) (q (q (w 0x14c05185eb0a56 0x1ee264807a800b 0x46e2c983690265 0x1e7c17b8235030d) (w 0x5643ad41339b52 0x66c25984c90256 0xbdc3b4803f002a 0xf9427b8214802b)) (q (w 0x1fb41b18015109e 0x28c4b487a11096 0x1442c85eb05ee 0x25a200ac85110be) (w 0x5617b80150026 0x520acc00f0f71 0x28ea0c3c0a3001e 0xc41f184b30102)))))) (q (q (q (q (q (w 0x2fbc3b489fb0a42 0x1a143d28c8709e2 0x5641af818719ee 0x28c00a85eb000a) (w 0xbdc2f880570266 0x20400787b48103 0x1aca040c0150146 0x14cc3b28a250256)) (q (w 0x1da422f80310992 0x15c14687ab0006 0x2040b488b717c6 0x1409985eb05ee) (w 0x81a002c053002a 0x2cc404b874d0652 0x560658063024a 0x46a018c5e710ad))) (q (q (w 0xf4c3ee405385ba 0x20623182c480c7 0x20543ce8027103d 0x30c0184027800a) (w 0x3c41b64097804e 0x1f44c784350746 0x32c09780150d32 0x179c70187b1041e)) (q (w 0x1eac3dc844306be 0x87400e87a50f6a 0xda00ac097004e 0x1e7440f8003001e) (w 0xc9a001c005102a 0x15c22f85fb02aa 0x212c3d0885b0bda 0xc061885710a2)))) (q (q (q (w 0x3a645d8400f802a 0x1f407186eb0052 0x13dc1a180a518aa 0x1fb4007802d109e) (w 0x1e84425885110be 0xc41780c310b6 0x7ac055400f802a 0x84422f86bd0bf6)) (q (w 0xa65b9849d01ee 0xc640ae81571a55 0x2b1c0e680f70526 0x110c01487a9005a) (w 0x1ed43d58b730f72 0xc00e879f0f4a 0x313a007c00f002a 0x1a246dc4015809e))) (q (q (w 0x324c00a800b1c9a 0x5642887a110b6 0x4ac098835d0ef9 0x545c284b3148e) (w 0x179c581885708c2 0x217c1a1884f05d6 0x212c42887ed17ee 0x3c11680270f42)) (q (w 0x9f40338434802b 0x1dc462786bc8053 0x31542788503016a 0x1ea42b2893f0012) (w 0x2b1c55c87b10d42 0x1ee42f38e031526 0x1ed43d58443053a 0x9c00a801d0f4a))))) (q (q (q (q (w 0xc9a00ac00f045a 0xd0c427802d88be 0x2fdc4cd805710be 0x1e8442588510fda) (w 0x54007882f10b6 0x1ea449f8334806f 0x12745498ac70d42 0x2dcc221829d0f72)) (q (w 0x1e7c3d287b50f56 0x540018037003a 0x364018400f801e 0xf94136884e802b) (w 0xd841ac40379096 0xb64310818f0bba 0x34c0a28176809f 0x15451840678966))) (q (q (w 0x124027806680ab 0x48c5c280630eb6 0xa5c02a84b31302 0x217c2c989110536) (w 0x179c5818857006e 0x1fb400a8bf71336 0x1e84425885110b2 0x9c3e3885310b6)) (q (w 0x4fa00ac00f043a 0x83c08784ad175a 0x4643028e030196 0x1ec40658127015e) (w 0xd7c3e682930bce 0x87429387b90d0a 0x1ed43d587a50886 0x9c0078015003a)))) (q (q (q (w 0x18e35887b8809f 0x1ed43d587b3009e 0x87400a801d0f5a 0xc5200ac00f004e) (w 0x1f2410d809f0f26 0x117c19380950292 0x36407b88511096 0x15243984027803a)) (q (w 0x9c42784f70666 0x217c1b185ed00ae 0x1fb406c88570a5a 0x216c425885110b2) (w 0xc007801d105e 0x3ac2964027802a 0x399c046812b1bde 0x13e1af845f0336))) (q (q (w 0x70c02787030939 0x13c45f782930e9e 0x11f464387cd0ee2 0x110c3dc868506be) (w 0x1e943da87ab0f66 0x3c013879f0f42 0x15a013c0150006 0x2fdc4cd8037005a)) (q (w 0x212c42888590fda 0xc007801d10b6 0x1eca001c027002a 0x1e843da87ab00c6) (w 0x9c001879f0f5a 0x1a43e94003801e 0x1ea2007c52b0072 0x27c18a40159d2a)))))))) (q (q (q (q (q (w 0x344109401d81fa 0x3242016c003004f 0x3e40dc801103a2 0x74609813501be) (w 0x32c06489db037e 0x1a04197802d0026 0x46002800301ae 0x197a00ec2310005)) (q (w 0xfe426580b10a16 0x5e431e8071047e 0x80c3a48265001e 0xe429581e71242) (w 0xcbc00981930fa6 0x1a043628a6d003a 0x1400180d7005a 0x14f42b783a8801f))) (q (q (w 0x390432f86f3023a 0x23ec095835706be 0x319438986270682 0x8bc29085cf0b96) (w 0x3a34114868114da 0x1bc60982ab1b52 0xc5418780f90372 0x1b14008832f0026)) (q (w 0x8bc0078e8d0b26 0x18cc0168a6d003a 0xc00280d70d02 0x181c2ec8b18806f) (w 0x13b42b784cd09e2 0x11340bc8149059e 0x15fc2908ea307c6 0x27cc4bb8d451036)))) (q (q (q (w 0xdc0eb8d530cea 0x3c74682290b26 0xcbc7218da90d8a 0x29b400e822f0022) (w 0x35c3408633005a 0x5ea001c003000a 0xcdc001400582ee 0xc29781e0801f)) (q (w 0x19410081de8023 0x2f9200ec0030366 0x740a68c93026e 0x4600180110366) (w 0x6f413381111925 0x14bc4068a11121a 0x27400881b303c2 0xb0400140118006))) (q (q (w 0xb61618002803b 0xa01bc36f0005 0x91c0014039847a 0x18e04e8002809f) (w 0xa033c5d10005 0x5340014069829e 0x1c60a5800280df 0xa046c3490005)) (q (w 0x50c0014095828e 0x2761a68002812f 0xa051c3510005 0xd5400140a5869e) (w 0x2be1a580028157 0xa05ac00f0281 0x11400140c38592 0x2ee05d8002808b))))) (q (q (q (w 0xa064c3710005 0x3c4ac40d1868e 0x3ae2eb800281af 0xa078c97b0005) (w 0x2d14001410f8bf2 0x46e5ab80028233 0xa077c0ef0005 0x29cc001411d9792)) (q (w 0x4963c180028247 0x1a42079c0f30005 0x3fc0014131801e 0x4ce3f2800281ff) (w 0xa089c1130005 0x317c001413796aa 0x4360868002827f 0xa0a0cc190005))) (q (w 0x171c00141438b1e 0x5266618002828f 0xa0a5c41d0005 0x2044001414d901a) (w 0x5561828002829f 0xa0abc3eb0005 0x35340014159920e 0x2bb))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,186),(2,1010265462141132823406800273433),(3,31738066279019207557824551),(4,1044962121572868231),(5,1277980),(7,59),(8,129208053096494),(9,1761313),(10,13356496671531864809502),(11,98967590600851),(12,1053922586415644778),(13,562999987039322144),(14,12148170899),(15,411078048925822023393198867443441444667426),(16,127008760848519),(17,1022662088029581465168818470943),(19,1884193),(20,6775072593529606585026371066912782),(21,121510666362994),(22,12148170866),(23,986406528108871734),(24,15435980864),(25,842273745229897842),(27,12685058205),(28,15772000427),(29,118210050277488),(30,12987489681336278122528),(31,8523391177982414659698),(33,981870486714253360),(34,11611234350),(35,522465706282301162934956720154),(37,8523382169133892862102),(38,119309226369078),(39,15771984011),(40,118209782390931),(41,61147023387113378019977310188389924898),(42,153825576495253248389362498283154331402271),(43,1753174),(44,102816619585687),(45,127006881947694),(46,1058472920454709362),(47,1490977),(49,15771983918),(50,1058448727105191982),(51,98415552807026),(52,14698111115),(54,68613440102104832433602606),(55,14698111123),(56,14698127515),(57,765690009562390577),(58,279803768576604373966018437152),(61,120410952900755),(64,118209647894642),(68,9597706286),(69,100616656707630),(70,12013887643),(72,102814740209757),(73,1058472918575366190),(74,10537361547),(75,10537361555),(76,120405785362544),(77,129207784398987),(78,12617924778),(79,100616522227758),(80,127004801294382),(81,12617859226),(82,12617924762),(83,96768433111086),(85,11946770586),(86,93469629595694),(87,103366039781530),(88,129207784415402),(89,15827815375333176762400),(90,10404368996933625331722),(92,166029410197518),(93,11476754478),(94,29319661219454987001913369),(97,12282388594),(98,12987471681782182281295),(100,12684992669),(101,127005875298350),(102,94019452526638),(103,8670811987840976789619),(104,12684976283),(105,15052993577442018426905),(106,127004935774254),(107,86322065752154),(108,127005874454574),(110,1058470171944501402),(111,11879653422),(112,121508719665298),(114,97318256042030),(117,124258908299378),(118,117659959230487),(119,8486331036854419079215),(120,12617924747),(121,819739803905843246),(123,1035946124077326450),(125,1040428282355720238),(127,103365905563694),(130,792727003308638254),(132,824256598612434990),(133,65893172486485231494725663),(134,100616455241875),(135,100616455241842),(136,102816619528327),(137,129203757498414),(138,69823436044559212833063027),(139,968374537145081902),(140,129207382007947),(141,129205234016395),(142,129207784259738),(143,11806618830841544179742),(145,120410617757835),(146,15168086130),(147,1044962122311065646),(148,7527032778381721763976),(150,96767426256942),(151,96722588789153246367678496),(152,1697298636805591089158),(153,134153036259442),(154,11879686190),(155,95118091730990),(157,8486331036855090610223),(158,10551947481160811274251),(159,120960977617053),(160,12416622762),(161,100617327837352),(162,874050957662197947152369704974),(163,824252201572737178),(164,129207314825355),(165,61057469068393686743040046),(166,103366375325810),(167,101167352037490),(168,8080516174183534911534),(170,14094344306),(171,1058449278807416946),(172,124257230577778),(173,8486470650642897723439),(174,12147990675),(175,842273747042017394),(176,6936818037214422122542),(177,34155954793723863614480398),(178,386271146091111965913837158414),(179,127008760995886),(180,15704367200),(181,128657223237738),(182,1040455773166034990),(183,779216205164634158),(184,1753143),(186,127005405274158),(187,12987070831176561827872),(191,3925101312742167678799194081404364583195639833),(192,1044962121572474926),(194,1040455770146414638),(200,810742502202130478),(202,10470228001),(203,102816619053134),(204,1058449279075696686),(205,990912328974418034),(206,8338914727844826472562),(207,1058448728715903022),(208,85767141990461),(209,1753203),(210,102816619036718),(211,842273747176349831),(212,1053962721878499375),(216,986391134677852206),(218,91819019944070),(219,94018043199622),(221,124804368777350),(224,102816149495854),(226,95117554827398),(227,99515601338502),(233,8117553798961519894667),(234,96768365748270),(236,1103511113872875566),(237,1040455770548789294),(238,10847144912192706764806),(240,129207784398894),(241,8523238035799512604718),(242,842267148361449518),(244,8634062631376791371932),(246,6936818029516498550830),(249,8080642278820318175279),(250,842273745968218226),(251,71032878246906565814698030),(252,6899685828596045684782),(253,968376736571383955),(254,8670951602177935564846),(256,9597673518),(258,833264898251276334),(260,14942015839136175546378),(262,101716906573991),(265,704545),(267,32156202863227121072993496880998664564072807374874),(268,19647110820264355939172366),(274,71032915316054891789631602),(275,8597223194671640666322),(280,942113),(281,7464513551878353782900970876141602),(283,102816686727334),(284,3542067626367737135135),(294,7708211984171665776226566818062434),(295,6936818045460558168178),(302,792727004046802990),(304,8080642258478279213170),(306,1058470170803470504),(308,309519165923762285324668370958),(309,1360122824748253219),(315,8080516178031825715357),(317,37783211994006760236449824),(337,34155954793723862473629710),(344,824258247879999602),(345,264949393471234821048244518918),(349,15435874337),(350,972895731106128019),(355,1017933926738837618),(358,1017931725836279922),(361,14508844018487257410486286),(364,15089589791725851959306),(369,102816619503751),(370,7707625168855826912316079257256008),(371,71031291813405979613388946),(373,542281209391555010140188172302),(375,579424250811919991410277793906),(376,70125667499463421895819379),(384,1053962721878532243),(385,102816619135090),(403,542281209981927381692559122446),(408,9002857884217955819673),(410,7139990078500473355283763900833824),(418,1044953323332116595),(425,842259452384034894),(434,1841990940500246534),(438,1044962120432017454),(443,846779546632380530),(444,7362824205291480153206371719323709),(451,80273610948623),(457,12322785372643577421855),(461,1072086299564922611997035716622),(463,85770296361021),(464,14228750536),(471,100953939995886082541010958),(473,100617461899411),(475,127008022667399),(493,53198934889711962890010758),(517,96718677764131256539545629),(525,129207784546474),(550,1017933924591100018),(555,118211795902578),(557,124259512524914),(558,986406526162886770),(559,120410953375858),(561,118211661160562),(562,120410684416114),(564,12987485171139580911648),(572,279803768244540444497489870862),(586,100617260572822),(619,309519165923766780676683456544),(647,3023201),(659,15705333875),(661,129208120270962),(662,15705358563),(663,15436898419),(665,14564384972),(672,98968060395688),(673,8523382168583801094294),(687,1062978720179241074),(698,16443154546),(702,1058472920454586482),(706,819738705199775883),(714,1058470171877408940),(715,309520072839559989372977274906),(723,15906717868),(726,134154512908402),(728,96768432914478),(732,950359589014364275),(742,86441110935733452277014553),(743,124808731189362),(745,16443416690),(746,986406529451376754),(751,102815948193838),(752,1017933926604423282),(754,309519165923793816569373777949),(778,1630431714545877034),(784,15089887040847405711394),(788,309519165923766794971811274812),(792,14942272545964605792262),(799,3318043),(801,3416349),(804,127008022913159),(816,3186983),(819,3350823),(820,115461137514610),(823,986406526230118514),(825,34155069282441135797829663),(827,3481903),(829,34155991687194967395319822),(832,1245217),(833,98967590625448),(834,128651249950750),(846,819754099772031091),(849,3547457),(851,14020088509750865256508),(862,80273610948638),(864,1035908187906162790),(866,127005875183751),(868,3481935),(877,129206173646957),(884,100617260703894),(890,80273610948720),(892,116010826260627),(893,986407080079966322),(903,32342381650910976496230442),(913,990912328974688403),(922,118209782366361),(924,7516577807),(925,101716369694873),(926,37782289539703984942719001),(930,119853277749326),(937,1058472918575571058),(938,10551929453568162258958),(950,6899906535768945041547),(953,1017933926738862194),(954,1010265462141132823407404638240),(965,98967590600871),(972,13577857542692421771312),(990,120410684145750),(992,819735405792378934),(996,80273610948672),(998,34156139261156903793066016),(1000,80273610948686),(1011,8671014676764995158130),(1014,6510223424),(1018,8296297847301297351307029624668192),(1019,102816619602055),(1020,986407080079450226),(1024,1099002568590942322),(1026,8670956105778502656114),(1031,34155991687204313848209440),(1045,8670960626972531286130),(1058,1032495794575179479080858001434),(1096,15436791923),(1097,6899897520321339637874),(1114,23878683261842879380979743),(1122,106390084321065885076414496),(1127,8338910223695779127410),(1138,3383583),(1147,3383599),(1148,12986944725439260139551),(1151,19647258394225192691089440),(1156,3547423),(1158,8670956105778502721650),(1159,1017933924859535474),(1161,11806425149669892284448),(1162,14206428078128464511811598),(1168,124257096343666),(1174,23879015370781403396653070),(1178,19647258394216945615552526),(1183,3514721),(1184,2892097),(1192,3383643),(1200,15435980878),(1201,34154552733070276633559054),(1204,14362787904),(1205,14362787870),(1206,3547439),(1208,14362787964),(1211,3416445),(1221,19647258394225192422604814),(1223,3383631),(1227,1058472920119394418),(1228,23879015370789649801011222),(1235,19647110820264355939139598),(1236,14362239088),(1238,14508844000472858901004302),(1239,279807093454649707523289243680),(1240,8117414155484147163275),(1242,13577312604387119996975),(1243,3481969),(1245,14631010397),(1248,3383659),(1250,995413728706117746),(1252,109412398870107956041179215),(1262,124255217016946),(1275,7416487435123968778406),(1278,13577366650333239574576),(1280,118211594215559),(1288,842273747041992818),(1294,6936818044912748806259),(1298,120410617782426),(1301,124807925784691),(1302,6899902032168378056819),(1305,981904029939548275),(1308,11806479192865420607517),(1318,128105655492774),(1319,12765709902292852490266),(1320,29319845736440270149648410),(1322,8634062633022300176498),(1334,1277985),(1335,34155991763780352463994912),(1339,123617277192009961460531234),(1346,309520072249192106574746091552),(1347,10551929453568162258970),(1350,118761685926023),(1358,111225344855148633803726895),(1361,111225787599529898595065903),(1369,96718234826095207838384153),(1376,819708464737247286),(1377,532377691032703401500782886926),(1383,100059182391311),(1391,14362239054),(1393,11806479192865420779552),(1396,1657453312712507422),(1400,117269494144196338226946082),(1403,111611974221965),(1410,122105197422654854925770786),(1417,102816485294234),(1420,14020088509751939129436),(1430,117657945636953),(1432,96768164479022),(1434,309519165923766780675810918429),(1437,6510223390),(1443,15436529788),(1446,1441237650182111264),(1447,1040450275608019079),(1459,98967590600816),(1465,129208119345182),(1472,127008023060630),(1474,1040450275608289415),(1480,5234892847),(1481,100062068351030),(1487,10551947455322220896270),(1493,103915862761628),(1494,98416425255046),(1505,15906611372),(1509,127008760782983),(1515,15436529697),(1516,15436529728),(1517,15436529742),(1518,15436529760),(1519,15436529776),(1521,12214599767),(1522,15436791990),(1526,12987070831177165439005),(1527,14630494238),(1528,119861130215514),(1529,12322934001327489499150),(1531,4295352335),(1550,127008760971335),(1558,12322906976431257542670),(1560,1053962723422060682),(1578,12987016787981905813536),(1589,119853277749278),(1593,819738702581866553),(1595,12987016787981637378080),(1603,309519165923789313519502458912),(1609,129202415288454),(1619,124806650757288),(1624,10551893420373096783894),(1629,309519165923789306371401580573),(1631,990912328102273181),(1641,85222285762590),(1657,15435489310),(1658,15436529694),(1659,127001244287006),(1664,1040455772226789511),(1666,828762948898177171),(1673,98967590600800),(1680,279803768724178316658479456278),(1684,6442835983),(1685,828762946549137542),(1687,11806425149670160719904),(1689,15435980896),(1692,197919140020263),(1694,23878056036510077672480790),(1703,279807093454708262015361998880),(1712,85769423691837),(1713,981870488190181403),(1715,279803768724178326555694850080),(1719,111234162421339913628229664),(1722,309517351944682983435171766286),(1726,11806618804453869215776),(1727,986391133134307406),(1731,23878388113937700028153887),(1738,824242854582894622),(1740,851283145185796126),(1745,1040450275608043655),(1747,15435563063),(1753,12214755358),(1755,15436529779),(1758,1022419930287661190),(1763,128658296430698),(1769,126456052252696),(1774,85768417288270),(1775,85769423954013),(1776,15704367182),(1785,15435980912),(1790,15435980830),(1793,14362239006),(1798,114856586921469712085499964),(1803,842273747645841542),(1822,13614206068893428342816),(1830,85768417288256),(1837,810742502202212385),(1845,990912328303599755),(1846,13577312604388730609711),(1853,954879131560116373),(1857,126039150752886889338339354),(1860,128658296979562),(1861,126458468417626),(1880,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561585 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa0bcc90d0005 0x544001417b921e 0x61e6bf800282a3 0xa0d9c5df0005) (w 0x56c00141b99b32 0x6f60fd800282b7 0xa0dfce6b0005 0x36f400141c386a6)) (q (w 0x5860b08002839b 0xa0e8ccbf0005 0x287400141df9422 0x6660cc800283d7) (w 0xa0cfc19f0005 0x9dc00141ef8602 0x80e449800283f7 0xa0d2c1a50005))) (q (q (w 0x3c00d41a98352 0x6e3b68002801f 0xa103c7230005 0x6c40014197832e) (w 0x83e17180028363 0xa108c2370005 0x7d4001405980b2 0x856127800283eb)) (q (w 0xa10dca2d0005 0xcc00140918122 0x7060e080028067 0xa10ec2cd0005) (w 0x201400141d983b2 0x7860f080028453 0xa116ca4d0005 0x78c001422f919e)))) (q (q (q (w 0x8d6126800283c7 0xa11bcb130005 0x7b400141e583ca 0x8ee3fb800283db) (w 0xa049c0930005 0x69c001423d9c2e 0x1b60368002834f 0xa088c1110005)) (q (w 0xb9c001415f82be 0x7de0fb8002847f 0xa032c0650005 0x33c00141f983f2) (w 0x7f60fe8002819f 0xa120c7530005 0xc0c001409b8136 0xee01d80028487))) (q (q (w 0x742001c3770005 0x2952122c3e309e2 0x752123c2c7011a 0x91c5f241d581be) (w 0x36dc008852d0176 0x15041ea8128848f 0xe8406481730df6 0x41c07081e90a66)) (q (w 0x19bc0cd8a25001a 0x38622f80a314aa 0x1a403385f70ff1 0x20043b9845b01c2) (w 0x44296819d058e 0x3865f282471b6e 0x22e196808b0421 0x3342778af707b5))))) (q (q (q (q (w 0x341437c81ab01ca 0x1a0c194815d0766 0x1140d381e500de 0x5ba072c0e10116) (w 0x45c3604129813e 0x6c403788910bce 0x5be07080e50156 0x4a603481290479)) (q (w 0x28c1ab8cbb11a1 0x25846e3878d0252 0x440b781430bce 0x39404581fb034a) (w 0x972094cd3301c2 0x714133809f0066 0x53449081b106ea 0x7ec09480c3089a))) (q (q (w 0x44296808b01ca 0x4c2008c02701c2 0x1f4032403384a6 0x1960c5818f0256) (w 0x6240cf85cf1585 0x44a070c0e30256 0x1f422581f71402 0x194070818d09b6)) (q (w 0x1bdc375890912a2 0x3a2c22184f70a36 0x2f7c5f28bdb168e 0x1960088db703c2) (w 0x15fc04281390065 0x270409e8c2d149e 0x1bac484898f12a2 0x13dc28d8c870dee)))) (q (q (q (w 0x3a2c221859307d2 0x2f7c5ed8e89168e 0x2f5c0088cf500ca 0x25c0e3403397ba) (w 0xca41084065812a 0x22c02280cd0d06 0x1140d381e4810b 0x25442e184d8819b)) (q (w 0x31541bc86eb1392 0x215c1f484f7190e 0x25846e388a111a2 0x78400881a50bce) (w 0x2242070c0330a5e 0x38469940e58026 0x1f403940e181ca 0x213c0c6838100e7))) (q (q (w 0x1a8c48488450f52 0x26ec62a86f70dda 0x90c005812b06ae 0x18c0cf814d02be) (w 0x3960d280c3032e 0xd5c4dd8e831d61 0x77c0a6815f0256 0x3ac07b844b019a)) (q (w 0x44072852d045e 0xcc07081a5032e 0xe040398b9e819b 0xd5c422869b0c96) (w 0x57c121800b0256 0x30c031819f029a 0x2443144073834a 0x1140e281f903be)))))) (q (q (q (q (q (w 0x90c07b81170896 0x49411780eb1a26 0x2144039852d1162 0x4406687ab1136) (w 0x6940cb80c30116 0x1b2039c03301c2 0x29b41178109039a 0x30c03980130d02)) (q (w 0x44019808b01c2 0xdc06486828023 0x1184618401383f6 0x642019c06303ca) (w 0x4dc2d880ad0416 0x4d40a14073846e 0x27c11e40cd81be 0x27e06681c1014e))) (q (q (w 0x30c2066c29302e9 0xdc3c540e188ca 0x37c07d40e58192 0x2fc06384b081d7) (w 0x28410080ac81ef 0x4262f5804c81f7 0xce05d80330345 0x20b440c8c87103d)) (q (w 0x17ac089c829104e 0x2941ab80331376 0x1a0c0f2801d02ba 0x44031852702ce) (w 0x13dc537401d808a 0x20b440e8819103e 0xce14985eb1052 0x68a052c5bb0b2d)))) (q (q (q (w 0x149c008811782da 0x8c400e412980c6 0x45c0f2401d8252 0x74031852700de) (w 0x159401941178022 0x149c05081db0aba 0x424256403380c6 0x79405f80c70346)) (q (w 0x4400e81170066 0x36c01081208067 0x1a04032873b0082 0x74019819314da) (w 0x11429381670d06 0x68a00ec01100c6 0x2ac06085b90a86 0x7400882370436))) (q (q (w 0x33c0fe85408043 0x32434e4033833e 0xcc29381850146 0xce010801d0022) (w 0x29c51584b10345 0x3cc2dc8bad1756 0x740f0819f0332 0x1f40d940418066)) (q (w 0x20743bc88191aea 0x36cc34e8827105a 0x149c0c280638bd6 0x7400880330082) (w 0x8600e82370042 0x1a40f581c506e9 0x71a019c07100de 0xcc020c06f00d2))))) (q (q (q (q (w 0x28ac07b81a28067 0x329c13380a7020a 0x440f081eb01d6 0x24b2060c01d0042) (w 0x641c383e9183a 0x35c0e181b50d7a 0x4ac0088097012a 0x149c0c280630033)) (q (w 0x8401980110182 0x11c1134063803a 0x206440f80570c0e 0x17ac2f4804d103a) (w 0x4ac0f081d90282 0x13f405285e4808f 0x20b440e87791032 0x17ac6d98829104e))) (q (q (w 0xcc0318065008e 0x7400880210256 0x4400e80fb0462 0x25c40078bf0803b) (w 0x2cc4047817c8043 0x2dc06f8079043e 0x17dc2e984ad0742 0x118c1d885ad0cd2)) (q (w 0x15c406a805b138a 0x2b0408940338022 0x2f8c1ab85f117e2 0x384201803300ae) (w 0x7940f6806706ea 0x1a0c05d801d0126 0x1a0c0ea8011008a 0x2240334033808a)))) (q (q (q (w 0x44a023c0730156 0xcc02340638be2 0x99c6534047803a 0xd45e580a700b6) (w 0x28c03980470142 0x27da019c0110066 0x17dc25683b901be 0x2fc06381330cd2)) (q (w 0x16c04680d103ca 0x75400e801101aa 0x11601980450d06 0x2b200cc1cd0031) (w 0x19c2a0806101aa 0x11e0088375013a 0x4144ee855901ed 0x15a02dc011014e))) (q (q (w 0x16c4dd835700c6 0x11c09a815101fe 0xcc00880930032 0x11407d801d008a) (w 0x15a00cc05f0022 0x20423280218042 0x8dc05d81550376 0xce00e8019024a)) (q (w 0x21dc443873d0ebd 0x1164dd810b14de 0x33dc3d4870f0f49 0x15944dd8113008a) (w 0xec0c083b714aa 0x2c0b083570126 0x2e4c2c987cc808b 0x25c44b48829103e))))))) (q (q (q (q (q (q (w 0x11402b85f102d6 0x3340b083570126 0x1b411080bb0066 0x148400881cb046e) (w 0x640aa844b024a 0xe044284033803a 0x12cc34d804314a2 0xd5c2aa86071d06)) (q (w 0x2440a080ad0526 0x104030812d01e2 0x4410181cd03ca 0x112c2ba802d024a) (w 0x1060aa80c70256 0x27040c580150c29 0x16dc394871d1212 0x1e421580e30872))) (q (q (w 0x15bc2ff83a1169e 0x60422b802b0aca 0xa4c00684030076 0x884010801102ea) (w 0xb401b8071013a 0x49429081cf0b4e 0x24c01980410256 0x74008801902aa)) (q (w 0x2e4c0a587cc802b 0x17c41b58829103e 0x33402b897112d2 0x2c0a9845f09ca) (w 0x31c020800d002a 0x24c00c81550066 0xcc2006c011003a 0x345368681006e)))) (q (q (q (w 0x7400c802d0aea 0x6640a38baa801b 0x27c18b4015833e 0xca410280850033) (w 0x3400880cb0422 0x6e472d8934803b 0x16405783570192 0xcbc06c801d01c6)) (q (w 0x22c053829300fa 0x8441948205010a 0x7600680110196 0x2ba44d380e30031) (w 0x6541c1869f136e 0x149c0938565003a 0x22c06c81df002a 0xa4c03e832f0632))) (q (q (w 0xca41028085014e 0x3400880cb0422 0x86410086bc802b 0x36404b868100fa) (w 0x29c149832f0632 0x54030812b010a 0x32c1088329040a 0xdb200cc011001a)) (q (w 0x78c35e8035045a 0x640ca821919a6 0x36400a812b00c2 0xa4c03e832f0632) (w 0xca41028085014e 0x4400680cb0422 0x6bc13587c6801b 0x23dc4c780288023))))) (q (q (q (q (w 0x244c40786990aca 0x13c2c64015853a 0xf8c36d401987f6 0xa6159827e803b) (w 0xf8c27881d10ef1 0x1b345f98c550a06 0x23945cf402d8dee 0x13c40df40338d32)) (q (w 0x12c0a287c10a36 0x17a402b8461169e 0xb44848cb101c6 0x20640268b93064e) (w 0x1f3201ac829001a 0x207a01bc29d06d6 0x5144624035806a 0x17a402b881f1726))) (q (q (w 0x1344148035103a 0x345678819105a 0xd62f5879d1b6e 0x64051826f1785) (w 0x6608c8069009e 0x1924649806f03e5 0xd400c81a3001a 0x6f45198ac28083)) (q (w 0x514690860301c6 0x217c42788c509ee 0x2ca021c443010e 0x9f400d86791376) (w 0x324c0eb81e7047e 0x5418c81bd0422 0x21c2218043053a 0x472021c649001a)))) (q (q (q (w 0x12b401c8559018e 0x1ba43018017095e 0x40c08681bd00a2 0x5e3248c93047a) (w 0x1161ab811b0341 0x25dc26c801d0c21 0x1a6434d85bd12a2 0x1d140228d2f150a)) (q (w 0x221c4258b9110ee 0x5c027800d0086 0xcb40f38210803b 0x2144019840a8087) (w 0x7445b8d291136 0x6c0058041001a 0xd400b804f0086 0x216c6b18164803b))) (q (q (w 0x6c4dd801d0e72 0x15dc0068017009e 0x68c01a80430082 0x47c4a088c4803b) (w 0x13c00c801b0f52 0x3402180170f72 0x1e943d587b5006a 0x5e00e8e03003a)) (q (w 0x14cc1ff84e51519 0x99401c811d0836 0x324c107823b0222 0x5c0ad852f0136) (w 0x5c4488035001a 0x7ec03587c8802f 0x3934427820703a2 0x51462a88c509e2)))))) (q (q (q (q (q (w 0x164c02a84b3170a 0x1f1c42c88510fda 0x124c043854510be 0x24fc23482f08033) (w 0x19ec33c80e30aca 0x8440eb827d135a 0x21c22180150632 0x14c4b14015853a)) (q (w 0x9ea00ec29d1316 0x176c384831914ee 0x1c69c81ff0422 0x110421e801d03ae) (w 0xe6c39489b51cda 0x22ac0b488b1116e 0x6414e80150fb6 0x21c021854505ee))) (q (q (w 0x13fc30540158346 0x7422280070bb6 0x1d2c3cc89b51ade 0x1e1cd86f70e52) (w 0x3774276806b0035 0x8d42dd860b09e2 0x221c0d487d1030e 0x4e426d40199102)) (q (w 0x34c58c83650b7a 0x6443b803d0e8a 0x11141a2875f0012 0x1d2c3cc89b50aca) (w 0x1b9437b87130e52 0x1c041807f0086 0xbdc43d88791bc2 0x221c4258b911102)))) (q (q (q (w 0x1f42004c5450f9e 0x6f411081f10036 0xda418c801f0422 0x4bc48983670342) (w 0xbdc00486a312da 0x1f3c43d80430a8a 0x345c8884b110e 0x3401a801515be)) (q (w 0x164c0034009802e 0x1f8445c88d1115e 0xbdc0438dc70bce 0x240188961053a) (w 0x1e00b800d006a 0x34c25981150ed5 0x2645988bf0eea 0x2640c186c51cf5))) (q (q (w 0x74c009807708aa 0x183c2788ddf027e 0x188416a85dd16ce 0x38c0958b810012) (w 0x1a64472818f031a 0x10c3f488bf06fe 0x3442d8299052a 0x22cc37b81770e96)) (q (w 0x4043b5401391b6 0x22fc3ba80d30012 0x2292004c8b302ee 0x188400985dd0d4e) (w 0x1bdc3a5800914ee 0x22cc46d87e9117e 0x3442d8299052a 0x40ee827e8027))))) (q (q (q (q (w 0x13440fd80b50442 0x94318400185ee 0x263c00088a5075e 0x2431f86610dd6) (w 0x29dc0548b0515e2 0x35f40c7818d06ce 0x25b44848a3906fe 0x1fa445f80130d46)) (q (w 0x151445988db1106 0x3442d82990086 0x4042ab84ae8003 0x63a009c4c9068a) (w 0x2c1437b89090412 0x4c3b5832102fe 0x6f40f886f50092 0xa6400083190422))) (q (q (w 0x1fa445f800d052a 0x22cc42d88db1106 0x844009876a8003 0xe0c53b83190646) (w 0x2401186990702 0x34000839b0dee 0x236c44187e9117e 0x1ce44d48df310b6)) (q (w 0x5c0068035000e 0x244c110801e8003 0x1dc4351896d03f6 0x1ca45f7836706d2) (w 0x2a8c6a789af006e 0x2cec02187b90b26 0x1eb43cb82f70f56 0xa7400b87b30f4a)))) (q (q (q (w 0x43da80350f42 0x46fe8545001a 0xd5c110809c8003 0x38c02c893505a6) (w 0xa640bf87f4800f 0x1a643758005052a 0x774115827e8013 0x4e073866705b2)) (q (w 0x2bc433081dd0051 0xc8457140158532 0x1437b86a3002a 0x2a407382990026) (w 0x24472818d1962 0x4e00488f7010e 0x14dc29c8e6d117d 0x5e1978210802b))) (q (q (w 0x2cd2000c2310001 0x87408340198a06 0x6e2be852b00ba 0x634071812b03e9) (w 0x40cb800d1962 0x40cb800d010e 0x1d6c3f680bc803b 0x2b3a00fc8511096)) (q (w 0x15c14e89a70be2 0x2394004402581da 0x236c4148755134e 0x220c3b588bf0fd2) (w 0x15c01287391166 0x8cc2af402581da 0x88412982dd136e 0xb4c49a864f035a)))))))) (q (q (q (q (q (q (w 0x40438cb11a7a 0xa6006829d0a8a 0xc63af831f1031 0x94018802918e5) (w 0x15c5b9800d003e 0x1a04000801b01da 0x374c01180048037 0xa745ed8b4717ba)) (q (w 0x244c350893f0d32 0x26dc008801519ea 0x244c34c869f11ee 0x1a04006801b17b2) (w 0xa8a002c0010076 0x361c5ee88251726 0x401d829d010e 0x1e72011c031001a))) (q (q (w 0x2f640118751063e 0x2f94340801b000a 0x8fc05840058036 0x56437c814f0006) (w 0x4061852b132e 0xcd4462884e8037 0x1bac2f6884d0076 0x214442b801d11ca)) (q (w 0x412181970f42 0x8e34080050036 0xdd413f822102bd 0xc0e581c903ae) (w 0x3400080ef029e 0x43c0888214804b 0x55c110827f03ae 0xc641bf8357029a)))) (q (q (q (w 0x239433b8699004a 0x65c043801d0c9e 0xc600d800d0002 0x65c25c80750f69) (w 0x20aa019c00d0002 0x1d42788bef0966 0xcc3d3803b1ace 0x1d440008197001a)) (q (w 0x88447f40338f56 0x1ed41ba829d02be 0x72c0e481d706ae 0xc64077814f0006) (w 0x1a0401180310066 0x1400d800d0002 0x12cc37d884e800b 0xe4c28e8c2d0746))) (q (q (w 0x8e3f68001001a 0x1442c885112d2 0x1bac32786c917ee 0x20543d085cd11ca) (w 0x1a04006875b1096 0x2e4c134881c8063 0x209c416881f005e 0x401d829d0ce6)) (q (w 0x1612019c00d010e 0xd63378a5503de 0xd43a282e50079 0x27f46b7812b088a) (w 0x25dc4db893f0316 0x1a6c34f86a111ca 0x2e446f08ab30d32 0x1a04000800d0076))))) (q (q (q (q (w 0x221c43c887b0062 0x1d7c07480051102 0x1a0400280331032 0x88c0bf40338062) (w 0x269c16986eb0646 0x207c0c7801311ca 0x208456788190eae 0x25c40b585f10f7e)) (q (w 0x1514019805701da 0xc4340800d000a 0x4c0198be48027 0xec71e8a9c8027) (w 0xce000800d0d0a 0x1e9434080050f72 0xc43ce831f0f56 0x4c4b580130ea2))) (q (q (w 0xc640eb814e8027 0x3414e891304fa 0x8c42c40318002 0x34043800510a2) (w 0x193c3648001032e 0x1a0400e88e50dd6 0xc401d40238026 0x65c00680870046)) (q (w 0x1a6432786770002 0x4c340801d11ca 0x3400f884c8047 0x1c40fa401f8046) (w 0xf40048ddf000e 0x2cb445988bf018a 0x2e437582430ed6 0x1a6400f80310046)))) (q (q (q (w 0x74327867711ca 0x1a040008197010e 0xa003c00d0026 0xcc4d7831906ae) (w 0x65c00686850076 0x412187ab0002 0x2a742878c768013 0x1e9c25c86850f6a)) (q (w 0x1d443d087ab0012 0x343408243000e 0x40098197000a 0xe846808682800b) (w 0x17841fa8039036e 0x37408e812502f6 0x1e000852b0482 0x1a0c1ca85710fcd))) (q (q (w 0x14ac09280390b2a 0x262958241044a 0x4e551850f11f1 0x348200fc087064d) (w 0x982011c84b1c9a 0x117422f807b0292 0x2f94018c001000a 0xd6011885a8067)) (q (w 0x377c6b0821717d9 0x221a01bc8db169a 0x5401b840b0052 0x5600680351afa) (w 0x2144459840b116d 0x1a643758011002a 0x239432189b70cee 0x3d4543864b0c9e)))))) (q (q (q (q (q (w 0xb2005c00b001a 0x2b3c416829d0736 0x205440f88291032 0x4ac038800b1042) (w 0x340008b73000e 0x1e019803100ae 0x1424a80fd1925 0x5e411480010186)) (q (w 0x2f6a003c001000e 0xec0068da70ce6 0x2e4c0b1400b8002 0x205440c8acf104a) (w 0x401d8bdd0016 0x324a008ccf5001a 0x4295857d043a 0x1c00082410012))) (q (q (w 0x1c0088be4800f 0x7240af8374800f 0x85409d823f0396 0xcbc00b80f901fa) (w 0x30c002800d092a 0x1e003801b0002 0x400284630579 0x4602f80068013)) (q (w 0x1407c80fd036d 0xc44158820c802b 0x13c01c8015021e 0x1400080c302be) (w 0x1e0038a6d0022 0x212c07a87bd05d5 0x401187ed17ee 0x66a008c85b001a)))) (q (q (q (w 0x560388001007e 0x46428801112d2 0x38c07a866f00ad 0x460088bd88037) (w 0x221a00fc01f0019 0x22040d08ddd09ae 0x422f803b003e 0x3411c8171001a)) (q (w 0x34841228478803f 0x540b84023810e 0x1064288401f803e 0xb1c03382ef0246) (w 0x1422e845f00f6 0x14b45f2800108b6 0x26645ed4029803e 0x1bec2ea83a307c6))) (q (q (w 0x400680050992 0xa4038801b17ca 0x1c008801f0002 0x1de401188188023) (w 0x4a00dc00d0032 0x20b400d84991726 0x15c00688271052 0x207c40a8001005e)) (q (w 0x146a008c0070022 0x1fb45fb884b028a 0x8400680050992 0x2144427885f09ee) (w 0x22d444340138022 0x64440401b853a 0xa7400d88b50f02 0x8400680010076))))) (q (q (q (q (w 0x135c459401f800e 0x7c45b839f1162 0x44009800d1376 0xd5c4d8401f800e) (w 0x70c44087d109ae 0xa7400d88b50e8a 0x2401d8da30056 0x3400080050992)) (q (w 0x7c11c80070042 0x26008800d0026 0x44004800b0041 0x164c6a788188013) (w 0x2054414882d09ee 0x340038827103a 0x260088009103e 0x543d28c6b1a9d))) (q (q (w 0x1a1400c896b0ee2 0x1e8400687b50f72 0x1c00487b30f56 0x26004879d19e6) (w 0x34ac110806903bd 0x38c07e81d7122a 0x1424a832f002e 0x65c00680870186)) (q (w 0x2e00681a90002 0x26ec706800f00ad 0x940f3835701ca 0xcbc00b87350006) (w 0x25dc04380c3000a 0x7432786770c96 0x90c005800d032e 0x1e00380090002)))) (q (q (w 0x88447f829d0f69 0x2e1ab81d7001a 0x77c034800f0f51 0xc3d382430016) (w 0xcbc00b87351b2a 0x40618005092a 0xe00480070f42 0x10c013400780be)) (q (w 0x852004c003000e 0x125400b86c501ca 0x84c00285ed0576 0x1c061800314da) (w 0x90002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  intro h59 h72 h79 h95 h97 h103 h112 h124 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561585 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4024,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z981 18),(R (R Z1901 u97 97) u103 103),(R u128 (R u124 Z3115 124) 128)⟩,⟨⟨Z315,(R Z4109 u103 103),Z315,Z315⟩,Z1156,(R u98 Z2148 98),Z3559⟩,⟨Z548,(R u59 Z1361 59),Z2343,Z3784⟩,⟨Z721,(R (R Z1630 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u98 Z1943 98),Z3328⟩,⟨⟨(R u72 Z405 72),Z4127,(R u72 Z405 72),(R u72 Z405 72)⟩,Z1200,(R Z2192 u47 47),Z3618⟩,⟨Z612,Z1406,Z2488,Z3828⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2778,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4060,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1063,Z2017,Z3451⟩,⟨⟨(R u65 Z446 65),(R Z4146 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1267,(R u124 Z2252 124),Z3668⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),Z2922,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4079 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2103,Z3498⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),Z2307,Z3738⟩,⟨Z690,Z1507,(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨Z949,Z1850,(R u124 Z2994 124),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4028,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z986 18),(R u34 Z1910 34),Z3197⟩,⟨⟨(R u72 Z329 72),Z4114,(R u72 Z329 72),(R u72 Z329 72)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3582⟩,⟨(R Z560 u79 79),Z1375,Z2364,Z3800⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4046 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u98 Z1950 98),Z3341⟩,⟨⟨(R u1 Z417 1),(R Z4132 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1230 u96 96) u120 120),Z2211,Z3633⟩,⟨Z617,(R u124 Z1424 124),Z2513,Z3832⟩,⟨(R u72 Z814 72),Z1753,(R (R Z2805 u120 120) u126 126),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4065 u96 96),Z194,Z194⟩,Z1070,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3460⟩,⟨⟨(R u65 Z452 65),(R Z4152 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,(R u124 Z2259 124),Z3684⟩,⟨Z653,Z1490,(R u59 Z2602 59),Z3878⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2946,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),(R Z2112 u97 97),Z3517⟩,⟨Z518,(R u82 Z1319 82),(R Z2324 u111 111),Z3756⟩,⟨Z701,Z1515,Z2654,Z3935⟩,⟨Z953,Z1866,(R u63 (R u59 Z3030 59) 63),(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u72 Z387 72),Z4118,(R u72 Z387 72),(R u72 Z387 72)⟩,(R (R Z1181 u95 95) u119 119),Z2166,Z3595⟩,⟨Z586,(R (R Z1390 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3808⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1720 34),Z2753,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1046,(R (R Z1979 u47 47) u55 55),Z3417⟩,⟨⟨(R u1 Z424 1),(R Z4136 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨Z621,(R u124 Z1436 124),(R Z2539 u97 97),Z3850⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R (R Z2880 u55 55) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4070 u96 96) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),Z2083,Z3465⟩,⟨⟨Z486,(R Z4157 u126 126),Z486,Z486⟩,Z1285,Z2276,Z3703⟩,⟨(R Z665 u79 79),(R (R Z1497 u95 95) u125 125),(R Z2617 u55 55),(R Z3919 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4097,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3525⟩,⟨Z529,(R u82 Z1331 82),Z2329,Z3761⟩,⟨Z707,Z1534,(R u124 Z2682 124),(R Z3940 u79 79)⟩,⟨Z963,Z1875,(R u63 (R u59 Z3037 59) 63),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4038 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z3321⟩,⟨⟨(R u72 Z401 72),(R Z4123 u126 126),(R u72 Z401 72),(R u72 Z401 72)⟩,Z1187,(R u59 Z2180 59),Z3614⟩,⟨Z593,Z1394,(R (R Z2458 u47 47) u64 64),Z3817⟩,⟨Z781,(R u98 Z1737 98),Z2762,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4056 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z2011,Z3427⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,Z2230,Z3654⟩,⟨Z631,Z1455,(R u34 (R u18 Z2560 18) 34),Z3857⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1794 u97 97) u103 103),Z2912,(R (R Z3980 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4074 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),Z2094,Z3491⟩,⟨⟨Z492,(R Z4162 u120 120),Z492,Z492⟩,(R u18 Z1293 18),(R (R Z2297 u47 47) u61 61),Z3726⟩,⟨Z669,Z1501,Z2636,Z3924⟩,⟨Z922,(R u98 Z1837 98),Z2965,Z3998⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z4105 u103 103) u112 112),(R u72 Z288 72),(R u72 Z288 72)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3542⟩,⟨Z541,(R u59 Z1345 59),Z2333,Z3765⟩,⟨Z717,Z1620,Z2719,Z3944⟩,⟨Z970,Z1888,(R u128 (R u124 Z3110 124) 128),(R Z4019 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4025 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z982 18),(R (R Z1904 u97 97) u103 103),(R u128 (R u124 Z3116 124) 128)⟩,⟨⟨Z317,(R (R Z4110 u103 103) u120 120),Z317,Z317⟩,Z1158,(R u98 Z2151 98),Z3560⟩,⟨Z554,(R Z1362 u31 31),Z2345,Z3793⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),Z2732,Z3950⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u98 Z1944 98),Z3335⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,(R Z1205 u8 8),Z2198,Z3619⟩,⟨Z613,Z1411,Z2499,Z3829⟩,⟨Z790,Z1746,Z2789,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4061 u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1064,Z2019,Z3452⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1268,Z2253,Z3670⟩,⟨Z650,Z1478,(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1803 34),(R u59 Z2926 59),Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4081,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),Z2106,Z3500⟩,⟨Z512,(R u18 Z1305 18),Z2311,Z3739⟩,⟨Z694,Z1509,(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z950,Z1852,(R u124 Z2995 124),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4029,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u72 Z332 72),(R Z4115 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,(R Z1178 u119 119),(R u98 Z2160 98),Z3589⟩,⟨Z565,Z1381,(R (R Z2376 u112 112) u126 126),Z3801⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,Z1955,Z3343⟩,⟨⟨(R u1 Z420 1),(R Z4133 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨Z618,Z1428,Z2525,Z3847⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1764,Z2872,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4067 u96 96) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1072,Z2064,Z3462⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1277,(R u124 Z2265 124),Z3686⟩,⟨Z654,(R Z1494 u95 95),(R u59 Z2603 59),Z3879⟩,⟨(R u82 Z907 82),(R u34 Z1814 34),Z2947,Z3989⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4091,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z3519⟩,⟨Z519,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨Z702,Z1516,Z2666,(R Z3936 u120 120)⟩,⟨Z960,Z1867,(R u63 (R u59 Z3031 59) 63),(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),(R u34 Z1922 34),Z3317⟩,⟨⟨(R u72 Z392 72),Z4119,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1182,Z2170,Z3596⟩,⟨Z587,(R Z1391 u123 123),Z2446,Z3809⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),Z2755,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4053 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1048,(R (R Z1982 u47 47) u55 55),Z3420⟩,⟨⟨(R u1 Z426 1),(R (R Z4137 u112 112) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,Z2223,Z3642⟩,⟨Z622,(R u124 Z1440 124),Z2541,Z3852⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R (R Z2881 u55 55) u64 64),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4071 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),Z2088,Z3467⟩,⟨⟨Z488,(R Z4158 u120 120),Z488,Z488⟩,Z1286,Z2283,Z3706⟩,⟨(R Z666 u79 79),(R Z1498 u125 125),Z2623,Z3921⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4101 u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1129,(R u34 Z2125 34),Z3536⟩,⟨Z530,(R u82 Z1332 82),Z2330,Z3762⟩,⟨Z713,(R (R Z1548 u96 96) u126 126),(R u124 Z2693 124),Z3941⟩,⟨Z964,Z1877,(R (R u59 Z3042 59) u60 60),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4039,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z3323⟩,⟨⟨(R u72 Z402 72),(R Z4124 u112 112),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1189,(R u59 Z2184 59),Z3615⟩,⟨Z594,Z1395,(R (R Z2459 u47 47) u64 64),Z3823⟩,⟨Z783,(R u98 Z1739 98),Z2767,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z2013,Z3434⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1262,Z2236,Z3661⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1795 u97 97) u103 103),(R u59 Z2914 59),Z3981⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4075 u96 96) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2096,Z3493⟩,⟨⟨Z497,(R (R Z4164 u120 120) u126 126),Z497,Z497⟩,(R u18 Z1297 18),(R (R Z2299 u47 47) u61 61),Z3729⟩,⟨(R Z670 u79 79),Z1502,(R (R Z2641 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨Z938,(R u98 Z1838 98),Z2971,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4106 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3543⟩,⟨Z542,(R u59 Z1350 59),Z2335,Z3767⟩,⟨Z718,Z1623,(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨(R u18 Z971 18),Z1898,(R u124 Z3112 124),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4026,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z983 18),Z1905,(R u124 Z3117 124)⟩,⟨⟨Z318,(R Z4111 u103 103),Z318,Z318⟩,Z1167,(R u98 Z2152 98),Z3572⟩,⟨Z558,Z1369,Z2351,Z3794⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2733,Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u98 Z1948 98),Z3337⟩,⟨⟨(R u1 Z408 1),(R Z4129 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u72 Z1211 72),Z2200,Z3620⟩,⟨Z614,(R Z1418 u60 60),Z2511,Z3830⟩,⟨Z793,Z1751,(R (R Z2800 u120 120) u126 126),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4062,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1065,Z2025,Z3456⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1271,(R u124 Z2257 124),Z3680⟩,⟨Z651,Z1479,Z2594,Z3875⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),(R u59 Z2927 59),Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2109,Z3505⟩,⟨Z513,(R u18 Z1306 18),Z2320,Z3741⟩,⟨Z695,Z1510,Z2647,(R Z3931 u112 112)⟩,⟨Z951,Z1854,(R Z3016 u126 126),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4030 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),(R u34 Z1916 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4116,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3591⟩,⟨Z573,(R Z1388 u95 95),(R (R Z2378 u112 112) u126 126),Z3803⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1714 34),(R (R Z2750 u119 119) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4049 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,Z1962,Z3357⟩,⟨⟨(R u1 Z421 1),(R Z4134 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z619,(R u124 Z1429 124),(R Z2537 u97 97),Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2875,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4068 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,Z2070,Z3463⟩,⟨⟨Z462,(R Z4154 u120 120),Z462,Z462⟩,Z1280,(R u124 Z2269 124),Z3688⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R u59 Z2608 59),Z3881⟩,⟨(R u82 Z909 82),Z1824,Z2948,Z3991⟩⟩,⟨⟨⟨Z244,Z4093,Z244,Z244⟩,(R u82 Z1119 82),(R Z2115 u97 97),Z3521⟩,⟨Z522,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3759⟩,⟨Z704,Z1525,(R Z2671 u60 60),Z3937⟩,⟨Z961,Z1868,(R u63 (R u59 Z3035 59) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4035 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),(R u34 Z1924 34),Z3318⟩,⟨⟨(R u72 Z398 72),(R Z4120 u120 120),(R u72 Z398 72),(R u72 Z398 72)⟩,Z1184,(R u59 Z2173 59),Z3604⟩,⟨Z588,(R (R Z1392 u95 95) u123 123),Z2450,Z3813⟩,⟨Z778,(R u98 Z1735 98),Z2756,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R (R Z1983 u47 47) u55 55),Z3422⟩,⟨⟨Z429,(R Z4138 u112 112),Z429,Z429⟩,Z1254,Z2224,Z3644⟩,⟨Z628,(R Z1441 u96 96),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),Z1782,(R (R Z2883 u55 55) u64 64),(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4072 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z2091,Z3488⟩,⟨⟨Z489,Z4159,Z489,Z489⟩,Z1288,Z2285,Z3716⟩,⟨(R Z667 u79 79),(R (R Z1499 u95 95) u125 125),Z2624,Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨Z281,(R Z4103 u103 103),Z281,Z281⟩,Z1132,(R u34 Z2128 34),Z3538⟩,⟨Z531,Z1337,Z2331,Z3763⟩,⟨Z715,(R (R Z1552 u96 96) u126 126),(R Z2696 u120 120),Z3942⟩,⟨Z966,Z1886,(R u128 (R u124 Z3108 124) 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4040,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z3325⟩,⟨⟨(R u72 Z403 72),Z4125,(R u72 Z403 72),(R u72 Z403 72)⟩,Z1191,(R u59 Z2186 59),Z3616⟩,⟨Z595,Z1399,(R (R Z2460 u47 47) u64 64),Z3826⟩,⟨Z784,(R u98 Z1740 98),Z2768,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z150,Z4058,Z150,Z150⟩,Z1058,Z2014,Z3439⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1264,Z2241,Z3663⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R u18 Z886 18),Z1799,(R u59 Z2915 59),Z3982⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4076 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z2100,Z3495⟩,⟨⟨Z498,(R Z4166 u126 126),Z498,Z498⟩,(R u18 Z1299 18),(R (R Z2300 u47 47) u61 61),Z3733⟩,⟨Z671,Z1503,(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨Z941,(R u98 Z1839 98),Z2972,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4107 u103 103),Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3546⟩,⟨Z546,(R u59 Z1351 59),Z2339,Z3773⟩,⟨Z719,(R (R Z1628 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),(R Z3946 u96 96)⟩,⟨(R u18 Z972 18),(R (R Z1899 u97 97) u103 103),(R u124 Z3113 124),(R Z4022 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4027,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z985 18),(R u34 Z1906 34),(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z320,(R (R Z4113 u103 103) u126 126),Z320,Z320⟩,(R Z1176 u95 95),(R u98 Z2154 98),Z3579⟩,⟨(R Z559 u79 79),Z1370,Z2362,Z3799⟩,⟨Z726,(R u34 (R u1 Z1666 1) 34),Z2745,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z113,Z4045,Z113,Z113⟩,Z1037,(R u98 Z1949 98),Z3339⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u72 Z1214 72),Z2205,Z3632⟩,⟨Z616,Z1423,Z2512,Z3831⟩,⟨Z796,Z1752,(R (R Z2801 u120 120) u126 126),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4064 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,Z2028,Z3458⟩,⟨⟨(R u65 Z450 65),(R Z4151 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2258,Z3682⟩,⟨Z652,Z1481,(R u59 Z2596 59),Z3877⟩,⟨(R u82 Z903 82),(R u34 Z1811 34),(R u59 Z2928 59),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4085 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),(R Z2111 u97 97),Z3506⟩,⟨Z517,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z700,Z1513,Z2653,Z3934⟩,⟨Z952,Z1855,(R u63 (R u59 Z3029 59) 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u34 Z1917 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u72 Z384 72),Z4117,(R u72 Z384 72),(R u72 Z384 72)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3594⟩,⟨Z575,(R (R Z1389 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3806⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4050 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1044,Z1971,Z3405⟩,⟨⟨(R u1 Z423 1),(R Z4135 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨Z620,(R u124 Z1430 124),(R Z2538 u97 97),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,Z2878,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4069 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z2076,Z3464⟩,⟨⟨(R Z484 u2 2),Z4155,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1282,(R Z2271 u112 112),Z3697⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R u59 Z2614 59),Z3918⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2958,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4095 u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,(R u82 Z1120 82),Z2117,Z3524⟩,⟨Z525,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3760⟩,⟨Z705,Z1532,(R u124 Z2681 124),(R Z3939 u126 126)⟩,⟨Z962,Z1874,(R u63 (R u59 Z3036 59) 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z3319⟩,⟨⟨(R u72 Z400 72),Z4121,(R u72 Z400 72),(R u72 Z400 72)⟩,Z1186,(R u59 Z2178 59),Z3613⟩,⟨Z590,(R (R Z1393 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3816⟩,⟨Z780,(R u98 Z1736 98),Z2761,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R (R Z1984 u47 47) u55 55),Z3424⟩,⟨⟨(R u65 Z434 65),(R (R Z4140 u112 112) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1259,Z2228,Z3651⟩,⟨Z630,Z1447,(R u34 (R u18 Z2557 18) 34),Z3855⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,(R (R Z2884 u55 55) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4073 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),Z2093,Z3489⟩,⟨⟨Z491,(R Z4161 u126 126),Z491,Z491⟩,(R u18 Z1290 18),Z2294,Z3725⟩,⟨(R Z668 u79 79),Z1500,Z2630,Z3923⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4104 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1135,(R u34 Z2131 34),Z3540⟩,⟨Z536,Z1341,Z2332,Z3764⟩,⟨Z716,Z1617,Z2700,Z3943⟩,⟨Z967,Z1887,(R u128 (R u124 Z3109 124) 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4041 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u98 Z1942 98),Z3327⟩,⟨⟨(R u72 Z404 72),Z4126,(R u72 Z404 72),(R u72 Z404 72)⟩,Z1197,(R u59 Z2190 59),Z3617⟩,⟨Z596,Z1400,(R Z2461 u64 64),Z3827⟩,⟨Z787,(R u98 Z1742 98),Z2776,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4059,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1059,Z2016,Z3447⟩,⟨⟨(R u65 Z443 65),(R Z4145 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1265,(R Z2247 u60 60),Z3665⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u18 Z887 18),(R u34 Z1801 34),(R u59 Z2916 59),Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4078 u96 96) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2102,Z3496⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨Z681,Z1504,(R Z2644 u123 123),(R Z3928 u103 103)⟩,⟨Z948,(R u98 Z1841 98),(R Z2989 u60 60),Z4003⟩⟩,⟨⟨⟨Z314,(R Z4108 u103 103),Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3553⟩,⟨Z547,(R u59 Z1357 59),Z2341,Z3774⟩,⟨Z720,(R (R Z1629 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R u18 Z974 18),(R (R Z1900 u97 97) u103 103),(R u128 (R u124 Z3114 124) 128),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
