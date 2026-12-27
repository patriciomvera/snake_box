import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058227) (lf 129758144315562) (lf 141838208024582)) (node (lf 1812127763) (lf 139100906021045) (lf 1121530463204868280) (lf 1812127763)) (node (lf 103914386186389) (lf 14027432139) (lf 3457359) (lf 103914386186389)) (node (lf 129204361715851) (lf 119311441666201) (lf 105564793733166) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 12282388631) (lf 1135039063399170220) (lf 84122371432583)) (node (lf 954862087519248530) (lf 1532087) (lf 3162371) (lf 954862087519248530)) (node (lf 2214830105) (lf 7583965201) (lf 3457383) (lf 2214830105)) (node (lf 15906218125) (lf 14832803997) (lf 138550948364346) (lf 15906218125))) (node (node (lf 11476787339) (lf 136901614280857) (lf 134706483716275) (lf 11476787339)) (node (lf 101715094462613) (lf 14228750536) (lf 3522847) (lf 101715094462613)) (node (lf 1482925) (lf 5973385299) (lf 3506553) (lf 1482925)) (node (lf 62126769446953) (lf 1612345848116068390) (lf 128658296356966) (lf 62126769446953))) (node (node (lf 1171471) (lf 12685107355) (lf 139104933028021) (lf 1171471)) (node (lf 1946378251) (lf 13490512009) (lf 3424567) (lf 1946378251)) (node (lf 7046832169) (lf 1540278906820018198) (lf 102264782405656) (lf 7046832169)) (node (lf 32439284424723) (lf 136904835915977) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 9799024774) (lf 12416622741) (lf 13429788191944845393964) (lf 9799024774)) (node (lf 14161191059) (lf 106115557138589) (lf 942187) (lf 14161191059)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3359063) (lf 8117288054694580748428)) (node (lf 1417261) (lf 1117012018962530504) (lf 105565330604086) (lf 1417261))) (node (node (lf 92919001391241) (lf 35737953558569) (lf 1657386792259289136) (lf 92919001391241)) (node (lf 47832447000599) (lf 1581121) (lf 3326211) (lf 47832447000599)) (node (lf 4362346513) (lf 114912656949392) (lf 3342697) (lf 4362346513)) (node (lf 1360113478899417126) (lf 139103053717661) (lf 128655746220096) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 136901614182553) (lf 134156727894194) (lf 13624500363)) (node (lf 101715094446217) (lf 118210990497927) (lf 3309861) (lf 101715094446217)) (node (lf 56628540203047) (lf 16443416787) (lf 3342715) (lf 56628540203047)) (node (lf 97318524493969) (lf 127008828350631) (lf 131957099724906) (lf 97318524493969))) (node (node (lf 3154239499) (lf 12550824107) (lf 1135043461982617780) (lf 3154239499)) (node (lf 10404224881745549475850) (lf 15638143177) (lf 3277117) (lf 10404224881745549475850)) (node (lf 11342766217) (lf 118761685926038) (lf 126454038577176) (lf 11342766217)) (node (lf 133603213615283) (lf 132506789159081) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 13355786375) (lf 9002857885867424759956) (lf 139104127639757) (lf 13355786375)) (node (lf 12013756563) (lf 139101174472861) (lf 2072701) (lf 12013756563)) (node (lf 2214813719) (lf 14832738445) (lf 3539287) (lf 2214813719)) (node (lf 11879686315) (lf 14832787611) (lf 128655075131446) (lf 11879686315))) (node (node (lf 1138699) (lf 66524816023577) (lf 132506990543024) (lf 1138699)) (node (lf 118207768879251) (lf 1441187618644951072) (lf 3514795) (lf 118207768879251)) (node (lf 106113677893785) (lf 133605092925651) (lf 3457393) (lf 106113677893785)) (node (lf 11879702699) (lf 194621209395299) (lf 1753174) (lf 11879702699))) (node (node (lf 95118293049483) (lf 4094124083) (lf 13724936101522781667380) (lf 95118293049483)) (node (lf 6789122479188201341064) (lf 126457260597382) (lf 3359023) (lf 6789122479188201341064)) (node (lf 127004935774343) (lf 16443482325) (lf 100065222246416) (lf 127004935774343)) (node (lf 132503030833297) (lf 127008761233574) (lf 136355548954736) (lf 132503030833297))) (node (node (lf 95667176464522) (lf 1548349) (lf 1693419988130136120) (lf 95667176464522)) (node (lf 10537361547) (lf 1663051) (lf 3473729) (lf 10537361547)) (node (lf 15637881001) (lf 1777753) (lf 138548666662936) (lf 15637881001)) (node (lf 1089971177462849682) (lf 1117020816129196200) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 11208417415) (lf 1396146674501730326) (lf 139104396091565) (lf 11208417415)) (node (lf 86321931657363) (lf 9298010295745849426076) (lf 139104597409980) (lf 86321931657363)) (node (lf 157232310468622) (lf 183623811121166) (lf 3228003) (lf 157232310468622)) (node (lf 11879686285) (lf 14765670554) (lf 1523770) (lf 11879686285))) (node (node (lf 5033385995) (lf 136901614297257) (lf 7852679219) (lf 5033385995)) (node (lf 963870385950048390) (lf 178126521466952) (lf 3359007) (lf 963870385950048390)) (node (lf 105563922071696) (lf 14430134419) (lf 3252619) (lf 105563922071696)) (node (lf 35737416622121) (lf 16242262243) (lf 1966192) (lf 35737416622121))) (node (node (lf 112711552868493) (lf 3959840795) (lf 139104664576213) (lf 112711552868493)) (node (lf 7969822190145161576584) (lf 7047159881) (lf 3522863) (lf 7969822190145161576584)) (node (lf 1035927981531660455) (lf 47834326425623) (lf 126453501706256) (lf 1035927981531660455)) (node (lf 132504104607889) (lf 13282196222757367775272) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 7674566190327676371080) (lf 68723839311901) (lf 136905574121688) (lf 7674566190327676371080)) (node (lf 837755303000948874) (lf 15772246155) (lf 3293509) (lf 837755303000948874)) (node (lf 58827026571307) (lf 12691900403601361141784) (lf 1277980) (lf 58827026571307)) (node (lf 7852171315) (lf 130307900334251) (lf 7852171315) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 12148170901) (lf 1062978719843958954) (lf 1138823)) (node (lf 3422773267) (lf 103916399599773) (lf 1024115) (lf 3422773267)) (node (lf 103914386137229) (lf 14832738507) (lf 3490127) (lf 103914386137229)) (node (lf 129205167022219) (lf 136903762043033) (lf 1425454) (lf 129205167022219))) (node (node (lf 110510650499207) (lf 100617327796375) (lf 1657386792527921232) (lf 110510650499207)) (node (lf 1237015) (lf 1532079) (lf 3227907) (lf 1237015)) (node (lf 2214830097) (lf 132505178579089) (lf 3506535) (lf 2214830097)) (node (lf 8707709976289488486540) (lf 16980353229) (lf 117660629778496) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 106115288604825) (lf 134706483585203) (lf 13624270987)) (node (lf 119307280507029) (lf 1630279) (lf 3178789) (lf 119307280507029)) (node (lf 12081004712) (lf 7852466261) (lf 3539321) (lf 12081004712)) (node (lf 62126769446929) (lf 1612345298024710182) (lf 131956831289446) (lf 62126769446929))) (node (node (lf 3154255887) (lf 103916399648939) (lf 1135043461982863572) (lf 3154255887)) (node (lf 3959660571) (lf 14564335817) (lf 3473719) (lf 3959660571)) (node (lf 7046897705) (lf 119311441748167) (lf 105563317338136) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 136904835915945) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 1105927) (lf 16443187381) (lf 139104396091627) (lf 1105927)) (node (lf 10403111059) (lf 139101174472885) (lf 942139) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3424599) (lf 8117414157133615939732)) (node (lf 4094009387) (lf 977398781112287384) (lf 117659958689846) (lf 4094009387))) (node (node (lf 110511187435657) (lf 35737953558553) (lf 132507057856689) (lf 110511187435657)) (node (lf 3691175955) (lf 35737953509409) (lf 3350935) (lf 3691175955)) (node (lf 35736342732825) (lf 1728595) (lf 3244397) (lf 35736342732825)) (node (lf 1360113478899417102) (lf 139103053652125) (lf 131954281152576) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 7084382990303170461848) (lf 134156727763122) (lf 7453250302387237781643)) (node (lf 119307280490633) (lf 127007083520135) (lf 3326245) (lf 119307280490633)) (node (lf 10847144907794660253702) (lf 14295916693) (lf 3383707) (lf 10847144907794660253702)) (node (lf 132503030849681) (lf 127558852821190) (lf 133056611369066) (lf 132503030849681))) (node (node (lf 3154239495) (lf 12550824091) (lf 2039929) (lf 3154239495)) (node (lf 102814874558611) (lf 14564270217) (lf 3350935) (lf 102814874558611)) (node (lf 15637749927) (lf 972895731106496662) (lf 128653061865496) (lf 15637749927)) (node (lf 133602945163411) (lf 136904835670185) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 139104127639725) (lf 10134610055)) (node (lf 14161240211) (lf 139100905971869) (lf 139104664527037) (lf 14161240211)) (node (lf 2214813711) (lf 15906480269) (lf 3293529) (lf 2214813711)) (node (lf 12684992683) (lf 14832722075) (lf 131953610063926) (lf 12684992683))) (node (node (lf 1812062219) (lf 101717107974297) (lf 132506722107568) (lf 1812062219)) (node (lf 100615582834823) (lf 12953559225) (lf 3547567) (lf 100615582834823)) (node (lf 106113677893777) (lf 118211795902611) (lf 3482023) (lf 106113677893777)) (node (lf 792729753094504590) (lf 133606435250403) (lf 131955757547606) (lf 792729753094504590))) (node (node (lf 112710479093899) (lf 4094124075) (lf 139104933028083) (lf 112710479093899)) (node (lf 7969714099905612644488) (lf 1646665) (lf 3440943) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 14832803989) (lf 102264245534736) (lf 127005338427527)) (node (lf 106114751733905) (lf 1908841) (lf 138554572243056) (lf 106114751733905))) (node (node (lf 95667176464518) (lf 35738222026781) (lf 1693419987324829752) (lf 95667176464518)) (node (lf 12550643867) (lf 1486246156249423882) (lf 3506497) (lf 12550643867)) (node (lf 15637749897) (lf 66526426882133) (lf 100066027552796) (lf 15637749897)) (node (lf 1089973376620322962) (lf 1117024664621220008) (lf 1089973376620322962) (lf 1089973376620322962)))) (node (node (node (lf 13355901063) (lf 1396146124410372118) (lf 139104127393965) (lf 13355901063)) (node (lf 117108257235091) (lf 1581243) (lf 139104597278908) (lf 117108257235091)) (node (lf 157232310435854) (lf 183623408467982) (lf 3342691) (lf 157232310435854)) (node (lf 15906250925) (lf 14765605018) (lf 128655343566906) (lf 15906250925))) (node (node (lf 5033517067) (lf 136901614297241) (lf 7718199347) (lf 5033517067)) (node (lf 1253401) (lf 1679561) (lf 3440927) (lf 1253401)) (node (lf 160532187676712) (lf 133605092909203) (lf 3375481) (lf 160532187676712)) (node (lf 35737416622097) (lf 1892455) (lf 1982578) (lf 35737416622097))) (node (node (lf 112711552966797) (lf 3959775259) (lf 139104664576181) (lf 112711552966797)) (node (lf 7969822190145161560200) (lf 14027399367) (lf 3277107) (lf 7969822190145161560200)) (node (lf 1035927981531652230) (lf 1540279456911474758) (lf 131951059927056) (lf 1035927981531652230)) (node (lf 7084346957107568115856) (lf 136905372803303) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 7674638247921714299016) (lf 95509714816837451367415836) (lf 136905574121656) (lf 7674638247921714299016)) (node (lf 1286173) (lf 128656552321162) (lf 3244363) (lf 1286173)) (node (lf 10994736881380184383498) (lf 136903762043093) (lf 126454307012636) (lf 10994736881380184383498)) (node (lf 4094107701) (lf 130307900137643) (lf 4094107701) (lf 4094107701))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 129207784521898) (lf 1204359)) (node (lf 5570256915) (lf 139100906021037) (lf 1024107) (lf 5570256915)) (node (lf 121508719730837) (lf 15906480331) (lf 3539279) (lf 121508719730837)) (node (lf 837765199746654346) (lf 136903762026649) (lf 131953073193006) (lf 837765199746654346))) (node (node (lf 92919001325703) (lf 1515577) (lf 1657386792527921200) (lf 92919001325703)) (node (lf 3691192343) (lf 1499311) (lf 3285391) (lf 3691192343)) (node (lf 4362346525) (lf 132505178546321) (lf 3539303) (lf 4362346525)) (node (lf 1433647) (lf 14832738461) (lf 1572928) (lf 1433647))) (node (node (lf 11476885643) (lf 136902151184553) (lf 133605898215603) (lf 11476885643)) (node (lf 101715094462601) (lf 6912925767) (lf 3195173) (lf 101715094462601)) (node (lf 1368103) (lf 14564368595) (lf 3187075) (lf 1368103)) (node (lf 106114751783085) (lf 128108608643271) (lf 136354877866086) (lf 106114751783085))) (node (node (lf 139279) (lf 103916399648923) (lf 1135043461982863540) (lf 139279)) (node (lf 3959644179) (lf 15638077641) (lf 3506487) (lf 3959644179)) (node (lf 11879653543) (lf 118761685926086) (lf 117657945423896) (lf 11879653543)) (node (lf 133602945179827) (lf 136905372803273) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 2617434119) (lf 12685058197) (lf 132507057873101) (lf 2617434119)) (node (lf 12013723795) (lf 106115557073053) (lf 876603) (lf 12013723795)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 3473751) (lf 8117414157133615939724)) (node (lf 7315234859) (lf 1117012018828214424) (lf 1490998) (lf 7315234859))) (node (node (lf 110512261243017) (lf 66524816023607) (lf 132506990739664) (lf 110512261243017)) (node (lf 3691175943) (lf 1441187618913452064) (lf 3449251) (lf 3691175943)) (node (lf 35736342700049) (lf 1522279351851835410) (lf 3285391) (lf 35736342700049)) (node (lf 1360113478899384334) (lf 1135028616360984732) (lf 136352327729216) (lf 1360113478899384334))) (node (node (lf 86321394720907) (lf 9150449853405433594024) (lf 133605831098546) (lf 86321394720907)) (node (lf 119309428007061) (lf 127008023044231) (lf 3211559) (lf 119309428007061)) (node (lf 127005338443943) (lf 14832836821) (lf 85771570872336) (lf 127005338443943)) (node (lf 106114751766673) (lf 127558852821158) (lf 136355146301546) (lf 106114751766673))) (node (node (lf 122887) (lf 12550758555) (lf 1693419988130267224) (lf 122887)) (node (lf 10537361555) (lf 15638012041) (lf 3375425) (lf 10537361555)) (node (lf 12416589993) (lf 118761685827734) (lf 131951596797976) (lf 12416589993)) (node (lf 133603213598867) (lf 1117024664621465800) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 11208351879) (lf 1396146674501828646) (lf 130307900154029) (lf 11208351879)) (node (lf 14161436819) (lf 139100905906333) (lf 139104127525053) (lf 14161436819)) (node (lf 2214780943) (lf 183623811153990) (lf 3318163) (lf 2214780943)) (node (lf 15906218155) (lf 14161633435) (lf 136351656640566) (lf 15906218155))) (node (node (lf 2885804043) (lf 136901614297269) (lf 1085497268139327664) (lf 2885804043)) (node (lf 118207768879239) (lf 12953559217) (lf 3522841) (lf 118207768879239)) (node (lf 106113677861009) (lf 16309199059) (lf 3539313) (lf 106113677861009)) (node (lf 1450033) (lf 15705358563) (lf 1884262) (lf 1450033))) (node (node (lf 95118293082253) (lf 4094124059) (lf 136905641320661) (lf 95118293082253)) (node (lf 7969822190145161576596) (lf 5973352521) (lf 3457327) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 16443416725) (lf 105562780467216) (lf 127005875298439)) (node (lf 132504104607913) (lf 66528037642343) (lf 138555109113976) (lf 132504104607913))) (node (node (lf 114908697059465) (lf 35738221977629) (lf 136905641238745) (lf 114908697059465)) (node (lf 12550627475) (lf 15772262603) (lf 3522881) (lf 12550627475)) (node (lf 8560118009301034123400) (lf 66526426882121) (lf 102265050841116) (lf 8560118009301034123400)) (node (lf 3825639475) (lf 1925227) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 13356032135) (lf 12416639155) (lf 1080994218401956012) (lf 13356032135)) (node (lf 99516339658901) (lf 1581239) (lf 139104060407996) (lf 99516339658901)) (node (lf 157231907782670) (lf 1712209) (lf 3359079) (lf 157231907782670)) (node (lf 12684992653) (lf 14094516378) (lf 131953878499386) (lf 12684992653))) (node (node (lf 11476770955) (lf 106115288703129) (lf 63228563054643) (lf 11476770955)) (node (lf 84628054252200188107210772) (lf 1745097) (lf 3473695) (lf 84628054252200188107210772)) (node (lf 1417385) (lf 16309182611) (lf 3424633) (lf 1417385)) (node (lf 62126769446959) (lf 1612345848116297798) (lf 2031736) (lf 62126769446959))) (node (node (lf 918828891648401546) (lf 12685107379) (lf 134706483601589) (lf 918828891648401546)) (node (lf 1269787) (lf 14564270279) (lf 3309875) (lf 1269787)) (node (lf 1384489) (lf 1540279456911474710) (lf 138548129792016) (lf 1384489)) (node (lf 1466419) (lf 132506789404873) (lf 1466419) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 106115557187741) (lf 136905573990584) (lf 7674638256168252850312)) (node (lf 33537051025429) (lf 1679437) (lf 3359055) (lf 33537051025429)) (node (lf 102815948431499) (lf 119311441764505) (lf 128653330300956) (lf 102815948431499)) (node (lf 7852236853) (lf 129758144512202) (lf 7852236853) (lf 7852236853))))) (node (node (node (node (lf 1204363) (lf 12685090997) (lf 1941613) (lf 1204363)) (node (lf 10134659219) (lf 139100906021021) (lf 1024059) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 3342675) (lf 6936696433977169445004)) (node (lf 1053937981860438154) (lf 136903761928345) (lf 102266795671606) (lf 1053937981860438154))) (node (node (lf 110511187370119) (lf 35737953558581) (lf 1657386792527724592) (lf 110511187370119)) (node (lf 5838675991) (lf 105565600006318) (lf 3293443) (lf 5838675991)) (node (lf 4362346521) (lf 131955422757064) (lf 3211625) (lf 4362346521)) (node (lf 26941189316623) (lf 16980353181) (lf 126456722931776) (lf 26941189316623))) (node (node (lf 13624369291) (lf 136902151184537) (lf 134156727894226) (lf 13624369291)) (node (lf 119307817394325) (lf 127008023060679) (lf 3260709) (lf 119307817394325)) (node (lf 30239724216359) (lf 14832804051) (lf 3219847) (lf 30239724216359)) (node (lf 132503030849709) (lf 128108608643239) (lf 138553901154406) (lf 132503030849709))) (node (node (lf 3154255887) (lf 103916399583387) (lf 1117027414004367540) (lf 3154255887)) (node (lf 3959644171) (lf 14027399305) (lf 3522871) (lf 3959644171)) (node (lf 12416524455) (lf 972895731106496662) (lf 1245208) (lf 12416524455)) (node (lf 102816485367955) (lf 136905372803241) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 9597689991) (lf 16443220149) (lf 132507057873069) (lf 9597689991)) (node (lf 14161207443) (lf 139101174472877) (lf 1702428836518248506) (lf 14161207443)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3490135) (lf 8117414157133615890572)) (node (lf 4094042157) (lf 14832787659) (lf 126456051843126) (lf 4094042157))) (node (node (lf 900812294115631238) (lf 66524279136281) (lf 132506990739632) (lf 900812294115631238)) (node (lf 5838921751) (lf 1441187618913386528) (lf 3482023) (lf 5838921751)) (node (lf 88521223381137) (lf 14430150867) (lf 3375473) (lf 88521223381137)) (node (lf 1360112928808026126) (lf 1859683) (lf 138551351017536) (lf 1360112928808026126))) (node (node (lf 95117487743115) (lf 1531963) (lf 2007157) (lf 95117487743115)) (node (lf 119309428007049) (lf 117661167575174) (lf 3162411) (lf 119309428007049)) (node (lf 127005875314855) (lf 16443449557) (lf 95667175669776) (lf 127005875314855)) (node (lf 132504104607917) (lf 127558852591782) (lf 138554169589866) (lf 132504104607917))) (node (node (lf 385039) (lf 846779546229620890) (lf 1693419988130267192) (lf 385039)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 3440961) (lf 102814874558603)) (node (lf 15637815465) (lf 118211594469526) (lf 136349643374616) (lf 15637815465)) (node (lf 837769598330101906) (lf 1080992019110232232) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 13355835527) (lf 1396146674501828630) (lf 139104396091597) (lf 13355835527)) (node (lf 7748434236364146507923) (lf 7084401006900703232156) (lf 139104597410012) (lf 7748434236364146507923)) (node (lf 157232310468630) (lf 183623811153934) (lf 3514795) (lf 157232310468630)) (node (lf 12685025453) (lf 14765670602) (lf 138550679928886) (lf 12685025453))) (node (node (lf 2885902347) (lf 101717107875993) (lf 1990771) (lf 2885902347)) (node (lf 819738705199775878) (lf 869298094524989600) (lf 3326235) (lf 819738705199775878)) (node (lf 105563922071704) (lf 16309215443) (lf 3277173) (lf 105563922071704)) (node (lf 35737416622125) (lf 16242229475) (lf 1917034) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 3959840811) (lf 136905641320629) (lf 112710479126669)) (node (lf 7969822186296669536392) (lf 7047094345) (lf 3506479) (lf 7969822186296669536392)) (node (lf 819750800968704134) (lf 1761367) (lf 1179664) (lf 819750800968704134)) (node (lf 132503030800529) (lf 13282160193960348811304) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 6493974569610265067656) (lf 35738221912093) (lf 136905641238713) (lf 6493974569610265067656)) (node (lf 12550627467) (lf 13758980235) (lf 3547567) (lf 12550627467)) (node (lf 1400875) (lf 66526426882073) (lf 105563585773596) (lf 1400875)) (node (lf 4094074931) (lf 130307900334283) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 7305658333200028598407) (lf 12416639143) (lf 1135037413930401964) (lf 7305658333200028598407)) (node (lf 117108525703317) (lf 1581231) (lf 1139544861982818492) (lf 117108525703317)) (node (lf 1318945) (lf 7583965261) (lf 3424615) (lf 1318945)) (node (lf 15906349229) (lf 16980353237) (lf 136351925076026) (lf 15906349229))) (node (node (lf 13624254603) (lf 136902151184565) (lf 134706483716307) (lf 13624254603)) (node (lf 84122774184073) (lf 1745101) (lf 3490079) (lf 84122774184073)) (node (lf 1482921) (lf 1089988771796639890) (lf 3449251) (lf 1482921)) (node (lf 62125695688721) (lf 1612345848116297766) (lf 2064508) (lf 62125695688721))) (node (node (lf 918828892453707914) (lf 12685107371) (lf 139104933028053) (lf 918828892453707914)) (node (lf 1946378259) (lf 15638012103) (lf 3359031) (lf 1946378259)) (node (lf 3825541159) (lf 1540279456911376406) (lf 100065759117336) (lf 3825541159)) (node (lf 63225610018867) (lf 132506789404841) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 7674638256168252833928) (lf 103916399665309) (lf 136904768684216) (lf 7674638256168252833928)) (node (lf 86322065875085) (lf 5436448843) (lf 3440975) (lf 86322065875085)) (node (lf 129205167038635) (lf 136903762043081) (lf 136349911810076) (lf 129205167038635)) (node (lf 12416622771) (lf 129758144512170) (lf 12416622771) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fe0df81c30b01 0x6fc2a781bd0aa9 0x70e17182c0837f 0x12e228ec54b0a39) (w 0x153e27684b98a96 0x147c2c0c53f09a5 0x16d41ea85bc8baf 0x176e2a584ec8bb3)) (q (w 0x13ca27ac4b309e9 0x13ce25f82b10962 0x13bc29ec53f0a79 0x177e158846f0bbb) (w 0xb022f0c3b30795 0x152c26845e38702 0x11b61ea846c8bcb 0x70a268c5db09a1))) (q (q (w 0x152c29745db8602 0x130625984c08bcf 0x14ba2f4c1490351 0x6f415845eb8bca) (w 0x135429984bc8bdb 0x17c605a836c8bdf 0x222f9c1290aad 0xb8c1b645f583da)) (q (w 0xb6c16845f785b6 0x17ee2f781188bf3 0x12622fec1ff03dd 0x10b22ffc193032a) (w 0xa4408646018816 0x18161c1847e8c07 0xff2303c4530895 0x153c08d46098816)))) (q (q (q (w 0x8dc068460b855e 0x140629985008c1b 0x135c281c5170a05 0x12b625684e08a67) (w 0x183e07680f10011 0xd922f1c37d0bc5 0x12bc26a4611866e 0x184e27881ad09ab)) (q (w 0x11c226fc54b09bd 0x137c27645dd8bba 0x185e25884e48c2b 0x142a30cc4bf0432) (w 0x186e25d850b8a7e 0x14ec284c54b0a11 0x187e25684ba8c3b 0x185e25f86170435))) (q (q (w 0x1362310c08b0171 0xe8c16044b38966 0x12c625884be89b3 0x169425fc22d0b79) (w 0x129426d46238b1a 0x132a252c4c703c6 0x11f2255c13b0956 0xce41b444cb88a6)) (q (w 0x1896229844889b7 0xaba313c3b307fd 0x152c27e46298c26 0x18ae22984788a97) (w 0xc64316c5010979 0x18c620b84308c5f 0x5360a683df079d 0x282270c58109c1))))) (q (q (q (q (w 0x8361068353020a 0x46a2c0c3d50781 0xe9408444f389e6 0x6b42f7811a8c67) (w 0x5940b584328c6b 0x10bc17283f08c6f 0xba421946398862 0x12bc298463b85c6)) (q (w 0x18fe1ee82ee8c7b 0x1da2f5c5eb0849 0xd9a01ec03d0082 0x5041264041865e) (w 0x5b40ed4367827a 0x5660b381588c83 0x6ba177c17105dd 0x151425044e189c2))) (q (q (w 0x128609d80010986 0xba321c3d308dd 0x8b42d4464585d6 0x134415745a98b9a) (w 0x8b42b746478356 0x5241e146498456 0x192e25784e28787 0x193602280470809)) (q (w 0x13f2327c40b07fd 0x12bc27844fd8bce 0x179e2278496895f 0x125a257c4af0a61) (w 0xe7c26c45318816 0x6aa328c39709b3 0xce41ce45eb8bd6 0x185410b465381ea)))) (q (q (q (w 0x179a32ac2ad0c2b 0x3d41cc45e7880e 0x148632585208caf 0x1272325c3dd0859) (w 0x6ec2ad465986a2 0x6940de855b8b0a 0x156e0df855a8b0b 0xe7232dc22f0b59)) (q (w 0x14fc28f465d866e 0x14fe1a682c08a3f 0x10b4218816f07e1 0x197e1a782c087e3) (w 0xbea330c30505f5 0xddc2384663808e 0xf0429082188ccb 0x11f40b883ee8a43))) (q (q (w 0x12b410b466788f2 0x14414681068cd3 0x19b61a784968cd7 0xda2337c345072d) (w 0xbd41cd4671866e 0x178c2f846738746 0x19de1a884468ceb 0x11f233cc3350732)) (q (w 0xda233dc47902e2 0x4ea33ec36f05ba 0x186c1ae44a5894a 0xe62340c1170cff) (w 0xf3a341c39d0606 0x111a342c2e505b6 0x198c1cb46878766 0x187c08d46638732)))))) (q (q (q (q (q (w 0x17741564689842e 0x1a2e1ed84328bbb 0xff2346c0e3022d 0x187c10b468f8822) (w 0x1a4e01080d08d23 0xd92287c5170a1d 0x13dc273451785a2 0xd9400d836889cf)) (q (w 0xe5a28bc5170d2b 0x45a34bc30f060a 0xcd41604699815e 0xf340b3847e8d37) (w 0x74167469d87c6 0x1a861e5869f879a 0x125a351c3db08f1 0x1a9e26c86a588a6))) (q (q (w 0xe5a15cc4f90571 0x81423444f985ea 0x11f2354c447089a 0x3dc1ce46ab870a) (w 0x1abe05782168d5b 0xe5a358c39f092d 0xf6c21646b38612 0x187630e835a8d6b)) (q (w 0x46235bc22b0561 0x156a032c0650c5e 0x129c000455b8552 0x12a62548000894f) (w 0x4ea000c4a30001 0x131409d44a38986 0x1316263813a8987 0x123a09dc4c90275)))) (q (q (q (w 0x13dc25a448f8a92 0x131e2a284ce896b 0x1462261c5470985 0x14e400044c98a72) (w 0x131629684c48003 0x129a267c5150a25 0x145415c44a78a2a 0x12de27584b68573)) (q (w 0xae2254c4eb0951 0x11b215cc37506e6 0x9cc15644eb8c3a 0x129e25384dc89ef) (w 0x19da15cc2b90275 0xd2422644dd868e 0x66c20f45138892 0x107228ac42d0866))) (q (q (w 0xc5228cc49b033e 0x126a27ec42309fa 0x654210452d8692 0x130c29383d68a73) (w 0x146628c849687af 0xe5a293c45f092d 0x10a22a2c32b05e2 0xef2257c2b1095e)) (q (w 0x83c24e4547858a 0x187610784668a93 0x1272317c01706dd 0x19b230ec4970c3a) (w 0xf741e5466d869a 0x1ae61d982c70cef 0x1aee16f82db0859 0x1af621882e5085d))))) (q (q (q (q (w 0x1aa22f8c2cd0be1 0xcc422346bf8766 0x116c22446c188b2 0x1b1617c839a8d87) (w 0xbd41fe46c781e2 0x50a365c40d0d93 0x2d41b742898512 0xc1c03c46cd859a)) (q (w 0x12ae25585288d9f 0x1b12294c0f10cb9 0xa40ba46c581ee 0xf4416f83cc8da3) (w 0x986130849c8da7 0x1b560ca8049030d 0x180236bc6bb06c9 0x85a36cc2e305d2))) (q (q (w 0x1b6436b46db8872 0x24c19f46d78816 0x21c05046dd8736 0xb0236fc0d901b6) (w 0x14e21d0c3a50742 0x14e61fe8405061e 0xf341e5801d02ad 0x1a7423f821f003b)) (q (w 0xf94160421f879a 0xdfc1bd82c08dc3 0xf2c16e86a08dc7 0xe1c1c282c08dcb) (w 0xd3418481c2870b 0x1b7636e83968387 0x11fa373c2070285 0x3b41cc46e9848e)))) (q (q (q (w 0x1bb61a486628dd7 0x11ea377c2910939 0x1a3a378c461046a 0x1044130468f85ea) (w 0xa5424e42618ce6 0x8e423f46f38826 0x10bc0b6847e8deb 0x36237bc40b07ce)) (q (w 0x6440ed46f98052 0x1bf619e844c8df7 0x10d210fc3b3043d 0x67c24d443583a2) (w 0x1c061d186a48dff 0x1b8a09bc13700fd 0xb0234bc3370d2e 0x7a422543098612))) (q (q (w 0x1a5c380470388ae 0x15403b46978dc6 0x1c1620c84988e03 0x136416084170d49) (w 0x5bc1f74707866a 0x1c2e0ca81848e13 0x199e15e845f0ccd 0x149e26c85270581)) (q (w 0x25a386c3a10735 0x2bc08d40978136 0x1c46181853e8e1f 0xe72389c455088d) (w 0x87a38ac33d01ea 0x19b4160421f87b6 0xe22336c40b0db2 0x7ba1c4c2bb057e))))))) (q (q (q (q (q (q (w 0xcf437546d98402 0xafc20b861c8dd7 0x1c66230847c8e2f 0x1c6e24b81c308f1) (w 0x126a38ec0a50d11 0x116c24c471f88b6 0x176183805c8e43 0xc1e00c808f0011)) (q (w 0x161a118c2310b29 0x13440d54723890e 0x39407384a889a3 0x18c6191863081cf) (w 0x4ee0db81b90275 0x1c961a78345088d 0x80424d47278766 0x1cae17482c08e53))) (q (q (w 0x1cb61d987270dca 0x1cbe0f484570891 0x159a398c1970861 0x1cce11586230706) (w 0xca239ac4d90731 0xd341cc47378602 0x23400447398582 0xe6c1a383088e77)) (q (w 0x8140f74309873a 0x1cfe22684470e7b 0xdbc1b482dd05a1 0x1d0619b844c85a3) (w 0xcdc22382050899 0x1d160c584a08e87 0xcdc3a181ef0899 0x1ce634187388e87)))) (q (q (q (w 0xf2c1e8816b02ad 0x1cce399858c82d7 0x1c2e202870b07f9 0x1ce61b4867d0e71) (w 0x128a3a3c2c70581 0x6f435b44a3898e 0x13b426f8214898f 0x5400b83d08d6f)) (q (w 0x1d2e163836c8e93 0x16d21a3c347067d 0xcd439a474d8292 0x14b439a474f8582) (w 0xf32296c2bd073e 0x104c0a1475187b6 0x17f40ff826907fe 0x126a3a9c47d0cf6))) (q (q (w 0x9a412e8405071e 0x1d5622984470892 0x1cae2fe872b08f5 0x111c04a87530eaa) (w 0x7ba3a9c4530892 0xc0c100840304c6 0x80620884970932 0x50c20982850931)) (q (w 0x11f433d85fd03fe 0x98c392875284c7 0x112422380950402 0x10cc210420188a6) (w 0x11ec125813d02da 0xe1416085db05d2 0x1cbc14d83ff080a 0x254100872b04d2))))) (q (q (q (q (w 0x98e3928449088e 0x100e1ff83050809 0x16762ce84870ba5 0x154c032c32100c9) (w 0xf44166838a8643 0x504004818502a6 0x154e04a826903de 0x6040b58363059d)) (q (w 0x121c2ae416b8006 0x47c2ce832100ca 0x80c2fe855301a2 0x4403d801b0586) (w 0xe6c06e87490362 0x614004815307a2 0x25413481ef0282 0xc4c20683ef02d6))) (q (q (w 0xaec187830b060a 0x100c13481ef027e 0x17f423d86c9012a 0x804131840304d2) (w 0x1c942248447012a 0x1960de85ea8037 0xd720a9c74d0b19 0x103c1ff416b815e)) (q (w 0x5fc201869a8303 0x11f40ff81430bfa 0x111c04a801b0cf6 0x17cc2d241b18892) (w 0xc4e08f807f04c7 0x156c00f80a309e5 0x7e112806f00e2 0x10942c9870f0b65)))) (q (q (q (w 0x13b427884b90c7a 0x2bc34443218562 0x6f42c985b306c7 0x7c03d80610642) (w 0xc4c0ac8583044a 0xa8c14d80090b4a 0x2542fe81dd05f2 0xcdc2038449088e)) (q (w 0xf8416f82ed05ca 0xffc0d0819b0362 0x5fc0c083d3080a 0x11f40ff81430bfa) (w 0x25400d84790cf6 0x111a00dc449088e 0xc2c20f401f866e 0xb3a03dc42f0866))) (q (q (w 0xecc1e841598da6 0x169c16285a28343 0xc4e1d983cc8363 0x34a190c65908cd) (w 0x1bfc24b441f804e 0x156e20983fe8aa7 0x1fa190c32108c9 0x102c217405980b2)) (q (w 0x157619d82d088cb 0xbee1ce868305f5 0x167611f82450285 0x17a2d1c4530931) (w 0x16ce03b807d061a 0x126424d830f0839 0xda434a80b68bd7 0x196626c849c8be7)))))) (q (q (q (q (q (w 0xf560de83d50849 0xf341e582db0c6d 0xac06943e987d2 0x136234dc1350c6f) (w 0x152429846c987c2 0xf6c21745498816 0x1cae20c87308dff 0x1262398c04701f1)) (q (w 0xb023a9c4610502 0xa4c24d4755864a 0xba416e85e08527 0x1d6629981ac8eaf) (w 0x6e22481e50035 0x16c42de83770acd 0xd9416f851686ef 0x234110873c8eb7))) (q (q (w 0x1c941988369088e 0xf9c03d42218a26 0xd9416f847e80f7 0xa4e22d82928e7b) (w 0x10023aec4110939 0x1d86206875f85ea 0x36a3b1c06f0239 0x1bc08d4765813a)) (q (w 0x126c185865e8ecf 0x197e17181c30cb2 0x1da615d82bf0715 0x1ac202ec03f00b9) (w 0xaa439946b188b2 0x1cf61bf873c8e67 0x1ca03dc13d00f5 0x982038c0710006)))) (q (q (q (w 0x65420e40738746 0x1076009862e84c3 0x3e6001800501f1 0x17862f083b30d3d) (w 0x18be1e686d307e5 0xffc1fe80490309 0xf6625583d8830b 0xf42107c20f08f5)) (q (w 0x11141ce415982b2 0xc8438244ab8772 0x1314274469f8832 0x1c1619b869489d3) (w 0x1ab23b5c0f30735 0xc8424c476d85f2 0xdbc16e853e8643 0xb741c6453f86d2))) (q (q (w 0x117c1a6847c871b 0xb94171847e8edf 0x114024865c8ee3 0x11ec249842e808b) (w 0x11fc32f84328927 0x1dd60ea83e70ee7 0x117c16084170cb1 0x105c3b782c08eef)) (q (w 0xf943bb84990936 0x10ac23d476f8ee6 0x175c0d6442b8932 0x1dce24485ba8baf) (w 0x72215c42b0edd 0x11840a1477787b6 0x1dbc0e787750856 0xa2c14781428857))))) (q (q (q (q (w 0x114c23d476f8856 0x7541f384928eeb 0x50a0eac42b0ede 0x754122823f0832) (w 0x124e2ce81d48857 0x159217dc09505f5 0x10ba2b2c0af014a 0x73c0ea849908ee)) (q (w 0x7562158493051e 0x162a215c1490a41 0x11de2b2855f014e 0xc5e0d58533062d) (w 0x124e2ca81490b89 0x1842290c3370e71 0x184216fc2df05d2 0x1d6a299c2db05c6))) (q (q (w 0x1c4426e8611078a 0x1a0c32e82df0582 0xc6a26ec3370732 0x162e162856580de) (w 0x1d122cec0af0431 0x1c460d681a9006a 0x98a3b7c1e90d85 0x5fc2ad47798392)) (q (w 0x1dee0de82ae8ab7 0x1df605880b50011 0x13ca3bfc06f0c69 0xba031c1bb00c6) (w 0x16aa03ac2e700ea 0xc620ddc585037e 0xd40bd41bf858a 0xb3a01ac1a9035a)))) (q (q (q (w 0xb3e36983d10e92 0x11ea1e8c1650039 0xf7c232458587b6 0x190e227864288cb) (w 0x13623c0c0990171 0x19a23c1c4950d7a 0x94608b84bb04a2 0xb02334c4530935)) (q (w 0x1e16218863b061e 0x8023c3c4170581 0x1a1432547898766 0x1a1620584308c97) (w 0x7ba3c2c34d0f09 0x6aa3c5c447067a 0xc8c3aa478d8bde 0x75c0e881428647))) (q (q (w 0x82c10384988eab 0x1dd417487088f1f 0x79436147098996 0xd0c22841e58766) (w 0xf3a1a1c46f08e6 0x1bf2228c38b05ba 0x8cc3b241eb83d6 0x11ce11685728467)) (q (w 0x6ba0f1c4a703c5 0x17be08d84a78bde 0xcb407484b70a0d 0x20c0f14085810a) (w 0x2bc34886988107 0x78e274827a81d3 0x4ea13dc4150801 0xb141e1413b844e)))))))) (q (q (q (q (q (q (q (w 0xb041f5847e882b 0x9ee0bf827a896f 0x16da274c2ed005d 0x12142cb4691890a) (w 0xd34174838a8dfb 0x157a1a6c47d08f6 0x158a118c6490462 0x6022afc6490cb6)) (q (w 0x90423e418182fe 0xa040a1465b88c2 0xfec3304791850a 0x175c1e046618092) (w 0x5243ac81be8783 0x1d661ed847e8baf 0x10ca3c9c2710345 0x8dc37c443387be))) (q (q (w 0x4ee09d82ac8df3 0x1e5620982950b45 0x1e2270c4e10435 0x103c0d14797809a) (w 0x11f2207c05502fe 0x17223ccc24108ae 0x15fa2e4c5d3090a 0xf8c23d447388e6)) (q (w 0x93406c457f8492 0x12de33384b68ba7 0x50a23dc45708f5 0xa3c34f46678322) (w 0x167c24685cc8f37 0x166e243859a8b3f 0x168624684850b41 0x1e762c3848d0b21)))) (q (q (q (w 0x126a3cfc1230af1 0xb142e147a1869a 0x4cc0e682b68f47 0x166e2d0859a8267) (w 0x132c39283eb0715 0x5043cd47a58eea 0x1e9e20581848f37 0x166e2d0859b0b9d)) (q (w 0x4ca2d0c7250d51 0xf241b74133851a 0x173e14682888793 0xdba392c1830809) (w 0x41a1c6c369071a 0x6aa3d4c04d01e2 0x3c03a45fb8bf6 0x1d60d281ba801f))) (q (q (w 0x103a0ddc1d50f35 0x50434f41d583a2 0x18e0948062881f 0x50a0eac28303a9) (w 0x12342b04195832a 0x29c34645618ad6 0x1a363cf8556814f 0xe5a34fc1210af1)) (q (w 0x122c2dd479b866e 0x12342db479f8b32 0x3d400447ab8b32 0x4bc06847ad81ee) (w 0xfdc24e47af8132 0x1ece198844a8f63 0x3423dac3a70731 0x1e9a06ac0d50c8a))))) (q (q (q (q (w 0x1ca2322c64f0326 0x24c2264205840a 0x11643d947298122 0x1e9e17b839688b3) (w 0x1ece17b80f70735 0x184e2f681bd0c25 0x198a32bc3390cad 0x6f421247a78f4e)) (q (w 0x198c17c83968f6f 0x1eee3a386108f73 0x1ea3dec3db0dc9 0x1ddc1ed83cd02ca) (w 0x157e2af858880f7 0x5e00b801306d9 0x4a609481250a99 0x4b62b3812d0aad))) (q (q (w 0x19d22a6c3e70de9 0x4942bc46758592 0x186408b46f58b4a 0x26405880d28f7f) (w 0x1f0e20586bc8f83 0x1d960f785fd0ec9 0x1f162b6822b0b25 0x15462ac81490aa1)) (q (w 0x15660de806f0355 0x29430cc6190ecd 0x1024264852a8f8f 0x5243e344098762) (w 0x14ae20586588993 0x10b2384c16d0e11 0x8742fe47c787ce 0x17f60a484e0843b)))) (q (q (q (w 0x92a30dc61b06c1 0x153c08c420b8416 0xc6603783188f93 0x46a3e5c301064d) (w 0x57c3a2478d8f1a 0x6ac0408037001a 0x12cc08d8119035a 0x12a20afc1fb0982)) (q (w 0x6ac040800d006e 0x17943b38119035a 0x1b42006c06f0972 0xde0a783df046e) (w 0x1a2a040c45f0d45 0xf620a7c6b50336 0x57c157416382c6 0x1fa0afc4f50562))) (q (q (w 0x10020cdc0d30386 0x32c03f42378616 0x65c3c140cb8212 0x65c0ce807e87b3) (w 0x9241208142833b 0x157e118855e8da3 0x1d1619580dd0d01 0x11e2050c0a101a5)) (q (w 0x1f36351875b8eb6 0x14041b085450635 0x2bc25d84bd0a16 0x49c2d245458e1e) (w 0x36400c87808f9f 0xa4302817501b6 0xf9c2a681d70492 0x1a7437b83b88a9b)))))) (q (q (q (q (q (w 0x15e237bc3e70c56 0x13de2d2859909ee 0x12ba096c12d0b49 0xb6c1e544af837a) (w 0x125420046a18d42 0x4741ac831a8f03 0xa8c2c143598a06 0x94059860c8fa3)) (q (w 0x3fc00980d28c1b 0x4e010807f00fa 0x13ca07fc7670fa1 0x4ec30547d380de) (w 0x4ee08d84b909da 0x28615e82e30141 0x11ea107c207041d 0x1b9434e423f847e))) (q (q (w 0x11e4105847e88f7 0x17b403784d08417 0x540ad4479837a 0x13461c284ca802b) (w 0x17aa04ac09503e1 0xf5a2f5c14108c2 0xe14240416182c2 0x6d41e985de87af)) (q (w 0x1bda240c431085a 0x102c24e83210386 0xedc1ef8601027e 0x4e405045df8772) (w 0x18ec3c340a185ce 0x112c0b68345085e 0x114c1f387750c56 0xb9e17a876a8273)))) (q (q (q (w 0xf9e19c833703e1 0x1a761cb87310731 0x18e609e84190c71 0xcb20d4c1bd0351) (w 0xcb61af83610682 0x1b962fd82550c8d 0x94c12d87c9055d 0x1cc60de806f0dca)) (q (w 0x18da367c3010d9d 0x5bc3004637825e 0x22406b47878d0a 0x924302833f011e) (w 0xaf415d802d070a 0xaec33a408987d6 0x8ac05284f2811f 0x8ac093871c87d7))) (q (q (w 0x19d607581068c0b 0x1d4c230841107ad 0x4d403f43d78482 0x2bc30d870e88c3) (w 0x1c760e187848c37 0x16fa3c2c7cf0acd 0xc0411b47c98906 0x1d9c3168564846f)) (q (w 0x1f2e17287ca8c5b 0xe2a0b1c2d702c5 0x16143ac834f0c76 0xe2e048800885af) (w 0xab42d686650ac5 0x12ec25c853d09da 0x18ee1d187168b0b 0xbea332c6b70bd9))))) (q (q (q (q (w 0x172a17dc0090f5a 0xcbc39a45cb8ee6 0x12242db46b7857a 0x15122e5c5cb0913) (w 0xa8c36a4545858a 0xf241da46d584de 0x12721e4c741066e 0xa843d54305860a)) (q (w 0x1d663da86f48e2f 0x15d62ba848d0af9 0x15f60e98243056d 0xe9c24e86d50735) (w 0x1bd236ac28701e6 0x1dce3d586d50536 0x4a42bb81230aa9 0x4a614d87aa8247))) (q (q (w 0x155634887730b7d 0x15de2db84850b7d 0x15f2223c453088d 0x4840534135826a) (w 0xde0eb8036814f 0x4a090c12707d5 0x4bc2a64013825e 0xdbc16683b487d7)) (q (w 0x16c405183370e82 0x15542e58699022e 0x15f61c187048a9b 0x50a348c29b0b35) (w 0x16423b9c243047a 0x21c05c45918dfa 0x1bf6162861a810f 0x17362e684850ba9)))) (q (q (q (w 0x50a3e7c3e30769 0x98413747d5833e 0x126c2d18391061e 0x19ec1da83db0f22) (w 0x172c31284530c56 0x16f43ebc7ab0aee 0x130407f47d986e2 0x2bc0b585110fb7)) (q (w 0x1eac2aa87170b2a 0x168a2cac7d90656 0xb043ecc49b061e 0x114c1f183e10f22) (w 0xf3c00181568fbb 0x98416e81870272 0x9bc16082a30bfe 0x126c2d18391061e))) (q (q (w 0xd143ee84530e2e 0x1eac31283b50fae 0x114209cc5cb0aee 0x4e43c881670492) (w 0xed41a287dd0eea 0x172c2ca86250fae 0x4e63d583570aee 0x61e2bb86070b79)) (q (w 0x4e40c342618b96 0x7dc0b041398b96 0x11bc23882ad05b2 0x6dc0de853d09da) (w 0x13cc1b184bb0972 0x61e057806f0ece 0x188a0fbc1b702c1 0x61c2d242dd88d6))))))) (q (q (q (q (q (q (w 0xa8c2c182dd0b1a 0x113c22683b50776 0x155438b85cb0896 0xb7609c87ab0252) (w 0xd0a1a2c1870b19 0x14f426281610a6e 0x7e40a381b7037a 0xd8c30c84f30976)) (q (w 0xd142c680af0e1e 0x1bc1dd82d30922 0x58621b87d10b4a 0x1bc2c686fd0b69) (w 0x172c0b082a30b06 0x1eac09485550e2e 0xb742bb832b0272 0x11ac09487170c46))) (q (q (w 0x15dc1d182c10272 0x5862e582dd066a 0xab40c781fd0571 0x51c03784f3030e) (w 0x1d9c25c84ed0c32 0x142c0b585a5015e 0x1d9c17e85450976 0xa8c2c182c100de)) (q (w 0x155405783350656 0xb7409c87ab0252 0x1c5c2c681610b96 0x5ae38b858c828f) (w 0x186c0c3c06f0fa1 0xcac3d58555031f 0x17620dbc16b05ba 0xf4c23585b90796)))) (q (q (q (w 0x1f6c2a141f98586 0x10fc0db81f908de 0x15542e58519089e 0xb7409c87ab0aee) (w 0x2bc0a382bb02c2 0x5342c141b782d6 0x51424d86190f22 0xf741e583cf087e)) (q (w 0x2bc16182c50b6a 0x15dc2aa81b7031e 0x172c16e832b0f56 0x51e0b5814702c2) (w 0x4e40a3822d0b19 0x4e609485a50e2e 0x51e22783370895 0x16c429d814d88e2))) (q (q (w 0x1d020b0c5cb0272 0x52c1dd816b876a 0x12942668215034e 0x4e42d884370986) (w 0x5ac2e5414b8b96 0x12720b5c1390b62 0x6cc22d84d9032a 0xdbc1e4844b058e)) (q (w 0x6e42c1816b066e 0x2b4030814b02ba 0x45c08c80a30156 0x6d40b084b909be) (w 0xac4138827504ee 0x16c42bb8555055a 0x532055c5cb0272 0x16c405584ef0a7a))))) (q (q (q (q (w 0x1482055c5cb0272 0x153408b80a30f5a 0x9cc0a385dc8297 0x172c09c85b10aaa) (w 0x3d41668008828f 0x28c290836f01ee 0x11c42a184c1022e 0x1d0422583b5089e)) (q (w 0x51c0558587066e 0x1c5c09c85b10aaa 0x22c00440ab8b96 0x1cd432882f701eb) (w 0xda41da82c70f76 0xcdc3a087050c22 0x4e42d8857708b2 0x2ac1b881478b96))) (q (q (w 0x195c36680088157 0xe042f184d90f66 0xcdc3a08147076a 0x15dc2af822d0f3a) (w 0x172c38b81390b62 0x2ac0a6c2a908d6 0x5863d380088157 0x15d42a683a70dd6)) (q (w 0x16c419b85770f3a 0x5ae2e587170272 0x5ac36a814b0ae5 0x113c23885430982) (w 0xcdc0a3844b06e2 0x4e42d885770aaa 0x2ac0a685cb0e2e 0x52e14d85a48157)))) (q (q (q (w 0x982055c7ab0156 0x172c09c85b1066e 0xab2055c0ab029b 0xa6c05e85a501fa) (w 0x15e42b384f5096a 0x155423885430f56 0x28c1b887b5029a 0x1a0c2f185770a42)) (q (w 0x113c0a380ab01ba 0x4e42d883370896 0x8bc2b040bd8b96 0x2f42af829b0f3a) (w 0x53434186070bc6 0x2ac06e8337028e 0x1c5c2bb81390b62 0xa2c38f40ab8b96))) (q (q (w 0x3f62438598817b 0x1a7c2b341478b7e 0xcec0f6844c829b 0x20e0fa808282d7) (w 0x63e33487d50d49 0x164c2d5822d0ba1 0x6de23c85b8834f 0x6e6334819f0d49)) (q (w 0x1f020fac0b10f5d 0x7b422541f98bc6 0xb141ad41ed867a 0x856116865483fb) (w 0x8be1cd83470739 0x6561fe81950809 0x1eaa130c0af0b1d 0xaec3cf862b0cda)))))) (q (q (q (q (q (w 0x1c8c2cb427387ca 0x9ce139814684eb 0x9ce13984d9028d 0x83c1f781e50f11) (w 0x7fc0a141e5827e 0x11dc1b041ff8c0e 0xb141de85230a1e 0x90410083af0b6a)) (q (w 0x16c41958143046a 0xf4c16f83e103fe 0x114c31584cb0cf6 0x4ac27b42358f3e) (w 0x13d42bc85a50ace 0x2a42b4412b8a22 0x4ac0fe835d0b1e 0x1bc40ff80a98656))) (q (q (w 0x8943cf813f047e 0xe74048821c8257 0x8041fb80a90c0e 0x4ac0a18239048a) (w 0xba42d8834d044a 0xdc43ab838706fe 0x1e7c2298413046a 0x1e7c2d187ab09b2)) (q (w 0xe9c14b40a9874e 0x12543c78143048a 0x166405385788257 0xdfc2d884ed0972) (w 0x4b2053c22509ee 0x159a096c11f033a 0xa54147812d014e 0xe1c17182eb0256)))) (q (q (q (w 0x1022053c0a909b2 0x12bc1de8425063e 0xa942c182c5037a 0x16642dc85b5091a) (w 0x13b4278851d0c7a 0xf4c2488437055a 0x4b42d2879f0c56 0x89413882730496)) (q (w 0x62417682e507c2 0x114c33d8143051e 0x16c405484950f1e 0x29c31584d905be) (w 0xed43c5412b8f3e 0x16d2096c79f0156 0xab4276851d0a8e 0x16c431583d30b4a))) (q (q (w 0x4fe3cf8201075e 0x4fc08f819d0245 0xb7c095823b025a 0xb941f0822504e2) (w 0xa3c14a862b05da 0x114c053867b0286 0x1e7c26c84950f1e 0xba426540a78152)) (q (w 0x136405387750153 0xde2053c1470f3e 0xbe4294412b8682 0x4fe14f8778825b) (w 0xe6200dc4570035 0x1a5417c836901ea 0x65207ac79b066e 0x11dc3a2401b8036))))) (q (q (q (q (w 0x6261cd83970f0a 0x24e04980910c0d 0x8e410083f70311 0x16c41c28371048a) (w 0x1eac208867b0dc6 0x29c3cf84530d4a 0x19bc1604189828e 0x1dd43d282e907ee)) (q (w 0x19ec1c286e30312 0x1a943d5841108a6 0x626053879f028e 0x81c10780a903c9) (w 0x1eac20581890286 0x51c0dc86a50cd2 0x982053c79f014e 0x2a61ae835b058a))) (q (q (w 0x10aa0c4c0990ce9 0x34a0cac2c5015e 0x19ea0cec0d90412 0x12c41ac41e588a6) (w 0x81e0f2814283ff 0x2aa104c0050ab9 0x1b9a107c5cb03d2 0x8d633484cb03ca)) (q (w 0x19b211cc3b30e51 0xcdc20e423b8c76 0x8d60dc8234847f 0x1d4437f81650eed) (w 0x9160b984e882cb 0x9ce39387570581 0xcdc19487370d65 0x114c3ec42978a66)))) (q (q (q (w 0xab40da87928547 0x168434a42a98562 0xbb40b983f28573 0xb1e1e883cc8577) (w 0xaf41bd83310a2d 0xb761d3876a85a7 0xb9614284190939 0x1272065c12f0195)) (q (w 0x904108412f8cc2 0xba63c185308483 0x14aa175c3930939 0xaac21442ed8f86) (w 0x1b2c39642ab88de 0x6842dd42f78766 0xa8e15185ba8343 0x180a100c2010b75))) (q (q (w 0x1d042dd42fd874e 0xca613980f4863f 0xebc21e844d0b75 0xa6c0c2433d8656) (w 0xd0e30385ba8683 0x1c621a2c6e3096d 0xbec05543478dc6 0x16ea17dc007000a)) (q (w 0x5c406d42098412 0x15c20b8c2bb07e6 0x17021abc56b090a 0x11743434359890a) (w 0x189c2dd435b8d7e 0xcde19b85ba86bb 0x16ea0f4c1e90b75 0x11242dd437988b6))))))))) (q (q (q (q (q (q (q (q (w 0xe4e22585ba86ff 0x118a1d9c3b30b75 0x10dc23343bd886e 0xf2e2fa85ba8793) (w 0x16ea1dcc4370771 0x11142dd43d18882 0xff621f85ba87df 0x16ea0f8c43703e1)) (q (w 0xcc42dd440988a6 0xcd619a85ba8663 0x16ea19fc437067d 0x110c2dd433b8676) (w 0x7ce21b81f2883b 0x16ea214c4550b75 0x10dc1db442b8cba 0x10f633c85ba876f))) (q (q (w 0x16ea21fc6a90b75 0x1afc2dd44418d4a 0x111621b861c8887 0x16ea224c6c10b75) (w 0x144c2dd444b8d72 0x114635885ba889b 0x16ea10fc21f0b75 0x1a5c2dd44538c22)) (q (w 0x115e21b86dc88ab 0x16ea22dc7070b75 0x1bac2dd445d8e2a 0x119e3a185ba88c7) (w 0x16ea252c72f0b75 0x18942dd44af8e9e 0x12de2f085ba896b 0x16ea261c7050b75)))) (q (q (q (w 0x10dc207401f803e 0x13162d185ba881f 0x16ea110c2210b75 0x10dc19044cd8d86) (w 0x13a63ba85ba8643 0x16ea278c7030b75 0x1142dd44f58e7e 0x13de35385ba808b)) (q (w 0x16ea26ec4dd0b75 0x14842dd45138a66 0x14763b785ba8a33 0x16ea16fc2df0b75) (w 0x1e242dd44cb8996 0x148e34385ba8a43 0x16ea0ddc4370375 0x10dc3cf45298f4a))) (q (q (w 0x7ae0f585ba8a57 0x18ea22cc4590b75 0x1ca42dd4533886e 0x150e3cd85ba8a6f) (w 0x16ea2a2c7950b75 0x1c242dd45478f76 0x111e22385ba8a9b 0x16ea2aac62b0b75)) (q (w 0xc4c2dd44d189a2 0x157621b85de8627 0x16ea044c4370111 0x1c4c2dd45618afa) (w 0x8be21b822e8ad7 0x16ea0dcc1b90b75 0x81c2dd40938126 0x3d607a85ba840f))))) (q (q (q (q (w 0x16ea05ec0bd0b75 0x63c2dd42938526 0x7960f285ba831f 0x16ea096c12d0b75) (w 0x7b42dd416b82d6 0x6e00d85ba83db 0x16ea11cc2390b75 0x8d42dd427384e6)) (q (w 0x15d633885ba846b 0x25214bc2970b75 0xae42dd4095886e 0xb4e16985ba8573) (w 0x16ea11dc4370475 0xbdc2dd423f847e 0xca619485ba85ef 0x16ea21bc7210b75))) (q (q (w 0xd6c2dd457d8f32 0x161e30b811c86b7 0x58e21381630849 0x1d7a212c0730911) (w 0xe8c22b44278822 0xc9a15fc2bf05ea 0xc0433180f50cda 0xc9e2a18513066e)) (q (w 0x81424d825d03dd 0x6e41ec84c4840b 0xb7c289842c8373 0x1694311848085bf) (w 0xecc09c43d98b7a 0x155c03385d70b6a 0xb7c2d883d9063a 0x160c24c844f07a2)))) (q (q (q (w 0x73c0e381970246 0x84c35e81b503a2 0x19e26c83a70832 0x4e426f81dd0d5d) (w 0x169431182a909da 0x664091864f0426 0x5040e881cf0cce 0x1af41d38419027a)) (q (w 0x19c26c84190b62 0x19e20c84d905be 0x1274091c1970c71 0x1eaa0ccc41900ce) (w 0xb940c9819906ba 0x6e420c8067093a 0xc9421a40678832 0x12240c080a68333))) (q (q (w 0x2820dcc067076e 0x82c0ab80050032 0x1bfc32581c3038e 0x50410981b90d6a) (w 0x13641f28199027a 0x19c0dd83a70832 0x1417280a6800b 0x14091840e800b)) (q (w 0x1bb422240a180ce 0x1af429984d90aa6 0x1420781970832 0x157c2c2412380ce) (w 0x18842d8870f01ae 0xd94030800f01f2 0x93437a81b30e6a 0x6ec09e82130282)))))) (q (q (q (q (q (w 0x1cac14a828504e2 0xffc1e383c50476 0xd54227842f0326 0x1af429982c10692) (w 0x48c050841905d2 0x19c002840f032e 0x103c14282a6801f 0x6ec109800f000a)) (q (w 0x1aec33b400580ce 0xb040158460801f 0x17c1cf81d90646 0x7643184067800e) (w 0x284033814c8143 0xa742c680050d1a 0x36a033c3a70dea 0x1c74217814302e6))) (q (q (w 0xadc24a820d0516 0x1634002814d0ee6 0x1bd4346829d03b2 0x19e1d38067023e) (w 0x1bd4050c29b0a55 0x48e33f811a81af 0xc7c29b808d0a31 0x3c160408d88ce)) (q (w 0xecc365840b08a2 0x9601280d0801f 0x5ea0abc22d0559 0xa7c1a04173831a) (w 0x64e098810882f7 0x27423487650725 0x4340838353017e 0x14c0988632817f)))) (q (q (q (w 0x30c07885e300a7 0xa7400180b70172 0xcbc1d087b88187 0x2e4029802d0582) (w 0x14e14e8003016e 0x7cc1d383bd0421 0x1ba414e829b08a6 0xbc12282bd05c2)) (q (w 0x50c02681310216 0x14c2e7810700a2 0x2dc09880b9018a 0xbe061829d0006) (w 0xbc06d866b0ee5 0xa7400180b70262 0xbe4348402f8186 0x4cc038804b05fa))) (q (q (w 0xadc0e280510322 0x1ba405f404b8262 0x10ac14d87b5007e 0x284098829d066e) (w 0xadc04e814302de 0x2e402581310182 0x2dc01780c10186 0x2aa01fc29d0006)) (q (w 0xa7413e86d90d8e 0x3c4017803f020a 0xfe3658488805f 0x42a025c6230d5d) (w 0xbb2028c3a101da 0xca2029c1b504e2 0x1b2c00f82c106a2 0x35a038c3b30896))))) (q (q (q (q (w 0xbd438540b9874e 0x30619a856a817f 0x108409e83f3096d 0x35e19184308187) (w 0x4161a783a9093d 0x4c608b854f0559 0x514138864b0cb1 0x11ba099c1ad055e)) (q (w 0x64629e84ad0db6 0x49e093822b0c31 0x14aa0ccc2f50581 0x109c2444187830e) (w 0x25e19980968367 0x6e629487cf09d1 0xecc189864306fd 0x8640ee81450156))) (q (q (w 0x6ee256853d042e 0x3dc02386510b35 0xdbc04882cd0012 0x2ac19b85190cfa) (w 0xb04139874a808f 0xb3419b836e8123 0x2441988368838b 0xe2c18f409184e6)) (q (w 0x24420180450a32 0x148a022c3b3038a 0x136a048c35b06f2 0x6820e3c0b10706) (w 0x29409341a1859a 0x71400c81a0824f 0x22e04582088033 0xda20d0c0b10a7d)))) (q (q (q (w 0x1c01741c58162 0x73e1d3868c805f 0x2320e8c3370731 0x84367416b82d6) (w 0x82e1d984f483e7 0x6720ebc1d70865 0xb02108c0b50042 0x93c2954213813e)) (q (w 0x150c3d8808c849b 0x9340a38291074e 0x1662126c29d049e 0x4a6094824d0536) (w 0x532126c3b30039 0xbc00441298252 0xc2213ec0b5029b 0x32c1c085e30602))) (q (q (w 0x40406c820d0206 0x90c0fa827d01a2 0x4a40e981350052 0x33400b40cb823e) (w 0x33602a8009021e 0x50a081c0cb0b9d 0x40c15b823d0196 0x3320e9c129023e)) (q (w 0x8404787010742 0x17dc03f40cd8012 0x43408383a10192 0x154066802f01e2) (w 0x40c15b812903a6 0xe0434d402f823e 0xbc058809900a2 0xbe08f81290206))))))) (q (q (q (q (q (q (w 0x142064c0b50d25 0x14604e81f50056 0x32402887a90011 0x4a40a1823d013a) (w 0xbc0e680cb023e 0x32c01781cd0512 0x33c32f8058805f 0xcec1b480518bc6)) (q (w 0x2c424385bf0142 0x4a408f81cd056e 0xb0202cc29b0b32 0x1fc0d182db0836) (w 0x24062804f007a 0xcdc34a836906ca 0x4a4050845900a2 0x73415b829b043a))) (q (q (w 0x121c2df403d823e 0x166402c803d009f 0x4a409a81430536 0x1461c181e4807b) (w 0x36c22c809b0db1 0xc2d940598dbe 0xfb40ba801502b6 0x10441d9817a802b)) (q (w 0xe042f180150f56 0xa64014805900a2 0x28414f829d0286 0xacc08f8129005e) (w 0x13a00ac03d056a 0xf42cc8015051e 0xf1428b40158536 0xdf4198822106ca)))) (q (q (q (w 0x10bc35e84310646 0x764050803d033e 0x14609480150536 0x90c31885e300b1) (w 0x1440a182990052 0x28400a81d90536 0x4a414e811f007a 0x80c06d4015805e)) (q (w 0x136419b802b0726 0x10dc18785e306f2 0x8f414580a1017a 0x47c0a38129002a) (w 0x73c05e40158536 0x5414d852b028e 0x1dcc0128142805f 0x2c40a64025816a))) (q (q (w 0xf600a868d0252 0x1c32028c60f0d19 0xb4028819300ba 0xf415980d501a2) (w 0x4a408f828d004a 0xb601780150d1a 0x9c00880410581 0x9402d85e301a6)) (q (w 0x42c0878051016a 0x1a34094811f005a 0x107a012c02f002a 0xdb2013c381016a) (w 0x9c01e80d305c2 0x4a408f83a10702 0x9601280150d1a 0x912013c29b01f9))))) (q (q (q (q (w 0x9f406c836d0022 0x47c1c182470dd2 0x1a3409480250132 0x2d401e4011802a) (w 0x178c2ba402d8252 0x126c1e480ab0eba 0xb4008809f074e 0x26414e829b03de)) (q (w 0x1a34148802f004a 0x4a400a80270b7e 0x1f418680768023 0x960228046802b) (w 0x1e1413181f30bc5 0x130c008811f0a86 0xe043c24027847e 0x1bd426180270742))) (q (q (w 0x23c1d040278022 0xb600887850dea 0x3cc017c52b004d 0x15da01ec0110dea) (w 0x4437a82e7050e 0x15c01e810d0a56 0xb4013811f0bc6 0x443c282630dea)) (q (w 0x50c16482ee804f 0xb602b80550582 0x27c016801700f1 0x9c10880d301b2) (w 0x1bd413180b50042 0x9e008811f0f0a 0x1e12016c01104c5 0xb6008802d0042)))) (q (q (q (w 0x16fc24282370b6d 0x65c333830b093a 0x84406c816d0286 0x5c04782c1002a) (w 0xb405a80d3013e 0x98c01386f50f0a 0xb041d2811f0022 0x2d4069809f011e)) (q (w 0x1bd43c2802d023e 0x1dac01740178022 0xdf42ed81c30dea 0x440138785002e) (w 0x3b43ac85be802f 0x9e00886f50672 0x1692016c67d0581 0x2c4104402f87aa))) (q (q (w 0x16dc0968008807b 0x1664243848d004e 0x5c008852b0dea 0x144c0218796804f) (w 0x6841d080090056 0xcdc0e8842b0d06 0x1e1400b811f01e6 0x9c00882630dea)) (q (w 0x27413f81068057 0x10e0f8826e8083 0x3bc0be80478542 0x15414181890012) (w 0x9c00b811f0282 0x4413186f50f0a 0x10402340518056 0x1f22023c11f004e)))))) (q (q (q (q (q (w 0xac0038047050e 0x9c3c286f501de 0xb742df40078022 0x4437a8027090a) (w 0x1c0c180490b6e 0x5b40cd4007804e 0x4240a1802903ea 0x3ac05880990082)) (q (w 0x5c08f80070012 0x98c37a8785004e 0x25a003c0510022 0xa4160814303ce) (w 0x3ac05880990c6e 0x15c00485e303f2 0x98c0288007009a 0x4408f87850dea))) (q (q (w 0x52003c027002e 0x1044220401182de 0x427d82f2802b 0x5e0b580b68003) (w 0x9e11a86c90aa9 0x105410d81dd0679 0xe9c2bc40298292 0x106057858c8057)) (q (w 0xe1c1c2841109ed 0xec4254851a808f 0x2bc02285b08093 0x84c0b8404d8146) (w 0x9cc1d983130da6 0x55c12a869880a3 0x51a02ac4ef0976 0x160a007c52b001e)))) (q (q (q (w 0x15e2dc82a50e62 0x1340dd80550b61 0x15c2c68623011a 0xecc2cc85bd001e) (w 0x193426e400f8a56 0xc7c111873b0626 0x1361d980450032 0x612007c00f0b49)) (q (w 0x1b4c31780c3027a 0x1c2c00482f502aa 0xa941d981eb009a 0xcd411c820a809b) (w 0x13a02ac3b3087a 0x1c0202cc6f5074e 0xdc11981430eaa 0xde1d987490042))) (q (q (w 0xb0419182cb0c7d 0xbdc365803700aa 0x14201bc0210766 0xecc02681550d1e) (w 0x54426685d2809b 0x9cc0288765060e 0x13410583b30d1e 0x240108037028e)) (q (w 0x47c02c86c708c6 0x98c37a85990f0a 0x3e295800f000e 0x16c201bc0ad0235) (w 0x3c3d5404d8a32 0x1663da8578801f 0x14c424e83fd0c89 0xac3d5805b8816))))) (q (q (q (q (w 0x38c06e82a500b2 0x166429580570b7e 0x28c057804c80b3 0x15cc02ec655009b) (w 0x8b402e407788e6 0x163202ec5d504ea 0x16c42de8041042a 0x1dc02e83a703a2)) (q (w 0x38c12c825500b2 0x16629580dd0b32 0xfc202ec2510261 0xb203bc40b0dae) (w 0x1a7417a83f7020a 0xed426c865104e2 0x15d433e808b02ae 0xcdc2c6808d0a32))) (q (q (w 0x1cdc02d839680ff 0x1f0c34280d709b2 0xaba02dc40b08a2 0x1eaa045c6e504a6) (w 0x13b404581b500b6 0xa942c181190972 0xa942c1806f0a56 0x166202dc0590b32)) (q (w 0x15e2df805b00ae 0x1da02dc62300b9 0xc9a045c337052e 0xcdc33e807709b2) (w 0x25c02085b0812f 0x1742cc40978146 0x8b4276807f0146 0x1144160405d8b1a)))) (q (q (q (w 0x19f432882f507ee 0x17425c81170146 0x17619b808d0b7a 0x1042cc805b0b19) (w 0x164007805d0b62 0x16c202dc52b00ae 0x2340ee822d01d2 0xed42cf80ab0f3a)) (q (w 0x17402d85be80bb 0x14ac007805900ae 0xbfc01c800080af 0x15a000c1bf0636) (w 0xc8a01cc5a501fa 0x15e205878708a2 0x141c27f850b0659 0x44c07280e70002))) (q (q (w 0x1c2d882c50222 0xf0405981528003 0x5b42c180d900de 0x1d6400981b50392) (w 0xd7c1b083710656 0x98c3c28021023e 0x1c2d885b5058a 0x160c09f807c8027)) (q (w 0x130408e876300c2 0x8408f80130a22 0x11b2009c2630f0a 0x126c0ff844f0a82) (w 0x1d641cb810105e2 0x16600385b10656 0x18f424b8407005d 0x7f4275850d089e)))))))) (q (q (q (q (q (q (q (w 0x1be42c1837100b2 0x454020860d054a 0x98c3c2811f0146 0x1bd423186c70012) (w 0xbe00385b1058a 0x14bc24b844f0555 0x13fc2a584070a7a 0xaaa02cc31509fa)) (q (w 0x18f429d84230bce 0xcac1b0850d0a12 0xc7402c82f1072e 0xb14000802f0026) (w 0x16f42da80070b62 0x240058599091a 0x16e42ec84630d8e 0xa4c379814300ae))) (q (q (w 0x98c37a81250056 0xe429581470f56 0xc8a000c5a5001e 0x102c300871b08be) (w 0x72c37887768017 0x53c34581d70286 0xdec040400f87b6 0xf6c00783230d42)) (q (w 0x4e22f82c0801f 0xae11481c10561 0x8d2017c06d006d 0x11543e6403786e2) (w 0x159201cc3370812 0x11543ad405785e2 0x3a02cc3370812 0x2e1ed800b0772)))) (q (q (q (w 0xda41b6832f0e8d 0x16c202dc5e3001f 0x17605180af004a 0x95c10d406d8a56) (w 0xc05f407f835e 0x51436981590582 0xecc02a808d00fe 0x16642c1829d0f56)) (q (w 0x12ec25e84ad09aa 0xa7c2c1876700de 0xa742c6806d0a56 0x1fe21486aa80db) (w 0x2061ee83e90499 0x1f204dc38904e5 0x1c34010816f0f96 0x56416783cd0c5e))) (q (q (w 0x96c270407d8da6 0x16c4057811304b2 0x95c253409d800e 0x1bc04fc587023a) (w 0x1b4c0a2809d0143 0x154027868f0582 0x1c2d8858d015e 0x1eac1d9858300da)) (q (w 0x13e14f829d0a56 0x166202ac3b30101 0xe9c377404f809e 0x20606e804c80db) (w 0x2042da806f0bf9 0x206245825904b6 0xfdc2f1806d0ae1 0xcdc1d0854309f2))))) (q (q (q (q (w 0x27407c82d0813b 0x23419b85750cfa 0x294027829d009a 0x122c05785b10146) (w 0x122046c7ab090e 0xefc035806903c2 0x54c2ec809f0436 0x147c24585b50b72)) (q (w 0x23408b84bb095a 0x1eac1fa829d0102 0x29c027829f0b06 0x160a024c29d0b1a) (w 0x96c2da829f0bfa 0x2bc027811304b2 0x1242c680070b62 0x54c0504069853a))) (q (q (w 0x2bc034829f0b06 0x12400385b10b1a 0x27a024c04f053a 0x160c0a9806f012e) (w 0x1b42bc80e3053e 0xa742c681470816 0x1eac053848b009e 0x20c10c40498092)) (q (w 0xcc0a4806b0436 0x139c08b811b0067 0x1242cc404f8982 0x1a619c81c48093) (w 0x1902036c1a503b5 0x69410f4081834a 0x760d2801c8107 0x1ea046c1a50eed)))) (q (q (q (w 0x69437d407b834a 0x2760d28164812f 0x93204fc1a5058d 0x69402a40a1834a) (w 0x2b600385b080ab 0x4e1f0801308f9 0x1602000c0490001 0xc8c03b40498586)) (q (w 0x102c228808b066e 0x22e1a2814280ef 0x2c62a2857d040d 0x2c41c283ab0029) (w 0x60538000802b 0xe1403f86e108fd 0xc4c0b4801c80ff 0x50a00ec3b30576))) (q (q (w 0x3640ce836702ce 0xe14009847e814f 0x2c61f1847a8027 0xcfa059c40702c5) (w 0x1ed4085834b0132 0x1b8c16b4099874e 0x105c37b81670026 0xf3404e808d013e)) (q (w 0x93c000408d87b6 0x27e14d8000813b 0x205bc7d10001 0xa0400040bd83d2) (w 0x30e0bf8000817f 0x2062c1830001 0x3dc00040c98796 0x33607980008197)))))) (q (q (q (q (q (w 0x2067c2650001 0xa1c00040d184de 0x356150800081a7 0x206bc2690001) (w 0x9b400040d984d6 0x39612e800081c7 0x2073c25f0001 0x99c00040e9850a)) (q (w 0x3b6362800081d7 0x2077c09d091d 0x1174000407380e6 0x3ce356800081e3) (w 0x207bc4a50001 0x1db400040f98ea6 0xd604e803481fb 0x2080c4f10001))) (q (q (w 0x2740f141038a3a 0x41e13d8000820b 0x2042c09d0109 0x1c94000410983aa) (w 0x4363c880008217 0x2087c55b0001 0xf5c00041118302 0x45610780008227)) (q (w 0x208bc1ed0001 0x2740b9411d85f6 0x4a62128000824b 0x2096c2e70001) (w 0x194c00041318296 0x4f616e8000826b 0x207fc0ff0001 0x27401940018086)))) (q (q (q (w 0x10e04e804e8067 0x34c09e83a7025d 0x121411685ae809f 0x5ac15c8008813b) (w 0xc14328412f866e 0x4f633e802d09b2 0x16a209fc0bf0285 0xbc250409d813a)) (q (w 0x12e025858c805f 0x1bd20a0c0a30d11 0x23c0044147819a 0x6dc2d2408f845e) (w 0x2dc09a808f0abe 0x1622047c0c502ee 0x16c403781b10c36 0x1bc2ec8064826b))) (q (q (w 0x2e4195808f026a 0x101c1fd849b073a 0x14b419083c90582 0x39c3398177016e) (w 0x1f2424485b9013e 0x8b43a6861280cb 0x25439c408f816e 0x2bc13885b101a2)) (q (w 0x124c3bf86290146 0x1bc05b81bd011e 0x163405b813100ca 0x34c37a40b98b72) (w 0x2e43ac809501a2 0x1963e48065013e 0xd60c584a30069 0x158c2d886d10689))))) (q (q (q (q (w 0x1bc2f780a5015e 0x1940bb80c30286 0x169c0a484890ce6 0x25605b809f0b12) (w 0xb0407480890285 0x71c35b83690002 0x2bc2b185b1070a 0x122433980a3014a)) (q (w 0x3a404540898b12 0x77421d80d1026a 0x12ec11284ad0436 0x25404487670c32) (w 0x2dc2d385890292 0x12243398065013e 0x16c4037870e8113 0x13b42f68225068a))) (q (q (w 0x17a426b85e50962 0x22e05b81bd0ce6 0x9dc06f80e1005d 0x12c432385fb044e) (w 0x135c03784790af6 0x5740458559009e 0x1940bb80c30286 0x2dc04481bd0912)) (q (w 0x419c813c805f 0x2bc13885b10a5a 0x2dc31a86290146 0x54c05b81bd00de) (w 0x163405b8089005e 0x63425181248003 0x1f2400085b8805f 0x1bd406980988003)))) (q (q (q (w 0x13e08f8785000e 0x4032c4830b7e 0x39c1904001813e 0x2261db864f0816) (w 0x1f22045c06f016d 0xc5a044c4890112 0xbc43e1831d036a 0x149c0bb81430f8e)) (q (w 0x2dc327840b0c12 0x122401f87c90222 0xedc05b808900de 0x27c03240018002) (w 0x15a41e98112807f 0x9842d840658f6e 0x1aec03783650f1a 0x18240bb84d9071e))) (q (q (w 0x193c20585490cda 0x192044c673016e 0x101c0af81210a6a 0x2dc04f80f90b4e) (w 0x23c2d340658b86 0x170c03285c5013e 0x169a032c08b0112 0xbb42e181bd013e)) (q (w 0x171c05f8065036a 0x162c2d84065816e 0x17a426b85030dae 0x5dc26c82f1071e) (w 0x1f2432785490c12 0x16b2044c489016e 0x178c32d836d0092 0x188a024c5ab0ac6))))))) (q (q (q (q (q (q (w 0x1241588225068e 0x2bc28f84ed0b62 0x134c2f280a3014a 0x19cc0d68635013e) (w 0x122405b81490f92 0x19404480b700de 0xedc00084890906 0x1f2405f82ec8093)) (q (w 0x6f42dc40658912 0x19405b81310113 0x163402481b50002 0xa41b04001807e) (w 0x182407582ea8053 0xffa01fc64f0816 0x23c11382770166 0x17b43bd81bd02ee))) (q (q (w 0x170c2d3857b0ab2 0x12f426a863d016e 0x1e8a024c4b909da 0x10ec09a8361037a) (w 0x1240a48587035a 0xfc04f80cd016e 0x142c05783b70f92 0x1a6425e84d50976)) (q (w 0x1bc00080dd0b62 0xb0c2b24065816e 0x22e05b86e306ca 0x15b405185e306d5) (w 0x16ac0d381270f7e 0x6f42d2408f816e 0x22c2b282c3011e 0x5dc20282f1072a)))) (q (q (q (w 0x1240a481ad035e 0x46425e84d50a02 0x2dc3478065030e 0xfc04f80cd01ba) (w 0x61db80010f92 0xac0d480350ef5 0x42c6402b837a 0x8ec00740018912)) (q (w 0x4fc17640358a66 0x13b409981b508ca 0xfe25e84b909aa 0x2dc01a80a30236) (w 0xab201ac40b000a 0x1c3a024c4f300a6 0x2dc01a85b1007e 0x4098840b000a))) (q (q (w 0xd605b806f0912 0x1dc416080e7046d 0x1b4040845f0aba 0x1ad41ed800b0e36) (w 0x102c01a808d0dfe 0x122404f80b7000a 0x6cc02d400b8002 0x11e40bb8567006b)) (q (w 0x2dc05180a50b72 0x11c416c81f6807f 0x10e40ef853d0322 0x13cc34484bb037a) (w 0x2dc1dd803f0236 0x15bc0518034807f 0x11e409084f302ee 0x2dc01f85d1037a))))) (q (q (q (q (w 0x62c0178162806b 0x243c6860b0062 0x16c2f880690146 0x57c29a80730bc6) (w 0x8a41138649037a 0xeec01a81a7045a 0x2c05b809f07ea 0x7da017c0010912)) (q (w 0x1744238846f06ea 0x13cc2f6843903be 0x12ec29e80af06c6 0x12fc38784b909da) (w 0x41dd802f0b62 0x1bc09880b70016 0x4c2b3402f816e 0x17b42638013844a))) (q (q (w 0x46c25c84ed0b72 0x4a4371800f0146 0xbc00080b70016 0xc604480b6801f) (w 0xc409080130561 0x1c3c25c84ed057e 0x2c244800f0b62 0x1bc0988001005e)) (q (w 0x63e4858d016e 0x2005c0bf0bd5 0x51c027400181aa 0x604f87c90002) (w 0x3e05b808d00f5 0x342009c2c50051 0xbe407683ef0f02 0x45c00480c501fa)))) (q (q (q (w 0xbe00084090402 0x182c11282710f41 0x1024037807509e6 0xc600080b70f0a) (w 0xbc04980cb0011 0xfbc068402f8002 0x12641fb83f9073a 0xb8c09b40358812)) (q (w 0x434103805f0a9a 0xd405f80e901a6 0x433984af0046 0x1a242c640038006) (w 0x1e84112806f0047 0x1e1423b80b70812 0x394000834303ba 0x429080590686))) (q (q (w 0xe4401b8680806b 0xd4195800301ba 0x11dc2d28031005e 0x148410080590b62) (w 0x342001c0010f0a 0x2f408083f90722 0x8d4086824b0932 0x80420484cb03ca)) (q (w 0xc3b4866c805f 0x3542908059005e 0x5c02240038002 0x3407740178766) (w 0x13b405b81bd0002 0xfd405b85a50bda 0x1e14001855f0922 0x403b400d8b72)))))) (q (q (q (q (q (w 0x5e00c8016805f 0x122017c001005e 0x1d9c03784b909da 0x3401784770b4a) (w 0xc2af80b70f0a 0x162426485a68007 0x6f43e9400d8ac6 0xe06a8002805f)) (q (w 0xbe2dc8477005d 0x7ec31e80b306b9 0x182c25e81770316 0x403787670f1a) (w 0x1f1405b81bd0776 0x11dc05b85a5005e 0xc63c28001002e 0x11ac01887bd0105))) (q (q (w 0x400b83b3016e 0x1e1401785a48063 0x3fc0dd84ba805f 0xd600085890b5a) (w 0xaf40a183df096d 0xecc088843f0122 0xcac0378122806f 0x157c1bb802f006e)) (q (w 0xc05b87850062 0x400b84770b62 0x6c1f081988007 0x164a00bc0b10142) (w 0x12ec0de85d10376 0x2dc037876709e6 0x184a00dc0350002 0xc006806f02a6)))) (q (q (q (w 0x362dc8785016e 0xbe05b81530efd 0xbc05187330ae9 0x16e405b81bd0002) (w 0x1e14001800d0b4a 0xbe0a98618801b 0x2942b340318b1a 0xd605b80310b1a)) (q (w 0x1cf40bb87610581 0x15a40a483370bde 0x89400080b70456 0x2dc03782310b1a) (w 0xb40718760806f 0x28c016c3370a32 0x8c41698001006e 0x1e14000800d006a))) (q (q (w 0x2da006c0030b4a 0x4c2b440358062 0x142c25680b70456 0x1d9c25d858d0a3e) (w 0x11dc01a8037816e 0x1e142d2800d0b62 0x157a001c0d50006 0xf9c10b85f308aa)) (q (w 0x2ac08a811d03ba 0x4842c6400d8002 0xe42dc81bd0ace 0xd605b806f0002) (w 0x940ee81410b19 0xd42af80398156 0xfe00080b700de 0x11635785ed0b25))))) (q (q (q (q (w 0x10240dc834d031d 0x10cc138865e8093 0xab402286f702da 0x2dc02482250496) (w 0x13b402585b10002 0x12ec25c81dd095a 0x2dc3b38139022a 0xc01f84770b62)) (q (w 0xe201fc5a50f0a 0x1bc2c883570456 0x1e140018001016e 0x181201cc03f0b4a) (w 0x164409c835703ba 0xe42d880b700de 0xe62d28003007e 0x2dc3b3861f0019))) (q (q (w 0x28c19b838c801b 0xe41da8449001a 0x169401a80010006 0xd5a006c58d0f0a) (w 0xd5a018c0310456 0x163405b8031014a 0x16943c28003001a 0x774011400d8072)) (q (w 0x2dc03780370272 0xe400684770b62 0x3542d287850006 0x3607282a28007) (w 0x2da001c09f0005 0xd642e340138026 0x151c18185388047 0xc1c180f500e2)))) (w 0x5c00083b30182 0x35405b85210182 0xbc0010766 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,115),(1,152),(2,139104395567159),(3,1761313),(5,1139547611030438069),(6,1139547608681177202),(7,9187564044875917443254),(8,70427492918818678030581896),(9,108211479824628243642114070),(10,9335174026807401980018),(11,16712032487),(12,1058472920454586482),(13,614090803557986047342032453654),(14,614090803705735640322612805679),(15,134155586953330),(17,138554170458214),(18,127008022642802),(19,1139547610426310770),(20,7261949482789720653145746348302358),(21,53175245398903425531660500433637785632),(22,8892389107652164239474),(23,69519949494915826679283734),(25,767557282543071790372944527375),(30,1035946122064060530),(32,12214525975),(33,130870426294833415283015702),(35,9335174026811428511858),(38,84670046199831),(40,41210936229538909918150507829535121522),(42,72846451641938078321229871),(43,183632065511471),(46,127001243869207),(49,292764765258956817),(51,139104395960353),(62,337599989511240735256803973677586723315857),(63,9187564028380088311922),(66,4206235996806088712202),(67,963870385950072966),(75,7084346955458032042031),(77,9150643533480527052914),(78,76171477274730071985692727),(79,193),(83,5030572429837740257951814373261448),(84,12618608874393092939858),(85,1917106),(86,704545),(91,46),(96,136904366006386),(98,15771984011),(100,98415552807026),(101,1269899),(102,1286299),(103,12685041819),(105,16980091037),(106,183),(107,1466539),(108,1466523),(113,1400987),(115,1548459),(120,13557194866),(121,14094516363),(123,136904365744242),(126,15772303499),(129,139103388999794),(130,4575067278447493840924),(131,129206375235757),(132,1085496714423672977),(133,129207784521867),(134,16980091048),(135,139103993348269),(138,1917109),(142,1917075),(149,12691900403601294032920),(150,129207381893277),(151,76171477238713923444752498),(157,1000275199001013012507903836174),(158,9335020891779244720278),(169,126456051392551),(176,1053963273177809030),(199,9335174018562608398450),(202,3837386685925720252463),(216,1035945574924869696),(242,1139547609419292786),(258,9335151500564605853842),(259,9335174016363585175666),(288,75264635128894884081246356),(305,12886081569),(359,1040455773099180175),(387,116009685147786),(388,114912522731674),(393,1058473471284396146),(396,183623811121199),(399,124259243802738),(411,14430134386),(433,3209985700644520198158),(450,136903761952921),(473,129208120270962),(481,13208332681418425950255),(488,134705409581170),(501,75264524574524632911257745),(503,124808731189362),(516,139104933027954),(526,134704335839346),(533,118211057238130),(542,124259109388402),(545,76171477279255118197964914),(547,1139547610090717298),(548,1139534964968824946),(550,124259109585010),(553,118761685827698),(557,9335174030109561127026),(585,9150620988537844391975),(597,1053967120931905690),(598,3449143),(600,3514655),(601,3547439),(602,1139547610090455154),(604,3383583),(608,3547423),(609,118761685311602),(610,1139547610761625714),(615,3318105),(616,9335174009766783688818),(618,3481903),(622,128107534303346),(623,3383607),(640,3481935),(645,3449175),(647,3514711),(650,9298244509318241714380),(655,3449191),(680,8486322008206566809616),(688,1121514514984001650),(698,118761685434482),(699,2064618),(702,1121515066619011186),(703,1121530463137374361),(709,1504258906229653551),(712,138554170064950),(718,1396163716999208998),(740,138554573144176),(742,138555110015096),(748,136354877808745),(753,119311441690777),(756,11142297321521979711530),(764,126457864577158),(775,10537361542),(778,1445686270402904086),(779,1292563332980850710),(780,2066283060076048810006),(781,3210102802481504583694),(783,2547999),(785,136352328237113),(790,333304858486767638),(794,1771099121151471960078),(808,139102315430088),(818,279794095989347741577211330592),(833,14094540954),(836,2066283061724913516558),(844,1288077325875019802),(849,1121530463808970968),(869,132506923581645),(890,12886179873),(903,1288077325875019790),(904,6125438744705404038538038238920710),(940,1139526167331815457),(944,132506923409578),(945,157233317101590),(947,157233317150742),(957,11806425149670160719904),(958,118207768879242),(995,1121528814205796521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xc7c00c80fd0191 0x6600083b3066e 0x113200dc6230035 0x6a018c43d01b2) (w 0x6600c85b10082 0x2dc36580550581 0x6e00083b30062 0x6606a80170032)) (q (w 0x81c08684130989 0xc000857d03ca 0xd60018001008e 0xcdc2ba80fd0ef9) (w 0xde00080030706 0x1bc2dc81bd0c69 0x2dc05785a502a6 0x6401b80398b62))) (q (q (w 0xe94096403f8b1a 0xc2407184008083 0xc1c283870616 0x14942568028808b) (w 0x1c3c02184bb0a22 0x2dc03785a70362 0x50a023c0af0002 0x18c30c85510212)) (q (w 0x10403f82250492 0x2bc0018001016e 0x4aa020c0370b62 0xd7c18c84cf05aa) (w 0x4ec28285110c36 0x1bc13c8043058a 0x1042bc85bf0b6a 0x405b80af008e)))) (q (q (q (w 0x16c423580030176 0xc000857d006e 0x6406a803f006a 0x12cc03081aa806b) (w 0x2a4063851100f2 0xcac18880210482 0x50c0da809708ea 0x10c421686830736)) (q (w 0x38c07380090f8e 0x1140bb80c501ae 0xbd43b0810701e2 0xc1b88385081a) (w 0xdc2d880b70002 0xd42c6402181aa 0x6406a803f0042 0xc3be8574806b))) (q (q (w 0xde000833701fa 0x1494260806f0231 0x2d41b782c30786 0x3740978009075e) (w 0xe0417a86830ca2 0x3f42da80370bc6 0xc0008337007a 0xe400c80b7006a)) (q (w 0xb201bc58d0032 0x2426180b506fa 0x419b803d01fa 0x188c017402d8006) (w 0xb42d880b7015e 0x163400c8035006e 0xcc34c401981aa 0x2dc25c84df005b))))) (q (q (q (q (w 0x42a017c0af0002 0x12c4016403385f2 0x2dc26984d7095a 0x4a016c0af0002) (w 0x149428887670c3e 0x405b80af0086 0xd611684928027 0x5600180010029)) (q (w 0xde20580670939 0xc4c167801100a1 0x4600083b30006 0x59c053808701b5) (w 0x40c0a1801102a2 0xecc04d801d021e 0x1c08f8003016e 0x34c01b801504c6))) (q (q (w 0x4600080190dea 0x442da85d90329 0x2b42c685a5045a 0xdc2dc80150b7a) (w 0x2dc00c86f501a6 0x110c18380a68023 0x334019803100fa 0x7404d83b30006)) (q (w 0x1c08f8001016e 0x5c00882630dea 0xa2003c01b0032 0x134c256850b0a3e) (w 0x2b403782c5035a 0x2b405781bd016e 0x16d42d281530b1a 0x4605b8019000e)))) (q (q (q (w 0x41f5857d0285 0x16e408480210006 0x1c13186f50022 0xdcc04240118032) (w 0x6bc1af83610076 0x1bc162858b0ec6 0x135428084b10a1e 0x188c2ce84e309ca)) (q (w 0x16d40a980110b7a 0x3ec05b80af000e 0x2b42c680010dea 0x63a003c0d50032) (w 0x10241c2857f0746 0xc000800b004e 0x81c1c3845a8017 0x3dc0018005088e))) (q (q (w 0x185415840118002 0x2e0058576802b 0x36435186830709 0x400183d107de) (w 0x2e005800f0156 0x894007c06f06c5 0xc05b800d09a2 0xed400084b503ba)) (q (w 0x4204801f0b62 0xc0c1d6400d876a 0xcdc004816101e6 0x406080030ac2) (w 0x37c0824017823a 0x1c440bc84850d32 0x17a401584b10ef6 0xbc01684e509da)))))) (q (q (q (q (w 0x2bc31a821b00d6 0x8a411380170b62 0x7740a481bd0cca 0xed405580230b92) (w 0x66005800d016e 0x10ac16182f10c59 0x2dc001838308a6 0x1214082401b8002)) (q (w 0x17a4015877b02f2 0x89c017802d09da 0x6f433286350452 0x8c2e481dd0292) (w 0x6c2d880b70156 0x6407d80cd009a 0x360058001001a 0x1a0c2fc84dd0a29))) (q (q (w 0xcdc22980170c1e 0xed400185610706 0x4c01140178002 0x3400880170b62) (w 0x1c2d2800b076a 0x17400a400b8b1a 0x7742dc8623037a 0x169400080b70156)) (q (w 0x362c680070016 0xf3416180570955 0x140410d8145079e 0x1d9c25d84bd095a) (w 0x1341ef801183ba 0x2ac08a80d90286 0x140008007016e 0x42002c58d001a)))) (q (q (q (w 0x2d400480cb09ba 0xc05b80250146 0xe08e80ab0002 0x16c4007809d0b99) (w 0x2dc05581dd0006 0x1644002800b000e 0x1d9a001c005000e 0x33c09e40058c2e)) (q (w 0x14004c0a3009a 0x7740008337016e 0x3605b85a70292 0x1bc00280350d11) (w 0xc7c0ee80b7000b 0x2400383b50002 0x418f8449066e 0xc7c0068007076a))) (q (q (w 0x2c1da80010892 0x12004c003000e 0x2bc05b80ab03ba 0x1c00485b10b4a) (w 0x15dc2c6800b0006 0x812001c0d5000e 0x3341d38759083a 0x1bd42bb80ab023a)) (w 0x35400180070002 0x13e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z417 1),Z1533,(R Z3123 u128 128),(R u1 Z417 1)⟩,⟨Z703,(R u98 Z1932 98),Z3684,Z703⟩,⟨Z1065,Z2258,Z4019,Z1065⟩⟩,⟨⟨Z172,(R u95 Z1379 95),(R Z2805 u114 114),Z172⟩,⟨(R Z510 u66 66),(R u127 (R u95 Z1592 95) 127),Z3317,(R Z510 u66 66)⟩,⟨(R u15 Z778 15),(R u39 Z2021 39),Z3789,(R u15 Z778 15)⟩,⟨(R u82 Z1121 82),(R u109 Z2362 109),Z4064,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1436,Z2947,(R u65 Z232 65)⟩,⟨Z594,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3467,Z594⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3863,(R u82 Z910 82)⟩,⟨Z1200,(R (R Z2619 u55 55) u59 59),Z4153,Z1200⟩⟩,⟨⟨Z300,(R u95 Z1476 95),Z3004,Z300⟩,⟨(R u15 Z620 15),(R u98 Z1829 98),Z3575,(R u15 Z620 15)⟩,⟨(R u18 Z983 18),(R (R Z2196 u47 47) u59 59),Z3924,(R u18 Z983 18)⟩,⟨Z1247,Z2681,Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1328 82),(R Z2778 u50 50),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z441 65),Z1538,(R u63 (R u61 Z3135 61) 63),(R u65 Z441 65)⟩,⟨Z719,(R u98 Z1942 98),Z3716,Z719⟩,⟨Z1076,(R Z2270 u112 112),Z4035,Z1076⟩⟩,⟨⟨Z184,Z1399,(R (R Z2884 u55 55) u64 64),Z184⟩,⟨Z522,Z1606,Z3327,Z522⟩,⟨(R u15 Z785 15),(R (R Z2059 u103 103) u112 112),Z3800,(R u15 Z785 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2374,Z4074,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1440,(R (R Z2960 u123 123) u125 125),(R u65 Z239 65)⟩,⟨Z605,Z1781,Z3495,Z605⟩,⟨Z935,(R u98 Z2151 98),Z3872,Z935⟩,⟨Z1214,Z2636,Z4158,Z1214⟩⟩,⟨⟨(R u15 Z314 15),(R u95 Z1484 95),(R Z3017 u114 114),(R u15 Z314 15)⟩,⟨(R Z643 u45 45),(R u98 Z1839 98),Z3602,(R Z643 u45 45)⟩,⟨(R u82 Z999 82),(R (R Z2219 u111 111) u123 123),Z3934,(R u82 Z999 82)⟩,⟨Z1268,Z2692,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1337,Z2787,(R u65 Z118 65)⟩,⟨(R u65 Z449 65),Z1542,Z3177,(R u65 Z449 65)⟩,⟨(R u15 Z725 15),(R u98 Z1949 98),Z3724,(R u15 Z725 15)⟩,⟨(R u82 Z1103 82),(R u109 Z2309 109),Z4045,(R u82 Z1103 82)⟩⟩,⟨⟨Z194,Z1413,(R (R Z2909 u119 119) u128 128),Z194⟩,⟨Z542,(R (R Z1631 u31 31) u64 64),Z3337,Z542⟩,⟨Z815,Z2093,Z3829,Z815⟩,⟨(R u95 Z1157 95),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4115 u48 48) u112 112),(R u95 Z1157 95)⟩⟩,⟨⟨Z281,(R u61 Z1454 61),(R Z2990 u50 50),Z281⟩,⟨Z612,(R (R Z1795 u97 97) u103 103),Z3536,Z612⟩,⟨Z953,(R u98 Z2160 98),Z3901,Z953⟩,⟨Z1224,(R (R Z2646 u119 119) u123 123),Z4163,Z1224⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1500,(R (R Z3094 u59 59) u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨(R u109 Z653 109),Z1852,Z3617,(R u109 Z653 109)⟩,⟨(R u82 Z1011 82),Z2223,Z3939,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),(R Z2697 u114 114),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1366 u31 31) u59 59),Z2794,(R u65 Z128 65)⟩,⟨Z486,Z1551,(R (R Z3225 u125 125) u128 128),Z486⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3769,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z4056 u48 48) u112 112),(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1429,(R u61 Z2919 61),(R u1 Z212 1)⟩,⟨(R Z564 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3460,(R Z564 u79 79)⟩,⟨(R (R Z827 u79 79) u112 112),(R u109 Z2103 109),Z3854,(R (R Z827 u79 79) u112 112)⟩,⟨Z1187,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4137 u48 48) u112 112),Z1187⟩⟩,⟨⟨Z289,(R u61 Z1466 61),Z2997,Z289⟩,⟨Z616,(R u34 Z1813 34),Z3543,Z616⟩,⟨(R Z965 u81 81),Z2185,Z3912,(R Z965 u81 81)⟩,⟨Z1228,(R Z2671 u50 50),Z1228,Z1228⟩⟩,⟨⟨Z401,Z1516,(R (R Z3118 u123 123) u128 128),Z401⟩,⟨(R Z665 u79 79),(R u109 Z1898 109),Z3639,(R Z665 u79 79)⟩,⟨Z1027,(R Z2249 u48 48),(R (R Z3952 u48 48) u112 112),Z1027⟩,⟨(R u18 Z1297 18),Z2733,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1322 82),(R Z2751 u125 125),(R u65 Z24 65)⟩,⟨(R u1 Z423 1),Z1534,(R u63 (R u61 Z3125 61) 63),(R u1 Z423 1)⟩,⟨Z714,(R u98 Z1936 98),Z3686,Z714⟩,⟨Z1069,Z2259,(R (R Z4025 u48 48) u112 112),Z1069⟩⟩,⟨⟨Z174,Z1381,(R (R Z2880 u55 55) u64 64),Z174⟩,⟨Z512,(R u127 (R u95 Z1594 95) 127),Z3321,Z512⟩,⟨(R u15 Z779 15),Z2053,Z3791,(R u15 Z779 15)⟩,⟨Z1126,(R u109 Z2363 109),Z4068,Z1126⟩⟩,⟨⟨(R u65 Z233 65),Z1437,Z2948,(R u65 Z233 65)⟩,⟨Z595,Z1746,Z3488,Z595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2131 34),Z3864,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,(R (R Z2620 u55 55) u59 59),Z4154,Z1202⟩⟩,⟨⟨(R u15 Z308 15),Z1478,(R Z3012 u114 114),(R u15 Z308 15)⟩,⟨(R u15 Z621 15),(R u98 Z1836 98),Z3577,(R u15 Z621 15)⟩,⟨(R u18 Z985 18),Z2198,Z3925,(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),Z2682,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1329 82),Z2781,Z88⟩,⟨(R u65 Z443 65),Z1539,(R u63 (R u61 Z3137 61) 63),(R u65 Z443 65)⟩,⟨Z720,(R u98 Z1943 98),Z3719,Z720⟩,⟨(R u18 Z1081 18),(R Z2271 u112 112),Z4039,(R u18 Z1081 18)⟩⟩,⟨⟨Z185,Z1400,Z2898,Z185⟩,⟨(R u15 Z524 15),Z1623,Z3328,(R u15 Z524 15)⟩,⟨Z789,Z2064,Z3813,Z789⟩,⟨(R (R Z1153 u31 31) u55 55),Z2375,Z4075,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1441,(R (R Z2961 u123 123) u125 125),Z244⟩,⟨Z606,Z1782,Z3496,Z606⟩,⟨(R Z940 u17 17),(R u98 Z2152 98),Z3881,(R Z940 u17 17)⟩,⟨Z1218,(R (R Z2641 u119 119) u123 123),Z4159,Z1218⟩⟩,⟨⟨(R u15 Z317 15),(R u95 Z1485 95),Z3071,(R u15 Z317 15)⟩,⟨Z650,(R u98 Z1840 98),Z3613,Z650⟩,⟨(R u82 Z1000 82),(R Z2220 u123 123),Z3935,(R u82 Z1000 82)⟩,⟨Z1277,Z2693,Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,Z2788,(R u65 Z125 65)⟩,⟨(R u65 Z450 65),Z1545,Z3221,(R u65 Z450 65)⟩,⟨(R u15 Z726 15),(R u98 Z1950 98),Z3730,(R u15 Z726 15)⟩,⟨(R u82 Z1107 82),(R u109 Z2311 109),Z4046,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1423,(R (R Z2910 u119 119) u128 128),(R u1 Z205 1)⟩,⟨Z546,(R u95 Z1633 95),Z3339,Z546⟩,⟨Z817,Z2094,Z3830,Z817⟩,⟨(R Z1178 u119 119),Z2525,Z4120,(R Z1178 u119 119)⟩⟩,⟨⟨Z282,(R u61 Z1456 61),Z2992,Z282⟩,⟨Z613,Z1799,Z3539,Z613⟩,⟨Z962,(R u98 Z2161 98),Z3902,Z962⟩,⟨Z1225,Z2647,Z4164,Z1225⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1503,(R (R Z3096 u59 59) u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨(R u109 Z654 109),(R (R Z1877 u33 33) u45 45),Z3618,(R u109 Z654 109)⟩,⟨(R u82 Z1012 82),Z2226,Z3944,(R u82 Z1012 82)⟩,⟨(R Z1287 u81 81),(R Z2699 u114 114),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),Z2799,(R u65 Z129 65)⟩,⟨Z489,(R u127 (R u95 Z1583 95) 127),(R (R Z3226 u125 125) u128 128),Z489⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3774,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z4060,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1430,(R u61 Z2931 61),(R u1 Z213 1)⟩,⟨Z565,(R u98 Z1735 98),Z3463,Z565⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2106,Z3858,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,Z2594,(R (R Z4138 u48 48) u112 112),Z1190⟩⟩,⟨⟨Z293,(R u61 Z1467 61),Z2998,Z293⟩,⟨Z617,(R u98 Z1826 98),Z3559,Z617⟩,⟨(R Z969 u81 81),(R (R Z2191 u47 47) u59 59),Z3914,(R Z969 u81 81)⟩,⟨Z1229,Z2678,Z1229,Z1229⟩⟩,⟨⟨Z402,Z1525,(R (R Z3119 u123 123) u128 128),Z402⟩,⟨Z671,(R (R Z1901 u97 97) u103 103),Z3665,Z671⟩,⟨(R Z1048 u17 17),Z2252,Z3955,(R Z1048 u17 17)⟩,⟨(R u18 Z1299 18),Z2736,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),(R u65 Z25 65)⟩,⟨(R u1 Z424 1),Z1535,(R u63 (R u61 Z3126 61) 63),(R u1 Z424 1)⟩,⟨Z716,(R u98 Z1937 98),Z3688,Z716⟩,⟨(R Z1070 u81 81),Z2265,Z4030,(R Z1070 u81 81)⟩⟩,⟨⟨Z175,Z1394,(R (R Z2881 u55 55) u64 64),Z175⟩,⟨(R u15 Z518 15),(R u127 (R u95 Z1597 95) 127),Z3324,(R u15 Z518 15)⟩,⟨(R u15 Z780 15),Z2056,Z3792,(R u15 Z780 15)⟩,⟨Z1129,(R u109 Z2364 109),(R (R Z4070 u48 48) u112 112),Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1438,Z2958,(R u65 Z237 65)⟩,⟨Z599,(R u39 Z1763 39),Z3489,Z599⟩,⟨Z917,(R u98 Z2145 98),Z3866,Z917⟩,⟨Z1210,Z2623,Z4156,Z1210⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1479,(R Z3013 u114 114),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z630 15),(R u98 Z1837 98),Z3578,(R u15 Z630 15)⟩,⟨(R u82 Z997 82),(R (R Z2217 u111 111) u123 123),Z3929,(R u82 Z997 82)⟩,⟨Z1265,Z2690,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1331 82),Z2782,(R u1 Z102 1)⟩,⟨(R u65 Z446 65),Z1540,(R u63 (R u61 Z3139 61) 63),(R u65 Z446 65)⟩,⟨Z721,(R u98 Z1944 98),Z3721,Z721⟩,⟨(R u18 Z1083 18),(R Z2275 u112 112),(R (R Z4041 u48 48) u112 112),(R u18 Z1083 18)⟩⟩,⟨⟨Z187,Z1401,(R (R Z2906 u119 119) u128 128),Z187⟩,⟨(R u15 Z529 15),(R (R Z1629 u31 31) u64 64),Z3333,(R u15 Z529 15)⟩,⟨Z794,(R (R Z2089 u33 33) u45 45),Z3823,Z794⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2381 u112 112),Z4077,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1442,(R (R Z2964 u123 123) u125 125),Z275⟩,⟨Z607,Z1792,Z3500,Z607⟩,⟨Z950,(R u98 Z2154 98),Z3896,Z950⟩,⟨Z1222,(R (R Z2642 u119 119) u123 123),Z4160,Z1222⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u95 Z1487 95),(R (R Z3092 u59 59) u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u109 Z651 109),(R u98 Z1841 98),Z3614,(R u109 Z651 109)⟩,⟨(R u82 Z1007 82),(R (R Z2221 u111 111) u123 123),Z3936,(R u82 Z1007 82)⟩,⟨Z1280,(R Z2694 u114 114),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),Z2789,(R u65 Z126 65)⟩,⟨(R u65 Z452 65),Z1546,Z3223,(R u65 Z452 65)⟩,⟨(R u15 Z729 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3756,(R u15 Z729 15)⟩,⟨(R u82 Z1109 82),(R u109 Z2320 109),Z4048,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1424,(R Z2911 u128 128),(R u1 Z206 1)⟩,⟨Z547,(R u95 Z1634 95),Z3439,Z547⟩,⟨Z820,(R u109 Z2096 109),Z3832,Z820⟩,⟨Z1182,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4135 u48 48) u112 112),Z1182⟩⟩,⟨⟨Z287,(R u61 Z1457 61),Z2994,Z287⟩,⟨Z614,(R u34 Z1810 34),Z3540,Z614⟩,⟨Z963,(R u98 Z2163 98),Z3903,Z963⟩,⟨Z1226,Z2652,Z4167,Z1226⟩⟩,⟨⟨Z386,Z1512,Z3111,Z386⟩,⟨(R u109 Z663 109),(R u109 Z1886 109),Z3619,(R u109 Z663 109)⟩,⟨Z1021,Z2231,Z3945,Z1021⟩,⟨(R u18 Z1290 18),Z2700,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u95 Z1368 95),(R Z2802 u114 114),(R u65 Z130 65)⟩,⟨Z497,(R u127 (R u95 Z1586 95) 127),(R (R Z3227 u125 125) u128 128),Z497⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2011,Z3784,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1119 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4061,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1432,Z2932,(R u65 Z226 65)⟩,⟨Z588,(R u98 Z1736 98),Z3464,Z588⟩,⟨(R u82 Z906 82),(R u109 Z2109 109),Z3860,(R u82 Z906 82)⟩,⟨Z1191,(R (R Z2615 u55 55) u59 59),(R (R Z4139 u48 48) u112 112),Z1191⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1474 95),Z3001,(R Z296 u66 66)⟩,⟨Z618,(R u98 Z1827 98),Z3560,Z618⟩,⟨Z970,(R (R Z2193 u47 47) u59 59),Z3917,Z970⟩,⟨Z1235,Z2679,Z1235,Z1235⟩⟩,⟨⟨Z404,Z1529,(R (R Z3120 u123 123) u128 128),Z404⟩,⟨Z677,Z1905,Z3680,Z677⟩,⟨Z1057,Z2253,Z3956,Z1057⟩,⟨(R u18 Z1306 18),(R (R Z2747 u119 119) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),Z2753,(R u65 Z28 65)⟩,⟨(R u65 Z434 65),Z1536,(R u63 (R u61 Z3128 61) 63),(R u65 Z434 65)⟩,⟨Z718,(R u98 Z1938 98),Z3706,Z718⟩,⟨(R Z1072 u81 81),Z2269,Z4034,(R Z1072 u81 81)⟩⟩,⟨⟨Z176,Z1395,(R (R Z2883 u55 55) u64 64),Z176⟩,⟨(R u15 Z519 15),(R u95 (R Z1600 u79 79) 95),Z3325,(R u15 Z519 15)⟩,⟨(R u15 Z783 15),(R (R Z2058 u103 103) u112 112),Z3794,(R u15 Z783 15)⟩,⟨Z1135,(R u109 Z2365 109),Z4073,Z1135⟩⟩,⟨⟨(R u65 Z238 65),Z1439,(R (R Z2959 u123 123) u125 125),(R u65 Z238 65)⟩,⟨Z604,Z1780,Z3493,Z604⟩,⟨Z922,(R u98 Z2148 98),Z3868,Z922⟩,⟨Z1212,Z2624,Z4157,Z1212⟩⟩,⟨⟨(R u39 Z310 39),Z1481,(R Z3015 u114 114),(R u39 Z310 39)⟩,⟨(R u15 Z632 15),(R u98 Z1838 98),Z3579,(R u15 Z632 15)⟩,⟨(R u82 Z998 82),(R Z2218 u111 111),(R (R Z3931 u48 48) u112 112),(R u82 Z998 82)⟩,⟨Z1267,Z2691,Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1332 82),Z2783,(R u65 Z115 65)⟩,⟨(R u65 Z447 65),Z1541,(R u61 (R Z3149 u45 45) 61),(R u65 Z447 65)⟩,⟨Z723,(R u98 Z1948 98),Z3722,Z723⟩,⟨(R u18 Z1087 18),(R u109 Z2307 109),Z4044,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1404,(R (R Z2907 u119 119) u128 128),(R Z190 u66 66)⟩,⟨(R u15 Z531 15),(R (R Z1630 u31 31) u64 64),Z3335,(R u15 Z531 15)⟩,⟨Z814,(R u109 Z2091 109),Z3826,Z814⟩,⟨(R (R Z1155 u31 31) u55 55),Z2488,Z4078,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z276,Z1447,Z2965,Z276⟩,⟨Z611,(R (R Z1794 u97 97) u103 103),Z3517,Z611⟩,⟨Z952,(R u98 Z2157 98),Z3900,Z952⟩,⟨Z1223,(R (R Z2645 u119 119) u123 123),Z4161,Z1223⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1498 u125 125),(R (R Z3093 u59 59) u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨Z652,Z1850,Z3616,Z652⟩,⟨(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),Z3938,(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R Z2696 u114 114),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1364 u31 31) u59 59),Z2793,(R u65 Z127 65)⟩,⟨Z455,Z1547,(R (R Z3224 u125 125) u128 128),Z455⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3763,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4049,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1428,Z2912,(R u1 Z211 1)⟩,⟨(R Z559 u79 79),(R Z1658 u128 128),Z3449,(R Z559 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u109 Z2102 109),Z3847,(R (R Z826 u79 79) u112 112)⟩,⟨Z1184,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4136 u48 48) u112 112),Z1184⟩⟩,⟨⟨Z288,(R u61 Z1465 61),Z2995,Z288⟩,⟨Z615,(R u34 Z1811 34),Z3542,Z615⟩,⟨(R Z964 u81 81),Z2170,(R (R Z3909 u48 48) u112 112),(R Z964 u81 81)⟩,⟨Z1227,(R Z2670 u50 50),Z1227,Z1227⟩⟩,⟨⟨Z400,Z1514,Z3112,Z400⟩,⟨(R u109 Z664 109),(R u109 Z1887 109),Z3620,(R u109 Z664 109)⟩,⟨Z1023,Z2233,Z3946,Z1023⟩,⟨(R u18 Z1293 18),Z2732,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z139,(R u95 Z1372 95),(R Z2804 u114 114),Z139⟩,⟨Z498,(R u127 (R u95 Z1588 95) 127),(R Z3228 u125 125),Z498⟩,⟨Z777,(R u39 Z2014 39),Z3787,Z777⟩,⟨(R u82 Z1120 82),(R u109 Z2361 109),Z4063,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1433,Z2946,(R u65 Z227 65)⟩,⟨Z593,(R u98 Z1739 98),Z3465,Z593⟩,⟨(R u82 Z907 82),(R Z2114 u97 97),Z3861,(R u82 Z907 82)⟩,⟨Z1192,(R (R Z2616 u55 55) u59 59),(R (R Z4140 u48 48) u112 112),Z1192⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1475 95),Z3003,(R Z298 u66 66)⟩,⟨(R u15 Z619 15),(R u98 Z1828 98),Z3572,(R u15 Z619 15)⟩,⟨(R u18 Z972 18),(R (R Z2195 u47 47) u59 59),Z3923,(R u18 Z972 18)⟩,⟨Z1239,Z2680,Z1239,Z1239⟩⟩,⟨⟨Z405,Z1532,(R (R Z3122 u123 123) u128 128),Z405⟩,⟨Z702,(R u34 Z1906 34),Z3683,Z702⟩,⟨Z1058,Z2257,Z3959,Z1058⟩,⟨(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
