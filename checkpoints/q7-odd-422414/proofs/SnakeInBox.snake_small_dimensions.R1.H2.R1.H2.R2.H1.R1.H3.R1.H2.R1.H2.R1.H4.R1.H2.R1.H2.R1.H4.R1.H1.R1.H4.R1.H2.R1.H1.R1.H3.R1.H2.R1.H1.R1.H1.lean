import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (lf 8486322024707295297670) (lf 6510223439) (lf 136905641074869)) (node (node (lf 43432789794823) (lf 13826023502) (lf 43432789794823) (lf 43432789794823)) (lf 12685090997) (lf 118761685926086) (lf 3227941)) (node (node (lf 47830836371463) (lf 128658296356966) (lf 47830836371463) (lf 47830836371463)) (lf 139100905971869) (lf 123709890978005) (lf 3318163)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 128108608643239) (lf 16644178040))) (node (node (node (lf 2617368583) (lf 16241279011) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 7674566190327676371080) (lf 16643981379) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107957927) (lf 66526963769417) (lf 3424567)) (node (lf 1253401) (lf 614467) (lf 6510338139) (lf 3285391)) (node (lf 2214846489) (lf 58829979607051) (lf 1117020815994978472) (lf 15369175064))) (node (node (node (lf 110511187370119) (lf 15704899690) (lf 110511187370119) (lf 110511187370119)) (lf 63225610018867) (lf 8929206034056095482002) (lf 16980549821)) (node (node (lf 12013707411) (lf 14362124374) (lf 12013707411) (lf 12013707411)) (lf 11511308765289750364184) (lf 136903762026649) (lf 3260741)) (node (lf 17044376608787) (lf 1876173) (lf 12986944728738332016672) (lf 3424633)) (node (lf 417827) (lf 7315628109) (lf 7315742797) (lf 119857237147676))) (node (node (node (lf 10403045515) (lf 136351656640566) (lf 10403045515) (lf 10403045515)) (lf 133602945163411) (lf 16443482325) (lf 3383707)) (node (node (lf 117108525703317) (lf 15369764960) (lf 117108525703317) (lf 117108525703317)) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 3342675)) (node (lf 102814874558603) (lf 127008023060679) (lf 8929260084949279064226) (lf 1179683)) (node (lf 1026919682631073954) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 13825064990)))) (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 114912858316945) (lf 2039929)) (node (node (lf 96216999387271) (lf 14631329882) (lf 96216999387271) (lf 96216999387271)) (lf 16443220149) (lf 118761685827734) (lf 3162407)) (node (node (lf 100615582834835) (lf 133056611369066) (lf 100615582834835) (lf 100615582834835)) (lf 516155) (lf 121510733455517) (lf 3260771)) (node (lf 18144022454287) (lf 14564335817) (lf 1044962122311188646) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 2064547) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 102157552558725185994768402) (lf 2072819)) (node (node (lf 936836693155217544) (lf 117661569302606) (lf 936836693155217544) (lf 936836693155217544)) (lf 101167352135846) (lf 103972048106303450790821912) (lf 3277113)) (node (lf 119307280507029) (lf 1663171) (lf 6376087639) (lf 3359091)) (node (lf 53328528777241) (lf 129206509478091) (lf 59930564976683) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 102266795671606) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225878470707) (lf 7852433491) (lf 3162371)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 136901614297257) (lf 136903761928345) (lf 3211591)) (node (lf 50031738724379) (lf 47834058006599) (lf 123709823844560) (lf 3219847)) (node (lf 1466531) (lf 14832771277) (lf 1135037413527748780) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 113262180548666) (lf 13624369291) (lf 13624369291)) (lf 3825639475) (lf 48934106587207) (lf 3211543)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685107371) (lf 14698569931) (lf 3490135)) (node (lf 120409073868939) (lf 127007486173319) (lf 893029) (lf 12483428410)) (node (lf 1324114368157466630) (lf 114912858267791) (lf 2007157) (lf 827422)))) (node (node (node (node (lf 1335435) (lf 14631067738) (lf 1335435) (lf 1335435)) (lf 1342130965958639626) (lf 123709085556881) (lf 1693419988130267192)) (node (node (lf 113811198697607) (lf 1876035) (lf 113811198697607) (lf 113811198697607)) (lf 31339772796967) (lf 66526426882133) (lf 3244331)) (node (node (lf 118209782161559) (lf 16913416306) (lf 118209782161559) (lf 118209782161559)) (lf 4228309023) (lf 139103322218701) (lf 3424615)) (node (lf 86441664369572614550798358) (lf 8560262142083443769480) (lf 8121032807) (lf 102264782405656))) (node (node (node (lf 11208351879) (lf 1597614) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 118211795902611) (lf 1990891)) (node (node (lf 1812127763) (lf 15369617486) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 123709622509769) (lf 3277117)) (node (lf 119309428007061) (lf 11953940565911115726914) (lf 6376054815) (lf 3506547)) (node (lf 123705863938201) (lf 129206509461643) (lf 1630362445917274154) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (lf 92487031301390908245950482) (lf 6241820693) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 14630559834) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 833265998702641304) (lf 1794139) (lf 3359055)) (node (lf 50029859659787) (lf 47834057990151) (lf 123709555343520) (lf 3408255)) (node (lf 1417379) (lf 15906480269) (lf 860241) (lf 16912711708))) (node (node (node (lf 112709673787531) (lf 12483076154) (lf 112709673787531) (lf 112709673787531)) (lf 7852204085) (lf 12617996333166656897094) (lf 3522845)) (node (node (lf 17044108140551) (lf 15704342629) (lf 17044108140551) (lf 17044108140551)) (lf 1548349) (lf 53332555817045) (lf 3359067)) (node (lf 981886983751221386) (lf 8486466154191170060422) (lf 1941733) (lf 14362476630)) (node (lf 100616656707719) (lf 114363102478478) (lf 13724904574675183108148) (lf 16241279006)))) (node (node (node (node (lf 873787397950750854) (lf 15435874339) (lf 873787397950750854) (lf 873787397950750854)) (lf 102815948431499) (lf 1728595) (lf 136905641238713)) (node (node (lf 114909770817679) (lf 15704342595) (lf 114909770817679) (lf 114909770817679)) (lf 11437260579666835947558) (lf 66526426882121) (lf 3309875)) (node (lf 963853893275631750) (lf 466977) (lf 139103053652125) (lf 3359083)) (node (lf 1318945) (lf 58829979623499) (lf 13282196222757368004680) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 15033811040) (lf 13356032135) (lf 13356032135)) (lf 11745411214) (lf 8929206034056162730178) (lf 1925307)) (node (node (lf 5570256915) (lf 136353267253326) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 119311441666201) (lf 3547567)) (node (lf 7969822190145161576596) (lf 1679561) (lf 53332555800609) (lf 3309941)) (node (lf 123156108116120) (lf 5436448843) (lf 129207851638955) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 15369420854) (lf 9597722763) (lf 9597722763)) (lf 133602945179827) (lf 14295916693) (lf 3449251)) (node (node (lf 117108257235091) (lf 133055537627226) (lf 117108257235091) (lf 117108257235091)) (lf 33539064487979) (lf 50033349713947) (lf 3539279)) (node (lf 85231410240267290920763402) (lf 98531217785703672605851654) (lf 106993846205060452603936802) (lf 3539327)) (node (lf 1876137) (lf 44535523106831) (lf 63228563054643) (lf 12214255646))) (node (node (node (lf 112711552966797) (lf 133053390143546) (lf 112711552966797) (lf 112711552966797)) (lf 12416622771) (lf 119311441748167) (lf 3490079)) (node (node (lf 30238650327059) (lf 16643981413) (lf 30238650327059) (lf 30238650327059)) (lf 1423171021246464028) (lf 53332555767837) (lf 3539291)) (node (lf 121506572181645) (lf 7047028807) (lf 1612345848116297798) (lf 1876112)) (node (lf 127005338427527) (lf 53331750412365) (lf 136905641320629) (lf 1425571))))) (node (node (node (node (node (lf 548875) (lf 1335363) (lf 548875) (lf 548875)) (lf 12416524455) (lf 6510223437) (lf 139104664330421)) (node (node (lf 1216014781350232070) (lf 14362001475) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 12416622741) (lf 972895731106496662) (lf 3260709)) (node (node (lf 47832447049751) (lf 133056342933606) (lf 47832447049751) (lf 47832447049751)) (lf 139100905906333) (lf 123709890977997) (lf 3375457)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 128108608413863) (lf 2064528))) (node (node (node (lf 4764852231) (lf 16643981347) (lf 4764852231) (lf 4764852231)) (lf 8633913990596238000266) (lf 50033618214931) (lf 136905573990584)) (node (node (lf 936828446616682632) (lf 16644595832) (lf 936828446616682632) (lf 936828446616682632)) (lf 101717107957911) (lf 53332287234073) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 680003) (lf 6510338135) (lf 3375473)) (node (lf 53328528793625) (lf 99740291179273090748661770) (lf 1925227) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 16241770610) (lf 92919001391241) (lf 92919001391241)) (lf 32439150206995) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 14161191059) (lf 15369683030) (lf 14161191059) (lf 14161191059)) (lf 101717107974297) (lf 136904298930377) (lf 3293509)) (node (lf 17044376608779) (lf 1876181) (lf 123709890961617) (lf 3449251)) (node (lf 811043) (lf 14027432139) (lf 1639370194860933196) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 16912924726) (lf 11476787339) (lf 11476787339)) (lf 8929043885775664726162) (lf 16443416725) (lf 3162383)) (node (node (lf 117110136316053) (lf 126458870415456) (lf 117110136316053) (lf 117110136316053)) (lf 11584834534455804051482) (lf 121510733439179) (lf 3359063)) (node (lf 120407060603019) (lf 118210990497927) (lf 8929278099347788546210) (lf 1335440)) (node (lf 1368103) (lf 12322848423038629232654) (lf 134706483585203) (lf 14362001438)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 123709085573321) (lf 66528306077785)) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 16443154581) (lf 118211594469526) (lf 3211559)) (node (node (lf 118207768879251) (lf 136355146301546) (lf 118207768879251) (lf 118207768879251)) (lf 516151) (lf 121510733389981) (lf 3309923)) (node (lf 18144022421519) (lf 15638077641) (lf 127558852591782) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 12215238710) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 102158438002440724053245970) (lf 2072811)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (lf 101167352135830) (lf 123709622509781) (lf 3359035)) (node (lf 101715631349911) (lf 1728707) (lf 6376087631) (lf 3391859)) (node (lf 6509830173) (lf 113813212455051) (lf 58830516477995) (lf 16912678936))) (node (node (node (lf 900812294652502150) (lf 12214362166) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225610002451) (lf 6241853525) (lf 3187075)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 136901614297241) (lf 9150593986187843240136) (lf 3342663)) (node (lf 32437673615379) (lf 56630151028807) (lf 1013430876934635680) (lf 3416479)) (node (lf 1859747) (lf 14027432077) (lf 7315726417) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 117660227125306) (lf 13624500363) (lf 13624500363)) (lf 4094074931) (lf 48934106587159) (lf 3375385)) (node (node (lf 954862087519273109) (lf 16913268832) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550824107) (lf 14698504347) (lf 3539287)) (node (lf 981870491076804746) (lf 127008023044231) (lf 958565) (lf 1179715)) (node (lf 100617059377319) (lf 113813078204559) (lf 66528306159701) (lf 1875998)))) (node (node (node (node (lf 1597579) (lf 15033172003) (lf 1597579) (lf 1597579)) (lf 102816082665643) (lf 123709085524113) (lf 1693419988130136120)) (node (node (lf 783705509597364358) (lf 1876163) (lf 783705509597364358) (lf 783705509597364358)) (lf 31339772796951) (lf 53332287348809) (lf 3309867)) (node (node (lf 118209782145171) (lf 16913465464) (lf 118209782145171) (lf 118209782145171)) (lf 499769) (lf 123709890863261) (lf 3457383)) (node (lf 86441664369572614550798350) (lf 1663051) (lf 7047274569) (lf 10201096216))) (node (node (node (lf 13355835527) (lf 13825851470) (lf 13355835527) (lf 13355835527)) (lf 11745444006) (lf 133605361377491) (lf 1990875)) (node (node (lf 3422740499) (lf 126457662455886) (lf 3422740499) (lf 3422740499)) (lf 3825655861) (lf 136904298930391) (lf 3350935)) (node (lf 101715631349897) (lf 1646787) (lf 6375989279) (lf 3539315)) (node (lf 123705863938193) (lf 8634058123378647646346) (lf 1630361895557480490) (lf 11678220316))) (node (node (node (lf 5033287691) (lf 119858981978166) (lf 5033287691) (lf 5033287691)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3293443)) (node (node (lf 46732801122323) (lf 15369715802) (lf 46732801122323) (lf 46732801122323)) (lf 1116994424628740264) (lf 51133398278219) (lf 3408207)) (node (lf 50031738740763) (lf 56630151012359) (lf 1013430876934635680) (lf 3441023)) (node (lf 1482915) (lf 8707854109071898132620) (lf 202317388120144) (lf 286750))) (node (node (node (lf 112710479093899) (lf 15369453626) (lf 112710479093899) (lf 112710479093899)) (lf 4094074901) (lf 12617996333166656897046) (lf 3359007)) (node (node (lf 30238650343447) (lf 15705350250) (lf 30238650343447) (lf 30238650343447)) (lf 4094124085) (lf 53332555817037) (lf 3391835)) (node (lf 1286173) (lf 1646665) (lf 2007269) (lf 14630912090)) (node (lf 127005875314855) (lf 114363102445710) (lf 13724918087123332661300) (lf 16643981342)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 50033618231379) (lf 136905641107641)) (node (node (lf 114908697043081) (lf 15705071722) (lf 114908697043081) (lf 114908697043081)) (lf 11437260579666835947542) (lf 66526426882073) (lf 3326259)) (node (lf 963870386017198226) (lf 1441185969646010400) (lf 9298167940976811344076) (lf 3391851)) (node (lf 18144022470681) (lf 58829979639883) (lf 136904835915977) (lf 119856968712216))) (node (node (node (lf 7305658333200028598407) (lf 1425509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218677297294) (lf 8043744303020015894674) (lf 1794235)) (node (node (lf 5570453523) (lf 16913121358) (lf 5570453523) (lf 5570453523)) (lf 3825639449) (lf 136903762043033) (lf 3178821)) (node (lf 7969822186296669536392) (lf 1745097) (lf 12986944728738600517712) (lf 3342709)) (node (lf 123156108083344) (lf 6241755211) (lf 15772246187) (lf 13087506460))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (lf 102816485367955) (lf 14832836821) (lf 3482023)) (node (node (lf 99516339626131) (lf 136354072559706) (lf 99516339626131) (lf 99516339626131)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3162451)) (node (lf 85232590957988797898440714) (lf 98531217821732469624815622) (lf 106994141352965631956762658) (lf 10201727000)) (node (lf 1482925) (lf 43435743043599) (lf 1666395641519816786) (lf 12482723870))) (node (node (node (lf 918828891648401546) (lf 136351925076026) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058227) (lf 119311441748119) (lf 3522847)) (node (node (lf 47830836371475) (lf 16644874360) (lf 47830836371475) (lf 47830836371475)) (lf 103916399665309) (lf 53332555702301) (lf 3178845)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 1612345848116297766) (lf 15436218470)) (node (lf 6715398561535624495238) (lf 5436465229) (lf 134706483601589) (lf 12214255651))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597603) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 6510223433) (lf 9298262528114529304756)) (node (node (lf 96216999387275) (lf 14362894422) (lf 96216999387275) (lf 96216999387275)) (lf 16443187381) (lf 118761685926038) (lf 3309861)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 1135011022429913260) (lf 139103322218715) (lf 3490145)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 127558852821190) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 63227757748243) (lf 1121530463204868280)) (node (node (lf 936836693155233932) (lf 2064451) (lf 936836693155233932) (lf 936836693155233932)) (lf 101717107859607) (lf 66526963769369) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 811075) (lf 6510338127) (lf 3457393)) (node (lf 6509830175) (lf 99740291233316286277107722) (lf 59930565173323) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 16644423800) (lf 110511187435657) (lf 110511187435657)) (lf 63225878454323) (lf 5973385299) (lf 778303)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 136901614297269) (lf 123709622395033) (lf 3342661)) (node (lf 32437673631771) (lf 1026937276964864194) (lf 123709890896033) (lf 3539321)) (node (lf 1368227) (lf 14832738507) (lf 139104127393965) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (lf 8929061900174174208146) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 117110136348821) (lf 128657893703776) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455803985946) (lf 14832853203) (lf 3408215)) (node (lf 120409073885339) (lf 127008023109831) (lf 827491) (lf 1425552)) (node (lf 56628540137479) (lf 114912858300615) (lf 16309182643) (lf 14630469662)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 58827831861259) (lf 114912858284177) (lf 66528305946681)) (node (node (lf 113811198713999) (lf 15033983072) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 1777753) (lf 3309863)) (node (node (lf 100615582834823) (lf 16913350762) (lf 100615582834823) (lf 100615582834823)) (lf 516127) (lf 139103322218709) (lf 3342691)) (node (lf 17044242358287) (lf 14027399305) (lf 127008761233574) (lf 11678187544))) (node (node (node (lf 13355786375) (lf 12483674170) (lf 13355786375) (lf 13355786375)) (lf 1062952877763674252) (lf 120410953392339) (lf 2072795)) (node (node (lf 1812111379) (lf 123159127523406) (lf 1812111379) (lf 1812111379)) (lf 101167352037526) (lf 136903762043093) (lf 3391803)) (node (lf 119307817394327) (lf 1859779) (lf 6376087583) (lf 3424627)) (node (lf 6509830169) (lf 129207314800843) (lf 1630362445917470794) (lf 10469228572))) (node (node (node (lf 1138699) (lf 13087719478) (lf 1138699) (lf 1138699)) (lf 63225878437907) (lf 7852466261) (lf 3195139)) (node (node (lf 14161240211) (lf 16913186902) (lf 14161240211) (lf 14161240211)) (lf 136901614280857) (lf 8265118743802991411352) (lf 3162443)) (node (lf 50029859659795) (lf 56630687899719) (lf 123709823844512) (lf 3359103)) (node (lf 160535408967714) (lf 15906611405) (lf 893033) (lf 133051376877596))) (node (node (node (lf 7453250302387237781643) (lf 119859250413626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3557187605) (lf 48934106488855) (lf 3490073)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 12550758555) (lf 990912328639266970) (lf 3211609)) (node (lf 981886983818403986) (lf 7896134315035445444742) (lf 1876195) (lf 1597584)) (node (lf 96218610196615) (lf 114363102478534) (lf 66528306159669) (lf 15435874334)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 96218878664843) (lf 941365585509941392) (lf 1693419987324829752)) (node (node (lf 927820697673220230) (lf 15435874371) (lf 927820697673220230) (lf 927820697673220230)) (lf 31339772698647) (lf 66526963769431) (lf 3162419)) (node (lf 118209782145159) (lf 4094107681) (lf 139103322218653) (lf 3309929)) (node (lf 86441664369572614550765582) (lf 50033081294923) (lf 66527500755017) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 14362722390) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 120410953375891) (lf 1990843)) (node (node (lf 5570224147) (lf 128656685744206) (lf 5570224147) (lf 5570224147)) (lf 3825655833) (lf 123709622509721) (lf 3375425)) (node (lf 6789122479188201341064) (lf 1679555) (lf 1843297) (lf 3228021)) (node (lf 123705863905425) (lf 8634058124478159274122) (lf 130307900137643) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 102816619602099) (lf 14832804051) (lf 3326211)) (node (node (lf 86321931657363) (lf 126458467762266) (lf 86321931657363) (lf 86321931657363)) (lf 1116994424494424216) (lf 51133398278171) (lf 3457359)) (node (lf 50031738707987) (lf 56630687883271) (lf 1859683) (lf 3473791)) (node (lf 1417385) (lf 1695823) (lf 1990771) (lf 1335326))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 7852236853) (lf 12617996333166656798742) (lf 3408159)) (node (node (lf 47830836387863) (lf 16241279077) (lf 47830836387863) (lf 47830836387863)) (lf 4094124061) (lf 53332555816989) (lf 3440987)) (node (lf 51129505521691) (lf 5436416071) (lf 1892455) (lf 15033565280)) (node (lf 100617059360903) (lf 113813011087502) (lf 139104933028083) (lf 2064414)))) (node (node (node (node (lf 1006706695) (lf 15704342563) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 63227757764691) (lf 136904835801273)) (node (node (lf 114909770817673) (lf 16241279043) (lf 114909770817673) (lf 114909770817673)) (lf 11437260579666835849238) (lf 66526963769429) (lf 3391797)) (node (lf 963870386017198214) (lf 1597507) (lf 9298154428528259072156) (lf 3457387)) (node (lf 2214846493) (lf 50033081278475) (lf 136904835915945) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 1876142) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 8929188018558074372242) (lf 1135040162709586106)) (node (node (lf 10134659219) (lf 119861129461846) (lf 10134659219) (lf 10134659219)) (lf 8120639541) (lf 136904298930389) (lf 3195205)) (node (lf 7969822190145161576584) (lf 1876169) (lf 12986944728738600517664) (lf 3252619)) (node (lf 319523) (lf 6241787981) (lf 1062978719843958954) (lf 113260167282716))) (node (node (node (lf 11476770955) (lf 128655075131446) (lf 11476770955) (lf 11476770955)) (lf 102816619585683) (lf 16443449557) (lf 3514795)) (node (node (lf 117110136283283) (lf 16913219674) (lf 117110136283283) (lf 117110136283283)) (lf 33539064422427) (lf 12765570287955625000986) (lf 3277139)) (node (lf 102814874558611) (lf 118211393167559) (lf 106994141370980030466244642) (lf 10470162460)) (node (lf 1876141) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 548894))) (node (node (node (lf 1171471) (lf 16912957498) (lf 1171471) (lf 1171471)) (lf 12148170901) (lf 119311441649815) (lf 3178789)) (node (node (lf 47832446984211) (lf 2064485) (lf 47832446984211) (lf 47832446984211)) (lf 103916399599773) (lf 12839352759550854397980) (lf 3244381)) (node (lf 8117288054694580748428) (lf 5436416009) (lf 1612345848116068390) (lf 15704653930)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 139104933028053) (lf 12215148598))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 123709085573325) (lf 9298276040562678857908)) (node (node (lf 113809185431691) (lf 14630469699) (lf 113809185431691) (lf 113809185431691)) (lf 12685058197) (lf 972895731106496662) (lf 3326245)) (node (node (lf 84023517546404981246148614) (lf 16913317990) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1135011022027194524) (lf 123709890977949) (lf 3514795)) (node (lf 18144022454295) (lf 13490512009) (lf 127558852821158) (lf 10200793112))) (node (node (node (lf 4764917767) (lf 2064419) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 63228026183699) (lf 136904768684216)) (node (node (lf 936836693155233928) (lf 2064579) (lf 936836693155233928) (lf 936836693155233928)) (lf 100617327796375) (lf 103971162662587912732344344) (lf 3522871)) (node (lf 84122774184073) (lf 1630403) (lf 6510338079) (lf 3482023)) (node (lf 2214830105) (lf 120410416455883) (lf 59930565173291) (lf 133051108442136))) (node (node (node (lf 756688309946753158) (lf 2064558) (lf 756688309946753158) (lf 756688309946753158)) (lf 32439284424723) (lf 6241820755) (lf 25636356158)) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (lf 101717107875993) (lf 136904298930329) (lf 3162439)) (node (lf 50029859676187) (lf 1630279) (lf 123709622460577) (lf 3187075)) (node (lf 1400995) (lf 15906480331) (lf 1067481769849749676) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 1761367) (lf 3162391)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 11584834533905444192282) (lf 14832853195) (lf 3424599)) (node (lf 120409073868947) (lf 118211393151111) (lf 860261) (lf 12214992950)) (node (lf 1324087979878400006) (lf 114912858300559) (lf 1099011914909499570) (lf 15033171998)))) (node (node (node (node (lf 1204363) (lf 14630469667) (lf 1204363) (lf 1204363)) (lf 1342104577679573002) (lf 123709085573265) (lf 1693419988130267224)) (node (node (lf 113811198697611) (lf 827459) (lf 113811198697611) (lf 113811198697611)) (lf 1499191) (lf 53332287348821) (lf 3162411)) (node (node (lf 118207768879239) (lf 136355683172466) (lf 118207768879239) (lf 118207768879239)) (lf 4228341791) (lf 123709890928797) (lf 3359079)) (node (lf 86440483642843358226989070) (lf 15638143177) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 1425475) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 133605092925651) (lf 2072763)) (node (node (lf 3422724115) (lf 13825253454) (lf 3422724115) (lf 3422724115)) (lf 100617260679318) (lf 119311441764505) (lf 3522875)) (node (lf 119307280507017) (lf 630857) (lf 6376054863) (lf 3473779)) (node (lf 88521223381137) (lf 120410416439435) (lf 1630362445917470762) (lf 10469269532))) (node (node (node (lf 1812062219) (lf 113261912113206) (lf 1812062219) (lf 1812062219)) (lf 92484965266054652776169490) (lf 7852499029) (lf 3227907)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 136901614182553) (lf 9150562459341049888920) (lf 3342667)) (node (lf 32437673615371) (lf 56630687948871) (lf 123709823778976) (lf 3383707)) (node (lf 1384611) (lf 14832738445) (lf 893009) (lf 136349911810076))) (node (node (node (lf 86321394720907) (lf 123157785346106) (lf 86321394720907) (lf 86321394720907)) (lf 7852171315) (lf 47834326425623) (lf 3244315)) (node (node (lf 17044108140563) (lf 15436914790) (lf 17044108140563) (lf 17044108140563)) (lf 846779546229620890) (lf 1810525) (lf 3342681)) (node (lf 981886983818403978) (lf 8486430125394151096454) (lf 1908965) (lf 13825605710)) (node (lf 127005338443943) (lf 936862535504150670) (lf 66528305913909) (lf 15704342558)))) (node (node (node (node (lf 1597587) (lf 1876003) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1008921229187940496) (lf 136905641238745)) (node (node (lf 88520417992841) (lf 15436636262) (lf 88520417992841) (lf 88520417992841)) (lf 30239992635415) (lf 53332287348761) (lf 3277107)) (node (lf 819738705199775878) (lf 499745) (lf 139103053717661) (lf 3342697)) (node (lf 86441664369572064459407374) (lf 58829174317131) (lf 8121032777) (lf 113259898847256))) (node (node (node (lf 13355901063) (lf 14631157850) (lf 13355901063) (lf 13355901063)) (lf 11745443982) (lf 133605092909203) (lf 1925339)) (node (node (lf 3422773267) (lf 133054732320846) (lf 3422773267) (lf 3422773267)) (lf 8120639543) (lf 136903762043081) (lf 3522881)) (node (lf 7969714099905612644488) (lf 1745091) (lf 53332555800657) (lf 3277173)) (node (lf 88521156264080) (lf 1679437) (lf 15772442827) (lf 102265050841116))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 100617462112403) (lf 16443416787) (lf 3350935)) (node (node (lf 99516071190675) (lf 128657491050586) (lf 99516071190675) (lf 99516071190675)) (lf 1531963) (lf 51133398212635) (lf 3490127)) (node (lf 50031738707979) (lf 98530627489893313900199942) (lf 63229100089443) (lf 3506559)) (node (lf 1482921) (lf 44535523139599) (lf 64329148424243) (lf 1425438))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (lf 93091568025198314593337364) (lf 12617996332616565440534) (lf 3440927)) (node (node (lf 47832447000599) (lf 16242221170) (lf 47832447000599) (lf 47832447000599)) (lf 4094074909) (lf 51133398294557) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 5973286983) (lf 57731273482279) (lf 1179749)) (node (lf 127005875364007) (lf 1712209) (lf 136905641320661) (lf 1425443)))) (node (node (node (node (lf 1543626759) (lf 15704809578) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 63228026200147) (lf 136905574121688)) (node (node (lf 720655664502898824) (lf 16241942642) (lf 720655664502898824) (lf 720655664502898824)) (lf 11437260579116744491030) (lf 53332287332377) (lf 3359031)) (node (lf 963870385950048390) (lf 581699) (lf 53332690034767) (lf 3244397)) (node (lf 53328528793629) (lf 58829174300683) (lf 1049465172316979368) (lf 10201374744))) (node (node (node (lf 92918464454791) (lf 15436464230) (lf 92918464454791) (lf 92918464454791)) (lf 32439284441139) (lf 8929206032956583854226) (lf 16980549853)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 8120639513) (lf 123709622493337) (lf 3227973)) (node (lf 1269787) (lf 1745101) (lf 12986944728738600452128) (lf 3375481)) (node (lf 352291) (lf 7315529805) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 133603213631667) (lf 14564368533) (lf 3547567)) (node (node (lf 99516339658901) (lf 15033213024) (lf 99516339658901) (lf 99516339658901)) (lf 32439015923739) (lf 12765570287955624935450) (lf 3293523)) (node (lf 120407060603027) (lf 127007486189767) (lf 8634112179769926238370) (lf 1179678)) (node (lf 1876149) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 1597470))) (node (node (node (lf 43432789794827) (lf 13825065027) (lf 43432789794827) (lf 43432789794827)) (lf 16443154611) (lf 118211661586583) (lf 3195173)) (node (node (lf 30238650327047) (lf 2064613) (lf 30238650327047) (lf 30238650327047)) (lf 139100906021021) (lf 12839366271999003951132) (lf 3342685)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 1612345298024710182) (lf 16241524850)) (node (lf 8486322021408760414342) (lf 5436465225) (lf 139104933028021) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf7248ac4330901 0x236c45c851f0802 0x14941ee451f91d2 0xc942bc49178802) (w 0x70c2bd4919863e 0xe241a2491b837a 0xfd41c083f0923b 0x24863a7870e923f)) (q (w 0x1ad4339c74f0ce5 0x23a2492c1911247 0x1e8a493c8e30b22 0x1d3c35a4929894a) (w 0x24b60a981909257 0x14840d2892f861a 0x24c646d87f310f6 0x234499c40907e1))) (q (q (w 0x1ade32f86b6926b 0x24a6482892911c5 0x21ba3a0c7430e81 0x12e41a2493782a6) (w 0x24404587649273 0x69429385409277 0x24fe2c8860e927b 0x250646a815310e9)) (q (w 0x1986330874d0c8d 0x1c0a4a1c74f0e7d 0x1d3c3a649458e9e 0x25263238703128f) (w 0x248439f494b8a82 0x1aae3a786aa929b 0x15fc4a7c65b0e25 0x251e4a3873e92a3)))) (q (q (q (w 0x1a7a4a9c93f0c8e 0xac415549439286 0x255e10285a092ab 0x24724acc02f07e5) (w 0x25761f9895b8786 0xd124afc74f0e45 0x19ea4b0c409081a 0x1cf438f49638cbe)) (q (w 0x170e19885c30d7e 0x191a38fc21d0475 0x197c3ac49658eae 0x24b233dc67b0c8e) (w 0x24b629181a50206 0x259e18d82f50f81 0xaba4b4c0ed0555 0x12224b5c57f03c6))) (q (q (w 0xc2c424496d821e 0x54c0c9496f8612 0xfd24b9c1a512e3 0x149c3f2495d92ba) (w 0x14b43f349758a42 0x1dd24bac975119e 0xc244164977834a 0x25ee20783f292f3)) (q (w 0x94433e87470d29 0xadc14c4695839a 0x25fe1d583ec92fb 0x1222303c2850c0d) (w 0x1c3a4c0c3810712 0x3cc0ca470f92be 0x1ad24afc3110346 0x7dc2c346ab8d56))))) (q (q (q (q (w 0x261625d86269307 0x261e442880d0031 0x1b524c4c7070e09 0x1c1c36b46d58e4e) (w 0x196632c86a08daf 0x62350c5290fc9 0x1bc24c5c15f02c6 0x263e381898d8e9e)) (q (w 0x21b2356c74b0d59 0x262e43388011316 0x204644488110031 0x262c0b2815d02c2) (w 0x20a445380189317 0x205444680189323 0x219c4008018902b 0xcc432b86c49003))) (q (q (w 0x102c1a249938d0e 0x1544288850d132b 0xd941f649978a9a 0x265628189949333) (w 0x153a4cdc7530c8d 0x12fc1a28511080e 0xd124cec997098a 0x24e24cfc5110a1a)) (q (w 0x26744554939895e 0x5b24d0c88911a6 0xd120b6c16f001e 0x14c4466416f880e) (w 0x14c445449a38fea 0x14bc3f149a58fc2 0x1a7a4d2c9a50a66 0x1974352469f8e9e)))) (q (q (q (w 0x1b9e3a186e6934f 0x1d3c37149a98cee 0x19de32c86768dc7 0x1ff642687fd0031) (w 0x21824d5c1f7055d 0x26b642a8851092a 0x19e24d7c6e30e05 0x12ec31146798cba)) (q (w 0x215415b88e89363 0x1974382853e9367 0x94c32886968cbb 0x20340f046518d06) (w 0x1aec19846979186 0x23fc41481e08e0b 0x73432b8686901b 0x1a1e18587d88caf))) (q (q (w 0x1212414c5f50c45 0x72415749b5886a 0x87411949b7838a 0xc9c195848a9373) (w 0x26f60fb82389377 0x1c0c368c74f0da1 0x27063a586f2937f 0x258c0c746e58dca)) (q (w 0x1f5c2988834831f 0x271619383709387 0x271e3f585311185 0xf14281816d00d9) (w 0x20cc29987d69393 0x1a8635087e29397 0x1a84298852d1179 0x1f7c29888848d43)))))) (q (q (q (q (q (w 0x273e0fb823a939b 0xfcc1f8837100d6 0x108446a49d1811e 0xbd43e849d39206) (w 0x21d417a87c893ab 0x1f3417a887893af 0x276e18687d693b3 0x2776193832d0b19)) (q (w 0x277e3f9852d11b5 0x624f0c5910af9 0x624f1c7f91062 0x624dbc9bb136e) (w 0x1fba404c8811012 0x279e3f889e58aae 0x233a4f4c55711c9 0x8da4f5c7c3028e))) (q (q (w 0x12124f6c08f0436 0x27c625789ef8862 0x1f220fec1c503f9 0x27ce43a87ed028a) (w 0x6523abc7070ead 0x15cc310467b8cf6 0xd0c26549f58ade 0x97415544cb867a)) (q (w 0x196c39249f78212 0x20d424a88448e4b 0xcec19f841693f3 0x1c663a7871893f7) (w 0x1cb24fec36907e5 0x18c04f472d8e86 0x1d3c39449ff80ba 0x2806046875e8e53)))) (q (q (q (w 0x120a399c65f0e65 0xe42501c3270656 0x1cfc30a4a058412 0x28261098236940f) (w 0x282e18d86ab05c5 0x19f4506c7470c91 0x184a507c1cd000a 0x1d2c3954a118bd6)) (q (w 0x192c32480048e57 0x192e1c089c48c93 0x250e14e89430c29 0x192e1fa864b07e1) (w 0x284e15a82b70f51 0x22e232fc65f0d5d 0x15b42b046af856e 0x196c35145618396))) (q (q (w 0x1a8e1d683f48cb7 0x8ea50ac5910c29 0xadc4514a178416 0x286e12485e09433) (w 0x8da38ec7270e39 0x196c3894727844a 0x196e322857f0532 0x1c6a389c24905c5)) (q (w 0x1d1c36d471b8e96 0x1d1c36646db8d76 0x265628089948d9b 0xd1250ec54d0aa2) (w 0x122c242835d0956 0x12c41ae8488943f 0x288e3a187109443 0xd12512c36507e9))))) (q (q (q (q (w 0x116c1a24a278a06 0xf244c084851453 0x1a9c39985e09457 0x28b622e83448e67) (w 0x28be25584b10689 0xd12518c3670915 0x8f41574a338986 0x28de0ea82d4946b)) (q (w 0x253650a894d0af5 0x181251cc4550689 0x28ee30f8627050a 0x167a51ec501144d) (w 0x28fe30f86230412 0x5ba520c71d0b61 0x80c0fe416f8816 0x62521c2af0556))) (q (q (w 0x1aea3c5c7950f16 0x1aee1988005141a 0x8fe11f8247141d 0x91e24284550a99) (w 0x28ea0e7c1cf0031 0x1532506c61f0ae6 0x133c522c5510792 0x732523c339067e)) (q (w 0xe242a649939326 0x14a441b4a498a9e 0x15b42af4a4b906a 0x29361c1836c8abf) (w 0xfb24b6c93912d9 0x19440e64a4f875a 0x294611b87648ca3 0x294e29880f50321)))) (q (q (q (w 0x19d252ac2570555 0x251c30946758e96 0x252429e49478c8e 0x295e4e087509293) (w 0x1aea52cc64709b6 0x121252dc395073a 0x6cc20a4a5d8966 0xcfc19d85490a9a)) (q (w 0x16cc16f85e094bf 0xb41c3804a85bf 0x11d44d78540805b 0x19d633a86f2935f) (w 0x1bce0a984df125e 0x2986211841b0d75 0x298e26284bf0689 0x137a519c4bd1465))) (q (q (w 0x782532c39b028e 0x7e40f78019042a 0xc3c0a2819094cf 0x294015804a94d3) (w 0xd942454a6b8152 0x1a403083f094db 0x195435986ce94df 0x732538c0050746)) (q (w 0x269c37446858d0a 0x29ce0da8764934f 0xa6a53ac73f1429 0x16442bc4a778cee) (w 0x29ee185829a94f3 0x150253ec4010ba5 0x10042a04a7f87fa 0x191c3a6874f0e06))))))) (q (q (q (q (q (q (w 0x1d0c3888a788e9f 0x1d0e32387530e23 0x1ba23a9c1a30f19 0x11d43abc6470eae) (w 0x1d463a886469503 0x14fa541c1a50fad 0x1b141984a858802 0x2a1e04387648d8b)) (q (w 0x14ea544c40f0ec9 0x15e23a6c74d128a 0x1ba2387c5d30e1e 0xc4454046e98e0e) (w 0xfdc1ee49458206 0x2a2e32f87589503 0x1a9a546c64705ce 0xa6c3ac86a78d72))) (q (q (w 0xfdc2e94a8f8c8e 0x120401b84849523 0x2a560d689489527 0x2a5e1f8803307d9) (w 0x120254cc02f07e9 0xdc254dca9306de 0x28fa1b8c3ed152e 0x12cc2a44a9d8966)) (q (w 0x2a864c7853e953f 0x133a551c1030321 0x6d43c64aa594e6 0x1cfc30a8765057e) (w 0x2aa606482aa954f 0x16742c382030c4d 0x2ab60f985869557 0xdb235fc6bf0661)))) (q (q (q (w 0x2abe2c285870072 0x255e2c289570b19 0x42c3a9c7530fad 0x1fe641887f90032) (w 0x1d92558c2050b3d 0x10443b24ab38366 0x2ade0a984de956b 0x191a361c6c30661)) (q (w 0x1b6c198474d8e9a 0x1bde38386f68db7 0x1bc2545ca8b0c8d 0x40c14d46f19256) (w 0x1d0e3a1883e9257 0x20fa55cc07b0305 0x3842324abb92a6 0x2a2e54582e288cb))) (q (q (w 0x295e3238a5709b9 0x2af62a7845b0aa1 0x245a55fc34f07b9 0xfdc2a04ac1869e) (w 0x2b161b284809587 0x1522563cab50a9d 0xcb42b04ac99512 0x157e0e5855e8ac3)) (q (w 0x7ea132c1c904c9 0x71410041fb838a 0x10ee195843a8403 0x158a302c5730c09) (w 0xc9c1b645638396 0x98e0e4826286db 0x88a21fc32b087d 0xcac21c4223838e))))) (q (q (q (q (w 0x10f6195843c8873 0x7fa220c32b0881 0xc9c1b741ff838a 0x181e2b9860686df) (w 0x171a1d9c3290765 0xca41da45c78ae2 0x256e194895a876b 0x16822cfc56f0b3d)) (q (w 0x15c42e445a18ade 0x29361938a4c8b93 0x17c2108c1bf0421 0xc7c1ad45f18ad6) (w 0xe9619083a486b7 0x16621d1c3210745 0x15ac2f945998ace 0x94e0e082528be7))) (q (q (w 0x93a128c1c104a1 0x6f40f3424f8382 0x10a6191842883cf 0x83a215c3230855) (w 0x6f40f4420f837e 0xd6618f835883d3 0x156a1abc31f06ad 0x70c2ac455b8386)) (q (w 0x15760e1855c8ab3 0x27c24afc52712bd 0x14b449749f18216 0x25f6185897c925f) (w 0x25ca551c3111545 0x70434a49738a4e 0x24b6188892c8d2b 0x297a515c9bb1455)))) (q (q (q (w 0x71c5334a5f8a1e 0x29c61908a7094cf 0x27424e4c5131391 0x26ec50f49d18026) (w 0x148e29189ae943f 0x29824d7c32114b5 0x194c0024a5b8646 0x195632a80048ca7)) (q (w 0x12326c64d0009 0x19f40e640058c9e 0x19f633f81cc8c9f 0x73233fc6810399) (w 0x1a7413b41cd8d06 0x1a0635e833084ef 0x191a198c6c10661 0x1d5432346838eb2))) (q (q (w 0x9de3a582768c8f 0x19c2336c7070cd9 0x1d1c36346718d72 0x198e3a386628d3b) (w 0x1a22333c7470ccd 0x1d1c34746898e8e 0x19363a4864c8d1f 0x1a0233ec7490cf9)) (q (w 0x1cf439a46818e92 0x1639e80048d73 0x1afa33fc73d0cfd 0x1c8438446bd8e7a) (w 0x73639081cc8d7f 0x1b7a198c7210661 0x1c0432946c18e02 0x1b0e38086c28ca7)))))) (q (q (q (q (q (w 0x195234dc6b30d35 0x71400c46558d66 0x74e0e98018838b 0x620e5c1cb0031) (w 0x72400c41c7838e 0x7460e880188393 0x62359c8030031 0x206c00c46c78faa)) (q (w 0x1c063d880188dbf 0x62383c8250031 0x1d8c00c4709903e 0x2e00581e08033) (w 0x782008c01103c1 0x20140f04015802a 0x156e192855a83c3 0x15722acc3250ab1))) (q (q (w 0x15942ad455d864a 0x15662b285588ab7 0x157a2aec5650ab9 0x15b42b1455f865a) (w 0x72e19681ca8ac7 0x782359c31d0d65 0x1f7c36341e19126 0x1b7e44b86de8d8f)) (q (w 0x1c1a380c7bb0e01 0x226c38447079146 0x663b680188e13 0x25ca390c5311545) (w 0x14b43794735861e 0x1cf61e789c88de7 0x25123a3c00713a1 0x124436147498a62)))) (q (q (q (w 0xd1c1f6474b8932 0x11dc0c683e28eab 0x270437386d509c2 0x1d663a8899b0c8e) (w 0x211a3b1c39b157d 0x270436947b18c52 0x200e29687d68fab 0x2016008800b0391)) (q (w 0x29d240dcab30f65 0xbd418d481f8cc2 0x16562ca8992904b 0x224e00480c91485) (w 0x1a624a2c6610d69 0xe9c1b849738ca6 0x27460a387209393 0xfcc1f680650765))) (q (q (w 0x40407d865494c3 0xd2435d4aa3832a 0x27043a84abf86a2 0x2b36064843a9597) (w 0x1044567c1b30a9d 0xffc52d4ad18a26 0x292569c07f0102 0x2c4f14ad580ee)) (q (w 0x1f5a56bc011002a 0x8f44aa4ad982a6 0x2a9619f8aa495b7 0x122a56ec44f1325) (w 0x200c41b4adf886e 0x2b861b5848a9007 0x2b8e4b286790321 0x1f5a572c6b70635))))) (q (q (q (q (w 0xc6a573c4dd028e 0x14344234945928a 0x2ba6418883d068a 0x19400389c507e5) (w 0x26bc24c847095d7 0x64c07d810107b6 0x2594374867915c6 0x2bb63a889c109c2)) (q (w 0x255a577c1910fad 0xc40e24af186ca 0x2bd611e896895e7 0x2bde1a88349135d) (w 0x1c5257cc5e90bb5 0x3ec4d747158d86 0x2bf603289e295f7 0x20ca57fc2f51289))) (q (q (w 0x2bfa564c52b1592 0x211c317882d12f2 0x1e3415f881b0332 0x211a40dc54d14e6) (w 0x206c4224a738c56 0x18b4423481b95d2 0x1f5a581c8371603 0x1084582c47301ea)) (q (w 0x276c3ab4b07906a 0x12fc3c6848d160e 0x20f41a2881b0956 0x206e3d888431062) (w 0x2c0a583c2bf128d 0x12ac564481b9036 0x20f41a288371496 0x2c0440d8ae91062)))) (q (q (q (w 0x292e20a85489037 0xd62564c4211069 0x1212584c6550d96 0x2bfc3d94b0b8832) (w 0x15344ed819914be 0xac4317882d15d2 0x12f442385fd0c46 0x206c418883d068a)) (q (w 0x12f457485491512 0x206c418883d068a 0x152454489ca93b7 0x2ba440d84bd13b6) (w 0x206e41e8831068a 0x211a449c0cf1125 0x276e41e8831133e 0x1372544cab51035))) (q (q (w 0x1d4457689c109ee 0x2a242a444f7828e 0x2fc07349db93b6 0x122a05fc1850302) (w 0x144456340e78066 0x2b5a544c8471036 0x1b6c2154ab5907a 0x2b1e05886548db7)) (q (w 0xd6a52cc39b14b1 0xf7c48b835b8046 0x17b43424ad78802 0x1d36200874c95d3) (w 0x1b2a576c5570b59 0x109c02780230caa 0x137c48b83df15ae 0xd1257fc40109b6)))))))) (q (q (q (q (q (q (q (w 0x1f5a28bc5170a32 0x137c1ef853f0312 0x25944e086d71312 0x138228cc39b0ea2) (w 0x109c35d4b0d85be 0x17041068b0d083e 0x155c1a585d30b66 0x8c4ab883f0b22)) (q (w 0x100448b83df068e 0x1fdc417883b107a 0xd6a587c39b108a 0x1a041ef83dd0d92) (w 0xc6a588c4a10a6e 0x1c945874b13835a 0x1cb44e0871b0dae 0x266c3a889650c8e))) (q (q (w 0x210c4208563105a 0x211c314862b0c5e 0x134c5884b0f9062 0xaf42ed89470842) (w 0x1c2c34285590bda 0x174c2c885970d86 0x1cb44b286d70802 0x13cc32387251336)) (q (w 0x10642404b1589e2 0x20bc41d85c2962f 0xd1c58b4b1986e6 0x18ac4204b1b89b6) (w 0x100428c8b1d908e 0x1fdc58c8b148a33 0x2114587883b105e 0x2c5628c84f109e6)))) (q (q (q (w 0x83c32a84271619 0xd4c2ab85b300a2 0xe6c48b83df1622 0x1b5c3fb8495162a) (w 0x1c6c4cd872d0dee 0x1af434886c50ea2 0xdcc417883b09e6 0x21142008965161e)) (q (w 0x24fa588c51909e2 0x266c3a08ad715d2 0x13840278ac695af 0x8c56b842108e6) (w 0x2c541cd891707be 0x1b0c36286c91622 0x146427984f10d02 0x1ba437b8b0f06e6))) (q (q (w 0x20ec20089650dae 0x146642287f7105e 0x122424080c9087d 0x2b5e1b08584958f) (w 0x156c21586c10e15 0xf7c1ad83dc961f 0x11d400f83e286b7 0x9c42f8435186a2)) (q (w 0x1222588c60f0c2a 0x1ec44214b158222 0xeec1ee45198a32 0x7c32a4b19877a) (w 0x2c7e1f083dd00a6 0x2c8635e86fd09f9 0x10a228cc5191605 0x2ee2ee85db0176))))) (q (q (q (q (w 0xf841ee80530749 0x1fe40878752874b 0x1fe608a8ae08ea7 0x174c2e1c3c10b85) (w 0xd1c2444ae18b22 0xf041dd85ac9647 0x1c5e32b8716964b 0x2c9e2c683850b0d)) (q (w 0x3421b5c36b0911 0x104c3b24b2981aa 0xd1c2c24b2b8a92 0x2cbe1a78470965b) (w 0x2cc619d8381158d 0x2cce19d8361158d 0x177a59ac0ed1615 0x29245444b378832))) (q (q (w 0x1d444e08ae69513 0x2cc42a84ae78842 0x20dc57388350962 0x267c28a85050f66) (w 0x20f44188a8909de 0x210c28c8839108e 0x2b9e3618ae89513 0xafc2cb8a11128e)) (q (w 0x1fdc417883b154e 0x165e4cd87410cc2 0x146441c8aa51035 0x1e342468596954b) (w 0xedc4ed8aa5096a 0x210c28c88391036 0x1f5a2cbca89108a 0x108455987b309ee)))) (q (q (q (w 0x20ec41a8b01106e 0x210c28c88390fee 0x13de5448199108a 0x165c27b84b11655) (w 0x26ba27bc5191072 0x64420f842701e2 0x1e340a384dd09be 0x1fdc41d81b50fae)) (q (w 0x19e437b87650332 0xdcc3d9883712ca 0x13bc4cf85150a0a 0x20f44188a8909ee) (w 0x210c28c8839108e 0x146632b873a89ef 0x13de423862909ed 0x142e28585090689))) (q (q (w 0x165e33f86910421 0x2592544c24d0bbd 0x1c542cc465d8cba 0x161401c81fa8e2b) (w 0x9e41324aa58b0e 0x188a553c2af055a 0x2cae1588ae9891a 0x11da4adc45312b5)) (q (w 0xd1259cc42501f6 0x161259dc4b7095a 0x166c56b4b3d8b36 0xdae08a836a95af) (w 0x2cfe2c28383155d 0x132626484c10689 0x24725a0c4611475 0x1c5248ec45b0792)))))) (q (q (q (q (q (w 0x7ea5a1c5d306fe 0x162401a8203054a 0xb143104b458912 0x1f40514b478bfe) (w 0xcec1c58a3a9693 0x20432a86ce9697 0x2ce41f083a500fe 0x1a3c10743a5869e)) (q (w 0x1cb42ed468f8c9e 0x163c2c246cf9336 0x12041a38916969b 0xaba5a7c41909b2) (w 0xb143114b5184ba 0x2d56021813c96a7 0x2d5e19d833f1035 0x2a7a56ccad91059))) (q (q (w 0x18125acc3c3078a 0x19525adc59f03ae 0x1384362804f02aa 0x55601184210692) (w 0x2ad618083031569 0x2ad432185fd158d 0x18bc4168155106a 0x13bc27884f50f66)) (q (w 0x210c3fb882f1076 0x2bfa0aac34709a2 0x29643a6842106ee 0xf7c2df85c102aa) (w 0x167420089170ba6 0x13dc3fb882f0aea 0x163c42388390736 0x1bdc36b86610e46)))) (q (q (q (w 0x2c0c539884112ca 0x109c32a4aff9086 0x1b144168b0d041a 0x20ec27984f10c5e) (w 0x2c362d987f7105e 0x20d45868b1714b1 0xd1c1a783530696 0x2bfc41f85570af2)) (q (w 0x1bdc511872d0e36 0x210c4b2899b0ea2 0x2c0c53988410736 0x2bfe2c788471072) (w 0x2d3e26f8b4f09b5 0x245c2e983790e29 0x20bc41d85bf0802 0x162238ac5750c12))) (q (q (w 0xf7c1a381550406 0x189c38a8401122e 0x1e320aac4f109e6 0x92441582cb1626) (w 0x17a415885dd05b2 0x18bc416861f0c4e 0x55441f85570b66 0x1b5c37b872d0e36)) (q (w 0x266c3a886b50e46 0x158c421866112ca 0x29cc420839b1062 0x13dc42388391606) (w 0x2d3c41a415595fe 0x296436b86f70842 0x21041cd884312ca 0x55441c8b0314e6))))) (q (q (q (q (w 0xd3c563883482ab 0xfdc2a44589868e 0x166c4ed81548e2b 0x2cb41ee49db89ee) (w 0x108452c84ef0e2a 0x276c42189650dae 0x2104581839b02aa 0x1c564188a730ac6)) (q (w 0x267c1a38a81153d 0x1c5441a8b33168a 0x134441e89650dae 0x21041cd88310ac6) (w 0x189c4238b0314e6 0x1c5627b815513b6 0xf742bc85cb0b59 0x1d4436b8a230e36))) (q (q (w 0x155c2c489651336 0x5545ab8715107e 0x134453988410736 0x2bba0aac8431606) (w 0x1604156458981da 0x1c5612e89e28b03 0x16024c7c98f09bd 0x2ad432145818c3a)) (q (w 0x13bc27a85bf0f66 0x1c8c200874d0ba6 0x163c30b859d0cc2 0x211c0aa848d1606) (w 0xf5459f49db89ee 0x20c42b189db02aa 0x6b42a049db94e6 0x12ec3c68a818802)))) (q (q (q (w 0x1234330870313b6 0x276e41c84f702aa 0x20e255ac421165d 0x1e3433087031502) (w 0x1ba455a88350976 0x12344ed883f12ca 0x55427b88431606 0x25943748b0493b7)) (q (w 0x131c3c6848d1503 0x276c25988350842 0x2c0c421815509ee 0x13de3ab8ab482ab) (w 0x20d43c684211501 0x2d4a3abc4b3098e 0x2aac55249db8bf2 0x2a9607981909503))) (q (q (w 0x552555c075013d 0xe4c3aa41558f62 0x2bbe1b28584956b 0x20e42468a831291) (w 0x136c1fb8ab495ff 0x1ba437b853b08e2 0x20cc33089650e06 0x15e255ac42102aa)) (q (w 0x2c161a3883f0aae 0x1202589c3ed1332 0x2c1620c8ac5160a 0x2cb603e89710fad) (w 0x25661b389590911 0x136a597c5fd147d 0x2c165898393160a 0x20b412285931325))))))) (q (q (q (q (q (q (w 0x1fdc417883b0c5e 0x17741a2841f076e 0x2b1c2ab835d0bb6 0x2bbc2f485fd107e) (w 0x158c582858f0c3e 0x20f4418862b1082 0x211c26881551066 0x1cb451189650dee)) (q (w 0x2cba582c8431336 0x21c1fa4b138676 0x2d16541853e965f 0x198458283f70e06) (w 0x278a582c83915fe 0xe8a4f1c08b010e 0x2d121d1c7050d9a 0x20ec2d183a30772))) (q (q (w 0x1f5a1d1c057105e 0xfc4541807d1546 0x55441987f7105e 0x163c1aa85788d9b) (w 0x17a405b861f0c92 0x2a8e2ab85db0bc2 0x176c2f0826f0be5 0x2d142d28b42968b)) (q (w 0x1cdc36683f71546 0xe6438286c50662 0x20bc41d83a31082 0x124c30481550fee) (w 0x19843918703091e 0x266c3968a230cf2 0x137402b8393156a 0x10844b286f709b6)))) (q (q (q (w 0x1d40bd43a39086 0xe8c41a46cd835e 0xe8e57f8839160a 0x2a0631382cb1501) (w 0x19521d1c3a31605 0x1784415804d0496 0x106408887530d96 0xa4240848906ae)) (q (w 0x15e42bd834706ee 0x1b2e41a87f7105e 0x26644ac8afd07e5 0x9c1ac475386ca) (w 0x1222551c47308e2 0x2b141b287530192 0xcec1ae8ac68ea7 0x2bfe03183f095fb))) (q (q (w 0x1d4c581c38f12ad 0x2bbc1b283a3107a 0x20cc4188a730ac6 0xe8c578475382aa) (w 0x158c57787530716 0x20f40aa883314e6 0x2ad441b47539062 0x3640684ab59602)) (q (w 0x210c55a883481b3 0xe8c41c875313f2 0xa436483568ea7 0x100c2f5857b0d02) (w 0x1d0c55d8591080a 0x20fc0aa882f1076 0x2ad629d899b1446 0xd5c36484030d01))))) (q (q (q (q (w 0x15ec36580290a7e 0x2b9e2f58ae68d97 0x20ec55d84050806 0x14ec3fbc7f7105e) (w 0x1c0c55a4abb93f2 0x1a043644ab58cc2 0x1d0c2c886ca95e3 0x20fc0aa882f1076)) (q (w 0x1cb451186610e06 0x1274250848d1336 0x119c55a84a50f1a 0x155c33087031576) (w 0x29cc4208753107e 0x210c1d188451072 0x1b2e08181948747 0x28a23a9c5d10c29))) (q (q (w 0x10144c94ab5878a 0x1ec41d14abb8806 0x10dc08984848747 0x24ce1d489329603) (w 0xfb2582c47907d9 0x40c49743a98752 0xce41ae8a609687 0x28e61e28a38969f)) (q (w 0x13b25a9c6c30e71 0x15e21f5c48b07d6 0x8342d94b5d86f6 0xfdc59683f296bf) (w 0x259438186790a82 0x20cc317882d0cc2 0x114c21f482d82aa 0x12240648ac4965b)))) (q (q (q (w 0x20b441b4b6186ca 0x20cc1b288471072 0x29b2416c83502aa 0xeca5b1c0cd018a) (w 0xa42bc4b658c56 0x16b458685cb0af6 0x155c3fb8b4509a6 0x1c6c4b286f7107e)) (q (w 0x266c51187510e56 0x20ec20286c30e72 0x20e427984f1105e 0x150458e87f78746) (w 0x20e442386610e06 0x20b641b8843105a 0xd40fd82a50c45 0x122422b8957040a))) (q (q (w 0x2ccc2c68585158e 0x123441e8365158a 0x13542c48484961b 0x187c2f485db0832) (w 0x1d0c2bc88450b1e 0x19e42ab848d0746 0x288c3a8872b12ca 0x2d122c4c83f1336)) (q (w 0xa42bd8591162e 0x1b0c34e873906ae 0x16241a383770e0a 0x13c4279882f1076) (w 0x55441a88390746 0x1d443958557091a 0x2c3441f899b1446 0x20b431588410ac6)))))) (q (q (q (q (q (w 0x5544198831106a 0x162641b8843108e 0x2a8a416cb030b09 0x150420287050d3a) (w 0x19844b287030dd2 0x15d40aa882f1076 0x20e41d184f109e6 0x20dc42185890842)) (q (w 0x1c0c3fb85409607 0x29cc4208b030cc2 0x20dc4218839108e 0x18bc56c84e08fef) (w 0x1cac2e98b450b4a 0x25943a887230dee 0x20e41d184f10cc2 0x158c540858f1082))) (q (q (w 0x169642188310c56 0x155c3a8872b1689 0x169441f8a731082 0x125c361878d0e72) (w 0x14dc24a89f90926 0x119c21087f7091a 0x20dc27984f10b12 0xe8c41c882f1076)) (q (w 0x2cf21d1c843108e 0x17342bc458986be 0x211c31683a28b4b 0x1e3615e86568747) (w 0x26243a087530a81 0xe8a3a9c9651336 0x20e454188470c52 0x1fde21084728747)))) (q (q (q (w 0xe4c1b28ac909c1 0x29241cc3f107e6 0x108423849f980de 0x136c37284769503) (w 0xfb427184809507 0x1d5c1d144e386ba 0x155c3a14757891a 0xfcc41c8347107e)) (q (w 0x20cc1d18b5702de 0x1f4418883d02aa 0x1ecc3eb81470326 0x267c2a781991566) (w 0x5544198b5702de 0xe8c4238831107a 0x259437b868312c6 0x29823a1c757108a))) (q (q (w 0x1d0c19c87578706 0x2d5c0b78a731082 0x20f40aa88330746 0x1d0e42188371062) (w 0x9bc127869b0d89 0x17842bf844d052e 0x155c0a483990bb6 0x20fc26e84db0162)) (q (w 0x288c3968a8108ee 0xd1c1af86e90dee 0x210453089651336 0x2bf441a842114e6) (w 0x13bc41b882f1076 0x210c4cf83730a22 0x1d0c2a485150f66 0x20c441e8b5702de))))) (q (q (q (q (w 0x211c1d181551066 0x2c6423862d0f62 0x267a0aac5ff0c45 0x93e2a8854f0986) (w 0x28ca1d1c65f05c9 0x18cc51d4743880e 0x1f5e22e86048f67 0x712418c14909b9)) (q (w 0x1222419c0350192 0x1ac11b483786ce 0x20ee200884e9073 0x218241ec4b50911) (w 0x10241d9483f857e 0x82c11b484187ea 0x1224229895c908f 0xfc2539ca3106ce))) (q (q (w 0x53c32a4ab3811e 0x5443294ac98296 0x143c1a24ad9829a 0x2c362a48b038a26) (w 0x2c5e17982bb0635 0x216400a80110ff9 0x22411c4b1d8016 0x16ee2dd8236967b)) (q (w 0x14ee0a9898f0a75 0x10ea4c7c08f07e9 0x14c5384b6788a6 0x289e22d8a2694e3) (w 0xeca566c4531599 0xd411c4b698786 0x1384372847096d7 0x2d4e5a98b108dcb)))) (q (q (q (w 0x153a58ec8591639 0xc344b24b6d881e 0x2dc6046823896df 0x1ff25b9c20503fd) (w 0x8ca5bac08b010e 0x14b40c94b7783de 0xd7c1a24b79828e 0x26cc25d879c96f7)) (q (w 0x78c11a4b7d856a 0x25d431687f496ff 0xd9c04583f29703 0x2e16511857a9707) (w 0xfd448e806109d9 0x187a5c3c3af07da 0x2d6c51f4b419682 0x20cc2444b5b9476))) (q (q (w 0x78c4a14b898902 0x250e2c2858d0b1e 0x23aa34fc69f14e9 0x149c4ba8a758c5a) (w 0x78c11c49759702 0x2e2e59684889703 0x88a5c6c0c70391 0x8e411b81ff03aa)) (q (w 0xfca5c7c23700ce 0x256c2444b6996d2 0xe0c1b7495b87e6 0x10d45c8c48b090a) (w 0x2e560fb82ac9727 0x2e5e0e381c50475 0x16142c6820503f5 0x2e660d6879a83f7))))))))) (q (q (q (q (q (q (q (q (w 0x12225becb7d10a9 0x2e6e1b38a3108a6 0x7ea5cec3650b19 0x99415541fb86ca) (w 0x2a9c0fe81d70406 0x2e7e5c5848a83fb 0x2d6a5d0c2490bbd 0x2bc41ab4ba386ba)) (q (w 0xf2420b4af1863e 0x2e9639585de882f 0x23ba5d3c2490531 0x2ea62b6856f15de) (w 0xd94512895b14d9 0x114c23c895c92b7 0xc942b28a0e9757 0x2ebe1b2858a975b))) (q (q (w 0x2ec61c783850911 0x1632591c48d1645 0x93a5d9c0310066 0x267a127c9970e86) (w 0x78c51a4bb586be 0x2ee61c289c4976f 0x17725ddc3831389 0x272c0584bbd8aae)) (q (w 0x25d425989a4977f 0x2f0e200876e9783 0x1ef25e2c10308e5 0x2f1e43487e1028a) (w 0x8e25e4c1450f85 0xf7a5e5cbb303f2 0x194c3494bcd8802 0x8941114bcf841e)))) (q (q (q (w 0x440058800844b 0x7141194bd190e6 0x784008800b038e 0x8cc0308af297a7) (w 0x545e84af3846e 0xbbc31a826297a3 0x2f4e00a8bd297ab 0x1b1a343c30d0d0d)) (q (w 0x543f5800b0022 0x18bc3fa4bd78fd6 0x2f6e18487db17b3 0x2c9c1b64bdd861a) (w 0x2f86101823297bf 0x10ea5f1c3470b19 0x10409b4be588aa 0x2f9e11385c68083))) (q (q (w 0x1e6a5f4c4f50fa1 0x1eda5f5c8db094a 0xf725f6c86f09ea 0xe6c1ef4bef8736) (w 0x2fce21b8b9097e3 0x292a5fac1f5055d 0xcec19f845308aa 0x2fa65f488dc9497)) (q (w 0x14725cfc635173d 0x2f525fbc54d148a 0x216a5fcc2ef018e 0xbb411d4bfb8aae) (w 0x2ffe1748be097fb 0x1472600c62f10c5 0x23aa601c3390676 0x300c5244be997d2))))) (q (q (q (q (w 0x7b60f68b3c980b 0x2cf604480850d8d 0x301e20884130689 0x15825b5c02f16d5) (w 0x2ac22dec5bd0c62 0x30263108623071e 0x117419d8ab10c4d 0x88a605cc090c0a)) (q (w 0x2f84606c23900c6 0x4da5f0c20303aa 0x1cb42f04c0f808a 0x190c14086209823) (w 0xe6c26f4c138bfe 0x23c0488b8c982b 0x305e11c82a9055a 0x10fc563800906dd))) (q (q (w 0x306e1c785a09833 0x161a60ec61d0412 0x2421d4c1f8b3a 0xeb41f8436d86da) (w 0x103c04683f09843 0x145c18186429847 0x155c4a88646984b 0x21ec24d879092a3)) (q (w 0x218424d878e984f 0x30ae01c8b889853 0x1e72616c38b0b41 0x23a2617c4950936) (w 0x30be61787a9092e 0x30c645f84a50f31 0x9fc2f180cf04c9 0xcec19f84148bc7)))) (q (q (q (w 0x30bc61888ca9867 0x30d61cd890c9863 0x261a61bc27f0551 0x44c3634c39936e) (w 0x12041c28a9a9877 0x18e0318232987b 0xab415480c704c9 0x14342e38642987f)) (q (w 0xe34024450d867e 0x18e03182388b8f 0x8e2620c62b0fe9 0xecc48f4c43840a) (w 0x66c5524c458672 0x15bc266861e954b 0x311e19e85730686 0x1d7a024c3870091))) (q (q (w 0x28bc2a8497792ee 0xce419f84cc9893 0x158e1968562899b 0x20ca625c4670d41) (w 0x11ec56648338656 0x2ac62b78ab0959b 0x2ad24f1c08d13c5 0xcac51c4ab58652)) (q (w 0x2ade2968ab69473 0x2f12402c0151009 0x14a43fb4bc58a62 0x2fd608a8bf48fef) (w 0x1d8a532c52b14c9 0xe2459847638a56 0x25c629689709663 0x2ce2626c4b71665)))))) (q (q (q (q (q (w 0xc2458b4b398a62 0x1b2e29886ca962f 0x2eb25b7c52716dd 0x344b64bad8386) (w 0x1b6e19186da92db 0x13da589c3431625 0x6fc5e744f78a56 0x2eae1958baa979f)) (q (w 0x3092604c9f51811 0x14bc1a84c2583ba 0x272619c89c886a3 0x2a0a372c5290dc9) (w 0x4c5c34a838a52 0x29ce0068a72970f 0x1d622cac5670b29 0x14cc1d247598a66))) (q (q (w 0x46c004811c874b 0x4760f088048237 0x2a02187c30f12e1 0x12dc57e45298a52) (w 0x1b2e18886ca900b 0x2e7a4b8c5251799 0x14945424a818c76 0x1ece31687b2950b)) (q (w 0x29623a6c5250e99 0x19940414a598a56 0x21cc5e84b9f800a 0x39e01780e6979b) (w 0x28a5e8c1f5154d 0x155c2bd4c4f870e 0xe42c18b7298a3 0x18c113822296e7)))) (q (q (q (w 0x2ee41f642278466 0x315620c8b9098a7 0x315e45d834f120d 0x302262cc36f0911) (w 0x31144e24c5b83ee 0xd1c1c986e498bb 0x2c9c2d04c5f87e2 0x16444894c618b0e)) (q (w 0x1a2c0f34c63920e 0x166638b859898cb 0x1c5e048808f0d8d 0x243a633cb8d0551) (w 0x2e5a634c9030b22 0x543834c6b802a 0x31b647d800b0022 0x192a5efcbdf0b19))) (q (q (w 0x22fa637c0070762 0x31c647388cf0fee 0x179a639c39b0b65 0xbc04a45fb8bf6) (w 0x28a63ac23900c6 0x44415540a3811a 0x31e621085da98ef 0x47263dc1f718c1)) (q (w 0x540e24c7d84aa 0x1ac60e686b098ff 0x1842640c46116b5 0x50432a4c838b22) (w 0x3c432a41418286 0x86c04282368287 0xbec12a82ee990b 0x7c463e82aa990f))))) (q (q (q (q (w 0x48416a4c89806a 0x323603086c69917 0x122c4dd83831451 0x126c3fb4a29890a) (w 0x30ee5fa8c3a991f 0xc6018802f0559 0xe2e1c583890c4d 0x95612f82550c09)) (q (w 0x18a12fc161190d 0xbc6464c8783ee 0x32460888786991b 0x3192649c72b0bb9) (w 0x44c1554c958cfa 0x32661a787e0992f 0x2a4a64dc2490535 0x18163eb860508ae))) (q (q (w 0x1f5e4b286d707c5 0x32763cd852d0f0d 0x327e00a800b038d 0x54008800b1011) (w 0x95c1544ca19162 0x25e64bc80b09947 0xc3c652c1450f81 0x155c46a4ca78326)) (q (w 0x22b41cd88ce9953 0x32960a98ca49957 0x8ca656c39b0de5 0x32c60f18caf8416) (w 0x32ce08180f30f31 0x4400a800b1029 0x2e9e1848ba6996b 0x30ae003800d1855)))) (q (q (q (w 0x32de0a481530f59 0x32e6295852d0fc1 0x21aa65dc1470f6d 0x32f63c887db01ea) (w 0x32cc3c780f510a1 0x21745f8884e997f 0x32d64708cb497e3 0x4400a800b0dbd)) (q (w 0xe2448a48ef91de 0x40c14e4cc18702 0x33160a28aa49987 0x195a545c3091515) (w 0x11743034cc785e6 0xad40d0831a88bb 0x42c08781c69993 0x31c63748c709997))) (q (q (w 0x2ba25d0c4211741 0x5145454ae98bd2 0x187a666c7e3134a 0x1fb2667c5730ade) (w 0xf82668c7a30342 0x76c51b4cd3869e 0x3356353897c946f 0x30fa53fc4a114fd)) (q (w 0x940f44cd78baa 0x161c6218c6099b3 0x336e037817a9887 0x174a4fec08b13f9) (w 0x1a240f44cdd877a 0x17342d74cdf8c9e 0x13d432e4ce185b2 0x339638e85ae99c7))))))) (q (q (q (q (q (q (w 0x87c673c08f046d 0x33ae5d98bde99d3 0x20ca676c0910471 0x53c3244cef875e) (w 0x188c1c7859e99e3 0x33d6263862299e7 0x1a0a60fc1ef183d 0x6944a243a38746)) (q (w 0x1bc455b45278a4e 0x103c2a846f18636 0x15342878c06928b 0x2b445318cf78aa2) (w 0x33ee3b887bf19f3 0x22fa3b8c1b50ee1 0x6640d2819d19f6 0x6843cc88851186))) (q (q (w 0x33ee4c48a84917f 0x64c172807d108d 0x1f411c48478612 0x33fe20389c899fb) (w 0x211a680c1e30465 0x1542423c9630cbe 0x3fc3244d03980e 0x341e0f18a169a0b)) (q (w 0x2332684c40714c5 0x211c3414d0b8c52 0x5bc2a448478612 0x20c627a88309a1b) (w 0x193a687c4490be5 0x6c44ce46898d12 0x22144618975134a 0x344e31688bc9a23)))) (q (q (q (w 0x82c187807d046d 0xc244b28a8d0cf2 0x92431688bd02a6 0x21ac46688511192) (w 0x342c3f188cd1a22 0x25d43b8899c9a23 0x22144618751199a 0x1f8c0a282e30d5a)) (q (w 0x214446482490612 0x233468887bf05ea 0x2cda3b8c86b1a16 0x24bc68947bf8bd2) (w 0x232464d86a50cf2 0x1e6465f82b51a16 0x214443583090ee2 0x1f8c45f87e3119a))) (q (q (w 0x117e22f81848ee3 0x301a389c3090e25 0x1e662a6854f097e 0xfc2428c2491515) (w 0x338a20bc91f082e 0x52c6784b378612 0x338e07c8d04999b 0x144c0b78a330aa1)) (q (w 0x144c5194cf18a1e 0x20d2289c54f0aa2 0x343c2f047718ee2 0x32fc3f14d058bba) (w 0x1a0437684a89a1f 0x18c5b58b8c8953 0x1bb60fb8b950552 0x3446604827f1815))))) (q (q (q (q (w 0x261a689c5570bc1 0x18a42b149878212 0x1dc45f081f718c2 0x2d1c2ff8cf29a2b) (w 0x2ab61048aac968f 0x184430a844d0be1 0x33ce39d8d048be3 0x155c3a8871b0b65)) (q (w 0x346618486609a2f 0x2332567c507159d 0x192c4544d1b8c56 0x82c68b83930736) (w 0x1f411c823703ea 0x23144b28679061e 0x18a4464886b0612 0x1bb268ec771119a))) (q (q (w 0x346c4638d1d1a2a 0x22f44668771110a 0x20d4466862d0fc6 0x347667e830e9a2b) (w 0x345a423c84710d5 0xd5c682839b05b2 0x193c32b869d0e76 0x155c4a8857b06f2)) (q (w 0x7c0f181f7118a 0x1cac511830f1a3a 0x1d444cd8ae312c6 0xc2440588c10d06) (w 0x1dc446388c90c12 0x211c179886b02a6 0x2334314886b02a6 0x22f43f18d151a36)))) (q (q (q (w 0xd5e466862d106a 0xd5a1bcc1eb187d 0xd5e466862d0d42 0x1532405ca5f180d) (w 0x6d43cc48359466 0x211e45f87e28f33 0xadc18d435786ae 0x345615b87b4917f)) (q (w 0x56a129c97304a5 0x11da0adc0050cde 0x2c24b9c31f0646 0x346e03e81e30472) (w 0x94e0e080b704a5 0x29de0818a770e41 0xbe268ec1030ecd 0x1ac613582f98d62))) (q (q (w 0x193a68fcbdd0161 0x2040ad4d218566 0xff4291415b80fe 0x8ea1a4c3490926) (w 0x16742c545238122 0x284c41f878e9a47 0x32fc07b8786907f 0x7ac11c4a1388ce)) (q (w 0x7840088c9e9a4b 0x1bdc23584dc993f 0xd6636483589a4f 0x2b8a364c3470a51) (w 0x349e4a489651a4e 0x2b8c37484d508e5 0x1d9a26ac9651292 0xaa2694c781056e)))))) (q (q (q (q (q (w 0x23445904d2b838a 0x13ec27c86c49a5b 0x13ee0a98d2689f3 0x30fa697c15315c5) (w 0x159c30741f383e6 0x1e3418d4c3f8ad6 0x40c429478d89f2 0x19e45bc4d31917a)) (q (w 0xcb419385849a67 0x27041dc84de9a6b 0x34de27987510cba 0x5aa69cc0750301) (w 0x21220b5c0070012 0x1dc0be4d3b82a6 0x34fe2fe86229a7b 0x5f269cc3031a71))) (q (q (w 0x4d2284c50901c2 0x7246954d4181be 0xb1e1638b549a57 0x31da334c669020d) (w 0x20525aac2c304b2 0x2826a1c16102ba 0x19bc0ac4d4580de 0x4243634005800a)) (q (w 0x19be1a7857e82b3 0x1f3a6a3c0510ca5 0x1abc4274d159a2a 0x2c7415b8c6c8d5f) (w 0xc0c1808bcc963b 0x124c1fe894a9a93 0x92421085e09a97 0xc14114817c9a9b)))) (q (q (q (w 0x1324038809e8453 0x2d3453e4305825e 0x78c5f14b4d868e 0x353e20e86ba97c7) (w 0x13826a8c4f514c9 0x1eda1d0c1510742 0x21ea6a8c8771aa2 0x1fd26a9c8751906)) (q (w 0x1d726aac87d061e 0x1e1a6abc769028a 0x13526acc1a5035a 0x204226ac49701ea) (w 0x356e00a80110016 0x67e0d1819f0f09 0x67c3c381a90f59 0x356e4698d5a833f))) (q (q (w 0x5526aec4a510f5 0x12944894155858a 0x35743c84d5f8f56 0x1e5c5e38a529abb) (w 0x1e5c0d487bc978f 0x2d4e2278b528353 0x44c5c381cb1059 0x1fe45368365158a)) (q (w 0xf161e2806c8ff3 0x16325c3cd5511b9 0x23726aac2a508fe 0x12226b0c87d02a6) (w 0x4540e54d63905a 0x58c2764d658226 0xd945d48d629acf 0x2cbe1d88b2e9ac7))))) (q (q (q (q (w 0x2b145998cef1331 0x2bbc4168957185a 0x31842ba83651752 0x33be2ba8d62985b) (w 0x224c553803903f9 0x7ce0eb81f283fb 0x2b1a449c56f0b09 0x358e1b28ac508ae)) (q (w 0x31fa6b4c3650911 0x31fe00881e10016 0x3022503c661140d 0xca44ae45f58bea) (w 0x35ae13f826492bb 0x2d4a219c4330ff1 0x254c39f8403080a 0x1644330894b1292))) (q (q (w 0xdc23e8a4c8ff3 0x2d4e2008796949b 0x1fda4aec95d07e9 0x51c4364d6d8dd2) (w 0x29526b8c7b71adf 0x24bc3e04a558212 0x155c3d24d7394d2 0x25243a681a89aeb)) (q (w 0x2941c6804a8353 0xc24503474d813e 0x1b7c38388010b22 0x284e1478a129aef) (w 0xb8a6a4c2ff1a91 0xc2417242e38612 0xb9e18482e685cb 0x1eca170c30905c1)))) (q (q (q (w 0x14bc66947b3999e 0x2fbe2958bee8a5f 0xe82290c5211061 0xcd44e443a18a5a) (w 0x27261888aa49063 0x3322552c3111989 0x149453f4cc58616 0x29fe19a8cfe8a4b)) (q (w 0x16625a5c33d1695 0x6fc34745998ace 0x329e1848ca68d1f 0x33e22e1c5690b85) (w 0xc4453b4cc9835e 0x334e4438d2c94ef 0x8fa546c3091519 0xc241d1423f8382))) (q (q (w 0x302e4fa8c0a8747 0x34423ebc52b0fad 0x4c1824cf993ea 0x32360628c8c860b) (w 0x326a661c3111985 0xc444954c9b8612 0x14ae2958c149257 0x149a1c4c3891695)) (q (w 0x4b41824527861a 0x22742948882825b 0xcc5c54305863e 0x32643f640e781ce) (w 0x2e2e07a8a689697 0x133e2a88abd099d 0x1f4255ecc2710d5 0x35b44b24c158292)))))))) (q (q (q (q (q (q (q (w 0x326622984ec984f 0x153267fcc63140d 0x1f4222fc50f08be 0x2352688c7f50336) (w 0x34b623a87f7069e 0x291c2a88757099d 0x1d5e4b98882899f 0x21ba4b9c25d0391)) (q (w 0x1bb2435c86b092a 0x31ba523c1f713ba 0x2e2c3f64d6d811e 0x231443a87a30f92) (w 0x23ac24a88cc9717 0x35ee3fc89069af3 0x2bc2688cd110f55 0x1f0a578c57b0052))) (q (q (w 0x85c11b419b8336 0xde60eb83789afb 0x2e7467782051859 0x5141714c2d95de) (w 0x301c517824699df 0x2c2a123c4111376 0x30341194b0b891a 0x2f1e5e387e0981b)) (q (w 0x2782435c86b10f5 0x15fa6bfc34703c6 0x10641a385e1176e 0x1f925dbc4850912) (w 0x325a6c0ccb7194a 0xd1c53c4d8384ba 0x361e2ab8bb69b0b 0x325a6c4c9e307e5)))) (q (q (q (w 0x357c67f4d8b84c2 0x26d608989b49b1b 0x1eaa6c7c4010a5d 0x35ea6c6cd8d057e) (w 0x31741f94d7b914a 0x2f746c64c5d811a 0x1cfc61f8d7a9b1b 0x27b445d4d7b8cc2)) (q (w 0xac467f4d918e9e 0x36346c8899113ee 0x1fd24fbcd1f17ba 0x27de4fb8d91834a) (w 0x361a6c9c1111871 0x24446bc890d0222 0x123429a8639120e 0x266c51187510e56))) (q (q (w 0x18d46c68bdd13ee 0x246c56e895293ef 0x30fc48385911232 0x288c15e8403080a) (w 0x33fc4a589490e7e 0x2f746c886611336 0xabc0678aa69b0f 0x288c4f089069b2b)) (q (w 0x78c24483471336 0x44424684851b2a 0x36345ee849506ae 0x31ba6c3c9f71b0e) (w 0xc6440f4c6f810e 0x17546bd81a50fda 0xaba6bdcd8717ba 0x288c4f081e30bca))))) (q (q (q (q (w 0x12241a389071336 0xd5c5ee8111090a 0x361c6bd848d092a 0x18bc4fbcd8d13ee) (w 0x1f8c61387e49af7 0x4444c34c278fe2 0x1fb469788d4930f 0x145c69c4d8790ea)) (q (w 0x3540d781349b1b 0x5fc1808014826b 0xd5a69cc5171a72 0x365e2468495090a) (w 0x261e06289870f15 0x13c4331c6630e09 0x252c4a48083080a 0xaf456e4d998e9e))) (q (q (w 0x246448d881f12a6 0x30fc4cd8a230b22 0x361a48cc6610e7e 0x23541878d99003e) (w 0x246444a88750fda 0x252461f8403080a 0x19e4330873f1296 0x24bc5f54add92ca)) (q (w 0x3b408887871aba 0x9d428c85f09abb 0x175415886110636 0x78c2b28aa7055a) (w 0x164448d89e114f2 0x195c17982e28a33 0x1c1436286490166 0xc3c0a9801f1a6e)))) (q (q (q (w 0x21d43f688d51b0e 0x146440c889511da 0xd5c6ae8489068e 0x1254252849d0942) (w 0x1340078add091a 0x19e4330873f0d6a 0x288c341865f12ca 0x20a28cc62d1336)) (q (w 0x14622f8c4050cc6 0x14665ee89f70c5e 0x252420184051231 0x4c57946639296) (w 0x1e3248cc067001e 0x252c4a486b5080a 0x35fc6ca478d8cc2 0x44c5808d970912))) (q (q (w 0x35fe6c9878a9abb 0x125425283571aba 0x266c5118663091a 0x8f459489d69abb) (w 0x64c0288a8d05ca 0x4043d18ccd0caa 0x1c1436287ed01ea 0x11c40768419088e)) (q (w 0x2341f9834708ea 0x100c202877b1166 0x19e4374865f07ee 0x1a0c4a589490e9e) (w 0x225440c835712ca 0x2ca6055887511da 0x2a3408385d7160d 0x1c1402886db0cce)))))) (q (q (q (q (q (w 0x55c278873509c2 0x2b7446a8d870002 0x252443a88ed112a 0x100c4b286f70cf2) (w 0x18b43f6894b080a 0x22cc04683f10726 0x252c3a783f70ef6 0xa3c59484670156)) (q (w 0xbc4366877a8003 0x148418d88ef0f92 0x1ad437b82b10586 0x25940f58c9711aa) (w 0x30c06784350cc2 0x2c046cb8d950832 0x125449483570222 0x1b7c43a8001091a))) (q (q (w 0x27dc29a862f1aba 0x628c8d1f17ba 0x26341f987031585 0xe4c37284e1068e) (w 0x74c64541078c96 0x199e6bf8d2b039e 0x125425289871871 0x274a252c6df0cc6)) (q (w 0x2340838c5d0c62 0x1d3c1fb877b1166 0x365c09f88d51296 0x425280cd018a) (w 0x14646bd8d5d118a 0x1e32083cbdd1a3e 0x41c0af87c913ae 0x129406680c51b2e)))) (q (q (q (w 0x23b444a88190002 0x35ec5ee85191aba 0x325c1588752820f 0x3346bd8d97020e) (w 0x2f7425280cb018a 0x1eb2000c0010a32 0x336c083c1ab034a 0x99413d827d0332)) (q (w 0x12540d28c2684fb 0x14660d287e0894b 0x18b413e89690949 0x125440f82b10c52) (w 0x129629a897706ae 0xac42be8b23103d 0x9f455382ab03c6 0x9f64cd8a230b22))) (q (q (w 0x6943f58d8d17ad 0x15f41a384890972 0x25dc0cc81e303d6 0x356408881070a6a) (w 0x9f45aa80630cc7 0x266c51184a50222 0x3564009862f0b22 0x1fb213ec53512ee)) (q (w 0x9f613e84a5834a 0x9f4366c1a50d8d 0x1142658d3884fb 0xac409a81390086) (w 0x14d41ab8495103e 0xab209ac0d5002e 0x42400b8a550cc6 0x2c046ca44cb9ab2))))) (q (q (q (q (w 0x207c331848d1b2e 0x4d426582b10586 0x5c2c8899b1446 0x424083853512ee) (w 0x18bc25281991ab2 0x347c5ee89f704fa 0x57436641358002 0x255440f427d820e)) (q (w 0x3140668d97094a 0x246413e86cd0196 0x468f8bdd026a 0x4d602280a08003) (w 0x9f6342801f1a8d 0x244a265c0011089 0x1b9600086638c5e 0x101422282691325))) (q (q (w 0xc6c4a48d371516 0x13d40a48b370a42 0x1bdc33086b505ea 0x31b23c6c30912ca) (w 0x199410a867f04ce 0xf540418d25046e 0x21402688f91046 0x2bec56040838f02)) (q (w 0x13c44b286d71a96 0x19963308703150a 0x12241b78981189d 0x1d3c246866506ae) (w 0x3b400f80831172 0x1bc3f98931061e 0x1e343e78781010a 0x23e4450882311b6)))) (q (q (q (w 0xc244b286790996 0x448286e510f6 0x199631689128107 0x352c1a78b191641) (w 0x2a1422589650dae 0xc243a786610e06 0x433280828cff 0x6e60dc874c8107)) (q (w 0x10840688261121d 0x192c1c984e10832 0x3b43d4807d01aa 0x24c426a8153061e) (w 0x232c04187070fe6 0xc244b286f70cf2 0x21ec46d878d0f9e 0x208c45088f90dca))) (q (q (w 0x7c23b48458002 0x2a1424784d3135e 0x352c1a7852f1582 0x211445c84010e9e) (w 0x2ac47c882311b6 0x1c0c46580830e0e 0x259437486d70cc2 0x2414372887b0612)) (q (w 0x18cc48748458002 0x8e41a381e312a2 0x23461083f31216 0x1974494c3f70f02) (w 0x25a643d8309120a 0x24a643d83091251 0x149c54582690cad 0x261e17a814509f2))))))) (q (q (q (q (q (q (w 0x8dc0bf83ad0449 0x1e0404681af0c96 0x124c4c387cf01aa 0x13bc494894b1862) (w 0x208c29a87f312d2 0x1c1c26588f91142 0x21ec18488cb0106 0x211400089050dca)) (q (w 0x2a144c387f2844b 0x89445c8d4b0cfe 0x1984381884509a2 0x23e445088231196) (w 0x1b9443d8309120a 0x2c2c26e42258002 0x19fe4b286f71292 0x1b140288cc70745))) (q (q (w 0x29c22f8c4050be2 0x10645db84e10aae 0x12345808485121e 0x19fc27885f11296) (w 0x1cac511830f003e 0x34bc69b86790dee 0x208c4b287511336 0x2ac18488f91142)) (q (w 0xb522f8c1530226 0x3440f582830262 0x10dc6c58b01055e 0x2bb2098c11304c2) (w 0x13b448583930b9e 0x25244a584ef0c6e 0x236c21a8485091a 0x44c1ea87f30be2)))) (q (q (q (w 0x1d4438d8131121e 0x2044d748458612 0xf8428f83731253 0x2b1c1a3836f0fe6) (w 0x10c4246844b11b6 0x10043a78a85086a 0x1b5c42288b91722 0x4c433089650e06)) (q (w 0x1c1c05582250226 0x1b9443d83090106 0x23e441185350996 0x19fa098c001120a) (w 0x252a112cae301da 0x1fca265c4050926 0x1f545f74225844a 0x2a2c0768ada8a3f))) (q (q (w 0x1fcc1848ae30a4e 0x19fe43d87cf05ea 0x894372cd271195 0x1f3c46d830d09ea) (w 0x4fc0ae81670fe6 0x4c400080830e0e 0x1084179825082cf 0x14427083a3151a)) (q (w 0x1b1434c865500a6 0xc3c08084f10d86 0x1bdc3f989310dca 0x259469b84cb0cf2) (w 0x23e445088231196 0x21ec18480ab027e 0x18a422e422591b6 0x17c43f9445d8bce))))) (q (q (q (q (w 0x236c1128b9107aa 0x3340628905051e 0x21ec09880830e0e 0x19fa062c00102ce) (w 0x1c1c0b380c502be 0x4c409f80010106 0x3160d287f28107 0x3162000c0010106)) (q (w 0x20e21f833b08a6 0x4c60e081c30bc1 0x344a0afc06b15fd 0x20c5c841678842) (w 0x9fc13d86428107 0x33c554422584ca 0x9ee180864284cb 0x132e03480610c95))) (q (q (w 0x1f8222ec45d192d 0x1faa2f8c7ef0a56 0x10946a7467f834a 0x1b9650e89748d33) (w 0x22aa3eac3a71465 0x211665c87e50a66 0x270c465c1f519d9 0xe9c54b4969934a)) (q (w 0x206e40d8974930f 0x288440d8407130d 0x232c4b4811512ea 0x1fac29988b09037) (w 0x27de0d08796930f 0x2440d8bd11395 0x18ec3198969022a 0x235429687ec9037)))) (q (q (q (w 0x237429687f4943b 0x1ec40488baa952f 0x4541b38a310912 0x24518843f12d2) (w 0x45440d88451736 0x14b446947b192d2 0x206c3d889698fd6 0x39e00480e68f63)) (q (w 0x206e36385331011 0x28c63fa85331175 0x342a2e4c5c90b79 0x14b44084aa99896) (w 0x21c0db4ac38d8e 0x2b760b783ec95b7 0x2bb64ba84ab08fa 0x2b7257dc06507e5))) (q (q (w 0x2bec4ba842f08fe 0x10bc0b7847f0026 0x28ba56ec01312ea 0x2bee009847d12fe) (w 0x200a56dcadb1089 0x11842f382a70476 0x2c3456d873d0a3a 0x12042a4855106ba)) (q (w 0x4444ba815f15f6 0x2b7431486350026 0x1ec40898ac312d2 0x9642fd451d908a) (w 0x17de2fb8a9c8bf7 0x8dc0f58215193d 0x17ec4b4876500c6 0x5bc517848107d2)))))) (q (q (q (q (q (w 0x2b7428e840f080e 0x4c4b486310abe 0x25d408988451586 0x14763198aa90f62) (w 0x17ee4ba899f0a91 0x101c0b7842f143d 0x12cc255860695b7 0x10dc5808d8b0bce)) (q (w 0x2aca303c97504c2 0x17941a28a430756 0x2a1a559c9bb085e 0xeac1f88a87811e) (w 0x181c5618ab3143e 0x2b6c31486310abe 0x28844dd87b112d2 0x18cc55489750a3a))) (q (q (w 0x1fd228ec633108a 0xb5469546078a62 0x1ec40e781d30222 0x235c29687ee9553) (w 0x2b6e0b181b69567 0x103c56ec77902dd 0x2bfe2598cce95f7 0x2c1e5ad842d1535)) (q (w 0x4da57ec4b115f9 0x14b43f84b0b88b2 0x5bc2fd4b2991b2 0xd5a2fdc9751626) (w 0x2cde316863b0c0e 0x26dc50a80cb12a9 0x13b449080610e7e 0xfb41a3847914f2)))) (q (q (q (w 0x155c1d383f115da 0x243447f8911145e 0x18dc3d88975114e 0xfb24aac48d0c5a) (w 0x624dbc3270652 0x23fc0b78013002e 0x18b43d88955081e 0x18b448989750956)) (q (w 0xc9c47f8a2692ab 0x2554273854307da 0x25564ba84b10c5a 0x2554513c62d120d) (w 0x2aa24aacb370a3a 0x4441f284ed15b6 0x26d421684850902 0x15342a4840f166e))) (q (q (w 0x1de40b7895512ea 0x25544ba8549081e 0xcac19384808ef3 0xd7447f83449553) (w 0x140c28084e50902 0x1de4554862d12ea 0x28c459b89551552 0x14c43af47798c5a)) (q (w 0x152420783570a63 0x27344e38a7f1466 0x25563bc863b12ea 0x13b40db81630031) (w 0x1214240811107ca 0x1b94207816f085a 0x2a7c4da8ccf1552 0x1ec44ba89550966))))) (q (q (q (q (w 0x314c51d41638ef2 0x27344e3816f1466 0x333c5d146e592ea 0x139c37284b30902) (w 0x58c281850109ca 0x18b428e87b112ea 0x18b458341638ef2 0x139461e46e59552)) (q (w 0xcec1c48a3b0a92 0x261c5e08aa90dca 0x18b43bc8163134a 0x25320b1c51d12ea) (w 0x365415581e30562 0x1644566843f019e 0x13964ba84ab091a 0x25fc24581131585))) (q (q (w 0x1b9642286a10f62 0x248439f82bf1429 0x5bc372834714f2 0x12344b48845145e) (w 0x25d425a8c9d0956 0x18ac559855709ca 0x1a8450e862f1652 0x4c00b8ac289cb)) (q (w 0x1b942728a968dcb 0x1ac52844e58f62 0x21142a4840f00ca 0x1ec40898ac312ea) (w 0x1a8428e84e50912 0x263c401477982c6 0x44c5618779129b 0x1ec442286a10912)))) (q (q (q (w 0x1de60b1851d09ca 0x1c9c15582810021 0x2b0c112864303d6 0x11fc22b81fd1b2a) (w 0x25a435087b10862 0x180c13d81b683fb 0x8dc0f582150022 0x4445618b5700c6)) (q (w 0x16fc0fe84850226 0x1de41a383e90e1e 0x18bc3158ab30aae 0x28742c88b290d42) (w 0x15240b7840f07ee 0x25a43d886e5108a 0x14740b184e50a9a 0x7f60b18a9712ea))) (q (q (w 0x7f4112c99f152d 0x1a844228afd12d2 0x58c37289750a3a 0x17ec54b41fd8f62) (w 0x1b940fe89df0966 0x1a84422896915fa 0x14743d8897502c6 0x7f60898b9282c7)) (q (w 0x1a8213dc38506dd 0x224c41644e5966e 0x180e19487d48a3b 0x2d845c481cb1739) (w 0x359456f470f86ca 0xea44ab85630396 0x1c3c25984b1145e 0xd941f9832900ca)))))))))) (q (q (q (q (w 0x1ec44ba8ba91332 0x139627281630aea 0x1de600980171035 0x13943eac62d1461) (w 0x1d7a272c4e5108a 0x272a299c76f0a66 0x272a416c16303ee 0x26d440d882d00c6)) (q (w 0x26944ba84e50a8e 0x2e522a3c7b1108a 0x11f45df8983183a 0x151c2a684b30a3a) (w 0x25d432286370ac6 0x147642289a502c6 0x1472299cc070a65 0x14ca28ec8450c66))) (q (q (w 0x21143bc851d0a02 0x13943d88975130e 0x151e216816e8a3b 0x30b42598ac51552) (w 0x13944ba86370ac6 0x14740b185751752 0x30b46aa86229037 0x16dc4a6482d958a)) (q (w 0x1c3c244882d0ac6 0x206c3728a2f1ac6 0x15d43d88ba906ca 0x139428e840702c6) (w 0xfa411c45b792ea 0x13944e181f70b1a 0x18dc2b181630a3a 0x24522dbc5b70d42)))) (q (q (q (w 0x16dc4ba84330966 0x58c1b285751752 0x10bc56244338a3a 0x10cc372816f145e) (w 0x58c2ba87b11752 0x25d4272851d080e 0x18cc35041638b6e 0x7ca0b1c5b702c6)) (q (w 0x343bc41f3955a 0xca41d38a2e8867 0x1f409f818e89cb 0x18541f884ed0e8a) (w 0x243c27282b901e6 0x1e9c3f88c6910be 0x1f540b1864511ee 0x25d425a84b3091a))) (q (w 0x3cc34f829a831f 0x244c3d582490572 0x21f43fa8863120e 0x18b40b18645031e) (w 0x153c0cc848d0c76 0x158c3ea8c2d096a 0x63e4ba84b30c6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150620989088540139614),(2,1338782645162543749576811622776838),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,80274013634694),(22,109412682498185),(24,101167351849095),(32,65289410570967669760229511),(36,896308694488260742),(49,11745411211),(65,599232500292500697545736077446),(81,7674777876003038527624),(88,11677712446),(93,916177787583101432530488442964),(95,544757697290793403921059741836),(98,136347495702561),(108,64383048328715367900954771),(115,8929206034601757237383),(131,10469777441),(141,117659959230615),(142,1026919683100868776),(150,616563056342413472518515048587),(152,203417369329699),(154,62871558931738411075223692),(160,123615100178952994481725446),(161,1012654900665982928595003260938),(170,1139547609419407541),(172,6752197464743073595422),(173,14955417426364607916704153666395979791),(175,114363102224523),(177,1499231),(179,111829881547431942942285874),(181,119857237680263),(182,119859250954395),(183,8412728724089973891266),(199,599229478014854161271302520927),(205,8264843959342521901081),(207,85772108308513),(212,510078449900788743051032592446),(220,554647918240342955445009350790),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,220458792681506),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,107214464712872),(243,161631833481222),(244,161635054706694),(246,96218610016391),(249,8929264587446643253417),(253,69823804979453883109982342),(254,69521315270132644193656966),(255,1035927981128999046),(256,1035927981531652230),(263,163831125205002),(264,163834346430474),(273,1053944578930204810),(274,68917073748282410096148575),(275,1067481767030939814),(276,5111711970866114490478215791067284),(287,30225580726326077035724806),(291,68917073721255861844885649),(295,76473745596118426648592544),(296,11289920813158069854226),(297,282270278373146871828672757766),(298,9298262511619103187123),(303,6899906541816393212043),(305,1089971177462849682),(306,116010826260627),(315,126034796609696959604080660),(317,1049465170840576134),(318,247607957051754753504219119631),(355,65288746528717261354746001),(367,7505387856700126030729720984199195),(368,1414163272303001642),(369,1414163272303001626),(370,1414163272302936090),(371,1414162721943142426),(380,3689623566208507068444),(386,12618662935181008764995),(391,10551947470165694996494),(408,14794739153262386675778),(420,3579060206902842753046),(424,103375480398456633684475911),(427,14362820694),(428,14462706763836066160646),(429,6775131975356348764950071230414920),(437,1040450275608289415),(438,65894353330339971014918343),(439,1035941177416278150),(440,69521130771167260737863874),(444,8929061902373466005673),(452,1135044011537080521),(453,136903225057464),(464,12765628834200420605963),(465,423371354281426970),(466,31243321878943707634555287773012210295862385197087),(468,1058460275534569670),(473,1053962173263995018),(474,1053962173398212746),(482,66800715464475091397607563),(501,544759813907237043329574289551),(523,8265136754352538648718),(532,12470404365078758055954),(533,12470512451469814947858),(537,13826023519),(540,1089990970954121427),(541,981902380739747986),(542,1089988771796639890),(543,1089990970819895442),(544,1089990970954113170),(558,5030639288877022623496438497558675),(559,8301994203254759858316),(562,73752592536779443454320793),(594,126450683093025),(596,2434136767347830231678982132613144),(612,9187505488733100589209),(613,8486466158036507517062),(614,1008925627905581208),(615,5030617005654120920731282910216344),(618,240188780735823985785763520537),(625,66801232180508277658476745),(635,34760417753075723381891134),(636,123314123386407213708361757),(637,1967626492090249233019706968113183),(644,66196547657538609962229900),(645,8412710713539151020189),(646,76473561155699287719903404),(649,75264044999732556069077149),(651,9335079443521531822237),(652,113256207859745),(655,12802522322347705884742),(656,12765583798204147130397),(657,932341341542989959),(658,12987052816778052313120),(659,53330340937759),(660,12618090910408166268998),(661,12765628834750780792858),(663,12322888959833724805134),(664,9664454743),(665,68917073707745066050142303),(669,1967626492090249237533203206987807),(675,564568668072129022462250311874),(684,194620672491619),(685,194621209362531),(686,194621209395299),(687,15705358563),(688,16242229475),(689,16242262243),(704,75264229494205337832972438),(708,1121523315976560841),(714,299613227610234533880162320418),(715,3911160132179350274058),(716,4427691511731091570722),(719,128108541313192),(720,136355079848104),(722,1612348596895367238),(733,129206240796814),(734,1062978720112394410),(737,4021867640762111950914),(739,941344690761965702),(740,76170997641376359534395562),(753,134704335896755),(760,104580717400684026562592794),(761,1675405039931916340),(762,9335174031210347692199),(763,616567590294190183953049755848),(765,5132066193385084052665675829231711),(769,75264044999738604926918859),(770,9298262528113656627335),(771,16912212055),(803,28454928446),(804,14351864145614343323654),(805,8486466158039661658246),(806,14499438098204019736582),(807,213311967100962),(808,34458075469069042502090770),(809,14942159955973048975366),(810,15089733908562725388294),(811,224856839192610),(812,3449143),(813,255045270280565551812747608102),(814,3579091739247529934880),(815,3547451),(816,27716730942),(817,16644530296),(818,16644792440),(819,614083246406513842272831848534),(820,118477903405421912725274630),(822,3514649),(823,13208332681419566997542),(824,3547421),(825,3383583),(826,2842911),(827,2547999),(828,3514655),(829,3468267126628559273998),(830,216060746170402),(831,15368724513),(832,14499591248083033849922),(833,28991799358),(834,222108060123170),(835,1491007),(836,162184676409378),(839,450391852064268298),(842,4206308038458818846738),(843,963869287847886934),(844,19109680895795185690677187267669344262),(845,3350835),(846,3187015),(848,14631485535),(849,1058466322848465038),(851,3547447),(853,2629947),(854,3416379),(855,1117005969499996217),(856,3689623566208439959580),(857,80273610948675),(859,3547457),(860,3252597),(861,2028448957264014187361744988487686),(862,14647165200672710262850),(863,3285347),(864,3318099),(865,14942313105852063088706),(866,15052993570294320398402),(867,80273610948638),(868,12618469225971206258775),(869,10551929453568162258958),(870,657601420891791393),(871,4280162592940142247998),(872,3383631),(874,3481935),(875,3514703),(877,282280555275775397087943393298),(879,1035908187906162790),(881,3383639),(882,119859854753887),(883,3449175),(884,3514711),(886,1040438178900009135),(888,1866207010990518947597375468994591),(889,27808651491856696322809878),(891,3514715),(896,702641815480746012),(898,14315123807345938333762),(899,1116972981198831736),(900,1053922586415644778),(903,69823436044572409723961478),(904,1896081970489475142),(905,11585073225236054728730),(906,6899906540717149864070),(907,932341339932188702),(908,3383659),(909,3416427),(910,3481963),(911,1058448728514674830),(912,10551929453568162258970),(914,3481969),(915,103915594293390),(916,3383667),(917,3416435),(918,3449203),(921,1400682712608161842),(922,10551974509357457203214),(926,68010231737543660301041803),(928,3449209),(929,75264044999737504878420162),(931,64685206127272410331078795),(932,396364600662482975),(933,122408203798455938494070850),(934,50780788066544879878111366),(935,3579091737048439570464),(936,27918057534),(937,36573585135079579833532448),(938,114363102478407),(939,1540348726613663766),(940,225331384312137681361747558431),(945,100949254004974105169363023),(952,117660227911766),(965,684627416971264024),(966,2028481149145902771803269584125981),(972,8412728728487013326993),(985,1121523865262686420),(991,1666466566462398514),(1002,14698528863),(1003,3357663246472329019406),(1019,12618090910408166268950),(1020,20106885885987543685468851179541217312),(1022,819735405792378934),(1024,837749804301860922),(1025,14631157855),(1026,9187568539678377894089),(1028,927821796849270862),(1029,564568667961421533672442667153),(1030,138550546104488),(1032,981864992377716826),(1034,1008886590141939808),(1039,4464575988282283245624),(1042,11806195462790361382941),(1044,1139547611231617208),(1048,8486488679886492393677),(1049,116009685147786),(1050,75264044999739153810210976),(1051,972895730904776839),(1052,111612175433867),(1053,927841585306673206),(1054,1013428126947156118),(1055,136351656902713),(1056,579421832554398342737652990090),(1058,14631419999),(1059,14362001441),(1064,4243174508307478405146),(1077,9150593984536695742522),(1119,11806461176817912307744),(1125,113811735830663),(1143,1035926881885814886),(1163,1504255607157899334),(1164,11745321099),(1165,196819561537571),(1166,1026942225639678146),(1167,113813011112078),(1168,3383655),(1169,2629919),(1170,97019765291200619829477398),(1171,1117019166458323040),(1172,16617195854583186365523331486006263823),(1173,11437373169657520209951),(1174,86441775180671684450902047),(1175,10551947470165694996502),(1176,86447346669393527331102742),(1177,1058459725644046478),(1178,932357836364963985),(1179,8264979067335235330075),(1180,8412692696941886718105),(1181,13892706439),(1182,1585320401054597151),(1183,1693419988130259032),(1184,8486484160886587252763),(1185,4685796227187585439156907138277398),(1186,1013428677307007121),(1187,4464634535077439062072),(1188,3579091739248066805792),(1189,3579091737048506679328),(1191,3481959),(1192,34760565381074805980643366),(1193,4464634540025644253246),(1195,9150625517433353994438),(1196,972895730972352647),(1197,8523422700980246069390),(1198,8412692695292820635790),(1199,10551974489564368805902),(1200,8412670175645416308881),(1201,3547423),(1202,28723363902),(1203,792347517355601882278124781600),(1204,15369715807),(1205,108205613165563492789141574),(1206,8412683683694915035271),(1207,12483739711),(1208,1504255607157899278),(1209,7158178974346951868550),(1210,1835103),(1211,15033565217),(1212,12483674206),(1213,1013423728900579470),(1214,1396182408629731366),(1216,118211527385238),(1217,1044962122311065775),(1218,1121523864993988761),(1219,15369617503),(1220,3514721),(1221,707150362641645626),(1222,3383643),(1223,932356186829086859),(1224,138548264124550),(1225,30226244885683271100694562),(1226,68917073748282960456048834),(1227,76472970819351584162988192),(1228,1040449725382910154),(1229,28186492990),(1230,76472970819346635487969433),(1231,9335079445721964413122),(1232,76472860107331154563776590),(1233,16913186911),(1235,2810167),(1236,2810143),(1237,1040432131183337622),(1238,9150593984536427307062),(1239,2028466290842674116885172300431366),(1240,1121530462063755417),(1241,1117015865104793657),(1242,986407080079843475),(1243,13960339651),(1244,129205167055014),(1245,14430003350),(1246,127005875363982),(1247,2892111),(1248,3416411),(1250,1035945575462789254),(1252,86441664338046867269173273),(1255,1040432130981970062),(1256,86441553801710807428620317),(1257,8929260079443331440723),(1258,138548934582331),(1259,1035930179346415677),(1260,1089973374874959933),(1261,1121529912375042229),(1262,15503745190),(1263,136354072559711),(1264,1612355193964904486),(1265,113809252556943),(1266,1053905541636317214),(1267,1089999759597133854),(1268,8634085096041432768608),(1269,8265123215508995563547),(1270,113812004266123),(1271,972895731307430035),(1272,118211795427475),(1273,1035930179346415643),(1274,16711983288),(1275,927825091356794911),(1276,7674566196924947480715),(1277,123159598211216),(1278,1040445877024596103),(1279,770203506942501000),(1280,113811198697502),(1281,118761685803158),(1282,65289669010057027776749704),(1283,4464580491881910616120),(1284,102816082665614),(1285,18740564079058765050282010),(1286,9298280542513307254996),(1287,30225580694789332557447174),(1288,13872496542212319518776),(1289,83568722632727),(1290,1693419987257720888),(1291,96218408665131),(1292,136352528539703),(1293,13651108582383788974135),(1294,126458467762271),(1295,68917073721256414755258518),(1296,1013428127551529110),(1297,3449191),(1298,1040449725315760270),(1299,15436832870),(1300,8412710711340798935190),(1301,8412710711340798976150),(1302,9039931536143424225474),(1303,8412728726839155589314),(1305,9187505493132019597506),(1306,100616455241779),(1307,136351858401432),(1308,1026942225236975816),(1310,8412728729038447247554),(1311,9187577553475574890696),(1312,1914089222441615402),(1313,8486326530506415587462),(1314,123709555318944),(1315,127005942538415),(1316,123709823721632),(1317,1013427028308377744),(1318,119310837670039),(1319,1058466322915647686),(1320,11409686670),(1321,86441406115155582617075737),(1322,828762948898070675),(1323,3468402267056396288026),(1324,3948017612972844769342),(1325,2028466291749516060052333485178886),(1326,1121520016703504534),(1327,1013428677710037149),(1328,8634058125577939419334),(1329,8412728726838417309849),(1330,104576031414278396255133725),(1331,571997214079711165617330774162),(1332,86441664356061815668711446),(1333,62871522074282909435568268),(1334,1040449725517127830),(1335,114363102093451),(1336,262466865186225991416331493382),(1337,8412683685340961161351),(1338,15034179680),(1339,26296202859679909463449626),(1340,1612355193965133894),(1341,1396146674501828630),(1342,1657384043480358991),(1343,8486515704233438339277),(1344,968382784086392978),(1345,27808651550416138681237526),(1346,1585320401323024416),(1347,13892706443),(1348,13651113095329265180691),(1349,423371354281492506),(1350,423370803921633306),(1351,3468267139824309649430),(1352,202324166148200),(1353,118761685926023),(1354,3579091739248066805785),(1355,16913219679),(1356,932356186828890247),(1357,69521204589670402503540930),(1358,75264635318071910108684488),(1359,1121520017039089872),(1360,12802477288001504935968),(1361,6937391252185562137352696987500616),(1362,86441664356074460052430873),(1363,8929061901822569136274),(1364,14497276099),(1365,6383294111765278867592),(1367,70126220951341723301773506),(1368,128108541313191),(1369,128657491050591),(1370,1026942225639629000),(1371,12765561280205473407007),(1372,4462635249165255837419295248351370),(1373,30226724537062932370325538),(1374,9150548933144977547322),(1375,16617114724944771795730637837180223498),(1376,12322888965331752706122),(1378,1040450275608510671),(1379,8929206035155875692742),(1380,123615100291544634567647238),(1381,23287545918),(1382,119861331779735),(1383,1013430326641533073),(1384,123708816728209),(1385,16617195862012035748447704936427544591),(1386,7674768860558251925646),(1387,1121523315976626377),(1388,122407096840658888262115334),(1390,8301989711203158999184),(1392,61146942240142593863819813062277922882),(1393,3468267126628559306774),(1394,1950092727538876448),(1395,299616854830487293131156373538),(1396,136901546647641),(1397,69521130771167260804972683),(1399,1044962122311327951),(1400,487301631484064890391735115939970007236679),(1401,873794546387083410),(1402,101167351095319),(1403,2028466291749552967052931537059858),(1404,1666466560019808338),(1405,1013426478418354370),(1406,8929237561452778873033),(1407,136904567431383),(1408,1094493471136735379),(1409,8412728729037172129949),(1410,8006855317922267128010),(1412,2068998919981883390543564107759622),(1413,65289853522512868277403784),(1414,68917073725758914401157277),(1415,34458149440711615975153682),(1416,113652751966364216383438932),(1417,1139547610359202005),(1418,972895730301067417),(1419,1441184319908610073),(1420,12322848430735546228806),(1421,856719797112265680849350508615),(1422,9150404814659709632569),(1423,67963555842068352477073370509482319890),(1424,247616118703174372530829410332),(1425,118207567044679),(1426,1630361895557636173),(1427,127008761258150),(1428,133055537627231),(1429,136905572950073),(1430,1089990971155439762),(1431,1058459725174284427),(1432,1089990971021205705),(1433,8929264583050610270409),(1434,118761684885527),(1435,14698594399),(1436,12618090908207934595091),(1437,9187505488733838868674),(1438,788210208870621214),(1439,70126220951343373106135234),(1440,76171514204269013838307544),(1441,86441553801713007995387935),(1442,112443752355270242096283730),(1443,76473745605103084304244904),(1444,936828446482432015),(1445,1035941169831927838),(1446,111229698818180833809653831),(1447,8634058129426297249993),(1448,842273746773524627),(1449,927825092632256536),(1451,15101239470),(1452,1121520016703463627),(1453,623997044361362754163825082568),(1454,13208332681419164295238),(1455,13355924648406880313355),(1456,1040450275608486035),(1457,1040449725315375251),(1458,1139530566184034442),(1459,981904030141407378),(1460,70730204160228680669446282),(1461,11745288327),(1462,1013430876330262673),(1463,28723388447),(1464,113811198886033),(1465,128106460790951),(1466,7637771781922016583734),(1467,127005338452137),(1468,86441553689108172293513230),(1469,69823878752919380542677186),(1470,8265118744350733107257),(1471,96218677100583),(1472,11745214503),(1473,968388282986668167),(1474,1896072624640639014),(1475,10552672637127210827790),(1476,7969961822627082592394),(1477,5801338663746843256998559864307744),(1478,873796744135131270),(1479,579425458483194356600140841094),(1480,8486470663288824971398),(1482,1040432681274695830),(1483,7158124910807975280774),(1484,981868288160776225),(1486,1040455773166624934),(1487,23576488605835282509545478),(1488,111829918476942290041921591),(1490,1878064824006098994),(1491,11437499272096421175334),(1492,125908511481958),(1493,8412692696942356586638),(1494,445884951620042758),(1495,1044962121573064870),(1496,128107534688406),(1497,127008760782983),(1498,626467483757213892971438072002),(1500,1049465171377447046),(1501,1035947225669755014),(1502,13651113095330943262770),(1505,113259362132049),(1506,12617969311018801094687),(1507,5801279234161369998748403662045216),(1508,8264843959344266731547),(1509,127008761045127),(1510,837768498281513018),(1511,2435231450148756340742),(1512,73146875099735434166681735),(1513,1026919682832433320),(1514,56826413423925238221193362),(1515,98967590600734),(1516,1531934),(1517,516126),(1518,63),(1519,8523413693231168536710),(1520,1053944579802652841),(1521,127008760193063),(1522,995415378779332754),(1523,130307833036971),(1524,1135030266030686301),(1525,9150566928848098377817),(1526,8264979100320718872634),(1527,12322906976431257542726),(1528,6774904225824438227951665614864398),(1529,73450730012249808406995078),(1530,968374537145409671),(1531,76170628652458287555674268),(1532,56826413423925238221193367),(1533,8486321992267675230262),(1534,842269348727054478),(1535,851283146326794409),(1536,12550848566),(1537,1135028616763613340),(1538,9298172442926029996188),(1539,8412728724089973784721),(1540,1121530463070388391),(1541,76171514204267911373553831),(1542,1053944579131539622),(1543,65289410570967669760229521),(1544,1896078671618916402),(1545,9335174027362191507637),(1546,1134992874111721499),(1547,7637825846010816356518),(1548,4908912642396202648349303235002568),(1549,136355079987368),(1550,15638143161),(1551,1121523315976298665),(1553,1013423729169260689),(1554,76473561164692741804105885),(1556,9150404799260976144438),(1557,118761685573767),(1558,9150675058678522634447),(1559,1117015863091470423),(1561,117112015798416),(1562,1135035755065368651),(1563,1103483076057931942),(1564,6752183951195412414550),(1565,64986515114354246910296094),(1566,70428415467721786926940354),(1567,206716307021912),(1568,1925150),(1569,9150625516330419536014),(1570,8634058125027780444298),(1571,1121522216330772632),(1572,68917073721255315042222240),(1574,9187568546825404866761),(1576,13208386729564038815782),(1578,8486470661086043488339),(1579,1135033563759697991),(1580,69521204589668203077222534),(1581,9187577528183787217063),(1583,4219253764885110406635521900691482),(1584,1117019716348870822),(1585,138555109982313),(1586,215507903242246),(1587,58639691477378641496719494),(1588,1117025763930816617),(1589,4624869764775942602002249773301894),(1591,8671005660219421368459),(1592,1062225701984066208323351543830),(1593,13355924648408021327914),(1594,927837741647061136),(1595,968375087236792473),(1596,13651113095330339184727),(1597,9150625516330956480680),(1598,8412557571359201657000),(1599,1026919682631073959),(1600,5111783788315420777692592915284168),(1601,1693419988130259000),(1602,102816082436235),(1603,127005875363979),(1604,68915671629080378624761991),(1606,85222285762590),(1607,103367622207080622914215958),(1608,968374535332282392),(1609,1878064824006230066),(1610,3689592037711708176390),(1611,968375087236792467),(1612,8117553800061904306330),(1613,11437499272096421175318),(1615,1026919682631098536),(1616,927840490828922958),(1617,828762948898177171),(1618,981870484633411611),(1619,708167594684214036332414230542),(1620,8486484121854260568154),(1621,8265123242997524987979),(1622,264946977058585753522872246294),(1623,11745411115),(1624,11744403495),(1625,963853886832238615),(1626,1008905284121591904),(1627,85768014356507),(1629,6862891406993494630427),(1630,963872585039691799),(1631,963870386016215063),(1632,1094495120404390089),(1633,11437373169657520111647),(1634,1441184869798633497),(1636,8412728714190879137937),(1637,7932973744041330139274),(1638,117570471193471488694116358),(1639,16711983320),(1640,126454038577185),(1641,65889888668765151050661916),(1642,1950125162796302374),(1643,6863017558368784269427),(1644,161635054706711),(1646,1657384043480326221),(1647,3763586179589405425670),(1648,109411734751287555192741939),(1649,117570471175457090184601610),(1650,1914089222441812010),(1651,113811198918795),(1652,129206509232267),(1653,8523413693231168536719),(1654,113811198886023),(1655,11584825526706189361181),(1656,616563056637867653262143127709),(1657,123324084731801904668377138),(1658,1121530462734844057),(1659,68917073725751215135105169),(1660,76171514204267911373545639),(1661,1932097572630552608),(1662,11745411087),(1663,623996741686695026702248558648),(1664,11745443879),(1665,68917073725761113021481105),(1666,112443752355270242096021554),(1667,96216797241383),(1668,68917073730263064254103705),(1670,68917073743777711762563266),(1671,963870386016665623),(1672,138548935327777),(1674,1116992773615460380),(1675,34760565381074806249078826),(1676,27716730939),(1677,51681207574543),(1678,819734302857355287),(1679,1425502),(1680,1747451634826797090),(1681,1121523314097201318),(1682,100617059377294),(1684,136351656837177),(1685,7158165463545855164550),(1686,6937153602757642903437406078885910),(1687,28413114347620815381717014),(1688,8043744286519219970071),(1689,129660651740331165289259022),(1690,15571148995),(1691,29319919523410516331724826),(1693,6863008500583537827867),(1694,66498483964537087903039633),(1695,1139547609419653304),(1696,55617266144289887205113992),(1697,8264983604474263158880),(1698,62870046285209169762017416),(1700,1139514620849135674),(1702,111829881506892948957519927),(1704,7018293135022669957784852675117087),(1705,113648177664765879021682744),(1707,837755302261809179),(1708,10201341985),(1709,981883686357368922),(1711,1135043455740551257),(1712,1135026965347295259),(1713,74055635715979087561023695),(1714,1022435325195247754),(1715,8117553796212875042955),(1716,1040450275608486038),(1717,1103514962096447634),(1718,8671005660219421614219),(1719,8043618117555973234715),(1720,8043618171433854951451),(1721,708167594684214036332414230550),(1722,8633760836868262092824),(1723,5030607090344123222985573894127672),(1724,1135030265761964121),(1726,129204361732238),(1728,119857236893723),(1729,968376736571383955),(1730,1612398076126617698),(1732,936862535235289233),(1733,1094492919300546707),(1735,12322888965331752706062),(1736,16912228385),(1738,8929174493463661822102),(1739,7748470262960195641433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f540c784e91609 0x45a0c7c62d1346 0x5bc50f800d002e 0xcac4ba840702c6) (w 0x12ac47f897502de 0x1dc2272c975096a 0x58c0c784e50c0e 0x63e31d862d0faa)) (q (w 0xf942768b8f16ad 0x2a4c1f2c48107d2 0x18dc31d8163085a 0x25d40c787d50a92) (w 0x2aa42a4840f15ba 0x63c31b8563185a 0xf92272c9750faa 0x5bc2168a93158a))) (q (q (w 0x58c55484e5199e 0x1f542a486370c76 0x1dc21f2c975031e 0x152420783e50a62) (w 0x58c4ba863b031e 0x14b4429418f8faa 0x1f6a1f2c1630fb2 0x2a5a272c86d0a5a)) (q (w 0xadc1f2451d831e 0x14c609581168a5b 0x2e742448623006a 0x58c1b28d6316c2) (w 0x1a844ba84b3108a 0x78c11c88028b6f 0x1a7e2b18c2c8c0f 0xfb41c98caf0b65)))) (q (q (q (w 0x29e40f183471006 0x1cfc49087190af6 0x28742ab8a150b22 0x1524246852d0d3e) (w 0x25d44228b290d42 0x1c660c789df1566 0x1c62372c00d0dc9 0x63c3508975153e)) (q (w 0xfa4303865a8e33 0x181e42283e5068e 0x3b420c87330535 0x92430384890902) (w 0xf94322862f09ca 0x1a842038a2f0a5a 0x21144ba89690dca 0x2ca455985570a3a))) (q (q (w 0x158c3508c2d143a 0x63c422871913be 0xf942db85fa87cb 0x102c2038a2f132e) (w 0x211435085630e32 0x1b944ba851d12d2 0x63e28e862b031e 0x63a1f2ca131a1d)) (q (w 0x18a454b44e58c66 0x26ea0c7c4e5031e 0x28bc0068017022e 0x23ec451834489cb) (w 0xd1228ec4b30962 0x23fc27244e389c6 0x63c281850502c6 0x138a0b1c975096a))))) (q (q (q (q (w 0x140c2828aa911fe 0x63c3ea81630a02 0x10cc299416392ea 0x25d40b18501130e) (w 0x23fc4ca4433831e 0x25d42a185051552 0x2cdc0b1818f0866 0x25d457e822482c7)) (q (w 0x25a442286a1031e 0x892219c1630dca 0x25d40c789690dca 0x21143508b4f02c6) (w 0x265c54b422582c6 0x25d411285450a86 0x1b944b48845031e 0x58e219863102c6))) (q (q (w 0x15420c7cc81147d 0x73c63042258332 0xd8c2414433838a 0x138e25a854c8907) (w 0x1202272c1e3174d 0x301c3c145018702 0x4f414180e88a07 0x147c29540e9826e)) (q (w 0x14b6436886910ee 0x243445d852b11b9 0x151660a88dc8a67 0x122220aca450829) (w 0x14ca2dbc033005e 0x58c4b785451596 0x17ee31a86310c52 0x6d44b189c90f21)))) (q (q (q (w 0x51c53287690df2 0x21b443488770f6e 0x13bc2fd87db1092 0x17ee0b186350c62) (w 0x1c244048cad1021 0x181e07681150d8e 0x30e42f28c2b055d 0x18c42338607090a)) (q (w 0x26ac1b746459602 0x121424489790bca 0x23741cd86f301da 0x1c3fa890d1176) (w 0x18d431884ef0c8a 0x17ec0cc86291806 0x18a431a887d02c6 0x17ee0ce875c8bcb))) (q (q (w 0x23742a2851f0a65 0x18c4277890d1176 0x12041a3855107ee 0x18a42f28bf708aa) (w 0x1edc0a3852c8a3f 0xd1c28f87db10da 0x2fdc1fb84550902 0x18a427785e50aa2)) (q (w 0x137228fc6350c62 0x1e0a296c16302a6 0x140c2a845458366 0x1da2281c8ff0a8a) (w 0x18a428145458366 0x2962281c51f0a1e 0x2c6c5f7451f97ba 0x58c1cd86d1131a)))))) (q (q (q (q (q (w 0x146628c88ac8bcb 0x1e72322c1a511c9 0x1794381465b8342 0x6943f245e5950a) (w 0x191632287ee8d43 0x23742008d910bc9 0x13bc475890d1176 0x140e31485030c62)) (q (w 0x2c0c4ea82bf0de1 0x23fc48987ab0fea 0x237418484ef0736 0x12cc25a84b1121a) (w 0x23ac28186310c52 0x1f022f2c6291176 0x1e12368c7e5033a 0x6843d046e58342))) (q (q (w 0x12c46888b030fd6 0x18a42f288eb096a 0x100429d45e58a06 0x243446e87f50736) (w 0x18c431484ef1176 0x58c2f28503091a 0x140c314887c8a07 0xae44a145038c6a)) (q (w 0x1f7c0d086068a77 0x35da2f2c0170026 0x17943fe82b90a76 0xc2425984b50f2a) (w 0x146c28e848d01da 0xcd455489bb10ce 0xc9c19b8013002e 0x18d4281832d001a)))) (q (q (q (w 0x58c27786290c62 0x33140798924866b 0x1a84467450382c6 0x14ee1658c768a3b) (w 0x2ada2f2cccf147d 0x181e0b181a51542 0x2a2372c19d0dc9 0x100445546f18086)) (q (w 0x1c660da85508de7 0xd8c4b647338826 0x1f0c0ce87e68e8b 0x42c09b4107820e) (w 0x10043f0477981aa 0x1f5665b82e28f63 0x1b943c381a70f59 0x206e0ce87d09007))) (q (q (w 0x8b2416c1631a3d 0x7bc691422d8426 0x224e0b18978908b 0x24560b1840107c1) (w 0x20260b0815d1011 0x71a058c1630161 0x116c54d49218436 0x11842f2492588aa)) (q (w 0x31606288e89287 0x253642a81a50fb1 0x196e6ac865b0fcd 0xaaa4aac16314ad) (w 0x17ec3af4969959a 0x2a6c4928c188bf7 0x1f45bf496d866a 0x258c3538195053a))))) (q (q (q (q (w 0x44c0e3497582c6 0x282a4bcc2af17ea 0x2e5415782b1047a 0x58c0c8497f83ee) (w 0x6560b181948323 0x1502238c16308e1 0x58c29e454182c6 0x64e0b181928a7b)) (q (w 0x137a0cbc163032d 0x58c26e44df82c6 0x136e0b184da89bb 0x11d229fc1630a7d) (w 0x58c23b447582c6 0x11ce0b1847288ef 0xf7a270c16309c1 0x58c1f043df82c6))) (q (q (w 0xf760b183dc87c3 0x19ea1f1c16307c5 0x58c4a4467b82c6 0x261e0b18a689293) (w 0x19824c6c163151d 0x58c4a3466182c6 0x1a0e0b18682928f 0x1d424cac1631335)) (q (w 0x58c4b2475182c6 0x191e0b1864692cb 0x2c7a1adc16306b5 0x58c546499782c6) (w 0x268e0b18ae29337 0x34624d2c1631631 0x58c55149c382c6 0x252e0b1894a938f)))) (q (q (q (w 0x1b3a4a8c16312a1 0x58c54a46cf82c6 0x19760b1865c9397 0x27224a9c16312a5) (w 0x58c5f849c982c6 0x277e0b18ca6939b 0x2a92505c1631515 0x58c68b4a1582c6)) (q (w 0x13ee0b184fa943b 0x34da50fc1631a35 0x58c1d14a3182c6 0x13560b184d48747) (w 0x1fe2428c16310a1 0x58c67f47f982c6 0x207e0b1881e9477 0x35ca51fc1631a59))) (q (q (w 0x58c5c54a5782c6 0x281e0b18a0694cb 0x1d5a0d4c1630351 0x58c000475782c6) (w 0x1d3e0b1874e8003 0x34ba3a9c1630ea5 0x58c3c64a6982c6 0x1e36699896482c7)) (q (w 0x25b2545c6f712c9 0x1ba423a4a8d947a 0x32fc1f287d8951f 0x25a64b485e687cb) (w 0x32ea549c9a908ed 0x39a54ac191125e 0x8d405840e7805e 0x2a862db870e952f))))))) (q (q (q (q (q (q (w 0x5f2551c62f1221 0x33243e64aa580de 0x2ace0d9877e955b 0x127e24f84a30d89) (w 0xb4255bc62f10f1 0x141454f4285850a 0x2b0e207877e85a3 0xc6c15886ed0161)) (q (w 0xb1461b86228ddb 0x2b36603877e9597 0x325a56dc08707e5 0x44c4f7425784ae) (w 0x20de08a883693df 0x14fa56ec63b11b1 0x8b256fc3f909e6 0x167a116c2fd00ea))) (q (q (w 0x5140c94ae39762 0x2c16077865495db 0x2e622380b90d75 0x114622880ad0d75) (w 0x3bc09180ad0321 0x2c1e0d287f0815b 0x2c6609b891d0151 0x1a0a58dc13f032d)) (q (w 0x2ca60cb8b1f92c6 0x2ab259bc0871a89 0x227c47b87f1033a 0x2ab63bf8b0711ce) (w 0x1fc2583c6a71985 0x2ab655687a70342 0xfdc200854911cd 0x15044df83e0969f)))) (q (q (q (w 0x298c2a949bf8802 0x2d5620085408aa7 0x2d5e291808f0391 0x7125b0cb6907e9) (w 0xab415581f504ba 0x2e3e0fb858c9717 0x3425c9c03916c1 0x2552075c43901d6)) (q (w 0x1ba42944b9b8842 0x2ec621084e09747 0x13825dbc5571215 0x258c0c946758cea) (w 0x2c6354bbf8db2 0x2ed45304bc18022 0xb3464f4bb5936e 0x26a423942cd859e))) (q (q (w 0x14540d9854c859f 0x2fc64c180b09353 0x10e2442caa91109 0x2efc1ef4bf79832) (w 0x2abe69a8aae977f 0x30560a98675061d 0x1f0a60cc42108ed 0x21b2610c86f104a)) (q (w 0x140a52bca57152a 0x140e42a879d13d6 0x330a613c72d1329 0x309c2f04c2b856e) (w 0x30de124898c9863 0x2e7a625c1a114a5 0x6540a8814d06aa 0x3d40d08c4b08ee))))) (q (q (q (q (w 0x312e374847686ab 0x1ef2627c6e912c9 0x2f743a84c53833a 0x2e965d2875098bb) (w 0x31ae0df81c30b65 0x13840cb83db08ed 0x32060a389c898db 0x29a572cae50d05)) (q (w 0x29043234c8b807a 0xf40cc80a89483 0x32765b580b0992f 0x5f2653c0770151) (w 0xa143134cad81aa 0x1c7432342858c3e 0xfcc1d38b7a995f 0x98a5bdc96107e2))) (q (q (w 0x13143994263819e 0x32e63cc899f0e67 0xa7413580b30ca1 0x1adc353831b0532) (w 0x9ac3284cbb8d06 0x331e10e82368ca3 0x1dc63b8862f1199 0x2592291c1f90a45)) (q (w 0x336e1ef88cd8dae 0x502520c39b1481 0x33fe0c9819501fe 0x342e17e82fb17a5) (w 0x1084687c39b09c1 0x214c427885d1a23 0x1fbc68887f09a27 0x2e8268bc7e10fca)))) (q (q (q (w 0x40c5e28c9b0c1a 0x1cb437386f90d4e 0xb92306c4210dea 0x19e44d1819304fa) (w 0xc243a886ad12ca 0x123c24986c484fb 0x1be646687628deb 0xffe1ff83fb0d89)) (q (w 0xd3c3b1ca8f12c9 0x34662008854951f 0x48c00e8273141d 0x2b60ca8125015a) (w 0xfc41f983831569 0x187c31f8c0284e7 0x2a321c1c33b0f66 0x11a3d9ca9f0966))) (q (q (w 0x80c04b802b0266 0x189c1c8858b07e6 0x130c2cd835f0aa2 0x2f740ce88248057) (w 0x2b6056831a808f 0x1f2a099ccaf0b65 0x34c43f24391833a 0x21ea261c52908ea)) (q (w 0x1b444b3458b856e 0x1f3a2d9cbdd10da 0x14c3244967833a 0x2a36124899a941f) (w 0x3dc23a89a71935 0x18b45b249a78936 0x300e179864e96cb 0x32be0c68ce305c6)))))) (q (q (q (q (q (w 0x268c4c68ccd1a41 0x1a0c32f823f195e 0x32be1888bda847f 0x29a268dc9c310f1) (w 0x303a68fc30901e6 0x10044344c0f835e 0x14540d8854e9a43 0x4ec04b81389a47)) (q (w 0x349e0ae817a812f 0x664350899d119d 0x22ea350c88911a6 0x2652696c8eb12e2) (w 0x19ec3634b85970a 0x34ce15380629a5f 0x6844468cf50f15 0x2f7469786c70d9a))) (q (q (w 0x9740e482a301da 0x18bc12a4d2f80fa 0x9740e483371a5e 0x34be175823a84ab) (w 0x95612a82a70e2a 0x22d445981671151 0x238a38ac8ab116e 0x34bc05849e993d2)) (q (w 0xa8c01882a717ba 0x6cc41a403184aa 0x306212acb0315a2 0x1d0c58942a3869e) (w 0x2ef446b474382de 0x177c21088d9106b 0xc66998030977b 0x20b2697c457087d)))) (q (q (q (w 0x34bc31140318062 0x12f469f4d33965a 0x19fe33f88e09a6f 0x25da69ccbc30ee9) (w 0x1f9a69fc199013e 0x324c62e4d459346 0x279e3f887ed13ce 0x311e4fa82cb188d)) (q (w 0x340a58fcb1f061d 0x103c2894c93999e 0x25a44ed4d038366 0x17e616282590bf2) (w 0x25a616584c70c4d 0x276e5ef8bb30471 0x22ea594ccaf1651 0x273c2654caf8c5e))) (q (q (w 0x11f45dd406780ce 0x2f4c0f58c0c8997 0xc9c19483f49a8f 0xfd41e183f29a97) (w 0x353e09f817c8787 0x282a6aac3390765 0x2ac257ac9a315ea 0xc41564d5d8b06)) (q (w 0x10dc089848a8063 0x27dc3f04d6386ca 0xd9c1d383f493ef 0xc41544d738122) (w 0x7c60f882c90063 0x23aa6bbc70316a9 0x4340ac4d7b834a 0xae205802a82b3))))) (q (q (q (q (w 0x7f252ac2c314a9 0xc2457641fd8012 0x2e265548b8895db 0x20923a2c3390e89) (w 0x2aa454d48258612 0xdc64db83709537 0x34d459f4aeb95d6 0x2d066678b40967f)) (q (w 0x17da61ecaa91879 0xc2453445f78676 0x249619d892494d3 0x165a0f0c1e11781) (w 0xae44d34597837e 0x19e0308066934f 0x135227dc30909f5 0x2aa44b644d58346))) (q (q (w 0x2e619180b892db 0x130a188c31119fd 0xc8c34c44c388ce 0x2d6e6678b5a8d33) (w 0x25fa0c7cccf031d 0xc2c4ba497f8612 0x58e0d581628617 0x132a186c30d06a9)) (q (w 0x18240004037806e 0x132e19e874486ab 0x24922fbc3430bed 0x1c0334337866e) (w 0x1d161628b4680cf 0x28ea492cbdd178d 0xd1c23b49758c12 0x238c4d98c829477)))) (q (q (q (w 0x2f0615b87d8968f 0x35ba5c1c9611705 0xe146ae4bc7994a 0x239c4f48b8499ff) (w 0x2ef44e94b8591c6 0x7424e9cba50e56 0x1e725dec1150226 0x214a0cdc19f0336)) (q (w 0x26320cfc79b01e6 0x35842994d35856e 0x16c0c245338fea 0x5fa02dc17102da) (w 0xafc43d416d8452 0xae44a342298f22 0x22ac0a988689abb 0x54c6874d6f8fc2))) (q (q (w 0x35fe2c186269a1f 0x21ba104c20918c1 0x233c42a879d1a3e 0x35c40c94d878fce) (w 0x1840b849df93be 0x364e03283b49b1b 0x3666004800f0129 0x23724e6c9cd10a5)) (q (w 0x3cc4d14d9b986a 0x22ec6cd8d2c9b3b 0x367e0c483de9a5b 0x336a6d0c9c11a1d) (w 0x6040834cdb8736 0x2d1c4744da38332 0x36965e087f2968f 0x1e5a2c5c58b1091)))))))) (q (q (q (q (q (q (q (w 0x22ac42788691a3e 0x24e43bc4da78fc2 0x36ae03e895e9b53 0x21f26d6c10b01a1) (w 0x16c0bf49d593aa 0x5fe1a7847080b7 0x26aa5abcb570475 0x15542b085e1047a)) (q (w 0x92448845618baa 0x69c6104daf85ce 0x189a6d8c7c30f3a 0x116c4a14db39466) (w 0x2b602780ac88b7 0xb8c17080550b2d 0x1e1c15f87f29287 0x1eb417a87d49b6b))) (q (q (w 0x144c20982548fab 0x1e643998ab484ab 0x349a55acc23128a 0xf45554d2781aa) (w 0x29245164aab8112 0x202a516c5151352 0x2b446248a2f081e 0x362c30d85e69017)) (q (w 0x157c22e8b0104c2 0x2c0413084371ac6 0x2f6c50080b088bb 0x1f7c4cf87f48bcf) (w 0xb2c67a4a018fd6 0x2f6e0ce87c69493 0x2f6c3f54d639402 0x362e545852a97b7)))) (q (q (q (w 0x29e26dbc39b07bd 0x36ee1a78db98aae 0x36f609e8283026d 0x14543e387bb133d) (w 0x21cc433899e9b7f 0x370e31488f69b83 0x3716500819d1b7d 0x1ef2652cca51ae1)) (q (w 0x10846874d7185ea 0x37260ce87ba9b8f 0xcc26e5cd1d1345 0xad43cd4331876e) (w 0x373e03283d29b9b 0x2a4269dcd3b10a5 0x2d2c60c4dd18b7e 0x235260cc7e50fe2))) (q (q (w 0x236c46b88bd1b76 0x1fcc24d8786917b 0x82c68080b09ba7 0xfcc032870e9a03) (w 0x15e24ccc9591332 0x124c27c4af195e2 0x1a5229fc53f127a 0x19c40bb80af04da)) (q (w 0x52417a83a2815f 0x9b60048bf282ef 0x16b2338c3770d89 0x12121dcc3b9077e) (w 0x21d21dfc42f095e 0x217234ac8770aae 0x12544a54bf397f6 0xdf61be845097f7))))) (q (q (q (q (w 0x28f2228c6d707c5 0xec44c74dd58e66 0x37660a984e09baf 0x37761c98ddb8842) (w 0x377e5ee88cb0161 0x23026f0c2bf103d 0x159446888f518f2 0x125423848c18ad6)) (q (w 0x274e4e9875098f3 0x1fb43f281670fdd 0x25944a58c709bc7 0x1ea40d087f298e3) (w 0x379e37484729bcb 0x294a5e8c00917a1 0x37a63d587f51ac2 0x2c2161c2c31a81))) (q (q (w 0x263c0584d41939e 0x15346b182469bd7 0x17ec0cc87330aa2 0x91e0838803096a) (w 0x20b26b1c4b50aa1 0x32e440d4ded811a 0x2f6c08380171bdf 0x1c026f8c5fb1006)) (q (w 0x57c0364701833a 0x21c53783ab00e2 0x103c0458c8a80db 0x29402f83f080e3) (w 0x37c40388701010e 0x200c0838199081e 0xf3c53140718bf6 0x137a1e7c5510f32)))) (q (q (q (w 0x2ad40584a6f9b3e 0x2f743dd87c70332 0x41c37285fb0f7a 0x27b405847c78f5a) (w 0x2ecc0fc8c429917 0x82610485869767 0x15326cfc10d17a1 0xd12684c54f1a12)) (q (w 0x12cc2a84df18786 0x14062808a9a9be7 0x37c61b28ba91be1 0xa12290c5210f95) (w 0x31cc40e4df5949a 0x22b26fbc1bf0386 0x202a6c5c8e51b16 0x1d4286480b8366))) (q (q (w 0x2b446038a2d08be 0x2a3a22fc5150a9e 0xff4362450d81ea 0x127c4a4894b09e2) (w 0x28b64b2898915be 0x5344d180b509c1 0xeca6fcc9650dee 0xb6c14d4dfb80de)) (q (w 0x1a0c35380f31346 0xd4017871e9bfb 0x380615a8ae49bff 0x1fc2701cc230efd) (w 0x38165ee807d0cf6 0x2274129815115b9 0x9cc2a8425385ae 0x7541028c0c84e7)))))) (q (q (q (q (q (w 0x2b7631688d8840b 0x117a703c2cb0555 0x382644f88f71566 0x1dfc704862f13b1) (w 0x31b2704c2f10c56 0xf82211c42301f6 0x31b63a7840108da 0x266c077826b04a1)) (q (w 0x54c5348d1f05ca 0x2f743a886ad155a 0x227424f869b156e 0x2444279894b11ea) (w 0x9465568bdd0cba 0x1fc0408df90ca9 0x191c36a839b1b6e 0x191c36a8bef0ce2))) (q (q (w 0xfd40358b6085cb 0x27841bf84a88ce3 0x9441b289030afa 0x22dc4ca8a231192) (w 0x197422584f305ca 0x23d45ee8aad1296 0x9461a38821113a 0x2714325806b1889)) (q (w 0xac44968cba86ff 0xdfc0fb862710be 0x9442338495121e 0x78c3388cff0072) (w 0x12344b286790472 0x242417288b709a2 0x197422584f30fe2 0x23d45ee8aad1296)))) (q (q (q (w 0x82c4218821113a 0xb9445b808d046e 0x23d444e88211212 0x1fc4279844b1086) (w 0x2ab45ee894b0cba 0xe63bf89110c56 0x2b72128cb05093d 0x1d4a01cc9110072)) (q (w 0x18ac48442e5892a 0xfc410583930b62 0x22dc3bf808d046e 0x1c7442184010b9e) (w 0xe41fb8bdd0c8e 0x7d40fb83548073 0xe601c89108afb 0x2d3c34dc8cd17dd))) (q (q (w 0x347c3f848cd97ba 0x267c46684b50f4e 0x217c45b834706c2 0x23dc4c18aef0b0a) (w 0x21e42b18aad113e 0x232431688d90c5e 0xe4473862b1212 0x12cc60d4ab79086)) (q (w 0x3242988d3695df 0x2e3c2448481158e 0x242445b88cd068e 0x168446c85631796) (w 0x18b4599899f0a9a 0x81457788f7113e 0x2adc421862b0c5e 0x14c601c88e71192))))) (q (q (q (q (w 0x1c3c673806b131d 0x814577853106ca 0x2324317889f156e 0x239c31585631796) (w 0x14c648888430072 0x1bb22d0cbdd1c01 0x2ab45ee889f1c12 0x2b72466c03911ce)) (q (w 0x258c466885f1686 0x2f7468d86830d6a 0x244416b8531155a 0x2b9416d898c8a63) (w 0x2a8c43c48cd9346 0x281a298c7f10a62 0x12fc4878c69107e 0xe44738bdd097a))) (q (q (w 0x1534566848d0a62 0x227c47b8911133e 0x12fe147803911ce 0x21e417b808104a5) (w 0x2854662867b131a 0x1e9c07989c9056a 0x6d43f887cd116e 0x239c55681b3081e)) (q (w 0x258c33086b50072 0x12fc3bf8bdd0d06 0x12fe4cf891084a7 0x239c44f88f70a92) (w 0x12fa50ac2530072 0xe4473889f11ee 0x65415a80ac897f 0x1fc43d380f31392)))) (q (q (q (w 0x2acc3bf87cd036a 0x1a0c35a866b12c6 0x123425f854f0cc2 0x23d444e8821142a) (w 0xe44738aad17ba 0x382448840ad84a6 0x1ccc3d382b515ca 0x2b401c88e7155a)) (q (w 0x2f9a056c77f17ba 0x23461182370b6a 0xe447385110efe 0x37843d342539086) (w 0x23dc5198a63121e 0xe44738bdd113e 0x12fe24685311206 0x152425f83c71c05))) (q (q (w 0x210c01c88e704a6 0x32dc57a87f084a7 0x1e9c3218d2305e2 0xafc2f4887911b2) (w 0x24fc317862d0562 0x1cfc556890f103e 0x2f7429889030cc2 0x239c2a4848d04a6)) (q (w 0x94e056885f0072 0x2d843f880f51c09 0x20c43a389c50f4e 0x377c263862b1192) (w 0x12fc19c8253153e 0xe44738aad0a92 0x14c4056885f1086 0x29845dc838284a7))))))) (q (q (q (q (q (q (w 0xe0e6ef88050c56 0x5240bb85ab09bd 0x18bc1a3887914f2 0x1bdc315890914c2) (w 0x240c4ca8a2312ca 0x23643e684ef17ba 0x141425f8383121e 0x227c4cf85110a2a)) (q (w 0xe4473825311ee 0x5de29880ad10be 0x27640a480af05c5 0x197c55688f510f2) (w 0x1f345ee80ad0d06 0x239c5618176815b 0x12f458940af8072 0x227c47b877f180e))) (q (q (w 0x526298803911ce 0xafc0bbce0915c9 0x243c3bf8cb90f4e 0x2ab444f88f70292) (w 0x5265ee803911ce 0x239c5568bdd02ed 0x32e43d341778072 0x227c47b82bf0efe)) (q (w 0x2b2129c03911ce 0x145428288d90c5e 0xe4473854909de 0x14343f840ad8292) (w 0x243c3d387b31192 0x12fc1298cb90672 0x227c47b81770efe 0x2f740a4803911ce)))) (q (q (q (w 0x14c448180af116e 0x153201cc0ad091a 0xe448840ad8a0e 0x7440848a368073) (w 0x18ac3d540af8446 0x5de31880388293 0x117405888cb0f15 0x2f74246881f107e)) (q (w 0x1e5c1d584b30f52 0x1e8c3d08795145e 0x78c156883e84a7 0x1ea41a3803713c2) (w 0xfb415887a30966 0x191c4a78253103e 0x1e5c0b78bdd091a 0x1e8c25587a10f2a))) (q (q (w 0x29e201bc4b30f52 0x2f74323894f0eaa 0x1e843ca879702de 0x94e25987a90956) (w 0x253c0998d010af5 0x164412986470726 0x1e8c01b80390aae 0x1e945ee84b30f52)) (q (w 0x12cc2ea869e806f 0x1eaa01bc797006e 0xdc01c82538c52 0x18bc3d540378292) (w 0xe0e319803885c7 0xf1e3c2880b0eb5 0x20fa25fc62d0f55 0x1e1c17a804712fe))))) (q (q (q (q (w 0x2c43c28cb71006 0x255c526875b15a2 0x18a42b186830d6e 0x2f741ea84b3145e) (w 0x12fc3cd82e30f22 0x1e843ca8149006e 0x264a25fc7ab0962 0x9c42f58a790696)) (q (w 0x265450389531446 0x1e7c3c9878917ba 0x1e5451783b7091a 0x1ea42c880370f42) (w 0x94c01c85570966 0x5243d284bf0f46 0x5266608a3c806f 0x12fe40581450f09))) (q (q (w 0x1e543d0875b15ea 0x2142286c78717ba 0x14343c7875b097e 0x1e543d082b10626) (w 0x11c1e344bf8f0e 0x12fc3c387950f42 0x15321e3c9c30d6a 0x66440184bf8a2a)) (q (w 0x1eac01c8037078e 0xf1e18c8610806f 0xde12980370f21 0x2c2129cbdd0cc1) (w 0xb8c01b450d9bfe 0x5260a48334806f 0xb8e2468285185d 0x137629c846b09b9)))) (q (q (q (w 0x1c1205bc0b70bc1 0x1e72298c4f109e6 0x102456a457b9ab2 0x16d631480388b57) (w 0x236a314c5051769 0x11dc210879b0936 0x18d401c449b88ea 0x18ce07980368c63)) (q (w 0x17c22f1c5e30909 0x18822f8c7e5196e 0x12cc54d46358c82 0x1dc2320c32b0666) (w 0x18cc659466b8206 0x12cc3fb87708c67 0x2343c0469f891a 0xb523aac2370e8f))) (q (q (w 0x336c46d477f8222 0x2d7434d478b9216 0x2f3c34883530d7a 0x288c1cd8133041e) (w 0x214383420f932a 0x33246f246918112 0x1fcc45188fb12ce 0x1f43c5840111d2)) (q (w 0x18e431d88b917ba 0x11144a447078f02 0x1924298870514b2 0xf8c0c9802702a2) (w 0xff41fc86d50cf2 0x1e2c32389650cf6 0x208c47c88a100fa 0x236c1cd87f317ba)))))) (q (q (q (q (q (w 0x22e431c890b0c76 0x1c1c3c086910156 0x9b61368038888b 0x6cc48982ff08bd) (w 0x259433c8b790f9e 0x1e0446d88a311f6 0x18ec383844511d2 0x1fcc5ee863900fa)) (q (w 0x144431444458e8e 0x1f7c65c87f48a23 0x41c2fd880317b6 0x1a461cd8a6e8c53) (w 0x2f6c3148dc91bdd 0x18a608388030bf6 0x1c1e3af81a10eb5 0xe760a8839d09c1))) (q (q (w 0x21d2211c14d0845 0x2bdc1ef474794f2 0x92415989428f17 0xebc2858d668f4f) (w 0x96612c80388f9b 0x10fa2b1c5d50ac5 0x10bc01c443f8baa 0x10e62ea8438885f)) (q (w 0x110221ec5d50879 0x10dc01c44418baa 0x18f62ea863c886f 0x2832130c2610071) (w 0x175456347f18baa 0x20c62ea8b329043 0x2cc21c4c5d50711 0x2c0401c48438baa)))) (q (q (q (w 0x21e62ea8c4c90bf 0x2a9a402c5d51009 0x17545ad489d8baa 0x22de2ea8b40913f) (w 0x1812464c5d51815 0x20a401c46058baa 0x23662ea8cf89053 0xc12473c5d51859)) (q (w 0x17d401c43058baa 0xde62ea83788beb 0xe247ac5d515f9 0x175407345f78bee) (w 0x23de2ea8d9481cf 0x7ca041c5d50105 0xcd401c41f38baa 0x63e2ea818e866b))) (q (q (w 0x3aa481c5d517ed 0x175468b40eb8baa 0x243e2ea8d329213 0x2cb238ac5d50e29) (w 0x17545c249118baa 0x250e2ea89e6927f 0xe24a9c5d51a5d 0x17546d745f98bf2)) (q (w 0x117622e803892cf 0x274a4e4c5d51831 0x175446049d38baa 0x27662ea8bd09183) (w 0xe24f3c5d51b3d 0x17546b543bf877e 0x98e2ea8262941b 0xe22eac5d518e1))))) (q (q (q (q (w 0x37543cc40398292 0x1f9c0b187e48293 0x295c3ed87d30f5a 0x2f744b28679020e) (w 0x44425d85e2942b 0x14ee16589b10a76 0x31ca2f1ca4b087d 0x357c4754a378aae)) (q (w 0x29660d38ae49497 0x1892531c68f0265 0xbc45724a6f891a 0x191c2ab8ce49547) (w 0x2f7445988b5154f 0x290465485ae955b 0x236a2d7c6470e3a 0x2e9a520c8cf092a))) (q (q (w 0x12241ab4ab3856e 0x2b0e20c8d0e956f 0x2b1e3e589510f91 0x2b3643b895110e9) (w 0x303256ac9c30e45 0x34d256ec62b0c5e 0x16d446d88530492 0x18b4317886d0612)) (q (w 0x18c057823295ef 0x2dac315862f054a 0x78c0318c66815f 0x291c46a859118a2) (w 0x235c4448b6b015e 0x16d446d8647129e 0x18bc43683090c56 0x224c0768af70c5a)))) (q (q (q (w 0x28d457b40af8c5e 0xd5c234846d0bc2 0x29e424683470912 0x82446a8557103e) (w 0x191c4a788d70ac6 0x16d446d87510e56 0x18bc43683090c56 0x11a615880af0c5a)) (q (w 0x235451ac59118a1 0x2e9c42980b118f6 0xac423481e30406 0x1a0c35388d70ac6) (w 0x16d446d8647129e 0x18bc43683090c56 0x7dc44944698c5a 0x2bf4559885295fb))) (q (q (w 0x235c0f18a3511aa 0x191c4a786830d4e 0xc2431585b511b6 0x2c06316862f10da) (w 0xc2446d8cd50d05 0x2c0415688530492 0x21b42da8469015e 0x2ada582c62d0c5e)) (q (w 0x1784246846b068e 0x18bc2ab881f14f2 0x814449446b8b6a 0x11ac46a8c610b0e) (w 0x2bdc1248b05052a 0x11a458082ad10a6 0x1d444a7872b015e 0x16d42b188db0c8e))))))))) (q (q (q (q (q (q (q (q (w 0x21b4184862b11ae 0x19f2057c62d0c5e 0x82c34582e105e6 0x2344407823303d2) (w 0x16d4341865f0492 0xc2405881e30aea 0x94316862f10da 0x1a9c1248ba70536)) (q (w 0x21b418485b50d06 0x1f9214ac62d0c5e 0x193c170820d19c6 0x203c44382b30626) (w 0x92431588d711a2 0xc242da86830cbe 0x11a6316862f10da 0x8cc105831305c1))) (q (q (w 0x2c4316862f10da 0xa54234829f03c6 0x1a0c32f86a70492 0x18bc43683090b6a) (w 0x81405842958c5a 0x1884311838f0b3e 0x235441a85e9015e 0x1d443958249052a)) (q (w 0x18bc43683090c56 0xd5a234c5b50c5a 0x163c571857908de 0x122c1ab446b81da) (w 0x3b420c834708de 0x2cec19886dc88df 0x164c26183570852 0x187c246846f0af2)))) (q (q (q (w 0x2d40588be108d6 0x112423482b10536 0x155c41a85e10bd2 0x253c395829511aa) (w 0x191c3a886a70dd2 0xa3c124868312ca 0x234444388d30b6a 0xc2431588d71112)) (q (w 0x2bc316862f10da 0x2c5c32b8cf2852b 0x1f0412a87728663 0x6645cc81a7119e) (w 0xb2c3cd83310853 0x234c41a85e90c42 0x21b444488d1101e 0x16d42ab86090c5e))) (q (q (w 0x11a6316862b11ae 0x1e6c44488d30851 0x1c746708ae48853 0x16a235c3090c8e) (w 0x42409481070c7e 0x25a431386210c6a 0x66421482cb1c0e 0x1b0a237c62d0c5e)) (q (w 0x12cc1db8357083a 0x13e459046359b66 0x272c4a583bd088e 0x1aa41608635119e) (w 0x1b3c0e686850cae 0x189c310848d0bd2 0x914237846b0562 0x163c2c98469047a))))) (q (q (q (q (w 0x2344407888711a6 0x214c05786091112 0x1ad446b8557052a 0x16d43a8872b1386) (w 0x18bc43683090c56 0x75c3a241cd8c5a 0x10a458b8c948583 0xb0466b82cb0f36)) (q (w 0x31442bc81e30052 0x191c35a894f039a 0x16d42ba89c30aae 0x18ac46b88d1101e) (w 0x2bc317886d0612 0x736316829510a6 0x2c41138c250f81 0x22243158ae505ea))) (q (q (w 0x18b4317886d0612 0x10a459385870c32 0x2bc1628d5b0596 0xa5442982b103e6) (w 0x18ac2da85630c5e 0x2bf431681cd11aa 0x235414a88530c5e 0x2bf2214c62d039a)) (q (w 0x235414a88530c5e 0xd5a234c62d039a 0x2b2c246847d0ec6 0xab466b834701da) (w 0x235421484690b1a 0x2bc14a8853039a 0x18b4317886d0612 0x73631585b50ac6)))) (q (q (q (w 0x1ba414acbdd12c9 0x16341a385290853 0x16d4246862b0ac6 0x11a60e6862f06ae) (w 0x18bc1c782050b3d 0x2f7436742058c56 0x11ae2108695071f 0x1b3c4e9824917e5)) (q (w 0x17fc2358cd70612 0x18b4315862f0bd2 0x224a235c5b50842 0x11ac102c621040a) (w 0x18bc1ab81cd08d2 0x21245e287da88d3 0x2f146f1446b8842 0x2654396862d0492))) (q (q (w 0x16d421089650dd2 0x18bc3158357091a 0x2c9422786ba88df 0x9343ec852d0742) (w 0x2fcc0b3834d0d9e 0x1bdc42e87fb10b6 0x191c38e89950e5a 0x10842398529004e)) (q (w 0x18ac4b286e908d6 0x11ac237862f0b6a 0x7344b286e9060a 0x265439688c1091a) (w 0x18b42da862f06ae 0x1e8c07a8de288d7 0x18ac157823d0c5a 0x378a237c5b501da)))))) (q (q (q (q (q (w 0x155c27b87a5061a 0x70c316862b08de 0x3b4157823d0bc2 0xb2c2da842108e6) (w 0x1ba4396830508d6 0x12344b289950cf2 0x161c0e6862f06ae 0x16d42b18469183a)) (q (w 0x2aea182cbdd0c56 0x252c58b830d89e2 0x1a0c35b81ad1396 0x1a0c35b8db088d3) (w 0x11be2e28c2488d7 0x18ac3178be11125 0x6140cc83308b27 0x304c42a83d10492))) (q (q (w 0x32d43a282810506 0x11ac28b846f0b26 0x237c4f4879d068a 0x2234470886f1026) (w 0xac430485b50c5e 0x1a0c35b89950e5a 0x6b42bd43318c56 0x190c1138892835b)) (q (w 0x2b944a482f109de 0x12dc2468331035a 0x18ac25684b30976 0x2f7430d8c1d0562) (w 0xc320d6c62f060a 0x2b944a5894905e6 0x12cc25d865a861b 0x134c4a48d868663)))) (q (q (q (w 0x17a42ff86cf19ae 0x18bc5ee862d0b6a 0x225423487a287a3 0x11a2235c81911da) (w 0x1e143d787c50f72 0xb0466b446989ea 0x2bc2237c5b50c5e 0x1a543a784050ba2)) (q (w 0x2654511887110ea 0x25bc4a4894b077a 0x177468f8d748af7 0x2bc22c9c2491286) (w 0x16b43a784050b96 0x217442b8bf307a2 0x13c42bd846b0b26 0x361c4a58949077a))) (q (q (w 0x12340e6862d0bd2 0xcc425984bb08ce 0x26543968a23060a 0x18bc4b786470e3a) (w 0x18ac2da81ad08de 0x6b60d6862f040a 0x816437874f10d1 0x1f9a198c74f109d)) (q (w 0x7343ce88551a3e 0x12344b7865b040a 0x2d2458f43d18c5e 0x2f0c23480770f62) (w 0x7344a5894907ee 0x8141e8862f12de 0xd14156896f0cb6 0x167460e802d149a))))) (q (q (q (q (w 0x161c2c68b9d0ade 0x12cc25681ad13ba 0x123418284b70976 0x18ac2da85630c5e) (w 0x6b60408196805b 0x1d9c1b28b7507e5 0xc161fb874f109e 0x13d41e8c62d10a5)) (q (w 0x12340d589490f6a 0x29620d5c7b517ba 0x12cc25a8037107e 0xbd45ee81ab10aa) (w 0x218c60088490f6a 0x11ae15e8aba88d3 0x2164237ccb90ecd 0xf940d58855109a))) (q (q (w 0x12344b286e90fee 0x2f7423488530ee2 0xf420d5c8630c5a 0x2f744b286e90fee) (w 0x1f642468771197e 0x202c3b343d190c6 0x6ac426885907a2 0x213442c886308de)) (q (w 0x11a662787f687a3 0x64c237c0531761 0xdd4298864902a2 0x3ec080894b1292) (w 0x259437b867908d2 0xaf42f58aba896f 0x1fec42b86150c1e 0x24f439f88611096)))) (q (q (q (w 0x1f643308703091a 0x24f42e883d110aa 0x215424686610e06 0x15ee3ec868707a2) (w 0x1f622c9c1a10fb1 0xb4a2e2c7b5033a 0x213466442d38502 0x154a2e2c8590b8a)) (q (w 0x11458180770136 0x1d9c2e2894c8137 0x154c2c9878e8aa7 0x164e0d98cf68aa7) (w 0xf442e2c5b510c5 0x172e42c884d0b26 0x154c3ec83e514d1 0x17fe03e867a8bd7))) (q (q (w 0x2fa2e5c5cb0ecd 0x36fc321461b80f2 0x330c5d387da8c6b 0x21a417a8ae48c7f) (w 0x85467346618f7a 0x1aa64d98c20842b 0x1b7614d8cd90531 0xdc65758b6506e1)) (q (w 0x21244298b1f0fb1 0x4c366888c8e8b 0x5c6d447b9801a 0x223624a881e906b) (w 0x250e40185150cb5 0x17ec4a187331b89 0xb3c0ca4943820e 0x154c1fb894a859f))))))) (q (q (q (q (q (q (w 0x25361e88855091a 0x29824b7c3d11a31 0x1b2631681cd0d92 0x18dc42984d50fb1) (w 0x2cec3b8894d0d92 0x213442c84c90f1e 0x1b9c4b7884f10c6 0xf4442a894b132a)) (q (w 0x1b3a364c553091a 0x15e2367c41d089e 0x1b3c590837b069a 0x212c42b885b17e6) (w 0x25241de81ab02e6 0x215424685531296 0x25be4ca8a2307a2 0x183a4e3c421138d))) (q (q (w 0x215c590844f0ba2 0x26543a081731096 0x6ac4a58405077a 0xf4442a88611292) (w 0x183e246855317ba 0x183c298869d138d 0x252442588570ee2 0x252c20289950dce)) (q (w 0x21545ee848d0aa6 0x1924298460f87a2 0x64c42980f102a2 0x1f43ec86370cf6) (w 0xfcc3c785630156 0xd9449c88e7060a 0x1b2433c84050c1e 0x25244b2894b129a)))) (q (q (q (w 0x1fec42b8575091a 0x216442685531096 0x213c5ee83d110aa 0x1fec42b846a860b) (w 0x2184278894b1096 0x21545ee89490d92 0x214c2a9848d07a2 0x251c1bd8ae688d7)) (q (w 0x1fec42b846b140e 0x2184279894b1096 0x21545ee89490d92 0x214c2a9848d07a2) (w 0x281c1bd8b2088d7 0x212c42b883f1422 0x26543a081ab02e6 0x21544a4894b077a))) (q (q (w 0x21842a9848d07a2 0xc1431b896e8357 0xcc423584d107aa 0x216442689390ee2) (w 0x154c24683d110aa 0x11ac26886c90356 0xc2431d88488357 0x1d3a0d5c46b0356)) (q (w 0x1d9a182c48d0aa6 0xc1442783a7126a 0x215434381ab1056 0x283c5d8430587a2) (w 0xdd401380fb0e0a 0x11a458f84f102a6 0x270418288530986 0x26543a8894b0dce))))) (q (q (q (q (w 0x215c24687711292 0x21542a9884b0ff6 0x1a1c0d583b707a2 0x9e60088490fb2) (w 0x24cc2ec813310b9 0x1d9c42782e709c2 0x54c03f805100a6 0x1f43a889c10d5a)) (q (w 0x2e7a173c553163e 0x3bc1738655145a 0x215c58f8a6901e2 0x21542a9884b0ff6) (w 0x1f6434381ab07a2 0x12ec3c78c011092 0xe9c49a4027804e 0x1d9c2a9874f109e))) (q (q (w 0x2154246802710a6 0x1a1c41581ab07a2 0x114c21c40278af6 0xcf42b78aae81e3) (w 0x213c3a788548357 0x124c4d742e78aa6 0x233c5d08854860b 0x6ae2b681aa8663)) (q (w 0x234a1bdcc4b12c9 0x18bc47f445388d2 0xbd431a88fe88d7 0x15c42b9833d05e2) (w 0x1fdc31888728af7 0x176633986e3125e 0x15ec43984530c61 0x3d42ec86b50636)))) (q (q (q (w 0x123415886970342 0x333c4fa8aff0f42 0x234c5ee85731492 0x77c0ee81d917ae) (w 0x1654548837088a7 0x16a436788b111fe 0x16f447985571a1e 0x82c5d883930776)) (q (w 0x2e6c4e08725048a 0x1d443238a0b0746 0x205c2b88341067a 0x15ec4778bdd1122) (w 0x1a5c210887302a6 0xcf60ec81df03ba 0x11ac19e8dc31019 0x114c47d8bd711a6))) (q (q (w 0xcf60ef81d903ba 0x7640ef85b51019 0x18ac406434183ba 0xdc60ef81d903ba) (w 0x78c66b877f055d 0x288c1b888f3146a 0xd04505823d132a 0x15ec4778bdd11f6)) (q (w 0x54c0ee81df03b2 0x114c5eb88d310e6 0x77c0ec81dd067a 0x1e821b8c6390683) (w 0x123425a8615057e 0x155c53c83471042 0xd0c2c8837111e6 0x1d0419e845311f6)))))) (q (q (q (q (q (w 0xd0431889951446 0x77c0ec81dd11de 0x15bc2b68bf117ba 0x2f74341433d97ba) (w 0x77c0ec880c8683 0x54c428437183ba 0x216431788730af6 0xdc42da88d3067a)) (q (w 0x18b4406433d8fd6 0xcf40ee81df03b2 0xdc60f18cc2867b 0x2762172c2b705c9) (w 0x260c0008453822a 0xcf4470856f0ada 0x165655d865c8af7 0x36e22d4c33d0cfd))) (q (q (w 0x20845d488fb068e 0x2a1424688b1199e 0x23841a185a91292 0x2f744ca8a23067a) (w 0x2e6c0a987ea8687 0x1c0c27783430d2e 0x77c0ec8bdd1386 0x232c000434383ba)) (q (w 0x15bc2b68983188e 0x1faa2b6c33d11c2 0x258c2b68859125a 0xcf44708bdd0d06) (w 0x15b60e6846710e6 0x6ac20086f911dd 0x77c233856d1162 0x23845ee81dd03b2)))) (q (q (q (w 0x18ac47981cd067a 0x27d42bd8b1c8357 0x230c2d4831b0562 0xd0c32182f10356) (w 0x15c42b989c30d6a 0x2f740ee81df03b2 0x73431685b510e6 0x2f74058862b11e6)) (q (w 0x77c0ee81d9101a 0x6cc05641ab88d6 0x3b458d8c8c815b 0x1b3440a41d980fa) (w 0x77e4bb808703bb 0xcf6318863b0881 0x12343af840f0e31 0x2f744ca86e708e6))) (q (q (w 0xd0e07684190fc6 0x2b6c4b08b130fe9 0x11cc23b848d068e 0xcac5ee89950dce) (w 0x1d7c0d587e30832 0x3b43f383550fe6 0x5661a18159021a 0x56408ccddf0231)) (q (w 0x32408c41598192 0x32438b89bc8233 0x5665ee80b102b2 0x21c0588839131d) (w 0x1b1c23f8bdd0ebe 0x3240ac847b106e 0x21c4b083ee82b3 0x20cc0e382328687))))) (q (q (q (q (w 0x20dc064832b011e 0xfbe5ee80b108f6 0x11060cc817d0bf5 0x19d21f7c3ef07e9) (w 0x2e5a235c92f02a6 0x11ec41b832b1072 0xfbc5ee80b10192 0x71c11980928adb)) (q (w 0xcac2b680651066 0xfbc23d88370192 0x2f745cb80b080cb 0x11ec41b832b0127) (w 0x19406489e30192 0x15be5ee8a968adb 0x15b40328087054a 0x15b61f7856d00d6))) (q (q (w 0x23a44718591127d 0x78c55886250002 0x20dc5ee856f1a82 0x1034217845708f6) (w 0xcac1f9840f12c2 0xec403280870ada 0x34ac0d583ef00d6 0xcac23d88370ada)) (q (w 0x46608c80658192 0x2c45ee85ff172d 0x3b45ee8119021a 0x4660ac80c90656) (w 0x164c2078acf16cd 0xcac32d88030e0e 0x621f7c1ab0192 0x43438088151992)))) (q (q (q (w 0xcac08c81a507de 0x6ac03281590192 0x18402c844080cb 0x17c034817c80b3) (w 0x1940358ce680c3 0x1860d880608233 0x37ac5ee81190161 0xd0a032c06517ba)) (q (w 0x7cc63d41198356 0x7ce0d78aa482b3 0x10641a1cbdd06f5 0xd1c076833d06ae) (w 0x196032847f0192 0x33b219ecd791225 0x327408f43ef806a 0x11065ee80650192))) (q (q (w 0x32419589611b11 0x6ac220842f08fe 0x32404780188adb 0x43c2b68bdd0162) (w 0xec400c45718882 0x324087857107ea 0xec62b6844108fe 0x20b22b6c5b90469)) (q (w 0x1941d8811707de 0x27ec4ac43b18192 0x20840648065022e 0x110423d847f0762) (w 0x15c62ff83f287df 0x15ce4108bdd13f6 0x15cc3638dd70161 0xfbc087897717ba)))))))) (q (q (q (q (q (q (q (w 0x11fc1d880c901da 0x20021d8c44108f6 0x18ac4c843ef8c72 0x15ce22080c9021e) (w 0x11ac5ee850d10f9 0x10643fa88dd01da 0x45c01783f50726 0x11fc06480650ae6)) (q (w 0x772286c62b0882 0x15ee32d8573821e 0x32422085730a19 0xec4597850d0cb6) (w 0xec631b844108fe 0x1b1c40a86cd0329 0x324076807d005e 0x2f744b2867907ea))) (q (q (w 0x2f746f5844108fe 0x1436274844108fe 0x1b1c2b9c02f16c1 0x1104286847f0192) (w 0x16d43fa45a98762 0x92464587da8b73 0x16a42dc89e50bc2 0x1fb44ca872d0832)) (q (w 0x2f741d880650fb2 0x10bc4b0875e8b53 0x11ec4cc81ab0656 0x110419585a908fe) (w 0x7cc3178a148b7b 0x1f743f489fb0fea 0x45c0fd898f00d2 0x11545ce8b89006a)))) (q (q (q (w 0x16f4410856308b2 0xcac07685a91332 0x11fc23d80650192 0x16a628683b10882) (w 0x16f6429846b1091 0x11ac46d82b71199 0x162c185868288d7 0x268a235c5bd08d6)) (q (w 0x7ec10045bd994a 0x16f20fdc03513da 0x1a40f981fb020e 0x29844fd808707ea) (w 0x2f745c48035022e 0x3242d4806501da 0x116419f83b10ac6 0x11ec23f882108aa))) (q (q (w 0x8d201ac50d0882 0x2c404781fb8ce2 0xd4286847f17ba 0x3042100c3b10882) (w 0x20042ab89950492 0x2a643fe87090dbe 0x10645ee82010766 0x11fc410833f0192)) (q (w 0xd45ce850d08f6 0x1941d885630882 0x19ec03e83f4806b 0xecc2d480ed17ba) (w 0x11ec23f8821067e 0x15ec1d8850d0882 0xd464584410192 0x2f74645403597ba))))) (q (q (q (q (w 0xece2da887c8403 0x15c60768bdd0ae1 0x25842bdc5b50f05 0x15c40d5842f0656) (w 0x110423f80350b52 0x17c09a83448ae3 0x258404381190756 0x15c40cc89770356)) (q (w 0x3241958007022e 0xd4217847f00ca 0x15cc00c40358882 0xec4286847f0192) (w 0x2d8202fc441006a 0xd402f882d011a 0x110423f83b10a1a 0x17e0468018806b))) (q (q (w 0xfca043c0c9005e 0x21c5b081198a8e 0xd4220847f0656 0xcac08c40878356) (w 0x21c05841198356 0x30541f7408797ba 0x20441c98c490332 0x106452783a907da)) (q (w 0x1b1c03e844108fe 0x32401a8087005e 0x172209ac1ab0656 0x4d420383e70c56) (w 0xbc55081c703a2 0x110423d80c90656 0xc2a09ac087006a 0x1a0c0588b1d0332)))) (q (q (q (w 0x1c3c3fe85e50a9a 0x71c0e781d103a6 0x3240768bdd0d8e 0x102c51c847b00ca) (w 0xfcc0b7845707ea 0x11fc09a832b006a 0x60a0e7c1ab0882 0x6640db883f1546)) (q (w 0x85c03d8bdd0a9a 0x28e42078a9d046a 0x5bc22b84590816 0x2e7203dc1ab0656) (w 0x1c7c0b8807b0ada 0xfcc1e183f50d46 0x4d40e7810f0162 0x3245ee8833010e))) (q (q (w 0x110423f847b00ca 0x1841fa407b806a 0x11aa02cc0590bf6 0x4ac4d8875f13da) (w 0x116422b80590a9a 0x102c207816f1472 0x4641f9839300d6 0x45c416808f131e)) (q (w 0x11fc01a807b000e 0x2f74032844108f6 0x32420c832b01da 0x10f41c140358356) (w 0x33b405840598876 0x12bc4ae406197ba 0xcd2032c1ab08fa 0xf140c0406b887e)))))) (q (q (q (q (q (w 0xcf430a407380e6 0x21e0d5834480f7 0x267a058c1ab1339 0x6ac49c40c98356) (w 0x4ae0d58a2a8233 0x299a09ac1ab145d 0x6ac4ab416f8356 0x73e0d5895c82e3)) (q (w 0x28ca10bc1ab1539 0x6ac00a42358356 0x460d58010802b 0x2cea005c1ab0015) (w 0x6ac48e430b8356 0xea60d5850a868b 0x2c321d5c1ab0991 0x6ac28b43b18356))) (q (q (w 0xf9e0d58a72878b 0x4721f6c1ab12b5 0x6ac5d5411d8356 0x101e0d58c0687df) (w 0x2f4a205c1ab1471 0x6ac63e443b8356 0x11060d58c88887b 0x33c2235c1ab1451)) (q (w 0x6ac3cc447b8356 0x13260d5851288fb 0x327a285c1ab1991 0x6ac096450d8356) (w 0x144e0d58602825b 0x2c0a28bc1ab1479 0x6ac16645478356 0x15b60d58b18859b)))) (q (q (q (w 0x342a0f0c1ab03c1 0x6ac65c45718356 0x16a60d587b28ae7 0x340a2dec1ab12c1) (w 0x6ac5c145c98356 0x180e0d58d468bb3 0x1d0a307c1ab18fd 0x6ac12746258356)) (q (w 0x18d60d58db2849f 0x2dea12ac1ab04a9 0x6ac55a46758356 0x1a0e0d5880a8cff) (w 0x3432139c1ab04e5 0x6ac68446878356 0x117e0d5845e8d2f 0x5221e7c1ab079d))) (q (q (w 0x6ac01c41498356 0x1a8e0d587cc8073 0x26a288c1ab0a21 0x6ac2c9409b8356) (w 0x6ae0d588348b27 0x261a364c9b31255 0x67408180471246 0x48c1be81248d9b)) (q (w 0x1e2c1f04123877a 0xb14220803086fb 0x11e45dd444183b6 0x2b1401a8d688dc7) (w 0xc8c1928a1a8e1f 0xc8c1908dd88e2f 0x1c5a38fc7dd0e33 0x12cc3874717984e))))) (q (q (q (q (w 0xc8c18f8c788e4b 0x221c54587188e87 0x2f7431888650706 0x1bdc38f47198fba) (w 0x226238fcbdd12ca 0x1784120863914c6 0xc8416b89950e5a 0xc8c001888f064a)) (q (w 0x1c5c432400397ba 0xe5ee87190006 0x2192288c5110a91 0xc9461847178e3e) (w 0x20ba38fc7190646 0x22843c982cb172a 0x11c43a180ed092e 0xc8c18f88830eae))) (q (q (w 0x33ba238c0031096 0x8e4417474385ea 0x288c03e857f03c6 0xc9418f89950cf6) (w 0x222c3ee81a517ba 0x25aa2bfc0ed112a 0x1c7c4ca823d1446 0xc9418f88950afe)) (q (w 0x15fe001884b17ba 0x26ac4e780ed0bfd 0x1c7c099823d0416 0x6945ee83250642) (w 0x222c001884b0fba 0x2e522ffc82f0afe 0x163c6b286150562 0x1c3c5d7848d1bae)))) (q (q (q (w 0x1c7e0fb8b9d06ca 0x222c190831f122d 0x22846b285808ea3 0x1c3c5d7871f1bae) (w 0x1d4443f8b9d06ca 0x1b54374873f08e2 0x178439787310e52 0x1c641918325047a)) (q (w 0x15fc41781f71116 0x17fc44c80031096 0x258c67e81948647 0x44c03186b28b03) (w 0x1604375847117ea 0x2f7419189ab01da 0x7dc44587dd034a 0x15fc41780031096))) (q (q (w 0x11c60fb8cfc8647 0xd9438784ab039d 0xc7c38889948957 0x228444a8bdd064a) (w 0x17fe31788a48aff 0x2294315856302b1 0x20bc38c857f0bfe 0x1daa2bfc0031096)) (q (w 0x15242a682390132 0x158c59380c9005a 0xc8c38c831d0c56 0x20bc001884b03ee) (w 0x4ca001c57f114a 0x18dc44c89511962 0x20bc1928321063e 0xc44a88650612))))))) (q (q (q (q (q (w 0x17fc38b88870e32 0x11040f8850c8007 0x7c623c836c8133 0xc2603f81510325) (w 0x3be00180ef0285 0x263423485e91655 0x18e42b14143974a 0x101c54f431d8c62)) (q (w 0x1e746ce87e6863f 0xd1c20c84868643 0x9b2191c5790bc2 0xc9621b848b06ba) (w 0xdb640186830e0d 0x10c406c44418cb6 0x15fe05c847281b3 0x17fe3ef81a10f29))) (q (q (w 0x1652359c0170f71 0x13d42cac003062e 0x6843fa44f585f2 0x69e0d388248dd7) (w 0x87e10f82211125 0x2c22110c0ed07d9 0x124c027814d0046 0x11a433d89a306f6)) (q (w 0x1aea1bdc0030842 0x136c270804f134a 0x126424889af0fae 0x12465ee80030842) (w 0x6f40e1866f1031 0x2f745fd87f28cdf 0xc2467185308d77 0x252c4a4867907fa)))) (q (q (q (w 0x1c465ee800312ca 0x14dc29883770d35 0x2afa38bc00317ba 0x328c66b47198006) (w 0xa6c33b81908e3f 0x2da4512429b97ba 0x1c3c25d88e68cef 0x1de410381388e53)) (q (w 0x81e06a84b50362 0x2f743b183d91295 0x1316262854687b3 0x2f744b286d706f9) (w 0x12d4242437d87ee 0x29c04d80a48e5f 0x131434b409b881e 0x15342878afa898b))) (q (q (w 0x6c4262850f8aa2 0x1cc60858484898b 0x6520c8cbdd0321 0x2f740c9419597ba) (w 0x65e5ee81968327 0xc6a14ecbdd0539 0x2f7414c431b97ba 0xa7e5ee829e8533)) (q (w 0x294a33dcbdd0cf5 0x2f744a4475197ba 0x1dae5ee898c8eaf 0x251a3accbdd0eb1) (w 0x2f744ca477f97ba 0x191e5ee86468f17 0x194a3a5c0030e95 0xc32a46538006))))) (q (q (q (q (w 0x1e3e0018ae08cab 0x1af23c9c0031641 0xc36146bd8006 0x1c1600187048d87) (w 0x1a02362c0030d89 0xc32446818006 0x1936001864c8c93 0x268a3ccc003132d)) (q (w 0xc1d247a197ba 0x13de5ee84f6874b 0x2b223d9c00315b1 0x2f744a547b98006) (w 0x1f760018bce8f9b 0x19723f5cbdd12a1 0xc0a0465d97ba 0x1f5e5ee87d68283))) (q (q (w 0x33323fbc00319c5 0x2f7450e47fd8006 0x170e00185c29017 0x287a27cc00309f1) (w 0x2f74518481597ba 0x56e001815a902f 0x1226acbdd09a9 0x2f743fc40058006)) (q (w 0x2f744ba47f98006 0x207e5ee881e9057 0x6a2417cbdd140d 0x2f743a741a997ba) (w 0x1d4e5ee87528e9f 0x25520b1c00302c5 0x2f7454a483397ba 0x20de5ee8a56906b)))) (q (q (q (w 0x1bb241ccbdd1735 0xc24f46ed97ba 0x140e5ee8502893f 0x8fa13ec00304f9) (w 0xc4211fcbdd0006 0x2f7454743118006 0x12a600184a89097 0x1bd23c6cbdd0f19)) (q (w 0xc1ff46f58006 0x4ce5ee813287ff 0x2efa37ccbdd0df1 0x2f746a2485997ba) (w 0x1d8e5ee876290cb 0x2bd2439c003173d 0x2f745d2487f97ba 0x221e5ee8dca9107))) (q (q (w 0x2aea445cbdd15c9 0x2f746ae488f8006 0x224e5ee8b1e9123 0x14fa44acbdd13bd) (w 0x2f746f4453f8006 0x22865ee8d8a9133 0x22960018bdd1459 0x37f22eacbdd0ba9)) (w 0x2f746fc48b197ba 0x1187 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163707097185),(1,67),(2,143611321533501596293037899782),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,80274013634694),(19,119309226369078),(21,1121523315909451977),(22,139104932798630),(24,1121499123901980838),(26,14161666199),(27,123709487775768),(28,68010231782592303374811250),(32,65289410570967669760229511),(35,1441184320109928477),(36,896308694488260742),(44,117661972979858),(45,544759510679549847462585991314),(47,7637740256724490731654),(48,13892894855),(49,11745411211),(50,8006855315719552426126),(51,7896138809287613046923),(53,66801195282514881545879698),(54,936862535705043083),(56,113809922727967),(57,507612241893141447603477659787),(61,931007081019835672894481694776),(65,569518312461471699435135221875),(67,116561924391106),(73,873778601589293190),(75,65288783350142316842197135),(76,9187320822454533054599),(77,557135586747643543626013876366),(81,7674777876003038527624),(86,1013430327178403985),(87,16980574298),(88,9335065925025665384601),(91,13651108582383788711955),(92,2028471242300489109506482273075206),(93,916177787583101432530488442964),(95,544757697290793403921059741836),(98,136354475212833),(100,1139534415615557826),(108,64987621918987124745617555),(115,981902925864427635),(116,534854175943384603354314457224),(117,296761785104262134830914751935056557793395),(119,15089589791725851959306),(120,981904030141407347),(131,15033663521),(140,977399330331181209),(141,117659959230615),(142,98968060395688),(145,209530010150096005081521412084636491548285924710367238),(149,995413729243439254),(150,75263638847072421918392459),(152,203417369329699),(153,58830449360938),(154,1013429227600052418),(160,15089589791726120427526),(161,5050604745024574072056989551575062),(164,1013430325701976209),(170,1139547609419407541),(172,74961924229784845294100595),(173,1825612476385536330874805383479311),(175,114363102224523),(177,3689785713937504026653),(179,111829881547431942942285874),(181,119857237680263),(182,623988277582909994478114914452),(183,69822624230189585816412306),(184,1117019716349132998),(187,1925234),(191,12618036865563303231567),(199,76171514150219770190430323),(200,1288047087694594070),(201,1288047087694594062),(202,1288047087694561294),(203,1288046537603203086),(205,1008892088638775327),(207,8043600154838469697559),(211,1441184320109912089),(212,7600761203479599087704),(213,64987289796530653948436616),(214,86441110967249853172858887),(220,554647918240342955445009350790),(226,873790146729820294),(227,873792345753075846),(228,873796743799586950),(229,124804368777350),(230,2072666),(231,977397681265098894),(232,873793445264703622),(233,873797843311214726),(236,1288114715713724478),(238,1008886590141939745),(239,8265073670418691309601),(240,810744151738220686),(243,161631833481222),(244,161635054706694),(246,96218610016391),(248,65894464010804413272228039),(249,66496713050082214595928203),(253,70730204160225930347069582),(254,8486488680436113793171),(255,1035927981128999046),(256,13893066891),(258,67707446794695515482570784),(259,68010010214469245141696659),(260,1117019716349010086),(263,9774940824157369249809953751065190918939457241098),(264,163834346430474),(266,113811198943371),(267,9187577553475373555912),(271,15771984011),(272,1040449725315268631),(273,1053944578930204810),(274,123709555343393),(275,1067481767030939814),(276,1116994972370288697),(278,8707705472140105195665),(282,1121520016837673154),(287,2028387053913787259697558139781126),(291,118207970197537),(295,9335174021313199620256),(296,136129065463146919049809389030130734678022),(297,413),(298,9187491965286881665169),(299,968375087236817043),(300,100617462112370),(303,6899906541816393212043),(304,100617327632498),(305,950359589014364275),(306,116010826260627),(310,8486470661086043594866),(313,8302030243050049241230),(315,126034796609696959604080660),(317,1049465170840576134),(318,2028389531003455741867140741021714),(322,9187523502580377649304),(330,428),(332,1396146674501828646),(333,16926990841650492131721238),(334,1396146674501730326),(335,1396146124410372118),(337,103367400792108542871592982),(352,1139547610358931637),(353,55315034689386229911437448),(355,65288746528717261354746001),(358,1121498023584948377),(359,217903744076348815426325757966),(360,9335174021314005098704),(361,1116996623853338792),(367,7505387856700126030729720984199195),(368,1414163272303001642),(369,70125962498741015371522135),(370,4464548962834483437600),(371,8265069186606581661750),(380,3689623566208507068444),(386,136129065503743931046839593349617379590150),(388,86441553765685858700353547),(389,1121515618656944322),(390,16617317566374688576548916356272373792),(391,10551947470165694996494),(392,1012721392360838498943123038222),(397,175925887434784),(398,1859771),(399,75263934296753965173850257),(400,67705454140997294266515482),(401,61484056442545548688442607980019204146),(402,8486470658337264525426),(408,7505046216381890213544543218491451),(410,995415378846400626),(411,1035949424760234190),(414,1135043460573347929),(416,432),(417,47834259308566),(418,121510599205058),(420,3579060206902842753046),(424,103375480398456633684475911),(426,1035928528602734689),(427,14362820694),(428,14462706763836066160646),(429,827042477460455760500823244872),(437,1040450275608289415),(438,1013428126678712353),(439,1035941177416278150),(440,11437733474670207229983),(444,6863017558368448749683),(445,156546838408197013808908361227100949307414),(446,4239271222677328702707396220436494),(447,4746653365566915461945483857084550),(449,1794162),(452,1135044009322422387),(453,136903225057464),(455,63779392733266),(456,1053928081825472543),(462,12765556771658379026443),(464,12765628834200420605963),(465,32989308600346),(466,3813882065300745560858799776979029577131376671),(468,995415927595483293),(469,1121515617918664857),(472,8302007725051442905245),(473,12483182650),(474,1053962173398212746),(476,1630361895557537869),(479,968391028141899890),(481,113813212414094),(482,1139532215182966941),(483,1693419988130267169),(487,68009752072643853159637133),(488,1013429225384730678),(492,29319698144468330805903375),(494,1504246261309063238),(495,1504246261309063182),(496,1504246261309030414),(497,1504245711217672206),(498,117659959230487),(499,968387729405624455),(501,544759813907237043329574289551),(502,1040449725315334286),(503,977399330801049742),(511,1837523629186359375),(515,1013426478418247825),(517,121510196502728),(522,68010047288128318844698768),(523,8265136754352538648718),(529,7018560560291902968517783527350291),(532,343),(533,12470512451469814947858),(535,118211795902578),(537,74961924229789240857280646),(539,118211661160562),(540,981902380739747955),(541,98967791960232),(542,842273747646120104),(543,981901281160478835),(544,118210520350753),(546,1116995523670302840),(552,1932087675817869326),(553,7932937721842857205875),(557,1121522765885251784),(558,8634044614227690414194),(559,626468390340758509767516987537),(562,73752592536779443454320793),(564,4243161012903638188054),(565,995413729243398294),(567,104576326557677773400432651),(568,127005875363855),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(573,75263934301253165546471581),(574,1013430875457790097),(577,7969961829224621981831),(584,31608697296444705490859237808514012121835503763462),(589,846825948315481241548315213846),(591,15052993577442018426905),(594,126450683093025),(596,297135835857889432578000748568),(597,1040455223410811022),(603,1282428977981014572093470082025969995745591327),(607,1139534415279685789),(609,103371201177185291808202822),(610,1013423728632242329),(612,9187491972985744785565),(613,118210990121095),(614,1008925627905581208),(615,5030617005654120920731282910216344),(618,436899197472727065),(621,1558296054712647754),(622,856683826994317094600625569815),(623,1558296054712582170),(624,1558295504352788506),(625,1013430876867133593),(626,11437733490063571353655),(634,2028481148238950134661968382296098),(635,4243215057748501389391),(636,15052993577442286829597),(637,29319845736439718850330655),(640,8486475169637500330190),(641,4543799548086983461980589080707103),(644,66196547657538609962229900),(645,1013416579323601041),(646,98967590625448),(647,8302007724501284159645),(648,76473192207307014848250063),(649,9187491979034602627275),(651,1013431426891710658),(652,123159127375905),(654,123159932780577),(655,481935743771099215),(656,856725235101792191927217176635),(657,1040445325121503367),(658,12987052816778052313120),(659,53330340937759),(660,12618090910408166268998),(661,12765628834750780792858),(662,12765561280206010277919),(663,12322888959833724805134),(664,117269494288334069109948482),(665,104581381609640746624172124),(669,1121514517198987417),(670,1585320401323098144),(671,8276094658304262991257186722897949),(672,1585320401054597152),(674,1013412181545558074),(675,1013431425616593053),(681,12214255649),(684,194620672491619),(685,194621209362531),(686,194621209395299),(687,15705358563),(688,111834013960417611940257874),(689,15705333875),(694,4482892891504940055132043203412104),(695,11409866894),(696,851283145655648413),(697,1139534413803233425),(701,1179762),(702,824254950284402785),(703,3813563557349565451057300626683036591835922438),(704,130872677081341031656710166),(708,1121523315976560841),(709,1116994974383554617),(713,1013428676434567313),(714,247617327702780955757522616354),(715,477436539572674570),(716,4427691511731091570722),(719,128108541313192),(720,32989040082969),(722,1612348596895367238),(724,616563661100750439529527705794),(725,7637875372410832822414),(727,569518308771681508285745709098),(729,11806898094157930905656),(730,2072690),(731,118761685377159),(732,933918),(733,129206240796814),(734,954878033860771985),(737,490950639741468744),(738,12214747190),(739,941344690761965702),(740,9187491972435988947089),(741,123707273224246),(746,554663031952743786333545431062),(748,7933054828628583522439),(753,68010121084111809313636467),(754,1121530463070650568),(755,13892706334),(757,7896026202248860622902),(760,856725237389638849465598566430),(761,1675405039931916340),(762,9335174024060434964594),(763,9187514500331140194418),(764,9187496482082192269426),(765,10470162465),(767,13087473697),(769,8633913996644156039340),(770,9298262513267900473459),(771,29319845736435871566487583),(774,859166961513258265664530341919),(775,98967590600871),(781,4462655061344409536269463927890072),(786,76473745605125626037657794),(788,1277985),(792,1532018),(793,1013393482733314071),(794,9187523507529656582328),(798,1135035763589070963),(799,93698613726890970654892070),(800,9187514500331140137155),(802,128657893703713),(803,424),(804,1751918947952836614),(805,8486466158039661658246),(806,1769933346462318598),(807,213311967100962),(808,34458075482583139919085586),(809,1823976541990764550),(810,1841990940500246534),(811,224856839192610),(812,3449143),(813,15033630753),(814,53332488618016),(815,3547451),(816,62266542601553249435058208),(817,16644530296),(818,16644792440),(819,614083246406513842272831848534),(820,118477903405421912725274630),(821,963870379506655255),(822,3514649),(823,1612415116274950179),(824,8634058125027579355278),(825,3383583),(826,69823546711526053099217038),(827,579425761895389517357620773002),(828,3514655),(829,17594266599438),(830,216060746170402),(831,68009715179163952547569809),(832,1769969634775760968),(833,1013428126678753425),(834,222108060123170),(835,8302025743848804311234),(836,162184676409378),(839,450391852064268298),(840,7018540699151880886181826398527519),(842,8634112156672665083962),(843,8302025738899793641625),(844,2332724718724998253256490438705158),(845,3948013103325702045758),(846,3187015),(847,846826250805483333048840445974),(848,9335034399825521754145),(849,66196437188766992375718027),(851,3547447),(852,6490985159134728991235024645242912),(853,2629947),(854,3416379),(855,1117005969499996217),(856,3689623566208439959580),(857,15033983009),(859,3547457),(860,3252597),(861,9150021957557917319198),(862,1787984033285242952),(863,3285347),(864,3318099),(865,1824012830304206920),(866,1837523629186318408),(867,80273610948638),(868,6288161063098064325695458599387167),(869,10551929453568162258958),(870,3209999211993493659677),(871,4243192540849809039422),(872,119857237147681),(874,3481935),(875,3514703),(877,282280555275775397087943393298),(878,93702598165050352866877490),(879,1035908187906162790),(881,1035947225468428422),(882,85772107784223),(883,3449175),(884,3514711),(885,16911704089),(886,11806956645352944926752),(888,7674606730971398152332),(889,981897974974726225),(890,15052993577442018517068),(891,3514715),(892,3948067152569081397327),(896,5756041752418271371295),(898,1747451636638908488),(899,10201727009),(900,1053922586415644778),(903,127008090284239),(904,16617317566374689056132723329823137815),(905,11585073225236054728730),(906,7505070978810781986970028349177906),(907,960673812940915499691307376719),(908,2028456387322359838346022978994186),(909,3416427),(910,3481963),(911,6863017558367844589683),(912,10551929453568162258970),(914,1121523315909517519),(915,103915594293390),(916,8523413693780991352947),(917,3416435),(918,3449203),(919,1013428127752462486),(920,972895731106128019),(921,123708548259985),(922,10551974509357457203214),(926,68010231737543660301041803),(928,3449209),(929,1414162721943052317),(930,65893320177481930640719886),(931,108207347195519275251580986),(932,396364600662482975),(933,14942407690241203429452),(934,50780788066544879878111366),(935,53332220174368),(936,10551929440923711389721),(937,544988887131815968),(938,1117006518786801784),(939,53332488683552),(940,27506272499040244306853919),(945,48384350666774),(949,30790016974870),(952,14362787926),(956,65289927079803932852248712),(959,66528238829624),(965,420),(966,409845160357371918),(967,7464226347673656477517067024203848),(969,30226576990133590396829724),(972,1012735900393213761052850970642),(976,17594266632214),(979,777461105199692869803893530679),(984,113256207884318),(985,14942272545964605792262),(988,15089702383366206349318),(991,1666466566462398514),(995,85767141728284),(998,53332220182560),(1002,11585257889863207108638),(1003,409871001766641678),(1006,261232419095527430),(1013,517972787932479526),(1016,9298280537014675341427),(1019,14351814606019314769930),(1020,36574212364917082023460896),(1022,14351832620417824284678),(1024,837749804301860922),(1025,10470228001),(1026,9187460451637516640371),(1028,7600900817820719300686),(1029,517972787932512298),(1030,138550546104488),(1032,981864992377716826),(1034,319503),(1035,436899196801646618),(1037,138548934352927),(1039,66527366414392),(1040,8043753311868605218931),(1042,1441184320109936669),(1044,1139547609419415666),(1045,1135033558055452728),(1046,174),(1047,66527433523256),(1048,8523377665534265466995),(1049,50583642456090),(1050,86445058993852977741291542),(1051,86446239720617418101612566),(1052,517964540790104090),(1053,927841585306673206),(1054,1013428126947156118),(1055,136351656902713),(1056,579421832554398342737652990090),(1057,981902930294153331),(1058,1121523314097250473),(1059,14362001441),(1061,463919145969901590),(1064,517946946456313882),(1068,24181431311140196295327758),(1071,972895729294139506),(1074,1008859095236821014),(1077,9150593984536695742522),(1081,2877845207782632013830),(1084,9187519000082476769395),(1087,55617339480852335115362330),(1089,63779392602162),(1090,14497112150),(1091,6715263409007521685530),(1093,4026990624),(1094,4464575989931483578424),(1095,3689785710090689871906),(1096,544999332492271641),(1097,409860003831472142),(1098,86446239720617418101612558),(1100,86447494243346119154917408),(1102,6863013045421294633075),(1103,76171514150217021142925427),(1104,70730425516595134570651674),(1106,123314123386406114666217497),(1112,18438295717155610491609113),(1115,9298280537015010918515),(1118,7261716727097430492021553269260367),(1119,11806461176817912307744),(1120,1666451723256750181),(1121,409868250168680467),(1124,76171514150199426809127027),(1125,113811735830663),(1126,18740527172059267785285654),(1132,76171514150199426742018163),(1139,9150625516333104226419),(1146,8302016736099458162803),(1147,7785363769252576936051),(1153,569518312498392242719450267763),(1156,856725237389638826925274415130),(1159,9187460449436949430387),(1160,981904029939548275),(1162,1504255607157866510),(1163,1504255607157899334),(1164,11745321099),(1165,196819561537571),(1167,113813011112078),(1168,7158178969948368552070),(1170,708163969013839111175342243872),(1171,1117019166458323040),(1172,16617195854583186365523331486006263823),(1173,11437373169657520209951),(1175,10551947470165694996502),(1176,86447346669393527331102742),(1178,932357836364963985),(1179,8264979067335235330075),(1181,13892706439),(1182,1585320401054597151),(1184,8486484160886587252763),(1185,139103053250593),(1186,1013428677307007121),(1191,3481959),(1193,1103501769634365555),(1199,10551974489564368805902),(1201,3547423),(1203,94909974516707936260407322),(1204,1121523865665069209),(1206,69521389070625237620080840),(1208,1504255607157899278),(1209,7158178974346951868550),(1211,15033565217),(1212,532372856547274895651708911754),(1213,1013423728900579470),(1214,1396182408629731366),(1215,571983612963129055019895357466),(1216,118211527385238),(1217,1044962122311065775),(1218,1121523864993988761),(1219,10551803340134145040406),(1220,3514721),(1221,707150362641645626),(1223,932356186829086859),(1224,138548264124550),(1225,30226244885683271100694562),(1229,32438948806682),(1232,76472860107331154563776590),(1234,1504253408134668358),(1235,36574249186331140179812377),(1236,1139534415279661201),(1237,1040432131183337622),(1238,9150593984536427307062),(1239,2028466290842674116885172300431366),(1240,1121530462063755417),(1241,1117015865104793657),(1242,986407080079843475),(1243,13960339651),(1244,129205167055014),(1245,14430003350),(1246,127005875363982),(1247,3579064710502268796942),(1248,3416411),(1249,3383355),(1250,1035945575462789254),(1251,6937391256114866212516770131591240),(1252,846820508149536170096906715158),(1254,827014676446789737160865398798),(1256,86441553801710807428620317),(1258,138550948626493),(1259,1035930179346415677),(1260,6863013050369096867955),(1261,8523413693231168610470),(1262,15503745190),(1264,1612355193964904486),(1266,1053905541636317214),(1267,6863013050369298194547),(1268,8634112177563386011744),(1269,8265123215508995563547),(1270,113812004266123),(1271,972895731307700371),(1272,118211795427475),(1273,1035930179346415643),(1275,113259898847265),(1276,7674566196924947480715),(1277,123159598211216),(1278,1040445877024596103),(1279,770203506942501000),(1280,123709890822174),(1281,118761685803158),(1282,65289669010057027776749704),(1284,102816082665614),(1285,32989308665882),(1286,1103484175300837491),(1289,83568722632727),(1291,96218408665131),(1292,136352528539703),(1296,1013428127551529110),(1297,3449191),(1298,1040449725315760270),(1299,15436832870),(1306,13208413755560050876454),(1307,109412029908202684592807978),(1309,1540340479806816278),(1311,846820508149126327687409426454),(1312,9150593986729276547159),(1313,8486326530506415587462),(1314,123709555318944),(1315,127005942538415),(1316,1121530462734835865),(1317,1135043460572840025),(1318,119310837670039),(1320,11409686670),(1322,100617461899411),(1325,2028466291749516060052333485178886),(1326,1121520016703504534),(1327,1013428677710037149),(1330,708171223601909577270332014624),(1332,409860003831472150),(1333,62871522074282909435568268),(1334,1040449725517127830),(1335,1121530463204606041),(1336,262466865186225991416331493382),(1338,15034179680),(1339,26296202859679909463449626),(1340,1612355193965133894),(1341,1396146674501828630),(1342,1657384043480358991),(1343,8486515704233438339277),(1344,968382784086392978),(1345,27808651550416138681237526),(1346,1585320401323024416),(1347,13892706443),(1348,13651113095329265180691),(1350,517946396431958042),(1353,1292580927314640918),(1357,8486475169637500305608),(1359,1121520017039089872),(1363,4243237584543737692202),(1364,14497276099),(1365,52896887902251792209158279),(1366,70730646877534465519370282),(1369,11437526324480712302630),(1372,4462635249165255837419295248351370),(1374,9150548933144977547322),(1376,12322888965331752706122),(1377,104579868404599722252656671),(1379,579425457376087913271931486236),(1382,579425458482892557694504747046),(1384,123708816728209),(1385,16617195862012035748447704936427544591),(1386,3022907),(1387,1121523315976626377),(1390,139099966374054),(1391,12986944727088460570656),(1393,1049465171444301974),(1396,136901546647641),(1398,10551803340134145040398),(1399,1049462422799835304),(1401,873794546387083410),(1404,1666466560019808338),(1405,1013426478418354370),(1411,15975272211790069809183),(1413,65289853522512868277403784),(1415,34458149440711615975153682),(1416,113652751966364216383438932),(1417,1139547610359202005),(1418,972895730301067417),(1419,1441184319908610073),(1425,118207567044679),(1426,1630361895557636173),(1428,247715023680618510),(1434,118761684885527),(1435,62871780292669494613074056),(1436,12618090908207934595091),(1438,788210208870621214),(1439,8560329705974532849870),(1441,86441553801713007995387935),(1442,112443752355270242096283730),(1443,113648177664786774172270688),(1445,1035941169831927838),(1446,111229698818180833809653831),(1448,842273746773524627),(1449,927825092632256536),(1450,1585320401054588960),(1451,62569069307998211073687698),(1452,1121520016703463627),(1455,13355924648406880313355),(1456,8634058125027579117706),(1457,1040449725315375251),(1458,139101912785034),(1462,1013430876330262673),(1463,28723388447),(1464,113811198886033),(1465,128106460790951),(1467,127005338452137),(1470,8265118744350733107257),(1471,96218677100583),(1472,11745214503),(1475,10552672637127210827790),(1476,972895730300936330),(1477,58639802162356030840946826),(1478,873796744135131270),(1479,1040455772025577647),(1480,8486470663288824971398),(1481,70730204160208885702017159),(1482,1040432681274695830),(1486,1040455773166624934),(1488,111829918476942290041921591),(1489,15827824379233628250182),(1491,11437499272096421175334),(1494,445884951620042758),(1496,12765664862997775466522),(1497,1117019716348928135),(1499,9150638968851158327395),(1502,7932973750639742083210),(1504,100063678767134),(1506,12617969311018801094687),(1507,8043618171432042995739),(1508,8264843959344266731547),(1509,127008761045127),(1510,837768498281513018),(1514,56826413423925238221193362),(1515,98967590600734),(1516,1531934),(1518,63),(1519,8523413693231168536710),(1521,127008760193063),(1522,995415378779332754),(1524,1135030266030686301),(1525,9150566928848098377817),(1526,8264979100320718872634),(1527,12322906976431257542726),(1529,8634112154473641828406),(1530,968374537145409671),(1532,56826413423925238221193367),(1533,4464548962835691454496),(1534,842269348727054478),(1535,851283146326794409),(1537,1747451635095265314),(1538,9298172442926029996188),(1540,1121530463070388391),(1542,1053944579131539622),(1543,65289410557456870878118033),(1547,7637825846010816356518),(1550,15638143161),(1551,1121523315976298665),(1553,1013423729169260689),(1554,76473561164692741804105885),(1556,9150404799260976144438),(1557,11437526309087280939039),(1561,117112015798416),(1562,1135035755065368651),(1563,4243030392569445408790),(1564,6752183951195412414550),(1565,64986515114354246910296094),(1566,8597218685024632193230),(1567,206716307021912),(1568,1925150),(1569,9150625516330419536014),(1570,8634058125027780444298),(1576,13208386729564038815782),(1577,927827290380050463),(1578,8486470661086043488339),(1579,1135033563759697991),(1580,69521204589668203077222534),(1581,9187577528183787217063),(1582,416),(1583,4219253764885110406635521900691482),(1584,1117019716348870822),(1585,138555109982313),(1586,215507903242246),(1589,199018785882147),(1590,826973265903848965673133989902),(1591,8671005660219421368459),(1593,13355924648408021327914),(1594,927837741647061136),(1595,968375087236792473),(1600,10551947467966604615705),(1601,1693419988130259000),(1602,102816082436235),(1603,127005875363979),(1607,103367622207080622914215958),(1608,968374535332282392),(1609,75263934278737916188688529),(1610,3689592037711708176390),(1611,7674534665130150518817),(1612,8117553800061904306330),(1613,11437499272096421175318),(1616,927840490828922958),(1618,981886983817388059),(1619,7674768860558251925640),(1621,8265123242997524987979),(1622,66496823744058005826723980),(1623,13825957966),(1626,1008905284121591904),(1627,85768014356507),(1630,963872585039691799),(1633,11437373169657520111647),(1634,1441184869798633497),(1635,129205167054990),(1637,7932973744041330139274),(1640,126454038577185),(1641,65889888668765151050661916),(1643,6863017558368784269427),(1646,1657384043480326221),(1647,3763586179589405425670),(1651,113811198918795),(1652,129206509232267),(1653,8523413693231168536719),(1658,1121530462734844057),(1661,1932097572630552608),(1662,11745411087),(1663,15637995687),(1666,112443752355270242096021554),(1667,96216797241383),(1671,104576031409769848825667615),(1672,104576326629737570555781146),(1673,7018293144695921571928420030791706),(1674,1116992773615460380),(1678,819734302857355287),(1679,3357573164031870754841),(1680,927843784329928762),(1682,100617059377294),(1683,56826413324833400894414988),(1684,136351656837177),(1685,7158165463545855164550),(1686,100954604150800158440407054),(1688,8043744286519219970071),(1691,1139547610023633080),(1692,123159127916625),(1693,8043618185727237677083),(1694,66498483964537087903039633),(1695,1008884391252918305),(1697,8264983604474263158880),(1700,1139514620849135674),(1701,13893132430),(1702,111829881506892948957519927),(1703,8117288054694178029595),(1704,7018293135022669957784852675117087),(1705,113648177664765879021682744),(1706,1053962173196869770),(1707,837755302261809179),(1712,1135026965347295259),(1713,1013428127618302105),(1718,8671005660219421614219),(1719,981897980947316763),(1720,927827290380279867),(1721,8080642292017880490119),(1723,1855536378696818720),(1725,138553497755679),(1726,129204361732238),(1727,9187518998981891260583),(1728,119857236893723),(1729,968376736571383955),(1730,1612398076126617698),(1734,981886983751221391),(1735,12322888965331752706062),(1736,16912228385),(1737,1053962173398212751),(1739,7748470262960195641433),(1740,113259563843727),(1741,1135035763588194379),(1744,126034464707929516676702239),(1745,8265132240304329556001),(1746,136351656124446),(1747,65894058065325254806978592),(1749,10552181678238582693913),(1750,64987511238522682488291475),(1754,136349642858526),(1755,12322906976431257542670),(1757,108203325485547936780312655),(1758,7969808679346279465096),(1760,9335065932722649645114),(1763,856689267750810177992959418399),(1764,107212852961311),(1766,981868287690743863),(1767,71334740861516985543000203),(1768,202326046023784),(1769,1116976276444995614),(1773,104576326557677776622018591),(1774,104579573292723340455665695),(1775,13893034119),(1777,916146359718112981084990226462),(1778,136349643374625),(1779,1932092624492707862),(1782,13892722831),(1784,571993285735001815661434486886),(1785,1121520016703488160),(1786,616564264862611900152912478359),(1787,1630431714076123171),(1789,70730204146717879035895949),(1795,1121496924475826326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e0018bdd041d 0x264a298c0030a61 0xc12848d38006 0x23365ee88cc84a3) (w 0x31b234dcbdd0d35 0x2f745fd48e197ba 0x108e5ee842291df 0x1982479cbdd158d)) (q (w 0x2f74172466197ba 0x22fe5ee88be85cb 0x1d12446cbdd1119 0x2f740ec474597ba) (w 0x23ee5ee8c3683b3 0x812234cbdd08d1 0x2f740d6420597ba 0x23fe5ee8aa6835b))) (q (q (w 0x2b322d7cbdd0b5d 0x2f7436e491d97ba 0xb9e5ee82e68dbb 0x12de0018bdd096d) (w 0x1b3a167cbdd059d 0x2f7418646cf97ba 0xc091430d8006 0x48e5ee85808007)) (q (w 0x50a184cbdd0611 0x2f74190414397ba 0x16065ee86a88643 0x13d22cacbdd0b29) (w 0x2f741bd44f597ba 0x1aa60b98bc686f7 0x16a2035c06b17c9 0x66c28145a98c82)))) (q (q (q (w 0x21945e4886e8337 0x246441645038fce 0x24b603887f49247 0x1d7c499c1450745) (w 0x18c0f188f3123a 0x321c67383470416 0xe0c31b83af131e 0x192a479c9d5105a)) (q (w 0x140a49cc3af000e 0x11ac076845b0002 0x1c49c842d09da 0x321c0098087075e) (w 0x20b449a8c23123e 0x248c4968a8711e6 0x43ba446b875e 0x10b434385bd113e))) (q (q (w 0x23dc0fb89390dc6 0xfc435183a9006a 0x1c047898f123e 0x11ac1c183af0026) (w 0x11ae316863b105a 0x41c2fd867f1005 0x34a418d45038332 0x218c55989128cff)) (q (w 0x23241a086a7123a 0x78c0ff820303ae 0xe0c31b862d00c6 0x27b44c78347000e) (w 0x11ac04783af144a 0x40c549872083af 0x105c02c84ec83ff 0x23c1f8800f13f6))))) (q (q (q (q (w 0x16648c81d7075e 0x41a101c3451931 0x105e0cc874d0a12 0x7cc1f282e30ec5) (w 0x1dc400983a901ca 0x4ec04e813881cb 0xac408f81b901c6 0x105c07289d51116)) (q (w 0x247c61185bd0406 0x18ec31683f1068e 0x7bc4c7846b16e6 0x192c007806302de) (w 0x8dc02e800703ae 0x4c04783af1232 0x276081834280bb 0x13b420c87670ebe))) (q (q (w 0x246402e80590a2e 0x247c1a381d70ee2 0xebc009808f131e 0x314202cc82d08d6) (w 0x189c38f858f03c6 0x124c247879280bb 0x1b5432e893d134a 0x23e12987030c8e)) (q (w 0x652071c2cb148d 0x23f411f40e581da 0x19cc6bb411f904e 0x5be6c888ea8277) (w 0x6e62a584070f05 0x75e69686d70529 0x6e2101cb2307c1 0x1eac25a881b0a8e)))) (q (q (q (w 0x1fd40cc88a70dd6 0x1fd46bd833f0672 0x6942c988ea8373 0x1eac08c87f51036) (w 0x1e0c45381b90dd6 0xb8e5ca882c8373 0xea640f8b2313c1 0x31ca048c09107cd)) (q (w 0x253c32343af8fba 0x874416441798a2 0x11ae663882c843b 0x20b2284c1f51059) (w 0x269437a421b8436 0xa542eb8de68a2f 0xae407b88910ed6 0xdd41de80b881ef))) (q (q (w 0x184c2eb8a7a8d47 0x19e414a4613856e 0x1ff40a0815a8dc7 0x1b8c0ca81910102) (w 0x6941a486c50e0a 0x131c1d588eb076e 0x107441388a711fa 0x1c620a0c421084a)) (q (w 0xedc33d876300fe 0x1074246882711fa 0x6521a4c8bb084a 0x123409dc3d90276) (w 0x11ca20ec1a11176 0x23ac11a83490852 0x229c3d581a1083a 0xf641674349891a)))))) (q (q (q (q (q (w 0x131c0a088eb034a 0x50624688bb0692 0x1f8a167c2391059 0x7d44dc43499392) (w 0xbc0fa889c87b3 0x8e40bb83d90012 0x4541f3402f83ea 0xbe017882c83eb)) (q (w 0x9da1ecc39f16bd 0xaf42f780d30486 0x1934340867d05e6 0x1e82069c1e70d16) (w 0xd5a121ca0b0526 0x1442cb427787da 0xacc54688930527 0x740a8800287cf))) (q (q (w 0x6444af853d0a82 0x19b433c8989024a 0x193a001c0f30346 0x3c4068401d8c92) (w 0x68e0d287da824b 0x264220ec8510aa5 0x40c3ef44258b6a 0x15044dd83568a83)) (q (w 0x1e2c32c829f01da 0x16340f188010492 0x15060e581c7064e 0x20b22f7c3270b19) (w 0x1a06426866d971e 0x71c19381cb0a82 0xc9c3364425884a 0x1b8e27788388a83)))) (q (q (q (w 0x10964c8862f0849 0x26ec55484b5022d 0x1d3607682a28dd7 0x20b40e3805f1a95) (w 0x229a02fc1c71102 0x1c7451b889b0c56 0x17c0e3820b0c8e 0x17e40884250dbe)) (q (w 0x17c0e385b5114d 0x17c316899080bf 0xd3c228829480bf 0x2fd400b805e838f) (w 0x3cc14d405f92f2 0x11463398190884b 0x21ca15cc2b90849 0x92415c442580a2))) (q (q (w 0x1c4c35588be8573 0xf7c1dd865c8ce7 0xfe614a86d707f2 0x1aae2b3856914f9) (w 0xc6a36fc9bd1059 0xaee2f982bb04ea 0x20b2448ca471059 0xd4c1f148f39afa)) (q (w 0x192429843e38102 0xf741ef802306ee 0x135e184814d09ae 0x204334c64d0cd1) (w 0xc3e184830f125e 0x1fdc388849d0e09 0x246614a86790612 0x247e087803d1b79))))) (q (q (q (q (w 0x1e720d4cbe90351 0x214416479d806e 0x3a458584849247 0x24b60f1829e81d3) (w 0x1961f680650e1d 0x10625c810f0081 0x24e605383cb013d 0x1c1c0068ca70269)) (q (w 0xfe01f8a6a927b 0x21c00583631409 0x2e006807700ea 0x66464b855112ed) (w 0x24fe2a8865a86c7 0x24fa1b1c19906c6 0x5e4020493f8332 0x106006854b0a8e))) (q (q (w 0x4f409b80e10015 0x1044bb803d123e 0x6641b1893f021e 0x2c2a881068017) (w 0x1294471400b8332 0x4f60d1886e8083 0x41c4bb803d194d 0x340cc84b50232)) (q (w 0x24f400541798016 0x5e440181990cb6 0x12c409a8077007e 0x5e432d88030e0e) (w 0x2e00681990016 0x17ec25a85470a99 0x340cc870712ee 0x200a01fc00b071a)))) (q (q (q (w 0xf432d81798d06 0xdb201fc00d007e 0x1ac24141a3801a 0x2bec2a685070a8e) (w 0x2c006800901c2 0x68c25a810f026e 0x12d4074803f0332 0x240cc81a3021e)) (q (w 0x7b4416400b807e 0x132c49c808681d3 0x43c09b80e10b6e 0x34083865b007e) (w 0x68e005819912ee 0xfc0cc80331271 0x25dc32d81a30232 0x122a019c00d0016))) (q (q (w 0x2e005865b021e 0x123401fc319103d 0x16d43168910821f 0x24019800b0372) (w 0x18b40dc400b8346 0x68e316816e8067 0x6e640181490bf5 0x151a0f6c48d0e1d)) (q (w 0x143c2a683351086 0x10c1694363826a 0x1a0a09bc139026e 0x206c3fa41398026) (w 0x1edc0ce87da85a7 0x4e609c8628871b 0x4d412a89ef0ccd 0x2c0cc8467080e))))))) (q (q (q (q (q (q (w 0x12d455441358822 0x1baa09ac1350bfe 0x4d40058683002e 0x171a09ac1390c52) (w 0x6640858779040e 0x105209cc4b50016 0x10464c084b50332 0xc56428831511f5)) (q (w 0x3b418a83350a99 0x6643b481530822 0x1c1c25a80330ee6 0x104609a875f026a) (w 0x2fbc3698da10ebd 0x10fc0bb877d0ed2 0x122424283470832 0x30cc20885530222))) (q (q (w 0x1dcc3b784b50272 0xcc09a87070bf6 0x32b421f413587ee 0xf2619f83c90796) (w 0xc0618183010021 0xcc28e83f70d35 0x104609a83470a32 0x191420ac62b02dd)) (q (w 0x7ca208c1350822 0x33421f448381c2 0xfc02043c98792 0x5ba01fc0c5091a) (w 0x122c1e484a58b6a 0x46425781070332 0x363469f43c98cb6 0x4bc085812902fa)))) (q (q (q (w 0x41c01981990792 0x4641e583450822 0x1202094c1350cb6 0x353c18a412f885e) (w 0x122424080ed08aa 0x20b2097c12f0332 0x5dc32243c980c6 0x5f409f84e10736)) (q (w 0x664042809f024e 0x41c03785190cb6 0xa5437b882d12ee 0x122400581dd0a3a) (w 0x120403588210832 0x104409a86b30252 0x384097406b8066 0x2c0ee806f00d6))) (q (q (w 0x154c09e8977020e 0x10443598129162a 0x1222035c1350cb6 0x1044094806b0216) (w 0x1ae09a86b30cb6 0x190c2328035026d 0x16fc2f4816f078a 0x1c8c39f85d31906)) (q (w 0x46d2859104a6 0x1acc4bb8199018a 0x694083865b01c2 0x2c4c0b7409f8082) (w 0x1c3c005809f0253 0x4a63878128813f 0x78c253837713c1 0x82c32b82310dde))))) (q (q (q (q (w 0x282c1d1882f04de 0xf1c04683170632 0x4a40628927105a 0x94c3c5873f1446) (w 0x204c46f87e702a6 0x110c3878041013e 0x102420685bd0232 0x4f428e86b30242)) (q (w 0xcc233865b12ee 0x131204fc06b07ee 0x4e400580190026 0x1ac20787070bf6) (w 0xd4240406b813e 0x25da04fca2106ba 0x4860cc87071ac6 0x27e2094c06b0449))) (q (q (w 0x482097c1dd03be 0x27840f1806b16e2 0x288c04683f3068e 0x31403581210f16) (w 0x121209ac1290082 0x4d44164137886e 0x20b404680a4826b 0x12bc04380770332)) (q (w 0x1ac09086b30972 0x4d609a84b5020e 0x4d432d85ff02f1 0xdb2090c06b0242) (w 0x358a09ac65b0bfe 0x5e609a806b0332 0x364c5bf41df82de 0xf1403b83d3146a)))) (q (q (q (w 0x772112c4b90232 0x8ec24480850216 0x28d453c81e3068e 0x82c2df882d044a) (w 0x155c1cd8a370b5a 0x41c005862b0c8a 0x314359851d12ee 0x1e2c5118c5d0e36)) (q (w 0x5e40ef85190082 0x4d4090806b0066 0x77e085826c82f3 0x12241b783870151) (w 0x1ac0cc803f044b 0x4d40ef81dd00de 0x5e4314800b0242 0x49c054403f92ee))) (q (q (w 0x5ba11dc06f024f 0x363405080430602 0xfc11d817d030a 0x6644bb81dd00de) (w 0xcd4314806b0016 0x4d40bc81df0066 0x12d42a5403f8242 0x4d40bc8335007e)) (q (w 0x1ac01981990242 0x2861e2816e807f 0x196c0cc8b37008a 0x4863598977020e) (w 0x4840ee810b026d 0x196c25d800b066a 0x63a090c1991be6 0x1acc0838805078a)))))) (q (q (q (q (q (w 0x6646f9865b0976 0x23ec2a941378242 0x189c07681110562 0x20840d5827b0106) (w 0x25b419b8339008a 0x41c0058121026e 0x37cc32d84bb12ee 0x30f44c241218332)) (q (w 0x154c47d82b1121e 0x2c04180ed0222 0x303c48141378976 0x42c06a89f11722) (w 0x25dc083800b026e 0x34f209bc65b0976 0x27c42428087019a 0x4bc0bcc10b01aa))) (q (q (w 0x41c0058137100a 0x196c25d86b312ee 0x6646f9813d0242 0x4de019806b007e) (w 0x25dc0838199025d 0x42c1928178825f 0x9b66c680a483bf 0x8ea0f9c06f03e6)) (q (w 0x1bc0f982250332 0x4dc0ef81dd025e 0x41c019800b0242 0x12ec359813d12ee) (w 0x6640358df30cb6 0x151c050403f807e 0x12e46074121802e 0x16b42238b0e825f)))) (q (q (q (w 0x1bdc38d84df09c2 0xf4c2df829518ba 0x5dc32283b50736 0x4fc055800f0aea) (w 0x107209bc5190a3a 0x4f409b882d1356 0x4fc0658b6305e2 0x5e40be8185096a)) (q (w 0x4bc043812100ee 0x1ac019819908ce 0xfc4f8810b002e 0x1243bc412181aa) (w 0x25dc25a8207107a 0x42c00581990242 0x2272024c10b048e 0x2c54165862719fe))) (q (q (w 0x20c405041218222 0x2214019870f066a 0x4a4083803f08ce 0x664136817c8143) (w 0x774037803300d6 0x25dc083800b0092 0x49a097c0a10252 0x774037806b0332)) (q (w 0x4bc4bb800b0092 0x292093c129020e 0x1bc4008822b1b9e 0x49c2448361010e) (w 0x119c442806b0332 0x1240ee806f007e 0x37c05089770016 0x4a4083812f01c2))))) (q (q (q (q (w 0xfc1368da2807f 0x25dc0ee806f0142 0x2c0cc8129020e 0xce024806b0066) (w 0x2c024892303b9 0x29401984b512ee 0x41c4bb81dd00de 0x6640248033096a)) (q (w 0xce09a806b0016 0xbec0bd403f8c62 0xd74043404981be 0x1f41cd87d680d7) (w 0x1b403983470a32 0x146c54086450256 0x44431c851d087e 0x3845ea863b0c5e))) (q (q (w 0x58410c818102f6 0x1d417e8d2703ba 0xcc005819903b6 0xfc4bb81070cb6) (w 0xb1c1a280a8807f 0x1240c08bd50222 0x1ce02181990066 0x25dc03982ff02dd)) (q (w 0x124008800f0d66 0xcc32d810702c2 0x10c4ff803f0332 0x6640b080490022) (w 0x25dc083865b0066 0x10c2b64011807e 0x354024817d002a 0x440ee815d0216)))) (q (q (q (w 0x196c019800b0332 0xfc3598977020e 0x5412d80d88023 0x3546078043010e) (w 0x4640d5815d0216 0x44037807703ba 0x41c4bb86b3007e 0xcc00581990cb6)) (q (w 0xfe6e487de8023 0x6644f884070aa1 0x10e25a8467110a 0x10c36385930e01) (w 0x12d40058467110a 0x4e42a840438022 0x12d402185fb0032 0x4d4008800b0332))) (q (q (w 0x12d44a285fa8017 0x440cc8441098a 0xe42021c00b0026 0x1b5c37b86910c72) (w 0x28043688c53052a 0xcc2fd87330292 0x15442a683f709de 0x4c0cc8441096a)) (q (w 0x10e02180110016 0x2914021863b06c5 0x66422084b50aa2 0x2c00980110066) (w 0x2df43a787968017 0x2c3138985091a 0xfbc24540118562 0xda442040338912)))))))) (q (q (q (q (q (q (q (w 0x1912021c00713fa 0x2cd441940498a6a 0x2b7c48c406f8f42 0x1ce129870314d2) (w 0x13cc26b89190f41 0x128432e86790dae 0x22d43a78401052a 0x12602488f1103a)) (q (w 0xa7a03ac0810f71 0x19ec353807d1702 0x170c2e940a18682 0x128412987230c16) (w 0x1562054c537093a 0xbe405d8ba70aee 0x1b0c38684f909e6 0x2ee34286570d82))) (q (q (w 0x90453d8b350bbd 0x207405486110176 0x1cac129873f11e2 0x12341a086a718ba) (w 0x1254463849d0942 0x2ee2e886108153 0x197405d85ed0b29 0x207424e888b0152)) (q (w 0x2a6129873f11e2 0x1faa05dc14d0f41 0x4ca06cc0210046 0xa7a02ac05500ae) (w 0x92414f40df8206 0x3ec236879881c3 0x46667d82948217 0x234a093c2131059)))) (q (q (q (w 0x21144164129962e 0x4be0fb882c8257 0x11ca09acbb31059 0x1d0432c86e70c26) (w 0x2dbc25b8ba2826f 0x13c1de857e8273 0x1d5c37483750046 0xa543b187a10cf6)) (q (w 0x203c46885d5119e 0x201c351417d88d2 0x4ec3ab87cd115e 0x1e8433d804f0046) (w 0x60614a86e908e6 0x1f40c2c2371059 0x76e0f5882c8357 0x11d20efc1ef1059))) (q (q (w 0x212c37488ad0302 0x4ec4714181852a 0x14c209dc1811166 0x14a41ba89c70d3a) (w 0xa543ab87cd0dd2 0x1f8427b87e48303 0x1d5a0f9c7e30fda 0x2d2c3b1420789de)) (q (w 0x15c0e3413b8276 0x5fc34c807f0326 0x1b9c36a89a507fa 0x1d5c3e6810112c6) (w 0x212c1a0878b0c8e 0x194c3464213869e 0x21b20f4c1e90433 0x233a112c2490842))))) (q (q (q (q (w 0xe6426d422b926e 0x8ee18987a6846f 0x8dc37a42479936 0x195c37a42378a72) (w 0x38608180e084db 0x2a1420083bb0749 0x40c123426f9582 0x1ab446f886f10aa)) (q (w 0x91e1a086a718ba 0x9ee24a88270271 0xb1e3f98da50ea5 0x1bd407d81010ca9) (w 0xbfe0c0837b102e 0x40c3fd8213109d 0x1a62109c10310ae 0xd3c0408343134a))) (q (q (w 0x22e441188f9150a 0xa5436b82530e06 0x1e840278493092a 0x1d3c45943018cf6) (w 0x42c28b8a84862f 0x208c47c840108da 0x94c38183011172 0xc0624a82950dae)) (q (w 0x1c1218cc3a110e5 0x2042bc86490ace 0x2ce41cf852f0aae 0x2b04200826f134a) (w 0x9be3378a85069e 0xc5a192c4050f99 0x21f209dc13b0426 0x84e46e88631686)))) (q (q (q (w 0x8c1bb864d06b1 0x152a19bc4690686 0xd0c24681870dc6 0xa5437481990a52) (w 0x151c2a543458842 0xd762e587b486b3 0x34ec17f846f1125 0xa5437b88551092)) (q (w 0x108462e872b0262 0x1c841bd822a85ff 0x230409882ff0206 0xa5462e86790e56) (w 0x344a17fc7710842 0xadc36643618e42 0xd8e42987c111b6 0x25fc35a80ed08a1))) (q (q (w 0xda63e182f50dda 0x222a1b6c4950ff1 0x1a2436e437585ea 0x1b5c08586f4870f) (w 0x32e065816c8217 0x137a0b6cc3f11f1 0x69a1c8c65d07ae 0x11c40c941a7857e)) (q (w 0x24621ccc2950cf2 0x21c443d88490a4a 0xe7e14a898915be 0x242c38887f70e2d) (w 0x19e418488f910c2 0x2b0c24243a3852a 0x21ba1d2c02710ba 0x230c324439f873e)))))) (q (q (q (q (q (w 0x215c42e87050736 0xed614a86790612 0x18ca1e3c68306ad 0x20fc02343cb8ae6) (w 0xf4e3b387b50ae6 0x365a1ebcd991139 0x1f411043fd91ee 0x101e2b987688443)) (q (w 0x2a3407f820d047d 0x22d44278a691126 0x22bc40388691ade 0x7b60f683568813) (w 0x88653482211125 0x722206cc5f07e5 0x3b44d5806304c2 0xe62031c1f70246))) (q (q (w 0x19e436b882d09ae 0x10043a782950cba 0x1ffc43481c990de 0x20b2208c86d10e2) (w 0x7dc1fe441d8732 0x2fac41683570222 0x233c200874f11de 0xe62088c8ab11b6)) (q (w 0x4441ccc82d02a6 0x90427a41118822 0x12741cf888b0ed6 0x21ec424858b10de) (w 0x21c43ff820510d2 0x1443fb864e87fb 0x224c534841185e6 0x21841248a0b1336)))) (q (q (q (w 0x10be0a988f91046 0x1ce03984a10e21 0x5e421f845900b5 0x16e0d784851062) (w 0x159c3058a89135d 0x245c09885c314fa 0x12141a384190d36 0x20407683570912)) (q (w 0x127436b87230e56 0x1974477848d0942 0x94c62e889314d2 0x10bc200874f052a) (w 0xf1402d876e886f 0x22ec24680ed1062 0x1e5c1788d7106ae 0x19cc17287530536))) (q (q (w 0x213c35782490572 0x54c21b88811172 0x8fa21bc11107fa 0x3fc449844180fe) (w 0x237c124829b08a3 0x22b442a89b31026 0x4441fe8153086e 0x10de178805a87fb)) (q (w 0xd5c3b984ef01da 0x2fac3b5888b0b66 0xb9435b865d091a 0x10043a78249056e) (w 0x236c46788530682 0xff444488ab10da 0x18ac22f41118222 0x32943b483fd8366))))) (q (q (q (q (w 0x115643e82f110ce 0xd0435b86ed083a 0x11661cc811110ce 0x18cc64783c71069) (w 0xf1e43385730f22 0x19e4374876910fa 0x119643d8849052a 0x1d9c3b08777047d)) (q (w 0x18cc2e583d288d3 0x13942f7446d8ae6 0x11be196884d1432 0x11bc236811f10c5) (w 0x1a9c03f808108d2 0xd044498a690d6e 0x47e088845908ca 0x1454236c1b109c5))) (q (q (w 0x35c43cb88bb06ae 0x92433982b914ee 0x47c45c884f0d5e 0x44422c846502a6) (w 0x47e05788dc8223 0x2344de41118222 0x11663b482b9905a 0x1196246870f10d5)) (q (w 0x11661cc84590221 0x116408882b90ee5 0xff61fe877288b3 0x21ec2c5875310dd) (w 0x1c3c246822108df 0x4441ea857505fe 0x1194237422188b2 0xadc0f6875288cb)))) (q (q (q (w 0x236c467885305ca 0x7b622c81110442 0x2db2110c6330535 0x2a0c65284ef0366) (w 0xd5c210810303fe 0xfcc2558393068e 0x1da4207808d1846 0x11640f68849105a)) (q (w 0x924110429b8222 0x88638783d1096a 0xd5c3b3824914ed 0x8860a98d290442) (w 0x30a41e8c57310c5 0xd1c210840d03fe 0x234255897b06ae 0x88420789b7105a))) (q (q (w 0x1164088829b02a6 0x26843cd41ff83da 0xd8c4d381b311ba 0x12ac4bd8357068e) (w 0x214c4168773011a 0x7b40ff886d11b6 0x44608883d508b2 0x1b3c07687190685)) (q (w 0x211c0ac85550ac2 0x237c409882d0016 0x40c18a41ed834a 0xe540f6855303ff) (w 0x1cac21184e1073a 0x20e44b186e90dee 0x10841a0829518ba 0x146409e851d0456))))))) (q (q (q (q (q (q (w 0x44400581a5108e 0x1e442b9887c83db 0x1922110c8670ed2 0x65c37d802300a6) (w 0x3b427f824d0686 0x15542b086cf0bc2 0x4c41a0896302b2 0xa5437b84e10776)) (q (w 0x20b40a988390842 0x6740d28c5d0e56 0x211c0d081ed0442 0x1e6a14dc1110016) (w 0x1b441a1c7730a16 0x4440d0829b1112 0x54c18a429b83da 0x211c08181a10442))) (q (q (w 0xadc47d43158016 0x40c18a886d11b6 0x211c0f6829b0aa6 0x25da0f6c1110016) (w 0x28ec1fa429b8572 0x20b41c986e9011a 0x183464d84e10d4a 0xa6c2a989b30206)) (q (w 0x14744bb822b0842 0x694423813d018a 0xc560f681110016 0x26a1b1c4c50e0d) (w 0x1da43c8809b9bda 0x2c43c1439d90ce 0x11660cc87070eda 0xfcc246835f06b1)))) (q (q (q (w 0x103c04689b7081a 0xe740a9882d08b2 0x211c0cc84210f8e 0x44400581a1033a) (w 0xd6618a81ed07aa 0x1b443b9809b0f35 0x7b418a83591112 0x44608881990342)) (q (w 0x7b6449807d00c9 0x1f408184ab06ad 0x29a218ac89314d2 0x1ffc0e4407380e6) (w 0x10720e4c39910e2 0x20420e4c1c91ade 0x20b41b5885f190e 0x1d3c477848d06ae))) (q (q (w 0x233c37988db1156 0x9ac27a41c98392 0xe7c445876b093a 0x21ec3ff88710e9e) (w 0xd662c5886f1092 0xd7e41181770745 0x10641da8d0f0091 0xd5c0bb84851bee)) (q (w 0x112c1af852511de 0x1d3c40b8a85091a 0x224c04081530802 0x94c3818a6901da) (w 0x300a024c2950dee 0x26cc42a888b0fee 0x1c6c024881311be 0x224c5348c5d00fe))))) (q (q (q (q (w 0x12608881c906b2 0x1b6c37b83191169 0xa5400f817701f2 0x22bc4498a69102e) (w 0x128424e8869100e 0x213c35782e50ea6 0x1246b788b9115a 0x2692024c1110392)) (q (w 0xbd42448cd3068e 0x128424e835701da 0x233444586d7091a 0xa543a782e50cba) (w 0x214c37982b710da 0x12445588db119e 0x1bb2024c1110392 0x10740a9886708aa))) (q (q (w 0x47c02483410d6e 0x1b7407f8218823f 0xe6c46186510ed6 0x21242c58877117e) (w 0x1a9c35b887110f6 0x37dc1a089630612 0xf2a0e4cc5d0e36 0x86642e890d1136)) (q (w 0x172c431884d07a5 0x1954370842b0206 0x343c29588c3088e 0x20423482190736) (w 0x7240a9889314d2 0x258c35b83091bee 0x1c6c14a86f70682 0xbc41fe41c998ba)))) (q (q (q (w 0xadc45f85b311ba 0x1adc44488db10a6 0x866024811f0682 0x369c45d85730edd) (w 0x47c10c81c91102 0x4442ba804902ee 0x47e08881768093 0x72620284f111a5)) (q (w 0xd04031c8cb00c5 0x444024882d10ce 0x18c41642198732 0x222402481110682) (w 0x3c08b40638432 0x10c1f680650cee 0x1964168043811a 0x86642a89ad0ea5))) (q (q (w 0x230c1ab86511255 0x308c04683930956 0x222c41686a70ed2 0x21242c584650682) (w 0x12408888710ffe 0x40c13b42e580c6 0x224c534807d01da 0x7b441f427790c2)) (q (w 0x20b4021877483db 0xd9424681ed0ea6 0x205c0e440438e1e 0x215c3fd84fb11de) (w 0x54c15b89b3057a 0x8640818a688393 0x9dc02183570392 0xb9408f80630092)))))) (q (q (q (q (q (w 0x12ac03e88928087 0xbd407d827c8393 0x1fec2e587b514d2 0x54c15b82bd10ae) (w 0x172c1ba87b483db 0x7241ab81ed062a 0x124172804304ee 0x2341f6404380c6)) (q (w 0x20b40768d310ee6 0x236c42982b7119a 0x124031804310da 0x1da428587908087) (w 0x18a4433813d0093 0x1e02031c0430342 0x7264518de50a16 0x72c0768261055d))) (q (q (w 0x33ac0428089032e 0x16d43c189bd00fa 0xd044b1800b03ee 0x10c088806302a6) (w 0xd0c28e4063905a 0x18a403181ed9112 0x2c92031c0430342 0x1c2c37f84ff0ab6)) (q (w 0x1fc3298655088e 0x108c59481ad1a1e 0x8ac40986451142 0x18a40b98519027a) (w 0x258c42385530206 0xa5437b86e90682 0x6b60058c5d0e36 0x68431488670091)))) (q (q (q (w 0x277428587aa8093 0x244c15b8cc303c6 0x15d40d6857b0b6a 0x154c0d081110c52) (w 0x2c1a086a7108e 0x10c0d28063023e 0x10c0d0862903da 0x18c14d804280c7)) (q (w 0x1c1c3b684c48223 0x7b628a8b6c835b 0x10c08882b908b1 0x2054661411180c6) (w 0x26cc59483410d4e 0x154c08181a50456 0x29213bc00b108e 0x308c04685ab1bf6))) (q (q (w 0x18a40cc81ad081e 0x18c088811f04ee 0x26f2021c82d0086 0x1a4a031c1f707ae) (w 0xe1a088c2110ca6 0x564416411f85e6 0x6b608f88be82b3 0x84642a89b30492)) (q (w 0x19ec03f8081047d 0x4de081813684ef 0x10a0adc24b02b5 0x23ec3b442e58c6e) (w 0x218a18ac5531a52 0x197c68a81450e26 0x23da18cc3411116 0x9243a1435988fe))))) (q (q (q (q (w 0xd7e43d88610f9e 0x21f21b5c8bf10c5 0x56218cc9d50632 0xe6617283758ac6) (w 0x26921d1c62d10f9 0x1e4a1dac3c1169a 0x1aac316831902e6 0x2a143a7844b076a)) (q (w 0x158c02184d10a4a 0x1b5c12987230e06 0x47a18cc2e5052a 0x1abc42785270492) (w 0x196418c88af100e 0x84208fc5750f16 0xe8c08f881311be 0x1e2c35a86590cca))) (q (q (w 0x10c2ba839904a6 0x26cc08188fa823f 0x2c09e88470aa6 0x47c0d281590423) (w 0x223a08fc2e50ac6 0x12540b686750886 0xfdc4db82530e7e 0xaf43b38ded11de)) (q (w 0x125409b87fb0432 0x92449541378f16 0x199409b88551366 0x1e2c32c839908ca) (w 0x158c02188e706ae 0x34aa09bc11f05ca 0x8420b6c1f70e3e 0x4dc4bb81a50572)))) (q (q (q (w 0x90c023411f823e 0x94c35a814505ea 0x10c08f8382808f 0x4de07f8194823f) (w 0x1d633d80750f41 0x1d407f80f90ca9 0x10c1cc83828433 0x1ffc0ad88688487)) (q (w 0x23ec3b5867b0f42 0x18b4021415b82e6 0x27541b5835e8573 0x18cc23683568633) (w 0x244c15b815b0206 0xae418c85070b96 0x94c1a086b50cbe 0x90c08f804309a2))) (q (q (w 0x9f20adc0430706 0x1fec18cc2690166 0x11c3a1898710ae 0x27544458d15028a) (w 0xd0432f82950cf2 0xae408f88490b96 0xae443e43998486 0xf4e15b89128797)) (q (w 0xe6408183cb119a 0x56c2b188e706ae 0x10c1c182e50572 0x219c0a4879082b7) (w 0x154c1e9831511f6 0x211c08181a10c5a 0x56c12185530016 0x1c1a08fc043023e))))))))) (q (q (q (q (q (q (q (q (w 0x56e0cc84c516da 0x10e021811f0705 0x21b44348d5110dd 0x90e45088ce823f) (w 0xae646b852111c9 0x1ad42d98d0f0cc1 0xc5614a86f704a6 0x20b44ec82650105)) (q (w 0x106415c83150562 0x19e441b80ed090a 0xae614a86f7023e 0xc564678cab1761) (w 0x24ca1ccc5af1559 0x1f1403943cb85ea 0x11c6b881bf0f82 0x16041af8713151a))) (q (q (w 0x1ad41478ca5023e 0x197c14a86f704a6 0x1ac43b540738682 0x21ec2c5839f117e) (w 0x21b443887ff10d2 0x5cc12986b5051e 0x1024455407380e6 0x7d60fa8354823f)) (q (w 0x13d21afcb7f1059 0x22fc6a9849d0bda 0xe7e424858b08de 0x20b407689d90001) (w 0xa5433c893110c2 0x1d3c403813887a7 0x230447784950de6 0xf5e3c5872d06ae)))) (q (q (q (w 0x1e3a1f6c45306a9 0x2a14292849d0802 0x216c427885705ce 0xf4c41683d707da) (w 0x10c12987230e06 0xff621788da85cf 0x35bc3fe86ab0c9d 0x2a3403e8a16880b)) (q (w 0x6f401284050326 0x25f446682f303c6 0x20b41fe82b7117e 0x1ad4173828f0492) (w 0xa5433c82530e46 0xea2012c78b0cb2 0x23dc13281e30562 0x9962298b910106))) (q (q (w 0x10840bf834f0921 0x17b42cb42e781f6 0x99442a8b47151a 0x20407682e706ae) (w 0x224c5348309105a 0x237c47488e3115a 0x94467822b1026 0x1b5c33c82530e7e)) (q (w 0x288c14a86f70dd2 0x442012c0430f16 0x234432742e780a2 0x27821d4c1530ffa) (w 0x288c0198347102a 0x29c2202c07d0f16 0x20e46ed80fb0776 0xbcc66f4409803e))))) (q (q (q (q (w 0x9dc45f897d01fe 0x23b440c885b0492 0x19644e186b51166 0x12743c7440d8f16) (w 0x10043a78a850a4a 0xfb4416442f8d56 0xa3c1e983d707db 0xff443d43d38086)) (q (w 0x18ac039884887af 0x34c3fb807480e7 0x2c941a987050d8a 0x155c0de83d90af2) (w 0x103451a849d0b22 0x94355874f150a 0x47c1eb852500e6 0x94c391870307a6))) (q (q (w 0x317438d878b1446 0x2012c0430c56 0x9402180739bbe 0x21ec1cf886c81a7) (w 0x1cfc35a88710ffe 0x834439411f84a6 0x3fc07c8a8d041b 0x24c443081531126)) (q (w 0x19e441188db1216 0x230c439439f852a 0x2d841fa804d0726 0xd1c1e9c07d07aa) (w 0x2fcc3a28a7901b2 0x217442d87fb10a6 0x47c1cf878b1446 0x18ac01283d501a6)))) (q (q (q (w 0x8340c943d78086 0x3e405483a9151a 0x1d4c17981bd01fe 0xadc45f897d14f6) (w 0x47c1cf83d70492 0x1ad401283d501a6 0x196414a867904a6 0x96021862b0f16)) (q (w 0x230c324841f0e09 0xf64687834b164a 0x1bdc45682431956 0x204c47288cf052a) (w 0xd1c01483d311be 0x238c53c8893146a 0x2394437881311d2 0x944f488cf0456))) (q (q (w 0x317438d878b1446 0x6b2012c0430c56 0x206442d8249056e 0x196412986b511da) (w 0x18b401240a98f16 0x22fc2088966804b 0x1f41ab81f510c6 0x209c5c38a6904f6)) (q (w 0x1ad446e8d6111fa 0x197c14a867904a6 0x1ff432740d38682 0x22ec31b80d2823f) (w 0x94c3818723085e 0x21f42d189071226 0x9447580250086 0xcf458a8a4a81a7)))))) (q (q (q (q (q (w 0x43401d41ad891a 0x22ec3d5808b007a 0x6b430a874f057e 0xee631891306aa) (w 0x3b420c848d090d 0x1dac2f0875300f6 0xec4318249056e 0x29e43c181e3068e)) (q (w 0x24342ab8c63146a 0x94c39f89071226 0x21f43c5872d1446 0x23ac06980250086) (w 0x18b446d4025804a 0x91413e81530077 0x208c47c85dd049a 0x194a03dc78b0e5a))) (q (q (w 0x64c099801f00a6 0x93416d82d90f42 0x195c342873b1a0a 0x1cb414a867905e6) (w 0x14b401d408b8f16 0x341415d85d7089e 0x195c2b9873b0f52 0x22c03d82710f02)) (q (w 0x244c451882311f2 0xa5437b82530d6a 0xee2ab878b0e5a 0x155c01d808b1115) (w 0x21ec489862b1216 0x10c47c8823120a 0x18cc64d403b804a 0x34e2b9875c80f7)))) (q (q (q (w 0x219c44584070451 0xf1c0f341ad8626 0x19f4316868b10da 0x6b46a985ed0ed2) (w 0x1a5451a87470052 0x1ffc43a862b10ee 0x1cfc01d802510e2 0xa54374867904a6)) (q (w 0x6b6021878b1446 0x2bb2069c7bb01a5 0xa5433c83cb0526 0x7c126811083eb) (w 0x2bb43a181bf00a2 0xa5433c83cb130e 0x1dea088c3410cbe 0x3192106c8970ae6))) (q (q (w 0x155c33e85790052 0x1f14114c591146a 0x9c64eb87cb0f5e 0x225c3bd81b308bd) (w 0x15246e8864284f7 0x207c641848d0bd2 0x9c428a827b0b22 0x94c39f872300f6)) (q (w 0xbc43c58a230cb2 0x1ee18982f305ea 0x834138c48d103d 0x34c28a81b10a9a) (w 0x1ee17a831300f6 0x1e7c3c482290f45 0x28d4476420d8f4a 0x20b4118827d03c6))))) (q (q (q (q (w 0x6fc105807d049a 0xf2c57687430222 0xa5433c80d3028a 0xd0432f878b1446) (w 0x21fa069c88b057a 0x34c2e580af02a6 0xac415e82bf041a 0x18ac03d888b117e)) (q (w 0x1ad401d8025035a 0x10c3c58a2304a6 0x34e2c9878280f7 0x2754189882b091a) (w 0x142c3e841ad914e 0xafc08887ab0f06 0x942d181ad1116 0x229c43e80430076))) (q (q (w 0x17042e9402580f6 0xddc36241118772 0x20ac6418657089a 0x94c39f82f30626) (w 0x29e441388fd10fa 0x288c483890d0aae 0xaf464a41ad8f16 0x4440d6888b117e)) (q (w 0x155c51a8a790052 0x209c6318025121a 0x1c6c03d890711fa 0x317435a87231446) (w 0xec02182530f16 0xa625a8356804b 0x282c059824504f9 0x135c542403b8f42)))) (q (q (q (w 0x16d46b0407b8802 0x40c4664111804a 0x941c18110835b 0x45608a83548223) (w 0x20b2106c0250765 0x16d448940918122 0xac443f4229804a 0xd3c0f389e08463)) (q (w 0x91601285b483cf 0x192c4e2804d1aa9 0xf5446583d310e6 0x1b8213dc82d00fa) (w 0x230c223842b0caa 0x24342998d9b1a1e 0x209c45d807f02ee 0x1bdc46e8893003e))) (q (q (w 0x101423387a1052a 0x1e8407688dd1126 0x4441068229120e 0x9f61228043004a) (w 0x1fc326868b03cd 0xa3c48388271176 0x103c1e780a483cf 0x23ac3c181b503ce)) (q (w 0xd5c44c80fb06da 0x229c47e802504fa 0x2374449801f00fa 0x288c14a8679041a) (w 0x91448387a10f16 0x79e08882290086 0x209c47e84411175 0x9f646e88930453))))))) (q (q (q (q (q (q (w 0x29c03b8045010d 0x6bc13e85bd014a 0x1f443d58783077e 0x84c02380f306ae) (w 0x19e407681e710c6 0xa543d0807d003e 0x91445388dd1126 0x1161068111004a)) (q (w 0x9602280250705 0x222a022c0891059 0xefc03540778462 0x64403e80ed0066) (w 0x1ae6b088a7170e 0xab412c81eb0239 0x40424840898556 0x13dc1a784230546))) (q (q (w 0x1bdc37486d70cf2 0x295406540a5852a 0x354084862b1486 0x31bc32581dd011a) (w 0x41c32d800b0332 0x65a046cddf12ee 0x1bec32480d90202 0xe84367824d09fe)) (q (w 0x23447289e902ce 0xe4c1dd80a50a32 0x1bdc39684ef1762 0xa543c588390cf2) (w 0x10c020819d0422 0x237c40980c510de 0x2c4238421034a 0x69428e822b004a)))) (q (q (q (w 0x12fc6b0408d804a 0x32946b78a3f091a 0x1ba44238199030e 0xdf2053c00b052a) (w 0x13dc1a2844b0316 0xd3c41c82a30846 0x208c48288db1172 0x1bdc3748679108e)) (q (w 0x1e2c39688c1052a 0x142c66840cb8016 0x1dec44b87c901ab 0x10c012808d033a) (w 0x1e6c2b988dc8203 0x294088c8890ee6 0x684423866f0202 0x1e2c39688c11446))) (q (q (w 0x23405380cb0016 0x22ea053c043004a 0x27dc3b788810ae6 0x29e012808d014e) (w 0x32940d081990739 0x1e6c2b98d608197 0x32c0a988890ee6 0x29c012808d0342)) (q (w 0x1a5c0ad86e48197 0x2db43b641018332 0x66441c84ef0202 0x32c088800b108e) (w 0x23401281a1014e 0x212c24c8a5a811b 0x71c0c5808100fe 0x29e005884709c2))))) (q (q (q (q (w 0x106c1ca874b1621 0x94c39f883309be 0x1cdc38582950dee 0x134c0bf40cb8d7e) (w 0x32c4d280a70e96 0x1bdc37486d70e16 0x2c423834f052a 0xe6c4d280a68197)) (q (w 0x2c423834f0a56 0x29c065855c814f 0xcbc1de878e814f 0x1af424c8b108197) (w 0x40627f86fd0d72 0x404088c5c119b9 0x1c8c27084df088e 0xa5437b82530e7e))) (q (q (w 0x23425280248203 0x1dec44b80d4823b 0x47401286290086 0x71c56983dc81ab) (w 0x18a20bfc34f09c2 0x62e012811d0392 0xd3c0e384d908ed 0x65c1ce8d6e832f)) (q (w 0x6640c3818902a6 0x47431481a1108e 0x2c14a86e901aa 0x43c25f4189804a) (w 0x1b5c053410f8332 0x288c48d82950dee 0x315c53c88fd0f16 0x211c2c8810f1176)))) (q (q (q (w 0x1e2c51186290016 0x47406a818b0312 0x2360218025011a 0x1e0c3d588a70135) (w 0x18a40d08199021e 0x9408e80d50316 0x22241a1408d811a 0x9431481a1011a)) (q (w 0x444362408d823a 0x5bc316808c8137 0x142c40d40a7804a 0x18b43c187ab114e) (w 0x29c012808d0342 0xfe01f81b8804b 0x1dba046c5fd010d 0x29e3be87730d36))) (q (q (w 0x2044de823f0ecd 0x54c42c807d00fe 0x1dbc3bb87610736 0x1d943be87690ee6) (w 0x4464c1882c81ab 0x35669c862b01a9 0x1f3408ec22b0641 0x3543c14189804e)) (q (w 0x62e2b1898281ab 0x12145de84011941 0x2e3c4de8359010a 0x55431581f70ac6) (w 0x13bc21b41979552 0x68607687bd0f2e 0x11c68f806f10a2 0x10044348d6f14d2)))))) (q (q (q (q (q (w 0x20b20dcc6f31552 0x3540dc883b032e 0x30920cbc0250b3a 0xda466b82270c32) (w 0x21bc2cd862b03ee 0x554416859d196a 0x9da0e3c22b1552 0x71c0e4c85508a2)) (q (w 0x204c46f88ad119e 0x65e012819710de 0x18ac0fb856313b5 0x71c20082fe838f) (w 0x79e2ba86f3105a 0x8ac18a841d048d 0xd5c14a86f703ce 0x7dc0164197832e))) (q (q (w 0x65c01281eb905a 0x1bcc68f8b52841b 0x4760138205023a 0x123401284bb041a) (w 0xb8c013420d832e 0xd5c0be80ed0206 0x65c246861d041a 0x18ac0c54197804a)) (q (w 0x8360cb818b905a 0x233a0dcc1b91075 0x204c46f88ad0392 0x8340dc81c990de) (w 0x940f581b981aa 0x6e424684bb023a 0xcc4437411d804a 0x1cb430f81e70bd2)))) (q (q (q (w 0x6e60c583570f16 0x1234013810302f9 0x4741ab818b0372 0x303208ec025032e) (w 0xd640428485177a 0x7dc2b182390b1a 0x2164168aa90c56 0x71c416417d83d6)) (q (w 0x1e420bec17d0317 0x352407680f300b6 0x13bc5f684d70322 0xa5432e86790dae) (w 0x1ffc4368849040a 0xfe427e419790e2 0x112c0c681b98dfe 0x1f3432e82770432))) (q (q (w 0x53c0a9880f11a2 0x8e20c6c6a91a76 0x1f407684890b06 0x1aaa0e3c89314d2) (w 0x16c0cf41e795aa 0x1f0417884ef01da 0x11c428865d04ee 0x79c0e3880f10a6)) (q (w 0x5f42ce8197031a 0x7bc56e405b9552 0x2aa40be819703aa 0x12140558952832f) (w 0x94423380ed0cd2 0x20420c81310882 0x3b40c9848500fe 0x1f343d086790e5a))))) (q (q (q (q (w 0x6340f382950f16 0x17f404383b7032e 0x2aa4418805b0c3e 0x9406a811d02fa) (w 0x19740d087a080b7 0x213c0238d1f10a2 0x16c45588691ade 0x2aa406a811d02fa)) (q (w 0x5f40e4882d004a 0x62202dc02501aa 0x5f402d848d0976 0x16e01280d5023a) (w 0x21b4424807b0e41 0x24a444941898ffe 0x214c3fd84231bb6 0xa5437b86e90cf2))) (q (q (w 0x65c0c68720832f 0x19e412987030312 0x124c24782950dae 0xbfc45541898f9a) (w 0x65c0c481c8832f 0xd5c3c5872d1182 0x9408e817d00b6 0x65202dc0d50aea)) (q (w 0x358420e40d58102 0x358422887a0823b 0x79c46e882710c6 0x4740e488bb10fa) (w 0x4da0bec05b023b 0x16d408e41378102 0x31541ab411d82fa 0xb1412b417d93b2)))) (q (q (q (w 0x65e315887c8313 0x1224254837306dd 0x13c4076801f04a2 0x224c40b8309091a) (w 0x19e43e6865d14d2 0x23f441382950802 0x119c30484530c56 0x6860cb882d02a6)) (q (w 0x6860d0862b1175 0xd4c46183090c91 0x19741cd86790e2e 0x21dc14a87cd0d36) (w 0x1ffc43a88691a42 0x2c4c41041c790e2 0x22920f5c37306de 0xc3c32a8d0f11e2))) (q (q (w 0x20c5c880ab0832 0x3b400f807f1bee 0x224c33c86f70e36 0x119c14a8c5d14d2) (w 0x22a0f7c1c7051e 0x22d403b820d8aae 0x7bc45988af100e 0x71c0a9860908a6)) (q (w 0x4740d0882d004a 0x1bd429441a1804a 0x3ec20487190caa 0x205c2788053003e) (w 0x13ec6ed8a691126 0x1ba42d1819702a6 0x1cb409882950dee 0x14a20f7c4210f16)))))))) (q (q (q (q (q (w 0x1b1437a8317069a 0x14c00f80fb0caa 0x29a4449881709e2 0x71c0a984fb1bb6) (w 0x1cb4460813103de 0xa543c586e90dee 0x4740d083570842 0x68631588dc80a7)) (q (w 0x234446e81eb0f25 0x9422982b902e6 0xd5c249826e82e7 0x155c5928173038f) (w 0x1c6c41681a111ae 0x112c36b86e91446 0x1e2c62e8703091a 0x94c3e6865d052a))) (q (q (w 0x14c46a86f31156 0x42c3a74053823a 0x209c200829514d2 0x42e27d84f311fa) (w 0xc3a0b9c05302ed 0x1d3c461867904a2 0x1fc040829514d2 0x1004303885909e6)) (q (w 0x54c6cd88fd104e 0xecc14785b508ce 0x6842da88ba8343 0x16d408588ba8343) (w 0x5cc1d981a106ae 0x34940f0410b80a6 0x16d446e41739afa 0x14e029810b0343)))) (q (q (q (w 0x42e029862b11d5 0x20b418a817d1a1d 0xa5443286f701da 0x8ac46788ad10de) (w 0x16d4475417d91ca 0x474029810b02fa 0x259c683829880a7 0x23f4416824907ce)) (q (w 0x224c0a9807d10c6 0xd0432f878b0cb2 0x2c4c1b989028217 0x3b407984850952) (w 0x112c43e87a106ae 0x2b7c5428721091a 0x21a4424820500f6 0x182443887ff10da))) (q (q (w 0x1b5c33c82530e06 0xdcc4d7407b852a 0x240c1ee81310156 0x12141a38419087e) (w 0x1d3c2468b130912 0xe44278840103ce 0x1cb414a86f70dae 0x168c08581530f16)) (q (w 0x224c00f80ed004a 0x14400e410b94d2 0x1c4c54680f905e6 0x42c4578807109e) (w 0x29a44498153003e 0x64a085c3410cbe 0x214c09b8441031a 0x203c46886f31156))))) (q (q (q (q (w 0x213a0bec2950cf2 0x123c07d8131060a 0x10840818bb10276 0x42c00f83571182) (w 0x5f4534889302a6 0x1e2c37b872d00f6 0x14c08e8025052a 0x79c220410b82ee)) (q (w 0xa5437b83a51bee 0x224c534801f01da 0x22d410687128277 0x22cc4578807109e) (w 0x54c1b083570276 0xa5437b86790c12 0x1ec0be83410cbe 0x4740128c5d0e36))) (q (q (w 0x218a03dc10b00a6 0x29a4449801f0452 0x1ec0d083b30b6a 0x14e02981c900a6) (w 0xe8c029407b8c6e 0x38e071882c8217 0x39208ec62d00a5 0x123436c848512c6)) (q (w 0x33f420089bf07c2 0x7dc5c7834706b2 0xd642c640e58ac6 0x1ec072882c8277) (w 0xe5c1e085b081cb 0x124c16e8793121a 0x1bb454286ab091e 0x1ad4268818b0e9e)))) (q (q (q (w 0x51412987230e06 0x158c2a08357083a 0x39462e871b00f6 0x22ea03dc10b00a6) (w 0x14c03d80e58c5a 0x195203dc0530706 0x1e8404080b9016e 0x2c9424f80ef032a)) (q (w 0x18dc25188770d2a 0x4844008791009a 0x1ffc43881fd08a6 0x34843e6848d0cba) (w 0x1e2c39682950cf2 0x1ba4511871b038e 0x20b422587030dae 0x94c14a878b18ba))) (q (w 0x21d4690865d0f9a 0xde2026c4d1004a 0x166404d40b78592 0x2c5c25189010cae) (w 0x112c09087a30c6e 0x206418b8a85091a 0x1ad40fe860911da 0x26e12987230e06)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019163707097185),(1,71281879755114352782148243267682295833),(2,143611321533501596293037899782),(5,1761313),(8,616564265526766757595572543512),(10,98967590600851),(12,80274013634694),(14,3689583020615439302662),(18,16644522015),(19,119309226369078),(20,1013429225653477462),(21,1121523315909451977),(22,139104932798630),(23,15772082311),(24,1121499123901980838),(25,968387732626915470),(26,14161666199),(27,123709487775768),(28,68010231782592303374811250),(29,284756434395002848873172688922),(31,123709756244001),(32,126458870415393),(33,136354945515551),(34,9731956871),(35,265742616732360733),(36,1013412174632329247),(38,313096169362284945817783084749734564593695),(41,8265123243002826063903),(42,58830448975883),(44,14698537099),(45,5132021625729912069624814656290847),(46,59488003666212613389503346504907972711),(47,64986515114354248252702858),(48,13892894855),(49,571990564692568890774989701235),(50,579425761895389517357621100689),(51,7896138809287613046923),(53,389324902861518497434492161155833337741343),(54,936862535705043083),(55,65289926773522866186215450),(56,113809922727967),(57,1117019165318111329),(58,123615579906890551083130902),(59,6751778579393078878234),(61,571996005596640434748028878879),(65,569518312461471699435135221875),(66,626467483314446979963070586995),(67,116561924391106),(68,6789226074075735179378),(69,19940752678827553204054194858099998751),(70,9335174032308114620610),(71,16617317563898506783108653452416507932),(72,118211392749703),(73,873778601589293190),(75,65288783350142316842197135),(76,9187320822454533054599),(77,22747184114783088289971882784206681702070412075040),(78,391858252256043039),(79,1013428677844263113),(80,6456608151267786874902),(81,7674777876003038527624),(82,2454456319384417372527687511588895),(83,8634058124474198917190),(84,69519949787682791498407968),(86,1013430327178403985),(87,16980574298),(88,9335065925025665384601),(91,9187316318855106994291),(93,409845160357314579),(95,544757697290793403921059741836),(98,136354475212833),(100,1139534415615557826),(101,911160442831256894228157595725),(105,1135030815652593821),(106,10551893412126692392967),(108,517972787932028935),(111,11437373169107428753439),(112,93695994163116321102151711),(113,136904701304985),(114,14698528846),(115,981902925864427635),(116,11342585991),(117,296761785104262134830914751935056557793395),(120,981904030141407347),(123,4464630028179209642009),(128,164715609259149500713049958810401129070618),(131,15033663521),(133,8265069188803591405599),(135,9335065897532975276065),(136,127558852821175),(138,8486470648441726771297),(140,53332488609824),(141,117659959230615),(142,9335061420875744280607),(143,30225322440372301496279046),(144,616559429491316288716578898035),(145,15975668589028874379286),(146,4422102624257213091369524367876211),(147,12550774955),(148,6490618686566638053016127802703897),(149,136904701427881),(150,75263638847072421918392459),(151,15503646887),(152,203417369329699),(153,58830449360938),(154,136354945843335),(155,10551893424771143294983),(156,2332724721747608004249684594130975),(157,571996610391704227035112325235),(158,123157785034785),(160,623997043438917401956225114134),(161,616528899539132577154924429334),(164,1013430325701976209),(170,1139547609419407541),(172,9150625516331157872755),(173,8302025738899793616929),(175,114363102224523),(177,3689785713937504026653),(179,111829881547431942942285874),(181,119857237680263),(182,4685716995400618433632805984452723),(183,16913268769),(184,1117019716349132998),(185,1058446529827037326),(187,1925234),(188,36558151416934245607417879290962927761),(191,3858483553703843089295407561766312127295119386),(192,2332729674414680884921992781348896),(194,1392782),(196,1121514516997644435),(197,9335092950472525799539),(199,76171514150219770190430323),(200,1288047087694594070),(201,1288047087694594062),(202,1288047087694561294),(203,15772106810),(205,554663030772336848386302378015),(207,8043600154838469697559),(209,15034179617),(211,1441218405171699737),(212,623989487689438321215653290072),(213,1392655),(214,3209999211993493667871),(220,8275463306768348995063006542135310),(226,873790146729820294),(229,124804368777350),(230,2072666),(231,977397681265098894),(232,873793445264703622),(233,873797843311214726),(235,9298212978622352441358),(236,157240565883023),(237,12282306727),(238,1008886590141939745),(239,15503532199),(240,810744151738220686),(243,55531847409723),(244,3763311450115121692678),(246,9335065925023383658641),(248,65894464010804413272228039),(249,69521278372140892583297054),(250,32040223834343382504955933),(253,70730204160225930347069582),(254,8486488680436113793171),(255,34759827313132031034253338),(256,13893066891),(257,100953238713362108937527310),(259,121502545149984),(260,1117019716349010086),(263,145657968881091017273216750488656086712330),(265,708177872841491424609757823007),(266,113811198943371),(267,9187577553475373555912),(269,12550758539),(270,15772115115),(271,15771984011),(272,123707540848664),(273,1053944578930204810),(274,65893319875754501448589363),(278,8707705472140105195665),(282,1121520016837673154),(283,67797645763702968127700817180873080865),(285,94904920068321883453857847),(287,2028387053913787259697558139781126),(289,70730425570698803507068954),(295,9335174021313199620256),(296,16617317561419300461217300369379508230),(297,413),(298,9187491965286881665169),(303,6899906541816393212043),(304,100617327632498),(305,950359589014364275),(306,3992146486540372919012540509698081887032860775),(310,30226724559584229713149986),(312,119305132630072),(313,8302030243050049241230),(315,247611886318976961277103169558),(317,21377026328424071203247655440330974143157364711430),(322,9187523502580377649304),(330,428),(332,1396146674501828646),(333,1040454673117929505),(334,1396146674501730326),(335,1396146124410372118),(337,103367400792108542871592982),(352,1139547610358931637),(353,55315034689386229911437448),(355,9150404769024338821150),(358,1121498023584948377),(359,1360014),(360,9335174021314005098704),(361,16912711713),(367,7505387856700126030729720984199195),(368,1414163272303001642),(370,1117021915707818015),(371,3910903417103307628550),(380,3689623566208507068444),(383,304929226564942226107159912208006857883679),(384,5030547647762217621910047659655199),(388,10551947481160811274251),(389,1121515618656944322),(390,247617327665905480359009861664),(392,1012721392360838498943123038222),(395,8486430071511235362848),(396,16616567037981821221848441492389183511),(397,175925887434784),(398,1859771),(399,75263934296753965173850257),(401,61484056442545548688442607980019204146),(402,53332220125216),(410,995415378846400626),(411,156546838286492651155526655015544204419082),(416,432),(420,846820508149572248923583791126),(424,103375480398456633684475911),(427,14362820694),(429,827042477460455760500823244872),(430,123707272380444),(431,11409670183),(432,470998320466051795553780915749505871372314),(433,8301967184955329085473),(437,11807051214343889190944),(439,1035941177416278150),(440,11437733474670207229983),(442,9150639029878819053683),(445,19109721485375612037220243545558081558),(447,4746653365566915461945483857084550),(449,1794162),(451,767553655654936990042514931746),(452,1135044009322422387),(453,136903225057464),(454,102265050841121),(455,63779392733266),(460,579425459663894030720105799722),(464,12765628834200420605963),(465,14698364986),(469,1121515617918664857),(471,7342497225312352008643820904333318),(472,8302007725051442905245),(474,911224822743391332763997691981),(481,113813212414094),(482,1139532215182966941),(484,1360011),(488,8301908631562835075126),(489,38884340954569406796267696363101347846),(492,13355924648407215857675),(495,1504246261309063182),(497,12322888955435275247623),(498,117659959230487),(499,19109802622441665846501988808920391706),(501,544759813907237043329574289551),(502,69521167565563016778768481),(503,977399330801049742),(511,1837523629186359375),(517,121510196502728),(522,15772418081),(523,517972787999858726),(530,2877885748975572738054),(532,343),(535,911230258850755473722701373472),(537,74961924229789240857280646),(540,981902380739747955),(541,98967791960232),(542,842273747646120104),(543,981901281160478835),(544,2028436572725059266782029164961798),(546,1116995523670302840),(553,7932937721842857205875),(557,1121522765885251784),(558,8634044614227690414194),(565,15772115086),(569,1540279456911474710),(571,1540278906820018198),(573,75263934301253165546471581),(574,1013430875457790097),(577,66498779098929819039178891),(589,846825948315481241548315213846),(591,15052993577442018426905),(596,297135835857889432578000748568),(607,1139534415279685789),(609,103371201177185291808202822),(610,1013423728632242329),(612,9187491972985744785565),(614,1008925627905581208),(615,5030617005654120920731282910216344),(618,436899197472727065),(621,1558296054712647754),(622,856683826994317094600625569815),(624,1558295504352788506),(634,247617327665887467060146372642),(636,15052993577442286829597),(637,29319845736439718850330655),(640,8486475169637500330190),(641,932351787238916129),(644,12282290311),(645,1013416579323601041),(646,98967590625448),(647,8302007724501284159645),(648,76473192207307014848250063),(649,9187491979034602627275),(652,123159127375905),(654,123159932780577),(655,481935743771099215),(657,1040445325121503367),(659,53330340937759),(661,12765628834750780792858),(669,1121514517198987417),(670,1585320401323098144),(671,8276094658304262991257186722897949),(674,1013412181545558074),(681,12214255649),(687,15705358563),(689,15705333875),(695,11409866894),(696,851283145655648413),(697,1139534413803233425),(701,1179762),(702,824254950284402785),(708,1121523315976560841),(719,128108541313192),(720,32989040082969),(722,1612348596895367238),(724,75264118786712700137881800),(727,69521277926230652866912298),(730,2072690),(732,933918),(733,129206240796814),(734,954878033860771985),(738,12214747190),(740,9187491972435988947089),(741,123707273224246),(748,7933054828628583522439),(753,68010121084111809313636467),(754,1121530463070650568),(755,13892706334),(757,7896026202248860622902),(760,856725237389638849465598566430),(761,1675405039931916340),(762,9335174024060434964594),(763,9187514500331140194418),(764,9187496482082192269426),(765,10470162465),(767,13087473697),(769,8633913996644156039340),(770,9298262513267900473459),(775,98967590600871),(781,4462655061344409536269463927890072),(786,76473745605125626037657794),(792,1532018),(793,1013393482733314071),(794,9187523507529656582328),(798,1135035763589070963),(799,93698613726890970654892070),(800,9187514500331140137155),(802,128657893703713),(803,424),(805,8486466158039661658246),(807,213311967100962),(809,1823976541990764550),(810,1841990940500246534),(811,224856839192610),(813,15033630753),(814,53332488618016),(815,3547451),(817,16644530296),(821,963870379506655255),(822,127008761233591),(823,1612415116274950179),(824,8634058125027579355278),(828,3514655),(829,17594266599438),(831,11807033199946923212832),(832,1040455772025675830),(833,1013428126678753425),(834,222108060123170),(835,8302025743848804311234),(839,450391852064268298),(842,8634112156672665083962),(844,2332724718724998253256490438705158),(845,481935193277063238),(846,3187015),(847,846826250805483333048840445974),(848,9335034399825521754145),(851,3547447),(853,202316918300751),(855,1117005969499996217),(857,15033983009),(859,3547457),(861,9150021957557917319198),(865,1824012830304206920),(868,6288161063098064325695458599387167),(869,10551929453568162258958),(872,119857237147681),(874,3481935),(875,3514703),(879,15503646862),(884,3514711),(886,11806956645352944926752),(891,3514715),(892,3948067152569081397327),(899,10201727009),(900,1053922586415644778),(903,127008090284239),(906,7505070978810781986970028349177906),(907,960673812940915499691307376719),(908,2028456387322359838346022978994186),(909,3416427),(910,3481963),(911,6863017558367844589683),(912,10551929453568162258970),(914,1121523315909517519),(915,103915594293390),(916,8523413693780991352947),(917,3416435),(918,3449203),(919,1013428127752462486),(920,972895731106128019),(921,123708548259985),(922,10551974509357457203214),(926,68010231737543660301041803),(930,8043618185727237685262),(932,396364600662482975),(934,103368729011731642826022991),(935,53332220174368),(936,10551929440923711389721),(937,544988887131815968),(938,1117006518786801784),(939,53332488683552),(940,27506272499040244306853919),(949,30790016974870),(952,14362787926),(959,66528238829624),(965,420),(966,409845160357371918),(969,30226576990133590396829724),(974,118207701319704),(976,17594266632214),(984,113256207884318),(985,14942272545964605792262),(988,15089702383366206349318),(991,1666466566462398514),(998,53332220182560),(1002,11585257889863207108638),(1003,409871001766641678),(1006,261232419095527430),(1013,517972787932479526),(1016,9298280537014675341427),(1022,14351832620417824284678),(1024,837749804301860922),(1025,10470228001),(1026,9187460451637516640371),(1028,7600900817820719300686),(1029,517972787932512298),(1030,138550546104488),(1039,66527366414392),(1040,8043753311868605218931),(1042,1441184320109936669),(1044,1139547609419415666),(1046,174),(1048,8523377665534265466995),(1050,86445058993852977741291542),(1051,86446239720617418101612566),(1055,136351656902713),(1057,981902930294153331),(1059,14362001441),(1061,463919145969901590),(1081,2877845207782632013830),(1084,9187519000082476769395),(1089,63779392602162),(1091,6715263409007521685530),(1093,4026990624),(1094,544992186270933048),(1096,15503655095),(1097,409860003831472142),(1098,86446239720617418101612558),(1102,6863013045421294633075),(1103,76171514150217021142925427),(1112,18438295717155610491609113),(1115,9298280537015010918515),(1118,7261716727097430492021553269260367),(1119,1441218405239021600),(1120,1666451723256750181),(1121,409868250168680467),(1124,76171514150199426809127027),(1126,2176968032515577339926),(1132,76171514150199426742018163),(1136,100948884998028436179181582),(1139,9150625516333104226419),(1145,15772000398),(1146,8302016736099458162803),(1147,7785363769252576936051),(1151,517973337956999210),(1153,569518312498392242719450267763),(1156,856725237389638826925274415130),(1160,981904029939548275),(1162,1504255607157866510),(1163,1504255607157899334),(1166,70730646787462470421659686),(1168,7158178969948368552070),(1169,9731956875),(1170,708163969013839111175342243872),(1171,1117019166458323040),(1173,11437373169657520209951),(1174,1396207697397170198),(1175,10551947470165694996502),(1178,932357836364963985),(1181,13892706439),(1184,8486484160886587252763),(1185,139103053250593),(1191,3481959),(1193,1103501769634365555),(1199,10551974489564368805902),(1201,3547423),(1204,1121523865665069209),(1208,1504255607157899278),(1209,7158178974346951868550),(1211,15033565217),(1213,1013423728900579470),(1214,1396182408629731366),(1219,10551803340134145040406),(1220,3514721),(1221,707150362641645626),(1224,138548264124550),(1236,1139534415279661201),(1238,9150593984536427307062),(1240,1121530462063755417),(1241,1117015865104793657),(1242,986407080079843475),(1245,14430003350),(1248,3416411),(1249,3383355),(1250,1035945575462789254),(1254,827014676446789737160865398798),(1256,86441553801710807428620317),(1258,138550948626493),(1259,1035930179346415677),(1262,15503745190),(1264,1612355193964904486),(1266,1053905541636317214),(1267,6863013050369298194547),(1268,8634112177563386011744),(1269,8265123215508995563547),(1271,972895731307700371),(1272,118211795427475),(1273,1035930179346415643),(1281,118761685803158),(1284,102816082665614),(1285,32989308665882),(1286,1103484175300837491),(1289,83568722632727),(1297,3449191),(1299,15436832870),(1306,13208413755560050876454),(1307,109412029908202684592807978),(1312,9150593986729276547159),(1314,123709555318944),(1316,1121530462734835865),(1318,119310837670039),(1320,11409686670),(1322,100617461899411),(1326,1121520016703504534),(1327,1013428677710037149),(1330,708171223601909577270332014624),(1332,409860003831472150),(1334,1040449725517127830),(1335,1121530463204606041),(1338,15034179680),(1340,1612355193965133894),(1342,1657384043480358991),(1343,8486515704233438339277),(1344,968382784086392978),(1346,1585320401323024416),(1347,13892706443),(1350,517946396431958042),(1357,8486475169637500305608),(1359,1121520017039089872),(1364,14497276099),(1365,52896887902251792209158279),(1372,4462635249165255837419295248351370),(1374,9150548933144977547322),(1384,123708816728209),(1387,1121523315976626377),(1393,1049465171444301974),(1396,136901546647641),(1399,1049462422799835304),(1401,873794546387083410),(1404,1666466560019808338),(1405,1013426478418354370),(1411,15975272211790069809183),(1417,1139547610359202005),(1426,1630361895557636173),(1436,12618090908207934595091),(1438,788210208870621214),(1439,8560329705974532849870),(1442,112443752355270242096283730),(1443,113648177664786774172270688),(1445,1035941169831927838),(1448,842273746773524627),(1450,1585320401054588960),(1451,62569069307998211073687698),(1452,1121520016703463627),(1456,8634058125027579117706),(1458,139101912785034),(1467,127005338452137),(1470,8265118744350733107257),(1475,10552672637127210827790),(1476,972895730300936330),(1477,58639802162356030840946826),(1478,873796744135131270),(1481,70730204160208885702017159),(1486,1040455773166624934),(1488,111829918476942290041921591),(1491,11437499272096421175334),(1494,445884951620042758),(1496,12765664862997775466522),(1499,9150638968851158327395),(1504,100063678767134),(1506,12617969311018801094687),(1509,127008761045127),(1510,837768498281513018),(1514,56826413423925238221193362),(1515,98967590600734),(1516,1531934),(1519,8523413693231168536710),(1521,127008760193063),(1524,1135030266030686301),(1529,8634112154473641828406),(1530,968374537145409671),(1532,56826413423925238221193367),(1534,842269348727054478),(1535,851283146326794409),(1538,9298172442926029996188),(1540,1121530463070388391),(1547,7637825846010816356518),(1550,15638143161),(1551,1121523315976298665),(1553,1013423729169260689),(1557,11437526309087280939039),(1561,117112015798416),(1562,1135035755065368651),(1564,6752183951195412414550),(1565,64986515114354246910296094),(1566,8597218685024632193230),(1568,1925150),(1569,9150625516330419536014),(1570,8634058125027780444298),(1576,13208386729564038815782),(1580,69521204589668203077222534),(1581,9187577528183787217063),(1582,416),(1584,1117019716348870822),(1589,199018785882147),(1594,927837741647061136),(1595,968375087236792473),(1600,10551947467966604615705),(1602,102816082436235),(1608,968374535332282392),(1609,75263934278737916188688529),(1613,11437499272096421175318),(1618,981886983817388059),(1621,8265123242997524987979),(1623,13825957966),(1627,85768014356507),(1630,963872585039691799),(1634,1441184869798633497),(1637,7932973744041330139274),(1643,6863017558368784269427),(1647,3763586179589405425670),(1652,129206509232267),(1658,1121530462734844057),(1671,104576031409769848825667615),(1672,104576326629737570555781146),(1678,819734302857355287),(1682,100617059377294),(1685,7158165463545855164550),(1688,8043744286519219970071),(1691,1139547610023633080),(1692,123159127916625),(1697,8264983604474263158880),(1701,13893132430),(1702,111829881506892948957519927),(1707,837755302261809179),(1712,1135026965347295259),(1718,8671005660219421614219),(1721,8080642292017880490119),(1727,9187518998981891260583),(1728,119857236893723),(1729,968376736571383955),(1730,1612398076126617698),(1735,12322888965331752706062),(1741,1135035763588194379),(1746,136351656124446),(1749,10552181678238582693913),(1750,64987511238522682488291475),(1754,136349642858526),(1755,12322906976431257542670),(1757,108203325485547936780312655),(1760,9335065932722649645114),(1763,856689267750810177992959418399),(1766,981868287690743863),(1769,1116976276444995614),(1773,104576326557677776622018591),(1774,104579573292723340455665695),(1775,13893034119),(1777,916146359718112981084990226462),(1782,13892722831),(1784,571993285735001815661434486886),(1785,1121520016703488160),(1786,616564264862611900152912478359),(1787,1630431714076123171),(1795,1121496924475826326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b420082030e9d 0x2e614a86d70cf6 0x1eac1288075093d 0x24342ab8b25104e) (w 0x1d3c355848d0242 0x18dc08c82530e46 0x47405c808100fe 0x26c62e871b03fa)) (q (w 0x94029807b009a 0x1b5c470867a809b 0x14fc0474075852a 0x1c8c38184010d56) (w 0x1fc32a834f04a6 0xd3c59c80750102 0x19bc51382950dd2 0x1341ab878b1446))) (q (q (w 0x13603d805309a2 0xe0c02680e500a5 0x30f430f404d80a6 0x13453a805280eb) (w 0x2aa425d8116809b 0x1ee00680171376 0x4dc22087b90325 0x2be2047c2950cf2)) (q (w 0x2a6c04dc5e50832 0x23c22581b88173 0x79c3a78a850882 0x4dc02382530e06) (w 0x218a047c2950cf2 0x3be02680e5823a 0x42c047c827011d 0x14c08e80ef09a2)))) (q (q (q (w 0x21f2077c11d1176 0x22ec43184d1011e 0x42e1c18052811f 0x52c14f81bd03d1) (w 0xfdc3e641198492 0x1c3c2568df0823b 0x1e42090cd4b0aea 0x8c4f040f781ee)) (q (w 0x288c07f81e50cf6 0x32c32e40238f16 0x6fc17340cb8806 0x52e00f8a8d01f2) (w 0x21ca0bec4a10649 0x1543ff80a10496 0x21dc33d80d90d2a 0xca0c6c3d510ea))) (q (q (w 0x32a019c91d068e 0x25c2065c2530e46 0x15e03f819300ae 0x21d443682a310d1) (w 0x1e820d0c42900ff 0x40c01441b99aae 0x141c27640298c66 0x54c0a288890f76)) (q (w 0x71e194832b027e 0x3b40148a0306ad 0xa5433c87a10e42 0x81a014c867038e) (w 0x1ec435d41c9891a 0x244c24a874e83cb 0x10d439841e79176 0x124c06c869883d3))))) (q (q (q (q (w 0x106403a83571b1e 0x2c942ee85e10bd2 0x2a144f2848d07b2 0x1f843f682490e9e) (w 0x1b5c3f487d30fb6 0x1e2c39682951312 0xd6a0f5cc5d0e36 0x17720f7c7170d3a)) (q (w 0x17943f685e913ca 0x1e2c39688050e1e 0x326c076832283ef 0xd0435389e50492) (w 0x80e3c5872d1446 0x1f4207bc0f710f5 0x2af407b4205898a 0x72e0e5843281ef))) (q (q (w 0x20b20fcc1f91059 0x8bc41642078466 0x846393882c841b 0x20b210cc9351059) (w 0x2ff4416422796ee 0x8ae579882c8453 0x20b2117cc171059 0x10ec416423197ea)) (q (w 0x8e6611882c8467 0x20b2122cbff1059 0x316c41640a38146 0x93661d882c848f) (w 0x20b2128cd251059 0x33a441642579412 0x9be2dd882c84b3 0x20b213ecd6d1059)))) (q (q (q (w 0x17c4164293983e 0xae65c5882c80bf 0x20b20f0c1e11059 0x148c41642bb8ae2) (w 0x19e033882c857b 0x20b216cc6031059 0x321441642db9ae6 0xb8e5ab882c85bb)) (q (w 0x20b2173cb3d1059 0x2f2c41643059556 0xc564f3882c861f 0x20b2190c4451059) (w 0x15f441643258eaa 0xcbe490882c8657 0x20b2198cc431059 0x8b44164215842a))) (q (q (w 0x48e091882c845b 0x20b219ec5031059 0x63441640a18142 0x18e031882c831b) (w 0x20b20b9c1731059 0x99441640b7816e 0x7ee0fd882c84cb 0x20b21a1cc751059)) (q (w 0x5b441640898112 0xd16229882c82db 0x50a1a5c00b108d 0x23431141438842) (w 0x9d4342408d8b36 0x184445f80cb0d86 0x1cfc1a5849d0942 0x270c446881f0d6a)))))) (q (q (q (q (q (w 0x16443f487d30fb6 0x1fcc3f6828f1b4a 0x32e2d180250fce 0x1eb21a6c1e3059d) (w 0x1d7c17a848d1352 0x1fb41aac88b103e 0x32c3fa828f1b4a 0x15321acc0250fb6)) (q (w 0xd6e0cc84bf1286 0x36943fa87ed04e2 0x940658359051e 0x9c6139854e8197) (w 0x32e06580250fe5 0x30f2139c14b0325 0xd6631386230f7e 0x20141858b13010d))) (q (q (w 0x15ac2b285dc86d3 0x1d7c2b98a1286db 0xd0435381ad1936 0x840de811e835b) (w 0x47e36580e10e42 0xd0432f823b0359 0x1e2c396824906da 0x1c1c5688802835b)) (q (w 0xdde1ad84c7046a 0x17fa1acc4b306b1 0xdde1bb835b098e 0x3fc32787fd04e5) (w 0x258c29388cd05e6 0x1e2c396836d0682 0x23ac11d82738492 0x1cb41b687f5104e)))) (q (q (q (w 0x168c1a0878b0cbe 0x10540cb82490c56 0xde60d982548477 0x63c54f840f0ed1) (w 0x1da21bec4b3100a 0x40c41a83918b92 0x18dc436837d0ee2 0x19e4433823b051e)) (q (w 0xdf631580cb052a 0x37cc2a68389031d 0x6d43b443958966 0x15144ea85a10f22) (w 0x40c31b81a0836b 0xdf40da83950ee2 0x8ec315828f0fb6 0x52c3d041b58196))) (q (q (w 0x258c3fa8b871ac2 0x115c44f414b8682 0x52a1beca5d042e 0x6d431585a30c6e) (w 0xe3412a8768836b 0x7fa1c6c19910ce 0x7fe1a587f51ac2 0xe5e0cc847b02b5)) (q (w 0xe761c6863703fd 0x6d4065823b0c56 0x22c466240cb82ee 0x1ad43fa87ab056a) (w 0x84c3fa41b584a6 0x1f9c24a82c6873f 0xb1c3f343a58fe6 0x32c1728c40858f))))) (q (q (q (q (w 0xbcc0de83868197 0xd04353888b174e 0x9243c5872d06da 0x17b466f863e85cb) (w 0x1dac3bf86a7020a 0x1254179c2490682 0x12341ad87f4870f 0xa3c5e0834b05e6)) (q (w 0xbce3ed87e90fa6 0x2361d5808d0c4d 0x1cb42ee8225071d 0x3bc3ed42258f16) (w 0x168c0a5435b90de 0x12120a5c62b10fa 0x18dc0a543a981da 0xeae6f681848297))) (q (q (w 0xe5c19e43b392ee 0xca411c8018867b 0xcf40068013002e 0x32c1ce823a801b) (w 0x4e0bb862b0296 0x1dc424685910405 0x1f6c6d283a5058e 0xa3c01287f30fda)) (q (w 0x7ac3f740cb8026 0x52e06580130fce 0xb6c01a830b0901 0x73201ac09106ce) (w 0x12ec0f441eb89a2 0xe8c0f58991036a 0x32c147807b006a 0x634390403580b2)))) (q (q (q (w 0xd044b187db0206 0xa3c01a87710026 0x53c010823e80f7 0x258c365872101c2) (w 0xa3c3b883410d4e 0x1e2c396824906da 0x8fa0c6c8270fea 0x258c3658721029e)) (q (w 0x1cb4124836d0682 0x7ac0c641e98f16 0x23aa01ac03500f6 0x7ac3fa828f011e) (w 0xad40014035806a 0x1ffc24684bb0f22 0x13d4445400390e2 0xe3c1488241083e))) (q (q (w 0xd1c2f487eb0bba 0xcfc00188210bca 0x1cb414a8369100a 0x219c43887ff0f16) (w 0x4c43b869510ea 0x1ce42f9400390da 0x2f1422680d90f66 0x89436587210482)) (q (w 0xc3b881670842 0x1ba41a08963051e 0x18243c5872d052a 0x21dc34a88750ffe) (w 0x1f6c43e886d0026 0xe01a80cb10de 0x9cc46b815307cd 0x1cb4124836d103a))))))) (q (q (q (q (q (q (w 0x12ec6e6407b8f16 0xec44585e502a6 0x155c2ee808b0bd2 0x1cb4124836d0c12) (w 0x3fc212408f8f16 0x24bc39a8a8d01f2 0x258c04788d51282 0x636009807b0682)) (q (w 0x31ac40784d91519 0x1ec0c681bf0262 0x317438d878b0e5a 0x23c472407b8026) (w 0x201403d881311c6 0x7a203dc01307aa 0x1b2c0708021037a 0x258c147807b0ee2))) (q (q (w 0x1e1a03dc3410d4e 0x123425d830d056a 0x1f4c6f1877103ee 0xa3c03d87e70fca) (w 0x9241b680350196 0x4c3c5872d0006 0xc029814a8007 0x68c28e4003806a)) (q (w 0x10409e85571a9a 0x1cb4001834b0c8a 0x2402001c0130f16 0x239448588b5085e) (w 0xd612987230e06 0xca029c0a91209 0x1dc4076829700fa 0xa3c39087a10326)))) (q (q (q (w 0xce009834112c6 0x1dc42598b130d0d 0xa3c3f78025035a 0x18ca03dc0030026) (w 0x9dc3e5877d0a16 0x2a63f788b5008e 0x11c3d184c50f91 0x225c17287ed056a)) (q (w 0x52e01487de8197 0xacc4d8811f0ee1 0x222c33f875f0562 0xa3c262814913aa) (w 0xdb41a086a712c6 0x52c3c5872d0492 0x1fd208fc2530d6a 0x47c0da418d804a))) (q (q (w 0x1cb42ab85dd0bd2 0xc06582490f16 0xe8c009862d121a 0x9dc1ac866a823f) (w 0x1fb445980530562 0xa3c0e1855705ca 0x1e2c396824906da 0x1b2c06c81e88347)) (q (w 0x7a20d6c34112c6 0x1d7c36580e10042 0x52426380750ee2 0x258c1478827036a) (w 0x178420c83410d4e 0x24340d185dd0bd2 0x634124878b0e5a 0xe8c00180130296))))) (q (q (q (q (w 0x85a08fc11f0c5a 0x59c2f48771100a 0xe4465241bd8bba 0xa3c01281bd0066) (w 0x21d4433878b0e5a 0x21b400988770d2a 0xce001811f0fb6 0x83c02885cf07bd)) (q (w 0x17842ee8449084e 0x1e2c39682950dae 0xe6c2d685c1146e 0xffa0e1cc5d0e36) (w 0x14ac27083df088e 0x1a3c32b805500a2 0x28dc1cd81c30482 0x1bdc36b803310d2))) (q (q (w 0x1ffc62e871b052a 0x21dc34a887510e2 0xce009811f10da 0x1ec02385150f95) (w 0xcc009814b0fde 0x6cc0f640558006 0x1d7c3f287d500f7 0x201404741e9804a)) (q (w 0x1f9414781ad0ee2 0x155c0f481bd101e 0x197c14780cb00aa 0xc3c5872d0682) (w 0x1560198249023e 0x1dcc02385c90f81 0x155c0c681bd0fca 0x1e2c396814b0196)))) (q (q (q (w 0xc08f8249121a 0xcc0098055051e 0x1d6259807480ab 0xd52047c81d0151) (w 0xa3c01287f31b4a 0x40c33782768153 0xa3c3b887151bc6 0x1cb4124836d1446)) (q (w 0x2a402940cb8f16 0x1d40654053851e 0x177420c85e900a6 0x52c04781a30bc2) (w 0x1e2c396824906da 0xc08f803300aa 0x28dc40340538026 0x632047c1bf101e))) (q (q (w 0x177420c85e900ea 0x1cb40d180cb0bc2 0x243412480030f16 0x4c029811f00aa) (w 0x2c407b40338066 0x2c0cc8867071a 0xddc01240538696 0xd2c02982491bc6)) (q (w 0x4c3c5872d0c5a 0x59c14b891c80ab 0x21b40d08869069e 0x1d6009887510ee) (w 0x1cb41a580251bc5 0xddc12480130f16 0x1cb4316805500ea 0xcc1a580030f16)))))) (q (q (q (q (q (w 0x63203ac87d00ab 0x1540c640a9801a 0x50445380d28197 0x1fd41a58103007e) (w 0x15400180a90196 0x1540ff40038066 0xe019800300ea 0x860a780210231)) (q (w 0x38408186cb0e42 0xc02187da8067 0x4846d5879080ab 0x158c3ed835b0e52) (w 0x4c1a089630006 0x4c2b18ad710de 0x73203ac0550006 0xd6c08183d506f6))) (q (q (w 0x1ffc00185750fb6 0x1d4147877110de 0x1edc64081cc80eb 0x15343ed85450442) (w 0x158c56b8dc10966 0xc009834112c6 0xcda02ac07500aa 0xf540e684210176)) (q (w 0x72054c7ff0aea 0xad4495824b0482 0x2a443481370442 0x40c3658721009e) (w 0xd0435389630006 0xa3c3b888710ffe 0x15603a80550fb6 0xb9414780431b49)))) (q (q (q (w 0x37b43ad40758aea 0x2a656b87290242 0xb8202dc62d00b5 0x1c8c53e83130b4e) (w 0x1e1c4d885e90bba 0x16c3f087ef0fce 0xa3c05480110b1e 0x1cb41a0865f04a6)) (q (w 0xad415882490f16 0x4c2b1857505ca 0x46001805500ea 0x1f945d08ae90301) (w 0x9241b683d50c5a 0xa3c3b8878b0e5a 0x1f841368b5480b7 0x1e1c04683b700b6))) (q (q (w 0xcc3e987df0fce 0x1c0c14780110ee2 0xd04353896304a6 0x1e2c396824906da) (w 0xb9415a82b30562 0xc02a80750aea 0xcc26387868023 0x1c9457d87710a22)) (q (w 0x29a02dc575051e 0x10643168481068e 0x15cc1fb85e91106 0xdc06485490c46) (w 0x9242b18ad70966 0x1e1c2b9875e811b 0x16c04687710066 0x1a9c4b1828f0296))))) (q (q (q (q (w 0x34dc15a80130682 0xb9415880750022 0x46001857500aa 0xd4402780fd0009) (w 0x12346db8473178a 0x5d42a7854d07ee 0x10845d884db09de 0x18b4434886d0736)) (q (w 0x1ffc43b813d00a6 0x1ba436b834b0332 0x1600982950dee 0x36943f387d3070d) (w 0x15d41478043018a 0x9241b6834b0006 0x1e2c3968011000a 0x13740ab865480a7))) (q (q (w 0x16f202ac34b046e 0xfcc5b080690906 0x154261834707ea 0x40c08280fd0fce) (w 0x1a8421081430262 0x14c2c483c50c5a 0x1acc083865b1bda 0x158c147864512ee)) (q (w 0x1bdc374834b0006 0x14124836d052a 0x4c3c5872d0022 0x10c17987f280ab) (w 0x15d402a800d0087 0x1c6202ac0110006 0x1f9c0ab8917076a 0x343c07e8bb1089e)))) (q (q (q (w 0x50c6fb839b0a3e 0x14640e684211742 0xc2b1864500a6 0x1b5c12987230696) (w 0x317438d82950dee 0x44002824906da 0x154009878b0e5a 0x141bb8042800b)) (q (w 0x1600880030aea 0x3bc475401190fa 0xcc3fa40538fea 0x14c05480338ee2) (w 0x1a9c4b18563051e 0xad400280130682 0x4403a857505ca 0x843d040138006))) (q (q (w 0x1a9c124829f0cf6 0x297407687f50682 0x33d42f488830832 0xad41588249006e) (w 0x1d4009803305ca 0xc2ba828f0022 0xd043538963000a 0x4f402487da8023)) (q (w 0x44002816e8027 0xc2ba80428043 0x1e0a001c0210022 0x66445382d304aa) (w 0x1401080030067 0x162da80038022 0x116c2a6401190fa 0x3146d2888c8043)))))))) (q (q (q (q (q (q (q (w 0x10e1a587e70fda 0x1fd2024c4bb0e1d 0x2642029c025000a 0x17640d7806d02f2) (w 0xcfc3c184ef0b7a 0x2374035806f0672 0x14c1c184bb1ac2 0x229c1a089630006)) (q (w 0x440da80470fa2 0xe0c1094055800a 0xc14780550ee2 0x42c002834112c6) (w 0x5bc00287f50006 0xe7c3b84055800a 0x13242a680390a0e 0x1f4426384c50362))) (q (q (w 0xc1478029008e 0x258c02980550022 0x1fd40da80050682 0x632001c011000a) (w 0x1400180550066 0x1f6403987e68007 0x218a002c0250006 0x179c16740118006)) (q (w 0xc3ec812f0053 0x4201cc025000a 0x23cc00a40118c56 0x377c6a580930312) (w 0x37b44498772808f 0x964023405380fa 0xe4c6ed88dc808f 0x14c02383570c96)))) (q (q (q (w 0x31743fa89c1032e 0x18ac31b80b71bbe 0x16b202ac0110072 0x195439d405b8b9a) (w 0x3ec27883a1168a 0x1e2c39684fb0842 0x26c242406994d2 0x3b40348771100a)) (q (w 0x1d1442980d914d2 0x1fec42486090c5a 0x2fcc42e802710aa 0x1cb442d82950dee) (w 0x1f6402a80390f16 0x1a600188630006 0x2fc0dd85bd0145 0xd1c1a6891c80d7))) (q (q (w 0xf1430d406d8786 0x37b444a81bb0606 0x14ec19f806d00fa 0x18b402a880506d2) (w 0xb0405b8bcd10ce 0x335a036c03900d2 0x1e442f482cb048e 0xd5c21084d50bb6)) (q (w 0xb04437869500da 0xd044b18069039a 0x15401c878b0e5a 0xf1403c806a80db) (w 0x1ebc045406b867e 0x1f2c4eb85570f8a 0xda429d804b00d6 0x18b46ef8609100a))))) (q (q (q (q (w 0x1f40f082111a96 0xbd405b82c11126 0x1a40e6815300ee 0x1be03680550072) (w 0x1bc1ab8ddd0c95 0x377c036889300fa 0xa5437b8069039a 0x14ec025806a80db)) (q (w 0x2dc6ef880506d2 0x12e181862d0582 0xa5437b82df1761 0x317438d878b0e5a) (w 0x179c325406b8842 0x12c1ab806b0726 0x2f5c4f281630f5a 0x1fa43ed87e70fde))) (q (q (w 0x1b43f687df0fa6 0xb0405b8ddf00aa 0x12e0348039039a 0x8641f8811d0ee9) (w 0x26d4246830b074e 0xe46ef80590126 0x12c31e8d4b00d2 0x7241f5406b80aa)) (q (w 0x30e40298435136a 0x64c3ba80ed027e 0x1f46f68a870cf6 0x258c6ef846700d6) (w 0x1a4025887d0682 0x31442ab805a80d7 0xb3c0f1890d120e 0x317438d878b1446)))) (q (q (q (w 0x12c6ef864b0726 0x156035805500d2 0x15402dcded0f05 0x12e02587f50096) (w 0x12c0bb40558b6a 0xc02a886280d3 0x1ae10a82d880ab 0x17e46a5845d0126)) (q (w 0x1a42af8ddf0706 0xe602a80390096 0x1e84461801f04f5 0x258c6b088dd170e) (w 0x317438d8c6b0682 0x192c1c987f5121a 0x377c03483830072 0xe602580550b6a))) (q (q (w 0x1565438ded0031 0xe0c3af805310f9 0x12c2da80391bda 0x12e31688628073) (w 0x1c3c02582ff10a5 0xf5400180270fb2 0x1d7a025c0390aea 0x37b43b480699126)) (q (w 0x12c0e686df00fa 0x16c36f406d8072 0xe4025806d00df 0xc43185b50097) (w 0x16d402d80390dbe 0x29540b940398096 0x25dc32d81dd1bda 0x154c005827d1bbe)))))) (q (q (q (q (q (w 0x612025c0030072 0x192c1c9880b0416 0x2c4bb80411bda 0xdfc5b0406d9bbe) (w 0x78410a8075830a 0x94403683830bf2 0x142af89771bda 0x377c005804b0c8a)) (q (w 0x1600180390aa6 0x14001829b0aa5 0x9a40fa40058072 0x51417a8a0b1116) (w 0x12e0128c408073 0xbc023826f0c95 0x227a023c011016e 0x1b6259880513de))) (q (q (w 0x1eda023c0470095 0x1e340368cbd098a 0x1f6c43688010cf6 0x11c03e805310ce) (w 0x18ac31b802f04b2 0x1d7c00280110096 0x460bb80471bda 0x2ec465b810f0fe9)) (q (w 0xd2c1c983ad0fca 0x1bdc01287ed0fe6 0x8e43af402f852a 0x4c0068025005e) (w 0x460bb80050022 0xe4c1a385a50b59 0x1d9c11c8ded12f6 0x1e2c62e8a230e36)))) (q (q (q (w 0x21742e2885b0aae 0x4e00180050022 0x288c62881e30051 0x1fbc3f6878b0b22) (w 0xbe00880250fe6 0x2712023c06b16c9 0xfc4023833916b2 0x14160862507e6)) (q (w 0x11e6a580111bbe 0x236089843514b9 0x118c15082a501a1 0xe242cf85e50c6a) (w 0x13a427385490d0e 0x192c53f851309d6 0x1641678093011a 0x377c6a580470c7a))) (q (q (w 0x11e00280b70022 0x6c428a8a9f1979 0x18943c6867b0f6e 0x1a443387db049e) (w 0x37b403e8005039a 0x166009802f008e 0x19ec16580f50f55 0x1dec3be875f00ba)) (q (w 0x29fc3c582351446 0x15400b808d06ae 0x1f46f680590c7a 0x377c002802f008e) (w 0x63200bc0110026 0x11e00b802f8b6a 0x2bec043815f0e79 0x17dc04f80930d0e))))) (q (q (q (q (w 0x446ef84b308ba 0x140238013002e 0x1ac03a40559a96 0xe0c2fc8ddf00aa) (w 0x5c02380110abe 0x11744c840478026 0x15654385b51bbe 0x19ec44a84c51979)) (q (w 0xd044b188670fb6 0x16402987f480b3 0xe0c023807d00aa 0x4c00b85b50022) (w 0x37b41384011800a 0x34012875f081e 0x4600280110332 0x215c3fd803b1091))) (q (q (w 0x1f640a285c50006 0x142e587b505ea 0x1ba009c0031092 0x5e00880130c56) (w 0xa609780250051 0x1542023c0110026 0xb2c30e83b1036e 0x37b454383e902da)) (q (w 0x158c36f866d0222 0x5c6ef812f13ba 0x14023802b0026 0x16d403740178022) (w 0x4e0098011002e 0x154c002800d0051 0x1600880030026 0x2c4383807b1005)))) (q (q (q (w 0x42c3ec40118332 0xc07287d88027 0x1343fa4017800a 0xa600b862b000a) (w 0x4e00280030025 0x7940ac83ed06ad 0x12a2015c0050fe6 0x2c9405c83730252)) (q (w 0x1fa43e987ed13ca 0x1ad423386090fde 0x11e225848d04a6 0xf242428b8d0499) (w 0x1234023812f0276 0x1d3c32e871b0e56 0x1f8420087df18ba 0xd142b1802b000a))) (q (q (w 0x1402687e706b6 0x335a023c029002e 0x2d2c16587eb03c6 0x5540c587870fda) (w 0xd5c3a7848d092e 0xac3f787e1008e 0x158c002804d0fce 0x1343fa80170052)) (q (w 0x13200bc017000a 0x16e400b8013000a 0xc3ec4013802e 0x7f444e4017804a) (w 0x36ec20b835703c6 0x16443f086370fde 0x253c01287ed0fe6 0xa600280170c8e))))))) (q (q (q (q (q (q (w 0x374c015c5730fe9 0xa4132835703e6 0x191c4a787df0026 0x1fb43f9875f002e) (w 0x1fd2014c025000a 0x11e01284d1015e 0x32440d386830f59 0xa407680470692)) (q (w 0xa5435a86e90ebe 0x1fcc3ed87df1386 0x5c01280050026 0x253c6dd88ba802f) (w 0xbd401d40298c8e 0x1f642e587b5028a 0xc42487fb10ae 0xe0416887f08077))) (q (q (w 0x2b8c244842d06de 0x21f2023c4b314ba 0x2e42098a9f0a0a 0x12cc31b87690d2a) (w 0x1400b878b0e5a 0xe43e5404d8026 0x1f4201cc8f10fde 0x2a7c28287f5130e)) (q (w 0xe42ab80b90826 0x258c32084b30d06 0x14e3c5872d0682 0x2e42a481cd0711) (w 0x1563c5872d0966 0x15428381b90ebd 0x134029877d0aae 0xd1402380ed09a2)))) (q (q (q (w 0x1401d8637016e 0x1dea026c0170026 0x19043d089f30d06 0x13400980050fda) (w 0xd1405b804701da 0x4c00280170076 0x1fac28a8038808f 0x78c3158a9f123a)) (q (w 0x240c3f883470702 0x20c24488f70862 0x12cc05b8a5d15c6 0x1400b803b068a) (w 0x1fd2026c0470026 0x30f43f84053906e 0x14c3418a5f0bc6 0x1400986410966))) (q (q (w 0x20dc2f887da80a7 0x140454f84ef0a2a 0x14c3158b13087e 0x1bdc02680ed0226) (w 0xec1a0829512c6 0x4c00b84b3000a 0x1a0c4eb404d808e 0x21d432080770ef6)) (q (w 0x1343f68941000a 0x5c009803b008e 0x71c3a88794808f 0x2b412a84c70fbe) (w 0x524492404d8366 0x2752029c0051102 0xab4158888b0c5a 0x209404587ac80ab))))) (q (q (q (q (w 0x123431382b11116 0x163c02a80ed1096 0x1fac2bc81e30ace 0x155c029866f069e) (w 0x253c304804d0072 0xd044b186b70c8e 0x1e0a01cc03b0c6e 0xd5c1d180390c5a)) (q (w 0xe60098017008e 0xd5c026814914c9 0xe43bd8875112e 0x11c1a089630026) (w 0x23641564039802e 0x1da416585731c0e 0x219c03f80ed197a 0x1414a86e906ae))) (q (q (w 0x1d444b48794809b 0x14e19981c70b3e 0x275417a85730f09 0x20dc6c080f500ee) (w 0x258c009805306f2 0x310448440538682 0x1f7c3f28379196e 0x4c01d80b700a6)) (q (w 0x11c14a86f706ae 0x15601c8017000a 0x1df202cc62b0f05 0x1643b787731b8e) (w 0x1d7c14a86f7000a 0x4c01d804d00aa 0xe400b804706ae 0xc7a01cc383002f)))) (q (q (q (w 0x17aa01dc5f7066a 0x943b3803b07a2 0x212442687d910a6 0x5c00280130006) (w 0x69c01b40478072 0x1f7c341847d0f5a 0x1adc3ed8005066a 0x374c40f40378682)) (q (w 0xaa026c7f31b6a 0x136026802b8fbe 0x1fcc3af803706ae 0xe400b8013004a) (w 0x190401d857a806f 0xe400b8013000a 0x32941fd817e8077 0x21dc1bc839b0df2))) (q (q (w 0x219c3ed886910da 0x1b5400287ff10e2 0x15614a86f70c8e 0x75416480ed0111) (w 0xe400b8053106e 0x11e1a08963008e 0x1fd402388a706f1 0xec2da835700aa)) (q (w 0x5c01c803702ee 0x5c2da87830026 0xdc2da8906806f 0x1f41af4017802e) (w 0x1f646208374806f 0xbc00b80250006 0x282c18c888a805f 0x1ed40a282f50f42)))))) (q (q (q (q (q (w 0x1fec42b85cb0fb2 0xe600980031092 0x16d401680850315 0x4bc002837913aa) (w 0x18a009c0170026 0xe409780050686 0x1bb4009857b002e 0xbc01c82530d6a)) (q (w 0xc9c3404013802e 0xc00b8013065a 0x5cc111856e8027 0x1c173832b060a) (w 0x43401e82c30012 0x40cc80030aa6 0x1f9c32d810712ee 0x1fcc00980030aa6))) (q (q (w 0x1341a54007804a 0x1c00980250fda 0x16e2003c0250ebe 0x4c001855306ea) (w 0x1e003804b004a 0x236428e874d1c0d 0x248c10f86370ade 0xd2c020865b0596)) (q (w 0x295446440178c56 0x18ac00b81dd0e3e 0xa5437482cb0a32 0x154c0038315000a) (w 0x5e009865b0006 0x3b45068a6f1095 0xab4154871f0b1e 0x1fac2ab81e30af2)))) (q (q (q (w 0x196c16580170c8a 0x191c4a78519069e 0x1c002834b0082 0x5e00180130aa6) (w 0xb608685090559 0x20a42fa812d0559 0xc00985530596 0xb40ee892302de)) (q (w 0xc2a9865b0596 0x984155402d8026 0xb2c00b802d0212 0xc00985530cb6) (w 0x11846494017800e 0x200c2638a4908fa 0x66400b802d84aa 0xc0098553000e))) (q (q (w 0xe2c5228086802f 0x132426382cb1866 0x144bb85fb0e0e 0x4c2a980070332) (w 0x38c00b40058006 0x4c2a9865b000a 0x1401680070006 0x4c2a980070332)) (q (w 0xddc45340038006 0x4c35987df004a 0x1616b80038006 0xa003c6390005) (w 0xc4427c40138c76 0x1fd44138a8507b6 0x4cc53c856910c6 0x1c0c2ab88ff1176))))) (q (q (q (q (w 0x253c1a0896304a6 0x5e483817d0c8e 0xa012c25b0005 0x874001402d85f6) (w 0xe60b48002805f 0xa01dc1650005 0xbb4001403d82c2 0x12e0ae8002808f)) (q (w 0xa026c62f0005 0x18c4001405385de 0x166174800280ab 0xa02ec1270005) (w 0xbac00140638436 0x1ae12e800280d3 0x262a037c2fd0005 0x8040014077800a))) (q (q (w 0x1fe00287dc80f7 0xa042cb510005 0x2a0400140898452 0x2365fc80028117) (w 0xa049c2450005 0x97c001409b887a 0x28e00282f8813f 0xa053c2570005)) (q (w 0x360c00140a99a86 0x2be4048002815b 0xa058c2b90005 0x11ac00140b78576) (w 0xc601880028173 0xa05dccaf0005 0x2f6400140bf85ba 0x32e33180028193)))) (q (q (q (w 0xa069c3210005 0x8b400140e1865e 0x3964b9800281c7 0xa04cc0990005) (w 0x1427a40ef863a 0x3de00283ae81eb 0x70a001cbd50005 0x2fcc2f04005800a)) (q (w 0x2ce07c80b3016a 0x40c3658037053d 0x1d7a01bc6a712c6 0x1f402280b58326) (w 0x3e62b7834112c6 0x3ee16481db0061 0x241207ec9b31115 0x2e4c0304105976e))) (q (q (w 0x25f442d40619276 0x28d4483410b946a 0x37b416781e3021b 0x253c48689130f06) (w 0x43e02680070c8e 0x1e4c088ca37120d 0x5f42d7849d0782 0xdb445d874f150a)) (q (w 0x191c38e82530e06 0x466489878b0e5a 0x3d646e88fd01e9 0x46413581c10145) (w 0xd0435b801706d6 0x24341cc85691226 0x10e0d28042802f 0x82c475810f002e))))))))) (q (q (q (q (q (q (q (q (w 0x43e009804d000e 0x8f408581e3040d 0x42e1b582f100a6 0x253c1a086a70d6e) (w 0x1c48686470196 0x13408788eb0086 0x230c13a8bac8087 0x215407e80230612)) (q (w 0xd044b188e311d2 0x43e35588ae81fb 0x2d82021c04300a9 0x241c03e85571b0a) (w 0x253c1a089630326 0x4663fa807b0c8e 0x243208ec0470085 0x4c003804d0232))) (q (q (w 0x4741928043027e 0x46608e83b300aa 0x3fc02880b300fd 0x218c00b87a10326) (w 0x1cb4003804d0fea 0x4c1a0878b12c6 0x15408c8043027e 0xd3c3a480c8802f)) (q (w 0x3140208519092a 0x22f445540518696 0x5c02885528167 0x18403a40178232) (w 0x2d1c07e80f680a3 0x258c39f871d0612 0x94c32380231186 0x21544728cab0682)))) (q (q (q (w 0x22b446788e311d2 0x2940804023800e 0x11405c88e51956 0x41c4bb819d0152) (w 0x237c47187e7027e 0xd2c45688cf1026 0x23a449381190046 0x4c02180170fce)) (q (w 0x8e68e867a802f 0x258c365807d00a1 0x27c444f40438682 0x1163d589910976) (w 0x19ec4af80ed0122 0x21ca028c34112c6 0x144413890d01b2 0x2014003807b07aa))) (q (q (w 0x218c46e8151029a 0x3cc0224051920e 0x64407688630122 0x258c03d880500a2) (w 0x10c43140458682 0x1c03d80450ee2 0x13400b80130fea 0x230c07b401780aa)) (q (w 0x155c02b81370087 0x241c48688bb1b36 0xd044b1800711ba 0x191c38e82950dae) (w 0x5c02a87f510c6 0x32200bc013009a 0x23aa00bc017034a 0x10a00bc017009a))))) (q (q (q (q (w 0x241c4868d9b0aae 0x258c18486470e3a 0x37b43ba40458682 0x28d41a381e303f6) (w 0x2394323894f14f2 0x1cc47188e913d2 0x14600b8013000e 0x8c4246823d0645)) (q (w 0x1d3c2ab8591022a 0x22ac46d88d5117a 0x1e2c3968647129e 0x244424540618002) (w 0x4e2039c1150912 0x1fa048c8a90602 0xe6c51b80571186 0x29e41a380730122))) (q (q (w 0xd044b18557011e 0x1c744a782950dae 0x94c391810f0c8e 0x1ce000801b0012) (w 0x2a14200849503dd 0x1cc45983170736 0xa5436b870302fa 0x1ce1298723021e)) (q (w 0x4141cd80570085 0xd044b180731172 0x191c38e82950dae 0x6e03080010036) (w 0x143f1823d0461 0x1fcc3f089e51b76 0xd4030801b0fda 0x43c0008647129e)))) (q (q (q (w 0x312000c2530e46 0x191402085191b76 0x191c4a780010696 0x14400380170026) (w 0x2041a987d68003 0xd2c461830901ee 0x27a465588ad014a 0x204c46788e511d2)) (q (w 0x43f388e311be 0xd0432389630e3a 0x154009800700a2 0x1c026890c8003) (w 0x51c3d783d2800b 0x19ec3d0834701b2 0x78c076809f0fd6 0xc41558d2b01c2))) (q (q (w 0x78404d82c50312 0x377c07d8ded014e 0x61200dc04d0f06 0x377c6f6807500c6) (w 0x237400d8783006b 0x241c0028007009a 0x37b40534005809a 0x13400287f48037)) (q (w 0x2c01a8976800b 0x143416280308087 0x14607d805d041a 0x400380430009) (w 0x382000c013002e 0x112002c05d0132 0x22ec200869b06a6 0x1fd4483890d11ba)))))) (q (q (q (q (q (w 0x1c0008013009a 0x155c1f180f6802f 0xe6c3ac40438736 0x1464064834f0842) (w 0xd2c32280410a3a 0x15e18480428083 0x191c33c86d70e3a 0x32ac45682951186)) (q (w 0x1f9c47188cf11ca 0x1c0008041002e 0x67a000c0550026 0xa5433c81950f1a) (w 0x1a1c20583f0802f 0x10621883ef15f6 0xd34323894f0219 0x18ca030c90d1226))) (q (q (w 0x1f40ca878d040a 0xa5433c886300c2 0x1e32030c00111ba 0x1843fa407380fa) (w 0x1860098007009a 0x1fe3b883e50935 0x2432047c6330f69 0x82c45d88dd0222)) (q (w 0x184323871d009a 0x23a030c013000e 0xa5433c8195002e 0x134085890c802f) (w 0x191c35a86a7129e 0x32c00382530682 0xd72030c05500c2 0x64c3658d31028e)))) (q (q (q (w 0xa5433c87710cf6 0x1f46f680b4811f 0x26606689528123 0x1a0c399816b18b1) (w 0x11c030409f896a 0x19e40488184814b 0x184048c13f052a 0x27c52840a7814a)) (q (w 0x1dc4076863300fa 0xd8443187a10326 0x294030813f0002 0x1c14a86f70cf2) (w 0x1fd40268013014e 0xf92030c055009a 0x221c3d0872107a2 0x27e3b882950cf2))) (q (q (w 0x2d82052c04b0455 0x19c2053c477068e 0x1ba423b834700b6 0x237414a81030842) (w 0x4c2a9834b0fea 0x403080070022 0x37b41b185fa8023 0x40308011030a)) (q (w 0x6602580188023 0x143c2628543099d 0x16e005819902b6 0x241a008c01100a9) (w 0x1341a5890d0052 0x1840658011000e 0xa601d803e8023 0x15ba008c01100a9))))) (q (q (q (q (w 0x19ec03e8767125a 0x18cc01dc3410d4e 0x1f4053403f90c6 0x218c210808f0206) (w 0xa5437488dd0fea 0x6da030c77100f6 0x3846d6840f1572 0x181419f8457153e)) (q (w 0x227c0c7860108c6 0x12cc4028395042e 0x174034805900c2 0x4c003804d00f6) (w 0xdf2053c0010022 0x19ec259880501da 0x1f46f6875f011e 0x402680a7030a))) (q (q (w 0x1402053c0130022 0x85a054c8431206 0x210c28080a908ae 0xe1441040a98966) (w 0x16a454f833b116e 0x241a054c4b30152 0x2d646e88bb0546 0xa5437488630206)) (q (w 0x29c02680a90ee2 0x1fd400980010022 0x27c48440a7809a 0xfa4240409f8ee2) (w 0x11c04c8a9f030a 0x12cc4028217031e 0x2a404f406180c2 0x29c09f804d00c2)))) (q (q (q (w 0x40038c5d1382 0x1d9a030c0130022 0x15201bc341006e 0xddc019406180c2) (w 0x400880610133 0x18661a8bb08023 0x1ec0ed80e50551 0x1bc44582b10466)) (q (w 0x27e6ef82f1005a 0xb5402080db01a1 0x44c47a81db041a 0x131402a805f015a) (w 0x377c07080630002 0x3b404240a78022 0x1d403e820d032a 0x1a407087f5014e))) (q (q (w 0xa5433c801300c6 0x446ef8007009a 0x29e03d80e4810b 0x377c04f808500a6) (w 0xa0c28640858022 0x2b402081db01a2 0x1d462280ed00be 0x1e340a3807d0f42)) (q (w 0x1a407088dd0fea 0x377c000805d00c6 0x1343e88013000e 0x1e72020c011010a) (w 0x222c15882bf18ee 0x36d202fc05305e2 0x3b4084807d032a 0xaac03d8185038a))))))) (q (q (q (q (q (q (w 0xbc444582b1045e 0xa5433c8ddf00a6 0x446ef8041014e 0x14403680748083) (w 0x377c000806301c2 0x216008804d00aa 0x120415283e9059d 0x254c54f862714ba)) (q (w 0x201410b818f0b3e 0x3ec02a84b300da 0x12f4010406d809a 0x7141628c0501d6) (w 0x381c15780b1036e 0x1d403e819501da 0xa5433c804d1bbe 0x14c05b80550ebe))) (q (q (w 0x40368035010a 0x10407d80070026 0x2362010c07b0022 0x8403582e30542) (w 0x1c020804d010a 0x86009801100aa 0xd6064805b00e1 0x40098021001a)) (q (w 0x39c1674021800e 0x241a020c0110a12 0x384055890d0086 0x1b5c38e83090082) (w 0x22ec14a86470cf2 0x1c01088dd0fea 0x154005804d0026 0x61c6cd84e08083)))) (q (q (q (w 0x1ba41a580b50842 0x237445d82950dee 0x15402287f48087 0x3b406a805b800e) (w 0x1fd444582b10162 0x1b600882950cf2 0x21615780ed0245 0x16c040878d0145)) (q (w 0x191c38e8df70fea 0x1543c5872d1182 0x16e133806d000e 0x2032036c5090389) (w 0x17404281db00b6 0xd0445d88dd00c6 0x10402a87f50086 0x440108013009a))) (q (q (w 0x3a43c14041800e 0x134020809b01ca 0x106008805d00c6 0x81c28482a70105) (w 0x32c005805f00d6 0x1cc3e8404380aa 0x2140ed80b7030a 0x76c04982a880b7)) (q (w 0x1f44016806f101a 0xd04029805b033a 0x81c28480e480b7 0x2cc02d8783017e) (w 0x253c02680430fea 0x4c02080550c8e 0x1c01080010a6a 0x15c46240418022))))) (q (q (q (q (w 0x2d446e834b118e 0x19e436b86e90e3a 0xa5432380ed0026 0x62415587f51176) (w 0x2ac02a82c50582 0x174002850d0136 0x1600880fb000e 0xac460482891191)) (q (w 0xbc41a0888b010a 0x15e04c80008087 0x10e02a804300a5 0x81a018c8d90061) (w 0x15c02180310542 0x1402a804d0fea 0x1601080110082 0x19e40c9801f0f41))) (q (q (w 0x11c002401f852a 0xabc0ec80888043 0x8404880048063 0x1c46f680188083) (w 0x2c064806700ea 0x440028ddf0082 0x64a00cc013000e 0x10e3fa80418356)) (q (w 0x19e40108005027e 0xc202dc04d052a 0x1f44025803d00da 0x1402d80c9033a) (w 0x4414a8679009a 0x17e28480f88063 0x20c05980451175 0x3b402f80e50072)))) (q (q (q (w 0x8409f87a1003e 0x140358647129e 0x13401887f50032 0x2ec2008c011000e) (w 0xa405987151b36 0x64008800b0696 0x253c3968031047a 0xa54323878b0dee)) (q (w 0x1c002813f0002 0x10a000c055009a 0x16a002c2950cf2 0x272000c00100ae) (w 0x130c52089ad0842 0x4614a86e90ee2 0xd1c338820d0b19 0x239c3b883a50022))) (q (q (w 0x19c200cc0070ac6 0x3246f68011068e 0x239c009801912ee 0x4600385630002) (w 0x1fd443189d111b9 0x2f8c14e40198fa2 0x13141f2883f00fe 0x1a9c02680190b96)) (q (w 0xa541a086790dd2 0x158c00088e70ee2 0x7e0088013000e 0x4400f80130069) (w 0x382008c055000e 0x1c2b18001026a 0x1adc45f8912803f 0xa643180218682)))))) (q (q (q (q (q (w 0xcc403e89150175 0x70407a40318002 0x77c307897d04ce 0x5c41a3803103c6) (w 0x1d4c246849d1062 0xa5436b85630002 0x4c02683410d4e 0x1dc40148913056e)) (q (w 0x13447581e710c6 0xa6003801100ba 0x23f434283090ca5 0xbdc09b882711ba) (w 0x1e0c34187d11176 0x2f7a018c2950cf2 0xadc018877106e2 0x1fd443180211226))) (q (q (w 0x4014804d0026 0x441a086a70ac6 0x7c0558009000e 0x244c0f18c2a8043) (w 0x154c0268bdf0fea 0x24010800b0696 0x158c1a086a7003e 0x15400380110002)) (q (w 0xadc06981848013 0xb430740119116 0x44169801f80de 0xbc4113886318c2) (w 0x2402980ef009a 0x1b2442a40118002 0xa603480108043 0xc6000807b0395)))) (q (q (q (w 0x9400a801b0f05 0xaf402682270062 0xc601480110002 0x34c69c897d1399) (w 0x1b5c0c280bf00fa 0x78c1a086a7052a 0xd62b1800118c2 0x178c01f80ed0e5d)) (q (w 0xd405f875f0076 0x409a823d0396 0x1d3c4d940358ac6 0xa6441f86af096a) (w 0x31c242848d004e 0x1a9c11e8035019e 0x463081e30682 0x79c01040278ac6))) (q (q (w 0x40c6d24021874a 0x172c01ac299053e 0x9c3b880190042 0x40268c6103c6) (w 0x4c2b18011047a 0x1a9c14a86790052 0x89c00380310682 0xd200cc0290002)) (q (w 0xd043538c6103c6 0x8f400080070ac6 0x642a9834b0022 0x1540148001044e) (w 0x2e7410686708023 0x19c200cc02f06ca 0x8601782cf0b06 0x24008813f0081))))) (q (q (q (q (w 0x1343fa82950cf2 0x17ec2b982d2804f 0x4405281071006 0x1c22004c0270012) (w 0xf403b80af1a22 0x2242008c13f0096 0x24077812f0412 0x10a426140098002)) (q (w 0x1dc43138027891a 0x46c09282848053 0xd1c01482cd0506 0x94031802116c2) (w 0x6402e82930a1a 0x158c00080090026 0x180421c4021805e 0xa6012828d01a2))) (q (q (w 0xa2018c67b0ebd 0x3b41f282cd01ae 0x8403e8ded0062 0x143402c80130032) (w 0x401785630526 0xa3200cc00900ba 0x122424586170186 0x1a7c46e4021804a)) (q (w 0xf9431186e9099a 0x35c1458295010e 0x166c010802901ba 0xa4c286804d0b0a) (w 0x4c02e802f0ac6 0x86000800900b2 0xa2c59f847901a1 0x842c186210c4e)))) (q (q (q (w 0x158c149850d004a 0x1740008009005e 0x22ec040801c8043 0x1cb40e0804f1182) (w 0x218c05087a10cf6 0x185c41087f50f16 0x13405582670b0a 0x180407680190026)) (q (w 0xbc2b182930a1a 0x76004805d0002 0x742c18a4d0c4d 0x9401080bd051a) (w 0x158c149850d00b2 0x64004805d0002 0x2c1c431401d805e 0x1222010c7f50682))) (q (q (w 0x1fc2014c585183a 0x10c4014858303e2 0x2e22014c87901a2 0x37d2018c585183a) (w 0x1dc401480310b06 0xac416682830042 0x13403181e3003a 0xa4c2868013004a)) (q (w 0x174000802f0ac6 0x1e5a00ec0190012 0x1b5c431895f122a 0x1fd414a88eb0cf2) (w 0x134014c3790043 0x5c01040318012 0xc601880178fea 0x134311828b012e)))))))) (q (q (q (q (q (w 0xbc2b182930a1a 0x4004801300ba 0x2bbc010403580fa 0x332c01840218976) (w 0x4c0268063006a 0xa400b403180fa 0x2540108031059a 0xb3c5ef834700fa)) (q (w 0x6400e85870b1a 0x38402680630026 0x2401785630526 0x1dc200bc05d0002) (w 0xc3c0004019804e 0x23aa00ec02f0ac6 0x5c06481a50066 0x11c004804d003a))) (q (q (w 0x84454381d0802f 0x89c0268003101a 0x74a00ec001002e 0x29b200ec01d00f6) (w 0x1bc029808d04c6 0x861b2812b002a 0x8f400d80370ebd 0x1dc411380b700a6)) (q (w 0x240108227002a 0x8600e80170002 0x2fa4246875711d5 0x2402687250e1e) (w 0x8c3af40278002 0x6c0c2807d0047 0x89c00a80270ee2 0x1d7a00dc001002e)))) (q (q (q (w 0x9e0c2807d011e 0x7400980210035 0x1d7c3ab819a8037 0xd940248be900ca) (w 0x4004804d0e4a 0x1f46f680228043 0x130400c8347039e 0x1dc407880d10236)) (q (w 0xa24311848d0042 0xbc401682870502 0x6c012800700a6 0x4c00b8009003a) (w 0xe05b80028033 0x60c1e680e30375 0xc2c259807902f6 0x1bc00484850976))) (q (q (w 0x1fd406f88628037 0x78c1a086a7003b 0x30400d877117be 0x14c046823d04c6) (w 0x89c001801500de 0x402680070ac6 0x1dd2001c019002e 0x8444918d390cba)) (q (w 0x1345f4830703a2 0x84403e81d68037 0x56026801b002a 0x14f400dc9eb0485) (w 0x2341318485091a 0x2fa43fa801500a6 0x41138003009a 0x1c14a8989002e))))) (q (q (q (w 0x19ea010c0130032 0x1f43af85e30752 0xc1c0e882111246 0x8e00484b3009a) (w 0xc6c5c482b11afd 0xbc4011800f040e 0x12cc1a086b70002 0x98c52e400f8012)) (q (w 0x840078053011a 0x6400980170012 0xac3c3400f8006 0x9c03e85a1011e) (w 0x14c17880150422 0x3c5ef860f10c6 0x6402680130006 0x40038563044e))) (q (w 0x8f400e4003802e 0x2f7c0f18003002b 0xd0400786a70ee2 0x402680070ac6) (w 0x160c10340038032 0x18844d881170116 0x7c0010012 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1884354),(1,58639617676884949565595680),(2,138549873868826),(3,235),(4,2031810),(5,1761313),(6,136904298848289),(7,604179726092235323466623107206),(8,856725236946696314767891390551),(9,219),(10,11438116332873590693926),(11,106664843108467),(12,62569069321497462667370528),(13,579423646275164631315526680607),(14,11438116332867416375334),(15,103915124482205),(18,12148170899),(22,12685058205),(38,253),(40,136901479981199),(41,103366039781530),(42,114),(48,856730678145713062355036397594),(119,227),(151,15503646887),(194,1392782),(212,623989487689438321215653290072),(252,15503515783),(259,1392806),(275,15503540393),(330,428),(359,1360014),(361,16912711713),(397,175925887434784),(416,432),(421,704545),(469,13892927633),(498,117659959230487),(689,15705333875),(828,3514655),(851,3547447),(859,3547457),(869,10551929453568162258958),(872,119857237147681),(891,3514715),(939,53332488683552),(952,14362787926),(1174,1396207697397170198),(1211,15033565217),(1240,1121530462063755417),(1470,8265118744350733107257),(1519,8523413693231168536710),(1524,1135030266030686301),(1658,1121530462734844057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1dc45ef81e30039 0x9e41a086a7001e 0x14c11e802504fe 0x3bc000804d005a) (w 0x3e00c80170006 0x26c425981a916f9 0x1b2c3fa401d891a 0x61403e801d0ee2)) (q (w 0xa0414486230636 0xa5433c886305e2 0x6a00ec3410d6e 0x6e5f487f50eae) (w 0x33d45ef83e51259 0x188c246801b0966 0x14c11e827f04f2 0x218c1a086a7003a))) (q (q (w 0x3c00380ef009a 0x2400980190006 0x12001c0170002 0x5c001813f009a) (w 0x160fc82068007 0x241d5800d12ed 0x7c00a8052801b 0xd2c1a086a703c6)) (q (w 0x89c0068bdf05a6 0x2c02680070ac6 0x400b80050006 0x22ec03086d08017) (w 0x3414a86f70022 0x2c09f8013000e 0x14001834b009a 0xe02a8001002e)))) (q (w 0x4bc1678051040d 0x600080090006 0x804d114d 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h62 h79 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3986,(R u1 Z8 1),(R u1 Z8 1)⟩,Z969,(R u56 Z2019 56),Z3007⟩,⟨⟨Z318,Z4080,Z318,Z318⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,Z1545,Z2356,Z3756⟩,⟨Z721,(R u98 Z1826 98),Z2624,(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4011,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z401,Z4099,Z401,Z401⟩,Z1369,Z2240,Z3575⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R u63 Z2385 63),Z3823⟩,⟨(R u32 Z783 32),Z1872,(R Z2699 u120 120),Z3933⟩⟩,⟨⟨⟨Z176,(R Z4029 u23 23),Z176,Z176⟩,Z1239,Z2116,(R u125 Z3210 125)⟩,⟨⟨(R u65 Z440 65),Z4116,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1418 u20 20),Z2265,Z3637⟩,⟨Z619,(R u98 Z1740 98),(R Z2460 u64 64),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R u56 Z2756 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4048,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1277,(R u98 Z2160 98),Z3341⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R Z1469 u61 61),(R Z2302 u61 61),Z3706⟩,⟨Z652,Z1780,Z2538,(R Z3898 u8 8)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),Z2041,Z3071⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3498⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R u63 (R u32 Z1557 32) 63),Z2362,Z3771⟩,⟨Z726,(R u98 Z1836 98),(R Z2644 u123 123),Z3920⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1119 82),Z2086,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R Z405 u88 88),Z4103,(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R Z1389 u95 95) u123 123),Z2247,Z3585⟩,⟨Z595,(R u98 (R u65 Z1692 65) 98),(R u63 Z2394 63),Z3833⟩,⟨Z790,Z1881,Z2710,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4034,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1248,(R u34 Z2125 34),Z3317⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1429,Z2269,Z3644⟩,⟨Z628,Z1751,(R (R Z2482 u111 111) u128 128),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),(R Z2805 u120 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4053,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1290 18),Z2172,Z3424⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u125 Z1482 125),(R u125 Z2319 125),Z3722⟩,⟨Z664,Z1791,(R u34 (R u18 Z2560 18) 34),(R Z3902 u8 8)⟩,⟨(R (R Z940 u20 20) u23 23),Z1991,Z2965,(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1046 u22 22) u23 23),Z2052,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z345,Z4088,Z345,Z345⟩,Z1343,Z2226,Z3521⟩,⟨⟨Z548,(R Z4166 u62 62),Z548,Z548⟩,(R u63 Z1572 63),Z2369,Z3787⟩,⟨Z747,Z1850,(R u56 Z2652 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4021 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1176 u88 88) u95 95),Z2094,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4107,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,Z2254,Z3602⟩,⟨Z607,(R u34 (R Z1729 u2 2) 34),(R u63 Z2401 63),Z3840⟩,⟨Z816,Z1894,(R (R Z2724 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4039,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1259,(R u34 Z2135 34),Z3324⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R Z1441 u96 96),Z2276,Z3680⟩,⟨Z633,Z1764,(R (R Z2486 u111 111) u128 128),Z3882⟩,⟨(R u82 Z902 82),(R u98 Z1950 98),(R u56 (R u24 Z2878 24) 56),(R Z3960 u62 62)⟩⟩,⟨⟨⟨Z277,Z4057,Z277,Z277⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3458⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,Z1500,Z2330,Z3733⟩,⟨(R Z670 u79 79),Z1796,(R u98 (R u82 Z2586 82) 98),(R Z3907 u8 8)⟩,⟨Z951,(R (R Z2008 u111 111) u119 119),(R Z2990 u62 62),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4005,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1057,Z2064,Z3112⟩,⟨⟨Z388,Z4093,Z388,Z388⟩,(R Z1363 u59 59),Z2231,Z3560⟩,⟨(R Z560 u79 79),(R u32 (R u24 Z1623 24) 32),Z2375,Z3801⟩,⟨Z777,Z1860,(R Z2671 u20 20),Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2111,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1404,Z2258,Z3620⟩,⟨Z614,(R u98 Z1735 98),Z2448,Z3848⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1906 34),Z2745,Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4043,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1265,(R u98 Z2152 98),Z3333⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,Z1452,Z2294,Z3688⟩,⟨Z639,Z1769,Z2511,Z3886⟩,⟨(R u82 Z909 82),Z1965,Z2932,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z293,Z4062,Z293,Z293⟩,(R u82 Z1316 82),Z2198,Z3465⟩,⟨⟨Z524,Z4149,Z524,Z524⟩,(R (R Z1525 u22 22) u62 62),Z2342,Z3741⟩,⟨Z715,(R u34 Z1802 34),(R (R Z2615 u55 55) u59 59),(R Z3911 u8 8)⟩,⟨Z962,Z2013,Z2995,(R Z3982 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3991,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z998 82),(R u56 Z2025 56),Z3010⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4081,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R u82 Z1328 82),(R Z2218 u111 111),Z3493⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,Z1546,Z2357,Z3758⟩,⟨Z722,(R u98 Z1827 98),Z2630,(R (R Z3917 u8 8) u62 62)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4013,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1074,Z2077,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z402 u88 88),Z4100,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1370,Z2241,Z3577⟩,⟨Z588,(R u34 (R u1 Z1668 1) 34),(R u63 Z2388 63),Z3826⟩,⟨Z784,Z1875,Z2700,Z3934⟩⟩,⟨⟨⟨Z184,(R Z4031 u23 23),Z184,Z184⟩,Z1241,Z2117,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4117,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1423,Z2266,Z3639⟩,⟨Z620,(R u98 Z1742 98),Z2472,Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R (R Z2778 u22 22) u62 62),Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4049 u62 62),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1285,(R u98 Z2163 98),Z3382⟩,⟨⟨Z501,Z4135,Z501,Z501⟩,(R Z1470 u61 61),Z2307,Z3716⟩,⟨Z653,Z1781,Z2539,(R Z3899 u8 8)⟩,⟨Z917,(R Z1984 u55 55),Z2948,(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z2042,Z3085⟩,⟨⟨Z333,Z4085,Z333,Z333⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨⟨Z542,Z4160,Z542,Z542⟩,(R u63 (R u32 Z1560 32) 63),Z2364,Z3773⟩,⟨Z729,(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4017 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1120 82),Z2088,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,(R (R Z1390 u95 95) u123 123),Z2250,Z3589⟩,⟨Z597,(R u98 (R u65 Z1694 65) 98),(R u63 Z2396 63),Z3835⟩,⟨(R u32 Z793 32),Z1882,Z2719,(R Z3939 u62 62)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4036,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1251,(R u34 Z2128 34),Z3318⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1430,Z2270,Z3651⟩,⟨Z630,Z1752,(R Z2483 u111 111),Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),(R u56 Z2871 56),Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1293 18),Z2174,Z3432⟩,⟨⟨(R Z511 u66 66),(R Z4140 u62 62),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u125 Z1491 125),(R u125 Z2322 125),Z3724⟩,⟨(R Z666 u79 79),Z1792,(R u34 (R u18 Z2561 18) 34),(R Z3904 u8 8)⟩,⟨Z948,Z1997,Z2968,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3999,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1051,Z2055,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4090,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1344,Z2228,Z3524⟩,⟨⟨Z554,(R Z4167 u62 62),Z554,Z554⟩,(R u32 (R u24 Z1617 24) 32),Z2370,Z3789⟩,⟨Z748,Z1852,(R u56 Z2653 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2102,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z420 1),Z4108,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1395 32),Z2255,Z3613⟩,⟨Z608,(R u98 Z1730 98),(R u63 Z2402 63),Z3841⟩,⟨Z818,Z1903,(R (R Z2726 u55 55) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4040,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1260,(R u98 Z2145 98),Z3325⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,(R Z1442 u96 96),Z2281,Z3682⟩,⟨Z634,Z1765,(R Z2487 u128 128),Z3883⟩,⟨(R u82 Z903 82),Z1955,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z282,Z4058,Z282,Z282⟩,(R u18 Z1305 18),(R Z2193 u59 59),Z3460⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,(R u32 Z1501 32),Z2331,Z3735⟩,⟨Z671,Z1799,(R u98 (R u82 Z2587 82) 98),(R Z3908 u8 8)⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),(R Z2991 u62 62),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,Z1063,Z2065,Z3113⟩,⟨⟨Z392,Z4094,Z392,Z392⟩,(R Z1364 u59 59),Z2233,Z3561⟩,⟨(R Z561 u79 79),(R (R u32 Z1629 32) u64 64),Z2376,Z3803⟩,⟨Z778,Z1866,Z2681,Z3930⟩⟩,⟨⟨⟨Z139,(R Z4026 u23 23),Z139,Z139⟩,(R (R Z1181 u95 95) u119 119),Z2112,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z426 1),(R Z4113 u62 62),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1406 32),Z2259,Z3632⟩,⟨Z615,(R u98 Z1736 98),(R Z2456 u64 64),Z3849⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1910 34),(R u125 Z2746 125),Z3948⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1267,(R u98 Z2154 98),Z3335⟩,⟨⟨Z491,Z4131,Z491,Z491⟩,Z1453,(R Z2297 u61 61),Z3697⟩,⟨Z643,Z1770,Z2512,(R Z3895 u8 8)⟩,⟨(R u82 Z910 82),Z1971,(R (R Z2933 u59 59) u61 61),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4063,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1319 82),Z2200,Z3467⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,Z1532,Z2344,Z3742⟩,⟨Z718,(R u34 Z1811 34),(R (R Z2616 u55 55) u59 59),(R Z3912 u8 8)⟩,⟨Z964,(R u56 Z2014 56),Z3001,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3992,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R u56 Z2028 56),Z3016⟩,⟨⟨Z329,Z4082,Z329,Z329⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,(R Z1548 u96 96),Z2358,Z3762⟩,⟨Z723,(R u98 Z1828 98),(R (R Z2641 u119 119) u123 123),Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),Z2080,(R Z3121 u123 123)⟩,⟨⟨(R Z403 u88 88),(R Z4101 u62 62),(R Z403 u88 88),(R Z403 u88 88)⟩,Z1375,Z2242,Z3578⟩,⟨Z590,(R u34 (R u1 Z1669 1) 34),(R u63 Z2390 63),Z3829⟩,⟨(R u32 Z787 32),Z1877,Z2706,Z3935⟩⟩,⟨⟨⟨Z185,(R Z4032 u23 23),Z185,Z185⟩,Z1242,(R u34 Z2119 34),(R u63 Z3246 63)⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1424,Z2267,Z3641⟩,⟨Z621,(R u98 (R Z1745 u66 66) 98),Z2476,Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z2799,Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1286,Z2166,Z3385⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,(R Z1471 u61 61),(R u125 Z2308 125),Z3718⟩,⟨Z654,Z1789,(R u34 (R u18 Z2551 18) 34),(R (R Z3900 u8 8) u23 23)⟩,⟨Z937,Z1985,(R u125 Z2957 125),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z2044,Z3087⟩,⟨⟨Z336,Z4086,Z336,Z336⟩,Z1337,Z2223,Z3505⟩,⟨⟨Z546,(R Z4161 u62 62),Z546,Z546⟩,(R u63 (R u32 Z1563 32) 63),Z2367,Z3774⟩,⟨Z735,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4018 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1126 u88 88),Z2091,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z411 1),Z4105,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1392 u95 95) u123 123),Z2252,Z3591⟩,⟨Z598,(R u98 (R u65 Z1695 65) 98),(R u63 Z2398 63),Z3837⟩,⟨(R u32 Z796 32),Z1892,(R (R Z2721 u55 55) u61 61),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z194,Z4037,Z194,Z194⟩,Z1254,(R u34 Z2131 34),Z3319⟩,⟨⟨(R u65 Z450 65),(R Z4123 u62 62),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1436,Z2271,Z3661⟩,⟨Z631,Z1754,(R (R Z2484 u111 111) u128 128),Z3880⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1948 98),(R u56 (R u24 Z2872 24) 56),Z3958⟩⟩,⟨⟨⟨Z244,Z4055,Z244,Z244⟩,(R u18 Z1296 18),Z2179,Z3437⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R u125 Z1493 125),(R Z2324 u111 111),Z3726⟩,⟨(R Z667 u79 79),Z1794,(R u98 (R u82 Z2577 82) 98),(R Z3905 u8 8)⟩,⟨Z949,(R (R Z2005 u111 111) u119 119),Z2969,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1052,(R Z2060 u120 120),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z348 u79 79),Z4091,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1349,Z2229,Z3553⟩,⟨Z558,(R u32 Z1618 32),Z2371,Z3799⟩,⟨Z749,Z1854,Z2655,Z3927⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1178 u88 88) u119 119),Z2103,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4109,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1400 32),Z2256,Z3614⟩,⟨Z612,(R u98 Z1731 98),Z2435,Z3845⟩,⟨Z821,Z1904,Z2736,Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1262,(R u98 Z2148 98),Z3327⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,(R Z1446 u96 96),Z2283,Z3684⟩,⟨Z637,Z1766,Z2488,Z3884⟩,⟨(R u82 Z906 82),Z1958,Z2912,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3462⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,(R u32 Z1503 32),Z2333,Z3737⟩,⟨Z675,(R u34 Z1800 34),Z2594,(R Z3909 u8 8)⟩,⟨Z960,(R (R Z2010 u111 111) u119 119),Z2992,(R (R Z3980 u62 62) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,Z2067,Z3117⟩,⟨⟨Z397,Z4097,Z397,Z397⟩,(R Z1366 u59 59),Z2235,Z3564⟩,⟨(R Z563 u79 79),Z1659,Z2380,Z3806⟩,⟨(R u32 Z780 32),Z1867,Z2682,Z3931⟩⟩,⟨⟨⟨Z172,(R Z4027 u23 23),Z172,Z172⟩,Z1235,Z2114,(R u125 Z3175 125)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1407 32),Z2261,Z3633⟩,⟨Z616,(R u98 Z1737 98),(R Z2458 u64 64),Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),(R Z2749 u119 119),Z3949⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4045,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1273,(R u98 Z2157 98),Z3337⟩,⟨⟨Z495,(R Z4132 u62 62),Z495,Z495⟩,Z1455,(R Z2299 u61 61),Z3703⟩,⟨Z650,Z1777,Z2513,(R Z3896 u8 8)⟩,⟨(R u82 Z912 82),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z300,(R Z4064 u62 62),Z300,Z300⟩,(R u82 Z1322 82),Z2205,Z3488⟩,⟨⟨Z528,(R Z4151 u62 62),Z528,Z528⟩,Z1534,(R Z2354 u62 62),Z3745⟩,⟨Z719,(R u34 Z1812 34),(R (R Z2619 u55 55) u59 59),(R Z3913 u8 8)⟩,⟨Z966,Z2016,Z3003,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z2039,Z3017⟩,⟨⟨Z330,Z4083,Z330,Z330⟩,(R u82 Z1331 82),(R Z2220 u123 123),Z3496⟩,⟨⟨Z536,(R Z4157 u62 62),Z536,Z536⟩,(R Z1552 u96 96),Z2359,Z3763⟩,⟨Z725,(R u98 Z1829 98),(R (R Z2642 u119 119) u123 123),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4015 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),Z2083,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z404 u88 88),(R Z4102 u62 62),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1381,Z2245,Z3579⟩,⟨Z593,(R u98 (R u65 Z1689 65) 98),(R u63 Z2392 63),Z3830⟩,⟨(R u32 Z789 32),Z1880,Z2707,Z3937⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4033 u23 23) u62 62),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1247,(R u34 Z2122 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1428,Z2268,Z3642⟩,⟨Z622,Z1746,Z2479,Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R Z2802 u120 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4052,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1288,Z2170,Z3422⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1473 u61 61),(R u125 Z2310 125),Z3719⟩,⟨Z663,Z1790,(R u34 (R u18 Z2557 18) 34),(R Z3901 u8 8)⟩,⟨(R (R Z938 u20 20) u23 23),Z1988,(R Z2962 u123 123),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3997,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1044 u22 22) u23 23),Z2046,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z342,Z4087,Z342,Z342⟩,Z1341,Z2224,Z3517⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,(R u63 Z1569 63),Z2368,Z3784⟩,⟨Z745,(R u98 Z1839 98),Z2647,Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4020 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1167,Z2093,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1393 u95 95) u123 123),Z2253,Z3596⟩,⟨Z600,(R u34 Z1719 34),(R u63 Z2399 63),Z3839⟩,⟨Z814,Z1893,(R (R Z2722 u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4038,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1256,(R u34 Z2134 34),Z3321⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1440,Z2273,Z3670⟩,⟨Z632,Z1763,(R (R Z2485 u111 111) u128 128),Z3881⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),(R u56 (R u24 Z2875 24) 56),Z3959⟩⟩,⟨⟨⟨Z275,Z4056,Z275,Z275⟩,(R u18 Z1297 18),Z2185,Z3445⟩,⟨⟨Z513,Z4142,Z513,Z513⟩,(R Z1494 u95 95),Z2329,Z3732⟩,⟨(R Z668 u79 79),Z1795,(R u98 (R u82 Z2583 82) 98),(R Z3906 u8 8)⟩,⟨Z950,(R Z2006 u111 111),Z2981,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,(R Z2063 u120 120),Z3111⟩,⟨⟨Z384,Z4092,Z384,Z384⟩,Z1355,Z2230,Z3559⟩,⟨(R Z559 u79 79),(R u32 (R u24 Z1620 24) 32),Z2374,Z3800⟩,⟨Z750,Z1855,(R u56 Z2664 56),Z3928⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2106,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4111,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1401 32),Z2257,Z3619⟩,⟨Z613,(R u98 Z1732 98),Z2446,Z3847⟩,⟨(R (R Z824 u79 79) u96 96),Z1905,(R u125 Z2743 125),Z3945⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1264,(R u98 Z2151 98),Z3328⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,Z1447,Z2285,Z3686⟩,⟨Z638,Z1768,Z2499,Z3885⟩,⟨(R u82 Z907 82),Z1962,Z2922,(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,Z1311,(R Z2196 u59 59),Z3463⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,(R u32 Z1512 32),Z2336,Z3739⟩,⟨Z694,(R u34 Z1801 34),Z2598,(R Z3910 u8 8)⟩,⟨Z961,Z2011,Z2994,(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,Z2070,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z400 u88 88),Z4098,(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1367 u59 59),Z2236,Z3572⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1663 1) 34),Z2384,Z3813⟩,⟨Z781,Z1868,(R Z2696 u120 120),Z3932⟩⟩,⟨⟨⟨Z173,(R Z4028 u23 23),Z173,Z173⟩,Z1236,Z2115,(R u125 Z3209 125)⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1413 32),Z2262,Z3635⟩,⟨Z618,(R u98 Z1739 98),(R Z2459 u64 64),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1917 34),Z2753,Z3950⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1274,(R u98 Z2158 98),Z3339⟩,⟨⟨Z497,Z4133,Z497,Z497⟩,Z1464,(R Z2300 u61 61),Z3704⟩,⟨Z651,Z1778,Z2537,(R (R Z3897 u8 8) u79 79)⟩,⟨(R u82 Z914 82),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z315,Z4079,Z315,Z315⟩,(R u82 Z1323 82),Z2211,Z3489⟩,⟨⟨Z529,(R Z4152 u62 62),Z529,Z529⟩,Z1536,(R Z2355 u62 62),Z3749⟩,⟨Z720,(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),(R Z3915 u8 8)⟩,⟨Z967,(R u56 Z2017 56),Z3004,Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
