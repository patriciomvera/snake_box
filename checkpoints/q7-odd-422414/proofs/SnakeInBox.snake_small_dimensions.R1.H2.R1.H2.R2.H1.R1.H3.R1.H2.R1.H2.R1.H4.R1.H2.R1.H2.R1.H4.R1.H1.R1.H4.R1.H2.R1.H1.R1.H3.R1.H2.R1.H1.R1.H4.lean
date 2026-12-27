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
private def s2577759 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128656685744206) (lf 548871) (lf 548871)) (lf 96218677297294) (lf 14832803989) (lf 3195173)) (node (lf 13892706443) (lf 101717107974297) (lf 1810525) (lf 3309923)) (node (lf 119307280507029) (lf 1679561) (lf 1908841) (lf 16644178040)) (node (lf 10805780625) (lf 14027432077) (lf 136905641074869) (lf 16912769148))) (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 102816619585683) (lf 12617996332616565440534) (lf 3359031)) (node (lf 3422724115) (lf 11584834534455804051498) (lf 139103053717661) (lf 3441009)) (node (lf 32437539397643) (lf 127008023060679) (lf 1630362445917470762) (lf 128653061865496)) (node (lf 1876137) (lf 114363102445710) (lf 136905574121656) (lf 12214362166))) (node (node (node (lf 900812294652502150) (lf 138553901154406) (lf 900812294652502150) (lf 900812294652502150)) (lf 16443154611) (lf 66526426865689) (lf 3547567)) (node (lf 14161436819) (lf 68723570860085) (lf 1859683) (lf 3187075)) (node (lf 8043618171440365453450) (lf 14564270279) (lf 202317388120144) (lf 126454307012636)) (node (lf 127005875298439) (lf 50033618214931) (lf 68727329366109) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 101717107957911) (lf 1794139) (lf 3342675)) (node (lf 10268893331) (lf 466977) (lf 2007269) (lf 10470162460)) (node (lf 87971266216078) (lf 129206509478091) (lf 68727597867123) (lf 14362001443)) (node (lf 102815948431499) (lf 8929206034056095482002) (lf 3260675) (lf 1597541)))) (node (node (node (node (lf 1138823) (lf 119861129461846) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 52232775721043) (lf 3326245)) (node (lf 113811198697607) (lf 136901614297241) (lf 68725718605853) (lf 3424615)) (node (lf 119307280507017) (lf 1876173) (lf 8121032777) (lf 10939990040)) (node (lf 417827) (lf 43435743043599) (lf 2039929) (lf 1597614))) (node (node (node (lf 9597689991) (lf 15436914790) (lf 9597689991) (lf 9597689991)) (lf 8929043885775664726162) (lf 118211661586583) (lf 3522871)) (node (lf 3422773267) (lf 12685107379) (lf 6376087631) (lf 3391859)) (node (lf 50031738707979) (lf 127007486173319) (lf 15772442795) (lf 10469269532)) (node (lf 1026919682631073954) (lf 5436465225) (lf 2072819) (lf 119858981978166))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 12685058197) (lf 136903762043093) (lf 3293509)) (node (lf 99516339626131) (lf 68723570810909) (lf 133606435250403) (lf 3416479)) (node (lf 121506572230805) (lf 14027399305) (lf 64329148424243) (lf 138548935098396)) (node (lf 12416524455) (lf 120410953392339) (lf 1711436585663037500) (lf 128655343566906))) (node (node (lf 918828891648401546) (lf 101167352135830) (lf 12765570287955625001034) (lf 3473751)) (node (lf 14429659287) (lf 614467) (lf 1612345848116297798) (lf 12214992950)) (node (lf 10335993998) (lf 129206509461643) (lf 68727329415221) (lf 1876003)) (node (lf 129205167022219) (lf 6241853525) (lf 3350935) (lf 15704342595)))) (node (node (node (node (lf 1204363) (lf 128657222615126) (lf 1204363) (lf 1204363)) (lf 63225878470707) (lf 52232775720983) (lf 3309863)) (node (lf 114908697059465) (lf 1116994424628740264) (lf 14832853197) (lf 3359083)) (node (lf 119309428007049) (lf 47834058006599) (lf 136904835670185) (lf 10201096216)) (node (lf 1466531) (lf 12322848423038629232654) (lf 1693419988130267192) (lf 1425509))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 4094074931) (lf 118761685827734) (lf 3506491)) (node (lf 10403094675) (lf 12550824107) (lf 14832771233) (lf 3277173)) (node (lf 12550643867) (lf 8486466154191170060422) (lf 7315742797) (lf 102265050841116)) (node (lf 1324114368157466630) (lf 14027432081) (lf 1990891) (lf 128655075131446))) (node (node (lf 9597722763) (lf 31339772796951) (lf 136903762043081) (lf 3342667)) (node (lf 1237015) (lf 851282596235411612) (lf 1876069) (lf 3359103)) (node (lf 8117414157133615939732) (lf 1663051) (lf 1666395090623021106) (lf 12215148598)) (node (lf 15637749897) (lf 120410819158163) (lf 139104664527069) (lf 13825065027))) (node (node (lf 96216999387275) (lf 3825655861) (lf 14832853203) (lf 3391835)) (node (lf 118209782145171) (lf 1663171) (lf 128108608643271) (lf 13825605710)) (node (lf 10805813401) (lf 6241755211) (lf 112434676543674628493180980) (lf 15436374118)) (node (lf 8633913991695749628042) (lf 14564368595) (lf 3514795) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 14630559834) (lf 1597587) (lf 1597587)) (lf 102816619602099) (lf 47834326425623) (lf 3162419)) (node (lf 936836693155233932) (lf 1531963) (lf 14832803997) (lf 3506539)) (node (lf 7969822190145161576584) (lf 98530627489893313900199942) (lf 59930565173323) (lf 119856968712216)) (node (lf 1417379) (lf 113813078204559) (lf 136905641238713) (lf 16241770610))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7852204085) (lf 48934106603545) (lf 3408193)) (node (lf 12013723795) (lf 1548349) (lf 14765719712) (lf 3408249)) (node (lf 14698111123) (lf 5973352521) (lf 7315726417) (lf 117658213859356)) (node (lf 127005875314855) (lf 50033618231379) (lf 1925307) (lf 12482797626))) (node (node (lf 13624270987) (lf 11437260579666835947542) (lf 16711885001) (lf 3457359)) (node (lf 47830433718279) (lf 4228341815) (lf 958565) (lf 3473791)) (node (lf 10805797007) (lf 50033081278475) (lf 16309182643) (lf 1335363)) (node (lf 1342130965958639626) (lf 8929206034056162730178) (lf 25636356158) (lf 14630469699))) (node (node (lf 11745239183) (lf 66524279136281) (lf 14698569931) (lf 3539291)) (node (lf 118209782145159) (lf 11953940565911115726914) (lf 127558852821158) (lf 1876112)) (node (lf 1319065) (lf 14832738507) (lf 136905641320629) (lf 16241680498)) (node (lf 1062952877763674252) (lf 14832836821) (lf 3326235) (lf 117661569302606))))) (node (node (node (node (node (lf 548875) (lf 133054732320846) (lf 548875) (lf 548875)) (lf 11745443982) (lf 16443416725) (lf 3227941)) (node (lf 113811198697611) (lf 136901614297269) (lf 68725718605909) (lf 3342691)) (node (lf 101715631349911) (lf 1745097) (lf 8121032807) (lf 16912613500)) (node (lf 1335331) (lf 15906611405) (lf 9298276040563618513108) (lf 12215238710))) (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 133603213631667) (lf 119311441748167) (lf 3408183)) (node (lf 1812127763) (lf 11584834534455804051482) (lf 139103053652125) (lf 3457393)) (node (lf 50029725442059) (lf 118210990497927) (lf 1630362445917274154) (lf 133051108442136)) (node (lf 1482925) (lf 113813011087502) (lf 136905573990584) (lf 13087719478))) (node (node (node (lf 1138699) (lf 133056611369066) (lf 1138699) (lf 1138699)) (lf 12685090997) (lf 66526426767385) (lf 3178821)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 63229100089443) (lf 3219847)) (node (lf 1286173) (lf 15638012103) (lf 1990771) (lf 128653330300956)) (node (lf 6715398561535624495238) (lf 63228026183699) (lf 68727329235005) (lf 12483076154))) (node (node (lf 112709673787531) (lf 101717107859607) (lf 52233044189267) (lf 3359063)) (node (lf 100615582834835) (lf 1441185969646010400) (lf 1892455) (lf 1179683)) (node (lf 10738679958) (lf 113813212455051) (lf 66528306159701) (lf 14362632278)) (node (lf 102816082649227) (lf 1744981) (lf 3285391) (lf 1876163)))) (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 32439284441139) (lf 48934106587207) (lf 3162407)) (node (lf 13892968591) (lf 136901614280857) (lf 68725718556701) (lf 3457383)) (node (lf 119309428007063) (lf 1876181) (lf 13282196222757368004680) (lf 11678187544)) (node (lf 811043) (lf 12322848423588720623686) (lf 66528306077785) (lf 13825851470))) (node (node (node (lf 11208302727) (lf 15704342629) (lf 11208302727) (lf 11208302727)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3359035)) (node (lf 5570256915) (lf 12685107371) (lf 6376054863) (lf 3424627)) (node (lf 10404224881745549475850) (lf 127008023044231) (lf 15772246187) (lf 10940022812)) (node (lf 1368103) (lf 14027448525) (lf 2072811) (lf 12214640694))) (node (node (node (lf 2885902347) (lf 138554706460786) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 14564384969) (lf 3342661)) (node (lf 954862087250813074) (lf 103916399665309) (lf 8634112179769926238370) (lf 3441021)) (node (lf 121506572230797) (lf 15638143177) (lf 1666395641519816786) (lf 1425443)) (node (lf 11342766217) (lf 133605092925651) (lf 1711436585662906428) (lf 133053390143546))) (node (node (lf 918828892453707914) (lf 101167352037526) (lf 12765570287955625000986) (lf 3490135)) (node (lf 118209782161559) (lf 680003) (lf 1612345848116297766) (lf 12483428410)) (node (lf 1318945) (lf 8634004080183119200394) (lf 68727597867093) (lf 1335397)) (node (lf 8633913991695816810658) (lf 7852466261) (lf 3416479) (lf 15705071722)))) (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 92484965266054652776169490) (lf 48934106488855) (lf 3162411)) (node (lf 114909770817679) (lf 1116994424628740248) (lf 16980353243) (lf 3391851)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 1049465172316979368) (lf 13087473688)) (node (lf 1859747) (lf 114912858300615) (lf 1693419988130136120) (lf 1876142))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 3557187605) (lf 118211594469526) (lf 3522875)) (node (lf 12013707411) (lf 12550824091) (lf 14564335777) (lf 3342709)) (node (lf 14698127515) (lf 1646665) (lf 68726792478797) (lf 10469531676)) (node (lf 100617059377319) (lf 14027399313) (lf 1990875) (lf 133053121708086))) (node (node (lf 10403029131) (lf 31339772698647) (lf 119311441666201) (lf 3359055)) (node (lf 30238247673875) (lf 1135011022429913260) (lf 827491) (lf 3383707)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 16443662547) (lf 12482723875)) (node (lf 1400875) (lf 133605361377491) (lf 139104664395965) (lf 13826023502))) (node (node (lf 9731956871) (lf 66524279136309) (lf 121510733439131) (lf 3440987)) (node (lf 12282159239) (lf 1728707) (lf 128108608413863) (lf 14362476630)) (node (lf 10805813393) (lf 6241787981) (lf 112434676557187076642734132) (lf 15704342563)) (node (lf 12684992683) (lf 14832804051) (lf 3547567) (lf 16644595832)))) (node (node (node (node (lf 873787397950750854) (lf 15369715802) (lf 873787397950750854) (lf 873787397950750854)) (lf 100617462112403) (lf 12617996333166656897094) (lf 3195187)) (node (lf 936836693155233928) (lf 33539064487979) (lf 16980353229) (lf 3285391)) (node (lf 7969822190145161560200) (lf 98531217821732469624815622) (lf 59930564976683) (lf 10201374744)) (node (lf 1482915) (lf 114363102478534) (lf 136905641107641) (lf 16644423800))) (node (node (node (lf 92919001391241) (lf 128658296356966) (lf 92919001391241) (lf 92919001391241)) (lf 12416622771) (lf 66526426882121) (lf 3440961)) (node (lf 14161207443) (lf 4094124085) (lf 14765654176) (lf 3424633)) (node (lf 12550627467) (lf 7047094345) (lf 893033) (lf 119857237147676)) (node (lf 100617059360903) (lf 63227757764691) (lf 1794235) (lf 13087752250))) (node (node (lf 11476885643) (lf 11437260579666835849238) (lf 14564270233) (lf 3490127)) (node (lf 47832447000599) (lf 499769) (lf 1876195) (lf 3506559)) (node (lf 10805764239) (lf 58829174300683) (lf 133605898215603) (lf 1597603)) (node (lf 102816082665643) (lf 8043744303020015894674) (lf 3162371) (lf 14631329882))) (node (node (lf 13892722831) (lf 3825639449) (lf 14698569883) (lf 3318163)) (node (lf 7896026202252887867526) (lf 1646787) (lf 1044962122311188646) (lf 15436218470)) (node (lf 1319057) (lf 13758980237) (lf 139104664576213) (lf 16643981347)) (node (lf 96218744414351) (lf 16443449557) (lf 3522845) (lf 119860592590926))))) (node (node (node (node (node (lf 548883) (lf 136353267253326) (lf 548883) (lf 548883)) (lf 11745411214) (lf 9003002018649834406036) (lf 3260709)) (node (lf 11745222791) (lf 101717107875993) (lf 51133398294557) (lf 3359079)) (node (lf 119307817394327) (lf 1876169) (lf 7047274569) (lf 85772107743256)) (node (lf 319523) (lf 14832738445) (lf 9298262528114529304756) (lf 12483674170))) (node (node (node (lf 4764917767) (lf 138553095848026) (lf 4764917767) (lf 4764917767)) (lf 133602945163411) (lf 119311441748119) (lf 3424567)) (node (lf 3422740499) (lf 11584834534455803985946) (lf 9298154428528259072156) (lf 3482023)) (node (lf 50031738724379) (lf 127008023109831) (lf 1630361895557480490) (lf 136349643374616)) (node (lf 1876141) (lf 1712209) (lf 136904768684216) (lf 113261912113206))) (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 12416622741) (lf 12691900403601361141784) (lf 3227973)) (node (lf 15944596496403) (lf 8389107765) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 51129505521691) (lf 14564335817) (lf 64329148555347) (lf 133051376877596)) (node (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 68726792364093) (lf 15369453626))) (node (node (lf 95118293082253) (lf 100617327796375) (lf 52233044189259) (lf 3408215)) (node (lf 10268893319) (lf 1597507) (lf 57731273482279) (lf 1335440)) (node (lf 10738679950) (lf 129207314800843) (lf 66528306159669) (lf 14630469667)) (node (lf 129205167055019) (lf 6241820755) (lf 3293443) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 63225610018867) (lf 48934106587159) (lf 3211559)) (node (lf 7600842263877932630150) (lf 136901614182553) (lf 68725718491165) (lf 3506535)) (node (lf 119309428007061) (lf 1026937276964864194) (lf 136904835915977) (lf 100065759117336)) (node (lf 1368227) (lf 12322848423588720623630) (lf 66527500640313) (lf 14362722390))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 972895731106496662) (lf 3391803)) (node (lf 5570453523) (lf 12685107355) (lf 14832836817) (lf 3473779)) (node (lf 10537361555) (lf 7896134315035445444742) (lf 1062978719843958954) (lf 11678220316)) (node (lf 56628540137479) (lf 14027448521) (lf 2072795) (lf 15369420854))) (node (node (node (lf 5033385995) (lf 138555109113976) (lf 5033385995) (lf 5033385995)) (lf 9002857885867424759956) (lf 16711885015) (lf 3162439)) (node (lf 954862087519248530) (lf 103916399599773) (lf 8929260084949279064226) (lf 3473789)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 1666395641519816754) (lf 1425571)) (node (lf 15637749927) (lf 118211795902611) (lf 1711436585126035516) (lf 136351925076026))) (node (node (lf 1171471) (lf 100617260679318) (lf 12765570287955624935450) (lf 3178841)) (node (lf 12282159251) (lf 811075) (lf 1612345848116068390) (lf 1179715)) (node (lf 2214830105) (lf 8634058123378647646346) (lf 68727597867061) (lf 1876131)) (node (lf 8633859947400709554314) (lf 5973385237) (lf 3449251) (lf 16241279043)))) (node (node (node (node (lf 1597579) (lf 136353804124246) (lf 1597579) (lf 1597579)) (lf 92487031301390908245950482) (lf 52232641470535) (lf 3244331)) (node (lf 720655664502898824) (lf 1116994424628641944) (lf 14832853149) (lf 3441003)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 1117020815994978472) (lf 113259898847256)) (node (lf 160535408967714) (lf 114912858300559) (lf 1693419987324829752) (lf 15436464230))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 7852171315) (lf 1777753) (lf 3350935)) (node (lf 14161191059) (lf 12550758555) (lf 14765719760) (lf 3252619)) (node (lf 102814874558611) (lf 5973286983) (lf 8389501005) (lf 13087506460)) (node (lf 127005338443943) (lf 941365585509941392) (lf 1990843) (lf 136351656640566))) (node (node (lf 10403045515) (lf 30239992635415) (lf 16711885013) (lf 3408207)) (node (lf 47830433718291) (lf 516155) (lf 860261) (lf 3408255)) (node (lf 8117414157133615890572) (lf 58829979623499) (lf 16309313747) (lf 12483584058)) (node (lf 58827831861259) (lf 120410953375891) (lf 1139544861982818492) (lf 14362001475))) (node (node (lf 96216999387271) (lf 3825655833) (lf 14832853195) (lf 3473755)) (node (lf 14429642887) (lf 1859779) (lf 127008828350631) (lf 14630912090)) (node (lf 1319069) (lf 7315628109) (lf 139104933028083) (lf 15704809578)) (node (lf 15906218155) (lf 16443416787) (lf 3383707) (lf 16912449603)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 12617996333166656897046) (lf 3277107)) (node (lf 936836693155217544) (lf 33539064487963) (lf 14832738461) (lf 3375473)) (node (lf 1269787) (lf 118211393167559) (lf 58830516477995) (lf 15369175064)) (node (lf 1417385) (lf 936862535504150670) (lf 136904835801273) (lf 16912859260))) (node (node (node (lf 110512261243017) (lf 133056342933606) (lf 110512261243017) (lf 110512261243017)) (lf 12685058227) (lf 48934106505241) (lf 3506497)) (node (lf 12013756563) (lf 4094124061) (lf 14497218720) (lf 3449251)) (node (lf 14698111115) (lf 7047159881) (lf 893009) (lf 10469810204)) (node (lf 127005875364007) (lf 63228026200147) (lf 1135040162709586106) (lf 113262180548666))) (node (node (lf 13624369291) (lf 11437260579116744491030) (lf 16711884953) (lf 3162451)) (node (lf 47832446984211) (lf 4094107681) (lf 1908965) (lf 3539327)) (node (lf 10403111055) (lf 99739700883462732043010058) (lf 1099011914909499570) (lf 13825064995)) (node (lf 96218878664843) (lf 8929188018558074372242) (lf 3187075) (lf 827459))) (node (node (lf 113811198713999) (lf 8120639541) (lf 14698504347) (lf 3514795)) (node (lf 1253401) (lf 1679555) (lf 127558852591782) (lf 15704653930)) (node (lf 88521223381137) (lf 14832771277) (lf 139104933028053) (lf 16644333688)) (node (lf 96218677297294) (lf 14564368533) (lf 3293473) (lf 15369617486))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 1761367) (lf 3309861)) (node (lf 13892706439) (lf 136901614297257) (lf 68725718605901) (lf 3408231)) (node (lf 101715094462601) (lf 1745101) (lf 66527500755017) (lf 10200834072)) (node (lf 352291) (lf 1695823) (lf 9298276040562678857908) (lf 1425475))) (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 6863008549520194945170) (lf 119311441649815) (lf 3506487)) (node (lf 5570224147) (lf 11584834533905444192282) (lf 6376087639) (lf 3359091)) (node (lf 50031738707987) (lf 118211393151111) (lf 15772442827) (lf 138548666662936)) (node (lf 1876149) (lf 5436465229) (lf 1121530463204868280) (lf 117659958689846))) (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 16443187381) (lf 14564384981) (lf 3260741)) (node (lf 86321931657363) (lf 8389107741) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 15638077641) (lf 64329148555315) (lf 136349911810076)) (node (lf 8486322021408760414342) (lf 102158438002440724053245970) (lf 1711436585663037532) (lf 126456320278586))) (node (node (lf 918820095555379338) (lf 101167352135846) (lf 51133398278219) (lf 3424599)) (node (lf 12282175639) (lf 581699) (lf 56631493189671) (lf 1425552)) (node (lf 10738647182) (lf 120410416439435) (lf 68727329415253) (lf 14631067738)) (node (lf 129204361715851) (lf 7852433491) (lf 3326211) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 126458199326806) (lf 1597575) (lf 1597575)) (lf 63225878454323) (lf 52232775721031) (lf 3260711)) (node (lf 114908697059469) (lf 833265998702641304) (lf 14832853205) (lf 3342697)) (node (lf 119309428072601) (lf 1630279) (lf 136904835915945) (lf 102264782405656)) (node (lf 1400995) (lf 12322848423588720590862) (lf 1693419988130267224) (lf 14631157850))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 3825639475) (lf 118761685926038) (lf 3440955)) (node (lf 10134659219) (lf 102816351084699) (lf 14832836769) (lf 3506547)) (node (lf 10537361547) (lf 8486430125394151096454) (lf 8389501035) (lf 100066027552796)) (node (lf 1324087979878400006) (lf 14027448465) (lf 2072763) (lf 126456051843126))) (node (node (lf 5033517067) (lf 1499191) (lf 14564384921) (lf 3342663)) (node (lf 954862087519273109) (lf 139100905906333) (lf 8929278099347788546210) (lf 3539325)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 1666395641519685682) (lf 12214255651)) (node (lf 15637881001) (lf 133605361361107) (lf 16980549853) (lf 138550948364346))) (node (node (lf 9731956875) (lf 1515577) (lf 12765570287405265141786) (lf 3359067)) (node (lf 14429642899) (lf 1630403) (lf 1612345298024710182) (lf 1597584)) (node (lf 158331889221656) (lf 1679437) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3482023) (lf 16241942642)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 92487031319405306755432466) (lf 52232641470487) (lf 3309867)) (node (lf 7674566190327676371080) (lf 1116994424494424216) (lf 16980353237) (lf 3457387)) (node (lf 7969822190145161576596) (lf 56630151012359) (lf 1925227) (lf 117657945423896)) (node (lf 1384611) (lf 114912858267791) (lf 136905641238745) (lf 15704899690))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 4094107701) (lf 66526426882133) (lf 3375425)) (node (lf 10403111059) (lf 846779546229620890) (lf 120960776274080) (lf 3375481)) (node (lf 12550627475) (lf 7047028807) (lf 1067481769849749676) (lf 113260167282716)) (node (lf 100616656707719) (lf 1728595) (lf 1925339) (lf 138550679928886))) (node (node (lf 11476787339) (lf 11437260579666835947558) (lf 14564368537) (lf 3440975)) (node (lf 30238247673863) (lf 516151) (lf 893029) (lf 3441023)) (node (lf 10805797015) (lf 58829979639883) (lf 16309313715) (lf 1597475)) (node (lf 1342104577679573002) (lf 133605092909203) (lf 778303) (lf 14362894422))) (node (node (lf 113809185431687) (lf 8120639543) (lf 14832853147) (lf 3490139)) (node (lf 14429905047) (lf 630857) (lf 127558852821190) (lf 1179749)) (node (lf 10805780625) (lf 14027432139) (lf 136905641320661) (lf 16241279011)) (node (lf 12684992653) (lf 14295916693) (lf 3244315) (lf 16913031292)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 102816485367955) (lf 12617996333166656798742) (lf 3326259)) (node (lf 1204243) (lf 33539064422427) (lf 16980353181) (lf 3408241)) (node (lf 50029725442067) (lf 127007486189767) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 1482921) (lf 114363102478478) (lf 136905574121688) (lf 102266795671606))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 12148170901) (lf 66526426882073) (lf 3522881)) (node (lf 14161240211) (lf 8389107771) (lf 120960776274080) (lf 3473785)) (node (lf 14698373275) (lf 14027399367) (lf 860241) (lf 15369207836)) (node (lf 127005338427527) (lf 63228026216531) (lf 2072701) (lf 117660227125306))) (node (node (lf 13624500363) (lf 101717107957927) (lf 9150562459341049888920) (lf 3277139)) (node (lf 47832446984199) (lf 499745) (lf 1941733) (lf 10201727000)) (node (lf 87971266216078) (lf 120410416455883) (lf 2007157) (lf 13825761358)) (node (lf 129204361732267) (lf 8929206032956583854226) (lf 3227907) (lf 1876035))) (node (node (lf 11745222795) (lf 8120639513) (lf 990912328639266970) (lf 3162467)) (node (lf 48929945346069) (lf 1745091) (lf 127008761233574) (lf 16241524850)) (node (lf 10805813393) (lf 15906513101) (lf 139104933028021) (lf 16912449571)) (node (lf 11745444006) (lf 16443482325) (lf 3178789) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa427c3d30855 0xc32428c1850316 0xcfc1cf4853868a 0x1b4c34248558746) (w 0x215e36986368d0b 0x1aea31fc5f30c7d 0x216e31d88598d7a 0x217635d86bd0d41)) (q (w 0x1b9a42fc2d70f05 0x163a03bc08900ee 0x1b442ec48618a06 0x1b4c35b48638bea) (w 0x219e36986d090cb 0x13a4434c6850d6d 0x18aa435c50310c2 0x17bc345462b8da6))) (q (q (w 0x1ada436c4ef0d17 0x21842ec886790ce 0x2196432862090df 0x1452438c26f04d1) (w 0xb41d04873839a 0x21de1bb885290eb 0x1b4c34e48798742 0x81a368c6d110f7)) (q (w 0x1b6c2ec487d83ca 0x2206045820290ff 0x1e7a441c08b0409 0xe8a442c2d505ae) (w 0xb543c2487990f2 0x22260bd8166910f 0x8542ff86c10c31 0x3dc0b44215832a)))) (q (q (q (w 0x222e13b82568c33 0x102446c2470b0d 0xd14218402b8056 0x8ec113488f867e) (w 0x22463158636844f 0x12f2449c1bd09f1 0x3a40b3489588b6 0x22660748162912f)) (q (w 0x6a44dc08b02c9 0x1fc44ec7d70ec6 0x1e0c04587a4913f 0x228e03f801a9143) (w 0x22963c187a30ea2 0x1e043fb88a30f39 0x229e2fa86c49147 0x114e07484530229))) (q (q (w 0x1b6432cc6a50cb1 0x169e22e85a69153 0x189232dc67d0cb5 0x1b2431c46258bda) (w 0x1b4c33748ab8d8e 0x17c62f88630915b 0x19da316c6c90c59 0x1d9c00d45f18be2)) (q (w 0x22b436247678fb6 0x20942538816915f 0x1e043fb801a9163 0x1eec3aa801a9167) (w 0x22d6096812f0eab 0x182417c85e90c95 0x22e61d6830c916f 0x12e425e849b092e))))) (q (q (q (q (w 0x22f6192839a9177 0x176245cc4911171 0xeac25d46d78dae 0x116c22b830d0936) (w 0x125c18648bf9176 0x22fc3fd48c18936 0x1fea461c7db1036 0x2022462c78f0116)) (q (w 0x1fe2463c4a90956 0x20343eb88c9917e 0xc32465c4a70952 0x129c3d448cd8756) (w 0x129c40d48cf8f4e 0x1db400d48d1901a 0x6a469c30d0edb 0x1d8c4048139027a))) (q (q (w 0x235625484ab0fae 0x164a310c6d30c41 0x188431b48d790b6 0x199a46dc25b11b3) (w 0x1b4c33146678d7a 0x6a46fc6b711bb 0x195a3a8c7a30ea2 0x9dc40a46578cce)) (q (w 0x9b2471c7a711c3 0x1b2436348e5837a 0x23a60e681a891cf 0x1872461c4931185) (w 0x85e30282170bc6 0x178e40687630351 0x6a23b1c64305f1 0x18223c0c8390f02)))) (q (q (q (w 0x5922f4c1950bd2 0x3840b1460980fe 0x23a2476c13711d7 0x168c2d284e10af2) (w 0xf5421748e9831a 0x20403f878a91df 0x6340c8826c91e3 0x4ec09b876691e7)) (q (w 0x7940ff48f5827e 0x23e603f816891ef 0xbcc21948fb8276 0xb5c3a848fd85de) (w 0x240609d813711ff 0x188a481c08b02d1 0x241612e82a30c5a 0x58a483c8a70ca5))) (q (q (w 0x4e400d49098272 0x24360de82049217 0x19c2487c6d30ca5 0x244633286718d92) (w 0x15d42cf491388d6 0x245e3458668922b 0xeac1cf83790975 0xbbc19849198116)) (q (w 0xbc41bc830c9237 0xeac48ec4bb0736 0x24860de8206923f 0xe841cf833100be) (w 0xefc40e49238106 0x1d22493c83d124b 0x1f2a494c2bf057a 0x1e72495c745057a)))))) (q (q (q (q (q (w 0x211a496c72d058e 0x13fa497c743058e 0x13b2498c2ef05ea 0x1e2400d49338a06) (w 0x23cc00d474d8e9a 0x52406648f391fa 0x6a49ac0b10802 0x80a3afc7d30ebe)) (q (w 0x24e6041893783c6 0x71249dc3cd085d 0x19f436d41c5831a 0x137427085a08db7) (w 0x24fe1108268927b 0x17bc351494181c6 0x1a4636986908bdf 0xca41d046a38d6e))) (q (q (w 0xa540cf82929287 0xa5635e86aa8527 0x1732355c6d30d4d 0xbcc21649458a5e) (w 0x22ac171494785de 0xb1c4a5c5cb1293 0x253e355869c929b 0x1652453c8a70d4d)) (q (w 0x17b436549518d6e 0x1ae22f6c6bb0b96 0x16442e386bb91ce 0x25560ed820292a7) (w 0x255e17188910545 0x164a4acc6c10bb5 0x1b2435445638ac6 0x164c208825892b7)))) (q (q (q (w 0x17d42f586b70c46 0x10462eb86a70d52 0x17ae12c88650b25 0x10442a784170812) (w 0x1b2434344118bae 0x154427784178d52 0x1a9e13b88448c47 0x176e2ee85db000d)) (q (w 0x1a7a2eec33f1235 0x15842a746a991ce 0x96c432859492bb 0xe8c2ee839e90cb) (w 0x17224afc3670bbb 0x1bca4b0c2bf0a5e 0x1b144a2496382ee 0x9d413b872492cb))) (q (q (w 0xb8c44882a492cf 0x25a62eb82bf1123 0x171a4b5c2770f05 0x14bc28f496d8a5e) (w 0x17ce2f9863292df 0x2012319c2c30b95 0x3440b4497184ee 0x64c26d84cc92e7)) (q (w 0x25d631586c4899b 0x10424bbc08702cd 0x1e437844118ac2 0x25ee281859492f3) (w 0x255a329c87b0ca5 0x84443dc5d7057a 0x25f613b87f292af 0x9624bfc2110aa1))))) (q (q (q (q (w 0x260e171898191b2 0x80a4c2c6a50d2d 0x84415141f383e6 0x1a4e3648692930f) (w 0x19724c4c5f30541 0x262e321865d8d82 0x1b9a4c6c2f9078a 0x2646045898f80f6)) (q (w 0x242a4c9c561100d 0x22e2485c8230fe6 0x12e425e88b9891e 0x21c045874c932b) (w 0x26661a6809c932f 0x30c12283fd019d 0xc74223830c9337 0x10c24cec433085e))) (q (q (w 0x1a224cfc44b063a 0xc941d149a18d7a 0x2696248830c9347 0x269e01980370865) (w 0x10bc4d4c3f90619 0xe7a4d5c37d111e 0x16c10149ad8116 0x26c61fd830c935f)) (q (w 0x26ce223844b0619 0x12ea4dac3270865 0xcfc18649b782ea 0x26e625a843106ee) (w 0x9b24ddc4590619 0x67414b49bd8412 0x27064d98430937f 0x16124e1c3f30619)))) (q (q (q (w 0x27162cf85a5048e 0x164a4e3c48f1349 0x14042d249c9887e 0x73c28949cb84de) (w 0x81a4e6c59f0b46 0x261429149cf83ce 0x23361d688cc93a3 0xe724e9c3af0ddd)) (q (w 0xe8a1cec3af00f6 0xe7437749d58116 0x7240e2439d85de 0x9b44ecc26913af) (w 0x1c4c384801a93b7 0xe76178839c8e13 0x27763fe84a91035 0x17d62fa86c50b99))) (q (q (w 0xbe400389590c85 0x2014254882292b3 0x10bc1f984b893bf 0x65e0cb801a93c3) (w 0x278e3b384a90ebd 0x13844e249e5817e 0x1bc0b249e78b3e 0x1ea425487a493d3)) (q (w 0x1c54254871893d7 0x27be111826c93db 0x27c625e837d0971 0x27ce180830708be) (w 0x231c3fd84a70ff1 0x27de28085a093eb 0x27e640684ab0ff9 0x27ee3af84ab1139))))))) (q (q (q (q (q (q (w 0x12e245bc8b70329 0x124c4fec4bb068a 0x1f5c25587d293ff 0x123c248830d1403) (w 0x200425588109407 0x1bcc25586f0940b 0x1e2c255878c940f 0x202409287389413)) (q (w 0x1e34253878e9417 0x1c5c2538718941b 0x14bc24485cc941f 0x1bc0bd81649423) (w 0x132e26d84ca9427 0x59a50ac3410659 0x5ec3734a178102 0x286e50986e69433))) (q (q (w 0x65250ec17911d9 0x80c3734217842e 0x17644338592943f 0x1b52510c56110cf) (w 0x17642348a238ce2 0xd4c1ac8958944b 0xd1c19f84fc944f 0x28a6226842e89fb)) (q (w 0xb8a515c2c705c5 0x5fc1da48d791ae 0xc1c18184b50972 0x11a42fa866e945b) (w 0xf041dc89588beb 0x116c22b830c945f 0x26ee22a89ba9463 0x11a434b86a50ce9)))) (q (q (q (w 0x10234bc3570a4a 0x1a9604e80990052 0xe7a519c3250865 0x1aba51ac05d00aa) (w 0x28de33b854b0cfa 0x65251cc17702cd 0x5dc0af46078c0e 0x1adc4bd4a3b80de)) (q (w 0x107c33186d3147b 0x1b4e28184e88cc7 0x184251fc2d704b1 0x1c0d785e50cf6) (w 0x1af434486d28c23 0x176436d866a8d13 0x1b6e36a85d88d7b 0x1b1c36486b910c1))) (q (q (w 0x1b1c36486d49483 0x171c364c5d90d8f 0x192e32582f88dab 0x1c2a521c6c50b91) (w 0x11544e640eb81d6 0x291e1d786e6948b 0x19aa524c16b02c5 0x1b1c2e6466b8cfa)) (q (w 0xe941c546c78bb2 0x29362f986dc9497 0x1502153c5d9054e 0x140c42ec86110ba) (w 0x5ac0b24a4f8f2a 0x18a6320862894a3 0x294e2ec82590dba 0x150252ac2c30e59))))) (q (q (q (q (w 0xd42174a57874a 0xc41cd4a598856 0x1cc3734a5b873e 0x297e16182a294bb) (w 0x298652c832f0855 0xcc2531c4350855 0x2732198c39b14b6 0x113425a4a65889a)) (q (w 0x29a60ba872c94cf 0x221a535c8870d91 0xdfc25a4a6d8446 0xfd44e6437f8706) (w 0x17621c1c30d1376 0x60438546d18da2 0x29c6373827f14df 0x190a539c6b70b2a))) (q (q (w 0x190e17c867f0d82 0x9a253ac1790e15 0x6e427c4a778176 0x191632282f894f3) (w 0x1aa62a086a90b8d 0x13dc27c80370659 0x29f619484fe94f7 0x21ce27b887309fd)) (q (w 0x172a53fc92d0b95 0x5fc3734a818abe 0x2a161d284bb1507 0x12d4543c3b10dcd) (w 0xe9454184be9513 0x192632482f8897f 0x2a2e13f816d05c5 0x19da4c5c98b05f1)))) (q (q (q (w 0x29b442f46778cfa 0x293652685d88cfb 0x19ba536c7931399 0x21bc3ca466f90ae) (w 0x9fc49688d690af 0xed40c0870b087e 0x5ac25a8307145a 0x2982546ca470972)) (q (w 0x2a3e3c48a09088e 0x217a526ca4d0545 0x1b4c3ca4a9181ee 0x25ac13f80ea9527) (w 0x25ae4c7839e81d7 0x288e2ec8a2308d5 0x2a5625d83f90979 0x10aa54bc3130715))) (q (q (w 0x22a42ec4a99864a 0x2a6e13f88d69153 0xe3a53fc6c514fd 0x2a1c25d4a9d861e) (w 0x2a8652384b4953f 0xaa266c2f50999 0x64c265402b8396 0x8ae0c8822a8397)) (q (w 0x160a0e1c18d0385 0xbcc1ed44cb89c2 0x160e270858487b7 0xcb2267c193099d) (w 0x644114432d85de 0xf7e17983de8453 0x7ba0f5c18f03d5 0x63c0f641ef831e)))))) (q (q (q (q (q (w 0xf6617983d883db 0xf821eec2f307b9 0x6340e343e185e6 0xcbe177832e838f) (w 0x161a2c2c4e11119 0x63c0f8458789c2 0xdb6178836c83e3 0xdaa29bc4df0a6d)) (q (w 0xbc443b436b85e2 0x144e26e851290ef 0x89a28ac4dd0a29 0x2044cb42278322) (w 0x265e1778a14911b 0x15c20ecc18703b1 0xb9c18d457189b2 0xd76174835c8637))) (q (q (w 0x15ca285c4d50a15 0x13642b7457389b2 0x84e0c482128adf 0xf120d7c185035d) (w 0xbac1e343c585d6 0x75e0c381d6878f 0xc620d8c1850361 0x62c263431985ce)) (q (w 0x13160c584c4898f 0x222a4e7c07f139d 0x1df4485488b85ae 0x8560c482149217) (w 0x28b24d5c8fd1355 0x544914a158932 0x241616c89049247 0x289a4cec8fd1339)))) (q (q (q (w 0xbac5174a2785d2 0x247e180891e945b 0x1a517c07f0409 0x179c00345e58bca) (w 0x177e2ef80068bcf 0x652003c5e1000d 0x18040ca45e18bfe 0x180630181948bff)) (q (w 0xbe20cac6050329 0x1b742ec42f98c8e 0x176636c85d88c07 0x19fa2fdc6410bf5) (w 0x1b0432646058d82 0x182e360860a8c83 0x186a309c6c10c25 0x1b0c2ff461b8d86))) (q (q (w 0x177e35a85de8bff 0x1912300c6b50c01 0x1a6c30746458d6a 0x1e34d80068c1f) (w 0xbe20cac69b0329 0x19ec2fe42f98d36 0x179633d85e48bfb 0x17e2323c67b0c91)) (q (w 0x18d430f45f98c6a 0x179e31a85e68c3f 0x6a0c6c18d0035 0x64c00d419b8336) (w 0x60e0c1801a8327 0x6a0c7c18f0035 0x66400d41918322 0x18d63ac801a8333))))) (q (q (q (q (w 0x6a324c76b0035 0x1de400d464d8ee2 0x19fe395801a8cf7 0x6a34dc77d0035) (w 0x1b9400d46b58eea 0x3600681a88037 0x6a2009c0130351 0x1d6c0d44017802e)) (q (w 0x131e17684c68353 0x131a262c2ed0989 0x134c26244c789a6 0x1b063f1876c898b) (w 0x133a361c2f50395 0xbd40c944cf89b6 0x60e3ab81828327 0x192231ac2e50c69))) (q (q (w 0x1f8c0d446498fc2 0x19363f3864c8353 0x19fa33dc7ef0cf5 0x1fcc34d467f8e6a) (w 0x1ad63f586b48d37 0x248a00dc6ef0035 0xc2448f46d98012 0x10ec21b86468dbb)) (q (w 0x1cae21f8a748dcb 0x1e723acc357152d 0x140c2a0852f0b52 0x1e6c3adc5b10f2e) (w 0x1e4c2ec85ef0706 0x19521c1c7950f12 0x19f4526476b8ce2 0x126439681250586)))) (q (q (q (w 0x10d4539476d8412 0x140c1d284b50976 0x1d643c547718eb6 0x218c2f787708eeb) (w 0x1e6c3b6867d0bb2 0x1e3c3c48793061a 0x1e5450687850f3a 0x1dc60928a5e8edb)) (q (w 0x1e4c1868a450ed9 0x3dc3c1476d8f12 0x1b14508477985b2 0x49416182a30c56) (w 0x1e5c55084990e5a 0x29843bc82090b62 0xc343b68447085e 0x1e742ae878f0f26))) (q (q (w 0x72c2da87850b52 0x221a3b6c5b10f12 0x2a343c6477d8b6a 0x3ac2c8491f896a) (w 0x14bc2a086a110b2 0x1df448f842f0a06 0x1e743cd84b5074a 0xfec2bd857707fe)) (q (w 0xc343ca876d0abe 0x16c43cb87890f26 0x1a8616d85908af7 0x218c47386b70b92) (w 0xe941c1476d8db6 0xfc41f984b50efa 0xc342bd83cb141a 0xe0e2d987890f26)))))))) (q (q (q (q (q (q (q (w 0x15ee009800d0321 0x12ec3adc3a50eb5 0x1cb424e8175123f 0x1b6c2f7862d0ee2) (w 0x248e3c78a0d0bb2 0xd8c522c15b073d 0x27c405c874d0756 0x1e242178a5914c2)) (q (w 0x1cb424e891e94bf 0x1b6c2f7862d0ee2 0x2f4446491f8bb2 0x2474213816702c6) (w 0x247c254878b0756 0x247e10483070f26 0x1b6c316877114d1 0x9fc092887a94eb))) (q (q (w 0x5ac53a81750e5a 0x297c227870b123e 0x8243ce87851246 0x72c2ae85a90b6a) (w 0x16c43c783830f12 0x28f248fc7950efa 0xaf4171492390c6 0x11ac092872c947b)) (q (w 0x117a52fc481093a 0x9fc5154a7582f2 0x1c2c0ba872d151b 0x12d40b58a75089e) (w 0x18fc3ad8a5f0976 0x21fc30185ef0cee 0xedc3cd83070bb2 0x10a41bc89b88eb7)))) (q (q (q (w 0x22341d0839f0846 0x28343c583d70756 0x1e743c2875b0952 0x1e6c48f85a90b6a) (w 0xc1c3ca87930f12 0x1d6e3be878f0706 0x1dd61d283ab0ee9 0x1cb424e81750976)) (q (w 0x1b6c32c862d0ee2 0x11343c68a0d0bb2 0x8243ce878514da 0x1e542ae85a90b6a) (w 0x1e3c1c187890396 0x1d6c3be85b10f2e 0x36c4ed87828397 0x30443f866b083a))) (q (q (w 0xf6c385800b0176 0x113422e878d141a 0x72c1db8a6d086a 0x1df41c183070eb6) (w 0xce619c88b68397 0x51c2a0858f07da 0x1b2c2fd85ef10b2 0x14bc2e586cf0d9a)) (q (w 0x1cb416181250a06 0x1e1c3c88481093a 0x1e743cb836f0e96 0x161c3c2822d1512) (w 0x27c40b585a90b6a 0x16c41c183070f2a 0x1e2a1f6c79b0abe 0x161e1d588570952))))) (q (q (q (q (w 0x2842366ca190975 0x127439682c31482 0x1d6e3cb879d0f2a 0x1b32283c507116d) (w 0x1e1444385870eb6 0xfb421a85a90b6a 0x16c43c783830f36 0x3ea1f6c1cb0abe)) (q (w 0x22a43ac4587805a 0x1e2c53084a90f1a 0x1d6e25a83a50756 0x28343c58a45085d) (w 0x172c36288630952 0x12741be872d0586 0x1d6c3c7848106f2 0x1e543c489f10efa))) (q (q (w 0x16c43cb878f0706 0xfb42ba879d0abe 0x1d6e2da87850396 0x120424e8a550b95) (w 0x1cb424486329153 0x22a43ba84bb02ea 0x218c2ec86c50cb2 0x11343c68a0d110e)) (q (w 0x1e742da87850eb6 0xe0c3ca83ed0aea 0x157c2d887970f1e 0x2ec4ed43838396) (w 0x154c1c143ed8016 0x218c31b41cb8396 0x15d614f85228707 0x72a319c35f0661)))) (q (q (q (w 0x195c1c841cb8b66 0x17644c2896e8eb7 0x247e02c836c8eeb 0x1e2a4dcc3a10736) (w 0x1dd43cb4a419532 0xf3c1e58a0c8eeb 0x25964568964879f 0x1cb4161812508da)) (q (w 0xd5c3c284810932 0x1734457846c948b 0x29561618489024a 0xe2c536c30f10e5) (w 0x21fc3ba865b0982 0x28544dd82d50f26 0x14bc52a872d150a 0x1e2c52283570f0a))) (q (q (w 0x16a43ce85b30f1e 0x1e243c9830d0b6a 0x29162d887970396 0x2a1607980ed0325) (w 0x173447382d50db5 0x12043cb82c30a5e 0x2a8424c872d0f3a 0x2a8e52384ba952f)) (q (w 0x5ac15f827f05c5 0x1df443186371546 0x16d43c285a90f3a 0x115c4dd870b0f36) (w 0x16c45228a9707f2 0x16a43c48793061a 0x2902522c5b50f0a 0xf3c50684a9088e)))))) (q (q (q (q (q (w 0x72c2d9878f148a 0xf3e3c48793061a 0x1732522ca1913e1 0x12fc3964a97858e) (w 0x2a9605d83da9547 0x54c05782490195 0x1a0a553c163029e 0x5fc25d4aa98bce)) (q (w 0x28aa555c49d0762 0x343a64aad82da 0x502557c013002e 0x2a1c1e74ab18016) (w 0x1b1e29786c69567 0x3b41344ab58f2e 0x25ac3c54ab7844a 0x1cb42978a5506ae))) (q (q (w 0x1e5c25d8379093a 0x824438496b8f3a 0x2acc50c896a94ab 0x16c42d485b50f0a) (w 0x16cc3c7496b879e 0xf5c219496b92d6 0xe8444680ef1567 0x12a43c583ab064a)) (q (w 0x10ca55cc78f141a 0x16cc55c4abb8656 0x72e0e583cf12d6 0x14bc2a588a70b8d) (w 0x63a1e7c5610986 0xf0c51348a781de 0x2ae63b5846892d7 0x171c343c8e70d0d)))) (q (q (q (w 0x2a4e261852f1526 0x11aa55ec63f05c5 0x241c1c54abf915e 0x241e29783570b8e) (w 0x1082560ca9110c5 0x21cc0b1830f01a2 0x11ac2a5811d0982 0x10ba561c793077e)) (q (w 0x2902560c78d1582 0x29063c78a0d0952 0x2b1629783570be9 0x172a563c38305c5) (w 0x16e43c282c314d6 0x1aa42978a6b8f2e 0x2b262b087950a06 0x1e5c2678a6d120d))) (q (q (w 0x1e6c2b087930f12 0x2afc2e549078f32 0x2b0a536c2c3024a 0x1b1446e88ad0d56) (w 0x16e43cb852f0b8e 0x15841df8a6d0f0a 0x1de44314abf8f36 0x1e1416185cb0d8a)) (q (w 0x1e2c48385b91587 0x2afc3c68a99085e 0x12041d284b11592 0x72c3cc879b0ac2) (w 0x2b2e2dc8784957f 0xf3c5368acd8f2e 0x158454943cf8ac2 0x10ac1878a6b0f2a))))) (q (q (q (q (w 0x1e541e783bf0f1a 0x1cac20d43cf8ac2 0x171c18786c511ba 0x1e5c267852f10e6) (w 0xefc53687850b72 0x1e6c2b087930f12 0x2b32395c1cb0f32 0x172c2e382c30a5e)) (q (w 0xf3c3958ac094d7 0x29ac3628abf097a 0x72c3cc879b0ac2 0x9e42c843cf8902) (w 0x3dc281870b0f06 0x2a3c4ce879501d2 0x21641e78a0d1482 0xfe42408a6b0d96))) (q (q (w 0x1e3c24c872d07e6 0x1e643cd8561091e 0xc3424b879d0396 0x171a1e7c7890f26) (w 0x239c234854b0a32 0x1ae445686ab0a33 0x1e12395c5610d6e 0x158456147798ef2)) (q (w 0x19c444386da951f 0xefc3c2812508d6 0x1a7c4738a969527 0x14bc24083a50a82) (w 0x2a5e1638ab48d3f 0x1a7c55fca190979 0x120454985b90f2e 0x125c3c6872d0f3a)))) (q (q (q (w 0x1e64247878f0932 0xf3c2cf85010396 0x1e4c18683f907fe 0x1524235469f8f12) (w 0x19c4549c5cb0ee2 0x218c36d86c50c5a 0x221c560c1250586 0x194c1c54ac38f0a)) (q (w 0xe9455f46538a82 0x1e5c29783570ca6 0x2a643c58ac30b72 0x72c3cc8793139a) (w 0xc3c2cf85010e5a 0x15242e546538856 0x1204329869e957f 0x126424b879d07e6))) (q (q (w 0xffc1e7848f0f1e 0x1e243c9830d07f2 0x194c52089cc8ca7 0x123c1f983ff079e) (w 0x1e243c9830d07f2 0x3cc076874c879f 0x18fc546870a8ca7 0x172c37386cf0302)) (q (w 0x5ac2b08489058e 0x1e52520ca690d3f 0x14bc5274a8d94f6 0x14045464a4f8ac2) (w 0x2b0e017818c951b 0xb1c2f6c5ed0b25 0x289a566c5610912 0x157c2a54acf8622))))))) (q (q (q (q (q (q (w 0x2aa655484c495a3 0x106c28f89850cd1 0xefc1ab83130986 0x2b56039816695a7) (w 0x130c43086a312dd 0xe9425d46a38ac2 0x12a4550878a95af 0x225e0bc88969543)) (q (w 0x2a3a56cc0f302cd 0x16ac2dc879d0912 0xf3c50c84b8951f 0x2b762448a6c95b7) (w 0x1b456fc0d102cd 0x199c1c6841d15c3 0x2b8e33a86730cb2 0x11ba572c5610f39))) (q (q (w 0x289c0b1811d15c6 0xc5418880d101aa 0x1d2c3c8841b083a 0x2b8e3c5878d077e) (w 0x221c2c985af15c9 0x237435e86b704fe 0x10d43cd83e315c6 0x12ec1d284570e16)) (q (w 0xc3456d8447079e 0x72c3cc87890f26 0x2b8e29a88b691bb 0xf3c25d8a4711b9) (w 0xe3c570841e91bb 0x221c13f886695c3 0x1e6c0e587990ac2 0x4f409c874c95cb)))) (q (q (q (w 0x16b4572879c95cf 0x10d446e878f0b76 0xc3456d84570e16 0x1e3a46ec7890f26) (w 0xafc46b4ae58b76 0x286446e4ae984fe 0xca4573847e91bb 0x1e7452788730726)) (q (w 0x16dc2d68797099e 0xfc41d28a0d1412 0x12e425d8435088e 0x1e4c18681cb0f32) (w 0x23743cd83cf0f12 0x28342238aa0949f 0x1e243c9830d0f1e 0x2822550c8dd079e))) (q (q (w 0x8444c04a09948e 0x1cb407587831456 0x3440b5817501ee 0x12d450483c9085e) (w 0xb1c54d40eb8bae 0x1c2c0ba872d1303 0x1584075843508ae 0x16ec2d687850f3a)) (q (w 0x175c527816b1542 0x72c3cc879b11ba 0xf3c3c48793061a 0xf3e368854081d7) (w 0x12d2368c52f0a81 0x49454948dd876a 0x115456d4a098912 0x3ac3c48793061a))))) (q (q (q (q (w 0x293e06083ec81d7 0x3aa522ca4501d5 0x2a4e25a8a87950e 0x53a51bca3708d1) (w 0x32a080c1630202 0x54e0aa81530162 0x28dc2c784c31519 0x1e5c26783570e56)) (q (w 0xefc56e87850b72 0x15843c587890f1a 0x21c42c9472b8f32 0x1e0c0a08859017a) (w 0x22a416c80550d96 0x2a3c3c2816302ce 0x1cb42b0878f0b72 0x1b145354871893a))) (q (q (w 0x58a454c481115a 0x22a4236811d1522 0x1cac438879706ae 0x3ac240849d0e5a) (w 0x291421a878f0f16 0x1e6c0e587990ac2 0xe3c187843290e3 0x59c536806d076e)) (q (w 0x16e4547890f0f0a 0x2b2453589070d8a 0x15843c584890e56 0x402454c79b0f32) (w 0x10ca080c8870262 0x1d340b389078062 0x4c409783df0ef2 0x4044f98aa7025a)))) (q (q (q (w 0xe941c088a90e5a 0xc1c0e588710976 0x291421a878f01d6 0x1de62d788868203) (w 0x2882080c1010f3a 0x21c6227870b04fe 0x120424e872b0e59 0x10d40758a870976)) (q (w 0x1e643cd88710396 0x2a7a395c4350396 0x1cac3ce80eb0936 0x406522878f0202) (w 0xf1a395c793155d 0xd5c51243c79316 0x86010831a9153 0x10ba18dc5650c0d))) (q (q (w 0x128c186498b81d2 0x2ec1ef44a18942 0x1b9a251c4310856 0xc8427b4a2582ee) (w 0xe34010838a946f 0x107c00f83908043 0xdc41c54a6b862a 0x7c2f34a6d86e6)) (q (w 0x1261c7838b0092 0x15342a580ad0789 0x2a3607c8aba815b 0x147a547c30f0861) (w 0x1a3a54dc37506e2 0x10c2ed468f8bd2 0x2a862b0896c953f 0x2abe27f834309f1)))))) (q (q (q (q (q (w 0x10c255dca2502c5 0xc8c1864ac98656 0x2b9e1d986e695b7 0x2f41344aeb896a) (w 0x11ac14e85ca95db 0xa5433888e70a9e 0xa7624086d70db6 0x1e743cc856112c1)) (q (w 0x1e5c36d88e70f36 0xa744fe49618b6e 0x2b743968a830202 0x15844b0878f077e) (w 0x1e743cd83870f32 0xb8a14ec7850f1a 0x1e6c0b582bf14e2 0x29c618784f692c3))) (q (q (w 0x27f2577c53b0b21 0x72c301863f12c2 0x15b42b58ae295e3 0x2bd62e685cb15e7) (w 0x1cb416186db11ce 0x1e445788481092a 0x1e743cd874b0f0e 0xa740e583330f0a)) (q (w 0x2bde2d8829c95e3 0xd5c297857508d9 0x1e7457b8797156a 0x19c4578878f0f0a) (w 0x27f22bac6db0d26 0x18fc4b085750902 0x1e1414e81cb0c06 0xc4c20d429d8f3a)))) (q (q (q (w 0x40453a8a448aeb 0xe1c07583070b76 0x29043cd4961853a 0x29d62dc87969483) (w 0x29044fe84811542 0xa744b085bb0f1e 0x1e743cc86db11ce 0x24b454549618f36)) (q (w 0x29063738a6f0e5a 0x2902537cae70395 0x16d44b04a419506 0x1cc3a6429d853a) (w 0xe9c29a854092c3 0x21c621a88709517 0x18fc4388a410971 0xcfc25148718c06))) (q (q (w 0x21c414e4af18606 0x21c63cd879d0f32 0x2bde18183210945 0x172c3cb82bf1595) (w 0x120436d88e71542 0x1e6c3cc856110e2 0xe0c52048718f3a 0x112c3cd8a6f096e)) (q (w 0x290614e88710396 0x72c2258a6f0979 0x129214ec29d10e2 0xa742d98a6f9506) (w 0x72c18083031482 0xedc2a7429d90e2 0x27f42d6810090e3 0x10dc18a8a268203))))) (q (q (q (q (w 0x58c068841d0842 0x11ac234811d023e 0x1b5c36d86670ce2 0x1e6c3a58791077e) (w 0x2bc425e4a418666 0x1e3c520878d0896 0x230424f84930e5a 0x1e4c3c481010902)) (q (w 0x4063cc829d070e 0x158c43386470635 0x1e44539827f0a12 0x2164431874b0f0e) (w 0x113c38584350dae 0x40650c81008637 0x3322b1c22304cd 0x290608c811b015e))) (q (q (w 0x402539c5e90d65 0x762080c29d0b52 0x10c214ec6010c2a 0xd0c4e2460181ea) (w 0x2be603681649597 0x13e427b80370385 0x9ac11d822a95f7 0x3cc0e08afd84da)) (q (w 0x2c0621a85a295ff 0x1b454e4b0384de 0x21da54ec1690862 0x11241864b0587e2) (w 0x143427b444988a2 0x28de2868a36960f 0x29ea584c0f91591 0x2712585c4f70682)))) (q (q (q (w 0xdf44294b0d87fe 0x14344e2485387f2 0x2c4615f82e2961f 0x70a54fca9f0ec5) (w 0x13ec01981c904c6 0xa0c2d04b138862 0xd1c4e24b158afe 0x12d45438b178606)) (q (w 0x75a543c1010f26 0x148458cc5e10c26 0x14bc16482c306b6 0x1d2c3c88ab50eea) (w 0x125439684810f3a 0x1e5c26186db0d26 0x3ac58787950f32 0x1e3c543848f0922))) (q (q (w 0x1e3c2db87930202 0xb242498a888593 0x2b9c0754a878f1e 0xb2424984b5150e) (w 0xa542a542c98f1e 0x140427b4a878dae 0xc4c29787950a82 0xe942598ae1061e)) (q (w 0x218c34e84350d9a 0x1e5c43f866b0cb6 0x1e74080844d0f1a 0x26ec2db84cf0922) (w 0xb243c787890f26 0xb263c785ad0202 0x168a544c22104d9 0x92c2c14ae18506))))))))) (q (q (q (q (q (q (q (q (w 0xc0c18380ea9637 0x10840528048963b 0x1a0434186470622 0x9541ac86108093) (w 0x13b41c580a50046 0x12426283130842 0x15042e0854b0a9e 0x120c244872d097e)) (q (w 0x1d2c3c387910902 0x29a2024ca8b077e 0x16e44f887851582 0xa540248b0f01d6) (w 0x196c33586d71342 0x1404431869d10fe 0x1e7458e8793138a 0x1e6416485170202))) (q (q (w 0x18460ba8162897f 0x1e145608a698e5a 0xc4c21080d10b72 0x11ac08e84bf0f2a) (w 0x19dc4d082950092 0x1b5c34e865b0cd6 0x2714280886310fe 0x2c7408085170f26)) (q (w 0xb243cc83bf0f3a 0xddc1bc8a668093 0x128c1a18a44897f 0x1e4c4e282c908c2) (w 0x404024878d163a 0x144c0cf85828093 0x1262d58048948b 0x2a2e24084891545)))) (q (q (q (w 0x2a2c45485450b8d 0x1dd434e86c50a82 0xb241ab879910c6 0x140402487970a5e) (w 0x2c740808793138a 0x128c3c647758f3a 0x12d2545c30f0626 0x23045494aa3874a)) (q (w 0x14343c487930eea 0x29c41c54a938202 0xefc45484811546 0x2a4c3cc887f0cb6) (w 0x133c3cb82c906ae 0x299a538c7890092 0x2c4c460830f1496 0x196c538878d15ee))) (q (q (w 0x133c230879310fe 0x1243cb83570f12 0x2a4c2d287750592 0x14e428f47758202) (w 0x2684349838b09d2 0x21fc36b86db0cb6 0x1dd43ca84c31516 0x1243cb8357163a)) (q (w 0x1263cc82c908c2 0x289a3bac3bd12d5 0x152c2a885670152 0x8843a647758eea) (w 0x292e2d5879c92d7 0x190a2bac3bf0ae9 0x15442a784c50ace 0xc443c182690412))))) (q (q (q (q (w 0x107420d80d101b6 0x1b5c33582950aea 0x1e1c3c8859d10fe 0x1e4c4dd836f086a) (w 0xefc22e870b0f12 0x124080844d0f1a 0x1dd2321c2c90f32 0x11a423580d90622)) (q (w 0x19dc14a841d0836 0xefc43f86d70cd6 0x5d408e81628eeb 0xc44513846f14e3) (w 0x1cb406880d501b2 0x120c244841d0836 0x21fc3ba866b0cee 0x1d2c3c88b0b0982))) (q (q (w 0x1c2c3c48435070e 0x11343c683bf08ba 0xb243cc80490202 0x15d2321c5170c86) (w 0x190c52547758d7a 0x11343c687750f2a 0x1e641648049086a 0x12144ac46438202)) (q (w 0x58c0ba872d0246 0x34406a8311023a 0x29ac20e841b08de 0x21fc32d866b0cee) (w 0x190c3cb83571152 0xdbc3c6870b077e 0x10d44dd844d08ba 0x1e243cc82c90092)))) (q (q (q (w 0x1d2c3c387910f26 0x15e457040498202 0x12162d880488593 0x12d2321c68b09d1) (w 0x72c18084bd14de 0x11641a38b1d08c2 0x1d2e08080490396 0x1cb443186371455)) (q (w 0x12f425a816b092a 0xd1c3ce874b0f1e 0x72c22c85a304de 0x29fa525c1010092) (w 0x1e3c25a849510c6 0x1164525855f0e96 0x1240e583470f3a 0x12143cb474b8202))) (q (q (w 0x218c36285c70a5e 0x11643a5859f0abe 0x1e7408080490396 0x12142408aea890b) (w 0x40402481cb08b2 0x2822024c0490b52 0xc9427b41018586 0xe6c1a08330890b)) (q (w 0x1e5426184e88e97 0x28261cd88bd061e 0x10c2525c569116d 0x273243ac32710ea) (w 0x128a2bec3030afa 0x21ca537c303063a 0x15842e54a7f8696 0x8be11782149517)))))) (q (q (q (q (q (w 0x15ba549c3791351 0xd0c1cd4ae194e6 0x2c2e1b4839e95d7 0x2c3e1eb80f1085d) (w 0x10ba589c3610735 0x247c1d04b1f87ae 0x59248fc325117a 0x39c1344b2180ba)) (q (w 0x2c961bc89c29647 0x11fa593c61d0425 0x13a2594c4330732 0x8444c1433b8676) (w 0x11fc1cc81689657 0x2cbe0ea8524965b 0xf7a598c07b0741 0x2ec54c4b3387e2))) (q (q (w 0x28ca59ac3250862 0xdb259bc0bf016e 0x29fc27b4b398b56 0x2cee33586ae94ff) (w 0xa36287828d0b49 0x13ba583c31f160d 0xefc20e4b3d835e 0x2d060968160967f)) (q (w 0x2625a1c3bf0835 0x158442b437b86f6 0x3ac1a08b30968b 0x2c7446684bd1556) (w 0x1e243c980490f16 0x158446b4b3182fe 0x2d263628af4968f 0x10825a5c0ed02c5)))) (q (q (q (w 0x2d0a488c4691222 0xe8418786bd8d7a 0xe6c1b084ce969b 0x1b9a5a7c30110e6) (w 0x2d143cd4b319662 0x1243c5844d064a 0x1af43c64b45886a 0x129436e830f168a)) (q (w 0x233425e84bb086a 0x1e4c024878b163a 0x2cc43ce878f0f12 0x215c1928b4e8d7b) (w 0x1243c58b1d119a 0x15843cd87890f26 0x1e4c22689b30f36 0x10d43ce85430f12))) (q (q (w 0x1b9c03d8b4c8dbb 0x233421a86dd0f1a 0x1e4c024878b163a 0x271236ec78f0f12) (w 0x2a84504879b0a02 0x268447385b90f2e 0x2b0436b86db0f0a 0x1cb43ce878f0912)) (q (w 0x2cc425283790a86 0x2c7446686dd096a 0x1243c587890f26 0x4942f882a490af) (w 0x14b43c281d314be 0x1e6c4e284f10b72 0xdfc2a18ab50d3e 0xde418083310736))))) (q (q (q (q (w 0x233436e84b5094a 0x1e2c3c48793163a 0x1af41df892d0092 0x1cb43ce878f0912) (w 0xcc659888570f1a 0x3ac1a084750735 0x1e2c58e88cd0922 0xcc43c487930092)) (q (w 0x1e2c58e88cd0d9a 0xdfe3c487930092 0x2cc439685b7152d 0x2c7446684b50902) (w 0x1243c587890f26 0xcc63ce833106fe 0x12d41a085b11371 0x1e2c58e88cd094a))) (q (q (w 0x2cc43c487930092 0xcc43cc81cb0602 0xcc619887990b66 0x1b321bfc43f0f35) (w 0x2c7446683311182 0x1243c587890f26 0x16ac19844f188b2 0x5e418d845e8a5b)) (q (w 0x12ec075836f0f36 0x2c7446683311182 0x1243c587890f26 0xd044dc431b89e2) (w 0x2334296831b0602 0x1e4c024878b163a 0x192a18dc7990f12 0x95411a82130c3e)))) (q (q (q (w 0x152c2a884ef07d6 0x28c261812506aa 0x10843ca846b08d2 0x19dc4d082951686) (w 0x1b5c187831f0cd6 0x14b43cb89b910fe 0x1e44537878d077e 0x126c240878f0f0e)) (q (w 0x1cb43cc88c10666 0x233418d84b5093e 0x1e2c3c48793163a 0xcc2024c3310092) (w 0xcc42d680490b52 0x28e1ff830c8093 0xa9218dc65b0d31 0xeac4dd43318be6))) (q (q (w 0x13c62d989c486ab 0x14b62d083fb0b05 0x17b230fc0e702cd 0x49423545ed8ac2) (w 0xcc05d818c8d3f 0x1b3602f82028d7b 0x10c236ec12d0ea1 0x1e43744791889e)) (q (w 0x282613f87b490af 0x2b8a52fc2c30b99 0x4bc36e4a978a12 0x2ad60bd86e88dbb) (w 0xb8a560c1770dd1 0x172a598c27d058a 0x2d1616282e30472 0x2d3624e84990619))))))) (q (q (q (q (q (q (w 0x9ec1714b4f896a 0x4c3a8427b8576 0x2d4600687ad002e 0x80a03ac0750409) (w 0x20c1d14b538a56 0x2d5e0f3820296ab 0x244e5a183bf1225 0x5924d2c3f91349)) (q (w 0x2d6e0988b5982ea 0x5a25aec08b0741 0xfc4552485790ae 0xdde1bb836c954b) (w 0x15d25afc0330409 0x1d423adc3130eb6 0x2d425b0c13b026e 0x4d40a84b518f5a))) (q (q (w 0x21a42764b638192 0x21a613f85030b2a 0x1a25b2c1cd038d 0x2d9e0a7815103ee) (w 0x167a100c1ab0401 0x29144e64b0d961a 0x253c2a04a45938a 0x105e20b854a929f)) (q (w 0x2da621586bd0861 0x13fc28081ab10c9 0xb4102486589ee 0x175c13a898296d7) (w 0x260a5b6c2bd1307 0x2ccc21849838412 0x2dbe19389b51667 0x7ba5b8c0b90321)))) (q (q (q (w 0x81410181c7033a 0x5a25b9c20300b6 0xddc1d049af935e 0x10c25bac9d506ef) (w 0x2754582c3a1160a 0xb8a4dac327136a 0x236e15e827511b6 0xcba484c0ef1211)) (q (w 0x10cc2178b778682 0x7f25bdc3d516f3 0x6ec1024b7d83c6 0x2e060de826a96ff) (w 0x2e0e0c7818d040d 0x2e1617782f113a9 0x26d604580f51369 0x17c0e3832513a9))) (q (q (w 0x22c10282030392 0x2e26366839e970f 0x13dc27f81cd0385 0x2e2e07781628387) (w 0x2e3638b80ef0e11 0x70a5c7c32509fd 0x8ac1344b91864a 0x2bf40e2819f0392)) (q (w 0x2e5659984329727 0x153a5cbc4c30a95 0x24f441a4b998422 0x2e764ad854e9737) (w 0x20a25cfc21104ad 0x2e8626d84dd090a 0xc944d18b051465 0xfc42118878960b))))) (q (q (q (q (w 0x2e961b1839e9747 0x2e9e1a583430861 0x2dda5d4c5d31635 0x2dde219842f0062) (w 0x2eae5c9802f15f9 0x13fa547c435151d 0x10ba5d6c02f0062 0x22725d7c3cd07f2)) (q (w 0x3ea5d8c0f301da 0x5a25d9c0090022 0x8442084bb59762 0x99c0798b708823) (w 0x1aec2e44bb784d6 0x82c16082a09773 0x52c04c42c185b2 0xebc03d81610976))) (q (q (w 0x2eee293836c8297 0x250a5dec0b102c5 0x15844124943810e 0xd5425d4bbf9042) (w 0x8445b64bc18972 0x2f0e1a1891a96db 0x2f161cf83631375 0x129c4fa83af0de9)) (q (w 0x28d401a8766978f 0x59405b8bc70742 0x231c25388c502ce 0x129425a48c593ea) (w 0x5ec37a48c788b2 0x51a462c4a7118a 0x1532062c11f018a 0x217c0244bc78986)))) (q (q (q (w 0x2f2e09881629793 0x2f365d681bf0409 0x262615f89890c05 0x185e0eb85e50c2d) (w 0x20c4009800d0cf5 0x4c0068754979f 0xb643aa4bd18f8a 0x394042816685b3)) (q (w 0xb6616c875097a7 0xe325eac13911d5 0x6340ff476b8ed6 0x6a4009800d031e) (w 0x7fc02a8ac297af 0x5c5e84ac38406 0xadc2da822897a3 0x2f5e00b8bd68453))) (q (q (w 0x2f6623983f307bd 0x14bc2818bb90b21 0x38409b81689773 0xbc04581c497b7) (w 0xcb6557832c97bb 0x2b525efc1c903fd 0x21b433a4be182ee 0x2f9605e826c97c7)) (q (w 0x58c5f3c1770dd5 0x1e43754be985aa 0x9b41108be897d7 0x1bf42b08bb897d3) (w 0x1c0c37f87010df6 0x5dc0fd82b70572 0x16e42da816302d2 0x2f9c0af41778b5e)))))) (q (q (q (q (q (w 0x6f40bb8beb05aa 0x9bc5f4825f1576 0x5a20bbc28905aa 0x1e400d4abb810a) (w 0x5a45dcc08500fe 0x28ec4b04be782ee 0x5de5f381770dce 0x2f9c0bb8a2502bd)) (q (w 0x5dc560816282ef 0x22940b2417785ae 0x39c07280e10206 0x7f20bbc2d702ee) (w 0x2f8437449618392 0xb543cf8b6101ca 0x1baa560c17705ae 0x5e40b34be7826e))) (q (q (w 0x80c03c8be697d3 0x1e400d82d502ee 0x2f9e101808500fe 0x1b9a5f6ca8d16ed) (w 0x4ec09b874d17c2 0x39c0bb8be7110e 0x1f1400b4be79582 0x2145f44bef826e)) (q (w 0x2fbc0c7872b01ce 0x2fbe02d82d50352 0x2b045f8c0e717d1 0x2fbc0ed8a5d17e7) (w 0x2b04140828517ce 0x2141024a5d82ee 0x221c5fbc1bb17eb 0x29765608a5d17f3)))) (q (q (q (w 0xb544438beb17e5 0x4dc0ed874c97e7 0xa045f78a5d17e6 0x2f9c02d8ac1050a) (w 0xf4c0a0417782ee 0x297622682968503 0x68c07b826d0392 0xa0c43487cc9583)) (q (w 0x6f456080170f8e 0xb5444387c50e1e 0x9b40e481ab02ee 0xc3c2178435017a) (w 0x3dc47980bf0866 0x2f9e0de808c9583 0x28cc5ee4bef96ee 0x4447e8ac297bb))) (q (q (w 0x2b0407b888700b6 0x167c2e789c49583 0xcbc5788ba7096a 0x2fce14b8a5d0862) (w 0xb545608beb0c31 0xe2a560cbf9110e 0xd5c1c64bf986ae 0x2ff60968b8a97f7)) (q (w 0x127425d838102a9 0x2b06560888497ff 0x23fa5c5c1371715 0x2b0407a80f7126e) (w 0xdc5994c019772 0x16d41038c03934e 0x23fc15a8169027e 0x2ee460081690276))))) (q (q (q (q (w 0xabc0fe48ff9582 0x23fc47981bb04da 0x2ee460081690276 0x90c5f948ff9582) (w 0xadc1e683d707aa 0x7240de81fb17de 0x44005822104da 0x266e4cd842e97e7)) (q (w 0x2fcc600c2d70dd1 0x5a404580790df2 0x5dc47f813701de 0x3d455d48ff9582) (w 0x301607b88f297e7 0x240609b88f31201 0x2292603c1bb04d9 0x1212452c08505ae))) (q (q (w 0xc32604cb350b3a 0x5ec0464c0b879a 0x7140b48c099812 0x2c00881371716) (w 0x23f42da85b9099e 0x167a606c1c9052e 0xfd41f8843109e6 0x29742174c0f87be)) (q (w 0x5a401781c5181e 0xa5c2da85bb055a 0x300c47942ad8392 0xab415b813b181f) (w 0x97c07b8177181a 0x16d42dd88ff10be 0x4dc60742ad9582 0xab412182b70276)))) (q (q (q (w 0x3dc56085bb0b6a 0xab647f885f04be 0x3dc037807311e5 0x13e2607c6e7181b) (w 0x10bc5bb8a5d039e 0xfc41f988dc94bb 0xf7c46ec303060e 0x2fb252ec08114ba)) (q (w 0x23cc04380311666 0x16e42dd84cf14ba 0x9b411d89ef11fa 0x3dc1568a89181a) (w 0x23fc42f8ac102ee 0x2974159861894bb 0x217c07b826d1582 0x23ca156c2ad11fe))) (q (q (w 0x9b252ec0570062 0x4ec15788f3134e 0x3dc2198a5d0c32 0x2f740b98bee94bb) (w 0x2a244cd81690392 0x4409b8b8b0442 0x266e07b8a5d0016 0x7b40d18c09052d)) (q (w 0x5a40e485b9099e 0x88454483d707da 0x2c00881371716 0xab44cd80f711fa) (w 0x5dc56088ff10be 0xfb6158826c83db 0x5a402b88f3005e 0x23fc42f82ad01ee)))))))) (q (q (q (q (q (q (q (w 0xab415a81ed1582 0xc40b441ed9582 0x2ae41c842ad8862 0x264c40148ff8bae) (w 0x29762b086fe9337 0x16d45ca4ab98e06 0x12e44f884a49583 0xadc05c822896ef)) (q (w 0x2f7626187ae972b 0x1a215ac2b5040d 0x22940b24bed870a 0xb5c3974c0990be) (w 0x2d845af81669823 0x10d425e4c1390be 0x229416b8c12982b 0x1ea2452cc0910be))) (q (q (w 0xb5c3db4c0985ae 0x229409b81649827 0xc0418184a4914b 0x306603c8c00982f) (w 0x27f2452c85f114a 0x10d425c4c1b982e 0xe9460a4c1d8902 0xec41d9830c982b)) (q (w 0x2d7e0168b5e983f 0x150411b83730671 0x7ba19cc5c90b8e 0x2f7c02bc20500ae) (w 0xe2a1b9c1c9033a 0x11b22a0c41b0cae 0x105c27445c786ae 0x128c005832e882f)))) (q (q (q (w 0x14bc1e7465787be 0x30861a58514879f 0x13e22cec59d039e 0x1f41cf450f8a1e) (w 0xb3c2ea4c23875e 0x21b42ec42cf8942 0xefc48844a18986 0x309e0bb8116984b)) (q (w 0x30a63e6843f0e1d 0x30ae3da843f0e19 0x30b604580790769 0x1a6a617c3470a29) (w 0xe2618c709087e 0xe604280f30376 0x2f960768be51695 0x27c425c83470145))) (q (q (w 0xc1c1da40a3897a 0x271425a8c338606 0x4f40c649c5961a 0xd5c4234c358272) (w 0x9061208266986f 0x11fa61cc8f31139 0xd0c5304c3b86ce 0x1a1c2754c3d8856)) (q (w 0x99c05c822a8d0f 0x14dc2ea4c3f84d6 0xfa29bc307092e 0x20c5c44c418692) (w 0x2cfc59d85509713 0x3bc5c14b3b877e 0x4ec09b8c389887 0x2152622c0f70c32))))) (q (q (q (q (w 0x24fa623c30106da 0x1fc49b493f81da 0x130c5f1846e9893 0x1faa5f1c5d706ae) (w 0xc4c5f18c4b8b72 0x6f43f7864d077e 0x2e143e98b610b6a 0x24040c6889d05ae)) (q (w 0x47409d88f5026e 0x2d860b489018356 0x31360c68b850ebd 0x12f2627c2d70f4d) (w 0x112c4d24c519366 0x12ac4f587a718a7 0x31563d687a3070e 0x315e07080e50ea1))) (q (q (w 0x2312267c2f5099d 0xbcc35e48c5880e 0x10962128aa48d7b 0x2f62552c3ff1751) (w 0x3dc5d84ba9817e 0x2a4e1788a929763 0x315a592c2f31649 0xb2c5b14bd981ce)) (q (w 0x15ee00b857a96c7 0x2f8259fc4a7167d 0x3e46034be181ca 0x1d66254875898af) (w 0x15d2578c34515e1 0xb5413d45758952 0x2ed630c8bb484f7 0xf1a0a5c1730295)))) (q (q (q (w 0xc2c2be43c785d6 0x2bfe0058afe8afb 0x2e1a3bac4a90ee9 0x61c30b4b878012) (w 0x2db60b68b6c8c2f 0x28a5d1c2f31745 0x69416740a389ba 0x1a5e2548696859f)) (q (w 0x18ca535c4ab14d5 0x135c57146338602 0x2446253891095c7 0x2bca54bc4d5152d) (w 0xb544c44af389ae 0x141e26a85069313 0x2fba2a0c4ab0a81 0x6a42bd4bef805e))) (q (q (w 0x2d0e2538b428af7 0x2b02228c45114dd 0x16b42784ac18b76 0x22a625488a889e3) (w 0x1d6a489c4a71225 0x22c5ba475b8956 0x30962538c2496eb 0x2f42569c4ab15a5)) (q (w 0xb44834bd18f8a 0x31660dd8afc920f 0x1f3a1b2c3651845 0xcc0b34c5b929a) (w 0x317e036897298bb 0x2ac2630c4c309d5 0x13cc5b24ab18012 0x7d40f74b65806e)))))) (q (q (q (q (q (w 0x1d6a0fac1ff145e 0xc4c420475b86ae 0xcbc2184c63900e 0x319e473894498cb) (w 0x9b2634c12d1695 0x246a635c0ed044a 0x1772636cb75188e 0x16c5614c6f80be)) (q (w 0x31ce29484ce98e3 0x31d627c8aaf0a29 0x198a63bc05b03f9 0x2132331c5d70626) (w 0x2d2a63cc8410a06 0x59263dc0ed15da 0x16c0af4c7d825e 0x58a63fc07f0406))) (q (q (w 0x18340d74c8181ce 0x142e347850a9907 0x632347c4cf09ed 0x2e0a642cbb70376) (w 0x1682643c0ed01e6 0x1e44444c898496 0x322e5b882669113 0x323641e85031091)) (q (w 0x1a6a647c0171705 0x20d40068013002e 0xcb619684fe9923 0x1772576c0ed15d9) (w 0x23f2649c00906d2 0x3256007889d1762 0x9a264bc3570a49 0x157c2ae4c9983da)))) (q (q (q (w 0xd3e1a780409937 0x26ca64ec3bf0a95 0x1a1c2e44c9f893a 0x20e2343c52f0986) (w 0x328641a88310ac2 0x1a6c4598561179d 0x32840068013002e 0x4c00b8192979f)) (q (w 0x31d2651c4db001a 0x8642bd4ca5837a 0x329e00b818c8af7 0x32a63a284891041) (w 0x1ecc655c5610f69 0x30ae61587a6995b 0x2baa657c3ff1489 0xe6a575c513068e))) (q (q (w 0x16423a5c74b05de 0xf4c52c4cb18a06 0x32d616389449967 0x80a540ca810b45) (w 0x9aa65bc1e300e2 0xcc1344cb9806a 0x9a265dc2230ac6 0x15ee01981b70af6)) (q (w 0x9aa65ec43f167d 0x160a65fc02f005a 0x28ba2c1c2230432 0x140c3434cc1837a) (w 0x17fc64146878ac2 0x331607882689987 0x163a364c6c91515 0x331e5718a970876))))) (q (q (q (q (w 0x962664c0f71701 0x1643844ccb8422 0x2ec1cd83a110ea 0x328a666c4310856) (w 0xe42651c283050e 0x1c2a667c87f0cb6 0x283c2258a93135a 0x283e256871d13da)) (q (w 0x12ac38a8b5d0e15 0x5ec36f4cd18e2e 0xd046684cd3897a 0x1c74247830d19a6) (w 0x3332668c4910e26 0xc34668831d1366 0x1244389871d091e 0x33345078cd2999b))) (q (q (w 0x283c1d786de941f 0xb1c4b3894a941f 0x123c60f86de999b 0x283c4f687130e3a) (w 0x334e03786de99a3 0xc8c214870902d2 0x1c74248848f061a 0x27b41ea84730e26)) (q (w 0x283c38a84ab0e2e 0x33360b58ccc99ab 0x3d45c68a130dbd 0x26cc2398cd50862) (w 0x1c4c38e89ed0922 0x283c38a84ab0e2e 0x9bc0b5894c88e7 0x167c2d284bd0abe)))) (q (q (q (w 0x15842d9872299ab 0x1c942eb84bd199a 0xd0c07b870d19aa 0x3344239842b085e) (w 0x1c1418689b30e4e 0x123c24884930e2e 0x1c544f684ab092a 0x1c4c38e85d7141e)) (q (w 0x3d45c644738902 0x3cc3844a0f880e 0x5c3844b8d81da 0x1c74006871d0026) (w 0x4c00686b4999b 0x63a668c82d002e 0x1d7a66ac017001a 0x1ff400b8013001a))) (q (q (w 0x336610d826699af 0x1efa66dc8870091 0x1f2c3e387c10eb6 0x130c40e475b8f92) (w 0x6ac0e981fe99bb 0x3c4e18a5899bf 0x5c006801a9387 0x14c0344ce18026)) (q (w 0x2e7a671c15502a2 0x7bc1014b9f85aa 0x1e92672c009005e 0x19325fdc7b117f6) (w 0x20a40098017001a 0xcfc1a2884e99cf 0x33ae16a85d899d3 0x1612526c2d51499))))))) (q (q (q (q (q (q (w 0xefc5cc43fb87f6 0x33b605185a49733 0x5e4677c45d0b46 0xd24048803e99e3) (w 0x58c05881150123 0x167a679c0e102ce 0x20ea67ac4e109ba 0xe3c1c6831306ae)) (q (w 0x33e6189838e99ef 0x26fa44ac1791129 0x18a444549bf8346 0x594097889c9117) (w 0x120421a84b699f7 0x8e611c8ae0896f 0x29f267ec543187d 0x1e45ad4a7d837e))) (q (q (w 0x340601181b099ff 0x118e23183e51319 0x5924c6c1df1945 0x2bbc2e44ca380f2) (w 0xa6c29d852095df 0x340e4c285208537 0x79c682c0830405 0x34265d6832c9a0f)) (q (w 0x27a2685c0890409 0xd9c35e4d0d825e 0x343e1b3839e8d7b 0x2272591c1771645) (w 0xd2c2894d11810a 0x11742d14d138b46 0x143e0da850e9a2b 0x345e2978d0319d5)))) (q (q (q (w 0x1542198c3310c05 0xebc25e4d19878a 0x12e424c8c1e9a37 0x2aac5188d1d897a) (w 0x34861d786f29a3f 0xb8c633cc670c71 0x4745ac8a0a9a47 0x349e08e89029a4b)) (q (w 0x2272694c0790de5 0x2f4c38b4d2b80b6 0x2d060708b409a5b 0x2dc1018b5f1a55) (w 0x34a4695c16702ca 0x1ce2698c16b1a5f 0x3440b381751422 0x74c10381ab04b6))) (q (q (w 0x20244318d2512d2 0x18e447386370c42 0x25a615f82d505c6 0x146e2e6851b08d9) (w 0x25a63d38d2912d1 0x238c13a8cf10e2d 0x1f5c4b48d2584de 0x16c440885b30f4e)) (q (w 0xa824b4c7bf1a62 0x18843158b9f19be 0xafc16a82e30c6e 0x1f5c69288130422) (w 0x34b444e4d258f4e 0x81c665805b04ea 0x241431781ab0c4a 0x34408e80b70546))))) (q (q (q (q (w 0x5ac694816702ca 0x25a440982111a4a 0x1efc3d382d5057e 0x18ce1d586328c5f) (w 0x205a4b4cc1f0979 0x12d2692c62f0b52 0xf9c2b94d2d919a 0x34ce30585e08ae7)) (q (w 0x204a69ac06d0405 0x1e9c3df82111a4a 0x21c62af88709a6f 0x58c0b280e1113d) (w 0x17842ed801d113f 0x4a409382e304e2 0x180c526863f023a 0x5c42d688091196))) (q (q (w 0xb543b0880b0faa 0x18bc40b87a70f7e 0x34453847619a6e 0x34944098ccb0546) (w 0xb8c31b86210c56 0x34dc3b0871704ea 0x1d863d387bf05aa 0x232e5a08bd319f5)) (q (w 0x232a538c0d102bd 0x1d82465c6f300f2 0x5c446547619a62 0x2d060b986f29197) (w 0x4b46884cfb9a5e 0x542688c16302ce 0x2274688812d015e 0x2d04695808500fe)))) (q (q (q (w 0x5523b0c7610572 0xb544c3415587fa 0x12ec22b8c1e930f 0x16b45054b418972) (w 0x34460bd86f29417 0x34944098a0b130d 0x9d417186370c56 0x1e9c16a89630e2e)) (q (w 0x1ce415e862f102e 0x23224b1c7bf0ec2 0x227c08e8a4d11aa 0x227e3eb880d17a6) (w 0x282c13a89571499 0x204c108889f0e2e 0x205c3d389631a4a 0x1d8439c82bd0c5e))) (q (q (w 0x2d0438b489f8f7e 0x227c0b5816d0de6 0x1d8439c87d7101a 0x22545d981408ec3) (w 0x22241d98165016e 0x2034460849302f6 0x1d8431788170fae 0x2932317c6f300f2)) (q (w 0x33ec31747618422 0x18dc31589868c5f 0x23266768d14913f 0x233446ac9bb0979) (w 0x258e5e08499093a 0x12ec25e849d1375 0x18be317878c9417 0x15ce2a685730aa1)))))) (q (q (q (q (q (w 0x181c26285650a99 0x230425c4ced8d02 0xa84054822e99f7 0x2dc2054c2d5054a) (w 0x2e041338a2f16be 0x130c2a8422f837a 0x2c542bf8d129a4b 0x29e60e78a78962b)) (q (w 0x16442ca83eb0ae1 0x344e35985728ae3 0x34c611e824304cd 0x34aa69bc2d510c5) (w 0x34ae379807902f6 0x1e324b1c17512c5 0x1e41014d2b9a56 0x6cc61f4d3983a6))) (q (q (w 0x285650a8c1e9a77 0x26ea69ec9bb0971 0x6045a04d3f8762 0x5ac697878c9683) (w 0x350613b82e29a5f 0x350e17382eb0841 0x1cda6a2c2030091 0x2241034d47858e)) (q (w 0x259c504870c8113 0x6a40098cd49413 0x1c0413b86e899ab 0x352e0c682669a93) (w 0xbac3ec88a90fd1 0x1fec09287369a9b 0x30fe0dc8c3e9a9f 0x13da6a8c0cd022d)))) (q (q (q (w 0x352a6a9c2f505de 0xaf43704d4b8322 0x177c2fb812a9aab 0x17de1ab87428bbf) (w 0x355e1fc84010229 0x20026acc31309dd 0x214c0a74d5b8a5e 0x1cdc1658cd69abb)) (q (w 0x25c64b887a49abf 0x2d465a882771921 0x4c00680170cfd 0x28ee0978a3a9ac3) (w 0x358e10883bf0aa1 0x188a6b2c1290bc9 0x3592311c3130986 0x14bc3544127824e))) (q (q (w 0x1f1c65887cc8d53 0x4c00687669acb 0x33826b3c81b002e 0x356c4034ce18df2) (w 0x201c6ad85cc9ad3 0x10cc01b8b789ad7 0x29fc2184d6d84d6 0x3c407c81929adf)) (q (w 0xc945d08d6e9ae3 0x2bdc35e88bc9adf 0x29fc4398c2f1532 0x138c1928ba1090a) (w 0x138c6b746bd98ea 0x30fe0cf8c3e985f 0x128a6b7c4dd09ed 0x35ce1928a9907ea))))) (q (q (q (q (w 0x329a6bac3250861 0x329e00981a9001a 0x21e24a8c86312a1 0x268e19289a305e2) (w 0x35de01a8427132d 0x1b526bcc503079d 0x1cfc6b04d7b8a5e 0x1bc09e81649ac3)) (q (w 0x2c860378b209afb 0x59a6bfc0f315a9 0x13ea606cc0d01ee 0x2cdc47944fb8ab6) (w 0x2d2a2adc055011a 0xd240204b378272 0x2542020c0950132 0x1a6c3aa850305aa))) (q (q (w 0x156c0b34d818c9a 0x5a22adc0f702c6 0x7441a74d838102 0xa6014809083a3) (w 0x283a048c0f71931 0x39c5c6434f81d2 0xa8e16a82a2941f 0xa82152c2d50549)) (q (w 0xb543b842a185aa 0x13c667a84f08ee3 0x31125c6c0151929 0x12ac67c4c45880e) (w 0x2fe62548bf8992b 0x18ca64cc1731a19 0xc1458b463385fa 0x142e26a850a962f)))) (q (q (q (w 0x33ca58cc1871631 0xbac2314cf38016 0x5f60be8d1e88c7 0x33da153c2d5054d) (w 0xb541984cf7894e 0x40616a81008663 0x2e32667c4a9199d 0xb546654b8d8032)) (q (w 0x171e25485c69997 0x2cea58bc345162d 0x3b40c744a7894e 0x300c6224b3b81e6) (w 0x300e07b8159027e 0x2cce48380311665 0x15463d8cbf11e5 0x33e607b816302ce))) (q (q (w 0x1466338895b0a31 0x129a686c4930969 0x2a5422f4d1f8986 0x36164f983b5097a) (w 0x1d223dfcc290f7d 0x12243984c29824a 0x16423f4d878f82 0x31e26c4c13d02ca)) (q (w 0x12e26c5c9511442 0x20720aac49902aa 0x107c59f8d8d8626 0x350e6a187d49b1f) (w 0x1a9625e89990d49 0x2c9a4ccc2210321 0x362c6464007800e 0x10fc38f4b2792a2)))))))))) (q (q (q (q (q (w 0xce42c84d8b901e 0x6f4498822e9b23 0x324e0418c929b27 0x310625e8c410235) (w 0x32140dd807f1889 0x2440f6822104d6 0x36562038b8d01ee 0x2f3c2c8850319cd)) (q (w 0x2a6c1f78a4a9b2f 0x292e1618a5f0b92 0x80a6ccc2090ab9 0x33a425e41df83be) (w 0x34ea6cdc44b1836 0x2b8c19c4d3b833e 0x30bc0e686bc8673 0x278235ec485171e))) (q (q (w 0xec447e8c1f1366 0x2c140890693c3 0xfec2ae428180aa 0x2c3c112843309ea) (w 0xa0461c83d717ca 0x3dc0b1816700aa 0x13ec1364281880e 0x2b240e0832b0b3a)) (q (w 0x4bc0b38c39120e 0x3dc67c8c6902c6 0xa0667c8281080e 0x7fa27dc1bb1869) (w 0x884662405780ae 0x2b8e0f68cf8920f 0x3312617cc3502c9 0x1c45ab4c35844a)))) (q (q (q (w 0x23be07888ee9b3b 0x2a226cfc27f0e11 0x27644f74da181da 0x3c44ed4da38446) (w 0x1e451c4da58442 0x9b40608afc9473 0x27664ec8a889b4f 0x19fa6d4cb851705)) (q (w 0x23ca6d5c1370262 0x1c126d6c1391762 0x15c26d7c12f01ce 0x54561457194e6) (w 0x1c02539c05b0022 0x1fc30c4db180f2 0x36d607689029b67 0xfee2ae85a907f5))) (q (q (w 0x36de09b813b0d35 0x200a6dcc1711901 0xfc46324dbb8626 0x1542632c3df0606) (w 0x21b26dec1890316 0x8844ec486d8356 0x34961df8d2493b3 0x2cfc20f8dbb1079)) (q (w 0x31966328b789b77 0x321a6dfc27f1391 0x30453b4dc182b6 0x23e4481836a94ef) (w 0x17402a85dc86d7 0x101c09e8dac9b87 0xfee1fd8cc49b5b 0x18c41718a550545))))) (q (q (q (w 0x2dac57e46318c7a 0x18f600585b30b76 0x2dae0b381750281 0x13fa584c44d1611) (w 0xca41d183ab1776 0x244fa80871286 0x2bfa5ddcb090382 0x2eee5dd85bb0b66)) (q (w 0x1b9c31ec1bb0c79 0x3716079897702f6 0x281c6e3c17b1afd 0x10ba6e2cdc51b93) (w 0x371407c844d08f6 0xdde1bb83a29b97 0xacc1368dcd806e 0x23146954dcf8b72))) (q (q (w 0x59a6e9cdcb1ba3 0x245b54dd582ea 0xfd45324b6b8016 0xc8c5b589ef07be) (w 0x10c467a80370062 0x374c07c844d085e 0x2eee0058bbb1b96 0x29126e5c35f1375)) (w 0x33d41e483230b5a 0x2c242178cb30862 0xc8e6e280f9089a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80274013634694),(16,6775131975356348764950071230414920),(20,114910240563337),(21,109962371203209),(28,891813343278465159),(32,50780788066544879878111366),(36,11677712446),(43,1053944579131539622),(58,96218408689799),(59,13892706439),(68,932341341542989959),(72,118209782366271),(81,1103510016307511456),(84,777460802746696892727100358698),(86,916177787583101432530488442964),(98,703177750965524787600633831443),(117,13691846830),(128,7708172398800109287982643586490397),(147,122407096840672632358789126),(165,113809990795409),(169,544757697290793403921059741836),(170,959370085461631116),(187,12416393279),(190,1026927378205712529),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,220458792681506),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,107214464712872),(215,161631833481222),(216,161635054706694),(225,8523413684433464967302),(226,1035923583082487942),(227,1035927981128999046),(229,16309092526),(232,128103306305670),(235,163831125205002),(236,163834346430474),(239,129204361732238),(245,1053944579064430763),(246,14429921343),(247,1053944578930204810),(248,1053944579064422538),(249,103915594293390),(250,1067481767030939814),(256,96218677100583),(265,11289668611578937106450),(266,4206308038458818846738),(267,34458075469069042502090770),(275,837771247731761298),(276,56826413423925238221193362),(277,1089973376486105234),(279,1040438178900009135),(284,36272091640017462015500322),(288,1103483076057931942),(317,1441184319908610073),(320,623996742166805835104738795680),(326,1121523315305160857),(329,136351858475160),(330,3449203),(333,109411734751287555192741939),(334,3911160132179350274058),(336,1414163272303001642),(337,1414163272303001626),(338,1414163272302936090),(339,423370803921633306),(342,972895727348007047),(346,842269348727054478),(352,11585118260682304167978),(356,1121529912375042229),(359,76473561164692741804105885),(364,6863008530825745580095),(380,14794739153262386675778),(396,12027664488512367419398),(397,2974031),(401,1121516716020523103),(406,8523413693231168536710),(407,1035941177416278150),(408,423371354281426970),(412,34714767393885933318021884050347961804440849514530),(413,13208332681419164295238),(423,118207634554904),(426,9187505488733436240066),(430,12175256455500821782538),(434,1058466322848276625),(437,8633995072432229269654),(438,1053962173263995018),(441,1053944579802652841),(443,8634058125027579117706),(445,7674768884197953249422),(447,1116988371072901145),(449,21542715454),(462,1695939),(482,12470404365078758055954),(483,282280555275775397087943393298),(487,4612167960768430080062),(492,1089990970954121427),(493,981902380739747986),(494,1089988771796639890),(495,1089990970819895442),(496,1089990970954113170),(502,842273747109200022),(509,5030639288877022623496438497558675),(520,309521584070567438007828676663),(523,35063091988392191936053318),(530,119861331779735),(548,9187505488733838868674),(552,9187568539678377894089),(553,7933005263191407755400),(561,247616723276773655335487995922),(569,121506236194840),(578,1044962122311327951),(592,34760565381074805980643366),(593,8929206035155875692742),(595,34760233285634986286137366),(603,114359947468889),(607,136903627743435),(610,194620672491619),(611,194621209362531),(613,1135043461982863572),(614,16242229475),(615,16242262243),(632,1121523865262686420),(637,8080547703229552844955),(638,127007620407462),(643,299613227610234533880162320418),(645,4427691511731091570722),(647,1121523315976298665),(649,128108541313192),(650,136355079848104),(652,8458074324795659913752771180585042),(653,63145347823023719496319548222385512474),(662,76171514204269013099806900),(667,9335151508263267696812),(672,26599578134329822517215302),(685,69823399006950930005491846),(689,1094477526137757862),(695,13724918087124272185396),(696,7626493056676983223133020365422626),(697,921139219441970303187357696050),(698,103367400792108542938767439),(701,68915671629080378624761991),(702,1139547610359202005),(705,9298262511619103187123),(706,1135043461982617785),(707,7896026202252887867535),(718,15638143161),(723,1121530463204606105),(739,12765628834750780792858),(748,28454928446),(749,14351864145614343323654),(750,8486466158039661658246),(751,163425615864559321056148537350),(752,213311967100962),(753,963869287847886934),(754,14942159955973048975366),(755,15089733908562725388294),(756,224856839192610),(757,299616551602737061711449571350),(758,37783396492987540009615416),(759,3481969),(760,2842939),(761,3547451),(762,309517654286876930768894509116),(763,8633778838071021232156),(764,3350811),(765,3547421),(766,3318049),(767,216060746170402),(768,118761685827719),(769,28991799358),(770,3187043),(771,222108060123170),(772,96218006110347),(773,3186983),(775,3285287),(776,10537353366),(777,3186987),(779,2435231450148756340742),(780,118209782169742),(781,3219763),(783,100616052613262),(784,3383607),(785,284758551601733291994249576486),(786,3449143),(788,3547447),(789,3383611),(790,3416379),(791,117660227911766),(792,1059731987518835362877464117274),(793,1035948325181448397),(794,80273610948675),(798,120408805597319),(799,3547457),(800,3187015),(801,1914087023150121030),(802,14647165200672710262850),(803,14942313105852063088706),(804,80273610948709),(805,15052993570294320398402),(806,1035908187906162790),(809,100616992120970),(811,4908912642396202648349303235002568),(812,3481935),(813,3514703),(814,3187027),(817,299612622593935916802236678166),(819,3449175),(821,3514711),(823,2842945),(824,3416411),(827,3514715),(829,1089951383434608754),(830,133602676686911),(831,702641815480746012),(834,3383655),(835,37783396492995787353456678),(836,1896081970489475142),(837,3481959),(839,1089999768255258822),(840,3383659),(841,3416427),(843,32342381650910976496230442),(845,1116972981198831736),(847,104575551798932480008347677),(848,1693419988130267197),(849,37783396492995787353686090),(850,7674602227371703672972),(851,1117021357562339383),(852,4612208494815015043152),(853,3383667),(858,1053922586415644778),(861,3121529),(862,9150675058678522634447),(864,125903880405126),(865,15705358563),(867,4612167955270737575996),(868,37783396492988639789695036),(870,111612175433867),(872,1657393389530579024),(873,1612355193965133894),(874,4612208495364099768382),(875,28186492990),(876,64685206127272410331078795),(877,27918057534),(878,819741454247182390),(882,122408203798455938494070850),(900,684627416971264024),(917,98967724851368),(933,8486479672687237652682),(934,95667310641286),(936,819735405792378934),(938,837749804301860922),(940,100949254004974105169363023),(941,40213893525859272070707472436092682254),(943,927821796849270862),(944,4243174508307478405146),(945,14315123807345938333762),(947,981864992377716826),(949,12802463769505168965646),(950,37783396497499936804028478),(952,11585118278274758623261),(954,34760417753075723381891134),(956,16979968063),(958,16308879423),(960,1135006073687965820),(968,118210788794518),(991,9150548933144977547322),(1063,1094495120471548102),(1064,196819561537571),(1065,1026942225639678146),(1066,113813011112078),(1067,819751349784854582),(1068,3449209),(1069,3088705),(1070,36574286174413574424428624),(1071,12215238719),(1072,1693419988130259032),(1073,27716730942),(1074,4685796227187585439156907138277398),(1075,4464634535077439062072),(1076,4464575984982540206105),(1077,4464634540025912688710),(1078,1914121657766395974),(1079,4464634540025644253246),(1080,1666466566462398514),(1081,9150625517433353994438),(1082,972895730972352647),(1083,1026940026280878283),(1084,68916778559838786648817806),(1085,28714165183877209697525786),(1086,1058448728514674830),(1087,28723363902),(1088,13892968618),(1089,13892968614),(1090,12483739711),(1091,12483674175),(1092,11745280145),(1093,1950125162796302374),(1094,13892731023),(1095,118211527385238),(1096,18740564079058764513411098),(1097,1044962122311065775),(1098,13960290457),(1099,14429659278),(1100,118208238665881),(1101,113811198836890),(1102,963850593868234838),(1103,11843327642267988451354),(1104,100065155334198),(1105,1134987380043858044),(1106,102816552321087),(1107,7932973744041195815046),(1108,3948017612972844769342),(1109,3121473),(1110,3383643),(1111,3121499),(1112,1135026967227105375),(1113,1134987379708313724),(1114,837755852756664378),(1115,30226244885683271100694562),(1116,8412710713539755106498),(1117,9335079440773222514848),(1118,1040449725382910154),(1119,9335079435824547496089),(1120,1139536064882999490),(1121,9335047884785880612942),(1122,14630510679),(1123,623997043475837962836552261788),(1124,9187451432891845968025),(1125,963866538062061654),(1126,1026937277300465858),(1127,981902378725531702),(1128,125908712865887),(1129,64080595611984007657504902),(1130,9187505483785298264224),(1131,36574286084318489246892064),(1132,2629943),(1133,153522398556539472355841482774),(1134,117112150016144),(1135,3088727),(1136,1117010361103884343),(1137,1117010367546572857),(1138,1040432131183337622),(1139,3416445),(1140,9187573042176412975271),(1141,87971266240659),(1142,102815075868819),(1143,986407080079843475),(1144,9597706318),(1145,7932924192900087103622),(1146,102814740168794),(1147,129205167055014),(1148,96217603424395),(1149,102816082477195),(1150,14430003350),(1151,227808473316528056540720521230),(1152,56523739179596072250032191),(1153,113811198787734),(1154,18136064257745605194104854),(1155,968376736571383955),(1156,120410952958099),(1157,9150283194377475915866),(1158,127005875363982),(1159,3383631),(1160,27808651550416138681237526),(1161,34760011924706101771681818),(1162,1139547611231748312),(1163,2941271),(1164,113813212225696),(1165,1035945575462789254),(1166,68916594074383651178070176),(1167,70730683825120790760251596),(1168,1040432130981970062),(1169,4464575988282283245624),(1170,8486484121853924925523),(1171,8929260079443331440723),(1172,138548934582331),(1173,1089973374874959933),(1174,138550143320125),(1175,1135035759427665981),(1176,15503745190),(1177,1612355193964904486),(1178,121508115734677),(1179,102816082411659),(1180,113812004266123),(1181,972895731307430035),(1182,16711983288),(1183,102816686727315),(1184,842274297670213779),(1185,127007553347719),(1186,1711436585058926652),(1187,118761685803158),(1188,1715905546915610656),(1189,37783211921947516931080224),(1190,37783211921947516662448157),(1191,203966655561808),(1192,4464580491881910616120),(1193,37783396497499936804012088),(1194,102816082665614),(1195,284754923200821343185275166746),(1196,2028448957264014187361744988487686),(1197,3416435),(1198,13651153631026661179442),(1199,69521315265629591570571398),(1200,833262149740863630),(1201,1121521665433944221),(1202,1562817797355700284),(1203,136349642858551),(1204,8412688191692320538769),(1205,6899906540717149864070),(1206,1711436585663029340),(1207,1630371791766306890),(1208,1117005969499996217),(1209,10335928343),(1210,3121467),(1211,113810192121991),(1212,113261442883662),(1213,1693419987257720888),(1214,136352528539703),(1215,13651108582383788974135),(1216,309521584107429387212148678681),(1217,54102935579374876742590486),(1218,3481963),(1219,11585073225236054728730),(1220,563001634427650090),(1221,118761685926041),(1222,75264303263144142135746731),(1223,13892960399),(1224,1695887),(1225,9298086821201158496334),(1226,8412701704691098599584),(1227,977398780709625990),(1228,7158178974346951868550),(1229,9298248997517256466510),(1230,8412683686994054316182),(1231,118211393167510),(1232,3449191),(1233,69823878775441777262977166),(1234,8412710713540291920066),(1235,118211594215559),(1236,8412710712439907877058),(1237,8412710711340798976150),(1238,114363102478511),(1239,96217334923403),(1240,9039931536143424225474),(1241,1026940026482163906),(1242,1026938926433427591),(1243,14765654173),(1244,8634058125577939419334),(1245,1121521666105114818),(1246,100616455241779),(1247,136351858401432),(1248,8412683683694915371158),(1249,68916926151810173283926151),(1250,623997044361371761363079774352),(1251,1026942225773822146),(1252,13872496542762007986201),(1253,136903694032953),(1254,9187577553475574890696),(1255,129204361674891),(1256,1914089222441615402),(1257,14027448515),(1258,113813011087535),(1259,1035929630799093894),(1260,69520134534379144305860742),(1261,8486326530506415587462),(1262,125908712800351),(1263,1117012568180719711),(1264,8412683686441143943313),(1265,8043708237934213775455),(1266,65894242622823140103864415),(1267,9298280542513307254996),(1268,87971266175115),(1269,981897980679020598),(1270,981897978665754648),(1271,1094477526070509718),(1272,14497194144),(1273,1117010369090683032),(1274,119861130412127),(1275,136905573728361),(1276,125908444364895),(1277,7896134285344537362527),(1278,14765596832),(1279,139102919401632),(1280,117661570195551),(1281,68916926165320422544441439),(1282,1053959974374162527),(1283,117661569777759),(1284,136351656902713),(1285,9187505483784626897053),(1286,119861130149983),(1287,100615448510488),(1288,14020088504802660024349),(1289,10335953035),(1290,68916741652839290323050641),(1291,113810192121995),(1292,1425569),(1293,11678204043),(1294,12550611091),(1295,11409686670),(1296,37783396492988639521259576),(1297,3468402267056396288026),(1298,11678261401),(1299,2028466290842674116885172300431366),(1300,136903627784342),(1301,11806479191216153165853),(1302,2028466291749516060052333485178886),(1303,11745411211),(1304,1026940025743884441),(1305,1040449725517127830),(1306,114363102093451),(1307,1121523315976626377),(1308,96217536315537),(1309,707149264204210315),(1310,11806195462790361382941),(1311,1396146674501828630),(1312,534854176828936409132123234440),(1313,1855551773738893372),(1314,623997044361362754163825082568),(1315,14027448494),(1316,10335993889),(1317,34714700491650171653799959228928220677405621370909),(1318,423371354281492506),(1319,1035943925054292115),(1320,10335928353),(1321,3468267139824309649430),(1322,100615380738099),(1323,202324166148200),(1324,118761685926023),(1325,114363102478471),(1326,1089950283050459253),(1327,14020088505352482938909),(1328,69521204589670402503540930),(1329,118211594469465),(1330,9187577553475574882504),(1331,136903963369680),(1332,95667847610396),(1333,103375480398456633684475911),(1334,12322848430735546228806),(1335,8929206035155875651785),(1336,87971266150423),(1337,11745321099),(1338,12550783082),(1339,116010826260627),(1340,1040455771153162409),(1341,70126220951341723301773506),(1342,1040455772629491847),(1343,9150625517433354133702),(1344,114857140314817161924935740),(1345,11678261405),(1346,124806851911818),(1347,4280162592940142247998),(1348,842273746773524627),(1349,14020088512500852293692),(1350,1040449725516931207),(1351,118207567044679),(1352,118209178165311),(1353,1026942225639629000),(1354,14295892128),(1355,309521583849251543470790049826),(1356,1040450275608510671),(1357,1630361895557636173),(1358,827009236169686802115452338255),(1359,2819502548305685706285523610517510),(1360,14020088512500852416604),(1361,14765719633),(1362,134706416558269),(1363,66498742218954119836795020),(1364,262474119589653374185372729350),(1365,13758603409),(1366,11806479191216153141273),(1367,127008761258150),(1368,981886983818403975),(1369,1094492920239800467),(1370,12215132214),(1371,133603012305043),(1372,1135040156668993653),(1373,96217603424391),(1374,1950092727538876448),(1375,114852565067372739238002739),(1376,968382784086392978),(1377,873794546387083410),(1378,309517352055422027111600873532),(1379,423372453860278304),(1380,1040450275608019079),(1381,623997044361353740367232049351),(1382,37783396492986990253768733),(1383,16617195862012337906097615151594356742),(1384,1666466560019808338),(1385,284758853980834210783664201807),(1386,87970997739655),(1387,14765260881),(1388,100616052523143),(1389,68916704772860842610278535),(1390,37783211930970660580843549),(1391,10738581527),(1392,36272091640017462015459362),(1393,118209782218815),(1394,12550783066),(1395,14027399342),(1396,309521584107429387213960642585),(1397,1049465170907709608),(1398,101167351947411),(1399,114861825377949682839814200),(1400,1089990971021205705),(1401,37783396502004084039499810),(1402,7707625170971151912696707281289250),(1403,8929264583050610270409),(1404,10738679823),(1405,8560329705972183711912),(1406,8929061901822569136274),(1407,1089998115900416135),(1408,136905573728345),(1409,136905572950073),(1410,8523422700980246069390),(1411,1121523315976560841),(1413,1058460275534053515),(1414,76171514204269013838307544),(1415,1094493471136735379),(1416,11806479191216354689056),(1417,1058460275534569670),(1418,76473745605103084304244904),(1419,1135044011537080521),(1420,450391852064268298),(1421,1135041812513849533),(1422,1745070),(1423,1094493471136465043),(1424,111611168825483),(1425,100617260572735),(1426,1026942225236975816),(1427,5111781311528204629397266617581624),(1428,544759813907237043329574289551),(1429,284744949599716521992184397846),(1430,66499000698578623949652118),(1431,13355924648406880313355),(1432,11806479223652149010464),(1433,73148055835457595490033799),(1434,1040450275608486035),(1435,120408805474451),(1436,1139530566184034442),(1437,873798944500670602),(1438,108209708004949294739537926),(1439,12618090910408166268950),(1440,1026941674339901585),(1441,12618090910408166268998),(1442,114859759342597480827494432),(1443,309521584070535899066608844832),(1444,8356662278288005366263019322441762),(1445,100616052621459),(1446,1026942224498704541),(1447,8412688189493700214941),(1448,9150404814659709632569),(1449,129206240796814),(1450,932356186829086859),(1451,129204361478283),(1452,10537353358),(1453,12550643854),(1454,114363102445743),(1455,11745288327),(1456,56523739179593322934091839),(1457,8117409665079062012051),(1458,128106460790951),(1459,544755278406032920444406988938),(1460,7969961822627082592394),(1461,8043618170890274062471),(1462,34760122461037210118594582),(1463,73148055835488931839885447),(1464,873796744135131270),(1465,579425458483194356600140841094),(1466,8634058125027579388042),(1467,9298140916629864972444),(1468,8486470663288824971398),(1469,69521315270132641979064454),(1470,842269348726947979),(1471,100617059156103),(1472,1040432681274695830),(1473,7158124910807975280774),(1474,13893132463),(1475,7933032298535013703819),(1476,114363102257291),(1477,118210050654355),(1478,13087727702),(1479,1040455773166624934),(1480,69823804979453883109982342),(1481,599232499111764944048062873734),(1482,56826413423925238221193367),(1483,13651113095330943262802),(1484,111829918476942290041921591),(1485,15369437304),(1486,1878064824006098994),(1487,11437499272096421175334),(1488,125908511481958),(1489,8412692696942356586638),(1490,936862535705018507),(1491,128107534688406),(1492,133055739748507),(1493,599232499111764944048062873743),(1494,127008760782983),(1495,995413729444282515),(1496,100615448510550),(1497,963870386017198219),(1498,824243403734728790),(1499,873799495061913738),(1500,11745247375),(1501,1121496922932174943),(1502,87970997772435),(1503,9298249004114326233178),(1504,9187505490382569357472),(1505,1049465171377447046),(1506,616563056342661201287634337931),(1507,13651113095330943262770),(1508,12215238750),(1509,102815075901590),(1510,127008761045127),(1511,76171477310752275358351477),(1512,837768498281513018),(1513,96218006102151),(1514,120407261913235),(1515,1026919682832433320),(1516,84122774093878),(1517,102814606057614),(1518,8486321992267675230262),(1519,101716571013289),(1520,10268844167),(1521,19109822912278910582534009236425588762),(1522,100616455323795),(1523,571990564581816351695794421894),(1524,10268885134),(1525,102266326605882),(1526,995390085313699978),(1527,4361238061868040971532107659731082),(1528,12282175630),(1529,118209245298823),(1530,11745411207),(1531,12282355847),(1532,12322906976431257542726),(1533,6774904225824438227951665614864398),(1534,118208238690451),(1535,923341288442667156),(1536,12214992959),(1537,599227965676834873488524402834),(1538,968374534997622918),(1539,824256600088952967),(1540,119858981978175),(1541,68916704768357243050016915),(1542,968374535937212561),(1543,968374536876736655),(1544,100066027626524),(1545,138550679928895),(1546,10738147409),(1547,1135028616763613340),(1548,100067303350335),(1549,1135026966354985116),(1550,10738180185),(1551,1026937277300359313),(1552,136355079987368),(1553,113813010899089),(1554,34760011924705551143452694),(1555,7969714099905612644415),(1556,9297861642867312123931),(1557,9150548930945954291766),(1558,941364485729673359),(1559,8080547694432452984966),(1560,74959009283906837427200087),(1561,117112015798416),(1562,1094492919300546707),(1563,9298212923638247186507),(1564,6752183951195412414550),(1565,8117553796213210562699),(1566,70428415467721786926940354),(1567,8929264565456276480169),(1568,534845713757813220527819587718),(1569,64986920929199874894807174),(1570,968376736503939206),(1571,8634058125027780444298),(1572,12550791307),(1573,13087760490),(1574,6457112607209724887118),(1575,117659958689855),(1576,8412683685894341279904),(1577,8412710713540292042946),(1578,8154438261760695328822),(1579,968374537145409671),(1580,73146875099735434166681735),(1581,5111627768877078357285844914798621),(1582,91819959500935),(1583,10334953487),(1584,13208386729564038815782),(1585,9298194954321929101383),(1586,599232500292500697545736077446),(1587,1445724207044067388),(1588,100616052646035),(1589,133602945056915),(1590,4746653365566915461932287771361414),(1591,69521130766643865874161798),(1592,873794545380376715),(1593,16242204843),(1594,1117019716348870822),(1595,788221204657979531),(1596,1135043460975263849),(1597,101167351988371),(1598,87971467477131),(1599,96218006077579),(1600,100616052621465),(1601,215507903242246),(1602,7158165463547801387146),(1603,7158160955548516860042),(1604,1121523863249158325),(1605,58639691477378641496719494),(1606,1117025763930816617),(1607,4624869764775942602002249773301894),(1608,1116991675178483832),(1609,8671005660219421614219),(1610,12322888959833724805134),(1611,13355924648408021327914),(1612,10537279627),(1613,1094498968359288949),(1614,13651113095330339184727),(1615,8412710712440646025373),(1616,1135043461781430389),(1617,96218006110353),(1618,9150625516330956480680),(1619,1026919682631073959),(1620,8929206002164486258781),(1621,9150404784419448447030),(1622,9150675031733708955702),(1623,5111783788315420777692592915284168),(1624,1693419988130259000),(1626,1711436585058926621),(1627,102816082436235),(1628,896317493198766215),(1629,1094477526137757831),(1630,103367622207080622914215958),(1631,101167351849095),(1632,127005875363979),(1633,3689592037711708176390),(1634,968375087236792467),(1635,62476251402708054862894843431422951458),(1636,1040449723772100783),(1637,11437499272096421175318),(1638,810742502202212376),(1639,3357663246472329019406),(1640,1053941280395296874),(1641,83572481417240),(1642,1026919682631098536),(1643,927840490828922958),(1644,828762948898177171),(1645,12483674206),(1646,8486484121854260568154),(1647,11744403495),(1648,98967590600848),(1649,544755279439118145865691332752),(1650,8633913992245572591751),(1651,1035926881885814886),(1652,1094495120404390089),(1653,28454928443),(1654,8195009592078595304595242908794914),(1655,1121502972192489625),(1656,136902218285209),(1657,7969934784534362136723),(1658,16711983320),(1659,827014676888993628745944915982),(1660,118209849516192),(1661,9335079440772752752800),(1662,6863017558368784269427),(1663,102816082534545),(1664,161635054706711),(1665,1914089222441812010),(1666,113811198918795),(1667,129206509232267),(1668,8523413693231168536719),(1669,113811198886023),(1670,139102919524560),(1671,986402681496125579),(1672,14362615894),(1673,1010270902270517682980094640178),(1674,136905573728409),(1675,4612167957469895024682),(1676,7505328435577908255056601729613842),(1677,118761148645521),(1678,8412688181794434162833),(1679,284758551601751309691830812694),(1680,117661771620438),(1681,37782879880554190159151136),(1682,111829881547431942942285874),(1683,113811198754843),(1684,117659489394774),(1685,1753174),(1686,8412706208291061620930),(1687,14362001441),(1688,103916131229862),(1689,162184676409378),(1690,11745443855),(1691,27716730939),(1692,11745239083),(1693,8929061902373466005673),(1694,9187505490382368030880),(1695,9187505488733436133521),(1696,11806461176817912307744),(1697,1540348726613663766),(1698,93468018589758),(1699,927827293534535741),(1700,136351656837177),(1701,7158165463545855164550),(1702,8634058061797673951294),(1703,8043708243427744768027),(1704,4381525416582647063610353536647314),(1705,15571148995),(1706,85771571142715),(1707,8154420235271450837128),(1708,13208332681419566997542),(1709,1053955570891857998),(1710,4624926718783162843926515575586956),(1711,62266653421680964301078556),(1712,810742502202245148),(1713,111829881506892948957519927),(1714,113648177664765879021682744),(1715,981883686357368922),(1716,1135035762783133774),(1717,114857251076358489888112700),(1718,69521167673662056447795350),(1719,127008962789574),(1720,1022435325195247754),(1721,74055635715979087561023695),(1722,1040450275608486038),(1723,119310837670039),(1724,37783396456964790707421246),(1725,4612208494814343954494),(1726,120407261847691),(1727,100616052547719),(1728,5030607090344123222985573894127672),(1729,113809789468811),(1730,74961296950422041659637904),(1731,8043618171438351753274),(1732,990912328638922891),(1733,8486466127797655748697),(1734,8486484108109022879815),(1735,6937153602757642903437406078885910),(1736,34714856927622683814002477796449356026281158262818),(1737,127005942538415),(1738,968376736504209471),(1739,62478827583202574231374084364131311672),(1740,1099011914909499443),(1741,9298253506070055223452),(1742,129204361502859),(1743,5608467799828595679289),(1744,102816619479187),(1745,73450729886136376067539078),(1746,69521167570066619963170950),(1747,8929174493463661822102),(1748,7637740256724423622790),(1749,842258351731556380),(1750,986406528176316550),(1751,6752206471942394576920),(1752,136351187067000),(1753,968374536943911051),(1754,932345739924947091),(1755,1116995522328051832),(1756,100615851294873),(1757,6937183316948720518830955654995990),(1758,203417369329699),(1759,1693419988130127897),(1760,7158160955549188022410),(1761,8486466158036507517062),(1763,12282110087),(1764,963883582236975199),(1765,75264044972715906979946690),(1766,70730204160208885702017159),(1767,4422077857296362573309615776284807),(1768,14631485535),(1770,10537320590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244fa80871769 0x2c2619188c51776 0x113421880311769 0xc8c4628b0901f2) (w 0x1b9a191c0091776 0x21c5bf4b099b8e 0x37245ddcb09176b 0x102420784169967)) (q (w 0x2bf409f86188813 0x3e400581bb010a 0x269c23d8618881f 0x3e40058afd1756) (w 0x16cc2dd8cb3081e 0x269e1638b46881f 0x1e643ce892d168d 0x2eae26784fe968f))) (q (q (w 0x704546832b07a6 0x103e2db8cb3081e 0x296421883cb15b5 0x186252cc00f1366) (w 0x3e42078a8d96d6 0x12a43ff4adb9966 0x27bc5464b6b903a 0xc040e581bb010a)) (q (w 0x32cc07c840f14b2 0x2a360058b6e93df 0x32599c00b1665 0x26fc10c82af12c2) (w 0x2b6c5848c8518ae 0x27bc599861917d2 0xc8c007800b0012 0xc8e65980f9081e)))) (q (q (q (w 0x21c54685b515b5 0x3e4207832313ba 0x12a437a43239966 0x266c2548bbe881f) (w 0x22cc4b686b492c3 0x175c62d873092db 0x2a3609e8d8293df 0x281a56dc08b1b51)) (q (w 0x252a584c13d1426 0xe6a4f7c9ef1252 0x111c2138b6f919a 0xf2c2148b6e977f) (w 0x315e2bb8a6496df 0x316e2d980f71ba1 0x2672659c8c10969 0x36a61d588cd0796))) (q (q (w 0x157422684470b09 0x8941eb8b0f186a 0x37164d686e68b0b 0x36a26e3c9ad0395) (w 0x59c51a817b0df2 0x161461c80810c32 0xc8c2d485b10d86 0x374462d88fd118a)) (q (w 0x355437545858b66 0x1fc4d74d5585c6 0xf5c61c855913b6 0x374462d858516f2) (w 0x161619185b3118a 0x216434e86c51b21 0x25bc22086950d22 0x130c29785030d46))))) (q (q (q (q (w 0x1a5616d85c88d23 0x267c00c8c0b1339 0xc3c1db8a62933b 0x21643698b970b1e) (w 0x1b1436586850d56 0x23324cfc5030986 0x298e1d789af8df2 0x33d24cfc99f1541)) (q (w 0x6ac5174c0b889a 0x267e2b0899e98b7 0x27be2eb827f13dd 0x32ca537c44b14dd) (w 0x295a6c8c57d119a 0xd4435f874b0bde 0x14bc21a86a310c2 0xbc41cd46bf8a06))) (q (q (w 0x14bc42e474b85de 0x140c41688391942 0x5400c801a90bb 0xbcc177842a90c3) (w 0x37262388c3c94af 0x2e5a6e9c2bf0dd5 0x281a4a7c52f129e 0x375e59b8b9782f6)) (q (w 0x12e26ecc4ab0e29 0x12ac4024ddb972e 0x1afa6efc8151bbb 0x1ad4326867b0ac2) (w 0x286235fc8b30d36 0x378609c8b371b6a 0x352c13680e7052d 0x66c0cb818d0322)))) (q (q (q (w 0xe9420a894e9bc7 0x130c25a840910d6 0x19ec35f85610a06 0x227434d86b50c9a) (w 0x2044af44099166 0xc8c6f08409082b 0x10262c285ad0b6e 0x102423a89910bb9)) (q (w 0x12bc59444098646 0x30e40b18a4f11de 0x36b4546890302d2 0xc8c204840701ee) (w 0x1afe58489fa8813 0x375a435c4090646 0x2e4a435c86b0812 0xf546f18db30b76))) (q (q (w 0x3dc6d68b8d16f2 0xc8c204886b080e 0x370439544098b0a 0x2f040cc819b032e) (w 0x1cae19186c1073a 0x1cac5c98c4d15f9 0xe1c2c283230b76 0x105619184150812)) (q (w 0x105423a888d0bb9 0x30e220acde10646 0x3dc2268a8d11de 0x10241918415080e) (w 0xc8c6eb86be882b 0x2b2c19746bf882a 0x2de467a84310792 0x105435f80f7089a)))))) (q (q (q (q (q (w 0x161419185ad0812 0x263a20acdd10813 0x1afe20a86191b6a 0x80c1cf852b03dd) (w 0x22c4df81670966 0x2bb421789db089e 0x1afc09b80bf017a 0x105407b832311e6)) (q (w 0x27341fa8a448a57 0x113467a842f1b22 0x23145c680f70a56 0x161420a840914de) (w 0x16c5618b928a57 0x440408619188a 0x105407b8b8d0a56 0x102446285850646))) (q (q (w 0x14ae2eb8d54882b 0x140c2768a8f12f5 0x18ec42c86370d0a 0x12d42e7859e8d7f) (w 0x10c4197833f0686 0x14ac35f89df089a 0xd0e5b589f50b5e 0x11344e28ba71489)) (q (w 0x90c15b852a8b9f 0x173c4ef82970d7e 0x5ac0bc81750686 0x2d2c0d581b303f6) (w 0x9b4444826f0c32 0x3045278a77017e 0x3dc5bc8c65079a 0x10544ee89f516d6)))) (q (q (q (w 0xd0e19185850812 0x235a204c56113dd 0x15844c04415858e 0x201c40287150e6e) (w 0x5d469584ab1006 0x16162eb816b02f2 0x1614695843f1bb9 0x5400c89fa8b0b)) (q (w 0x2cdc6c489fa8b9f 0x123c19184b307e2 0x16146ec46bf93ea 0x2dea2c2c1791a56) (w 0x12a43e0472b81e2 0x12a4403486b8f7a 0x43c53b494f904a 0x43e1f883dd08be))) (q (q (w 0x257e1b38a3508fd 0x378c07681391659 0xbbc18f810f12be 0x257e6b78a7e821f) (w 0xbc46e5410f821e 0x5ec4e2cdc51303 0xc8c25a84bb021e 0xd0c2db85b3099e)) (q (w 0x137444986e6821f 0x12ec267817b021e 0x43e1a185b30b6e 0x26b41cd831f01d5) (w 0x43c248834308ea 0xc7e4628d10821f 0x37424edc0811615 0x2e5c25d410f821e))))) (q (q (q (q (w 0x265c4af4a45821e 0x16dc2678585097a 0x27d424983430b66 0x265e5228323021e) (w 0x265c22c850d09e1 0x2914248848f061a 0x173c4fc89f50686 0x2e3a087c323021e)) (q (w 0xc9459a8b690326 0x64c6b88ab289e3 0x26cc5898873099e 0x164278844d0896) (w 0x22f419283a105e2 0xd0c27183231742 0xdcc6524997821e 0x11fc02c808d1992))) (q (q (w 0x16dc267895f0846 0x5ec25a85b30b76 0x36b430c80f702c6 0xc8c1a18997021e) (w 0x12bc238842e80b3 0x3dc6d6816300b2 0x2c3202cc10f0646 0xc34190850d109e)) (q (w 0x295c2498491091e 0x1642268cf514ce 0x1e3a02cc10f0686 0x1bc2046c78b0952) (w 0x213e0bd840f881e 0x29164cb80590976 0x293e4cb8059109d 0x440608be704d9)))) (q (q (q (w 0x2ea41f983df0c32 0xc8c0bd84af085e 0x265c02c80f70686 0x2fba060ca45021e) (w 0x23cc5f281b90d4a 0x26cc5d48055070a 0x12f40b18167089e 0x3dc4ee83230182)) (q (w 0x101c4cb8059171a 0x3065228343021e 0x23044798b8b0501 0x59c226844b00aa) (w 0x30452784bd02c6 0x2e3407b89dd0646 0x43c203899700b2 0x278a02cca450686))) (q (q (w 0x58c0b380bf00aa 0x1cdc254873a8183 0x1564279826c821f 0x2ba20dcc42f0862) (w 0xf2c54c42818bae 0x1b9a2acc8cd1366 0x12cc4778c391b66 0x36b430c81630126)) (q (w 0x101c07b80590646 0x6f45f289e28d4b 0x58c0b3855b00aa 0xc8c22384b3183e) (w 0x101c5c680f700b2 0x3022adc9dd0686 0x156c217884f0646 0x2702060c0f70d4a))))))) (q (q (q (q (q (q (w 0x3041d58ba1064a 0x138c20380f7171a 0x11fa060c0590686 0x21dc1ee89fb027a) (w 0xc8c25986bf166e 0x3044fa89f900b2 0x1a940608dda8d4b 0xcfc2db868e8d4b)) (q (w 0x1244247830d068e 0x27e42e789f50d4a 0x30402c83430646 0xf7409e8c3a8b9f) (w 0x29e461f43dd91a6 0x173c52380588d1f 0xc8c00d83431982 0x1a962e78059075e))) (q (q (w 0xf4426e80191199 0xe541cb847f09ee 0x1a94076813902d2 0x173c02c85b7099e) (w 0x20446943958686 0x2cdc23b8165073a 0xc8c1ca84b1091e 0x1642e783ab075a)) (q (w 0xe5646286f28647 0x3042e783af0646 0x307c50340c180b2 0xf462d980c08647) (w 0x34ac07b8ba11b51 0xf2c60f840e88ef 0x27d42ad80f7085e 0x2e34060805913ba)))) (q (q (q (w 0x2e3423b83d1118a 0x16406083d1118a 0x2caa02cc34309c6 0x25242e440c18bae) (w 0x4744c343438bae 0xbc41af89b287a3 0x156e13b841088ef 0x26ca2e7c85d1051)) (q (w 0x1af2352c2f106c2 0xd8c27846bf899e 0x326a42ec8bd123e 0x175c12c85910412) (w 0x22f41b484f090ef 0x1fcc18648ef90ea 0x2526226844b106a 0x2a824cbc0590f05))) (q (q (w 0x20d44168d970d76 0x6840d288391062 0x140c35446bb834e 0x20d46508829105a) (w 0x11d457546a99072 0x11ca288c50d0a22 0x10d4518859304f2 0x27ee65789cc9383)) (q (w 0x22cc38485610501 0x4f448587550cf6 0x5ac23f85bb0272 0x269c420490b88c2) (w 0x164a4d3c83d0e82 0x14ac31d88591572 0x1c040bd817502d6 0x1642dd86e912ce))))) (q (q (q (q (w 0x16b40bd844f086a 0x25ec42d852a948b 0x216e0bd817502d6 0x20f43a089570f8d) (w 0x12ea523c17502d6 0x1052522c5b3148a 0x10562eb894f12c2 0x3c00a801913c5)) (q (w 0x5ec522840e949f 0x2ae446b4a458976 0x1be44d94a6f8bae 0x29fe07a8ad494f3) (w 0x269a546c16d0829 0x16c420a4a8f90b6 0x113c4f68279086a 0x5b44ef805913d6))) (q (q (w 0x2a3a20ac44f13da 0x5d40b584350bae 0x16462a87a4951f 0xb1c0b688d69567) (w 0x20e4650873f1587 0x15845614acb8bae 0x643f787f70cfe 0x2b2c4d2800f002a)) (q (w 0x125424984350bae 0x113c23982790b66 0x2b0e22384911292 0x356c29784a9103d) (w 0x175c6a687d095ab 0x2a5c4a2877295d3 0x235c2b6856b15d2 0x120431c88e70b9a)))) (q (q (q (w 0x18ec42c8595058e 0x43c2eb816d1456 0x23044a789b3093a 0x9e421a89dd149e) (w 0x113c2398ac313be 0x230420a8a451566 0x293c4d9849d021e 0x29145598ac313ba)) (q (w 0x28240bc84bc882b 0xb1c53748d780b2 0x210a522c17b02d6 0x197429784c5015a) (w 0x140c3b183430c0a 0x1642056c4d50b16 0x1fa405644d594ba 0x162e20a84b4815b))) (q (q (w 0x252c302c16b0979 0x16cc1638ca10cbb 0x125418688390e7e 0x162c2408491091e) (w 0x105452b88d70bae 0x5ec38047638b5a 0x5ac55c834291af 0x24243604a5d82f6)) (q (w 0x239c56a85cc8d83 0x43c1638a2b0c72 0x175c25e8b4f02d6 0x277c02c89eb04ee) (w 0x10545278cb3129e 0x162c240876313ba 0x2ba642784bc94df 0x1972537c5b114dd)))))) (q (q (q (q (q (w 0x43c1638a6f12c2 0x253c2c58481169a 0x277c52782771966 0x10543b189eb13ba) (w 0x27d220ac0590bae 0x201a2c5c4150b66 0x16b42c2465d8956 0x27d450089c70976)) (q (w 0x10562c5841513f2 0x371a2c2c43f0e29 0x1b9a1bcc41506f2 0x10bc2ae8b711712) (w 0xc2c1f983ff1386 0xde448f84a50d86 0x5d40bd84af14ae 0x5b43704379882a))) (q (q (w 0x15742af89ef0b17 0x1ec0408141017a 0xe7c21186c302c6 0x24745a688bd177e) (w 0x11cc54a84811526 0x1d2c2da84bd089e 0x109c0a586f88ec7 0x1d8c18484a51372)) (q (w 0x10541bc84bd152a 0x1d8e0bd870286f3 0x12f454989ad0f39 0x10541bc88390ec6) (w 0x5e45048a2a86f3 0x247602c85d702d6 0x113c2398a091559 0x1b3c31f891d097a)))) (q (q (q (w 0x2d343a382c7128a 0xde441a884d108a 0x10541ce80590bae 0x28ca1bcc5a90902) (w 0x268c4af815b0aaa 0x284441d4555864a 0x239c42c897b103a 0xb1c48e86390c76)) (q (w 0x111c21a85550dc2 0x113c504817b02ea 0x12d425d841500b2 0x12ec0bd870306f2) (w 0x5ec37c870106f2 0xde62d483790976 0x1d04297850312a5 0x2ae44a582c70e86))) (q (q (w 0x1af438185558bae 0x5d40b584cf0902 0x1640bc8a0902f6 0x1c0c35186fe92a7) (w 0x2d1c4d683510dfa 0x12d421a86bf134e 0x5e40bd8a0912a6 0x1642eb816b02ea)) (q (w 0x262351c379082a 0x162c2aa495380f6 0x1204252838512a6 0x164504879d08e6) (w 0x1afc5498b4d135a 0x12f454a84bb089e 0xde420a839d0d46 0x1e6a351c8d70aab))))) (q (q (q (q (w 0x12f425d8a93135a 0x155620a85550d46 0x1aea351c17b0df1 0x113c240847304f2) (w 0x247c35184bd0976 0x155418488350f5a 0x15561bc841500b2 0x2e0c481813716e5)) (q (w 0x2d745c48327084e 0x1aee1ce80590116 0x12ec0bd86bf0dce 0x10541ce88c11966) (w 0x1e4a1bcc55506f2 0x247c35184bd0d76 0xde620a83790612 0x1b822aac0ef163d))) (q (q (w 0x175c55c8703129a 0x5d40b584810d77 0x5e402c8a0902f6 0xde42d884b5097a) (w 0x1c0420a839d1966 0x5ec37c84bd02f6 0x175c5a346bf897a 0x16ac2398b4d0b16)) (q (w 0x28242d88415073a 0x16e454748d780b2 0x16ac21a88d70976 0x1ec4d688bd0b62) (w 0x282420a86a5073e 0x1ec3808059089e 0x1a9620a86a5073e 0x109c04c814b00d5)))) (q (q (q (w 0x276c0bd807b0742 0x1a940d283090df2 0x1ae20a83790d7e 0x25320a5c0ef1339) (w 0x1eb441c89671942 0x5ac0bc85b30e7e 0x12f42408495138e 0x1642eb8d0d096a)) (q (w 0xde60358415073a 0xe6c52d84231215 0x16b42d9844f086a 0xe7423b89a50976) (w 0xe6e1bc806b082a 0x1eb456186a30975 0x1ac02c83790736 0x12f40bd839500d7))) (q (q (w 0xe561ce841486f3 0x20d421f85b31595 0x34341ca89c7101a 0x5e4504847306f2) (w 0x16425a84bd02ea 0x16d4317437980d6 0xe5602c806b118a 0x5d44708acd0e71)) (q (w 0x26b4506439b902a 0x10541cd84bb1526 0x23444678379086a 0xe5440980591012) (w 0x12ea1cac06b118a 0xe5445888c11a22 0x1ac46287d711a2 0x1eda1cdc5b3072b)))))))) (q (q (q (q (q (q (q (w 0x13e40d5825b195a 0x21642c985950a02 0x18dc31d80d10c42 0x21cc1cc852b02d2) (w 0x5ac2eb85bb08fa 0x164504817b02ea 0x250c48585b7099e 0xe6c035845f07e2)) (q (w 0x1d2c4e384bb02f2 0xde421a8395082a 0x269c2dd885a8733 0x5ac21a85d70732) (w 0x5e4504837902ea 0x271c1cd80590976 0xe661ca84150e96 0x36c5b685bb0f99))) (q (q (w 0x1ed442487250e8e 0x5e41cd8399102a 0x1d2c4e384bb02ea 0xe54035841500b2) (w 0x164a1ccc3950b5a 0x2a84365885904ee 0x20b42d988311942 0x1eb441a84350b6e)) (q (w 0x230c41c848100b2 0x5e425d8415070e 0xde4035830b08be 0x1ae1cc839508c2) (w 0x31d21bcc0e512ed 0x20821cac18d032e 0x2ba21ccc8030952 0xe6e03589f50896)))) (q (q (q (w 0xc1418080f514b1 0x108e5ae8a18882b 0xe6c225831d097a 0x2314688831d80d6) (w 0xd045ae8a0c88ef 0x1ac18e8477097a 0x1aec380431d8736 0x5ac68685b30737)) (q (w 0x164504817b02ea 0x112c25a81790902 0x112c25e806b063a 0x197440b447780d6) (w 0x1ce425587368953 0x1a8e23b8b968cbb 0x200a352c5b30639 0x2aca35fc8130956))) (q (q (w 0xc1418082fb1382 0x2a2c3658859097a 0x120424a865d058e 0x1584351831d00d6) (w 0x1afc25d84771bbe 0x11dc25486a30d4a 0xc7403586a313fe 0x1a8e5ae86e688ef)) (q (w 0x5ec0ba816b0d75 0x1aee02c81791412 0x21141638c671239 0x16dc35d884d0e8e) (w 0x5d418e84810926 0xd04211431d8d4a 0x11dc035831d096a 0x108e1638342863b))))) (q (q (q (q (w 0xd0443c807b0d45 0x1ac182830305f6 0x1ae18e84bd08ee 0x239c2e685b115a9) (w 0x299c17184810c72 0x27ac4fa82c704ea 0x175c08789ed129e 0x5e40ba816b00b2)) (q (w 0x12ac3d2431d80d6 0x1c5a23bc0590f4e 0xc72351c7150956 0x89c2ae431d8b66) (w 0x89e2bb83cb0b46 0x89c25284bf1b8d 0x15540ba8c1700b2 0x21d41ce885d0d86))) (q (q (w 0x16c4257806b063a 0xc9c30042278b6a 0x5ec11386f2863b 0x299c3794227918a) (w 0x1ac0bd88c5044e 0xa3c49e42278b66 0x89a193c1a70342 0x14346e442278b52)) (q (w 0xc9c5868a57138e 0x5e4257884f0926 0x9d4691460180b2 0x12a423b8a05058e) (w 0x5ac2eb86010cba 0x124c239848102ea 0x213c2db8179109e 0x1ef2300c22700d6)))) (q (q (q (w 0x18bc25580db16da 0x16ec352c47700b2 0x27d432e86a30d7e 0x5d4035860114ce) (w 0x2172300c22702f2 0x114465989fb11de 0x1804113839d063a 0x1ac0bc8327095e)) (q (w 0x23140bd86f300b2 0x1d2c28889c688a3 0xc9c2578227161a 0x1144249805902f2) (w 0x1f3a113c06b0c02 0x114639887c9196a 0x1ce44088cb5102d 0x89c533831e8a23))) (q (q (w 0xc9c4e2431f80d6 0x18040bd817900b2 0xc7c0358227096a 0xc7e2dc862e844f) (w 0x26ec1c289530de5 0x23144fa88d10fae 0x89c25e84bb089a 0x27e4501460180d6)) (q (w 0x12f422c844d0976 0x271a32ec06b044e 0x116425d8059064e 0x1ac11384bd08ba) (w 0x180432e874b0c02 0x13d46cc890480d7 0x21ac10382c30356 0x47409d805b0b7a)))))) (q (q (q (q (q (w 0x1644f5860900fe 0x43c460894f0962 0x10ac53083ff169a 0x26ac07789e301a2) (w 0x270c527830d07e6 0xdf44ee84ad13ea 0x175c4a6422780d6 0x89e113808c89eb)) (q (w 0x1fc2d48c7d1b35 0x10542aa89e3011a 0x12c44fa822715e2 0x103a046c06b095a) (w 0x111c25c42278766 0x27d4035840f183e 0x213c207ca4f13ba 0x5b4211408d811a))) (q (q (w 0x108e0bc84b8882b 0x1aac68c4601889e 0x1d942f386370cc2 0x49409082e30fb2) (w 0x255c15e80d301ae 0x23142eb821116da 0x285c5928b6e8cbb 0x138c54c84f11742)) (q (w 0xc74258839d075a 0x260a35dc06b095a 0x1b84068855d058e 0x36a41f983ff0b16) (w 0x1be438188cd169a 0xeb41d780590dd2 0x1aec361839d00d6 0xfcc1ff855c8d77)))) (q (q (q (w 0x1aee35d808c8d97 0x28241cdc58b0735 0x1ac04683af00b2 0x1af43548b4d01fa) (w 0xeb41d286bb099e 0x2340358481073a 0x5241488c408d53 0x12940b081a70342)) (q (w 0x1e441f98397119a 0x1aa423980e91316 0xe741d783ab00b2 0x1ac256831d0962) (w 0x1be445d4149811a 0xebc25884ad0292 0x526046839d00d6 0xeac2718ba10ab1))) (q (q (w 0x21da2acc39d00d6 0x1ba438086fb0a06 0x18dc31d862110b2 0x5ac0ba85b50a56) (w 0x1b0c035808d075e 0x12e402c80fd1412 0x26cc6d483cb01a2 0xe7403583ab119a)) (q (w 0x1be404685590292 0x1aa6035808d075e 0xebc6d480e90dbd 0x46235dc39d00d6) (w 0x3a40bc831d007e 0x68438e8291089e 0xebc02c86bb034e 0x234354806b075a))))) (q (q (q (q (w 0x267c2328690807f 0x1c0c37f8ab90df6 0x1bb437e86f50dee 0x1af41d787010dc6) (w 0x1ac046803f099e 0x26cc2e7894888cb 0xeac1d28435088e 0x1a4603584cf0d7a)) (q (w 0x2341d781790dbd 0x1a4423284b900d6 0x524046839d007e 0x1196261865c807f) (w 0x1d043e38125148d 0x1baa32ec175103a 0x1bf437f86e108ca 0x1ac04683af0cba))) (q (q (w 0x164374817502d6 0x1196035808d075e 0x1c1432ec12512ad 0x1c3c38c870d0e46) (w 0x1af41f185af08ca 0x282404685a9099e 0x1640a4803f0c02 0xebc4d7817502d6)) (q (w 0xfe046839d00d6 0xfc232ca790971 0xe7403583af0756 0x23201fc149011a) (w 0x52603588c51a42 0x2a64532403f807e 0x113467a83f307fe 0x2e445c385a28d23)))) (q (q (q (w 0x156427884cf1ae6 0x2341ce831d00b2 0x10522acc03f089a 0x1b7c370852f04ea) (w 0x18041d786fd0e06 0x233434884b902ea 0x15644e6855f073a 0x2342268cf5075a)) (q (w 0x1d42354c03f00d6 0x16f43548997126e 0xeac0a5831d00b2 0x10bc25c815b18ae) (w 0x15644e683f50d22 0xe7467a88cd075a 0x1ac046803f089a 0x33d446685590afa))) (q (q (w 0x1ac046844d073a 0x16cc01fc149007e 0x84413c85ea811b 0x10d4068834f0ac2) (w 0x23f43f787bb0ea2 0x3c00a8a570fe6 0x10aa0a4c0590bae 0x12b44e38471067e)) (q (w 0x122c056447180d6 0x2a2c28485350a5e 0x118426a8a4514ba 0x1b84163816b007e) (w 0x1bfc380817b02ea 0x18e447386370d56 0x1b8448e863b10b2 0x5e40ba80591412))))))) (q (q (q (q (q (q (w 0x1722056c40702f6 0x164c35c88e71ba6 0x2824380852f0ac2 0x1bfc37e84d580b2) (w 0x12e421a8447183e 0x24240a484710c02 0x2b401f806b0b76 0x307c381408d811a)) (q (w 0xfc035848f015b 0x111c05641498fee 0x5243fb806b0972 0x1b02046c08d0ec6) (w 0xed40bd8d7d14fe 0x1ac04683050612 0x23601f85ad007e 0x1ac1d6839d138d))) (q (q (w 0x11fc0ab8994815b 0xf24217842b0726 0xeac1ce830d1366 0x526056806b075a) (w 0xebc37c808d007e 0x2c5a046c06b011a 0x1ac24989c719d2 0xe4e2268a5719ea)) (q (w 0x55c23f84bf0769 0x33d40a4806b085e 0x11341c984b902f6 0x9d415f80c08293) (w 0x1ba4238c6df0dd6 0x16406885bb0dfe 0x12e40bd816b0c02 0xfc1c985b3089a)))) (q (q (q (w 0x2ee43734559811a 0x5ec2ac847b02d2 0x2c5c0a483d50972 0xfc1c985b300d6) (w 0x5ec381808d089a 0x113401f83930972 0x23601f85ad011a 0x52650089f90645)) (q (w 0xc8e247806b011a 0x3c430447b807e 0x1ac4e9847a8ab3 0x17ac37c88b88bd7) (w 0x1ac01f847b075e 0x12ac2ad87bc88f7 0x16cc2dd86bf0c5e 0x23423b803f00b2))) (q (q (w 0x12a223bc08d1bbe 0x23401f84770b5a 0x15844e486de88ef 0x18ec42c808d0c5e) (w 0x5e4504816b0a56 0x1ac23b83af00b2 0xebc37f870102ea 0x16ec2d9806b08ee)) (q (w 0x1f22254c763007e 0xebc37f84d50822 0x234317806b08ee 0x2bea208c27700b2) (w 0x173c1ee8c7519ca 0x28c40d081a509ba 0xeac04683a500b2 0x16ec0358477075a))))) (q (q (q (q (w 0x115c21a85b3099e 0x12a45ea847b0972 0xe7423b43dd807e 0x16cc1ee84108a57) (w 0x12e421a803f0b76 0xf76295847b0952 0x1ec43d98a3109a9 0xeac02c83dd0f5a)) (q (w 0x16cc0358477075e 0x12e421a803f0b76 0x1c04295847b0952 0xf760358477075e) (w 0x13e41cb8329185d 0x1654420850112be 0x332c31086b712f6 0x28c4393827901b6))) (q (q (w 0x21343db884b0f9e 0x10d429583dd1072 0x133c31784a90972 0xfc02c85b30b76) (w 0x11dc1d5847b011a 0xf7601f85ad00d6 0x5d425c8d3f140d 0x1afc4e386a50e6e)) (q (w 0x18bc2558a010d46 0x2c5c02c8327011a 0x1ac1ee803f0b66 0x1b7c06d84708823) (w 0x5ac02c808d0c5e 0x11c602c86ff0dd2 0x212c3a480db16d9 0x11c43db87270f9e)))) (q (q (q (w 0x164046862f02ea 0x10441d7803f0b66 0x15645e0408d80d6 0x10441d780ad011a) (w 0xfc0358059064e 0x16b401f85bb07ba 0xc8c25c408d807e 0x2340bc83dd08ba)) (q (w 0xc8e1ce80ad807e 0xebc19186f91329 0x2340bc845d015a 0xfe035803f07ba) (w 0x89c5a6408d8b62 0x25844a5816d021e 0x1ac2eb82bf011a 0x293c4ee894f0902))) (q (q (w 0x1644f5827910d6 0x307c1cd40ad93be 0x2824239848100d6 0x89e247849500b2) (w 0x328439f816d13dd 0x13d2191c8351072 0x1fbc33f856102da 0x5400c87f30fee)) (q (w 0x16cc1918227001e 0x125424080591412 0x2db2056c473015a 0x43c1f989ab01a2) (w 0xe645788b4d061a 0x293c4f5886b011a 0xdf402c89f513ba 0xe4c0a4422780d6)))))) (q (q (q (q (q (w 0x11cc0568227091e 0x118c4ae40ad80d6 0x110c26b848d0d56 0x10544f7863701a6) (w 0x5b45158b6d151a 0x253c46285d7021e 0xe64108896104f2 0x43e435805913d6)) (q (w 0x277c0878175081d 0x43e05689ed011a 0x43c226884f0971 0xfa056c0ad13ea) (w 0x179a056c0ad0b6e 0x35c43d864b0242 0x1104221837501a6 0x252c1a180c10e7e))) (q (q (w 0x175c0b581750502 0xafc3ef876909a2 0x30602c87ad0422 0x2b601f85b90159) (w 0x3aa069c5b71189 0x5940a080d79a0e 0x52c1f9842b072e 0xeac01f88cd169a)) (q (w 0x2314317839d075a 0x12b425880ad00b2 0x2dc469410f80d6 0xe5c0b2816718fa) (w 0x43c1858b770946 0xeac25884ad063a 0xe74046806b075a 0x2b402c88c50c5e)))) (q (q (q (w 0x19fc2448408821f 0x1d9c33d869b1166 0xeac06b803e8243 0x52603580ad075a) (w 0x2340a481210e11 0x20c2090c17502d6 0x32843e2871d0182 0x4840a588351072)) (q (w 0xeac259831d1412 0x18bc046806b015a 0x43c2328059118a 0x2b41d783ab073a) (w 0x164462862f00d6 0x1c2413a865c8183 0x1d5433d87510cfe 0x5ac06b80590ece))) (q (q (w 0x23344b186911782 0xe7418e8cf50296 0x231431780c1089a 0xeb41d5803f00b2) (w 0x16dc046806b015a 0x23601f85b9007e 0x223c1e589f10619 0x27740bc806b1316)) (q (w 0x27d4074844f149e 0x262c59989e4815b 0x2fa402a80ad089e 0x5e44fa80e902c6) (w 0x91406640ad811a 0x2b2060c1150232 0x10c2056c03f0b6e 0x113c0748897072e))))) (q (q (q (q (w 0xc7c056808d00d6 0xfc069803f00b2 0x1ae1768aa880b3 0xfe01f85ab00b1) (w 0xf5c0a0805b143d 0x5ec0ac8157085e 0x1662da84bd02ea 0x2ddc0a080ef175d)) (q (w 0x234c5c18ae6811b 0x234a056c0f502ba 0x223c21881670062 0x23424c812d015a) (w 0x3512046c37d0962 0x162c36f40ad807e 0xfc4428d4481a7 0x1c3c0b6873081af))) (q (q (w 0x59c07b80d6821f 0x16a4046805b00aa 0x16602c84b10b6a 0xcfc2cf85530855) (w 0x2e0c024408d868e 0xfc0ad80ef01ea 0x1d9c45486b481af 0xedc1eb80310ebe)) (q (w 0x35c217843102d2 0x35e2da85b1110a 0x3dc58782ad11e5 0x1b2a06bc0d70243) (w 0x3bc07a8b710326 0x35c2d4816316ee 0x1a6a06bc0590902 0x13f4046864d1af2)))) (q (q (q (w 0x1ad445982d911a6 0xe9407780f5031a 0x126424e84bd02c6 0x16a409080d702ea) (w 0xfc02c85b50b62 0x35e6148824811b 0x1bac01f8929158d 0x16a407b88851412)) (q (w 0x5e40b58a130b6a 0x48447c81ca8243 0x207a090c5a9182e 0x4942fb4149928a) (w 0x22b4473814908d2 0xedc17186370c72 0x13cc6a780d70856 0x71c2bc859f1122))) (q (q (w 0x77447481c9051e 0x24517820303a6 0x1bac0e5803f1252 0x1b7a0a4c8851426) (w 0x1204374814904ea 0x305c50985b10b6a 0x4840bc816b0b52 0x72a0a4c059011a)) (q (w 0x16a460b814900fe 0x6e42cf4149811a 0x10bc2188553065e 0x164090814901ee) (w 0x16a460b808d0012 0x12f44f883b48243 0x284c2d48c170242 0x336a090c059011a))))))))) (q (q (q (q (q (q (q (q (w 0x23409081750c12 0x16601f85b500b2 0xafc374896705c5 0x48616a8b10811b) (w 0x18e445688e70a35 0x353c44881210c6e 0x201438a8b4d04fe 0x1134227844b057e)) (q (w 0x200440387fd0ff6 0x52601f82d50902 0x182407780f50cfd 0x52e08e812502c6) (w 0x18fc04680f70c61 0x52c2e386790cee 0x23615f82d50dce 0x23404c807919b5))) (q (q (w 0xfc24084a5070a 0x52e4558120811b 0x14bc13f82bf0b9a 0x12745a689490e3a) (w 0x12b41fc8481011a 0x12bc225844f089a 0xb8c33785c6811b 0x2d34494827f01ae)) (q (w 0x23441c884d0e4e 0x113c22682d50902 0x52c52f408d8896 0x2d34297827f0e76) (w 0x206c41288230e32 0x113c2268481011a 0xe0c090408d8896 0x211c422872104fe)))) (q (q (q (w 0x16a4226844f011a 0x16c416a80590b6a 0x16c402c8149007e 0x5b43a1408d8b52) (w 0x5264b285c681af 0x52e38c816d0e75 0xb5424082bf0d8d 0x5b43a44157807e)) (q (w 0x55c41c8727169a 0x35a0abc44b089e 0x55c4168721169a 0x16c42d4844f0896) (w 0x2512046c059011a 0x1b1429185c7053e 0x21fc43189850cee 0xfc29782d519d6))) (q (q (w 0x28ac571888481af 0x9fc22886cf0c7e 0x1f34387810f0e62 0x113c22584af169a) (w 0x1f142d88481089a 0x55e2da85a90f9e 0x1620acc1730dd5 0x219202cc08d02ae)) (q (w 0x1d4413c8d8104f2 0x1134227871301ee 0x252421a80d105aa 0xbf452b88fd0f76) (w 0xbbc17f80150032 0x16d402c82f5001e 0x9bc5404059807e 0x35e1ab80d6811b))))) (q (q (q (q (w 0x2b120abc06f11a5 0x28bc0c941b9807e 0x89e67a89cc8397 0x12f2140c35712dd) (w 0x25a14fc3b30302 0x351c40342ad80de 0xbfe5af8ac885b3 0x2f2203ac1bf00e9)) (q (w 0x6fc27f431d807e 0xfc66d43238656 0x12601f80488657 0x2982197c1e3031d) (w 0x12f21a1c3f307f2 0x288a1bac3b302f6 0x1dac2344383807e 0x9a21c9c03f06ae))) (q (q (w 0xd0c32b4397884a 0x20121a1c05914c2 0x327c57b43999336 0xfc20d439b969a) (w 0xf2e01f846c875b 0x11a21eec03f08d5 0xfc20f43f3807e 0x102601f842087f3)) (q (w 0x11ba207c03f0839 0xfc1c64411807e 0xe3e01f838e871b 0xe421c5c03f0715) (w 0xfc2fa4391807e 0x106e01f8a20882b 0x218a20ec03f14a5 0xfc56e441f807e)))) (q (q (q (w 0x112e01f88668843 0x180a228c03f0ed9 0xfc36b4463807e 0x11a601f86da88cb) (w 0x1762235c03f10fd 0xfc010446d807e 0xa9e01f82a68043 0x29b2080c03f0201)) (q (w 0xfc54e446f807e 0x11ce01f8d3688e3 0x1a7a23bc03f1311 0xfc1e7447b807e) (w 0x128601f84a0879f 0x21ba252c03f150d 0xfc5fd44a9807e 0x12be01f86d48957))) (q (q (w 0x293226ac03f0d91 0xfc67544f5807e 0x14ae01f8d1689fb 0xcc228dc03f0a35) (w 0xfc3b04331807e 0x156e01f8b268aa7 0x35ea2e7c03f1245 0xfc6c745d7807e)) (q (w 0x179e01f89508bb3 0x14622f5c03f1a85 0xfc6dd4519807e 0x17d633b846a807f) (w 0xfe21a1c9c70685 0xe5c2ae45f78cd6 0x180601b8cb8872f 0x204223dc5f108f5)))))) (q (q (q (q (q (w 0x2cca2f8c35719ee 0x12541cd4603805a 0x18860bf86fe8737 0x18c62dc81210f95) (w 0x59a123c247051d 0x14c020463b81de 0x9bc11780488083 0x1ecc3f7822e8cbb)) (q (w 0x197632e82e2845f 0x90614182410b45 0x1bfa337cc1f0dfd 0x22243cc469182f6) (w 0xca42dc8baa8d3f 0x1bfa194caff0382 0x86c662469f8d3e 0x1a8e078893a8437))) (q (q (w 0x212c352c2c70e89 0x1ae65d385128d53 0x1bfa35dc1dd0405 0x5cc0b146bf80f2) (w 0x4b433d46c18262 0x28ec5f086c782c6 0x39464c867a8d93 0x38433d46cb81c2)) (q (w 0x214c04e46cf81ca 0x22943e5409d822a 0x24d408a46d585aa 0x2a5c2e646d78972) (w 0x112c10586c50ad6 0x15ae20e841f0bce 0x230422d829f0dfd 0x2d2236dc7ef1062)))) (q (q (q (w 0x1b8e16a82bf083e 0x15aa364c6cb0d91 0x2b8437182770876 0xe0c36283b90b96) (w 0x1b5427a820b083e 0x34407387cb0f66 0x47409d88211026 0x284c6be889702ce)) (q (w 0x1ddc3f6882f00de 0x1b243a282c70902 0x1b6c425816b0dfe 0x1b3c51c87988ad7) (w 0x2bd22b5c6ff0ad6 0x239c23446c985be 0x1b560088c708d97 0x15ac3f788311681))) (q (q (w 0x2d7c33d456b8dfe 0x5ac4448ca3016e 0xab236dc7990dfe 0x12b41a686db00c2) (w 0x5b43a28d1d169a 0x5ac2b587230dfe 0x53a156c8310fde 0x1b6c030c061025e)) (q (w 0xab425d8c1f07fa 0x5b437f87451a3a 0x20c40b5856b0e46 0x2cc11542ad8fde) (w 0x2dc33d40b3847e 0x250447d8c848457 0x2f2a11fc17701ce 0x8840c644ad82ea))))) (q (q (q (q (w 0x15ae13582690376 0x32f42b088df1391 0x1d2e0de84fe8db7 0x5a23b0c1bf16c1) (w 0x33c06142b5856a 0x6ec5b040cf87b2 0x1dae2b089c88ec7 0x9aa3b6c2351631)) (q (w 0x3d409b8cbb1806 0x205657188a48f23 0x1042427c3bf0705 0x34647485b877e) (w 0x20c637400d8026 0x7ae0f581ef0012 0xfa42ec30f0721 0x6ac06884eb122e))) (q (q (w 0x13ae11e8d3104d2 0x218e0bd8c1f0975 0x219e24f817f0971 0x21ae0bd837519f5) (w 0x12e2066c0cd0229 0x1f5a437c49f02ea 0x195c1ec487594ae 0x21de02285da8caf)) (q (w 0xf7243ccd5314f5 0xefc204487b877e 0x223e0408d0e90ff 0x224600580f315f9) (w 0x1544455c29508c9 0x22ee108841c9163 0x118a45ec66b0811 0x19ac23548c38c52)))) (q (q (q (w 0x17c62f8838c918b 0xefc467cb9d08d1 0x235e55e846291a3 0x1e3246fc9d108d9) (w 0x23c6ae48cb9196 0x31e063814e91c3 0x33618183450199 0x1692474c2431911)) (q (w 0x11b2123c59f048e 0x107c52148ef930a 0x6d410248f38a5e 0x242e0bc88be920b) (w 0x230414fc45b053d 0x29410b491d9682 0xb8c12b825b058a 0x85e231863f0c52))) (q (q (w 0x18ba48fc1e50405 0x313c20f49238b5e 0x168c2af8694926b 0x9bc18f88110a5e) (w 0x205c49a86c511c6 0x9d438b88e308ba 0xc7e31785af0f4e 0x1b02044c1bf0111)) (q (w 0x1ce4379825b01a2 0x18dc2318a2b0c52 0xc7c4918817083e 0x18bc3d38d2f189e) (w 0x1a562408b40863f 0x9d45158cff0e71 0x18bc3d38d2f0e2e 0x1a52360cc4f0f1a))))))) (q (q (q (q (q (q (w 0x232c288880d0fae 0x1b1431b85170d82 0x107c49186f3102e 0x23dc4084511989e) (w 0x1e3418f81ab0a22 0x196c235431f8c5e 0x18be1ab88de8a23 0x1a5616682cb17ad)) (q (w 0x1ec41df83570821 0x1732360c7a90f4a 0x271c25c47178d96 0xb54452879e8e73) (w 0x1ed44bd87ae8f4f 0x20462888758901b 0x232e1d483a70c95 0xc4c2fbc5f708d5))) (q (q (w 0x238e36e816291bf 0x12ba38bc2bf0e2d 0x14b42d249238ac2 0x211c24487428a5b) (w 0x24de4778524926b 0x332a49dc2770f99 0x74c23b494185c2 0xa9e10882a69287)) (q (w 0x236666588d90241 0x1fa24a5c5ad1671 0x253617482ed0a3e 0x1c5c2e483ef0add) (w 0x15be20f86c5057e 0x26a24a7c17513f9 0x25460898117069a 0x1d324a9c27504b5)))) (q (q (q (w 0x81a4abc2211772 0x255c132896b0562 0x1ffc69287f88563 0x255e3fd88031002) (w 0x34f2158c0f30561 0x25865a68aab02fe 0x15f243fc31310fd 0x207a4b1c8cd06aa)) (q (w 0x25ae4108965978e 0x1e5c3ca8d1f0f1d 0x103a4c1c7990f1a 0x2df24c4c8df124e) (w 0x8244c149958102 0x994158899501a2 0xf3a4c1c22301ee 0x2041d04997874a))) (q (q (w 0x2c742d288cd1786 0x9844c184350f26 0x265407b80150012 0x160a4c1c2650562) (w 0x160e13085a3163a 0x542c183551789 0x13742d789950102 0x260c11184cf09f2)) (q (w 0x7f22c1c2b104ca 0x1bf24c1c1e300fe 0x19a434584e90986 0x20024cdc5d90626) (w 0x1bfc4cd87fb1a3e 0xefc4b5499b8df6 0x16bc296496b8a9e 0xac41328b7c933b))))) (q (q (q (q (w 0x165c051815b0dce 0x267409d8a13002a 0x88c10c82610562 0x168c21a899a8147) (w 0x8644ce85010146 0x160c158813b1426 0x82411180d104c2 0x160c2678009065a)) (q (w 0x88c13282b101ee 0x4ec07b8a130de6 0x28e2dd85b90562 0x178210cccf512d1) (w 0xe5c16442b1968a 0x876141821d0af2 0xb26144845d0b49 0xe5e1968bad0409))) (q (q (w 0x36c1fc4579837a 0x24e45af8c4c8b07 0x59a2cbc08b040a 0x1b9e045889b016e) (w 0x194c3a6888d1b9d 0x1e1409f813b026e 0x22324b4c78305aa 0x21e0b4808713b2)) (q (w 0x14b415c86870f35 0x9940cf81cd056e 0x1e740d581c513ae 0x16e43cb85b50f32) (w 0x7163ca82d50f0a 0x5d43cd88cd118d 0x9bc36d8b1d01d6 0x1e743c4879304ce)))) (q (q (q (w 0x16ec3c785b50f32 0x39c385878d01a2 0x17c0e2836302ca 0x3b444680f70bba) (w 0x1e1404380f30ca6 0xdfc25341c585aa 0x1c2c0e282090146 0x34407b80e70f1a)) (q (w 0x1e643ca84c3010e 0x1e3c2dc87970b6a 0x21e16a87850b76 0x1c2c3cd827f0db5) (w 0x34407380a30f1a 0x6444468d830c32 0x1e2416a87850442 0x2b340688a68838b))) (q (q (w 0x1e7421f827f0db6 0x263c0b443638f32 0x3ac4668ba486ff 0x2c1c3c48793163a) (w 0x194c44683630f36 0x2c8c385837f01da 0xca40e280910f1a 0x1e64267878f010e)) (q (w 0x1e142da85b90b76 0x1de44b4879d05aa 0x21e16b87830f16 0xb5c075cab50f4d) (w 0x2e145c48c86838b 0x1b1465a43638116 0x4741e588ad06ff 0x26b41a883631206)))))) (q (q (q (q (q (w 0x22c5bf88f486c7 0x13ec3e0452d9206 0xb54481852d040a 0x12d227dc08b170a) (w 0x1b644478c170682 0xd8c27d80f7190e 0x50c2df808b170a 0x1d8c43e434196ba)) (q (w 0x1bac4ed8c8706c7 0x2e1416a83410dfa 0x79c49043418116 0x2e1407b8c871926) (w 0x2f40c741e78116 0x2e14490832911ca 0x1042194c9030116 0xefc1a885cb115e))) (q (q (w 0x101469585dd0abe 0x2f405f80b10122 0x16dc3e081411562 0x23343e58d070652) (w 0x12cc25887c50b62 0x240c0b38363023a 0x22c5c282d503ce 0x2f40488c6c8163)) (q (w 0x321c4818b830272 0x2392202c08b170a 0x2ed45c18405017a 0x22c5c28c871206) (w 0x13ee2cb88fa8967 0x12cc296c0110dd6 0x71416a83410162 0x2c61638143010e)))) (q (q (q (w 0x14b21a0c01109f5 0x714259808705aa 0x16dc6c344fb810e 0x2c427d81e706c6) (w 0x21c04581c505aa 0x4ec39840b18286 0x22c16a889b18fa 0x5d41a0873089f7)) (q (w 0x2e1416a8c8709f6 0x21c0e280b10116 0xd8e1b184b28683 0x59c0ba873111f6) (w 0x22c16a80b10682 0xd8a058c087038a 0x16ac20243418116 0x1f3c2d48329176a))) (q (q (w 0x240c36a82d50682 0x1b342ee4329970a 0x2e1464380f31982 0xca41a0c0f70116) (w 0x2c604381c50162 0x2222004c0091b85 0x71404380b10682 0x4dc5bf8b828163)) (q (w 0x71416a87bd0fa6 0xca60b480b1010e 0xca40588979010d 0x2c43de808711f6) (w 0x2df43de432985aa 0x3b43af88f105aa 0x21c0e2832901e6 0x168c40243418162))))) (q (q (q (q (w 0xe621b1c435087e 0x1994280851911d2 0x12241b18b3f09d6 0x335c6af83bf0496) (w 0x16ec0f984c30ff6 0x16e415b88071002 0x6cc13282630b5e 0x248440187ff0682)) (q (w 0x23c409d81e30b6a 0x3b4073875f0e2a 0x1fe419480d101e6 0x71405887bd1b2a) (w 0x15a043c2d5010e 0xe8a058cbd70366 0x9aa0e2c2ef05e2 0x3c421943298146))) (q (q (w 0x1221a0c32507ae 0xca41334363810e 0x101603c86fc8653 0x214259c0f302d1) (w 0x6dc143832889d7 0x13ee2238948836f 0x3692296c13b1b55 0x36bc50745978016)) (q (w 0x1b36005872a8d0f 0x18236ac49f136d 0x23fc043406182e6 0x1b6e00589d88db3) (w 0x2982395c2d51479 0x33d4586476394ae 0x1e1652b8c3c8ef3 0x32331c663010d)))) (q (q (q (w 0x61c14e400d8352 0xa7616a87168353 0x21a066c3490199 0x22c636471797c6) (w 0x1e2e0b98d1c8f13 0xd0a3c9ccf513f5 0x1ec1cf434394ae 0x1e4467c47f9875e)) (q (w 0x223e1418b148f23 0x156a457c1371805 0xc4102455b8b12 0x23a60728aba918f) (w 0x2022478c8810091 0x17c62f8838f1b1a 0x233c4ad896b124d 0x3e4078819891ff))) (q (q (w 0x25a613b841c9293 0x25ae387827f0f99 0x31d24bcc2790895 0x30dc41241cf839e) (w 0x24ee49d879e931f 0xc6e64b831b0721 0x24a439882c70f9d 0x24a618983ac8e63)) (q (w 0x23924cdc1731afd 0x130426685510412 0x41444d44cd8a86 0x32a4425499d9206) (w 0x1ebc06d871e933f 0x16924d1c929081e 0x12c0d449a59376 0x368a0d4c2a30542)))))))) (q (q (q (q (q (q (w 0x100408d49a79976 0x282c1d989608237 0x1b2e365894492c3 0x17362e689750549) (w 0x127c43389fd1361 0x26cc1d78a1492eb 0x15724d4caab18a2 0x2c3c1128c350b36)) (q (w 0xf5c1a086c307f6 0xdfa1a0cb0f044a 0xa2468a437f883e 0xfee2fa85c687af) (w 0x1b4a4d5c3570719 0x4524d7c3130986 0x230208cc119048a 0x91624f873f0e6a))) (q (q (w 0x26c63e287bb1181 0xbe24dcc5a91061 0x9d438c42f986de 0x270e4d7864c9383) (w 0x20244118dbf0e31 0xd8e1c38362938b 0x207c40489af1039 0x31cc27f49c99046)) (q (w 0x1c9448e8700939b 0x1c9641a87f302da 0x51c05082330429 0xaf419840a18bf6) (w 0x36c40af4215824a 0x9fc382423382d6 0x1f2426187c693a3 0x275e5ee87b093a7)))) (q (q (q (w 0x360a4dbcb4d136d 0xa7c4e349d9946a 0x2776042864c93b7 0x277e3ca88890df5) (w 0xc944f1c36916a9 0x9fc2e749e589e2 0x4561f8811493d7 0x27b642082c70e81)) (q (w 0x20644178c9d1015 0x1a405c4d909a6 0x11a2052c235014a 0x349437e48ff91fe) (w 0x19ac20749ef8df6 0x27e60058c5893eb 0x12f208ac3f70229 0x28c24fdccf513c2))) (q (q (w 0xe1625e8b41070a 0x1ce24ffccc70b91 0x19dc1e54739853e 0x24e649c80489403) (w 0xa020e7c1cf09f1 0x1e43964a038d26 0x9f42c68338940b 0x3b4079867e8b1b)) (q (w 0x2a5c1188cec940f 0x16342b085911962 0x1b1414a85350c8e 0x119426a89230d3a) (w 0x1ccc394873d083e 0x1cea118c5610bae 0x131425283bd0b6e 0x8dc54b85e90d06))))) (q (q (q (q (w 0x1ca439e84d51246 0x15842eb87430e66 0x158425485930b1e 0xef620f86b6846f) (w 0x1a8211bc747046e 0x1ce4370458d8a12 0x1a0e39a873f16ee 0x1c1434181810dc1)) (q (w 0x163411883e30882 0x10d420f84d50d6e 0x1d1c2b085bf046e 0x1cfc5a086e08303) (w 0x8c60c084810e6a 0xebc1b880210e6d 0x17a4370864f0c96 0x1ccc394873d1662))) (q (q (w 0x1104235865b0c6e 0x107c35b8cb10886 0xe9425c816b0ac2 0x1204382843f096a) (w 0x274420d84350302 0x1c12010c7470462 0x1a6a0c0c9d10ed6 0x582118c0f501de)) (q (w 0x1a6a11bc12f00de 0x299a1b8c12f025a 0x113425e4441874a 0x8de0b982368887) (w 0x5cc64c8c4302cd 0xfb457e458d80f2 0x2734196800b006a 0x12240dc43ed98e6)))) (q (q (q (w 0x16fc3cb872d125a 0xd415a8afe8c9f 0x6f43a5832d0062 0x22142da87b28063) (w 0x3cc0e5468385ae 0x72e0de84cf18d6 0x133c0e5855711c9 0x132447b87ca8397)) (q (w 0x1a0c16a81bd0396 0x155e3be87988397 0xe1c2bc41cb8396 0x7b46644579810e) (w 0x1a84463832c8d43 0x72c2ab81bd0e96 0x72e04383870d06 0x21c1c386a10061))) (q (q (w 0x21c2dc864e8d07 0x1a0c3c683bf110e 0xcb2327c1cb0a86 0x21c1c384ff0c02) (w 0x7046078c448c03 0x7b407b890704d6 0x150c34188870c9e 0x16e426741c18396)) (q (w 0x72c2a181c1110e 0x1f344c681fe8c9f 0x133435586b70ed6 0xb54695870f077e) (w 0x273c542817704de 0x64a355c543099e 0x1aac43e8a89010a 0x1a844e78bb7150a)))))) (q (q (q (q (q (w 0xbd4267864f037a 0x7060e585430382 0x193e0e08c1910bd 0x217c32787610569) (w 0xcb2327c1c1110a 0x81c01a81e3114e 0x31243a846ab89fe 0x56c35581bf01de)) (q (w 0x22942dc84cf0c9e 0xb5c3d181cb0a86 0x217c0438387110a 0xefc0dc464f8382) (w 0x16e43d8864f063e 0x22146088489058e 0xb5c04381cb0382 0x22940b98c008373))) (q (q (w 0x72e0dc88850383 0x16d4327c4cf0d05 0x2fd40c946ab8b72 0xc54465838a8e53) (w 0x171c09585df0bf2 0xf0434c865b0cee 0x74c34b8c970772 0x1ca4021807f1242)) (q (w 0xd5c63585790982 0x6f404387c90c9e 0xb543dc87c30ea6 0x15e2095c6a11a56) (w 0x36420444c98992 0xf741ac85df062a 0x1abc335867707e6 0x2a140c984cd013e)))) (q (q (q (w 0x1f2c3418aff077e 0x2edc0bb870f0992 0x1ee4695812b139e 0x1a8449886ab0ea6) (w 0x50c04382d5037a 0xd662dc88868257 0x3441c98c15081d 0x5d45ad816300da)) (q (w 0xfcc33986670262 0xd5c443878d077e 0x2a0c40a4393810e 0x1e5c3be87990726) (w 0x4ae095888706b2 0x6e21acc4ad110d 0x194a095c1cb0256 0x36e40b18aa700a2))) (q (q (w 0x4c40ba8b1d16b6 0x2143aa4393910e 0x2b62264c1650c12 0x4bc3aa84cd810a) (w 0x1aac0ba8be50992 0x4ac2408393037a 0x4ae16a81b90396 0x4bc3aa899b0dd5)) (q (w 0x1d520dcc12d05aa 0x5640af41cb8966 0x6e416a81cb01da 0x72e0ba8c6882b3) (w 0x221416a8beb02b1 0x56403f8b5882b3 0x2b5a0acc8850372 0x120432c875902ea))))) (q (q (q (w 0xd5c20489110cd2 0x19ec35a8313077e 0x34407680f31762 0x16d42dc8611010e) (w 0x6e60ac8c490262 0x27720e0c1c102b1 0x6e40ba8b5b18d2 0x4ac0ac81c11892)) (q (w 0xc4418a8a9e82b3 0x3b40798c250c9a 0x172c2b389df01a2 0x22b42fd86c5018a) (w 0xfcc0b685330cf2 0x12241ab871f082a 0x20f441d8927047e 0x1dbc3f389ed0e82))) (w 0x118440787e5104e 0x36540ac812b010e 0x3162dc85b50b7e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(4,1035945575932190859),(6,8412526041763293757582),(9,1026919682631073931),(11,1026919682631073939),(13,80274013634694),(16,9150287690829002162204),(20,114910240563337),(21,109962371203209),(24,73148535500378296238399663),(28,891813343278465159),(31,846824135369716858559388114966),(32,415996215951847647250538913926),(36,1425470),(43,1053944579131539622),(44,1094496220117393614),(48,990878239617589387),(53,32040297801453765893636102),(58,127005338247303),(59,13892706439),(67,639039),(68,1040445325121503367),(70,114857140314784724117061689),(72,118209782366271),(78,37887480772761607317813633261193232520),(80,71946777714169203276126589839881773082),(81,1121499123834839191),(82,2373205349243847972272472986828806),(84,777460802746696892727100358698),(86,11409670206),(88,70730573000523566361731244),(89,133053390676117),(96,534854175943384603354314457224),(98,56524034363513552725827647),(99,66496823744058005826723980),(102,517519691585273118271856623762),(103,329429556983314167756427346892381201023123),(105,85772108693537),(107,4612167954171158978619),(117,12214329398),(128,940939013525403965817992208413),(135,837755302798901281),(138,7859263322892843270280),(140,7969808679346279465096),(141,66801121486515990867157128),(144,1441220604195176480),(147,122407096840672632358789126),(149,127001982361663),(164,37782879880570134352855066),(165,981870490875019297),(169,544757697290793403921059741836),(170,959370085461631116),(171,524948239253372990730749993094),(172,788216254841970751),(187,12416393279),(190,1026927378205712529),(192,930978063257944152151251673116),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,220458792681506),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(212,94904587999884968685109298),(215,161631833481222),(216,161635054706694),(219,1121499123834757255),(225,8523413684433464967302),(226,13893132430),(227,1035927981128999046),(229,12282208403),(231,1117019716349010086),(232,128103306305670),(235,163831125205002),(236,163834346430474),(239,129204361732238),(243,1058459724167897239),(245,70730646913613845308473515),(246,14429921343),(247,1053944578930204810),(248,1053944579064422538),(249,103915594293390),(250,1067481767030939814),(256,96218677100583),(265,11289668611578937106450),(266,50031738830877),(267,20771499876440875151904941404120694816),(268,9187451442788121706641),(269,968375087236817043),(270,9187573047676252905653),(275,1121530463070650568),(276,56826413423925238221193362),(277,8928922272640055427186),(279,8929264564356160307254),(280,1117010915222438008),(281,9150373275167190089761),(283,86321730297995),(284,36272091640017462015500322),(288,1121515066753458342),(290,139103053611036),(291,9187523502580377649304),(317,1441184319908610073),(320,13356005718149586182223),(326,1121523315305160857),(329,136351858475160),(330,3449203),(333,109411734751287555192741939),(334,68726725247035),(335,13490135185),(336,1414163272303001642),(337,1414163272303001626),(338,1414163272302936090),(339,517946396431958042),(342,16241279009),(344,7870515857365382719099762630737952),(346,842269348727013518),(352,11585118260682304167978),(356,136904768413849),(359,76473561164692741804105885),(364,1135020366264647741),(380,14795212040019890470978),(383,1040450275608223879),(396,12027664488512367419398),(397,264948790447315183715521740814),(398,1491118),(399,14362787926),(401,1040455773166362759),(403,136904567079064),(404,1121499123901980838),(405,1523886),(406,8523413693231168536710),(407,7158178969948368552070),(408,32989308600346),(412,34714767393885933318021884050347961804440849514530),(413,13208332681419164295238),(416,8966171580347039801491),(417,69521647338553068435914952),(423,118207634554904),(426,9187505488733436240066),(428,95668048937023),(430,12175256455500821782538),(433,1695918),(434,1058466322848276625),(437,8633995072432229269654),(438,1053962173263995018),(440,1116979029653635192),(441,1053944579802652841),(442,14497161361),(443,8634058125027579117706),(444,113810192146567),(445,7674768884197953249422),(447,563008783467921437),(449,414381199000584218),(450,68916446437354825040666765),(453,1504246261309063238),(454,1504246261309063182),(455,1504246261309030414),(456,1504245711217672206),(457,990892535013679167),(458,74961924229789240857280646),(459,8523413693231168610470),(460,9298276038911934242894),(461,73148535509389344387907741),(462,1695939),(470,1540279456911474758),(478,3088446),(482,12470404365078758055954),(483,282280555275775397087943393298),(485,1558296054712582170),(487,563008784273375294),(488,11585253399457786454071),(491,136905573720217),(492,1089990970954121427),(493,981902380739747986),(494,1558296054712647706),(495,1089990970819895442),(496,1089990970954113170),(502,73148535446330701119840422),(505,1558296054712647754),(508,1540279456911376406),(509,3948017612972643303450),(514,128654605672554),(516,1540278906820018198),(519,1540279456911474710),(520,1558295504352788506),(523,35063091988392191936053318),(525,4612231017210124419128),(526,279253966913945622),(527,3383358),(528,4612208486017445355549),(529,14765719705),(530,119861331779735),(544,136903963369553),(545,136903627767968),(548,9187505488733838868674),(549,544999332492329016),(552,4612231017761222754366),(553,7933005263191407755400),(561,3539006),(562,3440702),(564,3407934),(565,3506238),(566,3473470),(567,1504253408134668358),(568,100953275899619970961244239),(569,3383355),(571,68723436568618),(573,11621863147636018077725),(578,1044962122311327951),(592,4243233078742872473638),(593,8929206035155875692742),(594,522480785270915134),(595,34760233285634986286137366),(596,544999333499174974),(597,827014676003959742973000204302),(598,12550643862),(599,563013732344234046),(603,114359947468889),(607,136903627743435),(610,194620672491619),(611,194621209362531),(612,6862977013326009221178),(613,1135043461982863572),(614,100617059303559),(615,16242262243),(618,4612231017210392854588),(629,100617059254407),(632,69823436044572409723961478),(634,32989308665882),(637,119311441690744),(638,3473467),(643,299613227610234533880162320418),(645,4427691511731091570722),(647,1121523315976298665),(648,2744382),(649,128108541313192),(650,136355079848104),(652,1032479775976032704315389599826),(653,7708172341677700124820318760296474),(661,563008783870550058),(662,102814740168732),(667,9335151508263267696812),(672,26599578134329822517215302),(681,517946946456313882),(682,133605160050835),(683,11677876287),(684,1597584),(685,76171255895747754084253752),(689,1094477526137757862),(693,58639802162356030840946826),(695,921065172587917929112259747892),(696,7626493056676983223133020365422626),(697,921139219441970303187357696050),(698,103367400792108542938767439),(701,68915671629080378624761991),(702,1139547610359202005),(705,12617969311017995788313),(706,7600743172038122463310),(707,7896026202252887867535),(709,85771570913305),(710,7932973746240621781126),(715,8486470650642897944723),(718,15638143161),(723,1121530463204606105),(739,12765628834750780792858),(742,37782916774041237999403034),(743,544992185666748472),(747,563013732277125182),(748,846820508149126327687409426454),(749,14351864145614343323654),(750,8486466158039661658246),(751,163425615864559321056148537350),(752,213311967100962),(753,963869287847886934),(754,14942159955973048975366),(755,544992735422562360),(756,224856839192610),(757,188030850195478),(758,37783396492987540009615416),(759,3481969),(760,827014676889565655717609332750),(761,3547451),(762,2842686),(763,396364600662540310),(765,3547421),(766,3318049),(767,216060746170402),(768,69823804974937639165935679),(769,1089990971020664967),(770,14497218593),(771,222108060123170),(772,96218006110347),(773,3186983),(775,3285287),(777,3186987),(779,2435231450148756340742),(780,118209782169742),(781,3219763),(783,100616052613262),(784,133051712774258),(785,284758551601733291994249576486),(786,3449143),(788,3547447),(789,3383611),(790,3416379),(791,3984978655114472964138),(792,96722994851716648959148064),(793,1035948325181448397),(794,80273610948675),(797,118208238608526),(798,120408805597319),(799,3547457),(800,3187015),(801,1914087023150121030),(802,14647165200672710262850),(803,14942313105852063088706),(804,80273610948709),(805,15052993570294320398402),(806,1035908187906162790),(807,8929278100994103042111),(809,100616992120970),(811,599232500292505204447992463560),(812,3481935),(813,3514703),(814,96722588838731324974399520),(817,36573806468986316895223830),(819,3449175),(821,3514711),(823,8929251068952723341426),(824,3416411),(827,3514715),(829,1089951383434608754),(830,133602676686911),(831,702641815480746012),(834,3383655),(835,824243954093621272),(836,1896081970489475142),(837,3481959),(839,8929264587446643253417),(840,16241664114),(841,3416427),(842,8412566580757211185309),(845,1116972981198831736),(847,16241574002),(849,972895731307700371),(850,1089956880120168509),(851,1117021357562339383),(852,1135040157474242621),(858,1053922586415644778),(860,1049465171444301974),(861,96218878427275),(862,9150675058678522634447),(863,133052652183666),(864,7018293144695921571928420030791706),(865,15705358563),(867,73145915751936266257612914),(868,7707625170971151912696707281076257),(869,563008783467921468),(870,8486488680436113793171),(871,1089955232597753970),(872,1657393389530579024),(873,1612355193965133894),(874,16980246685),(875,65288635807717673672032392),(876,27808651527893742229381134),(877,8486344547653704138899),(878,819741454247182390),(881,309521583517151596751792594978),(882,122408203798455938494070850),(883,113811198836883),(900,684627416971264024),(907,2332742054721546701964535277076506),(914,1139547053219913757),(917,1441184320109936669),(920,138550948626493),(924,68916852364822330620453009),(933,1040455772025577647),(934,95667310641286),(936,819735405792378934),(938,837749804301860922),(941,40213893525859272070707472436092682254),(943,927821796849270862),(944,69822365953250156289835071),(945,8486475169637500305608),(947,981864992377716826),(949,113643639274792352479641625),(950,4316988505100032237578),(952,11585118278274758623261),(954,34760417753075723381891134),(956,9298280542513307295960),(960,1135006073687965820),(962,8597218685024632193230),(964,579425459663930110099156189318),(965,1026939475316678801),(968,7932942225992777425031),(969,76171514204267913856876744),(979,100066296062006),(991,9150548933144977547322),(1020,13893189777),(1029,1666464917665529957),(1030,113648177664763678119362614),(1032,32342566113845914806902846),(1063,4243165518152533000218),(1064,196819561537571),(1065,1026942225639678146),(1066,113813011112078),(1067,819751349784854582),(1068,3449209),(1069,12765664862997775466522),(1070,1504311682250915854),(1072,13087408262),(1073,1026941675548197009),(1074,4685796227187585439156907138277398),(1075,139102717714577),(1076,4464575984982540206105),(1077,1139536064547405969),(1078,1914121657766395974),(1079,16980312221),(1080,1666466566462398514),(1081,9150625517433353994438),(1082,14497112150),(1083,117570471080877648846643206),(1084,8560329705974331457736),(1085,12765664863547799822362),(1086,1058448728514674830),(1087,103367400792108542871592982),(1088,13892968618),(1089,13892968614),(1090,12483739711),(1091,12483674175),(1092,11745280145),(1093,1950125162796302374),(1094,13892731023),(1095,9335174024060367970472),(1096,1089973376687325319),(1097,1044962122311065775),(1098,13960290457),(1099,14429659278),(1100,118208238665881),(1101,113811198836890),(1102,963850593868234838),(1103,11843327642267988451354),(1104,100065155334198),(1105,1134987380043858044),(1106,102816552321087),(1108,3948017612972844769342),(1109,3039294),(1110,3383643),(1111,73147945028910507017642139),(1112,517967838720802866),(1113,1134987379708313724),(1114,837755852756664378),(1115,30226244885683271100694562),(1116,8412710713539755106498),(1117,4243030392569445408790),(1118,1932092074401251350),(1119,9335079435824547496089),(1120,1139536064882999490),(1121,2547774),(1122,2809918),(1124,9187451432891845968025),(1125,15052993570294656000066),(1126,1026937277300465858),(1127,522480784197009458),(1128,4280162589091381624882),(1129,64080595611984007657504902),(1130,9187505483785298264224),(1131,34088887451680),(1132,37783174879837282938126358),(1133,153522398556539472355841482774),(1134,117112150016144),(1135,3800425643785434152982),(1136,37887399680271670017446015595208384655),(1137,6715335505092386275382),(1138,1040432131183337622),(1139,3416445),(1140,96217603448967),(1141,87971266240659),(1142,102815075868819),(1143,2973758),(1144,13892927550),(1145,563013732276879420),(1146,102814740168794),(1147,129205167055014),(1148,96217603424395),(1149,102816082477195),(1150,14430003350),(1151,4908922549543367731301987044016178),(1152,56523739179596072250032191),(1153,113811198787734),(1154,127005338443918),(1155,968376736571383955),(1156,120410952958099),(1157,1139536063943426201),(1158,127005875363982),(1159,3383631),(1160,27808651550416138681237526),(1161,34760011924706101771681818),(1162,1139547611231748312),(1163,2941271),(1164,113813212225696),(1165,1035945575462789254),(1166,1139536063070675089),(1167,129205167054990),(1168,1040432130981970062),(1170,8486484121853924925523),(1172,12618036865563303231567),(1173,1089973374874959933),(1174,138550143320125),(1175,1135035759427665981),(1177,1612355193964904486),(1178,9298212941231439978587),(1179,481939041164967978),(1180,113812003971134),(1181,1116994974383554617),(1182,16711983288),(1183,102816686727315),(1184,11437499272096353886230),(1185,94016633266226),(1186,1711436585058926652),(1187,118761685803158),(1188,7932973750639742083210),(1189,139101912785034),(1190,199027308986435),(1191,14765596829),(1192,4624936620792319960538468557439124),(1193,11437260579115939078166),(1194,102816082665614),(1195,7505090787060779112545627602010162),(1196,2028448957264014187361744988487686),(1197,3416435),(1198,13651153631026661179442),(1199,1117019716349272262),(1200,9187505476085763776657),(1201,76473745605127275305099458),(1202,916146359274931756155043266610),(1203,136349642858551),(1204,544969643463688214),(1205,1116994972370288697),(1206,940910600817258558478303002716),(1207,1630371791766306890),(1208,1117005969499996217),(1209,10335928343),(1210,626471714997487953734813327505),(1211,113810192121991),(1212,4464634531777159290905),(1213,1693419987257720888),(1214,136352528539703),(1215,13651108582383788974135),(1216,9187505489833484738763),(1217,102816082608267),(1218,3481963),(1219,11585073225236054728730),(1220,6937183316949163213664927292571670),(1221,118761685926041),(1223,9298212975317508284491),(1224,1695887),(1225,9298086821201158496334),(1226,932347938948300939),(1227,941321048778670142),(1228,7158178974346951868550),(1230,977394930338185369),(1231,9298249004116675018845),(1232,3449191),(1233,846820506821127387566534443087),(1234,9187523509178924023992),(1235,73450729886136926427529366),(1236,8412683678194806792337),(1237,12322906976431257542670),(1238,114363102478511),(1239,108203325485547936780312655),(1240,1139532215182901306),(1241,1026940026482163906),(1242,1026938926433427591),(1243,1026935077673123997),(1244,16980418674),(1245,1121521666105114818),(1246,100616455241779),(1247,136351858401432),(1248,981868287690743863),(1249,59487618127104029553023029330584461391),(1250,113648177610738079072419930),(1251,1026942225773822146),(1252,7261716727097430492021553269260367),(1253,136903694032953),(1255,129204361674891),(1257,8634112156672665083962),(1258,113813011087535),(1259,8634112154473641828406),(1260,114363102052491),(1261,8412710713538748031121),(1263,15436267622),(1264,8412683686441143943313),(1265,1058459725174530187),(1266,581901641900173301612312649862),(1267,9298280542513307254996),(1268,87971266175115),(1269,544992185666748441),(1270,1135033560404377661),(1271,916146359717779714712833548338),(1272,14497194144),(1273,1117010369090683032),(1274,1932092624492707862),(1275,136905573728361),(1276,8929061901823173116039),(1277,9187451444435107365009),(1278,14765596832),(1279,517291673971229172518380627879780994678818),(1280,1932094823784333338),(1281,15385147566257636859983),(1282,85771638923292),(1283,824244503850336284),(1284,136351656902713),(1285,9187505483784626897053),(1293,11678204043),(1294,12550611091),(1298,11678261401),(1299,2028466290842674116885172300431366),(1300,136903627784342),(1301,11806479191216153165853),(1302,2028466291749516060052333485178886),(1303,11745411211),(1304,1026940025743884441),(1307,1121523315976626377),(1308,96217536315537),(1311,1396146674501828630),(1312,534854176828936409132123234440),(1316,10335993889),(1317,34714700491650171653799959228928220677405621370909),(1320,10335928353),(1322,100615380738099),(1323,14497276099),(1329,116562259992770),(1331,136903963369680),(1333,103375480398456633684475911),(1336,87971266150423),(1337,11745321099),(1338,12550783082),(1339,116010826260627),(1342,1040455772629491847),(1343,118208238592135),(1346,124806851911818),(1348,842273746773524627),(1349,14020088512500852293692),(1352,118209178165311),(1354,14295892128),(1356,1040450275608510671),(1357,1630361895557636173),(1361,14765719633),(1362,134706416558269),(1363,66498742218954119836795020),(1365,13758603409),(1367,127008761258150),(1368,981886983818403975),(1370,12215132214),(1371,133603012305043),(1372,1135040156668993653),(1375,114852565067372739238002739),(1376,968382784086392978),(1383,16617195862012337906097615151594356742),(1384,1666466560019808338),(1385,284758853980834210783664201807),(1387,14765260881),(1389,932341339932147846),(1391,10738581527),(1392,36272091640017462015459362),(1393,118209782218815),(1394,12550783066),(1399,114861825377949682839814200),(1401,37783396502004084039499810),(1403,8929264583050610270409),(1404,10738679823),(1406,8929061901822569136274),(1408,136905573728345),(1409,136905572950073),(1410,8523422700980246069390),(1417,1058460275534569670),(1419,1135044011537080521),(1420,450391852064268298),(1421,1135041812513849533),(1424,111611168825483),(1425,100617260572735),(1431,13355924648406880313355),(1437,873798944500670602),(1438,108209708004949294739537926),(1439,12618090910408166268950),(1440,1026941674339901585),(1441,12618090910408166268998),(1442,114859759342597480827494432),(1445,100616052621459),(1446,1026942224498704541),(1448,9150404814659709632569),(1449,129206240796814),(1450,932356186829086859),(1451,129204361478283),(1452,10537353358),(1453,12550643854),(1455,11745288327),(1456,56523739179593322934091839),(1457,8117409665079062012051),(1458,128106460790951),(1459,544755278406032920444406988938),(1464,873796744135131270),(1466,8634058125027579388042),(1467,9298140916629864972444),(1468,8486470663288824971398),(1472,1040432681274695830),(1473,7158124910807975280774),(1474,13893132463),(1477,118210050654355),(1478,13087727702),(1479,1040455773166624934),(1482,56826413423925238221193367),(1484,111829918476942290041921591),(1485,15369437304),(1487,11437499272096421175334),(1489,8412692696942356586638),(1496,100615448510550),(1497,963870386017198219),(1500,11745247375),(1501,13893034119),(1502,87970997772435),(1507,13651113095330943262770),(1510,127008761045127),(1511,76171477310752275358351477),(1512,837768498281513018),(1513,96218006102151),(1514,120407261913235),(1516,84122774093878),(1517,102814606057614),(1519,101716571013289),(1520,10268844167),(1522,100616455323795),(1524,10268885134),(1525,102266326605882),(1526,995390085313699978),(1528,12282175630),(1529,118209245298823),(1531,12282355847),(1532,12322906976431257542726),(1534,118208238690451),(1535,923341288442667156),(1536,12214992959),(1538,968374534997622918),(1539,824256600088952967),(1540,119858981978175),(1541,16711983319),(1542,968374535937212561),(1543,968374536876736655),(1545,138550679928895),(1547,1135028616763613340),(1549,1135026966354985116),(1550,10738180185),(1551,1026937277300359313),(1552,136355079987368),(1553,113813010899089),(1554,34760011924705551143452694),(1555,7969714099905612644415),(1557,9150548930945954291766),(1558,941364485729673359),(1560,74959009283906837427200087),(1561,117112015798416),(1571,8634058125027780444298),(1572,12550791307),(1573,13087760490),(1576,8412683685894341279904),(1577,8412710713540292042946),(1581,11745189927),(1582,91819959500935),(1583,10334953487),(1584,13208386729564038815782),(1585,9298194954321929101383),(1586,599232500292500697545736077446),(1588,100616052646035),(1589,133602945056915),(1593,16242204843),(1594,1117019716348870822),(1595,788221204657979531),(1596,1135043460975263849),(1597,101167351988371),(1599,96218006077579),(1600,100616052621465),(1601,215507903242246),(1602,7158165463547801387146),(1603,7158160955548516860042),(1605,58639691477378641496719494),(1606,1117025763930816617),(1608,1116991675178483832),(1610,12322888959833724805134),(1611,13355924648408021327914),(1612,10537279627),(1616,1135043461781430389),(1617,96218006110353),(1618,9150625516330956480680),(1619,1026919682631073959),(1621,9150404784419448447030),(1624,1693419988130259000),(1626,1711436585058926621),(1627,102816082436235),(1631,101167351849095),(1633,3689592037711708176390),(1635,62476251402708054862894843431422951458),(1637,11437499272096421175318),(1638,810742502202212376),(1639,3357663246472329019406),(1640,1053941280395296874),(1641,83572481417240),(1642,1026919682631098536),(1644,828762948898177171),(1646,8486484121854260568154),(1647,11744403495),(1648,98967590600848),(1649,544755279439118145865691332752),(1651,1035926881885814886),(1655,1121502972192489625),(1656,136902218285209),(1657,7969934784534362136723),(1658,16711983320),(1662,6863017558368784269427),(1663,102816082534545),(1664,161635054706711),(1665,1914089222441812010),(1666,113811198918795),(1667,129206509232267),(1668,8523413693231168536719),(1669,113811198886023),(1673,1010270902270517682980094640178),(1674,136905573728409),(1677,118761148645521),(1682,111829881547431942942285874),(1683,113811198754843),(1684,117659489394774),(1685,1753174),(1686,8412706208291061620930),(1687,14362001441),(1689,162184676409378),(1690,11745443855),(1692,11745239083),(1693,8929061902373466005673),(1695,9187505488733436133521),(1696,11806461176817912307744),(1700,136351656837177),(1701,7158165463545855164550),(1704,4381525416582647063610353536647314),(1707,8154420235271450837128),(1708,13208332681419566997542),(1709,1053955570891857998),(1712,810742502202245148),(1713,111829881506892948957519927),(1714,113648177664765879021682744),(1715,981883686357368922),(1716,1135035762783133774),(1717,114857251076358489888112700),(1718,69521167673662056447795350),(1722,1040450275608486038),(1723,119310837670039),(1726,120407261847691),(1727,100616052547719),(1730,74961296950422041659637904),(1731,8043618171438351753274),(1733,8486466127797655748697),(1737,127005942538415),(1738,968376736504209471),(1742,129204361502859),(1743,5608467799828595679289),(1744,102816619479187),(1747,8929174493463661822102),(1748,73450656225275166661820566),(1750,986406528176316550),(1752,136351187067000),(1755,1116995522328051832),(1758,203417369329699),(1766,70730204160208885702017159),(1770,10537320590),(1777,9150458859502760444038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e636c8c5f1221 0x19ea0e0c8890dfd 0x70407680f31892 0x16d41ab81b9077e) (w 0x21c06283130912 0x21144fb84ec847f 0x2a2c0d582630abe 0x1a2c47382070b96)) (q (w 0x19a4332807f03c6 0x3b407984090d6a 0x1056043831301a2 0x1054259c8890df9) (w 0x16d411f8843077e 0xb1c24480c50b72 0x10560bd8ca2847f 0x3202276cd950de5))) (q (q (w 0x1824503453382f2 0x280c32a456782c6 0x130c0b4806d0722 0x15e604383570626) (w 0x78c103886d0cd1 0x344503815b0812 0xefc26185670af2 0xc4c11f87430e8a)) (q (w 0x16e42da8159010e 0x56e20a84ed018a 0x4ec2968a07180d 0x9b40dd8900847f) (w 0x159e1898c2489db 0x1ad433d83571762 0x122427680d101e6 0x4dc09d82b3047e)))) (q (q (q (w 0x16d42dc80c502b6 0x3002062c159010e 0x31606288a502f6 0xb540adc17b0dd5) (w 0x1fc0a0423f818a 0x6ac0b1816718d6 0x1f2c331886901a2 0x1f343df896b0bda)) (q (w 0x56439884611b0e 0x8fc5718d2b0626 0x21c09587c7110a 0x16fc06282d50e1e) (w 0x13265a584c88567 0x244c21a87930971 0x5243e485b10f96 0x1f1c5718d2b0626))) (q (q (w 0x16fc264811d010e 0x3fc204414985aa 0x19cc2fd8667028e 0xefc48983dd0cf2) (w 0xacc60d814881ff 0x56439884611b0e 0x31444285bf047e 0x32120a3c2d50256)) (q (w 0xb543dd8ab718fe 0x52644280e702ee 0x10d461380b31645 0x39c5718d2b1226) (w 0x57a059c2d50f96 0x524059811d17d6 0x34ac189814701ce 0x22146c3823f15c6))))) (q (q (q (q (w 0x11840ac80c50f8e 0x2ce095808705aa 0x187c09d8cbf0e99 0x5dc18e88ed1902) (w 0x1e32062c0b3110e 0xe1c1db83bf1ada 0x28940624147810e 0x188c53a40c58166)) (q (w 0x8240d58c650f1a 0x9a413586db197e 0xe1c2308169028e 0x221c3ca831d010e) (w 0xd5c53a41478a86 0xc4c1df81b90293 0x1e540438a910f1a 0x2cc3968489110e))) (q (q (w 0x15e453a41598256 0x5640a381ed0f1a 0x2cc443812b0f2a 0x155a0a3c0b30aae) (w 0xc4c07f41598166 0x7b43c840ff810e 0x1d340ac80ff0f1a 0x51c08e81370276)) (q (w 0x1224062870b02da 0xc742df872d125a 0x2cc443812b0f2a 0x31943018618818b) (w 0xe1c3c680f70b2e 0x150c443831d010e 0x12041c940ff8aae 0x51e06280b3063a)))) (q (q (q (w 0x1e5406881490acd 0x4c42ab80ff010e 0x4ac0598887018a 0x3141ac814708c2) (w 0x1acc2b740b38166 0x11dc2f48547018b 0x261429782c10a42 0x23cc23185f309fa)) (q (w 0x312095c2d5057e 0x34aa062c2d50bd2 0xe2c1d688050d7a 0x19ac32d851d0a8a) (w 0x7c1fc41478a86 0xd741e285e5071e 0x15444b784670156 0xcf4282883f028e))) (q (q (w 0x1fc43bd864b066e 0x11ac335865b1066 0x11a44ad84fd130a 0xb5415f88f307de) (w 0x1f340ea852f053a 0x142a055c6610ca2 0x2ac17b8a9b0986 0xa7427e89850a7e)) (q (w 0x1f3429780c50bd2 0x2ae419877b0c0e 0xf3c46588811009 0x8444c384cf0156) (w 0x31402481d30a86 0x1fc43bd812b0bd2 0xfbc23185f31066 0xa7416a82bf11e6)))))) (q (q (q (q (q (w 0x2ae3e688450a5e 0x13d4068811d0465 0x82c3cd812104b2 0x18a431f80ab04e2) (w 0x1f3415f82d508c6 0x1e6c69c87008157 0x51e0bf89a88257 0x526410899f07f5)) (q (w 0x25d40aa80650a6d 0x127c25d8aab183e 0x9dc090821680cb 0x224c27c87b30356) (w 0xf3c2808c8d0f32 0x145c267882f0eee 0x556231863f1092 0x29fc64c8bfd0cf5))) (q (q (w 0x47c1f383c682b3 0x267c0a488a90bae 0x20bc20381590e8a 0x5ec42580b308c2) (w 0x120c1dc88a8823f 0x12dc2e341498166 0x594068811d1312 0xc4c1c8806d02ce)) (q (w 0x191c34084c709c6 0x5ec08f88130292 0xa041d383a90dfe 0xe9441787ed06ae) (w 0x19dc335865b08c2 0x2cc236898508d6 0x9c0d8411f9096 0x56609b867a8293)))) (q (q (q (w 0x16ec41080b31095 0x57e16a87cb0b5e 0x6e6042807f0cf5 0x1b1a0eac2db0151) (w 0x4bc30442178d9e 0x5c45e982170467 0x31243cc42178f32 0xace5af8798847f)) (q (w 0x1ecc160c27511ad 0x57c36780ed0e46 0x2dc415682b70572 0x8fc33d80b70fde) (w 0xd4461186fe847f 0x210c3cc852f0a46 0x2614425823f03a6 0x16e40af85af08da))) (q (q (w 0x200c297862e85ef 0x8fc0e9884305ee 0x16bc2dd88211096 0x8fe15985b902be) (w 0xe32159c27904b5 0x8ba17bc3a500da 0x57c46b826f04ee 0x1f2c42582bf0f32)) (q (w 0xcde21f8582845f 0x15a19ec2bf0661 0x9a20e6c19d039a 0x188403243598512) (w 0x24aa1aec7ef1062 0x16ac37f835d0b5e 0x8ec472435d8572 0xe8c02f83768477))))) (q (q (q (q (w 0x177402f8c46871f 0xab431843939236 0xea60de8a88874f 0xf1e1028b650741) (w 0x2c4a1eec5ab1095 0x14445fc43ab8756 0x11de0af8aa308cf 0x230423b8d770381)) (q (w 0x13dc401830f0642 0x133c3f78831090a 0x210c40985ad1042 0x30820e0c7990b56) (w 0x21ac46e4321889a 0x11dc187842b0946 0x230441088431006 0x20c43f785ad15ee))) (q (q (w 0x16ac2d781cd0642 0x10ae40981c10f32 0x13c4682805f16a9 0x734190842b064a) (w 0x204c2d787ef0382 0x1e642d584cf179a 0x2784077867a8383 0x16dc57b83b51b3a)) (q (w 0xdf425882ff13ca 0x1e643f7883110a6 0x8bc42442ff9026 0x204c15684bd089a) (w 0x1a442dc82ff0382 0x25141cd86a485ff 0xbfc421846911ce 0x57c3f788310902)))) (q (q (q (w 0xbfe0e0884b1026 0xbfe17f86910971 0x1af40aa811f1005 0xab40af84cf1086) (w 0xbfc22681c11096 0x16ec41085b91026 0xbfc2268849045e 0x47e15688130382)) (q (w 0x55642482ad045d 0xe944db41c18b56 0xf2c023899f071a 0x289c5168129067a) (w 0xc5418883b90782 0x1ddc06d85f7081e 0x20843f78831105e 0x196423286671096))) (q (q (w 0x57c234867108da 0x1ecc15f865c8253 0x1fbc20f86370252 0x212c08f82ad02be) (w 0x23341b089ac8253 0x117439181291006 0x20c421a81c10b56 0xc043e587990fde)) (q (w 0x4a62db836f060e 0x4a6094869113e1 0xffc2d1826f11ad 0x12e425e8b17061a) (w 0xab40af82bf0d22 0x1fbc41889bb0f96 0x55409485ab1096 0x5a2094c5b90b56))))))) (q (q (q (q (q (q (w 0x1e6411f88fb02b2 0x1e64539822a82ab 0x1d1446d872282b3 0x5640b28b5902f2) (w 0x5543e5869f01a2 0x6ac156815f03f6 0x1c8a0aac799037e 0x9dc13a884919e2)) (q (w 0x24aa0acc7ef04de 0x36c3918a1d042e 0x118c314825b11ae 0x6ac0aa82030372) (w 0x47c3cc82ad02be 0x1afc102415582b2 0xc20aac79902aa 0x5543d981bd1106))) (q (q (w 0x133c08f84070f32 0x2d34354411f8252 0x4a63f788311182 0x235c1f1827715c1) (w 0x4a41868b450b96 0x1ddc25c89f10902 0xab43f78831105e 0x57c20f86c50c6e)) (q (w 0x323469f86fe82ab 0x47c3f788310da2 0x1a744218155074a 0x179a0aac15f083e) (w 0x115c4248c8d1412 0x10d408f815f08aa 0x212c46084b90cde 0x93c3f7883102aa)))) (q (q (q (w 0xdfc42541558d22 0x12044608b4d0e8a 0x210c0af87ef1062 0x70634884ba8373) (w 0x1f2a0aac1550372 0x28ac090874519fe 0x9d446b835d1096 0xab43cc829f0e46)) (q (w 0x57c20f863702aa 0xe9c1ee41558dfe 0x57c20f863702b2 0x27ac391415582aa) (w 0x20c44dd8a311092 0x47c41e815f0fde 0x2841514159886a 0x20bc3e5892b024a))) (q (q (w 0x55423185f3055a 0x15f2050c74502be 0x20c437f8c1f08aa 0x235a0dcc11f0fde) (w 0x2474391827f06ba 0x20c40dc88490dfe 0x6e60af82ad0fde 0x124c41085af0141)) (q (w 0x6e425a8481093e 0xc1c24d88628373 0x1fbc41886ff02b2 0x16e442141b98372) (w 0x4a441089450142 0xc0424e84910d8a 0x7042408159083e 0x2860dc884b02be))))) (q (q (q (q (w 0x2840ac83b10dfd 0x1d1431089608143 0x20c42b5826f1456 0x212c15687990fde) (w 0x57c20f86370372 0x8fc0aa87b30dfe 0x5fc65a87448253 0xe9425a84bd0902)) (q (w 0x210c0948c8d079e 0x212c3cc85b9196e 0x107c36280a10372 0x28637f815f023e) (w 0x1f2c0908d3903a9 0x1e6441786ff0142 0x18dc0dc884b055a 0x55423185f3083e))) (q (q (w 0x38c4df40a182be 0x282071c1ef0332 0x16cc050411f8b62 0x5562b088f28253) (w 0x1c3c3868d950e15 0x1b7a0acc2d505ae 0x5660ac8049082a 0x56402d82030e15)) (q (w 0x2224385415999a6 0x5641a7815f8dbe 0x6e624f84b882b3 0x4820e0c2e10b21) (w 0xa02046c2bf011a 0x4b40c741d58986 0x4b43844217825e 0x8be5d982368457)))) (q (q (q (w 0x33211bc5a90141 0x10fc41140cd81ca 0xfe420483bf0e32 0xa7e2da80a0847f) (w 0x1d8a151c5af0f89 0x2cfc18f42ad889a 0x182217fc435089a 0x1745aa4311827a)) (q (w 0x80c03e8700862b 0xcf64c281d48643 0x16ec42680b31045 0xcf4422435d8b5e) (w 0x16e4236884d1046 0xc8440285af0b76 0x16d4050883f06ba 0x22a42e084a4867b))) (q (q (w 0x2cc23689850a3e 0xcec233435d86ae 0x185c30a83170c8a 0x26841ab893703ae) (w 0x2fb45b141d788ca 0x4d416580c9029a 0x117439c40c98346 0xe0c3628abe826b)) (q (w 0x179a0a6c41f09ea 0x1f3a165c50905c2 0x4406543178166 0x54c1c08ce300d2) (w 0x83c24189fe82a7 0xd862b084a48677 0x14d4257437d877e 0x9c40d4437f890e)))))) (q (q (q (q (q (w 0x29c420e41a98422 0xb541538211023a 0xe6e1e980a08707 0x132a1d3c55d0141) (w 0x150c26743b98a86 0xf2e2a183de8783 0xf821e7c54307b1 0x150c2de43d38a86)) (q (w 0x88e11180a087b3 0x2821eec5770141 0x150c4f34225844a 0xf8633e80a087bf) (w 0x2c5a1ffcab70141 0x150c57e442b8a86 0x11de2a18b1a88af 0x2a92241c5430ef1))) (q (q (w 0x150c55c44858a86 0x128e2a18ca0893b 0x282257c543179d 0x150c63944b18ac6) (w 0x131e2a1875a896f 0x34ea265c5430ab5 0x150c45744cf8a86 0xfe2a1803e89e3)) (q (w 0x28227bc5431b4d 0x150c632450b9b52 0x14d62a1868e8a47 0x28202cc0590141) (w 0x150c3c945378aaa 0xe662a183988a8f 0x195a2aac5431121 0x245405045578a86)))) (q (q (q (w 0x33e2a180ce8ab7 0x2822aec54312ad 0xd04050421d843a 0x158e4d380a08683) (w 0x23fa2b7c5430c9d 0x150c40545778a86 0x15f62a189f88af3 0xfb2018c5430061)) (q (w 0x31ac05043ed8a86 0x150e4ed8b408143 0x2c15a80371581 0x2cc609403781ea) (w 0x23741e542b59812 0xde04280368797 0x1eda2c1c4c3192d 0x211a2cbc7a90166))) (q (q (w 0xfea2d4c81f0166 0x235a1fdc0b30912 0xfec45945b182da 0x16e43af86b50b5e) (w 0x4ec29688f515b6 0x16ce01b811d026e 0x2d640ba82f70975 0x171c1fd84810cfe)) (q (w 0x5cc00d42f786ae 0xdc2d98bb902ca 0x16d658c893682e7 0x22a42e585690a8a) (w 0x19fc16384890246 0x16bc45982f702e6 0x1b1432485b30532 0x11ac33b865b083e))))) (q (q (q (q (w 0x2b6c3af835705ae 0x16ec3b34173806e 0x5ce14f803702e6 0xdc0b985b90d69) (w 0x3bc202816882e7 0xbde2dc81730b66 0xd5c2408cb50e75 0x1b423883910882)) (q (w 0x1016218830f02d2 0x110616b82d90581 0x11041c88405131d 0x11340ac8431061e) (w 0x1b40b5817902ea 0x16bc2dd851702d2 0x11ac32d841f0d8a 0x10160778b8b05ae))) (q (q (w 0x11064b883990b21 0x10d44c7885d0861 0x1adc2c885e70ac2 0x145c235865b083e) (w 0x15141de84408a8b 0x14042028db104ee 0x5a4036890305ae 0x3bc2d7829f0b76)) (q (w 0x1bc21dec5b3049e 0x3bc0b480791206 0x14fc23844058b66 0x10d424e844a8883) (w 0x1514235865b0882 0x1e403682d7080a 0x16bc14f85bb02d2 0xf7a202c5b301de)))) (q (q (q (w 0x36c4226842f079a 0xa7c0b484050883 0xef42d980ef0b5e 0x101413b8440880b) (w 0x5a414f85af077a 0x5cc17b85b301de 0xbde602875082e7 0xef607785b310ad)) (q (w 0x7ec15b82b911ad 0x36541108a8904de 0x5a40b583bd120e 0x5cc17b80ef1716) (w 0xde62485b3006e 0x1224161851b0549 0x11ec3b84173824a 0xa9603f8b568443))) (q (q (w 0x162c33f8a731945 0x3bc0b5815902da 0x13ea161c0f501d2 0xbf452b843510ca) (w 0x9d400d858d05de 0xb0c119834f0326 0x5ac06880ef01ea 0x5ac5fe8bb88587)) (q (w 0x10bc05f8bb8877b 0xef42c58159089e 0xb0c0b1816700f2 0x23e40c642c382d6) (w 0x96a1decbf311fa 0x23e406884059186 0x28bc0d582d714e6 0x230c62d825c8883)))))))) (q (q (q (q (q (q (q (w 0x9d4384870f0422 0x3a407780d10646 0x11ee01b80f7110a 0x11ec22088bb0ea9) (w 0x221407780d10646 0x340a191c03701ee 0x2004220c46d0986 0x148223dc0870ffe)) (q (w 0x11b44c2862f19ba 0x146e13b8b9e893b 0x14863de862f0f81 0x1e3a29fc62f0f49) (w 0x15163ce80490166 0xc5e16a83170f81 0x1ec22b4c4311a55 0x12843a0453f8a7e))) (q (q (w 0x12843e3458b8e86 0x16bc195458d8f92 0x16ac2d780568b67 0x1ea410889688b7b) (w 0x1f0416a82371046 0x7fa2e0c5ad0b5e 0x16bc1318a2f01c6 0x322a071cb5f0b56)) (q (w 0x140c63081ab145e 0x2d7c0718d93103a 0x11b4345881f0fb6 0xb542d582371046) (w 0x17042d685af0f82 0x38e2d7832b01a2 0x104c2a889bd0b81 0xc3c2188d2b0816)))) (q (q (q (w 0x130c2e786d3086a 0x207c1e081cf103a 0x11a44ad846d0d16 0xb542d582371046) (w 0x38c2d685af0f82 0x140c63041cf84de 0x124652881d0817 0x6ac0e48b9f0f52)) (q (w 0x207c1e0826f039e 0x11b434584630c52 0xb542d582371046 0x73e2d685af0f82) (w 0x1ea2209c1bd0655 0x102c40e84130a36 0x118c314881f0356 0x8dc411846d0d16))) (q (q (w 0x16bc3e082d50b56 0x222c231451b8b5a 0x1ea410882d51046 0x73c071851b04d6) (w 0x16b42d787c1046e 0x103418785688baf 0x173c3698551086a 0xcaa2b4c2370986)) (q (w 0x207463a84f9039a 0x8442eb82530ad2 0x146c13587a90b82 0x1a2c4ad80e3039e) (w 0xf04411846d08d2 0xb542d5881f046e 0x38e2d685af0f82 0x183415082bb0bfd))))) (q (q (q (q (w 0x1d940ff81b103a6 0x118c2f982111032 0x1240d584e3046e 0x16b42d787c105aa) (w 0x8445cf82590046 0xb5411b84630c52 0x6c62d685af0f82 0x27040e7ca390de9)) (q (w 0x16bc19580d10b5a 0x74c16d82a08a37 0x16b42d787c103fe 0x146c12e81ab0092) (w 0x17cc31482110362 0x1f0416a823708c6 0x1220d8c5ad0b5e 0x168c1a58513039a))) (q (q (w 0x25942af80e30b42 0x256c10881b1103a 0x1f0416a85ab08d2 0x146e11b85ad0b5e) (w 0x1ae427484191a55 0x34aa2b4c0d10a02 0xedc18784190866 0xbe432f441981a2)) (q (w 0xbe669583c50892 0xbe406d81cf0e31 0x167c20c84e90a0a 0x29c02483730ad2) (w 0x146c137825901a2 0x25942a8855f07ce 0x256c0d8881d0986 0x11b423486290d16)))) (q (q (q (w 0x206c11b821108c6 0x207c3ed88190fb2 0x16bc3e082d50b56 0x344a0d8c0e30b5a) (w 0x1bd20e7c27b0bd2 0x5ac0b6873b12c2 0xa2438c81cf05f3 0x16fc4b2855f0b42)) (q (w 0x1f6c40c87651036 0x130c2c485af0f82 0x16b42d5881f046e 0x1f6c40d82f8839f) (w 0xa6c46b42f98e32 0xa6e16a846d130a 0x16b417c80e706b1 0x34ac1dd864686b3))) (q (q (w 0x181c4d2844d06de 0x16942d0855f094a 0x83c1ac829b04de 0x140428281cf0412) (w 0x20643b287d91036 0x6c43d480e30fb6 0x11cc31b881f0986 0x16ac11b846912b6)) (q (w 0x16b42d787c105aa 0xa6e0cf888e839f 0x1c6417c827b1985 0x9c14d8cfd0512) (w 0x73c63084e90356 0x130c23686370d16 0x1d9411b84e308e6 0xb542d5881f1032)))))) (q (q (q (q (q (w 0x1ea407185af0f82 0x1cea0e7c5ad0362 0xaf402481f5059e 0xb543ed85ab11ae) (w 0x16642d685af0f82 0xa2417c8aaf09f2 0x14d407182831ace 0x16bc0d887a904de)) (q (w 0x20742d582370782 0x16bc20985ad039e 0x73c40e81b10f52 0x16bc20941f58b5a) (w 0x73c40e81b10f52 0x17dc69542cf8b5a 0x3441208435084e 0x13fc1358cfd061e))) (q (q (w 0x73c40e81f5059e 0xb5407181b10f52 0xf042d685af0f82 0x11aa0d8c5ab046e) (w 0xc3c5a1866b0c02 0x10d42d583c109fe 0x73e0d88d2b046e 0x19ac0e7888508d5)) (q (w 0xf0427f830f1686 0x16bc69584350b56 0x144a0e7c2370362 0x16ac2d7834b039a) (w 0x1abc3358574839b 0x274c252854b010e 0x275a0fac3bf0f8e 0xb5425285770422)))) (q (q (q (w 0x157c2bf81f519fa 0xefc2d685ab0b5e 0x73419541f5846e 0x6c40e781f50b42) (w 0x7362d78d2b086a 0x1ef4481831516e9 0x2d0c18787c70eea 0x73e1df840f01a2)) (q (w 0x2e7c273845d0e3d 0x18941378d6301b6 0x103c5a18465052a 0x8dc1df846b0cd6) (w 0x22020facd2b086a 0x16b42d588a1071e 0xc3c3d787750f4a 0x8dc235866b1686))) (q (q (w 0x19ac2d981cf03ea 0x16ac21a81b108d6 0x16b411b85af1a56 0x81403c86fa839f) (w 0x1dd4481880083eb 0x2f42d581f50986 0x8242a885af08ae 0xefc20780d104da)) (q (w 0xa540e7832b046e 0x10d423584650cd6 0x13e40d885af1a56 0x8dc1e081cd0b3a) (w 0x14e432140bd8b56 0x24a418985410cd2 0x1f1c4e98ad306ae 0x2f416a80870f92))))) (q (q (q (q (w 0xefc0e6859d09f2 0x8dc1e085af1a56 0x113421a81b10b56 0x2f845ec88e2817b) (w 0x282420d41cd9932 0x213a0e7c7b50f6e 0x16bc3cf41f5824a 0x16ec2cb424185aa)) (q (w 0xdc02442418482 0x16c217cc0eb059f 0x113422781591412 0x1e7c39782bd01d6) (w 0x247437442f985f2 0x1ba44448048862b 0x11ac3358b3f01a2 0xbe43d4831f086a))) (q (q (w 0x1ba21a5c5ad01d6 0xdce248835990c6 0x1e8c3d689bb08aa 0x11ac3358b3f0f52) (w 0xbe418f80eb086a 0x1e8c3d68372878b 0x176c0b582b086e7 0x213c08e812302c6)) (q (w 0x3641b987a90912 0x115422e870d01aa 0x1eac1e280d11376 0x1e8c3d687a10e9e) (w 0x107c36286370e5e 0xbe418f834b0f6e 0x122c66340d981d6 0xb1c13e8a8b0b92)))) (q (q (q (w 0x1b1439787a10e9e 0xc7c655841f0d6e 0x3643da841b05f2 0x10d4075834b0f6e) (w 0x3ae0bc8a0881b3 0x1e8c3d6817d0dd1 0xe04553412381b2 0x23845b342b1861a)) (q (w 0xc1c22383fd1766 0x12ec5ac81630562 0x5d40998495129e 0x144047806885f3) (w 0x53c0a8816103ee 0x2b3c4bb87a480a3 0x14408e86dd10b6 0x103c01280d101aa))) (q (q (w 0xefc3358677075a 0x111c1fe831f08d6 0x1d3c3d5830707c6 0x1ea438687a7086a) (w 0x1eb43d1812305f2 0x9606c81750976 0xd62028c8c5167d 0x963d187ad004a)) (q (w 0x214c24f8a0b039d 0x1e8c3d68123004a 0x3640ba87a7086a 0x10b405a80c0804b) (w 0x125c19f834908a6 0x3a4429886f1182 0x23e0b6872e80d3 0x2d63d187ad0629))))))) (q (q (q (q (q (q (w 0x1c32060cca30f05 0x8da047c0b5011e 0x1ba40478867004a 0x4441c2809c811f) (w 0x2d04429810b021a 0x30204ec7a30f5a 0x2f64037809500a6 0x2745bb8b411aae)) (q (w 0x1c343d687a30a86 0x1ba40b5808f02da 0x28e43c1409d8e5e 0x1c3404e8107016b) (w 0x27639786e902da 0x306183840112a1 0x294402d82030f05 0x2a54060802917b2))) (q (q (w 0x1eb40b587a31682 0x1c34374803b013a 0x2d2014c72f02da 0x5ac0148b770212) (w 0x1eb437487a30a86 0x23c397816d0e1a 0x1d445de81128053 0x5ac037807317b2)) (q (w 0x1cbc374816d0e1a 0x307a05ac029013a 0x25a060c8530236 0xa405a80c1070a) (w 0x1c343748b41013a 0x1e8c3d6872f02da 0x5ac0e6402982d6 0x26da04ec6e90052)))) (q (q (q (w 0x12205ac7a30f5a 0x14fc25581d31a6a 0x112c32d8af3023e 0xbe43d482cb08d6) (w 0x1e9c3d0874f1412 0x10d404e808f0f6e 0x1ed41d783a5004a 0x1eb43d1816b12c2)) (q (w 0x253c05a409d8052 0x1b2204ec029013a 0x1edc3d0874f0f56 0x107c36287b5011e) (w 0x12045a6833308b2 0x1e9c3d187ad013a 0x276374802902d6 0x1e8c3d6878b0dd1))) (q (q (w 0xa7a014c09d0052 0x1eb43d1878b004a 0x1adc504880c813b 0x21ca05ac7a7083e) (w 0x119c140830f0982 0x30409487a88183 0x261405a811f0f62 0x1e9c3d687b709fa)) (q (w 0x8dc3cf87a5004a 0xe941a283af013a 0x5fc4b0817d1856 0x1e8c3c58025028e) (w 0x35c3d2409d8f5a 0x1ec4117836d0ff2 0x1ea424f87b7023e 0x27425d8481092a))))) (q (q (q (q (w 0x51c555878b004a 0x5fc3d687a302fa 0x27414f879e813b 0x1eb43d1878b004a) (w 0x8d4003409d8dd2 0x16624a8058800f 0x1d1a05ac12b0541 0x156418640c18e4a)) (q (w 0x9142ea40d78936 0x1cd40b6871281b3 0x1cac15e889e820f 0x207c3a187c9024a) (w 0x42e0ee8d048213 0x43612c8d0104ad 0x44638e816d0e7d 0x1e4502816d0e15))) (q (q (w 0xd3460f816b0136 0x34c083811110d6 0x41c24b81111182 0x16f418e409b893e) (w 0x38436b81628227 0xa140e481128237 0x35c22d803d1482 0x26c0b58ce10342)) (q (w 0x182418e403d892e 0x12040d8884f023a 0x3840cd80691a5e 0x39c04782d705f6) (w 0x5ac1a4811901ca 0x69c06b845b112a 0xf604d803d092e 0x1a60d1811b0331)))) (q (q (q (w 0x1aea047c00b0199 0x23c034832b00fe 0x116c44a83490b5e 0x68c0d280d705f6) (w 0x125c04d816b007a 0xeec1f784a4807b 0x74c100825680d3 0x18944c382a705ba)) (q (w 0x844234862d08ca 0x3361f883ce811f 0x35e18284dd10f1 0xf02089c51510f1) (w 0xabc490411983ca 0x25f43a8411b91ca 0x21f41e041238336 0x51e0c9832c8257))) (q (q (w 0x81a06bc4db01ad 0x51a0a7c085037e 0x79443e814f111a 0x1ad41ab875e828f) (w 0x47409b88f510b6 0x8fa0b0c5f502a3 0x96c313866b0b76 0x5a45ed80d11412)) (q (w 0x1ed41908db7065e 0xe1c043808b170a 0x91c21a85f682fb 0x22f423541c9836a) (w 0x5a406881c8839b 0x21c045813717b6 0x726279830f070e 0x18244ce81030b49)))))) (q (q (q (q (q (w 0x2b6c47d813b1766 0xc3c279817d0392 0x220c0d583c114fa 0x31242dd83768207) (w 0x22c48f808b0206 0x2cec1d4832e8207 0x6f45dd8921132a 0x8fa0bec08b170a)) (q (w 0x16ec5ba830f118a 0x16245ed8387010e 0x5a400885b901a2 0xc7c081808b026e) (w 0x46453e410382fa 0x312456d41198112 0x5a2081c1030232 0xcb208cc76102c2))) (q (q (w 0x40c0ff81e50782 0x5543c0417d810a 0xadc10f8bb88393 0x16ec15a85b902c2) (w 0xc7c0fd807f010a 0x1444e041cf837a 0x30c06880e104b6 0x10d406686ef031a)) (q (w 0x119431285a30dd2 0x92418f81ab02c2 0x92c11e85bb056a 0x28740c040cd8486) (w 0x119442c84d50912 0x60450e89c48303 0x119442c87030ac2 0x36c45dc82b5063e)))) (q (q (q (w 0x1a542dd85b9019a 0x35c65381cf0572 0x1e40be81b5037a 0x16bc081808500fe) (w 0x28245ed8122819b 0x5f615582028247 0x33420c0c5bb0569 0x1e0464885b902aa)) (q (w 0x235a0dac181120a 0x6fc091816114a2 0x6d40c082051892 0x6d62dc831f0206) (w 0x73e0d584050ea1 0x9341dc83030225 0x2f6c10f80af0526 0x46409180d1039e))) (q (q (w 0x16e41e08181063e 0x2eca057c1bf033e 0x23ec09d860902f2 0x1cfa057c205015e) (w 0x1e0400682c716b6 0x5f40da80af120a 0x2be2d780cd0206 0x44e0df88fb0231)) (q (w 0x46631785c51151 0x48e3d489c104b5 0x24ba0becb5b05b1 0x254c393419f96b6) (w 0x4640cf41b58f6e 0x48c0da83bf02fa 0x6ac18f84650c4a 0x16ec0b2817901a2))))) (q (q (q (q (w 0x6fc0c081610226 0x9743a84119863e 0x74c15b8209043e 0x119431281610232) (w 0x3440df81ab0302 0x22da08cc31f0226 0x153c1f483350312 0xefc02885cb0812)) (q (w 0x2f6c1b78123036a 0x199c312818d061a 0x11a44738465052a 0x23cc3fb417d8356) (w 0x157c2c0817d1896 0x8b446b826f0b46 0x5f60b0816502d6 0x10d408280510245))) (q (q (w 0x41606884650c4a 0xf7a08cc2b90231 0x4640be83030a1a 0x5942dd8579020a) (w 0x3442f58c4902c2 0x8140d581bf0226 0x143c3338295001a 0x60418f83c108ca)) (q (w 0x2bc48f810301ae 0xc206bc0cd0b5e 0x33406b81bd0256 0x16ec2a240d78206) (w 0x35e2d780d70207 0x41609c813d0ea9 0x232089c48910f5 0x22b4655863f0d8a)))) (q (q (q (w 0x122408984210cf2 0x378c01784568227 0xbe07e86870c3e 0x154c42785c3119d) (w 0x206a08cc211077e 0x9cc19c412380a2 0x12a465884370876 0x140c3ef876909a2)) (q (w 0x17bc23488e710b2 0x1102095c46508da 0x326446941618a5e 0x2cc2d7883882fb) (w 0x16ec16a87c51036 0xdaa0c0c2d50f8a 0x1e24091805d01a2 0x22c5dd84350bba))) (q (q (w 0x128c1ae87fd07be 0xefc25285af0f02 0x20b42f18ce70986 0x69c2dc80371126) (w 0xc2c18481a50342 0x136c14f881b09ba 0x1c74240842280bb 0x60402e80488313)) (q (w 0x3384039815680bb 0x5ac088816718d2 0xc1409188d701a2 0x6843f1830b0612) (w 0x1ce0c081a5034e 0x444634817d19c1 0x68418281a702d6 0x1f8c1858309034a))))))))) (q (q (q (q (q (q (q (q (w 0x69403985e28247 0x13841eb81a1034e 0x24f41378cf5086a 0xaf406c883880e7) (w 0x138418282b9057e 0x35fc0c840d989be 0x32c0a983a700c2 0x5d463484bb07b6)) (q (w 0x69427084db034e 0x5ca030c7e30616 0x18e431588ad11ce 0x1cfc0888a2b0c6e) (w 0x120436541538302 0x47c416815300c2 0x1cc4dc878105a6 0x13841eb893d04de))) (q (q (w 0x1f1406c881b0302 0x6840d381a500ba 0x12ec284899680c3 0x15b439f8175116e) (w 0x12041f784870912 0x47c41686cb11e6 0x1da426889b90f02 0x36440d81810fbe)) (q (w 0x1ce0d281a70342 0x117c640812f005d 0x50c0ba8c6910de 0xbe3f1830b060a) (w 0xb440fa84810ba9 0x13841ec802f0e7e 0x178c40d818109be 0x69c0d081a500e6)))) (q (q (q (w 0x1743e28061106a 0x239c19d402f8a2e 0x11a426a88cf10b2 0x6043ef876908ca) (w 0x16ac3c084af077e 0x1cc06c802f105a 0x1743e28061106a 0x6840d381a50bc6)) (q (w 0x222437c402f9036 0xbc07b81810092 0x17614f87c4805f 0x2d42030c1c91059) (w 0x6840d3826f127a 0x117467a412f834a 0x1cc02e4153864e 0x1760178153106a))) (q (q (w 0x474039c0d11491 0x3642a98ccb11ae 0x1eb42318629025e 0x6220abc181005e) (w 0x106c3b58519086a 0x16e43c084af105a 0x4bc0ab87c50b5e 0x20d4232885908d2)) (q (w 0xefc0c0802f02a6 0x69c0d285e300ba 0x1f1202ec81b0342 0x1740c082cf02ae) (w 0x29fc10b820282af 0x1f8c0248079082a 0x1be40ba805d0302 0x1cac151883882fb))))) (q (q (q (q (w 0x118c31f812f1456 0x5f439f8181005e 0x3a429b8d508313 0x5ec0c48111089e) (w 0x1740ab817d0df2 0x69c0d082910616 0x182017c02f02a6 0x1f1406c85b70b5a)) (q (w 0x6040d281a70342 0xbc0948c0b106a 0x235a02ec02f0b76 0x4bc0c087c501b2) (w 0x18601785bb049e 0x1ff2088c5bb005d 0x24cc416831306ca 0x6ac6708b9b0816))) (q (q (w 0x119413789a119fa 0x136c4498ce711ae 0x1eb4017818109ba 0x178c3e280d900c2) (w 0x6840d381a500ba 0x4a40c080490222 0x10d42c7405d805e 0x1a410784b90a0e)) (q (w 0x2a2c2a684811536 0x48c1648835095e 0x1f143c084c301b2 0x16b4094863d105a) (w 0x1da426e85b70b76 0x1740b5802f0fbe 0x1a4c232829510b2 0x178c0c0846911ce)))) (q (q (q (w 0x1860d081a7034a 0x4a40c085610255 0x1843d68153106a 0x178c01785ad0f02) (w 0x1860d081a7034a 0x6ac5cf80af0f89 0x4bc0a984f90252 0x18441488930f5a)) (q (w 0xbc0d284dd09b6 0x1860c084650c4a 0x1eb402e82c31051 0x21640978cb10302) (w 0x4a4257818108ca 0xbc2d681a5034e 0x18460588350342 0x339c28181c080d3))) (q (q (w 0x12bc41a80691126 0x216403081291816 0x68426e84db08ca 0x1740c081a5034e) (w 0x604024802f0b5a 0x17607c857c805f 0xf4a030c0d11111 0x3292034c29f0b76)) (q (w 0xcc68540d98a6a 0x19dc208403386c6 0xe1c043893881f3 0x48e03e801a8223) (w 0x21c095cadb0091 0x54e05d812f870e 0x81408581bd03d5 0x79c034808b1102)))))) (q (q (q (q (q (w 0x2ec179808b1706 0x89a034c0f701e6 0x10941ed830307ea 0x1a402441578176) (w 0x23c2034c387010e 0x17c0bec387010e 0x54e07a81528303 0x2041c380870159)) (q (w 0x2060a9805f02a6 0xe1c0438d0b0091 0x2ec01980fa815b 0xf6a019c0690102) (w 0x4aa040c30706be 0x2ec1c3808706d2 0xdb207dc03301ca 0xcc07480810302))) (q (q (w 0x4aa040c0fb0176 0xcc072808106ce 0xce05d8387010e 0x122040c21112b9) (w 0xcc1c3808713aa 0x10a40e6831e8067 0xe1c0438033061e 0xce03483b701a2)) (q (w 0xe9a034c1710465 0xc3205dc11f0d86 0xbc45f40e5805e 0x4ae01788c081f7) (w 0x21ca0a9c02f1365 0xbc4dd4181805e 0x5e01780168313 0xd52009c02f0025)))) (q (q (q (w 0xbc4da419f805e 0x6960178b048343 0x307a0d3c02f1745 0xbc45c41b5805e) (w 0x726017857a8383 0x282a0e7c02f1681 0xbc66a41dd805e 0x7d6017850a83d7)) (q (w 0x271a0fbc02f1301 0xbc5a641ff805e 0x36017800c841f 0x1e2a10bc02f10d5) (w 0xbc431421f805e 0x8be0178342845b 0x314211ec02f0d29 0xbc4854243805e))) (q (q (w 0x2c601780b0848b 0x2692123c02f12c5 0xbc4b04249805e 0x9660178d2c849b) (w 0x192139c02f136d 0xbc2a14065805e 0x4d601781348503 0xac2142c02f11a9)) (q (w 0xbc17c4293805e 0xbe0178c528543 0x8e2151c0db0565 0x23cc36588d707de) (w 0xa0c0e483288473 0xcc6ba41c98346 0x34d41c842ab9532 0x11ac49b865b03a6))))) (q (q (q (q (w 0xac617682e905ce 0xace17582ed12fd 0xbac1748d270821 0xbac1768360856b) (w 0xace45582b2858f 0x18d2164c44d0555 0x1fa415a82a501de 0x1f6423589370cee)) (q (w 0x68410181d30252 0x1e1c17682e90116 0xb3e1c381a1810e 0x73433b80d10569) (w 0x21c17582e708d6 0x1f543ec82b5870e 0x732168c787059e 0xbac173890301a2))) (q (q (w 0xb3c3ea8387010e 0x5ac39542d38f0e 0x344277816704a6 0x118c0e689a10c7e) (w 0x4fc39987b908ca 0x22c16882d30266 0x1f9417582ed05ce 0x1f541c380870f0e)) (q (w 0x1f43764253859e 0x16e42da87e880fb 0x119414a8551041a 0x1f7417682e90532) (w 0xe1c04382eb0006 0xb3c15987b8859f 0x94e1c3808704a6 0x17aa159c2d50565)))) (q (q (q (w 0x1fd2030c78700c2 0x299c2ad8481053a 0x14e43768061089a 0xe2c3f88501074a) (w 0x268432c86d309d2 0xb9c232846d0cce 0x94c3e882ed05d2 0x1ee43f282b305aa)) (q (w 0x14e443e894c80c3 0xe441c581ab00da 0x19644c284e909de 0xb9c232846d1342) (w 0x1f943c382ed05d2 0xb5c03082530fa2 0x94e16b846a80c3 0x74c0448d050c69))) (q (q (w 0xba42dc87e9126e 0x1e1c03082d705da 0x22415987b88113 0x4e420887d88113) (w 0x17ac0688903023a 0x19ac3c382eb05d2 0x69214ec2530cee 0x186030829d01de)) (q (w 0x1820d2c3ab02a5 0x186044878700fa 0x1e1c16b82b10fd1 0x1ee448f80610fa2) (w 0x1f441c882b300da 0x1e1c17482e700c2 0x1cca030c2530cb6 0x1f608e812516b2))))))) (q (q (q (q (q (q (w 0x22617582e90822 0x1fd2129c061023d 0x261414ec96f046e 0x18412987e908da) (w 0x18616b82ed05d2 0x1f6414f82b50655 0x94e3e887d50252 0xbb4174829d0fd1)) (q (w 0xac608f8340853b 0x68612981a10fa1 0x1ee4094807d0fb1 0x47c14e407d853e) (w 0x1f42088675130a 0x4a43ec82eb05d2 0x18d41198a1a80fb 0x5d40b18c6901e6))) (q (q (w 0x10440928733023a 0xe4432a867105d6 0xb9c0d0807d00da 0x1ee409487d905d2) (w 0x1f603087a1053e 0x1f417582ed1161 0x3dc4fd86ec8343 0x5ac03087a1089a)) (q (w 0xb9c344846484a7 0x23ec31a429d85da 0x5e40738a1d17a6 0x1e8416a87b90f0e) (w 0x186c10942b380c2 0x15440d785650c1a 0x1a2c4ad84ef0a96 0x10fc1d686690cca)))) (q (q (q (w 0x36543ea82b30e22 0x1f9414e82d50f72 0x1400082ed05ce 0x1e1c03087a105d6) (w 0x1ee20d7c07d0fe2 0x1f416a856f0b72 0xa7603087a10f0e 0x1fc42d782c70fe9)) (q (w 0xace0d7829d00fa 0x362163c2c700f9 0xb1c3fa85ab0782 0x1fc40d7829d0566) (w 0x1843d0878700fa 0x81404986ec835f 0x4ac05e84b50972 0xb942d583c1155e))) (q (q (w 0x1843d081bd00fa 0x23bc4b740938f0e 0xbb417487e90567 0x1f5415a8030858f) (w 0x1e1c03e80610f42 0xe440368088856b 0x18dc48788ad059f 0x2e3c12987d10cba)) (q (w 0xb9417482e7056a 0x1e843c381bd05aa 0x22c044425380c2 0x308c37640898f0e) (w 0x14441c842b58f0e 0x248403682b50fa2 0xb9c12985290a4e 0x1e1c03087a105d2))))) (q (q (q (q (w 0xb1c2db87d905aa 0x6bc04987f5057e 0xb3a049c7b905aa 0x11a423586710cb6) (w 0x94e16a82e905ce 0x94c3e885f50111 0x24da044c7b905aa 0x16dc3f484a119be)) (q (w 0x1e1c17682e905ce 0x24c3f287b905aa 0x22604487d900fa 0x417682e71679) (w 0x24343f2400180c2 0x1b430e860f0002 0x8d44d083910426 0x68425284650cb6))) (q (q (w 0xbb417482e708d6 0x1843d082eb000a 0x22414c878700fa 0xe2c29c894c8003) (w 0x152c3568659130a 0xbb417482e7082e 0x1542002c07d05d6 0x26144ad85250eda)) (q (w 0xbb417486690cca 0x1f417580030fba 0x13b40b440038fd2 0x15441c8820900da) (w 0x1a2c34686ad0cb6 0x10d42cf850109d2 0xc2f583ad01a2 0x1f542dc80050abe)))) (q (q (q (w 0x414e8d950fca 0xbac17682e905ce 0x1843d0878700fa 0x1f440d780890532) (w 0xbb417482b28003 0x1fd43f48387010e 0x404485b90b5e 0x7240db81ea8003)) (q (w 0x162e884b48007 0x1074028855f1605 0x3bc4594061919e 0x5b4395407d81ea) (w 0x1d540ae8c768113 0x6ac5f2855508ae 0x1f2411b84c309de 0xc4c44384c90b56))) (q (q (w 0xb543cf8ae31a56 0x19a4345808705ae 0x2b8c695831307f2 0x21c16b82d50f3e) (w 0x1f041ab85668127 0x120424987c9046e 0x24c21a84b90b56 0x1e7c5718d2b010e)) (q (w 0x1c5a049c2d705aa 0x1f045f2840d0356 0x8dc0828755098e 0x1f24036808500fe) (w 0x13242d58167023a 0x34ac18984e3110e 0xb5c16a879f15c6 0x24e04980d1010e)))))) (q (q (q (q (q (w 0x1e7c11b85ab0add 0x57644382d705aa 0xb540ae80930f8d 0x132426681048127) (w 0x221c16b82d50f3e 0x574049831682bb 0xa7c049c2d502b6 0x24c2d7810282bb)) (q (w 0x15bc4e781468207 0x24c081893f037a 0x18620a3c093053e 0x9ac1f084f1181e) (w 0x2b8c0488037120e 0x246049814701ee 0x158c27885bb01fd 0x3dc571803704d6))) (q (q (w 0x3fe0488093080e 0x1f6a0a3c5af0a89 0x1ad42dd8623077e 0x16e40d582090446) (w 0x9a400787d70fce 0x21c47d856b04d6 0x40c49f80ff0122 0x245c43f41a18126)) (q (w 0x130c3ed81af89de 0x1ad414f85bb0626 0x21c5d8864d190a 0x6ac07980d1127e) (w 0x68404981030b72 0x130c0d741b78122 0x2cc40b8c631082 0x8fa0d7c087070e)))) (q (q (q (w 0x1a3433583f91602 0x2024261831309de 0x3412581af103a 0xa7c15b85a903e6) (w 0x78c03f85af0b76 0x24c04385b9036e 0x39c06880ff0122 0x99408181b30356)) (q (w 0x1c5c3f5400d8342 0x16e414f8313077e 0x23d45d8864d190a 0x6ac006811d0276) (w 0x40c49f8091010e 0x360d080f30126 0x16ec26184a70fb5 0x19342dc8c310fd6))) (q (q (w 0x34449f8b711762 0xca40d080e701e6 0x82404880930962 0x344c1800d04ce) (w 0x22ca006c1030126 0x3cc47a80b30b5e 0x24604981370276 0x7c02380d5000d)) (q (w 0x325c2048d250a96 0x261433382950722 0x130c33a86730cb2 0x1ad40a883bf06ae) (w 0xb5447a81830e12 0x4dc09d82d7070e 0x404383130126 0x152c02380a4800f))))) (q (q (q (q (w 0x130c64b8d250722 0xc4c16b82d506ae 0x7e00083bf010e 0x29604985af0b51) (w 0x19644c28295003d 0x216c0c286750ce6 0x21c18983570e2e 0x7408e80a5077e)) (q (w 0x24c09f85b9000e 0x12ca003c00d02ee 0x1994338841106ae 0x4741df800710fe) (w 0x21c04985b90122 0x1c44486f4800f 0x1e0488093027e 0x244003822309d9))) (q (q (w 0x51c04940078126 0x1e049813f000e 0x76049813f028d 0x3cc042811b13bd) (w 0xc4326401f8126 0x7b404383870326 0x24c09b813b001a 0xa7c003801d003e)) (q (w 0x2fdc44e40078126 0x4ec09b80070f1a 0x1e00681ed0126 0x1c0b4401d89d6) (w 0x98c1978206803f 0x1f5c049801f01da 0x340f6878d003a 0x340f6878d1a52)))) (q (q (q (w 0xc61ab831a803f 0x130c18985bb0ece 0x24c04386b50c9a 0x21a048c1d3003e) (w 0x368404840318062 0x340f6806d019a 0x7940f181db003a 0x1d9a048c15d0126)) (q (w 0x24410240a58166 0x7b406b829e8123 0x2ce04981e1001a 0xa7c35b8685135d) (w 0x24c04385030b2a 0x7c21f800d04de 0x5dc38580b30f2a 0x24c0f48797001a))) (q (q (w 0xa0c00940b38122 0x784059879b050e 0x4e048800d0126 0x1c009865302d1) (w 0xc457240078122 0x1b40e987970986 0x24c0488007053e 0x1e043801f0626)) (q (w 0x7b4043838707d9 0x4e049829f001a 0x4c3ca85b9000d 0x24a003c0930122) (w 0x29445140138b76 0x16bc103807f1b42 0x1c081801d0026 0xd5c37a40078126)))))))) (q (q (q (q (q (q (w 0x13bc346865b0722 0x16a44ef83130986 0x1b403c85bb0b5e 0x740de8b610b72) (w 0xa7c0d5801f010e 0x24c006800704c6 0xb5c04982410206 0x1142378958800f)) (q (w 0x289c66783f30822 0x41df843b086e 0x21dc336400d800e 0x289c22283910822) (w 0x35643b740138002 0x33f200ec1850316 0x2a4171401f99b2 0xc6003863f0be6))) (q (q (w 0x262a043c0070581 0x6f40504091889e 0x12e424c8a628127 0x126c25d40a1897a) (w 0x1c12d40a58486 0x2ce00382e28153 0x972066c00704ad 0x1c51540d5800e)) (q (w 0x40e003841a81ff 0x107a08dc0070839 0x1c228413b800e 0x5760038462828f) (w 0x11a20bbc00708c9 0x1c2354183800e 0x6be003846c8343 0x1b920dbc0071151)))) (q (q (q (w 0x42ed41c98002 0x7a6003877483c3 0x1282024c0070091 0x1c26a41ed800e) (w 0x49e0008126840f 0x132a109c0010bbd 0x1c2e74235800e 0x90e0008a4a8483)) (q (w 0x1972125c007109d 0x43714253800e 0x96e00388de84af 0x232a12ec00711e5) (w 0x1c49b42678002 0x9ae003862e84d3 0x235a14cc0071021 0x1c4bc429d800e))) (q (q (w 0x8600380208567 0xdfa0a6c0070299 0x1c0eb42b5800e 0x445b41d78002) (w 0xb06003837c8003 0xb2a0aac00702a9 0x1c2c542c7800e 0xb0e00382c28597)) (q (w 0x582167c0071a81 0x1c0e64161800e 0xb4600388ba839b 0x23a028c00700a1) (w 0x1c365408f800e 0xb56003849c85a7 0x148216bc0070b19 0x1c08642e3800e))))) (q (q (q (q (w 0x4660038118821b 0x8e2151c0070545 0x1c0304239800e 0x1e00388d080c3) (w 0x2ba064c0110191 0x248402440af806e 0xb9e539804885cb 0x2ca0e3c19d038d)) (q (w 0xba60ae863f1a92 0x7fc23f80331205 0x54041885514e6 0x122019c04906ce) (w 0x6ec0244083923e 0x78e0f1804885d7 0x46c0d0854913e9 0xace13c80db0566))) (q (q (w 0x9dc2c98549147d 0xbe633581a085db 0xc0e02480851145 0x23da182c2050091) (w 0x6ec22b43098376 0x47c184800b005a 0x2e02481bb040a 0x1c52016c35b165d)) (q (w 0x17820ddc80504f2 0x317456d41e183c2 0xc2e0f281c28613 0x9ae3af852f04d5) (w 0x1ad43b381fb038a 0x4a445981c309fe 0x64c0e98237023e 0x352186c18f05de)))) (q (q (q (w 0x5dc08e862512e6 0x1d5410881d3054e 0xbbc27f81fb0356 0x93c0e18193031e) (w 0xc560c782ef0326 0x1e8c18bc74b0091 0xbbc0c983150637 0x47c0f84315831e)) (q (w 0x64c18a830d0e96 0xc5a0f8c18f05de 0xc360c9818f05de 0x60617782fb0301) (w 0x7c218ac5af03e1 0xddc135431d8b76 0x70c27f86b503f6 0xbbc0c981d30616))) (q (q (w 0x1d9c18681f1031e 0x70e18a88b3063a 0x1240c781230389 0x1ad2091c18f0fa6) (w 0x71c10241f182c2 0x7be08f81c783de 0x9ae0e18049049e 0x8dc45982bf0061)) (q (w 0x1d5432481d304d6 0xc614f806d02ba 0xa7c0e181ef0091 0x19fc0688dd483df) (w 0x301444e821510fe 0x9ae0d0866b00da 0x4740928b590cfd 0x1d541358751054e)))))) (q (q (w 0x26142c187eb03ca 0x48c0e98031035e 0x1d9c03681c30c9a 0x2be2018c18f0092) (w 0xa9c08f41e582d6 0x47409888b5038e 0x70c0e9875103ca 0x796024803100da)) (q (w 0x2d62135c2df0661 0xa7c3aa826b023a 0x227418981cd077e 0x48c0e981e5180a) (w 0x1d9c03681c30c9a 0x1e58062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3689727158896883564578),(1,9187320822454533054599),(2,1139545411805708496),(3,522480784801194034),(4,1035945575932190859),(5,15772082311),(6,31608697296444705490859237808514012121835503763462),(9,2121223767992764304133457803596774729419829073878620192774),(11,98967590600851),(13,80274013634694),(14,1612415116274950179),(15,6863017558367844589683),(16,1116978477884399644),(18,119309226369078),(20,12214255649),(21,109962371203209),(22,13355924648407215857675),(23,995415928736506050),(24,65892766613071919579398159),(25,14698537099),(27,14429937839),(28,891813343278465159),(30,9335047882586253582369),(31,846820507706404471567714803734),(32,415996215951847647250538913926),(36,174),(40,517963990832963606),(43,1053944579131539622),(44,995413728974577778),(46,7932937721842857205875),(48,616528899539132577154924429334),(50,76473192040653483911913617),(52,96217804775563),(53,32040297801453765893636102),(57,10335035415),(58,127005338247303),(59,13892706439),(62,1135025313731919996),(64,111830250545370408382062647),(65,15772115086),(67,32989040082969),(68,1441184320109912089),(70,940931153109909574209830871072),(71,52895744001403356337938458),(72,14430126233),(73,1040432130981781618),(77,139103053217825),(78,12215099446),(80,972891331985932445),(81,1121499123834839191),(82,1139528917184954528),(84,1396146674501730326),(85,9150639005135713271863),(86,13892894855),(87,74961924054142260266500211),(88,8633913996644156039340),(89,175925887434784),(90,11585672236971910979634),(93,1099004767009914994),(94,139104932798630),(96,1139547055636545569),(98,309521281802277600145097261090),(99,66496823744058005826723980),(100,6899897523071393882256),(102,1396146674501828646),(103,296761785104262134830914751935056557793395),(105,85772108693537),(106,1396146124410372118),(107,1040449174217523315),(108,74961924229784845294100595),(113,16980574298),(114,116561924391106),(117,136351656976441),(124,1932094273424539674),(125,1139524518198640793),(127,1441220603993653277),(128,940939013525403965817992208413),(129,563016481593032760),(130,986390583378493498),(131,107212853936161),(132,4746623645332425819207001845456928),(133,113811198943371),(134,11438305440069220491314),(135,837755302798901281),(136,13893066891),(137,2408728227775945879062373678428570992215564314),(138,7859263322892843270280),(140,37783175023969513712836634),(141,30790016974870),(143,1925234),(144,1441220604195176480),(145,770195809891303502),(147,14942272559708702466054),(148,1794162),(149,139103053611202),(151,113809252499590),(154,9187464943689117409425),(157,413),(163,563016481660305512),(164,161635054968871),(165,981870490875019297),(166,37783175028475312430604314),(167,127005338452103),(168,7018293141068443015225189143044183),(169,119311441690818),(170,563016481593188412),(171,9187514496482782371991),(172,14429650968),(173,12483567674),(174,432),(175,10201776152),(176,563013182521401386),(185,940939013525403961419945697309),(187,420),(190,1695914),(192,136354945843395),(193,416),(196,136903761952962),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(202,220458792681506),(203,873791246241448070),(204,873793445264703622),(205,873797843311214726),(207,1121515618254315714),(208,428),(210,8670947113974021800130),(211,977399330801049742),(212,777461105199692869803893530679),(215,424),(216,2072666),(218,116562259886225),(219,481935743771099215),(220,139102717739165),(221,9150512885651294593079),(224,995415928199569602),(225,1040425531965784198),(226,13893132430),(227,4746653355894328169277149863297158),(228,14942407690241203429452),(229,12282208403),(230,47834259308566),(231,120959299428497),(232,128103306305670),(234,109412398879115155631464527),(235,145657968881091017273216750488656086712330),(236,163834346430474),(238,1121510669444972701),(239,129204361732238),(240,3689583020615439302662),(241,12550758539),(242,539793544500149565818927235087),(243,1058459724167897239),(244,4243215057748501389391),(245,98967590625448),(246,517972787932479526),(247,55012434236542456299569266),(248,579400069269878818038765903914),(249,103915594293390),(250,7933041317829701451890),(251,1121516718302814411),(255,121510733349058),(256,96218677100583),(259,563016481593065532),(263,121509458231453),(265,17530678889124769464139782),(266,50031738830877),(267,139102718017681),(268,9187451442788121706641),(269,968375087236817043),(270,9187496482082192269426),(271,118760276205713),(272,37782326473739374294351901),(273,102816619585650),(274,100617327632498),(275,1121530463070650568),(276,56826413423925238221193362),(277,5792975780659187466264),(278,120960507723921),(279,8486497688185728516296),(280,1117010915222438008),(281,96218006134923),(282,9298194907592080949304),(283,2072690),(284,309521281802273096545536852000),(285,8523229028602338467990),(286,851283145655648413),(287,846825948315481241548315213846),(288,66527366414392),(289,4237634337359640094458002835562526937689899037),(290,139102114037913),(291,9335174024062113013954),(292,1121523864255873208),(293,517964540790104090),(294,1121502970581852305),(297,11806956645352944926752),(299,37783396425433544525307938),(300,990910679506084034),(301,463919145969901590),(302,68727262240828),(307,1837523629186359375),(308,58830449360938),(313,114362632650909),(317,1441184319908610073),(320,120409543614609),(322,1121510670116339872),(326,1121523315305160857),(329,4462655062553778140785109888090264),(330,3449203),(332,3948067152569081397327),(333,1139547610358931637),(334,4026990624),(335,1532018),(336,8080651292068765999256),(337,11437526309087280939033),(338,15772016779),(339,517946396431958042),(341,127008090284239),(342,9187514494833246453960),(344,968387731620257906),(345,4464630028179209642009),(346,68727262109773),(352,4612231017210795745367),(353,1040449723167072289),(355,66526359658529),(356,136904701567183),(357,70730646652354481600380956),(359,1441218405239021600),(360,517946396499173398),(361,68726658138172),(362,69521277926230652866912298),(363,70730646787462470421659686),(364,1135020366264647741),(369,65894058065284569856688170),(370,127005875323022),(371,1269899),(372,1116992772810178592),(373,12282290311),(374,931024605758256128664122351638),(379,968354193495605302),(380,343),(383,103372345032980684209872918),(385,138548264165500),(386,1360014),(388,62568368277671966634262666),(392,120408268603531),(395,127008761233591),(396,12027664488512367419398),(397,1040455772025675830),(399,14362787926),(401,69823804979436288843079735),(404,1121499123901980838),(406,8523413693231168536710),(407,7158178969948368552070),(408,32989308600346),(411,12618117929805699014681),(414,9150620991290315456632),(423,118207634554904),(440,1116979029653635192),(442,14497161361),(443,8634058125027579117706),(444,113810192146567),(445,7674768884197953249422),(449,48362272177848497000079402),(454,1504246261309063182),(455,8634058125027579355278),(456,1504245711217672206),(457,4746653365566915461945483857084550),(458,74961924229789240857280646),(459,8523413693231168610470),(460,9298276019114752237646),(461,120410953375858),(462,1695939),(478,7932888173449453944978),(480,15705333875),(483,8597119600882812838030),(485,8043730788918236414067),(488,11585253399457786454071),(492,1135035763589070963),(494,136905641074802),(495,9298280537014675341427),(505,1558296054712647754),(509,4612167953620597448730),(511,101167351881842),(517,13208413755560050876454),(519,1540279456911474710),(520,1558295504352788506),(522,11745312913),(529,14765719705),(533,1135044009322422387),(545,136903627767968),(555,6863013045421294633075),(568,100953275899619970961244239),(569,3383355),(571,1135041810500395123),(573,70730646877534465519370282),(577,9298280537015010918515),(578,134705007009907),(598,12550643862),(603,15235113075),(607,136903627743435),(610,194620672491619),(615,6863017558368448749683),(634,32989308665882),(635,7785363769252576936051),(637,119311441690744),(649,128108541313192),(657,569518312461471699435135221875),(661,563008783870550058),(662,102814740168732),(665,12282183833),(675,76171514150219770190430323),(681,517946946456313882),(682,837770147146031219),(683,569518312498392242719450267763),(684,1597584),(686,7505070978810781986970028349177906),(696,7626493056676983223133020365422626),(697,921139219441970303187357696050),(700,1666451723256750181),(702,6863013050369096867955),(705,109412029908202684592807978),(706,7600743172038122463310),(707,7896026202252887867535),(723,1121530463204606105),(739,12765628834750780792858),(742,37782916774041237999403034),(748,846820508149126327687409426454),(750,8486466158039661658246),(752,213311967100962),(756,224856839192610),(760,827014676889565655717609332750),(761,3547451),(766,3318049),(767,216060746170402),(770,14497218593),(771,222108060123170),(772,96218006110347),(773,3186983),(777,3186987),(780,118209782169742),(783,100616052613262),(786,3449143),(788,3547447),(789,3383611),(790,3416379),(793,1035948325181448397),(797,118208238608526),(799,3547457),(800,3187015),(806,1035908187906162790),(812,3481935),(813,3514703),(819,3449175),(821,3514711),(827,3514715),(831,702641815480746012),(837,3481959),(841,3416427),(845,1116972981198831736),(849,972895731307700371),(851,1117021357562339383),(858,1053922586415644778),(860,1049465171444301974),(864,7018293144695921571928420030791706),(865,15705358563),(870,8486488680436113793171),(873,1612355193965133894),(874,16980246685),(883,113811198836883),(900,684627416971264024),(917,1441184320109936669),(920,138550948626493),(938,837749804301860922),(943,927821796849270862),(945,8486475169637500305608),(947,981864992377716826),(962,8597218685024632193230),(964,579425459663930110099156189318),(991,9150548933144977547322),(1020,13893189777),(1064,196819561537571),(1068,3449209),(1069,12765664862997775466522),(1072,13087408262),(1079,16980312221),(1080,1666466566462398514),(1082,14497112150),(1085,12765664863547799822362),(1087,103367400792108542871592982),(1088,13892968618),(1092,11745280145),(1099,14429659278),(1100,118208238665881),(1101,113811198836890),(1102,963850593868234838),(1110,3383643),(1113,1134987379708313724),(1114,837755852756664378),(1124,9187451432891845968025),(1132,37783174879837282938126358),(1138,1040432131183337622),(1140,96217603448967),(1141,87971266240659),(1146,102814740168794),(1149,102816082477195),(1153,113811198787734),(1156,120410952958099),(1158,127005875363982),(1164,113813212225696),(1165,1035945575462789254),(1170,8486484121853924925523),(1177,1612355193964904486),(1178,9298212941231439978587),(1181,1116994974383554617),(1183,102816686727315),(1184,11437499272096353886230),(1185,94016633266226),(1187,118761685803158),(1188,7932973750639742083210),(1189,139101912785034),(1191,14765596829),(1194,102816082665614),(1199,1117019716349272262),(1203,136349642858551),(1205,1116994972370288697),(1206,940910600817258558478303002716),(1207,1630371791766306890),(1213,1693419987257720888),(1214,136352528539703),(1218,3481963),(1219,11585073225236054728730),(1221,118761685926041),(1224,1695887),(1225,9298086821201158496334),(1228,7158178974346951868550),(1232,3449191),(1233,846820506821127387566534443087),(1237,12322906976431257542670),(1239,108203325485547936780312655),(1240,1139532215182901306),(1248,981868287690743863),(1249,59487618127104029553023029330584461391),(1252,7261716727097430492021553269260367),(1253,136903694032953),(1255,129204361674891),(1257,8634112156672665083962),(1259,8634112154473641828406),(1260,114363102052491),(1265,1058459725174530187),(1268,87971266175115),(1270,1135033560404377661),(1271,916146359717779714712833548338),(1272,14497194144),(1273,1117010369090683032),(1277,9187451444435107365009),(1278,14765596832),(1280,1932094823784333338),(1284,136351656902713),(1294,12550611091),(1300,136903627784342),(1303,11745411211),(1307,1121523315976626377),(1308,96217536315537),(1316,10335993889),(1322,100615380738099),(1323,14497276099),(1331,136903963369680),(1333,103375480398456633684475911),(1339,116010826260627),(1346,124806851911818),(1348,842273746773524627),(1349,14020088512500852293692),(1368,981886983818403975),(1370,12215132214),(1384,1666466560019808338),(1387,14765260881),(1389,932341339932147846),(1391,10738581527),(1399,114861825377949682839814200),(1420,450391852064268298),(1424,111611168825483),(1437,873798944500670602),(1439,12618090910408166268950),(1449,129206240796814),(1455,11745288327),(1458,128106460790951),(1466,8634058125027579388042),(1468,8486470663288824971398),(1472,1040432681274695830),(1473,7158124910807975280774),(1478,13087727702),(1482,56826413423925238221193367),(1484,111829918476942290041921591),(1487,11437499272096421175334),(1496,100615448510550),(1497,963870386017198219),(1500,11745247375),(1501,13893034119),(1507,13651113095330943262770),(1512,837768498281513018),(1513,96218006102151),(1514,120407261913235),(1516,84122774093878),(1519,101716571013289),(1522,100616455323795),(1524,10268885134),(1528,12282175630),(1532,12322906976431257542726),(1534,118208238690451),(1535,923341288442667156),(1542,968374535937212561),(1547,1135028616763613340),(1549,1135026966354985116),(1550,10738180185),(1558,941364485729673359),(1560,74959009283906837427200087),(1561,117112015798416),(1572,12550791307),(1594,1117019716348870822),(1596,1135043460975263849),(1597,101167351988371),(1600,100616052621465),(1601,215507903242246),(1602,7158165463547801387146),(1603,7158160955548516860042),(1610,12322888959833724805134),(1617,96218006110353),(1637,11437499272096421175318),(1638,810742502202212376),(1648,98967590600848),(1655,1121502972192489625),(1656,136902218285209),(1657,7969934784534362136723),(1667,129206509232267),(1668,8523413693231168536719),(1674,136905573728409),(1677,118761148645521),(1682,111829881547431942942285874),(1685,1753174),(1687,14362001441),(1689,162184676409378),(1701,7158165463545855164550),(1709,1053955570891857998),(1712,810742502202245148),(1713,111829881506892948957519927),(1714,113648177664765879021682744),(1716,1135035762783133774),(1717,114857251076358489888112700),(1726,120407261847691),(1727,100616052547719),(1730,74961296950422041659637904),(1731,8043618171438351753274),(1733,8486466127797655748697),(1743,5608467799828595679289),(1750,986406528176316550),(1752,136351187067000),(1755,1116995522328051832),(1758,203417369329699),(1766,70730204160208885702017159),(1770,10537320590),(1777,9150458859502760444038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x542135cbf1020d 0x7bc44e84150b72 0x85444b86ef0f76 0x1d9c1c381d3020e) (w 0x9ac0d086770cfe 0x794091818f0092 0x1b456f803100da 0x1ad2018c03102d6)) (q (w 0x54614f85b90b06 0x22cc09485b703e1 0x79632681d30b5a 0x792018c1c30062) (w 0x105437741e58386 0x7be15f8331023a 0x26143b381d302a1 0x193409181e5035e))) (q (q (w 0x30b41c141518386 0xab411b82f712fa 0x1b541d28c95113a 0x19fc0f787f702ea) (w 0xbf417982fb042a 0x19341c381a10cb6 0x7943b381510eaa 0x70c02481230062)) (q (w 0xc600c81d3031e 0x2e02091c4e50a99 0x243402441518476 0x70e0ef8048831f) (w 0x820efc2790481 0x7962c482070912 0xbf420384fb10e9 0x86010874883df)))) (q (q (q (w 0x59a0f8c1ab01a9 0x214024420782d6 0x81e07a8207010b 0x3d410ac08502cd) (w 0x10d4170824081eb 0xbc415084b88477 0x34a135c49508fe 0x12e425e848f036a)) (q (w 0x34a13cc10702d6 0x9e4223802f045a 0x3a407b826b020e 0x122017c16b02c6) (w 0x5641a7826b9472 0x4cc33f816d0036 0x2424103802f027a 0xaf42a9402f82d6))) (q (q (w 0x36b4082867f0052 0x81c08e813d0266 0xbc1cd816b1212 0x33341408ce084f3) (w 0x66c0cc819702da 0x5ac48482070cfe 0x22646be80d28543 0x9ca150c16b0542)) (q (w 0x226424a894f0526 0xbcc1e482790542 0x122017c16b005e 0x1cc42a942338466) (w 0x9e65dc804884e7 0x2ff2063c12d018d 0x8cc103801b02d6 0x8cc00d42a182d6))))) (q (q (q (q (w 0x50405f8090855b 0x3a444b816300aa 0xbc0b582a101a6 0x30340cd8290805f) (w 0x4541e681170076 0x81c0da898b07ee 0x113c4a3816b13f6 0x5ac22784bd01d2)) (q (w 0x40c02c84ba8077 0x5b433f86d500fa 0x3bc07b82311412 0x10d40ac820702d6) (w 0x22240244059889a 0xec302805900fb 0x5ac1bd815280b3 0x1ec3fc84bd05e2))) (q (q (w 0x358202cc16b00b2 0x6640cb816d043e 0x5ac31d82070336 0x1e603c804880f7) (w 0x1ee0ac8a5700f6 0x367c120895f0c99 0x13ec17a82ef0032 0x1ec21a844d02a6)) (q (w 0x81c01d80590762 0x8bc25c403b805e 0x54c1d980290586 0x5ac0088c0d0762) (w 0xbc01d8049002a 0x54c031809880b3 0x5ac0378015097a 0x18c1d7805880c7)))) (q (q (q (w 0x2132017c02f0076 0xb74168403b8156 0x7f402440598aa6 0x1ee517804880c7) (w 0xbc01bc0370091 0x2461ab80f8805f 0x2ae21881a70865 0x157c2e985cb108d)) (q (w 0x122074c2b90902 0x13413440ef8dce 0x76c024404b8096 0x3e615f8086809b) (w 0x12208acb3f1045 0xbb42074117837a 0x5b642c86250cce 0x1220cbca090235))) (q (q (w 0x18dc129419b8406 0x6ce0d98048834f 0x1220edc1ab0151 0x17643fd415182a2) (w 0x36c12d41fd80a2 0x6a616d81a88407 0x456333816d0229 0x4ec31b81a90241)) (q (w 0x5ba0b6c1830c5a 0xafc11c416f8bfa 0x87e15e829c840f 0x1d3c3cf82070f61) (w 0x34cc086422f8f56 0x8c613f8088821b 0x1ed442682bf130d 0x5fc2d5806484d3)))))) (q (q (q (q (q (w 0xaac19281a480cb 0x27410f872e834b 0xae403286fc843f 0x1ed40b6884c80cb) (w 0xaec08642919066 0x36606c80488543 0x2822150c2a1059d 0xaf4174829d039e)) (q (w 0xaae04e81cf8e5e 0x362161c42909ed 0x7c6a542d18782 0x4ec0d3401f837a) (w 0x1f240aa87ce834f 0x9dc01d42dd8f9a 0xbce2be804885db 0x12216ac2d508f5))) (q (q (w 0x9dc15042018402 0x209c3b787af0422 0x5dc312813b0c6e 0x13a40138c828543) (w 0x140c20584c30bfe 0x1c8438d87070e3e 0xa0614086ea85ef 0xbee26c84d70b91)) (q (w 0xc2e41f887f1045 0xbc697843b058d 0x9f42b68aee858f 0x5ac11d81b8861b) (w 0x6f41e083968373 0x252402b423b8b56 0x13fc1618071085e 0x16ac0de83c1040a)))) (q (q (q (w 0x12202bc04914ae 0xa0c10d40718476 0x86e14384ce837b 0x13a211dc7850b3d) (w 0x5b442342c39396 0xedc56843159056 0x1dfa18ec763044e 0x61c0c587730a56)) (q (w 0xc962c288048643 0x153441285611045 0x60617a8180864f 0x8861df84890441) (w 0xed2159c2b30e1d 0x25ea195c4bb13fa 0x1ffc40281bb064a 0x536244814c8377))) (q (q (w 0x1f1c3e0887f0f79 0x1f3217cc2f90673 0x77e3e3870f03be 0x1ae06f806b1ac5) (w 0x22c37383090409 0x226c440805b0117 0x1b9c1528ada840b 0x8446b183268613)) (q (w 0x20144c98bc6864f 0x5cc37a433b8ffe 0x16420b9c7030dc2 0x8442b08b9f0246) (w 0xc24558889a8247 0x77e3df81de8683 0xd0e42283370e41 0xce21a2c11d0495))))) (q (q (q (q (w 0x208a1a5c70f01b6 0xd363e6884d0202 0xc4c06e80df0019 0x1f043de833903d2) (w 0x68433b866b0cb6 0x249404088408673 0x1f32040c7c7107e 0xe52159c7bf0566)) (q (w 0x94459f434f8326 0x131434081c90206 0x158416082b5000e 0x19ac3e787cd0f82) (w 0xd40b340078342 0x6fe0df80488207 0x12203fc07f0091 0x7cc02441c983f6))) (q (q (w 0x7ee4e7804883e7 0x122128cb750091 0x2f4c02442b59706 0xd565ef80488583) (w 0x12201cc0390091 0x321402443599206 0xd76643804886b7 0x1221afcb5f0091)) (q (w 0x1e2402443619892 0xd96616804886c7 0x1221b3c9550091 0x182402443699a0e) (w 0xdb65a9804886d7 0x1221b7c8fb0091 0x328c024407580ea 0x8f611e804886e7)))) (q (q (q (w 0x1221bdc89b0091 0x2c4024437d91ca 0xdfe47480488163 0x1220f3c1e70091) (w 0xf1c0244383882a 0xcf619e8048870b 0x1221c3cdb10091 0x1a4024432f865e)) (q (w 0xe2e1de804880d3 0x122047c08f0091 0x42c02443238646 0xe564f180488217) (w 0x122152c2a50091 0x2bc024414f829e 0x24e0498048815f 0x1220e3c1c70091))) (q (q (w 0x86c02443979232 0x7e00f80488437 0x122045c08b0091 0x81402443098612) (w 0x17602e8048840b 0x122188c3110091 0x5401840498682 0xbc6974031801e)) (q (w 0x1861df80608683 0x5ac0b1858702c9 0x2644182439b805e 0x2e7c0d58304874f) (w 0x15c21d4c15d0c52 0x4ec14e86b70576 0x4b447543ab84ee 0xece0e9817c875b))))))) (q (q (q (q (q (q (w 0x1f41c1835f1169 0x1e41d443b98dd6 0x20dc63c87030756 0x1cc41dc81210efe) (w 0x18dc2d58277053a 0xd7c18443bb8276 0x34402c81de877b 0xdec0b38379023a)) (q (w 0xbc0b589910612 0x1d4c19c41df8776 0x201c00688248613 0x62c27380dd01be) (w 0xc9c6658b9f0246 0x18a409d86b70612 0x68433b865b02ba 0x15e40408177052a))) (q (q (w 0x77c0bb8235052a 0xeec1a0802f0b6e 0x20608f82770b56 0x48e3e785611ac9) (w 0xe0c05b835f0d35 0x204152870100fa 0x168c43887848103 0x9ac387418b8b4a)) (q (w 0x6ac05480d101b6 0x57431483050dd6 0x1364269854c83bf 0x77c03c86ea846b) (w 0x47416f855283bf 0x18a466580d11492 0xa962f985170352 0x1c0a184c44d0315)))) (q (q (q (w 0xd62193c3a900f2 0x18dc068862b07a2 0xce615f812111b2 0x26441bd811d011d) (w 0x5fc126408f82d6 0x12e4215854682ff 0x5621bcc44d0886 0x5d40bc8731010e)) (q (w 0x33c4387437986f2 0x77c1d4c26f04ea 0x2043dd8379063e 0x1c9a1ddc24f0b56) (w 0x9bc13a83c599e2 0x8d40b687f7064e 0xeec1088177052a 0x5b62d580810a2e))) (q (q (w 0x282193c24d0dd5 0x16dc1cb80490312 0x58c24083448093 0xd2c068845d0846) (w 0x1242db87c105f2 0x2043dd81a10cd6 0x1260b6834102d6 0x5dc14a82350549)) (q (w 0x5b4024821102ba 0x2840cf81dc8093 0x346c375408182ea 0x2860b5810f08ba) (w 0x62414281c10971 0x12408f416d8c66 0x9d406d88d88093 0xb041d6864c833f))))) (q (q (q (q (w 0x1cc404341c182e2 0x5e40ba8727050b 0x6fc0428304854b 0x2ff41a741bf869e) (w 0xa741dc8730868b 0xee6127893b0697 0x5d407a82330689 0x9dc14840f58302)) (q (w 0x3d4398824f053a 0x12428b85ab0772 0xa440ef831e8523 0x432148c24f1276) (w 0xa745cf82bb030a 0xa5411a815d0c52 0x6a4086c21102ee 0x5dc2f98295046a))) (q (q (w 0xa440d4c21102ba 0xa4602484e30a2e 0x145c2db85ab000d 0xa443e1834109c6) (w 0x4b41a740078092 0x46c0688073042a 0x5ac119821104ee 0x1cc10a8370825b)) (q (w 0x49a1a2c16b01a2 0x16406a81cd004e 0x358c2628681068a 0x4b43bd8823077e) (w 0xd0427185170b6e 0x5dc14a815d0c52 0x16ac39840278422 0x46c039811d09ea)))) (q (q (q (w 0xe0a093c21104ee 0x1c04134812d823a 0x17cc01381270182 0xa44024824f02ba) (w 0x2dc0a04007800e 0x34c03e83831766 0x6040034027805e 0xeb445940078092)) (q (w 0x3060b880690582 0xb041b888eb0d35 0x8aa093c17100d2 0x34406d8163042a) (w 0x1c08f41718466 0x4e609c8358800f 0x60608e807300c1 0x1eec1d4422b8232))) (q (q (w 0xa461c186ea84d3 0x18dc456887b023a 0x1cc46c382690166 0x1eec3e787c10102) (w 0x16dc164831f0b56 0xd161278049000e 0xdc61b687f90e05 0x33c438c82210e09)) (q (w 0xdc40cf833904de 0x8441ce89910102 0xb2418f85ab068a 0x93c02480070b6e) (w 0x1eec04080a0833f 0x7ec5b284828143 0x6240a084b9072a 0xe5c077837b0102)))))) (q (q (q (q (q (w 0x16ac0cf816b073a 0x20612780070b6e 0x16ac077c2690695 0x145c0d4419f800e) (w 0x67e02484e3033e 0x6a63dd816b064d 0x2f4467982790385 0x12f43dd8cf10516)) (q (w 0x43c22e828d08ba 0x162110c16b0352 0x11740b88293023a 0xed4619820f13e2) (w 0x5ac0ee824d0856 0xd940b2420f8682 0x117408e89f1097a 0x1cc40138c1b09ea))) (q (q (w 0x8ac3ed402782d6 0x93c013820f0fee 0x67c11082110682 0x1c2db85ab0102) (w 0x2c62003c11f0092 0x1e40cd402784e2 0x1ea024c6eb03a6 0xd406a81c70356)) (q (w 0xa9c08e835901a2 0x16b40be81d3071e 0x574314824f1322 0x20fa03dc211000e) (w 0xaec0f040818542 0xa740c281ad014e 0x5743148b9f1996 0x5dc14a8211046a)))) (q (q (q (w 0x9ca0c2c02d014f 0x7c20cfc11d0266 0x26441ac830501a2 0x4740688058838f) (w 0x7860b5816702ca 0xa720f8c2c51631 0x25bc02781f1004e 0x1f242d687cf02c2)) (q (w 0x1a4c3e187c713a6 0x71a013c0070306 0x8440ae8629033e 0x6120b0c5ad004e) (w 0x60c349833b05da 0x5dc14a84c30aa2 0x22ca0c2c211000e 0x12e45ea8481011a))) (q (q (w 0x5e422e837f0622 0x29a0e3c6c50c6e 0x201c393802d04ea 0x130c2a881830d26) (w 0x7c61088177052a 0x71c0f880f90dbd 0xc5409d86fb030a 0x16b40b0819f0706)) (q (w 0x812013c027000e 0x14f41c6415b82b6 0xf9c1e181d7008e 0x68432d85510a9a) (w 0x14c42c18177052a 0x60c34983570a3e 0xe341f2826682c3 0x12c02385c70822))))) (q (q (q (q (w 0x5841068b190bd2 0x56c3de858306ae 0x1a4c0d086770cb6 0x1f1c3e187530306) (w 0x9c3e087c913a6 0x12e03d8047800e 0x8140be89430549 0x12e02382110096)) (q (w 0x42203dc44d0475 0x1fac353829d00ca 0x9bc0844065800e 0x1c226818b10de) (w 0x108c199812a8213 0x10d41f587210026 0x7a406d80dd01be 0xc4c43f83bf1732))) (q (q (w 0x1942c48109063e 0x1fac400883b103e 0x19ac32d824f0ee6 0x84411a81a10cee) (w 0x4e0038177052a 0x85c05283b102a5 0xb418c406582f6 0x90405381ad066a)) (q (w 0x15cc13b840b0da6 0x17840ca86410d62 0x8d40c186931342 0x5dc14a84c30aa2) (w 0x1d72052c2bb0422 0x36e0c387650b06 0x4ec31b82cf0169 0x2d6108815d0be6)))) (q (q (q (w 0x101c69289c90ab9 0x20406d80b5014a 0x5dc14a89a1049e 0x84400381830d26) (w 0x270428085a6814b 0xc4c05384e904de 0xc7c2ae8d25005a 0x15341db855f00f6)) (q (w 0x268412784c30aa2 0x60c3498177052a 0x12040db402d8422 0xc7c22e8423124a) (w 0x9bc13a83090e3e 0xb408687ff103a 0xa541278013014a 0x12c2df821102ee))) (q (q (w 0x4e0038027008e 0x1ee12781850101 0x207437d812d0231 0xde4016831f1082) (w 0x12c18a824f00f6 0x11c0038013004e 0x28407d82b28027 0xd04017816b0f76)) (q (w 0xb5a016c08f004f 0x1ef41898d2504aa 0x1f1c3e487c105f2 0x27bc37a4047800e) (w 0x844025c1e100f2 0xa542d6802d008e 0x4c1a0800702ee 0x1f3449d8122805b)))))))) (q (q (q (q (q (q (q (w 0x4d4126810e80f7 0x1ec05080470dd6 0x4ec35b824f0f76 0xd040b58177052a) (w 0x1ca023c02d0026 0x3444a0407b833e 0x574314819f02c6 0x4c016804702d6)) (q (w 0xd0402382110096 0x1c0bb82950026 0xc7c03286ea8027 0x1eec127893b03be) (w 0x16b405f83ca805b 0xc8c0328a2908e2 0x26c43de8a67074a 0xf0451b82c9089a))) (q (q (w 0x1eec00381a10cb6 0x77a023c02d0026 0xb4023831f04d2 0x49c3a3402d849e) (w 0x9dc05a8967057a 0x562023c4e3021a 0x57a025c1ef19e2 0x1842af80d11a2a)) (q (w 0x6c4025831f1732 0x9bc13b8275008e 0xa540168211021a 0x4c271824f02ee) (w 0x11406e8212805b 0x10d44d5840f14d6 0x51425d84b9074a 0xefc42d83f30902)))) (q (q (q (w 0x16b43de87c106ae 0x5ac3a987c9004e 0x19dc335865b0682 0x1a6a013c0070342) (w 0x1cc070811b04ee 0x116108816b02c6 0x13c06e851d00d5 0x19dc153805910b6)) (q (w 0xefc6de8d630342 0x12e0bb82950682 0x4740398045032d 0x84412786f50096) (w 0x6c40c0804a808b 0x1fc03c85ad008a 0x9c10881e1010a 0xb41a0801309c6))) (q (q (w 0x9c07783b9004f 0x1163fb83c4805b 0x9742af8d150dbd 0xe0c02282bf0097) (w 0x9bc13a83d9033e 0xb40868315008e 0x9c00984e3000e 0x1161268702805b)) (q (w 0x1c01682df05b9 0xa041ec4047804e 0x1eec02381a9021e 0x11e013802d000e) (w 0x6ac1ec807b01a9 0x84404781e11a12 0xf040ae8629008e 0xbc0138013000e))))) (q (q (q (q (w 0x9e11b8013805a 0x8e43988175064d 0x1d4c00983b90b12 0x9c3e787bb0f86) (w 0xc12016c0070f92 0x1f403c80d103b6 0x93c49d86eb008f 0x4a402482e2809f)) (q (w 0x14bc314804f0142 0x4c01387cf02ba 0xb601680070f92 0x48441b8c790755) (w 0xc8400982ed0076 0xb4003813b0c6e 0x13e063869a8093 0xa8c19b860b0291))) (q (q (w 0x3d4393831f0bc2 0x1dfc41b80c1109a 0x19ac15f82bb0e62 0x5740d0829d0c52) (w 0x93c176804909c6 0x126003802d004e 0x1660ba82330115 0xbec3908707040d)) (q (w 0x2322030c2bf01f2 0x304398829d04de 0x108c240808d0fee 0x1b1431b845d02f2) (w 0x1fdc022406b8276 0x4ec3628060808b 0x1c9c022828480c3 0xb40358061054a)))) (q (q (q (w 0x1242c48007004e 0x6e402740458026 0x1a419581c10702 0x5ac160849f0daa) (w 0x1bec14c86f08093 0x127c4a7404f8682 0xbc0b580d31b0a 0xcc402181d880c3)) (q (w 0x184c070811d0d6a 0xc342f0807d0706 0x20ac42382bf0dfa 0x4ec36286b70642) (w 0x57431480468087 0xc340b78606808f 0x50c06082bf05f6 0x1a607e86c50d6e))) (q (q (w 0x1b84163848d0001 0x97418682fb07de 0x1a4398870305a6 0x5ac1608043008e) (w 0xec016832105da 0x11409d86c50d6e 0x95a021c007004e 0x361419583330902)) (q (w 0x1c0c15f82fb13e6 0x10c02380d300b2 0xc84176802f02d6 0x4ec362803b005a) (w 0xee0038027008a 0x10e0458b210ff1 0x11e02282e1008d 0x1c0c15f82d30df9)))))) (q (q (q (q (q (w 0x5ac22e84b90902 0x14bc10580c480d3 0xbec19086fd0236 0xb8409d86c5057e) (w 0x1a4069870302e2 0x16240b5802d008e 0x1141a080130076 0x1bd2003c007004e)) (q (w 0x70c00b4013809e 0x2eec0e282b5037a 0x17c0cd402786d2 0xad2016c3630bba) (w 0x2644019835d0272 0x42c058403b873a 0x11e11787b6808b 0xdaa027c117074d))) (q (q (w 0xbc0b5808b0012 0x66c1c983768013 0x1edc092814c80bf 0x16dc2d5811f0f52) (w 0x1e7c04e872f057a 0xdb42ee4069800e 0x1a410d800b004e 0x84118834c804f)) (q (w 0x1cea035c1590b56 0x216c41187190462 0x1ac69585dd06a2 0x18fc2f986770d8a) (w 0xec0ae81a10276 0xd6408e8dd50016 0x79c5f4807d0dd6 0x264401380691322)))) (q (q (q (w 0x8dc0234027823e 0x2ad410240478b12 0x1144a54069800e 0xc0425f891a808b) (w 0x91c1d0839f008a 0x7140138bbb0536 0x3c41ea8a28808b 0x97c13180c280d7)) (q (w 0x144c11382490806 0x11d425a82590856 0x18cc0fb847d08f2 0xc1415a806b0bba) (w 0x71402283d90066 0xce10d80271776 0xc3c16582310e01 0xe9c05586eb0356))) (q (q (w 0x16407b806502b2 0x2644019815d0c7e 0xe741228069004e 0x26445dd803b005a) (w 0xbda022c02700d2 0xd3413e827f17e2 0x1143988021053a 0x17cc33b86c51342)) (q (w 0x5740d0813b02ee 0x264402c803b0066 0x9c0348bbb000e 0x4bc0fa89d88067) (w 0xb41ce82b101ee 0x2eec01989910076 0x26004802700d2 0x1edc1df81250225))))) (q (q (q (q (w 0x16dc2d580250f52 0x240d28d2b023e 0x27439787a30f3e 0x3ac0214027800e) (w 0x1cbc15e821f05d2 0xb6003879f013a 0x169437483af0709 0x1e7c012821f04de)) (q (w 0xb601680071322 0x49424483b30b99 0x4a43db87a90a5e 0x9c3d8802d046e) (w 0x1e7c04e872f057a 0x9e004804f000e 0x24013804f0051 0xa246774009800e))) (q (q (w 0x1b346d6838a804f 0x39c135402d81ee 0x45c01685228067 0x2402e80f708ae) (w 0x21403f8190805b 0x1eda01dc18f06fa 0xaf43748a8b042e 0xaac39786c50902)) (q (w 0x27401287b508e6 0x10e003879f0f46 0x11600486cd0059 0x51a027c46101c5) (w 0x26bc1cc88071ab6 0x1c040d7868b0a06 0x16dc02786fb0dfa 0x10c0228d2b0012)))) (q (q (q (w 0x1d7c618825a809f 0x3cc076813d0c9a 0x1f41c1803301a2 0x240228d2b009e) (w 0x224370404f8086 0x9bc29981590dd6 0x148c53b80bf0396 0x17407b8b7900fa)) (q (w 0x13c0ae863f0086 0x27c00d40598012 0x8c0d5800d03f6 0xc4c43f81e91266) (w 0x196400586f10dea 0x21440d086770cd6 0x2e0d7868b0a06 0x1bf2006c0090de1))) (q (q (w 0x24005800d135e 0x1f438081af0d16 0xfa005c07d0df6 0x176200dc7fb064a) (w 0x6c189830b1b16 0x3440738023847e 0x16469585790016 0x6840bb866b052a)) (q (w 0x2e0218009009e 0xc7425a81b10855 0xfe0bb8295089a 0x1204249808d0f6d) (w 0x11cc01f86370d8a 0x1142db879f13ae 0x2c0048007089a 0x414148403f88c2))))))) (q (q (q (q (q (q (w 0x16dc16b81ab0aaa 0x1c3cf87bd0626 0x275c16140438012 0x1cbc18985b70e56) (w 0x1c04e80250f4a 0x18fc0d7868b0012 0x15240e6404582ba 0x22cc18984f504ba)) (q (w 0x16b43af86b50e62 0x3b408e8133027a 0x1f41c180d101e6 0xbf4149404f8012) (w 0x253c25d8533060e 0x5d424a81330656 0x141429d824280b3 0x13a437b86e10e06))) (q (q (w 0x1642d686fd0986 0x13c006801d0626 0x34ac02180450b6e 0x1b140d789850d16) (w 0x24005803f0276 0x3b409e864c803b 0x1bec03e838301e6 0x76003801d0f5e)) (q (w 0x4043db82170dd1 0x27401287a90e5e 0x1b14003879f0f46 0x19dc0ae85f30276) (w 0x21fc3af403f8342 0x34ac02080438ece 0x34407980ed01ee 0xe0c03c817b0066)))) (q (q (q (w 0x240d0866b00fa 0x7e2022c00b0436 0x7b40e4806701d2 0x18641808a67000a) (w 0xc3c19f85ab0356 0x13dc05f85570b3e 0x28a435c843107be 0x72c0de80170d46)) (q (w 0x113401680f70022 0x86c004813b0d8a 0x4607982f2800b 0x5e0ba81cb0559) (w 0x4943958a5509e9 0x13e37a86e1057a 0x166375813b0c6e 0x164068887f0de9))) (q (q (w 0x34ac0088017001a 0x19ac01f8045000a 0x1600e800b0342 0x3dc0e5807d009d) (w 0x1f1c00387af005a 0x2005c15d0c7e 0x9ec21c843d06a6 0x47438f840f0822)) (q (w 0x1f41c1803301a2 0x1dbc3e380070f5e 0x18fc00487ff104e 0x68433b866b02ba) (w 0x2c69589250df6 0x600e8005103a 0x120450040058252 0x73c0d08357024a))))) (q (q (q (q (w 0x47c3d487b10e5e 0x1e7c3d1809d0f4a 0x140008009000e 0x3607982148017) (w 0x5d40e582331bc6 0x1efc4b585948023 0x140c03e803301ee 0x763e687c70dd6)) (q (w 0x3b40a0805b0335 0x4403e838300f2 0x17cc0b986fc807f 0x19dc09d86c502ba) (w 0xfc11b80458342 0x4ec35b801d0022 0x2c0028001023e 0x24cc0368200803b))) (q (q (w 0x1fac18983570722 0x1fcc3e987e70fb6 0x1a2c00e8031171a 0x2408f81af0cb2) (w 0x2e000800b000a 0x408f8007008d 0x157c4b6401d8016 0xd24240859f0072)) (q (w 0xcac437833f068e 0xae45ff818901ca 0x9bc144829d0196 0x8cc0ee835b1866) (w 0x240ba81cb02fe 0xc609d86c5023e 0x306c04a802b00c5 0x5ec019805300b6)))) (q (q (q (w 0x1baa015c07f0706 0xffc1ad802b008a 0x8dc398829d04de 0x47c361821d0062) (w 0x2c00e80050002 0x8dc10387f6800b 0x1d5c3f087bb0fd6 0x408f8589000a)) (q (w 0xb9c5ec40018016 0xba4504807d0706 0x27439782bd053a 0xc12002c0070f3e) (w 0xd52005c11700f2 0x5440bc8297096e 0xd3c00f8a8517ca 0x155406c82d103f6))) (q (q (w 0x760028001022e 0x7411b8731034d 0x1600280010022 0x8dc05e805700e1) (w 0x45c004817f0e62 0xb9c15a401d8002 0xe0c03c8075016e 0x400386e900fa)) (q (w 0xad40c98d08803f 0x5d40e58233005a 0x1b8408b85550012 0x4ec31b8253057a) (w 0x24c18183048057 0x1bac15f802b046e 0x4ec31b8253003a 0x400f8117000a)))))) (q (q (q (q (q (w 0xdd40ff84b8800b 0x7fc116401d82f6 0x7600e845508b2 0x1417a82ef0635) (w 0x378a000c0070002 0x5ac0768d7f05ce 0x4014807d0706 0x7943804005800e)) (q (w 0xafc2db80110dea 0x1437585ab0e06 0x47c00380010052 0x4c01e8ad6803f) (w 0x16b403080490dfa 0x554380401382d6 0x4c38182bf0dfa 0x4e00080090dd6))) (q (q (w 0x89405f855f0175 0x1fc3988de304ba 0x14cc30f82370e06 0x4c00880d30dfa) (w 0xa40b5800d003e 0x4e0028001000e 0x2f9406980e70075 0x140b581170022)) (q (w 0x1c00080290026 0x31ec02a8d4a800b 0x4e1448c810c3e 0x52c0288c1d0495) (w 0x27a40b3811d01a2 0xd0463d8d4b00de 0x35fc009824d003a 0x5ac0038029000a)))) (q (q (q (w 0x1040a0401f8002 0x1f41c1807901da 0x93400e801f050e 0xa40028d7f0026) (w 0x7e000816b000e 0x74422a81b5012d 0x262015c5a10b46 0x14c01583dd036a)) (q (w 0x31ec6a5806f13d2 0x862009cd7f0026 0x2ea015c3dd0b36 0xac03e815704c2) (w 0x74017801f0026 0x5ac00280070052 0x1c014800b0002 0x5c014400b8002))) (q (q (w 0x2c0b5800d000e 0x34c00080070052 0x5ac002800b004e 0x1600380010052) (w 0x1fac25e83a517f1 0x96c3ed811f086a 0xe0c06881330086 0x6400a800f00fa)) (q (w 0x196433587d30626 0x5ac3f381af0342 0xbd418b85590682 0x1c014800905de) (w 0xcc08380050002 0x401480050ab2 0xc4c6c54001800e 0x1600d823f0bb2))))) (q (q (q (q (w 0x1c5438c887f0e3d 0x68433581fc800f 0x2e2dc80008013 0x2006c5bb0001) (w 0xabc0004013827e 0x5e0988000802b 0x200cc1370001 0xadc000401b8b5e)) (q (w 0x7e14f8000803b 0x2013c2230001 0x78c000402b809a 0xbe1548000805b) (w 0x2018c2cd0001 0x444000403391ea 0xee50e80008073 0x201eca890001))) (q (q (w 0xd84000403f972a 0x1161b380008083 0x2023c36f0001 0x36dc0004049927e) (w 0x13e2968000809b 0x2028c23d0001 0xca400040538106 0x15e051800080ab)) (q (w 0x202cc0c90001 0xcbc000405b867a 0xde01b800080bb 0x2030c0af0001) (w 0x12b4000406581ae 0x1a64cc800080cf 0x2001c0030001 0x6cc02a40018452)))) (q (q (q (w 0x3734056406b850e 0x27243fd406f80ee 0x1be037805e80e3 0x152039cd6908f5) (w 0xac0e481eb0506 0xc02e405580d6 0xe403740038056 0x40c02f40759322)) (q (w 0xdc4c8803904a2 0xdc4c8806e80ef 0x1d601b807480df 0x1d7a03dc3bd00ed) (w 0x474027803307f6 0x59a027c01905ce 0x5a203dc99100f6 0x17a040c0f3010a))) (q (q (w 0xd640298251006a 0xd601b89910072 0x1ba01cc0430c99 0x11c034404385ce) (w 0x2cec0b4405380ae 0xd6a02ac02d00aa 0x2eec1b140498092 0xec3af4057806e)) (q (w 0xe1c04285f1000a 0x5941d280d100da 0xdc1b584bd02c6 0x1c0c07f802080bf) (w 0x17c0ba80eb0036 0x196c03a831f0706 0x57431f81a10cd6 0x8600680370016))))))))) (q (q (q (q (q (q (w 0x17c41c483570685 0x108c25a81bb074a 0x1b04125885b0902 0x196c18f8021023a) (w 0x1adc0d086770cd6 0x1a2c03a80710276 0xdc006800b035e 0x17e4d181ba8043)) (q (w 0x1be35a89c30ebd 0x2fa401d82c1070e 0x344023805f02f2 0x8421a8025022a) (w 0x1adc3458071077e 0x4ec0d781770cd6 0x2c03a831f0342 0x8600f8037001a))) (q (q (w 0x5e401d827902c9 0x30c4101864c804b 0x7a02fc75f0e12 0x19ac012800d000a) (w 0x59406883870342 0xdc18f837b02c6 0x242002c02102d6 0x1ad43af81a1077e)) (q (w 0xc7c00f82c10066 0x64005811d006e 0x14009807b05ce 0x7a038c02102d6) (w 0x17c10a80d10046 0x640d0866b0052 0x840b5807b05ce 0xc7c03880050026)))) (q (q (q (w 0x3401a4005806e 0x8e04386de8043 0xa601b8bb3008d 0xad201ac0870dd1) (w 0x9e4014816906be 0xae401a4029804a 0x34405c8007003a 0x12a003c1a10cd6)) (q (w 0x18fc04380b304de 0x75437a403582ba 0x1ba2025c9ed05b2 0x1c033804b006a) (w 0x1c0c29782d503a6 0xe0c00d80290dfa 0x3401281af130a 0xc7c01080050016))) (q (q (w 0x1c52003c01f006e 0x10a010c2d9010e 0xa6003800b0026 0xb04240824b0065) (w 0x47422e81790846 0x216c1ab89348067 0x270407f40358496 0x8401a88250e76)) (q (w 0x57431f81a10cee 0xc7c36080330036 0x68433b8017023a 0x2c00380130052) (w 0x1e00f8037000a 0x1401b816d00ed 0x86003816b0016 0x16415c81d3007d))))) (q (q (q (q (w 0x17c460b8d6b00e6 0xe941da84810136 0x10d425e89f10972 0x196c0b5831f0012) (w 0x34409d86c50342 0x5941cd806d003e 0xdc1c1802502c6 0x34010800702d6)) (q (w 0xbfc25c40098016 0x92c03e848101a2 0xc7c019814b01a6 0x5c08e816b006e) (w 0x19ac0038009003e 0x16002800d0342 0xf2003c2eb0319 0x2cec02e81690392))) (q (q (w 0x260028081005a 0x34c14e827f0dbd 0x14cc00e82b90022 0x2402d80050706) (w 0x1fc13280628023 0x240088069008e 0x9b2004c0050102 0x6400380151676)) (q (w 0x46002800905ce 0x4e173801300ad 0x227200ac0f304d9 0x64173804d00de) (w 0x860428062802f 0x6bc3458013002e 0x378a00bc0370016 0x4400b8027002a)))) (q (q (q (w 0x241738019000e 0x9bc0244009800a 0x144069829d0082 0xe0c299801d0572) (w 0x14004806b00aa 0x2402980048023 0x4600280810022 0x34407980391761)) (q (w 0x9b40108068802b 0x1c0d0866b002a 0xb9c00c80130006 0x34005801f0022) (w 0x7a001c0050012 0xc015800580c2 0x14401f8066800f 0xfa008c19d0013))) (q (q (w 0x4e4c8835903e6 0x282400ac0cd0dd1 0x7400082090076 0x31d40d582e90572) (w 0x2c1e081770c4a 0xdc032819d0706 0x34a00bc003000e 0xdac0cc80218076)) (q (w 0x4400b816b06e6 0x1c0a7803700ca 0x12003c01f0006 0x1600180070346) (w 0xc015814f0331 0x6fa003c01905ce 0xc00282e70032 0x4603c8044800b)))))) (q (q (q (q (w 0x11542d184850969 0xbfc4e040179866 0x33c2d180d10152 0xec147801708ee) (w 0x7cc374807f0332 0xcb40d5800d005e 0x18940d0866b0782 0x4c005800902ee)) (q (w 0x44002801b029e 0x68c0ce802b000e 0x16001803700ca 0x52004c0230dd1) (w 0x82401d800905b6 0x1894002801d0002 0xf0419681770356 0x1c009814f0016))) (q (q (w 0x19400881a30056 0x82000c003006e 0xdac01f81990062 0x44000816b02c6) (w 0x68c0158007029e 0x7c01b800300ca 0x26441e08d088003 0x19401582e50016)) (q (w 0xc0008117006e 0x13c4594001803e 0xe00c82e70d6a 0x2002c00f0001) (w 0xbc4000400785de 0xc03282368013 0xdc00583830022 0x140008861000a)))) (q (q (w 0x75400d87f68007 0x1a4c00687db003e 0x1f4c00587eb0306 0xe8c00080030fce) (w 0xe03c8009000e 0x186ef0001 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h24 h32 h55 h56 h59 h79 h112 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4109,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1178 u88 88) u119 119),(R u98 Z2161 98),Z3489⟩,⟨(R u79 Z341 79),Z1423,Z2329,Z3773⟩,⟨Z595,(R u98 Z1735 98),Z2647,(R Z3916 u8 8)⟩,⟨(R u112 Z821 112),(R u98 Z1944 98),Z3007,Z4016⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1273,(R Z2196 u59 59),Z3572⟩,⟨(R u1 Z414 1),(R Z1469 u61 61),Z2374,Z3828⟩,⟨Z626,Z1780,(R (R Z2722 u55 55) u61 61),Z3935⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4157,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1323 82),Z2239,Z3620⟩,⟨(R u65 Z452 65),Z1507,Z2488,Z3866⟩,⟨Z669,(R u98 Z1827 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3955⟩,⟨Z963,Z2077,Z3194,Z4055⟩⟩,⟨⟨Z275,Z1370,Z2276,Z3706⟩,⟨(R u79 Z539 79),(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2587 82) 98),(R Z3896 u8 8)⟩,⟨(R (R u79 Z772 79) u111 111),Z1881,Z2966,Z3995⟩,⟨Z1057,Z2116,Z3323,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2171,Z3496⟩,⟨Z345,Z1430,Z2339,Z3787⟩,⟨Z600,(R u98 Z1740 98),(R u56 Z2664 56),Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,Z3071,(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1285,Z2211,Z3579⟩,⟨(R u1 Z423 1),(R u125 Z1480 125),(R u63 Z2396 63),Z3835⟩,⟨Z638,Z1791,(R u125 Z2744 125),Z3941⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2017 56),(R u127 (R u125 Z3151 125) 127),Z4040⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1331 82),Z2252,Z3639⟩,⟨Z491,Z1519,Z2525,Z3875⟩,⟨Z704,(R u98 Z1838 98),Z2922,Z3960⟩,⟨(R u82 Z998 82),Z2091,(R (R Z3199 u61 61) u64 64),Z4060⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3721⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),(R Z3901 u8 8)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1894,Z2972,Z4002⟩,⟨Z1069,(R u34 Z2128 34),Z3328,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1248,Z2177,Z3505⟩,⟨Z386,(R Z1442 u96 96),(R u112 Z2357 112),Z3801⟩,⟨Z611,Z1751,Z2693,Z3926⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),(R (R Z3093 u59 59) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3595⟩,⟨(R u65 Z437 65),(R u125 Z1491 125),(R u112 Z2476 112),Z3847⟩,⟨(R u79 Z647 79),Z1796,(R u56 Z2756 56),Z3945⟩,⟨(R (R Z940 u20 20) u23 23),(R u112 Z2052 112),(R u127 (R u125 Z3161 125) 127),Z4045⟩⟩,⟨⟨(R u65 Z221 65),Z1344,Z2257,Z3670⟩,⟨Z512,(R Z1547 u96 96),Z2541,Z3880⟩,⟨Z720,Z1852,(R (R Z2938 u59 59) u61 61),Z3984⟩,⟨(R u82 Z1012 82),Z2097,Z3220,Z4079⟩⟩,⟨⟨Z329,(R u32 Z1395 32),(R u125 Z2308 125),Z3735⟩,⟨Z554,(R u98 (R u65 Z1692 65) 98),Z2623,(R Z3906 u8 8)⟩,⟨(R u79 Z804 79),(R u34 Z1910 34),Z2990,Z4006⟩,⟨Z1075,(R u98 Z2145 98),Z3337,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1262,Z2185,Z3553⟩,⟨(R Z403 u88 88),Z1447,(R u112 Z2368 112),Z3808⟩,⟨Z616,Z1768,Z2706,Z3930⟩,⟨(R u82 Z902 82),Z1997,Z3112,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R u18 Z1303 18),Z2227,Z3615⟩,⟨(R u65 Z446 65),Z1500,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3859⟩,⟨(R u79 Z657 79),(R u34 Z1810 34),(R u56 Z2871 56),Z3950⟩,⟨Z952,Z2065,(R u127 (R u125 Z3165 125) 127),Z4051⟩⟩,⟨⟨(R u65 Z233 65),(R Z1364 u59 59),(R u112 Z2266 112),Z3684⟩,⟨Z521,(R u63 Z1566 63),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R u79 Z752 79),Z1867,(R u125 Z2957 125),Z3991⟩,⟨(R (R Z1046 u22 22) u23 23),Z2111,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4083⟩⟩,⟨⟨(R u79 Z334 79),Z1404,(R u125 Z2319 125),Z3741⟩,⟨Z558,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),(R Z3911 u8 8)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u98 Z1936 98),Z2995,Z4012⟩,⟨(R Z1126 u88 88),(R u98 Z2154 98),Z3449,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4111,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2163 98),Z3491⟩,⟨Z342,Z1424,Z2335,Z3774⟩,⟨Z597,(R u98 Z1736 98),(R u56 Z2652 56),(R Z3917 u8 8)⟩,⟨Z830,(R u98 Z1948 98),Z3012,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1274,Z2198,Z3574⟩,⟨(R u1 Z417 1),(R Z1470 u61 61),Z2375,Z3829⟩,⟨Z627,Z1781,(R (R Z2724 u55 55) u61 61),Z3937⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),(R (R Z3120 u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨Z194,Z4159,Z194,Z194⟩,(R u82 Z1325 82),Z2243,Z3632⟩,⟨Z455,Z1510,Z2499,Z3868⟩,⟨Z671,(R u98 Z1828 98),Z2912,Z3956⟩,⟨Z964,Z2083,Z3196,Z4057⟩⟩,⟨⟨Z277,Z1375,Z2277,Z3716⟩,⟨Z541,(R (R u32 Z1629 32) u64 64),Z2594,(R Z3898 u8 8)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1882,Z2968,Z3996⟩,⟨Z1063,Z2117,Z3324,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,Z2172,Z3498⟩,⟨(R u79 Z346 79),Z1436,Z2348,Z3789⟩,⟨Z601,(R u98 Z1742 98),(R Z2671 u20 20),(R Z3922 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3085,(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3589⟩,⟨(R u1 Z424 1),(R u125 Z1482 125),(R u63 Z2399 63),Z3837⟩,⟨(R Z639 u15 15),Z1792,(R u125 Z2746 125),Z3942⟩,⟨Z917,(R u112 Z2039 112),(R u127 (R u125 Z3152 125) 127),Z4042⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4166,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),(R u112 Z2254 112),Z3641⟩,⟨(R Z509 u66 66),Z1532,Z2537,Z3876⟩,⟨Z706,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨(R u82 Z999 82),Z2093,(R (R Z3200 u61 61) u64 64),Z4062⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3722⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),(R Z3902 u8 8)⟩,⟨Z777,Z1901,Z2977,Z4003⟩,⟨Z1071,(R u34 Z2131 34),Z3331,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1256,Z2179,Z3517⟩,⟨Z388,(R Z1443 u96 96),(R u112 Z2358 112),Z3803⟩,⟨Z612,Z1763,(R Z2696 u120 120),Z3927⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,(R (R Z3094 u59 59) u64 64),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1296 18),(R (R Z2222 u111 111) u123 123),Z3596⟩,⟨(R u65 Z440 65),(R u125 Z1492 125),(R u112 Z2479 112),Z3849⟩,⟨(R u79 Z648 79),Z1799,Z2761,Z3947⟩,⟨Z948,(R u112 Z2055 112),(R u127 (R u125 Z3162 125) 127),Z4047⟩⟩,⟨⟨(R u65 Z225 65),Z1349,Z2258,Z3680⟩,⟨Z515,(R Z1548 u96 96),(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨Z721,Z1854,(R u125 Z2944 125),Z3985⟩,⟨Z1023,Z2102,Z3222,Z4080⟩⟩,⟨⟨(R u79 Z331 79),Z1398,Z2309,Z3737⟩,⟨(R u79 Z555 79),(R u98 (R u65 Z1694 65) 98),Z2630,(R Z3907 u8 8)⟩,⟨(R u79 Z805 79),(R u34 Z1916 34),Z2991,Z4007⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3339,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4126,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1264,(R Z2191 u59 59),Z3555⟩,⟨(R Z404 u88 88),Z1452,(R u112 Z2369 112),Z3823⟩,⟨Z617,Z1770,Z2710,Z3932⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),Z3113,(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,(R u82 Z1316 82),Z2231,Z3616⟩,⟨(R u65 Z447 65),(R u32 Z1501 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3860⟩,⟨(R u79 Z658 79),(R u34 Z1811 34),(R u56 (R u24 Z2872 24) 56),Z3951⟩,⟨Z960,Z2067,(R u127 (R u125 Z3166 125) 127),Z4052⟩⟩,⟨⟨(R u65 Z237 65),(R Z1366 u59 59),(R u112 Z2267 112),Z3686⟩,⟨Z522,(R u32 (R u24 Z1617 24) 32),(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨(R u79 Z755 79),Z1868,Z2958,Z3992⟩,⟨Z1051,Z2112,Z3317,Z4084⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1406 32),(R u125 Z2321 125),Z3756⟩,⟨Z562,(R u98 Z1730 98),(R Z2644 u123 123),(R Z3912 u8 8)⟩,⟨(R u112 (R u79 Z812 79) 112),(R u98 Z1938 98),Z2997,Z4013⟩,⟨Z1167,(R u98 Z2157 98),Z3458,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4112,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2166,Z3493⟩,⟨(R u79 Z343 79),Z1428,Z2336,Z3784⟩,⟨Z598,(R u98 Z1737 98),(R u56 Z2653 56),Z3918⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z3016,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1277,Z2200,Z3575⟩,⟨(R u1 Z420 1),(R Z1471 u61 61),Z2380,Z3830⟩,⟨Z628,Z1789,(R (R Z2726 u55 55) u61 61),Z3938⟩,⟨(R u82 Z912 82),Z2011,(R (R Z3122 u123 123) u128 128),Z4038⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1328 82),(R Z2249 u48 48),Z3635⟩,⟨Z460,(R u32 Z1513 32),Z2511,Z3873⟩,⟨Z675,(R u98 Z1836 98),Z2920,Z3958⟩,⟨Z966,Z2086,Z3197,Z4058⟩⟩,⟨⟨Z287,Z1381,Z2278,Z3718⟩,⟨(R u79 Z543 79),Z1659,Z2598,(R Z3899 u8 8)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1892,Z2969,Z3997⟩,⟨Z1064,(R u34 Z2122 34),Z3325,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1239,Z2174,Z3500⟩,⟨Z349,Z1440,Z2349,Z3791⟩,⟨Z607,(R u98 (R Z1745 u66 66) 98),Z2681,Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),Z3091,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,(R Z2218 u111 111),Z3591⟩,⟨(R u1 Z426 1),(R u125 Z1483 125),(R u112 Z2472 112),Z3839⟩,⟨(R u79 Z645 79),Z1794,(R Z2749 u119 119),(R Z3943 u23 23)⟩,⟨Z937,(R u112 Z2042 112),(R u127 (R u125 Z3153 125) 127),Z4043⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4167,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1337,(R u112 Z2255 112),Z3642⟩,⟨(R Z510 u66 66),Z1534,Z2538,Z3877⟩,⟨Z718,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨(R u82 Z1000 82),Z2094,(R (R Z3201 u61 61) u64 64),Z4063⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3725⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),(R Z3904 u8 8)⟩,⟨(R u32 Z789 32),Z1903,Z2978,Z4004⟩,⟨Z1072,(R u34 Z2132 34),Z3333,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1259,Z2181,Z3521⟩,⟨(R Z400 u88 88),(R Z1445 u96 96),(R u112 Z2359 112),Z3805⟩,⟨Z613,Z1764,(R Z2699 u120 120),Z3928⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1988,(R (R Z3096 u59 59) u64 64),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1297 18),Z2223,Z3613⟩,⟨(R u65 Z441 65),(R u125 Z1493 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3854⟩,⟨Z650,(R u34 Z1801 34),(R u56 Z2767 56),Z3948⟩,⟨Z950,(R Z2060 u120 120),(R u127 (R u125 Z3163 125) 127),Z4048⟩⟩,⟨⟨(R u65 Z231 65),Z1355,(R u112 Z2261 112),Z3682⟩,⟨Z516,(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨Z723,Z1860,(R u125 Z2955 125),Z3986⟩,⟨Z1043,Z2103,(R Z3229 u128 128),Z4081⟩⟩,⟨⟨Z332,(R u32 Z1400 32),(R u125 Z2310 125),Z3738⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1695 65) 98),Z2636,(R Z3908 u8 8)⟩,⟨(R u112 (R u79 Z807 79) 112),(R u34 Z1922 34),Z2992,Z4008⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3341,Z4101⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1265,(R Z2193 u59 59),Z3559⟩,⟨(R Z405 u88 88),Z1453,(R u112 Z2370 112),Z3826⟩,⟨Z618,Z1777,Z2719,Z3933⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),Z3117,(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z187,Z4155,Z187,Z187⟩,(R u82 Z1319 82),Z2232,Z3618⟩,⟨(R u65 Z449 65),(R u32 Z1503 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3861⟩,⟨(R u79 Z659 79),(R u34 Z1813 34),(R u56 (R u24 Z2875 24) 56),Z3953⟩,⟨Z961,Z2070,(R u125 Z3175 125),Z4053⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u59 59),(R u112 Z2268 112),Z3697⟩,⟨Z528,(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨(R u79 Z761 79),Z1874,(R Z2962 u123 123),Z3993⟩,⟨Z1052,Z2114,Z3318,Z4087⟩⟩,⟨⟨Z336,(R u32 Z1407 32),(R u125 Z2322 125),Z3763⟩,⟨Z565,(R u98 Z1731 98),(R (R Z2645 u119 119) u123 123),(R Z3913 u8 8)⟩,⟨Z814,(R u98 Z1942 98),Z3003,Z4014⟩,⟨(R (R Z1176 u88 88) u95 95),(R u98 Z2158 98),Z3473,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1181 u95 95) u119 119),Z2170,Z3495⟩,⟨(R u79 Z344 79),Z1429,Z2337,Z3786⟩,⟨Z599,(R u98 Z1739 98),Z2655,Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,Z3017,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1282,Z2205,Z3578⟩,⟨(R u1 Z421 1),(R Z1473 u61 61),(R u63 Z2394 63),Z3833⟩,⟨Z637,Z1790,(R u125 Z2743 125),Z3939⟩,⟨(R u82 Z914 82),(R u56 Z2014 56),(R Z3123 u128 128),Z4039⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1329 82),(R u112 Z2250 112),Z3637⟩,⟨Z486,(R u32 Z1516 32),Z2512,Z3874⟩,⟨Z694,(R u98 Z1837 98),Z2921,Z3959⟩,⟨Z967,Z2088,(R (R Z3198 u61 61) u64 64),Z4059⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1389 u95 95) u123 123),Z2281,Z3719⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1663 1) 34),Z2610,(R (R Z3900 u8 8) u23 23)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1893,Z2971,Z3998⟩,⟨Z1065,(R u34 Z2125 34),Z3327,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1242,Z2175,Z3503⟩,⟨Z383,(R Z1441 u96 96),(R u112 Z2356 112),Z3800⟩,⟨Z610,Z1746,Z2682,Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),(R (R Z3092 u59 59) u64 64),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3593⟩,⟨(R u65 Z434 65),Z1490,(R u112 Z2474 112),Z3840⟩,⟨(R u79 Z646 79),Z1795,(R u56 Z2755 56),Z3944⟩,⟨(R (R Z938 u20 20) u23 23),(R u112 Z2046 112),(R u127 (R u125 Z3154 125) 127),Z4044⟩⟩,⟨⟨(R u1 Z213 1),Z1341,(R u112 Z2256 112),Z3651⟩,⟨(R Z511 u66 66),Z1546,Z2539,Z3879⟩,⟨Z719,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨(R u82 Z1011 82),Z2096,(R u125 Z3209 125),Z4064⟩⟩,⟨⟨(R u79 Z328 79),Z1394,(R Z2302 u61 61),Z3733⟩,⟨(R u79 Z551 79),(R u98 (R u65 Z1689 65) 98),(R (R Z2620 u55 55) u59 59),(R Z3905 u8 8)⟩,⟨(R (R (R Z799 u8 8) u15 15) u48 48),Z1905,Z2989,Z4005⟩,⟨Z1074,(R u34 Z2134 34),Z3335,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1260,Z2183,Z3524⟩,⟨Z401,(R Z1446 u96 96),(R u112 Z2367 112),Z3806⟩,⟨Z614,Z1765,Z2700,Z3929⟩,⟨(R u82 Z901 82),Z1991,Z3111,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1299 18),Z2226,Z3614⟩,⟨(R u65 Z443 65),(R Z1494 u95 95),(R u112 (R Z2483 u111 111) 112),Z3858⟩,⟨(R u79 Z656 79),(R u34 Z1802 34),(R Z2802 u120 120),Z3949⟩,⟨Z951,Z2064,(R u127 (R u125 Z3164 125) 127),Z4049⟩⟩,⟨⟨(R u65 Z232 65),(R Z1363 u59 59),(R u112 Z2262 112),Z3683⟩,⟨Z520,(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u79 Z751 79),Z1866,(R u125 Z2956 125),Z3990⟩,⟨(R (R Z1044 u22 22) u23 23),Z2106,(R u63 Z3246 63),Z4082⟩⟩,⟨⟨Z333,(R u32 Z1401 32),(R u125 Z2312 125),Z3739⟩,⟨(R u79 Z557 79),(R u34 Z1719 34),(R (R Z2641 u119 119) u123 123),(R Z3910 u8 8)⟩,⟨(R u79 Z808 79),(R u98 Z1932 98),Z2994,Z4011⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3445,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1267,(R Z2195 u59 59),Z3561⟩,⟨Z406,Z1455,(R u112 Z2371 112),Z3827⟩,⟨Z625,Z1778,(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),(R (R Z3118 u123 123) u128 128),Z4034⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1322 82),Z2233,Z3619⟩,⟨(R u65 Z450 65),(R u32 Z1504 32),(R (R u112 Z2487 112) u128 128),Z3862⟩,⟨(R u79 Z660 79),(R u98 Z1826 98),(R u56 (R u24 Z2878 24) 56),Z3954⟩,⟨Z962,Z2076,Z3177,Z4054⟩⟩,⟨⟨(R u65 Z239 65),Z1369,Z2273,Z3703⟩,⟨Z532,(R u32 (R u24 Z1620 24) 32),(R u98 (R u82 Z2586 82) 98),(R Z3895 u8 8)⟩,⟨(R (R u79 Z771 79) u95 95),Z1880,Z2965,Z3994⟩,⟨Z1053,Z2115,Z3321,Z4088⟩⟩,⟨⟨(R u79 Z340 79),(R u32 Z1413 32),(R Z2324 u111 111),Z3765⟩,⟨Z569,(R u98 Z1732 98),(R (R Z2646 u119 119) u123 123),(R Z3915 u8 8)⟩,⟨(R u112 Z818 112),(R u98 Z1943 98),Z3004,Z4015⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2160 98),Z3488,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
