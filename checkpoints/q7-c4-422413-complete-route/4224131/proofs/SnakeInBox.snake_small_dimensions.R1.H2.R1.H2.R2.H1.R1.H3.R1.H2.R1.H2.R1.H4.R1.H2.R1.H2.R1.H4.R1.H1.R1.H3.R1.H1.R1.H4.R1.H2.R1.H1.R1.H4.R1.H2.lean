import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2561585 : Store4 := (node (node (node (node (node (lf 90119) (lf 90068884532266470469812234) (lf 6241853525) (lf 3408207)) (node (lf 25840603750411) (lf 63225878470707) (lf 63229100089443) (lf 9664593936)) (node (lf 48932092846103) (lf 1531963) (lf 1657386792527724592) (lf 14362001443)) (node (lf 53330676293649) (lf 15638012103) (lf 3277079) (lf 14362001475))) (node (node (lf 4764917767) (lf 4094009387) (lf 12617969311018801217558) (lf 3162467)) (node (lf 7674638247921714299016) (lf 8929061900174174208146) (lf 2007269) (lf 10201563160)) (node (lf 17044376608779) (lf 35738222026797) (lf 68727329415221) (lf 11677491246)) (node (lf 1482921) (lf 15772246155) (lf 3260709) (lf 1015886))) (node (node (lf 900812294652502150) (lf 26941189316623) (lf 14564384981) (lf 3375473)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 62129454243881) (lf 10469900316)) (node (lf 85837127663781805736280084) (lf 1441187618644951072) (lf 1908953) (lf 12214599734)) (node (lf 100617059360903) (lf 15906611405) (lf 3277107) (lf 15435874405))) (node (node (lf 13624369291) (lf 62125695688749) (lf 14094516378) (lf 3391869)) (node (lf 47832447000599) (lf 100617260679318) (lf 129758144315562) (lf 15704342558)) (node (lf 18144022470681) (lf 98531217821732469624815622) (lf 3326211) (lf 128655343566906)) (node (lf 12416524455) (lf 62128917192781) (lf 3522881) (lf 1015920)))) (node (node (node (lf 1204359) (lf 102815948431499) (lf 7852433429) (lf 3359063)) (node (lf 43433863667727) (lf 102816619602099) (lf 133606435250403) (lf 10200793112)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 7852679219) (lf 1335397)) (node (lf 319523) (lf 14027399305) (lf 3293467) (lf 15704342595))) (node (node (lf 10134610055) (lf 7315365933) (lf 118211661586583) (lf 3178857)) (node (lf 1204243) (lf 4094107701) (lf 7047274535) (lf 95667980976156)) (node (lf 10404224881745549475850) (lf 68723570860061) (lf 1103514964915290292) (lf 11677769774)) (node (lf 1876149) (lf 7315497035) (lf 3211559) (lf 126458199326806))) (node (node (lf 1812062219) (lf 1360112928808026126) (lf 14564384921) (lf 3506545)) (node (lf 86321931657363) (lf 3825655831) (lf 15638012073) (lf 1335326)) (node (lf 121508719730837) (lf 598083) (lf 134155989614776) (lf 128655075131446)) (node (lf 6715398561535624495238) (lf 1504246261309063238) (lf 3211577) (lf 1876080))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 68725987057693) (lf 3539325)) (node (lf 84023517546404981246148614) (lf 35737953558553) (lf 62129722712141) (lf 11677319203)) (node (lf 35736342749209) (lf 127008023044231) (lf 3547567) (lf 548928)) (node (lf 15637815465) (lf 14027423888) (lf 3227973) (lf 15637815465)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 14832836821) (lf 3244381)) (node (lf 95667176464522) (lf 133603213615283) (lf 1876069) (lf 10201071640)) (node (lf 88520954929289) (lf 102816351084699) (lf 134706483585203) (lf 917539)) (node (lf 1368227) (lf 1663051) (lf 3408159) (lf 14362001486))) (node (node (lf 13355901063) (lf 15906218155) (lf 118211594469526) (lf 3359083)) (node (lf 3422740499) (lf 12416622771) (lf 128108608413863) (lf 10469531676)) (node (lf 10537361547) (lf 103916399665309) (lf 843863) (lf 11677859886)) (node (lf 56628540203047) (lf 7315628109) (lf 3309867) (lf 14362312790))) (node (node (lf 5033385995) (lf 792729753094504590) (lf 14832787659) (lf 3342709)) (node (lf 117108525703317) (lf 101717107957927) (lf 1630362445917470762) (lf 524318)) (node (lf 8117414157133615939732) (lf 1679561) (lf 1711436585662906428) (lf 12482773050)) (node (lf 3825541159) (lf 1712209) (lf 3506491) (lf 1876092))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 121510263619740) (lf 95667175669776)) (node (lf 118207768879239) (lf 101717107974297) (lf 110016824868412175078228012) (lf 12482723875)) (node (lf 53330676293663) (lf 5973286983) (lf 3326217) (lf 827456)) (node (lf 58827026571307) (lf 133605092925651) (lf 3162439) (lf 58827026571307)))) (node (node (node (lf 1543626759) (lf 8633859947400709554314) (lf 1761367) (lf 3473761)) (node (lf 82209907429036952849072140) (lf 133602945163411) (lf 958565) (lf 10201333784)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 134156727763122) (lf 1335420)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 3522847) (lf 15435874382))) (node (node (lf 84122371432583) (lf 12684992653) (lf 53332287348761) (lf 3244397)) (node (lf 10403111059) (lf 12685090997) (lf 127558852591782) (lf 10469810204)) (node (lf 837755303000948874) (lf 35738222010417) (lf 2007273) (lf 12214337590)) (node (lf 127005338443943) (lf 15906480331) (lf 3457327) (lf 15704342624))) (node (node (lf 10403045515) (lf 96768768655502) (lf 14765670602) (lf 3449251)) (node (lf 17044108140563) (lf 828762948696850582) (lf 130307900334251) (lf 786462)) (node (lf 1288047087694594070) (lf 125358554317000) (lf 3195139) (lf 12483035194)) (node (lf 7046832169) (lf 62127843434569) (lf 3408193) (lf 15436054630))) (node (node (lf 1171471) (lf 1466419) (lf 1585320401323098144) (lf 9664315408)) (node (lf 819738705199775878) (lf 12416639129) (lf 62129722499121) (lf 548899)) (node (lf 53328528777233) (lf 7047159881) (lf 3522833) (lf 917568)) (node (lf 58827026554891) (lf 14430134419) (lf 3244363) (lf 58827026554891))))) (node (node (node (node (lf 548871) (lf 102816082665643) (lf 7852466261) (lf 3457359)) (node (lf 43432789794827) (lf 63225878437907) (lf 106993846205060452603936802) (lf 133050571571216)) (node (lf 48932092846089) (lf 1414163272303001642) (lf 1657386792259289136) (lf 14362632278)) (node (lf 88521223381137) (lf 13490512009) (lf 3424537) (lf 786499))) (node (node (lf 9597689991) (lf 4094042157) (lf 119311441748167) (lf 3195235)) (node (lf 7674638256168252850316) (lf 1482805) (lf 1892455) (lf 10469228572)) (node (lf 32437673631771) (lf 35738222026781) (lf 13724904574675183108148) (lf 11677581358)) (node (lf 1876137) (lf 128656552321162) (lf 3309861) (lf 14362083414))) (node (node (lf 1138699) (lf 1360113478899417126) (lf 119311441764505) (lf 3408241)) (node (lf 14161436819) (lf 1499191) (lf 13282128667113555558440) (lf 133051376877596)) (node (lf 85837127663781805736280076) (lf 581699) (lf 1908921) (lf 12214640694)) (node (lf 127005875364007) (lf 14832738445) (lf 3309875) (lf 15436914790))) (node (node (lf 13624500363) (lf 35737416622121) (lf 1810525) (lf 3416479)) (node (lf 47830836371475) (lf 1515577) (lf 129207784521898) (lf 917534)) (node (lf 35736342749213) (lf 127008023060679) (lf 3350935) (lf 12483166266)) (node (lf 11342766217) (lf 62128917192777) (lf 3547567) (lf 16241361010)))) (node (node (node (lf 1335431) (lf 129205167038635) (lf 14564368595) (lf 3178841)) (node (lf 96216999387275) (lf 100617462112403) (lf 1053968771944571042) (lf 95667712540696)) (node (lf 84122774184073) (lf 103916399648939) (lf 7718330419) (lf 15435874339)) (node (lf 352291) (lf 15638143177) (lf 3391773) (lf 917571))) (node (node (lf 11208351879) (lf 11879686315) (lf 118761685926086) (lf 3211625)) (node (lf 1543675923) (lf 3825639445) (lf 6913024071) (lf 100066027552796)) (node (lf 102814874558611) (lf 68723839311925) (lf 942183) (lf 15369355310)) (node (lf 1026919682631073954) (lf 6241787981) (lf 3326247) (lf 128657222615126))) (node (node (lf 2885804043) (lf 97318524510375) (lf 14564368537) (lf 3539313)) (node (lf 99516071190675) (lf 3691405335) (lf 1049465172316979368) (lf 11677319198)) (node (lf 121508719730829) (lf 630857) (lf 68726792364093) (lf 12214730806)) (node (lf 8486285992611741450374) (lf 1504246261309063182) (lf 3359035) (lf 16241279077))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 12839366271999003951132) (lf 3383707)) (node (lf 100615582834835) (lf 35737953542169) (lf 68727060930637) (lf 11678277678)) (node (lf 53328528793625) (lf 117661167575174) (lf 3383707) (lf 639040)) (node (lf 15637881001) (lf 14027391120) (lf 3260741) (lf 15637881001)))) (node (node (node (lf 89070240874630) (lf 129204361715851) (lf 16443449557) (lf 3318163)) (node (lf 95667176464518) (lf 133602810945683) (lf 827491) (lf 10201096216)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 133605898215603) (lf 1335408)) (node (lf 1400995) (lf 58829174317131) (lf 3440927) (lf 786510))) (node (node (lf 13356032135) (lf 12685025453) (lf 1777753) (lf 3391851)) (node (lf 3422773267) (lf 12685058227) (lf 127008828350631) (lf 10469621788)) (node (lf 12550643867) (lf 103916399599773) (lf 843831) (lf 133052584837166)) (node (lf 88859811120682653817520134) (lf 7315496973) (lf 3326251) (lf 827488))) (node (node (lf 5033517067) (lf 96768768688294) (lf 14832787611) (lf 3211639)) (node (lf 954862087250813074) (lf 101717107957911) (lf 1630362445917274154) (lf 548894)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1711436585126035516) (lf 12482797626)) (node (lf 2751782921) (lf 53331750412365) (lf 3522875) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 53332555800657) (lf 100065222246416)) (node (lf 118209782161559) (lf 12416639157) (lf 130307900154029) (lf 12483584058)) (node (lf 35736342732825) (lf 7047028807) (lf 3178765) (lf 1876032)) (node (lf 58827831877675) (lf 118211795902611) (lf 3211591) (lf 58827831877675)))) (node (node (node (lf 2617368583) (lf 8633913990596238000266) (lf 5973401671) (lf 3490145)) (node (lf 82209907429036952849072136) (lf 133603213598867) (lf 1876195) (lf 126454038577176)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 133605831098546) (lf 100067235512366)) (node (lf 1417379) (lf 15772262603) (lf 3178789) (lf 15704342606))) (node (node (lf 92919001391241) (lf 15906349229) (lf 53332287332377) (lf 3309933)) (node (lf 12013723795) (lf 16443187381) (lf 127008761233574) (lf 15369207836)) (node (lf 51129237069837) (lf 35737953509409) (lf 2007257) (lf 12214362166)) (node (lf 100616656707719) (lf 13758980237) (lf 3506479) (lf 917600))) (node (node (lf 11476787339) (lf 96218677297294) (lf 120960373571738) (lf 3187075)) (node (lf 17044108140551) (lf 101167352135846) (lf 129207851638955) (lf 827422)) (node (lf 1288047087694594062) (lf 1630279) (lf 3227907) (lf 12483076154)) (node (lf 7046897705) (lf 62128917192783) (lf 3440961) (lf 15704391786))) (node (node (lf 25840603766799) (lf 32439284441139) (lf 1585320401323032608) (lf 117657408552976)) (node (lf 963853893275631750) (lf 12416622745) (lf 62129454063665) (lf 1335363)) (node (lf 53330676293661) (lf 5973286921) (lf 3326229) (lf 16241279040)) (node (lf 58827831861259) (lf 133605092909203) (lf 3293515) (lf 58827831861259))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218878664843) (lf 5973385237) (lf 3490127)) (node (lf 25840603750407) (lf 92487031301390908245950482) (lf 106994141352965631956762658) (lf 9664692240)) (node (lf 84626873552489231146975240) (lf 1414163272303001626) (lf 1990771) (lf 786467)) (node (lf 10805805208) (lf 14564335817) (lf 3522841) (lf 1876035))) (node (node (lf 11208302727) (lf 3288702989) (lf 119311441748119) (lf 3309923)) (node (lf 7674638256168252850312) (lf 3825639475) (lf 7047274595) (lf 10469269532)) (node (lf 32437673615379) (lf 68723839311931) (lf 16443662549) (lf 117659421818926)) (node (lf 1482925) (lf 1679437) (lf 3326245) (lf 14362124374))) (node (node (lf 1006739467) (lf 1360113478899417102) (lf 14564384969) (lf 3457393)) (node (lf 7748434236364146507923) (lf 3825655859) (lf 15638257865) (lf 10469998620)) (node (lf 86322065875085) (lf 614467) (lf 1777849) (lf 15369420854)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 3359031) (lf 15705350250))) (node (node (lf 7453250302387237781643) (lf 62125695688745) (lf 68725987057749) (lf 3473789)) (node (lf 47830836371463) (lf 35737953558581) (lf 1941613) (lf 16241279006)) (node (lf 53328528793629) (lf 118210990497927) (lf 3482023) (lf 133053390143546)) (node (lf 15637749927) (lf 62128917192721) (lf 3178821) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 129204227498123) (lf 14832804051) (lf 3211609)) (node (lf 96216999387271) (lf 133602945179827) (lf 1089997568963535010) (lf 100065759117336)) (node (lf 101715094462613) (lf 103916399648923) (lf 134706483716307) (lf 15436374118)) (node (lf 417827) (lf 15638012041) (lf 3490077) (lf 16241279043))) (node (node (lf 13355835527) (lf 12684992683) (lf 118761685926038) (lf 3309929)) (node (lf 1812111379) (lf 7852204085) (lf 128108608643271) (lf 102265050841116)) (node (lf 10537361555) (lf 68723839311917) (lf 942167) (lf 126455514972206)) (node (lf 1368103) (lf 7315529805) (lf 3162411) (lf 14362214486))) (node (node (lf 5033287691) (lf 97318524510351) (lf 14564270233) (lf 3277173)) (node (lf 117108257235091) (lf 3691307031) (lf 1925227) (lf 12214255646)) (node (lf 6936696433977169445004) (lf 696393) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 8486322021408760414342) (lf 1504246261309030414) (lf 3391803) (lf 16242221170))) (node (node (lf 112709673787531) (lf 62126769446957) (lf 14832803997) (lf 85771570872336)) (node (lf 118207768879251) (lf 35737953443865) (lf 68727060930605) (lf 12214255651)) (node (lf 35736342749201) (lf 126457260597382) (lf 3211529) (lf 14362001472)) (node (lf 15637749897) (lf 1728595) (lf 3293509) (lf 15637749897)))) (node (node (node (lf 2617319431) (lf 129205167022219) (lf 16443482325) (lf 3375457)) (node (lf 95667109314694) (lf 102816619585683) (lf 860261) (lf 10201186328)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 134156727894226) (lf 16241279011)) (node (lf 1466531) (lf 58829174300683) (lf 3473695) (lf 827470))) (node (node (lf 9740205152083120300038) (lf 11879686285) (lf 53332287348821) (lf 3506539)) (node (lf 10134659219) (lf 12148170901) (lf 127558852821190) (lf 117658213859356)) (node (lf 12550627475) (lf 103916332548268) (lf 712759) (lf 11677958190)) (node (lf 100617059377319) (lf 14027432139) (lf 3359023) (lf 1876064))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 14832722075) (lf 3252619)) (node (lf 954862087519248530) (lf 101717107859607) (lf 1630361895557480490) (lf 639006)) (node (lf 8117414155484147122316) (lf 1876169) (lf 3162371) (lf 12482887738)) (node (lf 7046766631) (lf 62127843434573) (lf 3350935) (lf 15435956326))) (node (node (lf 774704907479523466) (lf 97318524493969) (lf 53332555735073) (lf 102264245534736)) (node (lf 118209782145171) (lf 101717107875993) (lf 130307833233580) (lf 524323)) (node (lf 53328528777241) (lf 5973352521) (lf 3457297) (lf 15435874368)) (node (lf 32438747488267) (lf 16309199059) (lf 3342663) (lf 32438747488267)))) (node (node (node (lf 4764852231) (lf 1417261) (lf 5973401623) (lf 3514795)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 1908965) (lf 10201464856)) (node (lf 1269787) (lf 1548349) (lf 2007157) (lf 102266258800686)) (node (lf 1482915) (lf 13758980235) (lf 3195173) (lf 917582))) (node (node (lf 110511187435657) (lf 1433647) (lf 53332287234073) (lf 3342701)) (node (lf 14161207443) (lf 12685058197) (lf 1908841) (lf 126454307012636)) (node (lf 51131384569883) (lf 1441187618913452064) (lf 2007225) (lf 12214452278)) (node (lf 127005875314855) (lf 14832771277) (lf 3522863) (lf 16241279072))) (node (node (lf 13624270987) (lf 1450033) (lf 14765670554) (lf 3219847)) (node (lf 30238650343447) (lf 101167352135830) (lf 129758144512202) (lf 1875998)) (node (lf 1288047087694561294) (lf 47834058006599) (lf 3260675) (lf 15369453626)) (node (lf 7046766601) (lf 53331750412305) (lf 3473729) (lf 133056611369066))) (node (node (lf 43432789811215) (lf 63225878454323) (lf 1585320401054597152) (lf 9664462864)) (node (lf 1253401) (lf 12416524441) (lf 1657386792527921232) (lf 639011)) (node (lf 35736342700049) (lf 14027399367) (lf 3162391) (lf 1015872)) (node (lf 90067113590792198824411146) (lf 16309182611) (lf 3342667) (lf 90067113590792198824411146))))) (node (node (node (node (lf 1138823) (lf 129204361732267) (lf 7852499029) (lf 3539279)) (node (lf 43432789794823) (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 84628054144109948558278664) (lf 1414163272302936090) (lf 7852679267) (lf 1335392)) (node (lf 10805772432) (lf 15638077641) (lf 3244315) (lf 15435874371))) (node (node (lf 13355786375) (lf 7315267629) (lf 119311441649815) (lf 3342691)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 7047274567) (lf 10940022812)) (node (lf 32437673615371) (lf 68723570860085) (lf 16443662517) (lf 11677728814)) (node (lf 1876141) (lf 6241755211) (lf 3162407) (lf 15369683030))) (node (node (lf 1812045835) (lf 1360113478899384334) (lf 119311441666201) (lf 3482023)) (node (lf 10182981059645553156114) (lf 3825655847) (lf 15638257833) (lf 286750)) (node (lf 121508719763613) (lf 811075) (lf 15638143161) (lf 126456051843126)) (node (lf 127005875298439) (lf 43435743043599) (lf 3522871) (lf 917605))) (node (node (lf 9887797121271134789642) (lf 35737416622097) (lf 68725987057741) (lf 3506557)) (node (lf 47832447049751) (lf 35737953558569) (lf 68727060930667) (lf 1015838)) (node (lf 18144022437905) (lf 127007083520135) (lf 3514795) (lf 12483264570)) (node (lf 12416589993) (lf 14027423944) (lf 3195205) (lf 12416589993)))) (node (node (node (lf 1335435) (lf 102816082649227) (lf 16443416787) (lf 3277145)) (node (lf 79174434898054) (lf 102816485367955) (lf 1089999767986790562) (lf 102264782405656)) (node (lf 119307280507029) (lf 103916399583387) (lf 134706483716275) (lf 15704809578)) (node (lf 811043) (lf 8560262142083443769480) (lf 3359007) (lf 1015875))) (node (node (lf 11208417415) (lf 11611234445) (lf 118761685827734) (lf 3342697)) (node (lf 1812127763) (lf 7852236853) (lf 128108608643239) (lf 10469507100)) (node (lf 102814874558603) (lf 68723839311901) (lf 942135) (lf 128654538260526)) (node (lf 30239724216359) (lf 5436448781) (lf 3244331) (lf 133055269191766))) (node (node (lf 2885902347) (lf 96218744414351) (lf 977398781112287384) (lf 3309941)) (node (lf 99516339658901) (lf 11437233557518980268054) (lf 1630362445917470794) (lf 12482723870)) (node (lf 8117288054694580748428) (lf 11953940565911115726914) (lf 1711436585663037500) (lf 12214829110)) (node (lf 1384489) (lf 1504245711217672206) (lf 3473723) (lf 1015909))) (node (node (lf 95118293049483) (lf 62126769446953) (lf 14832738461) (lf 9663922192)) (node (lf 100615582834823) (lf 11511025036863824265240) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 53328528793617) (lf 1646665) (lf 3293449) (lf 786496)) (node (lf 1400875) (lf 14430150867) (lf 3342661) (lf 1400875)))) (node (node (node (lf 4764803079) (lf 6862972516324592599178) (lf 14832803989) (lf 3408225)) (node (lf 1187857) (lf 133603213631667) (lf 893029) (lf 117657945423896)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 134156727894194) (lf 16241680498)) (node (lf 1859747) (lf 12175202411205714526218) (lf 3490079) (lf 1876046))) (node (node (lf 9740205152083657170950) (lf 15906250925) (lf 53332287348809) (lf 3539307)) (node (lf 14161191059) (lf 16443154611) (lf 127558852821158) (lf 10469769244)) (node (lf 12550627467) (lf 103915929829532) (lf 1684408939645157430) (lf 102266795671606)) (node (lf 96218610196615) (lf 14832738507) (lf 3408175) (lf 15435874400))) (node (node (lf 11476770955) (lf 96768768688270) (lf 14161633435) (lf 3342711)) (node (lf 1237015) (lf 100617327796375) (lf 130307900334283) (lf 14362001438)) (node (lf 17044242358287) (lf 1745101) (lf 3187075) (lf 117660227125306)) (node (lf 3825606697) (lf 53331750412361) (lf 3375425) (lf 133056342933606))) (node (node (lf 918828892453707914) (lf 97318323159184) (lf 1585320401323098192) (lf 9664200720)) (node (lf 118209782145159) (lf 12416639145) (lf 130307430383788) (lf 1335360)) (node (lf 35736342732817) (lf 7047094345) (lf 3490065) (lf 15704342592)) (node (lf 58827831894059) (lf 16309215443) (lf 3162443) (lf 58827831894059)))) (node (node (node (lf 2617434119) (lf 3288703019) (lf 5839052823) (lf 3539297)) (node (lf 7674566190327676371080) (lf 8929043885775664726162) (lf 1941733) (lf 133051108442136)) (node (lf 17044376608787) (lf 35738222026805) (lf 68727329415253) (lf 11677466670)) (node (lf 1417385) (lf 129206375243915) (lf 3227941) (lf 16241279054))) (node (node (lf 900812294115631238) (lf 26941189349391) (lf 12691760790363645214744) (lf 3285391)) (node (lf 12013756563) (lf 16443220149) (lf 62129454243913) (lf 128653330300956)) (node (lf 51131384569877) (lf 1441187618913386528) (lf 16443449529) (lf 117659958689846)) (node (lf 127004935774343) (lf 15906513101) (lf 3162419) (lf 1015904))) (node (node (lf 11476885643) (lf 35737416622125) (lf 14765605018) (lf 3375485)) (node (lf 47830836387863) (lf 101167352037526) (lf 129758144512170) (lf 15435874334)) (node (lf 1318945) (lf 47834057990151) (lf 3293443) (lf 126456320278586)) (node (lf 11879653543) (lf 62127843434513) (lf 3506497) (lf 16241279088))) (node (node (lf 43433863553039) (lf 32439284424723) (lf 1859683) (lf 126453501706256)) (node (lf 48929945346057) (lf 833265998702641304) (lf 1657386792527921200) (lf 1335374)) (node (lf 53330676293657) (lf 14564270279) (lf 3211543) (lf 639043)) (node (lf 90068884478223274941366282) (lf 1089988771796639890) (lf 3359055) (lf 90068884478223274941366282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7a278c49709e1 0x19da3f2c26b04e2 0x1f963f2867104d2 0xd623f3c3db0791) (w 0x19ac2c747e9870a 0x5643f6c5d70fd7 0x1fc633585d68fdf 0x177a2f0c5690bc1)) (q (w 0x1fce2cb83410ace 0xd623fac4890969 0x19ac2da4447888e 0x1fe60b8847c8fef) (w 0x5743fdc7eb0c29 0x172e33585ca8ffb 0xb723f8c7f10b69 0x19ac32047ff85c6))) (q (q (w 0x3ac14c82dc9003 0x20162b485989007 0x19242bbc61d0aed 0x2026108825a900f) (w 0x1902405c29705b9 0x9a41a0480d8fee 0x16e43238594901f 0x204e19186c09023)) (q (w 0x19f240ac1f70489 0x12e240bc17102da 0xa6c0094819838a 0x196c2df481b832a) (w 0x16fe0cc82850b36 0x207612b805d09c1 0x175a40fc2b10539 0x208e18188218b96)))) (q (q (q (w 0xd3c30886550bd1 0x70c25b446b88d6 0xcfc3f6815c8c23 0x19843318616904b) (w 0x4a414c47b104f 0x15ac32f482b8e06 0x20be30e861a905b 0x191c30148318bbe)) (q (w 0x181630e86048c07 0x20b42c748338b76 0x20b63fd847a8b1f 0x20d633086630bb1) (w 0x20de09681310025 0x16442e6c6630b99 0x4cc37988369073 0x20f638c80129077))) (q (q (w 0x4a37bc6f70025 0x1bcc00947078e0e 0xd3c2b185ee8de7 0x110c223483f8b4a) (w 0x111e1fb842a8887 0x16e2420c831067d 0x177412385b98aca 0x15ac2da82469087)) (q (w 0x16d633585c48ad7 0x18222e2c2790609 0x15a432546098cd6 0x14d439c48458a06) (w 0x14d436b48478eda 0x1bbc00948498d9a 0x212e2b485bc8ddf 0x1d3a426c20504ad))))) (q (q (q (q (w 0x70c170484f8a6a 0x214e304861490a3 0x165a330c6630cc1 0x19742ce45678ace) (w 0x6aa2cbc1990b92 0xd3a2e4c7a70e06 0x1c640d547038bca 0x158c2d247198fa2)) (q (w 0xaac2f785638332 0x16412d42ab869e 0xc5405f82d10026 0x145a2d2c2030632) (w 0x215e24d88558942 0x216618b805f0629 0x138242dc3f90859 0x14b43bd485d8422))) (q (q (w 0x2fc009485f8eda 0x218e24484de90c3 0x17fa432c843067d 0x21a630a88678cd6) (w 0x180c2ca486b879a 0x352437c3cd10db 0x35615e84170292 0x12e20a4c86f02b9)) (q (w 0x70c12d44178386 0xc9419186c490df 0x1b0c191876490e3 0x1aa4197873490e7) (w 0x21de3f9815c90eb 0x4a177c59705dd 0x1bfc00945978dd6 0x126c25085148dff)))) (q (q (q (w 0x21ee107825690f3 0x21f6123881102b9 0x1eba0e5c1910395 0xb7243fc5310a56) (w 0x1912440c0eb052a 0x221628188838aca 0x221e03084e1091d 0x2226116823b09c1)) (q (w 0xefe24f83bf09ed 0xd02335c66b0c61 0x16c04e488b84ce 0x2004318488d80ae) (w 0x223e41a833c8c63 0xc5a448c3ef06b1 0xc12449c2b10572 0x155244ac33d1042))) (q (q (w 0x142cd88978cb6 0x7c40fc88998332 0x9143f8833e9137 0xb6613c82d8913b) (w 0x15562ab85550009 0x86a2abc6610c85 0x198c2db489f8456 0x228e20684709143)) (q (w 0x174a410c821060d 0x126c24645698ad2 0x172c32f448d832e 0x17c03084e28ba7) (w 0x7bc27284de914b 0x17427148a78a9e 0x20042ff48a980b6 0x1772400c5030bff)))))) (q (q (q (q (q (w 0x7bc12d45658aca 0x15962b286449157 0x95a322c13508b9 0xc12456c22d0466) (w 0x198c31942818502 0x20364068244915f 0x17da319c8a10c65 0xe5c2f285f78cb6)) (q (w 0x99c34048a1869e 0x22c611e82690e62 0x1182459c4e70aa5 0x139c28048b587ee) (w 0x22e619486ae916f 0x22ee01780330861 0x9da45ec41106b1 0x1841d148bf834a))) (q (q (w 0x230e40685009183 0x72a2dec8450b79 0xb8416e884583c2 0x1444b85e4918b) (w 0x9fc44c4897869e 0xa5c170427f84f6 0x232614b831a918f 0x1a2a41fc83f0331)) (q (w 0x122a465c71b05d2 0xdfc1b5448b8936 0x233e4208478919b 0x1922468c3e508f9) (w 0xfdc21648d38c3a 0x235e20a851491ab 0x11e246cc3f508ba 0x47423181590ff6)))) (q (q (q (w 0x236e1fb88b508b2 0x237623083b708b9 0x146a46fc0df02b1 0x12cc24648e1852e) (w 0x239641c830691c7 0x230622e88c108b1 0x133a473c32f0679 0xafc18a48e989ce)) (q (w 0x1fec23e48eb856e 0x562477c15b11db 0x8c02048f18246 0x186a479c0a70146) (w 0xa5c28b48d391a6 0x12fc1f184fc91eb 0x23e61d084e291ef 0x11f447dc8690791))) (q (q (w 0x23fe476815891fb 0x1c6a480c3db09f9 0x85446449038a66 0x241e2988724920b) (w 0x1cb2484c1df0395 0xbd416f490b920e 0x17bc1a7490d8376 0x243e29285148bdf)) (q (w 0x20d42a949118912 0x245610a881a9227 0x154a48bc36d0855 0xca418289198ba6) (w 0x2fc00981370e3a 0x20dc354811d04f2 0x1fec0ac48378dd6 0x1cd441b85189237))))) (q (q (q (q (w 0x118422c8463082a 0x218422e491d89ca 0x145428d84150742 0x218648e84d70dd6) (w 0x247630f85e111cd 0x10b22e3c5e30b8d 0x11e248fc42b0062 0x247c485491d923a)) (q (w 0x218643084590822 0x135e43084d7121d 0x218627e88d308ed 0x135a490c3150e39) (w 0x247c48b44d79222 0x1fee3fd815a922f 0x72a491c3db0a01 0x249616d82dd005e))) (q (q (w 0xd641e083b908b1 0xc0a26bc72b09ae 0x248248cc3251232 0x1c72490c31d064a) (w 0x39c0ac49278632 0x135c1fb89069253 0x196c2f2492b8e5a 0xb7a2f2c34f0c42)) (q (w 0x2f416e462183ce 0x24be0de84b6925b 0xa3428b4931898e 0x24c40d589338a4e) (w 0xd6429a84f30e36 0x1bac1fb83f50e4a 0x24ac24484d70e56 0x13ce2f4834e89af)))) (q (q (q (w 0x12d425b803306d5 0x236a375c4bd0bd3 0xdb421886cb01ae 0x1c7a46dc9170866) (w 0x3dc16f82e311ce 0x14cc38d88db1176 0x112434581750e5a 0x186c30e85df122e)) (q (w 0x245c1ed843308ee 0x11bc35487350e46 0xd641cd845908c6 0x242c39387310e56) (w 0x132e0f284ca8c37 0x236e293828d0a31 0x14622f6c5ed069d 0x5c4365490b8a4e))) (q (q (w 0x35c2cc815c9257 0x21a423d45998bc6 0x24de03e89358796 0x118249cc86b08f9) (w 0x110448b493b826e 0x186e30d872d120e 0x186a483c1ad05b5 0xe6c1ac49119222)) (q (w 0x13743958911127b 0x186e26b861b0912 0xd02488c07d02b5 0x65c245493f85d2) (w 0xa860ca82a08917 0x14a20e4c1910391 0x65c24745298942 0xa7e0ca829e891f))))))) (q (q (q (q (q (q (w 0x86a10bc193042d 0x64c10c421b8326 0x7360c881cc8433 0x13da14ec1950539) (w 0x127c27a44f7893e 0x207e0ca881e89eb 0x7fa44fc193113d 0xd0c1b041ff8316)) (q (w 0xe661a2839886c3 0x8021cbc345072d 0x125426142018316 0x148e24c85228987) (w 0xa12143c18d050d 0x125c2774285831a 0x7f60c581fc89df 0x12120d9c1890365))) (q (q (w 0x63c2414485831e 0x63e0c784868907 0x16fa243c0ef1219 0x65c44345bf831a) (w 0x226e0c5889a910f 0x122d2c19b0b49 0x1584002455f8abe 0x15662ac80048ac3)) (q (w 0x122adc55b0009 0x166c0cc40058aba 0x166e2ce81988abb 0x6622cec59f0331) (w 0x168c0cc459f8b42 0x16862f3834e8333 0x14da1a7c5eb069d 0x195c29b45a38ca6)))) (q (q (q (w 0x162e331858a8a6f 0x15d22c1c6590b05 0x18742c645758c8e 0x15e62f185788b1b) (w 0x17c22c2c5e30b09 0x196c2be45e38cb6 0x169e32d85a68afb 0x188a2d6c65b0b59)) (q (w 0x19742ac45e78cba 0x166e32e859a8ab3 0x156a2d0c65d0b41 0x19542ce455b8caa) (w 0x13ce32a84f28b3b 0x167a002c63f0009 0x18fc1a7459f8c7e 0x15be309856e869f))) (q (q (w 0x17ea2c4c6130b11 0x184c2af45eb8c26 0x17b630985ec8abf 0x15ea2b8c5d50ae1) (w 0x17542d5457b8baa 0x16ce2ea85b28b57 0x4a2b0c5d50ac1 0x67400941918322)) (q (w 0x65e0cb8012833b 0x4a0c9c1930025 0x66c0094195832a 0x175637d80128337) (w 0x4a2f8c7090025 0x1c3400945fb8d92 0x187638b80128c27 0x4a311c7130025))))) (q (q (q (q (w 0x1c3c009463f8d4e 0x2e00581aa8027 0x6aa007c00f0355 0xd1c24240118022) (w 0x120e1a384828357 0x6aa0c7c347031d 0x124c24141ab8926 0x63e249818e8907)) (q (w 0x221a242c49b091d 0x71c14e448f80be 0x191e169881e8927 0x72a329c5d30a9d) (w 0x2c0ca4025804a 0xc8c19e41cb801e 0x2405e88c48cab 0xc5c11682188caf))) (q (q (w 0x3406082198636 0x196e2b285008cb3 0xb7a2e1c55f0b85 0x103446b465d835a) (w 0x145c207851a8cc7 0x1b26436815a8d4f 0x7bc49046fb879e 0x39407185608e13)) (q (w 0xcb42b140e582ba 0x1f9443a833e8e1b 0xd7c1ae88968e1f 0xc942b2833e86bf) (w 0x1c5e44185008e27 0x23a427e847f0dd5 0x180443388af0c82 0x196c19f46eb89ce)))) (q (q (q (w 0x1b2636483ca8cb7 0xb6a40fc07d07be 0x9e43ff4887895e 0x3d407b85968fff) (w 0xc94099871c91af 0x2436473833d0d52 0xf224a0c3690861 0x17fc1e4494386b6)) (q (w 0x250c215494589fa 0x251e11884f69287 0x35c217494989c6 0x253601581909297) (w 0x18ea4a7c5ed0c59 0x18ee11484ef0bda 0x247c4a8c0b90b2d 0x1842cb4953885a))) (q (q (w 0x247c22c845d0172 0x255e1f78955885a 0x256627684eb107d 0x117a4adc4e709f9) (w 0x257e1c8895d823a 0x140a4b0c39108b1 0x195a4b1c3410aca 0xb421846578186)) (q (w 0x7600e836092cb 0x15324b3c17f0679 0x18e4277496989ce 0x18e61b184b489df) (w 0x761e5801d0791 0x10ba4b5c48909b9 0xe9c1e4496d81e6 0xfd430d43ab8756)))))) (q (q (q (q (q (w 0x165a4b7c72b06b2 0x116422f83f90262 0xf24026839892e3 0x3dc4a0404d879a) (w 0xec41d384ce9283 0x25561fb895492e7 0x25ba4bac5630c5d 0x4c4238496f8736)) (q (w 0x209c23c4977916a 0xe2c21549798aa2 0x25ee30d83630fea 0xe841a8835312ed) (w 0x22d24bbc3f70c36 0xe8422f497d8262 0xd4427b497f826e 0x25ac27184d70462))) (q (q (w 0xd9c25d49818912 0x122414c8597038e 0x12ec1c084b69307 0x261e1b4842e930b) (w 0xc6c18c82b3053d 0x262e41681589313 0x8544c6c12f0631 0x2e405f82dc931f)) (q (w 0x264e1ad84b49323 0x117428c811d0b89 0x196606186588b8b 0x1c7c0bb870f0e3d) (w 0x13f20bbc6710d52 0xe8c22f467189d6 0x265614b82da8e1f 0x265e237846d06b1)))) (q (q (q (w 0x137427183c1128d 0x16742d781fe928f 0x266e2a084b89333 0x267602685f70e05) (w 0x130a1b2c365085d 0x209c2a9494f929e 0x11a4194899f88f6 0x12d401981c89343)) (q (w 0xac415049a3896e 0x1cc24d2c2e105be 0x265c35449a787b6 0x130c0fe836f1342) (w 0x134431785af072a 0x141c2b1859d11d2 0x154c0ec82230a42 0x139c27e85010a9a))) (q (q (w 0x19ac37487290e56 0x198430c88830c2a 0x26a6231847b0c2e 0x26ae1b18445085d) (w 0x26b6222844106b1 0x261a31cc4c50c71 0x17c2cb49af81ee 0x116422f84e307f2)) (q (w 0x1cac31c83590736 0xd8c1fc842a9363 0xe6c1d083590b2e 0x13944d049b38e56) (w 0x165c09b848f0e3a 0x117c4b883f90d52 0x26bc4d889b308b2 0x1cac4ab852f0e36))))) (q (q (q (q (w 0x1c9439383db0e66 0x21d4136833e9363 0x71c2af89710332 0xbac06c80db0106) (w 0x56c25c82ed1196 0x108c08e890d02b2 0x116422f85e1100a 0x1fe41cd868b0c3e)) (q (w 0x10cc2a089ad0892 0x5c429687251362 0x1cac398871f07b6 0x1ccc37487210e52) (w 0x232e39a86cb0e4e 0x26c6232843508ed 0x26ce25a837f0bd1 0x26d6226844b06b1))) (q (q (w 0x1cb24dbc52d0e49 0x1ccc46589b98a56 0x10441de87e89197 0x26ee0b8871e8fd3) (w 0x250e1c884511285 0x24841928837124d 0x136427b85531112 0x118c39a84e50782)) (q (w 0x123c4a944d9928e 0x1542247c72b08c2 0x1c7419283030a12 0x123c1fc8597042a) (w 0x251c26c84e103de 0x1c6c4d7871f1286 0x1984296852f0e4a 0x185430b856910ce)))) (q (q (q (w 0x1ccc4dd847b0c3e 0x1cc41ed84630e6a 0x16c0118094891f 0xcfc12e80a3014e) (w 0x1c7c0c2817710ea 0x11bc34584e102d6 0x11241cd83c10786 0x187c39285e1135a)) (q (w 0x10cc3f484770a5a 0x118c399872b091e 0x26e4393873107b6 0x8e36588cb0e66) (w 0x5de04d80ff02b9 0x253a247c3250679 0x13f4280837903b2 0x10bc25882de89b3))) (q (q (w 0x232e096845c906f 0x25c41ce859707f2 0x21d4234899e9243 0xd640b889210d52) (w 0x26bc4ab86390e3e 0x14b429787250e36 0x1cac39883db09ce 0xcfa490c7350e66)) (q (w 0x258447e4927864a 0x255e219835b0846 0x1c9427e84bd096a 0x11f430c852d1106) (w 0x26da4b0c3db0866 0x25840b5868b0892 0x1ccc490873109ce 0x26e439a872f090a)))))))) (q (q (q (q (q (q (q (w 0x8c36587330e4e 0x26ec4d487309243 0x1cbc39984a3134e 0x248439989b90e6a) (w 0x8e36587270046 0xc5418c80bf053d 0x15742d681fc9243 0x258614a82e083fb)) (q (w 0x4624b8c2bf0a51 0x1c4c281499f8076 0x26a628384ce8e27 0x1c94298896b0e59) (w 0x102c1ac83f70736 0x1cac1c5861b09ae 0x26cc211861a89af 0x26de3fa848906fe))) (q (q (w 0x1c9422283f70c35 0x135c4db872d0a62 0xe0421544d78046 0x223c2a8461b8c36) (w 0x186e1fb861a911f 0x1cb4262896f1301 0x186e30d87250a62 0x10b439688d71205)) (q (w 0x25541fb897712f6 0x240e1fe851a91af 0x26041d085971306 0x122425b85e9038e) (w 0x14d4298871b0e5a 0x135c30d88d70e4a 0x139c43044d78046 0xd34261461b87b6)))) (q (q (q (w 0x193431584a30a46 0x14542cf859b0916 0x76428e82af0446 0x1984280854d0aa6) (w 0x11dc30c86171106 0x14141ed84e70c36 0x88e06e815883b3 0x1ba439481d90e61)) (q (w 0x8c1fb84330e5e 0x186c39842af8e6a 0x1c242a9459f897a 0x185c335866109a2) (w 0x76423b85130c2a 0x1c7c23f83db09ce 0x1cd42cf89b30e62 0x8c39786e90e52))) (q (q (w 0x1c94298872d0866 0xabe39384d7055e 0x23fc2cfc0d70861 0x117408e843312ae) (w 0x1a2c365816b134e 0x6aa30dc3f70892 0x23a41ae85e58bca 0xb7a1aec4e7128a)) (q (w 0x165c326c0ef038e 0x1c26098812d089e 0x1c22430c131029d 0x230422e835106ae) (w 0x235e0bf847c8e13 0x18d4226882f0d16 0xe441ce88e906b2 0x71c2cb813108be))))) (q (q (q (q (w 0x102c1fe851305b6 0x26cc38f847f0e12 0x1cac1ed85410a8a 0x14d438d84330e5e) (w 0x186c39285310e5a 0xabc23184690d52 0x1cc4011872709ae 0x4c44a942af8e6a)) (q (w 0x250c2a988b510ea 0x185430b88670cc2 0x139c38f892b08f6 0x118c1fb873507b6) (w 0xef41ac461b92aa 0x1cbc30d87308d53 0x116423185528c37 0x23a438e8391064a))) (q (q (w 0x145428c847f052e 0x19ac01185390e3e 0x13f432186610c82 0x12f439884e707b6) (w 0x1c7c21c88d68e13 0xb6a43ac2f90d16 0x221c28b48d7838e 0xc14231895c910f)) (q (w 0xa5c38e83250aa6 0x14e438f888704f2 0xe941ae839110ea 0x26c438483f506b2) (w 0x15a4335882f0cc2 0x192c32086490c86 0x1cc41ed84e709fa 0x1ca439584bd098a)))) (q (q (q (w 0x1cb401185050e42 0x1c2614b831686bb 0x243418e83250e3a 0x187c0bf85e1067a) (w 0xbe443a868b0e3e 0x2542345c02305c6 0x143c25c82dd038e 0x1bac3f385e906b6)) (q (w 0x11741c8839d06a2 0xf6c39784591182 0x13661c984d88dd7 0x106c43388830fce) (w 0x76432f8665086a 0x1ca437584630a9a 0x14d438d86e90e42 0xf6c39285310e5a))) (q (q (w 0x76628e872f09ce 0x1f9c21089b109b1 0x219c3048883105e 0xf6c32f86650cce) (w 0x216438e44d989ce 0x13642a7831d064a 0xd6c1b380d70b2e 0x14442f484b505ba)) (q (w 0x7641f683fd0a1a 0x1a2c2a4851d0e3e 0x1c8439483db09ce 0x14d438d835d0e5a) (w 0x8c30d87250a62 0xabc398872f0e6a 0x256a011c72709ae 0xa4428c41d987b6)))))) (q (q (q (q (q (w 0xa5c49242af8a4e 0x135e00380f886bb 0xc5a26cc231042d 0x234c28045118176) (w 0x18264cb845e8b2f 0x158a066c0cd0189 0x57230dc26d04de 0xa942df468b81ce)) (q (w 0x17b432785228b7f 0x1ba61db88bc8c9f 0x1182375c1371209 0x145238ec3fd026a) (w 0xa6c18d472787ea 0x13f4469847c8e53 0xe5e1cb84ce8e57 0x232a267c1fb09a9))) (q (q (w 0x7ec44c472d87fa 0x1cbe469850283f7 0x1c8a398c27905b5 0x165c46840238046) (w 0x1cbc23e459787ca 0xbc05e81908e47 0x9640e2848a8e6b 0x16b410048758422)) (q (w 0x232e1078318910f 0x8941d784050555 0x8960a1814103ae 0x2472155c1710d99) (w 0x11a4467440588d2 0x84418d4905865e 0x247624484e2921b 0x249a495c3290aa5)))) (q (q (q (w 0x159445b49139226 0x2516044873c9287 0x254609281270ac1 0x15424a9c32b0679) (w 0x2556195833d055a 0x255e12f82630ab9 0x71425d84db04b5 0xc7c175833c92bb)) (q (w 0x97c131819892df 0xc64159831a92ef 0x4400786ee92f7 0x14524c0c00b0e8a) (w 0x9624c1c4130816 0x84c03249a7811a 0x26ce10883189363 0x1fe24c1c4891305))) (q (q (w 0x141447149b78c2a 0x96444f825a91c7 0x117c0608458913f 0x11f4413854e9373) (w 0x26ee0dc84b6904f 0x2602434c8690795 0x7940e649818e8a 0x26f61ed873c839b)) (q (w 0x25264b584891291 0x26fe377881b1205 0x270614885270a2d 0xc524e1c1b904a5) (w 0x94a4e2c319017e 0x10ba4e3c2570056 0x1a624e4c2df0a8a 0x10ba4e5c2e90892))))) (q (q (q (q (w 0x91a4e6c42b0e6a 0x7dc40645bd8b7a 0x104422e480d916e 0x208419f49cf86b2) (w 0x274615983369043 0x2ec0ca49d38466 0x117c20686a893ab 0xadc14e46a988c2)) (q (w 0xdb24ebc51b0a2a 0x2766218842d06fe 0xfdc28d49db87f2 0x145415b851a93bb) (w 0x88444c49df87ee 0x277c14e851a9133 0x23744e749e187ee 0x9c44a18926939f))) (q (q (w 0x278e0e182de9287 0x27960c9819104b5 0x12d425d81e50391 0x272e4e587408393) (w 0x13724f3c3c109ed 0x12e226cc4e309b2 0xd8c1ac49e98716 0x24fe134893e93d7)) (q (w 0x13da3f8c7f10485 0xb425d49ed8476 0xd8c4e749ef8056 0x10ba4e7c431085a) (w 0x103422f49f186c6 0x1eda4f9c93b07fe 0xf0445141b18362 0x27d6270845f08c2)))) (q (q (q (w 0x138a4fbc0bd0a31 0x1f521dcc4df0772 0x19ba4fcc7ad0a62 0x19e24fdc07f0112) (w 0x27f64fd86d500f6 0x1f524ffc3df0a05 0x1caa500c74b0a66 0x6c43a0472b87b6)) (q (w 0xf6c434847c8363 0x1b440b7867690d3 0x14c436f4a038ede 0x22436b4a058dae) (w 0x14c4299873e940f 0x1ea429a87469413 0x2836299873c9417 0x1aca504ca091415))) (q (q (w 0x282e3aa86d50246 0x1d8c37181230d81 0x28462348478941f 0xf2a509c3f70a29) (w 0x9a43b54a1587b6 0xc4422b84e2942f 0x137c4f683189433 0x22436849ed8772)) (q (w 0x28644f64a1b8ed6 0x187250cc5170a2a 0x28763e6800f0016 0x1d74007800b0de5) (w 0x64c0c88252943f 0x3a510c00f0016 0x1b740054a238dba 0x289451185fa944b))))))) (q (q (q (q (q (q (w 0x289602c808e9447 0x95c12980591299 0x287e0088a1e929b 0x2882513c9c51299) (w 0x289c18c4a218022 0x2532514c203144f 0x445114a2b826a 0x4437b4a238dba)) (q (w 0x28b63b9800b001e 0xdaa517c0c308c1 0xe0c25c4a31930a 0x122425d438d871a) (w 0x28d624484b69467 0x94a51bc2b90629 0x227a51cc1e703c2 0xc6251dc25b040e))) (q (q (w 0x28da51ec203115a 0xf943ce4a378562 0x14fc28a4a3f87ba 0x189c0d54a41885a) (w 0xfec4ec4a438ac6 0x118446e83a2948b 0x29260e082e0948f 0x17a2525c05d1169)) (q (w 0x1b821aac355093a 0x247c07c4a4d89ce 0x71412c4a4f885a 0x6dc4d34a5193de) (w 0x23404585fa836f 0x2956046825094a7 0x295e014802f04b1 0x117a52cc2311445)))) (q (q (q (w 0x29761d08a5b8262 0x297e23184690d46 0x298626f806309b9 0x561bd8015006d) (w 0xfa61f4835107d5 0x86a1f5c3db08f5 0x452531c25900b6 0x5c01b4a65807a)) (q (w 0x26c23e83cd06f6 0x18409c401787ba 0x1b9429786cc806f 0x29a629986de94cf) (w 0x1b7a535c5350d99 0x4cc22e4a6d8a56 0x914024830694df 0x1260fb87f70b96))) (q (q (w 0x1fd2538c1f709a1 0x1362539c38b06fe 0x6f40dc829d001a 0x146c29389151446) (w 0x12da26cc4890a2a 0xfec2fd4a75898e 0xe842fd4a7786d2 0x9740504a7987fa)) (q (w 0x29ee124824313fa 0x27ec1e683dd0db1 0x25224fdc0a10cde 0x25261a8836714f2) (w 0xee44b584c714b1 0x25241ac893d0bd2 0x149424486dd14ee 0xcc26c49498a4e))))) (q (q (q (q (w 0x8c451184c7096e 0xee41cd848912d6 0x149c29286dd06b2 0xa6453544d98912) (w 0xd8c1b386d70bf6 0x12244a4851b09b2 0x145c1468a6a89b3 0x150c16f49498912)) (q (w 0x145c061829d14b3 0x29ae24485e90a2a 0x288c535820b1431 0xc42f484c71292) (w 0x1b5c2fd83670066 0x145428b8a770186 0x23e226cc48909b2 0x252624484d9041a))) (q (q (w 0x7bc48a89190d9d 0x1b4427283b914be 0x252453084f70db2 0x1c373848904f2) (w 0x20cc53d491589b2 0x1b2c0ef81e313f6 0x84c02b8a23077e 0x6b436a81ef0462)) (q (w 0x1c53c84e2877f 0x122448a851b09b2 0x22a41ad83be8d97 0x131c25b806312d6) (w 0x1364365820d1446 0x122448a85170a4e 0x7244998a22877f 0x7940038213041a)))) (q (q (q (w 0xefc3fa84890976 0x30c0e285fa841b 0x270428a8517042e 0x8c451184d98a4e) (w 0x1fd424484bb03ca 0x1362365c20d077e 0xefc24484bb034a 0x124c2fd44d9841a)) (q (w 0x24f248ac0c30927 0x1b7448a86a7098a 0x82c365896b041a 0x12ec0f284d91446) (w 0x1a9e1df87f50912 0x124c00482990391 0x1a9c28d41c98976 0x288c103820b0392))) (q (q (w 0x12ec0f2820d09b2 0x7261df87f50912 0x13141ac85250e4d 0xee41df87f50dba) (w 0x27520e4c4890392 0x96416f82db011a 0x83606182a083cb 0xefe34a84390f21)) (q (w 0x245a249c0f50bf5 0x1ef226cc42b0702 0x94a353c69f0872 0x2ec15046cb80b6) (w 0x2072393c2df05b6 0x1b2c12c47f58426 0x20760e486e48d97 0x2752111c1610445)))))) (q (q (q (q (q (w 0x245618b8319041e 0x6ca48cc46308b9 0x18ac2d385a10006 0x12540ea84c30c52) (w 0x19bc0c086d88007 0xf7439e462b902e 0x24f64de874a902f 0x11f24a4c0cf0235)) (q (w 0x127426549bd87b6 0x18ae3158a028997 0x72a00ac1d30029 0x3dc52441cb8022) (w 0x126624c864e83a7 0x2562327c17b1209 0x1c0494905892e 0x1d7450f40918122))) (q (q (w 0x256601489648127 0x4e24b2c1c11349 0x20fa4fdc0070012 0x12c40e64a038452) (w 0x26843d841cd8066 0xb7a50cc6b50f46 0x19844594a1f8052 0x8140cd4a238c2e)) (q (w 0x29261468299145a 0x253252fc4e709a1 0xf6c36a4a6b80be 0x29e6289848c94ef) (w 0x137c26e8063042d 0x25d64ba84c2842f 0x29ee33e83df0f25 0x13da53ec28d0909)))) (q (q (q (w 0x279253fc4df0772 0x28c425d4a818022 0x121428984609463 0x1b2c014808e9507) (w 0x81c1294a8584b2 0x2a2605c8316950f 0x65a403c8070135 0x126c005800f0022)) (q (w 0x2a3614481ca9517 0x3c547c0110321 0x2a4e20785289523 0x1cf20fec22103f9) (w 0x28bc18b4a9580fa 0x21743a44a2f826a 0x247a54bc4e509ce 0x288c1f54a9987ee))) (q (q (w 0x158254dc4691447 0x4cc22f4a9d81b6 0x2a8609b831a953f 0x22da551c3a11275) (w 0x2a322abc8b30aae 0x2a9618d83190666 0xc4e19882890625 0xc52553c08d04b5)) (q (w 0x235c4924aa9852e 0xbc16e48d7951a 0xb72555c297132a 0x2ab601781bb151a) (w 0x17ea557c61b0bdd 0x2ac601480b900b2 0x10b4218837f1179 0x124e0e98492917b))))) (q (q (q (q (w 0x287a559c3690971 0xa242944a1f8056 0x1644564ab5852e 0x70412d4ab78636) (w 0xc4e09783129573 0x137a55bcab70629 0x19ba55dca7f046e 0xa2416d4abd84d6)) (q (w 0x2b0607a82dc957f 0x2a32561c1c305b5 0x2b1616e82df037a 0x72637281c90dc1) (w 0x28de51b8a391515 0x2b1e17982f71515 0x2b2602f80631169 0x2712565c41f02b9))) (q (q (w 0x2c0c949c58406 0x2c37f4acd8022 0x2b3e3cb8011001e 0x94a568c28b05b5) (w 0x14cc3eb4ad383de 0x39c06e869695ab 0x1a3406f873e95af 0x2c3094ad795ae)) (q (w 0x2b663e1800f0022 0xf2a50ec0111439 0x134a419c2451066 0x22f422e4adb8722) (w 0x111a56ec3f711ba 0x111a1c5c3810716 0x13621c2c37d070a 0x1ba43318447095a)))) (q (q (q (w 0x237445a838b06b2 0x1ff21c5c3f708ba 0xf3a56fc3eb0112 0x58c36c43cf8112) (w 0x138c53c831a95c3 0x29e649d8137042a 0xff418d84db11c1 0x23d2571c1350e3a)) (q (w 0x82c5544ae58a7a 0x1b64044879295cf 0x2bae0f7824295d3 0xfdc4ac88bb1011) (w 0x2bbe134833e95db 0x2bc617481690679 0x153a4e3cabb138d 0x189c28e856309da))) (q (q (w 0x2bce23f818f0a2e 0xc0c182804f03fd 0xa644fb82dc83ff 0x27de4ea89f695eb) (w 0x2bde25481d50985 0x1eba57cc08910f9 0x1de257dc52f0a6a 0x29c23f2c8b10fca)) (q (w 0xa5c28c48b189ce 0x30c05d842c95fb 0x2c06480879095ff 0x1404581c3db0f21) (w 0x1e441ed87a2960b 0x2c260b886d6960f 0x11942f64b0b8f46 0x2c3e584833e961b))))))))) (q (q (q (q (q (q (q (q (w 0xcac3864b118bc2 0x84455d8a268e1b 0x2c4e18e83250eae 0xcfa58acb030a05) (w 0x2c241a04b0b9616 0x20ac24388d6962f 0x1e9c26f8a610416 0xf8433844879102)) (q (w 0x2aec11d8a268ce3 0x235e10884df14fe 0x194256dc1ef15b5 0x216439a4b198c36) (w 0x13fc2b28b169637 0x2c7e14d8902963b 0x1eb43d184a51629 0x802590c5dd1106))) (q (q (w 0x2c244934b238096 0x29e2593c7b1164b 0x67c39a8a7f00c6 0x23841ae89951016) (w 0x235c299887f0e7e 0x2c5c1718b270eae 0x1e8c251847f1642 0x1e42590c7ab0eda)) (q (w 0x2c9e2a784f9009a 0x16cc30d81ff054e 0x19c431286270bd6 0x220c0c784a50956) (w 0x172c433852b0cc2 0x1e942eb85d90bba 0x2c4c13687a30e02 0x9a439288d70eae)))) (q (q (q (w 0x1eac3b687ad1642 0x2c9a594c7b108fe 0x220c301865f0ce2 0xab40ff85cf0b96) (w 0x17ac2d9861b054a 0x12ac0c786250c4e 0x2ca419e852b094a 0x2c4c46b8b090eae)) (q (w 0x2c84134826d0e4a 0x11fc38087a50f56 0x1eb43d8876d0f46 0x249c23a88b2831f) (w 0x22dc32f85d7064a 0x2c0c45b44758c82 0x202c58d89948b9f 0xc743ab829711c2))) (q (q (w 0xb8c584833f124e 0x13fc32585e1162e 0x11fc29984a50e7e 0x1ec4273876d0f46) (w 0x63c24087af0f5a 0x119c23285ee8bd7 0x220c0ec87909637 0x2c642914b218bba)) (q (w 0x11ec2a78465055a 0x1924321882f0cc2 0x1e9419e8b0309fa 0x2c8458484e70e02) (w 0x265410787348c93 0x289c4708ae51016 0x192418e83250eae 0x1c9429984a50e7e))))) (q (q (q (q (w 0x1ebc2f5825d04d2 0x1e8c23f818f0902 0x63e3d687b10eda 0xc0c10e81ef14fd) (w 0x2c8c123421d83fe 0x119c58644818486 0x29862728a608bd7 0x2c362e4820709bd)) (q (w 0x153c0e78b1989ca 0x9ec28e852715e6 0x142c3d785a30a2e 0x1e943d6821d04f2) (w 0x179c3d5847f0e02 0x63c24186270b66 0x176433085d70b96 0xb451841cf8e4a))) (q (q (w 0xc0a10ec4bb04b2 0x11fc2858507114e 0x176433085d70b96 0x7bc0d28a7e84f7) (w 0x9e40618303053a 0x137a285c5170a2a 0x12dc27281ad15d6 0x142c28e85390a9e)) (q (w 0x9ec3d785a30586 0x1fdc2e58661039e 0x1ea423f85d70bb2 0x63c24185e70f56) (w 0x1d5c1928b250eae 0x29d42e4427b8f46 0x137c240820b035a 0x1ea423f84e509da)))) (q (q (q (w 0x120c31385b30f56 0x229e3d68301031e 0x2bce28083e30bd5 0x1a5c440864d1055) (w 0x263c17382ed0e7e 0xcbc19686b50ac6 0xb8c19f831d0656 0x2c2438087a5162e)) (q (w 0xbcc14489069103 0x153c27688a70902 0x16cc29785070e7e 0xc040c784830c4e) (w 0x1eac46b87250f5a 0x2bcc2a9490788fe 0x241c3d789c1114e 0x1e043d688d70e4a))) (q (q (w 0x18943d5847f0f4a 0x2afa483c18f0906 0x12dc39f88a70a86 0x7540d681af163a) (w 0x1c942b1848103a2 0x1eb446b832b065a 0x1fdc3308883120e 0x22042eb85d90bba)) (q (w 0x1e943d1827b0602 0x1eac3d4847f0e02 0x63c24186270b66 0x235c1348724835f) (w 0x9a43d6427b8f5a 0x73e0d78325039e 0x70c2d9c5050e4d 0xb8c172873f0b46)))))) (q (q (q (q (q (w 0x1c941518b09067a 0x1e8c3d682690c36 0x168e3d487010f4a 0x9ec3ab8325039e) (w 0x120c31385e7035e 0x6be0c7847f0f56 0x70c52b86cb1055 0x76c4ba41cf93c6)) (q (w 0x2c5c45b84ff07c6 0x9ee27387010f4a 0x6ca241c3eb0f21 0x6e12182450036) (w 0x119428383e30bc9 0x22cc2a788b708ce 0x17642ee86611106 0x1e943c08b09067e))) (q (q (w 0x179e0d784e7031e 0x119428383790bc9 0x22cc2a7847d08ce 0x2c84330882f09f6) (w 0x1e943c085d90bbe 0x290a2f2c4e7031e 0x11f2156c507055a 0x13f61f184fd06f2)) (q (w 0x13f458d85a10b45 0x20bc241846708ca 0x153c33286671106 0x9bc2f2833d055a) (w 0x1e8c58485e704da 0x63c38087a50f02 0xc940d787ad09ce 0x220c2e745a38eae)))) (q (q (q (w 0x1cfa2e7c7a30bba 0xab43d782e711ea 0x1c043d2851d0a0e 0xc62156c18f08fe) (w 0x118c099845f15b6 0x19ac33082ad0a9a 0x2c5c13d86410c86 0xcbc19686b50b9e)) (q (w 0x1e8c2f3831d0656 0x1eb42e7c4e7031e 0x2c022f3c5a3035e 0x13f42f5862d0986) (w 0x199c441882f0906 0xcf4156854f0cca 0x139c3d287810bca 0x2c24137826d035e))) (q (q (w 0x63c2d185e70f46 0x150c16d42ad8f5a 0x18440e185e5951a 0x6ac297873f1262) (w 0x289c30d82030c4e 0x974156831d0656 0x1c043d387a50bce 0x1eb40c787a908fe)) (q (w 0x173c0d7418f8b46 0x63c39282690b46 0x175c587418f8f5a 0x63e0c787b0835f) (w 0x12f44ea8a6109fd 0x12dc16f82db0062 0x281c3c842ad8976 0x173e50a87908b47))))) (q (q (q (q (w 0xab20c7c18f0ed9 0xab630881c30a86 0x149c16d81b50b91 0xc0c13c85170a7a) (w 0x173a2f3c1ef040e 0x95c27180790722 0x1ea443f85e71576 0x172c4338883055a)) (q (w 0x1d5c19f85d70bba 0x2c243d888d71626 0xc451842ad8f46 0x18440e18a590976) (w 0x11941ed88a08b9f 0x23dc029862788ce 0x23a426888b3116e 0x177433586611106))) (q (q (w 0xc9449384750bb2 0x83c55b464389ce 0x6d439a85c90ccb 0xa5c57282db05ba) (w 0x1d5c43f89c111c2 0x1eac2e787a90c86 0x1e8c3d88b09055a 0x1db40c787a50f02)) (q (w 0x13940dc8b0c855b 0x14e4293854f096e 0x2bec3d4850b0a3a 0x17642e586610a66) (w 0x2c4c3ab833f0bae 0x2c243d8873f11ae 0x13f431345398f46 0x14c2e7c8b3116e)))) (q (q (q (w 0x13443308883105e 0x17642ee85df11d2 0xc9423a89270cd6 0x1e8c0c787a50f02) (w 0x173a23ac7b109ce 0x177c3308883105e 0x139c19f85d90bba 0x12f40e284b68b9f)) (q (w 0xb9c0978b1d1036 0xc6418a81fd0d6a 0x173c18e832b065e 0x23a4268805303de) (w 0x63c38087a50f02 0x1d5c2738b09047a 0xcb44ba41fd95f6 0x13f427f82e705ca))) (q (q (w 0x20bc3208b17067e 0x18dc31a866b0bc2 0x1c043d284a303fa 0x1ea20fec4e71612) (w 0x1eac23a81fd0a66 0x1e8c3d88b090a72 0x4ac41541fd8e7e 0xab40fe4539862e)) (q (w 0x168c44e41fd8eda 0x12dc3d442ad864a 0x12a60d684bd0952 0x1fdc4418243162a) (w 0x137c0f785d70bba 0x265443f45a389ca 0x1fdc121801b035a 0x10ec48246278586))))))) (q (q (q (q (q (q (w 0x189c30a8479087a 0x1a5c176855d0b4e 0xb8c195854b090e 0x1d5c2d18b17067e) (w 0x13b426f81ef055a 0x1c043d2878109ca 0xab63d18b090e4a 0x121e2ee88831609)) (q (w 0x189a321c13313d9 0x90c0e8855d0b4e 0x1e943fb864303de 0x11e234bc2e30e02) (w 0x17ac2f6854d0806 0x14040ed83e10332 0x190432f84fd09fe 0x1d5c35a86970c2a))) (q (q (w 0x249c195832f065a 0xab42438b17067e 0x1e943c087a31612 0x7f43b687250e02) (w 0xb1c2d18b16855b 0x139426f81ef0486 0x29fa201c7f70f46 0x12dc0cf81ad15d6)) (q (w 0x2c4432544879346 0x100c24384bd09fe 0x1ea43d187250fee 0x1e8c0d7873f0a66) (w 0xcc40d8538835f 0x172426384b5096e 0x1ea44e086430416 0x1ad44c7853315f6)))) (q (q (q (w 0xc74192832f0eae 0xab439f87ab035e 0x6be0fe876d0f56 0xcbc18c81330d69) (w 0x7bc156c5cf063a 0x1e0447484d100a6 0x1d5c273818f0f4a 0x100e3d18b0908ea)) (q (w 0x90c43f81ef1551 0xcac19684a912ea 0x13fc27e81db063a 0x20bc3208b17067e) (w 0x18d433585e11096 0x11d43ab84030c6e 0x1c043d287a31612 0x7f4392876d09ce))) (q (q (w 0x2c241564403835e 0x14c3ab81ef055b 0x1e0447488b109a2 0x11d6273818f0f4a) (w 0x2c2413d832d067d 0x17843208b1705ca 0x1e8c23a86370cd6 0x6bc201873f0a66)) (q (w 0x6be0fe87250eda 0x6e2ae85a70035 0x1e420d7c1af0f61 0x35c08241fd933a) (w 0x76c0ee82e1018e 0x10fc13c827d0506 0x15ec30681ff0986 0x2c6c2d085b10c5a))))) (q (q (q (q (w 0xde423484650bd6 0x11f423d84eb09da 0x160c19287130a02 0x20bc2ee88830bb6) (w 0x1792063c9270bbe 0x217420b8237098e 0x28541e6839106b6 0x2024129879100f2)) (q (w 0x2c0c06387570422 0x12340e187a31612 0x1e943c087af10fe 0x1eac43385cb0f4e) (w 0x81c56340c78e4a 0x13ac23281fc820b 0x140423d84bf094e 0x1e943c0871303fb))) (q (q (w 0x177444187a904f7 0x2c2449385df105e 0x2c0c3d584890f46 0x7f4281427d8f46) (w 0x20bc58187a50f02 0x7f62ee85df1106 0x844554831d067e 0x1e8c584827d0eae)) (q (w 0x219c06384890f52 0x1ea2063c7250f56 0x9f62998afb0912 0x7d41cc801d0f21) (w 0x1c0c12185f90bc6 0xde4232800309e6 0x140423e847b09d6 0x1fdc3d287810e26)))) (q (q (q (w 0x20bc2ee888310ce 0x1e8c58489270bbe 0x21fc39f80c71606 0x7d63d5827d0f46) (w 0x17ac00185b10901 0x13ac276837908ca 0x140c280847d08f6 0x17742ef8883105e)) (q (w 0x1e441b8804c8807 0x11f423d84671636 0x1362fe87a50f02 0x189c0d980010401) (w 0x15742d785a70902 0x220c28181db0b3a 0xcb4171804d0c32 0x220419f83410656))) (q (q (w 0x1c043d287810806 0x1cfc3d588670fee 0x2c0c3ab87a31612 0x21fc24687a303ea) (w 0x1eac13e873f018e 0x220c433827a809b 0x249c2ef882f0bba 0x1e8c58487a91606)) (q (w 0x31e3d5804d0912 0x202c5558a89032d 0xd0418e82e310b2 0x1d5c0fe8297067e) (w 0x1ea43d18b09018e 0x1cfc433804d0912 0x1db43d887ab04fa 0xff4322404d835e)))))) (q (q (q (q (q (w 0x192c2f08b0a818f 0x2c1c3d88325116e 0xab43d141af8eae 0x139c26881ef00a6) (w 0x63c3d2878111d2 0x19ac02681af0f62 0x152c23d404d8eda 0x2c2419f8b030a02)) (q (w 0x175c3b687b10f46 0x13602686410c2a 0x1b2c12c808d1055 0x6be109825680a7) (w 0x2c642a741f59152 0x2bec285851d0a4e 0x8740dc81c30e7e 0x175c2e583010f62))) (q (q (w 0x1cc20fec5d90cc2 0x7bc1038303158e 0x9f439f81c304a6 0x7f62eb85cb03fa) (w 0x118c234872d0d69 0x154c27c847a8403 0x20bc32f820104f7 0x16bc0ff85d10b96)) (q (w 0x2bec16282e50b3a 0x7140e1882b0e7e 0x1c043d281f5043a 0x1eac137826d04ba) (w 0x9a439287a31612 0x1c9a0ffc7b1064a 0x1cfc0e181cf15a2 0xb8c0ff827d0912)))) (q (q (q (w 0x1eac12e81fd067a 0x9a439287a31612 0x1db41928301009a 0x8042a941cf8f62) (w 0x271c26f882b09ca 0x17642e586610bce 0x7f63d887a30bae 0x20ac14c892d0a35)) (q (w 0xcf417181e50382 0x1e8c58481f503fa 0x7920fac7b1064a 0x41612986cb020a) (w 0xe8404580691361 0x80435a882b0262 0x20bc13d41fd88d2 0x7fe2ec85df0cc2))) (q (q (w 0x14743fa8af5032d 0x9ee2a9855109ca 0x9ec333882f0905 0x7f40ff833d05c6) (w 0x1cfc0fa81050382 0x73c3d4853310fe 0x9c433d825d064a 0x1e8c58487b10f56)) (q (w 0x1db402682690e4a 0x11ec08e87fa820b 0x12341ed82010e52 0x70c3c886d7032e) (w 0x1cfc0e080790116 0x84413e825304ae 0x2c24082875711ae 0x1c9412e87a30f62))))) (q (q (q (q (w 0x134138867b04d2 0x21ea082c7ab0eda 0x71441541cf8116 0x13f44a7405380a6) (w 0x220c417846708ca 0x19242ee85df03fe 0x139c192852f067a 0x1e8c3d8873f1612)) (q (w 0x1e04251821d0386 0x1c94137825d0f4a 0x4143b6804d04d2 0x7bc4a6845e83eb) (w 0x80447484d10722 0x175c0ff866b08c6 0x2c242738325067a 0x1ea443f87a30f62))) (q (q (w 0x1c9412e818f03ea 0x4143b6804d04d2 0xde4291882683eb 0x13ec0fec651069a) (w 0xb94324861b12ea 0x1ec439f84e70a5e 0x128c10e81c30f46 0x9b412e87010f4a)) (q (w 0x414134872504de 0x1db4026833b0672 0x79636581e484f7 0x22ca13ec08b1099) (w 0x9f441582011052 0x7040da89330b92 0x1ec432484fb03ca 0x21fc295873f0f46)))) (q (q (q (w 0xcec13d87a90a66 0x9740fa82e30672 0x9c433d82690e4a 0x7d6082876d009a) (w 0x23a4029839114b5 0x286433584630402 0xcf427d85d703fe 0x2c2427383250c92)) (q (w 0x9740c787a30f62 0x9c433d82690e4a 0x1414245876d009a 0x41426681f5090a) (w 0x7fe0e181e4831f 0xb9430d81fd12e9 0x192427d81ff0e7e 0xb8c19c833b09ce))) (q (q (w 0x128c0c787a30f62 0x7d4242848b0a0a 0x9b412e87010f4a 0x19ec134872504de) (w 0x13343b6804d04e2 0x304394418f820a 0xa6c2e4851b0406 0x70c39f8afb1382)) (q (w 0x73c10e80530372 0x202c39a81e483eb 0x21fc39f88e115ca 0x73c0fa87a90a66) (w 0xc5c09586b483cb 0x20a20fac31d065e 0x7d432488b309f6 0x1e8c3d88b090402)))))))) (q (q (q (q (q (q (q (w 0x122c029829b0a0a 0x19ec0f28485039e 0x1db4134872504e2 0x414266804d04ba) (w 0x2c6a026c18f0eae 0x17d41b040538ac2 0xe8453c41058ac2 0x287c0e08258831f)) (q (w 0xc1c4af84d483cb 0x1eb20fac5cb0cd6 0x6e453a404d809a 0x7fe2ce84ee83fb) (w 0x8063f5861507d5 0x155210ec1ef04a9 0xdd444b4255810e 0x11420480ab0032))) (q (q (w 0x11e423d8551075e 0x50c0a0815b02b2 0x16342b3882f0cbe 0x11a418285d10b96) (w 0x2aba022c3290246 0x48c18240ab87c2 0x7ce0f981fa8283 0x7ee19e82c50609)) (q (w 0x1b5a13dc0c30539 0x2044122429d95ae 0x1684306843e855b 0x8ac11b84e08673) (w 0x1242e784d28677 0x175c33581f709ce 0x1261928269067e 0x16fa1a6c1f70605)))) (q (q (q (w 0xd8618383030166 0xb6c3658a5713a9 0x24ba1d7c1c313c6 0x6d4393440383d6) (w 0xa1e2e182868813 0x11d619883331301 0x2632241c7fd08f9 0x4bc5524487841e)) (q (w 0x130e20d83cc8953 0x2a92277c35b0971 0x8b419b44f98266 0x4a227dc3170636) (w 0x922285c55b0b0e 0x1aca291c15d1022 0x205c33945398112 0x156e12c80228a97))) (q (q (w 0x97403c81ad0482 0x63405982868483 0x219c56583cc8167 0xa1e30f8615100a) (w 0x11f420e841b0291 0x1cf403e8149850e 0x1aca143c6730a96 0x28f4011454b865e)) (q (w 0x161e1088aa68af7 0x20f22c6c52d0d85 0x14d43a0459d826e 0x19e41ed86808b47) (w 0x131c25c45af947e 0x16fe20a8ab48b63 0x95a2e1c4c906b1 0x173e10185c984e6))))) (q (q (q (q (w 0x13ba2f2c9450d99 0x38434444ef835a 0x572070c41915ae 0x17d606f85e78112) (w 0x183613a81b504b1 0x2612313c00f1599 0x21e43e641bf837e 0x19263e68a1c8c87)) (q (w 0x1fe133807f1139 0x1382133c2691245 0x64416d46518742 0x19ee53686e48ccf) (w 0x240234bc52b0f6d 0x286a380c3eb11a6 0x1cbc1f5472584d2 0x118c0aa472787b6))) (q (q (w 0x1b0419787e08e53 0xfac418880e8e5f 0x1cfe231847a8e63 0xb7a152c2a50609) (w 0x91c1a081ad05c6 0xcfc11f83068eaf 0x5a11fc5df0ba2 0xeb431d40178ada)) (q (w 0x2ca1d6c54d0aa2 0x203c397456d8656 0x4d437f463b867a 0x3440a747a3826e) (w 0x65433340d188da 0xb1c1648af88ccf 0x175c166856a858f 0xbd617a899e859b)))) (q (q (q (w 0x7ea2b5c57f01d1 0x16443f585cd0bae 0x15fe034809e83f7 0x1e9607780eb0bf5) (w 0x1fd63cd84e70f39 0x1ec23fdc83107d5 0x4431f47fd909e 0x1f5a408c00f0016)) (q (w 0x1ea643f87a90a5a 0x188a2c6c58d0d69 0x205e007800b0022 0x53a012c1e30049) (w 0x1dd20f1c3350472 0x1dd2413c7390a66 0x59435748298a56 0x213611586269057))) (q (q (w 0x3c008852f0c39 0x1d1a427c9810016 0x1d323a3c52f0a56 0x56a43cc74715aa) (w 0x2af4371487f8246 0x1d8c0fb87da9103 0x1d5404486ce912f 0x229e29587d29143)) (q (w 0x230a454c16511e1 0x1de2461c1ef09ca 0x1a4247bc69d02fe 0x1a22482c17102d6) (w 0x1a6a483c17102fe 0x205a491c68d0a66 0x15e40bb48178f92 0x11a43d04177900a)))))) (q (q (q (q (q (w 0x11a4360492f8d66 0xd408349458fc2 0x1ec429887d8806b 0x257e3fa87a0820f) (w 0x26063d087f50aa5 0x11824c6c029118d 0xcc4ec498f8172 0x10c24cec2df0862)) (q (w 0x3dc0cb499f8966 0x47447f49a381ea 0x1e7c1ee86829363 0x21a60448868938f) (w 0x120e04483db0905 0x1f7c503c52b0fa9 0x1e64295879e9433 0x3c0058a8e943b))) (q (q (w 0x290e53b86e2947f 0x233601884271199 0x1b5a530c3e5116d 0x7a425b4a758a5a) (w 0x1aec4084a77837a 0x1a7421c87ac9023 0x19b41f286c094f3 0x1af429886b49513)) (q (w 0x1a1c21c86b4951f 0x28c1c48040954f 0x8f43f24389813a 0xe2e24e838a8fcb) (w 0x38213ec27304f9 0xa6c57140e18586 0x27de00489f6955f 0x7fa4bac49512e9)))) (q (q (q (w 0x59402241ff892e 0x6360c6827e808b 0x10120b3c16702ed 0xd5c387417782f6) (w 0x9fe52383ff081a 0x2672118c2310c4d 0x1ee2106c2dd041a 0x644518440589ce)) (q (w 0x1036005800f0022 0x65205ec0bd148d 0x1f43cf470f852a 0x252e1ad894a956f) (w 0x130626084bf107d 0x102241fc1ef060d 0xfdc22c44098342 0x2af619481409577))) (q (q (w 0x2b02531ca6304a5 0x2e40c94abf852a 0x2342566c31710b2 0x92c18a4ad582de) (w 0x80c313424b85b6 0x95c4a68a4a95b7 0x22c0d74a4b9592 0x29fe0c98a7e835f)) (q (w 0x276a571c0f510b5 0x241c36849db81ea 0x1a40c24905920a 0x922483c0a50142) (w 0x26f2392c2430e4a 0x30c4d24aeb905e 0xf6c3b54af385c2 0x2a861078aa09603))))) (q (q (q (q (w 0xc5c0f7831d1139 0xa540c94b038636 0xcfa582c319062e 0x4d431147f18fe2) (w 0x15944074b07826e 0x3240c181129613 0x20ae41586d08227 0x23e2585c0890f39)) (q (w 0x9744a648f98426 0x2c3e0c1814c961b 0x20ac0bd81710d45 0x2c460b885fa9057) (w 0x2c4e3ba81710dbd 0x2b72588cb110ded 0xc7c2604b1581ea 0x220c19f85030642))) (q (q (w 0xc7e3f585d70b2a 0x27ca260c2991205 0x2c12481c063001a 0x240c18c48cb9196) (w 0x30c4964903960a 0x1df423486ae925b 0x2fc060851a960b 0x1b740b88772962f)) (q (w 0xcf43ff83049633 0x1a523ffc5df0ba2 0x79c56d4b1d82d2 0x146a56dc25904b6) (w 0x27ca590c29907f6 0x11824f9c00d026e 0xe7422c4b238852 0x108e2118458964b)))) (q (q (q (w 0x2c9e1ce813708bd 0x210e40782691085 0x2302322c3f90c89 0x2af43aa4b25964a) (w 0x1162594c6d50d66 0x116a595c8c10742 0x2b4a596c89f00be 0x38414e4ad384ba)) (q (w 0xd5c1fa88c081c3 0x1a040be869c853b 0x29fe0cd8a7e82fb 0x29fa2abc2710aad) (w 0x8d403b4a7f832e 0x22ca03bc09f014a 0x27ac2234235865e 0x2cbe1be842a93d7))) (q (q (w 0x1a0c3ee89430ec9 0x155e19785569663 0x34a599c11d0609 0x1c4c39b4b35816e) (w 0x10ba59bc74f0e96 0x1dda59cc02d0052 0x19e259dc7b902e2 0x6063c9876b0302)) (q (w 0x1b4233ccb3b0dc1 0x586357869102c2 0x91a59dc1690d0d 0x3743f744ef89de) (w 0x28343cc4b3d95e2 0x191e05d8646941b 0x2cfe0b580dd15bd 0x2cea526ca4d0dc5))))))) (q (q (q (q (q (q (w 0x10143dd4b3b82c6 0x2d06299874e880b 0x20ac3b78ae10d6d 0x32407681149057) (w 0xd9607b836495c3 0x1de25a1c5330e81 0xf6c47b48139026 0x1a240b986a291ef)) (q (w 0x1e820b0c1611676 0xba43a541738a96 0x20d4577454b8d3a 0xa4410181ca906b) (w 0x24de1ee89369677 0x2cee18c8b3b062d 0x1eda4d3c1c5134d 0x4ac0cb4b439686))) (q (q (w 0x2d1e1b48818968b 0x1e843cd87f509a1 0x16c60dc85b09693 0x2d2e1b481c50975) (w 0x1efa5a2c12f1689 0x4ac37f4405880a 0x20d44594b4d825e 0x2d3e06e85e6906b)) (q (w 0x64a49bc16f126d 0xc745134b51841e 0x2172513c33d04ba 0x24425a9c3c1076e) (w 0x84c4d14b5582da 0x1f4138887696af 0x289e513834096b3 0x5ee360817b0f75)))) (q (q (q (w 0x532155c2ab0e81 0x17c5544b5b825e 0x3d40c94b5d8e12 0x22525afc2e103a6) (w 0x278c17082e304f2 0xa412d4b618386 0x2d8e14a82d7032a 0x8a55cc0291571)) (q (w 0x3843664b6584ae 0xca43af40e195ae 0x1f40ae4ad78d7a 0x1404114897496cf) (w 0xb3443b4b698a06 0x1ef25b5c269101e 0xb1c5b54b6d82e2 0x9525b5c08904d2))) (q (q (w 0x5742ae8121023e 0x47e16482e502b2 0x23c416582c91129 0x1b0c439812303f6) (w 0xb341a041218eca 0x252c1e641fb90ee 0x1a0c03e8b5904ab 0x11ec23486c30306)) (q (w 0x175c2ef8867105e 0x57c3bd8afb0892 0x1f7c3de83db0fc6 0x60c34142cb8f3e) (w 0xd0447382710d86 0x1f7c0af877b0596 0x20b408f42cb8fc6 0x5a08fc2e708d2))))) (q (q (q (q (w 0x15d430186150b36 0x20942ca87eb065a 0x5e03e827116ce 0x47c23d826d1081) (w 0x60c361832f08d2 0xb9417380170d06 0x1e343e582cb0592 0x57c3bd80fd0e2a)) (q (w 0x1f7c3de83db0fc6 0x1a0a165c6e50f3e 0x9c43b280790b9e 0x219c1a0848f079a) (w 0xb3630f86150bc2 0x18741ac839d14b5 0x11a436183f907de 0x213c166847b08c6))) (q (q (w 0xd6c3e682e305fa 0x2dac01183db06c6 0x1dec43c8afb0fbe 0xb363cf82c314ce) (w 0xfc30e82730d95 0x7b405b81cd109e 0xb3408c81170a92 0x261c16587cd1526)) (q (w 0x2dac011842f06c6 0x2bec224842d0fbe 0xb0c533877b10f2 0x216409041cd8f3e) (w 0x32c06782bd0c3a 0x73417d8117056a 0x2bec2248879130e 0xb0c53382cb0ef6)))) (q (q (q (w 0xcf43fd87de8197 0x1bc43041178f3e 0x48623184690d86 0x1b0c3b2806f16b5) (w 0x45c18e832f064a 0xbf4086884f0242 0xb0c3e682e305f6 0x3b430e82cb0ef6)) (q (w 0x1be57d80cb01e2 0x1b0c3b2812f1229 0x43618e832f064a 0x5a090c3311229) (w 0x1a408b868305ce 0x1f2c0a8814d08c6 0x35c16580fd0e2a 0x1f7c5b58023021a))) (q (q (w 0x3b430e879f14ce 0x2bec3bd80cb01e2 0x1a40a741cd8586 0x131401f8997057b) (w 0x1f340e682bf0a92 0x32c07880ed0c3a 0xa8c0d082c310f2 0x1bc1658949019e)) (q (w 0x18740988afb0892 0x2bec06580f101da 0x13b41368716807f 0x45c1f5811f0c32) (w 0x1c543c687cb08d2 0x1f72037c79f07b6 0xcfc459825d035e 0x5c2f086610d06)))))) (q (q (q (q (q (w 0xb94173861f0c2e 0x1c543e5811707d6 0x8c08680d701fa 0x1e7c53387df16d6) (w 0x32c07880ed0c3a 0x5e1618afb0ef6 0x2741398275109d 0x1a4045814f0216)) (q (w 0x1f413888248217 0x4c40858683022f 0x1b0c01f801708c6 0x2dac011810d00de) (w 0x3b4078861d0fbe 0x1e7c3e680cb01ae 0x299c165877b15f6 0x5e3f187bd0586))) (q (q (w 0x1dec00b8b6d14cd 0x10f42f740178586 0xd6c1e6403f8876 0x1c341d3803e80df) (w 0xf2c578847d07d6 0x9bc30185d70c2a 0x57443b85950fd6 0x32e17483db01ba)) (q (w 0xfac38683ab007d 0x175c30a8af108fa 0xa8c427410b87b6 0x6343b280b30b9e) (w 0x1fac2da8159059e 0x90412c81b90216 0x1f3412e826d04de 0x1a0c5b5802310f2)))) (q (q (q (w 0x1e406e82e916b2 0x241406580870106 0x1ef43ef87e30ef6 0x1e3438a80170d3e) (w 0xb0c533879f0f96 0x1d944a8803e8217 0x13941d487dd10ba 0x1e343e58501116e)) (q (w 0x11f432583910e2a 0x17843f5882f02b2 0x4361a085d70bbe 0x123c0ac856d059d) (w 0x178440285c715e2 0x434120810b0c0e 0xba41ed80dd078e 0x21c0418b6b0046))) (q (q (w 0x1f8c3bd89050196 0x5c34f87bd0fbe 0x1e7c3e5878d0e2a 0xb3a085c2c314ce) (w 0x56419582410166 0x171c578848f0682 0xba406e85e1100a 0x16842f9801c8167)) (q (w 0xfac21d843d08ce 0x2cc303861f08fa 0x32c04180870216 0x1f8c3bd890507b6) (w 0x1f2c53387bd0fbe 0x14cc16187150f1a 0x5c34f879f0a6a 0x2ce1d78022802f))))) (w 0x42e17180cb84ba 0x43612e826b0165 0xcfc577810b0679 0x217))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(10,1188999232510689289),(11,16241279031),(13,411078048925814595148352666896638757109794),(14,827042477460455760500823244872),(17,1425454),(18,126455515504777),(26,381160117260342301880228378392609048100870),(27,914332989407846546),(31,123314123386405014953541657),(34,2535548817783202240660741470543901),(36,20771479611373918284407259527203119136),(38,1753174),(41,20771215915288153484462596383238602758),(55,1504311682318065678),(59,515044717463179285298995609736),(63,23878683284360327426474001),(72,11678122127),(73,837768498281513018),(85,153824247165813226898073070772647151149090),(89,1040432681274703918),(94,1053926985334677642),(99,133605428256915),(101,1040432681273663534),(102,64383048328715367900954771),(104,7859033637662647066764),(106,121508719665298),(112,117659959230487),(114,8296213655892576140887563882840074),(130,2069018727022511956627962493747206),(131,15436791932),(133,96722588789153246367678496),(134,8523224524998146662417),(137,55616380669045303061651592),(139,279798327561780294207553060881),(144,56523960576554853563818118),(160,11584825526706189361181),(164,29319661219454985995280398),(176,10470228001),(179,1072082975572320985181528924174),(185,85767141990461),(187,4612122915974116999197),(189,85769423691809),(190,684626315714240545),(192,9664315425),(199,129208052834443),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,95117554827398),(206,99515601338502),(213,194621209362531),(215,1058442681200550027),(216,1035927976296177703),(217,10847144912192706764806),(219,792729753027223687),(223,1040455772226789511),(228,127001244287006),(229,1026919683100868776),(231,842269899086766219),(233,968374537145409671),(236,111225787599529900205940815),(241,544750745893543643508466991252),(242,828762948562706567),(249,17780452848009533727295386665674227718),(250,124829707924541934716543018),(253,160949132097932087276167487502),(254,127008761045161),(255,277331515939561726010775109666),(256,10588940058399664103456),(262,599232500181689616621871988886),(267,8707921672960638042284),(268,8633918497494601515146),(269,1053944578930204810),(270,792729752825872427),(273,10551785325185745502233),(274,212523165492200682788326650029407069528578917757329434),(280,1067478468093370536),(282,114852565058373786924490781),(287,1059696320886729280101571313679),(293,56826413432934087280435375),(298,100953275899579284265820174),(307,111225344855148633803726895),(317,950361788171845811),(318,96218878451851),(319,8929278091646307811466),(320,11585073225236054728730),(322,11289920813158069854226),(323,55011437891655852034883615),(334,133606368051413),(335,1089971177462849682),(336,1089973376486105234),(338,11584825526706659303450),(341,100059920646177),(342,1292559484488859662),(343,133604757168309),(350,66496823744058005491163275),(355,23878388113937700028153887),(364,828762947891413043),(375,247605237042488134778759692312),(378,65288746528717261354746001),(393,6899906541816393212043),(399,26216945751939740300780551935304179265296927047712),(412,247614909629780805311978291224),(413,129206173704365),(422,11585037196439035723823),(423,14794739153262386675778),(426,127008962789590),(430,73450729886136926427529384),(431,16617114724944771795730637837180223498),(432,52174511276858908223245567086349860904),(434,972895730502393991),(450,133605092892873),(452,435805674616520401644369838214),(453,133606300901530),(454,127007083249801),(459,896368328807712184896575864842),(460,1486246156249423882),(469,1504253408134668358),(470,517249969260297448407461202620828797698114),(471,1040432681274704047),(476,129207784546474),(479,963853889651286094),(487,12322780866295170981919),(500,1712272),(501,12987016787981905813536),(513,1040455771153162409),(514,15704367200),(516,8929061902373466005673),(518,69823878815973622005727400),(523,1044962120432017583),(529,990911229463183559),(545,1026940026482163865),(547,133605160050886),(565,247617025508219547944967749660),(570,6973711533059362496566),(576,747805852612901954708832616486),(577,279803768576604364068803043350),(578,16242262243),(579,846779546028187787),(581,15705358563),(582,16242229475),(583,11806479192865622130720),(585,64986515114354246910296094),(588,35365286459720864111280180),(596,68915671624569631903293579),(608,133605830877331),(609,12322825909438941618190),(613,128108541313191),(615,13355924648406880313355),(619,819738705199775883),(620,1049465171511795922),(631,91282459710525253729247246),(632,13429788191944845393964),(633,14647165200672710262850),(634,15906717868),(635,15906472108),(636,8412557571358597644445),(637,842272098311438490),(638,111234162421339913628229664),(645,163425615864559321056148537350),(648,846779544618852499),(657,14206428078128464511811598),(660,134706416484532),(667,1837531326975754294),(668,702587382473654287),(677,819738702581866553),(682,14351864145614343323654),(683,309519165923766788923356061713),(684,14499438098204019736582),(685,96768164479022),(686,14315123789751604543522),(687,14942159955973048975366),(688,15089733908562725388294),(689,15089887040847405711394),(690,3023169),(691,3514655),(692,3547451),(693,118477903405421912725274630),(695,3318025),(696,3350793),(698,3481873),(699,3514641),(700,3547409),(701,842268248410013742),(702,3186967),(703,62870046285209169762017416),(705,3449113),(706,3547417),(707,8670811983992216232071),(708,3318043),(709,3416349),(710,133055269535772),(711,3121439),(715,34156139337730741036646417),(716,1950141653927059470),(718,842258352268427388),(719,118211594469399),(721,12214599767),(722,56826413437437686706446470),(723,3186983),(725,3350823),(726,3186987),(727,9664471121),(728,127006881996969),(729,6863017558368784269427),(732,3481903),(734,34155991687194967395319822),(735,1103503417291497651),(737,1049464071731642537),(738,94909679945352030299062331),(740,788225053955334286),(741,3383611),(742,3416379),(743,842269349196734606),(745,3121467),(746,80273610948675),(752,3547457),(753,3187015),(754,100059182391311),(755,10551893420373096783894),(756,1044962122311319752),(757,122408351372412926619615298),(758,14942313105852063088706),(759,15052993570294320398402),(760,80273610948709),(762,86441406191725022686732313),(763,3187019),(765,80273610948638),(767,3023183),(769,3481935),(770,3514703),(772,1026931779137937562),(774,824254950418817166),(776,1044962122311065775),(777,1035908187906162790),(781,123616834470152191827386402),(782,1089951383434608754),(784,824256049930616982),(785,80273610948720),(787,1026919682631098536),(789,1179681),(792,3023211),(793,2973999),(796,127008761372873),(797,11806618804453869215776),(799,702641815480746012),(801,15369650290),(802,120960708993171),(803,102266997989527),(804,1089970077414260850),(806,1040432681274515591),(807,4612122915974116933661),(808,129758144053387),(809,1418702609883955260),(810,11806208973589243494429),(811,1035943925054292115),(812,1053958323832209555),(813,34156139261156903793066016),(814,101167351906343),(816,3416445),(817,133605831188693),(818,842270998598623371),(819,828762946549137542),(821,3383659),(824,13577366650333038387277),(828,15704342561),(829,16242229278),(837,10551929453568162258958),(843,15435980896),(851,1089954680358510679),(852,1026935627563204762),(868,24181431311140196295327758),(869,96768768655499),(884,1026942225639629000),(885,1094503914618151051),(887,819735405792378934),(889,837749804301860922),(891,80273610948672),(893,23879015370781403396653070),(895,80273610948686),(896,34156139369260889183739936),(897,14315123807345938333762),(899,80273610948704),(900,1094478076094898330),(902,123617277192009961460531234),(903,842273747645841542),(905,309519165813032273038830600224),(908,98967590600828),(910,133604220297363),(913,34155991763778153507848224),(914,1360149213027319846),(915,34155991763780352463994912),(916,6936682921528617173085),(917,34156139369260888915304480),(918,133605428011155),(919,85769423691837),(920,279803768724178326555694850080),(922,116009685147786),(927,1585388571379499040),(931,15436529779),(939,6491118844266153468700924303376398),(977,102814740168782),(978,824242854582894622),(980,16242229462),(1010,9664077871),(1011,12322934001327489499206),(1012,125359158403281),(1013,3383583),(1014,2629919),(1015,1445673074652561430),(1016,19647258394225192691089440),(1017,1292568830941724704),(1018,128651249950798),(1019,3383599),(1020,12986944725439260139551),(1021,11843318655411913613344),(1022,14362787964),(1023,1059731987518848873676346228762),(1024,1508768004556062768),(1025,1094475876802961555),(1026,3547423),(1027,111526358554691710335696904),(1028,1058448728514674830),(1029,1094477526137757846),(1030,309519165923712734181814820878),(1031,11806425149669892284448),(1032,810742502202245148),(1033,85769423659067),(1034,11142315338119512449038),(1035,98967590600816),(1036,1044962120431952007),(1037,1094477525801844870),(1038,129208119345182),(1039,34155069322960886986653713),(1040,19647258443765338347929626),(1041,1445688469694595114),(1042,19647258394216945615552526),(1043,15436529728),(1044,15435980864),(1045,1277985),(1047,3514721),(1048,2892097),(1049,24181431311148993462222862),(1050,309519165923766780676683456544),(1051,70428452361209932601024662),(1052,2580767),(1053,86322065752122),(1054,80273610948732),(1055,1414224295265525786),(1057,34154552733070276633559054),(1058,1035929630799093894),(1059,14362787904),(1060,14362787870),(1061,3547439),(1062,1026919682966642856),(1064,1040432131183337622),(1065,2892119),(1066,133606032556210),(1067,16309330098),(1068,103366643826827),(1069,118761685434515),(1071,16242098240),(1073,1094504467595583658),(1074,19647258394225192422604814),(1075,3383631),(1076,279803768576604378913216659487),(1077,1589814654229069838),(1078,2744607),(1079,1040432130981970062),(1080,85766269542459),(1082,68613440138143526198296711),(1083,19647110820264355939139598),(1085,842269899086741643),(1086,14508844000472858901004302),(1087,10551803340134145040398),(1088,79168125919262),(1089,3481969),(1090,1914091971019407408),(1091,14352044302795322777610),(1092,129206173802669),(1093,11806208971939372072977),(1094,6494024117452704669832),(1095,37783211921949166198521888),(1096,1026938926702100680),(1097,102816753819802),(1099,1053944574902657067),(1100,16616688737389691836617105506075492358),(1101,2170465435547780508135207559380998),(1102,19647258394225192691040270),(1103,8633913992245169733770),(1104,102258474082319),(1105,121510196510876),(1106,129207784136843),(1107,128658296430698),(1108,10551974491763392094230),(1109,96218408665131),(1110,103915594293390),(1111,3416427),(1112,109412398870107956040917039),(1113,14020088508102268911676),(1114,133605092835482),(1115,13577366650333239574576),(1116,702630265642000443),(1117,118211594215559),(1118,8412710711340798935190),(1119,99517681959056),(1120,128657626120396),(1121,71635164107590728847581198),(1122,8486326530506415587462),(1123,1094477526070509718),(1124,1094477526070542490),(1125,6936818045462168944774),(1126,14564253847),(1127,29319845722916825407553568),(1128,12987016787981636993041),(1129,3023201),(1130,133605160050838),(1131,129207784399023),(1132,133605831123098),(1133,133604757135541),(1134,14094540954),(1135,10551929440923711389721),(1136,1094498968359362743),(1137,124807925784691),(1138,1292566082363932698),(1139,11806479192865420607517),(1140,13356005721448725102666),(1141,134702725243050),(1142,1292586425275514912),(1143,29319698112917294823981070),(1144,10551803340134145040406),(1145,515043509127709532471063355532),(1146,1099011914909311159),(1147,684600475110727713),(1148,129207784300683),(1149,1589814654229102662),(1150,29319698112943136233275424),(1151,29319698112917294823981078),(1152,13577312604388730871887),(1153,73147908139928159322849414),(1154,10201341985),(1155,62870636558501530330816648),(1156,1035925232752582790),(1157,133604757119154),(1158,1058448728716075162),(1159,133605831123154),(1160,10551893412126692425745),(1161,309517654212968340240143351840),(1162,6936818041062713122950),(1163,1035946675981140168),(1164,14094123101),(1165,1589788262728417302),(1166,1094503917571096746),(1167,118761685926023),(1168,8929070911221921120426),(1169,126456052252696),(1170,8486331036855090659496),(1171,11806479192865622065184),(1172,10551929453568162258970),(1173,14020088505352482938909),(1174,116010826260627),(1175,85768417288270),(1176,127008761110697),(1177,133605830877365),(1178,29319845686895725909377038),(1179,3579082724901046706193),(1180,29319698112943135964528654),(1181,115462278439051),(1182,100062068351030),(1183,96718234826095207838384153),(1184,1040449725516931207),(1185,309519165923712737481087778833),(1186,85769423954013),(1187,129207784677578),(1190,792729753094414482),(1191,259998239548057189669654773800),(1192,123615100291544634567647238),(1193,11806479192865420779552),(1194,114859759342597481028821024),(1195,117269494144196338226946082),(1196,118211594018951),(1197,13577366650333239771216),(1198,71032915212461105579409543),(1199,15704367182),(1200,842273746773524627),(1201,34155991687204313848217632),(1202,73146875099735434166681735),(1203,11806353092076122865689),(1204,14020088509751939129436),(1205,1094504467595583690),(1206,972895730301067417),(1207,11806208973589042167833),(1208,134706416484541),(1209,1630361895557636173),(1210,31738066224962816010682402),(1211,122105197422654854925770786),(1212,37783211944482009621430304),(1213,102816485294234),(1214,1094492920508293259),(1215,129207381745803),(1216,1711496507435892796),(1217,1094503917571219669),(1218,127008761258150),(1219,1040450275608019079),(1220,8929066404872709161106),(1221,29319845686869884500394006),(1222,8965959893569615552647),(1223,115462278144147),(1224,101167351947411),(1225,127558852821063),(1226,1094477526137757862),(1227,125359158263965),(1228,2150183021712667094620374800023562),(1229,127008157253798),(1230,8486470663287348846742),(1231,8523418197380820164758),(1232,37782916796570231252451357),(1233,1022435325195247754),(1234,8929061901822569136274),(1235,1040428282691068039),(1236,13355969693751284949066),(1237,127008023060630),(1238,125358889951436),(1239,1040450275608289415),(1240,46849454574777929994330134),(1241,1058449279075868826),(1242,125358889861273),(1243,15200554014284406333471),(1244,14765605011),(1245,1044962122311000233),(1246,12987016787981637378080),(1247,73450582312183234219262006),(1248,133605830910133),(1249,1040428282691272873),(1250,846779546028318867),(1251,1089950282312065105),(1252,968382783818088598),(1253,8006855301971831169081),(1254,972895730300936330),(1255,8523422700980447428758),(1256,103915862720668),(1257,103915862761628),(1258,98416425255046),(1259,8966135548799832473746),(1260,1035946125889290374),(1261,1035946124077326470),(1262,133605831139506),(1263,133605831139509),(1264,8966135551548611543186),(1265,1040432681274695830),(1266,788210208669253766),(1267,15906611372),(1268,1040450824424702118),(1269,73450766964290252902662348),(1270,1058470169796755610),(1271,127008760782983),(1272,1040450275608436886),(1273,1089988771125354635),(1274,1058456974516256922),(1275,1099011909875818634),(1276,15436791920),(1277,102265051635847),(1278,9664061455),(1279,13577312602188029493265),(1280,15436529776),(1281,18112759891526742782501747786997104674),(1282,15436791838),(1283,15435980912),(1284,15436791990),(1285,102265051004955),(1286,15436529742),(1287,102265051283483),(1288,12987070831177165439005),(1289,134156727894231),(1290,12322934001327489499150),(1291,62127641862191),(1292,16242229360),(1293,4295352335),(1294,16242229326),(1295,101167351849095),(1296,8412526042313250930856),(1297,309519165923789313519502458912),(1298,85221816000646),(1299,96720965439677298989531168),(1300,846779546095444141),(1301,842269899086971035),(1302,98967590600768),(1303,111063292403859),(1304,1040455773099180166),(1305,1094503917571063974),(1306,1094503917638443174),(1307,8375664084311025746090),(1308,101716571013289),(1309,6862977020473640075402),(1310,842269349196808334),(1311,1026919682631073959),(1312,8966135551550222180502),(1313,6510223390),(1314,8966153565944704819334),(1315,128656954572938),(1316,601694174053664785228046057536),(1317,8966085990511495233675),(1318,128651249950750),(1319,7969961829223346929810),(1320,1040455770549117063),(1321,788210208870621214),(1322,6494042137350181625991),(1323,96768768532615),(1324,128105386918038),(1325,120959836332171),(1326,129207381500043),(1327,13356005721448725102634),(1328,111225787599529899735777297),(1329,8633913992795529773222),(1330,65289410570967669760229521),(1332,15435489310),(1333,792729752087707787),(1334,15435980830),(1335,120960373448861),(1336,13355929156955920621615),(1337,1094503917571219657),(1338,14362239006),(1339,1040455771018895529),(1340,963853890657984601),(1341,79172421288017),(1342,1053967119656853683),(1343,129202415288454),(1344,564555066033151200969620537478),(1345,1053967120931905690),(1346,792729752825946256),(1347,1058442681200779430),(1348,702640713217220636),(1349,124806650757288),(1350,8412557571359201657000),(1351,126458199769116),(1352,8412526040113757872262),(1353,134706416476340),(1354,819684821075894287),(1355,500184299868763656465291255862),(1356,133605160050823),(1357,309519165923789306371401580573),(1358,1012654900665982928595003260938),(1359,120959836577949),(1360,102816284008587),(1361,129206710657163),(1362,68915671624569631903293594),(1363,7895909108658951888924),(1364,1094478076094898346),(1365,1094477526137757831),(1366,68915671629080378624761991),(1367,1094503914618151059),(1368,85222285762590),(1369,1044962121572728967),(1370,1103498469489172659),(1371,1089933784066957327),(1372,824254950485975175),(1373,133605428486346),(1374,11585118260681968443421),(1375,968376736571383955),(1376,968375087236792467),(1377,1040432681274720431),(1378,69823878640316744065187990),(1379,124806986391724),(1380,133605092581515),(1381,10551929462364255281166),(1382,6936818042713121415302),(1383,98967590600782),(1384,828762948898177171),(1385,96218407903275),(1386,12987016787981636984849),(1387,8486340029207381065789),(1388,1035926881885814886),(1389,68915671633582329186009230),(1390,1094500068206264470),(1391,279803768724178316658479456278),(1392,65289927079803932852248712),(1393,118761685704851),(1394,1094498966815842487),(1395,8966176069101918019757),(1396,6442835983),(1397,15827815375332908326944),(1398,8966176083945324929159),(1399,11806425149670160719904),(1401,8929174493463661822102),(1402,1099011912090706067),(1403,197919140020263),(1404,23878056036510077672480790),(1406,1099011913835569335),(1407,118761685672083),(1408,62128917192768),(1409,463043377573595008880301309966),(1410,85768417288256),(1411,102814740168816),(1412,13614206068893428342816),(1413,61575805526031),(1414,788223403681267761),(1415,56825306493165181198278796),(1416,657601420891791393),(1417,126450683093025),(1418,8966144558747664728211),(1419,133605830647955),(1420,15368724513),(1421,123315045737123898500644930),(1422,684590028676145183),(1423,133605830910099),(1424,1094498968694874259),(1425,968384983914987671),(1426,128657626120331),(1427,120960037904523),(1428,11585393033590585540658),(1429,120960373588107),(1430,4746628604347835298664172181831822),(1431,972895731106586825),(1432,40213893416898180202086447055729336352),(1433,1414215499172503602),(1434,954879131560116373),(1435,460568704576237018929451892768),(1436,118761685377159),(1437,73450656103665879947215002),(1438,19647258425742143007178777),(1439,279803768724178321057532600345),(1440,12214829159),(1441,15436529760),(1442,1022419930287661190),(1443,1044962121572802695),(1444,1630431714545877034),(1445,1040455773166362759),(1446,842259452384034894),(1447,86441110935733452277014553),(1448,842269349062525062),(1449,1058467422225785007),(1450,10551893430268634284049),(1451,71032767692543465094471831),(1452,279798327561762279809043578897),(1454,1094478076094898315),(1455,64986515114354248252702858),(1456,4685689757393953241241532473016346),(1457,56524034381555443589898378),(1458,96768432914478),(1459,10551893412126692392977),(1460,61146779970955291979548794257175543842),(1461,34155069282441135797829663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561585,get4 s2561585 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561585 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a40e882a905dd 0x13fc123833f0682 0x1fac44185b90bae 0x121208fc2690b2a) (w 0x269c1298a31040e 0x9d41d7418d84e6 0x70c0c6864905ee 0x5720c6c0170e9a)) (q (w 0x1fac43381cd84aa 0xb2e044879e8483 0x1dea166c28b1581 0x7744a742cf84d2) (w 0x140c04d847b0762 0x220c2ba86150a02 0x5bc0ae85950fd6 0x1a0c0868ab707ca))) (q (q (w 0x1f7c3de878d0f96 0x1ea400b874d05f2 0x28c41098484821b 0x278c16d80ef13aa) (w 0x22401181c310de 0x1ea400b874d0f3e 0x1ef40b8877a82df 0xcfc57780ca83bb)) (q (w 0x1d9449387e28197 0x9cc13a8a8d05cb 0x70c1d782db04ba 0x5c3a6877b05f2) (w 0xf845b442e78f9a 0x203c0ea80030552 0x1ccc167887d023e 0x220c2eb80cb05ce)))) (q (q (q (w 0x1f2c0ae85950fd6 0x77417c87df0e2a 0x5c3a687bd0ef6 0x32c03c816e8197) (w 0x10dc29886e5021a 0x10743de84350872 0x1a9c17c84190f52 0x1402065c0170e9a)) (q (w 0x1854320847b0762 0x2bc074410d87c2 0x574123815b003e 0x4343f587f70596) (w 0x182c307857d069e 0x1e343e580fd087e 0x5c3bd81710196 0x1b9207ec7bd0dca))) (q (q (w 0x1c343f1411f8596 0x203c57785ef05da 0x1e343e585d7021a 0x5be3de877b0e2a) (w 0x177457b83e11109 0x15541a086290e06 0x36406d8101009e 0x574123815b048a)) (q (w 0x5bc3f587f7023e 0x1e343e580fd0d3e 0x1b943bd81710e2a 0xf6c3cf40fd8f7a) (w 0x47e04483cc8203 0x26a07ec0fd0fbd 0xadc549416f87ca 0x14020eec2dd085a))))) (q (q (q (q (w 0xbb4441810d1406 0x20942ca87eb05d6 0xb2e0b8815d10ee 0x18720eec1dd0a91) (w 0x40c23e42e781ea 0x2d642ba86150136 0x1e7c2ca87eb04e2 0x22c0ae8683138e)) (q (w 0x26e3bd87bd00f2 0x40e1d584ab12e5 0x40c01f861b063d 0x22bc301861508f6) (w 0x10ec2c885950fd6 0x129c480410387b6 0x19ac30286410792 0x13a41c984d30c6a))) (q (q (w 0x56404389510bde 0x10f41ed810302ba 0x1e343e5879f0876 0x1f5c3bd87bd0e2a) (w 0x40e15181ef0fbe 0xa1418183250fc5 0x57404380050b82 0x187c09288050ad2)) (q (w 0x1e7c1ed87f911fe 0x1f7432482a30206 0x83c10982050eca 0x1b2c0da825703de) (w 0x26c02187150f1a 0x241407b80f50c3a 0x3cc34f87bd0ef6 0x1d341d787a90dca)))) (q (q (q (w 0x40e3ef80d7002e 0x22ca142c3b507cd 0x55432f82ef88c6 0x11418186c30b96) (w 0x7bc02b805f064a 0x23e412b87e30fba 0x1d9415082b3056a 0x1ef438a878d0f96)) (q (w 0x9e43ef848d0ef6 0x1d341d7810305ba 0xc7e43d800d002e 0x2a9423185570d85) (w 0x1f8c4f6845f0fba 0x5c3a6877b0f9a 0x1f8a1a7c7df091a 0x271c1a788f91662))) (q (q (w 0x22c02c805d0d06 0x1f7c246831f00b6 0x40c16f81b5075e 0x1dec0b880170e9a) (w 0x21b450a431f8f7a 0xb74145820c869f 0x70418f8191157e 0xebc3d4810305be)) (q (w 0x40e37280170e9a 0x1f8a106c0f705cd 0xc7e1ed82e78e26 0x12f454687df0eca) (w 0x2ae420b85b10456 0x70c16d89d50062 0x1d343e6820d0f52 0x5c4081825d002e)))))) (q (q (q (q (q (w 0x1e7c3de877b0dca 0x271c3f589b68727 0x21bc03c808b02ba 0x70c51884850426) (w 0x1d343d787a90196 0x1dec3728171002e 0xc7a1d4c0070f7a 0x1d942428611097a)) (q (w 0x26c437820f0426 0x5c4081825d0fbe 0x1e7c3de877b0dca 0xe4c1d480f30d3e) (w 0x26e00b874d01ae 0x92c2f089270ec9 0x22dc125c2b70c96 0x1f8c29487dd07b6))) (q (q (w 0x152447c89710fbe 0xdb421484d906a6 0x97400b874d084e 0x1dec37281710206) (w 0xea4003879f0f7a 0x26c24680d70726 0x22dc4b8824a856f 0x1f8c3ee840f1526)) (q (w 0x1d342a488f90856 0x5c4081825d002e 0xe4c1d4877b0dca 0xadc04d848d01ae) (w 0x92e3cf87bd07b6 0x157c2b780ad0069 0x21c11484bf0332 0x140428182a905da)))) (q (q (q (w 0xcfc1a0815d16ce 0x178440285851106 0x23fc3fc861f0c32 0x1d9201ac3db02e2) (w 0x474361812105ce 0x192419f8159027a 0x192c13985e1100a 0x1f428187270d06)) (q (w 0x92c16584bd03d2 0xd4219843b087a 0x1c543c687cb07b6 0x1b940b8810304ba) (w 0x1c3cf87bd0ef6 0xea4079869f0086 0x5c3a680d70726 0xd63ef809b0fae))) (q (q (w 0x1a445981310e51 0x1142ec86c30cc2 0x1f8c3ee8927064a 0x9dc30e876511f2) (w 0xb3414482b3056a 0x1c543c687cb034a 0x1b940b8810304ba 0x7040da87bd0ef6)) (q (w 0x278c3d4848d05be 0x1d3401a82dd04f2 0x77204dc7df002e 0x140c23e84bd0866) (w 0x17742ef8883105e 0x1f8c19786c28243 0xb7400682a1090e 0xf94090833f0466))))) (q (q (q (q (w 0x26c32482730d06 0x1ea43ef82df036a 0x5c3a6803513c6 0x1b940b8810304ba) (w 0xb9209ec77b0f7a 0x48409e8191157e 0x1924139868307ca 0x7043d487df0136)) (q (w 0xd416f89e3036a 0x40c12e86e502e2 0x5c3a6877b0f7a 0xd4179818c806b) (w 0x26e3d480170e9a 0x21dc34182710fbd 0x28ec37280790136 0xb8c17080d7041a))) (q (q (w 0x5fc17b82f30c92 0x1d3401a82f90d3e 0x40e3bd87bd002e 0x40a090c0d90ac1) (w 0x70401a82f30542 0x40e00b874d0c3a 0x12143088ae30f51 0x81410182070206)) (q (w 0x1d3417b82f30c92 0xd42a18545002e 0x234404d8682827b 0x1a7c0bf87af0d4e) (w 0x5c3a6803505f2 0x26e3ef877b0f7a 0x140459884e50ca1 0x9f4341827107ca)))) (q (q (q (w 0x20bc04d8ae30206 0x123c2ee85df1106 0xbcc32482e30eca 0xbe434f817f05ee) (w 0x1dec3de80170e9a 0x1f8c3ef80350a8a 0xfac3cf409b827a 0x20bc27c86c308d2)) (q (w 0x4f404d8a270bbe 0x1a7c0bf87df0fc6 0xd417182f705f2 0x1d343bd87bd0f9a) (w 0x79c2044035802e 0x40e0b886e48137 0x3ea09ec2ad02b9 0x1ef20c6c007001a))) (q (q (w 0x1e7a102c77b0206 0x81437280cb0906 0x1ef401a873301ae 0x92e0e88242841b) (w 0x8363d7820d0fbd 0x1ef421e843b01f9 0x1f7a07ec0350e66 0xd4399879f0906)) (q (w 0x8143de86e501ae 0x3f416787de840b 0x834079869f040a 0xd439980170e9a) (w 0x7c0e88898840b 0x91c12280af009e 0x2014425815d02b6 0x13c2b041d18552))))))) (q (q (q (q (q (q (w 0x91c12280af003e 0x1fac3fb85e702b6 0x744303401f8112 0x175c08f8341067e) (w 0x1f2c217824106b6 0x8143bd87150f1a 0x22406587af0866 0x32e37280350e66)) (q (w 0x836004865713b1 0x9060fb892709e1 0xc0424084e70fc5 0x197401a8733059e) (w 0x16b431e82410eca 0x2da42ae85630696 0xaa40ed82290036 0xd0419f850105c6))) (q (q (w 0x18642f0884b1106 0x1f2c391847d0c3e 0x1ef400b874d0e2a 0x1f7c16782050ef6) (w 0x25d2114c0350e66 0x92c00d41db83b6 0x1ef408082288037 0x32a080c4a30fbe)) (q (w 0x1f7c16787bd07b6 0x1e7c08080350e66 0xd040e8833e8197 0x2b40ac41018bc2) (w 0x1d5a056c0d90212 0xb7a0e8c5e11096 0x10bc0ee83810996 0x11f2114c44905f2)))) (q (q (q (w 0x3f404481010c3e 0x1c543c687cb0dca 0xf6c39982cf0ef6 0x1a7c3ef87bd0f3e) (w 0x81406587a90452 0x40c00b874d006a 0x29a01ac7bd0ef6 0x29aa065c1150fd2)) (q (w 0xf6c49c40fd801a 0x8161978aee8207 0x233a114c451128d 0x2e418d424184d2) (w 0x4d405e424b852a 0xab62ff83cc817b 0xbba15bc0f70ded 0xa540c842cb863a))) (q (q (w 0x64616f82dd0382 0xb72167c1c30975 0x2c54042e585e2 0x2e437b42e7801e) (w 0x24140b4876e85df 0xd2e0b48b3c863f 0x289a1c9c26912c5 0x9c428043a98422)) (q (w 0xec610385c88757 0x8a1e3c16911bd 0x4521d4c88b0752 0x29c05281450052) (w 0x14d43a440a58072 0xb1c0fd41158f56 0x47459d41458112 0xcfc164831d02b2))))) (q (q (q (q (w 0x7ee2f088050682 0x7a403c806f0971 0x1be0dc89c304b6 0x11ea061c0c3053d) (w 0x540b742c787ca 0x103e1388a60802b 0x109e21a84370bdd 0x10de1ec83d50bdd)) (q (w 0x26423e85750c31 0x116401b845c887b 0x10fe0b18654806f 0x2a3440b82b905b9) (w 0x22b2240c1b50f92 0x175c3f5815b00f2 0x58c16e82e311ce 0x1f8408e830d0dc6))) (q (q (w 0x120419986c10ef2 0x121e4648a18861b 0x70c240822d061a 0x70c3848a18861b) (w 0xc360e08b07061a 0x8cc40b448185be 0x12ae15c82531472 0x12fe240820f061a)) (q (w 0x1c12d80591195 0x12fe186820f097e 0x286426cc9ef10dd 0x205c10188c7090a) (w 0x188c144848105ee 0x13a618684bf052a 0x4741d487ed1221 0x26cc340817d0dc6)))) (q (q (q (w 0x1e7427485870956 0xbe417b88170406 0x188c3bc848105c6 0x12fc18682950512) (w 0x9da0bec30d05c2 0xc36365825b0116 0xbdc40b43a9841e 0x1fbc19e448185e6)) (q (w 0x80c2558314897f 0x5f416a82d30902 0x96c02c8b628903 0x5c43dd44ab85ae) (w 0x1cd424588e089d3 0x83c10889950386 0x13c4125862289e3 0x14a6240817d1556))) (q (q (w 0x155607a80f70c45 0x15542abc52d0f59 0x14a629487df02fa 0x232c0b8831d1049) (w 0x1eec3bc807904ba 0xb6c12d82530956 0x1c240817d01ae 0x12063718529041e)) (q (w 0x14a41078059090d 0x14a2243c4810386 0x1fba243c48710f6 0x58c18d833f023a) (w 0x8cc40b83130d82 0x35c18e848704ba 0xb5c3718529041e 0x1de424081b502fa)))))) (q (q (q (q (q (w 0x5f45548a1882fb 0x12040e18529041e 0x90e134824282fb 0x2014122815d1101) (w 0x20e455e43139096 0x121e29580348903 0x2bba255c56504cd 0x196452345298bae)) (q (w 0x14422aec00d026a 0x12ac57745118172 0x15b60c18a648957 0x20222b7c1ef1065) (w 0x15d6108825703be 0x156a2bec12b0299 0x11822c2c25d04d2 0x19fa2cdc45f1146))) (q (q (w 0x121c50e8775022e 0xa5c465831d0cf6 0x18ac02c802901ae 0x13da08bc17d0116) (w 0x15242708ab506ae 0x16c42638485119a 0xa5c0cf811703fa 0x45e02e820f05a6)) (q (w 0x232c36582330751 0x164014811705ae 0x1b8c4ff866e822f 0x1edc0b5869a8753) (w 0xc7c36c45a18dbe 0x22da18fc9050d32 0x14b401a45ad84d2 0x3dc14b804d0b6b)))) (q (q (q (w 0xea436a45c18e1e 0x26b44da80fa8753 0x172653c87ba8b8f 0x4dc48184251275) (w 0x5cc41245ef800e 0xcfa2f9c6d50ed6 0x1df2305c7790e5e 0x1e72307c7e104d2)) (q (w 0x14a43b7461d942e 0x14a62f384830fd6 0x1b42314cadf1439 0x1784402833f0bce) (w 0x179c43683ce8c7b 0x2ad41ab8b2a8c93 0x16fc2e082891526 0x4bc15e45bf852e))) (q (q (w 0x19560af882b0c56 0xb5c107811704b5 0x14a450c41178b82 0x1b6412086d08a53) (w 0x170c55242418dc6 0x11b42128549093a 0x117c237893b13e6 0x23ca2e1c05900ba)) (q (w 0xd441de80f3030a 0x67c22f859b13e6 0x16fc2e189d313a2 0x15402e82d3052e) (w 0x16418c81170122 0x1ba403240558b82 0x241432a814b0f6a 0x14a43c940919056))))) (q (q (q (q (w 0x52e1208a190c52 0xc6418e80911232 0x110406981370866 0x35c0798425088a) (w 0x90658c87b48123 0x24ec23186e90296 0x4dc18c831d08ba 0x3ec225844d07fe)) (q (w 0x10cc46684b90122 0x246011800701ae 0x1a40f681e90139 0x20ac315812f154a) (w 0x1ea20a5c49d02be 0xe74537835907de 0x13242638609132e 0x1eea1ffc49d154a))) (q (q (w 0xf2c212c5af14f6 0x27f42f9863d0c0e 0xe1c142444b8fca 0x2840888184850b) (w 0xe4422582850146 0x274c4e8823900ca 0xa5c18c831d07fe 0x52c08b802301ae)) (q (w 0x170409b85c100aa 0x44404885488223 0xa2414a829700aa 0x45c2e082d705a6) (w 0x17bc2a440558b7e 0x57c04e862a8123 0x16c35480a08223 0xea2050c06300ae)))) (q (q (q (w 0x27f4189813d0c96 0x7a408880a10fca 0x12740e584c903da 0x15c0318091097a) (w 0x16c18583110412 0x8c2df805503de 0x35c1448297022e 0xe2202ac5c105a6)) (q (w 0x137a02bc00700d6 0xf7c1e6406b8422 0x2861bb81da8123 0x189c13483310d81) (w 0xc740d681bd0fe2 0x224c313411183de 0x27bc51d411783c2 0x52e0e18a31000e))) (q (q (w 0x298a0f6c0bf0325 0x23c211cca21036a 0x12c426542858902 0xb4e02a82de8513) (w 0x27dc57a811705c1 0x1c24464822d052e 0x231a189cafd0182 0x2632019c0330062)) (q (w 0x150c25c402b8056 0x2b3a1bbcae50916 0x224c1c3c22d05ee 0xf1c08e88c90e12) (w 0x8c40785d70fd6 0x1b540b483771012 0x3bc07b86950f22 0x2aac1718033118e)))))))) (q (q (q (q (q (q (q (w 0x5a63b5879d0056 0x2b9c1bbc3330d65 0x27343d083bf02ee 0x151417c8793159e) (w 0xb8c019800705e6 0x5a40dd876b1556 0x122c29e85168067 0x2aac0b481c70066)) (q (w 0xc4c0cd4033852e 0xbcc29e8a910cca 0x1e5c0198297108a 0x193c1bb416983c2) (w 0x10bc37f83bf16ba 0x1e8424484b30cb2 0x1e4c54888f515fa 0xbcc2a2853d05f2))) (q (q (w 0x9a40f087970066 0xa5c0b488510046 0x5a63ce876b05aa 0xc4e125822d0a21) (w 0x8241bbc7a30635 0xb7401983130dfe 0x23aa1c4c29702d2 0xe2456782bf159a)) (q (w 0xa5c0b482dd0066 0x18cc5a442bf837a 0xdda1c4c79d0486 0x11fc244838903de) (w 0x6b43b5829711ea 0xcc15f81c30046 0xcfc5868022857f 0x5643f585d715de)))) (q (q (q (w 0x2d3435986d502c6 0xa5c125831b023a 0x6020b1c0d70ed6 0x1b520c0c15f111a) (w 0x60437f8803163a 0x9448482690fe2 0x58c0f784f10046 0x1dac3ce8033063a)) (q (w 0xa5c0b482dd035a 0x144437f4025857e 0xb74012818190b2 0x96019829702d2) (w 0xc7415c838702c5 0x9446389950302 0x9601982970f3a 0x8b408b8a8b10a9))) (q (q (w 0xae40f082971192 0x2aa428881928067 0xb840198708822f 0x28aa019c29705ba) (w 0xb4c16d4163861e 0xd644d6836482d3 0x6ec17b81688303 0x3ee1fb80fa8377)) (q (w 0x3ea118c49f0461 0x267c24540fb87fa 0x1efa15cc9dd07ee 0x5a15fc77d02e2) (w 0x244ed40178a5e 0x45e5ae811685a7 0x15a05ec00d0179 0x62c4cc4057833e))))) (q (q (q (q (w 0x2960c180a4861f 0x2d6212bc21104ad 0x34525416d82da 0x83607a820c86cb) (w 0x26f21bbc4491531 0x22401143878866 0xd3e1a7815c8713 0x1b7a144c3810511)) (q (w 0xe0635e87d9050a 0x1ad43d882850dad 0x26821c0c3810a62 0xffe1ed83a989ce) (w 0x11a422f883b0d59 0x191c28c444b88c6 0x3dc07a819a8903 0x78e0f181508993))) (q (q (w 0x132e4dd81e91385 0x146a28bc5cf0045 0x188214dc3fb0536 0x34047452983be) (w 0x80c12d45af8012 0x16fe03c89fd0046 0x16fc28bc0890a2d 0x2d043ec45bf80f2)) (q (w 0x57c0a9882a8b83 0x1cdc299875e8b87 0xb26164848e8bdf 0x6ba2f9c3250695) (w 0x9c433741af84e6 0x44a310c6d10dc6 0xf6c359411381da 0x18ce2218ae08c53)))) (q (q (q (w 0x1dba31ecb0b0dc5 0x3b406245f38be6 0x1ab41978766818b 0xf6c4af465590e2) (w 0x244a32bc50309fe 0x8c42714659864a 0x23dc23b423189ba 0x8a428a465d88f2)) (q (w 0x199658087788453 0x1d8a33dc3a112f9 0x65c28d468387b6 0x10b422e89d50172) (w 0x2aec1fb891f0742 0xc36109830c8d3f 0x11e423e83d71635 0x22bc4d4854e8d4f))) (q (q (w 0xe6c4d646e58cc2 0x2774245869f0e2b 0x117408e830504f2 0x1c5e1fb87c31576) (w 0x2ec0ca89ad1531 0x22d456e88dd0742 0x122c13c8305023a 0x154428e85150a32)) (q (w 0x1f0c1fb871708c6 0x2c6a38bc6610b9a 0xfac4de871306f2 0x175c13483db003e) (w 0xc9457785df105e 0x13c10f830e8e4f 0x89210fc3050606 0x3242be422586ea)))))) (q (q (q (q (q (w 0x3cc17c8836861f 0x145e03c851686eb 0x15f635983230ed5 0x14021d5c3df0755) (w 0xbe4326472984d2 0x11ec11284788c9b 0x175c30a833f067a 0xc8c2c887eb0b16)) (q (w 0x1d360048a448e67 0x15dc19c80ff02dd 0x16f42dd841d06f2 0x1ec135824710fa) (w 0x15e40b3801481ff 0x18b457b85030c96 0x5658d85eb0ae2 0xde41bd88070a05))) (q (q (w 0x187c08086ae82cf 0x1ae43588015058e 0x9ac03d81670d4a 0xb1c23280fe802b) (w 0x16ec3fb882f021a 0x1ae43588015048e 0x15ca00ac07b04d6 0x212c0338245110e)) (q (w 0x13b427384eb008e 0x165c21e88ef0c3e 0x9ac03d801511a2 0x1b0454486a30d8a) (w 0x4ec04c4015812e 0xf942bb882f058e 0xa6405c8850808f 0x1ee2448b1680cf)))) (q (q (q (w 0x11e404bc8310215 0x20bc23182c68133 0x4361fb895881ff 0x138a09dc81b1219) (w 0x12d20b3c4dd1186 0x29cc1ac416f8a82 0x1f43b542459306 0xb1e2a1816884d7)) (q (w 0xb7c17081eb1519 0x13a43714339893a 0xf96004896486f7 0x28a221ec2690e45) (w 0xc7432a802304ba 0x138e19e863b0682 0x71c274c4870d79 0x13b409b863e89db))) (q (q (w 0x2192276c29702d2 0x9a418c831d0a72 0x2b1431f80230412 0x1abc35d81c713c6) (w 0x5a42768055035a 0xa5441586a30d82 0x44214ac29709d2 0x83c01189251056)) (q (w 0x13ec18d81a1034a 0x21640b486af0d76 0x16d2088c137052a 0x144435a833711b6) (w 0x18fc39a8abf0626 0xa5416e802f0222 0x264547411182d2 0xb7456080eb154e))))) (q (q (q (q (w 0x1abc32a86c10d6e 0x10cc04c42958222 0x16342438aff0d7a 0x1b0435b82950532) (w 0x20ac08886af0caa 0x2664c8892d1232 0x8c0e080fd0ccd 0x20ac19f8aef04ba)) (q (w 0x9e418285cb0bae 0x195436082dd05be 0x26408886ad0d5e 0x3f40114295823a) (w 0x3f619f8aef04ba 0x175c3f581590d45 0x1954360863f01fa 0x47404c81110d5e))) (q (q (w 0x27ec415829501ae 0x27d435f42958222 0x1adc3368a891286 0xc4e35786c50d82) (w 0x13a635987270045 0x17402d83130116 0x1adc35886a50d72 0xc4e35786c50d82)) (q (w 0xc4c032806d0b35 0x1ab414a882b0d46 0x24cc24340658222 0x208a036c6bd0916) (w 0x1b4561810b04f2 0x183413e8213001e 0xc4c32a86c10d76 0xa54357882b0d46)))) (q (q (q (w 0x1b60f781110d5a 0x13a2276c7270d65 0x1a9435c806500da 0x1a8c36286c10d62) (w 0x1ab435b86af1056 0x1ae427640658222 0x1b1436086b10d4a 0x1abc41581110d5a)) (q (w 0x236a036c6a30d6e 0x1af42438a8f07ee 0x183413e886f001e 0x194031806d0046) (w 0x20ac35183130d76 0x19608886ad052a 0x177c1d080ff08bd 0x9c44a189270d7e))) (q (q (w 0x1b04032866d1512 0x20ac08886ad0d8a 0x19635b86af052a 0x16341c084bd1469) (w 0x35c07b82790e26 0x227c16f82db04ba 0x1c9c01181c103ca 0x18fc50f86b307b6)) (q (w 0x26441586a300ca 0x1a9435c81110d5a 0x1b1436086b70d62 0x129c35e40658d5e) (w 0xd6c389802312ba 0x28543f3872700f2 0x118c22f83910d66 0x1ac435286b908f6))))))) (q (q (q (q (q (q (w 0x175c43386c10d6e 0x1b1449385df105e 0x18a418089fb0d5e 0x132036c6c10d6e) (w 0x246429a801707ee 0x27ec03686bf1166 0xc0403286ab0d82 0x249c2ec8661064a)) (q (w 0x14a036c6af0d8a 0x21c4de808306e2 0xe443598a150fce 0x1a9435c84631372) (w 0x1b1436086b70d62 0xfac35940538152 0x175c43380530133 0x1abc49385df105e))) (q (q (w 0x18fc35b86c10d8a 0x112446a405380da 0x14d435a406d81da 0xd2c343806d01ff) (w 0x1b1419280650d56 0xe2c07f406d8d5e 0x11c420884150a92 0x1b408e845d11ba)) (q (w 0x1b603286ab07fa 0x1b403280170d55 0x269c29986bc80db 0x8c336806d0c7e) (w 0x14c12e826904e2 0x1abc03286ab0d82 0xfec149890a80a7 0x14d4297804d0d86)))) (q (q (q (w 0x14c351406d8d56 0x31c00b40539056 0x3fe03286ab08c6 0x22cc011890d0d7d) (w 0x1b0418b831d15de 0x5a088c6af0d8a 0x178433081111036 0x3fc23d861f0c2e)) (q (w 0x2403286ab0d6e 0x3fe02986ad1056 0x5c036881b09f5 0x1b0200bc0090d56) (w 0x79635b81118c52 0x14c356813501fe 0x111c45d899a80a7 0x1b0c35e836907ee))) (q (q (w 0x14d42978533009a 0x14c07fc63f0d56 0x26b4223405380ca 0x219c1e4835b073a) (w 0x1b0c35b83db0d76 0xfdc48c42938722 0xa5441583ea852b 0x1adc03082930c2a)) (q (w 0x13435980530d82 0x1aac29786c30a6a 0x9d40fd429380ca 0x22d20fdc1cf04ba) (w 0x8c0fd865501fa 0x1b0c35d86a316d6 0x187c2f082930a5e 0x14d4026882b07d6))))) (q (q (q (q (w 0x1abc02980650d56 0x14e35b86b30d82 0x103c272896b0d7d 0x220c029866d0756) (w 0x1acc36283eb0c32 0x1af429786c30d82 0x1aac41582930a66 0x14e35b86af00ca)) (q (w 0xa4c02984631575 0x14d4297804d0d86 0x2d92029c0650d56 0x19b2032c25d04d2) (w 0x9c401186ad039e 0xd0431d848f04ba 0xb8c35786c50d82 0x20bc04c40fd80a6))) (q (q (w 0x20ac07e80998bbe 0x3fa0fdc6c10d6e 0x1b602982f300da 0x6dc359816d0cd9) (w 0x1aac17f80dd03ce 0x14c17186af0d82 0x1fec271416d8d0e 0xbdc149c8110d66)) (q (w 0xb8c35786c10d6e 0xbf414942ff80a6 0x1b0435b82ff02da 0x1b402982e30d5e) (w 0x5b60fd86a31056 0x222433088b30d7d 0x138c4e285d9063a 0xb8c35786c50d82)))) (q (q (q (w 0x5b431f882b00a6 0xcdc517429383f6 0x1b40b6863f0526 0x1cc4359416d83f6) (w 0x1abc02982e30d6e 0x20ac360816d0046 0x1adc04c833c82db 0x195402982e30d82)) (q (w 0x266415816d0d5e 0x175c3f5851702b5 0xbdc00586b309c6 0xb8c35786bb05e6) (w 0x18fc415811d00a6 0x117c4dc81390d46 0x26e407f809908c6 0x1b0a07fc09908c6))) (q (q (w 0x3a402682811576 0x15842c0803f084e 0x1fe400c80b1000a 0x20bc0ad8159060a) (w 0x175c2ef87eb0b96 0x1a8c32a86ad01fa 0x1ae4021813703ca 0x119c35786b10d4a)) (q (w 0x1adc22f811d0d8a 0x16415809908c6 0x1fac35189110d65 0x19b413883410bae) (w 0x474415800501fe 0x1b0404c846308be 0x1602982e30d5e 0x173c56d81e11021)))))) (q (q (q (q (q (w 0x224011806d0133 0x207c364866d00f2 0x14c36086bb0d66 0x1403086a30722) (w 0x1b636086b70c52 0x1e404480990045 0x1acc40f86c90cda 0x141c886bb03ca)) (q (w 0x14c03688930d46 0x514359406d8d82 0x8c13486a30d56 0x18c18c8337147a) (w 0x1b408e805d1126 0x1abc02980051056 0x61402b40998d82 0x54336809905f2))) (q (q (w 0xcdc1198a3d0046 0x1adc031805d0632 0x4744498301000a 0x56029882b00da) (w 0x1acc43385bf1429 0xb4440884e30bae 0x1abc36086b705ee 0x13ec002839105c6)) (q (w 0x20ac036811d1126 0x11ea02bc6a300a6 0xa7c04cc111052a 0x20bc29a804d15fe) (w 0x13ec2a286b70bbe 0x20ac036811d1126 0x2c602b86ab00a6 0x19b40db80170c7d)))) (q (q (q (w 0x97413880231022 0x2c41a0863b09c6 0x474449801500ae 0x1abc360882b00da) (w 0x1b0a00ac05305c6 0xa0422a84570b8a 0x14029853d023a 0x5435686af0caa)) (q (w 0x14d404c804c802f 0xcf42ef882f0d6e 0xb8c35780150caa 0x14bc361801700a6) (w 0x195419e85d70b96 0x14c17186af002a 0x272200bc82b0d56 0xd6c55389cd0992))) (q (q (w 0x151436087e7137a 0xbdc40880050722 0x175c433817f05e6 0x1a1c4b385df105e) (w 0xb8c35b801705f2 0x1abc00a865500a6 0x129400e40158d66 0x1afc2f188e903b2)) (q (w 0xdc420d83a10e06 0x1f9c4de846708ca 0x20bc35983db07d6 0x177c433866b1106) (w 0x20ac07e85d70bba 0x1b140028391002a 0x1ac435c86b70d82 0x560d088be800b))))) (q (q (q (q (w 0x5e40788311379 0x7656b87170c2d 0x275c28d80bb0e99 0x11041f8891680a7) (w 0x2cbc48b405786a6 0x11bc00e847680db 0xe6c3ec8abb08c6 0xf6c3e18433135a)) (q (w 0x122c50085330f32 0xd418083f700a6 0xb0c29a804d0a5e 0xfac1c888fa803b) (w 0x3b409685a1116a 0xd44238867b0c26 0x1a7c48b835b08c6 0x7446a84471532))) (q (q (w 0x1e6402983db0916 0x1341fb8a010602 0x14bc01a82c30a6a 0x13402b85330f6e) (w 0x7629780350a6a 0x1bda029c541168d 0x17c42ea80130092 0x1522009c83d0c46)) (q (w 0xfdc01b40998902 0x3a62ff89fe8163 0x11741c884631269 0x1cfc22c40fd88c2) (w 0x1b243f583910c2a 0x3f607e811d02b6 0x3fe06782fb0581 0x2142088c2f905b9)))) (q (q (q (w 0x48401f41458562 0x5b60e189608243 0x28da0ecc1c50b0d 0x94c56183150466) (w 0x12f440041e58386 0xb41ef84b90796 0x9cc2d283910cee 0x79c54682330676)) (q (w 0x97440480790ee6 0x1de40e1876b04a6 0x7ee0e181690422 0x2e455c88a50ded) (w 0x7ec428890d03ca 0x16417741e58422 0x94c19d827683f7 0x22c5618a390386))) (q (q (w 0xa0637b886f00ba 0x23e0068273011d 0xa0404782f31459 0x70c43782531472) (w 0x2b1c518408f9586 0x70c5af82071586 0x217a047c08f0426 0x23c01881d31466)) (q (w 0x2922047c1c310a2 0xebc1298a5103d6 0x8dc43141eb8386 0x7ac0f4884d145a) (w 0x1dcc51a8489051a 0x27520f5c08f0386 0xac44d28a1f061a 0x70c3b981cb0516))))))))) (q (q (q (q (q (q (q (q (w 0x8de0f281eb011e 0x69413985af0541 0x26c047886f046e 0x269211bc1e503d6) (w 0x84c426828b056e 0x70c3b9809b046e 0x8de0f5808f03ca 0x2bcc4d280bf139d)) (q (w 0x217c11b83af0c8e 0x1dcc0f2808f03d6 0x28c2047c71f0386 0x151c38f81c315c6) (w 0x27bc1d7821b0336 0x1214308824d00b6 0x28c202dc71f011e 0x121416781c31646))) (q (q (w 0x2694003871f011e 0x227c006805f00c6 0x1c7c04781c300b6 0x245453b8a5680b7) (w 0xc2c1888a8d0672 0x70c3b9805b0406 0x1c7c04784850c22 0x1b2c5af8a3080b7)) (q (w 0x70c3b982f3109a 0x100c16788510062 0x23c242805b1586 0x3d4518405b8e3e) (w 0x3a404841e58386 0x7ae3b5867701d3 0x1de40f286f70116 0xb3c1ad8611097a)))) (q (q (q (w 0x1e4047848509b2 0x16c129825d10de 0x1de20f2c71f0386 0xac4516827303d6) (w 0x9740f289e310a2 0x21bc12984cb00f2 0xb3c25e835b00b6 0x1c7c0e184850c22)) (q (w 0x18c44ad405b811e 0x105c25e877d14be 0x1bdc528802d08fe 0x70c12986cb03de) (w 0x1de404787770e3e 0x1db43158aca83cb 0x192c1ad8805088e 0x12f42a389ff01d2))) (q (q (w 0x3a633b87790da2 0x219c32088b70ef9 0x3a420b835b0122 0x16c047877704ba) (w 0x1dac3bc83df0e3e 0xf7c2d781e50cee 0x3a633b876b0ef2 0x24456a841b0ed9)) (q (w 0x1fac3018615116a 0x1dbc3158b670b2a 0x199c06b81fb00ba 0x1de407489e3143e) (w 0x1c7c3b586d10b5e 0x1522048c67700b6 0x105c561850f119a 0x29dc29481e903ce))))) (q (q (q (q (w 0x21bc115805b04ee 0x1c7c0e1809104b2 0x19dc13586d08123 0xbcc56140918122) (w 0x9cc13a8a2d051a 0x3a6048805b0e3e 0x5740af814d02c1 0x139c2688637100a)) (q (w 0x8b411787790efa 0x7bc1d78777158e 0x23c03386d100f2 0x214405a80eb01ae) (w 0xa645af8a3108fe 0x94c365805b0dee 0x3a44d381c304b2 0x1bda02dc71f0122))) (q (q (w 0xc62033c0f701ea 0xe440f7845f0596 0x24627388e909a2 0x2d603e825516cd) (w 0x27aa074ca330069 0x796237846d135a 0x19ca0f4c9dd0069 0x146c01a41eb952a)) (q (w 0x137c1c8856e83f7 0x1d3401a421b89ba 0x8be0b283a8845b 0xd211bc8630069) (w 0xa3401a424d87ee 0x9ae148803484ab 0xd2140c5270069 0x146401a428b8a2a)))) (q (q (q (w 0xa462448034851b 0x1212149c81b0069 0x143c01a42958a0a 0xa7e28980348533) (w 0xd2150c50d0069 0xfd401a42b787e2 0xb461fe80348597 0xd214bc2970069)) (q (w 0x141442f42ef8a4a 0xbfe45a803485f7 0xd2185c5050919 0x231c01a431391b2) (w 0xe0646d80348673 0xd21e4c6630069 0x171401a43df888e 0xd761ae803487e3))) (q (q (w 0xd21fac71d0069 0x278401a43f78e5a 0xff64ef803487f7 0xd2201c5051349) (w 0x26fc01a440f9382 0x105652080348823 0xd220dca990069 0x2aac01a44419426)) (q (w 0x11b647a8034888f 0xd223bcaa90069 0xabc01a4481932a 0x12164eb8034855f) (w 0xd2243cac90069 0x2bb401a44899016 0x12965738034891b 0xd21c5c38b0069)))))) (q (q (q (q (q (w 0x2b7401a4385870a 0x13265578034894f 0xd2265cb1f0069 0x247401a44d19266) (w 0x31e063803489b3 0x287226ec5050f51 0x141420444df8a0a 0x138e59080348813)) (q (w 0x2bca260c4c10069 0xd9401a44e98a0a 0x13b658a803486cb 0xd227dcb170069) (w 0x2aec01a429d853a 0x143e59d80348a1b 0xd2288c9eb0069 0x141404d45139192))) (q (q (w 0x9fe282827e8137 0x24820eec50503b9 0x13c401a45158a0a 0x145e51a803489e3) (w 0xd228cc7090069 0xcc01a4025804a 0x45e08b80348067 0xd228dc5051311)) (q (w 0xddc01a42b98572 0x3ee07d803486ef 0xd2015c02b0069 0x243c01a452590ae) (w 0x14a634f80348a4f 0xd229cc67b0069 0x8a401a429b8536 0x2c605880348453)))) (q (q (q (w 0xd203dc07b0069 0x14141f24245848a 0x26604c803487cb 0xd209dc13b0069) (w 0x235401a453d8dd6 0x30e28280c28adf 0xd202bc0570069 0x79401a410d821a)) (q (w 0x7964098762806b 0x3a282c24d148d 0x20fa2b8c27504e6 0x28427f45738ad2) (w 0xf8c05540a18a02 0x14061ed88fc8157 0x15de01182050e71 0x8d439c457996a6))) (q (q (w 0x1d3c3a585790e92 0x187c2f08745135a 0x5d423c86170cc2 0x118c35584490d1a) (w 0x153a11ac7410866 0x1914377457989ca 0x9c433981cf134e 0x1d1c3a7864f04ba)) (q (w 0x1d0411a86ab0866 0x1d2a11ac7390e96 0x284430f85e10aee 0x1a343a081750e9e) (w 0x8d435584330892 0x142455e86cc846b 0x11a430f89790ad2 0x5d43a783291422))))) (q (q (q (q (w 0x8d439b86ab0866 0x112434641758e82 0x14b4026417582ea 0xc5a0bac175046b) (w 0x54405b80d3056a 0x2de20581750266 0x2cd40a783bb1359 0x29bc20580b70662)) (q (w 0x5d40998745153e 0x2dc2228996816f 0x11240ba8745046a 0x10e447640b7846a) (w 0xaac39c40d38bea 0xad611983348557 0x26ca18bc2790519 0x219c05a433588ea))) (q (q (w 0x19842a740b58fd6 0x21da205c5d90777 0xa4446b457785c6 0x16361bf89e88b03) (w 0x7a427d80bb094d 0x1d144d643fb87f6 0x1d2a27dc24d11ba 0x23ec23d459787b6)) (q (w 0x1cf43a082ab0b2e 0xe4427d83df06b6 0x93422e82ff08c6 0x1d3c48d8a1089f7) (w 0x1174355811d0d9a 0x10c406b82ab14de 0xf7c3a08433049a 0x27a2cdc74507f6)))) (q (q (q (w 0x10c401381eb030a 0x5640ad80d700f2 0x18543f586cd0556 0x106c1bb843308f2) (w 0x11c420883bd0786 0x13ec08e8133026e 0x1d141fd824d0556 0x9e3a083c908c6)) (q (w 0x1cf43a0859711f9 0xd6c208841b0866 0x11742cd8391026e 0xaac1fd80270a1a) (w 0x122a013c24d0e8a 0x1d1421883690e2a 0x106c2868027049a 0x1cf44de874a877b))) (q (q (w 0x5643f587410c2a 0x10cc1de80d70d9a 0x117408e82ab0836 0x227c38d43bd849a) (w 0xae437d80790bca 0x104c1ac839b0e7a 0x15bc146835b06fe 0x2e405f86cd0862)) (q (w 0x1841de86ef018e 0x143422e8391023a 0x31e12687450556 0x25e4182851d062d) (w 0x1d3c15587370652 0x1c6c2c3848a862f 0x40c2f2836903d6 0x1b3439e82ab06b6))))))) (q (q (q (q (q (q (w 0x1b3445d898b0b3e 0xc5c1fa8137032e 0x1ba435582ff023a 0x118c013824d132e) (w 0x26f430f856907b6 0x1cf43a280c70e82 0x1d2c22282ab0866 0x1984495874e862f)) (q (w 0x138447884e50b22 0x121c39b86cd0d56 0x2e43778aa30a72 0x31c23182ab08aa) (w 0xc5c2b780d70836 0x10ec1d6437f849a 0x197c23d847907d6 0x1f9c3a543ad8c2a))) (q (q (w 0x1d0c3a783ad10ce 0x31c23182ab0e76 0xdbc39e84cd06b6 0xe441ef829106da) (w 0x9c0cb80ed0d1a 0xe844ea828d0a3a 0x106c2b7837f05fe 0x15421b6c24d062e)) (q (w 0xdb43a0437f8cc2 0x201447886cc86db 0x118c15585510cd2 0x1aac194856f01ae) (w 0x122c1b1874f132e 0x1d1418b83df004e 0x11436643bd818e 0xef428e828d04f2)))) (q (q (q (w 0x1cec37687430e6e 0x1d044cb86ab049a 0x9c24583630e9e 0x31c3a2831707be) (w 0x96c38d40c786da 0x121c1c8805d0c92 0x2f436686ef1276 0xdb424584b3018e)) (q (w 0x106c013824d0556 0x15bc06b83df06b6 0x123a013c73d062e 0x26b402640c785c6) (w 0xf3218bc7450a5a 0x1ce21b6c86709de 0x12e40d6824704d2 0x187c425871b0bca))) (q (q (w 0xf321dec2ab137a 0x15041de835b0bca 0x219c1ed87470e36 0x1d2c3a089bd0c2a) (w 0xef639e84330556 0x1bbc1c88475145d 0x9741ad81cf11fa 0x1cac25e88b7096a)) (q (w 0xa545a581fd09ce 0x186444183db0e92 0xaac39e874b137a 0x1bc5a28334839f) (w 0x73c10888d703b2 0xf6c4de861510ce 0xaac39e87470e96 0x10cc22781870e9e))))) (q (q (q (q (w 0xd5c1a8874102ea 0x8d2037c3bd062e 0x1be05b806f0892 0x2de09681310ddd) (w 0x61e15589270e71 0xe6c28485790789 0x73e3a18749043e 0x1b940b783910845)) (q (w 0x73c26684e7052a 0x9bc138867300e6 0x61c39c896f064a 0x1124346823d0e9e) (w 0x19842b4817508de 0x187c2f0874b0c2e 0xef411a893d08fa 0x1d0421982ab062e))) (q (q (w 0x1be03787370e8e 0xed43548053016d 0xd443a2874700de 0x8d418b8175077a) (w 0x1be24d835480a7 0x10320b7c3bf0f25 0x1bc17b82f3158e 0x195445c877c80df)) (q (w 0x61e30887c282eb 0x8c10d80890db9 0x1ae24f849b00d6 0x6a4292827b0c85) (w 0x76607b83e4839f 0x14bc29581870e89 0x69c24d8216830f 0x126c0c34217893e)))) (q (q (q (w 0x11043d34187893a 0x87e56c85310437 0x85c0c381cf0c22 0x12840d1849b0352) (w 0x87a10bc49d034e 0x6a40d184a10936 0x73a10fc187034e 0x126c0c3821f0c22)) (q (w 0x90402441cf893a 0x85c3e281cf0046 0x1e14248875d0e32 0x69c0d481a3145a) (w 0x7720e7c7c90f6a 0x85e07982f90892 0x1c6440785650b59 0x1274250854905c6))) (q (q (w 0x69c0d481a3145a 0x16b43e8421f8f92 0x10cc4de86191106 0x1ac3e28241043e) (w 0x73c3da879707b6 0x6a40d18a2d04d2 0x86a035c7c9034e 0x1ac01141a38a6a)) (q (w 0x11b40d1874480d7 0x128424d806b030e 0x2c44383406b839e 0x68e0c182bc830f) (w 0x5d60ba86550ea1 0x1df20d3c01d0bdd 0x1ddc3bc87510752 0x10820d4c6af0ede)))))) (q (q (q (q (q (w 0x293a0e7c47d10a6 0xd6210dc06b135a 0x1ac221421f80d6 0x9be03588908483) (w 0x3a008c06b0021 0x1ac005400f80d6 0x9ee03589ac8017 0x26d215ec06b132d)) (q (w 0x1ac0e5431780d6 0xcd603589ce8397 0x2a921aac06b1519 0x1ac556435780d6) (w 0xef603588bc86b3 0x189a1dfc06b094d 0x1ac30443c380d6 0xf9603584ec8793))) (q (q (w 0x14421fac06b0a1d 0x1ac065440d80d6 0xb9e03582e68197 0x2132208c06b09f1) (w 0x1ac254441380d6 0x8e603582388843 0x171a211c06b147d 0x1ac0c0443b80d6)) (q (w 0x91603582448303 0x15c201ac06b0069 0x1ac319444380d6 0x1ae03583fa889f) (w 0x1321fdc5350099 0x188419f4455849a 0xd640b4446d8da2 0x1e0a1acc1a505e6)))) (q (q (q (w 0x1dfa23ac6d302e2 0x11d43b444918fce 0x1b4c5b5877e88eb 0x1c843b4878b08ea) (w 0xa442c0806a88eb 0x18d430284908937 0x1e3c24d878911d2 0xb0c1a383450686)) (q (w 0x14d43c0852f0f16 0x1e0c23a85330f0e 0x1246474878e88eb 0x1f9c30088af068e) (w 0x12761a183450f06 0x87c24fc2cb0a4d 0xe842ea81c7130a 0x24c426882310736))) (q (q (w 0x12743c482910982 0x1e0429887870efe 0x12763c584750e76 0x24c42ea83a10461) (w 0xe044a082910982 0x128623a873b049a 0x1b4c3a988a90d61 0x175406b853d0a72)) (q (w 0xb4c126878313b2 0x1402253c4750e76 0xddc219869302fe 0x1da41a283430836) (w 0x5fe3c5849d0f06 0x129c248c4910f11 0x181c402849d068e 0x1e0c3f38601115e))))) (q (q (q (q (w 0x5fc1a1878b068a 0x5fc250849082ff 0x1804457849d068e 0x1e2c1a287830fce) (w 0x5020bfc77f0686 0x14ac3c341418646 0x9bc22e432382fe 0x9a43c544918736)) (q (w 0xf3c044860703a2 0x1b4c0b883450686 0x11d439d87830ed2 0xd0c32441d18efe) (w 0x1da43698171068a 0x74406b877f0f06 0x1354569850283a3 0x180443388af0c82))) (q (q (w 0x1e2c3bf87e707b6 0x1e0c1a383450686 0xa5430884bd0386 0x11d439d817f099a) (w 0xd1e19181d10e42 0x1dfc24ec7e70f15 0x1e0c1a283430c0e 0xd141a1849c8943)) (q (w 0x76c1ed85028687 0xc841a082a30f16 0x26c12e8413067e 0x21bc40482590ea6) (w 0x5c41a486f900f2 0x1e2425187690da6 0x190425085e1068e 0xc8c0e1834310ce)))) (q (q (q (w 0x1cec3c181d10e42 0x2a1a04dc17f08ea 0xbdc1a081cb04ba 0x21444f182e30562) (w 0x5c404d815d01ae 0x70c3c187690da6 0x74439084750e76 0x17841a387890646)) (q (w 0x26e3bf84a1100a 0x5fe1ac81bb0785 0x2a720e8c4711181 0x412158c09b01b2) (w 0x2bc010837300a2 0x21a4241810311de 0x8604d83db0112 0x1e42028c1bb0015))) (q (q (w 0x2952082c695078e 0x1fcc0ad432384e6 0xfe407a83348687 0xe6c10f4345841a) (w 0x71c2c683ef0792 0x4e21a3c9af1282 0xe2209cc45f1372 0x1e437f85fb13ca)) (q (w 0x1de0c280768693 0x15d451e897b05cd 0xfcc06641858422 0xdce4728158819b) (w 0xf1e10f824513e1 0xfce1b4824d0861 0x9141e382b70859 0xefc0f681e8848b)))))))) (q (q (q (q (q (q (w 0xfcc12283b9090e 0x112434e41ed8522 0x1461ac8050848b 0xade30384c308f9) (w 0x6521afc09b06bd 0x13401381e909c6 0xf1e298852b0a66 0x216a23acad10b65)) (q (w 0x3a224ec0ed0892 0x12861f9802f06d2 0x1364148806113d9 0x163c2a94061842a) (w 0x1b8c0bd872f02b6 0xecc0ff44a78fc2 0x1c44253814312aa 0x1644330858b0e5e))) (q (q (w 0x1b043f088e703ae 0x56c3f585d70c16 0x182c25382270dc6 0x1b8c0ad87eb0bae) (w 0x1b8c0b287ba8287 0x142414641ff8d82 0x11419489790a3a 0xe6c09c84630fc2)) (q (w 0x34216843304f6 0x2fc05c87c70e22 0x59409a87630182 0x1b8c09686c10f76) (w 0x14b403d40458136 0x11602287ad13f2 0x25bc18381d703e5 0x17842b4843f067e)))) (q (q (q (w 0x251423c41f38136 0x7940f9861f0653 0x1c4405480db0ef2 0x4d43b1811d0f8e) (w 0x1b8c09686c102ca 0x1fac30a83288153 0x10b421980a902b2 0x30405c811d0fb6)) (q (w 0x1b8c09686c102ca 0xd2a022c7bb008a 0x1d2a054c77903ca 0x18f443f41658a5e) (w 0x225c18385d10ace 0x1d8c371811d00f6 0x5ec09a81e50d82 0x796011812d0ef2))) (q (q (w 0x1eb402282450859 0x79406080b90a5a 0x2411e88c4808b 0x1e720f2c0bf0172) (w 0x1e41d8868116aa 0x10fc2eb87eb10fe 0xb8c15d81e10846 0x7ce3bc82dd05c2)) (q (w 0xa340f981e50045 0x2e408e84c10916 0x1d8c37180c1017e 0x1de40bd86c1026a) (w 0x28043ea852b025a 0x1eb4224856e8183 0x1d2c054869d0a6a 0x474022885102ca))))) (q (q (q (q (w 0x1b8c09a80bf0172 0xe8a022c12d0182 0x237423080a98522 0x11400682d10982) (w 0xfe42aa8334817f 0x2fc29680c18f5a 0x2fe022800d0e96 0x1ac17f88dd0151)) (q (w 0x14d429787ad05a2 0x11400680bf0586 0x280450383e48153 0xd8205fc04513f2) (w 0x15a419f833d03ae 0x3043a541658bc2 0x2fa060c52f0a5a 0x3406040a98152))) (q (q (w 0x862060c0bf008a 0x14143d6417b82fa 0xa440bd874b0a6a 0x30414982d103f6) (w 0x2fc022800d0012 0xdec3bc400d8152 0x1b040ff8284808b 0x1eec2e4865c8153)) (q (w 0x2a605486e2817f 0xef2060ca0f0285 0x20e40a0417b81da 0x26c44d41419152) (w 0x79604d855e83af 0x3920f9c09b0ac1 0x26c27940e58136 0x86604d85ec83ff)))) (q (q (q (w 0x1562122c09b0e05 0x26c24c42858136 0xca604d846a8577 0x17aa1d1c09b12a1) (w 0x26c58d43b38136 0x12604d8048877b 0x4021f2c09b0a15 0x26c01f41018136)) (q (w 0x7e04d801e807f 0x10da213c09b084d 0x26c05544378136 0x89604d82248157) (w 0x1cca21fc09b0d4d 0x26c090446b8136 0x26e04d83ac8243 0x56a1d6c1330a25))) (q (q (w 0x12662eb811d0fd6 0xefa253c00d0c45 0x3c410d44a9960e 0x9341df88dd01ee) (w 0x4fc23c421b801a 0x1fac2c186150212 0x3741a582230b26 0xb82084c17105d2)) (q (w 0x1a7209fc29701ee 0x4cc360810906ee 0x1eec3bc821b023a 0x4fc3a5841b0866) (w 0x426371824d1176 0x8c4bd844306c9 0x1a04215835b0c92 0xdec07c89370482)))))) (q (q (q (q (w 0x118c289879d0dc6 0x237406b84870722 0x12a4311846108ba 0x1de43dd8109160e) (w 0x69a084c00d049a 0x5ac069413f8586 0x11e0bc804681a7 0x5ae33a89a10cd9)) (q (w 0x1aac3a7822f0e81 0x28220bcc7490e6e 0x1320d3c74700d6 0x93422e421b8a62) (w 0x8be14d806a8447 0x250214dc2bf0dcd 0x105215fc48b053e 0x70415f82df049a))) (q (q (w 0xfcc2e042bf83a6 0xbc44f42bf857e 0xa600382bf0052 0xb417b8a3b0395) (w 0x7044e4825505be 0x12842e080f703a6 0xf22014c0070052 0x4741a142bf8262)) (q (w 0xa5c171860f1606 0x1d9c01280890efa 0x144c125859c85c3 0x35c0d6852303de) (w 0xb842448481088e 0x8c3b380250112 0x95c1c4802485c3 0x1fac373815b00f2)))) (q (q (w 0x8cc08e833d0bae 0x82c2528513063a 0xc0417042578efa 0x111c08b82dc85c3) (w 0x2a8441e437b852e 0x111c16e84f10496 0x1ec2125c2e1052e 0x35c06f83390572)) (q (w 0x144c18e811d097e 0x1a841018257062a 0xbcc17c82f70e32 0x1df414b824b05c6) (w 0x92e14d86e705c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31738066279019207557824551),(2,1277980),(5,98967590600839),(6,1204336),(7,98967590600843),(8,98967590600851),(9,579400069269878802641844559904),(10,12148154512),(11,279803768576604373966018437152),(13,411078048925822023393198867443441444667426),(14,15435522103),(15,1022662088029581465168818470943),(16,153825078034754829045910159355506726273055),(17,1425454),(18,102816619053134),(19,118209714733110),(20,7932937717442126250098),(21,842273745229897842),(25,842273745968218226),(26,1040453024387145842),(27,990907379225952402),(31,15052993577442018426905),(34,917537),(35,1062186709440144928164131512334),(36,2535581007247792759326507889188896),(38,1753174),(40,102816619528327),(41,119309226369078),(42,102816619585687),(43,126458267345010),(45,127005874454574),(48,1058472918575571058),(50,765690009562390577),(51,968374535333167168),(53,1017931725769457778),(54,1035946675981140177),(55,1040449174083395756),(59,515044717315587318310809714824),(61,1058472916428152946),(63,23878683284360327426474001),(71,1058472918306521134),(72,940943844543340039500693594210),(73,837768498281513018),(75,106696226800973937059004448),(76,73753035258635561605455986),(77,560806112226162714636802317919660936527897),(80,7464206541237453734074509424951330),(82,534852967607865303783185719431),(84,5755947162527412404246),(85,2292159902540046377447467346436130),(86,708186330525489717430808944659),(88,8117535768617138929778),(89,1040432681274703918),(90,1022603762376443580140264611857),(91,819741454247182390),(94,128655411044499),(95,12987471681782182281295),(96,460560846853674537453625802766),(97,950359589014364275),(98,64987511238522682488291475),(99,11806749441829015871520),(101,4482848325663525781442146834940040),(102,64987621918987124745617555),(104,7859033637662647066764),(105,29319661219454987001913369),(106,121508719665298),(112,117659959230487),(114,1012721393541430119660534218762),(116,1058472919313989746),(125,950343094393421938),(126,63472184558449734371762190),(127,9002857884217955819673),(128,8782530966035846037480816169443342),(129,34155733468823776454246414),(130,86446091993499562355712026),(131,15436791932),(132,118210050277488),(133,96722588789153246367678496),(134,118207097659506),(136,100617260572822),(137,64986551913254707258335368),(138,128657223237738),(139,6936818045460558168178),(143,12322785372643577421855),(144,16617317561419300461217300369379508230),(156,990902981179441290),(157,71031291772857637833588850),(158,14508844018487257410486286),(159,15436562487),(160,29318849468124207614500886),(161,386271146091111965913837158414),(162,8523229028602338467990),(164,29319661219454985995280398),(165,69823804974938738677637293),(176,10470228001),(177,851283145722814619),(178,71946777714161043026866710741162213408),(179,581900130225930512271197724686),(180,102816686727334),(181,3772914467097409416087126382215184),(182,8523238035801190350995),(183,117657945448526),(185,85767141990461),(186,12483526717),(187,4612122915974116999197),(188,579412160151487515409336680479),(189,8154429269961918849171),(190,102816619552880),(191,842273747176349831),(192,968390481808908423),(194,1058448728514576526),(195,80273610948641),(198,117657945956491),(199,129208052834443),(200,6899911046515867697290),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,14905419600110310195234),(205,95117554827398),(206,99515601338502),(209,66496713050082214595928203),(211,126459005321398),(212,8633913981794037268512),(213,194621209362531),(215,1058442131310518411),(216,1035927976296177703),(217,10847144912192706764806),(219,792729753027223687),(221,102816619503751),(223,1040455772226789511),(228,127001244287006),(229,98968060395688),(230,6775032974612055878588697816588302),(231,240186967199498103152342990870),(232,1053958875131773084),(233,968374537145409671),(235,264949393471234821048244518918),(236,7932937721842857205875),(237,31738066224965565326655522),(238,70125667499463421895819379),(241,66497783078335928956305556),(242,1823976541990764550),(244,124259243802738),(245,819734300642762767),(246,1058472920454709362),(249,1841990940500246534),(250,124829707924541934716543018),(253,124258908258418),(254,127008761045161),(255,1787984033285242952),(256,10588940058399664103456),(258,96718677764131256539545629),(262,1035946124077547667),(267,1044953323332116595),(268,1824012830304206920),(269,1753191),(270,792729752825872427),(271,14228750536),(273,120960708722802),(274,3166841946426044148029137236295895989476368410),(276,1099007516863078514),(278,1035946121862733938),(279,1017931725500735602),(280,1058470170803470504),(282,1753203),(283,1062978720179241074),(284,70729023460508926341406892),(287,1059696320886729280101571313679),(288,119311441690777),(289,11142342363015744405542),(290,1747451636638908488),(293,102816619135090),(294,14430134386),(298,100617462112370),(307,111225344855148633803726895),(309,102816485367922),(311,118211661627592),(317,14564384972),(318,96218878451851),(319,8634040081488521805939),(320,16443154546),(322,1769933346462318598),(323,55011437891655852034883615),(324,15637995687),(325,134155586912370),(326,134154512908402),(328,129208120270962),(329,842271545871089778),(330,15705333875),(331,102816619585650),(332,134705409581170),(333,1015841),(334,128657626144882),(335,124808731189362),(336,134705409843314),(338,11584825526706659303450),(341,12214255649),(342,1661872248266997774),(343,115461271756914),(344,15089589791725851959306),(346,103916332548273),(347,1069686582993754852333218693134),(349,4317051569790144544820),(350,14832697501),(351,111064097464459),(355,128105655492774),(356,96718677547955176427749399),(357,14295916658),(358,968375087236817043),(359,1040455772025577647),(360,14161174642),(361,126458267099283),(364,828762947891413043),(370,824258249557745814),(371,810744151738220686),(375,16443416690),(378,65288746528717261354746001),(381,14362239040),(383,118211057238130),(389,15436898419),(390,8670757939147554734219),(391,56826413324833400894414988),(393,124259109388402),(395,14564294809),(399,1245217),(401,6457139642003507781767),(404,30226687684108831536250908),(410,1040449725516693654),(412,842273746773524594),(413,129206173704365),(417,19647110820264355939172366),(418,968374536876802195),(419,71032915266496053562785927),(420,80273610948623),(421,2398346975798534291481),(422,11585037196439035723823),(423,279803768244540444497489870862),(426,842273747646120104),(427,6899906535768945041562),(428,102816619602055),(430,69520134538887693346340978),(431,2028456387322359838346022978994186),(432,52174511276858908223245567086349860904),(434,968370688653090930),(438,8377382952218088548518203918508046),(441,18136064199188913963876374),(442,8597223188624259342489),(443,118207768748146),(445,846779546632380530),(447,1878069771875614780),(448,115461003321458),(450,118211527385202),(451,12987485171139580911648),(453,128107534303346),(454,127007083249801),(457,34155991687204313848209440),(459,896368328807712184896575864842),(460,1486246156249423882),(465,15089702383366206349318),(468,309519165923789306921090285597),(469,13577312604387052888081),(470,842273747042017394),(471,1040432681274704047),(472,1058442131310518414),(473,14942425704640249831496),(476,129207784546474),(477,1878069771875745852),(478,15053106169082507141192),(479,118207835979890),(481,98967590625448),(483,124254076059751),(484,111064097464474),(487,12322780866295170981919),(495,118761685827698),(498,17530678889124769464139782),(500,1712272),(501,12987016787981905813536),(504,94909679841763734868951099),(506,6936818041063652671602),(507,120956816351346),(509,1753143),(510,124259243827314),(511,309519165923789306371334471709),(513,6863013045421294633075),(514,15704367200),(516,6863017558368448749683),(517,1445724207648178236),(518,8523368657785053610098),(519,124257364779122),(520,842273747042107549),(521,98967926169768),(522,8338896710697739272306),(523,1044962120432017583),(525,118761685311602),(528,6899906535768945041547),(529,98967590600871),(530,1179729),(531,15052993577442018517068),(539,15053052125886106181711),(541,977393279460065414),(542,279805884528870633537433624608),(543,1010265462141132823407404638240),(544,134155586953330),(545,810745251450986635),(549,61057616682885269330567226),(551,64987289796530653948436616),(554,14160904278),(565,47688082829932397421023843468236267546),(566,1441231049622552606),(570,6863017558367844589683),(571,846779546565165170),(576,842274297670320242),(577,279803768576604364068803043350),(578,8338874179505261527154),(579,118208976740466),(581,15705358563),(582,8670938091379456270450),(583,11806479192865622130720),(584,8670960624772635492506),(585,64986515114354246910296094),(588,1445740694684819470),(589,8671010164367127076978),(590,14429659283),(591,15168348274),(592,1058472920454586482),(595,9262121072),(597,279807093454649707523289243680),(607,19647258430245742634549270),(608,124257096065138),(612,1058448729051390066),(613,124257364500594),(615,13355924648406880313355),(616,124257096343666),(619,819738705199775883),(622,15436791923),(623,15435980878),(628,7785363769252576936051),(634,15906717868),(635,15906472108),(638,111234162421339913628229664),(642,1053960520640577650),(646,120960709116018),(649,842273747041992818),(650,6936818044912748806259),(651,1058473471284396146),(652,846779546565034098),(653,6899902032168378056819),(657,14206428078128464511811598),(660,1058466873208397938),(667,1837531326975754294),(668,1058464120469282930),(670,1058448729051324530),(677,819738702581866553),(682,968374535333167216),(683,14362239088),(685,96768164479022),(686,128655411232915),(689,15089887040847405711394),(691,3514655),(692,3547451),(693,118477903405421912725274630),(694,65289410557456870878118033),(695,118761685434482),(697,1950152650922614810),(699,55915217450096557952253966),(701,842268248410013742),(702,85767141957691),(703,62870046285209169762017416),(704,1058472918575865970),(705,3449113),(706,747675611052908593),(708,3318043),(709,3416349),(710,127008157278374),(716,1950141653927059470),(721,12214599767),(723,3186983),(725,3350823),(726,111225787599529898595065903),(727,9866182799),(728,127006881996969),(729,6863017558368784269427),(732,3481903),(734,34155991687194967395319822),(736,15436529788),(737,990895282450432033),(741,3383611),(742,3416379),(745,3121467),(752,3547457),(754,100059182391311),(755,10551893420373096783894),(756,1044962122311319752),(759,126456320933946),(761,37782473903561930608689177),(762,86441406191725022686732313),(763,3187019),(765,80273610948638),(769,3481935),(773,1441237650182111264),(774,824254950418817166),(776,1044962122311065775),(777,1035908187906162790),(781,123616834470152191827386402),(782,5234892847),(784,9664077854),(785,80273610948720),(789,1179681),(796,127008761372873),(797,11806618804453869215776),(798,7516577807),(802,120960708993171),(804,23879015370789649801011222),(806,127005875183751),(808,129758144053387),(809,1418702609883955260),(811,13577857542692421771312),(812,37782916774043986778521632),(813,34156139261156903793066016),(816,3416445),(818,6510223424),(819,828762946549137542),(821,3383659),(824,13577366650333038387277),(828,15704342561),(833,837722862441324602),(837,10551929453568162258958),(843,15435980896),(869,96768768655499),(887,819735405792378934),(889,837749804301860922),(891,80273610948672),(895,80273610948686),(896,34156139369260889183739936),(899,80273610948704),(902,123617277192009961460531234),(903,842273747645841542),(905,309519165813032273038830600224),(914,1360149213027319846),(916,13577312604387119996975),(917,34156139369260888915304480),(919,85769423691837),(922,116009685147786),(931,15436529779),(977,102814740168782),(978,824242854582894622),(1010,9664077871),(1013,3383583),(1016,19647258394225192691089440),(1018,128651249950798),(1019,3383599),(1020,12986944725439260139551),(1022,14362787964),(1023,1059731987518848873676346228762),(1026,3547423),(1030,309519165923712734181814820878),(1031,11806425149669892284448),(1034,11142315338119512449038),(1035,98967590600816),(1036,1044962120431952007),(1038,129208119345182),(1040,19647258443765338347929626),(1042,19647258394216945615552526),(1043,15436529728),(1044,15435980864),(1045,1277985),(1047,3514721),(1050,309519165923766780676683456544),(1052,2580767),(1053,86322065752122),(1057,34154552733070276633559054),(1059,14362787904),(1060,14362787870),(1061,3547439),(1064,1040432131183337622),(1074,19647258394225192422604814),(1075,3383631),(1077,1589814654229069838),(1079,1040432130981970062),(1082,68613440138143526198296711),(1083,19647110820264355939139598),(1086,14508844000472858901004302),(1087,10551803340134145040398),(1089,3481969),(1095,37783211921949166198521888),(1099,1053944574902657067),(1102,19647258394225192691040270),(1103,8633913992245169733770),(1104,102258474082319),(1106,129207784136843),(1107,128658296430698),(1109,96218408665131),(1111,3416427),(1112,109412398870107956040917039),(1113,14020088508102268911676),(1115,13577366650333239574576),(1117,118211594215559),(1120,128657626120396),(1127,29319845722916825407553568),(1129,3023201),(1131,129207784399023),(1134,14094540954),(1137,124807925784691),(1139,11806479192865420607517),(1140,13356005721448725102666),(1143,29319698112917294823981070),(1144,10551803340134145040406),(1148,129207784300683),(1151,29319698112917294823981078),(1155,62870636558501530330816648),(1158,1058448728716075162),(1167,118761685926023),(1169,126456052252696),(1171,11806479192865622065184),(1172,10551929453568162258970),(1175,85768417288270),(1176,127008761110697),(1180,29319698112943135964528654),(1181,115462278439051),(1182,100062068351030),(1183,96718234826095207838384153),(1184,1040449725516931207),(1185,309519165923712737481087778833),(1186,85769423954013),(1187,129207784677578),(1190,792729753094414482),(1193,11806479192865420779552),(1194,114859759342597481028821024),(1195,117269494144196338226946082),(1197,13577366650333239771216),(1199,15704367182),(1204,14020088509751939129436),(1206,972895730301067417),(1207,11806208973589042167833),(1211,122105197422654854925770786),(1213,102816485294234),(1215,129207381745803),(1216,1711496507435892796),(1219,1040450275608019079),(1221,29319845686869884500394006),(1223,115462278144147),(1225,127558852821063),(1230,8486470663287348846742),(1232,37782916796570231252451357),(1233,1022435325195247754),(1235,1040428282691068039),(1237,127008023060630),(1239,1040450275608289415),(1240,46849454574777929994330134),(1241,1058449279075868826),(1244,14765605011),(1246,12987016787981637378080),(1250,846779546028318867),(1253,8006855301971831169081),(1257,103915862761628),(1258,98416425255046),(1260,1035946125889290374),(1265,1040432681274695830),(1266,788210208669253766),(1267,15906611372),(1270,1058470169796755610),(1271,127008760782983),(1276,15436791920),(1282,15436791838),(1283,15435980912),(1284,15436791990),(1285,102265051004955),(1286,15436529742),(1287,102265051283483),(1288,12987070831177165439005),(1290,12322934001327489499150),(1293,4295352335),(1297,309519165923789313519502458912),(1298,85221816000646),(1301,842269899086971035),(1304,1040455773099180166),(1313,6510223390),(1315,128656954572938),(1318,128651249950750),(1321,788210208870621214),(1324,128105386918038),(1325,120959836332171),(1326,129207381500043),(1332,15435489310),(1334,15435980830),(1335,120960373448861),(1336,13355929156955920621615),(1338,14362239006),(1342,1053967119656853683),(1343,129202415288454),(1345,1053967120931905690),(1346,792729752825946256),(1349,124806650757288),(1355,500184299868763656465291255862),(1357,309519165923789306371401580573),(1359,120959836577949),(1360,102816284008587),(1361,129206710657163),(1368,85222285762590),(1369,1044962121572728967),(1374,11585118260681968443421),(1375,968376736571383955),(1377,1040432681274720431),(1391,279803768724178316658479456278),(1393,118761685704851),(1396,6442835983),(1397,15827815375332908326944),(1399,11806425149670160719904),(1403,197919140020263),(1404,23878056036510077672480790),(1410,85768417288256),(1412,13614206068893428342816),(1415,56825306493165181198278796),(1417,126450683093025),(1426,128657626120331),(1427,120960037904523),(1428,11585393033590585540658),(1430,4746628604347835298664172181831822),(1433,1414215499172503602),(1434,954879131560116373),(1435,460568704576237018929451892768),(1436,118761685377159),(1439,279803768724178321057532600345),(1441,15436529760),(1443,1044962121572802695),(1445,1040455773166362759),(1447,86441110935733452277014553),(1448,842269349062525062),(1451,71032767692543465094471831),(1456,4685689757393953241241532473016346),(1458,96768432914478),(1459,10551893412126692392977),(1461,34155069282441135797829663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561585 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf418282e305b1 0x16443f585cd0bae 0xe54267425782b6 0xc0c02783048573) (w 0x1d440b886ce809f 0xbf418b811a82e3 0x33c17882c08237 0xb861ed80fc8583)) (q (w 0x1942178c4e70e01 0x278c01142fd8426 0xaa41bc81da8607 0x185419f8341137a) (w 0x5144f141db8bae 0x20941138552828b 0x175c4aa870d0332 0x5742c886610fd6))) (q (q (w 0x89e06c81e48333 0x15aa18bc4170045 0xda425d4389850a 0x9cc3154395838e) (w 0x111e29782aa87e7 0xf22244c363043d 0xe7c19d44a5873a 0x12a6224831e873f)) (q (w 0x1d62259cb130f6d 0xe418f417182e2 0x79c20944b58c56 0xaaa261c25904b6) (w 0x12cc18f853305f2 0x12d40788119130e 0xc7c224815f063e 0xfe4096845a81e3)))) (q (q (q (w 0x46452d81868233 0x26aa08cc82b01e2 0x14bc25982ab01e6 0xaf409882ff0a56) (w 0x20ac18f80f1030e 0x9042b644b58232 0x12d407680c9057a 0x20ac18f811908de)) (q (w 0x33c15a41198c56 0x54e03481a302a6 0xdf40a984510855 0x87c01e809f013a) (w 0x1741ce80d10482 0x20ac18f815f00d2 0xf4227409d8c56 0x78a04fc46f057a))) (q (q (w 0x31404f81510566 0x2740c380c907f2 0x20ac18f80f102be 0x4b40c3409d8c56) (w 0x20ac08c809d0262 0x944011409d81e2 0x7741448402813f 0x316079896d05f2)) (q (w 0x34617c837503b9 0x1742bf411981e6 0xaf40c3803d070a 0x88c17f88dd02f6) (w 0x3c40af8133049a 0x274315882b063e 0x33c198814c807b 0x4bc1048318819f))))) (q (q (q (q (w 0x1c4199830f030e 0xc7c04e80f102be 0xf2096c62b1056 0x3cc17a403d888e) (w 0x18ac096800f007a 0x33c254815f063e 0x27418f882b025e 0x79c065400f82be)) (q (w 0x53c008803b0226 0x4ac07680c9019e 0x3c40af800f030e 0x18ac415831f013a) (w 0xa3c066400f825a 0x15b401d821f0022 0x113c09580ed0192 0x1a403981870482))) (q (q (w 0x20ac315812d001e 0x274078815f063e 0x4611780f8801f 0x8a01dc4631649) (w 0x16c4011403d8406 0x326190833e813b 0x18544b78563087d 0x1fac12f82630bae)) (q (w 0x37c04485f5104a 0x61401140cb864a 0x33e2c08022819b 0x1d8c38887c70195) (w 0x922065c0df0906 0x28c206fc18b0312 0x130c4f1400b8016 0x44e17c83ae81e3)))) (q (q (q (w 0x1aac3a483ff0e95 0xada095c73d0e6e 0x1f43f588050c2a 0x12ca096c3dd16ce) (w 0x4b4339412f8a62 0x107c49c412d8a6a 0x7ac096814d883a 0x8a096c5350e7a)) (q (w 0x514078414f96c2 0x16bc20140f18386 0x3c45ab886e828b 0xf6c0ed850282a3) (w 0x70c0a280f082a7 0xf4c233847a828b 0x5ee01f843e82bf 0x6160af82eb0ac6))) (q (q (w 0xbac0d9897710c9 0x48421f41a385da 0x123c2ef882f02be 0xa140f285a90346) (w 0x68e19280db0562 0xfe415e8a5d0ddd 0x10bc4c3842d06c6 0x78e24883c883b7)) (q (w 0x177c1a041e5857a 0x1f41388343008e 0x54e3208152808f 0x28520f3c1a50619) (w 0x59c08083910c0e 0x1bc43ad88a104d2 0x3240a9416787b6 0x22941c540c98bae)))))) (q (q (q (q (q (w 0x7a416b89d50a2e 0x54e14881ed0942 0x4c422e84a504dd 0x82621484e88407) (w 0x175c30a8185091d 0x21bc031889e8483 0x11ac06b88f084a3 0xc94091846916c2)) (q (w 0x70c23a866684df 0x109c10c8198850b 0x66620e843508e6 0x70c4378487113d) (w 0x3f403c88a10046 0x11aa10cc755049a 0x283c01b887f08c6 0x1c443e3800d0d82))) (q (q (w 0xa2604480fd07b6 0x1e740fb82691041 0xa243cd8a0b0afa 0x6540cb81e8851f) (w 0x62412187108567 0xad622a80fc8487 0x89a17ac40b0679 0x954261422781b6)) (q (w 0x3dc0e081d305be 0xb9612a82e4861f 0xc860fd8b250329 0x64a187c10d061d) (w 0x118c294437591f2 0xdf64de83eb0866 0x8a1c2c5670ffd 0xeec2c8438b811a)))) (q (q (q (w 0x3dc1d086f2873b 0xeee1df82ff05a6 0x72a1e4c46b02b5 0xb7416f8255036a) (w 0x212c06f810087a7 0x1e42bb85b287bb 0x2a140a8825d002a 0x70c0a2861101ae)) (q (w 0x51414a8610828b 0xb6616c8304828b 0x94c17982070785 0x256c12e8761075e) (w 0x70c25e84c70a06 0xffe3418754840f 0x8b2166c2f30599 0x20140e6422d81ea))) (q (q (w 0x73630a88670c3e 0x8e6221827d0471 0x9f61d8860d05cd 0x2aca205c39b04f5) (w 0xcec186441f838e 0x1bcc2d883a10d96 0xfe40e181d90412 0x10cc4d7844a8677)) (q (w 0xf2c3fc847b0722 0x9a408086070c3e 0x1d6c170833b0046 0xdd219dc7630de2) (w 0x3c40a8886f01ea 0x1e4450802303b2 0xffc3aa87670676 0x81c1ad82ac81eb))))) (q (q (q (q (w 0x192a103c611059e 0x40613485ad0202 0x1bc43ad82070046 0xbc4231845a855b) (w 0x227c25e820900be 0x1844167886f04a2 0x1e445080230386 0x1d8414a8767055a)) (q (w 0xffc3b1875501ea 0x54c10c40f5846a 0x8c0a580928433 0xa44498816709a2) (w 0xc420b40938eaa 0x21442a182f901f6 0x81c170829f1586 0x2a0c14082c081f7))) (q (q (w 0x8e418e81751462 0x196c003818d00be 0x9442c2889f0cea 0x1e403e80f110de) (w 0x139c3aa81c301f6 0x86404987610ece 0x40202fc76307fe 0x1d9c02f80231142)) (q (w 0x3d410c80930ec2 0x1d6c378876307fe 0x24e1e486c080bf 0xaf406040f5941e) (w 0x25140a140c188c6 0x151c16c40fb941e 0x26bc0ad85910b9a 0x78c2538555023a)))) (q (q (q (w 0x133406080fb0406 0x3063f08325098a 0x1e404481510045 0x117a060c4af0182) (w 0xe844528101928e 0x3041ca8a7f0287 0x5d404b40c1801a 0x25e23182bd07d6)) (q (w 0x150c14281e70b65 0x192a0b3c4c703b2 0x1c4c28187cf07ba 0x59a0bac08904d2) (w 0xf6c0ba80230386 0x542060c4bd0182 0x76430886230116 0x1fac28e809a83cf))) (q (q (w 0x35c16a85e70a92 0x11141b189ab0972 0x26e2668463057a 0x22434e80fb14ba) (w 0x188c0f38023042e 0xf5c00687c70fc2 0x107c266842507b6 0x79e0f38144840f)) (q (w 0x297415f836f0135 0x85c044869d01f6 0x188c1d081e70046 0x133400687c70fc2) (w 0x1e407e409b883e 0x105c0a8820901f7 0x9120f3c1c30c22 0xe9c1cc84010bee))))))) (q (q (q (q (q (q (w 0xf2c3fc847b06e2 0x181c30f8043023e 0x12541fc83dd14fe 0x224134817505c2) (w 0x81c04d81e70046 0x133402f80c1083e 0x116c03c82508137 0x97409882bd104a)) (q (w 0x9bc36580d70d82 0x1f843118403064a 0x131400687110f8e 0x166421640c18386) (w 0x40c1e684330c0e 0x944596410387b6 0x25c081807910de 0xb3c1ad82090182))) (q (q (w 0x131414a81c303b2 0x118c15e80f48183 0x24a07ac7c70e22 0x1f1c3888a0f128a) (w 0x15540e384028127 0x12ea081c00d094e 0x3640d141e78412 0x24c101810281b3)) (q (w 0x8c04484c501ea 0x68e02f809b0182 0x8c0d183db02e9 0x26c02f84bd0182) (w 0x179c3f582408183 0x227406c826304be 0x40c34e83250086 0x1c443e388970fc2)))) (q (q (q (w 0x36604484a30586 0xf743038993023d 0xf6c1348175092a 0x8c10b808901b2) (w 0x26c06082950c22 0x26e204dc23500be 0x2ca2060cae30816 0xaf406cc5510a12)) (q (w 0x78c505410388c6 0xf8c21e41a3823a 0x4842a88023077a 0xa0c07881f30712) (w 0x12c06b80190a12 0xc1c0ac830500f2 0x19c408181a302b6 0x1e5416184bd098a))) (q (q (w 0x172c3f584190dfa 0x220c2ec86610bae 0x1e84192810b0bba 0x12e416a85488033) (w 0x11141b189ab0a3a 0x1e8423181030aa2 0x297449780d88097 0x107c02580c114fe)) (q (w 0x17642e586610032 0x1e84192810b0bae 0x148405540198f3a 0x153c4ad865708ca) (w 0x198444184bd1302 0x8c2ec85dd0c22 0xc9402484e70216 0x6414a879b0f42))))) (q (q (q (q (w 0x8d437e879d0f2a 0x8a00cc05f0136 0x1c443e387e104de 0xd404b86c1051e) (w 0x1032025c153049a 0x26e1a88353088a 0x22401181c304a1 0x2c9425382e100f2)) (q (w 0x9344a0804b0a1a 0x2962025c09b02a6 0x71c28b80e90062 0x134411883a114fe) (w 0xc614889310982 0x21bc14f842501f5 0x72c209814b04e6 0x150c1d78ac304aa))) (q (q (w 0xb444f409b898e 0x26c20b836b000e 0x3d204dc0310386 0x4c42524097812e) (w 0x29c0518039012a 0x664065869d0306 0x187c15b83d107ae 0x98c12f807302ca)) (q (w 0x1fc44e868104ba 0x1f8444b8093064a 0x8c04487110f8e 0x187c15b4039874a) (w 0x9a40ba849507ba 0x87c01c807387b6 0x8c0448097053a 0xc402682c30136)))) (q (q (q (w 0xe602f80190096 0x974467841d1049 0x1f8425383250d96 0xf6c43583ea80ff) (w 0x2a0c561407f80fe 0x227c115813100de 0x1e4128886f04b2 0x134231847100fe)) (q (w 0xbe40c6406f8386 0xa7c0cb8ac310a2 0xd9c03788c105a2 0xd44308841706b6) (w 0x11e2037c4c506a6 0x187c15b815f0332 0x2274131825f02ca 0x1f1c3f08897064a))) (q (q (w 0x2b7a03fc0890e22 0x22403f83db029a 0x39441c836080ff 0x18dc2eb82b9067a) (w 0x97c0d5816503ea 0xecc44e862504c6 0x1f8444b83bd064a 0x22438887c70fb6)) (q (w 0x224039807f08c6 0xe41b7806f0046 0x13425182c30062 0xe602f80190096) (w 0xa9c0d5804f072d 0x7fc15d86250bf2 0x13f423384650766 0x220c41789810a9e)))))) (q (q (q (q (q (w 0x177c2e5866b0cc2 0x42c2eb85d90bba 0x1e743d083250fea 0xc401c879b0f2a) (w 0x66251805f0032 0x73201cc52b0ebd 0x118c15e83eb088a 0xbac17a404b87b6)) (q (w 0x31430d869b0a42 0x80c1b78445077a 0x17e17b8408809f 0x196c35e8463009d) (w 0xc9427383a91446 0x184c47c88a70fb2 0xb4c01c830b03b2 0xf6c295870b0f82))) (q (q (w 0xe62027c019140e 0x17f41f58127074e 0x187c0ad8815142a 0x1fac3fb8867003e) (w 0x22413480c907ba 0x1f04385804f0046 0x6401c852b140e 0x6426f801909ba)) (q (w 0x110c1c189068073 0x141410f83df00da 0x237407b80f30876 0x15c11683bf0776) (w 0xc82027c24d0702 0x23fc23184330836 0x2672036c24d1316 0x122c03680d7082a)))) (q (q (q (w 0x13c08e806f84fa 0xb8403c807d0cea 0x134126822d0702 0x1d7c3b183ff0a62) (w 0xe8c037867e809f 0xb8403c808700fa 0x1c2c3ea853707b6 0xe0411684190586)) (q (w 0x14e411c406f849a 0x9341c083bf0aaa 0x15540e0825680e7 0x1cc08e8131094e) (w 0x24c3f08425064a 0xe412682e101fa 0x1fe29c834880e7 0x7a424382d704b5))) (q (q (w 0x3dc03f848b0a0a 0x11741df88dd08e2 0x1e41268057045a 0xbf4272816a8127) (w 0xd2403f84250d0a 0x25603c830f04fa 0x50403683db0d81 0x27641e380d70262)) (q (w 0x7a413c811d049a 0x14fc4ce406d8916 0x1104036841b01ee 0x1f404980950916) (w 0x8b41c0806f00e6 0x6401c804f049a 0x194272865a80db 0xb6c39a821305fa))))) (q (q (q (q (w 0xe04179825507a6 0xc12037c27d0762 0x9e428e811d0ca6 0x1ce0fd828b08ba) (w 0xe8c1af8427039d 0x20c043812502ae 0x186c2e682a4812f 0x56425f84270b22)) (q (w 0x2bac3ff409b91fe 0x25c04d80d7083a 0x1194233807307da 0x139c511865b08c6) (w 0xc94037848b0fa6 0x1e403e867f020e 0xf6c3e0870b0292 0x1b402689f90a62))) (q (q (w 0x13e01c8019009e 0x1b645d853f05bd 0x86c12682e10ec5 0xf7a037c0890ebe) (w 0x3dc21d864906b6 0xefc46e839101ae 0xf3a051c24d08c2 0x11bc1ad850d0722)) (q (w 0x129c2aa81810862 0x165430182890262 0xb84051811d02b6 0x224126822d00ae) (w 0xf6c4fc406f80de 0x1bc02680890292 0xe400c804f0046 0x14e43308980809f)))) (q (q (q (w 0x118c0ae86ff0b22 0xefc11180d701ee 0x8a037c11d1416 0x1bfc12e80a786ca) (w 0x175c07b833f15de 0x1bc0ad87eb070a 0x1d543d083250f3a 0x12429c879a80df)) (q (w 0x24c07b80230dfe 0x1e5408e8a0b077e 0x2ae3d0822d0eaa 0x109406b892f1315) (w 0xc3c13e89d900fe 0x1fe03c822d049a 0x118c2a885d30609 0x7ec039851d04f2))) (q (q (w 0x93424587f50882 0x1b414640c58f42 0x35c13c89d9085a 0x159c2e58159060a) (w 0x8c577823f0bae 0x1bc05580c500fe 0xe043ce87a1064a 0x86c3aa824d045a)) (q (w 0x6401c804f0f32 0xa142a28ae28033 0x5140a8808b0e0e 0x7640e18167096e) (w 0x13fc30d84368073 0x12f428f852112b6 0xa5420286110a9e 0x1ecc38280390f72)))))))) (q (q (q (q (q (q (q (w 0x220c2ec86610f26 0x1efc192810b0bba 0xe600c87bb0eb2 0x1adc3dc89ab03c9) (w 0x21fc40a80d7023a 0x2ba413485e702b6 0x1fac3fb80390046 0x1efc192810b0bae)) (q (w 0x643c987590f76 0xe600c8697046a 0xaec19482a71579 0x13e20383d907aa) (w 0x70c4d386cb0e0d 0x1b42d6802280db 0xb4402788b704ba 0x118c28e867d07e2))) (q (q (w 0x220c459854f0756 0x17642ee85cb0cc2 0x1014192810b0bae 0xc43dc87bb0f7e) (w 0x13e3c987b30eb2 0xdc238839f13cd 0x1c1c29c836505fa 0x87201bc24d061e)) (q (w 0x3dc4ea82d70116 0x9b44ce867d02ca 0x19a4171825d04e2 0x118c2a782f50cb2) (w 0x11040f480730a3a 0xb0c01b848b080a 0x8b412687bb0f66 0x1d643df832500ae)))) (q (q (q (w 0x28c24c8aee806f 0xc9401b802315d2 0x1e4c3ac822d0f7e 0x1edc10d87bb009e) (w 0x6600c8039009e 0x32201bc30b034d 0x64a01cc271016a 0x96c10984db131e)) (q (w 0x247c215807911c6 0x13e14a82e1085a 0x65c17e81af09ed 0x15e10f84c5168e) (w 0x138430f81230ae5 0x11bc1e083eb0d56 0xdca036c73d08c6 0x35c017808d1156))) (q (q (w 0xbe08e81db016e 0x4e44d084e505f9 0x1b422f802f0d56 0xfe41f780570736) (w 0x19cc3a78325009e 0x14c3a5893d0072 0x128c39b873d0dda 0x1194001402f852a)) (q (w 0x219427583eb06f2 0x9a425581cd0042 0xc9420c808902ea 0xaf41f38076809f) (w 0x3b422e88dd0082 0xb8421680790172 0x10647c8a7f07f2 0x80c22e83f90ddd))))) (q (q (q (q (w 0x1040bc82bd016e 0xbc31c81fd1696 0xe4339804f0046 0x14c3a7874b127a) (w 0x128c39e87370dda 0xdc11a852f0032 0x118c058402f8032 0x47441d80b91316)) (q (w 0x264177840d11ba 0x106c1ef80d7095a 0xde035824d0ade 0xe646e80dd1361) (w 0x10cc224827b0d1e 0x9c12683ff006e 0x223c16280a8806f 0x26423180350a3a))) (q (q (w 0x35c0cb84ad164a 0x9342b7841b07be 0x1f84192800d0522 0x237408e834a801b) (w 0x112413d869d0083 0x9343f08325001a 0x262c01d8196801b 0x103446e811d0172)) (q (w 0x35c256809905de 0xa44126856f07be 0x9ec01c86a08077 0xa401d84330892) (w 0x106c01d4029849a 0x178416488fe8073 0x26f446e861f023a 0xa401c843304f6)))) (q (q (q (w 0x341ed8b6b0046 0x15a4599400d849a 0x103433482c511ba 0x1474177854f05ea) (w 0x15bc1ef84ad0132 0x1a52014c325049a 0xa4224827b0082 0x343d083250fea)) (q (w 0x9c0358291006e 0x360178019049a 0xed404d80a501c1 0x1164460811d016e) (w 0x974376874308ba 0x17840638548806f 0x26f4395861f097a 0xa8404b809b083a))) (q (q (w 0x1194233803707da 0x139c511865b08c6 0x1d0c14881150256 0x1d3c19282870dda) (w 0x1340a487370e96 0x185a01bc73d127a 0x8a41f5851d06fe 0x1ec22e403b88c6)) (q (w 0x161459b4041890a 0x29fc0e28517097a 0x23e401d804105a2 0x1cdc3a783250e96) (w 0x12f41b785e88077 0x10740f9872b077a 0xfb404b809b01c6 0x118c232846700e6)))))) (q (q (q (q (q (w 0x4542738a230cb6 0xc9437687430076 0x1e439b874b0e9e 0x17940118083010e) (w 0x1cf449e804d0292 0x5940f780648077 0x26f432d861f04da 0xdc08a843309ce)) (q (w 0x52403c803b0522 0xc9449e8743009a 0x1cdc39e874b0e9e 0x64006804d0a6a) (w 0x9c504400d805e 0x10bc1f78488806f 0x3c1fd403b885a 0x18d2027c2ab0083))) (q (q (w 0x6d4011405795d6 0x1b6109802280cb 0x8a037c2110045 0x71401140778382) (w 0x1fe40c802280f7 0x8a041c2530045 0x83c011408784b6 0x2360e180228117)) (q (w 0x8a04bc24f0045 0x9d4011409b8372 0x29613980228147 0x8a054c23d06b9) (w 0x279401140ab90ea 0x2d64a680228163 0x8a05bc1d30045 0x2a5c01140b98d96)))) (q (q (q (w 0x31e4378022818b 0x8a064c6110045 0x271401140cb891a 0x38e249802281b3) (w 0x8a072ca2b0045 0x2d2c01140e987ea 0x3c64d3802281db 0x8a07ac23d0419)) (q (w 0xb9c01140f78322 0x40e4d9802281f7 0x8a083c90d0045 0x8f42ae412182fa) (w 0x49e5508022824b 0x8a095c1630045 0x294c01141399586 0x51618680228283))) (q (q (w 0x8a0a5c1b70045 0x235c011413b8276 0x5460b68022829b 0x8a0a9cb510045) (w 0x126c01141578886 0x596191802282c7 0x8a0b5c23d0689 0xfcc011416d8986)) (q (w 0x44e089802282eb 0x8a0b3c1670045 0xa14011405f80be 0x5f60ec802282f3) (w 0x8a04ac0950045 0xc3c01140938126 0x606007804c8047 0x11ea005ca8b0015))))) (q (q (q (q (w 0xbc3674183844a 0x108a0c6c7510eb2 0x9a427f419183c2 0x68e0b8818c8333) (w 0x1d620d3c4e50141 0xfea0d5c751001a 0xb0c09f852f02c6 0x6be035884682c7)) (q (w 0x6d63dd8b6b0f25 0x7240b181af001a 0x14bc14882c3099a 0x11b20b1c041027e) (w 0x2820d7c6e7064a 0x17ba050c4e7065a 0x5c436782c30356 0x1a4406e88fe8357))) (q (q (w 0x88c2198449023a 0xb0c03580350072 0x211c36886650352 0x58c29782c3027e) (w 0x3c42340398ede 0x1b9a01cc2c30072 0x3401c41b7801a 0x15c47441b9827e)) (q (w 0x11fc01483910866 0x288c231806b0a1a 0x6e40e48a4d0daa 0x14bc0b181b7064a) (w 0x1340d5813f0072 0x1b8a02bc2c30a6a 0xe409f8057001a 0x237408e85f280af)))) (q (q (q (w 0xa4224827b0d32 0x7436c806b049a 0x10143df85a3009a 0x6ac29782c300ae) (w 0x76020803902c6 0x1b420982f302f1 0x23402f80c70ab6 0xe615480a08053)) (q (w 0x1d02009c0130e0d 0x7439c86cd005e 0xbc0478828805f 0xd6c0b383168083) (w 0x175c03c8867079a 0x5f4046810b0052 0xc942958a750dbe 0x1b8c36c86e707b6))) (q (q (w 0xbc0c680190daa 0x3401b40298082 0x7439c86cd0e82 0xb8403e8094801b) (w 0x134116824d0702 0x1dac36887790a62 0x3404787750ede 0x17840d740378052)) (q (w 0xe0430f80a702ae 0x8c126837d0bf6 0x1b543678a05045a 0x6436c881d0dc6) (w 0x8e01b8029001a 0x21fa014c04b14b9 0xa40028b050402 0x1dbc368877914fe))))))) (q (q (q (q (q (q (w 0x48c1a386ae8053 0x26bc21988ef023a 0xbec3ba83f90052 0x199450d80fd0a56) (w 0xbc368876b0ede 0x17ea014c0230346 0x11a406086a314ba 0x20bc20f83eb08c6)) (q (w 0x1c4c36f85df097a 0x1b9c2958a75124e 0x1b8c36c83db04d2 0xbc01480190daa) (w 0xb82014c0230346 0x286c0a4804d049a 0xde3b5876f0cca 0xa401187790da2))) (q (q (w 0x177c417837c8083 0x1b9c50289270097 0x1b8c36c881d04d2 0x10400c86cf0daa) (w 0x8e0118029001a 0xe72014c05b1051 0x158c0ae8521064e 0x7340af40418562)) (q (w 0x1caa02bc433007e 0x10402b40218042 0x26bc00986910086 0x842198ae30232) (w 0x139c406826504c2 0x14ac17d87750efa 0x19940148a1b0292 0x1b443b5876f0eee)))) (q (q (q (w 0xbc37a87710ef2 0x38a009c023031a 0x5f40f3842d13aa 0x2e42a38a75011a) (w 0x1b7c04680c90166 0xc9432d825d0a56 0x63414a86e7149a 0x1b8c36c86d507b6)) (q (w 0xbc01180130032 0x10602486e68053 0x1b8c36c86e10052 0x63400980190db6) (w 0xb7a009c023005e 0x1bdc0338077082a 0x93417080930262 0x16c116876f0ed6))) (q (q (w 0x6a4298804d0032 0x199402d87750916 0x8c00c87790ede 0x122a014c013001a) (w 0x1cc08e89a3029e 0xc941268223164a 0x2814046855a805f 0x9741fb8141005e)) (q (w 0x196c351866f08c6 0xc941d489431446 0x1b841ed86e7149a 0x1b4436a86e30db2) (w 0x3401180290d9e 0xdc3bc40298026 0xa4009800d0032 0x1b6402086e0801b))))) (q (q (q (q (w 0x1b3c36d86d10dc6 0x360118029001a 0x4e077807705bd 0x3400cc12f0301) (w 0xa6315800c8047 0x654005814514f9 0x28c40ba80a301d6 0x44c18181390026)) (q (w 0xa4011800f011a 0x34155831f05f2 0x14b40c0400b803a 0xc4017c00d0027) (w 0x7400682ab0046 0xaf42628098806f 0xc7458785c3021e 0x15a4184834d023a))) (q (q (w 0xa7c14c8a710c6e 0x7dc18f882b08fe 0x28c413c81710cf2 0xb6c075819500d2) (w 0x2c17c800f05be 0xdc33c84e70c9a 0x8c415802f0536 0xaac18f8029008a)) (q (w 0x25a2007c00d003a 0x113423185490a3a 0x4c415f845f098a 0x11fc1c884c1030e) (w 0x22bc33088b109a6 0x3c0d687250b6e 0xdc33c81f709ce 0x2c17c81710c9a)))) (q (q (q (w 0x8c415802f0536 0x74155831f008a 0x57c0bd400b801a 0x3e180800a801b) (w 0x76005830b0299 0x33409d810d1411 0x2822011c00b031e 0x8c09a8a7f0196)) (q (w 0x76005801d031e 0x4ac119805114fd 0xc2c23b85130992 0x1bc00e818f029a) (w 0x9ac005401d8016 0xa6198800a8047 0x2a017c20b0015 0x1bc0054037842a))) (q (q (w 0x116149800a8083 0x2a024c1370015 0x4cc0054057826a 0x19e188800a80bf) (w 0x2a034c3150015 0xc6c005406b8632 0x1be007812880db 0x2a039c2970015)) (q (w 0x22c005403d807a 0x22e199800a80fb 0x2a047c00f1075 0x25fc00540938672) (w 0x266054800a812b 0x2a050c0ab0015 0x24ec00540a793da 0x2ae207800a8153)))))) (q (q (q (q (q (w 0x2a059c57b0015 0xd5400540b994de 0x31e1ab800a8183 0x2a065caa30015) (w 0x11dc00540c5818a 0x38e240800a819b 0x2a07ec2af0015 0x132400540d981b2)) (q (w 0x43e265800a821b 0xf92072c0e50015 0x1e8c005400f801e 0x46655f800a8227) (w 0x2a091cb270015 0x2a7c00540e981d2 0x4ae289800a8253 0x2a07bc0f70015))) (q (q (w 0x40c005412f8a2a 0x41e083800a8207 0x2a05ec0bd0015 0x48400541318822) (w 0x4ce28c800a8243 0x2a092c1250015 0x191400541358842 0x96012800a826f)) (q (w 0x2a093c1270015 0x5a400541398376 0x15602a800a8277 0x2a019c0330015) (w 0x146c0054117822e 0xae015800a827f 0x2a0a0c53d0015 0x5440054145858e)))) (q (q (q (w 0x246048800a8293 0x2a0a6c97b0015 0xd64005414f82a6 0x33e067800a82a3) (w 0x2a0a9c70f0015 0x144005415782fe 0x58e1d6800a80a3 0x2a030c0610015)) (q (w 0x42400541678496 0x2e1bd800a8213 0x5a61c884630251 0x19e0f480670a09) (w 0x2822051c0a30295 0x74245807d00ce 0xe0c08d40678e8e 0x22c0a383df0396))) (q (q (w 0x3540e8827b043e 0x88c46e800701f2 0x9340358505077e 0x11429d841a81ab) (w 0xff424f80d50092 0x122c11781e90882 0x28240338747003a 0xbdc032813a80cf)) (q (w 0xf0c16684dc80cb 0xf40ab814f0982 0x19c032801d0916 0x14ac05b861281ab) (w 0x1b4093805709ba 0x1f6205bc06701aa 0x3e6035831d1536 0x59417180470cfd))))) (q (q (q (q (w 0x1240a980f700ee 0x1dd436f86bd01f2 0x30429584df114e 0x48400e80b700aa) (w 0x19c06a80650262 0xac04f40478d2e 0xcdc0cd823300ee 0x130406684d1024e)) (q (w 0x354098804700e6 0x19c00e848b00ca 0xbcc09d401d8032 0x19401e80970786) (w 0xa404583c28057 0xfe452340478262 0x3ea033c041029e 0x2cc5b2808703be))) (q (q (w 0x24a40f54077829a 0xb44523409782b6 0x22c0148422813f 0x53c076827e8117) (w 0x10414a801d00fa 0x1f403382348167 0x1cf4511874080cf 0x2de3a587490e9e)) (q (w 0x19e03380090165 0x15c0a780ed0469 0x740338041052a 0x30c19a82348083) (w 0x53409f806d0176 0xcda033c041003a 0x15c024812f0336 0x1240ce40b380be)))) (q (q (q (w 0x19c05980bb80ae 0x8cc09740678082 0xb404e8277002a 0x1ec04380830716) (w 0x5600e804100ce 0x54067809f029d 0x1d02020c01d00fa 0x1094033c535025a)) (q (w 0x28c1b4804d1092 0xf0c04e8041013f 0x2da020c01d007a 0x13422f84630a6a) (w 0x33c022805d05fe 0x1dc035831d00da 0x17600a801d0082 0x20c04e82331515))) (q (q (w 0x17403d802d13de 0x74020806b00ee 0x27c02b814e8083 0x7401e83c3013a) (w 0x26c043403d8082 0x1a402281cb00b2 0x2c202ec01d066e 0x8cc51280d90092)) (q (w 0x23c02e80e5014a 0x17600a803d0082 0x220c2eb85030c15 0x2122036c5950fd6) (w 0x13402f806d012e 0x109425e85411672 0x974016838b00fe 0x2403d80b5010e))))))))) (q (q (q (q (q (q (q (w 0x10408e803d00ba 0x65a004c04f003a 0x53403e80fd05a2 0xf600a80090156) (w 0x196a020c0cf0a09 0x1d2c3a0893d09ce 0x14d408a87fd108e 0xc740678041009a)) (q (w 0x19c026404181d2 0x188403f85411672 0x2840788425005a 0x1f401e804104ba) (w 0x2ac00e81a1029a 0x17c01ec0150012 0x24f4062865a8083 0x14d4197874b0e82))) (q (q (w 0x17602687fd108e 0xd9c1c6858d071d 0x1d41e2821f098a 0x17412e80f107d2) (w 0x934165845708a6 0x1c03d8041000a 0x13d407e803d0176 0x540678009034a)) (q (w 0xa407f4007803a 0xa04003882b063e 0x1e00a80090046 0x41c08180c713a5) (w 0xa540a280c88013 0x4ac03280830012 0x4ec179816d0056 0x26003801d011a)))) (q (q (q (w 0x5b401580650261 0x1c046813b05e6 0x51418b4015803a 0x2ac40a485fb005a) (w 0x16400a81610686 0xb8c02d8009023a 0x20c12e807905f2 0x4ec179816d0056)) (q (w 0x1e00e8007011a 0x260c582430de9 0x175c25e87f706d9 0x56134880f0726) (w 0x761d0803709c1 0x1aaa011c1d70491 0x11a41c884630252 0x187c3038a1507d6))) (q (q (w 0x11ec23181228053 0x261c01d81cd0dde 0x35c296804d07f2 0xb8401488050bce) (w 0x1c39e8053127a 0xcbc32d402b8e96 0xac3a0402d84d2 0x1d1c00385e50e9e)) (q (w 0x279a015c52f0d9a 0xdc00e806b0476 0x107a00ec0950092 0x5aa01dc1c7028a) (w 0x1c01d8a7f00ae 0x76015801d046a 0xee17b81bd0275 0xee413d8457123d))))) (q (q (q (q (w 0x144118802f014e 0x50c53f813902a2 0x1c00e80f50616 0x7600e84dd0056) (w 0x1bda01ec52d0f21 0x4dc094813100c6 0x7341f58463160a 0x139c0108433135e)) (q (w 0x1bd43bb876f0cca 0x106404484a30efa 0x20bc1c381dc8043 0x16f42dd80d7097a) (w 0x4ec0d6824710fa 0x2241ed801505c6 0xe4421401584d2 0xbd201cc26910ca))) (q (q (w 0x147c31782e30e1a 0xc57b81d50276 0xf641ea8039035a 0xf7432587290332) (w 0x1ecc20287b90f7e 0x8413480150e0a 0x22401d84a30586 0x11942a64015846a)) (q (w 0xe41f080030a3e 0x19a432b872909fa 0xe1ee861f0c96 0x24bc22f80630269) (w 0x244283854d08c6 0x1e8409286ff0226 0x195c25e841f0f36 0xec31b864b0cd2)))) (q (q (q (w 0x8630e879312be 0xcb400d81ef0261 0x42c407832b02e6 0xb0c01085e11096) (w 0x1bf43ca803b0946 0x1c30e876b0f42 0x1c0158015007a 0x139c0014015803a)) (q (w 0x1c2c3e087d90f6e 0xb0c04488a70a56 0x5441484df04d2 0xe00e80070056) (w 0xfc21980d10d39 0x563dd87c7087e 0x129c0aa864d1669 0x80c023807107de))) (q (q (w 0x154423189450172 0x158c1518521102e 0x35c08e89ab002a 0x175c3f5815d02b6) (w 0xec38887c7067a 0x1de4131825f0fca 0x187c0af8669000e 0x1a72010c7e10f76)) (q (w 0x10fc01f801501e6 0x563dd815f0f8e 0x187c00a870d0041 0x98c3f087110f8e) (w 0x922010c0070ef2 0x1bc0f780010366 0x16242d382c30262 0xcac057897712ae)))))) (q (q (q (q (q (w 0xcf431d815d02b6 0x1784425880511ce 0x1e7438887c70042 0x98c01d84a30fc2) (w 0x10ba000c0070ef2 0x112410b80f30962 0x2014113815c8043 0xbac0c289770c3e)) (q (w 0x188c02180210d3a 0xb8c09d8119038e 0x1c12f82630002 0x1f843ce87110f8e) (w 0x1a72000c7bb0ef2 0xb8c176813b0042 0x175c19f83410e1a 0xf7430f8015003e))) (q (q (w 0x1c443e380070002 0x281c3bc87e10f3a 0xac001863d0aae 0x7bc00d4001800e) (w 0x17844258131101e 0x192c195832d0d46 0x139c2d684ab005a 0x1b64521803b0dce)) (q (w 0x1b5436d86c70586 0x1b44134801d0dc2 0x1c00086e30056 0x60008a6d0946) (w 0x4f418e81ef00d1 0xe06b8055104a 0x98c0c2870d0679 0x175c30a800d04be)))) (q (q (q (w 0x6cc0fc8248802b 0x6e06d85ab0562 0x255c2d381b30045 0xbac4a9401d84c6) (w 0x3430f85e1003a 0x2bc06d82630036 0x543f5815b0bce 0x6e00a87f70112)) (q (w 0x125424b81990f8d 0x60098000803b 0x20d2009c2f90275 0x7b2010c469065e) (w 0x4625082910022 0x56c06b811d0065 0x401280070bce 0x401280070112))) (q (q (w 0x1a4433280d28047 0x3a015c76f0ed6 0x1e8408280ad02ee 0x160c37e869502de) (w 0x2140448ae90fd6 0x21dc2eb85db0102 0x3e0708269101e 0x1a2c43b87eb0029)) (q (w 0x1f1c38887e10e96 0x18f43dd879d0d3a 0x3e070804d001e 0xaa444181a7046d) (w 0x16540c481ef0442 0x179c57c813d104a 0x9a425180010112 0xba439e402d800e))))) (q (q (q (q (w 0xb42a540398d2a 0x1c015800f0072 0x44070804d103a 0x32007c31f0002) (w 0x17045a18923003e 0x20bc2eb8269141a 0x1b62006c80f0bbe 0x7400686d506fa)) (q (w 0x1fdc441882f0012 0x203c2eb85dd0bbe 0xc7c003800f104e 0x88a006c0010212) (w 0x2cfc2318b0500be 0x1dbc39c876b0d22 0x408480070da2 0x6c430a837c8023))) (q (q (w 0x1c2f38af90fd6 0xb844e5401f8002 0x7c06b824d0ade 0x1c04482690002) (w 0x7e01c80010212 0x7c34482e90d99 0xc7c007800d0022 0xc2006c00f1412)) (q (w 0xdf4084400f8002 0x1fac30a85310eda 0x1b443b787750046 0x340078001004a) (w 0x1ae400a4011863e 0x4cc02f86b70d0e 0x239c19e8341063a 0x16e406f87eb0bae)))) (q (q (q (w 0x9404480230b2a 0x58a00fc0070002 0x6b419b824903de 0x38c00581a1033e) (w 0xc600380010132 0x16e401882e3003d 0x59c04480230b2a 0x3c0038001004a)) (q (w 0x1c025880e803f 0x401286e30002 0x5c37140318db2 0x1c00080250872) (w 0x5c01886d6802f 0x1fc200bc6d90d12 0xcdc134816303de 0x67c0d6831d0dc6))) (q (q (w 0x264071800b0342 0x4400f801705c6 0x3c0038001063e 0x10cc1ef400d801a) (w 0x1c08f847d06b6 0x211c007c6650002 0x18542ca86030ede 0x1ce43688b4f0fd6)) (q (w 0xc7c00386910ed6 0x4245b580268023 0x135a00bc0070002 0x4741df8505017a) (w 0x24fc2eb87eb02b2 0xc7c00080070212 0x1a5406e800d0022 0x4418f80170e7a))))))) (q (q (q (q (q (w 0xbb40f88184802f 0x1fac43b813d0c2a 0x1a343a0815d0036 0x1bb43a185e50e7a) (w 0x3843fe81150a6a 0x342518017009a 0x6e008831f000e 0x5e00d80171411)) (q (w 0x29340848b0904cd 0x1b9c00dc001000e 0x1b6436a831f001a 0x1a2400886cd05d2) (w 0x4600b8849002e 0x91c17181ad01c5 0x40038269101e 0x94007876e802f))) (q (q (w 0x18542ca86030002 0x4418f80230fd6 0x7e024812a801f 0x5c084403183de) (w 0x940038089001e 0x175c2ca85b90002 0x4418f80230fd6 0x1c015876c801f)) (q (w 0x17c019402b801e 0x2fc00a89450006 0x59c34e87bb0f8e 0x5c00780df0c2a) (w 0x16e43f585d70056 0x9404480230b2a 0x1c008831f0002 0xb8c18e800a8007)))) (q (q (q (w 0x2934084801b0956 0x1b640008025000e 0x26f2007c00102ce 0x2934371826711a6) (w 0x1b6400786d70872 0x59c00186890da2 0x940068007063e 0xf0a001c0010022)) (q (w 0xbc0c9821f037e 0x2ac08783130736 0xa440308101014e 0x234c3fc400d8002) (w 0x224170400f8b5a 0x1dac5828ade8023 0x127406582b2802b 0x40018377049a))) (q (q (w 0x6e00a8778802f 0x251439781831421 0x1e82011c7e10c16 0x740118205005a) (w 0x6e003801b0c76 0x1dbc3dd82050f7d 0x175c30a80090036 0x1fac2c588830b72)) (q (w 0x39c49485910b2a 0xa2002c005000e 0x17943a7826907ba 0x1ce43a0874b0e7a) (w 0x47402f80050e86 0x1c000881d001a 0x2822002c017009a 0x29fa002c005002e))))) (q (q (q (q (w 0x1cc001811101de 0x1408681410002 0x2602780058002 0xc07580ef0325) (w 0xb741728190801b 0xdc017800d0126 0xc000807302c6 0x16002882b0012)) (q (w 0x286c3b580e70569 0x1c00080150cca 0xd411140098ef2 0x211c006c05f0002) (w 0x132004c76f0012 0x5606b80e7077e 0x1a004c009104d 0x20d43d040118022))) (q (q (w 0x443cd8173125e 0x1c000824d0212 0x4600381b507f6 0x22456f8169069d) (w 0x4400683fa802f 0x2a41db84708023 0x12740f480450642 0x127c0018377049a)) (q (w 0x442458a090002 0xe443248a0c8037 0x11241ef82ff06b6 0x282400080070006) (w 0x400d805f002a 0x2600280090022 0x8435580170e79 0x24f40074011800e)))) (q (q (q (w 0x1d2c3a78011083a 0x9c02680070e92 0x243a087390002 0x343514009800a) (w 0x1b8c37380211092 0x1b8436c86d1000e 0x1b3453480050012 0xc433340098012)) (q (w 0x35c07781ad0a46 0xc08882f90026 0x94003808900e6 0x1400381250002) (w 0x9a437140058012 0x6b400381ef0fe2 0x1e94005801f063a 0xc08882f90026))) (q (w 0x14368800100e6 0x1e02780058012 0x14003803b0031 0x193404581168013) (w 0x14c425981110026 0x1441581810006 0x24000800700e6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h79 h95 h97 h103 h109 h112 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561585 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1048,(R u34 Z2128 34),Z3682⟩,⟨Z314,Z1248,Z2499,(R Z3914 u120 120)⟩,⟨Z575,Z1447,(R (R Z2883 u55 55) u64 64),Z3995⟩,⟨Z797,(R u98 Z1828 98),Z3427,Z4081⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1081 18),(R Z2192 u47 47),Z3765⟩,⟨Z402,Z1286,(R u98 (R u82 Z2587 82) 98),(R Z3939 u126 126)⟩,⟨Z620,Z1502,Z2972,Z4020⟩,⟨(R u82 Z907 82),(R u109 Z1898 109),Z3493,(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1135,(R u124 Z2252 124),Z3826⟩,⟨(R u65 Z450 65),Z1337,Z2654,(R Z3957 u120 120)⟩,⟨Z694,(R (R Z1631 u31 31) u64 64),(R u128 (R u124 Z3114 124) 128),(R Z4041 u112 112)⟩,⟨Z960,(R u98 Z1948 98),Z3559,Z4141⟩⟩,⟨⟨(R u65 Z238 65),Z1186,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3874⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨Z778,Z1770,Z3327,Z4060⟩,⟨(R u82 Z998 82),Z2025,Z3619,(R (R Z4164 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1057,(R u34 Z2137 34),Z3716⟩,⟨Z320,Z1262,Z2525,(R Z3919 u79 79)⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),(R u59 Z2916 59),Z4003⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z3447,Z4093⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2211,Z3793⟩,⟨Z406,(R u18 Z1299 18),(R u59 Z2603 59),Z3943⟩,⟨(R Z643 u45 45),Z1510,(R Z3016 u126 126),Z4026⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),Z3500,Z4118⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1155 u31 31) u55 55),(R u124 Z2259 124),Z3831⟩,⟨Z486,(R u59 Z1351 59),(R u124 Z2693 124),(R Z3962 u79 79)⟩,⟨Z716,(R u34 Z1714 34),(R u124 (R Z3121 u123 123) 124),Z4045⟩,⟨Z964,(R (R Z1979 u47 47) u55 55),Z3582,(R Z4146 u120 120)⟩⟩,⟨⟨Z275,Z1191,Z2345,Z3879⟩,⟨Z536,Z1400,Z2756,Z3981⟩,⟨Z783,Z1792,Z3339,(R Z4065 u96 96)⟩,⟨(R u82 Z1009 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3635,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1064,(R u98 Z2154 98),Z3745⟩,⟨(R (R Z350 u79 79) u103 103),Z1268,Z2541,(R Z3925 u96 96)⟩,⟨Z596,Z1490,Z2948,(R Z4009 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z3462,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3801⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),Z2630,Z3947⟩,⟨(R u109 Z653 109),Z1532,(R u63 (R u59 Z3035 59) 63),(R Z4030 u120 120)⟩,⟨Z935,(R u34 Z1922 34),Z3524,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1176 u95 95),(R u109 Z2307 109),Z3849⟩,⟨Z498,Z1369,(R (R Z2722 u55 55) u61 61),(R (R Z3966 u79 79) u96 96)⟩,⟨Z720,(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),(R Z4050 u96 96)⟩,⟨(R u18 Z972 18),Z2011,Z3595,(R Z4152 u126 126)⟩⟩,⟨⟨Z287,Z1202,(R (R Z2381 u112 112) u126 126),Z3900⟩,⟨Z547,Z1423,Z2778,Z3985⟩,⟨Z787,(R u34 Z1801 34),Z3359,(R Z4071 u96 96)⟩,⟨Z1027,Z2093,Z3642,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1072,Z2170,Z3761⟩,⟨Z377,Z1277,(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩,⟨Z616,(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4016 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),Z3467,(R Z4108 u103 103)⟩⟩,⟨⟨Z172,(R u82 Z1119 82),Z2230,Z3813⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R (R Z2645 u119 119) u123 123),Z3953⟩,⟨(R Z665 u79 79),Z1617,(R u128 (R u124 Z3108 124) 128),(R Z4035 u96 96)⟩,⟨Z950,(R u98 Z1937 98),Z3540,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1180 u95 95) u119 119),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3861⟩,⟨Z513,(R Z1388 u95 95),Z2733,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3319,(R Z4056 u112 112)⟩,⟨(R u18 Z983 18),Z2017,Z3615,(R Z4157 u126 126)⟩⟩,⟨⟨Z300,Z1235,(R (R Z2458 u47 47) u64 64),(R Z3906 u103 103)⟩,⟨(R Z559 u79 79),(R u124 Z1430 124),Z2875,Z3989⟩,⟨Z792,(R u34 Z1813 34),Z3399,(R (R Z4075 u96 96) u120 120)⟩,⟨Z1039,(R u109 Z2103 109),Z3665,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1051,(R u34 Z2131 34),Z3684⟩,⟨Z315,Z1254,Z2511,Z3915⟩,⟨Z585,(R (R Z1469 u31 31) u61 61),(R (R Z2884 u55 55) u64 64),Z3996⟩,⟨Z814,(R u98 Z1829 98),Z3434,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1087 18),Z2198,Z3767⟩,⟨Z403,Z1288,Z2594,(R Z3940 u79 79)⟩,⟨Z621,Z1503,(R Z2989 u60 60),(R Z4022 u103 103)⟩,⟨(R u82 Z909 82),(R (R Z1901 u97 97) u103 103),Z3495,(R Z4115 u112 112)⟩⟩,⟨⟨Z194,(R (R Z1151 u31 31) u55 55),Z2253,Z3827⟩,⟨(R u65 Z452 65),Z1341,(R Z2671 u60 60),Z3958⟩,⟨Z695,(R u34 (R u1 Z1663 1) 34),(R u128 (R u124 Z3115 124) 128),Z4042⟩,⟨Z961,(R u98 Z1949 98),Z3560,Z4142⟩⟩,⟨⟨(R u65 Z239 65),Z1187,Z2329,Z3875⟩,⟨Z525,Z1394,(R (R Z2752 u119 119) u125 125),(R (R Z3977 u79 79) u120 120)⟩,⟨Z780,Z1780,Z3328,(R Z4061 u120 120)⟩,⟨(R u82 Z999 82),Z2028,Z3620,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1058,(R u98 Z2145 98),Z3725⟩,⟨Z329,Z1264,(R Z2537 u97 97),Z3922⟩,⟨Z593,Z1478,(R u59 Z2927 59),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z3452,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3794⟩,⟨(R u1 Z408 1),(R u18 Z1302 18),(R u59 Z2608 59),Z3944⟩,⟨Z650,Z1513,(R u63 (R u59 Z3029 59) 63),Z4027⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z3506,Z4119⟩⟩,⟨⟨(R u1 Z206 1),Z1156,(R u124 Z2265 124),Z3832⟩,⟨Z488,(R u59 Z1357 59),(R Z2696 u120 120),(R Z3963 u79 79)⟩,⟨Z717,(R u34 Z1719 34),Z3197,(R Z4046 u120 120)⟩,⟨Z966,(R (R Z1982 u47 47) u55 55),Z3589,Z4147⟩⟩,⟨⟨Z276,Z1192,(R Z2351 u45 45),Z3881⟩,⟨Z541,Z1406,Z2767,Z3982⟩,⟨Z784,(R (R Z1794 u97 97) u103 103),Z3341,(R (R Z4067 u96 96) u103 103)⟩,⟨(R u82 Z1011 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3637,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1065,(R u98 Z2157 98),Z3756⟩,⟨(R (R Z351 u79 79) u103 103),Z1271,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z612,(R Z1494 u95 95),Z2958,(R Z4010 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1855,Z3463,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2223,Z3803⟩,⟨(R u1 Z423 1),(R u82 Z1319 82),Z2636,(R Z3949 u103 103)⟩,⟨(R u109 Z654 109),Z1534,(R u63 (R u59 Z3036 59) 63),Z4031⟩,⟨Z941,(R u34 Z1924 34),Z3525,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1177 u95 95) u119 119),(R u109 Z2309 109),Z3852⟩,⟨(R Z509 u66 66),Z1370,(R (R Z2724 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨Z721,(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),Z4051⟩,⟨(R u18 Z973 18),Z2013,Z3596,Z4153⟩⟩,⟨⟨Z288,Z1211,Z2446,Z3901⟩,⟨Z548,(R u124 Z1424 124),Z2789,Z3986⟩,⟨Z789,(R u34 Z1802 34),Z3372,(R Z4072 u96 96)⟩,⟨Z1032,Z2094,Z3644,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1074,(R u59 Z2178 59),Z3762⟩,⟨Z378,Z1280,(R u98 (R u82 Z2577 82) 98),Z3934⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R u82 Z902 82),(R u109 Z1886 109),Z3488,(R Z4109 u103 103)⟩⟩,⟨⟨Z184,(R u82 Z1120 82),Z2236,Z3816⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R (R Z2646 u119 119) u123 123),Z3954⟩,⟨Z680,Z1623,(R u128 (R u124 Z3109 124) 128),Z4036⟩,⟨Z951,(R u98 Z1938 98),Z3542,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1181 u95 95) u119 119),(R (R u109 Z2324 109) u111 111),Z3866⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),Z2745,(R Z3973 u79 79)⟩,⟨(R (R Z748 u31 31) u47 47),Z1746,Z3321,Z4057⟩,⟨(R u18 Z985 18),Z2019,Z3616,(R Z4158 u120 120)⟩⟩,⟨⟨Z308,Z1236,(R (R Z2459 u47 47) u64 64),Z3907⟩,⟨(R Z560 u79 79),(R u124 Z1436 124),Z2878,Z3991⟩,⟨Z793,(R u34 Z1814 34),Z3420,(R Z4076 u96 96)⟩,⟨Z1043,Z2106,Z3668,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1052,(R u34 Z2132 34),Z3686⟩,⟨Z317,Z1259,Z2512,(R Z3917 u126 126)⟩,⟨Z586,(R (R Z1470 u31 31) u61 61),Z2912,(R Z3999 u112 112)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1836 98),Z3439,Z4088⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1088 18),Z2200,Z3773⟩,⟨Z404,(R u18 Z1290 18),(R u59 Z2596 59),Z3941⟩,⟨Z630,Z1504,(R u124 Z2994 124),Z4023⟩,⟨(R u82 Z910 82),Z1905,Z3496,Z4116⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1153 u31 31) u55 55),(R u124 Z2257 124),Z3829⟩,⟨Z455,(R u59 Z1345 59),(R u124 Z2681 124),(R Z3960 u126 126)⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R u128 (R u124 Z3116 124) 128),Z4043⟩,⟨Z962,Z1955,Z3572,Z4144⟩⟩,⟨⟨Z244,Z1189,Z2341,Z3877⟩,⟨Z530,Z1395,Z2753,(R Z3978 u79 79)⟩,⟨Z781,Z1781,Z3335,Z4062⟩,⟨(R u82 Z1000 82),Z2031,Z3632,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1059,(R u98 Z2148 98),Z3726⟩,⟨Z332,Z1265,(R Z2538 u97 97),Z3923⟩,⟨Z594,Z1479,Z2946,Z4006⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z3456,Z4097⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3799⟩,⟨(R u1 Z411 1),(R u18 Z1303 18),Z2623,Z3945⟩,⟨(R u109 Z651 109),Z1515,(R u63 (R u59 Z3030 59) 63),Z4028⟩,⟨Z917,(R u34 Z1917 34),Z3517,(R Z4120 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z1158,(R u124 Z2269 124),Z3847⟩,⟨Z489,(R u59 Z1361 59),Z2700,(R Z3964 u79 79)⟩,⟨Z718,(R u34 Z1720 34),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨Z967,(R (R Z1983 u47 47) u55 55),Z3591,Z4148⟩⟩,⟨⟨Z277,Z1197,(R u109 Z2362 109),Z3896⟩,⟨Z542,Z1411,Z2768,Z3983⟩,⟨Z785,(R (R Z1795 u97 97) u103 103),Z3352,(R Z4068 u96 96)⟩,⟨(R u82 Z1012 82),Z2064,Z3639,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1069,(R u98 Z2160 98),Z3758⟩,⟨(R (R Z352 u79 79) u103 103),Z1273,(R u34 (R u18 Z2557 18) 34),(R Z3928 u103 103)⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,Z3464,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z164 u2 2),(R u82 Z1114 82),Z2224,Z3808⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨(R u109 Z663 109),(R (R Z1548 u96 96) u126 126),(R u63 (R u59 Z3037 59) 63),(R Z4033 u126 126)⟩,⟨Z948,(R u98 Z1932 98),Z3536,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1178 u119 119),(R u109 Z2311 109),Z3854⟩,⟨(R Z510 u66 66),Z1375,(R (R Z2726 u55 55) u61 61),(R (R Z3969 u79 79) u103 103)⟩,⟨Z722,(R u98 Z1737 98),Z3317,(R Z4053 u103 103)⟩,⟨(R u18 Z974 18),Z2014,Z3613,(R Z4154 u120 120)⟩⟩,⟨⟨(R Z294 u66 66),Z1214,Z2450,Z3902⟩,⟨Z554,Z1428,(R (R Z2801 u120 120) u126 126),(R Z3987 u96 96)⟩,⟨Z790,(R u34 Z1810 34),Z3395,(R Z4073 u96 96)⟩,⟨Z1037,(R u109 Z2096 109),Z3651,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1076,(R u59 Z2180 59),Z3763⟩,⟨Z400,Z1282,(R u98 (R u82 Z2583 82) 98),(R Z3936 u120 120)⟩,⟨Z618,Z1500,Z2965,Z4018⟩,⟨(R u82 Z903 82),(R u109 Z1887 109),Z3489,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨Z185,Z1129,Z2241,Z3817⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2647,Z3955⟩,⟨Z681,(R (R Z1629 u31 31) u64 64),(R u128 (R u124 Z3110 124) 128),(R Z4038 u103 103)⟩,⟨Z952,(R u98 Z1942 98),Z3543,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1182,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3868⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3974 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),Z1751,Z3323,Z4058⟩,⟨(R u18 Z986 18),Z2020,Z3617,Z4159⟩⟩,⟨⟨Z309,Z1242,(R (R Z2460 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨Z565,(R u124 Z1440 124),(R (R Z2880 u55 55) u64 64),(R Z3993 u103 103)⟩,⟨Z794,(R u98 Z1826 98),Z3422,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1044,(R u109 Z2109 109),Z3670,Z1044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1053,(R u34 Z2134 34),Z3688⟩,⟨Z318,Z1260,Z2513,Z3918⟩,⟨Z587,(R (R Z1471 u31 31) u61 61),(R u59 Z2914 59),(R Z4000 u112 112)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1837 98),Z3445,Z4091⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1089 18),Z2205,Z3774⟩,⟨Z405,(R u18 Z1297 18),(R u59 Z2602 59),Z3942⟩,⟨Z632,Z1507,(R u124 Z2995 124),(R Z4025 u112 112)⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z3498,Z4117⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1154 u31 31) u55 55),Z2258,Z3830⟩,⟨(R Z484 u2 2),(R u59 Z1350 59),(R u124 Z2682 124),(R Z3961 u79 79)⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),(R u124 Z3117 124),Z4044⟩,⟨Z963,Z1971,Z3579,(R Z4145 u120 120)⟩⟩,⟨⟨(R Z272 u2 2),Z1190,Z2343,Z3878⟩,⟨Z531,Z1399,Z2755,(R (R Z3980 u79 79) u126 126)⟩,⟨Z782,Z1782,Z3337,(R Z4064 u126 126)⟩,⟨(R u82 Z1007 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3633,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1063,(R u98 Z2151 98),Z3729⟩,⟨(R (R Z348 u79 79) u103 103),Z1267,(R Z2539 u97 97),Z3924⟩,⟨Z595,Z1481,Z2947,Z4008⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z3460,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R (R Z2221 u111 111) u123 123),Z3800⟩,⟨(R u1 Z417 1),(R u18 Z1306 18),Z2624,(R Z3946 u96 96)⟩,⟨Z652,Z1516,(R u63 (R u59 Z3031 59) 63),Z4029⟩,⟨Z922,(R u34 Z1918 34),Z3521,Z4121⟩⟩,⟨⟨(R u1 Z211 1),Z1167,(R Z2271 u112 112),Z3848⟩,⟨Z497,(R Z1362 u31 31),(R (R Z2721 u55 55) u61 61),(R Z3965 u79 79)⟩,⟨Z719,(R u34 (R Z1729 u2 2) 34),(R (R Z3199 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨Z970,(R (R Z1984 u47 47) u55 55),Z3594,(R Z4151 u126 126)⟩⟩,⟨⟨Z281,Z1200,(R u109 Z2364 109),(R Z3897 u79 79)⟩,⟨Z546,(R Z1418 u60 60),Z2776,Z3984⟩,⟨Z786,Z1799,Z3357,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1023,(R u109 Z2091 109),Z3641,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1070,(R u98 Z2161 98),Z3759⟩,⟨Z353,Z1274,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4012⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1874 u45 45),Z3465,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1115 82),Z2228,Z3809⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R (R Z2642 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨(R u109 Z664 109),(R (R Z1552 u96 96) u126 126),(R (R u59 Z3042 59) u60 60),Z4034⟩,⟨Z949,(R u98 Z1936 98),Z3538,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),(R u109 Z2320 109),Z3857⟩,⟨Z512,Z1381,Z2732,(R Z3970 u79 79)⟩,⟨Z735,(R u98 Z1739 98),Z3318,Z4054⟩,⟨(R u18 Z981 18),Z2016,Z3614,Z4155⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1234 u96 96) u120 120),(R (R Z2456 u47 47) u64 64),(R Z3903 u96 96)⟩,⟨Z558,(R u124 Z1429 124),(R (R Z2805 u120 120) u126 126),(R Z3988 u96 96)⟩,⟨Z791,(R u34 Z1811 34),Z3397,(R Z4074 u96 96)⟩,⟨Z1038,(R u109 Z2102 109),Z3661,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1077 18),(R u59 Z2190 59),Z3764⟩,⟨Z401,Z1285,(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨Z619,Z1501,Z2971,(R Z4019 u96 96)⟩,⟨(R u82 Z906 82),Z1888,Z3491,(R Z4111 u103 103)⟩⟩,⟨⟨(R Z190 u66 66),Z1132,(R Z2247 u60 60),Z3823⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2653,Z3956⟩,⟨Z690,(R (R Z1630 u31 31) u64 64),(R u124 Z3113 124),Z4039⟩,⟨Z953,(R u98 Z1943 98),Z3553,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1184,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3873⟩,⟨Z519,(R (R Z1392 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨Z777,Z1764,Z3325,Z4059⟩,⟨(R u82 Z997 82),Z2021,Z3618,(R Z4162 u120 120)⟩⟩,⟨⟨Z310,Z1247,Z2488,Z3912⟩,⟨Z574,(R Z1441 u96 96),(R (R Z2881 u55 55) u64 64),(R Z3994 u103 103)⟩,⟨Z796,(R u98 Z1827 98),Z3424,(R Z4079 u103 103)⟩,⟨Z1046,(R Z2114 u97 97),Z3680,Z1046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
