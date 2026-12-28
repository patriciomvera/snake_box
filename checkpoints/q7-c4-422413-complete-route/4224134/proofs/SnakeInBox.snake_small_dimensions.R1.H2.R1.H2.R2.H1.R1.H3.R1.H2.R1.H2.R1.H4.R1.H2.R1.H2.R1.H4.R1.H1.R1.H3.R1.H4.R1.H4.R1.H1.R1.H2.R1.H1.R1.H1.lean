import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2261233 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1335326) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 114912858300615) (lf 1135043461982617780)) (node (node (lf 95118293082253) (lf 827450) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 1761367) (lf 3482023)) (node (lf 117110136348821) (lf 32439015923739) (lf 120410617757850) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 5973352521) (lf 109412288176133265261609034) (lf 3187075))) (node (node (node (lf 79187223900077411688054791) (lf 442403) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879653513) (lf 14027448521) (lf 136905573990584)) (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 133052988022946) (lf 118211661586583) (lf 3391773)) (node (lf 118207768879251) (lf 16980091061) (lf 6510338127) (lf 3293523)) (node (lf 52228882915343) (lf 1663051) (lf 15906726093) (lf 9663922192))) (node (node (node (lf 110511187370119) (lf 16643981347) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 12470386349580669698066) (lf 114852675792889672658419772)) (node (node (lf 6493974569610265067656) (lf 138553095848026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154581) (lf 66526963769369) (lf 3309867)) (node (lf 7969714099905612644488) (lf 614467) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 53328528777233) (lf 129206375243915) (lf 15839592624) (lf 10200793112))) (node (node (node (lf 11476770955) (lf 475190) (lf 11476770955) (lf 11476770955)) (lf 8707709976289488486540) (lf 6241820755) (lf 974959)) (node (lf 12013707411) (lf 66524279136297) (lf 136903761928345) (lf 3408183)) (node (lf 50029859659787) (lf 118211393167559) (lf 15571108006) (lf 3539307)) (node (lf 417827) (lf 15906480331) (lf 13724918087123332661300) (lf 10469228572)))) (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (lf 92370185240710) (lf 114363102445710) (lf 2039929)) (node (node (lf 918828892453707914) (lf 16912449594) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686289) (lf 65426915254343) (lf 3424519)) (node (lf 17044108140563) (lf 11585104750433446281258) (lf 53332555816989) (lf 3211591)) (node (lf 103914386186381) (lf 7047028745) (lf 130307900334283) (lf 3416479))) (node (node (node (lf 13355786375) (lf 13825064995) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 14027448465) (lf 8389615707)) (node (node (lf 79174434898054) (lf 119861129461846) (lf 79174434898054) (lf 79174434898054)) (lf 4094074931) (lf 118761685827734) (lf 3440927)) (node (lf 31338296188951) (lf 139100905971869) (lf 6376087583) (lf 3424599)) (node (lf 10551960966121102983182) (lf 58829979639883) (lf 130307900154029) (lf 9664118800))) (node (node (node (lf 900812294115631238) (lf 442414) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 118211795902611) (lf 16980541676)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 31339772698647) (lf 123709622509769) (lf 3440943)) (node (lf 7969822190145161560200) (lf 696393) (lf 123709555343520) (lf 3539297)) (node (lf 10805813401) (lf 129207314768011) (lf 129757943038128) (lf 10200989720))) (node (node (node (lf 13624270987) (lf 14630469686) (lf 13624270987) (lf 13624270987)) (lf 61026184060943) (lf 7852466261) (lf 8658067577)) (node (lf 14161207443) (lf 16711622837) (lf 9150593986187708924056) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 118210990497927) (lf 1908841) (lf 3482023)) (node (lf 1466531) (lf 15906480269) (lf 136905641320629) (lf 10469425180)))) (node (node (node (node (lf 89070240874630) (lf 15033171998) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 53331750412361) (lf 113643749955258445950943320)) (node (node (lf 43432789811215) (lf 15704342595) (lf 43432789811215) (lf 43432789811215)) (lf 1450129) (lf 65426780905495) (lf 3178773)) (node (lf 30238650327059) (lf 1548349) (lf 68725987057749) (lf 3359055)) (node (lf 720662262378037388) (lf 13490512009) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 11208417415) (lf 14630469667) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 15101206729) (lf 8255135803)) (node (node (lf 26939175837705) (lf 16242098262) (lf 26939175837705) (lf 26939175837705)) (lf 12416622771) (lf 53332287348809) (lf 3244321)) (node (lf 84122774184073) (lf 1548465) (lf 1843297) (lf 3391835)) (node (lf 18144022470681) (lf 99739700883462732043010058) (lf 1135037413930401964) (lf 119856431841296))) (node (node (node (lf 1812062219) (lf 14362001454) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 133605361377491) (lf 139104597409980)) (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 65424633159703) (lf 119311441666201) (lf 3178801)) (node (lf 32437673631771) (lf 1745097) (lf 16309379299) (lf 3211625)) (node (lf 15100813469) (lf 5436448843) (lf 134156727894226) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 1982518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 61026049777679) (lf 7852433429) (lf 3187075)) (node (lf 1220629) (lf 136901614182553) (lf 104576584825608357357961242) (lf 3506491)) (node (lf 119857237680274) (lf 13893165191) (lf 1908905) (lf 3342709)) (node (lf 1384611) (lf 44535523139599) (lf 139104933028053) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 16643981342) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 123709085573325) (lf 136905641238745)) (node (node (lf 43433863536651) (lf 117661569302606) (lf 43433863536651) (lf 43433863536651)) (lf 11289650596080848748562) (lf 103367511432038389123694614) (lf 3490073)) (node (lf 47830836371463) (lf 68723570860077) (lf 68725987057693) (lf 3490127)) (node (lf 846764701413179532) (lf 15638143177) (lf 68726792478765) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 15704342563) (lf 22541666230281) (lf 22541666230281)) (lf 90067113590792198824411146) (lf 8265082710607389065360) (lf 68727329366077)) (node (node (lf 114908697059469) (lf 14630559834) (lf 114908697059469) (lf 114908697059469)) (lf 12685090997) (lf 66526963769429) (lf 3260709)) (node (lf 101715094446217) (lf 1450145) (lf 53332287299617) (lf 3539291)) (node (lf 53328528793625) (lf 129206509478091) (lf 15906709713) (lf 16241524752))) (node (node (node (lf 5033385995) (lf 15704342574) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 981902380739747986) (lf 1056863)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 11437512780695877238806) (lf 136903762026649) (lf 3162419)) (node (lf 50031738724379) (lf 47834058006599) (lf 893029) (lf 3391851)) (node (lf 15100813457) (lf 7315529805) (lf 133605831098546) (lf 128653061865496))) (node (node (node (lf 95117487743115) (lf 13825065018) (lf 95117487743115) (lf 95117487743115)) (lf 11142328842871013425166) (lf 16443449557) (lf 3293443)) (node (lf 86321931657363) (lf 67624059232307) (lf 14698561738) (lf 3547567)) (node (lf 33537319477275) (lf 5436416071) (lf 16712016041) (lf 3424633)) (node (lf 1482921) (lf 100949364644900102929465414) (lf 1135043461982863572) (lf 16241623068))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 376862) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 113813078204559) (lf 8121147479)) (node (node (lf 112710479126669) (lf 15704342586) (lf 112710479126669) (lf 112710479126669)) (lf 1369121227708629008) (lf 48934106587207) (lf 3514795)) (node (lf 954862087250813074) (lf 67623924949035) (lf 53332555817045) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 7047094345) (lf 109412288176133265261609002) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1335350) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 114912858284177) (lf 136904768684216)) (node (node (lf 81605370651179753903570950) (lf 16242032718) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 133052920774802) (lf 118761685926086) (lf 3490077)) (node (lf 118207768879239) (lf 12684992669) (lf 6510338079) (lf 3342675)) (node (lf 52228882882575) (lf 50033081294923) (lf 15906726061) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 16644333688) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 12470404363979179180050) (lf 114852675792889672658288700)) (node (node (lf 7674566190327676371080) (lf 15033213024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424759956) (lf 123709622509781) (lf 3375405)) (node (lf 7969822190145161576596) (lf 680003) (lf 15101264080) (lf 3440993)) (node (lf 53328528744465) (lf 129207314800843) (lf 129757943038128) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 548918) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 7852433491) (lf 974943)) (node (lf 14161191059) (lf 66524279136281) (lf 9150593986187843240136) (lf 3424567)) (node (lf 50031738740763) (lf 13893181639) (lf 127558517047462) (lf 3244397)) (node (lf 811043) (lf 13758980237) (lf 13724936101521842143284) (lf 10469269532)))) (node (node (node (node (lf 1204363) (lf 13825064990) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 113813011087502) (lf 66528306077785)) (node (node (lf 1171471) (lf 13825065027) (lf 1171471) (lf 1171471)) (lf 11879653521) (lf 48934106488855) (lf 3391755)) (node (lf 30238650343447) (lf 11585104750433446281242) (lf 68725718605901) (lf 3342663)) (node (lf 103914654638221) (lf 14027399367) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 15101206733) (lf 8389615675)) (node (node (lf 113259295359110) (lf 123159664394326) (lf 113259295359110) (lf 113259295359110)) (lf 7852171315) (lf 118211594469526) (lf 3473695)) (node (lf 84628054252200188107210772) (lf 139100905906333) (lf 6376054863) (lf 3490135)) (node (lf 10551960966121102950414) (lf 50033081278475) (lf 16980484301) (lf 9664151568))) (node (node (node (lf 900812294652502150) (lf 475182) (lf 900812294652502150) (lf 900812294652502150)) (lf 90673421238059478307651596) (lf 133605361361107) (lf 139104597409980)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239992635415) (lf 136904298930391) (lf 3457327)) (node (lf 1269787) (lf 696397) (lf 123709555343520) (lf 3162467)) (node (lf 123705863938201) (lf 981897982156300426) (lf 134706483716307) (lf 10201022488))) (node (node (node (lf 11476885643) (lf 15033172022) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 5973385237) (lf 8658067553)) (node (lf 12013756563) (lf 12416524441) (lf 1794139) (lf 3391803)) (node (lf 120407060603027) (lf 13490512007) (lf 1621353596925313064) (lf 3178869)) (node (lf 1859747) (lf 1695823) (lf 139104664576213) (lf 10469457948)))) (node (node (node (node (lf 1105927) (lf 827422) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 53331750412305) (lf 113643749955258445950943288)) (node (node (lf 43433863553039) (lf 1982531) (lf 43433863553039) (lf 43433863553039)) (lf 1466419) (lf 103367511432038939215151174) (lf 3293463)) (node (lf 47830836371475) (lf 33539064504349) (lf 53332555767837) (lf 3408207)) (node (lf 846764701413228692) (lf 14564335817) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (lf 32438747488267) (lf 123709085524113) (lf 2072701)) (node (node (lf 44533509529617) (lf 136353804124246) (lf 44533509529617) (lf 44533509529617)) (lf 12685058227) (lf 66526963769431) (lf 3178789)) (node (lf 101715094462613) (lf 1548449) (lf 53332555800657) (lf 3440987)) (node (lf 18144022470673) (lf 99740291179273090748661770) (lf 7449960527) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 14630469678) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 120410953375891) (lf 1056891)) (node (node (lf 3422724115) (lf 16912449637) (lf 3422724115) (lf 3422724115)) (lf 11437512781245968695334) (lf 136903762043033) (lf 3211569)) (node (lf 50029859676187) (lf 1745101) (lf 133056612294818) (lf 3309929)) (node (lf 10805780625) (lf 6241755211) (lf 134156727894194) (lf 119856968712216))) (node (node (node (lf 1155085) (lf 16643981366) (lf 1155085) (lf 1155085)) (lf 11142049619144025096206) (lf 14564368595) (lf 3195139)) (node (lf 29139004497941) (lf 1116994424494424216) (lf 104576584825608357357895706) (lf 3522875)) (node (lf 119857237680266) (lf 14430036103) (lf 16712016073) (lf 3252619)) (node (lf 1417379) (lf 61028331806791) (lf 139104933028021) (lf 123155772080156)))) (node (node (node (node (lf 2617368583) (lf 16912449566) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 14027448525) (lf 136905641107641)) (node (node (lf 25840603750407) (lf 119860592590926) (lf 25840603750407) (lf 25840603750407)) (lf 11289668610479358230546) (lf 119311441748167) (lf 3522841)) (node (lf 47832447049751) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 18144022454287) (lf 14564270217) (lf 13429720636300764741676) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 15704809578) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 1728595) (lf 68727329235005)) (node (node (lf 97316510998665) (lf 128657491050586) (lf 97316510998665) (lf 97316510998665)) (lf 12416622741) (lf 53332287332377) (lf 3309861)) (node (lf 119307280490633) (lf 12416589985) (lf 106390194929471084095537232) (lf 3244381)) (node (lf 53328528793617) (lf 113813212455051) (lf 15906709681) (lf 136349106503696))) (node (node (node (lf 80396297311661228071944203) (lf 1982510) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12684992653) (lf 1089990970819895442) (lf 1007735)) (node (node (lf 5570256915) (lf 16644980856) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 136904298930377) (lf 3309875)) (node (lf 32437673615379) (lf 47834057990151) (lf 958565) (lf 3441003)) (node (lf 1008894837687255184) (lf 5436448781) (lf 2007157) (lf 16241590296))) (node (node (node (lf 112709673787531) (lf 14362001466) (lf 112709673787531) (lf 112709673787531)) (lf 11142328842320922066958) (lf 14564368533) (lf 3326211)) (node (lf 117108257235091) (lf 33539064422427) (lf 120410617757850) (lf 3178821)) (node (lf 51129505521691) (lf 5973286983) (lf 15638012073) (lf 3449251)) (node (lf 1482925) (lf 100949364644900102929465358) (lf 1135043461982863540) (lf 136349911810076))))) (node (node (node (node (node (lf 1138823) (lf 442398) (lf 1138823) (lf 1138823)) (lf 10846928731713944436742) (lf 114363102478534) (lf 8121147447)) (node (node (lf 112711552966797) (lf 1982522) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 65426915254355) (lf 3547567)) (node (lf 954862087519248530) (lf 67623924949019) (lf 53332555817037) (lf 3342661)) (node (lf 103914654638235) (lf 5436416009) (lf 109412288176133265261412394) (lf 3375485))) (node (node (node (lf 10134560903) (lf 475171) (lf 10134560903) (lf 10134560903)) (lf 12416524425) (lf 15101206735) (lf 1121530463204868280)) (node (node (lf 113809185431691) (lf 136353267253326) (lf 113809185431691) (lf 113809185431691)) (lf 1482805) (lf 972895731106496662) (lf 3359007)) (node (lf 83573018345606) (lf 16980091053) (lf 6376087639) (lf 3359063)) (node (lf 10551681742394114621454) (lf 58829979623499) (lf 139104127639757) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 120410953392339) (lf 114852675792889672121417788)) (node (node (lf 7674638247921714299016) (lf 128657893703776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 136903762043093) (lf 3359023)) (node (lf 7969822186296669536392) (lf 811075) (lf 15101264032) (lf 3490145)) (node (lf 10625473221738958618640) (lf 120410416439435) (lf 15839396016) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 13825065014) (lf 10403045515) (lf 10403045515)) (lf 61026184060971) (lf 5704933397) (lf 909407)) (node (lf 10403111059) (lf 66524279021593) (lf 8265118743802991411352) (lf 3506487)) (node (lf 50031738707987) (lf 113812943986823) (lf 15570878630) (lf 3342701)) (node (lf 1368227) (lf 15906513101) (lf 139104933028083) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 14362001438) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 1712209) (lf 66528305946681)) (node (node (lf 17043571204103) (lf 14362001475) (lf 17043571204103) (lf 17043571204103)) (lf 1450153) (lf 65426915254295) (lf 3211535)) (node (lf 47830836387863) (lf 11585104750433446215706) (lf 51133398229021) (lf 3244363)) (node (lf 103914386137229) (lf 14564270279) (lf 129758144512202) (lf 3539325))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 123709085556881) (lf 8255266907)) (node (node (lf 1187857) (lf 14362124374) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 1777753) (lf 3490079)) (node (lf 84628054252200188107210760) (lf 1135011022027194524) (lf 6376054815) (lf 3539287)) (node (lf 10551960965571011592206) (lf 58829174300683) (lf 16980484269) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 548910) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 120410819158163) (lf 16980541628)) (node (node (lf 1204243) (lf 15704342629) (lf 1204243) (lf 1204243)) (lf 65424633258023) (lf 123709622509721) (lf 3506479)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 1859683) (lf 3309923)) (node (lf 10805813393) (lf 1053955576194228362) (lf 134706483716275) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 827446) (lf 13624369291) (lf 13624369291)) (lf 61026049810471) (lf 7852499029) (lf 8658034785)) (node (lf 14161240211) (lf 16711622825) (lf 51133398278219) (lf 3440955)) (node (lf 120407060603019) (lf 14430101703) (lf 2040041) (lf 3277173)) (node (lf 434217) (lf 44535523139655) (lf 139104664576181) (lf 113260167282716)))) (node (node (node (node (lf 1006706695) (lf 15704342558) (lf 1006706695) (lf 1006706695)) (lf 7046766601) (lf 53331750395921) (lf 113643749955258445950812216)) (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (lf 32439284441139) (lf 103367511432038939215151126) (lf 3375385)) (node (lf 47832446984211) (lf 68723570860085) (lf 68725987057741) (lf 3440975)) (node (lf 846764701413228684) (lf 15638077641) (lf 1941613) (lf 3441023))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 14027399313) (lf 68727732084829)) (node (node (lf 82209907429036952849072140) (lf 138552827412566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12148170901) (lf 53332287348761) (lf 3195173)) (node (lf 101715094462601) (lf 1515697) (lf 53332555800609) (lf 3473755)) (node (lf 53328528793629) (lf 99740291233316286277107722) (lf 7449960495) (lf 9664503824))) (node (node (node (lf 5033287691) (lf 15033172014) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 133605092909203) (lf 1056887)) (node (node (lf 1812127763) (lf 16242262122) (lf 1812127763) (lf 1812127763)) (lf 11437512781245968695318) (lf 136904298930389) (lf 3244337)) (node (lf 32437539397651) (lf 14228750536) (lf 827491) (lf 3342697)) (node (lf 123705863905425) (lf 7315497035) (lf 134156727763122) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 16912449590) (lf 15944059559947) (lf 15944059559947)) (lf 11142328842871013457958) (lf 16443416787) (lf 3227907)) (node (lf 46731190542357) (lf 33539064487979) (lf 104576584825607806998102042) (lf 3277117)) (node (lf 119857170497674) (lf 963883583378350214) (lf 16712016041) (lf 3375481)) (node (lf 1482915) (lf 44535523106831) (lf 136905641074869) (lf 10469810204)))) (node (node (node (node (lf 4764852231) (lf 376867) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 114912858316945) (lf 136905574121688)) (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (lf 133602810945683) (lf 119311441748119) (lf 3244315)) (node (lf 47832446984199) (lf 11658900734476825231388) (lf 6510338139) (lf 3162451)) (node (lf 18144022421519) (lf 15638012041) (lf 13429788191944442740780) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 1982499) (lf 84122371432583) (lf 84122371432583)) (lf 94569476931722) (lf 50033618231379) (lf 68726792364093)) (node (node (lf 114910844559501) (lf 16242131034) (lf 114910844559501) (lf 114910844559501)) (lf 16443187381) (lf 66526963769417) (lf 3326245)) (node (lf 119309428007061) (lf 103366442483872) (lf 106390194929471084095537184) (lf 3318163)) (node (lf 18143888220177) (lf 129207314784459) (lf 15638077617) (lf 138548129792016))) (node (node (node (lf 9597722763) (lf 16643981358) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 1744981) (lf 1007727)) (node (node (lf 10134659219) (lf 16913416316) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 123709622395033) (lf 3326259)) (node (lf 50029859659795) (lf 12027628456416746422278) (lf 15638225095) (lf 3457387)) (node (lf 319523) (lf 7315628109) (lf 68727597867093) (lf 136349643374616))) (node (node (node (lf 95118293049483) (lf 14630469690) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 16443416725) (lf 3350935)) (node (lf 99516339658901) (lf 67624059232299) (lf 14698561690) (lf 3195205)) (node (lf 51129237069845) (lf 7047028807) (lf 1925227) (lf 3506553)) (node (lf 98967590600866) (lf 100949364644900102929432590) (lf 1117027414004367540) (lf 138548935098396))))) (node (node (node (node (node (lf 1204359) (lf 475166) (lf 1204359) (lf 1204359)) (lf 11342766215) (lf 114363102478478) (lf 7986667575)) (node (node (lf 918828891648401546) (lf 16643981370) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450157) (lf 48934106587159) (lf 3383707)) (node (lf 1237015) (lf 11584825526706189451290) (lf 68725987057755) (lf 3162439)) (node (lf 103914386186389) (lf 7047159881) (lf 109412288176132714901618730) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1335354) (lf 11208302727) (lf 11208302727)) (lf 15637881001) (lf 123709085573265) (lf 8389615723)) (node (node (lf 113809185431687) (lf 138552290541646) (lf 113809185431687) (lf 113809185431687)) (lf 3825639475) (lf 118761685926038) (lf 3408159)) (node (lf 117657878806662) (lf 16980091037) (lf 6376087631) (lf 3408215)) (node (lf 10551960966121102983190) (lf 58829040082955) (lf 139104127639725) (lf 9664053264))) (node (node (node (lf 110512261243017) (lf 16912769148) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 133605092925651) (lf 139104664527037)) (node (node (lf 7674638256168252850316) (lf 16242180192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 31339772796951) (lf 119311441764505) (lf 3408175)) (node (lf 7969822190145161576584) (lf 630857) (lf 15101198496) (lf 3514795)) (node (lf 88521223381137) (lf 129206509461643) (lf 15570960560) (lf 10200924184))) (node (node (node (lf 11476787339) (lf 14362001462) (lf 11476787339) (lf 11476787339)) (lf 61026184060967) (lf 6241853525) (lf 14093889000144529899614)) (node (lf 12013723795) (lf 12416622745) (lf 9150562459341049888920) (lf 3522871)) (node (lf 50031738707979) (lf 14430052551) (lf 15168225446) (lf 3285391)) (node (lf 1400995) (lf 14027432077) (lf 136905641320661) (lf 10469359644)))) (node (node (node (node (lf 1335443) (lf 14630469662) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 53331750412365) (lf 70926620893241)) (node (node (lf 25840603766799) (lf 14630469699) (lf 25840603766799) (lf 25840603766799)) (lf 11879653521) (lf 65426781003799) (lf 3490065)) (node (lf 47832447000599) (lf 11585104749883086422042) (lf 68725718605853) (lf 3342667)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 14027432081) (lf 8255266875)) (node (node (lf 44532435656719) (lf 128657222615126) (lf 44532435656719) (lf 44532435656719)) (lf 7852204085) (lf 53332287348821) (lf 3522847)) (node (lf 88520954929301) (lf 1548473) (lf 6375989279) (lf 3359067)) (node (lf 1318945) (lf 58829979607051) (lf 15906480301) (lf 117657408552976))) (node (node (node (lf 1006739467) (lf 13825065006) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 133604958691475) (lf 16980476092)) (node (node (lf 1543675923) (lf 1982565) (lf 1543675923) (lf 1543675923)) (lf 65424633258007) (lf 136903762043081) (lf 3522863)) (node (lf 17044376608779) (lf 1679561) (lf 1594329250314862626) (lf 3342691)) (node (lf 123705863938193) (lf 1053962173263995018) (lf 133605898215603) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 15704342582) (lf 13624500363) (lf 13624500363)) (lf 61026049810447) (lf 6241820693) (lf 3162371)) (node (lf 14161436819) (lf 16711622809) (lf 104576584825608357357961290) (lf 3473723)) (node (lf 85772310036618) (lf 118211393151111) (lf 1908937) (lf 3309941)) (node (lf 10773348927599370633250) (lf 61028331806795) (lf 134706483601589) (lf 117658213859356)))) (node (node (node (node (lf 2617319431) (lf 1982494) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 53331750363153) (lf 113643749955258445145505848)) (node (node (lf 43432789794827) (lf 16912449603) (lf 43432789794827) (lf 43432789794827)) (lf 32439284424723) (lf 103367511432038939215052822) (lf 3424537)) (node (lf 30238650327047) (lf 33539064438813) (lf 53332555702301) (lf 3457359)) (node (lf 846763051944411276) (lf 14027399305) (lf 68726792478797) (lf 3473791))) (node (node (node (lf 13745036271623) (lf 15033720928) (lf 13745036271623) (lf 13745036271623)) (lf 58827831861259) (lf 15101206673) (lf 68727329366109)) (node (node (lf 97316511015053) (lf 123159932829786) (lf 97316511015053) (lf 97316511015053)) (lf 16443154611) (lf 66526426882073) (lf 3227941)) (node (lf 119309428007063) (lf 1515681) (lf 53332555735073) (lf 3490139)) (node (lf 18144022437905) (lf 120410416455883) (lf 7449731119) (lf 128652524994576))) (node (node (node (lf 2885902347) (lf 827438) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 133605361344659) (lf 1056879)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 11437512781245968597014) (lf 123709622493337) (lf 3309873)) (node (lf 32437539397643) (lf 1630279) (lf 860261) (lf 3359083)) (node (lf 15100813465) (lf 6241787981) (lf 1099011914909499570) (lf 10201374744))) (node (node (node (lf 86321394720907) (lf 548922) (lf 86321394720907) (lf 86321394720907)) (lf 11142328842871013457934) (lf 14295916693) (lf 3260675)) (node (lf 10182981059645553156114) (lf 33539064487963) (lf 120410684874907) (lf 3350935)) (node (lf 1286173) (lf 1646665) (lf 16712016073) (lf 3408249)) (node (lf 1417385) (lf 61028197556295) (lf 139104664330421) (lf 128653330300956)))) (node (node (node (node (lf 4764917767) (lf 1335342) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 123709085573321) (lf 136905574121656)) (node (node (lf 43433863536647) (lf 13825253454) (lf 43433863536647) (lf 43433863536647)) (lf 98968060313746) (lf 119311441649815) (lf 3375389)) (node (lf 84023517438318590189256710) (lf 12685058205) (lf 6510338135) (lf 3277139)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 16980484331) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 1982627) (lf 92919001325703) (lf 92919001325703)) (lf 128654337392778) (lf 50033618214931) (lf 114852675792889672658419804)) (node (node (lf 114910844690577) (lf 136354072559706) (lf 114910844690577) (lf 114910844690577)) (lf 16443220149) (lf 53332287234073) (lf 3211559)) (node (lf 6789122479188201341064) (lf 581699) (lf 106390194929471084095471648) (lf 3375457)) (node (lf 53328528777241) (lf 120410282221707) (lf 15839592656) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 16912449582) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 5973385299) (lf 1007711)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 136904298930329) (lf 3359031)) (node (lf 32437673615371) (lf 12027664485213765386246) (lf 15571108038) (lf 3506539)) (node (lf 352291) (lf 14027432139) (lf 68727597867061) (lf 138548666662936))) (node (node (node (lf 112710479093899) (lf 15033172026) (lf 112710479093899) (lf 112710479093899)) (lf 26941189365777) (lf 1098997070630109332) (lf 3449251)) (node (lf 117108525703317) (lf 67624059232283) (lf 14698496154) (lf 3227973)) (node (lf 51131384602653) (lf 4899528713) (lf 59930564976683) (lf 3539321)) (node (lf 1368103) (lf 100949364644899552838074382) (lf 1135041812513849524) (lf 286750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd52470c4510945 0xe2c20348e38726 0xd5c25148e58816 0x1a963c886a491cf) (w 0x101a474c77b0d91 0x1dec3bc48eb883a 0x23be0b1887e91db 0xd52478c5510abd)) (q (w 0x1e4436244d189a2 0x1de43bd87428d8b 0x23d630a854111e7 0x199a47bc6a50e7d) (w 0x1dd247cc6870f1e 0x1e443c748fb8f22 0x23f6333873f0f1f 0x1e4437448ff8a82))) (q (q (w 0x1e3e3c787748dd3 0x13e247dc8fb0dbd 0xac20449018786 0x238e1ef88e29207) (w 0x108c1aa49058812 0xeec1aa4907883a 0x242e34286ae9213 0x199a347c7470d1d)) (q (w 0x1a143cd490d8f32 0x1aaa357c6af0cce 0x102a487c6cb0ed2 0xd5c204491186ae) (w 0x24561ab84929227 0x21f248bc1230951 0x6a248cc62d0c5e 0x180c428491b82c6)))) (q (q (q (w 0x181c439491d90ba 0x1814433491f8c06 0x102a48fc91f1166 0x148c4074905920a) (w 0x14a440849218a3a 0x9da490c921116e 0x200c4038923846a 0x1b663c086d8924b)) (q (w 0xa660f782990d66 0x1902493c2bd0c01 0x24a633485df062a 0x24ae1c583930951) (w 0x9ec496c90f0351 0x6aa17ec2fd05fe 0xa7a17fc1b90216 0x167c2df492f8562))) (q (q (w 0x1fb41e187f69263 0x15b42e049338fe2 0x24de23988e2926b 0x13fc27e85450a8e) (w 0x24ee26986229273 0x152249ec3271111 0x15dc30e493f884a 0x250e41780109283)) (q (w 0x1d124a2c3271035 0x1da438b49478e8e 0x1c663a387188e2f 0x19fc37149498d9a) (w 0x252e47b853e8cff 0x1cba4a6c525101d 0x253e39f872f8f22 0x254643e86291111))))) (q (q (q (q (w 0x1baa4a9c6830de1 0x255e35389558f12 0x424a9c9530e6d 0x211c00848339066) (w 0x256e41b801092b3 0x1c12413c8270021 0x257635e834d0cfa 0x199a4afc36d0809)) (q (w 0x10642a347958f2a 0x137426b835512c3 0xedc27f49638a8a 0x134626384d092cb) (w 0x5c2340c6810d95 0xd520b8c1730016 0x14b444c41738832 0x14ac40646cb9016))) (q (q (w 0x1b7a365c6cb0a5e 0x23ec16b49678f22 0x25ae149830a92d3 0x1ab416b86830dc9) (w 0x1ca63bd872892db 0x25c624b896f8d52 0x1dd44b9c7910e49 0x25de33f86a892eb)) (q (w 0x25e6452860510c9 0x1b3a411c8230021 0x12cc43946cf8d0a 0x1cfa4bdc86b10ce) (w 0x1e243c3497d92e6 0x1ab634186ac92ff 0x14fa4c0c4d30c41 0x7f2341c6830e8a)))) (q (q (q (w 0x1bec1a64745905e 0x211e42381fc905f 0x260e40686031031 0x261626684df123d) (w 0x20144c3c6051031 0x7bc33e86bc9313 0x1af62f286208cfb 0x262e296851f1021)) (q (w 0x263643586051191 0x1b824c7c0eb0021 0x17942e9499192aa 0x26562a8858e9327) (w 0x1cfc388c7910e21 0x26663c48730932f 0x19a440d499b8e4e 0x267e4bb81a4933b))) (q (q (w 0x18724d0c36d0811 0x1c5c35549a38bca 0x23224d3c3fd134b 0x20624d4c66b0cd2) (w 0x17124d5c8110cda 0x19b443949ad8b56 0x23a437149af90d6 0x213c4d381aa8dc7)) (q (w 0x14b442848e99006 0x1a405449a79006 0x6aa4d8c409080a 0x18c445d49b392e2) (w 0x214248cc9191106 0x200a4dac8031366 0x20324dbc84f0a5e 0x14a4454494d929a)))))) (q (q (q (q (q (w 0x13e24a6c94d0a5a 0x16cc40a49b9878a 0x14bc45249bb9016 0x14b445949bd9032) (w 0x207c00849bf9032 0x20ae41580109383 0x262c45585231019 0x270e15a81049317)) (q (w 0x20de41b85231001 0x271613c890f0355 0x129a4e3c5af0b7d 0x171a224c4c70892) (w 0x1e624e4c217043a 0x1abc0d547998e8e 0xe4c1cc85c69397 0x2144259885c939b))) (q (q (w 0x21542da88c4939f 0x232c28788b693a3 0x15bc1cf49d38fe6 0x1e443ab49d58842) (w 0x275e1b884088eaf 0x276618d82350619 0x276e0fb81fb05e5 0x277603080670181)) (q (w 0x1b824efc4450949 0x1dd430b49e18f12 0x2796374877493c7 0x17124f3c40d0811) (w 0x27ae2ca89e9881a 0x184c31f897f0eed 0x27be37182d293db 0x19ba371c6e304f5)))) (q (q (q (w 0xc35989f18f02 0x15a430949f383de 0x27de260861493eb 0x1f524fcc23504f5) (w 0xe6c02449fb85c6 0x19c433780028737 0x1a1c36f82d48cdf 0x1022338c7750526)) (q (w 0x176c32046878066 0xb5c47d86168dbf 0x27f63c486c691f7 0x8d442e46eb8dd6) (w 0x10841aa49ff910e 0x1a1634286f29403 0x27da379c2e30c29 0xf0c20549f785c6))) (q (q (w 0x17141ca84389407 0x167c2c744398b82 0x1484291880a940b 0x22742978810940f) (w 0x24841e18a07940e 0x282e2cf86489413 0x28363e085230fa9 0x283e43585231009)) (q (w 0xb5241bc8370021 0x267e171810b133e 0x129626881210949 0xc22508c5db0c99) (w 0x1da43ae4a139322 0x192250bc6ef142b 0x161250cc64f057e 0x1e243ac4a1b846a))))) (q (q (q (q (w 0xc3450b8582943b 0x287e14580c0942f 0x193a510c4210811 0x1a141844a238b2a) (w 0x289e2b785be944b 0x16023acc9fd0eb1 0x16542df49fd8b2a 0x1c763c0871c9453)) (q (w 0x10942a14a2b8df6 0x28be2b48616945b 0x1022518c1ff05ad 0x11442804a3386c6) (w 0x28de1b6840a946b 0x28e601880350955 0xd5251dc3610809 0x11e41aa4a3d876e))) (q (q (w 0x130c2648354947f 0x290e1b784aa9483 0xd52522c4250b89 0xe341aa4a4789b6) (w 0x27864f087309493 0x285a525c4b70c29 0x128a50bc6650cbe 0x28542c24a4d8802)) (q (w 0x5ce20f8172949f 0x4220fc4250809 0x27c437d47c58f8a 0x27ca37dc34d0006) (w 0x18024f8c295052e 0x7c40084a51857e 0x294e218835483e3 0xd3c1a984e70a89)))) (q (q (q (w 0x25764ae81ee94ab 0x295e2a383930a89 0x214252cc4790c91 0xc2a295c84f0a56) (w 0x14944294a5b8d0a 0x1144253452590a2 0x297e1de84fe94bb 0x13f248bc4d1122d)) (q (w 0xf0c2024a618896 0x12ac1c684a694c7 0x212404787a894cb 0x69c4b7849494cf) (w 0x14f2534c65f0cb6 0x29b60d38a6b91ee 0x5ba4fbc60513ed 0x4340d34a6f81d6))) (q (q (w 0x1e243534a718a5a 0x764216854694e7 0x199c3c7861494eb 0x23f647e853c94ef) (w 0x13bc53cc9990f25 0xe2c2b24a7b8cce 0x15442e84a7d872a 0x2a064ab830c94ff)) (q (w 0xf32541c25d0c91 0x2a1627e84f900da 0x2a1e16a89770355 0x17442b485db0c21) (w 0xa342e04a898abe 0xa41c8804a9517 0x2a362b685c68097 0x2a3e24b897d0a81))))))) (q (q (q (q (q (q (w 0x1cc2548c163034d 0x13cc548873194e6 0x10f437d4a7382c6 0x135c1aa4a93887e) (w 0x13545234a9589ba 0x294e2158a52948f 0x18b41d4815309e5 0x1d743b48734952f)) (q (w 0x1d761d4858709de 0x27342e085af06a9 0x2a6647b85408ed3 0x2442098a9b8352) (w 0x2a7e0a881a6953b 0x29c408684b512e1 0x1e740d987be9543 0x2a961b684aa9547))) (q (q (w 0x2a9e314850709e5 0x2aa6204802d1361 0x2aae0368065080d 0x253e278894f0a79) (w 0xecc33d86f70e1d 0x16942c643b38006 0x214a556c3b90e1f 0x2abe314885b08a2)) (q (w 0x7f2558c2170b8d 0xfe2559c5ef0b46 0xb5255ac541132e 0x167c42f4ab792ee) (w 0x25bc0d54ab98cd2 0x2a640d34abb892a 0x25c64b881a69533 0x15c42b04abd8236)))) (q (q (q (w 0x2b062088540957f 0x1f1a561c4370f4d 0x1e643954ac58372 0x199a3ccc4970cce) (w 0x141c47e47938f26 0x1c16382834c958f 0x4a40d781430f8d 0x185429e849705b6)) (q (w 0x1e243bb87410e4e 0x217c283863f0f0e 0x176c23c85eb08fa 0x7f41038abe8253) (w 0x1e1e0fb8ab28eef 0x15442e885ef0eee 0x2b1e3148ac69567 0x1caa564c1d712c5))) (q (q (w 0x46c3cc472b8e8e 0xa7c005823c8f33 0x2b3620683f89597 0xc3c567c6850f35) (w 0x23dc0d34ad18cce 0x1b9e37c86e695a7 0x2b5633382d50f36 0x129a56bc10f05c6)) (q (w 0x101256cc4a30066 0x102a56dc407005e 0x2b76521836f0056 0xc2a52dc16314b5) (w 0x39c14f4adf8636 0x11e42f7881f094e 0x2b862a885d10bb2 0x41c3c686e705b1))))) (q (q (q (q (w 0x273c28381290c7e 0x7fc516884910aa 0x157c2b0835706ea 0x14943c381fd0ae2) (w 0x18a45708851123a 0x207c559859510a6 0xa4c23c85ef0bb6 0x217c2f3885d0bb2)) (q (w 0x4a62a885d10bd6 0x298427c806d131d 0x154455985d90252 0x179c53f4129903e) (w 0x4a60948ab910ba 0x150a3c3c0670479 0xadc565478d8996 0x15442e885d90b26))) (q (q (w 0x4a41aa83e10b52 0x46c4014129903e 0x1e443928495131f 0x103429d873f1092) (w 0x1c96283866b0a3a 0x1e9c3c8c1bb1005 0x2ae608d81a69567 0x1f9a565c3e50a85)) (q (w 0x2b860d781b50322 0x178c381873d0edd 0x8643114ae3869a 0x164a572c5750ac2) (w 0x1bfc1a64ae7847a 0x158401a83748dff 0x1872575c55f15d3 0x1e1c2034aed8ada)))) (q (q (q (w 0x154400883c70b26 0x2bbe01684088f0f 0x1e1c578c3710ace 0xf2c57347878aa2) (w 0xdd4104856695cf 0x2bac2b88ae7000a 0x273c3924ae78aa2 0x207c516878710aa)) (q (w 0x21442cf885f0b46 0x214c5768ae7123a 0x112c223847308ea 0x168c2d08355089e) (w 0x4a6094843b103e 0x1922392c1631005 0x2b1440147878bca 0x207c0088121158b))) (q (q (w 0x2bce0b1830e95cf 0xef427c4af59096 0x2be62ed863e95ef 0x14ea57dc16309e5) (w 0xd3257ec49712fa 0x14a433347038e06 0x1e3c30b4aff8c52 0x18023c7c2e315fe)) (q (w 0x2bfe2e885d9056e 0x2441fd89970a7d 0x2c0e0b1884a9603 0x110c515ca2b0699) (w 0x2c1e14887a6960b 0x13643104b098376 0x2c363a387369617 0xb52567cacf0ccd)))))) (q (q (q (q (q (w 0x6e44014b0f8236 0xa4c1168af49623 0x11fa57ac6291006 0x1bc1e54b1381fe) (w 0xc2a58ac58f0b1a 0x17ac3244acf959e 0x141c324885e962f 0x2c6e08d88489633)) (q (w 0x29e63338a7909e1 0x8f258ec5690b81 0x3ac14f4b1f849e 0x1bc40f83cb09fa) (w 0xadc1a98479145a 0x2baa590c5d10bb2 0x2bfc3c685430c32 0xd541dc83df0c9e))) (q (q (w 0x1bc58f85d11642 0x4a44ca85510b1a 0x18ac1874b23903e 0x8b4530814b1096) (w 0x15a43084b258526 0x217448e8aeb139e 0x1dec3768b24964f 0x4456c8b270ef2)) (q (w 0x176c40f8a6101d6 0x217c2f384790bb2 0x1bc1e585d10bd6 0x2a9a3bcc85506a6) (w 0x1bc43a387370e4a 0x1c9628e8af51096 0x214a39bc36d0945 0x217c3bc83c30e4a)))) (q (q (q (w 0x17442ec89950bd6 0x4a42a8858d0742 0x217a3bccb2310aa 0xef4429864f0e4a) (w 0x2c8c42a877906aa 0x16340378b1f0742 0x4a44ca85510bb2 0x15b42df4725903e)) (q (w 0xf7c3278aff0ef3 0x1bc58f8b2106aa 0x179442f481f903e 0x2154336866b10ba) (w 0x17442c68725103e 0x1c960948551132a 0x270a40fc0910351 0x79410449c381c2))) (q (q (w 0x154e0f585528413 0xa8a11ec1e70479 0x7a415042a383d2 0xa7e0f4829e8543) (w 0x24ba11fc1e7047d 0x7a458f492f83d2 0x15ae2ab856a95eb 0x24a22f1c55b0bc5)) (q (w 0xcfc1af49298c56 0xed61a083b486bf 0x17821d8c3410761 0x78414d45e18ab6) (w 0x16762ac859c8537 0x110a2cdc5590b35 0xd0c22044438686 0x8e60ef82388883))))) (q (q (q (q (w 0xd72102c1dd0409 0x78c2a7435d867e 0xbfe29182fe8a9f 0x2752224c1210891) (w 0x19b44fb49d586c6 0x2a462948a9093ef 0xa62553c51d154d 0x18ac4ec429983c2)) (q (w 0x29ce3188a7293b3 0x2a3a1d9c3410765 0x148455a4a8f8a3e 0x2a762978a9c956b) (w 0x2a82563c51d158d 0xd0c5494aa18a46 0x147e28f8afc9527 0x253a54cc5231531))) (q (q (w 0x181c3cc494f8a3a 0x2b5e3038ad68f33 0x26d2474c9b711d1 0x243bb49b5934e) (w 0x2bf60db8a908eef 0xa33cc6790005 0x19cc001467b8cf6 0x19d633a80028ce7)) (q (w 0x82001c6770005 0x1a2c02d40218d12 0x19de35981ee80b7 0x7ba344c6b503dd) (w 0x1ae40f7468b8d6e 0x7be35d81ee8d67 0xd32125c6c30495 0x1c041a646b58dfa)))) (q (q (q (w 0x1ade3cd8666869b 0x1a82333c7970ccd 0x1e2402d46a18f12 0x1a5e3bd869680b7) (w 0x1a62010c77b0041 0x1d1c35146998e8e 0x1a6e37c869a8d47 0x1c1a35cc7810e95)) (q (w 0x1e0c33946bb8f02 0x1a263c186888ce7 0x19d235ac7830d69 0x1dcc34546758ee6) (w 0x1b0e3b986fe8d17 0x1aca001c7670005 0x1d9c1a646b38ece 0x1a4e39e8692869b))) (q (q (w 0x19e237cc73d0e41 0x1cf438146798e7a 0x1b7637b86dc8dfb 0x4233dc6f70cf5) (w 0x7d400841e583ca 0x7ae0f5801083eb 0x420f3c1e70021 0x7cc00841e983d2)) (q (w 0x1bde400801083e7 0x4237fc83f0021 0x210c00847018fca 0x1c1e41d80108e07) (w 0x7f2008c7a50021 0x340fe40098012 0x3e00781fc801b 0x7f62aa83450a9d)))))))) (q (q (q (q (q (q (q (w 0x29ca2a7c52d1571 0x18144cf47218a52 0x1d1e0dd8a9c8e7b 0x2a823a5c66b158d) (w 0x14b43cc47678372 0xbf632e82fc8ee7 0xf2a3bdc3570809 0xd542258473145a)) (q (w 0xce42e2478180de 0x1e041ef85470f07 0x15442c68725132a 0xdcc22c47818252) (w 0x1c4a3c4c0ef03d2 0x56456f47139332 0x1e66199864c8f2f 0x7a23cdc66910be))) (q (q (w 0x1b6a3d2c00d0012 0x54c2a746db8cf2 0x174c23a85d88fcb 0x217c334885c9003) (w 0x6a241dc5eb0bce 0x212241fc3ff134a 0x6a440148438c0e 0x29ce03483ce933f)) (q (w 0x157454ec409080a 0x2ae630288489543 0x13d411cc1650471 0x20bc54986c10cde) (w 0x16642cb80530dfa 0x16042c3835b06b2 0x285458683f907f6 0x210c333890d0e2e)))) (q (q (q (w 0x153440e884d10ae 0x2b1e1d4862d0b66 0x129c56c812f0249 0x1922097c0e10a8a) (w 0x199c42f8a1513fa 0x4bc4288843158e 0x11742a1847f081a 0xea431685b30a9a)) (q (w 0x2b5c424412f8baa 0x291c42887c710ba 0xa4c09784c309ae 0x4be31685b30baa) (w 0xfec3d380911005 0x180c3338717086e 0x10343c088590b66 0x24456149fd8a86))) (q (q (w 0xd5c083880311d2 0x27f442884a3094e 0x151442e840d035e 0x4bc23c85e70a86) (w 0x2a14429862d0752 0xd5442c83eb0b66 0x9642d8412f8f02 0x2a84474c5bf0b8e)) (q (w 0x13ac31984251543 0x2b1e19985469587 0x2b0c42f864d084a 0x2b0e097884f0f02) (w 0x151c56fc1d102dd 0x13f44dc80eb084a 0x213c2ea8ac310a6 0x11e45164ac3825e))))) (q (q (q (q (w 0xd54097884f1586 0x1c5c55c8666825f 0x2144251835707f2 0x16cc42983a913fa) (w 0x179c42e884f150a 0x189c23c8543081a 0x4bc2e885eb10be 0x28b43c0885906aa)) (q (w 0xd5409785d108f2 0x1b0411c866e825f 0x90c1ee86fd105e 0x13d4029835b06b2) (w 0xfe42c0858709de 0x1c5c50a8b0d07f6 0x213442b8667121a 0xea42d9862d103a))) (q (q (w 0x8e6576891c80a7 0x14433c815d1005 0xfe427a874d06b6 0x1c5c58681fd07f6) (w 0x2134333890d00a6 0xea42d9862d103a 0x117442c884f0472 0x28b42a1840d10a2)) (q (w 0x111c239847510a6 0xd54097843b0896 0x2a1442940538f02 0x213c2958527088e) (w 0x8e639b89a6825f 0x149622584470a49 0x149411c84c3134d 0xd543c08053025e)))) (q (q (q (w 0x4be2f38aec80a7 0x8e61ad83590df5 0x2a5a292c3711381 0x10ac2a1452b8a1e) (w 0x27f62a685808d83 0x1162360c6c100a5 0x19ec3a74a9781de 0x73c2a34ac383fa)) (q (w 0x2452590c42d163f 0x75c2a349158876 0x14c1a984e70856 0x171c19c85469647) (w 0x10ac5918b258ada 0x2c1c2e34b2380a6 0x1ab42b48afd1653 0x1814085890d0f1e))) (q (q (w 0xf843c189608f1f 0x1e3c2d9884f12be 0x18b440188491096 0x133442e87c70856) (w 0x1e0442c8b230996 0x1b0602986c1095a 0x3400780091381 0x258621d85d48f1f)) (q (w 0x193a57ec42b00a5 0x2bf42a385ab0666 0x1b0602986c110be 0x1e0a58dcb1b1005) (w 0x114427c8b2387c2 0x151c1a981d709ce 0xdcc4e04b2b8a86 0x2cac4294b2d8956)))))) (q (q (q (q (q (w 0x1b0657e80530d82 0x171a57ec3b7080d 0x2c92595c56d0672 0x176c2e84b258856) (w 0x2cc61ef84f8965f 0x1aba599c78d08a2 0x1abe0868a7114d2 0x1b060298b250d81)) (q (w 0x29c642985291005 0x26da592c3730955 0x269c22884f9076e 0x14e02986c114e2) (w 0x2440d982930e79 0x213c3d385d50f8e 0x135c4248b030fce 0x200c212843708e6))) (q (q (w 0x217c2a2864d064e 0x1b0641d86690f36 0x151a39ec4d5025d 0x1cf442e86c10f36) (w 0x1b0602983551076 0x2a144d3c4250a8d 0x1b04429844b0f36 0xd5441d873d10ba)) (q (w 0x1e0a360c0530f02 0x1e06334885f0b56 0x151c3c08b2b10b9 0x14e02986c10856) (w 0x1b0648686ad034d 0x216a3c0c7850c85 0xbb43c7479b80a6 0x1cc4278483b85d2)))) (q (q (q (w 0x2cae2ca85c494e3 0x193259ac5a30b89 0x41c2544b3788ea 0x4340db8aba9673) (w 0x167c58a4abb896e 0x2cf604881aa9677 0x1a2459fc7510ad5 0x2d0e03489c09683)) (q (w 0x244e24b808b1225 0x129c56c80e51381 0x39403689c0968b 0x129c56c84f909fa) (w 0x2aac56d89c0968f 0x275c4e04b4989ee 0x2d3619381929697 0x129a5a7c3a109f1))) (q (q (w 0x168c2e04b518876 0x2d5615f864e96a7 0x40a2fec2bf0bf9 0x2d5e0cc819501be) (w 0x16fa5acc02f0955 0x193a5adc6110ad2 0x1f9a2fec6490bfa 0x14245aec64f064e)) (q (w 0x2cfa5afc5ab10a6 0x59411c4b3f8d6a 0xa4c21d830b0926 0x8dc2a688010ba2) (w 0xc442c2858106aa 0x19342ca85ab1096 0x215c282846d1632 0x16cc2ed881d109a))))) (q (q (q (q (w 0x90c2ce4b198752 0x15343b185870b02 0x104420785d10d86 0x13bc29d843b087a) (w 0x266450e89471632 0x1e4c48686850e52 0x16cc1d486b70f2a 0x176c42f884d10ae)) (q (w 0x2d86193864e9633 0x14243f38b638b56 0x17ac193864c96cb 0x1f9c5b28b6786aa) (w 0xc843c74b698a12 0x2db62d5864896d7 0x212a5b7ca2b0881 0xea453d4b718c62))) (q (q (w 0xfb429d4a7b8b66 0x26644a3849309de 0x1e543c9890d0e52 0x124c1f9853a96e7) (w 0x1ccc4cc87290e82 0x14ec4be84928e67 0x1ccc27783ef07ee 0x741af43ef96e6)) (q (w 0x1cce109856a86bf 0x17124beca770c22 0x2c1e2068413160e 0x200a5aec1b516b9) (w 0x66c4014b039606 0x251c27983fb0a7e 0x1e4c48689990e32 0xe842774b738752)))) (q (q (q (w 0x154421d858d16eb 0x9543274b778e4a 0xf041ef823d0b8a 0x2c545bcc58f0b1a) (w 0x16cc42c85510252 0x111c5894b7b909e 0xd7c1fc4b138bd6 0x19f43b24b7d87f6)) (q (w 0x2e06144878e96ff 0xd7a5c1ca590bf9 0x1ad41fd83f90e12 0x116a1afc4bd0a66) (w 0x2e1625484a301d2 0x157a2cdc7630b35 0x2e261b38b878ade 0x2c525c5c3670abd))) (q (q (w 0x1c7c2204b8d869e 0x13cc1a6880302ba 0x1e4c5b98999081e 0x215c2d983a914f6) (w 0x15445c44b73909a 0x2e4606d8440971f 0x216c5c9cb8f0251 0x12e45b98859172b)) (q (w 0x16fa5cbc4bd0966 0x17025ccc38f0716 0x8f25cdc5c5072a 0xf7c2e28b9d849a) (w 0x15442c68b150782 0x2dcc42c8b97132a 0x12cc25e84eb07d6 0x217442d89cf0972))))))) (q (q (q (q (q (q (w 0x110437c874c96e7 0x13bc2c080db03fa 0x1e143978757154e 0x2e4427746f98c7e) (w 0x2c1c5be4b91954e 0x1c7c5c887350e2e 0x165c35a834d0e12 0xea442688570df2)) (q (w 0x217455c8b729723 0x15445c68b7696e7 0xa442e34b8d89d6 0x18fc2d5885e972f) (w 0x165422e846306aa 0x10442078b6f1712 0x160429d80db0a9a 0x28744bf894709e6))) (q (q (w 0x29ec3c9890d1332 0x2e5442c85b30752 0x120442688570b2a 0xb401380c2972b) (w 0x104c0d785670f4e 0x270429d853d06e6 0xf041f183df0e82 0x15445bb858d1332)) (q (w 0x1c94223845506aa 0x2e3c42d8b73172a 0x118c5ad4b9f90b6 0x1034208840f16de) (w 0x251c279853b01b6 0x1e4c48688ed1332 0x16cc1d48a7b0f2a 0x12045ca8b9f10b2)))) (q (q (q (w 0x2dcc42e884d10ae 0x2e562a88afe96b7 0x216c2cf812906a2 0x2d6c42883ef0876) (w 0x641ff4b9f96e6 0x2a4c5d0c35b092e 0x14ec02b8411081e 0x1c644a384f30b0a)) (q (w 0x24343948999143a 0x16cc1d487950f26 0x215c2ca8b9f10b2 0x2d6c42883ef103a) (w 0x154458a4b9f96e6 0x13ac1f58725069e 0x2e8e1f7843b10b6 0x15c5d2c1fd0b0d))) (q (q (w 0x20bc3a68ba10cde 0x14ec208840f0dfa 0x287438c894709e6 0x1e4c48687291332) (w 0x21642d983a90f2a 0x10fc21e8b9f1746 0x215c5ad885107de 0x10fe5b9881d109a)) (q (w 0x1c24220834916f9 0x36c00186730e3e 0x13cc2778051003a 0x1c4439783f907f6) (w 0x1712220c53b0e7e 0x2ae421f4b5b8522 0x1c641af443f90ba 0x21642d983a9121a))))) (q (q (q (q (w 0x12cc283885f0b3e 0x140c282884d10ae 0x2dce2a8858c86bf 0x14243f3835f16c1) (w 0x10fc42e850710be 0x178a1afc85d1572 0x1742157c617055e 0x2e245b44b9f888e)) (q (w 0x21641d485810a9a 0x141c42f85951726 0x1f9c3c98a1d16c2 0x2da6283885f0a12) (w 0x2dec5d1cb8f10b1 0x13ac1f58b690b66 0x10fc283885f10b6 0x2dee2f58b9e96d3))) (q (q (w 0x2c9a157c2af0c21 0x1d3437e83771632 0xea42c0854d03fa 0x215c2ca859f10b2) (w 0x140c28283eb109a 0x214442d850710be 0x23b421f835f16d2 0x2d843c98a1d0f2a)) (q (w 0x141c42f85090fce 0x154459d435f887e 0x2d941af85b310b2 0x217c42d84eb07d6) (w 0x217455c843f0a0e 0x10fe2f685d286bf 0xfac2cf85ab1509 0xf5c1e983f89633)))) (q (q (q (w 0x15400c867a96d3 0x29da5cfc3fd07f2 0x15ac0f682130bc6 0x1bf43a8876f055e) (w 0x7b63ca88ed0d6a 0xd5c1f689fd0abd 0xd5424989fd8ade 0x215c0f6845d08c2)) (q (w 0x28743ca8729109a 0x167c2d588590f26 0x23c25d3c5950c66 0x15bc4748b95122a) (w 0x110a48ac34f06a2 0x2ea6249849701ae 0x4a442c858107da 0x165442d81fd122a))) (q (q (w 0x20bc3a6871d081a 0x2e9c42f85110dfa 0x213442b8411081e 0x273c428835f10ba) (w 0x1e4c50e87950e52 0x112c58c4ba7923a 0x215c0f6837706aa 0x216c2d58633109a)) (q (w 0x45608a88489633 0x1d4c2c083ad0cf2 0x84c2af856b0a9a 0x18442b7801f06ae) (w 0xd5424a849314ee 0x11741a4846108da 0x1ca440e884d1632 0x1e4c50e879511da)))))) (q (q (q (q (q (w 0x167c42c85ab0b2a 0x2eae0da88029633 0xaba58ccb1910a5 0x1ae42af876b0ad2) (w 0x200a3b5c54d03fa 0xd5c3b5419d833a 0xd2c1e98b690b02 0x18cc2cf88591632)) (q (w 0x1e4c50e879511da 0xd2e48685950e32 0x35c2218b9f0e45 0x1602391c493092e) (w 0x2a242a88859169e 0x28743ca88ed0876 0xd5c42d88530f26 0x4a42b788f09513))) (q (q (w 0x21641d685809633 0x125408a867b1632 0x1c143a681fd1512 0xd5c1ac835b0dfa) (w 0x213442b885b0e46 0x28743ca8729103a 0x165448687190f26 0xd2c42f85150a22)) (q (w 0x21441af885d174e 0x21621a5c91d139e 0xd5c1f68b190b02 0x1d3438e81fd1752) (w 0x215c20886fd105e 0x2e9e42d8595109a 0x1c8e20883590e45 0x25f63ca88ed12f9)))) (q (q (q (w 0x21641d681150cf5 0x6741fd83a116e6 0x25f431b8a89092a 0x2ea41ad8b070a82) (w 0x1d443a6871d03fa 0x1bf4382882f03da 0x216c4a388570d6a 0x1ca448687190e46)) (q (w 0x456426881d0f2a 0x6743b58a890929 0x2da42a083fb06ae 0x14541ee83d707a6) (w 0x1e544768729022a 0x217448689470e32 0x24744e7885106be 0x85c3c741158696))) (q (q (w 0x170419583290aca 0x184432783570ad2 0x11b43f3885f0926 0x454289851108c2) (w 0x1e5439488ed0696 0x273c48e885110ba 0x15c45cc88f0822b 0x17ac1de878f06aa)) (q (w 0x26545b9824f057e 0x6762cf864f0c92 0x27040b683c909fd 0xd441b58aff08ae) (w 0x6742a881291632 0x2ea21a5c5b310b2 0xf761f984111456 0x1c7c39283770699))))) (q (q (q (q (w 0x215c2498ba90876 0x1c92391c85b109a 0x27023b5c3550896 0x2bfc478845706d6) (w 0xef43b583510ade 0xd2c4ca8b7300de 0x67442f85190fce 0x28ae2d988590aa2)) (q (w 0x1cce30887330c29 0x216a35ac6b50ea2 0xd7c42981151456 0x1d461ab88f0822b) (w 0x146e361873b0a35 0x1cee2288b8f0e49 0x28ae2d083bd0b19 0x16cc42c873b10b5))) (q (q (w 0x4541af8a8990a6 0x2eb618f800c960f 0xed25d7c1230955 0xed61fe83f900aa) (w 0x13445d8c3e30185 0x42401487c7038e 0x25c083867b0956 0x1c140d481a70116)) (q (w 0x215c20684110a6e 0x144428a881d109a 0x2ece00985190fce 0x6e41ab8baf0f8d) (w 0x1e9c5d9854107f2 0x200c4e08b450e8e 0xe840a5806d02d6 0x1f9c22884f909fa)))) (q (q (q (w 0x214c42d8baf8a32 0x1adc485811506be 0x2c1c48689470e32 0x2ed614885c89767) (w 0x15a44988a850b56 0x215c37e876f055e 0x2ede42f8853109a 0x13a401481c70185)) (q (w 0x41c1a783e30956 0x6a40d38a850116 0x15a44e088031262 0x11b43f3861102d6) (w 0x1e9c5db845d0a26 0x104420784130a6e 0x14c442e83eb081a 0x13e40368b450296))) (q (q (w 0x216c228885f09fa 0x48c5624b4590a6 0xd5c2558ac595ce 0x1b45a2854107f2) (w 0x114427c84fd0742 0x1c644a38bb310b6 0x1e54486890b11da 0x214c08a8b070d6e)) (q (w 0x2b9e42e8ab906be 0x216c583c451168d 0x4545738b45895a 0x2e0208ac35f10a6) (w 0xa4419e4ae78ae2 0x1ad44ba83dc968f 0x1d524bac40f0822 0x92415682130cfa))))))))) (q (q (q (q (q (q (q (q (w 0x190c30886150e66 0x25cc4bf87750c7e 0x2e5421d84930e4e 0x10441f9897508ba) (w 0x1bc144823c87e7 0x25d64ca8b730b8a 0x25d41a58bab0fcd 0xd7c42985b310b2)) (q (w 0xf7439487430a7a 0x104c3d383f30bba 0x213442b840d081e 0x217c428885d103a) (w 0x24742d98859033a 0xd7c429885b022a 0x84c1bb8b408697 0x18545938249055a))) (q (q (w 0x215c31f86430c22 0xf7648e885d103a 0x15bc5b983bd0ed5 0x2cba1f9c8f11632) (w 0x23b424983dd0876 0x1d043a1897312fe 0xd2c42f853b0e7e 0x154442883eb033a)) (q (w 0x16cc42c83f306ae 0x214c08a891d10b6 0x1774391434b86be 0x15441f983dd06ae) (w 0x2474428885310ba 0xab433e43dd90b6 0x184410987550b32 0x29dc4be863f0c86)))) (q (q (q (w 0x1e4c4bf879511da 0x17745d38b5a87e7 0x215c1ee885907e6 0xd7c42e83eb103a) (w 0x1e54476872910a2 0x10343c9897f143a 0x104c3d3840f0822 0xd2c48689470a76)) (q (w 0x2d1a1eec115123a 0x29dc32182db0622 0xfce0d7879312fe 0x18444bac569172d) (w 0x27f24bec79511da 0x192424983550b2a 0x25f42ed846316da 0x7b40ce845d10b2))) (q (q (w 0x1ca442d884d10ae 0x10343c98a1d0f2a 0x104c3d3840f0822 0x217c48689470a76) (w 0x214448e834b07ba 0x4541af885310ba 0x3ac5628b2c83db 0x2a1427c84fd077e)) (q (w 0x1754228873b0697 0xfcc2ed885b08a2 0x167c5ad43dd91fa 0x118e1b384a287e7) (w 0x176c1f9834b0ba9 0x217c42d845112fa 0x103420987a707ba 0x243447e89470a76))))) (q (q (q (q (w 0x45442e83eb1512 0x4561af885303da 0x7b65ca83510e49 0x45642e8ab90229) (w 0xd7c4298b45139d 0x18ac4254115822a 0x4540ce885f0697 0xe3c2b0419d90b6)) (q (w 0x18bc425435f8ace 0x4540ce885907bb 0x6745b88852833b 0xdcc2544115822a) (w 0xe4c1cc8930833b 0x1cee4a581a687e7 0x27024bec2e305a9 0x151a4fec1230242))) (q (q (w 0x52c4b54a8994a6 0x16fa55cc4fd0baa 0x150c1c683991632 0x2154029835114a6) (w 0x23a2562c85b022a 0x294c5628b198ade 0x216c0298351069e 0x1162562c11510aa)) (q (w 0x1722593c3cb0016 0x43459e4b2d8b2a 0x1ae40fe4b2f8f4e 0x2d061cc8542967b) (w 0x2d1654484c30a89 0x150c5b8c4310f35 0x2e8e2d98ba2974f 0x2d4258cc34f1631)))) (q (q (q (w 0x11442314b51820e 0x764597880288c7 0x45442a890d0d5a 0x15bc4984b2f835e) (w 0x216c52b80529767 0x21625dbc11510aa 0x4125dcc5b31766 0x3760a3814901ba)) (q (w 0x10c45dc8b2f176d 0x132448e8851158a 0x14c5d384dd0f8e 0xf7408a885510b6) (w 0x2b145d383f310b2 0x45442a885b00a6 0xf765a884f0822b 0x2432264ca71034d))) (q (q (w 0xd410444dd8d06 0x12a201ac5610abe 0xd2341c367099e 0x16842c64a7195ca) (w 0x2cbe2bb8354958b 0x2e9e26784c506a9 0x164c2d4806b0479 0x15cc2af45a98b1a)) (q (w 0x2e2e2b98b8a976f 0x2ee62af838d15d5 0x138627084d906a9 0x1e3a5ddc5a10b7d) (w 0xbbc3114bbd843e 0x2f060b584fc977f 0xd5c24d8b4f1569 0x238c2df4ab5895a)))))) (q (q (q (q (q (w 0x1c3e1de870e9787 0x2f160dc810d151d 0x193a1eec3dd034d 0x1e6a5e3c5a70656) (w 0xcac3c74bc986a2 0x2f1c3f34bcb8652 0x10342e34bcd8a12 0x2ed65da87a6979f)) (q (w 0x1c925ddca531775 0x15441c68bb90936 0xfac2b68bd191e2 0x2f5608a885b17a7) (w 0x14f429d8b0913d1 0x2f5e2b6811493d3 0x2e325ecc55114e1 0x2f5c5ec41298252))) (q (q (w 0x2f6e5ea885b022a 0x2f761c6839911e1 0x110420684131651 0x196c330881d109a) (w 0x16bc14485c88883 0xea424084409653 0x2f5c28384ad10b2 0x2f861c98b1897bf)) (q (w 0x2f7c421c84310a1 0x2f7e42a8bdb10be 0x14243268bcb0fcd 0x15b45b2844097c7) (w 0x21641d48481174e 0x2f7c4218115095a 0x1e3a5efc85517b6 0xea42204be58b5e)))) (q (q (q (w 0x110642f850710b2 0x12ec37c85951721 0x12ee28383a9097e 0x12ec25fc2ef0f8d) (w 0x120432d86610882 0x2f5c30e85db0c46 0x210c08a885910be 0x12ee2f28aec8883)) (q (w 0x45442d8bdf0882 0xa7a220cbdb10aa 0x187c2ea82b101d6 0x2e4608581a68df3) (w 0x1e3a5edc3e109f1 0x17243d3828f1652 0x12aa594c40d0826 0x2ad454c8bdf820e))) (q (q (w 0x2ad627e814b095a 0x2ad437c85e91651 0x1f1c40181b90ada 0x2e9c26984fd17b6) (w 0x45442d884308a2 0x1104429866110aa 0x11445ed8ba6956b 0x216c58388429653)) (q (w 0x11062208853156a 0x1d2a55ac3eb17a1 0x2f4c42c85b31622 0x216c08a84d30f8e) (w 0x2f46256844110aa 0x2e9255acab510b5 0x2a4c37e80570e9a 0x2e845538411081e))))) (q (q (q (q (w 0x1cac5868a1d0a76 0x24343c9873f0e32 0x21642d983a911f2 0xfbc21e8bd7156a) (w 0x18a42838bd110a2 0x215440e884d10ae 0x2ed21f7c4ad0882 0x15b429d81c3081a)) (q (w 0x1ab438c8baf11fa 0x16cc47c890d0e7e 0x1c943e388590c4e 0x114426784d31652) (w 0x12b42208855022a 0x2ad642d83ef10a6 0x13e41a98bdb1785 0x2c6c24a4ba1950a))) (q (q (w 0x12b41f58ba10876 0x2434395885110a6 0x2f5442c86270b66 0x217c1f78ab517ae) (w 0x2ca43c343ef8882 0x15b441d861e956b 0x17943c3864d04ba 0x45442d83ef1653)) (q (w 0x18fc2068a2887df 0x18a439f87850a76 0x4a442c4a298a0e 0x1cbc47c85b31746) (w 0x15b457685db1452 0x110442d811507d6 0x2154283862907de 0x10441bd83f88253)))) (q (q (q (w 0x2a9c22f80db16de 0x21641d48a7b0b2e 0x176c31f8595171a 0x1e1438c8b0d0c3a) (w 0x213442b88f9121a 0x110408a885b07d6 0x2154283862907de 0x4a65eb88510252)) (q (w 0x16cc2cbcbd910b1 0x216c5eb812916df 0x2e02094c3ef022a 0x104c2e487a7043e) (w 0x4a442f4b81881a 0xfbc30e81148253 0x216c1f58b8c9743 0x18fc2ca890d161a))) (q (q (w 0x1e145eb8ba10bb6 0x141c220862911f2 0x120c5664b8d90aa 0x18fc2ca8a290b7e) (w 0x29ec28387850c52 0x176c5c688590752 0x23e448687191742 0x215428386290882)) (q (w 0x4a45eb8b6f17ae 0x217c1f7811510b6 0x214c1f78b068253 0x12fa241c85b0252) (w 0x16545c0853b096a 0x188c2ed85e90c7e 0x120c4288bd70c3a 0x216c47c873f0f0a))))))) (q (q (q (q (q (q (w 0xfbc2208855022a 0x15b42cb448390be 0x12c436144bf8b66 0x1d441da87230e1a) (w 0xed642688570afa 0x1d441da85330e45 0x2f6c1ef85be876b 0xd42e584f9150a)) (q (w 0x214c1f5883b03ee 0x2f5c1da86230c3a 0x144428a8b0710a2 0x243438c872b10be) (w 0xfbc42984bf0906 0x21542208129022a 0x204060412990b6 0x171c2d18bbc876b))) (q (q (w 0xd2c09444418b7e 0x16b4325412990be 0xfbc25d81288697 0x174a094c11510b6) (w 0x2e2a1f7c5d1152e 0x110447444838aa2 0x15dc30e86230bd2 0x136c1a78bc914a6)) (q (w 0x454094885b00a6 0x12fc2f28940897f 0x216c094805309b6 0xe843bd4115822a) (w 0x25cc397849309de 0x12fe2d083548253 0x24022cbc36d0abd 0x22c4cf46c388e6)))) (q (q (q (w 0x25061dc83548e47 0xecc385834706b9 0x267a1a3c0d50cf6 0x124c21d85010296) (w 0x101420383570116 0x267e129823c8767 0x12a2514c5f50c41 0x2702481c36f1206)) (q (w 0xd5253dc0a7014a 0x7c1a345f18be2 0xd1e02c8493092a 0x102254bc4751201) (w 0xdb44af89031686 0x41c0d58802959b 0x124c00f835c9687 0x3a4254401f892a))) (q (q (w 0x2b3639b836d159a 0x2e125b7c08b1685 0x101a5c0c35106c2 0xf1c2c98b8b80ce) (w 0x12a44fe87c6971b 0x2b125d0c4ad0982 0x3b45a44ba38772 0xf0c48084ff1693)) (q (w 0x124c3918910974b 0x240427f843b0296 0x23cc29e49118786 0x2dae1928b6a91e7) (w 0x19325d7c11b0355 0x113c1aa4bb596d6 0xdc41b189c10e4a 0x2f0e0168208977b))))) (q (q (q (q (w 0x178637e876f0bc1 0x15925e8c4511201 0x2f043f34bd38ad2 0x29ec22b8803036a) (w 0x2f5e07584fc97ab 0x17425f3c3c7080d 0xee44754be98bce 0x2fae1f085be91d7)) (q (w 0x2fb620d856d12be 0x2fbe08a884f174e 0x126c2024bf19086 0x15925f9c3b90e4a) (w 0x187c1ab82db1462 0x139408785e7092e 0x1c92518c8510f8e 0x2e8c1b1835508e6))) (q (q (w 0x21225fac55111e2 0x25cc3a486e71462 0x2ebc4244a318e7e 0xf8420388030116) (w 0x13641aa841b0b7e 0x14f43a4890b1462 0x2fbc4288115109e 0x136642d856d10aa)) (q (w 0x1e9c518c429172d 0x2fd45f084d90f22 0x216c5f88115109e 0x101226cc56d10aa) (w 0x106c5004bef8772 0x10842bb88e89403 0x108451d4bf186aa 0x2f662b68bd89477)))) (q (q (q (w 0x187431185e90881 0x17a410f8be48883 0x188c2df85c711d2 0x17425f2c56d15da) (w 0x2f645f24bf78896 0x106c0978bf097cb 0x13645fccbd917ca 0x136642d8115109e)) (q (w 0x2f9642e84ad17c9 0x106c210812f06a9 0x216c26c84ad17ca 0x136642e8115109e) (w 0x167c1f98a5906a9 0x2f9610f85c687e7 0x216c42e8b2909b1 0x2704016856689b3))) (q (q (w 0x257c53984089653 0x6ec29e4a7386da 0x266440187a70e82 0x10ec22a84ef14f6) (w 0xedc4fe8853154a 0x257c48283a10776 0x189c1a984ad06da 0xd4c5f984e910b2)) (q (w 0x213c42d8855069e 0x217c26c8609022a 0x2abc5bb885293fb 0x7b45e88b93171e) (w 0x2d0c5524aaf90be 0x22c5578a7308a2 0x242c397836d0812 0x2c4429e87490e7e)))))) (q (q (q (q (q (w 0x21544fe84d10f8e 0x182408a884f10b6 0x25f24fec4ad09b2 0x41c4bec8490c0a) (w 0x1b9c2ea8293154a 0x1d243e3844708f2 0x108429d84d106aa 0x21544fe840d0836)) (q (w 0x136408a884f10b6 0xd4c27149fd895a 0x46c5484aaf869e 0x213c2758aa09687) (w 0x1c8c5a54aa1822a 0x26e427e814b01d6 0x17540f68aa110a6 0x213c23c84730ba2))) (q (q (w 0x138a550c609022a 0x214442d8aa1122a 0x18244fe8aaf123a 0x25cc3a4890b09b2) (w 0x12b442a853d0e7e 0x11cc1cc84e29543 0x29ea0f6c1ed17ea 0x15742048a9d17ae)) (q (w 0x11e423985d50ba2 0x2d2c5f084e29697 0x7b447487910f4e 0x2aca0f6caaf10aa) (w 0x2a825a5c399172e 0x216c08a884f03da 0x7b64fe84d90c12 0x2a864018b1b1521)))) (q (q (q (w 0x52c401854f1091 0x2a844294b7789fa 0x1e44550c84b16ee 0x138c3a484731216) (w 0x10a4210853b0f4e 0x27f442881ed081a 0x4544278855095a 0x28020f6c4d90c12)) (q (w 0x213c39b8acd088e 0x2ca420449fd822a 0x2e341aa8bbd089e 0x2b3639285511746) (w 0x18a4278834709dd 0x1cfc42989730e5e 0x103420d853b0ed6 0x15f4392843b159a))) (q (q (w 0x454427881d109a 0x18244e7891d10a2 0x1dae159829e868f 0x20762d782870b89) (w 0x14f43a4890b1541 0x112c51e83b29543 0x2a8421d812910a6 0x1d2439f890b12e6)) (q (w 0x189c08a884f0a7a 0x2b82094c85f10b2 0x2a742d8816b04be 0x17143f383e101f2) (w 0x29ec4018291036a 0x125a1d9c409080a 0xd5c39f8973131e 0x17444bf8af8931f))))) (q (q (q (q (w 0x125c2ae85950e4e 0x200c58d8b9713d2 0x2fac4744aa186ae 0x189c4c78aa095c3) (w 0x1e443d3885f10b2 0xc4419e498f9092 0x165430b864505b6 0x2e5c14889e90ad2)) (q (w 0x25fc3a187751006 0x124c393872912e6 0xecc1ab898f0876 0x1e4458887a70f8e) (w 0x4544278129035e 0x18244e7891d10a2 0x217c1a388590c4e 0xd1e2b88a8a8253))) (q (q (w 0x214c1d9c43b09f9 0x212c5a184950296 0x21244018b1b0a9e 0x1cfc4b987491216) (w 0x1e44206853b131f 0x213c09484290f4e 0x273c48e8851022a 0x108448a41298c12)) (q (w 0x24564b98115109e 0x200c58d89130355 0x14f448a873e9227 0x273c48e88510c12) (w 0x24564fe81290c12 0x58c27987310359 0x1f1c02289d493d3 0x1e4458880458f4e)))) (q (q (q (w 0x7b44fe8129122a 0x454427885b10aa 0x2c0c391412989b2 0x2dbc255845110a6) (w 0x2e8429e87491216 0x213c204840500d2 0x454427836d022a 0x41c4be87c683db)) (q (w 0xa4c39b8aa509a2 0x17ac22386e70baa 0x106c29f83550e92 0x45442781ed081a) (w 0x273c4c7853c83db 0x18240f68851123a 0x115409084aa83db 0x10a41b6840914f6))) (q (q (w 0x200c2d58b5c922b 0x10a42048bd5153a 0x17142f68ae692fb 0x10a42d58b6d0b7e) (w 0x27f6159864c93ab 0x171c2d6828f0f1e 0x17542e8855d0b7e 0x26645ba4aa18bd6)) (q (w 0x29ec4298727080e 0x10ec227844b0926 0xd5c4ea83551542 0x245442889cf12fa) (w 0x181456688590c5e 0x212c3d388490852 0x7b458887910f8e 0x7b608a884f0c12)))))))) (q (q (q (q (q (q (q (w 0x29941f984511539 0x1d244858b6f0952 0x10140348ba10a7a 0x10841a783610812) (w 0x1c9e08a884f03da 0x27042f6829d0ba9 0x16b44e4802d0f1e 0x24562b785bf0aca)) (q (w 0x1cfc48589731225 0x24744e7853d0e92 0x1084304872710a2 0x1c9e08a884f03da) (w 0x2c445a587910089 0x4a40f684210e4e 0x215408a884f09b2 0x2e8c1aa404590b6))) (q (q (w 0x7b637e876e8253 0x244226cc35713cd 0x1d2439f890b12e6 0x2e9420688550a82) (w 0x1ad2393c115109e 0x1dd42a086110706 0x8dc2c346b58e7e 0x41c4f38a98846f)) (q (w 0x27041b78a430056 0x13f40a5816b1006 0x2c1c22884ad1372 0x45442785190fce) (w 0x217c283885310b6 0x2f023b7c855008a 0x1dbc421491188ae 0x15bc57785649227)))) (q (q (q (w 0x27041aa83710842 0x13f41e283b70896 0x18ec55c491d89fe 0x15b442e86b50bb6) (w 0x1a9c352856512aa 0x10245a48723005a 0x2164313884d10ae 0x27041b8884b0296)) (q (w 0x244c393891d02da 0x144428a876f10a2 0x14643f3885b1222 0x215442f850710a6) (w 0x1ad608a884f008a 0x1ad4206898f0a81 0x21543b788511226 0x1c8e2b685648d6b))) (q (q (w 0x273c08a8bf9109d 0x216c3b786b5095a 0x3a439b46b590aa 0x2a92393c36d0952) (w 0x8f23b7c0ed01ca 0x2f342c6858f078e 0x16ac2fe484b8b3e 0x16b43c745fd86a6)) (q (w 0x2f8c1aa864f0bee 0x1f9c2b8856f1796 0xbc431148578a12 0xd8c5db48598aea) (w 0x25f610b82089227 0x24c24c7c3e506a9 0x2f2c392857b0842 0x167c505864f0b96))))) (q (q (q (q (w 0x213c28487e71096 0x214c35a885b022a 0x2d9a392c855008a 0x4544278a9d06c6) (w 0x1c945b285090fce 0x11435a885310b6 0x10845b3472590aa 0x4544278b650e4a)) (q (w 0x14243f386b510b6 0x1c9642a804510a6 0x13e2425c3e10809 0x273e1db89651692) (w 0x13f42ea80eb0ed5 0x24742108b4893ab 0x2754225845706aa 0x2476324864d0b56))) (q (q (w 0x157c1e285cb1229 0xd8c2b784050812 0x24562f589cf06aa 0x1ad448e85eb1402) (w 0x216c08a884f0e4a 0xd542268bc08d6b 0x10241e28524889b 0x29ec5594525880e)) (q (w 0x32458488028e4b 0x10241e289c10052 0x1e9c0d78429080e 0x216c48887250f22) (w 0x14643f38115109e 0x11442f850710a6 0x2e5a392c8550d6a 0x1e9c2148b5f10ae)))) (q (q (q (w 0x45442788530f22 0x1c9442a80450d6a 0xd8c2268524808b 0x3e45a6444d8812) (w 0x1f1c0d78a7b02d6 0x11345d587e71622 0x4544278429139e 0x1c940228bab0fce)) (q (w 0x215455988550d6a 0x7442a340458d6a 0x149618f818e889b 0x23a235ac9530619) (w 0x1e6c1cc838d14c6 0x2c62392cbc902e6 0xd8420287918786 0x4544278bc902e6))) (q (q (w 0x2a723d3c0450f36 0x150c1cc838d11e2 0x4544278bc902e6 0x11442d8053069e) (w 0x454392884e8fcf 0x11442d8053069e 0x1e9c3f347258fce 0x15dc2208bf08f4f)) (q (w 0x4344da4441869e 0x75c3e38803096e 0xd5c0458851035e 0x2f240b98405080e) (w 0x210c220885d0f22 0x216c3f380530f4e 0x2f240b987250a92 0x14e0228115109e)))))) (q (q (q (q (q (w 0x1f9c42d89151239 0x1145e4817300a6 0x2ed2022c115109e 0x1932029c5790c32) (w 0xa343c78b6b0be6 0x14c2df85c70b5a 0x19342d585f080a7 0x15dc2bc8b6b0c9e)) (q (w 0x1e3c2f98624822b 0x171c2d6828d1076 0x217402981150b7e 0x14e335885f0cda) (w 0x11063278a8b16d5 0x20ec2f8c4790c3d 0x11042d585ad06aa 0x19b442e8393022a))) (q (q (w 0x14e029866b10be 0x1e3c220c5f30c95 0x1704545828716d6 0x16b441d86228c4b) (w 0x217402981150c4a 0x2154335885f0cda 0x217426d879a80a7 0x217c02985430cd2)) (q (w 0x1140298b71008a 0x18960858a86822b 0x1932392c3990f35 0x1e3c42d87918bda) (w 0x171c2d6828d16d6 0x192a392c7250b7e 0x1c942a1478f8bda 0x45608a804500a6)))) (q (q (q (w 0x452392c7190ebd 0x116022805316e2 0x2a12029c6850619 0x291a08ac35508e6) (w 0x15c42e3475f8832 0x1e9e17686228f37 0x16ac32486190b7d 0x20ee23c85fe8fcf)) (q (w 0x13c2421c3e3010d 0x3a40f2484f82b2 0xf0c43748538062 0xdb448f485590d2) (w 0x2176260874a90af 0x191242fc5510b25 0x11cc48249158636 0x2476521836f0952))) (q (q (w 0x19ea4a9c62b10c1 0x2bea4dac15b02be 0x10bc4d649c18c62 0x3c0068822935b) (w 0x27564788870939f 0x27524bec02d12f9 0x21224eac38d0732 0x275453dc86f0b6a)) (q (w 0x273e00489ce93ab 0x2a8623c84730ba1 0x2e8c43285b71091 0x21c42a88aa106aa) (w 0x1d1a4eaca7b13aa 0x15444384a7b82c6 0x2b362a88aa09567 0x13f2573c41b06a9))))) (q (q (q (q (w 0x15b42af85530df2 0x13fc07684f88df3 0x2be64be856095df 0x2bee27381d71511) (w 0x291a4d9c10d1365 0x1712581c4d51776 0x7b41574b078b42 0xabe213854683db)) (q (w 0x30c06382210095 0xc8c18f89ce9613 0x65406f81989623 0x29c052882281bf) (w 0x2d261cc83549653 0x2d2e2a88acd1772 0x21a305c60b0c7d 0x96e0c8819304b6))) (q (q (w 0x2d3617382eb139d 0x2d760a985290351 0x17525afc36306a9 0x15a423c86170ce2) (w 0x159c2b289050aa6 0x41c41b8a390056 0xb8c552876f06da 0x2e9c2688819141a)) (q (w 0x28241db83c509ee 0x281c4c586630cb2 0x13de25685231242 0xac222892b15cd) (w 0x102c032883715ba 0x262c3b7895f06da 0x1f82338c921140e 0x2a42034a098382)))) (q (q (q (w 0x13ec072883695cf 0xdbc053840896cb 0x128c27b8a0e96cf 0x2b745b244f79316) (w 0x2b764908a071316 0xf14205806509f5 0x1c36345870c89f7 0x2d9625188530951)) (q (w 0x205c22884f709f9 0x281c1b688111242 0x19c427f44f79316 0x23ea27bc4f71242) (w 0x157c2b3856903fe 0x15943ba8a2e8ce3 0x7a416a8a3912ce 0x154c2ea829301ce))) (q (q (w 0x283446482e30ce2 0x19642638479098a 0x12b408389010cc6 0xdb439b84fb141e) (w 0x2a9449084f70a46 0x25a247dca071316 0x1594171861503fe 0xd545d383991192)) (q (w 0x28d42ea83b70bb6 0x12b408386630cb2 0x2834073876f141e 0x241401588370242) (w 0xdb439b84fb11f6 0x2a9449084f70a46 0x2b7241bca071316 0x157c1cc8355076e))))))) (q (q (q (q (q (q (w 0x13ec47d88370aa6 0xdb455287371202 0x20de4908a071316 0x248441b8451118d) (w 0x13de27b85231316 0xa7a41bc0e703d1 0x17642e888fb856e 0x102449b84a89243)) (q (w 0x25a62cc8640926f 0x17624c5c4510bb1 0x281e22885d1056e 0x1144503829f0bb1) (w 0x159c10e8208941b 0x1bac1864a0f8abe 0x290c23984a88dd7 0x15342c3436f86de))) (q (q (w 0x164c4cf858c945f 0x1d663ac8584946b 0x159a51cc3990ac9 0xdb45074add86da) (w 0x28dc49b8aa496d7 0xdb42b2493786da 0xb4017856696db 0x2dbe1b384a8805b)) (q (w 0x27ce117823313e5 0xd521b2c3651441 0x2cdc27e4a2194c2 0x2dc62b68560966f) (w 0xd453882190be1 0xc5418445f18ac2 0xd8c51c4b75852a 0x2dde4e684be9473)))) (q (q (q (w 0x13dc2a2875f0a8d 0x2e3e4978620971b 0x2d264978b490c3d 0x174c2e880ef171e) (w 0x1dac3254b938bca 0x2a845c94ba18b4a 0x17440778ba1171e 0x2d225c9c5e50ba6)) (q (w 0x2a842e985d101de 0x163c1f085929693 0x16341e0823c9743 0x2e8414f81fb0b42) (w 0x174c2e880ef1692 0x24c05087a09693 0x202c04787ac974b 0x2844e54bab974a))) (q (q (w 0x46c3038494976b 0x202c0a887ec976f 0x146429e4bbb90f2 0x2f062d1858e977b) (w 0x2f2643486071151 0xf2c0028375141d 0x3bc5a48b8e9797 0x1ada5a4c5d30ba2)) (q (w 0x2437f4a25944a 0x244134b8f801a 0x1bda5e6c00f001a 0x2f460078009001a) (w 0x2f562e98801124d 0x17042e383e50b61 0x23ce479861497c3 0x159a5f1c35f06e9))))) (q (q (q (q (w 0x15442b04beb8aa2 0x2fce1ab856697e3 0x1ff22fdc64f0bf5 0x171a5fac5070a12) (w 0x14243f54bf994a6 0x1c441fd4bfb90fe 0x2ff62cf85c08e23 0x19f45ffc74f03f9)) (q (w 0xfe61d483f89803 0x300e2a383e70331 0x2302602c3e11481 0x2fd65fa87f10a32) (w 0xe8e1d583a31525 0x274a4b0c5db12c1 0x2b6409249d397ea 0x10cc1aa4bf5894e))) (q (q (w 0x94c5e84433885a 0x29405386f6980f 0x302e55085429813 0x15842af838b1391) (w 0x7642a44c0d8af6 0xd445298b18981f 0x86410b833c9823 0x305640083549827)) (q (w 0x282e2cf8b551415 0x2d5640a862f100d 0x193a60bc5ad144d 0x1b40b74c19864a) (w 0x30662d68c189837 0x187a427c631109d 0x137260ec5f305d2 0x15e43d34c1f881a)))) (q (q (q (w 0x187c2f288168f4f 0x150a610c57905da 0x30845e84c2394a6 0x187a60ec56d183a) (w 0xea44074c2185da 0x309e1d484f2984b 0x2bd2614c43506a9 0x30ae4ca8b7300de)) (q (w 0x203a616c2350b05 0x2c51a4c2f8a0e 0x17a4619c29f1863 0x30d62a885d10bb2) (w 0xd8c2a88acd0251 0x15442f38128986f 0x4a61b18c3715da 0x64261bc5511745))) (q (q (w 0x1e5c29e87e1035e 0x1cb44b986850e7e 0x204428384b30926 0x18c440d8669145a) (w 0x1f8418881969873 0x201c2cf8c389877 0x2dcc2c9806b00c2 0x203c4a686f7078e)) (q (w 0x10ec2258477089e 0x20041498acd101a 0x1544619444f8aa2 0x1e5c4f286109867) (w 0x65c01a87e10ad2 0x8f457a81f704a2 0x201c31486690526 0x15c455885608f2f)))))) (q (q (w 0x12cc3cb8bc117a2 0x3ac1e38a2d1022 0x30cc20083c70dee 0x11f42f5880f1036) (w 0x174448085db0bde 0xd545668801089e 0x4a440c8983186e 0xdb41b88363101a)) (w 0x94c3570aa2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,6937391257021265415811213686325320),(16,127242025229758921382625287),(22,15167774855),(26,15571108008),(34,770094),(37,109412682498185),(41,15975429839976319500314),(45,126033247002113479417102347),(110,534854176828936409132123234440),(111,846764701413171340),(138,8634062634125302005960),(148,1094503915960459294),(151,136905506881749),(184,14631010459),(185,123709286916303),(206,118761685434503),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,4192714342501109069515531197592107008643366978),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(254,2900067),(258,1324087979945549830),(260,11275657350),(283,896305464738879200474060775435),(284,16617114724944771795730637837180223498),(286,11544125578),(287,15704875146),(293,124523344187269095199424524),(301,61661120465599488792330378),(332,30225137972940911122120722),(333,1378133375302656018),(335,12081062034),(336,16241819827),(337,16241811602),(343,123708950970513),(382,2494969132414836790251060939972622),(383,10551974489564368805902),(419,1933481),(421,139104597016749),(422,14794739153262386675778),(430,1468216364308684806),(431,15168250022),(434,113812943519879),(439,968391031765778567),(461,977373487780929670),(465,2028466291749516073564784185065478),(472,12175256455500821782538),(473,14698102867),(474,53199119357155448965939336),(494,470998320100960969657126193392027997298714),(503,9003105606939157643476),(505,139103993274572),(508,826977195650700046106884694086),(527,123708951314630),(537,123709286916241),(540,8707872122370828664976),(543,1139544311555596466),(544,1139547610761625781),(545,1522266157712302098),(548,118211795427475),(550,15101198493),(561,1094495120471548105),(577,1121529913650372809),(594,7933045819780329840787),(605,139104933011672),(607,130307900211400),(612,2474686732181540971083895559897110),(616,119311441690777),(620,113808983597127),(622,2596450522304369846280947382222880),(624,136903761952921),(635,1835103),(637,986403781008212107),(653,2515266406971510306941989988876316),(655,2596440612436530886939045735743510),(658,6678442016945235722380),(661,856692290065372727563801321501),(679,10551929453568162258970),(681,16242262243),(693,197919140020264),(715,127558517186767),(717,1783485382936592428),(718,1639378441399271468),(724,1058470171004977307),(752,297140974198442152776033648692),(753,1675407238955171892),(760,136904768766165),(765,9150688575525389566132),(766,139104865894605),(773,7707632599821125231956412091564121),(786,2393557082885273603167948818817038),(819,15643415502336132235358),(823,14351864145614343323654),(824,4584314833370925397608048445808662),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,3449143),(832,3481903),(833,136903627710614),(834,3547451),(835,936862532081139847),(836,14499591230488700059682),(837,14647165183078376472610),(839,3514641),(841,3318039),(843,3449113),(844,3514649),(845,3547417),(848,3416349),(849,3514653),(850,3383583),(854,3514655),(855,174244180207756136531020662588514152693785),(857,14794739135668052885538),(858,12802589859298276622362),(859,15938563407515485061214),(860,3187043),(861,3187015),(862,1139547611231617208),(864,2596450522304369832736059545567254),(865,1058466323519676623),(866,3383599),(869,14362984543),(871,3547439),(876,3186995),(877,11326598117525976858630),(878,3350835),(879,114856992344515369245704252),(881,11474370235647693996046),(883,3547447),(884,3383611),(885,11179276380811836080154),(889,930969599633477189229053665305),(891,80273610948638),(892,9187577555673994117318),(893,2028448957264014187361744988487686),(894,14942313105852063088706),(895,133050705985670),(896,702641815480746012),(897,1116972981198831736),(898,15052993570294320398402),(899,1053922586415644778),(902,12212194965348715659298),(903,1139539913509396685),(904,124825649582289029129912334),(905,2842959),(907,3481935),(908,3514703),(910,3187027),(912,27808651491856696322809878),(913,16711729318),(914,2974031),(915,118761685901459),(916,3449175),(917,3514711),(919,3383643),(920,2842911),(921,931039717589282766653393403976),(923,118761685926095),(925,2596388618048186500197491214073878),(926,136905506955477),(930,963869287847886934),(931,38689205292378633242099729),(933,37783285790007848596078624),(936,133606435258439),(939,3383659),(940,91580632336817484934496298),(942,20272958265725159303583896166506029098),(943,1121520016837714127),(947,35666890738833512875638809),(948,1044954424790089901),(949,12685041810),(951,118211392790675),(953,316949526353235657380768178207),(955,124256894943367),(956,16712040656),(957,114363102478407),(960,124524082349806706055938108),(961,15839396001),(963,139104933011692),(964,8043735295270199910538),(966,136904298914000),(967,1139544312226742453),(968,139104529907893),(969,15348267597156779409502),(970,15495841549746455822430),(972,16980541601),(973,13960085673),(978,810746350761476242),(979,16711876777),(994,684627416971264024),(1010,86441553801710807428620317),(1011,1139547609486721229),(1024,133605831123122),(1038,13960323245),(1039,86441664446133808216096785),(1041,80273610948662),(1043,80273610948666),(1045,927821796849270862),(1047,14315123807345938333762),(1049,981864992377716826),(1051,98416425255046),(1053,1135041812513890484),(1055,2231297813008084768907282073468942),(1057,914325292021031050),(1059,1135006073687965820),(1061,1067467474789310662),(1063,104575551798932480008347677),(1065,116009685147786),(1066,932356730410188854),(1067,136353335009399),(1068,136903694557337),(1070,309521584181315461944201969689),(1071,133606435012778),(1136,1094495120471548102),(1137,119311240405195),(1138,113813011112078),(1139,118761685925959),(1140,1135035764528775372),(1141,1058459725644046478),(1142,3449209),(1143,1008859099196284955),(1144,133606435258566),(1145,21270102396309607517792518952217673760),(1146,21270102396309607517792516752657547296),(1147,2892063),(1148,15237587132714522099806),(1149,16443138194),(1150,2596450522304369846280947382288416),(1151,2596450522304369846280947113787424),(1152,129207314825423),(1153,972895730972352647),(1154,977397681265098894),(1155,116562259992721),(1156,954876934080757899),(1157,3547423),(1158,15790989454925808648286),(1159,2482463),(1160,133605360902291),(1161,136904365957321),(1162,940873120095352194018654511133),(1163,968386083359498375),(1164,15705260155),(1165,86441664500191847218667534),(1166,968387729405624455),(1167,16644751479),(1168,133605831098514),(1169,91277958146518317734944782),(1170,11142328875306673487886),(1171,1135043461982617785),(1172,14020088512500382261301),(1173,118211527385238),(1174,11179150264627227738126),(1175,12416606354),(1176,139103993397456),(1177,7490080713748104462364),(1178,16712040624),(1179,118211392749710),(1180,123709756276890),(1181,1121523864993988761),(1182,103914385932346),(1183,123709555335328),(1184,1058462474557808840),(1185,963850593868234838),(1186,103914385932318),(1187,3514721),(1188,2744623),(1189,86745150360733360006496288),(1190,14631485535),(1191,2596450515956845183492593700569114),(1192,138553095839802),(1193,8389615670),(1194,3416379),(1195,2580767),(1196,1134987379708313724),(1197,1008886590141939808),(1198,2028448957264014187371642338213922),(1199,118211460325578),(1200,133602609111123),(1201,123708950970521),(1202,120410416455834),(1203,3383607),(1204,940873120095352198417707663405),(1205,11585361489697134043162),(1206,10588962553855329222678),(1207,2810143),(1208,2393557092557860841777692175187990),(1209,3383639),(1210,13959831657),(1211,2547999),(1212,136353267245134),(1213,1117015867252219958),(1214,11879637135),(1215,3416445),(1216,1121530462063755417),(1217,136353804115998),(1218,123709622001783),(1219,136347428249630),(1220,16643973150),(1221,1094498968963571890),(1222,136354475204704),(1223,130306356682952),(1224,2580791),(1225,1139547611231699122),(1226,133606502391978),(1227,2892111),(1228,3416411),(1229,2842967),(1230,138547123134494),(1231,15906201738),(1232,118211460325518),(1233,1139547611231748312),(1234,2744607),(1235,15101190304),(1236,136354475286653),(1237,136354475286558),(1238,139101979672721),(1239,136354475286582),(1240,936862535235272838),(1241,2393557092557860841777692175179790),(1242,123615100291544634567647238),(1243,13825204270),(1244,120410617798795),(1245,128656685785118),(1246,136353267253343),(1247,136353804124255),(1248,104575551798932479471476767),(1249,116560246309013),(1250,2231297803637913398598737577820174),(1251,127557309145261),(1252,13960028327),(1253,2596450522304369832736059545534478),(1254,14564270256),(1255,98967590600758),(1256,128657893744736),(1257,1135030266030686301),(1258,14563532854),(1259,114363101986951),(1260,94905289007684416478355482),(1261,136351858401432),(1262,6494024117452704669832),(1263,8080646800016091431062),(1264,2842935),(1265,124524082331790107717861432),(1267,113812742193233),(1268,2474686732181540935069941947875342),(1269,11812053073),(1270,21270183535853054370894114311654572088),(1271,11179258364214034972710),(1272,16616688732438838669006218255830958086),(1273,16616688732437931827063051094646210566),(1274,113647623803040771750133816),(1275,13872496542762679066649),(1276,91277958146518317667762190),(1277,8264825958692135837751),(1278,139104596959411),(1279,136347495784491),(1280,14228791503),(1281,1058466322848465038),(1282,139103993348266),(1283,1094498968963571893),(1284,702614870398582801),(1285,16980467893),(1286,1094498968963571858),(1287,15168225414),(1288,16980082805),(1289,11474424285991188971562),(1290,3481963),(1291,267427390867306544109615136794),(1292,16980476085),(1293,896305464738883709021490470959),(1294,3416427),(1295,6235720152578331345032),(1296,1094495119666118810),(1297,16980082797),(1298,2596450522304369832751454587600938),(1299,15839396041),(1300,1121515068766748853),(1301,129207784661197),(1302,15101264079),(1303,109416162046433039307325482),(1304,15570952337),(1305,114363102470286),(1306,129207784521866),(1307,118211393175694),(1308,119310904795302),(1309,118211393175753),(1310,986404880519880904),(1311,134704738697416),(1312,123709622509772),(1313,968389382498336903),(1314,129757473267888),(1315,136904298930380),(1316,119311240364231),(1317,930969599633477189228986564633),(1318,7969961829225159319755),(1319,128452869835063674763034666),(1320,1135043461982617789),(1321,15101231313),(1322,9150598488137598763160),(1323,15101141152),(1324,139104060383445),(1325,130870721388698148691918879),(1326,1094495120471548054),(1327,129207314784410),(1328,133605361361050),(1329,1058466322915647686),(1330,118211594494102),(1331,79168461332495),(1332,304559849242337851056201089046),(1333,86745150360733360006561824),(1334,2596388618048186536226288233037846),(1335,98416760938634),(1336,136904768766168),(1337,8634058129426297249996),(1338,15101173905),(1339,2596450523211359444474287763423288),(1340,2596450522304369832769048921391130),(1341,316941969865886786748678397969),(1342,14027399334),(1343,134156727967954),(1344,10588980570453130428442),(1345,139104597024941),(1346,1053962723422486732),(1347,2393557082885273603167948818792462),(1348,15101231264),(1349,15839592617),(1350,16711811248),(1351,2596440612436383308479007469862934),(1352,10551947470165694996502),(1353,2028466291749516060052333485178886),(1354,123709622419609),(1355,1103511116020621519),(1356,316941969755170267668999782422),(1357,2596388618048038926244901537660942),(1358,8634058125577939419334),(1359,86441664356061815668711446),(1360,133605831155925),(1361,5756068777307792465944),(1362,118211594543254),(1363,12765709902292852490266),(1364,936862535235461264),(1365,114363102093451),(1366,1139539913509298381),(1367,1117015867454570701),(1369,15772442678),(1370,9335174031209609765079),(1371,10588962553855329320982),(1372,777500098112319328614452002875),(1373,2454463744304090334767318218973198),(1374,2393557092557860841790336626057242),(1375,15167987878),(1376,871548476862227118711013711904),(1377,3652752582862803386374),(1378,129207784546506),(1379,15101198525),(1380,15101190297),(1381,130307229155533),(1382,133606435135701),(1383,2596450522304369832751454587600922),(1384,2596450522304369832750904227741722),(1385,13023824671998182899734),(1386,2596450522304369832749255295909910),(1387,2596450523211064197477269607170073),(1388,118761685926023),(1389,114363102478471),(1390,124259244040358),(1391,1013398437247467658),(1392,1135035764528775371),(1393,307044494512725194975226642484),(1394,136904366031017),(1395,7674777890846378377350),(1396,8560307181378587918535),(1397,1044959372726878408),(1398,16712106200),(1399,14698496147),(1400,124258774278279),(1401,94905178255162380384550943),(1402,103915862712458),(1403,129207314825421),(1404,127558516875407),(1405,9150598489787470610632),(1406,986402681496641678),(1407,9298276039463033012434),(1408,174242850716089027976343594980027775836177),(1409,1121525515402617049),(1410,247615211787444229074806390802),(1411,129206576586928),(1412,62871485144761566481203340),(1413,1121530461929537689),(1414,3514715),(1415,93696104843579114092118047),(1416,103915124400182),(1417,76473524181140849449738393),(1418,8707921672962785788108),(1419,139104530301141),(1420,138554170278089),(1421,5838848023),(1422,15839133801),(1423,123709018054801),(1424,123708816728209),(1425,114362968268961),(1426,118211594076295),(1427,65894353330339971014951115),(1428,932325396946477110),(1429,13960085613),(1430,127557308907629),(1431,136904835760332),(1432,120410617815245),(1433,9187573047126564462797),(1434,129206576349357),(1435,1139531116543705242),(1436,118761685827607),(1437,9335110971468910543052),(1438,3186787),(1439,31737992492042912719716392),(1440,128108205834441),(1441,86441553801713007995387935),(1442,15101255840),(1443,103366442352785),(1444,1121530463943221474),(1445,8966176085046648750284),(1446,101716369547318),(1447,14698561611),(1448,118761684885527),(1449,129208186962093),(1450,15704481822),(1451,64080005226082965445083276),(1452,968389378673074311),(1453,15839395985),(1454,10551947455322220896270),(1455,116562125750471),(1456,16980476061),(1457,16980222109),(1458,972895730300936330),(1459,968388282986668167),(1460,100949364644907249755070534),(1461,124259244040326),(1462,127557778923686),(1463,118761685852310),(1464,16711958694),(1465,133606502392010),(1466,94905289075238411425980458),(1467,1067482318867431600),(1468,1139540463869247693),(1469,1139544311555875029),(1470,6775131977774200404179329579827272),(1471,13466573562360965169186),(1472,8929206035155875651785),(1473,1139547061408858329),(1474,8929206035155875692742),(1475,15168250054),(1476,15168364745),(1477,936862535503929483),(1478,136903090503775),(1479,1089970077414260882),(1480,86441664338047417159204889),(1481,1139547611231772898),(1482,9298276039463636992210),(1483,15570960529),(1484,15839338695),(1485,15839338672),(1486,11879669898),(1487,556757449782777159774275282973507859963922),(1488,129207784546474),(1489,129207784562893),(1490,79170139185167),(1491,136903762043084),(1492,6937420967582208273945560611455046),(1493,113259361722383),(1494,851274898848587915),(1495,86441664482175249685929998),(1496,62871706699349633019265160),(1497,139103993200841),(1498,21270122678717397669985477776269107222),(1499,103366625961301253300871199),(1500,1044959372928270542),(1501,113260167282715),(1502,871548477895258300936769241117),(1503,136904768684185),(1504,129207784284330),(1505,11275657359),(1506,2596440612436383308479007469854745),(1507,139103992914077),(1508,119861129699418),(1509,68312352552526269382222024),(1510,98967590600762),(1511,15570698321),(1512,98967590600734),(1513,13288915049),(1514,9298276039463032791218),(1515,120410617569427),(1516,136905507037400),(1517,130306826453197),(1518,133606435135689),(1519,118211594469399),(1520,1135035764528513196),(1521,8338892204900028301446),(1522,127557308981417),(1523,1058460275534053515),(1524,1121529913046376658),(1525,133606434980006),(1526,136903627759821),(1527,1058460275534569670),(1528,133606435258534),(1529,15167963207),(1530,972895731106119826),(1531,1099011914909573333),(1532,127558450053296),(1533,1008892084679827514),(1534,139103993397424),(1535,3342435),(1536,3689794699695275442210),(1537,8301958174457740894356),(1538,1067476821309317323),(1539,1067452079210299422),(1540,932325396946477086),(1541,1094498969366208720),(1542,15168250025),(1543,123709555343505),(1544,138554170417353),(1545,103365435777184),(1546,1094498967956816050),(1547,139102181204141),(1548,2072749),(1549,111610900471954),(1550,139104932429854),(1551,4239340556689847601252226610987040),(1552,136905574121641),(1553,15101264084),(1554,981843547941068830),(1555,856691383371008017142481805338),(1556,116562259968145),(1557,1094504467595239603),(1558,896305464738883709023101083695),(1559,981853444753825822),(1560,129207784521875),(1561,1094503915624759475),(1562,1121529913650331850),(1565,5682263784417300561948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261233,get4 s2261233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa227c06f0479 0x13f41e5864f06a6 0x3bc075844f049e 0x1bc2c581290aa2) (w 0x171412a8bd08f2f 0xfbc2f685710c9e 0xd4c1ef878915fe 0xdcc575858b0796)) (q (w 0x1bc3cb86f706d6 0xa7a3c4c5510252 0xd5422585d10bde 0x1bdc1b58789077a) (w 0x1e2603785510f2e 0x1e5e1ba800708b1 0x27961b984550ded 0x2ac61aa83bd0f2d))) (q (q (w 0xdac58a84570ded 0x20044f28ab1069e 0x162c03787890bb2 0x1bda2c5c1290aa2) (w 0x1e2659384570792 0xdac3c4859f15fd 0x163c094835106ce 0x2c9e2a8858b1742)) (q (w 0x2f5c37b8bc10eed 0xf2422585d10bde 0x2e8459383551002 0x30ea61bc5510b16) (w 0x1e1431f86410a1e 0x262440185b711f2 0x176c23e86690c52 0x111c5bd85d11036)))) (q (q (q (w 0x14031806d06ea 0x30dc40783cb0a4e 0x2e842ca8b2706aa 0x202c2a8858b0b1e) (w 0x30ca2c5c8190252 0x200422385d10bde 0x141ba84bf0aa2 0x18fe2c58b730252)) (q (w 0x15442c9899f16e5 0xd22c5c58b0c7e 0xe2c2e3863f842e 0x15442c5835f071e) (w 0x267e5728bd08b17 0x1e245b9859304a6 0x15441a7838d06d6 0x162c2f485e70252))) (q (q (w 0x2dcc2ba8c06964f 0xd545588aeb1742 0x4a42a889e5164e 0x2ac62c585e90bce) (w 0x1de2593cc350b15 0xd5459383df07c2 0xd2593c58b0bce 0x15cc4cf855103ee)) (q (w 0x17a45588b27071a 0x2baa4cfc58b0aa2 0x3bc37b836b0ada 0x267c2e885d313ca) (w 0xdae2c581290aa2 0xdac00585e9053d 0x162c2a88b490b16 0xd541b38788933f))))) (q (q (q (q (w 0x1409485931742 0x267c40085d906d6 0x273457241298aa2 0x158410b85a106aa) (w 0x8ec5b98bd10aea 0x20042f4812900de 0x162c1b5899f0ba6 0x15bc1aa41298aa2)) (q (w 0x283a2c5c5a106d7 0x1e260948551000a 0x1e263c481fb0479 0x18024cfc0ef053d) (w 0x267c2e988010ada 0x23c42a887890c66 0x1c507499f8252 0x206a558c29f13cb))) (q (q (w 0x2ac42ec899f1832 0x159c10e878917a2 0x1e2609488f10aa2 0x19c24cfc551140a) (w 0x1f0425982e3021e 0x9c51681451022 0x159c5078bcb0062 0x111c225880d100a)) (q (w 0xac415a85d11312 0x2b3440085ef0cd2 0x2f042c5881917a2 0x267c40d856d0ade) (w 0x4a44788567043a 0x1e242c785931742 0x1b40ba41298aa2 0xec01c895c843b)))) (q (q (q (w 0x201c315881a8073 0x232c33688de8077 0x12dc3e547899352 0x12dc3ea495d910e) (w 0x12d4464499f8966 0x1f424cfc99f0fba 0x1f024d4c8ab0982 0x26a44594ab18982)) (q (w 0x12d444c49a9933e 0x12d43ec4b278f9e 0x12d44634bcb918a 0xc7c5e84c078fb6) (w 0x48c0a34c338646 0xfa40434c35807e 0x64c0cc864f00be 0xa341438bd0986f))) (q (q (w 0x109421b8baa9873 0x174407388fa9877 0x20045508447094e 0xbb41748bd091f7) (w 0x30fe0948816987b 0x2f8430f847916ed 0x15e45f04b778c46 0x2e460d88b909883)) (q (w 0x1de2621c3910091 0x3116270819907d2 0x311e1468287139d 0xcc419c8c4501fa) (w 0x123c4858a9e988b 0x23f429e894f0e92 0x6d40a886310a12 0x21941f184069893)))))) (q (q (q (q (q (w 0x22c0508a670186 0x16943274c4b9092 0x14644378875189b 0x1cfc13b853d046a) (w 0x6a435586a50d02 0x6d40a889d5095a 0x28457e8864989f 0x31244348c4f0116)) (q (w 0x311a57ec9d5095a 0x19ac43a85ab0882 0x21ac62287e915fa 0x137c270886709ee) (w 0x2124198827d09a6 0x21d2220c861100a 0x1f9c434886b154e 0x16441d083bd0a8e))) (q (q (w 0x8b411a886f0b42 0x1aac4cc868104ee 0xa4453381a90d4e 0x2754424833904fa) (w 0x20140d8886102a2 0x10223f3c4410f92 0x312c432828b0096 0xce404580a114ce)) (q (w 0x1642025c8051092 0x21a257ec3bd0b42 0x19ac29e8afd0a0e 0x8d44378c4d10ea) (w 0x1a0439f8277045a 0x275425686ab0d4a 0x13fc1f1819495fb 0x6a448d814b10d2)))) (q (q (q (w 0x151c43581b915fa 0x9f402587e70fd2 0x201442483310672 0x12e22087c910c2) (w 0x95c3f3c291010d 0x11ec0c9819900be 0x95e198833906aa 0x95c1cc838d0ac9)) (q (w 0x212413e89c503fe 0x2e9c433810d13aa 0x12c523886b0372 0x95e40284410f92) (w 0x95c57ec29114cd 0x11e45244257900a 0x7fc2b6861f0aca 0x6e44ea8849138a))) (q (q (w 0x219c0868a4710d6 0x222622c805174e 0x10242038b0900c6 0x2845338865050a) (w 0x12c12b8c450116 0x212419a833904fa 0x12e22087c9100a 0x13dc29684cb10cd)) (q (w 0x95e2158a468113 0x52c3d481bb1535 0x313c3f481950522 0xf9432788750cd6) (w 0xcc419c827d07ce 0x12b443088051092 0x187a220c86b081a 0x11041aa84790b7a))))) (q (q (q (q (w 0x12c12b8393066a 0x201457e88050112 0x5440ca87e88097 0x15b431140898296) (w 0x12e19a804b04af 0x2d40d480730111 0x273a044c68f0d5a 0x164205ac2850516)) (q (w 0x130c0b9444187ca 0x1a3e2a285918a8e 0x219254dca410a91 0x14b429788670d1e) (w 0x18c44f4468f89ee 0x2c26012804893d3 0x2192622c0fd0291 0x101c4324c498142))) (q (q (w 0x2014424808b0142 0x313614887a89897 0xb0a627c53f0826 0x190c07882930bb6) (w 0x25544bf81810616 0x1a86315831b0d42 0x21bc432836314c5 0x2c22628c5b50b6e)) (q (w 0x3f462281430522 0x2b6c5734c5383f2 0x40451e821c95cf 0x2b9c421819901be) (w 0x1ea43a388651556 0x151c43581fb100a 0x26bc10ec2910296 0x311c62987c90982)))) (q (q (q (w 0x151c43583350662 0x28f602588730672 0x1ea44348a7b10c9 0x20c03f84ff15ce) (w 0x654080835507c6 0x1f242608a3d0326 0x2184198833518a6 0x21ac4028c4710e6)) (q (w 0x12c19c8547135e 0x11ec07e84e88203 0xf8c10e819287c7 0x311c1988101095a) (w 0x12c19c8547135e 0x27641ee88548203 0x312c43284ad12f6 0x313c29e86e90e5e))) (q (q (w 0x1a9c3a0869f0352 0x146418d86a10302 0xb0432688750c56 0x2124198833501e2) (w 0x12c4d7868f188e 0x20140da886102a2 0x3c619c854710d6 0x12b426081430f91)) (q (w 0x1d040d3853d020e 0x54428c86a10d4e 0x17b4438421d836a 0x87610e88750c9a) (w 0xcd408087e901e2 0x311c43988610662 0x26bc43588050d1e 0x40602583390a8e))))))) (q (q (q (q (q (q (w 0x218419883350439 0x20143478c4710e6 0xce42a389af10d6 0x1d9c433421d8096) (w 0x10241ab836110ae 0x66402f87e687bb 0xcc410e87e90326 0xd3c19c8c4703f6)) (q (w 0x1d1c626421d8202 0x15bc4788b1887c7 0x3144486885710e2 0x1cfc29e850710d2) (w 0x22c0d486a50d5a 0x21241f1886507ba 0x21d43158101135e 0x218419882c10c9a))) (q (q (w 0x6e402588730982 0x3c43f480fd0f92 0x21ac10e868f188e 0x12e40283390a8e) (w 0x21a427f80630fcd 0x12c0a58163032a 0xd3c10e80f10fd2 0x7ec43083310202)) (q (w 0x12e19c8805188e 0x3c62a284d714a5 0x6ec0db886b0f92 0x4060258339100a) (w 0xd210ec5b51245 0x1b3410e886f1566 0x1ea408085bd0112 0x2184424833104fa)))) (q (q (q (w 0x20143478c4703f2 0xa44025840d0672 0x1512025c80515fa 0xf9451f408989aa) (w 0x4061c9864f0c9a 0x2702031c0631085 0x3c3d243dd8a52 0x1a3e3158b7487c7)) (q (w 0x2c4a34fc52d176d 0x14bc40f46a1898e 0x14ae293852a8e8f 0x2eba3d2c5291235) (w 0x18bc61647e78a5a 0xbf632f82fc903f 0x2f122f0c55b0bc1 0x7dc6204843896a))) (q (q (w 0x1d76293875c90ab 0x26ca42bc52d1575 0x14b4357491b8a5a 0x19c630286708d5f) (w 0x207a491c4cf1701 0x14a44f4481f8b6a 0x1d762d9875c9367 0x1ff242bc60310ad)) (q (w 0x174a4e0c8cb036a 0x2d624f4c8010c02 0x1c0b74a3d8056 0x15445744a3f800a) (w 0xf0c27f4a7b91e2 0x2aee2b48be09567 0x2b9e40881d90f41 0x113e2c7844f0b19))))) (q (q (q (q (w 0x26545b9806f1739 0x19dc59e858295d3 0x34007870295fb 0x2f8c2b34b138012) (w 0x2d661d48586967b 0x2f825bac0e50249 0x10940ed4b818ae2 0x16b432741db8852)) (q (w 0x16b42fd834a973b 0x17ee0078b8e8697 0x24006800f03d5 0x2ede00781e4975f) (w 0x22fa2ffc4750bfd 0x2b625e2c7fb0a1e 0x25843214be388a2 0x2c343c2896189e2))) (q (q (w 0x30b6314890d11f2 0x1e0631488f90f01 0x310640b81291029 0x15d430f883b0c45) (w 0xba45d7483b85da 0x2922610c61f1842 0x17c62b68a710be2 0x1f12625c5930fb1)) (q (w 0x3136004800d001e 0x1c1a541ca830c99 0x313e007800d0012 0x3146007800903cd) (w 0x3c00680091055 0x188c08085c698a7 0x315e146857918ab 0x187a62ac56d18a9)))) (q (q (q (w 0x5443f84c598b76 0x31760d487a518b7 0x18bc11a87590439 0x316432547598b6a) (w 0x15b401a4c5998aa 0x17942f985fa98bf 0x31541438c5718b2 0xf8c4c98b8e8be7)) (q (w 0xc945c7c00f175e 0x1fda62ac5f30642 0xc24185823502a2 0x315e62e86a712aa) (w 0x15e430f86471515 0x187a2f9cc550be6 0x18bc1864c558bca 0x3186217835498b3))) (q (q (w 0x2e3a62dc16318b5 0x17cc17682e90b5a 0x318e5d78c5e971f 0x17ce2f982e905da) (w 0x17ce2f982871269 0x42c3e84b8f971e 0x26441874c658236 0x8d44374c6785aa)) (q (w 0x154c01a4c6990c2 0x3c004895a98d7 0x17c0434c6d801a 0x23fa043c1990326) (w 0x58c3f04c6f8cda 0x14a44054c7182b2 0x16cc1fc4c738a4e 0x31d60a987ea87f3)))))) (q (q (q (q (q (w 0x1f2c403810d10f5 0x1f24086886698ef 0x6e43d94c7998ca 0x243c3d24c7b836e) (w 0x340084c7d84ee 0x1304336853a98ff 0x9dc4a483fa9903 0x16541d085849293)) (q (w 0x32162da88d49907 0x6ec63ec08f18f9 0x322621485c6990f 0x2382645c45109f9) (w 0x20fa646c38b0726 0x46c16b483f8a5e 0x32460a88b90991f 0x2272649c837094d))) (q (q (w 0x9b416b4c958142 0x255433f890d061a 0x325e35386a90d5a 0xdae01a8ba306d5) (w 0x101264cc20104f1 0x16fc2c485a11492 0x15b45008c5f0c46 0x17d615e81f90bea)) (q (w 0x24c62fc8a011261 0xd545d1855d17dd 0x2804498859f144e 0x15441b545f98bf2) (w 0xdae0fc85f50bf2 0x22c22fac6dd0ee1 0x16d445045f98c0e 0x2c14f46dd8b6e)))) (q (q (q (w 0x129a498caf50ee3 0x11e42734a2781ce 0x13ca57ac9cd1493 0x1d0a35ac6310d6a) (w 0x9640634c9b8d2e 0x23c0d44c9d84be 0x23c4064c9f82c6 0x328e1e188989943)) (q (w 0x184a652c5110df9 0x14443824ca78c72 0x12f45604ca98a2a 0x329628a8ca49583) (w 0x3002655c74d03f9 0x182c29d4c018bbe 0x32b61e489428c17 0x275a657c5510bf1))) (q (q (w 0xf0c56d4cb1814e 0x7fc2a88abe9967 0x32d60af866e957f 0x188265bc56d0c3d) (w 0x1a2c2cd4cb989be 0x171c2ae84088b37 0x10dc2e24cbb884a 0x14e02986b6997b)) (q (w 0xf0c4548163154d 0xf0c4a64cbf8742 0x109c2a44cc18d96 0x29dc256854a884f) (w 0x174c40085db0866 0x330e256812e8a97 0x15fe322857f09e5 0x2a34662c73d14a5))))) (q (q (q (q (w 0x25fc4cc8960998f 0x33260e8893892c3 0x332e0a581510fde 0x6b2666c4251519) (w 0x33461868ccf92ae 0x332e0b18ccb1151 0x50c6228025024d 0x334e14e82b50562)) (q (w 0x1bea66ac1170cdd 0x11c406780190702 0x14fc32183db009e 0x6040d481a70a7a) (w 0x1ab44a387850306 0xc2c37886e90d46 0x18ac18d81510a32 0x1cea067c66b0a46))) (q (q (w 0x19ac29181630a0e 0xca4195874499af 0x2ff62b88bfc8653 0x184a4fac5db13e9) (w 0x1e443a24cd98422 0x4042a343298652 0x13c3374cdb8a8a 0x2a7c0d48111022e)) (q (w 0x224544404f82a2 0x151c26b843299bb 0x17943264cdf8a8a 0x338e323834699c3) (w 0x20ba672c3250e89 0x11ac02783db0702 0x6040c1853d0a7e 0x54435186ad128e)))) (q (q (q (w 0x188c23c8768809f 0x15b449a8cb716ee 0x2d242ca86de8303 0x2e8c2f84183932a) (w 0x207a1edc55111e2 0x302c5af446b8b2a 0x10942a88ba3141e 0x60e2a881828be3)) (q (w 0x1464186804f0de1 0x13e335862b02a2 0x20042e9836b13d1 0x284c169436b8aa2) (w 0xa4c1b588b08d47 0x18ac43386a30dbf 0x16d44578661116a 0x2a1a3b4c5b71132))) (q (q (w 0x72463c86df8dbe 0x22340d7804f0fde 0x22d4433882d115a 0x284e33088ab09ee) (w 0x13433d8ca90c89 0x28d425e81110b2a 0x32fc30b82d516e6 0x2c34476867f0f0a)) (q (w 0xc2437886ed0dd2 0xdac2b082930ad2 0x20b4456888d0aa2 0x19ac43d862b10ce) (w 0x16d44578661116a 0x22cc42885b71132 0x7fc10188ab1162 0x214443d88670ed2)))))))) (q (q (q (q (q (q (q (w 0x22a448587a48ed3 0x339e65f83c30e72 0xa4c65f89e105a5 0x278645a836b10be) (w 0x8b413686611162 0x22ac43d88670ed2 0x16dc44c85b5115e 0x13c3f7476990a2)) (q (w 0x22b444681af0392 0x13e45584f7105a 0x1841488429018d 0x23c42f8a350f5e) (w 0x2c341398cbf0116 0xc2437786f10d02 0x18ac2a8836b0526 0x16d4457887b116a))) (q (q (w 0x22c442885b71132 0x33ae65f84fe99d3 0x52c0b18b0d1152 0xb241848cd10de2) (w 0x13c6748271058a 0x13dc43d88b50c56 0x22642da88af1156 0xb8c3e888510b6e)) (q (w 0x219c459880d0ed2 0x1ce452d88a88ed3 0x217c1498cbf0786 0x296e45a862b06d6) (w 0x21ec3b4822d1162 0x16d445788ab101a 0x1da642885b71132 0x1ebc171808f0dbd)))) (q (q (q (w 0x7240e687d118f2 0x198427b8867035e 0x16dc44c85b5115e 0x27bc13946df9166) (w 0x6641288bc084e7 0x27be66980ff0e8a 0x1f4463c81b9150d 0xd7c1aa8acd13de)) (q (w 0x219c13981ff157e 0x198445584f7101a 0x16dc44c85511746 0x9ce14985b5115e) (w 0x171464e80610479 0x27841488429018e 0x22c04782710f5e 0x22ac433836b04e6))) (q (q (w 0x22642da88af0cc2 0x1fbc36f83110b6e 0x203445a87690636 0x9ce458887b10a2) (w 0x2ba44f7c5bb0069 0xa344588a878aa2 0x22bc13982db067a 0x1fbc36f83110b6a)) (q (w 0x203445a87690636 0x1eba139c87b10a2 0x6ec19e8c9d8522 0x217c4f08ce705b6) (w 0x9bc13688b1116a 0x1fbc36f8273045a 0x21ec3b483110636 0x22ac40688b510ce))))) (q (q (q (q (w 0x22642da88af0cc2 0x1fba139c8510b6e 0x1b7c50987698636 0x22642da88af116a) (w 0x32fc61849e18b6e 0x1b9419e8b0d125e 0xa4c35182d30622 0x18ac43389e106d6)) (q (w 0x1984455887b116a 0x22bc2a885b71132 0x13a4f0c8510b6a 0x22d443386df0ed2) (w 0xacc4988a5a8dbf 0x1b7c1b5833d0622 0x278416d82e30fa2 0x22bc455886710f6))) (q (q (w 0x21442db88990b6a 0x9a413388b11166 0x2034139827d04ca 0xf6c458426590a2) (w 0x22bc44c82650ada 0x99642885b50b6e 0x52c0b184ff1151 0x217a133c62b061a)) (q (w 0x9a665f8267045a 0x2f544f482bf0679 0xa4c13e85510ba6 0x18ac1848277009e) (w 0x4c4da404f916a 0x14dc6548a0f0352 0xffc322837906ae 0x26541d0859507f6)))) (q (q (q (w 0x13c116855110be 0x226405082ff0fa2 0x20b4456888d04d2 0x1c64356885110ce) (w 0x1a14367890d161a 0x247c47c87850d6e 0x22ac33584f70c56 0x11dc0cb404f916a)) (q (w 0x18449084ff08b2 0x217c51a800b00d6 0x9ce65f82698aa2 0x22d418d87ef0622) (w 0x1c497436b90f6 0xb9c2a88b3d13d2 0x9ec13e81ff067a 0x1b7e0e4885104ee))) (q (q (w 0x1da6170820105a5 0x44408b866f0cee 0x8cc17d82f5035a 0x28417f87d10dbe) (w 0xc543f7836b1132 0x13c188831b0632 0x219c41688ad111a 0x2c3435688b310a2)) (q (w 0x1adc37386cf121a 0x19ac27b862b123e 0x13e43d88b51156 0x20041aa8a011631) (w 0xe841db85870a9a 0x18ac184829304ce 0x31640b188a9116a 0x207a133c8af046a)))))) (q (q (q (q (q (w 0x1d3c33b81fd048e 0x80c10089b50cde 0x2264050821d04f6 0x31640ad815f04ce) (w 0x1a3c41688ad111a 0xdae45a88af046a 0x18f40dd8c1f0b89 0x7f440f82830b2a)) (q (w 0x19f4345874f0daa 0x87413d827d0402 0x2874367882d115a 0x1a1411a868f0f26) (w 0xc64335862b0d6e 0x207c1088ca68dab 0x2f54337854d0cee 0xb6c1698293052e))) (q (q (w 0x8d413a827d067a 0x2b4236fc3190622 0x1b7a498c15b052e 0x19dc0e686df8402) (w 0x26c047866f0f5e 0x1fbc49886d5012a 0x1a3c1b5831b0632 0x223402788af046a)) (q (w 0x2144433882d115a 0x1a1437386cf1166 0x287447c87750d6e 0x19ac315891f0f26) (w 0x21ec27b88b51156 0x9ec0cf82d8809f 0x203402788b086d7 0x33ac44c404f84ca)))) (q (q (q (w 0x58c454814b0142 0x278617781808dab 0x9dc509c7d104fa 0x1b5645a86d505fe) (w 0x6b2139c27310f5 0x307e13d8a5b8596 0x1fbc13988990142 0x2b4418683110636)) (q (w 0x2c3435688510daa 0x1adc34286cf121a 0x22d4433866b0c56 0x27843e846d590f6) (w 0x87417f8a1293c3 0x22bc13388990142 0xb5c1778c7884cf 0x19dc0e6820f067a))) (q (q (w 0x26c047866f0f5e 0x9d413d827d012a 0x219c41688ad111a 0x25452d8ad09427) (w 0x80433b866f02be 0xc643f78a130406 0x1b5413383110636 0x1b9c3428a1d0d1e)) (q (w 0x1e4c49886ad0d9e 0x22b4446890d0d6e 0x18ac4288867105a 0x99e45a866b10f6) (w 0x1b5613d81ff16e1 0x6ec3d782910301 0xb3c3e881ab05de 0x2554356830905fe))))) (q (q (q (q (w 0x22d431586c70d9a 0x1ab417f89e08303 0x9f416683090de2 0x18ac0c0827704f6) (w 0x15b46444181916a 0x1ebc44c82911263 0x6044f0c0a1011e 0x219c133887b10a2)) (q (w 0x88c5dc87a68303 0xcf457482590e8a 0xbfc3e882ef0392 0x1b344cc86ad04e6) (w 0x214443386d50d8e 0x1b565a485e9116a 0x226413489131281 0x2d242f386d50142))) (q (q (w 0x1b564338851195e 0xc3a489c15b1969 0x80433b8913199e 0xb3610182d1059a) (w 0xb3e17b82cf0359 0x32dc62f85cb0a01 0x7f410585870742 0x26d4489874f0cee)) (q (w 0x18ac41688ad111a 0xb460b188a90296 0x45c4e281bb1939 0x9f4167830f05a2) (w 0x1f4417781c9067a 0x255450e86ad05fe 0xb3413d86c70d9a 0x214441688ad111a)))) (q (q (q (w 0xc6418888670c56 0x278418d87ef062a 0xc6c3f786d5115e 0x214413381810622) (w 0x60a0c0c87b116a 0x1e1411a88af045a 0x19ac27b862b11f2 0x9f464c41839156)) (q (w 0xbbc337833d0cee 0x1f440888117035e 0x223417f81ad0352 0x2262133c82d115a) (w 0x1fbc13380a104e6 0xc4418d831505f6 0x1ab458686cf0306 0x18ac433890d0d6e))) (q (q (w 0x8bc11988b50cd6 0x22ac0c08235115e 0x60e428887b09ee 0xd542b98bdd14e1) (w 0x32bc5a485e71742 0x8b411a88af0306 0x2144433887b0302 0x19da0c0c8ab09ee)) (q (w 0xc6410182011226 0x2b44184868f06d6 0x1adc34286e70d9e 0x60445841838c56) (w 0x13e4068265009e 0x10942a88af10be1 0x99658186228303 0x22bc44c81811161))))))) (q (q (q (q (q (q (w 0x99e42885b50b6e 0x25543c981810d95 0x22d445986690c56 0x21ec0278267123e) (w 0x9ce2ca8a448303 0x112c3d781d91511 0x176c60085d104fe 0x9cc50b86410a9a)) (q (w 0x9dc13d827d0402 0x1a04334882d115a 0xc3437487850dde 0x76415742738c56) (w 0x9cc04787af055f 0x1b2c4a68181115e 0x219c18689550f26 0x332c133862b10a2))) (q (q (w 0x247c43d880d009e 0x60645a88b30cd2 0x27a419e81f9150d 0x744188855117aa) (w 0xa4c0c0831b0fde 0x18ac459866915a2 0x332c133891f116a 0x9ce43d880d009e)) (q (w 0x25404d86df13e1 0x287413988af183e 0x1ab436786e70eea 0x1adc47c879315a2) (w 0x20b4456888d121a 0x99c315885110ce 0x19a448f880d1996 0x74418a83191166)))) (q (q (q (w 0x22d40c0831b0fde 0x1b2a139c04f10f6 0x1fbc0e88273134e 0x22d443d81810636) (w 0xa043d74181809e 0x15442a589f104f2 0x45c16382cb035e 0x22b444681ad0352)) (q (w 0x22bc1178233105a 0x1b3c48686ad046a 0x18ac56782930d6e 0x2a5463c42738cd2) (w 0x76421388eb05ae 0x27c444c87af05c2 0x26c050808f04d6 0x223456782730116))) (q (q (w 0x332c433882d115a 0x8d4457822f0466 0x19a431586b70dce 0xb360888cd484e7) (w 0xb340d6826b05b1 0xc5417a87690cee 0x1adc35686e704e6 0x20b4456888d121a)) (q (w 0x19a4665862b10ce 0x217a139c22f0466 0x22bc13982cf9982 0x247c0c0822d046a) (w 0x203445a88511166 0x60643d804f04ce 0x9dc139c27d198d 0xbee0ec854685a3))))) (q (q (q (q (w 0xc560478c3b0f5e 0x2034377868105a2 0x88c143874486d7 0x32e45df833d0bd2) (w 0x140663c84df05de 0xb4436686ad035a 0x109c5908a468a97 0x28404788990f5e)) (q (w 0xc6c3f781d10a96 0x18ac1b5830d0622 0x2e321b5c80d1996 0x7445c6454b83b2) (w 0xb4418d86ea8be3 0x1ebc2f8808f0fde 0x18ac1b586cb0a96 0x9e2168c80d1996))) (q (q (w 0x8044f8427384e6 0xdae11782330406 0x20b4456888d04e6 0xa1c59a427390ce) (w 0x179c2bc874514a6 0xbbc65c8bbf0bd2 0x1ab40d68c7909be 0x332c315830b0de2)) (q (w 0x17c62b68bbe8a97 0x6b463c86d589be 0x152c13986cd0d5a 0x9ce11a88af1996) (w 0xb646638abf150d 0x14040d686a90cfe 0xc6c17a87ef03a2 0x332c43382730622)))) (q (q (q (w 0xb4411a88af101a 0x22d402782670302 0x29c2139c85110f6 0x2e8452383550ae6) (w 0x219c6578b490bce 0x23ac52384268a03 0x23c44c87af03b2 0x9ca213c08b0142)) (q (w 0x22bc2808427059e 0x604168822d046a 0x99c40688b510a2 0x13e458887b009e) (w 0x6062da82351449 0x28043278c2b1001 0x167c2a88ae90b8a 0x16d42db88af1132))) (q (q (w 0x2fda133c04f10a2 0x7fc1af83550bd6 0xb3e2a88b9284e7 0x15442e989f50ac1) (w 0x164511858485a3 0x1fbc0a8880c884f 0x14022a5c3270a03 0x152c36fc33d0392)) (q (w 0xb5c16d82e30fa2 0x67e0cf880c8dd3 0x9d413d827d0dd2 0x3392374c23518b2) (w 0x99c45846eb8642 0x152c16d86de916b 0x9d40cf827d05ae 0x32b22a5c30d04f6)))))) (q (q (q (q (q (w 0xd7c454820708ae 0xe841aa874509ea 0x265442f8ba10b4e 0x1f442a5822d0602) (w 0x200421d85db13ee 0xa4c21f85d90ba6 0x1e54476890d161a 0x1b3c37488af0aa2)) (q (w 0x1adc373879312aa 0xb34406454b8cda 0x8bc16e86770dbf 0x1da416982d90466) (w 0x22b4446854b0612 0x1b9c3c98955105a 0x207a2a5c66d0d6e 0x19e43a681fd1446))) (q (q (w 0x22bc2808327084e 0xb141b582d1061a 0x22b44468293052e 0x140610181ff105a) (w 0x8b4374c5511409 0x14040c08309115e 0x1e4c50e89550a96 0x22c4336879511da)) (q (w 0x2144433887b116a 0x22cc48f84f7009e 0x2c5c630454b9156 0x1ebc2cf85c51736) (w 0x203245ac27d04fe 0x1db42f148eb812a 0x82c2b780348edb 0x23ac00c89f093c3)))) (q (q (q (w 0x20b4456888d05ae 0x1dd42b5861291d7 0x19f43aa88eb12ce 0x9ec13a88b513c2) (w 0x19b4428882d115a 0xddc43382950aa2 0x5140e481048eab 0xd41c882eb028e)) (q (w 0x15a43e8810711e2 0x19fc30989f705ae 0x219c3aa86c911da 0x2f74149843f0cda) (w 0x10fe2a8870f06aa 0x27c50783631131 0x28d204fc8510026 0x27c402680991946))) (q (q (w 0x9ec13a88b5013e 0x21ec41688ad111a 0x20041aa885110ce 0x1544027870f0526) (w 0xc9c1e182688133 0x6d405087ef1132 0x1b3435681a7035a 0x10fc17082c70132)) (q (w 0x176440085db08ae 0xa4c18283030ba6 0x13dc027885110ce 0x20342a8865d1156) (w 0x22a4458862f115e 0x28d204fc87b0c62 0xf0c42f84ff00d6 0x154442880a11132))))) (q (q (q (q (w 0x9ec1168a0484d3 0x18bc45785510cba 0x1cc125443f9162 0x22d432781950b2a) (w 0x1fbc33b83270392 0xc1c0a581511226 0x27cc41688ad111a 0xb7408b8c790222)) (q (w 0x19fc3b482d305b2 0x1b1c36486c512aa 0x22b4446809f087e 0x13c4288867105a) (w 0x2034134891f1166 0x22bc31888a91162 0x9cc2a5887b0c5e 0x22a445885510e1e))) (q (q (w 0x152c3178631115e 0x19e2039c04f10f6 0x1ca04fc09b012a 0x9d2039c04f171e) (w 0x2032125c245045e 0x223417081ef013e 0x9ea139c82d115a 0x1adc3678ad1033e)) (q (w 0xc1c11986de860f 0xb643b482dd0cee 0x152e2cf864e860f 0x13c42885b5115e) (w 0x13d2362c0730622 0x2644f888a900aa 0x176c21d86130422 0x22342a885d30bb2)))) (q (q (q (w 0x2434586882d115a 0x9d4149879511da 0x219c37382d70032 0x1adc367885104f6) (w 0x176c66c409990f6 0x165402a864b13e2 0x47a108c81f0b0e 0x176c349809f13ee)) (q (w 0x15340fe85d30e9a 0x6404c88af0422 0x9ec13a827305ae 0xa5414b82f705ea) (w 0x20b4456888d0526 0x1b9c3c98a1d0622 0x1b3c125879511da 0x22c4459866d0d6e))) (q (q (w 0x22ac039891f0d8a 0x21ec433885109ee 0xc1c1694099809e 0x22b4446824b0132) (w 0x1cc4288867105a 0x1b1435b86e70d9e 0x22ac459866d123e 0x2b0a04cc87b09ee)) (q (w 0x8742c2881f00aa 0x167208fc2450492 0x207c2c3821187aa 0x19f435c876503fa) (w 0xb44457811f0cee 0xa5414b82f5058a 0x20b4456888d0526 0x80410181ff0c66))))))))) (q (q (q (q (q (q (q (q (w 0xd542f5864c8497 0x58c454870f04e7 0xb162a8835f101a 0x16433d87650b39) (w 0x18cc40f858707aa 0x35408f867b17fe 0x109c416888d05aa 0x56c40642d18622)) (q (w 0x47e416888d023e 0x19bc37a81550639 0xb7408f86770d66 0xb14457842705a2) (w 0x20b4456888d15a2 0x1e4c50e83110c66 0x47e35b86e70d9e 0x8b411a86e9115d))) (q (q (w 0x1e4c50e824b023e 0x1e5447686b70d9e 0x22c4100820303fe 0x247c33686c50132) (w 0x2144433887b1166 0x1cc45584f7009e 0xca204cc04f171e 0xb6c5e3833d0516)) (q (w 0x19fc3d787ef05a6 0x1b240d781bb036a 0xc44455843f05fa 0x18bc45782f90cb6) (w 0xd7c139411f9162 0x2034134811f03fe 0x214443385510e1e 0x22bc0398311009e)))) (q (q (q (w 0x22c431888a90c5e 0x1712039c87b0132 0x10dc2a340998b3e 0x92e21b8b1e823f) (w 0x2032134cc791019 0x255418682739996 0x67c16b42c58d8e 0x1adc4aa86e7061a)) (q (w 0x2c5c529419f8f26 0x1d1204cc59f0132 0xa1c14686eb0f1e 0x22bc04cc59f0132) (w 0xb5a169c8b105a3 0x6840d1830d1322 0xb1413d819f101a 0x23b4280419f846a))) (q (q (w 0x1e4c3ca8955143a 0x6dc0d241a19162 0x1ab415787af011e 0x2b2418687d10de2) (w 0x68440686cb1996 0xb4c11a819f0596 0x9cc62c419f90ce 0x20320d0c6c712aa)) (q (w 0x8d40d0827b062a 0x332c18a8cd08343 0x28466841a3901a 0xb2c0d141a59996) (w 0x26445782350342 0x219c458819f0cb2 0x6862568542833f 0x75c32685eb1511))))) (q (q (q (q (w 0x15bc14685c68347 0x17b452983550e8a 0x19342d685ab0bd6 0x22cc0cf83110c9e) (w 0x6920cfc8b1123e 0x69644c880d0d96 0x9ce17187d11592 0x9cc162c23505a1)) (q (w 0x68a139c2c71162 0xb8c3e882730622 0x21ec4588267033e 0x1cc027885110ce) (w 0x11c1ba419f9166 0x15c411585650052 0x68c375828d05d6 0x19fc16a82691592))) (q (q (w 0xc2435186ed03fe 0x9ea023c2c510ce 0x20340d280a10592 0x8d418486ef0d02) (w 0x2b2444c8099115e 0x219c02382e30fa2 0x332c63c8c66808f 0x22bc11a880d10ce)) (q (w 0x11c18880990346 0xb8c0d187d08133 0x99c02383110132 0x13c428886710f6) (w 0x67c48f88b300e6 0x26621285c6808f 0x13c5c780471161 0x67e4878276808f)))) (q (q (q (w 0x1cc023862f05a5 0x2582023c87b009e 0x13e315850702c6 0x1ce2c9806b09fd) (w 0x18ac0b1896b009d 0x171c2d78b2e809f 0x10bc61441a38b8a 0xc220d1c1a3034b)) (q (w 0x204063422b846a 0x99e5bf859c818f 0x9ce2b784350b8d 0x207a162c0a10f49) (w 0x15ec1aa42c9943a 0x18c41d48a1a85a3 0x75466f42d38b6e 0xbd6040819883ab))) (q (q (w 0x19ac2838a6b193d 0xbf65bb85c085f3 0x22fa183c6db0535 0x322218ac8df0a0e) (w 0x1a740b443298ae2 0x243c13d41698cea 0x18a44b044278356 0xcfc1a18498887f)) (q (w 0x78406c83068a03 0x14f42478ad281b3 0x1322183c65b129e 0xc1e1838485091a) (w 0x190a030c061032d 0x26ea0cbc5070c52 0x95449a41298252 0x16dc5da448584ba)))))) (q (q (q (q (q (w 0x13262db889c891f 0x1222bdc2b7196d 0x54c536439d873a 0x19d628387808b3b) (w 0x15e4349c28f0b8d 0x3124402469d8852 0x31e408787c08d47 0x2840d546c58902)) (q (w 0xf6e2b683da8d9b 0xfba36dc00d18a1 0x142453546df8bca 0x121c27846e98fca) (w 0x23f448686c1161a 0x121c32d8306890f 0x121e284859c860f 0x1ec22cec569179d))) (q (q (w 0x270a375c7bd0a0e 0x30bc40d46ed88fa 0x145c28987048e8b 0x1d964858b5c8eab) (w 0xc1e0b18631060d 0x1e060b186310d81 0x23023c7c293159d 0x155c30847e58c56)) (q (w 0x18143fd45578ab6 0xa24063482d8fd2 0x26641e884f2818f 0xf46282879309ba) (w 0x302428c0810329 0x3c63f48998086 0xadc1f148a98012 0x1400381749157)))) (q (q (q (w 0x31e21480c6915b 0x642459c16310c1 0x3f409f48b58106 0x5b40b5882a91d7) (w 0x1f9631887e4921f 0xca24b0c9ff11ad 0x1b8c16c428f851e 0x30e03b80c28653)) (q (w 0x522371c043027d 0x3c380496b81fe 0x2f82380c00d0012 0x22ea4c8c5c104ba) (w 0x19e24e1c8d90a0e 0xd5c50749e182ce 0x27860b289e093e7 0x2fca30fc5e90c3d))) (q (q (w 0x8d457949f583fe 0xe461c8814693ff 0x88e111824d0db5 0x313a126c1b50fd5) (w 0x2352509cbcd0c5e 0x1ce250bc8850c5e 0x2e3c46b47398eca 0x327c3db476591b2)) (q (w 0x228250dc883102a 0x2eba511c8790c5e 0xc845d74a25850e 0x252c5ae4a45864a) (w 0x1814434494b8a12 0x15d45224a5b917e 0x221c31788d694d7 0x6d40dd879e94db))))) (q (q (q (q (w 0xc941908b1294e3 0x2afe0a889d8950f 0x221c46f87fb1032 0x2b4e31588829587) (w 0x2bc631786271111 0x2bce43c821d1141 0x21ba4e0c9c11035 0x237a597c8610c5e)) (q (w 0x14aa59ac8750c0a 0x28243d047398e72 0x2844034a0994e2 0x104c3dc4a7190f2) (w 0x1f963f2895096ef 0x203a4a8c1b5153d 0x211a5bfc8070c62 0x23725c6cbcd0c56))) (q (q (w 0x2ed64428b938c56 0x2f3e4308605110d 0x22ea5f9c1b30fe5 0x6d43744a1b9436) (w 0x2fde1468bfc8dd3 0x1f2a17cc1bb05f1 0x218260fc7d30c62 0x20ca614c8690c62)) (q (w 0x30ae007800d0012 0x30be0dc81b50f7d 0x30bc3e081bf0fc1 0x30be146879a837f) (w 0x18b46134c31881a 0x22fc0b18886984f 0x217c1298b729893 0x1fb428c88a698a3)))) (q (q (q (w 0x6ec0e187c098c3 0x1e840dc879c98cf 0x8341024c6798ce 0x734142833c98ff) (w 0x326618f85fa9913 0x30aa569caf115a5 0x264a64ec323063e 0xc845228c9f87c6)) (q (w 0x328e2f28ce11506 0x329e2478bbb0d81 0x2362656c59f089d 0x3222578caf115a6) (w 0x58c4604c898646 0xf842e24caf9112 0xa4465aca7312be 0xa345c04cb98852))) (q (q (w 0x1ec40b187aa997f 0x331e0d581a7011e 0x2eb2665c35309d1 0x2b0c46b4bad8646) (w 0x2dde5bb88a29587 0x234446f80cf0ff5 0x33e44388951082 0x2106444823511b1)) (q (w 0x1c4639f84130e21 0xdb439b84751709 0x2e161b684a888eb 0x2ede0068009176d) (w 0x226a4f1c8f913c5 0x69c0508a7102c6 0xe342744ccf8356 0x2412274c4a70956))))))) (q (q (q (q (q (q (w 0x2fec43e4cd386da 0x33560e6819297f7 0x2a7265fc1f7197d 0x2eb419e4cd987c2) (w 0x54c43e4cdf8392 0xf0c51a4ce58fd6 0x2a7c54887f099cf 0x33ae0f3859299d3)) (q (w 0x22ba496c92d04ed 0x12d443d4bcb9796 0x18cc5694ced8f96 0xfe629383f895a7) (w 0x1d724a8c52312a1 0x181c647475d8c5a 0x292e3018a4a991f 0x2b0241dc1f91075))) (q (q (w 0x18143b445218a42 0x2b063038b0e8ed3 0x2452115c62f0455 0x7ec1a549158c56) (w 0x2c3e0f18c008697 0x166a0c0c62f0301 0x147417c459b8ab2 0xdae0f0836a85f3)) (q (w 0x1ba255ec52d1579 0x18b44ff46e98a3a 0x99e2ac826693ff 0x1cea47ac66d11e9) (w 0x16dc4a445238a46 0x25260f089f08e77 0x121a33ac66b0ce9 0x14bc24744878a3a)))) (q (q (q (w 0x252e28e894a891f 0x182a2bfc6270afd 0x155c0f6460b8cda 0x13e28e804e83db) (w 0x65a290c66d0a41 0x149c61341978cd6 0x27c62ad8b0e8a4f 0x68a55ec6071579)) (q (w 0x147433a41a38512 0x121e0da84868513 0x13a28ec1b51295 0x104c1fd404f8cd6) (w 0x94e12986da8ceb 0x252e3dd84b70f39 0x2c3e3ec862f0f95 0x1f4a600c95d10f5))) (q (q (w 0x309e40787b1036e 0x2d72677c1b70f3d 0x23043fe808f0366 0x1f025aec81b0f7a) (w 0x6c43fe4aa39546 0xc7c6364cf19036 0x33d654a854899e7 0x33ba67bc31f0679)) (q (w 0x2a22677caa30362 0x223267cc54509ae 0x12dc3ec45018a02 0x12cc43f4cfb915e) (w 0x2fcc408487b90f6 0x1eda5f9ca090f66 0x6c43f94cfd811e 0x2ce61ab8b3899ff))))) (q (q (q (q (w 0x13e2067c0cf1191 0x5441854d0188a2 0x6c43fc4d038636 0x1b3c10e4d058fb6) (w 0x221455f88d49a0f 0x41024abf8ff2 0x78434482990d7e 0x15542ac881e8003)) (q (w 0x914154820d0002 0x8744ff8c5904f6 0x255450e8681046a 0x58c2da86a70d56) (w 0x81649288148003 0x2a8c3f081bd0f41 0x21ec443429999de 0x29b43178cfa8aab))) (q (q (w 0x18bc46249ff9802 0x316c4074aa390fe 0x41624cef98e2 0xa2c19e4d098142) (w 0x3240c580c49a17 0x62e1e18aee818b 0x4fa5f3c0a517cd 0x1752686c0f9038e)) (q (w 0x71c0c74d0f888e 0x50c1cd813e9a23 0x1c4e38983f88737 0xd2a5c5c06f1715) (w 0xd2e6568a05049e 0x101215bc2b713f9 0x3b42ec49fd9402 0x18ac4534a0581d6)))) (q (q (q (w 0x2054293880a9a27 0x345e21484089a2b 0x22ba68cc44b02e5 0x291a68dc8150a5a) (w 0x14bc44d4d1d876e 0x1f3a639cc73101e 0x290a68fc7c10a5e 0xdbe003836f08b6)) (q (w 0x116e37b852f1055 0x1022521c5eb1a1d 0x14b437b4d0f80d2 0x293427c49439286) (w 0x34861df84f8949b 0x2282691c52f1145 0x205a692c8150a5e 0x14a440b4d239a46))) (q (q (w 0x126c27c4529917a 0x13fa693c4f7083e 0x2b72694c3c51556 0xdb43938b6503d6) (w 0x21e429788068e4f 0x34866908a849a57 0x34b654283c909f1 0x14be402852f10c9)) (q (w 0x116a598cb311509 0x2bdc27e8d2d01ca 0x116e3658ad9094e 0x13dc17181d71a3d) (w 0xedc520452f8a5e 0x11c29688169a3f 0x13dc68f8d269a5b 0x349e27b85431a46)))))) (q (q (q (q (q (w 0x219e402852d10cd 0x158a693cd271a59 0x349a2b1c40912fa 0x14a427b8d23084a) (w 0x25f63c18b448a53 0x11445428bdb09ee 0x347c2a14d238a52 0x114427c84f71a46)) (q (w 0x347c5264d238a52 0x114427c8d231662 0x1f42691c52909ee 0xb8c0eb87c10a5a) (w 0x1602296c86709ee 0x185c2a687750eae 0x2b841aa85691542 0x196427c8bdb0742))) (q (q (w 0x12b432f86630cca 0xedc56d47d18b2a 0x112c22b83551286 0x346c60887830fa2) (w 0x34a427b85470a5a 0x2aa23e8c5290d96 0x139c1c68a3903b2 0xb5251cc6cb09ee)) (q (w 0x1d8402386e70d8a 0x15342ea85810526 0x2a5451c8aa108f2 0x199427c83a1076e) (w 0x14a427b865f0cc6 0x26fc29688670d96 0x348c3e889be8a5b 0x2bbc56d89428fa3)))) (q (q (q (w 0x1f42433c6cb1a52 0x348c36584f7084a 0x13dc69186cb145a 0x26dc11a85868fa3) (w 0x262c3ab854d1a56 0x61430a8a6f0eea 0x193c256852f0bb6 0x2f6c2a185470c92)) (q (w 0x34944de8a851662 0x197c33186650cb2 0x1b41d084f70fa2 0x14a422884fd09f2) (w 0x347c5268542830b 0x14a422884f9030a 0x1654296418589ee 0x14a451c87830896))) (q (q (w 0x2a5427b85470a86 0x346c3658867076e 0x14b60c284f70a86 0x14b2134c6c504d1) (w 0x13dc0c286cb084a 0x1e345268b30830b 0x14b627b84510996 0x1b2c2a18d1d10cd)) (q (w 0x13dc0c285290a5a 0x61429686cb084a 0x116a0c2c52909ee 0x11444808af71482) (w 0x116e0c2852909ee 0x33044808d1910cd 0x13dc0c2845b0d96 0x2c8c4af41858a52))))) (q (q (q (q (w 0x31cc27b85471482 0x13dc2a18185129a 0x61463984f7084a 0x27240138208830b) (w 0x9e2b78565073e 0x2a121cfc46306a9 0xe222dc3530896 0xe6095812d01e6)) (q (w 0x21bc3f489d910c1 0x13de2c4840488c7 0x2152294c56d1771 0x317c2b68561042e) (w 0x14b60718102842f 0x149a297c60510dd 0xb8c3ec46598e26 0xbc01584a88cbf))) (q (q (w 0x6140b184f0805f 0x1f5463d88108cc7 0x58c32c466598ce 0x56418d86b48cb3) (w 0x235a35ac3a9030a 0xb8c338452f8a5e 0x6143c78c2c8ce3 0x1c4e21b8c0e8d97)) (q (w 0x104c04987110a7d 0x17a45764711830a 0x1e3e39885268eaf 0x1f460c286dd0089) (w 0x1b2e18d81590d95 0x13a42ac0e7125d 0xb14408404f92aa 0xda448b4867916e)))) (q (q (q (w 0x248407385d886d3 0x25b40d34901894e 0x4840a04917830a 0x18c4331494381f2) (w 0x25364ab830e8cc7 0x22923aec2350eb9 0x2c4a4dbc89d0cda 0x23124decc6d0cda)) (q (w 0x11411a89610cda 0x19b445b49bf830a 0x8d45174a39917e 0x29362ba8c20945f) (w 0x29be3f681b10f9d 0x2fd2554c4131601 0x7dc5c04a27944e 0x2aa60c28aa89603))) (q (q (w 0x1e3e0c2878f0351 0x2c8e44e866b114d 0x201a554c1bb1551 0x63a598c7cb0372) (w 0x25b43664b818266 0x61453c496d830a 0x2ee6612881494f3 0x16fa607cbaf193d)) (q (w 0x181446d4c258af2 0x23ce0c288f298cf 0x69a067c0cf1031 0x6140d541a7830a) (w 0x124e0c284928357 0x14f22a0c1850a81 0x6140d4453d830a 0x6b60c281ac8353)))))))) (q (q (q (q (q (q (q (w 0x13c2279c18509e5 0x61427744f1830a 0x14fe0c2853e89df 0x125a29dc1850a75) (w 0x61424c4497830a 0x12560c284948933 0xfea27ac18509e9 0x6141fe43fb830a)) (q (w 0xffe0c283fe87fb 0x27124e5c1851395 0x61447e49c5830a 0x2a7e0c28a9e91fb) (w 0x2b5a56ac18515a9 0x61447c4ad7830a 0x29de0c28a7691f3 0x1e5235bc1850d6d))) (q (q (w 0x6143c94795830a 0x24360c2890c8f27 0x2df2333c1850ccd 0x6145cf4b7d830a) (w 0x2b460c28ad0973f 0x1b025d4c1851751 0x6145b446c1830a 0x1160c2804496d3)) (q (w 0x23fa00fc185003d 0x61442748ff830a 0x23d60c288f4909f 0x2e4226ec18509b9) (w 0x61439d4b91830a 0x31760c28c5c8e77 0x325a567c185159d 0x6146164c73830a)))) (q (q (q (w 0x32460c28c90985b 0x31ba640c1851901 0x61462b4c6f830a 0x15fe0c2857e98af) (w 0x10fa0c0c1850301 0x6140c1443f830a 0x325e0c28cd08307 0xc1a305c1850c15)) (q (w 0x6141e84307830a 0x14e0c2805287a3 0x286a312c1850c49 0x6144964a1b830a) (w 0x109e0c28426925b 0x33a233ac1850ce9 0x6146634c9f830a 0x2ef60c28bbc9983))) (q (q (w 0x329a4f1c18513c5 0x6146674ca7830a 0x14060c28500998f 0x1e024b8c18512e1) (w 0x6143664781830a 0x1b365c788dc830b 0xd5c045891b102d 0x19541f08405080e)) (q (w 0x1f6c3bc81af084a 0x12b452384df1162 0x109451685470f1a 0x154c19d826489bf) (w 0xd5c2b6855f0b8e 0x1ee404886551236 0x1f6c26f88a303b2 0x6860d0881703ae))))) (q (q (q (q (w 0x682132c78d1161 0x6862a38265035e 0x2260e8808914a5 0x24d219dc2e91451) (w 0x255455f8a298b46 0x54414381a90d4e 0x221440b85fb0366 0x1fe43d3833b10b6)) (q (w 0x2e3c46e8a5309aa 0x68404484370f72 0x216e04980448113 0x68421b87b90112) (w 0x1d1a044c4df1146 0x20ea0d0c6f10d5a 0x16ac1aa44df971e 0x15b4610483b8f0e))) (q (q (w 0x294c52387790b5e 0x2012667c5d1157f 0x792134cc7904d2 0x157c2128d2906e2) (w 0x132c2b685290ac2 0x2afc2e983ef01de 0x2a220f2c4cb199e 0x136c41d8be10672)) (q (w 0x291c4e381e50c32 0x2c0c0f2861914a6 0x1cf461181e50c32 0x25bc24c40898112) (w 0xce42de854883cb 0x10ac2dc8b1487df 0x1a9c4cc84f089b7 0x69c5488c748a53)))) (q (q (q (w 0x1ebe65087ae8a93 0x6aa4e3c0910355 0xedc4af4abf811e 0xdb410487229607) (w 0x148a391cc670bf2 0x58c4638d0513a6 0x221445685450326 0x18843248337065e)) (q (w 0xd5439b847508ee 0xf7c2a98589174e 0x205c2048567081a 0x41c091802b0062) (w 0x195445e892306de 0xcde63385f906da 0x2e9c2a98b6515b9 0xcdc1b683b70786))) (q (q (w 0xcde2fc8c67000a 0xee41b7c553141d 0x11d61b68727174e 0xcdc23a83c706dd) (w 0xcde2fc836d18ce 0x1c8c3d38441174d 0x28dc033895f18ce 0x1419b8b6b0aa6)) (q (w 0xbc39340678bf2 0x319c26289fc86df 0xf1e2fc833706da 0x28dc1e3806706dd) (w 0x17c2033c5f9066e 0x319c2fc833789a6 0x110659c83fc878f 0x17fa23ac8f70a7d)))))) (q (q (q (q (q (w 0x11de5768257057a 0x13e22ffc8e707f9 0x141c25688bd08ee 0x19d429f85410742) (w 0x228c33086550826 0x19d646e8c6700ce 0x99423b840d0bfd 0x1cfc33a88c70996)) (q (w 0x6ac35586a50e2e 0x319c3308091036e 0x19c45186070bf2 0x19e1e387db0216) (w 0x17ec2d1855318bd 0x10bc1aa8ba70676 0xa445cb8273126a 0x2e3c26f80670f72))) (q (q (w 0x205c2fc8c670ada 0xea411a873a80cf 0xcee052840884cb 0xd521e3c06710e1) (w 0x13fc222847787c2 0x1e940a588bd09fa 0x2841fe44df8352 0x103c282853e8bf3)) (q (w 0x19d64d283fc8bff 0x19ea391c1510351 0x14fc1fd8ca900b2 0x67e0cf81aa8e77) (w 0x34437d48e7811e 0x1e4130446f88de 0x1de412c8a8c80f3 0x4ac06881a684b3)))) (q (q (q (w 0x251c29d40d18212 0x42633684b3121a 0xc7c0c48a1f0bf5 0xa2c2fd49238646) (w 0x4cc07e80c11912 0x4d466f41318262 0x19414880c10086 0x287e3dc87db00ee)) (q (w 0x66251bc2e70bf5 0xbac51b4b398262 0x204148833d146f 0xac01289231672) (w 0x1f6c0728a1f0dfe 0x2522491c7f90f72 0x191402a8a1f8486 0x6b4185830d09e6))) (q (q (w 0x242c342872f12fe 0x14ec3a4873f0e82 0x13f445e81630a0e 0x13841c984e308e6) (w 0x3242068149095a 0x4c012812310e2 0x41c2988893119e 0x7450f44e38cd6)) (q (w 0xc34279864500aa 0x1cbc4bf81ad0616 0x1cfc3a0890b0d0a 0x141c29d851f0e92) (w 0x13f445888bd02c6 0x48420684ad10e2 0x1bfc064814901d2 0x82c33584e30086))))) (q (q (q (q (w 0xc9c2fd88dd176a 0x2214188831f031a 0xf1c44988cf067a 0x28dc0418077020e) (w 0x1fe440b82910102 0x17ec145889889c7 0x4c40c78323063e 0x692098c7f909c6)) (q (w 0x32c0c884e381fe 0xd5c20288a28a3f 0x1ca4486849707ee 0x6b41d086a90d5a) (w 0x22f428381631366 0x48425684fd1162 0x63437f814901d2 0x19ac28f805d0172))) (q (q (w 0x2e4c2fd88dd0086 0xcf4442831f064e 0xac0458107078e 0x3f4292405d946e) (w 0x17405b828b0bf6 0xc8c5c08c8880bb 0x248c098805d0102 0x6d43ed87b90ff2)) (q (w 0x6bc40b81b90376 0x2e60d280ca80bb 0x4c604083230329 0x17ec14580430171) (w 0xfde09880ff01fa 0x4fc0c780431931 0xfde0988a3707ee 0x3f40c68d0b0bf5)))) (q (q (q (w 0x33dc2fd451f946e 0x147c09f80430176 0x4c60988a3707ee 0x6ec0da87b90ff2) (w 0xfde02e81af102e 0x147e09c80ff0171 0x2041918c890332 0x1b8c2fd4525850a)) (q (w 0x2d1c51b831f030e 0x1ee43fc8525146e 0x1740d781bb036a 0x205a02ec81707ee) (w 0x17602e87db0372 0x1ada1fbc0bd0331 0x17ee0d685259216 0x231c3a0c1af023d))) (q (q (w 0xdac16b489980ba 0x1ee40db88169247 0x151a44cc7db1132 0x3c402e88c7035e) (w 0x226402e88c7035e 0x30e05280c280bb 0x3c60c8813b0195 0x2b4209dc3270a95)) (q (w 0x265c1fe4899846a 0x178c2fa829a932f 0x19ac36688da8bc7 0xae432645f58cda) (w 0x1b3660e88188573 0x6a250fc73109e9 0x271a568c71b1216 0x19d632b80910cea))))))) (q (q (q (q (w 0xc3259cc96f0929 0x69a121c2490486 0x10ec0a5849512de 0x2e061f08bdb09fe) (w 0x1c5c24a83a307f5 0x1aac1ad83590e52 0x19540d586750d52 0x1d1a5f0c0910cae)) (q (w 0xfea3a3c3fb134a 0x287c3d249a595a2 0x152443e4a1f82c6 0xf7c58a4549993e) (w 0xe2c2af4ad18b1a 0x143c365455f95d6 0x77c0f185868d97 0x2bae05081ac83c7))) (q (q (w 0x199a60ec4290b89 0x141c29e4a4f949e 0xea42d98aa898bf 0x20c21780ca9553) (w 0x22bc303886e98cf 0x187e174861e98eb 0x1af263cca150ccd 0xedc5af46bd89c2)) (q (w 0x2d7e48384070812 0xd5264cc50909e5 0x76453a845b14ae 0x72c67c4ca1855e) (w 0x334638c890c999f 0x16cc31683a9149d 0x15441c58c14949f 0x267440c4c1591e2)))) (q (q (w 0x33a61d484f4933b 0x35c22f80550df5 0x2c341e8884f07ba 0x243435681a90032) (w 0x23f41c081510d82 0x12c438246fb89ba 0x2443a344af895e 0x1c462db87108963)) (w 0x13723a3cb8f10e9 0x3262427c66b0a32 0xc9982b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,710609924673056132605642268686),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,846849518679326666305661681736),(16,127242025229758921382625287),(19,118761216090310),(22,15167774855),(23,118761685377159),(26,15571108008),(28,209530010094338696736556621852831749666599765115322385),(29,16912441374),(34,46),(35,1753174),(37,1450038),(39,1032515439619671655611281924127),(41,316949526648482626907777875994),(45,126033247002113479417102347),(46,1982497),(48,6936745973573070520459),(49,111611974123661),(51,16241319991),(57,1058470171944501387),(60,71333560125763489681776779),(67,61662153550824910076674192),(68,16711950465),(76,127558450012336),(79,122406174417886809864421391),(90,98967925956662),(92,7822212208757929246856),(97,62871780292669494613074056),(98,62871116281940435107168392),(99,7637731257222756966542),(103,76171477229674284435521568),(104,708186330525489717430808944659),(108,19949416080169151672434694),(110,534854176828936409132123234440),(111,846764701413171340),(120,4401797920247394928487996469682316),(128,139102785249468),(132,302093943945603180294874783824),(138,8634062634125302005960),(143,15100805265),(148,133604488110110),(151,136905506881749),(152,73145915751938466287632529),(157,16980467869),(180,1825580289944514897476308764278790),(184,14631010459),(185,123709286916303),(192,38689980141187678482087983),(193,11693407055853687609605208276125465695437935886367),(194,10551893420373096783894),(197,129207314800787),(203,14020088509750865256508),(206,118761685434503),(207,272361317486802147735217815566),(208,11621804568401846419473),(209,136903426154641),(210,14228791441),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(214,1288046537603203086),(223,85772108308513),(234,15100747921),(237,941366132379713688),(241,13355992209000575352867),(242,10588962570899571654678),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,511805950012342415712345062848172661473346),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(254,2900067),(258,11142887323309734871054),(260,11275657350),(264,1639378441399263276),(267,138555177124066),(270,11142315338119512449038),(273,128105185681579),(277,11585037196439035723823),(283,896305464738879200474060775435),(284,16617114724944771795730637837180223498),(286,11544125578),(287,15704875146),(289,11585104777371481120794),(293,15100780689),(294,702614872076328991),(297,130304208887976),(299,16711876792),(300,16711811245),(301,61661120465599488792330378),(306,264946674421302480245042307086),(307,37480722140563735033741346),(308,14362542103),(313,13490323601),(324,37783285817036593588559932),(327,13892919441),(332,85772108693537),(333,1378133375302656018),(335,12081062034),(336,16241819827),(337,16241811602),(343,15101190289),(347,16980025523),(348,139104596992181),(354,86441553765684210439553055),(356,15385071005063971299375),(358,117570471175457090184601610),(359,139104933011691),(360,128107333386409),(361,109411771653779054783848495),(378,6936754982421794029713),(380,309514329630174494103362068497),(381,15101198481),(382,9298280537012527562924),(383,10551974489564368805902),(387,2596420805395902334365444822269983),(394,9298276025712023183453),(404,2393596696664114799487050347364366),(411,16711868569),(413,936862535235281035),(419,1933481),(421,1139547061408850146),(422,14794739153262386675778),(430,1468216364308684806),(431,15168250022),(434,113812943519879),(436,968386083560824967),(437,247607957310063223079140941863),(439,972895730904719498),(456,65289410746625098329038998),(461,455612715245090992391564951686),(462,1049431081818857606),(463,8966104026902922166476),(465,2028466291749516073564784185065478),(472,12175256455500821782538),(473,14698102867),(474,53199119357155448965939336),(483,1982583),(488,2596450522304369846279297107755034),(493,136905507037391),(494,12765561280205473407007),(497,98968060395688),(503,128108205899953),(505,139103993274572),(507,63173310847861194681909393),(508,12322906976431257542726),(509,12322920481182758551566),(510,12322920481182758518798),(511,12322920480632667160590),(527,123708951314630),(531,272361015070861788942319140878),(537,123709286916241),(540,8707872122370828664976),(543,8458366497383761163934009743867930),(544,827009236169488605247933964302),(545,1522266157712302098),(548,118211795427475),(550,15101198493),(551,129758144512172),(557,1094503367010066638),(561,94909310618605151255388186),(565,13356510121307851415599),(567,16617236399593237087901235419493253126),(570,10589007612394074669088),(571,130306356633800),(577,1121529913650372809),(578,16711655597),(579,38689205305894379926560790),(583,316949526648343008170691780630),(585,12618104419557713788998),(586,12618104419557713788950),(587,12618104419557713690646),(588,12618104419007622332438),(594,7933045819780329840787),(599,123314123386405015691821122),(600,272370990074094800674102657041),(605,139104933011672),(607,130307900211400),(612,1008919573678522415),(616,119311441690777),(620,113808983597127),(621,71032989103035038140342478),(622,316949526648482647250957893664),(623,5801368381260179678172801967317006),(624,136903761952921),(625,941338644052091025),(628,74961665925842512922214550),(631,12765696388745191374922),(632,12765696388745191374874),(633,12765696388745191309338),(634,12765696388194831515674),(635,8744815161659289624774),(637,986403781008212107),(640,1540348728224276502),(653,2515266406971510306941989988876316),(654,38689205305889981880049678),(655,458091013175318998247556653196),(656,12987052816778052313120),(657,316941969902744220258676195350),(658,1292603469987758190),(659,12765628834750780792858),(660,10588980588047464284186),(661,104576695564619044209549341),(662,954879131560116373),(663,136355146293354),(669,12987084341976316444752),(670,12987084341976316444704),(671,12987084341976316379168),(672,12987084341976047943712),(676,10552519480644684996630),(677,16980467900),(679,10551929453568162258970),(681,16242262243),(682,1117015867252219962),(683,13872528070710259392600),(687,1044959372726902990),(689,8560307178080120127665),(693,197919140020264),(701,136901547172019),(703,63145347830456800377835441619514777626),(709,130307900383444),(712,1013429227600076960),(715,127558517186767),(717,32947139636544433371283490),(718,11812020305),(724,1058470171004977307),(752,36272091504896278249619508),(753,37481017324501010477375506),(760,16711876761),(761,16980582636),(762,16241401953),(764,100949364581849157786263583),(765,316949526648482610962644516878),(766,139104865894605),(767,106390194929469433955590176),(773,63145469517485875874361892038716915792),(783,136905507012789),(786,292170776262191395368325029902),(799,127558516875431),(812,264946977058590268120166260767),(815,8633760840166997958711),(817,12765561280206010277919),(818,123155504037921),(819,1909596618937516142),(823,14351864145614343323654),(824,559608744307974275205311963158),(825,14499438098204019736582),(826,319412711566921236721759862801),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,3449143),(832,3481903),(833,136903627710614),(834,3547451),(835,936862532081139847),(836,14499591230488700059682),(837,14647165183078376472610),(839,11585118260682304167978),(841,127557308850321),(843,3449113),(844,3514649),(845,3547417),(846,136903090577553),(847,12617969311018801094687),(848,9335146994218279608473),(849,113253321924623),(850,3383583),(854,3514655),(855,21270041529265293084488902648961122329),(857,14794739135668052885538),(858,309517351981630540618521722909),(859,1945625415956480110),(860,3187043),(861,3187015),(862,9335174031208602861721),(864,316949526648482611512735907862),(865,1058466323519676623),(866,83568722632727),(869,4928942484120846370365938355101725),(870,139099764621342),(871,3547439),(874,16711950489),(876,3186995),(877,98967590625448),(878,128656685785135),(879,76473745663672971553325268),(881,55616823422429918951276689),(883,3547447),(884,316941969865886791146456473629),(885,9298140877039728304144),(886,134702188167317),(889,930969599633477189229053665305),(891,80273610948638),(892,9187577555673994117318),(893,95792116569996409354217539419750398018582712051556381),(894,14942313105852063088706),(895,133050705985670),(896,810742502202245148),(897,1116972981198831736),(898,15052993570294320398402),(899,1053922586415644778),(902,12212194965348715659298),(903,1139539913509396685),(904,316941969902739739749866799121),(905,15101264017),(907,3481935),(908,3514703),(910,3187027),(912,27808651491856696322809878),(913,10551803340134145040398),(914,2974031),(915,972895730904678534),(916,3449175),(917,3514711),(919,3383643),(920,2842911),(921,931039717589282766653393403976),(923,118761685926095),(924,309517351944682983435171766286),(925,144821174244834347997701456513360710631421721821623598299004125190),(926,136905506955477),(928,15100682273),(930,1135026959375114270),(931,16711122998),(933,37783285790007848596078624),(936,133606435258439),(938,123314123386407213708361757),(939,136905506881717),(940,32644945066125572801159182),(942,264948790484262719457119920175),(943,1121520016837714127),(946,128651182932074),(947,35666890738833512875638809),(948,11437526291494759424041),(949,12685041810),(950,1801508028521545780),(951,118211392790675),(952,12081062027),(953,316949526353235657380768178207),(955,124256894943367),(956,16712040656),(957,114363102478407),(960,316948317427429538154762461206),(961,15839396001),(963,139104933011692),(964,138555109933185),(966,136904298914000),(967,264946977058585738679398121486),(968,139104529907893),(969,1873567821918552174),(970,1891582220428034158),(971,65894353330339971014918343),(972,16980541601),(973,13960085673),(978,10551947470165694996494),(979,16711876777),(983,963849490866233359),(994,684627416971264024),(1000,15705161839),(1010,16913219707),(1011,10551929453568162258958),(1024,133605831123122),(1038,13960323245),(1039,13355929156955920621615),(1041,80273610948662),(1043,80273610948666),(1045,927821796849270862),(1046,136349911801884),(1047,14315123807345938333762),(1049,981864992377716826),(1051,98416425255046),(1053,1139547611231584456),(1055,272370687658154441881203982350),(1056,1135035757279698987),(1057,316948316947796189387226865689),(1059,1135006073687965820),(1061,1067467474789310662),(1063,309521886412770365600757448733),(1064,6936754982421794078865),(1065,116009685147786),(1066,12416606359),(1067,36573216146123571549315086),(1068,136903694557337),(1069,5301739535),(1070,309521584181315461944201969689),(1071,133606435012778),(1075,708169410360348741612343779360),(1085,1008923972396064826),(1100,2596450522304369891297699383599130),(1108,810742502202146832),(1109,134702188298408),(1110,14631002247),(1113,50031403196443),(1114,7563885732483294199953),(1136,1094495120471548102),(1137,119311240405195),(1138,113813011112078),(1139,272361317486802147735217815569),(1140,1135035764528775372),(1141,55617266144289887205113992),(1142,3449209),(1143,1008859099196284955),(1144,133606435258566),(1145,2596448046424512636448182318333984),(1146,299617157098822180734593597472),(1147,2892063),(1148,1860057023036440686),(1149,133605831139541),(1150,316949526648482647250957959200),(1151,316949526648482647250689458208),(1152,1094498968762245330),(1153,972895730972352647),(1154,977397681265098894),(1155,116562259992721),(1156,954876934080757899),(1157,3547423),(1158,1927611017446998126),(1159,8080601732130087682126),(1160,133605360902291),(1161,117570471193471488694116358),(1162,114852675792881974466011165),(1163,292170776262137352172796592150),(1164,15705260155),(1165,292180448849430005111681392654),(1166,968387729405624455),(1167,16644751479),(1168,133605831098514),(1169,421969743123305908487784679338599533338646),(1170,11142328875306673487886),(1171,1135043461982617785),(1172,14020088512500382261301),(1173,118211527385238),(1174,272361317486802147735217848334),(1175,12416606354),(1176,136903090634897),(1177,7490080713748104462364),(1178,16712040624),(1179,118211392749710),(1180,123709756276890),(1181,1121523864993988761),(1182,103914385932346),(1183,123709555335328),(1184,1058462474557808840),(1185,65289927079803932852248712),(1186,103914385932318),(1187,3514721),(1188,2028404386284037923462673126735878),(1189,9150269686874108518416),(1190,10588980569902770634778),(1191,2596450515956845183492593700569114),(1192,10551974491763392094230),(1193,8389615670),(1194,3416379),(1195,2580767),(1196,1134987379708313724),(1197,1008886590141939808),(1198,1116976276444995642),(1199,118211460325578),(1200,136355146301483),(1201,123708950970521),(1202,120410416455834),(1203,3383607),(1204,940873120095352198417707663405),(1205,65289853400915678606860424),(1206,2393519944684095028252201565020182),(1207,2810143),(1208,292180448849430005111681400854),(1209,3383639),(1210,13959831657),(1211,2547999),(1212,136353267245134),(1213,1117015867252219958),(1214,129757473333456),(1215,3416445),(1216,1121530462063755417),(1217,136353804115998),(1218,123709622001783),(1219,136347428249630),(1220,16643973150),(1221,1094498968963571890),(1222,136354475204704),(1223,130306356682952),(1224,1135035764528619696),(1225,1139547611231699122),(1226,133606502391978),(1227,13023896755983721480206),(1228,3416411),(1229,2842967),(1230,138555109154846),(1231,1117015863091470423),(1232,118211460325518),(1233,1139547611231748312),(1234,272370990074094800674102657038),(1235,15101190304),(1236,1117015867252736089),(1237,136354475286558),(1238,139101979672721),(1239,136354475286582),(1240,936862535235272838),(1241,27808651491856696255627278),(1242,123615100291544634567647238),(1243,1117015866715676750),(1244,120410617798795),(1245,128656685785118),(1246,9150593965844059193473),(1247,9150639026026702135339),(1248,1135030261869674529),(1249,9298212975316300472413),(1250,272361317486784133336708333582),(1251,10551893412126692392977),(1252,13960028327),(1253,316949526648482611512735875086),(1254,14564270256),(1255,98967590600758),(1256,128657893744736),(1257,1135030266030686301),(1258,14563532854),(1259,114363101986951),(1260,94905289007684416478355482),(1261,136351858401432),(1262,6494024117452704669832),(1263,8080646800016091431062),(1264,122407096840672632358789126),(1265,316949526759199147637865119800),(1266,15168225427),(1267,113812742193233),(1268,9298276039463032750258),(1269,11812053073),(1270,21270183535853054370894114311654572088),(1271,130307295944872),(1272,4612231018310374096936),(1273,15167701063),(1274,15167184935),(1275,13872496542762679066649),(1276,91277958146518317667762190),(1277,8264825958692135837751),(1278,116562125734086),(1279,9150639020530688024665),(1280,14228791503),(1281,1058466322848465038),(1282,133605830647955),(1283,1094498968963571893),(1284,85771571437601),(1285,16980467893),(1286,1094498968963571858),(1287,15168225414),(1288,16980082805),(1289,1053941280395296891),(1290,3481963),(1291,16242262139),(1292,16980476085),(1293,86446830160536372779540512),(1294,3416427),(1295,302084875673628346787643514894),(1296,1094495119666118810),(1297,128656685883470),(1298,124806650798248),(1299,972895731106341016),(1300,136904969683117),(1301,129207784661197),(1302,15101264079),(1303,896337199484379458005610487855),(1304,15570952337),(1305,114363102470286),(1306,129207784521866),(1307,133053323509913),(1308,1117015867520983130),(1309,118211393175753),(1310,118211594018951),(1311,10470252679),(1312,123709622509772),(1313,1139544310817661106),(1314,139103456174248),(1315,136904298930380),(1316,9150688561780017922200),(1317,113643749955257344492765209),(1318,1121530462868963497),(1319,38689980145717118780432426),(1320,1135043461982617789),(1321,15101231313),(1322,9150598488137598763160),(1323,15101141152),(1324,139104060383445),(1325,136354072551514),(1326,1094495120471548054),(1327,129207314784410),(1328,133605361361050),(1329,1058466322915647686),(1330,118211594494102),(1331,79168461332495),(1332,304559849242337851056201089046),(1333,1139547610560618685),(1334,136355146326136),(1335,7600761203478323535903),(1336,113253590360079),(1337,8634058129426297249996),(1338,15101173905),(1339,316949526759199150936802656312),(1340,316949526648482644502111731738),(1341,8966176093292985958600),(1342,14027399334),(1343,134156727967954),(1344,10588980570453130428442),(1345,16980541613),(1346,1053962723422486732),(1347,1139547057851531384),(1348,15101231264),(1349,15839592617),(1350,16711811248),(1351,2596440612436383308479007469862934),(1352,10551947470165694996502),(1353,2028466291749516060052333485178886),(1354,123709622419609),(1355,1103511116020621519),(1356,316941969755170267668999782422),(1357,1013428127618662560),(1358,8634058125577939419334),(1359,10551803340134145040406),(1360,133605831155925),(1361,128657893843040),(1362,118211594543254),(1363,12765709902292852490266),(1364,316944992401814773203051208721),(1365,114363102093451),(1366,1139539913509298381),(1367,1117015867454570701),(1368,684613670324084766),(1369,129207314800794),(1370,9335174031209609765079),(1371,10588962553855329320982),(1372,777500098112319328614452002875),(1373,1135035760770383977),(1374,26599578080272879938953242),(1375,10551749296938616537105),(1376,11437373169657520209951),(1377,94909975115782900746747951),(1378,129207784546506),(1379,15101198525),(1380,15101190297),(1381,130307229155533),(1382,133606435135701),(1383,316949526648482626907777941530),(1384,8707921672962785812686),(1385,15704498299),(1386,316949526648482624708486250518),(1387,316949526759163106193173790745),(1388,118761685926023),(1389,114363102478471),(1390,124259244040358),(1391,1013398437247467658),(1392,1135035764528775371),(1393,307044494512725194975226642484),(1394,136904366031017),(1395,88517128732688),(1396,133606502391985),(1397,10551893420373029634070),(1398,16712106200),(1399,14698496147),(1400,16913350779),(1401,91282533384915406173888526),(1402,9150688561780017725592),(1403,129207314825421),(1404,127558516875407),(1405,9150598489787470610632),(1406,492749140259787098854652861109890529427490),(1407,9298276039463033012434),(1408,138554170015913),(1409,986406529854464205),(1410,247615211787444229074806390802),(1411,129206576586928),(1412,900812294585450633),(1413,1121530461929537689),(1414,3514715),(1415,128653062004760),(1416,103915124400182),(1417,1116991675178483832),(1418,8707921672962785788108),(1419,139104530301141),(1420,138554170278089),(1421,5838848023),(1422,15839133801),(1423,123709018054801),(1424,123708816728209),(1425,1135030265225158734),(1426,118211594076295),(1427,7896134288640320413774),(1428,932325396946477110),(1429,13960085613),(1430,127557308907629),(1431,15704481846),(1432,83569393745953),(1433,9187573047126564462797),(1434,138555109113975),(1435,1139531116543705242),(1436,10588962571449663111190),(1437,9335110971468910543052),(1438,1017931177355690118),(1439,31737992492042912719716392),(1440,128108205834441),(1441,86441553801713007995387935),(1442,15101255840),(1443,103366442352785),(1444,1121530463943221474),(1445,8966176085046648750284),(1446,101716369547318),(1447,14698561611),(1448,118761684885527),(1449,129208186962093),(1450,15704481822),(1451,64080005226082965445083276),(1452,896305464738879200475201789994),(1453,15839395985),(1454,86447494243329625943932975),(1455,986404880519405710),(1456,16980476061),(1457,16980222109),(1458,972895730300936330),(1459,968388282986668167),(1460,12322920488329584156742),(1461,124259244040326),(1462,127557778923686),(1463,118761685852310),(1464,16711958694),(1465,133606502392010),(1466,85222352937094),(1467,1089984369185792081),(1468,1139540463869247693),(1469,1139544311555875029),(1470,827042477755603665680176070728),(1471,14630739998),(1472,4807473355764454970251643141218326),(1473,1139547061408858329),(1474,118761685901462),(1475,15168250054),(1476,15168364745),(1477,114363102224523),(1478,1135006073687965819),(1479,2072825),(1480,10551785325185745502233),(1481,138554706452539),(1482,9298276039463636992210),(1483,15570960529),(1484,15839338695),(1485,15839338672),(1486,16980082861),(1487,67963555881682433734205539306254295058),(1488,129207784546474),(1489,129207784562893),(1490,79170139185167),(1491,136903762043084),(1492,846853145456794517942531948614),(1493,113259361722383),(1494,103915124400267),(1495,124806650757288),(1496,62871706699349633019265160),(1497,139103993200841),(1498,16913416315),(1499,98967590600871),(1500,1053962164874338334),(1501,113260167282715),(1502,106390195055573522660458525),(1503,136904768684185),(1504,129207784284330),(1505,11275657359),(1506,9150566931049000927325),(1507,139103992914077),(1508,119861129699418),(1509,8634085150470546735193),(1510,98967590600762),(1511,16643973178),(1512,98967590600734),(1513,13288915049),(1514,9298276039463032791218),(1515,120410617569427),(1516,136905507037400),(1517,130306826453197),(1518,133606435135689),(1519,118211594469399),(1520,1438534193373747087538726846494068736870498321),(1521,1094495120471548039),(1522,127557308981417),(1523,1058460275534078091),(1524,1121529913046376658),(1525,133606434980006),(1526,136903627759821),(1527,1058460275534569670),(1528,133606435258534),(1529,123155772473377),(1530,972895731106119826),(1531,16980467881),(1532,127558450053296),(1533,1008926173768163386),(1534,139103992938665),(1535,3342435),(1536,1117010365533331514),(1537,8301958174457740894356),(1538,1067476821309317323),(1539,1089994265327247447),(1540,932325396946477086),(1541,1094498969366208720),(1542,15168250025),(1543,9335174031206992150696),(1544,138554170417353),(1545,103365435777184),(1546,8966176093292650397874),(1547,139102181204141),(1548,2072749),(1549,111610900471954),(1550,129756265054353),(1551,119856968982552),(1552,1121530463204958380),(1553,15101264084),(1554,136905037054121),(1555,981868291314892833),(1556,14630740022),(1557,981883686357368922),(1558,40378910957826702979635957540736958490),(1559,1704105),(1560,1384529),(1561,103915124400158),(1562,65289927187896921448718471),(1563,76471494841104117466824848),(1564,12081045534),(1565,123709084262415),(1566,136901614207006),(1567,1925150),(1568,868382),(1569,896308694488260742),(1570,65288783476248604570755208),(1571,12081045558),(1572,1117012562408628251),(1573,8338838141910135947288),(1574,810742502202212376),(1575,1053941280395296874),(1576,133606435012781),(1577,927840490828922958),(1578,1139547611231748280),(1579,318540520065241514434565715447331659440142),(1580,11585037196439035658266),(1581,981870484633411611),(1582,86446239585456102966550542),(1583,106390195055573522862243872),(1584,9298086840441269624910),(1585,136901278662824),(1586,963853886832238615),(1587,7563957791726800871560),(1588,128646484713515),(1589,133056612335784),(1590,1008905284121591904),(1591,302093943945603180294606290976),(1592,85768014356507),(1593,390665427347916058340759913963029447000086),(1594,128657222721642),(1595,117657945194519),(1596,1634877041667915886),(1597,1008885483583037465),(1598,2231290379322260624283360104275985),(1599,1324087980549529606),(1600,12987052816778924785689),(1601,109416531346112680586731562),(1602,133056611344431),(1603,2231305244274544438639662979080209),(1604,101166680875153),(1605,133605361377434),(1606,1094495120404390089),(1607,11437373169657520111647),(1608,10551803352778528759833),(1609,7969961829223145488518),(1610,8265069139324829949967),(1611,302075505649831975439258796046),(1612,104576584839118605343219741),(1613,2892057),(1614,981888633891168346),(1615,86446239585456102966550550),(1616,1094503367412768913),(1617,139104933011624),(1618,122408351372412926619615298),(1619,34230785264309280036341787332559757334),(1620,123315045737123898500644930),(1621,3309667),(1622,139103993348268),(1623,1135026961186545691),(1624,114363102011527),(1625,1058466322915647623),(1626,8634058129426297249968),(1627,16712106168),(1628,1053962174002225297),(1629,1022440824364204174),(1630,129757473013905),(1631,16913350825),(1632,86446239531406310368337942),(1633,136905506857049),(1634,136905506955473),(1635,86446239810629487265308694),(1636,123709756252314),(1637,9150593986187239162008),(1638,136904298848432),(1639,15100780697),(1640,1508776252101541998),(1641,977399330868158606),(1642,846763051944411281),(1643,309514329630138465305336471574),(1644,71637488870292356540752070),(1645,139103321948320),(1646,16711950496),(1647,6789194545029046280331),(1648,139104933011644),(1649,139104664133801),(1650,981870484566302747),(1651,1058470171944542346),(1652,104576584884154602153959450),(1653,8670987639219748421766),(1654,963853889651286074),(1655,119857236893723),(1656,1134992876326101017),(1657,8264992619920727711840),(1658,1013424279059169433),(1660,15100805273),(1661,8634040080387332194393),(1662,8633724803119682150415),(1663,8264843959342521901081),(1664,133605361377482),(1665,94905289075238411090255901),(1667,15975362285431414972430),(1668,264946674384318917356229492767),(1670,55616380669045303061651592),(1671,936862535571259531),(1672,56825306493165181198278796),(1673,1135020364050055227),(1674,104580717400684026562592794),(1675,113812742217870),(1679,8302021240799134081227),(1680,1053962723422486667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105620a8417105d 0x13f220bc311192d 0x99a60dc4f91836 0x143c3fb4cf787aa) (w 0x31e42c34d0591b2 0x205c55e887098f3 0x340e4ab8d029a17 0x125c24c845f0885)) (q (w 0x17c45168c069a33 0x2e3c5da848f1146 0x11402e84ad078e 0x75c2a24c07902e) (w 0x12cc3ed88c71a37 0x12b460388db096e 0x12dc68d87da980f 0x17d4463808911b6))) (q (q (w 0x163a603c4ad180e 0x22f22c7c64f049e 0x205c0a581631566 0x348e2cf89349a3b) (w 0xc4446e84df0c9d 0xb2c1af822b0306 0x1a14458827b03fe 0x1adc08d86cf1216)) (q (w 0x20f44678893091e 0x2842db805d078e 0x15f42a98235102e 0xc9c0e88cda89bf) (w 0x16541d685849a4b 0x804101864f1292 0xc3c13d8311062e 0x255450e868118b2)))) (q (q (q (w 0x5440d486a70d56 0x233c4498d250ff2 0x205c05085b700ba 0x137c2fa88c7046a) (w 0x236a693c871008a 0x2372694c6690112 0x17d44638d291a4e 0x137e022887109be)) (q (w 0x193c5c183330a89 0x137c46a8b8f0b3e 0xd5451b83909a4f 0x11145e381c90952) (w 0x297c27e87f909a2 0x6a445e814b02a2 0x242c3ed88b1058a 0x1adc083810b0236))) (q (q (w 0x349c46385f5091e 0x16dc438805d078e 0x235402288170142 0xdec39d439189be) (w 0x4c45bb85f90a82 0x52c0a887f90392 0x242c38c87db0352 0x42c08881170e7e)) (q (w 0x23e435b890d020e 0x233c449866b091e 0x21c402e83c7107a 0x205c05085b707d6) (w 0x4c61c888dd008a 0x75c45e814b1271 0x242c3ed82c50352 0x34a424786b70216))))) (q (q (q (q (w 0xe4446e8131118e 0x1741e385b70142 0x4c60228871102e 0x31ca1c8c4250899) (w 0x236c648810b05c6 0xce40eb8ccd0fb6 0x1fe418d8151134e 0x21c440b83c70722)) (q (w 0x221409888a3008a 0x16fc1f983ee89bf 0x167c21285fd0b8a 0x1b042da88d5171e) (w 0x1f6c3fc810b02a2 0x137c46e8ac91a4a 0x21c440b805d078e 0x221409888a3008a))) (q (q (w 0x171423588d487df 0x7f4496827d0a96 0x19dc4a486b9012a 0xdac1868311062e) (w 0xb5c14a82010406 0x109446d82e305aa 0x20f44678893171e 0x42c022805d078e)) (q (w 0x1a9c50e895502a2 0x1f6c64886a90cfe 0x205c09888a31592 0x237469287f910e2) (w 0x22141f786571a52 0x1dcc68e8c8487df 0xd5c08d8c071a16 0x10a44d084091162)))) (q (q (q (w 0x174045808f0f72 0x228c0228871102e 0x231c2fa88850262 0x2acc46a446b87de) (w 0x240c37f44df8b6a 0x13fc1db83c509a2 0x13f422284531402 0x42c08d87db1162)) (q (w 0x58c45e84df1396 0x205c02e83c70296 0x2af408d8c06888b 0x257c1ab84539162) (w 0x205c02e8a0113fa 0xdb422944df90e2 0x21c440b805d06ae 0x1fe409d88dc88a7))) (q (q (w 0x14fc28e85070277 0x1cfc2fa8405081a 0x17440b81a90d4a 0x326409d451d88a6) (w 0x266428e83a1154e 0x24342da88d50d4e 0x228c22281a90d5a 0x17440b88710262)) (q (w 0x4ee02283c70bea 0x8c0e480ff0281 0x2bb44d4802b147e 0x2a5c2a080a906de) (w 0x19420684290d86 0x2acc5018a6309be 0x114c09d88bd0786 0x1cfc48685b511aa)))))) (q (q (q (q (q (w 0x11140d486a50d5a 0xfbc46385f508d6 0x21c402281311146 0x221440b805d078e) (w 0x22142a58b9280bb 0x4c6198805d142e 0xd2c32783471489 0x2e4c0988d230b3e)) (q (w 0x17602e8a17110a 0x2ec2039c3c300e5 0x42c3c0413187be 0xd2e047892c8277) (w 0x28ca05fc0bf07ed 0x2841ff43ef920e 0x111604789c487ef 0x1252229c1d30195))) (q (q (w 0x11ae3ca87290766 0xff226fc7451021 0x4340d544898912 0x149629287a48a3b) (w 0x21fa2fac5071551 0x17f64b089bf0cda 0x1b0e4db8b8f1645 0x16fa37fc66b1035)) (q (w 0x141c183473b94a6 0x1f6e66282588f73 0x11e44e68a5309c9 0x1fe665b8257151a) (w 0x12d440bc10f092d 0x102c1ef8408907b 0x22166818a9e90e3 0x1efc3f7808f0a39)))) (q (q (q (w 0x211a28ec7e10f3e 0x14723cfcb130cd2 0x252c3d7451d8e46 0x147463b47af811e) (w 0xb4054451d8356 0x1ecc33687ba8fdf 0xd2e0a8834a9127 0xbf2451c6691149)) (q (w 0xb445fc48b18af2 0x231e259853c917b 0x233e35488ed1495 0x23562f5844b0ba9) (w 0x1eda19dc33b1361 0x2d7c46dc7ab0c5e 0x22c04780a11446 0x235450b48dd9232))) (q (q (w 0x2a24496c91915e2 0x236c0dd8b549297 0x24b455181a51343 0x1fda496c1af1296) (w 0x2d524dbc7eb0c5e 0xbac19e49bf836a 0x4e40cc49c58516 0xa1412f8c8908a6)) (q (w 0x19342f689c51426 0x2bc450b83270c9e 0x26844df89b7035e 0x2c3c0dc8b549343) (w 0x151c55149a19342 0x24b60d7892d1342 0x27124d0c5e50ba1 0x19ac5de49bf83a6))))) (q (q (q (q (w 0x17e62db85f8938b 0x22d24e6c66b18bd 0x18c464c48b5839e 0xfde2db83f69407) (w 0x348241ec6071079 0x18b45ac49b99372 0x1ad628786b48c5b 0x287a1b4c34f06d1)) (q (w 0x18ac4424a1f8c62 0x23ce33688f2910b 0xfba084c6030211 0x1419d43ef86a2) (w 0x1b2e31486ca8677 0x18b201cc1bd0071 0x109426d462d8b66 0x15ae3a9856a89b7))) (q (q (w 0x14f428b8461167d 0xb9c004437d86fa 0x2840224a3385d6 0x196c32986f2946f) (w 0x11c406985e28de7 0x1bcc09582d50556 0x12dc32d810f05c6 0x1dd439686e70d36)) (q (w 0x18bc44045e392e6 0x18bc43b4a3f919a 0x2a0c5264a4b9122 0x285c4c985e51946) (w 0x34c5824a6395e2 0x4ac16a883d06fe 0x1a6c3738973025a 0xf5c230877f0eea)))) (q (q (q (w 0x176c47a88f30c2a 0x194c53685d505c6 0x13ac4968a170cb6 0x43c5258a3f1232) (w 0xdfe21d84b5165e 0x23ce17582e71425 0x17ac54bc8dd0089 0x1f9c34f843b0baa)) (q (w 0x1d2439f890b12e6 0x298c53684b30a82 0x24b450b8653081a 0x2a8c5978b5515e2) (w 0x1b9c5604aa99296 0x1abc39685e3060a 0x1974329837f0d3e 0x2bc4319892d0cb6))) (q (q (w 0xc163048b55165e 0xc145878b9d11e5 0x252c5518af10966 0x29b21bfc32f05b6) (w 0xdfe1bf86af94c6 0x1cb44858a970fcd 0x23542ea843b0d3e 0x29b42598a171232)) (q (w 0x2bc45978b5514c6 0x23ce4a58aa3125a 0x191c4a5c3310b89 0xa341438a12952f) (w 0x285c2f68a97067a 0xc1617183049427 0x2aa41bf8a1311e5 0x52c27e437f95e2))))))) (q (q (q (q (q (q (w 0x284e48c854f11e7 0x125c30a821306f9 0x1ca439f86110d3e 0x284c35486a511da) (w 0x196c32981c9136e 0x12cc08d8a4b147e 0x12cc1828b2e8427 0x1052182ca6314da)) (q (w 0x150404685130cde 0x242c39f87e70a7a 0x5343968973104a 0x29a424a8151029e) (w 0x23608d865b0ca6 0x10ec2ea85db0425 0x72446d89b7011a 0x12cc1828b0f03a6))) (q (q (w 0x2cbc1bf892d142e 0x29b45aa8a4b147e 0x176c467408d94c6 0x285c32985d51426) (w 0x2c3c1718b55125a 0xdfc0468aa303ae 0x5365978a6314da 0x29a424a81510bc5)) (q (w 0x27fc4db814d0876 0x2a8c0eb81d1161e 0x46c5318a6d011a 0x196c1bf8b2f16aa) (w 0x12045788633125a 0xefc07281ea811b 0x129c1cf84fd09f2 0x290c228898b17c6)))) (q (q (q (w 0x285c046804715e2 0x53e4838b66829b 0x193c47183310b8d 0x15a42688bdb09f2) (w 0x23b43798611161e 0x2d5446e81a90d52 0x12b4228865b0ca6 0x193a109ca17008a)) (q (w 0x84c597430587c2 0x11440a685d50bb6 0x2bc4521892d1232 0x1abc50b808d008e) (w 0x146698b64829b 0x2dac56e802d06da 0x23944c784068427 0xdf62e584a28663))) (q (q (w 0x246422888f30299 0x23650b808d008e 0x13fa0a6c31912d1 0x15121bfcb83180a) (w 0xfcc54245e383a2 0x151c544842b08e6 0x22fc29588d687e7 0x2302357c8df0ff6)) (q (w 0x1eea467c8bf0cd2 0x1e4246dc7bd0cd2 0x19a444448dd8642 0x18ac43f48e5910e) (w 0x121419648f39196 0x24b642a85d4890b 0x1f524b4c1a90409 0xf8a4c7c1bf19fe))))) (q (q (q (q (w 0x1cc40d449b7856e 0x88c2df473189e2 0x2e842d08ad10b8a 0x206c42e88188447) (w 0x21763e0880f1022 0x27fe3e9810b10d1 0x2324171810b15a9 0x662509c8110faa)) (q (w 0x5c60ba817100be 0x5140a181d30091 0x18141718a76828b 0x226c0b18878942f) (w 0x58c6744a3f9016 0x21ac4c68a1294c7 0x316c5408c5c9427 0x1dc63b8823c94d3))) (q (q (w 0x29b662e8ce50351 0x204254bc06502e9 0x66c1fd46ff8dfe 0xa9e15380d89553) (w 0x1bea582c163116d 0x18c402946fb8a12 0x18c42924b3f98e2 0x2cee1118b3a8a4b)) (q (w 0x21725acc6ad0351 0x11e43004b779312 0x338412e87869707 0x14bc1d485809727) (w 0xfea5d8ca5b12f2 0x16062c087258e4a 0x21e43e789790275 0x4ee405889b10ca)))) (q (q (q (w 0x250a5dec1211a19 0x42c4b6494389a2 0x301664a881092db 0x1932603c507114d) (w 0x64a46fc8df150e 0x301c44d417182e2 0x31762d5864e980f 0x94e2c682530b25)) (q (w 0x2ed22c6c5b51131 0x254c43a4593971e 0x10d43498b8c9133 0x10d62bb83510346) (w 0x1f2a349c4e1177d 0x164a4a9c7df0c56 0x21e23a8caf10ea2 0x17a430e4bb59a26))) (q (q (w 0x10d62c98577086a 0x94e2a88ae504a5 0x13841de8c510b25 0x30922bbcaf10fca) (w 0x2bc230ecaf10b42 0x18741f2859316e6 0x13841de8577171a 0x2d222bbc7e515e2)) (q (w 0x17a457885930aa2 0x2d222bbc5770b26 0x2e362a8861d8bd2 0x297c1de85510b51) (w 0x2bc43f28593148e 0x16a456684e48b53 0x164c57885770902 0x1eac31587bc89cb)))))) (q (q (q (q (q (w 0x2bc45ee84e48aef 0xef45d344e58b26 0x164c27280471a02 0x1762272caf10fca) (w 0x13f441b80e503d6 0x114456c83c9094e 0x15442c943c99a02 0x10d42bb45a995e2)) (q (w 0x139432e83ff10b6 0x2bc41e18bb50742 0x15cc3a844358fca 0x164c2d489208ae7) (w 0x1d462a88a048b53 0x2bc42c984fd0b52 0x46c01d45a98fca 0x1c5439484991132))) (q (q (w 0x112c1aa8573086a 0x11c32d85a90876 0xef42c984e50792 0x94a1e4c7e515e2) (w 0x2bc427285510c3a 0x3152129c3c90b26 0x23415b83e30af2 0xbb42c982531726)) (q (w 0x2e4c04682b707c6 0x1e1c2cf82530b26 0x32a2129c59304a6 0xf2629e85410822) (w 0xd845008d0f1475 0x12cc5f18046886b 0x30fc5aa4499895a 0x15ce01e83b489cb)))) (q (q (q (w 0x164e59084371535 0x17142b4859513d9 0xb9c19e45a98b8e 0x1c561d483fa8c3b) (w 0x1e1e0a382bb0281 0x54e0a98c710fd5 0x1fda42dcc5b19c9 0x69a4f6c7b70366)) (q (w 0x8d402945298a52 0x22ce45988689477 0x291e40c84b70f81 0x1c9a52fc4250811) (w 0x240c4af840900d2 0xae615e82b88e4f 0x163a277c43b09dd 0xf94546458f8b4e))) (q (q (w 0x131c25345a7926a 0x2d941af4a9b888e 0x2c862a8836717ba 0x111c4008aa11925) (w 0x27243c88bae96cb 0x15bc5c48c170aca 0x40462e835506ce 0x88e51582228203)) (q (w 0x23fa3c8ccbf1449 0xe142374a258966 0x30962288a3c982f 0xd52114c2290739) (w 0x4221cecacd17ba 0x23fa5eec6290a0e 0xec20e1c4130386 0x15641ea82490e1a))))) (q (q (q (q (w 0xec61dc8a348493 0x1f7a2acc02b0d0d 0x1d92343c7d30c52 0x1c2386c66d0cd6) (w 0x2aac1dd807b1716 0x2aa42794071814a 0x2a0c5358c2080f7 0x179436f80a58c9a)) (q (w 0x128449043bb89aa 0xdf45c444d5941e 0x120c47483550716 0x4bc57689a306aa) (w 0xdf62b685a7174e 0x1d5c10f828718c5 0x187c3c8421f84ae 0x13142b6883b0aa2))) (q (q (w 0xf1c1be821f099e 0x158210fc607008e 0xdf42b6821f0c7e 0x87e3038047078e) (w 0xa3414388dd1625 0x296c17c898c8717 0x161c1d08d01168a 0x23c10e86c7143a)) (q (w 0x2cd414887bb0672 0x11c32d86610716 0x153413e88190c0e 0x258402284ad11ae) (w 0x18141e38551043e 0x1b1c2ca82c88717 0x23c2f6821d0c96 0x2a1c02287bb1626)))) (q (q (q (w 0x9f4148828d050e 0x154446b854d1032 0xb26302821f078e 0x34044c68c8714b5) (w 0x2b0c2c383a10bc6 0x8743638955143a 0x258414887bb011e 0x235c1c582c9008a)) (q (w 0x196c330854d0aa2 0x20641e38607008e 0xb2613e8605043e 0x6bc0dd8b451319) (w 0xd521c5c607008e 0x8b44b08ba111f6 0x281c52d44839712 0x1eec589838b18fa))) (q (q (w 0x120c148828d050e 0xf1c30380470cc2 0x9f4302821f1032 0x2d12164c0450592) (w 0xd1c543448383a2 0x2dec1aa85ab0c9e 0x1dac2e9464b9712 0x7444c646df94a2)) (q (w 0x6bc3988315178a 0x2cd452d86050cb6 0xcf44978bd48e63 0x10ec22a86df0e62) (w 0x181c02388fb15fe 0x296c0b182c9078e 0x229440c80450142 0x11c325821f0c0a)))))))) (q (q (q (q (q (q (q (w 0x181410f83c70c0e 0x2f0c018891c8c97 0xd5236fcadd16d6 0x15c436f473190e2) (w 0x11c32585978b2e 0x281427e464b8c0e 0x11c3258451141a 0x170a325c3c70c0e)) (q (w 0x2a142ae88e317b6 0x1dbc52e84ab08b6 0x13e427e855101ca 0x2f6c2e2476588a2) (w 0x13e422d8a8511c6 0x26343328a989077 0x156465d840d0852 0x12b408381231076))) (q (q (w 0x28f41b98be30956 0x26e40a587650e06 0x11c32a845109fa 0x154430288190c0e) (w 0xc542914703878e 0x13444c6866514b2 0x280421284290b72 0x11c32a840d0836)) (q (w 0x32d430288190c0e 0x296c0b183c70aa2 0x2064164864b0e06 0x181c0238605043e) (w 0x101466c85c28a47 0x2a6426886648b87 0x170c206841b0852 0x12b42918099131a)))) (q (q (q (w 0xdb45528737020e 0x154430380470caa 0x1c0c52d8163078e 0x87c40c82c90c96) (w 0xe2c25845238c0a 0x42c54c44b18cc2 0x12b426387dd0372 0x181c02386050caa)) (q (w 0x1934073876a8b87 0x196418a85eb1486 0x170c25184a706ae 0x1eec0d28437131a) (w 0x181c023840d0962 0x22941d4881902c6 0xf1c2a888d70a46 0x192c3818a5b0c0a))) (q (q (w 0x171a258c21f0592 0x28dc0d645c38592 0x192c3818a5b02c6 0x181410f88190592) (w 0x28745958bb08cb3 0x12ac08386590d4e 0x229425885c30aba 0x11c32d86610a46)) (q (w 0xf1c2a8854d0c0e 0xb2432587030c0a 0x141c3ae44b1843e 0x69461788a511be) (w 0x1eec022898d1972 0x20640d7838b168a 0x18142a888d70a9a 0x87c164870314b6))))) (q (q (q (q (w 0x181c02384470876 0x192c1e384b10b96 0x2ec40d28b2a8717 0x1cd40488a150f76) (w 0xfac1d48a63143e 0x153440c865b0cc2 0x296c302855111ae 0x87c164864b0e06)) (q (w 0x11c25884470876 0x148e1c583c70c0e 0x10241d0808b143d 0x22941b68a0113fa) (w 0x10ec223838b0a46 0x192c3818a5b0962 0x20641e38607008e 0x87e1648605043e))) (q (q (w 0x179c253892d0c41 0x188a1c5c4470593 0x1daa1e3c57917ca 0x17944d085d308aa) (w 0xdb439844b199c2 0xc7c191800e8a47 0x2e9c16483548b87 0x128c2ae89008593)) (q (w 0x157407384aa8c47 0x188a325c5d10baa 0x164a311c64b0c32 0xb8c4b641cf839e) (w 0xe4232812a8b27 0x119625989c48073 0x42c5c882e3156d 0x9ec10082668cb3)))) (q (q (q (w 0x1434189831705a6 0x1e3c5348a1d0d02 0xb1405086a70d56 0x33e2133c159046a) (w 0x1cc673431783ae 0x1436085818480e7 0xb5a078c1c701e1 0x12dc40b41c785c6)) (q (w 0x9642b6855e8e07 0x1cd62068a8c8e63 0x1cfc24b84d90a81 0x136635486a50e52) (w 0x33d220cc41917dd 0x180c512475d83ae 0x1e3e0b181ac8ecb 0xce45a248178002))) (q (q (w 0x5cc4af83b7196a 0x20ee52087cf0986 0x257a46fc5b50089 0x1f3c0b9883b0772) (w 0x25f21dcc4c31482 0x130c5298a410b42 0x238e2288ab89077 0x19042b485950e75)) (q (w 0x238c02e473b8c22 0x12b439d85db11c7 0x1f2c26587dd0986 0x1e143ba86b70d0a) (w 0x1f642d98b0f11f2 0x2a2239dc3b91076 0x1cec18d87bf03a2 0x1f2239dc7cb0986)))))) (q (q (q (q (q (w 0x1f7439d88e98c0a 0x322c1bf473b8996 0xf84680437f8996 0x28ec188805d0c9e) (w 0x52c3e487c70c0a 0x290439d87df06fe 0x1f642d984cb0fba 0x20ec58787cb0772)) (q (w 0x16ac4a5864e86ff 0x19a43ef873b94a6 0x1f742618a4106fe 0x99c3e3437f8996) (w 0x6bc0e887bf0f82 0x16cc3e187c9168a 0x2c3c3e583b90fb2 0x18cc1bf87d31076))) (q (q (w 0x1f04048873884cf 0x29d40e8879d0f7e 0x1f4c5208b45035e 0x20ec3ec83b906fe) (w 0x10d2133c2670fbe 0xdb4393437f86a2 0x150a21ac4250773 0x33441fc473984ce)) (q (w 0x1f4c47483f98b66 0x1f3c3ec862708b6 0x154447d45b38cd2 0x1f7425183570b66) (w 0x294c02e812f088e 0x1f7c21a8739081a 0x39c14f45b384ce 0x290c22382b7094e)))) (q (q (q (w 0x99c2d986279846 0x11044e345b380ba 0xa4406444418122 0x15445158b4a8e73) (w 0x20ee5f5805c8f7f 0x23a62818505105d 0x2406282840f0a75 0x24b62da82350305)) (q (w 0x5b44a5cc8b00b9 0x1c2a88a0c92fb 0x268448887c49343 0x34024d0c97d00ba) (w 0x262c2a685870742 0x24b450a829300ba 0x8d42da821f0cce 0x12ac01281309347))) (q (q (w 0x2fd46128373174e 0x114427c89110f8a 0x1f2430287dd00ce 0x19e4c5805c804b) (w 0x268433589a30fb1 0x1f343e187df12a6 0x1f2c3e387c90fae 0x340402e41318f82)) (q (w 0x28542c283a10f8b 0x2e3c3ee47cd8cce 0x8d43e649538cda 0x1f623e6c62f0b6a) (w 0x16544a987cd0b3e 0x9409883270c9e 0x1f044c7866512fa 0x6bc3ea87c70f96))))) (q (q (q (q (w 0x19ac4a987de804b 0x13e027805c8263 0x2463dd80911149 0x1f1e40c8c6f1021) (w 0x2322098c1310fa9 0x1f3640c87bb0376 0x17f24a9c66d0a81 0x3bc27e45fd971e)) (q (w 0x23415b829f01d6 0x8d4430497d9232 0x262e023860718ea 0x308c19c81d715e9) (w 0x193467085eb1512 0x58c185831100ba 0x25824d0c65312aa 0x10ec670869f0c1e))) (q (q (w 0xc740bb8c1b00ba 0x1acc33c86f5019a 0x18cc18882ad03de 0x23340ef86a90e52) (w 0x24e40e887f683df 0x7bc185814b02a2 0x255402389a11176 0x233411789490d4e)) (q (w 0x1141198c69046a 0x22820f7c5fd0ca6 0x125c3ec835b1592 0xab6303860f05c6) (w 0x264c2ba8a450c99 0xab44b085e518aa 0x19fc3948c8f05b6 0xc0402e81ad0d52)))) (q (q (q (w 0x8d4023811b0526 0x114101809b0bfa 0x6bc49c88ba855b 0x6b40d5814b02c6) (w 0x19fc15682d88603 0x26c10183010d52 0x8d4023811b0c0e 0x9e2156c5fd008a)) (q (w 0x19fc1008c8f041e 0x83e35586810d52 0x11411a889103dd 0x8cc11789491582) (w 0x11411a8891119a 0x7be354867f0902 0xb7c4508ac90fb1 0x8041078c8f0142))) (q (q (w 0x8d4354867f03de 0x7be2fe8657008a 0x23c45082af0f6d 0x248c32c420f8142) (w 0x231216fc15105c6 0x1512180c70d0112 0xb7a18ec9a707e6 0x324408586a90cfe)) (q (w 0x19540e887f7102a 0x231444888cd10de 0x7bc0d642df8e1a 0x21bc1078163055a) (w 0x2054023870d118a 0xc7402388bb021e 0x231443782df168a 0xc5c3ec41ef8e1a))))))) (q (q (q (q (q (q (w 0x2584334884103de 0x1c3446288830602 0x21fc335884083df 0x83e0f782350bfa) (w 0x8d4107808911c9 0xb7e5c782ad83de 0x10dc3d581b717c1 0x300443e8547081a)) (q (w 0x2d1418e8879008e 0x42c15682df134e 0x201c1078cf90f96 0x8d40ef8c691102) (w 0x259c34a42ad83de 0xc0645188a685bf 0xfce636866b108d 0x2f32240c10b0b65))) (q (q (w 0x16b42d585eb117a 0xccc46e864f0c9a 0x224472805d0672 0xab40f78235041e) (w 0x1f7c33487dc83df 0xab63c481d7041f 0x17f63de866b0f65 0x21d2307c70d1189)) (q (w 0x15ea32cc86b0cd6 0xa343c483f305d2 0xa344db457b850e 0x15ee2bd866b850e) (w 0x19e64d7811b1355 0x1ace04584091755 0x1bd643a866910e5 0x267446d88e70216)))) (q (q (q (w 0x195c0d78089055a 0x58c49c88ce8e1b 0x1b1c4aa830f0296 0x236c472808f04ee) (w 0x1c3432b8653133a 0x15ec335808903de 0x15ee13e82930522 0x29b21a5c1b30695)) (q (w 0x19ae329885b129a 0x2e6c2d68c0d1155 0x19342e685eb06aa 0x1b1e02e8c5d0af6) (w 0xab404786250de9 0x6bc32a899d11b6 0x17f2420c08903b2 0x2840478b231262))) (q (q (w 0x19643c486550c4a 0x31ec66a898e9147 0x3ac07081311146 0xa4c16d892f05de) (w 0x15ec36386ff0f12 0x32dc2e685528263 0x1b1c3c48131042e 0xc0415788da8263)) (q (w 0x2a344ce80a1011e 0x302c15048a39876 0xf842d8835503f6 0x22ae6088cbb080e) (w 0x2c2d88a750151 0x2a615082a303f6 0x302c1aa8afb1595 0x2a636f802d0152))))) (q (q (q (q (w 0x16c400381fb053d 0x107c15783e11362 0x171445580a90aba 0x2a66088cbf0b8e) (w 0x139c0778d010545 0x4541a98bdb07c2 0x6bc0eb81d10cd6 0x304405485430a8e)) (q (w 0x1714472899d0526 0x3ac12d82988153 0x24bc54a847b0016 0x96e0d7833d0a8a) (w 0xcf44ed847b010d 0xabe0e88ccf0bc6 0x2a1422d80ef0545 0x294c12d82af0cd6))) (q (q (w 0x2a42158425086e 0x224149899d11ca 0x15ec36381311146 0x6cc53440a983de) (w 0x6bc0eb851c8263 0xa8e14c851c84b7 0x96c1518a950281 0xd5c50785cd0c96)) (q (w 0x109461d83010bf2 0x1714114840d0856 0x1c5c3568991197a 0xc2437786f1133a) (w 0x1c07380ef01c2 0xc8c3b582a111ca 0x7bc329879f04ba 0x2a415983110526)))) (q (q (q (w 0x1e7a12dccbf0112 0x96c12a828d0112 0x3a12dc0a90566 0x30ec3cd447b851a) (w 0x109438a880a8a3b 0x1c5c28e8c2f081a 0x2f4440783090dde 0x195c3298815100e)) (q (w 0xc9423d83110526 0x3bc15984fd03de 0x96c054876b01d6 0x21e438b87148af7) (w 0x29a4355888310fa 0x135c52082990546 0x194c52985eb08fe 0x10ac20681ef0cae))) (q (q (w 0xc443cd8437084a 0xf8c2bd84fd01c2 0x3bc19380eb08f6 0x96c19282a10ed6) (w 0xf8c28e80a90566 0x96c192876b08f6 0x1e6a077c0a90566 0x2e3c3b589bd08f6)) (q (w 0x3bc05482b3064a 0x307412e83f284b7 0x2c8c2fe82910d3a 0x1e2437f80a1011e) (w 0x1b0c21488928533 0x96c4d580a1011e 0x2a41598299171e 0x19b4443425b81de)))))) (q (q (q (q (q (w 0x1f9c023429990fe 0x1bc43568c571916 0x2a418881ef0612 0x1b8a151c6530526) (w 0x6bc4c78bf305d6 0x3ac07082990546 0x26f44d789ab01ce 0xc945c7876b0542)) (q (w 0x3bc05482b3064e 0x12143c440e184b6 0xc8c65f83f284b7 0x2a415980e104b6) (w 0x187c2a940a981de 0x125a070c56d042e 0x29f41ab83551986 0x1ca464781ff0aca))) (q (q (w 0x1d843ad82db0dce 0x160c02382690ff2 0x169c2ca837d0d26 0x17042e3854d0aa6) (w 0x15b410b80e10f22 0x1bfc32b86550ca6 0x7bc30787890cb2 0x68212dc08901df)) (q (w 0x267456181510366 0x23943cf831f0ff6 0x233c08a85448343 0x17143fd842b0d6a) (w 0xc040d0825d0646 0x32fc47288db03de 0x19a446b80ef1822 0x45607789a704b6)))) (q (q (q (w 0x23c0a8810b192d 0xab43fd81a1933a 0x194c334811503a2 0x236c37a831103de) (w 0x456077825b11ca 0x74415681a10ff9 0x1c8a0d0c6f50ca6 0x23c0a881b31502)) (q (w 0x194c3fe899d0543 0xc8c3cf42a391ca 0x32fc08a82a3063e 0xc440f7825b11b6) (w 0xbee21b82fa822b 0x160a08ac0ef022a 0x2bf446c447b97fe 0x194c561866911a6))) (q (q (w 0x11fe0f081ef0cae 0x1d423f8cf700b5 0x21044a482f70552 0x234c44b81a10ffa) (w 0x2874561866905c6 0x77410186a712aa 0xa0408584270356 0x1bd4472899d04fe)) (q (w 0x224156870d11b6 0x195c0d781d103b2 0x68607788a303de 0x1d8c23f821100b5) (w 0x25243458a1d00ea 0x914189830f0d4e 0x5441a581b30e46 0x234c44b87fd0546))))) (q (q (q (q (w 0x195c3298ac30cd2 0x239407788a303de 0x80410181dd133a 0x19a435740758dea) (w 0x159c2a9845b16ba 0x294c18085f906ae 0x3bc4ce840d084a 0x1bc438b86ad161a)) (q (w 0x6842a380750dde 0xabc46d81ff01de 0x151c529842b022a 0x11a03ac0ef0342) (w 0x1b2433f8c8f168a 0x7bc32b807504f6 0x45419e82db1146 0x151c21b899d0dea))) (q (q (w 0x3bc04480ef0342 0x236433488d680eb 0x6862ec805c822b 0x846132840d0a8d) (w 0x2a242de845b18d5 0x24c10888cf0a8e 0x9f4386828d07d6 0x1d414888db03de)) (q (w 0x3bc12d88e5022a 0x4544d38300822b 0x9f4148870d04b6 0x1d60f780ef00ea) (w 0x2664d383390131 0x42c0cf827d0b8d 0x7643e78bab1016 0x195c2a381af03ae)))) (q (q (q (w 0x15342b040ef90ca 0x170450e85950b06 0x109c13e86a703fe 0x1f3c08588e70356) (w 0x195c32981af03ae 0x193208ac80b10ca 0x28fc3628879082e 0xc740238a951492)) (q (w 0x202c08a8b450a8a 0x21945c786531756 0x10dc3d684310856 0x7bc04c88a101de) (w 0x105c328409980ea 0x30ec51f86c510f2 0x11c26b84790b72 0x15142a3831d1512))) (q (q (w 0x202c4328653168a 0x2c41d3805a81df 0x2eec09680391292 0x11c25b885710f2) (w 0x1fb4414889f1116 0x1a9c17186550c4a 0x42c0d586a90d2e 0x189a01cc80b10ca)) (q (w 0xc4402e8a430202 0x80c01c88790542 0x239c213827f0502 0x1fb43d68bab0216) (w 0x75c0e881d90f9e 0x228440580ef035e 0x195c32988a510ca 0x1d45c780a903de))))))))) (q (q (q (q (q (q (q (q (w 0x130c39d40398132 0x1e6202dca2d1482 0x28b41cc805b1492 0x26401c89a71592) (w 0x193201cc075171e 0x26f41aa83210bee 0x16e5c785ad0b56 0x171450c82551379)) (q (w 0x158a04ccb8f0c9e 0xd8c46e85c70aa6 0x16b402d89bd0ade 0x1d45c78c2f0132) (w 0x30da02dc0390d86 0x2fcc332832701fe 0xc441938a69035e 0xa6446a864d1506))) (q (q (w 0x16c500805d0bd6 0x23c05481ef0ca6 0x1d45c789ab1126 0x17202dc0390d86) (w 0x2c603a809991ba 0x16b4058828f1379 0x2e3c02d8291183a 0xe601c86c300ea)) (q (w 0x16e19283211379 0x28e2058c0a11355 0x2e3c1d083a909fe 0x3bc058858081df) (w 0x1d84342830d0296 0x191c2e9854d0b06 0x2a40f786570ca6 0xd1c2ca860f0072)))) (q (q (q (w 0xa64146879b081a 0x1612077c075171e 0x45632b86530e4a 0x11c33c81af084d) (w 0x29f464681ff1826 0x28e446a89ab06aa 0x195c05881150752 0x183c01c80a903de)) (q (w 0x10341a385ab0b2a 0xa3403a8b8f0f36 0x2c418880ee8163 0x2644de40b180ba) (w 0x1d40588b8f0b5a 0x67e2f6805c81df 0x2e3c02d80ef0c9d 0x13fa058c0750162))) (q (q (w 0xea4615831d15be 0x2f341e680930eb2 0x313c007800d1152 0x9f414888dd07d6) (w 0x193c2d585ad0b2a 0x3be03a80390162 0x2d02108c8dd00e9 0x20045fc835514a6)) (q (w 0x16ac0778211175e 0x2c4054864f0b5a 0x32f2054c05d00ea 0x31c468a40ef8522) (w 0x7546264211901e 0xa8464b88a90216 0x194c5e880a102a2 0xc843808bcd139e))))) (q (q (q (q (w 0x2a41888327064a 0x2c401c807503de 0xea461881148153 0x7bc441887d14e2) (w 0x956054803907d6 0x96e40a89ed14d1 0x2ee43d881310fe1 0x10dc12d81150752)) (q (w 0x4563298c2f081a 0x24c61d8ae70a8d 0x95408a85310142 0x2a4058803903de) (w 0x19242ca83270622 0x1d40548ce300ea 0xe4199831c8073 0x17201cc0750162))) (q (q (w 0x22f408ac64d0bd6 0x2a401c828d18ba 0x17201cc0750162 0x2524184407588b6) (w 0x17945268c0e8153 0x336a058c05d1326 0x6dc2224131864e 0xa4446d81ef8216)) (q (w 0x95637a865704fa 0xd6c2ea8447008d 0xacc15f894900ba 0x234433f833d05b2) (w 0x1aa416d833f0466 0x25b433a84270b26 0x6dc140827f0a1a 0x30ec18088db03de)))) (q (q (q (w 0x1034212843714a6 0x267408582550a8e 0x1bd432b865511ca 0x17212ac089041e) (w 0xd5c5f5425b90be 0x4c01b82090042 0x2394119894900ba 0xb5c171889511a2)) (q (w 0x109c354867f05b2 0x42c0d5828104fe 0x236c4ce81ef011e 0x83c12a81af03b2) (w 0xe432b86550dea 0x282c01c40218112 0x154422740218042 0x2b3402e403780ba))) (q (q (w 0x7be60a805c83b3 0x162a12ac39d00b9 0x2fc42a885b91816 0x840ff803900ba) (w 0x860fd8039006e 0x99601c8baf1959 0xe413283250a95 0x314402e42658042)) (q (w 0x1aac38b83fb0742 0xcf40d7899d0a1a 0xbcc10786f50cae 0x10941808093081a) (w 0x3bc46d82870b8a 0xe4010879f0b46 0x172077c08904ca 0x3bc1278299932a)))))) (q (q (q (q (q (w 0x84132879f0b46 0xd1c010c0890072 0x93e478805c81df 0x1094132ca7b00b9) (w 0x22f41a8879b0ae2 0x8414680ef0b42 0x81c09242a18072 0x12a4251856501d2)) (q (w 0x1034180867506ae 0x130c3cd8571086a 0x6dc2d088bd0542 0x236c4ce80ef0216) (w 0x1bd4107828d05f6 0x22601080390112 0x2240108bf70071 0x226574805c8043))) (q (q (w 0x28a2010c3170041 0x2d1c33240ef850e 0x17a402e4207835e 0xa861438b52841f) (w 0xa8e17682e907e5 0xe42b682a104ae 0xfca154c021171e 0xa8417e828d041e)) (q (w 0xe4154861b0c32 0x1e3a107c021171e 0xa8c65b42a18142 0x3bc1078021171e) (w 0x16c2a540ef8072 0x3bc3c4803917ee 0x175402e40218042 0x8601080448073)))) (q (q (q (w 0x243202dc48118c9 0x1d5c63140ef96b2 0xea403d420f84b2 0x16dc05080ee80f7) (w 0x2c240a140ef8042 0x7e462280fd072e 0x4a6094805c84b3 0x1742a884db14f5)) (q (w 0x7840ee83288547 0x17bc53f41dd83be 0x11d44e341df972a 0x2062154c0210826) (w 0x114402e42ad9562 0xa7614e805c855f 0x17217dc5d300b9 0x175c02e43018ba2))) (q (q (w 0xc962a8805c8627 0x172194c5cf00b9 0x842a043398b96 0xe5e010853c8697) (w 0x18521ccc5e500b9 0x8430b439d8042 0xea60108610874f 0x1721e6c0210c25)) (q (w 0x112c02e43f3888e 0x109e22b805c882f 0x1912218c45500b9 0x8432044358042) (w 0x1116010853e886f 0x190a223c0210a75 0x179c02e444b8042 0x115601089ca88a3))))) (q (q (q (q (w 0x23f222bc021151d 0x298402e445b8042 0x11fe57f805c88eb 0x2b5a240c02115a9) (w 0x8454c44858042 0x147658b805c89af 0x1dca29dc021129d 0x2ccc02e453d8042)) (q (w 0x15065ca805c8a7f 0x172097c12f00b9 0x2dec02e454b8e7a 0x154e01088f88aa3) (w 0x1cca2b1c02114ed 0x1a8402e457b8042 0x164e01086b68b03 0x1e4a2d5c0210f29))) (q (q (w 0x8448645ad8042 0x16e601086668b63 0x1b022e5c80100b9 0x2f6402e45cd8042) (w 0x17465b9805c8b9f 0x1722e9c8e100b9 0x8442145d5956a 0x1766550805c8baf)) (q (w 0x1722f2c91100b9 0x2d2402e45e7941a 0x17ae01088fe8bd3 0x7b22f6ca2100b9) (w 0x302c02e41ed8042 0x17de4f4805c8bdf 0x13722fccbe300b9 0x23ec02e44dd8042)))) (q (q (q (w 0x183e490805c8bfb 0x31ca308c021159d 0x30b402e46138042 0x842bf46158042) (w 0x60601081808aff 0x17230bcce100b9 0x17221fc021087e 0xf6c02e42cf859e)) (q (w 0x60e010818287b7 0x1ba2183c021060d 0x842ab461b8042 0x121e01084868aaf) (w 0xf42247c021091d 0x8402943d18042 0x190653f805c80a7 0x2452321c02113c5))) (q (q (w 0x8465346458042 0x1926521805c8c8f 0x172328c0210f01 0x843884653940a) (w 0x195e3ab805c8cab 0x19c21cfc39f00b9 0x8453c46598042 0x17401086ca8ccf)) (q (w 0x17fe01085fe8cd3 0x172335c6bd00b9 0x2fc402e466d9942 0x187e30f805c8ce3) (w 0x293a33ac02118f1 0x8437d46798042 0x1a8601088c68d3b 0x17ea235c02108d5))))))) (q (q (q (q (q (q (w 0x843dc45fb8042 0x1ad63ed805c8d5f 0x53235bc8d500b9 0x2fa402e414d8042) (w 0x1b065c9805c8d7b 0x16a22fac0210be9 0x842c645a98042 0x1b0e0108a168b1b)) (q (w 0x1492362c0211425 0x841e445258042 0x4ee010813a8793 0x2cfa24cc49900b9) (w 0x40402e46c78042 0x12c6258805c8203 0x28ea364cb2100b9 0x1d4402e46cb8042))) (q (q (w 0x192e325805c8dbf 0x172164c2c900b9 0x12ec02e44d589aa 0xe2e1c5805c8977) (w 0x172371cb6500b9 0x2a6c02e46e994ba 0xdf61be805c8ddf 0x1720e1c0210385)) (q (w 0x188c02e43bb8776 0x1bc6612805c8c47 0x1d9226cc02109b1 0x841fc46f58042) (w 0x189e313805c87f3 0x240237dc7bf00b9 0x8449646ff8042 0x83e107805c8043)))) (q (q (q (w 0x1720efc1df00b9 0x15fc186405d971a 0x18ac0ac850f0636 0x186035806082b3) (w 0xc3645b84b3117d 0xb5c26082df0255 0x235c43788c50fb2 0x37c0ba819485bf)) (q (w 0x16e0eb805a8a1f 0x116a2bfc08b13cd 0x2052386c87f17f6 0x2d32388c7f7036a) (w 0x158a17ac32705ea 0x1c5601c891f0bb6 0x1ea2392c34f1995 0x12c19e473383aa))) (q (q (w 0x1cf639485aa8e77 0x6e43e482ef0e75 0x10c63384e08ea3 0x1e9c177833d1622) (w 0x20140da87e91622 0x1d5e0d782ef067a 0x99c21681b70f51 0x6bc2a28a41099a)) (q (w 0xd54099892a885b 0x193c19e83e505ea 0xc9c04c8581016a 0x6ec3f487c90f52) (w 0x10b443581b50372 0x2012216c1af100a 0x6c440245818372 0x1ccc43547598fd2))))) (q (q (q (q (w 0x20140da81b30e67 0x247c4bd85628eb7 0x114c326842d0bb6 0xed45948b2f0dba) (w 0x4e407c8bc70102 0xb9c17a8b4d016a 0x1cec439884905b6 0x6bc40283270ea2)) (q (w 0x1fa20eac1d510d6 0x1f220eac1d50eb6 0x21aa17ac1d50eb2 0xbd440281b90262) (w 0x4c60d781d50f92 0x1cec54a813d1805 0xc9c3e4886b0a8a 0x6bc40281b70376))) (q (q (w 0x21aa0eac1310f52 0x6f40e087c9062e 0x4c43d481d50fd2 0x6cc39987c88263) (w 0x1fa440281b1036a 0x6f60d787388367 0x6cc0d7818d0679 0xcf40c484fc83ab)) (q (w 0xd545ee847310d2 0x13841c9804710e6 0x7540a489d509a2 0x4c443a81af10d6) (w 0x2f40d983e7081a 0x2a544b58432817b 0x6cc0d783e7017a 0xbd618f80b4817b)))) (q (q (q (w 0x30427181b3017e 0x6cc0d781bd017a 0x6f627181b2817f 0x194072802b1045) (w 0x6f40c8813f085b 0x2fc0d981af017a 0x6f645a8a94817b 0x6bc06582f51a21)) (q (w 0x13c2d642f58366 0x27540988875123e 0x13f44348757100a 0xcf418888611132) (w 0x6f443582f5016e 0x208c5de80e901ca 0x52405e81b30262 0x2fc0d7813f0056))) (q (q (w 0x1dc0328190816f 0x2fc0d981af016e 0x6bc0ea80ca816f 0x3f405a80b7017a) (w 0x66205bc1b3016e 0x6cc0d782eb1622 0x3ac01c40bd827a 0x2d3404080bc817f)) (q (w 0x2d3205ec0b70366 0x4c605b81b30102 0x2c44060842d031d 0x6bc17382eb016a) (w 0x4c405b81330366 0x3fc05a80b8816f 0x4c405b81410f0e 0x2de0d981af017a)))))) (q (q (q (q (q (w 0x2dc0218b110365 0x4e405a833c8173 0x2d60d981af01fa 0x20405d8b4d0679) (w 0x2dc05c80b50332 0x21aa05ac1b3035e 0x1ea440281bb199e 0xe205ac1b3016a)) (q (w 0x6dc40240b78526 0x1d0405a87c90f52 0x2e42c0886a8173 0x194205ac0b50f92) (w 0x2e605a880504d2 0x2ee2a28a571491 0x193205cc0b910c1 0x2ee0e883270176))) (q (q (w 0x9a449c814b0b99 0x2ec44c81d1100a 0x2e605c8869016a 0x2ee0e885910bc5) (w 0x27542f140b98172 0x2e405d891e817b 0x120c48f40b9817a 0x20142928860817b)) (q (w 0x24c4244131816a 0x275409888688127 0x2e44328093017a 0x952098c24b0f52) (w 0x11c42b843b15ee 0xef43e2418f900a 0x164a0c7c18f1482 0x52c59781a91216)))) (q (q (q (w 0x275405a82af09fa 0xd3c21d8a848367 0x6cc02384e710ae 0x21cc3e4818f00ea) (w 0x92c3d48131100a 0x1ea404980bd0172 0x24e05c88650496 0x744226875f0a89)) (q (w 0x2f619386168173 0x15b45fc861f188d 0x24c2a241318a96 0x24e09881d1199e) (w 0x4c6283862909b9 0xf320c7c21f179d 0x104c08441b38bb6 0x7565cc8b86837b))) (q (q (w 0x21fc43d861b100d 0xbd602387eb10fa 0xe2216c569074d 0x2c003883701d2) (w 0x28cc01e81488867 0xb9c175800c889b 0x256c0dd801088a7 0x152e091895a8023)) (q (w 0x2042057c0af0439 0x6d445b4581837e 0x2ce40d545918fe2 0x41407181a08c37) (w 0x38e23e82c10dda 0x4162f386531295 0x2a144eb840d09ad 0x11f627e814b064a))))) (q (q (q (q (w 0x1c922f3c2af1649 0x103423e8bdb0ef2 0x306c049886b09ae 0x179c0838123100a) (w 0x1c37885f9095a 0x13f40a58105016a 0x1a8c42445e7855e 0xd541db8865107e)) (q (w 0xd5c1c689d508f2 0x201425586e90072 0x179c41180e501d6 0x13f41d0814b00da) (w 0xe3615780b50f8a 0x1ea205bc5db016d 0xc940824479972e 0x95c10c89ce8bcf))) (q (q (w 0x95e32b8b710e62 0x25c5d4896f0351 0x20bc4da867b0e3a 0x18a608981190e0a) (w 0x14441aa8bb310e9 0xf5c206862908ba 0x21b435085210696 0x13ac05a88631042)) (q (w 0xc94515838d008e 0x14740ea83548c53 0x7561928a2b0b3e 0x11fc2b4835104c9) (w 0x19042ed81d50752 0x25cc47684930876 0x25ec314873f0e86 0x1bec12b8873123e)))) (q (q (q (w 0xfac1c68047064a 0x9a212bc8610a62 0x95c435838d062e 0x105c4f2860e84af) (w 0x93c515856f06aa 0x95e12b8357064a 0x4fa23fc7530af5 0x2c9c44e403f807e)) (q (w 0xc5618a88c88927 0x18a647685690799 0x1252376c7170b71 0x20644c184b30e7a) (w 0x237c6204731901a 0xdfc48489fc8e67 0x29f420b835486ff 0x1ce6015855910e2))) (q (q (w 0x1cf602288df19f9 0x1d0640a8abf0f6d 0x49c01980310e71 0xf3c205473981d2) (w 0x20ec0158033000a 0xd4c09380330062 0x3a6074873908b2 0x64239cc1bb0f61)) (q (w 0x216c27847518392 0x4437b44f193a6 0x203c0dc87d28023 0xdbc53e85228eaf) (w 0x128424e872710a6 0x12841f9837e86df 0x198c3d8449d81d2 0x12741b747278f56)))))))) (q (q (q (q (q (q (w 0x1162074c0e907e6 0xa7a1b7c353076e 0xade0468af1056e 0x2412030c10300c1) (w 0x17ea081c49f098e 0x335c43a449d82c6 0x2d4435886910c2 0x15e449d449f900a)) (q (w 0x171c2d081ee8af3 0xcf41938a8b1322 0x7be0e482eb051a 0x1d660fc829f0ae2) (w 0x3114268807f0331 0x1d6e07e80050092 0x3f43ad834f010d 0x337c1488287001a))) (q (q (w 0x6623adcbad0392 0x1d6c099845300fa 0x4940e48759175a 0x5c2092c005024e) (w 0xcbc0f5892f00ce 0x4cc09281230392 0x21412f84388eb3 0xc8c1da8ccf0332)) (q (w 0x1d64093802b1466 0xcd409a81330392 0x2ebc56e812684bf 0x10e61738009176e) (w 0x20623acc12303e5 0xf3443987cd0a9e 0x23b40c985db0296 0x16c42d580390d5a)))) (q (q (q (w 0x15942b4883b15e2 0x31c48f8047127e 0x12640dd847c8eb7 0x274440a87b711ae) (w 0x21c441d88df079e 0x1d6c2b3840b018e 0x49c01880330056 0xc8c5ce88550eb2)) (q (w 0x97c074893f0872 0x72409b813305de 0xce16d8125020e 0x31e0e6829118cd) (w 0x2dda09bcba30445 0x1b6c14c42238b9a 0x174212fc5a1068e 0x168412f881d07be))) (q (q (w 0x97c0fd803684bf 0x46c575425f8b42 0x1ab43678af3040a 0x1b745d585b10b26) (w 0x7d42fc89d7008e 0x52c32981750fde 0x1140cc819300be 0xb0415a82fa82eb)) (q (w 0x9f401a85bd02ea 0x204446f873082eb 0x26a4134861b1882 0x174c5bb4205808e) (w 0xee408386dd08aa 0xe421d82050952 0x11407e82b50cca 0xca427c8170856b))))) (q (q (q (q (w 0x64c161806301d6 0xad657882b50332 0x311433282690445 0x27f445686dd0092) (w 0x64c031814b09f2 0xce416084a30332 0x16fc2ae86b3056a 0x25a2024caf1008a)) (q (w 0x164c0a586ad0d9e 0x2eac0ca86650b62 0x28041f382590dba 0xd4c1a781750092) (w 0x63c578804504fa 0xf8c5d782fa8093 0xcd402580490c02 0xa3412f85e306a6))) (q (q (w 0x1265b182870522 0x1b7409d80ef10b9 0x3f40a58aab040e 0xf940cc81950a1e) (w 0x1142f1804907d2 0x5d612f8af1063e 0x81c56d8bab0409 0x6640b680fd03ea)) (q (w 0x179427f843b055e 0x2f6c1f083e907ca 0x63c19a804902ea 0x11414885e30096) (w 0x2d8c12f8af1063e 0x1ac11f40498cae 0x1820bac323032a 0x5d40e4823f0016)))) (q (q (q (w 0xc8c04285af04c2 0x2d8c65f8791175e 0x43c0e3406186a6 0x4ac60b812c838f) (w 0x47424b420587ae 0x199c27983a307da 0x2c3439585370822 0x2f4a111c6070b62)) (q (w 0x1c0c32181ff06ae 0x1b9c3e082e3038e 0x18142d8872b0b26 0x8fe304880d148e) (w 0x85c49a80e10f21 0xb0611a8674856b 0xd141a0804511be 0xb0e43b857d1496))) (q (q (w 0x257c2e283e109a1 0x3a45c243298772 0x87c16143458e6e 0x2e9c1a242c390ee) (w 0x64a1dccbed0747 0x2e8c12a43cf82d6 0x266c28043df864a 0x22340b1811b09ea)) (q (w 0xf7c0398345111e 0xc9410f83430682 0xfda1a1c2c31122 0xd0c44585b70dda) (w 0x87c4268341067e 0xd0660c8cac867f 0xc9419f862b112e 0xb0e43b82c31122)))))) (q (q (q (q (q (w 0xdd433884011391 0x283c12d8571181a 0x17dc3bb877107c6 0xcfe2d1859f064a) (w 0x6ca161c2c31011 0xc9403941b38ad2 0xdd61e187c48687 0x29021f1c3250b2d)) (q (w 0x2dd427e43e58832 0xef61de8a3487ef 0x10062e783df0df5 0x2412161c2c310c5) (w 0x10661b683450986 0x10e619280070c1d 0x93c19284db0bdd 0x2d142c5878288fb))) (q (q (w 0x116436483550856 0x1c127843908fa 0xc945074007800a 0xc943074007800e) (w 0x5ce0b98ad08857 0x250221cc49b0f2d 0x2b1c327445986c6 0xc942cf851d02e6)) (q (w 0x1e3430c826488fb 0xc9421c83010a82 0xd3c2a1847d000e 0xc940b98459162a) (w 0x2c520b9c5d1000e 0x5cc1a985d9145a 0xc942f74173864a 0xc042fe82a28603)))) (q (q (q (w 0xc941a885d9145a 0xa8c25f81728547 0xe3c31f8bf882e7 0xa8c003832506be) (w 0x5840d4400782e6 0x2bbc0b74173812e 0x10a45b3416f89fe 0xc0654081a68547)) (q (w 0xb646478051054d 0x242c373854f0fce 0x140c57142a78586 0x11a1c7c2c30a0a) (w 0x10e61ab836d0a7a 0x290222cc3250bed 0x73c3de447d94ea 0x33c40dc81b71196))) (q (q (w 0x6cc17d44999036 0x7fc04683250ce2 0x181416a82d70526 0x13e20d9c67f11da) (w 0x3ac1b981e900da 0x234157894b0956 0x9545b7406d9232 0x207401b449b86aa)) (q (w 0xc942d08ad10b42 0x95466984ab055e 0x6741b9802d03b2 0x16945bc44bf864a) (w 0x136e19285510936 0x2c21886e30a81 0xfcc25344f5864a 0x174224dc2550936))))) (q (q (q (q (w 0x13d40f3806f0b42 0xc9424d8ba1097e 0x126c1e08ac480df 0x7dc3b843c1864a) (w 0x684338829d0412 0xf040f384310c46 0x126c5d084bf00de 0x1902037c4db064a)) (q (w 0x254a0cfc1df033e 0x12241a541df8966 0xd2a0f3c71b0b26 0xb344744209896a) (w 0x116c356841102e6 0xa7616185b10bd6 0x14cc474837b07f1 0x282c59d437b8586))) (q (q (w 0x8e616182388783 0xfe616a8977034d 0xc9412784a10341 0x241c5f3448980de) (w 0xc41b9883a8937 0xc441844031897e 0x72e0e589628613 0x27341558383071d)) (q (w 0x1cfc1ce83a7072e 0xfe435486a511da 0xa1c7c1a709ae 0xb0c33d40038586) (w 0x12fe161851a8943 0x1bf21a6c2c30699 0xb0c41744db8586 0x140e16187048a03)))) (q (q (q (w 0x19ca28dc2c30cdd 0xb0c5cf451d8586 0x14de16185e08a67 0x7b22a0c2c31369) (w 0xb0c65241ed8586 0x15f61618ca88acf 0x27a0c1c2c30305 0xb0c166409f8586)) (q (w 0x162e1618948859b 0xdaa2cbc2c31225 0xb0c3aa436b8586 0x5a616181688b3f) (w 0x278206cc2c301b1 0xb0c23745cf8586 0x12be16184ae88df 0x1a7220ac2c30829))) (q (w 0xb0c1e445d18586 0x2a616180a88793 0x822e9c2c311d1 0xb0c10240218586) (w 0x158c05b8480840b 0xb0e31885d0816f 0x92c00b0249 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,710609924673056132605642268686),(1,1805962143481282566),(3,15772426458),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8264798949741574537249),(15,846849518679326666305661681736),(16,20771581023421935140757281818489929759),(18,8265127751547974066200),(19,118761216090310),(22,15167774855),(23,118761685377159),(24,15772344455),(25,6826051998331864014994),(26,15571108008),(27,15839617196),(28,16376283314),(29,16912441374),(31,55616823422429918951276679),(34,46),(35,1753174),(36,7969916777283819143325),(37,1450038),(39,126035128817742714512039967),(41,36876591425276533602074650),(45,1013398430535639063),(46,16712032437),(48,1053967121133240477),(49,111611974123661),(51,124259512541362),(54,128657290084475),(55,15772344470),(56,936862535705043083),(57,129207784661199),(58,128657559036110),(60,71333560125763489681776779),(61,471006293562129204467311051484821211848735),(67,61662153550824910076674192),(68,15839617201),(70,15704932475),(72,9150512881256066441231),(73,15100780598),(76,2072757),(79,14942074387581001416719),(82,139104933019875),(84,427414925608023961080626757365047582867462),(87,747748125482682656079890096145),(88,1139547607003447468),(90,442401),(91,4259608110710796392204267426340886),(92,136904298848413),(93,123709488226461),(94,16980582557),(95,134154512720019),(97,62871780292669494613074056),(98,62871116281940435107168392),(99,112710479126664),(103,76171477229674284435521568),(104,708186330525489717430808944659),(108,2140056527770289782790),(110,534854176828936409132123234440),(111,846764701413171340),(112,138555177124021),(113,134705342283925),(116,14161666199),(119,36876591285657796515979290),(120,537328847686436063783228153996),(128,1139530017166491836),(129,8006855315719552426126),(130,15168397527),(132,36876702105761319039459408),(138,16980287676),(143,15100805265),(146,10537328779),(148,13825335326),(151,16711876821),(152,37783285790007848596013088),(155,129207784546484),(157,74961444524348239700934688),(162,534850550051423518200377278598),(166,114852565098911132379734061),(167,968390482009923719),(169,85768014127131),(172,940939013525403961419945697309),(180,222846737750257574251306500102),(183,120410080510090),(184,8043627180838777684114),(185,10551947481160811274251),(186,8633855443250588131468),(192,4353913519544891490351),(193,170160791804719721484038663928911795339295),(194,10551893420373096783894),(197,129207314800787),(199,16643973175),(203,14020088509750865256508),(206,118761685434503),(207,136355214147765),(208,15168323762),(209,136903426154641),(210,14228791441),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(214,1288046537603203086),(217,15532712519341821059094),(222,302093943650396725571251462161),(223,85772108308513),(225,302093036956032012399809863697),(227,93696215663672187228045337),(229,123708950945945),(231,123709487816849),(234,16980467931),(236,15772360917),(237,941366132379713688),(238,35667370210051597132808206),(239,12987052816778589241376),(241,13355992209000575352867),(242,10588962570899571654678),(243,71785451482656561149527207518283235342),(244,98416089710726),(245,124804368777350),(246,7626493056677130797079014851313736),(247,1044932981427511449),(248,92918531571846),(249,95117554827398),(250,99515601338502),(254,2900067),(258,25577393817150391245278141298661327990851740188678),(259,1008909682973278241),(260,12986944724889504055321),(263,136903694876840),(264,856725237389638849465598566430),(265,124259244081359),(267,138555177124066),(270,11142315338119512449038),(271,7986438199),(273,11145176661763119439317336480616995798389522440218),(276,128102769434758),(277,11585037196439035723823),(283,896305464738879200474060775435),(284,2028456387322359838346022978994186),(286,11544125578),(287,64683139709086750925578270),(289,11585104777371481120794),(292,2211005499581924213504224828604426),(293,15100780689),(294,702614872076328991),(295,15772483782),(297,2039931),(298,15772360908),(299,8670956046396216827927),(300,534853270134576201759936684176),(301,15772237994),(303,1925325),(306,1058473470143873224),(307,1013429227599626264),(308,14362542103),(313,13490323601),(324,37783285817036593588559932),(327,13892919441),(332,15839617194),(333,1378133375302656018),(334,11145265878355706820847746069780704271513174663191),(335,12081062034),(336,86441553765684210439544854),(337,118211392708743),(339,71946858811610900807382165356963610630),(340,29319845682366284872990737),(342,1116976276981882910),(343,14698602707),(346,138555177140458),(347,15704670331),(348,16980058293),(352,302093036956077053893306441775),(353,19608344250501238474852650561086677021),(354,86441553765684210439553055),(356,1121514518809772232),(358,14351814606019314769930),(359,16980582635),(360,128107333386409),(361,109411771653779054783848495),(367,337598992448083785202089618094239967789076),(378,67707889642691461432950839),(380,309514329630174494103362068497),(381,16376414386),(382,9298280537012527562924),(383,10551974489564368805902),(384,302075505649831975989350187030),(386,139101979893948),(387,272376128488520100196657659935),(388,11585406525693340565546),(390,9150593986729276547159),(393,134155586912434),(394,9298276029017134923869),(395,1843353),(398,139103322202272),(402,1925347),(404,968388282986922137),(408,1067469673812541582),(411,16711868569),(412,16443531475),(413,114363102445707),(415,1117023015488110772),(416,16980467938),(417,15772377295),(418,14497276111),(419,1933481),(421,1585320401054597152),(422,1805998431794724936),(430,1468216364308684806),(431,15168250022),(434,113812943519879),(436,118210990121095),(437,30225322453892447301099559),(439,7896156836882275721362),(442,129207314866383),(445,64470032541726257066436515234033901647),(446,16711868592),(447,968390482010357899),(453,136903694934229),(454,14698602550),(455,1349355714405606949392353875892428505312608278),(456,15101190301),(459,1585320401323098144),(460,16980582645),(461,455612715245090992391564951686),(462,13872496543863466033208),(463,986407080080081100),(465,136903627759820),(467,13872496543862660726840),(468,13872496543863466164312),(472,1058470171139219594),(473,14698102867),(474,53199119357155448965939336),(476,16711868623),(477,9335174021313938006230),(478,1058470171944525962),(480,1139539913509388494),(483,136903694876841),(484,1010265462141132823407404638240),(486,13872496543863466164280),(487,8080520668986196787347),(488,302093036956032014048943144986),(493,16712032463),(494,12765561280205473407007),(495,15772360911),(497,15772344527),(498,8670983143871089336518),(503,113812943544462),(505,14430150867),(507,986403777316839558),(508,292170776262191395368325038102),(509,12322920481182758551566),(510,12322920481182758518798),(511,12322920480632667160590),(512,136904970035414),(522,14315123814493300858897),(523,14698586323),(524,123709488226446),(527,123708951314630),(531,14698569875),(533,15772303506),(534,13873000948671133188152),(536,14430134419),(537,16375799955),(538,14020088513050138345532),(539,14020088513050675347516),(540,62569253518698029777346591),(543,126037084298715869127082010),(544,55501070128021962864207786374282338321),(545,1522266157712302098),(546,1585320401323032608),(547,1585320401323098192),(548,118211795427475),(549,14020088513050675216444),(550,65288340659811394471993479),(551,129758144512172),(552,16712114389),(553,101716369547403),(554,36876591425261138560073742),(555,292183168969494213759305252886),(556,1135043461311266994),(557,36876591425296876782157856),(561,94909310618605151255388186),(562,106390084357094681826557981),(565,542264285352588762849248731158),(567,2028471240184721180087657007497222),(570,14698586266),(571,130306356633800),(572,127557307908112),(573,123323789592901176462762026),(574,123709622509713),(575,122115380277621410111357000),(576,36876591425274334310449174),(577,15101255837),(578,36876702105755818997989401),(579,3579078226246335963158),(580,129208187281586),(583,36876591285657796515979286),(585,8265105228602035347534),(586,12618104419557713788950),(587,12618104419557713690646),(588,1135025311919120409),(589,1058462474557333643),(590,302093036956004974855905787918),(591,9298167939318281584662),(592,1841990940500246534),(594,7933045819780329840787),(599,15052993577442018517068),(600,139104932872407),(605,16980582616),(607,307039356319764441765379637276),(612,1008919573678522415),(616,119311441690777),(618,1017931723420352646),(619,29319698112917294823981078),(620,5821564106345514023924948718059542),(621,1824012830304206920),(622,36876591425296876782092320),(623,1135030266030170142),(624,136903761952921),(625,941338644052091025),(626,1007646),(628,74961665925842512922214550),(631,12766097225604768948298),(632,7018337712351167179808287438290975),(633,12765696388745191309338),(634,9298276035064247771270),(635,8744815161659289624774),(637,986403781008212107),(640,1747451636638908488),(641,1837523629186318408),(646,86441110935733452277014553),(647,8043627180838777618570),(653,1751918947952836614),(654,1769933346462318598),(655,458091013175318998247556653196),(656,12987052816778052313120),(657,968390482010374286),(658,35667370372187780586659854),(659,12765628834750780792858),(660,302085178237160657725253959702),(661,104576695564619044209549341),(662,954879131560116373),(663,136355146293354),(665,8296332505088187711695009974771730),(667,4427745545031283966004),(669,302086689431369227345535959066),(670,36876296178307006592376863),(671,1121520016971981005),(672,15089702383366206349318),(676,10552519480644684996630),(677,67707778687504694805348448),(679,10551929453568162258970),(680,139103389278421),(681,227057339383918),(682,1117015867252219962),(683,1693419988264460376),(684,114363102060679),(687,1044959372726902990),(689,36876702141800562626854968),(691,14942425704640249831496),(693,222108395831336),(697,435807185773817442327222927495),(699,138548129783824),(700,1121514517064655001),(701,113652309244508647182762056),(702,15053106169082507141192),(703,113812741693455),(704,1008892088638775326),(709,247605841542286926641138581510),(710,36876591411765184360210458),(711,139103993348269),(712,8265123215508592926751),(713,237502699847790),(715,14351832620417824284678),(717,32947139636544433371283490),(718,11812020305),(719,15052993577442286829597),(723,16711786672),(724,4219176990236809315549373482631224),(725,230905630081134),(726,228706606825582),(728,235303676592238),(729,123709487775768),(732,233104653336686),(737,103915124400275),(741,15168348338),(742,36876591425261138560106518),(743,14942272559708702466054),(745,14315123814493904920648),(746,1139547609621012695),(747,35666890738839013051064345),(753,15101264029),(754,14698127507),(755,15772377303),(756,136905574146274),(757,36876591425296876513656864),(758,120410215088282),(760,16711876761),(761,16980582636),(762,37782879903088132489469969),(763,1135043460707287218),(765,36876591425260588468715534),(766,15168364757),(767,12986944727088460570656),(773,63145469517485875874361892038716915792),(775,15168323730),(776,36876591425276533602140186),(777,47688529094927487779827796682612097046),(778,440744437271385382963905003546),(779,16980582588),(781,292180448849484048307209814030),(782,846776247560437913),(783,16712007861),(786,292170776262191395368325029902),(787,139103322177751),(788,15533207915304993062968),(790,13355924648408021327914),(801,36876702141797263689318456),(802,14020088505352482938909),(803,4178562652521092571248287256141846),(804,139102651064498),(805,1099006416613163155),(808,35667370372187780586659862),(810,29319845682389375690997777),(811,16711876789),(812,68311614263863674467983382),(815,8633760840166997958711),(817,12765561280206010277919),(818,123155504037921),(819,36876591425294127935930394),(820,4612217503662664540189),(821,1139547608614109337),(822,128657961738385),(824,15772483750),(826,36876591425302374742835242),(827,14315123789751604543522),(828,4353918048985189834794),(830,15089887040847405711394),(831,3449143),(832,3481903),(833,136903627710614),(834,3547451),(835,1135026963066347544),(836,14499591230488700059682),(837,14647165183078376472610),(839,11585118260682304167978),(841,136904768585881),(843,3449113),(844,3514649),(845,3547417),(847,12617969311018801094687),(848,12987052816778924843040),(849,113253321924623),(850,3383583),(854,3514655),(855,309518258860462696725544697887),(858,16711950509),(859,139102919499954),(860,3187043),(861,3187015),(862,136904366006482),(864,16980582573),(865,36876702132790063360565273),(866,74961665642066251663278130),(867,47152460892017924084555818),(869,302093036956077033001578782746),(870,139099764621342),(871,3547439),(874,16711950489),(876,3186995),(878,128656685785135),(879,15771852947),(883,3547447),(884,120411020517526),(885,9298140877039728304144),(887,118211795427478),(888,120410952818823),(889,113643565487816607464349721),(890,36876702105761318703857696),(891,80273610948638),(892,9187577555673994117318),(895,12986944727089064566861),(896,810742502202245148),(897,103367622220589221632466969),(899,1053922586415644778),(902,4543799540227711102773798325665824),(903,1139539913509396685),(904,1053928081825996833),(905,15101264017),(906,5030567483517601528060529791926328),(907,3481935),(908,3514703),(910,3187027),(912,27808651491856696322809878),(913,10551803340134145040398),(914,1117015867454496920),(915,104580126825650490355998736),(916,3449175),(917,3514711),(919,3383643),(920,614082941518399002286770864150),(921,909342),(922,16711549009),(924,8043428987816059871263),(925,103366442352694),(926,1053921485091233807),(928,86446829827249105673650198),(930,1135026959375114270),(931,16711122998),(933,37783285790007848596078624),(936,707149814161375372),(939,981868288160776225),(940,7932879158553416450186),(942,123709018439833),(947,35666890738833512875638809),(948,11437526291494759424041),(949,12685041810),(950,1801508028521545780),(951,118211392790675),(957,114363102478407),(968,1135035764193001649),(978,10551947470165694996494),(979,16711876777),(983,614082942625356764696279244815),(994,14698602698),(995,5030592215719805540794001300652062),(998,1117015862554853409),(1000,15705161839),(1010,16913219707),(1011,10551929453568162258958),(1015,124254478786698),(1035,264946673646426632560346054670),(1039,13355929156955920621615),(1041,80273610948662),(1043,80273610948666),(1045,927821796849270862),(1046,136349911801884),(1049,981864992377716826),(1051,98416425255046),(1053,15772205222),(1054,12618009843414642122777),(1059,1135006073687965820),(1061,1067467474789310662),(1063,309521886412770365600757448733),(1064,6936754982421794078865),(1068,136903694557337),(1069,119857236664347),(1075,708169410360348741612343779360),(1080,113813212414094),(1090,37781108803955435071840278),(1100,16912441398),(1108,810742502202146832),(1110,14631002247),(1112,9298280510623711592617),(1113,119850391560219),(1135,909419),(1137,94909679837262884557520955),(1141,55617266144289887205113992),(1142,3449209),(1143,1008859099196284955),(1145,138553498493024),(1146,299617157098822180734593597472),(1147,2892063),(1153,972895730972352647),(1155,116562259992721),(1157,3547423),(1159,8080601732130087682126),(1163,292170776262137352172796592150),(1164,15705260155),(1165,292180448849430005111681392654),(1166,968387729405624455),(1167,16644751479),(1170,11142328875306673487886),(1171,1135043461982617785),(1172,14020088512500382261301),(1173,118211527385238),(1175,12416606354),(1177,7490080713748104462364),(1179,118211392749710),(1182,103914385932346),(1185,64987289796530653948436616),(1186,103914385932318),(1187,3514721),(1189,14698602650),(1192,10551974491763392094230),(1193,12987052816778656350240),(1194,3416379),(1195,2580767),(1196,1134987379708313724),(1198,1116976276444995642),(1199,118211460325578),(1202,120410416455834),(1203,3383607),(1208,292180448849430005111681400854),(1209,3383639),(1210,13959831657),(1212,136353267245134),(1213,1117015867252219958),(1214,16980459643),(1215,3416445),(1216,1121530462063755417),(1218,123709622001783),(1219,136347428249630),(1220,16643973150),(1221,1053959968535207979),(1222,136354475204704),(1223,1008892088638775327),(1227,13023896755983721480206),(1228,3416411),(1231,1117015863091470423),(1234,272370990074094800674102657038),(1235,15101190304),(1238,139101979672721),(1241,27808651491856696255627278),(1244,128657559011467),(1245,128656685785118),(1247,103365435662481),(1248,1135030261869674529),(1249,9298212975316300472413),(1250,12987070831177165439005),(1251,10551893412126692392977),(1254,12987070831177367224352),(1256,128657893744736),(1257,1135030266030686301),(1259,114363101986951),(1260,94905289007684416478355482),(1261,136351858401432),(1262,6494024117452704669832),(1263,8080646800016091431062),(1269,11812053073),(1271,130307295944872),(1272,4612231018310374096936),(1273,15167701063),(1274,15167184935),(1275,13872496542762679066649),(1276,91277958146518317667762190),(1277,8264825958692135837751),(1278,116562125734086),(1279,981868287690530839),(1280,14228791503),(1281,12765583798203610259485),(1284,85771571437601),(1287,15168225414),(1288,16980082805),(1290,3481963),(1293,86446830160536372779540512),(1294,3416427),(1295,27506087995559712257204238),(1297,128656685883470),(1299,972895731106341016),(1301,129207784661197),(1302,15101264079),(1303,896337199484379458005610487855),(1304,15570952337),(1305,101716369547399),(1306,129207784521866),(1310,118211594018951),(1311,119860592492571),(1320,1135043461982617789),(1322,9150598488137598763160),(1327,123708951281806),(1329,856691383370994500845236084767),(1330,118211594494102),(1331,79168461332495),(1334,10552519480644684996622),(1335,7600761203478323535903),(1337,8634058129426297249996),(1345,16980541613),(1348,15101231264),(1350,16711811248),(1352,10551947470165694996502),(1353,2028466291749516060052333485178886),(1355,119857170497679),(1358,8634058125577939419334),(1359,10551803340134145040406),(1361,128657893843040),(1362,118211594543254),(1363,12765709902292852490266),(1366,1139539913509298381),(1367,1117015867454570701),(1369,129207314800794),(1373,1135035760770383977),(1374,26599578080272879938953242),(1380,15101190297),(1385,15704498299),(1388,118761685926023),(1389,114363102478471),(1392,1135035764528775371),(1394,136904366031017),(1397,10551893420373029634070),(1399,14698496147),(1400,16913350779),(1404,127558516875407),(1408,138554170015913),(1409,986406529854464205),(1410,8265123182521163702299),(1411,129206576586928),(1413,1121530461929537689),(1414,3514715),(1416,103915124400182),(1418,8707921672962785788108),(1420,138554170278089),(1421,5838848023),(1422,15839133801),(1423,123709018054801),(1430,127557308907629),(1431,15704481846),(1432,83569393745953),(1435,1139531116543705242),(1438,1017931177355690118),(1441,86441553801713007995387935),(1442,15101255840),(1443,103366442352785),(1447,14698561611),(1448,118761684885527),(1450,15704481822),(1451,64080005226082965445083276),(1453,15839395985),(1455,986404880519405710),(1456,16980476061),(1460,12322920488329584156742),(1461,124259244040326),(1462,127557778923686),(1470,827042477755603665680176070728),(1471,14630739998),(1472,4807473355764454970251643141218326),(1473,1135043461982658740),(1479,2072825),(1483,15570960529),(1485,15839338672),(1489,129207784562893),(1490,79170139185167),(1491,136903762043084),(1492,846853145456794517942531948614),(1493,113259361722383),(1494,103915124400267),(1495,124806650757288),(1498,138552290533454),(1499,98967590600871),(1500,1053962164874338334),(1502,64986551913254707258335368),(1503,136904768684185),(1504,129207784284330),(1505,11275657359),(1508,119861129699418),(1509,8634085150470546735193),(1510,98967590600762),(1511,16643973178),(1512,98967590600734),(1513,13288915049),(1515,120410617569427),(1517,130306826453197),(1518,37783396470472290853380176),(1519,118211594469399),(1527,1058460275534569670),(1529,123155772473377),(1534,139103992938665),(1535,3342435),(1538,1008919572671488015),(1539,9298140911124588765262),(1540,932325396946477086),(1542,15168250025),(1544,138554170417353),(1548,2072749),(1549,120410617381010),(1550,129756265054353),(1551,119856968982552),(1553,15101264084),(1555,981868291314892833),(1556,14630740022),(1557,981883686357368922),(1559,1704105),(1561,103915124400158),(1562,65289927187896921448718471),(1563,76471494841104117466824848),(1564,12081045534),(1565,123709084262415),(1566,136901614207006),(1567,1925150),(1568,868382),(1569,896308694488260742),(1572,1117012562408628251),(1573,8338838141910135947288),(1574,810742502202212376),(1575,1053941280395296874),(1577,927840490828922958),(1580,11585037196439035658266),(1584,9298086840441269624910),(1585,136901278662824),(1588,128646484713515),(1590,1008905284121591904),(1594,128657222721642),(1599,1324087980549529606),(1600,12987052816778924785689),(1601,109416531346112680586731562),(1604,101166680875153),(1613,2892057),(1614,981888633891168346),(1615,86446239585456102966550550),(1621,3309667),(1623,1135026961186545691),(1624,114363102011527),(1625,1058466322915647623),(1628,1053962174002225297),(1631,16913350825),(1632,86446239531406310368337942),(1635,86446239810629487265308694),(1636,123709756252314),(1638,136904298848432),(1642,846763051944411281),(1646,16711950496),(1653,8670987639219748421766),(1654,963853889651286074),(1655,119857236893723),(1657,8264992619920727711840),(1661,8634040080387332194393),(1666,9298212941231439978587),(1667,15975362285431414972430),(1668,264946674384318917356229492767),(1670,55616380669045303061651592),(1675,113812742217870),(1676,846853145456794517391634776082),(1677,15101264025),(1679,8302021240799134081227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa22c0c98f0b01 0x180c38142a98376 0x71e30181c68ba3 0x2492070cb8f01c1) (w 0x6d416145d991be 0xdfc23984fa8587 0x26e21bfc36d068a 0x7942a744fb882e)) (q (w 0xf1427f41e58236 0xec0dd88f28bc3 0x213c40d45ef8aee 0x101a2fcc8110fc2) (w 0x178403283c51402 0x1ac1e2825b09f6 0x62c67544fb8bc2 0x2bbc27d81eb09f6))) (q (q (w 0x17861fa84968317 0x23aa301c2e30409 0xa2c14288471466 0x1ef401e80830182) (w 0x6bc46589c10376 0x13342a246199036 0xda41aa86190c47 0x1f7c37781af12b2)) (q (w 0x294405f43698932 0x20c07c81990ea2 0x232c4e081bb0f7a 0x129c1aa84cd09a6) (w 0xda430cc43114ca 0x1f7c377881b035e 0x6bc30c43698932 0x12643ef86ef1036)))) (q (q (q (w 0x6ec06387bc8c33 0x134426688cb1382 0x18644ac802f0046 0x206c24c87df06d2) (w 0x10bc1488b068047 0x8de1d6823686d3 0x90e18c82430869 0x4b4068801502d1)) (q (w 0x141423740d180a2 0xe5c1a58385002a 0x1a644a3812d0256 0xb541fc80510dca) (w 0xeb608581b90c4a 0xd2c00a81610409 0x4b40d382ff072e 0x6e434c86ad128e))) (q (q (w 0x1b6414d40158216 0x34c23880f70d22 0x34e15581b90256 0x58400dc01b01b1) (w 0x1a5435281a705fe 0x27dc16b82ab01a6 0xeb400a877d0dca 0x5626081b90216)) (q (w 0x34e2068b2d0869 0x11206cc22317b9 0x146c33b42238b6e 0x35c08b82e10537) (w 0x190c49482430756 0x58c1ee82a10cc6 0x1f0459885690b2a 0xa4402285c70b8a))))) (q (q (q (q (w 0x111c20684130f3a 0x2c344a386850f0a 0x16c42c985530d5a 0x18143e187d70446) (w 0x141c34380b50fba 0x62a06bc7df0fa6 0x19c20c5ccb30786 0x1cca1d5c2270432)) (q (w 0x3a40cf43ad8372 0x6bc07e82e70736 0xbac45443dd8cca 0xf8c19f442f85ce) (w 0x2ff41a382eb05fa 0x7e40fb828d0ae2 0x1eb446f87b70cca 0x22a217ec0450b6e))) (q (q (w 0x2221a3c323063e 0x21a044c32513de 0x16ec227855d17de 0x106c04344478b7a) (w 0x2b6c1ee444f81fa 0x16fc2d085890d26 0x3f42238035089e 0x6bc19e82871152)) (q (w 0x143a1eec3470cca 0x2f04039823b04a2 0xd1c1ee842f064a 0x6ec3db87ad05fa) (w 0x237c33285b70e66 0x282429881af008a 0x204195819880e7 0xbc427081488477)))) (q (q (q (w 0xc3c4ab81ac84a3 0x1a9439f895285e3 0x193c26f42fd8966 0x148416685d28657) (w 0x234c356894702e6 0x199a1a3c507108a 0xf4c26e43dd8296 0x16c438c840f07f6)) (q (w 0xa7425c850087a7 0x16c43568173059a 0xa76090854a82e7 0x2062126c24d100d) (w 0x1b0a217c7dd0372 0x11be1d684479422 0x2d543e285890209 0xab4327846f16fe))) (q (q (w 0x11be05a81b9085e 0x41c27481d900e9 0xabc01c80b7144e 0x10345cb41d9816a) (w 0x15a40ec84df1902 0x1b0c321873f0bb6 0xeb4237803b0aa6 0xab417185310cca)) (q (w 0x2d40dc8987085e 0x137c0698c8088df 0x1e142ed856903b2 0x154c36186430e7e) (w 0x2514619803b0516 0xb8c2378311064e 0x19940df842f055a 0x6e44c383ad0a62)))))) (q (q (q (q (q (w 0x8cc14d40d3816a 0x190c2b48a3083b3 0xdd45aa429b8cca 0xab4171829b16fe) (w 0x2d44c380d3085e 0x34e0dc83ad0a62 0x81a14dc4c50715 0x30f429881bf1866)) (q (w 0xdf21bac0d30372 0x14c433283750516 0xa6c5ab437581a6 0x7ec191838b8102) (w 0x34c33281bf06ea 0xcf2069c531035e 0x81a1bac28b05da 0x6fc1748207863e))) (q (q (w 0xc9c458442f8a62 0x313414582ed06ea 0x6fc33281af085e 0x68a1bac53101a6) (w 0x19941ba81a38536 0x276c644429b8a62 0x237c1f187d886eb 0x16b4217c2230f9e)) (q (w 0xc4419387df009e 0xa2c19e87cb183e 0x81c626446f8fa6 0x2d43ee860508de) (w 0xdd40d780250f82 0x14c40df86650536 0x9460f420781a6 0x312a237c53101a6)))) (q (q (q (w 0xb4c11e83cb0672 0x1654041807709d2 0x193c3268b57020e 0x1f4c3e782a10572) (w 0xc9c022811506ea 0x41c27442a18f96 0x7c404584310bf6 0x241c11280c30192)) (q (w 0x30c15c82f28187 0x1ab450a82a1029e 0xcd421785b10b72 0xc9c08a87cb02c6) (w 0x199401287d3035e 0x18143e081bf0a62 0x2d4069829b0fba 0xe2061c46f040e))) (q (q (w 0x28c20a7c2bd0562 0x10ec0a78c4d044e 0xdd43e087cb0cc6 0x141c1038665037e) (w 0x943e980c30fbe 0x10bc2d88b0d0a62 0x34c14d87dd0c0a 0xf72112c46f016a)) (q (w 0xaec0a781930876 0xa841d58c4c8543 0x1c64586807b0fb2 0x88c06b85b10a72) (w 0x1f040d782250f9e 0xdd405a87dd0c0a 0x81c33281bf0536 0x30c3ef850708de))))) (q (q (q (q (w 0x14c406980250fa6 0x1f52012c207065e 0x8cc2c5407b8b66 0x1a141858053045e) (w 0xabc0b840538b26 0x30e15d814f0862 0x2daa069c32505f5 0x30741b6842909ee)) (q (w 0x1142db889d0546 0xc7c061833c81af 0x33ca061c37518da 0x31b20a7c33d1912) (w 0x53c174832f0716 0x30e01281af0186 0x9dc12382f70151 0x30142c18aeb046e))) (q (q (w 0x15845b6854d113a 0x1a1450a82d70406 0x16e435686cf0dce 0x8d436285b10b26) (w 0x42c461887f1546 0x2634462807b1022 0x86417689d1008a 0x2a610582db044e)) (q (w 0x2a419e83271601 0x30c01280b5035e 0x1b1414984588153 0x81e2ba8488837f) (w 0x81c10cc125106d 0x940df803100de 0x6bc19e832703f2 0xcf419388f301ae)))) (q (q (q (w 0x2a40618025035e 0x16dc5b6889c804b 0x2a41d58024837f 0x9614881cf0186) (w 0x151201ac3250069 0x6bc012858108fa 0x945a28664804b 0x6bc3118025835e)) (q (w 0x48c09281f08153 0x73e16685fa8187 0x3fc0c681a501e1 0x30c09f8187028e) (w 0x26fc02182eb177a 0x3c60d780250516 0x324041892b06a9 0x3fc09c81330182))) (q (q (w 0x3a064c33d02e2 0x2aa09cc0f90476 0x20c03b835506c2 0xbc54b84a9032a) (w 0x32407f813d0266 0xcf4173813902e2 0x2044234077864e 0x2ae19e819505ce)) (q (w 0x4ce18f8323108d 0x2a5c03281210045 0x20406f80c88047 0x2ac17388470046) (w 0x3c403b8133067a 0x322011c1af004a 0x65428780df00ca 0xb9c61580658102))))))) (q (q (q (q (q (q (w 0x192055cc9d067a 0x53c1738c6d0646 0x2a401180ab0a0e 0x8e07881af004a) (w 0x7cc0cc813d005d 0x2ebc082402f8102 0xcf4173802f00cb 0x192055c16d02d6)) (q (w 0x7ca06fc02505ce 0x5b405580df0ae6 0xcf401180f102d6 0x8c4a58025035e) (w 0xc7c19180648157 0x3c401180ab01bf 0x2ae07880de8047 0xcf417380f100c9))) (q (q (w 0x19601281af0156 0x7cc01e802f0769 0xbc0b68194805f 0xcf401280650102) (w 0xf3a017c1af0156 0x94055802f01f2 0x204287402f835e 0x2eba032c00b001e)) (q (w 0x3242fb8a9710a2 0x19449782ef00ee 0x6bc012833d05ce 0x20aa032c02f01e2) (w 0x6b4050860f01d2 0x41c21f86a7008a 0x2f340b18009175e 0x65c2ed82fa8157)))) (q (q (q (w 0x2ebc331872f0f0a 0x2e0c18940c9979a 0x32421d84a709a6 0x4cc5d78c6d0156) (w 0x2eb42e18c9d0ed6 0xc9c18f83231866 0x8c01780650622 0xa4407880a9004a)) (q (w 0x2f440da8c6c8047 0x35c462402f8e02 0x230c41a80210c22 0xe2032c62b008a) (w 0x180403282930862 0x1960a886330636 0x11240328c191195 0xcf4177898d016a))) (q (q (w 0x21fc01281af050a 0x35c4e84065836a 0x22dc1578c1a8157 0x30644e080ab0cd2) (w 0x6d44c6887f00ca 0xbc142833d05de 0x6bc0548023137e 0x277403c4065804a)) (q (w 0x182c09a87590b2a 0xf3437785390a6a 0xe42ed89270ac6 0x1cfc31982db035e) (w 0x24bc2a987850eea 0x177c08b81d880f3 0x158c05b81830ed2 0x129c01c84ad0526))))) (q (q (q (q (w 0x33422481210c02 0xb6c12080b500f2 0x6bc142833d05de 0x164c3738633004a) (w 0x13c42c840ab8c56 0x2c34055843b055e 0x1fcc319862b0b62 0x20b43fd87f50fc6)) (q (w 0x114142833d05de 0x26fc01781af0fd6 0x19401180a9004a 0x32629a85628157) (w 0xbc0558c190ff9 0x8c0548025137e 0x168c60e40ab80ca 0x16dc38887ed01af))) (q (q (w 0x1fcc02280ab0b6a 0x26fc017828500ca 0x1960548023004a 0x16dc40a80d71015) (w 0x2ae142804511be 0x176c03c864b0b81 0x191422582af0b2a 0x154c3348785101e)) (q (w 0x270401d85190636 0x2064055824d1832 0x19440887e1130e 0xbc142833d05de) (w 0x9405a81af137e 0x1daa032c0230152 0x3740a4864901f6 0x1e44d684d080f3)))) (q (q (q (w 0xde2d2803680f3 0xfcc2fe855d0945 0x17042e281a5098e 0x94148806504ba) (w 0x10c17580788157 0xa44055802f065a 0x8c01281af00ca 0x1b742a9402f8152)) (q (w 0x10d419483250f0a 0x1f940d285c50b2a 0xe415783f313a6 0x27044c0818f05f6) (w 0xc8415f82b3008a 0x6bc148833d0622 0xb9c0548023016a 0x23ca011c025005e))) (q (q (w 0x165c0e7402f8132 0x8bc10082030cee 0x1b3c13b82790466 0x113c5f740658b26) (w 0x22741a2836d09a2 0xbc03285b713a2 0x21fc3d9821f011e 0x2d441a88c31022)) (q (w 0x7ec022827d054a 0x6bc173831f067a 0x94054802317e6 0x1eac10f8064805f) (w 0x1e60dd87b50f46 0x164c367821d1881 0x2d403c8807043e 0x40c1a24079854a)))))) (q (q (q (q (q (w 0x4940fa40ab926e 0x9640a189030242 0xe6a06bc0fd05ce 0x2eac06b8103123a) (w 0x7e402280fd0116 0x6ec01d40d785ce 0x35c03c8c370aee 0x7ec022802f00e6)) (q (w 0xc7c19e827d01fa 0xb9c054802317e6 0x22017c1af004a 0xee0918a33007e) (w 0x9409081250021 0xfe054802317e6 0xbac09f82210679 0x250c62184a480f3))) (q (q (w 0x3b403c800f010a 0x17c456803f0022 0x940d781930332 0xbc054802317e6) (w 0xf9c1f485c8801f 0x1e603981be80bf 0x17c0c880ed017d 0x50c26984d11706)) (q (w 0xc9c2e182eb0442 0xc8c01d8229007e 0x2a40118bf3001e 0x17e0d78025005e) (w 0x14c04781170bf5 0x2fe408887f0f66 0x251440784df0c29 0x18145f983270622)))) (q (q (q (w 0x13c3d840d7816a 0x35c0dd87ab0f7a 0x16b43ba8557017e 0x6440a580790aa6) (w 0x13443e6807f0c0a 0x86c0a184ad09a6 0x1dac5d684530416 0x2d4114805f0022)) (q (w 0xc9c3f28311008a 0x3c191803b007e 0xbc054802317e6 0x4fa027c1af004a) (w 0xec01f804f065e 0x940d7800f0646 0xbc054802317e6 0x5b40b58010801f))) (q (q (w 0x18c27f404f97e6 0xc8c01d804f0ea2 0x8c5f98025035e 0x17e007802f0152) (w 0x10401489df06a9 0xec04284d10282 0x64c0cc804f0246 0x940d7800f00be)) (q (w 0xbc054802317e6 0xcf409e819c801f 0x12b41ce40298246 0x243c58c3511da) (w 0xc44191832f0896 0x3c01781af0052 0x2a40118bf3004a 0x1e2a01dc0b50c0a))))) (q (q (q (q (w 0x2eb422581ef0c52 0x5d4130404f8622 0x24ac1aa825f0b5e 0x13c19e845300fa) (w 0x16a401d803f0022 0xa7c05a860501fe 0x9400780f9035e 0xbc054802317e6)) (q (w 0x22a40dd8c6c8077 0xfe14682871872 0x26004800d0021 0x2d430280730191) (w 0x28041b6833a801b 0x13e02285b7113a 0x1dd41e680d31575 0x17e05a86050aa6))) (q (q (w 0x30c02f806f13a1 0x3e401f829f0012 0x9400780ff0c02 0x1824054802317e6) (w 0x142c280405f805e 0x17ec45b8387059a 0x119c0a5816d079a 0x154c2b181950eea)) (q (w 0x44026804f00fa 0x23c02f83230052 0x20d446188110f66 0x3fc0d7803b001a) (w 0xfc022800f01f2 0x2a40118bf3005e 0x18cc05a8605004a 0x238c58280be801b)))) (q (q (q (w 0x164c03286850502 0x1ecc047887f106a 0xf8c44e40119022 0x44014c5b713a2) (w 0x6ec3754011808a 0x4401c82af09be 0x3e414f80b50c76 0x8c5f98025001e)) (q (w 0x156c319802f0152 0xd5412f80608077 0xd9c1aa404d9736 0x2ebc25485af009f) (w 0xcf41758033027a 0x1342ca84350622 0x1cc2a987850bee 0xa7c05a860501fe))) (q (q (w 0x3c07c81af007e 0x2a40118bf3004a 0xce3198609005e 0x14a014c0290089) (w 0x207c10186390b2e 0x27c422c88c513f2 0x164c36786330c12 0x19dc30285b9142a)) (q (w 0x9fc41a855b0bbe 0x23c01480650502 0x20d440887b310fe 0x156c2ef803b0066) (w 0x3e414f8045001a 0x18cc30080b50c0a 0x2fcc012800f01fe 0xbc30480a90046)))))))) (q (q (q (q (q (q (q (w 0x181401d8032801b 0x9400780ff0c02 0x17bc00682dd0c12 0x8c5f9802f0c66) (w 0xea2014c0b50152 0x10dc29a8595163a 0x1dd43c280290896 0x2d430280730aa6)) (q (w 0x3416d833d0622 0xbc01f86330bde 0xa60d780a90046 0xc4401488c30021) (w 0x3416d82dd067a 0x3fc31986010bde 0xbc01f81af001e 0x94054802317e6))) (q (q (w 0x3605a86050c12 0x306419e82eb0011 0xfc5f981af064e 0x1ef40dd881a8023) (w 0xc8c00440299196 0x1f341778579067a 0xfc0088029001a 0x3c07c802f035e)) (q (w 0x2a40118bf3004a 0x3637587268013 0x164a007c3bf09fd 0x2314551887f1a0e) (w 0xabc5ed84d08023 0x1bc03640238dd2 0xa61d684c8804b 0x2052017c4ad0689)))) (q (q (q (w 0xce40389890d96 0x3e468680e50321 0xae01581268077 0xec01584e3027d) (w 0x10c00480c10196 0xc7c62782eb0516 0xe201dc1af0646 0x3141c9835508e6)) (q (w 0xa2c004876b0056 0x10cc191831f189e 0x52409f82511706 0x10c01d818d0106) (w 0xc7c1918c4f05d6 0x2d1a015c1af064e 0x6bc0408c4f05ce 0x2d1a01cc02b137e))) (q (q (w 0x66201dc02b035e 0x147c0158039035e 0xec1738c4f050a 0xe401589bf035e) (w 0x1f640dc88148057 0x6ec40a402b8056 0xae388802b0f6e 0xe625985f111ad)) (q (w 0x1b741a2803b915e 0xcdc297403f895a 0x2d44333404398ea 0x494383404d8b9a) (w 0x14e2538ad90242 0xac22d81051385 0x19442ff817280bf 0x313a030c5530e7e))))) (q (q (q (q (w 0x2f7a031cc190132 0x52c57085cd0aba 0x270c157894b0f8a 0x1034617806300be) (w 0x205401585eb08b6 0x2a7c3fb405f8086 0xabc3748053020e 0xd1445080611176)) (q (w 0x1ab402f84ad097a 0xac46688390b62 0x235c021881510de 0x7aa029c883066e) (w 0xdfc378805f8242 0x11436e80ab154a 0x2362030c105055e 0x30bc031804505f2))) (q (q (w 0x12b426887b70836 0x22ec40a83451972 0x220c02980610fa2 0x9409082b680a7) (w 0x176c2bd405380a6 0x1d4c30b864d11ae 0x270c28284db064e 0xde424a839708c2)) (q (w 0x2af447687290e7e 0x58c35486a509ae 0x121c3fb88831686 0x46c021802b119a) (w 0x20544378053115e 0x12b401c40619176 0xe602988af00c2 0xfd420684091141)))) (q (q (q (w 0x1cfc24b834b06ae 0xac35486a50e52 0xd740f240618116 0x15f428085410d76) (w 0x1c1c1aa801306ee 0x228421d83c506de 0x11424784fd09fe 0x20e40c980ff01f2)) (q (w 0x46c021802b119a 0x20544378053115e 0x220c0e485110a2a 0xe428c87f715e2) (w 0x1842a740658c66 0x15f425685410c36 0x4c0208377028e 0xf141b7870706aa))) (q (q (w 0x228421d841701d2 0x123c2f284fd09fe 0xac4668839008a 0x14643fb88af0236) (w 0xc8c18f8c4f05d6 0x10c40a886f00ca 0x2bc444181c900a6 0x18cc01c85190fee)) (q (w 0x140435d835c8083 0xfc26b8abd06f2 0x1c1c0098045091e 0x52c0b6816b0b9a) (w 0x14443fb8af10082 0x233431985190a2a 0x22bc08d80430056 0xe440a886f00a6)))))) (q (q (q (q (q (w 0xfe61780628027 0xac26b8041881a 0x21bc02988af0236 0x18600988d9102a) (w 0x13f419c802d06c9 0x13ec38380610296 0xadc1aa848f1142 0xac02285e51702)) (q (w 0x2054437811b0086 0x45401c864d0c9e 0xc9c30b88d70966 0x14c457801311b2) (w 0x1fdc0a8806080c7 0x18640a888300c6 0x12b425984bb11ad 0x22bc00988d900c2))) (q (q (w 0x52c1d9401380a6 0x6141ae4061892a 0x1c7c2218349008a 0x36c28e80030e12) (w 0x125424b8051003a 0x242c4b987e70a9e 0x20e41cb87490e7e 0x22bc08d80430056)) (q (w 0x13ac40a886f00a6 0xea009c0130072 0x4e00984ad00a6 0x190a00ec09d0a81) (w 0xe617185eb0b3a 0x257c4e183e10be5 0xe5c1a5840d1606 0x42c0d586a50e7e)))) (q (q (q (w 0x12b4438808b102a 0xac1a2836d0746 0xee00987d910de 0xd5c37c890b1435) (w 0x4bc22884730e92 0x1034500820908ae 0x15b43c88a31151a 0xac5c7821701c2)) (q (w 0x14c45e58c75008a 0x1f6401d88af021e 0x1d0201dc86f0026 0xd441cf40439216) (w 0x2052029cba70592 0xac2d886ad0a1a 0x228400987d910de 0x94c022803b0dba))) (q (q (w 0xee4378883043e 0x42c00a8163071d 0xac4668839102a 0x130443782e30a5e) (w 0x4c3ec803b11ae 0xf5c31d84be80c7 0xe9c1cb846d0706 0xc04476873f13ee)) (q (w 0xdac35486a5011a 0xfe448b81a70526 0x42c26082e309ae 0x313c1ba874080cb) (w 0x27dc3bf8cbf1216 0xec46b80450056 0x1f6443788150216 0x9c42a9406d8026))))) (q (q (q (q (w 0x3dc09582df0d2a 0x20e404d85970d22 0x14bc022802b0a62 0xec46b84c105c6) (w 0x4c3ec886f0216 0x5c102407982b6 0x4b416b8953072e 0x1a9434b867f0e7e)) (q (w 0x1f626082e30d52 0x1b42ef85dd00f1 0x6ac3fb88d915e2 0x18c032815f00fa) (w 0xec46b852f008a 0x20540858839119a 0xac00987d910de 0x2cdc2968cd480db))) (q (q (w 0x1d04036832709fa 0x1940a5815f00fa 0x11401588cd1072 0x1fdc01d852f11ae) (w 0x205408580631176 0x220c00987d910de 0x19626d856a80c7 0xe141eb846d042a)) (q (w 0x254c1cb89f7074e 0x1a5439f8775025a 0x2052036c4c105c6 0x154c16b827105fe) (w 0x233403686a512ce 0xb8c29780450056 0x4c3ec803b11ae 0x264578407990de)))) (q (q (q (w 0x1fe085881480fb 0x21bc031807d00f2 0x21ba031c0130fb2 0x1e600987d900fe) (w 0xe241eb834d0ed9 0x1bcc1d380f501e6 0x4b44a98397138a 0x1a644a387750256)) (q (w 0xa4c16a86e512ce 0x1fe26082e3011a 0xe241a58c9b0259 0x10a032c0650706) (w 0xe9c36e877f051e 0x313c10580650c86 0xb8c02285db1506 0x14bc03c807f0982))) (q (q (w 0x4c3ec803b11ae 0x144c466802b10de 0x146446c80990a2e 0x10447a404380c6) (w 0xb8c28c88d90086 0x235c29780630982 0x21bc00987d90076 0xd5c2e840418056)) (q (w 0x15a45b68565115e 0x23b416b83a703fe 0x1cfc3a186e712e6 0x116c1cb86dd0e92) (w 0x130417180450082 0x14bc031807900fe 0x4c3ec803b11ae 0x4e466802b10de))))))) (q (q (q (q (q (q (w 0x10602b80590ce9 0x10e089848b0a65 0xd5c476842d049d 0x58c54889710d52) (w 0xc941e04057821a 0x201c0bb801480b3 0x2184412888105ea 0x136c2b581ec802b)) (q (w 0xe5c4e6843d0a0a 0x1ca439f8379092a 0x1a943b384d711da 0x201454881630d52) (w 0xb94436886910c2 0x15c402406385c6 0x15e031886910c2 0x1aa41c788ed0aad))) (q (q (w 0x5461f8a9102c6 0x56023805700c6 0xb5c1cb80170c05 0x1a6c373873f025a) (w 0x175c396897302be 0x178200bc83d157a 0x17ac2d884550e56 0x3440be839680af)) (q (w 0x242c34d873f0256 0x246c00b872d12e6 0x5e171883d157a 0x1402031c8f7072d) (w 0x14442088ba90e3a 0x17ac394871716d2 0x1962d585b908b6 0x1f7a03cc03b1189)))) (q (q (q (w 0x23bc45b407f8e96 0x1fa428483068103 0x19845e4886b10c2 0x221a041c0470c0e) (w 0x2c62042c86105ea 0x271c3dd40a9881a 0x1bd43568819114a 0x2441fe40ab8b62)) (q (w 0x1c642458819114a 0x16c405585eb0dea 0x46c12b88648123 0x242c39f81e68157) (w 0x10ec0d040bf8d4a 0x3164cb834a8187 0x32620982fd138d 0x31624684910189))) (q (q (w 0x10e38c8043095d 0x21a2065c1611525 0x208443087e90586 0xfc427940d190da) (w 0x14840b940d389ba 0x17fc440888710c2 0x21d206bc5b1128e 0x34c18a8507068e)) (q (w 0x16c435681a90b9a 0x35e06b887e81a7 0x41c08d806f008d 0xbe017804681b7) (w 0x3760458d170e79 0x17a000c0010f49 0x287c21d8aa5147a 0x1c941d0808b0426))))) (q (q (q (q (w 0x257c19d840906a6 0x17e1b6834514e6 0x155206fc3571a31 0x11a070c4ad068a) (w 0x39625684b3068a 0x3b61a2836d07c9 0xec2078c5950531 0x1112038c41d00e2)) (q (w 0x1102079c40f0a2a 0x17ac4858719095a 0x11fa07ac5930b62 0x148435086350ace) (w 0x12ba07bc7490efe 0x27439f854101e6 0x115402b85530b9a 0x1b7c215409d8c56))) (q (q (w 0x157a07dc475082e 0x9541aa8543072a 0x1012081c3250e1e 0x21fa086c3630846) (w 0x3d2087c8870d42 0x12e41e440f58826 0x3ce07985210a06 0x4962e6814b1295)) (q (w 0x49e30d843b1835 0x19a095c6cb0089 0x19e4dc81e903d6 0x176c2c1854d05f5) (w 0x18bc118814d0b32 0x17340a5846a825b 0x247c302838c825f 0xd8c21080268267)))) (q (q (q (w 0x7ac2068558804f 0x12b40a5876f09ae 0x173209ac107068a 0x128200ec455003a) (w 0x7600e81170222 0xabc25581070249 0x46c097413986da 0x4f609c80470966)) (q (w 0x1fda09fc54d0ce9 0x347c3e24141963e 0x25c0d44147868a 0x2c340b180d2812f) (w 0x91c2c140d38b62 0x24c43541498462 0x77c206818a829b 0x1d2c256804c829f))) (q (q (w 0x52c27f404d8a0e 0x168c5db4171834e 0x4dc12a8b1515ca 0x15b402e83250ce2) (w 0x4de1e3820e80bb 0xe7a0b9c5d50975 0x5d61a78351099e 0x3162007c16d001d)) (q (w 0x6aa0b6c1a912ae 0x152205fc0c5017e 0x3162a285e300b6 0x99c09d850d0089) (w 0x16c435680c5099a 0x4ee0c780071232 0x1ab40beccc70089 0x247c08d81838b62)))))) (q (q (q (q (q (w 0x1c48c813b008e 0x61e68480448277 0x2194430818b90de 0x1c09d818d90d2) (w 0x6464be8af08277 0x2eac0d486ad0b62 0x13f4192866d0296 0x4ec02282af020a)) (q (w 0x191c0a58cc8832b 0x1ac12d41978b9a 0x13fc577816f056e 0x150c20683fb0742) (w 0x3ac046406b8bc6 0x151c0e88c1b0dbe 0x52c1d089a5081a 0x1a7c21d84fd09f2))) (q (q (w 0x1ca438b806b095a 0x2840c286a90d56 0x1ae023811b008a 0x288c081c0fb0205) (w 0x46c0cb806b176a 0x4ec0228195008e 0x40c597406b831e 0x1fa40a880ef1132)) (q (w 0x21841c680930266 0x114035887310ca 0x132c062406b8276 0x11c08d817c818b) (w 0x94c2d886ad018a 0x4ce10f810380d6 0x220c444852b0fd5 0x2664099887d10f2)))) (q (q (q (w 0x31425d85e30d4e 0x40c30380470996 0x1c0c6800700d6 0xabc29f8052818b) (w 0x46c303819680a7 0x8b407884368207 0x2ac2f483010bb6 0x94c231831b064a)) (q (w 0x1a9c4bf895502a2 0x21843f486a30e46 0x11c08180930e8e 0x1ac129804500a6) (w 0x2942584053818a 0x68c5e6406b8732 0x5f2049c6570f4e 0x12b44e687491216))) (q (q (w 0x21e415487ab0126 0x1ac444887d0a0e 0x1eaa052c05310fe 0x1f2c2fa84d30126) (w 0x29406d810b00f2 0x21fc43e88791112 0x60a049c06b00a6 0x157407140a584a6)) (q (w 0x2efc0a289811912 0x30ac07a800d05de 0x10ec53188b713fe 0x1e9c253819d0952) (w 0x94c2d88b0d0cae 0x1f52006c1070d06 0x12b426989ff00fe 0x229c283866280ff))))) (q (q (q (q (w 0x3421d889b113a 0x42c03c807f094e 0x2c34052810701b6 0x1ac049821f0b62) (w 0x292006c25300a6 0x34023811b0c0e 0x112035c18f001b 0xdc027407f891e)) (q (w 0xde2a88a0f0b1e 0x24643f28031064a 0x1ac328889b00fe 0x1fe48c807e809f) (w 0x183c58683f109dd 0x16c422a81310a0e 0x21f43f2888909ea 0xc9401b83250062))) (q (q (w 0x21fc43c807f0062 0x1ac0068053009e 0x13e4338044806f 0x3cc00e8541012d) (w 0x22fc41888b91182 0x1ab42a9873f01a6 0x26fc03b401d8b62 0x1ec413e8327039a)) (q (w 0xb1410e8a6d13fe 0x3d400e80450142 0x45c06d804f0026 0x164c36785b10d5a) (w 0x32aa00ec107004a 0x1654022881f013e 0x1fb445383270c9e 0x22841618525009a)))) (q (q (q (w 0x227c44e8829147e 0x34029801d1136 0x16b450e811101b6 0x1ac01b8107004a) (w 0x21f406b8878803b 0x41c012801d104a 0x1ac0068053006e 0x230402c8918803b)) (q (w 0xc3444d809d00ae 0x194441888b9116e 0x1fc02c87e4806f 0x155443f887900ae) (w 0x74023811b006e 0x36029800d00d6 0x273420684ad026d 0x21a44358875093e))) (q (q (w 0x74167818a803b 0x2a44352873f10ca 0x135200ec86110d2 0xc94018806f09ea) (w 0x247c0c3801300b2 0x2194434886b003a 0x1bc0c5401d90c2 0x218443288690063)) (q (w 0x1abc05e8874806f 0xdc023804d8106 0x41c430886910d6 0xde029800d003a) (w 0x41c01b8031123d 0x21944348053003a 0x11200ec00d10c2 0x2194459801d01de))))))))) (q (q (q (q (q (q (q (q (w 0x11e2006c00d1852 0x219420684130ada 0x1140c780ee803b 0x344a5814b004a) (w 0xc6083811b008e 0x318432783110255 0x1f3c487845b0046 0x227443c89791142)) (q (w 0x52c25683730062 0x944a586e90956 0x46c0858047055e 0x34029810701b6) (w 0x1140c7848e8047 0x4c55140318046 0x9ec18182d8806f 0x141de404f8cb6))) (q (q (w 0x7fc1af8b3d06aa 0xc9407d8105009e 0x16022862f006e 0xc94091812100cd) (w 0x961578105004a 0x118407b897503d9 0x12541eb87ab081a 0x155408780c903be)) (q (w 0xb8c3e58025008e 0x221c43f81b30a42 0x1a0439f80051102 0x242c476867f0e52) (w 0x28435486ab0d4a 0xc432d8045030a 0x16011800d00a6 0x11a012c4b3025d)))) (q (q (q (w 0x288a018c025024a 0x25e40188bb503aa 0x8c00288a5113a 0xad2002c00d00a6) (w 0x5d4164802397b6 0x46c02382af02e6 0xc6002800d01b6 0x5d416483250045)) (q (w 0x8e157810502e6 0xc422a8607008e 0x3402282530142 0x134c3744031800a) (w 0x46c08580470f9e 0x3224629404f820e 0x2eac32b885905de 0x115432384ad0926))) (q (q (w 0x8c0238607025e 0x94c0228031009e 0x160068053000a 0x31a42ca854108f5) (w 0x2c6c02585c501de 0x1bd42d6840d143a 0x95c08c8b2f10de 0x2184432805310d6)) (q (w 0x247c43980471042 0x8e0068005071a 0x15c44c81d5165d 0x21ac48f897b0046) (w 0xe34023886500a6 0x10a011c00d000a 0x16c42f5848f07a6 0x7402286a3017e))))) (q (q (q (q (w 0xe34023802304a6 0x21ac432886d1042 0x16029800d000a 0x1024040840d0bd5) (w 0xd141b68419095a 0x11542bf85ea801b 0x75c3d7401d8872 0x8e25687130a8a)) (q (w 0xc61a284c50a45 0x10e10e8c7f13f1 0xbbc58881c90e75 0x7c1bb8354809f) (w 0x1c2c1db843b082e 0x52c2a084ff09fa 0x1adc43a401f87d6 0x13f43f480eb08ca))) (q (q (w 0xd8c21385e506aa 0x101c2048823076e 0x7c0d4808b13ae 0x208437a84b3081a) (w 0x1cac35685530e7e 0x21aa00fc4fb0b62 0x7e00f80539592 0x193c08a836308ed)) (q (w 0x21d42038409064e 0x34437a86af081a 0x21a4292808b000a 0x1400f805310c2) (w 0x2cba00fc87310c2 0x7a029cc290686 0x11c48f82690232 0x11200fc00500a6)))) (q (q (q (w 0x21a4437808b0002 0x7c1c6806f126e 0x64308005020e 0x5443f480250299) (w 0x11c48f85cd1166 0x17a00fc87310c2 0x14c41a5840d07c6 0x11202bc345095a)) (q (w 0x3b4045886f102e 0x1cfc02b898d0832 0x21a43288a910d4a 0x14c000801f071a) (w 0x96a000c861000a 0x8f4349803b076e 0x1afc0fb85750086 0x57c3f4851d009e))) (q (q (w 0x208443081a90e46 0x16c4356800509f6 0x412985930d9e 0xee2288b0a803f) (w 0x10e0458b5f14cd 0x1c8c00f814d0fd1 0x94c43085b10d5a 0x4177803b0086)) (q (w 0x52c0b6401f800a 0x96c27f886f1316 0x8f43498311076e 0x7240fb85750e76) (w 0x10c27d8861009e 0x1400082ef0076 0x5bc1db866a809f 0x123427d89c510ea)))))) (q (q (q (q (q (w 0x261468d40538fd2 0x1a9439f805310d6 0x7c02787e90e46 0x21840028b1b0086) (w 0xec02381130232 0x7e000826905de 0x72443a83270e75 0x21a443080d10d5e)) (q (w 0x21d405e80828077 0x1b5443586af0076 0x9a4177801f10d2 0xee40008861008e) (w 0x11d200fc001000a 0x173401dc0430296 0xc6c225404388aa 0x188443a85db0a32))) (q (q (w 0xedc0b740538976 0x1a9c4bf805309c2 0xbbc02787e912a2 0x7c021804509f6) (w 0x14430800104a6 0x13e39a82088087 0x242c0d5803b034d 0x10c3e4804f0e92)) (q (w 0x40258047003e 0x3334435403b800a 0x4002804b0076 0x2184298804c8077) (w 0x12ea021c869008e 0x21bc0ac88750776 0x21ac05c80070fd2 0x25544cc897f0086)))) (q (q (q (w 0x21a43288a910d4e 0x443080050076 0x1400083b9003e 0x7e23a8b5e8003) (w 0x4c317813d0f76 0x22c047814b1566 0x400287e70a9e 0xda01dc91f008e)) (q (w 0x1ab42d8862f0686 0x247c00280450076 0x33414f403b8a62 0xf0c0b4808d00fa) (w 0x153c0b880510136 0x209408d84eb0fce 0x2b4c25f404382ee 0x53c230837907ae))) (q (q (w 0x1a7c24b810f03be 0x1aa435287290e7e 0x247c27581770086 0x220429880470236) (w 0xfbc2f64043910e 0x23c0a583b70f56 0x1f9c2a781710116 0x2f5c046404d8236)) (q (w 0x1a7c0a781270876 0x1364394873f0116 0x221c08d86a90d4a 0x3840128043009a) (w 0x14c4022803b110e 0x11c08d891f000a 0x7f416040258002 0xe843a78aa3118a))))) (q (q (q (q (w 0x52c27f85411566 0x20d43f3854f0136 0x16c41a18aa28077 0x14022803b0d5a) (w 0x9448f80470002 0x64421c8a5e8077 0x22c011814b1566 0x400287e70a9e)) (q (w 0x642011c045008e 0x8c35685b10686 0x21fa011c91f000a 0x8e01280230076) (w 0x9609c862f0025 0x2a8c14e89fb016d 0x13ec00080251192 0xc941a284ad028e))) (q (q (w 0xabc5528107020a 0x252a012c023000a 0xabc55284fb026a 0x2634012887e8077) (w 0x8c08281470076 0x4541aa4023800a 0x3304045832707de 0x408d87e7193e)) (q (w 0x1140028325155a 0x125a012c9190fca 0x1364394802d13e6 0x246419280250d52) (w 0x46c00284b3003a 0x2f4c32140258002 0x71c171843903fe 0x216c0e587d3096e)))) (q (q (q (w 0x24642d585cd0cfe 0x22fc01288b7000e 0x247c01180050ca2 0x9600080470236) (w 0x24643f283250681 0x247c00284b3003a 0x221c00080470236 0x6a021c023004a)) (q (w 0x121436181c70556 0x54c0e587cb12ba 0x11542e6867f00a2 0x21fc00389190b56) (w 0x94443887d0086 0x14023891f0236 0x11200dc0230002 0x1494419802d145e))) (q (q (w 0x22c21883a100d2 0x24dc552801312be 0x287408380db081a 0x42d6801d0bd6) (w 0x6c1a284ad0046 0xf8c48c4025800a 0x133429288b68087 0x42c49b807b0116)) (q (w 0x32026c345020e 0x13422a85cd0116 0x6c0218001004a 0x40c780050046) (w 0x257c1828a9c801b 0x36c2068889127a 0x742f5874b0e1a 0x12b41b680010a62))))))) (q (q (q (q (q (q (w 0x1400d8043068a 0x345e7802310fa 0x2ec0458a6c804b 0x1ab4012887f0832) (w 0x10c0068bcf0b62 0x3600280230036 0x78c33a84a117fd 0x6e2d68a1d046a)) (q (w 0x6c03c80b91265 0xe841f5815b02a2 0x105c2a686bc8047 0x220c1358b5f0cea) (w 0xe8401182a70f56 0x23c0a584ff1566 0x164c04580510136 0x46c30384550b9a))) (q (q (w 0x13ac1298001000a 0xfda011c00d008a 0x134c0188aa5147a 0x11c1a28175055e) (w 0x8e00680050046 0xbbc6448cc10089 0xc63e98c2b004b 0x58c67680251799)) (q (w 0x12d432b87a70062 0x2e4040801d095a 0x17342d8885b0d5a 0x14023811b0c0e) (w 0x8c00682530002 0x41dc800c8003 0x197c46b4001800a 0x1cf42128140800b)))) (q (q (q (w 0x14216400d91be 0xedc5e1875d0aca 0x125c1ab841f0812 0x30bc46b886f0cc2) (w 0x23b400988c5084a 0x346c67d40058e52 0x7600988c5095a 0x1aa43f38a9f0019)) (q (w 0x231408d801d000a 0x237c437801311ae 0x1602380010686 0x1446f83431105) (w 0xec4e840058002 0x140828147064a 0x303401a40058002 0x28ac1aa800d8ade))) (q (q (w 0x1b7400ec32501f6 0x160008005008a 0x18a011caaf04a9 0x96298854913a6) (w 0x1f4c00b83570cb1 0x31240b188311172 0x67c19f40178236 0x1ea429d8c1d0876)) (q (w 0x12c43a82f90a0e 0x237c00983250682 0x25ec000865d008a 0x1445988690a62) (w 0x24bc36f81928063 0x39c2154035865e 0xd40a1403b81d2 0xc942e581c901fe))))) (q (q (q (q (w 0xd5c0168a0e806b 0x5c2a78abd09b2 0x143308025006a 0x172c01d83410236) (w 0xf7c0138ba306aa 0x446f8013064a 0x267c01a80ce802f 0xa4c01d80170966)) (q (w 0x2e8c01383550b96 0x4c1ef83250682 0xc4298800111be 0xec2e54017808e) (w 0x1f2c1aa8025806a 0x8c00a8ba3004e 0x21f44438661064a 0x56298808501c2))) (q (q (w 0x46c00a88df1105 0x4023801710c2 0xf8c0094015800a 0x56000801511be) (w 0x5e187826d05b1 0x1a9c35489550cfe 0x21e4330865d198e 0xc3a016c5b7147e)) (q (w 0x30c294403184de 0x1640168c070526 0x226c51f832501b6 0x19742db86dd10ca) (w 0x140008015008a 0x21ac003886e802b 0xf54170859a805b 0x1c8412182950c26)))) (q (q (q (w 0x3414442831b0c8a 0x25540b1883911b2 0xee3fb86a712fe 0x2d0a01fc425007d) (w 0x11c1c8811b0076 0xee45d88d71106 0x341402d83a11365 0x2ec5a2895f01ba)) (q (w 0x109401f803b06da 0x19744e888831176 0x237c01680450cc2 0xee00280150002) (w 0x255433f8293002d 0xd5435386a90b96 0x21fc5d18a91004e 0x36c1ef88b70102))) (q (q (w 0xb401d8325000e 0x198432e804511be 0x5e00a80050002 0x1f42016c2231139) (w 0x5400b802d000e 0x313a002c001000a 0xf6c03c8cbf0d6a 0x15b430f8b8f11be)) (q (w 0x100200ac0050002 0x11436e805d0bce 0x60008005002a 0x1610e802b0021) (w 0x9f413183090679 0x237c01589d08023 0x255401881ac802b 0x5e37286e10d5a)))))) (q (q (q (q (q (w 0x30ac64e861d0ead 0xc60d781630102 0x209c07c85c3079d 0x13ec214828f1962) (w 0x12b42f885548077 0x9b413882f0807f 0x1eac12587ea8087 0xc5c3e581b70362)) (q (w 0x624519833c8097 0x13601e80c1076a 0xda015c02b1189 0xe8400d40378c5e) (w 0x29c2018a0e809f 0x96192802480a7 0xd5451a805307dd 0x202029c0710936))) (q (q (w 0x10aa02bc1630e72 0xe8421d8a350016 0x229c6038aa70cce 0x226c2d88b0d064a) (w 0x1661d084fe8017 0x56c4fc82030036 0xac0a5819b02be 0x11c30385930d9e)) (q (w 0x37c205405b8012 0x6c00183a10e3e 0x26c04a81e1052e 0x46c2fd858d0116) (w 0xe30385b10e56 0xac02284eb00b6 0x2d40048047006e 0x9042c5405f8002)))) (q (q (q (w 0x8410682030062 0x144fc88b90522 0x216c02b8caf03ba 0x46c0cd816302be) (w 0xdc2c986cf0056 0x2d400480470c0e 0x1ed425787b28043 0x101c20584290872)) (q (w 0x6c25083a1074a 0x25404781e1052e 0x1634001808b0136 0xe08d86070bf6) (w 0xa3c0188c190041 0xc42d80570522 0x2d4004804700be 0x40158037008a))) (q (q (w 0x13fc026890e8007 0x6c3f687cf0742 0xa5c0da81b90522 0x30145d5809b012a) (w 0x17ec2c68aeb0116 0x11408d81af00b6 0xdc2d886ad0056 0x2d400480470c0e)) (q (w 0x522010c0030002 0x1d3c141804d83fa 0x80c2cb85410da2 0x144fc81bb041a) (w 0x46c0cd808103ba 0x28742c986cf0056 0x2402386070b5a 0x1a7c21d8714800b))))) (q (q (q (q (w 0xb6c17784af114a 0x128419e87cf074a 0x226c0dc82910036 0x7841498297113e) (w 0x2eac04d80950622 0x1b2c2c68aeb180a 0xc01080050bf6 0xac2d886ad0e56)) (q (w 0x46c30381af006e 0x40048047016a 0xc940064003808a 0x3ec5158354800b) (w 0xc44308400d864a 0x224186833d02c6 0x19c441d85710872 0x120416c82db03fe))) (q (q (w 0x2e8c1aa85cb0526 0x19fc08d81af07b6 0x1400687e50b56 0x181c00183250682) (w 0x405a8009008e 0x97c2d18b148037 0x3012010c85b0062 0x842fd8aeb0016)) (q (w 0x6c13285710112 0x343f285b10d5a 0xc1928341000a 0x2d408d8607008a) (w 0xe0008009008e 0x20442d80250ead 0xd541ef800d02c6 0x5400283251746)))) (q (q (q (w 0xb62005c0010006 0xa4c00580170086 0x181c5d183550b96 0x2402380b50236) (w 0x1419280450cba 0x2e0008003002a 0xd42d1844d0431 0xd5458a85cb01fe)) (q (w 0x1cc3e787ed06d2 0xb40148023036a 0x14006800b00ba 0x11400a85b7064a) (w 0xc0008009035e 0x31c01e88268007 0x1d42f28355001e 0x1614882730076))) (q (q (w 0x10a460e884b1539 0xd6c0658aea8017 0x2c43c86ff06b2 0x1ab439583570d3e) (w 0x154c2d8853d0e7e 0xa44002887d1232 0x181c0d78015007e 0x2402380b50236)) (q (w 0x2cc412688251102 0x443f81bb0f56 0x14a002c0450006 0x2e19283df004a) (w 0x574207845d0471 0x2f741aa853d02c2 0x221c1b485b701b2 0x1f94005805d10f2)))))))) (q (q (q (q (w 0x9cc444800d10fa 0xc9401f82910682 0x240238045000a 0x1eac4128881016a) (w 0x21fc1268b310376 0x29ba001c0030002 0x269a002c85b15d6 0x1d41aa400b835e)) (q (w 0x337418b8c1114aa 0xc5c001400d863a 0x30ec24e8c26801f 0x46c30385470496) (w 0x140d78009008e 0x16c4356800d001e 0x6bc022800b0dba 0x11c05a811b0c0e))) (q (q (w 0xc0c880010012 0x1400e8006800b 0x4001804b0006 0xe00988c48003) (w 0x165b08c8309fd 0x2e051851d0d19 0x4403400d8032 0x4e0008c3e801f)) (q (w 0x5e02880d50019 0x6634486d30505 0x55c027401b8d1e 0x2cdc1aa87e1021a) (w 0x6c40d8965000a 0xb2c1158311048a 0x17644fc820d0406 0x1b3c1f580d5002e)))) (w 0x16b450e85930d0a 0x1ffc409814b015a 0x7602282350002 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,31),(1,15705309290),(2,7342858740376264691049516243968042),(3,15772426458),(4,1761313),(5,193128923104871765245213884422),(6,193128923104894284342929514506),(7,58),(8,6369132225842615588939620994637863),(9,235),(10,128657893744673),(11,23575307996205114928005135),(12,30225064172449968842620944),(13,427415424068519903334853344988631700619280),(14,298121750138384514258575830622716697993239),(15,986402128183566478),(19,14497210569),(23,13892264022),(25,614088986147497055089330470938),(28,29245490660856951585136728739225534489),(32,36876591425302374742450187),(34,46),(35,1753174),(36,7969916777283819143325),(38,896375582879152222480900694061),(44,14698102859),(48,103371237782428219601018902),(50,1393962652311565614817390956938745240084856864),(54,8356652373860996741018498254446614),(58,128657559036110),(67,61662153550824910076674192),(72,41210246402274352209740168049849925664),(76,2072757),(84,138554170220625),(87,747748125482682656079890096145),(88,1139547607003447468),(114,113807574442073),(128,1139530017166491836),(130,15168397527),(132,36876702105761319039459408),(138,16980287676),(143,15100805265),(148,13825335326),(150,940943844211168033537987665965),(152,37783285790007848596013088),(155,16711876816),(159,68611041800169427145670698),(163,123709756727503),(172,940939013525403961419945697309),(192,4353913519544891490351),(200,1917051),(208,15168323762),(210,14228791441),(222,302093943650396725571251462161),(225,302093036956032012399809863697),(237,941366132379713688),(254,2900067),(260,12986944724889504055321),(264,856725237389638849465598566430),(267,138555177124066),(271,7986438199),(277,11585037196439035723823),(287,64683139709086750925578270),(292,2211005499581924213504224828604426),(308,14362542103),(324,37783285817036593588559932),(335,12081062034),(342,1116976276981882910),(343,14698602707),(346,138555177140458),(360,128107333386409),(395,1843353),(398,139103322202272),(404,968388282986922137),(405,8707872128966824009758),(408,1067469673812541582),(417,15772377295),(445,64470032541726257066436515234033901647),(446,16711868592),(456,15101190301),(468,13872496543863466164312),(476,16711868623),(488,302093036956032014048943144986),(511,12322920480632667160590),(522,14315123814493300858897),(523,14698586323),(531,14698569875),(538,14020088513050138345532),(546,1585320401323032608),(547,626454483893474856689256030233),(557,36876591425296876782157856),(562,106390084357094681826557981),(576,36876591425274334310449174),(577,15101255837),(578,36876702105755818997989401),(587,12618104419557713690646),(592,1841990940500246534),(623,1135030266030170142),(626,1007646),(633,12765696388745191309338),(637,14698537099),(641,1837523629186318408),(656,12987052816778052313120),(659,12765628834750780792858),(667,4427745545031283966004),(681,227057339383918),(689,36876702141800562626854968),(691,14942425704640249831496),(709,247605841542286926641138581510),(710,36876591411765184360210458),(713,237502699847790),(719,15052993577442286829597),(723,16711786672),(725,230905630081134),(726,228706606825582),(728,235303676592238),(741,15168348338),(743,14942272559708702466054),(748,1360145914559447054),(754,14698127507),(758,120410215088282),(763,1135043460707287218),(764,5111721864410429299207619614081054),(775,15168323730),(779,16980582588),(783,16712007861),(787,139103322177751),(790,13355924648408021327914),(801,36876702141797263689318456),(802,14020088505352482938909),(810,29319845682389375690997777),(818,123155504037921),(819,36876591425294127935930394),(826,36876591425302374742835242),(827,14315123789751604543522),(828,4353918048985189834794),(830,15089887040847405711394),(834,3547451),(837,14647165183078376472610),(839,11585118260682304167978),(841,136904768585881),(848,12987052816778924843040),(858,16711950509),(859,139102919499954),(860,3187043),(861,3187015),(864,16980582573),(865,36876702132790063360565273),(867,47152460892017924084555818),(869,302093036956077033001578782746),(870,139099764621342),(871,3547439),(883,3547447),(890,36876702105761318703857696),(891,80273610948638),(906,5030567483517601528060529791926328),(908,3514703),(916,3449175),(917,3514711),(920,614082941518399002286770864150),(930,1135026959375114270),(948,11437526291494759424041),(957,114363102478407),(995,5030592215719805540794001300652062),(1015,124254478786698),(1039,13355929156955920621615),(1135,909419),(1186,103914385932318),(1187,3514721),(1189,14698602650),(1202,120410416455834),(1219,136347428249630),(1228,3416411),(1235,15101190304),(1238,139101979672721),(1245,128656685785118),(1254,12987070831177367224352),(1260,94905289007684416478355482),(1269,11812053073),(1274,15167184935),(1276,91277958146518317667762190),(1278,116562125734086),(1280,14228791503),(1281,12765583798203610259485),(1284,85771571437601),(1294,3416427),(1302,15101264079),(1348,15101231264),(1350,16711811248),(1363,12765709902292852490266),(1367,1117015867454570701),(1380,15101190297),(1404,127558516875407),(1414,3514715),(1447,14698561611),(1450,15704481822),(1453,15839395985),(1455,986404880519405710),(1456,16980476061),(1470,827042477755603665680176070728),(1479,2072825),(1483,15570960529),(1490,79170139185167),(1500,1053962164874338334),(1512,98967590600734),(1518,37783396470472290853380176),(1540,932325396946477086),(1544,138554170417353),(1548,2072749),(1553,15101264084),(1559,1704105),(1561,103915124400158),(1564,12081045534),(1567,1925150),(1585,136901278662824),(1624,114363102011527),(1628,1053962174002225297),(1631,16913350825),(1655,119857236893723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261233 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1a1424082db0021 0x4b400d40118b26 0x27e410680110526 0x164c34286cf0bb2) (w 0x16b450e85530f0a 0x8d400087ff1026 0x22c00f401b808a 0x1440d801b003f)) (q (w 0x8d400085ad143a 0x2b40a5800f008a 0x162c3a7804c8037 0x83410180110942) (w 0x164c36785d913f2 0x1ffc40985ad143a 0x55400f80450002 0x7400d87e102ae))) (q (q (w 0x52c0008815001e 0x1b5c12282828037 0x80c16585cf0456 0x5c2ec89f9041a) (w 0x164c34286cf07d6 0x11400088150ffe 0x162c3a6804c802f 0x83410180110b9e)) (q (w 0x164c36785d913f2 0x1ffc40985ad143a 0x4602281670002 0x11a41ec83810a6d) (w 0x4c414484350c1a 0xc9c4a284df139a 0xbdc14a82db067a 0x9d416c82d704fa)))) (q (q (q (w 0x5c008800b0406 0x5940b38045046a 0x205400d880f19de 0x1b3c2d889470026) (w 0x154c3c285930dce 0x1ffc1f580ad001e 0x1bda005c0011022 0x10343f085e51962)) (q (w 0x4627d86f508ca 0x27e4122820d0031 0x1adc5af808b0bb2 0x11405685930d9e) (w 0xa5414987ff1026 0x172a00bc001100e 0x345af8055027e 0xfac16589f90116))) (q (q (w 0x8d405685930d9e 0xca200cc2970526 0x11c3e082910852 0x16c44a3801100da) (w 0x4600088130aa6 0x2d7a00dc5950569 0x6842e584271812 0x206400d881f0a9a)) (q (w 0x5c40d80190022 0x20442c686cb0526 0x287400087ff100e 0x114001800b0b5a) (w 0x165419540118026 0xebc27980178b0a 0x1ffc16589f9001a 0x3614b8235101e))))) (q (q (q (q (w 0x1cc435084ed002d 0x20644078811008e 0x185c00080031972 0x16b450e85b1128e) (w 0x19f410089f8802f 0x117c20385030116 0x199c1d0840d0702 0x2a9c4e681310632)) (q (w 0x3400b881b09be 0x163436582950622 0x204440783d1046a 0x440987ff100e) (w 0x16c44a38b0d07d6 0x16b450e85930d9e 0x440228003015a 0x9a005c0130016))) (q (q (w 0x2c2008c45b095a 0xa7c08e87310d82 0x128421d8427008e 0x167c27e894b0132) (w 0x1f840ab81550022 0xddc0228235000a 0x16b450e89650bda 0x440387ff1026)) (q (w 0x1a8401740118296 0x5e2d8894708b6 0xedc37a80a906a9 0x252c27f8417008e) (w 0x1642c2401989fa 0x8d400c88190036 0x28740a58011008a 0x4c00188070b5a)))) (q (q (q (w 0xcc2008c0011022 0x16142a683a10fde 0x193c11a8595103e 0x1b2c14983110d6e) (w 0x16b450e80450b1a 0x76000880709f6 0xe841b885cb13f9 0x207c2c286f70a9a)) (q (w 0x5c00c863d02d6 0x8d427d85ad143a 0x85a00cc81b100e 0x6e00d881f0a9a) (w 0x1f8400c801f9032 0x163436589d90526 0x4400e881b008a 0x201c40880130006))) (q (q (w 0x28742c986850002 0x2802005c00b0b5a 0x2f441938c2f022a 0x5c28480990fc2) (w 0x203c5c78c191032 0x4dc40c40118002 0x4c4256840d002e 0x4440d84df139a)) (q (w 0x251c0008811101e 0x1392005c00b0b62 0xee402340118002 0x6600089870c0e) (w 0x2c00988df0005 0x822005c0110032 0x2012008c047081a 0x2df2005c0010016)))))) (q (q (q (q (q (w 0x203c5dc837b0d76 0x6640985b10e32 0xabc2a68b4f0ce9 0x2f4200ec235020a) (w 0xa444d68b9705a2 0x104c3d080750132 0x7402386f5081a 0x200c5c78c191032)) (q (w 0x2d54403821f1016 0x201a010c0010252 0x760008b55003a 0xfb43a681fd0ce9) (w 0x12cc35080650ace 0x16c44a385210dea 0x206c00e8047003e 0x202c40984eb0042))) (q (q (w 0x16b450e8803046a 0x2d540948807043e 0x2d6c3d0401d8002 0x1d140988655081a) (w 0x16543f08b611036 0x203c5dc86791406 0x87c2d88b0d003a 0x4c0018b55046a)) (q (w 0x4a440388111016 0x201400580011006 0xccc30b400b8002 0x1e8420985f8803f) (w 0x2f42010c1d30392 0x9661780238132 0x2e3c07287c7081a 0xe2013c0010d9a)))) (q (q (q (w 0xa440e987c1055a 0x7400c4029930e 0x104c3e38091088a 0x202c29080290f42) (w 0x2c2d88947004e 0x2e3c4c380130006 0x237c0008c190d9a 0x207a00cc0130006)) (q (w 0x7f436180450c6e 0x10540e486b90f82 0x146428887c70fc2 0xa400b80e50f42) (w 0x204c001800b1032 0x16b450e80191036 0x201c10f80130322 0x8243e040178002))) (q (q (w 0x2a342d3840d0d26 0xee430f80471872 0x16c44a380170ada 0x201c10f80130322) (w 0x4c00188df0002 0xab40e187a0802f 0x763e088190052 0x30e4546837d0021)) (q (w 0x1f0400e856d0c3e 0x202c2d88021128e 0x201c10f80171376 0x64400c800b0002) (w 0x2e00088110026 0x1cc2008c009008d 0x1534163860f0876 0x16342ed881f0ac6))))) (q (q (q (q (w 0x52c0b5864d0b2a 0x244a2800516c2 0x16b450e8003046a 0x20642598607002a) (w 0x4c5aa80111022 0x40058045100e 0x5e40c040058c66 0x5ec01940178b1a)) (q (w 0x660008b5502fe 0x10346178c190045 0x143f080190212 0x206400a88110022) (w 0x2c022801316aa 0xa4c0c040058002 0x92200cc319025a 0x161c020863d037a))) (q (q (w 0x1ae40e281fd103e 0x1da434586770d62 0x1b9c2c68181090a 0x1a1434785ad143a) (w 0x8d400886070b26 0x105c0d28b96803b 0xb6c32187150ad2 0x17da010c291067a)) (q (w 0xe8407e86750a9a 0x158a011c4ff0326 0x153416d881f0c72 0x287461c85f7067a) (w 0x9e40d88190b5a 0xcf40438aaf0091 0x9c0fd82e701fa 0x8d4011814b0d96)))) (q (q (q (w 0x7414980210cca 0x240d781771866 0x13ac40884b31026 0x1ffc40d8019197e) (w 0x154c00188190f0a 0x181c00a85ad143a 0x27ac08440098022 0x282428c86450522)) (q (w 0x1440d80090fc2 0x542a987851022 0x2d5440c80110c0e 0x2c02288070026) (w 0x2be419e40058002 0xe8416d85690662 0x158c1d4854d1016 0x176c40f86790b0a))) (q (q (w 0x454327864d0b2a 0x1dd411a81af128a 0x12cc2d68a1d0aa6 0x2631980111022) (w 0x84424b840d0ef5 0xc4400683a10212 0x280c28480170a4e 0x1f8467786c70382)) (q (w 0x164c3678003046a 0x28744cc85ab0e52 0x12cc30380150b5a 0x3640780111022) (w 0xcf42b482db0c85 0x2ba00bc291172e 0x30cc00b87a10166 0x206c5ee840d197e))))))) (q (q (q (q (w 0x14407800d0012 0x201c0d788190966 0x164c36780031022 0x4c5aa8045002a) (w 0x2c00886070002 0xc5c7801a800b 0x542d68a1d100e 0x40098b55008a)) (q (w 0x1400580110c0e 0x92001c001100a 0x269c0e88c1903b6 0x1600180011592) (w 0x2764023826900c1 0x28b42568045028e 0x74439586850fc2 0x269c18b85b10b26))) (q (q (w 0x201c40d8815043e 0xc1a181910002 0x1c0014005800a 0x111c40c4007800a) (w 0x12b42a3801f0666 0x2b243e084250a86 0x2c3434281588013 0x16c42c987e10f0a)) (q (w 0x206c10f83910aa6 0x201c40a880f0012 0x1c0c880050002 0x15344fa40058006) (w 0x8d431689f907fe 0x1144078bb9174a 0x16c438c831d023e 0x16b450e85930d9e)))) (q (q (q (w 0x201c0018191130e 0x44058013102a 0x130c0804007800a 0x75c11f86270666) (w 0x6440008819000e 0xa003c0030026 0x1d45444009862e 0x52c4a584e68017)) (q (w 0x11403a89d91846 0x206c00581d10fc2 0x261c2c98685102a 0x40c880051822) (w 0x3c00980070006 0x120c3f040058012 0x206c4078159047e 0x154c3c288151032))) (q (q (w 0x164c34285b1161a 0x3c0048005130e 0xc00981910002 0x187c6314005800e) (w 0x2e3c65f856d0d6a 0xe00280030026 0xc00088df1029 0x44028001187e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h95 h96 h97 h110 h114 h115 h120
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2261233 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3962 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z922,Z1985,(R Z3017 u114 114)⟩,⟨⟨Z287,(R Z4057 u93 93),Z287,Z287⟩,Z1188,Z2170,Z3335⟩,⟨Z504,Z1464,(R (R Z2328 u111 111) u125 125),Z3637⟩,⟨Z694,(R u34 Z1810 34),Z2721,Z3866⟩⟩,⟨⟨⟨Z113,(R Z3983 u91 91),Z113,Z113⟩,(R u82 Z1008 82),(R u120 Z2043 120),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z320,Z4109,Z320,Z320⟩,(R (R Z1283 u91 91) u93 93),Z2211,Z3452⟩,⟨Z542,(R u96 Z1539 96),(R u63 Z2390 63),Z3704⟩,⟨Z739,Z1852,(R u120 Z2782 120),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z176,Z4013,Z176,Z176⟩,Z1076,(R Z2088 u57 57),Z3199⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,(R u82 Z1334 82),Z2242,Z3524⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2460,Z3759⟩,⟨Z792,Z1888,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4034 u91 91) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1126,(R u34 Z2122 34),(R u63 Z3241 63)⟩,⟨(R u65 Z440 65),Z1403,Z2269,Z3574⟩,⟨Z633,Z1777,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R Z2989 u57 57),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z964 u87 87) u91 91),(R (R Z2009 u111 111) u119 119),Z3071⟩,⟨⟨(R Z298 u66 66),(R Z4064 u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u120 Z1224 120),Z2178,Z3343⟩,⟨Z513,(R Z1469 u31 31),Z2333,Z3644⟩,⟨Z705,(R u34 Z1815 34),Z2732,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u120 Z2047 120),(R u63 Z3127 63)⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4114,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3463⟩,⟨Z571,Z1545,(R u63 Z2398 63),Z3719⟩,⟨(R Z748 u31 31),Z1866,Z2789,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4017 u87 87) u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2094,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,Z1349,Z2254,Z3539⟩,⟨Z617,(R u34 Z1720 34),(R (R Z2486 u111 111) u128 128),Z3764⟩,⟨(R u96 Z815 96),Z1898,(R (R u120 Z2911 120) u128 128),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4040 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1139,(R u34 Z2131 34),(R u63 Z3265 63)⟩,⟨(R u65 Z447 65),(R u96 Z1433 96),Z2275,Z3589⟩,⟨Z643,Z1781,Z2647,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z2995,(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3972 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),Z2016,Z3092⟩,⟨⟨Z309,Z4093,Z309,Z309⟩,(R u120 (R u96 Z1228 96) 120),Z2190,Z3412⟩,⟨Z524,Z1500,Z2341,Z3680⟩,⟨(R Z719 u110 110),(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,(R u120 Z2054 120),(R u63 Z3140 63)⟩,⟨⟨Z365,(R Z4121 u57 57),Z365,Z365⟩,(R u82 Z1316 82),Z2228,Z3471⟩,⟨Z593,(R u96 (R u95 Z1634 95) 96),Z2435,Z3735⟩,⟨Z778,Z1874,(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4023 u87 87),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2102,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1361,Z2258,Z3545⟩,⟨Z621,(R u98 Z1736 98),(R u115 Z2525 115),Z3794⟩,⟨(R u96 Z819 96),(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z3929⟩⟩,⟨⟨⟨Z244,(R (R Z4047 u57 57) u91 91),Z244,Z244⟩,Z1148,(R u34 Z2137 34),Z3318⟩,⟨Z459,Z1440,Z2299,Z3595⟩,⟨(R (R Z667 u79 79) u93 93),(R u115 Z1791 115),(R u120 (R u115 Z2680 115) 120),Z3849⟩,⟨(R u82 Z901 82),Z1962,Z3003,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3979 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),Z2039,Z3111⟩,⟨⟨Z316,Z4103,Z316,Z316⟩,(R Z1259 u57 57),Z2196,Z3437⟩,⟨Z530,Z1509,Z2345,Z3686⟩,⟨(R Z723 u110 110),(R u98 Z1839 98),Z2762,Z3885⟩⟩,⟨⟨⟨Z158,Z4007,Z158,Z158⟩,Z1044,Z2059,Z3195⟩,⟨⟨Z383,Z4125,Z383,Z383⟩,(R u82 Z1325 82),Z2235,Z3493⟩,⟨Z605,(R u96 (R u95 Z1640 95) 96),Z2453,Z3741⟩,⟨Z784,Z1881,(R u120 Z2897 120),(R Z3915 u57 57)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4029 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R Z2112 u97 97),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1367 u31 31),Z2265,Z3553⟩,⟨Z628,Z1751,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u96 Z823 96),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z276,(R Z4053 u93 93),Z276,Z276⟩,(R Z1154 u31 31),(R u98 Z2157 98),Z3325⟩,⟨Z486,Z1454,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3620⟩,⟨Z674,(R u34 Z1800 34),(R u120 Z2691 120),Z3860⟩,⟨(R u82 Z907 82),Z1979,(R Z3012 u114 114),(R Z3958 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z3963 u79 79) u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,Z1997,(R u63 Z3024 63)⟩,⟨⟨Z288,(R Z4060 u93 93),Z288,Z288⟩,(R (R Z1208 u32 32) u56 56),Z2172,Z3337⟩,⟨(R Z509 u66 66),Z1465,Z2330,Z3639⟩,⟨Z695,(R u34 Z1811 34),Z2722,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3984 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),Z2044,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z322,(R Z4111 u57 57),Z322,Z322⟩,(R (R Z1287 u91 91) u93 93),(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨Z547,(R u96 Z1540 96),(R u63 Z2392 63),Z3706⟩,⟨Z742,Z1854,(R u120 Z2783 120),Z3898⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,(R u18 Z1083 18),(R Z2089 u57 57),Z3200⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,Z1337,Z2250,Z3527⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3760⟩,⟨Z795,Z1892,(R u120 (R Z2908 u119 119) 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4036 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R u34 Z2125 34),(R u63 Z3242 63)⟩,⟨(R u65 Z441 65),Z1404,Z2270,Z3575⟩,⟨Z634,(R u115 Z1778 115),(R (R u115 Z2643 115) u119 119),Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R Z2990 u57 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3969 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R (R Z2010 u111 111) u119 119),Z3085⟩,⟨⟨Z300,Z4079,Z300,Z300⟩,(R u96 Z1225 96),Z2179,Z3363⟩,⟨Z518,(R Z1470 u31 31),Z2337,Z3651⟩,⟨Z711,(R u98 Z1826 98),Z2736,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,(R u120 Z2051 120),(R u63 Z3128 63)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4115,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3464⟩,⟨Z588,Z1546,(R u63 Z2399 63),Z3722⟩,⟨(R Z749 u31 31),Z1867,(R u120 Z2793 120),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4018 u87 87) u93 93),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1100,Z2096,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,Z1355,Z2255,Z3540⟩,⟨Z618,(R u34 Z1723 34),(R (R Z2487 u110 110) u128 128),Z3765⟩,⟨Z816,(R Z1900 u97 97),Z2946,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4041 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,(R u34 Z2132 34),(R u63 Z3267 63)⟩,⟨(R u65 Z449 65),(R u96 Z1437 96),Z2276,Z3591⟩,⟨Z651,(R u115 Z1782 115),(R (R Z2670 u51 51) u56 56),Z3842⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z2997,(R Z3945 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3973 u79 79),Z88,Z88⟩,(R u18 Z985 18),Z2020,Z3093⟩,⟨⟨Z310,(R Z4097 u57 57),Z310,Z310⟩,Z1235,Z2191,Z3428⟩,⟨Z525,Z1506,Z2342,Z3682⟩,⟨(R Z720 u110 110),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,Z2055,Z3177⟩,⟨⟨Z373,Z4122,Z373,Z373⟩,(R u82 Z1319 82),Z2229,Z3488⟩,⟨Z594,(R u96 (R u95 Z1635 95) 96),Z2446,Z3737⟩,⟨Z779,Z1875,(R u63 Z2820 63),Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4024 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2103,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1363 u31 31),Z2259,Z3546⟩,⟨Z622,(R u98 Z1739 98),(R (R Z2539 u97 97) u114 114),Z3799⟩,⟨(R u96 Z820 96),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z3930⟩⟩,⟨⟨⟨Z247,(R Z4048 u91 91),Z247,Z247⟩,(R Z1150 u31 31),(R u98 Z2145 98),Z3319⟩,⟨Z471,(R Z1444 u91 91),Z2300,Z3596⟩,⟨(R (R Z668 u79 79) u93 93),(R u115 Z1792 115),(R u115 Z2681 115),Z3854⟩,⟨(R u82 Z902 82),Z1964,Z3004,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3980 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u120 Z2040 120),Z3113⟩,⟨⟨Z317,Z4104,Z317,Z317⟩,(R Z1260 u57 57),Z2198,Z3439⟩,⟨Z531,Z1510,Z2354,Z3688⟩,⟨Z726,(R u98 Z1840 98),(R Z2776 u56 56),Z3886⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,Z1059,Z2064,Z3196⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,(R u82 Z1328 82),Z2236,Z3495⟩,⟨Z606,(R u96 Z1649 96),Z2456,Z3745⟩,⟨Z786,Z1882,(R u120 Z2898 120),Z3916⟩⟩,⟨⟨⟨Z218,(R (R Z4031 u57 57) u87 87),Z218,Z218⟩,(R u82 Z1119 82),(R Z2115 u97 97),(R u63 Z3237 63)⟩,⟨⟨(R u1 Z424 1),(R Z4165 u57 57),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,Z2266,Z3560⟩,⟨Z630,Z1764,(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨(R Z825 u79 79),(R u34 Z1918 34),Z2965,(R Z3937 u57 57)⟩⟩,⟨⟨⟨Z277,(R Z4054 u93 93),Z277,Z277⟩,(R Z1155 u31 31),(R u98 Z2158 98),Z3327⟩,⟨Z489,Z1455,(R (R Z2324 u110 110) u111 111),Z3632⟩,⟨Z675,(R u34 Z1801 34),(R u120 Z2692 120),Z3861⟩,⟨(R u82 Z910 82),Z1982,(R Z3013 u114 114),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3964 u79 79) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u51 51),(R (R Z2005 u111 111) u119 119),(R u63 Z3025 63)⟩,⟨⟨Z293,(R (R Z4062 u57 57) u93 93),Z293,Z293⟩,(R u96 Z1222 96),Z2173,Z3339⟩,⟨(R Z510 u66 66),Z1466,Z2331,Z3641⟩,⟨Z700,(R u34 Z1812 34),Z2724,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3985 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1010 82),(R u120 Z2045 120),(R Z3123 u128 128)⟩,⟨⟨Z330,Z4112,Z330,Z330⟩,Z1288,(R Z2218 u111 111),Z3460⟩,⟨(R (R Z559 u79 79) u91 91),(R u96 Z1541 96),(R u63 Z2394 63),Z3716⟩,⟨(R Z745 u31 31),Z1860,Z2787,Z3899⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,(R u18 Z1087 18),Z2091,Z3201⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,Z1343,Z2252,Z3536⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3762⟩,⟨(R Z798 u32 32),Z1893,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4038 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1133,(R u34 Z2126 34),(R u63 Z3244 63)⟩,⟨(R u65 Z443 65),Z1414,Z2271,Z3578⟩,⟨Z637,Z1779,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z2992,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3970 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),Z2011,Z3087⟩,⟨⟨Z305,Z4081,Z305,Z305⟩,(R u120 (R u96 Z1226 96) 120),Z2180,Z3384⟩,⟨Z519,(R Z1471 u31 31),Z2338,Z3665⟩,⟨Z714,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3995,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z2052,(R u63 Z3138 63)⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,(R u18 Z1299 18),Z2223,Z3465⟩,⟨Z590,(R Z1551 u93 93),(R u63 Z2401 63),Z3724⟩,⟨(R Z750 u31 31),Z1868,(R u120 Z2794 120),Z3906⟩⟩,⟨⟨⟨Z194,(R Z4020 u87 87),Z194,Z194⟩,(R u82 Z1103 82),Z2097,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z406,Z4143,Z406,Z406⟩,Z1356,Z2256,Z3542⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),Z2488,Z3773⟩,⟨(R u96 Z817 96),(R Z1901 u97 97),Z2947,Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4042 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1142,(R u34 Z2134 34),(R u63 Z3270 63)⟩,⟨(R u65 Z450 65),(R u96 Z1438 96),Z2281,Z3593⟩,⟨Z653,(R u115 Z1789 115),(R u120 (R u115 Z2678 115) 120),Z3847⟩,⟨(R u18 Z891 18),Z1959,Z2998,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3976 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z986 18),Z2026,Z3094⟩,⟨⟨Z314,Z4099,Z314,Z314⟩,Z1236,Z2193,Z3432⟩,⟨Z528,Z1507,Z2343,Z3683⟩,⟨(R Z721 u110 110),(R u98 Z1837 98),Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u120 Z2056 120),Z3183⟩,⟨⟨Z377,Z4123,Z377,Z377⟩,(R u82 Z1322 82),Z2230,Z3489⟩,⟨Z599,(R u96 (R u95 Z1637 95) 96),Z2448,Z3738⟩,⟨Z781,Z1877,(R u63 Z2821 63),Z3910⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4025 u87 87),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2106,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z417 1),(R Z4159 u57 57),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1364 u31 31),Z2261,Z3547⟩,⟨Z624,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z821,(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z3931⟩⟩,⟨⟨⟨Z249,(R Z4049 u91 91),Z249,Z249⟩,(R Z1151 u31 31),(R u98 Z2151 98),Z3321⟩,⟨Z472,Z1452,Z2302,Z3602⟩,⟨(R (R Z670 u79 79) u93 93),(R Z1794 u97 97),(R u115 Z2682 115),Z3858⟩,⟨(R u82 Z903 82),Z1965,Z3007,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3981 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z2041,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z318,Z4105,Z318,Z318⟩,Z1271,Z2200,Z3445⟩,⟨Z532,(R Z1526 u32 32),(R u63 Z2385 63),Z3697⟩,⟨Z729,(R u98 Z1841 98),(R Z2779 u56 56),Z3895⟩⟩,⟨⟨⟨Z172,(R Z4011 u57 57),Z172,Z172⟩,(R (R Z1070 u87 87) u93 93),Z2065,Z3197⟩,⟨⟨Z395,(R Z4130 u57 57),Z395,Z395⟩,(R u82 Z1329 82),Z2240,Z3496⟩,⟨Z607,(R (R u96 Z1658 96) u128 128),Z2458,Z3756⟩,⟨Z788,Z1886,(R u120 Z2904 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4032 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z2117,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z434 65),(R Z4166 u57 57),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1398,Z2267,Z3561⟩,⟨Z631,(R Z1769 u51 51),(R u115 Z2623 115),Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z2977,Z3938⟩⟩,⟨⟨⟨Z281,(R Z4055 u93 93),Z281,Z281⟩,Z1182,(R u98 Z2163 98),Z3328⟩,⟨Z497,Z1456,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3633⟩,⟨Z678,(R u34 Z1802 34),Z2700,Z3863⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1983,(R Z3015 u114 114),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3965 u79 79) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z953 115),(R (R Z2008 u111 111) u119 119),(R u63 Z3037 63)⟩,⟨⟨(R Z296 u66 66),(R Z4063 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u120 (R u96 Z1223 96) 120),Z2174,Z3341⟩,⟨Z512,(R Z1468 u31 31),Z2332,Z3642⟩,⟨Z703,(R u34 Z1813 34),Z2726,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3986 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1011 82),Z2046,(R u63 Z3126 63)⟩,⟨⟨Z333,Z4113,Z333,Z333⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 Z1542 96),(R u63 Z2396 63),Z3718⟩,⟨(R Z747 u31 31),Z1862,Z2788,(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R u18 Z1089 18),Z2093,Z3221⟩,⟨⟨Z403,(R Z4138 u57 57),Z403,Z403⟩,Z1344,Z2253,Z3538⟩,⟨Z616,(R u34 Z1719 34),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3763⟩,⟨Z814,Z1894,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4039 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1136,(R u34 Z2128 34),(R u63 (R Z3247 u31 31) 63)⟩,⟨(R u65 Z446 65),(R u96 Z1432 96),Z2273,Z3579⟩,⟨Z638,(R u115 Z1780 115),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),Z2994,(R Z3943 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3971 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z2013,Z3090⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,(R u120 Z1227 120),Z2186,Z3397⟩,⟨Z522,(R Z1473 u31 31),Z2339,Z3670⟩,⟨Z718,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,(R u120 Z2053 120),(R u63 Z3139 63)⟩,⟨⟨Z362,Z4119,Z362,Z362⟩,(R u18 Z1303 18),Z2224,Z3467⟩,⟨Z592,(R u96 (R u95 Z1633 95) 96),(R u63 Z2402 63),Z3733⟩,⟨Z777,Z1872,(R u120 Z2795 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4022 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),Z2100,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4147 u57 57),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1357,Z2257,Z3543⟩,⟨Z620,(R u98 Z1735 98),(R (R Z2512 u51 51) u57 57),Z3774⟩,⟨Z818,(R Z1903 u97 97),Z2958,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4045 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1145,(R u34 Z2135 34),Z3317⟩,⟨(R u65 Z452 65),(R u96 Z1439 96),Z2297,Z3594⟩,⟨(R (R Z665 u79 79) u93 93),Z1790,(R u120 (R u115 Z2679 115) 120),Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),Z1961,Z3001,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z3978 u57 57) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z997 82),Z2029,Z3096⟩,⟨⟨Z315,Z4101,Z315,Z315⟩,Z1247,Z2195,Z3434⟩,⟨Z529,Z1508,Z2344,Z3684⟩,⟨(R Z722 u110 110),(R u98 Z1838 98),Z2761,Z3884⟩⟩,⟨⟨⟨Z146,Z4000,Z146,Z146⟩,Z1043,(R u120 Z2057 120),Z3194⟩,⟨⟨Z382,Z4124,Z382,Z382⟩,(R u82 Z1323 82),Z2233,Z3491⟩,⟨Z601,(R u96 (R u95 Z1638 95) 96),Z2450,Z3739⟩,⟨Z782,Z1880,(R u63 Z2826 63),Z3913⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4026 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2109,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1366 u31 31),Z2262,Z3550⟩,⟨Z626,Z1746,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R u96 Z822 96),(R u34 Z1916 34),(R Z2962 u123 123),Z3932⟩⟩,⟨⟨⟨Z275,(R Z4051 u93 93),Z275,Z275⟩,(R Z1153 u31 31),(R u98 Z2152 98),Z3323⟩,⟨(R Z484 u2 2),Z1453,Z2320,Z3613⟩,⟨Z671,Z1799,(R u120 Z2690 120),Z3859⟩,⟨(R u82 Z906 82),Z1970,Z3010,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3982 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z2042,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z319,Z4106,Z319,Z319⟩,(R (R Z1282 u91 91) u93 93),Z2205,Z3451⟩,⟨Z534,(R u96 Z1538 96),(R u63 Z2388 63),Z3703⟩,⟨Z735,Z1850,(R u120 Z2781 120),Z3896⟩⟩,⟨⟨⟨Z175,(R Z4012 u57 57),Z175,Z175⟩,(R (R Z1075 u87 87) u93 93),Z2077,Z3198⟩,⟨⟨Z399,Z4131,Z399,Z399⟩,(R u82 Z1332 82),Z2241,Z3500⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2459,Z3758⟩,⟨Z790,Z1887,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4033 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R u34 Z2119 34),(R u63 Z3239 63)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1402,Z2268,Z3572⟩,⟨Z632,(R Z1770 u51 51),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z2978,Z3939⟩⟩,⟨⟨⟨Z282,(R Z4056 u93 93),Z282,Z282⟩,Z1185,(R Z2166 u110 110),Z3333⟩,⟨Z498,Z1457,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3635⟩,⟨Z687,(R u34 Z1803 34),Z2710,Z3864⟩,⟨Z917,Z1984,(R Z3016 u114 114),(R Z3961 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
