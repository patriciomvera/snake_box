import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1240926 : Store4 := (node (node (node (node (node (lf 90119) (lf 68723570860061) (lf 139103053766813) (lf 139104597409980)) (node (lf 33537051025429) (lf 1468229558448218118) (lf 13208364209916567142438) (lf 3359035)) (node (lf 58827831861259) (lf 1974481) (lf 13429788193594314162220) (lf 3441003)) (node (lf 31339772796951) (lf 66526426882073) (lf 66528306159669) (lf 1966192))) (node (node (lf 1450145) (lf 139101174472877) (lf 778331) (lf 8658067569)) (node (lf 6509830173) (lf 13490512009) (lf 13282160193960348811304) (lf 3293509)) (node (lf 15906349229) (lf 133605092925651) (lf 7584211047) (lf 3359091)) (node (lf 9076653869361651925142) (lf 136903762026649) (lf 136905641074869) (lf 126458199326806))) (node (node (lf 1237015) (lf 105565935583414) (lf 106390194929471083827036192) (lf 3482023)) (node (lf 123708011454617) (lf 1679437) (lf 1925227) (lf 3490135)) (node (lf 63225878470707) (lf 14832804051) (lf 111225898279995991730552880) (lf 3219847)) (node (lf 106115288719529) (lf 12765570287955625000986) (lf 2039929) (lf 106115288719529))) (node (node (lf 7969714099905612644488) (lf 869299194305118368) (lf 133606435250403) (lf 3326245)) (node (lf 3288670247) (lf 1712331) (lf 129207851638955) (lf 3539297)) (node (lf 7852171315) (lf 119311441748167) (lf 135806129692899) (lf 105563317338136)) (node (lf 11584834533905444192282) (lf 53332555816989) (lf 1121531563521802424) (lf 11584834533905444192282)))) (node (node (node (lf 4765048839) (lf 68723570745373) (lf 123709890863261) (lf 1056879)) (node (lf 8117414157133615939732) (lf 15503909063) (lf 1108013067185963206) (lf 3522875)) (node (lf 15704883371) (lf 132506252353737) (lf 139104127639757) (lf 3309933)) (node (lf 11437260579666835947542) (lf 66526963769369) (lf 68727597867061) (lf 117659958689846))) (node (node (lf 1466517) (lf 7084401006900703232156) (lf 1843423) (lf 8658034785)) (node (lf 35736342732825) (lf 15638012041) (lf 132506789404873) (lf 3342663)) (node (lf 62126769446953) (lf 16309199059) (lf 62129856946281) (lf 3539315)) (node (lf 1515577) (lf 136903761928345) (lf 1135041812513849524) (lf 138553095848026))) (node (node (lf 47832447000599) (lf 96718788228421268288241712) (lf 123710025113761) (lf 3522841)) (node (lf 1482921) (lf 7315529805) (lf 59930565173323) (lf 3440987)) (node (lf 133602945179827) (lf 16443482325) (lf 132506990739664) (lf 3441021)) (node (lf 106115288703129) (lf 121510733373595) (lf 13872528070710125199416) (lf 106115288703129))) (node (node (lf 1269787) (lf 630857) (lf 1892455) (lf 3211569)) (node (lf 7046832169) (lf 1712209) (lf 129207784521898) (lf 3309923)) (node (lf 12416622771) (lf 8191327264458147414166) (lf 134706483585203) (lf 119857237147676)) (node (lf 103916399583387) (lf 68725987057741) (lf 68727329366109) (lf 103916399583387)))) (node (node (node (lf 5033385995) (lf 139101174472891) (lf 8265136760400524181660) (lf 909375)) (node (lf 1288063580436119574) (lf 5973286983) (lf 1908841) (lf 3440961)) (node (lf 4094042157) (lf 50033618231379) (lf 139104396091565) (lf 3285391)) (node (lf 135802102669491) (lf 123709622509769) (lf 139104933028083) (lf 133053121708086))) (node (node (lf 1728663) (lf 4362592311) (lf 1843297) (lf 8657838145)) (node (lf 10805813401) (lf 58829979607051) (lf 136905372803273) (lf 3342667)) (node (lf 132504104607917) (lf 16309248211) (lf 62129856716849) (lf 3252619)) (node (lf 66524279136297) (lf 9150593986187843141784) (lf 16712130775) (lf 136355548954736))) (node (node (lf 12282175639) (lf 106115691421873) (lf 1013431976714764448) (lf 3440927)) (node (lf 56628540153895) (lf 15906480331) (lf 61030076604459) (lf 3244381)) (node (lf 12550856883) (lf 48934106587207) (lf 1990771) (lf 3383707)) (node (lf 136902151184553) (lf 999920078253867162) (lf 136905775554777) (lf 136902151184553))) (node (node (lf 3959644171) (lf 1679561) (lf 61029942616103) (lf 3309875)) (node (lf 11342766217) (lf 15101206733) (lf 62129722712109) (lf 3457383)) (node (lf 16443187381) (lf 1777753) (lf 1108019665061036210) (lf 1490998)) (node (lf 855787295844221082) (lf 123709890978005) (lf 14020102025498824769596) (lf 855787295844221082)))) (node (node (node (lf 1450125) (lf 139100906021021) (lf 6510338139) (lf 2023615)) (node (lf 1288081174635429910) (lf 7047159881) (lf 66527500755017) (lf 3178821)) (node (lf 12684992683) (lf 1522266157846528083) (lf 1080994218401956012) (lf 3441009)) (node (lf 105015642841239) (lf 119311441666201) (lf 139104664576181) (lf 136351925076026))) (node (node (lf 945853788618670228) (lf 516151) (lf 53332287299617) (lf 3293443)) (node (lf 15100813469) (lf 15772262603) (lf 1117024664621465768) (lf 3359063)) (node (lf 16174686377) (lf 7852433491) (lf 62129454063665) (lf 3449251)) (node (lf 66524816023577) (lf 51133398278171) (lf 16577880247) (lf 66524816023577))) (node (node (lf 31338296188951) (lf 106115691323553) (lf 63229100089443) (lf 3178789)) (node (lf 127005875314855) (lf 15906611405) (lf 13355938164155175485482) (lf 3440993)) (node (lf 1482805) (lf 12617996333166656897094) (lf 1666395641519816786) (lf 3506559)) (node (lf 33539064487963) (lf 1810525) (lf 136905641107641) (lf 33539064487963))) (node (node (lf 14698127515) (lf 1630279) (lf 56631493189671) (lf 3424567)) (node (lf 15637815465) (lf 16174948553) (lf 68727060930637) (lf 3309929)) (node (lf 9002857885867424759956) (lf 66526963769431) (lf 1108019114164240562) (lf 1785946)) (node (lf 1548349) (lf 139103053766869) (lf 139104664527037) (lf 1548349))))) (node (node (node (node (lf 17314168838) (lf 68723839311917) (lf 139103322218709) (lf 139104597278908)) (node (lf 85837127663781805736280084) (lf 14430052551) (lf 13208364209366475784230) (lf 3391803)) (node (lf 1342104577746755594) (lf 132506252353741) (lf 139104396091627) (lf 3457387)) (node (lf 34638441930791) (lf 66526963769429) (lf 68727329415253) (lf 1982578))) (node (node (lf 1712289) (lf 139101174472861) (lf 778327) (lf 8658067553)) (node (lf 4362346521) (lf 14564335817) (lf 13282196222757367775272) (lf 3342661)) (node (lf 15906218125) (lf 14430150867) (lf 7449960551) (lf 3391859)) (node (lf 9076626847213796245654) (lf 136904298930377) (lf 139104664330421) (lf 133055269191766))) (node (node (lf 1677910023) (lf 1581121) (lf 106390194929469984315408416) (lf 3514795)) (node (lf 15101075617) (lf 5436448843) (lf 61030211084387) (lf 3539287)) (node (lf 1378133375436881971) (lf 16443416787) (lf 111225898279994892218925104) (lf 3375485)) (node (lf 106115288719513) (lf 12765570287955624935450) (lf 66528306077785) (lf 106115288719513))) (node (node (lf 7969822190145161576596) (lf 869299194305052832) (lf 15705358563) (lf 3309863)) (node (lf 3825541159) (lf 14966988999) (lf 129758144512202) (lf 3162467)) (node (lf 4094107701) (lf 122610110881943) (lf 135806129692883) (lf 136349643374616)) (node (lf 105016045559987) (lf 51133398229021) (lf 1121531562716496056) (lf 105016045559987)))) (node (node (node (lf 11342651529) (lf 106115557187765) (lf 139103322218653) (lf 1056863)) (node (lf 8117414155484147122316) (lf 126458200129735) (lf 1108013067185963174) (lf 3350935)) (node (lf 1417261) (lf 16174948553) (lf 139104127639725) (lf 3342701)) (node (lf 11437260579666835849238) (lf 123709622509781) (lf 13724918087124272185396) (lf 126456051843126))) (node (node (lf 1728661) (lf 9298023808193998979228) (lf 14967070935) (lf 8658034753)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 132506789404841) (lf 3162443)) (node (lf 1369129474381414440) (lf 133605361377491) (lf 62129856946257) (lf 3277173)) (node (lf 31339772813337) (lf 9150593986187843240136) (lf 1135043461982617780) (lf 138553498501216))) (node (node (lf 5838659591) (lf 96718788228421268288241696) (lf 123709890961569) (lf 3522845)) (node (lf 1482925) (lf 7315628109) (lf 59930564976683) (lf 3473755)) (node (lf 12550840499) (lf 16443416725) (lf 132506990739632) (lf 3506557)) (node (lf 136902151184565) (lf 122610245066907) (lf 13872528070710125068344) (lf 136902151184565))) (node (node (lf 3959660571) (lf 696393) (lf 61029942616163) (lf 3326257)) (node (lf 7046897705) (lf 62128917192781) (lf 1941613) (lf 3342691)) (node (lf 12685058227) (lf 9076798002144061571222) (lf 135805995344083) (lf 123155772080156)) (node (lf 105015911276715) (lf 53332555702301) (lf 68727329366077) (lf 105015911276715)))) (node (node (node (lf 5033517067) (lf 103916399665309) (lf 9298154428528259072156) (lf 778303)) (node (lf 10551960982613844508694) (lf 7047028807) (lf 66528037642343) (lf 3506497)) (node (lf 7315267629) (lf 63227757764691) (lf 132507057627309) (lf 3342703)) (node (lf 105015777091751) (lf 136904298930391) (lf 136905641320661) (lf 136351656640566))) (node (node (lf 1466523) (lf 532543) (lf 53332555800657) (lf 3162371)) (node (lf 106113677893785) (lf 1486237360156401674) (lf 136905372803241) (lf 3211601)) (node (lf 16174686381) (lf 1744981) (lf 62129722695761) (lf 3375481)) (node (lf 66524279136281) (lf 9150593986187708924056) (lf 16712130743) (lf 136355683172466))) (node (node (lf 14429659287) (lf 106115691421857) (lf 1013431976714698912) (lf 3473695)) (node (lf 56628540137479) (lf 13758980237) (lf 13355938164705535475786) (lf 3318163)) (node (lf 133603213631667) (lf 48934106587159) (lf 64329148555315) (lf 3408255)) (node (lf 136902151184537) (lf 999920078253801626) (lf 136905775456473) (lf 136902151184537))) (node (node (lf 6107127819) (lf 1745097) (lf 57731273252903) (lf 3326259)) (node (lf 15637749927) (lf 16174948557) (lf 68726792478797) (lf 3506535)) (node (lf 12685058197) (lf 53332287348821) (lf 1108019665060905138) (lf 1523770)) (node (lf 855787295844155546) (lf 123709890977997) (lf 14020102025498287898684) (lf 855787295844155546)))) (node (node (node (lf 1319049) (lf 106115557138589) (lf 6510338135) (lf 1827007)) (node (lf 1318945) (lf 14027399367) (lf 66527500754985) (lf 3195205)) (node (lf 15906218155) (lf 1522279351986061395) (lf 1135037413930401964) (lf 3457393)) (node (lf 105015642742935) (lf 136903762043033) (lf 134706483601589) (lf 138550948364346))) (node (node (lf 10537345173) (lf 12953575611) (lf 106390194929471084095537232) (lf 3326211)) (node (lf 123708011454621) (lf 129207314784459) (lf 1080992019110232232) (lf 3408215)) (node (lf 16174817457) (lf 6241853525) (lf 111225898279995991999184976) (lf 3506553)) (node (lf 66524279021593) (lf 50033349713947) (lf 16577781975) (lf 66524279021593))) (node (node (lf 84628054252200188107210772) (lf 106115557171361) (lf 194620672491619) (lf 3195173)) (node (lf 12215189671) (lf 15906480269) (lf 130307900334283) (lf 3473761)) (node (lf 3825639475) (lf 12617996333166656897046) (lf 1666395641519816754) (lf 3539327)) (node (lf 11584834534455804051498) (lf 53332555817045) (lf 136904835801273) (lf 11584834534455804051498))) (node (node (lf 120409073885339) (lf 56630687899719) (lf 61029808136231) (lf 3473719)) (node (lf 15637881001) (lf 1712329) (lf 68727060930605) (lf 3342697)) (node (lf 1499191) (lf 53332287348761) (lf 2007157) (lf 1835104)) (node (lf 35738222026797) (lf 121510733455517) (lf 139104664395965) (lf 35738222026797))))) (node (node (node (node (lf 2617434119) (lf 68723839311901) (lf 123709890928797) (lf 139104060407996)) (node (lf 6936696433977169445004) (lf 15503794375) (lf 128108608643271) (lf 3473723)) (node (lf 129205167038635) (lf 15101206733) (lf 132507057873101) (lf 3178861)) (node (lf 30239992635415) (lf 66526426865689) (lf 68727329415221) (lf 2031736))) (node (node (lf 936845490254872712) (lf 139100905971869) (lf 15101321435) (lf 8658067521)) (node (lf 6509830169) (lf 15638077641) (lf 13282196226605859799080) (lf 3162439)) (node (lf 1450033) (lf 133605361361107) (lf 1648379043718709350) (lf 3424627)) (node (lf 9076653869361651826838) (lf 123709622395033) (lf 1135043461982863540) (lf 136353804124246))) (node (node (lf 3691192343) (lf 35738222010401) (lf 123710025212113) (lf 3547567)) (node (lf 160532187676712) (lf 7315497035) (lf 61030211084363) (lf 3359067)) (node (lf 1378164161762459699) (lf 14832836821) (lf 132507057856721) (lf 3391869)) (node (lf 136902151184567) (lf 12765570287405265141786) (lf 66527500640313) (lf 136902151184567))) (node (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 16242229475) (lf 3326247)) (node (lf 7046766631) (lf 14966939847) (lf 129758144512170) (lf 3195235)) (node (lf 7852204085) (lf 135804250415303) (lf 134706483716307) (lf 1277980)) (node (lf 105016045559979) (lf 68725718605853) (lf 1121530463204868280) (lf 105016045559979)))) (node (node (node (lf 13490135177) (lf 106115557187757) (lf 139103053717661) (lf 1056831)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1108013067185733798) (lf 3375425)) (node (lf 3288703019) (lf 16175079633) (lf 130307900154029) (lf 3162479)) (node (lf 11437260579116744491030) (lf 136903762043093) (lf 13724936101522781667380) (lf 128655075131446))) (node (node (lf 1269911) (lf 1564735) (lf 1827035) (lf 8657969249)) (node (lf 53330676293661) (lf 1663051) (lf 136904835915977) (lf 3195211)) (node (lf 1369155862660481064) (lf 14698602707) (lf 62129856913489) (lf 3309941)) (node (lf 35737953558553) (lf 8265118743802991411352) (lf 16712130803) (lf 136354877866086))) (node (node (lf 5838921751) (lf 96718788228421268288176160) (lf 123709890896033) (lf 3359007)) (node (lf 12081004712) (lf 14027432139) (lf 61030076801099) (lf 3490139)) (node (lf 133603213615283) (lf 9003002018649834406036) (lf 132506990543024) (lf 3539325)) (node (lf 136901614280857) (lf 999920078253867210) (lf 13872528070709319761976) (lf 136901614280857))) (node (node (lf 6107144219) (lf 696397) (lf 57731273482311) (lf 3162419)) (node (lf 11879653543) (lf 62128917192777) (lf 68727060930667) (lf 3359079)) (node (lf 16443154611) (lf 9076798002144061472918) (lf 133605898215603) (lf 136349911810076)) (node (lf 105015911211163) (lf 68725987057693) (lf 14020102025498824900700) (lf 105015911211163)))) (node (node (node (lf 11611119757) (lf 139100906021045) (lf 9298167940976408625308) (lf 1720445433782452286)) (node (lf 1288081174635479066) (lf 5973352521) (lf 62129454243913) (lf 3522881)) (node (lf 7315365933) (lf 63228026200147) (lf 139104127393965) (lf 3375473)) (node (lf 105015777091735) (lf 123709622509721) (lf 136905641320629) (lf 138550679928886))) (node (node (lf 1728667) (lf 4228341815) (lf 53332555800609) (lf 3187075)) (node (lf 123705863938201) (lf 1486246156249423882) (lf 132506789159081) (lf 3162451)) (node (lf 12953460905) (lf 5973385299) (lf 62129722695729) (lf 3408249)) (node (lf 66524816023605) (lf 1794139) (lf 16577880295) (lf 138554706460786))) (node (node (lf 118209782161559) (lf 106115691389105) (lf 1013431976446263456) (lf 3490079)) (node (lf 1324087979945549830) (lf 14832771277) (lf 13355938164705535475754) (lf 3375457)) (node (lf 16308953267) (lf 48934106488855) (lf 64329148424243) (lf 3441023)) (node (lf 136901614182553) (lf 990912328639266970) (lf 136905775456441) (lf 136901614182553))) (node (node (lf 6107389979) (lf 1745101) (lf 61029808365639) (lf 3359031)) (node (lf 12416589993) (lf 1712333) (lf 68726792478765) (lf 3178857)) (node (lf 16443220149) (lf 66526426882133) (lf 9076897096180008894642) (lf 1572928)) (node (lf 846779546229620890) (lf 139103322218715) (lf 14020088509751603462204) (lf 846779546229620890)))) (node (node (node (lf 1450121) (lf 139101174472885) (lf 794719) (lf 16510599358)) (node (lf 2214830105) (lf 14564270279) (lf 66528037642313) (lf 3227973)) (node (lf 12685025453) (lf 1522279352254496851) (lf 1135039063399170220) (lf 3482023)) (node (lf 7010591510958326464662) (lf 136904298930389) (lf 139104933028053) (lf 136352327729216))) (node (node (lf 14295441557) (lf 12953575607) (lf 106390194929471084095537184) (lf 3350935)) (node (lf 12953329817) (lf 15772377291) (lf 1117020816129196200) (lf 3424599)) (node (lf 1466419) (lf 7852466261) (lf 111225898279995991999184944) (lf 3539321)) (node (lf 106115288719541) (lf 12765570287955625001034) (lf 16577781943) (lf 106115288719541))) (node (node (lf 119307817394327) (lf 106115557105825) (lf 194621209362531) (lf 3260709)) (node (lf 15436415143) (lf 14027415751) (lf 130307900334251) (lf 3490145)) (node (lf 4094074931) (lf 12617996333166656798742) (lf 1666395641519685682) (lf 1245208)) (node (lf 11584834534455804051482) (lf 53332555817037) (lf 1121531563521933528) (lf 11584834534455804051482))) (node (node (lf 14698373275) (lf 56630687883271) (lf 13208364209916567371846) (lf 3506487)) (node (lf 1400875) (lf 16175079633) (lf 13429734148749316948012) (lf 3359083)) (node (lf 34638441930803) (lf 66526426882121) (lf 68727597867123) (lf 1884262)) (node (lf 35738222026781) (lf 139103053766861) (lf 139104127525053) (lf 35738222026781))))) (node (node (node (node (lf 4764917767) (lf 68723570810909) (lf 139103322218701) (lf 1139544861982818492)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 128108608413863) (lf 3506491)) (node (lf 12483657899) (lf 16174948557) (lf 132507057873069) (lf 3244397)) (node (lf 11437260579666835947558) (lf 66526963769417) (lf 68727597867093) (lf 2064508))) (node (node (lf 1237141) (lf 139100905906333) (lf 15101321431) (lf 8658034801)) (node (lf 6510092321) (lf 15638143177) (lf 136905372803303) (lf 3211591)) (node (lf 62126769446957) (lf 14698586323) (lf 1974385) (lf 3506547)) (node (lf 9076653868811560468630) (lf 136904298930329) (lf 1117027414004367540) (lf 123159932829786))) (node (node (lf 5838675991) (lf 35738221944865) (lf 123710025179297) (lf 3383707)) (node (lf 1417385) (lf 6241787981) (lf 61030211084331) (lf 3391835)) (node (lf 102816619602099) (lf 16443449557) (lf 132507057856689) (lf 3416479)) (node (lf 136901614297241) (lf 121510733439179) (lf 13872528070710125199448) (lf 136901614297241))) (node (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 16242262243) (lf 3162411)) (node (lf 3825606697) (lf 122059750981830) (lf 129758144315562) (lf 3228003)) (node (lf 7852236853) (lf 9076798002144061571270) (lf 134706483716275) (lf 102265050841116)) (node (lf 103916399648939) (lf 68725987057749) (lf 2072701) (lf 103916399648939)))) (node (node (node (lf 2885902347) (lf 106115557187741) (lf 139103053652125) (lf 909407)) (node (lf 2214813719) (lf 5436416071) (lf 1108012517094375590) (lf 3408193)) (node (lf 7315234859) (lf 1728595) (lf 139104396091597) (lf 3211631)) (node (lf 105015777091763) (lf 119311441764505) (lf 13724936103172250435636) (lf 131953610063926))) (node (node (lf 1466519) (lf 4362592315) (lf 1827031) (lf 8657969217)) (node (lf 53330676293657) (lf 58829979623499) (lf 136904835915945) (lf 3244363)) (node (lf 12953460909) (lf 16309215443) (lf 62129856913457) (lf 3342709)) (node (lf 66524816023607) (lf 9150562459341049888920) (lf 16712130791) (lf 136355146301546))) (node (node (lf 47832446984199) (lf 96718788228421268019740704) (lf 1013431976714764496) (lf 3408159)) (node (lf 1368103) (lf 14832738507) (lf 61030076801067) (lf 3539291)) (node (lf 16308936883) (lf 1761367) (lf 132506722107568) (lf 3359103)) (node (lf 106115288604825) (lf 8191345281055680184474) (lf 136905775554793) (lf 106115288604825))) (node (node (lf 50031738724379) (lf 178126521466952) (lf 61029942616135) (lf 3277107)) (node (lf 12416524455) (lf 1513271052884082760) (lf 62129722712141) (lf 3424615)) (node (lf 12685090997) (lf 9076798001593970114710) (lf 1108019665061036242) (lf 138548935098396)) (node (lf 855787295844221098) (lf 105181121517887267174711324) (lf 14020102025498824900668) (lf 855787295844221098)))) (node (node (node (lf 1155209) (lf 139100906021037) (lf 1826911) (lf 2023647)) (node (lf 1288081174635479062) (lf 7047094345) (lf 62129454243881) (lf 3547567)) (node (lf 11879686315) (lf 63228026216531) (lf 1135039063399416012) (lf 3408241)) (node (lf 105015642841255) (lf 136903762043081) (lf 139104664576213) (lf 105565599039546))) (node (node (lf 1728691) (lf 516155) (lf 53332555735073) (lf 3260675)) (node (lf 12953329821) (lf 14698520779) (lf 136904835670185) (lf 3277139)) (node (lf 132504104607913) (lf 6241820755) (lf 62129722499121) (lf 3424633)) (node (lf 66524816023593) (lf 51133398278219) (lf 16577880279) (lf 138555109113976))) (node (node (lf 14429905047) (lf 106115691389089) (lf 1859683) (lf 3522847)) (node (lf 1324114368224616454) (lf 15906513101) (lf 13355938164705535279146) (lf 3408225)) (node (lf 16308986035) (lf 47834326425623) (lf 63228563054643) (lf 3473791)) (node (lf 1531963) (lf 999919527894007962) (lf 136905641238745) (lf 1531963))) (node (node (lf 12550643867) (lf 14228750536) (lf 61029808365607) (lf 3408183)) (node (lf 11879653513) (lf 15101206729) (lf 59930564993069) (lf 3211625)) (node (lf 16443154581) (lf 53332287348809) (lf 1099011914909499570) (lf 1753174)) (node (lf 855786745484361882) (lf 123709890977949) (lf 139104664527069) (lf 855786745484361882)))) (node (node (node (lf 1712265) (lf 106115557073053) (lf 6376087639) (lf 8658067577)) (node (lf 4362346525) (lf 15638012103) (lf 66528037642281) (lf 3260741)) (node (lf 15906250925) (lf 120410953392339) (lf 7584211051) (lf 3506545)) (node (lf 9076653869361651925158) (lf 123709622493337) (lf 139104933028021) (lf 119861129461846))) (node (node (lf 117108525703317) (lf 12819325111) (lf 106390194929471084095471648) (lf 3449251)) (node (lf 15100813465) (lf 128657491853515) (lf 1117024664621220008) (lf 3473751)) (node (lf 63225610018867) (lf 14564368595) (lf 111225898279995991998988336) (lf 3187075)) (node (lf 136901614297269) (lf 104575551798932480008470554) (lf 16577650871) (lf 136901614297269))) (node (node (lf 6789122479188201341064) (lf 869299194305118384) (lf 194621209395299) (lf 3309861)) (node (lf 1384489) (lf 14966989003) (lf 130307900137643) (lf 3514795)) (node (lf 3557187605) (lf 12617996332616565440534) (lf 1666395090623021106) (lf 100065759117336)) (node (lf 11584834534455803985946) (lf 68725987057755) (lf 1121531563521933496) (lf 11584834534455803985946))) (node (node (lf 33537319477275) (lf 1468220762355195910) (lf 13208364209916567371814) (lf 3522871)) (node (lf 58827831877675) (lf 1843409) (lf 13429788191944845393964) (lf 3391851)) (node (lf 31339772796967) (lf 48934106505241) (lf 66528306159701) (lf 1917034)) (node (lf 68723839311931) (lf 121510733389981) (lf 139104597410012) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da3dcc32b06cd 0x14843c047bb8546 0x1d4437647bd8efa 0x1f063a8864c8f7f) (w 0x1f1604987c38d1a 0x1a323e3c05306d5 0x1f0c12647c98ea2 0x1f3601681f08f97)) (q (w 0x93c34ac6450d29 0x93c32186928f9f 0x1a40f847d18caa 0x1f5639c87368fa7) (w 0x1ce438c47d78d22 0xa8c1d947198e6e 0x1f6e23084888fb3 0xdba3eec32f06dd))) (q (q (w 0xe6413b47df80a6 0x1f8611887708733 0x1f8e04b87c10e65 0x1cdc3f2c7390db1) (w 0x172c3f4c4410fcf 0x29c20e84408fd7 0x1fbe24985c68fdb 0x18523f8c7c10da9)) (q (w 0x172a3f9c6470e9e 0x1b523fac63f0e6e 0x1d443a747f78ea2 0x18543fdc6d50ff3) (w 0x1ffe3df87328ffb 0x148424987ef08fa 0x200e3a886809003 0x3bc06e48058daa)))) (q (q (q (w 0x36a403c1a70342 0x1fe4399480982aa 0xf32405c6150ff3 0x3cc25f480d857a) (w 0x2046053843c901f 0x682409c03307a1 0x191432b481582aa 0x1c1a40cc095102f)) (q (w 0x9bc27f869d0e62 0x206e0a981a08e0f 0x7ca40ec56509c5 0x14c4220481f80d2) (w 0x202c3f74821849e 0x20963ac86149047 0x195c30a86450eb5 0x20a613c8358904f))) (q (q (w 0x1dca415c0750129 0x1cfc336482d845e 0x3140a286590cdb 0x20c60d78186905f) (w 0x121e14f84870979 0x14f2419c1710b55 0x9da41ac5cd0e32 0x1f4a41bc29b05e6)) (q (w 0x11404b47d383f2 0x180241cc239014a 0x152241dc1190236 0x724066483d8a06) (w 0x1d143a386d6907f 0x210e32387429083 0x1b72117c22f0499 0x1a4e34988458dbe))))) (q (q (q (q (w 0x19e2423c13704c9 0x210c326463f8c7e 0x1d143a3868e8cf3 0x1b12424c24d0d1f) (w 0x213636a884b8ea2 0x1a0a427c6430d0d 0x214e32788518e8e 0x1d0a427c84f0d99)) (q (w 0x18f435148559096 0x2166330826f10af 0x100c42dc2f704ed 0x21762288455080e) (w 0x216a42fc28905cd 0x1d5430a485b87e6 0x101c201827690c3 0x219608f826290c7))) (q (q (w 0x20fa433c2210c0a 0xadc1e94869839e 0xe3c1cc486b87fa 0x21b617882768733) (w 0x172a437c7510ce9 0x21bc34648718fae 0x21d62df81a090e7 0x1af243bc13d03b9)) (q (w 0x21ee32888798e72 0x1d4435c487d86ba 0x1942440c73310ff 0x1c743ab48838c7e) (w 0x221e1fe8276910b 0x1d12444c87f0da9 0x190c32a488b8e8e 0x223607980cc8c87)))) (q (q (q (w 0x332447c69904dd 0x18f43304891839e 0x1ae41ae463d818a 0x97c08b81ee8cc3) (w 0x16544464893841a 0x93244ac5e10bc6 0xcb41b546938d26 0x22662878548912f)) (q (w 0x6340ee88510ced 0x227623084e49137 0x1aec44fc7470d8d 0x228e07c80cc9143) (w 0x4742f085e302ea 0x229e2118776914b 0x114c17382cf04ed 0x1ddc43e80969153))) (q (q (w 0x22b617888a89157 0x1e7a457c2370ee5 0x1dba3cfc4230842 0x1e1a458c1ff03fa) (w 0x1dd2459c765040a 0x1f4404b48b58466 0x20dc2a742338466 0x20de191836a8fa3)) (q (w 0x3cc2a748b7871e 0xa9425e48b981da 0x1d6245dc54d0a96 0x209c04b48bd8dbe) (w 0x82c0a381ee917f 0x5440d048c1847a 0xa9c2a748c380a2 0x190438d48c58546)))))) (q (q (q (q (q (w 0x1e0428f877e8c83 0x1ddc1bc8784918f 0x1eac1f287a69193 0x12a4155476b8ed6) (w 0x48427347a785f2 0xb5c28e47ab8232 0x1bf63a886fc9197 0x1ce439248cd8e66)) (q (w 0x233e3a887208e4b 0x1dea468c68f0495 0x1bf43a148d3883a 0x210c39048d589a6) (w 0x110e3f384429087 0x18ca46bc88b0e69 0xc32c88d98e7e 0x15fc2e548db818a))) (q (q (w 0x237e1c485ca91bb 0x1c8a470c1f903e1 0x233c39947238e8e 0x16ec3d248e38ab6) (w 0x16c43d048e58f5a 0x1e8a3d0c8e50b5e 0x1e923d1c5ad0b62 0x1e8e3d187b30b6e)) (q (w 0x18ce31a86330005 0x1c5a31ac7f50e91 0x6bc3b147179116 0x6bc3ba4763835a) (w 0xbe413b47a58ee2 0x191632286888feb 0x237a472c57d0be1 0xe2422188df8366)))) (q (q (q (w 0x239e40187428887 0x1042474c57b0bfd 0x23ae30086050692 0x1e22476c5030bfd) (w 0x11923c4c5b30b62 0x221a477c5af0b5a 0x221e1e683f987f2 0x41c03e832d07ad)) (q (w 0x23ce1a385a691e3 0x21ce12588730311 0x100447ac07907a1 0xe64029836891ef) (w 0x156427588e891f3 0x23f62bd860291f7 0x1a14381c71d0e05 0x17fc0ba85a68d0b))) (q (q (w 0x1d1c37f48ff8c0a 0x24060e0825e8dff 0x1e863d084590f45 0x153a3d1c4eb0a91) (w 0xd243024903824a 0x1a6439f86b4920b 0x241e2bd85ca8d6b 0x1a64355c73f0d55)) (q (w 0x216a484c26f0566 0x114422a885b87e2 0xbf4227490b8c2e 0x243e1088602921b) (w 0x2446108859d0c05 0x62a489c1250a7d 0x6cc3ce4915819e 0x245e14284888f3b))))) (q (q (q (q (w 0xdac141838b04ed 0xa0c1b6491986de 0xcac1eb491b8722 0x247e39c86ee923b) (w 0x9da436c2f710d9 0xa0c173492187e6 0x249615b82769247 0x12f2493c02d07a1)) (q (w 0x24a62a4854d01f2 0xe2c495c39104ed 0x24be1d18276925b 0xb3c1e3892d06d1) (w 0x191c39085589263 0x24ce1a082768e43 0x17742f181710b51 0x24de01a83cc926b))) (q (q (w 0x1d1c35d493987a6 0x8040f887969277 0xf4a3cbc61903f2 0xc41b3493d806a) (w 0x23ee47d84d2927f 0x17742f080fb0975 0x182c46a85f29283 0x36c24548d58c1e)) (q (w 0x251617e82e69287 0x191e32387430be5 0x9bc00188d90d31 0x17ec0ba85aa8d33) (w 0xc2618482768bf7 0x236622a82d508a1 0x3124a3c15303ed 0xa8c228485990b2)))) (q (q (q (w 0xd1c2ff494988a6 0x253632281dc9297 0x253e3b881ad0eb9 0x1c7a349c6930879) (w 0x3bc066471f8dbe 0x6840d3816f020a 0x54c2dc81f103ee 0x254e1a4856e92a3)) (q (w 0xb9a4aac32507a2 0x9e44368957857a 0xfd43014959884a 0x177407d85e092b7) (w 0xdbc14e836a92bb 0x1e1a4afc6190c36 0x79430049618c06 0x1fc421e49638c3a))) (q (q (w 0x1a41ec89658126 0xcac215891d079a 0xf5c16783d0923b 0x108c023809292cf) (w 0x25ae3a3864e92d3 0x114a429c8530129 0x25be061896d860a 0x25c630a87f90b95)) (q (w 0x1ff421e49738afa 0x25de44f875292eb 0x188c1ef8615077a 0x16ec23249798832) (w 0xa6c246497b8b6e 0x11842b7497d854a 0x624441809692ff 0x5bc09080cc9107))))))) (q (q (q (q (q (q (w 0x26062f0895d0bfe 0x260e31282050495 0x21c631588710495 0x18524c2c2d90a35) (w 0x1b124c3c7e10c5e 0x171a323c3bd0c8e 0x152a4c4c4910af6 0x13b4269498b826e)) (q (w 0x10a44a2498d8a3e 0x263e253854e928b 0x264603a82370125 0x1b1a4c9c0b304c1) (w 0xf0c4c8896b92d6 0xc4434c499580ea 0x26662d785de932f 0x266e1d2839f04ed))) (q (q (w 0x173409284910a9d 0x24ba4cec1b9049e 0xc0c184492f873a 0x152408f89848613) (w 0x1ac04949858a9e 0xdec43e4237846e 0x187243ec969008e 0x4fc42c499f847e)) (q (w 0x10bc144836e9343 0x26961ef83c29347 0x21361e0884d0879 0x1b342ac86df0e4d) (w 0x26a629785c8934f 0xad431d868b0d61 0x54c3b946b18006 0x26b628484e29357)))) (q (q (q (w 0x14f238fc71f0db9 0x197c06284970252 0x80c13786a10da6 0x17b42f9833d02ce) (w 0x234a4d7c7150e86 0x91c2f949b18862 0xbb429d49b3887e 0x141c25f4495892a)) (q (w 0x26d62cd8593019a 0x4ec066821d0a39 0x186c13082650f56 0x21a43d58864936f) (w 0xfc3b248658c36 0x26c05080671373 0x26f60f887729377 0x3324dfc5030f0d))) (q (q (w 0x25040b489c18a0e 0x185c4e1c5e112ba 0xe84024875c938b 0x27264df8780938f) (w 0x10f24e5c6270c3e 0x18523f2c6bd0fca 0x1d6433e818d08f6 0x13411c86dd0dbe)) (q (w 0xd6c43d8096939b 0x18b431189c890f7 0xe344e285729393 0x164c4bf86170b26) (w 0x4d4132497f8c2e 0x3b406e49b7936e 0x27460508764939f 0x271449789c90ef5))))) (q (q (q (q (w 0x272c3c285930ae6 0x274e052875c9393 0x7e44eac08b0ec9 0x275e2f685ef07ca) (w 0x19f445f847b0319 0x25a443e86550dbe 0x4f420b8075014a 0x24bc3bd82350efa)) (q (w 0xe843ae804904ea 0x15bc2308573138a 0x25fc3bb86170b26 0x185445e86c088f7) (w 0x1de245ec35d10fb 0x1dcc1a283d508f6 0x11840ab8033138a 0x185c2c9856f0ae6))) (q (q (w 0x15e426e81f687ab 0x11ee30d861702ae 0x18541ef89bf0f79 0x1b7c36a8759087a) (w 0x264432686550ea2 0x1dd443289b68cab 0x26c05280a70eba 0x1dec02688c90caa)) (q (w 0x105c21684290ef2 0x219611a87770c36 0x11ee13a847b0ee6 0x2843a386d70879) (w 0x1dc2f687650e8a 0x1dec3b988c907be 0x10b421488650ef2 0x1852432c41709d6)))) (q (q (q (w 0x21943c3497f8ea6 0xcc2b9857b0b2e 0x185c13a842f08f6 0x46c08343d587aa) (w 0x15e4274815708f7 0x9d44e448658c2e 0x273c2a749b78c2e 0x1e0424882e9033e)) (q (w 0x1fbc2e3843b0352 0x1d1c39a86d70b96 0x105c1ef85ed0e8a 0x26fe3be861b0c2e) (w 0x26fc4e2c42d0ef1 0x1dea4dfc7851192 0x10bc4df89c98852 0x15ec2c985970f0e))) (q (q (w 0xf543b881550ae6 0x13ac4328461136e 0x21544d243d58c2e 0x1dec1ef80750bda) (w 0x105c21684290ef2 0x1e143c387731396 0x15ec2c9859702ae 0xab426d856f0af2)) (q (w 0xf5630b84eb07aa 0x19563b988af0ca9 0x1e1c432c2190ec9 0x19824dbc3df07c2) (w 0x198636a89cd0ea2 0x25861ef89b712c1 0x25824dfc3df12e9 0x198421e496187b2)))))) (q (q (q (q (q (w 0x1d1c3a94661809a 0x17b430a89cd8e8a 0x165c3c383df139f 0x1a8c13749d98af6) (w 0x26c031875c8d47 0x10f41ae81a900b2 0x1cd436b86bb0b96 0xf7c2f687450e8e)) (q (w 0xd1c2cb834b0f0e 0x24ec1ae40598af6 0x1642f680410e8a 0x15ec2cb878707be) (w 0x24ee4e8843c80c7 0x1dc24edc3d907f6 0x29432a49dd8472 0x15c1b546558842))) (q (q (w 0x1bc24efc5b7068e 0x11f4442c615110a 0x27863c087bd0926 0x15ca4f1c0550eb9) (w 0x16dc1ea89df02aa 0x25744e0894093bf 0x2796017836a9383 0x164c1c689e78ae6)) (q (w 0x11c40c549e98b6e 0x2c4dd44718b92 0x187411d87731322 0x33423881a90f4a) (w 0x8e44ec87bd0a0e 0x193c33b88df0eba 0x17b43a287470e6a 0x16dc275841907be)))) (q (q (q (w 0x166c2bd877d0ee2 0x165c3c38041068e 0x14ec174844e8017 0x1bb43a889bb8e2a) (w 0x46c274845708fa 0x1e043de851d0926 0x9e4005877b121a 0x165c1a4836706d6)) (q (w 0x16dc13a84eb068e 0x1ffc2e6400b8efa 0x1e043de849308fa 0x1fdc33a46ed8efa) (w 0x2943fbc189087a 0x17ca3ffc239008a 0xf7c3ff49d98d1e 0x9e437685030f0e))) (q (q (w 0x106409e85b706de 0xe3c3ae802f0366 0x115c2b9877106e2 0x1bb62db800b0ade) (w 0x1dd43d280a70fed 0x18723fbc7710472 0x1bb44f249eb8476 0x27a43c2800b0ae6)) (q (w 0x16dc1ea877913be 0x1dec01789188ddb 0x1e1400585730dda 0x9d42db89df13d2) (w 0x1982005c77907aa 0x1df432a80a512c2 0xdc41d0875d0092 0x22fa376c13d0b26))))) (q (q (q (q (w 0x15142ee49df814e 0x1ddc376894113d3 0x1bb63b885930b5a 0x25161ce89451281) (w 0x25143bd81550dd9 0xb9c2d685930ae6 0x17b2376c3d50516 0x1e1c1ef843b1082)) (q (w 0x6224a2c57b0b2e 0x8e40d4871d0cf6 0x14ec02f871b009a 0x1ef42498023003e) (w 0x8e174877d0f02 0x19ee3ba81ff0ee5 0x4f427583010045 0x55c01486550eba))) (q (q (w 0x1ddc3b8802f009a 0x15cc0aa88c90f0a 0x13ac17488c9128a 0xd6c1dc843a8047) (w 0x194c35f86db0132 0x124c29d871b0e3a 0x8e418087810f7a 0xba43be84eb009a)) (q (w 0x232401185b90ee2 0xf5414582e70eee 0x1852011c6ed0f0a 0x6cc2e64653915e) (w 0x8c17f877a8ddb 0x2c3cf828b05ce 0x270a005c77907aa 0x1b7c3604023873a)))) (q (q (q (w 0x18544e685f28d83 0x13411c88bc8e37 0x1d40ff894c917b 0x8f430a87750eb6) (w 0x26e41a6494d845a 0x1d6a4dcc3d907ca 0x21a413249cd8c8a 0x279e2db89e693db)) (q (w 0x239e0ee88e70be5 0x8e44ed87f10125 0x16b43b888c9009a 0x1ddc01985730b72) (w 0x1dec46980a113ce 0xfc41a283490eca 0xf5c1e6806900f2 0x632005c3d50016))) (q (q (w 0x16411a847306ae 0x1dcc2e383bd0ee2 0x19dc3628155005e 0x1d1c3a881570e6a) (w 0xf7c2f687450e86 0x4f42bd82ad09d6 0x1e1c2c987850af2 0x16626d856f0b2e)) (q (w 0x1fbc3b882351015 0x1e043de81550ee6 0x1dec3be890d02ae 0xd1c2bd857900b2) (w 0x1df42c987850692 0x16626d856f0ef2 0xf943a887430bd9 0x22c30a87650e9e)))))))) (q (q (q (q (q (q (q (w 0x4840918771046a 0x14740aa80330ee6 0x13ac48681570f7a 0x164464877b0f0e) (w 0x15e413a87790f3e 0xd241a583470af6 0x136c2b785930b2e 0xd244f288130eee)) (q (w 0xf542b78579068e 0x33202cc00b09b6 0x141c2a7806701ee 0x6a4248875d0136) (w 0x171c46f843d0f02 0x1cd436b87ef0b96 0xba42f687450e8e 0x15ec275894507be))) (q (q (w 0x1e1c1a583470b36 0x1c6429d44738b2e 0x1e043de84930fde 0xba417e86778efa) (w 0x13ac239877b089e 0x1e142dc87710efa 0x16dc3cf87790b5a 0x11ce1a483470af6)) (q (w 0x22cc4c183e513b1 0x1dd445a87a50eca 0x114406080b50136 0x23241c0877b0eba) (w 0x165c1a4878708e6 0x1ddc2dc84eb068e 0x1de42d687850b6e 0x1c6603a89a488e7)))) (q (q (q (w 0x18543a987470d8e 0x26c43488468fe3 0x33402686610fee 0x8d43f887bd0a0e) (w 0x1df40ab814f0ee6 0x1fc61ef813d0ee2 0x1ddc2dc8619055a 0x25162d687850b6e)) (q (w 0x6a43d280bd04c9 0x1ccc29e85cd024a 0x8443b949db8e2a 0x261c30a8775046a) (w 0x55c3b949878ee2 0x1d443a7898693cf 0x1e043de849313b6 0x25143c385030c06))) (q (q (w 0x1df427583b1068a 0x1e142db85b90c32 0x19521d8c77b0b5a 0x55c3f8875d0092) (w 0x16e43b88619055a 0x1de42d687850eee 0x11cc2bb85b70f3e 0x25d23f8c77b09b6)) (q (w 0x25161ec840d13a2 0xa43b9834d046a 0x15dc2dc877102ae 0x1fc43c385030f7a) (w 0x1e7c3bc877b0762 0x16423985770b6e 0xec600584db07aa 0x1d6c33fc6970cfd))))) (q (q (q (q (w 0x6cc3f8c6150312 0x8043b249ef8092 0xf6420285f313e3 0x1d741cf89f3869a) (w 0x55c014877313de 0x18543a787510e86 0x1e142db87770ee2 0x15dc4ee813d0b5a)) (q (w 0x26c44149f58b72 0x1d7422980490366 0x239a441c39f068a 0x10143b2820100de) (w 0x1dcc441834d07b2 0x1ef417e81570052 0x16dc3bb877113ea 0x277409e85ad0f0a))) (q (q (w 0x26ea441c5b90aee 0x1d3c3ae8751073e 0x124c3b8898713de 0x140c30187810f7a) (w 0x2774441878710c6 0x16e43be84eb0762 0x1de42d687850eee 0x15dc09e85b70f3e)) (q (w 0x136c1ea805908e6 0x27cc3b943b18016 0x1d443a181570052 0x1152441c6150e9e) (w 0x239e3de82fd017e 0x1e1c43180bf08a1 0x1d744ee88e71106 0xdc446483810ef6)))) (q (q (q (w 0x1e7c23985770762 0x2c26d83d509d6 0x1e142db87770b72 0x2c15e80590b5a) (w 0x16617482e68017 0x19ea1d8c0a70ee9 0x8040ee4473847a 0x14ec38f843a8cf7)) (q (w 0x239e0d482649107 0x13433087f10136 0x3ec13249878472 0x26ee30c81370a9e) (w 0x27ce39b87390d91 0xd9a4fac1ef0ee5 0xd1c1ea89f78512 0x2c2da84610ade))) (q (q (w 0x26d4404848a93f3 0x20262da8461018e 0x24343bd88c900c5 0x334255848904f2) (w 0x1ddc3cf88090a3a 0x9d4275877913f2 0xd241a3859b07aa 0x165c2c987850af2)) (q (w 0x2c2da84610ade 0x18c019895480c7 0x2c23085b50af2 0x24bc3bd400b87aa) (w 0x18e3c089410c5a 0x1e1c31180230ef5 0x15cc23080630a06 0x1e142d685930ade)))))) (q (q (q (q (q (w 0x2e13a800b1396 0x1dc4011c2390c29 0x1d1c3a9815507ab 0x15e42bd85ed0e8a) (w 0x20263c386210ade 0xcc01480a113a9 0x1d443a185f303f2 0x188430a89750e9e)) (q (w 0x26d41b88940936b 0x26d63de878113ba 0x1bc438e87570045 0x26d43c2849308fa) (w 0x1e0431082e704f2 0x26d63be87710f7a 0x26d2145c28b05cd 0xf7c20c856702aa))) (q (q (w 0x8f43ba49b588ae 0x21d44fcc0a713ab 0x1e124fdc43d00ae 0xdc43f789fb0bb2) (w 0x1df4145805706d6 0xf542b9857b0832 0x1d1c39a87530dae 0x15cc2bd85ed0e8a)) (q (w 0xb442758809136a 0x188416d82d705b2 0x106428287bd0f02 0x9dc284878707be) (w 0x1d4c01143d58016 0x15ec2f687450e8e 0x1dc43c386210ade 0x10f44c383b08047)))) (q (q (q (w 0x177c1b884bb01f2 0x1343f881a91282 0x18543a787510daa 0x1df420c87bd0472) (w 0x27bc4ed875c9013 0x20243c288c90926 0x8e430a874f0ea2 0x1ef43c0842f0eee)) (q (w 0x1df43b8861b0832 0x1e0431080230ace 0x1e1c1ef84190f7a 0x26c4c84023827a) (w 0x1dd402581c104c2 0x7e40ff8013132e 0x17cc0f083c30782 0x195c34486c7092a))) (q (q (w 0x1a5c3a387150e86 0x1d3c3ad87530ea2 0x1ddc45780750c2a 0xf7c20c8621085e) (w 0x54c06687730c36 0x13ac09e80230292 0x1df43c0850d0582 0x14243c385050f7a)) (q (w 0x8e1ea800b04ee 0x28444a83710879 0x83c0e08765033e 0x23040f780cd0b56) (w 0x8e445788b50ee2 0x1d4c36b861b0c2a 0x13742f687450e8e 0x8c2b985790af6))))) (q (q (q (q (w 0x13ac20c83df07aa 0x1ef43c086210a1a 0x9dc28487870a0a 0x55c08340238016) (w 0xf561c989408293 0x18524c3c22d0c39 0x1d5c4c389b58842 0x124c23e86f10e3a)) (q (w 0x115c2b383d50f0a 0x1df43c0814909d2 0xe4c22749db8f7a 0x27f61b8844e93f7) (w 0x115c4fd87851002 0x276c2b985790af6 0x1884173828b04f2 0x20063c3877d0f02))) (q (q (w 0x67a4edc36b0eed 0xb4440049ff81ba 0x141428682d705b2 0x1dec00582770a12) (w 0x54c3b848018046 0x372500c8af0472 0x2002501c19f0192 0x8e011877b0852)) (q (w 0x8c3bc842d0799 0x2c13b82d905a2 0x185c2db828a8047 0x9dc16b82d10046) (w 0x52427440238016 0x8c23085b50af2 0x2c13b82d10a1a 0x8e197828a8017)))) (q (q (q (w 0x27d2400c3710875 0x1dca4fac1f903fe 0xb5c0114a0583e6 0x281e026835a8047) (w 0x1d92504c7510d72 0x7e4034807f0112 0x54c4164a0b8136 0x283e1948276941b)) (q (w 0x1de2508c04d0125 0xb5c2274a138662 0xe4c13b8a1585b2 0xd0c4a04a178642) (w 0x8a50cc277125e 0x2a011c00b05a2 0x10bc011c023141e 0x25464a887709437))) (q (q (w 0x1d9250ec8af0472 0x21e04d80a1010e 0xdc4464857b1281 0x21c3a189750bda) (w 0x287430a874f0ea2 0xf7c01880350056 0x2c275842d0ef2 0x1ef4011861b082e)) (q (w 0xb6450d87810c5a 0x2876284878705b6 0x26c05382630ee9 0x207c4574a1f8c36) (w 0x48450f8975109a 0xf7c28e811f0236 0x18b430d84170bce 0x1b4c396481f8f02))))))) (q (q (q (q (q (q (w 0x594137858d0d42 0x14ec2e385cd05d6 0x18b438a8733092a 0x8444574a218926) (w 0x1d3c30a8a23916a 0x1e1c3018a210ea2 0x25043c288c9103e 0xcfc1a183410ef2)) (q (w 0x287413b8333064a 0x13ac2a8862d1436 0x105c3be800b061e 0x207e3de87810046) (w 0x272250dc49308f9 0x27b240fc023103e 0x2943ba875d0276 0xd6a4f6c09b014e))) (q (q (w 0x7bc32a4a1d90f2 0x1d7426e837b008e 0x270c0b781cd0ae2 0xcfc30d85e11382) (w 0x1ddc19287790686 0x207c28282770642 0x8c214877b0016 0x10402689508cab)) (q (w 0x1dcc3a886b906b6 0x10f403480750daa 0xf7c32a88c9109a 0xc3c214877b13da) (w 0x141c011861b082e 0x140c3c383250ef2 0x141413b83210eee 0x2702011c00b103e)))) (q (q (q (w 0x1e143ba85e10396 0xd0c01189cb0c4a 0x14143c38277067e 0x8e005881f0a06) (w 0x15c232ac32f0015 0x3bc2f1481f806e 0x3324a8c4af0916 0xd0c2ca82770a1a)) (q (w 0x12bc06c848a9383 0xd044c086029387 0x14242c88277067e 0x10f404d80249303) (w 0x17b43a287470dae 0x284c012c41907be 0xb6c24580f101da 0x9dc3c384af05ae))) (q (q (w 0x15ec1a185911382 0x8c230800b09d6 0x2c0118461103e 0x26c02688aa9443) (w 0x12243b8845304f2 0x12bc4e182d905ae 0x11841a189c104ee 0x107c011861d045a)) (q (w 0x207c0058a170eee 0x28843bd802308c2 0x7b408349c38016 0x143427483d3142f) (w 0xc9413b82d105b2 0x2c30e89c30ef2 0x9ba4e1c02308c2 0xddc1b9869d8d3a))))) (q (q (q (q (w 0xa2435787770e62 0xef41e08011056a 0xb0424487510d8a 0x17b413b84af0e86) (w 0x13042bd83431382 0x8c230830f09d6 0x26043c383df0832 0x270440f4a218016)) (q (w 0x2c011846112a2 0x924e1c9c306e2 0xb6c24580f101da 0x270413b84af05ae) (w 0x1184275857b0686 0x2c4c087870046 0x2c0118461103e 0x94510881e804b))) (q (q (w 0x2724005802308c2 0x964e189c51386 0x10f41e08069010d 0x1d1c3a886d70d8a) (w 0x5dc2f687450e86 0xf7c20c857b0b56 0x1184187881f0f0e 0x14ec38b85ec82ef)) (q (w 0x5dc19788c88e2f 0x9dc28482d905b6 0x94011800b09d6 0x123a0bbc00b0652) (w 0x275a407c489101e 0xac3c385710af6 0xb6416d8035006e 0x2c27582770a12)))) (q (q (q (w 0x284a4e0c02308c2 0xd620bbc00b02ee 0x1d143a386bb13fa 0x9dc4e082d905ae) (w 0x1ddc13c800b061e 0x1dec32a83b50f3e 0x8c230880f02ee 0x10a40058329004a)) (q (w 0x2c50981770ef6 0x5de25385dc804b 0x2c0128505141d 0x9dc1a185dc804b) (w 0x1dec28284a7125e 0x1e1c31086230f02 0x944e587851302 0xa2a011c00b0046))) (q (q (w 0x1d72012c2d105ae 0x1dc43d281b30182 0x185c0128a0e8cab 0x8c2db85b50016) (w 0xba4156828a8017 0x1b54364843b077a 0x1ae435e87510e72 0x2c15c84e28047)) (q (w 0x1ae603a81e0804b 0x3723a2c5910bfd 0x267c0d18107018e 0x15c2b9836b0bb2) (w 0xe6c2ee45d982aa 0x2942f6875d0af6 0x9e423e84910a66 0x1bbc21d82e905ce)))))) (q (q (q (q (q (w 0x1d4439c86d50e86 0x25d430a874f0eaa 0x1ef43c0877d07be 0x20ec08349818832) (w 0x26043c3859112c6 0xae427385d913ba 0x270621c88be9303 0x10fc4e1c05313a5)) (q (w 0x1d3c3a886d51382 0x10420c83df0c2a 0x1e1c2c889409383 0xdac02b89dd1382) (w 0x1ef4005898106e2 0x139a4c0c02508ae 0x260413b49c1855a 0x2474022875c9303))) (q (q (w 0xdc41cd877113ba 0x234c1b585d90142 0x1d9421884e7005a 0x259c15d83cd07fe) (w 0x9dc00589810ef2 0x1de421088be8863 0x115411683f30136 0x104436861d13f6)) (q (w 0x10c43bd839306d6 0x1dca218c7bd04ee 0x229413245d98d72 0x1d943ba81d31326) (w 0x29405080a70eba 0x10ec21f83710136 0x18543a787510daa 0x10bc21846b987be)))) (q (q (q (w 0x1dec43187448863 0x2296310862d0f0e 0xae448ec2f50515 0xb54145498184ee) (w 0x1de415d83cd1397 0x27f615c828a93af 0x1dec509c27710da 0x229421889809443)) (q (w 0xf324c0c00b0f02 0x289e15d8a2587e6 0x2504514c57b0bd9 0x22f423e83710a66) (w 0x1bbc3a787510e86 0x8e430a87550e72 0x1cc4cb835a9457 0x9f404b80990872))) (q (q (w 0x1ce432b86bd1456 0x1d6c3aa82ed0d2e 0x13411c86150d72 0xf7c3be87bd0f02) (w 0x177c0e383ac8d7b 0x14cc2f6857b1282 0x274c04b4a2b8922 0x5540d3804100a2)) (q (w 0x1bbc515847f019e 0x1a5c39c87430cae 0x1d3c3ad87550ea2 0x1ef43c086150d72) (w 0x1af43b883df0efa 0x9dc16087770ef6 0x225446183ac80a3 0x54c08281c5033e))))) (q (q (q (q (w 0x1dc402888af116a 0x138c27384570d7a 0xb0421482b90ef6 0x2c3c088a504ee) (w 0x14630d84170eee 0x1420d3c0470eb9 0x2c3c088a50862 0x222421d40519302)) (q (w 0x1444e2443186ba 0x79c08340519302 0x15cc16787ab09ce 0x1e1c2c887450c02) (w 0x14613b800b00a2 0x11f413c82f505cd 0x1d5439c86ef0d7b 0x138c22b82390c2a))) (q (q (w 0x222600582770572 0x15cc02b883310e9 0x225611688af02a6 0xd9c1b780550765) (w 0x1d5c44a86149303 0x9e423e86f10e3a 0x106444487711302 0x179c3c284930c4e)) (q (w 0xae427184570ef6 0x16aa444c00b04ee 0xcc08385730196 0x22243bc896700fa) (w 0x9dc00582b909ce 0x1a8413748898bce 0x1e04444877c8d43 0x1d72444c0510f7a)))) (q (q (q (w 0x28943bc48958372 0x1c743ab8987136a 0x115c13c847d0de2 0xae417884e305ce) (w 0x1e0424986270f7a 0x1fe42e649678efa 0x1fe611c81b3136a 0x15ec512c4570add)) (q (w 0x15e40b685aa9457 0x215c3324a2d8ade 0x222206ac0d504de 0x1e1413b800b12ce) (w 0x38c06a466580a2 0x161c13d827d0306 0x173430a847d08fe 0x1cec3ac86f30fde))) (q (q (w 0xba421d86dd0dbe 0x23241ef82b90516 0x1e1424986270582 0x3563bb841f0efa) (w 0x28823acc1a50ee1 0x1e043de827701aa 0x1442f38a2d08ae 0x9dc33289d70cca)) (q (w 0x1d5c4c3861481ab 0x115c35e86f10e3a 0x9dc00582b909c6 0x189c3de877b0832) (w 0x1e0402887850926 0x79408346658efa 0x139c30e87ab03cb 0x2a412546bd8572))))))))) (q (q (q (q (q (q (q (q (w 0x1af430246f18372 0x9dc005866510c6 0x221a332c0d50f0e 0x19943bc46bd8576) (w 0x9dc06a87870d7a 0x1996089870681ab 0x92a35ec7e70b8d 0x1eac0a447078f4a)) (q (w 0x15ec0d4857304c2 0x1dd439987ef0b9a 0x1d3c04d80a70ea2 0x124c31389b512ea) (w 0x16aa38ec3df0572 0x54c2b988331406 0x1c7445782390ee2 0x1df42f382b909ce))) (q (q (w 0x1c7630d84170f0a 0x15ec2b9883b0291 0x1d3c3a887330fde 0x180242bc4e70c4e) (w 0x24ea443c57303ce 0x10f2444c3d9081e 0x26dc49d49678142 0x1b6444486050432)) (q (w 0x15ec2e387370e72 0x139c42b8653110e 0x105c24986270572 0x1df4464871d0f0e) (w 0x10bc3c287bd0f02 0x9dc02880d51392 0x14606a89c50016 0x3340a485950ae5)))) (q (q (q (w 0x15242a684b3022e 0x35615c82f309ce 0x12920a4c0a512e9 0x129623e848301ca) (w 0x14413b800b01a9 0x194e029875c81ab 0x1c761b8838906d6 0x2c42bc2f31251)) (q (w 0x14606a805104ee 0x281206ac14f0ae5 0x206a443c06900ea 0x111c1304889838e) (w 0x72c2b985e102d6 0x186c09880cd0b2a 0x1b44328772888f 0x1ad4137486580ea))) (q (q (w 0x24ee1c689e48d6b 0x1d743c383df0291 0xdc41a283a10e8a 0x9d43de80631282) (w 0x280e30e822d0b26 0x28863b9899f0ee1 0x1dd2517c0750cc2 0x28bc4d24a31849a)) (q (w 0x10f436a87510d8a 0x4ec3ba4a2f87be 0xd4c1de4a33814e 0x1d4433a86c50312) (w 0x1dc43ba824f0d1a 0x17840d4818f04aa 0xab45198a2f06e2 0x164c2a6828b024a))))) (q (q (q (q (w 0x280c30e822d027a 0xed43cf877d0eee 0x280c18083df0016 0x19d600583b50f3e) (w 0xf0a501c6df0d99 0x1bc15681dd109e 0x1d9406687730f56 0x7e40b581e312ba)) (q (w 0x18041ec8345081a 0x8b409e85930e8a 0x1e1c3118674909f 0x1e7c005861d109e) (w 0x29c21f4675876a 0x18543a787510daa 0x283650689dc945f 0x24a33ac6750ef5))) (q (q (w 0x1d44026806d0c9a 0x26c3ba824f0d1a 0x11543b2812504aa 0x243417e84050a9a) (w 0x19363b8822d0352 0x954186c30d0a99 0x1e1c32686250eea 0x178430e884f031e)) (q (w 0x1e7c33a892f1282 0x2c1da893b0eee 0x1442c9857304ea 0xaf401983d68c9b) (w 0x213e4e686148ceb 0x193449dc6750ef1 0x193602885930ae6 0x54c45749cd885e)))) (q (q (q (w 0x2024052877112ea 0x1d744a08371027a 0x105c2c989410742 0x20261ef87770c36) (w 0x12cc08b814f0199 0x1ae417485490a9a 0x53e2b98a010ae6 0x15242ee82e91001)) (q (w 0x1b54377847d0922 0x1d3c3aa87510e72 0x186c20b814e8d73 0x25d41a886b8829f) (w 0x28041ef89b512f2 0x105c16f854d1466 0x20240a784e7055a 0x15bc22b85730016))) (q (q (w 0x1ddc32680510b26 0x1dca0a7c77d139a 0x1a5c0a986571322 0x10f433086e10ee2) (w 0xe843ae8047014a 0x78232bc13d06e2 0xba403a843f100a 0x41450f854d0ee6)) (q (w 0x139c07e87ab022e 0x221c4d246b9882e 0x93c34687510d8a 0x28cc098811d0eea) (w 0x138416f854d024a 0x5a406686b9055a 0x195c4ae85e10352 0xf7c0a786110f7a)))))) (q (q (q (q (q (w 0x4f42b7877d0016 0x105c02885930ae6 0x27343bb864d0c36 0x1b120a7c64d1392) (w 0xf0c12584e18f92 0x1dd4037882d015a 0x1eac1108773055a 0x1d9406681a9042e)) (q (w 0x5ac3bd895d0bc2 0x100c1a2840d03f2 0x1e1c3a2860107b2 0x164c2b9800b029e) (w 0x53e326841700a2 0x153422280290699 0x1dd4497895d088e 0x9d431186250ef6))) (q (q (w 0x1dd2014c5930ae6 0x257406686310442 0x100c1a2816b0ef6 0xa43c387450c02) (w 0x164c2b9827500c6 0x18e02681888053 0x1934014814f1389 0x208a014c0510016)) (q (w 0x22ec0a7c7810f7a 0x7ac08380c7022e 0x1e1430e84e5045a 0x159c4f288c90efa) (w 0xd1c2bd80290016 0x27843be444780a2 0x195e18089288c9b 0x1e141b382790c9a)))) (q (q (q (w 0x1df235cc61d045a 0x232432b814f829e 0x2c30e822d0d72 0xd1c2bd80290f0a) (w 0x111c2bc845700a2 0x1ae64068778888f 0x1dec3e4c2ff089d 0x1441a48347088e)) (q (w 0x20062108778888f 0x1dec22782dd079a 0x1e7a404c3671362 0xd242238809101a) (w 0x1762223c051068e 0x8b409e80fd03d6 0x1dcc11d87f68bb3 0xdbc03a80410332))) (q (q (w 0x139c15682dd134a 0x20261ef813d0bb2 0x2022383c7070ee9 0x1b7c3a886870d8a) (w 0x1ef436e86d51252 0x1e141ef8975087a 0x29435c861d045a 0xe2c1cc877b0eba)) (q (w 0xdc42b9802904ea 0x1441a285ff0f0e 0x265a35cc00b088e 0xab44bc89a500e6) (w 0x10ec17482eb0516 0x1d443a386d50d8e 0x9ec13e874f0ea6 0x1e043de864d0c2a))))) (q (q (q (q (w 0x1b161ef87770efa 0x8b43c2800b0cae 0x25343b948098c3a 0x8b44f78771133e) (w 0x221e17e89289047 0x1d74411894d8f7a 0x1de4404877b073e 0x4f42b78457101a)) (q (w 0x1ddc30e83710ae6 0xd142ff87870d72 0xa43c284470016 0x30445a46b980a2) (w 0xd3601f834c9363 0xf0c0368765080a 0x176427382ad1372 0x1a5c3a386890d8e))) (q (q (w 0x18543ae875b0ea6 0x8b42b9813d1046 0x1e14028894d0c3a 0x2c01484470d72) (w 0x1dec46488088d13 0x15bc22b80290d12 0x1ef2344c777088e 0x10ec30a82e91252)) (q (w 0x1d443a386d50ea6 0x1b40ee86810d06 0x1dec3b287731192 0x100c20681f903c6) (w 0x1e1c2ff860107b2 0xa4028800b0d12 0x8b42238573027a 0x111c2b989e50c3a)))) (q (q (q (w 0x111c2b9893b0d72 0x1a0433a88008d03 0x1982223c4470ae6 0x20140ee4675814e) (w 0x7fc0538075087a 0x1dc40a987730d03 0x28341ef813d0cea 0x269450585f08ceb)) (q (w 0x1b643648749087a 0x213c0ee468387be 0x1e043de8a1a8d13 0x6e44f146b98efa) (w 0x2032402c7750f4a 0xfc43bd480987e2 0x1ddc3cf841b101a 0x24ee20185fe909f))) (q (q (w 0x18a43c3877b0b2e 0x17fc3c3494d8c3e 0x27361ec83df138b 0x3324f0c04d0ee1) (w 0x984097813502d6 0x1ccc2e681a904ca 0x1d3c04d87750ea2 0x19d64da89bf0cea)) (q (w 0x19d43c389450bfd 0x1df43c087bd0926 0x232432b8675929a 0x10a43bc8a010ef6) (w 0x186c20b8573085a 0xa43c2894d088e 0x25163bb800b00a2 0x152c4f1c1310199))))))) (q (q (q (q (q (q (w 0x6404649e59316 0x2840fc876504c6 0x1d2421e85f10136 0x22d439b87390db2) (w 0x1df43c0814f0fde 0x67c3d2401987be 0x45c066898b01da 0x171c0d484910a96)) (q (w 0x159c36f873b0b96 0x10ec27384e30dba 0x6449482e905be 0x2324216877907be) (w 0xd243c384290ef6 0x15ec2cd85970696 0x111c30d8417128a 0x1440148785129a))) (q (q (w 0x31c45d40198016 0x10fa2b3c9ed1466 0x1fee1ef89b50ff6 0x2534223842f0031) (w 0x2c02880290f0a 0x18e403980028033 0x26e415686d30786 0x34c3ae84e30dd2)) (q (w 0xdc41c0845708be 0x130445e864d0902 0x1b1c3be87810926 0x1ce437787530e8e) (w 0x8e43de89b50eaa 0xab417f828a8053 0xd443ae89b9077a 0x1463bb83710702)))) (q (q (q (w 0x115409282e90a81 0x1e9432a839f04ca 0x1fe42e6875d0352 0x1ccc363802900a2) (w 0x1d4c3a887470e2a 0x1dc411c89b50e9e 0x1e0424987bd0eee 0x25dc1e040298efa)) (q (w 0xd1422a40518c2a 0xa2223c61708a6 0x16e430c86170aa2 0x2c49d87870b6e) (w 0x221c00c85ad0f0a 0x185c00588090ef2 0x2592014c0190b5a 0x21941ec87650142))) (q (q (w 0x1e1c30085ff081a 0x19d42bb84570d8a 0x186430b8239009a 0x1dec46485b90ee2) (w 0x1ddc2d687850052 0x19d600580190b6e 0x1cec2e6818308fd 0x19d20c1c6110de6)) (q (w 0x642d6800b0cae 0xba43fe843a8ceb 0x203415e83d90516 0x1dc430b87bd0472) (w 0xa43bd88c90b72 0x1de400c85b70b5a 0x16b400586570cea 0x218c2ff40298032))))) (q (q (q (q (w 0x19d618489288caf 0x642db86171425 0x60c36246c78052 0x17fc36e87870dbe) (w 0xba416a84570876 0x273415c828b09c6 0x275c3be87810926 0x1b1c3bd88c910ae)) (q (w 0x185c005802904ee 0x1e142db85b90ee2 0x284a014c0190b5a 0x60e30b88d3109e) (w 0x1b161a383490f91 0x60c01486171426 0x1e1a363c0190b6e 0x165c1a583490d06))) (q (q (w 0xae415e82770ef2 0x15ec3f787370e72 0x27943d246dd855a 0x1cdc2e385cb0922) (w 0xaf43bc86830e72 0x165c1a583490f0e 0x24a416682770b36 0x1dec46486dd0f02)) (q (w 0x158427182ad0d8e 0x1df400580290af6 0x60c2d687850b72 0x1dea014c0190b6e) (w 0x18a44a687810cea 0x16b43c280290c4e 0x250a00cc00b0032 0x41c0aa80c7097e)))) (q (q (q (w 0x15bc2c9802982ae 0x41a0c1c5b50af2 0x79e0f385618232 0x60c2cdc4291219) (w 0x16d42b783470692 0x19d615c82768307 0x227423084e30306 0x171a363c00b0032)) (q (w 0x16d401446dd8922 0x1b7c36687188053 0x7ac2ec87730d0e 0x5543d241eb8832) (w 0x1a0c39c87370b96 0x15bc2bd85791192 0x176620c87850b6a 0x278a341c5b50c39))) (q (q (w 0x12242a685d90956 0x1a0c17282df085e 0xa415e877903d6 0xd2c1a485930f0e) (w 0x15e40b6889d0b2e 0x138c15685b50ade 0x1dec00c800b08c2 0x118427186750d8e)) (q (w 0x1522014c00b0032 0x18843c081eb894e 0xb343028787145a 0x79c0c18277059e) (w 0x1e1a0c1c5b50af2 0x18a431187850b22 0x138c01481830ef6 0x11842da889d0ade)))))) (q (q (q (q (q (w 0x22d200cc00b0032 0x195412540298186 0x229431387848307 0xb7e036876483cf) (w 0x283c00c45d98782 0x1b1e216886a8d0f 0x17ea366c42f10bd 0x16bc0bb45fb8692)) (q (w 0x1b7e2dd89a282ef 0x27ea377c2431169 0x189c3f746f3884e 0x1cde31887ec8e33) (w 0x22da39cc41d1071 0xa143d3474780a6 0x1d4611f88c28e9f 0x237a3a9c4271235))) (q (q (w 0x10844c847558c52 0x1fb62dc899e8f4f 0x20323f7c4191349 0x8c4418480d885a) (w 0x20c6214885c8463 0x1e5a41cc23b1125 0x16bc4a84797840a 0x215e11c8a10909f)) (q (w 0x110a42ec2351135 0x18c434944438c52 0x217e20c89be8d27 0x220a20dc41b0861) (w 0x106442644318c5a 0x213621488a88833 0x1fea435c2711159 0x10743ff47fb883a)))) (q (q (q (w 0x208630488208fff 0x1982441c8a71155 0x10743fb4661883a 0x1fde31289ae883b) (w 0xa31cc6390005 0x18dc001463b8c76 0x18de32c80c48007 0x31232cc65b0189)) (q (w 0x197c062465b8cba 0x197634d826e818b 0x1492137c69f04dd 0x1c4c292465f8e1e) (w 0x149638685248d37 0x185234fc75b0c29 0x1a5c32446158eae 0x192e34b864a8c93))) (q (q (w 0x1a9234bc73f0dc5 0x1cfc33346a58e7e 0x149639f85248ccf 0x1ab2371c7410dc9) (w 0x1d0432c46ad8e82 0x19763a0865c8cb3 0x1a72372c7310dcd 0x1c44001469d8e62)) (q (w 0x196e388865a8007 0x18e2137c71104dd 0x1b4c35046398da6 0x19ae345866a8d43) (w 0x18ea339c68b0ce5 0x3cc243463b8d16 0x1a2e2118856890f 0x2462369c4211329))))) (q (q (q (q (w 0x10ac49846e7884e 0x1c3e311885e8e1b 0x1fea211c4231179 0x184441047118c46) (w 0x1076314841c8e27 0x1a82398c5210fed 0xdd61ac837d06ea 0xdf634382751425)) (q (w 0x17661ec84090bb1 0x6239fc27905cd 0x18943ba4741865e 0xdf23abc78704b2) (w 0x1654066437d8e82 0xdf6214837c8eb7 0x138c00c82b9141d 0xdf61be800b08c2))) (q (q (w 0xdf423186c50add 0x13b432b87868d8b 0x148c249853b09d6 0x1e1432bc37d0efe) (w 0x1e023fbc7811432 0x21440ee47fb85fa 0x80450086889043 0x148c202876500de)) (q (w 0x1a2609e837d0efe 0x47c06384bd0a9d 0x7143b848578a36 0x221e11a877510bf) (w 0x15ba33dc06f0cf5 0x226e1be889388c6 0x9da452c4210fe5 0xbf43fb46c58d8a)))) (q (q (q (w 0x1dfc29186150c82 0x1df413b834306fa 0x94c30e47f785d2 0x18ac3c387750c06) (w 0x166c50c48a98c3e 0x261c3fb88a90f0a 0xcfc1a0844f08a2 0x1b14190879f0686)) (q (w 0xcc2bc46c584ee 0x1b1419289550fef 0x1b161be846304ee 0x2d43ae807512d1) (w 0x195c3c048ab8136 0xdf4231881e8caf 0x1bc3b2489b9136 0x22b61ec84090782))) (q (q (w 0x260a45bc09b1055 0x22ac4b648bd8372 0x214433d87650812 0x148c412897f0c86) (w 0x207e40f856e9187 0xbc422748df88c6 0x28b448cc407121b 0xa5442c491b84ea)) (q (w 0x1b14231891a9263 0x10840a7491b86fa 0x24a24a2c3710ef2 0xbc44a2894d8a1e) (w 0x118c2bc8a2d1402 0x15ec1be86c504ea 0x246e44d891b0f0a 0x148c452c8a50e85)))))))) (q (q (q (q (q (q (w 0x28043bf87790efa 0x25161be84630af2 0x8043ba89eb0ee5 0x1d944a285f1040a) (w 0x1e1c2bd83d90812 0x1b1444d891b0b22 0x134a4a2c6c5121a 0x265c06282b109ea)) (q (w 0x34c23c827b0d42 0xd7418880e30356 0x1241ad87f1031a 0x1b0433f81530ee2) (w 0x209434f87730dfe 0x1e7c3ae88c312fe 0xdc41c983a70eee 0x15e409e8a01128a))) (q (q (w 0xb043be852308c6 0xdf43bf87790d8a 0x226c48d85910f0e 0x10244f885f0831b) (w 0x32c08441ab87b2 0x218c2fd85ab03de 0x277401888068bf7 0x226c0c6822d0ad2)) (q (w 0x7c408c8108900f 0x1a32461c03503ee 0x1e944c184210fe6 0x17ec11d823f0eea) (w 0x246e43187870f0a 0x246c3b988a50355 0x102443187650f0e 0x1dfc3bc82750a46)))) (q (q (q (w 0x1df42b4857b06fa 0x17c43e983c0914b 0x1fcc4bf8743113e 0x176444f897e8fa7) (w 0xc3c3bf87790a46 0x246e34a824c8bb3 0x24343bc84210bb1 0x6341be86c50efa)) (q (w 0x27c3ba45d9900e 0x22942fd87650476 0x15a413a837d0812 0x172c210880a8bf7) (w 0x17ec22987ed0caa 0xbc43be818d0a46 0x17641b888070f0a 0xdf43bf889b0af6))) (q (q (w 0x1e7a2fdc6c50ef2 0x6ac3a187f3065e 0x22da0d5c8630f0e 0x114c21088250c86) (w 0xbc42fd87730356 0x1de4362877d0a46 0x6342bd837d0efe 0xd6a0d5c8071136)) (q (w 0x209436085fb808e 0xe9c3bb879f0eba 0x17641b881ab0726 0x148c0c6830f100e) (w 0x6361be877f0efa 0x1dd40d5c40712dd 0x1e1430f862b0f0e 0x15e2403c6c50bb3))))) (q (q (q (q (w 0x22961be846302ae 0x8dc4b4804113b5 0x17d245bc60d0c16 0x222c0ef83c30996) (w 0x1d72486c851113e 0x236404d80c1116e 0x25162eb8984916f 0x804486864f116e)) (q (w 0xf64204876500de 0x1834305857b0efe 0x1e0418186250eea 0x22de3b987870c42) (w 0xf94100890d0c9d 0x1d743b2807512d2 0x1ddc04d80c10176 0x1dcc45b86f308a6))) (q (q (w 0x1e043ba8303114a 0x16443c386210c4a 0x1b141be877f100e 0x201e306860b0af6) (w 0x230a452c96b0129 0x18e433848b78476 0x57c0228043028a 0x304041875d0da6)) (q (w 0x10e03788d90136 0x10a041c1370199 0x17d408084cb128a 0x19143a1867b03be) (w 0x212c03782010c96 0x102445687650d9e 0x15ec3bf877907b2 0x10e1818787061e)))) (q (q (q (w 0x80448686bb06b5 0x1d9403a804707ca 0x30405d83710eba 0x1bcc229844f0eee) (w 0xc0c45b87730086 0x188431287810eea 0x15a42ec85910f0e 0x182c3068807061e)) (q (w 0x154444d857b031a 0x1de4362837d0efe 0x57e15b83cc8087 0x22041ad418d87e6) (w 0x195402684cb8b96 0xcc40c645698ee2 0x10e3628043031b 0xb5c18181e70f01))) (q (q (w 0x17d615b828a8bb3 0xbf432b464b85e2 0x195e2d6878505d2 0x1e1c2bb868913cd) (w 0x118c20183410692 0x16dc3cf82770efa 0x19ee1be87790086 0x2772344c90f0f0d)) (q (w 0x201e02186c58b72 0x27ba440c3470f91 0xe7c2bb875d027a 0x220432b844f067e) (w 0x19ec40387f30e2a 0x1dc43be852308c6 0x16b43c287770b72 0x10c2db879f04ee)))))) (q (q (q (q (q (w 0x193a32bc37d0efe 0x15dc4b4813d1042 0x26c060833f0eba 0x1bc17e8447089e) (w 0x84411187730eca 0x218c2cb860303f2 0x189c3c387750f02 0x195c306861f0c56)) (q (w 0x1ddc1be84630ef2 0x10c2d687850b6e 0x190c4b4465784ee 0x12409e81890cfa) (w 0xe7c1a3875d0aee 0x111c227809b0caa 0x16dc3bb846305fe 0x1a41be85ad0f0a))) (q (q (w 0xfc419283d10472 0x16e43b8865704ee 0xcc2bb46578086 0x195c16789ca8aef) (w 0x1a2a33dc0430b6e 0x2d433ec76500da 0x114c227809b075e 0x277434f881705e2)) (q (w 0x1dc43be85230cf6 0x9d42d687770b72 0x10c2db879f0cae 0x19ee1be877f0ef2) (w 0x189c3c3894d0f01 0x16b43c285d90c3e 0x19ea403c6570086 0x16dc32b88070c96)))) (q (q (q (w 0xd044a940438086 0x15c41a185788c97 0x1e1c30f87848caf 0x10a33dc5970b26) (w 0x190c04a40438852 0x20860368825100f 0x121444dc2bf05cd 0x20844638985115b)) (q (w 0x1de417f84550136 0x22de4fb87769043 0x16d42b98a011041 0x20844fb879e9043) (w 0xd041a4864b0eca 0xd141f88403080a 0x47c28d48218b6a 0x22b4461c5490a9e))) (q (q (w 0x208c46382fd115b 0x208e1da85b50bce 0x6e412587c31155 0x26c12987750452) (w 0x1dcc28c82fd08a6 0x7e40f1812102d6 0x208c3c3893b0c06 0x24bc3bb875d0f0a)) (q (w 0x20843e4838b073e 0x1874116837d04ee 0x10c2da8573027a 0x2634381861483c7) (w 0x94e3bf8781118e 0x78c381c8130ef1 0xdf413b88210ae6 0x208444080430b6a))))) (q (q (q (q (w 0x78e1be804304ee 0x16d40f188810add 0xdf402182771042 0x180c090851883c7) (w 0x1f22411c93b0f87 0x9dc41081e3067e 0x229a0f1c37d0086 0xc843cf482193ee)) (q (w 0xe2c4534881864a 0x78c44088211157 0x78e13b80430b6a 0x25c410c04b0c75) (w 0xf0a487c6a31103 0xf9403785f310aa 0x164c0bb493b8402 0x253617f8452928b))) (q (q (w 0x78a4a8c30f1449 0x16d44c341e38852 0x231c41249538086 0x129c2428a2c92ab) (w 0xf0418789550a92 0x2543278643113e 0x1024173876500da 0x26c1ec82d9059e)) (q (w 0x9d42da88d9089e 0x93246cc2f10bce 0x254c46c495593b2 0x10a41be81e30086) (w 0x2596214895291b3 0x102418280b908a5 0x25be0fc85f292db 0x25fc0d4888b04c2)))) (q (w 0x54c3b880490fe2 0x19e404a4977827a 0x1dd4100809f0be6 0x1dc43f6823d0ee6) (w 0x26461f2806d0846 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910736390),(5,133606569500872),(12,133606435078344),(17,3824890898215986946061063838420919201093582930),(18,1094503917235577032),(20,15100813375),(33,133606099656904),(40,316945898985499019732876509210),(44,122059348295761),(49,11437373172956122243122),(65,1085473625149415596),(67,8117261028148074258465),(98,222104838832168),(106,1108019665060905141),(164,316945899096188491924547026969),(167,594280736814521855331665641534),(175,999920078253867213),(187,1121530463808970968),(193,53173683824216294829027033593162465312),(198,1094498419409117389),(211,10201260055),(213,1139534415682707649),(241,1094498418201002112),(242,105016045437099),(243,1094504465245937777),(245,1121528814205984976),(279,96718788228420168709439520),(280,11437526296992653131814),(281,38689094508318756312449046),(283,10551960980964577091606),(297,594281945740359474463745065022),(311,220457719136328),(325,8486502190685374464200),(367,10469728283),(388,132506252378321),(390,132506990682288),(422,73752592536779443454320793),(442,1002834799443270525499671674950),(446,133606435201224),(460,119311441690777),(472,12885696545),(490,616568497505117774933776851144),(508,139103053766856),(524,316941969902793790644325449754),(525,316941969902780279295553617942),(526,475423985674927456773720129558),(529,4722861927213006635063),(536,2292184664666116030829683582632016),(545,299616551934913576221182001177),(547,1112512817314529440),(568,511836190030376160358855718306198831161366),(569,860289795691094077),(573,15906324651),(579,136355079839911),(586,911162558709727166457256353865),(594,7302553858654636839461814853500998),(613,2596448045819238029366478682652694),(624,2842945),(658,1751961835148230758),(688,12685099179),(691,74962293209726505483771937),(692,37388229178654006270191383698666610770),(699,1099011914909499547),(717,132506252443864),(748,8966131044651724505217),(762,69521425968615884685156552),(765,12617996333166656897049),(778,1909596618132013118),(793,26105430022),(794,14056995511447220584504),(795,213308745809960),(796,27179171846),(797,27447607302),(798,224853617901608),(799,3449143),(800,3481969),(801,3514655),(802,3547451),(803,2596457946921700691196017059119164),(804,3547417),(805,1108019114164330709),(806,594280736814521845436060844094),(809,14429642776),(810,1013409982522007609),(811,1108019114164265138),(812,216057524879400),(813,220455571390504),(814,216059672625224),(815,1765472634030342246),(816,2596403474235352325530797084131360),(818,37480722275689318188646449),(819,3186987),(821,3350833),(822,3186995),(825,3350835),(826,129206845006024),(827,594280736814521855332605165648),(828,3121439),(829,134706483601537),(830,10552240221737351307296),(831,3547447),(832,174245343018581124694011158515338269122610),(833,133606166741182),(834,2974011),(835,133606435029192),(836,1098999268310999164),(837,1288077325875019802),(839,3121473),(841,1967626492090138453476072975892512),(842,3547457),(843,3187043),(844,378344154972897286),(845,1837530228068270182),(846,218258695880776),(847,1945625415150977086),(848,222656742391880),(849,224306009833544),(850,3187015),(853,3187019),(854,3219787),(856,477423346976374790),(858,186372858675272),(860,13208949747138566045766),(862,13023977843319485825112),(864,3514711),(866,16577880127),(867,139102919434394),(870,127008023118026),(873,3394610777814538125334),(878,13873000952519625441368),(879,127008023134358),(881,3219811),(882,3252579),(883,9076811512392852275350),(886,113643749955250747490099225),(887,532543),(888,792320315233275877971407904793),(889,1121520017039089872),(894,3383659),(895,3416427),(897,999920077649633370),(899,792339660297176248243020333088),(902,68010231800610000217882774),(903,37782990583552575351013408),(904,37782990583552574814142496),(905,58492522465417467091385158907046854688),(907,2596457949340253387774216989540432),(908,13872496542763753201752),(909,316950433047690444194963767356),(910,74357129229057798011887705),(911,3023201),(912,1860050425496748114),(913,3416435),(914,3449203),(920,68457777363930717589418253409021657153),(923,1585320401054597185),(924,157236672782361),(927,122059750981703),(928,133606435119304),(930,1139547611231781084),(931,1108007568553975961),(935,1085494518286459016),(936,1107988325019869337),(937,1108009217821319318),(938,13872496542762679066649),(939,1135012121337405569),(940,9076653869360510844982),(941,1121531013698519208),(945,1116976274834137143),(949,9298167939323382202461),(964,136905774252086),(971,74658253712653060462321693),(974,9150449786876590481433),(975,14631485535),(976,1112455085839638614),(977,132506722107501),(978,105565331071033),(979,1288079525166710806),(981,129206173802669),(988,74357904023839045383282886),(989,119311240405196),(990,16108011631),(991,3383655),(992,3383583),(993,76473561182727483963441356),(994,11843233067773513121814),(995,9076798002144061571225),(996,123709958095064),(997,86745150216600577596850208),(998,855787295844221079),(999,130870942632534542205190176),(1000,1085495067773821104),(1001,2118825354648785424580282154852903780656758846),(1002,3449209),(1003,3088705),(1004,9150593986187708997784),(1005,9076892588182737838278),(1006,9076892581034771136662),(1007,9076798001593970114713),(1008,12214345791),(1009,1697908740726194198),(1010,103670111835338168452448288),(1011,3088737),(1012,113945981302062516168949792),(1013,2596448045819348736853068325781536),(1014,133605562474679),(1015,12765709902292852490266),(1016,316945898985363892500789870614),(1017,1860057022230937662),(1018,132505379938508),(1019,1108019114164240539),(1020,316949224121852813517743644697),(1021,15101206640),(1022,1589841044588707902),(1023,316941969902780262251445501977),(1024,1785951),(1025,3383611),(1026,968379483135352889),(1027,1932095921349459994),(1028,8670983146620136890578),(1029,1697927435645599806),(1030,129207382008018),(1031,74962477695182193261347014),(1032,106390194929471084095537217),(1033,999920078253867187),(1034,9076892563440504594582),(1035,3547423),(1036,1950110319858941978),(1037,74357903879706262973636758),(1038,9039999100585275711690),(1039,135256306770146),(1040,224855966539786),(1041,626471413208890032881827225804),(1042,1927611016641495102),(1043,1292603469182255166),(1044,12618469214426132832338),(1045,10551960998558776647712),(1046,12482781247),(1047,4206100871776381009960),(1048,139103322177696),(1049,1135043461982617785),(1050,2596448044913134050547204306174000),(1051,9076798002144061595798),(1052,869297544769192109),(1053,139104596893867),(1054,1139543212648366288),(1055,869296444452176025),(1056,3121505),(1057,3121523),(1058,3514721),(1059,8892199942722040438944),(1060,115154906977544363202445344),(1061,3383643),(1062,8301989710652933456032),(1063,1121523315976634537),(1064,3416379),(1065,1418685563829223450),(1066,3121499),(1067,5111781311226231937892173995409608),(1068,3099395317540793450536),(1069,123709890978001),(1070,18136064257745605194104854),(1071,136902151184438),(1072,1891582219622531134),(1073,139103322218696),(1074,139100905234459),(1075,9335043399330678808736),(1076,106115288629401),(1077,8302034748848565960864),(1078,15101231313),(1079,3383607),(1080,299616551602750575809202159648),(1081,2596309380213084979248401463115798),(1082,7932955736791659724950),(1083,11585361456711785209882),(1084,3449175),(1085,28413003779759010205663254),(1086,1544805048315002942),(1087,3383639),(1088,123623217016592192866877450),(1089,7895602818801964679190),(1090,1616862642352930878),(1091,1121498016336306235),(1092,616568497467999083162670145686),(1093,3416445),(1094,128105185640615),(1095,213310893555784),(1096,869296444989079705),(1097,9076897096180545929426),(1098,83571004416057),(1099,9076798003793396162710),(1100,1139543212446843085),(1101,8634076145474074149062),(1102,1094504467595583658),(1103,3416411),(1104,2842967),(1105,128105185681580),(1106,1562800751905079322),(1107,1753183),(1108,74357940917327738866507897),(1109,123709622493279),(1110,5111763977949840365784245070332108),(1111,1523775),(1112,1134992872366907451),(1113,138548934615101),(1114,1572927),(1115,9076838537839309897814),(1116,132505111175335),(1117,9150670557827942449320),(1118,792319408538911166997647826969),(1119,4722861930509863485462),(1120,869297544702107818),(1121,9298244509318241714380),(1122,132505715417264),(1123,16108044399),(1124,136353803935833),(1125,1135039063399211180),(1126,3088747),(1127,3383667),(1128,115154906977544363202510880),(1129,1835103),(1130,309517654766519300482801418300),(1131,3121529),(1132,601706869139942366637185548379),(1133,234211372563513350),(1134,113643749955256794804297784),(1135,1108019665061101798),(1136,855786745484230717),(1137,1697920838911410226),(1138,114852675792889122835365948),(1139,869299193499615289),(1140,139104060407925),(1141,76473265962754263198695580),(1142,1139544862318485724),(1143,16712130787),(1144,8191340775256492441771),(1145,1117027414004408500),(1146,999920078253867165),(1147,1139532766213980317),(1148,8191322758109338321049),(1149,61484137663793036068222360889154224202),(1150,139102986403957),(1151,9335169527061367455956),(1152,7121298999747462693033),(1153,132506722107441),(1154,1139545411738575036),(1155,13873054995715153657912),(1156,3320792277422894022666),(1157,1112512817717248160),(1158,567611759564583957972575179453218960138266),(1159,5801001905668999364676320917454858),(1160,9335174018564823195835),(1161,111227706128470859347492944),(1162,11437733460926311882774),(1163,1108013067185963209),(1164,1139534415682797773),(1165,130870942632534542473625632),(1166,8486502190685173137608),(1167,3449191),(1168,1013431426891808968),(1169,999917328736534729),(1170,120410751983816),(1171,999920078253867159),(1172,9150670557827942711496),(1173,1013429227600117964),(1174,123709622509772),(1175,136904298930380),(1176,26901698904263237090770984),(1177,121510196510920),(1178,76171514222288910174322900),(1179,999920078253801627),(1180,122060556427466),(1181,316950432973840415854866948125),(1182,999920078253875402),(1183,9076798002144061472919),(1184,75264709168105197135397064),(1185,9076843046387410452648),(1186,9187573055923462799573),(1187,8965973406568661991578),(1188,1013431976714641568),(1189,1139540462862541013),(1190,123709958095008),(1191,100065759207481),(1192,1108019665059995731),(1193,1094498419408961599),(1194,2596457946921626782606587886698528),(1195,1058467972921295046),(1196,1058469622188769351),(1197,1139544861244612796),(1198,1121531563521802409),(1199,968389382096019606),(1200,1098981119925919835),(1201,76473634987717626749739179),(1202,133605763907647),(1203,106390194929471084095537181),(1204,10551929457416452915225),(1205,2842911),(1206,123709957972125),(1207,14020376746725965922396),(1208,316949224343240765649289986104),(1209,2596457950851484449261100640747576),(1210,316945899096188491924547026976),(1211,1489730102824855767476375164408606880779052135104142360601),(1212,37782990583552574948458558),(1213,16577749207),(1214,1108012515953549478),(1215,1873567821113049150),(1216,41211057896759131286836115244764938423),(1217,96718677547956825762299933),(1218,9298244509318241820880),(1219,16510599231),(1220,13873055053439984148568),(1221,1085497268139204777),(1222,13356005721448725102666),(1223,1121528813870252208),(1224,181854468175274995552176525403411147412822512615538717),(1225,7121298999747529646233),(1227,27506272503542194532073478),(1228,1121530463204991160),(1229,123709622419609),(1230,511837853857498581910317588311912999026713),(1231,135254829916343),(1232,284751599282078759056482598952),(1235,1562812850090295378),(1236,930969599633468180382074994737),(1237,133602945163322),(1238,1139539913509281994),(1240,123705863905343),(1241,517287686348098947684548551475148209266737),(1243,851283140420542555),(1245,9113777054284877471904),(1246,855787295240044602),(1248,129758144053323),(1249,118207634219041),(1250,134156258082940),(1251,9187455946930323382295),(1252,1826912),(1254,1099008057960800347),(1255,316950433269060387975448985662),(1256,10469777441),(1257,10201341985),(1258,12819292224),(1262,1491007),(1263,38689684948265194955980822),(1264,12214525975),(1265,1085473625149415592),(1268,75264709168105747360973009),(1269,135254829965499),(1270,1085471975344447521),(1273,3088731),(1274,7010564482210179063869),(1275,9076838537839309938898),(1276,105015642169377),(1278,71032878404550149388476616),(1279,74357424264358697190703272),(1280,16308920383),(1281,3514715),(1282,855787294703173690),(1283,12617996333166656897079),(1284,15237433991633413226551),(1287,133604824416456),(1290,1067476821644869837),(1291,105014904578203),(1294,15532581896812766052374),(1295,1004406082808586273),(1296,135254828859446),(1297,16980090943),(1299,8670983146620136865997),(1300,14020628948305098670172),(1301,1108019113089736803),(1302,76171477328801312108347602),(1303,316945899096188491924010180670),(1304,96721149695389479635124256),(1305,132503030210593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1240926,get4 s1240926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1240926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26444cac96d0ec9 0x1b34173877704f2 0x8142f9499185e2 0x212c11d87430eea) (w 0x1b449d83c30ee6 0xab44ca893b87ca 0x10c2da861d1322 0x231c46c837103c6)) (q (w 0xdf43bf878109da 0xc3c414496592ca 0x259621489649053 0x1d461d781c30ea1) (w 0x177c09b81310eb5 0x1d44253898f038a 0x22bc45a82390ee2 0x16d4116861d084e))) (q (q (w 0x4ec2a647518086 0xc0c060845305b2 0x24340b081448eb7 0x18e40ff81dd0ce2) (w 0x12c1dd83b70ee6 0x1dc41ae83590fda 0x209421188510d82 0x516158855112fe)) (q (w 0x27c22984090ec9 0x77a204c3030136 0x1dcc03a81ff10a6 0x220c02687710fda) (w 0xb9c13c814509a2 0x17320a2c777055a 0x494248824f0fae 0x1d923ebc54d0a92)))) (q (q (q (w 0xb6449d8453016a 0x3fc41740b589d6 0x1a3440181df03ba 0x1dcc03a81ff049a) (w 0x1e940d781b50fda 0x15343eb8125036e 0x1dd42048145016a 0xebc18185510eb6)) (q (w 0x9d41be877f0f0a 0x8ca05ac1e306e2 0x5163ae8047129e 0x1dcc0ff87cb0f4d) (w 0x1d7402381450fda 0x114c04d82590eea 0xe9c2a78985024a 0xdf43bb80b5094e))) (q (q (w 0x78c18180430bce 0x51609d854e816b 0xb4443582590a99 0xc0c13a86cd0512) (w 0xb4436644098c3a 0x6e418187d70eb7 0x1f0404a47cb8146 0x1dd2417c24b0d1a)) (q (w 0x1e143ae84090f96 0x187405a8393072a 0x1d4402183710b6a 0x9d446c89650606) (w 0x7244f140b583c6 0xc0e1308263039e 0x1232204c30f0ae5 0x2d23a8c491019e))))) (q (q (q (q (w 0x2fc22940b58852 0x9d448c83af060a 0x2d43c381e3080e 0x177c25780cc8f97) (w 0x16442da825b043a 0x2366413809290a7 0x1d7404d804710ca 0x231c2278453074e)) (q (w 0x1d14301850f05ae 0x1ddc4a987cb0b22 0x2d43c3840706fa 0x145408447cb83c6) (w 0x288c203860503de 0xdf411688af1402 0x24660d98970921b 0x20ba182c30503c5))) (q (q (w 0x26c30281f910ca 0x6ac3ba81b908a6 0xe543ae8785121a 0x78c2038305089e) (w 0x1d6c3e580b50f0e 0x1f2c0f183050086 0x1d1416b86f28357 0x1e1c20387cb0356)) (q (w 0x25a205ac1e3016a 0x2ec3ae876500da 0x15220d5c09b0182 0x10a405a43059312) (w 0x231c276871a816b 0x246a379c77f0f02 0x13ac2a686cf024a 0x1f2e25389848e37)))) (q (q (q (w 0x2872417c4ed0f01 0x1812486c6510702 0x8f44f0491b8422 0x153412c861c9277) (w 0x254e05f83ae84b3 0xaca0afc32b02bd 0xf42159c4d50026 0x10940c64965861e)) (q (w 0x209e4138968831b 0x78c05a818d0ef1 0xfcc0af88a6816b 0x78c05a84171002) (w 0x1e044a28784816b 0x100c3c386210c3e 0x189c3fd415f868a 0x208c28b81e6831b))) (q (q (w 0x57c33d837d0f02 0x78e02180b504ee 0x114a28bc39d1289 0x145c3c2818d1152) (w 0x57c33d85b503c6 0x10a402180b504ee 0x63617e845282bf 0x1e0430f87cb0f09)) (q (w 0xb6443181e70f0e 0x57c2ec804306fa 0x143c12c41e3816a 0x189c3c387750f02) (w 0x180a12cc61f0c56 0x14543ba859110a6 0x18840f3862f0f0e 0x16d422982590f0a)))))) (q (q (q (q (q (w 0x57c2ec81e30086 0x143c3ab41e7816a 0x129c30e85490a9e 0x9643c281e70f02) (w 0x176402185b508a6 0x10a40f180b502be 0x156442185ec8087 0x1460368050816b)) (q (w 0x1d720f1c06d0785 0x27cc38c41e78386 0x96618b83810782 0x1b9c020898711b1) (w 0x1d7403682590eee 0x1d941a083d90182 0x15f41f88779080a 0x100c3c380430f06))) (q (q (w 0x1e043de877d04ee 0x22542e4437d8136 0x1d243f987d51362 0x1dd445985f10e86) (w 0xf6422a837d0a2b 0x1e0c2be8405068a 0x9dc20187870086 0x1df43c084930f7a)) (q (w 0x145e27585ec86fb 0x1de4210842906f9 0x23621bec27707e2 0x16fc3b889dd008a) (w 0x1d7403682590eee 0x1d9428a809b0182 0x96624987870afa 0x96228ac6950495)))) (q (q (q (w 0x1e041be84470842 0x1de420283d90f7a 0x100c021878307e2 0xf0212cc77d04ee) (w 0xc5c03685ed10aa 0x109c494877709d6 0x10c3c187850afa 0xf04450835a86fb)) (q (w 0x176618b8381008e 0x13ac04986790bd9 0x10430e8929045a 0x1b42ec87770dce) (w 0x15f41a080c10eba 0x115404d80430f06 0x1e1c202876506fa 0xf641f887790806))) (q (q (w 0x9dc1a2878504b2 0x1b41e0467985fe 0x1bbc402824a8cf7 0xc5c3bb86e70ddf) (w 0x1d0c34a884b0cf6 0x1dd445985f10e9a 0x1e0c2be83410cf2 0xdf422a809b0086)) (q (w 0x100c3c384050eca 0x9641ec83f10ef2 0xbfc13b83450f0a 0x11423887f28cf3) (w 0x16fc3b889dd0caa 0x1d7403685d90eee 0xc5c33d47578182 0x1f2e02187830eee))))) (q (q (q (q (w 0x1f2c2df87e10305 0x1f543ab87751166 0x1d2434a867f1096 0x13ac2f6874d0e86) (w 0x115404d86791252 0x1d941a283d906fa 0x15f41f88779080a 0x100c3c380430f06)) (q (w 0xbfc12c877d04ee 0xfc43bc84210f0a 0x1d0c2f8418384ee 0xf043b9884b0402) (w 0x96630e806d0476 0x9641bec317116d 0x212c1be867a84b3 0x1dd445985f10e86))) (q (q (w 0x1d943c383d904b2 0x25fc29485c884b3 0xf04364889f0faa 0x9840d4806d0472) (w 0xf642f685f103f2 0xc5c2de87710eca 0x96430c85bb0eee 0x15f40c18781088a)) (q (w 0xfc43bc87850f0e 0xd1420184050682 0x1134021878304ee 0x1d0c425867a86fb) (w 0xc5c3b283d906fa 0x111412c85bb0eee 0xd043c287870afa 0x60c1a28403080a)))) (q (q (q (w 0x1e0c13b83f10ef2 0x26a4124437d8086 0x1d2434a87f30faa 0x1f842f8874d0e86) (w 0xdf43ba87a51166 0xf6422282590b7a 0x1de41a08405068a 0x1e0c3c2857d07e2)) (q (w 0x9dc20187870086 0xdaa124c7810306 0x19ec18b87770dde 0x1d343a186951096) (w 0x30c3ba88b30be2 0x15f43b284550136 0x1e0c3c283d90f0e 0xe042b442598086))) (q (q (w 0x17c21bec0c10eba 0x1dd445989830d1e 0x195404d831706fa 0x16f4223877713ba) (w 0x10143b283d90b76 0x1e1c2be83f10ef2 0x10a412c437d8806 0xd041a2824906fa)) (q (w 0x1e141f88779080a 0x9dc20180430f06 0x16ec4fb42498306 0x132a12cc4170f3e) (w 0x6ac3ba44458092 0x205c3a185f1040a 0xc5c1e086cf1096 0x187445b806d045a))))))) (q (q (q (q (q (q (w 0x10a412c877908aa 0x96412482fd06fa 0xf643c2857d0306 0x100c3c38341068a) (w 0x9dc1f884050eca 0x1420c1c0430f06 0x16c43bb831713ba 0xf644a087bd0b66)) (q (w 0x10143b28349068a 0x1e0c13b83f10ef2 0x1872124c1830086 0x13841e0437d84ae) (w 0x1874116806d1306 0xc5c1bec37d0eea 0x6a42d787650f0e 0x16bc22a88b70136))) (q (q (w 0x16bc2f082ff0852 0x100c1a283d90492 0x1de420283490682 0x10c3c1827707e2) (w 0x16c41ea42498306 0xd14124879f04b2 0x9dc1a4834107e2 0x26c1be42498306)) (q (w 0x96618b81a908aa 0x9621bec23910bd 0x1f144c142598852 0x8b403682570eea) (w 0x1154020809b0c3a 0x9643bb84270dce 0x1e0c2f081a905fa 0x1de41a083d90086)))) (q (q (q (w 0x1d94201878707e2 0xd241a28249080a 0x33212cc18304ee 0xf020e5c1cb03a2) (w 0x1d74036896912d6 0x15321eac09b0182 0x1c6c32344cb89d6 0x22cc14582ad077a)) (q (w 0x26c4ee83d50eea 0x1ddc18b82fd088e 0x96430b85b30b62 0x1d94201878707b2) (w 0x5dc1f88779080a 0x9dc1a483450492 0x108402187830306 0x60e13b83f10ef2))) (q (q (w 0x221a124c7a70ee5 0x153212cc773105a 0x60c3e444038a0e 0x111e2758716880b) (w 0x1f4c391813d0ab9 0x10a420244e192fe 0x1ba413c83748ad3 0x156422b845b101e)) (q (w 0x25fc41287230d82 0x1b42ec437588d2 0x22233cc0bf0eba 0x1b430187650696) (w 0x33233dc06910ca 0x180c0b8868f81ea 0x288c433826104c6 0x13ac48946ef916a))))) (q (q (q (q (w 0x81442485f08e2f 0x147238dc57d07ca 0x138c27487578236 0x27dc16e84650f3f) (w 0x22f43ae47c586ce 0x17c43a680bf0d2a 0x15f43ba83e5040a 0x11c48640bf8136)) (q (w 0x3043ae83170356 0x1f2e024835a8e9b 0x19de2be84ed0ced 0x1f4e21481831299) (w 0x11123f0c87f0bf5 0x1bbc3c344458366 0x53c2de87708ddf 0xf943444445888a))) (q (q (w 0x22bc45a806d0bb2 0x1a32344c0b90eca 0x180c0fc824b0fc2 0x2fc3ba87870372) (w 0x1d9404d86890e9a 0x1d743e983170172 0xe2c1cf83470eee 0x60c13b856906e2)) (q (w 0x1a2602187830f0a 0x115c3a6c57b0ab1 0x1f8635086f88fa7 0x15623fdc5bd0c39) (w 0x1142411c35908ea 0x19dc3c04451884a 0x60c01484508cef 0x18742de867688a3)))) (q (q (q (w 0x1dc4116880d0efe 0x114c37782e90472 0xdc411680430f06 0x109413b8451067e) (w 0x23344c644518306 0x19de2be84590e32 0x1de43c2802908a1 0x10940c644518d12)) (q (w 0x1de40c184510052 0xb41b5418d8d12 0x1016212840488a3 0x94c40784590ef9) (w 0xab416e877f08ce 0x1bbe3c183cd101a 0xc7c416c92706d5 0x1a2420287789087))) (q (q (w 0x6242aa85ca880b 0x1fea424c7710caa 0x24643b88853847a 0x236242ac57d029e) (w 0x253204ec047013a 0x231c413485f884a 0x1a442f809b101a 0xd6a413c42507a2)) (q (w 0x21e43ea88531092 0x148c328877d0c7e 0x1d94023809d12d2 0x267204ec09b0176) (w 0x19443e087d50d1a 0x2743ba89691093 0x2034229877f0136 0x1d74034882705fa)))))) (q (q (q (q (q (w 0xcfc1cf877707a2 0x63420283710716 0x9dc3448779084a 0x10c3c187850306) (w 0x22ac20b87c8813b 0x2760c18277013a 0x4740c1c21b0199 0x88c044418d826a)) (q (w 0x21621c5c7650437 0x9821cfc4fb09f2 0x98a202c5ef03f2 0x14ea344c131041a) (w 0x10a430e47c989da 0x142c0b780cc90bf 0x25742f085ff0c06 0xf941ea48878b3a))) (q (q (w 0x17fa450c0bb0eca 0x15a23e1c59d0f86 0x27613b809d073a 0x17fa1cec23b0ee5) (w 0xaf43cf45698b3a 0x22a6034868a8f3f 0x1782455c30f06d5 0xf0245bc1a90af6)) (q (w 0x271245ec06d07ca 0xef2466c57b0afa 0x12442a448d9934e 0xef436487d50b8e) (w 0xc1e1838548921b 0x243615682cd1219 0x1364269810f0a01 0x33425583069227)))) (q (q (q (w 0x27343028599044e 0xf843b283d90a1e 0x249e05686929233 0x474066821d0eea) (w 0x15343b284ab024a 0xb5420781f90a92 0x253628785ff0c02 0x23b218dc6b50635)) (q (w 0x11842b2892905aa 0xf644db86049307 0x128607584a09313 0x9da4c8c63b0d51) (w 0x103e302840d081e 0x29c3b287750446 0x224413249958142 0x1dd41318221043a))) (q (q (w 0x22462a080a7024a 0x1b4432840f0ec9 0x268e18783bc881f 0xc3c27182ad0779) (w 0xd324d2c01908c2 0x252a1a6c5970642 0x4cc066494b868a 0x26a6057875c934f)) (q (w 0x2c3c1857d139d 0x13b42f649af89d6 0x26de1878366936b 0x1dd249fc93f06d9) (w 0x13f24dcc0a70606 0x13f62f685f1022a 0xa1c2dd84a90911 0x27162dd8928937f))))) (q (q (q (q (w 0x171c2f684910f45 0x1dd410f87649397 0x15602a80da939f 0x26fa4ebc2230ee9) (w 0xa6c2a449d988c2 0xa942a549db853e 0x276400549e38a9a 0x279e127877493cb)) (q (w 0x27be2da84611459 0x16324f8c46109c5 0x15ba2c6c5cd02ca 0x27ce2db85970642) (w 0x1dfa2c6c58d0b8d 0x135e275850309ae 0x69a4fdc0d90349 0x1f6a505c93b1326))) (q (q (w 0x12a446189ef1052 0x20a62da827104e6 0x33218ec31d06b1 0xa341374a0d81da) (w 0xc7418786b70032 0x6218ec78306b2 0x172a35bc277064a 0x1dd2250c5c70942)) (q (w 0x1bdc2504a119276 0x4d406646f78cba 0x33250cc21d1427 0x1b441f74a1b844a) (w 0xc3c2b743ef8d3a 0x1dc42de84888da3 0x15642ae84570302 0x28961118a0a943b)))) (q (q (q (w 0x138a18cc3190ab1 0x210a51ac5050576 0x140c47688ff068e 0xcb41e648438856) (w 0x4c40c18302946f 0x1e940598265026e 0x28e60d486190b7e 0x199251dc0410125)) (q (w 0xb2e29d85410596 0x9a425046658926 0x12ac4d34a3d89fa 0x287650e835a934f) (w 0x124451fca330a9d 0x10f2521c5c71483 0x62420c5f11082 0xd9a522c9ef04e6))) (q (q (w 0x6414387db054e 0x1a8438484fc948f 0x292604d89b889fb 0x1ad418c4a4b887e) (w 0x12340768054949b 0xa1c25489e306da 0x10ac2dd884307f2 0x7a42b048438a06)) (q (w 0x23e20f4c3d10c0a 0x10ac0f483f913b6 0xc7c1e388fe83d3 0x138c27282bb03d2) (w 0x7a6281884308ca 0x15863bc842b0e39 0x1d92421c57d1369 0xc2c41e49b5815a)))))))) (q (q (q (q (q (q (q (w 0x46c138851c949f 0x11844f884e90016 0x2841c587748a3b 0xe2e22087370136) (w 0x1cde247829f0915 0x259a493c1fd124d 0x294603d876507da 0x2076281881d11d9)) (q (w 0x1cbc27f826d0b19 0x39c0b2863d0e16 0x150438c85cd0226 0x1b6c36c86410faa) (w 0x44e249843b0862 0x59615182a71079 0x9b63b881b30311 0x289a27fc13d02a6))) (q (q (w 0x10941f982bb127a 0x1dd404f822e944f 0x7642f8409f90a6 0x227c445855d0782) (w 0x294e430897f0e4a 0x21da52ac2790911 0x295e1e8857300d2 0xd7252cc4890ef9)) (q (w 0xab44d14a5b808e 0x1dd24d1c51d148a 0x17c4459875d10aa 0xf641fb8371074a) (w 0x1e1c2be894908aa 0x287418788269293 0xa9c0a789730eba 0x113c1b883a5053a)))) (q (q (q (w 0x15f4430872510f2 0x1d741c08854904f 0x17c445987750182 0x252441383d907ee) (w 0x1e1c2be897f1116 0x225644a89729293 0x1bc63b288b30de1 0x7bc13181170211)) (q (w 0x1bcc27681f912ee 0x25de11d87810efe 0x138252ec5b50fb5 0x27ba270c57d062e) (w 0x19a52fc51d078e 0x7ca013c065004e 0x298611d820d020a 0xe561b883951129))) (q (q (w 0x24fa14dc29b127d 0x230a143c5bb050e 0x22aa44ac2710952 0x1f544e54a638082) (w 0xab41e949cb9116 0x299e22d855894cb 0xdc41d281a706b5 0x206e0d4881a834f)) (q (w 0xf0210bc2170199 0xfec13b4a6394c6 0x4ec1324a6987fe 0x2ac3ba875d03a6) (w 0x1d5a055c09b015a 0x1d5e27184e905b2 0x9a535c57b1331 0x1f842514a6d83a6))))) (q (q (q (q (w 0xa641f383e90fc3 0x14fc21f844101d2 0x209432088450a76 0x71412f4a6f8c2a) (w 0xc3c15688fa94e3 0x216247dc3d107a6 0x74c3ae4a738532 0x16bc30e4a758eea)) (q (w 0x178c0c9894294ef 0x29e630c848b109e 0x1dd2183c505060d 0x14142714a7b83a6) (w 0xe5c1c6827694fb 0x2a061a8855894ff 0x10ea541c4ad0911 0x9da542c3e706e6))) (q (q (w 0x992543c3a90742 0x6360e98993031a 0x24d2544c1d304c9 0x129c2d781770692) (w 0x6a40e589e69517 0xd1416a87ba951b 0x9cc25889348f77 0x2a462568934951f)) (q (w 0x2843b283fb14d2 0x22dc12543fb8b5e 0x1dd43b981ff0be2 0x16bc53b823d047e) (w 0x178c08e868e916f 0x129c302854b0b3e 0x2a4e2d7850311da 0x181254ac7d30bb9)))) (q (q (q (w 0x33254bc50b0f56 0x17742f1859f03aa 0xddc3ae82cb0922 0x10fc220833b06f6) (w 0x142413b433b8bce 0x2a5c50b84e89533 0x74c2f14a178c3a 0x1d743ba84911537)) (q (w 0x1c5405280a70a76 0x11a42e087f314de 0xcb41b34a6f8b5e 0xa6407487e0953b) (w 0x1fea3f0c53b0a7e 0x20b254fc4a714f2 0x6fc2ef482d8856 0xcdc3514aa18b3e))) (q (q (w 0xaee15d89ac866f 0x7ca50bca1707a5 0x24d2551c1ef0066 0x2a42552c273054a) (w 0x199c0814a918b5e 0x298c04941038c6e 0x298e0ba85a88ccf 0x33446c81171381)) (q (w 0x15ec2cf80f508ae 0x152c1ec85e314f2 0x140c54984a702ee 0x18124e0c3170b5e) (w 0x1d32549c50b044e 0x115c4274aa788b6 0x15ec2cf8559019a 0x180c4ae8a1a9553)))))) (q (q (q (q (q (w 0x152c07a85e29437 0x332555c5030966 0x7544d44aad8b3e 0x167c0e580cd0eea) (w 0x14ec24885dd0bc6 0x1dd2557c4eb0a16 0x9d404e49a99352 0x89c0664ab184e6)) (q (w 0x40431d4225844a 0xf6c4c486a30ee6 0x134c27584d907ba 0x6fe0df80cc844f) (w 0xf641f08a930ec9 0x2ace11286069527 0x153255ac6d70875 0x10f421d8a3305d2))) (q (q (w 0x234646885f0956f 0x1d1255cc84f1285 0x225255dc00b07f2 0x8943b24abd8546) (w 0x2afe1ec83e10c06 0x1802560c5130199 0x2b43ba4ac389d6 0x3343b28221015b)) (q (w 0x128a562c16f044a 0x15ca135c58b04d6 0x2b1e2d684a38066 0x11020c1c21f0305) (w 0x1d743ba837b015e 0x332564c1c7038a 0xba43d14acb839a 0x1b543a1843b0bda)))) (q (q (q (w 0x7344d447a387be 0x1a3a4d4c0cd0396 0x1a3e2a4854f0a0e 0x10fc29d8ac51585) (w 0x1042561c6d50e2a 0x144430042198432 0x2b3e4d48ac5159b 0x1d1210bc16f042d)) (q (w 0xc941fc82770a1e 0x8ec106825e95a3 0x8fc0a989fe95a7 0x26c0d589e693ff) (w 0x2b5e100877295ab 0x29de2308a7914ed 0x274a56cc68f1185 0xab439f49d38736))) (q (q (w 0xc5c4bc83590e7f 0x2b6c4e9877695b7 0x1b54360843b05d2 0xdc438787f3104a) (w 0x1ef256fc78315bb 0xae4366846514fa 0x2b8e415877295c3 0xbd45704ae58476)) (q (w 0x1972573cadf14fe 0xa042f686a70b06 0xa3c290852b05d6 0xd6439f83bc95d3) (w 0x41a39fc87f1096 0x13a43ba850d0476 0xb9c24280a709c6 0xe8413b82b90516))))) (q (q (q (q (w 0x10f430e80a50eba 0xa9c1b8873f0daa 0x50a286c777062e 0x1d742af804903b2) (w 0xa041d0858508ea 0x19c413b85ed0be6 0xb0413482c50d52 0x44358863b0c72)) (q (w 0xd6c1de83c1000e 0x212c467888b06b2 0x10ec36a86d710fe 0xc5c28682e903b3) (w 0xdc456f8ae70eee 0x143626082a70f06 0xdc41cd81490eb9 0x129c242875695bf))) (q (q (w 0x2bae14582e71272 0x1fcc36a843b05d2 0xaf4153837115be 0x2bb63c3850d0ef2) (w 0xf4c37080691031 0xba43dd80a50876 0x29fc1cd8ae10eba 0x24e2577c2bd06e2)) (q (w 0xaf457547578eae 0x2bc63dd893895d7 0xaf45768aef15d6 0xa9c3c3850d0ef2) (w 0x1e1c052870e8a1b 0xdc41cd875d0ef2 0xd6c04783c095db 0x2094579c6c11406)))) (q (q (q (w 0x2bd63bb83170e1e 0x1e0c3c3837115da 0x129c3be4aed8ef2 0x2bde3bf8523118e) (w 0xffe49c83ff13a1 0x1d741d08277056e 0x2bdc5768975014a 0xdc43bd82a70a1a)) (q (w 0xdc44e9870e8a1b 0x10ec1748ada95db 0x1fcc41286d50d82 0x74c2bd85de95b7) (w 0x29c29587750bda 0xe8413b83070f02 0x10ec052875d0752 0x1cfc36a8743087a))) (q (q (w 0x762183c31706e2 0xc5c18382e90546 0xdc456e8ae70eee 0xd720ecc4c10f06) (w 0xb9c13c80a71422 0x1b54360843b05d2 0x1ddc3f9882512ea 0xc1e15e837115be)) (q (w 0xf5c508c0690129 0x2b9e1ac830f15bb 0x1b8436a881710fe 0xffc13b4af9887a) (w 0x2be4052875d0742 0xdc41738279053a 0x2bbc57883ff8eee 0x1de415e861d060e))))))) (q (q (q (q (q (q (w 0xa2424441d983b2 0xdc45768af4860f 0x1d7415b8a8695db 0xba44ba80a507fe) (w 0x2b7c3f986d50876 0x1e0c3c38aed0ef2 0x4c4844adf86e2 0x3bc28989a89213)) (q (w 0xba42ef85491186 0x1e8c21e843b0af6 0xd6443c887f0db2 0xffa576c787062e) (w 0x1de42a488c305a2 0xdc4245827915da 0x122418387770f06 0x1dfc291877d08ce))) (q (q (w 0x1e1c0ec8adf118e 0x76456f88c70602 0x7663c3877b0a1a 0x1cfc36a8a330879) (w 0xd6a286c3710a9e 0xbcc0118277138e 0x2b6c3de850d0546 0x8e3bb8371062e)) (q (w 0xea41d085f504ed 0x29421d875d05d2 0xdc43f989750daa 0xb9c14e828a8a1b) (w 0x2b6e19f880c938f 0x271c15187bb04ee 0x1ef43bf8a35057a 0x8c3bc850d0a46)))) (q (q (q (w 0x23bc2e9877d0ee2 0x7642d785b30b62 0x8e3c1877b0f0e 0x2b8428487bb0bfd) (w 0x175c052897515ee 0x29fc01183710ef6 0x5220ecc39b0eba 0x2264463414995c2)) (q (w 0x52605289750292 0x2a5c30281e509cd 0xb3416b88c70c3a 0x25d40a487bb05e6) (w 0xe6c3ae81d9014a 0x8c1b8877b14fe 0x209457989748293 0x7964b1810683b3))) (q (q (w 0xae430084e70f56 0x1d741d082770a12 0x1cfc36a843d014a 0x89416f42cd86e2) (w 0x1ef442584af0782 0x10ec47686030daa 0x2bdc16682e90f76 0xb361b882a70bae)) (q (w 0xb7e13b85091329 0x2943ae83a90742 0x1d742878a869133 0x226446380a50a92) (w 0xdc439f86d5087a 0x23b43de4899859a 0x9dc140834708d2 0x130435882c104d2))))) (q (q (q (q (w 0x29662918a58952f 0x1aa454b877f08ce 0x9e400380110c76 0xd641ad83bd0782) (w 0x10ec36a887f1096 0x226417482a30f76 0x1ddc18b81d9059a 0xdc43c1877b0292)) (q (w 0xadc51b41498046 0xffa166ca7f07fa 0xadc49c43fd857a 0xe841fc827707ff) (w 0x9e452d48998752 0x2bdc291877d0912 0xff43bf846712ea 0x10f436a887f0eee))) (q (q (w 0x1df21fec371014a 0x29644ba4a378a46 0x119c16e85190a8a 0x20341e681210efe) (w 0xd1c19f894b0c06 0xa8c3dd83ad04ea 0x22643ae80a507fa 0x1dec0a48779059a)) (q (w 0x23b20a4c02306e2 0x1ef43bf883d0f76 0x762166c77d0a46 0x14343bc43fd862e) (w 0x174c3bb82cd07fa 0x5242d785b10ba2 0xdc43c1877b0046 0xea41d086748047)))) (q (q (q (w 0x1cfc36a88108293 0x1aa41348280859b 0x44134c63b0d62 0xd641de83c1000e) (w 0x21fc425850d86b6 0x2b9a2e8c43b0daa 0x24fa33ac2e704f2 0x15ec2f846a98512)) (q (w 0x205c415481183f2 0x11ea44cc43d0dc2 0x1dd427484e30476 0x11ee36680a708ca) (w 0x25e4455c9c31155 0x11f252cc47b055a 0x296e13c877d08b2 0xd9a54bc2e70d9a))) (q (q (w 0x296e18789f714b6 0x2b7e54b82ad12f2 0x218448f8a590efe 0x1d72573c7830e1e) (w 0xa0c13b87390e8e 0x80c46d4aed85ce 0x92c09f80d101a6 0x1d744a787ff0316)) (q (w 0xdac3be804100a6 0xab41de830f13ee 0x1dd4333807315da 0x212c4cf823b0ee2) (w 0x1dcc34a88170cfe 0x10f444c86e10daa 0x9da44cc61d0f06 0x14c1b682830e8e)))))) (q (q (q (q (q (w 0x2b8444c80a50eba 0x124430e8ae715ee 0x1414398878095cf 0x119416084e309d6) (w 0x1cc63668aed0efa 0x11f44a785570fe1 0x1df413c804100a6 0xc3c4fb836706d6)) (q (w 0x1dd439882ad12f2 0x1dcc4cf823b0ee2 0x10fc333829500ea 0x2b7c3bf861d14b2) (w 0x1fcc36a8ae70922 0x247c4128a030c86 0x782333c78310c2 0x1aac2aa82b50026))) (q (q (w 0xf04161888f09fa 0x20dc02080750da6 0x222c36a843f052a 0x193c3e08851113e) (w 0xa0c13b83331056 0x16842f0473185ce 0x20de09881cb019a 0x34409686590cd1)) (q (w 0x18fc2f9818b0406 0x8cc32786511116 0x1d740d6804515da 0x1d1c0ac87710eea) (w 0x1dcc066899f0476 0x12cc39884eb0236 0x9dc29084e909c6 0xa0c3be84650f7a)))) (q (q (q (w 0x1e0c17386cd08f6 0x2bdc57084c115ce 0x9da022c6670c3a 0x27dc143812d8646) (w 0x80e3e087388317 0x4940fa84df0a99 0x1a34125824f03f2 0x1d744a7802f0406)) (q (w 0x1dc41b5845100a6 0x187411d8775133e 0x1044e186d30ee6 0x2a3c13b832306d6) (w 0x114156818b0f7a 0x1e1c3338af715c2 0x1fc42ab847c808b 0xab43b8853312f2))) (q (q (w 0x138c52c81950e22 0x1e04276877f0c3a 0x1df42f181a90a92 0xd9c13c89f708ca) (w 0x24d41a1836b0082 0x17b42758861123e 0x15ec3c187f30e86 0x7d63c380450bba)) (q (w 0x27dc0fa8ad90f79 0x24d42d0834304ea 0x11602285dd0bc6 0x9dc0fac59d1281) (w 0x119427185090a06 0x80e17386cd0506 0x9dc119c40d110d 0xd9c3b2828308a3))))) (q (q (q (q (w 0xef41e1830f00da 0x155e10182ad0572 0x2a5c1568a5b0779 0x25d40888a728ccf) (w 0x1dd4053824b049e 0x50409f877313d6 0xdac30e81950ee2 0x39418783150582)) (q (w 0x120c2ac855b04ee 0x24fc22c82790506 0x15ec2ce81a90efa 0x12442ee85e3060e) (w 0x155c3bf84670cce 0x280c3f9868d008a 0x2184392891f104a 0x9cc0fa40e58f06))) (q (q (w 0x7d654d8774832b 0x9dc08b859d03c9 0x140c2a684b109ca 0x62c23287bd107a) (w 0xc1c3be418b95c2 0x1dfc2338af70a46 0x114072818b03cb 0x25041a18276808b)) (q (w 0x39618082f50f8a 0x3920c5c0a703e9 0x8c022829b0d52 0x9e449f40e58ef6) (w 0x116418ac47d03eb 0x1e0c24886a90efa 0x218448f80e50efe 0x10fc052875d0316)))) (q (q (q (w 0x1fcc02282e90daa 0x26b2072c77b0046 0xa6c49f827705ba 0x17844ae8ace8aaf) (w 0x11942ab859d032a 0x15424747318d52 0xa2418384af06da 0x1d1e248818a80ab)) (q (w 0x1543be8459062a 0x1e0c398877f08ce 0x10fc07280a50eba 0x1fcc43086d5123e) (w 0x1dec011804505d2 0x1aa418087bc80ab 0x154011877b008a 0x223c35582b4808b))) (q (q (w 0x9e4047835e80ab 0x5404240e585ce 0x1d944d4803f002b 0x7e403f85e112ba) (w 0x17b42f982770af6 0x26c0348787154a 0x138c2488a9480ff 0x138a042caaf0a76)) (q (w 0x2704281831588ca 0x1fc30e80850f02 0xb14161843f01ca 0xc5c26080550582) (w 0x1fe00882ad0f06 0x21625984a701b9 0x1e02398c0e51101 0x1f1624884a70f92))))))))) (q (q (q (q (q (q (q (q (w 0x1f142f18ac91571 0x124413e847c8f8b 0x15642bd85dd0c66 0x5842c747c988b2) (w 0x9da2c7c5590abe 0x5dc17c87f18b3a 0x13243f0878105e6 0x1df43e287870b1e)) (q (w 0x1cac39882e90f92 0xabc44786a304de 0x170403f877f08ce 0x1c5436a837306ee) (w 0x1b0432187f30e86 0x1d744308725123e 0x4415683fd06f6 0x209450183bd0782))) (q (q (w 0x223a03fc783062e 0x13c46d47318f92 0x1dc42a1810b0252 0x71c3c080cd0eea) (w 0x5dc24881cd03a6 0x16142ee85e112ba 0xb0c1af85ed0af6 0xb9c02a8279058a)) (q (w 0xdec15680110eba 0xef41e0837706e6 0x212c39f86411116 0x1b5436d86d710fe) (w 0x7403247e1862e 0x10449d81d304ca 0x9e4053835f0eea 0xec200ec09b05ce)))) (q (q (q (w 0x15ec2f0806583a6 0x29ec2f048818ab2 0x150c2bd89b3110f 0x129c3c084f90bda) (w 0x28a42ee45438922 0x1a842a1865f09f2 0x220422d86e90dc6 0x212c32087250e86)) (q (w 0x2a1423486cb0d92 0xdec3ae8377087e 0x150c54d44f98876 0x1aec3ba86411116) (w 0x39402a80a70d7e 0xef41e082ad0022 0xddc1bd875d09f2 0xc5c542843f0876))) (q (q (w 0x29421e45438fc2 0x2d2365c37b0d7f 0x14ac176869d0b06 0x1ab4372865f08b6) (w 0xb0c00882b50d5e 0x279a05ac3bd0782 0x178415ac1a903a6 0x14ac29885ed0af6)) (q (w 0x5dc3718aa68b07 0x1a7623487810cbe 0xd641ad800715d1 0x1d0c34e85830872) (w 0x212c34a88790e4a 0x1d7405a86cf0d92 0xc5c3f085430d96 0x11422a1c4690982))))) (q (q (q (q (w 0x1543b282850582 0xab4008806d05ce 0xf041bb837308a3 0x1304425873f077a) (w 0xef422883c08d5b 0x142c30044518982 0x1b964d48ac50d5f 0xae413b859d0bc2)) (q (w 0x213c53c801d095a 0x21e4392888108ae 0xdcc3ae84510d92 0x10fc21d80a506ee) (w 0xc5c35686d50c3a 0x10f414282de803b 0xab4199837305ce 0x163a16fc3bd08a2))) (q (q (w 0x1a8439586e908b6 0x24ec1d8445184de 0x11441b9843d06b6 0xb7c36488790e4a) (w 0x1b5400e82eb05da 0x18744e087810d5a 0xc5c2e085430f0e 0x9a200ec4690982)) (q (w 0x441ac835b000e 0xfc058801484d3 0x74c06687751166 0x7e42f0895d039a) (w 0x9dc2f685f30af6 0x1543ae82c1058a 0x9a41bb837306f6 0xef41e080690022)))) (q (q (q (w 0x1b5c43f884b1116 0x11a418b877b0daa 0x7c03340158f0e 0x9dc03285e10696) (w 0x1d7400880550582 0xddc1bd83bd0782 0x10fc21d84f90136 0x1e1c5528015150a)) (q (w 0xba43c183170ef6 0x17743e98a78803f 0xb041198277095a 0xddc1b9876508a2) (w 0xef41e0826900da 0x170443f884b119e 0x179c23484c1062e 0x9dc256818a80cb))) (q (q (w 0x1543b282c10466 0xef41e0801100da 0x74c056418b8982 0x167411985e10eca) (w 0x115c53c82a504ee 0x1c9422888810582 0xdcc3ae818b0d92 0x10fc21d86cb06ee)) (q (w 0x179c30e80650daa 0x11a400e82e9003e 0x1fc3c183170b82 0x1dec01180450eee) (w 0x100c4d4401d8982 0x1dd42f0895d106e 0x11d446c80a70af6 0x1b2443c843d06b2)))))) (q (q (q (q (q (w 0xc5c1de889f0dae 0x197435982ee803f 0x141c099854c80cb 0x17844ae81cd019a) (w 0x19416485ed0af6 0x61c3b840ad887e 0x154c2f081a91592 0x28cc2a641338af6)) (q (w 0x11dc09985ed09d6 0x1d7405684391102 0x1d0c00f837706f6 0xccc33f87250dae) (w 0x1b3c364889f1096 0xab415c83bd04ee 0xc5c3c38a8f0516 0x1df429087bd0f06))) (q (q (w 0x258a00fc77700fe 0x45c06681070b3e 0x140c55584e50a9a 0x1fc3de8465003e) (w 0x743de83010eee 0x8c022877700fe 0x1f941ac401d8ef6 0x1d743ba837b015e)) (q (w 0x2ae413c81c7038a 0x148c2f1877d0912 0x743bf846715ee 0x1143bb831700fe) (w 0x7601187830ef6 0x1ddc00fc32d13ed 0x1fe1fc8938808b 0x2be1a483431019)))) (q (q (q (w 0x1fc57585dd126a 0x4ce15e82e7050a 0x25a0c5c37b0f95 0xbbe3b882df809a) (w 0x1b8440b8695116e 0x24e21a5c6d71116 0x1e1c1a583fb87f6 0x1de43bd8045057a)) (q (w 0x36a1a5c023003a 0x178c07781938326 0x10fa077c97d095a 0x3bc03f834b07f6) (w 0xaf430e813305d2 0x743bc8045069e 0x6fa03fc77b0046 0x153c2f18ab9023e))) (q (q (w 0x213c4638af70a92 0x178c0e38ab881df 0x17840948a7a8267 0x4442bd85850c7a) (w 0xbac29e85ed0d46 0x129c3c086f309da 0xdec3ae81330922 0x1f143a1837706e6)) (q (w 0x1dfc3f986d50e2a 0x91c2bd8886837f 0x1bcc276853d0bda 0x4cc24884a70f02) (w 0x6fc4ba80a50eba 0x1dfc3f987430e2a 0xd2e3e18276848f 0x12b425383f907fe))))) (q (q (q (q (w 0xfee233861d14f2 0x91c463830101dd 0x1fc23383fb0f0e 0x8c3c1877b008a) (w 0xf5a022c01d0ef2 0x1fe083832d03da 0xfe42fb82a50bb9 0x46c03f40ef942e)) (q (w 0xaf427184e90c3a 0x17b4461882e83db 0x177449a857b04ea 0x2a72123c7870efe) (w 0x100e22c847d04f2 0xd9c14183f91059 0x91c2bd8559061e 0x79420184910bba))) (q (q (w 0x11de3c1877f08b2 0x9e427cc9c306d9 0x15622a1c77708fa 0x12442ee857b1156) (w 0x154e3bb843f0a86 0x11da356c9c312e9 0x247c392855305d2 0x1fcc43086d50e86)) (q (w 0x7b43bf81e508b2 0x7963c187790eee 0x24e42ee85f71269 0xa2c1738273053e) (w 0x7b623282bd09c6 0x232c13b80af13d1 0x7b407782d7154a 0xaf427184e90236)))) (q (q (q (w 0x17ac54040ef88ca 0x1dd4053824d12ea 0x9dc2a68125106e 0x134c54784b309d6) (w 0xb9c15682b704a6 0x91c248847d04f2 0x1d0c34684590f0e 0x2184392891f0fe6)) (q (w 0x1dfc291897f0dfe 0x15a413b41ed8f06 0x2b14518424787f2 0x18040e9853703f2) (w 0x13ac34685e11586 0x18ec007809888ef 0x156418983570d46 0x1e0427784770af6))) (q (q (w 0x13ac12384b1096e 0xab415b84d309b2 0x9e413e827b05ce 0x190c22c849108fa) (w 0x2184392891f104a 0x1b2c3ae897f0dfe 0x12de29187f30daa 0x1dd43b8804d13bd)) (q (w 0x12dc2f18a9b038e 0x1b540f686cb0eba 0x1e0c3bf85230fe6 0xd561aa88be83db) (w 0x1d74562837b12e9 0x1fcc2f084770c02 0x93c53a447789d6 0x10fc4ba853906f6))))))) (q (q (q (q (q (q (w 0x6a43f986d50d1a 0xd3c07781ec896f 0x1de43be846503ca 0xd443a3847c83db) (w 0x10ec052875d1102 0x1c940f682e9087e 0x1fcc43086d5123e 0x3bc3bf852308b2)) (q (w 0x1df423281e5069e 0x1dec00e8779008a 0x15200ec0230f06 0x394008843f05d6) (w 0x152022c2ad0782 0xf041bb83730022 0x396425873f077a 0x1d5a077c353012d))) (q (q (w 0x22cc4aa41e5857a 0x1b5402283bc83db 0x21e444f837706e6 0x21844bf83fd0fe6) (w 0x11618b87810f7a 0x17b40d4857b0bc9 0x1a544458537849e 0xef229cc6e10dae)) (q (w 0x39642580e50586 0x39434687430a6d 0x5143ba8539087e 0x12c427587d1024a) (w 0xa2c27182e704e6 0x19f2072c4c10eee 0x228c2a445379326 0x153408c81070416)))) (q (q (q (w 0x7e42f984eb09ca 0x93208cc1d30a6e 0x153427e81250bd6 0x14e629384eb0592) (w 0x141c4fa814b0199 0x7fc3b9861909be 0x3340a581788aa7 0xfc2a984e5020a)) (q (w 0x173c25884b304ee 0x7e415c88ef0baa 0xfe3ba81ff0ee6 0x15ec2f281cd0d1d) (w 0x191c2f688b3007e 0xdcc08c87750a72 0x10f421f875d06ee 0x21e436b87430316))) (q (q (w 0x227c4258695102e 0xab41de86cf0d92 0x1dc4477861901ca 0x130402283170b66) (w 0x1e1c2d785b10eee 0xa2c2588144807f 0x1d740c1830281cb 0xef436488790316)) (q (w 0x16bc4dd80e5055a 0x16c43bb85b30ee2 0x186405587650136 0x85406641198762) (w 0x12cc41d8601020e 0x140c41e84e50b9e 0x16bc0228119007e 0x16c43bb831711de))))) (q (q (q (q (w 0x1c5c132403f8982 0xab40e9809b09c6 0x1dd41de875d087e 0x227c320837b0daa) (w 0x18541fe87f3145e 0xc5c3c087bd12fe 0x186401f82e90602 0x16c43bb88ef0b5e)) (q (w 0x9f4027835e807f 0xabc158888f0c66 0x227c1bb8373077a 0x21844bf83fd10f2) (w 0xc5c01f877f0a46 0x16cc3b885af0efa 0x179201fc5b10eee 0x1054109868f0b52))) (q (q (w 0xdc0f885fd0f3e 0x24e4083807d07ae 0xb9c1388273053e 0x13a4271811b0516) (w 0x2a241d84037857a 0x4941bd809b0eba 0x1b5429f843b087e 0x186430a87f30c82)) (q (w 0x1e0417485b10eee 0x13ac022c5af0f7a 0xc0447782bd09c6 0x16c42d78619006e) (w 0x7401f877911de 0xde3bd87830046 0x12dc077874d0bc9 0x218439288790cea)))) (q (q (q (w 0x1d72077c69f102e 0x3bc04d80a514da 0xa7c150827908fa 0x1df43c1828b05ce) (w 0x466430891f0eee 0x9bc1a8872b0b1d 0x10f4299837308fa 0x3dc013414b887e)) (q (w 0x98410e8221019a 0x2943ae8a8903a6 0x91c146814b0136 0x134c3c384eb09de) (w 0x46415682b704a6 0x247c22c87770b82 0x25fc37f88610e4a 0x1df429187f30daa))) (q (q (w 0x9e3c087830efe 0xa7c05380ef08f9 0x1df414582e704f2 0x3be430891f0eee) (w 0x91c14680a70295 0x134c3c384eb09de 0x3bc15682b704a6 0x17043c080270eea)) (q (w 0x1c9448f84590eee 0x1b544bf86ff10c2 0x1dfc3be85230fe6 0x2ac54640278f06) (w 0x49408f87650bca 0x1f4446184010bee 0x9cc25889db1272 0x2ae14582e704e2)))))) (q (q (q (q (q (w 0x3142c2813f0ab5 0xccc3c384f30d42 0x9dc12380d104f6 0x1244258847f08fa) (w 0x1364275810f0a92 0x2ac15682b709a6 0x247c22c8777004e 0x25fc37f88610e4a)) (q (w 0x1df4291869f0d2a 0xfe2013c7830efe 0x163c18783cd05f6 0x13bc3c386a10e5a) (w 0x11642e0804509da 0xdcc1bb88610e4a 0x1fcc36a82e90876 0x1ddc2d7877d0a46))) (q (q (w 0x1dfc17087810b62 0x1de401b80270602 0x16cc2d88771007e 0x8c00e86190b5e) (w 0x25a00ec7830ef6 0xc3c1b780238082 0x205c4258027877a 0x29421e86e10daa)) (q (w 0xab415c83990eba 0xde1b882890d9a 0x24ec40b867b0131 0xeac3ba86c3068a) (w 0x9e414e80a706b2 0x1ddc1b8877b05ce 0x1c140403f8136 0x21e4022c35b06b2)))) (q (q (q (w 0x2ae15683bd0d92 0x1974353861d007e 0x171c2be857f0f0e 0x10ec17682eb0a5a) (w 0x1cfc36a8733087a 0xdc3bb831707fa 0x743c2877b06e2 0x26201fc4690f06)) (q (w 0x205c3b980ef80ea 0x1dd4361893b0476 0xb9c13c80a706b2 0x1a9c30e80ab01ef) (w 0x14b42e3857f0cba 0x10f421d82ed05d6 0xff439f86d50e66 0x1aa43bb88c9062e))) (q (q (w 0x743c2877b007e 0x17b201fc4690f06 0x2ae2be85c70a52 0x46613b850911fd) (w 0x1d741b780a50045 0x4fe19f8289071e 0x1ddc0a5c3170a19 0x2ac3c38119027e)) (q (w 0x212c3f9888b0faa 0x1b5c36c881710fe 0x1eec21d86e10daa 0x13043c283710546) (w 0xba423487810f06 0x232418b85d0827f 0xba409f86a90eee 0x743bd8469007e))))) (q (q (q (q (w 0x1e043c187790982 0x4fe15c847a807f 0x2943ae83990c3a 0xff44ba82e90eee) (w 0x209442283710876 0x2a620bcc7830f7a 0x26bc1b587870646 0x138c23d82830046)) (q (w 0x1c74356418385ce 0xab41de830f06d6 0x280c321861d0306 0xb7427c4183904a) (w 0x10fc29d84eb09c6 0x2094422818305d2 0xff20c1c6150c82 0x5e40c187771192))) (q (q (w 0x1df423287bd0926 0x1e143bd8781007e 0xfe3bc8783003a 0x1e1a0bcc57d1479) (w 0x1bd4382817911da 0x1fcc44587d50a4a 0x1b5436b86d9068e 0x1eec179843b04ee)) (q (w 0xdc401b82e90546 0x1aa423485270982 0x1e8a0c1c7830ef2 0x272c36c42138dba) (w 0x29421e82158dae 0xdc457083990eba 0xe62150c7830afa 0x10ec3ae82e9027e)))) (q (q (q (w 0x20944ba8845014a 0x594494413f86e2 0x1e1415087870a06 0x6e44ea87708543) (w 0x1e1c2be85cb0886 0x1d743ea88ed014a 0x9dc1cc86d9068e 0xa8c3dd82f30876)) (q (w 0x187409f82a105d2 0x4fe3c1878506e2 0x2262150c283127d 0xc8c1b5871d1386) (w 0x141428182770f0e 0xc0409f87851252 0x1e140c1813f0542 0x1ccc109413f8ef2))) (q (q (w 0x21fc46788228307 0x84e18b857d0306 0x197c46786e314cd 0x149c2be82130306) (w 0x1b5455b4213862e 0xc52170c5030e7e 0xb821c7c2ad08d2 0xff410987870602)) (q (w 0x4fc3bb88c9062e 0x1e143bd8779007e 0xfe2608783003a 0xc3c36a84570e41) (w 0x1eec377843b101e 0xa2436682e90546 0x1e0c2be8371029e 0x26bc271413f8f0a)))))))) (q (q (q (q (q (w 0xb9c23287bd0506 0x138a170c2bd003e 0x11943de8493088e 0xb84174801f0efa) (w 0x1e143c1857d027e 0x46209fc781057a 0xa8c3dd880d067e 0xa0c1fc8a1685c3)) (q (w 0xaf436682e708ca 0x285c14d83f88887 0x110c170801f08ca 0x4fe15e813f0f0e) (w 0x274214dc34515b5 0xa1457c893914d2 0xb863bb82e704f2 0x1fcc44587d50155))) (q (q (w 0x10ec36a86d70db2 0x53c17082e90887 0x111e3c087830afa 0xfe423dc93d1019) (w 0x1e1c17082fb057a 0x1e1415e88c9088e 0x2be217dc77b003a 0xba417382790142)) (q (w 0x13ac20084310eca 0x1ef424984e3142e 0x1e1c17d877d08ca 0x4fc3bb88c9088e) (w 0x743c2877b0f02 0x1f6209fc03f057a 0x7c179829b0732 0x1fa00fc2bd0d9a)))) (q (q (q (w 0x13a4283861d057a 0x7400f846509c6 0x7e09f803f057a 0x5e43c383f911d9) (w 0x1f5429286f50e0a 0x1b6405787f31116 0x10ec13b86d50dae 0xb8417482f305f2)) (q (w 0xaf4260878308d2 0xba4521407f8a4e 0x21143ea843b087a 0x15f42f6874b0e92) (w 0x138c27585030f0e 0x7c464807f08ca 0x1dec01f82bd027e 0x7e3c1801d0f0a))) (q (q (w 0x1b7a01bc0370d51 0x9dc191803f8046 0x194c1b6407f85ea 0x29f209fc3710712) (w 0xcb440641798572 0x13a408d88f08537 0x11ea17ac2bd09c6 0x233448642fb857a)) (q (w 0xb441678981061e 0x203c15f80db04ea 0x1aa43668371054e 0x3cc3c1801d0f0a) (w 0x119c1838289091e 0x203a191c779003e 0xa9400e82890602 0x7c23383070646))))) (q (q (q (w 0xc7c02b86de8647 0xa9c15b827701b6 0x111e07986a90d9a 0x15f44fb894b0f0d) (w 0x1f5413b85c7063e 0x203c36c854505e6 0x111c17482a50876 0x123c248813f0646)) (q (w 0x1e143bd8289060e 0x7c2338783003a 0x15fc160865c8647 0x124435385c7057e) (w 0xa3c00384890502 0x21e41ac835b04f2 0x11a415683bd0d92 0x11ee18b873f0e66))) (q (q (w 0x10ec23d80f70c39 0xc5c39f86d5087a 0x1d40a1447b8ef2 0x19c406d817b096f) (w 0x157c31c80f30b02 0xac424784890ab2 0xf0413c8007099a 0x233c1ac835b077a)) (q (w 0x10ec36a887f1096 0xc5c1fe847b05d2 0xb8423dc77f0ef2 0xb863c184670eee) (w 0x3cc05389d501b5 0x277c48f0912 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,26910736390),(5,133606569500872),(10,2164072295237252587499830046084154034408541754962471510103),(12,133606435078344),(14,616567287841347276479042125886),(15,4990071996509982091918053215010878),(17,1288112512864600096),(18,1094503917235577032),(19,3858418243251819454780117313531961283405398048),(20,15100813375),(27,2743311563230133934163091178735142123164360766),(31,86446719466597414718652448),(33,16309297352),(34,846849518089057878094811643976),(40,316945898985499019732876509213),(42,3911088087781599674378),(44,122059348295761),(49,11437373172956122243122),(50,504449343190302792),(63,708171525870361576051837485088),(65,1085473625149415596),(66,136905372803239),(67,8117261028148074258465),(78,123708749971584),(79,6490943068568819454786762311073821),(85,63145956302744910444560588990401183832),(86,1280742283596194469239951217715706962614183167553448205784145726079008),(87,134705946779861),(90,31606400325133774930554322815670775326287290056785),(95,37388432002750042934492105304065949725),(98,222104838832168),(106,1108019665060905141),(114,616566985831253348992914374849),(119,10551960998558776647702),(123,2475665865533058463504270251637956688032022561),(129,2140056523923073073162),(137,11693395909565141625123069305341585137467216560208),(140,76473708765686172443377864),(150,118211661627592),(153,75264709114057053536190617),(159,74357129229051200942121049),(162,132506722107585),(164,1121525514395803801),(165,57496047686540309707791076202356867159),(167,594280736814521855331665641534),(175,133605763940552),(178,1139543212648243401),(187,1121530463808970968),(188,132506923581645),(193,68460130160588080960673079154992439384),(197,103366736668787293322403865),(198,9187347847899782553753),(201,105015776968871),(202,76473745677191467822153941),(211,103371459589275590102540370),(213,86446498006562400165879870),(223,12505494807623171231705531548696649887494370742299880093048894),(229,136902151184556),(236,21269879237803836422943049791161647166),(241,12765570287955624935453),(242,9298240006267967619291),(243,106115288719384),(244,5132063721132262641669921067163801),(245,1121528814205984976),(246,41873846240073452630887452531187122208),(250,1108007568621101127),(257,42041886295828921757981873984826376394),(265,2687414041766445499509460304174829220911579223),(266,7160287340056840762405949471948888),(267,1139514622124433576),(268,626465367878743620193053286587),(269,76472675527300427052957844),(274,139100905865373),(275,492770906368215598251799500266020314611718),(279,96718788228420168709439520),(280,11437526296992653131814),(281,76473745677188718103535773),(283,10551960980964577091606),(291,9335174027361318961352),(292,1288131754116513814),(297,594281945740359474463745065022),(300,136901681422399),(308,6936846558568276570031741372817435),(309,7545947725658798511526516850327592),(310,93698466179946234444455958),(311,220457719136328),(323,1040453574210543817),(325,8486502190685374464200),(333,129207382008023),(336,1108007568621101257),(345,7343049350197278062511604193919051),(346,792356887600898814989992067104),(349,1139539913509396685),(357,500916914270852575423110729135536558702664),(358,302205304350072381416358700150854660014145),(367,10551960996359753359392),(368,1508156719487943969060978943705121249534583478294986555454),(375,10552357316976930439200),(378,1058470172145967319),(381,129207516233947),(385,8892199942722308800665),(386,931004965141450970158955700312),(387,1108013067185963223),(388,132506252378321),(390,132506990682288),(394,1090000867968205002),(396,916177787583101432530488442964),(397,4206245004558790656072),(398,56829263468340753743825323762964332614),(401,40878669785506252983101481597589487678),(411,1837519780828512328),(413,18481945452039750796057627168919335754264088126505885289283616),(421,76473745650166570851860680),(422,626471110239484295984830455961),(426,316945898985485506734232944672),(442,12455277998229810525445910860721399184932606145626385116921918),(446,136902151184447),(453,58491163808906188670820013388704972880),(455,1090000867967164491),(458,306290189899265298178652353951570713911358),(460,119311441690777),(462,12953575482),(463,37783101318056363772248104),(472,12885696545),(490,37388452285149369499075572655913943069),(503,37480131907821365445066780),(508,139103053766856),(509,5132066198221303921036245304303832),(510,21269980682039202470871249190476505150),(511,122060556427469),(513,487325227694891480880448937702199311269991),(514,7707793551673564472046394977189996),(516,1108019665060642899),(519,1139540461519331355),(524,316941969902793790644325449754),(525,316941969902780279295553617942),(526,475423985674927456773720129558),(529,4722861927213006635063),(536,2292184664666116030829683582632016),(545,174245343505410955010383175603748661231678),(546,336238857954208795197239255720874085957657),(547,609136927780795328981838200999),(552,61479310120983581885907989535096668232),(568,511836190030376160358855718306198831161366),(569,860289795691094077),(571,12706380462082688825086915791122763935045529020378165591859262),(573,1508150732903150152820748348895575647753565688740878934078),(579,136355079839911),(586,911162558709727166457256353865),(592,7627077366491404415415201427030088),(593,1108019665060905115),(594,7302553858654636839461814853500998),(603,11289817230366640332827),(613,132505111232621),(619,109417121813123047050788906),(624,2118825346341049593791924448454891955664117822),(631,74357461319984128312746017),(636,74357129233564151585710113),(638,63140926257732844179407098236941992008),(639,767596273500365853585106477078),(650,130870942632534542473691168),(651,14020592919508079771740),(654,9298253519816232853706),(667,47523815824838288459760236159119581216),(673,487325227694884021199583774398719996903457),(683,5132058767255931854952564637991121),(688,74356870952073838063206489),(691,74962293209726505483771937),(699,1099011914909499547),(705,284378991368624740782445191131699667885158114496331808),(710,7627107077052457967525339046019156),(711,921139219441970303187357958226),(717,132506252443864),(748,299616249592778214171092402201),(762,69521425968615884685156552),(765,12617996333166656897049),(778,1909596618132013118),(793,26105430022),(794,14056995511447220584504),(795,213308745809960),(797,27447607302),(798,224853617901608),(799,3449143),(800,3481969),(801,3514655),(802,3547451),(804,3547417),(805,1108019114164330709),(806,594280736814521845436060844094),(810,1013409982522007609),(811,1108019114164265138),(812,216057524879400),(813,220455571390504),(814,216059672625224),(816,2596403474235352325530797084131360),(818,4103511361706986564571801541805620584654700616),(819,267919011832406328125278328821850822519994536893841499),(821,3350833),(822,3186995),(825,3350835),(826,465553802351930341379826132699004604497952),(827,309521584070648513799190675530),(828,4563940814088524955705083404410909),(831,3547447),(832,174245343018581124694011158515338269122610),(833,133606166741182),(834,2974011),(835,133606435029192),(836,8892199942722241798304),(837,1288077325875019802),(839,8892389116997744926900),(841,1967626492090138453476072975892512),(842,3547457),(843,3187043),(844,378344154972897286),(845,1837530228068270182),(846,7505108117314117770397597353984082),(847,1945625415150977086),(848,222656742391880),(849,224306009833544),(850,3187015),(852,1108012516826087639),(853,3187019),(855,1139544861915447469),(856,477423346976374790),(858,186372858675272),(859,1094503916765806792),(860,13208949747138566045766),(862,13023977843319485825112),(863,106390194929471084095537177),(864,3514711),(866,16577880127),(867,139102919434394),(869,106390194929471084095528985),(870,127008023118026),(872,1108019665061036115),(873,3394610777814538125334),(879,127008023134358),(882,626472924513742985363876225057),(883,9076811512392852275350),(886,113643749955250747490099225),(888,792357793225239775847945584665),(889,594281945740359472264587493436),(891,62476312249936865928654135910076088392),(894,3383659),(895,3416427),(897,999920077649633370),(899,792339660297176248243020333088),(902,68010231800610000217882774),(903,37782990583552575351013408),(904,37782990583552574814142496),(905,58492522465417467091385158907046854688),(908,13872496542763753201752),(909,21270183533375359907240042964256555037),(911,3023201),(913,3416435),(914,3449203),(920,2268361310632994232196319497449056559232232950049620426762),(923,1108012517094400166),(924,157236672782361),(927,8377184874553193616160043876147282),(928,133606435119304),(930,1139547611231781084),(935,1085494518286459016),(936,1108012515214565415),(937,1108009217821319318),(938,13872496542762679066649),(940,9076653869360510844982),(941,1067480119709925581),(945,1116976274834137143),(949,9298167939323382202461),(964,136905774252086),(971,74658253712653060462321693),(974,9150449786876590481433),(975,9298240006267967594700),(976,1112455085839638614),(978,105565331071033),(979,1288079525166710806),(981,129206173802669),(988,74357904023839045383282886),(989,14832836817),(990,16108011631),(991,3383655),(992,3383583),(995,9076798002144061571225),(996,35536884682795032006268544145349927827682699657226),(998,855787295844221079),(999,130870942632534542205190176),(1000,1085495067773821104),(1002,3449209),(1003,40047780536708798898901520077084360736),(1005,9076892588182737838278),(1006,9076892581034771136662),(1007,9076798001593970114713),(1009,1697908740726194198),(1011,3088737),(1012,113945981302062516168949792),(1013,2596448045819348736853068325781536),(1014,133605562474679),(1015,12765709902292852490266),(1016,1139547611365736648),(1017,1860057022230937662),(1018,132505379938508),(1019,1108019114164240539),(1020,316949224121852813517743644697),(1021,127008492732599),(1022,1589841044588707902),(1023,316941969902780262251445501977),(1024,1785951),(1025,3383611),(1026,968379483135352889),(1027,1932095921349459994),(1028,8670983146620136890578),(1029,1697927435645599806),(1030,129207382008018),(1031,74962477695182193261347014),(1032,14020628981840404783196),(1033,999920078253867187),(1034,9076892563440504594582),(1035,3547423),(1036,1950110319858941978),(1037,74357903879706262906257465),(1038,76473524293741835720483018),(1039,135256306770146),(1040,224855966539786),(1042,1927611016641495102),(1043,1471364104500662422100223996892504289077232793220874428478),(1044,465548153660350336278903857244268346933335),(1045,10551960998558776647712),(1048,139103322177696),(1049,1135043461982617785),(1050,2596448044913134050547204306174000),(1051,616568497394329214752466018472),(1052,869297544769192109),(1053,139104596893867),(1054,1139543212648366288),(1055,869296444452176025),(1056,2596457949339663019897467078934560),(1057,940873120095347694268727517276),(1058,3514721),(1059,8892199942722040438944),(1060,47690942924520083426450530409952575513),(1061,3383643),(1062,8301989710652933456032),(1063,1121523315976634537),(1064,3416379),(1065,127008492757175),(1066,2676391626635722426601788587622809220793483289),(1067,5111781311226231937892173995409608),(1068,3099395317540793450536),(1069,123709890978001),(1070,18136064257745605194104854),(1071,16510623934),(1072,1891582219622531134),(1073,139103322218696),(1074,139100905234459),(1075,9335043399330678808736),(1076,106115288629401),(1077,8302034748848565960864),(1078,15101231313),(1079,3383607),(1080,299616551602750575809202159648),(1081,2596309380213084979248401463115798),(1082,7932955736791659724950),(1083,11585361456711785209882),(1084,3449175),(1085,28413003779759010205663254),(1086,1544805048315002942),(1087,3383639),(1089,7895602818801964679190),(1090,1616862642352930878),(1092,616568497467999083162670145686),(1093,3416445),(1094,128105185640615),(1095,213310893555784),(1096,4103681513857369112044275163016914759601225761),(1097,9076897096180545929426),(1098,9298244509318174605513),(1099,9076798003793396162710),(1101,8634076145474074149062),(1102,1094504467595583658),(1103,3416411),(1104,4564020054340666351069892862165054),(1106,1562800751905079322),(1107,1753183),(1108,1288114711418036256),(1110,5111763977949840365784245070332108),(1111,1523775),(1112,1134992872366907451),(1113,138548934615101),(1114,1572927),(1116,132505111175335),(1117,9150670557827942449320),(1118,12765709900643585114141),(1119,4722861930509863485462),(1120,869297544702107818),(1121,9298244509318241714380),(1122,132505715417264),(1123,16108044399),(1124,136353803935833),(1126,1062970466459623539),(1127,3383667),(1128,2596457949339478421835846236176416),(1129,1835103),(1130,309517654766519300482801418300),(1131,3121529),(1132,287236849347507371761057022026),(1133,234211372563513350),(1134,113643749955256794804297784),(1135,1108019665061101798),(1136,855786745484230717),(1137,1697920838911410226),(1138,114852675792889122835365948),(1139,869299193499615289),(1140,139104060407925),(1141,76473265962754263198695580),(1142,1139544862318485724),(1143,16712130787),(1145,1117027414004408500),(1146,999920078253867165),(1147,1139532766213980317),(1148,8191322758109338321049),(1149,503678055741797534969359088695665734017122),(1150,139102986403957),(1151,9335169527061367455956),(1152,7121298999747462693033),(1153,132506722107441),(1154,1139545411738575036),(1155,13873054995715153657912),(1156,3320792277422894022699),(1157,1112512817717248160),(1159,5801001905668999364676320917454858),(1160,9335174018564823195835),(1161,7383693401798483623816631249633354),(1162,11437733460926311882774),(1163,1108013067185963209),(1164,626471111014315095569698889819),(1165,1139540462862344379),(1166,8486502190685173137608),(1167,3449191),(1168,1013431426891808968),(1169,999917328736534729),(1170,120410751983816),(1171,1967626492090138453476072908783645),(1172,9150670557827942711496),(1173,1013429227600117964),(1174,123709622509772),(1175,136904298930380),(1176,26901698904263237090770984),(1177,121510196510920),(1178,76171514222288910174322900),(1179,999920078253801627),(1180,122060556427466),(1181,106115690586135),(1184,75264709168105197135397064),(1185,9076843046387410452648),(1186,9187573055923462799573),(1187,8965973406568661991578),(1188,188590712288678423630441807407417678668200179795681342),(1189,139104060383445),(1190,42041784871398177453404349814889185342),(1191,100065759207481),(1192,1108019665059995731),(1193,74961702828338959242297505),(1195,1058467972921295046),(1196,1058469622188769351),(1197,1139544861244612796),(1198,1121531563521802409),(1199,968389382096019606),(1200,1098981119925919835),(1202,999920078253408339),(1203,106390194929471084095537181),(1204,10551929457416452915225),(1205,2842911),(1206,123709957972125),(1207,14020376746725965922396),(1208,316949224343240765649289986104),(1209,2596457950851484449261100640747576),(1210,316945899096188491924547026976),(1211,181856112844171498304298483432618419537317258106224665),(1212,37782990583552574948458558),(1213,16577749207),(1215,1873567821113049150),(1216,41211057896759131286836115244764938423),(1217,42041866005991375676096305720507080904),(1218,9298244509318241820880),(1219,16510599231),(1220,9335115453619940073563),(1221,1085497268139204777),(1222,13356005721448725102666),(1223,1121528813870252208),(1224,21944680454),(1225,7121298999747529646233),(1226,1139540461519380513),(1227,27506272503542194532073478),(1228,1121530463204991160),(1229,123709622419609),(1230,511837853857498581910317588311912999026713),(1231,135254829916343),(1232,284751599282078759056482598952),(1233,57494222599009442308622323429696831579),(1234,7018315433057865028918586110607451),(1235,1085495618804547761),(1237,133602945163322),(1240,123705863905343),(1242,85768417058849),(1243,9076798002144061472851),(1244,72844791241294118549987361),(1245,9113777054284877471904),(1246,855787295240044602),(1247,1085494518957662409),(1249,118207634219041),(1250,74962514593176688348758216),(1251,8486502192335044608202),(1252,1826912),(1254,1099008057960800347),(1255,103915459182620),(1256,10469777441),(1257,1121515618656067617),(1259,139100905775168),(1260,8966203116541158547657),(1261,132506990485703),(1262,1491007),(1264,12214525975),(1265,132506990485680),(1266,8966203117640938741975),(1268,75264709168105747360973009),(1269,135254829965499),(1270,1085471975344447521),(1271,76171477315286115515269330),(1272,1094504467595583690),(1273,1139544311555875029),(1275,9076838537839309938898),(1276,105015642169377),(1277,74357461157846844609732758),(1278,71032878404550149388476616),(1279,74357904059850248068456616),(1280,16308920383),(1281,3514715),(1282,855787294703173690),(1283,12617996333166656897079),(1284,15237433991633413226551),(1285,7121289990347439136791),(1286,98967926177959),(1287,133604824416456),(1288,1288114711887855648),(1289,106114953126060),(1290,1067476821644869837),(1292,1139516821281841324),(1293,626472924587570513300036092061),(1294,4126103406558410729642448275935186909336846393),(1295,1004406082808586273),(1296,135254828859446),(1297,16980090943),(1298,9334921797190722183191),(1299,129207717552333),(1300,14020628948305098670172),(1301,1108019113089736803),(1302,76171477328801312108347602),(1304,96721149695389479635124256),(1305,132503030210593),(1306,1085496717980950733),(1307,15435948139),(1308,74660061660207121358069817),(1309,10552217705386803986458),(1311,1085495067504549921),(1312,1085481866452803617),(1314,9298276039463637147858),(1315,74357904082392438011519186),(1316,8892186430821565734945),(1317,58490920345724818547586274612822638672),(1318,7504778790200465546214546518671432),(1319,1139543212648366281),(1320,7139950454745596119966080438091864),(1321,174245343403998906085319769300848853106747),(1322,1108013067185963079),(1323,427435531563078745526691119666257457545275),(1326,1094503917638443206),(1327,5111781311830805532668081095794900),(1328,1058452027854921882),(1329,1135041812513849533),(1330,999920078253408331),(1332,121510733349021),(1333,1121523866067730549),(1335,2776757234015849872402599099818364144502571070),(1336,9187347847901661814960),(1339,75264598447103960252399832),(1340,9187523510829668040895),(1343,136903762043084),(1345,9187586561224451104966),(1347,136903761952921),(1349,76171514204273961841959128),(1351,76171514222288910778302665),(1352,76171514204268463277113545),(1353,9335110942323731308635),(1355,7261652348472178280226506515767400),(1358,9076798003793396162758),(1359,75264524642109967765799095),(1360,9335174032859749343413),(1361,104466222637226),(1364,7505118026275668675336638460485714),(1366,1139547611365474472),(1368,15101239424),(1369,9335151509363248922781),(1370,125733008043305150890836048),(1371,871582634144979211812594221144),(1373,9335174031210683523272),(1374,9298244509318174679241),(1375,9335151471971598573659),(1376,1085497816082972840),(1377,37636488537684696187572515450371139976242074976336),(1379,1121530463943016603),(1381,1121498023584923801),(1382,1139544862318100653),(1383,626472924513770006961640448033),(1384,76473745663681217957617864),(1385,869297544769175725),(1386,53174921157664960959330502122622353456),(1387,102262970490909),(1390,708168805934845900425009807392),(1392,8929282595799315357807),(1393,10552375331375708356640),(1394,86445317405897649860100128),(1403,136904903041135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1240926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf443ba80791369 0xd741fc830f1276 0x13bc13c828506b2 0x1b0442187870c3a) (w 0x25d43f988250e86 0x11ec3bf8781118e 0x1a401e80388a1b 0x1dd44ce80950eba)) (q (w 0x214c34a88170faa 0x1b64193819b032e 0x10f413b80db0dc2 0x122427780f30952) (w 0x2ada0cbc61d091e 0x222c2f6819b89d6 0x124410a85c70e6a 0x14963c388c30afa))) (q (q (w 0x28421e88190dc1 0xf4403480790eca 0x9dc193852507f2 0xadc2868197050a) (w 0x119c3bb847b05c2 0xfe43c341978f06 0x15142e3857d119a 0x22cc47242e18922)) (q (w 0x14361fc8a690f0e 0x1dd428682dd0799 0x106c1ac893b061e 0x1874170848904f2) (w 0x222c3ea88c705f2 0x1b5c36c887f0fe6 0x65c174843b0daa 0xc8c3bb88c908f6)))) (q (q (q (w 0x119c00e87850ef6 0x203a0cbc783003e 0x1f9c21e4323854a 0x24353827e88f7) (w 0xbac2bf847f0cba 0x19340a7849305da 0x218448f877d0f02 0x270c187836e8a1b)) (q (w 0xdbe17382ad077a 0x149613c8a4108f9 0x14a63be852306de 0x11644ba843b0a1a) (w 0x209450187f30daa 0x1df42918861123e 0x193229cc34f0f0a 0x1e0c3be845903ea))) (q (q (w 0x28ec1b541f586e2 0x134c18783bb0aa7 0x24a42e184eb0ab2 0xa840fa85290cce) (w 0x11643bc853906e2 0x247c4128a030c86 0x25fc37f88610e4a 0x1e0c3c2877d0a46)) (q (w 0xadc1cc84f883eb 0xeee052875d05ce 0x25d421d850d0a4a 0x247c3f986d508b2) (w 0x1e143be852310c2 0xbac32e44f9869e 0x170c201450d8d4e 0xdc42b0830f0ab2))))) (q (q (q (q (w 0x11640fa83b509f2 0x148c4308725123e 0x7d63c187850efa 0x150c24983010f01) (w 0xba421d843f06e2 0x1b5422c834f03ea 0x148c430891f0fe6 0x7d63c187850efa)) (q (w 0x13c429e810d09a9 0x11fc35080e3018a 0xbac2bf85810b9a 0x1e040a7849305da) (w 0x1fcc399871508b2 0x25fc37f8861123e 0x134a201c77d0a46 0x1dfc17382ad0336))) (q (q (w 0x1a620cdc43b05d2 0x134c26a82c30026 0x124424c854909d6 0xd7423e8313000a) (w 0x66c13c848306b2 0x232421d82e90806 0x1b5422c81f50eee 0x247c41286c10fe6)) (q (w 0x148c4bf86ff10c2 0x1e0c3bf87850efa 0x10fc286827e800b 0x7c0cb80048337) (w 0x332002c01d0ef6 0x4bc50c401f843a 0x6a40cbc26504c2 0x29c3c385cd0eea)))) (q (q (q (w 0x25d42be87330136 0x124c3de814f0fe6 0x1de20fac77d0f02 0x88400f421d85ea) (w 0x27141398410803f 0x1d7428188ed1472 0x15ec2be81b30f0e 0x1dc43c285c70b9a)) (q (w 0x15f410a44998b7e 0x1264248883d0f0e 0x13e63c286d90faa 0x1f5424c84910289) (w 0x1e1c2be85f10e92 0x26e44dd81f9003e 0x294053875d0eea 0xbd427c843d0136))) (q (q (w 0x5e430c87850ef6 0x145c3c342f592f6 0x7d418082f48933 0x743c286190b76) (w 0xbd6002877b0f06 0x58c27cc1b1073d 0x15f42f885ed0b92 0x186405e81968a1b)) (q (w 0x145e0d487a5032f 0x72400f86af0199 0x18f2292c197039e 0x1dd412781270252) (w 0x10fc17586a30a4a 0x26c21c8890824f 0x160409345298c32 0x14a428b85c90af6)))))) (q (q (q (q (q (w 0x1ccc3a1850d0f0e 0x1fcc34686d50e2a 0xe0c1c385bf0ee2 0x124c3de83890eba) (w 0x49e2dd877d0f02 0x13f40fc82c91495 0x1b543a185f10bda 0xb7449442c98a4e)) (q (w 0xef418783690506 0x138c15e877900a6 0x17b427e84eb058a 0x1e142be85270982) (w 0x1436036809489fb 0x14e651c87650142 0x1dc2a1c50d0ec9 0x26ea01cc03d0072))) (q (q (w 0x82c10680cd0602 0x26c05389b90eea 0x1dcc14182770072 0xc3c09e814106d2) (w 0x11ac02085590ab6 0x1dc429c85c908e2 0x5e42dd877d0b7e 0x233c43787c112f6)) (q (w 0x13042be82c90fe6 0x1d243ea821d0c32 0x15f4164884b09fa 0x25ec30c87850f0e) (w 0x271201cc4c10b76 0x23aa01ec28305ba 0x1dcc3d28a390422 0x157423581410b92)))) (q (q (q (w 0x1df42df877111b2 0x1b243ea87250b76 0x41a10ec779077a 0x180441d83410432) (w 0x25fc10e857b119a 0xda418783bd113e 0x1de41568053007a 0x140c0f484e509c6)) (q (w 0xe0c1c383710072 0x49c0bc83890eba 0x1e0c00e878505ea 0xe6002897b0ef6) (w 0x7c0fc88e50f0d 0x1d743ba89bb1492 0x26c05280a705d2 0x18640fa89750876))) (q (q (w 0x1fcc3a186d50b76 0x24294819a807b 0x124c421847f0f0e 0x11641a787810c9a) (w 0x1fcc3a187150daa 0xe0c1c38861123e 0x148c01e83890eba 0x11fa093c5bb0efa)) (q (w 0x2682068c49b01a2 0x17b42ad84f509e6 0x5fc2e4419b8afa 0x8440f7417f88fe) (w 0x135412780fd0eea 0x15242a784eb024a 0x7a630c843f05d2 0x29c52482110ee9))))) (q (q (q (q (w 0x5fc24885c503d2 0x156c09e81410ee6 0x1ccc36a868d0c32 0xe243ae897f0dfe) (w 0x3440cd8787024e 0xf41c38383123e 0x1fcc3a188610e4a 0x16ec3be84590a46)) (q (w 0xb9a0bfc5bf0ee2 0x13dc26982ad0602 0x9fc353865d0cb2 0x11f423f82790012) (w 0x3440bf85810b86 0xf41c38383024e 0x21844bf891f0dfe 0xe43bf852308b2))) (q (q (w 0x16fc2dd87710efa 0x743c2877b069e 0x1d9201cc0050f06 0xc3c05083d700f2) (w 0xba4173827906b2 0x1b043bc843b057a 0x20941fe89750daa 0x235c2e3403d8fe6)) (q (w 0x110c295852d0bda 0x211435f40d18afa 0x172a093c7550e76 0x1e1c36c87d50a2e) (w 0x1dc4093875d01a2 0x1e0401e87bd0b7a 0x1401c87771192 0x1dec3c1801d0f0a)))) (q (q (q (w 0xb9c14283f8824f 0x52c3bc82bd05f6 0x171c399887f1096 0x49c21d82e90a5a) (w 0x1e1c29087bd0982 0x1e043bb803d01a2 0x743c280391192 0x622093c77b0f06)) (q (w 0x1240d9818b0aaa 0x1b5443f86e10cfe 0x1004111860282ff 0x14941d8418b8eca) (w 0x5fc3ae82df0337 0x1e0c3c286e1102e 0x1dec00e80390eee 0x143de85bd0ee2))) (q (q (w 0xc5c39f41e98af6 0x2940cd875c83eb 0x49c2bd81e9087a 0x1e0401e80d10f0e) (w 0x1ddc00287830f0a 0x1dec00e80391192 0x20f424c8548807b 0x10ec2e382e90922)) (q (w 0x49e36a87330e86 0x18f423284690d35 0x4540b182bd09c6 0x17b42f8877909d6) (w 0x222c29384c10426 0x172c2e380eb0dae 0x3ae3c186d90faa 0x2be1fc80af11d9))))))) (q (q (q (q (q (q (w 0xc5c0a5846b0ab1 0xbe413b80af0ef2 0x3ac3c3883d05e6 0x1b643ea85c70922) (w 0x233c425887f0982 0x27b2057c783024e 0x29c3ba83030f56 0x1de415e80a50eba)) (q (w 0x7d4075c09b0c32 0x2bc21e843b05d2 0x2be3c181270fe6 0xef208ac2ad0629) (w 0x130418b814b071e 0x19d2093c84b10fe 0xaf41fc82f901d6 0x205c43f81270ef2))) (q (q (w 0x140c3c186e10daa 0x3e411289d081d7 0x10ec174883d0a9a 0x23b430080eb087a) (w 0x15ec2be87870a06 0x1e0c3c2803d015e 0xe44648777000a 0x65a01ec77b003a)) (q (w 0x7ec3b940af90d2 0x42c05783b081d7 0x1a8424f8581018a 0x145c46e85cd0b96) (w 0xbac17687870b7a 0x10ec421875d0806 0x1b543998743014a 0x1e0446387f312ea)))) (q (q (q (w 0xa4c20d419b8efe 0x156c37b87710302 0x130c27983330b7a 0x171c2e582770efa) (w 0xbcc17c85230bda 0x1fcc44587d505d2 0x1b5c36c8215119e 0x7a62be85270daa)) (q (w 0x18642f881f91371 0x26141ff41fb8136 0x1f542e384911186 0x2943ae81fb0e92) (w 0x7ee3c187870afa 0x1de418b873f0305 0x10f421d82e903f6 0x1dfc3c3857d03d2))) (q (q (w 0x7a63c187770336 0x7ee1ac82791439 0x24c03580691409 0x7c4c98765009a) (w 0x153c28881370212 0x22a41e8406b8a92 0x186403582f907f2 0x1e940cb875c8433)) (q (w 0x172c3aa81978352 0x16f43b886d90faa 0x1b543f985230efa 0xa4c2e6421d8efe) (w 0x157c3198181111e 0x1c26682af0562 0xc5c1ac835b077a 0xb2600f86028303))))) (q (q (q (q (w 0xb7e25484ab07f2 0xb7c10c830f140d 0x16f43b881a90f4a 0x1ac09b883e85bf) (w 0x1444092824f0eea 0x157a035c5490a9e 0x76c18782f5899e 0x1dcc0e781410432)) (q (w 0x92c3ba8211003e 0xbe41fc860303f2 0xb7c2e6849100d6 0x1df42de87710c32) (w 0x7a035c77f0a46 0x1e9413082199376 0x173216fc6190352 0xb7e04d82df1482))) (q (q (w 0xb7a1c1c9d70ec9 0x6043bc806b0602 0x15ec2bf817f0eba 0x1df42de8771043a) (w 0x233c3f987d50a46 0x205c322887f1096 0x1b8436a86d90d2a 0xc0a035c19b0efe)) (q (w 0x5fe1d886190432 0x26c05282e90eba 0x7a4035843d0876 0x1e143c1803d0336) (w 0xe44648777000a 0x2692002c77b003a 0x1ef43f9401d8016 0x12b414287da8073)))) (q (q (q (w 0x1de41de830f0032 0x1ef428e82ad057a 0x1b5442580050fe6 0xdbc1418740807b) (w 0x606141801880d7 0x1ac3bc83bb0656 0x1aa43de88251406 0xba421e800513a6)) (q (w 0x66e3bd803d0876 0x1a1a0f4c2850d0d 0xae40f48a5d095a 0xec3b242198a3a) (w 0x26c0e980a100ce 0xb7e1d8800d0752 0x6436583038eba 0xe3e21e81d9061e))) (q (q (w 0xaf405283030515 0x66c3bb838f0ef2 0xba410c87bd087a 0x143bd803d0876) (w 0x66e0e280da807b 0xef2181c1250a79 0x9aa1c7c98d12a2 0x44431e86fb0e5e)) (q (w 0x59c29d853f01d2 0xff6197856e84d7 0x2dc130440188c6 0x18743f684728807) (w 0x110e0e282608837 0x294354839b0eb9 0x1a84396858a88d7 0x17b42bd83fc88e3)))))) (q (q (q (q (q (w 0x11ac23187f30e86 0x1e043bf84ed118e 0x11ce4fc861c87fb 0x59c2388339140d) (w 0x20943a186c10bda 0x11cc3b886f30fe6 0x1e043bf84ed118e 0x17b42bd881e8673)) (q (w 0xff419c87768933 0x10f421d82eb05da 0x1e1c01e88c70ffa 0x1e0400285510ef6) (w 0x118440f403d8f0a 0x1b5401c83398b22 0x17844ae86e48073 0xc3c15c80f687fb))) (q (q (w 0x2aec00c82770ef2 0xe6c1d483a10eee 0x294174875d07fa 0x187401c843d0876) (w 0xcbc01f40398b22 0x11ac370881701ef 0xe42c884010ef6 0x1dec0028785007a)) (q (w 0x10f423584008987 0xf401c85910986 0x10063bd80050f0a 0x1fca235c9eb0761) (w 0x130e36a8039118e 0x2094321804d01dd 0x11cc3b88039118e 0x130c21e846b0ee6)))) (q (q (q (w 0x2840c582408073 0x11cc23580390ef2 0x130c21e85910c3a 0x1e1401e84010eee) (w 0xda01cc0050ef6 0xa242308a5d0646 0x10ec174836e806f 0x209401ec6d51406)) (q (w 0xdc463870f0fe6 0x1401c87870b82 0x10ea01bc2890ef6 0x25d436a83bb05d2) (w 0x291446380ef8fe6 0xa2401b87790656 0xe42e080050ef6 0x10ec2958498806f))) (q (q (w 0x212c0ec86d70e86 0x268c230830f113e 0x1e1c3bb8781148a 0x9e4025835c8317) (w 0xac4173863b0647 0x15ec351838f055a 0x17b417482eb05da 0x1b0450186ff0876)) (q (w 0x25fc18886d50e86 0x13b40ec87f3104a 0x1e040c5877f118e 0x14720c5c7770f0e) (w 0xacc129438f857a 0x223c34b86ab08ba 0x17b417582ed0b0e 0x1b543a186ff0876))))) (q (q (q (q (w 0x231c27687f312fe 0x62c3bc838f0efe 0x1e042a88469006e 0x1401c87870b82) (w 0x39c09540378ef6 0x13b4122853d0222 0x1ac335877f0de6 0xba417582ed0d46)) (q (w 0x1ccc501843b0b9a 0x20942c386d50e2a 0x1ef4387814f0fe6 0x1ae3c0877d0926) (w 0x9c413980790829 0xaf400c880d07ae 0x15ec0a7418b8656 0xcac0c584630ade))) (q (q (w 0xe43c3806b0ef2 0x1ae01b877b000a 0x3142f981110a79 0x11fc35080e3073e) (w 0x173422b82eb05da 0x1d0c48f856f0876 0x162436a87150e66 0x218418783110af6)) (q (w 0x1ef40ec814f0fe6 0x3163c0877d0926 0xbac17382790639 0x1b54360843b05d2) (w 0x53c3f988250b0e 0x1de415e87bd0f02 0x39c31e40e38aa2 0x1a8c29e85cd0222)))) (q (q (q (w 0x1c5439982eb05da 0x1bcc21885890b0e 0x1dfc276814f0fe6 0x1ac3bb80c501c6) (w 0xdc3be87bd0926 0x1e04002877b0f0e 0xcbc52340378072 0x1e9c4d5857280d7)) (q (w 0x209401e8974818b 0xf6144877b0fe6 0x231c01e80ef0ef1 0x143bd828900d6) (w 0x1f6c142801c807b 0x3be2bd85c70922 0x1b6442587d5103e 0x7a2122c4610daa))) (q (q (w 0x18742778285004a 0x962308245087a 0xac41738323132d 0x163429984d3055a) (w 0x9bc34b872b08ba 0xba417582ed111e 0x1ccc36086ff0876 0x20944bf83110daa)) (q (w 0x1dfc46381d90fe6 0x179c3c08551004a 0xb9a012c77708d2 0x1adc1428a5d054a) (w 0x7a623082bd0576 0x1e9411887510b99 0x1dd409e81530ee2 0x9163d2824e8463)))))))) (q (q (q (q (q (q (q (w 0xcc405088f70ec9 0x1ff415dc43d0567 0x1de40f488c7063b 0xe43bd803d004a) (w 0xf02012c005006e 0x193403a84570da2 0x15ec501836f04f2 0x11ac3b9814f104a)) (q (w 0x1ff421e843b05d2 0x164089403d8f7a 0x1ae426082bd04f2 0x15ec2b7845708c6) (w 0x1b643df87d50e32 0x1ef43c085510daa 0xcac2f382bb0efa 0x44e097886880b3))) (q (q (w 0xf601e80590ef1 0x1d44128a030785 0x29c3ba89eb0ee6 0x193202cc2e7055a) (w 0xc3c15dc14f1456 0xba402c827903b2 0x1ef43fe843d0876 0x1de201ec03d0eee)) (q (w 0x943de803d063a 0x143bd8039006e 0x59c1758470804b 0x6201bc5ed04d6) (w 0xef452e830f095a 0x1c543a180368073 0x1dfc27686f30fe6 0x11a43c085510432)))) (q (q (q (w 0x1aa43bb837306ee 0xde1b887850f0e 0x1e1401b8219118d 0x59c19e8470806f) (w 0x17cc2f682eb007b 0xdc3de87fc80b3 0x9ae3bd8005004a 0xf62f9803d0bd9)) (q (w 0x606197818106cd 0x941b880050eee 0xc8e4bc8778863b 0xd4417382ad057a) (w 0x1ba422f847d04f2 0xbac01e86a10a66 0xdcc1bb84c105d2 0x9dc156891c87af))) (q (q (w 0x64187832912f2 0x62200c7bd05be 0x10043bc833105be 0x1d0c48f83d7087e) (w 0x1e042a887f310c2 0xd3c3de877d0f0a 0x9ac18e837b0eba 0x140128787006e)) (q (w 0x44432d426b8ef6 0x14ec29f872b092e 0xcf40b382eb0b16 0x1d0c24a85ed007a) (w 0x13b43f986f30e2a 0x1df43de826b0efe 0x15443bd8787006e 0xde0128781000a))))) (q (q (q (q (w 0x15cc0ab81550481 0x280c57283bd061e 0xaf43bc88250c86 0xa7c15282e7055a) (w 0x187419c87bd1282 0x16442ee877b07fa 0x941b88005006e 0xdc435441558f0a)) (q (w 0x35a135c02502cf 0x5740c48187009e 0x1a84351863d0cc6 0x10e417581290496) (w 0x1c54561863f0a7a 0x1fcc43084770d1a 0xddc2ee84910352 0x1dc40e9877506e6))) (q (q (w 0x734066810b038e 0x25742f0837b0eba 0x9ac3bb80d786e2 0x943c0877b08d2) (w 0x1e1400280370b22 0x55446f8155118e 0x143c280370b22 0x4a61ce8774806f)) (q (w 0x55623f800904fd 0xe243ae832f0f8d 0xdc1b885c11192 0x96002877b004a) (w 0x1b3401bc2d10a91 0xb9a0aec2f3094e 0x61e15c801906c2 0x1dfc135c5230fe5)))) (q (q (q (w 0x10f436a818705bf 0xbcc0ae80a50efa 0xe6c53f83970eba 0x6a448a848c82bb) (w 0x164c1ae899904f2 0x1ddc3ae83ad0092 0xc7619f80188093 0x1f6c0bc828504ee)) (q (w 0x63c2b9433988c2 0x164c19f87711332 0x1b8433f83ad0092 0xbba0c7c6d510fe) (w 0x152427585f30836 0x63c1d0827705e6 0x1b8436b88171116 0x1dec0ae8777087a))) (q (q (w 0x940028683094e 0x63c1808a3e831f 0x143c38339157a 0x63e01284a70ef6) (w 0x136c1cbc4eb0931 0xbe425889c70a92 0xbcc15c82e6873b 0xcfc1ac827704f2)) (q (w 0x222c1ce8019061e 0x1ddc36a86d710fe 0x1d740a489c6873b 0xe7421d86cb05d2) (w 0x175c40f41498eee 0x9dc4e382d10a92 0x1d741d083a90602 0x118c2918975014a)))))) (q (q (q (q (q (w 0x1df40ae81490efe 0x57617987f48293 0x143bd818f0291 0xc1a0a4c787004a) (w 0x129c0bb89f70aca 0xbe425888c2831f 0xbe4491439d84ee 0x270c197836a87af)) (q (w 0x1dfc291897507fb 0x1dec0c7877d0302 0x10060a48025000a 0x27f220ac4a714ed) (w 0x1654347443184e2 0x1dda21cc5dd0bc6 0x1de441b8775059a 0x1adc13b830f0a9a))) (q (q (w 0x12c425980190016 0xc0420a84310872 0x165407a8ac0859b 0x178c2a4854f1186) (w 0x2ada22ec4a702ee 0x11c6138828b05a2 0xa2c15f83250add 0x11ce1ce82730b26)) (q (w 0x148c3f986d508e2 0x1dfc22e877d08c6 0x28dc3f94471859a 0xe7436a894508ef) (w 0x11c417482f30876 0x52420082cd0efe 0x52601280050ef6 0x1324187832b0645)))) (q (q (q (w 0x9e4011847d06d6 0xc6a166c52305ce 0xadc3bc83bd066a 0x152424882cd055a) (w 0x10fc14a803d09d6 0x1d0c36a834f0aa2 0x209450186430fe6 0x1df42918861123e)) (q (w 0xdc40c0877f031e 0xdc41fe82c10f0a 0xdac0178574852b 0xb361ce83210b26) (w 0x6042318787052a 0xa563c28371031e 0x118c14a82f30599 0xdc43c2818f0302))) (q (q (w 0x1a54519824e831f 0x17843ba86cf0352 0xab40928837077a 0xc3c2a687790b26) (w 0x2c35b82770516 0x10e425884b30032 0x1dca127c4150862 0x34c31d429580ea)) (q (w 0x17c420d877100e6 0x1244240881f0af6 0xef41e1854906a2 0x1a8c3bc82ad05a2) (w 0x9c416085f50516 0x148c3bb837306ee 0x280c48f84730efa 0x1fcc41288610e86))))) (q (q (q (q (w 0x11743be84630a46 0x63c3c3824f0efe 0x524180878506e2 0x943c280050ef6) (w 0x944349877481a7 0x1534300812503f2 0x1d74179850f014a 0x5261b8839b14fe)) (q (w 0x63e4a6843111bd 0x140c0b2894b04ed 0x1dd43e786e0849f 0x6a412a80a50d96) (w 0xea42ef81250eba 0x153a128c4b1118a 0x334253899901ea 0x15bc288816b08c6))) (q (q (w 0xcfc4a586030ae6 0x63c1278277068a 0x164430e814906e2 0x5243bb82510602) (w 0x1fca0a4c61d0b22 0x16442ee818115ee 0x23b41a0801884a3 0xafc568856e84ab)) (q (w 0xa2c13b825508c6 0x192a166c591031e 0x9dc3a2825508c6 0x12c40bb82f313d2) (w 0x1b5212ac5910bba 0x5dc21e82cd04a2 0x12c42f0895d159e 0x52412a85910bba)))) (q (q (q (w 0x153408e860084a3 0x5a428780cd059b 0x118c4f9857104ee 0x5dc4ae85e10302) (w 0x9542c885dd0962 0x33428882cc82d3 0x1ddc1bd875d039a 0x257412a825102d2)) (q (w 0x34c2c881490bc2 0x94002877b0f0a 0x14c19786de81a7 0x5a615f86cc8293) (w 0xcac44f836f0ef1 0x28b44bf897506c2 0x5243be84630a46 0x9d40c383b30efe))) (q (q (w 0x1704002877b04e2 0x1de20a4c37101a6 0x62c4f289d9134a 0x5a4195803e830f) (w 0xc8400c403f830e 0xab4013418784ee 0x1de40c3829d05ce 0xe643ae80a50316)) (q (w 0x148c4ba40278ef6 0x1df4013818b8efe 0x1b5440b884b007e 0x1d74052843d0dc2) (w 0x143bd81490732 0x9b2013c371004a 0x4f436f804100ae 0x19fc2b7857308c6))))))) (q (q (q (q (q (q (w 0x1b843ae8321068e 0x10ec1cc8277030e 0x9c17482f305f2 0x34c01280050ef6) (w 0x9d41d5402786e2 0xed4456403f84e2 0x15bc2b98a450e06 0x17041a38345067e)) (q (w 0x52441483aa8293 0xfc3bb8025000a 0x21fc06985c1004e 0xdc43bd843d0daa) (w 0x28b426d85488293 0xc3c00c8273054e 0xdc415e87790e7e 0x5243be89c70316))) (q (q (w 0x143bd843d0daa 0x9c3bb8371004a 0xeaa0a4c0d30b82 0x291419c833f054e) (w 0x1214409889a84a3 0xd1419f85730ade 0x2af41d542cd868e 0xfc12888c3059a)) (q (w 0x94618e83aa807f 0x224a166c2a7147d 0xeac1288347067e 0x1dec0a4803f059a) (w 0x34c2e08025000a 0x8ec1184027804e 0x52649d87a6807f 0x5260a486810ee9)))) (q (q (q (w 0x106c118c68b0ee1 0xb361e88a5700d2 0x4f416681490ef1 0x18a0a4c61d0ae6) (w 0x54c11d87710f4a 0x4f430e81490ee6 0x131c0ed41498ae6 0x9a0ffc1ff0be6)) (q (w 0x226a013c0250602 0x24a2166c2710506 0x25fc44585c1072e 0x1b54231843f05d2) (w 0x6043bf85230fe6 0x215a18dc6a90efa 0xff418d431d85a2 0x1ee444d431b8f0e))) (q (q (w 0xc6c13882f90506 0x5e450741818302 0xc6e494801908c2 0xc8e2e083010016) (w 0x1dd419ac93b012d 0x4f401f877303fe 0x187410a857b0ae6 0x1b84322867f102e)) (q (w 0x1b643ea86d71116 0x10f43c3877f12ea 0x5242428984807f 0x1e1c10a857b0ade) (w 0x1b84322867f102e 0x19d201fc03f087a 0x1cfc3bc8325124a 0x205c43f803f061e))))) (q (q (q (q (w 0xfe21e86e10daa 0x29a403c8123010d 0xb4401d889b0a36 0x4ec050854d0eca) (w 0x21e17380a70eea 0x21fc0a4c04d06b9 0x28a20ffc2790daa 0x13ac35d856f1116)) (q (w 0x51455b835d090a 0x230a19cc2791276 0xce41d84037806e 0x27e43b8878703fe) (w 0x7e413341ff8c3a 0x17342f981a90673 0x4ec55b849109d6 0x1b6439983b1028a))) (q (q (w 0x1aec43c887f1116 0x9e40ff830f06b2 0x26c052875d010e 0x17044648777007e) (w 0x24a201fc7870646 0xfc043c28b063a 0x15ca01fc3230b82 0x26ac3b841ff8af6)) (q (w 0xfe180803e863b 0x1de403a804d1441 0xb9c15e8095012e 0x1dc420d824c8647) (w 0xd743e8804d024a 0xd061398279053e 0x1dd41a083230315 0x1874414877d066a)))) (q (q (q (w 0x205c34a82f90f0e 0x10f436a887f0dc2 0x12a448b418b8b82 0x251c3b8434188c2) (w 0x25c415804d0ee6 0x7de0ab81f686bb 0x1dda1b5c3311135 0xfc2e088c90316)) (q (w 0x25ac04c418b8302 0x24ec3b980750786 0xaf43ba87790476 0xdbe17380a7055a) (w 0xdbc14f8a330fa1 0x28b21b7c2f904e6 0x230c231829f06d6 0x1d74006874f06de))) (q (q (w 0x9cc138861d014a 0x1ddc01f818b05f2 0x143bd80270302 0x3606985c1004a) (w 0x1b8440b80230fb9 0x9da013c13f087a 0xfe287846313e6 0x9c14489290016)) (q (w 0x9b43ae40278b82 0x1b7c1cc80410332 0x15cc231813d13ee 0x165c19089f30cfe) (w 0x10fc13b81870dc2 0x187401382e905e6 0x606281831a804f 0x23242878305031d)))))) (q (q (q (q (q (w 0x128c1e841878b82 0x226c19283f90317 0x180a0ccc2770b2e 0x7e43b2826d881a) (w 0x4943b9824d124e 0x118c242854f02ae 0xd64187856f0ae6 0x9dc2cb819904f2)) (q (w 0xcd43ba8181030e 0x205c34a87770c3a 0x1f5436a887f0dc2 0x9c464843d0db2) (w 0x1f7a013c3010b82 0xfc4944157865e 0xc040c081570512 0x226c2878994807f))) (q (q (w 0x269a0c3c3010566 0x15242a689290b32 0x2324180850f031e 0x1d940b5826c831f) (w 0x144409c80a1019a 0x15bc24285490a9e 0x15bc23185970ae6 0x63c13b85970652)) (q (w 0xc040c0803f030e 0x170401380a50eba 0x93c195889a804f 0x205c011836d12be) (w 0xa0c09f843d0dc2 0x9c17c82710c3a 0x3342cc80d48047 0x152424685111172)))) (q (q (q (w 0x1b5423b803f8952 0x226c198877f05f2 0x1b8440b82710646 0x232401382f9087a) (w 0x35601187770b82 0xa7c3be883d05bd 0x10f436a80d5050a 0xbe42e080231192)) (q (w 0x140c4f14023804e 0xacc3ba889b0276 0x35617c8271014e 0x8c06a829f147d) (w 0x34c006802705f2 0x36002877b004a 0x4940d482650f49 0x1c54399853d0b9a))) (q (q (w 0xc0a011c4ed0fe6 0x1e940d88265073e 0x1ccc14685cd0352 0xc4400c85890e2a) (w 0x764187814f0fe6 0x26c011877f01c6 0x1e043de849312ea 0x1de2011c77d0ee2)) (q (w 0x138c35b82ad077a 0x2c187856b02f2 0xba455a40258032 0x2c0128929113e) (w 0x16b42db88c90b6a 0x10ec1748086804b 0x1dfc29187f30daa 0x1e1c011877d004a))))) (q (q (q (q (w 0x1ddc2d688c90f0a 0x18642dc85b50b6e 0x9740b98066804b 0x6a40d9875d0a6e) (w 0xa9c15480cd0b9a 0x152409b81310922 0x137c1ae402793c6 0x1dd2033c2bd0ef2)) (q (w 0x278c0138125048a 0x1de43f7806900ce 0x1dc417382ad057a 0x1e1c011802505f2) (w 0x16e42da87770f0a 0x1b8440b86950c32 0x1b643ea86d51096 0x16b42db88c9087a))) (q (q (w 0x19e3bd8005001a 0x21fc03382790291 0x23243b8843d0daa 0x16e42db87770b5a) (w 0x19e3bd8005001a 0x18642b3850713d9 0x1e143c3802300ce 0x16dc3bb85ad1192)) (q (w 0x3430c85b90b6a 0x239a033c77b000a 0x159c2e687750a8e 0x1fcc04d8733014e) (w 0x230c291849112ea 0x9c417c80670efe 0x18643c38023004a 0x1ddc2da877d0b72)))) (q (q (q (w 0x1e143bd85b71192 0x8e002800d0b5a 0x17fc27182cf1265 0x6400585630ad6) (w 0x1dc40d98196804b 0x21e40585cc80cf 0x16dc46485b900ce 0x1df43c084930f7a)) (q (w 0x34e2d687850b6a 0x1f542e680270f49 0x1de437086d9102e 0x159c15e8491087a) (w 0x276c17c82e70a92 0x16d430c8503004a 0x23243bb85b90ee2 0x9e2d687850b6e))) (q (q (w 0x3560fc82110e0d 0x16b42db88c912e9 0x34c013877f0a46 0x5fa013c5b50efa) (w 0x26c052875d0602 0x3401180d3004e 0x52a002c77b000a 0x10f436a887f1096)) (q (w 0x1d0c2c1843e801b 0x227c42586950dae 0x8e4bc83bd0d9e 0x17b422b84eb09c5) (w 0x1b5c467888b0ab2 0x22941e040278daa 0x10fc17580550022 0x71c2f0857b004e))))))))) (q (q (q (q (q (q (q (w 0x8c156837306ee 0xdc4464837b0eba 0xc5c2608469001a 0x10b43bc842f0eee) (w 0x2d421f40118c2e 0x193c3e0889f0daa 0x1dc40268097117e 0x1de418b84690022)) (q (w 0x13042178777085a 0x8e03980548023 0x280c17580278782 0x1c444bc837706e6) (w 0x2d618b8975104a 0x1dec05a80110f79 0x1e0c3c3842d0ef2 0x1e04002842f0eee))) (q (q (w 0x186c0c640118982 0x13845298772816b 0x1e14464857d01a2 0x1df2068c777062e) (w 0xac40df888f0f92 0xdcc391891f05d6 0x1c444bc837106ee 0x231c4ba897f10c2)) (q (w 0x185c008877f08ce 0x1e040688777062e 0x10b43bc87870f06 0x1dec002861b085e) (w 0x1dd405a87648023 0x29405380a10eba 0x1e0406880110136 0x1de4217861b0ef6)))) (q (q (q (w 0x1e0c3c38005085a 0x157c33781428023 0x11d402685850006 0xd6c27585ed000e) (w 0x233c093888b06b2 0x1d436a86d710fe 0x10f4387800d00e6 0xe26083170832)) (q (w 0x24d42f185a10d1d 0x34630b84a702ee 0x15ec2f0895d1595 0x138c08d84eb0bda) (w 0x222c1de82ad09d2 0x34e36a86d71096 0x12c03982c30d61 0x212c04b8095077a))) (q (q (w 0x1d0c05640e38f82 0x34c21f80e30a4e 0xdec3ae80d108ca 0xc1b8837706e6) (w 0x10bc3bb83170982 0x10b43bc87870f06 0x119406940ad8c2e 0x2b4174843f002a)) (q (w 0xdc41bd8a8f0eba 0x185c3bd84c10006 0x1de43c183170f0e 0x142178777085a) (w 0x29541ac40038022 0x148c57b887f0efa 0xc5c21e870f0daa 0x129c09940158efe))))) (q (q (q (q (w 0xac439840ad8c2e 0x25e4391891f055e 0x1df4291897f10c2 0xdcc1bd875d015a) (w 0x119c00a837106ee 0x185c3bd80030efe 0x1de43c183170f0e 0x142178777085a)) (q (w 0x13342ac40038022 0x84c42588cf077a 0x23242be870f0306 0x1e1c3bd80030f0a) (w 0x10b43bc8783062e 0x44002842f0eee 0x2844e78a1e8007 0xc51980a713da))) (q (q (w 0x1430d877b0022 0xab417280388007 0x212c38787bd0a3a 0x1de43c3843d0daa) (w 0x9c1de4011885a 0x1ba422f847d06a2 0xbac01e86a10a66 0x1c4444f888b123e)) (q (w 0x1df43de897f10c2 0x441bb83730432 0x1e1c21787770982 0x1e042a8842d0ef2) (w 0x1d0c02c40118b82 0x25d41bb87f30e22 0x443bf88c709da 0x1e1c21787770b82)))) (q (q (q (w 0x1e042a8842d0ef2 0x1ef442589a28023 0x10f44ba86d5118e 0x1de421780111192) (w 0xd0400e4011885a 0x1dcc0a6868e802b 0x15ec3d385730bbe 0x13ac3ae85ed008e)) (q (w 0x12c421c85490752 0x1b8440b801905f2 0x1d7200ec6d71116 0x11c3b987711112) (w 0xd6c03a8041009a 0x21fc00e830f0832 0x9e3c3843d0daa 0x1dcc0f882c512dd))) (q (q (w 0x1cc03a856d00aa 0xef41e080d300d2 0x74425888b061e 0x7626086d50dae) (w 0xef41e082c30045 0x15940bc82768047 0x1a3415a85e10b26 0xc3c2a6812501c6)) (q (w 0x10e425880190016 0x1d7400e843f05d2 0xdc41bb837306f6 0x763c384c1004e) (w 0x11c2c980c50ee1 0x1ddc3ae83ad0092 0xad453585ec804f 0x263c2a4812509d6)))))) (q (q (q (q (q (w 0x1e1c1d0839d05e6 0xeb419f80268073 0x205c34a8abd0072 0x1b5443f86e10cfe) (w 0x2bdc21e86d71116 0x1dfc4ba85230efa 0x1de40018011003a 0x186c2178777085a)) (q (w 0x9e3bd80050c2e 0xe622e82f30739 0x148c3be8027128a 0x4400e877f12ea) (w 0x1ddc21687790006 0x1430b861b085e 0x164c01c40278ef6 0x2bdc29185dd0efa))) (q (q (w 0x22fa01cc77f0c2e 0x9f4252404986a6 0x1a8c26486f90c76 0xabc158803d0d42) (w 0x11743be8049077a 0x1d0c501891f05d2 0x1fcc41288610e22 0xdc41bb83730072)) (q (w 0x170400e877f004e 0x10bc3bb861b0c2e 0x154421687790f0e 0x1400180110a4e) (w 0x54c571401d8ef6 0x15cc09e86610ee2 0x6417c82150af6 0x1df43708817061e)))) (q (q (q (w 0x10f436a884b002a 0x1dc440d85cc804f 0x104026846f0ee6 0x10641ad835900ea) (w 0x25d400a877d004e 0x1f5436a884b10fe 0x14da00ac43d0db2 0x62420e81a9041e)) (q (w 0x1d940a98771009a 0x4f403a806d0ee6 0x7c44088572804f 0x1d7402384fe8073) (w 0x1d43b98039004e 0x205c187809500d2 0x1b5c44586e10cfe 0x54c4704039887a))) (q (q (w 0x13143b987710be6 0xef40348075009a 0x1dfc01c841906b6 0x21fc425888b002a) (w 0x25d421e86d50dae 0x4400e87851192 0x1ddc30d86170ef6 0x10b43bc8787085e)) (q (w 0x1ef2008c003000a 0x212c3f980159346 0x190c0398098803b 0xd5c13e88250c76) (w 0xaec351877d0f7a 0x1e141878311148a 0x227c00a88608073 0x17ca00ac6bb10f2))))) (q (q (q (q (w 0x282c4bf81f90a56 0x1dc41e081c3113e 0x541ad804d011e 0x10ec17582ed0072) (w 0x1e1c00e86d50e86 0x29c3ba80a50eba 0x563c080a10eca 0x186c50f811304c1)) (q (w 0x1dd4052875d0136 0x543794039814e 0xe40fc821f13da 0x1dd43b280b51192) (w 0x29405380a10eba 0x1e1c00180110136 0x1ddc30d86170ef6 0x142168779085e))) (q (q (w 0x3429089748007 0x2aa425685dc801b 0x7cc119810504ee 0x11443b987650582) (w 0x1a4432807500da 0x1fcc1e087bd0a42 0x1e042f3884b119e 0x1142008c4c10b82)) (q (w 0x227c392897f0a42 0x10fc17580230d92 0xddc1b980110daa 0x179c260800d06e2) (w 0x462e08781062e 0xef417582b1121d 0x1b543218a03087e 0x1fcc412837706e6)))) (q (q (q (w 0xc5c3bf88c712ea 0x232400640158f02 0x1e0400a84c10022 0x49c36a400d8eee) (w 0x1a7408a4011887a 0x212c46787f3077a 0x178200ac4c10f06 0x119415a81790fe2)) (q (w 0x153425384b1024a 0x1b5421f82e9107a 0x140c29380150d1a 0xdc41bd875d1192) (w 0x1e0c18b85030022 0x4f42af40158eee 0x1dcc1de81f1099a 0x219403a884b119e))) (q (q (w 0x25d420c86d500d2 0x1a843964023887a 0x1c8c1de858f055e 0x148c412897f1406) (w 0x1d74056877d08b2 0x23241bb837306f6 0x119c011837106f2 0xc5c00680150efe)) (q (w 0x1ddc30d86170f06 0x179c2168779085e 0x106413483bc801b 0x1484230856f061e) (w 0x21fc26089750f7a 0x5621e86d51096 0x1ef2011c7810b22 0x1e044ba801501de))))))) (q (q (q (q (q (q (w 0x1b643ea86d51096 0x1ddc0118785087a 0x10bc216800d0ef2 0x65420840158c2e) (w 0x139c44e82250572 0x142c41d86010e8a 0x17844ae81cd019a 0x23241bd85910eba)) (q (w 0x10b430b801506e2 0xc006842f0eee 0x15c200ac77b000a 0x1340c48463027a) (w 0x35c3b8863f08d2 0x17840d481c710c2 0x23241bd85910eba 0x54463897506e2))) (q (q (w 0x10bc3bb86170f02 0x1dec0028003001a 0x1040e38814802b 0x25a404987710eba) (w 0x164430088650d16 0x8e28187790eee 0x23b430082250821 0x124425a85c70af6)) (q (w 0x9c413982f9107a 0x260c499403d8a06 0xefc15684e3103a 0xf400c840f061e) (w 0x212c3ea80230f0a 0x1b8436a86d9102e 0x140c3bc861b087a 0xc3bd800d002a)))) (q (q (q (w 0x1430b842f085a 0x49434682b4807b 0x1d742a685e10f82 0xdec12a85910046) (w 0x140c01e83711192 0x1ddc216861b0c2e 0x14001800d085e 0xc72011c0150ef6)) (q (w 0x4f402387ff0f4e 0xf4204835a807b 0x6a4543875d008e 0x1df42ee8999129a) (w 0x148c57b881710fe 0x10f44ba86e10daa 0x18a01ec5910efe 0x21843b8813d0c7e))) (q (q (w 0x6a457b81c70ae2 0x17842ee875d08c6 0xf41b8837b02ee 0x13fc124403d8b22) (w 0x7843b94049808e 0xf0c3b884d102a6 0x1243ae80270d16 0x1d44de4027827a)) (q (w 0x241a024c06910ca 0xc3c0d085730352 0x24c1e087710082 0x1f5401380490d16) (w 0x205c33f86451096 0x25d437086d50db2 0xf43c288c9087a 0x3400a80230efe))))) (q (q (q (q (w 0x1ddc30d86170ef6 0x142168779085e 0xe0c01c400d8006 0xc00680a70142) (w 0x1102001c77b000a 0x111c174853b0e3e 0xa24183848f0922 0x12544844005885a)) (q (w 0x94c37f864109aa 0x231c22c897f0c2a 0x363bf878109da 0x22fa00ac0710129) (w 0xf9c17686a31042 0x129c183402387d2 0x171c17487e8804f 0x156144813e807b))) (q (q (w 0xa4c02cc34f1105 0x149c3f186f70b8e 0x1c61ec82fa80c7 0xc1ef8779085a) (w 0x16ec00240738ef6 0x231c00684ed0efa 0xf9c039877f08ce 0xc1ef877907d2)) (q (w 0x163c087830ef6 0x343be85bb0d51 0xf6400283710536 0x1de421683e907ce) (w 0x1dec001878707be 0x10b417d40058f06 0xd645288964811f 0x5435282810ee6)))) (q (q (q (w 0xbb4011888f0002 0xfa41f383d90882 0xc1ef8779085a 0x190c3f986d50ef6) (w 0x2322000c8250d82 0x41b8843314de 0x231c00684ed0efa 0x143bb808f0efe)) (q (w 0xfa41f383d90f02 0x1dec00183df0ef2 0xa000c7870f06 0xf2002c42d00e2) (w 0x12443c284470afa 0xa241838027091e 0xe7200ac42d0b76 0xf4c1e882b7063e))) (q (q (w 0x8e216809500d2 0x171c18c82970d69 0x110401187850afa 0x1b5439986430e46) (w 0x148c3f9882512fe 0xf6400a877d08b2 0xf7c3bc83e907ce 0x1dfc3c3877b0006)) (q (w 0x1543c240158eee 0x293201ec5bb004e 0x8c3c2857d070e 0x20944bf86430e46) (w 0xf43be84590a46 0xf9c1ec8777002a 0xf7c3bc842d07d2 0x1dfc3c3877b0006)))))) (q (q (q (q (q (w 0x1d741ff8a86802b 0x29e413c8059008e 0x16bc253861d0912 0x1bda011c467085a) (w 0x110401ec5c7052e 0x23d202ac6d50e66 0x12440fd8059861e 0x1c621685c70b96)) (q (w 0x254034832707a1 0x10b424484a904ee 0x9e402c8358815b 0xba433a82b7015a) (w 0x1c439d88450882 0x10b41f6876507b2 0x21fc3e083df0ef2 0x11a42be8055119e))) (q (q (w 0xc1f383e90a4e 0x278403140598ef6 0x1e142be80590b7a 0xf9c1ec84690046) (w 0xc1ef877907d2 0x1cc23380150ef6 0x8e3c180010f0e 0x15641878a1107a1)) (q (w 0x19d415684d30bd2 0x1bfc391844105d2 0x25fc36a86430d82 0x116429187f3104a) (w 0x10b41ec80230efa 0x1dec00183df0ef2 0x1cc23380150efe 0x8e3c180010f0e)))) (q (q (q (w 0x16bc2538a9f1285 0xd542524059909e 0x11642918861123e 0x1a8437c80590efa) (w 0xdc41bc88c906ee 0x119c00a834f0046 0x429380730efe 0x1de421683e907ce)) (q (w 0x1e0c3bd800307be 0xcc447a40018f0e 0x1d942168001002b 0x1e1c1ef83ed0ef2) (w 0x600183d90ef6 0x1dc40a8823f0091 0x25441587390ee6 0xae41cc875d0047))) (q (q (w 0x43bd86cd0d52 0x27da024c5bb085e 0x16ec217836d0062 0xa8c03f40318512) (w 0x1b8440b80490062 0x1872024c7790eee 0x6cc3ba8771047a 0x209429685cd0372)) (q (w 0x8c32886430faa 0x29fc1cc87850eba 0xba436686a90572 0x1e042dd80490882) (w 0x43bc8777085e 0xb4430240498ef6 0x110417486cd02d2 0x1fcc07986d5044a))))) (q (q (q (q (w 0x119c463848f0912 0x1de41f087650092 0xc1ec80010ef6 0x1263bb82890b76) (w 0x152c02cc0ed0919 0x140c30282250956 0x36c015898080c7 0x5a416982750116)) (q (w 0x123c079842f0d9a 0xa242dd84670912 0xd0c1a389f68057 0xbcc2a282770c0e) (w 0x26fc07982250056 0x119c2478489004e 0x41ec804900c6 0xc3bc83e10eca))) (q (q (w 0xa242dd842f0ef6 0xb436f40278eee 0x1ddc013802b806a 0xec0588088804f) (w 0x8c04a875d10ca 0x16c41c682328047 0x41ec80228093 0x190c00183e10eca)) (q (w 0x28443bd87bd104a 0x18e3de88250c86 0x2a4c4c4810709c9 0x2431d40718a06) (w 0x40423f847d0e16 0x43c3b984910a02 0x134c26c89890a92 0xb9c44d82ad0a1e)))) (q (q (w 0x149c3bc83dd0bce 0x1ce3bf84590a46 0x9e423e829700c9 0x247c22082e900e6) (w 0x25fc43086d50dfe 0x1dfc29184590fe6 0x1194031852700e2 0xf6c1ee80270efa)) (w 0x1de43bb842f0f06 0x9e00180010ef6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298167889841197924384),(1,1008876691584155710),(2,8670978641365134196798),(5,133606569500872),(6,2676407949389296293902540791198543962993950782),(8,2698711434625247575402031472148850016399319072),(10,1094496770007457949),(12,133606435078344),(14,562188345865896859600418004457028705804350),(15,139101174472872),(17,47525032843681539634949631759870312480),(18,1139546511720145096),(19,4908897787112484051825298541887520),(20,15100813375),(21,15503909019),(24,15503917271),(27,9298244509318241714379),(28,122608163758113),(30,62476312249936865928654135910076129356),(31,5132058769674336937033131915550918),(33,16309297352),(34,846849518089057878094811643976),(36,9335174026811294785693),(40,316945898985499019732876509213),(42,4594127755576098360739927370820918873579683872),(44,9076843046385531363497),(49,594280740356328230586461700128),(50,504449343190302792),(51,1139546507625570361),(53,9076892588182670655703),(56,76473450479738987060371547),(57,33070466722408018569897008375448531638685677658205),(65,1085473625149415596),(66,136905372803239),(67,316949224121852815167011143736),(71,15772385499),(78,123708749971584),(79,6490943068568819454786762311073821),(85,63145956302744910444560588990401183832),(86,3189341441286608481942086638360984387007791136),(87,1139546508364185753),(95,37388432002750042934492105304065949725),(106,6490997527957057816882524291842080),(114,616566985831253348992914374849),(117,102258943959085),(123,86447162260515526564888608),(129,2140056523923073073162),(140,76473708765686172443377864),(148,12818317370),(150,118211661627592),(153,75264709114057053536190617),(162,132506722107585),(165,57496047686540309707791076202356867159),(167,594280736814521855331665641534),(170,7261909808262209505806627541418055),(171,9076892581034771136665),(174,16174973137),(175,133605763940552),(178,1139543212648243401),(179,1108012516826079321),(180,8634116677871190278348),(197,74357941011904434513076434),(201,105015776968871),(202,76473745677191467822153941),(205,1121502422503850151),(211,103371459589275590102540370),(213,86446498006562400165879870),(229,136902151184556),(241,12765570287955624935453),(242,9298240006267967619291),(243,106115288719384),(244,9335147005214604378331),(245,1121528814205984976),(246,41873846240073452630887452531187122208),(250,8377184874553968388418888889204823),(251,1094479175606419610),(253,503674732245899722487790384141558218375225),(255,1108019113090236533),(257,42041886295828921757981873984826376394),(267,1139514622124433576),(269,76472675527300427052957844),(270,480520743938066375105204543480422638223422),(274,139100905865373),(275,492770906368215598251799500266020314611718),(279,96718788228420168709439520),(280,1288129554824822810),(281,76473745677188718103535773),(283,10551960980964577091606),(291,9335174027361318961352),(295,1139543212648243404),(296,74962366992195903972622536),(300,136901681422399),(309,15237587124467178127422),(311,220457719136328),(323,1040453574210543817),(325,8486502190685374464200),(330,12482994203),(336,1108007568621101257),(356,1139544860908855464),(357,500916914270852575423110729135536558702664),(358,8634076145474543943881),(368,62478604439551780786302025283975143512),(375,10552357316976930439200),(378,111829881565448539870740523),(381,129207516233947),(387,1108013067185963223),(388,132506252378321),(390,132506990682288),(394,1090000867968205002),(401,47524890903972162289090033622901571616),(410,86445317405897649591664672),(411,1837519780828512328),(412,869295894964731965),(413,18481945452039750796057627168919335754264088126505885289283616),(421,76473745650166570851860680),(422,626471110239484295984830455961),(442,12455277998229810525445910860721399184932606145626385116921918),(446,136902151184447),(453,58491163808906188670820013388704972880),(455,9298253519816232853723),(458,306290189899265298178652353951570713911358),(462,9298280541963685626060),(463,37783101318056363772248104),(472,12885696545),(477,609133602792037999736731213857),(490,37388452285149369499075572655913943069),(491,1085489570417033417),(503,37480131907821365445066780),(508,139103053766856),(509,5132066198221303921036245304303832),(511,122060556427469),(513,869299194305118365),(514,7707793551673564472046394977189996),(516,1108019665060642899),(524,316941969902793790644325449754),(525,9076892581032623054909),(529,4722861927213006635063),(540,616568497468228793135233958096),(545,9187347847901661814944),(546,336238857954208795197239255720874085957657),(547,609136927780795328981838200999),(552,61479310120983581885907989535096668232),(565,1108007566673977377),(573,113945981302062516437450784),(579,136355079839911),(592,7627077366491404415415201427030088),(594,7302553858654636839461814853500998),(603,11289817230366640332827),(613,132505111232621),(619,109417121813123047050788906),(636,2535600816102142037683229809893428),(646,10551960998558776426525),(650,130870942632534542473691168),(673,10552240223386887241760),(681,47524890871783908137249184757546483738),(683,5132058767255931854952564637991121),(699,1099011914909499547),(710,7627107077052457967525339046019156),(711,921139219441970303187357958226),(717,132506252443864),(748,299616249592778214171092402201),(765,12617996333166656897049),(794,14056995511447220584504),(795,213308745809960),(797,27447607302),(798,224853617901608),(800,3481969),(801,3514655),(802,3547451),(804,3547417),(806,594280736814521845436060844094),(810,1013409982522007609),(811,1108019114164265138),(812,216057524879400),(818,4103511361706986564571801541805620584654700616),(822,3186995),(825,3350835),(826,465553802351930341379826132699004604497952),(827,309521584070648513799190675530),(828,4563940814088524955705083404410909),(833,133606166741182),(834,2974011),(836,8892199942722241798304),(837,1288077325875019802),(842,3547457),(843,3187043),(847,1945625415150977086),(848,222656742391880),(849,224306009833544),(850,3187015),(852,1108012516826087639),(855,1139544861915447469),(862,13023977843319485825112),(864,3514711),(866,16577880127),(867,139102919434394),(870,127008023118026),(873,3394610777814538125334),(879,127008023134358),(883,9076811512392852275350),(886,113643749955250747490099225),(888,792357793225239775847945584665),(889,594281945740359472264587493436),(894,3383659),(895,3416427),(902,68010231800610000217882774),(905,58492522465417467091385158907046854688),(908,13872496542763753201752),(909,21270183533375359907240042964256555037),(913,3416435),(914,3449203),(923,1108012517094400166),(927,8377184874553193616160043876147282),(928,133606435119304),(930,1139547611231781084),(937,1108009217821319318),(940,9076653869360510844982),(941,1067480119709925581),(945,1116976274834137143),(949,9298167939323382202461),(964,136905774252086),(971,74658253712653060462321693),(974,9150449786876590481433),(975,9298240006267967594700),(976,1112455085839638614),(978,105565331071033),(989,14832836817),(990,16108011631),(991,3383655),(992,3383583),(998,855787295844221079),(1002,3449209),(1003,40047780536708798898901520077084360736),(1013,2596448045819348736853068325781536),(1014,133605562474679),(1016,1139547611365736648),(1017,1860057022230937662),(1019,1108019114164240539),(1020,316949224121852813517743644697),(1021,127008492732599),(1024,1785951),(1025,3383611),(1026,968379483135352889),(1027,1932095921349459994),(1028,8670983146620136890578),(1030,129207382008018),(1031,74962477695182193261347014),(1035,3547423),(1039,135256306770146),(1042,1927611016641495102),(1043,1471364104500662422100223996892504289077232793220874428478),(1048,139103322177696),(1049,1135043461982617785),(1050,2596448044913134050547204306174000),(1052,869297544769192109),(1056,2596457949339663019897467078934560),(1057,940873120095347694268727517276),(1058,3514721),(1059,8892199942722040438944),(1060,47690942924520083426450530409952575513),(1061,3383643),(1062,8301989710652933456032),(1064,3416379),(1065,127008492757175),(1066,2676391626635722426601788587622809220793483289),(1068,3099395317540793450536),(1069,123709890978001),(1070,18136064257745605194104854),(1071,16510623934),(1072,1891582219622531134),(1073,139103322218696),(1074,139100905234459),(1075,9335043399330678808736),(1077,8302034748848565960864),(1078,15101231313),(1080,299616551602750575809202159648),(1081,2596309380213084979248401463115798),(1082,7932955736791659724950),(1083,11585361456711785209882),(1084,3449175),(1085,28413003779759010205663254),(1086,1544805048315002942),(1087,3383639),(1089,7895602818801964679190),(1090,1616862642352930878),(1093,3416445),(1094,128105185640615),(1095,213310893555784),(1098,9298244509318174605513),(1099,9076798003793396162710),(1101,8634076145474074149062),(1103,3416411),(1104,4564020054340666351069892862165054),(1107,1753183),(1111,1523775),(1112,1134992872366907451),(1113,138548934615101),(1114,1572927),(1116,132505111175335),(1117,9150670557827942449320),(1118,12765709900643585114141),(1119,4722861930509863485462),(1120,869297544702107818),(1121,9298244509318241714380),(1122,132505715417264),(1123,16108044399),(1124,136353803935833),(1126,1062970466459623539),(1127,3383667),(1128,2596457949339478421835846236176416),(1129,1835103),(1130,309517654766519300482801418300),(1133,234211372563513350),(1137,1697920838911410226),(1140,139104060407925),(1142,1139544862318485724),(1143,16712130787),(1145,1117027414004408500),(1146,999920078253867165),(1148,8191322758109338321049),(1149,503678055741797534969359088695665734017122),(1150,139102986403957),(1151,9335169527061367455956),(1152,7121298999747462693033),(1153,132506722107441),(1154,1139545411738575036),(1157,1112512817717248160),(1160,9335174018564823195835),(1161,7383693401798483623816631249633354),(1164,626471111014315095569698889819),(1165,1139540462862344379),(1167,3449191),(1168,1013431426891808968),(1172,9150670557827942711496),(1173,1013429227600117964),(1174,123709622509772),(1175,136904298930380),(1176,26901698904263237090770984),(1178,76171514222288910174322900),(1179,999920078253801627),(1180,122060556427466),(1181,106115690586135),(1185,9076843046387410452648),(1188,188590712288678423630441807407417678668200179795681342),(1191,100065759207481),(1193,74961702828338959242297505),(1195,1058467972921295046),(1196,1058469622188769351),(1197,1139544861244612796),(1198,1121531563521802409),(1200,1098981119925919835),(1203,106390194929471084095537181),(1204,10551929457416452915225),(1205,2842911),(1206,123709957972125),(1208,316949224343240765649289986104),(1209,2596457950851484449261100640747576),(1211,181856112844171498304298483432618419537317258106224665),(1213,16577749207),(1215,1873567821113049150),(1218,9298244509318241820880),(1219,16510599231),(1220,9335115453619940073563),(1221,1085497268139204777),(1222,13356005721448725102666),(1224,21944680454),(1225,7121298999747529646233),(1228,1121530463204991160),(1229,123709622419609),(1231,135254829916343),(1234,7018315433057865028918586110607451),(1240,123705863905343),(1243,9076798002144061472851),(1251,8486502192335044608202),(1252,1826912),(1254,1099008057960800347),(1259,139100905775168),(1261,132506990485703),(1262,1491007),(1269,135254829965499),(1271,76171477315286115515269330),(1272,1094504467595583690),(1273,1139544311555875029),(1276,105015642169377),(1277,74357461157846844609732758),(1279,74357904059850248068456616),(1280,16308920383),(1281,3514715),(1283,12617996333166656897079),(1284,15237433991633413226551),(1286,98967926177959),(1288,1288114711887855648),(1289,106114953126060),(1290,1067476821644869837),(1293,626472924587570513300036092061),(1297,16980090943),(1298,9334921797190722183191),(1299,129207717552333),(1302,76171477328801312108347602),(1304,96721149695389479635124256),(1305,132503030210593),(1306,1085496717980950733),(1309,10552217705386803986458),(1319,1139543212648366281),(1326,1094503917638443206),(1327,5111781311830805532668081095794900),(1328,1058452027854921882),(1329,1135041812513849533),(1330,999920078253408331),(1336,9187347847901661814960),(1345,9187586561224451104966),(1347,136903761952921),(1349,76171514204273961841959128),(1352,76171514204268463277113545),(1353,9335110942323731308635),(1355,7261652348472178280226506515767400),(1358,9076798003793396162758),(1360,9335174032859749343413),(1361,104466222637226),(1366,1139547611365474472),(1368,15101239424),(1369,9335151509363248922781),(1375,9335151471971598573659),(1379,1121530463943016603),(1382,1139544862318100653),(1385,869297544769175725),(1386,53174921157664960959330502122622353456),(1387,102262970490909),(1390,708168805934845900425009807392),(1392,8929282595799315357807),(1403,136904903041135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1240926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199203fc3710061 0x80a045c433070e 0xa8413b85570572 0x22c3c285b10092) (w 0x1e043de87f30e2a 0x1fc3be846500e2 0x10bc1ed85e70982 0x1dec3bc83e10eca)) (q (w 0x154a024c3710006 0x15ec2ac830f0772 0x1e1424885b10bba 0x10bc001864d08fa) (w 0x2094321845906e2 0x218448f897f0e46 0x26da058c77d0a46 0x124c3c2858f0b62))) (q (q (w 0x1cb413f800908fe 0xa4444786a10d4a 0x179c3c080b104f2 0xc1ed83dd0002) (w 0xdc43bb842f0ef6 0x247c4bf872308b2 0x2c63be852310c2 0x1ce217830100e5)) (q (w 0x170c2ac83b71225 0x1a8437c8709094a 0x1cc13c847d0532 0x1c8c48f80b10a4e) (w 0x11644bf88610dfe 0x1dfc03f877d0a46 0x179c3bb80270092 0x1e0c1ed83dd0002)))) (q (q (q (w 0x9e3bd80030ef2 0x12625785d7157d 0x15644a785150e51 0x88c2bd80d90eea) (w 0x18144e681f9044a 0x1224246845709b6 0x1d941ec8a870092 0x1232024c5af07c2)) (q (w 0x12b415580cd01e2 0x8cc50d82770b3e 0xf642d78a930092 0xf12024c3e10eca) (w 0x1ce36a884b00ea 0x21fc2bd87330b8d 0x12440798045157e 0x223c24784890d4a))) (q (q (w 0x46447f828d09b6 0xc5c1ed83dd07b2 0x2c63c284690f06 0x1cd4117852f0b8d) (w 0x1dd439487230d2a 0x7e411183750ab2 0x262430288cd0ee6 0x9cc407845709b6)) (q (w 0x1d941ee83d90162 0xc5c3bd800307c2 0x13043bc8783004e 0x2c63c287810002) (w 0x157c0da81af096d 0x1b644308713078a 0x21e434a889f0e46 0x116c02286c30d76))))) (q (q (q (q (w 0x223c33986970d4a 0x2c205ac3170d46 0xc5c17382b90092 0x43c18779004e) (w 0x1102058c77b0006 0x1dd403980b505da 0x180c4b082230ee6 0x1d941ed83dd07b2)) (q (w 0xc5c3bd800307c2 0x1102039c0010982 0x316176849d0d7a 0x264c0e781710199) (w 0x31405a87750446 0x1cc2bd84450eba 0x1e1405886191526 0xb9c15682b90092))) (q (q (w 0x1d941ed83dd0002 0xc5c3bd800307c2 0x13043bc8783004e 0x8a024c78108d2) (w 0x1a9402240239422 0xf640114045911e 0xc00083e10eca 0x11043bc86e1102e)) (q (w 0x1263bd804905d2 0x1ce0fc82231461 0x1b0c058c8170045 0xf64024827906b2) (w 0x1dec00183e10eca 0x1de43c18027062e 0x1b0439340498002 0x157205ac451008a)))) (q (q (q (w 0x36409e8abf0af6 0x1dc40e381a50342 0x104023804d0eba 0x1b5443f88cf06b6) (w 0x170405a82ed0882 0xc5c1ed83dd0bce 0x2afa05ac4690982 0x17342bd81a913f6)) (q (w 0x13414980c50ee2 0xd6c1ac80450082 0x1b5436c887f0faa 0x34623483db07ba) (w 0x14c42bd80730c05 0x1a5439188610ab2 0x1b0c35d887908b6 0xbb444780450d2e))) (q (q (w 0x2d43c280d10882 0x1e0402486170c36 0x1d941ed83dd07b2 0xc5c3bd800307c2) (w 0x13043bc8783004e 0x1ca024c4690002 0x1ca42a58695024a 0x15ec11285590956)) (q (w 0x140c47684570c0a 0x1d941ec804900e2 0xc5c3bd800307c2 0x43bc8783004e) (w 0x209432180228093 0x119403887bd0047 0x1d9400083d90092 0x1de43bd800307c2)))))) (q (q (q (q (q (w 0x110417680448093 0x1fcc41286d50d82 0x36a05ac781118e 0x3b408f80cd1542) (w 0x1104174854f0a92 0x9e41ac88790db2 0x16bc25384890916 0x9d428788fe81a7)) (q (w 0x1cc255890281af 0x1542bd8603157e 0xd64361887f0d2a 0xf6406b889b04f2) (w 0x1e1429383e10eca 0xf6c23480b501a6 0x124233800307ba 0x9c3c18779062e))) (q (q (w 0x2aca071c77b0002 0x123c24480d90a8a 0x15ec51287a50b7a 0xa4c2e685c70352) (w 0xd6c1ac804504f2 0x1b5436c887f0faa 0x1e1423482e90882 0x144406640ef81a6)) (q (w 0x2afc13b86050b46 0xf6425584a9044a 0x332078c3e10eca 0x47c13b8abf0b46) (w 0x1524245828501da 0x35c07884890a9e 0x34c07780e30c2e 0x41ec8469016a)))) (q (q (q (w 0xf843b283db07ba 0x9c18b877b0006 0x12423387790f06 0x89c158863a81c7) (w 0xd64003827b0d46 0x25fc36086ff06b6 0x1df42918459104a 0x4024877f01c6)) (q (w 0x1dec00183db07ba 0x1de43c18027062e 0x12bc0ea85e2800f 0x2ab455f40498b5e) (w 0xa541e240e39526 0x163c27584c91312 0x1c5450187230a76 0x231c3f9882512fe))) (q (q (w 0xc1ed85e70f02 0x129c248877f0ef6 0x12407184670266 0x1dec00187830b5e) (w 0x1dc4026835e8093 0xb2c2c785b308da 0x1c5436087230676 0x1fcc412897f0daa)) (q (w 0x2a4c03887810f7a 0x418b85e70982 0xf741ed86a10e5a 0x1363be80030ef6) (w 0x11644bf87230b1d 0x1194026877f0a46 0x1d7439680490efa 0x23241bb837b0d42))))) (q (q (q (q (w 0x1c1b8843306f2 0xf6c013834f062e 0xc3bd877907ba 0x1e3c180010bce) (w 0xf4436f80691475 0x1102013c32d085a 0x9c3e086d500fe 0xc1c247844705d2)) (q (w 0x16ec144800508ce 0x10b400183d90ef6 0x140034027800e 0x1361428a828093) (w 0x266416e88b90325 0x129c2ce84890916 0x1fe026834b04ee 0x1dcc08081fd03bd))) (q (q (w 0x1dc4025823f0c76 0xfbc3ba868b0126 0xb1c17683350d46 0x1b5432188510882) (w 0x231c3f9882512fe 0xed42f3877b0f02 0x1ddc18980490efe 0xf440348783004e)) (q (w 0x10b400183d9061e 0x772071c001000e 0xfac42880550aaa 0x1d9432787c103fa) (w 0x1e404a87750ee6 0x1dec06d8853047e 0x9c3bb831308d2 0x1e141e880690f06)))) (q (q (q (w 0xc3c1e682b700fe 0x38c293800307b2 0x1c21680010c3a 0x119c244848f01e6) (w 0x40446d40958092 0x77c073815b021a 0x7f4126824b03ba 0xcd404987750096)) (q (w 0x1b8434a88170c8a 0x6a42aa88708097 0x9040fe81a303ba 0x1f0440183350eea) (w 0x7c12040db8ee6 0x15ec0d486030346 0x36c39980550b9a 0xc4c2348491090e))) (q (q (w 0x1a43c180270eee 0x119c15b807f0f0a 0x187407185270092 0xcc016807d079a) (w 0x25403c876507d6 0x10b41ec830f07a2 0xc3bd80070002 0x7742aa803c8067)) (q (w 0x1a3434888030faa 0x214c3ba81fd013e 0xcc2a78943024a 0x1fc3c2831308d2) (w 0x38c2938467056e 0x1dcc025844107d6 0xb7403c876500fa 0x1a430e83cd012a))))))) (q (q (q (q (q (q (w 0xc1ec830f07a2 0x1e0c024877f0002 0x1c21680270eee 0x22e424540338ef6) (w 0x25416e80330956 0x124233861d01c6 0x1c216830f079a 0x1dca019c00307b2)) (q (w 0x180c0fc80d503ba 0xb1c02a857b0aaa 0x1b5441284410a3e 0x1f0432188510d1a) (w 0x1dfc234877b0c9e 0x9c3bb83130092 0xc3c1e880690f06 0x1c216800307b2))) (q (q (w 0x16bc3c285bd0002 0x16f43b8868b0066 0x1a401387770066 0xc1ec830f07a2) (w 0x2842019c007085a 0x23f201ec8250c86 0x23fc2e385190242 0x203c3f982730e66)) (q (w 0x12e2448491118e 0x110414782c70089 0x21e436a833306b2 0x12a432887c104ee) (w 0x1fc3c2804b015a 0xf643bd861d0912 0x1ddc23480010006 0xcc0248467004e)))) (q (q (q (w 0x1c21682e7056e 0x20943608a068097 0xbd40ed407d918e 0x7e406a87730282) (w 0x1bd4250407f8ee2 0xa0430186a50af6 0xd6403f804f051e 0x1c8c43c882506b6)) (q (w 0x193c328864310a2 0x1b54399844105de 0x1f42938a090d1a 0x16bc2de87850ee2) (w 0xc1ec877b0096 0x9c3bb84690002 0xcc3c180490efe 0x8dc02081a28097))) (q (q (w 0x894066876502d6 0x6a42a784870956 0x1dd4126824b024a 0x1fec11f88530ee6) (w 0x14440fc807f0b7a 0x1542bd88cd0c06 0x1e1406b82770666 0x231c28f82c701a6)) (q (w 0x1c8c36c88610882 0x21fc34a88170c8a 0xd6436186bb10f2 0x1dec0258279050a) (w 0x1c216800307b2 0x9c3bb84690002 0x1e0c024877f08ce 0x1fc47e404b8066))))) (q (q (q (q (w 0xb8424485bd043a 0x9e406982f90f0a 0x1fcc3ea8359118e 0x1a54322887f119e) (w 0x110437086d50db2 0xf643bd804b05d2 0x1ddc00080070006 0x1243bf8467004e)) (q (w 0xfea019c0330f06 0xcc1b888c90b5e 0x43bd80270092 0xf2013c007085a) (w 0x2034019c77f0a46 0x10b400183d907a2 0x12e013877d000e 0x1bfc391803511f5))) (q (q (w 0x1dfc291845912fe 0xc1ec804b0092 0x1df4003842d0002 0x1dc2003c783004e) (w 0xf6401140278b66 0xc00083e10eca 0x223424440498ef6 0x15bc142873702da)) (q (w 0x12e23080190af2 0x11843a2804d0015 0x16342968440809b 0x21fc39686d90e66) (w 0x13e02286a110f2 0xa34062800b11d1 0xc3c0268785009e 0x1ac3bb80490096)))) (q (q (q (w 0x11a423080710f02 0xf742a885e707b2 0x1de40018a9307b6 0x1f600080070ef6) (w 0x89400c84b5149d 0x140c47686050aca 0xf843b283d900e2 0x6403e80628033)) (q (w 0xc00080070ef2 0x13c43e40718ef6 0x34422082ed008a 0x12c026830f0f0a) (w 0x15442f383d908d2 0x1e0454983db07ba 0xc00080070032 0x10bc3bb80630ef6))) (q (q (w 0x1de400c80710c36 0x1dec0018001000e 0x1634058873c809b 0xa3424986a10e5a) (w 0x16b4012877d0f0a 0x643c0804d0b6a 0x1c2a885e707b2 0x1d941ed83dd0002)) (q (w 0x1dec001877907c2 0xb443a283b2804b 0x1b340ab827104ea 0x110417481690d52) (w 0xa2407b87c10daa 0x9400183d90ef6 0x8a026c001000e 0x1d9400083d9118e)))))) (q (q (q (q (q (w 0x8e3bd800307c2 0xc3c1dc88770ae5 0x1a34401887f06b2 0x25840fc80730ee6) (w 0x49413b85970c06 0x226c2a78279050a 0x3c41f0876507b2 0x1c01280231232)) (q (w 0x1dec00180010ef2 0x8c180804d0eee 0x24a2011c0250ef2 0x13613b850f0e8a) (w 0x13e23189f3059a 0xa2c0268275057d 0x148c0244063809e 0x943bf80230efa))) (q (q (w 0xee440340238ef2 0xf7446380b5104a 0x1ddc3bd800307b6 0x1043ac4049885e) (w 0x3b407a80930d16 0xf643018abf10ca 0x334142805880e3 0x1c42cb859904ee)) (q (w 0x3c42a4854f0a22 0x219406c823080b3 0x12342cb8603157e 0x16417c82e304ee) (w 0x10bc3bb861b07b2 0x1543c2405981e2 0x1cc301857b0b22 0x1104174854f024a)))) (q (q (q (w 0x1643e0868d0daa 0x124293891901e2 0x400383d908d2 0xf843b283db07ba) (w 0x1e12024c77b0006 0x1562bd8591029e 0x7e443288770ee5 0xf6430189610ae2)) (q (w 0x18f40a980ea80b3 0x1e9412681b5033e 0x33409b80ed0eea 0x15242a78511024a) (w 0x124424d81a90d46 0x1342e385cb051a 0x165c2cc80550f0a 0xba402c857b0b22))) (q (q (w 0x1f5434688510882 0x21843f9897f108a 0x1df42318523104a 0xf64011861b0092) (w 0xf6c1ee80070002 0x943bf877b0006 0x19c2e640238ef2 0xa3403240498926)) (q (w 0xba4024878100c6 0x218442287d50882 0x1df43c28523104a 0x185c2dc85b50b5a) (w 0xf64012877f0046 0xf6c1ee80070002 0x8e3bd80030ef2 0x257455f402582ce))))) (q (q (q (q (w 0x10bc01240498b22 0x1de41b880491192 0x8c0018001000e 0x55423e40258ef6) (w 0x22c22f87150f7e 0x166249838706f2 0x1dd42e481b50c79 0x894111857b01be)) (q (w 0x13ac27886050bfe 0x1fcc3ea87150a76 0x1ef4249805910c2 0x15442f383d90f02) (w 0xf843b28001000e 0x1a5c3be86a30866 0xf6c1c3888f0d4a 0x166001877b07ba))) (q (q (w 0x16400c815d009d 0x10bc012875d069a 0x1243c288c90712 0x1d94003800107b2) (w 0x1dec001877907c2 0x2322012c02306e2 0x8c01285b70b5a 0x1462011c0070ef6)) (q (w 0x118c3fb402584ea 0xcac1e8880d0056 0x1c00183d90b6e 0x1b1a024c023085a) (w 0x13e21682b7126e 0xf64198803d07a1 0x8c21680070006 0x1c00081e9118e)))) (q (q (q (w 0x62a01ec023085a 0x16619885b5085a 0x12a42448565007d 0x16d40278277050a) (w 0x165c0ae803f8b2e 0xc1ec803d00b2 0xf600380230002 0x10b4198857707a1)) (q (w 0x14231800307b2 0x19601e8023000e 0x1c032803d00a9 0xcdc1ac40678002) (w 0x134c07f846d0c7a 0x12442a484eb09ae 0x11042e382ad058e 0x1bfc0db81b50cea))) (q (q (w 0x190c36088450faa 0x2094430897f12e2 0x1fb411e87730eea 0x1dfc291842d0ef6) (w 0x8c0248777000a 0x16443c2857b0efa 0x1942cb804d051a 0x4003803d00ce)) (q (w 0x1e92026c00307b2 0x20944b88643066a 0x148c216861d009a 0x1243bb80050efe) (w 0x15ec01e877d0046 0x1c03285910f0a 0x190c345404d8002 0xf440348771104a)))))))) (q (q (q (q (q (q (q (w 0xf6402685b90ac6 0x1dfc291842d0006 0x8c0248777000a 0x1c032803d0efa) (w 0x1942cb806702ba 0x8a2002c0070002 0x7340e982170242 0x17843ae8603044a)) (q (w 0x16b42c8874512ba 0x1ddc1b888c906f6 0x40038049000a 0x600183d90ef6) (w 0x1621682890775 0x1ddc13c84230ee1 0x1874002848913f2 0xce43d24005885a))) (q (q (w 0x15f44b985ef0352 0x142d785bd0f0a 0x14fc29d81250922 0x13b43f987150e86) (w 0x10d404d8781118e 0xf6417d877f086e 0xc1ef8779085a 0x23d2002c77b0002)) (q (w 0x24e415b8277064e 0x119c0028895085a 0xfb43b283d905f6 0x1e1c1ef8779085a) (w 0x163c1877b0006 0xc1c13c84230eed 0x1c5429d84910912 0x119c46384ed0fe6)))) (q (q (q (w 0x27e43b8808f0efe 0x10dc21a83d90c3a 0xf7c3bc842d0002 0x1e043c3877b0006) (w 0x1e943a18404800f 0x25cc27687f30352 0x1e143bf88c70afa 0x18642d785bd011e)) (q (w 0x26c1ec8781000e 0xf7c3bc8001086a 0x1e1c3c1877b0006 0x134c03c8a64800f) (w 0x28cc37f854d09d6 0x3422c852312fe 0xbec002877f0efa 0x10b41f483e707b2))) (q (q (w 0x1de41f687650f06 0x4001878707be 0x23c00640058ef6 0x1418080070efa) (w 0x1de41f483e707b2 0x1dec001878707be 0x1d9421680150f06 0x1e1c1ef83ed0ef2)) (q (w 0x163bd800307b2 0x98c04c893b0eed 0xe2c09280690056 0x1d74275803b0a7e) (w 0x1dd411180a50c0a 0x190c4228715014e 0x26c1ec88250fe6 0x1d940028437086a))))) (q (q (q (q (w 0x1dec000800307c2 0x2a1c0e488f2800f 0xb400b806100be 0x142401d8089011a) (w 0x29430286030eba 0x231c05387750446 0x404d83d9000e 0x1de41f08765000a)) (q (w 0x1e3c0877b0006 0x3605389d70071 0x1dd43ae8867015d 0x187404d80a7014a) (w 0x8e18b8358802b 0x1843bb839b0f09 0x15ec00b893b029e 0x180c046802d0132))) (q (q (w 0xec111838b00ea 0x1d743b980a70eea 0x5430c80a508d6 0x10dc21a809b07b2) (w 0xc1f08765001a 0x190c3bd8001000a 0x1de43de8825108a 0x12c28c4007800e)) (q (w 0x23401a82db0246 0xec11186050112 0x2943ae80a70eea 0x1d94000809b0b6a) (w 0xf64002877b07c2 0x88c1d840158006 0xf6400a80550c06 0xc1f08765086a)))) (q (q (q (w 0x1c002877b0002 0x23cc03040078ef2 0x5c01681d30392 0x180c046808904ce) (w 0x1dd401d82230276 0x1d9404d83d9014e 0x1d74001877907c2 0x1c0008005014a)) (q (w 0x246403140158ef6 0x1de400c83d904e2 0xa7c0788062802f 0x226c0538775028a) (w 0xc0400a8019002e 0xf843b2800d000e 0xc00083d90ef2 0x86a003c0050ef6))) (q (q (w 0x29c3ba80790076 0x1404d800307b2 0x1c00080a50eba 0x405087650ef6) (w 0x11bc37640018ef6 0x27bc3f6877d0ee2 0xef418783170f06 0x193c328889f0faa)) (q (w 0x1b4c04b88830ee6 0x42148ab1117e 0xe3bb80470f0a 0x2aa002c57d029d) (w 0x7d442a87330e86 0x4558886d0852 0x106c2f940078f02 0x6ec3b8839f0b72)))))) (q (q (q (q (q (w 0x16242c385cd0ff2 0x53c39987430926 0x297400e877d0f7a 0x5143c080070f06) (w 0xab400180a30eea 0x1ddc3bc889b05ce 0xa9c14e87850eba 0x24b41ec83f7051a)) (q (w 0xdc404e892f1336 0x10a422a896d08a6 0x2e43c38ab110da 0xc5c43d40078002) (w 0x1d6c3be400d808e 0x1dfc46385230fae 0x1e140dc839515c2 0x343bb8393125a))) (q (q (w 0x4558886d0aa2 0x21243de401586e2 0x11c52e88bf012e 0xa743c287771136) (w 0x9c41d18391054e 0x1de400a87830086 0x4558886d0852 0x220a00ac75d06e2)) (q (w 0x1ddc173804704f2 0x10a44978393056e 0xae4233401786e2 0x66138880f05ce) (w 0xa243c289290009 0x4558886d0726 0x227c45e400586e2 0x1ddc18b80230d76)))) (q (q (q (w 0x21ac16c8279000a 0x114c1b8841304e2 0x2ac4436842908aa 0x1d943c387790002) (w 0xa2400c401d800e 0x21b4214814f0b76 0x663c280011562 0xb44015c0210a99)) (q (w 0x9ac3a1403585ce 0x13ac28285ed0efe 0xd414480050efa 0x24b43c2857d0032) (w 0x21b421483930722 0xf942a880011562 0x1c3b287870ef2 0x52002c371003a))) (q (q (w 0x17c42be8785074e 0x1cfc3ba87431166 0x143bb831707aa 0x2ac4436842906e2) (w 0x1e1c3bc83e50002 0x7404d80070eca 0x12442d88934800b 0x1dfc4218a970f0a)) (q (w 0x25fc48f888b09c6 0xf943c087bd10c2 0x28543b287870ef2 0xb3c366855108ca) (w 0x1422780070826 0x42148ab110da 0x1b342a88314802b 0xd60008ab110da))))) (q (q (q (q (w 0x1dfc57b8885152d 0x15244948491006a 0x285413886cd002a 0x113c0038413059e) (w 0x10a4558886d000a 0x121427140158002 0x2fc3c285af126a 0xb9c50a85510de6)) (q (w 0x104c16782710516 0x2ac44368005089e 0xf543ba88b30852 0x1de41f2801d062e) (w 0x543bb87650f0e 0x1c6a01ac0070002 0x2a2c2a68785024a 0xc5c1ea8775006a))) (q (q (w 0xb3c00a87770516 0x113c2098271142a 0xf9400e809b000a 0x2ac443684290ef2) (w 0x154400387650002 0xcc1e740058f0e 0xd843be8465146a 0xb9c36680190136)) (q (w 0xfcc15b857d08a6 0x10a41c9892d0f0a 0x15440008ab110da 0x231c4a4401586e2) (w 0x663c282e7057a 0xfcc04e892f053a 0x4558886d0852 0x1e1c00280150eee)))) (q (q (q (w 0xe9c00b875c803b 0x4558886d002f 0x9c44a940338136 0x209a01ac0011562) (w 0xa7417382bd118e 0xcc3c28035013a 0x21b4214801d08a6 0x543bb80011562)) (q (w 0x230a00ec787000a 0x274153829d12ae 0xce558886d0852 0xfcc229809b002d) (w 0x114c4a980178852 0x74019827107e6 0x2ac44368429002a 0x5600287870002))) (q (q (w 0xaf402088c7117d 0x10a414182e70e1a 0x27404d8ab110da 0x7ca00ec00107e6) (w 0x1dcc07e823b1422 0x81410084d50eea 0x1bcc276845903f2 0x205c37f81e50efe)) (q (w 0x11943de869f12fe 0x154400387650efa 0x113c3c083d90136 0x10a4558886d08aa) (w 0x1e1c00280150002 0x2a441428018806b 0x154400e8777006a 0x113c1f9809d08aa))))))) (q (q (q (q (q (q (w 0x10a4558886d002a 0x22fa00cc001000a 0x1dfc44a877d0a46 0xb9c38682bd0082) (w 0x2ac443684290506 0x41f9809d0136 0xe60f68774806b 0xaf407284eb024a)) (q (w 0x12c41ce85490a9e 0xee3c385511522 0xa7c01ec0210a9d 0x21b421482bd05ce) (w 0xd442e340499562 0x1c943ea847d0ab2 0x148c22c8861123e 0x22544c2877d0922))) (q (q (w 0x1e142be80490efe 0x6401a87770076 0x26c1ec83f3013a 0x1400a8455089e) (w 0x4558886d0852 0xa002c787000e 0x1d7444d82e7055a 0xe441d2829d0136)) (q (w 0x113c22983710746 0x10a43bc841307ca 0x1d943c38ab110da 0x1e0c0218271000e) (w 0x25a001c001000a 0x2b5a00ac09b008e 0x114c1ec86f312ee 0x205c3788775002a)))) (q (q (q (w 0xaf4463869f0d2a 0x1e143bb875d05ce 0xe441d2829d0066 0x2ac443684290746) (w 0x9c400387650f0e 0x400287830086 0xd400e40198006 0x6422784550006)) (q (w 0x42148ab110da 0x205c2b28adc803b 0x1ef414f869f0bba 0xaf41c7879f05ce) (w 0x21b422a809b04e2 0x10c00180191562 0x1e0c2d680010852 0x8040944033800a))) (q (q (w 0x187401986f3040a 0x1c3b287870b5a 0x2ac4436844f07b2 0x10a400287830032) (w 0x256432640338002 0x9c452f879f08ae 0x143c180030086 0x2ac44368019089e)) (q (w 0xcc3c280010852 0x25a4040805a806b 0x1d7432a8381008e 0x1dd43b980c10fda) (w 0x81410088170c92 0xd446386f30d3e 0x1d943c380330f0a 0xf6422a809b000e))))) (q (q (q (q (w 0x1ddc558886d089e 0x143c18019003a 0xe72019c0010852 0x9c42d684b10872) (w 0xe040238882806b 0x1ddc04d80c10eba 0x153c27581250072 0xb9c13c829f13b6)) (q (w 0x1e1c558886d0852 0x205c17740398136 0x148c516869f0b72 0x1dfc44a877d08c6) (w 0x1e1401c82bd078e 0x743bb8033006a 0x1e0c0018043000e 0xf6422a809b000a))) (q (q (w 0x2ac44368019089e 0xd9a001c0010852 0x1dd2002c32b0506 0x343ae40078186) (w 0x218c229809b0eee 0x10a4558886d0006 0xe8c1c983a70002 0x46200cc3710002)) (q (w 0x26c006401d90c6 0xe943ae837108a6 0x21b421483910eee 0x69a006c0011562) (w 0xf641de86c910f2 0xb9c18b82ad001a 0x741c8829d0eee 0xc558886d0852)))) (q (q (q (w 0x363c180190002 0x114c04d80b90a85 0x2ac4436842910c6 0x1a7c40b80010006) (w 0x9c414e889a8033 0x10a400688c70032 0x1de40008ab110da 0x2ac4436802a801b)) (q (w 0x274431850f08a6 0xc558886d0852 0x59444d40198002 0x6400ec271053a) (w 0x2ac44368429001a 0xa82006c0030002 0x16bc19140198b62 0x205c4bf87bd050a))) (q (q (w 0x1b41e086cf113e 0x26c558886d0852 0x1a8a019c001062e 0x6140b081430ce6) (w 0x15642af8483067a 0xef422c806f055e 0x8c1af877d0782 0x1b04501891f0e4a)) (q (w 0x20944308279050a 0xcc3bf88c71136 0x1de400c8777062e 0xa3420383d908aa) (w 0x102c3b2878310c6 0x2ac4436800d089e 0x8e00180010852 0xab44128a0303c5)))))) (q (q (q (q (q (w 0xa0c14382e70f7a 0x1d9443183d90ef2 0x21b4006844f0816 0xc00084291562) (w 0xcc33c87768067 0x11543bc80230f0a 0x102c3b2878307b2 0x2ac4436800d089e)) (q (w 0x8e00180010852 0xae22a85030055 0x10a4558886d001a 0x8e01180010006) (w 0x1df418b852300a1 0x226c14182850eee 0x102c3b280230efe 0x113c1ec8863080e))) (q (q (w 0x21b42148783001a 0x1de400080031562 0x16e411e885e801b 0x6e40d987750ee2) (w 0xe943ae83a30f0a 0x1ef424980870086 0x10a444d8a5d0efa 0x1e041388ab110da)) (q (w 0x1e1414e82a706e2 0x400680430746 0xf0c4b583228047 0x1ddc173806d055a) (w 0x1de42da806b050a 0x115404d800d0086 0x113c205876507b2 0x10a4558886d0046)))) (q (q (q (w 0x1432019c0030002 0x102c3b284550136 0x10a4558886d089e 0x1a7c40b80030002) (w 0x1de401987bd0073 0x231c01c40338046 0x8e01187790066 0x10c011801d0055)) (q (w 0x10a4558886d001a 0x2b52015c0030002 0x1a5440b87850caa 0x207c34f85b90b5a) (w 0x118c2fb81250a46 0x276c3bb854f0efa 0x226c141829f050a 0x1154227802b0efe))) (q (q (w 0x10c1388023003a 0x21b42148779001a 0x3600080031562 0x32c09085a712b5) (w 0xfd449788ff0a32 0xfd417d844f07fe 0x2ac44368003001a 0x2312011c0010852)) (q (w 0x8c027809d0042 0x341fa8453089e 0x10a4558886d0006 0x205c00a40238002) (w 0xe443bb84530d3e 0x8c02183a50eba 0x21b400683f5089e 0x400184291562))))) (q (q (q (q (w 0x1df401f8058802b 0xbec3bf88c70a46 0x341fa8023002a 0x10a4558886d0006) (w 0x175c16440018002 0x167c30140038966 0x144409b80cd003e 0xe00185490a9e)) (q (w 0x9dc00f82d90c01 0xd1415384b30bae 0x180c28787f0801b 0x12c4259801f0c0a) (w 0x3342cf85e4802b 0x153c28881370396 0x4c455640238a92 0xae00f854d0c02))) (q (q (w 0x72c12f86190bc1 0xac2fb85110a8e 0x8c2598015003e 0x18041a482768047) (w 0x12cc00a801f05aa 0x1802015c2a50a8a 0x4c400f80cd0b3e 0x177a019c54b1316)) (q (w 0x4dc0e580cd0b3e 0x17e412f40398262 0xe428881cb0bbe 0xee18b83d48073) (w 0x152201fc1310105 0x74006827705b2 0x18c43ba8003068a 0x188c3c386290f0a)))) (q (q (q (w 0x1e04180862d0f02 0x74400f40498c5a 0x7e01586030bca 0xcc2f285110395) (w 0xbe413b859d0056 0x1e1c024802305e6 0x188c3ba87850f02 0x431886290c5a)) (q (w 0x189445087748093 0x1e0c1c98777062e 0x187c3c283a30086 0x7ac4e3404b8002) (w 0x12c22982cf05b2 0x1e143bc892f0726 0x18843c082fd0c3e 0x12e024877b0002))) (q (q (w 0x12c026c0c308a9 0x1dd4310878105fa 0x1dec00087870c4a 0xec3b2404b8092) (w 0x21e42fd403b8176 0x17fa027c1ab0ca2 0x1e0428785490bae 0xc5c02787750c5e)) (q (w 0x1ddc3ae878308a6 0xe9c021886305e2 0x41d1892f0726 0x12c024877b0ef2) (w 0x30c229404386e2 0x189c3c0805185fa 0x10c3c2862b0eea 0x218c024877b0002))))))))) (q (q (q (q (q (q (q (w 0x189c3c082fd003a 0x1dec00080430f0a 0x1dda00ec04b0092 0x1de43c180190076) (w 0x218c1ec801d1062 0x66024877b0096 0x16442f0825710bd 0x113c41880190b5a)) (q (w 0x12c024877b003a 0x1e04258803c8033 0x20c400c87750c5e 0x400e844f10c6) (w 0x66024877b0096 0x643c2862b000d 0x12c00e88310002 0x652003c0490ef6))) (q (q (w 0x123a00cc5b10062 0x6542f0895d0336 0x50442e40318b3a 0x1dc43b981f908f2) (w 0x16cc48886030efa 0x163c22b80310b5e 0xd7c13782790e56 0x13c391887906fe)) (q (w 0xc5c327865107c6 0x1ddc0d5803b008e 0xccc22685e70032 0xbdc178815f0f06) (w 0x21b431387850b3a 0x1de403680c10eba 0x18bc3ba80bb0eca 0x400382fd0f02)))) (q (q (q (w 0x1dec025801d1062 0x5c49740078092 0x51200bc6230ef6 0x1dd43c08003001a) (w 0xe3c386310c5a 0x1dec49783f507fd 0x400b87870006 0xbc44974003800e)) (q (w 0x134c34281dc802f 0x1e0c3b884590282 0x2b1c2d9877d0ee6 0x7e410882ad00d2) (w 0xf341e885df1332 0xd1c19f81cb0c06 0x9dc27585110efe 0xbcc00a8247049e))) (q (q (w 0x188c3ba87810f0e 0x5c3bd86310c5a 0x182400182a30f76 0x142001c0070002) (w 0x1e1c3ba878107ea 0x187c31586270ef6 0x400187850c52 0x8c3c34003800e)) (q (w 0x188c3ba87850f02 0x5e31886290c5a 0xfe413b859d003d 0x1e043c382f305f2) (w 0x18b431180170eea 0x16c407240178c62 0xe745458935057a 0x1e043ba80350962))))) (q (q (q (q (w 0x1e1c13b86210c4a 0x113c1fa83f107e6 0x202200cc0170ef6 0x18843c3834b064e) (w 0xbdc17e83f10f02 0x1dec00c82f110da 0xfd42cd4017802e 0x189c3bd87870f02)) (q (w 0x5c3c286290c3e 0xe00080070006 0x52003c0390065 0x1e043c38007001a) (w 0x18b431187750f0a 0x10a43bd86310c52 0xc30d86170002 0x431689c8801b))) (q (q (w 0x188c4e440158006 0x5e3c380030002 0x1e011802b000d 0x1c3ba86311391) (w 0x3400a8781002e 0xc00086170c36 0x1e1431489c8800f 0x60008003000e)) (q (w 0xe066820b115d 0x99413080f9023a 0x2dc3b24007845a 0x5610788ae801b) (w 0x174c00bc9870001 0x1e00380008033 0x2b4c00ec20b0199 0x52c4d28782803f)))) (q (q (q (w 0x13ac27684690efe 0x49407c853d0976 0x1e0400086110c1a 0x28043c140238922) (w 0x22f40cf83170057 0x5400f876501e6 0x212c320802304be 0x10f436a86db10fe)) (q (w 0x1de411c89610ee2 0x10bc2168777115e 0x174c00c80070136 0x8b430685db0bae) (w 0xdc43bd87870002 0x1d041284007854e 0x13b42be877f0f06 0x1b5c44585f30be2))) (q (q (w 0x543b283ed087a 0x99412f809b03f2 0x1e1425f80f901f6 0x1e04000822d0c1a) (w 0xa9c1b8877b0f0e 0xd1c2d44007800e 0x280441c40198bbe 0x67c3b84023915e)) (q (w 0xc61168a010472 0x1872019c22d0805 0x8b411c87710b66 0x4bc06640358002) (w 0x177c11a80268073 0x9e10581750ee6 0xee132811d1425 0x1d9401ec3ed1081)))))) (q (q (q (q (q (w 0x4306809b002a 0xee01d804383f2 0x98a023c37d0001 0x8c5064049825e) (w 0xb40d040238062 0x7c411c87710097 0x13e30b822d02da 0x1dcc02780230b51)) (q (w 0x1b5c44585f10402 0xcc3b283ed087a 0x183412f82610136 0xdc43c38001045a) (w 0x185c2ef83470af6 0x8c013803a8047 0xdc43c38001045a 0xdf430b85df0af6))) (q (q (w 0x1c3bd8001006a 0x161c10488588047 0x17cc17582ed093e 0x222c29f853d0bda) (w 0x10f436d86d70c82 0x1d9406683ed02b2 0x183409a80b7025e 0x26c09280010c22)) (q (w 0x1ddc18981fa804f 0x127c3be839f0b76 0x171c38c85cb040e 0x233c44587d50be2) (w 0x1b5436b86d910fe 0x2dc3b283ed087a 0x4306857d018a 0x1b143c140338136)))) (q (q (q (w 0x98401380170066 0x1dec000822d04be 0xa019c78506e2 0x4740008003826a) (w 0x41168265006b 0x13e42289668077 0x124c14684f90b99 0x16e43be82510ee2)) (q (w 0x1dfc00b85b50b6e 0x222c3ea85f309da 0x1e0c21e86d70db2 0x15f42c4858707da) (w 0x26c00a80430eca 0x183401981f90076 0x1e141b8877b0002 0x156c0be8142802f))) (q (q (w 0x18dc375866d08b6 0x81c100849f0c7a 0x17c42e387190b96 0x1b64467888b0faa) (w 0xfb421e86d50dae 0x18342be80b70eca 0x13ec276809b0002 0x297417289f08067)) (q (w 0x14605e875c8077 0x161c176839f0376 0x1c642e685410b12 0x1f5401d877d0926) (w 0x10f436d86d90c82 0x1e0c05b876507da 0x13ac276877f0066 0x984092809b004e))))) (q (q (q (q (w 0x1844116860d04be 0x9e1b887810002 0x15c4067845708fd 0x1563088a010062) (w 0x1dfc01d877d0926 0x222c2f984eb09da 0x10f436a86d70f7e 0x15ec2be83ed0f06)) (q (w 0x26c00a80430eca 0x9c0fc803504ca 0x8b430680170c2e 0xdc43bd87810002) (w 0x6f401c40178f0a 0x3d400082390ee2 0x4116802784c6 0x1734027873a806b))) (q (q (w 0x6a41b880010c1a 0x8d40e087708073 0x83c10f8773019a 0x18d42f8403b82de) (w 0xe2027c60d0afa 0x1a0c3be403987da 0x13c3c180390926 0x7e401d876507da)) (q (w 0xdc4000822d006a 0x16605b80398352 0x15f43be86830f05 0x1f542e685cb0926) (w 0x1d941f6843d0db2 0x183401c809b00b2 0x6a41b88001045a 0x280420480448073)))) (q (q (q (w 0x14fc175842f0eee 0x15ec2c48587073e 0x172c249849f093a 0x21fc32087d50b9a) (w 0x183436a86db0db2 0x11630b80010c22 0x166000860d12cd 0x16e2f985350b99)) (q (w 0x1e0c44587d5008a 0x16402786d70db2 0x7e401d876507da 0xee0d480010c1a) (w 0x13e32c86690255 0xe7c02285f30222 0x15f42c485870f06 0x17342e5849f093a))) (q (q (w 0x1b5c36c888b0faa 0x2dc3b283ed00b2 0x6a401c803b006a 0x1c0118785002e) (w 0x1e1c3c080010c1a 0x1e1b8877b0486 0xe7a00bc07703e1 0x1d92011c5890b0e)) (q (w 0x17b201cc3ed002a 0x4306857d0066 0x361f6800c8067 0x8e405281e70ee1) (w 0x474001403b887a 0xe116826104ca 0x443c140598002 0x10b42ca87770ef2))))))) (q (q (q (q (q (q (w 0x4bc30e80cd085e 0x14f427584ed0efe 0x178c2f0849101f2 0x1904308822d0b66) (w 0x4306843d0db6 0x7c202fc1250136 0x28042dc804b8096 0x17c3c280330f06)) (q (w 0x222c45782390ee2 0x26c306843d0dae 0x1e04000822d04be 0x1e1c3bd800700b2) (w 0x440f2877880bf 0x16c447787830eee 0x18342f086170b5a 0x1543be40118002))) (q (q (w 0x8c018849d01b2 0x7c3b880df0b72 0x1e0c2bd88af0472 0x1dfc00887850066) (w 0x17cc2bd84eb09da 0x17c0fc825d0086 0x1b5436b87bf1116 0x1e04000860d087a)) (q (w 0x1dec00380590136 0x1aa406e40118f0e 0x51c3bb819f085e 0x4bc3ae80cd06f6) (w 0x16cc2f180f9017a 0x8b445782390ee2 0xe2402840238002 0x97c01180318f0a)))) (q (q (q (w 0x692011c001045a 0x1e242f180f300ae 0x8e400f87770ee2 0x2f43ae88af06f6) (w 0x8c12e8001045a 0x1c02c80110062 0x16cc2f140078ef6 0x16400680068023)) (q (w 0x72a003c77b0f0e 0x114341401f825e 0x124c2be877d0f06 0x1b643ea85cd0b96) (w 0x8e000822d0c1a 0xc612c820d0395 0x8c44587d500b5 0x430686d70db2))) (q (q (w 0xc43c2803b0067 0x4306803503f2 0xe401340358352 0x1e04000822d006a) (w 0xd60e189dc804f 0xe63c283890eba 0xe4018801f04c5 0x7e000822d004e)) (q (w 0x81c2e680e9009d 0x8c3b287d50222 0x10f401980b70db2 0x1e1c3c080010c1a) (w 0x1e1404d81a90486 0x1dec003801f008e 0x1c00f800d0f0e 0x1e1200fc7870ef6))))) (q (q (q (q (w 0x1d7400f8389008e 0x1dec0008007006a 0x7e1a28920800f 0x21ca00ec20d0039) (w 0x7f4309860b035a 0x9e0988ad28047 0x1062011c1410045 0xd242d3403186f2)) (q (w 0x1722019c6050c02 0x195c419403991c6 0xd445a403b8ae2 0x153c16b851a806b) (w 0x11ec2e540438a96 0x183418b8030808b 0x169448285a68063 0xf7c1f0876e808f))) (q (q (w 0x146184854e809f 0x13c3b483ed0f51 0x184c3068044809f 0x15616c8518808b) (w 0x180a027c04f0ed5 0xb1c498405580aa 0x14ec08880e702c6 0x188429e85ef0bda)) (q (w 0x8ec108825e80b3 0x17e16a841080b7 0x2772030c1d100b5 0x7145694063828e) (w 0x19e464877a80cb 0x16fc3c283810eed 0x1a63b8875d0b66 0xf5a008c1c50021)))) (q (q (q (w 0x108445e406b885e 0x1c62dc89fe80df 0x12003c8d3000d 0x107c2ec4005885e) (w 0x8e054802280e7 0x1a2203ac62511a1 0x10b44ab40778476 0x162db800480f3)) (q (w 0x1f632b85ab0ae1 0x1fe3cd820500e9 0x146a040c8450879 0x6f4066408384e2) (w 0x112430e40878382 0x20e04184bc8113 0xf6309860d0079 0x192045c08704c1))) (q (q (w 0xd1c53140658262 0x12cc53880110bbe 0x54c066813700c2 0x16cc0e2822d00c6) (w 0x18645789dd00ca 0x231404483630759 0xd1c02e854f0c3a 0x9942d980110bbe)) (q (w 0x194066405d838a 0x67c042805d026e 0x16cc0e280610342 0x17611688af13ba) (w 0x68402e820b0f99 0x8b42d981c500c2 0x230202ec9dd115e 0xc2030c0cb0212)))))) (q (q (q (q (q (w 0x1d943bd877700da 0xc63c187850ef2 0x22bc10580630095 0x1964ee81bd045a) (w 0x7c401680dd0339 0x18c03285bd010b 0x8b4064820b037a 0x97a031c9dd115e)) (q (w 0x15f402281a9007e 0x1dec3c389610712 0x1e0c3ae87850ef2 0x17445785a5045a) (w 0x140c019406580c6 0x226031805d00ca 0x2402046c5031235 0x54c00b408f826e))) (q (q (w 0x8b410780b30112 0x5e04d88af13ba 0xb406681c10341 0xc2c005402d820a) (w 0x2e079854b0a9e 0x97412d819f00e2 0x1f4230802d03de 0x277411681530b72)) (q (w 0xb6457806300ba 0x67a01fc063007d 0x152a038c1530b72 0x1c40fb80f309ba) (w 0x5442dc807d005a 0x8b40318ad3019a 0x22bc4ee805d007e 0x277402b80308127)))) (q (q (q (w 0x21d40184095809e 0x8b40a88093012a 0x26c02e89dd115e 0x2982018c017009e) (w 0x70403280cd005a 0x2774018803504b6 0xb604d88af00c6 0x2242a6859700bd)) (q (w 0x140c300808d006a 0x5c016805b1446 0x5e04d88af007e 0x70406681051545) (w 0x18c4ee822d04b6 0x12d404e402d915e 0xbf42a740318c1a 0x33418685050062))) (q (q (w 0x18c01f802d15a6 0x33200bc8af002e 0x5c13280770382 0x18c4ee88af045a) (w 0x1dc0434017807e 0x2774457822d04ca 0x21c4ee402d807e 0x1ddc039802a8063)) (q (w 0x2314227842703de 0x1e1c209809d07ca 0x153408d85110a26 0x2ac43b2830900da) (w 0x1de4116860d0176 0x1cec1ef8080809f 0x124428885cd0f0e 0x184c306854f0a9a))))) (q (q (q (w 0x15f401581ee80bf 0x152c08d85110f0e 0x1b643ea85cd0922 0x17c17484410fd6) (w 0x1834027877b0712 0x6a404d8613045a 0x1d743bc878504b6 0xfc02e88af006a)) (q (w 0x332027c031005a 0x18c457804f15a6 0x10bc30e404f807e 0x1bc18b87770b7e) (w 0x15f42f887431096 0x17e1f2822d0c1a 0x1c403e80d908c5 0x1e0c01580658b72))) (w 0x1de43c3876500be 0xae0e0822d0f0a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,770110),(1,106115221422143),(2,1094495120471548105),(3,138554573062337),(5,8966203116537467183271),(6,869283247157944413),(8,1121523865061171383),(10,106115556941887),(11,1085496717443866687),(12,623997044508990752148120076468),(14,106115557187752),(15,1013431426891849928),(17,284754923422195782868470538262),(18,1080994218402029740),(19,1085473625619234989),(20,15100813375),(21,2810231494007185006693020715095884732603818044),(22,132504104468543),(24,106115288629311),(25,9335169527061367193780),(26,12416393279),(27,9298244509318241714379),(28,316949224343263289145656016946),(29,76171477328801312108126386),(30,309520072249178594676352221213),(31,132504104607807),(33,9298244509318241452204),(34,299616551934913580619765579808),(35,9150688575525389566132),(36,869299194305028256),(37,74355948515827250506424498),(38,1013431976446263489),(39,1085487369917104191),(40,1085495068646342832),(42,76473561182727483963179180),(44,517290344743221007296269163893674205675577),(45,1139516821147680944),(46,136905372475455),(48,1053948428227633333),(49,12953493567),(50,343045836853380250619759436039327902482601),(51,136354475982937),(52,135799887306806),(53,132505581207753),(56,8965973406568729206950),(58,309520072064607570598071566368),(59,1085473625619144864),(60,129207314809030),(63,41874454682641026013584121483919360029),(65,623996741945458426917663637672),(66,569509848984524667351857512616),(67,106115288719532),(69,7121298999747462660256),(71,8892199942722308989097),(78,123708749971584),(129,2140056523923073073162),(150,118211661627592),(255,1108019113090236533),(390,132506990682288),(545,9187347847901661814944),(613,132505111232621),(827,309521584070648513799190675530),(855,1139544861915447469),(883,9076811512392852275350),(894,3383659),(937,1108009217821319318),(945,1116976274834137143),(971,74658253712653060462321693),(974,9150449786876590481433),(975,9298240006267967594700),(976,1112455085839638614),(990,16108011631),(991,3383655),(998,855787295844221079),(1002,3449209),(1021,127008492732599),(1024,1785951),(1026,968379483135352889),(1035,3547423),(1050,2596448044913134050547204306174000),(1059,8892199942722040438944),(1062,8301989710652933456032),(1065,127008492757175),(1069,123709890978001),(1071,16510623934),(1099,9076798003793396162710),(1107,1753183),(1111,1523775),(1112,1134992872366907451),(1114,1572927),(1117,9150670557827942449320),(1129,1835103),(1130,309517654766519300482801418300),(1148,8191322758109338321049),(1157,1112512817717248160),(1173,1013429227600117964),(1174,123709622509772),(1180,122060556427466),(1213,16577749207),(1222,13356005721448725102666),(1224,21944680454),(1229,123709622419609),(1231,135254829916343),(1240,123705863905343),(1262,1491007),(1269,135254829965499),(1290,1067476821644869837),(1299,129207717552333),(1358,9076798003793396162758),(1361,104466222637226),(1368,15101239424),(1382,1139544862318100653),(1385,869297544769175725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1240926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xaa02fc15300c9 0x97c02d81f9002a 0x8b400b804f0382 0x18c02e89dd115e) (w 0x5440cf4017807e 0x26c4033402b845a 0x2854186404f80d2 0x26c4558809d075e)) (q (w 0x12d4027803d0ef6 0xac30b85bf0086 0x1e1c3b287830afa 0x27740bd860d0f0a) (w 0x2b4c02d809b00ba 0x97c00a81f9115e 0xae016803f045a 0x16c01580f30085))) (q (q (w 0xae01f88af15a6 0x13e2df842b133d 0x2ac404e84b500a1 0x19c01e4051944e) (w 0x1e0c2be80510ef6 0xac02787850eca 0x26c02e89dd0c1a 0x97c00a81f9002e)) (q (w 0x16c3c3802d045a 0x17a00ac03f115e 0x277400a80710016 0x22bc02d806300ba) (w 0x2b4c066803f045a 0x2e01f8063115e 0x5628880471599 0x15340c8811b03dd)))) (q (q (q (w 0x8b421282fd0c3a 0x96c4578017007e 0x27740058031005a 0xf2c0ff80448057) (w 0x118c3b287fb07da 0x7bc01d807b020a 0x8b40a985b903e2 0x1d743c283890352)) (q (w 0x34022403b806a 0x1e1c01d87830afa 0x6a400b809b115e 0x2774018802d04b6) (w 0x1e14015877b0712 0x2c01a875d00ba 0xf642bd8044801b 0x343028acd002f))) (q (q (w 0x26c015877b0712 0xc4016825b0352 0xd43ae805d0f0a 0x46c551400d8016) (w 0x2c12d8031001a 0x2e11688af005a 0x22bc106822d0091 0x3606189dd010e)) (q (w 0xe00680c30005 0x1e4a006c1470199 0x32015c7910afa 0xe2016c12f026a) (w 0x15430040318c1a 0xcc01285a6806b 0x47c0194025806a 0x20c0214035804a))))) (q (q (q (q (w 0x4600c80108073 0x7ba00cc8af0001 0x242a01dc2110476 0x1d8201ec0c11336) (w 0x33201fc7630f3a 0x2c0034043822e 0x1c400840458002 0x70406480ed01f2)) (q (w 0x1260e088468023 0x1aba027c23d0885 0x88428580470442 0x9c0068084808f) (w 0x11a006c211047a 0xbc3e640278196 0x560658014808f 0x332008c5b30021))) (q (q (w 0x8f402440518236 0x1563fd87bc8093 0x8f410580110199 0x1642e44011823a) (w 0x7600e801880b3 0x22ea02ec23d011d 0x30c02240398072 0x1c0018000808b)) (q (w 0x8f400e808a8007 0x1dc00c401d8092 0xe0228003003a 0x135407080130205) (w 0x1efc37e847f09a6 0x173441a85810e66 0x1d7409e83810062 0x1440d481c30076)))) (q (q (q (w 0x31c0858ad309d6 0x94019803508b2 0x8440eb80610efe 0x1e143c084930f06) (w 0x4d401680848027 0x9c0438211047a 0x4c013808704be 0x8443bb80010efa)) (q (w 0x4e11e800300aa 0x4e00985bf13d5 0x4c00ec5b90c39 0x6f40064013847a) (w 0x84402e8015019a 0xc11e8013003a 0x264413f40038032 0xe4298002801b))) (q (q (w 0x4e2df8057112d 0x1d9a00ac92d11a5 0x1d200cc61300fe 0x16200cc0191162) (w 0x1bf43ea87150e86 0x19dc4c683850e02 0x13b4249860f0c16 0x4b4373401d88b2)) (q (w 0x52012c2b70ea6 0x4c012893907e6 0x16fc469841700ae 0x62009c801114e) (w 0x7a00cc6130372 0xadc496401f8722 0x9e061803e804b 0x105c49c802511a5)))))) (q (q (q (q (q (w 0x229c20b88d3089e 0xac00e878a804b 0x1e343ca87910ebe 0x9200ec0130f1e) (w 0x9640088d305fe 0x2a72018c0c311a5 0x105c00a82770506 0x234c01283f107e6)) (q (w 0xe441b2884c802b 0x2012019c8d30896 0x1ac1e383690186 0x105c22a80250506) (w 0xfc41f9827711a6 0x7201ac8d3004a 0x762e0841711f2 0x6bc3ae803d0ee9))) (q (q (w 0xab41e3801d0366 0x105c13b828305ce 0xfd43cf85bb07e2 0xd44bd88d307e6) (w 0x941f880150066 0x14c013401d91a6 0xa0c17383c706d2 0x542d8879304ee)) (q (w 0x105c00e892b08aa 0x941f883f30026 0x7c012401d91a6 0x24006401f91a6) (w 0x11f423f84d9001e 0x205c3df86fd0122 0x11642e4873d0e66 0x1e443c5878d0056)))) (q (q (q (w 0x183c309860b0f2a 0x15f43c140098026 0x1e6a006c7750032 0x343da876f0046) (w 0xe4090811b03e6 0xc43ba80210a9a 0xfdc1fa83d90eba 0x234c01286190136)) (q (w 0x741a7800911f2 0x16ec2d884550136 0x12441e482ad051a 0xfd403c8037096a) (w 0xa0c1e383690082 0xfcc13b806b003e 0x54469802507e2 0x132c46a4009882e))) (q (q (w 0x1e8401887970042 0x243db876d0f5e 0xf1c1e48369005e 0xa0c0358079055a) (w 0xfcc1fa83d904ee 0x11541a783f707e2 0x16c44698025003e 0x132004c417002a)) (q (w 0x1e1a007c8d3082e 0x8ac08481f3001a 0xaac25c80c9018e 0xfdc3ae800f0036) (w 0x9dc30c84550136 0xfc41f983d907ea 0xb9c01283c911a6 0xb9c1e388f9082e))))) (q (q (q (q (w 0x1e7c1f882770506 0x16ec00483f512f6 0xfcc00f80150b62 0x3620b802511a6) (w 0x7e410081f10f31 0x1ebc22c84ed11aa 0x1edc3b687ad0f62 0xda4017800d0f66)) (q (w 0xb9c15683c70792 0x243cf82770506 0x18644bd85b10b76 0xf6420b801f002a) (w 0xfdc1f883f307ea 0x9da004c02511a6 0xfcc004892d000a 0x16469802507e2))) (q (q (w 0x14012885b11a5 0x4002c801114e 0xe00280028003 0x98c13080f50085) (w 0x13c0088264800b 0x2c0004009838a 0x844023400d800e 0x185c0e281a1001a)) (q (w 0x12a007c1510c36 0x460a886170c36 0x4600882110019 0xe2430080170c09) (w 0x1dec3ae800d0f0a 0x46c002809b0002 0x6f4043820d03de 0x3c00881a90386)))) (q (q (w 0x22002c61b02a2 0x1a004c04f0422 0x844005822d10be 0x1e1168047116a) (w 0x2e30b85b30005 0x18340058007115d 0x1e11c8771116a 0x183400184290009)) (q (w 0x16a001c8b513ba 0x7140d0800d005a 0x8b400180090052 0x22d44ee800b000e) (w 0x88af0c1a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h71 h72 h103 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u69 := (R u103 (R u72 (R u71 Z330 71) 72) 103)
  have u67 := (R u103 (R u72 (R u71 Z333 71) 72) 103)
  have u79 := (R u103 (R u72 (R u71 Z335 71) 72) 103)
  have u87 := (R u103 (R u72 (R u71 Z336 71) 72) 103)
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3963 u23 23) u79 79) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s1240926 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1510,Z2365,(R (R Z3225 u125 125) u128 128)⟩,⟨Z677,(R (R Z1769 u33 33) u39 39),(R Z2619 u59 59),Z3589⟩,⟨Z1043,(R u103 (R u72 Z2047 72) 103),(R Z2779 u50 50),Z3805⟩,⟨Z1344,Z2233,Z2969,(R (R Z4030 u23 23) u87 87)⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),Z1541,(R u63 (R u15 Z2398 15) 63),(R u63 Z3266 63)⟩,⟨(R u15 Z781 15),(R u98 Z1829 98),(R Z2670 u50 50),Z3639⟩,⟨(R u82 Z1120 82),Z2093,(R u63 Z2811 63),Z3833⟩,⟨Z1390,Z2265,Z3007,Z4118⟩⟩,⟨⟨Z512,(R (R Z1600 u79 79) u87 87),Z2460,Z3335⟩,⟨Z822,Z1905,Z2700,Z3722⟩,⟨Z1248,(R u98 Z2148 98),Z2884,Z3868⟩,⟨Z1425,(R Z2299 u61 61),Z3071,Z1425⟩⟩,⟨⟨Z613,(R Z1655 u128 128),Z2525,Z3496⟩,⟨(R u18 Z971 18),(R u103 (R u71 Z1988 71) 103),Z2745,Z3764⟩,⟨(R u18 Z1297 18),Z2198,Z2940,Z3925⟩,⟨(R Z1473 u61 61),Z2333,(R Z3120 u128 128),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1520,Z2370,(R u63 Z3234 63)⟩,⟨Z720,(R u103 Z1789 103),(R Z2641 u119 119),Z3596⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2054,Z2787,Z3816⟩,⟨(R Z1364 u59 59),Z2242,Z2978,Z4039⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1547,(R u127 (R u103 Z2416 103) 127),(R u63 Z3270 63)⟩,⟨Z789,(R u98 Z1841 98),Z2679,Z3651⟩,⟨Z1200,(R u73 Z2100 73),Z2860,Z3841⟩,⟨Z1394,Z2269,(R Z3016 u114 114),Z4132⟩⟩,⟨⟨Z522,Z1628,Z2470,Z3439⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z2706,Z3737⟩,⟨Z1265,(R u98 Z2160 98),(R (R Z2906 u119 119) u128 128),Z3876⟩,⟨Z1432,Z2311,(R Z3093 u59 59),Z1432⟩⟩,⟨⟨Z618,(R u34 Z1719 34),Z2594,Z3546⟩,⟨(R u18 Z983 18),Z2011,(R (R Z2752 u119 119) u125 125),Z3773⟩,⟨(R u82 Z1316 82),Z2218,Z2948,Z3951⟩,⟨Z1481,Z2343,Z3194,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1530,Z2377,(R u63 Z3245 63)⟩,⟨(R u15 (R Z745 u7 7) 15),(R u34 Z1801 34),Z2647,Z3616⟩,⟨(R u18 Z1087 18),Z2065,Z2794,Z3823⟩,⟨Z1371,Z2254,Z2992,Z4047⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u63 Z1560 63),Z2435,(R u63 Z3274 63)⟩,⟨(R u72 Z814 72),Z1872,Z2690,Z3670⟩,⟨Z1223,(R u73 Z2109 73),Z2869,Z3854⟩,⟨Z1403,Z2274,(R u127 Z3050 127),Z4163⟩⟩,⟨⟨(R u73 Z541 73),Z1634,(R Z2484 u128 128),Z3463⟩,⟨Z926,(R u98 Z1937 98),Z2716,Z3745⟩,⟨(R u73 Z1273 73),Z2172,Z2912,Z3881⟩,⟨Z1438,(R Z2325 u125 125),Z3100,Z1438⟩⟩,⟨⟨(R u15 Z632 15),(R u98 Z1735 98),Z2601,Z3560⟩,⟨(R u82 Z999 82),(R u103 Z2039 103),Z2757,Z3789⟩,⟨(R u82 Z1329 82),Z2223,(R Z2960 u125 125),(R (R Z4017 u23 23) u87 87)⟩,⟨(R Z1496 u125 125),Z2356,(R Z3200 u61 61),(R Z1496 u125 125)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z382 71) 72),Z1536,(R u63 Z2385 63),(R u127 Z3259 127)⟩,⟨(R u15 (R Z750 u7 7) 15),(R u34 Z1813 34),Z2655,Z3632⟩,⟨(R u82 Z1107 82),(R (R Z2086 u9 9) u33 33),(R Z2802 u114 114),Z3828⟩,⟨Z1379,Z2258,Z2998,Z4063⟩⟩,⟨⟨(R u73 Z455 73),(R u63 (R u15 Z1572 15) 63),Z2453,Z3325⟩,⟨(R u72 Z818 72),(R u103 Z1881 103),(R Z2695 u114 114),Z3716⟩,⟨(R u72 Z1227 72),(R u34 Z2125 34),Z2878,Z3861⟩,⟨Z1413,Z2283,(R u127 Z3057 127),Z1413⟩⟩,⟨⟨Z571,Z1640,Z2499,Z3488⟩,⟨Z952,(R u98 Z1948 98),(R Z2726 u61 61),Z3760⟩,⟨Z1288,(R Z2191 u59 59),(R (R Z2933 u59 59) u61 61),Z3885⟩,⟨Z1453,Z2329,Z3113,Z1453⟩⟩,⟨⟨(R u73 Z651 73),Z1746,Z2610,Z3575⟩,⟨(R u82 Z1009 82),(R u103 Z2043 103),Z2767,Z3799⟩,⟨Z1337,Z2229,(R Z2964 u125 125),(R (R Z4024 u23 23) u87 87)⟩,⟨Z1500,Z2361,Z3221,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1515,Z2367,(R (R Z3226 u125 125) u128 128)⟩,⟨Z694,(R u103 Z1777 103),(R Z2620 u59 59),Z3591⟩,⟨(R (R Z1044 u17 17) u23 23),Z2051,Z2781,Z3806⟩,⟨Z1346,Z2235,Z2971,(R (R Z4031 u23 23) u87 87)⟩⟩,⟨⟨(R u72 (R u71 Z388 71) 72),Z1542,(R u63 (R u15 Z2401 15) 63),(R u63 Z3267 63)⟩,⟨(R u15 Z783 15),(R u98 Z1836 98),(R Z2671 u50 50),Z3641⟩,⟨(R u82 Z1121 82),(R u73 Z2094 73),(R u63 Z2817 63),Z3835⟩,⟨Z1391,Z2266,Z3010,Z4121⟩⟩,⟨⟨(R u15 Z517 15),Z1606,Z2461,Z3337⟩,⟨(R u72 Z823 72),(R u34 Z1906 34),Z2701,Z3724⟩,⟨(R (R Z1256 u9 9) u17 17),(R u98 Z2151 98),Z2885,Z3873⟩,⟨Z1426,(R Z2300 u61 61),Z3085,Z1426⟩⟩,⟨⟨Z614,(R Z1656 u128 128),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3505⟩,⟨(R u18 Z972 18),(R u103 Z1989 103),(R (R Z2747 u119 119) u125 125),Z3765⟩,⟨(R u18 Z1299 18),Z2203,Z2941,Z3938⟩,⟨Z1474,Z2338,(R Z3122 u128 128),Z1474⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z1527,Z2371,(R u63 Z3235 63)⟩,⟨Z722,(R (R Z1796 u67 67) u97 97),(R Z2642 u119 119),Z3613⟩,⟨Z1076,(R u72 Z2056 72),Z2788,Z3817⟩,⟨(R Z1366 u59 59),Z2250,(R Z2989 u50 50),Z4044⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1552,(R u127 Z2420 127),(R u63 Z3271 63)⟩,⟨Z790,Z1850,Z2680,Z3661⟩,⟨(R (R Z1203 u8 8) u23 23),Z2102,Z2862,Z3847⟩,⟨Z1397,Z2270,(R Z3017 u114 114),Z4140⟩⟩,⟨⟨(R u15 Z530 15),Z1629,Z2474,Z3458⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z2710,Z3738⟩,⟨(R u73 Z1267 73),(R u98 Z2163 98),(R (R Z2907 u119 119) u128 128),Z3878⟩,⟨Z1433,Z2315,(R Z3094 u59 59),Z1433⟩⟩,⟨⟨(R u15 Z621 15),(R u34 Z1720 34),Z2595,Z3551⟩,⟨(R u18 Z985 18),Z2025,Z2753,Z3774⟩,⟨(R u82 Z1319 82),Z2219,Z2952,Z3952⟩,⟨Z1484,Z2344,Z3195,Z1484⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1532,Z2380,(R u63 Z3246 63)⟩,⟨(R u15 Z747 15),(R u34 Z1802 34),Z2652,Z3618⟩,⟨(R u18 Z1089 18),Z2067,Z2795,Z3825⟩,⟨Z1372,Z2255,Z2994,Z4048⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u63 (R u15 Z1563 15) 63),Z2446,Z3317⟩,⟨Z815,(R (R Z1874 u33 33) u39 39),Z2691,Z3690⟩,⟨(R u72 Z1224 72),Z2117,Z2871,Z3858⟩,⟨Z1404,Z2275,(R u127 Z3051 127),Z4165⟩⟩,⟨⟨(R u73 Z542 73),Z1635,(R Z2485 u128 128),Z3464⟩,⟨Z937,(R u98 Z1938 98),(R Z2721 u61 61),Z3756⟩,⟨Z1274,Z2174,Z2921,Z3882⟩,⟨Z1439,(R Z2326 u125 125),Z3105,Z1439⟩⟩,⟨⟨(R u15 Z633 15),(R u98 Z1736 98),Z2604,Z3561⟩,⟨(R u82 Z1000 82),(R u103 Z2040 103),Z2761,Z3791⟩,⟨(R u82 Z1331 82),Z2224,(R Z2961 u125 125),(R (R Z4018 u23 23) u87 87)⟩,⟨(R Z1497 u125 125),Z2357,(R Z3201 u61 61),(R Z1497 u125 125)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z384 71) 72),Z1538,(R u63 Z2388 63),(R u127 Z3262 127)⟩,⟨Z777,(R u98 Z1826 98),Z2656,Z3633⟩,⟨(R u82 Z1109 82),(R (R Z2088 u9 9) u33 33),(R Z2804 u114 114),Z3829⟩,⟨Z1384,Z2259,Z3001,Z4064⟩⟩,⟨⟨(R u73 Z486 73),(R u127 Z1583 127),Z2456,Z3327⟩,⟨Z819,Z1886,(R Z2696 u114 114),Z3718⟩,⟨(R u72 Z1228 72),(R u34 Z2128 34),Z2880,Z3863⟩,⟨Z1414,Z2294,(R u127 Z3061 127),Z1414⟩⟩,⟨⟨Z588,Z1644,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3489⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R u98 Z1950 98),Z2732,Z3761⟩,⟨(R u18 Z1290 18),(R Z2193 u59 59),(R (R Z2934 u59 59) u61 61),Z3886⟩,⟨(R Z1469 u61 61),Z2330,Z3117,(R Z1469 u61 61)⟩⟩,⟨⟨Z654,Z1754,Z2613,Z3577⟩,⟨(R u82 Z1011 82),(R u103 (R u72 Z2044 72) 103),Z2768,Z3800⟩,⟨Z1341,Z2230,Z2965,(R (R Z4025 u23 23) u87 87)⟩,⟨Z1502,Z2362,Z3222,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1516,Z2368,(R (R Z3227 u125 125) u128 128)⟩,⟨Z718,(R u103 Z1778 103),Z2623,Z3594⟩,⟨Z1058,(R u72 Z2052 72),Z2782,Z3810⟩,⟨Z1355,Z2239,Z2972,(R (R Z4032 u23 23) u87 87)⟩⟩,⟨⟨(R u72 Z405 72),Z1545,(R u127 Z2411 127),(R u63 Z3268 63)⟩,⟨(R u15 Z784 15),(R u98 Z1837 98),(R Z2673 u50 50),Z3642⟩,⟨Z1182,Z2096,(R (R Z2829 u23 23) u39 39),Z3837⟩,⟨Z1392,Z2267,(R Z3013 u114 114),Z4122⟩⟩,⟨⟨(R u15 Z518 15),Z1618,Z2463,Z3339⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),Z2703,Z3733⟩,⟨(R (R Z1259 u9 9) u17 17),(R u98 Z2154 98),Z2897,Z3874⟩,⟨Z1427,(R Z2302 u61 61),Z3091,Z1427⟩⟩,⟨⟨Z616,(R Z1657 u128 128),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3506⟩,⟨(R u18 Z974 18),(R u103 Z1995 103),(R (R Z2748 u119 119) u125 125),Z3767⟩,⟨(R u18 Z1303 18),Z2204,Z2946,(R (R Z3943 u23 23) u87 87)⟩,⟨Z1475,Z2339,(R Z3123 u128 128),Z1475⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z1528,Z2374,(R u63 Z3236 63)⟩,⟨Z723,Z1799,(R Z2645 u119 119),Z3614⟩,⟨(R u18 Z1077 18),(R u72 Z2057 72),Z2789,Z3818⟩,⟨(R Z1367 u59 59),Z2252,(R Z2990 u50 50),Z4045⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1553,(R u127 (R u103 Z2422 103) 127),(R u63 Z3272 63)⟩,⟨Z793,Z1852,Z2681,Z3663⟩,⟨(R (R Z1205 u8 8) u23 23),(R u73 Z2103 73),Z2865,Z3848⟩,⟨Z1400,Z2271,(R u127 Z3045 127),Z4156⟩⟩,⟨⟨(R u15 Z531 15),Z1630,Z2476,Z3460⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1932 98),Z2712,Z3739⟩,⟨Z1268,Z2166,(R (R Z2909 u119 119) u128 128),Z3879⟩,⟨Z1436,(R Z2323 u125 125),(R Z3096 u59 59),Z1436⟩⟩,⟨⟨(R u15 Z622 15),(R u34 Z1723 34),Z2597,Z3553⟩,⟨(R u82 Z997 82),Z2028,Z2755,Z3784⟩,⟨(R u82 Z1323 82),Z2221,Z2958,Z3959⟩,⟨Z1487,Z2345,(R Z3198 u61 61),Z1487⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z1533,Z2381,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨(R u15 (R Z748 u7 7) 15),(R u34 Z1810 34),Z2653,Z3619⟩,⟨(R u18 Z1094 18),Z2070,Z2799,Z3826⟩,⟨Z1373,Z2256,Z2995,Z4049⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u63 Z1566 63),Z2448,Z3318⟩,⟨Z816,(R (R Z1875 u33 33) u39 39),Z2692,Z3697⟩,⟨(R u72 Z1225 72),(R u34 Z2119 34),Z2872,Z3859⟩,⟨Z1407,Z2276,(R u127 Z3055 127),Z4166⟩⟩,⟨⟨Z548,Z1637,(R Z2486 u128 128),Z3465⟩,⟨(R (R Z938 u17 17) u23 23),(R u98 Z1942 98),(R Z2722 u61 61),Z3758⟩,⟨(R u73 Z1277 73),Z2179,Z2922,Z3883⟩,⟨Z1440,(R Z2327 u125 125),Z3106,Z1440⟩⟩,⟨⟨(R u15 Z634 15),(R u98 Z1739 98),Z2606,Z3572⟩,⟨(R u82 Z1007 82),(R u103 (R u72 Z2041 72) 103),Z2762,Z3793⟩,⟨(R u82 Z1332 82),Z2226,Z2962,(R (R Z4019 u23 23) u87 87)⟩,⟨(R Z1498 u125 125),Z2358,(R Z3202 u61 61),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z385 71) 72),Z1539,(R u63 (R u15 Z2392 15) 63),(R (R u127 (R (R Z3263 u119 119) u125 125) 127) u128 128)⟩,⟨(R u15 Z778 15),(R u98 Z1827 98),Z2664,Z3635⟩,⟨(R u82 Z1113 82),(R (R Z2089 u9 9) u33 33),(R Z2805 u114 114),Z3830⟩,⟨Z1388,Z2261,Z3003,Z4077⟩⟩,⟨⟨(R u73 Z489 73),(R u127 Z1586 127),Z2458,Z3328⟩,⟨(R u72 Z820 72),(R u103 Z1892 103),(R Z2697 u114 114),Z3719⟩,⟨Z1235,(R u34 Z2131 34),Z2881,Z3864⟩,⟨Z1421,(R Z2297 u61 61),(R u127 Z3062 127),Z1421⟩⟩,⟨⟨Z598,Z1646,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3493⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u103 Z1985 103),Z2733,Z3762⟩,⟨(R u18 Z1293 18),(R Z2195 u59 59),(R (R Z2935 u59 59) u61 61),(R (R Z3922 u23 23) u87 87)⟩,⟨(R Z1470 u61 61),Z2331,(R Z3118 u128 128),(R Z1470 u61 61)⟩⟩,⟨⟨(R u73 Z663 73),Z1766,(R Z2615 u59 59),Z3578⟩,⟨Z1023,(R u103 Z2045 103),(R Z2776 u50 50),Z3801⟩,⟨Z1342,Z2231,Z2966,(R (R Z4028 u23 23) u87 87)⟩,⟨Z1503,Z2363,Z3223,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1519,Z2369,(R Z3229 u128 128)⟩,⟨Z719,Z1780,Z2630,Z3595⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R u72 Z2053 72),Z2783,Z3813⟩,⟨(R Z1363 u59 59),Z2240,Z2977,(R (R Z4033 u23 23) u87 87)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1546,(R u127 Z2414 127),(R u63 Z3269 63)⟩,⟨(R u15 Z787 15),(R u98 Z1839 98),Z2678,Z3644⟩,⟨Z1197,(R u73 Z2097 73),Z2859,Z3840⟩,⟨Z1393,Z2268,(R Z3015 u114 114),Z4124⟩⟩,⟨⟨(R u15 Z519 15),Z1620,Z2468,Z3341⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z2704,Z3735⟩,⟨Z1262,(R u98 Z2157 98),Z2898,Z3875⟩,⟨Z1430,Z2307,(R Z3092 u59 59),Z1430⟩⟩,⟨⟨Z617,(R Z1658 u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3517⟩,⟨(R u18 Z981 18),(R (R u103 Z2005 103) u119 119),(R (R Z2750 u119 119) u125 125),Z3769⟩,⟨(R u18 Z1306 18),Z2217,Z2947,Z3945⟩,⟨Z1478,Z2341,Z3177,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1529,Z2375,(R u63 Z3244 63)⟩,⟨(R u15 Z725 15),(R u34 Z1800 34),(R Z2646 u119 119),Z3615⟩,⟨(R u18 Z1083 18),Z2064,Z2793,Z3820⟩,⟨Z1368,Z2253,(R Z2991 u50 50),Z4046⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u63 Z1557 63),(R u127 (R u103 Z2425 103) 127),(R u63 Z3273 63)⟩,⟨Z796,Z1860,Z2682,Z3665⟩,⟨(R u72 Z1222 72),(R u73 Z2106 73),Z2866,Z3849⟩,⟨Z1401,Z2273,(R u127 Z3049 127),Z4160⟩⟩,⟨⟨Z532,Z1631,(R Z2482 u128 128),Z3462⟩,⟨Z917,(R u98 Z1936 98),Z2713,Z3741⟩,⟨(R u73 Z1271 73),Z2170,(R (R Z2910 u119 119) u128 128),Z3880⟩,⟨Z1437,Z2324,Z3099,Z1437⟩⟩,⟨⟨Z628,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2600,Z3559⟩,⟨(R u82 Z998 82),(R (R Z2034 u8 8) u39 39),Z2756,Z3787⟩,⟨(R u82 Z1325 82),Z2222,(R Z2959 u125 125),Z3960⟩,⟨(R Z1495 u125 125),Z2354,(R Z3199 u61 61),(R Z1495 u125 125)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z380 71) 72),Z1535,Z2382,(R u127 Z3258 127)⟩,⟨(R u15 (R Z749 u7 7) 15),(R u34 Z1811 34),Z2654,Z3620⟩,⟨(R u82 Z1103 82),Z2076,(R Z2800 u114 114),Z3827⟩,⟨Z1378,Z2257,Z2997,Z4050⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u63 (R u15 Z1569 15) 63),Z2450,Z3323⟩,⟨(R u72 Z817 72),(R u103 Z1880 103),Z2693,Z3703⟩,⟨Z1226,(R u34 Z2122 34),Z2875,Z3860⟩,⟨Z1412,Z2281,(R u127 Z3056 127),Z4167⟩⟩,⟨⟨(R u73 Z554 73),Z1638,Z2488,Z3467⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z1943 98),(R Z2724 u61 61),Z3759⟩,⟨(R u73 Z1280 73),Z2185,Z2932,Z3884⟩,⟨Z1447,(R Z2328 u125 125),Z3111,Z1447⟩⟩,⟨⟨(R u73 Z650 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2607,Z3574⟩,⟨(R u82 Z1008 82),(R u103 Z2042 103),Z2763,Z3794⟩,⟨(R u82 Z1334 82),Z2228,(R Z2963 u125 125),(R (R Z4023 u23 23) u87 87)⟩,⟨(R Z1499 u125 125),Z2359,Z3220,(R Z1499 u125 125)⟩⟩⟩,⟨⟨⟨(R u72 (R u71 Z386 71) 72),Z1540,(R u63 Z2394 63),(R u63 Z3265 63)⟩,⟨(R u15 Z780 15),(R u98 Z1828 98),Z2665,Z3637⟩,⟨(R u82 Z1115 82),Z2091,(R u63 Z2808 63),Z3831⟩,⟨Z1389,Z2262,Z3004,Z4114⟩⟩,⟨⟨Z498,(R u127 Z1592 127),Z2459,Z3333⟩,⟨(R u72 Z821 72),(R (R Z1903 u69 69) u97 97),(R Z2699 u114 114),Z3721⟩,⟨Z1239,(R u98 Z2145 98),Z2883,Z3866⟩,⟨Z1424,Z2298,(R u127 Z3063 127),Z1424⟩⟩,⟨⟨Z612,(R Z1654 u128 128),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3495⟩,⟨Z970,(R u103 Z1986 103),Z2736,Z3763⟩,⟨(R u18 Z1296 18),(R Z2196 u59 59),(R (R Z2938 u59 59) u61 61),Z3923⟩,⟨(R Z1471 u61 61),Z2332,(R Z3119 u128 128),(R Z1471 u61 61)⟩⟩,⟨⟨Z674,(R (R Z1768 u33 33) u39 39),(R Z2616 u59 59),Z3579⟩,⟨Z1032,(R u103 (R u72 Z2046 72) 103),(R Z2778 u50 50),Z3803⟩,⟨Z1343,Z2232,Z2968,(R (R Z4029 u23 23) u87 87)⟩,⟨Z1504,Z2364,(R (R Z3224 u125 125) u128 128),Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
