import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 286727) (lf 133603213615283) (lf 53332555816989) (lf 3375485)) (node (lf 1237015) (lf 68723570860085) (lf 1062978719843958954) (lf 10604027934)) (node (lf 8117414157133615890572) (lf 99739700883462732043010058) (lf 3195139) (lf 14362001472)) (node (lf 3288670217) (lf 133605361377491) (lf 3162439) (lf 15704490090))) (node (node (lf 5033287691) (lf 16443154611) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 1657386792527921200) (lf 15435874339)) (node (lf 35736342749213) (lf 7315529805) (lf 3326229) (lf 16241279043)) (node (lf 102816082665643) (lf 14564368533) (lf 3359063) (lf 102816082665643))) (node (node (lf 113811198828687) (lf 101167352037526) (lf 1908965) (lf 119856968712216)) (node (lf 1269787) (lf 56630151028807) (lf 134156727894194) (lf 15704899690)) (node (lf 53330676293649) (lf 43435743043599) (lf 3326245) (lf 128657222615126)) (node (lf 12684992683) (lf 118761685827734) (lf 3195235) (lf 12684992683))) (node (node (lf 1466517) (lf 1414163272303001642) (lf 1908841) (lf 10469769244)) (node (lf 12550660251) (lf 7047094345) (lf 2007273) (lf 133053121708086)) (node (lf 1482921) (lf 62127843434513) (lf 3522875) (lf 917600)) (node (lf 62126769446953) (lf 51133398212635) (lf 3408241) (lf 62126769446953)))) (node (node (node (lf 1543626759) (lf 16308953267) (lf 68725987057741) (lf 3506557)) (node (lf 47832447000599) (lf 68723839311917) (lf 68727060930667) (lf 10604118046)) (node (lf 1288047087694594070) (lf 129206509478091) (lf 3326211) (lf 15435874368)) (node (lf 11879653543) (lf 5973385299) (lf 3162443) (lf 11879653543))) (node (node (lf 1155085) (lf 16443220149) (lf 106993846205060452603936802) (lf 9664593936)) (node (lf 84626873552489231146975240) (lf 680003) (lf 7852679267) (lf 1015843)) (node (lf 53328528793625) (lf 14832738507) (lf 3490077) (lf 13825212494)) (node (lf 102266259734699) (lf 5973401671) (lf 3473755) (lf 102266259734699))) (node (node (lf 1187857) (lf 35737953558569) (lf 7047274595) (lf 10201464856)) (node (lf 32437539397643) (lf 118211393167559) (lf 68727329415221) (lf 102266795671606)) (node (lf 88521223381137) (lf 1504245711217672206) (lf 3326251) (lf 14630518874)) (node (lf 11879686285) (lf 53332287348809) (lf 3211625) (lf 11879686285))) (node (node (lf 1728663) (lf 103916399648923) (lf 15638257865) (lf 10469900316)) (node (lf 85837127663781805736280084) (lf 14027399367) (lf 1908953) (lf 113262180548666)) (node (lf 1876149) (lf 114912858316945) (lf 3408193) (lf 15436914790)) (node (lf 97318524493969) (lf 1558296054712582170) (lf 3506545) (lf 97318524493969)))) (node (node (node (lf 9740205152083657170950) (lf 7852171315) (lf 121510666338508) (lf 85771570872336)) (node (lf 12282175639) (lf 103916399599773) (lf 68727060930605) (lf 12214255651)) (node (lf 720663361889681550) (lf 128656686547147) (lf 3547567) (lf 1015872)) (node (lf 12416589993) (lf 5973385237) (lf 3359055) (lf 12416589993))) (node (node (lf 1171471) (lf 3825655847) (lf 128658297356515) (lf 86871619387416)) (node (lf 119307817394325) (lf 11953940565911115726914) (lf 7718330451) (lf 1425475)) (node (lf 35736342732825) (lf 15906513101) (lf 3473695) (lf 13825343566)) (node (lf 3288703019) (lf 5839052823) (lf 3375457) (lf 3288703019))) (node (node (lf 88520417992841) (lf 101717107974297) (lf 128108608643271) (lf 11678220316)) (node (lf 50031738740763) (lf 117661570236615) (lf 1103514964915290292) (lf 117659958689846)) (node (lf 88521156264080) (lf 114363102445710) (lf 3309875) (lf 128657491050586)) (node (lf 97318524477583) (lf 12691760790363645214744) (lf 3391851) (lf 97318524477583))) (node (node (lf 945853788618670228) (lf 103366643826842) (lf 1630362445917470794) (lf 100066161770526)) (node (lf 121508719763613) (lf 14564335817) (lf 134155989614776) (lf 12483076154)) (node (lf 127005338443943) (lf 63228026200147) (lf 3522881) (lf 16242221170)) (node (lf 63225878454323) (lf 120960977617098) (lf 3342709) (lf 63225878454323)))) (node (node (node (lf 109962438312073) (lf 4094074901) (lf 53332555735073) (lf 102264245534736)) (node (lf 118209782161559) (lf 35738221944865) (lf 130307430383788) (lf 13825064995)) (node (lf 87421510402190) (lf 5436448843) (lf 3244303) (lf 786499)) (node (lf 58827831877675) (lf 14832804051) (lf 3539279) (lf 58827831877675))) (node (node (lf 9961593089371192508422) (lf 101717107957911) (lf 860261) (lf 10201071640)) (node (lf 7969822190145161576596) (lf 1876173) (lf 134706483716275) (lf 1425504)) (node (lf 53330676293661) (lf 15906480269) (lf 3195173) (lf 14362083414)) (node (lf 7315267629) (lf 118211661586583) (lf 3490145) (lf 7315267629))) (node (node (lf 7674638256168252850312) (lf 12416622745) (lf 127558852821190) (lf 10469531676)) (node (lf 120407194837147) (lf 5973286983) (lf 843863) (lf 15369420854)) (node (lf 434211) (lf 62127843434573) (lf 3359035) (lf 827488)) (node (lf 96768768655502) (lf 119311441666201) (lf 3244397) (lf 96768768655502))) (node (node (lf 12147957909) (lf 35738222026805) (lf 130307900334251) (lf 113260301500446)) (node (lf 8117288054694580748428) (lf 58829174317131) (lf 1711436585662906428) (lf 133053390143546)) (node (lf 126455515512999) (lf 133605092925651) (lf 3227973) (lf 133056342933606)) (node (lf 102816619602099) (lf 1810525) (lf 3342711) (lf 102816619602099))))) (node (node (node (node (lf 1161964990027087878) (lf 16308936883) (lf 68725718605909) (lf 3391869)) (node (lf 17044108140551) (lf 68723570860077) (lf 129758144315562) (lf 15369224222)) (node (lf 1302559) (lf 99740291179273090748661770) (lf 3227907) (lf 14630469696)) (node (lf 7046832169) (lf 14698602707) (lf 3211591) (lf 16241279088))) (node (node (lf 2885902347) (lf 12685090997) (lf 12986944727638820388896) (lf 119856431841296)) (node (lf 1253401) (lf 1441187618644951072) (lf 1657386792527724592) (lf 15704342563)) (node (lf 53328528793629) (lf 5436448781) (lf 3424537) (lf 1015875)) (node (lf 129204361732267) (lf 16443482325) (lf 3211609) (lf 129204361732267))) (node (node (lf 113260302041231) (lf 100617260679318) (lf 1941733) (lf 10201333784)) (node (lf 17044376608779) (lf 43435608825863) (lf 134156727763122) (lf 1425520)) (node (lf 88521357631641) (lf 1504246261309063238) (lf 3162411) (lf 14362214486)) (node (lf 11611234445) (lf 118211594469526) (lf 3309923) (lf 11611234445))) (node (node (lf 1728661) (lf 1414163272303001626) (lf 62129454243913) (lf 15369207836)) (node (lf 14698143899) (lf 7047159881) (lf 2007257) (lf 12214829110)) (node (lf 1876137) (lf 62128917192781) (lf 3326269) (lf 16241279072)) (node (lf 62126769446929) (lf 50033349713947) (lf 3441009) (lf 62126769446929)))) (node (node (node (lf 4764852231) (lf 16308986035) (lf 68725987057693) (lf 3539325)) (node (lf 30238650327047) (lf 68723839311901) (lf 68726792478797) (lf 133051511095326)) (node (lf 1288047087694594062) (lf 129207314784459) (lf 3350935) (lf 15704342592)) (node (lf 12416524455) (lf 7852433491) (lf 3195211) (lf 12416524455))) (node (node (lf 95118293082253) (lf 9002857885867424759956) (lf 106994141352965631956762658) (lf 133050571571216)) (node (lf 84628054144109948558278664) (lf 811075) (lf 7852679251) (lf 12215238710)) (node (lf 35736342749201) (lf 15906480331) (lf 3522845) (lf 13825253454)) (node (lf 128654538801323) (lf 5973401623) (lf 3490139) (lf 128654538801323))) (node (node (lf 26940249612303) (lf 35737953558553) (lf 7047274567) (lf 133051108442136)) (node (lf 50031738724379) (lf 127007486189767) (lf 13724904574675183108148) (lf 12214337590)) (node (lf 88521290514584) (lf 113813078204559) (lf 3211569) (lf 14630559834)) (node (lf 15906250925) (lf 53332287348761) (lf 3309929) (lf 15906250925))) (node (node (lf 1466523) (lf 103916399583387) (lf 15638257833) (lf 133051376877596)) (node (lf 85837127663781805736280076) (lf 14564270279) (lf 1908921) (lf 117660227125306)) (node (lf 125356406571176) (lf 114912858284177) (lf 3440961) (lf 917605)) (node (lf 97318323159184) (lf 1558295504352788506) (lf 3539313) (lf 97318323159184)))) (node (node (node (lf 92919001391241) (lf 4094107701) (lf 121510666338460) (lf 86871082516496)) (node (lf 14429659287) (lf 103916332548268) (lf 110016382146554406048989228) (lf 12482723875)) (node (lf 87971601793174) (lf 128657491853515) (lf 3383707) (lf 13825065027)) (node (lf 15637815465) (lf 7852499029) (lf 3408207) (lf 15637815465))) (node (node (lf 43432789811215) (lf 3825655831) (lf 133056343867619) (lf 11678187544)) (node (lf 119309428072601) (lf 1679561) (lf 7718330419) (lf 13825851470)) (node (lf 53328528777241) (lf 14027432077) (lf 3490079) (lf 133054732320846)) (node (lf 4094009387) (lf 12617969311018801217558) (lf 3408225) (lf 4094009387))) (node (node (lf 7674566190327676371080) (lf 12416639157) (lf 128108608643239) (lf 100066027552796)) (node (lf 50031738707979) (lf 126457663258823) (lf 942183) (lf 119858981978166)) (node (lf 352291) (lf 113813011087502) (lf 3326259) (lf 14630649946)) (node (lf 96218744414351) (lf 14564384981) (lf 3457387) (lf 96218744414351))) (node (node (lf 1243039680132481045) (lf 103366643761306) (lf 1630362445917470762) (lf 102265185058846)) (node (lf 121506572181645) (lf 15638143177) (lf 68726792364093) (lf 126456320278586)) (node (lf 127005875314855) (lf 63228026216531) (lf 3547567) (lf 1015909)) (node (lf 63225878470707) (lf 120960977617050) (lf 3162487) (lf 63225878470707)))) (node (node (node (lf 1006739467) (lf 7852236853) (lf 1585320401323098192) (lf 9664200720)) (node (lf 12282224791) (lf 35737953509409) (lf 62129722499121) (lf 14362001443)) (node (lf 1318945) (lf 6241755211) (lf 3457297) (lf 15435874371)) (node (lf 58827831861259) (lf 16443416787) (lf 3162451) (lf 58827831861259))) (node (node (lf 96217938927759) (lf 101717107859607) (lf 893029) (lf 10201096216)) (node (lf 7969822186296669536392) (lf 125358554317000) (lf 134706483585203) (lf 1425509)) (node (lf 35736342700049) (lf 8707854109071898132620) (lf 3227941) (lf 14362124374)) (node (lf 7315365933) (lf 118761685926086) (lf 3514795) (lf 7315365933))) (node (node (lf 7674638256168252833928) (lf 12416524441) (lf 127558852821158) (lf 113260167282716)) (node (lf 12550643867) (lf 7047028807) (lf 843831) (lf 126456051843126)) (node (lf 368681) (lf 53331750412361) (lf 3391803) (lf 1876064)) (node (lf 96218677297294) (lf 14564384921) (lf 3309933) (lf 96218677297294))) (node (node (lf 14295441557) (lf 35738222026797) (lf 129207851638955) (lf 117658348077086)) (node (lf 8117414157133615939732) (lf 58829979639883) (lf 1711436585126035516) (lf 12483264570)) (node (lf 126456052383911) (lf 14430150867) (lf 3260741) (lf 15436054630)) (node (lf 12282405043) (lf 53332555817045) (lf 3449251) (lf 12282405043))))) (node (node (node (node (lf 1006706695) (lf 12550856883) (lf 68725718605853) (lf 3416479)) (node (lf 30238650343447) (lf 68723570860061) (lf 129207784521898) (lf 126454441230366)) (node (lf 18144022454287) (lf 99740291233316286277107722) (lf 3260675) (lf 786496)) (node (lf 7046897705) (lf 16309215443) (lf 3342663) (lf 1015920))) (node (node (lf 5033385995) (lf 16443187381) (lf 1859683) (lf 9664462864)) (node (lf 48932092846103) (lf 581699) (lf 1657386792259289136) (lf 917539)) (node (lf 18144022437905) (lf 7315628109) (lf 3522841) (lf 117661569302606)) (node (lf 129205167038635) (lf 1761367) (lf 3359067) (lf 129205167038635))) (node (node (lf 113261375783055) (lf 1515577) (lf 2007269) (lf 126454038577176)) (node (lf 32437673631771) (lf 47834057990151) (lf 133605831098546) (lf 16241770610)) (node (lf 88521357631633) (lf 1504246261309063182) (lf 3244331) (lf 133055269191766)) (node (lf 15906218155) (lf 1777753) (lf 3342691) (lf 15906218155))) (node (node (lf 1269911) (lf 1414163272302936090) (lf 62129453998121) (lf 126454307012636)) (node (lf 120409073901723) (lf 5973286921) (lf 2007225) (lf 12482773050)) (node (lf 1482925) (lf 62128917192777) (lf 3350935) (lf 1015904)) (node (lf 11216124826914660876304) (lf 1558296054712647754) (lf 3457393) (lf 11216124826914660876304)))) (node (node (node (lf 79187223900077411688054791) (lf 1482805) (lf 121510733455517) (lf 3383707)) (node (lf 47832447049751) (lf 95509714816837451367415836) (lf 68726792478765) (lf 10604216350)) (node (lf 1288047087694561294) (lf 129207314800843) (lf 3482023) (lf 917568)) (node (lf 11342766217) (lf 5704933397) (lf 3244363) (lf 11342766217))) (node (node (lf 112710479126669) (lf 1499191) (lf 106994141370980030466244642) (lf 9664692240)) (node (lf 84628054252200188107210772) (lf 598083) (lf 7852679219) (lf 12483674170)) (node (lf 53328528793617) (lf 13758980237) (lf 3359007) (lf 126457662455886)) (node (lf 128655344107691) (lf 5839151175) (lf 3539291) (lf 128655344107691))) (node (node (lf 82209907429036952849072140) (lf 35737953542169) (lf 6913024071) (lf 10201563160)) (node (lf 32437673615371) (lf 127008023060679) (lf 16443662549) (lf 12214362166)) (node (lf 88521290514576) (lf 114363102478534) (lf 3162419) (lf 15369715802)) (node (lf 12684992653) (lf 53332287332377) (lf 3342697) (lf 12684992653))) (node (node (lf 1728667) (lf 102816351084699) (lf 1049465172316979368) (lf 10469998620)) (node (lf 121508719730843) (lf 15638012103) (lf 1777849) (lf 119859250413626)) (node (lf 1368103) (lf 114912791199944) (lf 3473729) (lf 1876080)) (node (lf 1466419) (lf 121510733439179) (lf 3277173) (lf 1466419)))) (node (node (node (lf 110511187435657) (lf 3825639445) (lf 121510666272924) (lf 11678122000)) (node (lf 100615985504407) (lf 103915929829532) (lf 110016824868412175078228012) (lf 524323)) (node (lf 87971601793166) (lf 128657491869899) (lf 3424519) (lf 14362001475)) (node (lf 8560118009301034123400) (lf 7852433429) (lf 3457359) (lf 8560118009301034123400))) (node (node (lf 43432789794827) (lf 3691405335) (lf 133056612303075) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 1745097) (lf 7718199347) (lf 14362722390)) (node (lf 35736342732817) (lf 15906611405) (lf 3522847) (lf 13825441870)) (node (lf 4094042157) (lf 119311441748167) (lf 3440993) (lf 4094042157))) (node (node (lf 7674638247921714299016) (lf 12416639145) (lf 128108608413863) (lf 102265050841116)) (node (lf 10671595675) (lf 126458200129735) (lf 942167) (lf 12214599734)) (node (lf 417827) (lf 1712209) (lf 3359031) (lf 133055537627226)) (node (lf 96768768688294) (lf 119311441764505) (lf 3506539) (lf 96768768688294))) (node (node (lf 1243039680132513813) (lf 102816283967642) (lf 1630362445917274154) (lf 10603724830)) (node (lf 121508719730837) (lf 1663051) (lf 1711436585663037532) (lf 128655343566906)) (node (lf 127005875364007) (lf 12470512451469814947906) (lf 3178821) (lf 128658296356966)) (node (lf 11289920813158069854242) (lf 120960977551514) (lf 3211639) (lf 11289920813158069854242)))) (node (node (node (lf 1812062219) (lf 12416622771) (lf 1585320401323098144) (lf 9664225296)) (node (lf 14429708439) (lf 1441187618913452080) (lf 62129454063665) (lf 14630469667)) (node (lf 18144022470681) (lf 7315497035) (lf 3522833) (lf 15704342595)) (node (lf 10994520700901422022666) (lf 14832836821) (lf 3277139) (lf 10994520700901422022666))) (node (node (lf 113810124972175) (lf 101167352135846) (lf 958565) (lf 113259898847256)) (node (lf 7969822190145161576584) (lf 1630279) (lf 133605898215603) (lf 1876142)) (node (lf 53328528744465) (lf 1695823) (lf 3260709) (lf 15369683030)) (node (lf 7315234829) (lf 118761685926038) (lf 3539297) (lf 7315234829))) (node (node (lf 1237141) (lf 1531963) (lf 127558852591782) (lf 117658213859356)) (node (lf 14698127515) (lf 4899528713) (lf 712759) (lf 128655075131446)) (node (lf 10773348927599370633250) (lf 62128917192783) (lf 3473723) (lf 15435874400)) (node (lf 1450033) (lf 977398781112287384) (lf 3285391) (lf 1450033))) (node (node (lf 99516339658901) (lf 35738222026781) (lf 129758144512202) (lf 119857371365406)) (node (lf 8117414157133615939724) (lf 50033081278475) (lf 3162371) (lf 548928)) (node (lf 1384489) (lf 133605361361107) (lf 3293509) (lf 15704391786)) (node (lf 133602945179827) (lf 53332555817037) (lf 3187075) (lf 133602945179827))))) (node (node (node (node (lf 4764803079) (lf 133603213631667) (lf 68725987057749) (lf 3473789)) (node (lf 47830836387863) (lf 68723839311925) (lf 1941613) (lf 128653464518686)) (node (lf 17044242358287) (lf 120410416455883) (lf 3293443) (lf 1876032)) (node (lf 7046766601) (lf 16309248211) (lf 3424585) (lf 16241361010))) (node (node (lf 5033517067) (lf 12685058197) (lf 63229100089443) (lf 126453501706256)) (node (lf 48932092846101) (lf 614467) (lf 1990771) (lf 16241279011)) (node (lf 35736342749209) (lf 14027432139) (lf 3375389) (lf 119860592590926)) (node (lf 129205167055019) (lf 5973401683) (lf 3391835) (lf 129205167055019))) (node (node (lf 113261375897743) (lf 35737953558581) (lf 1892455) (lf 128653061865496)) (node (lf 50029859676187) (lf 98531217821732469624815622) (lf 2007157) (lf 1425532)) (node (lf 88521357598865) (lf 1504246261309030414) (lf 3309867) (lf 14362312790)) (node (lf 12685025453) (lf 53332287348821) (lf 3359079) (lf 12685025453))) (node (node (lf 1466519) (lf 1414162721943142426) (lf 13282128667113555558440) (lf 128653330300956)) (node (lf 14698373275) (lf 99135754527527676485877768) (lf 16443449529) (lf 12482797626)) (node (lf 1876141) (lf 62128917192721) (lf 3375425) (lf 15435874405)) (node (lf 97318524526737) (lf 1558296054712647706) (lf 3482023) (lf 97318524526737)))) (node (node (node (lf 40133852209159) (lf 3825639475) (lf 121510733389981) (lf 83572547584016)) (node (lf 10671562903) (lf 103916399665309) (lf 68727060930637) (lf 1425443)) (node (lf 720663361889681550) (lf 119860593524939) (lf 3514795) (lf 16241279040)) (node (lf 15637749927) (lf 7852466261) (lf 3293515) (lf 15637749927))) (node (node (lf 112161730035853) (lf 3825655859) (lf 133606435250403) (lf 85772107743256)) (node (lf 84628054252200188107210760) (lf 696393) (lf 64329148424243) (lf 1425472)) (node (lf 53330676293663) (lf 14832771277) (lf 3408159) (lf 128656685744206)) (node (lf 1417261) (lf 5839151127) (lf 3318163) (lf 1417261))) (node (node (lf 82209907429036952849072136) (lf 35737953443865) (lf 13208337187768711561254) (lf 86871887822876)) (node (lf 50029859659787) (lf 127008023109831) (lf 16443662517) (lf 113261912113206)) (node (lf 88521290481808) (lf 114363102478478) (lf 3277107) (lf 126458467762266)) (node (lf 15906349229) (lf 53332287234073) (lf 3359083) (lf 15906349229))) (node (node (lf 1728691) (lf 103366643826858) (lf 1925227) (lf 11678236702)) (node (lf 103914654638229) (lf 13490512009) (lf 15638143161) (lf 12483035194)) (node (lf 100617059377319) (lf 1728595) (lf 3506497) (lf 16241279077)) (node (lf 32439284441139) (lf 121510733373595) (lf 3309941) (lf 32439284441139)))) (node (node (node (lf 109962438246537) (lf 7852204085) (lf 121510263619740) (lf 100065222246416)) (node (lf 118208171548823) (lf 35738222010417) (lf 130307900154029) (lf 548899)) (node (lf 87971601760398) (lf 1679437) (lf 3211529) (lf 14630469699)) (node (lf 1400875) (lf 14564368595) (lf 3490127) (lf 1400875))) (node (node (lf 43432789794823) (lf 11437233557518980268054) (lf 827491) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 1745101) (lf 134706483716307) (lf 14631157850)) (node (lf 53328528777233) (lf 14832738445) (lf 3178789) (lf 119861129461846)) (node (lf 3288702989) (lf 119311441748119) (lf 3473761) (lf 3288702989))) (node (node (lf 7674638256168252850316) (lf 12416639129) (lf 127008828350631) (lf 10469507100)) (node (lf 102815008792731) (lf 1646665) (lf 942135) (lf 12214640694)) (node (lf 811043) (lf 53331750412365) (lf 3522871) (lf 14630748250)) (node (lf 96768768688270) (lf 14564384969) (lf 3539307) (lf 96768768688270))) (node (node (lf 10537345173) (lf 1548349) (lf 1630361895557480490) (lf 10603749406)) (node (lf 6936696433977169445004) (lf 50033081294923) (lf 1711436585663037500) (lf 12483166266)) (node (lf 100067236446375) (lf 120410953392339) (lf 3195205) (lf 15435956326)) (node (lf 11289920815357093109794) (lf 120410617757850) (lf 3252619) (lf 11289920815357093109794)))) (node (node (node (lf 2885804043) (lf 12685058227) (lf 1585320401323032608) (lf 113259361976336)) (node (lf 14429905047) (lf 1441187618913452064) (lf 1657386792527921232) (lf 786467)) (node (lf 18144022470673) (lf 6241787981) (lf 3277077) (lf 917571)) (node (lf 10994736873683535806474) (lf 16443449557) (lf 3342675) (lf 10994736873683535806474))) (node (node (lf 113811198713999) (lf 101167352135830) (lf 1876195) (lf 117657945423896)) (node (lf 7969822190145161560200) (lf 47834058006599) (lf 134156727894226) (lf 15436464230)) (node (lf 53330676293657) (lf 44535523139599) (lf 3309861) (lf 126458199326806)) (node (lf 11879686315) (lf 972895731106496662) (lf 3162467) (lf 11879686315))) (node (node (lf 1269909) (lf 33539064422427) (lf 127008761233574) (lf 119857237147676)) (node (lf 120409073885339) (lf 5973352521) (lf 1684408939645157430) (lf 12214730806)) (node (lf 1417385) (lf 53331750412305) (lf 3506491) (lf 15704342624)) (node (lf 62126769446957) (lf 1794139) (lf 3375473) (lf 62126769446957))) (node (node (lf 954862087519273109) (lf 68723839311931) (lf 129758144512170) (lf 10603986974)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 3187075) (lf 13825065024)) (node (lf 3825606697) (lf 16309199059) (lf 3342661) (lf 133056611369066)) (node (lf 12550840499) (lf 68725987057755) (lf 3219847) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aba3c4c3810775 0xd0a3c5c61503c6 0xbc415d478d86ba 0xd4c174834e8f1f) (w 0x171e30685c68f23 0x159c296c60d0a59 0x159a3cac1090f27 0x1e4c15047978c1a)) (q (w 0x1e6e06881088f33 0xfc3cec369069d 0x15c628885708f3f 0x14cc151850f0add) (w 0x1e8e06886ee8f43 0xaea3d2c42f08b1 0x4bc21047a787b2 0x1d3c06886f28f53))) (q (q (w 0x1eb603384c48f57 0x15623d7c52d0b61 0xd9c31345598c1a 0xd9c30947b18eee) (w 0x16bc29f47b38d12 0x8fa3dac15d0afa 0xc341f847b78316 0x1eee122823e8f73)) (q (w 0x1e3a3dec38107e1 0x1f061a887bf864e 0xaea3e1c60d0bbd 0x8fa1b5c36906d6) (w 0x14d23e2c0910412 0x17dc2ec45358a22 0x125615884950af2 0x8fa2ecc1a703b5)))) (q (q (q (w 0x12dc23e47c7840e 0x81c13747c987e2 0x1d4c20086688f97 0x1f3e13e86688f9b) (w 0x1f4608b80650229 0x10823e9c081047d 0xfca3eac367027a 0x34408547d781c6)) (q (w 0xd4a3edc12f0fb3 0x4ac31247c18f82 0x17f42a647dd825e 0x15360ae81f50a6e) (w 0xa723efc0a10231 0xbc41e047e184fe 0x21408642f185d2 0x15642b347e38252))) (q (q (w 0x196c18686668fcb 0xe5c3df47e78cbe 0x1fa60ba845a872f 0x1fae15087930219) (w 0x1fb630186050b65 0x25c08947ef883e 0x4523f8c66f0d6a 0x10436747f38082)) (q (w 0x144c30047f58d56 0x1fe62dd85b88fef 0x1ff620f87fb8ade 0x165a2cac5e70b29) (w 0x1ebc20f45978b76 0x180c30285688fff 0x200e30685a49003 0x143c2af48058b62))))) (q (q (q (q (w 0x156e302855a900f 0x201c2d548098a5e 0x202e4018600900f 0x14f2406c7fd0541) (w 0x1cc0ae851f0bba 0x203e167834c80e7 0x1c9a3d3c3d50f4d 0x1552408c6b70082)) (q (w 0x7b413145558c1a 0x168630685a09027 0x205638084dd0d95 0x205e33884dd0cf5) (w 0x90a40cc4dd0dc5 0x16842d8481b82ea 0x207630286028b43 0x5aa287c50f0a65))) (q (q (w 0x15d415845338e7a 0x5742858540903f 0xac410a87b48a17 0x9cc035826e8a83) (w 0x44a410c1a10f6b 0x20960708823811e 0x209e21f84450981 0xef2414c7fb0541)) (q (w 0x69c241482b8706 0x20be0208118905b 0x20c638084d50e1d 0x1642419c4dd0da9) (w 0x10bc23f47f78fee 0x20de0718112906b 0x16c441cc60d0b21 0x107c41ec3471077)))) (q (q (q (w 0x210630285a6907f 0x14c2421c42f0989 0x5d422e48458b2a 0x21260ba81da908f) (w 0x212e13f827d0cd9 0x2136335827d0df1 0x213e328828b0d8d 0x12fa428c7a10219)) (q (w 0x1202429c43f088a 0x120618481a3092e 0x21561ea837b0779 0x215e26c84d30e89) (w 0x24442cc205047d 0x217628685e490b7 0x19843b284050e91 0x7040e7848290bf))) (q (q (w 0x183630685ce90c3 0x44a431c3270625 0xc42432c0970286 0x219e1f983f70652) (w 0x81413848698082 0x21b6400829e90d7 0x44a437c60d0c01 0x88c138487181aa)) (q (w 0x1f941314873843a 0x13f243bc29f10eb 0xc29b88798bfa 0x9dc138487b82ba) (w 0x13fc27e800290fb 0x144c2e7847289fb 0x173e40e85e089ff 0x105a0d6c1bf0359)))))) (q (q (q (q (q (w 0x1f94132487f8732 0x144628885608fcb 0x1802219c43f0865 0x1f0c2c845618ab2) (w 0x1794286856c8b23 0x179607383f28a1b 0x75a2e9c5e70ba5 0x75a3e1c1c1038e)) (q (w 0x18142e848818312 0x15d42fe859a8ba3 0x16262fe85888b37 0x220e15883010aea) (w 0x221617782ed0329 0x13ea443c78b0d85 0xbac16948898912 0xf02445c3c3077a))) (q (q (w 0xe041fb488d8592 0x224624484a2911f 0xd4a3dbc7b702f1 0xa1432b4893859e) (w 0x225e1ce82ba912b 0xbc619782f1077a 0xfca44cc041069d 0x38c08c489b8652)) (q (w 0xe5e1cb83c0913b 0xd4a44fc3990575 0x1edc12148a18082 0x1ede04d811300d6) (w 0x144e289860109f5 0xac400188790ae9 0x228e0f7887a90f3 0x9d2452c2070485)))) (q (q (q (w 0x10fc21848a7840e 0x22a6414841c8863 0x104e20982b70829 0x17a220ac3670841) (w 0xe041de48ab8b76 0x22be1d184be915b 0x131244dc89b07ed 0x115c21948b1840e)) (q (w 0x22d60fd823e9167 0x21e245bc6050a5d 0x99245cc2f705fa 0xc441f848099012) (w 0x22f6145829e9177 0x144e1f285130b49 0xd741a2883b0835 0x23062448470917f))) (q (q (w 0x1072461c2ef0031 0x9fc37148c58756 0x22dc2d348c78d96 0x3441f4879b0b4f) (w 0xbec06383e8916f 0x884114826e9193 0x232e3d784208453 0x31408448cd8216)) (q (w 0x23460a287d0919f 0x234e15d8377061d 0xfa246ac2cf0785 0x22040ed48d787fe) (w 0x2366402841c9103 0x51c08b48db87ce 0x16e246fc03d11bb 0xc1c3ce45b99156))))) (q (q (q (q (w 0x22ae10384c08f3b 0x238620f829909f5 0x238e2318365093d 0x19bc01e80d70229) (w 0x1ada472c11b025e 0x20ec1a148e78702 0x422475c42111d3 0xd7424f48cb9196)) (q (w 0x23be094863291db 0xac2478c5b30839 0x57c236457f8afe 0xef411c84f10932) (w 0xadc26683d30986 0x136c35548f38d7a 0x13ea47bc6bf11eb 0x4fc14f88f99002))) (q (q (w 0x23cc47b48fb84fe 0x23f626c86b491e7 0x128a479c6bf11e6 0x136435f48e191c2) (w 0x24062b084fa91ff 0x22f2481c7af0211 0x155a482c5bd0ae2 0x95c27845578ae6)) (q (w 0x241420e49078c66 0x24261428262920b 0x106a47fc8ff0d69 0x1ab2485c49f0b72) (w 0x19c1de490d84de 0x244626684be921f 0x23ce4798913885e 0x185248ac2d30775)))) (q (q (q (w 0x12c08d81dd00ae 0xf4337404b8062 0xb541a649178c2a 0x1ebe3d7810a9233) (w 0x8fa48dc20911ed 0xef4273891d813e 0x139e2618919013e 0x8f43c5818d00b5)) (q (w 0x774267816b04aa 0xd7420f84a30236 0x178447a84e70d66 0x13d430186050b66) (w 0x121c48d84c3098e 0xce424b83310656 0x1b1c1ff86bf0d86 0x1ae435e88f30576))) (q (q (w 0x139e0bc823c831b 0xcac0c683f10d6d 0x1af447982bb066a 0x246e10581a8831b) (w 0x63421784c5090a 0x23cc15d832b092e 0xe1448c418d8d7a 0x9fc480826091e7)) (q (w 0x121435681970d5e 0x121c0f684bd040e 0x201420f4901831a 0x34409783e7123f) (w 0x248e034823e9243 0x9fc486492589ca 0x1184483490d84ee 0x107c24f83c5027e))))))) (q (q (q (q (q (q (w 0x18142d985e10836 0x11e448684fb0c06 0x240435789250982 0x23dc47986b306ba) (w 0x121c19886c707fe 0x23f223cc6c3031a 0x11e4301c2bb06f2 0x1ae435f818d0d7a)) (q (w 0x11e4195860288f3 0x11e635f818d0d7a 0x23f2301c08d0211 0x63423c86b70702) (w 0x17f42ba44798d7e 0x9022bac2b10b7e 0xe140c645bf8322 0x12ee25d89248c0b))) (q (q (w 0x12ec479c06f0981 0x181435a84dd0d56 0x63623c842f031a 0x116a23cc4dd0d55) (w 0x130225dc46b02e6 0xac2302c4cf03fa 0x173c27a45798af2 0xb4422c48f7893e)) (q (w 0x241e1bf82ba9203 0x249626184e30779 0x1afc47a8209013e 0x24c477866e924f) (w 0x27c47a48ef813a 0x24ae04f83c29253 0x23fa496c3091231 0x63c23648ff924e)))) (q (q (q (w 0x24be26384f8924f 0x24c626781fd0985 0xac2499c0d107d1 0x109425f457d8afa) (w 0x24de26784c2926b 0x245e0978141122d 0x1fc433780d50ca1 0xe9408d812f0272)) (q (w 0xd1441d841e9273 0xac249ec0331277 0x20f4210459b8b36 0x16ae2dd85aa927f) (w 0x11f22d2c7970b49 0xb3c1dd4797861e 0x244e48988fe9283 0x138c270890f1201))) (q (q (w 0x13e24a1c4c5097e 0xc244a149458ac2 0x11f435e89130576 0x23fe0c688ff085e) (w 0xd1a489c0330215 0x92c1514943857a 0x134622284d0928f 0x1262236c44108d9)) (q (w 0x54c0cf44998886 0xb1e15282c6833f 0xc0a182c2a70609 0xa9c1804303854e) (w 0x119e21c84668603 0x7da265c43d0995 0x5540fa41f782aa 0x124e21d849283eb))))) (q (q (q (q (w 0x6721bac2a906e9 0x55c215419d82a6 0x10a60ab84288857 0x21520abc1570859) (w 0x5542a6442d8126 0x215615388b88a9b 0xa283c5070005 0x140400145098a12)) (q (w 0x140e28180028a03 0x32001c5050005 0x14dc0ae400d8a2a 0x145629c815c8a0b) (w 0x57229bc53b02b9 0x14fc0ae45398a7a 0x14ee2bb82b082bb 0xb9a158c57b0561))) (q (q (w 0x17d426f42e78b0e 0x14fe2fc84de8a7b 0x148a26fc5f309bd 0x17ec00645238bf6) (w 0xb9e2fd82e6801b 0x14a228dc5e70a35 0x15cc28e45298b76 0x14962b985248a3b)) (q (w 0x1602295c5730a55 0x17f42a145738bfa 0x137e2fe84de8a87 0x162a2bbc5ff0b81) (w 0x17fc280457b8bfe 0x14562ff85148a03 0x140a29dc5ff0a75 0x17dc29b45038bee)))) (q (q (q (w 0x15e62fb85788a6f 0x14e2001c5dd0005 0x177415845398bba 0x16062d7858e8563) (w 0x15f2283c5af0a0d 0x1594290457d8b5e 0x15262b285488a43 0x158a2a9c5650aa5)) (q (w 0x159428445638aca 0x10ae155842a8a13 0x55a214c2ab0851 0x10dc21541578556) (w 0x10a621b84288857 0x10d20abc43702ad 0x21042c94435887e 0x15960658908886f))) (q (q (w 0x161e131856109ed 0x11d22c5c27d053d 0x1434251425f84be 0x154628385508b1f) (w 0x22ba2d7c3071231 0xe6c26245bb8732 0x211408545c18982 0x4522f3c3490bbb)) (q (w 0x65c48645f38182 0x17de144850a8beb 0x17e63c5884f0541 0x32c27d880b07d1) (w 0x21e22fdc285080a 0xa82162c2c5057e 0x23222fec27f0a1a 0xdbc49a45ff880a)))))) (q (q (q (q (q (w 0x22be2e988c0908b 0x22e621585090b89 0xa82464c27709f5 0xdbc261458f8b1e) (w 0x17762ee83449213 0x8fa486c03306c2 0x8f248cc2090136 0x7b43dd493588a6)) (q (w 0x9fc06f86ac8f77 0x252645e829f0ca2 0xf924a5c81d09f1 0xaf41a1494d886e) (w 0x254640583e6929f 0xbec27a87f70685 0xbec28947f78912 0x169c1f345138912))) (q (q (w 0x32c4a884f892a7 0x16441a14951850a 0x4243374591893e 0x253e4a783ba92ab) (w 0x12144abc1c50931 0xf024adc47d12b3 0x7b43e9495d8102 0x257e2be85ca8fa7)) (q (w 0x6ec249857d0bb5 0x176e18683f48927 0xfca4b0c0650779 0xddc4b1c3bd00ca) (w 0x2546202895092cb 0x127a4b3c81d09ed 0x25142b249698912 0x251620284b50956)))) (q (q (q (w 0xfd24b5c5110ac9 0xc344ad496d8182 0x25be1b783bc92b7 0x25c6151850d0949) (w 0x25ce063840507cd 0x3f6080805f01f9 0x22a2080c6bd02d5 0x166c1ba49758272)) (q (w 0xdbc17d83e48b37 0x25e600582c692ef 0xef24bdc7f90835 0xbd41f2497d812e) (w 0x23fc217836f08fa 0x26062b8859892ff 0xd141a1858312f1 0x4fc14f49838a76))) (q (q (w 0x261e24484f4930b 0xeea49cc9390c65 0xf944c4c2bd06de 0x1a41dd498b8f1a) (w 0xf9a4c7c3c1131b 0x264e060899186de 0x1fc633787f112fa 0x116249cc13f1271)) (q (w 0xacc3cb4995859a 0xd144bc8342932f 0x26661c283bc92f3 0xf7c217899712fd) (w 0x266e49c86ae932f 0x11c400e800b1171 0x18341a1834507d2 0x106c2d888391006))))) (q (q (q (q (w 0xabc4bc48b985f6 0x14042ce858306ea 0xf9400e800b0006 0x200c1a1834507d2) (w 0x140620d85b11072 0xd0a4cec42f08f9 0xfc218fc31f0636 0x84182499f8706)) (q (w 0xf02010c3470686 0xe044b14305857a 0x268628585cc92c7 0x13e44d1c7ed0839) (w 0x269e3fd841c934b 0xb343d282f30775 0xbd41a249a991fe 0xacc24c49ab8062))) (q (q (w 0x2674242818d038a 0xbb422d49ad885e 0x221c15149af88be 0x26ce06f82709363) (w 0x1e5a4dac27d12e9 0x26de217899d0652 0x9d24dcc7ff0211 0x1b41fa49bb8416)) (q (w 0x26fe035823e937b 0x30440949c180ca 0x1aba4e1c3f30986 0x194435781350bf2) (w 0x123c24f45f98c2a 0x25ba1acc359138b 0xbd41fa49c78102 0x272e103823c9393)))) (q (q (q (w 0x4224e3c9c707cd 0x142c2f8495392a6 0x273e122829e939b 0x2746207840d0575) (w 0x4e432880d91045 0x274e08d866f0d5e 0x11f4242833512ad 0x274e4e9863292af)) (q (w 0x67a4eac4d50d89 0xfca4ebc5370a8a 0x102c32880d90706 0x26ac3ef49d9883e) (w 0x135c35580e307ea 0x19bc4ec85b11072 0x276626986be9357 0x1b14361835d1355))) (q (q (w 0x23bc08949ab8d8e 0x26ac071811b13b7 0xe0c1e149ab8cde 0x1f7c0188347057a) (w 0x135c35580e30142 0xd7420f85b11072 0xfe433786c50d86 0x1ae44ea86b51356)) (q (w 0x1abc09f89d29357 0x1ad44ed866e93a7 0x274c4d549db8236 0x162440f49ab8d72) (w 0x26ac35b45898042 0x257e4af84669357 0x274e20f87ed09f5 0x1b0a4eec40b050a)))))))) (q (q (q (q (q (q (q (w 0x274432849df86ba 0x119c0ce82d713ba 0x11cc2e6854505fe 0x12a428585371182) (w 0x13ec0c181b50992 0x122424f84a309ea 0x183434786bb0d7a 0x20742db885d0b62)) (q (w 0xbfe1fc841f0b66 0x278616683d70781 0x4641e080311285 0xf5c1e982ba93c7) (w 0x279e234845893cb 0x267a4cac4691329 0xe0c1dd49e98616 0x1af418582bb059a))) (q (q (w 0x1ad435b8965133e 0x25944f489e492cb 0x1b1435e84d50d6a 0xf1c20d49658d6e) (w 0xbac480499f880e 0x25944ec49e988b2 0xcbc3c749658d8a 0x4bc357478f873a)) (q (w 0xbd41f6894e93d7 0xe0c4b083f6929f 0x20e426a86b5129e 0x1b144f5841f0b62) (w 0x27b6361835d07f2 0xa840ee804700ad 0x1abc0a585f9109e 0xcdc20786330252)))) (q (q (q (w 0x1ad42b889e507b6 0x1e3c20d84d50b7a 0xcf435e89ed078a 0xd741fc81030d8a) (w 0x26ac4b286b90d86 0x26f41f843378d6e 0x259613f829e8bf3 0x128c171818312bd)) (q (w 0x3741f949ed893e 0x274a4f8c38313df 0x27c4328884f0816 0x135435a86af025e) (w 0x1b14361835d0912 0x9fc15049d38d8e 0x1adc4e986c093e3 0x274e19b89ab0d72))) (q (q (w 0x277c4f582ff0d85 0x1b1c36086c5088e 0xcdc4e986c513b2 0xbfe4d586b90d6e) (w 0xcde357878b13e1 0x150e28285430339 0x278a4d5c46108b1 0x264e05083bd1326)) (q (w 0x9dc1f380c110d5 0x1b1c27a84fb0956 0x422435c4d70d56 0xaf43c649c7938e) (w 0x274e1b783e30776 0x27c4f5c2050485 0x21ac243847d08ae 0xbd406886ad131e))))) (q (q (q (q (w 0x19bc4e389d307ca 0x135c35f86ab1326 0x20e4401881d09a6 0x16f42d885b30a6a) (w 0x1abc1ae8939083e 0x1b144ea86b50d86 0x1ae417f86c707fe 0x20e4401899290d7)) (q (w 0x17f62fe84a49327 0x12a44e9c60d1181 0x122424f88f70bbe 0x1b1423086c306ba) (w 0xbfc1ff86c105f6 0x2756254847091ef 0x1fdc3c685930ba2 0x122435f8459057a))) (q (q (w 0x23dc36184d306ba 0x10d436286c707fe 0xbfc43586c105f6 0xdc442a47f78d72) (w 0x2ac109807490ab 0x19bc0638105015e 0x2552055c0810142 0x902082c0810142)) (q (w 0xb74055445388a6 0xf0c27c851f103e 0x12ac1b8800309fa 0xaf4005801d06de) (w 0xd0c1a288d707ca 0x149441c8803103a 0x106c2de85b10b66 0xffc34786b10d76)))) (q (q (q (w 0x135c35584d50d6a 0xb9a001c3c50d8a 0x14dc00782c308ca 0x67c2a285030af2) (w 0x13e413384910502 0xdc425a83e309ea 0x1a3c35886bb0956 0x22a2007c2fd05f6)) (q (w 0x1abc3c580ab84fe 0x28408989db028a 0x32c06886510cde 0x1aac00783e70182) (w 0x1af44f2831709ae 0x135435a83db0c66 0x16f428885b50d8a 0x16cc40e85b11006))) (q (q (w 0xf1417f83ff0836 0x115c23e400f8fee 0x41424382410786 0xdbc25583e309ea) (w 0x135c35584d50d6a 0x7e408042c385ea 0x27c120823f02e6 0x121c46442dd834a)) (q (w 0x30416e848304e6 0x4fc35682c307ce 0x13b436186af001e 0x16c440185bd0a6a) (w 0xf1420d85b3103a 0xc17d86c105ea 0xffc26b86ab13be 0x279418b83db0c66)))))) (q (q (q (q (q (w 0x1af436284d50d6a 0x114a001c2ff0fee 0xc363400f89de 0xe36289d90d72) (w 0xbac4f483b511fd 0xf92161c7a5085e 0x11f42d882f51006 0x8fc1ae84bd0836)) (q (w 0xf141ff84ed0d86 0xdbc0c684db0d56 0x1ad41eb88ff076e 0x13a416186bf09b2) (w 0x23fc473833d0006 0x1afc26c86b507ae 0xc19e84e90586 0x1294025841e8587))) (q (q (w 0x165442e85b3068a 0x16a4420832d064e 0x25fc1ae82f50f2e 0x11a436189ad031a) (w 0xffc1ef833d085e 0x2472025c4610d8e 0x271c06886ad040e 0x14d440189930cde)) (q (w 0x24e420f85bd0b62 0x13ac36186af06ba 0x1b1c1ff82c30006 0x12c35f84db0d56) (w 0x12c35f88fd0006 0x21b427c404b8006 0x81c0d2826e85cf 0xbf613b827f0d5a)))) (q (q (q (w 0x404319813f05ce 0x91412a82570d5e 0x9dc4e7823e85ff 0x1ab41038271013e) (w 0x19bc4e380c101a2 0xdc640180031326 0x1e94166818d132d 0xdc435584db0d7e)) (q (w 0x16c42b885351006 0xcf449c841f0b7a 0x177c47043718006 0x20e4243881d0b6e) (w 0x1e343cb85930b2a 0xaf448082f50566 0x1afc3d2842f135a 0xd741b886b509b2))) (q (q (w 0xffc02586c30d5e 0xb0c001833d07be 0x24a435f404b8d8e 0xdc61c089a9077a) (w 0x8241f1c3870989 0x1aac35f842f08a7 0xdc435a84dd09b2 0x1b1c161804b0d6e)) (q (w 0x242a025c0030d72 0x1402161c35d0912 0x129c34786b113be 0x274c2d844658006) (w 0xd74161841b0892 0x147e09f80aa8a03 0xe9423285010d85 0xffc1e286c105f6))))) (q (q (q (q (w 0xd7424488b888cb 0x1ad426c86c307fe 0x1a3c35886c708ca 0x1b0435c8003094e) (w 0xf92232c3c50096 0x20e4401878d075a 0xeb61ae841b0b62 0x16c441c88031315)) (q (w 0xd7449c841f0a03 0x1b0417d86c30d5e 0x1e322dac6c707fe 0xeb41d483a7129a) (w 0xffc2da86b50d86 0x119436082fb0d8e 0x119a1d6c04b0d72 0x111c232c4cb055e))) (q (q (w 0x145421885ed0b92 0x86c0da84bf0a72 0x13d427d8183098e 0x16cc42e881d0946) (w 0x1224161841b0b6e 0x1b0c2dac4a706ba 0xf14360868f0d76 0x1e5e36380030702)) (q (w 0xb0e23082c30d85 0x213c35682071365 0x17d427d47f784fe 0x16cc306881d08e6) (w 0x16d420d84bd0b62 0x1abc212835d0912 0x1b1c16189e90d86 0x1b0419e868f0d76)))) (q (q (q (w 0x136435f83c50006 0xeb435b87970d6a 0x10aa161c6b90096 0x230415f85758aea) (w 0x108215fc4890b22 0xe1c4f74591827e 0x1e5e20586510beb 0xeb435b82c307f2)) (q (w 0xb0e36380030d72 0x253c435c961111d 0x24e420f85b11072 0xfe41c0835d0d5e) (w 0xcbc15d486d92c6 0x21b643686c29173 0x9fc1f883f909f5 0x81c46086ad05ea))) (q (q (w 0x1abc25f84c3084a 0x177c306800309c2 0xd7424f85e1103a 0x232623086c30912) (w 0x18cc35783cb0b21 0x24d4260459184ae 0x98c1fc896c91c3 0x81c356827f09f6)) (q (w 0x138435788e103da 0xc5c15f82f50b22 0x267c464837d0576 0x144430687f9103a) (w 0x17ac2ef85e90bc2 0x1b0c1ae8489093e 0x1aec35e846108d2 0x1afc00184a70d62))))))) (q (q (q (q (q (q (w 0x23261038270857f 0x252413b827f0d5a 0x16f409f8571053e 0x95c2c886330d5e) (w 0x8fa2c8c003048a 0xacc48084b900ca 0x12e619e88bb07e6 0x21743c682f913d9)) (q (w 0x181c1e383a91072 0xfe427a85b50c02 0x1a3c35886bb0972 0x136435f84dd0d56) (w 0x1b04244835d0d6a 0x16442788387098e 0x137435582bf06ba 0xc43686b509b2))) (q (q (w 0xb0c36186c10d8e 0x1ae402583ad0d6e 0x12e1ae89688007 0xafe26782010985) (w 0x139a161c8f3097d 0x10bc4ca42f9840e 0x12e60a28114875b 0x32c3378651007a)) (q (w 0x17e2273c0c101a2 0x135435a459192ae 0xc2440789d88b6b 0x1162436c6bd13ca) (w 0x23bc08b48e1859e 0x4f43378615007a 0x2762473c11b0252 0xc35985b511c2)))) (q (q (q (w 0x147c16e86ac91df 0xcc4319878b0906 0xf6c436830906d2 0x1afc355843513ca) (w 0x134c26b88ef0d6a 0xc35986bd09aa 0x1b0c35783c50d8a 0x1ae427484ed0d8e)) (q (w 0x6a60e281a885bb 0x7960f285150a95 0x9c2198c2cf131d 0xcc44ec451f80ce) (w 0xb7400186b30a97 0x234430a42dd8d8a 0x4bc0a086510cde 0x16d23c5c9170272))) (q (q (w 0x164216ec6c505ba 0x16e42514591861a 0x23464e883f490db 0x1ee2477c1ed047d) (w 0x235247bc30d137a 0xaec0bb8377013e 0xcc440782f3060e 0x1c21bbc18f0d7a)) (q (w 0x784285407b80f6 0x6344bf48fd83be 0x83c2a6418d875a 0xe041eb88fe875b) (w 0x94c17f437186e2 0x1ab4103809f047e 0xbfe36384f904fe 0x8f40c783b709e1))))) (q (q (q (q (w 0x81c17c84c3047e 0x98c08288ee85f3 0x1ab419b84e704fe 0x15c400186b305f2) (w 0x41635785110a6a 0x95414f82fd0201 0x131c082824504a6 0x136c35786ab05fe)) (q (w 0xdc435b818d0d7e 0x15c416e86c70d72 0x20742d888030b7a 0x1b0c35c899b0b66) (w 0xdbc10484c48203 0xbd418686b707ca 0x1afc355842f135a 0x40435a84d909ba))) (q (q (w 0x200c16e80030d66 0x5e412041018b62 0x95c04c80bd0026 0x41617a834e817b) (w 0x40420e878b0d5d 0x40600186b30d72 0x5e6460884507c9 0x142c2e685f108c9)) (q (w 0x127c2518183036a 0xc1c35b418d8436 0xcc417a89e502f2 0x111c0c68355101e) (w 0x129c34786bb0d7a 0x21742d8860d1006 0x13d426384fb0b6e 0xbe624485b3103a)))) (q (q (q (w 0xbe42188385097d 0x16cc40e84f5098e 0x1ab217cc6c10912 0x1f640348457114a) (w 0x82433784c30982 0xd341a78031007a 0x1aba0bcc17905ea 0x18540bc86b70fee)) (q (w 0x634355835506ce 0x1ad426c84dd0d7e 0x1acc34786bb05f2 0x16f429a84a70006) (w 0x21742d8860d1006 0x9dc27a84c70b6e 0x12242d9881d09f6 0x1ab20bcc6c70d82))) (q (q (w 0x1abc13f884f11ca 0x111c0c683670c2a 0x13d4253868f0d76 0x12242d9881d09f6) (w 0x63636385b710ba 0xf9c1ed80d10fe1 0x239c35b86ad0c66 0x1aac1b78381040e)) (q (w 0x136c25f84c10d6a 0x63435f843109b2 0x13d426381790236 0x16c42d98803103a) (w 0x1b0424480030d66 0xf6c31941798d8e 0x132a0c6c8e70662 0x2f217cc57d0bde)))))) (q (q (q (q (q (w 0x239c31983db0236 0x1acc0c686bf11ea 0x25446f40bd8006 0x4bc09f866f0c66) (w 0xc35984790d5e 0xd9c30a80bd0d6a 0x4040bc841d0836 0x2f636182dd0d72)) (q (w 0x1f12080c329112d 0x18cc26e86ab04ae 0xf1419886b50796 0x132a0bcc0030d66) (w 0xe3c17c42fd939a 0x27c1de421b8436 0x244219bc38505ff 0x86c27a434d86f2))) (q (q (w 0xcdc35a421b89f6 0xf1426d84d90d56 0x39c1fb43718d7e 0x5e41b843b7870e) (w 0x2f605e82dd0d72 0xb0a0bcc2b31259 0xca444f42dd925e 0x127c2dc842086e3)) (q (w 0x11841bb835508cb 0xdde16788e108be 0x23da180c30108e1 0x2f41ff86b707f2) (w 0x11e600186b30d72 0x134c24483770d7d 0x1acc23c86c1086a 0x2f41ff86b70006)))) (q (q (q (w 0xdde36186c50d72 0x1b1c1bb83c50a95 0x16d436280030d66 0x1e5c35b43778d8a) (w 0xfe435c86c707fe 0x23521bbc377017a 0x279a23cc06d00ca 0x16e425244e78596)) (q (w 0x13540c686b48a97 0xc35986b906ee 0x19442fa86c513b2 0xffc35b83f90816) (w 0xe35c80bd0d8e 0x44a05ec20b04e1 0x201c132418d8136 0x16d60f6823c86ef))) (q (q (w 0x17361b3886d0829 0x11ca2f7c03d022d 0x32c1f34615832e 0x19c404786348ca3) (w 0x1b82347c12f027e 0xec35546ad9086 0x1ae61ff86e28d67 0x22a2055c3ff0155)) (q (w 0x1aee46386e307fe 0x29c1c8821500e5 0x3ac074817f036e 0x15c4295829f0542) (w 0xb9a039c27d0b7a 0x7d4371820f0422 0xac4368854f06e6 0xc641b7838912fa))))) (q (q (q (q (w 0x200c13183e907ce 0xf1436b86cd0ab2 0xe442a040a785be 0x3a40bf81b70646) (w 0x149c14f82a101d6 0x1b3406580a70ace 0x29e16f86d70d22 0x194c338868f10e1)) (q (w 0x6de08d8139025e 0x121c24484830db9 0xac606a8822842b 0xea421043198286) (w 0x16642de8391868e 0x14ae20589048753 0x1506145840b1151 0x121c244899d0db9))) (q (q (w 0x1b8436f81e30b9a 0x136426a82f50db6 0x10842d88839068a 0x1b8c36a835f036e) (w 0xa8414586528a9f 0xea431a85710632 0xd9c0f181b70796 0x153c37186df0daa)) (q (w 0xec30b87f50062 0x69c36e41b78d56 0x6de0db86ca8633 0x9dc13f82710d91) (w 0x44c06a86528753 0x20fa2a7c11b026e 0x1b4c1e18401057a 0x354071806d0ca6)))) (q (q (q (w 0x153c3fa835f0062 0x185c0db86d1013a 0x24fa2e6c6ab0076 0xef41e183c5057a) (w 0x1af60d382748d1f 0x1aec35fc1e30dbd 0xf1436e86bd0d92 0x20e41a289e305f6)) (q (w 0xe0c36986cb0b62 0xd7c2a7868f00de 0xc43fa803b0c2e 0x1b44355809d0b9a) (w 0x1ae420f45cd836e 0x1a3c1c186d30b9a 0x1fd4018835f0a9e 0x1aac04e803b0c2e))) (q (q (w 0x6de36a81b70da2 0x153e1ff87fd13e1 0x75a2e6c4010da9 0x14443558265032e) (w 0x9f40ee80c10d77 0x1b2c0a286530d92 0x185c0db8065022e 0x107c20586e28d83)) (q (w 0x126c20584fa8d8f 0x9f436a86df0dc6 0x1b2c0a286530d92 0x185c0db8065022e) (w 0x16f436386c10c16 0x1b5408d80e10d82 0x19408b81450ca6 0x1b42360c617036e))))))))) (q (q (q (q (q (q (q (q (w 0x26d41e283cb077a 0x1b436986c90b9a 0x1b2c36a80e301c2 0x51432981470c6a) (w 0x185c0db8065022e 0xc6410a46c18d82 0x1aea10ac6ab0912 0x10744da85bd03ba)) (q (w 0x1cc20f431984fa 0x173413e8319014e 0x194c0a886d30d92 0x1a4406a80e301c2) (w 0x12406081b70dae 0x1b2c0db87d10d82 0x1ce47c89f08093 0x1b2a024c0490da9))) (q (q (w 0x12406a8653026a 0x1f5c36940498d82 0x1a436a83f907fe 0x29e0db80490232) (w 0x136426a86ad0db5 0x1a4033809d0da2 0x1b2c02483a88633 0x18d41e586d08753)) (q (w 0x20322e6c08f013a 0x462356c1e30816 0xc660db80490632 0xea418c88890db9) (w 0x10742d9881d00ce 0x4642e686e3014e 0x6dc02481150236 0x2242024c6df0daa)))) (q (q (q (w 0x33428440a78a1a 0xa7c10b84f8836f 0x1f944f84319850e 0xfc0eb43a984fe) (w 0x173606785068a1b 0x93613c824d053d 0x9d235dc3090f3d 0x5aa360c273043e)) (q (w 0x10944d546c78db2 0x1e5e0d382728f17 0x5ee440817b03b5 0x76a3e2c4a71165) (w 0x13da0d6c1d9035a 0x116a3f2c4210fda 0x12433847f182e2 0x1fde02083508feb))) (q (q (w 0x203620e880507c9 0x121423f832b061d 0x20fe41d83449047 0x21164ce842f12b1) (w 0x13021f1c20b07c5 0x752427c201099e 0x31c085486d82e2 0x225e16582ba90e3)) (q (w 0xfca44fc06507ed 0x22ce44d82bb073a 0x231e1e183bd05d6 0xa5244ec09d1139) (w 0x23960e388df843e 0xfdc1fa83991171 0x239e12b823e9173 0x2284431c86306a1))))) (q (q (q (q (w 0xe5e1cb83509143 0x222a41bc09d106d 0xe0426248ef8706 0x78c05389f091eb) (w 0x23de0ba8240814f 0x116422f818f02ed 0x23e609f864082ef 0x6a624281a908f9)) (q (w 0x18fa47fc09d0225 0xb3c22f4905813a 0x245e16682ba9217 0x108e44885b90845) (w 0x10fc22088e10ed1 0x224c1cb88d491c3 0xb3c22e4397859e 0xbcc17683c09253))) (q (q (w 0xc161e28304925b 0xf0c1de82cd1165 0x38c03481189167 0x4161aa8104925f) (w 0x5a49ac0690985 0xcac242401782c2 0xd74232416188fe 0x119641f84208657)) (q (w 0x1c1433a812d0c35 0x19f40708112907f 0x24e608d86410252 0x4a434680d70225) (w 0xffc200864d0cda 0x106c210811b1272 0x31432d493986ba 0x10724a4c6e90cf2)))) (q (q (q (w 0x137439b494d8816 0xd741a2494f8da6 0x2566341816a92ab 0x1c1c4b0c1a102d5) (w 0x25fe383816a92db 0x6324c5c9af05a1 0x9ba4c9c24300d6 0x1b426149978446)) (q (w 0x6440c581d49337 0x26a61fb8702933f 0x26ae0ed81a30359 0x26b60d087c304e5) (w 0x1cc24cbc21d132d 0x19b24d9c35f06ce 0x1124dac3ff0802 0x10aa4dec88b02ea))) (q (q (w 0xd0a4e3c50b0b8a 0xbec1a249cd85f6 0x274e06a88fe939f 0x23fa4ecc3851115) (w 0x62c0ec48ff81c2 0x90c0e9827493b7 0x21a444e49df840a 0x21a60d380e50706)) (q (w 0x4624f1c9d101fd 0x102c3ab49e7808a 0x208a4dac9b50cbe 0x131c4844823834e) (w 0x217e4da885e9213 0x39c1fb806f04e1 0x266e4cd80bc93d3 0x107a4f6c4890d0d)))))) (q (q (q (q (q (w 0x5405b49f386ba 0xb94003801093eb 0xd7c0278421068e 0x4617d83e8800f) (w 0x19ba027c0df07e5 0xffc33e49f78346 0x25640b881a893f3 0x12fc26284cf0416)) (q (w 0x5c433741a9885e 0x133c4ac846b08b6 0x19be21788f3085e 0x7144ce8309120d) (w 0x19be16586830cde 0x1a0c3378161120d 0x116a337c2cb085e 0x6a44ac88f388d6))) (q (q (w 0xc244ce84970353 0x12fc26684cf0576 0xb2c21786830cde 0x19be4fb8958892f) (w 0xacc4228387061d 0x125c1c282d1092e 0x26740e281a8861f 0x5c448d41a9885e)) (q (w 0x10bc4ac846b08b6 0x193c4b58598908b 0x18433f80ff0f1a 0x7b433c82bd00d6) (w 0x21140e081a50ce6 0xca4196867d0d12 0x5840d482f50616 0x133424b86830576)))) (q (q (q (w 0x3fe21784c5099e 0x19ec10484dd0ce1 0xc3c26280ff059a 0x10bc161868d085e) (w 0x10bc26782c281ff 0x10bc22f818f0cde 0xaea0c7c0ff0f4a 0x12fc26681a988d2)) (q (w 0x3fc3d2868300de 0xc3e217818f02c2 0x58418785c10351 0x10bc07f87a5031e) (w 0xc341a740ff8d06 0x6a601f834e831f 0x904187c0670479 0x170604d8992892f))) (q (q (w 0x1d8a337c2fb0f01 0x1312341c64b0796 0x3fc34547a58862 0x1e42483c685108b) (w 0x217a189c2b30626 0x19fa3c8c3f907e6 0x1f763ee86130282 0x1b3a114c1a70451)) (q (w 0x120a48dc6df06ba 0x11044934959832e 0x1f763ee883e924f 0xbe22cdc2a90b35) (w 0x4e42a042f9887a 0x16be15985ae8a83 0x251241fc20b1335 0x1044504945850a))))) (q (q (q (q (w 0x140c28c80389143 0x140e17d85fa8073 0x222228cc36f1115 0x6324b5c5b3103a) (w 0x824121499381aa 0x1224239499b8136 0xb5618982d493ef 0x4cc32b43139142)) (q (w 0x27ee04a81129143 0x1ca24d0c9a108cd 0x12624fec62506c2 0x117a24cc47f02c2) (w 0x26c4df498b9316 0x27fe04d882f137f 0x1ed2500c2fb07d5 0x68c0ea4a03834e))) (q (q (w 0x15601f8054940b 0x5aa503c099047d 0x7e40b54a09887e 0xe6e1cd84d083f3) (w 0x1422268c96b13e5 0x37c1fa496b8106 0x22242e788909417 0x9cc14881f88b9f)) (q (w 0x23f42bf4a0d84ea 0x28460328274941f 0x8f2509c1cb08fd 0x242427c4a1582ea) (w 0x3fc343490987ce 0x28447b4a178d16 0x94c12a8a089433 0x24161d289049437)))) (q (q (q (w 0x287639482fb0e91 0x1de250fc19703a9 0x21431f4a2189b6 0x31c32a4a23811a) (w 0x19cc04386ea944b 0x21c3684a278c6e 0x5aa511ca230c6a 0x1da40b54a298eb6)) (q (w 0x28b617a84749457 0x1e22463c381118d 0x130a179c2ed05e6 0xaec1d18a2f80ce) (w 0xfcc44d88c705e6 0x139445542f38702 0x28ce27284c29463 0x28d61258127053d))) (q (q (w 0x131c285849109ed 0x10940ab84c10b8a 0x98c011819e946f 0x24d411f4a3984c2) (w 0x19c49a4a3b8412 0x132c2a985f0926b 0x1d120fac21103ea 0x130a2a9c4d709ba)) (q (w 0x1bc4874a3d840e 0x29061bb83e8947f 0xd7439285af12b5 0x1c922d7c74306aa) (w 0x15f24adc47d061a 0xa1c2fb457d880e 0x9fc50186ea8bef 0xec3e84a0384ee))))))) (q (q (q (q (q (q (w 0x50433d86211487 0x19ea522c11b025e 0x44a3dbc12f0f6e 0x292606b8a478a3e) (w 0x27123dbc11b0f6d 0x73c3da49c586c6 0x73e0d3847f0932 0x65c5164a4b8d6a)) (q (w 0xfc0eb834f145b 0x293e47e85f0949b 0x4e433d8a490cb9 0xa8c13b811b025e) (w 0xa763f086eb053a 0xb72524ca450d69 0x12942d7873707fe 0x9fc26987450892))) (q (q (w 0x1c0439c8447084a 0x20743a087430e8e 0xb762b6885d0ad2 0xb742d7ca4b0dd5) (w 0x27c216ec741084a 0x16bc3a38a499492 0x1d0439c870105ba 0x844ad42dd884a)) (q (w 0xffc243849b0e6e 0x84427c85af89ee 0x16042a488fd1472 0x11344e285c30b8a) (w 0x207442e81570892 0x15b42ac883909a6 0x1a6c39d85670ad2 0x1bac50181df0e72)))) (q (q (q (w 0x1d0c16e86b5039e 0x1d1c21287410e02 0x27142d7831892b7 0x156442e85950c02) (w 0x83c10b8a390aba 0x17142c0854911fa 0x112422681570b86 0x1bac4ad829f09a6)) (q (w 0x1ad450181cf148a 0x1cec3a082dd03be 0x1c0439c84250d36 0x22220abc7430e8e) (w 0x159c13f89f10832 0xb762ef88910c02 0x29340f381e90a65 0x113652287b68833))) (q (q (w 0x22c42c0c0690f8d 0x91422689f10dd6 0x12842f58571053a 0x109426d84490da2) (w 0x12243808739088e 0x109c3a287430e8e 0x85c17c444d82ae 0x13dc14f8409080e)) (q (w 0x15fa2d7c4891112 0x29323dbc409080e 0x127c3e3c72506aa 0x15b4306885d0096) (w 0x132a4adc4890ace 0x13dc2038217149e 0x17843fc881d083e 0x29322f4c49f0bd2))))) (q (q (q (q (w 0x16bc39286010c1a 0x17a41aa836506ba 0x1a6c39d8715053e 0x18844ad8a450912) (w 0x16be0ee86b503c6 0x16064588a310b01 0x1b442d7827f0dd6 0x1d1422684db0892)) (q (w 0x1ce42128157084e 0x55e3a187470e02 0x9840d781970931 0xc3c47b41af9472) (w 0x10242be442782ea 0x14cc0d1847e8893 0x5f424cc487089b 0x131c2678a3709ee))) (q (q (w 0x1d1429e84c103de 0x1d0c0d781ed0966 0x1d04212869b0e76 0x10a42e285490aee) (w 0x20742b3855902ae 0x1bac0d7c6b50ad2 0x12ce4c986d083df 0x1bac13f81ef1491)) (q (w 0x209433d41ef8e72 0x46c09f812f0c7e 0x17a642d863e8afb 0x142c124824f0da2) (w 0x91415082870512 0x15f434d873b053a 0x1d042128a4a849f 0x9fc0d741ef83de)))) (q (q (q (w 0x142e21386d0835f 0x291414f8245048e 0x1ce43a188fd0d6a 0x216e39f869b0e76) (w 0x12ce33d84b30cb9 0x1bac13f81af10b5 0x10a42e281ef1496 0x6be0ab84250e82)) (q (w 0x12841b281851341 0x1a6c39d829d1122 0x1f1c20f41ef8912 0x7fc138442993e6) (w 0xd942ba47c781b6 0x224420484070952 0x207442e888909ee 0x291415085690ada))) (q (q (w 0x12240ab873b0e2a 0xb8c2ba49c5835e 0x108420484070952 0x1fe424e888909ee) (w 0x15a42b7895b103a 0x12240ab873b0e2a 0x85c4e3457583ba 0xb8c21042178952)) (q (w 0x1eda4adc365093e 0x1fe4214895b10b6 0x181c304860d10ba 0xa7c10b84f70c02) (w 0x78c0f086210aea 0x29144e281dd03be 0x1a6c39d87150e72 0x6bc3a1848902ae)))))) (q (q (q (q (q (w 0x1ad4375827f0853 0x1b4442785528aeb 0x1c9431087e90832 0xd541ae836708c2) (w 0x183442e88910942 0x1cfc21285670ada 0x106639c848902ae 0x1d1412488ab0da1)) (q (w 0x1cec26384a9042e 0x85e0ab84250d36 0x37c1fa8a2d04e5 0x13d41fc83ff0e6e) (w 0x1784306881d042e 0x106414e81ef0bbe 0xa1c14582890cba 0x55c39c89c504ee))) (q (q (w 0x15d40d787430912 0x7e4275823c835f 0x1b4425d87e902ea 0x6842e2842b09ae) (w 0x9dc14387b511fa 0x1cf439d81af0852 0x55c39f84250d36 0x55e35a85750e86)) (q (w 0x46c09781390965 0x1c040ab8746835f 0x5d4275849682af 0x14ca20cc7e9042f) (w 0x1394267823d02de 0x68c13081ed0982 0x131c161423d832e 0x8f423f848709ee)))) (q (q (q (w 0x207420c873f10ae 0xa842b385690ab2 0x1d1c0e78a030dd6 0x220a214c739148a) (w 0xffc204840706ba 0x224447180270967 0x217446084731112 0x15a42b6860d103a)) (q (w 0x122413f89f105ba 0x1bac2c088568983 0x1d0420c873f0982 0x1ce43a38a450852) (w 0x1c040ab873b0e2a 0x121c0b8844c8853 0x138426784f708b6 0x154c39f82c3098e))) (q (q (w 0xa842b4881d09b6 0x29143a386d11406 0x256c259444d8e72 0x9c259c8891122) (w 0x11cc40e885d0ff2 0x15a42b6856f1182 0x9fc16e89f10c1a 0x1ce40ab873b0e2a)) (q (w 0x12ca260c7470912 0x15bc40e885d0ff2 0x122415085690ada 0x9dc105826e8967) (w 0x11cc01381970966 0x55c39d87151182 0x154c3758489148a 0x91c14489a089c3))))) (q (q (q (q (w 0xa844ad84a10492 0x15c43fc85df053a 0x13842eb85d50c1a 0x291434d873b088e) (w 0x136c39f44e18912 0x11343a084c109c2 0x1b4439c8747148a 0x166a214c7010852)) (q (w 0xf9427c838b0956 0x1c94186873707fe 0xbd439d836506ba 0x15a440e85671006) (w 0x138606f85da889b 0x1af2214c4290d69 0x15d610289eb00ca 0xfc424847b069d))) (q (q (w 0x176e1aa83670c42 0x102c39b84e10cb9 0x1882270c3f907fe 0xd541b38351007e) (w 0x1d404080a88bc3 0x7c40c281870486 0x28e423383d103da 0x151c2e585210b46)) (q (w 0x101c22487b70a76 0x123c24882e30816 0x17f42518421083e 0x21742b5852304fe) (w 0x27c42b787f90ada 0xd742ed872480eb 0x1d42ba86ea8153 0x5d439c8a450152)))) (q (q (q (w 0x1c543a288570866 0x1ad43a085590e76 0x2a60d18a1a80eb 0xc343e4848309e2) (w 0xfe420385890e4a 0x112c243848f078a 0x107c39b846108c6 0x153c2fe84a30842)) (q (w 0x217439f873b0e2a 0x27c42b787f90ada 0x1d042178739148a 0x1c940d48620830f) (w 0xd8c1ae8367089a 0x27c40c381a986aa 0x1d0439c8a4504fe 0x13842c48724830f))) (q (q (w 0x112c24783ff080e 0x1294251841f08c6 0x6a43a0873b0e2a 0x15b42b7885d0ff2) (w 0x69c3e582770542 0x1ce452281870dd6 0x20e403a842f0e7e 0x1cfa03ac6b50e82)) (q (w 0x61e26d8553085e 0x1d040c380750da1 0x1d621487010e8e 0x1ce20d4c3870bc9) (w 0x7c635a84c1148a 0x11360ba803f0359 0x1ed20f8c1f10dd5 0x15f4259846384ee)))))))) (q (q (q (q (q (q (q (w 0x11cc0cb80270e72 0x1cec38a88c10912 0x1d40f8874702ae 0x107a013c7010c1a) (w 0x17a203ac4a309e6 0x1c54127857f079a 0x107414e82450e76 0xd941ae872509c2)) (q (w 0xa84375807506c6 0x1d1c36881af13e2 0x1c043a081870e72 0x177c2d885670852) (w 0xa240f74075804e 0x1bac2be82a1050e 0x159c39c874705ba 0x17d439b41af8bbe))) (q (q (w 0x111c0d741ef8cba 0x9c03a846f0862 0x452013c7010852 0xc9424a40758076) (w 0x117c01f82d0822b 0x13da0d7c1d9135e 0xb0c26384cf0932 0x5c40ba86d10aa6)) (q (w 0x15a440e8747035e 0x98450d85b483e3 0x5d40ea81970346 0x15640f881870da2) (w 0x102c0f741f18ace 0x107a0f7c3f907fe 0x7bc127c4fb0936 0x157c2ac87f90c02)))) (q (q (q (w 0x91c29b85451472 0x5d43688553045e 0x77434d873b035e 0x78c31081e103be) (w 0x9fc35a8739148a 0x61c285429d8e8e 0x7c414f8245053a 0x1d040f1862103ba)) (q (w 0x9c35a8739148a 0x7c63a3870104fe 0x11fc24381ef09f5 0x15a42ac881d047a) (w 0x8f63a387390ace 0x91410489230989 0x1ce4522823d053e 0x125a11ec74704fe))) (q (q (w 0x93a054c1d50152 0x15a42b7881d0ff2 0x13e42638a3a849f 0x178415e844e853b) (w 0x27cc20f8725093a 0x180430485c70ff2 0x93c14f8245053a 0x8f4054816d03de)) (q (w 0x1cfc26d88570da2 0x7740ab827f03e2 0x1ce452287470e82 0x2a638080270d6a) (w 0x26ec20f80c10f5d 0x19ec219835d03de 0xfc01d81750e4a 0x7540eb86d10062))))) (q (q (q (q (w 0x1bac0e781a7030e 0x1ce43a38a450152 0x78c31086b503ba 0x2a63a08701004e) (w 0x1024203895b12bd 0x15bc127885d0ff2 0x135c14f85af0ada 0x1b44522848904fe)) (q (w 0x6bc0ba87390e8e 0x77439d8715088e 0x78c31086b503c2 0x55e0548701004e) (w 0x9fc14f81ef049d 0x61e39c8747148a 0x1ad40ab873f10ae 0x1f920abc701004e))) (q (q (w 0x17c415782e30996 0x23f44d0849d03e3 0x122426b82470b5e 0x5d439c87470da2) (w 0x1a6c39d8447035e 0x1ad40f081df03ba 0xa5c05481e30c42 0x8f638080270536)) (q (w 0x12740f787ef1111 0x134c39c87470b5e 0xa6c11e873f10ae 0x1c040138157052e) (w 0x61c35a41578152 0x55c21a8701004e 0x26820c3c0a908de 0x1b4412388fd03e2)))) (q (q (q (w 0x12242d7849d084e 0x1d1c12282970536 0x129c22381870e72 0x1cec0ab84350862) (w 0x1ad40f081df0d36 0x2a42378701004e 0x68403689ba82af 0x213c1058533098a)) (q (w 0x5c40ba86d10aa6 0x16043684187835e 0x61c39f84db10ae 0x9c406d865c830f) (w 0x1fba0d7c2770516 0x6bc2d78889093a 0x1ce43a38a4503de 0x61c21a820b094e))) (q (q (w 0x1c0435a81e30c42 0x2a4237802703ba 0x107a013c1570dd6 0x161416340a987fe) (w 0x259c2b441578a12 0x5d412285b4830f 0x9e0138742835f 0x23ca0f7c0cd09f9)) (q (w 0x8f621781f182e2 0x2422127c3551131 0x27ca14bc81d1082 0xd9c054429b8b62) (w 0xa7601b84fc8153 0xe5400482df10f1 0x107c27c83230036 0x3a40858109083a)))))) (q (q (q (q (q (w 0x143c3fc860101d6 0x98c2af85590a52 0x6e14280c50816 0xabe06883ff1371) (w 0x194216ec363141d 0x8bc13142df8802 0xb842334323853e 0x6d40dd84a30942)) (q (w 0xc96511867a85c3 0x204c1ff80d1052d 0x168c1e8442981a2 0x72c24143d18a76) (w 0xeb413041cb837e 0x11fe040879a889f 0x98a247c4610fd1 0x14b42ac879b0fa6))) (q (q (w 0x124606882a10ace 0x7da24ac16f092d 0xa4436341f78aa2 0x70414a4499851e) (w 0xa24dc27104ea 0xc40b6849d83b2 0x5540fb416d83ba 0x10741d7890283ef)) (q (w 0xeac4a944b391b6 0x13e2259c4b3074e 0xd7431444c187fe 0x1172270c9b30c3e) (w 0x136436d44f388d6 0x79c0eb450b89ba 0x18c2291c1a10a43 0x2261d28a230112)))) (q (q (q (w 0x14a60f4816f03b1 0x5aa299c8530ee1 0x16e447645378ee2 0x152c4f9454593e6) (w 0xbec46b454b86ba 0x18b41ff86228aa3 0x15d64fc868c8ad7 0x12ca2bec53510e1)) (q (w 0x135433544b381a2 0x1e28b80068b0b 0x13d427c83210925 0x124e14381f68643) (w 0x3e228bc0d10d91 0xffc2594589805a 0x9601283028967 0x14b42ad85670645))) (q (q (w 0x50430843038a5e 0x135c48343238272 0x21541f345a389b6 0x122439843e987d2) (w 0x137432e45af8e5e 0x171e40c87468b6b 0x142c39f84db0da1 0x1cfc26a87788a17)) (q (w 0x161432e45db90ae 0xa4c0e680f88b0b 0x17860918656839b 0x5aa2f4c80b09e9) (w 0x135c33845f1837e 0x1b6a310c68b0bfb 0x1b8234dc4d709a6 0x16b235ac69b1442))))) (q (q (q (q (w 0x31c486457d8afa 0x1ffc43846c785f6 0x15f42ff46d18802 0x1b6e26987748afb) (w 0x1c32392c5a30ce1 0x18e239dc649027e 0x18c239ec12f0252 0x191239fc12f027e)) (q (w 0x18ba3bcc63509b6 0x193a3d7c1290246 0x1ebe3d786310266 0x5aa3e4c76d02d5) (w 0x13643a747d38e9a 0x13643bd47378e6e 0x16bc39a47478e8e 0x192409986688fcb))) (q (q (w 0x1cd42d784fa8fdf 0x215622b83c29033 0x1e0c42bc4d30eed 0x1cb4269873290b7) (w 0x21e616783c090e3 0x22d2441c2cf0f81 0xd9c44848998122 0x233c3cd865e916b)) (q (w 0x238e331816a919f 0x1d02479c4d50cf5 0x1d0a481c77509b2 0x19a2483c6490796) (w 0x1d4a484c61106ce 0x13643a1490d9112 0x136432e49538eee 0xf2c375495f8cca)))) (q (q (q (w 0xf2c32e46eb8c6e 0x11e402249678c5e 0x26be0508113022e 0xbca482c0971209) (w 0xa3c3e342f38882 0x22611680888f8f 0x150a21cc4391341 0x10ec08a454382a6)) (q (w 0x47e08f86c6822b 0xb8200dc1230035 0x554451415b82b6 0xb8621784be82ab) (w 0x1b4221dc1390a55 0xd7c1a2452b8246 0x7160e2816a8d8f 0x1b4611f806f1115))) (q (q (w 0x1d7a451c51104c5 0x47433049a18912 0x257615e895c9367 0x98a4e2c3670ad5) (w 0x27e614289c7818a 0x424b7c3c512dd 0x32c20089f3100a 0x280e102891c8803)) (q (w 0x247228fc0650a3d 0x27c4154a0f8412 0x1cf439f86749057 0x4f609e861a9443) (w 0x28b6372813f0c6d 0x209251bc1450319 0xec46e4a39828e 0xffc4d184c091bb))))))) (q (q (q (q (q (q (w 0x29260378242948b 0x542525c35d1399 0x4f431c4a4d8076 0x1dc0a480b4827b) (w 0x17862f08674816b 0x293e0d3820504e9 0x178409c812f0c9d 0x1bfc09786788bc3)) (q (w 0x1c24097868494a3 0x10de21b89cc94a7 0xa4fdc14313f5 0x134c3874a5583ae) (w 0x1bc4914a578e12 0xbac17780ba9247 0x1ac03684c485df 0x50409f860e94b3))) (q (q (w 0x29762dd841094b7 0xc8c32b81370c35 0x156c13f8428826f 0x297e04f88c68647) (w 0x157c14f87bb04c5 0x6444b047bb8ade 0x1312530c1d903b6 0xfc2531c209070a)) (q (w 0x27c4774a65876a 0x17961c185e491df 0x19e432d89f90dd1 0x287e0ee8a1e93f3) (w 0x2662044c0890649 0x78c2e74325813a 0x1640e4802e94cf 0xa2c444402f80a6)))) (q (q (q (w 0x16648b878880a7 0x1be20e4c48908e9 0x245e315877f014e 0x98a534c1e30c31) (w 0x21240014a6b8182 0x29560ee8a5494db 0x1d5a21bc4370021 0x29be3c087350022)) (q (w 0xf9c486c90d0ea1 0x29c640e884114de 0x10f42ce817f0a71 0xdd44f883190362) (w 0x167614f84f90716 0x1bfc38884890a05 0x1c3432b87030e16 0x29ce06883e68a07))) (q (q (w 0x29d636584db0e11 0x28453bc2d30781 0x2946528872894f3 0x29ee3af812f0e15) (w 0x10da53ec12f0e05 0x27f4533443781a2 0x1d843af862504fe 0x8cc2a64a678e0a)) (q (w 0x98c0bf81df041e 0x14444f8829f0f36 0x206430585710a6a 0x1c9c37f80d104fe) (w 0x29fe33c872b0e62 0x9fc499880b1111 0x1d243af8a1d0cfe 0x19f2540c7050ec2))))) (q (q (q (q (w 0x29ec3434a7d94fa 0x2a0e401801094f7 0x195c31c811d0ce9 0x2a16093862e823b) (w 0x290606582851481 0x29d63bc813f14e9 0x108a47cc8f90e05 0x108e055870d06ba)) (q (w 0x1dac1c5848d05f9 0x130427d817f0d4a 0x9fc18c89651112 0x2224244825e8717) (w 0xf94211838b0e1a 0x16f42b8801105f6 0x20742d8860d1006 0x24321c5c41d0b66))) (q (q (w 0x1822211c70304fe 0x108c1ae897b92f6 0x78c4a34a878ea6 0x1cd45288a7e928f) (w 0x16762ce826494ff 0x1c2c0688a7304fe 0x20741c586870d46 0x16cc2b885111006)) (q (w 0x2a2620e85bd0b62 0x1a241ae897b1111 0x106a4bdc27f025e 0x19d41ae8933100a) (w 0x29ec17d897b0e1a 0x424bdca871512 0x183440182fb04be 0x28d4042879484bf)))) (q (q (q (w 0x2a26409829694f7 0x2a2e15982b50821 0x296c321813b0c49 0x296e26d877a8277) (w 0x15c44b28511089d 0x10bc19a8a5c951b 0x204c26149b7936e 0x182c1cc83a30a22)) (q (w 0x121c19a84fb0822 0x1564544481387f2 0x29ca52ec5670ad2 0x1b4a1bbc0d106ee) (w 0x6cc0cf4a8989b6 0x20620cfc26704c6 0x27320d9c6ff04fe 0x18041dd8839057a))) (q (q (w 0xd74289888906de 0x2a3e2d989f28a27 0x10e2548c1750005 0x16745384a9385c6) (w 0x27cc2de85b30a22 0x166a2cec9f30fda 0xf9420f835b86b6 0x159c2b788030ff2)) (q (w 0xc640bf82fc8b37 0xe3c2cd896513e2 0x122c24682fb0716 0xd6a245c4fb09f2) (w 0x107c1adc38906ae 0x182440187f907ca 0xbec1c5848b0c02 0x12c0c18a928713)))))) (q (q (q (q (w 0x16c42ef88910836 0x1c14244825f06ba 0x1a5437f870d0e16 0x60e13f82810506) (w 0x1dac344812f0711 0x144c38684a70d4a 0x29742ce425f874a 0x1c2c34380d1025e)) (q (w 0xa0e25386a30efa 0x11c402582bd0f15 0x20e4306885d139a 0x12241ae86010c0e) (w 0xa0a025c2fb1112 0x2a0453f825f84be 0x111c4db8183064a 0xe2625383f9074a))) (q (q (w 0x11c639684db0d9d 0x122e3ba84db0db9 0x144e24485e90021 0x15a2cdc1e30c4d) (w 0x18f40a480b901e6 0x204052861f06aa 0x107c12281dd0062 0x1f6c3cd841d0152)) (q (w 0x14bc2d9896513e2 0x9fc068832314ba 0x1cc437f867914a2 0x2a02079c3f90e52) (w 0x281a12fc3a504be 0x784546459d84ae 0xd744f9854f0b7a 0x1674510854f03be)))) (q (q (w 0x1a0433f85a306ba 0x12f41bb87250d12 0xca4241847d032e 0xdbc1cc8411066a) (w 0x129c1fc825f122a 0xc940798a8b0712 0x202c008425f8826 0x25641bb44839112)) (q (w 0xa0c48a836f06e2 0x1c1406888130906 0x97c383870d0cea 0x2a2c1c483f9074a) (w 0x97e209832501e6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(3,4371425231985412696714233838344356115507191822),(6,127242025229758921382625287),(7,8597223194671707512982),(8,12765628834750780792858),(11,109963310661769),(13,2535548817783202240660741470543901),(16,827043686533867342118183862342),(18,12175328513094859710491),(19,1753174),(23,62871669612204502599975048),(28,23576488605834182997917702),(36,12215115830),(37,4685546137609459657245335354990652),(39,990912328639144093),(41,114852565058373786924490781),(42,62871780364736984255660168),(44,601708682971479263127449272524),(57,309517654212968340240143351840),(58,788217906391629969),(61,7859258829188887683222),(68,7896026205551489114135),(83,309519165923712737481087778833),(84,106390084321065885076029457),(85,309514329630174497402702397472),(90,6789108968389319205000),(94,133603280773274),(121,40379783319341589139489525116768469051),(126,990895282853224588),(127,1094503917570736158),(128,1026942225639629000),(130,113808983597131),(138,307042076882487431396084695084),(142,711654513232576545),(143,34156102417216046910119953),(155,85771571437601),(157,83572547919905),(158,684626314707599393),(170,2028404386284037923462673126735878),(171,252565762575990229080561762310),(173,13578424996245335941165),(174,14905419600110310195234),(176,129207784546474),(182,3288653839),(187,1040455772025569454),(188,8671005660219488985293),(189,1035927981598785678),(193,579418202677413558228309483579),(195,1445724207648178236),(198,100616052662426),(199,1058466322915647630),(206,1342104577746755594),(207,94911671576630320557146122),(212,133605428519099),(214,1053944579131490446),(215,1040432130981044275),(217,114856586867426516556955707),(219,123615100291544634567647238),(226,1067478468093370536),(228,13356005721448724906026),(229,129206173704365),(230,544750745893543643508466991252),(231,129207784399023),(242,277328793864097631546246447120),(247,117570471193471488694116358),(248,127008761045161),(250,526983834202718259),(251,34456821090472030252384262),(252,8412557571359201657000),(266,61057653792546199937327158),(267,128108608282799),(269,63140865383266934065693321275441217602),(276,1103511113872875695),(286,1094503917570875561),(294,11806208973589042167833),(295,932356185285451857),(303,40379783324296373714329583573931622459),(331,1032515441575152628765896966170),(333,15200626076827052007456),(334,117570950840342602533953546),(343,309514329630138465305336471574),(344,87971601817753),(351,133604757168309),(353,16376553698),(354,2028456387322359838346025126608906),(355,12027736550504451858438),(362,70730646931632093518160014),(366,153824247165813226898073070772647151149090),(367,12765583798204147130397),(368,1099011915513651410),(371,37783211921949166198521888),(375,7416487435122425118868),(376,8412710711340798976150),(377,1094502817254269082),(380,35365286459720864111280180),(382,289712427268365146958739079202),(383,118761685926071),(384,7343049349592778218679346689310730),(385,86742825904327642453377050),(386,118207567044679),(391,101167352037527),(393,579425459663930110099156361358),(396,114859759342597481028821024),(399,1504253408134668358),(400,517249969260297448407461202620828797698114),(401,1032515439619671655611617468447),(402,133605160050847),(405,34156139369260888915304480),(408,127008090284239),(411,133605160050871),(422,133605831139541),(428,13577366650333038239821),(429,282280555681626286357427658831),(437,1026937277300465809),(440,1026942225236975816),(442,1522279351986061395),(452,40379986155820654966589977086994899003),(453,20771499893782615057358134401888116768),(456,871610736541905742518072639502),(459,8523422700980246069390),(461,134706416476340),(468,37781330205425513064038426),(470,34458075464566542386429992),(475,133605361270971),(488,247614909629780805311978291224),(497,133605831172283),(500,57491443542417847953778846112267059206),(512,279806791223248854758038175773),(521,14832844956),(522,12987016787981636993041),(524,127008761110703),(529,114856586921469712085499963),(531,127005942538415),(532,8458542304514273450104985848602655),(533,194621209362531),(534,14430150809),(536,15705358563),(537,16242229475),(538,16242262243),(539,264946977058590268120166260767),(540,31738066224962816010682402),(541,4612122915974116999197),(548,122408351372412926619615298),(550,70730683775565250262589585),(551,52174511276858908223245567086349860904),(553,133605831172279),(561,12550750269),(562,29319698112943136232964110),(563,1621353597059530792),(566,128108541313192),(568,126457663111246),(572,127008023109787),(575,10552217703737335218207),(576,8670987641972487217325),(577,309519165923766794971609792538),(581,128658296979562),(583,1040455771018879081),(584,3732416480631746550397719739105311),(585,2535583470735090244818513564876806),(586,101167352111273),(587,12349530278),(588,6973711533059362496566),(589,842272098311438490),(590,11812520078),(601,37782510941182860168790047),(604,716158662750642318),(605,127008761110697),(608,14020088509750865256508),(613,1675403390463148084),(616,309519165923789313519502458912),(623,1751962934055714870),(624,113259362132049),(627,127008761307337),(633,127006881947814),(638,1751936541212622854),(639,1860046026913366058),(640,7160225445169943149278860122120266),(641,8634058124475004092475),(642,14315123789751604543522),(643,1823994135250550790),(644,1842008533760032774),(645,15436791990),(646,932341891634380945),(647,3514655),(648,3547451),(649,309520072839559989372977274906),(650,14499591230488700059682),(651,6863008500583537827867),(652,1035946125620854867),(653,3481873),(654,3547409),(655,12617998487),(656,788225053955334286),(657,842269349196734606),(658,3547417),(660,824254950418817166),(661,3579078221848289452046),(662,3383583),(665,15369650290),(666,3547423),(667,1089970077414260850),(668,14794739135668052885538),(669,14499591248083033849922),(670,1765473732937826358),(671,1837531326975754294),(672,4612122915974116933661),(673,30225285546889652440727562),(674,34156139369260889183739936),(676,3350827),(677,34155991763780352463994912),(678,34458075451054643992690728),(679,309514329630138468605683433504),(680,104576695564622343550132250),(681,16242098231),(682,3383607),(683,3547447),(684,3383611),(685,3416379),(688,3121467),(689,3350845),(690,11585118278274758623261),(693,981863890114289680),(696,3547457),(697,3187015),(698,981871586695684126),(699,3219811),(700,14647165200672710262850),(701,3219787),(702,309517351944682983435171766286),(703,15052993570294320398402),(704,133605830910135),(706,133055269535772),(707,37783211994004011390222362),(708,66498483964537087903039633),(709,11806208973589243494429),(711,34156139261156903793066016),(712,129207784661199),(714,3481935),(715,3514703),(717,8486150854381987700785),(718,118209782366361),(720,2892119),(722,2842945),(723,2842911),(725,3514715),(727,1053955570891857998),(730,117658213605404),(732,3023201),(733,133605831188693),(735,824256049930616982),(736,100616455323807),(739,14362787964),(742,122407096840658888262115334),(743,37783101309053563100954672),(744,3416427),(745,3481963),(748,1058448728514674830),(749,16242229462),(750,24181431311140196295327758),(752,86871888371745),(754,120960977658043),(755,23879015370781403396653070),(759,932333094467453073),(760,1026919682966642856),(761,87971601694747),(762,133605428519069),(763,123617277192009961460531234),(764,14765744330),(765,4612172457219889520669),(766,100066162270238),(767,104576695564619044209549341),(769,10551929453568162258970),(770,133605830877365),(774,3383659),(778,1630397080600928354),(784,133053122068510),(808,12765561280206010277917),(823,1053910488633172043),(833,1089954680358510679),(839,532377691032703401500782886926),(845,15436529779),(854,2535581004224740196409047903346705),(857,819742553087795254),(858,16242229430),(860,819708464737247286),(861,1058459725644292241),(862,1058448728716075162),(863,819690869933613073),(864,102816485294234),(867,12322861933837510909966),(872,8486470661088325591190),(877,128658296430698),(885,7896044216647773003834),(914,129204831371294),(923,126458468679770),(925,83570400698401),(926,83569393541151),(927,711652310518341665),(931,15436791932),(956,126456052252696),(964,1094495120471548102),(966,12322934001327489499206),(967,125359158403281),(968,115459191160925),(969,2629919),(970,1445673074652561430),(971,1058449279075868826),(972,1292568831210160160),(973,10551947470165694996502),(974,986402131606118542),(975,932357836364963985),(976,1292568830941724704),(977,837722313356206107),(978,1094503367748239538),(979,1026940026482163865),(980,12986944725439260139551),(981,8486484160886587252763),(982,133605831098519),(983,711654513232846881),(984,1035907085978312785),(985,711647912471961630),(986,12617998506),(987,123315045737123898500644930),(988,1058466873409683663),(989,1059731987518848873676346228762),(990,1094495670428688586),(991,1026940026280878283),(992,8412692695292820635790),(993,103915594293390),(994,124807925784691),(995,12550840477),(996,98967590600816),(997,1094478076094898346),(998,981870488190722141),(999,702623118883528763),(1000,10738720910),(1001,981883686357368922),(1002,12987016787981636935697),(1003,120960977617055),(1004,10551947470165694996494),(1005,86441775180659589822799886),(1006,10604380193),(1007,968374535870169230),(1008,11806479192865622130736),(1009,10551974489564368805902),(1010,128656685768782),(1011,7490080713748104462364),(1012,1044962122311065775),(1013,19647258394216945615552526),(1014,3121505),(1015,702645112270495777),(1016,1044962122311000233),(1017,932341340871843994),(1018,12214255646),(1019,936862535235526815),(1020,3514721),(1021,2892097),(1022,1445708812874547232),(1023,1292586425543950368),(1024,3121473),(1025,3383643),(1026,2892123),(1027,2842939),(1028,1292566082363932698),(1030,29319845736440270149992480),(1031,1040449725382910154),(1032,981872139538481230),(1034,14362787904),(1035,117659959279646),(1036,14020579451587936239676),(1037,1040432131183337622),(1038,3416445),(1039,14315123807345938333762),(1040,103366643802285),(1041,8670987648019868377263),(1042,102815075917977),(1043,16309330098),(1044,1589806406616612896),(1045,120411020517559),(1046,1062978718233223343),(1047,932341340804694166),(1048,16242098240),(1049,12214599767),(1050,1094504467595583658),(1051,120410952958111),(1052,3383631),(1053,2892111),(1054,1589814654229069838),(1055,134156727582907),(1056,3416411),(1057,1094503917571162290),(1058,1058472916629209118),(1059,1044962120432017583),(1060,1040432130981970062),(1061,85766269542459),(1062,8929061886975671803965),(1063,133605830910133),(1064,19647110820264355939139598),(1065,16309330130),(1066,8523418197380820164758),(1067,15435980912),(1068,102816686727318),(1069,16242229360),(1070,3481969),(1071,14631010397),(1072,129206173802669),(1073,8634058125027915120782),(1074,968361341596418201),(1075,1053962723422486682),(1076,8080642281020750913695),(1077,8966104026902922150090),(1078,1040428282691272873),(1079,3121515),(1080,133056343687246),(1081,102816753819802),(1082,1445688469694595098),(1083,19647258443769736931311642),(1084,1040450275608486038),(1085,247607957051759260403119505414),(1086,102816283836477),(1087,121510196510876),(1088,96218677321870),(1089,69823878775441777262977166),(1090,7416487435123968778406),(1091,11678122033),(1092,14020088508102268911676),(1093,1035946125889749142),(1094,972895730905194646),(1095,1094495120404332698),(1096,13577366650333239574576),(1097,1040449725315760270),(1098,702630265642000443),(1099,8523422699330979070151),(1100,101167352160409),(1101,120410617782426),(1102,120410952949902),(1103,120410617757847),(1104,702614872478982169),(1105,1950091627960090650),(1106,1094477526070509718),(1107,1094477526070542490),(1108,29319845722916825407553568),(1109,1099011914909311159),(1110,1094495120471548054),(1111,15680295474736128606282),(1112,1094498968359362743),(1113,69823878784448976383066262),(1114,111225787599529899735777297),(1115,27808651491856696322809878),(1116,8412701700842472407194),(1117,8634067138824709456076),(1118,11806479192865420607517),(1119,34155733486843123370377230),(1120,13356005721448725102666),(1121,109412682498185),(1122,12986944727638752886807),(1123,8966144560948835467414),(1124,1094478076094898330),(1125,29319698112917294823981078),(1126,29319698112917294823981070),(1127,86446239585456102966550550),(1128,8412701696994047139994),(1129,68916704768358342830153928),(1130,1040449725517127830),(1131,12765709902292852490266),(1132,1562802403186245664),(1133,29319845736440270149648410),(1134,788217356233130129),(1135,103915862720668),(1136,125908511481958),(1137,810742502202245148),(1138,103915862761628),(1139,100617260572822),(1140,1589814654229102662),(1141,29319698112943136233275424),(1142,13577312604388730871887),(1143,1035948325248549047),(1144,1873550777474809888),(1145,117658348314654),(1146,1094498968963571890),(1147,1040432681274695830),(1148,981868288160776225),(1149,309517654397557380915957006361),(1150,123616834470152191827386402),(1151,118210050654367),(1152,8560329705974331457736),(1153,128658297241706),(1154,118208171532312),(1155,963853890657984601),(1156,702640713217220636),(1157,1040455773166624934),(1158,114856586921469712085499964),(1159,118761685926067),(1160,133605831123154),(1161,10551893412126692425745),(1162,8486475169637500305608),(1163,40213893416898180202086447055729336352),(1164,133603012305055),(1165,927841585306673206),(1166,118209849516210),(1167,1562802403186180128),(1168,240188176272891670370858786847),(1169,14161477815),(1170,1094492921045336214),(1171,128108541313191),(1172,1044962121573064870),(1173,118211594469559),(1174,128107534688406),(1175,120410684514446),(1176,133604757135541),(1177,12765561280205473407007),(1178,16376553623),(1179,133604757119154),(1180,7139947978865406967813683114868815),(1181,29319845686895725909377038),(1182,240188175867049786649616834577),(1183,29319698112943135964528654),(1184,1040450275608510671),(1185,1504311682318065678),(1186,4612203982417885093917),(1187,96718234826095206831693841),(1188,7600896314770914394139),(1189,1878069771875614780),(1190,12987070831177165439005),(1191,119861130215514),(1192,4612208486017445355549),(1193,15436791920),(1194,12322934001327489499150),(1195,129207784677578),(1196,129758144315435),(1197,111234162421339913628229664),(1198,118761684787223),(1199,126458199769116),(1200,8412557569709665771688),(1201,1094495670428696791),(1202,11806479192865622130720),(1203,7895909108658951888924),(1204,13577366650333239771216),(1205,123615100178952994213257226),(1206,6899893027719043416128),(1207,118207567044691),(1208,34155991687204313848217632),(1209,12765709898993713274909),(1210,29319845722916825407553565),(1211,12766097217358431739983),(1212,827042477460455760500823244872),(1213,318540520105813777604005475097699303415867),(1214,972895731106177177),(1215,98967590600768),(1216,2744641),(1217,454634191891773956306766173656031850725442),(1218,11806353092076122865689),(1219,14020088509751939129436),(1220,118761684885575),(1221,1040455773099507878),(1222,118761685827735),(1223,14497276102),(1224,1558361475721682970),(1225,100616052662429),(1226,127008761372873),(1227,102816753819818),(1228,133605160050838),(1229,133602945056927),(1230,1094504467595583690),(1231,101716571013289),(1232,1053911039865626720),(1233,1715924790516842528),(1234,37783211944482009621430304),(1235,1445708812874612768),(1236,945866982757711936),(1237,837765749569536142),(1238,842269349196808334),(1239,69823399006950930005614736),(1240,11806699912678475235360),(1241,702614320642777113),(1242,119857237205085),(1243,8966176092743700005070),(1244,29319845686869884500394006),(1245,133603213525146),(1246,532377693099126095157727985807),(1247,101167351980187),(1248,12349530267),(1249,777500098112323837167787278395),(1250,8043428996612623147089),(1251,11584825526706189361181),(1252,120960977158219),(1253,1094477526137757862),(1254,12322906976431257542726),(1255,12322906976431257542670),(1256,1026942225773822109),(1257,118208238706845),(1258,13355969693751284949066),(1259,262473513392650549699564290058),(1260,1094501167718318230),(1261,833262699832221838),(1262,37782916796570231252451357),(1263,6899906538516784529551),(1264,127008023060630),(1265,564566853982301698837080866956),(1266,125358889951436),(1267,7600842272125008134288),(1268,120410080772283),(1269,102816619479190),(1270,8633787863964255625246),(1271,120960977617053),(1272,11806479192865622065184),(1273,12987016787981905813536),(1274,65289410570967669760229521),(1275,13356005721448725102634),(1276,777488611213829415970521333810),(1277,824246153520562329),(1278,927820695659610193),(1279,932346290217803935),(1280,12765628834200420999194),(1281,118210050850999),(1282,1058442681200779430),(1284,124806650757288),(1285,990912328102273181),(1286,68915671624569631903293594),(1287,133605092688055),(1288,102816283967639),(1289,1058470169125691562),(1290,1040432681274720431),(1291,1040418382992457758),(1292,8523364137141049614495),(1293,124806986391724),(1294,981897975645864011),(1295,96218407903275),(1296,86871619936289),(1297,963870386016215063),(1298,6862891406993494630427),(1299,7896044219949998620695),(1300,98967590600800),(1301,1035926881885814886),(1302,837753100084658209),(1303,134156727763095),(1304,1094498966815842487),(1305,133604757151922),(1306,11806208974138932191257),(1307,824246153520562321),(1308,102815008759953),(1309,134156727550135),(1310,1099011913835569335),(1311,14497276083),(1312,37782326473734976247775261),(1313,96218006151313),(1314,37783211944481459865616416),(1315,846779545021571226),(1316,116010759012502),(1317,100949475383920686996774982),(1318,6457085592759994351759),(1319,1058448729051619482),(1320,113260301500449),(1321,1035914782559707169),(1322,11409670193),(1323,16242229312),(1324,16309305499),(1325,15436054583),(1326,794830952076856124832513220634),(1327,8966144560948835704986),(1328,68915671633582329186009230),(1329,133605831139511),(1330,8117553800062038524103),(1331,70729761154601247316869179),(1332,6862837375893064073265),(1333,1414215499172503602),(1334,127005875323022),(1335,104580717454789896468922394),(1337,12765561280206010277919),(1338,1035927980054683681),(1339,8486475169637231820950),(1340,69521204589668203077492895),(1341,19647258425742143007178777),(1342,981871586695659553),(1344,579421832443497161778191368251),(1345,15237492540627860709402),(1346,5756068733877083168796),(1347,4746623626894130250691623829233723),(1348,119858982084698),(1349,14832845001),(1351,15348200029416728420384),(1352,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1044160831705f1 0x16ec21b8513071e 0xfe4218870b12f6 0xd7438486fd094e) (w 0x19d406887050e1a 0x167439e89f28507 0x255c40184bd0b62 0x24541b7837114e6)) (q (w 0x1c1426d86cb0506 0x1c1c38686750e12 0x3cc12f827f0502 0xe242098a8b064a) (w 0x10a2079c3f9074a 0xa06297825f8ab6 0x1b7a141c9ed0d11 0x29f2160c77709b6))) (q (q (w 0x18243fc89f3064a 0xfe43a489b70846 0xc5e07987530e4e 0x7840ef8959089d) (w 0x20744f889650846 0x16cc26d85710a22 0x1d4c3a5841f0b7a 0x29da1bbc70304fe)) (q (w 0xddc53e88f9012e 0xe641b88411066a 0x1d3425383f9122a 0xd7454583170e9e) (w 0x3cc3a987270e92 0x4bc48f893281e7 0xc5c192868c862f 0x26dc1ae878105f6)))) (q (q (q (w 0x1d5c39a83f90eca 0xc5e07987850e22 0x1dec53c84db0dc5 0xdc4490868c86e3) (w 0x1d9448a835d06de 0x1cd43ab83f91516 0xc5c07987850e22 0xc5e0908a8481e7)) (q (w 0x268a1b8c97b1501 0x1bfc31e81b3027e 0x26843b041b38e52 0xe26543874886ef) (w 0x120c0a2803b0be5 0xe3e3b08a670ebe 0x10a61c5804b0e75 0x15c4385824b1309))) (q (q (w 0x191c1ae841b0b7a 0x1241c784290efa 0x60c00184ed1432 0xf6c0d983710712) (w 0xfe41d28447136e 0x3cc20983c5094e 0x294419188f08307 0xe3c00143238cf2)) (q (w 0x29d21c7c70504fe 0x298c245442994c6 0x129c1fc84290716 0xe3c21883db078a) (w 0xf6c0c181b30826 0xe241fc80f3078a 0xf6c1e283f90366 0xc8c37f41b381e6))))) (q (q (q (q (w 0x6cc1b887290e4e 0xf1425383f9074a 0x28ec02441b381e6 0x1d7427684e309b6) (w 0xdc652180028647 0x113a1c4c11b0276 0x6e44ac8261045e 0x20744b284fb02fe)) (q (w 0x16cc21e85710a22 0x107445489a50b7a 0xfe41c4838b84fe 0x28ea1c4c3db078a) (w 0x1b2c1c7c4ed09c6 0xe2438480f309b6 0x60c0d984a70646 0xe7420883350652))) (q (q (w 0x914507432381e6 0x29ec52e86d512ca 0x190c13f80d1024e 0xfe43a487050cfe) (w 0xcd41c5438987b6 0xe2e1fc83c50652 0x1e6c53980810a31 0x200c1c587030cea)) (q (w 0x10742de85b10a6a 0x6cc19183891442 0x129c1fc818307b6 0x3cc1ce8411078a) (w 0x1c9c1ae87528307 0xc8e17d88c08367 0x24ca1c4ca890e9d 0xdd21c5c12f11b2)))) (q (q (q (w 0x167c12580ad071a 0xf0c28486e30102 0xc415e800b0fbe 0xdbc3c288bf0f1a) (w 0x34c06883e50d1a 0x1e0453782fb0182 0x1c8c35484a7074a 0x16f429287570e6a)) (q (w 0x10742d888031072 0xf141ed864d027e 0xe3c37140d387f2 0x34c4db877b09b6) (w 0x60c07987650e22 0x3ce28089f281a7 0x1c1433081210cfd 0x1eb41de41838bc2))) (q (q (w 0x10a64238002871b 0x10de03b8093016d 0x4f609d813d0e09 0xa6a280c4db0da9) (w 0x1fe43dd429b9006 0x16763e7870c8a33 0x122c2388977097d 0x4c432745a38862)) (q (w 0x47608e83170c62 0x258218bca5b0dc5 0xd7c49e42018402 0x9cc10082708bc3) (w 0x17a604f82428403 0xf941a2835b0839 0x14b442085950b62 0x23221adc52f0a62)))))) (q (q (q (q (q (w 0x14043ae45f381b6 0x181e06b88648a03 0x187e2d485d30645 0x2242318c0db0179) (w 0x1fe42ef89f30532 0xa661ae85d50c1a 0x22440118a830bbd 0x17142a488fd033a)) (q (w 0xa6446084750856 0x12241ae8289050e 0x1bdc37782fb0096 0x1bd437886fb0dca) (w 0x67622386930dd2 0x91c0ef80cf0a85 0xa7c150810908e6 0x5f42b885350c1a))) (q (q (w 0x2064504860b0c02 0x20431882770522 0x1cac21282bf077a 0x1cc439a85af0e5e) (w 0x18040cb84fe82fb 0x9dc076881904ea 0x19e40be84bd0c62 0x1cbc2d786cf14a2)) (q (w 0xc9421287350dfe 0x3b61fc84a7033a 0x1d84191886f1111 0x4320bec7650ebe) (w 0x7a40ec803106b6 0x1dac34485e10c52 0x3ce25383a501e6 0xc42638a6109e1)))) (q (q (q (w 0x14d440e810d0982 0x1df44f985bd0b66 0x3cc17d87810d0e 0x4c05f40f3887e) (w 0x3cc3ee8a2104b6 0xa440788a0902fa 0x115c228827701ea 0xef41dd80810c62)) (q (w 0xc9421283f9057e 0x129c0ce838501da 0x82c26140bf87f2 0x6741c280bf09c6) (w 0x272a05fc3f9094e 0x2fc51e817509ca 0xfe4253819d070a 0x3b60b884f2817f))) (q (q (w 0xa44079c1f102d5 0x213c20882b90c62 0xfe40ce80bf0b76 0xc20980d3094e) (w 0x3d61bb8764817f 0x18340ea84250c29 0x18040ee817103e2 0xa4448685cf0fa6)) (q (w 0x12243188277051e 0x1adc3a9835d0ea2 0x1c9c3ab86ed0e92 0x104c06983f9017e) (w 0x4b609685e0817f 0x298c0bec4db0d91 0x23fa0cec4310de6 0x24e2078c63101e2))))) (q (q (q (q (w 0x1a440185010b62 0xf1421884bf0b46 0x11d40cb89ba8573 0x13d406086010c1a) (w 0x122415c84c70a26 0x122c18b82fb0582 0x112c52942b987b6 0x16c44e6849f083e)) (q (w 0x12241ae885d0b2a 0xf9416085a91006 0xdbc280848b05f6 0x3c415c8915062e) (w 0x34c0ce84711516 0x298c1fc8413017e 0x2a22078c0bf0862 0x10c4078874f14c6))) (q (q (w 0x118c14f40bf817e 0xcd4194882c81e3 0xe641ce8914833b 0xd6e09589128573) (w 0x34c0bec17d0de5 0xa069c0bf136e 0x1044069819d833a 0x2a2c05f89b70572)) (q (w 0x34e1c78336817f 0x78c42840bf817e 0x1d821bbc0330573 0x19c21c7c6690272) (w 0xa1ccc6d5025e 0x293408c4411905a 0x7b443b44138226 0x5d447b8243048a)))) (q (q (q (w 0x288c04486708897 0x118e2028a408113 0x11d616184cf02d5 0x122e33282850de5) (w 0x289224fc8070ca1 0x43225ec1090f36 0xc1c40744f38066 0x13fe4f2833089eb)) (q (w 0x188431580850571 0x10d40bb87f7007e 0xc409f824b0f06 0x220c3df864b0612) (w 0xf4c1ed89e50ec6 0x1ad42a982cf0ee2 0x8b435a8331045a 0x1b120bbc70f0aa6))) (q (q (w 0x14d43f1868b0082 0x1e0c31587d50b7a 0x27943b1864b06d2 0x203c3b883c507b6) (w 0x1ad40bb88930062 0x154c1988553045a 0x13e20bbc22d0d6a 0x30c14e43098516)) (q (w 0x91c084810d0a0a 0x8cc43b40c38466 0x25741a3429d846a 0x18ac01983770a87) (w 0x107c205866b0292 0x159c2b788390ff2 0x46c387855307b6 0x1e0c3b1835d0f0e))))))) (q (q (q (q (q (q (w 0x18aa2a4c1770e66 0x22f40f1866b0292 0x46c38785490546 0x30a2a4c7870f06) (w 0x30e124840b0ffe 0x16542d88515000d 0x14c429682890a36 0xcc0f184f30fd6)) (q (w 0x107c0ef8828800f 0x19ac145840b0186 0x924003862b0292 0x1dbc2a48233048e) (w 0x1c3c05186a70e42 0x1d8c1ae87870236 0x1e0bb87330f06 0x19ac315828b0d59))) (q (q (w 0x1c3458143028e 0x1d8c3c1878706ba 0x1c3c0bb87330236 0x28e46e8002800f) (w 0x1be401885230c55 0xa8c4b2834703c6 0x16f42d885711072 0xffc1c187548187)) (q (w 0x96c0b580c3083e 0xd7415e8771048a 0x1c3c2a987830006 0x2e2061c1770e66) (w 0xf0400380c300c6 0x30e2a983db077a 0x30c12c80790171 0x1e6003855307b6)))) (q (q (q (w 0x1faa061c3ff0ea9 0x1e228ac03303c6 0x1e1c3b185530126 0x25f4036811280f3) (w 0x1c2a983db012e 0x18840978762800f 0x8b43878079000e 0xf341e7857e800f)) (q (w 0x27cc2fb831b00f3 0x16c41a28a350842 0x14b40f085950ace 0x21408688510a62) (w 0x1e218dc24b06ba 0x10844f985f7063e 0xd742b385b1146a 0x148c106816a863f))) (q (q (w 0x8dc0aa86f903ee 0x7640b8831f0aaa 0x7740ef81e102da 0x18ac00186b50ee2) (w 0xc4042824b06ee 0x288418d8037006a 0x1d8c3c187870e1e 0x1c8435380070c96)) (q (w 0x18840bb87330ede 0x6dc03c4155845a 0xc743bf882d0df2 0x1dbc2518891090e) (w 0x17ac17a86a70e42 0x14b43fc81090842 0xa8c2b3856f0ae2 0x25942498236863b))))) (q (q (q (q (w 0x16642b88557146a 0xd0418e816d02aa 0xc125835d010a 0x288418d8037006a) (w 0x1d8c3c187870e1e 0x1c8435380070c96 0x18840bb87330ede 0x7dc11b4155845a)) (q (w 0x2594151828702da 0x2142b88557146a 0x10244c1416d8496 0x10844f983cd079e) (w 0x5540b685990b7a 0xd7418d8035006e 0x1e0c3c3870f1442 0x1c843b786210ec6))) (q (q (w 0x137426d822d0d4e 0x1c32581770e66 0x3644e4897882ab 0x14ec33587550b06) (w 0xfe4205840907fe 0x10844f983cd079e 0x136c390876f0b7a 0x554003864b09ba)) (q (w 0x5b60bb873306ba 0x78c06b84b90c55 0x22f415186f90cd6 0x1c325824b12ca) (w 0x8de38781f782aa 0x5b6018816d0ae2 0x1e1a143c09d022d 0x1e1a0b6c76302da)))) (q (q (q (w 0x16642b88031046e 0x514426416d82da 0xec0eb883710d2 0xa8c001862b03ba) (w 0x5542a9829f128e 0x1c325870f0496 0xf1415e898e846f 0x15bc3fc84210aa6)) (q (w 0x8dc2b38839068e 0x1d8c0b681770e66 0x1ccc1ae8762846f 0x6f41fd81148637) (w 0x2a44f982db05f6 0xd1c1a284a3009a 0x20e442e851b0ff2 0x159c2b6856f12e2))) (q (q (w 0xc76125894703c6 0xc2b8803b03ed 0x1e1c1ff89f30b7a 0x1d543b1831d0c56) (w 0x1ccc390870f046e 0x55418d80070c96 0x1d8a0b6c16d02ee 0x192c0b6870f027e)) (q (w 0xa003c783000e 0xa7c122816d884e 0x262c0d1843482ef 0x109a0fbc1e703aa) (w 0x5d40fb853704aa 0x26ba0fbc0070dc2 0x27aa11bc5c102ea 0x7ec48e431b82ea)))))) (q (q (q (q (q (w 0x1be44f88786863b 0xd5c1fe841e863f 0xef4110839a8683 0x176a110c4f1047e) (w 0x1c3708427013e 0x18ac1b3891686ef 0x1b444f2803f0902 0x10cc3b88787147e)) (q (w 0x1d8c387812f0f06 0x8fc0fd85371406 0x9040b784270bb6 0xe6e00386e106ee) (w 0x1c37086d10bb5 0xd5402a862a8927 0x1563b18421082a 0x34442689e30ea9))) (q (q (w 0x16f4288826704c2 0xf6c1eb88c300aa 0x124c1de83c3078a 0x75c3e181970386) (w 0x18437c85370736 0x280c491806b03f6 0x1c3c3b18771025e 0x7b4120816f0f06)) (q (w 0x109c2ed8377047e 0x1b4202ac0070dc2 0xddc02a868b13fe 0x1c37084270bb6) (w 0x176c4df87de80ab 0x1b8412088f703a2 0x1c370809b000e 0x5d4187406180aa)))) (q (q (q (w 0x23dc18e85da83a3 0x99e00386e106ee 0x108423083c50441 0x15bc42e87f9094a) (w 0x280c18f430f8ada 0x79c3158367061e 0x176c3c182670a6e 0xddc12088f702de)) (q (w 0x774030868b025e 0x1b84387876300aa 0xfc0fb4055800e 0x1c370805504a6) (w 0x24b423640618bb6 0x316062810a83ef 0x176c47d882b0185 0x10d43bf87e90912))) (q (q (w 0x1d8c0d081a30df2 0x94c29b82450e1e 0x1b8412b864b04aa 0x15427584ed000e) (w 0x1432061c7870f06 0x27cc315873303ce 0x18aa133c3ff0152 0x1a0c424841500c2)) (q (w 0x192c09f87450bb6 0x1c370805504ae 0x30c3c1870f0ec6 0x1fe413387551056) (w 0x91437c89650ade 0x4fc12a82530a6e 0x1c37082570c96 0x154276870f0ec6))))) (q (q (q (q (w 0x18606187870f06 0x18aa187c0df1419 0x1dfc399818f007e 0x22244f9835506ce) (w 0x19ac145840b083e 0x1fe41338755061e 0x3c42b4856f103a 0x1e0c3c380c300c2)) (q (w 0x95c29b864b027e 0x154122825304aa 0x1b8438787630ee2 0x64424a4007800e) (w 0x1e00386c480ab 0x902030c1850871 0xf0411082ed124e 0x16a061c3db04ae))) (q (q (w 0x220202dc0b70f1e 0x14d408640b7834e 0x616125829e81e3 0x255a133c35d127d) (w 0xffc1f242ed87da 0xc7e1028a10861f 0x219a1bbc86306a5 0x17fa1cdc0e700d2)) (q (w 0x69c0bd43ed8c3e 0x105613b888882f7 0x1b1a236c255047d 0x124e1af841f1076) (w 0xfaa25cc17508bd 0x69c001450d8b4e 0x14de02080028a37 0xa2a4c82f0005)))) (q (q (q (w 0x155623485538fd2 0x155e068850d0fb1 0x1bb22c1c7c30005 0x107a25ec8cf097a) (w 0x49c53d45a387f2 0x16ee0f184a28b4f 0x148214bc405052d 0xebc08445218346)) (q (w 0x171618683f68b83 0x4b22e7c3ff0839 0x1e84085412d85f6 0x17de03b80f88bc3) (w 0x17fe3a084dd0db9 0x117230ac52d0215 0x76c0c980311286 0x225a30fc17110da))) (q (q (w 0xdac1a78351060e 0x18ae1b3841e8c43 0x22d2325c35d0841 0x6ac137465183c6) (w 0x1a06018810a8357 0x15fa341c10d0ce1 0x1082345c3c70792 0x86443d46958796)) (q (w 0x2b40c08005036a 0x1608680af0546 0xd3c1a882eb0201 0x2be090858a815b) (w 0x7e43e48223047d 0x1f0a0c0c16f0eda 0x159c296810b0062 0x48411f8245117a)))))))) (q (q (q (q (q (q (q (w 0x30413480e10d12 0xa44334870d0f0a 0x229c42d41b58302 0x5d40c081c1036a) (w 0x1f2c0ba885a8303 0x21620c0c1a10302 0x5bc0c087c904a6 0x267c0e387c88303)) (q (w 0x27aa0dac22303aa 0x1414f41818302 0x94c12a87c8800b 0x8663ca829e83f3) (w 0x7e40d081b504dd 0x6d60c0823b0472 0x5d403484311161 0xc7c0fcc1a71396))) (q (q (w 0x1d0a0dac1b50302 0x1e0c0c0809f09aa 0x34437b4181836a 0x1cf438241b58ea6) (w 0x1a8e35e80028473 0x27d2353c4d3000d 0x21442841498292 0x10cc41146ad8496)) (q (w 0x69c0f4803f10da 0x36c07b46b5816e 0x1b160ee849c8d6f 0xfd61fa887f07ed) (w 0x1b1e0f187991225 0x191228ac12b0a29 0x1916342875d0252 0x190c33f81270471)))) (q (q (q (w 0x135400342399442 0x1b0e0c086c28da3 0x19fa370c9070ec1 0x27f43b045758aea) (w 0x1a9c3ae44e189c2 0x1c3e1ff812c8df3 0x14b406385c112e5 0x3fc14145c19006)) (q (w 0x15a440e84fb0b82 0xa2c20286d10ace 0x159c2e086750d0a 0x5dc40b40ff89b2) (w 0x5dc3484721874a 0x10f426585ed0a72 0xc6427d81bd072a 0x180407580e90612))) (q (q (w 0x1c8406385c10a4e 0x5fc20284d509ba 0x10f645e828b0542 0x13ec0de839505f9) (w 0x3ac07483090632 0x31c2e085270c02 0x10f435086850ece 0xa2c45e82a102fe)) (q (w 0x31e20284d909aa 0xbd445584630dc9 0x20d44ce842f032e 0x1c2c244870c81d3) (w 0x13e424384c701d2 0x1c32074c40509f6 0x10bc263870b130e 0x23240368a590986))))) (q (q (q (q (w 0x9dc14286e5040e 0x1c242e0860101d2 0x3fc06386cb0cea 0x136436884dd080a) (w 0x1bfc3878704818f 0x3ae21782c281d3 0x5ac07fc1a30005 0x10bc30284bb0e0e)) (q (w 0x136438484dd0d96 0x155415d41bd8da2 0x6f40b080eb099a 0x137436586d1085e) (w 0x3ae26c87090e0e 0x1f2a0b0c4b30e09 0x94c0b5896d0522 0x1c1c0ba89cb04aa))) (q (q (w 0x9540b989ca837b 0x6ac147897e82e7 0xb0e14885f28357 0x81c0de81730356) (w 0x1c2407581610dca 0x137432b86cb0cea 0x3ae06384d90da2 0x1b420b0c1a10005)) (q (w 0x19440d41738586 0x5cc24d80030343 0x596368820702ca 0x1b441d282c312bd) (w 0xa0b2c0c702ca 0x920b9c0c10402 0xf941f384890b1a 0xf1c1d3821b0af2)))) (q (q (q (w 0x10744f9836306ca 0x16b42de860b083e 0x137436b86cd09aa 0x5cc084402587fe) (w 0x1b4436f80250a6a 0xa44338816702be 0x59436a80c70ca6 0x5cc46d41ab89ba)) (q (w 0xffc0d583ab075e 0x59c0af86d10daa 0x13740b286530522 0x213c079415f818e) (w 0x207420a80bc81e7 0x42c46280c10b66 0xffc0128535021a 0x1b7c26e86d10daa))) (q (q (w 0x1b44079842f0dba 0x137436c83a50a16 0x9626e86710006 0x15c415082770c61) (w 0x7740cb89f70bae 0x10940ec81db0dba 0x1b440798171016e 0x142c36f80310db2)) (q (w 0x3ce00184dd074a 0x9407984990c61 0x9636884dd0ca6 0x11d2079ca1b1395) (w 0x22c4222806908da 0x257a0b2c2071156 0x3cc1d280db1522 0x5aa0b9c6d102ca)))))) (q (q (q (q (q (w 0xa0d5c18b10e6 0x6ac11f81bd83f2 0x10fc0b988a701e6 0x57c012820702ca) (w 0x9607580c70da2 0x1bcc26e816d0d91 0x7c23940c789b2 0x1494306810d000a)) (q (w 0x16f42d885710a6a 0x1a4c1ff86eb083a 0x1631b86f10dce 0x1bba00fc81b0005) (w 0x289c1228489000a 0x137436480c704ae 0x1094368842f0dea 0x9426c86f30ce6))) (q (q (w 0x9437b83a501d6 0x1bcc27587e8800b 0x109c26e86c909b2 0x136437984dd0d92) (w 0x5d44c540c78006 0x1406340f38006 0x12cc3ae4005804a 0x9626c868509b2)) (q (w 0x1043f98065022d 0x1cdc012877a818f 0xc9c1a8402589b2 0x12bc260415f86a6) (w 0x2074131816594e6 0x344297855b1082 0x24aa0b9c3ff0fb2 0x90a0fcc2cf070a)))) (q (q (q (w 0x81c49a8a3b0356 0x1b446488a70382 0x80627281ab947a 0x86e18f81c10a3d) (w 0x8020dec1bd063d 0x806103823f087e 0x28c2161c8210005 0x806103823f0402)) (q (w 0x802103c0691161 0x10fc0d584e5037a 0x7120d5c201040e 0x215421841bd8886) (w 0x5520e2c8f50702 0x94444c415589ae 0x81e06a8a368403 0x275a093c1270d59))) (q (q (w 0x104189415382a6 0x30e04c80c285fb 0x192a025c3ff0095 0x38c46343138ff2) (w 0x21e0438640863f 0xd741a8c48913b9 0x1a1426c867a86a7 0x136401286f286c7)) (q (w 0xe561e588ea804b 0x190a1d3ca2d0ddd 0x1f6a1d7c7af1366 0x1b4a140c27f0502) (w 0x3ea1e3c641010a 0x64c43641cd839a 0x148c00141938fe2 0xa6e14d83e68797))))) (q (q (q (q (w 0x19cc346854f0ce9 0x34450044158cfa 0xe1410584c4887b 0x6260c485be8887) (w 0x2592222c66f0ead 0x9fc2d344638466 0x1a240f1861288db 0x105620a84af8cea)) (q (w 0x10da05ac0930169 0xffc39a44378f4e 0x130601887e28977 0x1c2265c46d0e09) (w 0xa2c37d44eb8126 0x1c9a291c84b0caa 0xd743f244bb8976 0x1ca250c4a50942))) (q (q (w 0x24447b407384fe 0x11f40de84848a4b 0x11f60188954837b 0x198438281350c49) (w 0xbb425f4135826e 0x1c341ae86fe826f 0xe8c03584c285db 0x274415d83f506fa)) (q (w 0xfd61868957087e 0xcbc0bc838110d5 0xc344ab842f07ea 0xfd61ed83bc82f3) (w 0x1412242c35d0ded 0x5fc27d83190372 0x13da0dcc2a1053e 0x149e40e85d113aa)))) (q (q (q (w 0x10c44b1830b13c9 0x30413181ed11ea 0xe043b487bd07e6 0x30403388c68a73) (w 0x131c26181ed04c6 0xe0429c83f909f2 0x14e640e855b0ed2 0x98401181b102a5)) (q (w 0x1dc35b455584c6 0x13ec2b082648b5b 0xe140fc87a48ac3 0x115412045bf8412) (w 0x115604c82570782 0x194c30b811f0db9 0x1e5c001411f8dbe 0x17b60d680028b83))) (q (q (w 0x17ce320824b0e05 0x185a337c12b0d8d 0x1b4a095c6cb0256 0x48433445178a2e) (w 0xd842dd467b8d12 0x16ee44780be86c3 0x29620d0c2090341 0xf541de46ad885e)) (q (w 0x1fec0bb43d586f2 0x1f841d346b7883a 0x4e431c43a78546 0x1982363c62f0c86) (w 0xec00146eb8262 0x1c8601f80028e1f 0x2c00e837302ad 0x273c1a1801107ca))))))) (q (q (q (q (q (q (w 0x2e17d88391006 0x116200ec12b0ce1 0x3441f5412b89d2 0x25943c9879a82af) (w 0x96012802689d3 0x1cce03480650b89 0xa7c13b82c30a45 0x109422986d08e7b)) (q (w 0x17e417a87e71182 0x173c20e865f07f2 0x15bc30687f90c96 0x195c336873d0ace) (w 0x259c471813f0cd2 0x95c12982550c5e 0x1d061d28657048a 0x1b423a2c6a70cc9))) (q (q (w 0x147c32e82951262 0x8fc0348a030436 0x1adc4af421b840a 0x8fc48e809112ce) (w 0x86c32b85230cc2 0x19941e286b68cbb 0x8242c286a7147e 0x195c29186610cba)) (q (w 0x6340c1421b8436 0x248c3c8821b0236 0x8cc25e421b9382 0x97c2b4852f12ca) (w 0x198432f84d70cd6 0x9fc12e821b0ca6 0x22b225ec6570cda 0x18bc2da809307b6)))) (q (q (q (w 0x9fc10d86530b4e 0x197625e86570cda 0xe8c27882f30b69 0xfcc44d8417073a) (w 0x194c1c3865d0182 0x552179c4bd0436 0xbcc10d86530206 0x46404e85b485e7)) (q (w 0x1564132839d8182 0x18bc125829f0ace 0x75c0cb87d1028e 0x78c00186110076) (w 0x86c329866903ba 0x193c32b866d04fe 0xe741d444bd85e6 0x86c32981d7032e))) (q (q (w 0x24da1cec6570cda 0x9c33583850406 0xea632984dd09ae 0xe740f381e911c6) (w 0x1f9a1cec21b0076 0x17e449782f508fa 0x18ac32f83f90fae 0xe7430886510152)) (q (w 0x20e433486610006 0x1fe42b6885d0ace 0x195c33689f10ade 0xbce179864f097a) (w 0x46c0c183710269 0x1b1a179c2f306e3 0xe7608d813f104a 0x11f614f8791134d))))) (q (q (q (q (w 0x44c13b896700d2 0xe740708a4711fe 0x11f225ec6610cae 0x11f628f806904ee) (w 0x11f4209c4130005 0x19841ce80e112ce 0x86c329862f0496 0x274209447d8cae)) (q (w 0x5a209c0e108fa 0x18c24d80bb05de 0xf6c1e0897d147e 0x104c2da808f1472) (w 0x195410d865301c2 0x1704333401785e6 0x2174150889104ee 0x19b42de85b70ae2))) (q (q (w 0x18440f186611212 0x259a05dc6570cd2 0x179403480630172 0xfe44da8791078a) (w 0x242405d841f0842 0x2ee0c18661029a 0xfe44da81a902a9 0xbbe10d86530cc2)) (q (w 0x222400186bd0ccd 0x19b4334827104ee 0x104c10581548827 0xbbc20f85b3103a) (w 0x60c10d86530cc2 0xbbe1798655002e 0x104e35e88df0f2d 0x11f610d83a90529)))) (q (q (q (w 0x26b423e80bd02a9 0x2ec10d8653007e 0x19a41ae865b0006 0xbcc32a82ef0cc2) (w 0x249401340bb802e 0x19403684dd02aa 0x194c00b80bb00d6 0x93c32d40178436)) (q (w 0x15bc3fc89f3083e 0x195c33486610e7a 0x19841ce8017048a 0x54425e40bb8cae) (w 0x96c0c58a610076 0x5c122866311c6 0x86e070887282ab 0x2ee00b80bb02aa))) (q (q (w 0x93e00b82530751 0x218440e88890ccd 0x1cf4410856904ee 0x91432b866d0cd2) (w 0x2ee05d8183002e 0x95433584d70ca5 0x2ec14a88e3107e 0xc00b84e5049e)) (q (w 0x2424390834e8177 0x27cc20f865b06aa 0x198414f856f0ff2 0x148c00b82450cd2) (w 0x2ee1b880bb0cae 0x2ec1fc85f91369 0xef42c240bb8cc2 0x1ac032806d0986)))))) (q (q (q (q (q (w 0x93e00b84ed09ca 0xc471803113b5 0xa8c39e810b03ba 0x91432b85710a6a) (w 0xc430a425b802e 0xbbe39e89ad0ace 0x9cc33381970391 0x19a417782950826)) (q (w 0xbd412286570cda 0x21cc12d85d70176 0xc3278017049e 0x39403381188393) (w 0xf43288610849f 0xc44aa865b0fce 0x39424d824f05ea 0x200c42e88d70cbe))) (q (q (w 0x19842b3856d1072 0xbd432b866d0cd2 0x554001403d8176 0x91432b803d0e7a) (w 0x72410d81c9002e 0xe740c1403d802e 0x126a072c6570cc2 0xf40608873040a)) (q (w 0x9a0aac01701ca 0x126c27684dd147e 0x39401e80c110e6 0xf60aa8653002e) (w 0x19ac072c9351331 0x139426e84d7004e 0x556329801709da 0x192c15e898f12cd)))) (q (q (q (w 0xbd427686690f1a 0x159c41c813f0176 0x18bc4c2856f0ff2 0x914330815504ae) (w 0x195c01e8523002e 0x2ee2698664807b 0x9c06983310e89 0x55401e865b0e82)) (q (w 0x5e00b84ed0cc2 0x7d201ec87512c9 0x222427b84ad0726 0x207413186df0912) (w 0x9fc2b385690ab2 0x55435f89f082ab 0xc0c14e810882ab 0xb820aac27f02aa))) (q (q (w 0x9fc18141c989c6 0x8d4119803c83eb 0xf613f81f50f36 0x1a143bc83db12f9) (w 0x9c26d81230266 0x16ca091c22d09ba 0x8d6245821b8a72 0x93e262806713b1)) (q (w 0xad41e983791229 0x61613f818484b7 0xfe420782350835 0x2794185877b0f7a) (w 0x1cb41ae8769078a 0x93c21882c109b6 0x135c003825d0702 0x8d611684dd004e))))) (q (q (q (q (w 0x16ec4f982f511d1 0xc9404980dd0c8a 0xaf41fc82b3082e 0x22b43c48963122a) (w 0xb04396835d046a 0x8b426e80270702 0x136c3ae84d7000e 0x93e3998430846b)) (q (w 0xa761c088ad071a 0x122c091821b1299 0x1dec3de89d10cca 0xf141eb89e5060e) (w 0x1da412e8235053a 0x1c26e80270702 0x48e26d875d09ae 0xd3421881790f71))) (q (q (w 0x48c15a83d304b6 0x1c26e80270702 0x614384412389ae 0x1d720bcc5bd0ae2) (w 0x9c1ed84db14ea 0x1e6a0c2c22d09ba 0x97c0fa856908c6 0x1c3428a5301a2)) (q (w 0x8b4091838909ae 0x136c3bd870904fe 0x135c07280068437 0x1de2072c4dd004e) (w 0xf6c0c2841d02f2 0x1d741ff80e5078a 0x48c1c484dd004e 0x39626d877b045a)))) (q (q (q (w 0x9c3ae83250435 0x135c00384db09ba 0x18ba072c0e509c6 0x17cc12582630196) (w 0x15c4288829f045e 0x140c20e884b0b7a 0x78c316412390be 0x5e64b282a30f0a)) (q (w 0x193432380a70c1d 0x6160bc824b0c92 0x1bfc18f89cd0e05 0x48a10dc7070e16) (w 0xf1408c889d01aa 0x27446a81c907b6 0x1374013838501ca 0x86a091c4d7000e))) (q (q (w 0x16c42b88839030a 0xec27084210b7a 0x72446a82bd0246 0x1c1c2809d0786) (w 0xf6c1e280e509ae 0x220a091c4dd004e 0x4aa0c2c8e10082 0x22ca10dc1c9076a)) (q (w 0xe040718853013a 0x48e0918002846b 0x96e01d8145050d 0x138431280a70e09) (w 0x3d42fd866104b6 0xc0c28a1d0eca 0x1c26d82350e92 0x1d841e980e509ae))))))))) (q (q (q (q (q (q (q (q (w 0x48c26e80270ebe 0x48c217821a8247 0x135c00384dd004e 0x1c192812381ca) (w 0x61626e802709ae 0xfcc17a83f91275 0x168c1f8421b87ee 0x177429682f50b62)) (q (w 0x86e10d80c10216 0x8ae03e82590455 0x1e211ac21d1035 0x210c41842598a12) (w 0x206c03481750bd2 0x5aa143c20904b7 0x1c1c509829d83f6 0xa72170c05504b6))) (q (q (w 0xefa14ec25b0e0e 0x1c12177c45109de 0xef408d83c504ce 0x1bfc4238237057a) (w 0x1bc46a82ef0086 0x79c24b870d00ce 0x212401882e1053a 0x8de02a825b02ea)) (q (w 0x15411b81fb0be1 0x5aa0fdc25b0e0e 0x75410e81a304aa 0xa1c41881fb084e) (w 0x1abc0ba870704b6 0x7ec21a841883f7 0xd9c38242378d5e 0x114c381425b894a)))) (q (q (q (w 0x1c444fb80eb084a 0xd2c4d44287832e 0x1184388884701d6 0xa1c0ea81dd04b6) (w 0x1c040d0870b02ea 0x174403481fb0b7e 0x434298885d0a5e 0x2040488639024a)) (q (w 0x19d411b82091036 0x3ae38686af0082 0x5d4075899b0085 0x3ae30d82370d5e) (w 0x7ac0c4819103a1 0x3ac0ec8849037e 0x21ca075c6af02ea 0x272c4528a6100ca))) (q (q (w 0x7ec0188707035a 0x1abc0ba80eb046e 0x7f41298a1481d7 0x1abc0f381e912fe) (w 0x472092c0eb046e 0x14d4086811b01ee 0x1c4424484730bae 0x286c0e081c30e1a)) (q (w 0xc40cb84270e16 0x7ec0d0899b0cea 0x206c02e80910102 0x8242f4898b084a) (w 0x76401f81d5046e 0x1abc075812502ea 0x47619b800681d7 0x496019854309e5))))) (q (q (q (q (w 0x6261fd83fd103d 0x18cc01d8905022d 0x264c31a84dd0c7e 0x190c363811b0e7e) (w 0x279402c413b8276 0x1a0d0c40f081a 0x97c00341bf91ea 0x185c01986ce8383)) (q (w 0x74626280068387 0x1a0f3c9bb000d 0x4ec31c41eb93b2 0x34413f8262846f) (w 0x97e1c0800684b7 0x1a0fec1fd000d 0x133c00342038406 0xa7625f8006850f))) (q (q (w 0x1a170c4c3000d 0x82c00342ef885e 0xbce25384348417 0x1a181c4b7000d) (w 0xdfc003431f86fa 0xd361c38006866f 0x1a1b8c385000d 0x8240034379899a)) (q (w 0xdf644780068413 0x1a1bfc4a70865 0x246400343819262 0xe1e3c48006870b) (w 0x1a1c9c9c3000d 0x17d4003439d876e 0xed61f180068753 0x1a05ec0bd000d)))) (q (q (q (w 0xafc00343b7907e 0xefe4568006857f 0x1a1f1c8c7000d 0x6a400343fb8c0a) (w 0x8f611e80068353 0x21c2206c4a70bb5 0x129c52b4413894e 0x10662298006882f)) (q (w 0x1a20dca5f000d 0x2fc003442f94b2 0x10ce3188006817f 0x1a1c6c38d000d) (w 0x16400344358f7a 0xc96192800680b3 0x882229c8a7000d 0x129c0614221894e))) (q (q (w 0x11ce51980068187 0x1ad223ac475000d 0x129c37c447d894e 0x6ae0d580068917) (w 0x1a14bc297000d 0x209c00341c5838a 0x7e60fc8006894f 0x1a25bc911000d)) (q (w 0x16fc00344bd8b76 0x110e2218006897f 0x1a09bc137000d 0x1ab400342818502) (w 0x131651780068987 0x1a1eac3d5000d 0x160400340d381a6 0x7260e48006899b)))))) (q (q (q (q (q (w 0x1a267c99b000d 0x167437b40078342 0x139626c80268343 0x904491875d137a) (w 0x140e04d804111ee 0x26c121806b0231 0x1ce425f81ea8a3f 0x54426c84d30a42)) (q (w 0x26c08b811901aa 0x95c129816b0eba 0x5d40b78119137e 0x147e04d875b0a3e) (w 0x136426981eb0e71 0x13b41de45398eba 0x133c03784d50e72 0x26c29c81751036))) (q (q (w 0x147c01d85030082 0xe5e02083968077 0x20e400582db1399 0x107c24485b10a8a) (w 0x1b4c36f86dd0dc6 0x1b3434886d50d9e 0x1fa005c4d309ae 0x2c41d080ef044e)) (q (w 0x2f41b883bd00e2 0x135c04e88ff0416 0x277c024407181c2 0x384038809d0232) (w 0x38c1c188b280e3 0x2c624f856480ff 0x1bca077c38310cd 0xd9416e422789a6)))) (q (q (q (w 0x4ee09f813a85b7 0x1b7436f8a4b0d9d 0x1b7402986ca85bb 0x279437186df033a) (w 0x10742d9881d0db2 0x194c1ed86350266 0x14e36a83c507f2 0x1b4a099c48709ed)) (q (w 0x12ac40189730bca 0x102c4a689a50b62 0x194c1e286e30516 0x19c41ed83af00a6) (w 0xc36586d500e2 0x2224064815280a7 0x2074130826303be 0x132425686df0a22))) (q (q (w 0x26940bf85bd0b66 0x102c21d8541129a 0x9f41e286d70272 0x1b8c02986c90ca6) (w 0x9a029c6cb0daa 0x14e02980c989aa 0x18c07c832d13c9 0x37c36c8a0b009e)) (q (w 0xf5c4e8404f80a6 0x14c36c80c9009e 0x18e1ed80c8809f 0x70c026882d110d) (w 0x203c30b84e10016 0xcb419c8333005a 0xffc02980fd0052 0x173c2de851d0d36))))) (q (q (q (q (w 0xf1437186d913ca 0x18d426a80270252 0xa636a804f0da6 0x203436f82f50429) (w 0x9dc52284fb0956 0x173c2d9881d07fe 0xd74208800a809b 0xca440786df0d9e)) (q (w 0x134014878f066a 0x1b8c1ff869b13ca 0x18d409484d5004e 0x1b6402786d300c6) (w 0x2e33886d5078a 0x442014c1290fe9 0x4843fa404d811e 0x1b2a027c6530d96))) (q (q (w 0x71c14940df8732 0x1b2c359839881fb 0x46c06a804c8223 0x13606f8111009e) (w 0x7602680490039 0x1b52026c1ed05c1 0x7600e86350052 0x492014c4990f2d)) (q (w 0x73a027c52d1072 0x46c4e940df85de 0x48609f86ea8223 0x8dc09088a10e09) (w 0x10bc03383e28243 0x4a636c8125837e 0x1aaa09fc0810211 0x7142f38031035a)))) (q (q (q (w 0xaec183830b0d9e 0xb8415e82eb073e 0x1ac33883c3077e 0x3040d480e300ca) (w 0x7421a83f305ea 0x1320a9c25f0db2 0xa144d28263098e 0xe74371801d0d92)) (q (w 0x40432984bd0182 0x14441fc825f13a2 0x54c36a864b0b7a 0x741e286cf0db2) (w 0x1a0a026c6df07ae 0xfbc1f18081013a 0x1b5420e85bd0a6a 0xfe41e2801d0db2))) (q (q (w 0x19c2080c03102a6 0xdf4060810b01c6 0x1e3c05680310202 0x1b5420e85bd0a6a) (w 0xfe41e2801d0db2 0x93a026c04d02a6 0xefc094825f1282 0x1941df40ad809a)) (q (w 0xf341904101809a 0x180420f841d13e6 0x1e3436f419d8b62 0x1b5c371819d1072) (w 0x54c1fc801d0d9a 0xb5c367846f057a 0x2b41c382ef05a6 0x4a4049863505ea))))))) (q (q (q (q (q (q (w 0xdf403382e1098e 0x97c02683bf0202 0x27cc36f41018daa 0x7427c86090ff2) (w 0x1b5405686cf07f2 0x1b8c4e88653050a 0xe1c0948431059a 0x6760a986d9009a)) (q (w 0xb840f6801b0fe9 0x1b5c364819d098e 0x194c12f86cd0d22 0xb3437186d513a2) (w 0x1341c381290862 0xe6c08081530db2 0x2b402683bf0202 0x2b61228964809b))) (q (q (w 0x1b6426a89e5004d 0xbd424c89e88203 0xaf416e88eb0da6 0x1224195846108b2) (w 0xd7436e82f303e2 0x1b7c32585b11072 0xa2094c01d0d9e 0x4a40d3861f01b6)) (q (w 0xd7432585b11072 0x74367869b0dbe 0x220c34d40298dc6 0xf740a78029007e) (w 0x1b5402986d9078a 0x1aac08082b70566 0x67a005c00b00c6 0x1ae45398011096a)))) (q (q (q (w 0x144440185070a8e 0x1b7c32585bd0b62 0x220c3678037006a 0x7436686910062) (w 0x1a6c06882b70db2 0x19c400586c90192 0xa61e286d50202 0x1b3c30b803f1105)) (q (w 0x233436f835d06ce 0xf14068869b0052 0xadc36a86d9003a 0x1b2433886ab0202) (w 0x246a014c0c90016 0x1b2a031c35509ea 0xcea094c01d13e2 0x155418584ad0266))) (q (q (w 0x2992099c6d70dba 0xbcc293812b05ea 0xb4099846f0912 0x9fc0f081e30c2e) (w 0x1b8c09486cb049a 0x14c20783db0c6a 0x1b7c2d9881d0a22 0x18c21085bd0ae2)) (q (w 0xf1400e81010192 0xa4369869b0daa 0x22e2005c00b0d92 0x1b64005832701ba) (w 0x1b4c08080530566 0xa6024800b8052 0x14e29188950e21 0x28aa031c0710005))))) (q (q (q (q (w 0x5a40b1816709a6 0x10fc26b86d90fd2 0x1bc29941018882 0x4060018101094e) (w 0x4a63cd80d10a19 0x14e02985230dc9 0x4ce312856b083d 0x1bea0a7c4d70039)) (q (w 0x5f2094c7570252 0xd44388415381ca 0x1c14385870d0dca 0x16841d941638cae) (w 0x135c36a41678842 0x67626e802682d3 0x2a644885b90151 0x67e01384dd0091))) (q (q (w 0x1b8a054c3670151 0x1b5436986c9055e 0xaea0d3c671003a 0x4043d341a98202) (w 0x71608082f0837f 0x1f0210ac10111a5 0x4040b542378202 0x93608089e482d7)) (q (w 0x2742127c1010f1d 0x40445942858202 0xa4e0808a0c8517 0x234215bc1011105) (w 0x40420d42bb8202 0x166080805885bb 0x11d202dc10100b5 0x4042f842eb8202)))) (q (q (q (w 0xc86080836a85e3 0x1a193c1010c41 0x40427f40078202 0xcd60808396865b) (w 0x10da03fc10100fd 0x40409243398202 0x4961a688668203 0x55e15482a702ad)) (q (w 0xc3a19dc0710d61 0x26e2187c2a9054e 0x1c620e2c1c50102 0xd9637e8677025e) (w 0xcc416782ef0255 0x1e3446087130e3a 0xc3c2d485950ba6 0xaac15382a50e46))) (q (q (w 0x137438a84d70e3e 0x4021b5c4db0e36 0x1e74126438785de 0x1c4c30e8331007e) (w 0x165c2ef878d0ca2 0x1c7446085d50c1a 0x1c5c39186fd070e 0xaac15382a506d6)) (q (w 0x137438a84d70e3e 0x1c6435884db0e36 0xe5e177841886d7 0x17ba1ccc36b0d9a) (w 0x46c1b2861d0136 0x15c42ef81770ca2 0x9fc46085d70c1a 0x1b3437e82ab054e)))))) (q (q (q (q (q (w 0x1c74391871f06d6 0x1c4c0d586e70732 0x1c6c38c836b0d9a 0x1c8a1cdc71509b2) (w 0x1744155839d9182 0xa9c38c878d0b26 0xc7c25b439f854a 0xe7c1cb871c8743)) (q (w 0x1c5426c871b0736 0xe6e38f836b0d9a 0xe6c1b588ef0d99 0xe7438e439f867a) (w 0x1744155839f0732 0xa9c38c878d0b26 0x7121ccc2a50e3e 0x10720e2c3f906aa))) (q (q (w 0x47429683c50b62 0x7140c780310216 0x3040718677025e 0x1bf43dc85c507f2) (w 0x97c38c836b0d9a 0x12fc1cc87130736 0x1b341cd83990e26 0x4ec1ca418f86d6)) (q (w 0xa9c152871906ba 0x4ee31d871f0dfa 0x7161b581ab0d99 0x6f40b5834b1355) (w 0x8f40ba84b907f6 0xd942ab41bd85de 0x6b426780310cee 0x63c38b82a9054e)))) (q (q (q (w 0xdac36681c50dce 0x6f41b586cd02ea 0x1c6c1b586cd038a 0x1c4c358871509b2) (w 0xdac06986cc837b 0x1e3438c41bd837a 0xa940ab85a90b2a 0x1b9c0c78717054e)) (q (w 0x55e38f81bd038a 0x4ec0a18095021d 0x30432c87df0e2a 0x164c42083eb05be) (w 0xa9c15287190f1a 0x1c5c0e286e70552 0x19dc38f81bd031e 0x2561b586cd02ae))) (q (q (w 0x210438c830f0e45 0x25401883490b26 0xa940c78717037a 0xe0c38b4095854e) (w 0xf141de872307fe 0x18741af849311d6 0x44c018811b028a 0x28415382a50fbe)) (q (w 0x43e06a836b0d9a 0x43c38980410d61 0xdac36680d50fbe 0x43e0a280748083) (w 0x25402084d50e29 0x135404a40418e32 0x1e344c081768277 0xcec373827d0e3e))))) (q (q (q (q (w 0x1c5415382a50e26 0x4e4269871b0276 0x1b3437e80410cb2 0x10604a871906d6) (w 0x1c6c020806f11a9 0x1c54050809509a6 0x1061b586cd0276 0x25209cc81b0d61)) (q (w 0x4e438d414389a6 0x1c5405080410286 0x1061b586cd0276 0x1c6a09cc27d138d) (w 0xfca0a1c09509a6 0x203a0abc30b042a 0x12920c7c331049e 0x17442ef8477143e))) (q (q (w 0x1e341ae85931072 0x1c54167871f0e26 0xaac15382a509aa 0x118425c81750e32) (w 0x25423782f30fd2 0x50c358836b0d9a 0x24a404f800e837b 0x5d4007c90b0662)) (q (w 0x8563c6871e838b 0x135438a81c50e26 0x25415382a50b32 0x1ac41b586cd0e32) (w 0xa9410a41c58286 0xd742524215854e 0xa8c106871f00c2 0x77417882a104f6)))) (q (q (q (w 0x17640ec86e700aa 0xab434b80311092 0x111c37e8677025e 0x7142b881bd0e3a) (w 0x5d410a88390bbe 0x10438c86b10286 0x281202ac36b0d9a 0x954151816b03ba)) (q (w 0x206c47b8245043a 0x4bc02a810d0102 0x1c6437e80410cee 0x1ac41b586cd02ea) (w 0x15c40de871d0286 0x1c52020c1c50a6a 0x25426a8a4911aa 0x1b340a186b102ea))) (q (q (w 0x106020871306d6 0x10409d809f0e29 0xa020c36b0d9a 0x33c085405583a6) (w 0x1044b54095806a 0x4ee0c086f6819f 0x1ea017c14b005d 0x2024084407b86f6)) (q (w 0x52e3d984148287 0x26c06a820713cd 0x716098858a837b 0x7220e9c3710779) (w 0xe420e4c1d306e2 0x104162420d8b32 0x8764318892842b 0x69614881a50f69)))))))) (q (q (q (q (q (q (w 0x93e05b847d0085 0x9f638681a10b4d 0xfd43a142a58d12 0x4e42af850f0c06) (w 0xa94324870d0cf6 0x1a2403680650182 0x7cc06e866901c6 0x4e636f80e70dee)) (q (w 0x18a4186835b0e61 0xc40eb85210396 0x68c2b3852d018a 0x8940c5816b015e) (w 0x1c3411f8243048a 0x106421882e10006 0x1b403580650182 0x19a407386f70d12))) (q (q (w 0x374071870d0cf6 0x2be160877709a6 0x13743a183db077d 0x4e436f827d0c92) (w 0x19406080031036 0x2bc34480e700d6 0x10a2057c0e301ba 0xe8c0d482cb08d2)) (q (w 0xfcc17082ef0622 0x82420c889b07ee 0xa2a062c0af069a 0x13543a18383013e) (w 0x31605786df018a 0x226c177832d0621 0x1d0c1a6810106fa 0x2bc06284dd09ae)))) (q (q (q (w 0xb0442b82dc818b 0x113a057c0af12a6 0x1444150829f02fe 0x31405741398ae2) (w 0x48c1928742815f 0x82c35140c589ba 0x62e26e87428247 0x46c0c241cb8dbe)) (q (w 0x23c03886f70226 0xc92089c1cb0dbe 0xa0e5c4d707b6 0x280c0d041138226) (w 0x1c341e280b312ea 0x2ce05787cd0cd2 0x2cc08e88790185 0x2c43c240b38ec2))) (q (q (w 0x82410283730dee 0x2bc3a988e703da 0x20bc44380b30e86 0x19a40c68147011e) (w 0x44c3b089fb0f9a 0x7b445140b3815e 0x239c2de81a10196 0x11420f81810276)) (q (w 0x19a43e680b309c2 0x46c0a381190ec2 0x1d4c089818d13f6 0x239a022c08f015e) (w 0x116047804500d6 0x1d0a047c0c70005 0x11436f84dd0396 0x2ce26b80c4808b))))) (q (q (q (q (w 0x722061c175099d 0xa5c2b440c7813a 0x1f343f7841c8227 0x47626e86de8233) (w 0x4ee1ff87fd12c9 0x51e001833510ad 0xdc446a80d30581 0x6364a98147828e)) (q (w 0x221c3b086e10155 0x1d4c4c982070236 0x2ae3868045015e 0x19a406581130389) (w 0x1e14122827f0156 0x13541c282090186 0x1d4c02286490e1a 0x6340a38743015e))) (q (q (w 0x1b7c0a3818a8157 0x1b8408c40ab8156 0x26c08e41138ec2 0x2ae055809d0e86) (w 0x135c3a181110189 0x30c0f540c589ba 0x292434741478136 0xc40a3885702ea)) (q (w 0x35439887df037a 0x46c06286df0136 0x2ac0a284e10ec2 0x15c412289b0828f) (w 0x13542de83850186 0x51c3a189530d2a 0x46c0a2876109c2 0x1c3405580450c92)))) (q (q (q (w 0xa055c0c50dbe 0x254c26a80c38186 0x2ac4e981478e86 0xb7a055c0c50dbe) (w 0x1d84089811912de 0x16ac3fc86690ea6 0x1c340d081310f76 0x97402286490136)) (q (w 0x1d4c05586690196 0x1fbc05940c5815e 0x2ac06286df0ec2 0x18c37b4045808a) (w 0x4740a38045808a 0x11b2022c0450e86 0x239a055c6f7036a 0xa048c0910412))) (q (q (w 0x10428440b38f3e 0x32e0208578818b 0x15fa089c041103d 0x10429d41198082) (w 0x4c602084fc823b 0x17320a3c04105f1 0x1040db418b8082 0x6860208448831b)) (q (w 0x6a0dac0410f6d 0x1040f7401b8082 0x4560208114836f 0xf4203cc04100f1) (w 0x10434541bd8082 0xe60208038838b 0x6220e5c04105b5 0x10412c41898082)))))) (q (q (q (q (w 0xadc26086488083 0xcc434483d307b6 0x14d426e874300e2 0x1b7c3c285cf0b7a) (w 0x60416080030302 0x5fc0f241d78006 0x13ec150829f091a 0x2f4096831904ee)) (q (w 0x1d0c03886890e1a 0x1df400880c109ba 0x75c39882c101be 0x207400181810dbe) (w 0x16c42d985711006 0x1e141ff85cf0b7a 0x1d2038c6a50ed6 0xe3c344862901ae))) (q (q (w 0x46c386812f0282 0x21f4173407580e2 0xb843c284c707fe 0x1c3436f890f0496) (w 0x1b0c06d86490e76 0x4b61b8890681af 0x1cec09786070d11 0x5063b0870d071e)) (q (w 0x1d4c0e983c500e1 0x6060a08761015e 0x243c06b82bf0935 0x1c40c0812d00ca) (w 0x50405787530ec2 0x1d82038c1810126 0x1d4c03883c500ea 0x54a038c003015e)))) (q (q (q (w 0x29c30b4075845a 0x1b7436586c90dc6 0x18ac30b40d78dbe 0x142a096c6df0daa) (w 0xfca0a0c69b0202 0x134c3bd415384be 0x2ce19480b28303 0x5fe0bf81b10759)) (q (w 0x8e130802304c5 0x4be372812f0ce5 0x1fa0d8c35d0435 0xb8c030407f813a) (w 0xa84151864b0426 0x23da0ebc5670b62 0x56414641e5846a 0xff403c80410ac6))) (q (q (w 0x44a020c08307fe 0xd1416382f70ae6 0x107c2d88839068e 0xa8c14f81df0082) (w 0x1f640868083014a 0xf342b88535012a 0x1061ae852b079e 0x77c233811511d9)) (q (w 0x6ec0eb408383c2 0x20c15084a50946 0xb1c29680010ace 0xf842b985c90216) (w 0x107c089811d07fe 0xd1c1a289cf0682 0x1042cc85bd0bd6 0x61ae83cf079a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10322992787783692425337673197114261823945334530062),(1,174),(2,5829734127279257632800),(3,8523391177982414659698),(5,977381185301667894),(6,127242025229758921382625287),(7,1040449725315604646),(8,12765628834750780792858),(11,1277980),(13,309515236545769524621889232925),(14,12214255649),(15,127005875388566),(16,827043686533867342118183862342),(17,1414163272303001611),(18,8486484176285388226592),(19,1753174),(20,119309226369078),(23,515044717389392312852649459848),(28,2877845206683120386054),(29,100617059295328),(30,309512515282083773737479692314),(34,1302640),(36,12215115830),(37,571966081251154743316013768764),(38,986406528108871734),(39,1022603762376443580140264611857),(41,12483526717),(42,11476983951),(44,69823546729544850863652978),(45,4482848325663525781442146834940040),(48,31738066224965565326655522),(49,14429937823),(56,118210050277488),(57,37782916774043986778521632),(58,15436562487),(60,15052993577442018426905),(61,7933059316282608001174),(63,127008291610783),(67,8043465012764586795031),(68,963870386419859479),(71,13892845727),(72,12282175602),(74,10551947481160811274251),(81,87421443293329),(83,309519165923712737481087778833),(84,309519165923789312967666040849),(85,539798076791228337436114542617),(86,11806749441829015871520),(87,1794160),(88,37782326473739374294351901),(89,121509928083601),(90,7932928700348474990728),(91,1058448728514699406),(93,126454307119132),(94,103366643630194),(95,995415378846400626),(97,127005875232882),(98,224852409663494),(99,1058472920454783090),(100,1753203),(101,1787984033285242952),(103,15089589791725851959306),(105,14429905010),(107,70729023455985529061294112),(111,1058472918575865970),(114,15435522103),(116,62264291878107022088200209),(117,15503646784),(118,127006881996969),(119,1053962723758031002),(120,1950076232918024206),(121,1040455773099507895),(122,15704367200),(126,103916332548273),(127,15772000427),(128,124259512541298),(130,113808983597131),(135,788217356501598353),(136,118208171581473),(137,1747451636638908488),(140,1837523629186318408),(142,1769969634775760968),(143,579410950266383153657041829919),(144,10470228001),(145,129205166882930),(146,1053962723153625202),(147,2398324453952106733582),(148,539798076754199746246133145622),(149,127008761389254),(150,12987327562194717425696),(151,837756398619541537),(152,213857293385734),(153,12987489691780497276944),(154,10470162465),(155,9003069578142340046962),(156,71946777714161043026866710741162213408),(157,309514329630138468605683499040),(158,10201727009),(159,1288112508703596570),(160,126459005591734),(161,18136064199188913963876374),(163,4317051569790144544820),(164,65289410557456870878118033),(165,65893320069440622446247966),(167,12214755361),(169,990912328974418034),(170,3691708065215589379378009461702673),(171,581898317464849825275187888282),(173,13578424996245335941165),(174,14905419600110310195234),(175,113813212414094),(176,12550774955),(177,8633913981794037268512),(178,517286689366230118061172669833153459150879),(179,240186967199498103152342990870),(180,12214755424),(181,12081004712),(182,15503655095),(185,2535585955985303143781221217329166),(187,11806956639297712128032),(188,11806564761258542170144),(189,8671005645374336917646),(190,126456320933946),(191,34458075464566542386470955),(192,15436054643),(193,10604478497),(194,87415134281760),(195,1445724207648178236),(196,14315123814493904920648),(197,14942272545964605792262),(198,15089702383366206349318),(199,1040453024387555530),(201,1040455770481967273),(206,1753143),(207,14362787999),(208,14942425704640249831496),(210,129205167038621),(211,65893320177534708943863830),(212,14228750536),(213,12550856818),(214,1053944579131490446),(215,1040432130981044275),(216,542281209981927381692559122446),(217,981897974974726225),(218,15053106169082507141192),(219,14351832620417824284678),(220,64475265903537215234865257122017591328),(222,30226429398166602210934808),(223,119311441690777),(224,1032479775902164654429017956383),(225,7600878292668978028559),(226,15052993577442018517068),(228,1058472920454709362),(229,2292159902540046377447467346436130),(230,66497783078335928956305556),(231,129207784399023),(232,124258908258418),(233,118761685434482),(235,560804118161052627195151735391591885717536),(242,1040432131384664214),(243,102815746965618),(245,1035946125620854898),(248,127008761045161),(250,86745039536134485736423450),(251,1049465171444301974),(252,1040449725315604594),(253,129208119910464),(254,100617462112370),(256,12282405017),(257,12148170866),(259,100615985537169),(260,12282388594),(261,12550824050),(262,1069686582993754852333218693134),(266,247614305093061503704348508170),(267,128108608282799),(268,19647258430245742634549270),(269,542281209391555010140188172302),(270,70730683825120790693068942),(272,70125667499463421895819379),(275,126456320385082),(276,1103511113872875695),(277,9002857884217955819673),(283,977397681265098894),(284,10604445729),(286,1058472917770510450),(294,14564384972),(295,581897712522198554209873543283),(301,94905288935630121780789279),(303,120410953375858),(307,34155733468823776454246414),(320,309519467786282299260091490318),(321,1053929182612791326),(322,121510733349021),(323,16443154546),(325,8523382168583801094294),(329,6899906535768945041562),(332,7362824205291480153206371719323709),(333,279803768724232379098615513114),(334,134155586912370),(343,309514329630138465305336471574),(344,87971601817753),(348,279794095989244148338743451662),(349,986399382491603098),(352,15436529776),(353,12617998509),(362,70730646931632093518160014),(368,134154512908402),(373,124256358039666),(374,113256207884352),(375,129208120270962),(376,98967926169768),(377,15705333875),(382,70730646931632093517963423),(383,118761685926071),(384,7343049349592778218679346689310730),(385,134705409843314),(386,118207567044679),(388,14020088509750529499165),(393,15827815375332908326944),(395,15436529788),(396,114859759342597481028821024),(397,1040434330542137494),(398,118209849516213),(399,120410819158130),(400,116562259992721),(401,109412398870107956041179215),(403,8523382166934332252302),(405,34156139369260888915304480),(406,127008023109836),(408,127008090284239),(411,14295916658),(412,7933018773990558343304),(422,14698569842),(424,309519165923789306921090285597),(425,309519165923789306371334471709),(428,13577366650333038239821),(432,13577312604387052888081),(433,126458199785502),(440,14430134386),(442,1522279351986061395),(443,1053962173465280654),(444,16443416690),(447,15436898419),(448,115461003321458),(450,101167351980146),(451,1058472920723677298),(452,126458468417626),(453,240188176272918688670088126495),(454,1017932277471658098),(457,777500097263769101223275757627),(459,1058472920723415154),(464,124259512524914),(467,96720928442581621129281584),(468,120960977182834),(470,34458075464566542386429992),(474,124259512311922),(475,134153036587122),(479,986407080079573106),(483,8043600154838469697559),(485,102815948218510),(490,968391028141899890),(500,57491443542417847953778846112267059206),(502,309519165923793816569373777949),(512,279806791223248854758038175773),(518,15436791923),(521,126457662562382),(523,15435980864),(524,124259512279154),(529,114856586921469712085499963),(531,127005942538415),(532,127558852591799),(533,194621209362531),(534,14430150809),(535,15167873138),(536,15705358563),(537,103366643654770),(538,990912328974811250),(540,31738066224962816010682402),(542,104576031409769848825667615),(545,124259243876466),(546,1053962167894270027),(549,4685689757393953241241532473016346),(550,70730683775565250262589585),(553,842273747041992818),(554,8597223188624259342489),(561,96718677547955176427749399),(562,29319698112943136232964110),(568,126457663111246),(569,115461137514610),(572,127008023109787),(575,10552217703737335218207),(576,8670987641972487217325),(577,309519165923766794971609792538),(578,837722862441324602),(581,15435980896),(583,1040455771018879081),(584,3732416480631746550397719739105311),(586,101167352111273),(587,12349530278),(590,11812520078),(592,111229809408576032768532528),(599,86871082672158),(601,37782510941182860168790047),(603,124259109847154),(605,981897974974750798),(606,8154429267762761384050),(609,129208119681138),(610,134154512687218),(613,37782473903561930608689177),(614,124257364795506),(616,309519165923789313519502458912),(623,1751962934055714870),(624,13825605713),(626,1753191),(627,127008761307337),(628,309512515282083774287235506198),(629,7933045805483725889684),(633,10551893412126692392977),(634,8523382168583667310797),(640,15436529760),(642,14315123789751604543522),(645,15436791990),(648,3547451),(649,309520072839559989372977274906),(650,34155069282443883503075345),(651,8043618185727237677083),(652,874040981626041832441477595162),(653,15772115115),(656,1058442131310518414),(658,1040432681274695833),(660,824254950418817166),(662,3383583),(666,3547423),(667,13892837519),(670,1765473732937826358),(671,1837531326975754294),(676,113810125045910),(677,34155991763780352463994912),(678,34458075451054643992690728),(679,309514329630138468605683433504),(680,104576695564622343550132250),(681,127558852821175),(684,3383611),(685,3416379),(688,37782916774041237999403034),(696,3547457),(698,119857371389982),(699,3219811),(701,3219787),(702,309517351944682983435171766286),(705,12684992654),(707,37783211994004011390222362),(708,66498483964537087903039633),(711,34156139261156903793066016),(712,129207784661199),(714,3481935),(717,8486150854381987700785),(722,2842945),(723,2398346975798534291481),(725,3514715),(726,6936818032816577257612),(727,1053955570891857998),(736,129205234262170),(738,1058466323049865370),(739,14362787964),(743,12987070831177367224352),(750,24181431311140196295327758),(752,19647110820264355939172366),(758,128655344058510),(763,8117288054694580789388),(764,14765744330),(766,100066162270238),(767,128657223237738),(774,3383659),(805,12987016787981637378080),(823,34155069282443883503108113),(832,1288108110657085466),(845,15436529779),(849,129205167079578),(860,819708464737247286),(861,1058459725644292241),(864,102816485294234),(865,12550856816),(866,11141234737),(877,128658296430698),(903,10671497359),(912,13892722831),(914,129204831371294),(921,129207314800791),(923,126458468679770),(931,15436791932),(973,10551947470165694996502),(977,837722313356206107),(980,12986944725439260139551),(981,8486484160886587252763),(984,1035907085978312785),(986,12617998506),(989,1059731987518848873676346228762),(994,124807925784691),(995,12550840477),(1004,10551947470165694996494),(1005,86441775180659589822799886),(1006,10604380193),(1007,968374535870169230),(1010,128656685768782),(1012,1044962122311065775),(1014,3121505),(1018,12214255646),(1020,3514721),(1024,3121473),(1025,3383643),(1026,2892123),(1031,1040449725382910154),(1032,981872139538481230),(1034,14362787904),(1036,14020579451587936239676),(1037,1040432131183337622),(1038,3416445),(1045,120411020517559),(1049,12214599767),(1051,120410952958111),(1052,3383631),(1054,1589814654229069838),(1056,3416411),(1058,1058472916629209118),(1059,1044962120432017583),(1064,19647110820264355939139598),(1067,15435980912),(1070,3481969),(1071,14631010397),(1074,968361341596418201),(1078,1040428282691272873),(1088,96218677321870),(1090,7416487435123968778406),(1092,14020088508102268911676),(1093,1035946125889749142),(1094,972895730905194646),(1101,120410617782426),(1103,120410617757847),(1111,15680295474736128606282),(1115,27808651491856696322809878),(1117,8634067138824709456076),(1120,13356005721448725102666),(1125,29319698112917294823981078),(1126,29319698112917294823981070),(1130,1040449725517127830),(1131,12765709902292852490266),(1138,103915862761628),(1143,1035948325248549047),(1145,117658348314654),(1147,1040432681274695830),(1150,123616834470152191827386402),(1152,8560329705974331457736),(1153,128658297241706),(1165,927841585306673206),(1167,1562802403186180128),(1169,14161477815),(1183,29319698112943135964528654),(1186,4612203982417885093917),(1188,7600896314770914394139),(1189,1878069771875614780),(1191,119861130215514),(1192,4612208486017445355549),(1193,15436791920),(1197,111234162421339913628229664),(1199,126458199769116),(1202,11806479192865622130720),(1204,13577366650333239771216),(1207,118207567044691),(1220,118761684885575),(1222,118761685827735),(1223,14497276102),(1224,1558361475721682970),(1226,127008761372873),(1227,102816753819818),(1244,29319845686869884500394006),(1250,8043428996612623147089),(1254,12322906976431257542726),(1257,118208238706845),(1262,37782916796570231252451357),(1264,127008023060630),(1271,120960977617053),(1272,11806479192865622065184),(1273,12987016787981905813536),(1276,777488611213829415970521333810),(1279,932346290217803935),(1284,124806650757288),(1290,1040432681274720431),(1291,1040418382992457758),(1292,8523364137141049614495),(1299,7896044219949998620695),(1300,98967590600800),(1301,1035926881885814886),(1306,11806208974138932191257),(1316,116010759012502),(1319,1058448729051619482),(1321,1035914782559707169),(1322,11409670193),(1332,6862837375893064073265),(1333,1414215499172503602),(1334,127005875323022),(1351,15348200029416728420384),(1352,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x10620f880507d1 0x1b92041c5210005 0xb8208ac70301a2 0x28a0acc203050e) (w 0x7540014097812e 0x6ee529875c8147 0xbc2097c12f0ddd 0x7660ec81db0322)) (q (w 0x7a400141ef8006 0xa1400a833883d3 0x87c0e64015881e 0xe0c275801501f6) (w 0x60c11c811b00ee 0x20dc0c180dd0fba 0xc841a740158236 0x48404b813481bb))) (q (q (w 0x15d41f240978222 0xbec2c98841087a 0xccc2fb40fb939a 0xf6c11c4111865e) (w 0x25c04982388243 0xdb40368110839b 0x8e408d81cd077a 0x25c09082e90306)) (q (w 0x48604b81208223 0x44409080930781 0x72088c0970472 0x4bc1ea809901ca) (w 0xda40df83310642 0x44404b87dd0472 0x6fc19881bb09a6 0x44411c87dd06d2)))) (q (q (q (w 0x1b42c44111812e 0x1dc21683bd0352 0xb4c05981218126 0x10b41e081490352) (w 0x1f741ed809300ee 0x25c08d82390306 0x11c40d814e8167 0x3dc11180fd00ae)) (q (w 0xef405c806d00de 0x24c05981110236 0x2fc1ed809700ee 0x6a40168329031e) (w 0x56059842d002a 0x482023c3d90291 0x46c023801507b6 0x25c3ee80770126))) (q (q (w 0x88200ac0970306 0x11e04c825708aa 0x5604b80150471 0x3da02bc0b70005) (w 0x16b203ec07d051e 0x5408d802b0522 0xae3ee81830472 0x4c05a819100b5)) (q (w 0x1dc03e80f902d6 0x5408d80db0126 0xac3ee81830472 0x5ac0ff807a80b7) (w 0x1dc0a480130352 0x6fc19c80db0126 0x1f74015805b005a 0x5408d82390306))))) (q (q (q (q (w 0x274a009c01500c6 0x2741de4015828a 0x3b4001402b8706 0x1de13d82a080b7) (w 0xa03dc0df0005 0x12cc002407d942a 0x5c400140978206 0x2ce0f28002813b)) (q (w 0x23da05ac7a30e91 0x95c21340b783b2 0x1b741a986de817f 0x37e36786c90ca6) (w 0x14b429a85b10419 0xd7c279803301db 0x24fa07bc4dd0c2e 0x3dc07ec3ab0762))) (q (q (w 0x3de26e86cf0386 0x2de0ba81e5016d 0x48604081118062 0x4be37785510de9) (w 0x96a0a2c0810895 0x14bc2ad84e9035e 0x34413f81450f36 0x2340e48026828b)) (q (w 0x514001408d8102 0xa0a7c7650293 0x5c60188081016e 0x1cd20c7c1490f01) (w 0x48446641918292 0x27c05b41219196 0x14b423f80b6835f 0xa8c2f085670062)))) (q (q (q (w 0x75c25240b781a2 0x71429f41c386ba 0x9ec13c81c311fa 0xff442e856702ee) (w 0x26e446585310a5a 0x34411684470f36 0x44400141cd86ba 0x44606882fb0bba)) (q (w 0x75e17783710719 0x766001803f0439 0xa0f2c1750359 0x107a0f9c7dd089a) (w 0xaea109c3570812 0x177c0e1415782ae 0x171203bc56700ee 0x5d440d8a4900d6))) (q (q (w 0x2922035c0030e66 0x7d408441c38772 0xc40f28002843b 0x1ba412f821b03cb) (w 0x22e045810c843f 0x141201fc03f064d 0x88e06881b70e96 0x200c40e816504b5)) (q (w 0x9fc2b385690ab2 0x61e0c3829e82cb 0x896290852902d5 0x3142cf42358006) (w 0x65c52a424386ea 0x77c0f0854c832f 0x159c12d89f1041e 0x1e6c297852d0ab6)))))) (q (q (q (q (q (w 0x5fc4f8425989d2 0x159c12d826512ca 0x9fc297852d0ab6 0x25bc2e7417f81a2) (w 0x14b442085b107ce 0x6a2130c3ff0a5e 0x5aa132c1bf111a 0x8fc12081fd02de)) (q (w 0xabc08288b682df 0x9fc337410587fe 0x2d431287650ec2 0x6220fec6ef0e52) (w 0xd401b80410262 0x5aa000c3cf0002 0x52437b40418346 0x5da0d1c35d0f0a))) (q (q (w 0x1cd425d827f02ca 0x6cc0d182418dd2 0x1bbc0a787488347 0x2fc03c8636829f) (w 0x1bc4252835911fa 0x78415142798d26 0xb8c030843904f7 0xa24349844704f2)) (q (w 0x94c020406182ee 0x77437a842703aa 0x118423584a512d2 0xc4133404182ea) (w 0x10442382bd035e 0x207418c800300c2 0x16dc2d9857110ba 0x1bdc1ff841f0b7a)))) (q (q (q (w 0x1e12020c6ed0df6 0x7563a980618292 0xf1400080470c99 0x5143b986a90242) (w 0xc06883a5088e 0x33c01b810c8003 0x112a066c0cd031a 0x190403c80cd027e)) (q (w 0xf143a5869d008e 0x1fe43d482130006 0x5dc2b3856f0a5a 0x754000875704fe) (w 0x90439340018082 0x10400080c88083 0x246a000c14f0346 0x135c364404189ae))) (q (q (w 0x1e626b86e2808f 0x16c41de88031321 0x9c20f80810052 0x12cc1ff82af09ae) (w 0x91c11140cd81a2 0x33426b86d2819f 0x5a4020804700f2 0x121437440018002)) (q (w 0x1841ae81908083 0xa023c1b30082 0x23f4177854b091e 0x207419183190dea) (w 0x16cc21585710c1a 0x107c2bb85bd0b62 0xffc002853d0a7e 0x1a4c37d86e90dee))))) (q (q (q (q (w 0x8b422381030de2 0x1dcc1e7818880f3 0xabc46589b90c9a 0x26606880810132) (w 0x2640e48111031d 0xe94116844709be 0xeac09080028133 0x1aa404c81cd004e)) (q (w 0x3440a487350ee6 0x82030c07900c2 0x47416c82e312d2 0x6dc08440218af6) (w 0xf241d580370226 0x101c010853d041a 0x1fe43d4841f0426 0x15c4296883910ba))) (q (q (w 0x5dc2b3856d0ade 0x1c9c3ab875304fe 0x184376869d0e96 0x111c116814f008e) (w 0x16944b240218002 0x1e6c19f823311ae 0xd743c281f50fb6 0x20044b2404781a2)) (q (w 0x1e6c04682331032 0x1cd413f80d103ea 0x6cc02080470976 0x92413d40479236) (w 0x5740ad81b880c3 0xc640c581310b96 0x22e01b808a80f3 0x1e4097808d1371)))) (q (q (q (w 0x207404a80610116 0x15c429a880310ba 0x16f42d885b70b66 0x1bdc36483ff083e) (w 0x1bc434986fb0dd2 0x72436e4061888e 0x12cc1ff8483004e 0x1b3c36f808104fe)) (q (w 0x34408181a70dc6 0x4ec11982ae80f3 0x4a44c483428133 0xf142ca81d7088a) (w 0x3443cd88cb0a62 0xaf407d40cd8132 0xf6c1de83c106de 0x23404287810c9a))) (q (q (w 0x26408180cd0102 0x26439a80990b8e 0x186023806100f2 0x724033837103a1) (w 0x1fb4211407985de 0x342f14099883e 0xb64172895b006e 0x91c11881bd0446)) (q (w 0x3613f8965146a 0x22c4ad818d0231 0x159c2b6852d10ba 0x33a006c7a9001a) (w 0x15c429a89650116 0x101c10e800d0b7a 0x7840ef80990812 0x1e43a884890b1e))))))) (q (q (q (q (q (q (w 0x9fc3a9874b0d3a 0x74a006c3a50dda 0x3404083c707b6 0x1c9c3ab894f0da6) (w 0x84000804700c2 0x1d9401e86d48003 0x43778749016a 0x94c18e40018042)) (q (w 0x860408518801b 0xaba01ec09f03d5 0x215c1ae89f30042 0x3440c0827f07fe) (w 0x860008413044e 0x401084d30e9d 0x40c01e80248043 0x5ba010c0210002))) (q (q (w 0x14842948a2904a6 0x5fc3ec80030062 0x1d940fe82590102 0x1bbc116876109a6) (w 0x1d243ac80010eba 0x7841d640478042 0x6642ad849104b6 0x13a40a1852f048a)) (q (w 0x18613f822d0f36 0x16ac01b82430879 0x5fc3dd87d9012a 0x120c20180610102) (w 0x1a7c116876504fe 0x1d2439483a50eb2 0x1d7c245876109ca 0x1bbc3ae80b5008e)))) (q (q (q (w 0x1a6a010c0010042 0x2a3a023c0210002 0xc5c13f83ff0382 0xe240be84710582) (w 0x14040108001008e 0x932010c0010042 0xe0c0d840478616 0x6bc00140618dee)) (q (w 0x8437480610062 0xe1c10f40618192 0x22e17780f280f3 0x6b204ac34d0361) (w 0x5d404a80998062 0x10403c808b0dd2 0x8403080030dee 0x1e610b800280c3))) (q (q (w 0x86a045c35d015d 0x211c0d781c30062 0x1e4045800302ea 0x70c22f408b8042) (w 0x22e04580c8812b 0x11e41580470bf1 0xa1427c84ad13f1 0x55c4a4409f87f2)) (q (w 0x5c408440cd8182 0x11a404f80cd0216 0x159c2ac852d0206 0x9fc0bb8569103a) (w 0x8ec27840cd8e6a 0xb344f084c708ba 0xfe404f84f907ae 0x207406680470e6a))))) (q (q (q (q (w 0x5dc2b385690ab2 0x11e081873504fe 0x128420384c90395 0x118440c84f712d2) (w 0x15b43f4881d10ba 0x12240bb80030ad2 0xbcc397873504fe 0x1a64398872b008e)) (q (w 0x184010808b0192 0x2bc0f281b0808f 0x211a045c38704be 0x22c001821705a2) (w 0x27ca045c021008e 0x264057835d107a 0x22ea04cc17507f2 0x211c15e8099069a))) (q (q (w 0x22c00184690566 0x22e0108047072e 0x84421580230601 0x32c0a385c30b1a) (w 0x256c20484070342 0x21743fc881909ee 0x15bc2ac860d103a 0x5dc2b385690ada)) (q (w 0x1cc439a827f0b5e 0xe5c045872f0e56 0xf7c2238061008e 0x95424a40238042) (w 0x8c4778020808f 0x22e011840d00c3 0x26626c803d004d 0x3b4086409f8de6)))) (q (q (q (w 0x1a40b740cb81fa 0x894290838104a6 0x131c060858680d3 0x74414e83f303da) (w 0x8540e28166819b 0xd401b8107031a 0x156c1078262819f 0x8640e2852f11fa)) (q (w 0x1eea076c8cb0212 0x3b404083ab0626 0x1024066836f019e 0x13442c783f9080e) (w 0x1a421887750912 0xcc313874704fe 0x1d9c35080cb0062 0x9c4a984d906ba))) (q (q (w 0x22c011809f00c2 0x1cb2019c0030042 0x8c04580330132 0x109c276882a8047) (w 0x122c06480030042 0xd341c940338046 0x222427b83f9098e 0x159c2b48559103a)) (q (w 0x1d9407a827f02ee 0x1bbc1cb875f0ec2 0x1d74272803d00c3 0x84011803300c2) (w 0x78c02780768047 0x76c23d889e8067 0xef41dd80310f8a 0x1b7c1c182f30362)))))) (q (q (q (q (q (w 0xba027c6cf0052 0x226c00c828506da 0xc4032809307e6 0x40c1c181b1077a) (w 0xc027899503e2 0x1b7c48d80330c2e 0x1b3c36486910052 0x135c01184470042)) (q (w 0xdfc0a040198192 0x6601180210032 0xde402c80651135 0xbe12f83bf098a) (w 0x226c04280c11195 0xf6c12686370067 0x97c020802f078a 0x3042d34041809a))) (q (q (w 0xcc326404f9136 0xbc1e283db049a 0x118c465403384be 0x226c2de80c10ae2) (w 0xbc1e2824d0c96 0x97c057835d0066 0x226c2888a6a8067 0x61c02c860b045e)) (q (w 0x1314263837909ee 0x16613f825f077e 0xf6c126804f0c79 0x1cd413f85af00b2) (w 0x40417780410066 0x8c010825f009a 0x2b427840338032 0xcac2de84610ae2)))) (q (q (q (w 0x33c07683ab0c96 0x10244f7836f0606 0x13442c783f9080e 0xbbc2ff80df0912) (w 0x1b8c13f86910dae 0x9c06586c90dbe 0x16ca020c6cf1236 0x4dc4f984c71296)) (q (w 0x130c1f9404f87f2 0x9fc36f804f069a 0x2402027c6c90dc6 0xcac0da846105ae) (w 0x33c07683ab018a 0x101c20480cd06de 0x1224268858f07f2 0x1a4436b804f0bfe))) (q (q (w 0x1b2436f86e304fe 0x9c0658035006e 0x4e201ac6cf1236 0x163c2de81df032e) (w 0x17fc1e284890c96 0xc401a82ef0082 0x246c36b80270196 0x1b3c36f86e304fe)) (q (w 0xcc01384dd0d92 0xce00c80230042 0x2c201ac04d0a15 0xde4a88405095a) (w 0x1b8c1ff829b0dbd 0xcc4064404186de 0xf1c078404f8052 0x233421080d10b7a))))) (q (q (q (q (w 0x1a6009819c80c3 0x2634132408b803a 0x24e0d482c9037e 0x13d4183832f0869) (w 0x2b618985d4813f 0xa057c4810005 0x1aec00140b19102 0x32e4368002818b)) (q (w 0xa066c9ff0005 0x286400140cf85fa 0x37e11e800281a3 0xa076ca4f0005) (w 0x149400140f183e2 0x3ee0c9800281e7 0xa07ec2290005 0xc6c0014103839e))) (q (q (w 0xee01d8002820f 0xa088c17b0005 0x43c0014113849e 0x2fe05f8002821f) (w 0xa023c0470005 0xfc001411982de 0xe05b8002807f 0x4205bc013004d)) (q (w 0x251401b4011923e 0x24e1ea8092806f 0x41208ec2b10269 0x2192090c2810062) (w 0x64339412981aa 0xeea097c6e50dde 0x38c2a4413188a2 0x4d60a5867e81c7)))) (q (q (q (w 0x12da09bc4d5016d 0x1c8430d4139866e 0x1c0c157810506ce 0x4fe38287110e1a) (w 0x4e417580af0351 0x2be17784e701be 0x1bba06fc07509ae 0x205209cc6e50066)) (q (w 0xbb41578703070e 0x6720a1c7050e22 0x403a84d7070e 0x4e4046822d0286) (w 0x135c2378a1701be 0x31c013400180ea 0x1d426b800109ba 0x47409e400180d2))) (q (q (w 0x49a046c70f0236 0x18dc018872114d2 0xb3c1ed83d3046e 0x1bdc37281390662) (w 0x8b40be84dd004e 0xb3c0af832c818f 0x54a08ec53701bf 0x102c376865501b2)) (q (w 0x12e268804b07f2 0x92c2f58571074d 0x186431b81e306c2 0x12c02980150252) (w 0x31c339811d0dd2 0x122437284d70dde 0x437a86f70df6 0x8b40be84dd004e)))))))) (q (q (q (q (q (q (q (w 0x364087401580d2 0x14e1ed83308097 0x27c31c8085027d 0x232a063c32d00a6) (w 0xf6c0608639010a 0x1c0178153078a 0x4541ff8010800f 0xbb40b180070e06)) (q (w 0x205433a80c70dfe 0x135c1168075030a 0x1c44000870b002a 0x4c40a40078e0a) (w 0x18b2003c22d000e 0x92c04280310572 0x193404f815f03b2 0xcc029832d059e))) (q (q (w 0xe2a008c0010d1a 0x2714407862305ea 0xc4030835506ce 0x27c0af81d9078a) (w 0x14c19682cf0662 0x1c26b80010066 0x8b426e802700ea 0x76409a402f802a)) (q (w 0x419682cf013e 0x1374013807509ae 0x2302030c015030a 0x16417a83c5015a) (w 0x15d40808435084a 0x18433c84d107f2 0x9fc0178a170506 0x1c26b80010022)))) (q (q (q (w 0x9c00a818500ea 0x27c055401189ba 0xcc029832d0c92 0x9c00887850d12) (w 0x135c03a818509ba 0x132a008c007002a 0xcb4321809f016a 0x1d9400a84d700a6)) (q (w 0x226c06084ca805f 0x1641ed824d0c86 0x19fc017802104be 0x20cc013818501ca) (w 0x8b400880f50eca 0x1c000801509ae 0xa141d4400180d2 0x4606a8548800f))) (q (q (w 0x295200ac0010091 0x5ac01889f101fe 0xffc006817302ca 0x1dec342874f04fe) (w 0x9426986f30e12 0x1a6c1bf8591008e 0x8d40a8402f8916 0x33412b804984a6)) (q (w 0x1a6c04d81170022 0x189a017c02f0a6e 0xd3c06e8355014e 0x20ac1e9824d060e) (w 0x15840cb807280a7 0x14c3a787ab07fe 0x1bcc3bd827f0912 0x1ec405340538e12))))) (q (q (q (q (w 0x1a1402987210c4e 0x1bcc384877b0eba 0x1b6c42b840d09a6 0x38a017c69b005e) (w 0xdc00b40538136 0x1bcc3bd874f0022 0x14c20684d30142 0x18d2017c69b005e)) (q (w 0x4b405280c50126 0x15a42d989650b9e 0x4841ff81c10102 0xbc285804d0da6) (w 0x1b8c13f86710daa 0xde00086cb0d92 0x1f640cd80090071 0xffc0aa817f0ac2))) (q (q (w 0x12243698517020a 0xdc21886dd0282 0x1b5c348802f067a 0x9fc33886d50dbe) (w 0x436586c90dc6 0x153c02686d28013 0x185c0f183670a16 0x1b5437180090e42)) (q (w 0x436586c90dbe 0x11cc11f4009805e 0xde1048733069a 0xde01b84310831) (w 0x2401b80d30049 0x9600a8009805e 0x33404780110091 0x4629b809b0122)))) (q (q (q (w 0x14c00880d3019d 0x260178009004a 0x460048001009d 0x1274178825302d9) (w 0x96548804714da 0x2045138a4911a9 0x19cc30c81e310a2 0x2a44007402f8dee)) (q (w 0x21440018086801f 0x5ac07f80a303ba 0x4d401880eb1522 0xbc007802700d6) (w 0x5b4122825704a6 0x3ac01280310e42 0x240088a91008e 0xbcc03c845a8007))) (q (q (w 0x445488003001f 0x9400840038012 0xe00480030a6e 0xe4c17a88af0ab9) (w 0x6c329828507e2 0xe84170842503da 0x1a4415a8379063e 0xd9c06b40118dae)) (q (w 0x6e00086df0c2e 0x25c3698011007d 0x6c39080df004e 0x1b2436586e304fe) (w 0x2bc36e86d50dbe 0x1fd400080090006 0x11cc03e40118002 0x1bb200dc209069a)))))) (q (q (q (q (q (w 0x17b2017c6fb000a 0x240088a91015e 0x159c0bc40378006 0x914040810d0a5a) (w 0x4d4104807d003e 0xbc01b80310e42 0x6c0fc802701d6 0x30c00480110006)) (q (w 0xe00480030022 0x8e439082010469 0x26c08b40098fba 0x46c0048011811a) (w 0x260008003003a 0xdda00dc11b011d 0x4dc20c801f85aa 0x6c21887dd0e42))) (q (q (w 0xc00e80130012 0x94407940098002 0x1f7411c8721046a 0x7cc00dc11b0022) (w 0x17b2017c001003a 0x2a4400d802f011a 0x4001801d0012 0x26009840c8007)) (q (w 0x1b5200dc37102b1 0x436586710032 0x7ec20b40198006 0x1e4214402f8032) (w 0xc441c8347057a 0x1a140bb80250ace 0x1a341ae827f09a6 0x8c33c86890cfe)))) (q (q (q (w 0xbc00c8003025e 0x840198034805f 0x436586710daa 0xc04c40218006) (w 0xbc01081fb0e12 0xc01e83628067 0x840018023108a 0x105a017c033005e)) (q (w 0xd600c803381d6 0x23cc548809505fd 0x1a142a9816d09de 0xd401182f309a6) (w 0x6600c8003005e 0xc01180eb0079 0x3ac38484d9004e 0x6401080030046))) (q (q (w 0xfe41d485748043 0x9fc1a884d10c9e 0x19fc343835d0d1a 0x19cc33a86790d12) (w 0x64001802f0042 0x401986ca8033 0x5600a80188043 0x91409d802b0e9d)) (q (w 0x8e3bd80a10442 0x15c44b282451245 0x8c1e2864b0b7a 0x104c26986f30ef6) (w 0x84001888b03ee 0x5400c80a1008e 0x1cd42a788108047 0x28c13381dd0dd2))))) (q (q (q (q (w 0xf0c07f83c5057a 0xc40b5807f077a 0x2a4401280b31492 0x11c01080030046) (w 0x8e00a80190142 0x138438780250825 0x64001802306ba 0x1da011c0c9002a)) (q (w 0x2ec41c82070b36 0x9620086a1139a 0xc4012830508c9 0x1d3c17d806d0fbe) (w 0x1b6c37980a11116 0x1c3c270841309a6 0x222c477806d0fbe 0x28400180230042))) (q (q (w 0xef2010c0150032 0x3442a9809509de 0x6405080211522 0x32401182f3002a) (w 0x1b52010c019008a 0x6401080010076 0x3ac001803c8043 0x139401080010d96)) (q (w 0x436580eb0e12 0x8406980148047 0x540618018804b 0xe1410484728057) (w 0x1c3c041402f869a 0x78c12286270232 0xbc3a7854f0276 0x1d1c379872d06ba)))) (q (q (q (w 0xc013802309b2 0x640108025002a 0x257c0258626805f 0x12241ae89dd014e) (w 0x240c3a386f30e5a 0x9c011800309b2 0xce0178019004a 0x1cb413f83ff09a1)) (q (w 0x240c3a387370de6 0xc017803309b2 0x26c01280270046 0x5406180150032) (w 0x62001c0210032 0x1d72001c003008a 0x1b54069800309ca 0xe01080010006))) (q (q (w 0xe00180210055 0xc05b84d90375 0xc00e8239017e 0x46c00840158002) (w 0xc00a8001003a 0x40a001c25d0003 0x2008c00106fe 0x400880e70246)) (q (w 0x560ff80008023 0x200cc28f0001 0x82c000401d8a36 0x8e07380008043) (w 0x2012c26d0001 0x384000402b84d2 0xce06d8000805f 0x201ac26f0001))))))) (q (q (q (q (q (q (w 0x9c4000403784e6 0xee13a80008073 0x201ec1610001 0xa44000403f840a) (w 0x1261358000808b 0x2025c1e70001 0xedc000404d8f6a 0x14e4cb8000809f)) (q (w 0x202cc2930001 0x1f1c00040618586 0x1ae1da800080d3 0x2039c3cb0001) (w 0x10cc000407581da 0x1e6229800080ef 0x203ec5c10001 0x1b0c000407f8d46))) (q (q (w 0x15e02b80008107 0x2001c0030009 0x110c00040058356 0x21e07e8000810b) (w 0x2046c1030001 0x41c000408f899a 0x24e36080008123 0x204ac0bd0001)) (q (w 0x1ec000406380c6 0x25e088800080f7 0x204cc1a50001 0x1c4000409b8226) (w 0x1c6058816a8003 0x1a6c008843100d5 0x27e009850a80d7 0x10640b5800d0819)))) (q (q (q (w 0x11c0088431007a 0x8c01d401180d6 0x46035803f0022 0xe241308681012d) (w 0x304392850b062e 0x4400e804b00ca 0x214285403f8d36 0x27c34d803f0862)) (q (w 0x1c8400f403f8a02 0x1ae3908072803f 0x1ac31381e30151 0x1dec384800d1456) (w 0x103426986db0e9e 0x20c1bf808d008e 0x4c00f87dc801b 0xfc1bf808d001a))) (q (q (w 0x94c24b400d8022 0x11c01e805502d6 0x36006848a8027 0xc8c40184b107c9) (w 0x13444f982990b62 0x1dec38482fb07fe 0x134c20986db0e9e 0x23400680110106)) (q (w 0x24245803f06fe 0x142a002c03f000a 0x23a004c00500c6 0x1d40318431081a) (w 0x140178009000a 0x2600e80ee800b 0x1c4430d80e90e05 0x10c02b400d8e16))))) (q (q (q (q (w 0xf0a008c0cb03d2 0x32200fc06500da 0xbcc002812b131e 0xb3c064402f803a) (w 0x322017c005005e 0x1b52004c02f0012 0x1b7437186cf09a2 0x217c26b803f8dbe)) (q (w 0xe413b802f0012 0x3c40b5801500d2 0xf4002801d05e6 0x5625485128013) (w 0x3c40b580690305 0xf4002801d05e6 0x135c00540098012 0x19403680c9077a))) (q (q (w 0xa2c06440098012 0x1401d806700de 0x2a4309400b8012 0x12bc33f86870cfa) (w 0x32200ec6890d1a 0x1fc037806711aa 0xb3c095402f800a 0x32417980050662)) (q (w 0x26c0b5402f805e 0x1140b540398132 0xe417980fb006e 0xbc0058009000a) (w 0x1f141e180c8806f 0x1bc03388e50146 0x24046807f00fa 0xc40394039806e)))) (q (q (q (w 0x194c367811f0afa 0x5ac36e86e30da6 0x3ec01dc4d70bfa 0x1401b803905e6) (w 0x24c017800b0012 0x11e4064400b8012 0x322017c00b000a 0x71c05187c5003e)) (q (w 0x23402680111412 0x24005802f000a 0x3ec019803a8023 0xbc002801105e6) (w 0x46004800b0046 0x9c27880410261 0xa436986cf0daa 0x21c02984d709aa))) (q (q (w 0xfb2014c0c1011a 0x194c3678405002a 0x1b7c36e86e30da6 0xcc01484d70bfa) (w 0x30401780230022 0x2600480050016 0x2e035872100e1 0x1272004c1370011)) (q (w 0x253a008c72103d2 0x1c001c5c70006 0x16c16582cf004e 0x3e2003c0050012) (w 0xb40ca849d00a2 0x1fe4099401583d2 0xa843f2856f0a2a 0x138400686c50b1e)))))) (q (q (q (q (w 0x17400a8043003a 0xde41de81a90102 0xb34170847309c6 0x16c00084bd06e2) (w 0x6002846b013a 0x13744a786b9007d 0x4013883304ee 0xa540038125062a)) (q (w 0x1ec04a802104ee 0x1401e816b0012 0x137407b86d48003 0xfa003c4e1003a) (w 0x4025400d89ba 0x137409640018012 0x224084852d0b62 0x138c00e885f0172))) (q (q (w 0x13c011814d08e6 0x9c032806d00be 0x304167801100ee 0x1ec012809d0092) (w 0x46002805b0012 0xb4400381e91109 0x11cc27183bd004e 0x194036804f0046)) (q (w 0x16c012804900f6 0x240088005013a 0x1e000803d02d6 0x8401a80330529) (w 0x5602280768023 0x20742e383091029 0x74263810b0a5e 0x1b401182e110be)))) (q (q (q (w 0x1ec01585830062 0x2400a80170182 0x44030800508f2 0x1c00080090016) (w 0xa5401080348017 0x10bc22b801e8023 0x18200ac0050146 0x340134017838e)) (q (w 0x13400a885f04ee 0xcc00880170046 0x1c000800500f6 0x604580090016) (w 0x6c1a68003004d 0xe004800102b2 0x60c11c80190455 0x410182870006))) (q (q (w 0x16447240018012 0x28c007807f00fa 0x7bc0098079008e 0x14548849704a6) (w 0x19404840038002 0x600280010006 0xe00080630191 0x1e0008063033d)) (w 0x400380030185 0xa 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h73 h95 h97 h124 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1268,Z2333,Z3873⟩,⟨Z512,Z1507,(R Z2749 u119 119),Z3973⟩,⟨Z723,Z1874,Z3319,(R Z4068 u96 96)⟩,⟨(R u18 Z982 18),Z2102,Z3642,(R Z4161 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨Z557,(R (R Z1630 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4005⟩,⟨Z780,(R u34 Z1917 34),Z3420,Z4097⟩,⟨Z1051,(R u98 Z2158 98),Z3716,Z1051⟩⟩,⟨⟨Z346,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z618,Z1752,(R (R Z2960 u123 123) u125 125),(R Z4029 u23 23)⟩,⟨Z797,Z1971,Z3496,Z4119⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3767,(R u82 Z1107 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1469 u31 31) u61 61),Z2647,(R Z3952 u112 112)⟩,⟨(R u73 Z656 73),(R u34 Z1811 34),(R u128 (R u124 Z3108 124) 128),Z4047⟩,⟨(R u82 Z907 82),Z2021,Z3596,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1200,Z2285,Z3827,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u73 Z1277 73),Z2343,Z3878⟩,⟨Z522,Z1515,Z2755,(R Z3977 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),Z1881,Z3327,(R Z4073 u96 96)⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3661,(R u82 Z997 82)⟩⟩,⟨⟨Z247,(R u82 Z1332 82),Z2511,(R Z3914 u120 120)⟩,⟨Z586,(R u34 (R u1 Z1668 1) 34),(R u59 Z2914 59),(R Z4015 u126 126)⟩,⟨Z784,(R u98 Z1936 98),Z3456,(R Z4105 u112 112)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u59 Z2178 59),Z3738,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z353,Z1399,(R u59 Z2596 59),(R Z3936 u120 120)⟩,⟨Z626,Z1777,Z2972,Z4034⟩,⟨Z814,(R (R Z1984 u47 47) u55 55),Z3525,(R Z4124 u112 112)⟩,⟨(R u82 Z1114 82),Z2228,Z3794,(R u82 Z1114 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1479,(R u124 Z2681 124),(R Z3957 u120 120)⟩,⟨Z694,(R u98 Z1826 98),(R u128 (R u124 Z3114 124) 128),Z4053⟩,⟨(R u82 Z914 82),Z2041,Z3615,Z4142⟩,⟨Z1214,(R (R Z2300 u47 47) u61 61),Z3831,Z1214⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u18 Z1297 18),(R (R Z2376 u112 112) u126 126),Z3896⟩,⟨(R u73 Z541 73),Z1534,Z2768,Z3983⟩,⟨(R Z772 u111 111),(R (R Z1901 u69 69) u97 97),Z3339,(R (R Z4078 u96 96) u126 126)⟩,⟨(R u82 Z1007 82),(R u34 Z2132 34),Z3680,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R u59 Z1350 59),(R (R Z2537 u81 81) u97 97),Z3919⟩,⟨Z604,(R u34 (R Z1729 u2 2) 34),(R u59 Z2926 59),(R Z4020 u23 23)⟩,⟨Z789,(R u98 Z1943 98),Z3464,(R Z4110 u120 120)⟩,⟨(R u18 Z1077 18),(R u59 Z2190 59),Z3758,(R u18 Z1077 18)⟩⟩,⟨⟨Z384,Z1423,Z2623,(R Z3943 u23 23)⟩,⟨Z634,(R (R Z1794 u67 67) u97 97),(R Z3016 u126 126),Z4039⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2009 u111 111) u119 119),Z3560,Z4128⟩,⟨Z1161,(R Z2247 u60 60),Z3803,Z1161⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3964⟩,⟨Z713,(R u98 Z1836 98),(R u124 (R Z3121 u123 123) 124),Z4057⟩,⟨Z950,Z2070,Z3619,Z4148⟩,⟨Z1242,(R (R Z2323 u111 111) u125 125),Z3849,Z1242⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1305 18),Z2450,Z3902⟩,⟨Z548,Z1620,(R (R Z2805 u120 120) u126 126),Z3993⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1906 34),Z3385,(R Z4085 u112 112)⟩,⟨Z1032,(R u98 Z2148 98),Z3688,Z1032⟩⟩,⟨⟨(R Z323 u23 23),Z1370,(R u34 (R u18 Z2557 18) 34),(R Z3925 u96 96)⟩,⟨Z614,(R u98 Z1740 98),Z2947,(R (R Z4025 u23 23) u112 112)⟩,⟨Z793,(R u98 Z1950 98),Z3489,(R Z4115 u112 112)⟩,⟨(R u18 Z1089 18),Z2211,Z3762,(R u18 Z1089 18)⟩⟩,⟨⟨Z404,(R u124 Z1436 124),(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨Z648,(R u34 Z1801 34),(R u63 (R u59 Z3035 59) 63),Z4043⟩,⟨(R u18 Z887 18),Z2014,Z3589,(R Z4133 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2258,Z3813,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z488 73),Z1501,Z2733,Z3969⟩,⟨Z719,Z1855,(R (R Z3200 u61 61) u64 64),Z4062⟩,⟨(R (R Z966 u67 67) u81 81),Z2093,Z3635,Z4155⟩,⟨Z1262,Z2329,Z3857,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u73 Z1271 73),Z2335,Z3874⟩,⟨Z517,Z1509,(R (R Z2750 u119 119) u125 125),Z3974⟩,⟨Z724,Z1875,Z3321,(R Z4069 u96 96)⟩,⟨(R u18 Z983 18),(R u73 Z2103 73),Z3644,(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R Z2461 u64 64),Z3908⟩,⟨Z565,(R (R Z1631 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z4007⟩,⟨Z781,(R u34 Z1918 34),Z3434,(R Z4101 u126 126)⟩,⟨Z1053,(R u98 Z2160 98),Z3726,Z1053⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z3931 u112 112)⟩,⟨Z620,Z1753,(R (R Z2961 u123 123) u125 125),(R (R Z4030 u23 23) u120 120)⟩,⟨Z804,(R (R Z1979 u47 47) u55 55),Z3517,(R Z4120 u120 120)⟩,⟨(R u82 Z1108 82),(R (R Z2222 u111 111) u123 123),Z3773,(R u82 Z1108 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1470 u31 31) u61 61),Z2653,Z3954⟩,⟨(R u73 Z657 73),(R u34 Z1813 34),(R u128 (R u124 Z3109 124) 128),(R Z4049 u126 126)⟩,⟨(R u82 Z909 82),Z2025,Z3604,(R Z4138 u112 112)⟩,⟨Z1202,Z2294,Z3828,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u73 Z1280 73),Z2345,Z3879⟩,⟨Z529,Z1516,Z2761,Z3978⟩,⟨(R (R Z748 u31 31) u47 47),Z1886,Z3328,(R Z4074 u96 96)⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3663,(R u82 Z998 82)⟩⟩,⟨⟨Z287,Z1337,Z2512,Z3915⟩,⟨Z587,(R u34 (R u1 Z1669 1) 34),(R u59 Z2915 59),(R Z4017 u23 23)⟩,⟨Z785,(R u98 Z1937 98),Z3458,Z4106⟩,⟨(R (R Z1072 u69 69) u81 81),(R u59 Z2180 59),Z3739,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z361,Z1400,(R u59 Z2602 59),Z3937⟩,⟨Z628,Z1778,(R Z2989 u60 60),(R Z4035 u96 96)⟩,⟨(R (R Z826 u96 96) u112 112),Z1997,Z3546,Z4125⟩,⟨(R u82 Z1115 82),Z2230,Z3799,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1481,(R u124 Z2682 124),Z3958⟩,⟨Z695,(R u98 Z1827 98),(R u128 (R u124 Z3115 124) 128),Z4054⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2044,Z3616,(R Z4145 u120 120)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2302 u47 47) u61 61),Z3832,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1299 18),(R (R Z2378 u112 112) u126 126),Z3897⟩,⟨(R u73 Z542 73),(R (R Z1548 u96 96) u126 126),Z2776,Z3985⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1903 u69 69) u97 97),Z3341,Z4079⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3682,(R u82 Z1009 82)⟩⟩,⟨⟨Z309,(R u59 Z1351 59),(R (R Z2538 u81 81) u97 97),(R Z3922 u23 23)⟩,⟨Z610,(R u98 Z1735 98),(R u59 Z2927 59),(R Z4022 u23 23)⟩,⟨Z790,(R u98 Z1944 98),Z3465,Z4111⟩,⟨(R u18 Z1081 18),(R Z2192 u47 47),Z3759,(R u18 Z1081 18)⟩⟩,⟨⟨Z401,(R u124 Z1424 124),Z2624,Z3944⟩,⟨Z638,(R (R Z1795 u67 67) u97 97),(R u63 (R u59 Z3029 59) 63),Z4040⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z3561,(R Z4129 u120 120)⟩,⟨Z1167,(R u124 Z2252 124),Z3806,Z1167⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3965⟩,⟨Z715,(R u98 Z1839 98),Z3197,Z4059⟩,⟨Z952,Z2076,Z3620,(R Z4151 u126 126)⟩,⟨Z1248,(R (R Z2325 u111 111) u125 125),Z3850,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),(R Z3903 u96 96)⟩,⟨(R u73 Z550 73),Z1623,Z2875,Z3995⟩,⟨Z777,(R u34 Z1910 34),Z3395,Z4091⟩,⟨Z1043,(R u98 Z2151 98),Z3697,Z1043⟩⟩,⟨⟨Z334,Z1375,(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨Z615,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2948,(R Z4026 u23 23)⟩,⟨Z794,Z1955,Z3491,Z4116⟩,⟨(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3763,(R u18 Z1094 18)⟩⟩,⟨⟨Z405,(R u124 Z1440 124),(R (R Z2642 u119 119) u123 123),Z3949⟩,⟨(R u73 Z650 73),(R u34 Z1802 34),(R u63 (R u59 Z3036 59) 63),Z4044⟩,⟨(R u18 Z890 18),Z2016,Z3591,(R Z4134 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u124 Z2259 124),Z3816,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z489 73),Z1502,Z2745,Z3970⟩,⟨Z720,Z1866,(R (R Z3201 u61 61) u64 64),(R Z4064 u126 126)⟩,⟨(R (R Z967 u67 67) u81 81),(R u73 Z2094 73),Z3637,(R Z4157 u126 126)⟩,⟨(R u73 Z1264 73),Z2330,Z3861,(R u73 Z1264 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u73 Z1273 73),Z2339,Z3875⟩,⟨Z518,Z1510,(R (R Z2752 u119 119) u125 125),Z3975⟩,⟨Z726,Z1877,Z3323,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u18 Z985 18),(R u73 Z2106 73),Z3651,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),Z2488,(R Z3909 u112 112)⟩,⟨Z575,(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),(R Z4009 u120 120)⟩,⟨Z782,(R u34 Z1922 34),Z3439,Z4103⟩,⟨Z1058,Z2170,Z3733,Z1058⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1394,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z621,Z1764,(R (R Z2964 u123 123) u125 125),(R Z4031 u23 23)⟩,⟨Z805,(R (R Z1982 u47 47) u55 55),Z3521,Z4121⟩,⟨(R u82 Z1109 82),Z2223,Z3774,(R u82 Z1109 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1471 u31 31) u61 61),Z2666,Z3955⟩,⟨Z660,(R u34 Z1814 34),(R u128 (R u124 Z3110 124) 128),(R Z4050 u96 96)⟩,⟨(R u82 Z910 82),Z2028,Z3613,(R (R Z4140 u112 112) u126 126)⟩,⟨(R Z1205 u23 23),(R (R Z2297 u47 47) u61 61),Z3829,(R Z1205 u23 23)⟩⟩⟩,⟨⟨⟨Z113,Z1288,Z2362,Z3881⟩,⟨Z531,Z1525,Z2762,(R Z3980 u126 126)⟩,⟨(R (R Z749 u31 31) u47 47),Z1892,Z3335,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z999 82),(R u34 Z2126 34),Z3665,(R u82 Z999 82)⟩⟩,⟨⟨Z288,Z1341,Z2513,(R Z3917 u126 126)⟩,⟨Z588,(R u34 Z1714 34),(R u59 Z2916 59),(R Z4018 u23 23)⟩,⟨Z786,(R u98 Z1938 98),Z3460,Z4108⟩,⟨(R (R Z1074 u69 69) u81 81),(R u59 Z2184 59),Z3741,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z377,Z1406,(R u59 Z2608 59),(R Z3939 u126 126)⟩,⟨Z632,Z1780,(R u124 Z2994 124),Z4036⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2005 u111 111) u119 119),Z3553,Z4126⟩,⟨(R u82 Z1119 82),Z2236,Z3800,(R u82 Z1119 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1490,(R Z2696 u120 120),(R Z3960 u126 126)⟩,⟨Z707,(R u98 Z1828 98),(R u128 (R u124 Z3116 124) 128),Z4055⟩,⟨Z917,(R (R Z2058 u112 112) u120 120),Z3617,(R Z4146 u120 120)⟩,⟨Z1235,Z2307,Z3847,Z1235⟩⟩⟩,⟨⟨⟨Z185,(R u18 Z1302 18),(R (R Z2379 u112 112) u126 126),(R Z3900 u23 23)⟩,⟨Z544,(R (R Z1552 u96 96) u126 126),Z2778,(R Z3987 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1904 u69 69) u97 97),Z3343,Z4081⟩,⟨Z1021,(R u34 Z2137 34),Z3684,Z1021⟩⟩,⟨⟨Z315,(R u59 Z1357 59),(R (R Z2539 u81 81) u97 97),Z3923⟩,⟨Z612,(R u98 Z1736 98),(R u59 Z2928 59),(R Z4023 u23 23)⟩,⟨Z791,(R u98 Z1948 98),Z3467,(R Z4113 u126 126)⟩,⟨(R u18 Z1087 18),Z2198,Z3760,(R u18 Z1087 18)⟩⟩,⟨⟨Z402,(R u124 Z1429 124),Z2630,Z3945⟩,⟨(R u73 Z645 73),(R (R Z1796 u67 67) u97 97),(R u63 (R u59 Z3030 59) 63),(R Z4041 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3572,Z4130⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3808,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z3966 u96 96)⟩,⟨Z716,Z1852,(R (R Z3198 u61 61) u64 64),Z4060⟩,⟨Z961,(R Z2088 u9 9),Z3632,Z4153⟩,⟨(R Z1259 u9 9),(R (R Z2326 u111 111) u125 125),Z3852,(R Z1259 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3904⟩,⟨(R u73 Z551 73),(R (R Z1628 u31 31) u64 64),Z2878,Z3997⟩,⟨Z778,(R u34 Z1911 34),Z3399,Z4093⟩,⟨(R Z1044 u23 23),(R u98 Z2154 98),Z3703,(R Z1044 u23 23)⟩⟩,⟨⟨Z335,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z616,Z1746,Z2958,(R Z4027 u23 23)⟩,⟨Z795,Z1958,Z3493,Z4117⟩,⟨(R u18 Z1095 18),(R (R Z2219 u111 111) u123 123),Z3764,(R u18 Z1095 18)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1447,(R (R Z2645 u119 119) u123 123),Z3950⟩,⟨(R u73 Z651 73),(R u34 Z1803 34),(R u63 (R u59 Z3037 59) 63),Z4045⟩,⟨(R u18 (R Z900 u2 2) 18),Z2019,Z3594,(R Z4135 u112 112)⟩,⟨Z1182,(R Z2271 u112 112),Z3823,Z1182⟩⟩,⟨⟨Z497,Z1503,(R (R Z2747 u119 119) u125 125),Z3971⟩,⟨Z721,Z1867,Z3317,(R Z4065 u96 96)⟩,⟨Z970,Z2096,Z3639,(R Z4158 u120 120)⟩,⟨Z1265,Z2331,Z3866,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1274,Z2341,Z3877⟩,⟨Z519,Z1513,Z2753,Z3976⟩,⟨Z735,Z1880,Z3325,(R Z4072 u96 96)⟩,⟨(R u18 Z986 18),(R u73 Z2109 73),Z3654,(R Z4166 u126 126)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1331 82),Z2499,Z3912⟩,⟨Z581,(R u34 (R u1 Z1666 1) 34),Z2912,Z4011⟩,⟨Z783,(R u98 Z1932 98),Z3451,Z4104⟩,⟨Z1064,(R u59 Z2173 59),Z3735,Z1064⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1395,Z2594,Z3935⟩,⟨Z622,Z1770,Z2965,(R (R Z4033 u23 23) u126 126)⟩,⟨Z808,(R (R Z1983 u47 47) u55 55),Z3524,(R Z4123 u126 126)⟩,⟨(R u82 Z1113 82),Z2224,Z3784,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1473 u31 31) u61 61),(R Z2671 u60 60),Z3956⟩,⟨(R u73 Z663 73),Z1824,(R u124 Z3113 124),Z4051⟩,⟨(R u82 Z912 82),Z2031,Z3614,Z4141⟩,⟨Z1211,(R (R Z2299 u47 47) u61 61),Z3830,Z1211⟩⟩⟩,⟨⟨⟨Z150,(R u18 Z1290 18),Z2364,Z3895⟩,⟨(R u73 Z539 73),Z1532,Z2767,(R Z3981 u23 23)⟩,⟨(R Z771 u95 95),(R (R Z1900 u69 69) u97 97),Z3337,(R Z4076 u96 96)⟩,⟨(R u82 Z1000 82),(R u34 Z2131 34),Z3668,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u59 Z1345 59),Z2525,Z3918⟩,⟨Z590,(R u34 Z1720 34),Z2922,(R (R Z4019 u23 23) u96 96)⟩,⟨Z787,(R u98 Z1942 98),Z3462,Z4109⟩,⟨Z1076,(R u59 Z2186 59),Z3756,Z1076⟩⟩,⟨⟨Z378,Z1411,(R Z2617 u55 55),Z3940⟩,⟨Z633,Z1789,(R u124 Z2995 124),Z4038⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z2008 u111 111) u119 119),Z3559,Z4127⟩,⟨(R u82 Z1120 82),Z2241,Z3801,(R u82 Z1120 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1495 u95 95) u125 125),Z2700,(R Z3963 u23 23)⟩,⟨Z709,(R u98 Z1829 98),(R u124 Z3117 124),(R Z4056 u112 112)⟩,⟨Z948,Z2064,Z3618,Z4147⟩,⟨Z1236,Z2311,Z3848,Z1236⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1303 18),(R (R Z2381 u112 112) u126 126),Z3901⟩,⟨Z545,Z1617,Z2789,Z3989⟩,⟨(R (R Z775 u95 95) u111 111),Z1905,Z3352,Z4083⟩,⟨Z1023,(R u98 Z2145 98),Z3686,Z1023⟩⟩,⟨⟨Z318,(R Z1362 u31 31),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z613,(R u98 Z1739 98),Z2946,(R Z4024 u23 23)⟩,⟨Z792,(R u98 Z1949 98),Z3488,Z4114⟩,⟨(R u18 Z1088 18),Z2200,Z3761,(R u18 Z1088 18)⟩⟩,⟨⟨Z403,(R u124 Z1430 124),Z2636,(R Z3946 u96 96)⟩,⟨Z647,Z1799,(R u63 (R u59 Z3031 59) 63),Z4042⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,Z3579,(R Z4132 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u124 Z2257 124),Z3809,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z486 73),Z1500,(R (R Z2726 u55 55) u61 61),Z3967⟩,⟨Z718,Z1854,(R (R Z3199 u61 61) u64 64),(R Z4061 u120 120)⟩,⟨(R (R Z964 u67 67) u81 81),Z2091,Z3633,(R Z4154 u120 120)⟩,⟨(R Z1260 u9 9),(R (R Z2328 u111 111) u125 125),Z3854,(R Z1260 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R (R Z2459 u47 47) u64 64),Z3906⟩,⟨(R u73 Z554 73),(R (R Z1629 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z3999 u112 112)⟩,⟨Z779,(R u34 Z1916 34),Z3417,(R Z4095 u120 120)⟩,⟨(R Z1046 u23 23),(R u98 Z2157 98),Z3706,(R Z1046 u23 23)⟩⟩,⟨⟨Z336,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z617,Z1751,(R (R Z2959 u123 123) u125 125),(R Z4028 u23 23)⟩,⟨Z796,Z1962,Z3495,Z4118⟩,⟨(R u82 Z1103 82),(R Z2220 u123 123),Z3765,(R u82 Z1103 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1455,(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨Z654,(R u34 Z1810 34),(R (R u59 Z3042 59) u60 60),(R Z4046 u120 120)⟩,⟨(R u82 Z906 82),Z2020,Z3595,(R Z4136 u112 112)⟩,⟨Z1197,Z2276,Z3826,Z1197⟩⟩,⟨⟨(R Z511 u66 66),Z1504,(R (R Z2748 u119 119) u125 125),(R Z3972 u112 112)⟩,⟨Z722,Z1868,Z3318,(R Z4067 u96 96)⟩,⟨(R u18 Z981 18),(R u73 Z2100 73),Z3641,Z4159⟩,⟨(R u73 Z1267 73),Z2332,Z3868,(R u73 Z1267 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
