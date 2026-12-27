import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2573984 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123159932829786) (lf 141838208024582) (lf 141838208024582)) (lf 123708011454621) (lf 44535523139655) (lf 133605898215603)) (node (lf 43433863667727) (lf 12684992653) (lf 1761367) (lf 3285391)) (node (lf 87421443301523) (lf 136902151184553) (lf 68725987057741) (lf 3440993)) (node (lf 121506840682651) (lf 14228750536) (lf 136905372803241) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 133056611369066) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 123709085573325) (lf 1135043461982863540)) (node (lf 7600842271574581174406) (lf 62125695688721) (lf 1777753) (lf 3440927)) (node (lf 84628054252200188107210760) (lf 103366643761306) (lf 139103322218653) (lf 3482023)) (node (lf 10551681742394114621454) (lf 1035945575865442438) (lf 15772442827) (lf 138549069316126))) (node (node (lf 900812294115631238) (lf 15637749927) (lf 8265082710607389065360) (lf 1121530463204868280)) (node (lf 7674638247921714299016) (lf 8855301943827497320616) (lf 136903762043033) (lf 3506479)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 123709890961569) (lf 86871082516496)) (node (lf 53328528793629) (lf 50033081294923) (lf 139104396091565) (lf 2064508))) (node (node (lf 13624369291) (lf 102816082649227) (lf 120410953375891) (lf 8389566525)) (node (lf 14161436819) (lf 12416622741) (lf 6107586587) (lf 3293511)) (node (lf 102814874558603) (lf 1441187618913452064) (lf 1612345848116068390) (lf 105563317338136)) (node (lf 53330676293649) (lf 5436448843) (lf 1657386792527921232) (lf 131954281152576)))) (node (node (node (node (lf 9799024774) (lf 133055537627226) (lf 9799024774) (lf 9799024774)) (lf 123708011454609) (lf 1504245711217672206) (lf 1099011914909499570)) (node (lf 87420906365063) (lf 1433647) (lf 1540279456911376406) (lf 3449251)) (node (lf 118207768879239) (lf 1116998273120764072) (lf 123709890977997) (lf 3539297)) (node (lf 121506572230797) (lf 47834057990151) (lf 1080992019110232232) (lf 136349911810076))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 114912858284177) (lf 2039929)) (node (lf 97316511015053) (lf 106114751783085) (lf 66526426882073) (lf 3178789)) (node (lf 88520954929289) (lf 35738222026781) (lf 8265136760400524181660) (lf 3252619)) (node (lf 88521357615255) (lf 14027399367) (lf 1941613) (lf 131953073193006))) (node (node (lf 1812062219) (lf 12416524425) (lf 8855446076609772716176) (lf 1024107)) (node (lf 1812111379) (lf 102816485367955) (lf 136904298930377) (lf 3350935)) (node (lf 1269787) (lf 139101174472885) (lf 123709823778976) (lf 113259361976336)) (node (lf 35736342749201) (lf 12175328519691929477130) (lf 1974507) (lf 119859250413626))) (node (node (lf 86321394720907) (lf 1053944579064430763) (lf 1089988771796639890) (lf 139104664527037)) (node (lf 99516339658901) (lf 9002857885867424759956) (lf 121510733373595) (lf 3440975)) (node (lf 120407194820755) (lf 106115557171361) (lf 15504007367) (lf 123155503644696)) (node (lf 123705863954589) (lf 14027432139) (lf 16175177961) (lf 119860592590926)))) (node (node (node (node (lf 4764852231) (lf 128657893703776) (lf 4764852231) (lf 4764852231)) (lf 8265006124671624773776) (lf 53331750412365) (lf 13724936101522781667380)) (node (lf 113810124972175) (lf 11879702699) (lf 119311441649815) (lf 3211529)) (node (lf 963857191877664914) (lf 1531963) (lf 121510733455517) (lf 3457383)) (node (lf 121506572181645) (lf 127008023060679) (lf 7181459531) (lf 113260301500446))) (node (node (lf 92918464454791) (lf 1384489) (lf 132506252353741) (lf 1693419988130136120)) (node (lf 114908697059465) (lf 132504104607919) (lf 123709622509781) (lf 3309861)) (node (lf 119309428007063) (lf 68723839311917) (lf 9298167940976408625308) (lf 3473785)) (node (lf 87971601793174) (lf 14564335817) (lf 68727060930637) (lf 1753174))) (node (node (lf 5033517067) (lf 1400875) (lf 63228026216531) (lf 942171)) (node (lf 10403094675) (lf 133052988022930) (lf 9150593986187843240136) (lf 3506497)) (node (lf 50031738740763) (lf 139100905971869) (lf 194621209395299) (lf 128652524994576)) (node (lf 35736342732825) (lf 129206375243915) (lf 1925351) (lf 136351925076026))) (node (node (lf 774704907479523466) (lf 7315365933) (lf 14832804051) (lf 139104597409980)) (node (lf 954862087519248530) (lf 35737953443865) (lf 120960977551514) (lf 3342675)) (node (lf 120409073868947) (lf 106115489988768) (lf 66528037642343) (lf 136349643374616)) (node (lf 106113677910161) (lf 14832771277) (lf 16174948529) (lf 131955220676686)))) (node (node (node (node (lf 10134560903) (lf 128658296356966) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 53331750412305) (lf 139104664576213)) (node (lf 113810124955783) (lf 35737416622125) (lf 118761685926038) (lf 3522833)) (node (lf 1253401) (lf 103916399583387) (lf 139103322218709) (lf 3244397)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 15906726059) (lf 126454441230366))) (node (node (lf 92919001391241) (lf 7046897705) (lf 123709085524113) (lf 136904835801273)) (node (lf 114910844559501) (lf 106114751733905) (lf 136904298930391) (lf 3326251)) (node (lf 101715631349897) (lf 106115557187757) (lf 1585320401323098144) (lf 3219847)) (node (lf 1318945) (lf 14564270217) (lf 139104127639757) (lf 1917034))) (node (node (lf 10403045515) (lf 10994736881380184383498) (lf 133605092925651) (lf 745531)) (node (lf 12013723795) (lf 12685058227) (lf 1794139) (lf 3195205)) (node (lf 102815008792731) (lf 9298010295745849426076) (lf 16242262243) (lf 85772107743256)) (node (lf 53330676293661) (lf 129207314768011) (lf 1892527) (lf 119859653066816))) (node (node (lf 1171471) (lf 15906218155) (lf 14564368533) (lf 1139544861982818492)) (node (lf 17044108140551) (lf 106115288703129) (lf 53332555816989) (lf 3490135)) (node (lf 1286173) (lf 178126521466952) (lf 136904835915977) (lf 102265050841116)) (node (lf 106113677893785) (lf 14832738445) (lf 1990771) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 126458467762266) (lf 1138823) (lf 1138823)) (lf 106113677861009) (lf 1504246261309063238) (lf 134156727894226)) (node (lf 87420906365067) (lf 15906349229) (lf 48934106488855) (lf 3293443)) (node (lf 118207768879251) (lf 136902151184537) (lf 53332555702301) (lf 3473761)) (node (lf 86322065875085) (lf 1630279) (lf 132506789159081) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 136355146301546) (lf 11208417415) (lf 11208417415)) (lf 56628003266567) (lf 114912858316945) (lf 1117027414004367540)) (node (lf 82209907429036952849072140) (lf 62126769446957) (lf 53332287348821) (lf 3473695)) (node (lf 84122774184073) (lf 846779546229620890) (lf 139103053717661) (lf 3506545)) (node (lf 1288047087694594070) (lf 1646665) (lf 15772442795) (lf 1425454))) (node (node (lf 900812294652502150) (lf 12416589993) (lf 8855378520966094717072) (lf 136904768684216)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 136904298930389) (lf 3522863)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 123709890896033) (lf 95667175669776)) (node (lf 18144022437905) (lf 58829979639883) (lf 139104127393965) (lf 105565599039546))) (node (node (lf 13624500363) (lf 129205167055019) (lf 133605092909203) (lf 8389501021)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 6107521051) (lf 3162443)) (node (lf 120407060603019) (lf 1441187618913386528) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 88521357631641) (lf 6241787981) (lf 1657386792527921200) (lf 136352327729216)))) (node (node (node (node (lf 1006706695) (lf 136354072559706) (lf 1006706695) (lf 1006706695)) (lf 7084274890716363292816) (lf 14027448519) (lf 1099011914909499570)) (node (lf 96216999387271) (lf 1360113478899417102) (lf 1540278906820018198) (lf 3482023)) (node (lf 118208171532435) (lf 1116998273120764056) (lf 139103322218715) (lf 3162467)) (node (lf 103914654638229) (lf 12027736550504451858438) (lf 1925227) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 138554706460786) (lf 1122313) (lf 1122313)) (lf 126455515512999) (lf 132506252353743) (lf 66527500640313)) (node (lf 114908697059469) (lf 106114751783081) (lf 53332287332377) (lf 3195173)) (node (lf 101715631349911) (lf 35738221977629) (lf 9298167940976811344028) (lf 3375481)) (node (lf 88521357615247) (lf 14564270279) (lf 68727060930667) (lf 1523770))) (node (node (lf 5033287691) (lf 15637881001) (lf 1728595) (lf 1024091)) (node (lf 1812127763) (lf 133603213615283) (lf 123709622395033) (lf 3375425)) (node (lf 17044376608779) (lf 106115557073053) (lf 123709555343520) (lf 117657408552976)) (node (lf 53328528793617) (lf 120410416455883) (lf 1974503) (lf 123157785346106))) (node (node (lf 95118293082253) (lf 1053937981860438154) (lf 1089990970819895442) (lf 139104664395965)) (node (lf 117108525703317) (lf 1515577) (lf 120410684874907) (lf 3457359)) (node (lf 102815008776331) (lf 106115288670369) (lf 15504007335) (lf 126454038577176)) (node (lf 88521357598865) (lf 14832738507) (lf 16175177937) (lf 123159127523406)))) (node (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 8265006124671490523280) (lf 62127843434573) (lf 139104933028083)) (node (lf 96217938911371) (lf 11745452175) (lf 118211661586583) (lf 3326221)) (node (lf 963853893275631750) (lf 4094124059) (lf 139103053766861) (lf 3506535)) (node (lf 121508719730837) (lf 118210990497927) (lf 7181262891) (lf 117658348077086))) (node (node (lf 110510650499207) (lf 3825541159) (lf 123709085556881) (lf 1693419987324829752)) (node (lf 97317584773263) (lf 106114751766673) (lf 136903762043093) (lf 3326245)) (node (lf 119307817394325) (lf 68723839311901) (lf 1843297) (lf 3506553)) (node (lf 87971601793166) (lf 15638077641) (lf 68727060930605) (lf 1785946))) (node (node (lf 9597722763) (lf 58827026571307) (lf 50033618214931) (lf 942139)) (node (lf 12013707411) (lf 4094107701) (lf 8265118743802991411352) (lf 3522881)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 133606435250403) (lf 131951059927056)) (node (lf 53328528777241) (lf 129207314800843) (lf 1925327) (lf 138550948364346))) (node (node (lf 918820095555379338) (lf 11879686315) (lf 16443416787) (lf 139104597278908)) (node (lf 954862087519273109) (lf 66524816023593) (lf 120410617757850) (lf 3359063)) (node (lf 120409073868939) (lf 106115221553312) (lf 13282160193960348811304) (lf 138548666662936)) (node (lf 123705863954577) (lf 15906513101) (lf 132507057856721) (lf 136353267253326)))) (node (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 62127843434513) (lf 139104664576181)) (node (lf 113811198828687) (lf 35737416622121) (lf 972895731106496662) (lf 3522841)) (node (lf 48929945346057) (lf 102816351084699) (lf 123709890928797) (lf 3375473)) (node (lf 8117414157133615939724) (lf 1035945575865450695) (lf 130307900334283) (lf 128653464518686))) (node (node (lf 110511187435657) (lf 7046766601) (lf 132505178546321) (lf 136905574121688)) (node (lf 114910844690577) (lf 132504104607913) (lf 123709622509721) (lf 3359023)) (node (lf 119309428072601) (lf 106115557187741) (lf 1585320401323032608) (lf 3383707)) (node (lf 18144022470681) (lf 15638012041) (lf 139104127639725) (lf 1966192))) (node (node (lf 11476787339) (lf 102816082665643) (lf 133605361361107) (lf 2072701)) (node (lf 14161207443) (lf 12148170901) (lf 6241869907) (lf 3293509)) (node (lf 120407194837147) (lf 9298023808193998979228) (lf 1892455) (lf 86871619387416)) (node (lf 35736342700049) (lf 981897982156300426) (lf 1695919) (lf 123158187999296))) (node (node (lf 25840603766799) (lf 12685025453) (lf 16443482325) (lf 3162371)) (node (lf 47830836387863) (lf 136902151184565) (lf 68725718605853) (lf 3539287)) (node (lf 33537051025429) (lf 1679561) (lf 136904835915945) (lf 105563585773596)) (node (lf 123705863938201) (lf 15906480269) (lf 134706483716307) (lf 128657222615126))))) (node (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 1504246261309063182) (lf 134156727894194)) (node (lf 96216999387275) (lf 15906218125) (lf 1540279456911474758) (lf 3326211)) (node (lf 87421443301511) (lf 136901614182553) (lf 68725987057693) (lf 3490145)) (node (lf 121506572230805) (lf 47834058006599) (lf 136904835670185) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 138554169589866) (lf 13355901063) (lf 13355901063)) (lf 1324114368224616454) (lf 123709085573321) (lf 1135041812513849524)) (node (lf 82209907429036952849072136) (lf 62126769446953) (lf 66526963769431) (lf 3490079)) (node (lf 101715094462613) (lf 102816283967642) (lf 139103053652125) (lf 3539313)) (node (lf 1288047087694594062) (lf 7047159881) (lf 15772246187) (lf 105564793733166))) (node (node (lf 900812294652559497) (lf 11879653513) (lf 8855446076609906966672) (lf 1121530463204868280)) (node (lf 7674638256168252850312) (lf 8855301943827497320592) (lf 123709622493337) (lf 3211577)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 123709823844560) (lf 1179664)) (node (lf 35736342749209) (lf 50033081278475) (lf 1080994218401956012) (lf 113262180548666))) (node (node (lf 42333143965709) (lf 129205167022219) (lf 133605361344659) (lf 8389369917)) (node (lf 29139004497941) (lf 12685058197) (lf 121510733439179) (lf 3342667)) (node (lf 120409073885339) (lf 1441187618644951072) (lf 15638257891) (lf 117657945423896)) (node (lf 88521357631633) (lf 7315529805) (lf 1657386792527724592) (lf 138551351017536)))) (node (node (node (node (lf 2617319431) (lf 138553095848026) (lf 2617319431) (lf 2617319431)) (lf 8264866511433774596240) (lf 936862535504150670) (lf 133605831098546)) (node (lf 113809185431687) (lf 1360113478899384334) (lf 119311441748167) (lf 3514795)) (node (lf 118208171532423) (lf 1116994424494424216) (lf 123709890977949) (lf 3359079)) (node (lf 121508719763613) (lf 118211393167559) (lf 7315742795) (lf 1294366))) (node (node (lf 9740205152083657170950) (lf 126455112851590) (lf 123709085573265) (lf 1693419988130267224)) (node (lf 88520417992841) (lf 97318524493969) (lf 53332287234073) (lf 3227941)) (node (lf 119307817394327) (lf 68723839311925) (lf 9298167940976811278492) (lf 3424633)) (node (lf 88521357582479) (lf 15638012103) (lf 62129722712141) (lf 1572928))) (node (node (lf 2885902347) (lf 15637749897) (lf 50033618231379) (lf 1024059)) (node (lf 5570224147) (lf 133603213598867) (lf 136904298930329) (lf 3440961)) (node (lf 32437673631771) (lf 139101174472877) (lf 1013430876934635680) (lf 119856431841296)) (node (lf 53330676293663) (lf 129207314784459) (lf 1974479) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 1417261) (lf 6241853525) (lf 139104127525053)) (node (lf 954848893111279762) (lf 35737953542169) (lf 120960977617098) (lf 3490127)) (node (lf 120407194820747) (lf 106115490054320) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 106113677910169) (lf 15906480331) (lf 16175177905) (lf 126457662455886)))) (node (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 160532187676712) (lf 53331750412361) (lf 136905641320661)) (node (lf 113810124955787) (lf 792729753094504590) (lf 118761685926086) (lf 3457297)) (node (lf 963857191877664902) (lf 103916399648939) (lf 121510733389981) (lf 3211625)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 15906726115) (lf 119857371365406))) (node (node (lf 92919001325703) (lf 2751782921) (lf 132505178579089) (lf 136905641238713)) (node (lf 114910844559503) (lf 132504104607917) (lf 119311441764505) (lf 3162407)) (node (lf 101715094446217) (lf 95509714816837451367415836) (lf 1585320401323098192) (lf 3539321)) (node (lf 87971601760398) (lf 14027399305) (lf 13429788191944845393964) (lf 1835104))) (node (node (lf 11476770955) (lf 58827831894059) (lf 12470512453668838203410) (lf 876635)) (node (lf 14161191059) (lf 7852204085) (lf 9150562459341049888920) (lf 3547567)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 15705358563) (lf 136349106503696)) (node (lf 35736342732817) (lf 120410416439435) (lf 1925295) (lf 113262583201856))) (node (node (lf 918828891648401546) (lf 12684992683) (lf 14832836821) (lf 139104060407996)) (node (lf 1237015) (lf 66524816023577) (lf 1810525) (lf 3424599)) (node (lf 6862900449933387776138) (lf 869298094524989600) (lf 13282196222757367775272) (lf 86871887822876)) (node (lf 123708011454623) (lf 14027432077) (lf 132507057660081) (lf 138552290541646)))) (node (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 12081004712) (lf 62128917192777) (lf 139104933028053)) (node (lf 7600842263877932630150) (lf 35737416622097) (lf 118761685827734) (lf 3244315)) (node (lf 48932092846089) (lf 103366643826858) (lf 139103322218701) (lf 3441009)) (node (lf 8117414157133615890572) (lf 1035941177416278150) (lf 130307900334251) (lf 131951999451166))) (node (node (lf 110512261177481) (lf 11879653543) (lf 132506252353681) (lf 136905574121656)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 136903762043081) (lf 3440943)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 130307900154029) (lf 1982578))) (node (node (lf 13624270987) (lf 102815948431499) (lf 120410819158163) (lf 8389566573)) (node (lf 12013756563) (lf 16443154611) (lf 6241869851) (lf 3342661)) (node (lf 102814874558611) (lf 1581121) (lf 57731273252903) (lf 1245208)) (node (lf 53328528744465) (lf 1053955576194228362) (lf 1080992568866095278) (lf 126456722931776))) (node (node (lf 43432789811215) (lf 11879686285) (lf 14832803989) (lf 3195139)) (node (lf 47830836371475) (lf 136901614280857) (lf 68725987057749) (lf 3318163)) (node (lf 33537051025421) (lf 1745097) (lf 128108608430249) (lf 113260167282716)) (node (lf 106113677893777) (lf 8707854109071898132620) (lf 134706483716275) (lf 131955757547606))))) (node (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 123708011454617) (lf 1504246261309030414) (lf 134156727763122)) (node (lf 113809185431691) (lf 8707709976289488486540) (lf 1540279456911474710) (lf 3350935)) (node (lf 118208171548823) (lf 864792845361676440) (lf 123709890978005) (lf 3514795)) (node (lf 103914386186381) (lf 56630687948871) (lf 1117024664621465800) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 136355548954736) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 132505178595529) (lf 1135043461982617780)) (node (lf 79724190736521) (lf 62126769446929) (lf 53332287348761) (lf 3522847)) (node (lf 119307280507029) (lf 1548349) (lf 9298167940976811344076) (lf 3309941)) (node (lf 1288047087694561294) (lf 5973286921) (lf 1062978719843958954) (lf 123156980039726))) (node (node (lf 1812045835) (lf 15637815465) (lf 8855446076609906933904) (lf 1024115)) (node (lf 7674638256168252833928) (lf 8855301943827497287824) (lf 136903762026649) (lf 3277117)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 123709823844512) (lf 105562780467216)) (node (lf 53328528793625) (lf 58829174300683) (lf 1135039063399170220) (lf 117660227125306))) (node (node (lf 9887797121271134789642) (lf 837765199746654346) (lf 981902380739747986) (lf 139104664527069)) (node (lf 86321931657363) (lf 16443220149) (lf 121510733439131) (lf 3359055)) (node (lf 102815008776339) (lf 106115557171377) (lf 128108608643271) (lf 119856968712216)) (node (lf 106113677910173) (lf 7315628109) (lf 1657386792259289136) (lf 117661569302606)))) (node (node (node (node (lf 1543626759) (lf 126458870415456) (lf 1543626759) (lf 1543626759)) (lf 8265006124671624773784) (lf 1712209) (lf 2007157)) (node (lf 96217938927759) (lf 1360112928808026126) (lf 119311441748119) (lf 3547567)) (node (lf 711652314142883974) (lf 1116998273120665752) (lf 139103053766869) (lf 3424615)) (node (lf 103914386137229) (lf 113812943986823) (lf 7315742763) (lf 105563719991326))) (node (node (lf 84122371432583) (lf 126455515504774) (lf 132505178595473) (lf 1693419988130267192)) (node (lf 97316511015049) (lf 106114751783057) (lf 66526963769369) (lf 3260709)) (node (lf 101715094462601) (lf 35738221912093) (lf 9298154428528259072156) (lf 3449251)) (node (lf 720663361889681550) (lf 13490512009) (lf 62129722712109) (lf 1687630))) (node (node (lf 5033385995) (lf 8560118009301034123400) (lf 47834460741651) (lf 942187)) (node (lf 10134659219) (lf 102266662445202) (lf 136903761928345) (lf 3473729)) (node (lf 50029859676187) (lf 139101174472861) (lf 1859683) (lf 123154966773776)) (node (lf 18143888220177) (lf 120410282221707) (lf 1974447) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 4094009387) (lf 14564368595) (lf 139104597410012)) (node (lf 954862087250813074) (lf 66524816023605) (lf 120960977617050) (lf 3539279)) (node (lf 120409073901723) (lf 106115490054304) (lf 1908841) (lf 131951596797976)) (node (lf 123705863954585) (lf 13758980237) (lf 16175145137) (lf 128656685744206)))) (node (node (node (node (lf 9597689991) (lf 138553498501216) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 62128917192783) (lf 136905641320629)) (node (lf 96217938911367) (lf 1450033) (lf 972895731106496662) (lf 3490065)) (node (lf 963857191810515078) (lf 103916399648923) (lf 139103053766813) (lf 3342697)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 15906726091) (lf 123155906297886))) (node (node (lf 110511187370119) (lf 7046832169) (lf 132506252353737) (lf 136905641107641)) (node (lf 97316510998665) (lf 132503030833297) (lf 123709622509769) (lf 3326247)) (node (lf 119309428007061) (lf 106115557187765) (lf 12986944727638820388896) (lf 3187075)) (node (lf 87421510402190) (lf 15638143177) (lf 139104396091627) (lf 1884262))) (node (node (lf 13624254603) (lf 58827026554891) (lf 120410953392339) (lf 876603)) (node (lf 10403111059) (lf 12416622771) (lf 9150593986187708924056) (lf 3178821)) (node (lf 87421711769739) (lf 9298023808194401697964) (lf 16242229475) (lf 138548129792016)) (node (lf 53328528777233) (lf 129206509461643) (lf 1892559) (lf 117660629778496))) (node (node (lf 918828892453707914) (lf 11611234445) (lf 16443449557) (lf 1139544861982818492)) (node (lf 17044108140563) (lf 11511308765289616048152) (lf 68725987057755) (lf 3473751)) (node (lf 8043492070650799079562) (lf 696397) (lf 136905372803303) (lf 1277980)) (node (lf 88521223381137) (lf 15906611405) (lf 1085497268139327664) (lf 123159664394326)))) (node (node (node (node (lf 11208351879) (lf 131957099724906) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 62128917192721) (lf 139104933028021)) (node (lf 7600842271574581174410) (lf 62126769446959) (lf 118211594469526) (lf 3359007)) (node (lf 84628054252200188107210772) (lf 103366643826842) (lf 123709890863261) (lf 3457393)) (node (lf 1302559) (lf 1035945575462789254) (lf 130307900137643) (lf 136350046027806))) (node (node (lf 110512261243017) (lf 12416524455) (lf 8855446076609906966728) (lf 136905573990584)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 119311441666201) (lf 3457327)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 123709890961617) (lf 85771570872336)) (node (lf 35736342749213) (lf 1663051) (lf 139104396091597) (lf 2031736))) (node (node (lf 11476885643) (lf 129205167038635) (lf 133605361377491) (lf 8389566557)) (node (lf 14161240211) (lf 12685090997) (lf 6107586635) (lf 3211591)) (node (lf 120407060603027) (lf 35738222010417) (lf 1612345848116297798) (lf 102264782405656)) (node (lf 53330676293657) (lf 1053962173263995018) (lf 62129722499121) (lf 128655746220096))) (node (node (lf 43433863553039) (lf 15906250925) (lf 16443416725) (lf 3227907)) (node (lf 47830836371463) (lf 106115288604825) (lf 53332555767837) (lf 3375457)) (node (lf 51129237069837) (lf 1745101) (lf 136905372803273) (lf 119857237147676)) (node (lf 123705863938193) (lf 1695823) (lf 134706483585203) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9a416c45f0929 0x1e923d3c74f0542 0x1d1a3d2c2a1054e 0x1d0e3d28743053e) (w 0xe023d2c4170805 0x1d0c2f3482f8762 0x20ce03d828a9063 0x1a7a41ac73b0e19)) (q (w 0x20de365869f8e76 0x205241cc5710f6d 0x1daa41dc80f0ae2 0x1b2a41ec571095e) (w 0x20dc1b1483f8e76 0x204c257876e9083 0x1a3c3694843904e 0xd9434686d08da7))) (q (q (w 0x1cbc39648458d4a 0x18bc424c6cd108f 0x1cb4397871c9097 0x213e25f8380909b) (w 0x1c02428c73b0d75 0x14f4396c72d0e5e 0x18b242ac63110a7 0x7400448578ae2)) (q (w 0x216e34f86fe90b3 0x1cec37f485d834e 0x218641a872a90bf 0x218e3ce841f0e81) (w 0x1aea388c68b0e21 0x16c42c46bb907e 0x21961e984ec907f 0x1c6a433c3e9105d)))) (q (q (q (w 0x10a41c048698e76 0x1cb431844238846 0x1a9e34786a68853 0x16d435687290e31) (w 0x1c1c34b45b5842a 0x1c6a356c7230d2f 0xa7c1b2471990a2 0x1afc39086a290d7)) (q (w 0x21be084849c90db 0x21c632a86570f91 0x20c20a8c1510349 0x7243a748318ae2) (w 0x18ac2f34873839a 0x1bfc38d83650a7a 0xb3400448758d96 0x21e6434870c90ef))) (q (q (w 0xb3a43dc86d0349 0x9e4338487d85ae 0x7d40da487f84ea 0x1a0435782149103) (w 0x1f6c28587e48d03 0x11bc43346af8fb2 0x13c427785470a92 0x221630986069107)) (q (w 0x221e1b18837034d 0x152a444c2f90439 0x984004488b8996 0x223e215854a911b) (w 0x1ec2448c1070369 0x6ca449c1b1020e 0x24c00448958136 0x12fc09f48978f46))))) (q (q (q (q (w 0x1c1c3824899820e 0x14ec44ec6d11137 0x228639086ea913f 0x1bb2451c4370a95) (w 0x229636086ed8e0e 0x14ea453c3490439 0x58c00448a990b6 0x58400448ab82be)) (q (w 0x1f4a0aec15d115b 0x1f22457c7c90c96 0x220aec15d1156 0xe023e4c15502ae) (w 0x147428c88ab884a 0x22ce2a3854b1163 0x1522455c5091155 0x152245ac54710ce))) (q (q (w 0x13141c0851d0842 0xe0245bc8b30996 0xdc245cc51d0a32 0x22ee1a6867504fe) (w 0x13c245ec2ff1111 0x213a45fc5130796 0x1194004484f896a 0x230e28588829183)) (q (w 0xa3435fc68b0d7d 0x25400448c58d9e 0x23262108380918f 0x151c2a484cb098a) (w 0x233642486309197 0x1a84467c72f0de9 0x1bca469c48911a3 0x1a3c36146f38e76)))) (q (q (q (w 0x122446786e88d1f 0xaa41b846c3880e 0x144c1c048d5869a 0x236625287be91af) (w 0x1bfa46dc7b50f62 0x1a3435248dd8de6 0x1b1439c86aa8d1b 0xaac10e46a5842a)) (q (w 0x237e19c83370d8b 0x5ac470c0950365 0x1ebc45b87c091c7 0x239e19c88bc91cb) (w 0x22474c2a90439 0x234c0d048eb82d6 0x23b636b83788343 0x1a1e10a86870d65))) (q (q (w 0x6c2359c0930365 0x23c60b388ef8202 0x23a2479c6130c7d 0x9cc18e48e98556) (w 0x85247ac33906da 0xcf418f46ab8d56 0xc7c02f831c91ef 0x5ac0b3800891f3)) (q (w 0x23f644e836291f7 0x6da47fc16f036d 0x1a9417b49018136 0x1a96309860485ef) (w 0x6c2481c8c506c5 0x1cec373490582d2 0x101c483c6ff0e77 0x1eec21b88b89213)))))) (q (q (q (q (q (w 0x184c31d490b8f82 0x243e45086a2921b 0xad41b84911880e 0x11f40c980f09227) (w 0x234c0d3491585ca 0x1f3c32c8804922f 0x33c48a487190e2 0x1e4c3618790922b)) (q (w 0x24661ea84ec8d87 0x1f9a48dc845034d 0x1bd43758489080e 0x1a8435186890d16) (w 0x3c2344c6c3034e 0x1b0e068847d030a 0x69a375c2db01e1 0x1c7a37ac28d10da))) (q (q (w 0x13ec400491d8d16 0xc2a27dc781102e 0xc32185c30f0432 0xd92187c2170436) (w 0x374168491f853a 0x178a490c31d0642 0x78c0d849238e32 0xc22493c107124b)) (q (w 0xf72494c2170436 0x24ae27784f307d6 0x231a496c23f0455 0xb7c1ac48c78132) (w 0x24be085800886b3 0xb7c18f4931821a 0x9cc10e493385ae 0x24de13a826a926b)))) (q (q (q (w 0x24da49cc31f064a 0x1cdc33d493780b6 0x85400086a90cf7 0x24f612982571277) (w 0xd8a49fc47901e1 0x44a4a0c28b0d76 0x6dc4a1c003000e 0x251e0b784ee928b)) (q (w 0x6d24a4c0d70011 0xa842f3494b8132 0x15c4319494d883e 0x1b9e43486e6929f) (w 0x1a2c36748698bce 0xc9c339468b8e3e 0x16dc337471f8c1e 0x235e28788d692a3))) (q (q (w 0x248c145495389da 0x5c423084f29247 0x255e06d81b092ab 0xc824acc4770c45) (w 0x5c4277495b89ce 0x19bc173862292bb 0xb64167495f8cea 0x258e16e82d092c3)) (q (w 0x222fac5f50b89 0x259e08289658202 0x25a619385a90ce9 0xc9238cc7190515) (w 0x11ec33a496b82de 0x1b8e39b86e292db 0x22aa4b7c1f50361 0x151c2a588ab8a0e))))) (q (q (q (q (w 0x25ce215854492e3 0x31a4bac3d309e5 0xcf433949778772 0x1ea414e875292f3) (w 0x25ee144829f0f53 0x1c6a3d4c7430f51 0x117c279497d8de6 0x26062d585e492ff)) (q (w 0xe02387c72f0e1d 0x9c24f472f8a12 0x11d41c049838046 0x261e23b8380930b) (w 0x262625884b70701 0x15224c5c397093d 0x13241c0498d83d2 0x264616c82d0931f))) (q (q (w 0x265619289938642 0x169c2abc5d10aad 0x26662388380932f 0x18ec32182e30c49) (w 0x266e283872e8c4b 0xb124cec4a90c61 0xc1a162c2c7042e 0x92c2c442c785ae)) (q (w 0x17124cfc63b0c7e 0x19bc4d0c6730506 0x232621288c89347 0x266621284211331) (w 0x102e2a5840b0929 0x26961b982df06e1 0x269e10c821b0586 0xde4000867b0dad)))) (q (q (q (w 0xb3c16c836e8cf7 0x17542aa49a990fa 0x189a4d6c5d91357 0x18124d7c66b05ce) (w 0x90c18649b1935a 0xe024d9c37106de 0x20c0d949b5886e 0x152c1f88546936f)) (q (w 0xdec1bf84d51373 0x26f621c83809377 0x151a4dfc3390641 0x19ba4e0c5490762) (w 0x11bc27649c388ee 0x20c0f981b2938b 0x19ac173835a938f 0xf601e83809393))) (q (q (w 0x14b24e5c8fd0a71 0x14f2295c52b06fe 0x1c1c391452d883e 0x273e22f8498939b) (w 0x274628983cd09e1 0x180a437c84f10dd 0x116c27789d388f6 0x275e0f788f093ab)) (q (w 0x19ca4ecc4a70a71 0x12f431d49db8a16 0x92c31f49dd8b0a 0xeac24c424b8c76) (w 0x1ec3a249df893e 0x3024f1c7a313c3 0x121a4f2c3f107f2 0x13ba4f3c1a311a2))))))) (q (q (q (q (q (q (w 0x5d24f4c4f307d6 0x68a4f5c0dd062e 0x10cc2a449ed81f6 0xf1433d49ef8412) (w 0xa0c33743c18782 0x13b403083dc878b 0xa0c10e467b89de 0x27ce199836093e3)) (q (w 0x27d616e85ff0c45 0x110a4fbc8cd06c1 0xdf42a2854703fe 0x5bc18f49f986fe) (w 0x14d24fec78d13f7 0x27fe20b8405120e 0x280624488dd0a79 0xe02501c1f906dd))) (q (q (w 0x263a502c4cb098a 0x10c44da498f8986 0xb74173831c8863 0x281e0a681a2936b) (w 0x15c425788530c65 0x1cf40de875890a7 0x30c00b80429413 0x7343d64a0b818e)) (q (w 0x283e0f581b4941b 0x6ca382c9cd0e09 0x241c20149cd82b6 0x69a509c53d1423) (w 0x178250ac48711a2 0x234c0d14a17882e 0x28661a7836e91a7 0xde2501c33b1405)))) (q (q (q (w 0x21e42af46dd8dba 0x1c1c37c48798bc2 0x1c1e13288768df3 0x6ca50dc6d313e5) (w 0x9424c4a1d8372 0x1c1429a4a1f892a 0x81c1b74a218bc2 0x6d400b813e9447)) (q (w 0xc40604a25820a 0x287c1ce8494944f 0x28ae20b85e49453 0x1512516c4b9133d) (w 0x25f42424a2f8972 0x25f620b83870bc2 0x1b5a16ac2d50c21 0x15441bc870b0e6e))) (q (q (w 0x18462b8855e8aa3 0x1b5e38088cf090d 0xb3a385c2d70439 0x15dc31d4a31862a) (w 0x28ce309866e8aef 0x13b251ac2470b11 0x162251bc3cd0a12 0x237429a42418482)) (q (w 0x1b6c1bc48dd8912 0x28e61e684ec8db7 0x180c30682dd0c4d 0x28f60fa89b89477) (w 0xf0251fc0890011 0x13ca1e0c453089a 0x86c167444d82e6 0x1464337445384ce))))) (q (q (q (q (w 0x1c32521c6191483 0xadc10e470d90be 0x11d42a542b7857a 0xcec18f42bd8a92) (w 0x291606c81b090bf 0x1e92523c8b90cdd 0xc6c1674a49870e 0x293606c80089497)) (q (w 0x6921cac3950929 0x24440d24a4f80fa 0x1841ed491180fa 0x34e06986ea94a3) (w 0x26ba375c35d0f51 0x146c4fc47a988f6 0x1a0e3418000935f 0x2342c6850001))) (q (q (w 0x19fc000467d8cfa 0x19fe35482148003 0xde210ac6b10429 0x1c8434a43798db2) (w 0x1a6636a86988d2b 0x1ad234dc6d50d35 0x1ce433e46a98e6e 0x1aae39c86aa8cfb)) (q (w 0x21bcc73906f1 0x1bf437040018e52 0x1a0e37e86828d63 0x1a4a35ac6fd0db5) (w 0x1b2435b46938d92 0x1ae636486b88d6f 0x27d2342c6c90d09 0xfcc2fa46c988e6)))) (q (q (q (w 0x1b561f585448beb 0x1b6620784331061 0x9aa36dc32906c1 0x17c0bb46e180be) (w 0x37c49c46fd863e 0x1b4c1b14721800e 0x1cde34585e48e53 0x13c239cc2bb0439)) (q (w 0xad439c4831879e 0x274e23889d28e73 0x27d630284730c19 0x10244fcc90f0349) (w 0x26864d08a4094a7 0x1a1a520c159063d 0x18542bb4a558662 0x6cc029819694af))) (q (q (w 0xd2c1b84a5982ae 0x297606d846694b7 0x3ba52fc0e108cd 0x65c0cd80cf05ca) (w 0x7fc2a44a618362 0x9aa531c51f0866 0x1cdc1b14a6580b6 0xd9442486328e6f)) (q (w 0x27e64fc840494cf 0x19d2534c07d0836 0xe640044a6b867a 0x29be07d89e694db) (w 0x87252bc4c314ad 0x29ce17d8a718602 0x22ec53ac8bd06dd 0x29e6239867294ef)))))) (q (q (q (q (q (w 0x127253dc3450ce5 0x20c0044a7d81ea 0x2852540c08914ff 0x2a0e25480fb0386) (w 0x2a161b0871f0c61 0x1bec37986d30e56 0x1aac38a85728e57 0x1aae04481b48ae7)) (q (w 0x6861c3807d0341 0x9ec38ac3470439 0x9ec1614a878572 0xdc2544c37306de) (w 0x872545c2b50672 0x18744d14a8d85be 0xefc0a484f0951f 0x2a4e30e866e9523))) (q (q (w 0x2a561b2868b0bcd 0x43a54bc3870abd 0xa5c1b84a9981ae 0x2a76010849e9537) (w 0xe02008c0110715 0x270a1c5c5230a4a 0x2a7e4af89c388ea 0x11aa550c1df06c1)) (q (w 0x2a8e24e849501b6 0x1272552c2bf06e1 0x442014aa7820e 0xb543194011880a) (w 0x186422c860285ab 0xb5616a862c9553 0x1a12555c61b0c09 0x101c201804b001e)))) (q (q (q (w 0x33422a86f1155b 0xf72066c4850912 0x36c004445587da 0x2abe15c821c8de3) (w 0x42424f4ab18692 0x12c1e44ab38732 0x1c5a201c4070806 0x227429c47178d0e)) (q (w 0x58c4bf4ab586c2 0x5cc1ec84f082c7 0x2ae616e821c956f 0x9aa55dc2dd059d) (w 0xc8255ec3250686 0x17fc18f4abf867a 0x1b5c29c4ac18ce6 0x2b0e031826a8daf))) (q (q (w 0x68a562c165063d 0x5841904ac79152 0x40c0044ac984ca 0x37c2344acb8212) (w 0xf3451b8acd89e2 0x1522567c37f0a12 0xe1c2424ad18862 0x1c86070872095a7)) (q (w 0xdbc0a28915028d 0xce412f8320922b 0x2b44258854695ab 0xdf41d48aa295af) (w 0xdf41c88aa295b3 0x2b6e1df84f09547 0x3c256ec3dd09e1 0x33e0a28147019e))))) (q (q (q (q (w 0xd8256fc3430439 0x434004471f8e3e 0x2b8e19f8ade95c3 0xe02572c1050de1) (w 0xdca288c5150a22 0x1b8c4764ae7857e 0x19ba476c4030dc7 0x3841684ae98b7e)) (q (w 0x12f4259838095d7 0x99e02f826695db 0x2bbe27e84a30a69 0x2bc626784c70701) (w 0x20ba579c30306e5 0x13b2417c47507e2 0xc0c3214acd959a 0x29408d81a695eb))) (q (q (w 0x57e0af84ee8237 0x2bde2dd83430ce9 0x187c57cc33f0ce5 0x19d418c85a695f7) (w 0xc661e689d10b72 0xecc31245578aae 0x1a14372462586fa 0x2bfe2c2821c95fb)) (q (w 0x28ca580c4650c19 0x172c2aa4b0391ae 0xfdc1f684ec960b 0x2c262898a32960f) (w 0x1c52585c0f5093d 0x2c1c57647158696 0xfc41c04b0d88be 0x185c1658606961f)))) (q (q (q (w 0x2bb45868b089623 0x2bf657e83c89613 0x12c0078377089e 0x1e9420380cd090a) (w 0x237437f873b0de6 0x14a2007c4170a6a 0x184c5198671068a 0x1e962e086708097)) (q (w 0x235c1c085bf1465 0x297c30248dd88b6 0xce41b64a5f8c06 0xdf430e899e961b) (w 0x23404380089627 0x2c562dd8670811b 0xe02547ca8f0701 0x1902549c8d71526))) (q (q (w 0x6c0a1464185d6 0x179258bc39f004a 0x4044634b198e0a 0xe042dc895e9637) (w 0x19de3648676963b 0x2ac2396c72d0a71 0x229a558c36f0566 0xdf429448a7869a)) (q (w 0xa8c1528686963f 0x22152c3650547 0x68a590c17102e6 0x2612591c48709c2) (w 0xacc45e4b2587d6 0x2c9e19e836f06e2 0x13ca594c6150c05 0x21f2595c46502e2)))))))) (q (q (q (q (q (q (q (w 0xdfc2684b2d81b2 0x79c1b84b2f86f6 0x2cce30786069663 0x13ba59ac2cd0649) (w 0x116c339860b062e 0xacc4444b378c32 0x1ad635a87269113 0x1784393c7050a79)) (q (w 0x2cee252853c9673 0x57a22ec45d09dd 0x16fc4af415f88ca 0xfcc1c04b3d86fe) (w 0x2d061bf85c4967f 0x14b45a1c7050bcd 0x213c5534b45883e 0x3ec2288a14954f))) (q (q (w 0x117c1c6849488a3 0x285645c8b1c871b 0x18f258ec47b0701 0xaec539821d0c3e) (w 0x132445c4b47856a 0x19ca5a4c54b0a92 0x17045394b4b8c36 0x2d3e13f8670969b)) (q (w 0x14b25a8c29706d9 0x87258cc41f1632 0x2d5615c8b538566 0x1ee25abc5fd0b4d) (w 0x192c32487b307a6 0x2d6e30187bc96b3 0x1eca5aec45f0f79 0x193432587ab02de)))) (q (q (q (w 0x2d8630387bc96bf 0xc925b1c2f50f7d 0xbd455a4b6584ca 0x1aec1454ab5895e) (w 0x2d9e19683608d77 0xa6c33f4b6985de 0x98c3d1467f8532 0x147c28d838096d7)) (q (w 0xa6414d821496db 0x2dc60b784f296df 0x2dce19082d90649 0xc825bac4190e89) (w 0x11bc3014b7782ca 0xd1433a4b7988ee 0x2df61a2832096f7 0x2de25bfc2630641))) (q (q (w 0x11bc2334b818aa6 0x2e165bc87bc9707 0x1cba5c3c2d90ce5 0xd44339472f88ea) (w 0x245e07d89169713 0x5645c5c1e90365 0x29762378a5c971b 0x10125c7c2cb0639)) (q (w 0x1ad416a4b91920e 0xc8406c883e85ab 0x1ad60d881b3063e 0xdca41fc42d0a91) (w 0x2e5615c8b9385fe 0x22261b7888906e1 0x2e5e1a382f906dd 0xc7a52dc2b314b5))))) (q (q (q (q (w 0xd1c1b74b99859a 0xa7c2b88a669737 0x18cc430856094cf 0x9341dd8a0a8ac3) (w 0x211c42b4861818e 0x2884380865d173b 0x2c0232ec5710a6a 0x1812510c00910ee)) (q (w 0xdca580c2cb0c2e 0x37418e4b9f83e2 0xa0403a4ba18642 0x1ee203ac1970332) (w 0x175c3d74ba38ba2 0x2e9e0a781a4974b 0x1dd25d4c0590011 0x235c2774bab83ae))) (q (q (w 0x2ebe168831e975b 0x1c625d8c68f0515 0x2ea238cc98104aa 0xb641ad4ba9803a) (w 0x2c3a5dac27b1767 0x2c3e27984f108e2 0x2aee3068abb0c05 0xe72482c10b1209)) (q (w 0x127c24c8bb78756 0x2eee22f860c9773 0x117c30182dd0c19 0x2efe137893a977b) (w 0x117c5de82cf0c19 0x2f0e13089949783 0x6c25e2c83b1025 0x5b40d94bc78216)))) (q (q (q (w 0x2f2e1c883809793 0x88e11182211275 0x19cc33883f70a51 0x2f3630283171277) (w 0x12725e7c5cd0f75 0xc1a5e8c3b7075a 0x18fc12582df06d2 0x12640108bb697a7)) (q (w 0xd843d64bb7893e 0x24de49b831e97ab 0xf3427883f70b4d 0x1664364867097af) (w 0x25025ecc321063e 0x36c0db4bdb853e 0x145c2784bdd82d2 0x2af418f4bdf82b6))) (q (q (w 0x11a423884f0957b 0x183c42b4be1889a 0x2f96238846897c7 0x27245f3c5550c09) (w 0x78c0f685d708d2 0x11344a184f108e2 0x9d4135800707aa 0x27260b781b7064a)) (q (w 0x2fa61c0845b1759 0xdf42878a791759 0x2fae28d88c894f3 0x15225f6c5470a96) (w 0x170c33a4bef964a 0x2fce1d6839e97e3 0x169a5fac3ab073d 0x19c41f582d91462)))))) (q (q (q (q (q (w 0x169a518c5b90cde 0x19bc33884e5062a 0x256e336895a97ef 0x256c339831709e1) (w 0x21f45fb85970b32 0x2bb41db8a5f0c7a 0x180c0708a310702 0x256e5bc86130c0a)) (q (w 0x8742dd83430ce1 0x18fc125887d05ae 0x181430180e112b6 0x106c488495b8c26) (w 0x248e14f89229223 0x1f6c3ea897d0fb9 0x1a22518c9230fae 0x1fc1c381c10832))) (q (q (w 0x1e1c3a9879d1036 0x1a263f887fd1026 0x2fde03f80810e81 0x2fdc3c8807b0e91) (w 0x12e4260820e97ef 0x314278806d14be 0x2fdc5bc89e50182 0x192c4004bf980f2)) (q (w 0x1c6c2f38417102e 0x1eb414f828b10a2 0x2fee25c897f0f5e 0x1e043ed833317b5) (w 0xe1c2034bdb902e 0x1f5c3ea87dd17fb 0x1cec145829f0bbe 0x14e438486ff0d1e)))) (q (q (q (w 0x28c406381b917b6 0x13d4284851507f2 0x112c5fd8a5f09e2 0x91c5fc856f0942) (w 0xedc1c08589049a 0x1d222efc60316f2 0x28c62f3841f082e 0x12e4088839b0051)) (q (w 0x106c2f34bfb899a 0x2fec3f5874f17ff 0xa2c428871b1462 0x3842ef809f0e86) (w 0x2fe4120856f0c0a 0x162412682470f46 0x180c5bc83b70702 0x142426945df8f76))) (q (q (w 0x43452e810509e2 0x2f6a5fcc3b70702 0x145627885090a2a 0x145452f84b90f69) (w 0xa2c428871b1462 0xe042b787bb0e86 0x6dc0448079076e 0x2de45fc81b10372)) (q (w 0x174c2ef87a30c06 0x1c1c18a836d0b4a 0x94413182650636 0xb3c123863912b6) (w 0x3841db85890432 0x2ce228ac6050c06 0x1eec3da85df882e 0xdcc1ad47078f5e))))) (q (q (q (q (w 0x6e4383435b832e 0x16a41fb83fb06b6 0x105c5c8853c9673 0x1eec5edc7b51723) (w 0x6e401480790f5e 0xfbc1e8835b0012 0x2ce42d383bf07d6 0x1304247848d01de)) (q (w 0x2f5c1908a5f0972 0x18e42b784a112b6 0x91c12682170482 0x3842c48219059e) (w 0xedc1c085d30c0a 0x2f6a1adc60316f2 0x1c1c2d485a7077e 0x2ce603c87af0f76))) (q (q (w 0x2b241074bdb8942 0x2f6c014800902d6 0x12e4260848f091a 0xb3c18b8b7914be) (w 0x181430180e10432 0x2b262ef87ae891b 0x1d745edc387122d 0x1ebc3d8878d0f6e)) (q (w 0x13345fccbfb00f2 0x169c00485a90e0e 0x117c2738ab702de 0xb3c250848d079a) (w 0x181430180e10432 0x2b24344448d8ba6 0x31c09e80f50f6a 0x16a41fd87a309a6)))) (q (q (q (w 0x5942d3854901a6 0x297c1e684e702de 0x12342e985d50942 0x864167831706da) (w 0xd6c31c860501c2 0x90412682470a2a 0x180c5bc83810b12 0x5da564c56f076e)) (q (w 0xfac1f783d1033a 0x174c38385a90b4e 0xf4459c81b487a3 0x130422f848f01de) (w 0x12842468ac90972 0x174c12682410ade 0xb3c1ad831706da 0x91c30280e10432))) (q (q (w 0xe0428a86390b12 0xf463018b79076e 0x31a246cb5f0f81 0x123404f817700da) (w 0x1e32383c1b900b2 0x3140da87ad10e6 0x297c25c848f0e0e 0x180c0708b7912b6)) (q (w 0x1d1a383c1b90c0a 0x2b263ed878f0396 0x1e643c8897d0f2d 0x1a2456488730f26) (w 0x134c063813d01ea 0x152406985a907f6 0x139c0b781650b4e 0x6e438383cd08be))))))) (q (q (q (q (q (q (w 0x128422587a307a2 0xdb42e9824d0ade 0x864167835b062e 0x1624123860501c2) (w 0xe0428a85d50c72 0xd6e3018b79076e 0xf461e6850909e1 0x16f410e824917f1)) (q (w 0x5bc0dc80090b4e 0xf442a48ab70636 0x24b44c7872f079a 0x13242e984cd0baa) (w 0x18f443e82d70942 0x117c30280e106b6 0x97c2d345158c06 0x134c182821d0b7a))) (q (q (w 0xe0416b837b079a 0x23b22dec0e110fa 0x105c0078aef0a02 0x1bfc3dd87b50f82) (w 0x121437b86f31142 0x1ebc3d884a1070e 0x16f41d185d30f6e 0x162c26c845f0a2a)) (q (w 0x2de4225895b0bf2 0x1814301835b0c7a 0xb5c56a8a70801f 0x145632587c086b7) (w 0x256c00786398f66 0x1a262828538801f 0x2c3c2d382191495 0x18f41e683f30b12)))) (q (q (q (w 0xec407085bd087e 0x17c18d84528b7b 0x219c1f984f10b4e 0x117c2de853f131e) (w 0x2de4302860301c2 0x174400785d50ba6 0x3c4ad8638801f 0x21cc564400f8b92)) (q (w 0x1eea229c1b9018e 0x1d0c51845bd853e 0x246a383c7e10fb6 0x1a8c48e87070dd6) (w 0x1e34439c453034e 0x21ca476c7a317ee 0x16418180c117ee 0x3d41758009021e))) (q (q (w 0x285c3da497d8f46 0x1a8c48e87af0f76 0x6745fb81b9034a 0x740bb80ef0182) (w 0x1e8c4be800310de 0x25f63c685270292 0x15142a581810a5d 0x25f616b897c9497)) (q (w 0x292c4be816b15c1 0x21f42d482830642 0x28bc08388ec92fb 0x17429783070182) (w 0xa1c1ed83410672 0xbac4ad897d0b4e 0xdec2e985d50ade 0xecc1dd83ad06fa))))) (q (q (q (q (w 0x267c5e880f508be 0x21f412f85c90ba2 0x92c31f82d7043a 0x18ec302860301c2) (w 0x294419048ed801e 0x97c13f827b0b4e 0x169c02b83da92fb 0x117c4be88ed050a)) (q (w 0x17444cf837b0ba6 0x87443e825f0b92 0x384125863f05ae 0x23b600786050c06) (w 0xa042d384eb0641 0x21a24bec25f050a 0x1e5c52484170e86 0x1e4c3ce87990f22))) (q (q (w 0x740608bf710e6 0x1b4c5ea487381ea 0x1bbc52487ae9497 0x29c620b840494a3) (w 0x29c43f38a510fd9 0x1022528ca4b0dde 0x2b263f8881b070e 0x292c3778a510ffa)) (q (w 0x4fc03c81b90f6a 0x1c92439c8730052 0x1fd43be87d51436 0x2b243a18a711462) (w 0x1c6c1b087069437 0x1c1e377873b0da6 0x286c3fe8a710fcd 0x1c1c20447e78e0e)))) (q (q (q (w 0x203c3f587f7070e 0x1e404481b90fce 0x21cc0828029027e 0xd0413d87a301a6) (w 0x15140048307064e 0x13941ec835b0642 0x15bc17583bf09d6 0x21f416b821d04be)) (q (w 0x1f521adc92d01c2 0x17842f18417053e 0x1e3c4f987748e0f 0x1b4c35381a50f42) (w 0x1c1e3dd87070e4a 0x114c3c781d90ee9 0x1e4a229c7b50e0e 0x1cec0d28407070e))) (q (q (w 0x285c392871b0d4e 0x1ebc3da87bb082e 0x114c1b887b70372 0x2fda229c7a305d6) (w 0x1e8c22980790182 0x139c0b781650a8a 0xa0c13f83210292 0x25f41ad85a70b52)) (q (w 0xeec1d988ed14be 0x17444cf837d075a 0x97c2e485d50ba6 0x21f416b856f043a) (w 0x3c31f824b0c76 0x181430180e112b6 0x1f54040878e801f 0x16a427a8a6a86b7)))))) (q (q (q (q (q (w 0x1c1e0b488ee88a7 0x8b614a85d90459 0xc822e1c5c30cf5 0x11c4235479382d6) (w 0x11ec311446b89ce 0x6da3f3c6750ce2 0x18c2439c10102ce 0xe1c3eb472d8e5a)) (q (w 0xb7c18e48ed8fba 0x1aae0f586aa92fb 0x119a50dc3431241 0x25b43114a3188e2) (w 0xfdc2e785c492db 0x21fc339867104d6 0x25f616b897c9497 0x1fc2310c96d0c41))) (q (q (w 0x1e2a4b6c419083e 0x1f2a528c4f709f2 0x7bc0da4ac991f6 0x77420f88529673) (w 0x17642ed8bb897f3 0x300639d840497f7 0x672601c3c30809 0x301628f854907ea)) (q (w 0x2f1a603c4631771 0x25c0db4bc782ce 0x6da605c10d1813 0x384192492f925e) (w 0x303e0b78320981b 0x6da608c021036d 0x2740db4c13949a 0x4346084c15949a)))) (q (q (q (w 0x2ebe4998bae9823 0x29443bf85051019 0x6cc02d832094a3 0x17245824c1782d6) (w 0x151c4dc852e960b 0x306e2e487ba9833 0x24d2305c60b0f79 0x184c33849358486)) (q (w 0x307e1c387ae983b 0x1744610c3870f6d 0x3141fa80769847 0x17242e34c25817a) (w 0x17402d8bd70b4e 0x2f5e2e887b68b8f 0x4f2613c07f0e89 0x41401a8145127e))) (q (q (w 0x30a619b836e927f 0x98c615c3f70b89 0x25f4616c6730ce2 0x18343de4c2f85c6) (w 0x1c4ab892a9863 0xdec1be852e92af 0x13ee52884fa8a5f 0xdca528c52f1381)) (q (w 0xb343de4c338602 0x19c46158672986b 0xcdc617836e9857 0x126450f810e985f) (w 0x26f621989bc986f 0xfcc1d985f3087d 0x30ee13c821c9873 0x18f431f83b70481))))) (q (q (q (q (w 0xe9c006802c8483 0x11141bd8446801b 0x111620b853a805b 0xa7c223c5710bc5) (w 0x30fe01d813e987b 0xdb2620c34516ed 0x1840ba4c43867a 0x187c19f867082eb)) (q (w 0x311e12185f6988b 0x1512624c3011885 0x22e43394c4b8862 0x313e2db8670989b) (w 0x13ba628c43b0701 0x154c4ad4c5382ca 0x315e2bc838098ab 0x128425286430f3d))) (q (q (w 0x7f402a807698b3 0xdec1d780c50182 0xe2c1a9867880ab 0x1efc254875c8cf3) (w 0x1294254876898b7 0x1dc4253881498bb 0x12bc3b24c5d98ba 0xecc58e47658fee)) (q (w 0x2c762a589b90a8e 0x1d9662e87650ffd 0x317e24a83ad1451 0x228a630c3b50081) (w 0x1792631c37b140a 0x1bfc38d85350cc6 0x198c29a4c658e76 0x96435c86e498cf)))) (q (q (q (w 0x192c32680510792 0x319c384868f0516 0x9662f285b10b66 0x14428086e30791) (w 0xa2c3258aef0a6a 0x1c94391868f1136 0x1014203838504b2 0xdba028c41718ca)) (q (w 0x1eba12cc3030676 0x1da2d8c7bb082e 0x143444145b380ae 0x1b8e4c4854a8d73) (w 0x1cba391c0810f5d 0xdfc269472f896e 0x9fc2fa4aef86f6 0x29762478a5c8beb))) (q (q (w 0x2e5a235c0df08d5 0x80c5ca4b9783f2 0x3611a800c98cb 0x1aaa11ac1f904b1) (w 0xec456c4259820a 0x2b6610d8c2e8d57 0x255a49fc219127d 0x143c59b495782d2)) (q (w 0x171e02c85c6966f 0x27e04f80030141 0x28608880050229 0x2f0a088c5130631) (w 0x1449f4115800e 0x24fe0ef8ab48633 0x101a2abc5130aad 0x2ad61c3841900fe))))))))) (q (q (q (q (q (q (q (q (w 0x2f0e19e83370c4d 0xf7a586c30f1619 0x1812617c06109d2 0x2a72313c9f50c4e) (w 0xb9c31e4a9d803a 0x31a627a84ee98cf 0x1e8a635c5d90f45 0xc3c1b64c6d8baa)) (q (w 0x31c60ab81b298df 0x31ce5f488d71061 0xdfc23884430a89 0x79c50c4c7586fa) (w 0x15d638b85749433 0x1faa38bc1e71735 0x19ca5cdc74f0836 0x18042794c7786aa))) (q (q (w 0x35c18f45598ab2 0x31ee2e0867498f3 0xa1a63ec50b0ce9 0x1ab4052407380e6) (w 0x1a0634086c68d5b 0x87418082ab06d9 0x31fe1d985888d8f 0x2e84190806102ed)) (q (w 0x320e62d87b09903 0x180a642c5710c5d 0x117c50f4c8788be 0x322e07c86849913) (w 0x2aba646c16509e1 0xdbc1b98339066e 0x11361ec844c991f 0x126424f83ab1309)))) (q (q (q (w 0x324e27384669923 0x30ac3f38b410c45 0x32025a0c2e30fcf 0xec432144e989d2) (w 0xa843a04c958766 0x31a62258c68992f 0x2452066c3870199 0x81c1b98547048a)) (q (w 0x326e10383729933 0x176464ec59904d5 0xcfc18f4c9f84f2 0x17c031897e9943) (w 0x3296183863e9947 0x19ca653c7210c0d 0x17bc5a343c5878a 0x184c31e45ef86da))) (q (q (w 0x1fac1e18800968f 0x32ae32b87aa9953 0x172419e8cad8f72 0x2d365a685ef8bde) (w 0x14fe31d853f0cdd 0x17dc29f861d0861 0x18d42bf8a468a7f 0x14fe2f783670a7e)) (q (w 0x32be31a857f1899 0x32c61b585f10a95 0x32c41b885430bed 0x32bc33886370cea) (w 0x312a29fc5ef0a7e 0x263c31d861d0cce 0x1532657c53f0b7e 0x17cc62688b906d2))))) (q (q (q (q (w 0x263c65786350afe 0xda62f7853f0b7e 0x19c229fc33d0639 0x29cc2f745f3867a) (w 0x32be2e787a2989b 0x1ed43ae84a708a1 0x1aac3d887bd0f66 0x79c2208bf70f1a)) (q (w 0xda4181852903fa 0x6e430e8caf183a 0x17dc1f885cd1516 0x17bc1a686710c6a) (w 0x11465a68c4d056a 0xc0c106843b11ad 0x18d42fb8a8b06d2 0x2d342f7834d0ce2))) (q (q (w 0x114428b8c4d056a 0x2ebc070892a86d3 0x303c0b7825d063e 0x17242e6845106d2) (w 0x31341a68c1d0bde 0x193c3e74369969a 0x194c3de443b8ca6 0xd3460e84518f56)) (q (w 0x19d41b48b4d189a 0xda65a68c4d069a 0x17be0eb81d30e79 0x18763ae80fb0f61) (w 0x300c3d746358f1a 0x71c3a746ab8f72 0x22942024b4d8386 0x324427748a58516)))) (q (q (q (w 0x20b2626c45f13d2 0x20b2658c3ad076e 0x317a659c3a90762 0x159c06c800907aa) (w 0x274c644882d0c0e 0x32c41c08b2508f6 0x13bc4f48c4d12fe 0x20442e4cb588be)) (q (w 0x7c41b8485d888a 0x32e64a48498996f 0x6c2555c2cb1555 0xa7c1b14cbb803a) (w 0x32fe04087ea997b 0x330614e807b1235 0x133431f8b1d0c85 0xed40588040963b))) (q (q (w 0x25ec3a187e08163 0xb0612182c08e87 0xdc24bdc51f1409 0x17541334cc3855e) (w 0x1262088c5a70222 0x11dc26a426781b2 0x26b42d1826a998b 0x33261598370998f)) (q (w 0x6ca445c1ef1115 0x1b4c5504ccb83ea 0xcb61968a549543 0x1b7252ac2631881) (w 0x2227ec50109fa 0x1a40ca4ccd8e0e 0x334604781b2999f 0x26da669c4f70a75)))))) (q (q (q (q (q (w 0x119430349b782ae 0x335e266863e99ab 0x26f266cc42d0a95 0x336e2a585470a36) (w 0x2ffa66eca63140a 0x27d42334cdf854e 0xbec31f49f58c1a 0x107c6694ce18c2e)) (q (w 0x338e4de854a99a7 0x1512672ca050a8d 0x130c2a34ce79192 0x13144de4ce995a2) (w 0x1fea675c5470a92 0x184c33947fb8cae 0x288e17c8a2299db 0xdba5c9c1ed1725))) (q (q (w 0x263c2a54cef85f6 0x152c28f898e99e3 0x18643394cf38a92 0x7cc21e854899eb) (w 0x20fe104883e99ef 0x335a67cc8b90a8d 0x11941674cd78606 0x21b41454cfb8c06)) (q (w 0x10d621a8c5090db 0x314617182df0ce1 0x23cc5a383b71469 0x33b41db838a946b) (w 0x151a67ec8f3168e 0x10e445c4cff931e 0x33ae1028cea9a03 0x2016324864b1009)))) (q (q (q (w 0x1ef2404c6471011 0x1a740a94d0390ee 0x1a0c5b740018002 0x8742c087ba82a7) (w 0x341614e87448d3b 0xcd2683c64b0f65 0x136c4f343358d02 0x342603d88868d03)) (q (w 0x2022685c03b0181 0x191c41048098c96 0x180400748218c92 0x1614321400f8bfe) (w 0xa746844d0d8702 0x1d2420b87529a13 0x1944415496d92da 0x209a404c809101a))) (q (q (w 0x14ec29c841f094a 0x344632488109a1f 0x1f02689c2cb0f79 0xedc2694d158c92) (w 0x345e31f863d08ea 0x1d7268cc7230f19 0x2040d34b6396c6 0x347632887bc9a37)) (q (w 0x347e3de8c550f71 0x3486309824b0439 0xbcc177832f0429 0x348e14f886b06c6) (w 0x9aa692c6551021 0x31ea47cc31d11f2 0x34141b14c7b8686 0x18c2cf84549a0b))))) (q (q (q (q (w 0x28ae14f8a2a88ab 0x349e51587050889 0x34a62228705142d 0x34ae20b8b430889) (w 0x5da23fc47f01a5 0x53c4034d2d80b2 0x22744354d2f8f0e 0x13fc36e4d31888a)) (q (w 0x1a9c5d345038a06 0x34d6326880c9a67 0x1f0226ec4dd0d01 0x192c32a86511a3e) (w 0x199432f89f68d03 0x1a9c3798b228cbf 0x14e2591c7090dfe 0x66a26ecb2309ba))) (q (q (w 0x140bb4b2380d6 0x39c00441778006 0xb4c19882f69a3f 0xcc6036819685ef) (w 0x662591c3531645 0x34d21a8c0e906a2 0xd4c60e4d358cb2 0x19643d54d378b76)) (q (w 0x34ee1fc80be9a73 0x1cfa2c9c5930809 0x18fa69ec1d903c2 0x33269fc2fd0c2e) (w 0x207a066c73b0de6 0x2092414c8290c92 0x2016402880d0caa 0x203623a847d027d)))) (q (q (q (w 0x207e40f8655100d 0x65a6a0c2cb063d 0x7643bb4d43905e 0x351e07581469a8b) (w 0x3526182857b0c79 0x34326a5c1d90ef9 0x185c31e4b139626 0x18f60e0877a8c2f)) (q (w 0x29a2686c64f1049 0x1d4a534c3c3029e 0x2e9a3a9c78d0396 0x208a6a6c4f91152) (w 0x1cfa3e8c7d10cae 0x22226a7c1c10396 0x30aa444cb95114e 0x202a5cac21b0692))) (q (q (w 0x1eca411c8230caa 0xa2a6a8c7b90caa 0x1bfc347873b0b26 0x325c3ce45938e12) (w 0x354e1018370992f 0x1f3a173c2e70c09 0x19243e947cf8c9a 0x22f450147d38cae)) (q (w 0x1f044c087b89aab 0x19243d04d57923a 0x86c1614d598f36 0x80c5734d5b8432) (w 0x353c5d5874095cf 0x353e32687c09757 0x1eaa457cd35115d 0x72c3a44d359a9e))))))) (q (q (q (q (q (q (w 0x6f43c04d4f8f22 0x1cfc6a6874c9abb 0x358619c8cc89abf 0x1f826b1c2b506d9) (w 0x1d826b2c76f03be 0x1d6a6b3c1cd038e 0x1eca6b4c1cd03be 0x129c26e4d399a72)) (q (w 0x7043ac44dd81f6 0x74c3ba4d6b838e 0x206a6b5cd6b0eb6 0x12bc3f94d6d870e) (w 0x12bc39e4d6f8ec6 0x14ec6b784190eaa 0x1a6408d4d718a72 0xacc65b411b8d4e))) (q (q (w 0x1d640ee873e9ae7 0xd346b945ef8bde 0xae40fe8c329aeb 0x35e60fe83729aef) (w 0x14ec6b784171085 0x1d6a421c5330a72 0x1cf26bdc1cb03ba 0x35ee6bd8741038e)) (q (w 0x35f63f4807f0e99 0x1d243f88bf90fd9 0xdd25fcc7630fe6 0x1f4c3e74d7f8566) (w 0x2de42c284d28f9f 0x2f6a5bccb4711e6 0x34344154d818102 0x1f3c41248219042)))) (q (q (q (w 0x7f452d47cf8fa6 0x20961bf84d68fa7 0x3002415c0811721 0x358a52dc6ff0832) (w 0x1fec3e34d0d869a 0x15a455484d68f8f 0x1fee24c849f0756 0x2c525a7cb4f1855)) (q (w 0x184c1204b15869a 0x16ec3108b148483 0x9fc1614621869a 0x25362b8894c9ac7) (w 0xa2a6c1c2a11689 0x7e41ba487b90f6 0xce46bf4d858676 0x13406580009aff))) (q (q (w 0x1dbc25387fc9b0f 0x2f260418bc89b13 0x6da489c34b1225 0xfac6174d8b812a) (w 0x2c600b80b0985f 0x18823a1c2890e85 0x7944db46218436 0x31e606c8c78936f)) (q (w 0x268264cc2ff1931 0xea402a49a18a32 0x31d62378c7480ab 0x3372653c2cd194d) (w 0x7246844cdd83ee 0x33060e48cc09a13 0xc82534c1bd14d1 0x70c08d44e989d2))))) (q (q (q (q (w 0x36362a986028237 0x2732448c1ed1121 0x35c5d44d8f83ce 0x268630c89a09753) (w 0x3532312c3b10c49 0x16e40884d4d8382 0x364620c84048223 0x11a4238837f15b9)) (q (w 0x15c45a24add9256 0x364e1c183bc968b 0x9aa6cac5950aa9 0x19243a84d9784e6) (w 0x142c2a24d998eae 0x1db432b875e9b37 0x36764508bfc8ebf 0xaf62a582bd09a9))) (q (q (w 0x35ca6cfc9bb0886 0x16404e4d738672 0x26fc5d088ac9b43 0x36960e1873e9b47) (w 0x1d6a6d3c1bd174d 0x6ec3c54a099412 0xcec5bb4da98f42 0x36ae502854a96ef)) (q (w 0x369650481bb1b49 0x2b462a384c515a1 0x22064408da112dd 0x1c626d0c41b17f9) (w 0x25dc50547198836 0x142c2a449778a96 0x111c42688569417 0x1d3c6ae8796909b)))) (q (q (q (w 0x31840a34bab9756 0x1e9c4094c618a96 0x1e023d3c1f103ea 0x4743164d5d8376) (w 0x1a6442380a50c5e 0x106c5ff87250e3a 0xe0c53e411d8ae2 0x28dc4c48a288c5f)) (q (w 0xa8438c471d88be 0x29f622f84ec8e33 0x1e425ffc14d1221 0x1e643ad8741023a) (w 0x8726d6c79d0f3e 0x325c6d64daf962a 0x73c3a04dad97ee 0x28266d28a090eea))) (q (q (w 0x1e7c3cb8b450e81 0x1ff42528812968b 0xaac1b947fd904e 0x1f2c32b88109b4b) (w 0x36ce28584ec9b63 0x19d2664c34d1991 0xd3c2a483710bea 0x105c5fe45f58a42)) (q (w 0x36de17a8a669b6b 0x359e6b38d690f1d 0x283a478c1eb11e1 0x23c1094d69811e) (w 0x333e0fb8cce9b73 0x20c02d8b7d0425 0x1ad25bec1b70362 0xc9c4a04dbb82b2)))))) (q (q (q (q (q (w 0xc9418f8dbd84a2 0x5ac0b087749b7f 0x112c27a86d69b83 0x179a36bc4f309e2) (w 0x18f43c747278e4e 0x370e22c86068c7b 0x1dd26e2c1f70329 0x18f631e81d9039a)) (q (w 0xe726e3c51709dd 0xebc1ce4dc98752 0x2e1e16e8b869b97 0x37361d583af0285) (w 0xe7a476c8ed0fa9 0x37c3064dcd9b9a 0x77c39e4dcf81ba 0x75c3a34dd183c2))) (q (q (w 0x31da69ecd3d0ef6 0xf2c4c743c5878a 0x17d610085f498ef 0x291e1bd85b9148d) (w 0x370a6c5c16d1b15 0x18545164dc38c32 0x1c0b98be0945b 0x374e1e784ec97c3)) (q (w 0x2b3222ec16908b9 0x110a6eac37f07da 0x5b44184dd78c4a 0xf3c0b984f09063) (w 0x2576230895c9bb3 0x26226e9cdd30cf5 0x32e42774ddb8796 0x10844d088c89973)))) (q (q (q (w 0x4ac479852e8843 0x1fc38c452f83f6 0x37760b786b48e33 0x28da6efc1d50e79) (w 0x12c450a898908be 0xdfc22d867a9bc3 0x7440ed873e9bc7 0x379e5e380089bcb)) (q (w 0x252a6efcddf0eb1 0x9f403b494b820a 0x37ae27285449bd3 0x20b26f6c94b0011) (w 0xb1c3024bcb9796 0x1552163c63f0496 0x37c62eb8def8ba6 0x1ebc3a28cdf0f75))) (q (q (w 0x37d64cd85489be7 0x33b26fbc1ef0a8d 0x18226fcc61317a6 0x151a304c47108f6) (w 0x2db42a34dfb83ea 0x37fe1d484949bfb 0xdcc1b8830f06b1 0x38060828b3886b3)) (q (w 0x271a701c1ef19c9 0x2640db4e0582d6 0x3c2704c10d1c0f 0x382e09f814505c2) (w 0x377a13ac2750b4d 0x7424e4ddf9bca 0x1f43a24e0d8042 0x6fc39f4e0f8f5e))))) (q (q (q (q (w 0x2d343cb4e118392 0x1ed25a6cd7b0ed2 0x7343ef4a0d941a 0x7343ec4d7b9022) (w 0x2836506878c9c27 0x1e6a709ce130f29 0x6ec3c74e159af6 0x1d6270bc77b0ec2)) (q (w 0xdf42934e19838a 0x296c29d452786f6 0x1d3a52dc41900fe 0x37466e8876903b6) (w 0x386e3ec86550fbd 0x293a70ec1cd0f69 0x1e32454c4191152 0x10e42a54e1d9c3a))) (q (q (w 0x18ec2b386029c3f 0x6fc70c4567892a 0x174432487b89c33 0x388e14f8c6c9c43) (w 0x2a9a6d2c2ff1b49 0x152a712c88b0752 0x21ba713c439040a 0x18f43da486f8726)) (q (w 0x38a632c87b28c7b 0x1dfa58fc37b163d 0xb1a715c7d903b2 0x2f442aa8b490a5e) (w 0x18ec45c85790766 0x16546284e2d8c26 0x2d24297895b060e 0x1ed2297c3b317a2)))) (q (q (q (w 0x41c4d94d679ace 0x38c615a85f69c5f 0x87270fc2091c3d 0x12dc45c4e3398ca) (w 0x352e6a587d49c6b 0x1eb471bcb6306c9 0x17062e08e309c73 0x352c6b2c4171ac9)) (q (w 0x30ca6a5c5390a6a 0x7443ad4e318572 0x385e70b8e190eee 0x7540048e050e79) (w 0x271c6f24e0583a2 0x38143ac80091b82 0x2246ef4759833e 0x2f1c3ac810d036a))) (q (q (w 0x1ddc0df878c8eb3 0x106c54a49c78f5a 0x1e2c0df87e49b83 0x1fc60086ca9bcb) (w 0x8b610b822c9803 0x30da52dc3c314b5 0x296c3a3426784ce 0x24e252dc7d50fbe)) (q (w 0x5644934e0590ee 0xad615a8b0c924f 0x386619d81e71b75 0xc74190816110ed) (w 0x22b645681949c77 0x296a71ec29f1a55 0x111247ec53b11fa 0xbfc6c24a5b9136)))))))) (q (q (q (q (q (q (q (w 0x38fe43b83249b0b 0x28a2720c18106e1 0xa2a721c47108ea 0x11143da4e4597ee) (w 0x2c441258ca49c8f 0x152a652c47108f6 0x246a724c43903e6 0x1832725c07d054e)) (q (w 0x7643ef4e4d84ce 0x37043a24e4f8f0a 0x37067128e4916c6 0x1b2c6f98e271c6d) (w 0x2e9c351869f123a 0xa7c6e0878d0102 0x1eec45c8e350ae2 0x1efc3bb87b70f5a))) (q (q (w 0x1e8c3d7851d0f66 0x35442e885c90baa 0x38943ac4dc18c72 0x7543a047598372) (w 0x38443ac8e518eea 0x22e471a854b137a 0x6e431c85190a3a 0x1d6669c8dc10f5a)) (q (w 0x38f2507c107141d 0x1ed43db87bb0ae2 0x1e8c2e487af0f7e 0x35442e884f50baa) (w 0x6c271ec7591b83 0x1d3c08382591592 0x1e040e881d50ed2 0x38f431e8d450372)))) (q (q (q (w 0x1d663d687591c52 0x1db2564c5711a55 0x370240cc81910a6 0x351631c87590a42) (w 0x35140dc8dbb1c39 0x1d642908d39068a 0x20623acc7ad0c72 0x206640f8655082e)) (q (w 0x2afa40fcbf90fd5 0x2d3c5864bf984a2 0x1d9a586c33d1856 0x26ca3b3c76d0caa) (w 0x7d471289a7934e 0x1bf429f4d4586f6 0x17f42f946fd867a 0x37062d185950a7e))) (q (q (w 0x1e343dd89110e89 0x5dc087849d0706 0x39342318bd90292 0x172419e8a090f5e) (w 0x32042d349119b82 0xdc41618d6304be 0x351448882071932 0xcf445c8e351c3e)) (q (w 0x35446e085c90baa 0x244631c8d390eb2 0x1da43d3811d0e9d 0x7c40dc880f1026) (w 0x210c4b68908823b 0x1e9c08e88148f4f 0x1ebc61381f10372 0x2f640d4849d0706))))) (q (q (q (q (w 0x26cc26b81f11452 0x4762e485d5067a 0xcf408e81ed14e9 0x118c2ff86fc823b) (w 0x1e045d387968dfb 0x1a3444d85391002 0x6e45fb828b0d82 0x310c1b782970572)) (q (w 0x28a425084d7117a 0x97c10e811d0dfa 0xfac30785a704a2 0x2c7c294893b07ee) (w 0x370455589111552 0x35442e885d50f46 0x1d6469c833d09ea 0x260c2b6411d8c72))) (q (q (w 0x1fec133810f076e 0x2e6418f85fd0bfe 0x2c3430d89b30302 0x172c1c88521067a) (w 0x22f41398e3a8dfb 0x7e4501886f06e2 0xe2c70c85250dfa 0x2dd420346fd867a)) (q (w 0x1ed46b886ff0e76 0xe0c3d3cbf70f5e 0x292c001810f093a 0x26cc0dc8e4d0bfe) (w 0x1e8c2aa8aab067a 0x15743db47fb8b9e 0x1a3c4238633051e 0x35c438487011046)))) (q (q (q (w 0xbac5fb87b50f4e 0x170410e82bb1886 0x1fec250882f076e 0x6e41c585cf0f46) (w 0x2afc1288b9903fa 0x2aac4d98181063e 0x386437e833d0aaa 0x1d6469c811d0a42)) (q (w 0x1ed22aec4f50c72 0xbac3d987bf1032 0x15742ee82911886 0x6e40c08abf0f5e) (w 0x2aac290833d1366 0x1d6408e86fd0aaa 0x368a2aecd390c72 0x21bc1b888bd04e6))) (q (q (w 0x170619e81f91406 0x1bfc3168d711789 0x1efc350869f108e 0x183c07a8dad1a36) (w 0x99c3018c910942 0x7f418f8bd90f5e 0x2aac4d981b90302 0x17542e48dc10f46)) (q (w 0xe2c2e0855d0ba2 0x47429285211c32 0x34e43ac833d09ea 0x12e4716411d8c72) (w 0x6c46dc81b683fb 0x15761218a3484cf 0x204c3a78a690f2d 0x170640087811022)))))) (q (q (q (q (q (w 0x22a46978cdf1c35 0x15bc14a80791abe 0x386a120cb470482 0x247412082eb06c2) (w 0x1e3438487030da6 0x18f42e0896d1a96 0x2d1a120c7af0aba 0x90406388610492)) (q (w 0x874133820f0aba 0xfe425084c114ba 0xc9c1a1831507e2 0x24ec5e68529133e) (w 0x26c45548b010c06 0x13d42e785d90aaa 0x7f458f86131a72 0x84a120c639023a))) (q (q (w 0x2df40d880090112 0x2f341638a5d036e 0x172c5828e430c06 0x47469c8b1f0c26) (w 0x11d465242678c72 0x92454080c08dfb 0x159410e8b470582 0x6dc5be8a3e8eb3)) (q (w 0x1d643018bcd14ba 0xd0c19f821317a6 0x1f623d3c6131276 0x17bc4b689cb11fa) (w 0x300448f47fb8e86 0x1d3c5cd8ca91ba2 0x1fec40887db1026 0x18ec17584a10f5e)))) (q (q (q (w 0x184c2b28759168e 0x6c23acc5dd0f46 0x180c5e682c714ba 0x99c2ee87a70eb2) (w 0xc9c12084f5194e 0x184c49d8343067e 0x1bf429483f907e2 0x18e408e81fd1a72)) (q (w 0x16046238b4684cf 0x1fec2e04581843a 0xb0412487af018e 0x15ec1258b470942) (w 0x177410787a30c26 0xfe4133858115c6 0x19b419f834307e2 0x1bf449d8529064e))) (q (q (w 0x7f43098d3909ea 0x9061208639023a 0x390c133cadf1275 0x18e408e86131a72) (w 0x11c41334581963e 0x92c17e85810ace 0x7f412084c111e6 0x18e408e86131a72)) (q (w 0x18ec125852e83fb 0x184c25c88b911e6 0x90631c811d03fa 0x17bc4e58d2b0fc1) (w 0x12843d787430f6a 0x6ac0448e3e84cf 0x14be06389e50106 0x13d42b7824d04ce))))) (q (q (q (q (w 0x1eb22c0c3f907e2 0x1d0c3da85ef1396 0x14bc25083270f46 0x168c2c08b470492) (w 0x1e8c27a85c90aba 0xfe41f883270baa 0x87412584c10a52 0x390c49d833f0686)) (q (w 0x34e412085d1163e 0x18e430981fd12b6 0x2184133452f823a 0x34cc3c742678ade) (w 0x272c38487d90ef6 0x1d0c5fb87b51a96 0x99c5a38249018e 0x18f410785c90aba))) (q (q (w 0x92c25084c10a5e 0xd0c1f883f9043a 0x24ec2948327067e 0x1e8c1208b1f1c86) (w 0x184c69c84f50baa 0x18e408e81fd0ba2 0x5dc0878bd083fb 0x159a120c1f51172)) (q (w 0x2c7c49d899f08e2 0x2afc5d083710482 0xc0c6d78c3b169e 0x23cc31d824b05f6) (w 0xcf42f983f715da 0x184c69c81fd06d2 0x22b20fec639023a 0x2f4443781250256)))) (q (q (q (w 0xa1435282c7059a 0x15fc67e8c2b0aaa 0xd14576863b0af2 0x25f410e42418c26) (w 0x9044ad85bb0b3a 0x184c2928cfd13ba 0x2afa120c3450716 0x36bc61d8b4f1c82)) (q (w 0x18ec2bf824105f6 0xe2c5768cfd13ba 0x148c29083450096 0x47430981fd0a4a) (w 0x32f2025c6391a72 0x3844728411d906e 0x116022802883fb 0xef2120c1a30f19))) (q (q (w 0x297a010c021002e 0x184c28c850b160a 0x18ec2bf88b884cf 0x99e30982670972) (w 0x310c19e82fb1241 0x96c5398c42858f 0x1f40d342c7858e 0x101a2b3c6a70a5f)) (q (w 0x12b436e45818c5e 0x95445244ab8956 0x1cec20342558786 0xfb41c044ad8d96) (w 0x17be04084068b83 0x69a317cbd10b11 0x1d6603d86fd90da 0x1e9e34f86ff0a79))))))) (q (q (q (q (q (q (w 0x2efa3fdcd1b082e 0x32c02680130466 0x69c0d2828d0516 0x206616986a70d1e) (w 0x32c009804d0d09 0x346c0d2828d0516 0x1a16040869f10a2 0x6c241bc9070a75)) (q (w 0xd8a421c15903ca 0x206636983651032 0x3dc08f80c90345 0x218645e83748193) (w 0x21b60cb882f028d 0x21be09f882f018d 0x6720c4c189017d 0x1b0c09f48a98172))) (q (q (w 0x5ac5b248ad8a8e 0x24464db896691fb 0x20264108acf1011 0x20860348157032d) (w 0x211c365871f1339 0x1c7e17a86a10d3e 0x1a7c42386cb1509 0x242429e49b78d42)) (q (w 0xccc65e4909882e 0x20ce150883293bb 0x10124f2c16f09e1 0x174c61746e78dce) (w 0x24044954a35881a 0x2ecc5da822c9203 0x9ec14080c6845b 0x20761c3881c947f)))) (q (q (q (w 0x68a52ec97d1241 0x2e1c1674a5f8c6a 0x9ac0318be094eb 0x2b7e5b187ac950b) (w 0x1522580c51d1679 0x279a586c1f3137a 0x2c1c278844b0292 0x7fc2a34b6587da)) (q (w 0x392467c4b758a42 0x159c3774b7d83e6 0x2e9e078813e8acf 0x2ed629081e90a8d) (w 0x15dc5dfcc5f0c75 0x2f164518cf88aef 0x2f362df85b70cf5 0x27e24a8c47312a1))) (q (q (w 0x13b45d683bf0292 0x2f4e0408cae97a3 0x692134ca8504d1 0x235c22e4a8580f6) (w 0x1b6c3c0445d8702 0x19ba3e5c7db0f96 0x17343d74bd9979a 0x300627a853a97c3)) (q (w 0x872617c29f1529 0x7144f64af995f2 0x8cc03285b4988f 0x28c2f282d3065e) (w 0x27744358363051a 0x1b4c34786990e36 0x1960ea86ef0e76 0x8ce045802f0189))))) (q (q (q (q (w 0x23ba198c51f0661 0x2db45684c5f82aa 0xb8c1844c8198c6 0x2ac6a14ca58c6e) (w 0x2407381969953 0x33f623e80f099f3 0x2e9e1be83b1174d 0x2512633c2df18cd)) (q (w 0x185a697c26b14ca 0x163c419461785f6 0x1afc6a1c5e51a67 0x351615086a3123a) (w 0xa7c43580810d75 0x352e00f822e8d77 0x22da6afcaf111e5 0x5bc4614d7183de))) (q (q (w 0x13de27b84449187 0x389a6d1c41f0a75 0x33ac45c8dad8996 0x22f41018d609b5f) (w 0x9fc60e8a5c9b73 0x105c29e4dc184e6 0x368c22985e49ba3 0x16a42f94453883e)) (q (w 0xb7436387e69c23 0x30aa363c25b1856 0x19c270dc21b0c3e 0x15ca712c33f136a) (w 0x7ec6404237846e 0x320602380008ae7 0x25f449985b70dc1 0x373c64946e198a2)))) (q (q (q (w 0x119a649c31f0c1a 0x37e23884e701be 0x172458282e711f1 0x1eb2173c2cb0436) (w 0x266c2a34df39be6 0x38a603c81a49c4f 0x1eda716c9670361 0xb424a7c7bf129e)) (q (w 0xdba71dc46108be 0x1ed249ac371126a 0x2cd271ec7450396 0x19443dc87bd04c6) (w 0x193c3dc4e3f8caa 0x390e3e481b09c83 0x113c2018aad0dc9 0x1bcc066848506ee))) (q (q (w 0x1bfc32c86570e76 0x266a066c3870a7a 0x18d448d4377886e 0x12dc6f0440395be) (w 0x13b40ba84ee886f 0x16ec5ab8b1482eb 0x1e140df87de889f 0x23f41328992955b)) (q (w 0x2d5e3d484ee9327 0x37864d28ad91ab5 0x1da345c68b1455 0x393606280c700a6) (w 0x24aa373c6e70bc9 0x1c8600381710e42 0x50a345c68b1979 0x7dc61f4e51806e)))))) (q (q (q (q (q (w 0x26be4d7843e987f 0x2702729c6530f55 0x24cc49a4e5583d2 0xd1419081e71432) (w 0x34743d94e5782b2 0x396640c87089a3b 0x396e040829f088a 0x397629081fb0a91)) (q (w 0x397e1a281590641 0x398612c88fb19a1 0x34b2731c6510f65 0xb5c49a4d2d81ba) (w 0xee44c24e6586de 0x21ea4c2c13d0282 0x36fc18e814904a2 0xf2620983c89ccf))) (q (q (w 0x524193811d0349 0x47614f8dbf1cce 0x104e26284cb1429 0x1e4a520c3451481) (w 0x105c429479384ca 0x36fe42d81a290a7 0x622733c4751275 0x2ec45441898302)) (q (w 0x39a604084089153 0xa7403d88c5123d 0x10442a8855e918b 0x22843888407082a) (w 0x1c465b88d1c8aa3 0x1e5c3fb8bdb0ed1 0x71c3b547f7901e 0x1daa735c799101e)))) (q (q (q (w 0x1e643fc880f09ba 0xa7c4c0476b9006 0x298c0ff8cfe8ff3 0xfbc2d9480396da) (w 0x30413b826a8b67 0x14741a18bf084ef 0x33fe6c4881297e3 0x1a9c1b18d1b0f1d)) (q (w 0x2e6c4094d898da6 0x68c3ce4e6d92da 0x39be36986a710d6 0x101a738c5cb0f75) (w 0x23246794e738836 0xabc1b94e758f5e 0x2cd43de4e778412 0x12462488bf4966b))) (q (q (w 0x121273cc5db0f45 0x26743b04e7b8896 0x211c36583610fc6 0x1f5a4cec6a10d3e) (w 0x1f5e3c7876114de 0x39bc537c1a30f1d 0x212c4354e6f8d4e 0x286e10d8a1a9097)) (q (w 0x47273ec4a510ad 0x175c3904e7f8102 0x3a0e25285389d03 0x3202742c0811031) (w 0x28c06580ff02fa 0x5f6527807d0a5e 0x2eb2640ce410f79 0x39ea743c37d08ae))))) (q (q (q (q (w 0x195c3ef4e7b870e 0x142c2a347c38f86 0x5ec0004e8983de 0x47c18980490016) (w 0xd840d380c90242 0x1bec36986a70d36 0x3ec0e289e7090e 0x2e2bc88d68003)) (q (w 0x22840d28a910811 0x121437d86f70d4e 0x15140968a0a8093 0x112c33d40c98a16) (w 0x9645e4800881f7 0x1de432b878482f7 0x5ee383817a8627 0x9aa32bc3451589))) (q (q (w 0xc943a78083011e 0x1f6c0b781d50366 0x6e419e83430c7a 0x332447c408f8f02) (w 0x37745d5863d1986 0x282c32b808f0def 0x22544ab408f8372 0x16c00e8a650012)) (q (w 0x5bc19281b10366 0x6e419e83430c7a 0x1bde0dc86f68c7b 0x23c29986570c7a) (w 0x6f43a3408f995a 0x7f60fe877b0f1e 0x142c4618e1719d6 0x195c0dc833d0c7a)))) (q (q (q (w 0x19d430c8b3e8c7b 0x1bdc28589c113b6 0x6e464086570c7a 0x393a047ccad011e) (w 0x200231ece2b0caa 0x195470a46f79a4a 0x14cc31e8a411c26 0x1d4231ec08f195a)) (q (w 0x7243bcc76d1b5e 0x32b4520879b038a 0x7440ea87788ef7 0x1bdc3ef877b0f0a) (w 0x1d323bcc08f0c7a 0x7440ea87671b5e 0x8ca3bdc7d90efe 0x1d344de88f9055a))) (q (q (w 0x57413c8c3b0ece 0x7140e4861b0c32 0x1e54339831f063a 0xd1452085210cea) (w 0x1de432a87d90ef6 0x6e4640863d0dee 0x23e0478cad0622 0x365c49a82b115b1)) (q (w 0x14fc1b8831f00be 0x32b40dc808f067a 0x23e46618a08811f 0x9cc0b2816f05f2) (w 0xdc418f831d126a 0x33420aec1b906de 0x35643a8823382de 0xbfc3b681bb039e)))))))))) (q (q (q (q (q (q (w 0x20140dc8785043a 0xab619d8339066e 0x73c6d482330ead 0x19243c588e70ee6) (w 0x6e43628373055a 0xcec19c8337100a 0xab65e489388467 0x36a43ab863d82de)) (q (w 0x1e2c4738773039e 0x1d42362c33b0372 0x6ec0e78d590c7a 0x1e1410e82ff0eda) (w 0x20140dc86c50c92 0xcec19c8337011e 0x24dc665463d995a 0x3564362c16f064a))) (q (q (w 0x1d440eb81bd1022 0x20143c2821d0572 0x1e8237bccad011e 0x75c0de88170d8a) (w 0x1e2c10e82b90eae 0x18f41b986f70c92 0xcdc19c833b0466 0x32b404788050372)) (q (w 0x32b4047880502ba 0x5bc73082ac82bb 0x7543d087730eae 0x8ce0dc81bf03a2) (w 0x16c00e89570011 0x27340d88a650136 0x1dcc66e8756855b 0x7340e281c9102e)))) (q (q (q (w 0xd0419282ad1ab2 0x1f94119878b02ca 0x23c4028cad0372 0x1ae46bd423382ba) (w 0xd0419282ad1ab2 0x201465681b902ca 0x5741198649011e 0x1db40bd8750855b)) (q (w 0x6fc0e881d51ab2 0x19243ef82ad0f0a 0x23c40281b90466 0x184c30141bf82ba) (w 0xab62e782e68467 0x20c2173c37f1341 0x79441043418a12 0x18f60f18c5e83cb))) (q (q (w 0x3752198c1ff0661 0x24646e946c587ee 0x1d460e488c48def 0x28b2088c3cd0221) (w 0x86c370476786fa 0x1db61da8ba68dc3 0x104a3b9c27b1b81 0x71c26e4413899a)) (q (w 0x18263048c9289bb 0x264a3bcc37d135d 0x73472d477b800e 0x1dae735876a8eff) (w 0x1b1a3c2c3f716c9 0x27244fd46c784c6 0x1e5646b8bd08f17 0x175c012849119b1))))) (q (q (q (q (w 0x24420681f3036a 0x7247254491885a 0x10de25c84368fb3 0xc7a3bcc37f0ef1) (w 0x2ab23efccad037e 0x1f7c0b28de50c92 0x6fc40289fb1ab2 0x23e656808f02ba)) (q (w 0x6920aec4bb1911 0x6fe03d829d1082 0x1ee23efc4c11911 0x2d5c18f47e59a2a) (w 0x1d6614e87589043 0x205a418c1051811 0x26c464048419a22 0x93c1bd8586912b))) (q (q (w 0x27942ed829107ba 0x19ac10e85d90b9e 0xc2c44a82610686 0xc7c19e83251942) (w 0x6dc00c80230fca 0x225466386a4912b 0x1f9418f83431902 0x27d244ac32504c2)) (q (w 0x12040898895135a 0x183244ac1b71902 0x225406d85d90aaa 0x1eca44acc81036e) (w 0xc9413080091c7e 0x2314460892a918b 0x320444a809b012e 0x354204bc32504c2)))) (q (q (q (w 0x34ba04bc09702de 0x5bc4fd83250686 0x12043f280971aa2 0x26e25286d6812f) (w 0x225626c87e30d5e 0x1b2c37988db090d 0x112c47988951a0a 0x7bc0f5812d0256)) (q (w 0x6cc5b884f101ea 0x2af45328063036e 0x196c0478c810f46 0xd0c19380970902) (w 0xc943f289fb067a 0x1194480489582de 0x98441880090202 0x32040b78325112a))) (q (q (w 0x15ec2aa4097812e 0x25e04b8d509063 0x121a44ac15b1249 0x25c65648c18e56) (w 0x186c1588b94812f 0xdc4139893511f2 0x3204656833d0a7e 0x37c30348c58fca)) (q (w 0x239e19e831f12f2 0x208c480c4a50e59 0x1ed401683bd11ae 0x81c101813b0272) (w 0x175c2b28569061e 0x310c17585d911f2 0x184c30788c5011e 0x239c58284f50aaa)))))) (q (q (q (w 0x1f9419e8c810902 0x4ee4748d968273 0x4ec09c8c9f14d5 0xcf418f805f0aaa) (w 0x1204473861b0a7e 0xa209cc7e51902 0x22f4124839b0142 0x89c2e28c4306f6)) (q (w 0x173c2ed88e90526 0x9e461d8c9f11f2 0x18246e78a6b0012 0xc7c02f80970272) (w 0x239c30d853f067a 0x4e664087e50902 0x4ee3da89010f7d 0x209cc1391959))) (q (q (w 0x39fc3d740018952 0x1e34113c7ad0f76 0x26b458285d70f46 0xfdc60e44a98d4a) (w 0x15e457183810ce6 0x1552462c6130af6 0x32043df86a50952 0x4e404b87e5011e)) (w 0x4a9995a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,299608693548106155414811566105),(5,9335174025712856965339),(6,1188999232510689289),(7,1121529913650340019),(8,827042477460455760500823244872),(16,8560262142083443318919),(22,1080987069898670224),(30,954875282531164297),(34,4056972195766900522854823616430215),(36,36558211949692130297102936116520280078),(37,1094496220117393614),(40,20771479608897131179524977966769889294),(42,497712046973484638866670493838),(50,55663714498246034059790665755568250894),(57,4787153802823830210221431613161610),(58,544755278406032920444406988938),(70,113809252556943),(71,15704932385),(75,128654807130199),(77,542278793643029262768745480214),(79,927837191354318991),(80,117658348617879),(88,114910240563337),(100,9335065931623674618007),(102,18943588268311194510422012578471608343),(103,534854176828936409132123234440),(105,116560246309013),(111,121510397894811),(125,8634067138824441004115),(136,76473229078273864857125019),(138,1089973925906169995),(141,1072082975572320985181528924174),(142,463043376060961994285355622414),(156,128655813918807),(157,74961665479920170859692064),(168,10551947470165694996494),(169,19646963250823611354791942),(174,8966131050149953347719),(175,1094495670428213395),(177,8966104026352293486731),(186,66499000698567076326113426),(187,981871590655615111),(189,986376289995923601),(190,3189376805560668810597961951418559369624936465),(196,66800826086393288456257672),(208,2089306092920087586909012038434833),(223,19647258389713345988214801),(242,8117283551094550700171),(254,864778000343892001),(266,222104838832168),(273,31131758528153741401669642),(275,594273485621084680648552349727),(278,5111642646223656232253288860467334),(281,1139547611231699154),(282,1121502422637977753),(283,33853797224871843798065196),(288,1288116356994252822),(293,136905573990569),(298,264946674421302480245042307086),(300,87421443252359),(307,9335174031211086225629),(308,73148646149317538956542123),(314,8707921672961711906989),(315,4746598883509989897574609851596936),(337,1842034374364004401),(338,123624471480745503006031904),(342,133606837543093),(346,9150670534185556746392),(347,132503232192657),(350,74961702814824861019668632),(352,8855301948225745174700),(354,1080969475564880016),(355,76473745659151227903410351),(362,7626493056676983223126425174900808),(371,9335147007963584798933),(379,37783359374302366711218200),(389,136352328261784),(391,136351858401432),(393,128655343976476),(396,55616823422433217888854151),(406,1842040971433844776),(408,8301958157414907936913),(410,37478951172067865624117276),(416,1013430326440222859),(424,76472675473257231524511897),(428,623996740321928744308330168472),(429,7600923336362504347663),(436,139104932995265),(443,1085491220087267537),(444,216059672625224),(453,139103053611165),(454,8966104026902922125513),(458,1040450275608510671),(480,27506272503543844001349638),(482,76473561092630749182853276),(484,817074581993870206836018864138),(488,1058469622188712090),(513,41210408780404306781052505768040062990),(517,8302007728900404797600),(521,9335142501614574313625),(528,76473524289237686672826575),(529,116562259992721),(532,1589837196700614712),(536,132506252378321),(538,132505379938449),(539,9335110970919221928151),(541,15704998003),(546,12987016787981905813536),(547,13577348635934797389872),(550,1058466323049701515),(551,626471110792823555704424341674),(552,1982650),(553,61151627840742612990354422816785563665),(554,130305953980587),(558,9335038901779036364947),(565,133055739748507),(575,134702188167317),(582,16912736411),(584,1013423729169129617),(596,128654806810711),(597,1837521980254421017),(598,1445699466153213966),(622,436899197472727065),(628,66800641758581733673123996),(635,106390084321065885076414496),(637,1135030266030686301),(638,1837537373954220104),(641,1837521980522823709),(648,121510733349021),(650,2064475),(659,1135030266232520905),(661,1135030266232520860),(662,12987016787981636993041),(663,10551893412126692392977),(671,1139516821147631786),(680,70617549733243196238719853234009718798),(683,9335142501614171562171),(684,8634098664021563957402),(686,76473745663680668939722921),(688,36573843430029008950460454),(691,12359674331350228451345),(697,132506251927705),(698,36271648864101102147436584),(699,75264635367604908268863694),(704,100953275899579284265820174),(713,106691651544554202632413198),(728,131955220553809),(729,111611974221965),(730,37480722275684918531293224),(734,131945757810735),(736,130306356633800),(737,626469297367281724702267654317),(739,76170997623370205348618379),(751,34156139369260888915304480),(759,12322785372643577421855),(761,1139544861982597307),(762,1139539363686260893),(772,73450582465323217091780786),(773,1099002567986659442),(776,13208413754460270772294),(779,1121529913448865973),(782,117657944973335),(784,9335169527061300125869),(786,1135044011537080521),(787,9298276039463032750258),(791,8855486620552029077654),(794,117658348617751),(796,2064602),(798,87421711753363),(800,1121530463204868153),(811,1139531114798792861),(814,309521583996816496009782427728),(815,37783396393906147640672288),(827,76473708738656327737770163),(828,9335151509361906786461),(829,8634067138824709456076),(830,216055242899462),(831,1747432393037717551),(832,16711999579),(833,222652312666118),(834,124836680667673518697349151),(835,224853617901608),(836,12987070831177165439005),(837,279807093454649707523289243680),(838,3514655),(839,3547439),(841,3350797),(842,3481873),(843,3514641),(844,3547409),(845,3547417),(846,1121524412400894064),(847,3383583),(850,1139547611231699122),(851,3547423),(852,3186983),(853,12323478996806590398478),(854,111526358554691710335696904),(855,8154325639884241059904),(856,3318087),(857,788217906391629963),(858,846779545021571226),(859,3350823),(860,1013430323420307610),(861,279798327561762288056119066655),(863,3481903),(865,121508115734677),(866,1090001416650145997),(867,5132048865245557208181454417551531),(868,136355885244595),(873,3547457),(874,1013428677374484683),(875,542278793642921171429886263318),(876,7464483870335431241857682461565031),(877,11806208973589243494429),(878,224306009833544),(880,9335137971623983227054),(881,1013428127618662560),(883,34156139261164601313984526),(885,1080959577744744497),(886,3514703),(888,116008611299462),(889,3383639),(890,14508844000472858901004302),(891,1053963273782313099),(892,3514711),(894,14508844018487257410486286),(898,3023201),(899,986376289995923603),(901,101716839465128),(902,2941281),(903,3449191),(904,1089986572102099103),(906,106115557032093),(907,869295895300268189),(908,37783101309046414865981457),(910,601709891971112877298493800648),(911,710654055225011278907630157849),(912,8634062628076712738963),(913,113252852031503),(915,34155991763778153507848224),(916,1950094376806252576),(917,849303339624973870246088081440),(918,36574286124867380446691360),(919,1013431426891849943),(923,34156139261156903793066016),(924,132504104632497),(925,3383631),(929,1080969473349263407),(936,2398328957002448101393),(937,8855148803294063501345),(940,19646778751849431402987537),(943,128655343943704),(946,1117015867252736089),(947,75264598469620858474914005),(949,69521499751088576540115046),(950,517519691585273118271856623762),(953,9335174000421002158253),(956,8855410050012112601245),(957,8929282580402863816843),(959,34155733486838174628306975),(962,586849774873455586068528357398),(965,38884361254312894623451035647209627790),(969,1058449279075737739),(970,5131991910937064201547978931167246),(978,1139544862318100653),(979,1292586425275514912),(980,136355885326525),(993,128655746875456),(995,128657223270486),(996,87421711769734),(997,792349332072929274772731658272),(999,16913350842),(1000,136355146842232),(1001,106114483200145),(1003,4340911071914721138088384624066586),(1004,34155069282441684479819793),(1007,9187573043827760636039),(1010,2064618),(1011,626472622208523650349258932396),(1019,38219848668453644312419545032318779406),(1020,111225787599529898595065903),(1021,279803768576604364068803043350),(1022,9150666047630171045977),(1025,1121520015696437393),(1026,16913350874),(1028,1135040162105573581),(1030,8154420235271450837128),(1036,130868618266211813188427790),(1038,9150620954450769600583),(1039,5030631862445970944682165109637176),(1040,74962440707106906177945754),(1041,136355147104376),(1042,9150593986187239162008),(1044,138554573144176),(1045,279803768576604378913216659487),(1046,1094495120471548102),(1047,14832836817),(1048,1121524965713928361),(1049,11142342353119804121105),(1050,3383655),(1051,1508759207657734176),(1052,126451958292585),(1053,9150621011627119288416),(1054,69518842983037269615321177),(1055,1013430876330533009),(1056,138554170409056),(1057,842260552030011537),(1058,1292568830941724704),(1059,3449209),(1060,3088705),(1061,299616552525263421529146122272),(1062,36574286196933771584536624),(1063,119311441690777),(1064,3383599),(1065,299615645461932311582263738393),(1066,36574286124865180886564896),(1067,13872496542763753201752),(1068,83022926962826),(1069,2892063),(1070,279803768724178316658479456278),(1071,869297544366366874),(1072,7121289985950399856793),(1073,8855148803293056737310),(1074,1058466873409683663),(1075,119311240405195),(1076,1508768004556062768),(1077,11806425149669892284448),(1078,4239479217460481894408915371786376),(1079,4482848325663525781442146834940040),(1080,15705260218),(1081,842260551761551502),(1082,1020099166546597742856454406176),(1083,1094477525801844870),(1084,34156139369264188121284678),(1085,14508844018487257410519054),(1086,102266997989522),(1087,139104596893867),(1088,557135284479358203315394576518),(1089,1013430877135569050),(1090,1139547611231568050),(1091,19647258394216945615552526),(1092,1139516819335487633),(1093,1013424278857834649),(1094,842269349062525062),(1095,1085491219751624864),(1096,968380033428299918),(1097,720663361889706070),(1098,986375740105891990),(1099,716152614698401838),(1100,64987179116067311202762888),(1101,3514721),(1102,2892097),(1103,1445708812874547232),(1104,3481935),(1105,1085491219751575712),(1106,24181431311148993462222862),(1107,139101174472872),(1108,66498631664601462463430801),(1109,1013431426891784399),(1110,557138306314228841378277933192),(1111,16913219770),(1112,1139534415615631567),(1113,1139534415280070816),(1114,1013430876666159264),(1115,1139534414675706009),(1116,139103322218696),(1117,1139531664957218976),(1118,106115288629401),(1119,1139531116141191322),(1120,42041297796418856933272514776873041942),(1121,9335065931622265389215),(1122,76473745663676820716421307),(1123,113810124980367),(1124,123709286916303),(1125,1013430876330262681),(1126,1445722008624758840),(1127,3449175),(1128,2810143),(1129,26599578080260235488083990),(1130,1139516820342284448),(1131,139103053766856),(1132,136345952133207),(1133,136354475982937),(1134,76473745663681217957617864),(1135,869298644482138287),(1136,932333094467485835),(1137,932347937941610635),(1138,1013397887357255758),(1139,76473561196225635710099634),(1140,106114953126063),(1141,842260551895761030),(1142,8486466157489234174016),(1143,720663361889706131),(1144,842260551761551505),(1145,1139547611231617208),(1146,869297544769192109),(1147,1139516821147631770),(1148,8633923006042299809964),(1149,102815008776326),(1150,1058448728715944075),(1151,986391133402873998),(1152,36574286124867380379582496),(1153,19647258394225192422604814),(1154,986406526632845459),(1155,2892111),(1156,34155733468823776454246414),(1157,1013431426219999344),(1158,1139547611231748312),(1159,2744607),(1160,716158662683582609),(1161,1085473624679514269),(1162,66801121396443998319747208),(1163,26599578080260235488075790),(1165,19647110820264355939139598),(1166,3481969),(1167,11806208971939372072977),(1168,1089974476467503274),(1169,34156139369243293977493518),(1171,968376734893449369),(1172,136352328261805),(1173,8634062630277010899082),(1174,126456253759655),(1175,7932816108707785031814),(1176,118208171532426),(1177,102816753819802),(1178,869298094256513184),(1180,8633918497494601515146),(1181,76473561110659443088392348),(1182,32340684347767820887670790),(1183,4464548965583463874585),(1184,19647258394225192691040270),(1185,117657945956491),(1186,7895922620561037049995),(1187,990912328639144095),(1188,85222285721734),(1189,932333094467477639),(1190,111225640025575111036100625),(1191,13873068562588591915064),(1192,9335137998014611366099),(1193,1139531116342493384),(1194,986406529451647123),(1196,1117027414004408500),(1197,1139547611231772898),(1198,990912328974688403),(1199,9335169527061367455956),(1200,103916332540050),(1201,134706416214162),(1202,716156463526002822),(1203,87421443301514),(1204,139102985756733),(1205,986391134678106271),(1206,1080977169931051089),(1207,1013416029702013078),(1208,1013430327178813600),(1209,1085491220020134095),(1210,1058466323049865370),(1211,557135888315051691075982991500),(1212,1139544860908855483),(1213,1013431426757140633),(1214,102816753819818),(1215,1094495120404332698),(1216,13577366650333239574576),(1217,118211594215559),(1218,66800678634040638034854036),(1219,134704738697416),(1220,123709622509772),(1221,968389382498336903),(1222,1013430876397363357),(1223,136904298930380),(1224,133053592002706),(1226,1089973925570625682),(1227,1090000867967975594),(1228,1013431426354913487),(1229,123709890977992),(1230,5821665632541562634455208732065824),(1231,9187577558973267247304),(1233,9335151511563212128460),(1234,106115020226720),(1235,614090802156015478950530842768),(1236,869296994677686418),(1237,15436898479),(1238,1859759),(1241,9150454358654194024600),(1242,134702725243050),(1243,710654055225011279457386168352),(1244,123709555318944),(1245,9150598488137598763160),(1246,123709286916241),(1247,869297544030929050),(1248,123709823721632),(1249,139104060383445),(1250,990912329109119178),(1251,105563720744993),(1253,29319845722916825407553568),(1254,986376289995956366),(1255,1094495120471548054),(1256,1139539913039519898),(1257,133605831188693),(1258,1094498968963555482),(1259,1013412731167121555),(1260,12986944727638752886809),(1261,1139544861244612796),(1262,96718677764131256539545629),(1263,118211594494102),(1264,79167991570447),(1265,95667175546895),(1266,990912328102273183),(1267,26599578134303431016529942),(1268,120410617782426),(1269,6973675491067398676618),(1270,10551929440923711389721),(1271,1013430876196315281),(1272,130304812941480),(1273,11806479192865420607517),(1275,36574286084320138514333728),(1276,24181431311140196295327758),(1277,986391685037965471),(1278,986391685037965342),(1279,34155733486843123370377230),(1280,29319698144468883111936022),(1281,869297544769020057),(1282,123709622419609),(1283,10551803340134145040406),(1284,711654513233231905),(1286,123158188507169),(1287,968361341327909006),(1288,1589814654229102662),(1289,29319698112943136233275424),(1290,76473708765686172778922184),(1291,13577312604388730871887),(1292,1139516820946149533),(1293,1139543759182471338),(1294,87421510336545),(1295,118761685926023),(1296,8966135553747701547142),(1297,1013416031648391321),(1298,7969714103204348854407),(1299,62870636635062723996123271),(1300,8486475169637500305608),(1301,111225344855148633803726895),(1303,1121520017039089872),(1304,995415378779332754),(1305,1139547611231781084),(1306,8154397743114857177230),(1307,1058469622188753101),(1308,1058466873409683661),(1309,9298276039463033012434),(1310,1013428677173059743),(1311,7674696810111240904840),(1312,1139513522008613021),(1313,1139544312227045589),(1314,806232304901111955),(1315,1139544861915750605),(1316,100949475365906288218857546),(1317,9335151508261589835914),(1318,98416425255046),(1319,10551893412126692425745),(1320,9298172442926029996188),(1321,23879015370781403396653070),(1322,9335110967618539217053),(1323,9187573055923462873301),(1324,8117288055794293702795),(1325,15827815375333176762400),(1326,1089974476467544234),(1327,86446092020561839835570202),(1328,544757696257681158551681302668),(1329,123708816728209),(1331,299615645461891771489036132384),(1332,34156102417216046910119953),(1333,1139540462862344379),(1334,1040449724778430602),(1335,86445280363774218103635990),(1336,12322934001327489499150),(1337,136902151184556),(1338,1139531664487506066),(1339,9335043399330544484505),(1340,1139531116543705242),(1341,1139544860908806301),(1342,1094495670428688586),(1343,716152614832693382),(1344,87420973490319),(1345,36573216146123571549315086),(1346,10551749296938616569873),(1347,869298643810885777),(1348,72542670448848202592682128),(1349,1085473625619144864),(1350,103916265373864),(1351,76473745650166570851860680),(1353,9335174027361318961352),(1354,34155991687204313848217632),(1355,13208337187768711700559),(1356,711653963477475462),(1357,106115489857585),(1358,118211594018951),(1359,9335169527061367455961),(1360,15975317252734481530905),(1361,8929264583050610270409),(1362,1085473625686147217),(1363,968386083359547545),(1364,1139544311555875029),(1365,1139544311555645621),(1367,869293696008683665),(1368,9334921797192064958609),(1369,1040449725516685447),(1370,100949106403997718168330257),(1371,1058466873409495179),(1372,134702188298408),(1373,1094498968359354514),(1374,76473192009122789901680778),(1375,1139516821147566234),(1376,76473524199153047258488986),(1377,1053953924913266859),(1379,29319845686869884500394006),(1380,299615645461932318730632953888),(1381,118207768879242),(1382,8929215044004330766538),(1383,8929282601297611768013),(1384,1085491220019675289),(1385,12618036865563303231567),(1386,1058452027854921882),(1387,1085491220020125856),(1389,120960977158219),(1390,599233709255209296722970951818),(1391,136352327991353),(1392,968361341193699466),(1393,139100906021032),(1394,950346942818476170),(1395,1085473625417654417),(1396,1139544862318362829),(1397,133055068405939),(1398,136903762043084),(1399,1008925627905581208),(1400,136903761952921),(1401,1121502421899804825),(1402,1121523865061171353),(1403,1139539913106481325),(1404,9335151500564941340840),(1405,1139547609687875765),(1406,32039854976035745423245318),(1407,1121524413810245804),(1408,9335169527061703041229),(1409,9335174031210750632136),(1410,1974499),(1411,130306826453197),(1412,9335174031209609765079),(1413,118211594469399),(1414,1013430876665798801),(1415,986403230916870298),(1416,1121529911972421813),(1417,626472924366146531820909822121),(1418,1139544861915488429),(1419,569517707961641409315949715604),(1420,34156139337730741036646417),(1421,932332544308994191),(1422,1121520014622720153),(1423,1008927827197239452),(1424,120409073868934),(1425,76472675437228434505547921),(1426,121510599155912),(1427,9334921798840191492241),(1428,1121529913046376658),(1429,1094495119531794579),(1430,102266997989527),(1431,1117015867454570701),(1432,869298093987979421),(1433,133604757094517),(1434,842266599142613106),(1435,9335147000265996673211),(1436,1013397337601654926),(1437,12987052816778589241376),(1438,9335169527061703000269),(1440,5132063722038993922395282962063532),(1441,1589832797848731696),(1442,41210611520316187947307356373102362654),(1443,1139547611231748280),(1444,1139547610023592096),(1445,1139544311153000629),(1446,1008893188151312417),(1447,9335151511563211866289),(1448,106115490054193),(1449,869293696008650897),(1450,106114953126033),(1451,9150688562879261024410),(1452,13893197949),(1453,134155586912370),(1454,120410953375858),(1455,10671579261),(1456,134154512908402),(1457,136349642924089),(1459,11806479192865420779552),(1460,11806479223652350337056),(1461,129205167022126),(1462,123709890822301),(1463,1819489987075645487),(1464,986403780672577695),(1465,102816485294234),(1466,1139534415279661201),(1467,986394433816969373),(1468,5132066197314019215469570044534936),(1469,1139540462862295197),(1470,1139534415279677585),(1471,1058449279075868826),(1472,1094503917571219669),(1473,981904030141407378),(1474,124259378307186),(1475,139102986346675),(1476,1139544860908757149),(1477,1013397337870123150),(1478,1013412731167154318),(1479,1094478076094881962),(1480,34155733468823776722681870),(1481,869291496448450713),(1483,106115020071065),(1484,1094478076094660755),(1485,8265069165717538734161),(1486,15532703509397612847192),(1487,869295894964723857),(1488,103366643761299),(1489,1892458),(1490,1892430),(1492,10403111055),(1493,1008893188419747873),(1494,1139531116342476954),(1495,8929070911222122234002),(1496,1950085030084952078),(1497,9298023808193931870364),(1498,1139534415279677597),(1499,8486470663288824971407),(1500,8486470663288824971398),(1501,1094498968963571890),(1502,1094498968963571893),(1503,75264635318065312367788238),(1504,8966135553749580988562),(1505,9150688559029829476539),(1506,1139543211977146528),(1507,968376734960574611),(1508,986376289995858059),(1509,73450766923757856256327884),(1510,76473450488742895968469198),(1511,1695856),(1513,132496453001231),(1514,1441257437901815840),(1515,1925222),(1516,76473561187221736735260878),(1517,255042247670909129261354000398),(1518,986404327542382734),(1519,1139531115805270173),(1520,1974350),(1521,13873054991866326212696),(1522,1089992620221554834),(1523,1099011915446534322),(1524,9335146996416699236506),(1525,1013431426220679325),(1526,1013428677307007133),(1527,8302012228651271651488),(1528,1139534414541709485),(1529,1049465171377447046),(1530,1035947225669755014),(1531,927828394320977935),(1532,1139516821147435051),(1533,968389380350853254),(1534,12322888959833724805134),(1535,279798327746243231345021263889),(1536,1585388571379499040),(1537,12322906976431257542670),(1538,8301958174457740894356),(1539,73450730012249808406995078),(1541,968370137823658119),(1542,950362337122140307),(1543,986391685037899935),(1544,968383331963191431),(1545,6604650535400697315462),(1546,510085402036187522577743298694),(1547,846779545021571211),(1548,76170628652458287555674268),(1549,1925232),(1550,1139547611231781052),(1551,113256610586695),(1552,126449676312647),(1553,129198455382087),(1554,435806883542358030672054009992),(1555,79170139185167),(1556,869297544769216672),(1557,9335151511563211866284),(1558,626471413208682846405227020459),(1559,34155991687204313848209440),(1560,124258908258418),(1561,1121502421899878560),(1562,102816350888050),(1563,7969961829221736317074),(1564,1067481219825541326),(1566,111225640025577860217970735),(1567,65289410557456870878118033),(1568,1139531114798727325),(1569,1139516821147680944),(1570,1139547610761617589),(1571,10551929459065653248025),(1572,9335174003719671251113),(1573,1085491220020134100),(1574,1094495120403939478),(1575,1139544862318485692),(1576,139104060121269),(1577,990912328639144093),(1578,1139547611231772903),(1579,1121524415823773900),(1580,70124486651089690659840030),(1581,136349643120727),(1582,1117015863091470423),(1584,4564077006535383658608659358941318),(1585,1085491218744606873),(1586,106114214731921),(1587,136904768463029),(1588,120406858768467),(1589,1892398),(1590,1925166),(1591,9150454358653925695640),(1592,720663362090942603),(1593,9335146996416430424203),(1594,8855450582408893153424),(1595,9187491979034602627275),(1596,103366643605651),(1597,1139543211641364653),(1598,1139540463198101692),(1599,1080992019110305960),(1600,1982698),(1601,136353804386393),(1602,13872496542763753201720),(1603,1099011914909573335),(1604,1094495120471548039),(1605,15089576277628300705802),(1606,990912328102273181),(1607,869297544769044625),(1608,995413729243398294),(1610,136903225057464),(1611,8855148803289835233310),(1612,1013428676367556761),(1613,1013416031379914905),(1614,1067448780742549642),(1616,1139513522210095258),(1617,1094495120404078731),(1618,1103501218603802792),(1619,9003105611335123452051),(1620,537329149327595157081480634511),(1621,1523819),(1622,1917114),(1623,1974318),(1624,1094502817254269129),(1625,1094495120404390089),(1626,1094502817254269082),(1627,869298093987979409),(1628,66499000725604620498452614),(1629,720663361889624199),(1630,11806425149670160719904),(1631,8265069139324829949967),(1632,2398328957001978265617),(1633,869298093920878737),(1634,9150688561780017922200),(1636,1139516820207960209),(1637,1013416029702013070),(1638,8080394567646606082182),(1639,56825306493165181198278795),(1640,788217906391629969),(1641,106390084321065885076029457),(1642,1099011914439475347),(1643,1121530462734917785),(1644,1013428677307007121),(1645,1013428674152865937),(1646,123705595469969),(1647,13577312602188029632529),(1648,1121529912375124149),(1649,1013428677642551441),(1650,1013430876128936089),(1651,1013430876934668495),(1652,1121528813467697312),(1653,123709823328401),(1654,1139547611231649980),(1655,1121502422705283232),(1656,1121520016233693344),(1657,1121520016233332893),(1658,1139544311153205436),(1659,1085491220019667089),(1660,544741980111323183732053065862),(1661,73753441132046127291859123),(1662,995394484165582994),(1663,8855446079355061403737),(1664,1139534415615631505),(1665,842271545871089778),(1667,1785981),(1668,2398346971400487747601),(1669,62871559003796005113151628),(1670,1139543209829400749),(1671,871584749912597875665628561425),(1673,102816485367922),(1674,2064491),(1675,75264635291046463315312792),(1676,113260301246479),(1677,10551893420373096783894),(1678,1982682),(1679,707149264137044102),(1680,9335174031209408135340),(1681,1000352270272777440785355505693),(1683,279807093454708262015361998880),(1684,34156139369260889183739936),(1685,34155991763780352463994912),(1686,8043586647342552670351),(1688,279803768724178326555694850080),(1689,91278068836016347458822161),(1690,2064570),(1691,9335174031210683146397),(1692,1786042),(1693,66800826302568819349110920),(1694,864776900026572833),(1695,1121529912375025817),(1696,1094478076094881946),(1697,7464674484083645453358037196857361),(1698,86744597003439445391958033),(1699,65289853400915678606860424),(1700,1121530463137374361),(1701,126455515504783),(1702,3579078221848289452046),(1703,7600770206280807202849),(1704,1917146),(1705,869298093987930257),(1706,869297543963713689),(1707,15680867498409660645424),(1709,1080963428250927248),(1710,8264843959342521901081),(1711,9335174031208602861721),(1712,869297544030847121),(1713,8855504605810728960144),(1714,72542633411202530060918817),(1715,1008911880251703329),(1716,788217356233130129),(1717,711654513232846881),(1718,8855473044873370263623),(1719,9150512885652569923662),(1720,1139534414675697817),(1721,869297544030838929),(1722,1139516820207952017),(1723,1121502421430018193),(1724,869295894964707473),(1726,8043708236831480209423),(1727,7121285486748886106257),(1728,255042247670909137507758366745),(1729,34155991763778151293124625),(1730,7121285482350571135129),(1731,27202970957311885690724358),(1732,8782758775111743610178588656271382),(1733,986402128519151755),(1734,1099011915513651410),(1735,986394431937814670),(1736,12322861933837510909966),(1737,8560262142083443261511),(1738,15906685155),(1739,1053939631262097546),(1740,138554169753616),(1741,1139534415481471184),(1742,15680196381248863199246),(1743,5030631860934444735308793803636880),(1744,100949475365900790123339790),(1745,12987016787981905428497),(1746,869290946692645017),(1747,10551947454772330766350),(1749,1013424279059169433),(1750,123708548259985),(1751,139103321661585),(1752,128657894359136),(1753,1139534415481422026),(1754,100949475365906288218857486),(1755,299615645461891771488432029721),(1756,869297544836096145),(1757,846779545021571229),(1758,57128054056024804384047118),(1759,1589788262728417302),(1761,1139544310817661106),(1762,56825306493165181198278796),(1763,1139531116342124698),(1764,1035942827086372998),(1765,1035941177348661382),(1766,569517102945257196904988704902),(1767,133605830647955),(1768,12987016787981637378080),(1771,623997044361407779714067169424),(1772,990912328303599755),(1773,8302021240799134081227),(1774,986391685037818015),(1775,702645114417717281),(1776,76473413397078220452659344),(1777,8966171583096624423118),(1779,7932942212797027139718),(1780,918831641232777354),(1781,8302021240249109840075),(1782,7637672709877576908938),(1783,15436898511),(1784,1859791),(1785,13577884615423382650984),(1786,1013430326641885344),(1787,1013430876934234265),(1788,76473745663669672883789976),(1789,1013430876934512799),(1790,1013428676837245085),(1791,972895731106586825),(1792,1013397337601589383),(1793,1013430876128927897),(1794,73450877460084016599351430),(1795,932332544376094855),(1796,968387730009702535),(1797,534854175943384603354314457224),(1798,118761685377159),(1799,113259361591311),(1800,1139544859096866925),(1803,864778000343957537),(1804,106115422740637),(1805,9335174029561348718773),(1806,123155906043937),(1807,1013428676904624273),(1808,1892477),(1809,129200200097841),(1810,1139540460647653546),(1811,1013430327178756256),(1812,1288108110657085466),(1814,720663361889706122),(1815,614083246369642890816723869847),(1816,1121502421430042769),(1817,869293695672983697),(1818,1139534415615697111),(1819,11807033183448947097632),(1820,11807033205445018124320),(1821,986406530055569587),(1822,123154966257695),(1824,1917043),(1825,720663362091008134),(1826,91281500151110780208930858),(1827,12987516696336636960800),(1828,1013428676904345745),(1830,515044718053547161499015979144),(1832,65289410679054060817121415),(1833,1523827),(1834,1013430875927601309),(1835,1139516821147476125),(1836,106690101873919229694304270),(1838,1139534414742790297),(1839,1139513521471742109),(1841,1785971),(1842,869298094189404320),(1843,626471412618535671879473528988),(1844,12322780866295170981919),(1846,1080987069696835665),(1847,8782877627634299040958023794376726),(1848,1892464),(1849,12322933991431280402446),(1850,9187491975182486315086),(1851,1013416031379906705),(1852,1695790),(1853,12618523262569463603279),(1854,113643491678320666228826199),(1855,463043376061025054576750100511),(1856,8634116678419066765459),(1857,12987052816778924843040),(1858,130869134851607621483626527),(1859,1139531116678127770),(1860,9335065931624211538073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573984,get4 s2573984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155448cc5d70cf5 0x24961bd8c810c1a 0x1e8c3bf85d70fe5 0x172c40a88270bb2) (w 0x208c49284f50a16 0x18342aa87e5110a 0x27c01448239902 0x135467580c9006a)) (q (w 0xfa411485690a8a 0xdec276821d0012 0x2fc42ec817302e2 0x27e2aa84ef0cf6) (w 0x18c44b68b9b0ff9 0x39bc3778735080a 0x93c09f82eb01ea 0xffc5fb8629006a))) (q (q (w 0x362439a8630806b 0xd431a8c5d15be 0x120410882c50e86 0x29ba01ac7a30c52) (w 0x317456f899d13ee 0x32631484810c6a 0x1e5a114c9f70f59 0x12943fe87db1cfe)) (q (w 0x1eea3fec6290902 0x362438489379ba2 0x93c0a1829701ea 0x1ff411482eb0f6a) (w 0x2b8c01a80310192 0x5241df8675064e 0x2c1c3d180f10012 0x27a462984ed0dee)))) (q (q (q (w 0x2c142b585651d02 0x183c09c808f135a 0x186c04f84d10aaa 0xe0404b8cad07fe) (w 0x120430387e50c32 0x320430684a90c52 0xc41bd867a8063 0xa6411b403187fe)) (q (w 0x1eb4742877f05de 0x1c2438088470c5a 0x1ed43c684a51d06 0x27e48087b4806b) (w 0xe8c2ec87a3006a 0xc427a88d70a16 0x183c30685550ab6 0x1f940478c810c0e))) (q (q (w 0xc62548139012e 0x226c01ace830f69 0x32627a8bd50da2 0x324114c327063d) (w 0x12a46568139011e 0x1f94285848101be 0x15ac12740c98062 0x874302857d007e)) (q (w 0x328418f83430cd6 0x1edc1148363052e 0x1bcc3d68485070e 0x3a0c38486ff0da6) (w 0xbac56f87b5094a 0x4e40478c810192 0x112c2548629195a 0x142c24080df09ea))))) (q (q (q (q (w 0x144c1c080310fca 0x3204018845b0fca 0x176411387a28193 0x12141c387b70b96) (w 0x32b43f2808f0e56 0xc422583ff0952 0x89e09c87ad0192 0x1f41b284830959)) (q (w 0x103c3dd82a70fb2 0x36bc2a28c4b0e8a 0x89c25088db18b6 0x12043f2808f0f5a) (w 0x116c25486290272 0x1e340648c810062 0x5f41b14227812e 0xa9c36986a70d32))) (q (q (w 0x37cc3dd840f0e4a 0x236c3158c4b0a8a 0xffc26c84810942 0x10120bec6290e8a) (w 0x293c377814915b6 0x17643d18d451d0a 0x1f402483870f6e 0x1edc738841b054e)) (q (w 0x5f403e8049070e 0x1220bec3110e8a 0x172c3db838717a6 0xa7c2c940498896) (w 0x1edc2ec87a30102 0x1bfc3798485070e 0x1243dd84171ba2 0x1ee40be8daf0f6a)))) (q (q (q (w 0x116c06480970f1a 0x32040478cad0896 0xc409c862915be 0x236c25482270fca) (w 0x23c3dc817d1b5e 0x112c65684810fca 0x324640803108b6 0x89c3c6862915be)) (q (w 0x1eb404b81390952 0x10842a240318272 0x4e43d6404992e6 0x1f9402488da8193) (w 0x12a425086290902 0x5f601887af1902 0xa92113c0310f5d 0xcac20e85030da6))) (q (q (w 0x27dc42a89010e6a 0x2f8c30242298c62 0x1cd41978728846f 0x1b7416a82a30d0e) (w 0x14f41f184ff083a 0x211c11b42a39d06 0x1edc2b882a30e02 0x23c64085f90aaa)) (q (w 0x1ddc17982ef0cb6 0x1eec3f28cad0cae 0x89c0be85d70952 0x116c30342a38192) (w 0xa963f28c810c32 0xb5664085d717cd 0x23c3dd82a30451 0x183c32b877702fa)))))) (q (q (q (q (q (w 0x1f9425480c905aa 0x89c2e68227195a 0x5245028a5e8453 0xa8e27684ef0796) (w 0x22fc20681491c51 0xe0c30e8a050796 0xa8c2258485090e 0xa8e240872b136e)) (q (w 0xff42ed866911f1 0x37645f8807105aa 0x2b7c6d78a050796 0x12446486570546) (w 0x5f411382290f6a 0x25c3f2808f1902 0x12a43148cad0272 0x1eea038c0c9054a))) (q (q (w 0x17342aa87b7046e 0x1c044238c810bae 0x1ebc46d87b51d06 0x12a43148481011e) (w 0x1c428584f50062 0x354404b878d0fca 0x27dc22f8b328063 0x23c188832910e2)) (q (w 0x1c664080310f62 0x127c0b9817114d9 0x1a9c0d180f5189a 0x155430786310e6a) (w 0x354422f8bbb0c0e 0x1ec404780710f56 0x2522038cc810062 0x2f2c5d68953079e)))) (q (q (q (w 0x20b424c85550722 0x370c22f8bbb1912 0x320401887b10fca 0x1c42508d51012f) (w 0x326559800880e3 0x213c46b8dd912ba 0x2eec04b8555097e 0x2b7c6568d5108be)) (q (w 0x320401887b10fca 0x32b209cc35d0c52 0x183c4fb832713fa 0x117c04b86070942) (w 0x320401887b1011e 0x1c66a8813900e2 0x1f9465686570eed 0x23d2038cd5100e2))) (q (q (w 0x24d424f812d061e 0x176429f856911f2 0x155404b8dc31786 0x117c303861b1776) (w 0x1f9464080310f62 0x18a46a887ad012f 0x170433a407180e2 0x117c6e18a7d124a)) (q (w 0x1f9464080310f62 0x1c60388cac8273 0x1e7c41188d70271 0x1f4404b87e313f6) (w 0xc43d8845f110a 0x209a09ccc810fca 0x1e8c3cf87f31cfe 0x17644a385d70b96))))) (q (q (q (q (w 0x25c3f181390cd6 0x221430385550fa2 0x1f94047845f1776 0x354464080310f62) (w 0x2084656407180e2 0x354422f88850c0e 0xc43d880710292 0x151a038cc810fca)) (q (w 0x7d4441408f8402 0xd245a5409782de 0xdc43118b4e8273 0x5f645d834d0a32) (w 0x89e6b58d5d0ed1 0x102114cb870439 0x8de0a181410406 0xa8e23182cd0c19))) (q (q (w 0x1eb2152cd190f45 0x27c451942d586e6 0x214c3f0439199da 0x1f543ee87e30ec2) (w 0x21ac3dd43e38fb6 0x33b41418a3287fb 0x10145388b9a8507 0x10863d381a4883b)) (q (w 0x1b44331889b1b45 0x12a615383630e6e 0x36da256ccbf0f2d 0x1fc43b187f31ade) (w 0x2043f844ff8fda 0x186c5c445038f3a 0xb361668cd48acb 0x164e2788be509e5)))) (q (q (q (w 0x10b42488bef19b1 0x35b43f8449194a2 0x33e01f80ce8b83 0x1f143e68e7b0c05) (w 0x1b6c2e685cb160a 0x1c2437f86d30de6 0x145c0ef89d90626 0x36c4438875f0f8e)) (q (w 0x172426784bd0f86 0x99c48682eb0942 0x11445a3861306d2 0xc4e69a857f09ea) (w 0x21c2302c5c90f9d 0xc4c30288d70b92 0x181646b8d388627 0x8646338c550b11))) (q (q (w 0x188e38588848c1b 0x33fc3d68e230bc5 0x20d437c871b090a 0x18ae1c3855f0e26) (w 0x203c3c181d91a51 0x153c315881b0fba 0x338417e87af12b6 0x1ec42e9844b043a)) (q (w 0x15bc65885790c46 0x184c48688f30496 0x359429a462b88a2 0x7443e546638a72) (w 0x198c3c087db0ed2 0x1bec37986d30dfe 0x1b6e56987b68cd3 0x19a622587af0cd2))))))) (q (q (q (q (q (q (w 0x114410c86170c46 0xbac285831309ea 0x13cc06e887c8c2f 0x256c2cd8669110a) (w 0xbac30b821d0602 0xedc2e987b11a2e 0x12842e884cf097a 0xc4c27a85bb0c56)) (q (w 0x16a430284510c26 0x30746568d390a16 0x145c69c461788a2 0xd5230bc6170c47) (w 0x314410e83010c46 0xd3418346238cda 0x18142678623042e 0x188e30b866d18a2))) (q (q (w 0x23b4222870d0abd 0x256c2e9854f0f5e 0x1f8435787c30fba 0x24342b7865b09ea) (w 0x15422afc4d908a2 0x30440d85c100f2 0x174c3d78e6d082e 0x155467d45518b16)) (q (w 0x1542315c45100e2 0x128e29c853b0946 0x226c2518a97101d 0x1b2c36786d1106a) (w 0x13d42fc855f06c2 0x1ec4285890d0ade 0x1ebc228895b0a9e 0x7543a744a38ba6)))) (q (q (q (w 0x28fc69e87810fb6 0x32c431584a30372 0xbac19383130a16 0x24341dd83b30af2) (w 0xd34140827b06a6 0x184c311824b043a 0x1144302866d18a2 0x23ca140cd390c2e)) (q (w 0xa045a38313876e 0xa0669a84510c0a 0x6920b1c3d902c5 0x71c6c044a390b6) (w 0x287c1ec8cb88aa3 0x4fa2afca7d08be 0x18aa2bcc02f03d6 0x2e1c10e8b470af6))) (q (q (w 0xa04438828300e2 0x18162288d350c26 0xc0443e815f06a9 0x1c45c3821d0c0a) (w 0x1144676828310e2 0x1e5a0afcd350502 0x1f5c37d875b1542 0x524225848713ce)) (q (w 0x13c42768d670c6a 0x256c2cd8d3917be 0xa0c175830106aa 0x128410c8ced064e) (w 0x2bb43d8898f15e2 0x28cc0af85b90496 0x34d414084510c26 0x11bc2768d3886ab))))) (q (q (q (q (w 0x166c5a383b70702 0x2bb44c7835516f2 0x57c2dc824b15e2 0xa0422886131466) (w 0xc4c30643559a6a 0xd5410e82df18ce 0x28cc676815f0b6e 0x11441408d350506)) (q (w 0x121460f87b682bf 0x1fb422387f28503 0x13f2189c5e5082e 0xd5629c853d082a) (w 0x105619e83451c2d 0xc82228c1650d71 0x10e440144fd8526 0x36b46fa460599e6))) (q (q (w 0x26f421e87788c1b 0x2dd44e089868c2f 0x10b430b46238a42 0x185e53186e31312) (w 0x18ae2b8886917f9 0x1da334c8b71411 0x92406280c7010a 0x23541a4821d137a)) (q (w 0x148466182af1cee 0x385a03bc51d0a32 0x1de29080771b5e 0x874042c3491445) (w 0x28240fe88d51b4a 0xdd203bc52100ee 0xb0c10e834905f2 0x22e21a4c1fd1412)))) (q (q (q (w 0x86417f8a05019e 0x33e28e85190a42 0x142c025862102f9 0x18ac3c4417d8436) (w 0x1e7a310c7870f06 0x6f43cc879d0c56 0x6f43c846218c42 0x2fdc3a286210efa)) (q (w 0x1abe207854a8c43 0x1ec43578a9b0c41 0x2814544830302fa 0x1e8c0678349069a) (w 0x1484504866903fa 0x253a03bc0770a3a 0x29a43dc40cf9906 0x5f63dd87770e8a))) (q (q (w 0x7f628e851918ad 0x36821a4cc1d0f79 0x1edc3dd874500fe 0x15bc0158d92869b) (w 0x228466f80a51ce6 0xa9c20d891d0d2a 0x514170813e8057 0xae401e8e4c8c43)) (q (w 0x92e309824a807b 0x26ca334c3b5028d 0xa7c2f24695869e 0x1bde4bf804a8d5f) (w 0x24d237cc005180d 0x1c2e18f83210596 0x3a22386c2fb1851 0xb2c0384713940a)))))) (q (q (q (q (q (w 0x1ab42f347299902 0x2a321d3c3a5074e 0x1ab667688f30496 0x12d622c84b50931) (w 0x1a8a291c52319e9 0x14bc20c807d1b3a 0x1da65b6898c8ec7 0x266a3bcc45f1539)) (q (w 0xf8457e47819b5a 0xa0c35643e1809e 0x1e0e19b8d408d5b 0x31223c3c337171d) (w 0x1e263c3821d0aba 0x357c479898f1a2d 0x7243c647a78c26 0x6ba3e1c7ad0e8a))) (q (q (w 0x66a3e2c089020a 0x1c03480ef05ca 0x56c65d89cc81df 0xa7403d88188f8f) (w 0x9de6cb82768f97 0x1d0439e84dd0e9d 0x12a23a5c74b0e9a 0x28fc1ab44a9883e)) (q (w 0xa1c1fb819a8e9b 0xa7c393419b80de 0x202c26e879e850f 0xfde3ff88150ee2) (w 0x26223a7cdad1c4d 0x22746e84771946e 0x1ea419047cd90d6 0x117c2778abb190e)))) (q (q (q (w 0x25843d4860688bf 0x55c04181ae8c0f 0x103c5178e6c8faf 0x12cc22c8a288fb3) (w 0x37fc51444b386fa 0x1fb60f98cd08fc3 0x185a3fecb430a75 0x27bc4c7461783fe)) (q (w 0x33bc49a47ff8a8e 0x203e0b2885e9007 0x1a4240dc4cd1931 0x266c568467d8cfa) (w 0x145c646469198c6 0x12ec20988089043 0x2772209cc81140a 0x6440a348098da6))) (q (q (w 0xe1c25284888323 0x13d441b84049047 0x209e27984ef077e 0xefc37f8c0109d9) (w 0x5240d289f90d3e 0x4c6c34827904e 0x240c44381bf1282 0x1c2429d85050cca)) (q (w 0x199603d829d0f96 0x2241bcbc91999 0xf942da485b9c0e 0x16d622a867487cb) (w 0x232a42fc1570d65 0x96c50d4869840e 0x120e2418406910b 0x36aa44ec8a316d9))))) (q (q (q (q (w 0x70c29748a3840e 0x235628584f0916f 0x1b62476c90f1805 0x6e43988549123a) (w 0x1b662b88a670c66 0x2cf2398c3170ce9 0x11643f0490f9172 0x24964b985451896)) (q (w 0x7f635681fd1219 0x151a4a4ccb31335 0x321c02549578a42 0x12a4b0c5db135a) (w 0x160429749499292 0x11e4077458180fa 0x1ad2077c15703ca 0x1ef235ac159068a))) (q (q (w 0x2eec3de496d92b6 0x1c6c37f845292e7 0x5245fc828a88a7 0x30aa4c6ca8500f6) (w 0x6843a249939682 0x1ebc045878d18b6 0x16443b86350f6e 0x13f418e81490356)) (q (w 0x176c0dc87b10526 0xdec1cd408b8bb2 0x2453580290b8a 0xcf418d8dcf0c12) (w 0x1d7462d89168343 0x1e340dc8e0f0f62 0xa41c1839b00aa 0x2840d088f710ee)))) (q (q (q (w 0x30ac30988bd06e2 0x2aac10e8249047e 0x6da02ac33d06da 0x207450040a18342) (w 0x28407a87b510aa 0x32dc3b28e6d103e 0xa54130805503ea 0x184c11f82490116)) (q (w 0x22f4615821d0c1e 0x6e41b682eb0f62 0x176c19e85d506e2 0x17644d68aab0b9e) (w 0x33b406f823280ab 0x37c2ff89788117 0x6862e18a6a8143 0x684333851300e5))) (q (q (w 0x2843018d5102e6 0x22c1878db903f2 0x15412d89bf063a 0xdc41b685db135a) (w 0x30b202ac33d0baa 0xaa410e87870c36 0xcf402a82b10556 0xcf42ea8c2a80ab)) (q (w 0xa444da40738562 0x1ce155821d00e6 0x297413185cf1325 0xcf4039836d058e) (w 0x15602a888500aa 0x1ce50d825f1901 0x21fc139861318dd 0x1dcc4d9408b867a)))))))) (q (q (q (q (q (q (q (w 0x86c19e836f06e2 0x33b46b18c6e8343 0x8fe10b833d14d6 0x6046a884e9089d) (w 0x684104823f0a16 0xcf404589bf063a 0x22b2131c07300aa 0x228c45c8a05076a)) (q (w 0x142c5d08177022e 0x1c2c45d89350a42 0x1cc10d833d040e 0xda415a429197e2) (w 0x1db2131c29104c6 0x59c43b88b9020a 0x24d40d0831d1146 0x395c45d8c170e16))) (q (q (w 0xcf45f8826303ea 0x21da131c0730436 0x2c7c30c84d1144a 0x1b0c0b7831d0ce2) (w 0x1c2c49a830304fe 0x22ec1b78371182e 0x86c19e81ed1cae 0x2052148c26300e6)) (q (w 0xa563cf87550396 0x218c25284290a69 0x4ec14a8e3d0f2e 0x9fc27a86710c1e) (w 0x358445d82eb0606 0x1ec41b783711516 0xac61488263067a 0x1a9c15ac9e30349)))) (q (q (q (w 0x18c463d88630e6a 0x4ec25284f510aa 0x13d404f413b8f6a 0x1ec204fc27914d6) (w 0xa4413180550276 0xbac15882030372 0x27c55f413b8606 0x98c3d8813b0292)) (q (w 0x27e17582b10372 0x1d0409dcb190f39 0x1c2435382b5192e 0x5243da8e83094a) (w 0x21fc2d484f5137e 0x183c2f989790f4a 0x98c19e87b1013e 0x6e414880550f46))) (q (q (w 0xc0c3df82b10406 0x1d546878814813f 0x1a7c37f803504f3 0x175c7224035856a) (w 0x2c6442887990b1e 0x1ff425284530ae2 0x1e5c3cf88630f36 0x169c01a87410f3a)) (q (w 0x52427a84e90bfa 0x26fc5358671183a 0x343414b827304fe 0x80c04f88f51886) (w 0xa4415881b903f2 0x15419e87b10f46 0x354201ac26300e6 0x303c29483eb0b4e))))) (q (q (q (q (w 0x60430c85fd041a 0xacc13f823f0ce2 0x98c02a8c431a1a 0x22c18e89bf0342) (w 0x27e19e8073006a 0x242b4856b0089 0x5ac0d581a9163e 0x2e8410b8d73181e)) (q (w 0x1e32022c9bf0302 0x10c060840f158e 0xdac58f81771a5a 0x18d460e828509ea) (w 0x15540228181041a 0x2841198613162a 0x85c10d830d19da 0x27c13189bf0292))) (q (q (w 0x22c18e81a10372 0x10e19e8073006a 0x1dd4072823b0ae9 0x1eec08f8121142e) (w 0x1a9c34d891d13da 0x1d743d787090e06 0xe8c31d84a10a72 0x143c46b85d7118a)) (q (w 0x13d4314826d0086 0x18d42ad8c1d0b52 0x2c542aa80450302 0x33b405082330c26) (w 0x85c10d830d06d2 0xbac13189bf0292 0xc740d081b9013e 0xcf403980350116)))) (q (q (q (w 0xd613187b50f62 0x31544ad859d0f11 0xcf43098c1d1856 0x3472021c369006a) (w 0x190c2a0820d0a2e 0x312415c82470486 0x248449a8035043a 0x187c022c33d0086)) (q (w 0xe6c014800880e7 0x358c1048d168117 0x86416b8c4306de 0x1cc2f98055008a) (w 0x3b2022c369067a 0xba204fc47d01a2 0x150410640d185f6 0x90c12382b90c8a))) (q (q (w 0x27c068821d1892 0xc7c18e88030302 0xd419e8073008a 0x91c23a8644808b) (w 0x87449d8c490486 0x27c40180d103ea 0x395c18f831d13f6 0x2dc47334073867a)) (q (w 0x91c2cf81f50c8a 0x2bac49a8c490486 0x17cc72b821d1242 0x27e1b4833d1856) (w 0x310c1b781f11ac5 0x1cc04f821905ae 0x1ce1b4833d0be6 0x190a04fc9751829)))))) (q (q (q (q (q (w 0x9ac04f8b1f09a6 0x2bac18d8005000e 0x22a04fc47b12c6 0x6a458f85d10ba6) (w 0x27ec47e81670356 0x7c404f831f11f2 0x91c11e824503ea 0x248449a8c490486)) (q (w 0x395c039861f043a 0xd402a833d008a 0x166447c40458086 0x10c4908a6b00aa) (w 0xd40228afb067a 0x258c0038c9c80e7 0x29ac57d892100e6 0xcf4021804512f2))) (q (q (w 0x3842022c03500aa 0x247431685e30c1e 0xa8435086a3108e 0x1eec3db81a70ae2) (w 0x316c4f187bf0e8a 0x7d43d186350f1a 0xcf43d889a70372 0x2f82039c04500aa)) (q (w 0x1d743db8917070e 0x1143d88c5b13c6 0x1e3402a81b900e6 0x1b844d9408b83ea) (w 0xcf4039808b06de 0x30aa039c04500aa 0xb8c628897d0b32 0x2a941b789b30117)))) (q (q (q (w 0xd419e80730412 0x1b840454073808a 0x15419e836f1366 0x22a04fc045006a) (w 0x239a045c035067a 0x21ea068c61b0596 0x5242e982510e46 0x1e8c18f88f9063a)) (q (w 0x1fdc42e87ba81cb 0x30ac2e987af0102 0x3945c382dd09ea 0x7c431a87a30f1a) (w 0x22c62182971ab6 0x6e43b28035067a 0x1540398045013e 0x1e1443285c48117))) (q (q (w 0x13d426d8a6b0f66 0x121c74187af0142 0x1bfc3fd83211242 0x1efc3dd8251119e) (w 0x1bf4350869f0f6a 0x1d9401a833d034e 0x22c039809f0372 0x1543d1878d0c6a)) (q (w 0x1eba072c7b1008a 0x39404080ed8ba6 0x47e02a87a30f1a 0x52455f8ac309e5) (w 0x354438486a70346 0xae451341218a72 0x2c1c206874b073e 0xdec1f683fb07e6))))) (q (q (q (q (w 0x48427a8a6b0b8a 0x1ebc08f8c2b0d92 0x39403c808100f6 0x27c0dc8765067a) (w 0x1ed401a808b043a 0x1e8c3c6863500e6 0x354203dc04500aa 0x13d453585c5160e)) (q (w 0x1d9461586c90242 0x1cc3da809f0372 0x11402a878d0c6a 0x1eca045c035067a) (w 0x165c276875d09ba 0x1ed44bc8a6b0d92 0x1ec4022878d00e6 0x253c3dd408b8116))) (q (q (w 0x13d429c8701108e 0xa5c1b682eb0116 0x6e43b2833d00f6 0x11403987b5013e) (w 0x1ebc3fd85c080f7 0xfdc73e88068117 0x183c04588650ed6 0x14e427a84db12f2)) (q (w 0x1a7c22588470dfe 0x68c46989e70d42 0x1ec18f88f90292 0xd419e86350f1a) (w 0x1ed404f81b90eca 0x11403980550f46 0x174c6a8407b8f62 0xf4c1ea826a8117)))) (q (q (q (w 0x22c0b78c0f0dae 0x6e43b28035067a 0x1cc02a87b5013e 0x39603d87b1008a) (w 0x9ac00480e112e9 0x27ec6078d8b1c0e 0x25343a2411f82de 0x22a090c7bf0f6e)) (q (w 0xcf407280f5023e 0x39603d8055006a 0x1c0c48e81210f75 0x7c40728e6d0a7a) (w 0x1d943d187b500f6 0x1cc022809f0372 0x10645f0407b80aa 0x47c2e48d5081cb))) (q (q (w 0x1bfc39d8ab50f5e 0x1edc3a280e50a7a 0x1e8c0dc8035067a 0x1cc022876500f6) (w 0x7c407a80550f62 0x1cc3da809f0c6a 0x47e03987b481cb 0x1eba090c5cd00f5)) (q (w 0x1e8c3c681210aa2 0x47c02a87b10eca 0x1edc3ae804500e6 0xe1c20c8a008243) (w 0x4840f8874517c2 0x1ec072811f0f6e 0x1cc3b2809f0372 0x30aa039c0450f62))))))) (q (q (q (q (q (q (w 0x1ee47c87e705ba 0xdbc4d986e11bc1 0x47e5d2807281cb 0x1aac3648b710f65) (w 0x17442e588f91856 0x14f437f873b07fe 0x1bfc39d8d91077e 0x7d43da84190a7a)) (q (w 0x316c0398035067a 0x1e8c03f80450f62 0x4860dc811f00aa 0x1ecc29e8db30f69) (w 0xe141df84010782 0x39c20c0c44b0712 0x1bfc0c084050836 0x2a0c351869f1142))) (q (q (w 0x18d43c6852f122e 0x316c03981b90242 0x1d7402287bf0f62 0x47c02a87a300fe) (w 0x15419e874501ca 0x1fec73840e5808a 0x7c43da86350f1a 0x39404f81b90412)) (q (w 0x1ec462d87a3023e 0x116039804500aa 0x8f411585cb0585 0x22f41b782031886) (w 0x11402a833d006a 0x1284210813a80e7 0x1d1430c8381077a 0xb45fb87b50c06)))) (q (q (q (w 0x174c2ca85b91cda 0x45a04fc5a90f46 0x2cbc583814302ee 0x27c61585c508fe) (w 0x31645a2409f8292 0x3963cc879d0f2e 0x28d42078ac70f69 0x52407a8117003a)) (q (w 0x14e43da411f89ea 0x1e40d2869f0dfe 0x50c250882f146a 0x169c2ee80e5023e) (w 0x1b0c27485fd0ada 0x27c535867109ea 0x6e414b8d550f62 0x91c039814903da))) (q (q (w 0x2845d082c3048a 0x356c4908043063a 0x81c1018c4300aa 0xcf401a88bd06de) (w 0x114c3a24073808a 0x278c0d2869f0f76 0x310c14b80e50f6a 0x27e19e836f0372)) (q (w 0x1fac3f884530e91 0x1a8c34f88a10bde 0x2422050ce6d034a 0x1e743cb879118b2) (w 0x27c2eb8bf70142 0x248402180730706 0x6e414b87a30f62 0x356c0a481ed040e))))) (q (q (q (q (w 0xdbc10182c3048e 0x22f46218055067a 0x14da021c035008a 0x13d443d870918b2) (w 0x39b45fb87b51762 0x365c2cc85d314d6 0x91c021825100be 0x1543d187b10586)) (q (w 0x81c0dc8c43052e 0x22f41b781ed0406 0x524022833d006a 0x23e418d8e248087) (w 0xaec2e485ed043a 0x22f46218043067a 0x10e0228055006a 0x1d14419885108a5))) (q (q (w 0x1eec55f82510f46 0x17e14b878d0f6a 0x2c7c08b8475046d 0x365c13480030a52) (w 0xb6c2f98c4f0b7e 0x8a406882dd0592 0x23dc02f82bb0e72 0x80c0f68043157e)) (q (w 0x310c1b781b9040e 0xd40228d55117a 0x13ba01ac33d00aa 0x2e1c16780dd01c2) (w 0x10e43880710a16 0x11628d843119e5 0x1565e28e3515ad 0x332c4a1801d0139)))) (q (q (q (w 0x2edc0db405f92de 0x21f406e896e80e7 0x13344bb409f965a 0x13ba050cce3137a) (w 0x172c3db40d18a16 0x2d2468087fe81cb 0x369c3bb411f8412 0x4ee1038ad08243)) (q (w 0x27420c0c04b1465 0x2bb458941a18222 0x8a61718672841b 0x367a11dc07d1b41) (w 0xb5c4fd8a510bb6 0x237c1b7821d05f6 0x8fe15582a9055e 0x2d4131c48d1995))) (q (q (w 0xb5c4fd8a51057a 0x356c19b836f05f6 0x309a134c119047e 0xc82136c7af16aa) (w 0xd9c4018367091a 0x4640bc8269061a 0x2abc02f42738486 0x9a41b7848d0672)) (q (w 0x5e41398119047e 0x321c71d8b56847f 0x1c443b8c8084d3 0x1142139c007000a) (w 0x1be43de427f8402 0x1fd432487ee850b 0xaa625084868523 0xaae45b807d11d9)))))) (q (q (q (q (q (w 0xabe3a081c50e79 0xabc0ed81c90eb5 0xabe02786828393 0x1ef2158c61b0f79) (w 0x18043de42b38aa6 0xaee2fd87bc856b 0x1ef2161c5f905a1 0x18643de42c78c26)) (q (w 0xb4622c87bc8597 0x11a216bc45b0f79 0x11943de42db8bf2 0xbee23187bc85d3) (w 0x1ef218ec5ff0f79 0x25fc3de43678c2a 0xdae2fc895886d3 0x1ef21c2c9d50f79))) (q (q (w 0x28cc3de43899476 0xf062fc895e8737 0x1ef21f5ca430f79 0x295c3de42e785ce) (w 0x100655487bc87ef 0x2a8a214c9d30f79 0x20b43de44318bf2 0x114e58487bc889f)) (q (w 0x155a22cc5f91599 0x17e4312445b8bf2 0x119646e87bc88c7 0x1ef2234cb2b0f79) (w 0x17e4567447f9582 0x134e2fc8a14891b 0x2cf226dc5f9153d 0xe343de44e98bf2)))) (q (q (q (w 0x13f65c087bc871b 0x1ef229acb370f79 0x2ef43de45379782 0x155e5f487bc8aa7) (w 0x1ef208ac5f90229 0x17e4235456b9442 0x15d65cc87bc88d7 0x1ef22cac5f9175d)) (q (w 0x189c3de45a78d4a 0x170664487bc8b7f 0x1ef22e1cc870f79 0x2d1c3de45c598e6) (w 0x17ee58887bc8bdb 0x1ef22fecabb0f79 0x2c0c3de45ff9946 0x180e65a87bc8c03))) (q (q (w 0x1ef2304ccb30f79 0x329c3de4613989a 0x18662fc89968c2b 0x1ef230dccb10f79) (w 0x23cc3de461f99da 0x189e62a87bc8c4b 0x1ef2316cd8d0f79 0x2de43de46318e3a)) (q (w 0x1a6e3b387bc8c8b 0x1b12352c5f91bad 0x373c3de46ab8bf2 0x12e02587bc8d87) (w 0x1ef2362cde30f79 0x34dc3de46e194fa 0x1c2e2fc89908df3 0x1ef238ecbcb0f79))))) (q (q (q (q (w 0x3c3de47239bf2 0x1cd670287bc801f 0x2c022aec55d0f79 0x17e456e473d8bf2) (w 0x8ce11987bc8e83 0x1ef23a5c90d0f79 0x17e44b1426784ce 0xab615687bc8eab)) (q (w 0x1dea363c5f90d8d 0x17e4388475b8bf2 0x12602487bc8e23 0x1ef23b3c5f91329) (w 0x17e450d476b8fbe 0x1dd659487bc8ee7 0x1ef22c9c5f90b25 0x34843de42838506))) (q (q (w 0x157e2af87bc8ef7 0x1ef237bc6f70f79 0x15943de41398272 0xe461c887bc8acb) (w 0x1ef2125c24b0f79 0xa8c3de416382c6 0xb3616687bc8547 0x1ef2291c5230f79)) (q (w 0x1e0c3de47858f4e 0x1e1e3c387bc8f07 0x1ef2303c6070f79 0x17e4209415d82ba) (w 0x1ab635687bc8827 0x1ef23c4c9cf0f79 0x17e457544b5896a 0x12ce25987bc8f37)))) (q (q (q (w 0x1ef222fc45f0f79 0x17e448747798ef2 0x1e9e49287bc8f4b 0x1ef20fec1fd0f79) (w 0x25243de47df92c2 0x1ee2fc807a8fcf 0x1ef20c0c1810f79 0x34fc3de426984d2)) (q (w 0x1e063c08cea8bf3 0x5bc3dec5d51aa1 0x21343dd47eb9816 0x190c2b78df28fdf) (w 0x1b1c681464385d6 0x2afc19e88f704c2 0xc82363c5cf0fd6 0x35423f8c575111a))) (q (q (w 0x17642aa85bf04d2 0x17543f587830fe2 0x9a62ea8e410d8e 0x1f9a2dfc6b31bcd) (w 0x28f42a3854b0d4a 0x1a960fa87ed0972 0x39022dfc7eb0b7d 0x14c44a347ed8baa)) (q (w 0xda45ae8009079e 0x15541518d510fd6 0x1fb42ec81e70966 0x173c13486a50b7e) (w 0x79e2ed86c70baa 0x9a60b387eb11d5 0x2d7449541e783ce 0x62c17280f2879f))))))))) (q (q (q (q (q (q (q (q (w 0x1264071813308f2 0xa4c6068bfa81c7 0x15d417d80e281e7 0x38e0858bc7186a) (w 0x42c0db87eb01e5 0x3ce3f5800904d2 0x634116866b0fbd 0x79c3f58b5d128e)) (q (w 0xc9408a86b30126 0x9a407982610642 0x129440540938f7a 0x105c50940f39002) (w 0x398c0b78e528267 0x79e32387c08317 0x2bb40f385131cc5 0x2b7c6988c6c845b))) (q (q (w 0x2d4469542698f5a 0x1edc4a7857105d6 0x1ebc134833d0ba2 0x172425f85d30f76) (w 0x398c720884711ae 0x128427a85390e02 0x9a671a87b50f7e 0x1d743d68b270e89)) (q (w 0x6e40e981d903ae 0x79c71a87b504d2 0x3902116c777045a 0x79c5768e6308b6) (w 0xb962e88e4084d3 0x7443a289ef0f59 0x1e943e0445b839e 0x12846db86470f76)))) (q (q (q (w 0x9a43df87ed0f46 0x116c25b82e50f6e 0x8b44c484bb0eba 0x1cf403d445b8eee) (w 0x79c2698bf1067a 0x12dc258845b0f5a 0x1ee13487ed1312 0x23e414b85c90fdd)) (q (w 0x16a4171821b1886 0x29ac307836b05ba 0x191c3e0833d12f2 0x390222dc7bf0942) (w 0x134e3dd84bf8b92 0x1284427875d1b6e 0x39022dfc7ad0f7e 0x19ae3d785cf8ba6))) (q (q (w 0xa7c2b88727082e 0x1f042df84e90f76 0x116c3d681d90c8e 0xb943db807b0f6a) (w 0x1fb43d182690f7e 0x1ee3bb84a1045a 0x394a116c37b1049 0xd4729407b80f6)) (q (w 0x271422c426980f6 0x134c6e8866a88b7 0x2ff43db44d38942 0xd8c4b485e489d3) (w 0x1ebc60d84171c46 0x390401a87ad0ba6 0x1b4c329891d0f56 0x1ec26987090e06))))) (q (q (q (q (w 0x5ec3a244d389ea 0x74c0eb878d0eba 0x134c0dc817b8382 0x134e3bb84f90f66) (w 0x17243dd877f18d9 0x134c13487ad1c82 0xf3428984588b7f 0x16fc3d7445986fe)) (q (w 0x1c422dfce410ba6 0x1b6c524844b077e 0x16fc3c685d10f6e 0x1bfc379873b1ca6) (w 0x1ebc2e487bb0a72 0x1eb40ec8e410ba6 0x1ec4269877704d2 0x3a12134c4a100f6))) (q (q (w 0x36bc3a244d3853e 0x3842cf896a8b7f 0x251c26d846f05b6 0x104c2468635131e) (w 0x142c22d8e411ca6 0x1ec13487b51cc6 0x251c0a482408827 0x1c7c460844b09de)) (q (w 0xd43d68adf03a2 0x1efc28587b11ca6 0x136c3558a050eba 0x398c28587770942) (w 0x104c03d82690f6a 0x263c22c8e408483 0x9a43da8e630482 0x7bc56f407b80f6)))) (q (q (q (w 0x1ec0f3424183ea 0x398c3558b7a84d3 0x148425c898f1ca6 0x104e32387c104d2) (w 0x29e416d80e10645 0x323421b8c530b3e 0x390426d834502ca 0x104c2908e531cc6)) (q (w 0x104e13486470f82 0x11661c083f514c1 0x11e44a18ca900e9 0x6c422c837f0962) (w 0x143472a85491716 0x1d7203ac1e902b6 0x2e4416d81c7109e 0x2043dd80d5077e))) (q (q (w 0x1e342378199191a 0x145c3d185c90f5e 0x174c35a8dc7068a 0x5943e08a5513a2) (w 0x394c73186471c82 0x104c3da82690942 0x1f046648d548333 0x1eb4181836e88b3)) (q (w 0x116e0e381cd0eba 0x1eb46bb8715196d 0x11e60e381df0f1a 0x3462246c1b915e5) (w 0x236c21084db8ba6 0x1ddc30481c1029a 0x34d4729851711ae 0x14cc20787ab195a)))))) (q (q (q (q (q (w 0x108c3a2414d8f1a 0x1c243bf87cb0f5e 0xd446d853d0f5a 0x235c3bb86090382) (w 0x14cc207850f0a2e 0x2c841b4459f89ea 0x1edc32e88db0b82 0x167c3e087e50ba2)) (q (w 0x13d4299840f0f76 0xdb2335c7bf105e 0x126c71d82971266 0xd447b898d067a) (w 0x1f2c0a480f50f5a 0x1ebc3a28a4f0a5e 0x1a3c1d48427086a 0x26343d646a58d4e))) (q (q (w 0x1a9c34787cb0542 0x399405d836c8d57 0x118447b8abf0b2a 0xcf4207882709ce) (w 0x2ee3bf87ad006a 0x1d1421187af1a32 0x1a943dd859f0d56 0x1ddc0e0853b0e12)) (q (w 0x103c287851711ae 0x53441784f50f1a 0x1e0c71986348b3f 0x3d40a4861315aa) (w 0x1e340408d1b034a 0x167c3e086470fca 0x13d429d87090d4e 0x19aa359c14d081e)))) (q (q (q (w 0x1acc3d78b59085e 0x1f04323814d0f1a 0x174c3f246b38b3e 0x392388c59f0d8f) (w 0x1c443d7802d156a 0x52407a86130f62 0x1d144f18a85034e 0x1e3414485330d66)) (q (w 0x1a9c2cf87c10c8e 0x14ec37f873b0e12 0xaba072c40f09ea 0x10145b780cb002a) (w 0x2da47428d1b0bde 0x1eb436986a70e76 0x14ec07287090dfe 0x1f043df84f5081e))) (q (q (w 0x563c680810b3e 0x1ddc3a2833b1549 0x7340e081cb0f5a 0x5425142af8372) (w 0x20427a840f0a76 0x236c4ff40158f1a 0x19ac21f83bf0c12 0x20400a82af0f76)) (q (w 0x13d43c6853307fe 0x1f04323814d07e2 0x19943d640158b3e 0x10bc157874501ca) (w 0x543d78b590cd6 0xc442cf87c10c8e 0x1e3420784d9029a 0x1d144f18120802b))))) (q (q (q (q (w 0x396213842f0716 0xa7c2d485f30f59 0x1edc2b887fd0bc2 0x108c16584710c5a) (w 0x3943dd86ab0e8a 0x1c2438186a7123a 0x13d4144840f0a76 0x1d12072c64b0f82)) (q (w 0x1eb43bb875d08b2 0x7340e081c70396 0x138c20241218372 0x3464353873b034a) (w 0x39438486ff0f5e 0x354432581210a76 0x543d98d391cc6 0x13d43c6840f0f7e))) (q (q (w 0x1a7461c8678802b 0x1ddc3ae82fd0766 0x1dfc3c2874b058e 0x14cc00a8d4d09ba) (w 0x20bc27a878d081e 0x1ec468c87af07e2 0x398c02580350f5a 0x34e43d9864b0f82)) (q (w 0x1942e884e881cb 0xa7c4de87770e8a 0x1ed448585190a42 0x1ec401a87ad01ca) (w 0x103c3d78d190096 0x19546a88e631a72 0x3963d9864b0f82 0x1d2c5f0824b18fd)))) (q (q (q (w 0x22c43da80150d02 0x192c3e080e507fe 0x39641787b31cc6 0x14ec3a286ab0e11) (w 0x2f8409084230f76 0x13d4207865b0a1e 0x57c45587b507fe 0x22ac3da80150d8e)) (q (w 0x209a0a6c0e50f1a 0x1eec3a2843508e2 0x103c70e877f0cca 0x39426c84f50f1a) (w 0x14cc0a68d190f5e 0x73600a815f0622 0xc0440787d31571 0xecc64a85310c76))) (q (q (w 0x172421f802d06fa 0x1f043f281cd0f5a 0x53407283f1105e 0x73600a815f0a66) (w 0x1a943dd80bb0059 0xecc29d874b0e12 0x196c28788d70242 0x14cc00a815f039a)) (q (w 0x20bc27a878d081e 0x53468c87af01ca 0x346c57a8634802b 0x1943df86a70f5a) (w 0x1edc6d0862b0dde 0xa8430485d10f62 0x1d143238649037a 0x1eec3e087e50eee))))))) (q (q (q (q (q (q (w 0x142c28684390766 0x543da899b06ee 0x3940a687af1a32 0x563c6840f105e) (w 0x157c25885c9087d 0x2d741f4867b0702 0x22f2032c6e10c12 0xd3c1b780bb8fa6)) (q (w 0x1eb43bb874501cb 0x1ed470e81c10396 0x1da090c78d0372 0x1543f38daf0862) (w 0x48428588b91162 0x382a02ac82f0372 0xed444c849701aa 0x2ed445c85190752))) (q (q (w 0x127203bc107105e 0x356083882f0752 0x92405888910f59 0x11f440681d90282) (w 0x3541c583810eee 0x15408380770f6a 0x1561f8882f0372 0x22e43bb81d30f69)) (q (w 0x395c69c40778716 0x1eb43bb851701ab 0x71c0ef81d30f1a 0x38d401a8d388243) (w 0x1eb43a2878d1c92 0x1ddc0e881cf0376 0x4843da850b0a42 0x2e7a03bc75d00ee)))) (q (q (q (w 0x4866ba88bd1562 0x75c3da850b1a71 0x6e401a81210e8a 0x16fc3da414d80ee) (w 0xabe0ec81d5039b 0x7360e081bd0399 0x75c3da851d0dc5 0x534090874500aa)) (q (w 0xabc3d681cd0f1a 0x1eb202ac0770372 0x72c0f0878d01aa 0x1ddc29087b50a2e) (w 0x347c61f40d580aa 0x5361c589110fae 0x1f140828185187d 0x6220a6c38b029a))) (q (q (w 0x259a0c2c7c50112 0x6260d780bf00d2 0x1f240c480831c59 0xec0a6882f030a) (w 0x3943d6414d8716 0x1d140a680e59c3a 0x1543bb852101aa 0x354a02ac1b900ee)) (q (w 0x39203bc2f916aa 0x33e206acdaf0372 0x2ac04180890f92 0x9643e440ab8366) (w 0x3292055c0ab01cb 0x15e409e86730486 0x1f240c1818712ce 0x31405f818900d2))))) (q (q (q (q (w 0x390a055c0ab0242 0x2ac041808912ce 0x2c8c1a8821c8157 0x2ac01780390f92) (w 0x2ae02a81b901aa 0x7343d681210f19 0x6e40558777055e 0x27c2a7860a8157)) (q (w 0xe1c2b8837310f2 0x18b409c87b716aa 0xb9c3d880350b52 0x262423b846f07d6) (w 0x1eec3df840f00f6 0x2df44f78b0d0f5e 0x20fc67b811f0a92 0x74c3d6878d0f6a))) (q (q (w 0x6e43bb81d10376 0x1ee055875d00aa 0x286465b822916a9 0x1d469c409f869e) (w 0x77c3da8b750d6a 0x1540dc809f0f5a 0x27e03d80ab0eba 0x298c1a786230ce5)) (q (w 0x71c0e287b50f5a 0x1d7403d809f0f1a 0x1ee02a81b90156 0xdbc50281371809) (w 0xd3c3ae87b50a8e 0x1e343e181c30396 0x1ec3a280550372 0xb8c09b8694813f)))) (q (q (q (w 0x23c3398c050c6e 0x22ec45e40ab869e 0x2ac3da40d58eba 0x1540dc80d503ba) (w 0x27c50c807b0e8a 0x23c4c386728157 0x35208fc34f1382 0x2ac08f87b503ba)) (q (w 0x1d1402a81b91432 0x34e2055c09f00f6 0x131435a886717be 0x1ed43ae8549176a) (w 0x2ac3d681e103b6 0x1d1402a81b9013e 0x9543dc409f80f6 0xd043db87b30ba2))) (q (q (w 0x220413689670c56 0x369418c82970f46 0x1eac45e821d1936 0x1ec401a87bf1176) (w 0x12ec26680850f76 0x37dc09d840f140a 0x1eb443488e50a92 0x7543ae878d0f6a)) (q (w 0x1ddc0e781bd03ae 0x15403d8745013e 0x345402ac1b90cb6 0x192c4f287b280f7) (w 0xfa4042c7c11a6a 0x27e02a81b90a92 0x1e340de89ef0e89 0x145204fc777013e)))))) (q (q (q (q (q (w 0x3563d980ab80aa 0x7043c68259106e 0x74c3ae81d70e8a 0x341a08fc1b90f6a) (w 0x1d143c68259106e 0x74c0eb81c10eba 0x1f040dc809f0f6a 0x1dda04fc77700aa)) (q (w 0x341a08fcceb023e 0x1543e08359128e 0x1ffc2a38b0d08de 0x1d740e987b50372) (w 0x34d2090c777023e 0x12c4090813b847e 0x2c3467b883f0a8e 0x47c3ae81d30f6a))) (q (q (w 0x47e3bb80550372 0x75c3ae8e030f69 0x1ddc08f8745039e 0x33ac3a2409f813e) (w 0x7040de875d0f6a 0x1ddc04f878d0376 0x1ed40bd852a813f 0x1ddc04f80550372)) (q (w 0x1f043c08d06823f 0x47c0a6c0550243 0x1d7415f813a82f7 0x124451e84130096) (w 0x6e402a809f0a12 0x6163bb811f02f6 0x26ec0c28c330141 0x28f424884130096)))) (q (q (q (w 0x6e41bf850907f2 0x5ec08f809f00aa 0x1ee42e8899e8143 0x26f421e847b0c92) (w 0x1f04678898f0872 0x28408f809f00aa 0x10e401e41858372 0xc3406a899b0a0e)) (q (w 0xdcc4d28185061e 0x5ec08f809f0372 0x15409d403d8142 0x12dc05f80910372) (w 0x392421c8de90772 0x6e406a899b1792 0x1d7408f8777013e 0xf415f80a102f6))) (q (q (w 0x1040588e00807b 0xc0c2a58915076a 0x1eda020c81b099a 0x15413140a19746) (w 0x1424683413b823e 0x1d7402a87c11146 0x47c01e8745039e 0x2820bdc777013e)) (q (w 0x225c150807b0c56 0x1ebc3dd876d020a 0x266c45586910e0e 0x1efc3d880ab0f66) (w 0xbe420780790082 0x47c64c80b1122a 0x5ec41781b90276 0x1d140e7875d013e))))) (q (q (q (q (w 0x224a020c777007a 0x1042408107115a 0x3264058891505f2 0x1d7409d817b105e) (w 0x6e401e8745039e 0xf608f8777013e 0x6e4417874f1a0d 0x6f43a280550f82)) (q (w 0x18e2020c1bb0eba 0x1d1404f80410c1a 0x1e340dd875d037a 0x15408f8777007a) (w 0x4843ae403d8372 0x7543a2805503a2 0xf43d681d90f6a 0x11f44c2403d8eee))) (q (q (w 0x6442a6404186fe 0x2e5c5aa407b940a 0x259c70e87ad013f 0x2ae01e81b9027a) (w 0x60c5aa81891419 0x1a403d80ab01d2 0x6e405f80c500da 0x1f1470e40ab807a)) (q (w 0x39c1ba80090f5a 0x1a40dc818f0306 0x387416a40b1807a 0x6e4058813d12ce) (w 0x2e605c803d00d2 0x2e45028d471379 0x2e601e81b907ea 0x1eb470e81e512cd)))) (q (q (q (w 0x4f441788a9150e 0x47e01e81b9028e 0x1eb470e80e51439 0x337408f80e916aa) (w 0x6e405580b9017a 0x319438a40ab807a 0x38743d680e586ea 0x2ac05a80e71502)) (q (w 0x2d60dc803d19ba 0x2d44368ba90279 0x2ac01e81b90172 0x2e61988a04816b) (w 0x6e40638a871b89 0x2a4072411f807a 0x2e470e87ad023e 0xf44b3800901ae))) (q (q (w 0x4f400e8147016a 0x1bda05cc0ab0372 0x16408b81970332 0x20c034808700ba) (w 0x4f400e80b9000e 0x2ac01e81b9028e 0x39666e8e1c8173 0x47e01e8b550f5a)) (q (w 0x31c036807b0161 0x2e405a803d0372 0xf4074811e80f7 0x2e40738a8100f6) (w 0x67203dc03d0156 0xbfc5aa871510de 0x4c401e81b905f2 0x10d416040ab826e)))))))) (q (q (q (q (q (w 0x1d32058c0bd017e 0x6bc6e28ca905be 0x4dc098884302aa 0x1540dc80e5016b) (w 0x2e63d6807b007a 0x67408fc2431519 0x26f428f8929018e 0xdfc01e81b90c0a)) (q (w 0x20bc13d88a88243 0x2a0405e80bf0162 0x2e40908e1d1ad2 0x4c401e81b906fe) (w 0x2e63d6807b026e 0x387405a8a810369 0x1540dc80b9140a 0x1eb403d8131007a))) (q (q (w 0x38744218d34816b 0x1eb405a806d140a 0x1ec098803d00aa 0x22f403580aa816b) (w 0x2ae03d803d016a 0x39c0c187c50011 0x2ac0dc8967027e 0x1eb4072803d00d2)) (q (w 0x1ec01e806b117a 0x58442c80bc80d3 0xb7c10e83570486 0x24a40cb819d01ae) (w 0x1540dc86050a36 0x244470e40b5807a 0x1a401e835d016a 0x65205ac07b024a)))) (q (q (q (w 0x2d5438a80bd1752 0xf40dc82f905fe 0x47c06340b9824a 0x18144de8dc51252) (w 0x259c0048e1d01ae 0x2d4092803d0372 0x1ec03480b90f5a 0x65c32386f681cb)) (q (w 0x21c02e8059022e 0x7407280070106 0xf402a87c10372 0x16603d8069024a) (w 0x217c6e2827b0161 0x38744b381050f92 0x16405e80bf137a 0x49405c87ad016a))) (q (q (w 0x1a403d803d0372 0x26f40da8e1c80b3 0x4fc0758069017e 0xf405581b900b2) (w 0xc2412180c68163 0x2a0470e8605137a 0x1a403d835d0162 0x4fc07380eb0c42)) (q (w 0xf405581b900b2 0x1eb405d807a80b3 0x65a02cc03d00b2 0x2a0430980e70096) (w 0x191c3d68e1d020e 0x1543e081b90e2a 0x16c0cd4069807a 0x3ac07383810012))))) (q (q (q (q (w 0x1ee01e81b9032a 0x1a64c28069165d 0x39c0488141032e 0xc2470e8a810202) (w 0x86c03d87150f5a 0x50203dc03d0372 0x2a04048810100d2 0xb7c1a387ad1c3a)) (q (w 0x8740748dc5032e 0x1a601e81b900f6 0x1eb438a80bb06e9 0x6e403487c91c3a) (w 0xe4017803b007a 0x1a602c80a7015e 0x387454087c911dd 0x6e4034848d0f5a))) (q (q (w 0x164057802f007a 0x6ca034c03d19ba 0x1c543d68e1d0f92 0xe4017803d0372) (w 0x1ee0a6806900b2 0x6bc0918ccf12cd 0xbc01e81b90f92 0x24603d806900b2)) (q (w 0x38743d6812f06dd 0x1ec0dc814d0122 0x2ec0a040a780b2 0x24470e87ad0332) (w 0x6e401e80a7029a 0x8dc02084d08157 0x30a020c1b900ee 0x12c25a8423013e)))) (q (q (w 0xe401780ab0082 0x1ed43c6845b00d2 0x38743d6807b0372 0xf4288814d0122) (w 0xe605380590076 0x1b403588bd1309 0x1eb401e81b90072 0x29c0a680911c3a)) (w 0x73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,299608693548106155414811566105),(5,9335174025712856965339),(6,1188999232510689289),(7,1121525513992953970),(8,827042477460455760500823244872),(10,121510061916207),(16,8560262142083443318919),(21,70619618791591853543300132922932207630),(22,1080987069898670224),(24,15704932439),(26,139102583791803),(28,995379640221704225),(30,1277985),(33,139103926231226),(34,9187564039927443488925),(36,76473192180282668304949362),(37,995415378846400626),(40,20771479608897131179524977966769889294),(42,2072609),(44,84122371424289),(47,4564072061425240925225399421698192),(50,8117553798962124275826),(56,1917106),(57,69521167673662054769836182),(58,8302021240795375575192),(61,103914117668897),(66,138553230704799),(69,1786063),(70,113809252556943),(71,1013430876934512797),(72,87421443252257),(73,118210050777247),(75,8302025745496796520607),(77,542278793643029262768745480214),(80,868454),(100,8523364151432687272074),(102,18943588268311194510422012578471608343),(103,113648177664781274600841272),(104,1139534415481421978),(105,116560246309013),(106,1785889),(111,121510397894811),(113,7932942212246935855218),(118,1925198),(119,544759207414955676838015410315),(121,9150593986729276547159),(125,8634067138824441004115),(136,76473229078273864857125019),(138,842269347921617011),(141,1072082975572320985181528924174),(142,463043376060961994285355622414),(153,34155733468823776722993184),(156,1139531664957284466),(166,123705326968865),(168,10551947470165694996494),(169,19646963250823611354791942),(174,8302021239695461113970),(175,2039994),(177,8670956121169920614514),(186,66499000698567076326113426),(187,981871590655615111),(190,72544182955744959367077919),(192,76473745632143375913828466),(197,10671579251),(208,9335110971468977643692),(223,19647258389713345988214801),(228,711652313672458273),(243,2064499),(254,9335174024612942643314),(262,626472924366146531271154008233),(266,222104838832168),(273,31131758528153741401669642),(275,8264852999535111446559),(278,1117015867454496920),(281,1139547610090717298),(282,1121502422637977753),(285,100949475365900790123454481),(288,1117016413451837497),(293,1139547609419292786),(300,87421443252359),(307,9335174030110500823154),(308,14563901555),(313,15705006227),(314,8707921672961711906989),(315,579418808948415062281202778248),(316,7140022271288687504652877993533472),(319,1013430325635145885),(320,12618608887587232473170),(321,1139547609687761010),(322,8486470661086043594866),(323,279805884528870633537433624608),(328,138554170261582),(330,9150593953747551846433),(337,1017931725836279922),(338,113261375897615),(340,1540350375411466262),(341,264946674421302464850335809553),(342,132503701987442),(344,139104664068210),(345,129208120270962),(346,124808731189362),(347,132503232192657),(349,134705409843314),(350,74961702814824861019668632),(353,98968060182643),(354,1080969475564880016),(355,139104933027954),(357,139104664330354),(358,1098998718152204402),(360,118211795902578),(363,120410819158130),(365,963886882650996851),(370,1892467),(371,9335133493865563725938),(372,120410684416114),(379,37783359374302366711218200),(381,118211661160562),(389,136352328261784),(393,911198830801286066893874798640),(398,134704335839346),(406,1842040971433844776),(410,37478951172067865624117276),(420,1139547610761625714),(422,100954161410884001644273711),(426,123323420671523352985853984),(429,7600923336362504347663),(435,136905641074802),(436,986406529451376754),(437,1117027412326383731),(444,216059672625224),(450,1017933926604423282),(452,9298276030116244635762),(454,8080646800015688802418),(456,9335174018562608398450),(458,1040450275608510671),(461,1139547610761887858),(467,279801350429790208583092281358),(480,9335169523761758765171),(482,76473561092630749182853276),(484,817074581993870206836018864138),(487,70730241089747271422132338),(488,1058469622188712090),(496,32039854998553744164143110),(497,41210936217157393979016444960349552672),(498,37480722275687667310362664),(501,1139540463198052466),(507,9187564043226247241842),(510,11806997106822568337440),(512,1139534964968824946),(513,41210408780404306781052505768040062990),(517,8302007728900404797600),(521,15101272179),(522,9334903784441547784225),(526,827011653689239581708784320526),(528,29319698112917294823981070),(529,116562259992721),(532,124259646742642),(538,132505379938449),(539,9335110970919221928151),(541,15704998003),(546,12987016787981905813536),(547,13577348635934797389872),(550,1058466323049701515),(551,986407080079966322),(552,1013430325232271517),(553,9335174018015335997554),(554,130305953980587),(558,9335038901779036364947),(559,614086571874999114571829100658),(561,1135044009322422387),(562,76473745654661923538010226),(564,986399381619105906),(565,121510196109427),(572,75262126232069474487640089),(575,76472675608380615521681522),(577,100948589850123809736286222),(596,37783101264002722077868049),(597,1837521980254421017),(598,8265069173412978876431),(601,9187514494833447780466),(607,1974387),(617,130870389293264374365159455),(621,129203219849231),(635,106390084321065885076414496),(637,1135030266030686301),(638,1058472920589443186),(639,41210936217151951820151936521968410656),(641,8855364983772758269967),(650,2064475),(657,1139527816330846322),(659,1135030266232520905),(662,12987016787981636993041),(663,10551893412126692392977),(666,9335070435223637811314),(667,8338914727845094899826),(671,1139516821147631786),(680,255044967790932804961032200217),(681,1017933926738862194),(683,9335038901779036323954),(684,8634098664021563957402),(686,76473745650164368942637170),(687,8670960626972531286130),(688,36573843430029008950460454),(690,1139531664151781490),(691,12359674331350228451345),(693,8338914712448710787186),(697,132506251927705),(698,846779544618819698),(699,75264635367604908268863694),(704,6775032974612055878588697816588305),(713,8080637785666051260531),(714,6936818046560271220851),(723,1139547610090455154),(728,131955220553809),(729,111611974221965),(730,9335043406478376927403),(734,131945757810735),(735,139103321661456),(736,986407080079450226),(737,1099002568590942322),(738,9335038899576925937778),(739,76170997623370205348618379),(743,1695859),(751,34156139369260888915304480),(758,1139547610493157490),(761,1139544861982597307),(762,1139539363686260893),(764,1121515066619011186),(765,1121511768487010418),(766,1017928976990093426),(767,986406527370879090),(768,9335174027361318928498),(769,1049459124130234482),(770,1121520013012082833),(771,74961555222847426533671026),(772,986406529921523826),(773,1099002567986659442),(776,13208413754460270772294),(777,986406526230118514),(778,9003065053099081228402),(779,123709487816849),(780,1062978718233084019),(781,1049459124130619506),(782,117657944973335),(783,1139547609687883890),(786,1139547609419415666),(787,1139547610694869106),(789,299615645461887276137289482254),(791,8855486620552029077654),(792,581901340000777810079152406642),(794,117658348617751),(796,2064602),(798,87421711753363),(800,1121530463204868153),(801,911199133401720939154561433657),(802,5132066192176010650078611258933362),(811,1139531114798792861),(814,309521583996816496009782427728),(815,37783396393906147640672288),(817,871582330290318916059782643791),(820,65289705903537476936605844),(827,76473708738656327737770163),(829,8634067138824709456076),(830,145686498721798),(831,1747432393037717551),(833,222652312666118),(834,124836680667673518697349151),(835,224853617901608),(836,12987070831177165439005),(837,279807093454649707523289243680),(838,3514655),(839,3547439),(840,1085491219952566425),(841,3350797),(843,3514641),(844,3547409),(845,75264487744117670493724786),(847,3383583),(851,3547423),(852,3186983),(854,1139547609688113266),(855,13577312604387119996975),(856,3318087),(858,1139513520800653469),(859,3350823),(860,1013430323420307610),(861,279798327561762288056119066655),(863,3481903),(865,124255217016946),(866,8634067138824910782578),(867,2064591),(868,136355885244595),(873,3547457),(874,1013428677374484683),(875,542278793642921171429886263318),(876,2509133317382947574742694285992692417661698095),(877,12618608822715979284559),(878,224306009833544),(880,990912328974811250),(883,34156139261164601313984526),(885,1080959577744744497),(886,3514703),(888,116008611299462),(889,3383639),(890,14508844000472858901004302),(891,8154429267762761384050),(892,9335174026808475754610),(894,14508844018487257410486286),(898,3023201),(901,103915862507635),(902,1121502422638174368),(903,3449191),(905,9335065931623406231705),(906,106115557032093),(907,869295895300268189),(908,37783101309046414865981457),(910,69823546729544850863652978),(911,710654055225011278907630157849),(912,8634062628076712738963),(913,76473745560084678739951730),(915,34155991763778153507848224),(916,15705006261),(917,849303339624973870246088081440),(918,36574286124867380446691360),(919,1013431426891849943),(920,9335115471767922434203),(922,70729060313450380912541810),(923,34156139261156903793066016),(924,132504104632497),(925,3383631),(928,579422134970316159343226077299),(929,1080969473349263407),(933,1139547610493419634),(936,2398328957002448101393),(937,8855148803294063501345),(938,134702188085363),(940,19646778751849431402987537),(941,8670811975195317854323),(943,128655343943704),(945,255044967754003262176997064721),(946,1117015867252736089),(947,842266599142604915),(948,1013424278790725789),(949,9187464955233519591538),(952,8670983144970735247570),(953,1139513521673158771),(954,1121520566325100658),(956,986406525491798130),(957,9335174016363585175666),(959,34155733486838174628306975),(960,123709756219537),(961,869297544567668850),(962,76473745564587181741637746),(963,869297544567799922),(964,986407080079573106),(965,38884361254312894623451035647209627790),(969,1058449279075737739),(970,5131991910937064201547978931167246),(973,116010557792371),(979,72846267147486191104483442),(980,136355885326525),(993,105563720646689),(995,986376289995956359),(996,87421711769734),(997,15975173127648921772049),(998,279803768576604373966018437152),(999,16913350842),(1000,136355146842232),(1004,75264487699076176057335889),(1008,8486475169637500330190),(1010,2064618),(1011,8302030246898474532978),(1020,111225787599529898595065903),(1021,279803768576604364068803043350),(1026,16913350874),(1028,130870832168244530724995101),(1030,8154420235271450837128),(1031,986394433817034909),(1036,130868618266211813188427790),(1040,1139531115805499549),(1041,103367622153040725921095702),(1043,542281209391555010140188172302),(1044,138554573144176),(1045,279803768576604378913216659487),(1047,14832836817),(1048,1121524965713928361),(1049,11142342353119804121105),(1050,3383655),(1052,126451958292585),(1053,9150621011627119288416),(1054,69518842983037269615321177),(1056,138554170409056),(1058,1292568830941724704),(1059,3449209),(1060,3088705),(1061,299616552525263421529146122272),(1063,119311441690777),(1064,3383599),(1065,299615645461932311582263738393),(1067,13872496542763753201752),(1069,7637668203528969142410),(1070,279803768724178316658479456278),(1072,7121289985950399856793),(1074,1058466873409683663),(1075,119311240405195),(1076,1013430876330533017),(1077,11806425149669892284448),(1081,842260551761551502),(1082,1020099166546597742856454406176),(1085,14508844018487257410519054),(1089,1013430877135569050),(1091,19647258394216945615552526),(1092,1139516819335487633),(1093,1013424278857834649),(1094,842269349062525062),(1095,1085491219751624864),(1098,986375740105891990),(1101,3514721),(1102,8892344074954693935261),(1103,1445708812874547232),(1104,3481935),(1105,1013424279059439769),(1106,24181431311148993462222862),(1107,139101174472872),(1111,16913219770),(1113,1139534415280070816),(1114,1013430876666159264),(1117,1139531664957218976),(1118,106115288629401),(1119,1139531116141191322),(1120,42041297796418856933272514776873041942),(1121,9335065931622265389215),(1123,113810124980367),(1124,123709286916303),(1125,1013430876330262681),(1126,1445722008624758840),(1127,3449175),(1128,2810143),(1130,1139534415481356442),(1131,139103053766856),(1132,136345952133207),(1133,136354475982937),(1136,932333094467485835),(1137,932347937941610635),(1138,1013397887357255758),(1140,106114953126063),(1144,842260551761551505),(1147,1139516821147631770),(1149,102815008776326),(1150,1058448728715944075),(1151,986391133402873998),(1152,36574286124867380379582496),(1153,19647258394225192422604814),(1154,986406526632845459),(1155,2892111),(1156,34155733468823776454246414),(1161,1085473624679514269),(1162,66801121396443998319747208),(1163,26599578080260235488075790),(1164,8634116678970970357964),(1165,19647110820264355939139598),(1166,3481969),(1167,11806208971939372072977),(1169,34156139369243293977493518),(1171,968376734893449369),(1172,136352328261805),(1173,8634062630277010899082),(1174,126456253759655),(1175,7932816108707785031814),(1176,118208171532426),(1177,102816753819802),(1179,12987588745134313431072),(1180,8633918497494601515146),(1181,76473561110659443088392348),(1182,32340684347767820887670790),(1183,4464548965583463874585),(1184,19647258394225192691040270),(1185,117657945956491),(1186,7895922620561037049995),(1187,990912328639144095),(1189,932333094467477639),(1191,13873068562588591915064),(1192,9335137998014611366099),(1193,1139531116342493384),(1194,986406529451647123),(1195,1139534415279685789),(1198,990912328974688403),(1202,716156463526002822),(1203,87421443301514),(1204,139102985756733),(1205,986391134678106271),(1206,1139547610694828146),(1207,1013416029702013078),(1208,1013430327178813600),(1209,1017933926738837618),(1212,1139544860908855483),(1213,1013431426757140633),(1216,13577366650333239574576),(1217,118211594215559),(1220,123709622509772),(1221,968389382498336903),(1223,136904298930380),(1228,1013431426354913487),(1229,123709890977992),(1231,9187577558973267247304),(1233,9335151511563212128460),(1235,614090802156015478950530842768),(1236,869296994677686418),(1237,15436898479),(1238,1859759),(1241,9150454358654194024600),(1243,710654055225011279457386168352),(1244,123709555318944),(1246,123709286916241),(1248,123709823721632),(1249,139104060383445),(1251,105563720744993),(1253,29319845722916825407553568),(1254,986376289995956366),(1256,1139539913039519898),(1259,1013412731167121555),(1261,1139544861244612796),(1262,96718677764131256539545629),(1263,118211594494102),(1264,79167991570447),(1265,95667175546895),(1266,990912328102273183),(1267,26599578134303431016529942),(1268,120410617782426),(1269,6973675491067398676618),(1273,11806479192865420607517),(1275,36574286084320138514333728),(1280,29319698144468883111936022),(1281,869297544769020057),(1282,123709622419609),(1283,10551803340134145040406),(1287,968361341327909006),(1288,1589814654229102662),(1289,29319698112943136233275424),(1295,118761685926023),(1297,1013416031648391321),(1301,111225344855148633803726895),(1303,1121520017039089872),(1304,995415378779332754),(1307,1058469622188753101),(1308,1058466873409683661),(1312,1139513522008613021),(1314,806232304901111955),(1315,1139544861915750605),(1317,9335151508261589835914),(1318,98416425255046),(1321,23879015370781403396653070),(1322,9335110967618539217053),(1324,8117288055794293702795),(1325,15827815375333176762400),(1329,123708816728209),(1331,299615645461891771489036132384),(1333,1139540462862344379),(1336,12322934001327489499150),(1337,136902151184556),(1338,1139531664487506066),(1339,9335043399330544484505),(1341,1139544860908806301),(1343,716152614832693382),(1344,87420973490319),(1345,36573216146123571549315086),(1349,1085473625619144864),(1351,76473745650166570851860680),(1353,9335174027361318961352),(1354,34155991687204313848217632),(1356,711653963477475462),(1363,968386083359547545),(1370,100949106403997718168330257),(1371,1058466873409495179),(1374,76473192009122789901680778),(1375,1139516821147566234),(1379,29319845686869884500394006),(1380,299615645461932318730632953888),(1381,118207768879242),(1386,1058452027854921882),(1387,1085491220020125856),(1391,136352327991353),(1392,968361341193699466),(1393,139100906021032),(1394,950346942818476170),(1395,1085473625417654417),(1396,1139544862318362829),(1398,136903762043084),(1399,1008925627905581208),(1400,136903761952921),(1403,1139539913106481325),(1404,9335151500564941340840),(1405,1139547609687875765),(1407,1121524413810245804),(1410,1974499),(1411,130306826453197),(1413,118211594469399),(1414,1013430876665798801),(1415,986403230916870298),(1419,569517707961641409315949715604),(1421,932332544308994191),(1422,1121520014622720153),(1424,120409073868934),(1426,121510599155912),(1432,869298093987979421),(1434,842266599142613106),(1436,1013397337601654926),(1437,12987052816778589241376),(1446,1008893188151312417),(1449,869293696008650897),(1450,106114953126033),(1452,13893197949),(1453,134155586912370),(1454,120410953375858),(1455,10671579261),(1456,134154512908402),(1457,136349642924089),(1459,11806479192865420779552),(1461,129205167022126),(1462,123709890822301),(1464,986403780672577695),(1465,102816485294234),(1466,1139534415279661201),(1467,986394433816969373),(1471,1058449279075868826),(1473,981904030141407378),(1474,124259378307186),(1475,139102986346675),(1478,1013412731167154318),(1481,869291496448450713),(1483,106115020071065),(1486,15532703509397612847192),(1493,1008893188419747873),(1494,1139531116342476954),(1497,9298023808193931870364),(1498,1139534415279677597),(1500,8486470663288824971398),(1503,75264635318065312367788238),(1507,968376734960574611),(1508,986376289995858059),(1510,76473450488742895968469198),(1511,1695856),(1515,1925222),(1516,76473561187221736735260878),(1517,255042247670909129261354000398),(1518,986404327542382734),(1519,1139531115805270173),(1525,1013431426220679325),(1526,1013428677307007133),(1529,1049465171377447046),(1530,1035947225669755014),(1531,927828394320977935),(1534,12322888959833724805134),(1535,279798327746243231345021263889),(1543,986391685037899935),(1544,968383331963191431),(1545,6604650535400697315462),(1548,76170628652458287555674268),(1549,1925232),(1552,126449676312647),(1553,129198455382087),(1554,435806883542358030672054009992),(1555,79170139185167),(1557,9335151511563211866284),(1559,34155991687204313848209440),(1560,124258908258418),(1561,1121502421899878560),(1562,102816350888050),(1563,7969961829221736317074),(1566,111225640025577860217970735),(1568,1139531114798727325),(1569,1139516821147680944),(1570,1139547610761617589),(1571,10551929459065653248025),(1573,1085491220020134100),(1575,1139544862318485692),(1577,990912328639144093),(1581,136349643120727),(1582,1117015863091470423),(1584,4564077006535383658608659358941318),(1586,106114214731921),(1588,120406858768467),(1589,1892398),(1590,1925166),(1592,720663362090942603),(1594,8855450582408893153424),(1595,9187491979034602627275),(1596,103366643605651),(1597,1139543211641364653),(1598,1139540463198101692),(1601,136353804386393),(1602,13872496542763753201720),(1605,15089576277628300705802),(1606,990912328102273181),(1607,869297544769044625),(1608,995413729243398294),(1610,136903225057464),(1616,1139513522210095258),(1621,1523819),(1622,1917114),(1623,1974318),(1630,11806425149670160719904),(1632,2398328957001978265617),(1634,9150688561780017922200),(1637,1013416029702013070),(1641,106390084321065885076029457),(1643,1121530462734917785),(1645,1013428674152865937),(1646,123705595469969),(1650,1013430876128936089),(1651,1013430876934668495),(1652,1121528813467697312),(1657,1121520016233332893),(1662,995394484165582994),(1663,8855446079355061403737),(1665,842271545871089778),(1667,1785981),(1668,2398346971400487747601),(1669,62871559003796005113151628),(1673,102816485367922),(1675,75264635291046463315312792),(1676,113260301246479),(1677,10551893420373096783894),(1681,1000352270272777440785355505693),(1683,279807093454708262015361998880),(1688,279803768724178326555694850080),(1689,91278068836016347458822161),(1690,2064570),(1692,1786042),(1693,66800826302568819349110920),(1697,7464674484083645453358037196857361),(1700,1121530463137374361),(1701,126455515504783),(1703,7600770206280807202849),(1704,1917146),(1707,15680867498409660645424),(1709,1080963428250927248),(1712,869297544030847121),(1715,1008911880251703329),(1717,711654513232846881),(1720,1139534414675697817),(1724,869295894964707473),(1726,8043708236831480209423),(1727,7121285486748886106257),(1728,255042247670909137507758366745),(1729,34155991763778151293124625),(1730,7121285482350571135129),(1733,986402128519151755),(1735,986394431937814670),(1738,15906685155),(1739,1053939631262097546),(1740,138554169753616),(1741,1139534415481471184),(1743,5030631860934444735308793803636880),(1744,100949475365900790123339790),(1745,12987016787981905428497),(1746,869290946692645017),(1751,139103321661585),(1752,128657894359136),(1754,100949475365906288218857486),(1755,299615645461891771488432029721),(1757,846779545021571229),(1758,57128054056024804384047118),(1759,1589788262728417302),(1763,1139531116342124698),(1764,1035942827086372998),(1765,1035941177348661382),(1766,569517102945257196904988704902),(1768,12987016787981637378080),(1772,990912328303599755),(1773,8302021240799134081227),(1774,986391685037818015),(1775,702645114417717281),(1781,8302021240249109840075),(1782,7637672709877576908938),(1783,15436898511),(1784,1859791),(1787,1013430876934234265),(1789,1013430876934512799),(1790,1013428676837245085),(1795,932332544376094855),(1796,968387730009702535),(1797,534854175943384603354314457224),(1798,118761685377159),(1799,113259361591311),(1803,864778000343957537),(1804,106115422740637),(1805,9335174029561348718773),(1806,123155906043937),(1807,1013428676904624273),(1808,1892477),(1811,1013430327178756256),(1814,720663361889706122),(1815,614083246369642890816723869847),(1816,1121502421430042769),(1817,869293695672983697),(1819,11807033183448947097632),(1820,11807033205445018124320),(1821,986406530055569587),(1824,1917043),(1827,12987516696336636960800),(1828,1013428676904345745),(1832,65289410679054060817121415),(1833,1523827),(1834,1013430875927601309),(1836,106690101873919229694304270),(1838,1139534414742790297),(1839,1139513521471742109),(1841,1785971),(1842,869298094189404320),(1844,12322780866295170981919),(1846,1080987069696835665),(1849,12322933991431280402446),(1850,9187491975182486315086),(1852,1695790),(1854,113643491678320666228826199),(1857,12987052816778924843040),(1858,130869134851607621483626527),(1859,1139531116678127770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573984 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a409a8b5506e9 0x218201dc03d0372 0xe40ce806b016e 0x24470e87ad0076) (w 0x6e402c814d00f6 0x259c09e4039807a 0xee5c98a59048a 0x1efc31587190141)) (q (w 0x1ebc20782a10f62 0x15243dd84bb099a 0x1ed42b9854710d2 0xec3c681cb13c6) (w 0x1eac38a8da50f46 0x1f040dc8a0306de 0xe43a2803d00aa 0x72c67287b48077))) (q (q (w 0x9f40378b310f1a 0xec45e834b033a 0xe43a2803d0372 0x131443380848077) (w 0x7843da8df70a92 0x6e401d87ad0f86 0xee01c874500aa 0x1062d583c30dcd)) (q (w 0x1ed402cc50d1a0d 0x1543e087ad03c2 0xec01c8745007a 0x1f0402c802c80d3) (w 0xec01c803d00aa 0x51c48988bc80d7 0x1ac2b98441076a 0x1a401c803d0372)))) (q (q (q (w 0x1ae01d83f1105e 0x244c10e87391725 0x1ed40e5878d172e 0x1b601e81b9111e) (w 0x1e3409f8b1b1b1d 0x11240e583b50a4e 0xf402a81b90f6a 0x1d14417806d07e2)) (q (w 0xe401e806b17d6 0x228a035c0690076 0x2384004406d8a3e 0x18f40dc894b0f92) (w 0x1b43da81cb0f1a 0xe43a2803b00d6 0x34d2037c069007a 0x14c0ca80778676))) (q (q (w 0x1540dc815718e2 0x1b43da81cb0f1a 0xf401d806900d6 0x1342029c0390e8a) (w 0x2034181818b0096 0x5c293813d027e 0x240d881b5112a 0x18f4037805312ce)) (q (w 0x1b43da81cb0f1a 0x6e401d806900d6 0xe43a2803d00aa 0x6e45af81b08077) (w 0x14e4b380550f82 0x151c0c983211a69 0x1d1402a81e10f6a 0xec0d881270072))))) (q (q (q (q (w 0x55c0dc81b300b6 0x24540424069807a 0x49402e80690f5a 0x6c40d98123024e) (w 0x1540dc805302ae 0x151a029c03b007a 0x1f040dc806980b2 0x1e340e587b500aa)) (q (w 0xe43a2803d00a6 0x4dc5018d3480d7 0x1f0c01d805500d6 0xe601e803900a6) (w 0x21201dc1b90a91 0x1e34077807507b6 0x1d7402a87ad038a 0x6e421684330072))) (q (q (w 0x9fc3d94053807a 0x1f040298d350c96 0xec029c03d00aa 0xf402a87c100b2) (w 0x1e3403a8d068077 0x1f0401d87450386 0xe43ae803d00aa 0x1662318dfc8077)) (q (w 0xec034c0690f81 0xee0dc8055007a 0x26ca035c89d0a8d 0x1d145aa847900ee) (w 0x77c3d681b903ba 0xe43ae803b0f6a 0x2cc201dc055007a 0x71c3d6878d068e)))) (q (q (q (w 0xe43ae803d03be 0x2a40ca406d8076 0xb8406a815b1b1e 0x1d143c683470e2e) (w 0x7740e3806d0f5a 0xf40dc87b503be 0xee01d80390eba 0x354036c15b0d71)) (q (w 0x1be01d803d0372 0x14342a380530a91 0xf40e187450076 0xe43ae806f0f1a) (w 0x1543e08d070372 0xee0ff8cda8073 0x20bc6298a7b0c71 0x181466e83b1198a))) (q (q (w 0x26f4237861703fe 0x21244a7403d8076 0x13f43d68adf06c2 0x148c1738327069e) (w 0x26f43dd803d1a6a 0x33746418039087a 0x104c30b81ff0c0a 0x143431c403b8076)) (q (w 0xec2a4803d8a42 0x2704662403b83fe 0x138446040539166 0x1eb456f89b7188e) (w 0x192c3e08521006a 0x1e3431a86590f56 0x1ec43ae87bf0072 0x1ad428a406f9906)))))) (q (q (q (q (q (w 0x13640378d3903d2 0xd3c029867280df 0x43c640538402 0xf4c4328bdf0896) (w 0x14c3d68adf0086 0x14343d8875d0f7e 0x669a806f0f66 0x7a431a88c10fc9)) (q (w 0xf4c3d68adf08a2 0x314c646827f0896 0x1bc3d9850d0002 0x1efc01c87b11906) (w 0x115c6ed8ce68003 0x14e2868c53191a 0x394c02184370abd 0x428680531a6a))) (q (q (w 0xc9c1b040018116 0x306a021c7ad15be 0x1efc3d68adf0db2 0x34d2029c7a30f6e) (w 0x2b5c4d3833b069e 0x13542ea80530402 0x14e250803b06fe 0x1ecc037c5210a29)) (q (w 0x1ec47078bda80ef 0xe472a84b70f1a 0x1ee25087af0076 0x1ec401c89170f19) (w 0x7a42e48d9e8123 0xe1c250803b0122 0x1ec02989890f62 0x17443db80770eba)))) (q (q (q (w 0x31b2029c0010f5e 0x43d7805300fe 0x242029c03b0e8a 0x1de25087b11846) (w 0x1dc4c483cd0dc1 0x314c65640778826 0x1ee209850d16ba 0x1354541837b01f5)) (q (w 0x1dc362807b0f62 0x14343d787bf0eba 0x354203bc78d0826 0x30843d8405380a6) (w 0x1d403b407b8b96 0x401d874500a6 0x1d45c68d3880a7 0x14c03c807d0f1a))) (q (q (w 0x43d7803b0e8a 0x7a45da806880a7 0x1b60f4806c80d3 0x1d60cb81270361) (w 0x1b403a81591a71 0x132c28f876907ea 0x7a40348053140a 0xfcc1cd808480d3)) (q (w 0x263c261882f10ce 0x1d60f4806919e6 0x1ecc03a8bb50a29 0x2ed402c407580da) (w 0x1a467980750826 0x1b9c3d7405983d2 0x16a41df83d313c6 0xd1433a8c8d14aa))))) (q (q (q (q (w 0xa9c7298e631c82 0x15143a287ad081e 0x79c2908b75011e 0x104c02c878d0f76) (w 0x314c4a887c080d3 0x3904323850d1896 0x1a42098e531cc6 0xbac2b78a9480d3)) (q (w 0x1eec31f863b054e 0xe542e58ce708e6 0x1d6517840f0072 0x1de34f873b0b01) (w 0x1e9a042c50d0095 0x12e40428c4b07ee 0x232c4bd8bec810b 0x57c000c00103f6))) (q (q (w 0x27e25d85468123 0x2812050c64d0f55 0x17d44d986750b72 0x1484100834f011e) (w 0xd4c0d08cac811f 0x19bc33a87950576 0x103c32c83f30f66 0x151c2a48053140a)) (q (w 0x1ebc3d580391382 0xec70780690a42 0x1e3404880a10f82 0x14ba053c15f00b2) (w 0x7ec3ae86350e3e 0x1efc01c8481014e 0x24401d87450f5e 0x23c3d680590f1a)))) (q (q (q (w 0x1f0403485210aca 0x306a053c15f0142 0x1ee43658e37054e 0x1ecc0a886550d3e) (w 0xe4029854500ca 0xec70787450f56 0x1eb402c878d0122 0x1a42908565011e)) (q (w 0x1ec40af80a10f82 0x7ec04f4065814e 0x148405387b100ca 0x19d2032c0a10f82) (w 0x14541a28e5d07e6 0x19422887b3140a 0x11443d9806f0a8e 0x1bc2a3409180ca))) (q (q (w 0x19422887b300a6 0x36845eb409f8122 0x1a8c15588a10f72 0x39d4297807d0836) (w 0x12e426187b10c6a 0x1eec04f806f0a8e 0x1d1402c878d0072 0x19422887b30076)) (q (w 0x33a2037c0910eba 0x1aa022c06f008a 0x244037804500a6 0x1ae03b86ca808b) (w 0x15143d1840f123e 0x1be01c87a70bb2 0x1e8c38f85d50fc9 0x1ec431a852f1982))))))) (q (q (q (q (q (q (w 0x2b7c3d7803d00de 0xe43df800100a6 0x1d1403480590f1a 0x1d7410087ad0076) (w 0x3232037c04503f6 0xefc26f87b30a1a 0x228403284090916 0x14bc35086a3119e)) (q (w 0x21403d87b10c6a 0x1e3401c87af1c1e 0x7ec01d874500b2 0x1734034806f008a) (w 0x1d434d8ce680df 0x32343d940758972 0x9bc19a864b16b2 0x1d6468482f105da))) (q (q (w 0xf403a86351982 0xe400085db0f46 0xc4402c878d02f2 0xec3a2806900ca) (w 0x7ec3ae82010f5a 0x159a000c06f008a 0xefc5ae84050c6a 0x100a01ecc8d18a6)) (q (w 0xb1c0298e3700d6 0x1a4032803914f6 0x8043d682a703f6 0x1643c68e0f008a) (w 0x1eec00087af0836 0x1d601d874500de 0xe4029806b1c6d 0xa9c0fd80590f1a)))) (q (q (q (w 0x106c02282010f5a 0x1bc3dd80010f5e 0xd92029c03b0e8a 0x1dc365871b0c86) (w 0x1e3401c80530972 0x8043d682a700b2 0x43d7841b008a 0xec3a2806f0f76)) (q (w 0x1ecc03a851480a7 0x1940348039007a 0x1ebc20d878d1c1e 0x1d1403787bb0002) (w 0x1140fd80590076 0x15042a1802a807b 0x14bc01e86a316da 0x1ebc70780530c6a))) (q (q (w 0x1eb403787bb0002 0x1d14022820103f6 0x1643c680390076 0xae2e9804a8003) (w 0x178a01dcd6b0f2d 0x32f414f86cf123a 0x153c30785c2807b 0xe0c3db861110ae)) (q (w 0x181a022c44f0e3a 0x2d842f9867101b2 0x215c2ef860f0b52 0x253c3d78adf0ae2) (w 0x17442e9884f0f6e 0x32442e487bb008a 0x20d4287851316ba 0x14e438088470dfe))))) (q (q (q (q (w 0x1163df803909ea 0x25cc36180d90c25 0x17fc6cb40538a6e 0x2b7c621832111d2) (w 0xe243da872d05d6 0x2bb44c487bf0f52 0x154c01c84a1109e 0xe1402985c30c1e)) (q (w 0x13bc27a89e90aaa 0xadc060405996ba 0x105c20c87bb0e8a 0x194508853a80cb) (w 0x142c3f240698072 0x15c03487b500d7 0xe0c1d787af00ba 0x1704227838d0012))) (q (q (w 0x13d41df860900b2 0x13bc1b489e90702 0x30d42a98b5d070a 0x1662aa805312e6) (w 0x1424583873113d1 0x2d7425c89890712 0x1eea034cb8512e6 0x68c2e686a1173a)) (q (w 0x1edc33a85970cf6 0x8b426b861b0ada 0x183c01c82330f7e 0x1a45c284a101ea) (w 0x5242e186e1089e 0x251c3c68973062e 0x5cc2b581090046 0x2d7424f805309de)))) (q (q (q (w 0x1f046df868880df 0x1ddc0a4878d00de 0xe462984ef128e 0x12845ae849f01ea) (w 0x14c22780690f6a 0x24226805880df 0x27a457685c10e3a 0x14c4b98c3516ba)) (q (w 0x3045aa820e80eb 0x262c00d8e0f017e 0x69407a8079093e 0x1a7c3c680390346) (w 0x128429c86ff02de 0xfc41fc85c10ed6 0x5940b985310ad6 0xe41c480750292))) (q (q (w 0x14cc029855316ba 0x68a03bc42909ea 0x1c2464886a701ea 0x1ed403b85390a26) (w 0x1e342e084a100d2 0xe40b9816f0ad6 0x1de27a805316ba 0x12842b6804500b1)) (q (w 0x180c2e08983004a 0xe2428587b50c26 0x1665ae842900ea 0x16400485ff08bd) (w 0x14c4b98c3500ea 0x52403b40598852 0x194509405980b2 0xe043d787b507de)))))) (q (q (q (q (q (w 0x12845c2806910ce 0x17041c983970036 0x5cc1c1856b0ef2 0x1b84277806f077e) (w 0xe42a9805300b2 0x105c563401b96ba 0x172c3e087bb0a0a 0xe429984d70736)) (q (w 0x10c33a40598f1a 0x1b2c32487c114d6 0x12e401c81a30d3e 0x3d408480590f6a) (w 0x1ee42aa8399093e 0x2c1c1e583cd0f5e 0x1b8400d837b06fe 0x1ddc2e084ef0292))) (q (q (w 0x2d744a3878d18a6 0x16615989188087 0x1ebc3d187fb1835 0x1642aa83d30baa) (w 0x1b8400d803901ea 0x2d744a3878d0942 0x170402189890f6a 0x1e8c68c8a5280b3)) (q (w 0xe0c3d7867b0baa 0x10c02c849f1316 0xefc01c89470f1a 0x2d7427781490dc2) (w 0x284c20b8c1a8087 0x1ebc2aa86310f6a 0x262c1c183930732 0x6c5ae8039093e)))) (q (q (q (w 0x170425086e1077e 0x1ebc6e88c1a80b3 0x170425086e107a6 0x140ba80010f6a) (w 0x1e340d1869f0dfe 0x3d401c8043021a 0x2d74277814900b2 0x1ebc2e5893680cb)) (q (w 0x1bfc03285550bae 0x68c000869f0f6a 0x3d4086878d02ea 0x1704250804300b2) (w 0x52400d8039000a 0xe72021cb5d09de 0x11dc1c083cb0ad2 0x127c3c48b610756))) (q (q (w 0x10c00480d701ba 0x2d7437084ef00c2 0x26ac3d140438036 0xe0c4848d190732) (w 0x2b1c58587af0072 0x5cc0b780090f1a 0x1bdc0a48d3508d2 0x6c5ae88d7164a)) (q (w 0x1cbc3da841709ea 0xe425087af0086 0x26b43fd87a280b3 0x19601c816f0f1a) (w 0x17643d68d230f45 0x17fc0088abf0d62 0x1941b483cf077e 0x14c402285550ab6))))) (q (q (q (q (w 0x11d400d848102f2 0x1cec38486d3082e 0x1cbc3da8dd10dfe 0xe8c01c84a10f5e) (w 0x324407a84bd0f7e 0x2d74021805906f6 0x174432e87b680cb 0x145c3e086490f72)) (q (w 0x105c27a80650eee 0x12843d7872f0f6a 0x16425e87bf0086 0x34d40228cac80cb) (w 0x12f4250872f0f6a 0x1eec032804300b2 0x6c6f8801b160a 0x2d741ca8dee808b))) (q (q (w 0x1d1202cc0450036 0x22843c080659ce6 0x281c42e86a30f6a 0x1ddc3c68c371a32) (w 0x11340b1816d0f56 0x168437b80d70012 0x15a43dd87a30aaa 0x1643d78b05135a)) (q (w 0x113c3c4838301ea 0x10c27a80450b82 0x6e01c8b5d0036 0x36843da85bf1905) (w 0x233c45088230912 0x57c35086a30f7e 0xe1c01c8d1b1a6a 0x10e04087b10f6e)))) (q (q (q (w 0x1e043bb8bff0e89 0x236a022c0390002 0x1143da890902be 0xe1c04080430c6a) (w 0x1edc3d787bb0f46 0x17442e985c90baa 0x67c3d587b10072 0xb4c19a40438036)) (q (w 0x32f414382710472 0x1b4c20b8a2b10d6 0x3744381891d0e12 0x25e44ae8754808b) (w 0x1143d68035101e 0x172452a87bb0f46 0x173c3e087af0a2e 0x194c72086471cc6))) (q (q (w 0x5e401c84a11ca6 0x11620987b504d2 0x45202cc63706d5 0x103c2f0406982d6) (w 0x1d627a844480df 0x103203bc33b06e1 0xb0a03dc0870846 0x1d9c49c826b0436)) (q (w 0x21618e807080fb 0x1c418e89a30fc9 0x24204fce410123 0x268a048c5cd09ca) (w 0x1f94038831d002a 0x1e8c2e98091081a 0x19ba048c5cd0bb6 0xfcc1f887e5010a)))))))) (q (q (q (q (q (q (q (w 0x390404883cb081a 0x45c00e80250ba6 0x268c402408581b6 0x11cc518837f0ba6) (w 0x173406d808508ce 0x2467208b5c810b 0x174c6a885d3010a 0x1eec6d187b4810b)) (q (w 0x37ac20640a18e8a 0xf7a053c4571192 0x3542054c40d0daa 0x26642a540a7814e) (w 0x22ba055c20710d2 0x122057c8c905ae 0x11bc23880af0ba6 0x2bdc57c40af9192))) (q (q (w 0x174c40240498092 0xc2c2c3824f0092 0x175c0118019133e 0x109406d81ef0226) (w 0x11c46fd82c508e6 0x10b42ed808508de 0x232416882d70856 0x11bc2388547015e)) (q (w 0x2e0a011c5cf1192 0x222c2a585491336 0x12606d811303de 0x124c2a581ad014d) (w 0x29e0118085091e 0x10342a284e50151 0x1b4c3a18e388153 0x22d437d8ccb0372)))) (q (q (q (w 0x121c27284eb161a 0x12845c1846f18ee 0x10343d185cd0152 0x26401281050bb6) (w 0x29c3d880490006 0x21406d844b01ea 0x28c2011c5d30046 0x434378404989ca)) (q (w 0x1c146694099810a 0xf5c6a840a79302 0x27a04cc09907aa 0x2642e680db0092) (w 0xdfc1e58466813f 0x2a42e9809e8153 0x21204cc0db0132 0x129c36b409f95ca))) (q (q (w 0x4343d88db10ebe 0x8c07a809f0de2 0x27e2e98099010a 0x1d94054c6d70f69) (w 0x2c3c41783b30c76 0x1ec40128105081a 0x24e45ae8735063a 0x36c07a809f00fa)) (q (w 0x174c04284f10046 0x1b5a012c0990bb6 0x18fc3da87b111b6 0x1e2c096812b063a) (w 0x36c07a81130b26 0x174c04281b30046 0x9400180990bb6 0x1f42012c5d30122))))) (q (q (q (q (w 0x1ec46d8815f0136 0x3d42e980250122 0x36c46380990046 0x122c3d84023810a) (w 0x112c07a83830926 0x1c453a87ce804b 0x139c06d85d300fb 0x22c011808502de)) (q (w 0x107c05340238072 0x1ee43d987450f82 0x2d6a042c7b50f76 0x5fc033408b8c1e) (w 0x1a5c34680a3034a 0x19c3608d3280cf 0x16bc2d686dd0d26 0xa841d3846d0bca))) (q (q (w 0x32c33e800c80cf 0x69c0d280a50026 0x1a9c34c811b051a 0x14ec03387250d1e) (w 0x350a006c2a10a5a 0x1c24381868f123a 0x28a006c2a1001a 0x20cc02386c10d2e)) (q (w 0x34150825710f6 0x2ba4576400d80f2 0x19ea009c2c70d5a 0x3dc64540478a62) (w 0x4e025801280cf 0x6da048c8450349 0x5bc04cc10d0112 0x1e447f8e528137)))) (q (q (q (w 0x1754152409f9cc6 0x1e8c04f84da8147 0xc9204fce410baa 0x2c8452689550b4a) (w 0x39047318e530012 0x43405140a5813e 0x390404f80a50ba6 0x28e5c382c2813f)) (q (w 0x12b42818d270f5d 0x2dfc02a87a306b6 0x16a42db866d181e 0x2afc2e984f50a16) (w 0x9940b98ab70c32 0x398c04f83d91ca6 0x1e3a02ac1e71c82 0x7243b087470386))) (q (q (w 0x191441885ec813f 0x2d743b8855e814b 0x1844a987ce814f 0x3741cc800902e6) (w 0x2d7430989df093e 0x1e8a030cd5100e2 0x2be2b884af1b06 0x14f2058c4550781)) (q (w 0x33fc33140b5894e 0x232422140b79026 0x26e464a8367137a 0x13341818cd70a96) (w 0x40c24c40b9840e 0x2f61f88d3a8177 0x103205fc1670ae9 0x16200fc027003e)))))) (q (q (q (q (q (w 0x67c113402785c6 0xffc20e403b8076 0x30e253855080b3 0x13c2028c64900a1) (w 0x3562e983d500d6 0x18d43da8c5d0dad 0xebc3a58e0b01af 0x13cc2388bf517e6)) (q (w 0x164c3d884f10a2e 0x2fd4417840c81bb 0x267c1d6863a81cb 0x3a0c2078279081a) (w 0x18ec46d40e78a76 0x1ec41c18bf3090a 0x3a400a840c81d3 0xc7407386ff0de6))) (q (q (w 0x1ec407287b50062 0x1e8c00185cf16ba 0x112c2e685d30bb6 0x362c2eb84f109ea) (w 0xe41ea84f30046 0x174c1ea84f100d6 0x1eec14f89ca802b 0xc9c3d687b511b6)) (q (w 0x34c6e689291856 0x1ec41078031063a 0x1ac10180d680d7 0x13d427982d701ba) (w 0x142c1b4839f0f62 0xea035c4f10a2e 0x1d2c03581b91c16 0xebc363850b0a2e)))) (q (q (q (w 0x362c03d839f17e6 0x175c01182d701ca 0x173c1b484f309e2 0xc2e980150b9a) (w 0x176c3d183d5000e 0x1ee420f800c802b 0x1ed43c687450f76 0x21c2ed87a30b9a)) (q (w 0x35401c8015012a 0x139c03e400d8ba6 0x5cc003843b0bfa 0x175c2e98555001a) (w 0x565ae84ee801b 0xb6a01dc1ef0d21 0x31a429c406b98ea 0x1b44379889b090e))) (q (q (w 0x92c317407b8d96 0x105c413407d8e96 0xe1c2538916810f 0x3562858138812b) (w 0x102a06bc7250bcd 0x152c2a387e70156 0x72c3d040ab8976 0x18206ec8170eae)) (q (w 0x377c3d640618ba2 0x39e4ef838081cb 0xa12074c4c10d59 0x16e41cd40eb8206) (w 0x26a40b48a4481df 0x3ee27a8e8281ef 0x406230810b0931 0x1e8a030c0f500c1))))) (q (q (q (q (w 0x2c3a5410384b6 0x334500400b8d5a 0x24fc3308900819b 0x1eea085c2f50cbe) (w 0xb5c3ba41178f9a 0x2bc42dc86008237 0x107c43a411f899e 0x140429d4121854e)) (q (w 0x12ac1aa41238822 0x48c1768687024b 0x4be2e88cac824f 0xa7c3758daf0edd) (w 0x9c41f241318f46 0xbcc1af84470bce 0x1ba09ac57105de 0x128433785450b52))) (q (q (w 0x247464286330c1e 0xd8436686cf108e 0x270415e406f8ae2 0x36bc30b81ff137a) (w 0xfb44d141378a42 0x4f618e866f0277 0x29a0a0c5b11675 0x163409940a78a16)) (q (w 0x172465641338bbe 0x32b47298042828f 0xf8420440439a72 0x4420a6c0ff17fa) (w 0x44651b8a470576 0x1ab2074c04b01d1 0x248a0a8c0ef15da 0x55614f894112d2)))) (q (q (q (w 0x1c720abc4530015 0x5861bd837d097a 0x2d7416384530aed 0xb1c2298bbe82c7) (w 0x17446a8416796ba 0x151c70f899a82eb 0xbec08741798412 0x25c2087c49d092a)) (q (w 0x132c4cd417b840e 0x5ee10388cb02f6 0x182a0bfc2070d21 0x5e43a241838b36) (w 0x14842b2808e830b 0x1ecc0be87ae811f 0x8cc07089a882fb 0x3dc03840e18b4e))) (q (q (w 0x34e4021878d0ba6 0x5b41ec859281ef 0x118405d416d800e 0x181c1588e2e8177) (w 0x1b845b085131922 0x2d7448285a11352 0x1574619405380a6 0x3846ca8349114e)) (q (w 0x1ec41c380cd11b6 0x1edc3da87ab0036 0x394c2e88d351a72 0x3dc3d787b50b62) (w 0x332070ccad0b92 0x60c27640cd870e 0xe0466289c308de 0x5a408882cf140a))))))) (q (q (q (q (q (q (w 0x151c4e088831176 0x3560fa850b01aa 0x8aa07bc44b0db5 0xa2411741698512) (w 0x276144809c830f 0x1e8a0c4c28904d5 0xa4c3d1418f84c2 0x64e14485dc8323)) (q (w 0x1e8a0cac2891259 0x4543d14197935a 0x6661448abc822b 0x356a0cdc2890c29) (w 0xa2449c419d8512 0x6861448734833f 0x1c820d6c2891a95 0xa246cb41af8512))) (q (q (w 0x6ee1448276836b 0x1e8a02fc28900bd 0x24c3d141bd911a 0x1a603487a28127) (w 0x4c2057c289015d 0x2bc5eb41318512 0x7b43ae8c1b0072 0x3840f8874518da)) (q (w 0x1ed4021878d0072 0x2bc0af87be815f 0x352057ccab0f72 0x10c3c681f500a6) (w 0x1eac3298d39015e 0x14e0af8cad1a6a 0x1ccc44d80391ba1 0x271a057c5710c66)))) (q (q (q (w 0x9d206ac1b912ae 0xf3408886750576 0x142c52385b9146e 0x13b416c818281c3) (w 0x11bc1f58673078a 0x3843898381198a 0x1b444185471382 0x1dea070c0530a16)) (q (w 0x12a088c6f90bf2 0x187a0a8c15102ce 0x3ba0b3c4f5064e 0x4460888af10a4a) (w 0x263c04f8a631c2d 0x250a06ac0d5099a 0x22fc547418383d6 0x1d41cd41c191ae))) (q (q (w 0x1a2c36885a91136 0x16a46934075997a 0xc9c30f834909ea 0x1e743c8807580ea) (w 0x4a0e1c78f0f2e 0xb5c277401382c6 0x10e021878c82c7 0x32b203ec02300f9)) (q (w 0x28c435641c58ba6 0x6c69c41c79706 0x31b465641c99ca6 0x34d403a88da8397) (w 0x1ebc2d887b7019a 0x71402987ad0f56 0x7243d881cb1ca6 0x3363da87bb025e))))) (q (q (q (q (w 0x1ba0e2c4cd0d59 0x142c07087bf0482 0x6c69a8cad02be 0xca43db86530086) (w 0x1eb43d580010eee 0x34e406687bb00a6 0x13c402e809c8087 0x14340ad89cd0f8e)) (q (w 0x4bc021405383d2 0x1be37784048087 0x3360f98e491c4d 0x130c264899b1619) (w 0xe402140cd819a 0x38609181248087 0x14e2021c1470085 0x1512091c36102ce))) (q (q (w 0x71c11941258096 0x371c22a8676825f 0xd1441086570a2e 0x10a0a3c04302ca) (w 0x1e6c495415b96ee 0x10c5b98325022a 0x57e1648042822b 0x10a0b3cd130085)) (q (w 0xcfc02141c9866e 0x73612f80428397 0x10a0e7c2650085 0x340c02141d196d6) (w 0x5ce0b9804283a7 0x10a0b8c1710085 0x5bc021416582ca 0x5ae0b5804282df)))) (q (q (q (w 0x10a0eac31b0085 0x56402141d7862e 0x766190804282b3 0x10a0edc3230085) (w 0xd1402141dd863e 0x786192804283bf 0x10a081c1030085 0xcf4021418f831e)) (q (w 0x7a619c804283cb 0x10a0fdcc350085 0x97402141ff862a 0x8261a180428403) (w 0x10a107c8fb0085 0x275c02142279266 0x8ae55b80428453 0x10a116ca8b0085))) (q (q (w 0x2bdc021422f95aa 0x8e657d8042846f 0x10a11fc47f0085 0x2cd402142418a6a) (w 0x96e535804284ab 0x10a12ecabf0085 0x15ac02141998332 0x986607804284bf)) (q (w 0x10a131cc430085 0x1654021426590e6 0x9ae622804284d3 0x10a136cc410085) (w 0x1134021426f978e 0x9d663c804284e3 0x10a11ac2350085 0x328402142778bf6)))))) (q (q (q (q (q (w 0x9ee29f804284f3 0x10a0cdc19b0085 0x35fc021427d95c6 0xa166b0804284ff) (w 0x10a144ca030085 0x23c4021428d991e 0xa966ec80428527 0x10a153cdbb0085)) (q (w 0x249c02142ab9b0a 0xac670c8042855f 0x10a0cfc19f0085 0x323402141a18342) (w 0xaee47e80428567 0x10a15ec9790085 0x279402142bf928e 0xb166ee80428583))) (q (q (w 0x10a164ce5f0085 0x6bc02142cf9186 0xab61568042835f 0x10a16ac75b0085) (w 0x257402142d98f26 0xb865b8804285bf 0x10a171c7670085 0x25c02142e79482)) (q (w 0x47608e8042812f 0x10a17ac7730085 0x105402142f98e52 0xa8e151804285f7) (w 0x10a166c2cd0085 0x1e1c02142fd8f06 0xc2647b804285ff 0x10a185c80f0085)))) (q (q (q (w 0xd4021430d98f6 0x9ce1398042806b 0x10a187c70d0085 0x25ac021431196e6) (w 0x6f60de8042862b 0x10a071c0e30085 0x1a402140938126 0xc5e471804280d3)) (q (w 0x10a03bc0770085 0x23fc021409b8136 0xc6e41080428633 0x16d2021c0bf0085) (w 0x2fe0ef831b0a2e 0x30c218dcc6d1c81 0x6f60de81d305d2 0x7fc495831d1855))) (q (q (w 0x39e4081807103aa 0x1f94636831b031e 0xfb433a410398da 0x277c07388d712a6) (w 0x75618d801a81cf 0x236c2b883870265 0x1efc3db87af0f72 0x4ce3da87b10f76)) (q (w 0xe6c09dc13b09e1 0x1bcc37f853909ea 0x8243bd84a10502 0x8cc22582c703b2) (w 0x139c30f42e98aaa 0xba43da41d783ae 0x1ec4099823303ae 0x155417c807103aa))))) (q (q (q (q (w 0x39e4081831b18da 0x40e01c8c6d0fca 0x7563d888db0501 0x762081ccaf0205) (w 0x31b46a84281864e 0x2f72081c10305d3 0x2fc13641918322 0xc866368114863f)) (q (w 0x39e419081d11c81 0x142c05884f083a3 0x58e28381628163 0x268a0c7c18f0379) (w 0x34415286c9195e 0x95400487e50a16 0x31b42aa818f03c2 0x1c20c7c10303a2))) (q (q (w 0x24ac285823f03fe 0x63c00181030fca 0x6f60e88e7918da 0x32bc09dc13b0cdd) (w 0x1b243f281d18a16 0xc49581bd03c2 0x40c73c8c6d031e 0x6f60e48a22831f)) (q (w 0xd8a0ffc3110439 0x43bb87c10666 0x63c174423f8f5a 0xc74583867a831f) (w 0x5944f589db0cea 0x1c412ac50b02e6 0xc6c73c8c6d0fca 0x31b46a88103031e)))) (q (q (q (w 0xa9663687e4831f 0x75e2d381d70465 0x3d431a84b90f11 0x936126858885d3) (w 0x31b416381d703a1 0x63c18d82a5032e 0xd9c4cf418f8206 0x31b40c78d50832f)) (q (w 0x24ac0c88740831f 0x5bc0498e79022a 0x1a60c78c6d00d2 0x398a049c9f30eed) (w 0x33c3dd406980d2 0x34418e81d0819f 0x31b408180710fca 0x35440c7816f00d2))) (q (q (w 0x5cc004406998da 0x31ac034410382e2 0x4564cd84ee80d3 0x1e320c7c2f503fd) (w 0x5ac004417d82fa 0x292c013826282d7 0x12645dc85d3036a 0x1e6c06c8005000e)) (q (w 0xc2401a81e50586 0x79a013c1e700d2 0x752013c02704ba 0x9c3d640d9919e) (w 0x16c46cd87b4804f 0x15c439285e7081e 0x1143df8d191032 0xa7c73185d30f6e))))))))) (q (q (q (q (q (q (q (q (w 0x1eec3c68069004e 0x6460f380391c82 0x8543d880ff0d05 0x52c065832f041a) (w 0x1bf43bb82eb05a6 0x2fc35d894110f6 0x8c42e787af1a32 0x64412881cd043a)) (q (w 0xa7c7208e6313a2 0x250205fc069004e 0x52e034829f0502 0xe0c20383c91cd1) (w 0x134342849d0dca 0x246c04886cb01ea 0x834175829f10d6 0x366a026c0690f62))) (q (q (w 0x36d45fe87b5081e 0x1bbc0a5818f009a 0x174c3d78d191d0a 0x6443db8045017e) (w 0x398c4e8864f0ca2 0x1a4013829f1c82 0xe40f387bb0f1a 0x2cc0144027897e)) (q (w 0x6741c9803301ea 0xdb41c080090dfa 0x57c7328251039e 0xc2412e82271d0e) (w 0x27440e58069006a 0x13611382628067 0x72c62782dd04f1 0xd402a8032817f)))) (q (q (q (w 0x1ed2019ce411cc6 0x8e42d4850b1456 0x31f43da414b84d6 0x30f42f385a90b62) (w 0x1ebc0a587bf0ae2 0x1c942e987bb0396 0x136c034414b9032 0xcc0a587ac8323)) (q (w 0x1f047208e6300d2 0x1343d640338c8e 0x6440198297053e 0x1e343e080bf0f76) (w 0x5a472086470f6e 0xe403480270432 0xce142821c804f 0x80c444404d9c62))) (q (q (w 0x28c2358a1e817f 0x28e01a817104f6 0x1d743da88530f7d 0x2fc0bc82eb14e6) (w 0x20cc14b874504c6 0x28c12881cd0516 0x1ebc0d286a30d7e 0x52401a85d300aa)) (q (w 0x5c40048069008a 0x472022ce6302e6 0x398c3db814b0586 0x136c03487bb053e) (w 0x398c0b880450f5a 0x1edc3c685c90f76 0x3904013806903ce 0xf640e78618804f))))) (q (q (q (q (w 0x9e1728026808b 0x1dda051c93d051d 0x14141df84f50566 0x1c243778a71088a) (w 0x51e0a3826c823b 0x5cc022866d03b1 0xd82022c1cf0456 0x386a0a5c2ef0656)) (q (w 0xcb41b041718396 0x38414c829b024e 0xa3a0bcc6cb0dfe 0x1adc033822504ae) (w 0x894051406781f2 0x28e14d867f0d52 0x1b4c05182ed16cd 0xa6c03380e10e12))) (q (q (w 0x69468d80cb01f2 0x214404081790d3e 0x23341b2406782f2 0x346c46888228147) (w 0x32c1c3814c81c3 0x9e01c80268197 0xce0dc80331755 0x8d403b8b531699)) (q (w 0xce0dc830f0066 0x2d3203bc1b91c62 0x1dc1808bab0512 0x40400440338066) (w 0x9c3d8809b15da 0x6c400e809c80ef 0x304404e409b8366 0x1a40838aa7036e)))) (q (q (q (w 0x1dc04d82130f62 0x5bc18f89d1008a 0x9c0348e631c82 0x1de53f81b2808b) (w 0x240f580831289 0x274609407780ee 0x296c3d740f980d2 0x13d4080c6d10f6a)) (q (w 0x36c19382bf06c6 0x536034829f04ea 0x5e618a8dbd03b9 0x6463da8d310f5d) (w 0x63c2c2824f05d6 0xafc17084f50b4a 0x57c14f81790f36 0x1e405680b302f2))) (q (q (w 0xa7c0a681b70362 0x243dd845d0f5a 0xb541728069030e 0x32f2056c9d1004e) (w 0xafc27a87bb0202 0xdf40ee82db064e 0x11541358a930586 0x1417185930f5a)) (q (w 0x9c03489d1015a 0x62c73180450902 0x84a056c0271c82 0x27400482e704ca) (w 0x1a4013809b01f2 0x6dc57f80208167 0x414578826b1526 0x27442c9821308aa)))))) (q (q (q (q (q (w 0xb8c0e68e63063e 0xb5404d80b3000a 0x1204720802700d2 0x62c056802d008a) (w 0x17443f24021804e 0x6dc0c181b2808b 0x86c0c440ad8106 0x2ce0cf82e30586)) (q (w 0xb54034809d125d 0x840f34101804e 0xb5472040218b9e 0x220a6c0270012) (w 0xe4010415f85aa 0x1eb456f81908043 0x241408084f503d6 0x9c03481af05be))) (q (q (w 0x63e3e687ae8307 0x9920c8cc5d15be 0x1e0038293013a 0x843d681910f69) (w 0x1a401380070f76 0x1ec40c18e62800f 0x840a687bb000e 0x34c1348142800f)) (q (w 0x5c109884f0e16 0x51c4e88e8702f2 0x79c02a81b70362 0x9c034810d0132) (w 0x1d2200bce41000a 0x229442887f30242 0x39b40db80790516 0xa7c0c88259020a)))) (q (q (q (w 0x164c1df87b50f5a 0x1a414f80170f62 0xb8c12880210f5a 0x1eec0138007000a) (w 0x9c0c585cf1cc6 0xc9c1288260800f 0x1b4c3478cbd0516 0x1e01c8006802f)) (q (w 0x1a010c15f004d 0x6bc73140558b92 0x1a40a680070b92 0x1a402a80b28243) (w 0x173409080050006 0x29340cc4007800e 0x29340cf405580d2 0x1a090c069001a))) (q (q (w 0x9ba003c0270316 0x84013810103e2 0x53601a81e68287 0x39040038143000e) (w 0x57e01a86388287 0x9a41b6819d0585 0x2640f381e50612 0x9c0a18069000a)) (q (w 0x1a405985c9000e 0x2660a180050006 0x5320a1c0890365 0x9c0c580070132) (w 0x9ba003ce410ba6 0x9c010810103e6 0x7cc0d84099800e 0x2765ee80db013a))))) (q (q (q (q (w 0x293406dc5a503c1 0x27417081f30362 0x1c04c816d0042 0x36a080c02700d2) (w 0x274170810101f2 0x5b400380690042 0x174c73180270132 0x1d0c11f40219c82)) (q (w 0x27625c8e0c8133 0x126c22b80b103cd 0x382473183d11312 0x1a400180b31822) (w 0x6dc04e800505c6 0x840038027021a 0x2c60f98142813b 0x191c73180d10f81))) (q (q (w 0x27405885c900d6 0x9c0108005000e 0xc03480b30ba6 0x22002c021000a) (w 0x62c0024007862e 0x1d43dd4005804e 0x1a43d780218f6a 0x9e0028d670f5a)) (q (w 0x1edc3da80c30eb9 0x167406f81da80d7 0xc1c338816704ee 0x189412586ad04fa) (w 0x9a04ec96d058e 0x291c4c740278b92 0x54404e80270167 0x9e00282c70c4e)))) (q (q (q (w 0x20ea061c3130f69 0xf614f803d0626 0x1ed4425883d0145 0xf42d4866f0c1e) (w 0x1400d403d8f7e 0x19d42d480c28147 0x30c193803c8187 0x21ac367891d053e)) (q (w 0x1a46b38adf07c6 0x9c2e880a30096 0x13fa01ec0050f76 0x2b7c1f187b5022e) (w 0xf43b285d11ace 0xf62e4802700d2 0x30e2a28dc9021d 0x211c2e884a1129d))) (q (q (w 0x1a401c886b0d9a 0x19d40ef820a81b7 0x1abc16885a9137a 0x15142a3840f0fc2) (w 0x21ac367891d01b6 0x1eb400280a70096 0x2b7c01e85d10072 0x36e60d8069004e)) (q (w 0x1eec14f8d191235 0x1e64533879e81bf 0x1eb462d80df0f3a 0x148c09b40df95be) (w 0x144e3809f05f6 0x27c2e480de813f 0x174406d87b10c6a 0x9e0138069007a))))))) (q (q (q (q (q (q (w 0x1a404085bd1235 0x2d7404387b4807b 0x1a404080050c72 0x9c3c687af0f76) (w 0x1a2043c5c91ace 0x1ebc3c6806b80d6 0x21e2e880870f62 0x1b2c3e080010125)) (q (w 0x341a049cd1b0d3e 0x187406dc7c10036 0x1ebc00280690126 0x1e3404387ad004e) (w 0x8fc14f8c1a8127 0x1a468d869f0d96 0x37c174863881bf 0x1ebc0138b63000a))) (q (q (w 0x1e3404387ad0126 0x4c01040278072 0xf2010c069000a 0x3542030c00500c2) (w 0x172c03040878036 0x863d7802115be 0xb1c0528d170721 0xbac2e583fc80c3)) (q (w 0x24e002806900c2 0x24c56f85cb0079 0x346c17c869f0d96 0x8431a87af00d2) (w 0x863d68d67004e 0x1eca01ec00502ad 0x1ed400d85b10082 0x1eec14f87b90f82)))) (q (q (q (w 0x172c0348081000a 0x843d680270f5e 0xbc412981268083 0x1a7c48d86fd0dfe) (w 0x1d743da81a700ce 0x1f043dc8d190f5e 0x156c01080410c6a 0x1eb46b38069004e)) (q (w 0x10600280868043 0x1ac3d84067804e 0x1e3401080670f5e 0x112c15487228043) (w 0x1c7c27788830f7e 0x1d746a8850b04aa 0x346c01886a1119e 0x1ebc3f2800500d2))) (q (q (w 0x1ec401080270f5a 0x1e3401c80670c6a 0x2ba44c786ac8043 0x9e00282c704ce) (w 0x19e0b78b5d01a1 0x2b82035c4f50581 0x2d74071861304e2 0x13dc3d9408182de)) (q (w 0x1b4444d87b50f82 0x24c416c8327197a 0x1e46de40938072 0x1a40db81dd03c2) (w 0xe4039800f014b 0x1a43d687bb053e 0x1ce00280210ba2 0x111438488090eed))))) (q (q (q (q (w 0x56427d87b50f82 0x1eb4034809300e6 0x17440a887bb0072 0x1ebc00280210102) (w 0x13cc007831480e7 0xe6c164852902de 0x36542d18aef1386 0x189c4b6809d0b42)) (q (w 0x129c6108a00801f 0x24e3d8875d082e 0x1eec07a80390f6a 0x24c2418dd081bf) (w 0x1c2437787b1082e 0x1a40dc829f002e 0x6c418c80790f6a 0x1eb406f87bb02de))) (q (q (w 0x1cc2e887af0042 0x14039800f0c72 0x20f43df400f8042 0xa7c20b87cd152a) (w 0xe42e887b509fe 0x2b7c3d680690f76 0x2240d0400f801e 0x31c06081ab0106)) (q (w 0x1f642f682490486 0xfec1f987370af6 0xa0c4d18327043a 0x60402585a90ce6) (w 0xe41638171007a 0x1a400287bb053e 0xd9c3208d30807b 0x27a41c084f5164a)))) (q (q (q (w 0xda40b080150c06 0x14034816f16ba 0xf43dd86390072 0x843d6800f0f6a) (w 0x6340d9403d8f5e 0x18c02e804704c2 0xda400a83cf13d2 0x64a00ac16f16ba)) (q (w 0xf60078069007a 0x1ebc44d8e47016d 0x268c1b084f50da2 0x92c6158aef064e) (w 0x1841758307042e 0x143d682c702e2 0x11e007803d0072 0xa7c05a8d570e05))) (q (q (w 0x1ed43d7875d082e 0x1ec401c80470f76 0x3c03487ad007a 0xefc1608d50807b) (w 0xe941bc86df0022 0x2a5427a83e708da 0x105c6988a2b1ba2 0x1b2c39d829f0902)) (q (w 0x1b3c48e86d11136 0x1ed43d7803910d6 0x1a43d680210ab6 0x1eec01e8adf001e) (w 0x3e00780690326 0x1d943dd818f0f69 0xf456f800f0072 0x3542007c7ad00d2)))))) (q (q (q (q (q (w 0x4c2e584b3002a 0x48a008c0050b92 0x1bec37986d30dfe 0x112c12584a10db6) (w 0x18411982eb060e 0xab458287e50f62 0x1eb400885c90072 0x8400780050b96)) (q (w 0xf3a008c7b50f5e 0x560b782610bfe 0xafa01ec5cb001d 0x38ec2e180150f52) (w 0x5603882f91aa2 0xf400285c90aaa 0xf6008800f0042 0x3a023c9cb0f69))) (q (q (w 0x3dc5ec40618b92 0x1b2c30784f50de6 0x18e1b089f7127e 0x10d418c80190375) (w 0x84c54080ad00ee 0x18c19382c504c2 0x15543e081470482 0x1ed43df85cb0216)) (q (w 0x5bc0d787af0eba 0x2b7c00787ad000a 0x1a400887650f62 0x8401e80610072) (w 0x1eba007c0611aa2 0x264365873b069a 0x3944c787b1013a 0x3341e8806d0102)))) (q (q (q (w 0x3c2e8806902de 0x4601080050b92 0x1416380b30139 0xf60a886388033) (w 0x6431c4061800a 0x3c2e8801100c2 0x2c408981b08023 0x299c60d401983e6)) (q (w 0xe403480811906 0x142e887b70f7e 0x320c207812480c3 0x15c46db8c2f0942) (w 0x1d7401c800500d2 0x1edc0308c1b0f7e 0x840088adf0ba2 0x4ea008c00f0f5a))) (q (q (w 0x18600282c70a16 0x18439287f90f81 0x5bc3dd80170836 0x1d1403f829d0f72) (w 0x18603487af019a 0x1eb403080270fc9 0x840088039001e 0x1ec409e803080c3)) (q (w 0x19c28588d501a2 0x5bc008800f000a 0xc600887e50042 0xf744a1805d0631) (w 0x235462584d506f6 0x5bc0b180670a16 0x18401887e5000a 0x3e008800f0042))))) (q (q (q (q (w 0x3e00780111aa1 0x211c06740118ba6 0x2b7c3d6886b0d9a 0x175c00740218f76) (w 0x10600880408063 0xc1c12584a10151 0x268c28587850092 0x7ec0e381d7117e)) (q (w 0x5c416385a70466 0x442aa86350f62 0x104002800f0062 0x10403480310042) (w 0x842e6800e8043 0x359c06a809e8043 0x443f240218042 0x3442d40218042))) (q (q (w 0x8c6a8804182de 0x1a416382330336 0x443f280050aaa 0x12600780210062) (w 0x5bc0068e090341 0x18600280691aa2 0x1eec0308c8314cd 0x1eb456f802100d2)) (q (w 0x1efc01887b70022 0x3c2e6800f0092 0x138c210400f8072 0x1ecc2d884af1056) (w 0x1d743df801b0f6a 0x1a43c68d190f5e 0x17440a885c90f76 0x46002800f006a)))) (q (q (q (w 0x262412e81770185 0x12c12d85b90b32 0x17440a8808f014e 0x86002800f006a) (w 0x3c002801b0069 0x4601080108063 0x4600880311aa1 0x2a6437b85a10545)) (q (w 0x1e242e0855f186e 0x36a010c00516ba 0x1ed2018c0050022 0x1ebc3ae87b7012a) (w 0xc43d8878d1a32 0x82018c5d100d2 0x18e40028631096e 0x8601885d10022))) (q (q (w 0x12843d9823b0309 0x1a8c6c0864b1142 0x1edc3e087bb034e 0x1e3468c87af0eba) (w 0xc403480110b92 0x3c01086350f62 0x443f240218ba2 0x174c04340118042)) (q (w 0x440078005006a 0x8436380108043 0x8617f821c8023 0xe4c0d4831d093d) (w 0xe0412e827b0012 0x16e42cc82cb1366 0x19d416c82bd0272 0x3c0f2802b0086)))))))) (q (q (q (q (q (q (w 0x6c2018c0050102 0x18e2021c0f503e2 0xb3400c40318062 0x174c162805f0f52) (w 0x7d4034816f012e 0x68200cc00f000a 0x25bc6658943003a 0x126007800500d2)) (q (w 0x186002801b02e9 0x1400d85d30079 0x14008801b0062 0xf60f8804c8063) (w 0x6c03080311aa1 0x2ad43a24031800a 0x1a42e9803d0f5e 0x208c0218744809b))) (q (q (w 0x1343df80ed156a 0x1edc3f28b5f05fa 0x1bfc39d86f3008a 0x1f0425385050a72) (w 0x1ed401880350f62 0xac43bb875d00d2 0x10e00780050022 0xc3c01e8b5f00bd)) (q (w 0x4402181f500d2 0x3c01880350f82 0x5bc00c8048807b 0x10c008803d02be) (w 0x1f942e9800f0062 0xe40078031006a 0x9f42dd8348801f 0x142fc824b0ef6)))) (q (q (q (w 0x1408f8011801e 0x9c45654019801e 0x3c2608b5d0f12 0xdf40cb4031800a) (w 0x10e1dd824c807b 0x34643d784d30239 0x1eb43da87c10f76 0x174c00c80690f1a)) (q (w 0x1261388008808b 0x1e22022c5c90089 0x2d74138800f1596 0x18ac3d8404d800a) (w 0x1edc68c829f0b62 0x6c3df87bb0f5e 0x1403487ad0f6a 0x1162e980450ba2))) (q (q (w 0x1a9c39d80cb0349 0x11202fc7090dfe 0x144c51c40458b92 0x145ae804d109e) (w 0x16c43154061801e 0x1ebc3db8d19053e 0x1eb43da87bf0f76 0x141444f89dc80c7)) (q (w 0x1ebc3bf87ba80cf 0x70c27a87ad0f6a 0x4457885d301de 0x1b6007800500d2) (w 0x11603680450c71 0x221c48d822105ed 0x3c08c80690dea 0x16c474280d680db))))) (q (q (q (q (w 0x15c42e9829f0f5e 0x1eb43da87b70f7e 0x1e3402285d100d2 0x3b2022c5c90f76) (w 0x1b437781bf0196 0x1ddc14e87cb0666 0x43db874513c2 0x162c03487ad0f82)) (q (w 0x1e0426c85d10c52 0x1ec40228019001e 0x10f401e406d8062 0x1d141028c190a96) (w 0x1ddc0a78333037e 0x1eb43d987c10002 0x13342e8806d0022 0x114007800500d2))) (q (q (w 0x1b620d862a807b 0x1edc3a287bb0f5e 0x4c42e98bf70f7e 0x1ec42e887ad0b92) (w 0x140348daf014e 0xf4022800f0232 0x2d7405d804880e7 0x3c002815d0976)) (q (w 0x6fc37780ca8093 0x1e043a287cb1a12 0x34643d787770666 0x1a43e080010f6e) (w 0x1ec42e984d9001e 0x1cc2e887ad0092 0x306a024c0450b16 0x6fc0488725026a)))) (q (q (q (w 0x1d144f0829d0f96 0x162c007865b1b5e 0x53c03487b70f7e 0x1ecc28a80010eee) (w 0xf402485d10f5a 0x13340084001808a 0x43c6403d801e 0x3c00281108003)) (q (w 0x601c8000808b 0x2bc46a485130721 0x140b8800b058e 0x2e2e587e5001e) (w 0x4fc014808d0421 0x39441c78037032a 0x704011825f099e 0x7ec06987af001a))) (q (q (w 0x169c11981d700ea 0x3c03486490f82 0x46c3dc87b50f5a 0x1eec00280010aaa) (w 0x77c28b861e806f 0x1400080370fca 0x133c2bf874a806f 0x3c002823308ca)) (q (w 0x155401b87e50093 0x3a2005c0010016 0x7ec09784c100fa 0x3c00285a70466) (w 0x40058d50806f 0x346472c81408017 0x1ec42eb87bb053e 0x1eb403480050036)))))) (q (q (w 0x354400587bf0f6a 0x3ea039c5cb0002 0x75406c872b0e02 0x52c11140758f62) (w 0x1a7c14c83c70d96 0x6940488a530eee 0x342a03ec14902ca 0x2eb4279805d00ae)) (q (w 0x1f415b80579256 0x209c20784190e8a 0x1eb400780750896 0xe1c68c88db0f72) (w 0x1ebc07080fd00c6 0x1edc00587bf0f6a 0x6c3d8806900e6 0x1f600082f9000a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772156062),(2,115),(3,932333094467420294),(5,1121519465403760672),(6,14698537099),(7,152),(8,139104932946136),(9,9335174030109829611634),(10,74962034910265232013385842),(11,8782825624177350876732100889018382),(12,139104932946139),(13,14698602610),(15,936862535503896711),(16,869289297492377714),(17,14161666199),(18,188030649950359),(19,139104932995297),(21,1058467423098429554),(22,1080987069898670224),(24,136904970035415),(25,1121519465470869537),(26,16980295873),(27,9335174029561080594650),(28,33),(29,1085491219952558233),(30,139104932946145),(32,986402128519151762),(33,131957033582729),(34,139104932946077),(35,67703240495681301704474656),(36,1139547611097481435),(37,995415378846400626),(38,129207314874583),(40,2535581004225035443403865492676622),(41,68010157955056120810831919),(42,9335106428282367721606),(43,42041581992826432458761803329426366609),(44,100953570727747032017616910),(47,58654335504470252102764361519447859214),(48,139103993290967),(49,5030631862445970944704156281790511),(50,12323073621712030973966),(51,309519165554777856006091440157),(52,46),(53,120410080534621),(54,299615645461887275585453039630),(55,1945599024791371790),(56,1917106),(57,8523404673934063566879),(58,23112760245796520483456403928366134532704729235488),(59,7895922620560634421382),(61,794823699591872109683300106262),(62,42041379168729186425725900108503187487),(64,1058466323385016434),(66,623994323983093688968673624096),(69,124258907758706),(70,113809252556943),(75,1013430877135839391),(77,62265583384414002365939759),(80,12987588814957059997728),(81,1794263),(82,53803065731103248261447712),(85,8302003213202793635954),(86,963857741767647371),(87,36574175471427284732862520),(92,9187559536325937012850),(94,8154384206473894936712),(95,139101174177937),(100,8523364151432687272074),(105,116560246309013),(108,127248593135451354535936082),(110,9298167906337228292129),(112,2454426607009606124568040807063574),(115,76472638732920062295376022),(117,8486470661086244921458),(119,9335174026811630264434),(121,9150593986729276547159),(129,14698111110),(138,1013430326776103066),(144,8634062628624253771910),(151,76473745587107379572523122),(153,614090803668837671670478651424),(156,1139531664957284466),(169,19646963250823611354791942),(170,5131994357497149804220033083375630),(173,120409476645021),(175,14631485633),(177,1013430326977052786),(179,12148170866),(180,126455112851503),(181,87421577478278),(183,14698143899),(185,14698111115),(189,1013430326574719129),(190,72544183235002225621434512),(191,1085491219952836761),(195,126455045472303),(196,1053936882281431087),(201,1080992568866095151),(205,1099006961804787759),(208,8633769856713981050927),(214,126455045546031),(215,1053962723153567791),(221,579418808837617502599097942063),(222,123708011618457),(226,9335174021314071699570),(228,12953559221),(230,15772000427),(233,98415552807026),(234,103372308198062428335489106),(242,16980123837),(244,12953559213),(254,9335174024612942643314),(256,11611234443),(260,16980091053),(263,10671579270),(273,31131758528153741401669642),(276,123705729687699),(278,132504104575136),(279,129205569691802),(282,136902150955161),(283,139103993299117),(288,1139534965237260402),(298,5132029053672416130294423359807602),(300,87421443252359),(301,139104060408001),(302,139101174317210),(304,120409141100703),(305,139101174431920),(310,139102919147677),(312,129207314825355),(313,1917075),(318,16980091048),(319,869295894763405457),(320,11409768509),(322,106114483224721),(323,279805884528870633537433624608),(326,106115221422225),(328,138554170261582),(329,87421443268753),(330,9150593953747551846433),(339,103364831731869),(341,869291496448434329),(343,118208171581593),(344,12953313437),(346,124808731189362),(347,132503232192657),(349,129204562944139),(350,139104597278913),(351,120960977617055),(352,120960977551519),(354,120409141018783),(355,139104933027954),(357,139104664330354),(359,1139534415481012383),(363,120410819158130),(368,120410617757855),(380,1917109),(382,106115020046450),(383,106115020177522),(389,120409476710557),(390,139104395952301),(394,120408470012063),(395,113810192195723),(396,120407194779790),(398,134704335839346),(488,1058469622188712090),(512,1139534964968824946),(538,132505379938449),(596,37783101264002722077868049),(601,9187514494833447780466),(683,9335038901779036323954),(684,8634098664021563957402),(686,76473745650164368942637170),(688,36573843430029008950460454),(729,111611974221965),(738,9335038899576925937778),(739,76170997623370205348618379),(758,1139547610493157490),(767,986406527370879090),(789,299615645461887276137289482254),(796,2064602),(820,65289705903537476936605844),(867,2064591),(886,3514703),(903,3449191),(915,34155991763778153507848224),(925,3383631),(929,1080969473349263407),(936,2398328957002448101393),(937,8855148803294063501345),(945,255044967754003262176997064721),(956,986406525491798130),(960,123709756219537),(997,15975173127648921772049),(1010,2064618),(1011,8302030246898474532978),(1026,16913350874),(1036,130868618266211813188427790),(1043,542281209391555010140188172302),(1044,138554573144176),(1052,126451958292585),(1056,138554170409056),(1059,3449209),(1063,119311441690777),(1085,14508844018487257410519054),(1105,1013424279059439769),(1118,106115288629401),(1119,1139531116141191322),(1130,1139534415481356442),(1131,139103053766856),(1132,136345952133207),(1133,136354475982937),(1138,1013397887357255758),(1153,19647258394225192422604814),(1155,2892111),(1156,34155733468823776454246414),(1172,136352328261805),(1173,8634062630277010899082),(1181,76473561110659443088392348),(1182,32340684347767820887670790),(1193,1139531116342493384),(1202,716156463526002822),(1209,1017933926738837618),(1229,123709890977992),(1253,29319845722916825407553568),(1264,79167991570447),(1267,26599578134303431016529942),(1282,123709622419609),(1287,968361341327909006),(1308,1058466873409683661),(1317,9335151508261589835914),(1321,23879015370781403396653070),(1331,299615645461891771489036132384),(1339,9335043399330544484505),(1344,87420973490319),(1370,100949106403997718168330257),(1380,299615645461932318730632953888),(1395,1085473625417654417),(1396,1139544862318362829),(1400,136903761952921),(1419,569517707961641409315949715604),(1422,1121520014622720153),(1436,1013397337601654926),(1437,12987052816778589241376),(1453,134155586912370),(1454,120410953375858),(1493,1008893188419747873),(1497,9298023808193931870364),(1508,986376289995858059),(1510,76473450488742895968469198),(1511,1695856),(1531,927828394320977935),(1552,126449676312647),(1554,435806883542358030672054009992),(1555,79170139185167),(1566,111225640025577860217970735),(1573,1085491220020134100),(1584,4564077006535383658608659358941318),(1586,106114214731921),(1630,11806425149670160719904),(1662,995394484165582994),(1676,113260301246479),(1703,7600770206280807202849),(1704,1917146),(1720,1139534414675697817),(1724,869295894964707473),(1726,8043708236831480209423),(1729,34155991763778151293124625),(1740,138554169753616),(1751,139103321661585),(1765,1035941177348661382),(1782,7637672709877576908938),(1787,1013430876934234265),(1795,932332544376094855),(1797,534854175943384603354314457224),(1808,1892477),(1814,720663361889706122),(1817,869293695672983697),(1846,1080987069696835665),(1849,12322933991431280402446),(1854,113643491678320666228826199),(1858,130869134851607621483626527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573984 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x102414c804f0445 0x1a843748819034a 0xe1c0ea80d90df6 0xf1c0a9404f8f62) (w 0x15a041ca5310f6 0x1d1415b80830292 0x112c413840f0832 0x1f4177893d009e)) (q (w 0x1ee43d6800f0442 0x3fc1c380631a32 0x1ed43d780e101fa 0x1cc3db800b0f7e) (w 0x1400d87b100d2 0x2d6a027c00105f2 0x10d42fb8bcd0cce 0x1d14225856f056e))) (q (q (w 0x1eb43a880750ac2 0xe1c46d87bf0f6a 0x18c12087b70f5e 0x1a400d87b10016) (w 0xbe400280730aaa 0x102202bc04f0002 0x1c3c37685630b22 0x24f414786bd0d82)) (q (w 0x13c02b82f305de 0x346400087b90f5a 0x38407e80ff070e 0x2c3df87b50f5e) (w 0x1ec403480730f6e 0x155a027c0050036 0xa40a4838f117e 0x14225802313ce)))) (q (q (q (w 0x1ec1408cbc8047 0x22c73e405780d2 0x5240d186a1108e 0x16ca02bc00500ae) (w 0x85c06080c503ee 0x1a40b4801f047a 0x15a00fc00f005e 0x9b407840238046)) (q (w 0x1416b84d1162e 0x9041c04057801e 0xe3c02b89530796 0x7c01180f50052) (w 0x1d14046802f0376 0xa1c6c182eb081e 0x3c034857114ce 0x1edc3df87b50aaa))) (q (q (w 0xbe400d88db0f62 0x1403881d304e6 0x40398bcf001a 0x1f94027800b0f5a) (w 0x46a8400b8002 0x2e01c878d0016 0x3c00284cd03f9 0xefc20d806e8037)) (q (w 0x23543a287af1d0a 0x2fdc12a87bb0e86 0x1403485d70b96 0x3c6d7800100e2) (w 0x43d68d510016 0x3c00281c4803f 0x30f42c781548047 0x452014c0690ae2))))) (q (q (q (q (w 0x2ba42e6831d04aa 0x1eec6258a050996 0x1edc3e587250052 0x1ee43a289e10f7e) (w 0x1a428582410046 0x3c6d78071000a 0x4005801f0aaa 0x1f940008d510f5a)) (q (w 0x601c878d0002 0x16429d83bf00d5 0xa7c00b86ef0e12 0x7e20f807f0017) (w 0x3662011c1051c0d 0xa64028841003e 0x15642be80250ad9 0x1742e286fb05c2))) (q (q (w 0x8740e98017043e 0x82408280791206 0xb140d881b3064e 0xa7c0b78005001e) (w 0x16342f2402580d2 0x1bbc392881100b2 0x309c14f80170016 0x940f58e6d0f5e)) (q (w 0xbe4038800f00d2 0x1eec00085d10f5a 0x10408281208017 0x4007816f0016) (w 0x35443f285d104e6 0x682005c5cb0ba2 0x37b2006c00d0046 0x83c03b4017862e)))) (q (q (q (w 0x1a40b7800c8047 0x2a006c00f000a 0x7ac063400b8072 0x1d0c02387ac804b) (w 0x15742f68043004a 0x13d4193827d060a 0x3bc1f883f91276 0x442508af1098e)) (q (w 0x3c03480450032 0x14163800b0002 0x64c00680368023 0x403480110aaa) (w 0x2a0450740118016 0x8c00780010526 0x400782590526 0x1edc27c8ac88033))) (q (q (w 0x1efc3d987af0eee 0xabc04087bb0f6a 0x1d0c000800f000a 0x1c9a011c0690016) (w 0x1d0c3df84a51072 0x8c3d887b51cda 0x2c00c80690022 0x259405240258f76)) (q (w 0xde00281d3001e 0x4ca012c5d30049 0x15540008005002a 0x4600880250016) (w 0x94008800d1aa1 0x2f2401b40118002 0x3c12c81eb02de 0x12746e58e0a804b)))))) (q (q (q (q (q (w 0x41c15784c10966 0xa4c12c81eb000a 0x2b401b4041801e 0xa4c12c804102d6) (w 0x1eec14f8007001e 0x7ac12c82930f5a 0x1e0348001001e 0x7e3be801f0e7d)) (q (w 0xa9c19384a90e89 0x19c007801f03c6 0x1ed431c801f80d2 0x39b43d680010f82) (w 0x1eec0058011000e 0x9431c40378ba6 0x1eec3d68025853e 0x10600880690002))) (q (q (w 0x3cc6be80510fd1 0x1ed43dd864b003e 0x1eb401187b10f82 0x1d0c00880011cda) (w 0x174c03480370082 0x7c0088084803f 0x8e03480190e86 0x1eb414880291051)) (q (w 0x7c00c8023001a 0xe400080690022 0x14024812e801b 0x7e2e4800c8023) (w 0x4c163819b0021 0x15543f2800500d2 0x46005800d003e 0x7c2aa80050029)))) (q (q (q (w 0x4e000800b0022 0x106455a89071675 0x1f743a387d50fc6 0x643a240158fb6) (w 0x6dc09683bc8047 0xc02e83a10366 0x17a42ab83dd007e 0x8743378ae90bd6)) (q (w 0xafc160830d063a 0xbe4038800f000a 0x236c4e5402982de 0x93c2f883bc806f) (w 0x4ac100821d0b06 0xb14130812d0252 0x61c1d08037064e 0x3c034810500aa))) (q (q (w 0x235c27a816f05f2 0x23644e540378052 0x292c18e892a807f 0xfc193826100b6) (w 0x1ec400280370632 0xa427a816f00e2 0x4011829d0f6a 0x4c3d88015001a)) (q (w 0x1a400580190022 0x1f9400f8d51003e 0xe400685cd003e 0x9c01e81928017) (w 0x151a006c0690036 0x3c00284bb0056 0x6cc082816a8023 0x3c0f782291672))))) (q (q (q (q (w 0x1efc03687b68027 0x1d0c3a288e50f76 0x340348daf0cb6 0x4c03c87b10ba2) (w 0x35c40f782cf0022 0x1724000800b001e 0x3c0f782cf1aa2 0x39ca006c0010016)) (q (w 0x1d143d7873b1842 0x1eec1b280790d96 0x1f9c3a187b10026 0x152c3d6800705d6) (w 0x13342e48b1d1bee 0x174400781ef000a 0x1e03480010016 0x3403480250f75))) (q (q (w 0x3182008c0010f5a 0x2ecc06982171252 0x26c50281050576 0xb1402981630362) (w 0x14034816f07a2 0x4005800f03de 0x3400380110c72 0x1c01d8638800f)) (q (w 0x3400780010016 0x1c00687e4800f 0x2c0f78229002e 0x601c800f0002) (w 0x140b985ff04b9 0x324003c001006a 0x3c03481af16ba 0x401a80050ba2)))) (q (q (q (w 0x79453b800e8017 0x7e40be400d8002 0x1744005804b001a 0x1400780bf0b96) (w 0x1eba005c001006a 0xe0c38d873b00ca 0x91414b83bd0bca 0x213c1c08263048e)) (q (w 0x16a42dc88bd043a 0x96c11b81390596 0x1eec030802b057a 0x142e48e6d005a) (w 0x2fc0348bf7006a 0x74a008c00f0002 0x1c4b980e70212 0x10040f2800f16ba))) (q (q (w 0x35440008035000a 0x2c00880078aaa 0xb14025800c8017 0x3c002800b03da) (w 0x2e00081e5006a 0x2c2e985d7000d 0x80c181828c800f 0x872005c00f0002)) (q (w 0x4002817305fa 0x340c48020801b 0x140348c65050a 0x3600780010406) (w 0x1744008c0070fc9 0x213c05e8a388027 0x240268779005e 0x145ae80eb04e2))))))) (q (q (q (q (q (w 0x3c00082030026 0x5141db85868013 0x1a40d6801d049e 0x35e46124015801e) (w 0x22f410e82b9002a 0x41018003005e 0xbf47194003801e 0x40078005045e)) (q (w 0x1edc46d80ae802b 0xbac3d787bb0f7e 0x3c101827f0f6a 0x346443d40178002) (w 0xbfc1ba8251052e 0x1445e80030392 0x4007820300d2 0x540a480170206))) (q (q (w 0x1e34009800b0012 0x2b9c11688bc8007 0x400782030006 0x282001c00d0072) (w 0x1ddc3b1850500be 0x1e343d787450f6e 0xc43e087b10f6a 0x3c11a80330b92)) (q (w 0x4c26c80070002 0x162c034800317ee 0x236c1c389088013 0x2fdc3d787bb0f6e) (w 0x28c3d887b50012 0x2e00980690006 0x73410e82970555 0xc2c0ad805102ce)))) (q (q (q (w 0x2eac3a98d4f094a 0x1ed400580dd052a 0x3c00280a30f62 0x1a40018bf7000e) (w 0x442e480010012 0xc00386388007 0x7b40b78e2c8007 0x1f92004c00f0002)) (q (w 0xc5417082b50b8e 0x7a4004805b00ba 0x1c0b782c50366 0x3c00081ed000a) (w 0xe00386390006 0xe00180070d8d 0x1edc20d82a10c55 0x1ebc3a287bb0f7e))) (q (q (w 0x1ec40bf80b900d2 0xc10387810156 0x1e000800f000a 0x4007817b0005) (w 0x1f0471080068013 0x3c10380ab006a 0x2400280010006 0x1a43c0800917ee)) (q (w 0x57a003c00f0006 0x1400182070156 0x1e0038001001e 0x22f44518a050cd1) (w 0x14244cd8cfd03d2 0x6f41038097058a 0x1c11480010562 0xd431c800f0006))))) (w 0x1400182070156 0x1001e 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h61 h91 h95 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573984 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z819,Z1959,Z2958⟩,⟨Z320,(R u82 Z1119 82),Z2170,Z3324⟩,⟨Z539,Z1438,Z2343,Z3760⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2691,Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4159,(R u65 Z127 65),(R u65 Z127 65)⟩,Z924,Z2039,(R Z3013 u114 114)⟩,⟨Z351,Z1192,Z2223,Z3463⟩,⟨Z590,(R (R Z1497 u95 95) u125 125),Z2371,Z3830⟩,⟨(R Z746 u47 47),(R Z1798 u97 97),(R u119 Z2738 119),Z3980⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1000 82),Z2059,(R Z3121 u123 123)⟩,⟨Z402,Z1230,Z2259,Z3542⟩,⟨Z614,Z1534,Z2474,Z3897⟩,⟨Z781,Z1854,Z2794,(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1063,Z2103,(R u61 Z3184 61)⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),(R u61 Z2295 61),Z3649⟩,⟨Z652,(R (R Z1629 u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3925⟩,⟨Z797,(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4130,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z823,(R (R Z1984 u47 47) u55 55),(R Z2962 u123 123)⟩,⟨Z331,Z1129,(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨Z547,(R Z1442 u91 91),Z2357,Z3764⟩,⟨Z706,Z1764,(R Z2696 u114 114),Z3959⟩⟩,⟨⟨⟨Z139,Z4164,Z139,Z139⟩,Z953,Z2044,Z3071⟩,⟨Z382,Z1210,Z2233,Z3488⟩,⟨Z596,Z1503,Z2377,Z3854⟩,⟨Z751,(R u98 Z1826 98),Z2753,Z4030⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1010 82),Z2063,(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u1 Z411 1),Z1267,Z2266,Z3613⟩,⟨Z618,Z1539,(R (R Z2485 u111 111) u128 128),Z3906⟩,⟨Z785,(R Z1877 u33 33),(R u127 (R u119 Z2834 119) 127),Z4055⟩⟩,⟨⟨Z275,(R Z1071 u81 81),(R Z2114 u97 97),Z3221⟩,⟨Z497,Z1337,Z2311,Z3683⟩,⟨Z657,Z1644,(R u119 Z2632 119),Z3931⟩,⟨Z807,(R u98 Z1932 98),(R u119 Z2886 119),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,Z827,Z2013,(R Z2990 u50 50)⟩,⟨Z335,(R u119 Z1159 119),Z2205,Z3352⟩,⟨(R Z561 u91 91),Z1447,Z2362,Z3789⟩,⟨Z715,Z1780,(R u61 Z2717 61),Z3969⟩⟩,⟨⟨Z173,Z970,Z2051,(R (R Z3094 u59 59) u64 64)⟩,⟨Z386,Z1217,Z2250,Z3495⟩,⟨Z601,Z1515,Z2381,Z3862⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1836 98),Z2767,(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z213 1),Z1023,Z2076,(R u63 (R u61 Z3136 61) 63)⟩,⟨(R u65 Z437 65),(R (R Z1285 u81 81) u91 91),Z2270,Z3618⟩,⟨Z634,Z1545,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3913⟩,⟨Z789,Z1888,(R u127 (R u119 Z2843 119) 127),Z4063⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1094 18),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1411,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z663,(R (R Z1656 u95 95) u128 128),Z2652,Z3938⟩,⟨Z811,(R u98 Z1942 98),(R u119 Z2895 119),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),Z2020,Z2997⟩,⟨Z344,Z1184,(R (R Z2219 u111 111) u123 123),Z3399⟩,⟨Z565,Z1481,Z2367,Z3813⟩,⟨Z720,Z1792,(R u119 Z2730 119),Z3975⟩⟩,⟨⟨Z184,(R u18 Z985 18),Z2055,Z3117⟩,⟨Z395,Z1225,Z2255,Z3525⟩,⟨Z608,Z1528,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z777,(R u98 Z1840 98),Z2787,(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1048 u17 17),Z2093,(R u63 (R u61 Z3140 61) 63)⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2276,Z3633⟩,⟨Z647,Z1551,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3918⟩,⟨Z793,Z1898,(R u127 (R u119 Z2850 119) 127),Z4069⟩⟩,⟨⟨Z300,(R u82 Z1109 82),(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨Z517,Z1432,Z2333,Z3722⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2681,Z3945⟩,⟨Z815,(R u98 Z1949 98),Z2912,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4127,(R u65 Z24 65),(R u65 Z24 65)⟩,Z820,(R (R Z1979 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨Z328,(R u82 Z1120 82),Z2179,Z3325⟩,⟨Z542,Z1439,Z2344,Z3761⟩,⟨Z702,Z1746,Z2692,Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z2041,(R Z3015 u114 114)⟩,⟨Z377,Z1197,Z2224,Z3464⟩,⟨Z593,(R Z1498 u125 125),Z2374,Z3831⟩,⟨(R (R Z747 u31 31) u47 47),Z1799,(R u119 Z2739 119),(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1007 82),Z2060,(R (R Z3122 u123 123) u128 128)⟩,⟨Z403,Z1231,Z2261,Z3543⟩,⟨Z615,Z1535,Z2476,Z3900⟩,⟨Z782,Z1866,Z2799,Z4050⟩⟩,⟨⟨(R u65 Z239 65),Z1064,Z2106,(R u61 Z3185 61)⟩,⟨Z455,(R u82 Z1329 82),(R u61 Z2296 61),Z3661⟩,⟨Z653,(R (R Z1630 u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨Z804,(R u34 Z1916 34),(R (R Z2881 u55 55) u64 64),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4131,(R u1 Z89 1),(R u1 Z89 1)⟩,Z824,(R u119 Z1990 119),(R Z2963 u125 125)⟩,⟨Z332,(R (R Z1153 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3335⟩,⟨Z551,(R Z1443 u91 91),Z2358,Z3765⟩,⟨Z709,(R Z1770 u33 33),Z2700,Z3960⟩⟩,⟨⟨⟨Z141,Z4166,Z141,Z141⟩,(R (R Z965 u81 81) u91 91),Z2045,Z3091⟩,⟨Z383,Z1213,Z2236,Z3489⟩,⟨Z597,Z1512,Z2378,Z3858⟩,⟨Z752,(R u98 Z1827 98),Z2755,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1011 82),Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨(R u1 Z417 1),Z1268,Z2267,Z3614⟩,⟨Z620,Z1540,(R (R Z2486 u111 111) u128 128),Z3907⟩,⟨Z786,Z1880,(R u127 (R u119 Z2837 119) 127),Z4056⟩⟩,⟨⟨Z287,(R Z1072 u81 81),(R Z2115 u97 97),Z3222⟩,⟨Z498,Z1394,Z2320,Z3684⟩,⟨Z658,Z1649,(R u119 Z2633 119),Z3934⟩,⟨Z808,(R u98 Z1936 98),(R u119 Z2888 119),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,Z829,Z2014,Z2992⟩,⟨Z340,(R u119 Z1171 119),Z2211,Z3380⟩,⟨(R Z562 u91 91),(R u61 Z1457 61),Z2363,Z3791⟩,⟨Z716,Z1781,(R u61 Z2720 61),Z3970⟩⟩,⟨⟨Z174,(R u18 Z972 18),Z2052,(R (R Z3096 u59 59) u64 64)⟩,⟨Z387,Z1222,Z2252,Z3496⟩,⟨Z604,Z1516,Z2435,Z3863⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1837 98),Z2768,(R (R Z4040 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z221 65),Z1027,Z2077,(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2271,Z3619⟩,⟨Z643,Z1546,Z2525,Z3914⟩,⟨Z790,Z1892,(R u127 (R u119 Z2846 119) 127),Z4064⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1103 82),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z511 u66 66),Z1412,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z664,(R (R Z1657 u95 95) u128 128),(R Z2670 u50 50),Z3939⟩,⟨Z812,(R u98 Z1943 98),Z2897,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),Z2021,Z2998⟩,⟨Z346,Z1187,(R Z2220 u123 123),Z3439⟩,⟨Z574,Z1490,Z2368,Z3826⟩,⟨Z721,(R Z1793 u97 97),Z2732,Z3976⟩⟩,⟨⟨Z185,(R u18 Z986 18),Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨Z399,Z1226,Z2256,Z3536⟩,⟨Z610,Z1529,(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z778,(R u98 Z1841 98),Z2788,(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),Z1051,Z2096,Z3177⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),(R u61 Z2282 61),Z3639⟩,⟨Z648,Z1552,Z2594,Z3919⟩,⟨Z794,(R Z1900 u97 97),(R u127 (R u119 Z2852 119) 127),Z4070⟩⟩,⟨⟨Z308,(R u82 Z1113 82),(R u98 Z2160 98),Z3317⟩,⟨Z519,Z1433,Z2339,Z3724⟩,⟨Z677,(R u98 Z1735 98),Z2682,Z3946⟩,⟨Z816,(R u98 Z1950 98),Z2946,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R (R Z1982 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨Z329,(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨Z543,Z1440,Z2345,Z3762⟩,⟨Z704,Z1751,Z2693,Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z941 u17 17) u27 27),Z2042,(R Z3016 u114 114)⟩,⟨Z378,Z1200,Z2229,Z3465⟩,⟨Z594,(R (R Z1499 u95 95) u125 125),Z2375,Z3832⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),(R u119 Z2742 119),Z4019⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1008 82),Z2061,(R Z3123 u128 128)⟩,⟨Z404,Z1232,Z2262,Z3582⟩,⟨Z616,Z1536,(R (R Z2482 u111 111) u128 128),(R (R Z3901 u27 27) u91 91)⟩,⟨Z783,Z1867,(R Z2802 u114 114),Z4053⟩⟩,⟨⟨Z262,Z1069,Z2109,(R u61 Z3187 61)⟩,⟨Z471,(R u82 Z1331 82),Z2307,Z3670⟩,⟨Z654,(R (R Z1631 u31 31) u64 64),(R u119 Z2621 119),Z3929⟩,⟨Z805,(R u34 Z1917 34),(R (R Z2883 u55 55) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4132,(R u1 Z91 1),(R u1 Z91 1)⟩,Z825,(R Z2006 u111 111),(R (R Z2964 u123 123) u125 125)⟩,⟨Z333,(R (R Z1154 u31 31) u55 55),Z2198,Z3337⟩,⟨Z556,(R Z1444 u91 91),Z2359,Z3784⟩,⟨Z713,Z1777,(R u61 Z2708 61),(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z967 u81 81) u91 91),Z2046,(R (R Z3092 u59 59) u64 64)⟩,⟨Z384,Z1214,Z2241,Z3491⟩,⟨Z598,Z1513,Z2379,Z3860⟩,⟨Z755,(R u98 Z1828 98),Z2756,(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1012 82),Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u1 Z421 1),Z1280,Z2268,Z3616⟩,⟨Z621,Z1541,(R Z2487 u128 128),Z3908⟩,⟨Z787,Z1886,(R u127 (R u119 Z2840 119) 127),Z4059⟩⟩,⟨⟨Z288,Z1076,(R u34 Z2128 34),Z3223⟩,⟨(R Z507 u66 66),Z1406,(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨Z659,(R (R Z1654 u95 95) u128 128),(R Z2644 u123 123),Z3935⟩,⟨Z809,(R u98 Z1937 98),(R u119 Z2889 119),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2016,Z2994⟩,⟨Z341,(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨(R Z563 u91 91),Z1478,Z2364,Z3794⟩,⟨Z718,Z1789,(R u119 Z2727 119),Z3971⟩⟩,⟨⟨Z175,(R u18 Z973 18),Z2053,Z3112⟩,⟨Z389,Z1223,Z2253,Z3498⟩,⟨Z605,Z1525,(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1838 98),(R Z2778 u50 50),(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1038,(R Z2089 u33 33),(R u63 (R u61 Z3138 61) 63)⟩,⟨(R u65 Z441 65),(R u18 Z1303 18),Z2273,Z3620⟩,⟨Z645,Z1547,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3916⟩,⟨Z791,Z1893,(R u127 (R u119 Z2847 119) 127),Z4067⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1107 82),(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z512,Z1413,Z2329,Z3719⟩,⟨Z665,(R Z1658 u128 128),(R Z2671 u50 50),Z3940⟩,⟨Z813,(R u98 Z1944 98),Z2901,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4156,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2028,Z3003⟩,⟨Z349,Z1190,(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨Z585,(R (R Z1495 u95 95) u125 125),Z2369,Z3828⟩,⟨Z723,(R Z1795 u97 97),Z2733,Z3977⟩⟩,⟨⟨Z186,(R u82 Z997 82),Z2057,(R (R Z3119 u123 123) u128 128)⟩,⟨Z400,Z1227,Z2257,Z3539⟩,⟨Z612,Z1530,(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z779,Z1850,Z2789,(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),Z1057,Z2097,(R u61 Z3182 61)⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R u61 Z2286 61),Z3641⟩,⟨Z650,Z1606,Z2604,(R (R Z3923 u27 27) u91 91)⟩,⟨Z795,(R Z1901 u97 97),(R u119 Z2855 119),Z4073⟩⟩,⟨⟨Z309,(R u82 Z1114 82),(R u98 Z2161 98),Z3319⟩,⟨Z525,Z1436,Z2341,Z3756⟩,⟨Z679,(R u98 Z1736 98),Z2683,Z3949⟩,⟨Z817,Z1955,Z2947,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,Z822,(R (R Z1983 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨Z330,Z1126,(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨Z545,(R Z1441 u91 91),Z2356,Z3763⟩,⟨Z705,Z1763,(R Z2694 u114 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,Z949,Z2043,(R Z3017 u114 114)⟩,⟨Z380,Z1202,Z2230,Z3467⟩,⟨Z595,Z1500,Z2376,Z3848⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1814 34),(R Z2751 u125 125),Z4025⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1009 82),Z2062,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z405,Z1233,Z2265,Z3602⟩,⟨Z617,Z1538,(R (R Z2484 u111 111) u128 128),Z3903⟩,⟨Z784,Z1868,(R Z2805 u114 114),Z4054⟩⟩,⟨⟨(R Z272 u2 2),(R Z1070 u81 81),(R Z2112 u97 97),Z3220⟩,⟨Z486,(R u82 Z1332 82),Z2309,Z3680⟩,⟨Z656,Z1643,Z2623,Z3930⟩,⟨Z806,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4135,(R u1 Z99 1),(R u1 Z99 1)⟩,Z826,Z2011,Z2965⟩,⟨Z334,(R (R Z1155 u31 31) u55 55),Z2200,Z3339⟩,⟨(R Z559 u91 91),(R Z1445 u91 91),Z2361,Z3787⟩,⟨Z714,Z1779,(R u61 Z2709 61),Z3966⟩⟩,⟨⟨Z172,(R (R Z969 u81 81) u91 91),Z2047,(R (R Z3093 u59 59) u64 64)⟩,⟨Z385,Z1216,Z2242,Z3493⟩,⟨Z599,Z1514,Z2380,Z3861⟩,⟨(R Z772 u111 111),(R u98 Z1829 98),Z2757,(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1021,Z2068,(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u65 Z434 65),(R (R Z1282 u81 81) u91 91),Z2269,Z3617⟩,⟨Z622,Z1542,Z2488,Z3909⟩,⟨Z788,Z1887,(R u127 (R u119 Z2841 119) 127),Z4060⟩⟩,⟨⟨Z293,(R u18 Z1081 18),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1407,(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨Z660,(R (R Z1655 u95 95) u128 128),Z2647,Z3936⟩,⟨Z810,(R u98 Z1938 98),(R u119 Z2892 119),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),Z2019,Z2995⟩,⟨Z343,Z1182,(R Z2218 u111 111),Z3397⟩,⟨(R Z564 u91 91),Z1479,Z2365,Z3800⟩,⟨Z719,Z1790,(R u119 Z2729 119),Z3972⟩⟩,⟨⟨Z176,(R u18 Z983 18),Z2054,Z3113⟩,⟨Z391,Z1224,Z2254,Z3506⟩,⟨Z607,Z1527,(R Z2457 u47 47),Z3866⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),Z2781,(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1039,Z2091,(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),Z2275,Z3632⟩,⟨Z646,Z1548,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3917⟩,⟨Z792,Z1894,(R u127 (R u119 Z2849 119) 127),Z4068⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1108 82),(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨Z513,(R Z1418 u27 27),Z2332,Z3721⟩,⟨Z666,(R u34 Z1723 34),Z2678,(R (R Z3944 u27 27) u91 91)⟩,⟨Z814,(R u98 Z1948 98),(R Z2911 u128 128),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,Z2031,Z3004⟩,⟨Z350,Z1191,(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨Z588,(R (R Z1496 u95 95) u125 125),Z2370,Z3829⟩,⟨Z724,(R Z1796 u97 97),Z2736,Z3979⟩⟩,⟨⟨Z187,(R u82 Z998 82),Z2058,(R (R Z3120 u123 123) u128 128)⟩,⟨Z401,Z1228,Z2258,Z3540⟩,⟨Z613,Z1533,Z2472,Z3896⟩,⟨Z780,Z1852,Z2793,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1058,Z2102,(R u61 Z3183 61)⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),(R u61 Z2293 61),Z3644⟩,⟨Z651,Z1617,(R (R Z2615 u55 55) u59 59),Z3924⟩,⟨Z796,(R Z1903 u97 97),Z2875,Z4074⟩⟩,⟨⟨Z310,(R u82 Z1115 82),(R u98 Z2163 98),Z3321⟩,⟨Z530,Z1437,Z2342,Z3758⟩,⟨Z680,(R u98 Z1739 98),Z2690,Z3951⟩,⟨Z818,Z1958,Z2948,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
