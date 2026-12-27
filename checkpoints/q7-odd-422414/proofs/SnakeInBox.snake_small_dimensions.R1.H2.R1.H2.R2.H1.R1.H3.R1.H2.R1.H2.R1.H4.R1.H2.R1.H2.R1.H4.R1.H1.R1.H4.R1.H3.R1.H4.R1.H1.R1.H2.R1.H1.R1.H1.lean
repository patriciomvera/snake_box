import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2333052 : Store4 := (node (node (node (node (node (lf 155655) (lf 101716906541208) (lf 121510733439179) (lf 3383707)) (node (lf 117108525703317) (lf 5436416071) (lf 123709555343520) (lf 3490135)) (node (lf 2214830105) (lf 12322848423038629232654) (lf 62129722466349) (lf 3506559)) (node (lf 15906218125) (lf 14832836821) (lf 139104664576181) (lf 136355146301546))) (node (node (lf 10134610055) (lf 1024061) (lf 68725987057749) (lf 3211559)) (node (lf 117657945956498) (lf 50033081294923) (lf 128108608643271) (lf 3162467)) (node (lf 1482921) (lf 62128917192777) (lf 1135037413930401964) (lf 117657945423896)) (node (lf 1369155862660481064) (lf 119311441748119) (lf 13872528070710125068344) (lf 1369155862660481064))) (node (node (lf 11476787339) (lf 1441222253529727024) (lf 123709890928797) (lf 3375425)) (node (lf 237595) (lf 120410416439435) (lf 13282196226605859799080) (lf 3244397)) (node (lf 7046897705) (lf 63228026200147) (lf 132506990543024) (lf 117661569302606)) (node (lf 4094074901) (lf 53332287332377) (lf 14020102025498287898684) (lf 4094074901))) (node (node (lf 1204243) (lf 47834057990151) (lf 778331) (lf 3162443)) (node (lf 103914654638235) (lf 15906480331) (lf 1630361895557480490) (lf 3342709)) (node (lf 128654404575370) (lf 1089990970954121427) (lf 133605831098546) (lf 126458467762266)) (node (lf 170428060811302) (lf 136903762026649) (lf 1056889) (lf 170428060811302)))) (node (node (node (lf 1204363) (lf 4094058539) (lf 120960977617050) (lf 3359007)) (node (lf 47830433718291) (lf 7047094345) (lf 194621209362531) (lf 3391835)) (node (lf 6509830169) (lf 114363102478534) (lf 139104396091627) (lf 1687630)) (node (lf 11879669903) (lf 14832803989) (lf 139104664330421) (lf 138554572243056))) (node (node (lf 13356032135) (lf 8389107765) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 58829174300683) (lf 127558852821190) (lf 3342691)) (node (lf 6912548903) (lf 132505178595533) (lf 62129722499121) (lf 128653061865496)) (node (lf 1466419) (lf 972895731106496662) (lf 136905574121688) (lf 1466419))) (node (node (lf 13624500363) (lf 630857) (lf 139103053717661) (lf 3506497)) (node (lf 6107127827) (lf 981897982156300426) (lf 136904835915977) (lf 3375473)) (node (lf 12416589993) (lf 63228026183699) (lf 64329148555315) (lf 128656685744206)) (node (lf 12148170901) (lf 103972048106303450790821912) (lf 139104597409980) (lf 12148170901))) (node (node (lf 5570256915) (lf 127007486189767) (lf 1843297) (lf 3490127)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 129207851638955) (lf 3449251)) (node (lf 7315234859) (lf 1089990970954113170) (lf 66528306159669) (lf 138553095848026)) (node (lf 1515577) (lf 136903761928345) (lf 3162371) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 172627352502314) (lf 1810525) (lf 3522847)) (node (lf 188435) (lf 14564270279) (lf 16242229475) (lf 3244381)) (node (lf 6509830173) (lf 113813011087502) (lf 139104127639725) (lf 1884262)) (node (lf 1400999) (lf 48934106587207) (lf 1135043461982617780) (lf 1400999))) (node (node (lf 2885804043) (lf 103915929829532) (lf 139103322218715) (lf 3408183)) (node (lf 101715631349909) (lf 12175328519691929477130) (lf 1908841) (lf 3211625)) (node (lf 15503515783) (lf 132506252353741) (lf 13577380161132188794928) (lf 113260167282716)) (node (lf 942131) (lf 53332287348821) (lf 136904768684216) (lf 942131))) (node (node (lf 112161730035853) (lf 1745101) (lf 9298154428528259072156) (lf 3195205)) (node (lf 120407060603027) (lf 5436448843) (lf 136904835670185) (lf 3391859)) (node (lf 15637749897) (lf 120410953392339) (lf 1666395641519685682) (lf 138552290541646)) (node (lf 16443187381) (lf 123709622509769) (lf 1139544861982818492) (lf 16443187381))) (node (node (lf 12013723795) (lf 127008023109831) (lf 106390194929471084095471648) (lf 3342673)) (node (lf 2214813719) (lf 1695823) (lf 129758144315562) (lf 3391869)) (node (lf 11879686315) (lf 7852433491) (lf 68727597867061) (lf 133055940280416)) (node (lf 991289) (lf 9150593986187708924056) (lf 3260675) (lf 991289)))) (node (node (node (lf 4764917767) (lf 1548349) (lf 53332555816989) (lf 3260709)) (node (lf 712727) (lf 15638143177) (lf 1612345848116297798) (lf 3440993)) (node (lf 15033704604) (lf 53331750412361) (lf 132507057627309) (lf 2031736)) (node (lf 96768433111182) (lf 12617996333166656897046) (lf 66528305946681) (lf 96768433111182))) (node (node (lf 9597722763) (lf 4094107697) (lf 139103053766861) (lf 3391803)) (node (lf 7969822186296669536392) (lf 129207314784459) (lf 66527500755017) (lf 3441003)) (node (lf 7046766631) (lf 1080978823360118984) (lf 132507057660081) (lf 128653330300956)) (node (lf 1482805) (lf 53332287348761) (lf 68727329235005) (lf 1482805))) (node (node (lf 1216014781350232070) (lf 56630151028807) (lf 6510338127) (lf 3162439)) (node (lf 119857237680266) (lf 7315529805) (lf 1925227) (lf 3539315)) (node (lf 7181000715) (lf 133605361377491) (lf 133605898215603) (lf 131955757547606)) (node (lf 3825623079) (lf 119311441666201) (lf 8658067553) (lf 3825623079))) (node (node (lf 14161436819) (lf 963883583378350214) (lf 123709823844560) (lf 3359063)) (node (lf 1288081172622163982) (lf 12322848423588720623686) (lf 68726792478797) (lf 3383707)) (node (lf 11879686285) (lf 14564368595) (lf 139104933028083) (lf 133056342933606)) (node (lf 8120639529) (lf 12765570287955625001034) (lf 3449251) (lf 8120639529))))) (node (node (node (node (lf 141838208024582) (lf 136351858458792) (lf 120410684874907) (lf 3244303)) (node (lf 954862087519248530) (lf 5973286983) (lf 1859683) (lf 3539287)) (node (lf 270365) (lf 114912858300615) (lf 13429734148749316948012) (lf 3539327)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 139104933028053) (lf 138554169589866))) (node (node (lf 13355835527) (lf 8389107765) (lf 68725987057741) (lf 3309863)) (node (lf 117657945956486) (lf 58829174317131) (lf 128108608643239) (lf 3228003)) (node (lf 1482925) (lf 12396644407632502292552) (lf 1135039063399170220) (lf 119856968712216)) (node (lf 16174686381) (lf 118211661586583) (lf 13872528070709319761976) (lf 16174686381))) (node (node (lf 13624270987) (lf 1441222253529727008) (lf 139103322218701) (lf 3408193)) (node (lf 6107144219) (lf 129206509461643) (lf 136905372803303) (lf 3309933)) (node (lf 11879653543) (lf 63228026216531) (lf 132506722107568) (lf 119860592590926)) (node (lf 7852236853) (lf 66526963769417) (lf 139104664527069) (lf 7852236853))) (node (node (lf 1812111379) (lf 12027736546106405347334) (lf 6376054863) (lf 3244363)) (node (lf 103914386186389) (lf 14832771277) (lf 130307900334283) (lf 3252619)) (node (lf 1417261) (lf 981902380739747986) (lf 2007157) (lf 128657491050586)) (node (lf 170428060811286) (lf 136904298930377) (lf 8657969249) (lf 170428060811286)))) (node (node (node (lf 9799024774) (lf 4094058523) (lf 120960977551514) (lf 3408159)) (node (lf 204823) (lf 7047159881) (lf 194621209395299) (lf 3473755)) (node (lf 794657) (lf 936862535504150670) (lf 132507057873101) (lf 1753174)) (node (lf 1450151) (lf 16443416725) (lf 1135043461982863540) (lf 136355683172466))) (node (node (lf 109962438189190) (lf 8389107757) (lf 105181121531399715324264476) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 58829979607051) (lf 127558852821158) (lf 3424615)) (node (lf 6912532487) (lf 123709085573321) (lf 62129454063665) (lf 131951596797976)) (node (lf 434227) (lf 118761685827734) (lf 136905574121656) (lf 434227))) (node (node (lf 7453250302387237781643) (lf 178126521466952) (lf 139103053652125) (lf 3522881)) (node (lf 221195) (lf 1053955576194228362) (lf 136904835915945) (lf 3457393)) (node (lf 15637815465) (lf 12470404365078758055954) (lf 64329148424243) (lf 131955220676686)) (node (lf 16443154611) (lf 123709622509781) (lf 139104597278908) (lf 16443154611))) (node (node (lf 5570453523) (lf 113812943986823) (lf 53332555800657) (lf 3539279)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 129758144512202) (lf 3187075)) (node (lf 4094042157) (lf 1744981) (lf 68727329415253) (lf 126458870415456)) (node (lf 466997) (lf 9150593986187843240136) (lf 3187075) (lf 466997)))) (node (node (node (lf 2617368583) (lf 172627352502298) (lf 53332555817045) (lf 3178789)) (node (lf 5838659603) (lf 15638012103) (lf 16242262243) (lf 3342685)) (node (lf 6509830169) (lf 1712209) (lf 130307900154029) (lf 1917034)) (node (lf 11476983951) (lf 48934106587159) (lf 2039929) (lf 11476983951))) (node (node (lf 5033287691) (lf 138551150149804) (lf 123709890977949) (lf 3424567)) (node (lf 6789122479188201341064) (lf 120410416455883) (lf 66528037642343) (lf 3309929)) (node (lf 126455112851590) (lf 132506252353737) (lf 13577380161131920359472) (lf 119857237147676)) (node (lf 7717937171) (lf 66526426882133) (lf 1121530463204868280) (lf 7717937171))) (node (node (lf 1171471) (lf 14228750536) (lf 9298167940976408625308) (lf 3227973)) (node (lf 120407060603019) (lf 6241755211) (lf 1080992019110232232) (lf 3424627)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 1666395090623021106) (lf 119861129461846)) (node (lf 16443220149) (lf 136904298930391) (lf 25636634718) (lf 16443220149))) (node (node (lf 14161207443) (lf 118211393151111) (lf 106390194929471083827036192) (lf 3162451)) (node (lf 2214780943) (lf 44535523139599) (lf 129207784521898) (lf 3416479)) (node (lf 12684992683) (lf 6241853525) (lf 13724918087124272185396) (lf 136354475212896)) (node (lf 8120639529) (lf 1794139) (lf 3293443) (lf 8120639529)))) (node (node (node (lf 4765048839) (lf 499765) (lf 68725718605909) (lf 3309861)) (node (lf 118207768879251) (lf 14564270217) (lf 1612345848116297766) (lf 3490145)) (node (lf 15033704600) (lf 62127843434569) (lf 139104127393965) (lf 2064508)) (node (lf 1450033) (lf 12617996333166656798742) (lf 66527500640313) (lf 1450033))) (node (node (lf 10403029131) (lf 4094107681) (lf 121510733389981) (lf 3506491)) (node (lf 7969822190145161576584) (lf 120410282221707) (lf 66527500754985) (lf 3457387)) (node (lf 3825606697) (lf 1080987069898653896) (lf 132506789224625) (lf 131951865233436)) (node (lf 7852171315) (lf 66526426882121) (lf 14020102025498824900700) (lf 7852171315))) (node (node (lf 13892706443) (lf 43435608825863) (lf 794719) (lf 3211591)) (node (lf 119857170497674) (lf 7315628109) (lf 1630362445917470794) (lf 3178869)) (node (lf 1342130966025822218) (lf 120410953375891) (lf 134156727894226) (lf 136353804124246)) (node (lf 3825623063) (lf 136903762043033) (lf 1056893) (lf 3825623063))) (node (node (lf 29139004497941) (lf 1035941177416278150) (lf 1013430876934635680) (lf 3408215)) (node (lf 1288081172622131214) (lf 100948774286038799349235726) (lf 68726792478765) (lf 3408255)) (node (lf 15906250925) (lf 14832804051) (lf 136905641320661) (lf 136354877866086)) (node (lf 8120639513) (lf 12765570287955625000986) (lf 3482023) (lf 8120639513))))) (node (node (node (node (lf 1138823) (lf 136351858458776) (lf 120960977617098) (lf 3490073)) (node (lf 1237015) (lf 7047028807) (lf 63229100089443) (lf 3211609)) (node (lf 6509830173) (lf 114912858300559) (lf 13429788191944845393964) (lf 1245208)) (node (lf 11879669927) (lf 14564368533) (lf 139104933028021) (lf 133057014022256))) (node (node (lf 11208417415) (lf 8389107757) (lf 68725987057693) (lf 3162411)) (node (lf 117657878806662) (lf 58829979639883) (lf 128108608413863) (lf 3260771)) (node (lf 12081004712) (lf 12396716465226540220488) (lf 1974385) (lf 123155503644696)) (node (lf 16174686377) (lf 118761685926086) (lf 136905641238745) (lf 16174686377))) (node (node (lf 11476885643) (lf 1441222253529661472) (lf 123709890863261) (lf 3440961)) (node (lf 6107144219) (lf 129207314768011) (lf 132506789404873) (lf 3342701)) (node (lf 12416524455) (lf 50033618214931) (lf 1085497268139327664) (lf 123159127523406)) (node (lf 12416622771) (lf 53332287234073) (lf 139104127525053) (lf 12416622771))) (node (node (lf 3422740499) (lf 12027736550504451858438) (lf 778327) (lf 3342667)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 130307900334251) (lf 3375481)) (node (lf 3288703019) (lf 1089988771796639890) (lf 68727597867123) (lf 131956025983066)) (node (lf 170428060712982) (lf 123709622395033) (lf 1056881) (lf 170428060712982)))) (node (node (node (lf 1105927) (lf 4093992987) (lf 990912328639266970) (lf 3440927)) (node (lf 5838675991) (lf 99135754527527676485877768) (lf 133606435250403) (lf 3490139)) (node (lf 2214830105) (lf 114363102478478) (lf 132507057873069) (lf 1785946)) (node (lf 11879637135) (lf 9003002018649834406036) (lf 1117027414004367540) (lf 138554706460786))) (node (node (lf 1138699) (lf 139100905971869) (lf 123709890978005) (lf 3211569)) (node (lf 101715094462613) (lf 12175256455500821782538) (lf 127558852591782) (lf 3457383)) (node (lf 1324114368224616454) (lf 132505178595529) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 7717953587) (lf 118211594469526) (lf 136905573990584) (lf 7717953587))) (node (node (lf 94568470126730) (lf 1679561) (lf 9298167940976811344076) (lf 3547567)) (node (lf 6107127819) (lf 1053962173263995018) (lf 136905372803273) (lf 3482023)) (node (lf 12416524425) (lf 12470512451469814947858) (lf 1666395641519816786) (lf 133054732320846)) (node (lf 12685090997) (lf 136903762043093) (lf 139104060407996) (lf 12685090997))) (node (node (lf 12013707411) (lf 127008023060679) (lf 106390194929471084095537232) (lf 3178833)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 129758144512170) (lf 3219847)) (node (lf 7315267629) (lf 5973385299) (lf 68727329415221) (lf 128657893703776)) (node (lf 466985) (lf 8265118743802991411352) (lf 3195139) (lf 466985)))) (node (node (node (lf 4764852231) (lf 172627352436762) (lf 53332555817037) (lf 3195173)) (node (lf 188423) (lf 14564335817) (lf 1892455) (lf 3318163)) (node (lf 123705863938201) (lf 53331750412365) (lf 139104396091597) (lf 1966192)) (node (lf 1400975) (lf 48934106488855) (lf 66528306077785) (lf 1400975))) (node (node (lf 2885902347) (lf 138551150149788) (lf 139103053766869) (lf 3522871)) (node (lf 7969714099905612644488) (lf 129206509478091) (lf 62129454243913) (lf 3342697)) (node (lf 3288670247) (lf 8855446076609906966728) (lf 132507057856721) (lf 123155772080156)) (node (lf 133602810945683) (lf 53332287348809) (lf 2072701) (lf 133602810945683))) (node (node (lf 5301723147) (lf 1630279) (lf 6510338139) (lf 3293509)) (node (lf 85772310036618) (lf 7315497035) (lf 1117020816129196200) (lf 3473779)) (node (lf 1400875) (lf 133605361361107) (lf 134706483716307) (lf 123159664394326)) (node (lf 16443154581) (lf 123709622509721) (lf 8658067577) (lf 16443154581))) (node (node (lf 12013756563) (lf 127007486173319) (lf 123709890961617) (lf 3277139)) (node (lf 1812127759) (lf 44535523106831) (lf 1941613) (lf 3539325)) (node (lf 15906218155) (lf 7852466261) (lf 13724936101522781667380) (lf 138553498501216)) (node (lf 8120639513) (lf 51133398278219) (lf 3326211) (lf 8120639513)))) (node (node (node (lf 10134560903) (lf 499757) (lf 68725718605901) (lf 3326245)) (node (lf 118207768879239) (lf 15638012041) (lf 1612345848116068390) (lf 3514795)) (node (lf 160532187676712) (lf 62128917192783) (lf 1135039063399416012) (lf 85772107743256)) (node (lf 7583703085) (lf 12617996332616565440534) (lf 13872528070710125199448) (lf 7583703085))) (node (node (lf 13624254603) (lf 4094042145) (lf 139103053766813) (lf 3522875)) (node (lf 7969822190145161560200) (lf 129206375243915) (lf 13282160193960348811304) (lf 3539307)) (node (lf 3288670217) (lf 1728595) (lf 132506990739664) (lf 136349911810076)) (node (lf 4094107701) (lf 66526426882073) (lf 14020102025498824900668) (lf 4094107701))) (node (node (lf 13892706439) (lf 56630687899719) (lf 6376087639) (lf 3342663)) (node (lf 1286173) (lf 14027432139) (lf 1630362445917470762) (lf 3277173)) (node (lf 15772000427) (lf 133605092909203) (lf 134156727894194) (lf 138552827412566)) (node (lf 3825524759) (lf 136904298930389) (lf 8658034801) (lf 3825524759))) (node (node (lf 46731190542357) (lf 1035945575462789254) (lf 123709823844512) (lf 3424599)) (node (lf 1288081172219478030) (lf 12322848423588720623630) (lf 68727060930637) (lf 3441023)) (node (lf 12684992653) (lf 16443416787) (lf 136905641320629) (lf 138553901154406)) (node (lf 136901614280857) (lf 12765570287955624935450) (lf 3514795) (lf 136901614280857))))) (node (node (node (node (lf 1204359) (lf 136351858360472) (lf 990912328639266970) (lf 3375389)) (node (lf 1677910035) (lf 5973352521) (lf 194620672491619) (lf 3359067)) (node (lf 270361) (lf 114912858267791) (lf 13429788193594314162220) (lf 1277980)) (node (lf 1450155) (lf 16443482325) (lf 136905641074869) (lf 136355548954736))) (node (node (lf 13355901063) (lf 8389107741) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 31337759285257) (lf 50033081278475) (lf 127008828350631) (lf 3309923)) (node (lf 1368103) (lf 123709085573325) (lf 62129722695729) (lf 126454038577176)) (node (lf 131953275011240) (lf 118761685926038) (lf 136905641238713) (lf 131953275011240))) (node (node (lf 13624369291) (lf 1441222253261226016) (lf 139103322218653) (lf 3473729)) (node (lf 221203) (lf 1053962173398221003) (lf 132506789404841) (lf 3285391)) (node (lf 15637749927) (lf 63227757748243) (lf 1990771) (lf 126457662455886)) (node (lf 12685058227) (lf 66526963769369) (lf 139104597410012) (lf 12685058227))) (node (node (lf 5570224147) (lf 118211393167559) (lf 778319) (lf 3359055)) (node (lf 8117288054694580748428) (lf 14027432077) (lf 130307900137643) (lf 3424633)) (node (lf 4094009387) (lf 1089990970819895442) (lf 66528306159701) (lf 136354072559706)) (node (lf 170427658059798) (lf 136904298930329) (lf 1056865) (lf 170427658059798)))) (node (node (node (lf 1006706695) (lf 3422904347) (lf 120410617757850) (lf 3490079)) (node (lf 5838675991) (lf 14027399367) (lf 15705358563) (lf 3539291)) (node (lf 53328528777241) (lf 114363102445710) (lf 139104127639757) (lf 1835104)) (node (lf 1450127) (lf 1761367) (lf 1135041812513849524) (lf 138555109113976))) (node (node (lf 1812062219) (lf 139100905906333) (lf 123709890977997) (lf 3359031)) (node (lf 101715631349911) (lf 12175328513094859710474) (lf 127008761233574) (lf 3178857)) (node (lf 15503532199) (lf 132506252353743) (lf 13577380161132188991536) (lf 138548666662936)) (node (lf 417811) (lf 1777753) (lf 1121530463204868280) (lf 417811))) (node (node (lf 112161729912970) (lf 1745097) (lf 8265136760400524181660) (lf 3178821)) (node (lf 745499) (lf 1679437) (lf 136905372803241) (lf 3359091)) (node (lf 15637881001) (lf 12470512453668838203410) (lf 1666395641519816754) (lf 136353267253326)) (node (lf 12416622741) (lf 119311441764505) (lf 1139544861982818492) (lf 12416622741))) (node (node (lf 10403111059) (lf 118210990497927) (lf 106390194929471084095537184) (lf 3244369)) (node (lf 8117414157133615890572) (lf 8707854109071898132620) (lf 1062978719843958954) (lf 3375485)) (node (lf 7315365933) (lf 6241820755) (lf 68727597867093) (lf 131956428636256)) (node (lf 466969) (lf 9150562459341049888920) (lf 3227907) (lf 466969)))) (node (node (node (lf 2617434119) (lf 172626681348122) (lf 68725987057755) (lf 3227941)) (node (lf 5838659591) (lf 15638077641) (lf 57731273482279) (lf 3375457)) (node (lf 10805805208) (lf 62127843434573) (lf 139104396091565) (lf 1982578)) (node (lf 1368207) (lf 12617996333166656897094) (lf 66528306077753) (lf 1368207))) (node (node (lf 5033517067) (lf 138551150084252) (lf 121510733455517) (lf 3359035)) (node (lf 7969822190145161576596) (lf 113813212455051) (lf 62129454243881) (lf 3391851)) (node (lf 3825541159) (lf 1008921229322191048) (lf 132507057856689) (lf 126454307012636)) (node (lf 12081062034) (lf 66526963769431) (lf 68727329366109) (lf 12081062034))) (node (node (lf 5301723143) (lf 47834058006599) (lf 6510338135) (lf 3342661)) (node (lf 119857237680274) (lf 6241787981) (lf 1117024664621220008) (lf 3506547)) (node (lf 7181017131) (lf 133604958691475) (lf 134706483585203) (lf 126458199326806)) (node (lf 9002857885867424759956) (lf 136903762043081) (lf 8658067569) (lf 9002857885867424759956))) (node (node (lf 14161240211) (lf 127008023044231) (lf 123709622460577) (lf 3342675)) (node (lf 1288081172622163990) (lf 43435743043599) (lf 68727060930667) (lf 3359103)) (node (lf 12685025453) (lf 7852499029) (lf 13724936103172250435636) (lf 131956831289446)) (node (lf 8120639541) (lf 51133398278171) (lf 3350935) (lf 8120639541)))) (node (node (node (lf 13355786375) (lf 499741) (lf 68725718605853) (lf 3162407)) (node (lf 83573018345606) (lf 1663051) (lf 1612345298024710182) (lf 3539297)) (node (lf 1417385) (lf 62128917192781) (lf 1080994218401956012) (lf 113259898847256)) (node (lf 7583703081) (lf 119311441748167) (lf 13872528070710125199416) (lf 7583703081))) (node (node (lf 10403045515) (lf 3825606689) (lf 139103322218709) (lf 3350935)) (node (lf 1269787) (lf 129207314800843) (lf 13282196222757367775272) (lf 3178861)) (node (lf 7046832169) (lf 50033618231379) (lf 132506990739632) (lf 138548935098396)) (node (lf 7852204085) (lf 66526963769429) (lf 14020102025498824769596) (lf 7852204085))) (node (node (lf 113259295359110) (lf 56630687948871) (lf 6376087631) (lf 3375433)) (node (lf 85837127663781805736280084) (lf 14832738507) (lf 1630362445917274154) (lf 3309941)) (node (lf 15771984011) (lf 133605361344659) (lf 134156727763122) (lf 123159932829786)) (node (lf 3422871575) (lf 123709622493337) (lf 8658034785) (lf 3422871575))) (node (node (lf 86321931657363) (lf 1646665) (lf 123709823778976) (lf 3473751)) (node (lf 1318945) (lf 12322848423588720590862) (lf 68727060930605) (lf 3473791)) (node (lf 15906349229) (lf 14295916693) (lf 139104664576213) (lf 131957099724906)) (node (lf 136901614182553) (lf 12765570287405265141786) (lf 3547567) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4618e845905f1 0xc323c9c29504a5 0x18223cac311051e 0x1e5e32086098df2) (w 0x12cc3b9479981ee 0x1be4320479b8ed6 0x1e7e06780f68f3b 0x1e863b384550216)) (q (w 0x1b9a325c5ff0c95 0x1e9632287a38dd2 0x94a3d3c48d0951 0x1ba434c43d987b2) (w 0x116c23946998dce 0x16723d4c10b0dcf 0x33c3b047ab8966 0x1ebe30486968f5b))) (q (q (w 0x180630086f70ba5 0x1a5a3d8c6f90dc9 0x1be437b47b38df2 0x1ede2e986970f6b) (w 0x1be431b47b988e6 0x1ab62fd86ac8c6f 0x1ed437247bb893e 0x1ef63d585d30f6b)) (q (w 0x10123d8c7b10c5d 0xa5c26b47bf857e 0x1f0e0a384d68f83 0x2a3e2c021061d) (w 0xb743c947c78086 0x1b223e5c30f0f93 0x18423e6c6f70df2 0x1b8c36047cf8bfe)))) (q (q (q (w 0x1f4e28286170fa3 0x92c28287d10ca5 0x1f4638085d28a0b 0x18442e985ff0e05) (w 0x42c04c879e8c23 0x87c39d47d588ae 0x90c10f87328faf 0x1f6e04e83aa8fb3)) (q (w 0x42c3eec0cf01f1 0x1f2e3e583108fbf 0x14ca3f0c10b0e1d 0x91c23987e38b36) (w 0x1f9632086970d92 0x9023f3c1f103c1 0xa541d547e98442 0x7140db47eb851e))) (q (q (w 0x5cc0ba85c88fdb 0x1fc631b86408fdf 0x42c11082430422 0x142429e47f38bb2) (w 0x1fde1bc87c88feb 0x1a443fcc6e30ca5 0x16c23fdc4270496 0x15e42af47fd87b6)) (q (w 0x200628484ea8fff 0x1a6a401c4cd0b51 0x201e32488058d3a 0x12022d9c3e70b65) (w 0x179c39248098666 0x19a634e86689017 0x11c22fcc5f90c65 0x1bcc32146338f5e))))) (q (q (q (q (w 0x34c005480d8de2 0x1be4343480f81a2 0x18ea408c6970d0f 0x1bcc31c48138bfa) (w 0x1a3240ac60b0c73 0x176c3ba48139026 0x206608a88178bce 0x1dd240dc5e70ebd)) (q (w 0x17dc32b481d887a 0x94a40fc61d0496 0x110c21f88218656 0xc22411c47d0902) (w 0x10bc410482584e2 0x209e1ad800a9043 0x94a37ec6fd0ba5 0xf62414c443087e))) (q (q (w 0xd641d243d9879e 0x36400480d69057 0x366193825281af 0x20b623384650e81) (w 0x1682317c6f90c5d 0x18bc320482f8f4a 0x11fc3e484049063 0x1ba433e48338862)) (q (w 0xe6c41ac60d0cfb 0x19e637c8678906f 0x94a41cc5f90c19 0x19e434b483b8872) (w 0x20fe37986f0907b 0x16b2307c5fd0c1d 0x7c43b9484187b6 0x17f434d84709087)))) (q (q (q (w 0x1a6e327824a8bfb 0x17de08e85f70c39 0x16b230ec0730811 0x201c12248458af2) (w 0x1f4e3e9811c908f 0x1572424c6390c61 0x1234276484b8af2 0x199e37c8666909b)) (q (w 0xccc414484f8d2e 0x214e379868890a3 0xcc423c48558cf6 0x160c266882904a6) (w 0x21662d685b110af 0x16a242dc5e10eb5 0x178c3b9485d8af2 0x17843b9485f8bba))) (q (q (w 0x131c25648618bce 0x20dc07d4863825e 0x219e160840490cb 0x1de63bc83430ec1) (w 0x21a6110821f0e7d 0x174c122879d0ded 0x21ae259849c8f3b 0x1d7a436c4850ed9)) (q (w 0x13ba437c7350186 0x13be15a815d0a26 0x150429f829709a9 0x21ce060873690e3) (w 0x3ea380c69d0e01 0x177c3c348758c22 0x150a42fc85f0ede 0x1b2a43bc2950532)))))) (q (q (q (q (q (w 0x107c3af48798bf6 0x13c220fc7350eea 0xcea43dc17302fe 0x81243ec24f04a2) (w 0x1b4a102c2070242 0xb7416642078dd2 0x1b3e37c86ce8da7 0x150c29f82e50a41)) (q (w 0x47c09182028df3 0x2206406824290ff 0x18c2441c35104a5 0x1c3a442c6d10de6) (w 0x1b942d1488788b6 0x222e189830e9113 0x492446c1710249 0x1bac2f4488f8292))) (q (q (w 0x47400186131123 0x1b4637986d09127 0x225602e805b0015 0xaa041c3850105) (w 0x7c43c0429b8536 0x17ac2f48002870b 0x17ae147827c8bd3 0xc3244bc027061d)) (q (w 0x1cb22f5c3110bd6 0x94a44cc1ef03e2 0x1bc005489b865a 0x17fe2ff863c913b) (w 0x18f6022804709e5 0xcda44fc2bf0621 0x228629f8541052e 0x228e020804309e5)))) (q (q (q (w 0x191a452c50909d9 0x172a2fdc6cb0bf6 0x171a323c5630432 0x10d441d46cb8a12) (w 0x1632453c4051077 0x158c2e548a98706 0x22b636686ba9157 0x22be2e681d30b8d)) (q (w 0x17342e381d30b19 0x22ce0d882129163 0x6da35bc6f30d6d 0xdf41b248b5838e) (w 0x22e629c851e916f 0x84245dc48509c1 0x131429e48bd8bfe 0x23061c385cc917f))) (q (q (w 0x193c339c6eb0ce5 0x198637586609187 0x2082462c5650ea1 0xcbc23c4821885a) (w 0x232615f840e918f 0x1702465c5830b95 0x74c09248cd89ee 0x9ea467c5c70b9a)) (q (w 0x23461d683a70522 0x1aaa469c359081d 0x9c418846ab8dd2 0x235613382528dd3) (w 0x94a46bc42f04a5 0x1fac1d388d98702 0x99c18448db85c6 0x237e09181a691bb))))) (q (q (q (q (w 0x13523fbc7f70755 0x135629e85410296 0x94a470c38304a5 0x23961e588e387a2) (w 0xeb2473c1770461 0xa3c12948e984e6 0x23ae23c83ab05ba 0x94a476c3e304a5)) (q (w 0xdec12948ef8522 0x16c40e8858e91e3 0x10b446b48f38b52 0x23de18183a491eb) (w 0x134a47cc1c50401 0x23ee2d485ad029e 0x172c47ec17f0a3d 0x362480c5c711ff))) (q (q (w 0xcbc18449038656 0xc448864e920b 0x6bc449464f8496 0xccc12948918356) (w 0x1204171847c8667 0x207e40f811c920f 0x242623f829508f9 0x171a485c2190b99)) (q (w 0x211c237490d8706 0x243e1ac83a6908f 0x156a3edc3d90fb5 0xd542048911870e) (w 0x245615f83089227 0x245e2d4814f0b59 0x24661d68291074d 0x246e20782df0811)))) (q (q (q (w 0x2476232808d01ed 0x182a48fc4a70921 0xf4c3c349218de6 0x248e2f385e10ede) (w 0x1ed62e987b50b41 0x1bea3dbc7b708dd 0x174c1fc892590a6 0xa84153864e924f)) (q (w 0xa5c14784ac9253 0x24b640a82149257 0xb2a497c3d3074d 0x24c62048405008e) (w 0x24ce0f1883901f5 0x20be2f0882f0485 0x944127833908f1 0x24de1748520926b))) (q (q (w 0x83e270820f0aa5 0x150a49cc4f709b5 0x20f4239493b8986 0x15f4447493d8736) (w 0x1a264908688911f 0x248606783fd0f3e 0xc8c12587f90cdd 0xd1419f864e8647)) (q (w 0xf941ef82528cdf 0x23b61ee88ec8ff3 0xff2199c3310665 0x24da49fc2a50186) (w 0x24de2a1853d02f6 0x2506346869d0fa1 0xfe435d86cd0d15 0x1ebc239468b89c2))))))) (q (q (q (q (q (q (w 0x1b3606080f68d77 0x1ebe12983510591 0xff24a1c2710759 0xfc1864945882e) (w 0x5340154947808e 0x17d431f8664829b 0x13aa4a4c003055e 0x253615a894b8a1e)) (q (w 0x253e25a83210a59 0x25462b181a90abd 0x3da4a9c83903c5 0xc7429646bb8d76) (w 0x20de41b80f692ab 0xc6423949578132 0x174c380868092b3 0x174a4adc39b0e03))) (q (q (w 0x105c3db495d8df6 0x1bc437986fa92bf 0x195c12546f18ba6 0x1bce37785bc8caf) (w 0x16a237dc80d0b81 0x5d4279480d8a6a 0x1ecc23649618a46 0x1a7434046f78dee)) (q (w 0x1ece04c895a8d03 0x85c4adc5ff0e05 0xb0c00549638ba6 0x18d6326863492cb) (w 0x19362e981e30e06 0x259e1d28027074d 0xc224b4c1130f6d 0xcbc4b5c30d0046)))) (q (q (q (w 0x259c13d83a492db 0xc244b5827c92df 0x25ce1e988fa92e3 0x3da4bac3d308f1) (w 0x1f342e949778132 0x25e625984988f9b 0x132c25581450b61 0xb24002827892f7)) (q (w 0x194e329824a92fb 0x9e24bfc1fd0249 0x12a44c0c4ab0052 0x261613a84ae9307) (w 0x1f0e25487c3095d 0x171a4c3c4c30b51 0x9541d449898af2 0x263615a89709317))) (q (q (w 0x263e15c842f0809 0xff24c8c5630b7d 0xcc1584993819e 0x195632a824a8563) (w 0x156c2b081cb0b21 0x265e0b68504932b 0x15ca4ccc6990b39 0x4e4260499b8dbe)) (q (w 0x25ba09cc499093e 0x1bdc2e9499d87a6 0x267e26781248def 0x26861a2833f1251) (w 0x16b2461c8c30495 0x1a7434649a387c2 0x256e4ad85d28d1b 0xce24d2c09903c5))))) (q (q (q (q (w 0x2041c649a784a2 0x26a621a85c68103 0x13b427580490591 0x256e4ad82129357) (w 0x15fc4d6c43f0b8d 0x174c49283fa935f 0x26c641485c6924b 0x2a4d9c25f0f21)) (q (w 0x9c41d249b580e2 0x26e64da83a6936f 0x248a4ddc4c30a79 0x17743d549238bca) (w 0x1ea62f387a88f57 0x25123cfc4610f3d 0x116c3ef494588aa 0x24d622089348fbf))) (q (q (w 0x211a22bc4571279 0x11544af48478bce 0x1aee22d86ba927b 0xa3f2c5e10fc9) (w 0x17d400145f38be6 0x17b62f680028beb 0xa2f7c5ef0005 0x184c08e40038be2)) (q (w 0x184e30a811c8be3 0x47230ac6170239 0x186c08e46178c32 0x92e328824a823b) (w 0x174a146c65f0519 0x1bfc2e946198e06 0x181634e86048ba7 0x196230dc6eb0d41)))) (q (q (q (w 0x1bac30f46518dd6 0x189637586248c3f 0x184a2f6c6ed0bd9 0x1bb412546138dda) (w 0x196637186a28497 0x18522f7c6e30bdd 0x1b8c32946158dc6 0x197e36386a48ca7)) (q (w 0x185a001c6c70005 0x1a542f946178d8e 0x195634a86548be7 0x17d2315c63f0c55) (w 0xb9445c45f58c7e 0x1a562ed87e88c7f 0x248234ec46512ed 0x176449e46a188c2))) (q (q (w 0x1a9623287b28d47 0x1b1e1dd83b30ca9 0xd8a371c57d0249 0x1bae03c800b04ee) (w 0x167a376c1730249 0x87c12146ff8472 0x1ece17485408e07 0x14c23f4c6010c81)) (q (w 0xacc4b845318f9a 0x2486061869c9173 0x244249ec51509a9 0xdf42b0491186f6) (w 0x145c092495f8aba 0x26f602182cc92ef 0x14824dfc30f0612 0x148629e854302f6)))))) (q (q (q (q (q (w 0x17d247fc8ff1359 0x26b607d80970126 0x261a115c22b0bed 0x1bec12249c18af6) (w 0x270e03c83628df7 0x91a4e2c5f50d51 0x1e942d149c78fd2 0x14f40cd84b1048e)) (q (w 0x17d433b49c98a82 0x273619e855e9397 0x55c40f49cf8352 0x274e261893693a3) (w 0x1012298c4f70a61 0x10bc4ba835905ba 0x1846308891c93ab 0x3da48ec3dd1381))) (q (q (w 0x16fa4ebc7d10c1e 0x1fa412149d98dde 0x1413e830e8fd3 0x277616689db8086) (w 0x1e5c12149df92e2 0x278e2a585be93c3 0x13aa4f2c1750a45 0x95c49449e792c2)) (q (w 0x17d435a49e984c2 0x27b628489aa93d7 0x1b0e28186550d85 0x1ac630986b10979) (w 0xe5c26d88ad0cfd 0xd0c152825f090a 0x251c4b5800a8cff 0x18b40d049ef8806)))) (q (q (q (w 0x13f440f41a18c26 0x71c09244ff89fe 0x18b63e6852c8c27 0x98a3e6c1cd0249) (w 0x240232ec5f50cba 0x2fc20549f18b06 0x27d62c185c693e7 0x260a4f3c2bf13cd)) (q (w 0xcf41d349f78986 0x91c2fd853293f3 0x27ee0e985cc8bf7 0x13aa4fec4b10a79) (w 0x230c1a649ff85be 0x249e15289269403 0x94a37bc31d0ded 0x202501c4490896))) (q (q (w 0x2432040c57f06a6 0x2816458890d8702 0x16ea503c1130485 0x1cc1b345bb89ee) (w 0x12a2504c3ab074a 0x28361368a0b898a 0x2832507c26d0951 0xa3c29e4a11891a)) (q (w 0xa5c29f4a138526 0x12344ca4a158a82 0x286624684ea942f 0x15d62d181bf0ae9) (w 0x286e2bf83530ab5 0x12b22bac5750b39 0x16042ae4a1d84da 0xb5c16982f8943f))))) (q (q (q (q (w 0x288e039800a9443 0x194e32986910851 0x153c2a6806b0695 0x142c15c84ea80d7) (w 0xbfc15882f88d23 0x14cc16d89968563 0x136a4cbc4b30a5a 0x1ad2512c2db05a6)) (q (w 0x9b41d24a278bee 0x16ee2b285ba9453 0x4b2515c0d311a5 0xa4c2554a2d8c46) (w 0x17cc5164a2f895e 0x286416f89aa945b 0x9dc1d54a31891a 0x18ce31980f69467))) (q (q (w 0x28d614a82990fe9 0x2a51bc641048d 0xd9251cc09d0136 0x263c51dc40b00ee) (w 0x28f6128842f0572 0x1a5251fc33308fd 0x1e72520c19f03f2 0x97c1cb4a438442)) (q (w 0x291e2cc85be948b 0x13fc0fc819f0481 0x17042df85710ade 0xc5c27e852c9493) (w 0x28fc1e5847c89fb 0x93c1368a089497 0x9342628520949b 0x294604289f8949f)))) (q (q (q (w 0x2022529c33d0aa1 0xb2c2054a55946a 0x24c41b2800900ee 0x1ed432382428597) (w 0x295e0108a228c8f 0x10ee21d843704a5 0x13ac27982e913c9 0x189e313815a93cb)) (q (w 0x29660b286158c2a 0xac615886610d35 0x1f42330c1b30aa1 0x14542e345fd8bfa) (w 0x9b41eb83aa94b7 0x297e28584ea94bb 0x94a530c4cd04a5 0x12a2531c3d7079a))) (q (q (w 0x13245074a658992 0x12a41488982941f 0xfa41f0825294cf 0x29a61c388f287d3) (w 0x1e4a535c4c3130e 0x23ca3c9c38105c6 0x14f2536c24f099a 0x28ec2024a6f8a16)) (q (w 0x144443d85cc9477 0x29ce0ff812494e3 0x102253ac2210485 0x8841224a7781a2) (w 0x252e15c894a94f3 0x23ca53dc6210259 0x153253ec24f052e 0x12a253fc6fd040e)))))))) (q (q (q (q (q (q (q (w 0x25ec0924a818962 0x8bc2e64a838a1a 0x16c2543c511150b 0x1424267853f0292) (w 0x2a2e2c281249513 0x2a3616e82df12e9 0x492547c3330fe9 0x17c2548c22d045e)) (q (w 0xc4c2a14a93843a 0x29161a18a44952b 0x2912537c33314dd 0x245c09247018e02) (w 0x220644085be952f 0x293a54cc83b1311 0x5fc2e54a9b852a 0x71403a81b6953b))) (q (q (w 0x2a862d58a9f8abe 0x2a8e17482e10809 0x298a552c4391311 0x94a553c3591546) (w 0x2a9c5524aa985c6 0x146c0924aa594c6 0x25fe4bf85ac954f 0x2622555c5170b91)) (q (w 0x20ec556c2530a2a 0x270c2ae4aaf86aa 0x123450749c38ab6 0x27941288a3a9563) (w 0x142c1294ab393ce 0x2ade13884a8956b 0x2ae6184829112e1 0x28ea55dc3790f7d)))) (q (q (q (w 0xad41294abd8566 0x9cc3e283aa957f 0x93c2c188fa8f8b 0x154c0dd85769583) (w 0x160c1294ac38a9a 0xe1c1be87be958b 0x27c64f88252958f 0x94a55ec2511579)) (q (w 0x16ba4fac83b13ea 0x2b2e2b18ac983d2 0x102a559c2bf1565 0x641314acd8876) (w 0x22c2131c399072e 0x2822567c2530a1e 0xc32568c24f04ce 0xe0455d40418082))) (q (q (w 0x2b4e13483089577 0x27ba52fc2b514bd 0xafc3df840b00ee 0x2b562b285be93df) (w 0x196a34cc69908dd 0x93c227465b8496 0x6740cf85f695af 0x12ec094849a95b3)) (q (w 0x2b6e04c80fa8977 0x23624cdc6551335 0x27e41fd4add85be 0x2b862bd855a95bf) (w 0x130c41282e10a79 0xca444d4ae38652 0x237619688dc9137 0x94a4c6c24d1319))))) (q (q (q (q (w 0x2b962848a35121a 0xc3a573c1490a85 0x26f61388825137a 0xfae126825107d5) (w 0x29ea574c0990f3d 0x99c4df4a7b826a 0x1f1c1844aeb849a 0x23c23e3c7c5061e)) (q (w 0x17bc31348f185be 0x162576c1670c4f 0xc4202cc5ef0c06 0x564270460384ea) (w 0x29de1af8a7695df 0x9c41d58073136d 0x12a414c87c295e3 0x26664cc847295e7))) (q (q (w 0x22c257ac1d10249 0x16c257bc2510a2a 0x299257cc4cb03fe 0xb941294a6584d2) (w 0x171c17288fc95f7 0x14ac12348fd8b96 0x1e8c32084730b46 0x1f4437e8601100a)) (q (w 0x9ae135830e88e7 0x39c074817d009d 0x2bf61a183988a57 0x20ba57fc343072d) (w 0xd741d24b018aca 0x204c10a4b0384ce 0xf4c2178a3a960b 0x99c1d24b0791da)))) (q (q (q (w 0x20a45674b0986b2 0xa4451a89be959f 0x16142d64b0b849a 0x1a8604586a0961b) (w 0x2c3e2e387930b51 0x120423f83e31051 0x2c4e2c085c89623 0x14f258ac5ff0429)) (q (w 0x1b7a58bc25305d2 0x10c446346df8be6 0x171c2d2853c9633 0xe0c2c74b1b8a2a) (w 0x2c7e06283fa963b 0x167a590c48d0f85 0x945114b239086 0x2c9e1ea83aa964b))) (q (q (w 0x1f2a594c48d09e5 0x9cc595c3ab06f2 0x32c2fa48e991d2 0x8a41214b2d818e) (w 0x6fc2df4b2f83ee 0xeaa598c2290486 0x11041294b3391aa 0x2cde23c8b35888a)) (q (w 0x156a59cc4491195 0x123459dc38306f2 0x124c5508408967b 0xc42550c4c30952) (w 0xde41b14b3f80b6 0x2d0e0e385ca9683 0x247a5a2c12f0249 0xe0446b491f8a8e)))))) (q (q (q (q (q (w 0x102c03b840491af 0x21960468864968f 0x2d261ee8a6f11d9 0x21561ff8855072d) (w 0x17325a5c5e70fa1 0x4ca5a6c17702f6 0x12344b04b4f828e 0xa6412949619432)) (q (w 0x123459e8a6716a3 0x2d560bb854096a7 0x7bc42183db0e49 0x2d6641d840896af) (w 0x1325adc127095d 0x29a42d4404d82f2 0x2d76196830894d3 0x7922d7c5630b5d))) (q (q (w 0x158c0f4854d110a 0x6625afc5a90b62 0x8c408f81770266 0x227644e83a696c3) (w 0x2d8e08f81a310e1 0xcda5b2c9390ee9 0xe042044b6785ba 0xdec5544b6984a6)) (q (w 0x6da554c40f0816 0x15842ad8b6b8396 0x1b4e369830e96db 0xc3a5b7c1750249) (w 0x13ec2de47f78fee 0x2dce1ac856096e3 0xd642ad81cb0ac1 0x2dd40db856096eb)))) (q (q (q (w 0x246c5b44b7586b2 0x2cae59583ac96d3 0x1c8a4e2c9c50915 0xa642564b778226) (w 0xe9c48c8b6896f3 0x2dee13884ae96d3 0xc44186828f1551 0x2df613682529553)) (q (w 0x172c2e482e9089d 0x2e06368855096ff 0x1dea5c1c1b103c1 0x2e160f481f50b62) (w 0x9c437487f71285 0xa6414983aa8fef 0x245c0e68200970f 0x9b41d54b898b5a))) (q (q (w 0x2e361bc82529717 0x8425c7c4c30955 0x240a111c1ab0446 0x2e4623e84810882) (w 0x2ad25c9c2691051 0x12143b14ab590ee 0x2e5e149827c972b 0x14f25ccc4850a9d)) (q (w 0x1fb42d64b9b899a 0x1fb45a885aa973b 0x156c03c8b9d16a3 0x17225cfc5790aba) (w 0x2e7a5d0c50f116a 0x1e45d08b9d1676 0x2e7e2bc855d0ab6 0x15742ad807916a1))))) (q (q (q (q (w 0xb842794b519676 0x18443824ba189da 0x1c5441685e50e16 0x102c23f80bf01fe) (w 0x12bc13b86eb07da 0x1e4005896b0262 0x2064352870a8c23 0x1fb41d786110166)) (q (w 0x9dc01382550392 0x1bac20580d5003e 0x6dc0058131095e 0x142c269815f00f2) (w 0x93417482e505c2 0x1e45d081b70242 0x150425784d2803f 0x270c1cf81870322))) (q (q (w 0x7c27582b905ba 0x6dc3f681210b56 0x2e7c5a8824d1742 0x2cec2ae855b00f2) (w 0x72604c8398803f 0x1cea308c0c10e61 0x143427646eb8182 0x20b604c89329033)) (q (w 0x156c03c801f1739 0x178c4aa401f8aba 0x88445e86189267 0x1a6634c85a092ab) (w 0x12ba5a8ca2f04f1 0x12342554b9d891a 0x2e961bd83629747 0x171a460c8c10b19)))) (q (q (q (w 0x145c5b14a9d953a 0x57428884ec96c7 0x162e460858a974f 0x230620b84190e7d) (w 0x2ea63b383c70e45 0x14fa5d5c3330a85 0x1aa42444bad8a12 0xa9417c4baf8bee)) (q (w 0x23461ae88d09763 0x230439984250ed1 0x23062bc85c8884b 0x20e05d80830165) (w 0x273205dc2e90a3d 0x93c228451f8ac6 0x109420f4451849a 0x172405d85ca883f))) (q (q (w 0x10961d7847c8177 0x27361d38967013d 0x2ece0d281a30249 0xb8c414883b089d) (w 0x20625dac3871406 0x34c205481982ba 0x94419b4bb7858a 0x2eee18e84709773)) (q (w 0x2ef659d891108f1 0x293a5dfc4b30a5d 0x17c2527c24f0666 0x27ec36546518ca2) (w 0x2ed42e649fb8a12 0x130c29f4bb58b92 0x2f0e02380d49783 0x11e24b4c5e712d1))))))) (q (q (q (q (q (q (w 0x14242e44bc58666 0x2f262c285c6978f 0x9ea5e5c2a507f9 0x9ee1b38a09000e) (w 0x18b62eb84f70c59 0x7a5e6c22d0b95 0xa443d34bcf891a 0x132c2554bd18532)) (q (w 0x9e4003836297a7 0x142c262825284f3 0x2f5e264825297ab 0x2a5ecc2bf0619) (w 0x48c11b4bdb968e 0x8bc2e84235846a 0x7bc4e342379406 0x174a5eec1130bce))) (q (q (w 0x1c923ddc4850f76 0x1dca5efc3b7077a 0xee65ef872d0772 0x25ba4d3c24f134d) (w 0x2c7a5efc3a50526 0x20225f0c33d0d1a 0x2daa5f1c24d0ff2 0xd4c1d3855b00e2)) (q (w 0x2ad25b5c95f1676 0x16c437c85ab0706 0x2f9626786f8956b 0x1732315c62b0cc9) (w 0x7401546658a1e 0x13a05ec0bd016e 0x2f9e07480ef0076 0x23822c4c58904a5)))) (q (q (q (w 0x1e4c5da85cb05ca 0xf4446b48e1852a 0x18fe0bd863e91af 0x29e24d4c57f1351) (w 0x11844c94a798bb6 0x2fa61968b9a9327 0x233256ac5d515a9 0x11940e448cd8bae)) (q (w 0x2bf622e8afc8393 0x20249fc45f127d 0x11843ee4081879e 0x291622f8a448fbb) (w 0x2cba585c2951615 0x119456d4b2f8baa 0x2d2e22d8b4a95b7 0x281a5ddc5e31775))) (q (q (w 0x117c3804a078bce 0x2f9608f8be48e03 0x22e23dec5dd0f79 0x178c37b48b9849a) (w 0x22062ed88808def 0x2cc242ac45d10a9 0x11944324b318bb6 0x26662ef899890cb)) (q (w 0x2c1a4d6c4651359 0x17844e44b0787ba 0x28400380a29393 0x28e2f1894e8143) (w 0x13f2040c4490101 0x117457f44fd8bae 0x253e1eb8ad088bb 0x16ea57fc4591775))))) (q (q (q (q (w 0x116437b45bb8bba 0x249e22f89268def 0x2552521c5db1485 0x118c33f49558bb6) (w 0x265e2ee89968cff 0x2eee002800701a9 0x26025f5c4110811 0x126a4c0c7a7091a)) (q (w 0xafc5544bed890a 0xa42528b4e97df 0x1240ba8160894b 0x1aa42454b4f89ce) (w 0x1d4412f877c8d53 0x2fce02485ea97e3 0x2fd62558a2f09ad 0x17ca5fbc15d0305))) (q (q (w 0x289c25f4bf98066 0x74e0e985aa897f 0x289e2768ba10a45 0x12ba5fdc2310b95) (w 0xbb42904b5196a2 0x1bc04f4bfd8a7a 0x145c2c58aaa97ff 0x163e1be858e8b17)) (q (w 0x156a301c05d0c05 0xd644b34c0186b2 0x26464c885ac9807 0x2362602cad90cad) (w 0x23661d383ad0522 0x301e14b82950b61 0x3026513817b09d9 0x2b525f5c33d17d5)))) (q (q (q (w 0x16fa2eac5d50de2 0x1a3437783fb0a3e 0x276228fc7d10c02 0x2c742d846f18c02) (w 0x302e0d881e293b3 0x30363e886690601 0x234e022804911a5 0xc22578caf10015)) (q (w 0x1502607c3a50802 0x1cca608c515176a 0x3e43ee8c138182 0x305e2bc85aa982b) (w 0x30663a282a50ebd 0x11f2609c0cf1825 0x22c3904c1b9052 0x177c2fe47218132))) (q (q (w 0x307e084870e983b 0x193a5b4c35916d1 0xa04034836f05ae 0xa4c14c882a9843) (w 0xa3c14a882a9847 0x309e2eb85d2984b 0x90a614c09903c9 0x148a615c1ef020e)) (q (w 0x6fc08e42ed85da 0x7f404f4c2d826e 0x2182617c009000a 0x1e1a40bc8170b0a) (w 0x1fe2618c5e50bc2 0x7c44e34c33888a 0x29ce0fe8a72938f 0xff261ac25f05fd)))))) (q (q (q (q (q (w 0x108432a4c37960a 0x8a6114822a8cab 0x195a115cad90dc1 0x15ca61cc4230842) (w 0x13ca115c1bf0456 0xf0c4ac4c3b858a 0x1956211865492b3 0x2ebe2b28571175d)) (q (w 0x12fa4c2c1311309 0x58c09244bf8282 0x30fe00b812c987b 0x165e29785970b79) (w 0x31062f8861f0259 0x1372282c2db0a09 0xf0c27f4c43915a 0xb045924c45877e))) (q (q (w 0x312615f896a988f 0x16aa625c0cb0bd1 0xf9c2d64c4d8986 0x2f4e0978bd2989f) (w 0x5d437c4c51891a 0x2c5430c4c539782 0x116c08587e8962b 0x142c15c84f098ab)) (q (w 0x15844af836298af 0x316e48e833298b3 0x1fe262ec0950bd1 0xa740154c5f864e) (w 0x31862638bac853b 0x20ea18fc31f1809 0x240c23c4c63942a 0x319e018805898cb)))) (q (q (q (w 0x17c22bbc3710aed 0x158c5294c698c3e 0x31ae2668baa94a7 0x31b651f83dd08f9) (w 0x172a637c5630d95 0x18dc4594c718af2 0x170c2d44c738c82 0x127c14284c098eb)) (q (w 0xba412942858936 0x224a260c54110ee 0x312a63bc091012a 0x31e62f88c4b818e) (w 0x120262ec09118b9 0x11144764c7b91da 0x94a222c47f0902 0x160c44d4c7d8a2a))) (q (q (w 0x153c2bb855298ff 0x186c37084870aef 0x2e7a640c5f10bee 0x15a42a74c83891a) (w 0x3216353811d090e 0x172a643c079036d 0x14242a04c898afe 0x13061c084c09917)) (q (w 0x2cb2646c50f11d9 0x12345a84c8f80ae 0x228c0228aa896a3 0x1a141e448a389e6) (w 0x5ec278424b8496 0x1464530417182e2 0x1aca1e4c5410a86 0x7342e445198caa))))) (q (q (q (q (w 0x12142a9468583a2 0x150450a8bb48d67 0x31c414c8a0294c3 0x141a648c845182e) (w 0x1ad414242d585aa 0x32563fc84789927 0x178425986ff177d 0x2ad655a853e8dff)) (q (w 0x325e3c784170ecd 0x1a7264cc4170e19 0x16fa4a9c09912a6 0x144c2784c9b882e) (w 0x32760f585f08a27 0x155e2ab8559003d 0x134612984d10b61 0x15660bf81771781))) (q (q (w 0x95c1da831908ad 0x30e061870684af 0x1c6222bc9210e0d 0xc7438a4921876e) (w 0x132c2564c9f8e12 0xe0414c83ec9943 0x1bc21f6c5ad0b56 0x7f42d646f1882e)) (q (w 0x15e44e14ca38b0a 0x1a341c983fa994b 0x2a5e2bc8a96994f 0x1c62654c5e70e1d) (w 0x329c4eb4cab83e2 0x90a653c7b70fa2 0x12c454a4cad9956 0x32be16284f0952b)))) (q (q (q (w 0x1afa64ccc990e35 0xefc34d46bf8bd2 0x32ce2f387549963 0x275a653c0cf194d) (w 0x6a44ad4cb5819e 0x32e610f8706996f 0x32ee3a180c50e61 0x1d4a65ec4c30b61)) (q (w 0x124c25547538132 0x214c16883fc997f 0xb4620a895d0bfa 0x16c2660c5830b59) (w 0x150a661c253099a 0xa244cd4cc5898e 0x33260d8895a998f 0x332e0fe857d0b59))) (q (q (w 0x33361c083890169 0x1d3a667c1f10e79 0x4443984cd183e2 0x6c41a1855299a7) (w 0x8cc0be80e699ab 0x157403c87ec82fb 0x2d9c4dd40798ab6 0x954540893296cf)) (q (w 0x25fe57c897e9503 0x1032268cac109a1 0x14544dd440d867a 0x33415583fe99af) (w 0x336e0a5888c99b3 0x1b3266ec0990e15 0x44c3954105820a 0x337e08487048227))))))))) (q (q (q (q (q (q (q (q (w 0x1e3a670c25f0eed 0x1ee2671c72f078e 0x1f743b44ce5863a 0x33a6067876899cf) (w 0x1c32675caf30755 0x33be07b8ced819e 0x33aa1f8c25107e1 0x311c4124ceb84e2)) (q (w 0x1f0c3e089b7149a 0x2fd41388ab715e6 0x2bce13883aa8f87 0x12cc444c6011111) (w 0x33c613887ca988f 0x20942a082e1137d 0x1e7c3994cf384e2 0x279451d4cf58d9a))) (q (q (w 0xbb267bc2510572 0x118c61a41818302 0x118e22f8bb085db 0x3362082c45b0209) (w 0x11644ac4bb188c2 0x25662ee8bbe88b3 0x162a47fc43f11fd 0x1194416458b8246)) (q (w 0x2efe1278c6a905b 0x18ca4abc46512ad 0x179c62a445b88b6 0x1bc62ec86f08c67) (w 0x2922606c45f1819 0x12342ad4a498bca 0x11662ef8458986b 0x2f2a62ac5d91935)))) (q (q (q (w 0x15fc47f445f88be 0x29f614a8a7c91ff 0x14c24e3c5e1138d 0x115437845318bae) (w 0x1bc63488cf688ab 0x1db25dcc24f1771 0x10b41994bcb89ee 0x11fc3e48a3a98d7)) (q (w 0x1c1408087069937 0x11f41ef8a3e8203 0x33de0bf8a2699b3 0x33e639b80c50ec1) (w 0x1c3a67dc43108fd 0xedc3ae4cfd876e 0x6241864cff8eea 0x273c58f4d0189e2))) (q (q (w 0x340e31b86870426 0xd644c788e512dd 0x33ac0a387c29a0b 0x10123e1cab716f6) (w 0x3041094ceb86b2 0x94a113c2271a0f 0xebc4fc4a299452 0x3426242871293f3)) (q (w 0x1e1c3ac83b70edd 0x343620c87669a17 0x2d1a687c2bf168d 0x1c12688c2bf13ca) (w 0x57c61d4d1383f6 0x34561a9855e9877 0x2ca68bc43d0811 0x1cf214dc0b70536))))) (q (q (q (q (w 0x27e41fd4d19887a 0x2143e8868d0f6e 0x12402049f993ae 0x1261a186b28083) (w 0x2bac359c93d04a5 0xca4359493d9136 0x19043234aeb84a2 0x171463146478c02)) (q (w 0x72e0e58b428b8b 0x2a5a1c89b0611 0x46c5f34c638c7a 0x346e0e6823097cf) (w 0x347603a80770ac1 0x1c2a68fc4110809 0x2a745fd446588ca 0x348615988ec97f7))) (q (q (w 0x1c22691c8e5110d 0x1184386446788ce 0x93428789b088c3 0x34562bf8d149a4b) (w 0x1012693c82908f1 0xaec20248f791ee 0x2b461e88ad09a53 0x2f6c16089470815)) (q (w 0x2f6e6948930928f 0x34a649882c50809 0xf4c47282e51409 0x34b61a889029a57) (w 0x2392697c353136d 0xc22698c8870566 0x119c6988405073e 0x227644e84089a63)))) (q (q (q (w 0x11944438d3108f1 0xc9c69188f69a63 0x34b423388871a62 0x119423388871a62) (w 0x62c25648f788c2 0x303a691c4c50a86 0x238c233825304ce 0x221c47b842f085a)) (q (w 0x119c4108886885f 0x10be232842f11ee 0x119641282df1379 0x1182233c2671051) (w 0x2114228442f885e 0x263a228c115015e 0xf2c56788e506b2 0x221e47a847888c3))) (q (q (w 0x1572415cb7d1055 0x238e2d6891711f2 0x267247bc4c314cd 0x23e61e989c106a6) (w 0xdec1c389b712e5 0xb34188498f87a6 0x2df614783a4933b 0x303e19387f908f9)) (q (w 0x13aa483c9070671 0x117c3b44d3185ca 0xb1a699c7830ea2 0x40c38342c785be) (w 0x10bc65a870c9a6b 0x10bc06783fa9a6f 0x34ee3cf86891a73 0x27e269ec085067a)))))) (q (q (q (q (q (w 0x30643504d3f819e 0x1c92350c76d0e4a 0x1d1260fccdf183e 0x42c3b64cdf8216) (w 0x350e08187329a83 0x147a6a2c42f0f6d 0x884067842f196e 0x1c6c38684110bb6)) (q (w 0x32de0c385408a3f 0x10bc615808b0f31 0x934127844c8f33 0x351e2be8986889b) (w 0x1edc319883f148d 0x1d7a523c42f12ba 0x7a44c84d498216 0x1ece17187b29323))) (q (q (w 0x352e17182e909a9 0x1ece16f81710f65 0x266a6a6c20b0c99 0x1fb24cdc3750632) (w 0x12842ad4d4f80e2 0x250469c4d518b52 0x35566a883a49aa7 0x1e625e5cbcb0edd)) (q (w 0xc743b24799820e 0xa9449c4d578e86 0x249c58f87389273 0x10bc4ae8853085e) (w 0xcf4384870d124f 0x356e1368d229ab3 0x2574042885315bd 0x10bc3a18cbb1a6e)))) (q (q (q (w 0xe9c0428cf495bf 0x1f443078927067a 0x2b7c3868927885e 0xa3c6ac83a495bf) (w 0x104456f80ff0902 0x2b7e28f84471052 0x1d9a65dc5e10e9d 0x34f45ef4d378bc2)) (q (w 0x9bc3ed4d3d970e 0x12c1ae800b04df 0x170c0c3818f0ab6 0x14f45d58051022e) (w 0x35c2478d3d16c6 0xccc4048d5b01fe 0x20a456f8d371862 0x1044221843f088e))) (q (q (w 0x1802025c2c70a3e 0x2ea43db4051885e 0x1c7a06bc42f0ebe 0x24fc39a42c792d2) (w 0x35e5bb80d68c03 0x21843a28cdf13f1 0x1db23edc42f019e 0x257408588530c02)) (q (w 0x1f6c430842f124e 0x1f6e025870d0822 0x249e08581030e69 0x24fe3b68c191325) (w 0x15824b4cd5b1405 0x27e61d38b6d00e2 0x25a42478d39067a 0x214c49f85fd0626))))) (q (q (q (q (w 0x12c430841112ba 0x1f84217851f0fb6 0x27e24b4c70d0096 0x34e419e8a29091e) (w 0x1044217895d10a6 0x218428f84490896 0x30723edc7db0096 0x1d7c3b2810b063a)) (q (w 0x25a43ed87430ece 0x12e21784110096 0x1cc450080670d99 0xbcc60a47db885e) (w 0xb44143836d0fb6 0x34e41fe847108de 0x214c3078805127e 0x10bc067895d0fa2))) (q (q (w 0x10bc4a0893e850f 0x24fe0428cb48fb7 0xe9a4b4c0851a75 0x214c1fd833d127e) (w 0x104421780cf12ba 0x20a42628d3c927f 0x2184618843f151e 0x12c28f8411127e)) (q (w 0x28062848a14927f 0x12341748a1b089d 0x7c41214a299462 0x87c30c8a8f8c96) (w 0x34dc2238733085e 0x147c49f87670ebe 0x2b5e1268ad6927f 0x1044386842f1a7d)))) (q (q (q (w 0x24fe49f846910c2 0x25bc6a5837b089d 0x295456b4adf9052 0x29562848a3115be) (w 0x20a414b828f0f4d 0x2c7a56fca290902 0x250621787351282 0x10444b7833d1052)) (q (w 0x1a3458f870696c7 0xa3c1d2833d0fa2 0x2b5c21780ff0902 0x147c2088adf16c6) (w 0x2b7e49f80ff0096 0x2b7c5b1c4470e1d 0x111c52a4adf8a3e 0x1c3252ac8611862))) (q (q (w 0x24fc07f8a5515be 0x1f82025c51f0096 0x12e49f804b08d2 0x1dbc49385e50485) (w 0x6a4425848f0986 0x1a3c32085ff0426 0x31410f845f1a06 0x1db43af87450e6a)) (q (w 0x238a347c42f0af2 0x2e1c2478b1108a2 0x16a441484c9052e 0x304c22d44518af2) (w 0x327c69d881b11c7 0x212c25083ab010a 0x355419e835d0fda 0x21140f4868f0986))))))) (q (q (q (q (q (q (w 0x114420885790b52 0x1fb2347c51f0096 0x25bc49fc55d06ba 0x15e4422868f091e) (w 0x147c025845115ae 0x147c0258451124e 0x123c49f8bde88a3 0x21142288a030992)) (q (w 0x147c02585790b52 0x17944f086cc88a3 0x34ec3998765043e 0x2e1c588808501fe) (w 0x104441484cd052e 0x21140f485790b52 0x21ec118468f885e 0x2b5c5bf88f1039a))) (q (q (w 0xcf442285790d1e 0x34ec3af468f86f6 0x192c6a68242927f 0xc7457f845b0d3e) (w 0x179c4b487430eca 0x10bc04281e9127e 0x1dbc2f28d5288b7 0x116c085842f0ebe)) (q (w 0x111c50184cd170e 0x320c5ef833d0d1e 0x16a4422841108a2 0x12e28f804b0af2) (w 0x20a2228c0cf0425 0x2184143445b87a2 0x7c44e44287924e 0x1acc51882870ece)))) (q (q (q (w 0xebc2a38411124e 0x113c1748ad70f26 0x12c22d838f0702 0x10443ed42878a3e) (w 0x147c143844710c2 0xebc60f87b68d1f 0x10bc208886107b2 0x147c34784470896)) (q (w 0x35a347c2870096 0x2b94347875f07b2 0xa1c223844b10c2 0x35e025851f0822) (w 0x214c3b686010e89 0x10bc208895d08b6 0x1cea143c51f0096 0x1edc66986f70222))) (q (q (w 0x10441438601885e 0x12c06b8c31075e 0x1ef44a8895a850f 0x1dac062821f067a) (w 0x1dcc39a876f1282 0x28a4300842f1862 0x30c41d78411050e 0x12c28f845b01ae)) (q (w 0x11bc547869e850f 0x1d7c3998111043e 0x104422d82870ece 0x30c402583af0a3e) (w 0x2d8c088c42f01ae 0x1bdc16342878a3e 0xebc3db83d90226 0x30c40258411085e))))) (q (q (q (q (w 0x147c088844b01ae 0x249c35040d7850e 0x1302088c3db07a6 0x212c0e3823102ee) (w 0x15e45bf89bb091e 0x113c17482e30a3e 0x12c06b83d30702 0x334c18e8112850f)) (q (w 0x10bc2f3846f08da 0x11444e783fa8227 0x1a1c34f85ff019e 0xb1e089842f0d2e) (w 0x4441ed83af050e 0x15e41c08b7f0432 0x147c02580d707a6 0x31468141118822))) (q (q (w 0x113c17184c0850f 0x1ccc08788470336 0x8643af8411075e 0x147c2bc838116fe) (w 0x35c1ed872307a6 0x281a1fdc42f0096 0x130634f864b03de 0xebc208881b08de)) (q (w 0x15e41c08b7f0432 0x1c8c399810f0a3e 0xf4c088875f07b6 0x280c217804b01ae) (w 0x12c06b83d70a3e 0x157c5f0863a821f 0x4940aa81c7042a 0x1fd426784f110f6)))) (q (q (q (w 0x10bc06282190af2 0x96425a828c8223 0x2b6405386570636 0x1dbc49182450486) (w 0x37c03d807d0222 0x43468186410c0e 0x1c9439a876b018a 0x15e41e983af0e8a)) (q (w 0x1ee217821907b6 0x1f6645818709e1 0xb1a053c42f050d 0x15e41d7807b00fa) (w 0x44a03dc21907b6 0x8641d783fb0982 0x1ec3af83db0e46 0xb3c17182e905be))) (q (q (w 0x15e41c08b7f089e 0x104428f810f1452 0x280c02580d707a6 0x147c02580d707ae) (w 0x1ee217879c8097 0x1c6a03ec42f0fd1 0x176c3b440d78bb6 0x43619e898a81bf)) (q (w 0x12ba087c12f1941 0x1dd2088c2770262 0x22c38241139796 0xdec1c0896e850f) (w 0xb1e21786fc851b 0x17d21fdc5e10e31 0x196436044af8122 0x147e08587728983)))))) (q (q (q (q (q (w 0x662300c42f1249 0x66c0298607824e 0x18d412380fb03ca 0x1966217864b0f9e) (w 0x3da343c42f0d31 0x10bc07d40f7885e 0xe5e217839681f7 0x3e2237c42f08dd)) (q (w 0x10bc07e40f9885e 0xff621783fc81fb 0x11c21fcc42f07f1 0x10bc2364471885e) (w 0xe6e217839a88db 0xe621cec42f0739 0x10bc1ff4399885e 0x1a3e21787e487ff))) (q (q (w 0xbfa17ec42f05f9 0x10bc17d42ff885e 0xbe621782f885f7 0x21d2180c42f0601) (w 0x10bc4234699885e 0x1b0621786cc8d43 0x1ed2326c42f0c99 0x10bc30c46cd885e)) (q (w 0x1bde217895c8c33 0x174a37ec42f0fa1 0x10bc4b145d3885e 0x1ed621789d68f3b) (w 0xac23dbc42f1441 0x10bc34542b1885e 0x98e21782628d17 0x1ee23dec42f1485)))) (q (q (q (w 0x10bc4aa47b9885e 0x1f6e2178b1e8fa3 0x1eea316c42f0c59 0x10bc53f47bb885e) (w 0x1fa621789988fcb 0x17f2423c42f17b9 0x10bc2ea45fd885e 0x21d6217895a8bab)) (q (w 0x271a491c42f186d 0x10bc6134925885e 0x14c62178530927f 0xb424a0c42f194d) (w 0x10bc58a42d1885e 0x25562178cc892a3 0x33d24adc42f188d 0x10bc677495d885e))) (q (q (w 0x2226217888892c7 0x11ca4b4c42f19c9 0x10bc41b4473885e 0x262e2178cb4906f) (w 0x2762217c42f0c8d 0x2f0462684c30a2e 0x266634686fc8c8f 0xe6a4e3c08d106d)) (q (w 0x2ab406b49c98d02 0x176c3ae49cf87c6 0xcbc6908ab893af 0x176c3be49d987a6) (w 0x1b8e37189c2940f 0x2ab2510cd470249 0x16c2514c5791006 0x13340bd85a9111e))))) (q (q (q (q (w 0x1d42447cbbf1736 0x273c5e24a438bb6 0x273c1ee8478939f 0x1a0c3e7845694ab) (w 0x2c41c6833d073a 0x1e7a058c0ff022e 0xcf41ce86830f9e 0x45410081cf071a)) (q (w 0x26407f825f0162 0x11f42bd85ad122e 0x290c48e8a0707ba 0x2954406898913ae) (w 0x93c46388f90af6 0x2c638b89cf07ba 0x37c1aa8a9f0811 0x20344c485ad0162))) (q (q (w 0x273c1ee857b14aa 0x31449140b18e2e 0x115e41a839c81bf 0xccc41488ed111d) (w 0x1d5a406c43f0886 0x203406b4757905a 0x2732058c7170162 0x14d44d5482d8012)) (q (w 0x20b416648358662 0x9f6187830d04fa 0x261c65e81d10b1d 0xf041e286568b1f) (w 0xf160e882008783 0x335a416c25505fd 0x1054238488f8662 0x2e1c26948f9862a)))) (q (q (q (w 0x248e06080f889a7 0x2d524e6c0870be9 0x160c4c349cf8a2e 0x213e427847093af) (w 0x281e4dd817b1275 0x3da521c50d1781 0x18e04380a900c6 0xedc37e880508d9)) (q (w 0x1f3c30c40878bbe 0x292252ac0fd08db 0x1864028864b0dde 0x1bda524c5db0442) (w 0x1a4c2134a7f907e 0x26ec1948ae4884f 0xa4448a4a8f8a12 0x1b4c1884a9f852a))) (q (q (w 0x2ab61a186008da7 0x254a55cc0c112a5 0xc4c17c4adf8362 0x22bc4e78124962b) (w 0x2d560e685ca963f 0xffa5b1c5850b5a 0x2d244c346898d12 0x1afc2834b778986)) (q (w 0x2f640c484f28a0f 0x1f3c07c4189857e 0x25944df466b8cd6 0x2b4458188dd04ce) (w 0x1f1421884431052 0x35c430832f118e 0x203456888288d7f 0x492568c8c70862)))))))) (q (q (q (q (q (q (q (w 0x205e28b85a9102e 0x2ea606b8be9099a 0x35c568cad11951 0x1cc3e34bcb8d7e) (w 0x1dba3e3c3a50756 0x1f1a5eec5e70bca 0x11e42338bdd1206 0x35c5e58bdd1206)) (q (w 0x2bc5c485ca88cf 0x263c4118af30b5a 0x30c45ee8ac10b06 0x1afa3e3c24f01ae) (w 0x35c23387c715a2 0x119c1e98ca888cf 0x14540c785408d7f 0x1acc1298cf10f8f))) (q (q (w 0x30c419783cb07a2 0x35c23386bf10c2 0x1ace2f0878a88cf 0x1bb235fc5830b51) (w 0x1bb62d681cd122e 0xc9c129843f13e1 0x1e2e06b8bdd0656 0x87c0628b050fb5)) (q (w 0x179c3b887350686 0x55428b81731182 0x2fca3edc41101ae 0x263e0b0800500b6) (w 0x32cc1968a030fb6 0x226c4eb881b08ce 0xfec3c580d7065e 0x2b462f3876a8fb7)))) (q (q (q (w 0x263c28b81730ba1 0x226c2c189d70fb6 0xfec23380d70f16 0x133416689708f17) (w 0x15042a180410a2a 0x17943c247db9276 0x2e260ff8116960b 0x1d925e5c5a907f5)) (q (w 0x2f862f287590686 0x4e41ce801713d5 0xaac3568681093e 0x153434586d50dae) (w 0x1d943bf8777090a 0x158c5f085e50eb2 0x18442e8b051796 0x25c45cb800b04fe))) (q (q (w 0x26fc166825512d6 0x10440aa85930082 0x1f6c5ee84790886 0x119c1fd81870f16) (w 0x1f342d6404181ae 0x15365c989be893f 0x2f7423c84430082 0x35c0c3878b0fb6)) (q (w 0xc3a020c3fb08ce 0x2e24092468b832a 0x16a42d8858502ba 0xfec414868b0526) (w 0x35c23c84470902 0x127a345cbdd0082 0x1fbc2e5849f922e 0xc9c1298583087e))))) (q (q (q (q (w 0xfec5ee868b0656 0x127c2e4468b81ae 0x127e06b85090fde 0x226c12989bb1319) (w 0x2fa424f85830dab 0x1b5224fc0d70a12 0x127c1fd46d597d2 0x106020868b08ce)) (q (w 0x1dc224fc5e70ed9 0x32a2345c5e715be 0x133c573478b865e 0x145426689de8fb7) (w 0x322c2a0893b0a86 0x35c4e787cc8fdf 0x14dc2d385c892d7 0x33c34545a78fde))) (q (q (w 0x169c40b853c8d17 0x1f6c06b846712d6 0x31d240bc3fb0f16 0x20a44c6cbe9099a) (w 0x35c1fd8817118e 0x277e29b85b0902f 0xb7c06b8b1f0b99 0x133c4ed88a5059a)) (q (w 0x26ec29e89710922 0x205c42289df17d2 0x119c06b878b0fde 0x1c52020c04107f6) (w 0x106020878b8bca 0x245c2d68a9d0f99 0x35c2c184350b96 0x26364c6883a902f)))) (q (q (q (w 0x2ea44efc7db0b61 0x28ec1598253099a 0x2c6444d898d1452 0x31924f5c81701ae) (w 0x205c4f58bdd0862 0x179c3b8481781ae 0xfec40b80408ee3 0xf8c5ee404188ce)) (q (w 0x17843c048179862 0x1f2c0c7887693d7 0x104148824f102e 0x21843ed896a902f) (w 0xc140a2819890ef 0x21dc4c781250a72 0x145c23385ab039a 0xde455085cb121a))) (q (q (w 0xf741c180d71076 0x205c15982530082 0x1f8407c4305857e 0xc1429a830f00a6) (w 0xde45ac80bf121a 0x94c02083dd01ae 0x1dc2182c8170566 0x1adc26d84851676)) (q (w 0x123c56883050c16 0xa7c1ee8aa1093e 0xde41c1883b057e 0xacc129890d09ea) (w 0xc1606b8041102e 0x1fe424fc0e1022d 0x2184197860b88fe 0x20ec1c185cb060a)))))) (q (q (q (q (q (w 0xacc129837916b2 0xc1606b88170082 0xe0c2e5860b10c1 0x271c405460b81ae) (w 0xf741f48cb30fc2 0xc1412a83030c16 0x94c1bc8b59017e 0x1041d784671076)) (q (w 0xc1615980d7102e 0xc1461888ed17b9 0x31c2182c0410566 0x240c51d847f093e) (w 0xf9c21883dd0816 0x1042338c3117ba 0xd9224fc30501ae 0x229c5a38379155e))) (q (q (w 0x205c02084671076 0x182e24f830501ae 0xcbc218896d128d 0xc1424f860b10c2) (w 0x2194396430581ae 0x3fc02983af07be 0x1342a0449f8bc2 0xfbc28a82ef022a)) (q (w 0x1d6a026c82904a6 0x16c02685e1093e 0x241412a84670082 0x35c414847f061a) (w 0x136430832f102e 0xf744b8888f04a5 0x63465f42ef865e 0xe04626887718e2)))) (q (q (q (w 0x26ec28a82530706 0xc343f784c3151e 0x134177830512e2 0x35c2338041102e) (w 0x157c2ac8612893f 0x12b4249814518e2 0x182e62684c30952 0x1fb400481610331)) (q (w 0x156c2ac8539094e 0x35c63889890abe 0x7a45c14161989a 0x117409386830c6a) (w 0x58424987710956 0x31343058255060e 0x119c65983af0986 0x2b943c983051036))) (q (q (w 0xde41c180d70652 0x24320b0c0411136 0x129e02080d70a2e 0x233a00cc0190dbd) (w 0x35c2d584cf0a6a 0x32cc3f0868a8c17 0x206c253860b03d2 0x226c1c18793060a)) (q (w 0x10440b82ef093e 0x156c02680d708ce 0xe0c1bc8161091e 0x127c194889b15ca) (w 0x119c06b804d05de 0x1363c588170082 0x94c61883dd17b9 0x10406b82b515ca))))) (q (q (q (q (w 0x2772177c04d102e 0x30c419782ef15d6 0x205c23380d710c2 0x2c6a24fc04d060a) (w 0x23b406b881715ba 0x1c54026849f0082 0x1041ee80d90bca 0x6206cc49f102e)) (q (w 0x2bf422e8ac30112 0x661a1867d040e 0x1ae426d84f51219 0x156c3b884850032) (w 0xf841668725005a 0xca41b5838306f2 0xebc06b85b50f92 0x2f7424f85e1053e))) (q (q (w 0xc1440d84671966 0x123c020804d15a2 0x3642f382ef0eda 0x276c58d82cc8033) (w 0x2f7456e82ef0032 0x119c06b849f01b2 0x13418288170082 0x313443b85ca8033)) (q (w 0x2b7428a82530706 0x21845ee81611376 0x13440b804101ae 0x33c42a40898032) (w 0x6da06cc70b0686 0x1acc1bc855f0396 0x10c187825501b2 0xb340048c31065e)))) (q (q (q (w 0xbbc1828d3704a2 0x119c1d7804d053e 0xe0406b808907ba 0x233a0b0c0410706) (w 0x150429e84c70346 0xcbc3fc8add05c2 0x119c06b8c3107de 0x6402688170082)) (q (w 0x1d920b0c1610112 0x95406c42cd8bca 0x124c58285a50952 0xb8416689890b8e) (w 0x2b7417788ed111e 0xa7c00c808902c2 0xebc40b8305009a 0x6606b84670082))) (q (q (w 0x1060ac81570a0d 0x13665488ed13d5 0x32a400c88ed1975 0x1784476877a8113) (w 0xf741fd40d99952 0x11dc51f41619952 0x5860b08ca908ea 0x136c35e85ff08a1)) (q (w 0x34dc1528b3b0906 0x13404480191262 0x172c10c89af09ea 0xe0c2af81a90702) (w 0xf7406b825115ca 0x1cb2166c3791952 0xffa177c5e1011e 0xa9433d8853019e))))))) (q (q (q (q (q (q (w 0x1c5c1a1804d0112 0x34dc1e5885b059a 0x9441bc8ae51262 0xf7406b80190702) (w 0xbbc57e404d9952 0xf2c42d804d07be 0x34dc1668717075e 0xe041bc8ae51262)) (q (w 0x32a41ee80d70032 0x5a410a404d84a2 0xa64533408982de 0xb2a166c25311ca) (w 0x10441fc42ef8862 0x19ec27a8853140a 0xa94522867f0686 0x36442d82ef1a6e))) (q (q (w 0x32a41d780d711ca 0x3664f580191976 0xb32177c44315ed 0xbbc57280d90926) (w 0x1c5c026801901ae 0x32a447680199952 0x110c0b08b1a809b 0x32a400c80d7009a)) (q (w 0x151c05883fa8033 0x663c58ca90032 0x261c026cbdf0b51 0x3664048c1a8163) (w 0x24c20b0c0090591 0xd82166c5150a12 0x14d4693427b84f6 0x31d45e24305899a)))) (q (q (q (w 0x35c00c878b060a 0x32a418286bf1952 0xc1606b80190f16 0xc1435f83330a79) (w 0x35c00c878b1952 0x215c26689b086c3 0x1e2c654830506c2 0x661fd80d70032)) (q (w 0x150a06bc66b05f9 0x145c5424305899a 0x25ec544849286c3 0x1f721f0c4cf10ba) (w 0x4921f7c0cf0d12 0x1614384889b140e 0xfee4c389d707c2 0x2a2a228c051146d))) (q (q (w 0x16c42d485170fb6 0x133c4bb44678a7a 0x267c233447588ce 0x127e0d1854088ef) (w 0x1a6223ac47508ee 0x64080827d00a6 0xdec3f788d9010a 0x7342e5898d1406)) (q (w 0x94c29b85850b5a 0x328c28484cd0a2a 0x172a13ec46708ea 0x9f434244779076) (w 0x73423b85a70f8a 0x133423a85850b5a 0xd0c1ce427d88ce 0x9f61fd827c88cf))))) (q (q (q (q (w 0x192440284710e1d 0x8643f080190486 0xfee13e832f0626 0xfec0f48cc11135) (w 0x1c0c39a43fb84fa 0x145c5da44758032 0x232a253c125065a 0x141e196889b1406)) (q (w 0xfee13e83fb094d 0xfec44d8583122d 0x21bc3da43fb84fa 0x16140e685ac894f) (w 0x14de18988e28a6b 0x169e04288db0e41 0x7f42d38537094d 0x11dc2e585ad06f6))) (q (q (w 0x161444d85350a0e 0x1f84196801907f6 0x171a1fdc27d065e 0x245c20881250a2e) (w 0x31fc2e585ad039a 0x9f613e83fb0822 0x26721fdc5091769 0xb744d544a7800a)) (q (w 0x5cc2e6450789d6 0x14d628b88a50f66 0x11c229bc27d0e11 0xa3c25445a78822) (w 0x2341cc460b9306 0x21e43f1408d877a 0x56a1dec5d308a2 0xdc16982af0c56)))) (q (q (q (w 0x84c69c83ff02ce 0x1b5c2ff868d042e 0xde06785530db2 0x1bda157c6810739) (w 0xbdc1ce46139702 0x3362315c3ff01fa 0x11ba335cbe3166a 0x1fc073467b882e)) (q (w 0x74e0e681d280ff 0x16c233fc4a10b51 0x174a1e2c5a9078a 0x1443794683915a) (w 0x21122ebc4f70bae 0xc74373468587d2 0x1ace2b18b988d17 0x2ee09185850175))) (q (q (w 0x1ae62b184f50dfd 0x2eaa35ec12111bd 0x1afe414843f098a 0x19aa358c13f0d61) (w 0x764142466b822a 0x1b6633486fc8daf 0xffa0c6c18d061d 0x29fc2e046df854a)) (q (w 0x1bfe00c87d88de7 0xc400881571125 0x183c3da80f9042a 0x1d6e37b86390dfa) (w 0x1dc61d883b50cad 0xc5e18d83170cad 0x1bf218dc16b0d61 0x1ece12f878b9392)))))) (q (q (q (q (q (w 0x3c0b581c11125 0x91c03180a9027a 0x1bca007c0fb0156 0xf4423040638442) (w 0x10145e184088153 0x4f608187028157 0x1bda007c00f0485 0x1a0c27041c18032)) (q (w 0x11866a186fe87a3 0x1852341c0cf0ec9 0x145c43846158062 0x6c43ce46f3823e) (w 0x89e40a82268def 0x29d237fcae50a6d 0xd3a3eccc0b1062 0x1f6e1cd839d06da))) (q (q (w 0x15ca36ac50b0da9 0x88403185bd06ee 0x13b22b9c0510dde 0x3e23f1c5cd02e6) (w 0x7ac0f6821d18f2 0x114403d87cf012a 0x1fbe00c86190d32 0x3174109821b0be1)) (q (w 0x312c64e47f981ea 0x22443fc87b50c9a 0x1fe600c86190bfe 0x2026161815f09e5) (w 0x202e02a80570ff1 0x91c3f7821d03da 0x640288641048a 0x78410482428fdf)))) (q (q (q (w 0x205e00c81350276 0x229a40dc2bf1145 0x1bc30e48318572 0x20b641683aa8c3b) (w 0x1ea242ac08b1315 0xafc3ca4807900e 0x111c08a847e90af 0xf7c1f28ace90b7)) (q (w 0x160c47785b087bf 0x115c56d43e58b56 0x327c38748618132 0x1d1c024874090cb) (w 0x1d063a1874d0e92 0xe623a6c86d0ed5 0xb1c33e8d4517d6 0x119e12f846690db))) (q (q (w 0x1ce2437cb990ec5 0x1de41cc48719732 0xdf41b347798f66 0xf761ee8cc090ef) (w 0x2502236c46d0fb9 0x316c5034891882e 0xc4416e830e9147 0x89e11386c09197)) (q (w 0x33ec23f8b0b1051 0x2782411c32f1046 0x10e455e48db8032 0x9cc159831091bf) (w 0x160c23b48e380ba 0xedc2374477849e 0x93c1a88b5891df 0x251e2678542920b))))) (q (q (q (q (w 0x33ec1c18d2b1935 0x132441d496b88fa 0x25de1288a6e92db 0x23fa4c1c5790ab5) (w 0x10e457b48ff84a2 0x263e2ed8a74931b 0x1a2a2ecc5d90cf5 0x219c5ed467b8bc6)) (q (w 0x219e4338d288d17 0x1bc2137c24d04dd 0x177c34346f19296 0xa36127828c8d0f) (w 0xf7a3ecc5db0fb1 0x17942fd43df87ce 0x17ee28a85cc8bcb 0x291a239c5e708e5))) (q (q (w 0x178421745e78bce 0x91600c8244885f 0x191a2eec5dd12b5 0x176c03145e18246) (w 0x176e2f1896880c7 0x20d2054c3d30151 0x1a7438545e3865e 0x20d61ed8c028c8f)) (q (w 0x24861cc89210e1d 0x2302343c3b70d0d 0x20924adc5cb05d2 0x267656e89698f26) (w 0x280a4cfc68b0015 0xc324e3c04b0f2a 0xe924e4c79515f6 0x8945b849db8aaa)))) (q (q (q (w 0x277614f8b14844b 0xcc41bc8ae51261 0x258a198ccfb147e 0x353c2af49638c1e) (w 0x27ae2bd8d5093c3 0x141c2a08cdb0a79 0x3312514cba10a16 0x22c3914a37866e)) (q (w 0x29166748d32947f 0x1d0a074c17d01d1 0x33c36f417d819e 0x1d7c42a87248dbf) (w 0x29be01f80da948f 0x3ae07f80eb124d 0x1dbc3b9879b1645 0x7c43c3485f90be))) (q (q (w 0x29fe51489ec94eb 0x150c28a828f066d 0x176c3c345438a7e 0x31c40bf8988950b) (w 0x2a2e0f58ad89513 0x20a547c1f1131d 0x105c3a840838232 0x2af62c08bcc9543)) (q (w 0x29be01c8a6f01d9 0xe5a550caa10e85 0x88437d4ad184be 0x13ac5b784f28df7) (w 0xffc409821695cf 0x1e32409c3430362 0x85410b82210362 0x1e36670874a842b)))))))))) (q (q (q (q (q (q (q (w 0x2bae1c08793162d 0x2302515c2c51455 0x251a43dc51110f6 0x15f400f4947834a) (w 0x2bee15c8a6295ef 0xd644b382c51139 0xb4c158489d99d6 0x2b9e57b8ae68563)) (q (w 0x16040e58b8d0abd 0x2643604581824a 0x1b9c18c8c38960b 0xd452c4b1588de) (w 0x94a52cc2130422 0x1c2a2fdca030bf6 0x2c5e1d783b71806 0x221a3fdc2db0ff5))) (q (q (w 0x2bac535488793b2 0x642284b198986 0x110c21f8bd6963f 0x23064608716887f) (w 0x245a4ccc99908bd 0x87c3984b238af2 0x2dc604c87b496df 0x31825c0c1ef0e45)) (q (w 0x30c07b4b89834a 0x98613087da8187 0x1d943bf80490eed 0x23923c2c7590f0a) (w 0x10c57847db92ee 0x2bc63e28825061e 0x2d525c6c1070e09 0x2a143b94b5583a2)))) (q (q (q (w 0x1c4684a858e9e 0x29b62a38a6c91a3 0x5060a081370935 0x24ea24dc5110fc5) (w 0x1b523f1cbc105ca 0x226c18246d584a2 0x2c8c3e6430584a6 0x34723e6cc71108a)) (q (w 0xf3c1d34b93891a 0x2cec4dc43cf86a6 0x32224dcc35312be 0x1a445144ba98892) (w 0x1e603c85ac9453 0x2b925dac3b70f71 0x2a7c1294bc3931a 0x19a41804bcb9576))) (q (q (w 0x1f3654487cc8603 0x27fe28489ff13d9 0x1a1442288ed07d9 0x54414e43ed8af2) (w 0x1a163358704853b 0xb0c59f4bdb820e 0x2cf45e8825297bb 0x2f861fd87f4967b)) (q (w 0x2d2043c417010d 0x1d345b240b586f2 0x11425b2c76f0eda 0x15e44ad44518336) (w 0x2f8e3de877492b7 0x2fa64c787970f3d 0x2d244bc021112d 0x14a403140b586fe))))) (q (q (q (q (w 0x8425f5c7bd0bfa 0x166422a48499092 0x218222ac07d1a8a 0x1f22ccc25500a6) (w 0x149c2de486190d2 0x33dc2764bf38482 0x333c69a88609807 0x303e607847e90c3)) (q (w 0x94c14789db1419 0x21741298ab10a42 0x1f8c53189c1130e 0x14ec0c645218986) (w 0x6361388ab716f6 0x2b724e0c8cb04a5 0xc24578846517a2 0x34ba184c04b04e2))) (q (q (w 0x12c184889b0f26 0xe9c4f085ac8613 0x94c232c3530af6 0x142c680854093b7) (w 0x277a4f0c329056a 0x2df44b749df899e 0x15741ae88b49563 0x157663885791306)) (q (w 0xfe245ac2711381 0x19fc1d248119022 0x94c4f583a48cff 0x12844fc49c194c6) (w 0x1c41d649f9874a 0x2b762ad855f0942 0x27e656e85a513f1 0x21404c87f70e15)))) (q (q (q (w 0x26643a24add80a6 0x1b842b949998eda 0x1f4456c85490ae7 0x22b427b822309ba) (w 0x175c30c85ff127e 0x2b642b94af18442 0x1524663852e8ae7 0x88c26e87d115e2)) (q (w 0x17fc49f88ad10f2 0x8842eb83770c32 0x88e27b806305ae 0xb5c111828913a1) (w 0x1a54298852f03da 0x1864325893f10f2 0x18c11085d706ee 0x31143f4422389ee))) (q (q (w 0x2eba294c5270a52 0xd84092454982ae 0x1ed403383fe8fd3 0x21e637e868d0192) (w 0xa7c208884f05f9 0x1012427c40f0812 0x182414f86970b4e 0x213c05f80f901ae)) (q (w 0xb6616c87d28b4f 0x22c3da820b03c5 0x75a3e9c6190c6a 0x28041fd41d783fa) (w 0xd14049862a87f7 0xf064e683c08c57 0x8a42eb81bf00f9 0x130c629422995b2)))))) (q (q (q (q (q (w 0xfee1fd8c8a909f 0xafc139805d0621 0x24fe10c83fa915b 0x12b24e6c26916b9) (w 0x19320a5c14b0286 0x643da807d0416 0x8ce2ac823293a3 0xcf4205829f041d)) (q (w 0x175a107cd17087a 0xd4c5584af18aca 0x2ac64638479178a 0x2d761c3837b0abd) (w 0xc22231c6d908c5 0x1c40db46d98862 0x34541a981cb074e 0x217236cc6d9178a))) (q (q (w 0x23d25bec7cd087e 0x111c23e4baf984a 0x40607f810117a3 0x30562cf823f0a65) (w 0x26461108991131d 0x12a60dc37d1201 0x1a445a94baf975e 0x2e7438b4c1d891a)) (q (w 0x1a6a613c255173b 0x1c5a20ac413082a 0x298c4ed495b92b6 0x2e7e5cf871693b7) (w 0x22725b9cb730e2d 0x177c3734c31967a 0x1536218854c8bbf 0x30de38380c10f69)))) (q (q (q (w 0x110622083330889 0x116e06c845b1495 0x10c4411833101b1 0xa1635782848663) (w 0x1022411c24d1821 0xcbc1864a4b8862 0x15862b087169823 0x12b2518ca310e2d)) (q (w 0x1ffc38b4c458522 0x311e02589888fff 0x3112268ca6309a1 0x298c5864c458992) (w 0x23464688716961b 0x278a2a6c4430a99 0x14443a86010dde 0x281c51049e38032))) (q (q (w 0x7e427f85969443 0x2b6400c824103ee 0x413044ff8cae 0x7f42c38c4e8003) (w 0x12342f1898084c3 0x1bf43078ada8b0f 0x15943f245978032 0x84a32bc0190686)) (q (w 0x18aa629c0cf0442 0x27a417e462b8192 0x6c40f58a5893d3 0x213438b4c618276) (w 0x2bde2468af6909b 0x1c5a1acc3590e2d 0x15f438b41b5836a 0x156e2ad87168afb))))) (q (q (q (q (w 0x1c5a2afc55f0e2d 0x151c2c6448d891a 0x124e2a384928b1b 0x91a2aac5550e2d) (w 0x6412042478032 0xd9e2a383668483 0x11ba373c0190dcd 0x15e438b446f8032)) (q (w 0x15fe2bf87168af3 0x168a2d0c0190b41 0x642ce45a38032 0x167e00c859e8b3b) (w 0x1c5a1a9c3530e2d 0xd5c38b435586aa 0xd962a3836486af 0x1c5a1b4c54706d1))) (q (q (w 0xd7438b435f86be 0x14b600c852c86bb 0x14ba2e0c0190b81 0x642de452f8032) (w 0x11c600c84708b7b 0x1c5a2dfc0190b7d 0x64121457b8af6 0x14ce00c85328487)) (q (w 0x22da34cc0190d31 0x151c24848b78a8e 0x22a62a388a88923 0x3512479c54711e5) (w 0x244c38b4c758032 0x26564ca87169227 0x1c5a326c0190c99 0x6435d49899312)))) (q (q (q (w 0x26be4d787168d77 0x1c5a352c0190d49 0x275438b48ff91fe 0x285e50b871693ab) (w 0x2822458c5471161 0x247438b4a098a8e 0x286e50d8716923b 0x1c5a508ca110e2d)) (q (w 0x6402847a78f4e 0x1b3600c86cc80a3 0x1862040c0810e2d 0x6416346198032) (w 0x1bf600c86fc858f 0x15d22e9c0190ba5 0x643ce45758032 0x244648887168f3b))) (q (q (w 0x1c5a4afc95f0e2d 0x643da49a99352 0x29ae2a38a6a8f6b 0x293250cca190e2d) (w 0x151c1654a4d8a8e 0x2a9655287168597 0x29f251dc5471475 0x2abc38b4a7d8a8e)) (q (w 0x270e4e18716955f 0x1c0251ec5471479 0x151c56747018032 0x28162a38a04959f) (w 0x1c5a590cb210e2d 0x2c0c38b4b3b9676 0x2c2658487169607 0x253a583c547160d))))))) (q (q (q (q (q (w 0x151c559494f8a8e 0x29de53b87169567 0x1c5a5bacb750e2d 0x643dc401f803e) (w 0x25864b087168f73 0x1c5a534c54714d1 0x643dd4b5396a6 0x2f3e5e787168f77)) (q (w 0x1c5a3f2c0190fc9 0x212c38b4bbd977a 0x26064c087169097 0x17f2600cc010e2d) (w 0x151c2c545fd8032 0x2dae5b587168b17 0x1c5a50fca1f0e2d 0x2db438b4c17982e))) (q (q (w 0x234e469871696db 0x21d254cca990e2d 0x6461548758032 0x309661287169857) (w 0x30325b4cb690e2d 0x151c58e4c0d8032 0x308e6118716963b 0x1c5a03dc01900f5)) (q (w 0x211438b4c7198e2 0x31fe6488716908b 0x1c5a62ccc590e2d 0x2ca438b4c839906) (w 0x314662887169653 0xb424a0c0191281 0x644a842d18032 0x95e00c825692a3)))) (q (q (q (w 0x1f0a4aac01912a9 0x30d438b47c38a8e 0x32266828716986b 0x1bc2444c0191111) (w 0x644c546f18a8e 0x26362a3898c9317 0x1e62645cd1d0e2d 0x12c38b47998032)) (q (w 0x324667587168097 0x1962053c0a70e2d 0x20ac38b46598032 0x180600c86009057) (w 0x163a2abc5570e2d 0x151c2f0458f8a8e 0xbbe2a382ee8bc3 0x2ab247cc01911f1))) (q (q (w 0x151c13d4aad8032 0x326e652871684f7 0x1c5a371c6e30e2d 0x217438b49839306) (w 0x2036406871690bb 0x1bda09ec0190279 0x643ad46f78032 0x215600c88548eb7)) (q (w 0x32b2381c0190e05 0x640074c9f8032 0x2e8e5d18716801f 0x1eca1dec0190779) (w 0x641e847b38032 0x23be00c88ee87a3 0x1de2436c01910d9 0x29523bcc0190a8e))))) (q (q (q (q (w 0x643c54a558032 0x224600c88908f17 0x1c5a3a0c5470e81 0x151c46f48a39146) (w 0x25ae2a3896a91bf 0x1c5a1efc54707bd 0x643094835906a 0x21de2a388768c27)) (q (w 0x1c5a112c0190449 0x27ac38b49c7938e 0x2b86570871693d7 0x1c5a3c2c5470f09) (w 0x645b84a899512 0x21ee43d871696e3 0x1c5a54bca970e2d 0x2af438b489d913a))) (q (q (w 0x1f600c807c957b 0x85237dc0190df5 0x6423642158a8e 0x2c8e591871688db) (w 0x1c5a58ac0191629 0x28ac38b4b17962e 0x291e00c8a469457 0x1c5a2c0c5810e2d)) (q (w 0xc2438b4ae795ce 0x114600c84508613 0x1c5a2aec55d0e2d 0xfb438b4ba99752) (w 0x2c662a38b1887db 0x1c5a5c9cb930e2d 0x644cc4b3d967a 0x2fae00c8bea9333)))) (q (q (q (w 0x88a4e0c9c10e2d 0x6422a42238032 0x2fce00c8bf288ab 0x218262dcc5b0e2d) (w 0x1f3438b48618032 0x119623287168f9b 0x1c5a4dcc9b90e2d 0xf3c38b490f921e)) (q (w 0x14862908716879f 0x15ca03cc0790e2d 0x151c5e145738032 0x27e64fc87168a8f) (w 0x169a3e9c0190fa5 0x6443c45a78032 0x8a600c822890f3 0x1c5a5dac0191769))) (q (w 0x2ac438b4b5196a2 0x2d765ae87169563 0x1c5a231c01908c5 0x6460a46d98db2) (w 0x1787 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,220453289410566),(7,6491079259499060025380550817792010),(12,129),(15,1121530463406276722),(27,34760528465067011962683442),(32,307042983687595652805013159942),(36,111829881547431942942285874),(37,995415378846400626),(38,75264635318065312367788238),(40,413),(44,351290667546263558),(49,8389492828),(53,916177787583101432530488442964),(60,1121530462802215026),(61,4026925088),(62,4026990624),(63,66496823744058005826723980),(64,9335020892325443477618),(65,554652754829083148296859566216),(67,4612231007314721300560),(68,172630640795674),(70,1540297598853333017),(80,14362542231),(81,13577312604388663763017),(83,124830593399779373712113693),(84,9335110970919221928151),(85,990912328638890130),(88,75264635367604908268863694),(90,7859263322892843270280),(93,9335174029561348718773),(94,65289373785574160406356116),(97,1288115261442097174),(107,2951834876848168452110),(108,1139543211977146528),(111,3394610777814605316125),(116,76170444013849974603464852),(117,8265132240304329556001),(123,157232310468630),(124,157232310468622),(125,157232310435854),(126,157231907782670),(128,1139534415279620129),(130,157236672569366),(134,972895727079022663),(135,136904701427881),(136,127008761372807),(137,9298240005718076661856),(142,222104838832168),(156,891425031574052344718489616454),(158,21475295261),(160,1612345298024603689),(165,127006882013353),(166,109963579039878),(176,981897982156300435),(184,129206173704365),(190,119860592492571),(192,138554573168781),(196,8670987648569758572721),(198,8892371099301170503857),(208,504431748856512552),(218,99517816004722),(224,416),(228,188022394642514),(229,139102986346675),(233,136904768463029),(235,75264635128894884081246356),(258,16644513944),(259,3449203),(263,61484137663792735386492122205717807131),(266,1414268829177298970),(273,4612226512512260407344),(274,1711436585663029293),(275,562977443359727638),(276,123617277250579845555224608),(277,36272091640024608841080881),(281,9298280541963484111028),(282,16912982172),(283,9335151509361906786461),(288,175925887434800),(289,175925887434784),(290,175925887369248),(291,175925618933792),(293,36271058496239748084465688),(299,3579060206902842753046),(304,1121520016569049241),(305,846849518089030855946956030024),(309,936862535436583047),(311,118210990121095),(316,65894353330339971014918343),(317,569518312498392242719450267763),(318,9335174030109896728654),(322,960749673774033640112840310822),(323,1245207),(326,1035949424760234190),(333,55616786528941771532173446),(334,15637487750),(343,1932092074401251350),(344,55497418989722276008234279252146061382),(355,420),(357,579422437386274564424498511987),(358,76473450488742895968469198),(360,436899196801646618),(362,13429788193594314154028),(364,37480722275687667310362664),(374,12322888959833724805134),(375,9335169526510873321587),(380,1504246261309063238),(381,12322785372643846045710),(382,1504246261309063182),(383,1504246261309030414),(384,1932087675817869326),(386,9187564032779678744752),(388,8892371096552592826482),(395,1837530776011939919),(397,33853797224871844402069553),(399,34155733450810477590773809),(401,3542153209056389070920),(408,1139543211977171104),(409,132506252378321),(425,118211795902578),(426,120410819158130),(427,117112149532786),(428,120410953375858),(430,118211661160562),(431,120410684416114),(432,1139543211641249949),(434,963886882650996851),(435,981901281160478835),(436,981902380672106611),(450,136355146186809),(459,1540279456911474758),(460,1540279456911474710),(461,1540279456911376406),(462,1540278906820018198),(476,1117015863091470423),(478,4464621021529240895520),(480,29319734988387194905903110),(482,1121523865060966552),(484,9187564032779745624237),(487,968391028141899890),(488,58830449360938),(492,119311441690777),(494,1139547610023633080),(495,9335110970919087186035),(496,9335174030110903435433),(498,9335174025161289031864),(500,136903761952921),(501,1117015867454570701),(502,76473745564587181741637746),(503,409872651033772046),(504,9150593986187239162008),(508,1558296054712647754),(509,1139543212648005808),(510,1558296054712582170),(511,1558295504352788506),(518,990912328102002771),(522,1747449987975569480),(527,1135030266030686301),(530,123709823385689),(531,123313975794438577060413468),(535,9335043359741414146080),(541,121510733349021),(543,9335174025712856998109),(544,9187564039927443488925),(546,1121520016233332893),(550,1135030266232520905),(552,11878727712),(554,37783396411922746918273056),(555,1292580927314640918),(556,12987052816778052313120),(557,1139543211977138336),(558,12618090910408166268998),(559,12765628834750780792858),(560,1441271737995706424),(561,481935193277063238),(562,1121515068901204082),(563,103367400792108542871592982),(566,6107168782),(567,1585320401323098144),(568,1585320401323032608),(569,4464621025927824343072),(570,11806925099258993901600),(571,1139547609620979900),(582,129208120270962),(584,15436898419),(585,15705333875),(589,1139539913509404845),(591,132506990543021),(594,15637995687),(595,70730204160229230425260167),(599,224851671465990),(605,1612355193965133865),(607,36271648864101102483046444),(608,2990435),(616,626472924366146531271154008233),(617,8855486620552029077654),(618,9150670557827942711496),(631,1058470171139219629),(638,13577366650333038239821),(639,517290348698313165347014245000251636678708),(642,37480722275694266527842348),(643,8707921672962785812686),(649,1058458625931321514),(652,1625868191467806792),(655,136354475212833),(656,9187564043225575850098),(660,20771641892937597656682705808196436000),(661,66498447071048940483936394),(662,1657386792527921232),(663,1657386792527921200),(664,563012083009585200),(665,1657386792259289136),(666,9335137998015013953709),(667,1139547611097399374),(673,76473450466227095982366896),(675,76473708761182572748939379),(676,309521584144408465747216785448),(678,76473192207307015183794383),(682,134705409843314),(683,1121525513992953970),(684,1121528813870096557),(685,134155586912370),(686,9335174021863828021362),(687,134154512908402),(688,124258908258418),(697,37783359595007339177345073),(698,931043344219167655751412547668),(699,921139219441970303187357696050),(700,139104933027954),(701,136905641074802),(702,136905640812658),(703,139104664330354),(704,626464158805286995980201558130),(707,40380189014582941924253520330839670984),(708,1139545409590984885),(709,9335169526508390031475),(710,1117027411990839411),(711,76171514199764863649734771),(715,5838733326),(716,896294946767257632),(718,1693419988130267224),(719,1693419988130267192),(720,1693419988130136120),(721,1693419987324829752),(723,66196436693305054948753422),(727,1121523865061097589),(729,9187577554574884929689),(733,114852565094406983399596124),(734,1711436585663037500),(735,1711436585662906428),(736,1711436585126035516),(738,9335137990317962666160),(745,424),(746,563016481593065532),(747,563013732679901244),(748,12987070831177367224352),(749,508960090113040416),(750,544997684231733304),(751,12987052816778656350240),(752,75264524642086874934255731),(753,72846451650959024357851345),(754,4169432579003828797472),(755,4612231007314788188192),(756,213856219643910),(757,8486466158039661658246),(758,216055242899462),(759,218254266155014),(760,213308745809960),(761,222652312666118),(762,224851335921670),(763,224853617901608),(764,3449143),(765,9335137985368885264541),(766,53332488618016),(767,3547451),(768,50583642456090),(769,127007486197895),(770,3514649),(771,96768432914471),(772,3383583),(773,8560329705974331482318),(775,3514655),(776,113260167282715),(777,63779392602162),(778,3910943954999190028303),(779,220455571390504),(780,432),(781,3187043),(782,120960977133715),(783,3186983),(786,3186987),(787,3910907925650737283078),(789,104584702257691367991533587),(790,563012083009781840),(791,3383607),(793,6510051384),(794,3547447),(795,3383611),(796,3416379),(798,129207784136843),(799,130307833077937),(803,157244524331034),(805,3547457),(806,3758506006),(807,3099395317538511470598),(808,179773641162792),(809,37480131907821365445066780),(810,1824026575072108616),(811,4612231017210795745367),(812,1950152100898144278),(813,179775788908616),(814,30830486416546749686562822),(815,3285347),(816,1666395641519685651),(818,1139539913106628796),(819,3383631),(820,3514703),(821,132506251927705),(823,27506272503542194532073478),(825,3187027),(828,3383639),(829,12987016787981637378080),(830,3449175),(831,75264635322574959376261330),(832,3514711),(833,131956025983003),(834,132506251927576),(835,36574286124867380379582496),(836,1292583126337929242),(837,1053963273782313099),(838,3514715),(839,124523824041332732282142752),(840,1085496717980950733),(842,175930249510960),(844,2147663886),(845,213310893555784),(846,157236001505306),(848,3579082729847909646368),(849,563003285842886688),(850,5906292806),(852,224308023345251),(853,3449191),(854,3481959),(856,33853797224871843798065196),(857,13651694059682874056754),(859,3416427),(860,931042139757982528365619109949),(861,3579064711049474424854),(862,16107610289),(863,9335137995815923720368),(864,157232310493206),(865,33853944816845430664527916),(867,1824024375511933004),(869,1139544862318485724),(870,66528238829624),(871,3383667),(872,3416435),(873,8634058125027579117706),(874,9187564045424532250829),(875,7302553858654636807933865931202600),(876,76473450461724046782029938),(879,1558304301049856079),(881,616562451916671906465533198450),(883,1585320401054597152),(884,1040449725315760270),(885,131951865233435),(886,1121530462130905259),(888,8670987648570161209459),(889,9335169526511208628397),(891,7717863450),(892,9298244509318241452204),(893,563009333223620640),(894,428),(895,9335174030111171772494),(896,4243215057748501389391),(897,175925618802717),(912,14362542103),(928,7505070978810781986970028349177906),(934,8634112177563386011744),(937,119861129461783),(939,69521130293702676906770446),(941,32340979518189348573102098),(952,1837521980254511180),(956,846820508149126327687409426454),(962,7505085835300621971024521898885170),(965,48384350666774),(966,8855473096552094556231),(968,12322934001327489499206),(969,14832836817),(970,113813011112078),(971,2629919),(972,4026744857),(973,9150621011627119288416),(974,3355787290),(975,157236269940758),(976,10552654622724272693270),(977,3449209),(978,3088705),(979,1058473471284658290),(980,193520556769360),(981,13872496542763753201752),(982,126458467762203),(983,64987548258139110620332170),(984,3088695),(985,463919145969901590),(986,2147696662),(987,1504253408134668358),(988,53332220182560),(989,517972787932479526),(990,8389001248),(991,1058466873409683663),(992,1117024664621293736),(993,74962256293718162583183475),(994,972895730972352647),(995,1139543210836205711),(996,119311240405195),(997,977397681265098894),(998,1139547609688113266),(999,3547423),(1000,8389017642),(1001,33538863005721),(1002,157236673077335),(1003,131951865233469),(1004,563013179098267670),(1005,8892389116998886039767),(1006,157236269940750),(1007,157236673077262),(1008,1835041),(1009,1121528813870227632),(1010,63779392733266),(1011,170432422887462),(1012,9335137989765589434525),(1013,118211527385238),(1014,12416606354),(1015,5301993504),(1016,2629947),(1017,563003283493765162),(1018,1139543212648366288),(1019,1040449725315334286),(1020,1623493640064728121350),(1021,32946770778245046251094044),(1022,1121523864993988761),(1023,1139547609016713330),(1024,1139543212648317130),(1025,1121530463808848073),(1026,3514721),(1027,176478126538832),(1028,129207784562827),(1029,355808562502696975),(1030,9335174030110500823154),(1031,120407060603014),(1032,1589821252104241226),(1033,4243161012353009795098),(1034,2580767),(1035,11807312349999518785568),(1036,132506923581613),(1037,1058470171944542347),(1038,8265136760946588352608),(1039,3099395317540793450536),(1040,1013431426891784399),(1041,1139543210634739888),(1042,1040449725382910154),(1043,986406530055225478),(1044,139103322218696),(1045,69823546729544850863652978),(1046,100953275899617767240359950),(1047,4464634531777025081376),(1048,9335110967620082966728),(1049,76472860111866094232944800),(1050,9187464955233519591538),(1051,3247018808625516986390),(1052,2547999),(1053,139103053766856),(1054,2892119),(1055,3416445),(1056,1121530462063755417),(1057,136354475016249),(1058,1139547609419415666),(1059,6509953049),(1060,170978085060650),(1061,1139547610090455154),(1062,1062978720179241074),(1063,76171514199766513923522731),(1064,1139543211977187537),(1065,3416411),(1066,6107168793),(1067,1058466322848489614),(1068,9335174030110500782264),(1069,1139534414742790297),(1070,1139547610493419634),(1071,113648177709826071799431264),(1072,138555109376028),(1073,132506654916777),(1074,131956429406289),(1075,990912328639283339),(1076,16912711741),(1077,13208413754460270542886),(1078,66194370657973198062354454),(1079,916146359274931756155043266610),(1080,916146356987535491015058538524),(1081,126454307012635),(1082,4026941466),(1083,1103501769634365555),(1084,50032745381907),(1085,9335174026810422042738),(1086,131956429463761),(1087,16644513965),(1088,4612208486565724749856),(1089,986406530055766216),(1090,3039543),(1091,616566985831266862540575596744),(1092,66527433523256),(1093,113812742193233),(1094,98967926169768),(1095,9335174030110903509197),(1096,563003285842878496),(1097,1918659564040838266886),(1098,13892731023),(1099,114363102060679),(1100,16644243513),(1101,132505379938511),(1102,8670960626972531286130),(1103,1058466322848465038),(1104,8892393616199191724208),(1105,9187564043226246914162),(1106,1139543212648317098),(1107,1139531116342493384),(1108,1117027412326383731),(1109,139102986403957),(1110,1058466323385409671),(1111,139104060407989),(1112,9335169523761758765171),(1113,172631043571738),(1114,8523364152535823220878),(1115,1103499570611110003),(1116,8486488679886492393677),(1117,13355960682153647882282),(1118,238048294354986),(1119,1085497268072218825),(1120,1139547610761625714),(1121,186372858675272),(1122,9298086821201158496334),(1123,1085491220020134095),(1124,1058466323049865370),(1125,113813212414094),(1126,14020088508102268911676),(1127,1139540462862172328),(1128,8486470661086043594866),(1129,986406527370879090),(1130,968390482010407111),(1131,1013431426891849943),(1132,995413729243398294),(1133,157783945576480),(1134,1085485721589465289),(1135,9335038907277064642675),(1136,139102785249468),(1137,986406529787338887),(1138,123709622509772),(1139,103915929870492),(1140,968387729405624455),(1141,68010194893611054520688790),(1142,136904298930380),(1143,12987052816778924843040),(1144,121510196502728),(1145,9298280537014675341427),(1146,123709890977992),(1147,75264524642109967430238414),(1148,12986944727088460570656),(1149,9187577558973267247304),(1150,9335151511563212128465),(1151,9335133493865563725938),(1152,9335151511563212128460),(1153,123709286916303),(1154,1139531116678127770),(1155,72543851184603352083792032),(1156,123709823721632),(1157,139104060407869),(1158,139104060383445),(1159,986407080079573106),(1160,124259646742642),(1161,1017933926604423282),(1162,1058466322915647686),(1163,136905573990569),(1164,118211594494102),(1165,120410617782426),(1166,9187564043226247241842),(1167,124807925784691),(1168,12618689962276062642198),(1169,157232310493198),(1170,8120565792),(1171,15033663521),(1172,27506161805062804009533446),(1173,127007620407462),(1174,157783945461786),(1175,1121520016703504534),(1176,8634067138824709456076),(1177,13577312604388730871887),(1178,8855450584058294812829),(1179,9298244509318241820880),(1180,109412398870107956041179215),(1181,1121528813870252208),(1182,5132063720829772909830683879964879),(1183,1139543212647907389),(1184,436899747497435168),(1185,1040449725517127830),(1186,12765709902292852490266),(1187,136905372598441),(1188,32039412254177976394006534),(1189,1139539913509396685),(1190,1139539913509298381),(1191,9187460451637516640371),(1192,4026875930),(1193,391843957262516250),(1194,7718010906),(1195,396364600662294554),(1196,13577348635934797389872),(1197,1139547608681250930),(1198,1288149350664634390),(1199,124259109585010),(1200,76171182131349938308202610),(1201,235859874152470),(1202,1058459725509836934),(1203,118761685926023),(1204,8523391176882903441610),(1205,76473598008652290116026483),(1206,9335174025712856965339),(1207,8486475169637500305608),(1208,8486466158589753508040),(1209,75264635363109005894017224),(1210,1121520017039089872),(1211,1085496718383653069),(1212,13208413754460270772294),(1213,1121523315976634537),(1214,65894353303314524758671559),(1215,9187577554024525037721),(1216,71032952232058840738758770),(1217,1139547610090717298),(1218,127008761307271),(1219,1121530463808970968),(1220,1139547610761887858),(1221,6107168790),(1222,9335169526510470668403),(1223,175930249510944),(1224,940931153109909575861313175584),(1225,190221686366282),(1226,9298276030116244635762),(1227,61147003124512628533347499552801423432),(1228,70730425516595134570651674),(1229,2434178864865358158090130040651828),(1230,8523391176882903441608),(1231,8634067138824708964486),(1232,27506272503543844001349638),(1233,1121530461929537689),(1234,170430141235250),(1235,131955691233486),(1236,1139540462795399282),(1237,8707921672962785788108),(1238,15090724729618744590346),(1239,1139540463198052466),(1240,1139544861982859464),(1241,100949475365906288218857546),(1242,98416425255046),(1243,1040450275608510671),(1244,8338896712343852466290),(1245,1121528814205984976),(1246,70730683825120790760251596),(1247,8634058125577939419334),(1248,75264155635162102235725938),(1249,9003029041347177382002),(1250,4206335084793312657414),(1251,626464461073684928479320195186),(1252,1067469673812541582),(1253,186368428949510),(1254,1085494517682487497),(1255,1139543210836074669),(1256,3758358550),(1257,76171514199766513923891408),(1258,9187491979034468393074),(1259,9335174030110903435477),(1260,75264524637605818181296335),(1261,1121529912308105416),(1262,1504317188130594886),(1263,1121528812863619241),(1264,132506923425997),(1265,4612203982968177786906),(1266,9298240006267967611082),(1267,76171182131347190535807180),(1268,6774550139004043850762386988482574),(1269,75264155639667351533183090),(1270,76473450479738995181469900),(1271,1058466873409667279),(1272,76473745650166570851860680),(1273,120960977551387),(1274,9335174027361318961352),(1275,75264524642109967228846280),(1276,75264229494198740293148786),(1277,1139543212648267957),(1278,132506990542953),(1279,76473450479738995382894798),(1280,1139543212648112304),(1281,139103053611165),(1282,9335169523761758806131),(1283,1121528813870252205),(1284,8043753311868605218931),(1285,1085494518957547718),(1286,1085494518957662409),(1287,1121523315976626377),(1288,8892389116448459006066),(1289,132506990485703),(1290,132506990485680),(1291,76171477279255118197964914),(1292,1062978720179503218),(1293,1139534964968824946),(1294,1044962121573015718),(1295,1139534962686836850),(1296,75264598474125007254061224),(1297,116008611299462),(1298,1630361895557636173),(1299,9298240006267967209642),(1300,8892389113699075989684),(1301,8670956121169920614514),(1302,3763315956463528132614),(1303,127008761258150),(1304,71335294367430789385797746),(1305,1040450275608019079),(1306,1139543212648243401),(1307,596756922666705236044943851689),(1308,118207768879242),(1309,8117553798412569755763),(1310,8670983144970533838963),(1311,119856968712215),(1312,1441220608356393001),(1313,9187564045425672847533),(1314,104581381609640746623664220),(1315,1008926173499752480),(1316,563016481458847816),(1317,1139534415481421978),(1318,8523377665534265466995),(1319,9298244509318174744777),(1320,118761684885527),(1321,1666466566462398514),(1322,1745010702),(1323,116008611340426),(1324,94904587819736584939773992),(1325,1139544862318362829),(1326,1121523315238314134),(1327,1085496717980852429),(1328,1139543212715114672),(1329,136903762043084),(1330,1121523315976560841),(1331,8560329705974532849870),(1332,9298280537015010918515),(1333,76171514199764863985320051),(1334,9298280541962477576307),(1335,544759510679419236475584241803),(1336,1139539913106604205),(1337,136901614207129),(1338,136355548889145),(1339,990912325082046578),(1340,175930249445408),(1341,1765467132310904838),(1342,1135044009322422387),(1343,76473450479738995181469876),(1344,911193692718559914615343013959),(1345,616566986089566322167060824244),(1346,74962256262181963698995232),(1347,1139539913106366621),(1348,1139547609687761010),(1349,224857711648817),(1350,1121520016703463627),(1351,175930250043424),(1352,139100905865373),(1353,213309349855272),(1354,132502963167313),(1355,9335174016363585175666),(1356,9335174027361318928498),(1357,9298244509318174679241),(1358,139104597278893),(1359,1058466323519627465),(1360,9298140911124588765262),(1361,130306826453197),(1362,9335174018015335997554),(1363,1139541011611418792),(1364,986402131404865678),(1365,1139544862318100653),(1366,517964540790104090),(1367,76473745654661923538010226),(1368,72846267147486191104483442),(1369,623994324019996184869802205299),(1370,76171514199765411257778348),(1371,1044962122311327951),(1372,391843957262516253),(1373,1058466323519676623),(1374,1139531664151781490),(1375,1058462474557808840),(1376,9335174029561080512725),(1377,921139219441970303187357958226),(1378,1139547611365736648),(1379,1103511116020621519),(1380,1121530463204868153),(1381,1121523865060548665),(1382,986399382491603098),(1383,76473708734155476956676211),(1384,12618036865563303231567),(1385,1040445877025063113),(1386,14020088512500852293692),(1387,1008927827197239452),(1388,224857711607857),(1389,157236001505294),(1390,127007484731407),(1391,517961789661773850),(1392,1121520566325100658),(1393,9187564043225576104141),(1394,1139543212648243404),(1395,9187537018878160076914),(1396,157236270391328),(1397,1085495068377948360),(1398,3910984486844402581510),(1399,1630361895557480459),(1400,4612231017211802509372),(1401,1040450275608486038),(1402,134702590951592),(1403,1121529913650503861),(1404,1121523315305160857),(1405,9187537015030876397771),(1406,12618090910408166268950),(1407,12987016787981905813536),(1408,37783396492985339107278880),(1409,7969961827575354515570),(1410,157236001505309),(1411,9187491979034602586227),(1412,8080646800015688802418),(1413,9335137988668561154249),(1414,9335174015815440072885),(1415,9335174031760506552529),(1416,1139547610023592096),(1417,1139544312226742453),(1418,123323420671523352985853984),(1419,8080281956762583310425),(1420,76171514199764863985188979),(1421,76473745654662473696542925),(1422,1135041810835865715),(1423,3758489632),(1424,74962256311735308865028210),(1425,1139547609419292786),(1426,116009685147786),(1427,1013428126947156118),(1428,1058472919582457970),(1429,968387732626915470),(1430,27447746566),(1431,1441220608355901472),(1432,14020966716625668972576),(1433,7969961830324536705174),(1434,123709890822301),(1435,1013428677374443677),(1436,1139547609218121885),(1437,124259378307186),(1438,1058472920589369458),(1439,113813011087499),(1440,981904030141407378),(1441,1085484072322023622),(1442,127005674012839),(1443,120960977551507),(1444,9187564045425740357849),(1445,3506273),(1446,139102986313901),(1447,15906463915),(1448,71032915262005098922950770),(1449,71032915275520298536501362),(1450,139102986379445),(1451,1008925627971797049),(1452,1139531116342476954),(1453,127008761233447),(1454,121510330515570),(1455,616564265231168433073143726102),(1456,69520208307842441641312390),(1457,1139547609688113333),(1458,7342856270845887814182767992504394),(1459,616566986052654815771499258056),(1460,986406526230118514),(1461,124259244089458),(1462,124258907996274),(1463,113260167282749),(1464,5838733338),(1465,1017933926738837618),(1466,1017933926738575474),(1467,9187577559523358728417),(1468,1040450824424702118),(1469,1040455773166624934),(1470,9335174031210415136984),(1471,76473561110659443088392348),(1472,119856968712249),(1473,170432020283430),(1474,8560325196869628534809),(1475,128107534688406),(1476,1139543212648358057),(1477,1040450275608436886),(1478,1245217),(1479,1121528813870399654),(1480,1013428677307007133),(1481,1058472916428152946),(1482,8634058074443668545626),(1483,1049465171377447046),(1484,13651113095330943262770),(1485,1121528814205796553),(1486,1058472919313989746),(1487,1139547610694828146),(1488,129207784546474),(1489,1058473471284396146),(1490,995415378779332754),(1491,139103993348269),(1492,1139527816330846322),(1493,1085495068646342832),(1494,1139543212648366256),(1495,8966131051249465434318),(1496,1558304301049856011),(1497,16174710961),(1498,544988887064903712),(1499,1058466873409249419),(1500,123159598211278),(1501,10470252679),(1502,1017937225139748978),(1503,1121528813467541680),(1504,1121528814205984944),(1505,931042135182645058132087799841),(1506,1085491220020134100),(1507,1139544862318485692),(1508,1139547610761887925),(1509,1058466323519627468),(1510,1139544860908757149),(1511,1121530463406317682),(1512,1139534415279685789),(1513,136904701657257),(1514,8892398125847945208020),(1515,1121524415823773900),(1516,1058466322915647630),(1517,132506251927585),(1518,129206509420683),(1519,8597218685024632193230),(1520,9335137998015416565948),(1521,1135030257842520096),(1522,9298280541963685331113),(1523,554663636047047521131396530324),(1524,562999984958734358),(1525,563012082338594848),(1526,13208386729564038815782),(1527,1058466322848104590),(1528,9298194954321929101383),(1529,940931148534666677370927677496),(1530,9150666051479267508390),(1531,8707921652069246017676),(1532,1823999081979174918),(1533,1139544860908748956),(1534,9298244509318241714317),(1535,85222352937094),(1536,1099002568590942322),(1537,9298240006267967348906),(1538,4169342504813331906609),(1539,136903225057464),(1540,9298240006267967250602),(1541,170432020283414),(1542,409871001766641678),(1543,1013430876330262681),(1544,1085491219147604110),(1545,14631010331),(1547,1139547610493157490),(1548,8265123242997524987979),(1549,76473413581743949264609484),(1550,601711705544336761577249882318),(1551,15033630753),(1552,28110587830386968389304326),(1553,1049459124130619506),(1554,986406529921523826),(1555,1058472917166080071),(1556,170430141235238),(1557,21475328025),(1558,1819518574713471015),(1559,1121498024188764299),(1560,73450914551755840752902348),(1561,1013431426757140633),(1562,1099007517198532722),(1563,85770497163286),(1564,1837537373954220104),(1565,129207784661131),(1566,12080971821),(1567,1324114368224616471),(1568,3763370002409312280582),(1569,1914089222441812010),(1570,1121523315372531878),(1571,76473745663678469111472334),(1572,1058466322915647623),(1573,26105569286),(1574,1121530463808970936),(1575,1121530462734844057),(1576,1121525515335049330),(1577,172631714914354),(1578,14020088509750865256508),(1579,1085496717511073962),(1580,8338910223695174844530),(1581,9187564043226247209074),(1582,26105536522),(1583,1013429227197423769),(1584,11585073250524889292849),(1585,1058470167649075334),(1586,1013430876934668495),(1587,351304411642978310),(1588,162181455118376),(1589,1085491220087267537),(1590,1121528813467697312),(1591,1139543212648267893),(1592,1139547609687883890),(1593,176479334268954),(1594,53332488683552),(1595,234211372563619850),(1596,234211372563652614),(1597,1121520016233693344),(1598,1139543212782420168),(1599,9335174000970690699378),(1600,61479310120983581885907971940762877992),(1601,1139547610694869106),(1602,8195009592078595304595239553302568),(1603,14161445043),(1604,581901340000777810079152406642),(1605,124255217016946),(1606,9335174027912148689113),(1607,224855429701647),(1608,990912328974811250),(1609,1010267275345448851108805279782),(1610,1013430876397731993),(1611,9298276025712023183453),(1612,138553095626845),(1613,76473745587107379573063794),(1614,213309081354280),(1615,175938503933984),(1617,1139547609419391129),(1621,2031673),(1623,1062978719373934731),(1624,14315218390085811142728),(1627,132506990543019),(1628,1278013),(1630,1121528813870317752),(1633,9187564034979037544632),(1634,1085494517749383337),(1637,1121529912375025817),(1638,8154420235271450837128),(1639,136349911293980),(1640,136353266909241),(1642,1666395090623094871),(1643,9335174030110903369933),(1646,1753111),(1647,123159127375905),(1649,9298275989428407902297),(1651,10552672637123050078222),(1652,138553095847963),(1654,1785883),(1657,596757829619378413292138127536),(1660,1035947771532460059),(1661,1139534415481405600),(1662,123153423212631),(1663,9298167937122211668057),(1667,172627352502301),(1668,128650578813027),(1669,9150666047630171045977),(1670,9150566911255912357917),(1671,1058466873409659027),(1672,76171182131347190535807123),(1673,10201538617),(1675,1139531116342124698),(1676,9335169515515353694236),(1677,103916265373852),(1679,120410617757789),(1681,1085494517749588166),(1682,1139544861915750605),(1683,1139534415280079048),(1686,8302021239699354034383),(1688,1058470171273437386),(1690,1277985),(1692,190221686366290),(1696,128657893703713),(1700,123159932780577),(1707,8855419053355559501905),(1709,1085494518219407561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2333052,get4 s2333052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2333052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26425becb7d0e2d 0x2ebc38b49918032 0x305660e8716975f 0x1c5a4edc9db0e2d) (w 0x6461b4c1d9862 0x2c4e58987168033 0x1c5a618cc470e2d 0x332c38b4a219442)) (q (w 0x161e2c38716986f 0x1dca38bcaf70e2d 0x338c3ba4af79a1a 0x32860f7807c988f) (w 0x17342e585150b11 0x174c2428c428b13 0x1d7c1db87669887 0x329e11085bc994b))) (q (q (w 0x2fb2654c83f0b81 0x14c4454cad8966 0xc7e190831e9117 0x1b32190c1b10c99) (w 0x3f2659c55f0ac6 0x110c1f54cb580ae 0xfc612683f087d7 0x28ee20283791475)) (q (w 0x159456a87fb0b79 0x2bf433e82c68ff7 0xf2c572833495fb 0xb744988253113a) (w 0xcd66488c2506b2 0x157a65dc3e7186d 0xae46484cbf8352 0x2fe60088bf89983)))) (q (q (q (w 0x1712663c4170bf9 0x171654488c102ee 0x14f66118c250a79 0x1c3c49381f10d0d) (w 0x158c29e870b0e32 0x145c50a81770b92 0x20ec218843d0822 0x18643258c9e8a7b)) (q (w 0xccc49382190d0f 0x17341b089a9139e 0x145c2e285170a7a 0x17f41898b9a8a7b) (w 0x2e6e28b8b9a8b8b 0x10c441d85c50e1d 0x10c449385170822 0x2fc4aa45c5887a))) (q (q (w 0x154405f840c9847 0x273c16e81b112aa 0x27d416382070ac6 0x145c2e68219099a) (w 0x14fc2e28a9d0a7a 0x145c2e285cd02ee 0x1f40788c0a881b 0x10342c5821912aa)) (q (w 0x32ac29e86190c6a 0x80c05e440d881a 0x3fc60f811f0246 0x2fc556870c817b) (w 0x249c2e880e50822 0x145c50a817702f2 0x2b5a072c0ff0e16 0x16340724179845e))))) (q (q (q (q (w 0x103409180bd049e 0x22c205ec0ff01b2 0x93c28b858b02f2 0x8dc49340e5881a) (w 0x145c091858d02f3 0x80c1c581788407 0x36428b80bd01ca 0x5dc2c540bd81fe)) (q (w 0xfac12982990a8a 0x2a7428b87930702 0x2f609180bd1152 0xb1c3d18cfd0b41) (w 0x145c2e485630e16 0xebc36640d98e32 0x36438c83330902 0x145c2e485630afe))) (q (q (w 0x150206cc0bd01fe 0x145c4d780e58666 0x3641178177124e 0x3fc22d40bd817a) (w 0x2f665587e1017a 0x3fc63688511621 0x2f605e80d98fc2 0x8bc28b84470b99)) (q (w 0x80e0d18bc082f3 0x8de1b08b9b1405 0xc4c20885fd0e1d 0xd840bc80bd046e) (w 0x8de5098a0a82f3 0x151418984710e1d 0x7c42cf84510962 0xb1c02887a30d2e)))) (q (q (q (w 0x17342238411017a 0x145c11785c90ac6 0x1c620bcc1790e32 0xe060cd8299924a) (w 0x15da05cc29d0171 0x17dc36e86b50dae 0xa760f581ed0c2e 0x14d44f682f10dfd)) (q (w 0x1cdc10f895487d7 0x2e5414e445b99f2 0x7c40628155114a 0x87c38188b30422) (w 0x2f40b185b50a4a 0x17fc32581b10922 0xb1c10386ab0c32 0x316206817908b6))) (q (q (w 0x21c229ac4850e71 0x17242c5856307d6 0x14d414e43eb8a2e 0x5cc03e88a503e2) (w 0x116c06283eb0432 0x6c416386ab040e 0x58c2da85250922 0x3162068179017a)) (q (w 0x1ec667819b1781 0x80c2c5417380fa 0x210c23a43eb8a2e 0x192c414847488b7) (w 0x20a442145358c32 0x14d620885fd0a6a 0x2a742b181f10b3d 0xc4c25887190a6a)))))) (q (q (q (q (q (w 0x5dc4e7853f142a 0x2f428b83eb0ab2 0xb1c3d180c502f2 0x167c3d28242818b) (w 0xc4c2fe43eb83e2 0x145c54484110a82 0xfac57b81728a7b 0x5e405e840d0bfa)) (q (w 0x1504189853f0962 0x1dca0b9c5170de6 0x14fc258817307d6 0x23020b9c0bd0a2e) (w 0x6da2a2c517139e 0x123c5ae887b02c2 0x14dc03c844f05e2 0x15e42a2879305c6))) (q (q (w 0x48c0b98bc11512 0x3140bc840d0a2e 0xc4c29a41618346 0x103456b81770a82) (w 0x2aac28b85c702f2 0x5ce05e81610ac6 0x1e4c23a81e91089 0x1cd405385450c82)) (q (w 0x145c2e384110ebe 0x11d634b8470814f 0x5dc0b9853d014d 0x10340b085631556) (w 0x29e0628179017a 0x1bca0b0c80d1511 0x31405381610d7e 0x66c05e807a82c3)))) (q (q (q (w 0x5dc072416182c2 0x145c4d781610b9a 0x167a053c0c5014e 0xb1c3d1871913fa) (w 0x17241c383330ac6 0x29c10c88c10b9a 0x230465580c50a2e 0x145c0538219018a)) (q (w 0x8644608caa81cb 0x2c7c0628517014e 0x113c17185410336 0x17342e4838701ca) (w 0x2f40bc80a70432 0x3332053c517081a 0x2f61c480b7029a 0x3160f18c3f03c1))) (q (q (w 0x2da2072c29116f1 0x2dd45b98c8b00e2 0x5862b18cbe80e3 0x14244d4823704a5) (w 0x200a0b9c48d0d22 0x142454c8579146a 0x2d243fa844c82f3 0x126211bc79315d6)) (q (w 0x2a9a148c28904ba 0x177a1c4c5cd0176 0x2bd44c3440d907a 0x6940d1844d997a) (w 0xf861f083c4889f 0x90a28bcc970ee5 0xabc37e424383e2 0x18643258240855f))))) (q (q (q (q (w 0x121c26085028483 0x27dc47b8a6c8983 0x2ab42dc86128a07 0x14d60d8834312aa) (w 0x14f6466883f0381 0x11ca2a2c4f71885 0x17f22acc1f1076e 0x2044238458b863e)) (q (w 0x3fc0738d348b1b 0x1e7c06786888b73 0x17464b186fc8b8b 0xe601f80390b71) (w 0xf601e804701cd 0xf201fc5c50ebd 0x27cc3da403d822a 0x183c3608860808f))) (q (q (w 0x3fc08a89010dfa 0x240c1be847d065e 0x225c465882118be 0x9c44f80a1010a) (w 0x39e03980a50042 0xc2c20082b31929 0xdf405785ac8b73 0x16e4410890308fa)) (q (w 0x9c05080e707ce 0x39e03980a50042 0x2bc074886900f9 0x16b43f681d703d2) (w 0x16a429d81990dda 0x8401280a10fc2 0x100c1788537014a 0x2841f483110802)))) (q (q (q (w 0x93c19d837f116e 0x232c073889706ca 0x1cc05280270042 0x75e298871481d3) (w 0x2b427b852b0dd5 0x55460384df015e 0x75c0cd81990f6a 0x28404281c10d6e)) (q (w 0xc4c0108025000a 0x226c389871b0fc2 0x3a41aa87cd04a6 0x39c44f80a107d2) (w 0x100c14f88971196 0x8401383110802 0x1e3a056c073014a 0x1a0449040e999fe))) (q (q (w 0xcf4042870b0dfa 0xe62056c0e7015a 0x30a073c3b7081a 0x21423e80ff022a) (w 0x2e9430c870d0f9e 0x28405680731682 0x28419d88968143 0xd8c128824f014a)) (q (w 0x325a050c073015a 0x1a5c1cc8471076e 0x30e30686090cfa 0x30e06180e70f41) (w 0x1e429d84e90331 0xa7c01f80c30b52 0x225c18887e10626 0x840138025010a))))))) (q (q (q (q (q (q (w 0x2d04463870b067a 0xd8c1be80a10d96 0x2940568369174a 0x9c253403f80e6) (w 0xa7c2c640798042 0x9c44b83110626 0xfc03c40278042 0x2b41b18251014a)) (q (w 0x1cc44a403f80e6 0x1e44b2831080f3 0xfc1d18073013a 0x1c6c20b80268143) (w 0x17f2013c70f0e1a 0x138c2e380ad8822 0x11440cc40c38aaa 0x71c58940e79132))) (q (q (w 0x61c0a98125143e 0x30c5d380e7169e 0x1f14189885d040a 0x39e64c85fc8187) (w 0x7460f8a470186 0xa5c1898311004a 0xe8c01088cb04a6 0xfc1d087c506a6)) (q (w 0x7603980a1013e 0x1f1443e86cb004d 0x21dc19e809f183e 0x74504837b00e6) (w 0x7601f83a10746 0x274012cbdd0015 0xfc1d18073003a 0x227c0108024803b)))) (q (q (q (w 0xfc1d18073003a 0x1c3c0568046803b 0xc4c005809d183e 0x1cc0428a570616) (w 0xe8c59f803f0746 0x6c42a94021807e 0x2742012c2c7040e 0xf1c3c085b103d2)) (q (w 0x2e1460540278e52 0x1b9c01384850e4e 0x27460f80250e9a 0x18d40288697010a) (w 0x2c2498b7b0c32 0x295c1878313052e 0xe8c1d08073067a 0x2c941a882b304a6))) (q (q (w 0xd6400e80210582 0x7c44e8401d807e 0x9e2e287670043 0x1f8400e80850ba1) (w 0x11e696830e803b 0xfc1d180790da6 0x86403d4079803a 0x66c60481010b96)) (q (w 0x302a050c4910332 0x3b410c81b11092 0x13c23e81171132 0x25cc050815502ba) (w 0xdfc19588f1065e 0x13e481835306fa 0x52c10085ad0f81 0x2dec27481990d7a))))) (q (q (q (q (w 0x227c06d804f095a 0xdf419788cb0622 0x288c04e830f1206 0x214592807914ae) (w 0xfc1d183a100e6 0xf4188404f803a 0x9a01cc0391a6a 0xe423e80af1082)) (q (w 0x240c478837f06fa 0x11c187829f0656 0x1404f805b167e 0xe841d1801d009e) (w 0x1cc19e8085007e 0x9e0af800a803b 0x133c3fe40399652 0xfe52f8a28807b))) (q (q (w 0xd3a023c2e3126d 0xabc1b680691396 0xbc02b825f0f66 0x8aa027c6990f6a) (w 0x14f403e807b06ee 0xcf43ff40738bae 0x193434081a90732 0x1d54392808f0dfa)) (q (w 0x7a41d78a6307d2 0xba42bc8c170b52 0x193203ccc711182 0x7a43ff81a90132) (w 0x94c3aa83ed06f6 0xba403c84c913b6 0xbfa03ccc711182 0x74579409f93d2)))) (q (q (q (w 0x2b653180a1936e 0x91c121819b127d 0x31bc1f540af83e2 0x280425882191406) (w 0x30e284853f07f6 0x36e2468a5f1679 0x3072076cabb1685 0x1a446008253070e)) (q (w 0x3b2080c48d1422 0x3b615f80a104e2 0x14245728ae31409 0x1aac163414b8142) (w 0x61e1e980a082a7 0xafc4538a9f1611 0x10d44f841d786b2 0x8ae06d8c14840b))) (q (q (w 0x298a185c54d08f1 0xcae2bc87cd14b6 0x102219dc21f1a0d 0x2821a7c2b90f5e) (w 0xf2c3e5436592d2 0x2c821b4c2710142 0x257c5de85570bc6 0xdb63d3848d049e)) (q (w 0x11e2098c1311739 0x2cf4129804b052e 0x65c5b58ba106d2 0x12343d38b9d0322) (w 0xe861ab8ae086ef 0xc3c48185e30f82 0x51e0a3800b0592 0x245b6836d06c5)))))) (q (q (q (q (q (w 0x65c5948ba1028e 0x12343d38b9d0322 0x2db2098c3770262 0x9b4164800906c6) (w 0x2e84594825304d2 0x2f3a0a3c131091a 0x26021b1c1470af6 0x135c014800b0586)) (q (w 0x1234291811f17ea 0xb0c463897c8587 0x2ca4426835706a6 0x93c0988ba1167a) (w 0xd8c24681471222 0xd8e2468b6c8587 0xc0c5de42c38586 0x2ca416180090592))) (q (q (w 0x12340a381311742 0xc0c49a82308587 0x15fc2e581cb08f2 0x244416188a50a22) (w 0x2e8459e814712be 0x4c4246884d1652 0x11e41478338828f 0x170c02589c28587)) (q (w 0xe2161c2c31222 0x94c2bf8c3506ae 0x1234161827504d2 0x2cf4284814709ce) (w 0x141a01cc1310a1e 0xe7c13c42759206 0xb0e1348abe84f3 0x216c44c882f0e31)))) (q (q (q (w 0x8641d780ff0462 0x126c457847f0ac6 0x34942e6898908f2 0x9d416189ab1462) (w 0x123401c89af1432 0x16944c040398262 0x9e42ad8a1712ea 0x11e401c8131091a)) (q (w 0xb261ae800a84f3 0x26ac518824d04f1 0x4c424682750586 0xc0c23c42759432) (w 0x94459d89111356 0x4c42468a1904ea 0xb0e2468bbc84eb 0x231c1618b6b0b0d))) (q (q (w 0x94459d891112c2 0x139c01c848d049e 0x9e2161c14704ea 0x9d412982e905ca) (w 0x6145d542798586 0x934517829312c2 0x139c01c8131091a 0x616161814704ea)) (q (w 0xba609084cb0b21 0x12ac17486e317e9 0x9c44e481931386 0x614129827914be) (w 0x9d427381750586 0x123409881470072 0x4c626483c48073 0x33602a80cd01f1))))) (q (q (q (q (w 0x173a0a3c04b0655 0x1ed20bac3830892 0x3da0c2c7250116 0x4342a9419391b6) (w 0x1e5c123410d8932 0x10cc23d427581f2 0xafc6988c4884f3 0x2d1c06a42c393ce)) (q (w 0xd4445342e98816 0x262c3af432b84a6 0x24b407b435798ea 0x2cec64d436d819e) (w 0x8f611e858a86ef 0x95413886a50e15 0x243c4a58b3c8707 0x2cf45c5439f891a))) (q (q (w 0x28cc16443a384a6 0x123408842c9874e 0xfee0ae8b44878f 0x1dca200c8bd0d3d) (w 0x10043738843085e 0x55433288650432 0x53c05980ff1742 0x57409284c702a2)) (q (w 0x6d403683fb1746 0xebc1ae85610352 0x30c4164800b07e2 0x286415a82bd05be) (w 0xe8c01c8ba10a1e 0xf1c2468a1b073e 0xd744dc8a1680db 0x1e1a059c48d0012)))) (q (q (q (w 0xe9a0a7c789151e 0x2cf41d1815186a6 0xf1c0598026856b 0x9e24682b51742) (w 0x123415a815f1741 0x27e40c88ba28167 0x9c059800b06ba 0x123415a8ba1078e)) (q (w 0x2143fb402780da 0x32400a865c80db 0x1ed415783b5005e 0x2ce1a18afd0d32) (w 0x32612783f31411 0x13ec27c8129103d 0x3f4625869a8323 0x64426d82f70546))) (q (q (w 0x6ec00d84850ad6 0x1a6417a85fc8323 0x10c421e876f1a6a 0x6443c489010822) (w 0x743f285530e96 0xe941d5833d010a 0x2fb424c80c90eca 0x93413f84b10526)) (q (w 0x1dfc24288fb0b52 0x70436886b70eee 0x18643e782c70d56 0x1264141859c8193) (w 0x29f419b41918972 0xa4e4ff89fa8377 0xffc01787b70c9d 0xecc4948c0d07f2)))))))) (q (q (q (q (q (q (q (w 0x177a15ac3430776 0x317420a42bd876e 0x183c18c80cd0593 0xcde37e87b918ea) (w 0x11ac20a828308c5 0xa4e1498a7e8507 0xd760f1883901ed 0x1f821cfcb871439)) (q (w 0xf6c3e143a387aa 0x1f5c03e43c78142 0x1efc1718bd887f3 0x243c468848f1796) (w 0x1dc03a806f16e6 0xfe40ed887480eb 0x1ee21fcc7d70f6a 0x17ca1fdc78b05ea))) (q (q (w 0x26940f38c2d0256 0x166448a44018132 0x41c3ec440397de 0x2362083c1ef0116) (w 0x12143bf440d8136 0x97c3db85fc886b 0x188c3b8812d062a 0x15c1fd85f30bea)) (q (w 0x19a43da86990196 0x205419d43fb8dfa 0xfd45684451820a 0x19a434082f907eb) (w 0x1d2c3bb878d0dfa 0x1bf4334809e88d7 0x30cc607409f8626 0xd72253c1151722)))) (q (q (q (w 0x1d6225cc6830362 0x26c1d344c796e2 0x31c410c8798899f 0x11bc2ec84110f12) (w 0x22c07b86090d2e 0x58432641098212 0x37460941618d9a 0x11062208c6c89cf)) (q (w 0x34d227cc00914dd 0x14ae3f0850797b6 0x1732298c0c112a1 0xd444e488af16c2) (w 0x34c3ca88a71076 0x1416086e9008a 0x66c03d453b80b6 0x308a2aac1990a9b))) (q (q (w 0x155e069853b10d2 0x4cc29185390331 0x2d740db81210246 0xb8c247845309e2) (w 0x155c648807111ea 0x1402280d30a76 0x1ba418687950012 0xb04554805b0582)) (q (w 0xee441b413380b6 0x20e04181b78e42 0x984092854d0305 0x147408b868717a6) (w 0x240423e8869046a 0xd5445b83790926 0x23d44818327080a 0xc343ca80091822))))) (q (q (q (q (w 0x1402d81330bd6 0x34d401d80450582 0x12942aa403b81a6 0x22dc1bc85a90307) (w 0x1e4c0c18a68846b 0x11400482350d16 0x27aa0c1c0d310d2 0x60c1aa868b0f26)) (q (w 0x26422b869c8307 0x94c1718405067a 0x2cfc12a87950306 0x4cc2f5870b061a) (w 0x2fc160800500b6 0x9f20c1c0d31a6a 0x8d61788aaf1476 0x27c417288df1531))) (q (q (w 0x60c453883b046a 0xb0402d830d0f2a 0xac04141838266 0x1734118811f10fe) (w 0x2943ca89c9115e 0x94460d402b8e16 0xa6c0db402b8056 0x172c5fd81cd0242)) (q (w 0x226c08c837d06fe 0x1e54453883b0056 0x16c1868b3f04aa 0x2405280bf0582) (w 0xec0698d35000a 0xae099870b0306 0xdfc05a814d016d 0x46438581b706f2)))) (q (q (q (w 0x2f41dc89568107 0x464041868b0f26 0x2cfc12a87951136 0x2fc160805b061a) (w 0x34d40028009014a 0x4cc38581830076 0xe140c9408381a6 0x20dc68580e90a7a)) (q (w 0x29638580990e16 0x101419e8099055d 0x21a404180a50822 0x95401d81830056) (w 0x4cc38582c1167e 0xae0698d35017e 0x148c41d86bd17f5 0x664563853902e2))) (q (q (w 0x2ca448f82e51392 0x1e54015881b09e2 0x16c2f5830d167e 0x1406980450582) (w 0xb0402d8aa90266 0x1e0c5478780800b 0xee68487108057 0x2b6c189860908e9)) (q (w 0x343c005405b8806 0xbd41cd4083800a 0x2d60288696814b 0x2c7c18c81c30635) (w 0x2ed436688890c66 0x2de0f8875d0216 0x23a205ec3590811 0x54c5f6411980ba)))))) (q (q (q (q (q (w 0x16842a581e2823f 0xaa4577412183e2 0x53610d8c768267 0x54e10880350425) (w 0x60e43a81db0f69 0xa720c9cc730489 0x121410e86ad040e 0x1ec2e982c7163e)) (q (w 0x6de3bf89250f7a 0x7360f7808b0971 0x1bdc236821d0c29 0x7ac0f681b110ea) (w 0x56440b87f8846b 0x1bdc23686410c6a 0x6dc130c0510c32 0x1fba14dc77f0eee))) (q (q (w 0xa6c1e3874b04c2 0x1f2130c4930efe 0x1cac3b28261043a 0x1c2c25c8095039a) (w 0x9860d8868312a6 0xaa642e8b2309a5 0x2ab2160c2691a45 0xc742d3431b8822)) (q (w 0x97c18086fc864f 0x57e0af8cae8603 0x27426b83db1465 0xa2c25f409d84de) (w 0x914123867b037a 0x2ad20dec6410d2e 0xd721bcc4c30bc2 0x6c40fa837f8116)))) (q (q (q (w 0x22cc3f8824283eb 0x33422c82c88773 0x2522164c60f100a 0x251430080330692) (w 0x1bf434687511542 0x8b450185888693 0xbf416985fc8807 0xb4e37e8669062a)) (q (w 0x33462e8cb1066d 0x68217ec6fd0c1e 0x1f9c10d821d026a 0x232222bc243124a) (w 0x119223ac35b01a2 0x7142af4465879a 0xf6c65144a583a2 0xaee15d8acc897f))) (q (q (w 0xf62269c43b1981 0x135e48783591546 0x1f82132c65104c9 0x1daa240c0ff0902) (w 0xe8c240451d8216 0x34420343a3971a 0x42c3ba440786b6 0x14e61ea847c8903)) (q (w 0x2e343f0843301fe 0xebc050453b9a6a 0x152e48c82528a7b 0x241a2a6c2210ba9) (w 0x15563f583d501fe 0x8ee4aa823b0641 0x21411d804b08f9 0x1c3407f80cf0aaa))))) (q (q (q (q (w 0x34d433583d50a76 0x1fc1b3453b971a 0x1fe12882e305ce 0x1de03f807706cd) (w 0x1dba03fc3db0f99 0x14ec3f042e78216 0x2e342538d348a77 0xe8c3f0853b0aab)) (q (w 0x14ee2b28ca68747 0x2a04dc09b11a1 0x2fcc2cf45579456 0x1154598899a8ab7) (w 0x331c3518c5513c6 0x20fc1688221082e 0x115602886410382 0x18022afc50f1311))) (q (q (w 0x1b9a2b5c7b514a2 0x30e43b8839b0502 0x21448742818846 0x1ee454a88888b0f) (w 0x2704127882a8b13 0x543dd458b94c6 0x924156458d8026 0xab60d881e68493)) (q (w 0x79c063813707f5 0x21722c8c69d1816 0x1d822ccc7cd12da 0x884650459d809e) (w 0x34e465a89a08b3f 0x3a2d0c0cf1326 0x874122400f805e 0x169e21e87348b4b)))) (q (q (q (w 0x4922dcc48d0525 0x1a0405245c3957a 0x2963dc86fd0d32 0xa422e2c127184d) (w 0xa464d085f50d52 0x17e433e81210731 0x5642f441218f46 0x31d461087b88ba7)) (q (w 0x1ed434c802f002a 0x176637e86810732 0x18143078641001d 0x1443da86991702) (w 0x17d4140400f8dfa 0xd5c67483f70ebe 0xe64034802f100a 0x1a041cd80150f6a))) (q (q (w 0xe6a034c6990dfa 0x1ecc34087450bb2 0x2943b543578dfa 0x17a21abc3570e8e) (w 0x1a8c39743999762 0x1766067875e87ef 0x302c2efc23918c1 0x1540658a548bc3)) (q (w 0x7cc09686210bda 0x18d40d88c0b03ce 0x178453c41f38c32 0x178e32586350bfe) (w 0x12c42d187b11705 0xab604c82ac8c0b 0x264156812907f5 0x186406386350e22))))))) (q (q (q (q (q (q (w 0xed415843fb96e2 0x97c57f831d0762 0x17843f742b19366 0x18e43a2860d8132) (w 0x185e30c86350382 0x105404980970731 0x1e843c083431282 0x1c2c1da83b7194a)) (q (w 0xed604c83568733 0x70436881b10f09 0x1ef42ef898e882b 0x70431c80510c82) (w 0x193e57487688c43 0xebc078831b08f5 0x1a0407f845d055e 0x176218dc3430dfa))) (q (q (w 0x183c04c869d0166 0x1c2a059c70b0dfa 0x11ee609845d96e2 0x1db4039c22100e5) (w 0x19762b982228ca3 0x2cd233ecc690189 0xbcc1fe4689899a 0x115c39e468b8bfa)) (q (w 0x192c34584190362 0xee234fc6190c6a 0x1a7c3b38733043e 0x183c32580f908b6) (w 0x70437e861910a6 0x1a7e60989270a4a 0x10641a686df0e71 0xc34586750826)))) (q (q (q (w 0x192c07c80cd08b6 0x25404888530c1e 0x70437e86190132 0x1aa660989270f6a) (w 0x1ed423d8085004d 0x87c12146ad9826 0x18643b387330c96 0x1a7c49386ad0d52)) (q (w 0x1aa61b088ce8d3f 0x2ab45728a4d0e15 0x1aa4208844b1406 0xa0a354c5091712) (w 0x1e04356c33718ba 0x1ad637e860f019a 0x1a2c35a845905f9 0x183c07c880511f2))) (q (q (w 0x115a17ec7b50dfa 0xbf43b986b58362 0x214c29280cf0d52 0x186431a864b0382) (w 0xb2428b46bd8d3e 0x183c07c87b50d16 0x2a3c3ba42c98dfa 0x33c16487730d7f)) (q (w 0x70442986bd0d9b 0x1d9a35ec6190c96 0x192c29286bd0d6a 0x130235ec6190c6a) (w 0x120429d86570112 0xffc6a082a10d52 0x147c1a180cf0dbe 0x1af41d1870b1a92))))) (q (q (q (q (w 0x18e434f8525092a 0x2260e0883f10a6 0x214c06782fd0e1d 0xbc404485b90382) (w 0x70442986cc8983 0x130626086190c96 0x21e4a282f3010d 0x8841208a7b03c9)) (q (w 0x15404388430bda 0x33c04c8a55196a 0x214c31586190c6a 0x1bf4340860f0382) (w 0x21e1d1870b0a3e 0x17ea0f2c52b0981 0xebc5d483ab04da 0x162410c80850ea6))) (q (q (w 0x7c4121819b13a2 0x1d9c30c864b124a 0x2240f2875f1a92 0x192c12140898d3e) (w 0x1da4179c6190442 0x7946a487670112 0x1c6429286b48113 0x14430c86410c6a)) (q (w 0x1b62260c52b03cb 0x2ba4143870b07aa 0x19d404c834c8a77 0x117c43c836f0006) (w 0x14ec01582a50dbe 0x33c4c5846d00ae 0x214c307864b019a 0xe40e086fd0c32)))) (q (q (q (w 0xe29580890982 0x1c32044c66b0e45 0x4d433e40038006 0x130611083b8869b) (w 0x21404c80270e15 0x1b6029806c8a77 0xcbc57288bf1a4d 0x2bc3a745b985de)) (q (w 0x52c51a899c8bdb 0x16e4059414b8142 0x125428485ed0296 0x52e30c864b0006) (w 0x87409a81590ff1 0x249437b8b83012a 0x33444c5846d0772 0x18d40be874f0e92))) (q (q (w 0xf640c245b98c32 0xc4c19487b90bb2 0x2840c683af19e6 0x2ce24984950166) (w 0xebc1c182ef137d 0x16e4059832f0616 0x1c2a059c0030296 0x2a3c3a8414b8a7a)) (q (w 0x1b4236418d8e9e 0x2ba4385406d9316 0x183c325818d00da 0xc05986fd0c32) (w 0xe001870880db 0xb02059c3610b85 0xb062248a031136 0x23842c0817f1219)))))) (q (q (q (q (q (w 0x33ca0bfc3291136 0x218c0bf830f031e 0x9c41848b0b01b6 0x6d450f417f8142) (w 0x20244c281250016 0x63e2468b891032 0xc0bf82c108f5 0x1f1c18741b580da)) (q (w 0x69466242ef937e 0xc0bf847a8613 0x100c3f4430b80da 0xbbc13483090616) (w 0x1b4001818f036a 0x55404c836c836b 0x4bc43183070332 0x171c09282190c7e))) (q (q (w 0xb0420183611752 0xcb444d857f08f6 0x63c0bf870b036a 0x250a0bfc06d0006) (w 0x14c1f7833d1472 0xc3c1f882b7053e 0x9c405089bd104a 0x1aec5f48774831f)) (q (w 0xd4c44c8943010a 0xc4c194889b07b2 0x28406d83af031e 0x66c13a418f819e) (w 0xf5467980531132 0x36c0c7832f06d2 0x5fc03680cf0142 0x2644c540038006)))) (q (q (q (w 0x1c34001806d8e16 0xebc09386048007 0x36e0508b7b156e 0x31da001c52b0005) (w 0x87410d8031033e 0x1e743f7846d1316 0x33c3c381b110ea 0x63e001871482ff)) (q (w 0x24cc2ca86611251 0xcf423187910a0a 0x6741d583a704aa 0x1b4402b80850e16) (w 0xefc1de86690d92 0x17f45da83af0786 0x1440e0846d1316 0x63c18e85db0dfa))) (q (q (w 0x6d6001817f0b6a 0x6d437e868d0591 0x1fe20dac709019e 0x249402a8271833e) (w 0xd7410e809508da 0x1dcc3b781b10772 0x33c0da87451086 0x1da0dac70d0006)) (q (w 0x29341d38339134e 0x1c2c42d83df022a 0x1cac3eb8789010a 0x130413084b912a6) (w 0x29d40d881cd0772 0x1de00181b5019e 0x1a1c492821d04e1 0x11b402a8057039b))))) (q (q (q (q (w 0x1de001817f00ee 0x111c138c1150a71 0x2dbc38f87510e16 0xee40fa84c112a6) (w 0x1dc3a78cd10362 0x1de38681b5019e 0x1c3c2ac814b08e5 0x1dc0c787191956)) (q (w 0x6c4143835c8297 0x1c2a0dac0a107aa 0x33c65581b515be 0x1de386814b00ee) (w 0x8ea0a5c0990475 0xe8c3858099019e 0x1d9c0f88320836b 0xe8c3858099036a))) (q (q (w 0x129c5c6407780ee 0xc740de8532836b 0x15c0e68718837b 0x18643e780cd08da) (w 0x63e0c7870d0e12 0x63c2368add1315 0x15242eb418f8e1a 0x88449c8a4112a2)) (q (w 0x192c06787090e36 0x7360e086b70c32 0x3164093800716a1 0x193431a81a91852) (w 0xe424688430c32 0xe8c385809900ee 0x12245124007831e 0xdbc35386930856)))) (q (q (q (w 0x21c02a85f30bea 0x18ac52a8cb50dbe 0x337c2ec8d411332 0x1c2c04c8d3501ba) (w 0x1a3434086190f9e 0xe8c0e086b70dfa 0x6a41d78cb2810f 0x1b7c3268bd1067a)) (q (w 0x1c246558719039a 0x1bf43468d3501fe 0x1c2c04c810b010e 0x125438a87130746) (w 0x63c085800700ee 0x63a001c70d0006 0xc0c785550fc2 0xc5421184708007))) (q (q (w 0x1de48288b0800f 0x1c1a043c5190979 0x87c2e6818f887a 0x4920d4c5090432) (w 0xc4c38388bf0806 0x104403b870a839b 0x2fc0e68471057a 0x78a03bc0f91246)) (q (w 0x6c40f883b901ea 0x1824317880500ee 0x6a412286410c92 0x68c38787190a12) (w 0x1424450819b1712 0x31203bc003131a 0x19543118c85110a 0x220409f828b02ca))))))))) (q (q (q (q (q (q (q (q (w 0x7c41f587f31602 0x1c6c11085650362 0x1dc14c8719092a 0x21a03bc70f09b2) (w 0x22041f583c3027e 0xbea043c5651602 0x195402b831904b6 0x154c24386a70be6)) (q (w 0x1024205833d053e 0x1b0a0d4c4d90822 0x11c41ba81690632 0x6a435085bf0df6) (w 0x20fc4028211000e 0x31c31b86670d9e 0x190c32480bf0196 0x136453c81930c82))) (q (q (w 0x2b320b4c2210362 0x6f20c9cbb7069e 0x86c03e41a98d92 0x17fc36885df1902) (w 0x18640e0819d033e 0x6f63c381b10fde 0xb4c3db805704c9 0x1f409e821b0ca6)) (q (w 0x67c28289330b36 0x19043648669033a 0x2ed41e183bf077a 0x176c2fe80510dfa) (w 0x12540de8715063a 0x1dc00184d907e6 0x203c0c941cd8b6a 0x1cc4519839f087a)))) (q (q (q (w 0x302c19d8127010a 0x6c431786371706 0x1b44455806a84b7 0x19cc24380c50c62) (w 0x17c421e861b0c3e 0x67c10c821b16de 0x19041238243033a 0x1c2c1d783bf04b6)) (q (w 0x33440d8855908e6 0x12540e6874b0e9e 0x1dc00184d907e6 0x316310878e80d7) (w 0x1e240b48221010d 0x21e26c80c514ea 0x1f40d8821b0cf9 0x18d40ce819f03e2))) (q (q (w 0x3140438619124a 0x1dc00184d9092a 0x18843a8408780d6 0x1364035808702d3) (w 0x86c0cf867c80d7 0x90c3f78087843a 0x190431a88430362 0x1dcc3a280510c32)) (q (w 0x125403b806b0ede 0x2cb4003877080d7 0x1443da80570d2e 0x1e3c03bc699014a) (w 0x96e1db80a4839b 0x4043858099039a 0x736035800302e6 0x1a640ce819f1015))))) (q (q (q (q (w 0x16940d442658fde 0x9943c341a98c82 0x1c2c04c825b04eb 0x123400181cd00e2) (w 0x210c03e41cd80d6 0xc0b987750442 0x99212dc1cd00d6 0x73412d876f0a76)) (q (w 0x196c13141cd80d6 0x23bc19e828905ae 0x201461a85a3057a 0x158c2b786790f46) (w 0x20bc32086450c92 0xedc1108495131e 0x4043a8870b19a2 0x4063a7800302e6))) (q (q (w 0x1d2c03885590e15 0x7343a787450202 0x1ae001806b091a 0x16a080c0990fb1) (w 0x215c2078053067a 0x114439e843b01a2 0x10441b2870b0132 0x6c4301800b0106)) (q (w 0x5ce00282bf0ee6 0x23ba090c0990241 0x10441b2870b016a 0x180c04140b5857e) (w 0x2d615f80b5039b 0x2ae43ec881d0e69 0x20c1b2870b0132 0x2d442181b10c06)))) (q (q (q (w 0xc03582bf02e6 0xd7c5c988c8816b 0x2d424689850016 0x1ae001806b000a) (w 0xe9a05ac5091161 0x356c47a4173904e 0x32dc62b425b98d6 0xccc3ed88e517aa)) (q (w 0x19ac06a4263978a 0xe9c433861d17fe 0xf2c1a8840912ce 0x35612d826304a2) (w 0x1cfc128c0c10771 0x914321883f15aa 0x13144348bab0336 0x23d421684330862))) (q (q (w 0x1bc05c42458822 0x2ac5dd853f10fe 0x38447381170462 0x17341be838b0812) (w 0x151c05a86cb13f6 0x1cfa037c3310a12 0x21a41288ccf0202 0x226439089d08173)) (q (w 0x91403780b90cd6 0x1ac06a870b0e32 0x16d4062406f8006 0x24aa05cc74f037a) (w 0x23ac56782c5164a 0x11e4482840b0812 0x2143da40d58152 0x1c1c1d580c101c3)))))) (q (q (q (q (q (w 0x23d421988d704da 0x32e41dc41018006 0x4540fa8704837b 0x35423e80bf037a) (w 0x21a412840a98152 0x9dc0b940d58e0e 0x2141438b2707aa 0x3545db81f10642)) (q (w 0x404054800300d6 0x1bc05c800300d6 0x82054c49509b2 0x40638580d58132) (w 0x1bc24a80b90152 0x62c5d5406f89b2 0x23d421684c5145e 0xd545c983628153))) (q (q (w 0x2f1205cc48d1226 0x1234038822b0152 0xa5c30540a98172 0x252c59e825308f2) (w 0x9d20b9c48d0862 0x1c2c04c80a90042 0xc037848d00e2 0x17141ce402180d6)) (q (w 0x190431786791852 0xcf40108cd1031a 0x26405c8173142e 0x1bc24680710e16) (w 0x2b4a010c00300d6 0xafc0e688f51042 0xc035802100df 0x31c02b81f28043)))) (q (q (q (w 0x2a63f0802080d7 0x1c2c04c8cab0641 0x6f601081738746 0x17e412a8b5b1851) (w 0x123465582c7055e 0xcf41d1870b0132 0x34d42198a7706c6 0x6f400180210152)) (q (w 0x23bc582873c8043 0x190434b860f08b6 0x2a638580510dfa 0x17fc66780c11165) (w 0x6f6434861900fa 0x1ac39841cd9076 0x4143da86990e7a 0x1bf430783ab010a))) (q (q (w 0x1ac13681cc80d7 0x1a5c22d846f075e 0x125402880a90c82 0x1da054c4110006) (w 0x1dcc3c781058132 0x73447786be839b 0x1443208697031a 0x124c506870b039b)) (q (w 0x16ec3ba41f38042 0x53c0158aff0ee6 0x190434b86ef031a 0x10f421d81f300a2) (w 0x104401080030152 0x10f42a687748153 0x2a428f89270216 0x220a054c0030822))))) (q (q (q (q (w 0x34e06984090576 0x2c52021c04300bd 0x6c419d41f38ee2 0x220c49841f58e7a) (w 0x8ae2498a0d131a 0x334466782f51245 0x2ed41db842f072e 0x24c419e822b0e16)) (q (w 0x116c0fa81bd131a 0x14432080a90006 0x17fc37e86810c1e 0x682118c0210c32) (w 0x1f4409d81eb02ae 0x1e3c0d887ef131e 0x1904015818d0a4a 0x1ad2122c02100a2))) (q (q (w 0xb1c2fc80510c82 0x8ac122c24504a3 0x8429280a90006 0x4940cd8a368457) (w 0x100c2e5821900f6 0x24c4165824f06fa 0x8ac122898d06c2 0x8400185250462)) (q (w 0x34c005422b8152 0x87410d834c81a7 0x249412182319706 0x1443208a750362) (w 0x3012122c2c70bf2 0x4bc28d81250372 0xd440cc82531162 0xba42058405008a)))) (q (q (q (w 0xbfc3db829f00a6 0x1ac12a826d0f22 0xc7437e8669092a 0x14434b8aff06e6) (w 0x1162ed83af0336 0x1ae16d8a810f6d 0x16d402280dd0ca5 0x1a5c57f837307e6)) (q (w 0x194a022c0510bb6 0x6f40f880dd131e 0x1a3c385806b008a 0x176c18e8373076e) (w 0xc1f9845915fe 0x1b2434b86410926 0x91437e866900a2 0x21a022c4950042))) (q (q (w 0x334431982470362 0x17e40288641008a 0x11624a8245058e 0x6c4035c0870485) (w 0x9140228843124a 0xb1c32085f90e32 0x2a424a822b00a2 0x210c04c8320808b)) (q (w 0x1163f08044810f 0x36a054c1570421 0xedc09040db83e2 0xb1c24980db0e16) (w 0x1c6406d870b010e 0x11602280210926 0x30410f81830279 0x1502043c0510c82))))))) (q (q (q (q (q (q (w 0xd6421e82cd066a 0x376487870a81b7 0x2ce21e88630165 0xd6421e8a77133d) (w 0x298426b871c8243 0x214045821901b6 0x274431980870336 0x2ca06dc1f1124a)) (q (w 0x2222059c12104ee 0x1d4422c83af0d62 0x88410d8805121e 0x18cc5a5816b010a) (w 0x4be0f8892513a2 0x4ba07dc09501f5 0x36e292849501b6 0x31d420881f1085d))) (q (q (w 0x1c6406d870b076e 0x1d6a09ec003008a 0x2cbc61c81f9165a 0x24c04b8221131e) (w 0xac05280b70632 0x2ed40288641031a 0x1c2c1db8495039a 0x4f4015c0210e32)) (q (w 0x1c64022800301b6 0x2da438540a58a4a 0x1c2c0598774816f 0x1f404c87350442) (w 0x29442189d1010e 0x29602280210006 0x9dc239812107f1 0x2da41d683af017e)))) (q (q (q (w 0xd644e88085121e 0x114001810103e2 0x2ce01080a50e32 0x11cc4e883af0b0d) (w 0xaa06dc12f03e2 0x2cc06d870b0ab2 0x1c640228003092a 0x17cc24181328057)) (q (w 0x1adc10d811d00e2 0x67c04a80910e16 0x3540e0807d033a 0x210c3b787ef04ca) (w 0x294015876d0e8a 0x1c6402280210006 0x187c000812c8057 0x67c56c85f10cee))) (q (q (w 0x1bf43408241033a 0xae3f0802a8003 0x2963da80bf10d9 0x7c44a1808502c1) (w 0x4040508359075e 0xc02287190056 0x323c3da402b8fc2 0x25425740458d32)) (q (w 0x23f467d40b3808a 0x36e218833112d6 0x48603e8087199d 0x2264096c2870641) (w 0x48665c8120825f 0x36c0908115025d 0x486010802b0006 0x4be434824303e9))))) (q (q (q (q (w 0x26414382710e15 0x10cc38c81f10642 0x19042ff8121025e 0xac00180510c32) (w 0xa1c1ea890e8243 0x3544e8870b010a 0xc090871903e2 0x4860b980d58056)) (q (w 0x1bf419e86810391 0x2f4447f83af1066 0x1c6c1108000825f 0xe8c38587090e2a) (w 0x19342fc8c290356 0x2641f98495058e 0x34d4295812f1956 0x3fc1d1870b0242))) (q (q (w 0x84001802b01aa 0x34d4219847c8003 0x34d40da80008007 0x1d7a000c02b01aa) (w 0x87c298402b9332 0xe0428488a081ab 0x424882931296 0x1a3406782fc8243)) (q (w 0x115c3b3412f8dfa 0x17e40288641025e 0x1d0a097c1b1058e 0x115c3b9413d8b72) (w 0x19040d8813d025e 0x4be16385f900a2 0x4ac09980911125 0x274410d821d0252)))) (q (q (q (w 0x333c12187e7090a 0x19040fa87370e72 0x17fc16385f900a2 0x4f604381b10c32) (w 0x90c1c284850ef5 0x158c2e5821900fa 0x24c419e85530aa2 0xb1c10380510c82)) (q (w 0x10f409e873082c3 0x26340d8808702c2 0x4840e086b7025e 0x37a090c5250002) (w 0x1d9c39e8419043e 0x18dc32080af08b6 0x135206fcc13042e 0x2d41d4824f0606))) (q (q (w 0xffc0428411067a 0x183c34680f71326 0x204c10b870b0c76 0xa7c4528155019e) (w 0x200452f850915ca 0x2a4a05ac1b10922 0x6e4094812b1896 0x4943f382170422)) (q (w 0x19040d2862f0c6e 0x1d9c3b080af0186 0xafc0d880df016a 0x20644008155053e) (w 0x4840008491114a 0x30e46e832a816b 0xf4426d88790081 0x1064c5846d0022)))))) (q (q (q (q (q (w 0xf04145838f0495 0x1ee41b584990732 0xc44189889b04aa 0x10414f82ab061a) (w 0x183c34686ab0d6e 0x70416880530022 0x262c37e8485058e 0x1dec3c080cf08da)) (q (w 0x10629280010ece 0x14c06fc1550331 0x33c23680f78dee 0x12142ca810c825f) (w 0x1c4c097876110de 0x16243858127075e 0x66c04280990fce 0x27442fc86ab040e))) (q (q (w 0x7c40d882c7124a 0x4842da80010082 0x56402c4041816a 0x1bdc2c68091025f) (w 0x1db43b5846d1316 0x4020875f0bb2 0x10605a812105e2 0x2fc0608d190815)) (q (w 0x9541248138827b 0x17bc18886af0cc6 0x24c02980330bd2 0x4f43da80f9012e) (w 0x149414f80c30e16 0x1bf430783f305e2 0x1f2019c2c70d56 0x7d414e843d1216)))) (q (q (q (w 0xf4426d815709ea 0x81c2ff86b70066 0xb1c30c81c10d56 0x43bd8781090a) (w 0xce4c685250b6a 0xa7c2f885d309bd 0x24438584f50186 0x5c09a8a610e26)) (q (w 0x86c10e89d1134a 0x7c43f3819b0432 0x1adc0d889250486 0xb1c0e086410bf2) (w 0x104019898d00a2 0x1cd2019c121016a 0x10605f80c1041e 0x24e3b3817f0e9d))) (q (q (w 0x4d463c80f701f1 0x86c10e8127002e 0x90c3f3819b13a2 0x24c00bc92503e2) (w 0x14432080330362 0xb1c2fc86fd0c1e 0x2440188aec8127 0x2d600886f712aa)) (q (w 0x1d9c3d080cf08da 0x5a061c6fd0c1e 0x14432080c30362 0xb1c2fc86fd0c1e) (w 0x6740cf8614802f 0x217c49286f70ad2 0x17643b9876f08da 0x14437280170ebe))))) (q (q (q (q (w 0x5e26c80330002 0x67c04a821b1881 0x99412187e7033a 0x19043a381b1124a) (w 0x30e16385f900a2 0x2bfc22c83bf132d 0x265a07bc31d0bb6 0xefc1e1823d063e)) (q (w 0x249412184730436 0x94406180f719a2 0x190438c84d90b6a 0x402886c90d2e) (w 0xc4c0c789ee8243 0x1c5438884b30a5a 0x13cc27a815501aa 0x1b2409082bf09d6))) (q (q (w 0x5c38c849100a2 0x14b2090c0010066 0x173c56c84f5062e 0x158c2b485670432) (w 0x217c4928243087a 0x1dac259874508b6 0xcc3b780170e32 0x14437286c90c82)) (q (w 0x27ba09cc0010242 0x3541898735087a 0x13cc27a81550a5a 0x1b2409c82bf09d6) (w 0x1dac3b780510966 0x424887190242 0x1bda00bc0170066 0x11b404a8091025e)))) (q (q (q (w 0x1d9c3c087a1019e 0x982090c6fd0c1e 0x21e402c413994ea 0x1b4c188802d053e) (w 0x3e2016c05305e2 0x1c4c63c86f7025e 0x67c10d80950122 0x7c412181e3033a)) (q (w 0x48409c81b1124a 0x144320809305e2 0xb1c2fc86fd0c1e 0x1a6a049c033002e) (w 0x289443c85e90682 0x306409986df04b2 0x1bf434687450056 0x6c016876d0ebe))) (q (q (w 0x25e42368cad04aa 0x1db43b9876b0ede 0x24c3a6875f0bb2 0x70435b82c70d56) (w 0x6e0008033002e 0x289421480b30d25 0x2bfc1b980870266 0x1e1c3a78a85090a)) (q (w 0x14434b877b0f02 0x4cc10e814c8057 0x12144e8807d0976 0x1d2c3bb877f14ea) (w 0x70435b82c70d56 0x1214086402d8002 0x1c2c04283af0e26 0x15640f1809388e6)))))))) (q (q (q (q (q (q (w 0x30c25981b103e2 0x17e42da802b005a 0x1adc16382070d56 0x401980170382) (w 0x2402015c01b07e6 0x158c19e84050566 0x6c421e854f0aa6 0x1dec3c081f5090a)) (q (w 0x18642ff82c7040e 0x24940f8806a805b 0x14432087770362 0x2742035c2c70bf2) (w 0x6c40f885590126 0xb403587150966 0xb1c10386ab0056 0x6c0008033002e))) (q (q (w 0x13840cd80de8057 0x1d1417a82f70a66 0xb602980510d92 0x14c0168b2b0c8d) (w 0x3e412a8127010a 0x25e4656879b0f6a 0x1dcc3b5876f0082 0x6c015874d0eda)) (q (w 0x183c35582070d6e 0x5c37e82c70382 0x1c6a00bc0010066 0x31200dc0cf08aa) (w 0x14432085250d6a 0x136400b82c70bf2 0xc440b8c768057 0x90c10a821b043a)))) (q (q (q (w 0x33a4673898b124a 0x183c02886410ed2 0x17fc16385f90dfa 0x22b4005402d8c32) (w 0x10600284750067 0xca049c0170e35 0xb46888ab3000a 0x1a5c36480f70ea2)) (q (w 0x1df43c7878900a2 0x2a016c4d90922 0xce68882c3000a 0x5c00086210059) (w 0xfaa016c02b09b2 0x1dd42b284b30442 0xb43b9876b0ede 0xae00b80010056))) (q (q (w 0xb60ab84fb09b9 0x4ec01681eb0341 0x1ef403e86b70187 0x1dec3c084850382) (w 0xac04982210a4a 0x31c44940c58002 0x24c17980c481bf 0x3160518c388127)) (q (w 0x233407bc22909ee 0x1b243bd87810f0e 0x1dfa090c0510dde 0x12140c8412f8a52) (w 0x4bc5788777103e 0x16f4211842102da 0x4842b28b2f0bce 0x8843de898f0276))))) (q (q (q (q (w 0x1b9437786ab0e36 0x24c02882c70c82 0x24e01580170002 0x4ec512836f103d) (w 0x17545978191044a 0x1bbc35586b700fa 0x1ef43f286410dca 0x14416381c10442)) (q (w 0x1dcc3b587750aca 0xac049874d0eda 0xf4200bc001002e 0x15dc10484dd05aa) (w 0x8742fb86c50dc2 0xae16382070436 0x24e0ab816d09b9 0xac09f8135023d))) (q (q (w 0x47e242807d163e 0x1ed407c8bf907a1 0x15dc0d9820b0412 0x8742fb811d0dc2) (w 0x81c37e860f0436 0x19ac393411d858e 0x13e402f41218e6e 0x14cc0b782d880bf)) (q (w 0x7dc0fc823912b2 0x1cac393812f8966 0x4545e8413583f6 0x4f639b813987be) (w 0x4f409c812f0fad 0x10ba097c4d9026a 0x1c1c2238115084a 0x1b2410f812f025a)))) (q (q (q (w 0x6cc313412f80a2 0xcec0b280310022 0x183c06a86c11246 0x35630c85ff0dfa) (w 0x344c06a81390e0d 0x1364097807d00f6 0x5c00081e50e32 0x129c2358aac81ab)) (q (w 0x14ca097c6830eca 0x1c2c388812f0966 0x11f418983af07aa 0x111c08a885b01b6) (w 0x7ec11c87050e0e 0x4d610f80510d92 0x4bc385412d825a 0x1c441d783d50bba))) (q (q (w 0x216c06d847d0626 0x4b43838447022a 0x354121821f026a 0x19040f28719002e) (w 0x5e38d800100a2 0x1c2a06ac1650341 0xbcc38c40db87aa 0x1d6a00bc017025b)) (q (w 0x1ed443a8065035a 0x173435c85ca80cb 0x2f407a8756825f 0x90c21e89d10416) (w 0x190405f887303e2 0x2bc247413580a2 0x974192413980e2 0x19b409ecad1072e)))))) (q (w 0x25c2048c4b067a 0x23bc436841105ae 0x4e438583b7176a 0x1a5c32080bf026a) (w 0x149437e868100a2 0x26b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031847),(1,1013430327178428449),(2,14698537099),(3,12987070831176561827872),(7,65892065384568044847833110),(11,16643940384),(12,10469244950),(13,1134960438518865952),(14,14161666199),(15,1121530463406276722),(16,16644923623),(18,7718322258),(19,1058472920454709362),(21,7342539321923665311814897101152296),(22,1630371791766306861),(25,9298240006267967594703),(27,34760528465067011962683442),(28,1058472921126355058),(29,128658296430691),(30,9187564034427402395801),(31,1085496717980836020),(32,1058466323385409693),(33,113263321931910),(34,224855429742614),(35,9298244509318241820877),(36,111829881547431942942285874),(37,995415378846400626),(38,75264635318065312367788238),(39,34458186293667916167774230),(40,413),(44,351290667546263558),(45,39050514736438826969657503174860472334),(47,544759511343641639665513128070),(49,8389492828),(50,4243233055101358964762),(52,76170591758899763002736662),(53,8855473049823051825184),(54,14362042400),(55,1058472921126363343),(56,124259512541298),(57,4612226513062419324960),(58,69521315270104604231188594),(59,4612122915425300512790),(60,76473745609628674499166304),(61,4026925088),(62,4026990624),(63,9335174018564957085810),(64,9335020892325443477618),(65,1058466873409659014),(67,262173),(68,8892344073301466497048),(70,1540297598853333017),(73,1630361895557275693),(77,8486470661086244921458),(78,72544146400065821831536775),(79,63169731774145141888139278),(80,127008090284239),(81,13577312604388663763017),(82,8080110801832988901398),(83,16980517037),(84,1414189110893363245),(85,990912328638890130),(86,1121523315238363340),(87,11807055750386760491040),(88,75264635367604908268863694),(89,224855429742602),(90,517972233008898063),(91,986372990856740950),(92,1058472920723660914),(93,9335174029561348718773),(94,990912328974418034),(97,109412398865604356413530161),(98,1010270297844469834767580012637),(100,5050924178592620490187938875727984),(102,1288079526508888075),(105,66499000721092770977169542),(106,504431748856504360),(107,2951834876848168452110),(108,139104932995105),(109,123709622001750),(110,986407075717202006),(111,1918659564041442246662),(112,10133700634),(114,127008157278374),(115,1135026959375007776),(116,9298276029016866521177),(117,8265132240304329556001),(118,8892389116448727556303),(123,61147023387113378057014931115533991968),(124,157232310468622),(125,157232310370311),(126,157231907782670),(128,14362288160),(130,563003285574377504),(131,8389550105),(132,5050914236986641284683457108328473),(134,61484056442545548688442607980019204146),(135,136904701427881),(136,127008761372807),(137,9298240005718076661856),(140,118211392749703),(142,307045401760595823043713237024),(143,7342539321923665311814897436655648),(144,8892366595144202551320),(150,16644022304),(151,7627097211314617624047477725126717),(152,9187518998982025347224),(153,1630361895557521419),(154,5132046386344123017294851866886171),(158,6937416014008994435388094678704204),(160,1612345298024603689),(163,76473745654661374050680946),(165,63227757338650),(167,11807051250635759288352),(168,972895731307430002),(169,172627352502283),(175,129758144454795),(180,9298086817901885112352),(184,129206173704365),(186,9335115470120399896733),(188,9335174030111171895410),(190,119860592492571),(192,138554573168781),(193,32989174300698),(194,1008889885857415194),(195,1121523315909517519),(196,8670987648569758572721),(201,581898317464849825274986209434),(212,1020098864315165366544085942304),(218,123708950945825),(219,72544182771079783263895584),(221,76171514123191574685384819),(224,416),(229,139102986346675),(233,136904768463029),(235,9335110967620418527346),(249,1010265462141119307110360383520),(257,1121528814205984941),(258,626472924366164547869290889416),(259,3449203),(266,1414268829177298970),(273,4612226512512260407344),(275,562977443359727638),(276,123617277250579845555224608),(280,93695994230671415091544113),(281,9298280541963484111028),(282,4243228568545302675482),(283,75264524660127664743071961),(285,63224133402646),(289,175929981108256),(291,175925618933792),(293,36271058496239748084465688),(299,3579060206902842753046),(306,62127708831766),(309,936862535436583047),(311,118210990121095),(316,8302021240248908120221),(317,569518312498392242719450267763),(318,9335174030109896728654),(320,8276094731445308140653526317793302),(321,117269752542751101043810383),(322,960749673774033640112840310822),(323,1245207),(326,1035949424760234190),(328,32702370422052108271164855555639993704510256136198),(329,9335137998015014060238),(333,39881586526881909499062786776014995462),(334,61484056214735868180431193447038656556),(340,626472924366146531821647741042),(342,170432020537382),(344,479173070185680136428511368532915827367968),(346,471006293541859169428238257925715126272006),(355,420),(360,436899196801646618),(361,436892599731879950),(371,131956428636193),(372,990912328102019210),(374,12322888959833724805134),(380,1504246261309063238),(384,463918595677175822),(386,9187564032779678744752),(397,68009751716821545016410145),(399,4169401056007138213937),(400,7717978134),(401,3542153209056389070920),(403,66196436765371994835517454),(409,132506252378321),(411,3579078226249557213207),(420,2810190655468767205212252371668176793111748614),(427,69521499696976107013406742),(428,120410953375858),(430,252229069071138838),(435,981901281160478835),(443,76473745587107379774406770),(444,76171514199764861501964403),(447,252229069071138841),(449,127007486173272),(452,626472924366164548418509701288),(461,1540279456911376406),(462,1540278906820018198),(464,1121520566324584562),(465,1761313),(474,8486511193478528688160),(482,1121523865060966552),(483,72544072590571531473723507),(484,9187564032779745624237),(487,968391028141899890),(492,119311441690777),(494,1139547610023633080),(496,76473745654669071705899160),(498,9335174025161289031864),(500,136903761952921),(502,76473745564587181741637746),(506,846782120142559458392667709515),(507,76167934882819243250024472),(509,8486020241195694415904),(510,1558296054712582170),(511,1558295504352788506),(512,767558189237580618183309672458),(515,8117553798961654112403),(518,8154429269961918849171),(522,72544183289052021977407600),(527,1135030266030686301),(531,123313975794438577060413468),(535,9335043359741414146080),(538,8855491060922825105507),(541,121510733349021),(543,9335174025712856998109),(544,1121528813467205789),(546,1121520016233332893),(550,9187564043225642926248),(551,1121528813870317745),(552,53329669627926),(554,4612122917624323768346),(558,14361559066),(559,12765628834750780792858),(560,1441271737995706424),(561,481935193277063238),(562,136903627808882),(563,103367400792108542871592982),(566,6107168782),(567,1585320401323098144),(568,1585320401323032608),(571,1139547609620979900),(573,119861130002464),(576,138553498501153),(582,129208120270962),(584,15436898419),(585,15705333875),(589,1139539913509404845),(591,132506990543021),(594,115461137539186),(595,123708950945945),(605,1612355193965133865),(607,1139547609352282265),(611,1080981565829546010),(615,972895731106128019),(616,626472924366146531271154008233),(617,71032472544650382047158386),(627,14629969947),(631,1058470171139219629),(638,13577366650333038239821),(639,517290348698313165347014245000251636678708),(641,623997044324473768516387455091),(642,37480722275694266527842348),(643,16175079457),(649,1058458625931321514),(651,9298276029017134923869),(654,126458870415393),(656,9187564043225575850098),(661,1974305),(662,1657386792527921232),(663,1657386792527921200),(665,1657386792259289136),(666,563013181447528474),(667,1139547611097399374),(669,129208119345175),(673,76473450466227095982366896),(674,4612203994514123972650),(677,968390482211733654),(682,15101190177),(683,71032472544623990144024690),(685,7708246677015855167254775164534840),(686,9335174021863828021362),(687,9335174026811630264434),(688,124258908258418),(693,7969961764346053001242),(697,37783359595007339177345073),(698,931043344219167655751412547668),(699,921139219441970303187357696050),(700,139104933027954),(701,136905641074802),(702,136905640812658),(704,626464158805286995980201558130),(709,75264155653179249926963314),(710,517972787932028935),(711,76171514199764863649734771),(712,6288255113594685443068380269772822),(715,5838733326),(716,9335174024612539990130),(718,569518308734706944349917413398),(719,8388870169),(720,856740948776196381178891665430),(723,9335061429124296605724),(727,1121523865061097589),(729,9187577554574884929689),(734,1711436585663037500),(736,1711436585126035516),(744,14629994518),(747,563013732679901244),(748,123159932829723),(749,508960090113040416),(750,544997684231733304),(751,1414193512026939441),(752,11585951457403115806742),(753,15975443381014925410326),(754,4169432579003828797472),(757,8486466158039661658246),(760,213308745809960),(761,222652312666118),(762,224851335921670),(764,3449143),(765,9335137985368885264541),(766,53332488618016),(767,3547451),(768,50583642456090),(769,127007486197895),(771,96768432914471),(773,8560329705974331482318),(774,94912114339046327239434272),(775,3514655),(776,113260167282715),(777,63779392602162),(779,67707446474949839825854496),(780,432),(782,120960977133715),(784,68727195123744),(786,3186987),(789,104584702257691367991533587),(790,563012083009781840),(793,6510051384),(794,3547447),(798,129207784136843),(803,157244524331034),(806,3758506006),(807,10552672637123050528800),(808,579423642843682900948992917536),(809,37480131907821365445066780),(812,1950152100898144278),(814,37783359595007339177795636),(815,3285347),(818,1139539913106628796),(820,3514703),(821,132506251927705),(823,27506272503542194532073478),(829,12987016787981637378080),(831,75264635322574959376261330),(832,3514711),(833,131956025983003),(834,132506251927576),(836,9187564044325758935197),(837,856683827031219585549185794063),(838,3514715),(840,1085496717980950733),(842,175930249510960),(844,2147663886),(846,157236001505306),(849,563003285842886688),(850,5906292806),(853,3449191),(854,264948488289701302294823493642),(857,13651694059682874056754),(859,3416427),(867,1824024375511933004),(874,9187564045424532250829),(881,616562451916671906465533198450),(888,8670987648570161209459),(891,7717863450),(892,9298244509318241452204),(894,428),(895,9335174030111171772494),(896,4243215057748501389391),(897,175925618802717),(907,1121525515335147634),(912,14362542103),(928,7505070978810781986970028349177906),(934,8634112177563386011744),(937,119861129461783),(952,1837521980254511180),(956,846820508149126327687409426454),(969,14832836817),(972,4026744857),(974,3355787290),(975,157236269940758),(979,1058473471284658290),(980,193520556769360),(981,13872496542763753201752),(982,126458467762203),(985,463919145969901590),(986,2147696662),(987,1504253408134668358),(988,53332220182560),(990,8389001248),(991,1058466873409683663),(996,119311240405195),(998,1139547609688113266),(999,3547423),(1000,8389017642),(1001,33538863005721),(1002,157236673077335),(1004,563013179098267670),(1006,157236269940750),(1007,157236673077262),(1008,1835041),(1009,1121528813870227632),(1015,5301993504),(1018,1139543212648366288),(1019,1040449725315334286),(1020,1623493640064728121350),(1021,63140865400600210088290008187105935388),(1027,176478126538832),(1028,129207784562827),(1029,355808562502696975),(1030,9335174030110500823154),(1034,2580767),(1035,11807312349999518785568),(1036,132506923581613),(1041,1139543210634739888),(1043,986406530055225478),(1044,139103322218696),(1045,69823546729544850863652978),(1046,100953275899617767240359950),(1048,9335110967620082966728),(1050,9187464955233519591538),(1053,139103053766856),(1055,3416445),(1056,1121530462063755417),(1058,1139547609419415666),(1059,6509953049),(1061,1139547610090455154),(1063,76171514199766513923522731),(1066,6107168793),(1067,1058466322848489614),(1068,9335174030110500782264),(1070,1139547610493419634),(1074,131956429406289),(1075,990912328639283339),(1076,16912711741),(1077,13208413754460270542886),(1078,66194370657973198062354454),(1079,916146359274931756155043266610),(1082,4026941466),(1085,9335174026810422042738),(1091,616566985831266862540575596744),(1093,113812741693455),(1094,98967926169768),(1095,9335174030110903509197),(1096,563003285842878496),(1097,1918659564040838266886),(1101,132505379938511),(1102,8670960626972531286130),(1104,8892393616199191724208),(1105,9187564043226246914162),(1106,1139543212648317098),(1107,1139531116342493384),(1111,139104060407989),(1113,172631043571738),(1114,8523364152535823220878),(1116,8486488679886492393677),(1117,13355960682153647882282),(1120,1139547610761625714),(1121,186372858675272),(1122,9298086821201158496334),(1123,1085491220020134095),(1124,1058466323049865370),(1126,14020088508102268911676),(1129,986406527370879090),(1130,968390482010407111),(1132,995413729243398294),(1135,9335038907277064642675),(1137,986406529787338887),(1142,136904298930380),(1143,12987052816778924843040),(1145,9298280537014675341427),(1147,75264524642109967430238414),(1149,9187577558973267247304),(1152,9335151511563212128460),(1154,1139531116678127770),(1156,123709823721632),(1159,986407080079573106),(1161,1017933926604423282),(1163,136905573990569),(1164,118211594494102),(1165,120410617782426),(1166,9187564043226247241842),(1170,8120565792),(1172,27506161805062804009533446),(1175,1121520016703504534),(1177,13577312604388730871887),(1179,9298244509318241820880),(1181,1121528813870252208),(1182,5132063720829772909830683879964879),(1184,436899747497435168),(1187,136905372598441),(1189,1139539913509396685),(1190,1139539913509298381),(1191,9187460451637516640371),(1194,7718010906),(1196,13577348635934797389872),(1197,1139547608681250930),(1198,1288149350664634390),(1203,118761685926023),(1206,9335174025712856965339),(1207,8486475169637500305608),(1208,8486466158589753508040),(1209,75264635363109005894017224),(1211,1085496718383653069),(1212,13208413754460270772294),(1213,1121523315976634537),(1215,9187577554024525037721),(1217,1139547610090717298),(1218,127008761307271),(1220,1139547610761887858),(1221,6107168790),(1223,175930249510944),(1224,114859759901112008570535968),(1226,9298276030116244635762),(1233,1121530461929537689),(1234,170430141235250),(1235,131955691233486),(1237,8707921672962785788108),(1238,15090724729618744590346),(1240,1139544861982859464),(1242,98416425255046),(1245,1121528814205984976),(1248,75264155635162102235725938),(1250,4206335084793312657414),(1251,626464461073684928479320195186),(1254,1085494517682487497),(1256,3758358550),(1257,76171514199766513923891408),(1258,9187491979034468393074),(1259,9335174030110903435477),(1260,75264524637605818181296335),(1261,1121514518407086194),(1262,1504317188130594886),(1263,1121528812863619241),(1264,132506923425997),(1266,9298240006267967611082),(1272,76473745650166570851860680),(1274,9335174027361318961352),(1280,1139543212648112304),(1281,139103053611165),(1283,1121528813870252205),(1284,8043753311868605218931),(1287,1121523315976626377),(1293,1139534964968824946),(1296,75264524642104469267742834),(1298,1630361895557636173),(1299,9298240006267967209642),(1301,8670956121169920614514),(1302,3763315956463528132614),(1309,8117553800061971415155),(1310,8670983144970533838963),(1311,119856968712215),(1313,9187564045425672847533),(1314,104581381609640746623664220),(1316,563016481458847816),(1317,1139534415481421978),(1318,8523377665534265466995),(1319,9298244509318174744777),(1321,1666466566462398514),(1324,94904587819736584939773992),(1326,1121523315238314134),(1329,136903762043084),(1330,1121523315976560841),(1331,8560329705974532849870),(1332,9298280537015010918515),(1333,76171514199764863985320051),(1334,9298280541962477576307),(1336,1139539913106604205),(1337,136901614207129),(1340,175930249445408),(1342,1135044009322422387),(1345,616566986089566322167060824244),(1347,1139539913106366621),(1348,1139547609687761010),(1349,224857711648817),(1350,1121520016703463627),(1352,139100905865373),(1355,9335174016363585175666),(1357,9298244509318174679241),(1358,139104597278893),(1360,9298140911124588765262),(1361,130306826453197),(1362,9335174018015335997554),(1366,517964540790104090),(1368,72846267147486191104483442),(1374,1139531664151781490),(1376,9335174029561080512725),(1377,921139219441970303187357958226),(1378,1139547611365736648),(1380,1121530463204868153),(1381,1121523865060548665),(1382,986399382491603098),(1384,12618036865563303231567),(1389,157236001505294),(1394,1139543212648243404),(1395,9187537018878160076914),(1396,157236270391328),(1397,1085495068377948360),(1400,4612231017211802509372),(1404,1121523315305160857),(1405,9187537015030876397771),(1407,12987016787981905813536),(1409,7969961827575354515570),(1411,9187491979034602586227),(1412,8080646800015688802418),(1414,9335174015815440072885),(1415,9335174031760506552529),(1416,1139547610023592096),(1419,8080281956762583310425),(1420,76171514199764863985188979),(1421,76473745654662473696542925),(1422,1135041810835865715),(1423,3758489632),(1425,1139547609419292786),(1429,968387732626915470),(1430,27447746566),(1433,7969961830324536705174),(1434,123709890822301),(1435,1013428677374443677),(1436,1139547609218121885),(1438,1058472920589369458),(1443,120960977551507),(1444,9187564045425740357849),(1445,3506273),(1446,139102986313901),(1449,71032915275520298536501362),(1450,139102986379445),(1451,1008925627971797049),(1452,1139531116342476954),(1455,616564265231168433073143726102),(1457,1139547609688113333),(1458,7342856270845887814182767992504394),(1459,616566986052654815771499258056),(1460,986406526230118514),(1464,5838733338),(1467,9187577559523358728417),(1470,9335174024612942643314),(1471,76473561110659443088392348),(1472,119856968712249),(1473,170432020283430),(1475,128107534688406),(1476,1139543212648358057),(1478,1245217),(1479,1121528813870399654),(1483,1049465171377447046),(1484,13651113095330943262770),(1487,1139547610694828146),(1491,139103993348269),(1494,1139543212648366256),(1495,8302030246898474532978),(1497,16174710961),(1498,544988887064903712),(1500,123159598211278),(1503,1121528813467541680),(1504,1121528814205984944),(1505,931042135182645058132087799841),(1506,1085491220020134100),(1507,1139544862318485692),(1508,1139547610761887925),(1509,1058466323519627468),(1510,1139544860908757149),(1512,1139534415279685789),(1513,136904701657257),(1515,1121524415823773900),(1519,8597218685024632193230),(1520,9335137998015416565948),(1521,1135030257842520096),(1522,9298280541963685331113),(1523,554663636047047521131396530324),(1525,563012082338594848),(1527,1058466322848104590),(1528,9298194954321929101383),(1531,8707921652069246017676),(1534,9298244509318241714317),(1537,9298240006267967348906),(1539,136903225057464),(1541,170432020283414),(1543,1013430876330262681),(1545,14631010331),(1547,1139547610493157490),(1551,15033630753),(1553,10402816060),(1557,21475328025),(1559,1121498024188764299),(1563,1121515066619011186),(1565,129207784661131),(1566,12080971821),(1570,1121523315372531878),(1571,9298276029012705771609),(1573,26105569286),(1574,1121530463808970936),(1575,1121530462734844057),(1576,1121525515335049330),(1577,172631714914354),(1579,1085496717511073962),(1581,9187564043226247209074),(1582,26105536522),(1585,1058470167649075334),(1586,1013430876934668495),(1587,351304411642978310),(1590,1121528813467697312),(1592,1139547609687883890),(1594,53332488683552),(1595,234211372563619850),(1596,234211372563652614),(1597,1121520016233693344),(1598,1139543212782420168),(1599,9335174000970690699378),(1600,61479310120983581885907971940762877992),(1601,1139547610694869106),(1603,14161445043),(1604,581901340000777810079152406642),(1606,9335174027912148689113),(1608,990912328974811250),(1609,1010267275345448851108805279782),(1614,213309081354280),(1615,175938503933984),(1617,1139547609419391129),(1620,1878069771338743868),(1621,2031673),(1629,1121520014421336178),(1630,1121528813870317752),(1633,9187564034979037544632),(1635,563003285842821152),(1642,1666395090623094871),(1643,9335174030110903369933),(1646,1753111),(1651,10552672637123050078222),(1652,138553095847963),(1654,1785883),(1675,1139531116342124698),(1677,103916265373852),(1679,120410617757789),(1682,1139544861915750605),(1690,1277985),(1696,128657893703713),(1700,123159932780577),(1707,8855419053355559501905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2333052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e65258d170e69 0x1c3a09fc4310b4d 0x27420a6c7070d0a 0x2340a641618132) (w 0x4e419e83590e16 0x2fc00b8001026a 0x4d637e86810182 0x2c5c247840d0aad)) (q (w 0x10dc63a8995188e 0xd6405e891b0822 0x19c409e414d88d2 0x3d420489ad067a) (w 0x23bc436841105ae 0x53438580e9176a 0x14434b80bf08d2 0x149437e86810c1e))) (q (q (w 0x23438540e98efa 0x1cbc20480bd067a 0x3a43ba866b0866 0x32c06081350e7e) (w 0x2fc38c86fd0d02 0x236000801719da 0x2bfc1d78b090e61 0x2d64208873b18ea)) (q (w 0x1a5c1ac80bd1a2e 0x26443640bd80a2 0x30405e870b076e 0x5c67680bf0e32) (w 0xd64080408d811a 0x1c64060808d0272 0x1c6c00b8ced017e 0x21404c80b6811b)))) (q (q (q (w 0x2f610c812e816f 0x3062478a1b1279 0x1540cf819d0ff1 0x2e1c2a140e98fde) (w 0x208c1d58bc504a6 0x66c2178219075e 0x190449281f10486 0x2bc2478a1b00a2)) (q (w 0x21402886410096 0x400b845d0f6a 0x2b940a88252815f 0x30459589e104ce) (w 0x3e402980af0c8e 0x1bf43da860f010a 0x1c52057c0170002 0x183c07c801101d2))) (q (q (w 0x1d1a060c7b50dfa 0x90c060874b017a 0x1b9436486410096 0x1bf4307864700a2) (w 0x1c6405780170002 0xc43ce40bd811a 0x21ac04881df00b2 0x2141788b2b04aa)) (q (w 0x3e438a801100a6 0x1aac3da86fd0c1e 0x183c3238711058e 0x405780bd0dfa) (w 0x2be38d8719011a 0x32442a582b9091d 0x10f4040835900e2 0x22c39e870b0e5a))))) (q (q (q (q (w 0x20604280870132 0xae427181750a95 0x20ec45382190156 0x246403a8243091e) (w 0xd640388b69121e 0x5c05780810c8e 0x14c04280510c82 0x1ed437e860f01f2)) (q (w 0xf6203ac08d0002 0x243c48c848f09a6 0x1c2c397835900e2 0x21c04c808b0e7e) (w 0x43da808500ea 0x5e057808d002e 0x2bfc1d784111139 0xebc2b540758cf6))) (q (q (w 0x5a040c4170d46 0xf645994017825a 0xa34229408d879e 0x234c51580ab18ae) (w 0x2fba004c3590012 0x2b6c055c0bf00a6 0x246464440af8d3a 0x25c15a40bd86b2)) (q (w 0x1c0412f862b08ce 0x1a3434086690c1e 0x1f8400b40c18dfa 0x1dec23387668203) (w 0x119c11087fa825b 0x4b41dd83b30f5a 0x1de41d78bd119d2 0x3fc0788c1302fa)))) (q (q (q (w 0x1bbc08581030e16 0xe8c37e868100a2 0xdcc079809e81e3 0x119c31587010636) (w 0x1d9c3a7825f155a 0x1a04307870b0ef6 0x27e1d186fd0d1a 0x1c32081c0010e21)) (q (w 0xe8c38581030182 0x5c08080f1013e 0x2e3204fc7090002 0x2ab420880ff181e) (w 0x33b438683a30e16 0x27e0808017013e 0x19ba060c52b0e29 0x15c02a87b30776))) (q (q (w 0x1c2c1ff830101e6 0x1b1c2ba40558746 0x18041fe833f0542 0x1bf434680510dca) (w 0x3c632f86dd0d4e 0x1edc02a86c707e9 0x1a0433486a701e2 0x1c2c12f86fd0d1a)) (q (w 0x1edc02a40f18746 0x1c2c12f845f054a 0x4c43540558746 0xeec1c880fd0cde) (w 0x8fc4ac40fd8726 0x4b63d585dd0b6e 0x4be0fb85710ab5 0x3cc04b829105d9)))))) (q (q (q (q (q (w 0x19a402a87b3054e 0xb1c35586fd0d1a 0x4d61d1870b068a 0xc4c2ee823f0a65) (w 0x111c5e8847f075e 0x122a09cc4b301fe 0x1a34334805501e2 0x1d445f889790dfa)) (q (w 0x1c2c38a84b30272 0x1443648d350746 0x5a02ac2c70d56 0x3f409a40c18182) (w 0xe8c38584fd054e 0x12cc30780510d92 0xff430082c70d56 0x15438486fd0d1a))) (q (q (w 0x40c38c80cf0a56 0x400b809f0202 0x4bc27f40f18182 0x106c09683bb0442) (w 0x190438580f1083a 0x14437786e50d92 0x404067852b00aa 0x40c38c80c1013e)) (q (w 0x15600080170746 0x34d438a81390e35 0x1c6429580510d92 0x27e00b81010206) (w 0x292412e83bb0d49 0x14b42db8bc28183 0x106c09683bb0646 0x42c38580c1083a)))) (q (q (q (w 0xe8c02886e50d92 0x27c38a84b305e2 0x40c38c852b00aa 0x101202ac70d002e) (w 0xebc19e827913ba 0x27e219839b073a 0x10141d7833d15a1 0xc04189829f04f2)) (q (w 0x97c04f80f305da 0x19a41d1870b01fe 0x1c2421986fd0d02 0x5c0808d350206) (w 0x40469a81b500aa 0x301c5f04017802e 0x2c7c03d81e90432 0x1563fa8bad0336))) (q (q (w 0xebc0cd87b917c5 0x2ee412988f30fc6 0x27e261831314fa 0xfa458e81d517cd) (w 0x21a42d88c4d046e 0x2c7c03d81e90432 0x24ec4dd819b0a16 0x130c02a809f140e)) (q (w 0x275c12940c1802e 0x80c09240f194c6 0x145417181431792 0x283c07887e319ae) (w 0x3ce00b80f1971e 0x182c47b844f1275 0x62c49d40fd8986 0x3f4079809f0203))))) (q (q (q (q (w 0x5c0608493171e 0x2cf454189aa813f 0x30638b848d007e 0x5240728aeb0b01) (w 0x281c49d8cd70202 0x3962618c1710ba 0x2ee4587829518f9 0x130c2bc885d01ca)) (q (w 0x3ce4ef8a2081cb 0x190c20f88691951 0x7a40e7869501de 0x3be2be81d30b56) (w 0x3bc081c9470249 0x2ff44e98a070236 0x26ec27a893b0336 0x30626180e50182))) (q (q (w 0x40c2be81fd0b55 0x130c503871b0182 0x39a060c01701ca 0x304189870f01ca) (w 0x2b1204fc017013e 0x5ec0b885c905be 0x132c0d38b4d02ee 0x7a458f40c18992)) (q (w 0x5c0cd80c10b62 0xdec07088d88183 0x346c2e48b7f0a1e 0x492070ca031826) (w 0x10a070c0e116aa 0x128c0cc84f1013a 0x2e9c0ae85110402 0x132404f80e10246)))) (q (q (q (w 0x3042d680170996 0x492021c017013e 0x128427582df0936 0x160c1298a090a1e) (w 0x132c26480430b0a 0xec42824043802e 0x95c4998533033a 0x3d434187b908e2)) (q (w 0x165c5b8861702fa 0x1b2434b809f10ca 0x12c4021870b00a2 0x612021c4d90b6a) (w 0x112c6098a730bfa 0x19941758bf70822 0x7a4432807d0432 0x30452682530a1e))) (q (q (w 0x16a42c185b1013e 0xc8204ec0170086 0x1c2c2cb8b7101ea 0x10c2d881e9013a) (w 0x118c3844043802e 0x95404ec7130e1a 0x1742070ca090183 0x2763dc809d072a)) (q (w 0x5c2d6858301c1 0x33c40580d681df 0x1c4c3868709054a 0x7a42f2819f033a) (w 0x12c404e870b01de 0x27438540d78e2a 0x35c2d4858301c2 0x27c43280430e1e))))))) (q (q (q (q (q (q (w 0x1ee43874043802e 0x27c4328043075e 0x27c43280e68087 0x3a2021c70f0086) (w 0xb4c214409d80ae 0xdcc07a80d78d26 0x1ee42fe82650166 0x38627380cb019e)) (q (w 0x2552073c19f048d 0x3be34187890442 0xebc1ed81090e55 0x40e263804b0f9a) (w 0xf6c10c87990e3d 0x117402587cd18e2 0x355c0678103063a 0x1fe025807e8207))) (q (q (w 0x8643cc872508ba 0x1ee203cc5d900f2 0x12c084c7cd075e 0x250420881088237) (w 0x30aa084c11b0e16 0x1c8c1d78219100e 0x12c03f87cd18e2 0x46c3a982648237)) (q (w 0x40c08487430eca 0x11543c4407980f2 0x2faa081c0cf063a 0x40c3a587511542) (w 0x7b407341039aae 0x3ee02b80fa81cf 0x992084ccc70e35 0x40c084411b8132)))) (q (q (q (w 0x27c021870d00f2 0x14ec3284103802e 0x1d7c3ba876f1316 0x27c02180790206) (w 0x19203cc0170b26 0x1adc08f81410056 0xb1c0e084850d56 0x5c2c987470e92)) (q (w 0x40e242811c813f 0x175c4c784b11595 0x1f32084c2210c5a 0x1f32091c55f14c6) (w 0x554303412d86ee 0x8540f0812f8336 0x1d440d882350fde 0x11b406780530102))) (q (q (w 0x18642ff82c70bf2 0x4e63108768826b 0x115432781350e15 0x33c00882d10692) (w 0xa4c09c898b08da 0x1bf4307849109b2 0x18413f89288273 0x9541b3827b05f2)) (q (w 0xebc56083ab074e 0x104c38a831d0bb6 0x1bf434686690d16 0x136409a80cf0272) (w 0x11b40088085002e 0xc444940619316 0x1bdc048821b043a 0x1843a580e71166))))) (q (q (q (q (w 0x262c23680cf0022 0x18642ff80510c82 0x38407c40318272 0x1d0c3b280fb01d2) (w 0x1bf430786211aae 0x262c0188cdc80c3 0x136403c813900c2 0x51c00d870c8063)) (q (w 0x38628489888037 0x1f5409ac7530b39 0x6c38586fd0c1e 0x4e604087508037) (w 0x26438f870b00fe 0x1d0c0be898b10aa 0xc400b80790036 0x4407487888037))) (q (q (w 0x33c4c5846d08aa 0x33c02581230272 0x3a4416406d80da 0xebc33480850ea6) (w 0x1ee437e8265012a 0x1b46ab87430eca 0x6e00b80310036 0x18a40ad8283066d)) (q (w 0x24462e85f3043a 0x33434586f71166 0x443858081013e 0x33c4c5846d0d3a) (w 0x17fc37e868d0c1e 0x1c8a018c5250c32 0xebc1ed8091001e 0xcf41c780b10696)))) (q (q (q (w 0x1c2c1a38400801f 0x158c1b88677001e 0x24c43785530166 0x1fbc0d884850266) (w 0xc43b087430ec6 0x1adc16382070bf2 0xa6a007c0170382 0x17fc459821d01d2)) (q (w 0x262c00880cf0c32 0x40c459401188da 0x1d1c3a5874901ce 0x1a7438580810022) (w 0x1443208593019e 0x18642ff86fd0c1e 0x92c25a810c8023 0x289404287530132))) (q (q (w 0x22c24283af06e6 0x1ee42fe81b104ca 0x355c3a1876500c2 0x1adc00780110ec2) (w 0xb1c0e086ab040e 0x6c03c80170b26 0x291406686ac801f 0x183c34687830ea2)) (q (w 0x157437e898b0102 0x46067848f0096 0x1044307812d0c9d 0x1c2c44889410dfa) (w 0x31e2008c48f0022 0xf6c61b803d187a 0x7a40c181ed03d6 0x8842cf898f0e46)))))) (q (q (q (q (q (w 0x14432081470ed2 0x1d0c37e860f01f6 0xc409a870a8063 0x1da2018c0110e86) (w 0x1cc20887530aba 0x1d943b185fd04ca 0xc40088d570e86 0x164c00d848f001e)) (q (w 0x3e3878079002e 0x4658c83d714d5 0x10242058afb0b1d 0x124c07e401b8022) (w 0xde201ec4c300aa 0x29e44c7819b03d2 0x1b64f2840a80c3 0x1c04b8b2d03e5))) (q (q (w 0x1662003c78900ee 0xf5c4154077954a 0x25ba03cc24d049e 0x29b203fc351079a) (w 0xec4561409787ae 0x345c1ab86db067a 0x2fc30880f51896 0x27e2da82c7040e)) (q (w 0xd642bc8aa50099 0x15424980f08163 0x18438d40558986 0x5c02a80510c82) (w 0x1d4426c860c80ab 0x17fc28180610926 0x186401e86410bf2 0x1543858051058e)))) (q (q (q (w 0x252c450403d802e 0x24c14e40558a12 0x1c4c030c485023e 0x1c443f7819b00aa) (w 0x81c35584910a4a 0x2c6a02ac5b5058e 0x298c3d4883b0626 0x15429b83af07ae)) (q (w 0x15602886970b26 0x183c0d880990b21 0x24e16385f90dfa 0xfec29b83af0769) (w 0x70435b80550e16 0x15600b800f007a 0x1ef44c784850185 0x190438d87110e26))) (q (q (w 0x18843c140b380a2 0x94c34880b28187 0x25c03f84910a4a 0x2ce2b18840812f) (w 0x1ef43e88053025d 0x1d440d88adb055a 0x15404b870b0126 0x70430785f90d6e)) (q (w 0x5c01e86fd058e 0xcf45af403d801e 0x12b41d28085024e 0x156264826d14ba) (w 0x14442d680e31a35 0x11dc4828351071a 0x20ec12989f50b06 0x3364a58a0f012f))))) (q (q (q (q (w 0x19fc1eb883114c5 0x153c2a98563067a 0x332071c4830926 0x3e2066c94b14c6) (w 0x183c07d80e9165a 0x10a434980f18dfa 0x1c542ed8aff06e6 0x283c41d89f1059e)) (q (w 0x14434b85b507e6 0x81c0d880e3010e 0x8bc1c440f5858e 0x2f4c507812513e2) (w 0x40c2c28bcc8207 0x33407a8731087a 0x81c04381b101c6 0x5c007803d058e))) (q (q (w 0x4dc0098a2c81c7 0xbc15689d1018e 0x3d604c8adb0d3a 0x1bf4163860f0bf2) (w 0x38e24a80e30e16 0x3a41b982d30ca5 0xfcc38a85db15fe 0x3ec04380510d2e)) (q (w 0x25c13f86fd0c1e 0x5c2da894b14c6 0x324359877e8207 0xdcc06b40c98eee) (w 0x176c57f80e901e2 0x3ec04380510d2e 0x6da06bc6fd0c1e 0x1ddc3bf806180c2)))) (q (q (q (w 0xfcc2c9810301ae 0xb1c10386ab0b6a 0x5c24881c10d6e 0x1f43e9871e8207) (w 0x49426881e903fe 0x2a1c4a58a6316c6 0x4b60438731087a 0xcf44808aa30b8d)) (q (w 0x4be2a785530ac6 0x10f40968749090a 0x6c408187470e62 0xb1c103803d010e) (w 0x5c0718491001e 0x1784280852e8207 0x121424b88930ee2 0x24c04f87470e96))) (q (q (w 0x4dc00981eb0bea 0xab44e8802f018e 0xed404c8adb0d3a 0x17e42ff81030e16) (w 0xb1c30c86c90c1e 0x164c07180510dfa 0x27e01e800f002e 0xe1c30e88670015)) (q (w 0xd4433f83a712ce 0x38c5eb88f281c7 0x128456489d081c7 0x40e1d383a5010a) (w 0x298c23782b91a3d 0x158c19e8103075e 0x1a5c0d8854f0aa6 0x120c163820700a2)))))))) (q (q (q (q (q (q (q (w 0x88461141038926 0x1cec3c4843b0326 0x4d431080d6826b 0x21c1f984d9141e) (w 0x7ac0b280de826b 0x1f444aa815303da 0x1e243f78221131e 0x18642ff80510c82)) (q (w 0x6c437e860f01f6 0x35c08480c281bf 0xebc18e80510c82 0xfcc09a80df0bb6) (w 0x3c01e809f0206 0xc7c0844103802e 0x108438f81eb07b6 0x18845f587bd131e))) (q (q (w 0x40c3a8874b020e 0x27c01e80510c82 0x4c02c4103802e 0x24c1568107818e) (w 0x17e456d869d005e 0x1c2c37e82c70c1e 0x42431041038206 0xebc06b80510c82)) (q (w 0xfcc06f831d0bb6 0x31611480c481af 0x2fac3de80e701ed 0x1d1c3a8874b0c42) (w 0x144364864101ae 0xf404f810301af 0x324201ec00f002e 0x27040238aa316ce)))) (q (q (q (w 0x1e403b83590986 0x2a023c071091a 0x3a41934079906a 0x1bf430780fb0e2a) (w 0x1cc3a440f786b2 0x11c07b87510e96 0x164c0388077091a 0x11e00b803d001e)) (q (w 0x113c0f4884f0cb1 0x29430c83af197a 0x39407e848d0132 0x1c2c00b803d001e) (w 0x3a400340e5808e 0x2643da869900ae 0xa02003c0510d2e 0x27443de8beb1516))) (q (q (w 0x166400387510e96 0x1bf41d786970d02 0x39404c80a500a2 0xf400780470e16) (w 0x4dc5164007802e 0xd644ea858a808f 0x28fc1fb872480af 0x79a052c3af07b6)) (q (w 0x6c460580c7008e 0x1c7c1ed890e808f 0x21404c808b0e16 0x1a6444587b881cb) (w 0x28fa07ec38301ef 0x1fdc1ed80530fba 0x21404c870b0142 0x2841e688b48207))))) (q (q (q (q (w 0x4262bd89a28143 0x1bf434c860f0205 0x744da8560826b 0x2f2c2c787be8273) (w 0x3b44e686d51632 0x10f469a40ed857e 0x11fc4848338827b 0x70c25b88928283)) (q (w 0x154c2a7810d00ce 0xb1c10386ab0426 0x43604286190bfe 0x23341a584231185) (w 0xb410683710802 0x12142a2886f0aa6 0x81c2fc86ef0362 0x32c0e086b7058e))) (q (q (w 0x13dc05180cf018e 0x31d2051c0510d92 0xebc05284bb0a2e 0x31740e1810d0be2) (w 0x12140b381590a9e 0x1aac4aa81b10dee 0x22c04a82c7040e 0x2043be40a58f6a)) (q (w 0x104402d40818ec2 0x2324029840b067a 0x1c2a02dcbef057e 0x2f60428099017a) (w 0x36e143809901b5 0xe9a086c35b099d 0x2e620a1c35b0c3a 0x51e3a3874f118a)))) (q (q (q (w 0x1d603a82b10e15 0x260a050c94f0141 0x24da0a4c84b190e 0x27644438479099a) (w 0xe8c385414d865e 0x3fc5e88d3482a3 0x3e605a80f882b3 0x16c42d68a5317bd)) (q (w 0x215c0ca84f282cb 0x2b04129894f057e 0x59e248894d14c6 0x2b6c156802f020d) (w 0x41e38582f10d3a 0x186431a87cf02ce 0x1740054167802e 0x271c1548b03185e))) (q (q (w 0x298c4ed8c7f152e 0x256c5bf851109c6 0x48c0eb85791182 0x11bc5ab416d88ca) (w 0x1f40f48845075e 0x48c208816d0432 0x5b65cf80510d2e 0x9545f780f70bb1)) (q (w 0x26435280bf00a6 0x18643e7869d15b6 0x7a442280f7875e 0x59c0b6870b02c2) (w 0x9bc392416d802e 0x9940a1808b0016 0x1dbc09f8a63012e 0x27c4a58c3b025a)))))) (q (q (q (q (q (w 0x5c248800f010e 0x27c30b408b82da 0x1364045870b025b 0x2c4025408b82da) (w 0x7a40b040b18246 0x2641ab83af108a 0x5b404580b10e16 0x592045c7e1002e)) (q (w 0x2e1c2d440b187b6 0xcf4309856312e6 0x7a46058085125e 0x22c1e981b102ca) (w 0xb1c10386190c6a 0x31e2091c167002e 0x2b6c156869d0026 0x177c03d821d02cf))) (q (q (w 0x18d43e7816103d6 0x39c0b6c6190bfe 0x5be028864109b2 0x5b60b081ed02d9) (w 0x48c385816f0e29 0x5be1f38b8c8247 0x5c091815982b2 0x21ec09241238116)) (q (w 0xff419e829f094a 0x1a342308c130c02 0x10c402886fd0c82 0x2c8c0f48411088e) (w 0x349447688450f9a 0x22c00b81230af2 0x48e1e981648117 0x127430984b10b5d)))) (q (q (q (w 0xeac1d38255067a 0x186431a81e7010a 0x3e20b2c2c70d56 0x86c04a85f11896) (w 0x18cc58f89d102d6 0x1ed207cc6190f9e 0x17c40ee812b1896 0x1ec1ed821d02ca)) (q (w 0x7ac2ef872f020e 0x39c07c81e903de 0x1dd43be8789007a 0x1f3c31a85ff0c42) (w 0x136402886190c82 0x5960d8808b002e 0x14d20b5c6210e35 0x12040a88d49019e))) (q (q (w 0x18c20880ea82e3 0x13b460184f50302 0x1f444aa8155017e 0x22c0d884810442) (w 0x1ed2075c1650922 0x18846738ce9016a 0x5aa05ac6190f9e 0x52a0b2c08b09b2)) (q (w 0xa0a5c15119d2 0xe8c07f8a3d11da 0x88467689548007 0x22c001c0030296) (w 0x3ae0b2801701d6 0x1cfc02080af0e15 0x10630c87cf010e 0x76c0c180ab0d31))))) (q (q (q (q (w 0x263c09d81eb14b2 0x136402082210f7a 0x17fc02886410157 0x22c38d40af8c32) (w 0x5600a849c8297 0x1eb42b980590a4e 0x1a640c1802f0d06 0x8843de82c70d56)) (q (w 0x144320898f03d6 0x29640ec81db035e 0x1ef44c7813b03d6 0xbc4057814b0442) (w 0x3ac045859309b2 0x18642ff80510c82 0x1d42ed402f802e 0x1dd43be87890ea2))) (q (q (w 0x19a4028869709b2 0x1d1a03ac3f30dfa 0x99402c8527002a 0x1ef416386ab0ae6) (w 0x60c065869903d6 0x8840288641131e 0x1144e28c92802b 0x543bb874b01f6)) (q (w 0x1aac3e781830196 0x6bc0ed81d9058e 0x18642ff81eb14b2 0x19044c787bd0276) (w 0x1d400ac22100a2 0x164c017800f09b2 0xbe07580170116 0x144320808b0155)))) (q (q (q (w 0x1d42022c6190bfe 0x2f400a878904ca 0x5c2c984d9008a 0x11601780eb0116) (w 0x33c60984a70e45 0x8842cf898f0306 0xbc02886410296 0x1d4407d80e8805f)) (q (w 0xbc00a878919ce 0x3ac045859309b2 0x11400b86190f9e 0x26406d80dc802b) (w 0x1f8400a402f810a 0x1142aa8014808b 0x9fc04c85a080b3 0x10442198b350e1a))) (q (q (w 0x2e3438483e708fa 0x1f3c0a880ff1a6a 0x16437e868d0c32 0x5600b8045002a) (w 0x11634e80bf00b5 0x166178894d0dfd 0xbc434886ff0081 0x16426c80b50c42)) (q (w 0x16600b80150922 0x2154042808d0e5d 0x193c3b487b50e16 0x18643e7804119d2) (w 0x5417889e10dfe 0x3dc2d64041802e 0xc14232857b0e16 0x1ef44c7819b03d2))))))) (q (q (q (q (q (q (w 0x278402886410082 0x10602c8017002a 0x166092850d093d 0x314a03ac1ef06fd) (w 0x330a045cae9102a 0x102046c3e90212 0x6245df40418fc2 0x2572055c32f110e)) (q (w 0x22cc31d80990c1e 0x21449740af9826 0x6c4057835d0e16 0xe1c1bd85ad03d2) (w 0x2cdc12988691826 0x23b446386ff14da 0xbc44f08c7b01fe 0x10424880ab065e))) (q (q (w 0xf12055c017002a 0x162057c1170d12 0x231c05580af1976 0x27844a388ed18f6) (w 0x54020832f002e 0x8642c28bc68083 0x280410881a5111a 0x142445289f502aa)) (q (w 0x1fc12940598d22 0x1dd203fca6314da 0x24e31087510126 0x17fc02c807f0e16) (w 0x124434884d90c32 0x5402080170362 0x136405a407f8fc2 0x124403f82930157)))) (q (q (q (w 0xa4c0b88041002a 0x1244020801500fe 0x7bc04787d880ff 0x2be53980b0811f) (w 0x23412682b91599 0x1c7c0f48731017e 0x167c4c780870f6a 0x1904020875101ca)) (q (w 0x5c00a817900a2 0x2404d80788163 0x264027400982f2 0x1c2c08280798efa) (w 0x10405883f30012 0x1fc00b801502f2 0x1ef4423872e8137 0x7bc3e98c2a816b))) (q (q (w 0x36e02886410e5e 0x312c4e281d90509 0x3ec52c80cb018e 0x1c9c0f681eb0306) (w 0x36c2cf8221131e 0x164c26c809b016a 0x1f3c02886410a4a 0xb1c35586190bfe)) (q (w 0x5c00a81790162 0x76c027409b80fe 0x7ac0048a590e16 0x8844c7872503da) (w 0x1dac3ba87ef0b3e 0xfcc0bc80b10136 0x5403f804109b2 0x18642ff80510c82))))) (q (q (q (q (w 0x1f84020800f002e 0x16602c82928013 0xb1c10380af01b5 0x18d4306407f8362) (w 0x1fc38586190bfe 0x6c402c862102d2 0x5c26c86190bfe 0x5424888190082)) (q (w 0x1fe04c822680b3 0x6204dc80d01c1 0x2ac40258433017a 0x13c090404b87a6) (w 0x29640ed804f810e 0x1ef44c7813b03d6 0x2c403c859f0442 0x190404d84d907e6))) (q (q (w 0x1c2c30c85ff00a2 0x10400480590096 0x1d0a057c017002a 0x18643e78ae9009e) (w 0x4ec0f58a5903b6 0x167c11087bd131e 0x12c38580af0c9e 0x186432087cf0bfe)) (q (w 0x26c02084d900a2 0x5c02c80150012 0x3fc2208d348083 0x5c00a80090082) (w 0x1f41188b1e8013 0x560d886190c6a 0x112010c0210011 0x13645a5812d0c1e)))) (q (q (q (w 0x1161f48ca28083 0x12e5b1896d0789 0x334020c0410e15 0x2b202cc0210012) (w 0x24010809f129a 0x183c31a81068137 0x245a580430c32 0x16602c809b015f)) (q (w 0x845318055012d 0x9dc08740558012 0x101c538800b024a 0xae40af88af05d2) (w 0x2402a850f0872 0x10402ac4830042 0x14c050404180b2 0x840048043026a))) (q (q (w 0x10602080af00b3 0x172204bc1ef0029 0x161411680450a1e 0x9945e587448137) (w 0x1c2c02280990096 0x2e9c066894b024a 0x12e004802117a6 0x9a442b81970959)) (q (w 0x180c041883b0992 0x2641328745057e 0x2402580550e16 0x12e020876f0042) (w 0x49425f809b08f5 0x240108bd3174e 0x6c42ec80750e4a 0xd0c132803680ab)))))) (q (q (q (q (q (w 0x120c02c870b0132 0x6c4025875f00aa 0xde26c80410ede 0x1fd40928585161d) (w 0x130c05385091712 0xde0048021006e 0x1062658a6712f5 0x12ac254814507c9)) (q (w 0x1f8401b404b8996 0x81c0d8854e806f 0x10fc2d44055858e 0x12c092858516c6) (w 0x2f4c092404b91da 0x12c2878443115e 0x3234457404b974e 0x114098405996c6))) (q (q (w 0x164221882911da 0x158c02a4045824a 0x120c476891700b3 0x2401080370096) (w 0x158c241805480eb 0x1d4221850f0b8e 0x24010804b008a 0x16454e4045806e)) (q (w 0x12c022848300ab 0x1d60048021006e 0x20a426480590b51 0x12c24188ed00ea) (w 0x1660048021006e 0x11402c844300a9 0x2401b804b0906 0x7b464040378042)))) (q (q (q (w 0x844310821d002a 0x2424a84d90362 0x81c30c85ff0b26 0x6e43f08021058e) (w 0x289c0aa8bd3024a 0x11600480370042 0x298c00d814318c5 0x12a428180290022)) (q (w 0x1142618b8f01da 0x4600480370042 0x2d1c31e81110015 0xae4378806d13ca) (w 0xdc00480110d22 0x2fc19e840e8023 0x81c0d886f70aa6 0x13c40aa801b858e))) (q (q (w 0x13640494029857e 0x13a400d4045806e 0x38a00dc48302aa 0x158c4bf404b94c6) (w 0x6c460f854f07d2 0x148c2418029008a 0xdc008804b0e16 0x8416382070012)) (q (w 0x1160dd89ba8053 0x101202acaf90899 0x311202cc58f14d6 0x28ec57587930202) (w 0x130c02284e300b2 0x44014804b01da 0xa60048021006e 0xae4008801b09e1))))) (q (q (q (q (w 0xcf4012401b8052 0x44241801b1546 0xdc05540118052 0x463f080110037) (w 0x177c3ba81a90f11 0x5a400a85ff0c42 0x177a012c0510c32 0xfa402a40298bfe)) (q (w 0x12e01b871a808b 0x26406884510e7d 0x1bd202ac06300b6 0x88404c85c10bc6) (w 0x10440d880550eea 0x2b400580830e16 0x13c4289860309ea 0x2426c8005057e))) (q (q (w 0x440ae80370042 0x143410140558036 0x125426c802480b3 0x8401b80550b26) (w 0x2401080590012 0x4dc64e40258022 0x56c31282ad134a 0x18d40d8815109b2)) (q (w 0x1f4430c8875006a 0x6c408587750442 0x940088163006e 0x1c8c25387328023) (w 0x12c047808b00fe 0x4403781870e16 0x15540d880090042 0x1f2458340258022)))) (q (q (q (w 0x10cc222847d134e 0x125404b8704806b 0x1ea01ac035022a 0x21a430c80150052) (w 0x2424a84d9006a 0x9400880370042 0x8c02f401b8036 0x139427184050332)) (q (w 0x2f4c0a2810f022e 0x290c5e08125008a 0x23cc1c58233089e 0x31b45bb8cbd03a2) (w 0x25dc01b8a690b1e 0x6c26180111692 0x6e0048021004a 0x6c01080030021))) (q (q (w 0x13bc1294003806e 0x4e401383a10dc6 0x31444c288090016 0x320c2468a650066) (w 0x2400180210023 0x1dbc04e87448037 0x6c29d80070d32 0x6200dc0090006)) (q (w 0xf1463d81150a76 0x2d4c12984c90c16 0xcc0208ae70572 0x6c01c80b900ae) (w 0x24010848d1906 0x6e3f080198006 0x34d415c84330281 0x314400d803915ce))))))))) (q (q (q (q (q (q (q (w 0x6400880ff091a 0x4600480210006 0x2cf4129828f01e5 0x7c3d3803f0af6) (w 0x123400884c30e2e 0xe00480210006 0xe92004c24f0409 0x9cc471801d14c6)) (q (w 0x23541d240118232 0x229a00cca630012 0x6600c824d0566 0x1c9200dc3db0219) (w 0x1ef40318727018a 0x39c06d84f70b3e 0x14436486410186 0x6400587150036))) (q (q (w 0x5c0018011104e 0x7a44d24005800a 0x2e30c8635180e 0xf92008c05d04d5) (w 0x14c0f4830f172e 0x443858adb134a 0x237c00482530016 0xc30c86350f9e)) (q (w 0x6c4002870b002e 0xa7c0ab88ba8013 0x4c2f587f9008e 0x1a7415680530196) (w 0x18d43e7809915b6 0x1c2c0e086b70c32 0x1c5406180e70017 0x15da008c0510c82)))) (q (q (q (w 0x1b6c3fc8485005a 0x312c065804703d6 0x26456d869d134a 0x1adc30c86350f9e) (w 0xb1c10381b10382 0x14432080e70033 0x205c00c401b8186 0x1ddc3c481b70fa2)) (q (w 0x14432080c30036 0x760d886190c6a 0x2400e800d0021 0x164c00180050e16) (w 0x1d340974005802e 0x81c01e8087027e 0x2600181b1058e 0x154c151836f084d))) (q (q (w 0x1d345b2806301e2 0x44c3ba876f0e8a 0x70435b80d7010e 0xb1c10381b107e6) (w 0x30c00480170006 0x1600180050012 0x3e43b180cf0469 0x33c1ed8b808013)) (q (w 0x158c032807d11f6 0x164c242854f023a 0x16d416382070362 0x46028864101ce) (w 0x1bdc048809518cd 0x1d843d6879f0fbe 0x2430c87cf0022 0xc028864101ce))))) (q (q (q (q (w 0x47c11c89548013 0x1ddc3bf81b70d06 0x7600181c10d6e 0x243b580110ed9) (w 0xc00e82f1129e 0x1d8a004c5930b6a 0xab457480130032 0x39c004870b15b6)) (q (w 0x1f3c0288641003a 0x164c00186190c6a 0x2600280170b6a 0xc05280a319d1) (w 0x743d68080803b 0x1dd4629875e803b 0x2c006801a803f 0x39c00f801d0e16))) (q (q (w 0x14432080c301de 0x164c00186190bfe 0x240d88005002e 0x8ea002c005001e) (w 0x18d404c84010196 0xb40d881510c32 0xd1c2a781c10d6e 0xb1c10384850aa6)) (q (w 0x4ba004c1510362 0x35240048481027a 0x147424281b119aa 0x81c00281511a82) (w 0x1dea002c003058e 0x86c449400b80d6 0x1f40958067033a 0x18d45c18c0b163e)))) (q (q (q (w 0x14432080e70c32 0x1dda00dc133001b 0x70435b86ab00c2 0x319200ec2c7040e) (w 0x5b438583d31582 0xea00fc005002e 0x10d43bb40218006 0x10c4010812e8047)) (q (w 0x1400182c7040e 0x129c39b40218362 0x540f780870e4e 0x9e0b3870a804b) (w 0xa606d859f0e09 0x7ac420819d004d 0x1f464f807b03d2 0x18d43e784a710d2))) (q (q (w 0x14432080e70c32 0x12142a785630052 0x1c540d882c7040e 0xb60618005004a) (w 0x3372019c0030042 0x2c0f482650246 0x8c24280150e8e 0x8e16382070362)) (q (w 0x1f3c56d858d0031 0x4c00c40358c32 0x1343858adb055a 0x1904073802907ce) (w 0x186431a87cf00a2 0x153c2b18553067a 0xb1c10380c30046 0x1d2a00cc5930362)))))) (q (q (q (q (q (w 0xc00b801901be 0x660198021000a 0x1adc0a38cab0035 0x81c24285530382) (w 0x1ce200dc1b1058e 0xc00f8087088e 0x253c008401f800a 0x190407380350e16)) (q (w 0x164c00e859300a2 0x16d4012801f002e 0xb400c80050006 0xf4c02640118006) (w 0x1c2c08d8740803f 0x7416382070362 0x158c00b8593003e 0x8c2a9854f067a))) (q (q (w 0xb1c10381b10e26 0x1400c80110b6a 0x12c42d9401d8006 0x3424c81e91702) (w 0x1d04024813304be 0xcf42b1801f0e16 0x1aac24285530a9e 0x70435b82c7040e)) (q (w 0x6c005400d8362 0x2c00687108017 0x6400880c3000a 0x322005c003003a) (w 0x2c20a814f07a6 0x190400c81b1003a 0xc163820700a2 0x56400b400b800a)))) (q (q (q (w 0x1c6a002c00b000a 0x1438987110012 0x11a002c0030016 0x1c12004c0cb0026) (w 0x434069400b878e 0x20ec5ab87250e6a 0x7bc021803d010e 0x7bc50781110016)) (q (w 0xc2498495002a 0x1c2a006c0050002 0x1f3c006801181ea 0x1424a86190c6a) (w 0x12540c38010801b 0x229c06083a48027 0xc4c2b18613067a 0x94c23c85ad151a))) (q (q (w 0x124c50783d31052 0x4c00883dd0362 0xc30c86350f9e 0x540f48001001a) (w 0x1f84006c005092a 0x4c0ac80008027 0x31da006c00d000a 0x884132819d02a6)) (q (w 0x1dbc3ba87450446 0x18642ff8005000e 0x7b40f581f10362 0x4c00580108027) (w 0x186431a87cf0926 0x7bc00680030186 0x2e0028495002a 0x79c34c80090f69))))) (q (q (q (q (w 0x21430c86350362 0x158c309833d125e 0x7a40d88705189e 0x2c008801503de) (w 0x1f3c00284950002 0x1c62004c6190c6a 0xc389871515e2 0x3400484810442)) (q (w 0x88c11f89a48017 0x18d40a885d70ada 0x6c424082210c32 0x1c4c005859305ce) (w 0x2e004800d0006 0x11f2000c0010009 0x884466841102de 0x438987150e36))) (q (q (w 0x2407f800d0016 0x600180510dde 0x212c0a481c70175 0x40a002c0010006) (w 0x5844e8870b00ee 0xc002848f0002 0x2a42004c6190f9e 0x7a460b8c7f0996)) (q (w 0x1424780010012 0x337407e400b8006 0x211438e83af07b6 0x21c00481e903de) (w 0xc002848f0002 0x1424780070016 0x1f8438780170006 0x1e438540078e36)))) (q (q (q (w 0x263a883f300e2 0x1c542c980730e25 0xc0038001002e 0x95435240078fc2) (w 0x123c55e8125021e 0xb9458881171512 0x23b438588291362 0xebc1e983e307ce)) (q (w 0x142bc848f16fa 0x1c0008003002e 0x2644327870a800b 0x11f42088baf0866) (w 0xf9c2538115088a 0x1ce4039873a8017 0x4043800b0e7e 0x190400b8593000e))) (q (q (w 0x18643e780510dde 0x1caa005c003000a 0x36c2cf872900e6 0x1400b85930016) (w 0x1c82005c0030002 0x6ac23e864d07ce 0x175c32e8411037e 0x1c4c11084f70b82)) (q (w 0x5c2c987150e36 0x1c00081c1107e 0x1400583a301fe 0x2c341f640018006) (w 0x7140e381cb12b6 0x1db2002c84b0292 0x54094811f01f2 0x1adc30c86351706))))))) (q (q (q (q (q (w 0xf6c01340078382 0x1fbc03d827d043a 0x1db42ef8729013e 0x18642ff86350f9e) (w 0x1c0f681ef03d6 0x14942da80170b26 0xa72005c0030002 0x121408e800d8152)) (q (w 0x6c435586190bfe 0x460f682c7040e 0x27c1ed82f104f9 0x1dac39380f50e16) (w 0x7bc30c86350f9e 0x16d400b8593000e 0x4400180010a4a 0x149400180070016))) (q (q (w 0x5c00085930b6a 0x1214015800c800f 0x1adc35586190bfe 0xb1c10381b10382) (w 0x1c002400b83da 0x1600b8003091e 0x16145c181e91899 0x2f4c2558125024e)) (q (w 0x1e26180a70926 0x2c7c385819b0a41 0x305c0f4800d82c2 0xc00284c3000e) (w 0x5c00086190c6a 0x2efc59c85fa800b 0x47c10c819b0e72 0x5403e8b1f0e06)))) (q (q (q (w 0x16d400085250006 0x14432080050b26 0x1e00b81c10d6e 0x1ea008c3d310b1) (w 0x59c005821d0bc2 0x18d43e7809901ea 0x7b40f586190bfe 0x429280110e16)) (q (w 0x164c00381e9000a 0x522003c5b5002e 0x1c406884b0396 0x5c0008003091e) (w 0x1141f04007800a 0x1c261888f11da 0x5c00080a7000a 0x16000801701b2))) (q (q (w 0x1f42003c00b0ef9 0x7b400387bd01aa 0x47c00a400783d6 0x1adc0288641131e) (w 0x5c2c980070382 0x6c406180010a4a 0x2003c003000a 0xf22003c0070a56)) (q (w 0x264034400b8346 0x21041d7870b1172 0x2c092857d186e 0x424002889b128e) (w 0x2c0924011811a 0xf6c018889b186e 0x2145f28071079e 0x5844e8819b0e16))))) (q (q (q (q (w 0x1c001848f163e 0x2005c0050002 0xc2008c0070022 0x2c0f480110012) (w 0x123c002877501b6 0x400b80070006 0x16f405989708013 0xca42a084f505c2)) (q (w 0x1c14005c08d049a 0x460f480510dde 0x94c17082dd0a81 0x16c420884cd0816) (w 0x1c2c1ab83af1322 0x3c0388913016e 0x4377848f0022 0x1ef40cd859f000e))) (q (q (w 0x8840c180bf03d2 0xc0288641131e 0x1cfa004c0170012 0x1c8a007c0db0cd6) (w 0x1c2a005c14d0016 0xbc0388709009e 0x167c003848f0002 0x263c1108183019e)) (q (w 0x4600180510c82 0x2c00880890e65 0x60c0cd81e9019e 0x8842cf87bd131e) (w 0x1c0008087001e 0x1402886ef0c82 0x1e00480170006 0x141c00040098fc2)))) (q (q (q (w 0xde2003c009000e 0x1400a81e90316 0xc2498b8f092a 0x2600b80070002) (w 0x34000400b8fc2 0x360058017000e 0x15f41298bb30fc5 0x32f46268a9b0af6)) (q (w 0x14001800d03d2 0x2c0038001002e 0x1ef4397400b8fc2 0x3cc58f83e703de) (w 0x247437c83330336 0xc00280091146 0x400380170986 0x2c6462d40098016))) (q (w 0x2407f8c6d13a6 0xc00b800b149e 0x8007000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h23 h55 h59 h61 h72 h95
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u87 := (R (R (R Z3900 u8 8) u23 23) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u27 := (R (R (R Z3901 u8 8) u72 72) u91 91)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u32 := (R (R (R Z3903 u8 8) u72 72) u96 96)
  have good : Claims4 f s2333052 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1441 u91 91) u96 96),Z2307,Z3341⟩,⟨Z498,(R u34 Z1800 34),(R (R Z2486 u111 111) u128 128),Z3722⟩,⟨(R u15 Z778 15),(R Z1984 u55 55),Z2769,Z3885⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z2998,Z4160⟩⟩,⟨⟨(R u65 Z125 65),(R u32 (R u29 Z1504 29) 32),Z2341,Z3500⟩,⟨(R (R Z561 u79 79) u91 91),Z1854,Z2623,Z3765⟩,⟨(R u82 Z907 82),Z2028,(R Z2804 u114 114),Z3929⟩,⟨(R (R Z1205 u8 8) u23 23),Z2200,(R Z3094 u59 59),(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 (R Z1628 u31 31) 32),Z2368,Z3614⟩,⟨(R u29 (R u15 Z621 15) 29),Z1893,(R Z2673 u50 50),Z3813⟩,⟨(R u18 Z985 18),Z2070,(R (R Z2909 u119 119) u128 128),Z4103⟩,⟨(R u18 Z1305 18),Z2236,(R Z3201 u61 61),(R u18 Z1305 18)⟩⟩,⟨⟨Z406,Z1764,(R u63 (R u15 Z2398 15) 63),Z3661⟩,⟨Z700,(R u98 Z1937 98),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨(R (R Z1074 u81 81) u93 93),(R Z2111 u97 97),(R (R Z2964 u123 123) u125 125),Z4127⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2265,(R u63 (R u32 Z3271 32) 63),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1452 29),(R (R Z2325 u111 111) u125 125),Z3460⟩,⟨Z516,(R u34 Z1811 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u15 Z784 15),(R (R Z2005 u111 111) u119 119),Z2781,(R (R Z3906 u8 8) u72 72)⟩,⟨(R u87 Z1158 87),(R u98 Z2161 98),Z3010,Z4164⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1513 32),Z2354,Z3524⟩,⟨Z588,Z1868,(R (R Z2641 u119 119) u123 123),Z3774⟩,⟨(R u27 Z926 27),Z2040,Z2875,Z3935⟩,⟨Z1235,(R Z2220 u123 123),(R (R Z3118 u123 123) u128 128),Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1719 34),Z2374,Z3618⟩,⟨(R u15 Z631 15),(R Z1900 u97 97),Z2681,Z3826⟩,⟨(R u82 Z1007 82),Z2083,Z2921,Z4109⟩,⟨(R u82 Z1322 82),Z2247,(R (R Z3225 u125 125) u128 128),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1778,Z2435,Z3686⟩,⟨Z720,(R u98 Z1948 98),Z2745,Z3861⟩,⟨(R u18 Z1083 18),(R Z2116 u97 97),Z2969,Z4132⟩,⟨Z1394,Z2269,Z3317,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2329,Z3467⟩,⟨(R u27 (R u15 Z524 15) 27),(R u98 Z1827 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3745⟩,⟨(R u32 Z793 32),(R (R Z2010 u111 111) u119 119),Z2788,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2172,(R Z3017 u114 114),(R u95 (R u87 Z1166 87) 95)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1547 u93 93) u96 96),Z2358,Z3574⟩,⟨Z603,(R Z1877 u33 33),Z2647,Z3794⟩,⟨(R u87 Z962 87),Z2051,(R Z2883 u55 55),Z3949⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2224,(R (R Z3122 u123 123) u128 128),(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R u98 Z1739 98),Z2380,Z3633⟩,⟨Z651,(R u34 Z1906 34),Z2693,Z3835⟩,⟨(R u82 Z1012 82),Z2091,(R (R Z2935 u59 59) u61 61),Z4113⟩,⟨(R u82 Z1329 82),Z2254,(R Z3229 u128 128),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1789,Z2459,Z3696⟩,⟨(R u15 Z725 15),Z1958,(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z2978,Z4138⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2275,Z3323,(R u32 (R u27 Z1401 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1500,Z2333,Z3493⟩,⟨(R u27 (R u15 Z531 15) 27),(R u98 Z1839 98),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R (R (R Z827 u72 72) u79 79) u96 96),Z2016,Z2795,(R (R Z3916 u8 8) u72 72)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2193 u59 59),Z3087,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1617 32),Z2363,Z3591⟩,⟨Z615,Z1886,Z2655,Z3805⟩,⟨(R u18 Z974 18),(R Z2060 u72 72),Z2901,Z3956⟩,⟨Z1288,Z2230,Z3196,Z1288⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z1752,(R u63 Z2390 63),Z3642⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1917 34),Z2700,Z3841⟩,⟨(R u29 Z1043 29),Z2102,Z2958,Z4120⟩,⟨(R u27 Z1343 27),Z2258,(R u63 Z3267 63),(R u27 Z1343 27)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1794 u97 97),(R (R Z2482 u111 111) u128 128),Z3716⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1979 u55 55),Z2761,Z3881⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),Z2992,Z4155⟩,⟨(R u32 Z1412 32),(R Z2297 u61 61),Z3333,(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1442 u91 91) u96 96),Z2320,Z3385⟩,⟨(R Z510 u66 66),(R u34 Z1801 34),Z2488,Z3724⟩,⟨(R u32 (R u15 Z780 15) 32),Z1985,(R Z2776 u50 50),Z3886⟩,⟨Z1126,(R u98 Z2157 98),Z3003,Z4161⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1507 29),Z2343,Z3505⟩,⟨(R (R Z563 u79 79) u91 91),Z1855,Z2624,Z3769⟩,⟨(R u82 Z910 82),(R Z2033 u8 8),(R Z2805 u114 114),Z3930⟩,⟨(R u87 Z1212 87),Z2211,(R Z3096 u59 59),(R u87 Z1212 87)⟩⟩,⟨⟨(R u65 Z233 65),(R u32 (R Z1629 u31 31) 32),Z2369,Z3615⟩,⟨(R u15 Z622 15),Z1894,Z2678,Z3816⟩,⟨(R u82 Z997 82),Z2076,(R (R Z2910 u119 119) u128 128),Z4104⟩,⟨(R u18 Z1306 18),Z2240,Z3220,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1769 u33 33),(R u63 Z2399 63),Z3665⟩,⟨Z703,(R u98 Z1942 98),Z2732,Z3854⟩,⟨Z1076,(R Z2112 u97 97),Z2965,Z4128⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2266,(R u63 Z3272 63),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u29 Z1453 29),(R (R Z2326 u111 111) u125 125),Z3462⟩,⟨(R u27 (R u15 Z518 15) 27),(R u34 Z1813 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3738⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z2006 u111 111),Z2782,(R (R Z3907 u8 8) u72 72)⟩,⟨(R u95 (R u87 Z1160 87) 95),(R u98 Z2163 98),(R Z3013 u114 114),Z4165⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u32 Z1515 32),Z2355,Z3525⟩,⟨Z590,Z1872,(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨(R u27 Z937 27),Z2042,Z2878,Z3936⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R Z2221 u111 111) u123 123),(R (R Z3119 u123 123) u128 128),(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z244,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2375,Z3619⟩,⟨(R u29 (R u15 Z632 15) 29),(R Z1901 u97 97),Z2682,Z3829⟩,⟨(R u82 Z1009 82),(R Z2086 u33 33),Z2922,Z4110⟩,⟨(R u82 Z1323 82),Z2250,(R (R Z3226 u125 125) u128 128),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1779,Z2446,Z3688⟩,⟨Z721,(R u98 Z1949 98),(R (R Z2747 u119 119) u125 125),Z3866⟩,⟨(R u18 Z1087 18),Z2117,Z2971,Z4135⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2270,Z3318,(R u32 (R u27 Z1395 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2330,Z3488⟩,⟨(R u15 Z525 15),(R u98 Z1828 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3749⟩,⟨(R u32 Z796 32),Z2011,Z2789,(R (R Z3913 u8 8) u72 72)⟩,⟨(R u87 Z1167 87),Z2174,Z3071,(R u87 Z1167 87)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1548 u93 93) u96 96),Z2359,Z3575⟩,⟨Z612,Z1880,Z2652,Z3799⟩,⟨(R (R Z967 u81 81) u91 91),Z2054,(R Z2884 u55 55),Z3951⟩,⟨(R u29 Z1254 29),Z2226,(R Z3123 u128 128),(R u29 Z1254 29)⟩⟩,⟨⟨Z300,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2381,Z3635⟩,⟨Z653,(R u34 Z1910 34),(R Z2696 u114 114),Z3837⟩,⟨Z1021,Z2093,(R (R Z2938 u59 59) u61 61),Z4114⟩,⟨(R u82 Z1332 82),Z2255,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1790,Z2460,Z3697⟩,⟨(R u15 Z729 15),Z1962,(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),(R Z2989 u50 50),Z4139⟩,⟨(R u27 Z1403 27),Z2276,Z3325,(R u27 Z1403 27)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 (R u29 Z1501 29) 32),Z2335,Z3495⟩,⟨Z542,(R u98 Z1840 98),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R (R (R Z828 u72 72) u79 79) u96 96),Z2017,Z2799,(R (R Z3917 u8 8) u72 72)⟩,⟨Z1182,(R Z2195 u59 59),Z3091,Z1182⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1618 32),Z2364,Z3595⟩,⟨Z616,Z1887,Z2656,Z3806⟩,⟨(R u18 Z981 18),(R Z2063 u72 72),Z2904,Z3957⟩,⟨(R u18 Z1297 18),Z2231,(R Z3198 u61 61),(R u18 Z1297 18)⟩⟩,⟨⟨(R u87 Z342 87),Z1753,(R u63 (R u15 Z2392 15) 63),Z3644⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z1922 34),(R (R Z2721 u55 55) u61 61),Z3842⟩,⟨(R (R Z1046 u17 17) u23 23),Z2103,(R (R Z2959 u123 123) u125 125),Z4122⟩,⟨(R u27 Z1344 27),Z2259,(R u63 (R u32 Z3268 32) 63),(R u27 Z1344 27)⟩⟩,⟨⟨Z471,(R Z1795 u97 97),(R Z2483 u111 111),Z3718⟩,⟨(R (R u15 Z749 15) u31 31),Z1980,Z2762,Z3882⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z2994,Z4156⟩,⟨(R u32 Z1413 32),(R Z2299 u61 61),Z3335,(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1443 u91 91) u96 96),(R (R Z2323 u111 111) u125 125),Z3437⟩,⟨Z512,(R u34 Z1802 34),Z2499,Z3726⟩,⟨(R u15 Z781 15),Z1988,(R Z2778 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u87 Z1156 87),(R u98 Z2158 98),Z3004,Z4162⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1509 29),Z2345,Z3517⟩,⟨(R (R Z564 u79 79) u91 91),Z1866,Z2630,Z3771⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2034 u8 8),Z2859,Z3931⟩,⟨(R u87 Z1215 87),(R (R Z2217 u111 111) u123 123),Z3111,(R u87 Z1215 87)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 (R Z1630 u31 31) 32),Z2370,Z3616⟩,⟨(R u29 Z628 29),Z1898,Z2679,Z3817⟩,⟨(R u82 Z998 82),Z2077,(R Z2911 u128 128),Z4105⟩,⟨(R u82 Z1316 82),Z2241,Z3223,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1770 u33 33),(R u63 (R u15 Z2401 15) 63),Z3670⟩,⟨Z718,(R u98 Z1943 98),Z2733,Z3858⟩,⟨(R u18 Z1077 18),(R Z2114 u97 97),Z2966,Z4129⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2267,(R u63 (R u32 Z3273 32) 63),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u29 Z1455 29),(R Z2327 u125 125),Z3463⟩,⟨(R u15 Z519 15),Z1824,Z2525,Z3739⟩,⟨(R u32 Z789 32),(R (R Z2008 u111 111) u119 119),Z2783,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u87 Z1161 87),Z2166,(R Z3015 u114 114),Z4166⟩⟩,⟨⟨Z194,Z1545,Z2356,Z3546⟩,⟨Z594,(R Z1874 u33 33),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R (R Z940 u17 17) u23 23),Z2043,(R Z2880 u55 55),Z3938⟩,⟨(R u29 Z1242 29),(R (R Z2222 u111 111) u123 123),(R (R Z3120 u123 123) u128 128),(R u29 Z1242 29)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u98 Z1735 98),Z2376,Z3620⟩,⟨(R u15 Z633 15),(R Z1903 u97 97),Z2690,Z3830⟩,⟨(R u82 Z1010 82),(R Z2088 u33 33),(R (R Z2933 u59 59) u61 61),Z4111⟩,⟨(R u82 Z1325 82),Z2252,(R (R Z3227 u125 125) u128 128),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1780,Z2456,Z3689⟩,⟨Z722,(R u98 Z1950 98),(R (R Z2748 u119 119) u125 125),Z3868⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z2972,Z4136⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2271,Z3319,(R u32 (R u27 Z1399 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2331,Z3489⟩,⟨(R u27 (R u15 Z529 15) 27),(R u98 Z1836 98),Z2594,Z3756⟩,⟨Z816,Z2013,Z2793,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u95 (R u87 Z1169 87) 95),Z2179,Z3085,(R u95 (R u87 Z1169 87) 95)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1549 u93 93) u96 96),Z2361,Z3579⟩,⟨Z613,Z1881,Z2653,Z3800⟩,⟨(R u18 Z971 18),Z2058,Z2897,Z3952⟩,⟨Z1271,Z2228,Z3177,Z1271⟩⟩,⟨⟨(R u15 Z315 15),Z1746,(R u63 Z2385 63),Z3639⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1911 34),(R Z2697 u114 114),Z3839⟩,⟨Z1023,Z2096,Z2946,Z4115⟩,⟨(R u82 Z1334 82),Z2256,(R u63 Z3265 63),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1791,Z2472,Z3703⟩,⟨(R u15 Z735 15),Z1965,Z2753,Z3879⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),(R Z2990 u50 50),Z4140⟩,⟨(R u27 Z1404 27),Z2281,Z3327,(R u27 Z1404 27)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 (R u29 Z1502 29) 32),Z2337,Z3496⟩,⟨Z547,(R u98 Z1841 98),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2019,(R Z2800 u114 114),Z3918⟩,⟨(R u32 Z1197 32),(R Z2196 u59 59),(R Z3092 u59 59),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1620 32),Z2365,Z3596⟩,⟨Z617,Z1888,(R Z2670 u50 50),Z3809⟩,⟨(R u18 Z982 18),Z2064,(R (R Z2906 u119 119) u128 128),Z3959⟩,⟨(R u18 Z1299 18),Z2233,(R Z3199 u61 61),(R u18 Z1299 18)⟩⟩,⟨⟨(R u87 Z345 87),Z1754,(R u63 Z2394 63),Z3651⟩,⟨Z671,(R u98 Z1932 98),(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨(R u87 Z1053 87),Z2106,(R (R Z2960 u123 123) u125 125),Z4123⟩,⟨(R u27 Z1349 27),Z2261,(R u63 Z3269 63),(R u27 Z1349 27)⟩⟩,⟨⟨Z472,(R Z1796 u97 97),(R (R Z2484 u111 111) u128 128),Z3719⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1982 u55 55),Z2767,Z3883⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z2995,Z4157⟩,⟨Z1436,(R Z2300 u61 61),Z3337,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1445 u91 91) u96 96),(R Z2324 u111 111),Z3451⟩,⟨(R u15 Z513 15),(R u34 Z1810 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u32 (R u15 Z783 15) 32),Z1991,(R Z2779 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨(R u95 (R u87 Z1157 87) 95),(R u98 Z2160 98),Z3007,Z4163⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1510 29),Z2351,Z3521⟩,⟨Z579,Z1867,Z2636,Z3773⟩,⟨Z917,Z2039,Z2872,Z3934⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2219 u111 111) u123 123),Z3112,(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R Z1631 u31 31) 32),Z2371,Z3617⟩,⟨(R u29 (R u15 Z630 15) 29),(R Z1899 u97 97),Z2680,Z3823⟩,⟨(R u82 Z1000 82),Z2080,Z2912,Z4108⟩,⟨(R u82 Z1319 82),Z2242,(R (R Z3224 u125 125) u128 128),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1777,(R u63 (R u15 Z2402 15) 63),Z3680⟩,⟨Z719,(R u98 Z1944 98),Z2736,Z3860⟩,⟨(R u18 Z1081 18),(R Z2115 u97 97),Z2968,Z4131⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2268,(R u63 (R u32 Z3274 32) 63),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u29 Z1464 29),(R (R Z2328 u111 111) u125 125),Z3465⟩,⟨(R u27 Z522 27),(R u98 Z1826 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3741⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),Z2787,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2170,(R Z3016 u114 114),Z4167⟩⟩,⟨⟨(R u1 Z205 1),Z1546,Z2357,Z3572⟩,⟨Z597,(R Z1875 u33 33),(R (R Z2646 u119 119) u123 123),Z3793⟩,⟨(R u87 Z950 87),Z2045,(R Z2881 u55 55),Z3939⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2223,(R Z3121 u123 123),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 Z1736 98),Z2377,Z3632⟩,⟨(R u29 (R u15 Z634 15) 29),Z1905,Z2691,Z3833⟩,⟨(R u82 Z1011 82),(R Z2089 u33 33),(R (R Z2934 u59 59) u61 61),Z4112⟩,⟨(R u82 Z1328 82),Z2253,(R Z3228 u125 125),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1781,Z2458,Z3691⟩,⟨Z723,Z1955,(R Z2749 u119 119),Z3873⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z2977,Z4137⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2273,Z3321,(R u32 (R u27 Z1400 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2332,Z3491⟩,⟨(R u15 Z530 15),(R u98 Z1837 98),Z2598,Z3758⟩,⟨(R (R (R Z824 u72 72) u79 79) u96 96),Z2014,Z2794,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u95 (R u87 Z1172 87) 95),(R Z2191 u59 59),Z3086,(R u95 (R u87 Z1172 87) 95)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1550 u93 93) u96 96),Z2362,Z3589⟩,⟨Z614,Z1882,Z2654,Z3803⟩,⟨(R u18 Z972 18),(R Z2059 u72 72),Z2898,Z3955⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2229,Z3194,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u15 Z318 15),Z1751,(R u63 Z2388 63),Z3641⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1916 34),(R Z2699 u114 114),Z3840⟩,⟨(R u29 Z1032 29),Z2100,Z2948,Z4118⟩,⟨Z1337,Z2257,(R u63 Z3266 63),Z1337⟩⟩,⟨⟨(R u65 Z450 65),Z1792,Z2479,Z3706⟩,⟨(R (R u15 Z747 15) u31 31),Z1971,Z2755,Z3880⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R Z2991 u50 50),Z4154⟩,⟨(R u32 Z1407 32),Z2283,Z3328,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R u29 Z1503 29) 32),Z2339,Z3498⟩,⟨(R (R Z559 u79 79) u91 91),Z1852,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨(R u82 Z906 82),Z2025,(R Z2802 u114 114),Z3928⟩,⟨(R u32 Z1200 32),Z2198,(R Z3093 u59 59),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1623 32),Z2367,Z3613⟩,⟨Z618,Z1892,(R Z2671 u50 50),Z3810⟩,⟨(R u18 Z983 18),Z2065,(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨(R u18 Z1303 18),Z2235,(R Z3200 u61 61),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1763,(R u63 Z2396 63),Z3652⟩,⟨Z694,(R u98 Z1936 98),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨(R u87 Z1065 87),Z2109,(R (R Z2961 u123 123) u125 125),Z4124⟩,⟨(R u27 Z1355 27),Z2262,(R u63 Z3270 63),(R u27 Z1355 27)⟩⟩,⟨⟨Z486,Z1799,(R (R Z2485 u111 111) u128 128),Z3721⟩,⟨Z777,(R Z1983 u55 55),Z2768,Z3884⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z2997,Z4158⟩,⟨Z1440,(R Z2302 u61 61),Z3339,Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
