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
private def s2574519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416622121) (lf 188022327492630) (lf 3178789)) (node (lf 14161207443) (lf 136902151184565) (lf 139103322218701) (lf 3228003)) (node (lf 120409073885339) (lf 869298094524989600) (lf 1062978719843958954) (lf 86871887822876)) (node (lf 3288670247) (lf 15906611405) (lf 136905641320661) (lf 123159127523406))) (node (node (lf 13355835527) (lf 11289920815357093109778) (lf 16711868569) (lf 3359031)) (node (lf 47832447000599) (lf 12685107355) (lf 193520556703776) (lf 3309941)) (node (lf 17044242358287) (lf 127007486173319) (lf 925803) (lf 113260301500446)) (node (lf 10994736874783114616842) (lf 114363102445710) (lf 1693419988130267192) (lf 128657893703776))) (node (node (lf 11476787339) (lf 12685090997) (lf 1558295504352788506) (lf 3547567)) (node (lf 6715326495144419672198) (lf 139100906021045) (lf 127008828350631) (lf 3383707)) (node (lf 35736342732825) (lf 15638077641) (lf 7584161841) (lf 102266795671606)) (node (lf 7315234829) (lf 1728595) (lf 139104597410012) (lf 7315234829))) (node (node (lf 113811198697607) (lf 828762948696850582) (lf 68725987057749) (lf 3539287)) (node (lf 32437673631771) (lf 1532087) (lf 132506789159081) (lf 2031736)) (node (lf 1482925) (lf 981897982156300426) (lf 1666395641519685682) (lf 126456320278586)) (node (lf 3154468903) (lf 1089990970954113170) (lf 3383707) (lf 3154468903)))) (node (node (node (lf 9799024774) (lf 11216124826914795126824) (lf 14430134423) (lf 3309861)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 139103053652125) (lf 3309929)) (node (lf 120409073868939) (lf 1745097) (lf 139104396091627) (lf 113260167282716)) (node (lf 3288670217) (lf 5436465223) (lf 134706483601589) (lf 133054732320846))) (node (node (lf 109962438189190) (lf 133602945163411) (lf 16711950537) (lf 3522871)) (node (lf 47830836371463) (lf 1548349) (lf 1859683) (lf 3408249)) (node (lf 1288046537603203086) (lf 1035945575462789254) (lf 876647) (lf 126454441230366)) (node (lf 129205167055019) (lf 62127843434569) (lf 16712114409) (lf 128658296356966))) (node (node (lf 13624500363) (lf 9002857885867424759956) (lf 120960977617098) (lf 3260741)) (node (lf 7896026205551489900678) (lf 139101174472885) (lf 127558852591782) (lf 1425454)) (node (lf 123705863954589) (lf 58829979639883) (lf 132507057660081) (lf 119858981978166)) (node (lf 15906218155) (lf 120410953392339) (lf 1139544861982818492) (lf 15906218155))) (node (node (lf 1812111379) (lf 35737953558569) (lf 105181121517887267174711324) (lf 3490139)) (node (lf 50029859659795) (lf 1499295) (lf 1925227) (lf 100065759117336)) (node (lf 30239724199943) (lf 5436448843) (lf 134156727894194) (lf 138550948364346)) (node (lf 11879702699) (lf 6241820693) (lf 3375385) (lf 11879702699)))) (node (node (node (lf 2617368583) (lf 132504104607917) (lf 15101255893) (lf 3309863)) (node (lf 86321931657363) (lf 33539064487979) (lf 9298167940976811278492) (lf 3211631)) (node (lf 85837127663781805736280076) (lf 56630151028807) (lf 139104127639725) (lf 128653330300956)) (node (lf 15637749927) (lf 5302181903) (lf 139104664330421) (lf 126458199326806))) (node (node (lf 2885902347) (lf 1482805) (lf 1117015867253227720) (lf 3506491)) (node (lf 118207768879251) (lf 68723839311931) (lf 16242229475) (lf 3539321)) (node (lf 720663361889681550) (lf 7047094345) (lf 843823) (lf 138549069316126)) (node (lf 1053944578930204810) (lf 123709085573321) (lf 68727329235005) (lf 131957099724906))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 990912328639266970) (lf 3342663)) (node (lf 10330428900450345598996) (lf 139100905971869) (lf 13282160193960348811304) (lf 1687630)) (node (lf 123708011454621) (lf 113813212455051) (lf 1085497268139327664) (lf 131953610063926)) (node (lf 12684992653) (lf 133604958691475) (lf 3260675) (lf 12684992653))) (node (node (lf 5570224147) (lf 66524279136281) (lf 123709890977949) (lf 3375457)) (node (lf 85232590957988797898440714) (lf 35738222010417) (lf 7181459499) (lf 117657945423896)) (node (lf 127005875314855) (lf 7315628109) (lf 68727597867123) (lf 123158187999296)) (node (lf 11879702671) (lf 16443416787) (lf 3244315) (lf 11879702671)))) (node (node (node (lf 4765048839) (lf 1466419) (lf 16711950551) (lf 3211569)) (node (lf 1237015) (lf 1414163272302936090) (lf 193520556802128) (lf 3391859)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 132507057627309) (lf 95668115193886)) (node (lf 15637749897) (lf 114912858267791) (lf 1135041812513849524) (lf 131956025983066))) (node (node (lf 10403029131) (lf 12416622771) (lf 1794139) (lf 3408193)) (node (lf 118207768879239) (lf 68723570860061) (lf 6913024071) (lf 3391869)) (node (lf 53328528793629) (lf 14027399367) (lf 7584194665) (lf 126455514972206)) (node (lf 7315234859) (lf 132506252353737) (lf 1711436585126035516) (lf 138554572243056))) (node (node (lf 9961593105863866925062) (lf 12416639143) (lf 53332555817037) (lf 3359063)) (node (lf 12416393365) (lf 1581243) (lf 136904835915977) (lf 1884262)) (node (lf 434221) (lf 129207314800843) (lf 1990771) (lf 113262180548666)) (node (lf 26941189349415) (lf 133605361344659) (lf 3350935) (lf 26941189349415))) (node (node (lf 12013707411) (lf 136901614297269) (lf 121510733389981) (lf 3514795)) (node (lf 102814874558611) (lf 1441187618644951072) (lf 129758144512202) (lf 128653061865496)) (node (lf 127005875298439) (lf 13758980237) (lf 13724918087124272185396) (lf 136352327729216)) (node (lf 11745419407) (lf 1745045) (lf 3408159) (lf 11745419407))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 188022327394326) (lf 3195173)) (node (lf 12013756563) (lf 136901614280857) (lf 123709890863261) (lf 3309923)) (node (lf 120407194820755) (lf 630857) (lf 129207784521898) (lf 100066027552796)) (node (lf 3825541159) (lf 15906480269) (lf 136905641320629) (lf 126457662455886))) (node (node (lf 11208417415) (lf 133602945179827) (lf 16711950549) (lf 3408183)) (node (lf 30238650327059) (lf 103916399648939) (lf 15101305041) (lf 3342709)) (node (lf 1288047087694594070) (lf 127008023044231) (lf 925799) (lf 117658348077086)) (node (lf 129204361732267) (lf 113813011087502) (lf 206716307144760) (lf 131956428636256))) (node (node (lf 13624270987) (lf 12416622741) (lf 121510733439179) (lf 3178821)) (node (lf 7895918115861830975622) (lf 139100906021037) (lf 127558852821190) (lf 1245208)) (node (lf 53328528777241) (lf 1908937) (lf 7583965233) (lf 105565330604086)) (node (lf 11879686315) (lf 63227757764691) (lf 139104597409980) (lf 11879686315))) (node (node (lf 113811198828687) (lf 1515577) (lf 53332555767837) (lf 3359067)) (node (lf 50029859676187) (lf 1532079) (lf 1080992019110232232) (lf 2064508)) (node (lf 12081004712) (lf 1053955576194228362) (lf 1666395090623021106) (lf 128655343566906)) (node (lf 3154468879) (lf 1744981) (lf 3244303) (lf 3154468879)))) (node (node (node (lf 1006706695) (lf 132503030849709) (lf 14430036119) (lf 3326245)) (node (lf 29139004497941) (lf 7084382990303170461848) (lf 9298167940976811344076) (lf 3178861)) (node (lf 6862900449933387776138) (lf 1745101) (lf 132507057873101) (lf 119857237147676)) (node (lf 7046832169) (lf 5436465167) (lf 139104933028053) (lf 136353267253326))) (node (node (lf 1812062219) (lf 133603213598867) (lf 15101141145) (lf 3359035)) (node (lf 47832447049751) (lf 35738222026805) (lf 194620672491619) (lf 3424633)) (node (lf 10805829775) (lf 1646665) (lf 876623) (lf 128653464518686)) (node (lf 129204361715851) (lf 62128917192783) (lf 136905641238713) (lf 131956831289446))) (node (node (lf 95118293049483) (lf 1499191) (lf 990912328639266970) (lf 3293509)) (node (lf 7896026205551422750854) (lf 106115557073053) (lf 127008761233574) (lf 1490998)) (node (lf 123705863954585) (lf 12175328513094859710474) (lf 132506789224625) (lf 123157516910646)) (node (lf 12685025453) (lf 133605092925651) (lf 3162371) (lf 12685025453))) (node (node (lf 3422724115) (lf 35737953558553) (lf 123709890978005) (lf 3539291)) (node (lf 32437673615371) (lf 1433759) (lf 7315742795) (lf 102264782405656)) (node (lf 56628540203047) (lf 6241755211) (lf 134156727763122) (lf 113262583201856)) (node (lf 97318524510351) (lf 7852433429) (lf 3424537) (lf 97318524510351)))) (node (node (node (lf 4764852231) (lf 132504104607913) (lf 16711868629) (lf 3326247)) (node (lf 99516339626131) (lf 33539064487963) (lf 9298154428528259072156) (lf 3244399)) (node (lf 6936696433977169445004) (lf 43435608825863) (lf 130307900154029) (lf 131951865233436)) (node (lf 12416589993) (lf 12322785372643846045710) (lf 1135043461982863572) (lf 123159932829786))) (node (node (lf 5033385995) (lf 7852171315) (lf 1008923978503880856) (lf 3522875)) (node (lf 87421443301511) (lf 68723570860085) (lf 16242262243) (lf 3187075)) (node (lf 1318945) (lf 5436416009) (lf 647215) (lf 100067235512366)) (node (lf 1417261) (lf 132505178595529) (lf 1711436585663037532) (lf 136355146301546))) (node (node (lf 43432789794827) (lf 1396146674501730326) (lf 120410617757850) (lf 3375433)) (node (lf 10330428900450345598984) (lf 139100905906333) (lf 136905372803303) (lf 1753174)) (node (lf 123708011454617) (lf 129207314784459) (lf 132506990543024) (lf 136351656640566)) (node (lf 15906349229) (lf 133605361377491) (lf 3285391) (lf 15906349229))) (node (node (lf 3422773267) (lf 66524816023605) (lf 139103053766869) (lf 3408225)) (node (lf 87421711769747) (lf 1441187618913452080) (lf 7181262891) (lf 119856968712216)) (node (lf 127004935774343) (lf 14027432139) (lf 66528306159701) (lf 126456722931776)) (node (lf 11745452199) (lf 14295916693) (lf 3375389) (lf 11745452199)))) (node (node (node (lf 11208302727) (lf 63225878470707) (lf 15101255833) (lf 3162419)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 1585320401323032608) (lf 3424627)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 1080994218401956012) (lf 100066161770526)) (node (lf 1400875) (lf 113813078204559) (lf 1135043461982617780) (lf 136354072559706))) (node (node (lf 11476770955) (lf 12685058227) (lf 1558296054712647754) (lf 3440961)) (node (lf 118208171532435) (lf 68723839311925) (lf 6912794663) (lf 3416479)) (node (lf 35736342749209) (lf 1646791) (lf 7584194641) (lf 128654538260526)) (node (lf 4094042157) (lf 1008921229322191048) (lf 139104664527037) (lf 138555109113976))) (node (node (lf 113810124955787) (lf 12282388647) (lf 68725987057755) (lf 3408215)) (node (lf 12416458905) (lf 1581239) (lf 136904835915945) (lf 1917034)) (node (lf 160532187676712) (lf 120410416439435) (lf 64329148424243) (lf 117660227125306)) (node (lf 3288719403) (lf 981902380739747986) (lf 3449251) (lf 3288719403))) (node (node (lf 14161191059) (lf 136901614297257) (lf 139103053766813) (lf 3539297)) (node (lf 120407060603027) (lf 12953559201) (lf 129758144512170) (lf 131951596797976)) (node (lf 819750800968704134) (lf 14832771277) (lf 13724936101522781667380) (lf 138551351017536)) (node (lf 792729753094504590) (lf 16443482325) (lf 3440927) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 1540278906820018198) (lf 3227941)) (node (lf 14161240211) (lf 106115288604825) (lf 139103322218653) (lf 3342691)) (node (lf 120407194820747) (lf 178126521466952) (lf 1941613) (lf 102265050841116)) (node (lf 7046766631) (lf 1695823) (lf 139104664576213) (lf 128656685744206))) (node (node (lf 13355901063) (lf 133603213615283) (lf 15101239449) (lf 3424567)) (node (lf 47830836371475) (lf 12550824107) (lf 15101206689) (lf 3252619)) (node (lf 1288047087694594062) (lf 963883583378350214) (lf 925775) (lf 119857371365406)) (node (lf 129205167038635) (lf 1712209) (lf 206716307046456) (lf 136354475212896))) (node (node (lf 11476885643) (lf 16443187381) (lf 121510733439131) (lf 3195205)) (node (lf 7896026205551489900690) (lf 139100906021021) (lf 127558852821158) (lf 1277980)) (node (lf 53330676293661) (lf 1646729) (lf 132507057856721) (lf 113261912113206)) (node (lf 12684992683) (lf 63228026216531) (lf 139104597278908) (lf 12684992683))) (node (node (lf 783713206178758790) (lf 35737953558581) (lf 68725987057741) (lf 3391835)) (node (lf 50031738724379) (lf 1532063) (lf 1117020816129196200) (lf 85772107743256)) (node (lf 1368103) (lf 1053962173263995018) (lf 134706483716275) (lf 131953878499386)) (node (lf 3154436111) (lf 6241820755) (lf 3178773) (lf 3154436111)))) (node (node (node (lf 2617319431) (lf 132503030849705) (lf 118211661586583) (lf 3162407)) (node (lf 46731190542357) (lf 9150449853405433594024) (lf 8265136760400524181660) (lf 3244397)) (node (lf 8043618172539877081226) (lf 14228750536) (lf 132507057873069) (lf 123155772080156)) (node (lf 11879653543) (lf 5302214727) (lf 139104933028021) (lf 138552290541646))) (node (node (lf 2885804043) (lf 837769598330101906) (lf 16711950489) (lf 3391803)) (node (lf 87421443301523) (lf 35738222026797) (lf 133606435250403) (lf 3449251)) (node (lf 87421577519247) (lf 5436416071) (lf 876591) (lf 131951999451166)) (node (lf 129205167022219) (lf 123709085573325) (lf 136905574121656) (lf 136354877866086))) (node (node (lf 112710479093899) (lf 31339772796951) (lf 120960977617050) (lf 3342661)) (node (lf 1253401) (lf 139101174472877) (lf 1908841) (lf 1523770)) (node (lf 106113677893785) (lf 120410416455883) (lf 132506990739664) (lf 126456051843126)) (node (lf 11879686285) (lf 133605361361107) (lf 3187075) (lf 11879686285))) (node (node (lf 1812127763) (lf 66524816023607) (lf 123709890977997) (lf 3244381)) (node (lf 50029859659787) (lf 864793395251757214) (lf 7315742763) (lf 105563317338136)) (node (lf 10847144907794660253702) (lf 7315497035) (lf 133605831098546) (lf 117660629778496)) (node (lf 11879702695) (lf 1745107) (lf 3490073) (lf 11879702695)))) (node (node (node (lf 2617434119) (lf 864788446912544936) (lf 14430150809) (lf 3244331)) (node (lf 99516339658901) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3285391)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 139104396091597) (lf 136349911810076)) (node (lf 15637815465) (lf 114912858300615) (lf 1135043461982863540) (lf 126458467762266))) (node (node (lf 5033517067) (lf 7852204085) (lf 1117010369560772760) (lf 3350935)) (node (lf 118208171548823) (lf 33539064438813) (lf 1892455) (lf 3219847)) (node (lf 18144022470681) (lf 7047028745) (lf 13503521123394619293742) (lf 105564793733166)) (node (lf 3288703019) (lf 132506252353743) (lf 1711436585663037500) (lf 138554169589866))) (node (node (lf 43432789794823) (lf 1396146124410372118) (lf 1810525) (lf 3342667)) (node (lf 101715094462613) (lf 7084401006900703232156) (lf 132506789404873) (lf 1785946)) (node (lf 864779649745649816) (lf 120410282221707) (lf 132506722107568) (lf 138550679928886)) (node (lf 8707709976289488486540) (lf 120410953375891) (lf 3293443) (lf 8707709976289488486540))) (node (node (lf 5570256915) (lf 66524816023593) (lf 121510733455517) (lf 3440993)) (node (lf 87421711769739) (lf 1441187618913452064) (lf 130307900334283) (lf 123155503644696)) (node (lf 127005875364007) (lf 14832738507) (lf 68727329415221) (lf 128655746220096)) (node (lf 96218744414351) (lf 1810645) (lf 3391773) (lf 96218744414351)))) (node (node (node (lf 10134610055) (lf 63225610002451) (lf 16711868617) (lf 3277107)) (node (lf 30238650343447) (lf 12685107379) (lf 193520556802080) (lf 3506547)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 1135037413930401964) (lf 102265185058846)) (node (lf 58827831894059) (lf 114363102478534) (lf 2039929) (lf 138553095848026))) (node (node (lf 13624254603) (lf 12148170901) (lf 1558296054712647706) (lf 3506497)) (node (lf 118209782145171) (lf 68723839311917) (lf 128108608643271) (lf 3441021)) (node (lf 53328528793625) (lf 15638012103) (lf 7584194609) (lf 131953073193006)) (node (lf 7315267629) (lf 1080978823360118984) (lf 139104664395965) (lf 7315267629))) (node (node (lf 113811198697611) (lf 12282388631) (lf 53332555816989) (lf 3424599)) (node (lf 6789122479188201341064) (lf 1581231) (lf 136905372803273) (lf 1966192)) (node (lf 1417385) (lf 129206509461643) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 3288719399) (lf 1089988771796639890) (lf 3514795) (lf 3288719399))) (node (node (lf 10403111059) (lf 136901614297241) (lf 139103322218709) (lf 3162467)) (node (lf 102814874558603) (lf 12953526449) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 1035927981128999046) (lf 15906513101) (lf 13724936103172250435636) (lf 117661569302606)) (node (lf 1450033) (lf 1761367) (lf 3490079) (lf 1450033))))) (node (node (node (node (lf 1204363) (lf 62126769446953) (lf 14430134471) (lf 3260709)) (node (lf 14161436819) (lf 136902151184553) (lf 139103053717661) (lf 3211625)) (node (lf 120409073868947) (lf 1679561) (lf 13429734148749316948012) (lf 105563585773596)) (node (lf 3825606697) (lf 5436465227) (lf 139104664576181) (lf 131955220676686))) (node (node (lf 13356032135) (lf 133602810945683) (lf 16711852185) (lf 3506487)) (node (lf 30238650327047) (lf 12550824091) (lf 123709823778976) (lf 3375481)) (node (lf 1288047087694561294) (lf 1035941177416278150) (lf 925743) (lf 123155906297886)) (node (lf 129204227498123) (lf 53331750412361) (lf 1693419988130267192) (lf 138553498501216))) (node (node (lf 13624369291) (lf 16443220149) (lf 120410684874907) (lf 3227973)) (node (lf 7896026202252887867526) (lf 106115557138589) (lf 1044962122311188646) (lf 1294366)) (node (lf 53330676293657) (lf 1663051) (lf 132507057856689) (lf 117659958689846)) (node (lf 11611234445) (lf 63227757748243) (lf 139104060407996) (lf 11611234445))) (node (node (lf 1204243) (lf 66524279136309) (lf 68725987057693) (lf 3440987)) (node (lf 32437673615379) (lf 1499311) (lf 1117024664621220008) (lf 86871619387416)) (node (lf 30239724216359) (lf 1679437) (lf 134156727894226) (lf 136351925076026)) (node (lf 97318524510375) (lf 7852433491) (lf 3277077) (lf 97318524510375)))) (node (node (node (lf 1543626759) (lf 132504104607919) (lf 118211594469526) (lf 3211559)) (node (lf 10182981059645553156114) (lf 1531963) (lf 9298167940976811344028) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 139104127639757) (lf 126454307012636)) (node (lf 12416524455) (lf 5302214671) (lf 136905641074869) (lf 119861129461846))) (node (node (lf 5033287691) (lf 1089973376620331187) (lf 16711753881) (lf 3440955)) (node (lf 100615582834835) (lf 35738222026781) (lf 15705358563) (lf 3506553)) (node (lf 10671579279) (lf 4899528713) (lf 843855) (lf 136350046027806)) (node (lf 837765199746654346) (lf 132505178595533) (lf 2072701) (lf 138553901154406))) (node (node (lf 112161729912970) (lf 1396146674501828646) (lf 120960977551514) (lf 3211591)) (node (lf 31337759285257) (lf 139101174472861) (lf 62129454243913) (lf 1572928)) (node (lf 123705863938201) (lf 129206509478091) (lf 132506990739632) (lf 128655075131446)) (node (lf 15906250925) (lf 120410819158163) (lf 3227907) (lf 15906250925))) (node (node (lf 3422740499) (lf 66524279136297) (lf 139103322218715) (lf 3318163)) (node (lf 50031738740763) (lf 1581121) (lf 59930564976683) (lf 113259898847256)) (node (lf 127005338443943) (lf 6241787981) (lf 2007157) (lf 119859653066816)) (node (lf 97318524477583) (lf 14832804051) (lf 3522841) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 1080969475564863656) (lf 15101255881) (lf 3326251)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 1843297) (lf 3359091)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 139104396091565) (lf 138548935098396)) (node (lf 15637881001) (lf 114912858300559) (lf 1117027414004367540) (lf 128657491050586))) (node (node (lf 9597722763) (lf 4094074901) (lf 1117015867118911640) (lf 3375425)) (node (lf 100615582834823) (lf 68723570860077) (lf 7047274535) (lf 3375485)) (node (lf 35736342749213) (lf 12101532530700077023240) (lf 1974385) (lf 123156980039726)) (node (lf 4094009387) (lf 132506252353741) (lf 1711436585662906428) (lf 136355548954736))) (node (node (lf 43433863667727) (lf 12416639155) (lf 53332555817045) (lf 3359055)) (node (lf 10268893333) (lf 9298023808194401697964) (lf 132506789404841) (lf 1835104)) (node (lf 1008911880453079192) (lf 129206375243915) (lf 1085497268139327664) (lf 105565599039546)) (node (lf 1433647) (lf 133605092909203) (lf 3326211) (lf 1433647))) (node (node (lf 10403094675) (lf 66524816023577) (lf 139103053766861) (lf 3490145)) (node (lf 120407194837147) (lf 1441187618913386528) (lf 130307900137643) (lf 126454038577176)) (node (lf 127005338427527) (lf 15906480331) (lf 68727597867061) (lf 131954281152576)) (node (lf 11745452175) (lf 2007253) (lf 3359007) (lf 11745452175)))) (node (node (node (lf 11208351879) (lf 11289920813158069854226) (lf 14430052505) (lf 3309875)) (node (lf 47830836387863) (lf 12685107371) (lf 1585320401323032608) (lf 3539315)) (node (lf 1302559) (lf 118211393151111) (lf 1135039063399170220) (lf 105563719991326)) (node (lf 58827831861259) (lf 114363102478478) (lf 206716307144808) (lf 126458870415456))) (node (node (lf 10403045515) (lf 16443154611) (lf 1558296054712582170) (lf 3522881)) (node (lf 118208171532423) (lf 68723839311901) (lf 128108608413863) (lf 3539325)) (node (lf 53330676293663) (lf 1712329) (lf 7584161873) (lf 136351119769646)) (node (lf 7315365933) (lf 1080987069898653896) (lf 139104127525053) (lf 7315365933))) (node (node (lf 113810124955783) (lf 12282290327) (lf 68725718605853) (lf 3490135)) (node (lf 1269787) (lf 1581215) (lf 136905372803241) (lf 1982578)) (node (lf 1482921) (lf 129207314768011) (lf 1666395641519816754) (lf 123157785346106)) (node (lf 3288719375) (lf 1089990970819895442) (lf 3547567) (lf 3288719375))) (node (node (lf 12013723795) (lf 106115288703129) (lf 123709890928797) (lf 3195235)) (node (lf 120407060603019) (lf 12953460897) (lf 129758144315562) (lf 138548666662936)) (node (lf 1384489) (lf 14027432077) (lf 139104933028083) (lf 119860592590926)) (node (lf 35737416622125) (lf 188022327492678) (lf 3522847) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ef636482030d9d 0x1efe3db85250f15 0x1f0629185250f05 0xc323e1c5230db1) (w 0xe941cf47c5867e 0xe8c19c839e8f8f 0x1eac29387388f93 0x148c298873c8e73)) (q (w 0x1b042fb47398e72 0x48c3e5c6370bef 0x1f3e07781228f9b 0x18fa3e8c04100c9) (w 0x177431e463f8bbe 0x1aaa3e9c5fd05f2 0x1f5e31d87d58d5a 0x1d7a3ecc2f90b42))) (q (q (w 0x12b426147db81de 0x1f7e20f830c8fbb 0x1aac3f0c6ad0ce9 0x1f8e2d184a10d57) (w 0x1d823f2c13f0941 0x19c23f3c79501de 0x1fae09387e98bee 0x18aa3f6c6c10d4d)) (q (w 0x1fb4310462b8d82 0x1fbe1ac84488fdb 0x139a3f8c34109cd 0xdcc3e247f38322) (w 0xc323fac3a10f8b 0x177c2ff47f786a2 0x1fe605587ce8bff 0xabc38947fb827e)))) (q (q (q (w 0x1ffe18783a08ffb 0x200629085290f55 0x4fc401c0ef0249 0x1fd63fa83a2900b) (w 0x1b62403c13f0dad 0x22404c6d3063a 0x1acc30d480b8456 0x56c10f86010c37)) (q (w 0x203e136824e901b 0x166a408c2b105e5 0x2740934813848a 0x8e41164815827a) (w 0x7140e485c28473 0x20663158636902f 0x1dbc3b8846f0ef5 0x2076284854c9037))) (q (q (w 0x1c2c38483590e21 0x20861f687c4903f 0x208e227844d094e 0x15aa412c1750989) (w 0x9fc0b148278afe 0x1ae435d86729053 0xb7c16e87189057 0x17862f086b68e33)) (q (w 0x18f433bc6790ced 0x58a417c49f105b 0x176c31242c98592 0x127a312c2530bb7) (w 0x1aec31c48318fd2 0x3fc00448338d72 0x3f4004483581f6 0x1b0433140f981f2))))) (q (q (q (q (w 0x18c2331c67101fb 0x1aec31648378bba 0x19a241cc5f90c5b 0x20d43ae4837906e) (w 0x3f435b40f981f2 0x20f623d87a69077 0xc3241fc5d90c99 0xc741ce48418762)) (q (w 0x210623688409087 0xc3424083ad094d 0xc32422c42b084a 0x20a2423c48108fa) (w 0xd342274829850a 0x10543ef484988ee 0x212e02d80088fbf 0x1882426c3ad0619))) (q (q (w 0x1f5c2d146218d82 0x21463108636909f 0x86414b485384a6 0x215e2ee862690ab) (w 0x197242cc5fd04a6 0x21762fd885b8d5a 0x1b0432c485f8806 0x17ea430c6a70cb3)) (q (w 0x11dc18648638bb6 0x219e32c867090cb 0x17f235cc6bb0d71 0x6440b145dd8bba) (w 0x1dc413687a48bfb 0x174c30e48698e96 0xc122e9c6070442 0x149439046078c86)))) (q (q (q (w 0x1342436c72d10d7 0x1daa268c5270a62 0x182a437c7770a4a 0x113a2ecc15b0bb2) (w 0x20b417b460b86b6 0x6a60d484fe90e3 0x15a2439c35b0011 0x12b427d48758afe)) (q (w 0x40e081800890ef 0x211a32bc6c10cad 0x1aec33248798772 0x154a43ec65b10f7) (w 0x135c264487f8a2a 0x10c032488182de 0x1122441c3a1073a 0x14bc390488586b6))) (q (q (w 0x14ac39548878e52 0xabc38b48898e42 0xabc387488b8562 0x14cc3b5488d8ec2) (w 0x49a39ac735111f 0x144c27e48918fa6 0x155227ec34f0346 0x1392449c18d0322)) (q (w 0x22562a9854f0682 0x225e29485230f61 0x1d8439480e10e1d 0xcfc1a185549133) (w 0xcfc1b983be9137 0x1cf244ec3a10746 0x1cea39ec7b10a5a 0x1cee39e85270a42)))))) (q (q (q (q (q (w 0x1cf602384ff0965 0x1cdc3d8c52d0f41 0x1e9c22f87928e6f 0x74c27f489f8e1a) (w 0xdf428f48a1838a 0x229601280089147 0x1a6a453c3210741 0x22a6317869b8d5a)) (q (w 0x18dc360c6c10d2d 0xdf428e48ab8abe 0x1552456c5550a9e 0x58414648af89ca) (w 0x64c10a48b182ba 0x22d641982f49167 0x188a45bc3c90619 0x1a5a45cc6990d76))) (q (q (w 0x17c42545e18bc2 0x212e1d283a08d2f 0x58a45dc6b90d51 0x1acc2e548bd8386) (w 0x56c0008601117f 0x230e2b985a29183 0x1a9a34cc6bb0d31 0xfc03248c58d82)) (q (w 0xd1401448c78206 0x1ecc13687748053 0x17342e580009193 0x173619c83288b97) (w 0x1582465c0250741 0x1fb42d248cd8ae2 0x17341cf48cf84a6 0x8340b145cd8746)))) (q (q (q (w 0x234e1f7849491a3 0x2356135826d0df9 0xbd446bc8190531 0x1d9c0ce873e91b3) (w 0x1cfe1358740833b 0x18ca46dc3b30619 0x9c42d145df8bbe 0x237631586b68c67)) (q (w 0x237e02280470a05 0xeea470c3590745 0x238e2a785530682 0x239602080430a05) (w 0x157a473c50909f5 0x23ae2e188e98ade 0x23b62b782a90b89 0x1c7a477c5090b81))) (q (q (w 0x1140d748f184da 0x2196239886491e7 0xf5422948f58892 0xfdc2cb48f7820e) (w 0x11542b785c491f3 0x171c12385c091f7 0x1704123859691fb 0x86c14b48ff8b8e)) (q (w 0x240e11d822c9203 0x146a482c3f107b9 0x13542a649078a92 0x242e0fe85549213) (w 0x1b22486c3fb0b8d 0x15c43c6490f80c6 0x40e081879a9223 0x114a420c46b1081))))) (q (q (q (q (w 0x162c2e2491386b2 0x245e10186dc922b 0x58a48cc59b0ad1 0x246e2e085c7048e) (w 0xc9a48ec2710ef1 0x114a193c40f0676 0xc741d1491f87a6 0x248e18b830c9243)) (q (w 0x1c1a492c46d0619 0xfd418649278572 0x24ae1bd833f1253 0xe72496c063073d) (w 0x58410b492f862e 0x154c0ca84e4842f 0xfdc18649318a9a 0x104420b830c9267))) (q (q (w 0x24de18f840e926b 0xc3249cc4290619 0x11ac492493b8676 0x17140e9851a924b) (w 0x21361d8884c8a37 0x190a49ec3b50739 0x190e1828001117e 0x16f62de82470b35)) (q (w 0x129a45fc3b90619 0xaa42e3493f867e 0x250e1fb85c09283 0x12724a2c33b0649) (w 0xc2c248494790e2 0xd4c227448f891e 0xfec2b3449188ee 0x252e1e6844d1293)))) (q (q (q (w 0xe724a6c01f0011 0x11bc2e2494f86b2 0x254e19d840e92a3 0x12722e9c5d302b5) (w 0xdd422649558fd2 0x27c091495788a6 0x256e26084b092b3 0x13224aec6bb0bf1)) (q (w 0xa624afc3410672 0x11c1b149619072 0x49a4b1c44d0892 0xbd24b2c25110c6) (w 0x213c17a4967857e 0x25a61c0851c909f 0x15524b5c2130a9d 0x219c250496d89a6))) (q (q (w 0x19924b8c40312df 0x10fc3e7866592ba 0x1094186495d81de 0x13342aa442b8856) (w 0xbe42d2897383fa 0x108c49c497584ee 0x22fe1db88be9273 0x15542a681cf12d1)) (q (w 0x25de3f484a092d3 0x103a4bcc0e10245 0x116c21f497b863a 0x11c01f839e92fb) (w 0x198e331849c92ff 0x18d432a4981887a 0x260e000834b0bae 0xd3c4c2c50f09f1))))))) (q (q (q (q (q (q (w 0x215e42b865e930f 0x218c128498984a2 0x263614381629317 0x197632e87e10939) (w 0x48a3f0c9770245 0x131242fc0ab10be 0x26460b8898f89ae 0x12724c9c3a70941)) (q (w 0x7240d749958ce6 0x19363268304932f 0x58c28f8173131d 0x266641985b8931f) (w 0x266e28f81c90a05 0x6ba32fc6790cbd 0x267e116899d800e 0x259e33d863f12cd))) (q (q (w 0xe72314c6410c51 0xe8a4d0c39f0042 0x268e49b831f003a 0x26824d2c2b9052d) (w 0x268419449a7876a 0x1fa409249a9873a 0x2ac09149ab893e 0x192c33786a0935b)) (q (w 0x10022bdc3050af6 0x13124d7c67510b6 0x15a24d8c4db02e2 0xc124d9c5830446) (w 0x9c19246478c8e 0x26de26189b5898a 0x132a4dcc3210995 0x8b23f9c4c30fe6)))) (q (q (q (w 0xd1c4d449bb8546 0x26fe2bf85c0937b 0x11224e0c34f1351 0x16da4e1c35308da) (w 0x88c2b549c58ade 0x9f421949c78b06 0x2726077843e84fb 0x1122325c64b0609)) (q (w 0x8fc2cd49cb86a6 0x184a4e6c5670ada 0x167a309c305107e 0x1a842bc483f8d56) (w 0x19a633c86688af3 0x942350c10908a5 0x11cc2e049cf8156 0x259e4b3849c88e7))) (q (q (w 0x13ec27c804906c1 0x274e23e85c093a3 0x2ac39949d58b0a 0x276623587ee93af) (w 0x17024edc4cd0a9d 0x7140d749dd908e 0x1fc00442a38546 0x278646e85b693bf)) (q (w 0x16f24f1c4d30a99 0x175400045bd87f6 0x175e2eb80008bab 0x22e7c5cf0001) (w 0x18040ad40018ba2 0x1806301815a8ba3 0x56a301c60502b5 0x1914182415b8c12))))) (q (q (q (q (w 0xc1632483048c0b 0x14d219bc653066d 0x1a4429a46098d26 0x17d635d85f48a6b) (w 0x17b22f5c6ad0bd5 0x19042f745ed8cf2 0x1906359867c8bdf 0x19fa306c6b30c19)) (q (w 0x1ad430046458d6a 0x181635a86048c03 0x173a324c6a50d01 0x1a9430145cf8d4a) (w 0x191e35286468c07 0xc12000c6950001 0x19bc2ea43058d2a 0x192e337864a8bab))) (q (q (w 0x175a30bc6350c2d 0xdf448345d78c6a 0x194e022873c8c6b 0x58a337c30f0739) (w 0x8440d746798b06 0x73c0ae88ae8cfb 0x3944d2467f8a3a 0x1a4615782f48d03)) (q (w 0x187a349c3810aa5 0x2184200461f8baa 0xd344d446958b46 0x1ab631482508d4b) (w 0x24c2359c0e31359 0xfbc4a446b58a2a 0x15a41f8856c8d77 0x22be02183648e7b)))) (q (q (q (w 0x1472483c3a1073a 0x14762a68555039e 0x176228dc51b13a5 0x266417b4949857a) (w 0x274e04083da934b 0x16924f2c08707b5 0x13344f3c2f90fae 0x27a62a9854d03fa)) (q (w 0x8644f5c3c10ad5 0x27be269896893db 0x155428281fd1349 0x275a4d2c4d30a9a) (w 0x103a38cc71905b6 0x28434a49d78646 0xa06140898c8d2b 0x10c00183290741))) (q (q (w 0x27c63e582f4931b 0x13e24f9c1c90a3d 0x28420049f59336 0x1a56138869493ef) (w 0x168a4fcc50913a1 0x18fc35382f511da 0x1572476c6610cb2 0xd6422749fb8972)) (q (w 0x1ffe02887fe93fb 0x224ffc0b70011 0x2806223897f1342 0x17dc3ea863712e9) (w 0xdb44c14a038bf6 0x180430c8208940b 0x186616381628413 0x1132503c23b02c5)))))) (q (q (q (q (q (w 0x37c2274a0981be 0x28362c585c09417 0x26b24fac35913e9 0x117c21e4a0f81be) (w 0x91c2e34a1181c6 0x285634d86669427 0x13e250bc021081d 0x5144a34a1986ea)) (q (w 0x28760b284c49437 0x287e24384890619 0x23fc4a1c3f51285 0x288e0a382f49443) (w 0x130a346c68d0a0d 0x289e18d8a2589aa 0x1532514c4ab0abd 0x153a515c33d0672))) (q (q (w 0x27321a0c5530682 0x12b427c4a2d895a 0x16141e58566945f 0x28ce18d84c89463) (w 0x2251ac5870ad1 0x19b42344a378102 0xd4c27c44698c8e 0x20ac24e46478a16)) (q (w 0x113a51cc5b70cdb 0x8fc0b14a3b86be 0x28fe308816c947b 0x2906265833d0989) (w 0x1272150c2a10b8d 0xabc50d4a43935e 0x28bc1ba89d09437 0x20c40914a45895a)))) (q (q (q (w 0xcfc1a1881c948f 0x292e10c82509493 0x2c605c80b10011 0x2e6227808507b9) (w 0xc2c23683531386 0x293e45f84a6949b 0x11342b580df10a9 0x294e2088a4e94a3)) (q (w 0x295618384d50a39 0x1c0428363089d 0x58a1b1c96307ba 0xc3252bc2c10586) (w 0x27ca52cc47908ea 0x27ce27c85030702 0x16dc131856f0b59 0x19cc31f86b905ea))) (q (q (w 0x26941d2849f0cf6 0x180c30a81a0934b 0x269252ec1b514b7 0x20ac2dc49a589a6) (w 0xae4530c49f14bf 0x9c0bd4a6388ce 0x299628a85c0804f 0x9e26280270985)) (q (w 0x13e2533c3530619 0x104c1864a698a16 0x144c4794a6b883a 0x130a479c4f90a06) (w 0xcec4db4a6d89b2 0x109c18649b78986 0x142c2a64a6f885e 0x2e605c844894e3))))) (q (q (q (q (w 0x29ce28888a10b8d 0x113253ac2b105e9 0xac417b4a7781f6 0x163413c85ac94f3) (w 0x26161a9898494f7 0x29f628882c30b8d 0x29fe2c682c10b89 0xa86248850f0541)) (q (w 0x1444248c2d30b8d 0x2a0e2c681629503 0x2072542c1c30429 0xac44a34a87917e) (w 0x29c645f8a709513 0x26fa45ac8b50b6d 0xac44d24a8b90ca 0x2a3e0e985c4951b))) (q (q (w 0x1122548c09d0245 0x26fa549c38106ee 0xb2c30c4a9588ee 0xf4c5498a6a8597) (w 0x2a5e1bd830c8c33 0x2a52505c4551415 0x170a30cca6b0c32 0x14544df4a958a2e)) (q (w 0x27942b44a99861a 0xd1c33749e58ace 0x196407e83ff0876 0x2a6e285830c8cdf) (w 0x26a254ec31d0985 0x1fba54fc39d0676 0x24ac2e04aa187da 0x2a961a680b89547)))) (q (q (q (w 0xc52553c34f0619 0x175c4c186510606 0x10f400b803300da 0xce20083ff0876) (w 0x1fba036c58b0619 0x2a92181c3fb07e2 0x283418649838616 0x29642274a0d90ca)) (q (w 0xffc00b83149553 0x14e42d940178802 0xca18ac5710b3e 0x1041cf4033878a) (w 0x2aae1ae85030a73 0x142452489430861 0x2a861fa8aa0955b 0xc52557c3190739))) (q (q (w 0x19cc33a86b90faa 0x150417c43158932 0xd3c5344ab18b4a 0x113c0428a0094d3) (w 0x16da500c3590fde 0x1aac24e4ab38ae2 0xb2616682c88d57 0x176255ac3090919)) (q (w 0x167a55bc205040e 0x14ec29f85b31176 0x49a18ac571062a 0xf1433748bb8156) (w 0x2ae61a3839e8cdf 0x15e255dc01f02f5 0xdd449445798c96 0x2afe1ae839e957b)))))))) (q (q (q (q (q (q (q (w 0x114a560c5810acd 0x1532083c3d9020e 0x134c4218ac386ee 0xd3c1ce4ac5875e) (w 0x236e1d788da958f 0xc341d984dd0a39 0x2b2e1d9892e9593 0xc324e0c3071381)) (q (w 0x2b362848a491286 0xc7442188af0741 0xc1c1858430915f 0xc1c18b89068863) (w 0x19fe1bb867e959f 0x24c2561cac30a39 0x135c4b5467f8cfe 0x10fc332812895a3))) (q (q (w 0x3f40194ad381de 0xce24e86710cb2 0x1662e785e300b1 0xe8a2f1c30f1095) (w 0x5e44dc484b8642 0x29de1ec8a7695ab 0x5e456bc3210991 0x2b6e1f683de95b3)) (q (w 0x2b76042807d12f5 0x2b7e26183430fe5 0x1a7241fc83f0941 0x145447f4ae18cbe) (w 0xc6453648ff8616 0x2b8e0c6817a94db 0x16b2572c37d0619 0x13a573c4db04f6)))) (q (q (q (w 0x74608a811703a2 0xffa574c3c50801 0x15c44274aeb878a 0x10ec43e840495db) (w 0x2bc641b829895df 0xc1c19d8a49120d 0xb241c085c295e7 0xd0c26f85a9061a)) (q (w 0x14540364af587ea 0x137c16485c70b8a 0x10a4423406d89ba 0x259257cc4a715ef) (w 0xe042a64afb813a 0x145c1404afd861a 0x2c061d6893895ff 0x1662036caf500d9))) (q (q (w 0x10f257ac5ad07ee 0x12b43f94b0381ca 0x28de0118a368fe7 0x2c163a7852b0e89) (w 0x259a544c45b1511 0x9dc3a9496788ce 0x2c262568502960f 0x1fd2585c2b90b71)) (q (w 0x24dc18f8b0d87da 0x26664cc8a78961f 0x2c4607380eb0bad 0x2c4e13982bb05e9) (w 0x2c560ff82010ba1 0x2c5e15888d714f1 0x2c66241847f0619 0x245250dc45d1435))))) (q (q (q (q (w 0x8040ad4915890e 0x7bc571415b83fe 0x11744c041ef803e 0x806215815483ff) (w 0x2b8e1fb83ed0acd 0x1741d14b1b895a 0x2c7e1f683da963b 0x1262590c23b0b89)) (q (w 0x5bc0b14b2388b6 0x2c9e43387e4964b 0x16d24adc55912b5 0x2142244b2989da) (w 0x29c449c4b2b889e 0x5bc2624b2d8846 0x18e03183a0965f 0x10d24e9c3ed13a5))) (q (q (w 0x21f41ff4b31927e 0x1dc08e4b338882 0x12b44cd40778232 0xd0c186499b945e) (w 0x12b458d89b7166b 0x8942c18568966f 0x2cee0e585529673 0xc3259ec0e30249)) (q (w 0x2d064248b3f8632 0x112a5a1c8650899 0xe741d1892b007e 0x1840044b4586b6) (w 0x2d261d9839c968f 0x5740e5817d03f5 0x5944674b4b85aa 0x233e26184cb099a)))) (q (q (q (w 0x2d360ae820b1129 0xeea5a7c84f0d9d 0xfd42264b5186e6 0x235c17b4b53861a) (w 0x2d5e42982f896ab 0x114c22783ef152d 0x159c11f822c952f 0x7240b14b598ada)) (q (w 0x208641083a096b7 0x15b25aec3d30ad9 0x2d7e1e98567047e 0xf4c5af822d0ad9) (w 0x255e4ab8b5296bf 0x5ea5a9c26b16ad 0x2d5e26184cb0322 0x24da5b0cb0d081d))) (q (q (w 0x265c27c4b6387da 0xd0c26449978a06 0x255e4a9895696cb 0x2a5a5b3c31d0995) (w 0x2da61d1839f0672 0x12325b5c31d16ad 0x2db62e285c30702 0x15825b7c8a90ac1)) (q (w 0xdec1df4b718436 0x2dce10d824e877f 0xc74490882112f5 0x7c01084ca9043) (w 0x2dd61f6830c8043 0x1b325bbc8490619 0xfbc227488b9116 0x2ae2350c6a107ba)))))) (q (q (q (q (q (w 0xfbc1ee4ab9874a 0x2dee0b5879e96f3 0x2df618683cd1685 0xecc28e833d0741) (w 0x2e0626984c496ff 0x9c0c783f70b59 0x17c4534b83898a 0x2e1e18c8b64970b)) (q (w 0x2a6a5c4c319108d 0xcf41944a9b9136 0x2e3619d83289717 0x27925c7c4dd0a99) (w 0x140c2e2844314d6 0x159c2b482a5053a 0x2cd42d64b918afe 0x21c5c88b358472))) (q (q (w 0x2e462bf85690ace 0xdd411d89bb0a01 0x140628785c10b86 0x21c2808ae31721) (w 0x14062bf85690ace 0x5740c985550a3d 0x1f141a185ad0516 0x13ec2818a6f061a)) (q (w 0x2cd41528b3905b2 0x15a42b380870a02 0xddc28149bb95c6 0x14943684b3589f6) (w 0x244d08b918dba 0x101c1924b93810e 0xc0d58aab16ae 0xddc28584e31726)))) (q (q (q (w 0x8b40af830706fa 0x2e4e0438b35054a 0x7cc2a984cb09c5 0x27940d7840703d2) (w 0x13e41a9835706e6 0x57c0b085ad1726 0x2cd4152822d0472 0x159c04389bb060e)) (q (w 0x1b1a11ccae30ad2 0x1d2a271c6d100ae 0x2ac20049bb96f6 0xd4c236844e96f7) (w 0x1c8407087089727 0x3843894b958eb2 0x12725cbc7650e5a 0x2744484b9988ce))) (q (q (w 0x2e7628684fa9737 0x25925cfc8070d9d 0x1cf44094ba18156 0x1aac2d148138ad2) (w 0x2e8e25684ca8d57 0xf6a5d2c4ad0989 0x24342cb4ba787de 0x243654785c08b2f)) (q (w 0x13ea547c5171699 0x2eae0d18ba98a22 0x1c5a2cac5970b29 0x15522cbc45b08ba) (w 0x11743824bad917e 0x14242a74baf8ebe 0x2ece1eb83269763 0x165c38584670f39))))) (q (q (q (q (w 0x1e2648887888b2f 0x244637185710dbd 0x2ba25dac57f0b85 0x15bc4f5465d8cba) (w 0xc1c184849293d7 0x165e2cb889e976f 0x227e106820b02c5 0xdec42388650919)) (q (w 0x2e725dcc3fb143e 0x3fc2274bbb8346 0xc2c1dd4bbd86be 0x130c19c8892977f) (w 0x29525e0c4e1098a 0x23ba5e1c309117e 0x171a509c5091426 0x153a5dcc5c31772))) (q (q (w 0x11c0854bc589a6 0x163416085c2978f 0x2f2628485c28583 0x10fa5e5c58d0b81) (w 0xb442e24bcd8692 0x2f4622d8724979f 0x2f4e1a1833b0fb9 0x9a5eac4db0989)) (q (w 0x2f5e0ae81a309ce 0x2f66192800507b5 0x2f6e28584d50619 0x2f760ba82e1035d) (w 0xc325efc8db114d 0xd641cf4be189b2 0x17862f085b497c7 0x2f961e086691605)))) (q (q (q (w 0x138a5f3c3070855 0xfdc54d4be9876a 0x2dfa54dc8ad0b5a 0xd943e44b7f860e) (w 0x137c4564beb860e 0x2a4609a8a9097db 0x1b1a32ac6170ca9 0x143c2e34807900e)) (q (w 0x2fc624184a697df 0x21325f9c4711045 0x13a5fac4a70822 0xe608b811d0072) (w 0x24ca2c8c5910619 0x24ac5dc85c506fa 0x105c4924933867e 0xc1c185843297ef))) (q (q (w 0x18d60e7863497f3 0x1b2a4e9c40913a5 0xb7438c4bfb85b6 0x201e40386ce8e33) (w 0x2e3a239c58508e5 0xcfc5794bfd8766 0x2fb60ae8bec95e7 0x982352c3070d49)) (q (w 0x140644bdd97ba 0x11dc15040c5818a 0xa8639e89188193 0x42a48cc01d142d) (w 0x113250bc003000a 0x12b44da4bff88aa 0xd645b449b58fba 0xc3c1a38b329803))))))) (q (q (q (q (q (q (w 0x29042734b33873e 0xe945004c03898a 0x13e402481ae980b 0x91c2d64c0789f6) (w 0x2ace15c8ab2848f 0x302627d8b350a3d 0x1732605c2d50b89 0x1472606c00306ba)) (q (w 0x16da1c1c54d0706 0x2a5241dca111076 0x24d2607c5170b2a 0x117c3cd4c118906) (w 0x15c43a94c138e2a 0x305e2528a9e982b 0x113a425c0611095 0xd742814c198202))) (q (q (w 0x30762ca85c29837 0x307e207833b1251 0x2ffa610c6990abd 0x27ac2db4bff8782) (w 0xd644d449eb887a 0x309610d82509847 0x24ea2f0c5e10abd 0xa6a5c1c4d31706)) (q (w 0x112406f83c116de 0x16ec2a74b6f889e 0x24cc2aa45bb8b5a 0x30a610984df184f) (w 0x16b2036c06d184d 0x1ea2613c5c30a8e 0x1c2a615c5310a5a 0x4944018c2d81c2)))) (q (q (q (w 0x309e613806c985f 0x309a618c4d3004d 0x1b41088c291506 0x17ea541c2c900db) (w 0x15fc2d64c278d36 0x30b60778c2c9853 0x2a0c10984df0b75 0x16ee57f806d80da)) (q (w 0x2a52140c28100d9 0x844036854f0b56 0x1b62dd8281059a 0xa06055809d0de1) (w 0x1c020a1c1430d85 0x1c122d5c0e501de 0x27c3ad45bb81c6 0x1d1a378c6eb0e3a))) (q (q (w 0x1d1e14086e9013e 0x1b6a3adc13d0dad 0xf4c4ab4a838a5a 0x2bfe055825292af) (w 0x28d2548c0e11521 0x6945d44c33844a 0x30d63e589ac9753 0x30de135813b05e9)) (q (w 0x30e63d085210f45 0x1dda5b8c3c516e1 0x1e123dec9170f7a 0x10aa48bc5330a5a) (w 0x117c41d4c3b8906 0x2bc421f483b857e 0x30f6230864a95e3 0x19324a4c2bb1291))))) (q (q (q (q (w 0x30f2230c46508c2 0x5dc4dc4c3d88ca 0x5600a816c9373 0x30fe13782670bb1) (w 0x9a080c10113f9 0xd644d049fd831a 0x310e07585ca9883 0x16b2622c359134d)) (q (w 0x5bc5ea4c4789a6 0x1a32624c4ad17ab 0xd3c27f46038c06 0x13fa625c50b0d1b) (w 0xf6a626c50b06a6 0x10fa627c56d0e7a 0x22fa277c5b909de 0x21ec4f54c518846))) (q (q (w 0x54441149eb8d72 0xeb43524c5388e2 0xc2c2368aa498ab 0x315e41c8128954b) (w 0x172a62ccb110c99 0x7f417b4c5b814e 0x317e33b849c98bb 0x38423382970c62)) (q (w 0x116c5234c618572 0x135c5d84c6381de 0x171c1a08a1e98cb 0xd044324c678a2e) (w 0x31ae22e8b0298d3 0x15f2278c4f10abd 0x18342e8457d87ce 0x31b634284aa8c1b)))) (q (q (q (w 0x23ba637c423149d 0x15fc2e24c718ade 0x18dc315890098e7 0x1f241df839e98eb) (w 0x19ec2ef8900877f 0x1f745348b8298ef 0xd3c1cf4b83895a 0x226c1c0830c98f3)) (q (w 0x17fc4014c7b8aa6 0x9bc0b3824e98fb 0x310e0738c4284df 0x28c62d4c7f8ba2) (w 0x129c241893898b7 0x174432084aa8907 0x320e2c588da9903 0x12ac2af857d0ac5))) (q (q (w 0x17442ec86410d46 0x140625685008afb 0x174650f895f1211 0x1712043c0870459) (w 0x14242a946418b0a 0x1c8e3a387228d47 0x155263dc3f518f5 0x143c49c4c85876a)) (q (w 0x116c07789ea990f 0x23940228b689913 0x21546444c8b8a06 0x73c27f485581de) (w 0x9042e14c898386 0xd045dc4245848a 0x2bc0044c8d8aa6 0x323e1118a34815f)))))) (q (q (q (q (q (w 0x6f43014c91895a 0xc32649c371037b 0x2a6c2a744e189c2 0x200444b87a89537) (w 0x225e13687029003 0x1e6a30fc61f0441 0x168a64ac7bb08b6 0x325e35382f50b62)) (q (w 0x3c62e785f101e1 0x1b2a039c0730c3d 0x116c36a45f18156 0x326629686c88c3f) (w 0x262e055898b1359 0x13fa64dc45b0b6d 0xafc38445138a26 0x327e32c8b7a993b))) (q (q (w 0x32860e981cb1789 0x1e1a651c5330f01 0x329636d852b0a42 0x329e36883ab0db9) (w 0x32a629985310f05 0x1b7a655c4db0991 0xd0c2194225844a 0x1ba2656c5ad07ea)) (q (w 0x1bb2374c8d5160e 0x1b9a48ec8d5123a 0x2c1e1fe87470142 0x32be377852b0df1) (w 0x2e0a658c057024d 0x143c3464b8389a6 0x1acc22e89548d1b 0x32d655384f89967)))) (q (q (q (w 0x2baa65bc26d0dc1 0x217445d4cb9861e 0x14cc29387869977 0x32fe13686ca997b) (w 0x11544a04cc18dc2 0x330e1af84fe9283 0x1cc230fc61f0dc5 0x38c3cc4bd197a2)) (q (w 0x172c3454cc58e26 0x17fc59e468b8a0e 0x332629386dc998f 0x18dc14c81db05ed) (w 0x332e2fc85f70c5a 0x1c22666c5330da1 0x2c5a667c77f01ca 0x332c40181df03c6))) (q (q (w 0x1b2258bc2b101de 0x6342a74cd1999a 0x1e3c055874899a7 0xbe44288afe8f1f) (w 0x189266bc13f19ab 0x1cea312c5fb03ba 0x75266cc739095a 0x3bc36641d58552)) (q (w 0x3376077874099b7 0x45266fc3fb022d 0x1eca23ac475012e 0x135c2aa419d833a) (w 0x287a671c3a519c3 0x1b12672c0dd068a 0x2dc0574ce7828a 0x2de13685a4815f))))) (q (q (q (q (w 0x1c52674c3670c05 0x9b43c54897912e 0x25c08e4ceb8e8a 0x33be28589e299db) (w 0x158a678c1450e11 0x22b2679c21b078a 0x1e5a67ac54f03a6 0x278a67bc7b508b6)) (q (w 0x5cc0b14cf996a2 0xc342878cb499f7 0x11461e0845099fb 0x1c1a67fc1390e0d) (w 0x14544f14d0188ba 0x29bc46d8cee9a07 0x65445e4cef884e 0x341e05586d29a0b))) (q (q (w 0x19aa684c2cd181d 0x4e43624cc7998e 0x15c38e4d0b8d8e 0x4e44bc4d0d8eb2) (w 0x32ce09c8cb29a1f 0x1dda688c5310db1 0x1bb2689c6fb028e 0x1b9a68ac13f027a)) (q (w 0x1b0a68bc13f028e 0x14245684d19827a 0x50e0a186c49a37 0x1e3268ec4670e29) (w 0x1b1a68fc70908ce 0x34743dd4d199a32 0x34260b08d089a3b 0x1f3a690c509180d)))) (q (q (q (w 0xca691cae910ba 0xd1c4ae4d2588b6 0x1da4077879c9a4f 0x48c66d86d49a53) (w 0x34ae185843699b7 0x140a696c31d15bd 0x3bc3bf4d2f835a 0x49c09180571a1a)) (q (w 0x34c618e87f49a1b 0x241a699cbaf0eb9 0xc74421855306ee 0x9420589449a6b) (w 0x5341658300928b 0x25e43e7870a9a6f 0x5c40ca84c49a73 0xd4c4f980b89a77))) (q (q (w 0x236c1cf4d3d8616 0x1ef60eb87bc9a7f 0x3422583c24b160d 0x11f428d4d0980da) (w 0x303e0b08c0e8a37 0x159a09cc13918c1 0x161428d4c61895a 0x259e0a289668a37)) (q (w 0x34f2633c2d318cd 0xc245df4d3d8c8e 0x246656d8918977f 0xa520ffc0e503fd) (w 0x39438b4d418372 0x1b0c09a86c49a87 0x10962128a4e826b 0x351638780e50f29))))))))) (q (q (q (q (q (q (q (q (w 0x1e1a6a3c46f094d 0x1f063e087ab0a5e 0x1b226a4c2e70d91 0x14a43d74d4b85ba) (w 0x14bc3c04d4d8f6a 0x14bc3c64d4f8f3e 0x354e29786d89aa3 0x1b6a6aacd0b0dad)) (q (w 0x14a43b04d578a42 0x14a43884d598ec6 0x14a43cb4d5b8e1e 0x116c3ca4d5d8f2a) (w 0x13fc0f5839e9abf 0xa5c4f68b0283d7 0x11226b0c62b01fa 0x38414b4d6387a6))) (q (q (w 0x2aca6b3c2b91acb 0x2f0c1864ab388be 0x1e0a6b4c46b08da 0x35443d74d6b8a56) (w 0x35b609a86c69aa3 0x35be3d185230f3d 0x35c61e084550fdd 0x1e6a3e1c7c30db9)) (q (w 0x148c3d64d7388ba 0x345c38f4d758f6e 0x51c3674d179a2a 0x35e617387389aef) (w 0x326a6bdc3591655 0x2caa336c45b0cda 0x2aa26bec35913e6 0xb6c3674d7f81fe)))) (q (q (q (w 0x2dde18b8b769b03 0x113c1e084551485 0xd644cb4a4388a6 0x33fe67f871e9b07) (w 0x306e4008c1b0f81 0x2ac26c2c3cb0ad5 0x19ec33a863f0faa 0x150c29f89e69563)) (q (w 0x1dba29fcab10942 0x4fc38049e79a02 0x1c820a2ccff028a 0x1132558c76b027e) (w 0x4fc3944cff88f6 0xa406e4d018ee6 0x8f611e811a8053 0x361e11483d90ad9))) (q (q (w 0x36263b985290ee9 0x1b2229cc0490a71 0x1ad41864d8b9856 0x2b3e46d8acf1b1b) (w 0x362a6c7c5290df1 0x7146074d9185ce 0x36326c9cd2111ce 0x34826cac30b075e)) (q (w 0x28e26cbc8e7038a 0x16fc6344a398ae2 0x31a629887728b7f 0x36663b0852f0eb1) (w 0x2c826cdc52f0da1 0x34443644b21847e 0x35ae6b587a89b3b 0xe726cfc2e71b39))))) (q (q (q (q (w 0x6d44064da191b6 0x36962988d489b47 0x1e126d3c2b91471 0x35ae6b585290a5e) (w 0x36a639485290e55 0x17326d5c1570071 0x15b26d6c047007e 0x1b0a6d7c083010a)) (q (w 0x2f343904db1828e 0x1aec245472b8e56 0x339e67386ce9b67 0x36d631682b110a9) (w 0x24e2605c90d1815 0x2a5c4a74db7869a 0xc842584db986b2 0xc1ac88e1132e))) (q (q (w 0x13fc64481ae9b77 0xf7c49b4dbd8aa6 0x24621efc00516c6 0x143c4ee4919800a) (w 0x16146c24937860e 0x10e02183a093bb 0x2d8e11483d70ad9 0x1a8600381090d41)) (q (w 0x25421aac3550891 0x28840b081d311f2 0xddc05c4d8588de 0x105c6c64dbf8616) (w 0x37061da84190822 0x258a55fc05b157d 0xf24426435586aa 0x371645489009b87)))) (q (q (q (w 0x1a826e3c34d1269 0x9b436746a186b6 0x240445485629b93 0x372e1a789349153) (w 0x210c498850b1269 0x275a6e6c4171b96 0x2c1c39149d78132 0xeb428d884c8e47)) (q (w 0x2644bd4dcf876a 0x374e17186c89ba3 0x37564218375115d 0x258a6ebc7ed1849) (w 0x1b126ecc30b079a 0x16c0984ddb8282 0x377e2b888b49bbb 0x41451d4de1857e))) (q (q (w 0x378e26989b69477 0x134c262818d17d9 0xd941d14bed9862 0x379e17586c89bcb) (w 0x37626f4c3ad0855 0xdf427c4deb924a 0x376e6ed86c29bdb 0x37be3ac852b0ec5)) (q (w 0x1e726f8c91d0e85 0x14ac3b54d439a86 0x4dc3624df38eea 0x37de077843c9beb) (w 0x1b6a6fcc7cf0cca 0x1d6c3934dfb8a56 0x1e023adcd190dea 0x4fc3ba4ab19562)))))) (q (q (q (q (q (w 0x4fc3b74d198f42 0x1ae42774dfd8e4a 0x29d431b863901fa 0x2c6413b8ccf11b2) (w 0x105c158878b0dde 0x1dfc3b584190836 0x11543c087850f1a 0x7f453c86ce91b3)) (q (w 0x1dec15782f69bff 0x19ac31f8dff0e2e 0x1b6c0fe85ab179a 0x105c63d8b190daa) (w 0x1c225e6c4550946 0x105c58c86ef0282 0x37fe3c0876b0836 0x380639281370e15))) (q (q (w 0x380e20b8b191ad9 0x2a22702c8070836 0x1e343bf876b1562 0x82c3644e07892e) (w 0xe0435d84929c13 0x3522705ca45095a 0x245c3644e0d962e 0x1f32708c2dd1c1f)) (q (w 0x1e523e6cc37013a 0xc242454e138a5e 0xbac7074e15860e 0x36c66d886d69c2f) (w 0x38663cb852b0efd 0x36d470dc63914e9 0x1e4a70ec78119d6 0x9b470d4dfd9bfa)))) (q (q (q (w 0x1e843a787b31b6a 0x1b241738e1d0a56 0xe046d94e1b922e 0x1a4a6d9ca45095a) (w 0x14bc3b9469386f6 0x384c3bf4e1d8ed6 0x387e2958d189c27 0x1b1c6f98e1b1562)) (q (w 0xdec1c089309c37 0xdd464486929c43 0x388e6548d4a8d27 0xba43a24e259b66) (w 0x215631688549c4f 0x5442414e298bf2 0x23666ff88d89c57 0xbac6ffc5330d91))) (q (q (w 0x38b624b8e0b11b2 0x125c46c8e051799 0x30447058e2d194a 0x105c20c893091b3) (w 0xfd424983810f82 0x124e60888d90946 0xb743648e0b122d 0x24c43e044938926)) (q (w 0x24d4249838111b3 0x128c20c84171822 0x7f470b8e068927 0xdec3c08ca518f6) (w 0x124c6d983f50916 0x14cc6f38e1a8947 0x1b5425184931b66 0x128c4f78ca48947))))) (q (q (q (q (w 0xfd4245837b1b66 0x36d44ca44a38926 0x1b724cac7211562 0xdec46c4bcd8a4a) (w 0x122c70a88d98702 0x36d6251849307ea 0x1e043bf89950ed5 0x38162518d6a932b)) (q (w 0x18fc511826b1c4d 0xac40a3849d0cf6 0x381e3c0876b0dde 0x31ec70ac1e90d91) (w 0x385e3e0853309fe 0x381422a84211c0e 0xe041ba84a31b6a 0xfd4249848b06f6))) (q (q (w 0x36d470b89949b6b 0xdec22a84a31c0a 0x124c24583750702 0x265670884a387ea) (w 0x26526dac5250f31 0x1b8c24984a31c4a 0x4fc33189c88927 0x198e6fd86d08947)) (q (w 0x1dc438681370e4d 0x14ac3d04145828a 0x216409149958f02 0x37ee65486c890b3) (w 0x14241a04e0585d6 0xe04518848c9c0f 0x2ad270bca45095a 0x23642464ab5860e)))) (q (q (q (w 0x386e6d886ce91b3 0x389615789f112f1 0x24c2713ccbd0d91 0x16ac14b4e2d9772) (w 0x105e20b88469c5f 0x37cc1c78a1b0e11 0x3f4395843f185e 0x127433d86710bfe)) (q (w 0x1cae2d58145132a 0x1dbc3a4826d13d1 0x3634522872b0f36 0xb9c63d81fd028a) (w 0x2ad4495845505d6 0x1cae1fa848d0702 0x3882617ccf10ed5 0x245c678cab51c2e))) (q (q (w 0x105c246872b0d92 0x1b22395c49307ea 0x245c63d84c903da 0xd0c19d892b1ad6) (w 0x2b343958493143e 0x1cae249872b0912 0x32923fec7fd0eed 0x385c3e04e318e56)) (q (w 0x124c20b872b1c62 0x38d65e987c09c67 0xfd471887df086e 0x38cc24484850e56) (w 0x1ba417c44378926 0x10de70884368e57 0x33c6566848919e1 0x33c4718c5250f45))))))) (q (q (q (q (q (q (w 0x124c21b84170f02 0x38ce292871299e3 0x124c70b8ab511b1 0x10dc678849707ea) (w 0x2b3471a8a1e91b3 0x124c21b88d90912 0xb540e58c7a886f 0x278c25788750476)) (q (w 0x124c2bf8b6d051e 0xfd4246838106f6 0x344a46cc4370832 0x127424c8c2f0756) (w 0x38bc4f6843c8757 0x3f433d85df0b56 0x236465249ed8ce2 0x30be0728d6091b3))) (q (q (w 0x124c46c806d1949 0x10742498a1f086e 0x2f9431848d9886e 0x66c11d82990ad6) (w 0x137c27f88a102c6 0x394154857f103a 0xc44267833697cb 0x2adc067864d0752)) (q (w 0x2f943d182f705ea 0x17cc087808b011a 0x3940a08d610c6e 0x1bd4386879f0ee2) (w 0x10842bf84190f02 0x7a410a408b8552 0x1a8c26f84ff1142 0x3584384408d903a)))) (q (q (q (w 0x51c4a340cf999e 0x1b9438387130406 0x27b417586c9185e 0x22c04683ab0ce2) (w 0x22e15484210afe 0x38ca046cca70935 0x232067c0cf185e 0x1b5c06786710286)) (q (w 0x15fc20c808b00da 0xdd470982a90842 0x2db41b3837b0702 0xfd422a8e17091a) (w 0x10dc249857f0832 0x10dc20e8a1f11b2 0xb8c707408b8926 0x1e32046c08b1bde))) (q (q (w 0x376c36740cf993a 0x5067108934821f 0x1f02045c08b0d99 0x123c0468e0b0282) (w 0x5062478419176e 0x80e5588e1f1111 0x132a188c16f1955 0x1d9219bc32302ee)) (q (w 0x1b0a1d4c7630a42 0xdd40d443ab813a 0x30440a041a98702 0x22c0d48dfa8283) (w 0x5046d983f50916 0x28c2eb41418cc6 0xc320d4c05300aa 0x28c4240843797a6))))) (q (q (q (q (w 0x122e0a084ad1c2e 0x122c04582e31bf5 0x2f4c654448b811a 0x287c04682e30d92) (w 0x22e0a0848b0116 0x1b1a046c5091c59 0x1e243c541419bea 0x1e2c29587b28917)) (q (w 0x1e3429587b4891f 0x2acc46e86808927 0xe3c1c389aa8937 0x4941c5849e899f) (w 0x19ac07e85ff0ce2 0x7ea267c4cf087e 0x94c0fe805102ca 0x17fc31482f9024e))) (q (q (w 0xa1c57a45d78c7e 0xa1e036815f09be 0x17ce3a387230e35 0x10641da8db7153d) (w 0xbfe17f82148c9b 0x2792391c9890801 0x32242a946798cf2 0x217420247478a1a)) (q (w 0x1d145d087208f13 0x2e843a6477d8efa 0x1d8410d87910e52 0x15144e848a18e9a) (w 0x20dc58148d9876e 0x17e443d843c91bb 0x48c3e785ba9313 0x26ae1a3843a8b77)))) (q (q (q (w 0x210a559c45f1a4d 0xedc6814af5869a 0x200c3e58a749607 0x1ee03d811a96db) (w 0x30a5f2c0e10249 0x190a617c003000e 0x190a03ac3e500ea 0x25ea1f4c3e900d2)) (q (w 0x145c59d4c9d87aa 0x278c0e7896c9677 0x32ae2868bc4839f 0x26c06880690245) (w 0x26e495811480d3 0x49a667c37d09fd 0x344e3308cf18bfe 0x35862fd85db15fd))) (q (q (w 0x36ce19f833b129d 0x1dba4a4c1811291 0x21842d14db795d2 0x100a6edcae90ae2) (w 0xed40e74df590ce 0x382e2b885a29bf7 0x86c70bc0e11315 0x388610d898a9c3f)) (q (w 0x3632716c8570805 0xc2c1db8a7109ae 0x13845434e35860e 0x38de32f8aea89c3) (w 0x58a71cc3c50881 0x101271dc8fd1676 0x37145b84ae195c2 0x38f610686c89b8b)))))) (q (q (q (q (q (w 0x2cb271fc6650881 0xdd41b04b2d89a6 0x2e265c489069c83 0x236c18689e31381) (w 0x38ec2e349c197fa 0x390e41c89ac9c77 0x1ace0718e3f0d65 0x1ee07d807b0899)) (q (w 0x31cc2b58ca1140d 0x130c26484b3031e 0x1002503cc4709a6 0x2843a1485d90ba) (w 0x1ba46f84e458dda 0x391e22a843a9be3 0x196a724c48111fd 0x86c391465b9842))) (q (q (w 0x308626e85548e47 0x200a248c5170921 0x1b32725c0ef1c7e 0x21942e24c2d985a) (w 0x393e24f86d69c9b 0x1dc43af86910e19 0x34e42dd875c9ca3 0x395629487a09ca7)) (q (w 0x1dc25dcc5091771 0x27420a1c1431b62 0x171a72bc4f906e6 0x145c4738693038a) (w 0x27409d8b529cb3 0x1f3609d87cc9cb7 0x100272ecceb0ed5 0x19540d04e5f813e)))) (q (q (q (w 0x6dc01a836b0696 0xa6c14b8df70882 0x1a7c34e85df0cd2 0x27aa0dbc0ef0ac6) (w 0x2c64212434b88be 0x116c24e436b97ce 0x27ae04881148cab 0x2112123c241048d)) (q (w 0x57c10b4e618296 0x11f426a8bac842f 0x53c1b54e63908e 0x7f426687d886d7) (w 0x171a3ecc5530a9a 0x399640e85091256 0x399e25984b109ae 0x29ba080ca590201))) (q (q (w 0xb0653f82c10702 0x131c734c1ef0741 0x16e4275843e898f 0x199c42d8b7a89d7) (w 0x14242e34e6b878a 0x39be1ba839c9cdb 0x2532738c0510249 0x2a5c229895f07b2)) (q (w 0xe741d188c71ce7 0xfec153856a918f 0x257c52c830d142e 0x1114463805f003e) (w 0xe741bd83a31ce6 0x2a5c1d98cd8803f 0x7c001803f16ae 0x25d200fc3a3073a))))) (q (q (q (q (w 0x2ba2463c6370d4e 0x1d52739c4a110ce 0x8dc4604e759426 0x3440c4800b0376) (w 0x49c06982f900d2 0xe8419d8abc8313 0x331421f41bb873e 0x21ec22a846f0f32)) (q (w 0x2f1c22642378bf2 0x4dc3484bc78892 0x6260c482f4998b 0x1c92700ce010edd) (w 0x39de57584030f1e 0x39e63b3826d0ead 0x39ee3cc80ef0ec9 0xa5268acd150ee1))) (q (q (w 0x2ca631686b91652 0x39f60ae85171129 0x2a4473fc8391acd 0x215c6124a918436) (w 0x3a0e0508e818806 0x3a16612885114e9 0x2702743c3910805 0x71427d49c18a16)) (q (w 0x6ac2814e898b8e 0xa4417a4e8b86ba 0xa460c08187049e 0x236c432830311dd) (w 0xd646454e8d8766 0x1a8c0ca881c9917 0x3a461ac87c89d1f 0x11a2027c04f00f5)))) (q (q (q (w 0x9ac5cd407b86de 0x12140a784a69737 0x3a5609d8afa9d27 0x3a5274bc00700c9) (w 0xd144944e9584d6 0x7f4632434581ba 0x16b42c5893a9253 0x3a6674781629277)) (q (w 0x3a6e05587891175 0x234e22788d308a5 0x1b5a63dc92b18f5 0x4ec68a4ca7994e) (w 0x345668b86f50e4e 0x20ce17b88331935 0x333a3b6cdb70ed9 0x129444e4ccf86e6))) (q (q (w 0x2f4439344a58742 0x2f4662881ce913b 0x311a628c05119e1 0x1faa13cc2790b06) (w 0x22fc21947eb80a2 0x311c4b683f71136 0x10ce050840287ef 0xe8268bc0031b59)) (q (w 0x25e26d6c3a306e6 0x840324db79cfe 0x129c57988469cff 0x326a74ec3b51a8e) (w 0xa5c64dcdf70ab6 0x17e4316887b0d72 0x3a7e22d880301de 0x260a1ffc3c107fd)))))))) (q (q (q (q (q (q (q (w 0x226c186498388ee 0xc241e48b429d43 0x137e26f85549d47 0x3a962c283cd0ad5) (w 0x327a753c37311e9 0x5043674c9f8782 0x29c61858a708283 0x2e72754c57f0acd)) (q (w 0xc2c28d4eab834a 0x23fe23b88fe8a37 0xd526dfc3811b7d 0x4ec5cd4355910a) (w 0x26364c689a8910b 0x34f25cdc11f1a19 0xed46e64d0d930a 0x37361388e829a7b))) (q (q (w 0x171a756c0031105 0xff473b4eaf8a2a 0x23661da88d887fb 0x1b4a503c8ef140d) (w 0xc3c2024e77935a 0x23b647684009d63 0x1272478c8f10e35 0x184c0b64eb3905a)) (q (w 0x8061a682008c27 0x2af475ac92b1085 0x3ae61aa80089d6f 0x34c275dc2710d55) (w 0xe7a75ecb6b0042 0x1c32572c7c915ca 0x2b344b14ebf81ca 0x351c52783b707da)))) (q (q (q (w 0x146628c85529d83 0x1c12466c3c51199 0x1154233844f01f2 0x2c840b14ec38872) (w 0x58c26b8b2e9d8b 0x346616e8d189d8f 0x133c07782e30ec5 0x14cc364852b1c32)) (q (w 0x117463387109d93 0x82c68c8ec919ee 0x386465285330d92 0x49268cc9950a56) (w 0x2012332c43d0cca 0x3a62402c2b11c52 0x147c4e84e299426 0x154c682854c9d33))) (q (q (w 0x341659a850b1cae 0x3b26379809d0e91 0x3b2e37582770ecd 0x334e26b8cd30989) (w 0x1c843bf80ef0eb1 0xf5c115856c9d9b 0x3b3e478872e8457 0x1eda73cce790e81)) (q (w 0x3b463a8877704da 0xeea769cd0513f1 0x153c2aa85150672 0x31cc0e989be8673) (w 0x3b561368a7498e7 0x49276bc2b10f99 0x116c3c6497792ee 0x3b5e76b87709db3))))) (q (q (q (q (w 0x1dfa76dc587179d 0x14bc3d64ed99db2 0x2de42294edd8f16 0xac44cc4b79889e) (w 0x13e45ad85029333 0x35fe1ad8d7e96b7 0xa6a76fc52d0ee9 0xf1410d8441106e)) (q (w 0x95442b84048883 0x3b8e29186dc9dc3 0x3b963a680ab0e51 0x2bf61fa892b15f9) (w 0x137a673cce70dad 0x26cc11c44df841a 0x3ba65ad8ee78b06 0x161c5908b750ad5))) (q (q (w 0xe9c2304b7582c6 0x2972775c49d0942 0xc614b82950062 0x38be38082af1c5d) (w 0xc5c46d80431595 0x287c757830c8087 0x3bb62698afc9d5f 0x1a52777c21b0935)) (q (w 0xb8c6ac4ef1878a 0x3bd619d88469de7 0x1bba77bc1f10d91 0x2b346b54ef98a5e) (w 0x331c21f4efb8902 0x1e54387872901c6 0x331c2988ef6998f 0x14474e81330256)))) (q (q (q (w 0x24f41d086a3068e 0x115477d83b5120e 0x3bd42378481090a 0x1cb411b8b3c9df7) (w 0x331c29187130f32 0x18c237848508aa 0x1441ce83470e72 0x3bd442383b10742)) (q (w 0x35b211bcefb0f82 0x18c11b8133108a 0x1f0439c88470762 0x18e2428ef51df6) (w 0x2f8211bcd9b0db1 0x1b7a23ec48108fa 0x149c6a44bb5976a 0x366e13687d8998f))) (q (q (w 0x48a77ac52b0e21 0x145c48449899312 0x3bd677a87089df7 0x3bf638482af0ed5) (w 0x138277fc21319c1 0x1dba270c50913aa 0x1d22780c6f304d6 0x8346324cdd99ba)) (q (w 0x3c1653889349e07 0x1b0a783c317154d 0xe243f24f098276 0x19c42fd885b0806) (w 0x145d947e58bee 0x3a262888e889767 0x3c2e5e2837d12d9 0x30824e0c30b1381)))))) (q (q (q (q (q (w 0x236a610c30d11b6 0x12b46d74f0d9542 0xabc46b8cc49e1f 0x1de448e8a2291af) (w 0x121c320491d8dfa 0x19063238d04890f 0x288e3a5898b0e4d 0xc32682c8ff1599)) (q (w 0xfa2788caa11b66 0xd3c6d04f138666 0xa6278ac7df082a 0x3a3c10a49e193c2) (w 0x28644fc4f178d46 0x63461849f98a12 0x1b0a50ccb81178a 0x3c66367813b06d6))) (q (q (w 0x37de1e28e6b1bed 0x10da5b8c57116e1 0x2ee440e44379636 0x2d441bd84489cd7) (w 0x3c6e19f83d30776 0x1fba1a4c34915e1 0x30041e68a1714b2 0x14a437b4af18612)) (q (w 0x23343714f1d8df2 0x120a466c6d50dc2 0x12843cf4f1f9602 0x3c8e173873a9e43) (w 0x1e8a792c34f132d 0x134c56c4f278a4e 0x3cae66486c89e53 0x3ca67948f2d85ce)))) (q (q (q (w 0x1f3a797c5270d91 0x232a798ca750f96 0x14c43d748cb803a 0x1ca458b87949e67) (w 0x3cd279bcf331e6b 0x3ca46cf4f398a62 0x3cee0eb87389e53 0xbe417a81fd03a9)) (q (w 0xd7429c84fe83ab 0xdec1c085569e7b 0x3d0616d81409e7f 0x3a6a7a1c50d09fd) (w 0x24d27a2c30f00a2 0x18fc64b49c39386 0x10f264bc6610cb2 0x37a4253443d90fa))) (q (q (w 0x14f42a18a6090fb 0x1c8e1e287228a7b 0x1d9c3d9819d0691 0x2d5c2068b58833b) (w 0x29864168a748693 0x39a24fec9fd0989 0xc7454e8b670a96 0x39a60cd829a9bd3)) (q (w 0x2dac55d8023161d 0x36b41864abb96ce 0x37545e98abc9e8f 0x24ac045831d073a) (w 0x154c0f581ae9bab 0x312c1a7850b0e8e 0x2743e74f49875e 0x8b4481823c9e97))))) (q (q (q (q (w 0x240e18e8f46847b 0x15ac25e807f081d 0x10ea7a3c5a90ace 0x284c64a4f4d8cd2) (w 0x24942124f4f88aa 0x11b449c442597ce 0x322c6c14be798de 0xb0c28b85c69b07)) (q (w 0x3c5c59d8c0e9ea3 0x37d61878df49e2f 0x68428386170d1d 0x185e0a9887c8a0f) (w 0x1722347ce071771 0x9b466b4f53943e 0x3d56009805899af 0xe8a347c68f0d45))) (q (q (w 0xc7e1ac831f00c2 0x2d227abc2a90d1d 0x178c2504f598632 0x17dc42d86710806) (w 0x63426445e38bf6 0xeb45634195832a 0xdb428343ad926a 0x266421f81b9006a)) (q (w 0xd653c863701fa 0x6da283c3070d69 0x328416b46b5878a 0x3d6e072870685af) (w 0x3d7637785250df5 0x1b7c2b783d314a1 0x3d8618480429ebf 0x3d8e1fd83ef0ad5)))) (q (q (q (w 0x556107892d02a9 0x3d962568647166d 0xc3c5d1cba30dbd 0x115c22c86069ecf) (w 0x2dcc0ec82948c0f 0x2d7436f41d98436 0x3be677c86f696bb 0x2e2242ac8550dbd)) (q (w 0x22fc2414b8988de 0x105c529447f88fe 0x120e0508722882f 0x3b062378e9d1d81) (w 0x3da624085150b91 0x1b1a7b5c46f0899 0x2743754f6d85be 0x3dc61da839e9edf))) (q (q (w 0x1b7a2b6c56d0dbd 0x2dec3694deb9bd6 0x291652286de9ee7 0x3dd616c84ad180d) (w 0x3bc6798c270251 0xcec2644f778156 0x209e41386de9ef3 0x3de27bdc08b137d)) (q (w 0xf143594f7989b2 0x2ece5d986de9efb 0x22ea5c4c4811711 0x19c42ff86591d0e) (w 0x13aa743c0ab0cf6 0x1d62275c87b0d72 0x14cc3c6877f162e 0x3e0626f86c89eff))))))) (q (q (q (q (q (q (w 0x1c727c1cdb10dd9 0x3e1638f87311022 0x1d143ac8a910e11 0x1c86390878d0dde) (w 0x90408e837f0071 0x3c2436342438486 0x3c2604b80389523 0x3e1e07782b1052d)) (q (w 0x1626516858918c1 0x61c10d82650061 0xe441c58970830f 0x1b7a7c4c7e5024e) (w 0x12b4773487790ee 0x122c76c86aa9dcf 0xf4e1e986de9f17 0x1b7a111c2230dbd))) (q (q (w 0x160c36f4227844e 0x161e2c386de8b07 0x1b7a2b4c5690dbd 0x15ac36f45678ace) (w 0x12b625686de8ad7 0x16622c9c5590b25 0x202c36f45998ab2 0x12ce2ac84b29017)) (q (w 0x1b7a2b2c5650dbd 0x161436f457f8afe 0xf2e1e586de8b0b 0x1b7a1e6c3cd0dbd) (w 0x15641ee43d187a2 0xf862ac83e087bb 0x1b7a1ecc3d90dbd 0x156411743d787ae)))) (q (q (q (w 0x16062c086de845f 0x194a114c2290dbd 0x247c36f46538ab2 0x24162ac8904923f) (w 0x23e2258c5590961 0x252c36f48f98ab2 0x27364e686de9297 0x1b7a4dfc9bf0dbd)) (q (w 0x275436f49c7938e 0x146e28d86de93ab 0x1b7a516ca2d0dbd 0x1f7436f4a319462) (w 0x1aee35d86de8fbb 0x1b7a39ec73d0dbd 0x28bc36f447388e6 0xd8e2ac8362945f))) (q (q (w 0x1b7a30cc6190dbd 0x156405c4a5194a2 0x27964f286de8173 0x2932083c1070dbd) (w 0x15645104a4d8ab2 0x1fce3f986de9443 0x1b7a571cae30dbd 0x29dc36f4b1b9636)) (q (w 0x2d7e5af86de94ef 0x1b7a11cc2390dbd 0x2ce436f499b9336 0x2df65be86de9673) (w 0x165259bcb370dbd 0x204c36f45958ab2 0x21d643a86de9027 0x1b7a488c5591221))))) (q (q (q (q (w 0x26d436f42a18542 0x303e2ac8c0e936b 0x307251aca350dbd 0x30a436f4c1d8ab2) (w 0x2d665ac86de9853 0x1b7a545ca8b0dbd 0x30cc36f495792ae 0x324664886de9867)) (q (w 0x1b7a647cc8f0dbd 0x313c36f49b39366 0x140628086de989f 0x2a925c1cb830dbd) (w 0x2c2436f4aa58ab2 0x312662486de9613 0x1b7a66cccd90dbd 0x15646844c6198c2))) (q (q (w 0x34362ac8d0c9a13 0x1b7a5b1cb630dbd 0x277436f4d879b0e 0x364e2ac8d9293bb) (w 0x23fa6dfc5591b7d 0x156448c48ff8ab2 0xf7e2ac83de9233 0x36126ddc5591b75)) (q (w 0x15643504d858ab2 0x36be6d786de8d43 0x1b7a045c08b0dbd 0x358c36f4dd99bb2) (w 0x27b64f686de9ac7 0xa1a245c5590915 0x156472442878ab2 0x19e633c86de9c93)))) (q (q (q (w 0x1b7a754cea90dbd 0x2e9436f4a999532 0x7e00f86de974b 0x1b7a733c5591ccd) (w 0xd2c36f427984f2 0x260e2ac89828697 0x1b7a56dc55915b5 0x2b0436f4ea59d4a)) (q (w 0x2de62ac8b789583 0x1b7a639cc730dbd 0x3b6c36f44e189c2 0x8ae11586de9db7) (w 0x1b7a5bacb750dbd 0x3ba436f4805900a 0x37566ea86de9dd3 0x1b7a243c4870dbd))) (q (q (w 0x3c3c36f4bd397a6 0x10de21b86de9e1f 0x1b7a78bc5591e2d 0x3c6c36f43498692) (w 0x373e6e786de9e37 0x3412578caf10dbd 0x3d1c36f4d058ab2 0x3d8e7b186de9e8f)) (q (w 0x1b7a7b2cf650dbd 0x3dec36f4f759eea 0x16262c486de9ef7 0x3e2a36fcee70dbd) (w 0x330436745598ab2 0x35ce6b987a49983 0x35aa6f0c26d1bc1 0xa62773cca509a6)))))) (q (q (q (q (q (w 0x39422f82b909de 0x1a0646e868089df 0x37bc31b86211849 0x171428a859091bb) (w 0x24c08d45918b8e 0x219e4338aea8127 0x1de03b810d0231 0x4363d28c6b0e29)) (q (w 0x4663b285250eb1 0x34aa635c4810861 0x11dc05c4d2b860e 0x2e27c5c30b06a6) (w 0x15aa7c6c44907da 0x9041464f8f8106 0x30440a88bf4851b 0x3e4615482f497eb))) (q (q (w 0x3e4e0fe85051331 0x3e5631c86b90b69 0x3062580cb011c55 0xb8c3994c1986a6) (w 0x8b2399c7510a4e 0x38ae59085c5053a 0x3bd670c845d1de9 0x16f4646820b1c1d)) (q (w 0x1b5a7cbc9f90afe 0x22f446d88e71712 0x161c2c28c8d1f2e 0x2e262bf85bd19a6) (w 0x14b43d98d9b0ee9 0x1b244738a1f19ce 0x84410588bd1212 0x16142b78c8d11b6)))) (q (q (q (w 0x15fc2de8cd30b0e 0x16fa2decb89092e 0x2e266398bb50396 0x39e43554cd38a2e) (w 0x3e663b3875f1f2f 0x1f627cdccc10d55 0x3e6e7cd877110d2 0x1b5c6738dc90d55)) (q (w 0x72c2e1856f0dc2 0x115428b83410422 0xd06432846f08f6 0x171c6e4c1cb1cf9) (w 0x123a7cec5170682 0x13346738995107e 0x153c1d288db117e 0x15bc7ce88771676))) (q (q (w 0x243416681cb038a 0x11cc1a085c70922 0xd0628b8b890a2e 0x219426e892b0a99) (w 0x16a42a744738a2e 0x114606f84509713 0x145c2e381cb1711 0x1682239c473121a)) (q (w 0x16fc5104f9d8ade 0x11cc60781cb0a2e 0xb4c60744738682 0x155c0e58c0e8b7f) (w 0xfd4635830d0686 0x23e448685171256 0xb0c60e455782c2 0xb4c6734c1d82c2))))) (q (q (q (q (w 0x3e7e1058dfe98d7 0x34427d0c5310f3d 0x1b4418688db1212 0x145c2e185851f3e) (w 0x122410586c90aae 0x145c64685170b8e 0x3e8e1088c8c9f3f 0x3e7c6734fa58a2e)) (q (w 0x12041864f9f9f4a 0x3bec5798d6a9f4f 0x3e7c45f8fa71492 0x145c2e385c30b0a) (w 0x154a7cfc55708e6 0x145c4ea8fa7917e 0xb4c16681cb19ce 0x31aa2abc5571f3e))) (q (q (w 0x105e0998417059a 0x236c49883430a99 0x170c0458dd50b0a 0x105c28b8c0f0b8e) (w 0x339a20bc4730aae 0x21e457c455780da 0x105a43cc13318de 0x122453745578aae)) (q (w 0x155c0a38f830922 0x1b4367841700da 0x105c43c86d7082e 0x2f141058c30828f) (w 0x2ff46b5441782ba 0x24ac0e78a1f159a 0x155e28b84910912 0x2a3c6c545bf8b7e)))) (q (q (q (w 0x236c48b48798aae 0x3abc6338e091212 0xb4c2df848710f2 0x366c3b948798a2e) (w 0x21dc65488db0a62 0x82c45e86c90dc2 0x5740b088790d1e 0x15bc2438557028e)) (q (w 0x145c16985bf0b86 0x155e28b82d31f46 0x1c72166c2cd1f49 0x1c143ae875f1966) (w 0x92c66045bf8da6 0x1a441578c7490f3 0x1c443ba876301ca 0x82c64c4af98f2e))) (q (q (w 0x2ea46158dd297fb 0x2eec7794c678ec2 0x12c463385310d92 0x2e24551855298cf) (w 0x14c4364820b169a 0x250c46d4b4d8a2e 0x153c2a984e91dce 0x9b40fe857d0f5a)) (q (w 0x1a4417b826504d2 0x18bc315869b0c6e 0x1c3c3b982af1202 0x6cc2d78b4d1a8a) (w 0xb342ab81470a2e 0x1a6e633821b08e6 0x1dba5a6c8691ca1 0xee455a4b899eb6)))))))))) (q (q (q (q (q (q (q (w 0x32842598e6b0b8e 0x145c20b84d313c6 0x398c24f875e8773 0x16842b785c108aa) (w 0x18ec31e87d50cee 0x1d9c73c875705ea 0x1e4a633c54f099a 0x240424f8c6b9d7e)) (q (w 0x18dc31e862b0cee 0x127c0728c769b37 0xbd4728876f0e0e 0x3943cd4c779b36) (w 0x2e2444b826d01cb 0x127c33d85df1202 0x398c1258c7710d2 0x2cec1d28c6708aa))) (q (q (w 0x307460782a90396 0x1a6c23985570772 0x92c28b8147059a 0x16843eb82f4983b) (w 0x39743c5876b18cf 0xee460e8a2098ef 0x11cc28b824b0d36 0x9b463343b98aae)) (q (w 0x1a6c07287148d37 0x307663d8c7281cb 0x127c175858513d9 0x35cc4f6cc9911b6) (w 0x1c543cd87b3091e 0x279c4f64c67874a 0x1a6c3b78df30eea 0x155c0a3847318ce)))) (q (q (q (w 0xe942a784cd059a 0x32340e288770aa6 0x7161dc85171cfa 0x7143d2869b0ee1) (w 0x51c28b854f099a 0x2cec5da41c5859a 0x31cc4f3c92b0a2e 0x6720e2c3b9038a)) (q (w 0xa3c63b86d51f36 0x36820cec54d099a 0x51c0ce85bd097a 0x1a4c22a82cd0416) (w 0xdec498854d06ea 0x12341dc8ab5176a 0x171c23985c307f6 0x155c28b81c50396))) (q (q (w 0x3945c4419d8496 0x51c2a684cd033a 0xdec1dc8bb5059a 0x11cc2e183fb091a) (w 0x7140e585c70aae 0x276c34d40e58a2e 0x3d442e387670396 0x276a0cec1470a2e)) (q (w 0x1d9c3b1869b17fa 0x326434d87b2838b 0xdec171854d099a 0xb0c2e183fb091a) (w 0x51c2398517038a 0x716072819d0aae 0xfbc5e48c611b91 0x714349848d0b0a))))) (q (q (q (q (w 0xee42ab8473033a 0x32643ba419d81ca 0xfec2468693038b 0xb0c2e382e30b86) (w 0x11cc28b819d0eae 0x39607282cd0aae 0x2ed40cec1cb1839 0x3961dc851701ca)) (q (w 0x20ba147c677093d 0x39e42a982f5074a 0x145c3ab875f033a 0x2e220cec1cb0586) (w 0x177c3ea8297016e 0x127c33d867518ce 0x51c1668455033a 0xfbc2b58219074a))) (q (q (w 0x205c43b854f099a 0x154c1bd848d1cfa 0x170454a81cb0aae 0x3942b784730a2e) (w 0x3262161c24b0772 0x31ac51187a105d6 0x375436982c310d2 0x15ac10c8e7d10ee)) (q (w 0x154c1bd848d07de 0x11cc0ce81cb102e 0x145c2e084550aae 0xee4072856f152a) (w 0x6761258147059a 0x67428b89e70b81 0x3961dc80e50ade 0x3bec423419d80c6)))) (q (q (q (w 0x275445f80e5033a 0x6761dc80e50a2e 0x6742e381cb1f4d 0xee4072851713aa) (w 0x211c484806281cb 0x171c2e183fb117e 0x67628b80e50552 0xaa45da82cd10f1)) (q (w 0x72e1dc851701ca 0x1cdc64c86ab0f65 0x154c10581cb08aa 0x674246869306f6) (w 0x170c5da856f07f6 0xee407282a90b8e 0x145c23981470aae 0x94400a824e81cb))) (q (q (w 0x1e7c1758d00802b 0x21fa0a3c1331d3a 0x1bdc2138a6f11b6 0x676136826b0f5a) (w 0x154a0a3c2ef028d 0x1d320e5c515075e 0x6760ce82c385ce 0x1e5431f8f911c99)) (q (w 0xb362508e730cf6 0x1d8445087ff1d01 0x137c0b18a7f05d6 0x39405082cd074a) (w 0x67475482e70e9a 0x1e442c583ed0f3e 0x29ac61089390dee 0x72c63d889b14de)))))) (q (q (q (q (q (w 0x35ac64c8147095e 0xbac394419d8f52 0x86451a41cb813a 0x12bc0e58251184a) (w 0xb0c3b087a91932 0x19dc24e845514fe 0xbe431b863d0c42 0x58c0fe8d6b028e)) (q (w 0x1dcc0ce820b041a 0x72e3d48c9900da 0x1b43b9826b0585 0xb0e3d48c991002) (w 0x1d841688d451c71 0x1e543c88a99068e 0x10a460b8a7f1ed2 0x24e432684190846))) (q (q (w 0x1e7c07e8e9d00c6 0xb0c17c81cb0c6e 0x16340fe8d6b028e 0x674105820d02c6) (w 0x3264400806d0ee6 0xb447a941478f52 0x1d843ca8a1b0e1e 0x236c3cf85150d4a)) (q (w 0x10bc53784210582 0x51c37b8427085a 0x83410581630b1a 0x1b43b9819d03fa) (w 0x1ea464c88011ad6 0x676294874c828f 0x1d6a0e5c33b16c9 0x4d609a811f090a)))) (q (q (q (w 0x1dc2160cc990db5 0xb0e2428f831aee 0xb0a166c1351ed9 0x43c24282cd1b62) (w 0x4d609a86c705be 0x2ba2161c2eb1c4d 0x49a166c3c5087a 0x1fc4ab43b990ba)) (q (w 0x1fe5af8b5d1b5e 0xfee2848a491515 0x1da2214c5710d29 0x1d5437f87bb1b9a) (w 0x2bac1c48498887b 0x199c07e885b0ce2 0xe344338b22891b 0xf14246843b070e))) (q (q (w 0x2dcc45c8cf2870f 0xe1e22d8386871b 0x27da147c28f0d39 0x32543d2448d878a) (w 0x137e4688ca48933 0x1dea2abc26d05e9 0x155a2dec88b124e 0x18845b946939d66)) (q (w 0x1a9641682f88d2b 0x1692394c26d0a7d 0x36823c8c40110c2 0x38fa3d4cf610fee) (w 0x1b3466d87f781de 0x2a4436748178daa 0x1fde3fb87ce905f 0x3642423ce550f3d))))) (q (q (q (q (w 0x204061801d11c2 0x3cca057c0af0812 0x1ce43b08f3511de 0xb9c36485311856) (w 0xfc45d38d8105c2 0x1024057808107b6 0xc2c5d18de4815f 0xc32061c3db07c2)) (q (w 0x36b4259895f079a 0x7426588e11196 0x2400e80c310bb 0x28dc2048081015e) (w 0x2bc4ff8a90815f 0x21f2057c0811b02 0x3d0440380c388e2 0x218658f813305b6))) (q (q (w 0xf0404c8347102d 0xb843638c2f10c2 0x205e0408409015e 0x3442433cb1d0581) (w 0x219c1d187d11612 0x205c58e86c90006 0x2bc040840907c2 0x205e01f83a287c3)) (q (w 0x3ab41d2884d1c9d 0x31441d14867963a 0x113c22a88670cf6 0x2641e6835b102e) (w 0x2043638c2f10c2 0x2be05783e10812 0x20405783ed07b9 0x14468940af8812)))) (q (q (q (w 0xc3c1e08b69080a 0xf7622286d306b6 0xf747a08471100d 0x1e2409143dd85b6) (w 0x113c06f80ff0282 0xc3c16d83c107ba 0x1b1c04c86d306b6 0x20458f80af081a)) (q (w 0x9400480af081a 0x232a057c081015e 0x944708801076a 0x2bc04080cb003a) (w 0x32c012802310ba 0x1621eec0af0102 0x1d5a02cc02b01ce 0x10021f0c5bd1116))) (q (q (w 0x1b4a222c7a112de 0x16f604c83c1135e 0x11142de85291e41 0x238436983c10132) (w 0x9446583a507ba 0x2bc04080cb003a 0x355406b81d0888b 0xc06284450266)) (q (w 0x110c2238dad07ba 0x32c00e80250746 0x8c42e80af0102 0x2bc04080cb004a) (w 0xc2c1f781d0803b 0x1e642918794815f 0x1b5c30f849e818b 0x20400e8b1e83a3))))))) (q (q (q (q (q (w 0xf765938400803b 0xb021f7c05115a5 0xb74795444585ba 0x76204801c8b7b) (w 0x7240bc35b16d1 0x110c5d3485d85d2 0x17c0128b0c8887 0x740408409018e)) (q (w 0x204439402590ba 0x7401280b313a6 0x20434b8b69004b 0x941d140c7803a) (w 0x2294063801d025a 0x7404080c7020a 0xb7c70d401d93a6 0x102c20a87f4804b))) (q (q (w 0x26c42187388103 0x26e0268351029a 0x1ea404d803f0101 0x102c06b87df082a) (w 0xc06080cb05ba 0x32f46a5409b85b6 0x1f7a06bc09b018f 0xb3c4b58cf50a16)) (q (w 0x53414282130602 0x4b426b8ca8825b 0x22a096c2dd0d92 0x44c08e865301fe) (w 0x107c272804d16ae 0x151c4a284210fbe 0x472204c0950006 0x2543ef8afd009a)))) (q (q (q (w 0x8440b18409083e 0xb740a682db1a6e 0x3d0c48b404d8596 0x12c0898047008a) (w 0xb2c02680d51052 0x35c16e86c9025a 0x32c060814d0136 0x1902025c2db0006)) (q (w 0x84428c404d94d2 0xc2c1a980b88137 0x32e1bd89688183 0xc2c1838b19149d) (w 0x35e3e5897881ab 0x44e09b80ab1c49 0xdbc0688f1301a5 0x4de2038b8c825b))) (q (q (w 0x273a204cac514d5 0x77c17c42938526 0x7f47ab440b84d6 0x9b417c855709cb) (w 0x287c638869a8a33 0x1a3c70384cd0552 0x10da320c5090a9e 0x368234bc4ad14d2)) (q (w 0x191c21b485d9542 0xc7442e4861895a 0xe54449485d86b2 0x135c5e08325174a) (w 0x267c0b18b571612 0x142425682a1131e 0x2882433c50d0a16 0x21ce2848acd158a))))) (q (q (q (q (w 0xd643f78acb14b1 0x1f460f487987a6 0x1fbc4bf8f490216 0x21fe1e988791226) (w 0x222e28180df1cd1 0x2e8a44dc4cd1f39 0x12b46c148a182e6 0x12b45718ebc914b)) (q (w 0xd646d988f4924f 0xb8c03f494587a6 0x1a5c7b2495f895a 0x239c45e86a292d3) (w 0x1a8e25689911922 0x584111881317b9 0x15fc5328a6a9027 0x25be1578d6492d7))) (q (q (w 0x1fd618e84110fe9 0x1fc24c7cdcb1085 0xd84453884d0b02 0x2d6c43b8b350a1a) (w 0x2d6411f82a502c6 0x1f740c885670ada 0x12b401080050006 0xbfa11fcba302f2)) (q (w 0x294c5ed85530386 0xc343f98b35076e 0xf6c3fa808b17a6 0x1f740c8823f1636) (w 0x5dc00284ad0042 0x16a411c423f9746 0x1f74256823f05ff 0x10da11fcba302f2)))) (q (w 0x2e8c0f983b7966a 0x1fc611f84ad16ae 0xeda4d7c3d11581 0xc1c4cd43b7895a) (w 0x323c39e8bdb09ce 0x28bc5ad82231366 0x64425683b70092 0x88e3f88ba30fba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,767611684168065468537604784168),(11,103375185313601849316196424),(14,14161666199),(15,4685783854137226491796772124737650),(16,127008760782983),(18,123155973865505),(19,8560329705972183711912),(20,55616786528941771532173446),(24,6368939076971017257972522568499240),(25,2332739578539458082276755456507936),(26,1393949039022681677936019624959045249339228186),(28,66498447197157976790245524),(33,8892299034010014261387),(37,7121154867514808877195),(38,1085496717980836020),(39,544759813501309575274909819018),(44,23576230405468593735196678),(49,139103657795805),(52,86448526531346436739768339),(54,139104932995265),(57,34456525915544701768908806),(58,28110587807869520008265734),(59,4462669911486872350414054800588938),(61,37480131907821365780611100),(63,8338914727845095194738),(64,968387729607024782),(67,950361788171845811),(69,995415378846400626),(70,76473708761182573486997692),(73,66497856869814173953056908),(77,1085481873164476589),(87,64383085141140371361923210),(88,118207768879242),(91,1693419987324641335),(92,8117553798412569755763),(96,8670960626972396986483),(97,8302021235297884545177),(98,131956832157786),(99,16107815105),(100,1139539913039519931),(101,9298244509318241820877),(103,9298086840439994327101),(106,1085491219013042333),(107,11843075425293813653526),(114,139104395567159),(120,27202970889757340920266758),(124,707150362641645626),(126,3383643),(128,8670956116774760177821),(129,74959267578856266007511130),(131,986399381619105906),(134,856729468851143229779579912251),(135,105563586494497),(137,26296534919090934823247901),(140,131955221282874),(150,46524866317128407663402115199007801350),(154,139103053217825),(155,126457998794886),(156,4612122900030191558685),(160,105563720744993),(161,1008911880117485601),(162,1008911880251736097),(163,1139547610627752038),(170,4888575760105759737261836163317912),(173,1819489987075645487),(195,52174531574125303540517569615538561070),(196,53174921293809348404454691480333893642),(202,127006882013353),(206,126456051884086),(212,15089792466903625818127),(219,19109802617489906538005272892369387551),(221,121509995208846),(222,33853944816841031007215656),(226,128655746777152),(229,15503794342),(231,1121528813870252205),(232,12987642858157554401312),(234,792352958149339777467081490464),(236,6369444173129812637842476311650351),(245,71335294263840300300902575),(247,100067437764751),(255,3579078222949680152605),(256,557139214004911407455953731740),(257,8634085146075185004577),(260,4132304886632685076520),(267,131954281717937),(273,71032915311551294041317490),(274,102816485367922),(275,99517816004722),(276,100617327632498),(277,1017931725836279922),(279,837769598330101875),(283,1884366),(284,9187577556224219463794),(286,544749839051600474697813344396),(287,71032915311551294041284722),(289,66498631651092863611306141),(290,139104060121269),(291,136904768463029),(311,11437526291494759424041),(316,9187564043223428407410),(318,75263897376242569917702327),(320,963853886832238615),(323,1121528811319795827),(326,9150449855604658192552),(327,1670888794243072032),(328,6491138615640113003696900110884896),(329,767549120744280908782603853851),(336,9298276030114096889970),(337,851278747542053002),(352,1917102),(353,16107815071),(356,139101174472872),(357,106115557032093),(358,4243165518152532705302),(363,623997044324473749823011897524),(383,9187537022728061501554),(385,1103511116020621519),(386,220457719136328),(392,1121523314097250473),(394,4612231017211802427484),(399,8670956121173276352647),(403,8486470663288824971398),(411,1040455773166362759),(412,76473450466227095982366896),(416,9335137989215363416119),(418,66800678634040638034854036),(420,38386042735230309766337391595998986354),(421,1032495794575179479080858001434),(426,1053963273782313099),(433,579422437386274564424498511987),(437,132506251927705),(449,9298244509318241714317),(451,4612203985716957077583),(454,284755831075917288663650066470),(468,131957100331066),(469,83566574952471),(470,1058469621920293062),(475,129208119804018),(476,3210102781589172961294),(479,8855446083207043825806),(485,118211795902578),(486,120410819158130),(488,117112149532786),(489,120410953375858),(491,118211661160562),(492,120410684416114),(494,29319661228462737220427798),(495,8043748803866770071667),(496,1135012671697158205),(500,28110329535413350150782982),(503,43222492662000807533862934),(507,75264524642103368145567896),(509,9335174030111171895410),(510,103371201177208933120139334),(511,188030649032774),(516,1121528813870309583),(517,96716463893623736394522639),(523,75264524664630714949877933),(530,1085491219952566425),(532,37783396492984790827851801),(533,15101165721),(536,136354475983053),(537,1540278906014588953),(539,129208120082546),(542,5111781294601472406989464989786182),(544,284753715308100463677694885914),(545,995413179554685074),(546,1917121),(552,990912328101421083),(560,1837537373954220104),(564,37480131907821365445066780),(569,1139543211574140983),(570,66196547657538609962229900),(574,9335174025712856998109),(575,9187564039927443488925),(577,34759975013187610843996185),(579,1139527816330846322),(581,9298276019114752237646),(582,12618090910408098897945),(583,136355147006072),(584,1139543211641249949),(585,138554170261628),(588,9298276029017134923869),(589,37783396492986988307562525),(593,29319845736432572427624479),(594,1080977723311267982),(598,129208120270962),(600,15436898419),(601,15705333875),(611,574474002033364376239985836209),(615,29319845736435318991872026),(616,1621353595046060072),(623,8634004066987234681004),(624,76473450479738444485828722),(625,113260301246479),(626,1139543212646965297),(629,126035128862779262621941786),(631,940939013525403961419945697309),(632,13651113095330942828587),(638,8670987641972487217325),(640,9335174026812368273522),(643,9335169526511208890573),(649,1058458625931321514),(652,792358098593123057195991621664),(653,9335133493865563725938),(654,9298244509318241714380),(666,14462751815227515977774),(668,114363102224523),(670,37783101264017565484982304),(671,4464621025926280839200),(683,11806461178467179749408),(684,41875712444610676883501047702073311264),(690,134705409581170),(691,134155586912370),(692,134155586650226),(693,134154512908402),(694,124258908258418),(700,36272091640008665385730100),(701,37481017459623294560436276),(702,61479310120983581885907971940762877992),(703,139104933027954),(704,136905641074802),(705,136905640812658),(706,139104664330354),(707,139104664068210),(708,76171477279255118063509618),(712,9335137989766931775669),(713,1135043461982617715),(714,9150688572223633391731),(715,1135030266030686301),(716,1135041810500321395),(725,711654509138894875),(733,86445058993852977741291542),(734,1966273),(735,554663031953063580395096195127),(741,213856219643910),(742,8486466158039661658246),(743,218254266155014),(744,76473450484245343788908701),(745,34456525915544702910005266),(746,222652312666118),(747,8782716688776668839248514517295126),(748,224853617901608),(749,3449143),(750,3514655),(751,3547451),(752,37783212025555599678210098),(753,86748065148960638278828054),(757,3449113),(758,3514649),(759,3547417),(760,100061396852759),(761,963870386419859479),(762,3416349),(763,3383583),(766,128105185640615),(767,3547423),(768,216057524879400),(769,33853944816841031007174696),(770,216059672625224),(771,1747449987975569480),(772,14610325767817192390702),(773,990912328437547147),(774,162181455118376),(777,252565158260658866960564805638),(779,1013430876330533017),(780,1139547609620996210),(781,3186995),(783,138553095626845),(784,3383607),(786,10588683330128273858582),(788,3547447),(789,3383611),(790,3416379),(793,1693419988129865753),(794,130307833077937),(799,3547457),(800,5132046387853694033956232042569760),(801,3099395317538511470598),(802,3219811),(803,1085496717980950733),(804,3252579),(805,222656742391880),(806,9187564042676491477199),(809,1062974317032202355),(810,1585335794821455904),(811,3383631),(812,3383639),(813,1544798451580813362),(814,34760196396652087761698838),(815,3514711),(817,1917134),(818,27808651527870649867649038),(820,3514715),(822,4612208489316584226848),(823,124829265653053476420935767),(827,3514721),(828,616562451916671906465533198450),(830,72844901912760708811284618),(831,623996742093032377856596467912),(832,37782326473739374294351901),(837,277331515939561721610983522310),(838,1139539912234213546),(839,1139543212648005808),(840,11806208973589243494429),(841,36573585126059736060846112),(842,15237528551280588808230),(843,1085496718316396658),(844,3416435),(845,36574286156377732552253472),(848,8080637788417044865139),(849,76473450479741743289262194),(850,1589806406348177440),(853,4464634536726974890016),(854,1950089428668399638),(857,225331384312115152915699851293),(858,19109802617489906722472713629464903711),(860,3416445),(861,124259646742642),(864,3383667),(879,1121525515335147634),(884,1116992773347090489),(888,7896044219949998620695),(908,106108710928407),(912,5111677307638172462085565896876110),(913,34759975013187610843996182),(916,4464621025926280831008),(917,96723215973969593341706272),(921,131953946181686),(922,113262583988288),(923,128657894260832),(924,16108011694),(925,16108044462),(926,124259109585010),(927,6863008486290155315225),(931,1085496716772851885),(941,123155906756641),(950,103371201321342812893478934),(958,4340945741489597362302450498011150),(964,1292580927314640918),(967,8043744286519219970071),(968,4464580488033217216534),(980,8892299034010014236811),(984,128657893621807),(990,131954280636463),(991,136355549659256),(992,16108011726),(993,1966310),(994,14228791499),(995,113813010628689),(996,113813011112078),(997,2629919),(998,2398346975798534291481),(999,10551947470165694996502),(1000,783720354011013254),(1001,1292568830941724704),(1002,3449209),(1003,3088705),(1004,596758433233301089616807788576),(1005,8264979067335235330075),(1006,1058473471284658290),(1007,14430077081),(1008,3579028655864109285398),(1009,4464634536726169583648),(1010,86744006617556545591042070),(1011,8486484160886587252763),(1012,2892063),(1013,1589849285690908694),(1014,3088695),(1015,1058466873409683663),(1016,71032915311551294041669746),(1017,74962256311735308865028210),(1018,1040455223410811022),(1019,27506087995559712257204246),(1020,86441553801713007995387935),(1021,708131022280062442320593084447),(1022,8855301932278463569979),(1023,114363101405199),(1024,16108044518),(1025,10551947470165694996494),(1026,309519467786282299260091490318),(1027,123158188507169),(1028,113812808974422),(1029,842271545871089778),(1030,34456378341592113233592338),(1031,11437526296992653131814),(1032,11806479192865622130736),(1033,41875712476803164821712551397477662834),(1034,10551974489564368805902),(1035,986402128183541899),(1036,2629947),(1037,8154325639884241059904),(1038,1139543212648366288),(1039,7490080713748104462364),(1040,1040449725315334286),(1041,1013430877135569050),(1042,1044962122311065775),(1043,1139547609016713330),(1044,106115288629401),(1045,3121505),(1046,2892097),(1047,105563720712225),(1048,1292586425543950368),(1049,309520072249192106574746091552),(1050,120407060603014),(1051,2842939),(1052,2580767),(1053,37783211917454912755327005),(1054,8265136760946588352608),(1055,4464634540575601328160),(1056,1013431426891784399),(1057,1040449725382910154),(1058,1139534414675706009),(1059,128658297323616),(1060,1139531116141191322),(1061,1040445326933483655),(1062,123709286916303),(1063,4464634519132641361952),(1064,2629943),(1065,1445686270402805782),(1066,1032479775902164654429017956383),(1067,2810167),(1068,16926990787607296603275286),(1069,3449175),(1070,8892389116448727556303),(1071,3210048751038095417370),(1072,1085496718316494962),(1073,2547999),(1074,139103053766856),(1075,337600155786456954053610983942687011750002),(1076,9150593972441799458873),(1077,113260301787166),(1078,131955221053470),(1079,131955221332032),(1080,1589806406616612896),(1081,626470506330044367624853905523),(1082,1139547610090455154),(1083,1062978720179241074),(1084,72846451587902581052252274),(1085,3416411),(1086,1013430876330262681),(1087,4888642612495138361615667000754290),(1088,1085494517078286505),(1089,7674777888649368551558),(1090,2398324453952106733582),(1091,126457662914590),(1092,128656686170142),(1093,94909347827387610566189106),(1094,8486340029205837258813),(1095,113262583087151),(1096,19647110820264355939139598),(1097,132505111175335),(1098,9150670557827942449320),(1099,9150404801458388541468),(1100,8486340030308973068315),(1101,1693488165703065656),(1102,9298167939323516395550),(1103,132503232192687),(1104,8671010155020405497970),(1105,1135039063399211180),(1106,71032915284523648158122098),(1107,1040445877024571527),(1108,284755830743754298146871984154),(1109,1445719259778662450),(1110,9298244509318241452204),(1111,70730683825120790760251596),(1112,1116998273120780461),(1113,864792845160399020),(1114,37783211921949166198521888),(1115,986406530055766216),(1116,3039543),(1117,10551929453568162258958),(1118,98967926169768),(1119,132506252378321),(1120,1918659564040838266886),(1121,1693419988063002680),(1122,3088755),(1123,124528251687765580307496985),(1124,9150639008432972570679),(1125,114363102060679),(1126,111834936590378910347878450),(1127,69823804902845401987997718),(1128,1085466478122492076),(1129,76170591763467142023053466),(1130,1116976274834137143),(1131,19647221536763092773609498),(1132,72846451650959024357851345),(1133,132505379938511),(1134,794828234982557883416661385238),(1135,129207784136843),(1136,1058466322848465038),(1137,8892393616199191724208),(1138,129207784038539),(1139,1139543212648317098),(1140,1666466560019808306),(1141,111834973429807369564209202),(1142,5131994359914374330721875517505558),(1143,1139544862318485724),(1144,7084369466306188484638),(1145,71032730754029767500349595),(1146,1139531116342493384),(1147,986406529451647123),(1148,136355884990579),(1149,139100838338653),(1150,139104060407989),(1151,9335169526510470668403),(1152,11585073225236054728730),(1153,8523364152535823220878),(1154,1103499570611110003),(1155,8634058125577939419334),(1156,1085497268072218825),(1157,132506722107441),(1158,139104597278893),(1159,113810124955694),(1160,138546586230899),(1161,1058466323049865370),(1162,1139547609218121885),(1163,15705161775),(1164,981902925864427635),(1165,1139540462862172328),(1166,792356585627693820369307140151),(1167,986406529451376754),(1168,1040449725315760270),(1169,968390482010407111),(1170,123709890977992),(1171,71032915266509249380204658),(1172,9335137998015349202993),(1173,1810641),(1174,936862535503962271),(1175,968388282987135177),(1176,9150670557827942711496),(1177,16980254908),(1178,15101255884),(1179,1139544861915750605),(1180,16711950540),(1181,9335174025161289031864),(1182,1085491219147604166),(1183,123709823721632),(1184,139104059367485),(1185,16980476117),(1186,9335110967620418527346),(1187,3579082717203525926944),(1188,15089999637986056478759),(1189,1017933926604423282),(1190,91819019985034),(1191,1058466322915647686),(1192,1139544861244612796),(1193,118211594494102),(1194,157786428899360),(1195,986406526230118514),(1196,10551929440923711389721),(1197,124807925784691),(1198,27808651491856696322809878),(1199,71032915284528045936205938),(1200,1292566082363932698),(1201,8634067138824709456076),(1202,16926990841650492131688462),(1203,563003284097794077),(1204,8892389116448727548018),(1205,9335174030110165229682),(1206,1121528813870252208),(1207,11584848044704326213661),(1208,3579060207452397240342),(1209,132505110650929),(1210,931027632500442595833430671385),(1211,3579028655864109285390),(1212,10551803340134145040406),(1213,1040449725517127830),(1214,12765709902292852490266),(1215,114363102093451),(1216,3579082731498653351962),(1217,9335038907277064642675),(1218,1139539913509396685),(1219,1139539913509298381),(1220,27808651527870649867649046),(1221,26296202859679909463449626),(1222,8486466158589753491595),(1223,8671010169866900078799),(1224,1085494518957400233),(1225,1585320400450560032),(1226,128657894522976),(1227,8670987639222433071242),(1228,37782916774043986778521632),(1229,76171182131349938308202610),(1230,837765199746654355),(1231,56221766037669437796352171),(1232,114363102478471),(1233,968389382498762887),(1234,5050916748228279694518374927663136),(1235,1085491219147604103),(1236,8486466158589753508040),(1237,1558357077675171922),(1238,10551929453568162258970),(1239,1121520566324584562),(1240,1121523315976364201),(1241,1121520564311597170),(1242,71032952232058840738758770),(1243,1044962122311319758),(1244,1040455772629491847),(1245,8486511180284925698087),(1246,8486466158589753491531),(1247,1139547610761887858),(1248,9187564045424532250829),(1249,1058469622188794066),(1250,1711502556964552764),(1251,1121511768218574962),(1252,12765561280205473407007),(1253,1058466873409683661),(1254,9298276030116244635762),(1255,11437373169657520209951),(1256,8707921672962785788108),(1258,1139540463198052466),(1259,1040449725516537879),(1260,8670983144970466771151),(1262,1139528917520367730),(1263,98416425255046),(1264,37783211921946417352228890),(1265,1121528814205984976),(1266,9003029041347177382002),(1268,72846488431799445993488416),(1269,66496823744058005826723980),(1271,76171514199766513923891408),(1272,1292568831210225696),(1273,9298240006267967611082),(1274,76171182131347190535807180),(1275,1540278906819895321),(1276,76473450479738995382894798),(1277,13651113095330674655303),(1278,8560329705972183736494),(1280,1058466873409667279),(1281,86749319824808418597928985),(1282,32947139645564275264667654),(1283,626472924513770032253898473670),(1284,120960977616923),(1285,120410079993883),(1286,9335174027361318961352),(1287,10552235715936553009183),(1288,12765709898993713274909),(1289,1139543212648267957),(1290,3039579),(1291,837756402579759239),(1292,75264524664630714949877934),(1294,127558852821031),(1295,139103053611165),(1297,4543710409148386094868209466605594),(1298,1085494518957547718),(1299,1085494518957662409),(1300,111838699131638170830815282),(1301,132506990485703),(1302,76171477279255118197964914),(1303,1062978720179503218),(1304,1139534964968824946),(1305,1044962121573015718),(1306,1139534962686836850),(1308,37783396492990289057120288),(1309,1058466873409265803),(1310,134702188298408),(1311,14905428604010761609222),(1312,127008761258150),(1313,66196141802114400741752854),(1314,71335294367430789385797746),(1315,29319845686869884500394006),(1316,139104396075209),(1317,1396214294534086678),(1318,8670983144970533838963),(1320,777500097263769101223275757627),(1321,1085491220020125856),(1322,9298244509318174605513),(1323,139100906021032),(1324,121510733349021),(1325,32038452888361113923944458),(1326,32038452901873012317683722),(1327,1589839395187032124),(1328,13023964301730452537376),(1329,37782916796570231252451357),(1330,1139544862318362829),(1331,1058466323184050376),(1332,1085496717980852429),(1333,16711868620),(1334,1121523315976560841),(1335,16711778457),(1336,1085496718383653069),(1337,1139539913106604205),(1338,11806479192865622130720),(1339,990912325082046578),(1340,11806479192865622065184),(1341,1139547610493149365),(1342,1139539913106481325),(1344,1139539913106366621),(1345,1916975),(1346,864788446912536744),(1347,9335137998015416770772),(1348,37782510941170765541015584),(1350,5050916748228279694518374927654944),(1351,9335169526511208620205),(1353,130306826453197),(1355,986403230916870298),(1356,76473745654662473360932978),(1357,76171514199765411257778348),(1358,1044962122311327951),(1359,1035945575999725770),(1361,139104597410001),(1362,8302021239149329752179),(1363,1058462474557808840),(1364,986399382491603098),(1365,1058470171206344843),(1366,9335169526511544565974),(1367,1040445877025063113),(1368,8265069192108837552161),(1369,502641438239300500158173913110),(1371,1842034374364004401),(1372,113808983597131),(1373,69823804979453883109982376),(1374,14832722120),(1375,1058460275534192779),(1376,1121520566325100658),(1377,9298244509318241714379),(1379,1058460275534569670),(1380,76171514199766512648708300),(1381,1085485721589465289),(1382,139104396075212),(1383,5132063720829772909830683879964879),(1384,1085497268072095913),(1386,1040455772629557383),(1387,1044962121035858055),(1388,1044962121035997319),(1389,119860928594035),(1390,1040449725315375251),(1391,1117024664487215302),(1392,1670883296013762582),(1393,15168348274),(1394,1067469673812541582),(1395,1121530463137489065),(1396,1540294300586926102),(1397,1540294300586926150),(1398,37783396492972694723559456),(1399,27808651550416138681237526),(1400,4766908538978287230469930816168050),(1401,1139543211507310793),(1402,8523382168583667310797),(1403,139104932864221),(1404,38884340917427581238689006064270499872),(1405,16926990841650492131713038),(1406,132506722214088),(1407,11437373169657520111647),(1408,1121520016166494365),(1409,9335174030110903509197),(1410,128656686366774),(1411,711652309847171095),(1412,1058472919582457970),(1413,14020088505352482938909),(1415,968387729405624455),(1416,1842004685268148230),(1417,11806479223652350337056),(1418,1747432393037717551),(1419,37782289463144991374442527),(1421,129208120156274),(1422,932356186829086859),(1424,139102986346675),(1426,1040430481714544807),(1428,126035128903319903525101618),(1429,120960977551507),(1430,1121528814138876129),(1431,1044962122311000233),(1432,74961702841849758124081304),(1433,515045625596326953934933082138),(1434,129207784546474),(1435,8671010163818982113394),(1436,1121520564580032626),(1438,10551947455322220896270),(1439,1040448076048335047),(1440,76473081472792229632860314),(1441,1139531116342476954),(1442,986403781008212107),(1443,932341339932188810),(1444,1085481323207401670),(1445,313091682872998208164800610350533086134406),(1446,6490985159134950370192605347315744),(1447,7084094723635081052192),(1448,1008921229322182856),(1449,19647073926779507122053142),(1450,19647258443765338347929626),(1451,8523413684433464967302),(1452,8338874179505261527154),(1454,1017933926738837618),(1456,968387732626915470),(1457,1017931725567844466),(1459,1040455773166624934),(1460,986402131404865678),(1461,69823804979453883109982342),(1462,309512515282083774287235506190),(1463,544759813427198308464242081834),(1464,916113412467674390415538610231),(1465,11437499272096421175334),(1466,76472675576862014193336434),(1467,76472638732920062094139546),(1468,8080637785666051260531),(1469,1540278906819895327),(1470,9335038901779036323954),(1471,9298244509316563935374),(1472,1121528813870399654),(1473,616566986015761318276620468338),(1474,1040445877024710791),(1475,127007486189734),(1477,1049465171377447046),(1478,126458200121478),(1479,1121528814205796553),(1480,1966286),(1481,1058469622188712090),(1482,7600896314770914394139),(1483,8855274911783164182555),(1484,1585335794820972573),(1485,708167596529302768272017711126),(1486,1085496717980573866),(1487,123158187483167),(1488,26296202859679909463449614),(1489,1058472919313989746),(1490,1058473471284396146),(1492,1139539913509134509),(1493,1139539913509036205),(1494,1085495068646342832),(1495,8264979100320718872634),(1496,1139543212648366256),(1497,8486470661086043594866),(1498,1139547610761625714),(1499,1135028616763613340),(1500,9335137998013873062076),(1501,1085496717980590253),(1502,1058466873409249419),(1503,123159598211278),(1504,1085494518957547689),(1505,9298244509318174744777),(1506,1121528814205984944),(1507,66499000698567076326113426),(1508,1139544862318485692),(1509,1139547610761887925),(1510,1966159),(1511,1139544860908757149),(1512,1121528813870391469),(1513,129208120057970),(1514,1121523315976298665),(1515,5030631863957386563715866889134251),(1516,65894353330339971014918343),(1517,8892398125847945208020),(1519,8892371091604051705991),(1520,1121524415823773900),(1521,1058466322915647630),(1522,10551803340134145040398),(1523,1121528813467689120),(1524,8892344068353730928655),(1525,8634058125027780444298),(1526,623997044324487282064853745838),(1527,1139539913106628796),(1528,1013424279126278301),(1529,1013430323420307610),(1530,1013428127551463581),(1531,123709890978007),(1532,123159665287320),(1533,1581110),(1535,120406858768467),(1536,1058466322848104590),(1537,9150666051479267508390),(1538,1058466873409658961),(1539,8707921672960638042284),(1540,9298240006267967209642),(1541,76473561092630749182853276),(1542,8671005660219421343883),(1543,9335169526508390031475),(1544,123709890945181),(1545,9150566931049000927325),(1546,9150404784419448447030),(1547,8486515701484189466785),(1548,8670960626971792859293),(1549,1080990369574109323),(1551,995413729243398294),(1552,9187564032779678744752),(1553,71032878391039350506381512),(1554,11437499272096421175318),(1555,3039519),(1556,1139547610493157490),(1557,15705358383),(1558,981886983817388059),(1559,963857191877664907),(1560,75264524642109965081100456),(1561,1139534963089514610),(1562,11843201538727830872090),(1563,11806208974138932191257),(1564,131957100642400),(1565,123709890470041),(1566,1824026575072108616),(1567,1842038771873669164),(1568,1058466322915647623),(1569,1751932692720738310),(1570,8892389113150192607367),(1571,1121530463808970936),(1572,9187537021625127215218),(1573,1085496716705767594),(1574,1085496717511073962),(1575,8338910223695174844530),(1577,1013430325634900122),(1578,8486515704233438339277),(1579,1418650926796947470),(1580,25390246441298027364966406),(1581,1751930493697449994),(1582,1441249191900184608),(1583,235851754471456),(1584,1099007517198532722),(1585,309514329630138465305336471574),(1586,9335137998015349260457),(1588,126456722620463),(1590,224307486441571),(1591,1121528813467697312),(1593,1139547609687761010),(1594,11843327642267988451354),(1595,5030547671036954320631944035401760),(1596,1058460275534569614),(1597,16175046832),(1598,15975290227836303171598),(1599,17833574498879822037737478),(1600,3911169165217732329512),(1601,9335174032310597722319),(1602,1085495068646301872),(1603,1139547610829119713),(1604,129206173704365),(1605,1058470171944542347),(1609,33853944816850376856051752),(1610,9298276025712023183453),(1611,103670001262959565684015136),(1612,1425515),(1613,517286689366230118061172669833153459150879),(1614,8523382168583599734931),(1615,1860102650419666975),(1616,1121528813870096557),(1617,123159127523375),(1618,16108044494),(1619,131956429406289),(1620,15436726319),(1621,9187564045425672847533),(1622,75264635291046463315312792),(1623,128656686120984),(1624,10551893420373096783894),(1625,3579078225698190778397),(1626,8707921672962383143112),(1627,136343804387383),(1628,1540340481685938263),(1629,12654858277971051143182),(1630,16107814959),(1631,100063678832697),(1632,136352328237113),(1633,1062978719373934731),(1634,11806208973589243486237),(1635,1499249),(1636,1966127),(1637,86742825904327641916506138),(1638,1687599),(1639,129206643695786),(1640,1687726),(1641,9335174030110097776754),(1642,215421213946507966182341214239),(1643,299610809168213914324107051039),(1644,131956630470770),(1645,10552519497137359413270),(1646,8043618185727237677083),(1647,74054565611136138632970388),(1648,1085494517749383337),(1649,1085494515601842257),(1650,626464459819058608748285313172),(1651,123158188490785),(1652,61961580816872893132931112),(1653,9150512902143969075257),(1654,66498779238544706291048588),(1655,9187564045425673101465),(1656,1950076232918024206),(1657,111829881506892948957519927),(1659,9298212975316300472413),(1660,616566986052654815771499258056),(1661,1040430481513177223),(1662,9335110971468507898056),(1663,1139531116342124698),(1664,8486367051903113371681),(1665,9335174030110903369933),(1666,9335169526511544524915),(1667,117651435413527),(1668,1139543209829310579),(1669,86871888371745),(1670,8670987648570161209459),(1671,10551974491763392094230),(1672,1884207),(1674,1008911880251703329),(1675,1035945575932190859),(1676,70730425570698808674344991),(1677,9335137998015349399721),(1678,9298275991627162722397),(1679,9298086840441269624910),(1680,76473450479738993033724076),(1681,34759975013187609233186838),(1682,2535585958705792232934540560678944),(1683,61356379956211997005307926),(1684,9298140900131283918875),(1685,136354475909272),(1686,9150666051479267893455),(1687,1058470170803527819),(1688,1040449725651345550),(1689,8265123232005697019962),(1690,596757829619378413292138127536),(1692,86446239585456102966550550),(1693,1040455771018895529),(1694,9150670557277851410639),(1695,1085484072322023566),(1696,11585046203638290464813),(1697,9298140883638609731611),(1699,1139534415481405600),(1700,1499182),(1701,1581102),(1702,138554170458236),(1703,126458871267424),(1704,138553901826172),(1705,1884239),(1706,123155906789409),(1707,1917041),(1708,128658297012282),(1709,128658296766492),(1710,128658297274458),(1711,8486484127351483146333),(1712,10588822942266880737311),(1713,990912328974811250),(1715,11585118260681968443421),(1716,76171219020334487509377243),(1717,15705358542),(1718,86871888822305),(1719,131956832206944),(1720,1058466322847604819),(1721,9150593986731289845789),(1722,136355549855864),(1724,16108011703),(1725,1058466873409659027),(1726,76171182131347190535807123),(1727,986402131270672523),(1728,1499200),(1729,8670987648569691291822),(1730,9335169517714377384051),(1731,1017933924591100018),(1732,128658297061440),(1733,15705358510),(1734,76473708761179823500034248),(1735,128653061840920),(1736,15705358519),(1737,626472622171607639805522198643),(1738,76473708761179823164465352),(1739,76473450479738993235148974),(1740,126457663143994),(1742,1884334),(1743,1884343),(1744,1085484072322023622),(1745,282266651374322594358569009170),(1746,1499239),(1747,309521584070576447955862290461),(1748,128658296782878),(1749,37222846517228019213326998165016215700),(1753,129207314800841),(1754,131956025802831),(1755,37781108803955435071840278),(1756,8670956116774760267930),(1757,581898014790542441863391010931),(1758,596758434229817130051825942666),(1759,1067473522573025395),(1760,9335137995266167857359),(1761,8302021239699354034383),(1762,287236849089221411937397956634),(1763,1013430327111704779),(1767,9335106467318923386994),(1768,1040449725517127703),(1769,1531950),(1770,1040453024588947570),(1771,13909362977973501091862),(1772,8634067138824910782578),(1773,37783396492986990186659862),(1774,7637672709877644050571),(1775,309521584070553915114385768480),(1776,309521584070553915114050027549),(1777,9187564043226314358990),(1779,1302574),(1780,72846304045475188767637681),(1781,70730462468694406227099762),(1782,1058470171273437386),(1783,128656686399546),(1784,1116998272919207993),(1785,128656686448704),(1786,194077157679126),(1787,34760011924705550136696863),(1788,27808651527885493341773846),(1789,9187564043226247192749),(1790,8265123235304366096417),(1791,1425487),(1792,8043645194137707954209),(1793,8302030246895051538465),(1794,15436726431),(1795,1139543212648112304),(1796,132503030833198),(1797,1693422187489157176),(1798,55312968343251016309014559),(1799,15705161902),(1800,15705161921),(1801,126458468614234),(1802,11879669806),(1803,215419400557778545337688121373),(1804,128657491869786),(1805,123158188458017),(1806,126457663193152),(1807,284752505349182113926925770781),(1808,284752505349182113926925770778),(1809,15436726465),(1812,9335137998014611325100),(1813,9335151500564605853842),(1814,170979897163798),(1815,777474102996887604790609461278),(1816,131956428505167),(1817,131951864963100),(1818,76473708761182573151494313),(1819,1932107468168159302),(1820,12765664862997775466522),(1821,9335137998564367138984),(1822,132503030800430),(1824,995415378242396298),(1825,11621840609843316252698),(1826,7084369463005371957271),(1827,1558366973212639306),(1828,9335169526510873321587),(1829,27506087995559712257204238),(1830,1139544860841803964),(1833,86446239720617418101612566),(1835,8707921672962785812686),(1836,9335137998015013953709),(1837,2398324453952576544793),(1838,9150512907648506642489),(1839,1540278906819698713),(1840,1139534414675697817),(1842,1139543212648366268),(1843,9335137993614417010803),(1846,1139543212648267964),(1847,995409880751382726),(1848,1288108110657085466),(1850,72846451592388036992663606),(1851,10552501410720838311962),(1852,9150449853955188408377),(1853,8855419042361449373723),(1855,8523413671237714567306),(1856,34759827362673827502284822),(1857,34759827362673827502284825),(1858,309519768837001462063827255318),(1859,13023793172640925220895),(1860,1139539913509404845),(1861,1058470171138973835),(1862,9335137998014544224463),(1863,1139543212648169641),(1864,1058466322848489614),(1865,1139534414742790297),(1866,2398324455051618361358),(1867,783713206447235206),(1868,623994324019996184319509495980),(1869,26297162157928485549760526),(1871,2535585955985303143781221217329166),(1872,132505379897520),(1873,1139531116678127770),(1874,1139531116543623282),(1875,9335038905078175604936),(1876,1139547610090717298),(1877,1085496717980688557),(1878,7674777888649368551563),(1880,1540340479806816278),(1882,1040453024387555530),(1883,1040453024387555528),(1884,8634067138824708964486),(1885,36574286124867378231902233),(1888,1139543211977171104),(1889,542278794823679445675146977338),(1890,1139531664017686696),(1891,8892371099298821431468),(1892,8043600154838469697559),(1893,9150422813657874776121),(1894,8043708259925788049435),(1895,9150449851754554531870),(1896,9150666030035837517881),(1897,76473450479738995181469876),(1898,96718677800160054364004384),(1899,4543735157975533664551676160458777),(1900,9298140911124588765262),(1901,1139531664151781490),(1902,136354878570616),(1903,128655745876015),(1904,26297162157928486757777430),(1905,1966183),(1906,8486322015906839584791),(1908,9187537018878160076914),(1909,15054128499941815476256),(1910,1121528813870358728),(1911,37783396492986988307603485),(1912,36574286205931623916429337),(1914,8634058124475004362845),(1915,11879440430),(1916,126457662865432),(1918,7600923335263932358715),(1919,1085494517749522601),(1920,8043645190834743615543),(1921,9335137998015349252265),(1922,1085496718383653079),(1923,8670938105125499658439),(1924,544758000112580153331349168281),(1925,1121528813870227632),(1926,1085496717511106767),(1927,1058472916428152946),(1928,129207314800844),(1930,8892389107651829088409),(1931,626472622171607629910320201843),(1932,8892344059007814869023),(1933,8265127751551800688754),(1934,128658296733720),(1935,1121520016166224029),(1937,16108044471),(1938,71032730763038616022532234),(1939,131956428505135),(1940,136903090692231),(1941,1966254),(1942,1966263),(1943,1425521),(1944,309512515282083774287235506198),(1945,138553901154351),(1947,5111736738430579021288643240517664),(1948,569518310358178036727345963040),(1949,16108011567),(1950,1062978718636040331),(1951,1085495068377850032),(1954,60149335686491133622616095),(1955,75264229494198740293148786),(1956,8892389103253648261258),(1957,86441553675610017862246425),(1958,1932094823784398922),(1959,614091105937131996633853861981),(1960,1139543211641364653),(1962,2878011856362208878602),(1964,1085494517682487497),(1966,131955221004312),(1967,777492843671939859775008243771),(1968,1085485721589457035),(1969,121510330515570),(1971,1058472917166080071),(1973,1139534415481421978),(1974,1581086),(1975,6862873374452841963543),(1976,1085491219147604110),(1977,1540348725808259103),(1978,71335294367415393269940338),(1979,284755831075917288663582760974),(1980,136904701452454),(1981,76473745632143375913828466),(1982,284753715308100461477128036381),(1983,623987673857896919475488555039),(1984,1121528812326428718),(1985,1008911879848075288),(1986,792357794553666578273781809182),(1987,94905288935630121780789279),(1988,29319661214943689786515478),(1989,9335110967620351402099),(1990,990912328907702387),(1991,1098993768202395762),(1992,1441255788969918496),(1993,71635385522569407101362208),(1994,1445724207648178236),(1995,41209962552544998384327881357835845664),(1996,5030592236878516465518603496013856),(2000,126458870366255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a2273c4ad15bd 0x274e256825b0b52 0x96c35188130541 0x274c27388d904be) (w 0x1fc43ee8ba3095a 0x8a4004425b8446 0xba4441425f8e7a 0x2c2459a8361109a)) (q (w 0x5d4111825f04b6 0x12b45d1823f0fe2 0x88e287843682eb 0x2f6211fc84d1cad) (w 0x2744183825b880e 0x12b40ba822313aa 0x139e18c8aa684bf 0x3a4c6f88b4f0dc1))) (q (q (w 0xa8c09982d505ce 0x15bc154829f05f6 0x3a2447e84a70ada 0x97c49b85c7137e) (w 0x8fc27389d1148a 0x88c4ea8a2f0092 0x88e1db8175095a 0x28b420c85a91369)) (q (w 0x5d4256825b0ace 0x2744183823f8446 0x28bc0ba84ad09ce 0x8fa12dc4ad15c6) (w 0xb844ce423f9636 0x79c51e8027189e 0x266c5d689e5031a 0xc1c520833d0636)))) (q (q (q (w 0x13dc1118175095a 0x2c6c1db825b0392 0x79e74d86ca831b 0x4ac099825f8d8e) (w 0x7d479282e1094e 0xdf45558381061e 0x12b418e86d3061a 0x63411f8ae500a2)) (q (w 0xedc12d84f702ea 0x136c2cd412b9636 0x19e460142a382be 0xa8e4f284c50546) (w 0x3c941e0880b0ad9 0x2aac15181f50256 0xdf4190831d15ca 0x634186823f14d2))) (q (q (w 0x96c27b81c91636 0x12b40ba83b70446 0x14c07681248257 0x5d6045896a80a7) (w 0x4920c6c9f10245 0x37b462041c98fa6 0x42a0fac9f506b2 0x247a111c44f1656)) (q (w 0x2464032423f86b2 0x1e7a12dc85d1242 0x1494291878112f6 0x258409142a38f46) (w 0xc6e62486c885f7 0x1baa1dbc0ef05f5 0x18fc54482f90e7e 0x16ca273c6550cf6))))) (q (q (q (q (w 0x13de22d86551056 0x115e22c84570af5 0xa8205ec0bd1939 0xf4c4e142a1895a) (w 0x1ed45c187ae8acf 0x14cc64c85310f1a 0x226c2b4457b83ae 0x12b44c284368b37)) (q (w 0x142c04d8f748b53 0x26c54285528137 0x2cd43f9850b1cae 0x5cc1e982ff095a) (w 0x1f745d1840f02f2 0x2f4c58d84371a62 0x12b41918021066e 0x2f5c5928c068043))) (q (q (w 0x169a04dc4bf103a 0x1f5414a87bf1cf2 0x5ce33d86750bbe 0xaa40b984a10545) (w 0x2cd40cd8bef194e 0xc1c72c8bd682e7 0x374099817282f3 0xb7426b8199032e)) (q (w 0x13340bc8c0702c6 0x1e42b7809b174a 0x103c6308219044e 0xf5c1158b630ada) (w 0xdd47bd80091a56 0x28bc1b9834f06ae 0x4ac1838b350a1e 0x8425685a9086e)))) (q (q (q (w 0xf5c5718a2c80f3 0x3b543b2409b895a 0x1ee43bb87510f6e 0x1b242858cbc82e7) (w 0x6ac517837d1556 0x8404d80090092 0x5e62568437166a 0x12b44d889b302c5)) (q (w 0x2d5c2038b58832f 0x6ac0d381ad032e 0x10dc59a8021000e 0x65e03c8179095a) (w 0x7cc0bd815d133d 0x3d1c2b68ba5044e 0x241eb822b16c6 0x2cd40108179032e))) (q (q (w 0x1e603c84ad086e 0x1dc43b7845b1301 0x65e04c882082f3 0x2bfc12981998da6) (w 0x77c17c86370c42 0x1a92151c05103ca 0x1e8c1d284a10f7a 0xc7420d87df158e)) (q (w 0x27405586fb0da6 0x224217fc75105de 0xbfc1abc1270c4a 0x1d440eb873b0546) (w 0xbbe79d82ef1da2 0xa8c44886251175 0xcfc1dd42a38156 0x103e4fc8a1285ff)))))) (q (q (q (q (q (w 0x12fe2c4858718c1 0x15a610c856f0ad1 0x181a2c4c4671b4d 0x103c76945a798b6) (w 0x9444318122881f 0x18961a18a328c0f 0x201a352c3231745 0x8c352473f8836)) (q (w 0x70434540218042 0x1c4007836d005e 0x284421f81110b72 0x3f42fa86b90246) (w 0x117c31b86390bee 0x1fbc1bd8be28047 0x2d745d984af1e22 0xbe042808300fa))) (q (q (w 0x86435c89c50ad5 0x2ac4bc8db70bf2 0xdbc30940718572 0x30047a2894e8223) (w 0x27409d8e848383 0x20e44b742b984d6 0x32ec20145f59a1e 0x2d5a1c4c3890716)) (q (w 0x4ac39c461385d6 0x2ec03c468b8e76 0x155c3e588ba8177 0x1f040958ca48d4b) (w 0x53c61d887c8f7b 0x39ec10d8606829f 0x13ac2fc47bf8eca 0x3b44055818c8f97)))) (q (q (q (w 0x115a3e9c7770ea2 0x168c24e86550466 0x17dc19687d50ce2 0x217c3f0898b0bf6) (w 0x4fc3f8c0ab135a 0x1edc3a887771da2 0x8cc19884569027 0x168c2d2849d0caa)) (q (w 0x17ec2fb87d50ce2 0x115e09187e10c0e 0x20ae39d8cd909f1 0x90a025c0070095) (w 0x11fc637424382c2 0x218e1c28d1888ff 0x3cb243ecadb12f5 0xf341ad803f1a7e))) (q (q (w 0x14e458482c09137 0x17422983cd11b6 0x2f9229cc35b16d2 0x1b3407082af1996) (w 0x50463486c70d8a 0x14e46cf48d98d92 0x1cec4cd87388a73 0x14e423d881700ba)) (q (w 0x24de183835b089e 0x17446c8b090e75 0xb8416d80510082 0xd6c29c8937102e) (w 0xe04415404185d2 0x14e4020830d05ce 0xd6c2278453079a 0x14e618c8eac8083))))) (q (q (q (q (w 0x10401f835b0f91 0x2f1c1bd897e91b3 0xb8444d82e9000e 0x307a49bc04101fe) (w 0x3d8c2578c0d04ba 0xfc49b830d0d76 0x1c07f8bc711b2 0xba417080411136)) (q (w 0x226e17382c084bb 0x104022825d1612 0xfb45a2404186b6 0x50212ec31d0f52) (w 0x1b123d4c8071e32 0x1b5c37186cd14c6 0x5047b883a50a0a 0x3fc01f897f0ca6))) (q (q (w 0x12c412e86a116f2 0x1c44d8c8b05d2 0x332402082db06b6 0x248436c425d9a92) (w 0xcfc1ce46538da6 0x3ad40218d7891b3 0x2124751844f061a 0x1041ad86a10212)) (q (w 0x2ddc46c404384ba 0x2de42278ea310ca 0x974020835b000e 0xc5c19f83a08d43) (w 0x236c664484990ca 0x212422483c912fe 0xfc364825d06b6 0x360c16048498d42)))) (q (q (q (w 0x8ec12082610982 0x3fc16d85c51816 0x345c1d180b907e2 0x212412e8449003a) (w 0xfc1ad80410086 0x1f2443240418d42 0xd6c350803f0082 0x171a020c2e704ba)) (q (w 0xf2457288fd1696 0xb8c3e488f510ca 0x10402282dd01fe 0x174001835b1242) (w 0x8ee49583548087 0x322c60d88db0792 0x2484022839f0962 0x7ea120c05d06b6))) (q (q (w 0x5840be851f0a92 0x13fc7b1822d02be 0x24941bd84af092a 0x10c1208d6300fe) (w 0x1c001804501fe 0x2484171839f0f92 0x2da4020805d06b6 0x8ea021c05d06b6)) (q (w 0x1e244d6417d87da 0x1b1c365823b8156 0xc341bd84490782 0x2c7418787c902fa) (w 0x10c02086d3073e 0x50406f835b00ba 0x5f616e80ff020a 0x147c43282171815))))))) (q (q (q (q (q (q (w 0x7ec18185491912 0x2c244ad837d15ca 0xb740be8c8b09fe 0x17341cf8b1d0f92) (w 0x3fc022835b00ba 0x10e02180030212 0x1c420bec85f0d95 0x10c5b442178a42)) (q (w 0x1eca021c35b00ba 0x1d3c3ba87631daa 0x9443a142418f6a 0x198431f862905ea) (w 0xc5c6425d880a 0x11d46d0873885c7 0xdc02d875b1aaa 0xb8c1ad8133102e))) (q (q (w 0xfcc59842e38086 0x20bc22581151602 0xdc1ad80c308e2 0xb8c099881700b6) (w 0x185c236842a806f 0xdc0a080c39ada 0xde40b805b05c6 0x10c49288410a71)) (q (w 0x205c02d835b089e 0x35fc18c88d8822b 0xd6c01b81151aaa 0x12ca01bc81700b6) (w 0xc75a8b6b177a 0xe021804106b6 0xc2588d831505 0x1b244038d5505b2)))) (q (q (q (w 0x247c40b805b0086 0x35b2001c35b006e 0x456238846d0856 0x4542258dc3094d) (w 0xd6c09980370006 0x1cea001c81700b6 0x10c1ad893d129e 0x1b4a01bc60b1082)) (q (w 0xdc18783c104be 0x205c028805b0006 0x24bc1ad84530082 0xd6c30589251082) (w 0x12c46458c2a806f 0xd6c48f844f1d6a 0x3a6a08ac0430d92 0x10c6c5425f8782))) (q (q (w 0x7c18781e685c7 0x205c028804305c6 0x2de402086d30006 0x113c1e08115000e) (w 0x16c363835b08a6 0xe94418401f902e 0x1b2c0e0c1c11176 0x115400f86c70da6)) (q (w 0x45422983c1089e 0x205c028805b0006 0xdc36b835b0082 0x12c44958d628007) (w 0xd6c6458be3181a 0x1b6200fc003007e 0x7c01bc6db0a52 0x41407f8d54803f))))) (q (q (q (q (w 0x3fc0a080c30006 0x1b1a061c003020a 0x20aa08ac003020a 0xe7c0218ae511b6) (w 0x79e001803f06b6 0x1d3c3da80710e21 0x14b43b140718a5a 0x23d41aa845500e2)) (q (w 0x10c36481e7079a 0x1b4c3e4810901fe 0x30c020803f1242 0x1141ad8b09022a) (w 0xb02038c01f0006 0x86c6db40438086 0x291c386875f0f4e 0x23d43f789d908aa))) (q (q (w 0x37c055823b0782 0xc3c3e4810901fe 0x30c1cf83a50746 0x24843698071022a) (w 0x10c02284ff15ca 0x7c001803f06b6 0x30aa001c0410d96 0x2200fc6c91b06)) (q (w 0x113201fc0031af6 0x874321404187a6 0x1fa021c2511186 0x3cf47a440718456) (w 0x942061c3af0a16 0x3fe13685a30ab6 0x1ee2084c92b158d 0x2d244d441158a4a)))) (q (q (q (w 0x52e0a5842483cf 0x2e5210ec5330f19 0x2d54171c8990a5e 0xbda181ce1d1b32) (w 0x2ffc24e435598ea 0x18f432c86770802 0x2c078435b8c6e 0x1a601580d300d2)) (q (w 0xccc005845907d1 0x34c068849d0942 0xac31385ed0cee 0x4f457d82510c0e) (w 0x3b4096402b813a 0x205424e84a10016 0x177433b80d30246 0x2e04e813d0bda))) (q (q (w 0x3b422c855b1301 0x186c2e583050442 0xfac04785e50bce 0x34419a800d00d6) (w 0x36119813d01a6 0x1164198804300e5 0x127425080ed0022 0x17dc33d8123102a)) (q (w 0x8cc00685e90bde 0x189c31985a504a6 0x274015800b0d5e 0x9c4377400d827a) (w 0x94363402b8f16 0x9624b80cd027a 0x92403e8cdf0b25 0x744ef8009097e)))))) (q (q (q (q (q (w 0x25413f80290096 0x10e3ad8133058e 0x360c26188cd1011 0x178435b84a90d82) (w 0x1b6c10d85710b6a 0x1b4429886d91932 0x1b8c36686c90a66 0x1ac493886680d7)) (q (w 0x141418086e10552 0x319456882851536 0x57c0ae821309ae 0xb6416d86cb0266) (w 0x326436d82df0eb6 0x14cc36885310db2 0xe2035c2dd0d92 0x220c56388cb068a))) (q (q (w 0x152c2a38c07097a 0xecc57e803880e7 0x10a01cc095075e 0x142c27a8a6f1342) (w 0x9c01c881d0a9a 0x8440b1809500e6 0x1d6c16d81330602 0x23142d040398596)) (q (w 0x12b410d89110abe 0x37dc35d40438952 0x1b5430f86d300ee 0x360c55d81a7038e) (w 0x236c2668043173a 0x1a3c28685530a9e 0xa2417e88290dc2 0x1ac165803904c6)))) (q (q (q (w 0x1b6c36c86d10d9a 0x149c29886dd1eda 0x1b2464c875b0a66 0x4cc16e82df05b2) (w 0xe616d86cb092e 0xe601c82df1a15 0x10e36e85271bcd 0x1ae24b8039100e)) (q (w 0x265a039c2eb100d 0xb9417486130736 0x1d1c459855480ef 0x1f61cc839b097a) (w 0x22c408b88b318f5 0x1f426484d3051a 0x72a014c17b0052 0x2bc46d830d1126))) (q (q (w 0x8bc0d780891896 0x1dc014815f02ba 0x3cc04881310d2e 0xb941748009015a) (w 0x33cc1e28ae08053 0x3b8203bc4a9095a 0x86c1e28545143a 0xc3c03b8b5909f2)) (q (w 0xe8c04c801d0da6 0xd7436a81311242 0xc02d80f5157e 0x1b6c6738133000e) (w 0x1b2c29886d91932 0x1b4417286cd05d2 0x1ac03986c90a66 0x16e24b8039100e))))) (q (q (q (q (w 0x151406e88b1180d 0x132c261801b09a6 0x33cc50a8e388037 0x37c00d84a9095a) (w 0x25c1a386d50da6 0xe8c47087df0262 0xc8405983af11b6 0x16c014805f170a)) (q (w 0xba417286cb0d9a 0x14c436d86d10db2 0x1cc3648c990a66 0x201c0128f830266) (w 0x1ac24b803919ce 0x962568b588037 0x2ac03b83911eed 0x1c72014c4ad0952))) (q (q (w 0x1dea02dc757027e 0x1972035c731027e 0x315c14d407388b6 0x1f60d58cc280ef) (w 0x124a044cdd70b45 0x168c2668571153a 0x12cc31086a70b4a 0x11542e3889c811f)) (q (w 0x3bc267876a8123 0x36d43bf40ad8562 0x2ce04e8606815f 0x3363dc85250f19) (w 0x3b646a8852f1abd 0x116c08a8ed881a3 0x38cc38440dd815e 0x86c13880b281e3)))) (q (q (q (w 0x240440c8556822b 0x14c4c985a6822f 0x317a029c5dd0cee 0x3aec375412d88ba) (w 0x284c3b441318ece 0x164209ec45508b6 0x35220bdc2d1143e 0x3bc3ab415b82b6)) (q (w 0x3ec48941a78ede 0x249c37b41ab87aa 0x1b2464c85310df2 0x8462068ba2838f) (w 0x1d6a109c4ad004d 0x32f2110c2df1c06 0x1d6c5fa822114a6 0xb7c16e86c91ada))) (q (q (w 0x180a110c41b0266 0x32042af41b98372 0x88436b422f84de 0x20604088208443) (w 0x1f7a110c0390441 0x3e3a119c3d31526 0x17c666424987ae 0x3332137c2eb0d92)) (q (w 0x9bc17586c9161e 0xbac66840bf817e 0x9fe110880684df 0x1d7a142cd010f3d) (w 0x88439f405b80b6 0x2fc110882f017e 0xf5407d844a817f 0x1ae03587a68513)))))))) (q (q (q (q (q (q (q (w 0x27aa146c22119cd 0x3d46ee40f381e6 0x12cc08487de81eb 0x25ec5b5831d07ae) (w 0x2fc12585310db2 0x2436482211c36 0xbac07a82e90d96 0x386c05a80bf0266)) (q (w 0x3442084c26f0442 0x3cc1bc837f1086 0x3d436487df0012 0x2d4084826f05d6) (w 0x884099828d1c36 0x213465e40b5817e 0x106c0878bf101aa 0x2d411081330616))) (q (q (w 0x2d449a82eb0d92 0x5041b58bcc816b 0x88405a86d1105e 0x2fe11080b5100e) (w 0x50206ac0b504fd 0x884079c82f029e 0x2d606a80bf016a 0x3a0205fc5250ddd)) (q (w 0x3561d283a1061e 0x1184201832d0941 0x22ec008825481eb 0x42605585f70c42) (w 0x18a4087ca4b0ad5 0x1274355867b0ade 0x9fe18784328443 0xa362e282a90aad)))) (q (q (q (w 0x1f8c33d856f0c7e 0xe9425042c78942 0xb7e10d82548597 0xbae3fc8c2716e1) (w 0x6da17ec3110d91 0x1e6a11dc23b0972 0xe944f4430195d2 0xc461588aec860b)) (q (w 0x1a64d680691175 0x1692199ca610ca9 0x12b420743358faa 0xdee22a849c868b) (w 0xdfe22a8edb1de9 0x58a1cdc0ef08ad 0x204c36343d79db6 0xfae0b28f6687d3))) (q (q (w 0xcd626683350bf5 0x15c401989fb15d5 0x1b0432c845b078a 0x12821f9c6550ce2) (w 0x3a1c09384598716 0x3fc200446d8fca 0x3fe3ea85db10b6 0x1da223ac3cd1581)) (q (w 0x37e224ac75d00e6 0x1cd225cc3c508b6 0x622260c6c91efe 0x17bc135895901da) (w 0x1d043ab863f0bfe 0x27c5748d230cc2 0x177431b818881db 0x189c31080eb0bda))))) (q (q (q (q (w 0x9ac10d8c250c0e 0x3b43b787490eba 0x39c7aa40ed813e 0x348c3a0418981d6) (w 0x12543af45398e36 0x1b6c29086dc8a8f 0x32645c186da8a93 0x86c1e2875c8a97)) (q (w 0x1e4a2a7c55f0aba 0xbc40c345938fb6 0x25c2178cc25030f 0x37c4bb45a1861e) (w 0x3a040c486068b4f 0x2ac2368e5d0efa 0xf722e5c21b0da6 0x2c42228c7e108a2))) (q (q (w 0x29e41aa86370212 0x1736158821b156e 0xcc1f984551ce9 0xc022f0c4e90e92) (w 0x1db4180c85b01fe 0x17843a945e590b6 0x3b5428c879c8bc3 0x17943cd876f0c76)) (q (w 0x179e36980ab1a46 0x18a42ef82f114f1 0x1fb45b942f18c7e 0xb7a2f4c4cd0b4a) (w 0x2ac69142df8156 0x1eb429487b28bdb 0x2ac294874e8c17 0x1da2309cda91dca)))) (q (q (q (w 0x186e3ce87550ff2 0xac430fc1170d95 0x30b45d789888c87 0x1d44291874c8d43) (w 0x225c1cd87148d77 0x9b408947358156 0x1cfe3a4870b0f36 0x1c4a2dfc5bf0e81)) (q (w 0x18dc62e4217842e 0x88464f86708e8f 0x1d6e4aa87f88443 0x21542fc476d88b6) (w 0x9b43f8477d8562 0x6403a47898eaa 0x2dec12984a1065a 0x3ac31086770806))) (q (q (w 0x18dc31e8c9708ca 0xac476a8693031a 0xf9403d407584da 0x2dec250849d065a) (w 0x198433d807b8806 0x1ee429087b487cb 0xc96183832488cb 0x2f223e4c52f0e99)) (q (w 0x29523edc58705a2 0x115452c849f074a 0x37bc05580748fcb 0x1b1c6f9848f160a) (w 0x202652f849c8fdb 0x52409c3c10ad9 0x358445d40158c1a 0x20561738dfe8c1b)))))) (q (q (q (q (q (w 0x2f242ca815f0429 0x16562848c0f0d1e 0xb4c17b892902c5 0x205e2ca82a905a2) (w 0x142440cc4911235 0x135c19c88809053 0x20ae08f87a88673 0x1d4c3dd82b11201)) (q (w 0xdac1d548318ef2 0xeac20d86d29093 0x1bca441c7f910cf 0x47c700813b06d6) (w 0x1264267413b8ede 0x33dc26748b18f4a 0x4f462f48c3932a 0x3c0c28c81630c7a))) (q (q (w 0x1d8c29986c901ca 0x116c355413d8a56 0x39e409e87690ae2 0x1d7c3ab87670e82) (w 0x3947a78162827b 0x123c3a984cf1e06 0x14cc36483850f4a 0x58c0728702918b)) (q (w 0x115422e8a131032 0x5ea46cc509099e 0x58c369870d083e 0x39401482af0dea) (w 0x23643a58117022a 0x1b241c2840f1e06 0x14ac36d80ef0a66 0x58c22a88fc8053)))) (q (q (q (w 0x39426785091e06 0xa43a187711be6 0x14cc3648385118a 0xa640a813d01de) (w 0xbe45b981810029 0xaac029863d0c4e 0x9b408b8607055a 0x133c22d87550436)) (q (w 0x45a00ac0ef0a66 0x1e9c3a580538562 0x133a00ac0ef002a 0x1dc43bd818188b6) (w 0xa44588015083f 0x12d440a813d01de 0x2b3200ac11f0f52 0x4f624780299c92))) (q (q (w 0x45457c836b0df1 0x4f40148b051192 0x10fa09ec52b070a 0xdac4018c13071e) (w 0x18c437e85dd0cd2 0x1d4c3dd88310572 0x1d521c7c0ef0ef2 0x2316077826d0c86)) (q (w 0x1d54381802316d9 0x3bc1f0811705ea 0x86c424860691b3 0x14dc46288d90d96) (w 0x21261c780ef0a56 0x2316376836b0e0d 0x1d0c3bd81151dde 0x3bc09e838f1092))))) (q (q (q (q (w 0x1ea400a88150d9a 0x137c19c4015823e 0x2654267837f02c6 0x54364834510c6) (w 0x1b3407783850a66 0x1d2c0c08754827b 0xdfe22b87a68673 0x26405580790da5)) (q (w 0xe3c798837e871f 0x230a1bfc26d01de 0x107a22bc52b070a 0x22c419c845706fe) (w 0x352436680ef027a 0x220a09ec533002a 0x33140c686370bee 0x2eb219cc0ef055e))) (q (q (w 0x1f3426b82a9090e 0x3b6c37c816309be 0xce4388848506d6 0xce66f780ef01ca) (w 0xeac011836b0e21 0x9041588f3116da 0x232407783390926 0x4ac6f98def160a)) (q (w 0xe1429b8d49027a 0x5429986c90a56 0x5ea00ac11f0f52 0x1e3c0b2870b0c4a) (w 0x18ac6128b7312de 0x14640b186370c42 0x9b410d80e51e06 0xc443ce413d8e92)))) (q (q (q (w 0xb9c3a4826d027a 0x37f209ec79b0eba 0x9209dc11f0276 0x1e404d81650422) (w 0x1d431086d304a6 0x155c136838f0c6e 0x1e7417382b10e92 0x4f409583450f26)) (q (w 0x1dbc70c879b0276 0x14cc36480150eba 0x14643a24015870a 0x3ada04dc76b0f16) (w 0x263a09dc8731492 0x3b543c6413d876a 0x1dac3ac878b0e8a 0x2d5415485948423))) (q (q (w 0x1b42120c1df03c6 0x18fc17b4339802a 0x15740fe841f8d3e 0x20642b782a918ca) (w 0x115469988ef0b8e 0x12d43ab875f0066 0xf14254850909d2 0x250466544578da6)) (q (w 0x90407788030cca 0x90607786c90a12 0x121619c813b1559 0x1d8c2aec2e71931) (w 0x216c65c839c8c4b 0x25dc2fd8347074a 0xf1407788031c96 0x1216242889a8ccb))))))) (q (q (q (q (q (q (w 0x226c1da82e71e2d 0x1742242c339090a 0x19042ca85c703da 0xa4446045d18a12) (w 0x176c31b829b033e 0x17e42fd85f70c5a 0x29c05188030392 0x5ec47c419f8c0e)) (q (w 0x12cc5138a1f0b8a 0xaa477e86d30ba2 0x397410d81171316 0x1d64766878b0e8a) (w 0xa4600a811f0ed6 0x18ea2ddc36b0b75 0x1d0428c80ab0602 0xc0636987570ece))) (q (q (w 0x58c22a8a810e05 0x1d2c2f0803303fe 0x192425581b70436 0x12d40eb8f030c12) (w 0x17861e284e90a6e 0x178412085e70e85 0xc0401483c50276 0xa4400a813b0da6)) (q (w 0x1f7c3754241890a 0x233c69a809d075e 0x1d043b3831d1bd2 0x133448582f88603) (w 0xf743c8863b074a 0x2ac3b3875f01fe 0x16ec37545e18da6 0x178407f80ed0bf6)))) (q (q (q (w 0xc0436983c50156 0x1d5c3b387411cf2 0x90425984850522 0x58c63d88fc8b77) (w 0x34d426b80e50a8a 0x12cc6f48a9d0d96 0x178659983a08a8b 0x151436985ed0d95)) (q (w 0x121414882410b76 0xb9c08b87448483 0x1e2c3c684c10562 0x47c3b587591d9a) (w 0x9d467487de8523 0x6fc35582bb1d96 0x1d7c27b845b0cda 0x13a43b38537027a))) (q (q (w 0x1b4c692875e827b 0x3b2c3788dda837f 0x20ec38281bf029e 0x13a409e86d3078a) (w 0x1d9c2b884b5023e 0x1d5c3b48625027b 0x6fe00a82410522 0xb9c3648b170dc5)) (q (w 0x1ed2242cd810577 0x6fa27bc7751c1a 0x151a0dfc241090a 0x20ec375870506d6) (w 0x1b4c1e28ef10156 0x4f42b884b30602 0x1d9c3a08e790ed2 0x5412082910eae))))) (q (q (q (q (w 0x1440cc413d837e 0x177440187cf0ff2 0x3bc3a988310c62 0xc0678a86fe8333) (w 0xc040298f150dd9 0x121618e86cb022a 0x1d5410d826d1315 0x1dea2a2c0ef0c86)) (q (w 0x1b4c2a2874305d6 0x9b4047880e85d7 0x14463e86b0811f 0x1bb42b880810b3e) (w 0x594266808f0ef6 0x86c08a8b67153a 0xbac24286cb0966 0x6fc09e80ef0332))) (q (q (w 0x5600a82410522 0x2ee2047c49107ad 0x2bcc50f413d9b2e 0x2dd40e989428333) (w 0x6fe1d788db1266 0x1a8c25683b30279 0x39bc483413d85ce 0xce409e889a83a7)) (q (w 0x7c469a413d802a 0x1a5c44081bf0742 0x6fe18e8dd515e6 0x58c00482271469) (w 0x3c0c5dd8e8b1372 0x217c3a74227895a 0xa6415787348483 0x18b431b84f3169a)))) (q (q (q (w 0x2ac2fc85f712ba 0x1c42148c0ef0ff2 0xbae3a787a11966 0xe8428a81f10aa5) (w 0x117439a41f1920e 0xa442fb8637169a 0xa4636986cb0ff2 0x5f21ebc20d19c1)) (q (w 0x6fc36986cd01de 0xbb411381f1061e 0x5419c811f027a 0x1b4c14882ea82fb) (w 0x15ac32f83fe8523 0xa64003823d0c62 0x66c0d880450076 0x2204187839903f6))) (q (q (w 0x58c154863502de 0x5ec24884870b82 0x236c2c282910332 0x3bc0be83b50766) (w 0x89c0df86d30d9a 0xce409e811f05da 0xc3c42f403b802a 0x12843b8404583e2)) (q (w 0x19c402283a5076a 0xec3a187f90bee 0xbb40df86d3044e 0xce436680ef027a) (w 0x1d7a01dc015023e 0x27c37640458caa 0x1b3415d86ce827b 0xddc2a8416f8076)))))) (q (q (q (q (q (w 0x7f426688db1b42 0xbe42d284150fbe 0x3431f87d50dd6 0x19544b3867b0cea) (w 0x5f61bb89e8801b 0x1d7c1da8935127a 0x1da43a08e79001a 0x25ea006c7570ece)) (q (w 0x14472583c10162 0xe846958351068e 0x66618e88af1086 0x2643f08f310f4d) (w 0x1f7c1e58df112f6 0x6641d283af11b6 0x7220dfc0ef0d2e 0x34d40288df103fa))) (q (q (w 0x6fc1da87f50836 0x291a0dfc0ef0d2e 0x116c1e083a51ba2 0x3bc3b881790332) (w 0xcd47a541798ef6 0x24f43618df11586 0x1de40bc83b50836 0x1a5c00681bf0e86)) (q (w 0xce401d8015063a 0x37d4467400d82de 0x1b4c09584ad008a 0x62c2e941798ece) (w 0xaf417c89cf016e 0x15dc31f86290faa 0x19ec33a869301d2 0x11422d87f10d56)))) (q (q (q (w 0x1163b386d30ebe 0xed449e817d120d 0x30b41f0818c816f 0x231c32c843281d3) (w 0xc3c074836b0dd6 0x5e402283b5016e 0x1da43a08e790156 0xec00a87570ece)) (q (w 0x1160b786d30672 0x2de3dd837f0ea9 0x5e65d181f90741 0x12fc0b1889f19c1) (w 0x5e418c830d07a2 0x3a2c0048a691776 0x3b1a0bcc4ad1372 0x5e446d83d1097e))) (q (q (w 0x2eec74589b90012 0x1e243d34179895a 0x2db44be886882fb 0x21ec4e4849902fa) (w 0x1441a388030bf2 0x62e07783a1073a 0x1fe20bec17d0f75 0x3bc3a984990f96)) (q (w 0x195427586728333 0x6fe077874b08b6 0x9b40e4c0ab1e61 0x5f41588199037e) (w 0x3bc0c5830f0482 0x1dec3b687708317 0x62e0c581998e86 0x3a40f8c36b0dfd))))) (q (q (q (q (w 0x17dc13680ab118e 0x3a63dd861b0eaa 0x1ba4275814f1825 0x17e479888c904da) (w 0xac436587f90156 0x241a074c0ef01d2 0x10d4219830b061e 0x13bc383836b0dda)) (q (w 0x18b443d86b910b6 0x1dd43fc85f90bf6 0x2f0c07487430ef6 0x5bc369803b0316) (w 0xce40068179008a 0x6fc3a741fb802a 0x3cc46318868837f 0x5f415881bf0156))) (q (q (w 0x2ac3f0417d81de 0xed40be87430ee2 0x3bc0bc81fb074a 0x5400686d3008a) (w 0x5e60b783390076 0x4ac0cc8b17016d 0xe940be8ede816f 0x3a40e2417d8316)) (q (w 0x11405b817d076a 0x5e4364800d0da6 0x5bc19c803b002a 0x1f5c2cf400d8daa) (w 0x15340fe84cd14f2 0x167a00ac5710aa6 0x18fc3ea8a7912e6 0x14142da86bf0d7a)))) (q (q (q (w 0x562b882b1002a 0x2d9c54e81650bd1 0x11622a8df68077 0x3608f87a90019) (w 0x1b7205bccbd1a91 0x5be29280e9801a 0x38c43c041798da2 0x62e028897682fb)) (q (w 0x1d7a0ccc00d1e59 0x6fe3b38e790a7e 0x1b84660853f0dad 0x181a0e2c19901d2) (w 0xc741d641fb8756 0x106c10d81fa844f 0x388436541fb8d96 0x3bc66081fb0da6))) (q (q (w 0x1b540e281990d9a 0x20ba0fdcb9f038b 0x22e4466423d829e 0x20bc6608845184a) (w 0x86c05a86d30266 0x1b2c05586cd0d96 0x2d4369811f0332 0x5e60fd8179038a)) (q (w 0x2b1a0c5c18b0101 0x62e0c587df074a 0x14fa0bcc1790d9d 0x1e2c3c081c59cba) (w 0x1ef40748cc702de 0x1d920b7c179001a 0x4ac0cc800d037e 0x66466041bf82f2))))))))) (q (q (q (q (q (q (q (q (w 0x90629f874a83f7 0x8645d287d50b35 0x1fe44c581650bf6 0x12b4120838f10b2) (w 0x34b40fd86d301de 0x12b40df80e90dc2 0x5bc0bc800d0256 0x355c074416f8332)) (q (w 0x3a636786d502de 0x47c0958e311561 0x5e40068663027e 0x2e7c074400d81d2) (w 0x5bc08f80f282df 0x36367800d01d2 0x1b12074c2e719a1 0xaa415785c708f6))) (q (q (w 0x5ec0b1416f8a12 0x12841d286c51212 0x484128417997ca 0x1b2c10d826d022e) (w 0x17dc310867702f2 0x5bc17b86370c7a 0x82c36b86e10a12 0x7f436680e91e06)) (q (w 0x3447f850911c6 0x486074811f05da 0x2bb20bcc0e90d95 0xac40bc819984da) (w 0x1b3409086e10dc6 0x5e6230849e8243 0x1541d383130725 0x12ac34185d5187a)))) (q (q (q (w 0x113c1e083470ac6 0x251c2748455089a 0x3ac07386570d82 0x29e41aa863701be) (w 0x5e20dfc2b10436 0x15602a838b1622 0x7120bcc1211799 0x1e2c65e86c905ce)) (q (w 0x5f409081790f0e 0x218400641218242 0x3e220e2c12102f3 0x71405b41fb8be2) (w 0x82e53b8008816f 0x2dc03f81fb0da5 0x7ee09084ad001a 0x7160fd81c51c61))) (q (q (w 0x1e1c05b87290e89 0x7143c5878102f2 0x3a346de40b78242 0xc1ac850905ce) (w 0x2b64266883e8243 0x5e6500803f074a 0x115452c83e11471 0x1b8a0bcc57102f2)) (q (w 0x3d6409081790242 0x3437086d706b2 0xe942d34121816e 0x3cb20bccdbb00a2) (w 0x390c41841218242 0x2aa450080df1d1a 0x2ac2fa871514b2 0x1e9442e821b0da6))))) (q (q (q (q (w 0x3d6409087670ea6 0x71605b800d06b2 0x3fc52185fb141d 0x1d0442e86d30156) (w 0x219450041fb86b2 0x37c4c542419d1a 0x1d54554821b04da 0x1d52148c2b107c2)) (q (w 0xa461488a390d26 0x212c01f845510ca 0xd647ac885d0da6 0xfc0bc844e8577) (w 0x1b4c14884551402 0x7ec15d885d0482 0x341ac8f590242 0x3a120bcc1c5016e))) (q (q (w 0x7ee3d381c58156 0x21a442e82410da6 0x3d640bc875f0e96 0x48400680b706b2) (w 0x1441e081c082f3 0x296407d8e9108a6 0x1b4c05585f50e2a 0x2401f84551d6a)) (q (w 0x1edc10d8f2f1096 0xd643b387530f4a 0x2ac07f42918006 0x21940288e9081ff) (w 0x1d5423d870317ca 0x3fc3a08751062a 0x127433d86750bfe 0xd6422a8eb50da6)))) (q (q (q (w 0xaf629382ee8577 0xaec01f884b0d92 0x20f438642bb86b2 0x1b4c0558e171d0a) (w 0x1b24425803f1d6a 0x1d2c434821b0a4e 0xa4415d875f0f46 0x2dc1ac812102f2)) (q (w 0x3c3c4894121801a 0x360c4dc800907b2 0x2dc0018121095a 0x1d6205bc6cf001a) (w 0x7a42a941218a66 0x3c1449a8bdb189a 0x5e61768411117e 0x1c0c44b81c50e2d))) (q (q (w 0x714070861e838b 0xe4421e41e987c2 0x86c7428ba10f1a 0xdac3658df10502) (w 0x1b843668d0503d2 0x3405b81790da6 0x1b445e680e9023e 0x27cc2218a2c82f3)) (q (w 0x920f4c4ad08d6 0x12b44a583cd1e1e 0x12b403f89688503 0x14945cb87d28523) (w 0x3ac215dc11f07c2 0x5dc31b8ba30cb2 0x32f429286c902e6 0x7a415d8bbd0012)))))) (q (q (q (q (q (w 0x16a451683c107b2 0x1b4c2f882810522 0x5e407484ad00fe 0x10120b9c0b7001a) (w 0x188432c8aff07d6 0x1d1472e82110c6e 0x16a451683c102e6 0x1fc36985f10502)) (q (w 0x340bc84ad01d2 0x24944208aae82e7 0xa465528f1082f3 0xed43f982bb844e) (w 0x280401f83b10642 0x2dc0b9835902f2 0x2e7c05bc6cf001a 0x2dc4158b9082e7))) (q (q (w 0xfc4258f2a85d7 0x11c441582eb06b2 0x2dc0b9811f0282 0xb9c70740b7801a) (w 0x172a175c0b702e7 0xc4e5828995122e 0x9b46ef4315823e 0xf84582848f0926)) (q (w 0x37bc18a8a2710ca 0x3422a80b70966 0xbae05b8ca505d6 0x383a18ac49d0ebd) (w 0xcd625984d5104a 0x289c19a83131bdd 0x329405b84b3023e 0x2dc00682eb14b2)))) (q (q (q (w 0x80e05b811f0406 0x289c47f88b712c5 0x47c2e542eb8966 0xbac18884928627) (w 0x5cc582826d0626 0x123c4ca8def122e 0x80c05b800d194a 0x2dc6f9811f100e)) (q (w 0xc05e800882e7 0x9b401d40bd95aa 0x15743d9403b8d96 0x167c19584d08407) (w 0x58c2b7868702f6 0x303c2e286010e22 0x5ee15482ad055e 0xf8c1868b411449))) (q (q (w 0x10e4388846901f6 0x78c5aa43138b5e 0xbdc31b85f717ca 0x192c0ad833581c2) (w 0x2b54004831308c6 0x77c19a415b8006 0x3ec6658125103e 0xc341e78b4301be)) (q (w 0x2cac0bd815b0656 0x1274250845506de 0xe1421c867b0d62 0x12cc56a80091322) (w 0x310a0adc8ff0006 0x77c09281270152 0x11ec027417b962a 0xaa41578c0f0e22))))) (q (q (q (q (w 0x18fc2ff817b05ee 0x2b5400488ff02b6 0x1342027c0030966 0x167c1988c3d0d12) (w 0x56e33d86b10942 0x18fc2ff817b14f1 0xac42b88a3902b6 0x1b2464c804f0f6a)) (q (w 0x1b4c13a827305ce 0xcd2027c4b3017a 0x155418981fd055e 0xe941b784cd0662) (w 0x1ac424e84a10b4a 0xaac0bd415b8cf6 0x18fc2ff82f505f2 0x243da88ff02b6))) (q (q (w 0xc4417386c91932 0x1b3456a8003009e 0x80c25980bd0da6 0x13c1738736809f) (w 0x131c2aa404f9e46 0x236c1868b4109aa 0x2f607d8cff079e 0x56e05e89b90011)) (q (w 0x4242ea8a3f05bd 0xd5431b80eb0c42 0x233a084c21b05ee 0x5ee18e87df1ede) (w 0xc542d182a911f5 0x18ec33a86b10aae 0x1b4c05580ff0bae 0x23fc23981b102f6)))) (q (q (q (w 0x5ea101c0030966 0x252407a417b95ea 0x5ec36980ab15fe 0x18fc314867705f2) (w 0x1ac435783a5192e 0x2bb42d187e30d56 0x326410187690ae2 0x1d7c3b187411cf2)) (q (w 0x2dc0b9804f0966 0x1c0a101c6e1001a 0xc25982af02b6 0x13c65f415b91fe) (w 0x3405b81730dc2 0x193c2ad80168627 0xdbc234860512de 0x169424e84a10662))) (q (q (w 0x18ac32c87d50cee 0x18dc31d863d0ae6 0x12d40ad82f5109e 0x1b4c2d783850872) (w 0x12820adc4b30076 0x2e8433a805101aa 0x35610d80ab01fe 0x12cc01d86d302b6)) (q (w 0x18dc482828c82b7 0x188423d80bd19fe 0x288c4e7870d01be 0x47c3a5821b1c3e) (w 0x56c64c40bd8076 0x23fc18986db017a 0x13c101803b0da6 0x12cc0b986e1001a))))))) (q (q (q (q (q (q (w 0x3543aa40bd816e 0x7ec3a540d58622 0x1b4c05e831301aa 0x12cc37082030076) (w 0x3405b8173009e 0x1ecc29087b68077 0x2dc01d8548809f 0x97a01dc11f100e)) (q (w 0xe7c225830f00a2 0xd341d784791b42 0xec36740bd8616 0xbb4440808e8077) (w 0xc84440415b88f6 0x3ae20b9c1630012 0x7ee1e9847b14ee 0x17dc33b845917c9))) (q (q (w 0x1c4434886370c7a 0x56a101c52b04da 0x27a20adc1fb0646 0x8cc4a987df1d4e) (w 0x1f340c686ef0132 0xf4c08f8b951dfa 0x47c0ad820304da 0x29c09341fb8d96)) (q (w 0x49202ac0551622 0x3bac02a818d0352 0x17dc158826d1326 0x3b5431e86770c6e) (w 0x2c2c27688d680ab 0x47c3848b951a3e 0x80e3f280408353 0x37c41a89d70319)))) (q (q (q (w 0x1543c281a90406 0x18e431e86b90cee 0x7ec24982b11daa 0x15636583d304da) (w 0xb1c26f8ce302c5 0x3e24384847b1db6 0x9b405583410226 0x1b3402a86d3160a)) (q (w 0x3405b803b01d2 0x1fb424941a98dc2 0x1b3402a86d30352 0xec05b800d023e) (w 0x47c17680e90dc2 0x329405b899501d2 0x226a02acb9f016e 0xdec59040e9816e))) (q (q (w 0x161c2eb856b0cf6 0x25ec0b181b10132 0xf4c440826d0682 0x6a6001831d0d96) (w 0x15bc4408ec50ad5 0x168c18783c108aa 0x1ac42018401093a 0x6c42eb86610cf6)) (q (w 0x1d0473c83410156 0x47c00682ed016e 0x16140418e2a83f7 0xebc46d8b7d1d4a) (w 0x175c1f2408390ca 0xd0405581130362 0x1b4c0fd86cb04da 0x10e42d782ed0352))))) (q (q (q (q (w 0x34001811f016e 0x241d288ca8353 0x26406f8add0fc2 0x2af44958a5483f7) (w 0x25ec0fd891f0082 0x1272101c00307a6 0x82a110c0ab0442 0x6342f183e100c2)) (q (w 0x82e0558003135a 0xf34004806117bd 0x82c06f844d07b2 0x82e22a826d0006) (w 0x88410582a30d91 0x1b2c13682030da6 0x3a402a80b70352 0x6a6006803b0dc2))) (q (q (w 0x2d34386809901ad 0x47c1e9815b12f6 0x15401d80b7001a 0x35e0d4875f01d2) (w 0x11ec53b8edb02e5 0x35c36981130e1a 0xec08f834105da 0x1d7c00680550006)) (q (w 0x3a40d488690e96 0x2642b7810e81af 0x43e1e9897b0b46 0x18440b681850b49) (w 0x4407580e70baa 0x1b4c35289ad15fe 0x17dc31087d5021e 0xac476a86370c76)))) (q (q (q (w 0x21a406b852d0f4e 0x6a43d0875f0e96 0x3a402a80b7096a 0xee006803b0dc2) (w 0x1b7202ac0e90d95 0x1b8402a80d78e52 0x2dc01d8c390076 0xee367811f100e)) (q (w 0x39e00182010445 0x35a2087cdcf1a8d 0x2dc01d800d08de 0x2e541c8825c82b7) (w 0x9b408b86a50156 0x123c6f78b050436 0xf041f889510552 0xbac4b183630da6))) (q (q (w 0x2dc006811f11fe 0x5ce0ad803b01d2 0x18e40708b290e21 0x86c2ab81170ae2) (w 0x123c6f78b050926 0x3a405b817307c2 0x61646e82f482e7 0x25444b183f106c5)) (q (w 0x124a0d4c8ff05d6 0xaa40d48def1d0a 0xdac6f883ab030a 0xec00681730d96) (w 0x32940ad80e9016e 0x7b40e5415b816e 0x38ea0b9cea1061a 0x22fc1eb81730a2a)))))) (q (q (q (q (q (w 0x3dca0b9c46f1bb2 0x18dc1e083d30cb2 0x9b44f48ed51526 0x123c6f78b050926) (w 0x2f0c6f5830d117e 0xec05b82ed02e6 0x47c006815b01d2 0x56e36780b7194a)) (q (w 0x18ec2eb86b112e9 0x1d8c37580ff1932 0x1ffc5d041738ece 0xeac0b9821b1d02) (w 0x10ac36981b11be2 0x23fc49a86cb1b0a 0x340ad8003076a 0x1524074803b016e))) (q (q (w 0x23c0734173816e 0x11bc0878dcf07ae 0x5cc17680b7001a 0x3a408f815b0076) (w 0x6166e38d62811f 0xc645c3894d0949 0x53c53b8185086a 0x43c047851b01ce)) (q (w 0x2dc08f846f02e6 0x340ad80030076 0x1bac2f78068811f 0x2ac1b586b10bf6) (w 0xf8415f85a301fe 0x5ec57685710da6 0x10e43b38e790ed2 0x2dc36583b50966)))) (q (q (q (w 0xec0ad800d011e 0x214417a406981d2 0x3fe6f883ab04a2 0x71418780e110bd) (w 0x106c1a686d3073a 0xed41f080ff0856 0x23c36580690436 0x3a401d815b001a)) (q (w 0x1eec46386fe81ff 0xeac1288e850c42 0x86c07f836b1be2 0xec1da86cb00d2) (w 0x1a6074808f02b6 0x119207fc0b70752 0x2ac07f8cb71d0a 0x1a469686d300aa))) (q (q (w 0x2dc047815b0966 0x2403088a680d3 0x249425380e714ee 0xc1da8bc305da) (w 0x3fe5fb818481cf 0x6341d480e1042d 0xf045bd410f87c2 0x63432c80df089a)) (q (w 0x119476a82b10c6e 0x43c23883a9009e 0x3fc36980ab196e 0x23c03480e700aa) (w 0xec05b800d023e 0x36367815b01d2 0x2dc006882b1949 0x3408f8141047a))))) (q (q (q (q (w 0xb9c6c9400d8076 0x1d1201dc00d0962 0x3401d874d0a5e 0x238a01dc00d1ad6) (w 0x5bc181404f8a12 0x261408f804f03fa 0x12c4473819b081e 0x3b72027c6cd001a)) (q (w 0x284c0b1820d0c82 0x364c207804f08f6 0xec072800d0962 0x10fa01dc00d1ad6) (w 0x13e3ae8c2d1a66 0x12c402aca691599 0x182a034c03b001a 0x346cf408f801a))) (q (q (w 0x3a60ce874e81cf 0x39e034800d01ce 0x11c04bc0970235 0x287c1b2830d007a) (w 0x3d845f5403d9b2a 0x144329403d807a 0x1bdc0cf8051007a 0x4542f686db0a52)) (q (w 0xaac154821b04da 0x45c1578d5b055a 0x17b43698d5d01de 0xec006808f1aba) (w 0xf636680e700d2 0x33fc1d083d5168d 0x3a8c6ad88db16ee 0x7c00180df01c2)))) (q (q (q (w 0x13c414d40478962 0x168a070c62d0d32 0x17142b780e10d52 0x45c154888d08f6) (w 0x386294826d0436 0x11ec1e080ab11d9 0x11c44c8cff0da6 0x1b6c29480e101be)) (q (w 0x7c17380e904da 0x23c00684b1023e 0xec03486cd007a 0x367c06b86ba8077) (w 0xec0068d6f1aea 0xf66548d488077 0xac429781990e99 0x12dc310880e808f))) (q (q (w 0x1d1463b86370436 0xf402382110f06 0x354476e85710562 0x11e01d800d1b32) (w 0x3f435c8c9b1f0d 0xac431b86390c56 0x18c433b865480d3 0x3bc173883101af)) (q (w 0x3863b387bb0f36 0x1ae414c8a0b0b71 0x39e31b86390c56 0x113c18f80df1ced) (w 0x1adc2dc8455007e 0x61c318862b0bba 0x29d453c82e70ea6 0x140c282819b01ce)))))))) (q (q (q (q (q (w 0x1b24070835909f2 0x1d9c3dd85310562 0x13a400684b10f5a 0x116c1738f9681c3) (w 0x1d8429886c90ae2 0x6ac18f8008821f 0x35c4200411b8006 0x1b4c0558f99192e)) (q (w 0x1c120adce790e82 0xc7c08d8ec31bc2 0xd64173874102b6 0x14c4364810f0eba) (w 0x343b487610ae2 0x43e01d804701c2 0x296a08dc03b0dc5 0xb40da8b1304ea))) (q (q (w 0x20cc4f08069116a 0x15c4077845b1d3e 0x12dc34a40698562 0x9b476a869b0c6e) (w 0xac42b887950e92 0x56c58b806882b7 0x13a4006811b1b3e 0x43c01d804701c2)) (q (w 0xf8406f811680d3 0x241ea81ab1226 0x9b406a86d3063e 0x115440440d58006) (w 0x177c14c80df089e 0x305415885b50d7e 0xb9c0cd80d50eaa 0xd6427c85030a0a)))) (q (q (q (w 0x3840878069003e 0x11c01d800d0962 0x14c173874a80d3 0xec3d387a50b26) (w 0x1e7c29886c90ebe 0x21a2029c00d00d2 0x66c0738a7505ce 0xd6427c85030a0a)) (q (w 0x14c415886c900a6 0x1a43af879f0f4e 0xec00684b1008e 0x7d400180088077) (w 0xec30540479afa 0x6640744053801a 0x46c15880531b3e 0xee006803b1ab2))) (q (q (w 0x14e387836b0ded 0x2972034c0290075 0x1a437140d5805a 0x3866c7805280d3) (w 0x10046ae83c11ed5 0x27c32c80df01de 0xed44638a0312b2 0x1b4c78e809f9ad6)) (q (w 0xed42838dc10856 0xec0068d6b1ab2 0x1f0c37180690dc2 0x11c401f4069801a) (w 0x43e7ca82f481cf 0x9dc6f88da50ded 0x6e4181411b8622 0x16dc1b88015076a))))) (q (q (q (q (w 0x29e431c86b90b6a 0x9cc15885710a6e 0x35414c415b84ea 0x47c65482e3024a) (w 0x16da06ac5ff0bbe 0x35435f85b51926 0x47c0ad8015076a 0xac42b884e90a6e)) (q (w 0x3401d80690d9a 0xc44370827504e6 0x1b84366811b06d6 0x356034803b001a) (w 0xed400a408f811e 0x3540478d591ad6 0x1f0c034803b001a 0x281201dc6cf001a))) (q (q (w 0x25f42d980a7005a 0x1adc09181250536 0x1b042ff85df0cd2 0x1a622d869f0d3a) (w 0x1902047ce3509c1 0x28c456740a791a2 0x30c56640d5895e 0x24c206ac0d50237)) (q (w 0x3c6c0adc5091492 0x128422a8c0482e7 0x3154788417b893a 0x312c49a87a4830b) (w 0xbec2fc819b10aa 0x61e07782b10f9e 0xed45bf867f1ee1 0x2d742b384ae8333)))) (q (q (q (w 0x67631682970432 0xe82053c7db014d 0xf645a3419f84fe 0x6a600189131802) (w 0x6ae2fb86710ca9 0x6e645a856f0491 0x3b720e2c6a50da5 0x1eec6ba860b0236)) (q (w 0x9b43e48e5c83eb 0x18fc7c88bc88403 0x12843f1867b0ade 0x142410089e9074a) (w 0x3372101cd6b1a9e 0x80a053cc2d014e 0x3401d8d9f01aa 0xe942f887e081ab))) (q (q (w 0x30d428c420393d2 0x29c65f82030e96 0x2a3c01d8d9f0a12 0x29e06a86d3001a) (w 0x3a4309826d0735 0x1b4c05388471aba 0x1b346cf811f01aa 0x47c176800d0076)) (w 0x53c00d1b3e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,14698537099),(5,129660873231877634747785241),(6,1117019714067316767),(10,596749967690404270427043487776),(11,103375185313601849316196424),(13,794657),(14,14161666199),(15,8486520207832595775662),(16,1058472920454586482),(17,436943330585811472800078855681969345478671),(18,71032915243979706371031154),(19,8560329705972183711912),(20,9335169526511544574067),(21,9150512885651294593079),(23,69521315270104604231188594),(24,6368939076971017257972522568499240),(25,2332739578539458082276755456507936),(26,1393949039022681677936019624959045249339228186),(27,1917158),(28,12952805409),(29,9150449853950691901471),(30,15436726455),(31,1058466873409659014),(32,990912328974418034),(33,1966239),(34,66797394694720613905784863),(35,9298240006267967594703),(37,869281600038428811),(38,1085496717980836020),(39,856722215074999740898906423327),(41,8892366595144202551320),(42,1139543212648317135),(44,23576230405468593735196678),(45,8265006138415519318049),(49,139103657795805),(52,277626578289408836154760769051976193450854951487225874),(53,9298167925029865488417),(54,139104932995265),(56,8338914727844826472562),(57,37783175050993312379174934),(58,20771641845888016522526146648240021526),(59,17833500702891379806879758),(60,1058472920454709362),(61,479174399636760140134467503872101880922134),(62,1062978719373975691),(63,8338914727845095194738),(64,1040449725315358862),(65,626470505739649470926513684594),(67,950361788171845811),(68,36574286205914029650010134),(69,995415378846400626),(70,76473708761182573486997692),(71,76473708761182573151199346),(72,71334888480496226650529822),(73,66497856869814173953056908),(75,66498779238543056822280332),(77,53174251895117464725847500555589107744),(79,2821372338700420000110267115736147812180811801),(83,344406966280474434928189099731910484295711),(86,34231515423619814515075923824446013471),(87,131956026753114),(88,118207768879242),(89,16926990841650492131721241),(90,1761313),(91,9150643533478849101855),(92,8117553798412569755763),(93,8671010164365583343730),(94,40047435733292929892423957012279459871),(95,113259899133976),(96,8670960626972396986483),(97,1085496716705767610),(98,131956832157786),(99,16107815105),(100,1139539913039519931),(101,9298244509318241820877),(102,138554572914812),(103,9298086840439994327101),(104,9298194960924501876829),(107,1418702608608747552),(110,9298239996920775581789),(112,72846414743959523400319000),(114,139104395567159),(115,8670983144970063683718),(116,128658296979510),(118,4422040718792915483330936995831833),(120,131955221037084),(121,1013423728498032673),(122,8276094731445308140653526317793302),(124,707150362641645626),(126,3383643),(127,1013430327111704690),(128,8670956116774760177821),(129,74959267578856266007511130),(131,986399381619105906),(132,10505680474750054669412210551738910717909617860626),(134,856729468851143229779579912251),(135,37783211994006760236449824),(136,2069036061810208372705369107259398),(137,26296534919090934823247901),(138,299616248301339463385859964953),(139,299616248522722925113529073690),(140,131955221282874),(141,1139543212648161466),(144,113262180384815),(149,1058472921126355058),(150,1932097572563058717),(152,5030498141343689653481935330533408),(154,139103053217825),(155,126457998794886),(156,4612122900030191558685),(157,76473450479741743759220851),(158,7084234319280879165463),(160,105563720744993),(161,1008911880117485601),(162,1008911880251736097),(163,1139547610627752038),(165,1085491219952558233),(167,123708950945945),(170,4888575760105759737261836163317912),(173,9335169526511544615120),(183,76473450479735136621928507),(185,42041866001037801908814889798954762354),(186,76473745654661374050680946),(188,8523409193480704614602),(189,12987566294214371975200),(190,131956429406304),(192,37782510941178460310331418),(194,8671005666267541192911),(195,185597648390771263726246743806022783054860882767241238),(196,23576673185881404525993999),(197,39050758145177133411895596737628463130),(198,19647258430245742634549270),(202,127006882013353),(203,1040449725315268631),(204,623996742093032377857737351310),(206,8458334325150975837276229318696986),(207,103370832354908651641036825),(211,8043645209524696244251),(212,8670956116773082185842),(213,1292601819042373664),(219,19109802617489906538005272892369387551),(220,35726146524200334781242300260686430240),(221,121509995208846),(222,33853944816841031007215656),(223,21468247400057168896305222857806584666233359302687),(224,2620635682577669083426277507141292302430101518),(226,529874909218533075987961470990),(227,64987400576083633789354008),(228,2535526531840143661294372874616863),(229,15503794342),(231,1121528813870252205),(232,12987642858157554401312),(233,8634071641874446803142),(234,792352958149339777467081490464),(236,6369444173129812637842476311650351),(243,72846267097939997529555142),(244,343045836792535510081774765780566616981618),(245,71335294263840300300902575),(247,100067437764751),(248,9298244504365405536280),(250,1117019163908341880),(253,4685768995228058917289347967615007),(255,3579078222949680152605),(256,614087780321099807087980453945),(257,328071417629358492470716014945775349129242),(260,4132304886632685076520),(264,6490995069909336106780441988153376),(265,71032952232041246404968562),(270,138552290541615),(272,2454453841690654906408572048113695),(273,66499000662538279307149450),(274,102816485367922),(275,1058472921126330575),(276,100617327632498),(277,1017931725836279922),(279,4126059831970073725397927969633190445918314540),(283,1884366),(284,9187577556224219463794),(285,86062900003003136018570180637081017500199809949360154),(287,8670956121173276180594),(288,9335137998014544208072),(289,8117508746471296729245),(290,139104060121269),(291,136904768463029),(301,40047760311270734364288657925132599411),(311,1687711),(316,9187564043223428407410),(318,75263897376242569917702327),(320,71032915284526946693070962),(322,8486511185786645037089),(323,1121528811319795827),(324,8117553798961654112403),(327,1670888794243072032),(328,8670983144970533855347),(329,767549120744280908782603853851),(336,76171477279255116050219122),(348,37783174906860529969782809),(349,8671010169867168505971),(350,614090802672497231485666066463),(352,1917102),(353,16107815071),(356,139101174472872),(357,193528073035808),(358,4243165518152532705302),(363,623997044324473749823011897524),(367,93695994163116321102151711),(369,8486430117694817927195),(375,5030631855493097532009655514169375),(376,71947000857817276047921273643926290454),(381,18136064199188913963876374),(382,1121523314097201198),(383,123159329751244),(384,623994626251401542333050617880),(386,72846488039964288179699744),(392,37783396492972694656450592),(397,9187537021624724111406),(399,8670956121173276352647),(402,963883583713894534),(403,8486470663288824971398),(409,37782510941170765541081120),(411,1040455773166362759),(418,76473450479741743960539250),(420,38386042735230309766337391595998986354),(421,1032495794575179479080858001434),(426,284745856294081232413839851546),(427,160949132097927575430135726094),(429,97024377391585950821515286),(437,132506251927705),(449,9298244509318241714317),(451,4612203985716957077583),(452,26297125304972734776991766),(454,284755831075917288663650066470),(455,8671010108833265868823),(469,83566574952471),(475,27505276271257128777539606),(476,3210102781589172961294),(479,8855446083207043825806),(486,120410819158130),(489,120410953375858),(492,120410684416114),(494,29319661228462737220427798),(495,8043748803866770071667),(496,1135012671697158205),(500,337599988720117805064051561485206869958682),(503,43222492662000807533862934),(505,2535600816706494325583344669671456),(507,75264524642103368145567896),(509,9335174030111171895410),(510,103371201177208933120139334),(516,1121528813870309583),(517,96716463893623736394522639),(519,9335137998015014060238),(523,75264524664630714949877933),(527,1670871199909281824),(530,1085491219952566425),(532,37783396492984790827851801),(533,15101165721),(536,136354475983053),(537,1540278906014588953),(539,129208120082546),(544,284753715308100463677694885914),(546,1917121),(552,36558212231945481753190616954401185814),(555,1551065846434694402813209048833752214763216698930090164256),(566,240186664672818719375585697814),(570,1121520566727778418),(574,9335174025712856998109),(575,1121528813467205789),(577,34759975013187610843996185),(579,1139527816330846322),(581,9298276019114752237646),(582,12618090910408098897945),(585,138554170261628),(586,5111707018196643172748769666269206),(588,9298276029017134923869),(589,37783396492986988307562525),(593,29319845736432572427624479),(598,129208120270962),(600,15436898419),(601,15705333875),(604,2535585955985303265378411156332566),(607,9150643533480057020530),(608,623987673857924007602229084191),(615,29319845736435318991872026),(623,8634004066987234681004),(625,113260301246479),(626,1139543212646965297),(627,3772978842397303845547784043626528),(635,5111746634093797832068130436022303),(638,8670987641972487217325),(640,9335174026812368273522),(643,9335169526511208890573),(649,1058458625931321514),(652,792358098593123057195991621664),(654,9298244509318241714380),(666,14462751815227515977774),(668,3772978844210323613064456088846358),(670,37783101264017565484982304),(675,5111721883151140672952361902407702),(676,1966314),(677,75264524642099519720636530),(679,916141522391061676920597569591),(683,11806461178467179749408),(684,41875712444610676883501047702073311264),(690,134705409581170),(692,124252666609715),(693,134154512908402),(694,124258908258418),(700,36272091640008665385730100),(701,76171514199737919440044079),(702,61479310120983581885907971940762877992),(703,139104933027954),(704,136905641074802),(705,136905640812658),(708,37783396492990286842298397),(712,9335137989766931775669),(713,8265123232001669980187),(714,626472622171607621113958744179),(715,1135030266030686301),(716,1135041810500321395),(720,7342241038334381260822),(724,1139539913844940914),(725,711654509138894875),(734,1966273),(735,554663031953063593589370748986),(742,556722723802846370701950493530135640408095),(743,218254266155014),(744,23112760260770772661238221772779503024629979996192),(747,8782716688776668839248514517295126),(748,224853617901608),(749,3449143),(750,3514655),(751,3547451),(752,62871780211568413543907354),(753,86748065148960638278828054),(754,8539508527291192037313336679260182),(757,3449113),(758,34759975013187610776698911),(760,100061396852759),(761,963870386419859479),(762,29318849468124207614500886),(763,3383583),(766,128105185640615),(767,3547423),(768,216057524879400),(769,33853944816841031007174696),(771,16926990841650492131721238),(773,136355147202680),(774,26296202859673312393682958),(777,8634112154476527411223),(779,1013430876330533017),(780,1139547609620996210),(784,3383607),(788,3547447),(789,3383611),(790,3416379),(793,1693419988129865753),(799,3547457),(802,3219811),(803,1085496717980950733),(806,9187564042676491477199),(810,1585335794821455904),(812,3383639),(813,1544798451580813362),(814,34760196396652087761698838),(815,3514711),(818,4198743543484740240142085761785870),(820,3514715),(822,4612208489316584226848),(823,124829265653053476420935767),(827,3514721),(828,616562451916671906465533198450),(830,72844901912760708811284618),(832,37782326473739374294351901),(837,1080987620258201714),(838,1139539912234213546),(839,1139543212648005808),(841,36573585126059736060846112),(843,1085496718316396658),(844,3416435),(848,37222805907832086584262199461485469718),(850,299607786041985620508739362830),(853,4464634536726974890016),(854,1950089428668399638),(857,225331384312115152915699851293),(858,19109802617489906722472713629464903711),(860,3416445),(861,131956831862838),(864,3383667),(879,1121525515335147634),(888,7896044219949998620695),(908,106108710928407),(912,5111677307638172462085565896876110),(913,34759975013187610843996182),(916,4464621025926280831008),(917,96723215973969593341706272),(921,131953946181686),(924,16108011694),(925,16108044462),(926,124259109585010),(927,5030577378574623272927198748041247),(931,1855580357618270240),(941,240188176272914176823452237855),(958,710615365687965782955581202463),(967,8043744286519219970071),(980,1085473073916026911),(984,128657893621807),(990,1080987620258463858),(991,39881261899389527615064919489227513878),(992,16108011726),(993,1966310),(994,14228791499),(995,113813010628689),(998,2398346975798534291481),(999,10551947470165694996502),(1000,783720354011013254),(1002,3449209),(1004,596758433233301089616807788576),(1006,1058473471284658290),(1007,14430077081),(1008,3579028655864109285398),(1009,4464634536726169583648),(1011,8486484160886587252763),(1012,2892063),(1013,1589849285690908694),(1015,1058466873409683663),(1019,27506087995559712257204246),(1020,86441553801713007995387935),(1021,708131022280062442320593084447),(1022,8855301932278463569979),(1024,16108044518),(1025,10551947470165694996494),(1026,309519467786282299260091490318),(1027,123158188507169),(1028,4612172460519632371744),(1029,842271545871089778),(1030,34456378341592113233592338),(1031,11437526296992653131814),(1032,11806479192865622130736),(1033,124256760250451),(1035,3568463638731180204319252985861559943076257824),(1037,8154325639884241059904),(1038,1139543212648366288),(1040,1040449725315334286),(1041,1013430877135569050),(1043,1139547609016713330),(1044,9335137998014610997405),(1045,132504036319263),(1046,2892097),(1047,105563720712225),(1050,120407060603014),(1051,2842939),(1052,2580767),(1057,1040449725382910154),(1059,128658297323616),(1061,1040445326933483655),(1062,123709286916303),(1063,4464634519132641361952),(1064,2629943),(1065,1445686270402805782),(1066,1032479775902164654429017956383),(1067,2810167),(1069,3449175),(1070,8892389116448727556303),(1071,3210048751038095417370),(1074,139103053766856),(1075,1013357198849597463),(1076,9150593972441799458873),(1077,113260301787166),(1078,131955221053470),(1079,131955221332032),(1080,1589806406616612896),(1082,1139547610090455154),(1083,1062978720179241074),(1084,72846451587902581052252274),(1086,69823509831548701609443443),(1087,4888642612495138361615667000754290),(1090,2398324453952106733582),(1091,126457662914590),(1092,128656686170142),(1093,94909347827387610566189106),(1094,8486340029205837258813),(1095,113262583087151),(1096,19647110820264355939139598),(1097,132505111175335),(1098,9150670557827942449320),(1102,9298167939323516395550),(1104,8671010155020405497970),(1105,1135039063399211180),(1106,71032915284523648158122098),(1108,284755830743754298146871984154),(1109,1445719259778662450),(1110,9298244509318241452204),(1113,864792845160399020),(1114,37783211921949166198521888),(1117,10551929453568162258958),(1118,98967926169768),(1119,132506252378321),(1122,8892344059001573703704),(1129,76170591763467142023053466),(1130,1116976274834137143),(1133,132505379938511),(1135,129207784136843),(1136,1058466322848465038),(1138,129207784038539),(1139,1139543212648317098),(1140,1666466560019808306),(1141,111834973429807369564209202),(1142,5131994359914374330721875517505558),(1144,7084369466306188484638),(1145,71032730754029767500349595),(1146,1139531116342493384),(1147,986406529451647123),(1150,139104060407989),(1151,9335169526510470668403),(1152,11585073225236054728730),(1153,8523364152535823220878),(1158,139104597278893),(1159,113810124955694),(1161,1058466323049865370),(1162,1139547609218121885),(1163,15705161775),(1164,981902925864427635),(1166,792356585627693820369307140151),(1169,968390482010407111),(1170,123709890977992),(1171,71032915266509249380204658),(1173,1810641),(1174,936862535503962271),(1178,15101255884),(1180,16711950540),(1181,9335174025161289031864),(1182,1085491219147604166),(1183,123709823721632),(1186,9335110967620418527346),(1187,3579082717203525926944),(1189,1017933926604423282),(1191,1058466322915647686),(1193,118211594494102),(1194,157786428899360),(1195,986406526230118514),(1198,27808651491856696322809878),(1199,71032915284528045936205938),(1202,16926990841650492131688462),(1204,8892389116448727548018),(1206,1121528813870252208),(1211,3579028655864109285390),(1213,1040449725517127830),(1216,3579082731498653351962),(1217,9335038907277064642675),(1218,1139539913509396685),(1219,1139539913509298381),(1220,27808651527870649867649046),(1221,26296202859679909463449626),(1222,8486466158589753491595),(1224,1085494518957400233),(1226,128657894522976),(1227,8670987639222433071242),(1228,37782916774043986778521632),(1233,968389382498762887),(1234,5050916748228279694518374927663136),(1235,1085491219147604103),(1237,1558357077675171922),(1238,10551929453568162258970),(1239,1121520566324584562),(1240,1121523315976364201),(1242,71032952232058840738758770),(1243,1044962122311319758),(1244,1040455772629491847),(1245,8486511180284925698087),(1246,8486466158589753491531),(1247,1139547610761887858),(1248,9187564045424532250829),(1250,1711502556964552764),(1251,1121511768218574962),(1253,1058466873409683661),(1254,9298276030116244635762),(1255,11437373169657520209951),(1258,1139540463198052466),(1260,8670983144970466771151),(1262,1139528917520367730),(1263,98416425255046),(1265,1121528814205984976),(1271,76171514199766513923891408),(1273,9298240006267967611082),(1275,1540278906819895321),(1278,8560329705972183736494),(1280,1058466873409667279),(1283,626472924513770032253898473670),(1284,120960977616923),(1286,9335174027361318961352),(1289,1139543212648267957),(1291,837756402579759239),(1292,75264524664630714949877934),(1295,139103053611165),(1300,111838699131638170830815282),(1301,132506990485703),(1302,76171477279255118197964914),(1306,1139534962686836850),(1308,37783396492990289057120288),(1309,1058466873409265803),(1312,127008761258150),(1313,66196141802114400741752854),(1315,29319845686869884500394006),(1316,139104396075209),(1318,8670983144970533838963),(1320,777500097263769101223275757627),(1321,1085491220020125856),(1322,9298244509318174605513),(1323,139100906021032),(1324,121510733349021),(1330,1139544862318362829),(1331,1058466323184050376),(1332,1085496717980852429),(1333,16711868620),(1334,1121523315976560841),(1335,16711778457),(1336,1085496718383653069),(1337,1139539913106604205),(1338,11806479192865622130720),(1339,990912325082046578),(1340,11806479192865622065184),(1341,1139547610493149365),(1342,1139539913106481325),(1344,1139539913106366621),(1345,1916975),(1346,864788446912536744),(1347,9335137998015416770772),(1348,37782510941170765541015584),(1350,5050916748228279694518374927654944),(1351,9335169526511208620205),(1353,130306826453197),(1355,986403230916870298),(1356,76473745654662473360932978),(1358,1044962122311327951),(1359,1035945575999725770),(1361,139104597410001),(1362,8302021239149329752179),(1364,986399382491603098),(1368,8265069192108837552161),(1369,502641438239300500158173913110),(1372,113808983597131),(1373,69823804979453883109982376),(1377,9298244509318241714379),(1379,1058460275534569670),(1380,76171514199766512648708300),(1381,1085485721589465289),(1382,139104396075212),(1387,1044962121035858055),(1393,15168348274),(1394,1067469673812541582),(1395,1121530463137489065),(1396,1540294300586926102),(1399,27808651550416138681237526),(1400,4766908538978287230469930816168050),(1401,1139543211507310793),(1402,8523382168583667310797),(1403,139104932864221),(1406,132506722214088),(1407,11437373169657520111647),(1409,9335174030110903509197),(1411,711652309847171095),(1416,1842004685268148230),(1419,37782289463144991374442527),(1424,139102986346675),(1429,120960977551507),(1430,1121528814138876129),(1431,1044962122311000233),(1434,129207784546474),(1435,8671010163818982113394),(1436,1121520564580032626),(1438,10551947455322220896270),(1439,1040448076048335047),(1448,1008921229322182856),(1449,19647073926779507122053142),(1451,8523413684433464967302),(1452,8338874179505261527154),(1456,968387732626915470),(1459,1040455773166624934),(1462,309512515282083774287235506190),(1463,544759813427198308464242081834),(1464,916113412467674390415538610231),(1465,11437499272096421175334),(1466,76472675576862014193336434),(1472,1121528813870399654),(1477,1049465171377447046),(1479,1121528814205796553),(1480,1966286),(1481,1058469622188712090),(1482,7600896314770914394139),(1484,1585335794820972573),(1485,708167596529302768272017711126),(1488,26296202859679909463449614),(1489,1058472919313989746),(1490,1058473471284396146),(1492,1139539913509134509),(1493,1139539913509036205),(1496,1139543212648366256),(1498,1139547610761625714),(1499,1135028616763613340),(1502,1058466873409249419),(1503,123159598211278),(1504,1085494518957547689),(1505,9298244509318174744777),(1506,1121528814205984944),(1508,1139544862318485692),(1509,1139547610761887925),(1511,1139544860908757149),(1512,1121528813870391469),(1514,1121523315976298665),(1520,1121524415823773900),(1521,1058466322915647630),(1522,10551803340134145040398),(1523,1121528813467689120),(1524,8892344068353730928655),(1526,623997044324487282064853745838),(1527,1139539913106628796),(1529,1013430323420307610),(1532,123159665287320),(1533,1581110),(1536,1058466322848104590),(1539,8707921672960638042284),(1540,9298240006267967209642),(1544,123709890945181),(1547,8486515701484189466785),(1548,8670960626971792859293),(1552,9187564032779678744752),(1553,71032878391039350506381512),(1554,11437499272096421175318),(1556,1139547610493157490),(1557,15705358383),(1558,981886983817388059),(1559,963857191877664907),(1560,75264524642109965081100456),(1561,1139534963089514610),(1563,11806208974138932191257),(1567,1842038771873669164),(1568,1058466322915647623),(1570,8892389113150192607367),(1571,1121530463808970936),(1573,1085496716705767594),(1574,1085496717511073962),(1575,8338910223695174844530),(1577,1013430325634900122),(1578,8486515704233438339277),(1580,25390246441298027364966406),(1584,1099007517198532722),(1585,309514329630138465305336471574),(1588,126456722620463),(1590,224307486441571),(1593,1139547609687761010),(1596,1058460275534569614),(1597,16175046832),(1599,17833574498879822037737478),(1601,9335174032310597722319),(1602,1085495068646301872),(1603,1139547610829119713),(1604,129206173704365),(1610,9298276025712023183453),(1612,1425515),(1616,1121528813870096557),(1617,123159127523375),(1620,15436726319),(1621,9187564045425672847533),(1622,75264635291046463315312792),(1623,128656686120984),(1624,10551893420373096783894),(1626,8707921672962383143112),(1628,1540340481685938263),(1630,16107814959),(1636,1966127),(1638,1687599),(1639,129206643695786),(1641,9335174030110097776754),(1642,215421213946507966182341214239),(1643,299610809168213914324107051039),(1644,131956630470770),(1645,10552519497137359413270),(1646,8043618185727237677083),(1650,626464459819058608748285313172),(1651,123158188490785),(1653,9150512902143969075257),(1654,66498779238544706291048588),(1655,9187564045425673101465),(1656,1950076232918024206),(1657,111829881506892948957519927),(1660,616566986052654815771499258056),(1661,1040430481513177223),(1662,9335110971468507898056),(1665,9335174030110903369933),(1666,9335169526511544524915),(1667,117651435413527),(1668,1139543209829310579),(1670,8670987648570161209459),(1672,1884207),(1674,1008911880251703329),(1677,9335137998015349399721),(1678,9298275991627162722397),(1680,76473450479738993033724076),(1681,34759975013187609233186838),(1682,2535585958705792232934540560678944),(1683,61356379956211997005307926),(1684,9298140900131283918875),(1686,9150666051479267893455),(1687,1058470170803527819),(1688,1040449725651345550),(1692,86446239585456102966550550),(1693,1040455771018895529),(1694,9150670557277851410639),(1696,11585046203638290464813),(1697,9298140883638609731611),(1700,1499182),(1701,1581102),(1702,138554170458236),(1703,126458871267424),(1704,138553901826172),(1705,1884239),(1707,1917041),(1708,128658297012282),(1709,128658296766492),(1710,128658297274458),(1713,990912328974811250),(1715,11585118260681968443421),(1717,15705358542),(1718,86871888822305),(1719,131956832206944),(1720,1058466322847604819),(1721,9150593986731289845789),(1722,136355549855864),(1725,1058466873409659027),(1729,8670987648569691291822),(1731,1017933924591100018),(1732,128658297061440),(1733,15705358510),(1734,76473708761179823500034248),(1736,15705358519),(1739,76473450479738993235148974),(1740,126457663143994),(1742,1884334),(1743,1884343),(1745,282266651374322594358569009170),(1749,37222846517228019213326998165016215700),(1753,129207314800841),(1755,37781108803955435071840278),(1756,8670956116774760267930),(1757,581898014790542441863391010931),(1759,1067473522573025395),(1760,9335137995266167857359),(1762,287236849089221411937397956634),(1769,1531950),(1771,13909362977973501091862),(1772,8634067138824910782578),(1777,9187564043226314358990),(1779,1302574),(1783,128656686399546),(1784,1116998272919207993),(1785,128656686448704),(1789,9187564043226247192749),(1790,8265123235304366096417),(1794,15436726431),(1795,1139543212648112304),(1796,132503030833198),(1797,1693422187489157176),(1798,55312968343251016309014559),(1800,15705161921),(1801,126458468614234),(1802,11879669806),(1804,128657491869786),(1805,123158188458017),(1806,126457663193152),(1809,15436726465),(1812,9335137998014611325100),(1814,170979897163798),(1815,777474102996887604790609461278),(1819,1932107468168159302),(1822,132503030800430),(1824,995415378242396298),(1826,7084369463005371957271),(1827,1558366973212639306),(1830,1139544860841803964),(1833,86446239720617418101612566),(1837,2398324453952576544793),(1838,9150512907648506642489),(1839,1540278906819698713),(1840,1139534414675697817),(1842,1139543212648366268),(1843,9335137993614417010803),(1846,1139543212648267964),(1848,1288108110657085466),(1852,9150449853955188408377),(1853,8855419042361449373723),(1855,8523413671237714567306),(1856,34759827362673827502284822),(1857,34759827362673827502284825),(1858,309519768837001462063827255318),(1859,13023793172640925220895),(1860,1139539913509404845),(1861,1058470171138973835),(1862,9335137998014544224463),(1863,1139543212648169641),(1864,1058466322848489614),(1866,2398324455051618361358),(1867,783713206447235206),(1868,623994324019996184319509495980),(1869,26297162157928485549760526),(1876,1139547610090717298),(1877,1085496717980688557),(1882,1040453024387555530),(1888,1139543211977171104),(1892,8043600154838469697559),(1894,8043708259925788049435),(1895,9150449851754554531870),(1898,96718677800160054364004384),(1899,4543735157975533664551676160458777),(1900,9298140911124588765262),(1901,1139531664151781490),(1902,136354878570616),(1905,1966183),(1908,9187537018878160076914),(1910,1121528813870358728),(1911,37783396492986988307603485),(1912,36574286205931623916429337),(1915,11879440430),(1916,126457662865432),(1919,1085494517749522601),(1920,8043645190834743615543),(1921,9335137998015349252265),(1923,8670938105125499658439),(1924,544758000112580153331349168281),(1925,1121528813870227632),(1926,1085496717511106767),(1927,1058472916428152946),(1928,129207314800844),(1931,626472622171607629910320201843),(1933,8265127751551800688754),(1935,1121520016166224029),(1938,71032730763038616022532234),(1939,131956428505135),(1940,136903090692231),(1944,309512515282083774287235506198),(1945,138553901154351),(1947,5111736738430579021288643240517664),(1948,569518310358178036727345963040),(1949,16108011567),(1951,1085495068377850032),(1958,1932094823784398922),(1960,1139543211641364653),(1964,1085494517682487497),(1966,131955221004312),(1967,777492843671939859775008243771),(1974,1581086),(1976,1085491219147604110),(1980,136904701452454),(1982,284753715308100461477128036381),(1984,1121528812326428718),(1986,792357794553666578273781809182),(1987,94905288935630121780789279),(1988,29319661214943689786515478),(1989,9335110967620351402099),(1990,990912328907702387),(1993,71635385522569407101362208),(2000,126458870366255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc54383431b19 0x305a06ac50913aa 0x129c6e0898d06ca 0x35ac1da8af30a0e) (w 0x34053806301aa 0x148c44640a78076 0x1a34491420b8ffa 0x8640cd8b6113ba)) (q (w 0x49414b829900a2 0x18dc04c85f70c56 0x1692106c2f5031a 0xe8210bc7ab0a82) (w 0x85a119c39f1e0e 0x1f5431b82f91dc6 0x85e13685fb0bee 0xc5c1868a1f17dd))) (q (q (w 0x49404c805116c2 0x1f0424382170246 0x834154820b1002 0x9b407788010f82) (w 0x1ca41f4420b8d76 0x47c6b7820b0da6 0x3435d803b03ea 0x24d2105c6cd01de)) (q (w 0x1f0410682a917de 0x168a106c0631002 0xaa43ea85c50ade 0x2ac4d6818d0bf6) (w 0x82c031820d0da6 0x31435d80ef04da 0x1b340fa8d9f014e 0x29e371800d0076)))) (q (q (q (w 0x80c105c0df06b5 0xbd40b986d30be2 0x142406a8d4f02de 0x7d46b5803d0402) (w 0xec053800d0d9a 0x3a3451581e6807b 0xd644a285090482 0xf042b7856a81ab)) (q (w 0x3b6c47685a3045a 0x11546ad86b114ee 0x184c11081130bae 0x3a403f826d0da6) (w 0x5be257811f1b22 0x27c089842b01c1 0x1fc13686d318aa 0x5bc173884701d2))) (q (q (w 0x12bc00f8a8f0362 0x7d401e800301aa 0xec053800d0d9a 0x1ca417386ba807b) (w 0x25140c28d6f0dba 0xf43e087391002 0xec053800d03ea 0x1444aa8124807b)) (q (w 0x1154492802f0f4e 0x358c56580df0216 0xc08f8879047e 0xa4c4d6409f86b2) (w 0xb9c3aa826d0aae 0x19ec31f85ff0c52 0x1a943aa40d582f6 0x39c173805107c2))))) (q (q (q (q (w 0x3543d38c451ee2 0x1ee4364809f0da6 0x3534291853106b2 0x29c01e87af1aa2) (w 0x1b3401d800d03ea 0x215431c8210807b 0xec26082b105ce 0x1b3470980ef099e)) (q (w 0xf42d7800d01a2 0xdac2978708813f 0x87c3e683ab00a6 0x185430e81a102b2) (w 0xb401185cf0002 0x18ac7c3829900de 0x2db47988637001e 0x353c173820114ea))) (q (q (w 0x13a470980ef013e 0x35ac76e8ca90982 0xac42d7803b001a 0x3e29b86cd007a) (w 0xe94011cc790619 0x247424f8317082a 0x18e4339805116c2 0x215440287530132)) (q (w 0xac40068d9f030e 0xec00786cd007a 0x180c2dc402d8f36 0x99401a81b506d2) (w 0x291c4ae86b904d2 0x2ac2fc8f31076e 0x1b4c17387530ff2 0x14c407786c9005a)))) (q (q (q (w 0x1eb43cd87a50932 0xf415885af001a 0xb627485370d9a 0x1d2442a86730ca9) (w 0x1b5201ac2b104da 0xd453a863910aa 0x236c01140358562 0x1b0c5b08415062e)) (q (w 0x3cc43e680510132 0x164c3a5886916da 0xb417380350f26 0xf479c86c90562) (w 0x3c08f800d0d9a 0x215431c40238076 0x364407480359daa 0x8c3058d5d108e))) (q (q (w 0xf4158803b001a 0xdb40de40238d9a 0x116c54488090946 0x9d413682730e92) (w 0x1e3c03a406f8562 0x1be03783330e92 0x1e4c3a588690391 0x13a401682e700de)) (q (w 0x1b3401e8f390d92 0x1b4c29b811f001a 0x1a4c07440238046 0x3574423845b1b22) (w 0xac400680230c16 0x37c2011c6cd007a 0x17c4798402d8856 0x19640cf402d805a)))))) (q (q (q (q (q (w 0xdac31b80510de6 0x1d2439f8ed50d4a 0x1b8469e86d3005a 0x1b2415882e70186) (w 0x34366803d1e72 0x3c01183b5023e 0xa646d18a78805b 0x19c31686371f0e)) (q (w 0x17dc13a826d04e6 0x200c5b680090bf2 0x3bc028805d00c2 0xb43058d5d0332) (w 0x16bc01d800f0046 0xf479c86c90562 0x3e08f800d0d9a 0x35bc17380350d75))) (q (q (w 0xf479c86c90562 0x35d4062811f0d9a 0x8e01d800d001e 0x9b479880ab10cd) (w 0x35d401182e70d76 0x3ce4364800f018a 0xf4366800d023e 0x2554738802e801f)) (q (w 0x47c43c8d1d0216 0x3d2011c0df0006 0x14140da85b90bb2 0x18dc33884ff14f2) (w 0x9940cd86b910b6 0x17e42fd85f704d2 0x2ac4d6818d05f6 0xb9c3a980230da6)))) (q (q (q (w 0xd6436481a901be 0x182c76e87a50a62 0x8e15885af0f5a 0x1042b584551389) (w 0x63412880df0432 0x3d7c427402d87a6 0x254c1938a1714b2 0x1b2c016809912ae)) (q (w 0x1884158811f07a6 0x18e435c86370c56 0x82c0c6402d94ea 0xd60068236805f) (w 0x6e2033c0511801 0x358c004826d08aa 0xc11f831f0d96 0x37c521406f86b2))) (q (q (w 0x3ac14c40758246 0x203430e81b50002 0x1d405280a9043e 0x17fc2ef8a790062) (w 0x21a40bd867b0c7e 0xac413a826d04e6 0x19a000c35909d2 0x26b445d803181be)) (q (w 0x17dc33b817b0e96 0x453a86370c7a 0xd4173806f0da6 0x3c01182b103ae) (w 0x3401d86cd007a 0xba000c00d1b3a 0x3b5413686d30c26 0x211c6c880e900fe))))) (q (q (q (q (w 0x47c0118001095e 0x1b3401e82b1001a 0x1bba000c03b001e 0x11346a983c11cbe) (w 0x37c171836b08e2 0x1b4c32c85f1031a 0x80453a802d0c6e 0x3b7465486c905ce)) (q (w 0x1b3401e82b1001a 0x408f803b001e 0x32147c9854c8047 0x280443f8b8b08aa) (w 0xd641da8c45127a 0xf4366800d0046 0x408f803b001e 0x1c40e280e88047))) (q (q (w 0x14403080091b0e 0x35ac0cc801f0006 0x401184af0c16 0xac42d7803b001a) (w 0x600786cd007a 0x3b5431e867702f5 0x1b346b782e70d76 0x35d44008739007a)) (q (w 0x3c00680010f82 0x8fc06f819c8047 0x1a9401889ac805b 0x18e42fb802d0da6) (w 0xb9c35d8ed50c6e 0x1ce44008d750046 0xac400780010f82 0xec00686cd007a)))) (q (q (q (w 0x2ae44ae40018d9e 0x1b72007c45b18c6 0x3436c85231056 0x7b410a40018002) (w 0x360e7896d1126 0x12b4011c04d086d 0x2bf45ba402d8dbe 0x340c00681930396)) (q (w 0x134c61481cf12da 0x160c14185ac805f 0x159413082ec8063 0x9a410382f8806b) (w 0x154c2858a6a8077 0x13628489be807b 0x58a030c41d1dd9 0x9e42bf8cd315ce))) (q (q (w 0x1be4f9844e80cf 0x239c69081c30d1d 0x3e4c2aa40719b2e 0x115452c84dd171e) (w 0x2964c28a6a813f 0x32c5498cf91ac5 0x18641e984d314d6 0x1fe03f84ad083a)) (q (w 0x29e5ac8f0f0899 0x1d2062c2b718fd 0x104c48140cb8fd2 0x12743f58d3081a3) (w 0x7ec020845507ea 0xf4c4bd80990006 0x35616e8c988083 0x5a070c2db0e9e))))))) (q (q (q (q (q (q (w 0x244c328832b0782 0x37c58887031552 0x49c0928be50152 0x19ec33885ff0cb2) (w 0x12d4070835902f6 0x5e16d86d3070a 0x1c0c47a85890ea9 0xc8441a810b010a)) (q (w 0xd644708c011d22 0x1d4c00b805101c2 0x5e001811f05b6 0xf0c19680190221) (w 0xee420184a1093a 0xee46b8849c810b 0x37c1e089128153 0x784254829b0ac6))) (q (q (w 0x1112070c6c91b06 0x22ec2fb867102f6 0x291a073c0170da6 0xe9406f803f08aa) (w 0x23845f18c010642 0x2ac0738051088a 0x180200bc6d3002e 0x183c480870d056a)) (q (w 0x114c0b680df01f6 0xee420183c10032 0x216c2fc862d0156 0x17ec2ed82df0306) (w 0x6610d8ba11176 0xf04254888b08a5 0x39e1ac85610abe 0x8d400180190011)))) (q (q (q (w 0x39c0bc821b1742 0x3840eb884b007e 0x18b434c85db05be 0x12d445d85f90bf6) (w 0x359a00cc3590436 0x17e43d3870d0c5a 0x26b40bc886514b2 0x3a4419080df007e)) (q (w 0x6402888e11802 0x2fec10d844506b2 0x360a00bc6d3002e 0x111400cc4ad05ba) (w 0x3543b14017802e 0xd64065817a81c3 0x32c148875e8197 0xb6c3a080ab01c2))) (q (q (w 0x643b140e18da6 0x5e00b80e101aa 0x2a740c882dd1575 0xb6c00b84b316ce) (w 0x25dc11386d68033 0x2a5c02883a501be 0xd646d988e1129e 0x6600b831d0032)) (q (w 0x6407f80410dad 0x316414d4017802e 0x7840b4832d06de 0xb7c20184a1093a) (w 0x18b42ed885b0ce2 0x17e42fd85f70786 0x86c05588bb0772 0xb6c299874509c6))))) (q (q (q (q (w 0x60c0424019823e 0x176c42d867105be 0x22ec4b285fb0bee 0x952020c21b0156) (w 0x4e00880131c5a 0x1b4c00b80191a95 0x2ac1c484a08033 0x643ac87411d0e)) (q (w 0x66369801705b6 0x2e52042c1530849 0x1bbc08a80df18a6 0x32f43c58781010a) (w 0x2fec6a5811f0a66 0x6600b80190d9a 0x35626a8bc10425 0x12b41408647061a))) (q (q (w 0xb74364891701c3 0x31a073c2db018e 0x35042da40e9802e 0x30fc31686b9056e) (w 0x3ae09389650bf2 0x31341a9819b16dd 0x162438484791c22 0x1f7c47f848b0f1a)) (q (w 0x86c3c5809d0dde 0x28a207fc2db0e8a 0x3ac2fc86850d32 0x1e34271821b024e) (w 0x1d143c584b50916 0x6407480ff05b6 0x1b2464c811f01ce 0x1b2448b8d05002e)))) (q (q (q (w 0xb7400b80e901ce 0x3ae2998d4a81d3 0x5c07580e90eb1 0x30440a88a5281d3) (w 0x1b0c08a8b9501ff 0x1d143c58781010a 0x6407480c705b6 0x3ac00b811f01ce)) (q (w 0x31e07587588033 0x348a00bc0170032 0x1d443a485270e32 0x17b43cc401985b6) (w 0x178c02c89ac81cf 0xe1402080510026 0x39c293821b0156 0x1bea009c6d30032))) (q (q (w 0x39ec3db81150316 0x6669684b3063a 0x64020c5271a95 0x12d416d80130d96) (w 0x1d42009c6cd002e 0x39fa00cc2db0082 0x39ec4d685e311ca 0x1b2439d8cd90a4e)) (q (w 0x10636980ab023e 0x15b202cc431086d 0x255200ec01d13be 0x39e24b8e530b2e) (w 0x5c00c82dd0081 0x12b42a440198026 0x4e00980191a5a 0xebc68482cf1e11)))))) (q (q (q (q (q (w 0x17843aa814d11b6 0x14422a845b0e06 0x19942f9898103fe 0x1d2466e8539078a) (w 0x1b4c08f82db0e82 0x1062f686d48033 0x1b4c00b80130032 0x58c18c859081d3)) (q (w 0x12841d28eff0742 0x196422a80510ce2 0x197416780e50772 0x16fc24a83c515d2) (w 0x6405580e90eba 0x5c08f82db0da6 0x3a5a00cc013092e 0x3a6410887d07be))) (q (q (w 0x15c41388dd70c65 0x42e3cd86f30f3a 0x325422d82710601 0x42c077895d0c0e) (w 0x12c12d80b1068e 0x47c074809901ce 0x86c222813b063a 0x4c00b82db0d96)) (q (w 0x2c2085c2dd0032 0x39c098804b8096 0x1da404c857108b6 0x326436d813b01d2) (w 0x643658013023e 0x42c3ae876705b6 0x1b6a00cc2dd002e 0x4c058cc990d2e)))) (q (q (q (w 0x8ba009c2dd0032 0x99c33d82b70c52 0x156424e8a3900d2 0x1e2c76c848b0f1a) (w 0x339200cc21b0efe 0x58c4148245012a 0x6407285091a36 0x326425a80990146)) (q (w 0x454377814d122e 0x1d1400b811f1d9a 0x32f43ac878b05b6 0x1a600986c90a66) (w 0x176c14d81e104a9 0x2e6c2fc85fb0c5a 0x47c2998ecd0eb2 0xb2434e88ea812b))) (q (q (w 0x346c207812d0952 0x1a400c87090a12 0x1dfc48b8c99096a 0x28c65e811f1d9a) (w 0x5c3ac821b012a 0xb6c36485330e8a 0x78c14d40198026 0x6616e801880d3)) (q (w 0x3b6410c88131311 0x12b41c78345012a 0x245c3a2877f1d9a 0x352c08f8533197a) (w 0x5c16d80130032 0x1b4c02286168027 0x1edc08a82270df6 0x1d4473d87990eca))))) (q (q (q (q (w 0x5c16d87a30e76 0x6636485270026 0x10600b804117f5 0x3bbc37a804b0e19) (w 0x164c3d287a7022a 0x4ec07482270f26 0xb0408f80410da6 0x5c009801917f6)) (q (w 0x1a2c3d140198d9a 0x2c4022c6c90a4e 0x6600980170032 0x62025c0130dad) (w 0x106c1d5401985ba 0x1043698d4b012a 0x5c0258bfb0436 0x10600c80c70032))) (q (q (w 0x3842025c7bd02f9 0x6402086d70256 0x33c2009c0170026 0x1284077867b1d92) (w 0x2704788401792ee 0xb745f6401990ba 0x10603682db0966 0x1d2c3a484b90ea9)) (q (w 0xa6c06282948147 0x5a40b3879d0aea 0xb7c679855f03c2 0x1a642ed80a30436) (w 0x336c2fc85fb0c5a 0x1b4c4e08a6f0be6 0x28e036811f05b6 0x29bc3af85f30929)))) (q (q (q (w 0x102436989c10146 0x6436480270952 0xb6c02082dd165a 0xa1c269806d023e) (w 0x302020c0130b7a 0x28e537842f15fa 0x13d44f1833f16a1 0x157c2d8849c8163)) (q (w 0x18b434c86711202 0x1d406f85f90bee 0x12a43c080b11486 0x2ac10d806d0f1a) (w 0x2f9a03ac2db0e8a 0x36dc384807502a2 0x134c01386d30156 0x1b43c68917050e))) (q (q (w 0x1d1410d80130b7a 0x1b24299875905b6 0x19f462640758082 0xf245de830d1e16) (w 0x2c409c84490e12 0x1d1410d878d0f02 0x1074030875905b6 0x3fc390406180da)) (q (w 0x245c03a8061010a 0xb6c36480270a66 0xa1c269806d023e 0xb7402080130b7a) (w 0x1b621086ee80c3 0x254055809d0da6 0x14cc3ac87450436 0x1040308d4b05b6)))))))) (q (q (q (q (q (q (q (w 0xb6c2a540418026 0x4c2de804105ba 0x1b24016891680c3 0x1042de806105ba) (w 0x2d414840138026 0x18622f86808083 0x1e6438987b9078a 0x2566d98a5880eb)) (q (w 0x2c6253893f0779 0x316009801b0dad 0x177431680690251 0x129a034c6270c46) (w 0x1041da8a55124a 0x222020c1331d82 0x2143c5848b0056 0x4cc0208ec117ce))) (q (q (w 0xb32015c2db0d96 0x129c22a86d501de 0x1b4c0558133076a 0x10616d86cb016a) (w 0xb7c0f081e500ed 0x352c10d80ab00d2 0x3ac01580411d9a 0xb6c36580ab023e)) (q (w 0x16f400980b50da6 0x352015c6cd018a 0x191c1864041895a 0x1cea03bc4ad0502) (w 0xdcc479408585ba 0x7a425388230162 0x12b42168a2d07b2 0xb7445282810b52)))) (q (q (q (w 0x265a044c12b05b6 0x2fcc5de80a7088e 0x35b409584ad08e2 0xb6c04282dd0112) (w 0x4c05a8133023e 0x4aa009c0c50056 0x4c22282dd01c2 0x4e062802b05b6)) (q (w 0x1ce2015c92b0fdd 0xca2042c01305ba 0x3a44470830d15e2 0x14c46c187e68113) (w 0x29e25886c91952 0x14c453487df0ded 0x2ac04e86d31952 0xb7404284b10d92))) (q (q (w 0xa6a062c013088a 0x17e412a862d03c2 0x29c062812300d2 0xb7436484450436) (w 0x1f7c0e340698026 0x2743698ca90186 0x1b2400982db0156 0x14c411f87e6814f)) (q (w 0x31606f80131952 0x113c1e084550381 0x30041ac891300a2 0x32a429887e7018f) (w 0x1b2406f80c50da6 0x111416e80690026 0xf4c015887e818b 0x6ac091402b823e))))) (q (q (q (q (w 0x32a4298802b0f2a 0xb7436480a7018a 0x4c042844500d2 0xac56687ae8057) (w 0x1b2465480c30a62 0x214222801305ba 0x1ebc1678e6c8057 0x115422e845b0e1e)) (q (w 0x1b4c78887950eb6 0x32a429880c30056 0x1b2422280850026 0x1b5c16d86cb05ba) (w 0xae36686d70072 0xcf4032820f1909 0x2f8c4a78a01124a 0xe61da8003188a))) (q (q (w 0xe4034c0131c45 0xe608f802b010a 0x1d84053c5311a95 0x115469340c58026) (w 0x29c2538795153e 0x29e1d583b502a2 0x2b3460b8ab31e65 0x257206ac3b5094e)) (q (w 0x11540318bb7137a 0x14c43ca870f01aa 0x24d405382dd0d92 0x30c21580c50756) (w 0xe401583b50026 0x1a416d86cb010a 0xd1c1f786d48073 0x129c54f84550376)))) (q (q (q (w 0x61404283b50d9a 0x2ac099802b0026 0xe436580b50da6 0x362a015c06905b6) (w 0x4e015801305ba 0x9042848a2b129d 0x3b6424e402b9d1a 0x4e0098f6c8073)) (q (w 0x1b22031c41d01a1 0x31040044069925a 0x21d40438ea8810b 0x1bfc246879c810f) (w 0x3160d186c8814f 0x192068c1770d91 0x75c3e8406583ae 0x3860eb81ae81ab))) (q (q (w 0xbb2073c1d70429 0x7cc36440e983ae 0x3fe0fb86c881d7 0x1b22085c1f90d91) (w 0x75c39d405d80ba 0x45627e86c88223 0x9a08fc1d71165 0x75c479402783ae)) (q (w 0x4b60eb89968253 0x30c2098c1d716ad 0x75c603413983ae 0x5460f586c8829b) (w 0x36ea0a9c1d71b05 0x75c038415983ae 0x59e2eb86c880e3 0x1b220b4cbd50d91)))))) (q (q (q (q (q (w 0x75c542416d866e 0x5de5d586c882df 0x1b220bcce8b0d91 0x75c50c417b965e) (w 0x6160eb8aba8307 0xd220c3c1d71e2d 0x75c792418b83ae 0x64e0eb89fc831b)) (q (w 0x1b220aac1550d91 0x137c36441999372 0x67e0eb8926833b 0x1a2a0d0c95f0d91) (w 0x75c00f41a383ae 0x1f603e86c8803f 0xd20d4c1d70425 0x3c0c364403583ae))) (q (q (w 0x6be0eb88168357 0x1120d8c1d71149 0x75c2ca404583ae 0x1060eb8040836b) (w 0x1b4a0dcc84b0d91 0x33cc25641bb816a 0xc941b041bd8952 0x1b1a0e0c12d0262)) (q (w 0x1b3a000c0130002 0x379c00041c58026 0x72618284a0838f 0x71a0ebc5310f59) (w 0xdac37741e39a22 0x4463f41e78e12 0x4645d82df135a 0x3ca0f5c53d06a9)))) (q (q (q (w 0x52478f41ed8026 0x149c58b87988293 0x7d6135833283e7 0x31a0fbc013100d) (w 0x154a0fcc9ad01be 0x142c1d7834f02a2 0xc3c1a383a282a3 0x49c202843b00a2)) (q (w 0x19c42ff865901fa 0x9ac05940fd8cf6 0x1f0c0a88a6a8167 0xf1411d41fb83c6) (w 0x1cc43d7879d1a52 0x12e43b741ff8436 0x20e47c342018ee2 0x2ac10042038ff2))) (q (q (w 0x29bc37942078e3e 0x83610d82b90406 0x3c440ff82070d8e 0x4c0a881fb0da6) (w 0x12c402a838509d2 0x54636681e30f86 0x14c400f8f370ee5 0x15400986cd02a2)) (q (w 0x151a0a8c7c30962 0x7ee36986eb0142 0x198413580a10d59 0x542053c0a70dfe) (w 0x76c4a341519bce 0x76e22d80d7052a 0x1ebc3ca821b0562 0x7c3b087730f3e))))) (q (q (q (q (w 0x12c402a81510a62 0x308200fc7c30026 0x2246118ef70612 0x2266f380c31e1a) (w 0x3e4028051001d 0x17cc00781f50dcd 0x29ac6f381c514de 0x78c3e1824b0186)) (q (w 0x3b5c53786f4801f 0x1b5400787270b26 0x379c04486e30d9a 0x30c5358acd0026) (w 0x3e0f187c3003e 0x2f8c04f812f11a5 0x2b3478683591402 0x29bc0fa86f68113))) (q (q (w 0x1dcc3cf80890f2a 0x15ec07485310ec2 0x7c0618acd001e 0x78c3e1824b0026) (w 0x7e6f38806801f 0x7c7d0801b001d 0x1dca007c013001e 0x3ccc044c5311e72)) (q (w 0x30c49c409f8d9a 0x78c3e1800f025f 0xaa42c68bc8801f 0xa5471e88bd02a3) (w 0x239c506819b1c0e 0x2b320fac6470a12 0x29bc37741ff8c8e 0x1b4c15c80ab08da)))) (q (q (q (w 0x221c0ff8a6b1aa2 0x4c6cc8d4f1c3a 0x12c4323800f03c6 0x7fe00988070f86) (w 0x3e1a107c0131c39 0x221c7098d5101ae 0x366410d820f1a9e 0x1f0c25881ff081e)) (q (w 0x14bc55841ff801e 0x3c00981ff050a 0x83e1548bc883ff 0x38f445e815105ed) (w 0x18ac703863703fa 0x142447381f5141a 0x28474241518c8e 0x379c0ff41f584d6))) (q (q (w 0xbd442889ce83ff 0x2bfc25d84028427 0xbd431b86210cb2 0x37c54b42158156) (w 0x66c70a82fb0aa6 0xc1c626850b06a6 0x1b4c0558a6f042f 0xac46f388870842)) (q (w 0x7fc3e183fb1aa2 0x36640098e1d03c6 0x3134535421f801e 0xf678d803d1c2a) (w 0x1bbc61b820b0f99 0xf436985f31f12 0xfec6a882b1043e 0x4c70e8d4f0496))))))) (q (q (q (q (q (q (w 0x7fc6f388871b32 0xf600781e30f86 0xaa42fb874718f5 0x1b4c4df8bb50ff6) (w 0x48a105c1750a12 0x18e42fc8a75049a 0xac406b8855052e 0x384c077820b1aa2)) (q (w 0x38746cc8887007a 0x379c00780131a9e 0x201c0f187c303fe 0x3c65480131bce) (w 0x35e0a8840e807b 0x14e029852f03cd 0x221c091c0ab1b6d 0x52e77c80530296))) (q (q (w 0x384c1e2806100a5 0x106436981f50296 0x366410d80d71aa2 0x3c3e181e3038a) (w 0x3c65484b1007a 0x13657b804c81af 0x3be20a5c2150db1 0x85c0a5826b14de)) (q (w 0x2ac0268d510562 0x14a0a5cde70d8e 0x8642fc87cd0696 0x384c10187f901de) (w 0xac420c86d30296 0x379c70e86c71aa2 0x35c026800f0026 0x1b340f187c3007a)))) (q (q (q (w 0x502026c00f1952 0x134099847f1c0a 0x78c3e1800f007a 0x2dc363400f8026) (w 0xf66f38013001e 0x5f2026c0951af5 0x20b40e440538036 0x1cc428480958a32)) (q (w 0x92c39788f10622 0x3c05b871f0e3a 0x19dc0e440d78026 0x7c4241879c8297) (w 0x284c391881a82a3 0x16bc1258e4502c6 0x332401e41e381ca 0x177c0ec881083cf))) (q (q (w 0x766158863f0c52 0x38a20f8c4a902a5 0x1b0411741ff81ca 0xadc33d86710c52) (w 0x15c433686550566 0x4ec42e877b0ede 0x82e10d84b509d2 0x115433b82cb03fd)) (q (w 0x1dbc67980330d3a 0x13a403884a90056 0x3c0098757096a 0x3dc7ac8aa883ff) (w 0x16243b7870706b2 0x1b4c0ff877b07e6 0x1dc4299888f0416 0x1d5c0f3803d09d2))))) (q (q (q (q (w 0x3c05b871f0ef2 0x37c40f141ff8026 0x125c1258e611d1e 0x3bc446241e3876a) (w 0xaec3b7849b0417 0x1b4c0f1877b0ae2 0x86c0ff888f044e 0x2dc3ab87790e3e)) (q (w 0x79c01e8013001e 0xac22b875c83c7 0x1d6400980710276 0xe94500875c83ff) (w 0x1aac3f1845508b6 0x1d640ff87690ae2 0x4c3b38e790ebe 0x15bc107829483ff))) (q (q (w 0x1b04407855f03c2 0x146431b86210c56 0x6bc086420f8436 0x1a7c34e863f0cd2) (w 0x1b4c3cd83c519e6 0x83c3c5813b0056 0x7fc0f180710952 0x4c01e81e70a66)) (q (w 0x1c9a086c24b001e 0x4c00780b701ae 0xa540f0880e81af 0x18dc15886210c56) (w 0x92c00982110f1a 0xc4437141e18a66 0x76c3cd421184da 0xac4299878b10ba)))) (q (q (q (w 0x85607b8aa883b7 0x38202fc05f02b1 0x12f46268f3f1912 0xfc0818db911a6) (w 0x54c7ac821500be 0x17e21c800306b2 0x17c3cd84990065 0x1e2c3dd81db0da6)) (q (w 0x43406b82110f4a 0x13a412581ff0436 0x78c0f3800f096a 0x61a019c03d0a66) (w 0x142c215405f876a 0x15c421487d90dd6 0x1d741e2805f0ed2 0x89c1da82bb0da6))) (q (q (w 0x14cc009800f0eb2 0x9b40f38033007a 0x12a410740d783c6 0x350c08b410380e2) (w 0x9b4009815107c2 0x45e22a88b4821b 0xaec36980150219 0x40c0f08227076a)) (q (w 0xf400780d70436 0x5601981e303ce 0x18437e836b0e29 0x1e6c3dd83c503ea) (w 0x89c15d805f0da6 0x543b3878b0436 0x3c0f185330066 0x560f3803d0026)))))) (q (q (q (q (q (w 0x1dc2019c01b0ebd 0xaa40da40d78036 0x1e4c1c681dd05e6 0x21a429987810056) (w 0x1e4c0de869f0c7e 0x35c00d87810056 0xf403884a90a66 0x79c00a80330376)) (q (w 0x40e125800f0026 0x2dc42af81f10f25 0x1e9c2b881d90d3e 0x6ec136801b0f02) (w 0x40c06b85330436 0x4c00a803d0066 0xcc00d87a48067 0x19bc3534033802a))) (q (q (w 0x1da422a85710b46 0xaec02f84a70eba 0x39e42998759076a 0x4c007824b0ece) (w 0x540dd8133007a 0x82a02fc1e70066 0xaec2b8876f1dde 0x1ac206bc88f0ef6)) (q (w 0x9b43718e0b03b2 0x1b8401481bb01ae 0x79c00a803300be 0x5601e8013001e) (w 0x8403c80bb0315 0x1c46644029895a 0x3c00a803d095a 0x57c11682a08067)))) (q (q (q (w 0x28b426a83d9004e 0x379c256828100ee 0xf600980b70d8e 0x1b1c6f3802900b1) (w 0x3c00a8013016e 0xd4c59b40598496 0x7a451d812d00bf 0xa0401e8a2d07b2)) (q (w 0xa402c812b0362 0x2dc36380331bce 0x92c00784ad0026 0x15a42d14015802a) (w 0x19d431487d5049e 0x215c12940298cf6 0x2cc0c48e948067 0x464377821b1d02))) (q (q (w 0x29bc01ecf111f12 0x261407481c50156 0x4c00a80a50da6 0x3c4443640598496) (w 0x29aa02cc98500b2 0x2cc7ae4071930e 0x46421080ef0436 0x540388077815e)) (q (w 0x2bc2f68118816f 0x2ee00a8a6f130e 0x1b4c00980ed0dd5 0x18dc01d857c81af) (w 0x188c31082ad0d32 0x35c10d8c250426 0x1efc0b182310176 0x92c05b86d30156))))) (q (q (q (q (w 0x16bc2ce84b509d2 0x5dc007801502d2 0x1b4c2f987228077 0x21b44c3807114de) (w 0x16401d871d0e4a 0x4c00a80e9038a 0x3e24377403b8496 0x540558a6f1e22)) (q (w 0x16453786e680b3 0x5405289850da6 0x3c042f680d680e3 0x4c05b86d30176) (w 0x261c43540a58496 0x29439686e714de 0x5401d826b00e2 0x29ac00a403b838a))) (q (q (w 0x58c19182fc80e3 0x88c1448a730012 0x11dc1a9807d11fa 0x3c07480710a1e) (w 0x1c61258013002a 0xf203eca6f0029 0x3e2c03e86d30156 0x4c07481c500e2)) (q (w 0x9ac02c403d8496 0x3e2c36981c5007a 0x2fa01ec6c700e2 0x30b475a86dd0f9a) (w 0x170c50f83750552 0x29ac183850f11fa 0x3c00a858d0842 0x86c2b788aa80b3)))) (q (q (q (w 0xde408c890d03aa 0x13fc535868d06ea 0x12a400a8511018a 0x2962108f5c80fb) (w 0x3c17e831d00ed 0x9ac0524077802a 0x314535807d0d1a 0x5402c807702c6)) (q (w 0x245427a8ae480b3 0x30b476680510b86 0x84c4c58ba10552 0x12245e74077802a) (w 0x35c1e28a6f0d42 0x1f62c686d30eba 0x2ac3df852500ed 0x1c2c50f8bce80ef))) (q (q (w 0x98c2d684d90bda 0x1f410d85f500ee 0x16436980ab0b1a 0x3a40e2803b007a) (w 0x92c0098015001e 0xf147238a8080fb 0x1da027c75d009e 0x1a7c027821b11d2)) (q (w 0x2ac25481670cd6 0x144427f83470da6 0xf401d8059018a 0x92c00980e9038a) (w 0x199c42d8ae880ef 0x1c22027c75d009e 0x2de34683751502 0x29bc78083c50fed))))))))) (q (q (q (q (q (q (q (q (w 0x13c10d85f5016e 0xd1c03b86dd0a4a 0x2ac28880c509fe 0xec01e80590da6) (w 0x4c00a80e9038a 0x1f1c1ee404f8496 0x29bc74d834f00a2 0x1d7408c80d7078a)) (q (w 0x92c36980ab002a 0xaac34c857c80ef 0x30941098623055a 0x12d427480770436) (w 0x1b4c05585af0b3a 0xbf4187817f00b2 0x196a05bc00f002a 0x15bc03b83fd0436))) (q (q (w 0xc3c05b82630b5a 0x13c0b184db05fa 0x3a402c86d300fa 0x92c0098015001e) (w 0xf401d84a9038a 0xdd475a886c809f 0x166535850f11fa 0x1de17e831d10d9)) (q (w 0x314535868d10d9 0x16602c807702c6 0xb44537850f0b85 0x32e417e40778b1a) (w 0x2444d584fe80fb 0x58c28880c505a6 0x27dc373807700fa 0x177c32f86691c5e)))) (q (q (q (w 0x6f41e2869f0d3a 0x1c9410d80590da6 0xec01e804f0e3a 0x5400780e9038a) (w 0x132201dc24b0026 0x136418c8e910216 0xd640dc803f10ca 0x3c07485250f02)) (q (w 0x1e8c009824b002a 0x2ec369403d8076 0x2cc37a80150842 0x86c00987710b26) (w 0x108400a404f8ebe 0x1dc42c980b30dea 0x1663af821b0026 0x1b4c1e28525036d))) (q (q (w 0x1e4c02784a900b2 0x1c9c3d1821b007a 0x3a4274803b0ebe 0x2a8a01dc24b0026) (w 0x6ac40e81630b1a 0xec26980e50a12 0x54125801301d2 0x149c3bb403b801e)) (q (w 0x26da027c013007b 0x10c01d407789b6 0x130c0c7893a80fb 0x223a048c4db098a) (w 0xaa436b84a110e2 0xe945518c831cca 0x14245d8881d03fa 0xec6f3807d09a6))))) (q (q (q (q (w 0xee00780150026 0x3e2c537407d8036 0x4c00f40b3816a 0x50c09a8bce816f) (w 0x1dba05dc58d14de 0x3c0098757037a 0x9c26c8a0c817f 0x2ec0b181770a22)) (q (w 0x35e05a8d0d0122 0x13e447e80491c81 0x2ec2878b35130e 0x1dc4c380908093) (w 0x58c29381768123 0x92c06b80490122 0xec05a800f002a 0x12603e87a30026))) (q (q (w 0x5402180b31a29 0x1c9a048c0130076 0x149c2928de7036e 0x12a40488793078a) (w 0x1d7c3d1821b0092 0xec0dd84e900fa 0x201c641826e8093 0x134c284881d1546)) (q (w 0x54009803b0092 0x5a40b1403b801e 0x143c240814d11fa 0x11f401340499272) (w 0x1240ae81771d12 0x12664388fc804f 0x2fbc03880f705a9 0x4c49c8a4d1726)))) (q (q (q (w 0x5401d846f0092 0x29cc1a9893880e3 0x5401d846f00e2 0x58c57b804880e3) (w 0x5449c803a8093 0x5420c803a80fb 0xbf418783fc8123 0x1a7432f801301d2)) (q (w 0x17042b786d30a9e 0x1c403e84810a1e 0x3c01d80270952 0xb0a013c0150496) (w 0x136c53880270292 0x12040af8bef05aa 0x3c00a804900fa 0x9e048803b0026))) (q (q (w 0x4646f385ab1b89 0x10643698cbd015e 0x29cc154856f069e 0x12045f78a81121a) (w 0x1c401380e500fa 0xa52013c0150076 0x98c740403b8562 0x217c6568a088093)) (q (w 0x2ac0248a6f07da 0x4644368a6b0da6 0xc3c186858f100e 0x3ac0b184cb1482) (w 0x147c0a68de702d2 0x5400980471812 0x378a024c00f004e 0x54024801914d6)))))) (q (q (q (q (q (w 0x5b40044049801e 0x27cc59588df0252 0x191c1a98d0d00de 0x126013800f0092) (w 0x4c38e805b03f1 0x38427f40718ebe 0xbda03ec00306b2 0x3ec24f83e10a86)) (q (w 0x17dc06386370ce2 0x1d5c038871d00b6 0x32f202dc75f0026 0x29bc7ae407180fa) (w 0x464437886d0572 0x4c6f38f11019a 0x147c0388015004e 0xbfc4f1407d804e))) (q (q (w 0x24ac0068f788123 0x24427a8f8d15fa 0x1f4535801909a6 0x4c00780150092) (w 0xfc07f83be801b 0x341a984ff0372 0xae4052407d801e 0x464437809190da)) (q (w 0x540098de7019a 0x48c07840a5804e 0x33408c886d0436 0x30423c8de7028a) (w 0x4c03e80a50da6 0x22a203ec00d004e 0x464437821b0562 0xf0422780df019a)))) (q (q (q (w 0x228c549838115ea 0x3c009807d1b7e 0xd4c02484a9004e 0x1c60388049801a) (w 0x36fc4518af51979 0x9c007804900e2 0x101c0ca4049801a 0x38540b789cb0172)) (q (w 0x1246268f0b1dda 0x34183830b06a6 0x3600780150026 0x1da43ae801b1a49) (w 0x3c25a84e90ebe 0x81c3bd4049804e 0x1e74694844080e3 0x3494392407d8e62))) (q (q (w 0x39ec1028010814b 0x2943934011935a 0x29d453c82690022 0x18ac2ee85db0c6e) (w 0xac414a86310c5e 0x13a4009807100fa 0x86c013800f096a 0x8c46f386d30092)) (q (w 0x30240b4819b02c6 0xe140078027002a 0x1ad43ce4011801a 0x14f4084407d8e62) (w 0x17342b180f5078e 0x9a4330867b0d3e 0x1e3c10982f104ca 0x92c36987990e4a))))) (q (q (q (q (w 0x107a052c2b10436 0x116c0de872d0a7a 0x12d427480a50406 0xac4254821b0da6) (w 0x1c9c10187928167 0x13a4038807d0166 0x2ce254821b0da6 0x9c00980111bce)) (q (w 0x1b4c1a38049001e 0xa52008c00d070a 0x2274158843b106e 0x86c22080ef0e3e) (w 0x22747a640b9878a 0x12a40de81b70d3a 0xf1405c819b09f6 0x86c2748dfd00d6))) (q (q (w 0xd1c02480111bce 0xe1400680270026 0xea008c6d3001e 0x6dc34f871f0bbe) (w 0x2cc6fe83c5037a 0x1b3410d8de700fa 0x13e427f84a90336 0x4c53586d30022)) (q (w 0x34007801509d2 0x461c280270a3e 0x2b436e80ef03d5 0x334437886d01ba) (w 0x46400980af02fa 0x3401dcde7004e 0x4600880530022 0x108402883a5002d)))) (q (q (q (w 0x92c031884300b2 0x31b200bc015001e 0x1e743c980a50b9a 0x1b8a024c6d30f32) (w 0x58c11880490406 0x1b4c059807102d2 0x13a400986c7002e 0xe1400a800f096a)) (q (w 0x44366821b069e 0x7c6f38027001a 0x4c43740118026 0x5f409f886c80a7) (w 0x16601d8de700a6 0x1cb2008c00d0022 0x1ddc3dc8799162e 0x3324008406b8a4e))) (q (q (w 0x29653781fa8023 0x10244e0800d004e 0x2b600780150022 0x834393889d1519) (w 0x14d432284ab00fa 0x12d4274801300e2 0xe1429b800d004e 0x5420486d31382)) (q (w 0x2b410d800f0022 0x1c6009801f1bce 0x3c2c0fe842109cd 0x1d5c3b4875f14d6) (w 0xe1c369407d8026 0x1da43ae875900fa 0x34013824b0ebe 0x1c400780150022))))))) (q (q (q (q (q (q (w 0x1dac0d3818080fb 0x1c7c3b8877b0ede 0x9c37140b38026 0x1b4c3c7846c8173) (w 0x1dfc15c86f30842 0x2ee12587250f26 0x1b4a060c45b1519 0xae410186f50842)) (q (w 0x2e405d80c10e4e 0x4400680270166 0x86c0388015001e 0x4c00f8de700fa) (w 0x1c6053877a803f 0x1dc43b78e4500e5 0x1bcc69286f480e7 0x29bc038807303ea))) (q (q (w 0x270405686d30436 0x92c00983850812 0x3401384b509d2 0x1c600780150022) (w 0x1c400f80270439 0x1e0476c8a8c80e7 0x1cc44781210a66 0x54007801300e2)) (q (w 0x7c008800d004e 0x27045378e1a801b 0x6c6514071816a 0x4400f800d00e2) (w 0x16a006c0150026 0x17d438b4011804e 0x1cc406380ab01f6 0x2664158853c803f)))) (q (q (q (w 0xbc435f401f803e 0x1c9c15880ab0b72 0x4410d801f0f4e 0x1b4c36e8455038a) (w 0x29ac6f38009007e 0x13fc28981b90a0a 0x3c274800306b2 0x340628027002a)) (q (w 0xe5c00b86c68023 0x18c5358ac7121e 0x4400a800f063a 0x17b439840178d9a) (w 0x994024401f8f3a 0x1b4c10d82030426 0x12d400f86c70562 0x1b3427481c50da6))) (q (q (w 0x3c0138011002e 0x292008ccc91bce 0x10244e080270032 0x5e00780150022) (w 0x1dbc05f845b051d 0x7e00987710ef6 0xfe10d8a6f014d 0x30437980970b2d)) (q (w 0x33cc3c94049951a 0x18dc06f86c10092 0xac40fa8a7906aa 0x12a400b801f007e) (w 0x7f40e686d31dda 0xe9419f88db082e 0x32ac65084091382 0x4400c81cf0a1a))))) (q (q (q (q (w 0x9c00780150496 0x379c0484011801a 0x1b340668cbd10de 0x4c00a80270022) (w 0x127c29d85b8802f 0x198433d86bf01ea 0x99405582f10b9a 0xfe10d82b10426)) (q (w 0xfc3c38209037d 0x13a4109826504d2 0x21b201fc2b10436 0x6cc01f80499bce) (w 0x5f406680170da6 0x4425a86cd10de 0x4c0078027001a 0xea00bc011197a))) (q (q (w 0x5e00880171992 0xf842cb89471945 0x364369811d003e 0x311c145842101b6) (w 0xeec5df8c4d0b32 0x38240e681c31dda 0xe9419f841703fa 0x73c2868cab1942)) (q (w 0x92c0098011002e 0x584013800f002a 0x22008c00d02ba 0x6e46f38145009a) (w 0x4200bc3590006 0x6400b8f270036 0x4400a800f0026 0x12200dc053002f)))) (q (q (q (w 0x6c0be8cbd027e 0x322200dc0170022 0x73c655833f16a2 0x3c00a80170036) (w 0x2dc0084017801a 0x386c6768ce68037 0xcfc46d81cd1dda 0x33240e78cab1942)) (q (w 0x3c00a80130036 0x6e0088133001a 0x32f400d801700b1 0x36462340178036) (w 0x339c5df811d0b32 0xcfc0e68eed1c36 0x5c0e78cab1942 0x58400881330036))) (q (q (w 0x3c00a8013001a 0x2a9449c400d804e 0x17b438f40118832 0x106436980130ede) (w 0x5e00a800d0022 0x48c379814f0e15 0x184380401b8406 0x1c9437383c5029e)) (q (w 0x5c05c81f50036 0x3400884190da6 0x379c366821b002a 0x9c009806a802f) (w 0x5c00a800d0022 0x149c03a401b8d9a 0x1b3410d801b0292 0x10643698027002e)))))) (q (q (q (q (q (w 0x4600a800d0022 0x34008804303d9 0x3400a800f165a 0x340078b2d1722) (w 0x454186400d802a 0x7403c89af0cf2 0xc6c0cc81790012 0x462568a6d008e)) (q (w 0x3400a8501009e 0x1ee200bc24b001e 0x4400b81f30a4e 0x12b428080470d9a) (w 0x34363824b002a 0x17c7744017801e 0x5c0d0831b095a 0x92c007800d002a))) (q (q (w 0x3343be87ce8037 0x21bc00d804b015e 0x92c00a85010026 0x1b1c00b8119071e) (w 0x5c65e800f001a 0x14046648010802f 0x34125800f002a 0x32f46f380168037)) (q (w 0x63418640178036 0x53200dc007135e 0x584185801d8a3e 0x94627822d07b6) (w 0x11c53680110036 0x5a008c4ad0a02 0x2c200dcde703ee 0x3ba40a0835308e2)))) (q (q (q (w 0xc6c00d812b1bce 0x4409984ad0026 0x540068017016a 0x1ba00dc24b001e) (w 0x7200fc35f020a 0xc3426c81a902ba 0xa0400f812d06a6 0x3a6200ec4ad0a02)) (q (w 0xf6c116830b02c2 0x7e2568025189e 0x7c00280070381 0x740744007895a) (w 0x2d4008801b000e 0x542808013002e 0x1e006824b001e 0x12b400386df0045))) (q (q (w 0x1e0078015001a 0x9ac241400d9aae 0x3600686dc801f 0x460e380071505) (w 0x63c5378a6b07ed 0x60c09c81930a2a 0x5d200ac4d3098a 0x311a00bc4090c32)) (q (w 0x5942c68b7304c6 0x12cc0b484c502c6 0x1b6a00dc4d301ca 0x4400381470a52) (w 0x2840198432803b 0x38dc379401f8dd6 0x7c00d8e830c4e 0x2f2c28a8a6b0da6))))) (q (q (q (q (w 0x98c1418e4d15fa 0x16341238c470676 0x5ec0b2830f02c6 0x12cc26280150986) (w 0x134c07280070496 0x281a00dc00d0022 0x24ac05583ed0b42 0x1b4c38e83a511b6)) (q (w 0x14b42048de7005e 0x4c3b1875f1bde 0x7400d857f000e 0x69a00fc00d0022) (w 0xecc05587e10106 0x102401786d3074a 0x92c00987711be6 0x6c6f386c7000e))) (q (q (w 0x8e008800d003a 0x72c1f68afd1531 0x2bfc10c8165104e 0x134c6148263139e) (w 0x1ea012c0170da6 0x177432f86770ff2 0x2ac08980250c4e 0x16bc6f386c70046)) (q (w 0x5c36986d704c6 0x134c00d8c29003e 0x2a0c008800d003a 0x3c37c4017800e) (w 0x10642168d5d0da6 0x35646b585290c9a 0x1c0098d89028e 0x3e00b8011001a)))) (q (q (q (w 0x2bdc43a8b21010d 0x1c12584af001e 0x24e2007c0170022 0x3400b800f1606) (w 0x6c00e400f8022 0xc1c57e8a64802f 0x2a0c6f38d148037 0x15fc00d8a6f1272)) (q (w 0x3c00e84d3002e 0x3400380130022 0x5e0038036801f 0x2b5a00dc3950895) (w 0xf3c00d401d81a2 0x2f4564851d0037 0x10e400180f90012 0x134c26184090da6))) (q (q (w 0x1c2598a6d1dda 0x5c0068011001e 0x1d7c38e80ab092a 0x4420486d3001e) (w 0xb7a00fc00d002e 0x2e040b280ab1c5a 0x134c25984c3061e 0x6e00d88da8047)) (q (w 0x25b456181ef073d 0x3ec00d402589a6 0x30439280030012 0x7c01187270e62) (w 0x71400e84090da6 0x29b477684d30986 0x442598b81004a 0x1c006800f002e)))))))) (q (q (q (q (w 0x119c4d2401d8496 0x343b4875f0e0a 0x3c1f08011002e 0x2ac2fa401f8026) (w 0x8e3d387310e2e 0x9e0918a6f0dc9 0x1c9c38084671519 0x86c01181f5004e)) (q (w 0x941d7801d003e 0x1c00784b31702 0x3400884090da6 0x760e2824b002e) (w 0x14740b1803117f1 0x8e26981cf1f02 0xb5c145815d1b55 0x3c006824b0486))) (q (q (w 0x4c0ab8011002e 0xb2c69c8726804f 0x17dc315867714a2 0x7c17a86370c7a) (w 0x2c1c131802707c2 0x109c1fc83ed188e 0xebc46d858107ea 0x1b4c0e2801d0046)) (q (w 0x1c00780130812 0x7600b800d0022 0xae46f18421195d 0x3400b80110966) (w 0x37cc444800f0926 0x7e0038def0026 0x2ac1d287c508a1 0x1fc6ec86d30046)))) (q (q (q (w 0x2a3470c8455003e 0x37cc4ca8def0182 0x4c00e84931112 0x3c00680070496) (w 0x2dc6f38011002e 0x3e1200ec0071506 0x37c131863f10be 0x100c0498c470cc2)) (q (w 0x2c1c0048583048e 0x554034805d02c6 0x1b4c6fd80131f02 0x4cc0fe83830812) (w 0x129c7b8842d134e 0x24f41878c8513de 0x2e0425984d31586 0x3c00e83b5004a))) (w 0x4400b800d0496 0x1f800e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522142),(1,14698537099),(3,15772106807),(5,129660873231877634747785241),(6,16107651127),(7,16980066359),(8,16644522039),(9,1581242),(10,76473745654668521614262319),(11,15436562487),(12,9187564045425673199823),(13,596753597936247367525700157587),(14,15033909303),(15,113811936174126),(16,1058472920454586482),(18,5111783787106199814665387959042215),(20,106696042054310572218310694),(21,1139543212648259791),(22,1121528814138876018),(26,40712211953318274462212936599759372335),(28,106394770266998491962785824),(30,131954280759343),(32,72846451641938078321229871),(34,1080983764987543599),(35,9298240006267967594703),(42,1139543212648317135),(49,1121523315238363278),(50,711647365468045359),(51,76473745654668521144508530),(54,1121514518540304408),(59,9187519004480456212649),(60,1058472920454709362),(64,1040449725315358862),(66,8670956117324985417866),(68,569518311612705285512647532576),(69,995415378846400626),(70,76473708761182573486997692),(71,76473708761182573151199346),(73,66497856869814173953056908),(74,42041724011791171932305869524779327520),(77,53174251895117464725847500555589107744),(79,623991301078104709257708822560),(81,616566986015765828475464917107),(84,58490798723073459247538936783495675918),(97,1085496716705767610),(100,1139539913039519931),(101,581898014790141573660416401430),(103,9298086840439994327101),(106,770202407296614447),(114,139104395567159),(115,864788446778294319),(121,1013423728498032673),(126,7160203125073955357503323803738134),(128,8670956116774760177821),(131,986399381619105906),(135,37783211994006760236449824),(136,16108044335),(139,66797763742179984220291104),(141,1139543212648161466),(143,864792845160382511),(149,1058472921126355058),(151,9187564045425270448314),(152,8523413684433464639535),(155,126457998794886),(157,76473450479741743759220851),(158,7084234319280879165463),(160,105563720744993),(165,1062225400194896248947721306144),(167,123708950945945),(169,8670987648569691291695),(173,9335169526511544615120),(185,42041866001037801908814889798954762354),(194,69823804979453883109933103),(203,1040449725315268631),(206,8634004066987234656302),(207,71032915266509249379713071),(209,1080987620257710127),(212,71032952232041246001872943),(215,3568463638731180204319252985784975656311185440),(228,871582634144947686613256175648),(231,1121528813870252205),(232,12987642858157554401312),(233,8634071641874446803142),(235,136354877866031),(246,1013423728095379489),(251,123157785853985),(256,304929226118578165891489679120082112077846),(274,102816485367922),(276,100617327632498),(277,1017931725836279922),(281,8670938105125566800014),(283,1884366),(284,9187577556224219463794),(291,136904768463029),(316,9187564043223428407410),(318,75263897376242569917702327),(349,8671010169867168505971),(350,614090802672497231485666066463),(375,5030631855493097532009655514169375),(418,76473450479741743960539250),(427,160949132097927575430135726094),(437,132506251927705),(449,9298244509318241714317),(469,83566574952471),(476,3210102781589172961294),(486,120410819158130),(489,120410953375858),(492,120410684416114),(505,2535600816706494325583344669671456),(516,1121528813870309583),(517,96716463893623736394522639),(533,15101165721),(570,1121520566727778418),(581,9298276019114752237646),(585,138554170261628),(586,5111707018196643172748769666269206),(588,9298276029017134923869),(598,129208120270962),(600,15436898419),(601,15705333875),(607,9150643533480057020530),(625,113260301246479),(626,1139543212646965297),(635,5111746634093797832068130436022303),(640,9335174026812368273522),(652,792358098593123057195991621664),(676,1966314),(684,41875712444610676883501047702073311264),(693,134154512908402),(694,124258908258418),(700,36272091640008665385730100),(701,76171514199737919440044079),(703,139104933027954),(704,136905641074802),(724,1139539913844940914),(744,23112760260770772661238221772779503024629979996192),(749,3449143),(754,8539508527291192037313336679260182),(757,3449113),(761,963870386419859479),(763,3383583),(766,128105185640615),(774,26296202859673312393682958),(784,3383607),(803,1085496717980950733),(812,3383639),(827,3514721),(838,1139539912234213546),(843,1085496718316396658),(857,225331384312115152915699851293),(860,3416445),(888,7896044219949998620695),(917,96723215973969593341706272),(921,131953946181686),(926,124259109585010),(980,1085473073916026911),(984,128657893621807),(993,1966310),(1006,1058473471284658290),(1007,14430077081),(1027,123158188507169),(1029,842271545871089778),(1043,1139547609016713330),(1047,105563720712225),(1062,123709286916303),(1064,2629943),(1065,1445686270402805782),(1069,3449175),(1076,9150593972441799458873),(1083,1062978720179241074),(1090,2398324453952106733582),(1095,113262583087151),(1096,19647110820264355939139598),(1098,9150670557827942449320),(1104,8671010155020405497970),(1110,9298244509318241452204),(1117,10551929453568162258958),(1119,132506252378321),(1130,1116976274834137143),(1133,132505379938511),(1147,986406529451647123),(1163,15705161775),(1164,981902925864427635),(1173,1810641),(1180,16711950540),(1181,9335174025161289031864),(1182,1085491219147604166),(1189,1017933926604423282),(1204,8892389116448727548018),(1206,1121528813870252208),(1217,9335038907277064642675),(1220,27808651527870649867649046),(1224,1085494518957400233),(1233,968389382498762887),(1240,1121523315976364201),(1242,71032952232058840738758770),(1245,8486511180284925698087),(1247,1139547610761887858),(1248,9187564045424532250829),(1251,1121511768218574962),(1254,9298276030116244635762),(1260,8670983144970466771151),(1262,1139528917520367730),(1265,1121528814205984976),(1271,76171514199766513923891408),(1289,1139543212648267957),(1306,1139534962686836850),(1312,127008761258150),(1316,139104396075209),(1323,139100906021032),(1331,1058466323184050376),(1332,1085496717980852429),(1333,16711868620),(1334,1121523315976560841),(1335,16711778457),(1340,11806479192865622065184),(1341,1139547610493149365),(1342,1139539913106481325),(1345,1916975),(1350,5050916748228279694518374927654944),(1353,130306826453197),(1356,76473745654662473360932978),(1358,1044962122311327951),(1361,139104597410001),(1364,986399382491603098),(1379,1058460275534569670),(1380,76171514199766512648708300),(1382,139104396075212),(1393,15168348274),(1394,1067469673812541582),(1395,1121530463137489065),(1396,1540294300586926102),(1399,27808651550416138681237526),(1401,1139543211507310793),(1406,132506722214088),(1407,11437373169657520111647),(1430,1121528814138876129),(1434,129207784546474),(1436,1121520564580032626),(1438,10551947455322220896270),(1439,1040448076048335047),(1448,1008921229322182856),(1449,19647073926779507122053142),(1459,1040455773166624934),(1472,1121528813870399654),(1480,1966286),(1484,1585335794820972573),(1489,1058472919313989746),(1490,1058473471284396146),(1492,1139539913509134509),(1498,1139547610761625714),(1505,9298244509318174744777),(1506,1121528814205984944),(1512,1121528813870391469),(1520,1121524415823773900),(1521,1058466322915647630),(1524,8892344068353730928655),(1548,8670960626971792859293),(1556,1139547610493157490),(1557,15705358383),(1559,963857191877664907),(1561,1139534963089514610),(1571,1121530463808970936),(1573,1085496716705767594),(1575,8338910223695174844530),(1584,1099007517198532722),(1588,126456722620463),(1593,1139547609687761010),(1601,9335174032310597722319),(1602,1085495068646301872),(1616,1121528813870096557),(1623,128656686120984),(1624,10551893420373096783894),(1626,8707921672962383143112),(1636,1966127),(1638,1687599),(1639,129206643695786),(1642,215421213946507966182341214239),(1643,299610809168213914324107051039),(1653,9150512902143969075257),(1655,9187564045425673101465),(1661,1040430481513177223),(1662,9335110971468507898056),(1666,9335169526511544524915),(1667,117651435413527),(1672,1884207),(1687,1058470170803527819),(1693,1040455771018895529),(1700,1499182),(1721,9150593986731289845789),(1769,1531950),(1777,9187564043226314358990),(1783,128656686399546),(1784,1116998272919207993),(1785,128656686448704),(1789,9187564043226247192749),(1798,55312968343251016309014559),(1837,2398324453952576544793),(1838,9150512907648506642489),(1843,9335137993614417010803),(1863,1139543212648169641),(1868,623994324019996184319509495980),(1869,26297162157928485549760526),(1876,1139547610090717298),(1877,1085496717980688557),(1895,9150449851754554531870),(1900,9298140911124588765262),(1908,9187537018878160076914),(1910,1121528813870358728),(1920,8043645190834743615543),(1926,1085496717511106767),(1928,129207314800844),(1940,136903090692231),(1949,16108011567),(1960,1139543211641364653),(1964,1085494517682487497),(1976,1085491219147604110),(1982,284753715308100461477128036381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xac4135856f021d 0x1dd43b186f9188e 0x7c296811f0af6 0x4cc2168b810966) (w 0x27bc25380250a0a 0x37ec1da8c8513c6 0x1c007824b0026 0x3400b801109a6)) (q (w 0x10646f1401f803a 0xcbc2bc40238966 0x16d4069840307ce 0x196435c85eb0802) (w 0x29e431b86390c76 0x9ac05081330562 0x8c428286d3195e 0x129c1b38419085a))) (q (q (w 0x7f40ce89e313de 0x108c45688bf061a 0x37cc6f7802317a2 0x2f0c00f89170926) (w 0x442ce84d3003a 0x1c006800f002e 0x3524003c6cb0026 0x1c1748000801b)) (q (w 0x3e17480068003 0x29ac03180d50d19 0x5e664800c8023 0x2411483d9104d) (w 0x74a00ecf290006 0x30a463984bd1256 0x209c4e3825702c6 0x15fc573801d1d52)))) (q (q (q (w 0x5c02a86e2803f 0x54c36680890962 0x30ac258800d0026 0x96449d4023801a) (w 0x260c2598b810986 0x9620484d30056 0x1722013c9c11599 0x145c0e78ca11906)) (q (w 0x9c25989b102c6 0x29ec0128af315fa 0x24a012c40909a6 0x73c1c18163048e) (w 0x119c38880fb0036 0x1ec43ba87b5151a 0x2477686cd0a5a 0x12cc4d88a6d0986))) (q (q (w 0x134c79480190006 0x5c0068023004a 0x6e0098001000e 0x1b4c3af86f10929) (w 0x1dec09e8200805f 0x1b8c70686d48063 0x1b4c677802f0062 0x5c01180250812)) (q (w 0x6c0098001000e 0x14b427b8796805f 0x6c01780318d9a 0x40098023004a) (w 0x6e00b800d000e 0x74a012c11b002d 0x2b8c09b8a9911b6 0x2bcc01284af1d52))))) (q (q (q (q (w 0x40038f29003a 0x3c4404f401d802e 0x5c00680130186 0x34615801b003a) (w 0x236c54989e2803b 0xf642b585811592 0xc00480670452 0xfb413e40259e52)) (q (w 0x134c00f8c2915e6 0x4c01880250812 0x6c34b8007004a 0x5c000801d001a) (w 0x34ec073401b8d8e 0x37ec596896d0966 0x3400380130046 0x5c00d83b50002))) (q (q (w 0x5c0978000803b 0x7e00d800d1856 0x2b9c0328c2f0069 0x58c4c8827b02e2) (w 0x10b449c837715ca 0x37ec4f1842304f2 0x4c00e801f0812 0x400680071e52)) (q (w 0x600b801b076a 0x3c00081ed03ee 0x1dea000c00d199a 0x2003c7711732) (w 0x694000400d844a 0x4e0d68000801f 0x200bc80b0001 0xb84000401b858a)))) (q (q (q (w 0x7e6e98000803b 0x2011c2e50001 0xa9c0004025854a 0xc616c8000805f) (w 0x2019c29d0001 0x3240004035853e 0xee0838000806f 0x201fca7d0001)) (q (w 0x30cc00040439672 0x12e52b80008093 0x2026cd2f0001 0x2ea4000404f8202) (w 0x156755800080a7 0x202cc22b0001 0x1ccc000405b9ea2 0x17e60c800080bb))) (q (q (w 0x1832000c8f70001 0xc4367406184da 0x19e688801e80cb 0x1a613686a70b45) (w 0x1ae1d28be903a1 0x9ac44281dd04a5 0x15c4034406f813a 0x1c6541801e80d3)) (q (w 0x2cf4384801b0ba1 0x26c3bf86370bee 0x341429980310f16 0xc400f888f003e) (w 0x224427282f48037 0x1b1c00d806680e7 0x6e00f84e300e2 0xcfc1868035199d)))))) (q (q (q (q (q (w 0x2a8c073858b1cce 0x6c00a8bc513c6 0xc400f80e50a12 0x565c8806700e2) (w 0x29ac00880371231 0x7a008c01f00c6 0x44013801b9992 0x4600a806700e2)) (q (w 0x7c09d82bd00c9 0x54363806700e2 0xaf400f40278022 0x1943638011002a) (w 0xd1c49e8d72806f 0x38c359830f1312 0x6bc1e287151d36 0x17dc31b85190f36))) (q (q (w 0x1d605580311176 0x77c12988510e55 0x146203dc8d503ca 0x794370826d10a6) (w 0x19401b802b00ea 0x4401386d30156 0x1c400f86c7002a 0x1b2008c6cb00ce)) (q (w 0x14cc2fd85db00de 0x49c04e806c802b 0x5600f8533002a 0x1dfa013c4d30145) (w 0x1bc377802715d2 0x17ec2ed885b0a66 0x5436980ab1176 0x5600f8031111e)))) (q (q (q (w 0x49c013c5f700d1 0x113c06781168057 0x1f7c18383531552 0x15643c040378f1a) (w 0x1dfc59e870906d6 0x37c3c5848b006e 0x1bbc0138d07024a 0x33ac3c5802b013a)) (q (w 0x5403285330f1a 0x2e440088067003e 0x245c00f84e30d8e 0x1ec3674015803e) (w 0x5400f80630102 0x2b1a013c05100ce 0xeac1ab402b875e 0xac3ef86cf11aa))) (q (q (w 0x6c00f831d0812 0x3c02015c067002a 0x2ba43b7835714de 0x2ac00f89c10032) (w 0x6645d85fb10b6 0x1c1a01bcf0d17c5 0x2a44344007800e 0x3d64027800706ae)) (q (w 0x2ac00f83590576 0x6445d85f70ce2 0x17ec00c85e50da6 0xac36980ab1176) (w 0x19c00880150036 0x19c0cb8026800f 0x1b0a00cc051002a 0x27043678e5b14de))))) (q (q (q (q (w 0x14401b8014804f 0x1e9c66b87ba8057 0xfcc3bc40378ef6 0x1e6a027c76f0ee2) (w 0x2bba031c79319ae 0xe7c1d08347061e 0x19602880fd00d6 0x19424c826d19a9)) (q (w 0xdc0278063078a 0x1b1201bc0ab070a 0x1ec0a786d51efa 0xdc7b883470d9e) (w 0x1b4c05580270056 0x1440f281df0032 0x6c274801f000e 0x1e0188011002a))) (q (q (w 0x2d9c54e81910309 0x7c0038a828023 0x1e00e86cb0d8e 0x2e4200ac35d0099) (w 0x6601880070f52 0x6e0188807000d 0x6c00380f30031 0x1e01186c70062)) (q (w 0x13fa000c3590001 0xd47478a4916a2 0x284c02d85c702c6 0x1c28481730116) (w 0x17dc31b80728033 0x4aa00dccb100ae 0x26d2013c0070b52 0x12fc184816309ae)))) (q (q (q (w 0xae2568055139a 0x6a477484d914cd 0x333400f403780ee 0xc1c26d89b4809b) (w 0x10c0078e9902c6 0x33ec098400f895a 0x14c67e83191482 0x7c2568a350e7a)) (q (w 0x2282021c007003a 0x14c00b81630642 0x12b40218049002a 0xd46254043800e) (w 0x1c2848a6b176a 0x23401989dc806b 0xd40ad83b311b6 0x1cba019c043000e))) (q (q (w 0x142438d8727012a 0x7c0218d10806b 0x442024c071009a 0x13400e801f033e) (w 0x12b4023404f800e 0x1340248549008f 0x149c3a84049800e 0xd5c31e840a80a7)) (q (w 0x1bec3cc826b0016 0x1b3c0298527008a 0x1242f9801f0d8e 0x2e003801d009e) (w 0x1c00f86971505 0x268a005c04d0016 0x2c79d404587a6 0x31a400f4049803e))))))) (q (q (q (q (q (w 0x1441ab404f8016 0x1bdc119809d04d6 0x14c43638c2b0e9a 0x7400f841311b6) (w 0x13c024800b009a 0x77c0f28b528093 0x1bdc135804d86ae 0x17cc363801f0a62)) (q (w 0x13c02486cb003a 0x2cfa024c01d0016 0x7c00b81310e7a 0x17f200bc007003a) (w 0x313c3ee8ba3001a 0x1600b80050642 0xd6400080450011 0x132000c0070006))) (q (q (w 0x14c43a686f7013a 0x2c3678df1003e 0x20bc363801d0092 0x1084005c0310046) (w 0x25a40238036801b 0x7c2808475001a 0x5e00384ad003a 0xbe4a5802f0e79)) (q (w 0x2e4201bc0431721 0x1c01b8045808e 0x191c020830c806f 0x1c256802f003e) (w 0xde00e8037005f 0x8da020c47900bd 0x2ac0654037806e 0x1b1c00086d30dae)))) (q (q (q (w 0x600e86cb006e 0x1b1c1dc83c10055 0x6a2015c6d3000e 0x3c03b8b3517c2) (w 0x8e42c0800d003e 0x3e0038501095a 0x15b41e08e9b00b9 0xe740128051061e)) (q (w 0xddc1be8b3515ca 0x3c5368cb5061a 0x8e42c0800d0da6 0x1c00086c7095a) (w 0x7a006c01f1e76 0x14cc3a2400f807a 0xde293801e804b 0x3c01b82ef1721))) (q (q (w 0x74363800d003e 0x12c4958e8e801b 0x14240038bb5137e 0x1c0218344801f) (w 0x40068c69006f 0x75c00f403d803e 0x1e02021c037001e 0x146400d863d0296)) (q (w 0x1b2c28480ab04da 0x7c00c86d30086 0x26ea00cc00f006e 0x188433b8aff0392) (w 0x9b428c86370c7a 0x1b4c37086cb0a12 0x7c01e80190066 0x340078001006e))))) (q (q (q (q (w 0x1c7c76780348033 0x3e006800f0032 0x3403380070059 0x1e3476c85b28033) (w 0x188c35c85330f02 0x135c5d2816504aa 0x15bc0b182190a0a 0x318425f856d10ee)) (q (w 0x4c4004840d0026 0x1e401080590132 0x1c2568055003e 0xac0f280288013) (w 0x1e0472e878b0072 0x2436980ab0a66 0x3c0068001003e 0x9400384ad0032))) (q (q (w 0x540024009803e 0x154004801114d2 0x4003801f095a 0x743638067001a) (w 0x1c00b812a8003 0x2252002c00100ce 0x7c284808f01ce 0x9c3e18027000e)) (q (w 0x14000846f007e 0x1c01780448013 0xf344ec40098012 0x3e20d800a801b) (w 0x1b640b580610dc1 0x46365801f09c6 0xec006884d0109 0x1b4c00883590006)))) (q (q (w 0x1c00486cf001e 0x19a001c0050002 0x400180070256 0x201c000c01d0d8e) (w 0xc020842a8007 0x68c00081410016 0x504001836b003e 0x1c400580070002)) (w 0x310046 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h95 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1187,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3488⟩,⟨(R u65 Z447 65),Z1433,Z2369,Z3769⟩,⟨Z654,(R Z1658 u128 128),(R Z2751 u125 125),Z3940⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z2994,Z4105⟩⟩,⟨⟨(R u65 Z127 65),(R Z1260 u17 17),(R u108 Z2259 108),Z3572⟩,⟨Z522,(R u95 Z1476 95),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3848⟩,⟨Z735,Z1791,(R u63 (R u55 Z2808 55) 63),Z3969⟩,⟨(R Z1046 u17 17),(R (R Z2009 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3620⟩,⟨Z559,Z1533,Z2636,Z3881⟩,⟨Z789,(R u98 Z1837 98),(R u55 Z2866 55),Z4034⟩,⟨(R u18 Z1095 18),Z2064,(R (R Z3224 u125 125) u128 128),(R u18 Z1095 18)⟩⟩,⟨⟨Z345,(R Z1391 u123 123),Z2341,Z3724⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),Z2692,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),(R (R Z2935 u59 59) u61 61),Z4059⟩,⟨(R u55 Z1142 55),(R Z2116 u97 97),Z3341,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1205 u8 8),(R u108 Z2200 108),Z3495⟩,⟨Z455,Z1439,Z2375,Z3799⟩,⟨Z664,(R u98 Z1736 98),Z2781,Z3949⟩,⟨(R u18 Z982 18),(R u55 Z1964 55),Z3001,Z4111⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1277,(R u108 Z2266 108),Z3579⟩,⟨Z530,Z1500,Z2488,Z3859⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1796 u97 97),(R u63 (R u55 Z2817 55) 63),Z3975⟩,⟨Z1064,Z2017,(R u108 Z3111 108),Z4153⟩⟩,⟨⟨(R u65 Z239 65),Z1337,(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z563,Z1539,(R (R Z2645 u119 119) u123 123),(R (R Z3900 u8 8) u72 72)⟩,⟨Z807,Z1866,Z2901,Z4040⟩,⟨(R u82 Z1109 82),Z2091,(R Z3229 u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1399,Z2354,Z3739⟩,⟨Z631,(R u127 (R u95 Z1598 95) 127),Z2700,Z3923⟩,⟨Z934,(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125),Z4064⟩,⟨(R u95 Z1157 95),(R u34 Z2135 34),Z3432,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1223,(R u108 Z2250 108),Z3505⟩,⟨Z486,Z1452,Z2379,Z3820⟩,⟨Z695,Z1752,Z2788,Z3956⟩,⟨(R u82 Z1000 82),(R u55 Z1977 55),Z3010,Z4118⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R u108 Z2270 108),Z3595⟩,⟨Z542,Z1504,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864⟩,⟨(R Z772 u111 111),(R u34 Z1811 34),(R u63 (R u55 Z2824 55) 63),Z3980⟩,⟨(R Z1074 u81 81),Z2042,Z3196,Z4158⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3651⟩,⟨(R Z588 u44 44),Z1545,(R Z2670 u50 50),(R (R Z3906 u8 8) u72 72)⟩,⟨Z819,Z1882,(R Z2908 u119 119),Z4046⟩,⟨(R u82 Z1119 82),Z2100,Z3323,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1404,Z2359,Z3758⟩,⟨Z643,Z1617,(R u55 Z2713 55),Z3929⟩,⟨Z952,(R u34 Z1922 34),Z2966,Z4070⟩,⟨(R u95 Z1163 95),(R u98 Z2151 98),Z3445,(R u95 Z1163 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1235,(R u108 Z2255 108),Z3546⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3835⟩,⟨Z721,Z1778,Z2795,Z3963⟩,⟨(R u82 Z1012 82),Z1991,(R Z3016 u114 114),Z4129⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),Z2276,Z3615⟩,⟨Z547,Z1510,(R u55 Z2606 55),Z3874⟩,⟨Z781,(R u98 Z1826 98),(R u55 Z2860 55),Z4028⟩,⟨(R u18 Z1083 18),Z2054,(R (R Z3201 u61 61) u64 64),Z4164⟩⟩,⟨⟨(R Z323 u8 8),(R u95 Z1372 95),Z2331,Z3716⟩,⟨(R u108 Z607 108),(R u127 (R u95 Z1583 95) 127),Z2681,(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z894 18),Z1892,Z2912,Z4053⟩,⟨Z1130,Z2109,Z3328,Z1130⟩⟩,⟨⟨(R u65 Z440 65),Z1424,Z2364,Z3763⟩,⟨Z650,(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨Z963,(R u98 Z1938 98),(R Z2989 u50 50),Z4077⟩,⟨(R u95 Z1172 95),(R u108 (R u98 Z2158 98) 108),Z3462,(R u95 Z1172 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3489⟩,⟨(R u65 Z449 65),Z1436,Z2370,Z3773⟩,⟨Z657,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z2995,Z4108⟩⟩,⟨⟨(R u65 Z128 65),Z1265,(R u108 Z2261 108),Z3574⟩,⟨Z524,Z1478,(R u108 Z2472 108),Z3849⟩,⟨(R (R Z747 u31 31) u47 47),Z1792,(R u63 (R u55 Z2811 55) 63),Z3970⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4137⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2307,Z3632⟩,⟨Z560,Z1535,(R (R Z2641 u119 119) u123 123),(R (R Z3895 u8 8) u72 72)⟩,⟨Z790,(R u108 (R u98 Z1839 98) 108),(R u55 Z2869 55),Z4035⟩,⟨(R u82 Z1103 82),Z2067,(R (R Z3225 u125 125) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z346,Z1394,Z2342,Z3733⟩,⟨Z622,(R u127 (R u95 Z1594 95) 127),(R Z2696 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1901 u97 97),(R (R Z2938 u59 59) u61 61),Z4060⟩,⟨(R u55 Z1145 55),Z2117,Z3385,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1212,(R u108 Z2205 108),Z3496⟩,⟨Z471,Z1441,Z2376,Z3810⟩,⟨Z665,(R u98 Z1739 98),Z2782,Z3951⟩,⟨(R u18 Z983 18),(R u55 Z1968 55),Z3003,Z4112⟩⟩,⟨⟨(R u1 Z205 1),Z1280,(R u108 Z2267 108),Z3589⟩,⟨Z531,Z1501,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3860⟩,⟨(R u95 Z758 95),Z1799,(R u63 (R u55 Z2820 55) 63),Z3976⟩,⟨Z1065,Z2019,Z3112,Z4154⟩⟩,⟨⟨Z281,Z1341,(R Z2324 u111 111),Z3639⟩,⟨Z564,Z1540,(R (R Z2646 u119 119) u123 123),(R (R Z3901 u8 8) u72 72)⟩,⟨Z810,(R Z1875 u33 33),Z2904,Z4041⟩,⟨(R u82 Z1113 82),Z2093,Z3317,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1400,Z2356,Z3741⟩,⟨Z632,(R u127 (R u95 Z1599 95) 127),(R u55 Z2703 55),Z3924⟩,⟨Z935,(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),Z4067⟩,⟨Z1158,(R u34 Z2137 34),Z3434,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1226,(R u108 Z2252 108),Z3506⟩,⟨Z491,Z1453,Z2380,Z3821⟩,⟨Z718,Z1753,Z2789,Z3957⟩,⟨(R u82 Z1007 82),(R Z1980 u47 47),(R Z3012 u114 114),Z4124⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),(R u108 Z2271 108),Z3596⟩,⟨Z543,Z1507,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨Z777,(R u34 Z1812 34),(R u63 (R u55 Z2826 55) 63),Z4017⟩,⟨Z1076,Z2043,(R (R Z3198 u61 61) u64 64),Z4160⟩⟩,⟨⟨Z315,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3652⟩,⟨(R Z590 u44 44),Z1546,Z2678,(R (R Z3907 u8 8) u72 72)⟩,⟨Z822,Z1886,(R (R Z2909 u119 119) u128 128),Z4048⟩,⟨(R u82 Z1120 82),Z2102,Z3324,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1407,Z2361,Z3759⟩,⟨Z645,(R (R Z1628 u31 31) u64 64),(R u55 Z2716 55),Z3930⟩,⟨Z953,(R u98 Z1932 98),Z2968,Z4073⟩,⟨(R u95 Z1166 95),(R u98 Z2152 98),Z3451,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1248,(R u108 Z2256 108),Z3553⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),(R (R Z2457 u44 44) u47 47),Z3837⟩,⟨Z722,Z1780,(R Z2802 u114 114),Z3964⟩,⟨Z1023,Z1997,(R Z3017 u114 114),Z4131⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z551,Z1513,(R u55 Z2613 55),Z3875⟩,⟨Z783,(R u108 (R u98 Z1827 98) 108),(R u55 Z2862 55),Z4029⟩,⟨(R u18 Z1087 18),(R Z2059 u72 72),Z3221,Z4167⟩⟩,⟨⟨Z341,(R u95 Z1378 95),Z2332,Z3718⟩,⟨(R u108 Z610 108),(R u127 (R u95 Z1586 95) 127),Z2682,(R (R Z3913 u8 8) u72 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1893,Z2922,Z4054⟩,⟨(R u55 Z1133 55),(R Z2112 u97 97),Z3333,(R u55 Z1133 55)⟩⟩,⟨⟨(R u65 Z441 65),Z1429,Z2365,Z3764⟩,⟨Z651,(R u95 Z1635 95),(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨(R Z964 u81 81),(R u98 Z1942 98),(R Z2990 u50 50),Z4078⟩,⟨(R Z1178 u119 119),(R u98 Z2160 98),Z3463,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,(R (R Z2196 u47 47) u59 59),Z3491⟩,⟨(R u65 Z450 65),Z1437,Z2371,Z3774⟩,⟨Z659,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z3945⟩,⟨(R u18 Z974 18),Z1958,Z2997,Z4109⟩⟩,⟨⟨(R u65 Z129 65),Z1268,(R u108 Z2262 108),Z3575⟩,⟨Z525,(R u95 Z1484 95),(R u108 Z2479 108),Z3854⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1794 u97 97),(R u63 (R u55 Z2814 55) 63),Z3971⟩,⟨Z1058,Z2011,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4139⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2309,Z3633⟩,⟨Z561,Z1536,(R (R Z2642 u119 119) u123 123),(R (R Z3896 u8 8) u72 72)⟩,⟨Z793,(R u108 (R u98 Z1840 98) 108),Z2897,Z4038⟩,⟨(R u82 Z1107 82),Z2076,(R (R Z3226 u125 125) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z347 u72 72),Z1395,Z2343,Z3735⟩,⟨Z628,(R u127 (R u95 Z1595 95) 127),(R Z2697 u114 114),Z3918⟩,⟨Z917,(R Z1903 u97 97),Z2947,Z4061⟩,⟨(R u55 Z1148 55),(R u34 Z2122 34),Z3412,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1215,Z2211,Z3498⟩,⟨Z472,Z1442,Z2377,Z3813⟩,⟨Z670,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,Z3952⟩,⟨(R u82 Z997 82),(R u55 Z1970 55),Z3004,Z4113⟩⟩,⟨⟨(R u1 Z206 1),(R Z1282 u81 81),(R u108 Z2268 108),Z3591⟩,⟨Z539,Z1502,Z2525,Z3861⟩,⟨Z761,(R u34 Z1800 34),(R u63 (R u55 Z2821 55) 63),Z3977⟩,⟨Z1069,Z2039,(R (R Z3119 u123 123) u128 128),Z4156⟩⟩,⟨⟨Z282,Z1344,(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z565,Z1541,Z2647,(R (R Z3902 u8 8) u72 72)⟩,⟨Z815,Z1880,(R (R Z2906 u119 119) u128 128),Z4044⟩,⟨(R u82 Z1114 82),Z2096,Z3318,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1401,Z2357,Z3745⟩,⟨Z633,(R u95 Z1600 95),(R u55 Z2704 55),Z3925⟩,⟨(R Z940 u17 17),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z4068⟩,⟨(R u95 Z1160 95),(R u108 (R u98 Z2145 98) 108),Z3437,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1229 u72 72),(R u108 Z2253 108),Z3521⟩,⟨Z497,(R (R Z1469 u31 31) u61 61),Z2381,Z3823⟩,⟨Z719,(R Z1769 u33 33),Z2793,Z3959⟩,⟨(R u82 Z1009 82),Z1985,(R Z3013 u114 114),Z4127⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1303 18),(R u108 Z2273 108),Z3613⟩,⟨Z545,Z1508,Z2594,Z3868⟩,⟨Z778,(R u34 Z1815 34),(R u55 Z2829 55),Z4019⟩,⟨(R u18 Z1077 18),Z2045,(R (R Z3199 u61 61) u64 64),Z4161⟩⟩,⟨⟨Z318,(R (R Z1367 u31 31) u59 59),Z2329,Z3670⟩,⟨Z594,Z1547,Z2679,(R (R Z3908 u8 8) u72 72)⟩,⟨(R Z824 u72 72),Z1887,(R (R Z2910 u119 119) u128 128),Z4049⟩,⟨Z1126,Z2103,Z3325,Z1126⟩⟩,⟨⟨(R u1 Z424 1),Z1412,Z2362,Z3760⟩,⟨Z646,(R (R Z1629 u31 31) u64 64),Z2732,Z3931⟩,⟨Z961,(R u98 Z1936 98),Z2972,Z4074⟩,⟨Z1167,(R u108 (R u98 Z2154 98) 108),Z3452,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1251,(R u108 Z2257 108),Z3559⟩,⟨Z518,(R u95 Z1474 95),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3840⟩,⟨Z723,Z1789,(R Z2804 u114 114),Z3965⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),Z3071,Z4132⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3618⟩,⟨Z554,Z1515,Z2623,Z3876⟩,⟨Z784,(R u98 Z1828 98),(R u55 Z2863 55),Z4030⟩,⟨(R u18 Z1089 18),(R Z2060 u72 72),Z3222,(R u18 Z1089 18)⟩⟩,⟨⟨Z342,(R u95 Z1379 95),Z2333,Z3719⟩,⟨Z612,(R u127 (R u95 Z1588 95) 127),Z2690,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u82 Z906 82),Z1894,(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨(R u55 Z1136 55),(R Z2114 u97 97),Z3337,(R u55 Z1136 55)⟩⟩,⟨⟨(R u65 Z443 65),Z1430,Z2367,Z3765⟩,⟨Z652,(R u95 Z1637 95),(R Z2749 u119 119),Z3938⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R Z2991 u50 50),Z4103⟩,⟨Z1182,Z2170,Z3465,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1200,(R u108 Z2198 108),Z3493⟩,⟨(R u65 Z452 65),Z1438,Z2374,Z3794⟩,⟨Z663,(R u98 Z1735 98),(R Z2776 u50 50),Z3946⟩,⟨(R u18 Z981 18),(R u55 Z1961 55),Z2998,Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1271,(R u108 Z2265 108),Z3578⟩,⟨Z529,(R u95 Z1485 95),(R (R Z2485 u111 111) u128 128),Z3858⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1795 u97 97),(R u63 (R u55 Z2815 55) 63),Z3972⟩,⟨Z1059,Z2016,(R (R Z3097 u44 44) u64 64),Z4140⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2320,Z3635⟩,⟨Z562,Z1538,(R Z2643 u119 119),(R (R Z3897 u8 8) u72 72)⟩,⟨Z796,Z1852,Z2898,Z4039⟩,⟨(R u82 Z1108 82),Z2080,(R (R Z3227 u125 125) u128 128),(R u82 Z1108 82)⟩⟩,⟨⟨Z406,Z1398,Z2345,Z3737⟩,⟨Z630,(R u127 (R u95 Z1597 95) 127),(R Z2699 u114 114),Z3919⟩,⟨Z922,Z1905,(R (R Z2959 u123 123) u125 125),Z4063⟩,⟨Z1156,(R u34 Z2125 34),Z3417,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1217,(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨(R Z484 u2 2),Z1447,Z2378,Z3817⟩,⟨Z694,Z1746,Z2787,Z3955⟩,⟨(R u82 Z998 82),(R u55 Z1974 55),Z3007,Z4114⟩⟩,⟨⟨(R u1 Z207 1),(R Z1283 u81 81),(R u108 Z2269 108),Z3593⟩,⟨Z541,Z1503,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3863⟩,⟨(R u95 Z764 95),(R u34 Z1803 34),(R u63 (R u55 Z2823 55) 63),Z3979⟩,⟨(R Z1070 u81 81),Z2040,Z3177,Z4157⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z579,Z1542,Z2653,(R (R Z3903 u8 8) u72 72)⟩,⟨Z816,Z1881,(R (R Z2907 u119 119) u128 128),Z4045⟩,⟨(R u82 Z1115 82),Z2097,Z3321,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1403,Z2358,Z3756⟩,⟨Z634,Z1606,Z2710,Z3928⟩,⟨Z950,(R u34 Z1916 34),Z2965,Z4069⟩,⟨Z1161,(R u98 Z2148 98),Z3439,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1234 u72 72),(R u108 Z2254 108),Z3525⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),Z2435,Z3833⟩,⟨Z720,Z1777,Z2794,Z3960⟩,⟨(R u82 Z1011 82),Z1988,(R Z3015 u114 114),Z4128⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1305 18),(R u108 Z2275 108),Z3614⟩,⟨Z546,Z1509,(R u55 Z2601 55),Z3873⟩,⟨Z780,(R Z1824 u44 44),Z2859,Z4025⟩,⟨(R u18 Z1081 18),Z2051,(R (R Z3200 u61 61) u64 64),Z4163⟩⟩,⟨⟨Z320,(R u95 Z1368 95),Z2330,Z3680⟩,⟨(R u108 Z595 108),Z1548,Z2680,(R (R Z3909 u8 8) u72 72)⟩,⟨(R Z828 u72 72),Z1888,(R Z2911 u128 128),Z4050⟩,⟨Z1129,Z2106,Z3327,Z1129⟩⟩,⟨⟨(R u65 Z437 65),Z1413,Z2363,Z3762⟩,⟨Z648,(R (R Z1630 u31 31) u64 64),Z2736,Z3934⟩,⟨Z962,(R u98 Z1937 98),Z2978,Z4075⟩,⟨(R u95 Z1169 95),(R u108 (R u98 Z2157 98) 108),Z3460,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1259 u17 17),(R u108 Z2258 108),Z3560⟩,⟨Z519,(R u95 Z1475 95),(R (R Z2459 u47 47) u64 64),Z3841⟩,⟨Z724,Z1790,(R Z2805 u114 114),Z3966⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4135⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3619⟩,⟨Z556,Z1516,Z2630,Z3879⟩,⟨Z787,(R u108 (R u98 Z1836 98) 108),(R u55 Z2865 55),Z4032⟩,⟨(R u18 Z1094 18),(R Z2063 u72 72),Z3223,(R u18 Z1094 18)⟩⟩,⟨⟨Z344,(R u95 Z1384 95),Z2339,Z3722⟩,⟨Z618,(R u127 (R u95 Z1589 95) 127),Z2691,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z907 82),Z1898,(R (R Z2934 u59 59) u61 61),Z4056⟩,⟨(R u55 Z1139 55),(R Z2115 u97 97),Z3339,(R u55 Z1139 55)⟩⟩,⟨⟨(R u65 Z446 65),Z1432,Z2368,Z3767⟩,⟨Z653,(R u95 Z1640 95),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨Z970,(R u98 Z1944 98),Z2992,Z4104⟩,⟨Z1184,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3467,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
