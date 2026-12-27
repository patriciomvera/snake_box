import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s932943 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154611) (lf 6510338079) (lf 3375473)) (node (lf 47830836387863) (lf 1450145) (lf 1941613) (lf 133051108442136)) (node (lf 18144022470673) (lf 5436448843) (lf 68727732084845) (lf 12483166266)) (node (lf 1417261) (lf 16443449557) (lf 3473723) (lf 1417261))) (node (node (lf 2885804043) (lf 3825541145) (lf 12986944727638820388896) (lf 3506553)) (node (lf 6789122479188201341064) (lf 56630687899719) (lf 13577312604388730732592) (lf 133051376877596)) (node (lf 319523) (lf 12322785372643846045710) (lf 3187075) (lf 128656685744206)) (node (lf 15906218125) (lf 53332287348821) (lf 3424585) (lf 15906218125))) (node (node (lf 25840603750411) (lf 103916399648939) (lf 1941733) (lf 3506559)) (node (lf 120409073885339) (lf 5436416071) (lf 8389566549) (lf 10604216350)) (node (lf 10847144904496058220550) (lf 62128917192777) (lf 3408159) (lf 126458467762266)) (node (lf 1450033) (lf 1794139) (lf 3490135) (lf 1450033))) (node (node (lf 7674638256168252850312) (lf 12685107357) (lf 7047274569) (lf 9664692240)) (node (lf 18144022454287) (lf 50033081294923) (lf 7047159865) (lf 11677769774)) (node (lf 15637881001) (lf 133605092925651) (lf 3244331) (lf 1876080)) (node (lf 1378164161628233762) (lf 53332555816989) (lf 3309923) (lf 1378164161628233762)))) (node (node (node (lf 2617368583) (lf 12416606375) (lf 6376054863) (lf 3482023)) (node (lf 10671562903) (lf 680003) (lf 110016824868412175078228012) (lf 95667980976156)) (node (lf 53328528793617) (lf 5436448781) (lf 14020088513050675347548) (lf 14362001475)) (node (lf 7315267629) (lf 48934106488855) (lf 3326271) (lf 7315267629))) (node (node (lf 5033517067) (lf 1515689) (lf 106994141352965631956762658) (lf 3375485)) (node (lf 17044376608779) (lf 56630687883271) (lf 111830139851395719213367378) (lf 102265185058846)) (node (lf 434221) (lf 113813078204559) (lf 3326211) (lf 119861129461846)) (node (lf 26941189349391) (lf 53332287348761) (lf 3359055) (lf 26941189349391))) (node (node (lf 113810124972175) (lf 103366643826842) (lf 13208400238713586335814) (lf 86871082516496)) (node (lf 14698373275) (lf 99135754527527676485877768) (lf 974963) (lf 14362001443)) (node (lf 15503581351) (lf 114912858284177) (lf 3522847) (lf 14630748250)) (node (lf 62125695672337) (lf 67626072694811) (lf 3473755) (lf 62125695672337))) (node (node (lf 1466517) (lf 851282596235411612) (lf 128108407095464) (lf 95667712540696)) (node (lf 86441664369572614550765582) (lf 58829174300683) (lf 1693418338057388088) (lf 11677859886)) (node (lf 32438747488267) (lf 14698602707) (lf 3440943) (lf 128658296356966)) (node (lf 12550840499) (lf 68725987057741) (lf 3424615) (lf 12550840499)))) (node (node (node (lf 4765048839) (lf 101167016493206) (lf 53332555800657) (lf 3424627)) (node (lf 14429708439) (lf 11953940565911115726914) (lf 62129722695761) (lf 117658213859356)) (node (lf 88521357631633) (lf 15906480331) (lf 1007735) (lf 917571)) (node (lf 12684992683) (lf 103367511432038389123694614) (lf 3195205) (lf 12684992683))) (node (node (lf 112161730035853) (lf 1531963) (lf 133056343867619) (lf 3473789)) (node (lf 32437673615371) (lf 118211393167559) (lf 134156727894226) (lf 119857371365406)) (node (lf 1876137) (lf 113813011087502) (lf 3514795) (lf 126458199326806)) (node (lf 11142112670088899674126) (lf 5973385241) (lf 3490127) (lf 11142112670088899674126))) (node (node (lf 113261375783055) (lf 68723570860085) (lf 127008828350631) (lf 117657408552976)) (node (lf 103914386186381) (lf 13490512009) (lf 7986896983) (lf 917539)) (node (lf 3825541159) (lf 1728595) (lf 3309861) (lf 15704342624)) (node (lf 11879702697) (lf 104576584825607806998102042) (lf 3375457) (lf 11879702697))) (node (node (lf 1728663) (lf 1432179320012783646) (lf 13355992207901063921706) (lf 117657945423896)) (node (lf 88521357582479) (lf 120410416455883) (lf 8389615707) (lf 113262180548666)) (node (lf 90068884532266470469812234) (lf 7852433491) (lf 3211569) (lf 15704391786)) (node (lf 1990835) (lf 105180088500219139439820828) (lf 3359083) (lf 1990835)))) (node (node (node (lf 109962438312073) (lf 12349390998) (lf 12986944728738600517712) (lf 3408249)) (node (lf 31338296188951) (lf 1745101) (lf 1657386792527921232) (lf 15369207836)) (node (lf 10805829777) (lf 15906611405) (lf 974911) (lf 13825212494)) (node (lf 11879686285) (lf 118761685926038) (lf 3342661) (lf 11879686285))) (node (node (lf 43431850270727) (lf 94905178124558541550665770) (lf 893029) (lf 3383707)) (node (lf 102815008792731) (lf 117661570236615) (lf 133605831098546) (lf 126454441230366)) (node (lf 1368103) (lf 62128917192783) (lf 3244301) (lf 14362312790)) (node (lf 97318524477583) (lf 5973286937) (lf 3359063) (lf 97318524477583))) (node (node (lf 6493974569610265067656) (lf 68723570745373) (lf 127008761233574) (lf 126453501706256)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 7986815065) (lf 113261375242286)) (node (lf 12416524455) (lf 12470404365078758056002) (lf 3309863) (lf 15435874405)) (node (lf 797232803100295312) (lf 120960977551514) (lf 3490145) (lf 797232803100295312))) (node (node (lf 10537345173) (lf 1548449) (lf 129758144512202) (lf 15369175064)) (node (lf 87971601760398) (lf 119860593524939) (lf 8255332411) (lf 12483076154)) (node (lf 129205167055019) (lf 14832804051) (lf 3277113) (lf 1015920)) (node (lf 4094074931) (lf 121510263619740) (lf 3506539) (lf 4094074931))))) (node (node (node (node (lf 1161964990027087878) (lf 16443187381) (lf 6376087639) (lf 3408241)) (node (lf 47830836371463) (lf 103366442483872) (lf 68727060930667) (lf 10201563160)) (node (lf 53328528793629) (lf 6241755211) (lf 68727732084829) (lf 133053390143546)) (node (lf 3288703019) (lf 16443482325) (lf 3506491) (lf 3288703019))) (node (node (lf 5033287691) (lf 1405154423310975000) (lf 1859683) (lf 3539321)) (node (lf 7969822190145161576596) (lf 56629748359175) (lf 1990771) (lf 10469998620)) (node (lf 352291) (lf 12322848423588720623630) (lf 3195139) (lf 13825343566)) (node (lf 8707709976289488486540) (lf 5973401685) (lf 3490121) (lf 8707709976289488486540))) (node (node (lf 25840603750407) (lf 103916399583387) (lf 2007269) (lf 3539327)) (node (lf 12550660251) (lf 7047028807) (lf 8389566517) (lf 11677319203)) (node (lf 11745435815) (lf 53331750363153) (lf 3440927) (lf 128657491050586)) (node (lf 62125695688749) (lf 67626206978131) (lf 3359067) (lf 62125695688749))) (node (node (lf 7674638256168252833928) (lf 103916399599773) (lf 7047274537) (lf 85772107743256)) (node (lf 17044242358287) (lf 43435877294091) (lf 1693418338862825560) (lf 15369355310)) (node (lf 15637749897) (lf 133605361361107) (lf 3326251) (lf 16241279077)) (node (lf 12550840499) (lf 68725718605909) (lf 3342691) (lf 12550840499)))) (node (node (node (lf 4764852231) (lf 12416606359) (lf 6376054815) (lf 3506545)) (node (lf 118208171548823) (lf 811075) (lf 130307900154029) (lf 102265050841116)) (node (lf 53328528777241) (lf 7315496973) (lf 14020088513050675347516) (lf 14630469699)) (node (lf 7315365933) (lf 103367511432038939215151174) (lf 3350935) (lf 7315365933))) (node (node (lf 9887797121270329483274) (lf 1515673) (lf 106994141370980030466244642) (lf 3391869)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 111830139851395719213367346) (lf 10603749406)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3350935) (lf 14362083414)) (node (lf 34637904994343) (lf 5973401673) (lf 3408207) (lf 34637904994343))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 13208400238713586335782) (lf 95667175669776)) (node (lf 33537319477275) (lf 14027399367) (lf 974951) (lf 14630469667)) (node (lf 126455515512999) (lf 114912791199888) (lf 3178789) (lf 827488)) (node (lf 62125695639569) (lf 104576584825608357357961290) (lf 3490139) (lf 62125695639569))) (node (node (lf 1728661) (lf 4228341807) (lf 1925227) (lf 102264782405656)) (node (lf 86441664369572064459407374) (lf 58829979607051) (lf 1693417238545760312) (lf 133052584837166)) (node (lf 58827831894059) (lf 16309215443) (lf 3457327) (lf 15435956326)) (node (lf 133603213615283) (lf 68725987057693) (lf 3457383) (lf 133603213615283)))) (node (node (node (lf 40133852274697) (lf 12349489318) (lf 53332555800609) (lf 3506547)) (node (lf 1761431) (lf 1679561) (lf 62129722695729) (lf 119857237147676)) (node (lf 10805829789) (lf 13758980237) (lf 1007711) (lf 16241279043)) (node (lf 11611234445) (lf 119311441748167) (lf 3227973) (lf 11611234445))) (node (node (lf 1171471) (lf 34638710399019) (lf 133056612303075) (lf 3506557)) (node (lf 50029859659787) (lf 127007486189767) (lf 134156727894194) (lf 10603986974)) (node (lf 1482925) (lf 1712209) (lf 3547567) (lf 128657222615126)) (node (lf 11142112670088899641358) (lf 6510288969) (lf 3162451) (lf 11142112670088899641358))) (node (node (lf 113261375897743) (lf 68723570860077) (lf 127558852821190) (lf 119856431841296)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 7986798679) (lf 16241279011)) (node (lf 3825606697) (lf 50033618231379) (lf 3326245) (lf 917600)) (node (lf 11879702673) (lf 120960977617098) (lf 3408225) (lf 11879702673))) (node (node (lf 1466523) (lf 12685090977) (lf 13355992207901063725098) (lf 119856968712216)) (node (lf 720663361889681550) (lf 129206509478091) (lf 8389615675) (lf 117660227125306)) (node (lf 102816082665643) (lf 7852499029) (lf 3326257) (lf 133056611369066)) (node (lf 16308986035) (lf 121510733455517) (lf 3391851) (lf 16308986035)))) (node (node (node (lf 1006739467) (lf 11946737814) (lf 12986944728738600517664) (lf 3424633)) (node (lf 31337759301641) (lf 125358554317000) (lf 1657386792527921200) (lf 126454307012636)) (node (lf 10805813401) (lf 15906480269) (lf 778303) (lf 13825253454)) (node (lf 15906250925) (lf 118761685827734) (lf 3162439) (lf 15906250925))) (node (node (lf 25840603766799) (lf 94905178124558541550665754) (lf 958565) (lf 3408255)) (node (lf 120407194837147) (lf 126457663258823) (lf 2007157) (lf 128653464518686)) (node (lf 56628003282983) (lf 53331750412305) (lf 3490077) (lf 14630518874)) (node (lf 96768768688294) (lf 119311441764505) (lf 3408215) (lf 96768768688294))) (node (node (lf 7674566190327676371080) (lf 11658617006051033448476) (lf 1908841) (lf 128652524994576)) (node (lf 8117414157133615890572) (lf 14564270217) (lf 7986815033) (lf 117659421818926)) (node (lf 11342766217) (lf 12470512451469814947906) (lf 3326247) (lf 15436914790)) (node (lf 1466419) (lf 120410617757850) (lf 3514795) (lf 1466419))) (node (node (lf 99516339658901) (lf 12416589985) (lf 129758144512170) (lf 126454038577176)) (node (lf 87421510402190) (lf 128656686547147) (lf 8255266907) (lf 15369453626)) (node (lf 102266259734699) (lf 16443416787) (lf 3309881) (lf 16241361010)) (node (lf 4094107701) (lf 6510338139) (lf 3539307) (lf 4094107701))))) (node (node (node (node (lf 1006706695) (lf 16443220149) (lf 6376087631) (lf 3441009)) (node (lf 1253527) (lf 581699) (lf 68727060930637) (lf 86871887822876)) (node (lf 18144022437905) (lf 7315497035) (lf 68727329366109) (lf 12483264570)) (node (lf 4094009387) (lf 16443416725) (lf 3522875) (lf 4094009387))) (node (node (lf 2885902347) (lf 1515701) (lf 63229100089443) (lf 3187075)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 64329148555347) (lf 10603487262)) (node (lf 417827) (lf 12322848423588720590862) (lf 3227907) (lf 133054732320846)) (node (lf 1433647) (lf 53332287348809) (lf 3162443) (lf 1433647))) (node (node (lf 43433863667727) (lf 102816351084699) (lf 1892455) (lf 83572547584016)) (node (lf 14698143899) (lf 5973352521) (lf 134706483601589) (lf 12482723875)) (node (lf 127005338443943) (lf 62128917192721) (lf 3473695) (lf 14630649946)) (node (lf 62125695688745) (lf 51133398278171) (lf 3391835) (lf 62125695688745))) (node (node (lf 1237141) (lf 12685058205) (lf 7584161865) (lf 86871619387416)) (node (lf 86441664369572614550798358) (lf 58829979639883) (lf 1693418338862825528) (lf 126455514972206)) (node (lf 1400875) (lf 16309199059) (lf 3359023) (lf 16242221170)) (node (lf 1482931) (lf 68725718605853) (lf 3359079) (lf 1482931)))) (node (node (node (lf 2617434119) (lf 12416508055) (lf 6375989279) (lf 3359091)) (node (lf 14429659287) (lf 630857) (lf 130307833233612) (lf 10469531676)) (node (lf 53328528777233) (lf 14027432139) (lf 14020088513050675216444) (lf 786499)) (node (lf 7315234829) (lf 103367511432038939215151126) (lf 3547567) (lf 7315234829))) (node (node (lf 95118293082253) (lf 12416622745) (lf 133606435250403) (lf 3416479)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 111830139851395719213236274) (lf 113260301500446)) (node (lf 1417385) (lf 114363102478478) (lf 3449251) (lf 14362124374)) (node (lf 26941189316623) (lf 5973401625) (lf 3440975) (lf 26941189316623))) (node (node (lf 113811198828687) (lf 102816283967642) (lf 13208400238713586106406) (lf 102264245534736)) (node (lf 85837127663781805736280084) (lf 14564270279) (lf 974935) (lf 786467)) (node (lf 1384489) (lf 114912791167120) (lf 3195173) (lf 1876064)) (node (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3244381) (lf 11215841098488869093392))) (node (node (lf 1269911) (lf 4228341791) (lf 59930565173323) (lf 10201096216)) (node (lf 88521357615255) (lf 99739700883462732043010058) (lf 8389615731) (lf 11677958190)) (node (lf 58827831861259) (lf 16309248211) (lf 3506479) (lf 133056342933606)) (node (lf 1532083) (lf 68725718556701) (lf 3506535) (lf 1532083)))) (node (node (node (lf 9740205143287027277830) (lf 12349489302) (lf 53332555735073) (lf 3252619)) (node (lf 14429708439) (lf 1745097) (lf 62129722499121) (lf 10469769244)) (node (lf 88521357598865) (lf 14832771277) (lf 1007679) (lf 117661569302606)) (node (lf 15906218155) (lf 118211661586583) (lf 3260741) (lf 15906218155))) (node (node (lf 43431850270731) (lf 33539064422427) (lf 827491) (lf 3539325)) (node (lf 50031738740763) (lf 127008023060679) (lf 134156727763122) (lf 10604027934)) (node (lf 1876149) (lf 62127843434573) (lf 3383707) (lf 14362214486)) (node (lf 11142112669538808283150) (lf 53332287234073) (lf 3277139) (lf 11142112669538808283150))) (node (node (lf 1187857) (lf 68723570860061) (lf 127558852821158) (lf 9664462864)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 7986913385) (lf 102266258800686)) (node (lf 89464347826477860678582280) (lf 63227757764691) (lf 3162407) (lf 16241279072)) (node (lf 11879686289) (lf 990912328639266970) (lf 3440993) (lf 11879686289))) (node (node (lf 1728667) (lf 1548473) (lf 130307900334283) (lf 10201333784)) (node (lf 87971601793174) (lf 129207314784459) (lf 8255332459) (lf 119859250413626)) (node (lf 129204361732267) (lf 7852433429) (lf 3162419) (lf 15704490090)) (node (lf 1482805) (lf 121510733389981) (lf 3441003) (lf 1482805)))) (node (node (node (lf 2885787659) (lf 1515577) (lf 12986944728738600452128) (lf 3449251)) (node (lf 119309428072601) (lf 1630279) (lf 1657386792527724592) (lf 128653330300956)) (node (lf 10805813393) (lf 1695823) (lf 1720442135784439870) (lf 15369617486)) (node (lf 12684992653) (lf 118211594469526) (lf 3211591) (lf 12684992653))) (node (node (lf 43432789811215) (lf 94905178124558541550600218) (lf 1876195) (lf 3441023)) (node (lf 12550643867) (lf 126458200129735) (lf 8389566579) (lf 10604118046)) (node (lf 56628003266567) (lf 62127843434513) (lf 3522845) (lf 14630559834)) (node (lf 96768768688270) (lf 119311441666201) (lf 3424599) (lf 96768768688270))) (node (node (lf 7674638247921714299016) (lf 12685107381) (lf 7584161895) (lf 9664593936)) (node (lf 1302559) (lf 15638012041) (lf 7852597337) (lf 119858445107246)) (node (lf 15637749927) (lf 12470512453668838203458) (lf 3424553) (lf 15705350250)) (node (lf 63225878454323) (lf 1810525) (lf 3539297) (lf 63225878454323))) (node (node (lf 1237015) (lf 1515697) (lf 129758144315562) (lf 128653061865496)) (node (lf 1318945) (lf 128657491853515) (lf 8255266875) (lf 126456320278586)) (node (lf 128654538801323) (lf 14295916693) (lf 3359035) (lf 128654538801323)) (node (lf 7852204085) (lf 6510338135) (lf 3342701) (lf 7852204085))))) (node (node (node (node (lf 1543626759) (lf 16443154581) (lf 6376087583) (lf 3457393)) (node (lf 14429659287) (lf 614467) (lf 68727060930605) (lf 10469269532)) (node (lf 53328528793625) (lf 6241787981) (lf 68727329366077) (lf 13825065027)) (node (lf 4094042157) (lf 1761367) (lf 3244349) (lf 4094042157))) (node (node (lf 5033385995) (lf 12416622745) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 1269787) (lf 56630151012359) (lf 64329148424243) (lf 95668115193886)) (node (lf 811043) (lf 114912858300615) (lf 3293443) (lf 13825441870)) (node (lf 26941189349415) (lf 6510288983) (lf 3342667) (lf 26941189349415))) (node (node (lf 96217938927759) (lf 103366643826858) (lf 65427989127207) (lf 85771570872336)) (node (lf 120409073901723) (lf 7047094345) (lf 134705476960436) (lf 13825064995)) (node (lf 15503532199) (lf 114912858316945) (lf 3490079) (lf 133055537627226)) (node (lf 62125695688721) (lf 67626206978075) (lf 3440987) (lf 62125695688721))) (node (node (lf 1269909) (lf 12684992669) (lf 7584161833) (lf 10200834072)) (node (lf 86441664369572614550798350) (lf 50033081278475) (lf 1693418338862694456) (lf 128654538260526)) (node (lf 32438747504683) (lf 133605361377491) (lf 3408175) (lf 1876092)) (node (lf 16308936883) (lf 68725987057749) (lf 3408231) (lf 16308936883)))) (node (node (node (lf 4764917767) (lf 12013854871) (lf 53332690018385) (lf 3391859)) (node (lf 1302679) (lf 696393) (lf 130307430383788) (lf 113260167282716)) (node (lf 53328528744465) (lf 14832738507) (lf 14020088513050138345532) (lf 15435874371)) (node (lf 11879686315) (lf 103367511432038939215052822) (lf 3178821) (lf 11879686315))) (node (node (lf 112710479126669) (lf 12416524441) (lf 128658297356515) (lf 3441021)) (node (lf 50031738724379) (lf 98531217821732469624815622) (lf 133605898215603) (lf 117658348077086)) (node (lf 1482921) (lf 114363102445710) (lf 3482023) (lf 15369683030)) (node (lf 11142112670088899674150) (lf 6510288981) (lf 3457359) (lf 11142112670088899674150))) (node (node (lf 95668115996815) (lf 1548349) (lf 13208400238163494748198) (lf 113259361976336)) (node (lf 85837127663781805736280076) (lf 15638012103) (lf 7986896999) (lf 15435874339)) (node (lf 3288670247) (lf 114912656949392) (lf 3260709) (lf 15435874400)) (node (lf 11879702701) (lf 104576584825608357357895706) (lf 3318163) (lf 11879702701))) (node (node (lf 1466519) (lf 4228243487) (lf 13355992207901063921738) (lf 113259898847256)) (node (lf 88521357615247) (lf 99740291233316286277107722) (lf 8389615723) (lf 12482797626)) (node (lf 90067113590792198824411146) (lf 5973385299) (lf 3522863) (lf 15436054630)) (node (lf 16308986035) (lf 68725718491165) (lf 3539303) (lf 16308986035)))) (node (node (node (lf 109962438246537) (lf 101167016493206) (lf 53332287299617) (lf 3375481)) (node (lf 1253401) (lf 1876169) (lf 62129454063665) (lf 10469810204)) (node (lf 10805829785) (lf 15906513101) (lf 974943) (lf 119860592590926)) (node (lf 12685025453) (lf 118761685926086) (lf 3293509) (lf 12685025453))) (node (node (lf 17043571204103) (lf 32439015923739) (lf 860261) (lf 3359103)) (node (lf 10671595675) (lf 127008023109831) (lf 1099011914909499570) (lf 15369224222)) (node (lf 125356406571176) (lf 53331750412361) (lf 3211529) (lf 133055269191766)) (node (lf 97318524510375) (lf 6510288921) (lf 3342675) (lf 97318524510375))) (node (node (lf 97316510998665) (lf 68723570810909) (lf 127558852591782) (lf 15369109520)) (node (lf 8117414157133615939732) (lf 14027399305) (lf 7986913337) (lf 11677491246)) (node (lf 11879653543) (lf 63228026216531) (lf 3211559) (lf 1015904)) (node (lf 11879653521) (lf 120960977617050) (lf 3473761) (lf 11879653521))) (node (node (lf 1728691) (lf 1548465) (lf 129207851638955) (lf 10201374744)) (node (lf 87971601793166) (lf 129207314800843) (lf 8255332443) (lf 12483035194)) (node (lf 129205167038635) (lf 14564368595) (lf 3211577) (lf 16241279088)) (node (lf 3825639475) (lf 121510666338508) (lf 3457387) (lf 3825639475)))) (node (node (node (lf 1812062219) (lf 3825639449) (lf 12986944728738332016672) (lf 3473785)) (node (lf 119309428007049) (lf 56630151028807) (lf 1657386792259289136) (lf 10469900316)) (node (lf 10805780625) (lf 12322848423588720623686) (lf 3162371) (lf 126457662455886)) (node (lf 15906349229) (lf 1777753) (lf 3342663) (lf 15906349229))) (node (node (lf 43433863553039) (lf 94905178124557991190806554) (lf 1908965) (lf 3473791)) (node (lf 14698127515) (lf 1646665) (lf 7852679221) (lf 133051511095326)) (node (lf 10846892702916925472774) (lf 62128917192781) (lf 3359007) (lf 15369715802)) (node (lf 96768768655502) (lf 119311240331416) (lf 3473751) (lf 96768768655502))) (node (node (lf 7674638256168252850316) (lf 12685107373) (lf 62129454243913) (lf 133050571571216)) (node (lf 18144022454295) (lf 1663051) (lf 7852597305) (lf 11677728814)) (node (lf 12416524425) (lf 120410953392339) (lf 3162411) (lf 917605)) (node (lf 1378133375302656034) (lf 68725987057755) (lf 3162467) (lf 1378133375302656034))) (node (node (lf 17044108140551) (lf 1515681) (lf 129207784521898) (lf 10201464856)) (node (lf 18144022470681) (lf 1679437) (lf 8255135803) (lf 128655343566906)) (node (lf 128655344124075) (lf 14832836821) (lf 3391803) (lf 128655344124075)) (node (lf 12685058227) (lf 6510338127) (lf 3285391) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7a3bec367072d 0x12223bfc655038e 0xffc18f44898872 0x49c22547818672) (w 0xb4c14d47838242 0xcc4165832c8f0b 0x1e2626584488f0f 0x14fa3c5c6390bc9)) (q (w 0x11743a7453f8c72 0x1e3e1db867a8f1b 0x1e463a983b70cfd 0x1e4e02583470659) (w 0x186a3c7c78f0e9d 0x187430247958c3a 0x1e6624f87978c36 0x114a3cdc2d3077d))) (q (q (w 0xef414d479d885a 0x159631c85648f3f 0x1e8630d861d0ba9 0x1e9627387a3883e) (w 0x1e9e22e84cb09c5 0x3a43d4c53f0ba1 0x14d431b851c8f57 0x1ebe31c86168f5b)) (q (w 0x1ec6296861b09cd 0x18da3d9c6390ba1 0x1ede2e887b58c72 0x1eee20f87b98a3a) (w 0x11243dec78b0c2d 0x1efe265845d0f4e 0x19622bec6390af9 0x19223e0c76b068a)))) (q (q (q (w 0x14bc2f547c3868a 0x185a3e3c44f0f8b 0x1f2628e87b58f6a 0x11a23e5c2f707a5) (w 0xc343c247cd82ba 0x1f4631c86008f9f 0x7c410a47d38c6e 0x14cc2a447d5810a)) (q (w 0x1e663cc87a68faf 0x18023ecc1ef0429 0x7bc12347db8aca 0x1906320851c8fbb) (w 0x152428e85330c85 0x15ac30485448a93 0x1f7e14e832e8a8b 0x1f8607c806d01ed))) (q (q (w 0x107a3f1c07d0429 0x1cc23f2c345021e 0x1ca23f3c4cb099a 0x1cea3f4c3fb07fa) (w 0x1fa63f4872b0806 0x1b6a3f5c0b501cd 0x100435847ed899a 0x101c35947ef87f6)) (q (w 0x6c23f7c7ef0e76 0x1a9c35487f182d6 0x15d631285748fe7 0x78609581e10a96) (w 0x12c23fac09501f5 0x1fde1b083990702 0x142a3fcc203098d 0x126a3fdc4c304a2))))) (q (q (q (q (w 0xe6a3fec1c508ce 0x17923ffc2cb05a6 0x113424c87d18fa2 0x2006265848308ba) (w 0x164a401c27f01f1 0xfc414885cd0c2a 0x17360a4845487e3 0x174a116c22d026d)) (q (w 0x3d2402c62b0c5a 0x201e35386db0116 0x18a2404c08901e9 0x176c2ec480b8a6a) (w 0x16be30485ae901b 0x170a2d8c5db0b61 0x20462e8880f8c72 0x204e37a84f10e09))) (q (q (w 0x150440ac62d0afd 0x2f405f86f4902f 0x206e29585989033 0xcaa40ec5530522) (w 0x18f428e481f856e 0x8b6117822c8c7b 0x6ea117c3bb0f3d 0x14bc2b5479f8292)) (q (w 0xffc204872a8ad7 0x208e2b286289043 0x209638c804d0dbd 0xff438a804d0db5) (w 0xff436f4827904a 0x18742de48298db6 0xe3c2a1c5430b7b 0x20b631c85b89057)))) (q (q (q (w 0x18fa417c4cd0e71 0x14cc2b748318c12 0x20ce41685d08adf 0x151a41ac62d0c55) (w 0x133439545478a62 0x14c42ec841c906f 0x1bb40e781368a63 0x13b428648398ece)) (q (w 0x20e40e886ec9077 0x20f639781369073 0x4da41fc58f0521 0x133437948418ece) (w 0x211626686ae9087 0x14ae095852b0aa5 0x154e20583fd0d65 0x211e0d985650ba1))) (q (q (w 0x212637b83fd0de5 0x1082425c04d01f5 0x10b423d484d900a 0x214606280f4909f) (w 0x16a2429c3fd0839 0x215e2e888558c72 0x18b42e24859864a 0x21761e685bb10b7)) (q (w 0xe3c22687c50b7d 0x13e027832e90bf 0x1b52430c82b01d1 0x1aa2431c6a704da) (w 0x218e431826f04d6 0x1d02432c14908ad 0x1132433c76d06ae 0x1ae435e886988ba)))))) (q (q (q (q (q (w 0x21ac3e8849e90d7 0x21ae35c86bd08ba 0x154c39584010d5d 0x1d3c20086b88aa7) (w 0x1afc21286ba90db 0x1d54212875090df 0x1d32438c86f0802 0x21aa439c6b70802)) (q (w 0x2b439d486b8996 0x110c25848758d2a 0x15140744877887a 0x3a243cc26f0366) (w 0x78c123487b8a92 0x7b410a487d84ba 0x181a440c08510ff 0xe9c36d452f8a5e))) (q (q (w 0x1d5c1f2873a9107 0x67c23e48858d2a 0xa641a748878322 0x18e42f84889852a) (w 0x8f2446c6171117 0x1842447c25502d6 0x18e430646118c3a 0x224e44586289123)) (q (w 0x183244ac8910c01 0x185c274480b9016 0x1434296862e912f 0x20d430c452d8c36) (w 0x226e08980f49133 0x227638c84050e75 0x152c44fc6250a3d 0x1932450c12b0006)))) (q (q (q (w 0x228e37886a90092 0x185a307c62d0c1d 0x113a452c4ab1122 0x93c28548a78272) (w 0x22ae25e86c09153 0x147e290851f0005 0x18ba290c2cb0579 0xedc21047b18f62)) (q (w 0x14d42f884708843 0x1486290832c8be3 0x18b42b348ad8662 0xffc3ab457f8afe) (w 0xffc38b48af8e4e 0x161244ec89d07f6 0x95428645338a66 0x3ea2c2c51307d6))) (q (q (w 0x10f421848b180fa 0x22ce2be86288863 0x22d60b2848108f5 0x1c5245bc2f70661) (w 0xbdc45cc71907fa 0x127a45dc8210fd2 0x13a245ec345038e 0x100435648bf88ba)) (q (w 0x103435948c187fe 0xbdc460c8c10e32 0xd1424f48c38fde 0x231e06283da918b) (w 0xf6a45cc8211171 0x152a464c0c906d2 0x232e09585b30c4a 0x233636f84010d4d))))) (q (q (q (q (w 0x233e3a884010d75 0x16042fbc6090bed 0x6440cb81bc91a3 0x11cc468823c832f) (w 0x17ce31685f291a7 0x234611e88d108e1 0x6c246ac5330471 0xfec3a048d78fb6)) (q (w 0xfec3a148d98e9e 0x18942d948db8ea2 0x169246ec58f0b67 0xbb42c785a58c4a) (w 0x70424e48df8522 0x238e28b88be91c3 0x1802472c4830a1d 0xd9c1ed48e7905a))) (q (q (w 0x23ae241849c91d3 0xcc22f4c61d0bd1 0xdfc14d48ed856e 0x1ffe18a87ff0732) (w 0x16a2477c04d0659 0x1b41eb47af8f5e 0x14d430684a891e3 0x183631685ba8a6b)) (q (w 0x2342479c3ad09cd 0x143a468c51b0a26 0x5ac24181b11046 0xcc2411c51b0a26) (w 0x5640a548f5809a 0x1cc47bc21b042a 0x23c47dc0f511f3 0xc44f858e91fb)))) (q (q (q (w 0x814263489f8522 0x23460b588d091ff 0x3d2480c1ef0435 0x24160628903811e) (w 0x130440ec81d0255 0x102436d49078986 0x100c36e49098db2 0x10f4217490b8db6)) (q (w 0x1c841ff8750885f 0x1b641ff86de8e43 0x243e1a2841e921b 0x12c2488c5db0c15) (w 0x244e1b183d70706 0xe3248ac2f70655 0x144c28880e50a86 0x245e3d4841a8a87))) (q (q (w 0xc3e1ed830f07ad 0x2466205808101c9 0x10c248dc1ef0971 0x79410a491d88a2) (w 0x24863168540923f 0x1ed628e87b509cd 0x106a491c4c9097a 0x216c31d49258f72)) (q (w 0xfec1ef851d0796 0x246440b823c924f 0xbec1e949298156 0xc8c42b841885f7) (w 0x120c237492b8672 0xb4400c492d89de 0x107a0afc15f125f 0x392498c38f1066))))))) (q (q (q (q (q (q (w 0x1712499c0b504da 0x2d41e789331242 0x24861a9889e8b8b 0x24d61008205048d) (w 0x39c3d4c7a9083d 0x39249bc03d0676 0x13a249cc26d0156 0x1e8e22e83b70f46)) (q (w 0x246404083a91055 0x24ee00c80629057 0xf3a49ec2b70739 0x106a49fc4f107be) (w 0x3e24a0c3cd1022 0x176208ac049022a 0x7bc25949119222 0x117c1a084989287))) (q (q (w 0x251e0458114928b 0x252620f8857063d 0x12624a5c7a901c9 0x10ac224494d8672) (w 0x41c334494f8bc2 0x13fc2a4893292a3 0x254e31d851c8a93 0x15224aac3eb1249)) (q (w 0x152635386d510c6 0x18ea4abc3df1249 0x147431dc62b0c5a 0xf7c4adc50912b3) (w 0x257625d86ed09e2 0x19a22ccc5990521 0x257e04c80fd0146 0x139c20d838f043a)))) (q (q (q (w 0x18b430c85d30b76 0x1bb41ef85090c56 0x16ee25d8381070a 0x1f4315860d071d) (w 0x14541ef85bb0a12 0x16ee25d895d0dda 0x246c21187bf0dd1 0x101c08385488c1b)) (q (w 0x183436f85498d4e 0x1b7a306c6e50996 0x254334860d076e 0xe6414e807d011a) (w 0x183625d8381072e 0x17aa4aec3df0dd9 0x19a2418c51d1062 0x7c425a4961811a))) (q (q (w 0x255a306c60d12c7 0x1ef4274495789e2 0x1b94374845d0f12 0x183630686dc92cb) (w 0xf7c20c88050a11 0x258c25d86ed09e2 0xcac24083331106 0x183448586df057a)) (q (w 0x2542a4460d8dba 0x12d433484cb03de 0x1f41c083bb0dbe 0xeee372839d072e) (w 0x152631b87b30831 0x18de24c87d10891 0x1702485c45d0672 0x18ec28745c18bb6))))) (q (q (q (q (w 0x242c37449678a3a 0xa942dd84b10846 0x220c240840509a6 0xaec1dd86df0db6) (w 0x1b9436e860d0db2 0x16ee29986428777 0x12d211fc51d047e 0xf6c1e9838300e6)) (q (w 0x1bc1cc43bb8776 0x25a60f884b88c1b 0x220c36f447588ea 0xeee23a83ba92d7) (w 0x1ba223ac0f50d4d 0x18b430c896d8f4e 0x12ec1ef85090c56 0x142a4b7c6ed09e2))) (q (q (w 0x8ea31dc51d0c76 0x244420c497184aa 0x51c22a49738932 0x25de216896892eb) (w 0xaec1cb43bb8776 0x12e410084c692f3 0x124353497b8962 0x25fe15e832a92fb)) (q (w 0x1e9a4c0c0930429 0x25fc0498399073e 0x260e25a84bb0dca 0x1b6419c845d0931) (w 0x18b430c86031306 0x12d425d85090c56 0xc5c188848103e2 0xf7c27886e50dd2)))) (q (q (q (w 0x1b8c1dd829b0dda 0x26163e487a69307 0x4bc4c3c14b0425 0x262e0f788629313) (w 0x1b724c1c9830dbd 0xc64188898307a6 0x260e37183bb0536 0xf7c441833912e5)) (q (w 0x263e216897a931b 0xeee37183bb1306 0x10724c1c36b12fd 0xaec1cd49919022) (w 0xe7c1db8669011a 0x1b6419c898d12e6 0xc5c37683df1306 0x11741fd83bb0902))) (q (q (w 0x260e37286e90dbe 0xa9424c88e70715 0x1f44af48e78672 0x13a41c6841f043a) (w 0x182430f85bf0bae 0x25fc19984990c0e 0x1b6c44188e70db2 0xa6c1b0837d06ee)) (q (w 0x1ba4265845d1306 0xeec1a884810dc6 0xd8636f83fb0dca 0x29c06580d70d11) (w 0xa6a065c0fd049e 0xeec371831106ca 0x25fc36c436186c2 0x1ba4441845d11ce)))))) (q (q (q (q (q (w 0x134c1fe8311062e 0xd9c1b186db0536 0x1b8c36f83610dba 0x1b941dd83510902) (w 0xdf63e9851c86c3 0xa442ef86250b1d 0x40c06a86888b1f 0x11743c440d581fa)) (q (w 0x1f4e11482128c0f 0xcb22c9c5930521 0x1b6432580d512fa 0xf3419c8345014e) (w 0x174c2e184190836 0x18ac314862d0c72 0x12ec26382070a12 0xf7c27883fb0dc6))) (q (q (w 0x1dc25940d58dda 0x10b41a880d50b87 0x107407e80a281ab 0x18b422985d3072a) (w 0x1424097862b08d2 0x12ec3fc84c7040e 0x18b60f381368c57 0x862473c42d12e9)) (q (w 0x239c0ae8459072a 0x18ac259862d045a 0x207c33486d90672 0x3541cf8883076e) (w 0xc6c37684f107be 0xc4418c83170916 0xeec24086e30536 0xfec3748361085a)))) (q (q (q (w 0x116c15c845281ab 0xeec1b280d482bb 0x114c3e6845881ab 0x3541b686dc845b) (w 0x1a9a06ac6df0776 0x21e048808712a2 0xae60b282df08f9 0x149c22f85cf129d)) (q (w 0xb9c00380031242 0x1e04192838b071e 0x18e42f685a90b72 0x10642ec85d10bb6) (w 0xce415283fd09a6 0xd8625d850885cf 0x10621ddc0b5079d 0x85222fc38f1066))) (q (q (w 0x7bc25a80930ff2 0x2341df45a990c6 0x192a2dcc397073a 0xefc20c8947068a) (w 0x16a404a8399073e 0x18242e8863f0a3a 0x1e242f285eb0c72 0x13c41ef85b9053a)) (q (w 0x1b7c22e84cb07f6 0xa6c17984790846 0x131a2d4c0d50dc6 0x1cc0bd84b50266) (w 0x16a436e830f0192 0xa6c06a82f308fa 0x165c14845a98dc6 0x1e242e7829f0b2f))))) (q (q (q (q (w 0x12c409584230aa2 0x12ec26084c302a6 0x182c3d384e9093e 0x17642ed86210bda) (w 0x132c4b98419090e 0xf4a2dcc33908ba 0xf741ef86dd05ea 0x24344bc839f0b72)) (q (w 0x1b5c36f85a90db2 0xbfc37286e10d86 0x16a637486e30536 0x182e27884070a39) (w 0x12ec315c4230961 0xa4440d855a8c5b 0xa841548151027e 0x13a43c4844b0982))) (q (q (w 0x176c31085ed0f4e 0x25fc19984190bb2 0xf7c2dc86d905e6 0x1b8436186d71106) (w 0x1b9422e84cb05fe 0xa6c36f86db0806 0x1b8c4bd84230dd2 0x220c2dc45d98b52)) (q (w 0x25fc36f86d91212 0xbd41e983dd062a 0x1b5c2d485d90dba 0xbfc37286e10d86) (w 0x1bb437486e30536 0x16a63d084e285ff 0x10622ecc1030835 0x152428e47cd8a0a)))) (q (q (q (w 0x206e46e82908a93 0x172a419c859083d 0xdfc1e945cb8bb6 0x16ee2dd851c91bb) (w 0x91436a84f3047d 0x11f41ed8165014e 0x2614374423f83b6 0xf7c24282e691cf)) (q (w 0x1b9426588e685cf 0x1e043d787a691cf 0x242624289728f5f 0x25fc1988049069d) (w 0x192c08a86689243 0xe3c1a2809900fa 0x17442df84190836 0x17942f586390c12))) (q (q (w 0x117426589650f12 0x25fa04cc6e50dd2 0xbe423c41158666 0x1b6417386e885f3) (w 0x11ac37086c30dae 0x24fc065850c85cf 0x17542e3862f0836 0x25b2065c3df09e2)) (q (w 0x4522dfc61d0c36 0x1754065841905be 0x25bc17385bf07be 0xe0c37686df1106) (w 0x128c4b184bb070a 0x32e36d86e505fe 0x1ba2173c5bb0475 0x24221c2c6e50c0e)))))))) (q (q (q (q (q (q (q (w 0x16e622e85b90672 0x1ba43df83b712c1 0x12e414e84230dca 0xe043068399072e) (w 0xbfc36f89630976 0x14143df40cb8196 0x132c15285b91216 0x26414e89208b73)) (q (w 0xbdc1ee823f1316 0x1b5c2dc86d90f96 0xa6406a86e10d86 0x108c25a86e50996) (w 0x1b6c36f88830962 0x1ba417f80cb0dba 0x1ebc37440998dda 0x1b6415286df1106))) (q (q (w 0xe0c1e987cb05be 0x1b9417f80990976 0x26636d80cb0dba 0xf5a2dcc7cb12f1) (w 0x25e41bf85bb80e6 0xbfc06586dd0132 0x218c11f45bf896a 0xf6c3768245018a)) (q (w 0x3542df82f708fa 0x32c36e86e50996 0xe0c2dc423f896a 0x1b7404c823f0702) (w 0x231a04cc2ff0196 0x23341fd86dd05ee 0x26604c890d0dbe 0x1072065c7b30bc9)))) (q (q (q (w 0x8fe1ef860b0f6e 0xcc217fc2610491 0x6440bd45b988ee 0xadc1cb42418482) (w 0x2664bb80988b7f 0x112a2e3c8b30a19 0x110c3fc45e58272 0x131e22184c68bd7)) (q (w 0x123a234c43f08d1 0x1104246448f8882 0x18261c188fe891b 0xaba305c4f30ff5) (w 0xa1c17742af850a 0xa1e14382ec85df 0x77a0b8c12302e1 0x48409f41df824a))) (q (q (w 0xbb6144835c827f 0xd6a1acc28906b1 0x48c0b7435b8512 0x506090814082df) (w 0xaaa156c2850559 0x49c21442ab850a 0x109e093842686bb 0x154a214c1270855)) (q (w 0x101c499442b904e 0x18e61fd893e8c37 0x223a0f0c12503c1 0x13c4493478989e6) (w 0x171627f85c48f5f 0x24c23d9c8630fe5 0x9b449447b787fa 0x1fe61ff89488fe7))))) (q (q (q (q (w 0x255a206c40d126d 0x100441547fb87f6 0x117e1fe845e904f 0x2502415c4011295) (w 0x21ac35c488f87f6 0x8fe200823e90d7 0xa293c5270005 0x148c00145298a52)) (q (w 0xe29280028a47 0x4aa292c54b0255 0x153c095454b8a9a 0x4ae2a8812a8a9b) (w 0x9c20aac55d02a9 0x164414842718b12 0xa462ca82908a9f 0xb222a8c5a30591))) (q (q (w 0x190c28e42c98b42 0x147631f851c8abb 0xb220aac61d02a9 0x176c29d42c98c3a) (w 0x15462ed85508a77 0x177a29ec58d0a79 0x18942cd45898c4a 0x155631285548b1b)) (q (w 0x148a2afc6250abd 0x189c2a545238c4e 0x153e313854e8a97 0x164a001c6150005) (w 0x17fc2a645918c2a 0xa462ff82908a9b 0x165a293c5cf0a4d 0x162c2ad45938b9e)))) (q (q (q (w 0x158e2c585628ab7 0x14a22b9c58b0ae5 0x162c13845298b16 0xd76145835c84e3) (w 0x10a2213c28b084d 0x10d41ae44298516 0x109e21a842686bb 0x10ca214c4350851)) (q (w 0x110c3044433887a 0x10ae410842a8b17 0x24aa2cac26b0f11 0x101c2e2459787fe) (w 0x168607f87f28b37 0x209a206c1090819 0x132c3d145a3820e 0x173e14e832a8b8b))) (q (q (w 0x25c22edc85b0b55 0x1dc47b45df815e 0xb1440e45ff80e2 0x91c099817c8c13) (w 0x9240c8817c8c2b 0x127230ec075049a 0x8d4239462586fa 0x189e178897e846b)) (q (w 0x18fe259837b0971 0x1ba449685f70a39 0x20c29446438dce 0x18aa3d1c0e90f13) (w 0x108c496462b86a2 0x207c36c47f38bee 0x3ca410c2df05ca 0x120c4b340f380fa)))))) (q (q (q (q (q (w 0x8f2413c6e70dd2 0x23c10a48ff9166 0x120c312490983e2 0x11c401482868c4b) (w 0x242e1a883d6850f 0xe72486c38d014e 0x151c072492186d6 0x20d428649278c82)) (q (w 0xe415383249253 0xa9e41a85e68073 0xf2c254846d0a11 0x203c1e6492b906a) (w 0x177c25383cc9263 0x120423c44a78a1a 0x24ce0ca848e8bbf 0x207249bc47908fe))) (q (q (w 0x182c2328467030e 0x18a424c849d0a16 0x76c3f1493f8c02 0x14b629684e68fc7) (w 0x24b24a0c2f707b1 0x12f421287a7111a 0xe3c01987de911b 0x251e03683988fbf)) (q (w 0x190c11684250dc9 0xb7c19386e70866 0x132437183d30f96 0xe624a4c6eb09da) (w 0x120c31d494b91e2 0x121c242881c929f 0x255e1be849892a3 0xab24afc4830931)))) (q (q (q (w 0x24da4b2c5290b3e 0x2bc253493785ee 0xa3c1ad43e587ca 0x14a42cf85b7055e) (w 0xf2c1e7800b003e 0x1b8c09b401f8f02 0xd6e40d835a851f 0x1e04253c00b055d)) (q (w 0x115240dc3390646 0x15224b3c45b0272 0x22c1cc496d8672 0x11e416f83ca8117) (w 0x25be04c842d06a2 0x25c626484f70c81 0x9400585290b3d 0x206c3c083cf12eb))) (q (q (w 0x119417284730b2e 0x120406a89730dce 0x206e19c86c30dae 0xc8c18f859d094d) (w 0x25de1d984110a9e 0x119c24f815309c9 0x139422e842692fb 0x4ac0fc81fb0956)) (q (w 0x12142c985e112fa 0xebc284883b090e 0x1e5441a852f0766 0x254c28e896d0c22) (w 0xce426484bd0c7a 0x261624185089307 0x20d41ef84bd1306 0x1b8437684c912a6))))) (q (q (q (q (w 0xf324c5c6c30dae 0x201c04580a706a2 0x109c255408b8d4e 0x262e4c586e8900f) (w 0x85217cc29305f1 0x264e1cc898d80ee 0x220c1cf808d0456 0xc7a4cac3b70cd2)) (q (w 0x1e044ba8323094e 0xb942398597079e 0xad422d879d0dce 0x120440d8973057e) (w 0x1b9419c86c30dae 0x10b417c896e894f 0x7c2cb42f98782 0x129c17c86e705ca))) (q (q (w 0x1b9442a880f1116 0x132c3f684cd0ba2 0x1b5c19c896d0832 0x262c375831d0d86) (w 0x1304284401f932a 0x7e00f86e885f3 0xe6a253c42d08f1 0x257400f4597811a)) (q (w 0x8c0038528803f 0xe2a40dc325063e 0x206c2db495d85da 0xbb61c5838f05da) (w 0x16d404c82bf0521 0x1b841c5895d06a2 0x3d22dac6eb0dae 0x142a2dbc3d700e2)))) (q (q (q (w 0x4ac243849d030e 0x178421384ab03ee 0x25f427184650b26 0x1e5430884bd1246) (w 0x14bc4a988350c7a 0x1414271496f8a3a 0xa743ce49758932 0x11ac4b786eb0b6a)) (q (w 0x16f436186d70dc2 0x96a4c5c6e50c7a 0x142c49f81fb030e 0x5ba12dc4bd1246) (w 0xba40c1812b0c16 0x96c1ae864308e2 0x262c3738483093a 0x1eb436186d70dc2))) (q (q (w 0x14bc4a988350be6 0x11742f086e90a3a 0x16442c985610b0e 0x25d422d846708ca) (w 0x1b841f583e907ce 0x14bc31e87950dae 0x1bb437483390a3a 0x7c36d87ed1106)) (q (w 0xba61ac84a88307 0xf5c17a822f128d 0xf4a2b0c6e307a6 0x2fc1eb493f86d2) (w 0x1a241ee836712eb 0xce4374498b87d6 0x161c12d849c932b 0x11944b785910906))))))) (q (q (q (q (q (q (w 0x138c4ca86e90f4e 0xf9c4c586eb097a 0x1b5c37083eb07d2 0x60c00f86dd0d86) (w 0x20d431e87950f5a 0x1bb428e852f12a6 0x27404f805a84b7 0xbec1df82170626)) (q (w 0xb34228864b0f9e 0xe742068381085a 0x1a9c02984b50972 0x251c06280730126) (w 0xd9c1e983d7014e 0x132c26486e50dd6 0xf7418e86e304b6 0x27600f86dd0306))) (q (q (w 0x1b844bb82df127d 0xf741d783870dae 0xd442b0409f87d2 0x121c09581f7095a) (w 0x109424c84e50dce 0x1ba44be809f08ba 0x1e542d8852f05d2 0x18f4320851d0c22)) (q (w 0x12f42c9883f0b66 0x1b0c36b86e107d2 0xecc1c383dd0dba 0xedc3348411075e) (w 0x27400f81830dda 0x85e1b3894a813f 0x85c37584c9013d 0xf740c1809d073e)))) (q (q (q (w 0x1ba204ec01f0dba 0x2743f6809f92da 0x27e04e809e8307 0x96e28688050835) (w 0x1b8c4c782950131 0x126426a850885d3 0x20d417486e70906 0x10642eb85d30a5e)) (q (w 0x1b9404e86e90672 0x132437583670996 0x7c36e8183013e 0x260c376409f8dda) (w 0x1b0c36b86e108d6 0x60e37586e9013a 0x1bb418ec4bd1309 0x1bac0c186e7081b))) (q (q (w 0x1ba404e8953106a 0xd9c04383988307 0x1904406841d0306 0xe7c04e86e90672) (w 0x27c00f86dd1106 0x2341b38398813b 0x19a404e84c90dd6 0x27c1cf8883076e)) (q (w 0x1bb200fc01f0dba 0x27600f86eb09da 0x3540ca8293091d 0x27e21684a708fe) (w 0x35604e836d05d1 0x11520c1c4bb0965 0x1bb2167c459059e 0x7c06a86e709de))))) (q (q (q (q (w 0x129e27986ec81ab 0xa5426345618daa 0x10bc23b89350132 0xf4c0f7891b096a) (w 0x7c04e80d50ac2 0xe2c1b887a68ac3 0x2154416879505da 0xce420c85d10baa)) (q (w 0x30412442ed854a 0xa5425a83f90b16 0x1b5404c81ef0526 0x1bb427784f30dce) (w 0xf7417686e886e3 0x1b0c36b856105db 0xf04441801f0a22 0x354372809d0946))) (q (q (w 0x81426345618db6 0x92412684770966 0x17622c3c1ef07b2 0x31c34486a707d6) (w 0x47401845918182 0x2741b185868bb3 0x1b542c884ef0dce 0x16f42ea86ed09e6)) (q (w 0x14442b083510716 0x35437282a5003e 0x1b9417688830db6 0xf0404e84a301aa) (w 0x7c28886c30dae 0x1bb206ac8830db6 0x354176c6dd09e2 0x1f41ce40d5803e)))) (q (q (q (w 0x40c3fc882b053a 0x31c16f86890d4e 0xf5c1e980a70182 0xd9c10b839f132a) (w 0x7c04e84a70daa 0xd9c1b8421781aa 0x35400f8217013a 0x3560f584b2813b)) (q (w 0x7e00f809d05d9 0x85204ec07507b1 0xa74229421780e6 0x8d41e742ed88b6) (w 0xd8e10e87b4846b 0x18721b8c2a50715 0x5dc12544a780ee 0x121424c456184be))) (q (q (w 0x76c1a884ac8b0f 0x1fe621384a88c3b 0x60a49fc1ef0425 0x7c36f41838846) (w 0x252e05d8688803f 0xa6a4b7c3e90b31 0x24ca1f9c3f507e6 0xfd623c847f0632)) (q (w 0x1b6c353808701e9 0x14c4320493381fa 0x226e05d889a8a63 0x16de05d81110b6d) (w 0xf5a402c8050a1d 0x226e05d889b00e2 0xf4a3e7c3770f9d 0x122c0bd497786a2)))))) (q (q (q (q (q (w 0x1e12245c47908fe 0xf4a3c2c37f062a 0xda44ba4983813a 0x41c04087b6930b) (w 0x14942af816e9317 0x18f430884a882df 0x177e16f85de8abf 0xdc6267835706e1)) (q (w 0xf4a4cbc36d0971 0xd724ccc3190622 0xc5414d499b8b1e 0x257e19c895e862b) (w 0x12c24cec58f0851 0x7bc4c345c38b86 0x38e07183cc933f 0x10a44d0c5890a49))) (q (q (w 0x173e16f85ce9347 0x3da1f2c25507c9 0xf2a4d2c0490222 0x20b4407838b0b9e) (w 0x269e1fa89828b9f 0x1f406f80a708e9 0x17042e5838d079a 0x252c49940df81fa)) (q (w 0x11d6083810b0d4e 0x3e2499c2b708a5 0x1a9c3258049010e 0x252e07e8107021e) (w 0x1f2a46fc02911bd 0x37c49249a986ee 0x13dc1ab80df8c82 0x26b60ca817a9357)))) (q (q (q (w 0x165a4d7c0910d4d 0xdec3e54597856e 0x43420e49b18706 0x76c10949b3868a) (w 0x39c05487a2936b 0x1241f986a70d12 0xcfc32585991306 0xe941d0841d068a)) (q (w 0x1eb449287d70ba2 0x1b5c37086e30aba 0xcb401986db0d86 0x269a054c01f0db2) (w 0x244424e43a185ee 0x1f407489ae874b 0x203c1e58351073a 0x106c2ee85d10fae))) (q (q (w 0xcc11786691296 0x207c19782df05e6 0x7c36c86e3056e 0x1c41cd47a3873e) (w 0x16fe2df82b7134f 0x14d24d7c0870735 0x8b41a885d10846 0xb4c3c289490832)) (q (w 0x239c15b881f0666 0x7c36c86e3073e 0x1bac25e84ed0992 0x14d61bf89a885a7) (w 0x7c36c87a30b7d 0x152626485488f47 0x25261db89610735 0xccc2a48961873e))))) (q (q (q (q (w 0x7c36c82b70f46 0x1bac36e84f70dbe 0x25440a8844c9353 0xebc4b081fb053a) (w 0x20ec27285090766 0x1b5c37084bd11ce 0x1ba4372845d0d86 0x17a43d686290c2e)) (q (w 0x13dc37684c90c7a 0x1b7c4d486eb0dba 0xb4c4a4854892c3 0xccc15b86eb0dbe) (w 0x1b644b082f7103e 0x1bac37684ed003e 0x654464817a85a7 0x10c417b847908fe))) (q (q (w 0x7c36c896105a6 0x232626489aa85a7 0x1a9c34481030151 0x192c4c1804907e6) (w 0x1b8c2768549068a 0x1b6419686eb0992 0x2743e540a9803e 0x2a4374409d85ee)) (q (w 0xbdc19582b30dda 0x1b6437588c90dba 0x1522054c6db003e 0x2a419986ed09da) (w 0xe8436e40a98dd6 0x220c05484311192 0x7c36c82d30db6 0x24f2054c6eb0dbe)))) (q (q (q (w 0x12f441d42d38126 0x232619383d28a93 0x103216ac2d50459 0x132437487ad0c52) (w 0x106a206c6e709ea 0x2a420647a18f42 0xd441ce40a98dd6 0xcac16f83cb010e)) (q (w 0xbc411789ae810f 0x11d433486e30656 0x153c2ce422f870e 0x11d61ab85ce881b) (w 0x2620f0c1f703c1 0x173e04382b106d6 0xf2a4a4c2b10131 0xf2e277892d0c56))) (q (q (w 0xf261c683c901c9 0x37a315c00b0559 0xccc410496189f6 0x135411a898392e6) (w 0x1eb441a85090a1e 0x17442e9880f1116 0x1fcc11642358906 0x208404383bd0b92)) (q (w 0x252c19986690b7e 0xadc11a841b0832 0x1ba400f86d90dc6 0x1e7416a87a2846b) (w 0x1b6415b86e3085a 0x260c1e543bd803e 0x20d428484bb09aa 0x17442e9880f1116))))))))) (q (q (q (q (q (q (q (q (w 0x26022e4c48309e2 0x106c4a586690456 0x21a2e4c1ef0b92 0x17442e584190666) (w 0x17243fd87ad0c82 0xef437382350daa 0x2a437686e909e2 0x7c36c82b70dbe)) (q (w 0x8d61b382d2810f 0x1b6405480870dba 0xd4406f4087803e 0x13c43f686db05d2) (w 0x20c35342e98dda 0x14a414e8049071e 0xb7c175832b065a 0x12ec32585990796))) (q (q (w 0xccc1a2833f0682 0x172c2f984190a12 0xd4c2e886290b82 0x25843d6864112a6) (w 0x13c417486e70906 0x1ba436186d70dc2 0x1b6c00f86d90dda 0xbdc04f40838fda)) (q (w 0xd741438642813f 0x130441f85890b4a 0x1064284833f0682 0x254c2e886290be6) (w 0x1b9c27784830f5a 0x1fb404186dd013e 0x1b5c3708445010e 0x1ba4251801f0db2)))) (q (q (q (w 0x20e36f80a90dda 0x126c0c381530399 0x15cc37388270906 0xcfc1a085990b9e) (w 0x10642748333068a 0x174430086170b96 0x239c3d686410982 0x1b5c37084f10ff6)) (q (w 0x1174265801f0db2 0xfe2043c6e90dca 0xf6c1498295017e 0xd9c17b80990f96) (w 0x12c425d88e68133 0x264373842f09de 0x1b6404386dd06ce 0x1b7c05486ed003e))) (q (q (w 0x61c24d40878106 0x5444a8812b0a1e 0xcfc1a0844b0b26 0x12c420c84e90846) (w 0x180430b86290bd2 0xd4c25d84c30ba2 0x239c3d6863d06a2 0x1b5c37084f101be)) (q (w 0x1b9422e84cb0d86 0xa742da40998dd2 0x27e199833f0656 0x13042e885c10832) (w 0x1ba447387ad0c82 0x1b7417b86e50996 0x25ca05fc01f0db2 0x1e9c28084c1013e))))) (q (q (q (q (w 0x17442ea882d0f2a 0x1b7417b845d0996 0x16441b683da813f 0x2fc27986d5013e) (w 0x128c00f86d905ee 0x27e36e86e50dd2 0x13a40c381530a55 0xcfc1a085990936)) (q (w 0x130c26086010c2e 0x239c3d6882712e6 0x27c37384ef0906 0x117404386db0132) (w 0x1bb404186e50996 0x1b7c36186d70dc2 0xe62041c6e90152 0xe5a043c36b0126))) (q (q (w 0x1b6436d836b1292 0x20c1cf80a9003e 0xdb406483da8133 0x132c2cb86e4813f) (w 0x7c2df86d8817f 0x26206fc883073e 0x26636f8083074e 0x2c36e80e90115)) (q (w 0xa74155877d001e 0x16740a7811f089a 0x192c2c9854f0256 0xd1419f81870986) (w 0x126424d8509082e 0x18a42a385cb0bd2 0x190431e88270c02 0x1b9c27784830f5a)))) (q (q (q (w 0x1b5c37086ed0132 0xebc1d383b30d86 0x220c1db8669017e 0x117400f86d9073e) (w 0x2a404180df0dca 0xcaa007c6e90dbe 0x1f410c408385e6 0x26608986888117)) (q (w 0x932054c4bb0969 0x244420f40bf83e6 0x251446f40df8932 0x190c2f9852f08e2) (w 0x133c21289530a3a 0x13b400f86d70dc2 0xa1e37386e90906 0x16f41c7862b10f5))) (q (q (w 0x8c07342e98c7a 0x8e0b680b108e6 0x20fc2c6878905d1 0xf9c20883410b32) (w 0xe9c20f416d87d2 0xbae245893685d3 0xfac34483dd1309 0x3c37683df0dba)) (q (w 0x164448542f38dbe 0x163415686d50716 0x5b441f80010046 0x1b5c370841f0682) (w 0xfa41f383dd0d86 0x1b7c00783df0dba 0x1eb42e88483003e 0x17cc32085c10a8e)))))) (q (q (q (q (q (w 0x1b9c143888312a6 0xbcc36d84d1013a 0xf7400f86d90dd2 0xf7c36e83e907ce) (w 0x1bac27686df001e 0xd444ba40018dda 0x17441d3890e8047 0x134427686e90f5a)) (q (w 0x444079838c82db 0x190432585c10092 0x13b400f86d902da 0x1b6c26886dd0176) (w 0x2ec1eb835105e6 0x435386dd07ba 0xf7c1f586890dd6 0x220c36f86ed001e))) (q (q (w 0x25d2000c6df05e6 0xfac34480f386da 0xf7c36e800107ba 0x636f86ed001e) (w 0x44603a806d1279 0x5b622982d90459 0xa6a156c5a9083d 0x244424f42d9862e)) (q (w 0xa0a179c345121e 0xadc11743bd849e 0xa74011838a845f 0x180424c845b08a6) (w 0x120c32087ad0b82 0x132411786e90db6 0x1a2400084150826 0x27437384ed07d6)))) (q (q (q (w 0x3c1ef86dd07ba 0x8e00f86d90dbe 0x8c117c2870dc9 0xf9c1ee809d0866) (w 0x3c1ef86dd07d2 0x1bac00f86d90dbe 0x1b6c4bb838a8047 0x114c499829d064e)) (q (w 0x1704300849908b6 0x120c26486410f5a 0x1ba404e86e70866 0x420a841307ba) (w 0x1b7c00783df0dba 0x1bac276801f0db2 0x27411786ed0046 0xf9c1ee801f0db2))) (q (q (w 0x1bb41ef86dd07d2 0x3cc37586df001e 0x1b741ee83eb0d12 0x1b7c00786ed07be) (w 0x3e1ab838c8003 0x240a00fc3570715 0x4743444023816e 0xfac402841a845f)) (q (w 0xd141d2890e850f 0xf2e1f5825a874b 0x96e1f5810d04b5 0x12aa1fcc45d0f31) (w 0x178c2ba842703be 0x112a0efc52b0a4a 0x1ec441d44138846 0x922245c519097a))))) (q (q (q (q (w 0x145406083d70c3a 0x13044a845738a32 0x119c0ef45758986 0x1e9c12c825704aa) (w 0x12f441d831d09c6 0x174444885190a2a 0x17543ca85d3106a 0x16240fb880683bf)) (q (w 0x1194241883f12a2 0x1e9c28583e707d2 0x12f428684e709c6 0x174444885190a2a) (w 0x17543ca85d3106a 0x119c11084e884b3 0x119424f45898a32 0x894147458d8682))) (q (q (w 0x165e216822c8b23 0xda41ce832907b5 0x169642c84188b3b 0x20ca2d4c1fb0255) (w 0xe641ce839f053a 0x5e412645b587fe 0x173e0e981be8b93 0x1876232846712a1)) (q (w 0x14a2315c4ef11c9 0x13fc1dd46438162 0x2ce05985268777 0x12c23bec3e1111d) (w 0x2172258c38106ee 0x21823c4c01f06ae 0x13419747998102 0x1e8e18682fc8f3b)))) (q (q (q (w 0x17523d8c8570645 0x4c087841f0592 0xb2627b84748027 0x11d627487bd0899) (w 0x36606c806701b5 0x18c0b182dd1275 0x14043ca87a682c7 0x144c20c89730baa)) (q (w 0x137428447bd88ba 0x146428a852c8fe7 0x20160a281ba8a5b 0x201e1258073048d) (w 0x1652007c4d1001d 0x101c0734821815e 0xc1424c4827815a 0x17b42d88335063e))) (q (q (w 0x1d52182c78b0c02 0x13cc27686f703de 0x14340b288fe863f 0x4442a9433588fa) (w 0x434342483b9182 0xe743ff88c890af 0x217603683da8fff 0x1fbc14d835f0ffe)) (q (w 0x218643985531182 0xc9c1cb878511e1 0xd7c46087ff10c2 0x1fbc2a988730536) (w 0xc9e46083470692 0x22ac3df840f0c6d 0xd1e22e8517084a 0x154c1cc885d0fdd))))))) (q (q (q (q (q (q (w 0x21cc3f7829b11ba 0xd7e1e987ee8693 0x12e4438825511a1 0x1fbc06480730d52) (w 0x18aa207c46b014e 0x18de12a85951166 0x11ac241842f081d 0x12ec2e3440f90da)) (q (w 0x1aa425a8255047a 0x10c40b280c900e6 0x103c46783f508fa 0xc6434283db014e) (w 0x23341af83dd07e6 0x146c36083490f26 0x207c3f788730a26 0x154c46083270d7a))) (q (q (w 0xc64158832a8633 0xc6619388c10aa6 0x12ec2be86290b09 0x10c40b284b5047a) (w 0xda418c432788fa 0x6ca18cc5530fde 0x24c2a943498272 0x154c2c2c39d081f)) (q (w 0xd1e1a386be8b8f 0x1b0424180730972 0x103c1cc479386d2 0x1e4c48983468fff) (w 0xac4436842f0536 0x154c439829d056e 0x23043f782f10d66 0x233c35e86c10906)))) (q (q (q (w 0x161218cc3191186 0xc643f7855306d2 0xd14426862a8633 0x86c3c588a6868f) (w 0xd1c35e45858c52 0x1b0406486a904aa 0x1a1408683dd119e 0x23042e382b107e6)) (q (w 0x1acc43987ef0aa6 0xd7c1ed83190c92 0x154c3ff87ef073e 0xd7e1bf87fe868f) (w 0x21cc15882f10536 0x154c2e387ef068e 0x1e4c35e43479182 0x233c359834707ae))) (q (q (w 0x1fbc14e8445085e 0x12621a3c5530b8e 0x22ac22e84a9112a 0xd22254c5130a2e) (w 0x120c25443498ade 0x1afc43886bd068a 0x233c1a3835106ce 0x192435987ef0aa6)) (q (w 0x154a18cc6c10632 0xe5a1a3c7ef06d2 0x12a63e589150f0a 0xa6c4cc832708f1) (w 0xe64354837f04aa 0x1a1403680c900e6 0x29c25482b107e6 0x230c1a387cb07b6))))) (q (q (q (q (w 0x144c28d86c10632 0x1fbc460855310e6 0x112a18cc4450d66 0x10cc0b643278fa2) (w 0x1ae415b88731186 0x154c1b388c10632 0x269c1cb43478fde 0x103e207893c872f)) (q (w 0x1ae415b8397068e 0xd1e46085530632 0xe5c3c2836907a9 0xadc40f87ef10e6) (w 0xd1c41d88c10aa6 0x154a18cc3190d72 0xcd21a3c8c1081e 0x12d412a842f0976))) (q (q (w 0x32403986f70972 0x1d5c1ee83f30d2a 0xc3c4cc83d3014e 0x21cc289851b05e2) (w 0xac41a383190802 0x1fbc2a988c10b8e 0x14d44a388e8866b 0xcd414d87ef1186)) (q (w 0x154c46085c70562 0x183431f439790e6 0xa6c1cb842f0962 0xac41a38873066a) (w 0xcd62a988c10b8e 0xe641bfc37f07ad 0x154a1cbc06f00e6 0x238c3a9435f86be)))) (q (q (q (w 0x4e4227878b0c2e 0x145c10a821b043a 0xf5c0368399073e 0xa743f7839706be) (w 0xcd443883190802 0x154c2e3834710da 0x14d44a383da86bf 0x154c3f7835f1186)) (q (w 0xfd43e5435f9182 0x1614315439785e2 0x1cc37b82550ea6 0xfcc34a806d0192) (w 0x145c1ed83d307ba 0x21c44678757053a 0xd7c14d82f1072e 0x21cc2a985c70562))) (q (q (w 0x1fbc21883190802 0xd1c43683351182 0x5942b781b08563 0x23ac0b588d685e3) (w 0xcd63bf87528633 0x154c3f783690561 0x22741b488c68563 0xac40d2842b009a)) (q (w 0xa6e1bf829a868f 0x23ac0b281c10f3d 0x21542f9860108e6 0xcf424183210b56) (w 0xa6c17a87210ea6 0xaec457834705be 0xe741cc829d059a 0x22740488369018a)))))) (q (q (q (q (q (w 0x11c026842b0caa 0x6942898033104a 0x3ea17ac74d0562 0x1bc1244321818a) (w 0xf641bc8314868f 0xac218ac2cb07b6 0xbd41588321011e 0x23d43d1832e8643)) (q (w 0xcbc3e7839a86bf 0x1cc401821486f3 0xac417a837f81f6 0xe5e039821a85eb) (w 0xc843f4809505e9 0x24442842f58562 0xe6416682ba8643 0xd9c25c42bb873a))) (q (q (w 0xc3c166829a87ab 0xfce1b4839d0732 0x103e44e80c50561 0xfca14dc30f0535) (w 0x25444e871d081e 0xff41ff87150562 0x52410c43f385ea 0x12a604780fa8857)) (q (w 0x31415883f3009a 0x1341bf45358562 0x1ca404a83f30562 0xbd41fe83fb0a6a) (w 0x44407a42f58562 0x1fa444e82b10122 0xac404a88fa86ff 0xdfe1bf87e905ea)))) (q (q (q (w 0x8e21f9c16b035d 0x11e229ac1b10afe 0x3d22a9c47f135a 0xc5419640918122) (w 0x241415843158662 0x9fc10c433186fe 0xac408c877e86ff 0x23e22bfc2f50662)) (q (w 0xac407682f50222 0x103415545858662 0x15bc0d7440d850a 0x19541fd86528b8f) (w 0x1b7c1fd86dc8e43 0x10fc499875a8f0b 0xbd43c2443f887a 0xac42c287f48f0b))) (q (q (w 0x23b41bc893c8b0b 0xfec3a24379856e 0xfec3a347938ea6 0x10d445043fb8eaa) (w 0xffc3a6428b8516 0x103c07d47a38e3a 0xaa207c5850562 0x1a7a001c0030a72)) (q (w 0x141c11c402b84aa 0xac404a840e8a73 0x3c41b482ba881f 0x227420783310562) (w 0x1f2e25e84e48b0b 0xe741cc82b50535 0x144c28d85348537 0x1e8c1b4829a8a6b))))) (q (q (q (q (w 0x3c42c2889d01de 0xa6e19882b1081e 0xda63c281c70f25 0x103c19880f106fd) (w 0x9fc10a437f8562 0x24f43c9c0770b0b 0x103c14d833101e2 0x154c46d47a38562)) (q (w 0x4e428b844f084a 0xfec21881ed11b2 0xe74194829d03e2 0xbd43d188f700ee) (w 0xcc415880f106fe 0x6ca194c40f0536 0xca42f7856f06d2 0xcc28d87850e42))) (q (q (w 0xa6c1bf81390092 0xa6c2ce82b1081e 0xac420780ef01e2 0xbd4414429b8662) (w 0xbc42ee42f58536 0xd3c18b842108fa 0x1ccc45d832d0f0e 0x19c412a83eb1046)) (q (w 0x146c08981170d22 0x22e419880fd0562 0x71c02a83fd0536 0x212439c834505ea) (w 0x12a2178c3fd0536 0x1fa415882f1018e 0x1e4c1ed42f18536 0x86c0f686f28653)))) (q (q (q (w 0x6cc0d8813902d6 0x1804475873886d3 0xbdc39983690aca 0x3bc0e3851b0652) (w 0xac41a282f101e2 0xa6c3f488b90662 0xc52178c3fd05ea 0x19421b4c8b91176)) (q (w 0xcc415882f10232 0x12a2178c3fd0536 0x31415882f10066 0xbc614d82b10fd2) (w 0xda614d83690fd1 0x44c34a82550ead 0xdfe17883310562 0xcc407780f10651))) (q (q (w 0x3be158829b0fd2 0xcb43c3888905b1 0xbc43a6829b1172 0x1d4445d847d01de) (w 0xbd414d816502d6 0xbc419882b10232 0xcc4078858485b3 0x8f405384a90562)) (q (w 0x6c40ed8567102a 0xbd4289851b0a6a 0xbc4158837f0afe 0x31418a40f185b2) (w 0x1d3414d87e91172 0x3c401982b105e2 0x8e409c89b481e3 0xca62b78533035e)))))))) (q (q (q (q (q (q (q (w 0x9fc24184730bf6 0xcc4289851b0eae 0xb641bf857f05ea 0x3c417b875105be) (w 0xbc414d88b90fd2 0xb66037821281e3 0x2264285437f8432 0xf5c038898c87f7)) (q (w 0x3c442482b1018e 0x3ea207c29b0fd2 0x594019824d041e 0x108609c81af0366) (w 0x1d4445d80ef06d1 0xf743a687570c56 0xdfc2108567106a 0x21243f480c7081e))) (q (q (w 0xbc42bf829b01e2 0x3be28d82b105ea 0x93c178c1ed0491 0x212415880c701de) (w 0x3be14d87e901e2 0x3bc0f682730491 0x212415880c70662 0x3be14d87e901e2)) (q (w 0xa6c39a83fd0ea5 0x1c425a40ef81de 0x9ce09c81ae81e3 0x50214dc4830a15) (w 0x12aa158c5230aae 0xc4423f42f5884a 0x114324431188f6 0xec3274331807e)))) (q (q (q (w 0xc92198c3310d5a 0xcf424f4369854a 0x37e19c80de87fb 0x107a207c04510f5) (w 0x1aba210c3390f62 0x2ac34744a981ee 0x1a7a289c6f10d5a 0x145e38086bd0156)) (q (w 0xc8a291c3eb0835 0x23542ae45358672 0xf844c883ce8aa7 0xc8a2bfc51b0a2a) (w 0x146c28a83cf0bb6 0x16761ab888e8b0b 0x13922edc6b7026d 0xfec27245ef914a))) (q (q (w 0x120c22e85190a2a 0x12cc31f85ea8e43 0xb9419d857e8f0b 0x1e842734793815e) (w 0x1e8e026814a8f43 0x1dc1ed47b181f2 0x1f463c5844a8f9f 0x1fa619d83450e45)) (q (w 0x1fbe1ef83e10d45 0x26723ffc0c30ded 0x113c1ab835308c2 0x216c2f483cd089a) (w 0xc9417085ab0b5a 0x146c28c85150b0a 0x25440142e1854a 0x1b7c13587fe86a7))))) (q (q (q (q (w 0xaec0a480508b0b 0x16b649e87a28b57 0x215419283390e01 0x228c1f0841b0ba2) (w 0xcc28d868b0dea 0x21544ca83248f47 0x1b641f0841b0ba2 0x1e8c13586dd0d12)) (q (w 0x19a23d1c0330a36 0x1a2a401c6890216 0x9ac411c66b0216 0x1541cf87a31006) (w 0x31405b80dd0b0a 0x16ac115829d0732 0x5642d682bb0292 0xe74039821b06a6))) (q (q (w 0x1df20acc09500ea 0xedc33143538a2a 0x16ae1db86728b0b 0x2540a488ef0575) (w 0x1df613f80f48b5b 0x20ca0acc159012a 0x17123d1c51b0676 0x1ba4414c10f068a)) (q (w 0x19a432586e50dbe 0x14ac2f1835c9067 0x24606180909077 0x1d220acc15904fe) (w 0x1fbe3f7869307d6 0x197a424c4bd0ee5 0x1e82426c661097a 0x2212428c51b0a32)))) (q (q (q (w 0x22ac42847ef8fde 0x1a1435f83b70216 0xedc08783a490c3 0x21c62f9892c90db) (w 0x1822439c4cb0f59 0x61c0a981fb060e 0x126c28585090932 0x220e22586b88c13)) (q (w 0xd2e1a582930699 0x126a1a6c3390839 0x5943cf488588ba 0x222624189568f3f) (w 0x1ac244cc16b08e1 0x1e1410a489d87be 0x228e279851c9143 0x80c4bd80710429))) (q (q (w 0x1adc2e184c50402 0xdec2634201885a 0x1dc25982010407 0x10b40f884b9085a) (w 0xdee17b832c8403 0xb4403085d900b9 0x12c0cb44c58526 0x10943e3851c8b87)) (q (w 0x8ac05145d989ea 0x22961d6866a8f8f 0x229e1d383ad0ce9 0x22be39583b70ce1) (w 0xe5e04783971205 0x1262457c8a7115d 0x202c28548b38c02 0xa9e153844a9017)))))) (q (q (q (q (q (w 0x264a45cc159115d 0xedc35948bb812a 0x22ec45748c18cca 0x23041cf88b91177) (w 0x19c07a48b984da 0xe7c08b80890f8e 0x2344c940679172 0x1acc1d386af0f8f)) (q (w 0x9b445c822b00ce 0x9942ed4067873e 0xae435d48b984ce 0xcec3d981b10646) (w 0x1a9c32486ad0662 0x1afa15cc86301de 0x132c26486b90402 0xa4c17e87868f67))) (q (q (w 0xf3c408885285fb 0x23d419782df0666 0x4da408c403009a 0x51621e842f028a) (w 0x230e1ee83d70fdd 0xe6c05282d1002d 0x2960bc8934802f 0xb463d388730c2d)) (q (w 0x21ce2cc80410a51 0x3a1ddc4070775 0x101c3f5400f8806 0xdc620283708fd7) (w 0x37a00fc4d1003d 0x49c14540df87fe 0xa2e27e8898824f 0x25ea202c5150a85)))) (q (q (q (w 0xa241ad454390ee 0xc7627a831c86b7 0x1e4a44cc3a91315 0xa4c3134793821a) (w 0x231e21c89508c4f 0x18723c4c4f70f11 0x10e42ba461d886e 0x4e1a180128873)) (q (w 0x20ca1a1c40b0f31 0x13dc1f2440b81de 0xca6135832887cb 0x7a2bac26d0fd5) (w 0xffc29a401f8806 0xd361ff834c8a6b 0x248a210c3ff0841 0xffc4b6479989da))) (q (q (w 0x1e26201878887ff 0x4a1afc04d06bd 0x13bc4444013876a 0x176626785d8876b) (w 0x131a164c4030591 0x40c351440384ba 0x1bec09b47eb8eae 0x18fc26384b29067)) (q (w 0x112622e84488c7f 0x1e8c3db80331161 0x62c40e47a38a32 0x1454057859c8317) (w 0x203420d459d80ce 0x146c28a82869113 0x46008813e850f 0x22c6393833b0cc1))))) (q (q (q (q (w 0x2326323833b0d1d 0x23360338255050d 0x8a4467c225026d 0x2356047891e91a3) (w 0xdc422785e30851 0x2154416878b1036 0x146420c845f0ba2 0x1dc15d444f8a36)) (q (w 0x235e0ac845f842a 0x1dba2c8c2290b21 0x85246cc727054a 0x14541e548db83fe) (w 0x108c25b43cb8a36 0xa943d148dd86a2 0x16761f0859c91bf 0x217a471c159042d))) (q (q (w 0x11a242fc51b0a32 0x10ca167c455059e 0x10f4468817503e2 0x86410d8229059e) (w 0x120c36044698376 0x239630b888b08e2 0x145425a84bb09ce 0x9b435e80670a32)) (q (w 0x116c14e886491cf 0x10cc47386ba91d3 0x176c16781750846 0x1c410e8229044a) (w 0x11a40378213011e 0x11a613681bb02ca 0x10bc0ba88d106fd 0x12e2473c1bb087a)))) (q (q (q (w 0x7c410d88ed80e2 0x239e23488e711df 0x1aec22e88e509d1 0x145435e86b910de) (w 0x874033826d0a32 0x2396152872a90df 0x23c10d80730ef9 0x594234817510de)) (q (w 0x1d323bec8e70376 0x1d6c02386571052 0x23442ed86790ec2 0x8ac11482250efa) (w 0x11a4136851b043a 0x1cd2234c37f037e 0x19c076809511be 0x1aca076c33b01fa))) (q (q (w 0x5d40d1477d8672 0x120c45c802d0d76 0x192408586c10d0a 0x120435987e5083e) (w 0x19c28d877d0932 0x1884406861f0a5e 0x52435c86bd08ba 0x8942ed822b0cca)) (q (w 0x21be13684690286 0x6f424181750d75 0x1f94324804b0d82 0x9b435e80670a36) (w 0x187c29784990d66 0x8ac3328621101a 0x1ab40a182250bb6 0x1af422e84e910de))))))) (q (q (q (q (q (w 0x19c23481490d72 0x17a46fc26d0a32 0x192402581bd0326 0x237c19986b30fca) (w 0x19942ed886f0d5a 0x50c28d822b044a 0x19c2748621101a 0x1ae435e845d0a32)) (q (w 0x21be13684690292 0x130421482c10b1d 0x14b424584190c56 0x1a141f5850f090a) (w 0x93c45c86b30d82 0x112c226886f0506 0x18843c58835101a 0x145427486170c32))) (q (q (w 0x4e4033851b0a32 0x117435a86ab0286 0x11a40a486b90d7a 0xc4c01842c184da) (w 0x12c0cb832d00be 0xce41a286ad0c92 0x2682245c6b30666 0x1434214815303fa)) (q (w 0x14bc41a844b093e 0x77c24184870f16 0x25cc2e885d70ba6 0x1a141f5848b0832) (w 0x93c45c86b30d82 0x1174160821d0506 0x1a9435a86bd0d72 0x9b428d85190a2a)))) (q (q (q (w 0x5240a1813900ce 0x7f44d142c188d2 0x17543ca87a704b2 0x10a646a813684b3) (w 0x240a245c45d0edd 0xb04296c08f042e 0xa9440082e08b1f 0x1c6439d87570fde)) (q (w 0x1d2c3a9874f0e56 0x31405b80330e1a 0x4e407a80f9014e 0x163c10681590f62) (w 0x11a40a181490582 0x1c8c1b4873485c3 0x119421c43698a36 0x139c2c482550a1e))) (q (q (w 0x19ec34d876f09d2 0x145438786cf0ed6 0xda2400c0670a32 0x20d43ca8801117e) (w 0x17442e985d510aa 0x2dc01987ef0832 0xb8407a80f9018a 0x8ac10681590f62)) (q (w 0x146c28c858f043a 0x11a40a4814300ce 0x146423a42e18582 0x200602387e08b1f) (w 0x1c8c3a9833b0cba 0x22fe472871890df 0xce41a288010c9d 0x21bc22e858f117e))))) (q (q (q (q (w 0x56410e813900ce 0x8340a481430f62 0xb0417084690a5a 0x1c7c19c874e9003) (w 0x8343d8880110de 0x50c16082e10a5a 0x1cea106c4690292 0x238c062872b003e)) (q (w 0x23c2e087551096 0x113410e85ed1212 0x1c643ce829d0b1e 0x1e343a78655067a) (w 0x52409c80670a32 0xccc106811908d2 0x3141f08652803f 0x23c406884b0836))) (q (q (w 0x1e7414e844d0bda 0xd14327864708ba 0x146400f87c10672 0x52409c80670a36) (w 0x46408980fd08d2 0x242200fc333041a 0x16740ba877711a2 0xaf439a874505fa)) (q (w 0x23c42588e3018a 0x1fa4026879d037a 0x1d8434f87530cba 0x11a40a48333003e) (w 0x83408c811301fa 0x204416f8520803f 0x1cd43a283e10afe 0x212c05388e3018a)))) (q (q (w 0xb060478515009a 0x16b439a82a5089d 0xf842bf835105be 0x19c3c980af06a6) (w 0x1dac38886d10272 0xcc1b440af8292 0x1d1406280fb11ae 0xb041a58723015e)) (q (w 0x11a40a4876b011e 0x46432e81130d3e 0x1d4c20f85d110aa 0x146c10680fd00ce) (w 0xaf803e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,188186834870868052836786192390),(7,12618090910408166268950),(8,1324097326197047335),(9,31435650401709160040439825),(11,534855083523247076908274466960),(15,6494042131297162747963),(17,10738720925),(21,702630268863225915),(28,100949106390483070995275783),(39,7674777888649368551568),(51,5973205051),(65,1058460275534569670),(67,16309223639),(69,12349390871),(72,118210050654367),(76,783714856519188508),(78,129207382008015),(79,133605361270971),(82,1103511113872875695),(84,133604757094517),(87,6494042131299243122747),(89,122407096840658888262115334),(95,133603213525146),(101,2941281),(106,1099011914909311157),(108,990895282853224588),(111,34156139369260888915304480),(113,7018015808646214971198820642381839),(118,26753938692190158145386749120483909649),(119,95),(120,134156727500951),(121,133605428519069),(136,127008023109787),(138,8486466158039662133329),(147,3652689537967054733318),(149,14905419600110310195234),(159,1324083581899038726),(160,1324114368224616454),(162,8634098642579275219111),(170,127243279689435022388150280),(172,118209916428351),(174,8523413693231168815209),(175,109413823348873),(177,70427603630808318149271692),(182,1040456873416532166),(183,2028384577127457100133599765872650),(184,10994736881380184383498),(193,133602609111139),(197,18112759891526742782501747786997104674),(203,103915594293390),(239,58654720899970234230488250732633145373),(240,4206308040108019122216),(256,1094503917570736158),(257,16443400372),(262,792729752422572091),(267,12349300886),(278,1040456873416392902),(279,783714855579664412),(282,1094501717742641359),(287,309520676712101922135804739615),(288,103915862737067),(300,17727301633068741747889992094337040849074371815615325920362530),(301,2535603292888472296341775027773457),(312,1842006886103498782),(313,11142585555746422120490),(323,309517654397539365418002808861),(325,13355929156955920621615),(327,810743601982406702),(328,14794739153262386675778),(333,114852565098911132782780476),(339,14056950466104225710118),(341,12027664488512367419398),(342,292188911957478237300654211104),(343,12027736550504451858438),(344,30830043550556201469165574),(348,454667425350373421740721181635997675683870),(349,1035946125889749142),(356,8377150211930747717907568852140119),(359,127008760987814),(360,36876517651834679495163966),(361,127008023134415),(362,8597223195222067519686),(364,12349390999),(371,302093036365578560659641483290),(372,12986944728738264907808),(373,71032730817082912136446126),(374,127008760471623),(375,12175328519691929477130),(376,12617998490),(377,279805884528897659532103385105),(378,916112505662633731796509712434),(380,14020088513050138345557),(381,8634067138824709456076),(382,1053962173465305230),(383,102816283861146),(386,108505261742999670383812678),(391,120410617782426),(392,129207784546474),(394,8412701699742960402574),(396,2535581007247054731934273276076046),(398,14020088509202183315548),(399,98414680301664),(400,120410952958111),(403,13614228608335196471334),(404,1072111689110117393406265516074),(408,927828394320977935),(410,95667176079409),(417,2393542236974530736983432948293646),(419,103366643630231),(420,15975632503058324643854),(422,12987016787981905813536),(428,1522266157846528083),(429,34458075595187426402336840),(430,194621209362531),(431,8634058125027579388063),(432,14020628946655629901916),(433,55917320694219118473838654),(440,103367400792108542938767439),(444,8523422700980246069390),(445,1058466322915647630),(446,1661895340628623422),(447,1507494),(450,13208904680354423029806),(459,11141382303),(464,129207784661199),(466,279807093454717274161278091281),(474,309520677302469803284835729470),(477,12765561280205473407007),(478,101166882226237),(484,3813816732415768103091356063246359810049040406),(485,309520072249178594676352221213),(490,1094498968963571890),(498,63145348290970495287153816260730904605),(504,2028478672963555933725056765018140),(505,91277847263391892245962790),(506,129207784677578),(508,4280153588489263906864),(509,13909408048608418037820),(510,13577312602188029493265),(511,302093037066712479041694851134),(513,134704403030203),(514,304559849242337851056201089046),(517,8486285983814104055854),(518,247614002861602096447494873094),(519,2474746153907446767222890132922390),(521,13208891138769618264102),(528,34155733468823776722681870),(531,194620672491619),(532,1026921881654329503),(533,127005942472854),(535,15705358563),(536,16242229475),(537,16242262243),(540,309520375071023889232731373602),(543,125908511481958),(548,13208400243661388660806),(559,1035946125621133462),(564,792729752825225275),(570,35667149065318037069430822),(580,13429788191944845393964),(581,126452159619177),(582,15906717900),(583,15906472108),(595,128657021952174),(596,7895927124159992872990),(600,133605831155925),(610,62871559107391442738356366),(611,16443408564),(649,7600896314770914394139),(651,837756402579406875),(654,1909593320134000702),(655,1751936541212622854),(657,106390084249006641569333277),(658,14315123789751604543522),(659,1823994135250550790),(660,1842008533760032774),(661,15089887040847405711394),(662,12349341855),(663,3481969),(664,302093036476403157883570077728),(665,3547451),(666,12322934001327489499150),(668,6368986137433000385474047752159274),(669,3514653),(670,3547421),(671,3383583),(673,133605831114962),(674,2482463),(675,3514655),(676,1711436585595797564),(677,14499591230488700059682),(678,14794739135668052885538),(679,14499591248083033849922),(680,129661131472797063147208712),(681,302093036365578560659641483306),(682,3186983),(685,3350823),(686,1945622117152964670),(687,302093037177474011576182390846),(688,129205167038618),(689,3350827),(690,3383599),(693,3481903),(695,3547439),(697,7505036313164029066113550463688767),(698,10551947470165694996494),(702,3383611),(706,702645111263797276),(707,13577366650333038248013),(708,13872460498570215497753),(709,16443482301),(710,1657386791789469744),(711,31435871735614797053886502),(712,101716503920686),(713,14942313105852063088706),(714,94905289007684416478355482),(715,8966176092744169619654),(716,15052993570294320398402),(717,27808651491856696322809878),(720,302083665936084429574922018841),(721,292183168932524154519998906393),(722,240188780772721987431569080334),(724,122105197404643204859756578),(725,981868288160776281),(727,3481935),(728,3514703),(729,3187027),(730,532377691032703401500782886926),(731,990912325216346257),(732,8670992145571644792974),(733,120960977617075),(734,3449175),(735,127008090284239),(736,3514711),(737,932349038459986065),(738,279805582297442751477300068377),(739,15975159617400802197542),(740,1058448728716075162),(741,3514715),(742,127558852821167),(743,96218408689806),(748,34760565381074805980643366),(749,810742502202261534),(751,129207783759947),(754,13208620922791976034402),(756,3449191),(757,16443408569),(759,302093037177474014874985496626),(760,15237560103419438186538),(761,3416427),(763,3481963),(767,15436767406),(771,1612350795918622790),(772,284383374490721734512147088713562060227569061898690594),(773,1711436585125765173),(774,118761685926067),(775,3416435),(776,3449203),(778,8633923006042501169326),(781,10551947470165694996502),(782,309519165997612314212440637474),(786,2535603293493525560509543353925680),(787,8486488679886492393677),(789,14020088508102268911676),(790,133604756594787),(795,309519165923766777377276010522),(796,12765709902292852490266),(797,309521886412797393246775394364),(798,1891578921624518718),(799,133605830852786),(800,1927607718643482686),(801,123615100291544634567647238),(912,309520072839559995418412023864),(958,711630868967972894),(959,783705507583754289),(960,12322934001327489499206),(961,1612353544764842019),(962,133605830893746),(963,113813011112078),(964,292188609283274450977964998682),(965,3383655),(966,126451421356128),(967,126454038577241),(968,10201464921),(970,3449209),(971,3088753),(972,4612203984067488104504),(973,119311240405144),(974,936862535235526815),(975,127005405601835),(976,292188911699210308370326552608),(977,216445174968247357691474318156616375205905),(978,292188911699210306170766426144),(979,1693417239149863000),(980,10588867999156090306592),(981,106691171848117653227094030),(982,1860053724232925246),(983,37783285731457754301284414),(985,129203220439070),(986,36876591452316825010290744),(987,292183168969494213759305252886),(988,1589837746590695486),(989,302093036476403155684546822176),(990,309522188459726303324369780816),(991,4280153588489935061062),(992,1035907085978312785),(993,5829819707767476854814),(994,3481959),(995,118761685713049),(996,1697924137647587390),(997,13872514558261908537400),(998,871547570905799729630734385232),(999,120410080698522),(1000,15237542086821637013542),(1001,11946762406),(1002,16308961433),(1003,3547423),(1004,133603213639830),(1005,3023151),(1006,133603280773290),(1007,6937099130071479023229522543820815),(1008,10738720910),(1009,12348448791),(1010,106389641527148872540037137),(1011,15436791927),(1012,113256207884305),(1013,85770228736031),(1014,117659422089262),(1015,14631010397),(1016,91277847263391892245962766),(1017,114852565098906734199275609),(1018,118208171557006),(1019,1094498968695120022),(1020,7505368051775523558423482646446162),(1021,37783285731457754703839264),(1022,1657386792527454249),(1023,87421577068602),(1025,6420169582762187407393),(1026,1040428282691272873),(1027,12617998506),(1028,87971601793177),(1029,13688047119723903418428),(1030,3514721),(1031,3383643),(1033,119859250683962),(1034,3416379),(1035,2580767),(1036,86322065391674),(1037,8296332500252484433236495423520791),(1038,2028448957264014187371642338213922),(1039,1040449725382910154),(1040,94905289007702009469853725),(1041,6862891440531216744481),(1042,716150962276384814),(1043,86441553689108172293513230),(1044,34155954870293303012827153),(1045,240186966941153587736965496854),(1046,3383639),(1047,14362312823),(1048,1616859344354918462),(1049,837768498281513018),(1050,3416445),(1051,14362271840),(1052,98967925784622),(1053,282281160255261575416230772770),(1054,963869287847886934),(1055,14315123807345938333762),(1056,98967590600828),(1057,117660227395642),(1058,117658348347422),(1059,13023680565607273906190),(1060,1089999761073676394),(1061,932341340804694166),(1062,133050571595792),(1063,1094504467595583658),(1064,35062427851554094177517600),(1065,12986944727638753280032),(1066,3383631),(1067,5829873742162616893457),(1068,13023824698389683552270),(1069,3416411),(1070,120410617757847),(1071,257522661258232982507863982102),(1072,4908734360287804470448744493727769),(1073,102266259619903),(1074,127558852591791),(1075,8929260079443331440723),(1076,13208400243661388431398),(1077,69519064159294926082064414),(1078,34156139337734039571472401),(1080,15385147569556775780426),(1081,16617053857906804222925970538349322246),(1082,981870487116439579),(1083,16309330130),(1084,232747236229651964539936358414),(1085,302093036365578545264599416846),(1086,12550840490),(1087,12550865046),(1088,12550865049),(1089,886434587192662727234748203038),(1090,1657386792527913008),(1091,129206173802669),(1092,15827743316089871466528),(1093,3383659),(1094,37783175123059703584325706),(1095,302086689431369227345535959066),(1096,3383667),(1097,3121515),(1098,3039601),(1099,1855547924642725944),(1100,35666890738839013051064345),(1101,120960977199261),(1102,8043492053604476100638),(1103,247613398103517356855681695750),(1104,133605830836374),(1105,15643401989336615862331),(1106,837753099548024890),(1107,10201276503),(1108,14020376745076497219692),(1109,86869271273502),(1110,1035945575932575886),(1111,14362542169),(1112,927820696397815889),(1113,1855545176132223056),(1114,129207783759915),(1115,1058466322848465038),(1116,851272699154243614),(1117,972878685253337177),(1118,13577312602189237444625),(1120,86871619870750),(1121,115459191160925),(1122,13577312602189237452817),(1123,2535581007851665260734022372622370),(1124,7600761199081552486428),(1125,12507342870528068485154),(1126,37782916796560885403615261),(1127,125356742115496),(1128,15302336684),(1129,2474721399035485505931348510326810),(1130,12349513887),(1131,8486470661086647599167),(1132,1035941172315086919),(1133,103916198338710),(1134,1099011911687364691),(1136,1657421977235587152),(1137,968361341462167615),(1140,127005337919559),(1141,13577366650333239574576),(1142,133605830836375),(1143,16309305510),(1144,120960977617047),(1145,13872483031963125874713),(1147,126455783997590),(1150,126455515447455),(1152,133603213492374),(1153,10738720922),(1154,14698152095),(1155,2535590908651601301738126032830498),(1156,16308961439),(1158,6937128844259199331200007646961686),(1159,106389641527148872540094481),(1162,1058466322915647686),(1163,10588867999156358807584),(1164,86441406115155582617075737),(1165,133605831098555),(1166,133056142303399),(1167,12349513878),(1168,133605092802710),(1170,302093036476403157884106948640),(1171,302093036365578545264599449622),(1172,15385147574505182036028),(1173,38094512531769952951723853362240288182028896788562),(1174,13356005721448725102666),(1175,109412682498185),(1176,124826092304153396034289690),(1179,1058470171944542412),(1180,86441664356061815668711446),(1181,515043509127709532471063355532),(1182,1040449725517127830),(1183,133603213639846),(1184,1058466873409659034),(1185,134156727894203),(1186,13577312604388663763017),(1190,13577312604388730871887),(1191,2535603293493636268002731140563004),(1193,1873564523115036734),(1194,2535603293492935206149089749368861),(1196,1715938536157069374),(1197,309521886412797393246775640126),(1198,56831352566439494956843066013801676870),(1199,111225787599529900205940815),(1201,16376553682),(1202,252563344724350999822212349958),(1203,127008760471591),(1204,16309305554),(1205,117659421843502),(1207,1010196854678518976518088622146),(1208,1927603868742148158),(1209,279807093712985205293582057552),(1212,8486475169637500305608),(1214,113652604378901927940456489),(1215,8486466158589753508040),(1216,14429913266),(1218,120960977658013),(1219,1035929081311772840),(1220,1035929081513132206),(1223,8966176092744169717970),(1227,133605831172274),(1229,282281160255261593010564563010),(1230,282282369181081207639739269186),(1231,8966153550553823953064),(1232,13097638680886774136866),(1233,282282369181081190045405478946),(1234,932332544577454225),(1240,1103511116020621519),(1241,106389641527148872808505361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s932943,get4 s932943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s932943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0609b88d111a9 0xaf414b82fd02ea 0x3ec47180c50286 0x52402681bd011e) (w 0xa5c16042e188d2 0xd7c186834f02ea 0x31445682e10f3a 0x6f404780fb11c6)) (q (w 0x11a40a48143009a 0x235a14bc20d0232 0xd542cc42c1811e 0x15443aa881b0716) (w 0x26c48485b10b82 0x217c10e85ed060a 0x1cac152858f089a 0x1d2c3a786750e32))) (q (q (w 0x14643c686cd0e1a 0x21a204dc0670a36 0x1e8c38f42e18a32 0xb8432c8867018a) (w 0x1e2c41685190716 0xbf628d841f0ba2 0x145412a84bd04b5 0x1dbc12dc0670a36)) (q (w 0x1c9a182c6590eda 0xa94327872504b6 0x46403382fd060a 0x2bc14b82c10136) (w 0x11a409c8149022e 0x96e00f820d01fa 0x96c17ec27f1211 0xb8c244425b841a)))) (q (q (q (w 0xd42fe84250646 0x2424093852b0e6e 0x87410f81890872 0xe4225849f0932) (w 0x117417085c5053e 0x1c5432885890f4e 0x1c2439686710e62 0x14bc3ca825b0d92)) (q (w 0x175c2ea88550f16 0xb0404d841f0ba2 0x4e4033851b0a32 0x45c07e84690292) (w 0x2bc00f820d0232 0x10e43514035852e 0x17443c582e1053e 0x107c15680df0442))) (q (q (w 0x1a3c34a845d0b8a 0x1a3434386630d36 0x7c0578297006a 0x146c28c8113022e) (w 0x11a40a4813900ce 0x1b0200fc20d01fa 0x13a414f81530872 0x14bc3ca82e1093e)) (q (w 0x17442eb85d50f16 0x146420f82ad01be 0x3f409c80670a36 0x1ae422e86a50d56) (w 0x8343be84690292 0x1acc136801f0d7a 0xd6136801f0d5a 0xccc324804b065d))))) (q (q (q (q (w 0x203420f890f0073 0x13a42c78621053a 0x19c136851b0a32 0xe204dc45d01fa) (w 0xb8420f890f053a 0x185c310878b101a 0xe6033826d0a36 0x121c2e882590fa1)) (q (w 0xfac466841b0906 0x19c28d851904aa 0x1f0c24f40af88ba 0x175c332852f023e) (w 0x2bc20d858902a6 0x19c28d803907d6 0x1ad435286ab01fa 0xe604d845d04da))) (q (q (w 0x37e24c82a10871 0x724241850704b1 0x14bc225849f0932 0xab42e885d70f16) (w 0x19941a287e50442 0x1a1408e811b0c92 0x19c28d85190072 0x1ad435286ab01fa)) (q (w 0x1b04359845d04da 0x52435c820d0272 0x9b400f86bd08d2 0x26c3594039806a) (w 0x1af435c80350072 0x4e40a4820d003e 0x1f8200fc26d08d2 0xd1436c864b0092)))) (q (q (q (w 0x106407e80358672 0x218c033851b0836 0x9ac00f86e90462 0x1a242db86dc8073) (w 0x26e1ee83eb07be 0x102c08980bb1011 0xf7c04d86890dba 0x203436f803907d6)) (q (w 0x111422e84e90c42 0x8c443180670a32 0x26e135801f0dd2 0xf7c344889b0db9) (w 0xa0a093c3dd07d6 0x12cc34482090226 0x10b4127825508aa 0x12f421c86eb0a1e))) (q (q (w 0x116c23384650976 0x20d43ca84e909ce 0x145401c85d30baa 0x1b0c37480670a32) (w 0x49c04d86e50dae 0x7c11888630dbe 0x162441d420d84d6 0x1754445879508e2)) (q (w 0x17a12dc5150ba2 0xce401686d90092 0x1f9420c864b0666 0x8ac2c8866904b6) (w 0x93c11982530506 0x146c18e862b0c16 0x120c37086c300ce 0x218c089826b0dd2)))))) (q (q (q (q (q (w 0x1062119c231003e 0x8cc319880d006a 0x1ba4033851b0226 0x7c1188863024e) (w 0x8ac296403584d6 0x233407e88030467 0x1b9c24180350d12 0x8c443186df041a)) (q (w 0x7c135809b0dd2 0xd6135801f0dda 0x4fa04dc17b08f5 0x4c09fc2a30aae) (w 0x121c21c80af0a96 0x2334110821f0796 0x1a24334864b04aa 0x3f408981170232))) (q (q (w 0x1b8436180670a36 0xd436f86ed0dae 0x1ba422e823110c6 0x112a057c26b003e) (w 0x9642a58385027e 0x1b0c03385190872 0x121c22e86d70dc2 0x14340fe85d10f16)) (q (w 0x120c01c85d3106a 0x2bc141824f0dd2 0x1b7c09385150dca 0x8c443186ed043a) (w 0x4fe01a826b003e 0x54c225858d1339 0x1434260813f02a2 0x1e2c29788350a92)))) (q (q (q (w 0xe42e885d70ba6 0x146428a84850906 0x1b7c09386d70dc2 0x117411888630dda) (w 0x2bc141824f0dd2 0x87400f826b0dca 0x6740184039806a 0x3dc02f831301a2)) (q (w 0x1b643258049065a 0x25cc1998339068a 0x117405782830072 0x1ba4033851b0dca) (w 0xd410e86df024e 0x7c11888630dda 0x4643f0403184d6 0x192c057c0490073))) (q (q (w 0x1b7c19c83450db2 0x88c14e801281a3 0x15c42bb8597039a 0x10e42a586eb057e) (w 0x138c0a981fd097a 0x120c24386e7093e 0x1b0c371851912e6 0x175c29786d70dc2)) (q (w 0x34420c85d50f2a 0x1bb409386e90062 0x218c01a86df0a36 0x19c00f826b0462) (w 0x95404c82828027 0x4c26f850d049e 0x34420c85d3106a 0x87437686df024e))))) (q (q (q (q (w 0x7c43186e9006a 0x9ac118851b0a2a 0x63c0bd401380ce 0xa04296401f909e) (w 0x4c118886304fa 0x7440e784288063 0x4c0e986490cae 0x1f8201ac26d0062)) (q (w 0x193c026803504f6 0xd1419c81d30c92 0xd6018801304da 0x23c07c827b0851) (w 0x73c0e888250e9a 0x4c1358655067a 0x4c0e980350062 0xcf438c40998062))) (q (q (w 0x894108413f8caa 0xd404c86b2839b 0x794109403584da 0x219422e86b88133) (w 0x175c297849f08b6 0x146c04686650fca 0x192401a81c100ce 0x9b4009803103a6)) (q (w 0x176c112891e841b 0x4c01881d1039e 0x2374225421184da 0x1804416878b071a) (w 0x1174106849f0d5e 0x52443586b9053a 0x854109807d0272 0x19c28d851903ce)))) (q (q (q (w 0x176c11280350382 0x4c01881d1039e 0x138a12cc26d0d66 0x1e541c6844b094a) (w 0x1804302882d0f16 0x1174106849f0d5e 0x52443586b9053a 0x19c28d85190272)) (q (w 0xd401880130382 0x89404c807d04da 0x1acc0e881cf0bb6 0x9b435f80310026) (w 0xfe435c40998422 0x96410984bb0292 0x704033809903ce 0x73c2ed8225006a))) (q (q (w 0x9b4009803103a2 0x11ec188848e806b 0x83622e876c8133 0x8460e781d1026d) (w 0x23c425808f042d 0x96624183a4842f 0x1d5439d800f0e55 0x8640dc80f884b7)) (q (w 0xc4009827d0502 0x12f439c426b806a 0x23c135427b8e6e 0x233c1bf4035806a) (w 0x5240e781d10ec2 0x9ae01a80310026 0x1d841088225042d 0x85e0098031006a))))))) (q (q (q (q (q (q (w 0x3ec07b80ed0ea5 0x9ac3b581d30cba 0x4c01882170e46 0x7940e640ed806a) (w 0x3b40dc808f026e 0xc43b081d1039e 0x1e22076c0350026 0x1ddc3a982a507c2)) (q (w 0x242439a87450d3e 0x146416080c5016e 0x1c8c135876b00ce 0x84411280a7042e) (w 0xc401a876101da 0x9b401a86bd0026 0xc61db88508027 0xd612f825d026d))) (q (q (w 0x1852033c06d0491 0x23410a40b784ba 0x3de0f7878481db 0x3ee31f8147085d) (w 0x21420e6c1ef127e 0xfac42840a98152 0xa9c2854217876e 0x146428a8483084a)) (q (w 0x267c0ab893e84d7 0xa5e21e88d084db 0xa8e3b284bd0ecd 0x10f409b42a7826e) (w 0xb060f18136857f 0xb863bc84bd0eed 0x117425588950935 0xb8e28c8515084a)))) (q (q (q (w 0x1afa182c18502dd 0x1174272430d9156 0x3243e782488623 0xc7606083d88627) (w 0x2202191c51b1365 0x4c354833d8456 0xcf4332434b8cca 0x92c13182c086a7)) (q (w 0x75c160424b849a 0x77c20d426383aa 0x6ac211888286bf 0x16340f784b30402) (w 0x1e2c29786bf08ca 0x175c0ef84bb0872 0xedc20d83cb0ba2 0x1a94355851b0a32))) (q (q (w 0x42c12786a70d6a 0x97c12e85db029a 0x1aa435e84830d76 0x201c35441ab8026) (w 0x1b412643698026 0x97c2ed8229042a 0x7b41b4838584ba 0xa1a1b4c0130d52)) (q (w 0x24c35783a90356 0x176c0858229042a 0x98412e825f0d0a 0x4c35481ed049e) (w 0x21841db80a88357 0x1a140858215043a 0x92405e807500da 0x1aa40f6834b0d66))))) (q (q (q (q (w 0xd2c35981ab0026 0x146428a85ee8153 0x176c12f88068357 0xd2e00986a9044a) (w 0x130c054852b12dd 0x119435986c10982 0x1aac27384e90b12 0x87428c86b50d4a)) (q (w 0x23040c086bd0cca 0x8ac00986a902e6 0x1ac418e86848717 0xf741ef83eb05be) (w 0x1b0424180a908e6 0x4c35485150d66 0xe2c30b888b0d7a 0x5940b981770d76))) (q (q (w 0x1aa411285db0696 0xeb4007431d8026 0xc76114831c8697 0x2a21c5c48305c5) (w 0x117413540a99186 0x66c23d426b897a 0x71c32443f98132 0x10a603682148817)) (q (w 0xc7400986a9048a 0x4c354824906d2 0x1b042ff80a8848b 0x9742ed8143028e) (w 0x9140c8824304c2 0x84c1b480130d52 0x4c35481ed063a 0x8640a382c08153)))) (q (q (q (w 0x25642a44243842a 0x27c358424589da 0x42c31f87fb08ee 0x91445786650d7e) (w 0x132c1f58981010a 0x2a407786b302fa 0x1b041308685049e 0x8540a386b90286)) (q (w 0x97c12e85db0452 0xccc192431d870a 0x8a418e821286d3 0xc7612f825d0bb6) (w 0xfac122c4c90489 0x7bc35f80ef0d66 0x1a1412780a9063a 0x201218ec6c104c2))) (q (q (w 0x130c095438583a2 0x1afc10086ba889f 0xe12234c4ed09de 0xeac271438582f2) (w 0x12aa244c8c70c3a 0x90a290c4ed1016 0x11540b0855185b2 0x19e409b4557828e)) (q (w 0x15fe25384b48ae3 0x18fa2c6c75d026d 0x165e114858f857e 0x1b522cec71d026d) (w 0x1a4a2d6c0010026 0x16de07385750156 0x4c27e816b11a5 0x13e427a86fe8b8b)))))) (q (q (q (q (q (w 0x43408586448bdb 0x1aa404086f2821b 0x41c32a45ef8cd6 0x15142ba4105820a) (w 0x4da2a2c0130362 0x1d6c09b45fd8e9a 0x1b5616f84728c2b 0x15722a2c03b0a89)) (q (w 0x1143d545c78b8e 0x4c451471d869a 0xb9e00982e68efb 0x246a3c4c4f30ead) (w 0x27c1b6824d08ee 0x5dc3ee424d8192 0x9d411285970f27 0x13c4126873a8f3b))) (q (q (w 0x1d542778751063e 0x1e2437b875709da 0x1e8e1c085ea8f13 0x1ec611580850431) (w 0x1f0e0f880f10429 0x123a078c06f01e1 0x11443c431b8636 0x34c01783f68f9f)) (q (w 0x170412d402f81ae 0x1f8613780a88fa3 0x6ea400c4830515 0x12d2401c2470412) (w 0x1dc306480583de 0x202609c82ce8c1b 0x202e05a803b01cd 0x1512408c4391251)))) (q (q (q (w 0x7344cf454582d6 0x1bcc07b81ef016e 0x1eb240dc1a50026 0x209622287e701de) (w 0x25fc14a85ff0a85 0x12644a683330e2a 0x1cac22281a508ba 0x1e144c4863e9097)) (q (w 0x1804425873490c3 0x13bc235881b104a 0x111421182df0e72 0x1cca412c4250e6e) (w 0x108c240846d08f2 0x189c49b446d85be 0x1cd419983390e2a 0x1f263e484e48c4f))) (q (q (w 0x7bc430484b89da 0x13b427987370de6 0x2ec48148618e72 0x1bcc05280d48177) (w 0x29627684f30e6e 0x35625e84c31345 0x626286850f0312 0x218e37981f30c7d)) (q (w 0x13b427980a50e6e 0xf9c2c940a58e72 0x11e417b872890cb 0x126c19f818a90cf) (w 0xd1c07a418b893e 0x1434260835a90d7 0x6bc36d435b848a 0x231c141815103a6))))) (q (q (q (q (w 0x7ec45783af023e 0x141c27282d1043a 0x1ebc0b2835b049e 0x1ca4328847b07be) (w 0x189c1a2848108da 0x127c24d8341067e 0x108c364872d0e12 0x1ce4395845d0e66)) (q (w 0x20d428e856b0a5e 0x1f9c31e879512a6 0xd6e39a80ef088a 0x2672283c33f0b0d) (w 0x13941d783b3097a 0x8e4379458789d2 0x231c14181f704c2 0x59445783b30236))) (q (q (w 0x1204282847b05a2 0x1ca434886270932 0x6241ef83eb07ce 0x14cc39984230d92) (w 0x7044a988350aba 0x141c2c38153043a 0x18f43ca851d0a5e 0x1174395873901de)) (q (w 0x1cb422287e70e6a 0x164a313c35b0e12 0x35416883af0766 0x189c0fd81870256) (w 0xd6c283858702a6 0x147431e852f0f2a 0x1f9c364872d0e12 0x3bc39a845d088a)))) (q (q (q (w 0x218206ac7390e56 0x111421180d5014a 0x67c40340d58e66 0xd6e0bc847b0132) (w 0xd1438a80af0ca1 0x2be395849f0672 0x189e25d894304f5 0x1e9c10e8881115d)) (q (w 0x117422287e709ca 0x1ca405d86908f5f 0x23f205dc3df07d6 0x2bc0e386510232) (w 0x189c3d7861f0a5e 0x11141ad86db0fc2 0x35400986f308ba 0x35621187330e6a))) (q (q (w 0x93c437c22b0505 0x22bc208811f0c56 0xed41a2865109d2 0x220e0e0872b01de) (w 0x6f419681650da9 0x129c25c432d8096 0x5ac37981f3094f 0xcb436d882508e6)) (q (w 0x1c54328849b0382 0xce41a2852f0bee 0x1cac1da851d0666 0x1ce4277848301de) (w 0x11ac22287e70846 0x117406a84250e6e 0x7ce0f9899688e7 0x1392239c4730e69)))))))) (q (q (q (q (q (q (q (w 0x11143f386d58c4e 0x18143ca80130de6 0x1ce4241845d0936 0x1c43ec48258e6a) (w 0x1bcc10e889b9236 0x1b5437948a38026 0xcb432846d58026 0xccc1a288ad8e2a)) (q (w 0x222c2978499129a 0x70436a86170c3e 0x1b6c22e88a3104a 0x1ce440d87350906) (w 0x1cdc23985150e56 0x1f9c06a846b084a 0x5c206ac4450846 0xf9c2cc40218042))) (q (q (w 0x59404c417187d2 0x840d944738302 0x3dc44d4021835e 0x20961ef87289037) (w 0x20f2432c3e910c9 0x206c39b489b83ce 0x23ba45fc4c91147 0x35439884230292)) (q (w 0x234e2f0835c919b 0xc1c1b984bd1335 0x18ac285849b058e 0xb1e277848311d6) (w 0xdce25e84c31075 0x524167812d0aad 0x6c4004814091ab 0x7a41244009835e)))) (q (q (q (w 0xd044cd4141817a 0x234e43288d283d3 0x235e00481670a55 0x9ea46ec967035d) (w 0x173422d84e5119a 0x237e06a87310846 0x238e2c3833f0941 0x13432881090d5d)) (q (w 0x13cc3d6404d8096 0x161a472c0ef0e72 0x1062471c8e3090a 0x239e43287f38fe6) (w 0xcb2477c2530a55 0x1c54328832d83a6 0x185c46f48f5868a 0x256a47cc8e511bf))) (q (q (w 0x59c23d83730902 0x21942ad800902ca 0x17842f1846508ce 0x1b24399842711c6) (w 0x185c3be856b0846 0x1cac27988e50c02 0x1cd4384872d01aa 0x23e436d873901de)) (q (w 0x5ac46e849a91f7 0x23e436d88fb0906 0x1cc4211877d0ad6 0x1ce439a80ef01aa) (w 0x128246ec8e50c02 0x142c43284df0682 0x13cc12984870a1e 0xb6616c842a8943))))) (q (q (q (q (w 0x1ff4295442b8292 0x59423d84810c16 0x1b6c1bf8139035e 0x12843be856b0856) (w 0x1ccc21385e10bc6 0x108c364872d0e12 0x1cac07780d50e62 0x18a430087350e72)) (q (w 0x128646e821d11ca 0x137c095886512b5 0x126c1a0825308ce 0x120c47582c70c16) (w 0x180431488dd0942 0x1cb438484f311ca 0x1cac07780d50d92 0x228a250c7350e72))) (q (q (w 0x3bc3d688dd89da 0x108c25086f30e72 0x256c242859291f3 0x1cdc27384ed075e) (w 0x1ce4432881b0c4e 0x238c23287090e5a 0x178447c86010c2e 0x108c3968709084e)) (q (w 0x1ce439580ef01aa 0x121625086f30e6a 0x1b6c0d78165100d 0x194422a8139065a) (w 0xd14127845b0e2a 0xb1c24d83330672 0x18a42b785f711d6 0x1eb42ae851d0c02)))) (q (q (q (w 0x1cb438484ef0906 0x3bc06a87310846 0x1bcc39a87390e56 0x8741bf42c78942) (w 0x6bc2398020865b 0x15ac46e851c8043 0x158c19681390042 0x12141ad85e30db6)) (q (w 0x1bcc1638733084e 0x3bc06a84230942 0x2436d40218e72 0x53404c88cd02ca) (w 0x1cc421182cf025a 0xd742f1855b0e6e 0xb1e06a80210992 0x4cc196c1f10c7d))) (q (q (w 0x6bc0b2809908e7 0xb1c09c81490db6 0x1cdc06a87310846 0xdfa163c0210992) (w 0x121622a82cf02c2 0x164c1d784c109d5 0x128624f85070682 0x219420c84910a11)) (q (w 0x128423284d909aa 0x20d43ca880d0c02 0x159c2b4856d0aca 0x3bc3968709058e) (w 0x144439a87390e56 0x84264835d0bc2 0x5ac00444a181aa 0x73446686f30db6)))))) (q (q (q (q (q (w 0xb3c097814d02c2 0x1cdc398842308aa 0x13241ae85e30ab6 0x136639980d50042) (w 0x250c48d887d0405 0x5940b586f30407 0x4e40a486db035e 0x354398842309b2)) (q (w 0x1ccc01084c90e6e 0x158e432850889b3 0x23ac24d834109aa 0x159c2b288350c02) (w 0x1c24399848309b2 0x1cd439c872b0e5a 0x13241ae85e10a22 0x219a26cc0d50042))) (q (q (w 0x11b443287150776 0xd0419c86af0902 0x180424f80af0936 0x159c2b284db10b6) (w 0x22fc16384a10de6 0x13241ae85e109b2 0x108c39687090042 0x1cd439c872b01aa)) (q (w 0x13b445186f28043 0x3bc21187ad11ca 0x7d419642c78e72 0x1b6c0e281c30a56) (w 0x1cdc1ae88cd0bc6 0x108c364872d0992 0xb1c010873501aa 0xcb62838586858f)))) (q (q (q (w 0x1cdc39481f30de5 0x256c27684f109e6 0x125c432841909ba 0x178419684650926) (w 0x108c3968709084e 0x1ce439580ef01aa 0x18042e880210e6a 0x1ce20f9c2c70c2e)) (q (w 0x237a196c7351106 0x47c43743bb858e 0x1ed428588af049e 0x70c0e383730ca2) (w 0xcb423383bb0db6 0x1cb40f984ef0906 0x1ce407780d50d92 0x185c01081c10e6a))) (q (q (w 0x21920f9c2c70c52 0x124c28684eb0766 0x7bc379860b04a2 0xdcc29581f50c7e) (w 0x178c36d81c50386 0x1cdc1ae88cd0bc2 0x1c240f985110992 0x35421186c90e5a)) (q (w 0x8439a87390e56 0x7ce16386290c2e 0x7cc10e842b0e61 0xecc271432d81aa) (w 0x62424983bb90ca 0x1bca0c4c4f30c16 0x87c33881891102 0x70c1b9852b03f6))))) (q (q (q (q (w 0x17842f1832d0db6 0x1b243968709084e 0x1cd439c872b01aa 0x87416386290c2e) (w 0x62601081f302a6 0xed44af833311e9 0x17dc39a84830e56 0x3bc39c84ef0a3a)) (q (w 0x21940c385a8865b 0x119426f895b0a16 0x1044271418782a6 0x1b6c0e1837312b6) (w 0x120c0c383b5065a 0x1cb4384818909de 0x1cac07780d50d92 0x185c30087350e72))) (q (q (w 0x7cc0a982c70c52 0x90423d41878042 0x120c08f87330506 0x18fc28586710902) (w 0x19440fa81fb043e 0x1b6c0e181c70a56 0x1cdc1ae88cd0bc6 0x61c28884c909ae)) (q (w 0x18a40f9821d02a6 0x1cd401081c1058e 0x108c364872d0e72 0x894121402181aa) (w 0x5dc2ab808f107a 0x1cc4211872f08f6 0x1f8400986f301aa 0x2ba0c3c0210db6)))) (q (q (q (w 0x146421186d50f2e 0x62601086db0fc2 0x139c19f83af0b25 0x18bc2978795093a) (w 0x119443285090c62 0x189c0c384810312 0x1cb4384835b0e56 0x1bcc28c85150846)) (q (w 0x178439980210026 0x22ba0c4c0d5084e 0x18bc3ca84e7067a 0x194408c80bb0a12) (w 0x146428a8189038e 0x61c24087e10e72 0xd6c36d86270e56 0x8400986f30e66))) (q (q (w 0xeec28441898846 0x180c30288350f2a 0x14543968709015e 0x109c2f087390a32) (w 0x61c24087e101aa 0xd6c36d86270e56 0x8400986f30e66 0x3f429640af8846)) (q (w 0x1424319880d0836 0x2bc23284e110ca 0x146c28a872d0e12 0x35421385e10e72) (w 0x1cac0c384810fc2 0x1ccc1ad86db0c4e 0x108c01080130de6 0x90a057c189043a))))))) (q (q (q (q (q (q (w 0x19c4141808904be 0x14ac328821f0232 0x7040e281c3038e 0x1f840c4821d015e) (w 0x109c1ad85e30db6 0x1b24397872d0e66 0x1bcc06a87310846 0x1bca057c0210026)) (q (w 0x26920c3c013067a 0x42c38a86910172 0x203424e841b0672 0x142431886330a5e) (w 0x21b432881190176 0x1f840c38671115e 0x1cbc46a86270db6 0x145406a87310846))) (q (q (w 0x8400986f30a36 0x1cac39c80af0906 0x106424b84e28313 0x18cc317880d0f2a) (w 0x22bc08c80bb0a12 0x1f840e381870ca2 0x62446a86270db6 0x1cbc05784830e56)) (q (w 0x145406a87310846 0x4c379851b0a32 0x8639a87390042 0x524167816105b1) (w 0x115439840af8b9a 0x2ee09c845b088e 0x80a06ac0c11281 0x200423886f302ca)))) (q (q (q (w 0x58624184ef0042 0x62629285550011 0xfac39480d50d21 0x194206ac3dd07be) (w 0xd1419781f38096 0x12c1bd42038666 0xce41a287150ca2 0x30434842418666)) (q (w 0x13242168736858f 0xcc19742d98fce 0xeee09c84510366 0x16e2223c8310895) (w 0x44225446d88a2 0x1a42008c45d0892 0xf7c1f5872901e6 0x17c430b44a187ba))) (q (q (w 0x13662fb847089af 0xce414e82030e29 0x14bc3e2849f0892 0x1cca101c45d0042) (w 0x29639c84ef014a 0x1cac07782030a39 0x13761ef841c89b7 0x29426d80af0e61)) (q (w 0x173c23681bc89bf 0xebc1b1446d8096 0xd8e0ee88c70856 0x12ac39586c90e12) (w 0x9ec07789530c1e 0x8439b873909da 0xe1401a880689c3 0x1194270403582f2))))) (q (q (q (q (w 0x1e5424f849d12fa 0xce428e863d0a5e 0x1cac077846d0e2a 0x10b439b84ed04f6) (w 0xd4379873909be 0x11941b143858e5e 0x127c24e897d0956 0x18f4297860f0f2a)) (q (w 0x19441a2851d12a6 0x13b401a86f3070a 0x1c24216873704f6 0x3bc01086c90e5e) (w 0xd8e26f87390e56 0xce41a285f71159 0x120c312851d0666 0x3bc1b1873309de))) (q (q (w 0x10621b1c7390e56 0x127430e83af07ce 0x1904297880d093e 0x10b439b84ed0a3a) (w 0x1ce407786c90e12 0x74c328834509be 0x73c41e81f50e56 0x18921c2c36303a2)) (q (w 0xd141c2873309de 0x3bc1b181d30ca2 0x20f21b1c7390e56 0x7440e7824703d6) (w 0x112c09c81bb04ee 0x90424f86010f16 0x13c4379872902f2 0x117410184db0efa)))) (q (q (q (w 0xd8c398842f0862 0x1cac077802109be 0x7cc38a41eb8e72 0x18044758339068a) (w 0x6fc0b284711116 0x7ce24180210376 0x7440e7889b0425 0xb6439981f304fa)) (q (w 0x13240a480af0e6e 0x1cac0f585110fce 0x5d446841eb8e72 0x76c0a482130376) (w 0x9ec4a9860f0956 0x13cc057842d0e6e 0x8439780350de6 0x7ac0e0873901de))) (q (q (w 0x80e294817083e7 0x14742fb879f08e1 0x7cc39984ef0906 0x70439c80ef0042) (w 0x22bc48741f383d6 0x13402586510f62 0xc92026c72b01de 0x1c5419c895f11d2)) (q (w 0x16c44068601009a 0x120c23885f91116 0xb640b280330e66 0x52405781bb037e) (w 0x3bc01081f30a22 0x7ac0e087390e56 0x1904406804c83e7 0x1f142258139037e)))))) (q (q (q (q (q (w 0x8422e80ef0a3a 0x7040f987310fce 0x177c29a404d83d6 0xcc0268715129a) (w 0x1f142258139037e 0x29428e852f0b5e 0x70439580ef0042 0x1cc422e87e703d6)) (q (w 0x156c00840a583e6 0x10e416883af0b32 0x13438a894d053e 0x141c224844b029e) (w 0x1c2428e852f0f8a 0x3bc01086c90e5a 0x7ac0d287390e56 0x7cc398845d0fce))) (q (q (w 0x5e406480be8023 0x13c427987290de6 0x1ce405284310022 0xdf4196401183e6) (w 0x1174008873309de 0x3bc0f987310fce 0x47c49740118e72 0x1944229805d00be)) (q (w 0x126c199834508b6 0x120409681a1093a 0x594019847b0132 0x121409c81af0366) (w 0x14bc2ae856f0e56 0x3bc00886db0a3a 0x8ac45784e6809b 0x106202ec213043a)))) (q (q (q (w 0x25f423288c7075e 0x14340fc849f093a 0x22dc199872907be 0x1cac36487090776) (w 0x20d428e852f0e72 0xcc2288641101a 0x76c02e81390366 0x254c30787370956)) (q (w 0x1e54216827b0042 0x3bc2ae856f0c7a 0x1aba052c0110db6 0xfc02286510072) (w 0x6cc01980a50e2a 0x12ac0ed805d0272 0x134216873704f6 0x183c2ae856f0042))) (q (q (w 0x1b6c31e879512a6 0x5ea01cc0ef0022 0x264008872f0aae 0x12a2026c2cf025a) (w 0x14c405380fd01c2 0x6d41ef86390066 0xb7c17b81650e52 0x1ce4395847908f6)) (q (w 0x254c42d855d0ade 0x38600886db01de 0x9ec1d0882512b5 0x182c29541a18e72) (w 0x1fcc06a81710de6 0x384240849908ca 0x1cac364872d0e12 0x20d428e852f0e72))))) (q (q (q (q (w 0x3bc320880d12a6 0x1284483850881ab 0x125419f83410342 0x1b24396870901aa) (w 0x254c41a87390e56 0x1b6c0e181c501de 0xb7403040d58022 0x114c116811905aa)) (q (w 0xcc022829d0d5e 0x1cac39785350f02 0x1264149815c81c3 0x11e40ca8481091e) (w 0xce407082df08fe 0x13409c80d50e2a 0x14742d7852f0e56 0xe40e3865101de))) (q (q (w 0x231a026c0110db6 0x138c0fb83af0766 0xd6206ac49309ca 0xf7c1f381f91196) (w 0x12ac06a895b0a16 0x10b439b827b0abe 0xe40e281c3009a 0x18f430788350f2a)) (q (w 0x1b24396870912a6 0x1ce439580ef0042 0x1bca01cc0110db6 0x206a026c42d1036) (w 0x13439b40e1885a 0x1ce401c84ed09e6 0x10341d782d08073 0x127c24d83410872)))) (q (q (q (w 0x10320aec45d0a0e 0x25120cac3af0766 0x103437981db0a72 0x9ec26086270966) (w 0x69c0ca82d10976 0x1b24396870902ba 0x1ce422e850701de 0x1b6c09d813d0e56)) (q (w 0xb7c29a41a18022 0x127c24081ad08f2 0x112c0d08339129a 0x14bc2d787c50892) (w 0x842ae851d0a66 0x4436d872b01de 0x1cc4008886108ba 0x127c19c815c8343))) (q (q (w 0x1f344a2415d88ba 0xb44260840d0682 0x7ec11c4195832a 0xebc0f788c70de6) (w 0xb44272805d01aa 0x6544a6829f0872 0x4f409d815d034e 0x141c224844b0272)) (q (w 0x14bc3e28795101a 0x147431e86410a66 0x1b2439687090aba 0x1ce439580ef0042) (w 0x35622e80110db6 0x10c404fc2f7013d 0x13cc37984f10e52 0x4e410e893e827b))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c3ca844b09ca 0xce424f86010c0a 0x84280813d0e2a 0x1bcc218873108ba) (w 0x1e7449f413d89e6 0x126a0aec13903de 0x4f6398845d027a 0x13cc37985010f5d)) (q (w 0x27c38a41958e72 0x180430b8195129a 0x1bcc0ae844b0f16 0x35427884f30e52) (w 0x1cc422e81a10862 0x1ce439580210072 0x18ac1f586908073 0x1ca204fc24f04c2))) (q (q (w 0x6561ef83eb058e 0x1bcc0b2809f100d 0x17dc41a880108e2 0x13bc241851d12a6) (w 0x1ce439580ef0042 0x8520d6c0110db6 0x5ec13181bf80ce 0x194405281d507f2)) (q (w 0x1cbc19c83450e2a 0x9f413b81c10e56 0x440d687330072 0x12140b2827283d7) (w 0x1ccc01c81c107f2 0x1b6c2ae856f035a 0x1aba0f9c0ef0022 0x4e40d98045011e)))) (q (q (q (w 0x12ac0ed805d042a 0x10b405287370e2a 0x119c232843903e6 0x1c240f5849f093a) (w 0x70439c80210d92 0x6b4399803904fa 0x1474297855d0ade 0x18f43ca89530c1e)) (q (w 0x29607780110db6 0x1cc40d080d50861 0x2960d68733014a 0x1cdc0d6804d0e65) (w 0x1ce405284f309da 0x574193813c809b 0x13439881a108ba 0x13b427987370de6))) (q (q (w 0x1ccc01c81c1014a 0x1ce43958021035a 0x1360bd80988073 0x132439b801108e6) (w 0x29601c82d9117e 0x5940b587dd0de5 0x2ec28581af049e 0x120c288849b09aa)) (q (w 0x18a430085fb0ade 0x29439981611116 0x1b6c01c84c90e6e 0xbe205dc7390022) (w 0x141c1a0859310ca 0x35631486010932 0x35424b846511cd 0x182c43140d58c52))))) (q (q (q (q (w 0x70c06a812b03ea 0x180431487fd0176 0x5842fc888b101a 0x3bc364872d0e12) (w 0x144400886db0e56 0x120c01c84c90e6e 0x2ee39c80a50e66 0x2428488650ab1)) (q (w 0x17ec445856f0c52 0x4f6241880102d6 0xacc3ee81931275 0x8ac13f827d0b2e) (w 0x24fc22b87d304ea 0xb7c438415d83de 0x11441dd832b0ace 0x1bcc0f780b702ba))) (q (q (w 0x135438a8651027a 0xd0419c834508b6 0x1ff4475849b0666 0x1cac010872d0e12) (w 0x1f9c28880110db6 0xe426487370996 0x1ce405287330906 0x27c3ee413d8176)) (q (w 0x200423886f302ca 0x1804301888b106a 0x1ce4241872b0042 0x354305812a82c3) (w 0x17e4445880d0c52 0x3560e184831002 0x165c3ee819302c5 0x57413a822b04fe)))) (q (q (q (w 0xd820aec1ef127e 0x222c2bf84a10c52 0x114419582df125a 0x126438a833302ba) (w 0x120c395802112be 0x1b6c39981610e72 0x19a0aec1ef016e 0x7bc49f890104ea)) (q (w 0x11c4449850882c7 0x97c3ee81650942 0x13540b18147107a 0x1bcc0f780b702ba) (w 0x7040e3865101aa 0x2ec0b087fd027a 0x1cdc05287330906 0xe428887e70992))) (q (q (w 0x1cac39c80110db6 0x1b24396870901de 0x1f62008c7350042 0x7bc3ce85c900da) (w 0xe401a84308073 0x23c3ec403586b6 0xf2a01cc1ef0f3a 0x44c43540a58216)) (q (w 0x2ee34882610172 0x22bc01c827b014a 0x1b6c3f081870ce2 0x4c379872f006a) (w 0x6ea01ac72b0022 0x18fc13b825f028a 0xe60f7887d0fba 0x27c28781950491)))))) (q (q (q (q (q (w 0x594238888b0c52 0x145401081ef0072 0x120c39580130de6 0x4439a80350e66) (w 0x1e5409c805c8073 0x1cc431781db04d6 0x9ec057850b0a42 0x8401c87370866)) (q (w 0x1ccc24185190a2a 0xe60088735006a 0x22bc05d810b050d 0x1b6c3f081870ce2) (w 0xd439984830072 0x4c379872b0e6a 0x234421440358022 0x1cbc123824902e6))) (q (q (w 0x93c00880130de6 0x1bcc0f68739006a 0x92201cc0110026 0x93c00986f30186) (w 0x1b6c3f08739006a 0xa0a02ec0110072 0x194410e82630232 0x203430b87e509ce)) (q (w 0x9ec25586131122 0x1740ed81ef0e6e 0x19c4457872b0e6a 0xe436d87e1030e) (w 0x1bcc39c8035049e 0x4c28a85190a36 0x8639780210022 0x1df201ac0b10a3d)))) (q (q (q (w 0xe6279848309b2 0x1a441f5833b0a61 0x27e432812a80bb 0x1372052c52f0ef9) (w 0xfac29840bb868a 0x4f6077872b068a 0xdd400382c5113d 0x107428683090036)) (q (w 0x33407380e50836 0x151c4068629019e 0x8ec2c1857d0a76 0x4c12a80ab07d6) (w 0x1ed2003c40109e6 0x142a00dc0ef115e 0x336279828b0306 0x396009816b0aa5))) (q (q (w 0x4ac21384bf0955 0x66c23e41458bc2 0x5ac11c415d831e 0x4c0f0823882c3) (w 0x60e264873682c7 0xdfa0c3c0450ae9 0x4e404541958286 0x6860da808b81d2)) (q (w 0xc2c00e818d0005 0x33c11e850f00fe 0x14f429988351272 0x4c2ee85d30fae) (w 0xe055825509e6 0x7635084bd0d45 0x33e27784f10e85 0x106a0c6c4ed0e8d))))) (q (q (q (q (w 0x13bc49241ad874e 0xa14144839083c3 0x7ce1e1840483d7 0x632116c3450ef1) (w 0x13b43b9418d89e2 0x2324174423989de 0xfac45882e8847b 0x19720d6c1ad047a)) (q (w 0x8f63f4864f0672 0x6343a484f70ef5 0xfac0ef8322831b 0xf601e887a8483) (w 0x107c1ef833b0e2d 0x1fec38b426b8836 0x20402280e884e7 0xc040218872850b))) (q (q (w 0xf341e7882706de 0x249442d82c50fae 0xf844a985310aba 0xe32056c4f7015a) (w 0x249449385c1078a 0x132405642898c82 0xa4e3b28136815b 0x1b6437583710dc9)) (q (w 0xf7c329429f8dba 0x227436042b38cc2 0x1f41a48218858b 0x1d22163c87b0aba) (w 0x51c1bf42d589e6 0xb7619982ac85b3 0xba621d843709c5 0x7ca17cc1db01d9)))) (q (q (q (w 0x20b41e441f3878e 0xc062ee85d10fae 0x7ce18081f30835 0x1c02180c3eb0d41) (w 0xb52184c77909e6 0x132439242d589fe 0x89c0f380ec8617 0xc8e0b285c6844f)) (q (w 0x1dc20c1c4cd0305 0x1dd2193c77909de 0x33e067874909f6 0x1b443af87111039) (w 0x1dd41ef8742865b 0xd601a80ea8693 0x17b438184fd0ee5 0xd6e02281b486b3))) (q (q (w 0x1ce21b0c4f50ee9 0x1ed202ec65100ba 0x40c2db4363874e 0x1c5c3588693008a) (w 0xc44380436f8dea 0x42432343118dfa 0x102c35e43718206 0xdf627986fe86eb)) (q (w 0x1c121c2c82706dd 0x1b021ddc4fd09de 0x5ac3b843c38fd6 0x15d436043c58e02) (w 0xfc18c43c78e0a 0x4fe38c8655027e 0xdc61b888570c91 0xf2637880450d51))))))) (q (q (q (q (q (q (w 0x1aa436083190d79 0xb5616a8812879f 0x24e21f0c441026d 0xe1434544018206) (w 0x1dea202c5b7070b 0x1c0a205c4f909e6 0x102c382840d89da 0x10a60848656884f)) (q (w 0xa2a080c1010d29 0xd1420c4437884a 0x1af41628649074e 0x10e635788450f72) (w 0x19cc33581870cc9 0xea40f944418cde 0x7ce1d480810512 0x198a144c3450f75))) (q (q (w 0x1a12224c1070206 0x115e22486650216 0x1ea2236c761026d 0x1daa239c2850672) (w 0x1142398343054a 0x11f61db866e8687 0x194a202c7e10809 0xac223fc64d030e)) (q (w 0x127c0d984670242 0x61c3a24121838e 0x1cfc09b42b18e02 0x11061db8440890b) (w 0x1912045c08b0365 0x107423e833b076e 0x43c323433b8836 0x1a0a086c10d0cc6)))) (q (q (q (w 0xf241c2448f876e 0xedc33543858d52 0x1a0c14286c08927 0x1aa4142866a892b) (w 0x133424a87ad09e6 0x12562ee87d70ba2 0x125e34783eb0e4d 0x107c20d83df1161)) (q (w 0x13cc040840e8933 0x1de41f5869e8943 0xcec1ef848e8953 0x39c35844998932) (w 0x113a259c0a70182 0x1fc36286ef0166 0x10ec07480e70aea 0x11f419c87908167))) (q (q (w 0x199220ec41b083a 0x191221dc109021e 0x113e21d8649020e 0x1cca25fc4cd0e51) (w 0x194a26cc6911042 0x6ca26dc717007e 0x1d1432984db038e 0x210c26684d889b7)) (q (w 0xb3a25fc4bf105e 0x42c34744d98412 0x13343d644dd8cde 0xce4266873489bf) (w 0x12fc2c1880d0832 0x13863f787e7109e 0x13ae33f810b0d3d 0x193c39188290e3d))))) (q (q (q (q (w 0x245c30d44f58cde 0x10c10144f787be 0x21ec27dc3410082 0x1c1c363871b0e46) (w 0x1bc404084fd89e6 0x1c0227fc7e10d5a 0xce43f086bd0942 0x128620f84cd09fe)) (q (w 0x1f8437884f309bd 0x174404b87e1092a 0xa0a250c4a1092b 0x13fe08e84df83aa) (w 0x18f449385bd1219 0xdf61dd837c8a03 0xf62288c0810a01 0x13cc1be82f71032))) (q (q (w 0xf74079451b8782 0x20427985008a43 0x1f8429086850d16 0x14861f584cd07ba) (w 0x18f443d85bd0fbd 0x103229cc0810a6b 0x88446b440d8816 0x176c3cc82d103ea)) (q (w 0xa0c0e081d51156 0x5c43248559023a 0x1af41a0834510ca 0x1aa434288b90d7e) (w 0x15bc35586a50d6a 0x1484206855d0a72 0xfac3f08333099a 0x243448c41718942)))) (q (q (q (w 0x20b42ee87d70102 0x1902290c41f0ba2 0x133429086a909e6 0x1f840b8841f101a) (w 0x146c345417187ba 0xfac1ee851109e6 0x12863f084a1099a 0x141426187fd013d)) (q (w 0x1eec1b1852f0682 0x13cc0c086bd0efa 0x1a9435a86a90bb6 0x89426684a10d56) (w 0x27e3f08171043a 0x5c624f861d0939 0x176c3be81f50a5e 0x7040ea86bd108a))) (q (q (w 0x22e435286ab0506 0x176c01680d88943 0xf741c384a1044a 0x192435488b907ce) (w 0x115c21d8107082a 0x27e04b809f01fa 0x125604f84950835 0x22dc250c37d1249)) (q (w 0x1744416838f053a 0x3a401984cd0836 0x17743eb87e10102 0x125624a809f0836) (w 0x1aa427984cd1249 0x125604f87e1092a 0x80409c83f30d75 0x6940f389870426)))))) (q (q (q (q (q (w 0x124427143f38fc2 0x124631e879512b6 0x120c31587fd11dd 0x257414e89150d76) (w 0x130c2cc883f0b66 0xd0424888ab0982 0x174420c8333067e 0x1ab429788350b7a)) (q (w 0x1df44a9863d0f5a 0x13cc42286bd07fe 0x1aac35286b50d52 0x1f8404f8495020e) (w 0x1de204fc3c1070e 0x1256083872708e6 0x146e3dd83330a69 0x14e41dd809d0ee9))) (q (q (w 0x148608385210666 0xbdc05380330629 0x1f5c3ba891901d2 0x106c49285dd0776) (w 0x133424a852107ba 0x1d9c36081070102 0x1d1204fc7e1013e 0x13dc38b431588e6)) (q (w 0x13ec3dd44f78de2 0x1c2c39e874510f6 0xb5426683df0d96 0x27c08380810fc2) (w 0x1d140e382588a43 0x9661ef82b30692 0x41c39284730eed 0x144c49345358752)))) (q (q (q (w 0x1c02289c7e1081e 0x1d22239c6f108e6 0x14860f989250a42 0x144649283dd0a21) (w 0x133408387e10a41 0x27e1d4809f05aa 0x14461d481070a21 0xd0e1d481070685)) (q (w 0x1674290c25f0f25 0x3844cf8343044a 0x7bc1264343834a 0x97c06482488a77) (w 0x14ec05b863f057e 0x3260d2809f03de 0x1fec067840f0e2d 0xea408384950686))) (q (q (w 0x1e744c343438102 0x146a29dc1ef01c2 0x3241a1853b019e 0xea408387e1034a) (w 0x32604f84cd0102 0x103c1d482730929 0x33e0408107031a 0x125429a84ed0a21)) (q (w 0xd843bd42738752 0xd0e28882398472 0xb04121825d00cd 0xc4a1b0c43d057e) (w 0xd8617b836104be 0x10c41b082750625 0x9cc1a182f70742 0x32404f84cd0fc2))))) (q (q (q (q (w 0xc4e28d80ce813f 0x1f84064809f031a 0x133404083a9020e 0x3261318986813f) (w 0x41c0f983150e2d 0x13cc23943158752 0xea408384950a22 0x8542ff885c86c3)) (q (w 0x12bc1fa443d8452 0x24521ecc3d907b6 0x168c415829d0666 0xb6421e83d9014e) (w 0x2041d4810705ee 0xdf43ba43d98452 0xf64288837d8776 0x13343f081a506c2))) (q (q (w 0x13ec3a24361813e 0x1d24365870b0e7a 0x7cc492887b0f76 0xb5404083a9020e) (w 0xd863f084cd06c2 0x146a1ddc2d90861 0x1f8413983a106b2 0x133404083a9020e)) (q (w 0x27c11483610776 0xf6416a831287b3 0xea408387e106c2 0xab2189c4cd0102) (w 0x1d1422e8295022a 0xc543a084bb0806 0x3c403381f308ee 0x73403680bf049a)))) (q (q (q (w 0x1f6449f81470c7e 0xe1c08387e103de 0x8a409784cd0752 0x33a05fc313013e) (w 0x51c2a840cf84e6 0x4b41d08431022b 0x4c611483430262 0x33c098818d0a35)) (q (w 0xea408387e1017e 0xc4c04f84cd0102 0x1fdc10783d4813f 0x21dc21682cf131e) (w 0x7c44c040bf86ce 0xa541c08978819f 0x1f8406780108263 0x12c41df41f3813e))) (q (q (w 0x4c609885ea849b 0x4c425a820b0575 0xbea105c3670263 0x258c2f582990706) (w 0x441b3820b017e 0x7ce04f87e103e6 0x82105c3390f75 0x1bc10c4273813e)) (q (w 0xbee11482d8852b 0xd9c17d80930575 0xc620f9c1f304e6 0x9ce01d8345038e) (w 0xc4e0a58295130d 0xc4c4b189b10bd5 0xf5218ac367017e 0x10bc2a187f700de)))))))) (q (q (q (q (q (w 0xd9c18a82d30633 0x1f0c4d884c6862b 0x4bc11482d30632 0x7cc0108367062a) (w 0x1cd20f9c09f034a 0x61c29f85d1069a 0x1ce4379871507be 0x186c1b742d38e52)) (q (w 0xc562ee87d7070a 0x210441983df0b35 0xc5420e4319890a 0xac218ac7e10fde) (w 0x1f5c0d9847f038e 0x13d420f85dd0ade 0xac63f08331047a 0x203c20280e306dd))) (q (q (w 0x10742ee85d10fae 0xb543f087ef062a 0x1634172831881c7 0x9aa172c4850b3a) (w 0x126415987490b56 0xedc447426b8676 0x210441983df016a 0xc6616a8107090a)) (q (w 0x9aa1a1c3c70e91 0xd363f083310f56 0xd86393847d09ed 0xa0c133826505c9) (w 0x4741b087cf0382 0x84c03e8139069a 0xdac16942e5842a 0xd8608381f3013e)))) (q (q (q (w 0x1f421682e50629 0x13fa172c2150972 0x11441ce436f84ce 0xdbc1a643858432) (w 0xad41264315862a 0x1f41ce8399070a 0xb940f38137062a 0xe04043424d90ee)) (q (w 0x9340f884b50bd6 0x7cc169809706c2 0xb42126c107013e 0x54c37e87010166) (w 0x136c0d982b1016a 0x4e422080e70686 0x177410c856f0fae 0xc54198826b00fa))) (q (q (w 0x38c18c836f0302 0xb5408380970fc2 0x4dc03e83148167 0x2cc1a888770576) (w 0x25c0d2898703ce 0x41c04f81f305a6 0xd8409840b3849a 0x7cc169824d0166)) (q (w 0x1162059c107013e 0xe0425b40e3872a 0x38e25780e28263 0xb4c0598229019d) (w 0x2ce0f9809f020e 0x106c15982590459 0x132c3e041f3883e 0x24c010424d883e))))) (q (q (q (w 0x5b41cd4259813e 0xadc21f84af04d7 0x7ca158c445127a 0xb6c1cd41f3876e) (w 0x106a0afc01902be 0x10b447b42b58fde 0xdac49e42d39142 0x7c445082d3085e)) (q (w 0x1f840d280110126 0x1bd2059c0b3013e 0xd240b0870507be 0x3ec3e942d385aa) (w 0x8942cb40fb825e 0xb6c4c0801085b7 0x2482172c1ef0a42 0xc56049890108a2))) (w 0x2dc008863f085e 0x2cc18cc1ef05ca 0x2ce04f87e1034a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,3936251684344410549295001518757129107036905488),(3,20771215915279992755492794126762762269),(4,747804643539526401888490962984),(7,12618090910408166268950),(8,14362001470),(9,516155),(11,534855083523247076908274466960),(13,64683139709085102060847160),(14,133051376902172),(15,73450951463264431780536494),(16,1753174),(17,10738720925),(21,702630268863225915),(23,539805937133561809179447034001),(24,35062427851540349812211737),(26,529526884736539489460436963280445837000710),(28,309520677302469799986300674090),(30,2474746153907446767214643728531473),(38,1058470169729679532),(39,7674777888649368551568),(46,291307628951210206546487232402258208997408),(51,103366643826839),(65,1058460275534569670),(67,16309223639),(69,50184158065617565081253314150703292430),(72,118210050654367),(76,129207784276138),(77,8707921672960638042284),(78,129207382008015),(79,47756148966514348936912921),(82,1661896989896065083),(84,10603716638),(86,1282428977981075426743574080069569570738003997),(87,15503999151),(89,73448073149616858637525017),(91,1053945129290055854),(93,871547570758171732196060299281),(95,8966176092743565762728),(100,569521333742904003533821247633),(101,2941281),(102,63145672633752686771464434882573721647),(103,16309215416),(104,783713753920839726),(106,93547249999300196087147365191208070012427030149529634),(108,990895282853224588),(111,4103507277155346735436572350755068410211926050),(112,133606435250363),(113,73450766905740706551480471),(114,302093036845338021764165681199),(118,118209849475225),(119,95),(120,16376553623),(121,133605428519069),(123,133605830910137),(125,133606367707305),(128,702614320642777105),(130,79167052046361),(134,702645114417979425),(136,127008023109787),(138,8523422685585539956905),(144,4103748196406289596038300943135022473692659718),(147,6420183078717662928942),(149,14905419600110310195234),(152,8966135552649935339698),(158,35559384490539993125642755218270822417),(159,34230541867963675491598873632262455343),(160,103366643851421),(162,4505254168279349408327588177830480876245680162),(170,127243279689435022388150280),(172,118209916428351),(174,129206173704365),(175,7932933209995349246089),(176,777463220856599546766528233519),(177,52174673570810147831698249649223974952),(182,1040456873416532166),(183,2028384577127457100133599765872650),(184,7464236253308889878523228207841314),(193,16242098295),(195,86441553765684210439553055),(196,411078048925834402188981232981037143097378),(197,33615797792288566055551687413644021402669643268130),(198,16242131067),(202,12349464745),(203,103915594293390),(208,50184158065617565081248807802296852494),(213,35063091988389440807960626),(214,871572053092650589607825170464),(223,103366643876018),(230,8966171564952333484201),(239,58654720899970234230488250732633145373),(240,2535593386648074919168861094264864),(244,18943791104790258640237320400450191426),(245,12618104422856248549398),(249,7139987602315543815389447670988825),(256,1094503917570736158),(257,2535548817784198423396313034997766),(261,2474746159650508637316763475230752),(262,1089997561312190569),(264,125356406612143),(267,309520072249066000835498188825),(275,133605092663449),(278,68176231145489),(279,783714855579664412),(281,10738720921),(282,1094501717742641359),(284,16242262139),(286,113259362132049),(287,309520676712101922135804739615),(288,20771520191048406059271748811107835921),(289,8523422685585539956886),(290,4612203984067756539964),(293,8412557564211637756058),(294,871579306204733829623159914528),(300,47758141228388956741296153),(301,103372086783084842814472214),(305,1026923531391606929),(309,8523422707028097286294),(310,8966153550553823977646),(312,1842006886103498782),(313,2535581007247681921232779333591057),(317,133055269216342),(322,5801001905668814834171443130130457),(323,309517654397539365418002808861),(324,2474746159650508637316762334134289),(325,13355929156955920621615),(327,810743601982406702),(328,14794739153262386675778),(329,1089970077414260850),(330,12349497510),(331,15235227820),(333,114852565098911132782780476),(335,6937183316949163745137512682283054),(337,16242221173),(339,1089970077414260853),(341,12027664488512367419398),(342,292188911957478237300654211104),(343,12027736550504451858438),(344,8966158069548157657238),(345,981863890114289680),(346,106393515609118379231346720),(348,454667425350373421740721181635997675683870),(349,1035946125889749142),(351,124806650757288),(352,1026923531391565992),(354,981871586695684126),(355,30574718649206971896302436375672905742),(356,8377150211930747717907568852140119),(359,127008760987814),(360,36876517651834679495163966),(361,52176945458203278260478730039332323375),(362,14631256187),(364,15503655081),(365,133603079372972),(366,517494604013080639262973165600),(368,16241303664),(369,2353044274388768789416092602089520),(370,1094503914617356350),(371,36876591353218939564212250),(372,206716105695320),(373,71032730817082912136446126),(374,127008760471623),(375,12175328519691929477130),(376,12617998490),(377,279805884528897659532103385105),(378,916112505662633731796509712434),(380,118209849270323),(381,1892521),(382,16308773023),(383,102816283861146),(384,8928926761944420720733),(386,2028392006581302911773276692037642),(388,12483256432),(389,133054732361806),(390,133051511119902),(391,120410617782426),(392,113647513383783458478178360),(393,126456186650792),(394,1094501718279512251),(396,1094477525465874494),(397,15906209933),(398,103916399476766),(399,98414680301664),(400,120410952958111),(401,423412370026953274053838102566),(403,15704481904),(404,1072111689110117393406265516074),(406,33853022344527157685223464),(408,927828394320977935),(410,95667176079409),(413,871572052945076637018148798496),(414,1532057),(419,103366643630231),(421,12618090910408098652182),(425,102814940643352),(428,133056611958907),(429,91276814245717167038578719),(430,194621209362531),(431,1393953123574321499650258188890588741789548573),(433,302093037177392944583396540472),(436,12323366345242449592334),(439,101166680875153),(440,711654512695975969),(441,309520374665155002056405483554),(442,711647909250457630),(444,8523422700980246069390),(445,1058466322915647630),(446,15704998011),(447,1507494),(450,8523418197380820304022),(453,2535588437306359771240219344781360),(459,11141382303),(464,129207784661199),(466,279807093454717274161278091281),(474,309520677302469803284835729470),(477,133056142180521),(478,101166882226237),(481,86871888592929),(482,1053944574902657067),(484,7600896314764337471503),(485,309520072249178594676352221213),(487,3772919407673342312013749144502286),(496,130304208896168),(498,63145348290970495287153816260730904605),(504,2028478672963555933725056765018140),(505,50183285922030906107206848787027189790),(508,129207784317098),(509,13909408048608418037820),(510,13577312602188029493265),(511,302093037066712479041694851134),(512,86441775194167088290963478),(517,16241352763),(518,133053390233723),(519,2474746153907446767222890132922390),(521,13208891138769618264102),(526,106393072869246211692658720),(528,34155733468823776722681870),(531,16241868923),(532,1031403486014873631),(533,15503655087),(535,15705358563),(536,16242229475),(537,16242262243),(539,109412029912708484048576559),(540,4422095179690761381741725519167518),(541,711652310518079505),(543,125908511481958),(547,302093036734698110611624542246),(548,702645111263338527),(551,711652313672720417),(555,711654513232846881),(559,1035946125621133462),(564,1040418383730794526),(566,98967590600816),(570,35667149065318037069430822),(574,927825092632322126),(580,4192710258115683596989374758854188121261932578),(581,126452159619177),(582,15906717900),(583,83571206004825),(584,20771662180299868307419825610569687102),(585,837753100084912186),(587,927827291655610446),(592,38883691714415745205250650235440971808),(595,8966171586393011536046),(596,85769423954013),(601,47523694051143133790194472301361365006),(607,777497074875410557166043455535),(610,62871559107391442738356366),(619,13909394530112350470186),(620,1040455771153129640),(622,7600761203479598972961),(623,846777896626552977),(624,22199187901658299260643884296363010495628496724015),(629,702645112270495777),(638,154158919989982652159815017574202383389431647963439126),(640,299484872981556613827569317472685126836246),(643,13577366650333038387277),(649,280423578098762284733678008879153680736278),(651,837756402579406875),(653,281774072931037289726258211558292512301078),(654,1909593320134000702),(655,1751936541212622854),(657,106390084249006641569333277),(658,14315123789751604543522),(659,1823994135250550790),(660,1842008533760032774),(661,15089887040847405711394),(662,12349341855),(663,3481969),(664,302093036476403157883570077728),(665,3547451),(668,283149325527357890207517980605369832169497),(671,3383583),(674,264946673646399610962649014289),(675,3514655),(676,1711436585595797564),(677,14499591230488700059682),(678,14794739135668052885538),(679,14499591248083033849922),(685,3350823),(686,1945622117152964670),(688,129205167038618),(689,67299874911782640039490716139254251586),(690,3383599),(693,3481903),(695,3547439),(696,810742502202212376),(697,7505036313164029066113550463688767),(698,10551947470165694996494),(702,3383611),(706,702645111263797276),(708,13872460498570215497753),(709,16443482301),(710,1053941280395296874),(711,1094473677444317352),(712,101716503920686),(713,14942313105852063088706),(714,94905289007684416478355482),(716,15052993570294320398402),(718,927840490828922958),(720,302083665936084429574922018841),(722,240188780772721987431569080334),(725,981868288160776281),(726,102266259095598),(727,3481935),(728,3514703),(730,532377691032703401500782886926),(733,120960977617075),(734,3449175),(735,127008090284239),(736,3514711),(737,932349038459986065),(738,32644945066126123295170586),(739,302093036365578554061766344742),(741,3514715),(748,34760565381074805980643366),(749,810742502202261534),(754,13208620922791976034402),(756,3449191),(757,16443408569),(759,7896044219949998620695),(761,3416427),(763,3481963),(766,98967590600800),(767,15436767406),(771,1612350795918622790),(772,284383374490721734512147088713562060227569061898690594),(773,1711436585125765173),(774,14497276083),(775,3416435),(776,3449203),(778,1035926881885814886),(782,309519165997612314212440637474),(786,2535603293493525560509543353925680),(789,14020088508102268911676),(790,133604756594787),(795,309519165923766777377276010522),(796,12765709902292852490266),(797,309521886412797393246775394364),(798,1891578921624518718),(799,133605830852786),(800,1927607718643482686),(801,123615100291544634567647238),(910,18777313066954026511164838425565323286),(912,309520072839559995418412023864),(958,1909594969401442363),(959,783705507583754289),(961,1612353544764842019),(962,133605830893746),(963,113813011112078),(964,1007712),(965,3383655),(966,126451421356128),(967,126454038577241),(968,10201464921),(969,1094503914685292717),(970,3449209),(971,3088753),(972,4612203984067488104504),(973,119311240405144),(974,1094503914618167474),(976,292188911699210308370326552608),(977,16443449529),(978,292188911699210306170766426144),(979,1693417239149863000),(982,1860053724232925246),(985,129203220439070),(986,36876591452316825010290744),(987,292183168969494213759305252886),(989,302093036476403155684546822176),(990,309522188459726303324369780816),(991,4280153588489935061062),(992,1035907085978312785),(993,16376553656),(994,3481959),(995,118761685713049),(996,36876591452322322971082808),(997,13872514558261908537400),(1000,129666223359703027364331542),(1001,11946762406),(1002,16308961433),(1003,3547423),(1004,133603213639830),(1005,3023151),(1006,133603280773290),(1008,10603716655),(1009,12348448791),(1011,15436791927),(1014,117659422089262),(1015,14631010397),(1016,91277847263391892245962766),(1017,63145469517485875394733030925138624592),(1018,118208171557006),(1020,7505368051775523558423482646446162),(1021,37783285731457754703839264),(1022,1657386792527454249),(1023,87421577068602),(1024,109412398870107956040917039),(1025,6936818046561747853482),(1026,134156727763131),(1027,12617998506),(1028,127008760987687),(1029,5801001906877113450976767297970193),(1030,3514721),(1032,567611759686293275408428364548866765553698),(1034,3416379),(1035,2580767),(1036,86322065391674),(1037,16309305531),(1039,1040449725382910154),(1041,6862891440531216744481),(1044,34155954870293303012827153),(1046,3383639),(1049,837768498281513018),(1050,3416445),(1051,14362271840),(1052,98967925784622),(1053,282281160255261575416230772770),(1054,963869287847886934),(1055,14315123807345938333762),(1056,98967590600828),(1058,117658348347422),(1059,13023680565607273906190),(1060,1089999761073676394),(1061,309520677413186296524111855672),(1062,133050571595792),(1063,1094504467595583658),(1064,35062427851554094177517600),(1065,12986944727638753280032),(1066,3383631),(1068,13023824698389683552270),(1069,3416411),(1071,257522661258232982507863982102),(1074,122408351372412926619615298),(1076,13208400243661388431398),(1077,846779545021571226),(1078,34156139337734039571472401),(1081,16617053857906804222925970538349322246),(1082,981870487116439579),(1084,232747236229651964539936358414),(1085,302093036365578545264599416846),(1087,12550865046),(1088,12550865049),(1090,1657386792527913008),(1091,129206173802669),(1092,15827743316089871466528),(1093,3383659),(1094,37783175123059703584325706),(1096,3383667),(1098,3039601),(1099,1855547924642725944),(1100,35666890738839013051064345),(1106,837753099548024890),(1107,10201276503),(1108,14020376745076497219692),(1109,86869271273502),(1111,14362542169),(1112,927820696397815889),(1113,1855545176132223056),(1114,129207783759915),(1116,851272699154243614),(1117,972878685253337177),(1118,13577312602189237444625),(1120,86871619870750),(1121,115459191160925),(1122,13577312602189237452817),(1123,2535581007851665260734022372622370),(1124,7600761199081552486428),(1127,125356742115496),(1129,2535583481616714064593564941746242),(1132,1035941172315086919),(1133,103916198338710),(1136,1657421977235587152),(1141,13577366650333239574576),(1142,133605830836375),(1144,120960977617047),(1145,13872483031963125874713),(1147,126455783997590),(1153,10738720922),(1154,14698152095),(1156,16308961439),(1159,106389641527148872540094481),(1162,1058466322915647686),(1164,86441406115155582617075737),(1166,133056142303399),(1167,12349513878),(1170,302093036476403157884106948640),(1171,302093036365578545264599449622),(1173,38094512531769952951723853362240288182028896788562),(1175,109412682498185),(1176,124826092304153396034289690),(1180,86441664356061815668711446),(1182,1040449725517127830),(1183,133603213639846),(1186,13577312604388663763017),(1191,2535603293493636268002731140563004),(1193,1873564523115036734),(1194,2535603293492935206149089749368861),(1196,1715938536157069374),(1197,309521886412797393246775640126),(1199,111225787599529900205940815),(1202,252563344724350999822212349958),(1204,16309305554),(1205,117659421843502),(1208,1927603868742148158),(1214,113652604378901927940456489),(1216,14429913266),(1218,120960977658013),(1219,1035929081311772840),(1231,8966153550553823953064),(1232,13097638680886774136866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s932943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0e1f580ab0c6d 0xd2626484cb0ed9 0x103a180c3010ef5 0x934320434d8992) (w 0x93629f85470ba2 0x1d121b0c4c90cbd 0xec38083958aea 0x106c20f82b3068a)) (q (w 0x17441a487ac8753 0x93616a824d0752 0xf1e3bc87990eed 0x106c20f8339092d) (w 0xf66022842087ab 0xfd639287990e4d 0x1dec35083eb0005 0x132438987030da6))) (q (q (w 0xe08385d10f5a 0x9ae15b843f04d5 0x100e00e87a70d35 0x1016382816b0ee9) (w 0x1ddc391840d0699 0x132427e434d8ef2 0xce439286f10e4e 0x13243d6434d869a)) (q (w 0x1c94205c40b081f 0x107a1e4c7e10792 0xf221a6c41b069a 0x17443eb80e9008a) (w 0xd363f0834d0bba 0x42175c2f705d5 0xcdc41f43c98126 0x1d7c39183e70a3e)))) (q (q (q (w 0xc1c3bc87110da2 0x1c1c1018726866f 0xce41a0871b0d8e 0x80e20d841f066e) (w 0x1de43bb840d081d 0x1c14205877a866f 0xabc14682ee8817 0x61c192859f0b4e)) (q (w 0x14a4022833907b2 0x1c4c38186d30e4a 0x102c20687ad0992 0x17443eb8855066e) (w 0x182146c2030bba 0xabe13f827d02be 0xdbc02d831b0135 0xe74461892f023a))) (q (q (w 0x85403b8073070a 0x107c199823d055e 0x1084378405b8836 0xcdc07380b1004e) (w 0x16c2ee85d10fae 0x1fc146804100a6 0x41c04b81a5069a 0x9641db846b088a)) (q (w 0x1f8404f80b30022 0x35c00182b4804f 0x15410a827f04ea 0x13c088807700d6) (w 0x245404182d507ee 0xadc1cd83770f36 0x6941db8027127a 0x440598107012e))))) (q (q (q (q (w 0xe12c809f0fc2 0x1c0c392816b06b5 0x17442b787ad0992 0x9e101828d0bba) (w 0x47406b827700c1 0x1a41ce88c3125e 0xabc10a807700e6 0x107c1ee8333047a)) (q (w 0x94073404f8836 0x17742b787d7036a 0x9c0208053009e 0x41c04b834d00fe) (w 0x27c3f0801104b2 0x4e40d28359088a 0x2cc0018433059e 0x9e222826a804b))) (q (q (w 0x10cc01383b70049 0x1f8400880b30006 0x35a001c259013e 0x1cc034821904ea) (w 0x1fbc08e88f70296 0xd2449283dd049a 0x23da012c1a5084e 0xf7401285ff0b76)) (q (w 0x109c0838349124a 0xc12c87e10166 0x17fc1cc4025834a 0x9640018025073e) (w 0x27c3f081a50022 0x193424184368007 0x196c32e865f0cc2 0x47412780d6804b)))) (q (q (q (w 0x230c04c81f305a6 0x1a42ff817b07ae 0x24c10a81db00e6 0x2494406853307ba) (w 0x441a486410aba 0x109c04f81070fc2 0x8a416c83bb025a 0xedc0d280b30006)) (q (w 0x13e0f180b68007 0xce426484ed0f75 0x11b414988410b3a 0x39c05382f080ab) (w 0xce420f85dd0fae 0x9d41fa8045078e 0x44049887f043a 0x27c05980030fc2))) (q (q (w 0x11dc403405b820e 0x21fc3cd82750656 0x24f41cd843306ee 0xf2400882b7004e) (w 0x27c04b87e100b6 0x1e9a02dc0030166 0x1863e0865d109a 0xa9c3ad84ed05a1)) (q (w 0x11b416082931082 0x7b447b407383c6 0x69402d80110126 0xe001809f0fc2) (w 0x16e1fa8339078d 0xa0a041c4c90eed 0x90a04fc261023a 0x24c43f40b18126)))))) (q (q (q (q (q (w 0xe1db80028167 0xefa05bc7ad112d 0x5ee1cc839d059a 0x19320dac45d016d) (w 0x7ce37e87011052 0x11b441984f90415 0x160a101c59d0526 0x75c064420b9112)) (q (w 0xd740e189a08193 0x2004475860b0ffa 0x13243d986bb0906 0x222c29788350996) (w 0x1eec2e885d70ba6 0x1f8435e8339083e 0x1b0427986b50d4a 0x93600186ad0d52))) (q (q (w 0xffc01c846511a5 0x96619c84f3076a 0x7041f987db11d5 0x9ae45c85db0506) (w 0x18a44af84d50a15 0x5842c0857d0a5e 0x3ec14181db049e 0x5ac12c826b03ae)) (q (w 0x111410086bb0906 0x13cc35a86ab0fc2 0x128c35e83390d82 0x1414459426b86de) (w 0x117416883ff0f5a 0x1ae2146c3390996 0x13cc35e828d04d6 0xc3f086c10d52)))) (q (q (q (w 0xabe26c878484d7 0x180447587fd01a9 0xabc211828b1116 0x1aec241826b0452) (w 0x1ad435286ab0402 0x1af414686b90672 0x1f8436086a909e6 0x2384141426b8006)) (q (w 0xb6427188b90c3a 0x87c1f386010c2e 0x1e641ff87ad043a 0x9ac35f88ab0992) (w 0x1af419c828d0d72 0x3f422b843b0c92 0x1aac04b87e1049a 0x1aa436084f30d4a))) (q (q (w 0x9361db80030d5a 0x18ac284825306e5 0x14bc41a88010ffa 0x17442eb85d31116) (w 0x9ae24184f30836 0x21143dd81e90071 0xb141f483e7046a 0x80435d816b04d6)) (q (w 0x1a9435587e10946 0x1af436084f30d6a 0x94c09541e9888a 0x18a443288c70a16) (w 0x88410f834107ce 0x1e643dd89250f5a 0x1a9435588ab0992 0xedc36084f30d6a))))) (q (q (q (q (w 0x21940e1812a84a7 0xd043008221110a 0x1eb405b84c30a0a 0x117416887bb124a) (w 0x1afc0f486b90996 0x1a9435587e104a6 0xedc36084f30d6a 0xac410a41e98d7a)) (q (w 0x13540c542538126 0x182c1a080d50982 0x10643fe862b0a12 0x222c40686010c52) (w 0x120c279828b0bf2 0x108c04980268317 0x211411a82c50316 0x1b0435a86a50d56))) (q (q (w 0x62e10086bb0d7a 0x156c29581c30011 0xd743fe860b0bc6 0xe42b786010c52) (w 0x5ac0c5855d0f5a 0x128c10086bb0906 0x13cc35a86a50fc2 0x62e22286bd0d82)) (q (w 0x190440684910831 0x1054463849c8517 0xa0c0e0828b07ce 0xb6427188b908ca) (w 0x88410f86010c2e 0x13243cc87ad043a 0x1f840c586bf1156 0x1b0427986a50d56)))) (q (q (q (w 0x3f422b86bd076e 0xc354824d03d2 0x1f0c35f41e9812e 0x2dc25d88ab043a) (w 0x1ae4265845d05a2 0x13cc1db86bd03d2 0xc35487e10d82 0x7bc18e81be83d3)) (q (w 0x70c0c28008837f 0x231c095850b0ab2 0x18a41a083e710ca 0x2494110821f0ade) (w 0x1e642ae87ad0f76 0x230435e88ab0992 0x1a9435580970fc2 0x6fc35f84ed0d6a))) (q (q (w 0x111400186c103d2 0x75c0a085da8013 0x984324828303aa 0x2407e84570876) (w 0x260f48003012e 0x13b435e88ab05a1 0x2435c83b70d82 0x7a43f081bf0d7e)) (q (w 0x8d435640098006 0x106c4228339058a 0x17cc4068953083e 0x59424184710bf2) (w 0x3843ee84230d76 0x1af43cc86bf01ee 0x176c12f821d0fc2 0xedc0f48229044a))))))) (q (q (q (q (q (q (w 0xc36084690012 0x7bc05e82488283 0x115c3cc86bf030b 0x1b0404b87e10282) (w 0x8942ed825f043a 0x241db81e90452 0x10bc07b40978006 0x1e6435f81418f26)) (q (w 0x176c12f83b7012e 0x2410e82250452 0x7a400187e10d82 0x15c413284568007) (w 0x243c0e388468013 0x10b402640978076 0x9360ed800683d3 0x4cc1b7863f0cc6))) (q (q (w 0x4e404b864503d2 0x1f840d2842d059e 0x19ac33686670cee 0x19ca099c67f0d06) (w 0x198c1ee83df01e6 0x4cc33e834304d6 0x19ac3338677088a 0xb64001867f0d06)) (q (w 0x94c19c866e8267 0x1334300867111d6 0x4e40d785c70aca 0x19f40e0821302d6) (w 0x15c40f4828303ce 0x13cc3f081a50012 0xc33f866b0d06 0x94e22b836f01fa)))) (q (q (q (w 0x200428580e30c59 0x13342fb86290ce2 0x58407285810afa 0x93c0f4867d0906) (w 0x864109828303b6 0xdbc129814703ae 0x3f408484570c8a 0x1a0c33f84f30266)) (q (w 0xc3f081a50cd6 0x4ce0cd81d881c7 0x23443d84cd0041 0x1c34f41e980fa) (w 0x1c0438886d10ebe 0x4e404b82538ef2 0x7a410a821903b6 0x146c289426b8076))) (q (q (w 0x108c404428d8fc2 0xad60b580390b8e 0x18a42f981db0199 0x3363d6895301ca) (w 0x38a072c2690505 0x132414540e38faa 0x1c0c12686a0858b 0x3b438986d30ec6)) (q (w 0x512126c1830992 0x4a430581dd0906 0x119c432857b0446 0x18a430784e308ca) (w 0x1eb44a9828b0c2e 0x1a0426484bd0f32 0x19b433586830cfe 0x4a621386770cce))))) (q (q (q (q (w 0x132404180970cbd 0x8f448a83a8812f 0x1eec2e885470666 0x247404b87ad0c82) (w 0x63c1bf83f90272 0xb3621381a503b2 0x132407681e50525 0x1f449342d38306)) (q (w 0x35c02b80a70142 0xf7403c805781b6 0xb341b782d3124a 0x46c16c84270506) (w 0xafc1f0809a81b7 0xb4e1328267059b 0x4a40d282d901b6 0x1f84001844501c6))) (q (q (w 0x6cc17b833081b7 0x4e4145856b0566 0xdfc26484bd0efa 0x197c330864d02ba) (w 0x1f840d281d90cba 0x247a159c1c1084e 0x111409482ef810a 0xc6e07187e10006)) (q (w 0x4e4264832307f1 0xc6c1bf8293057e 0x70421382b306de 0x69416c82d30506) (w 0x111407181290236 0x36c08487e10006 0x21341f582c481b7 0x191c32e865f0cc2)))) (q (q (q (w 0x1f841b8842704d6 0x1324126877a84d7 0x80c15f82ea849b 0x93449287ef05de) (w 0x75416c8427034a 0x36c135811f0506 0x1f8400184450252 0x18040b842b381c6)) (q (w 0x7d43d6841507ce 0x7409b84c90516 0x1a6435086870d1a 0xacc08183c30d3e) (w 0x109c14181c103aa 0x36c135811f05b2 0xc22280e30252 0x60c14642b38fc2))) (q (q (w 0x236c076807d0042 0x14c02f428d83fe 0x1eec3f7833305ee 0x221c0ce824d124a) (w 0x1f840d2828d04d2 0x9dc135811f084e 0xb160ee814480a7 0x1194243861d10ca)) (q (w 0x183c271897d0a16 0x254c30086170c52 0x132420a83e70f5a 0x1a5c346801d048a) (w 0x1a7c350868b0d0e 0x93c02981030786 0x38c09484270566 0x11ac3f08003088a)))))) (q (q (q (q (q (w 0xf7406c405381b6 0x25c0ec89250332 0x4e40d284270fc2 0x28c1c9816c812f) (w 0x1ec02283390b6a 0x9c02a830b026a 0x1560c18083011a 0x1ec2c6816b1065)) (q (w 0x24942e383dd00ae 0x70404b836f00aa 0xb3c09c84270506 0x46c16c80530866) (w 0xc22280e30252 0x1544a740578fc2 0x163423682a71082 0x15c127826504ce))) (q (q (w 0x14c21982d9084e 0x111407181290236 0x127a02ac7e10006 0x16c4300832505da) (w 0xce40d9856d0aca 0x234013830b008a 0x196a02bc1830106 0x1ee330864d056a)) (q (w 0xbbc2c682b51065 0xf1403d836f080a 0xa0c0e080570b8e 0x10cc1678139084e) (w 0x15e084811b05b2 0x210424184c90c75 0x1634149846d054e 0x15c127826504ce)))) (q (q (q (w 0x4a416c842700aa 0x1f84001844501c6 0xad4345405580a6 0xf1420283eb0d3a) (w 0x1dc46140578b8e 0x7a40738215014e 0x9a40ce805f0066 0x15c0e08283051a)) (q (w 0x24943dd85470666 0x4e4213824d0c82 0x47c16c8433059e 0x4a4029805504d6) (w 0x1f84001844501c6 0x18a4454828280af 0x120c15a87ad0382 0x1a84345801d0992))) (q (q (w 0x40c1e1869f0d3a 0x154135811f00ae 0x109c16c812900a6 0x111400187e101c6) (w 0x5e046801680a7 0x156084803b0341 0x15e2a088150b29 0x1ee1cf8087115d)) (q (w 0x34090409780a6 0x15443d81b302d2 0x42401d8345038e 0x151c3d68601088a) (w 0x362ae856f0c82 0x10442df84170839 0x99414181c102e2 0xdbc08e857103ea))))) (q (q (q (q (w 0x1744300800d0c8a 0x22bc1d784c90f5a 0x1f8404b82d90d02 0x19b43338053073e) (w 0x19fc335868309e6 0x16fc457400d8006 0x85403e871d0cde 0x198c1f5800703b6)) (q (w 0x1a0c33f800d0892 0x19dc333866d0cd6 0x14c1cf80030fc2 0x1f1c1d38020801b) (w 0x1f1c0084097873e 0x14c006839f074e 0x1a4051400d8fc2 0x1912008c08d01da))) (q (q (w 0x1a0c33f867d04e6 0x70414140538cd6 0x28e22e88bc80d3 0x132c3d686010cfe) (w 0x1a0c322867b09e6 0x36600187e10cd6 0xfe206dc00d0faa 0xb4c14181d9031e)) (q (w 0x38c096804c81c7 0x10c406c826b0236 0x25c0d2800d01b6 0x15c206cc00d01b2) (w 0x251206dc98703ce 0x15e42a68291090e 0x2dc26084c30446 0x117428386170f4e)))) (q (q (q (w 0x48626587ad0c02 0xdbc06d814d00f6 0x19ec33686670cee 0x100203dc67f09e6) (w 0x112433180070fc6 0x4a633686670cee 0xebc30484810135 0x117425e82d109ca)) (q (w 0x1ec33f84310d02 0x18a42a3812906de 0x1eb432086010c2e 0x1a0c33d84f30996) (w 0x19dc333866d0cd6 0x3400187e1034a 0x79c166407b81b2 0x75c0724135930e))) (q (q (w 0x1ea072c12f025a 0xdbc026416d8faa 0x394189404d8862 0x47c0b6804d01cb) (w 0x36400681a500f6 0x1343f08052809b 0xef406640538006 0x36c265848303ae)) (q (w 0x14c1b7811d0cfe 0x19ac1be87e1034a 0x19ec026867d0d06 0x15a029c00d0006) (w 0x15e33181290156 0x133c21280390cfd 0x5ac02b80530d02 0x19ac341867d0cf6)))))))) (q (q (q (q (q (q (q (w 0x14e006804d0006 0x1dbc3b482730cb1 0x221202bc76b0dfa 0x196c32e807b8906) (w 0xf1402a40d98cc2 0x1f5402940db8146 0x1d64003869a8253 0x1bf43b786cf0e1e)) (q (w 0x1dc417082f4800f 0x120c424416d8eee 0x6760d283128333 0x9602b80db0049) (w 0x1da402bc4bd0535 0x36e3b5876f0eda 0x112c09084a50ef5 0x17a422e87a70f06))) (q (q (w 0x1eb430b82e90c7a 0x7dc2bd82228243 0xf1c0b6854910ca 0xa8409087790eee) (w 0x840f5838d071e 0x18a410a80ed00fa 0x254c30786410b82 0x4863d6861705d2)) (q (w 0x48410780790141 0xa0c127809701b6 0xdfc09c815b02ae 0x1eb4314819d029a) (w 0xc3f0811b0692 0x14c006804d06fa 0x17cc01240798252 0x254c30085470ade)))) (q (q (q (w 0xd243d686410aba 0x34026837d0fc2 0x47c07240258252 0x6940298079004a) (w 0x2341bc400d801a 0x18940198331108a 0xdd43248345079e 0x1b0427986b70fc2)) (q (w 0x4da012c6bd0d52 0x2341138219028e 0x9640c586ac809b 0x1343578845074e) (w 0x1f8435e802506de 0xc33286ab0d6e 0x128c22286c10d6a 0x1aa410086bb02d6))) (q (q (w 0xbe44224025801a 0x18a429987ad02c2 0x95435e862b0c6a 0x1aec012868507d6) (w 0xc33287e10402 0x3435486c109e6 0x1ac411b8638804b 0x4e416f82f70b8e)) (q (w 0x108c1bf815d0956 0x38c09981d90572 0x16bc2b588ab034a 0x183c32085cb0efa) (w 0x132415a86bb12a6 0x1b0427986bd0d7e 0x46c14181c10d52 0xc33282d91172))))) (q (q (q (q (w 0x13600687e1004a 0x1341b782ef0bb5 0xb6400680030cca 0xfac12a8244809b) (w 0x9435f804d0d0a 0x3435486c10fc2 0xc3ea8664804b 0x25c168404d801a)) (q (w 0xc33288ab0d7a 0x13435f86c109e6 0x1aa401286b90fc2 0x3540c4400d801a) (w 0x180431487fd0c16 0x20042fd888b0ade 0x10b433e816b0906 0x1f8422282af0846))) (q (q (w 0x60433686670cee 0x13cc11482250ae2 0x8ac33f866b0d06 0x52012c003001a) (w 0x7140aa81b3000a 0x130c29b812b0276 0x141c272854f0b26 0x15bc1d783b30146)) (q (w 0x18f405b86010c2e 0x132c22e87ad0aba 0x1f8433f80250cf6 0x19b43338677043a) (w 0x8a411285710302 0x8ac335868309e6 0x231a002c003001a 0x9142858865058a)))) (q (q (q (w 0x183c3d68629097a 0x5627984c912a6 0x9609588c70ac5 0x94430584830029) (w 0x139422e8467004a 0xebc1d986170c52 0x12f433f87990f5a 0x1f8400286810992)) (q (w 0x19b43338677043a 0x8a411285710302 0x8ac335868309e6 0x2492002c003001a) (w 0x1eb42e883d50952 0x56241895a801b 0x92a026c0c9013d 0x2ec02a84b302ca))) (q (q (w 0x90a029c7e10076 0x1561b7826300ce 0x19e40298645013e 0x4b408a405384c2) (w 0x1eb42e8867900a6 0x15742b786410a8e 0x9840c2868109da 0xc33f87e1000a)) (q (w 0x9840c286810992 0x1a02029c003000a 0x1e626484cd0632 0x19f418c88a703c1) (w 0x143f081a501c2 0x207a04bc0030d06 0x22bc33e841d05ee 0x5433985d10666)))))) (q (q (q (q (q (w 0x2b43d68531124a 0x25c34084ed097a 0x14c33183eb00f2 0x143f081a50cfe) (w 0x1a0c33686670cee 0x13432240538006 0x13b43d686010146 0x69413081850d02)) (q (w 0x132c33c80050fc2 0x136001867f0cf6 0x229c22580cb0835 0x3ec31f82e50846) (w 0x24fc4cf8139025e 0xbdc23c407983de 0x1744240867d083a 0x1eb44ad80150ce6))) (q (q (w 0x10c427684bd015a 0x198c1f580790d02 0x132c33f845d009a 0x1f840d280530cf6) (w 0x19b43338677000a 0x25a029c0030d06 0x1f840d28319099a 0x3043314079800a)) (q (w 0x9241ef83eb0ce6 0x97c34181ef00f2 0x14c11282290ae2 0x201a03cc0050006) (w 0x2064124409782ee 0xb3c1ef8209013f 0x25c33e8433002a 0x1a04276867f0462)))) (q (q (q (w 0xfac12b82448143 0x119c01280a10cc6 0xecc30b862909ca 0x13243cc87ad075e) (w 0x1e434084ed097a 0x19b433386770fc2 0x97c0c0821d0d06 0x14c11282290ae2)) (q (w 0x96001867f000a 0x1a0427684bd0f91 0x132c22e80798282 0x97c33f80250cf6) (w 0x87411282290ae2 0x1a0c00287e100a6 0x9840c240258006 0x15414140538892))) (q (q (w 0x2842b8405584c2 0x132402a82250452 0x19e40298681097a 0x3f408486450d06) (w 0x15c2029c44904c2 0x874112822900f2 0x19ec265845d009a 0x1124130867f00a6)) (q (w 0xc3f08683004a 0x96002833d000a 0x1c52026c0d90cb1 0x1eb42e881ad00ba) (w 0x17634c813680a7 0x1eec03083450951 0xd243d68617124a 0x1a4409e873880f3))))) (q (q (q (q (w 0x1e41d386510e6a 0x46c14140a18692 0x1f0447540ad84c2 0x32e12f84de8177) (w 0x94002800306a5 0x12fc457820a8007 0xdf445789250fde 0x132418040058fde)) (q (w 0x22c41f588c8804b 0x161206ac9250f76 0x35419d848f07d6 0x3563d685d1021a) (w 0xaa072c48310d9 0xae0b5832911d6 0x45632383450d3d 0x486199832f0479))) (q (q (w 0x1dbc3bc84d30511 0xaa094c6610e72 0x191c34e869f038e 0x1c040e380e48057) (w 0x396335864d0dfe 0x28c32241338e0a 0x124c12040a3876e 0x4ee00986f90d8a)) (q (w 0x4f63dd83eb0229 0x45401541558942 0x14340cc850e8057 0x14bc41a802b04aa) (w 0x106c2ee85d70ba6 0x3940aa8083004a 0x1eea015c10d084e 0x1dec3bc83450992)))) (q (q (q (w 0x434213802b0cc2 0x39609e89248057 0x1bf41a283eb0f79 0x13cc326868b0e02) (w 0x22d40d7411581ca 0xa09ec1c7074a 0x8b433041559212 0x576089802282b7)) (q (w 0x56c3dd41618006 0x56e21380e581ca 0xd8409e80770709 0x8642ee81390ade) (w 0x9404a841b042a 0xc0ad80830306 0x941cf88ba804b 0x584086800302aa))) (q (q (w 0xd8401f8858804b 0x8f406a847d083a 0x2541cd8027053a 0x123c2c288af07d6) (w 0x94219802b073e 0x109c0018161021a 0x28c3c8402582aa 0x58408680790f1e)) (q (w 0x941a4851d0a5e 0x1a2a012c155084e 0x1c0c380813b02ba 0x9400987050c9a) (w 0xb42012c00302aa 0x464011402b897a 0x13ac1ff84dc807f 0x4642964079924a))))))) (q (q (q (q (q (q (w 0x14b2012c0250006 0xc0128083822e 0x28e21682ae804b 0x4c206ac1f30cd5) (w 0x4c61ce817b08a2 0x39209dc27f0049 0xdf40998013099a 0x8a445780210146)) (q (w 0x941158161021a 0x3e408880508267 0x4cc028c09501ea 0x4ce09d8003034a) (w 0x4cc09ec14b072d 0x8a400181a50276 0x4644824133804a 0x1e427084dc8297))) (q (q (w 0x22bc3f782d5000a 0x1a2c0858850800b 0x123400280130cd6 0x12425d85eb0532) (w 0x240c03a80f9096a 0x6940bf808f03e2 0x52c3f78119043a 0x28c0018133007e)) (q (w 0x9411588af0452 0x17c16b8018800b 0x4c41cb401980b2 0x2540f8836b010e) (w 0x464012822b000a 0x46409e80030266 0x8a400181a50266 0x12f410b4005804a)))) (q (q (q (w 0x19ac38287030d16 0x4340ad80598026 0x14445781830046 0x8ac10e8003034a) (w 0x4f409d8005004a 0x8a400181a50276 0x208c02c4051804a 0x12403c40598026)) (q (w 0x240c06280f90fde 0x16408c8427011e 0x8740018051007e 0x940c1822b115e) (w 0x16c2d24049800a 0xe6414e839f07ea 0x4f403a8111073a 0x3e419080330fde))) (q (q (w 0x164024809501ea 0x140288119007e 0x9410e822b0452 0x8ea002c003034a) (w 0x4c13840258026 0x12600987f0807f 0x23ca028c75b0421 0xb2c262405b899a)) (q (w 0x1e6091816e80bf 0x1e7207ac1230609 0x9bc405410b83de 0x4462048284821b) (w 0xf92091c4cb08e9 0x134416441318026 0x4be09781cc8267 0x5b209dc013027d))))) (q (q (q (q (w 0x8e406d413d8996 0x4fe266848881b7 0x4320a2c4c90289 0x9bc088410d880e) (w 0x4f6193813c8223 0x52e002827905e1 0x1820aac13d0ed5 0x30c0a54061868a)) (q (w 0x240a0a5c003000a 0x1400180c38186 0x31c48140038296 0x2e4130886a800b) (w 0x31e22e82f28173 0x52e10180131065 0x43e326810f0cd5 0xfb4271861d0a15))) (q (q (w 0x91410f8795106a 0x9543cc863d12a6 0x56e25e84ed0026 0x1bdc047827f10fd) (w 0x229c3ab875502b6 0x19d436688370e56 0x44c34a870d022e 0xbf400187530006)) (q (w 0x216c307892a822f 0xec045415d89da 0x22e0d286550efe 0x58607e822b023e) (w 0xe3c021804112c9 0x204088846501d2 0x229c33a82d109c6 0x1eb430b86cd0e1a)))) (q (q (q (w 0x18f42de855d0fae 0x15ac3eb81610083 0x13b407e851d0aba 0x1d543a98003097a) (w 0xc39586b30eae 0x10e0c181170fc2 0x1cec37b80c105fd 0x3a627884f3063e)) (q (w 0x7bc402858b0491 0xe3428086f706a2 0x170405388750156 0x44634a8641124e) (w 0x44401d811d0ca9 0x19d4040878910f6 0x1cac3f080fd115e 0x10c08b86b3106e))) (q (q (w 0x2ac37b41118006 0x151c10a80e703de 0x5ae43d864100fa 0x4e43a9877f10f1) (w 0xc7c10a821300fa 0x195434a803b02d6 0x444115811f0236 0x69441b86b30eae)) (q (w 0x45c3f080fd0006 0xa9437840438086 0x45e1d686828223 0x19042b585470115) (w 0x22e3f086b30a3a 0x20a0b5c0811271 0x29c49840838456 0x9d402d886b0c2e)))))) (q (q (q (q (q (w 0x1fba02dc52d043a 0x10c33a805b0172 0xd5c3ab84bd09da 0x8cc001872b0e76) (w 0xc0218755000a 0x6c10e852c80b7 0x1d5c25e84ed0306 0x1bdc00980430eaa)) (q (w 0x16e041800300b6 0x4ca041c1310e75 0x1f444b840a78666 0x1cec45786750102) (w 0x1f8439587550d66 0x2dc3cc848a8173 0x16c00180b88263 0x21ca099c33d0173))) (q (q (w 0xe4407583ab0016 0xf8c10a807d04b6 0xf441e681db0606 0x12f405a8357095a) (w 0x1d5c359873b0dee 0x1c34366874b0eaa 0x184442d85470042 0x18f44a986410b7a)) (q (w 0x16c3f081830006 0x2e41158133031a 0x1e3402a86948017 0x138c10e810501fe) (w 0x22bc33a801b0082 0x185c001872b0e9a 0x12f4276833d0f5a 0x1d543ab86b30ea6)))) (q (q (q (w 0x1f840c180430006 0x3fc49c40b580b6 0x70418381708173 0x9944ad828307e2) (w 0xb641aa85fd027e 0x1e34232838d06de 0x87410f82210d2a 0x56c2718081020a)) (q (w 0x22bc33a80410036 0x16f43d686170c02 0x1b3438681830c7a 0x1d5425e86f70e96) (w 0x4e41bf401b8006 0x19543bf803b0366 0x17f2020c753034a 0xa0c0ea81d705de))) (q (q (w 0x26a075c22b0006 0x85204dc12d0776 0x2ac17381db010a 0x1d4404d82d30d2a) (w 0x93c28584810906 0x6c115804101d6 0x1acc3a986f7097a 0x15ac01087550eae)) (q (w 0x6943d6851d0c52 0x1f840c180430006 0x109c00583c100b6 0x7c43e9400b816a) (w 0x8a414181570037 0x20ea02dc00b0086 0x20043fe860b086a 0x3840be40858906))))) (q (q (q (q (w 0x26e13e818f04da 0x254c13787ff0151 0x13bc24184710be6 0x3dc08584230ea2) (w 0x9240b2809b0506 0x69411881ef0fba 0x1d3a04dc0030eae 0x4c24182b5110a)) (q (w 0x1d4c3be852f09e6 0x3ae4768214816b 0x17f409a81e7085a 0x7c44c340f784fa) (w 0x3dc0cd801f0267 0x70413e80b50ea2 0x2c3ab86f7034a 0x1d4200fc003106e))) (q (q (w 0x1e3422e80a3010a 0x233c4578181016e 0x7c141821d0456 0x1eb429785f70c52) (w 0x1bdc00984f30efa 0x20dc3ab87530136 0x10c001874d0d9a 0x7e02d800b0946)) (q (w 0x1f9c457878d016d 0x97409785fc8087 0x33202dc27504be 0x120c02d86f70026) (w 0x1d5c127875109de 0x1e24223405b8006 0x4e43a7878d0846 0x24fc070881b0fc2)))) (q (q (q (w 0x6a042c0031212 0x1d3c3c6844b0272 0x59404c8423085a 0x1df43e284f30652) (w 0x4b441b87570ea6 0x6a401a85248037 0xe3c0b1821f0552 0xb64040874f0086)) (q (w 0x1c3425188af0cea 0x18f42de874b0d9a 0x19042a38953102a 0x70c0a688370026) (w 0x6c48487d50d66 0x13cc2ae8021049e 0x21437b80130eae 0x7c13a875300b6))) (q (q (w 0x6e00188370016 0x10b4427819f0131 0xca40b28133006b 0x13cc2ae824f034a) (w 0x20dc37b80130eae 0x11ec0d384128137 0x10c0c8819f02c6 0x69409a874f0f1a)) (q (w 0x20543a5824f0946 0x20dc37b801312a6 0x1aca05ac1c3038a 0xd448481650b42) (w 0x841278675016a 0x1bdc3be87c509e6 0x1f543a988370eae 0x6c16986950136))))))))) (q (q (q (q (q (q (q (q (w 0x20dc3a9805b010a 0x2c00181a504ea 0xeb433e400b803e 0xd2c36e401b8e66) (w 0x1e5c3d3401f905a 0xfec3d34035910a 0x1d841c5875a80b7 0xb0415187670eca)) (q (w 0x12f401a408583b6 0x2143ae40358906 0x52416740858582 0x193406386f68137) (w 0x2d600987010dfa 0x185c1ef80610e89 0x1eb449281290f76 0xac3a740cd8306))) (q (q (w 0xae3ab87550ea6 0x3de37983a70ded 0x22ba05ac013016a 0x8f402987bb0236) (w 0x5e4403405381fa 0x120c21284d68253 0x2dc098820c825b 0x1cc41d6867a816f)) (q (w 0x1bf41d68034825f 0x1bcc38287030e02 0x246201ac6ff0cd6 0x9ec36086830156) (w 0x4c44282d10906 0x1dbc12a80da8263 0x4c40cc87748267 0x100c099888505a2)))) (q (q (q (w 0x1ce2098c0130472 0x4bc4428483022e 0x1af208bc1310036 0x1cd433f85171232) (w 0x185c3148547022e 0x4c3d686410c02 0x1bc201ac239006a 0xe3c37a82a50742)) (q (w 0x1e9c30b882d001e 0x1bf42f783ad097a 0x1bcc38287030e02 0x3e21881830cd6) (w 0x1bdc32682410d15 0x1c0c38086f90d8a 0xa2a08bc0130e0a 0x11b41f583a70796))) (q (q (w 0x17441e82a71082 0x98412e825f0bfa 0xf2a02ec24f0306 0x1bdc34583a7097a) (w 0x17437987050e06 0x17612780130a2a 0x4be12f81790131 0x1b343aa815b0ce9)) (q (w 0x1a0a098c9550e1a 0x100c09886c102d6 0x1eb432086170a8e 0x1e543d386148263) (w 0x120c1d6850b0c5e 0xa9c420846d0ae2 0x97412f858d107a 0x16a099c239049e))))) (q (q (q (q (w 0x1bf424188a5097a 0x1bcc38287030e02 0xc3202dc2390dfe 0x152c2bb822302d6) (w 0x9ec42681fd0392 0xb44174840302a6 0x151c3d68617016e 0x17a422e87830c82)) (q (w 0x4d60c180130c7a 0x24e421283890c0d 0xeb433186650d02 0x9ec14d8738827f) (w 0x18a409a801b027e 0x151c31e85e90f5a 0x8e40c180130c82 0x1af40b5869e8037))) (q (q (w 0x6c39a81358cfe 0x1904314854701b6 0xd402d80130f5a 0x8e412781830266) (w 0x97412f828e8037 0x16437b40358b5a 0x40435940598026 0xf1a02dc3710caa)) (q (w 0x47434d40b7816e 0x36e3dd89550f82 0x19ec34d816b0d71 0x1c02080c7310dfa) (w 0x1a2a09ac735026a 0x4fe38286f712aa 0x54e37b890f0c99 0x3f43b780db0e9d)))) (q (q (q (w 0x55e133883281b7 0xb1a0adc26508d9 0x179410941638076 0x5ae30081db0f16) (w 0x54401481fb01e9 0x11bc238850b09ca 0x222c41a87950896 0x180430186050f16)) (q (w 0x120c21284bd0936 0x1b9437586e708ba 0xd2437486e10dda 0x46419a41518472) (w 0x1d5c02b875082db 0x15e11c87550ea6 0x12b20b7c1590fc1 0x76c1a883fd112a))) (q (q (w 0xaec25e878d09da 0x1d4c3ab8719042a 0x2540b686550eaa 0x212a0b8c3490232) (w 0x1d4c3ab84bd0f1a 0x129a0bbc3490eaa 0x11b20bec1ef085e 0x704028858d00f6)) (q (w 0x185203dc1cf03a2 0x11b415384e508ba 0x29403d41858692 0x7440d288331072) (w 0x5ac442407b839e 0x109422e848305c6 0x1c0437f86fd097a 0x29600987050e06)))))) (q (q (q (q (q (w 0x112c161859f0555 0x176401e80370c86 0x1dac32e8701084a 0x17a43bb87110ee2) (w 0xde493887b0c7a 0x22140a7802900f1 0x14bc225846f08e2 0x187c0fc878b1116)) (q (w 0x60418881ab0c2e 0x117424184250e42 0x1bfc37e8833097a 0x1c1438187010df2) (w 0xf61a4837d0026 0x1e61db83450c89 0x20e3aa80830d29 0x11741db83450559))) (q (q (w 0x19ac37b864d097a 0x18220b5c7030dfa 0x87c1dc83b1118e 0x132c0b141898442) (w 0x1dfc07486550d66 0x47408987530e9e 0x14aa074c00301fa 0x16643fe805704ae)) (q (w 0xec41f786010c52 0x60400a87ad0772 0x120c25e84c90f32 0x1c3436686750bfa) (w 0x1d4434a87550e96 0x256402b40158472 0x1d5437b82550992 0x15e21387570d2a)))) (q (q (q (w 0x1fbc16f836707a5 0x120c31b85c507ba 0x1acc3a882550156 0x920b1c6950dee) (w 0x1d4a012c2550156 0x12da055c75702c6 0x7c41ce84510f46 0x2541b58397010e)) (q (w 0x119c293814482c7 0x13940b48167046e 0x1fc02481b101ce 0x1f5c30b860f043a) (w 0x254c163887b0ade 0x132425e855d0f5a 0x8d439d404989e6 0x414024407f8a8a))) (q (q (w 0x1b3433a87550efe 0x16b437b874b0e1a 0x1bdc09d87508093 0x5160b1852c81cf) (w 0x58e37680030ead 0x84a0b3c36712d1 0x8a40ca41698286 0x1ae405482d08317)) (q (w 0x31c37e418d8d7a 0x54c38040c78e02 0x192429c864482a7 0x243c199823d0ca2) (w 0x646320880d0f76 0x65641e83a70bf9 0x1f9c09a81b50201 0xdec3c3834e8333))))) (q (q (q (q (w 0xce43db419b85ee 0x67637b86f1054a 0x86414e813910d1 0x67e046822b0736) (w 0x20343258523045d 0x138c1568621068a 0x1bac36f845d097a 0x2c4b586e50dd2)) (q (w 0x6861a480fd02c6 0x47c0c4c1890ce9 0x147404588350a5e 0x1e2425e802b12a6) (w 0x1c3436681770f1a 0x1f843a987550e96 0xd2413f80fd0006 0x6a64408668834f))) (q (q (w 0x68613f80b30341 0x34434481df10a5 0x1b8407e8113024e 0x6ae36f86e90d86) (w 0x114c334829d1131 0xab4344845b0236 0x407e83450482 0x6b625e86c30dc2)) (q (w 0x27a0d7c3eb06bd 0x2244255834b03b6 0x2042e88423105a 0x192c334890f035a) (w 0x6bc344811d0236 0x145425e81ab0d4e 0x1b0c37486eb0dbe 0x60c4b580010dc2)))) (q (q (q (w 0x8c40b180210016 0x6860d0827901fa 0x6860d0827f0165 0x6840f780670fb1) (w 0x1b720d0c27904fe 0x1420c829f014e 0x29e41686eb024e 0x6ba0d5c109121d)) (q (w 0x53c07a41ad8206 0x112c238802903f2 0x1094446850b0956 0x1b840a886e70906) (w 0x2244445878b08ba 0x1e9c30c88350c2e 0x1ba437584bd0dca 0x1b6404e86dc8053))) (q (q (w 0x106c19c83dd07be 0x324056409d855a 0x2b608386690456 0x6b43448029013a) (w 0x29c35381ab0c96 0x1e9c30b8621101a 0x68411886e508ba 0x1b844b581830042)) (q (w 0x1b7c37486c30dc6 0x1bac25e80010a2a 0x1fe2053c1630016 0x174c1ab889102ba) (w 0x106436e85e30ba2 0x49c0688005007e 0x1ba4010816301ba 0x428a86df0dd6))))))) (q (q (q (q (q (q (w 0x8740344005888a 0x4241a287a5074a 0x20b41a5809e807f 0xb3c30b80810412) (w 0x8ac11484e70cd2 0xfc3258055043a 0x8c421986e70906 0x1a2413084bd0dc6)) (q (w 0x1b0c37486eb035a 0x1872034c0010dc2 0x20410f838d06aa 0x174410e882d0352) (w 0x6ac01f87a5055a 0x1b5c3618109068a 0xfe25e86df0dd2 0x185c04080c1003d))) (q (q (w 0x164427386690ac2 0x192c02a821d0456 0x1a241308069007e 0x29c00286a7035a) (w 0x1ba437586df097a 0x437086e30d86 0x84005818312d6 0x5da002c1a102c6)) (q (w 0x62200fc21d02de 0x17a4297803f833e 0x18f428e839f106a 0x1f840bb802b12a6) (w 0x1e2425e801f0a5a 0x1d2c38686cd0f1a 0xc3a9874f0eaa 0x56429640698692)))) (q (q (q (w 0x274056864a8103 0x1884344880d0356 0x8c42718029035a 0x1b0c37186e10692) (w 0x1bac25e80010a2a 0xa637486e508ba 0xedc334822b0021 0x1a9c0148011873e)) (q (w 0x1a400086df0102 0xa600281a102c6 0x2c204ec05b0115 0x1d343a9809d0196) (w 0xc3aa84c909da 0x19d4082808a813b 0x1d4c04e833d00aa 0x13240b184ed0e9a))) (q (q (w 0x15600186b30eaa 0x115405e82090491 0x116c04b8433002a 0x8a413a84e50bfa) (w 0x15410e82250456 0x2443f0863d0f2a 0x1d5427684c9097a 0x6840b180030ea6)) (q (w 0x1b7200ac029000a 0x22441ee83df0ae6 0x19a430b81070062 0x2cc10e822b09ce) (w 0x1b840d6868904c2 0x146436f86e90d86 0x1a9c0b186eb097a 0x1b7c00880010102))))) (q (q (q (q (w 0x160d08005002a 0xfac0818811050d 0x112c34482a10bce 0x534127826110be) (w 0xa0c03e81bf0272 0x242449f899f0846 0x206c22e826d0fb2 0x1b0c0be86e50216)) (q (w 0x145436f86e90dae 0x164c19f87f28023 0x130c232812b10ca 0x162427384e90982) (w 0x1e5440686290cd2 0x17e4445821d0456 0x63c23882830bea 0x1f74211818102ca))) (q (q (w 0xd431f828f0906 0x38407d804f0dce 0x1ba436f85150022 0x437086c30dae) (w 0x8400587ed12d6 0x140f781a102c6 0x42c04987d88003 0x46000800502fa)) (q (w 0x38402783150c7d 0x140f780010022 0x15c17581708003 0x1a407481a70106) (w 0x172c0058431003e 0x20d42ae85330c82 0x4c3aa84c912a6 0x16b400186f709e6)))) (q (q (q (w 0x1fd2002c1630002 0x4e406281b30066 0x44c0b682190106 0xc37b8013012a) (w 0x1f8c01240118b5a 0x47433a86950172 0x44359808b02c2 0x1df42b580fd04fe)) (q (w 0x14cc32085cb0a8e 0x4c4a988350aba 0xc37b84f30ea6 0x20a008c1630b5a) (w 0x5637b80230642 0x1874272821d1301 0x142c0ed81dd07da 0x1a5412a8025048a))) (q (q (w 0x12f4366870d0ea6 0x254c41a855d0a66 0x1d54264863d0f2a 0x7e37b84f30026) (w 0xcc02283790e31 0x24c10c81390366 0x17f413282830382 0x15ac3a6804106de)) (q (w 0x4c3aa84c90efa 0xa617d80030dee 0x16b432a803b0091 0x1c62018c6f70026) (w 0xa7415b806306d2 0xcc049839b02be 0xe7c018802d0032 0x9f411587b50bfa)))))) (q (q (q (q (q (w 0x7c014821d044a 0xbec00880150d66 0x14cc41a8005088a 0x15744a985af0b96) (w 0x132425e877d0c82 0x4c3a9800b0eaa 0x16b400186f709e6 0x21a002c1630002)) (q (w 0x33c10e81b5073e 0x1d4c005874f0996 0xc37b84f30026 0x140b180010b5a) (w 0x9440b81868023 0x85401381db0e32 0x59c39d80158126 0x13cc0558695085a))) (q (q (w 0x9fc07e81630dee 0x1400882fd0d66 0x42d680030016 0x1d4403f80e68033) (w 0x7e32a86f70ea6 0x15b439d85470219 0x4e40a381b3017e 0xec00f80930432)) (q (w 0x6408e86550efe 0x3f413f82fd0d66 0x4c3a9800b02c6 0x42d680030dee) (w 0x5200cc011000a 0x59c33a873b01fe 0x2ac34a842d0faa 0x1acc0b186f709e6)))) (q (q (q (w 0x440028019028a 0x42d680030016 0x1dfc082801e802b 0x1dfc09d401f8ea6) (w 0xac40f3813706de 0x24c10c8215028e 0x1d343a985ad0ea2 0xdbc07140258dee)) (q (w 0x8540a381e7026e 0x9421680930432 0x643a68163002a 0xc0058011000a) (w 0x123200ac0010b5a 0x18c0bf81a3062e 0x7c016809302be 0x28c13a86750156))) (q (q (w 0x9f41158229119e 0x640a286b3002a 0x2c3a680050022 0x58c00085ad0006) (w 0x22ac1d3818c8003 0x1b41a340038d7e 0x9e413f887f000b 0x5a2008c0c30017)) (q (w 0x16002801b03da 0x4bc0bc83f90505 0x220402d8004802b 0x10c400580150022) (w 0x50c09940058002 0x74c141888106fe 0x10c40058015000a 0x91a002c87f0002))))) (q (q (q (q (w 0x1ca008c213036e 0x440f18085032a 0xa0c0e081cf03a2 0x10c400a800504c2) (w 0x612002c0010016 0x163430a8841025a 0x5940b9829308da 0x9d409482391006)) (q (w 0x874112827d0452 0x1600080050017 0x19c12e825f0b1d 0x7bc3ec893f0286) (w 0x9d40a082da8023 0x12008c1ef0022 0x1600080110166 0x400280110015))) (q (q (w 0xa5c0b98802800b 0x2bc215827d04ea 0x292002c001000a 0x6ac026400b8692) (w 0x10ec3224011874e 0x440aa4015820e 0x1474406860f0a5e 0xc005864112a6)) (q (w 0x6e40db80f90132 0x73c14081c10432 0x14213800103a6 0x76c03783490862) (w 0x4843dd40198042 0xe3c32e829d0212 0x20342e083a70022 0x4628e852f0c82)))) (q (q (q (w 0x2c008808f0005 0x1f40dc81b70132 0x8400c82150426 0x40e981cf0382) (w 0xd242188005084e 0x2304186818c8023 0x117446280d88033 0x1dbc05d87688037)) (q (w 0x14bc0aa801b8036 0x2c4a9851d0c1e 0xa5200fc349084e 0x76c00f83f9036e) (w 0xda012c4310382 0x1474092852f0036 0x6dc04c800b003e 0x1f400c80150272))) (q (q (w 0x9410a80ed0426 0xd2400883870a5a 0x70400284270862 0x40e981cf0502) (w 0x144265807a8017 0x124c08780c68023 0x79c07540158c9a 0x4002842f0022)) (q (w 0x14bc46240118016 0x4dc22e877d0cae 0x20cc41c805108da 0x73c0e081a503ce) (w 0x2a200dc1d103a6 0x193400a81090112 0x35a00fc013016a 0xf74047805b00da)))))))) (q (q (w 0x48410387bb0832 0xe3c1a8829d096a 0x19042e0880d071a 0x66c46c402580fa) (w 0xc3c3bc876f0f7e 0x1c403684f30976 0x841d380150f86 0x7c01287d505aa)) (q (w 0x8540e982810382 0x26415f84230372 0x1f9c00d8213036e 0x73c00880050016) (w 0x841d3800103a2 0x6c26580508023 0x2c008898103ce 0x5c0050002)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425502),(1,599232498078472514008102133790),(2,1531998),(3,569508638877730578199262527519),(4,467993324858934834043308744728),(5,8486349051803288215646),(6,4178562652521092512727334381928480),(7,4908925025423299043385564944121914),(9,516155),(11,65289927187896371692904592),(12,73148498300611283659767838),(14,133051376902172),(16,1753174),(17,10738720925),(21,73148498138450908869754942),(23,539805937133561809179447034001),(28,309520677302469799986300674090),(30,4908922549542187427940781231898670),(31,1280748871087872548390842888831080831705333205374163135311906362302498),(33,4665484093120381000134959150121016),(41,4340945735142220498684055082745918),(44,8929061886978221924408),(45,86871888756769),(46,599227663519099386079847374880),(47,7416487430725653635214),(48,931004058040843506170863485009),(60,5608458778882962301009),(64,118208238706751),(67,16309223639),(77,127008761045160),(80,40213812356588035273857185351427670048),(90,569517102465461674562013233184),(91,599232496750288924652834635832),(102,329431550906442424422601848206574521663520),(103,16309215416),(106,569508638730345776796888678456),(109,569501081837051450100441350206),(111,4103507277155346735436572350755068410211926050),(114,3164412461777566142403374238646304),(118,118209849475225),(119,95),(120,16376553623),(121,133605428519069),(123,117660227149882),(128,47524566333414140035137220590084800544),(136,7600896284529714061370),(138,313090685282577848364610159465724392226848),(139,8929061886977685258303),(145,3837386686476415598630),(152,181106909719856059045243103337923500232278520055160864),(154,5801299041202072369859231805587488),(158,13651680614305269342258),(159,3772914460448059090734290194350112),(165,329427562573333790899636209694815845810208),(169,106392334963452816621256736),(171,6973707028360223498298),(173,851274898848587888),(175,7932933209995349246089),(181,329431550257251812540987782536655184281632),(187,8929260012372585070648),(189,968390482211307670),(197,1433769),(200,2386394819956923598242595200351134249367617568),(203,103915594293390),(204,26126906644300334524784467624002130939743734005792),(206,34231393711835868164151387925361459222),(214,170160293405068542437775639795413845008413),(287,309520676712101922135804739615),(297,56220806500687741939089439),(331,15235227820),(339,1089970077414260853),(342,292188911957478237300654211104),(360,36876517651834679495163966),(362,14631256187),(365,133603079372972),(366,517494604013080639262973165600),(375,12349513881),(388,12483256432),(406,33853022344527157685223464),(420,16242229367),(433,302093037177392944583396540472),(446,15704998011),(447,1507494),(458,86446239387297719362248718),(459,11141382303),(464,129207784661199),(485,309520072249178594676352221213),(490,871572053092510978019376693280),(531,16241868923),(532,1031403486014873631),(533,15503655087),(535,15705358563),(536,16242229475),(537,16242262243),(540,4422095179690761381741725519167518),(551,711652313672720417),(555,711654513232846881),(559,1035946125621133462),(566,98967590600816),(581,126452159619177),(583,83571206004825),(585,837753100084912186),(653,281774072931037289726258211558292512301078),(662,12349341855),(663,3481969),(664,302093036476403157883570077728),(675,3514655),(709,16443482301),(725,981868288160776281),(737,932349038459986065),(756,3449191),(757,16443408569),(766,98967590600800),(772,284383374490721734512147088713562060227569061898690594),(774,14497276083),(775,3416435),(778,1035926881885814886),(798,1891578921624518718),(800,1927607718643482686),(962,133605830893746),(966,126451421356128),(967,126454038577241),(968,10201464921),(970,3449209),(976,292188911699210308370326552608),(979,1693417239149863000),(982,1860053724232925246),(989,302093036476403155684546822176),(990,309522188459726303324369780816),(993,16376553656),(997,13872514558261908537400),(1002,16308961433),(1003,3547423),(1011,15436791927),(1021,37783285731457754703839264),(1030,3514721),(1036,86322065391674),(1044,34155954870293303012827153),(1049,837768498281513018),(1051,14362271840),(1071,257522661258232982507863982102),(1111,14362542169),(1116,851272699154243614),(1121,115459191160925),(1144,120960977617047),(1153,10738720922),(1159,106389641527148872540094481),(1170,302093036476403157884106948640),(1193,1873564523115036734),(1216,14429913266),(1218,120960977658013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s932943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3dc0b5811b022d 0x3f400987050e02 0xe8409e40118692 0x1eec06680db00c2) (w 0x10c407e83a700a6 0x18f43ca89530c1e 0x109c01080110692 0xab41cf860c802b)) (q (w 0x1c0c22e8345097a 0x1c1438086fd0c9a 0x1843dd401b8692 0x7e1a4863d0f2a) (w 0xf9c10f81810659 0x19fc236846308c2 0x1134183811b0ef2 0x249407280db003e))) (q (q (w 0x4e414e80b70f76 0x183410c839d073e 0x62c037807703ca 0x6c009863d0bd2) (w 0xa0c07e81db002a 0x109c1a480010016 0x6b43454015800a 0x1c1437c86c50e06)) (q (w 0x4c409f40258026 0x109c01088af004a 0x124c01240278692 0x1dc1ce40258026) (w 0x18f42f4844d053a 0xdfc09c820f004a 0x1c129845d004e 0x47408c811f0032)))) (q (q (q (w 0xa0c07e81db002a 0xd2400284270016 0x44c28d86bc800f 0x3f40508053003e) (w 0x4421383a70692 0x5ac38040118042 0x4200ac3490e0a 0x1400582831302)) (q (w 0x46003821500fa 0x17743eb80270269 0x1c403688c30836 0x47c00c8981115e) (w 0x854008811d0232 0x3f40028427000e 0x7c4003c00b0506 0xab429780de8023))) (q (q (w 0x11741a285d710be 0x1bf432681530396 0x1c1438086ef0d8a 0xe9c3f38013016a) (w 0x192448786bc8033 0x39428d880d0226 0xe9c07e80530c82 0xbdc03883da804b)) (q (w 0x1bf408a819d1032 0x1f9c010807d0e0a 0x12ec3e140278782 0x122c014c345055a) (w 0x9c018c4f30cc2 0xb541be83a7000e 0x84c09c8019004a 0x1f401087e701fa))))) (q (q (q (q (w 0x2c1418011042a 0x640128309000a 0x2c14180fd000a 0x84c09c821500fa) (w 0x26043f380210022 0x1e9c09a40118022 0x17543eb87950202 0x12ec461841b0bba)) (q (w 0x22bc3e1807100da 0x4640f88215023e 0x3f40038011023a 0x2604002800b0506) (w 0x4da003c00703e2 0x17437d826704ca 0x99c0ad400b8026 0xe9c00580a1003e))) (q (q (w 0x460c584270042 0x99c1328657026d 0x14b4001805b0212 0x14213818b0022) (w 0x84000800704f2 0x193422e80288023 0x6600987010dfa 0x1d12012c7d50321)) (q (w 0x24943fd83dd01e6 0x640128779022a 0x14b401083a7000a 0x1c3f3801104f2) (w 0x1ef428182ac8033 0x1bf4326845d068a 0x6418480310e0a 0x1f9c0108005074e)))) (q (q (q (w 0x10a409b40198022 0x113a012c1431172 0x4429680190faa 0x3b2008c00704f2) (w 0x7a00ac0150036 0x4400a8013084e 0x26143314019800a 0x8fc1ee83eb0b56)) (q (w 0x199434180790a62 0x641cf83b7002e 0x62c21382790a5a 0x4400a80130692) (w 0x560008005000e 0x94c00bc267026d 0x1af44c081db03fe 0x4429680150ec2))) (q (q (w 0x140c5800704f2 0x5600880cf0002 0x99404680250431 0x5402d844f04ce) (w 0x9e400080110a5a 0x17c15e4011800e 0x560258197065e 0x3413382650295)) (q (w 0x109c3dd8333002a 0x62c3f383a70016 0x40038277000a 0x1a2a005c0210022) (w 0x8141e5883304ce 0x4c38287c30976 0x661bf8143049e 0x110c10280170019)))))) (q (q (q (q (q (w 0x1eec19987c3002a 0xe9c13b837f0286 0x23c410a400d8042 0x1f0c0f8836d0b16) (w 0x64006401585aa 0x543f38021074e 0x1400380110016 0x170c22f400b8002)) (q (w 0x24c4c081ff026e 0xb44236400d8df6 0x65c00ac2a70c2a 0x183422f839f0096) (w 0x4c049898103fe 0xdfc0a1800d801a 0x400380110016 0x2c0678005084e))) (q (q (w 0x1a2c17781568017 0xbbc00a40198cd6 0xb4434f40098012 0x24133801d0d36) (w 0x41c08180190026 0x1c13c852d0006 0x140c584270016 0xe01083a70002)) (q (w 0x110c102801708ad 0xdfc0a187c30faa 0x1c13c80030a5a 0x32001c00b0002) (w 0x33c1bf8143084e 0x400380110006 0xbbc09b4003800a 0x120c3a8847b02ea)))) (q (q (q (w 0x22bc1d186090902 0x1d540158177097a 0x1d2c3a6818b0862 0x18043c686cd0e1a) (w 0x13cc00987ad0c52 0x132c3a987570dee 0xb42003c0210e9e 0x1f0c3ea84bb115e)) (q (w 0x1d4c0098001000e 0x1437b84f30e9e 0xfa003c0030eae 0xac0bb84bd073e) (w 0x1b34386874b0eaa 0x1eb431486010f1a 0x1d4c009863d0bd2 0x1bdc279874f0996))) (q (q (w 0x1c0678757000a 0xe000842b0006 0xf402c8023001d 0x1400081a50026) (w 0x8ac13f8225043a 0x109c05b80030452 0x22bc3f3821d000a 0x48a003c0030456)) (q (w 0x35422e804b0222 0x2600987010dfa 0x113c21c81910729 0x12d41b680751206) (w 0xd8c32084bb0a8e 0x22bc010827f043a 0x2e0f880030456 0x1dbc33088290d05))))) (q (q (q (q (w 0x35400584f30ef2 0x4e400480330fce 0x10bc0ba81bd0376 0x9f40f882db0f0a) (w 0x8741158021115e 0x2e00080050006 0x1ac01784570331 0x12d41b2836d00ea)) (q (w 0xd8c32084bb0a8e 0x4d2006c8af0fce 0x1f5c406845707aa 0xe0c311862101e6) (w 0x12d425d85eb09ce 0x11c00682d506da 0x4e4004800b0096 0x10bc0ba81bb037a))) (q (q (w 0x1c0f8878505b6 0x401087e7115e 0x9fc13e821d000a 0x1e00182750456) (w 0x185c340845d0f95 0xedc3c7848f0f22 0x261a480b70f5a 0x12f408382dd00c5)) (q (w 0x354354802d08ba 0x1c0c33588330926 0x16438287010dfa 0x241a480130102) (w 0x14213809302be 0x9fc13e8225043a 0x1c00182290456 0x12d41c0817a8013)))) (q (q (q (w 0xdac04381f10126 0x8ac00380090017 0x230c3d040078006 0x133406984bb08ae) (w 0x1c4036806501e2 0xe5c10d8021115e 0x9fc10e81f10016 0x10cc0c982750456)) (q (w 0x5240dd829702ea 0x4003809b04fa 0x10a003c0030452 0x8ac10e81770016) (w 0x1d5c27987530006 0x1400386f70026 0xe400588368013 0x5940ba84330ea2))) (q (w 0x52404d81bb0846 0x1d4c37b85fd0012 0x8ac11480070eae 0x14001822504fa) (w 0xef0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h60 h69 h73 h91 h96 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s932943 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1323 82),(R u63 Z2392 63),Z3826⟩,⟨Z519,(R u128 (R u96 Z1652 96) 128),Z2753,Z3937⟩,⟨Z779,(R u34 Z1906 34),Z3182,(R Z4061 u120 120)⟩,⟨Z1076,(R u98 Z2157 98),Z3594,Z1076⟩⟩,⟨⟨(R u1 Z206 1),(R u60 Z1414 60),(R Z2461 u64 64),Z3863⟩,⟨Z612,Z1754,(R Z2885 u64 64),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1981 u55 55),Z3318,Z4109⟩,⟨(R u82 Z1121 82),Z2224,Z3654,(R u82 Z1121 82)⟩⟩,⟨⟨Z314,Z1478,(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨Z654,(R u34 Z1800 34),(R u60 Z2977 60),(R Z3980 u126 126)⟩,⟨(R Z941 u27 27),Z2028,Z3462,Z4127⟩,⟨Z1182,Z2276,Z3722,Z1182⟩⟩,⟨⟨Z404,(R u96 Z1529 96),(R u60 Z2655 60),(R Z3917 u126 126)⟩,⟨Z726,Z1854,(R u60 Z3091 60),Z4026⟩,⟨(R u82 Z1011 82),Z2093,Z3521,(R Z4146 u120 120)⟩,⟨(R (R Z1259 u9 9) u27 27),Z2333,Z3773,(R (R Z1259 u9 9) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1369 91),(R u63 Z2399 63),Z3830⟩,⟨(R u91 Z544 91),(R u34 (R u1 Z1668 1) 34),Z2778,Z3943⟩,⟨Z786,(R u34 Z1918 34),(R Z3198 u64 64),Z4081⟩,⟨(R u18 Z1089 18),Z2179,Z3612,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u91 Z1425 91) 96),Z2512,Z3873⟩,⟨Z620,Z1766,Z2933,Z3965⟩,⟨(R u18 Z894 18),Z1997,Z3327,Z4114⟩,⟨Z1132,Z2230,Z3680,Z1132⟩⟩,⟨⟨Z335,(R (R Z1496 u95 95) u125 125),(R Z2615 u55 55),Z3897⟩,⟨(R u73 Z663 73),Z1824,(R u63 (R u60 Z3019 60) 63),Z3995⟩,⟨(R u91 Z961 91),Z2044,Z3467,(R Z4132 u126 126)⟩,⟨Z1198,Z2295,Z3738,Z1198⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1551 u126 126),(R (R Z2699 u120 120) u124 124),Z3922⟩,⟨Z749,Z1868,(R (R u60 Z3096 60) u64 64),(R Z4030 u120 120)⟩,⟨Z1037,(R u73 Z2103 73),Z3539,Z4153⟩,⟨(R u73 Z1267 73),Z2343,Z3787,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u91 Z1388 91) u95 95),Z2446,Z3837⟩,⟨(R u73 Z551 73),(R u34 (R Z1729 u2 2) 34),Z2871,Z3950⟩,⟨Z805,(R u98 Z1937 98),(R u63 Z3237 63),(R Z4095 u120 120)⟩,⟨(R u82 Z1107 82),Z2196,Z3633,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1447,(R (R Z2538 u81 81) u97 97),Z3877⟩,⟨Z632,Z1777,(R (R Z2959 u123 123) u125 125),Z3971⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),Z3337,Z4118⟩,⟨(R Z1153 u55 55),(R u60 Z2239 60),Z3686,(R Z1153 u55 55)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1507,Z2636,Z3907⟩,⟨Z705,(R u98 Z1829 98),(R u63 Z3030 63),(R Z4009 u120 120)⟩,⟨(R u18 Z972 18),Z2064,Z3495,(R Z4136 u112 112)⟩,⟨(R u96 Z1213 96),Z2302,Z3758,(R u96 Z1213 96)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1574 u27 27) u32 32),(R Z2722 u55 55),Z3929⟩,⟨Z755,Z1880,(R u63 Z3127 63),Z4053⟩,⟨Z1048,(R u34 Z2125 34),Z3546,(R Z4158 u120 120)⟩,⟨(R u91 (R u73 Z1277 73) 91),Z2351,Z3801,(R u91 (R u73 Z1277 73) 91)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z2456 u64 64),Z3859⟩,⟨Z571,(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z3954⟩,⟨(R u96 Z811 96),(R u98 Z1948 98),(R u63 Z3243 63),(R Z4105 u112 112)⟩,⟨(R u82 Z1114 82),(R (R Z2219 u111 111) u123 123),Z3641,(R u82 Z1114 82)⟩⟩,⟨⟨Z307,Z1469,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z647,(R (R Z1794 u67 67) u97 97),(R (R Z2964 u123 123) u125 125),Z3975⟩,⟨Z917,Z2019,Z3375,(R Z4123 u126 126)⟩,⟨Z1161,(R u60 Z2243 60),Z3716,Z1161⟩⟩,⟨⟨Z400,Z1520,(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨Z721,(R u98 Z1839 98),(R u60 Z3079 60),Z4022⟩,⟨(R u82 Z998 82),(R Z2086 u9 9),Z3505,Z4141⟩,⟨(R Z1231 u120 120),(R (R Z2326 u111 111) u125 125),Z3762,(R Z1231 u120 120)⟩⟩,⟨⟨(R u73 Z486 73),(R u128 (R u96 Z1648 96) 128),(R (R Z2747 u119 119) u125 125),Z3933⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1900 u69 69) u97 97),(R u63 Z3137 63),Z4057⟩,⟨Z1064,(R u98 Z2148 98),Z3585,(R (R Z4164 u120 120) u126 126)⟩,⟨(R u18 Z1293 18),(R (R Z2381 u112 112) u126 126),Z3808,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1329 82),(R u63 Z2394 63),Z3827⟩,⟨Z530,(R u96 (R Z1653 u95 95) 96),Z2755,(R Z3939 u126 126)⟩,⟨Z781,(R u34 Z1910 34),Z3183,Z4062⟩,⟨(R u18 Z1077 18),(R u98 Z2160 98),Z3595,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1415 u27 27) u32 32),Z2488,Z3864⟩,⟨Z614,Z1756,Z2912,(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u55 55),Z3319,(R Z4110 u120 120)⟩,⟨Z1126,(R u60 Z2226 60),Z3658,Z1126⟩⟩,⟨⟨Z317,Z1481,(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R u73 Z656 73),(R u34 Z1802 34),(R u60 Z2978 60),Z3981⟩,⟨(R u91 Z948 91),Z2029,Z3463,Z4128⟩,⟨Z1186,Z2282,Z3733,Z1186⟩⟩,⟨⟨Z405,Z1534,(R u60 Z2656 60),Z3918⟩,⟨Z735,Z1856,(R (R u60 Z3092 60) u64 64),Z4027⟩,⟨(R u82 Z1012 82),Z2096,Z3525,Z4147⟩,⟨(R u91 Z1262 91),Z2335,Z3774,(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u91 Z1370 91),(R u63 Z2401 63),Z3831⟩,⟨Z545,(R u34 (R u1 Z1669 1) 34),Z2789,Z3945⟩,⟨Z790,(R u34 Z1924 34),(R Z3199 u64 64),Z4083⟩,⟨(R u18 Z1094 18),Z2191,Z3613,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z270 u2 2),(R u96 (R u91 Z1426 91) 96),Z2513,Z3874⟩,⟨Z621,Z1768,Z2934,Z3967⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3328,(R Z4115 u112 112)⟩,⟨Z1134,(R u60 Z2231 60),Z3682,Z1134⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),(R Z2616 u55 55),Z3900⟩,⟨Z674,(R u98 Z1826 98),(R u63 (R u60 Z3023 60) 63),Z3997⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2061 u112 112) u120 120),Z3488,(R Z4133 u112 112)⟩,⟨Z1201,Z2297,Z3739,Z1201⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u63 Z1568 63),Z2700,Z3924⟩,⟨Z750,Z1872,(R (R u60 Z3097 60) u64 64),Z4031⟩,⟨Z1038,(R u73 Z2106 73),Z3540,(R Z4154 u120 120)⟩,⟨Z1268,Z2345,Z3789,Z1268⟩⟩⟩,⟨⟨⟨Z159,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2448,Z3840⟩,⟨(R u91 (R u73 Z554 73) 91),(R u98 Z1735 98),Z2872,Z3951⟩,⟨(R u96 Z806 96),(R u98 Z1938 98),(R u63 Z3239 63),Z4097⟩,⟨(R u82 Z1108 82),Z2198,Z3635,(R u82 Z1108 82)⟩⟩,⟨⟨Z300,Z1449,(R (R Z2539 u81 81) u97 97),Z3878⟩,⟨Z633,Z1778,(R (R Z2960 u123 123) u125 125),(R Z3972 u112 112)⟩,⟨(R u82 Z910 82),Z2011,Z3339,Z4119⟩,⟨(R Z1154 u55 55),(R u60 Z2240 60),Z3697,(R Z1154 u55 55)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1509,(R (R Z2641 u119 119) u123 123),Z3908⟩,⟨Z718,(R u98 Z1836 98),(R u63 Z3035 63),Z4011⟩,⟨(R u18 Z981 18),Z2065,Z3496,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u96 Z1216 96),(R (R Z2323 u111 111) u125 125),Z3759,(R u96 Z1216 96)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u96 Z1644 96),(R Z2724 u55 55),Z3930⟩,⟨(R Z772 u111 111),Z1881,(R u63 Z3128 63),Z4054⟩,⟨Z1051,(R u34 Z2134 34),Z3551,Z4159⟩,⟨(R u73 Z1280 73),Z2362,Z3803,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2458 u64 64),Z3860⟩,⟨Z573,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2881 u55 55) u64 64),Z3955⟩,⟨(R u96 Z815 96),(R u98 Z1950 98),(R u63 Z3246 63),Z4106⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3642,(R u82 Z1115 82)⟩⟩,⟨⟨Z308,Z1470,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z648,(R (R Z1795 u67 67) u97 97),Z2965,Z3976⟩,⟨Z924,Z2020,Z3456,(R Z4124 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3718,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z401,(R Z1521 u32 32),Z2647,Z3913⟩,⟨Z723,(R u98 Z1840 98),(R u60 Z3080 60),Z4023⟩,⟨(R u82 Z999 82),(R Z2088 u9 9),Z3506,Z4142⟩,⟨Z1235,(R (R Z2328 u111 111) u125 125),Z3763,Z1235⟩⟩,⟨⟨Z497,(R u96 Z1649 96),(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1901 u69 69) u97 97),(R u63 Z3138 63),Z4058⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2151 98),Z3586,(R Z4166 u126 126)⟩,⟨(R u18 Z1299 18),(R u63 Z2385 63),Z3809,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1332 82),(R u63 Z2396 63),Z3828⟩,⟨(R u91 (R u73 Z541 73) 91),(R u34 (R u1 Z1663 1) 34),Z2767,Z3940⟩,⟨Z782,(R u34 Z1911 34),Z3194,(R Z4064 u126 126)⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3596,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u91 Z1421 91) 96),Z2499,Z3866⟩,⟨Z616,Z1763,Z2920,Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u55 55),Z3321,Z4111⟩,⟨Z1129,Z2228,Z3661,Z1129⟩⟩,⟨⟨Z320,Z1490,Z2594,Z3895⟩,⟨(R u73 Z657 73),(R u34 Z1810 34),Z3001,Z3985⟩,⟨Z950,Z2031,Z3464,(R Z4129 u120 120)⟩,⟨Z1189,Z2283,Z3735,Z1189⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u96 Z1538 96),(R u60 Z2664 60),Z3919⟩,⟨Z747,Z1866,(R (R u60 Z3093 60) u64 64),Z4028⟩,⟨Z1023,(R u73 Z2100 73),Z3536,Z4148⟩,⟨(R u91 (R u73 Z1264 73) 91),Z2339,Z3784,(R u91 (R u73 Z1264 73) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u91 Z1375 91),(R u63 Z2402 63),Z3833⟩,⟨(R u91 Z548 91),(R u34 Z1719 34),(R (R Z2800 u120 120) u126 126),Z3947⟩,⟨Z792,(R u98 Z1932 98),(R Z3200 u64 64),(R Z4085 u112 112)⟩,⟨(R u18 Z1095 18),Z2193,Z3620,(R u18 Z1095 18)⟩⟩,⟨⟨Z287,(R u96 Z1432 96),Z2525,Z3875⟩,⟨Z622,Z1769,Z2935,Z3969⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),Z3333,Z4116⟩,⟨Z1135,(R u60 Z2233 60),Z3683,Z1135⟩⟩,⟨⟨Z346,(R (R Z1499 u95 95) u125 125),(R Z2619 u55 55),Z3902⟩,⟨Z694,(R u98 Z1827 98),(R u63 (R u60 Z3024 60) 63),(R Z3999 u112 112)⟩,⟨Z970,(R (R Z2062 u112 112) u120 120),Z3489,(R Z4134 u112 112)⟩,⟨(R Z1203 u32 32),Z2299,Z3745,(R Z1203 u32 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u63 Z1569 63),Z2706,Z3926⟩,⟨Z751,Z1874,(R u63 Z3125 63),(R Z4033 u126 126)⟩,⟨Z1043,(R u73 Z2109 73),Z3542,Z4155⟩,⟨(R u91 (R u73 Z1273 73) 91),Z2348,Z3791,(R u91 (R u73 Z1273 73) 91)⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2450,Z3854⟩,⟨(R u91 Z557 91),(R u98 Z1736 98),Z2875,(R Z3952 u112 112)⟩,⟨Z808,(R u98 Z1942 98),(R u63 Z3240 63),Z4103⟩,⟨(R u82 Z1109 82),Z2211,Z3637,(R u82 Z1109 82)⟩⟩,⟨⟨Z304,Z1455,(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨Z634,Z1780,(R (R Z2961 u123 123) u125 125),Z3973⟩,⟨(R u82 Z914 82),Z2014,Z3341,(R Z4120 u120 120)⟩,⟨(R Z1155 u55 55),Z2241,Z3703,(R Z1155 u55 55)⟩⟩,⟨⟨Z353,Z1510,(R (R Z2642 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨Z719,(R u98 Z1837 98),(R u60 Z3073 60),Z4018⟩,⟨Z995,Z2067,Z3498,(R Z4138 u112 112)⟩,⟨(R u96 Z1222 96),(R Z2324 u111 111),Z3760,(R u96 Z1222 96)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u128 (R u96 Z1645 96) 128),Z2732,(R Z3931 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),Z1886,(R u63 Z3135 63),Z4055⟩,⟨Z1053,(R u34 Z2137 34),Z3553,(R Z4161 u126 126)⟩,⟨Z1288,Z2364,Z3805,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1394,(R Z2459 u64 64),Z3861⟩,⟨Z610,Z1746,(R (R Z2883 u55 55) u64 64),Z3956⟩,⟨(R u96 Z817 96),Z1958,(R (R u63 (R Z3247 u55 55) 63) u64 64),Z4107⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3644,(R u82 Z1119 82)⟩⟩,⟨⟨Z309,Z1471,(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R u73 Z650 73),(R (R Z1796 u67 67) u97 97),(R u60 Z2966 60),(R Z3977 u120 120)⟩,⟨Z936,Z2021,Z3458,Z4125⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z3719,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R u96 Z1527 96),(R u60 Z2652 60),(R Z3914 u120 120)⟩,⟨Z724,(R u98 Z1841 98),(R u60 Z3085 60),Z4024⟩,⟨(R u82 Z1000 82),(R Z2089 u9 9),Z3510,Z4144⟩,⟨Z1242,Z2329,Z3764,Z1242⟩⟩,⟨⟨Z512,(R u128 (R u96 Z1650 96) 128),(R (R Z2750 u119 119) u125 125),Z3935⟩,⟨Z777,(R (R Z1903 u69 69) u97 97),(R u63 Z3139 63),Z4059⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2152 98),Z3589,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1303 18),(R u63 Z2388 63),Z3817,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1334 82),(R u63 Z2398 63),Z3829⟩,⟨(R u73 Z542 73),(R u34 (R u1 Z1666 1) 34),Z2768,Z3941⟩,⟨Z784,(R u34 Z1916 34),Z3195,Z4079⟩,⟨(R u18 Z1087 18),Z2170,Z3601,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u91 Z1423 91),Z2511,Z3868⟩,⟨Z618,Z1765,Z2922,Z3963⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,Z3325,(R Z4113 u126 126)⟩,⟨Z1130,(R u60 Z2229 60),Z3670,Z1130⟩⟩,⟨⟨Z334,(R (R Z1495 u95 95) u125 125),Z2603,Z3896⟩,⟨Z660,(R u34 Z1811 34),(R (R Z3017 u124 124) u126 126),Z3993⟩,⟨(R u91 Z952 91),Z2041,Z3465,Z4130⟩,⟨Z1192,Z2286,Z3737,Z1192⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u96 Z1540 96),(R u60 Z2665 60),Z3920⟩,⟨Z748,Z1867,(R (R u60 Z3094 60) u64 64),Z4029⟩,⟨Z1025,Z2102,Z3538,(R Z4152 u126 126)⟩,⟨(R u91 Z1265 91),Z2341,Z3786,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u91 Z1381 91),Z2440,Z3835⟩,⟨(R u91 (R u73 Z550 73) 91),(R u34 Z1720 34),(R (R Z2805 u120 120) u126 126),Z3949⟩,⟨Z795,(R u98 Z1936 98),(R Z3201 u64 64),Z4091⟩,⟨(R u82 Z1103 82),Z2195,Z3632,(R u82 Z1103 82)⟩⟩,⟨⟨Z288,(R u96 Z1437 96),(R (R Z2537 u81 81) u97 97),Z3876⟩,⟨Z628,Z1770,Z2958,Z3970⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z3335,Z4117⟩,⟨(R Z1151 u55 55),(R u60 Z2235 60),Z3684,(R Z1151 u55 55)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1500,(R Z2620 u55 55),Z3906⟩,⟨Z695,(R u98 Z1828 98),(R u63 Z3029 63),Z4005⟩,⟨(R u18 Z971 18),(R (R Z2063 u112 112) u120 120),Z3493,(R Z4135 u112 112)⟩,⟨(R u96 Z1210 96),Z2300,Z3756,(R u96 Z1210 96)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u63 Z1573 63),(R Z2721 u55 55),Z3928⟩,⟨Z752,Z1877,(R u63 Z3126 63),Z4051⟩,⟨Z1044,(R u34 Z2119 34),Z3543,(R Z4157 u126 126)⟩,⟨(R u91 Z1274 91),Z2349,Z3792,(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R u91 Z1391 91) u123 123),Z2453,Z3858⟩,⟨Z565,(R u98 Z1737 98),Z2878,Z3953⟩,⟨(R u96 Z809 96),(R u98 Z1943 98),(R u63 Z3242 63),Z4104⟩,⟨(R u82 Z1113 82),(R (R Z2217 u111 111) u123 123),Z3639,(R u82 Z1113 82)⟩⟩,⟨⟨Z305,Z1464,(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨(R u73 Z645 73),Z1789,(R Z2962 u123 123),Z3974⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2016,Z3352,Z4121⟩,⟨Z1156,(R u60 Z2242 60),Z3706,Z1156⟩⟩,⟨⟨Z391,Z1519,(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨Z720,(R u98 Z1838 98),(R u60 Z3075 60),Z4020⟩,⟨(R u82 Z997 82),Z2076,Z3500,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u96 Z1225 96),(R (R Z2325 u111 111) u125 125),Z3761,(R u96 Z1225 96)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u128 (R u96 Z1647 96) 128),Z2745,Z3932⟩,⟨(R (R Z774 u95 95) u111 111),Z1892,(R u63 Z3136 63),(R Z4056 u112 112)⟩,⟨Z1058,(R u98 Z2145 98),Z3582,(R Z4162 u120 120)⟩,⟨(R u18 Z1290 18),(R (R Z2376 u112 112) u126 126),Z3806,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u60 Z1410 60),(R Z2460 u64 64),Z3862⟩,⟨Z611,Z1752,(R (R Z2884 u55 55) u64 64),(R Z3957 u120 120)⟩,⟨(R u96 Z820 96),(R Z1979 u55 55),Z3317,Z4108⟩,⟨(R u82 Z1120 82),Z2223,Z3651,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,Z1473,(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R u73 Z651 73),Z1799,(R u60 Z2969 60),Z3978⟩,⟨(R Z938 u27 27),Z2025,Z3460,Z4126⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2275 u112 112) u124 124),Z3721,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z403,(R u96 Z1528 96),Z2653,Z3915⟩,⟨Z725,Z1852,(R u60 Z3086 60),(R Z4025 u112 112)⟩,⟨(R u82 Z1010 82),Z2091,Z3517,(R Z4145 u120 120)⟩,⟨(R (R Z1256 u9 9) u27 27),Z2332,Z3765,(R (R Z1256 u9 9) u27 27)⟩⟩,⟨⟨Z517,(R u128 (R u96 Z1651 96) 128),(R (R Z2752 u119 119) u125 125),(R Z3936 u120 120)⟩,⟨Z778,Z1905,(R u63 Z3140 63),Z4060⟩,⟨(R (R Z1075 u69 69) u81 81),(R u98 Z2154 98),Z3591,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R u63 Z2390 63),Z3823,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
