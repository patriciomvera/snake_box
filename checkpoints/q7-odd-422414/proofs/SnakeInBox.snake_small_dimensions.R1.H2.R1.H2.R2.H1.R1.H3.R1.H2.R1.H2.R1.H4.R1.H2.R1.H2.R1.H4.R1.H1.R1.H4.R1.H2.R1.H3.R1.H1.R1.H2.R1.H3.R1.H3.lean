import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 119856968712216) (lf 155659) (lf 155659)) (lf 1384489) (lf 58829979639883) (lf 110016824868412175078228012)) (node (node (lf 113811198828687) (lf 1425475) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 123709085573265) (lf 991335)) (node (node (lf 118209782145159) (lf 128656685744206) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 15101239449) (lf 3260709)) (node (lf 88521357615255) (lf 1532079) (lf 1585320401323032608) (lf 3342691))) (node (node (node (lf 13355835527) (lf 126454307012636) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 129207314768011) (lf 62129722695761)) (node (node (lf 3422724115) (lf 117659958689846) (lf 3422724115) (lf 3422724115)) (lf 92487031301390908245950482) (lf 102158438002440724053245970) (lf 16712114361)) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433495704) (lf 1558295504352788506) (lf 3506491)) (node (lf 53330676293663) (lf 12953460897) (lf 1892455) (lf 3457393))) (node (node (node (lf 5033517067) (lf 128653464518686) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 14832738445) (lf 7852679267)) (node (node (lf 15944596496403) (lf 12483076154) (lf 15944596496403) (lf 15944596496403)) (lf 7852171285) (lf 7852433491) (lf 3187075)) (node (node (lf 120407060603027) (lf 128658296356966) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 68725718605901) (lf 3342663)) (node (lf 123705863938193) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 43431850270727) (lf 15033172003) (lf 43431850270727) (lf 43431850270727)) (lf 97318524477583) (lf 53331750412361) (lf 68727329415221)) (node (node (lf 30238650327047) (lf 136352327729216) (lf 30238650327047) (lf 30238650327047)) (lf 12282388647) (lf 5839052823) (lf 3490073)) (node (lf 103914654638235) (lf 139100906021037) (lf 123709890928797) (lf 3391835)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1630362445917274154) (lf 119856431841296)))) (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 99739700883462732043010058) (lf 132507057873069)) (node (node (lf 44533509398537) (lf 15033811040) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 132505178579089) (lf 942167)) (node (node (lf 31337759301653) (lf 138552290541646) (lf 31337759301653) (lf 31337759301653)) (lf 101717107875993) (lf 16711950489) (lf 3244331)) (node (lf 10671546511) (lf 1433759) (lf 15101304993) (lf 3359083))) (node (node (node (lf 40133852209159) (lf 138548935098396) (lf 40133852209159) (lf 40133852209159)) (lf 129205167038635) (lf 1679437) (lf 1657386792259289136)) (node (node (lf 3422773267) (lf 126456051843126) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 120410819158163) (lf 1711436585663037500)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001642) (lf 120960977617098) (lf 3408193)) (node (lf 35736342732817) (lf 680003) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 13624270987) (lf 138549069316126) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 44535523139655) (lf 7718199347)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 16443154611) (lf 7852433429) (lf 3293443)) (node (node (lf 120407194820747) (lf 138553901154406) (lf 120407194820747) (lf 120407194820747)) (lf 68723839311931) (lf 68725987057741) (lf 3342667)) (node (lf 123708011454609) (lf 127007486189767) (lf 136904835915977) (lf 3539325))) (node (node (node (lf 87420906365067) (lf 15704342563) (lf 87420906365067) (lf 87420906365067)) (lf 11745452175) (lf 62127843434513) (lf 139104933028083)) (node (node (lf 100615582834835) (lf 14630469699) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 14430036119) (lf 3391773)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 139103053717661) (lf 3318163)) (node (lf 1482925) (lf 7047094345) (lf 129758144512202) (lf 131951059927056)))) (node (node (node (node (lf 89070240874630) (lf 11678220316) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 6493974569610265067656) (lf 16107552880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 132506252353681) (lf 712759)) (node (node (lf 10330428900450345598984) (lf 126458199326806) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136902151184565) (lf 1117010369560772760) (lf 3195187)) (node (lf 18144022470673) (lf 1441187618913452080) (lf 106994141352965631956762658) (lf 3539307))) (node (node (node (lf 110511187435657) (lf 102265185058846) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 14027432139) (lf 132506789224625)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 8929061900174174208146) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 50029859659787) (lf 128657893703776) (lf 50029859659787) (lf 50029859659787)) (lf 12685107379) (lf 120410617757850) (lf 3522881)) (node (lf 53330676293657) (lf 1679561) (lf 1044962122311188646) (lf 3252619))) (node (node (node (lf 9887797121270329483274) (lf 12215148598) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15906250925) (lf 1504246261309030414) (lf 133605898215603)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 16443220149) (lf 1810645) (lf 3514795)) (node (node (lf 6862900449933387776138) (lf 133057014022256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 35738221977629) (lf 139103322218715) (lf 3539279)) (node (lf 352291) (lf 127007083520135) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 113809185431687) (lf 16241680498) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 101553310987325458780586000) (lf 139104664576181)) (node (node (lf 118208171548823) (lf 16241279043) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023607) (lf 14430150809) (lf 3408159)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 9298167940976811344028) (lf 3473761)) (node (lf 127005875314855) (lf 1646791) (lf 1062978719843958954) (lf 85772107743256)))) (node (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 129206375243915) (lf 1080994218401956012)) (node (node (lf 7674638256168252850312) (lf 102266795671606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 1728595) (lf 8121131065)) (node (node (lf 12416458905) (lf 136353804124246) (lf 12416458905) (lf 12416458905)) (lf 136901614182553) (lf 50033349713947) (lf 3211577)) (node (lf 35736342749209) (lf 12953559225) (lf 827491) (lf 3342701))) (node (node (node (lf 1812062219) (lf 117658348077086) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 14832771277) (lf 132506990543024)) (node (node (lf 12013756563) (lf 113262180548666) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 85231410240267290920763402) (lf 138553498501216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 103916399648923) (lf 68725987057755) (lf 3227973)) (node (lf 123705863954577) (lf 1630279) (lf 62129454243913) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 114363102445710) (lf 1099011914909499570)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 3691405335) (lf 16443416725) (lf 3277077)) (node (node (lf 51131384569877) (lf 138555109113976) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472891) (lf 139103053766861) (lf 3342675)) (node (lf 1400995) (lf 127008023044231) (lf 1925227) (lf 105562780467216))) (node (node (node (lf 113810124955787) (lf 16912769148) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446929) (lf 123709085573321) (lf 1117027414004367540)) (node (node (lf 118208171532435) (lf 119860592590926) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 16711868617) (lf 3522847)) (node (lf 17044242358287) (lf 1581239) (lf 1843297) (lf 3162467)) (node (lf 127005875298439) (lf 15638077641) (lf 62129722712109) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123155503644696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 50033081278475) (lf 110016824881924623227781164)) (node (node (lf 6420178585566483398790) (lf 13825851470) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 132505178595473) (lf 991319)) (node (node (lf 6715326495144419672198) (lf 131955220676686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297269) (lf 16711852185) (lf 3309861)) (node (lf 10805829787) (lf 1532063) (lf 193520556703776) (lf 3211625))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 981897982156300426) (lf 1657386792527921232)) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (lf 133602945179827) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 50029859676187) (lf 128657491050586) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 121510733439179) (lf 3522875)) (node (lf 18143888220177) (lf 106115557171361) (lf 7047274595) (lf 3482023))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 15906480269) (lf 7852679251)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 12416622771) (lf 5704933397) (lf 3195139)) (node (node (lf 120407060603019) (lf 131956831289446) (lf 120407060603019) (lf 120407060603019)) (lf 35738222026805) (lf 51133398229021) (lf 3375433)) (node (lf 123708011454621) (lf 56630151012359) (lf 136905372803303) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 15033720928) (lf 43432789811215) (lf 43432789811215)) (lf 11879702671) (lf 62127843434569) (lf 68727597867093)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 12282388631) (lf 1540278906820018198) (lf 3522841)) (node (lf 121506840682651) (lf 139100906021021) (lf 139103322218701) (lf 3473755)) (node (lf 1417379) (lf 5436416071) (lf 1630361895557480490) (lf 123154966773776)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 99740291179273090748661770) (lf 139104127639757)) (node (node (lf 114908697059469) (lf 1425509) (lf 114908697059469) (lf 114908697059469)) (lf 106114751733905) (lf 132506252353737) (lf 942135)) (node (node (lf 31337759285257) (lf 119861129461846) (lf 31337759285257) (lf 31337759285257)) (lf 136901614297257) (lf 16711753881) (lf 3309867)) (node (lf 720663361889681550) (lf 864793395251757214) (lf 15101206689) (lf 3391851))) (node (node (node (lf 40134926082057) (lf 10940039198) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498123) (lf 6241787981) (lf 132507057856721)) (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 133604958691475) (lf 1711436585662906428)) (node (node (lf 32437673615379) (lf 138553095848026) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272303001626) (lf 120960977617050) (lf 3440961)) (node (lf 53330676293661) (lf 811075) (lf 127008828350631) (lf 3309941))) (node (node (node (lf 11476885643) (lf 1425443) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 44535523139599) (lf 134706483716307)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 1745107) (lf 3326211)) (node (node (lf 120409073901723) (lf 131957099724906) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 68725987057693) (lf 3359055)) (node (lf 7084274890716363292816) (lf 113812943986823) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 113809185431691) (lf 16107044899) (lf 113809185431691) (lf 113809185431691)) (lf 11745419407) (lf 62128917192781) (lf 136905641320661)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558581) (lf 118211594469526) (lf 3490077)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 139103053652125) (lf 3375457)) (node (lf 98967590600866) (lf 5436416009) (lf 129758144512170) (lf 133050571571216)))) (node (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 113813212455051) (lf 139104396091565)) (node (node (lf 7674566190327676371080) (lf 16241770610) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 13798705061769037660214)) (node (node (lf 84122774184073) (lf 128657222615126) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280857) (lf 1117015867118911640) (lf 3309875)) (node (lf 35736342749213) (lf 1441187618913452064) (lf 133606435250403) (lf 3178861))) (node (node (node (lf 900812294115631238) (lf 105563719991326) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 14832738507) (lf 132506990739664)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 50031738740763) (lf 131956428636256) (lf 50031738740763) (lf 50031738740763)) (lf 12685107371) (lf 1810525) (lf 3547567)) (node (lf 53330676293649) (lf 1745097) (lf 127558852591782) (lf 3277175))) (node (node (node (lf 86321394720907) (lf 12482723875) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 1504245711217672206) (lf 134156727894226)) (node (node (lf 17044108140563) (lf 119859653066816) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 2007253) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 136355548954736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311925) (lf 123709890977949) (lf 3293521)) (node (lf 417827) (lf 127008023109831) (lf 1080992019110232232) (lf 11678122000))) (node (node (node (lf 96217938927759) (lf 16643981347) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446957) (lf 123709085573325) (lf 134706483601589)) (node (node (lf 100615582834823) (lf 16643981379) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 15101255881) (lf 3440927)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3490145)) (node (lf 127004935774343) (lf 15638012103) (lf 129207784521898) (lf 86871619387416)))) (node (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 129207314800843) (lf 1135037413930401964)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32439284441139) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 12416393353) (lf 138552827412566) (lf 12416393353) (lf 12416393353)) (lf 7084382990303170461848) (lf 1558296054712647754) (lf 3359035)) (node (lf 53328528793625) (lf 12953559217) (lf 860261) (lf 3285391))) (node (node (node (lf 2885804043) (lf 119857371365406) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 15906513101) (lf 132506722107568)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 1089990970954113170) (lf 139104060407996)) (node (node (lf 87421711769747) (lf 15435874405) (lf 87421711769747) (lf 87421711769747)) (lf 12550824107) (lf 53332555816989) (lf 3293509)) (node (lf 123708011454623) (lf 47834058006599) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 113813011087502) (lf 133605831098546)) (node (node (lf 47832447000599) (lf 128655746220096) (lf 47832447000599) (lf 47832447000599)) (lf 11437233557518980268054) (lf 1761367) (lf 3211543)) (node (lf 85835946946058649289785356) (lf 103916399665309) (lf 121510733389981) (lf 3359063)) (node (lf 1466531) (lf 963883583378350214) (lf 59930564976683) (lf 9664225296))) (node (node (node (lf 113811198697611) (lf 12215238710) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 132505178595529) (lf 1135041812513849524)) (node (node (lf 118209782145171) (lf 123159127523406) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023593) (lf 14430052505) (lf 3178789)) (node (lf 1288047087694594070) (lf 1581231) (lf 53332555735073) (lf 3195235)) (node (lf 6715398561535624495238) (lf 1908937) (lf 68726792478765) (lf 105563317338136))))) (node (node (node (node (node (lf 1138823) (lf 126454038577176) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 58829174300683) (lf 139104396091627)) (node (node (lf 7600842271574514024582) (lf 14362722390) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751766673) (lf 132506252353741) (lf 991287)) (node (node (lf 7896026205551422750854) (lf 133054732320846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 16711950537) (lf 3326245)) (node (lf 10805829775) (lf 1499311) (lf 1585320401323032608) (lf 3309929))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 1053955576194228362) (lf 1657386792527921200)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 133605092925651) (lf 2072701)) (node (node (lf 32437539397651) (lf 131956025983066) (lf 32437539397651) (lf 32437539397651)) (lf 33539064487963) (lf 121510733373595) (lf 3350935)) (node (lf 35736342732825) (lf 581699) (lf 6913024071) (lf 3506545))) (node (node (node (lf 10403045515) (lf 133051511095326) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 8707854109071898132620) (lf 7852679219)) (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 12685058227) (lf 7852499029) (lf 3227907)) (node (node (lf 120409073885339) (lf 133056342933606) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 68725718605853) (lf 3424585)) (node (lf 123705863905425) (lf 98531217821732469624815622) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 43432789794827) (lf 15435874339) (lf 43432789794827) (lf 43432789794827)) (lf 11745452199) (lf 62128917192783) (lf 68727597867061)) (node (node (lf 84023517546404981246148614) (lf 13825065027) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12282290327) (lf 14430134471) (lf 3244315)) (node (lf 86322065875085) (lf 106115557138589) (lf 123709890863261) (lf 3490139)) (node (lf 1417385) (lf 7047028807) (lf 130307900334283) (lf 126453501706256)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 99740291233316286277107722) (lf 139104127639725)) (node (node (lf 114910844559501) (lf 15436464230) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607913) (lf 123709085524113) (lf 843863)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297241) (lf 1117015867253227720) (lf 3326251)) (node (lf 1318945) (lf 1581121) (lf 123709823778976) (lf 3457387))) (node (node (node (lf 84122371432583) (lf 11678236702) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 6241755149) (lf 132507057856689)) (node (node (lf 5570453523) (lf 131953610063926) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 133605361377491) (lf 1711436585126035516)) (node (node (lf 50029859659795) (lf 15033213024) (lf 50029859659795) (lf 50029859659795)) (lf 1414163272302936090) (lf 120960977551514) (lf 3473729)) (node (lf 35736342700049) (lf 696393) (lf 127558852821190) (lf 3342709))) (node (node (node (lf 13624369291) (lf 1425571) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 1504246261309063238) (lf 134706483716275)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 14832804051) (lf 3350935)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860077) (lf 123709890978005) (lf 3408207)) (node (lf 8265006124671624773784) (lf 127008023060679) (lf 128108608430249) (lf 83572547584016))) (node (node (node (lf 87420906365063) (lf 16107462768) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 62128917192777) (lf 136905641320629)) (node (node (lf 87421443301511) (lf 15435874371) (lf 87421443301511) (lf 87421443301511)) (lf 35737953558569) (lf 15101255893) (lf 3522845)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 9298167940976811344076) (lf 3408225)) (node (lf 1368103) (lf 12101532530700077023240) (lf 1062978719843958954) (lf 136349106503696)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 129207314784459) (lf 132507057627309)) (node (node (lf 7674638247921714299016) (lf 16644423800) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 12416393367) (lf 131955757547606) (lf 12416393367) (lf 12416393367)) (lf 106115288604825) (lf 1794139) (lf 3326259)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 128658297348258) (lf 3244397))) (node (node (node (lf 900812294652502150) (lf 10603749406) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 15906480331) (lf 132506990739632)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 50031738707987) (lf 133055940280416) (lf 50031738707987) (lf 50031738707987)) (lf 12685107355) (lf 53332555817045) (lf 3178821)) (node (lf 88521357631633) (lf 1745101) (lf 127008761233574) (lf 3342711))) (node (node (node (lf 95118293082253) (lf 12885426211) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 114363102478534) (lf 134156727894194)) (node (node (lf 17044108140551) (lf 123158187999296) (lf 17044108140551) (lf 17044108140551)) (lf 3825655859) (lf 1745045) (lf 3383707)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 139103053766869) (lf 3162451)) (node (lf 811043) (lf 118211393151111) (lf 1117020816129196200) (lf 100065222246416))) (node (node (node (lf 113810124972175) (lf 16644333688) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 132505178595533) (lf 139104933028053)) (node (node (lf 118207768879239) (lf 16912449603) (lf 118207768879239) (lf 118207768879239)) (lf 35737953542169) (lf 16711950551) (lf 3473695)) (node (lf 1302559) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3514795)) (node (lf 127005875364007) (lf 13490512009) (lf 1941613) (lf 11678187544)))) (node (node (node (node (lf 10134610055) (lf 119857237147676) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 120410416439435) (lf 1135039063399170220)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 63225878470707) (lf 50033618214931) (lf 16712114409)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433594024) (lf 1558296054712647706) (lf 3391803)) (node (lf 35736342749201) (lf 12953559201) (lf 893029) (lf 3375473))) (node (node (node (lf 5033287691) (lf 123155906297886) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 14161436819) (lf 119859250413626) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 87421711769739) (lf 16107044965) (lf 87421711769739) (lf 87421711769739)) (lf 12550824091) (lf 68725718605909) (lf 3342661)) (node (lf 88521223381137) (lf 56630151028807) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 17043571204107) (lf 14630469667) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510351) (lf 1712209) (lf 2007157)) (node (node (lf 30238650327059) (lf 131954281152576) (lf 30238650327059) (lf 30238650327059)) (lf 12416639155) (lf 5839151175) (lf 3375385)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 139103053766813) (lf 3424599)) (node (lf 1859747) (lf 1035941177416278150) (lf 1630362445917470794) (lf 113259361976336))) (node (node (node (lf 113810124955783) (lf 12483674170) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 114912858284177) (lf 1135043461982617780)) (node (node (lf 118208171532423) (lf 13825253454) (lf 118208171532423) (lf 118208171532423)) (lf 66524816023577) (lf 16711868569) (lf 3195173)) (node (lf 1288047087694594062) (lf 1581215) (lf 193520556802128) (lf 3260771)) (node (lf 8486285992611741450374) (lf 1646729) (lf 68727060930637) (lf 113259898847256))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 58829979607051) (lf 132507057873101)) (node (node (lf 1187857) (lf 14631157850) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 123709085556881) (lf 942183)) (node (node (lf 1253401) (lf 136353267253326) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 15101141145) (lf 3162411)) (node (lf 10671579287) (lf 1499295) (lf 15101305041) (lf 3342697))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 1053962173263995018) (lf 1657386792527724592)) (node (node (lf 5570224147) (lf 12214640694) (lf 5570224147) (lf 5570224147)) (lf 133602810945683) (lf 133605361361107) (lf 1711436585663037532)) (node (node (lf 32437539397643) (lf 133055537627226) (lf 32437539397643) (lf 32437539397643)) (lf 33539064422427) (lf 120410684874907) (lf 3375425)) (node (lf 53328528777241) (lf 614467) (lf 128108608643271) (lf 3539313))) (node (node (node (lf 11476787339) (lf 136350046027806) (lf 11476787339) (lf 11476787339)) (lf 7315234829) (lf 1695823) (lf 7718330451)) (node (node (lf 10182981059645553156114) (lf 131953878499386) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12148170901) (lf 6241820693) (lf 3260675)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026781) (lf 68725987057749) (lf 3162443)) (node (lf 123708011454617) (lf 118211393167559) (lf 132506789404841) (lf 3506557))) (node (node (node (lf 43432789794823) (lf 15436374118) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 53331750412305) (lf 112434528969722038816768052)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 828762948696850582) (lf 14430134423) (lf 3375389)) (node (lf 103914386186381) (lf 139101174472885) (lf 139103322218653) (lf 3539291)) (node (lf 1482921) (lf 4899528713) (lf 130307900137643) (lf 128652524994576)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 120410416455883) (lf 130307900154029)) (node (node (lf 114910844690577) (lf 15704899690) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 132505178546321) (lf 843831)) (node (node (lf 10330428900450345598996) (lf 14362124374) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288703129) (lf 1008923978503880856) (lf 3162419)) (node (lf 18144022470681) (lf 35738221944865) (lf 1859683) (lf 3506539))) (node (node (node (lf 92919001391241) (lf 100066161770526) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 7315496973) (lf 132507057660081)) (node (node (lf 10403094675) (lf 133053121708086) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 32437673615371) (lf 126458870415456) (lf 32437673615371) (lf 32437673615371)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3506497)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 127558852821158) (lf 3211639))) (node (node (node (lf 13624500363) (lf 12214255651) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 1504246261309063182) (lf 134706483585203)) (node (node (lf 954862087250813074) (lf 113262583201856) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058197) (lf 16443416787) (lf 3482023)) (node (node (lf 120409073868939) (lf 138554169589866) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860061) (lf 123709890977997) (lf 3457359)) (node (lf 8265006124671624741008) (lf 118210990497927) (lf 136905372803273) (lf 85771570872336))) (node (node (node (lf 96216999387271) (lf 16241279011) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 100615985504407) (lf 16107044931) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 16711868629) (lf 3359007)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 8265136760400524181660) (lf 3440993)) (node (lf 127005338443943) (lf 14027399367) (lf 129758144315562) (lf 138548129792016)))) (node (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 120410282221707) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 16912859260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827363070096) (lf 8855446076609772716176) (lf 8121131113)) (node (node (lf 12416393365) (lf 133055269191766) (lf 12416393365) (lf 12416393365)) (lf 136902151184553) (lf 51133398278171) (lf 3359031)) (node (lf 18144022437905) (lf 1441187618644951072) (lf 133056612294818) (lf 3260781))) (node (node (node (lf 1006739467) (lf 113260301500446) (lf 1006739467) (lf 1006739467)) (lf 1417261) (lf 13758980237) (lf 1085497268139327664)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 50031738707979) (lf 136354475212896) (lf 50031738707979) (lf 50031738707979)) (lf 103916399648939) (lf 53332555817037) (lf 3195205)) (node (lf 123705863954589) (lf 14228750536) (lf 1908841) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 12886237248) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 114363102478478) (lf 134156727763122)) (node (node (lf 30238650343447) (lf 12885729344) (lf 30238650343447) (lf 30238650343447)) (lf 3825655831) (lf 16443482325) (lf 3293453)) (node (node (lf 33537051025429) (lf 136355683172466) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311901) (lf 121510733455517) (lf 3277139)) (node (lf 1368227) (lf 127007486173319) (lf 1117024664621220008) (lf 102264245534736))) (node (node (node (lf 113811198713999) (lf 16912449571) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 114912858316945) (lf 139104933028021)) (node (node (lf 118209782161559) (lf 117661569302606) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 15101255833) (lf 3490079)) (node (lf 18144022454287) (lf 1581243) (lf 9298167940976408625308) (lf 3539297)) (node (lf 127005338427527) (lf 1712329) (lf 68727060930667) (lf 100065759117336)))) (node (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 129206509461643) (lf 1974385)) (node (node (lf 1812111379) (lf 113261912113206) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 1269787) (lf 14630559834) (lf 1269787) (lf 1269787)) (lf 9150449853405433594008) (lf 1558296054712582170) (lf 3473723)) (node (lf 53328528793617) (lf 12953526449) (lf 958565) (lf 3408241))) (node (node (node (lf 2885902347) (lf 126454441230366) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 15906611405) (lf 1990771)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 7852236853) (lf 6241820755) (lf 3162371)) (node (node (lf 120407194837147) (lf 16241279077) (lf 120407194837147) (lf 120407194837147)) (lf 12550758555) (lf 51133398294557) (lf 3211591)) (node (lf 123705863938201) (lf 43435608825863) (lf 62129453998121) (lf 3375485))) (node (node (node (lf 17043571204103) (lf 14631067738) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 53331750412365) (lf 68727597867123)) (node (node (lf 47830836371475) (lf 133053792796736) (lf 47830836371475) (lf 47830836371475)) (lf 12416639143) (lf 5839151127) (lf 3424537)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 139103322218709) (lf 3359067)) (node (lf 368681) (lf 1035945575462789254) (lf 1630362445917470762) (lf 117657408552976))) (node (node (node (lf 113811198697607) (lf 12886327360) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 132506252353743) (lf 991347)) (node (node (lf 118209782210711) (lf 126457662455886) (lf 118209782210711) (lf 118209782210711)) (lf 94300641405253634983526424) (lf 16711950549) (lf 3227941)) (node (lf 1288047087694561294) (lf 1532087) (lf 193520556802080) (lf 3309923)) (node (lf 8486322021408760414342) (lf 1663051) (lf 68727060930605) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa300c59d0c01 0x25763e9895b84f2 0x241c4afc4650899 0xeda4b0c953126e) (w 0xfbc22b496387ee 0x1a3448c496588b6 0x25a63e586ee92cf 0x25b60bd896b8e4e)) (q (w 0xe524b7c7cb0e4d 0x4cc0bd497192d6 0x1dc23b845692e7 0x1cc6369873092eb) (w 0x1b443974977872e 0x1eda4bcc6f7072e 0x25ee39587b78f72 0x16b24bec133117d))) (q (q (w 0x13ec1db497f8b26 0x260e0d085829303 0x1c6a4c2c9690ed5 0x26263b589878f96) (w 0x262e421846f0fa1 0x78439d87690e05 0x6cc2c1498d875e 0x264620d8528931f)) (q (w 0x258a4c9c2110bad 0x265622c89638862 0xeda4cbc7cb0f39 0x1be24ccc47708fa) (w 0xd1c41146f98da6 0x20b411688309337 0x11bc0d78582933b 0x1a043418910933f)))) (q (q (q (w 0x26844b389469343 0x2686099817c92cf 0x1a0c44249a38342 0x1a4445849a5912a) (w 0x1a1445049a78d06 0x26ae4d389a99232 0x22a24cac99508b5 0x251a4d6c6810d0a)) (q (w 0x251e4d688b10d1e 0x26b60d0819d0fc5 0x26be0ed82ad0021 0x1a0449385931241) (w 0x1eec38749278cfe 0x78415086fb0e1f 0x26ce1a483909363 0x26d60cd80d702fd))) (q (q (w 0x1ada4dbc2c3055d 0x1c9a4dcc24b049a 0x181431949bb930e 0x26fe2658962937b) (w 0x2706296852b0b1a 0x5fa4e1c6690cad 0x1db24e2c39512d6 0x20b24e3c7c10f86)) (q (w 0x424e4c37d06f6 0x1b543df49cb90b6 0x273e3ba8772939b 0x274e2c089d18e5e) (w 0x1bba3a7c7a30e9d 0x26142c046ef939a 0x1f043e18728939b 0x275e3e5875e93ab))))) (q (q (q (q (w 0x1b4439049d98ed6 0x1c763e1871c93b7 0x276c3b249dd8de2 0x217e42f801093b7) (w 0x424efc9d70f7d 0x215c008487990f2 0x218e431801090af 0x11524f0c479076d)) (q (w 0x153c4f049e387a6 0x158c239858c93c3 0x27962838501076e 0x279e2b1855f076d) (w 0x15644f4c40f0a59 0x2606278898093d7 0x424f6c473076d 0x1c5a4f7c1470292))) (q (q (w 0xa6419547178f96 0x1d763dc875c93e3 0x1ad23adc7cb0eb5 0x1a1444f49f38876) (w 0x1a4444d49f5920e 0x1a4441c49f791a2 0x214400849f9905e 0x2284178891890a3)) (q (w 0x1a4445949fb91a2 0x27fe2ac83b693fb 0x1f023adc75b0ed5 0x1b4437b4a018f86) (w 0x243434189368da3 0x216e42d81ea8def 0x211a501c735075d 0x26aa502c8390d06)))) (q (q (q (w 0x282627b8a078a12 0x282e4178685108d 0x1b360f086cd0e09 0x18ca382c9d10729) (w 0x8b42f74a0d8c22 0x226c34288e0845b 0x22943428936941f 0x284e33486549423)) (q (w 0x1d2a50ac5930bd5 0x28663b58a178f96 0x1bd250dc7c30ec1 0x287e2288a1d8e9e) (w 0x288648a85c31221 0x16ca511c6110c71 0x289e0f78a258b8e 0x116422a80490105))) (q (q (w 0x28a620e85288107 0x20a2515c1f50b65 0x225a516c349068e 0x5fa517c81106ae) (w 0x21340084a3192f2 0x28d62ad816a9467 0x1044113860f0bd9 0x7f60eb81fc8bdb)) (q (w 0x28de10582110c75 0x28e61fb83fb0c75 0x116c1fb8431092d 0x1b3c3d04a3b88b2) (w 0x1342f78596947b 0x24e42a2891c947f 0x9542f74a41903e 0x1f2c3c44a438496)))))) (q (q (q (q (q (w 0x291e1eb8458948b 0xc7e19081e7063d 0x1e22190c431084d 0xc723c4c39312de) (w 0x4218ec1e503d2 0x1162524c0fd01f2 0x26ec1954a4b88ba 0x1afa527c393149b)) (q (w 0xc37d8a518f76 0x9bc31c4a5383c2 0x1b0435f800294ab 0x1b061f783de8d7f) (w 0x11623cfca010f3d 0x19743544a57804a 0x116c360845694b3 0xbbc178880a8d83))) (q (q (w 0x26ee4dd832c94b7 0x297643d82f110fd 0x1c8a52fc47b076d 0x261c3df46d38da6) (w 0x29862fa86a88e47 0x17aa531c41b08b5 0x265c3a54a658c0a 0x1e84367872c932f)) (q (w 0x1e8631383970d9f 0x27fa533c6050d69 0x29a629489ff8aaa 0x1e32535c14d0a55) (w 0xb4435a478d8f46 0x1f0c3c547a38d76 0xd042fa86ba8f17 0x29be2e2863294db)))) (q (q (q (w 0x1d5639a87bb0ea9 0x1cd43a3c7bb0e8d 0x2782538c3af0812 0x20451949e18a9a) (w 0x106c2984a7380fa 0x29de4ae889094eb 0x238253cc5f70d59 0xfc41ee42f385e6)) (q (w 0x12b42984a7b89d6 0x29fe2fb862694fb 0x115a540c3d308b5 0x153c1db4a83808a) (w 0x2a1e2a78528950b 0x13aa544c34f102d 0xeda545c023004e 0x10e41fb8a8d89a2))) (q (q (w 0x2a460408456951f 0x14aa549c3c708a9 0x85c2ea4a958866 0xeda2eac6330c72) (w 0x13cc1db4a9789a6 0xf542754a9989da 0x2a760db858c9537 0x2a7e1db84d10a55)) (q (w 0x2952550c505076d 0x13341db4aa38bea 0x2a9e0238010954b 0x2a12554c2c506e5) (w 0x11e44f6454d8a9a 0x27b60a38a3288f3 0x1b5636a87bf0d59 0xebc0018a510e69))))) (q (q (q (q (w 0x1acc168867c94a3 0x122e24583b6950b 0x1632555c5b70d45 0xd0435d4aad87ee) (w 0x2ac626986b4955f 0x1fd2559c4cb0a51 0xf6a55ac87b05de 0x1c142bf4ab787e2)) (q (w 0x15c41da85728e0b 0x15ce23785828ae3 0x14b255cc7750f49 0x194a55dc559082a) (w 0x129c2958abd89ae 0x2b0620d8454957f 0x1862561c3f109d5 0x194c21a82550bca))) (q (q (w 0x15fa562c6b90d6a 0x2b260bd8ac7930a 0x29f4294811f0a66 0x2a542984acb895a) (w 0x2e419c8150952b 0x2b3e06c817a959b 0x196a568c34f0659 0x1f0c3784ad38552)) (q (w 0xcac4ee817c95ab 0x163256bc349033a 0x16ca0e4c1c9090e 0x194a56cc3f907de) (w 0x27741964adb8b26 0x1ad24eec121159e 0x1342124add84aa 0xe4a56fc52b0a52)))) (q (q (q (w 0x10fc30d4ae186ae 0x1b5636a875e95c7 0x28642be4ae58a36 0x1772573c465089e) (w 0xfd401a4ae98bee 0x170c31d43f58036 0x1d8656a876095d7 0x2b56099851f12e6)) (q (w 0x2bb62838501076d 0x122a550c4ff1541 0x48c28f448b890a 0x9445714aef8802) (w 0xeda571c63b0c66 0x2bc651c86350c2a 0x5f4579c9850b05 0x2bde031846715eb))) (q (q (w 0x1fc257cc12102f5 0xd257dc7cd0322 0x6604d80970032 0x147a57ec3d309d5) (w 0x7c0414aff8a72 0x134541408388b2 0x2c064ec857e9507 0xaa443e4b038a3a)) (q (w 0x2c1e30585e8960b 0x189255ccab90ee5 0xaa432a4b0984ee 0x16f62de8b089617) (w 0x1132584c4ad110d 0x5ea586c5831432 0x11943114b0f95e6 0x2c4e2e385ae9623))))))) (q (q (q (q (q (q (w 0x1fd258ac4651121 0x1db42bf4b178336 0x2c6e1b188109633 0x2c7629c853b112e) (w 0x2c4a39ec73d075d 0x7ce0f5861d03e6 0x2234589c6811129 0x2c86340888c963f)) (q (w 0x2c7a591c0f70fe9 0x1a3c43d4b2589de 0x1ab2594c88d164f 0x272443f4b2b93aa) (w 0x2cbe1a4887c965b 0x27241c18b3190fe 0x1a344424b33905a 0x2c964468b25166b))) (q (q (w 0x26ba59bc68d1119 0x2c1194b398462 0x26140bd4b3b855e 0x2cfe1c1882c967b) (w 0x1ddc5a0c73115c1 0x115c01084549687 0xf5400e845a968b 0xde45984b479536)) (q (w 0x2d2643d8b3186fe 0x22125a5c34f0655 0x2ae42be4b4d966e 0x265c3114b4f8c46) (w 0x16325a8c46512be 0x1a1443d4b53831a 0x194a171c2e316ab 0x2d662c98b5789a6)))) (q (q (q (w 0x2a9c2f94b25964a 0x15f2553cb4708ae 0x2a9c5adc88308ca 0x2c9c1558b35109a) (w 0x1a9c3e087c30eda 0x225c329865b0cba 0x1d44164aa7911a 0xf7a5afc7d316bb)) (q (w 0x5f25b0c455168a 0x11bc0cf8581130a 0x1ac41687d30266 0x2d1402d801100f2) (w 0x261643e884d08ae 0x66c5b1c133161d 0x34407f87f5105a 0x2d9643e84eb09fa))) (q (q (w 0x11941858aab169d 0x26144468b131106 0xaac15182a903d6 0x2244426864d1652) (w 0xde443f4b678a72 0x1d441681a116d3 0x15f42bf846f0fa6 0x26161bf898496d7)) (q (w 0x2c9c5ad8b6b08ad 0x1a9c3e087c30eda 0x2a9c5b386570cba 0x183c21d84350bea) (w 0x14e4303888d1122 0x2c941db860b112e 0x11c59c82328f83 0x2d6e27a8b34954f))))) (q (q (q (q (w 0x22245b3c88d1626 0x14a444347c18f82 0xedc21f84350f82 0x2ce459d47c1964a) (w 0x16b42d7802703e2 0xb240f5867d0b96 0x164c329865b0be6 0x10d4305860f0f82)) (q (w 0x1f064268b25076e 0x26165b084b11309 0x1474592c9d90b01 0x20b443f81330342) (w 0xdfc1c3837910fa 0x2dae0d0882c9677 0x261444184651675 0x10ec44b85391652))) (q (q (w 0x22443e084990c16 0x2ca626583b6930b 0x261644487c1130a 0x2cee1db84a51669) (w 0x22343e089850c0e 0x1f4c0cf882c930b 0x261421a8b3a96db 0x2cd24c2c88d0f82)) (q (w 0x1f044c28887095a 0x26164468b5b111a 0xebc3bc87bb0e69 0x22344c28b128e6b) (w 0x16dc27285ac930b 0x14e44418465169e 0x182c21d889713c6 0x12b41db8887086a)))) (q (q (q (w 0x164c3e085f5094a 0x6845814b3b930a 0x21f4416887f0266 0x2dbe1bf838706f2) (w 0x1a4443d84990a72 0xdfc1194b71910a 0x183c2f9852d0096 0x129c1db8435087e)) (q (w 0x182c5944b738b26 0x2dcc4438b71112e 0x2cec442869110f6 0x22444c287c1109a) (w 0x2dc6348887a9677 0x21342568b73110a 0x17ca5b9c9850f82 0x10d4307800b0466))) (q (q (w 0xdfc26583b7096a 0x13d4442869110f6 0x21345b98b3b1112 0x2cee4c285930f82) (w 0x2dce2e581f10b5d 0x1a9a39cc739075d 0xf6a5bac6230f3e 0x16b45bbc5af004e)) (q (w 0x16d25bdc5b716f3 0x264c2da4b7d87ae 0x16dc31149938b5a 0x2e0625689a496ff) (w 0x264c4d284e50f81 0x261659d89850b26 0x2ca259dc01f08b1 0x1f063e089850c0e)))))) (q (q (q (q (q (w 0xcbc4c2c1331665 0x21f43908b838652 0x15f43b9833b0eea 0x874208888308ca) (w 0x225c29c85eb0bd2 0x194c32d86690532 0x14725c2c8910f82 0xc9410089b1015a)) (q (w 0x1aac0f5834d0696 0xa6432b865d0cda 0x1c843e3875f1706 0x1dcc3b587750f96) (w 0x213442585390afa 0x1ad2192c63f1116 0x1a3c192434d8cd2 0x117421c834d112e))) (q (q (w 0x8ac023887d08ae 0x10442f7821d0462 0x8cc0f281fc8463 0x195c350837f05ce) (w 0x2c9c0fec2ab01f6 0x223442682310022 0x8c62088b470bde 0x3ac192cb171059)) (q (w 0x292642680111492 0x2c5e0cf81b31659 0x1f041184b878fa6 0xf741bf8b648463) (w 0x2d96446868f10f6 0x2e2632b86a105cd 0x257c10e83ff0bdd 0x1f2c390874b1706)))) (q (q (q (w 0x15f43b9876b0eea 0xdca3a5c4650a72 0x15ac2198a4306f2 0x1d2c44b834d0d6e) (w 0x2e2414c864d0546 0x13ac1dc837f10fa 0x21ec5b28a8b0202 0x119444687c10d1e)) (q (w 0xedc5c282311106 0x35c3fa42319122 0x65427e887b1596 0x27bc008882d03fa) (w 0x21345a38a830bde 0xcfc568887c83fb 0x1dd439085ef043a 0x220c232857d0ee6))) (q (q (w 0x27fc408889703fa 0x14a4299855b0872 0x221c54a8415023e 0x22441db87c10462) (w 0x7f427a888883fb 0x8c60d987d283fb 0x2a1a3a5c41116c1 0x7f459a4773882a)) (q (w 0x7043e941fd911a 0x27be22e84690b1a 0x2a1e33682a30cad 0x2b46351830d0a1d) (w 0x144a5b2c1330a3d 0xeba5c2c4eb01ee 0x1054294473b8e76 0x7f60fe8b1e9713))))) (q (q (q (q (w 0x19f25c5c58f0ca5 0x2e36329865b0592 0x195a5c7c6cf0729 0x9240f58aa70cda) (w 0x2d1431986390ba2 0x104423a85ef08ae 0x9bc2448638954f 0x4cc57b87050fa6)) (q (w 0x21fc43e819b0692 0xe1c1bc837f105a 0x6c45964b918a72 0x2e445934b938336) (w 0x220c44684fd0fea 0x7f4553888d166a 0x2a9e42687c1076e 0x22345538b5b1111))) (q (q (w 0x6840d98b5e954f 0x2a9e5538b1e96b7 0x290c31985d103d5 0x1adc2198439058a) (w 0x2c4c334834d0cae 0x1f044268aa7112e 0x2a9e0fe83b7111a 0x18c2278a190b01)) (q (w 0x48c58d887c963f 0x92431c4b1b8266 0xcfc02584390466 0x17bc4268a950a52) (w 0x1d541d7433f882a 0x2a9c19f88868eab 0x7f63e083b703fa 0x67c43f82910fa5)))) (q (q (q (w 0x2e0c43e433f8342 0x2a9e14c821d0676 0x2cd25afc7750ec9 0x7f60fe888d09de) (w 0x1d7a5c1cb3f10f9 0x2c4a3afc39312de 0x2e0a0fec88d03fa 0xcaa4b7c1230252)) (q (w 0x2626099857f1312 0x2d0c2bf4b138342 0x17a402784229687 0xbf45914b838bd6) (w 0x1ad252ec87f14ba 0x2e463378b238abe 0x14cc29c86b5112d 0x2e5e4f386b4972b))) (q (q (w 0x2e6619b824b0465 0x2e6e27a869d16f1 0x10cc20886bb171a 0x2e643298b57076e) (w 0x164c32d85e9009e 0x21343e081fd142a 0x1aac4c28afe96af 0x1f2c3ba87bf0eca)) (q (w 0x2a9c43e871b0e42 0x7f238dc5390676 0x1c6c44b476596b2 0x105421988870d76) (w 0x2d5c4448765076e 0x2e641ff86530cba 0x164c32d85e9009e 0x21343e081fd142a)))))))) (q (q (q (q (q (q (q (w 0x1c6e2e1863283fb 0x5f23b2c06302f9 0x16523e5c063143e 0x76c158459583ba) (w 0x7ee0eb81fa8563 0x8ca2cbc1dd0b2d 0x76411a423383b2 0x7fe0eb81fe846b)) (q (w 0x26da157c1db055d 0xe3453b484d83b6 0x1e603c8a72936f 0x2e6250fc4d71509) (w 0x7441124a7383b6 0xf161d283c4844b 0x102a206c3a70819 0xe9c204440b874e))) (q (q (w 0x17062cd85c08813 0xa82333c59f0ccd 0x167430142a183a6 0x12861d484a08c07) (w 0x1642111c1d10445 0x74c4d8459183aa 0x26c60ee8a3e83a7 0xa0f9c00903e5)) (q (w 0x1b2c00146c98d92 0x1b0e36180028d97 0xa362c6c50005 0x1bec0f040038d8e) (w 0x1bee37e81e08d8f 0x78237ec6ff03c1 0x1c0c0f046ff8e02 0xebe39b83ae83c3)))) (q (q (q (w 0xfb2380c74507d9 0x1ecc34943ed8e86 0x1cde3d786928e07 0x1ba2349c7b50d25) (w 0x1ee436f46e98f86 0x1c063dc87008dbf 0x1baa370c7750dc1 0x1ccc37146eb8eea)) (q (w 0x1bb639986ec8dc7 0x1c1a399c7bb0ef1 0x1ef43bd47078f76 0x1c463de87108e87) (w 0x1bea361c7bd0d85 0x1ef41d746fb8f7a 0x1b163d886c4875f 0x1ce237ec7b10df9))) (q (q (w 0x1e6c3be47398f62 0x1dd63cd87968e8b 0x1bfa001c79b0005 0x1da436b46ff8f36) (w 0x1d4e3b487528daf 0x1cea364c7690d91 0x1c94386473b8ed2 0x1c5639287148e1b)) (q (w 0x42365c7250d95 0x77400841d783ae 0x7660ec801083bb 0x420edc1db0021) (w 0x20ac00841e383c6 0x1da643380108e4b 0x423bcc8710021 0x21d4008477b90da))))) (q (q (q (q (w 0x2600481ea8023 0x7aa006c00d03d5 0xeac2c8400f801e 0x12c4d841eb8b32) (w 0x16460c789dc8757 0xaba2ccc19f15ed 0x8cc2da81e903f2 0x76c19d84b507b2)) (q (w 0x7e45aa477d817a 0x12c427281d90b6a 0x19545cd8895134a 0x10441da804f0efa) (w 0x7f450a8b29082a 0x2d9c3e085930bd2 0x76c1ec84b48efb 0x1c741954797817a))) (q (q (w 0x1ebe0948b4a8f37 0x1ec6006800903b5 0x1fd44168133159d 0x1ece0c681bf036e) (w 0xe4a3dac5330b19 0x4a440847b9868e 0x12d405e86548f77 0x1f0e21f86388f7b)) (q (w 0x1782415c611172d 0x1b3c3134867864e 0xe1c416486d872a 0xd1c090832a90e3) (w 0x26c62078b6090eb 0x103c3e980631105 0x47c408852d0382 0x364567817f15f2)))) (q (q (q (w 0x1bc24eec18d0a9e 0x133455e479b8f36 0x1954267865a947f 0x2a1650e817c94ef) (w 0xde443d4aa788a6 0x2bde0be882c957b 0x11545a5c049084d 0x2d5444a4b5788b2)) (q (w 0x13b455089a496b3 0x94430d4b99876e 0x14825cdc6330c76 0x95430c47618ec2) (w 0x2c8c5cfc6b9173b 0x1ab44ef851e9647 0x2e861a785450252 0xf061e083bb14a1))) (q (q (w 0x28ca5c7c349171d 0x15145774ba387ae 0x2e2e24c8b8a974b 0x264a5d3c78d15d1) (w 0x17741dc8ba98b1e 0x1e7450b8a45089a 0x1174243895d0c4e 0x2eb62c785dc9757)) (q (w 0x28bc2a286d515dd 0x1e8236ac6a51022 0x1f4c4ae82fd08d2 0x21fc0df81c10fea) (w 0x126457e47a1831a 0x14744d28a5d175f 0x1efc39889d715c2 0x151409186ad0f92)))))) (q (q (q (q (q (w 0x21fc3528811145e 0x20c2d94bb1912a 0x269431283d30b6e 0xbf41cb872d147a) (w 0x6fc0e087f512ba 0x225443f882d1762 0x2cac1ca4083831a 0x188c2c78b7a9657)) (q (w 0x285c3c5879d15d2 0x12d25bdc5f70e9a 0x163c5744bb1816e 0x2ed62c7865a9767) (w 0x2ede0f586cb0f01 0x159424381c10b19 0x2ece3c68bb29773 0xddc41686d510fd))) (q (q (w 0x5545d0887d0706 0x1a1455e46d58802 0x189c44a895d1777 0x285c5bd879d09ea) (w 0x1df444785f716ce 0x1cc455a839096f7 0x189c5d587a70a12 0x6dc43f895d0b1a)) (q (w 0x20b44e48b33070e 0x1f4c5bd844f00c6 0x20442b289ef1772 0x2d9c22384010daa) (w 0x223c44885f71732 0x1bbc0be43918efa 0x21fc1a781930d5a 0x21ec1bf837910fa)))) (q (q (q (w 0xe1c5b846d58d22 0x25bc36a86ef905a 0xdfc59746d58a8a 0x36443d89c513df) (w 0x21fc41687f50d22 0x70c0db81bf12b6 0x2ee42c687d3031a 0x16c36a88110aca)) (q (w 0x11cc4f18457110a 0x21fc1ab86ac8dab 0x21f44eb83770f7e 0x15144b78ba10a3e) (w 0x1ecc1a4897092df 0x22145b8837f10fa 0x257443f808309ea 0x20445dc81c3036e))) (q (q (w 0x10cc2c6818d12de 0x220c23986d507fe 0x17dc5cc8b670722 0x20e3be888f1122) (w 0xffc20089e31105 0xd244b889728723 0x3645b8837f10fa 0xe8443f86ef0fea)) (q (w 0x2b8c137858d031a 0x26942e185090c76 0x2d9c352877d110a 0x18e236acb99090a) (w 0x1b2c3ac43a18742 0x88429e84a10f67 0x147c290801501a6 0x275c0bd817d065a))))) (q (q (q (q (w 0xe4c3938969130e 0xdfc43e81330692 0x22040cc868510f6 0xe4426d863f1096) (w 0x2d524b7c2fd090a 0x25bc55ac82d070e 0x22543fa8bbb10fe 0x223c36a84f509ee)) (q (w 0x2e640418b670efa 0x3c0048a328107 0x126432b46d5801a 0x74a597c29912df) (w 0x144195815b0182 0x17742ef84070446 0x1c1c36b881103d6 0x1b1c0f081c10e66))) (q (q (w 0x25744ad827305ea 0xe541c986910406 0x1ba438e878b0e4e 0x2c6c0bd86f112d2) (w 0xd04425888b01b2 0xe74377887f031a 0x22442c685090fea 0x1ae42fa86110876)) (q (w 0x22144d28669069a 0x10a45b385a10c7e 0x225c2b1877d111e 0x113a060cb990106) (w 0x1bbe0318407950a 0x68c4e487079636 0x220c3e9836d1022 0x6b43838870950b)))) (q (q (q (w 0x1a1443d8a8510fe 0x220c20084f70fea 0x10ec23987d30d76 0x1df4447845d090e) (w 0x225c06088950ac6 0x101a383cb990106 0x1aea542c06308d2 0x278c21a8b7b873a)) (q (w 0x22443088b7a9757 0x48c5d58883150a 0x70c41687d31022 0x6341c881bb0392) (w 0x29425bdc5630b1a 0x5406984bf0b76 0x147c290869b00ca 0x275c3db817d02f6))) (q (q (w 0xe4c393872b12d2 0x1aec32e83411636 0x212c440888b172e 0x20c44b85630852) (w 0x2ed200ac2fd1732 0x14842ee82990932 0x261c4eb8a450656 0x21f41a383930e4e)) (q (w 0x25a402d817c9757 0xe4c1e9872708b2 0x541a08b1b1106 0x16340c683910d76) (w 0x2d9c5bd887f05fa 0x1fd444a877d111e 0x2e642b1870709ee 0x560608083112e))))))) (q (q (q (q (q (q (w 0x1a1443d837f1755 0x220c3d088110246 0x542fa843513c6 0xbf42c6818d0722) (w 0x223c5b38b7b10fe 0x1c1c27b87f5112a 0x20c44b8b990ac6 0x2ad43be88910182)) (q (w 0x25ec34d4015912a 0x19741a085b70726 0x18445cb86bb0c66 0x2dec43f82fd002a) (w 0x163427b818d0fea 0x1df444788950e0e 0x20c44b856316ce 0x30427a80c11732))) (q (q (w 0xce1078032802b 0x2b8a041c1971509 0x9bc59540c18b86 0x170c319863b0bea) (w 0x158e3c585dc841f 0x153c2188b810a51 0x1c1e5cc8015110e 0x220c04183a11121)) (q (w 0x47c1ff840f086a 0x14442568a950a52 0x71c3e9882d0fea 0x16341da81c90376) (w 0x93c14940838a9e 0x18cc31c86bb0b8e 0x2d0440841c78c22 0x17dc57487a10f22)))) (q (q (q (w 0x28ca0e4c87f031a 0x13ac1d0c0fb0202 0x72444886330b4e 0x2e342c7868510f6) (w 0x72644a888f112e 0x17741dc86210899 0x196c068858f09d6 0x47c4168acd02f6)) (q (w 0x13ac1ec8a328a23 0x22420c0c181028e 0x16dc0c085110c66 0x285c52287b70d36) (w 0xe4c393872b12d2 0x1aec32e834102c2 0x10d444181c9172e 0xbf41ff8417081e))) (q (q (w 0x12b43fa8a950a52 0x20c43f89a509ee 0x1df4447858d031a 0x221c2a783b516ce) (w 0x1c1c44a8b99002a 0xd240a2887c8107 0x60657083931022 0x2af20e4c13f1059)) (q (w 0x72451745118d22 0x47c0d68395159e 0x72428487f48393 0x189c3d387310df2) (w 0x14b444889b70bee 0x121c21884850fa6 0x225c2a7888f08ba 0x87c262898c8393))))) (q (q (q (q (w 0xd2419686ad0d52 0x1154441887d0776 0xee417a82f906fe 0x1d7439384e30302) (w 0x1bcc4b4871d1402 0x222c06c8acf0de2 0x126408f884b1102 0x194a0c0c5290a5a)) (q (w 0x28bc2c786a90cba 0x1e2c50081c115d2 0x2b3c54286f10fa6 0x17dc0c68a95023e) (w 0x13145014707912e 0xd2435686a90e66 0x2ba427181eb0776 0x1bcc3c58a010eba))) (q (q (w 0x220444589dd0de2 0x1e8606c85f70852 0x1e843d3c37f10f9 0x103c44187070932) (w 0xe1c416818107fe 0x22442fb869110f6 0x10a42d0888f0c7e 0x153c2c6818d112e)) (q (w 0x20b40c08b708e0f 0x17d421a852d0306 0x1fd438385c30c66 0x7242c6818d0a12) (w 0x153c214851110fe 0x320c0c88f112e 0x6ec35181510b96 0x5841b383590746)))) (q (q (q (w 0x177422484708377 0x1ccc31181eb07c6 0x78436385b70ea6 0xbd417c82730d46) (w 0x138c1c9839505d2 0x1e2c3ae8a3d0e4e 0x1bcc37a8969010e 0x36456781cb0de2)) (q (w 0x20b2043c18d02ea 0x6ec43f80870306 0x12cc08f85090fea 0x16341a081610932) (w 0x1ae444885290a5a 0x184421a843b0c2e 0x6041a686690bea 0x153c04184f5110a))) (q (q (w 0x212c4458015110e 0x1df4447863f0af2 0x2e642148b670b42 0x20e1ec84ea802b) (w 0x1132043ca010d55 0x1cc41c941618772 0x60e33f88948303 0x158c3a641bb9126)) (q (w 0x17dc2008ae48393 0xe8e345887a86b3 0xe4a224c5f50c71 0x265c226447192d6) (w 0x5ec41645118c46 0x1c1e1b186b88ac7 0x17cc399c24d0c39 0x188a3bec5e90ea7)))))) (q (q (q (q (q (w 0x2e0a3d0c6b50bea 0x2d14519497b8c0a 0x5b2293c5271506 0x5244f6416d86da) (w 0x265e2fb8622931b 0x1ad23d7c6d30f5d 0x27b633a89dd973e 0x14a255ac6891109)) (q (w 0x106c3be4abd87fe 0x2b362e18b788efb 0x2b961cb86cf0c51 0x2cae09185450a39) (w 0x19e25a0c2d10d75 0x84275467985a2 0x1ad433c86ba96cf 0x1ae43e08b9c8cf3))) (q (q (w 0xedc3378533172a 0x128400b87b296f7 0x147c22782210156 0x178c226887d0a36) (w 0x223c2c782a90802 0x12940fe86530cae 0x1a144d2868310f6 0x1dac50b89d7148a)) (q (w 0x12f43378b7b0afa 0x22544258881076e 0x1ece44884651126 0x14825c0c19b1059) (w 0x20b4099898313b2 0xde41c3887d10fe 0xeb42504b9986fe 0x1b2c3a08759078a)))) (q (q (q (w 0x147c00b80390156 0x17a25cec95f0a36 0x8c41ca4b9f8866 0x18d4319826f0912) (w 0x2eae22e86328463 0x8f62ee823d0c05 0x263a5d6c5f51759 0x122439787d3139e)) (q (w 0x18cc22e86330462 0xdc443f86d50b8e 0x1aec338834106da 0x20442998611172a) (w 0x6ac38242318a76 0x1b541b3887f131f 0x20442e3826f049e 0x15ac1a086330c72))) (q (q (w 0x184435a86b70872 0x1d563aa84a0976b 0x2c762998b1d0d75 0x257c1e2c0170789) (w 0x15f25ddc465089e 0xe4c43f4bbd939e 0x5c3658740977f 0x113c5dd849f0072)) (q (w 0x119428d851f12be 0x15a42b583b69783 0xdb45e1c6bb0ad3 0x6540d0881110fe) (w 0x2c6c5e18810978b 0xffc28d4b1b8246 0x7f42c984990bd2 0x2f1e39887509787))))) (q (q (q (q (w 0x5c3a080ab0d95 0x146c28f8741807e 0x17845738bbb12be 0x2d3c44785bb0802) (w 0x212c44085f50f82 0x12642754bc988ca 0x257c28d83b91797 0x2f245e1888f0802)) (q (w 0x21ec1da851301ee 0x269434187b3111a 0x275c50b86810d0a 0x19fc449876b148a) (w 0x224444484650afa 0x1b343cc47b3912a 0x1ece3d988968f33 0x1dfc5dd81eb0391))) (q (q (w 0x7261d7873b0e7e 0xee45228ba90bb9 0x16ec3118b510f3a 0x1004340888d0392) (w 0x222c2fa87c1111e 0x224423288951102 0x2c322ddc89309b6 0x2f1444783b90802)) (q (w 0x193c41681fd09d6 0x7c418482e7070e 0x1b54342887b01ee 0x1aec33883711642) (w 0x144c28685bb172a 0x60c4498b7b076a 0x14dc29a853b1022 0x224423287b30a66)))) (q (q (q (w 0x225c44188951112 0x1ece2688ab08b77 0x273c558cb930afd 0x163c3fa85dd0f1e) (w 0x132c4d286531302 0x223c1db84010cde 0x2d462fa87c10c22 0x13aa5bdc49916dd)) (q (w 0x1dac50b844d0772 0xa2436a4ba98afa 0x18e43e9828f1777 0x10045d4845d08ce) (w 0x19c45bd81fd111e 0x223443d8bb501ee 0xedc44a86810d0a 0x144c2868b510f66))) (q (q (w 0x60c4498b510f66 0x16ec44b88831112 0x1e242ee450d910e 0x163c0d882fd0f13) (w 0x26944c086530fea 0x1ae41a0836d10fe 0xedc200866f0996 0x17d43e08611111e)) (q (w 0x224c4438883112a 0x8c45904b51912e 0x224c5a887b3076e 0x14cc29d88110306) (w 0x225444485bb0a1a 0xe4a286c897110e 0x17142d645bb8362 0xf342d64b51879a))))))))) (q (q (q (q (q (q (q (q (w 0x2f361d88b829753 0x18d25e7c59316a1 0x1f025e8c63907f2 0x7e42da4bd3979e) (w 0x10642588a3307b2 0x2f3c2f48b8303fa 0xf142264bd58b26 0x257c3a083c5889e)) (q (w 0x1784573851b0a3e 0x16dc4bf888f0802 0x2f245a783e1079a 0x119442588810bea) (w 0x2f345e14741911a 0x2b9a5e4c5150b26 0x2f244478401173a 0x285c4eb8a450e82))) (q (q (w 0x2694341876b111a 0x2204232857d0d02 0x224c44a84471096 0xa4431d47418306) (w 0x1a9c3088896973b 0x17d425e84c1076e 0x2f362c98b8c9793 0x2eda5eacbd317a9)) (q (w 0x177401c80170156 0x1134227851f0a36 0x1dac50b89d7148a 0x2e325dbc4010afa) (w 0x184452285dd0b1e 0x12f45e483b70f7e 0x146c05584990eaa 0x224c440888b0a3e)))) (q (q (q (w 0x198c3534bc98bea 0x7ac3bf850d0e76 0x275c3c687bf0bba 0x22044458bc90ec6) (w 0x2f544478579112a 0x17d428a8893111a 0x2f2619f88708cc7 0x1e3c4e7857f0c76)) (q (w 0x2d442e2858f0bba 0x1174230845f0cc6 0x212c44085f5176e 0x2f5444784010d06) (w 0x1a04446868510f6 0x1d0444889a5112a 0x111c28a81831126 0x12841d683c48cc7))) (q (q (w 0xc36187570e7e 0x146c01c80170156 0x275c226844f0a3e 0x2f5e2be876b142e) (w 0x15fc5e4cbc90c71 0x16a45c24bd990f6 0xba452e82a305ce 0xa24148869b0daa)) (q (w 0x18cc31c85b70b8e 0x1dbc3db8a5d912a 0x1d5425e84c117b2 0x147c28d80ab0932) (w 0x10042bc88811116 0x224c43d8bd5111e 0x275c53784470a2a 0x1f4c5e4857f0ed6))))) (q (q (q (q (w 0x1174230845f08ce 0x223c200866317ae 0x1a0c446887b17aa 0x22443408685134a) (w 0x111c42588810e82 0x60c4498515112a 0x11862c985e888bf 0x134c25ec4a50ca5)) (q (w 0x17742c78b51076e 0x17d45e9888f0802 0x198e29c88970462 0x1d061e681f10b65) (w 0x1fd225ec66f0979 0x21fc17e8bc989f6 0x9bc148887f072e 0x1f4c28685c50c76))) (q (q (w 0x15e422e84670af6 0x1cc422385150a72 0x1a0444686630f22 0x60c449845f134a) (w 0x2f24286457b912a 0x273c2bd85831726 0x14e42bc86630f1e 0x2694340888d08be)) (q (w 0x14540c18893112a 0xf342d9457b888e 0xedc2e387408cc7 0xdc41b7866f0daa) (w 0x8c42bd86bb172a 0x225c29d88110a66 0x60c449845f0a72 0x21ec340888d134a)))) (q (q (q (w 0x2dfa2bdc8950d0a 0x223c50b897f0f3a 0x223444981c9078a 0x222c1d7873f08ca) (w 0x19c432a41c99102 0x18342e686d50546 0x1004447859312fe 0x224c1f083cd0392)) (q (w 0x111c28685f5111a 0x14dc0c185150af2 0x117c29c88970a6a 0x21ec34189a50d02) (w 0x15ec44888950d0a 0x7c42e685b28393 0xf341b8836f0daa 0x14321d7c6bb111a))) (q (q (w 0xebc29c85150af2 0x1a144d2887b0392 0x14ec44b88110d02 0x111c22f85330a72) (w 0x6ac59641c9912a 0x129c0fe43af832a 0x504519445f876e 0x12b45e781fc8a1b)) (q (w 0x181c20a85e88af7 0x12bc0a18a328b9b 0x10323a0c5290a5a 0x1036228844d007a) (w 0x292407e80f50649 0x20e0808082864b 0x10dc08c811b0125 0x258c56f851305ce)))))) (q (q (q (q (q (w 0x164c1f885ab0fa6 0x196c275859909a6 0x3ec41680850cae 0x20c519898d0172) (w 0x14a4295811f009a 0x223443d8893095a 0x111c34086850cfe 0x26942998579112a)) (q (w 0x1e1a041c1c9110e 0x50c2bb40858d9a 0x1abc319411994fa 0x16ae4e3857e8237) (w 0xd240d0898d8d56 0xe1c43f887d105a 0x15fa524c37906fe 0x2dfe1c98b2d93a2))) (q (q (w 0x21fc41683490342 0xaa443e8379070e 0x292432e86990cae 0x224c256868510f6) (w 0x269444a80830cfe 0x29725e4c1c9110e 0x29761d883b50c22 0x171456182e50b65)) (q (w 0x197452e42e5879a 0x14a45da8431038e 0x1edc17289ff15be 0x20b40d0857f0ede) (w 0x15ec1bc838710fe 0x25fa0e3c4ad0af2 0x15ee0fe83cd07f6 0xed41ff81611709)))) (q (q (q (w 0x111c56f85290762 0x66c57c87a694bb 0x34407f87f5105a 0xf3440884eb1302) (w 0x29744ff85590aba 0x1dac37c8a170af6 0x2244232857d0eee 0x12b45e48897038e)) (q (w 0x19fc446887b1126 0x111c4d286810d0a 0x7244438579112a 0xecc08c40838106) (w 0x12b40fe84210762 0x9341d8861c8233 0x164c23085f30f82 0x7261e885b4838f))) (q (q (w 0x3b409f806d0315 0x6cc3fa88110fa6 0x20b40c68b930356 0x7222bdc9c910fe) (w 0xaac0e4ca3303f2 0xfcc2d747a78b26 0xd1c4c74a5d8b6a 0x11842198b82931f)) (q (w 0x3442754bc98b26 0xce619c86ba97ab 0x26f25ecc9cd02f5 0x21fa5edc3f707f6) (w 0x3ac5194bdd86ee 0x2ec25b4bdf81ea 0x122c2c64be18a5a 0x195c08f89f097c7))))) (q (q (q (q (w 0x219c28f4be58a56 0x108c00584b497cf 0x17f62fe862297d3 0x2e6a5f5c4ed17c5) (w 0x525f6c3b10b8a 0x22244d281bb09e6 0xffc29640838106 0x2fbe30886788377)) (q (w 0x1eb25f8c4f31349 0x1945294bf38d9a 0x9dc0698bf581aa 0x5ec0be823f06a2) (w 0x1cc437c8393072e 0x2fde10e832886a3 0x155e2ad8557076d 0x17a42f9843f0e65))) (q (q (w 0x2fe627c83b68e67 0xba45fdc65d0d45 0x1cc450083930d56 0x11742c087770eda) (w 0x1c241124bfd841e 0xe1c1d14bff8dfa 0x2232600c82d1126 0x170c5fe4c038d0e)) (q (w 0x16044e386ac97fb 0x7ea4e3c54b069e 0x184435a4c05804e 0x16bc60285ac980f) (w 0x302614787d2980b 0x1194605c0c11121 0x155c4084c0d88ba 0x170411183e1138e)))) (q (q (q (w 0x177c3c38709080a 0x190436686fd15d2 0x1ab4103823f0cc2 0x17dc31186270d4e) (w 0x1dac522884b1116 0x1db45008771147a 0xe5a607c5330b02 0x3e45194c1185d2)) (q (w 0x28cc2578ab69827 0x30562d685af004e 0x30542f289bf0c65 0x170c295852d0842) (w 0x14a420a83b6982b 0x2adc1f884e509de 0x305e2d685af004e 0x18cc1098bbb0925))) (q (q (w 0xba43514bbb8c6a 0x21fc26983971833 0x18cc137829112c6 0x18ca148c5e50c6a) (w 0xa4260dc6070912 0x18d419f858313a2 0x2fe425b42918bca 0xcfe29480bb0996)) (q (w 0xcfc2f28bab0521 0x47c2cc87d31836 0x111c2e18c15182e 0x17a2148c8890106) (w 0x173c1db433f8c0e 0x13e427783b6896f 0xad40528bf49757 0x5f4195827704e6))))))) (q (q (q (q (q (q (w 0x47c1ca839302f6 0x14b439886f90da6 0x260c20a87f50eee 0x6841a48bab09fa) (w 0x224443f887d08ca 0x21ec148837906fe 0x1a1c3458885111a 0x212c440888b0d12)) (q (w 0x300444488930106 0x16b2148c897110e 0x17245d44bf58b92 0x16b41f88b789753) (w 0x30463988c1097f3 0x30562858503076d 0x2eac54786070c65 0x1a1c442888d0b86))) (q (q (w 0x305e44980830d12 0x21f451781210659 0x20441bc837f10fe 0x10fc2ad85ef043a) (w 0x21ec3698bab082a 0x1a243458777110a 0x14cc44980830afa 0x222460b889108ca)) (q (w 0xa464438c010522 0x1aea5f0cbe10a51 0xeda60bc60d1486 0xeac1194c1d8c16) (w 0xdfc60b85ef0bd2 0x2eac20a8abb0c16 0x1a24345888510f6 0xa4444380831126)))) (q (q (q (w 0x1b54143887e8757 0x2f441378213072e 0x13e455a4bd185d2 0xa441d589ff0106) (w 0xe4a148c8871126 0x50429543ab8692 0x105c51984af183f 0x152c1074c218e82)) (q (w 0x21fc4088a2f12c6 0x225c1bc8c210a52 0xe52107c4ef1756 0x83c43d4a2f8692) (w 0xf643fa819b0d16 0x2fe42d684fd09ca 0x20c44984470b86 0x2af4586420f8b2e))) (q (q (w 0x16b455ec3b909ca 0x28f444286230b6e 0x11942c187710d12 0x1fd427e8ab49847) (w 0x308c612c0830336 0x224c10788910bee 0x300c44b888f0b2e 0x300444488871126)) (q (w 0xa7c529420f8522 0x5f419582b500ce 0x1cc437c86d30726 0x18444b18632853f) (w 0x13945d584ef0a52 0x308e2e185ad17f2 0x30962328c250b05 0x1e862db869d0f41))))) (q (q (q (q (w 0x309e33b83030d45 0xe5413b8221053d 0x21fc43e8121065a 0x1aec1a0836b06c2) (w 0x309c36a82370c2e 0x7e40f88c211022 0x66c55e87a10b62 0x21ec5d584fd0fea)) (q (w 0x28f4344868b110a 0x1ddc3b887310da6 0x308c4488465184a 0x111c42588811116) (w 0x224c1078c030106 0x165c6008889110e 0x302a107c291111e 0x13f43fa819b181e))) (q (q (w 0x16846068689110a 0x225c44780830d2a 0xa7e4498c03151e 0x15643448bab1109) (w 0x20c148820f053e 0x300444488871126 0xa4620a8b06841f 0xa7e33b835d0d71)) (q (w 0x2c1e43f895d145d 0x2ad2600c5b70b59 0x20c1078c0b89ea 0xdc435d420f9126) (w 0x1b52607c60d181b 0xd444084c218616 0x222c1db8b1b0ad6 0xd0435d884b1102)))) (q (q (q (w 0x1b521a8c7310726 0x9241494c238cee 0x2e3e5c78628984b 0x2ba2614c5a70bd1) (w 0x1e743208c2b948a 0x11942fb862316ea 0x1a1c44685c31122 0x100444980830b6e)) (q (w 0x2dd61078539111e 0x30b61b783710da9 0x30be41681330445 0x582618cb1b1059) (w 0x58631985ad08ba 0x44408682b9018d 0x3fc416812302ee 0x1b6427580c781a2))) (q (q (w 0xee41f386ab0006 0x1264321849b093e 0x11345e080170072 0x22045738aff0a36) (w 0x21ec34488851096 0x285c3bb86e30d16 0x1db4500876b13ae 0x43629c84650afa)) (q (w 0x5de06880ff0ac5 0x5da15ccc2909d5 0x146415c80ff1702 0x21c215cc3ff0932) (w 0xdfc43e85638266 0x275c08682b90a3a 0x1ddc3b585f50df2 0x2244232857d169e)))))) (q (q (q (q (q (w 0x16842db8b750b86 0x1a2c43d820f0a72 0x1a2444284fd0fea 0x31a086c0831126) (w 0x1aac36c8a0307ce 0x127c00186bf09d6 0xe424c86430936 0x2bfc28d83b9002e)) (q (w 0x275c500844d089e 0x1dac3b686e3142e 0x2204445857d0eee 0x1a2444285391096) (w 0x1c12063c68b10f6 0x6c431d826f13de 0x13f43fa8b9d10fe 0x119423388910fa6))) (q (q (w 0x31c44942b988ba 0xefc2df8700818f 0x1b1439c86fd0052 0x17fc1a582250e12) (w 0x146435386ab065e 0x190c24d849f0c92 0x100442588811116 0xd2438240298806)) (q (w 0xa42b1851c877f 0x2eac214868b10f6 0x1a2444284fd0fea 0x1b4c3b780831126) (w 0x28043b589d70eee 0x83c29c857d0eda 0x6bc5178b688053 0x18cc13784890fa6)))) (q (q (q (w 0xa444886070c6a 0x1ddc398837f10fa 0x31c200888f0afa 0x14e4345887b0572) (w 0x10a427e87f5021a 0x224c34488851756 0x2572014c20f0106 0x21fc14a87050032)) (q (w 0x2e4c1a08a43039a 0x15ac2208379070e 0x1ad435b8a8f0866 0x1fd4444860b172a) (w 0x3fc61740199122 0x1b2427585e30e16 0xe424c849f0c8e 0x147c28d83b9002e))) (q (q (w 0x285c4eb8a45089a 0x2d3c2be85f90ed6 0x2214425888115ce 0x1194345887b0d12) (w 0x204461686b8818f 0x31c086c5330a76 0x172c4488019111e 0x83c2db869d0b86)) (q (w 0x21ec4448029112e 0x13f427c8bab0d16 0x20c4498689110a 0x13ac24c85208573) (w 0x1dac1dc80d113ae 0x11942c18b0d161e 0x16643e98c1b1122 0xe1c5c9882d1636))))) (q (q (q (q (w 0xa444b820f0c16 0x13e45d5868b10f6 0x1a2444284fd0fea 0x2f021f3c0831126) (w 0x285c4eb844d07ca 0x22042be80c70ed6 0x33a063c6891096 0x5bc0b9882d0276)) (q (w 0x2c3402c818d0336 0x2dcc1dc86d5185a 0x204461387f50b5a 0x13bc5d585330a76) (w 0x18440b0449b89fa 0x31c3b58891142e 0x21ec2d0849b0afa 0x1a244428bab0d16))) (q (q (w 0x11945068890818f 0x223c2cb80c708ba 0x225c10782b907ce 0x22145d588890052) (w 0x31e04188930d12 0x14cc29d8c0f1021 0x170c2e5801882c3 0xd1436340198d3a)) (q (w 0x1afc19682f905ea 0x34c06a86d306a2 0x11942c18b0f0eee 0x1f4c00c8c1b1122) (w 0x21fc4168b1b0b32 0x21f41bc83871726 0x212c440888b06fe 0x13bc27c868b10f6)))) (q (q (q (w 0x87420184fd0fea 0x22145d5860b0bde 0xffc04188930d12 0x83c0638401111e) (w 0x664448029112e 0x300a014c45d0c75 0x224c60588930032 0x1db42be40198106)) (q (w 0x2f0c4488a1b08ca 0x21ea063c7c10b86 0x2234107c68f16f6 0x7f429c80c7818e) (w 0x118444642b987f6 0x12b420a88850d1a 0x132c1db82b9110e 0xae61fd81fd0f82))) (q (q (w 0xfc45fc84e503f9 0x7f21a8c97f0b26 0x1a3444284f9041e 0x20c15c8351111a) (w 0x2c2429c84470032 0x1a3444284f903fa 0x111c15c8351111a 0x196a107c0830032)) (q (w 0x83c44b42b98966 0x2e54063420f9112 0x31e1fd81fd0f82 0x15ac43e87bb1605) (w 0x2e5424c83610362 0x1b5443f834d0d6e 0xc1c30581fd0fea 0x13e427e8c270616)))))))) (q (q (q (q (q (q (w 0x1a3c442887b1756 0xd44351888d0d1a 0x22243348447018e 0xd464ff834c818f) (w 0x25fc5a643618f82 0xd841f883fb09f2 0x6410780c7110e 0x170c58a40c78106)) (q (w 0x212c440888d17ae 0xf9e2fb8b4e841f 0x2dec329440388ca 0x1684347859510f6) (w 0x6431f84db041e 0x223c29c869d0802 0x170c5a6449b8106 0x16dc20188910936))) (q (q (w 0x126e29c888f0106 0x19b43bb8c110d45 0xa3c0d886d50afe 0x18ec43f826f0512) (w 0x119c44887d3173a 0x22045eb845d08ca 0x20c00c863f1096 0x168c615876a893f)) (q (w 0x146623284030afa 0x9bc43f81b1077d 0x178a2b1caf1050e 0x147c35585a5064e) (w 0x275c5228a01089a 0x15f43b5876d142e 0x18ea2d1c5390802 0x168c22e84671812)))) (q (q (q (w 0x21f432e85630daa 0x2dec5438ad30ca6 0x1a3c43d84ef0032 0x1fd424f85191122) (w 0x14e426d808309fa 0xd243af45198802 0x1854144863c8ac7 0x16842ca85188b47)) (q (w 0x136c27e87f5093e 0x14e444784010106 0x17dc5db45198936 0x2ff22d2c53908ca) (w 0x25bc28d45bf8692 0x1dac43e89d70552 0x6c45fe857f0692 0xc1c186887f0fea))) (q (q (w 0x14e404180190d46 0x17fe1fb8bec8bf3 0x17e4321c65d1491 0x1a4443d85390802) (w 0x18fc44785a51122 0x6424d88811096 0x1464442868d111a 0x126e44480c7112e)) (q (w 0x223410785cb0219 0x22442328b98841f 0x12645bd8b950c22 0x1a3c2ca887b0ca6) (w 0x146644784010b42 0x16961c989d10b05 0xdb4232887f0362 0x1ae440888910682))))) (q (q (q (q (w 0xba4299853b0462 0x223410786a3093e 0x2eac27e87f50a32 0x223c200863f09b6) (w 0x83e00c80830cd2 0x275c4af84dd0a35 0x11942be876b142e 0x172c448810d093f)) (q (w 0x1376346888d0b86 0x184c3988bd11775 0x15fc4488777176a 0x1a344468447093e) (w 0x6c41858c270daa 0xc343fa830710fe 0x223c20084dd0d46 0x21ec04180190cd2))) (q (q (w 0x126c10788850d22 0x1ae224fc889018e 0x127c2998b9504aa 0x1a8c613830b0daa) (w 0x2214348887b09ba 0x6424d8669041e 0x223c20088890106 0x170c2ca420f818e)) (q (w 0x1a7420186531122 0x170224dc88f0b6e 0x16841d6c667075a 0x1bec2ca87a90f06) (w 0xafc11f86530dfe 0x1a9c35682070cba 0x1db451e8a010c4e 0x17dc201857d0ee2)))) (q (q (q (w 0xaba24fc63f08ca 0xb0c05c82dd067a 0x5ea26ec6a30cae 0x1aac599851981ae) (w 0x1ddc3b686f91402 0x29245c9887b0afe 0x10fc21a85288bf3 0xa3c2d186d48db3)) (q (w 0x119c31e85a38fa6 0x19742fc470188ba 0x13f43fa849b09ba 0x20c5d58a95023e) (w 0xd3224dc019095a 0x126c44b85f98ab2 0x20c2568bab0db2 0x100c448449b8032))) (q (q (w 0x1702384c5b70b86 0xc343c1850f07c2 0x197415f86a30df6 0x1a9c3568207047e) (w 0x1db451e8a010c4e 0x127c2be84cb0ee2 0x1a5423285f70806 0x6c44f78bfc8807)) (q (w 0xc3418387f510fe 0x1a8a24fc8970106 0x100c448849f0c86 0x21ec00c884b1116) (w 0x223444b87090d22 0x221c24d88850d1a 0x2224063888f041e 0x17d45a744038106)))))) (q (q (q (q (q (w 0x27fc448834d08ca 0x127e2db83fb0b86 0x25404d81850399 0x184c12b83fd136e) (w 0x1adc4ff855d151e 0xe4c13783410d72 0x15fc3bb8731072e 0x1fd443f86d50362)) (q (w 0xba418683070616 0x19a424f8c270d46 0x1a3443d888d0806 0x20c24d88850d22) (w 0x83c44380c71112 0x119458741858032 0x170c275889101a2 0x1a7432985950b4e))) (q (q (w 0x100e27e87f50336 0x47c55e8bd5161d 0x19b4380449b8a56 0x126c232889109ba) (w 0x4fc416819b0806 0x14ac36c87f5023e 0x100e2568bab09fa 0xeec24dc73503d5)) (q (w 0x127e2fb851115d2 0x4fc416898316d1 0x273c24f83ff0a5a 0x188c3ce87a5148a) (w 0x18fc440888b0b6e 0x1a4443d85490a8e 0x204420188850d1a 0x221c0c285330a96)))) (q (q (q (w 0x11940418019041e 0x31c44785f71112 0x6c41a485a4893f 0xaa43fa887f10fa) (w 0x195c174830d060e 0x137604180190d46 0x7e4173864d17f1 0x5042878a3301e6)) (q (w 0x2b7c29583b10286 0x3ce26e86a10cd6 0x2234348887b088e 0x204420188850d1a) (w 0x221c0c285330a96 0x20c00c80c7041e 0x137624f888908ca 0x177c1a484050445))) (q (q (w 0x1cc4522839315d2 0x1dfc3bb876b03d6 0x1cf439d85830e1a 0x1b541f081b1046e) (w 0xc2c3fa850f10fe 0xba4181830d060e 0x151c31f88811116 0x1a4443d868d0a92)) (q (w 0x152c4088403110a 0x83c44381850a66 0x222423280830032 0x8de063888f0bee) (w 0x8dc351864b17f1 0x223422384dd0996 0x204420188850d1a 0x221c0c285330a96))))) (q (q (q (q (w 0x22240418019041e 0x21ea11bc49f018e 0x22442e1869101e6 0x2214346888d046e) (w 0x14cc2a588110806 0x31c1078887030a 0x111c04180191112 0x2e6c2d1863a81e7)) (q (w 0x2a1c079845d08ce 0x22442e1869110f6 0x2214346888d046e 0x225c2a588110806) (w 0x83c44381850a66 0x20c00c8889018e 0x132c3258ad081e7 0x170c5fc85ff01e6))) (q (q (w 0x21ec44682371122 0x100c44286910d1a 0x111c44b854b1022 0x31c44480830032) (w 0x614299820f110e 0x12b436c8baa818f 0xebc4e7858281e7 0x11943d088110f4a)) (q (w 0x170c2e58891185a 0x309c61086a2846f 0x1a3443d888d046e 0x95407988850d22) (w 0x31c334834d0d72 0x222404181850a66 0x31e00c820f110e 0x265a0c2c439076d)))) (q (q (w 0x3cc2fc420f88ca 0x68459f40f39756 0xc1e30986b6846f 0x100e1db86110699) (w 0x194a202c4a713fe 0x164c5d4449f8f7a 0x31c282801489bb 0x256a00cc0830032)) (q (w 0x1dc451e862906f2 0x117423b857d0fa6 0x170c20884551122 0x223443d8bab07a6) (w 0x1a24343868b110a 0x6444185b71126 0x107 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1116972981198831736),(10,133605763907758),(12,1425487),(20,132506721845329),(25,900811744359817350),(60,113810124980367),(65,75264561553616358762881116),(66,13318999609771288756258),(67,1878069771875614780),(96,76171514199766513923891408),(121,1139547611231641815),(134,76473560885451966210875483),(140,5111768930011970680768722793513099),(141,9335156015712461103312),(176,76473228844061388218015835),(182,76472675527300427052957844),(187,86446129026652080552804378),(192,1950094376806318112),(193,16644423795),(194,121510263660744),(221,120960977158219),(227,76171292834334579537559726),(228,69823804916390293650161802),(233,282280554095039643588122443794),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,14905419600110310195234),(241,95117554827398),(245,194621209362531),(249,623993417178057513059625566343),(253,819750800968704134),(254,1094503916161794222),(255,1035927981128999046),(263,111225787599529900205940815),(273,1342104577746755594),(274,1342130966025822218),(278,1062978718233223343),(280,5132051341429269262949304771518555),(281,837765199746654346),(282,1053944578930204810),(283,842268794339991585),(286,7383693401798483610300883088785451),(328,1139539913509396685),(335,1139547609687875765),(336,11289920813158069854226),(343,837769598330101906),(344,1089973376486105234),(348,1094498968963268755),(369,98417968865401),(370,8892371093253520957623),(377,9150449786876590481433),(387,1139544862318100653),(398,1116998273120780461),(399,1116998273120780440),(400,1053962173599539338),(402,7932883661052659376161),(412,9335115471767922434203),(415,1085496717980836042),(422,1139547611231781084),(424,9335174031210750632136),(428,309519165923766794971811274812),(432,76473745663677919422644398),(456,69823399119540917132550219),(464,968374536876777610),(465,12215238771),(469,11806479192865622130720),(470,7545947725658798511526516850327592),(471,95664021446685),(479,37782510945674365168386080),(480,16617114724944771795730637837180223498),(482,827042477460455760500823244872),(499,37783101309060161311834192),(502,15200585535083281694728),(506,109412682498185),(513,76473745663681218024734920),(514,76473745663681217957617864),(515,24181431311140196295327758),(516,12175256455500821782538),(517,12175328513094859710474),(518,827043686533867342118183862342),(548,132505111232621),(559,8966176086145489240238),(560,1094504467595583690),(568,1292568831210225696),(572,123709286916303),(581,132506252378321),(589,282281160255261593010564563010),(591,9003105606939157643476),(592,12470512451469814947858),(603,1121528814004502732),(606,1139544311555875029),(622,9187573052624927908041),(646,8080457616942011859078),(652,10551785325735635533849),(659,66196474086762586370695314),(678,123709890977992),(683,121510733349021),(689,12802603372845937917984),(692,139103053611165),(696,1135030266232520860),(697,1585329197751205905),(701,8080457604843490779166),(712,26296350451642499535708185),(714,15705358563),(715,16242262243),(716,436892596644823057),(725,209463475404832),(733,11806353092076122865689),(734,13577348635934797078569),(735,5050916748228279694518374927654944),(736,13282196222757367775272),(742,1085496717980950733),(746,9150670557827942711496),(758,8670987641972487217325),(766,13577366650333038248013),(767,1135039612953878729),(768,13429788191944845393964),(769,13429788193594314162220),(817,1044962121573015718),(819,13724918087124272185396),(828,9335169527061367455956),(841,15053083658781287170102),(863,14351864145614343323654),(864,8486466158039661658246),(865,14499438098204019736582),(866,14647012050793696149510),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,3023169),(872,3514655),(873,3547451),(874,98967724851368),(875,3318029),(876,130306826453197),(879,3449113),(880,3514649),(881,3547417),(884,3416349),(885,3514653),(886,3547421),(887,24181431311140196295327761),(891,136354475982944),(892,3547423),(893,14499591230488700059682),(894,14647165183078376472610),(895,14794739135668052885538),(897,14757935753601934344246),(898,3579082717203525926944),(899,1139544860908806301),(902,3350827),(903,3186995),(904,3219763),(906,3350835),(907,3383607),(909,1121528814205984976),(910,3416379),(913,3121467),(914,711649014735487006),(920,3547457),(921,9298240006267967611082),(923,14462787848422581518390),(925,14942313105852063088706),(926,15052993570294320398402),(928,66499000721093871629738118),(929,3219811),(930,3285347),(931,3187019),(933,71032878368518053767520456),(935,3481935),(937,76171182140359338062610634),(938,2312442308819152052944432278290450),(941,2892119),(942,3449175),(944,1292583126337929242),(946,10551893412126692425745),(948,1035908187906162790),(953,1058469622188753101),(954,3285357),(956,1089951383434608754),(957,1080944184179867760),(958,76171182131347190535807180),(964,267427390867211971266286649376),(965,3416427),(966,3481963),(971,69823509818040105039192202),(972,13466573562360965169186),(973,1292566082363998234),(975,3121521),(977,139104060407989),(979,601709892007898259261230530698),(983,15975443367817631907869),(984,810746350761476242),(985,16980476117),(986,123709018079325),(987,3449209),(988,11806208973589243494429),(992,1094505017351143598),(993,1085489020191482032),(997,24181431293125797785845777),(1045,9335151512112363839688),(1062,837771247731761298),(1064,819735405792378934),(1067,864771402066083904),(1069,963869287847886934),(1071,981864992377716826),(1073,1008886590141939808),(1075,109411771653769707727052827),(1078,34156139261156903793066016),(1082,11584848044704326213661),(1084,1134987379708313724),(1171,1058470721632542810),(1187,16644882614),(1199,12322934001327489499206),(1200,827018908498896205596313862214),(1201,14228791499),(1202,113813011112078),(1203,16644882646),(1204,3383583),(1205,2629919),(1206,1445673074652561430),(1207,134156727500883),(1208,1292568831210160160),(1209,10551947470165694996502),(1210,932357836364963985),(1211,1950094376537817120),(1212,1292568830941724704),(1213,76473450479738995181469900),(1214,8264979067335235330075),(1215,1094503917638443206),(1216,14430077081),(1217,1585320400517603359),(1218,6420029937636218462235),(1219,3383611),(1220,240188176272792579633177690143),(1221,8855148803293056737310),(1222,4612208489316651335712),(1223,3579082717203458818077),(1224,1058466873409683663),(1225,9150666051479267770566),(1226,116562125701262),(1228,116562259992721),(1229,8855139778499468304443),(1230,1058439931279917086),(1231,1585329197751148561),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,16644751534),(1235,16644489303),(1236,136353804632150),(1237,16644751542),(1238,1008885485730537503),(1239,1094477525801844870),(1240,69521315265630145689002184),(1241,11806479192865622130736),(1242,10551974489564368805902),(1244,139104596893867),(1245,1445688469694529562),(1246,1139543212648366288),(1247,14161682635),(1248,1013430877135569050),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,37782916796570231252451357),(1252,1581086),(1253,963850593868234838),(1254,1292586425543950368),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,3121473),(1259,3383643),(1260,2892123),(1261,2842939),(1262,9335151511563212128460),(1263,3121499),(1264,1013431426891784399),(1265,1040449725382910154),(1266,1139534414675706009),(1267,139103322218696),(1268,990912328437964954),(1269,1139531116141191322),(1270,76473745650166570851934412),(1272,1414228693312036890),(1273,1139544860908986573),(1274,136353267761230),(1275,117660630564928),(1276,117659959279646),(1277,9150548936445525671993),(1278,138550679928919),(1279,139103053766856),(1280,3416445),(1281,14315123807345938333762),(1282,136353804435486),(1283,123709420912793),(1284,15100985497),(1285,136351656951838),(1287,136352328237120),(1288,136354475720800),(1289,1139547611231699122),(1290,1094504467595583658),(1291,3383631),(1292,2892111),(1293,3416411),(1294,2744607),(1295,136355885326525),(1296,9187528005075795230806),(1297,1139543210836205744),(1298,1085494517078237350),(1299,1085494517078286505),(1300,990912328639307915),(1301,1044962120432017583),(1302,1134992872366907451),(1303,11806479192865622065184),(1304,19647110820264355939139598),(1305,95667310641286),(1306,66196252509633430609363084),(1307,132505111175335),(1308,16174882992),(1309,8855446075509857976462),(1310,3481969),(1311,133605831188693),(1312,9298167939323382202461),(1313,129206173802669),(1314,3383659),(1315,1040445877024571527),(1317,113812742193233),(1318,1445688469694595098),(1319,19647258443769736931311642),(1320,2028448957264014187361744988487686),(1321,2028404384168011861222355525255174),(1322,132506990542897),(1323,936862532081139847),(1324,1711502556964683836),(1325,1116976274834137143),(1326,127008761258150),(1327,1085484072456282316),(1328,1711498158918238268),(1329,1058466322848465038),(1330,1139543212648317098),(1331,1139544862318485724),(1332,1139531116342493384),(1333,990912328639144083),(1334,139102985756733),(1335,1085497268072218825),(1336,2028463814962558657141726528421898),(1337,851278747542053002),(1338,1058466323049865370),(1339,133605831123122),(1340,14020088508102268911676),(1341,8486470663288824971398),(1342,1094495120404332698),(1343,13577366650333239574576),(1344,1040449725315760270),(1345,114363102093451),(1346,34155069322960886986653713),(1348,7084252354570109820987),(1349,118211594215559),(1350,14832730312),(1351,1810641),(1352,936862535503962271),(1353,968388282987135177),(1354,120410617782426),(1355,16443343048),(1356,15101255884),(1357,968389382498336903),(1358,1013430876397363357),(1359,986403780806901914),(1360,16711950540),(1361,132505110683697),(1362,121510196510920),(1363,23879015370781403396653070),(1364,7084401006900636123292),(1365,136905573728361),(1366,123709823721632),(1367,139104060407869),(1368,1585362732856344601),(1369,120960977641674),(1370,14362722419),(1371,117661570228358),(1372,3023201),(1373,1139539913039519898),(1375,1094498968963555482),(1376,1058466322915647686),(1377,118211594494102),(1378,76473561196239931173388491),(1379,157786428899360),(1380,3579082699059637731350),(1381,601705055714328446696587255830),(1382,75264524642109967228846280),(1383,10551929440923711389721),(1386,27808651491856696322809878),(1387,309504657042854804172140847118),(1388,127007620407462),(1389,1099011915513651410),(1390,1139544860908822701),(1391,8634067138824709456076),(1392,11806479192865420607517),(1393,9298244509318241820880),(1394,34155991687204313848217632),(1395,4169401060405050687502),(1396,13356005721448725102666),(1397,1121528813870252208),(1398,15101165721),(1399,104576031414278396255133725),(1401,157786428801056),(1402,3579028655864109285390),(1403,10552321323360592281614),(1404,10551803340134145040406),(1405,5756068777307792465944),(1406,1040449725517127830),(1407,12765709902292852490266),(1408,190771777732640),(1409,3579082731498653351962),(1410,1094475326778884154),(1411,792339660002100402860151234592),(1412,1094492921112412250),(1413,1099011914909311159),(1414,3579028681705518579744),(1415,3579028655864109285398),(1416,13577312604388730871887),(1417,240188176272815098181674483743),(1419,95664021446673),(1420,228704928890912),(1421,76473265854643675301404699),(1422,76473265796096880548749403),(1423,240188175867049786649616834577),(1424,15436464249),(1425,626471413208890032881827225804),(1426,1562802403186180128),(1427,12215238759),(1428,14161641672),(1429,12765709898993713274909),(1430,176478126571552),(1431,134156726722611),(1432,100616991907901),(1434,14362722407),(1435,15436464215),(1436,8966176068551625236614),(1437,936862535235461255),(1438,1589788262728417302),(1440,1139545411738632373),(1441,37782510945674364966928413),(1442,114363102478471),(1443,968389382498762887),(1444,95665900724278),(1445,1053962173263995023),(1447,4169450606599229636688),(1448,1085494518957662409),(1449,123709823778849),(1450,12215238777),(1451,8634058125577939419334),(1452,16644489390),(1453,7637735751472508313633),(1454,932340790109265950),(1455,3514715),(1456,8486466158589753508040),(1457,29319808793396580555415574),(1458,12765561280205473407007),(1459,968389378673074311),(1460,12282347584),(1461,783713203091152929),(1462,783713206245531681),(1463,6752292010645347065938),(1464,12215238743),(1465,1121523315976364201),(1467,70126220951341723301773511),(1468,8560329705974331457736),(1469,7785350253501261512795),(1470,1040455772629418119),(1471,3579082717203525992480),(1473,8707921672962785788108),(1474,614085967264501865862003212471),(1475,95667176087585),(1476,1058466873409683661),(1477,134156726853715),(1478,9298276039463033012434),(1479,309519165813032273038830600224),(1480,1139544312227045589),(1481,95664021446681),(1483,1139544861982859464),(1484,55314776151206132804354122),(1485,9298244509318241714380),(1486,1085495067505336465),(1487,1062978719844114637),(1488,4612172457219889520669),(1489,8523328116589763641482),(1490,104576695564619044209549341),(1491,15680295474736128606282),(1493,16711868620),(1494,1630433372470599754),(1495,1040449725315334227),(1496,981902380739747991),(1497,15680754848495592890442),(1498,626471413245769999232159981660),(1500,123708816728209),(1502,235851754471504),(1503,11806780993964106776608),(1505,7018315433057865028918591479316571),(1506,76473265854643675704074271),(1507,2744641),(1508,73450951463264434129682638),(1509,118210788769875),(1510,76171477315286115515269330),(1511,8966203116541158547657),(1513,73451135939714570174259374),(1516,29319845686869884500394006),(1517,139104396075209),(1518,12550783040),(1519,968369587665166474),(1520,8929215044004330766538),(1521,1085491220020101280),(1522,777500098112323837167787278395),(1523,7343088963674035323827095184318523),(1524,65894353330339971014951115),(1525,1085491220020125856),(1526,9298244509318174605513),(1527,76473708765689470978261197),(1528,136354542985390),(1529,13761721467540317995042),(1530,1121523315976511686),(1531,1414224295265525810),(1532,1044962122311319758),(1533,136904768422005),(1534,5050916748228279694518374927663136),(1535,262473513392650549699564290058),(1536,127008761233513),(1537,15436464243),(1538,8560329705972183711912),(1539,1139544862318362829),(1542,1139540462862180509),(1545,7932883665451578638470),(1546,16711778457),(1547,1139539913106604205),(1548,136905574121529),(1550,1139541013624946888),(1551,990912328638898323),(1553,9335174032306101125288),(1554,7084346957107501006992),(1555,1139547610493149365),(1558,1139514621251879069),(1560,76473265854643679798190107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd422b819b16b9 0x31e5d584fd0822 0x224428d864715d1 0x275c52285c30722) (w 0x15fc343876b111a 0x223c44b88931726 0xf9c4484511910e 0x1fd4288845d08ea)) (q (w 0x644418bab09fa 0x20c44785b7112e 0xf9a288c893156a 0x170c4f1889108ba) (w 0x2eac2078687111a 0x2ad42db80191106 0x2224041888f0a22 0x300a041c893112e))) (q (q (w 0xf9e5d5841113c6 0xdfc43e8379160d 0x6bc398868b10f6 0x15f444887d30eee) (w 0xf9c22e847508ee 0x220c5d584fd0fea 0xf9e4498ab50032 0x300c288c3d30b59)) (q (w 0x165c00c8883156a 0xf9e449889707ce 0xf9a020c04114e1 0x2642041c8890106) (w 0x10d435a43e78996 0x1a1c44689e30866 0x168c54789f28b47 0x224c04180191106)))) (q (q (q (w 0x305a2d2c69d1756 0x7c44f186d5151e 0x309c2cb85b30822 0x223443d851107a6) (w 0x2eac44986870d16 0x6444185a50bf3 0x20e4498ab50106 0x169602d807915ed)) (q (w 0xeda321c40f17c1 0x93411946478822 0x1c06609882c8d43 0x1c26038806b1465) (w 0x1ada39ac675076d 0x133c4c847398c1a 0x27b41db44cf89ae 0x190e1da86428ebf))) (q (q (w 0x16923bfc17f1059 0x5fc3804783823e 0x13ac380c0d1003a 0x1be44eb851b0932) (w 0x2e4c2bf87770ed6 0x107c02d89810fea 0x278c22c83ff0822 0x1e8600c888307a6)) (q (w 0x16c06881890efd 0xedc30586788313 0x11e02384568cf3 0xf9a3bfc41f0be6) (w 0xf2422a43e789a2 0x224c04181828f4b 0xcfe208833e8107 0x264429684af0f05))))) (q (q (q (q (w 0x2ec29347bb8836 0x106c4c8852d0a4f 0x128c07d8afc8f7b 0x7c1db8a3303f6) (w 0x11641fd840f083a 0x21c610883d313c6 0x7c5ad8b6903f5 0x16d42d684590422)) (q (w 0x25761fc899292b7 0x12428d83251795 0xc9622a845907fe 0x265e1b583670da9) (w 0x26de13982770d99 0x20442ae836d0d71 0x13743e08bc293db 0x27ce15a81d293df))) (q (q (w 0x2c4c1c98277014e 0xd24382827312e6 0x2dbc43e887f105a 0x21ec1bf8379070e) (w 0x222c4f7888d0d1e 0x1ddc37c87310c7e 0x7f24f7c76b13ae 0x221a506c4ad09f2)) (q (w 0x225c4448a0d13de 0x13f43fa49ef8106 0x22244f78a0d9726 0x1e9c32d49ef9122) (w 0x221c28d849903fa 0x71c1ff841b083e 0x1a44446887b0b26 0x220c4f788850d1a)))) (q (q (q (w 0x1dac4eb80830032 0x8de11b8bdc8f4f 0x220a4f7c3ff08ad 0x11742bf8019018e) (w 0x1e9c2be846f0fa6 0x7f2063c8911112 0x2dbc4ad84990792 0x71c20d88870b26)) (q (w 0x1a34348888d10f6 0x292625583b692b7 0xde41c38b6b10fd 0x31c4ad888494e3) (w 0x1e9c2be845d0afe 0x6444180831112 0x1e9e00f81fa818f 0x256e5748b8b0a35))) (q (q (w 0x1b343c387ad0759 0x188c3138207047e 0x103c4434207857e 0x278c1ff8bab12b6) (w 0x222c2d0820708ba 0x275c44a863f1096 0x1dc451e876b148a 0x2804353865d0d5a)) (q (w 0x2d22103c5f70eda 0x1ab410388850d22 0x225c2fb876d1402 0x21f44c2851c840f) (w 0x126425682a9110e 0x194c32a888510f6 0x22342ca868d0d1e 0x1a9c356865d040e)))))) (q (q (q (q (q (w 0x1dac3b689d71402 0x223c2fb80191106 0x1eac3334207912e 0x29c459342bf8e76) (w 0x29c45b843ad911a 0x15fc50688850e77 0x222406382070f0f 0x31e44a88910106)) (q (w 0x1f041db841108c1 0x81e2c984dd097a 0x2dbc52e8361110d 0x1954348887b05c2) (w 0x19a456d84990b26 0x7f2170c207110a 0x4cc24c81771586 0xdfc43e8a7116de))) (q (q (w 0x1a3c43d8387105a 0xb8444680f3110e 0x223459a80191106 0x220c3bb86f905c2) (w 0x1a4444242e18032 0xb86170878686c3 0xe440c48baf0a35 0x275c3bb86f908b2)) (q (w 0x26523c3c3d30ed6 0xf4c57e84ef0312 0x212e21d8b1a8f57 0x1e41fb8497105a) (w 0x14741ff845b0e12 0x1dac4eb87870a36 0x12642588b0907a6 0x28343bb86f90f56)))) (q (q (q (w 0x2dbc43d44979112 0x126425688870d1e 0x125c44685950ca6 0x223c33480191106) (w 0x20c44a80c705c2 0x28342bf42e19112 0xb86444889505c2 0x21f45b784df12e5)) (q (w 0x21ec1c3882d06fe 0x2b1429444978d22 0xb7435185c913fe 0x1a8a3c3c6690cae) (w 0x17241e485b305be 0x256e21d852685bf 0x27fc1db834d13d6 0x221c3c384a705be))) (q (q (w 0x19a4348887b092e 0x6444187770df2 0x2a3224bcb370e76 0x1cec2bf49858866) (w 0x27b41c54497892e 0x221239dc175032a 0x225406382e1092e 0xe42063c0831112)) (q (w 0x1a5c5f38b4f08ba 0x291450086a70d5a 0x17dc3b5876d13ae 0x1d8c5d9899285c3) (w 0x1fd41c8832509f6 0x15fc2be8b9308ba 0x6444183d305c2 0x1e82170c6951122))))) (q (q (q (q (w 0xf4c2c9897f12ba 0x2d52192c0191106 0x223c170887d06fe 0x31c44b8695064a) (w 0x2b2a170c8890106 0x1fd420e882d1726 0x220c07b83a101fe 0xc965aa80d10032)) (q (w 0x125e44384ad15fa 0x31c041888905c2 0x71a170c0191106 0xb844d241c78836) (w 0x15da170c0c70d2a 0xec41d981190a1a 0x7f44c88b470a62 0x2c8208cc4ad0836))) (q (q (w 0x264a170c0c705c2 0x164c4bf850d87f6 0xe845d747a187a6 0x11641c880490a36) (w 0x195a1c8c3d313c6 0x19bc5c98973160a 0x3fc5c287f5105a 0x2bf41fb80d101ee)) (q (w 0x2dec07bc3d31112 0x1dac37c89d70722 0x20c34a88890eee 0x1a1443d80191106) (w 0xe44538857e8723 0x125c444868510f6 0x1a5444487a1111e 0x220c04182e1018e)))) (q (q (q (w 0xfe422a42e18032 0xa4422f83c912fe 0x307a1c8c5930836 0x20b40ca88110aba) (w 0xe8638480750966 0x31c34a82e11349 0x199a063c0c71642 0x19ac32942e197e6)) (q (w 0x18ca24bc4a508bf 0x170c4f1895d886a 0x295438249ed88ea 0xde4356887f0bea) (w 0x2234347887b1662 0x15fc3b68a0113da 0x2eac3fa84751726 0x2a1e00c888309fa))) (q (q (w 0x29c41bc8bfd10fd 0x1a44446887b1662 0x222454388850d1a 0x1152543c897018e) (w 0x11d452f4abd8822 0x11ec2e78b9a94bf 0x11ec5494acb876e 0x1d2e1d8874a9527)) (q (w 0x21fa543ca871129 0x9bc1a0839b0e0a 0x18445c986390d6e 0x13f45d587f508ea) (w 0x26c42ca849e8737 0xec41da8bb50e96 0x2f6c3d983b695a3 0x25dc3bb4ad38c0a))))))) (q (q (q (q (q (q (w 0x2e4c558887f12ef 0x9bc3fa82e9073e 0x173c51c850b0d46 0x2ac6109863a873f) (w 0x165436a85c30d46 0x195c3298613058a 0x134426587b30d72 0xe6c5688ad3076e)) (q (w 0xe645df439b8cd2 0xd0439886a305d2 0x1ae43bb8b170c56 0x2a3c2be87d3069a) (w 0xe7c1cd845d0906 0x2a1c00c88830cd2 0x31c0418889112a 0x278c5a584588733))) (q (q (w 0x67c2bf439b87a6 0x286c41687d30eda 0x12c428d80790e12 0x2f7c4438afd0932) (w 0x26541ff8413081e 0x2c841da83d313c6 0x22241d883b50a26 0x1a5400c88830106)) (q (w 0x2f0c443439f8732 0x46608c8bd3179e 0xe6c256870115f9 0x116402d80490232) (w 0x7f208cc3d313c6 0x2c820fec3b7094a 0x1dac37c89d70232 0x1fd45c9857f0eee)))) (q (q (q (w 0x20c444839f1302 0xe6400c8883018e 0x20b407f8b548233 0x3fe57e80d112e6) (w 0x221a1cfc2a916a9 0xe7c43e80ff064a 0x194c32b859515fa 0x129426986f91726)) (q (w 0xedc0fe87770fea 0x11d423d857d1302 0x20c444811908ba 0xe6400c8883018e) (w 0x3fe1cc8695134a 0x2e6a08cc2c5055d 0x1844618439f92ba 0xedc44380790b4a))) (q (q (w 0x13ac25284ad0962 0x15fc3bb86f90312 0x1c0600c888308b2 0x18442ca84bd076d) (w 0x1c041e985d50f82 0x1c0634a80191106 0x195c2ca82e315f9 0x7f433784a5097a)) (q (w 0x220c3808475076e 0x7f634a89a50032 0x1c2425880eb09d5 0x29c45aa42e388b2) (w 0x2d5a0fec1fd0e03 0x6245618ad3095a 0x11642bf87770df2 0x7f423d83b1078e))))) (q (q (q (q (w 0x195a0fec0191106 0x1b545198671054e 0x16cc3098a37003e 0x269243ec5c50c66) (w 0x3fc380869503fa 0x20c44480c70732 0x31e2198aa48107 0x164c32984cb093d)) (q (w 0x26943468669111a 0xa6432a40ff910a 0x188c55c858283fb 0x16dc438845d0733) (w 0x1c061e985110b6a 0x225444685c30a21 0x1eea4aec67f0d0e 0xf543bb845b0df2))) (q (q (w 0x106c22e87410b06 0x152c40885330f7a 0x22240418539110e 0x22323a0c0191106) (w 0x165c34385f70e02 0x644418741111e 0x22240418539110e 0x2ad444b88911126)) (q (w 0x128c55a47019126 0x264423a847b076e 0x14e444385330f7a 0x220c44988890106) (w 0x257444247418032 0x165c34480191106 0x225c44987010e82 0x1d065258b0e8e03)))) (q (q (q (w 0xf5454d801d01a2 0x4fc0a0882d1466 0x12b4514852b023e 0x220c2a588110a66) (w 0x14e444387010032 0x25764448083112e 0x6444181c7166d 0x225c29c88870e02)) (q (w 0x257444288890106 0x12cc0e483b6838f 0x14ac55f841d081e 0x7e45be41c98a5a) (w 0x7240a181411466 0xf2c0fc85b28393 0x12cc1db8a330b92 0x14ac20e840f094e))) (q (q (w 0x292c2c143cb8a5a 0x1e3c37c89cf0b4a 0x292e00c88830f22 0x116c22e8af30b49) (w 0x292c57483ff168a 0x50c0a08a3307ae 0x7242c783cb023e 0x1a34348888d10f6)) (q (w 0x152c4088533134a 0x20c44b8539110e 0x1c0400c88831112 0x223c448895d110a) (w 0x12cc60f41c7838e 0x223e1eb85b28393 0xf2c0a18a3303f2 0x1a440e385c310f6)))))) (q (q (q (q (q (w 0x7244ae8885134a 0x14e4443854b1022 0x20c2998889112e 0x71e38080191106) (w 0x11ec2e28b3b0b65 0x129c51983b707ae 0x14b4295841d081e 0x22140e38b368e03)) (q (w 0x10ec2d141c792ba 0x1a742e58c2d0d7a 0x225444685f91756 0x168e449867f0d0e) (w 0x2bf22fcc20b0b65 0x8ca4aec0bb0166 0x2c742f485eb083e 0x22120b0c60502c2))) (q (q (w 0x6444185a38b46 0x14ec40881c70a66 0x292e4448083110e 0x2fba286c50d0b59) (w 0x1a245254a87876a 0x2bcc3dd4a4b9126 0x1ef420d845d08b6 0xf4c04185331112)) (q (w 0x7ea3ddc0191106 0x2bf4545811f02ee 0x1e0c22d47bd8a56 0x12bc1db840f13d6) (w 0x2bcc1e987bd0946 0x21c4108845d07f2 0x1eec2cb85110b6a 0x20c299888907a6)))) (q (q (q (w 0x6444181c71496 0x2fd21fcc893156a 0x82c0fd47838792 0x1ef621d83b68f77) (w 0xfe644983f91805 0x58407f82070f41 0x20c00c88830b26 0x71c1fc8889110e)) (q (w 0xd3427c87c082c3 0x14cc07f8681112a 0x71c1fc8161111a 0x5dc5ac40ff8106) (w 0x1c220b0cafd0f56 0x1f4c22c8755013a 0x160c2b9845d08da 0x145c0b089690ed6))) (q (q (w 0x18fc440888b0932 0x20c29a853707f2 0x220c1e984db1112 0x19bc56241618032) (w 0x2bf40c4845b132a 0x1e4618417787a6 0x11641d884350b4a 0xf4c443839b13c6)) (q (w 0x1a1427c88948313 0x10c45cc83b710f6 0x1174252888707fe 0x20b442583b6840f) (w 0x116c2d2807907ee 0x12942588189040e 0x5de1e9888702ee 0xed421a834d0a25))))) (q (q (q (q (w 0xe6c4f182e30762 0x160c2b9845d0fa6 0x5840bb89690ed6 0x222400c888307a6) (w 0x3fc44380830a66 0x58644881c707f2 0x4342e5830b0d45 0x2694348866910f6)) (q (w 0x1be407b410d910a 0x1a14252877710f6 0x11ec44a85130b06 0xe6c4c08bab08ba) (w 0x220c08681610462 0xfe404188890032 0x3de07f8887038e 0x139421d843508a9))) (q (q (w 0xd3432984f9076e 0x221444a84bd0cd2 0x1654299868d0d02 0x6444180f7111a) (w 0x3fc04181c707f2 0x743a0882c81ef 0x25740688a3301fa 0x3fe08f83d315fa)) (q (w 0x144c1e3832509d5 0x260407f8595097a 0x14ac4c88895081e 0x12b407985291452) (w 0xfe404185331112 0x6444180f7038e 0x1e1c4ad875e81ff 0xd3443d83cb05be)))) (q (q (q (w 0x22144d286910cd2 0x149c29441618722 0x5820bbc40f13d6 0x71c07f80830a66) (w 0x6444180f707f2 0xf5c0fc8a2482c3 0xb1451982af0daa 0x14ac32b83350172)) (q (w 0x11ec29341899452 0x129c25983b70e02 0x1ae430986110312 0x192c43e41898d6a) (w 0x115422c85ad083a 0x5dc1db83c90b8a 0x6243378a5f0cde 0x71c041853302c2))) (q (q (w 0xfe400c888301ee 0x223407f8b3481ef 0x2ae431440f781ee 0x586237857301ff) (w 0x6261db84a9183d 0x222407b8a710745 0x10745d141c79126 0xd820fcc45708b2)) (q (w 0x21ec0fc84771302 0x2c5c3e98a710e12 0x72407b8b930fea 0x221c299854b1022) (w 0x71c44480830a72 0x81e44b80191106 0x1e6384807916d9 0x107451983d51669)))))))) (q (q (q (q (q (q (q (w 0x72403c845708b2 0x221c2a58811038e 0x20c29988970a72 0x64441888901ee) (w 0x221203cc207111a 0x1f4c23b868d1302 0x220c07b8b930fea 0x2c5c03c88890032)) (q (w 0x81c446888901ee 0x224c34485a280f3 0x221c29d88110a66 0x220c44480790106) (w 0x28345ac41c78032 0x4361d6810d14e2 0x1ae43e083710c31 0x11f41db866f0d6a))) (q (q (w 0x434041420788ee 0x71c03c888901ee 0x6240fc410d910e 0x300c0c4c4590792) (w 0x220c041853302ee 0x71e03c810d0032 0x5cc26782570c31 0x27241b68bc50e76)) (q (w 0xedc0668a71031a 0x28ca118cb930fea 0x15ec29680e7083a 0xe2c0d0813f0316) (w 0x11dc23e823110fe 0x8dc538818d038e 0x644418b930fea 0x20c2998079021a)))) (q (q (q (w 0x5b20e3c88901ee 0x1c2443f81410192 0x14cc0e3816d96b6 0x1fd403c818d0106) (w 0x222408680f71726 0xeb20e3c0191106 0x7241d0820703f2 0x6444181c71126)) (q (w 0x1e408683af1022 0x2224041853301ee 0x1fd40c6816c838f 0x5b61d788111726) (w 0x5dc0b681890759 0x6444181c70906 0x1e408683af1022 0x2224041853301ee))) (q (q (w 0x6607b8889170e 0x1a2444284f50305 0x14145f840798032 0x6403c8893002a) (w 0x1e64ed832c8033 0x2d5a041c9e70cf1 0x3de1d883f117b6 0xedc4cb843f0d6d)) (q (w 0x13441fd85d10d3a 0x1ae43088734821b 0x173c2e889970d76 0x5de06b8ad482db) (w 0x279a0c1ca8f0d69 0x71e2c681898a0a 0x18ca0fcc69d0d69 0x18ca103c3b7087e))))) (q (q (q (q (w 0x2a820fcc61103f2 0x4340b6423188e6 0x5b6269867a821b 0x264a11bc1290a39) (w 0x1cc43d42df8b26 0xb8e29c83be80e7 0xc964d583d3128d 0x2d0a19ac13b10a1)) (q (w 0x152c38243618a96 0xbf4458439186ae 0xe8e1a383948743 0xeb629c89d3145d) (w 0x109a1d7c5930be5 0x26521dfc45b08ee 0xf2e54d83d50996 0x29fa19ac13d0669))) (q (q (w 0xbf45bf43f98d9e 0xe4c15d86aa88fb 0x26ec51744a986a6 0x4c436444cf8692) (w 0x15841db4517825a 0x14ec4c745278aca 0xd0c17a83928af7 0x16962448a228b47)) (q (w 0x19e6007800d10a1 0x1eea33dc25f0b65 0x19e2130c01f04c2 0x163c60046798012) (w 0x134c26586528d9f 0x1c261c4882e8e03 0x21ea39ac37b1135 0x164c380473b8712)))) (q (q (q (w 0x214403f887a8e83 0x1e1e26584b48eab 0xe523d0c73b105d 0x14a23d5c6ad1546) (w 0x1ae23ddc52d0176 0xdf441747c186de 0x16ba3fac89b0fa7 0x20422c481183de)) (q (w 0x21c62658bb09097 0x21f62bf89d90a35 0xfd213fc27f10f5 0x8560498097042a) (w 0xda61b483650cf1 0x2be0b780af02e5 0x220e12782510d75 0x1d4a444c21103fd))) (q (q (w 0xeda3a9c4610b26 0x26bc15c488b87f6 0x19b432a488d90a2 0xc5433c42a5854a) (w 0xf241db4895861e 0x9b24adc9eb112f 0xdcc0f2824f03fe 0x265e21884929327)) (q (w 0x6124d2c0b503b5 0x616298852d099a 0x196c32982c9055d 0xc861908458935f) (w 0x196a4dfc9bf08b1 0xb2432d49c9895a 0x196a4f5c4ad0ca6 0x283625689eb055e)))))) (q (q (q (q (q (w 0x28ba511ca95153d 0x7ea1fcc27907f2 0x28962d685b50422 0x17a2519c4cb1535) (w 0x16ca350c5f30d42 0x2b0c5114a4b87f6 0x2a7e1e985b494e3 0x116c22b83ef0309)) (q (w 0x2a8e1e683b687df 0x1612552c3d31449 0x15ba2c2ca7f1572 0x2ad635c86b7087e) (w 0xf4c54089bf15f9 0x132c2728994937f 0x2b0e1e985b29573 0x7e00f80210b69))) (q (q (w 0x8627583cd1445 0x16ba4f7c45d13dd 0xd2c1944a238b86 0x8c40e3429b8536) (w 0xd2e2e78632838f 0x1ae42918bab093d 0x195419d83310be6 0x1a8a562c6690ca6)) (q (w 0x2b14445c84d1116 0x19a432a8653017a 0x17c419b82ae958b 0x1ad435b8433058a) (w 0x1c0456245f18c16 0x195432980bd0be2 0x18ec30e45f18cd2 0x1a8c18d81e50426)))) (q (q (q (w 0x30541db896307f6 0xa941bb85eb0be6 0x2f42f8888b0676 0x222e38086550ca6) (w 0x2b162f584350be5 0x23744aa806315ad 0x240c3f488c71086 0x1f2c5c7884895a3)) (q (w 0x1f7a578c46904f2 0x133a57bcaf10d22 0x2bdc3ee890904f2 0x20c423487ca95ef) (w 0x1f52582c8b90fae 0x27dc57b889f15e2 0x2b460c68ad1160a 0x14b404a858d023e))) (q (q (w 0xf643cb83f50a1e 0x7dc1c485b50772 0x7641198b45003e 0x7a40f3821d0532) (w 0xfd605e833b055e 0x1dfc51284e507b5 0x472578c005045e 0x87414c83f515a2)) (q (w 0x941dc82c7109a 0x6c04a8b4507b2 0x14b408f801f04b6 0x7640fb85b50f2e) (w 0xabc0f482330712 0x8cc1bd80bd0676 0x110c30385d315e2 0xec421f843b086a))))) (q (q (q (q (w 0xcec15781e903ce 0x7e2db80bd158a 0x99431c85b50ba5 0x127c11984e504b6) (w 0x17a420a84190862 0x79c0f486a3003e 0x2b1419d82af109a 0x2f42f8888b0762)) (q (w 0x7e38086550ca6 0xe62163c4690c51 0x67c3ec433b88ca 0x15fa1ccc8d51066) (w 0x18242f543f58a96 0x228c348890a8ba7 0x222e1c080188c53 0x14b430e83b5093d))) (q (q (w 0x13c02587330bd2 0x11a431c88ac95a3 0x343924af188ba 0x215a57bc00f0012) (w 0x215e004800d001e 0x18ec30dc43b0c35 0x29741ed4b058c6a 0x2c262c985b4960f)) (q (w 0x12d2589c5930b5d 0x11bc4814b15899a 0x14ec4144b1788ce 0x122c31d4b1b8a72) (w 0x1b343c081ea963b 0x2c9e200844c9643 0x29ea598c401089d 0x152c4954a7b8962)))) (q (q (q (w 0x1ada58dcb1b103a 0x10fc30c4b338cd2 0x25be32e896e8c33 0x2cd61d883b30ae9) (w 0x2102520cb1b1481 0x186435c4b1b8bee 0x12341db46198d6e 0x93457b4487890e)) (q (w 0x9f413d8af6891b 0x279c4ff856e966f 0x2cee26b85690872 0x160259fc3b50925) (w 0x122c5f64b4388ca 0x2d045334b478766 0x2cec35d4b418c0a 0x170c31a4b3b8d6e))) (q (q (w 0x2d2e02681509693 0xd7633b835d0d6d 0x15e428a84d10add 0x279c41e451582aa) (w 0x15a441d880f0a2a 0x10fc31d85cf13fe 0x15fa28ac35d053e 0x1fcc41981b112ee)) (q (w 0x1a8c60a82e90622 0x20f24bbc5330cee 0x9bc31689770312 0xd7421f8a8f0a2a) (w 0x17445584189853e 0x46c351429f951e 0x46e2e88a8f053e 0x160a14fcb371059))))))) (q (q (q (q (q (q (w 0xe4c39789cf0052 0xd0441987f30362 0xba418b83190426 0xa62e886a30d72) (w 0x2114345837f105d 0xa608d80290cd2 0x20f4550848503f1 0x20ba014c11b0052)) (q (w 0x2bda1aec8450d16 0x2a82014c1890052 0x1a3441c41899056 0x1a7435a86111756) (w 0x15ea28ac5c3107e 0x1adc1b3883314aa 0x20ec40783b70c22 0x27fc2b48a8f09a2))) (q (q (w 0x2bdc0c4883d0a2a 0x20c42e885cf0d3a 0x9bc4bb40298052 0x1844550883d0c76) (w 0x6265478633151e 0xa40c4811b15ed 0x62614f863a8237 0x1ddc3988c190725)) (q (w 0x1a8a28ac1b10b06 0xd0428a8833062e 0x1fcc41e86750d72 0x184460a8aa1076e) (w 0xfdc22e829f0c6a 0x46c0148af70312 0x1ae416586a28313 0xa408d81890cee)))) (q (q (q (w 0x46e200883a8053 0xeda0c4c4010a3d 0x170c41f429f891e 0x15ee113882c8a2b) (w 0x195405e8bab0f0d 0x20b233ac5e5086a 0x14e441d4787870a 0xfec1f8897e9057)) (q (w 0xabc00586a092ef 0x2bdc0f8c1f103de 0x194c32d866d1672 0x2b443924a558b26) (w 0x20b2558c0bd0c9e 0x2cde57b8ad183de 0x295455886550cda 0x182c3078593158a))) (q (q (w 0x1d041db841108c2 0x194c5588654969b 0x1a745a685ae9563 0x1044230860b1562) (w 0x164c3a083b7067e 0x2ac61e483d707a6 0x2922568cad10b5d 0x8ac23087250822)) (q (w 0xf241eb8ab1049a 0xedc25587249493 0x29242f98ac5083e 0x29261e483d70b26) (w 0x2bdc558c5cb0b5d 0x1044230860f14aa 0x19ac33683b7158a 0xf5c2c98a490ca6))))) (q (q (q (q (w 0x8bc416460f8792 0x16ba5a6c5f31493 0x2ce457b85c703e2 0x11842f98753049a) (w 0x5c440741f18b26 0x18745d0825704aa 0x301212bc8490bea 0x2d3e0f282270bae)) (q (w 0x183e1e9860f1409 0x2bda5aac2ab1415 0x171c35d8639049e 0x7941c2823296b3) (w 0xabc5ac85d716b7 0x1e5c5c6849f0ce2 0x2f2421183b50862 0xf441ec8b790bce))) (q (q (w 0x183c0278b550e4a 0x15ec57b47978b26 0x19cc1578b5b0af7 0x10541db84a70ca6) (w 0x2d5439283d10f2e 0x26723cbc04f0b26 0x12d23cbc7970646 0x1c924cec3db000e)) (q (w 0x26725aac3d90962 0x1c925acc3b7082a 0xec41e88b830966 0x196c53b8b5516b2) (w 0x164c2f3804f0f2e 0x108439247978c1e 0x2cda5adcbe90966 0x196c5c682c90c1a)))) (q (q (q (w 0xf4452e8b5b0ca6 0x17ac30783b3079a 0x2cde2c98797158a 0x2e405a802107b5) (w 0x174c2eb4b5d800e 0xf640f98b7903ca 0x19cc3378b5d0e4a 0x183c21084a70ca6)) (q (w 0x2cdc1db8a770bd6 0x7ce2c98797158a 0x20c41c082a91809 0x2bdc2e985d704ae) (w 0xedc53b8a3f0bd6 0x2b4212bc593158a 0x95c0f2861d0b8e 0x12f4329867309b2))) (q (q (w 0x1402683db094a 0xedc0f9883b0846 0x1e5c2f58ac5166e 0x7ce307859307fe) (w 0x12f4329867303e1 0x164c1da8a77094a 0x164c0f98b4c83e3 0x7c460e8b8c84af)) (q (w 0x11842c983d916aa 0x7c612b8a0503e6 0x7c60f883cd1409 0x2b1423085cb0919) (w 0xfc41db8b5916f2 0x19ac307859316aa 0x29520f9c1f10cda 0x2bdc2e585af004e)))))) (q (q (q (q (q (w 0x7c42c98461049a 0x7bc59c823284af 0x2bdc2e585af004e 0x1d42246c1f10b26) (w 0x5c44af880f0f5e 0x13d405c80b1107a 0x20dc1dc83db0e4a 0x1e1c15743db8532)) (q (w 0x8a441883db000e 0x1c6c421848d0496 0x10cc21a84371076 0x95c1ff84150862) (w 0x19ac30783b7158a 0x164c32d81f10cda 0xaac348882e8453 0xf341e888390e4a))) (q (q (w 0x164c0f9865b0452 0xa8c00f41f39092 0x95e2c982298caa 0xe14350874116b1) (w 0x194c32a80bd055e 0xaa400f43db8b26 0x1c941e8825707b6 0x194c32a8b55017a)) (q (w 0x7c4307859303e6 0x18344dc8a1483e7 0x19541518b7315ee 0x95e2c986690be2) (w 0x17cc21086750ca5 0x95c0f9822b0bd6 0x20b2154c59303e2 0x19ac1db8a5d03ea)))) (q (q (q (w 0x2bdc1158ac50552 0x95c0f982a316e6 0xeda154c59303e2 0xabc59c8ac507e2) (w 0x142c9866b0cda 0x7c412b81f30016 0x164c154801f0552 0xf345ad42a983e2)) (q (w 0x183c2f98ac5076e 0x7c412b81f3000a 0x164c1548a770cb6 0x7c412b81f31492) (w 0x181c2e283b683e3 0x175c1d8875283e7 0x29dc336867103e6 0x289457b82a30caa))) (q (q (w 0x13c117822b08c2 0x164c2da8211000a 0x1c92115c1f112fe 0x195411980bd03ee) (w 0xa9633682a50ca6 0x282c0fa837f0465 0x164c2da81e9054a 0x8442bd822b03e2)) (q (w 0x7c44bf85930b6a 0xa8e1518a0a8457 0x183457b86710caa 0x25fc2da821104ae) (w 0x164c11585eb03e2 0x7d41c082ae84af 0x1954152c82d03d2 0x8442eb83b30cfa))))) (q (q (q (q (w 0x7a40f8897f0b6a 0x17ac12b8ac50c3a 0x29da154c5930456 0xaa42e483b7054a) (w 0x7c42da897f0c3a 0x164c1158ac50bd6 0xa8c53b425784ae 0x170c2e981f315ee)) (q (w 0x25fc2da821104ae 0x164c11585eb03e2 0x2bdc1538a7684af 0x16d410885d303e6) (w 0x8ac2f581f112fe 0xb7a0f9c2570b26 0xeda151c3b30cd6 0x18341518b8d0b92))) (q (q (w 0x2f4153865315ee 0x7c44bf85b50422 0x164c1158ac50bd6 0x19f212bc1f304ae) (w 0x1872151caf70c1a 0x172415181e90ce2 0x95c32a8a77076e 0x8ac2f58ac503e6)) (q (w 0x7c44bf85b50422 0x1dc22b41f18b26 0xdc435e41f38902 0x2f415842118ad2) (w 0x8da115c2c90c9e 0x2bb212bc49916be 0x1a3c28a42a38762 0x2112152c82f1416)))) (q (q (q (w 0x174458242a983e2 0xf460c785188563 0xf6e1bf83871061 0x26b43e881b31079) (w 0xa341438678891b 0x145630586ba89b3 0x14664568465113d 0xa16142828b0cf1)) (q (w 0x11e2145c5531381 0x21ea2bdc58d09da 0x10ec54b45d386f6 0xfdc5478b3b0d72) (w 0x19ce279854c8c1f 0x3b607380ed10a1 0x19d61d883b50a1d 0x174a35ec4e710e1))) (q (q (w 0xc1444a472586f2 0xe662468398860b 0x1ec2076c0ef01d9 0x11ec1a540ef801e) (w 0x3de1fb80f68697 0xe4215fc59f057d 0x79415843918356 0x11ee1d889b08563)) (q (w 0x2d9a23ec1b108f9 0x1c0a8448d803a 0xa0c58e4787800a 0x25fc2c98b768f2f) (w 0x1ec620d83ee8f5f 0x9e01385a91111 0x108a416c4011741 0x280453c44238862))))))))) (q (q (q (q (q (q (q (q (w 0x175a444c76d10e3 0x8ca2ebc5af14ba 0x22562f585e9009e 0x1a8a042c0850b81) (w 0x11a447d497f85a2 0x2b1430e49ad8fc6 0x3c00849b18bd6 0x16d24dcc009001a)) (q (w 0x10042904a49960e 0x2b4620085e294ab 0x110e31984431735 0x2a6257bc0b30205) (w 0x3c0ee4b078aca 0x75a59bc009001a 0x12b43294b39801e 0x22264448b42969b))) (q (q (w 0x29fa5aac0d50d95 0x2a323cfca790f3e 0x1aaa546c4eb07e2 0x2d824b7c51d12de) (w 0x7c44204b598836 0xc2c59b4b5b908a 0x2b7435c4b5d8606 0x3c00481d895bb)) (q (w 0x1a8c358863496bf 0x2d9e307863a96c3 0x2d9a5b4c28d0ba2 0x1a8a086c37b021a) (w 0x207235bc6b70c5a 0x1adc0864b678242 0xa1c5b4837b1846 0xdec36a410d821a)))) (q (q (q (w 0x4341b3836b0d6f 0x2da633486a28dab 0x2dae47d84011239 0x2d825b3c13316cd) (w 0x43436a828d0ba2 0xa362008ad4821b 0xc5c18886130d6d 0xc4435b46d5821a)) (q (w 0xc1a35bc10d062e 0xa1c08686350d3e 0x43636a86b706d6 0x1ffa183c68f1289) (w 0x218a34fc0e301ae 0x1ade006800f0012 0x1b560948133101d 0x1a7c3fb80d91141))) (q (q (w 0x22ac598889e928b 0x65c0cd87e296c3 0x3c004876896db 0x120c31d4b6f801a) (w 0x29c62568a7096e3 0x14ac53e83fb1309 0x11e45414b73895a 0x2dde09083d096eb)) (q (w 0x2dee17781990725 0xa8433387150f59 0x1a4448b4715856e 0x84c14a4b818d16) (w 0x2e162b28aec852b 0xaba5c3c4f71036 0xcdc5398b8b8016 0x196c4f386710d76))))) (q (q (q (q (w 0x1e428f4337971a 0x2e4e4b486dc971f 0x17f25cac53302dd 0xaec15f446b88d6) (w 0x1aa41c985490a8e 0x1cf22fec5f714f2 0x7f25ccc5490a8e 0x10842f941fd8cba)) (q (w 0x197c3328b209747 0x19960fb8b7c8cbf 0x126a590c9b70f01 0x15242a3864108da) (w 0x28f453c86a914fe 0xe54394872d1402 0x11b623685828937 0x5a224dc5f70935))) (q (q (w 0x164c488464180a6 0x29aa5bec68f1702 0x1c45234a6b8966 0x242c0e4881a80e3) (w 0x2ea629985390a96 0x272a5d7c41b0f75 0x106c5a24bb1968a 0x263434c8b7e9767)) (q (w 0x2ede09786be976b 0x19525ddc5c30d45 0x2efe48988a116fa 0x164c558c1ef1561) (w 0x2f0e34789109783 0x26ac336885b1782 0x244c11388a1177e 0x2c12113c8a11702)))) (q (q (q (w 0x24545108b49049a 0xc4c42d4a218b42 0x9ec2ff84cb0a1e 0x24545108bbb04fa) (w 0x18ec2d38458977f 0x11b42fe4bc588fe 0x291439889cf0f7e 0x17dc2ef87910f1e)) (q (w 0x15e40d08bbf0bfb 0x176410e86a511ce 0x2f2e12d8a20977f 0x242c40d81bf1381) (w 0x47c09981210a66 0x2dec1968a790ffe 0x291439886d30f7e 0x2f2c2fb85df0f22))) (q (q (w 0x26ac3428bbf121a 0x195432b858f0b2a 0x23441a486a51142 0x89c2ec821d1072) (w 0x216a4e0c63f1176 0x2454510827d04f6 0x7ac59089b29443 0xca414d85df05aa)) (q (w 0x1efc39886d3148a 0x28842fb86a90f92 0x26ac347866d1222 0x216448789c10cba) (w 0x23441a486a51142 0x22ec11385d9043a 0x89e4508b810c7e 0x2ea429681431761)))))) (q (q (q (q (q (w 0xa6e29c890b0a66 0x181c2efc4110bdd 0x28864bb83b69383 0x2df44888ac514ee) (w 0x2c8648988a10d1e 0x2c845d8cb811141 0x10d413184569643 0x185413e885a977f)) (q (w 0x1f7a5e5c71b0c76 0x2ee45764bcf84f2 0x2f4e3ef881b17a3 0x2e6a5e1cbc31141) (w 0x1a9414d871b086a 0xa6e2a5881b0b86 0xa6c5cdc45d1305 0x1025eac1a117fa))) (q (q (w 0x11b42a485470a72 0x245453c8ae90bfa 0x243c473844717aa 0x1060d0863f0bb2) (w 0xa0c3ef84671305 0x17f65cd85c30c76 0x17f448a84651305 0x17dc52c86548bfb)) (q (w 0x2f5402089150b1e 0x28044e785fd11ee 0x1c9c394872f148a 0x6841c989ab0d0a) (w 0x29662ec88a1121a 0x14b45a28b751395 0x2ba453c83ff0a66 0x1c9c3948a451402)))) (q (q (q (w 0x14243ff4b7588f2 0x129c2598b7516f6 0x2dd632a86570b1e 0xedc58e8bbf0c65) (w 0x2d1c2e184ff08fe 0x14cc5a989729737 0x275c195851d05b2 0x2d4e0998969130e)) (q (w 0xe4c53c818d0f69 0xd245a987270f7e 0x1f7c0ce83f88f6b 0x242a240c45d0902) (w 0x195c5ba84990f6a 0x1ffa240c4810692 0x1f243988b7b1412 0x12045a9c65d0d52))) (q (q (w 0x22845cd89150bee 0x26ac2ec83490d4a 0x5fc28489448903 0x1c9c0ce806312d2) (w 0x9bc14189b30fbe 0x2dd62e184ff163a 0x47c284894502f5 0x29e41ff85330a5a)) (q (w 0x25a45228a0115d2 0x2e6e1c987270e52 0x64c2c68b870ffd 0x242c5cd818d0332) (w 0x26ac1a488a10f6a 0x1f7c27f84868f6b 0x1ffa5c3c45d07f2 0x6640ce819317a6))))) (q (q (q (q (w 0x12644d587b5170e 0x2d4c32a86570b1e 0x23dc5ba89150bee 0x228452c89ab0902) (w 0xa6a240c8390692 0x170c5e5429b94be 0x2c3c08f852e8f6b 0x192c3da845d12c6)) (q (w 0x3054485829b17f2 0x14cc29c866b0cda 0x6842e18bfd1776 0x1dc5e789c48537) (w 0xcec47b899500b6 0x1a8c2db85a70a06 0x2ba2297c1a10caa 0x2c4423581eb0812))) (q (q (w 0xe404287810e92 0x5ec2368273136e 0x273c1ca897302fe 0x1cc437c8a45147a) (w 0x1f243df87c50f8e 0x17dc297865d0d52 0x68416b829b122a 0xd2442c890f121a)) (q (w 0xba42d0863f0bb2 0x1ffc17582ed05e2 0xbbc3ff850905de 0x22845e1848113f6) (w 0x2e04590883911a2 0x89e45d88a1044e 0x6740c98bd31219 0xa6e0cc87ff0342)))) (q (q (q (w 0x12d2163c279058d 0x147a204c65b14ee 0x89a235c6ad0bb6 0x14e456342278712) (w 0x120627f848a88db 0x14be5008a1b12dd 0x2642113c37b044d 0x17cc3288a7502c6)) (q (w 0x9c452941638836 0xe5406e82ed05d6 0x1b44393817b0726 0x1c844c3805f00ba) (w 0x19461a4832b15ae 0x47c099828b1215 0x239c5e887df0ca2 0x24423dac859121e))) (q (q (w 0x24524b7c68f0bfa 0x244c5ea80410936 0x24444b788f702c6 0x243434289ab0d1e) (w 0x2914450890f11ce 0x273c3948a010e4e 0x63413783950e5e 0x7a45dd82968083)) (q (w 0x2134115891103ce 0x14ac4d5868f055e 0x1042a981c10392 0x48410e890b1036) (w 0xcac194811f0266 0x9bc1ca8727130e 0xd2411382991142 0x63445d883911a2))))))) (q (q (q (q (q (q (w 0x21341158bba8083 0x16fc2998ba90a56 0x2ea44d741639176 0x2df400f85810456) (w 0xfe43978913139e 0x245413c846f072a 0x26ac347891102c6 0x194408f81331216)) (q (w 0x6fc0de890d0fbe 0x228442c890f11ce 0x22ec1a482270532 0x8741364297831a) (w 0xb6c194805b03da 0x25a438b898702fe 0x25141778b7b0e4e 0xd240f6c8a10ffe))) (q (q (w 0xfd4284890c85b7 0x273c393839313f6 0x4841958721130e 0x10416d82971036) (w 0xd241138299031a 0x10645d883911a2 0x106c489849b15d1 0x98c48a83ef07fe)) (q (w 0x25bc48888f702c6 0x243c47389ab0d1e 0x1cbc4e78a451142 0xcac099890b023e) (w 0x9bc1ca8727130e 0x22ec11382990692 0x58c145890c82c7 0x4cc090890b1036)))) (q (q (q (w 0x1c9c4c3832b023e 0x89c14c826f072a 0x17f20b1c8bb0692 0xd241ca872f139e) (w 0x1c9c16b83928517 0x11b44c3829792e6 0x11b61a481330656 0x2d2431d843b1829)) (q (w 0x8ac53a449b8b86 0x23dc4898b7d003e 0x9e4237828b07f2 0x242c34789111356) (w 0x2284113829908da 0xb3c157422b9176 0x15c0e4816f02d6 0x1f7c2858c150aae))) (q (q (w 0x11b448589ab0456 0x228411382991072 0x15c048422b9176 0x1f7c037802d182a) (w 0x2e40a186511396 0x216448788e7023e 0x89c14c88a11176 0x126c48a428b9072)) (q (w 0x11b4485828b0456 0x22844d5868f1222 0x1040b182270532 0x8ae46888391176) (w 0xa5a145c7b51071 0xcac39089870da2 0xa5e41c890b0266 0xcac39089cf07e9))))) (q (q (q (q (w 0x8ac40d82cf8242 0x23441a482270532 0x27ea115c8bb1072 0x261c39383930a12) (w 0xa2c40d81210656 0xa64450822b121a 0x20e44688349044e 0x234414d80411176)) (q (w 0x58c16d422b9072 0x10411587ff0332 0x234411382991176 0x1064508b811072) (w 0x1020b1c26f0729 0xd3c16740418712 0x4cc29c8bd8844f 0x1061bd80408457))) (q (q (w 0xa2e1b7837110b5 0x2da4167c6851231 0x246c14582170426 0x11b61a689aa85b7) (w 0x1ae424dc6691355 0x194659989aa8bfb 0x1ae4167c669059d 0x25cc485855d05b6)) (q (w 0x246c1cb872712d2 0x26216dc26f05de 0x177448947178062 0x17d42c783ff0bca) (w 0x4cc296890a8f6b 0xb64195484d823e 0x21340bd885b930e 0x1c9c4b48a450f6a)))) (q (q (q (w 0x195435a83410726 0x20e446888a10936 0x246630585949223 0x2da41a685cb182a) (w 0x244417489fb1426 0x126458149118516 0x195c486813312df 0x157435985671216)) (q (w 0x1ace41c89110a66 0x1d9c37c82d912e5 0x126424d86569223 0x228414b89110a3a) (w 0x234441c890b0266 0x25be4b78656852f 0x4cc4b786af0ca1 0x15742b3890b121a))) (q (q (w 0x22ec35985fd0a66 0x1946020891b1072 0xb6e45082db1071 0xb3c32a87b50d69) (w 0x25a4522817b109a 0xd042fe42cf8e4e 0x1ffc4a282cf16f6 0x10441c891b1142)) (q (w 0x2b1c4b942cf9176 0x15742b3890b121a 0x251416786af8a66 0x20e446888bb0ca2) (w 0x2be2167c0411236 0xe54393896910b6 0x48446883471142 0x8da328c8bb1036)))))) (q (q (q (q (q (w 0x2eec4d546b38a76 0x23da3daca670b2a 0x305419d843512ea 0x9e45b487df0b6e) (w 0xb2c3da89151356 0x17d412a83730ca2 0x17f448686550d6a 0x1946020891b11a2)) (q (w 0x17f432886b108d9 0xb3c50380411236 0x142c4fd446d9072 0x27fc59683930a17) (w 0x23441a3890d052e 0x244419542978a66 0x242c11b87670da6 0x195c24c82970aa2))) (q (q (w 0x48446883471142 0x11b424d85331072 0xb3c40d80411236 0x183c2c642979176) (w 0x4844b483d088db 0x126c3938b7a8937 0x20e440d87ff068e 0x22ec167829711a2)) (q (w 0xb3e5d882979142 0x126e16282c90d71 0x305432985cb1231 0xabc18c80bd16d2) (w 0xd3435c836f0516 0x246c5d889ab0cd2 0x2aa2145c041059e 0x19a41a686b904aa)))) (q (q (q (w 0x246c1458bb11352 0x245a145c041059e 0x22ec14c829d052e 0xb6c5c042979142) (w 0x22843ff8839128a 0x2dda0f6c83903da 0x206c14ec1210f36 0x22843ff883903da)) (q (w 0xd042fe891a83db 0xa5c14588d103da 0x9b20f6c8bb0082 0x7b45c0428b83ee) (w 0x262448641ed9142 0x20e42ae85671216 0x48452642cf8a66 0x38401b86be85b7))) (q (q (w 0x48457c817d01ba 0x1b440af82410d8e 0xbac19587210dd6 0x239c1ca839305da) (w 0x23444508859121e 0x206c16d81210a66 0x2d9201bc839059e 0xec01e832f13b6)) (q (w 0x5f406e80e10d7e 0x1c5a01dc13302f6 0x1f7c48a81bd091e 0x16c363827504ee) (w 0x243c473817d0076 0x2b1c137813310b2 0x2434596850b072e 0x15742b485671216))))) (q (q (q (q (w 0xd141a383431036 0x20e446888a1006e 0xd1c14e40378a66 0x1ffc4a286af1036) (w 0x22ec14b81ed006e 0x2344020891b1142 0x234441c829b1072 0xee27f8be2806f)) (q (w 0xf62c68501090d 0xcaa020c6690d71 0xda0f6c39305aa 0xeda01bc37b0712) (w 0x90631c8a39087e 0x2a8214bc12b176d 0xb3e2c6829d8aca 0x17c201bc0371109))) (q (q (w 0x2f415742db8b26 0x18941f485c0817b 0x91611f82450c4e 0x16321f4c6050c71) (w 0x20e2285c1b90922 0x13441204551928a 0x170623f863a8483 0x14be29c81330a5d)) (q (w 0x17c64428385006d 0x14be09989f10a5d 0x17ba2fec40116c9 0x12da313c24904a2) (w 0x12de31c863b0c2a 0x12dc14fc489053d 0xca405489f28913 0xfec2b440a9865a)))) (q (q (q (w 0x180a30acb690082 0x123c31d46038f32 0xaac15c448f8b8a 0xf60e2803c8573) (w 0x71641c83891109 0x19464ac85391251 0xd7e1ad835f0cf1 0x2c0c2bf84df1679)) (q (w 0x1bae29c86aa8d5f 0x1c5e12a824f1691 0x1e6645485c31159 0x2c5c3ee84650fd1) (w 0x1ed60918ac88f37 0x22a23eec5cb0b65 0x143a3efc6910d1a 0x1ffe35184d107f6))) (q (q (w 0xe8652d83a10fed 0xbce52d82f30ff5 0x136c4a280db0fe5 0x206e0068b5e81b7) (w 0x1ed22efc60b0bbd 0x3fc5a147b58a76 0x100457f40ff88ca 0x1fbc29c87e09073)) (q (w 0x20ae4158848909b 0x216641181231249 0x2062357c1330d5d 0x209a42dc8f90252) (w 0x21e2442c8130d0a 0xb2407748798a72 0x228609988988593 0xdca45dc05702d5)))))))) (q (q (q (q (q (q (w 0x18ea47bc6b505a2 0x1c9c0f6490f8b8e 0x7b637889690e3a 0x4e2488cb6b1261) (w 0x2ae05586c50dca 0x4e648085f71205 0x246a362ca8f02d5 0x1f7c5e146e593fa)) (q (w 0xc642e586a2922f 0x211c340883e9233 0x24007877a9237 0x6ac40c496f801a) (w 0x26264cb871a92eb 0x205a4d4c66d0d45 0x14ec40b49cb832a 0x27c6308871a93b7))) (q (q (w 0x206a4f9c53b15dd 0x1de2124c2170492 0x24006800f0d16 0x1a1c45447798cf2) (w 0xc1c45749fb8d16 0x3c204430793f6 0x1a1445149fd81de 0xd9c30c4a079252)) (q (w 0x3bc2044a5983d2 0x22cc342895894b7 0x2aa60ca8af894eb 0x2b1e44c86851191) (w 0x2b2640381b111b9 0x2c5e0d0819b0ff5 0x2c860d081b10fe5 0x2cb6456868512a5)))) (q (q (q (w 0x2cf63fb868f1009 0x296a42bc36f10ad 0x217a52dc00f166e 0x2d4e007800d0012) (w 0x6be0cf81af0fe5 0x6bc3e8819b0f99 0x242c3468920835f 0x245434189529217)) (q (w 0x242409c86ac96bf 0x232c099892a8273 0x2dde21c856c96eb 0x2df646186811191) (w 0x7725c3c3b50a25 0x1faa5cdc0fb0202 0x250a5d4c90508ce 0x2459c46878d0e))) (q (q (w 0xdac39c4b39801a 0x13ac1f885128e73 0x2ede1e989949763 0x18e45abc43516ad) (w 0x2ada5dfc3d313c6 0x17ca5e1c02509d2 0x29e44924bcb83b2 0x250c3468914979f)) (q (w 0x2484340892897a7 0x36e16980da97ab 0x2122afc55f1645 0x75432f40858b36) (w 0x166e2ce860283ab 0x912113c195044d 0xcdc32941df83be 0xcde337855e848b))))) (q (q (q (q (w 0x12220eac59f03a9 0x6543da44898512 0xd860d583608abf 0x206a2cec3b3167d) (w 0x36457c4603849a 0x1ed609488288cbf 0x1fca591c1970f9d 0x63c4114afb95f6)) (q (w 0x63c57c4b3f9086 0x2bec0c78b2297af 0x14062808be29647 0x3400781d71491) (w 0x197c41140098012 0x245446388071086 0x3e59f8806801b 0xcb232fc46f1099))) (q (q (w 0x97422b484d843a 0x2cbc11b425d8bde 0x29264c389d70656 0x2cfe25687731531) (w 0x2e325eec4ad0a51 0x68c3e84bdf947e 0x68e5918afb101e 0x15ca57dc1290311)) (q (w 0x7644d84b23833e 0x2c5c59088329363 0x22d40d887f89643 0x2fa6340894897cf) (w 0x19025f7c465164d 0x272c4194641837a 0x2e8e1178ba29397 0x5a25f8c4a50cad)))) (q (q (q (w 0x276c4694169837a 0x2fce1c2801893b7 0x272c0d581a1101d 0x233c0d088369397) (w 0x2fe62ae852a97eb 0x300646c81a1107d 0x2ed2023c04f008d 0x302629c8c038692)) (q (w 0x1a0446c8c031291 0x297c22a4c0396fa 0x303e1c480189817 0x304605c80bb0cb5) (w 0x14ba609ca3f0ad9 0x29c260cc71d0692 0xdcc35c4c1b81f6 0x103c5504c1d95ba))) (q (q (w 0x30860cc87fc983f 0x308e2f786270465 0x1c51984b91535 0xec43058b968973) (w 0x19be3378bf09467 0x196a5cbc04908b1 0x14a25f8c2ab0962 0x6220bcadf082e)) (q (w 0x8742f74c2786f6 0x30ae2078a989853 0x2bf206dc0db0aa1 0x148c399455181a2) (w 0x278c219839a8a47 0x2e340638732985b 0x11c1194c2f947e 0x49409386be9863)))))) (q (q (q (q (q (w 0xed42538ade824b 0x7740f189b09867 0x26c613c87d683c7 0x226261ac47315d9) (w 0x17a261bc7d507f2 0x69440a4c398876 0x1a144554c3b8ff2 0xbce179889a987b)) (q (w 0x253c48481891255 0x1ed63da892a987f 0xcb44c387270725 0x2f3e5e789229883) (w 0x167c3ab82030dfd 0x128451784a90472 0x310e1c986ab0982 0x233c47185f71059))) (q (q (w 0x237440b88d311b6 0x280451687aa905b 0x1eae4b487270de2 0x1f3e0ce81930f9d) (w 0x2df2622c1330a39 0x122c5a38ae30b9e 0x2362623c5270ac2 0x2dda624c89b0d1e)) (q (w 0x5dc41e4b778b3a 0x2294498880316d6 0x228c347892082ef 0x200c5b6883c9897) (w 0x2fd447d41af835e 0x24c40d088da96db 0x3136141801897eb 0xad416b80a503a5)))) (q (q (q (w 0x25cc195820304e6 0x1be43698a2f0726 0xd2409c87c90e62 0x240c47c88cf0266) (w 0x29e23e4c83711fa 0x20f41a48b6513be 0x24cc48e893116d6 0x2fd442048fd91aa)) (q (w 0x275c500846a97eb 0x31041d587270e52 0x1ff429382fd10b6 0x13dc2798349120e) (w 0x242447c88cf09ea 0x11ae29988fb1202 0x1f6242dc9d70311 0x20cc3b280190506))) (q (q (w 0x240636a826f145e 0x240441483a311c5 0x6243b387310df2 0x1f82480c26f0daa) (w 0x1eac3b280190506 0x20ec49588d316ce 0x6414187e69883 0x253c46d87ab0eca)) (q (w 0x310436a89011082 0x161c27982410a4e 0x69440c47ab8a66 0x13dc27985270ffa) (w 0x2cb23f3c8fb119e 0x24064eb87bf14f2 0x205c3fd818f1065 0x149c62681a29883))))) (q (q (q (q (w 0x161c27b84f30482 0x10e462682408347 0x13440d1856d0732 0x161e0cc87f08347) (w 0x1fc6094834f171d 0x2e3e59e81b11891 0x2564627c4fd1019 0x17842cd82fb05f2)) (q (w 0x29141cb8c3f064e 0xd141a1873113ae 0x15fc38287770ed6 0x161217dc877129e) (w 0xc9e17188dd08ca 0x24f426085fb05c1 0x1bac356820310d6 0xd2425483ab14f2))) (q (q (w 0x29e42fb886685c3 0x146c19382e111ba 0x1ddc39881890802 0x28043b58a4513ae) (w 0x2f3a170c57f0eda 0x1f1a193c8d30692 0xc9c23284c1977a 0x2db41714585924a)) (q (w 0x15e448488f9119e 0x236c2fe88328b37 0x1cc44eb8a2f11a6 0x17ee2bf87770ed6) (w 0x1bae4848b6d0f91 0xb845b28c091065 0x15fc3b589d70802 0xcb40538c4285c3)))) (q (q (q (w 0x4cc4b98c450692 0xb84420886911b6 0x1be436989d71402 0x1ddc3b5876d0e62) (w 0x130453c42e18afe 0xd240d0884308ca 0x2d944ec857c8983 0x130446e883308ca)) (q (w 0x16141708bf50802 0x30f44a642e18af2 0x10fc51f85748983 0x238a2c2cbc90b26) (w 0x35c4b647c7984e 0xecc2b647c996f6 0x2ed448348678762 0x1d943f6486991f6))) (q (q (w 0x284460c8bb50de2 0x281c099834910d2 0x21a61cc8a0b141e 0x275c60c891116c9) (w 0x28bc3938729054a 0x9bc62583991892 0x28fc2b6843f0c72 0x2b8c43480c10b2a)) (q (w 0x304a152cb770a66 0x21a65e48593087e 0x244623389cd0ec9 0x1a3c4b6cbf31135) (w 0xe1445149cd91b2 0x13b3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,69823804974949733592563880),(6,5801363422547628973613459480379424),(7,8855148809893817745441),(8,1116972981198831736),(10,133605763907758),(12,174),(15,9187577560622870315190),(16,8523382168583801094294),(19,128106460790951),(20,9335174030106943537182),(25,900811744359817350),(27,117660227911766),(29,1121528813467697312),(30,123709823328401),(32,1139547611231649980),(35,114363102224523),(56,1040445877024596103),(57,819742553087795254),(60,1562782060006162458),(65,76473708765686172778922184),(66,297137347494716228791800496162),(67,1878069771875614780),(84,52174511276858908223245567086349860904),(85,1683603422718953213516427619811334),(87,8117414157133615882380),(94,950361788171845811),(96,76171514199766513923891408),(99,121510196502728),(109,7896026205551489114135),(118,716156463526002742),(119,98968060395688),(121,1139547611231641815),(123,1139543211507310793),(127,34155991763780352463994912),(134,139104932995265),(140,851282596369686674),(141,8043492043707663343646),(146,117570471193471488559898630),(156,940910601039015841510602686524),(176,4169432588349140631569),(177,1441249191900184608),(180,56825306493165181198278796),(182,138554908754100),(187,2609492117454485580598184480279985158177120288),(192,1950094376806318112),(193,139104597410001),(194,986403230916870298),(196,12765628834750780792858),(209,623994625734906223465709420577),(215,1008893188151312417),(221,120960977158219),(226,14362001438),(227,1139547610023583904),(228,1094495670428213395),(233,282280554095039643588122443794),(234,37783396502000237560561704),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,9298240006262598221958),(245,194621209362531),(246,86742825904327642453377050),(248,1094503917570736158),(249,1013423729169260689),(252,9335174030110165172429),(253,819750800968704134),(254,133605830336563),(255,1035927981128999046),(259,8892375600151817486536),(263,111225787599529900205940815),(264,9335151509361906786461),(266,62871485144761566481203340),(273,1342104577746755594),(274,1342130966025822218),(275,4612122900030191558685),(276,9187577560622870315189),(277,309514329630138465305336471574),(278,1062978718233223343),(280,136904298864847),(281,837765199746654346),(282,1053944578930204810),(283,12765561280206010277917),(286,7383693401798483610300883088785451),(288,132505983910064),(290,337600488073151205944757994323604841808043),(292,128105185681579),(299,15828256725347812728861),(302,71335294263840300300902575),(304,100067437764751),(319,869294795520090166),(322,7121262966551994310710),(325,8523188491806907154567),(326,264946977058585753522872246294),(328,1139539913509396685),(330,8855301948225745174700),(331,117570471193471488694116358),(333,963817603619627039),(334,136904298963101),(335,132505379938449),(336,11289920813158069854226),(337,15101141145),(338,188590986498657719147627371580813702338841358048927803),(340,1058472916629209118),(343,837769598330101906),(344,9298280541963685331113),(348,1094498968963309715),(351,297140974714950986839901093940),(355,13577312602188029632529),(356,134702188298408),(359,1121520016233332893),(365,9335174031210683621558),(367,74962367014719950362837190),(368,2676407964344470274395782121038172363422294075),(369,37782510941170765541015584),(370,8892371093253520957623),(377,9150449851754151936057),(381,1544930624696338729197707901610894539554600141220462592032),(386,869296444452053046),(387,16242229430),(398,1116998273120780461),(399,1116998273120780440),(400,70730204160228680669446282),(402,136353335009462),(403,7707909931336695836263705259753531),(410,6715331001493094449206),(411,76473524289237686672859340),(412,9335115471767922434203),(413,4169450606599229530144),(415,1085496717980852429),(421,1121528814205788361),(422,1139547611231781084),(424,9335174031210750632136),(428,309519165923766794971811274812),(430,133053122068510),(431,6973711533059362496566),(432,563003284097794077),(436,7121294492848293650486),(456,563003284097728541),(460,1008911880251637793),(461,70730683825120790760251596),(463,9298244509318241714379),(464,1116992773347090489),(465,11806208973588706623517),(469,11806479192865622130720),(470,309514329630138468605683433504),(471,1094503917571096746),(479,579421832554398342737652990090),(480,16617114724944771795730637837180223498),(482,827042477460455760500823244872),(485,968387729405624455),(488,10551785325185745502233),(493,12281397278),(499,129207314849999),(500,1139543212648169648),(502,15200585535083281694728),(503,986402131404865678),(506,1585335794820972573),(508,309519165923712737481087778833),(513,76473745663681218024734920),(514,76473745663681217957617864),(515,24181431311140196295327758),(516,8966135553199758000274),(517,12175328513094859710474),(518,827043686533867342118183862342),(523,8634067138824709456011),(529,981899631557959818),(545,9298244509318241714317),(548,132505111232621),(559,1121529913046376658),(560,1094504467595583690),(565,343043510258135009211875357728530833563680),(566,1139534415548350624),(568,1292568831210225696),(572,123709286916303),(573,8486488679886492393677),(574,4464548965583463874585),(576,136905372737745),(579,123709286916241),(580,1121528812594897041),(581,132506252378321),(582,118211594018951),(583,1085494517279621265),(587,1121529913046393045),(589,139102986346675),(591,9003105606939157643476),(592,12470512451469814947858),(596,114859759342597481028821024),(603,9187564032779745624237),(604,8929206034605582499975),(606,1139544311555875029),(608,136355146809450),(615,37781330205425513064038426),(620,8892199938323725557814),(622,9187573052624927908041),(640,1085491220019675289),(645,1085491220019667089),(646,1117024664487215302),(648,1044962122311327951),(650,1139539913106628796),(651,122407096840658888262115334),(652,8855364996965891448886),(657,76171182131347190670123219),(659,123709890822301),(663,8458542304514273450104985848602655),(678,123709890977992),(680,1040449725517127703),(683,121510733349021),(687,436899193714614294),(689,12802603372845937917984),(692,139103053611165),(696,1135030266232520860),(697,1585329197751205905),(701,1013430876867518624),(706,623995230714383414939600142492),(707,5756068733877083168796),(712,26296350451642499535708185),(714,15705358563),(715,16242262243),(716,436892596644823057),(717,5111707024244113344134342980886576),(718,1008923428546789520),(721,11806208973589042167833),(722,1139543210634641553),(725,209463475404832),(733,11806353092076122865689),(734,13577348635934797078569),(735,5050916748228279694518374927654944),(736,1085495068646301872),(742,1085496717980950733),(745,12953501750),(746,9150670557827942711496),(747,9150666051479267508390),(751,1139539912234213546),(758,8670987641972487217325),(760,14362820694),(764,1044962120431968425),(765,318540520795497411495301108545329805262880),(766,104576031414278396255363103),(767,1135039612953878729),(768,13429788191944845393964),(769,130304208887976),(775,16980254908),(778,9335174031207529119901),(780,9335151511563211866284),(781,1135037413930442924),(787,129206173704365),(788,119861130215514),(800,56825306493165181198278795),(801,8929215044004330725581),(803,1058462474557808840),(808,9298276025712023183453),(815,76170370064718250629636177),(817,1044962121573015718),(818,1040455772629491847),(819,13724918087124272185396),(823,1139544310817661106),(825,123709890978007),(826,123159665287320),(828,819754099772031030),(829,1044962120431968431),(835,131956831314032),(841,15053083658781287170102),(847,963853886832238615),(848,8670987639222433071242),(855,29319845736439718850330655),(857,12765583798204147130397),(859,1008905284121591904),(862,14631461015),(863,14351864145614343323654),(864,8486466158039661658246),(865,14499438098204019736582),(866,7711459685072970612876),(867,14315123789751604543522),(868,14942159955973048975366),(869,15089733908562725388294),(870,15089887040847405711394),(871,127006881423459),(872,3514655),(873,3547451),(874,711654509138894875),(875,3318029),(876,130306826453197),(879,3449113),(880,3514649),(881,3547417),(882,138552827887740),(884,3416349),(885,2810220604971565293022556490985457727170003003),(886,3547421),(887,24181431311140196295327761),(891,136354475982944),(892,3547423),(893,14499591230488700059682),(894,14647165183078376472610),(895,14794739135668052885538),(896,16309305557),(897,14757935753601934344246),(898,3579082717203525926944),(899,1139544860908806301),(900,100067302621214),(902,3350827),(903,3186995),(904,3219763),(906,36272091640008663909163026),(907,1121528813870096557),(909,1121528814205984976),(910,3416379),(913,3121467),(914,1581110),(920,3547457),(921,9298240006267967611082),(922,100067302703158),(923,14462787848422581518390),(924,1139544861915488429),(925,12215115830),(926,15052993570294320398402),(928,133606435250389),(929,3219811),(930,3285347),(931,3187019),(933,8671005660219488985293),(935,3481935),(937,76171292834334579537576138),(938,7637771781921882325046),(941,2892119),(942,3449175),(943,76473745650166570851860680),(944,1292583126337929242),(946,10551893412126692425745),(948,1035908187906162790),(953,1058469622188753101),(954,3285357),(956,1089971177462792360),(957,1080944184179867760),(958,76171182131347190535807180),(959,1058470171206344843),(961,1121523315976560841),(963,837756402579759239),(964,267427390867211971266286649376),(965,3416427),(966,3481963),(971,8892375602350840471697),(972,9187527987483609186358),(973,1080977169931051089),(975,37783101309053563100954672),(976,12214255646),(977,139104060407989),(978,1040445877025063113),(979,819750800968704143),(981,2810221966101053266617281858028810904766210080),(983,73450914556265487358607560),(984,1058466322848104590),(985,16980476117),(986,9298140883638609731611),(987,3449209),(988,11806208973589243494429),(989,120960977551507),(990,130306356682952),(992,1139544860908757149),(993,1085489020191482032),(995,16912449600),(996,19647258425742143007178777),(997,24181431293125797785845777),(999,702640711069343775),(1001,106115086336030),(1006,1121523314097201318),(1007,15436529751),(1011,66801084561507039807389729),(1016,37782326473734976247775261),(1018,100059853537310),(1023,75264635291046463315312792),(1032,1044962122311000233),(1037,98967590625448),(1045,9298140884736309698590),(1046,5111761502069282085085689812615227),(1052,104576695564622343550132250),(1061,936862535235526815),(1062,1414224295265525786),(1064,819735405792378934),(1067,76471642491624498616574016),(1068,8855419025868774957083),(1069,15237492540627860709402),(1071,981864992377716826),(1073,1008886590141939808),(1075,1135030266232520905),(1076,623995230714383416589069009102),(1078,34156139261156903793066016),(1080,15385147569556775731260),(1082,11584848044704326213661),(1084,76167713706561583562072155),(1086,3579082731498653696032),(1089,139102986313901),(1090,136351656935452),(1092,309519165923789313519502458912),(1093,187),(1094,601707171482019217629267410998),(1095,1044962121035858055),(1098,8707921672960638042284),(1099,1040448076048335047),(1104,6863008500583537827867),(1117,66498483964537087903039633),(1147,626468994619191869697254850716),(1150,326709956706777189055988631770224998973499),(1152,859205349520126897028248338492),(1157,126458468679770),(1159,1085494517749383337),(1160,29319845682366284873023505),(1163,15436791990),(1164,1121530463137374361),(1165,136354878177310),(1171,1058470721632542810),(1186,963870386016215063),(1187,16644882614),(1197,76473081472792229632860314),(1198,1040449725315375251),(1199,12322934001327489499206),(1200,827018908498896205596313862214),(1201,14228791499),(1202,113813011112078),(1203,16644882646),(1204,3383583),(1205,2629919),(1206,12885426230),(1207,1080962878159519856),(1208,1292568831210160160),(1209,10551947470165694996502),(1210,7600761173241754034209),(1211,133606435250377),(1212,1292568830941724704),(1213,76473450479738995181469900),(1214,8264979067335235330075),(1215,1121523863249158325),(1216,14430077081),(1217,1585320400517603359),(1218,14832722120),(1219,3383611),(1220,5050916749743348250800121921994896),(1221,8855148803293056737310),(1222,4612208489316651335712),(1223,3579082717203458818077),(1224,1058466873409683663),(1225,313091682872998208164800610350533086134406),(1226,116562125701262),(1227,8265082710607321956496),(1228,116562259992721),(1229,8855139778499468304443),(1230,65894353330339971014918343),(1231,1585329197751148561),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,98416425255046),(1235,16644489303),(1236,1121529913448792245),(1237,16644751542),(1238,8265069165717538734161),(1239,8966135548799832473746),(1240,6862837375893064073265),(1241,11806479192865622130736),(1242,10551974489564368805902),(1243,123616834470152191827386402),(1244,1116991675178483832),(1245,1445688469694529562),(1246,1139543212648366288),(1247,1040449725315334286),(1248,1085496716705767594),(1249,1139547611231568050),(1250,19647258394216945615552526),(1251,37782916796570231252451357),(1252,1094498968963571890),(1253,864778000343506977),(1254,15436611648),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,3121473),(1259,3383643),(1260,119858512216118),(1261,8043645193034236928064),(1262,9335151511563212128460),(1263,3121499),(1264,1013431426891784399),(1265,1040449725382910154),(1266,1139534414675706009),(1267,139103322218696),(1268,990912328437964954),(1269,1094498968963571893),(1270,9187564043225576104141),(1271,113808983597131),(1272,9335174030110903369933),(1273,104576031436796394391986205),(1274,136353267761230),(1275,117660630564928),(1276,117659959279646),(1277,15436529779),(1278,73450582451812417672675496),(1279,139103053766856),(1280,3416445),(1281,14315123807345938333762),(1282,136353804435486),(1283,136354073067610),(1284,15100985497),(1285,136351656951838),(1286,73450582456316567458594962),(1287,136352328237120),(1288,136354475720800),(1289,1139547611231699122),(1290,1094504467595583658),(1291,3383631),(1292,2892111),(1293,3416411),(1294,2744607),(1295,136355885326525),(1296,1094503917571178700),(1297,1121528813870399654),(1298,8523413684433464967302),(1299,1085494517078286505),(1300,990912328639307915),(1301,1044962120432017583),(1302,1134992872366907451),(1303,11806479192865622065184),(1304,19647110820264355939139598),(1305,1139544861915750605),(1306,66196252509633430609363084),(1307,132505111175335),(1308,16174882992),(1309,8855446075509857976462),(1310,3481969),(1311,133605831188693),(1312,1135030266030686301),(1313,129206173802669),(1314,3383659),(1315,1040445877024571527),(1316,8377239354492949303023205873852442),(1317,127007083511974),(1318,1445688469694595098),(1319,19647258443769736931311642),(1320,2028448957264014187361744988487686),(1321,2028404384168011861222355525255174),(1322,12765628834200420999194),(1323,936862532081139847),(1324,9335151511563211907253),(1325,8966099522201434030248),(1326,127008761258150),(1327,132505379938511),(1328,1711498158918238268),(1329,1058466322848465038),(1330,1139543212648317098),(1331,1139544862318485724),(1332,1139531116342493384),(1333,1094495670428459155),(1334,139102985756733),(1335,1085497268072218825),(1336,1094495120403939478),(1337,851278747542053002),(1338,138555109589116),(1339,133605831123122),(1340,14020088508102268911676),(1341,73450730012249808406995078),(1342,1094495120404332698),(1343,13577366650333239574576),(1344,1040449725315760270),(1345,114363102093451),(1346,34155069322960886986653713),(1347,9335169527061703000269),(1348,7084252354570109820987),(1349,118211594215559),(1350,995413729243398294),(1351,1810641),(1352,936862535503962271),(1353,1085485721589465289),(1354,120410617782426),(1355,16443343048),(1356,15101255884),(1357,968389382498336903),(1358,1013430876397363357),(1359,1040455773166624934),(1360,16711950540),(1361,1040449725651321031),(1362,69823804979453883109982342),(1363,23879015370781403396653070),(1364,10551974491763392094230),(1365,136905573728361),(1366,123709823721632),(1367,139104060407869),(1368,1121523315976298665),(1369,120960977641674),(1370,76473561110659443088392348),(1371,117661570228358),(1372,118211661652110),(1373,1139539913039519898),(1374,1058460275534569670),(1375,1094498968963555482),(1376,1058466322915647686),(1377,1044962121573064870),(1378,129207784546474),(1379,136351925583930),(1380,8855301930079440609313),(1381,76171514199766512648708300),(1382,75264524642109967228846280),(1383,10551929440923711389721),(1384,13355924648408021327914),(1385,139104396075212),(1386,27808651491856696322809878),(1387,309504657042854804172140847118),(1388,127007620407462),(1389,1099011915513651410),(1390,139104597278893),(1391,8634067138824709456076),(1392,11806479192865420607517),(1393,9298244509318241820880),(1394,34155991687204313848217632),(1395,4169401060405050687502),(1396,13356005721448725102666),(1397,1121528813870252208),(1398,15101165721),(1399,104576031414278396255133725),(1400,71333338764784021524627473),(1401,157786428801056),(1402,3579028655864109285390),(1403,6715326496793754263686),(1404,10551803340134145040406),(1405,104576031414278396255363101),(1406,1040449725517127830),(1407,12765709902292852490266),(1408,190771777732640),(1409,3579082731498653351962),(1410,9298244509318241452204),(1411,123709890945181),(1412,1094503917571063974),(1413,1099011914909311159),(1414,3579028681705518579744),(1415,3579028655864109285398),(1416,13577312604388730871887),(1417,1094503917638443174),(1418,995415378779332754),(1419,864774697848676383),(1420,228704928890912),(1421,8633787863964255625246),(1422,1085495068646342832),(1423,240188175867049786649616834577),(1424,864778000075071521),(1425,1585329197751197713),(1426,1562802403186180128),(1427,12322906976431257542726),(1428,14161641672),(1429,12765709898993713274909),(1430,136355549462640),(1431,134156726722611),(1432,12322906976431257542670),(1433,1139547611231781052),(1434,1135028616763613340),(1435,124806650757288),(1436,98967590600871),(1437,1139540462124204220),(1438,126456052252696),(1439,1094503917168582871),(1440,1139543212648267957),(1441,12987016787981905813536),(1442,114363102478471),(1443,9298244509318174744777),(1444,1121528814205984944),(1445,7490215850328657715346),(1446,1099011914909573335),(1447,5030631863957386563715866889134251),(1448,1085494518957662409),(1449,981883686357368922),(1450,1012654900665982928595003260938),(1451,71637488870292356540752070),(1452,71032878391039350506381512),(1453,1040418382992457758),(1454,1121521114201645228),(1455,136355549724784),(1456,827014676003959742973000204302),(1457,29319808793396580555415574),(1458,12765561280205473407007),(1459,981870484633411611),(1460,1139547611231748280),(1461,8265123242997524987979),(1462,8265069192108837552161),(1463,1035926881885814886),(1464,1085495067438088337),(1465,1094502817254269082),(1466,9298140900131283918875),(1468,8560329705974331457736),(1469,11806208974138932191257),(1470,136354878406714),(1471,3579082717203525992480),(1472,16242098231),(1473,8707921672962785788108),(1474,123709890470041),(1475,1117015866649149592),(1476,1058466873409683661),(1477,837769598330101899),(1478,9298276039463033012434),(1479,8486367065100608348193),(1480,1139544312227045589),(1481,2351385),(1482,6936696433977169379421),(1483,936862535571259531),(1484,123315045737123898500644930),(1485,1022435325195247754),(1486,1085495067505336465),(1487,1062978719844114637),(1488,4612172457219889520669),(1489,1058470171944280203),(1490,104576695564619044209549341),(1491,15680295474736128606282),(1492,8929151952371149709393),(1493,16711868620),(1494,1630433372470599754),(1495,1058466873409659027),(1496,74961665925842512922214550),(1497,1058466322915647623),(1498,37783396411922745173442592),(1499,1040449725651345550),(1500,123708816728209),(1501,1121530463808970936),(1502,235851754471504),(1503,596757829619378413292138127536),(1504,9187573052624927580329),(1505,13826056343),(1506,72846304049984285953097870),(1507,2744641),(1508,73450951463264434129682638),(1509,8670987639219748421766),(1510,76171477315286115515269330),(1512,123705595469969),(1513,131956832125040),(1514,136354878668890),(1515,10551803339584254976022),(1516,29319845686869884500394006),(1517,139104396075209),(1518,1094495670428688586),(1519,9298276039463033086162),(1520,8929215044004330766538),(1521,1085491220020101280),(1522,777500098112323837167787278395),(1523,7084387477404552478753),(1524,138553901154425),(1525,1085491220020125856),(1526,9298244509318174605513),(1527,100949475383920686996774982),(1528,1094498968694874259),(1529,183),(1531,1414224295265525810),(1532,1139531116342124698),(1533,136904768422005),(1534,5050916748228279694518374927663136),(1535,262473513392650549699564290058),(1536,8486367051903113371681),(1537,5111781307900025510752596957823008),(1538,8560329705972183711912),(1539,1139544862318362829),(1541,1085484072322023622),(1542,1139540462862180509),(1543,159),(1544,133605830647955),(1546,16711778457),(1547,1139539913106604205),(1548,1032515439619671655611617468447),(1549,8966104026351018393747),(1550,76473561092630749182853276),(1551,1121520016971915467),(1552,7600743148397011410975),(1553,71335294236807155986841738),(1554,7084346957107501006992),(1555,193),(1556,129758144315435),(1557,1013430327111704779),(1558,70730683838633239379574991),(1559,623996742166846378499186073800),(1560,7674777882052298899627),(1561,8966171583096624423118),(1562,123709085573273),(1563,30908242657111673064529238687224348704),(1564,1058470171273437386),(1565,6862891440529069260833),(1567,856730678146176996341057290266),(1568,7084261378817700397089),(1570,12765561280206010277919),(1571,623994626214553097877681578042),(1573,126458468417626),(1574,16174686353),(1575,1135044009724444696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31123e1c4390f85 0x2f7a5bbc13300f2 0x189c3e14bcf8b1e 0x2fcc4594bdf8866) (w 0x21a45fac9490d1e 0xcac11d82249813 0xd2409c4225865e 0xe1c44f423b919e)) (q (w 0x1aaa609c9070d0a 0x23620fec32b03fa 0x7f41a488e10d02 0x1d9c4eb86d30f7e) (w 0x7f648d8133188a 0x1bae31f8c130dd5 0x282c26089010bf9 0x24063b68b428bfb))) (q (q (w 0x6248dc4b1055d 0x24846178a5d03ea 0x24a44938a070d02 0x83c1dc86ce83eb) (w 0x291451e8b270bba 0x11943df87c5142e 0x1b3e2008a790bee 0x1f1647f868f113d)) (q (w 0x249e4a0868f1155 0x250653c89df0311 0x1bc4297c71d0a5d 0x2c6e58d884293bf) (w 0x22b2593c1c3059d 0x1f52609c9430d1e 0x2fcc4514c2f8d1e 0x310e490868f187b)))) (q (q (q (w 0x312634783791145 0x31460d08b2516c9 0x11aa629c68f1165 0x68c3d5446b8fce) (w 0x17f20d1c57908d6 0x68c416834917e6 0x11ac27a8533181e 0x68a235c5790b0a)) (q (w 0x1ca45008327070e 0xbf40d28ae1140e 0x24a440088d3103a 0x13d4299858508d6) (w 0x161a0d1cb0709ee 0x2fcc4a343278326 0x309c0d184f508d7 0x9bc607859a8347))) (q (q (w 0x14cc47d86eb0482 0x21a4268856d0872 0xa0c1c545878346 0x303c5f98323054a) (w 0x15b421c824110d2 0x23f2152c4d10346 0x166e60782e185c2 0x14cc26d8587054a)) (q (w 0xa960d188690c7e 0x211c60c81a11631 0x16aa2c3c8e1126e 0x233c3fe823b0362) (w 0x13f4060859b11f6 0x14cc26d8869054a 0x13442b684390c7e 0x16540fe423b8346))))) (q (q (q (q (w 0xa96340894283fb 0x12645ea8c0f03f9 0x2c620fec595171a 0x166e41b8b6d1832) (w 0x251a2d5c681125d 0xc8c60145fd870e 0x1bac3408c008dd7 0x14cc2fe85870b56)) (q (w 0x161c2ea81f48b0f 0x10e4433853303fa 0x68c268856d087e 0x166c46741f58476) (w 0x5da0fec8fb11f2 0x200c0cc8019070a 0x9022c3c8d5107a 0x161c59085fb04de))) (q (q (w 0xb84621853303fa 0x14cc26d8c0f03fa 0x13442b684390c7e 0x7d427e823b0346) (w 0xca416a80a883fb 0x1ab410182431852 0x1cc43698a010756 0x26343bb876d0b3e)) (q (w 0x2a61a4857f0e0a 0x1f2416acbf31149 0x200c1a481330332 0x13f448e88d5107a) (w 0x10cc21f80a885c3 0xb8459089cd0a66 0x7d427e81fd181e 0x68c2b6863f0476)))) (q (q (q (w 0x2492054cc2709a2 0x2ba20d1c8f908ca 0x16145f441f58802 0xe4c39389d7187e) (w 0x14cc51682fd034a 0x20343e387b51052 0x13d427b8b0712b2 0xe1c53a41fd8152)) (q (w 0x6845808b648477 0xb8411d884885c3 0x238c484894f0802 0x2fa211dc92b1272) (w 0x14cc4ac823b10d2 0x18f211dc1fd0152 0x165413786530d3a 0x126430f80c105f6))) (q (q (w 0x24244a784010a36 0x15fc3b589d71256 0x14cc27e880d0362 0x43c26184a085f7) (w 0x22cc068875905de 0x5c1c384eb0d96 0x2554573895f0772 0x146c424849905f6)) (q (w 0x100409b8133026a 0x18fc26d894f187e 0x24ac48488f510ee 0x275c50b87770dc6) (w 0x20340d8857f0ed6 0x8ec604853309fa 0x15b4214843f11c6 0x7f4547893909a2)))))) (q (q (q (q (q (w 0x1302054cc270152 0x275c503888515f6 0x283c1d1888483fb 0x283c0d588848477) (w 0x2fcc4fa42fb9422 0xe8e5f98a10870f 0x235440f81931079 0x2fcc50344c39396)) (q (w 0x123e141848e8b0f 0x29ba2cdca2b0031 0x1e342b48b51175a 0x624628876308ba) (w 0x14cc50784c10802 0xa944a945ab8266 0x10fc25e856e854b 0x11ac2fdcbc90b26))) (q (q (w 0xbde17b86c68bfb 0xcaa31ec68f1149 0x13cc4f346eb8daa 0x1ddc398823a8f57) (w 0x9bc2618a110afe 0x14cc1c483850482 0x25d4467423b951e 0x15fc0fe876a8f6b)) (q (w 0x620fec2fb13ea 0x8ee05487ab0476 0x8ec17dc5670745 0x16ac50547c78152) (w 0xe241c2894713ea 0x8ec05487c70032 0x8ec2b58ad30b0e 0x1eac1d1423b8152)))) (q (q (q (w 0xe140fe43a38152 0x16ae4cd88dc83fb 0x14cc1d181fd0031 0x1eac2fe80a90f56) (w 0x2a417d81fd8152 0x7ac0e885e285f7 0x4dc09a87430d86 0x6241d280170e7e)) (q (w 0x275c522895f078a 0x2b9c2be876b142e 0x2cb42d0840108ca 0x2fcc4a384c113ea) (w 0x14cc26d851307c2 0x8ec4c084d10c7e 0x2a40fe856b0ace 0x25dc235401785f6))) (q (q (w 0x5c4c084d10a26 0x2a40fe856b0ace 0x645158a06802f 0xfec1f886811242) (w 0x7f400b89290ad2 0xe841cb40178152 0x5e6138016826b 0xe241bd84c302ed)) (q (w 0x13f427a8019070a 0x12c45f982ae826f 0x16545098653058a 0x19a455a83230e36) (w 0x15bc21f84390152 0x5de00b84f509a2 0x15f43da84651591 0x2cbc28e41fd8afe))))) (q (q (q (q (w 0x1ddc36986d50dd6 0xe2411dc76b13ae 0x5dc17dc1fd0032 0x2ad41a0813709fa) (w 0x5c27a866909a2 0x292209bc5330152 0x309c09b41778252 0x9bc3e1856e826f)) (q (w 0x14cc40e81a70e0a 0x134455a8341123a 0x200427a80a90cd2 0xe8e469801709fa) (w 0x1cc42dd82ef1879 0x234c2bf83c58eee 0x134455a83410a66 0x20740d380a90cd2))) (q (q (w 0x4dc48e84fd1002 0x24821fdc01709ea 0xc5c5b485cb1892 0x43452c836b16a6) (w 0x134455a813707f6 0x2a400b866909ea 0x5c27c80a90ad2 0x195c12b8720826f)) (q (w 0x1adc10e82c5065a 0x26f42e885ef1486 0x95e09483410cd2 0x118c1de85b907d9) (w 0xe4c4db810b0e7a 0x31412b8933072a 0x1c9c373815d0186 0x235409481a51492)))) (q (q (q (w 0x23ec401881f125e 0x13d449688eb10c2 0x3161a084fd0cd2 0x205c0948079046d) (w 0x12c0c5818d0e0a 0x96c149823300d2 0x126435e8b770052 0x2cdc10e82c50cae)) (q (w 0x17a42f78a4304de 0xc8c4de83e90ba2 0x31417d83410cd2 0x309c1a084fd0cd2) (w 0xe8c1e281fc8053 0x13f4400834111a6 0x10fc2198029123a 0x2ad42b784290872))) (q (q (w 0x4dc2fd866909a2 0x5c27a85330152 0xf0c092815c80f3 0x1d1c37e840d0186) (w 0x90c30087930f2a 0x28f42db8b1101fe 0x1dc45b486ed142e 0x80418b87770ed6)) (q (w 0x24945a984651686 0x1e4086873906ce 0x200440e8921034e 0x247c42e88f9123a) (w 0x10cc1a0802911d2 0x2ad42148439087e 0x1a9429985fb0ade 0x2a433484f509a2))))))) (q (q (q (q (q (q (w 0x4dc2ec801709fa 0x2a400b84f90ad2 0x275c57783da802f 0x2b8434287271132) (w 0x52014c2fd0a66 0x30ec01440798702 0x205446488b50ff2 0x1e445c88c51196)) (q (w 0x15c459a801709ee 0x1fcc0d2880e8053 0x1e2054cc41064e 0x5c5be4079966a) (w 0x52061c0290b0a 0x10fc21980c3045a 0x15c401484ed0aea 0x1e42b84015966a))) (q (q (w 0x309c00a8017117a 0x2c7a00ac57109ea 0xe0445e402988ce 0x15945a383b680f3) (w 0x18405540c38ac2 0x113c28d81890072 0x16043b58a1713ae 0x2eaa01cc40108ce)) (q (w 0x226434288c90f86 0xa43eb8283070a 0x22fc29983891062 0x18646284010186) (w 0x1840d083891061 0x30c45c88b5117e 0x1e41c08017002a 0xe2030c019002e)))) (q (q (q (w 0xa0c3eb81b30052 0x311c2b688bf0f86 0x231445b88b50802 0x5c29988531172) (w 0x165451f801502aa 0xe600c838100c2 0x18645e8381110d 0xe661380170072)) (q (w 0x75203cc63d125d 0x1efc0fa86a70b7a 0x1d8c4eb8a3d0f1a 0x10041ac851b06aa) (w 0x2ef43c740ab8bee 0x2f3c0fa40c588ca 0x126458388bf018a 0x22d446388c90156))) (q (q (w 0x14cc45c88c51196 0xe400c83810b42 0x29fa00ac017002a 0x273c3ce8b43071e) (w 0x2ae232878f148a 0x29fc01f885b0f39 0x1e0438689b70446 0x2ac57485e103d6)) (q (w 0x17dc232835506a6 0x231c45f84010d9e 0x231446088cb116a 0x2ae2d088531172) (w 0x16d2062c1ef0fb9 0x2aa07fc3d903ee 0x5c31f85330702 0x6400a84f50072))))) (q (q (q (q (w 0x56613801700c2 0xa201cc0f50a25 0x1a3c44c4029833e 0x230c00c838500c3) (w 0x5600a80171116 0x5c055c385158d 0x10cc116410b8032 0xe040854125887e)) (q (w 0x184461410b8032 0x1d9209bc01700c3 0x13d40854155833a 0x5443481368217) (w 0x49400c41378216 0x54268856d026e 0x27ca00acbf30216 0x4961c488311602))) (q (q (w 0x6209bc68f1185 0x14cc40a81ab024a 0x49645a88bf117a 0x2b1c092856b1755) (w 0x231408588b9002a 0x2b1a085cc27002e 0xb6c09b4125802e 0x5c44c810b024a)) (q (w 0x28c200ac88b002a 0x42e031801784f2 0x1f42092c38110f5 0x211a09bc80f0352) (w 0x20ba0d9c9370342 0x21020eac8a50342 0x2fcc00a411b8236 0x7d62db833a802b)))) (q (q (q (w 0x255a09bc7cf026d 0x22c20fec6850d16 0x8060fe88af0cfe 0x2d245dd861302d9) (w 0x237c1bd889282db 0x251406d882e8447 0x8b62a287f081b7 0x27f211bc287096d)) (q (w 0x6212bc49f0cda 0x189c31c428784f6 0xd3c46142fb8c12 0xde401b43179042) (w 0xd4e031817e864f 0x2eaa1aac40f13c5 0x12e400e84590862 0xb4c1838b8107a6))) (q (q (w 0x103c5d5435983fa 0xd665c081fd06b2 0xd743f580d7002d 0x165c512884b00ee) (w 0x16c0d882ef12a2 0x258c40489ed0822 0x13f45d58935176e 0xf4c0fe84f509de)) (q (w 0xd6416983071702 0x165c1bd8a2486cf 0x237c1e98bab0822 0x2e040fe835906ce) (w 0x224a1acc2d3060e 0x1be44da88450102 0x25443f5899f0eee 0x24d4605880908ee)))))) (q (q (q (q (q (w 0x13d427784fd1756 0x16c4f183d303fa 0xb4c18383591502 0xd5c35543599702) (w 0xb6416b8a4e86cf 0x18c13c89c486d7 0x7f427e8b80871f 0xef61c488928747)) (q (w 0xf0e5c084f503f9 0x2d2431d843b1755 0x2e040fe85c30506 0xf1616983070032) (w 0x2fc0ab81711049 0x1b8c5bd810f0682 0x10f408f87770e62 0x2eac5478b0f0b06))) (q (q (w 0xbbc06b8b8103fa 0x2fe1d188090332 0x55e39789cf1305 0x27c529417188ca) (w 0x43c0328067057a 0x1ddc37c86e3136a 0x2dec06b8b0f0b06 0x24fc139827702e2)) (q (w 0x664177886f11e2 0x24d423283a31012 0x5c61ac89050786 0xbbc0b88157072d) (w 0x11941d188090332 0xd6448283c3126a 0xb4c1ae83c512a2 0x170c05f863a82e3)))) (q (q (q (w 0x42c518895104de 0x5c43f58ba900c6 0xbbc0cc83c3126a 0xd64482830703fa) (w 0x2024169835d01ae 0x2fe1de82230746 0xeaa0b8c48513e1 0x224a0fec9a112d6)) (q (w 0x2fe05f88af070a 0x29420b0c5b702c1 0x2baa111c4c7013e 0x212128c71b04a2) (w 0x27c0bd40858412 0x26a04fc0d3021e 0x2340b94209951e 0xd662b3846c811b))) (q (q (w 0xd76029813d02d5 0xd21d1c6f902fd 0xbbc1c943bd87fa 0xf1650c84508787) (w 0xf6e1fb83f11581 0x14821f4c1970ff5 0x94c04d43ed87fe 0x1c6c3a543fb849e)) (q (w 0xd2e1a58a5f076e 0x621fec2630031 0xb1452d440d80f6 0x83402086570e2e) (w 0x170c2d685b30b2e 0xe84179420d9776 0x10c027844485e7 0x6e4243858c8087))))) (q (q (q (q (w 0x10a624586328373 0x3032228c5cf0c75 0x1d844d044638c26 0x10c45c1446d8266) (w 0x92c35d44778bd2 0x12de3098a6517be 0x206225cc1990f91 0x137c0bd44c78326)) (q (w 0x144e09183d089bf 0x71228ec4830c71 0xddc19341c58536 0x22ea0e2c1c511a2) (w 0x149c280429b8aca 0x14e42bf42a38546 0xdde2008028864f 0x22aa045c08b0d89))) (q (q (w 0x25fa280c9130d22 0x222c01b45618596 0xc4618889a8806f 0x115c22c840f112d) (w 0x141c4f3456b9332 0x11942c1456d807a 0x7a433b86188adf 0xa8e0df82a28ae3)) (q (w 0x14aa130c26108b1 0x20ba19ec64f067a 0x2e4c087457582fe 0x128405380a302f6) (w 0x8fc15e8a528147 0x27c08782050026 0x27e0bf8111072e 0xe4c138827505ed)))) (q (q (q (w 0xfc44c240a7872a 0x14aa102c45708b2 0x1ee211fc5291696 0xc244b742bd8326) (w 0x27c1c942f78602 0x3ec080877a813f 0x232417888b48203 0x23840c9882685e3)) (q (w 0x249409988c68613 0x16e658b88d48b0b 0x11c12685e70469 0x181c1a5423584da) (w 0x1aec12585ea8697 0x116401382348b7b 0x1dc5b8851d08ae 0x9e24183850506))) (q (q (w 0x8d620f822f0be5 0x147637c80d102f5 0x25922e7c1bf1559 0x35c51845e18836) (w 0x6fc2c645e385de 0x117452345eb8ace 0x236047808c8bf7 0x23e13c89710ec9)) (q (w 0xe3a120ca8f0481 0x66c402438f833a 0x16e22fec83f125e 0x2c84401883d0332) (w 0x180634480be8b73 0x2242304cbb91541 0x20ac41e4619870a 0x1e6c4d689328c4f)))))))) (q (q (q (q (q (q (q (w 0xdde29c83768c7b 0x25a409184df1655 0x7c458d44df93ae 0x1ca450086ad09be) (w 0x7c62a286010e4e 0x20f42fa84ff0851 0x7c45fe86ad0b86 0x211c419883f06ae)) (q (w 0x1c9c39484df1402 0x7c62a286830d1a 0x10a626d8bf313f1 0x1ea437f8bf3109d) (w 0x91c264859f0cce 0x5741b384a90d5a 0x137c37387bf02be 0x1a2434884290246))) (q (q (w 0xe5410185450d06 0x22d21b3cae106ae 0x8741ff8b0b045a 0x8b650a84610b26) (w 0x1fec06c802b0221 0x23745dd82e9061a 0x1bfc11688db0bee 0x197433382bf0f52)) (q (w 0x10bc26482c10bea 0x57435686ab048e 0x2154470854502be 0xae09188d7119a) (w 0xac1a7837f1169 0x137c36e86e70f7e 0xd9c44d883311b2 0x1a24300869103e2)))) (q (q (q (w 0x1aba015c6830d1a 0x140c18d415f8a72 0x7a4244866b1776 0x120412841f183ca) (w 0x1a445f98898845b 0x19b45dd42479116 0xde448b42bf8606 0xeec20542c189b6)) (q (w 0x1cf435485db09c6 0x148429e85410cce 0x1eb4000849d188a 0x8e436681d30e92) (w 0xeac51785a30406 0x286c500875d0e4e 0x2b3c37886f312d2 0x1a0c344869101b2))) (q (q (w 0x2012000c3490266 0xcb4000831b8a12 0x23b443284db12ce 0x57c49781331276) (w 0x1a3416088d90692 0xa8438887188003 0x37c10182b505fe 0x25cc56783ab145e)) (q (w 0x1c844c386d10e4e 0x1a0c34486910002 0x1a3416088d90266 0x1b44567831a8003) (w 0x4cc000832b0e42 0x136c4b3815f125e 0x1a3416088d90692 0x143a000c68d107e))))) (q (q (q (q (w 0x2bac2698a390916 0xf9431142c19776 0x44a4431b87c6 0x1162000c68d1216) (w 0x13aa1b3c45b0862 0xeee1e984b101f6 0x190a1f1cc21106d 0x7dc52e440b8ab2)) (q (w 0xf54207845a8853 0x174431d442f80fe 0x20cc0c887d88903 0x194a09bc137102e) (w 0xed419b44898cd2 0x12762ac8a86866f 0xa6a0dac1b506b9 0x28a420b429b8382))) (q (q (w 0x105e0cc85e286bb 0x2442006c00f0019 0x7445ff44c9833e 0x42e0ce810a89bf) (w 0x8320b6c1e902d9 0x7c430d420d94ce 0x15ba0f8cb4915d6 0x10fc5994503939e)) (q (w 0x1ef422b450f8d72 0x5435a453d92ca 0x146c08f8b948a83 0x17dc4e3451b8a42) (w 0x2dac09986ee8b3f 0x178e3f18447123a 0x634680011185 0x572300cbe7117d)))) (q (q (q (w 0x126c07741098212 0xd244ef89a28c37 0x18e412486328c47 0x926562860708ee) (w 0x190e40080d71145 0x20c442483ad1065 0x4cc52a43ad9076 0x199e61787e48c9f)) (q (w 0x196a33bcb8b0465 0x22fa346c4b1055a 0x20f447d89310bc6 0x1a9e5b088a28bc7) (w 0x238235bcc531291 0xbc444c41b38366 0x1af6124897a85e3 0xd32367c4d30cf9))) (q (q (w 0xeaa36ec04104aa 0x10042ee46e785ae 0x1bae50389f50982 0x8aa37ec3490971) (w 0x14ec17046ff81ae 0x210c13c87d08e0b 0xeb61d6870d9066 0x2352388c5391211)) (q (w 0x19c44ac47398dfa 0xa0400c473d8cda 0x20541ab88ca8e7f 0x19c43e04743945a) (w 0x1c4638888f88e8f 0x17a62f486030be5 0x81e2688a8f040d 0x194a2f9c25d1861)))))) (q (q (q (q (q (w 0x119446745238a46 0x1194463460391ba 0x1d2e137898e8e93 0x8a2240c27d0901) (w 0x1d762f482298cda 0x1e0605d80b91385 0x19c424d8b290cad 0x2cdc53b83b68f27)) (q (w 0x1b1a077c79301de 0x80c35684a90486 0x251a121c3950726 0x2a642698bb11736) (w 0x165420a89811756 0x47c19582991392 0x2f742958be5009a 0x2eac4a34793895a))) (q (q (w 0x2a542108b9b0f2b 0xcac08f8a7d14e2 0x194c32b85950532 0x1e4c29986ab0cba) (w 0x1086500871d095a 0xca401f823909bd 0x2e5c549403f8656 0x26121e3c3c714be)) (q (w 0x1e4e0f9803d0a0e 0x2a5a3cdcbb91531 0x2a23cec567155a 0x170c10347938f26) (w 0x48c36a88148f53 0x29ba091cb67117a 0x2dec40546138c26 0x67404746d591c2)))) (q (q (q (w 0x226c0ce87d4811f 0x1ed645088a28f5b 0x521f1c3e3119d 0x1c53d47bd94fa) (w 0x16f630685bc8f83 0x18365a4843b15d5 0x11421a5c3b50695 0x297a228c3b714be)) (q (w 0x164c60847c387ce 0xd1c4dd82bc8f8f 0x14621680508f93 0x156421989e30029) (w 0x52216c6110d76 0xb940fd47cf8736 0x1ae43e784ad1516 0x28dc12f8b370ce2))) (q (q (w 0x2d4451c86130b66 0xedc56983cd0b8a 0x922172c60f085a 0x26cc300442d8b9a) (w 0xf6c1db45b3872e 0xfac11143db87ce 0xf9e13480188447 0x12321f5c5271539)) (q (w 0x141c2a645c5895a 0x180603b80188b9b 0x2e7c4bd46138fb2 0x2a843ff47cf8c0a) (w 0x210a3eec669182a 0x1f8e46e87e9033a 0xfa23d6c7ad105d 0x1f321f4c7d90546))))) (q (q (q (q (w 0xfa40cc819d0546 0x1d063a08a2087d3 0x124c4cb84390a51 0x2642249c3f7095a) (w 0x1ec425387870aae 0x4cc29047878766 0x143e334850e8f63 0xdd23f2c4331689)) (q (w 0x104435043fb87f6 0x1f9621c87e48d43 0x1f9e1d5896b12e5 0x17c23f5c01d14ad) (w 0x15cc46e40018002 0x622b9c8d50fb2 0x11c2f74235846a 0x9e45724047883e))) (q (q (w 0x1fc652683aa883f 0xbfa3ffcc350b19 0x1b2438c867f01aa 0xad40f086fb03a6) (w 0x2d243ef4805814a 0x22c435480e50bea 0x29c36d82bb0b46 0xd2435f86c30d8e)) (q (w 0x9bc44e884f114e 0x251a053c27104ea 0xf2c4df81ff0562 0x1efc05380df0be2) (w 0x261c136889f0e4e 0xcac02d806300be 0x874110880515ae 0x6435285d90646)))) (q (q (q (w 0x227442788a70692 0x9c413a826f01a2 0x26fc27e894684e3 0x37c06985f10fee) (w 0x16c02e805f014e 0x1efc3b2817d113e 0x1c844c386d10e4e 0xd241918271065a)) (q (w 0x1a2407240a781a2 0xbe438986db0542 0xad440286c90d86 0x5f4195805f014a) (w 0x88410f8969130e 0x29c1ca84cf0e4e 0x227442788a70692 0x9ec13e8678814f))) (q (q (w 0xadc35485f50c6a 0x1f7c15085c30566 0x115a072c689134e 0x297c24c8c4b07da) (w 0xc1c380865b1392 0x3942f889bf0b2a 0x1a5c38a40e58532 0x191426282790c4a)) (q (w 0x22b42fb8a790d52 0x294364871301ca 0x227c02d805d00be 0x28f43b2817d0656) (w 0x25a44c389d71402 0xc8c39387290e5a 0x213c1a480190bb2 0x22b202ec0d1113a))))))) (q (q (q (q (q (q (w 0x28bc1c98279014e 0x2c1202ec34900ba 0x27ec10085c302da 0x136c39b405f8c7e) (w 0x29634a85a10582 0x148432e85db0d51 0x245c5068c4b0caa 0xbfc08380a50b2a)) (q (w 0x17c05f87190d2a 0x2962ec86a505d2 0x21440fb848d04d9 0x148445184ad06ba) (w 0x1aa435585db0a66 0x22c44d589470d32 0xa8404e80ad014a 0x22b4387805f017e))) (q (q (w 0x9e417486c70df6 0xa6415a826f04ea 0x28bc1c9821d043e 0x2804393832d0656) (w 0x1bc44b4871d1436 0x229c427805d02f6 0x6435285d90646 0xdac0bd405d8692)) (q (w 0x1761a4805d03da 0x17e08c8a1f0cad 0x2963428c0f108d 0x288a053c60d1755) (w 0x19ea056cb39166e 0xb0c32b80e589ca 0x9ec056866d1776 0x170c053801904fa)))) (q (q (q (w 0x2fc1698691006e 0x15fc50840a78d16 0x2a542958a990a66 0x47c09989cf140e) (w 0xdc517805d0e5e 0x41e0ce82d30d22 0x46424d84d105c9 0x29d439e8657054e)) (q (w 0x1fb44dc88e1020e 0xa0c13e827b0502 0x2fc1698691006e 0x29c42383230d16) (w 0x41e1378c0f0d0a 0x39455c862d0a81 0x4cc02e8a7504c6 0x12b4325819d140e))) (q (q (w 0xa0408387ed11c2 0x1a4401b80190506 0x2534607884705a6 0x29c34580bf0b26) (w 0x198c1db40e58d0a 0x19c43d18c070c5a 0x97c30d89b90cde 0x2842083c88304fa)) (q (w 0xdc0c6819f17d6 0x9820b6c2d30d22 0xf4c2888a9f0c62 0x7b41a48a74833f) (w 0x241c00a8765020e 0x6745038133033e 0x1fb44dc88e113d6 0xa0c13e827b0502))))) (q (q (q (q (w 0x1a4401b80e50032 0x211c34580bf05a6 0x3966078685014e 0xcba083c34903d9) (w 0xb5c3f8419f843a 0xd24083897305b2 0x4cc1bd88e104c3 0x303c3428847140e)) (q (w 0x9c605382d314ea 0x6345f5837b0365 0x1a141698691006e 0xd040f6876484eb) (w 0x18442d286bb0fda 0x12f41bd83b711c2 0x1a2c05f827504e2 0x1a4401b8b5101ca))) (q (q (w 0x211c1698a070266 0x646078685014e 0x7b634280a7120e 0x2a943d380230795) (w 0x8ac5084271953e 0x26fc22e847f01a2 0x29c607884708b2 0x1a4401b83d30d0a)) (q (w 0xb4c503826b05a6 0x9ee60780a704ea 0x9ac150c367076d 0x9c413d8a75097a) (w 0xf4c2888a9f0b8e 0x29c34580bf03da 0xb4c348803716a2 0x2834608852a83db)))) (q (q (q (w 0x1a4401b81ed095a 0xc8c34580bf05a6 0x258c36c863683db 0x13ac6198adf0b4e) (w 0x14ac2c980b312ba 0x18e2138c4ad0a52 0x30cc56f89630db2 0x6bc587427b8a52)) (q (w 0x2f1422e84831422 0x34407a827b0fd6 0x4424683d909d6 0x14ac1ae811f04e2) (w 0xb4c3488037095a 0x2fc2c98685108e 0x19445ec42718d16 0x260450881af0f66))) (q (q (w 0x297c23f84830c56 0x1a4401b845d08ea 0x2efc342884705a6 0x4cc34580bf0b26) (w 0x3940f68271140e 0x303c34280a7108e 0x9ee1698691006e 0xac622a8b570c6d)) (q (w 0x120c5878981035d 0x2844158845d08ea 0x2bf4068827b0b82 0x164c348803707a6) (w 0x281c099868b017e 0xb4c07281ed04e2 0x303c34280a7108e 0x5b60b686ee835f)))))) (q (q (q (q (q (w 0x66c13dc0d7161d 0xdc34284f11016 0x124450882d30d22 0x11740b687ed053e) (w 0x241c20088470266 0x2fc2c9894d035e 0x9c450386850d16 0x29c60780e503da)) (q (w 0x39431d416d85a6 0x9d613a80188563 0x7b41388a0712e6 0x29c42382d301ca) (w 0x1baa159cc0f0d0a 0xacc378878b0892 0xac42d384eb01a2 0x1a4401b81af02da))) (q (q (w 0x1a2c05f85930b1e 0x303c07281ed04e2 0x9d20b6c2d3014e 0x11220d7c0a7181e) (w 0x1e343f686eb053e 0x193c236876300c6 0x163c42384470802 0x281c3428593129a)) (q (w 0x303c07281ed04e2 0x5b42528499014e 0x2fc1698691006e 0x11b213ac1af0d16) (w 0x302c22c83ff00b6 0x9d448383d314be 0x5b424c84a5035e 0xdc0f68271140e)))) (q (q (q (w 0x1a2c05f82d30d22 0x1a140538c0f108e 0x25dc4c240a781ca 0x541e98455185a) (w 0x9020d7ca8f02db 0x2cf2053c0a701ca 0x1a4401b81a709fa 0x155a072c2d3128e)) (q (w 0x13d449741ed89f2 0xdc34780e504e3 0x9d616989470d22 0xc5c158c4210ed9) (w 0x24bc4a4857f0567 0x208413a84f501e6 0x251c347832303da 0x1a4401b8533014e))) (q (q (w 0x9d634580bf05a6 0x2dbc153840d03b5 0x8142ca8659050e 0x2eac3f28241151e) (w 0x54103869d0ba2 0x1a3c34580bf04ea 0x251c348803709f2 0x17ca0edc2d3014e)) (q (w 0x10fc0ed89c117be 0x13e45d589850482 0x29c4a38323151e 0x1a4401b8275002a) (w 0x76e34580bf05a6 0x115a15bc7e51755 0xf1c06382bb881a 0x129452f82b70ed2))))) (q (q (q (q (w 0x9d400a81db0962 0x1a2c05f8691006e 0xb4c05389470d1e 0x11d420982ba818f) (w 0x251c34880371756 0x8ca0edc2d3014e 0x181c17d863904ba 0x9d623a89c10822)) (q (w 0x194c34e83fd0c75 0x2d1422b87690962 0x2eac13a859508ea 0xdc19181db0d1e) (w 0x251c34580bf0d22 0x17f215bc2d3014e 0x12c443e876900fa 0x194c27e8ab90932))) (q (q (w 0x14e41438b6f0cda 0x10d462585d10c72 0xadc1ff840f073e 0xec41da84031292) (w 0x31c23a84f5125e 0x1a3c5d582750b2a 0xdc191894703b6 0x1a2c05f82d30d22)) (q (w 0x120400c407d814e 0x196c05a87c083b7 0xdf45c74287935e 0xaee49782b78bfa) (w 0x2362160c2d30d1e 0x252449782e30e7e 0x1a2c05f84ef0806 0x1a4401b84f9018e)))) (q (q (q (w 0x29c34782d3128e 0x2e2462542d984de 0x1654303863905b2 0x1a2c05f82c1050e) (w 0x2eac27e807d0646 0x31c348803709ea 0xb0605382d3128e 0x17bc1c480430465)) (q (w 0x4cc493883f0c0e 0x21f458183ff0802 0x2eac03e88ff0646 0x12b462585390932) (w 0x13bc20189490582 0x24bc27c868b017e 0x31c348803709ea 0x1a3c05382d3128e))) (q (q (w 0x13d449784fd056e 0xb4c4a38691006e 0x2e3a021c68f014e 0x24bc27e84ef046e) (w 0x251c348803709ea 0x10c34780a705a6 0x1a4427e8036846f 0xade05382d3128e)) (q (w 0x24bc1a482ef16fd 0x2524348803709ea 0x251c06380430dba 0x8dc347868b017e) (w 0xb4c05382b7167a 0xb641be88d885b3 0xdc27a892f0a72 0x10c36e89490d22))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c05f8947018e 0xb6616980a70d1e 0x1a4401b84ad0581 0xb06169868b017e) (w 0xb4c16082d91895 0xffc17d42d9814e 0x35c1468ad5124e 0x312c29c82d9107e)) (q (w 0x8dc15b8b3d0582 0x24bc02186dd1292 0x2fc348803709ea 0x31c16989470d16) (w 0x1a3c053807d11fe 0x23fc09985988087 0xa7c33384f5125e 0xdc4a3807d09de))) (q (q (w 0xb4c34780430d22 0x303c41f40c7814e 0x31e053868f018e 0x312a11bc3490785) (w 0x13bc14f80c70926 0x251c03e804309ea 0xb4c3488037014e 0x15f2021c68b017e)) (q (w 0x2f74299855b0566 0x2eac07984151292 0x304c34788ff08ca 0x12b414385950086) (w 0x1a2c05f8323128e 0x24bc1698691006e 0xac41fa407d8d1e 0x155c410831701ca)))) (q (q (q (w 0x3cc207894917ba 0xc8c03e84f91756 0xb4c3488037128e 0x1a3c497868b017e) (w 0x251c348803709ea 0xdf441f407d85a6 0x8dc46c86ff014f 0x1ddc39884fd167a)) (q (w 0x1f462585390afa 0x23fc0218c1308ca 0xdc4a384f5125e 0x31e34782d30d22) (w 0x13f434784f50575 0xb4c3488037128e 0x19542b0891a81cb 0xcec2ca85b70912))) (q (q (w 0x10433485f50c16 0x39406386b7069a 0x5427a8bab125e 0x2fc348803711fe) (w 0x10c60983230d16 0x1f434782d3128e 0x19542588118818f 0x8ca143c6690912)) (q (w 0x11c102823b0102 0x14cc21c85690afe 0x182c52185ef069a 0xd0414385950822) (w 0x31c03e8c4b0646 0x13e434580bf0cd2 0x251c34880371756 0x15a455a408185a6))))) (q (q (q (q (w 0x13e427780810082 0x19a403e8691006e 0xb4c4a3868b017e 0xdc13880e50af2) (w 0xb4c34789470d22 0x31e06b89728103 0x1be411b88d9014e 0x15fc59e87770e62)) (q (w 0x24bc29c84fd01ca 0x251c348803709ea 0x2524169807d1896 0x10203ec68f0102) (w 0xf4c1504081850e 0x169c05a84ea814f 0x1a74072c6530cae 0xec2a78aa0846f))) (q (q (w 0x9c610b85f88477 0x173a143c4731579 0xe1443f42a18ace 0x65c1a942b186f2) (w 0xade50e8b308567 0x202c5f986850fed 0x1cc40b142bb89ea 0x147c2fa87670c72)) (q (w 0xd242a28ba10252 0x135c26686568583 0xa0454881ca85b3 0xb961418b7085c7) (w 0x280a17dcb09017d 0x2fa17fc5350a6e 0x272405f43078a1e 0xc8e29780be862f)))) (q (q (q (w 0xcbe3ea8063113d 0xdae3f68063120d 0xaea1e1c7ab17d5 0x196c05f42bb81ae) (w 0xd661b68358878f 0x2fa1e5cbc9017d 0x541a643ed9386 0xaee15d869e8843)) (q (w 0x2a2224c7c1017d 0xc2222ac4c30a12 0x13dc50281c50d06 0xc2626180a908aa) (w 0xada22ac4c7119d 0x1252159c2b300c6 0x1f3202cc05900aa 0x1fca15bc7d10332))) (q (q (w 0xade15b81ad033a 0x2fa114c5930451 0xa9c05f4483895a 0x123633680be854f) (w 0x2fa249c653017d 0x164c05f44ad8cae 0x131631f8596897b 0x2fa263c64d017d)) (q (w 0x129405f44cf8cd2 0x129e25380be894b 0x12ea255c4ab017d 0x12cc05f44bb8c7e) (w 0x12c625880be8967 0x2fa287c66b017d 0xaac05f42ad855a 0x147e53e80be8557)))))) (q (q (q (q (q (w 0x2fa297cabf017d 0xd3405f4537971a 0x15065c880be869b 0x2fa19bc337017d) (w 0x28fc05f4569979a 0x125e24b80be8afb 0x2fa26ec4dd017d 0x3cc05f446188c2)) (q (w 0x164e5f280be81e7 0x2fa2cbc63f17c1 0x127c05f4405880a 0x20e31f8082893f) (w 0x2fa16fc2df017d 0x72405f45cf8e02 0x174650680be8393 0x2fa2edc9eb017d))) (q (q (w 0x1d4c05f401f803e 0x17e644680be8be7 0x2fa2feca13017d 0x2d3405f461b8f5e) (w 0x18ae59980be8c4b 0x2fa316cb69017d 0x26bc05f4245848a 0xd461a880be8c63)) (q (w 0x2fa31acb73017d 0x10405f463794e2 0x185630a80be8083 0x2fa204c409017d) (w 0xebc05f42db85b6 0x18ee53580be875f 0x1de2325cbc1017d 0x2b6c05f464d8c7e)))) (q (q (q (w 0x194e59f80be8ca3 0x2fa32acbf1017d 0x18fc24e42b98572 0x195e60d80be893b) (w 0x80232ccc11017d 0x5405f42018c7e 0x196e61980be802b 0x2fa331cbdd017d)) (q (w 0x296c05f417782ee 0x95e12b80be8ccf 0x2fa244c489017d 0x2c4c05f44038806) (w 0xc4618880be8cd3 0x2fa19ec33d017d 0x7c405f42bf857e 0x102e31f840a83e3))) (q (q (w 0x2fa1ddc3bb017d 0x1b7405f445f88be 0x19ae3c080be8c7f 0x2fa336c7bd017d) (w 0x1a3405f466f8e8e 0x148e29180be8ce3 0x2fa077c0ef017d 0x1d7405f46238c46)) (q (w 0x6be0d780be8cf7 0x2fa040c081017d 0x5b405f468d8fba 0x1a5e3e380be82db) (w 0x2fa072c0e5017d 0x17c05f46998e82 0x1a7e3c380be80bf 0x2fa11bc237017d))))) (q (q (q (q (w 0xb6405f45c58b8a 0x108621080be85b3 0xf205fc229017d 0x16ac463403d8b9a) (w 0x6f60de8a348453 0x92e1b7824b0cf1 0x193a2d5c7230d51 0x280435645cd8932)) (q (w 0x2bc0a9816e8d4b 0x54e30b8210815f 0x227a108c4651619 0x1aae45588ad17de) (w 0x226a0cfc19f0bdd 0x67c45546ad86fa 0x4a435981890c92 0x10fc29985591146))) (q (q (w 0x2fdc2f741298866 0x167c4c688ab0c8a 0x119409488b3069e 0x1b4c4eb88ad113e) (w 0x1ddc3b5871b13c6 0x22940d3857f13f6 0x13d43fb843f0866 0x226410084fd1756)) (q (w 0x4a64098a8f0a66 0xd5c2a58bfd13f5 0x69e30688ac833f 0xed41d884f50105) (w 0x4a644581288107 0xe244518705105d 0xdcc60b83ff082a 0x226409487a30d76)))) (q (q (q (w 0x2294305838d1116 0x23da041c8130106 0x4a630886bb0e2e 0x227c04885990fa9) (w 0x1a742d7851104d6 0x1ad433c824f04a6 0x20bc55887a30d76 0x7d42d642538712)) (q (w 0x1b644f184e5113e 0x94c2fa843b086a 0xd40908129115a 0x3fc558882f039a) (w 0x14ec45189fb0712 0xec41c688990a66 0x6ac2bc8083098a 0x222c10084fd1026))) (q (q (w 0x4840848aa8806b 0x1be437683930e12 0xd42bf87770e62 0x6ac10084fd0fee) (w 0x222c44c8813068e 0x229427a8200806b 0x22cc00c80350107 0x4265d58200806b)) (q (w 0x9cc53c812709bd 0x1b4c50083290656 0x1db43308645115a 0x2634101819f0eee) (w 0xd841c8820107ea 0xd1c45381ab0a96 0xd444588991026 0x226a01ac0830212))))))) (q (q (q (q (q (q (w 0xd601a80838ba6 0x165a084c3b1170d 0x222c44c41279566 0x67e2b687d48253) (w 0xd40fac689006d 0x80427a81f4806b 0x126410a84ea84a7 0x311402d832f01a2)) (q (w 0x228c4f189a112e6 0x2eac2ad84330882 0x17c437c89d709fa 0x15fc34487770ed6) (w 0x20bc12988a5006a 0x2a3c299888b1132 0xd5e0d08082842b 0x22941ab821513f5))) (q (q (w 0x856100882f04a6 0x69e1378273034d 0x20a1b0c1d50105 0x63c3fa438d8362) (w 0x159c0c7c813034a 0x6963fb838d114a 0x6a40cfc19f1149 0x6440cf41a98356)) (q (w 0x6a444d87d3032a 0x14c0764191834a 0x22a20cac18b0126 0x1cec1b0419f8d02) (w 0x6460c888130ace 0x69639d856d06c1 0x63e0d2818f0fed 0x132c19b8651033d)))) (q (q (q (w 0x142c3ce82531162 0x22945dc86090372 0x6341be889b0362 0x63c0d287f70322) (w 0x22941ac889a8323 0x644417819b0332 0x6340d287f7031e 0x63c39287ac831f)) (q (w 0x64c3d0418f8e76 0x64640987251136 0x3b40ea827f1135 0x226a0cfc18d023a) (w 0x594142819503aa 0x14c576819f0196 0x634049809900ae 0x1a0c45840998322))) (q (q (w 0x10f44c08c15006e 0x6561b2828482cb 0x226c0ea81b501d9 0x474547808d032a) (w 0xdd20cac191031a 0x5ba0cfc24f0706 0x6960c8818d151e 0xedc455843b1845)) (q (w 0xe2429c83f70f3e 0x4f409f88a30846 0xe0c44c8349034a 0x22b444d81d5033e) (w 0x32c4cc829f050a 0x2f444528195019a 0x11740b2809104de 0x63c459818d0132))))) (q (q (q (q (w 0x1b442840998322 0x3241b0806d80d2 0x3360c88bd10132 0x114059801d10a1) (w 0x59406686c5023a 0x33604c8191031a 0xd8409ec29b15d9 0x64407688510166)) (q (w 0x2640c6811d003a 0x5ac10a866c82cb 0x1ac0248045020a 0x594005806900a6) (w 0x6440c6811d003a 0x2f440ea40458132 0x26c142889b0093 0x1b406580cd00a6))) (q (q (w 0x2640c880450192 0x1bc43d4069831a 0x114064806910a2 0x5ca022c1910132) (w 0xc5414283690412 0x45c0c8818d061e 0x24c14f829480d3 0x1d4224406b8122)) (q (w 0x22c0de816b02da 0xe24035806d0276 0x1a444d831d03aa 0x260445880570cfe) (w 0x63427b84f109fa 0x11408b81150322 0x22c16583fa80df 0xe0c09d818b02d2)))) (q (q (q (w 0x6340248117022a 0x226c0228191031e 0x84c16586788093 0x159418e809b02e6) (w 0x6440c68609090e 0x93c0464075876a 0x244049806b151e 0x1d40ea838900da)) (q (w 0x6440c683b50092 0x12644d8045022e 0x1bc0248c151355 0x2bb439d81d48093) (w 0x64444d804900ae 0xc1402a80688093 0x11602281910092 0x174c44d807303a9))) (q (q (w 0x642024c19117a2 0x10e404b405597a2 0x143c33c83b7049e 0x464256805f05a2) (w 0x14c2ab8b150d12 0x3b40738037036a 0xcd40c5811301e2 0xda41af889b03aa)) (q (w 0xb40188191031a 0x1540248045005e 0x44c32080ec805f 0x6440c683350316) (w 0xbc0248045005a 0xb41ab882e805b 0x1eb2016c055114a 0xb62e9802d0e76)))))) (q (q (q (q (q (w 0x26aa017c2990959 0x644018c79b0c12 0x20bc0d686ac808b 0xb43fb87d5032e) (w 0xe344524045808a 0xb601687f7008a 0xb444d82f30755 0x2c1c0e1857a808b)) (q (w 0x14e25887548093 0x9bc13c8bbf1159 0x14c27580d11462 0x278c4178c2b0826) (w 0x11cc55e805b07d6 0x2a6427984ed176e 0xc94024889b05e6 0xb44d589470402))) (q (q (w 0x1a9a024c0310faa 0x10d430380890cc6 0x1d3c24286390222 0x1bd4456826f0dbe) (w 0xd4c0858a310de6 0xbcc39d882f065e 0xc43ea802d1136 0x94c024889f0fee)) (q (w 0x3444d58b071532 0x228c15987d280a7 0x258c16f86631156 0x70c2c68beb08ba) (w 0x1f5427580d100a6 0x12444f87f70062 0x13cc583894704a6 0x33a029c9ab09da)))) (q (q (q (w 0x226428d816b06b6 0x101c2368a1b023e 0x22ac5b084010e9a 0x12142c5843d05be) (w 0x94c44f802d08ba 0x13cc5838a99128e 0x4d202ac9ab09da 0x11a413c8b61178e)) (q (w 0x227c01688ad05be 0x1004236812880bf 0x1a644f802d1156 0x28dc31c825b1849) (w 0x12f417d8607158a 0x70c44d805f00d2 0x1f5419780550b1a 0x2a644a380490062))) (q (q (w 0x12c424c84f3160e 0x94c02984831146 0xe4a029c7a11356 0x5bc44d82f30682) (w 0xfac19a843d06fa 0x4a202ac02d036e 0x1be402a882f1342 0xb422987510e62)) (q (w 0xee42798b071532 0x26ac029894707b2 0x156024889f0802 0x20bc0db83350315) (w 0x214202fc05b00c6 0x15445181c906ba 0x139458382531156 0x14c1ec84e900be))))) (q (q (q (q (w 0x12444f89ab128e 0x107a02ac0310faa 0x226c1798af10b6e 0xdb412d8811115a) (w 0x1aec12582450492 0x15a4562866f0c16 0x139402a84bd0ee6 0x2c1c27984ed00a6)) (q (w 0xb44d589471532 0x12444f80310faa 0x80400a404984a6 0x20442f440539356) (w 0x1a743bf86a10822 0x7c2878479076e 0x15628280bf097a 0x47c09989e91145))) (q (q (w 0x1041a0839480bf 0x1744b488b30e4e 0x226c13c805f02f6 0x2a8411880db164e) (w 0x20bc016850909ea 0xc43ea82530e76 0x149c02a88ab115a 0x15612988990a0a)) (q (w 0x2c9a034c4f5122d 0x154034406b8462 0xd0406d838e80ab 0x159c02085eb09ea) (w 0x113c2a981ba80db 0x47c0998a171146 0xd24517808f0e4e 0x11a439d882f005a)))) (q (q (q (w 0x10ec550406f84f2 0x22cc2b3834d00da 0x94c39d882f00de 0xcbc04180310faa) (w 0x227c39d882f0062 0x15644c88ad00aa 0xd24306872702c5 0xd4c459891712d2)) (q (w 0x13fc06d85270806 0xb428485051542 0x227c41780310faa 0x226444d873b04a6) (w 0xc4426c406d80aa 0x427f85c3163a 0x1b40e1810d0476 0x1cec02a8253005a))) (q (q (w 0x1b62a980148003 0xd2a000c4f50001 0x22cc02e88ab09ea 0x13fc2c4840300be) (w 0x226c16785051542 0x154000806b08fe 0x20bc01680310faa 0x644c82530e76)) (q (w 0x122018cb850ffd 0x44d5800109ee 0x17ac21d86ba8003 0x494000404986c6) (w 0x17e034894680ab 0x1ae5508a991355 0x126c35c8331055d 0x1ce0218ac680df)))))))) (q (q (q (q (q (q (w 0x218a03acc0f0731 0x2a8c512408381ea 0xfc45254089800a 0x196405a86368117) (w 0x1e52048c5d1062e 0x2a5204bc483152a 0x14dc2a786d90672 0xc5c24184f51532)) (q (w 0xcf431240998b9e 0x2eaa04dc091062e 0x32e24180b5952a 0x24c04a82850399) (w 0x13ac54d801b065e 0x5ec0be80d100b6 0x52c4b4882f005a 0x110427e857f0ed6))) (q (q (w 0x53c2bb85f90872 0x14dc065811f028a 0x2442ed8483005a 0x6e2be85330af2) (w 0x15643bb851d1519 0x264452801b0afe 0x120c016814b105e 0x25a00dc5330122)) (q (w 0x18d454580250b62 0x25a049c4830c6e 0x24c42883810112 0xc5c1568483152a) (w 0x6a044c57d0122 0x6e04d8089023e 0x2b7c523845d161d 0x226295811f097a)))) (q (q (q (w 0x117423285d51159 0x17944528bab161a 0x227c2ca8653082a 0x2a6c1dc83cf07b2) (w 0x6c241802d09d6 0x1e52049c66307fe 0x2a2c33182fb082a 0x25e2418093004a)) (q (w 0x227c38d856f1159 0x22452386d90212 0x2c3c22e80970b2a 0x1544b488a50ed6) (w 0x3f4417823f02f6 0x49404980d101ea 0x6c01680070b8a 0x226241852b023e))) (q (q (w 0x24e26d86950e05 0x11342ee86210d35 0x1cac50b8a450f6e 0x13dc17987b90e4e) (w 0x24c4588211114a 0xdec319889b115a 0x194033887b0006 0x22ac55385a10b4e)) (q (w 0x103c20a889f07ba 0x134c4b183b70db2 0x12b41dc83f10cba 0x226441784eb1026) (w 0x51c05981c90172 0x224428809d0c76 0x14ac1ff811f009a 0xb444e884f0cc6))))) (q (q (q (q (w 0xe00d858f0906 0x2634195865d005d 0x22cc0168899069e 0x19b408f8125005f) (w 0x155c4ff89851026 0x1ddc36985330906 0xc33988a50ade 0x22aa026c02d113e)) (q (w 0x22cc5748947097a 0x1e82044c8ad0b1e 0x2242ae881317ae 0x29143bb86f90036) (w 0x19cc452856f0ed6 0x1fdc27c802d113e 0xec454680d109f6 0x22642418003009a))) (q (q (w 0x20ba044c8ad024a 0x19b408f8bd9030e 0x2a34068808907fe 0x22b4232804d0762) (w 0x22942998483005a 0x13644f80030ce6 0x204c120874b1135 0x2294299813f06fa)) (q (w 0x204a044c0030ce6 0x2a342ad8559005e 0x224417817b01a2 0x1b4c37c8483023e) (w 0x19cc452857f0eee 0x22640018533005a 0x2e7402288b2805f 0xa440987d50aba)))) (q (q (q (w 0xa6299802d15f2 0x90444d826f0269 0x2604014882f06fa 0x2a5406883ff1756) (w 0xbc31a86370a3e 0x1cc454784831132 0x22942bf87770df2 0xc299802d0ce6)) (q (w 0xa6092804d113e 0x77406880f90ae9 0x6c292841d0c6e 0x22942bf87770df2) (w 0xc299802d0ce6 0xbe2e2805b0052 0x5f40ee8147105d 0xbc28f811f1506))) (q (q (w 0x6c102805b0b8a 0x15fc3bb86f9151e 0x14cc0168673114a 0xd42001c0290006) (w 0xda00dc60517b6 0xa634482011756 0x1832017c1f90939 0x22b43ea80458506)) (q (w 0x13644f846508ce 0x192418d8a6d0655 0x1ddc36985210422 0x1dc451e876b13ae) (w 0xd0442640898ade 0x22ac30586bb0bde 0x22cc04483ff0802 0x229c299853905fe)))))) (q (q (q (q (w 0x1ddc3698899113a 0x892044c02d0ade 0x22462281890c92 0x275c35f86c90e16) (w 0x1ddc3b580d30da6 0x22b4232856f161e 0xcbc0338065008a 0x213c02d8bb7113e)) (q (w 0x4cc1da802d113a 0x7d427e87f713f6 0xa4417888b1132 0x22643d8253114a) (w 0x227c3ea8077176d 0x27c4456846508de 0x11743b583271166 0x2244d08af512d2))) (q (q (w 0x2294016813313f6 0x21ec01483b504a6 0x7d44458899105e 0x11741aa804c8113) (w 0xa04517889a809b 0xbc30688b304de 0xa401a855b005a 0x28bc39a402f90f6)) (q (w 0x2fec3544093805a 0x28f410785f70b6e 0x25e3b68a010ee2 0x10543228a610889) (w 0x25c45388ab007e 0x9e417487d500ae 0x168c1a483ab04ee 0x22cc04985d31136)))) (q (q (q (w 0xd42ad84fd0fee 0x227c3b68a010da6 0x1cc401788ad06aa 0x7d402685830eee) (w 0x2294016802910f6 0x22445189fb04a6 0xa5a01fc88b1132 0x16c57a817f01aa)) (q (w 0x1f543638057012a 0xbe41378279034e 0x213c45385bb072a 0x1cc42d186f9113a) (w 0x15e01685830eee 0x1aec2b886170c99 0x2ac41de80570682 0x1fdc41784c501fe))) (q (w 0x22b401a855b09fa 0x160c3bb8731005e 0x22940168029009a 0x226c445889904a6) (w 0x228c0fa803f06f6 0xbe43d89fb0112 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013412182954844214),(1,986406528108871734),(4,69823804974949733592563880),(6,708174245916458614943049252976),(7,8855148809893817745441),(8,1116972981198831736),(10,995415378846400626),(11,279794095989244148338743451662),(12,174),(13,9335174030111171895410),(15,9187577556224219463794),(16,8523382168583801094294),(19,1085481322133446801),(20,13691699315),(21,58034269075629479643316253),(22,12214255649),(23,75264266284085950850949174),(24,1013423726350540953),(25,900811744359817350),(26,100066028052534),(27,14362787926),(28,74961665925842512251117703),(29,1121528813467697312),(30,123709756219537),(31,76171514051119134018527286),(32,1139547609687883890),(33,16173719607),(34,9187564043224904753297),(35,1062978718636040331),(36,76472860116363095112392857),(38,41376907147706674613784594857104908342),(40,9887873682463994781706),(41,1117014218254172342),(42,123707273224246),(44,72543260843752047087165581),(46,3691708065215589379378009461702673),(47,15436882102),(48,126456320933946),(52,136904634540214),(53,15101165750),(54,8302030246898272804978),(55,9335151500564605853842),(56,1040445877024596103),(57,1117025211222769719),(58,123158188392481),(60,126458871070816),(62,15435522103),(64,626472923849592661209804882034),(65,67707778687504694805348448),(66,297137347494716231541116469282),(67,1878069771875614780),(68,9187298290708674994230),(69,15503794342),(70,66498631664601462463430801),(71,34155069282443883503108113),(72,8338914727845095194738),(75,7160307139843803676287237167374396),(79,29233222134314315883381309761762851770956257607690),(81,56162195229558589182323228187994308633),(82,16643448862),(83,8523364152535823220878),(84,864778000343957537),(85,136351925526586),(86,9187564043223227007144),(87,4462669911486872350414054800588938),(90,1121516718168621210),(94,950361788171845811),(95,1121525515335147634),(96,76171514199766513923891408),(97,76171219020334487509377181),(98,1121523314097250473),(99,86441553675610017862246425),(109,963870386419859479),(114,73753072219680453824766066),(119,76472675576862014193336434),(121,1139547609620996210),(123,1139543211507310793),(127,1040455773166362759),(128,8855405529915917942896),(131,86745039536134485736423450),(132,136354475909272),(141,8634058098081557733406),(145,8043618172539943247899),(147,990912328907702387),(155,864778000343892001),(156,940910601039015841510602686524),(158,8301741982983459602577),(169,9335151492319476555933),(170,10551893430268634284049),(171,1445708812069117983),(175,37782510941182860168790047),(176,8596691698436079353873),(184,9335174030110903509197),(187,1022612221130992629449635618845),(192,1950094376806318112),(193,139104597410001),(194,986403230916870298),(196,12765628834750780792858),(209,8855419053355559501905),(215,1040453024588947570),(217,9150593972440189042721),(226,14362001441),(227,1139547610023583904),(228,990912325082046578),(233,282280554095039643588122443794),(235,91819019944070),(236,94018043199622),(237,136905372598441),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,9298240006262598221958),(245,194621209362531),(246,1121517817948725405),(248,41875732783973988881666786822137716850),(249,1013423729169260689),(250,14362787955),(253,819750800968704134),(254,309512515282083774287235506190),(255,1035927981128999046),(256,16644489331),(258,121509995208846),(259,132506722214088),(262,42041886290876859221802490538449584326),(264,4169401053257889529888),(273,136128400686889749762659555718424179056646),(275,4612122900030191558685),(276,8855301948774091194429),(277,309514329630138465305336471574),(278,1121528813870391469),(281,837765199746654346),(282,129207784562827),(283,75264229494198740293148786),(286,7383693401798483610300883088785451),(289,64475265903537215234865257122017591328),(291,712762),(296,1121528813870252205),(297,15100985459),(299,616562451916671906465533198450),(302,71335294263840300300902575),(304,309512515282083773737479692314),(312,127006882013353),(314,8892389103253648261258),(317,29319402852422124786892825),(323,1058469621383405766),(325,8523188491806907154567),(326,264946977058585753522872246294),(328,1139539913509396685),(331,117570471193471488694116358),(334,136904298963101),(335,132505379938449),(336,1139534414273028249),(337,132506251927705),(338,136355549855856),(339,99517816004722),(340,1058472916629209118),(341,100617327632498),(343,837769598330101906),(344,1499200),(347,711652313672458273),(348,1017933924591100018),(349,1013393482733314071),(350,11806208973589243486237),(351,9187564043223428407410),(352,4888575735318684794046332956573725),(355,13577312602188029632529),(356,134702188298408),(359,1121520016233332893),(362,15033172022),(364,121510330515570),(365,9335174026812368273522),(368,29319845736432572427624479),(369,40047212626786383767648961849900335248),(370,1085495067438080145),(376,9150449853955188408377),(377,1116998272919207993),(379,8855270421928506237040),(381,1058472919313989746),(387,1139547608681250930),(388,105563720744993),(399,1116998273120780440),(400,70730204160228680669446282),(401,1032479775902164654429017956383),(402,136353335009462),(403,1585335794821455904),(407,7600878292668978028559),(413,4169450606599229530144),(415,1085496717980852429),(422,1139547610761887858),(424,9335174027361318928498),(425,10551893412126692392977),(426,8523382168583667310797),(430,1053963273782313099),(435,113813212414094),(437,9150512881256066441231),(443,37782879903088132489469969),(451,16644685902),(460,1008911880251637793),(461,70730683825120790760251596),(463,9298244509318241714379),(464,1116992773347090489),(465,1950076232918024206),(469,11806479192865622130720),(470,343044507118220237439298888728319677956126),(471,1058472919582457970),(477,8523364149785433104498),(479,579421832554398342737652990090),(480,16617114724944771795730637837180223498),(481,1139543211977138336),(482,1589814654229069838),(483,124258908258418),(485,71335294367430789385797746),(488,10551785325185745502233),(493,129207314800844),(497,7600923336368410181665),(499,1400975),(500,72846082531392026856136735),(502,1139547609016713330),(503,986402131404865678),(508,309519165923712737481087778833),(510,1450127),(514,76473745654661923538010226),(515,24181431311140196295327758),(516,8338910223695174844530),(517,9335038907277064642675),(518,13892706443),(523,2398324453952106733582),(528,76473745632143375913828466),(532,1040455772226838663),(534,8892389113699075989684),(535,8080642292017880490119),(545,9298244509318241714317),(548,8486470661086043594866),(552,9187564032779678744752),(554,7600923335263932129311),(559,1121520566325100658),(560,1062978720179503218),(561,1139543211641249949),(565,2031846),(566,27506087995559712257204238),(568,1292568831210225696),(571,8707921672962785812686),(572,123709286916303),(573,8486488679886492393677),(574,4464548965583463874585),(576,1121528812326477993),(577,120410953375858),(580,1139547610090717298),(581,132506252378321),(582,136905640812658),(583,1085494517279613073),(585,134155586912370),(587,1121520566459342962),(589,139102986346675),(591,9003029041347177382002),(592,12470512451469814947858),(594,118211795902578),(595,120410819158130),(596,114859759342597481028821024),(597,117112149532786),(598,134154512908402),(600,118211661160562),(601,120410684416114),(603,9335137998015013953709),(604,2398346975798534291481),(605,981902380672106611),(606,129208120270962),(608,136355146809450),(609,1008911880251736097),(610,15705333875),(611,134705409581170),(612,3579082724898160984081),(615,139104933027954),(622,9187537021627811831922),(640,128657223237738),(641,1932106369059119136),(646,1117024664487215302),(647,136905641074802),(649,10551947467966604615705),(650,1139539913106628796),(651,122407096840658888262115334),(652,8855364996965891448886),(657,623995533130323776481479319666),(663,1017933926604423282),(670,1067469673812541582),(672,1139540463198052466),(678,123709890977992),(680,1040449725517127703),(683,121510733349021),(687,436899193714614294),(688,136904768463029),(689,12802603372845937917984),(692,76171477279255118197964914),(693,8523382166934332252302),(694,139103321661585),(695,1585329197751590944),(696,9335174029561348718773),(697,106394327572154627270377504),(706,8855419042361449373723),(707,16644784218),(712,26296350451642499535708185),(713,777500097263769101223275757627),(714,15705358563),(716,436892596644823057),(717,127558852591799),(718,1008923428546789520),(719,309519165923789306921090285597),(722,1139543210634641553),(725,1418702609883955260),(729,6490925728341436600939762757861424),(732,1008911880251703329),(734,1139539913509404845),(735,5050916748228279694518374927654944),(736,1085495068646301872),(738,986406525491798130),(742,104579868404599722252656671),(743,15168348274),(747,9150666051479267508390),(751,1139539912234213546),(752,1058466322848489614),(753,38884462676264130927647717288361721888),(756,1058470170803470504),(757,1139534414742790297),(758,8670987641972487217325),(760,14362820694),(761,76171182131349938308202610),(765,1040445322906624081),(766,1139547610090455154),(767,1135039612953878729),(768,13892722831),(769,8855365002463449587776),(772,136904298438801),(774,1121528813870227632),(775,16980254908),(777,932350685579051024),(778,9335174000970690699378),(780,16107626608),(781,71032952232058840738758770),(785,309519467786282299260091490318),(787,9298167939323516395550),(788,119861130215514),(789,1139547610761625714),(790,1139547610493157490),(792,8338874179505261527154),(798,1080987069696835665),(799,1139547609687761010),(801,8043600154838469697559),(803,1058462474557808840),(805,9187537021625127215218),(807,104576031409769848825667615),(808,1099007517198532722),(810,1017931725567844466),(811,8080642278820318175346),(813,8634067138824910782578),(815,76170370064718250629636177),(817,990912328974811250),(818,1040455772629491847),(819,8043744285425212391538),(820,1058473471284396146),(821,1139547605325471858),(823,1139531664151781490),(824,1017931725836279922),(825,123709890978007),(826,123159665287320),(827,56221766037669437796352171),(828,819754099772031030),(829,9187537018878160076914),(835,131956831314032),(838,76473745564587181741637746),(841,15053083658781287170102),(843,1058472916428152946),(844,129208120082546),(847,4766908538978287230469930816168050),(850,1878069771338743868),(853,6774919089568276229852973167591478),(855,29319845736439718850330655),(859,138553901629564),(862,76473450479738995181469876),(863,14351864145614343323654),(864,8486466158039661658246),(867,14315123789751604543522),(869,15089733908562725388294),(870,15089887040847405711394),(871,138555110105268),(872,3514655),(873,3547451),(874,792356585627693820366824071199),(875,3318029),(876,130306826453197),(879,3449113),(880,3514649),(881,3547417),(882,138552827887740),(883,96718677547955176427749399),(884,3416349),(891,136354475982944),(892,3547423),(894,37781330205429360616488985),(899,1139544860908806301),(902,8855301933380122583070),(904,9298140911124588765262),(909,1121528814205984976),(910,3416379),(920,3547457),(921,9298240006267967611082),(924,4543735157975533664551676160458777),(929,1135009371148263485),(930,3285347),(932,8855274878243026100282),(935,3481935),(941,2892119),(943,76473745650166570851860680),(944,1292583126337929242),(954,3285357),(957,1080944184179867760),(958,76171182131347190535807180),(961,1121523315976560841),(964,267427390867211971266286649376),(969,557135586673924121875543367713),(971,8892375602350840471697),(972,9187527987483609186358),(973,123709487816849),(976,12214255646),(977,139104060407989),(978,1040445877025063113),(980,1121528813870358728),(984,12765556771658043711519),(985,16980476117),(986,8043618185727237677083),(987,3449209),(989,120960977551507),(993,1085496717511106767),(994,126457663111246),(996,19647221536763092773609498),(997,24181431293125797785845777),(999,76473450479738995382894798),(1009,8855301933380123099169),(1011,309512515282083774287235506198),(1013,114363102060679),(1032,1044962122311000233),(1037,98967590625448),(1052,104576695564622343550132250),(1064,819735405792378934),(1067,76471642491624498616574016),(1068,8855419025868774957083),(1071,981864992377716826),(1078,34156139261156903793066016),(1080,15385147569556775731260),(1082,11584848044704326213661),(1084,76167713706561583562072155),(1090,136351656935452),(1092,309519165923789313519502458912),(1093,187),(1095,1044962121035858055),(1098,8707921672960638042284),(1152,15348200029416728420384),(1159,1085494517749383337),(1163,15436791990),(1164,1121530463137374361),(1171,128658296979562),(1184,309519165923766794971609792538),(1186,963870386016215063),(1197,76473081472792229632860314),(1199,12322934001327489499206),(1200,827018908498896205596313862214),(1202,113813011112078),(1204,3383583),(1206,12885426230),(1209,10551947470165694996502),(1212,1292568830941724704),(1214,8264979067335235330075),(1216,14430077081),(1217,1585320400517603359),(1220,5050916749743348250800121921994896),(1221,8855148803293056737310),(1225,313091682872998208164800610350533086134406),(1226,116562125701262),(1228,116562259992721),(1230,65894353330339971014918343),(1231,1585329197751148561),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,98416425255046),(1235,16644489303),(1237,16644751542),(1240,6862837375893064073265),(1242,10551974489564368805902),(1246,1139543212648366288),(1247,1040449725315334286),(1255,3514721),(1256,2892097),(1257,1445708812874547232),(1258,3121473),(1259,3383643),(1260,119858512216118),(1261,8043645193034236928064),(1262,9335151511563212128460),(1264,1013431426891784399),(1265,1040449725382910154),(1266,1139534414675706009),(1267,139103322218696),(1270,9187564043225576104141),(1271,113808983597131),(1272,9335174030110903369933),(1274,136353267761230),(1275,117660630564928),(1276,117659959279646),(1277,15436529779),(1279,139103053766856),(1280,3416445),(1283,136354073067610),(1284,15100985497),(1287,136352328237120),(1288,136354475720800),(1291,3383631),(1293,3416411),(1297,1121528813870399654),(1298,8523413684433464967302),(1299,1085494517078286505),(1303,11806479192865622065184),(1305,1139544861915750605),(1307,132505111175335),(1309,8855446075509857976462),(1310,3481969),(1312,1135030266030686301),(1326,127008761258150),(1327,132505379938511),(1329,1058466322848465038),(1332,1139531116342493384),(1337,851278747542053002),(1338,138555109589116),(1344,1040449725315760270),(1346,34155069322960886986653713),(1348,7084252354570109820987),(1351,1810641),(1354,120410617782426),(1356,15101255884),(1359,1040455773166624934),(1360,16711950540),(1365,136905573728361),(1366,123709823721632),(1367,139104060407869),(1368,1121523315976298665),(1371,117661570228358),(1373,1139539913039519898),(1377,1044962121573064870),(1378,129207784546474),(1379,136351925583930),(1381,76171514199766512648708300),(1382,75264524642109967228846280),(1384,13355924648408021327914),(1385,139104396075212),(1386,27808651491856696322809878),(1388,127007620407462),(1390,139104597278893),(1391,8634067138824709456076),(1393,9298244509318241820880),(1396,13356005721448725102666),(1397,1121528813870252208),(1399,104576031414278396255133725),(1401,157786428801056),(1402,3579028655864109285390),(1403,6715326496793754263686),(1404,10551803340134145040406),(1406,1040449725517127830),(1407,12765709902292852490266),(1411,123709890945181),(1414,3579028681705518579744),(1415,3579028655864109285398),(1416,13577312604388730871887),(1422,1085495068646342832),(1425,1585329197751197713),(1426,1562802403186180128),(1430,136355549462640),(1432,12322906976431257542670),(1437,1139540462124204220),(1440,1139543212648267957),(1441,12987016787981905813536),(1447,5030631863957386563715866889134251),(1450,1012654900665982928595003260938),(1452,71032878391039350506381512),(1453,1040418382992457758),(1454,1121521114201645228),(1455,136355549724784),(1457,29319808793396580555415574),(1458,12765561280205473407007),(1462,8265069192108837552161),(1466,9298140900131283918875),(1468,8560329705974331457736),(1469,11806208974138932191257),(1473,8707921672962785788108),(1484,123315045737123898500644930),(1488,4612172457219889520669),(1489,1058470171944280203),(1490,104576695564619044209549341),(1491,15680295474736128606282),(1493,16711868620),(1495,1058466873409659027),(1497,1058466322915647623),(1498,37783396411922745173442592),(1499,1040449725651345550),(1501,1121530463808970936),(1503,596757829619378413292138127536),(1505,13826056343),(1509,8670987639219748421766),(1512,123705595469969),(1513,131956832125040),(1516,29319845686869884500394006),(1521,1085491220020101280),(1526,9298244509318174605513),(1529,183),(1530,16913318012),(1532,1139531116342124698),(1538,8560329705972183711912),(1539,1139544862318362829),(1543,159),(1545,131956831862896),(1546,16711778457),(1550,76473561092630749182853276),(1551,1121520016971915467),(1555,193),(1557,1013430327111704779),(1558,70730683838633239379574991),(1563,30908242657111673064529238687224348704),(1564,1058470171273437386),(1573,126458468417626),(1574,16174686353),(1575,1135044009724444696),(1576,240188176272882659873069162527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182c28a81670889 0xfc0178abb082a 0x228c01480350ab6 0x31433c402f8112) (w 0x29a459d84e506e2 0x874145403f8f46 0xcb4428826f00b6 0x50c517834915ea)) (q (w 0x6143dd889b023e 0x1ddc369873106f6 0xfc459802d0b06 0x134017843b0862) (w 0xec412988a513f6 0x222c44c882f10f6 0x228c01480350ab6 0xe2410081f50112))) (q (q (w 0x2d74004402990f6 0x238a004c30b0606 0x1d82017c7431512 0xeda01ac9730266) (w 0xd9c2628ad9094e 0x742da8a630fd6 0x1365f989aa807f 0xbe01787431169)) (q (w 0x8c01f8bf3122d 0x2fcc05b8105004a 0x109c17d8916807f 0x12d41da801d08b6) (w 0xfc25d8023000a 0x2fcc05b8105004a 0x8e03e8060803b 0x7660784e70039)))) (q (q (q (w 0x237445a859f11c5 0x9640b88d511b6 0xfe2c1875b09c5 0x15e27484f11329) (w 0x228c44c822b1165 0x226417802d114a 0x2b8a049c33f0859 0x12641f640998872)) (q (w 0x1a442cd88a48137 0x134448683b707e2 0x104315843f1756 0x2de34888a48167) (w 0x1a3426683ed05ba 0x17245d583b7121a 0x104315843f0166 0x43c11181108167))) (q (q (w 0x1c341ca40b98856 0x10c45b40cb9066 0x2eaa066c0190702 0xcfc34c40cf93da) (w 0xe9c3d840e7897a 0x143c1db40ed8752 0x1f6c30488ea81e3 0x20d4184819d0342)) (q (w 0xf544ca40f5919a 0xa1c54c40f980fe 0x26fc4af88e481fb 0x1d8c02d80d10e9e) (w 0x3d4076846d006a 0xdec1c488b7106a 0xea41d383a50702 0x23b444080cd11de))))) (q (q (q (q (w 0x239c34288f30d1e 0x2bdc54a40ed8d22 0x2bf45d584fd085e 0x41410888e4820b) (w 0xe941bd838901ea 0x33447782d3074e 0x23cc34788ed1102 0x3b447484830d0a)) (q (w 0x336345869111ce 0x3b625e83810121 0x239c06684f511d5 0x336342869111e6) (w 0x220406683851139 0x3d62aa875e819b 0x2eaa082c4a708bd 0x2652085c4cf180e))) (q (q (w 0x1252086c3d309da 0x2794024858d0546 0x1262b38aad0ada 0x62089c4bd0b9d) (w 0x45e17d811583ee 0x99408ccac50d31 0x45c25e8a2505f6 0x496255845e822f)) (q (w 0x46208bcbf3022d 0x182c34c4119897a 0x4d623c84768253 0xec409dc4e51339) (w 0x45c09485411706 0xf24323413f897a 0x5fc342836a828b 0x1c9c34d86d48297)))) (q (q (q (w 0x52c37989690f6e 0xbcc2db82a90576 0xe2400085eb0382 0x6341b983851022) (w 0xd04199839d14e6 0x16341e3865d0592 0x1aec1a685bd0f46 0x2e0c1e5813f1466)) (q (w 0x11840278135028a 0x45c25e81290a82 0x1a7430d40018232 0x4ec249856909ea) (w 0x13e0008117097a 0x12f40a28b830762 0x12f42e78461022e 0x13e089804e8253))) (q (q (w 0x10241bf800b0465 0x82c12c82c9180a 0xf342f98b1d093e 0x12f41d88a5d07e6) (w 0x9342f38001022e 0x4d608981190252 0x13c29e82670031 0x46409485e7026a)) (q (w 0x172c33e413b8226 0x95c2eb413f83ce 0x4ec24f85af027e 0xedc027833f07a6) (w 0x4a41268113026a 0x12f408b81190002 0x194098817c8003 0x3340698b54809f)))))) (q (q (q (q (q (w 0x42e00a810a8227 0x5f208bc47102f5 0x30e45d9411992f2 0x542094c77d0836) (w 0x20ca09ac52d0f76 0xadc3fd87d9032e 0x4fe4c583ac8277 0x1a620a2c691006d)) (q (w 0x620a5c4bd0522 0x206a07fc4bd01fe 0x26f45a7889503de 0xbc434d41518b52) (w 0x285c3db832912c2 0x1ddc3b5876f0da6 0x58c2c18a1082c7 0x25428a863d0682))) (q (q (w 0x2d3a04acac5043a 0x2520b1c3b1096e 0x86408e818d04d2 0xdec2e3821b042e) (w 0x16dc0b188951036 0xee432e81510cd2 0x194414c82a70162 0x19c432a83c709d6)) (q (w 0x10840ec81090962 0x104421b84190866 0x182c23083ff0862 0x1a6400083b1158a) (w 0x25607f84bd0296 0x12f425885cf0ad1 0x52e11780188163 0x2b1407f80b103b2)))) (q (q (q (w 0x2b12058c4bd0d32 0x52e25e86990296 0x9940fd81e50ced 0x8dc1e38669054e) (w 0x76425886710caa 0x2b1407f80b10296 0x25604a84bd0d32 0x2c42058c61512a9)) (q (w 0x52e2fa86b11556 0x54635e87cf1681 0x2a020b1c0cd0781 0x2fcc45641658642) (w 0x5a65f98b2c82cf 0x5ae46e82290971 0x1a4459684fd1229 0xe14456816b100e))) (q (q (w 0x53408f8c270032 0x5060a381411086 0xedc1e485c90b35 0x2d7c25e842509ae) (w 0x2a54298852b095a 0x12cc15586570572 0x820a3c1410016 0x1a2448a84af0202)) (q (w 0x50400588ad028e 0x245425980b48043 0xb4c348868b165a 0x195a010c1410042) (w 0x5045e98c130d0e 0x2cc44a540218042 0x274c1d540b59206 0x13d448a41418a72))))) (q (q (q (q (w 0xb4c0a3c691165a 0x5b627b8914829b 0x11e425584d30959 0x53445682ab0b1a) (w 0xbf406c811682df 0x25544a989150692 0x5bc2b3829d160e 0x231c1bc88dd0332)) (q (w 0x534456837f0b0a 0x5be0108c0f1086 0x5f63cd860916bd 0x2d6000845d0169) (w 0x24945af8bd3059e 0x112405a858c830b 0x1d3c0c2810100da 0x1fa403181550dea))) (q (q (w 0x240c1bf858502fa 0x84492800b02de 0xde446e8c0f1086 0x1b6403814d115a) (w 0x7f403180311205 0xdfc5e888c70fd2 0x303c4218021124a 0x534456837911ba)) (q (w 0xca018c95500da 0x4741738bd10a0e 0x3a406482ab000e 0x12b405d813c8067) (w 0x18e0648c0f0fc6 0xc42b383710d71 0xba4155837900c6 0x534456803305ee)))) (q (q (q (w 0x164057403180da 0x27942b382a106e2 0x8400580490bd6 0xc043674049981e) (w 0xcc17b80490062 0xc34036814d115a 0x534456806d0066 0x16141a084b88063)) (q (w 0x159c26787070d72 0x70c46e81bf100e 0x231c2c286fc8067 0xcc4aa83810093) (w 0x845f988ad0032 0x6fc4038c0f1086 0xce01881c311ba 0x6fc0198bf3063d))) (q (q (w 0x2c2019c0310386 0x12e459683410692 0x22b444588c70b0a 0x201c46e803317e6) (w 0x8401881bf0386 0x22b2018cc0f1086 0xc4019cbf30d16 0x136c2848b5e8063)) (q (w 0x51c456405982da 0x8f4568406386f2 0x13c089406d8802 0x1b43c886f902f6) (w 0x1d643a2877503d6 0xaac1f6406d8eae 0x136c3488b5f115a 0x150c24c806d0942))))))) (q (q (q (q (q (q (w 0x2bbc29089550a7e 0x208c435809d174a 0x3c403884310b2 0x10042d08c0f0062) (w 0x249401980011296 0x59a036c9030042 0x1b43b386f90a26 0x844218823124a)) (q (w 0x1b66078031100e 0x222c0b540af97a6 0x112407d80b1915a 0x18c403806d015e) (w 0xc442c803300b2 0x1b60108c0f1086 0x2be15284f517a5 0x21d2058c8590161))) (q (q (w 0x1c7417c82f503a6 0x16443788117043e 0x8a448a800d01b2 0xb4c1bf83bb118e) (w 0x2bc000894b0162 0x3c03188dd00da 0x24f404e8059100e 0x210c01888591046)) (q (w 0x360198021181e 0x22b4007c6911229 0x12e446e40318c32 0x2554020834106da) (w 0x1dac2bf83270a66 0x5ec2af89691046 0x201a019c19b01ae 0x5a4019c03309fa)))) (q (q (q (w 0x249430c88ad0062 0x24cc60788430042 0x334365400d801a 0xc606686be8043) (w 0x2e6202cc0cd0a2d 0x33414b4063819a 0x276066809e80db 0x15fa04fc0cd0171)) (q (w 0x1b7c3b5810f02b2 0x12e41e886f312d2 0x2be0d082ef01ae 0x8a058c07b0ef5) (w 0xe04013402385a6 0x2d60ba8122804f 0x4da039c2d300e5 0x1aea05cc39907d2))) (q (q (w 0x128c29e87a31326 0xe044b28a6913fe 0x2fcc025837b0286 0x1ec002841d1502) (w 0x130c3c981368177 0x3365f989fa8193 0x36603d841d1502 0x7fc30e862f04d9)) (q (w 0xb6415781e703d2 0x10e42ca85770bde 0x36433180910a9a 0x1402581430176) (w 0xe0422b89650016 0x2fcc03d841d1502 0x2ee03d841d07de 0x3662538a8f06b9))))) (q (q (q (q (w 0x1f52074c0370d12 0x30dc45640fb87f2 0x1a444fb85010dca 0x3ec4594101806e) (w 0x22b4455889b1132 0x3a44cc810081f7 0x2ec5f9845708ba 0x524064841d00f6)) (q (w 0x3261bd814f0286 0x297c06c87a9024d 0x1b0422b89650192 0x1074002807b0176) (w 0x36609384048193 0x1d7c21d840b06a1 0x32453489ff01b2 0x107403d845712ca))) (q (q (w 0x2ec01b89a70176 0x1a241d740c997e6 0x1ec36080370192 0x2fcc002804b083a) (w 0x107403d83ef0176 0x2ebc5e5404b8032 0x1eec02581dd0096 0x2ee241852a80f7)) (q (w 0x11d4303804704e9 0x4c098809e808f 0x5ec4da857f0b06 0x1b8436889cf0222) (w 0x18c2009c0d70336 0x684418409f897a 0x2fcc01640c9916a 0x234c09988b481b3)))) (q (q (q (w 0x20e075808281d3 0x22fa02bc057137d 0x1e6c09d40c98192 0x13dc6078c270152) (w 0x20540c988308153 0x13f434281b28203 0x303c0548c270b72 0x362016cbf3005a)) (q (w 0x2fcc50740a98d0a 0x9e0138018821f 0xd32054c0a90365 0x18441db41118c16) (w 0x1c41eb83be8227 0x31400c4005800a 0x1be4371809c80e3 0x2c3c3bb812f0e62))) (q (q (w 0x12f40a8409d8b06 0x4760af8246818b 0x2472078c41101e1 0x170c172412392fa) (w 0x4be29d86ae824f 0x18a445288991026 0x209a098c5f10d22 0x1bdc4648929025e)) (q (w 0xd4a097c5f10d06 0x160a09bc46715e6 0x4dc3ea413b878a 0x138409d41378d22) (w 0x1f5419784670277 0x2fcc100413d81c6 0x169427883b68287 0x1fdc3ea8283091e)))))) (q (q (q (q (q (w 0x14ec1a3847d0992 0x283c4428ac71162 0x51e03983851422 0x283c4598bb51161) (w 0x290401783851422 0x52603981750986 0x2d40a4814713b1 0x1cc0ba84c3025e)) (q (w 0xee458640b58032 0x9f44878a2708ba 0x100433784630cf2 0xe142608a1100a6) (w 0x2ed2029c447018a 0x29d41a48a110a72 0x2ac1c28a0f1162 0x1cc0a180b500a6))) (q (q (w 0x22fc41c88c480a7 0x2a402980188157 0x2b1a029c58702ea 0xa0c2d240a997e6) (w 0xf0c27b8a990396 0x2d61c289ab00aa 0x1f5444284910581 0x130402e80550802)) (q (w 0x2d41c28a0f14ea 0x64099800102ea 0x14c0a180730152 0x16342b380c28153) (w 0x63405c83090922 0x5d40a180010152 0xe14503405380a6 0x17c2029c01900a6)))) (q (q (q (w 0x2a606880e3012a 0x1eca05ac053070d 0x297c30780ef04aa 0x75c54f40c388ea) (w 0x11641318bbe818b 0x3dc0738a270186 0xe2c4d583d3035e 0x50c05a8bf302ea)) (q (w 0x20c43c8b648187 0x1bc457e8a1b01d6 0x1fc23689a10932 0x42420983ff00b6) (w 0xf4c1cd89e308b2 0x2c3c3f389388107 0x12941798afd01a2 0x117423a8a5f1302))) (q (q (w 0x20e09980e70106 0x16c179826f0231 0x11fc08684f7177e 0x283c09980e70106) (w 0x2d40618143158e 0x161c00c804d17e6 0x2db41518454809b 0x14c013817507c6)) (q (w 0x13602681750172 0x28f416383e50109 0x1bd408c83450686 0x9e423487cb011e) (w 0x4cc1b587ed1342 0x16c57a405390e6 0x24dc3f68a3b08de 0x2161e980fc8107))))) (q (q (q (q (w 0x284205ac04d02d1 0x2e65638133161e 0x193c4eb876b0add 0x19401087590942) (w 0x100462884070a6a 0x2a407080dd129a 0x269c43988b10172 0x4cc4fa8a1108ca)) (q (w 0x173427540b9958e 0x8443b583b913ae 0x25445584010ade 0x2e43428b6301a2) (w 0x27d44d58ac708ca 0x50c2c38bf31422 0xaf441340b9816a 0x29d42b6879b05e6))) (q (q (w 0x26ac4b481070e4e 0x282440540c39162 0x22c402980c3018e 0x29d2029c13313ea) (w 0x45c2a283a10ada 0x31e1a38133051a 0x193c5b284bf0145 0x88401089d70eb2)) (q (w 0x1f2406980d50e4e 0x15b417987f7057a 0x204c42781330802 0x17dc5d040a380aa) (w 0x204c06380a31166 0x14c34280550faa 0x2b1c2008133150a 0x130450389f5134e)))) (q (q (q (w 0x2d405c800117e6 0x40a029c1430b42 0x26fc02b81650016 0x2bd2002c077000a) (w 0x1a1402d87d508de 0xc9459680831476 0x1400c400b9422 0xc940ba800b000b)) (q (w 0x2e50381331356 0x10d43938aaf0725 0x278c616896914ea 0xbcc23c89a103fa) (w 0x28242768a9900b6 0x143425e800b021a 0x281c4d58ac7064a 0x2fcc0298143009a))) (q (q (w 0x13603f80b08017 0x26aa005c00b021d 0x2c5f98053805a 0xe1407689aa8017) (w 0x15e0a1800b0032 0x27a03fc6910be1 0x12f429784a70d2e 0x15344f087a48107)) (q (w 0x260422e8354813f 0x2fcc03988b08147 0x1ddc16b81808163 0x4841a3856f161e) (w 0x119445888c9104e 0xf6401c84ea816b 0x2b7c1ae80110762 0xe6241865b0392)))))))) (q (q (q (q (q (q (q (w 0x25643b6834910e1 0xe4299855d1686 0x24dc46489ab016a 0x2c44a98907129a) (w 0x5d40d981430016 0x202a01ccbf300ae 0x4840578b0f0146 0x1ddc39886d48147)) (q (w 0x14cc2ab857f09f6 0x120c2a880a2815f 0x17ea051c8b11356 0x47c0088b0f0b8a) (w 0x12c2ae8bf90392 0x462418afd01a2 0x47c058c10702f5 0x25641a480af0176))) (q (q (w 0x120c57e80d10022 0x28c41388b11356 0x232449b8bf30072 0x2c0a181750366) (w 0xe64ff8ade8023 0x5fa051c6850005 0x28c4d540af81c2 0x2c0a18bf30147)) (q (w 0xc4d540118022 0x44158407380e6 0x123c2d28038816b 0x283a01cc38b0506) (w 0x1ca008c011016a 0x1ce005814317e6 0x30c0bd8a090575 0xffc08f8a850fda)))) (q (q (q (w 0xc33986630176 0x26ac56380a3165a 0x50c5f9801113ea 0x2fcc50780730016) (w 0x1de03b856a80e7 0x26ac3398c2b0cc5 0x2fcc008800b0286 0x2e5f9805300e6)) (q (w 0x4cc036891f0d8d 0x14e17483928023 0x2b52005c00b08d5 0x1b629c822b13de) (w 0x1662039c6071755 0x24e448487ef16ea 0x1a2c5f980288147 0x2e66268aea816b))) (q (q (w 0x2bac51b825f0525 0x24c34c40c384a2 0x31e05f84bd0127 0x84c045820701dd) (w 0x94457589f10186 0x44a045c5c30c5a 0x22c2ce818307ee 0xbc35240c3899e)) (q (w 0x16cc0b987291482 0x158435182e9059a 0x76c056402f891a 0x30412881cf005e) (w 0x17d4575826f0886 0x170c06180c70e36 0x123418986a2805f 0x131c173838a81a7))))) (q (q (q (q (w 0x82c5dd8bc3159a 0x2b418c848104e2 0x28c01784fd01a6 0x5d41288bed15d6) (w 0x2c06180c70b86 0x22e41bb88c4805f 0x9bc51787d7117a 0xedc3bb860d0e62)) (q (w 0x178c2ff80a31306 0x30c017845d0b3a 0x2c05a80c702ea 0xbc05c800a805f) (w 0x1bc0038ab68147 0x2b741f6820d0012 0x232003c5c30d46 0x2405681310ac2))) (q (q (w 0x262e18289051e 0x1c0048bf303e1 0x134426a84cb0d46 0x28c14f850f09de) (w 0x170c05a80c7005e 0x9dc1cb40078016 0x4617580108013 0x3a017c7491171)) (q (w 0x12e43fe400f8066 0x5402084fd0682 0x4cc007846500fe 0x3e28c81a3005e) (w 0x12e440184fd00fd 0x48c45280b30682 0xbbc009878e8067 0x17d43fc858f0bba)))) (q (q (q (w 0x5421084fd0102 0x100444c88531182 0x231403f88bd1172 0x1b3434940139132) (w 0x74411c82b5114e 0xcb4195820305ae 0x1cc436983950726 0xd044c18b0f0eee)) (q (w 0x1a5426d80150082 0x138450b86aa80df 0x260c58786910ed6 0x4c099806f0be2) (w 0xd040ab8b7a8027 0x5427e80411002 0x3c00988a30c52 0x16845f982db0066))) (q (q (w 0xb5c2b18afe801f 0x41c4d189730896 0x4e099846512aa 0xb5c09c89d50755) (w 0x4cc08389730152 0x4c38889090692 0x4e28c81a3005e 0x90a004c2ed0011)) (q (w 0xc43c281e103be 0xc609684a900b2 0x2f62019c067015d 0xcc01880ab0152) (w 0x28f4500804f0012 0x1db439886f913ae 0x16043bb876b0ee2 0x22e446388990a72)))))) (q (q (q (q (q (w 0x168446088531196 0x17c404a88aa8013 0xd240af85391282 0x22cc44f88ad01a2) (w 0xc609981750112 0x13e0a082d70455 0x13c5b180d7189d 0x24018804f0dca)) (q (w 0x2600780130d2a 0x217c4d284b1078d 0x125c1db8ac5045e 0x12f426e809501fe) (w 0xeac01980108063 0x260c3bb87310df2 0x21b413b82730162 0x6401889230bee))) (q (q (w 0xd24492885d0016 0x13f43214011917a 0x18a4451800b0022 0x4c00488f91256) (w 0x2c00380b5001e 0x984452400997e6 0x22fc48e81231272 0x2d40078bf30012)) (q (w 0x18e2003c00b000e 0x4445d5400980e6 0x2614f8008801f 0x465f9800713f5) (w 0x188a004c2830011 0x312c03e86b7065e 0x245c277810b0012 0x1c0ba838b00c2)))) (q (q (q (w 0x26008800b17e6 0xd2429c83231201 0x3c3e28c130d6e 0x312c0308917002a) (w 0x1c00580110012 0x14e4170400997e6 0x249c3e28bf50802 0x165400a808100c2)) (q (w 0x240088c4b122e 0x1e45f980070016 0x5fa004c00717e6 0xcaa008c13b15e6) (w 0xa6432e811f0b56 0x4e1e384930a56 0x4ac0bc8163007d 0x1144c4403180ca))) (q (q (w 0x2641c586d90cc6 0x3cc24185c31756 0xce04884bd09f2 0x2a5406b811f161d) (w 0x13f45d587f9007f 0xbe0018483005e 0x11654a811f0971 0xd2427e8bab100e)) (q (w 0x13e079848312aa 0x13f45d5803f1019 0x2c3a01fc0f30906 0x1ddc08f87310dce) (w 0xfc5d5856f152a 0xfe241804f08ca 0x13f45d580450ff9 0xbc01f89090692))))) (q (q (q (q (w 0x120c00180f30066 0x2d45f9800902ea 0x123c202402f8016 0xe2c00d80c30072) (w 0xce09e81368037 0xa0c247861b03e1 0xcc44f40398b86 0xe2c00d80390d22)) (q (w 0x2d40048bf302ea 0x6e01785f10016 0x1a3440982e90579 0x52a019c55d0ab2) (w 0x1041a6834100a6 0x1dc43988a3d0066 0x1db2019c56f0eee 0x148c5a1865d010e))) (q (q (w 0x1a5c295403f8a66 0x105433d40458c62 0x12cc0f18429076e 0x2e8c041803f008a) (w 0x22644598349115a 0xf845bc403f9562 0x8419d80630b6e 0x12640188b0f01be)) (q (w 0x14cc2a385490026 0xfc28085f71112 0x22cc1a4884f114e 0x19c44c88ad0066) (w 0x17c4008801900ca 0x25a008c89f0a32 0x1ddc39883ab05d2 0x4425e85010ade)))) (q (q (q (w 0x22b401988b30692 0x6c3488899113e 0x2fcc004802f0be2 0x245a008c00b016a) (w 0x18243eb40138006 0x860ee80c48037 0xf1a017c4ef014d 0xe8a00ec01d134a)) (q (w 0x160c09987770c86 0x1a7c1ef403195ea 0xce2f08a63076e 0xd5420784390cc5) (w 0x116281878e807f 0x13e2fe80bd0911 0x27c20d804b0269 0x9ac00c40538836))) (q (q (w 0x18e2f6801880b3 0x62032c1f30031 0x97400c40678c96 0x1ce3cb801880df) (w 0x6203cc2e30031 0x3b400c407f8cca 0x20e07c80188103 0x62043c1270031)) (q (w 0xe400c404d809a 0x6603b80188073 0x1de348802d0389 0x20c2044cb250311) (w 0x1ccc03d408d981e 0x6a03dc41b0252 0x22d44188101033a 0x1bc31c401b984e))))))) (q (q (q (q (q (q (w 0x1be30384750822 0x2d641fe83b308a1 0x303c02387c30066 0x188c02d806c8067) (w 0x8c02b80a4808f 0x303c0644057984e 0x309c09f883c812f 0x27e29c85be8133)) (q (w 0x184a04bcc27012d 0x234c115806d08de 0x1b646a88e311ba 0x7e00f80f10cf5) (w 0x49412b8063076d 0x8d40f1801d012a 0x1e0c03d806700fe 0x15c00ec2db097a))) (q (q (w 0x18e011868b05a6 0x309c45a8011117d 0x234c04089f680f7 0x235447186030456) (w 0x1a2c040814480ff 0x1fc00382d30046 0xb4c02b82db184e 0x2d6c031807b0152)) (q (w 0x303c011868b0bb2 0x18e27a8144800f 0x1dc1698057000e 0x1c05f8092800f) (w 0x8c02b868b097a 0x15e1d980f4800f 0xbe01786010ae5 0x25c418801b0015)))) (q (q (q (w 0xb142b8401b984e 0x1c16985fd009e 0x26c420b407f8d16 0x26543fc805b0c02) (w 0x1ec1e984fd09de 0x2b1c4638c27116a 0xb4c0308691006e 0xf4c1b38baa80c3)) (q (w 0x13d4030808c80f7 0xb4c3488ac7006e 0x184607801a80c3 0x309c00580a48037) (w 0x54c038885680c3 0x2eac1e983b1060e 0x9ec3fd4071899e 0x23630184fd0103))) (q (q (w 0xbc1a081770ed5 0xec4183881713b6 0x3a40468bab00e2 0x23544fb80f311a6) (w 0xb4c267801b184e 0x1c03f85950d16 0x273c591402f80c2 0x42038c3970e5e)) (q (w 0x12c4072408d984e 0x103402c80211586 0x2eac1e9808306ce 0xdc27780f30012) (w 0x133c613802f0d22 0x1fc2ca868b05a6 0x32a010c061000e 0xd043e8899f13a2))))) (q (q (q (q (w 0x13f418380050fe6 0x303c41e8bab07a6 0xbbc1a08788805f 0x46c3f980410bea) (w 0x20dc27e80150842 0x21044fc80f3005e 0xb4c61380211066 0x1fc2ca8c0f0b1e)) (q (w 0x56030868b000e 0x2edc2c2800d0099 0x303c42184ef01e6 0x24cc421808d028a) (w 0xb4c613801511ba 0x1c03f8595181e 0x3603b80610d16 0xfc3fd80d700d9))) (q (q (w 0x20200acbab09fa 0x7b405d84fd023e 0x14e40444021984e 0x9401088d301d2) (w 0x20cc00a88cf0c06 0xb4c0118c0f13ee 0x236c030801b0d16 0x235400688e3000e)) (q (w 0xb44fb4015984e 0x5661382d3002a 0x35c02d80170fdd 0xfc1b3800505de) (w 0x13f45d583d3101a 0x1c61388490022 0xffc170401785a6 0x11bc32f89e30fc2)))) (q (q (q (w 0x1402d803108ba 0x2eac1e9803f06ce 0x1c613801109fa 0x8c00a800d0d16) (w 0x1841698691006e 0x262010c01b181e 0x2eac1e9803f000a 0x8c006868b000e)) (q (w 0x1841698691006e 0x1145744005981e 0x244331858f07fe 0x20dc44485330c4e) (w 0xd240108b5b000a 0x184006868b002e 0x6c6078023002a 0x161698691006e))) (q (q (w 0x2eac403803f0091 0x2554421801109fa 0x303c3488037000a 0x1a2c1698c270046) (w 0x1600a8061001a 0x200c01f81230e71 0x1a2c61384fd1756 0x3449c80610036)) (q (w 0x2a5408f8738800f 0x120c27e8bab1006 0x1f441e80070012 0x24e405b8037181e) (w 0x1a2c1698c27000a 0x54030800d0036 0x18c030400580ee 0x16002800785a6)))))) (q (q (q (q (q (w 0x20c400880cf0289 0x22d4030800505a6 0x3660788bf184e 0x126c1838bab0d19) (w 0x17f402782c3058a 0x10c0068022802b 0x5c4550400d800a 0x184002800d0046)) (q (w 0x81c603401780ee 0x11ec565401b8762 0x21c01c402194be 0x1a2c006802d00ea) (w 0x8c00b82d3184e 0x160038061000a 0x288a003c115111d 0x155c0e481dd03ae))) (q (q (w 0x170c003804b0bfe 0x365f9882e800f 0x5e613800b000a 0x2a3c1024023981e) (w 0x542ca8917001e 0xc2007c023019a 0x177c2378c1507b6 0x16c30083e70faa)) (q (w 0x33400a8595001e 0x229445688990046 0xc9a007c005105e 0xc45183230eda) (w 0x20bc45280cd122e 0x226400788b30692 0x2fcc0028c271136 0x14014400f981e)))) (q (q (q (w 0x15a016cbf3004b 0x19ac428402f876a 0xbc4ca83d712b6 0x246433a402f8096) (w 0x2774409836f0cce 0x14cc29d80410c7e 0x17c401788a30d5e 0x14452889900f6)) (q (w 0x584316402f899e 0x1f5413c807105d2 0x309c44d802f0c02 0xb400e88a5115a) (w 0xbe0028023001e 0x164c1ff8ba70e3d 0x89c40985570a52 0x414256858f0532))) (q (q (w 0xc61d9850f094e 0x309c3ea846f01f5 0x6201bc005115a 0x17c408e88a30062) (w 0xd2401b860100f6 0x309c44d802f1166 0x22ac45288ad1132 0x8c007802d003a)) (q (w 0x2fcc00287a1000a 0x6600280d8801f 0x3e00280d9001d 0x200ecbf300be) (w 0x21402a805303ea 0x303c002800f003a 0x10d403281ca803b 0x279c1a6875f0a12))))) (q (q (q (q (w 0x192017c505038e 0xac3ea88a3183e 0x9401788b300ba 0x2c09084f50be2) (w 0x3c02a8813105e 0x22ac44c8c271136 0x2fcc6078005003a 0x11a007c00501b2)) (q (w 0xcc4518c1501b6 0x226c45280251756 0x1bc56988b31132 0x3c613882f0016) (w 0x2c0378aa1000a 0x140078c27105e 0x1e0c00f401d981e 0x1401484bd00ce))) (q (q (w 0x2c3d0401d803a 0x760028c27003a 0x1ed429780030041 0x54459805d023e) (w 0x2c01387d513f6 0x2264613889b001e 0x7400285951156 0x27200ac0050f42)) (q (w 0x117417487f701b6 0x22c316801b182a 0x213c44c889b099e 0x187c3cc8025114e) (w 0x2c06780870b42 0x3c6138005105e 0x1c409401b802a 0x27c2df88a30a96)))) (q (q (q (w 0x226c007801b1166 0x9400a801d1132 0x309c002882f0016 0x2f8c2848078800f) (w 0x170404580c1073e 0x229423f805509fe 0x2c3cc8087000e 0x3c30f8c27105e)) (q (w 0x542d0801d000a 0x3645f98c0f004a 0x440094007800a 0x226c41788a50012) (w 0x2fcc0038005184e 0x2a004cc0f016a 0x14613882f00d2 0x303c005cbf30012))) (q (q (w 0x17a420a8aa0801f 0x12f40338001017e 0x56c028815c8003 0xcac36b81d30142) (w 0xbd4374871d03c2 0x87c11086f105f2 0x1fdc2c88af9022e 0xc01e85f1128a)) (q (w 0x226c1a388a7109e 0x1544098121184e 0xe00287d51132 0xd460e82c50135) (w 0x1ac4a289e7060e 0x22cc267856d0a0a 0x100427a85f10056 0x445580031146))))))))) (q (q (q (w 0x48404787d5004a 0x227c4178813068e 0x309c44d889900aa 0x240118007000a) (w 0x59a000cbf3001e 0x646078001000a 0x14613896c8003 0x309c00882d48007)) (q (w 0x2c0018007000a 0x2b415f80548007 0x309c03981db0396 0x142411685c3000a) (w 0x2a8438d843f0076 0x5c00084ff0916 0x340058003005a 0x222c6078019000a))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h95 h97 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3930,(R u1 Z12 1),(R u1 Z12 1)⟩,Z970,Z1866,Z2778⟩,⟨⟨Z346,(R Z4020 u23 23),Z346,Z346⟩,Z1217,Z2046,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z558,Z4109,Z558,Z558⟩,Z1423,(R u108 Z2262 108),Z3493⟩,⟨Z751,(R u127 (R u95 Z1594 95) 127),(R (R Z2459 u47 47) u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3955,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,Z1898,Z2871⟩,⟨⟨(R u1 Z414 1),Z4039,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1259,Z2088,(R u108 Z3113 108)⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,Z1445,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z787,(R u95 Z1640 95),Z2594,Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3976,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R u59 Z2914 59)⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,(R u18 Z1308 18),(R u34 Z2125 34),Z3318⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,Z1500,Z2337,Z3651⟩,⟨Z818,Z1764,Z2671,Z3874⟩⟩,⟨⟨⟨Z307,Z3999,Z307,Z307⟩,Z1161,Z2016,Z2972⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,(R u95 Z1378 95),(R u59 Z2190 59),Z3437⟩,⟨Z700,Z1535,Z2368,Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2724 u55 55) u61 61),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),Z1874,Z2783⟩,⟨⟨Z372,(R Z4025 u23 23),Z372,Z372⟩,Z1224,Z2053,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z568,Z4113,Z568,Z568⟩,Z1428,(R u108 Z2268 108),Z3521⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1599 95) 127),(R u108 Z2474 108),Z3801⟩⟩,⟨⟨⟨Z150,Z3960,Z150,Z150⟩,Z1058,Z1905,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4044,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,Z2097,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z628,Z4131,Z628,Z628⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2630,Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3980,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),Z1959,(R u59 Z2928 59)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R u82 Z1323 82),(R u34 Z2137 34),Z3325⟩,⟨⟨Z659,Z4157,Z659,Z659⟩,Z1504,Z2343,Z3670⟩,⟨Z823,Z1778,Z2681,Z3879⟩⟩,⟨⟨⟨Z328,Z4007,Z328,Z328⟩,(R u95 Z1169 95),Z2021,Z2992⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,Z1394,(R u108 Z2205 108),Z3452⟩,⟨Z718,Z1540,Z2374,Z3756⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3943 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),Z1881,Z2793⟩,⟨⟨Z400,(R Z4030 u23 23),Z400,Z400⟩,Z1228,Z2057,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z590 u44 44),Z4118,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1433,(R u108 Z2273 108),Z3555⟩,⟨Z779,(R (R Z1628 u31 31) u64 64),Z2512,Z3809⟩⟩,⟨⟨⟨Z185,Z3965,Z185,Z185⟩,Z1069,(R u98 Z1932 98),Z2904⟩,⟨⟨(R u65 Z440 65),Z4048,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1286,Z2106,Z3221⟩,⟨⟨Z633,Z4136,Z633,Z633⟩,(R u95 Z1474 95),(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z796,(R u98 Z1735 98),(R Z2644 u123 123),Z3854⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3984,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1115 82),(R (R Z1983 u47 47) u55 55),Z2958⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,(R u82 Z1332 82),(R u108 (R u98 Z2154 98) 108),Z3337⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,Z1512,Z2358,Z3688⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,Z2691,Z3897⟩⟩,⟨⟨⟨Z333,Z4012,Z333,Z333⟩,Z1196,Z2033,Z2998⟩,⟨⟨Z545,Z4097,Z545,Z545⟩,Z1401,(R u108 Z2253 108),Z3462⟩,⟨Z722,Z1546,Z2378,Z3761⟩,⟨Z952,(R u108 (R u98 Z1827 98) 108),(R Z2751 u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),Z1888,(R Z2802 u114 114)⟩,⟨⟨Z404,Z4034,Z404,Z404⟩,Z1235,Z2064,(R u59 Z3075 59)⟩,⟨⟨(R u108 Z610 108),Z4122,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1440,Z2294,Z3582⟩,⟨Z783,(R u95 Z1633 95),(R u34 (R u18 Z2551 18) 34),Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3970,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4053,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z639,Z4140,Z639,Z639⟩,Z1479,Z2332,Z3635⟩,⟨Z812,Z1746,Z2653,Z3861⟩⟩,⟨⟨⟨Z293,Z3995,Z293,Z293⟩,Z1156,(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123)⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,(R u59 Z1357 59),(R u98 Z2163 98),Z3417⟩,⟨⟨Z690,Z4167,Z690,Z690⟩,Z1530,Z2363,Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,Z2700,Z3903⟩⟩,⟨⟨⟨Z341,Z4016,Z341,Z341⟩,Z1202,Z2042,(R Z3015 u114 114)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,Z1411,(R u108 Z2257 108),Z3467⟩,⟨Z735,(R u127 (R u95 Z1586 95) 127),Z2435,Z3765⟩,⟨Z963,(R u98 Z1837 98),Z2757,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3931,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z1867,Z2779⟩,⟨⟨Z347,(R Z4022 u23 23),Z347,Z347⟩,Z1218,Z2047,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z559,Z4110,Z559,Z559⟩,Z1424,(R u108 Z2265 108),Z3495⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1595 95) 127),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1044 u23 23),(R Z1900 u97 97),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1265,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,Z1447,Z2307,Z3596⟩,⟨Z788,Z1644,(R u59 Z2596 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3977,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R u59 Z2915 59)⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,(R u82 Z1316 82),(R u34 Z2126 34),Z3319⟩,⟨⟨Z653,Z4154,Z653,Z653⟩,Z1501,Z2338,Z3652⟩,⟨Z819,Z1765,Z2678,Z3875⟩⟩,⟨⟨⟨Z309,Z4000,Z309,Z309⟩,(R u95 Z1163 95),Z2017,Z2977⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,(R u95 Z1379 95),(R (R Z2192 u44 44) u47 47),Z3439⟩,⟨Z701,Z1536,Z2369,Z3738⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z1875,Z2787⟩,⟨⟨Z383,(R Z4026 u23 23),Z383,Z383⟩,Z1225,Z2054,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,Z1429,(R u108 Z2269 108),Z3524⟩,⟨(R Z772 u111 111),(R u95 Z1600 95),(R u108 Z2479 108),Z3803⟩⟩,⟨⟨⟨Z161,Z3962,Z161,Z161⟩,Z1059,(R u34 Z1916 34),Z2897⟩,⟨⟨(R u1 Z424 1),Z4045,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,Z2100,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z630,Z4132,Z630,Z630⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3616⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),Z2636,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3981 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),Z1962,Z2946⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,(R u82 Z1325 82),(R u108 (R u98 Z2145 98) 108),Z3327⟩,⟨⟨Z660,Z4158,Z660,Z660⟩,Z1507,Z2345,Z3680⟩,⟨Z824,Z1779,Z2682,Z3881⟩⟩,⟨⟨⟨Z330,Z4009,Z330,Z330⟩,(R u95 Z1172 95),Z2025,Z2994⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,Z1395,(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨Z719,Z1541,Z2375,Z3758⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3944,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),Z1882,Z2794⟩,⟨⟨Z401,(R Z4031 u23 23),Z401,Z401⟩,Z1229,Z2059,(R u59 Z3042 59)⟩,⟨⟨Z593,Z4119,Z593,Z593⟩,Z1436,(R u108 Z2275 108),Z3560⟩,⟨Z780,(R (R Z1629 u31 31) u64 64),Z2525,Z3810⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3966,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2109,Z3222⟩,⟨⟨Z634,Z4137,Z634,Z634⟩,(R u95 Z1475 95),Z2329,Z3620⟩,⟨Z797,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3855⟩⟩,⟨⟨⟨Z275,Z3985,Z275,Z275⟩,(R u82 Z1119 82),(R (R Z1984 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z513,Z4069,Z513,Z513⟩,Z1341,(R u108 (R u98 Z2157 98) 108),Z3339⟩,⟨⟨Z670,Z4163,Z670,Z670⟩,Z1513,Z2359,Z3694⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,(R Z2696 u114 114),(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z334,Z4013,Z334,Z334⟩,Z1197,Z2039,Z3001⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,Z1404,(R u108 Z2254 108),Z3463⟩,⟨Z723,Z1547,Z2379,Z3762⟩,⟨Z953,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3950,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),Z1892,(R Z2804 u114 114)⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,Z1236,Z2070,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u108 Z611 108),Z4123,(R u108 Z611 108),(R u108 Z611 108)⟩,Z1441,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z784,(R u95 Z1634 95),(R u34 (R u18 Z2557 18) 34),Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3971,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z645,Z4141,Z645,Z645⟩,(R u95 Z1484 95),Z2333,Z3639⟩,⟨Z813,Z1751,Z2664,Z3866⟩⟩,⟨⟨⟨Z300,Z3996,Z300,Z300⟩,(R u95 Z1157 95),(R (R Z2010 u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,(R Z1362 u31 31),Z2170,Z3424⟩,⟨Z692,Z1532,Z2364,Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u97 97),Z2710,Z3904⟩⟩,⟨⟨⟨Z342,(R Z4017 u23 23),Z342,Z342⟩,Z1212,Z2043,(R Z3016 u114 114)⟩,⟨⟨Z554,Z4105,Z554,Z554⟩,Z1412,(R u108 Z2258 108),Z3488⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),Z2450,Z3767⟩,⟨Z964,(R u108 (R u98 Z1839 98) 108),Z2762,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3934,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),Z1868,Z2781⟩,⟨⟨Z352,(R Z4023 u23 23),Z352,Z352⟩,Z1222,Z2051,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z564,Z4111,Z564,Z564⟩,Z1426,(R u108 Z2266 108),Z3496⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1597 95) 127),(R (R Z2461 u44 44) u64 64),Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),(R Z1901 u97 97),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4041,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,Z2093,Z3177⟩,⟨⟨Z624,Z4129,Z624,Z624⟩,Z1453,Z2311,Z3613⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R u59 Z2608 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3978,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),Z1955,(R u59 Z2916 59)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,(R u82 Z1319 82),(R u34 Z2134 34),Z3321⟩,⟨⟨Z654,Z4155,Z654,Z654⟩,Z1502,Z2339,Z3654⟩,⟨Z821,Z1770,Z2679,Z3877⟩⟩,⟨⟨⟨Z315,Z4005,Z315,Z315⟩,(R u95 Z1166 95),Z2019,Z2978⟩,⟨⟨Z536,Z4079,Z536,Z536⟩,(R u95 Z1384 95),(R u108 Z2198 108),Z3445⟩,⟨Z702,Z1538,Z2370,Z3739⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2732,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z1877,Z2788⟩,⟨⟨Z395,(R Z4028 u23 23),Z395,Z395⟩,Z1226,Z2055,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R Z587 u44 44),Z4115,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1430,(R u108 Z2270 108),Z3525⟩,⟨Z777,Z1606,(R (R Z2485 u111 111) u128 128),Z3806⟩⟩,⟨⟨⟨Z172,(R Z3963 u23 23),Z172,Z172⟩,Z1064,(R u34 Z1923 34),Z2898⟩,⟨⟨(R u1 Z426 1),Z4046,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,Z2102,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z631,Z4133,Z631,Z631⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3617⟩,⟨Z794,(R u34 Z1720 34),(R (R Z2641 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3982 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R (R Z1979 u47 47) u55 55),Z2947⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,(R u82 Z1328 82),(R u98 Z2148 98),Z3328⟩,⟨⟨Z663,Z4160,Z663,Z663⟩,Z1509,Z2356,Z3682⟩,⟨Z826,Z1780,Z2683,Z3895⟩⟩,⟨⟨⟨Z331,Z4010,Z331,Z331⟩,(R Z1178 u119 119),Z2028,Z2995⟩,⟨⟨Z543,Z4091,Z543,Z543⟩,Z1399,(R u108 Z2250 108),Z3458⟩,⟨Z720,Z1542,Z2376,Z3759⟩,⟨Z917,(R Z1824 u44 44),(R Z2749 u119 119),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),Z1886,Z2795⟩,⟨⟨Z402,(R Z4032 u23 23),Z402,Z402⟩,Z1230,Z2060,Z3071⟩,⟨⟨(R u108 Z601 108),Z4120,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1437,Z2276,Z3561⟩,⟨Z781,(R (R Z1630 u31 31) u64 64),(R (R Z2537 u97 97) u114 114),Z3813⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3967,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z637,Z4138,Z637,Z637⟩,(R u95 Z1476 95),Z2330,Z3632⟩,⟨Z805,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3857⟩⟩,⟨⟨⟨Z287,Z3987,Z287,Z287⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,(R u59 Z1345 59),(R u108 (R u98 Z2158 98) 108),Z3341⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,Z1515,Z2361,Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),Z1790,(R Z2697 u114 114),Z3901⟩⟩,⟨⟨⟨Z335,Z4014,Z335,Z335⟩,Z1199,Z2040,Z3003⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,Z1406,(R u108 Z2255 108),Z3464⟩,⟨Z724,Z1548,Z2380,Z3763⟩,⟨Z961,(R u98 Z1829 98),Z2753,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z1893,(R Z2805 u114 114)⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,Z1248,Z2077,(R u108 Z3111 108)⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,Z1442,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z785,(R u95 Z1635 95),(R u34 (R u18 Z2560 18) 34),Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3972,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4055,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),Z2117,(R Z3229 u128 128)⟩,⟨⟨Z646,Z4145,Z646,Z646⟩,(R u95 Z1485 95),Z2335,Z3641⟩,⟨Z814,Z1752,Z2665,Z3868⟩⟩,⟨⟨⟨Z302,Z3997,Z302,Z302⟩,Z1158,Z2011,Z2965⟩,⟨⟨Z524,Z4075,Z524,Z524⟩,(R u95 Z1368 95),(R u59 Z2184 59),Z3432⟩,⟨Z694,Z1533,Z2365,Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z344,(R Z4018 u23 23),Z344,Z344⟩,Z1215,Z2044,(R Z3017 u114 114)⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,Z1413,(R u108 Z2259 108),Z3489⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3771⟩,⟨Z966,(R u108 (R u98 Z1840 98) 108),Z2767,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),Z1872,Z2782⟩,⟨⟨Z353,(R Z4024 u23 23),Z353,Z353⟩,Z1223,Z2052,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,Z1427,(R u108 Z2267 108),Z3517⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1598 95) 127),(R u108 Z2472 108),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R Z1903 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4042,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1271,Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z626,Z4130,Z626,Z626⟩,Z1455,Z2320,Z3614⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2623,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3979,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1095 18),Z1958,(R u59 Z2926 59)⟩,⟨⟨(R Z484 u2 2),Z4061,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1322 82),(R u34 Z2135 34),Z3323⟩,⟨⟨Z657,Z4156,Z657,Z657⟩,Z1503,Z2341,Z3661⟩,⟨Z822,Z1777,Z2680,Z3878⟩⟩,⟨⟨⟨Z318,Z4006,Z318,Z318⟩,Z1167,Z2020,Z2989⟩,⟨⟨Z539,Z4081,Z539,Z539⟩,(R Z1391 u123 123),(R u108 Z2200 108),Z3451⟩,⟨Z705,Z1539,Z2371,Z3741⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),Z2736,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z1880,Z2789⟩,⟨⟨Z399,(R Z4029 u23 23),Z399,Z399⟩,Z1227,Z2056,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R Z588 u44 44),Z4116,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1432,(R u108 Z2271 108),Z3553⟩,⟨Z778,Z1620,Z2488,Z3808⟩⟩,⟨⟨⟨Z184,Z3964,Z184,Z184⟩,Z1065,(R u34 Z1924 34),Z2901⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,Z2103,Z3220⟩,⟨⟨Z632,Z4135,Z632,Z632⟩,(R (R Z1473 u31 31) u61 61),(R Z2327 u125 125),Z3618⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3852⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3983,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R (R Z1982 u47 47) u55 55),Z2948⟩,⟨⟨(R Z509 u66 66),Z4067,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1331 82),(R u98 Z2151 98),Z3335⟩,⟨⟨Z664,Z4161,Z664,Z664⟩,Z1510,Z2357,Z3684⟩,⟨Z828,Z1781,Z2690,Z3896⟩⟩,⟨⟨⟨Z332,Z4011,Z332,Z332⟩,Z1182,Z2031,Z2997⟩,⟨⟨Z544,Z4095,Z544,Z544⟩,Z1400,(R u108 Z2252 108),Z3460⟩,⟨Z721,Z1545,Z2377,Z3760⟩,⟨Z950,(R u98 Z1826 98),(R (R Z2750 u119 119) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3946,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),Z1887,Z2799⟩,⟨⟨Z403,(R Z4033 u23 23),Z403,Z403⟩,Z1234,Z2063,(R u59 Z3073 59)⟩,⟨⟨(R u108 Z607 108),Z4121,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1438,Z2283,Z3572⟩,⟨Z782,(R (R Z1631 u31 31) u64 64),(R (R Z2539 u97 97) u114 114),Z3814⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3969,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1076,(R u98 Z1938 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z638,Z4139,Z638,Z638⟩,Z1478,Z2331,Z3633⟩,⟨Z807,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3860⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,(R u82 Z1121 82),(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,(R u59 Z1351 59),(R u98 Z2160 98),Z3378⟩,⟨⟨Z677,Z4165,Z677,Z677⟩,Z1516,Z2362,Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,(R Z2699 u114 114),Z3902⟩⟩,⟨⟨⟨Z336,Z4015,Z336,Z336⟩,Z1200,Z2041,Z3004⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,Z1407,(R u108 Z2256 108),Z3465⟩,⟨Z726,(R u127 (R u95 Z1583 95) 127),Z2381,Z3764⟩,⟨Z962,(R u108 (R u98 Z1836 98) 108),Z2755,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,Z1894,Z2859⟩,⟨⟨(R u1 Z411 1),Z4038,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,Z2083,Z3112⟩,⟨⟨Z618,Z4125,Z618,Z618⟩,Z1443,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z786,(R u95 Z1637 95),(R u34 (R u18 Z2561 18) 34),Z3827⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3975,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z2912⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,(R u18 Z1306 18),(R u34 Z2122 34),Z3317⟩,⟨⟨Z648,Z4147,Z648,Z648⟩,(R u95 Z1487 95),Z2336,Z3644⟩,⟨Z816,Z1753,Z2666,Z3873⟩⟩,⟨⟨⟨Z305,Z3998,Z305,Z305⟩,(R u95 Z1160 95),Z2013,Z2966⟩,⟨⟨Z525,Z4076,Z525,Z525⟩,(R u95 Z1372 95),(R u59 Z2186 59),Z3434⟩,⟨Z695,Z1534,Z2367,Z3733⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z345,(R Z4019 u23 23),Z345,Z345⟩,Z1216,Z2045,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,Z1418,(R u108 Z2261 108),Z3491⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3773⟩,⟨Z967,Z1852,Z2768,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
