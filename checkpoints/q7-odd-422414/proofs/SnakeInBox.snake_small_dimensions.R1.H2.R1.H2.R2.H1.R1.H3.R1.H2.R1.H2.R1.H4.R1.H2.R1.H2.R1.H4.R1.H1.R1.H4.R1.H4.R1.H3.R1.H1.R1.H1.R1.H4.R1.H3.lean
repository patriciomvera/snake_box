import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 14430052551) (lf 133053121708086) (lf 17314234378)) (node (lf 50031738740763) (lf 14832803989) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637749897) (lf 1925227) (lf 15637749897) (lf 15637749897)) (node (lf 101717107859607) (lf 8255266875) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 112161730035853) (lf 120410416455883) (lf 126458467762266) (lf 112161730035853)) (node (lf 8117414157133615890572) (lf 5973401625) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 909391) (lf 12685025453) (lf 12685025453)) (node (lf 101717040857256) (lf 549504033107984446) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 114910844559501) (lf 4058707078566841499718) (lf 114910844559501) (lf 114910844559501)) (node (lf 2214830105) (lf 14832853205) (lf 2214830105) (lf 2214830105)) (node (lf 3288719377) (lf 134706483716275) (lf 3288719377) (lf 3288719377)) (node (lf 103366643761306) (lf 126453501706256) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12282175639) (lf 1728595) (lf 12282175639) (lf 12282175639)) (node (lf 100617059377319) (lf 194621209395299) (lf 100617059377319) (lf 100617059377319)) (node (lf 133603213631667) (lf 974903) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228243487) (lf 119857371365406) (lf 4228243487) (lf 4228243487)))) (node (node (node (lf 1237135) (lf 15503843527) (lf 1523770) (lf 1237135)) (node (lf 120409073901723) (lf 4353854988144777674774) (lf 120409073901723) (lf 120409073901723)) (node (lf 58827831894059) (lf 130307900137643) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 2007229) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 43433863553039) (lf 119860593524939) (lf 1982578) (lf 43433863553039)) (node (lf 3468267126628559273998) (lf 119311240331416) (lf 3468267126628559273998) (lf 3468267126628559273998)) (node (lf 8707709976289488486540) (lf 7449960495) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531963) (lf 3309875) (lf 1531963) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 936862535504150670) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 88521357631633) (lf 14832853149) (lf 88521357631633) (lf 88521357631633)) (node (lf 97318524526737) (lf 134156727894194) (lf 97318524526737) (lf 97318524526737)) (node (lf 4094124061) (lf 102264782405656) (lf 4094124061) (lf 4094124061))) (node (node (lf 14429708439) (lf 133605361377491) (lf 14429708439) (lf 14429708439)) (node (lf 127005875314855) (lf 16242262243) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416622771) (lf 7986798679) (lf 12416622771) (lf 12416622771)) (node (lf 34088618950688) (lf 100067235512366) (lf 34088618950688) (lf 34088618950688)))) (node (node (node (lf 1630359) (lf 14564335817) (lf 119860592590926) (lf 1630359)) (node (lf 119859250970779) (lf 118211661586583) (lf 119859250970779) (lf 119859250970779)) (node (lf 129205167055019) (lf 129758144315562) (lf 129205167055019) (lf 129205167055019)) (node (lf 3825655833) (lf 1007735) (lf 3825655833) (lf 3825655833))) (node (node (lf 11745239183) (lf 14832738507) (lf 11745239183) (lf 11745239183)) (node (lf 87971601793166) (lf 121510733439131) (lf 87971601793166) (lf 87971601793166)) (node (lf 4058562945784431820814) (lf 60480388137040) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 2287666513556575436826) (lf 3309923) (lf 2287666513556575436826) (lf 2287666513556575436826))) (node (node (lf 117108525703317) (lf 1712209) (lf 117108525703317) (lf 117108525703317)) (node (lf 88521156264080) (lf 6376087639) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318457376912) (lf 7852679253) (lf 97318457376912) (lf 97318457376912)) (node (lf 12684992669) (lf 128653061865496) (lf 12684992669) (lf 12684992669))) (node (node (lf 119309428007061) (lf 133055538446547) (lf 119309428007061) (lf 119309428007061)) (node (lf 15503581351) (lf 127558852821190) (lf 15503581351) (lf 15503581351)) (node (lf 12685090997) (lf 64878971519032) (lf 12685090997) (lf 12685090997)) (node (lf 1745101) (lf 128654538260526) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11342651529) (lf 15638012041) (lf 1753174) (lf 11342651529)) (node (lf 121506572230797) (lf 118211594469526) (lf 121506572230797) (lf 121506572230797)) (node (lf 11879686315) (lf 15906726061) (lf 11879686315) (lf 11879686315)) (node (lf 466969) (lf 974943) (lf 466969) (lf 466969))) (node (node (lf 13892837519) (lf 15906513101) (lf 13892837519) (lf 13892837519)) (node (lf 2214846493) (lf 120960977617050) (lf 2214846493) (lf 2214846493)) (node (lf 96768768688270) (lf 1990771) (lf 96768768688270) (lf 96768768688270)) (node (lf 103916399583387) (lf 102264245534736) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 47832447049751) (lf 5436416017) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482925) (lf 6376054815) (lf 1482925) (lf 1482925)) (node (lf 11289920813158069854226) (lf 134706416484532) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 516127) (lf 100066161770526) (lf 516127) (lf 516127))) (node (node (lf 7969822190145161576584) (lf 14295916693) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 1908841) (lf 15637749927) (lf 15637749927)) (node (lf 4353710855362368127014) (lf 8255332459) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 118211393167559) (lf 119858981978166) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 1171593) (lf 15503794375) (lf 113262180548666) (lf 1171593)) (node (lf 102815008792731) (lf 1761367) (lf 102815008792731) (lf 102815008792731)) (node (lf 8560118009301034123400) (lf 67627280851019) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100617327796375) (lf 8255135803) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1171471) (lf 129206509478091) (lf 128657491050586) (lf 1171471)) (node (lf 1302559) (lf 119311441764505) (lf 1302559) (lf 1302559)) (node (lf 11879686285) (lf 909359) (lf 11879686285) (lf 11879686285)) (node (lf 101717040857240) (lf 3293443) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 114910844690577) (lf 4058707078566841499662) (lf 114910844690577) (lf 114910844690577)) (node (lf 2214830097) (lf 121510733455517) (lf 2214830097) (lf 2214830097)) (node (lf 401455) (lf 134706483585203) (lf 401455) (lf 401455)) (node (lf 102816283967642) (lf 85772107743256) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14429659287) (lf 120410953392339) (lf 14429659287) (lf 14429659287)) (node (lf 11745435815) (lf 133606435250403) (lf 11745435815) (lf 11745435815)) (node (lf 102266796671155) (lf 7986896999) (lf 102266796671155) (lf 102266796671155)) (node (lf 34088887451696) (lf 1294366) (lf 34088887451696) (lf 34088887451696)))) (node (node (node (lf 1368207) (lf 15503909063) (lf 126456320278586) (lf 1368207)) (node (lf 102265185861787) (lf 119311441748167) (lf 102265185861787) (lf 102265185861787)) (node (lf 102816082665643) (lf 129207851638955) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 1941725) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 25840603750411) (lf 128656686547147) (lf 128658296356966) (lf 25840603750411)) (node (lf 88521357615255) (lf 4501428942933745877018) (lf 88521357615255) (lf 88521357615255)) (node (lf 1433647) (lf 7449927759) (lf 1433647) (lf 1433647)) (node (lf 67624059232299) (lf 3293509) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 7674638256168252833928) (lf 114363102478478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 88521357598865) (lf 14832803997) (lf 88521357598865) (lf 88521357598865)) (node (lf 97318524493969) (lf 134156727763122) (lf 97318524493969) (lf 97318524493969)) (node (lf 12685107381) (lf 113259898847256) (lf 12685107381) (lf 12685107381))) (node (node (lf 118209782210711) (lf 119861130461395) (lf 118209782210711) (lf 118209782210711)) (node (lf 15503532199) (lf 1892455) (lf 15503532199) (lf 15503532199)) (node (lf 12685058227) (lf 7986798647) (lf 12685058227) (lf 12685058227)) (node (lf 178126521466952) (lf 102266258800686) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1630375) (lf 15638077641) (lf 1687630) (lf 1630375)) (node (lf 121506840682651) (lf 118761685926086) (lf 121506840682651) (lf 121506840682651)) (node (lf 102266259734699) (lf 129207784521898) (lf 102266259734699) (lf 102266259734699)) (node (lf 466999) (lf 1007727) (lf 466999) (lf 466999))) (node (node (lf 13892722831) (lf 15906480331) (lf 13892722831) (lf 13892722831)) (node (lf 87971601760398) (lf 121510733373595) (lf 87971601760398) (lf 87971601760398)) (node (lf 97318524510375) (lf 60480388137008) (lf 97318524510375) (lf 97318524510375)) (node (lf 4501284810151336230938) (lf 85771570872336) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 116560313417877) (lf 5436465229) (lf 116560313417877) (lf 116560313417877)) (node (lf 160532187676712) (lf 6376087631) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318323159184) (lf 7852679221) (lf 97318323159184) (lf 97318323159184)) (node (lf 516155) (lf 86871887822876) (lf 516155) (lf 516155))) (node (node (lf 119309428072601) (lf 14564368595) (lf 119309428072601) (lf 119309428072601)) (node (lf 15503646887) (lf 127558852821158) (lf 15503646887) (lf 15503646887)) (node (lf 12416622741) (lf 64878971387960) (lf 12416622741) (lf 12416622741)) (node (lf 14228750536) (lf 102266795671606) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 92919001391241) (lf 8560262142083443769480) (lf 126458199326806) (lf 92919001391241)) (node (lf 8117414157133615939732) (lf 1777753) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992683) (lf 130307833036972) (lf 12684992683) (lf 12684992683)) (node (lf 3825541145) (lf 974911) (lf 3825541145) (lf 3825541145))) (node (node (lf 13892968591) (lf 14027432077) (lf 13892968591) (lf 13892968591)) (node (lf 18144022437905) (lf 120960977551514) (lf 18144022437905) (lf 18144022437905)) (node (lf 96768768655502) (lf 67627817787491) (lf 96768768655502) (lf 96768768655502)) (node (lf 102816351084699) (lf 113259361976336) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10671562903) (lf 114912858316945) (lf 10671562903) (lf 10671562903)) (node (lf 12081004712) (lf 6375989279) (lf 12081004712) (lf 12081004712)) (node (lf 102816619602099) (lf 974963) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228341791) (lf 102265185058846) (lf 4228341791) (lf 4228341791))) (node (node (lf 7969822190145161560200) (lf 14832836821) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416589993) (lf 860263) (lf 12416589993) (lf 12416589993)) (node (lf 4353710855362368126998) (lf 8255332443) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 127007486189767) (lf 1490998) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1237129) (lf 127008023109831) (lf 117660227125306) (lf 1237129)) (node (lf 120407194837147) (lf 4353854988144777773126) (lf 120407194837147) (lf 120407194837147)) (node (lf 1400875) (lf 4501501008774590709802) (lf 1400875) (lf 1400875)) (node (lf 828762948696850582) (lf 2007277) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 25840603766799) (lf 129207314784459) (lf 1884262) (lf 25840603766799)) (node (lf 3468267126628559306774) (lf 119311441666201) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 15906250925) (lf 7449960551) (lf 15906250925) (lf 15906250925)) (node (lf 101717040758936) (lf 3350935) (lf 101717040758936) (lf 101717040758936))) (node (node (lf 6493974569610265067656) (lf 4058707078566841466894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 2214797329) (lf 14832853197) (lf 2214797329) (lf 2214797329)) (node (lf 3288719377) (lf 133605898215603) (lf 3288719377) (lf 3288719377)) (node (lf 1548349) (lf 86871619387416) (lf 1548349) (lf 1548349))) (node (node (lf 118209782161559) (lf 133605092925651) (lf 118209782161559) (lf 118209782161559)) (node (lf 127005338443943) (lf 15705358563) (lf 127005338443943) (lf 127005338443943)) (node (lf 133053122248883) (lf 7986896983) (lf 133053122248883) (lf 133053122248883)) (node (lf 34088887451680) (lf 126454441230366) (lf 34088887451680) (lf 34088887451680)))) (node (node (node (lf 1630351) (lf 14027399367) (lf 128655343566906) (lf 1630351)) (node (lf 119857371906203) (lf 119311441748119) (lf 119857371906203) (lf 119857371906203)) (node (lf 129204361732267) (lf 129758144512202) (lf 129204361732267) (lf 129204361732267)) (node (lf 100617260679318) (lf 1941693) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 43433863667727) (lf 128657491853515) (lf 133056342933606) (lf 43433863667727)) (node (lf 88521357582479) (lf 4501428942933745811482) (lf 88521357582479) (lf 88521357582479)) (node (lf 4058562945784431853606) (lf 7449927727) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 67624059232283) (lf 3342661) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 3422740499) (lf 114363102445710) (lf 3422740499) (lf 3422740499)) (node (lf 88521290514584) (lf 14832738461) (lf 88521290514584) (lf 88521290514584)) (node (lf 97318457409704) (lf 133605831098546) (lf 97318457409704) (lf 97318457409704)) (node (lf 12685107373) (lf 119856968712216) (lf 12685107373) (lf 12685107373))) (node (node (lf 14429905047) (lf 133055269994707) (lf 14429905047) (lf 14429905047)) (node (lf 12282355879) (lf 4353927054535982596166) (lf 12282355879) (lf 12282355879)) (node (lf 12148170901) (lf 7986667575) (lf 12148170901) (lf 12148170901)) (node (lf 1679561) (lf 1425454) (lf 1679561) (lf 1679561)))) (node (node (node (lf 891803995751956616) (lf 15638143177) (lf 126457662455886) (lf 891803995751956616)) (node (lf 103914386186389) (lf 118761685926038) (lf 103914386186389) (lf 103914386186389)) (node (lf 128654538801323) (lf 1941613) (lf 128654538801323) (lf 128654538801323)) (node (lf 3825655833) (lf 1007711) (lf 3825655833) (lf 3825655833))) (node (node (lf 113811198713999) (lf 13758980237) (lf 113811198713999) (lf 113811198713999)) (node (lf 87421510402190) (lf 120410684874907) (lf 87421510402190) (lf 87421510402190)) (node (lf 792729753094504590) (lf 60480387940400) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 4501284809600976371738) (lf 86871082516496) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 1237015) (lf 5436465169) (lf 1237015) (lf 1237015)) (node (lf 1417385) (lf 6376087583) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 16443662549) (lf 1466419) (lf 1466419)) (node (lf 516151) (lf 1277980) (lf 516151) (lf 516151))) (node (node (lf 6789122479188201341064) (lf 14832804051) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11879653543) (lf 127558852591782) (lf 11879653543) (lf 11879653543)) (node (lf 16443187381) (lf 64878166081592) (lf 16443187381) (lf 16443187381)) (node (lf 1630279) (lf 113261912113206) (lf 1630279) (lf 1630279)))) (node (node (node (lf 95118293082253) (lf 1663051) (lf 133055269191766) (lf 95118293082253)) (node (lf 8117414157133615939724) (lf 5973401685) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11611234445) (lf 909419) (lf 11611234445) (lf 11611234445)) (node (lf 101717107974297) (lf 909407) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 113811198828687) (lf 15906611405) (lf 113811198828687) (lf 113811198828687)) (node (lf 2214846489) (lf 120410617757850) (lf 2214846489) (lf 2214846489)) (node (lf 96218677297294) (lf 4501537041969656250418) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826858) (lf 119856431841296) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 100615985504407) (lf 114912858284177) (lf 100615985504407) (lf 100615985504407)) (node (lf 1368103) (lf 1859683) (lf 1368103) (lf 1368103)) (node (lf 133602945179827) (lf 974951) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228309039) (lf 113260301500446) (lf 4228309039) (lf 4228309039))) (node (node (lf 1269787) (lf 16443449557) (lf 1269787) (lf 1269787)) (node (lf 15637815465) (lf 128108608430249) (lf 15637815465) (lf 15637815465)) (node (lf 4353710855362368028694) (lf 8255332411) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 13893181639) (lf 126456051843126) (lf 13893181639) (lf 13893181639))))) (node (node (node (node (lf 1368201) (lf 14430101703) (lf 119859250413626) (lf 1368201)) (node (lf 120409073885339) (lf 4353854988144777773078) (lf 120409073885339) (lf 120409073885339)) (node (lf 58827026571307) (lf 130307900334283) (lf 58827026571307) (lf 58827026571307)) (node (lf 101167352135846) (lf 2007261) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 43432789811215) (lf 129207314800843) (lf 1917034) (lf 43432789811215)) (node (lf 3468267126628559306766) (lf 119311374647496) (lf 3468267126628559306766) (lf 3468267126628559306766)) (node (lf 15906218125) (lf 7449960527) (lf 15906218125) (lf 15906218125)) (node (lf 101716906541208) (lf 3326245) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 7674566190327676371080) (lf 114363102478534) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 88521357631641) (lf 121510733389981) (lf 88521357631641) (lf 88521357631641)) (node (lf 401425) (lf 134156727894226) (lf 401425) (lf 401425)) (node (lf 4094124085) (lf 100065759117336) (lf 4094124085) (lf 4094124085))) (node (node (lf 12282224791) (lf 133605361361107) (lf 12282224791) (lf 12282224791)) (node (lf 12282306727) (lf 16242229475) (lf 12282306727) (lf 12282306727)) (node (lf 133053390684339) (lf 7986896951) (lf 133053390684339) (lf 133053390684339)) (node (lf 34088887386144) (lf 128653464518686) (lf 34088887386144) (lf 34088887386144)))) (node (node (node (lf 1368215) (lf 14564270279) (lf 117661569302606) (lf 1368215)) (node (lf 119859250954395) (lf 119311441649815) (lf 119859250954395) (lf 119859250954395)) (node (lf 129205167038635) (lf 129758144512170) (lf 129205167038635) (lf 129205167038635)) (node (lf 1515577) (lf 134156258083004) (lf 1515577) (lf 1515577))) (node (node (lf 10671497359) (lf 14027432139) (lf 10671497359) (lf 10671497359)) (node (lf 87971601793174) (lf 121510733439179) (lf 87971601793174) (lf 87971601793174)) (node (lf 4058562945784431853582) (lf 7449731119) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 67623924883483) (lf 3318163) (lf 67623924883483) (lf 67623924883483))) (node (node (lf 99516339658901) (lf 113813011087502) (lf 99516339658901) (lf 99516339658901)) (node (lf 88521290514576) (lf 995415378645057692) (lf 88521290514576) (lf 88521290514576)) (node (lf 97318457409680) (lf 2007157) (lf 97318457409680) (lf 97318457409680)) (node (lf 12685107357) (lf 1245208) (lf 12685107357) (lf 12685107357))) (node (node (lf 963870386419859607) (lf 133055538430163) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 127005875364007) (lf 4353927054535982596134) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443154611) (lf 64878971519064) (lf 16443154611) (lf 16443154611)) (node (lf 1745097) (lf 126455514972206) (lf 1745097) (lf 1745097)))) (node (node (node (lf 10268844169) (lf 14564270217) (lf 128656685744206) (lf 10268844169)) (node (lf 121506572230805) (lf 118761685827734) (lf 121506572230805) (lf 121506572230805)) (node (lf 128655344107691) (lf 15906726093) (lf 128655344107691) (lf 128655344107691)) (node (lf 466997) (lf 1007679) (lf 466997) (lf 466997))) (node (node (lf 11745353871) (lf 14832771277) (lf 11745353871) (lf 11745353871)) (node (lf 1318945) (lf 120960977617098) (lf 1318945) (lf 1318945)) (node (lf 96768768688294) (lf 60480119504944) (lf 96768768688294) (lf 96768768688294)) (node (lf 103916399648939) (lf 100065222246416) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 47832447000599) (lf 5436448785) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482921) (lf 6376054863) (lf 1482921) (lf 1482921)) (node (lf 63225878470707) (lf 16443662517) (lf 63225878470707) (lf 63225878470707)) (node (lf 516143) (lf 95668115193886) (lf 516143) (lf 516143))) (node (node (lf 7969714099905612644488) (lf 16443416787) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416524455) (lf 127008761233574) (lf 12416524455) (lf 12416524455)) (node (lf 1499191) (lf 63778654453816) (lf 1499191) (lf 1499191)) (node (lf 56630687948871) (lf 117659958689846) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 112710479126669) (lf 58829979639883) (lf 1785946) (lf 112710479126669)) (node (lf 8117414155484147122316) (lf 5973401673) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 909415) (lf 15906218155) (lf 15906218155)) (node (lf 101717107875993) (lf 778303) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 114910844559503) (lf 1695823) (lf 114910844559503) (lf 114910844559503)) (node (lf 2214846481) (lf 1810525) (lf 2214846481) (lf 2214846481)) (node (lf 1450033) (lf 134706483716307) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 1179664) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 118208171548823) (lf 114912656949392) (lf 118208171548823) (lf 118208171548823)) (node (lf 56628540203047) (lf 63229100089443) (lf 56628540203047) (lf 56628540203047)) (node (lf 133603213615283) (lf 974935) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228309023) (lf 117658348077086) (lf 4228309023) (lf 4228309023))) (node (node (lf 50031738724379) (lf 16443482325) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637881001) (lf 15638003880) (lf 15637881001) (lf 15637881001)) (node (lf 101717107957911) (lf 8255266907) (lf 101717107957911) (lf 101717107957911)) (node (lf 127008023060679) (lf 128655075131446) (lf 127008023060679) (lf 127008023060679))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10be1df814507d9 0x10c618f83210829 0x92a219c21103e5 0xa5a21ac24f041a) (w 0x7cc0fc843780c6 0xd7417644398446 0x10f621783368877 0xfbe18f832307dd)) (q (w 0x92a21fc2fb0849 0x109201ac03504b6 0x51c0f444418876 0xd740c983708887) (w 0xbdc21283fb087e 0xa5c19f800f00da 0xd3c14d82070526 0x111e10882a8888b))) (q (q (w 0x10fc224c2e305e1 0x2414b444b85f2 0xdda227c24d089b 0x11141a783cf0332) (w 0x18c14c43778896 0x114615281f2888b 0xcfc18682230872 0x10e61aa8385088a)) (q (w 0x111617d835d06dd 0xfa60eb81d507d1 0xe821bbc43906ed 0x76405444398706) (w 0xdde103837688a7 0xbc4109800b0499 0xe8222ac1fb05ee 0x9aa22bc35d063e)))) (q (q (q (w 0x64c0bc445986aa 0xddc20c445b83aa 0x1176004824e86ef 0xbfa22fc227056d) (w 0x9a415b446181f2 0x1196117843288c7 0xddc2134467849a 0x11a612e81f286ef)) (q (w 0xc7c220425b84b6 0xc3416e8425087e 0x8240fe81f30446 0x11061c2835503ea) (w 0x93c126822308d1 0x44409e44698066 0xc32236c0ed08d7 0xcda237c2b7067e))) (q (q (w 0x62c005824d04a2 0x64c1e783fb00c2 0x11141b882a1031e 0x112c212831f028e) (w 0xefc1af8441069e 0x109c1bb844108d2 0x115417f437786aa 0xb8c17882f701f2)) (q (w 0xdde213844106ee 0x101a220c14303d1 0x106a225c37f0702 0x107a22ac35d06be) (w 0x29a168c41905a2 0xd841fb44698102 0x119c127447186be 0xd741b083fc88cf))))) (q (q (q (q (w 0xbd407f818688e7 0xbec21e447581d2 0x107c16a83e2887b 0x11e605f83be88ef) (w 0xfae0eb81d307d5 0x2d223dc0f105e9 0x50c096447d80d6 0x834108829688ff)) (q (w 0x120e0b481628903 0xbca242c27308c9 0x67c03a448781de 0x122e0e981e68913) (w 0x1062228c2a308a1 0xd841fa42d785ae 0x123e077818c891b 0xfea248c2c503e5))) (q (q (w 0xd7c20c44938326 0x125e01e8138892b 0xe9a1efc35f07bd 0xf62069c0d3074a) (w 0xb641f143a583aa 0x126604480b4874f 0xc4224dc111026d 0x7541fd449d8222)) (q (w 0x128601e80b4893f 0x108a251c36107f5 0x108e225840d0706 0xf5a225c0ef05e9) (w 0x14a1ebc1d903ae 0x106204bc281012e 0xb7c2134281874e 0x78409842df8852)))) (q (q (q (w 0xda41b1841c874f 0xc8c18e83f0894b 0x7bc0f8825e87e3 0x12a6104824c894f) (w 0x68e0d280d70345 0x17c0d2c0c7015d 0xfe406f84208957 0x12be103824e895b)) (q (w 0x6fa10dc0ff0435 0x2c2258c16902e2 0xb4c20f44b38112 0x4412644b58826) (w 0x12e608c8116896f 0x79225dc15502f5 0x3740be44bd838a 0xe540ab81b4897f))) (q (q (w 0xc5418744c1873e 0x89c12744c3820a 0xb441138412898b 0xb6c1f144c785ae) (w 0x11dc11384c98826 0x13360ab81788997 0xcd2260c1050981 0x10bc09744cf862a)) (q (w 0xadc160849089a3 0xb5e16b84128583 0xe7c1ce84d107d9 0x134606f81308923) (w 0x134e08d81210271 0xc1226ac0f50271 0x5e226bc39d072a 0xe425a417982aa)))))) (q (q (q (q (q (w 0x12f625e81be89b3 0xcd226dc039049d 0x3c05a44dd885e 0x81412744df8072) (w 0x138e17d837089c3 0x3c272c0130531 0x13a613d81f289cf 0xa5a275c03d0495)) (q (w 0x3640a944ed8026 0x1216242829689df 0x69a278c2070531 0x8c415c44f381aa) (w 0x13de006824a89eb 0x53e0a880d5029d 0xcca0a8c1550385 0xf412744f985f6))) (q (q (w 0xdce1a7837289f7 0xb741a444fd8696 0x14060b0818c89ff 0x10da281c1610385) (w 0x724245443788a2 0x141e1cb81e48a0b 0x292284c227048d 0x13d415e450b872a)) (q (w 0x14360b0834c89eb 0x143e109820d05e9 0x14460b7834306b1 0x292289c089037d) (w 0xab228ac08103b6 0x87c18245178102 0x9e01380a68a33 0x146e0f982630451)))) (q (q (q (w 0x4f228ec2050531 0x13dc12344d589aa 0x147e1ae83a089ef 0xd22290c3170619) (w 0x5541a5452382c2 0x12ee25d834a8a4b 0x292292c34f0a49 0xa22293c1df00b2)) (q (w 0x67c0c5452983ee 0xeb40f5452b81ce 0xbc400982f2875b 0x10ee17d843a8a5b) (w 0xa52297c2fb05d9 0x1172298c2930022 0x62a299c4f1040e 0x62229ac0130022))) (q (q (w 0x62a29bc187001e 0x440c6453981f6 0x3a607482f28a77 0xbda29ec20905ed) (w 0x6d2230c2f108c2 0x5c02341b58102 0x7ae1d581ea8a7f 0x145a1d5c02f0165)) (q (w 0x2405845178706 0x150e0418541815e 0x151601c80670165 0x14c22a3c2290619) (w 0x814149454984f6 0x136626c84768a97 0x14aa28ac2d50a29 0xc7c21e452b80c2))))) (q (q (q (q (w 0x15360ef817a887b 0x2013c2db004d 0x7aa000c3af0746 0x9dc28841eb875e) (w 0xebe11c831a8747 0x149a22dc36108b5 0xb5428b42d985b2 0xa7c14e81ea8a23)) (q (w 0xa761bf83a083d7 0x70c0df811b0229 0xd2413b834c853f 0x145e02c854c84ef) (w 0x93a14ec3270539 0x3cc0c545278412 0x153e07f82fe8a9b 0x13fa2a8c3610741))) (q (q (w 0x82c14c44ff82aa 0xaae03f82aa8aa7 0x2c22aac3210661 0x1a405945578072) (w 0x79e0e481e68ab3 0xa622adc1f50531 0xb340f9455d801a 0x9bc14942cb8596)) (q (w 0x158602f82968abf 0xbda2b1c19d0311 0xc322b2c20b01e6 0x9941a3456785c6) (w 0x19414b456986aa 0x15b61ab83488ad7 0x11a2b7c2330455 0x1b42a94235846a)))) (q (q (q (w 0x15ce13485308ae3 0x2ba2bac29b0a61 0x5bc1ac45778112 0x15ee10182f68af3) (w 0xbcc0c582030a9d 0x73408a457d85ee 0x21c0df457f8386 0x159c11885468b03)) (q (w 0x82c14b454785c6 0x7040b581648acf 0x57c1a445838386 0x5840c3458586ae) (w 0x1626029807a8b0f 0x7ca2c5c1cd01b5 0x159a161c2c70586 0x1a414b458d80d2))) (q (q (w 0x62c0b481668b1f 0x19c0798167831a 0x9ec11b84328b23 0x164e13682b68867) (w 0x6f2290c2250a41 0x6c03c416582ca 0x1536030854c8037 0x6fa2cac23703e5)) (q (w 0x74022459782c2 0x14de0b085368b33 0x117a2cdc20505e1 0x47c089459d84e6) (w 0x113e103844e8b3f 0xe3a2cec27b0b39 0x89c27b43a38746 0x168e0f782ce8b43))))))) (q (q (q (q (q (q (w 0x2d22d2c0330499 0x81c14b45a78072 0x7b40f882a68b53 0x16b60b581628b57) (w 0xbd22d7c0f30a79 0x9ba2d8c0f30412 0x85423045b384e6 0x8e40f942f185e2)) (q (w 0x158622885608b6b 0xbba2dbc05d0165 0x3f417f45b985ba 0xb8c23045bb842a) (w 0x4ec07882e488c3 0x1a405a45bd8222 0x17061bf83fe8b7f 0x4ea2e1c1110385))) (q (q (w 0xb8c18945c5801e 0xa5c13984668b8f 0xd22e4c4f1040e 0x5ac0e140358446) (w 0x21c0e042238382 0x9f413983468b97 0x173e018813a8b9b 0x4f22e8c2e30b99)) (q (w 0x12e409e45d38026 0x39417944b98276 0x175e01e824c8bab 0x8a22ecc22f0459) (w 0xc4c119c30f0466 0x14b410a81f28bb7 0xa5a2e8c2e30ba2 0x4da2eec0b3001a)))) (q (q (q (w 0x2c09b40e581ca 0x87c15645df8272 0x13241038280855b 0xc3424085b48bc3) (w 0xcc12444818a12 0x81c2d245b5840e 0x178e06e81308b4b 0xa022f2c06d0501)) (q (w 0xa4a299c4c90a66 0x179e22f85090866 0x17a62f381f90581 0xb9c2f0845d0901) (w 0x132c2f4826904c6 0x120623b84c90502 0xc120a8c1510679 0x6642204305820a))) (q (q (w 0x17ae00484668bd3 0xbda2f6c00f052d 0x12ec17444bf897e 0x9f41e78195097e) (w 0x179c1cc839f0546 0x152c2f283fb00aa 0xa0428e8477040a 0x8142a585eb0992)) (q (w 0x12ee26482810a3a 0x42c0dc831b071d 0x102415c8009027a 0x5ec06f815707da) (w 0x10941cc839f02fa 0x65402a85e70976 0xf3c14c85e507f6 0x1324299822108a2))))) (q (q (q (q (w 0xa4c13e827b08ee 0xe7c0be80dd0502 0xfec0ca80550732 0x11441e782990bca) (w 0x10a414985330442 0x17ac14084c908ee 0xa0414984c90532 0x9f42e685ea84fb)) (q (w 0x179c149829905ca 0x12ec23b84c90502 0x9f614084c9040e 0xad412382510879) (w 0x98c233803b0066 0x9f4140828b08ee 0xbe419b42938992 0x10bc149842505ea))) (q (q (w 0x94401d800b0066 0xe7415a8467048e 0xa2c23b82630992 0xaea149c27d0502) (w 0xbda21ec4770996 0x98c26484670016 0x9f4140828b08ee 0x132401d84668977)) (q (w 0xa04145847704c6 0x10fc19b453384fa 0x9a417484bb073a 0x10f4140847704fa) (w 0x1736299842f0526 0xeb4069819b0881 0x2ec222835106a6 0x135c2288107079e)))) (q (q (q (w 0x964123821d0442 0xefc2e6825104ae 0x10a4264839f0066 0x14cc1f6828b0536) (w 0x12ec21282df084e 0x9f413483e305d2 0xa4c21e828108ee 0x11dc13184c908ce)) (q (w 0x34e13e82810516 0x34c140845d052d 0xa0426482070992 0xe541cc833c820f) (w 0x109416f842904c2 0x7cc0fc85ed0a1e 0x34c26482630442 0xa0423b827d04d2))) (q (q (w 0x70a0cdc1070996 0x5540ab8409060a 0x143c21282df0336 0x9a42148395073a) (w 0x132c21382b5043a 0xa5c2f283fb0bda 0x98c11081f303f2 0x41c069828104fa)) (q (w 0x34c22784c908ee 0x1322069c2810992 0x54420441078066 0xe6424881050212) (w 0xac42148261072a 0x120416f842701a6 0xa0423b827d04d2 0x41c01183ed084a)))))) (q (q (q (q (q (w 0x13242f08246820f 0x11dc13e80d3055e 0xabc083843482a3 0x34c11b81f30992) (w 0x11dc13e815104c6 0x178c28741078502 0x10bc1ce839f020e 0x9741df83ed004a)) (q (w 0x98c069823703e6 0x54423b828104fa 0x93a083c3e30992 0x7cc0fc81070076) (w 0x34c1578151046e 0x132423b827d04c6 0x41e01b80d38502 0x22425c82b509cd))) (q (q (w 0xb5c1128069016a 0x12d20a8c0d3096a 0x4fc28241578582 0x7e605b813b0337) (w 0x4e20cdc0b70335 0xfec0cdc19b0982 0x9a421481f901da 0xf5403480b302ae)) (q (w 0x1f404480850812 0x34c08384b505ae 0x8860c881e482af 0x55c2df4237873e) (w 0x34c08382d702a2 0xb5c08385be82a3 0x7e4059415781a6 0x10241ea806909ce)))) (q (q (q (w 0x98c0ab8089010a 0x12d416b815103e6 0x13320a8c0d3020e 0x37407683fb0326) (w 0x9a410b8429002a 0x1a41008299052e 0xe641cf80890812 0x34c08384b505ae)) (q (w 0x72411b415182a2 0x5ee0c8817a82af 0x34c16b81510b7d 0x2dc11b4151820e) (w 0x22405a805b079e 0x64606981070812 0x2d40c8806707f5 0x34c20481070112))) (q (q (w 0xfec11b83ce8323 0x2dc069806b00be 0x41c0c882d10b92 0x1a42e4405f82a2) (w 0x6460698151020e 0xf3c033817b07f5 0x6fc02a805b02aa 0x6441688089016a)) (q (w 0xe641cf805f038a 0x17e204810701a6 0xb420c8c5b3052d 0x2cc058808900d2) (w 0x34a058c40901a6 0x17c058421780d2 0x9d42ca405f820e 0x834058c2bd0576))))) (q (q (q (q (w 0x13ec26384b8841b 0x34c0348011001e 0x6a40a8810704af 0x5bc0b1425980be) (w 0x10a413ec34d068e 0xad4172819b0503 0x4c1fd84fb044e 0xf540fc80f101da)) (q (w 0x2d4059807d010a 0x54408380d304b2 0x9320cdc05f0352 0x96627d81f98bb2) (w 0x13ec149c4850499 0x34c16fc20709e2 0x66c1688151020e 0x54402f81a904ae))) (q (q (w 0x1564069405f820e 0x9a41a6410785ae 0xd1c0b7834c82a3 0x58c1a6416f84d2) (w 0x5ea0b7c26902de 0x8da0bdc399073e 0x62a0cdc1c1038a 0x19c05a423781de)) (q (w 0xf403482de84af 0xc1603980d085bf 0x34c03484d90165 0x3040ab433d85a2) (w 0x37c0c683fa82af 0x504061850486a3 0x13c4139829686a7 0x155c0694395840e)))) (q (q (q (w 0xeb62a280d28733 0x34c02d8157079d 0x10241ea80390166 0xcf40698089010a) (w 0x55e1cc83ad07f6 0xf540178353077d 0x34c04480850812 0x2ba1a9c05f07da)) (q (w 0xb5c083835300d2 0x41e19e80d302ae 0x55e189859f0619 0x92a19ec20505ed) (w 0xfb2106c24f041a 0x1722125c05f0286 0x2ae08380d30156 0x2d21a9c1450771))) (q (q (w 0x2ae05580d3042e 0x14720cdc0b70335 0x85e10284e10526 0x41c05b839f03cd) (w 0x2141ea80890812 0x2d412580d3096a 0x34c03480d30156 0x64c0c583fa8157)) (q (w 0xa5c154844100e6 0xe7c0f6800b001a 0x98c02f83ed016e 0x41c06980ad0aba) (w 0xf3a056c4b50156 0xe7c00685610bd2 0x34c02f83ed016e 0x2b605680ab020e)))))))) (q (q (q (q (q (q (q (w 0x79e005800d05ed 0x4ba149c1ff052d 0xe405643998286 0xfb2055c0d30156) (w 0x4417b40ad80be 0xb5c263820c875b 0x7a2106c0ab05a2 0x41c05b839f0332)) (q (w 0xf5406383cf0496 0x10f608380d30392 0x41c05b824b0915 0xe416b443d887a) (w 0x62a23bc0d30156 0xb5c26f848180ce 0x10f420480d30112 0x9b2242c0ab05a2))) (q (q (w 0x5fc2d3449184ea 0xb44069808905ae 0x83408a417f8156 0x41408d812f0046) (w 0x12140bf81bf0386 0x2b402f839d073e 0x102406980890496 0x2b605582d1087a)) (q (w 0xf3a0bfc0890afd 0x5fc0db805b0336 0x2b41fd810700be 0x22423b80b5041a) (w 0xb44069843d0812 0x5ec1e7405f8156 0x17c0df815500b6 0xfec23b80b500aa)))) (q (q (q (w 0x10f42048089015a 0x17e05582d101a6 0x12a2055c0df0849 0x6ec0c640ad8072) (w 0xed2083c13d01a7 0xeea0bdc029005a 0x5ee0bd83dd004a 0x2a20bfc255066d)) (q (w 0x2ac1fd419b805a 0x16c01b80b28157 0x92e0ec83a4841b 0xf8a168c10b01b5) (w 0xdc09d42d783b2 0xe9601b80b4873b 0xbda1ddc0730165 0xb8c179443d85c6))) (q (q (w 0x12160b881bc88ef 0x12d607d80f7026d 0x4f225dc0cb0755 0x7340b244c1806e) (w 0x131e07b81a082cb 0x12e2264c27504d5 0xc3a086c13d021a 0x134c0e043198632)) (q (w 0x75c1f644cb8216 0x12160b48484899b 0xdc24f80ed0279 0x1332269c4cd05ae) (w 0x67c26980db0216 0xe7226bc49f033a 0x46426b83eb01da 0x127c0ce819f01b6))))) (q (q (q (q (w 0x17b2269c4d305ae 0x634009800b0776 0x41a1ddc05d0376 0x13d411544d781da) (w 0x1a41d2422b857a 0x137e076818c89b3 0x157227dc08309b1 0x7020c8c00d0322)) (q (w 0x4442ed45338112 0x156608883128aaf 0x4ea158c2b10991 0x38c2e744c981e2) (w 0x38c01881348ac3 0x242e240e38296 0x16561918336826b 0x167e06a81170969))) (q (q (w 0xaaa2dfc1cf0b95 0x21c15c42ab8706 0x172e10a82fe8b8b 0x83c22445cd81fe) (w 0x3fc0c545cf842a 0x176e0f682fe8bb3 0xbfa1e4c2a10791 0xa841e745e18426)) (q (w 0x3e409d45e38832 0x11e41f145e581fa 0x179e027807a88f3 0x12ea1d7c125075d) (w 0x1b426f44bb80b6 0xb5616a84688bd3 0x142a0bfc32102fd 0x242ae4469872e)))) (q (q (q (w 0x157607c85d88a17 0x11022ecc1d7025d 0xd8425f45eb83ae 0x76e0ed82d4897f) (w 0xa7216ac3270a31 0xf412c429d85a6 0x47e08f831a84b3 0x10ea0b3c0ed02cd)) (q (w 0x3b409d443b863e 0xbcc2bd82fe8a33 0x17c6004818a8bdf 0xe7e1cf839b0a51) (w 0xc3a294c05d015d 0x3b424045f38226 0xefc12a84128beb 0x3b4033818484ab))) (q (q (w 0x1960328188830b 0x7022fbc15b01b5 0xec29345f9811a 0x17ee13483468a4f) (w 0x4f22fec0870575 0x5840de45ff8062 0x39c2fb81888c03 0xec09e4603801e)) (q (w 0xa6410784e88c0b 0x2c2f844e9852a 0x9260fe82488be3 0x62a0c3c0ef030d) (w 0x12d406d460780da 0xca421544b5890a 0x87c2884329865a 0x2ee05d83be843f)))))) (q (q (q (q (q (w 0xf6c01280df074d 0xe821dcc3b90816 0x13a415c43db80be 0x5f227ac26909ea) (w 0x11e4013451180b2 0xec0188413077e 0xf8c0ec80ed027a 0x10640c98516804f)) (q (w 0xb6420c41d98a16 0x2e40ec813d09ce 0x9f41b5808707aa 0xf8c03e802707f6) (w 0x6ca013c34d02aa 0xb8429741b383a6 0x94c1c881eb0762 0x104c20c81f70482))) (q (q (w 0xddc02f821d0726 0x11141be84290702 0xe441b741d9869e 0xa6c1a782eb087e) (w 0x11bc0ec82690a62 0xdf42148385070e 0xe042138383083e 0x1b42ad843a83b3)) (q (w 0xc1c1c7816b02c6 0x22a120c2dd0566 0xb1416484e900d2 0xdd2045c241056e) (w 0x22c27a806d0926 0xe0421381a90722 0xd2c2fd82eb087e 0x10a41c1841f04d2)))) (q (q (q (w 0x9a42ba81d906fa 0xe0c20f837d0852 0x104c0fb852e8117 0x107c1c88393044e) (w 0xb741c084270706 0x7641be8429068e 0x6c2120c08b0832 0xc441ea81050392)) (q (w 0xaf41c582c900fa 0x107c1cb8241056e 0x5541c084270706 0x7641be84290696) (w 0x62c03083ce8363 0x17c14242418332 0x98404584190722 0x14ac06d427d8362))) (q (q (w 0xc3c0b5811b02c6 0x94c2aa8315071e 0xb841a483b103d6 0x14bc213842905ba) (w 0x104c0fb827d0bc6 0xe441c982af044e 0x10fc1c084270352 0x22c20c81d905d6)) (q (w 0xe0c20f837d0362 0x51c12d83be82d7 0x51e27b8251066e 0xc540f582530661) (w 0xb74170830d0762 0xe441c981f705da 0xbac21f8381084e 0xdf4045841902d6))))) (q (q (q (q (w 0x7cc01d843483b3 0xfb20f5c52102ae 0x93c01d800906a2 0x14bc17781f501ba) (w 0x104c0f582dd068a 0x6a41c8839303b2 0xbac21f8381084e 0x10a40d8816b04ce)) (q (w 0x7661c1841f06fa 0x9f40fb81470825 0x10fc1c9816b03b2 0x99c045841905d6) (w 0x107c1be84290362 0x124c0f1408b8706 0x7920a3c143072e 0xfb407183bf0186))) (q (q (w 0x124c1cb81b7028e 0x72c0e680db038a 0x22c20481cf07aa 0x3d4260808c81c7) (w 0x170c24e85df056a 0x50c0f141478222 0xb940a3816b87da 0xbac07183490696)) (q (w 0xe240e28493072e 0x73406d838d039e 0x38e04584090396 0x109c187811102d5) (w 0x38c21482e706f2 0xe5c17581c5071a 0x38e249808b0812 0xe4c1b8833b05dd)))) (q (q (q (w 0x130c19941478722 0xb9c1bc8427025a 0xe4c1cb82eb0852 0x6f20b5c14305f6) (w 0xe441cb810502f2 0x38c249808b0812 0x13fa0bcc3fb01be 0x5e409641b1869e)) (q (w 0xe4c1cb814301be 0x6c4214417987f6 0x51c1b8845b05de 0xfec17d83910726) (w 0x5fc1df41478926 0x4fc01d80310826 0x5fe088846b0bbe 0x9c28b82690831))) (q (q (w 0x704299815507c6 0xb941fd8391037a 0x10a41bf841f05d6 0x3740bf842706f2) (w 0x38c0bc83ed028e 0x22c20482fb0926 0xefc23c8442804f 0x38e1cb8031006e)) (q (w 0x2dc0a584b308f1 0x38c09d813f03d2 0x161406d837f083e 0xb9421383790852) (w 0x124c0a380dd02fe 0x42c175839705f6 0x10240bc83ed004e 0x3b40bf40278116))))))) (q (q (q (q (q (q (w 0x55607d80da828f 0x161429b81798216 0x38c214813d0276 0x51c21382e506f2) (w 0x63c12040e381da 0x17aa071c0ed01c6 0xf3c0cc8147817a 0x62c240806107c6)) (q (w 0xbec01380e307da 0x5fe175808b0812 0x1841f18147079d 0x15dc1f1414780ce) (w 0xf3c2f580b7017a 0x1404214837b083e 0xfb40bf818f028e 0x9c17582fb01c6))) (q (q (w 0xc620d8c08b0812 0x7ae06d81d9821e 0xde421381b10a56 0x14040ad842905ce) (w 0x5fc0c78147031a 0xbec01380e307da 0x51e175808b0812 0x73430081050259)) (q (w 0x36c2dc856c825b 0xe5c0b58161025a 0xfb40a183910726 0x22c20482fb01c6) (w 0x51c07380dd05d6 0x43c3004027804e 0x38e301818a8117 0x532096c02d0825)))) (q (q (q (w 0x5841a5414781f6 0x5fe06c84f282d7 0xe6c0e3819703c5 0x6c6078853c832f) (w 0x3f407f8135046d 0x71e24380ef0bde 0x78e17985e50bdd 0x90629184590a19)) (q (w 0x17aa129c57b03e5 0xec25c427d831e 0xace01d8518850b 0x9de1a6827704d5) (w 0x94a162c1d30871 0x1072129c2e306aa 0x3fc07442e186b6 0x94e18b825281d3))) (q (q (w 0x10aa175c02d03b5 0x792176c31d063e 0xec26442ef8326 0xc6608885fe85f7) (w 0xcc61b6836907f9 0xcce0c98199078d 0xcde0a580e10275 0x110219dc32d09a1)) (q (w 0xdfc21343478326 0x10441bf8416869b 0xd5614e842686a3 0x15ba1b4c193076d) (w 0x63c0c543098612 0xdc608285d886df 0x22a1c2c04f00e9 0x67c00d408b839a))))) (q (q (q (q (w 0x6740ae80648037 0xe6e28f8424871b 0xb92170c35f05c1 0xdac1fb43b181e6) (w 0x10b2198c3310836 0xede252841b06ca 0x1e21e3c35d07c9 0x4240da43f78342)) (q (w 0x106e08c80da836b 0xff61b3836307f9 0xfe21d0c4730741 0x15441fa441d86c2) (w 0x4c601681308873 0x922156c37f0559 0xd7c2074249845a 0x10ee1138156881f))) (q (q (w 0x62a220c0090a01 0xbc414b444389ca 0x116e0f882a888b3 0x11be03680f30a01) (w 0xd74216448785ca 0x81422c442d86b6 0x12962f0824c88b3 0xa5a259c00f0bdd)) (q (w 0xe0c20844b9840a 0x19c1d544c18806 0xbc03580b28757 0x1326134850a8987) (w 0x144216ac37f05a9 0x77419d44d186da 0x7760ee83468677 0x4ba0dac37f0369)))) (q (q (q (w 0xb6c0cd4347865e 0x77e0ef84d08337 0xab216dc31f09f1 0x74c0da42ad85a6) (w 0x66e0f0819a836b 0x15020f0c1190229 0x9c21242d38112 0x11a603e8468804f)) (q (w 0x107c268c5150811 0x940a283a689cb 0xe9e1e48404828b 0x10921e4c0e10935) (w 0x3e4259440588ae 0x115e2cd833d08b2 0x102a193c3270829 0xc7c2124459863e))) (q (q (w 0x10241be84288937 0x13ce1c084268967 0xd7421244f58812 0xab603f82ac89f3) (w 0x17aa27fc029068d 0xdc40e145118332 0xae616482b886e3 0x14a204fc16d013d)) (q (w 0xc9c21540c7818e 0xc94195841682db 0xc941f3416d82da 0x2c4284432587ca) (w 0x8241734327844e 0xcae11384c502ae 0xa121f3c16108e9 0x14441e2451781da)))))) (q (q (q (q (q (w 0x4ec0bc813c8a3f 0xe5413784f082f3 0x14be13c80768a53 0x82299c5ed0af5) (w 0x8602380490246 0x882091c33303d1 0x8b41274221838a 0x1e40b980528a7b)) (q (w 0xd841ff405380ee 0x1136006844c87ff 0x2fe05f80b90765 0x11f21d9c35d0829) (w 0x15441fd4555889a 0xf3c05d83e28aa3 0xf0e05e83c28177 0xefa25fc195097d))) (q (q (w 0x1502062c3cf018a 0x87c213455b816e 0x15be1b583da843f 0x105a2bac08f0aa9) (w 0x17722bbc31d0642 0x15562aa806b0126 0xf0a29fc44d0a7d 0x87c1f143c38172)) (q (w 0x11f404980b2843f 0x80421b447d80d6 0xab615683d48b37 0x74c2c685750741) (w 0x17c2bb81a90846 0xf6c2aa84728743 0xe842bb842303a6 0xf8a0d4c1a90b1a)))) (q (q (q (w 0x104a05cc3d50172 0x6a415f841f043e 0x29602f80a48353 0xb1210fc38b0a8d) (w 0x10c41cd42c580be 0x17c0d481d3043e 0x15a416741a98706 0x87e2a382e3047a)) (q (w 0x168a0d4c1a9083d 0xaac1ea439b83da 0xab420942ab80be 0x58c24185e6855b) (w 0x104c0e9829c8743 0xab4213429d884e 0x14940d942ad857e 0x1fc0e48261088a))) (q (q (w 0xe0c1ea82ab084a 0xa6c15f82ad043e 0xd1a03fc41f0352 0x6ce209847d0046) (w 0x6cc1f180bd05d5 0x112c1f681430212 0xa74251835d084a 0xf3c20981d3084e)) (q (w 0x6cc2e784048367 0xb2c2288215041e 0x1fc16681a903a6 0x1fe20f805f0706) (w 0xf0c1e280c107a5 0x6ce27685008353 0xb420e4c17b0731 0x4d42b3421f82be))))) (q (q (q (q (w 0x70410f81be853b 0xaae02f8550843f 0x452053c05f014d 0x20c25542ad803a) (w 0xb46105847a857f 0x6ca1a3c07d014d 0x4fc2ef41b380da 0x8f4118849c8733)) (q (w 0x8f613a85488463 0x5ae13a827f02d5 0x37e0a180df0261 0x10e203fc07f0811) (w 0x4c602f857706a2 0x128c13ac355083d 0xed2098c49f0262 0xfea13fc3d30186))) (q (q (w 0xe640f4435583ba 0xf3c25d83be8733 0x2e41ea80c10186 0xb3c11883ed06aa) (w 0x4c603f8131047a 0x8c6209836104e9 0x37e21280df07c5 0x24c04c804702a5)) (q (w 0xa7410f813d0232 0x85417e8219089a 0x46607882d10a1e 0xb2c08c81dd07d9) (w 0x4c403f83fb039e 0x11cc13a84128233 0xd541f641198232 0xb3408c8229093a)))) (q (q (q (w 0x4661c5813100fe 0xfec1c585470461 0x127406f83ec842b 0x85421882310452) (w 0x2dc2a1841307f6 0x1fc166838b0232 0x8a424e40df8262 0x92a08cc2cd0716)) (q (w 0x4c406f83e909f6 0xdfc1e640df80fe 0x17041fc413187a2 0xe1c2438522842b) (w 0x6ca114c0df00fe 0x67c06d41b38552 0xe6c0d9838d00ca 0x8a4045816b02c2))) (q (q (w 0x722032c0df00fe 0x51c003800b008a 0x4141eb83ed0a02 0x24c04c806d0a6e) (w 0x165c30084310106 0x1940e7811908de 0x37c114807f0116 0x1fe05f827e80cb)) (q (w 0x24e1b0835b0801 0xa22054c05f0151 0x17c14340bf80be 0x46602f824281bf) (w 0x114a0b5c05f0489 0x2409e405f80be 0xee41f941838306 0x64600481908367))))))))) (q (q (q (q (q (q (q (q (w 0x16a20e4c5ed0679 0xc8c1ed422980da 0x8f619783da8463 0xf6a020c0410141) (w 0x15e41c742438642 0x75e0eb83da848b 0x75a125c52103e5 0x83c28442758646)) (q (w 0x7e4127420f8422 0x9601280a684ff 0xf6a143c32907b5 0x10c2144c1d306fa) (w 0xf6a14ec57705c6 0x18424442a988e2 0x3640a640198032 0x3c4302414d81ae))) (q (q (w 0x87c158834a8597 0x6f2158c0d702be 0xbb41ed42cd822a 0xbf6011833a859f) (w 0x4ba118c23107d9 0x6ac245412f8726 0xc320d5c02d025e 0x50c0d54329899e)) (q (w 0x8bc11a41ab83a6 0xcee16485fc846b 0x11aa1aac2270869 0x4e6088813901ea) (w 0x10a41bdc37b083d 0x72e0e5858a86fb 0xe4c1cb834706e1 0x2dc05943478286)))) (q (q (q (w 0x106021804086e3 0xf6a1c3c1b7071d 0xfbc1ed438d86fa 0xf3c05e83e28737) (w 0xf0e1af83da8773 0xf3605b804508f1 0xf6a187c111061d 0xe0c20f43d186b6)) (q (w 0x3dc25880da87a7 0x95e01c825687af 0xfa624f806707c5 0x63407d816901b5) (w 0x17d4076813b021a 0x6ec0c2410d807a 0x344076860509a6 0x1284059810d0106))) (q (q (w 0xf8c01e849f07d2 0x89c04740d1899a 0x6ec26f408f822e 0x1284076813d011e) (w 0x52402184eb007a 0x19c01e80b30192 0xf8c01e80d10a32 0x100a047c49f099a)) (q (w 0x133424f81d309ae 0xdc1f180b5011e 0x127c03384cd07c6 0x28c16b408f87c6) (w 0x3461ed808f811e 0x436127822f0499 0x45e05b854508f1 0x61600980110a01))))) (q (q (q (q (w 0x11d417a850f05fd 0xad41c48596845f 0x8b4172850d0692 0x73c04643e982c2) (w 0x9dc18586010386 0x93c11783e9098a 0x19c004824d021a 0x6140b0800f00da)) (q (w 0x93604580da845f 0x39c29b830b090a 0xd22200c161031a 0xfa4180840106ee) (w 0x2c079810d049e 0x6140b0822f031a 0xc060058440845f 0xe240bf81790599))) (q (q (w 0xb360b0834906ae 0x69c258846907b5 0xb341728475081e 0x1540b0808f0aee) (w 0xb361e580bd0a02 0xb3423585eb07d9 0x19c1e583dd017a 0x614280806100da)) (q (w 0x2f61808537031e 0x934242810508fd 0x39c06e8537011e 0x3cc21880ed07da) (w 0x138a126c22f017a 0xb941a4834f0766 0x2f40798415049a 0x58429b818f045e)))) (q (q (q (w 0xc8c047847e817b 0x140c08d83d6849b 0x5840c4818d0b2e 0x59606c81648237) (w 0x17aa166c02d068d 0xde4213436f86de 0x14dc1bcc42906ef 0x63c0d481e48767)) (q (w 0x73c1d98397038a 0xde4300806100ce 0xe3c2ed831a83cb 0x45417282b10896) (w 0x35c06c83570ada 0x45206cc379030a 0xc041d9818102f2 0x1b40dc80d906f2))) (q (q (w 0x1841d9817f03ca 0x12c40bc829e81b3 0x6041bc830101b2 0x16140d340d98766) (w 0x4741e685ea822b 0xfb40e6860103c2 0xc04076800701b6 0x3dc0c783b10b0a)) (q (w 0xecc1bc80d90a02 0x1804242858a823b 0x9dc1dd811482ff 0x474044817f0762) (w 0x364280811b01ee 0x13f206cc3790766 0xdca08ac0df04c2 0x13d208ec34b0536)))))) (q (q (q (q (q (w 0x73c2c040d981b2 0x5fc16980b882ff 0x107a0c0c4f5016e 0x6060c081b9869a) (w 0x23a0e6c1ed0b35 0x6ec0c141e1873e 0x4be0e9812e8307 0x37a0f2c05b0749)) (q (w 0xa0c1c8829f8bc6 0xde41c4834b04c2 0xdc05a8055037e 0x4ec07e80da8507) (w 0xdc07882f506ae 0xac61bc842b0696 0x16f407e835701b5 0xbdc17a80370696))) (q (q (w 0xac41bf842101e2 0x98412c835103ee 0xa8405f80df03ea 0x15c1bc83910216) (w 0x2fe06c8089042a 0x85405f82210379 0xe5c14180890262 0x45205fc18101b2)) (q (w 0xde41c882a1032a 0x4c406c821500ae 0x2242bf851281bf 0x2fe05f80df0217) (w 0x2fc04481e50215 0x2140d240bf8372 0x2fe05f84f481bf 0xbec07e803b0949)))) (q (q (q (w 0x124a085c20908f6 0x64c1ec411581b2 0xb6403e84bc8263 0xfec27a8181072e) (w 0x124c05f83e301b2 0x15cc20c40bf81b2 0x154a0c0c379017e 0x4740c0419584d2)) (q (w 0x2fc20c839104d2 0x2fe0dc811506f2 0x108a08ac25b0b49 0x39206cc0d902c2) (w 0x100a08ec5d501fa 0x2061ee84110102 0xfec204836b0589 0x14e20c0c41f084a))) (q (q (w 0x15bc1ec41a581ea 0x27405c41e587ca 0x64c1f941f5816e 0x123416a83fe8443) (w 0x95408c4283883a 0xb5c09881e88543 0xf2407d85868263 0x4b41f142b181c2)) (q (w 0xbee28883ca825b 0xaf2098c1430261 0x11aa15dc2bb0922 0x30c1df42bd8026) (w 0xf4c20440c387aa 0xd3601d83548637 0x4f20ccc1990789 0xde41e8435181e2))))) (q (q (q (q (w 0xdae18e840c86af 0x5ce03c817300ed 0x17ba068c23f01a1 0xbdc00884770aba) (w 0xb84171847101e6 0x173c299437388aa 0xf520ffc2e303fe 0x4c13f40c18182)) (q (w 0x92a1c8c03d027a 0x83c0f9424b841e 0xce40c8420f8b3a 0x2dc2a283b88323) (w 0xe7e01d846c872f 0xe961bc808f059d 0x2f41cf82e90b5e 0x22412b43b3847e))) (q (q (w 0xde42d7828684af 0xecc1f680bd05d2 0x1372143c23f011e 0xeee173830d062a) (w 0x143c262854f0be1 0x13dc07982090b62 0x9441dd43c5844e 0xf021ddc22709ee)) (q (w 0xfb41dd832d004a 0x1fc03e823f011e 0xeee11382bb010e 0xf940a0832d0651) (w 0xf1417383bb076a 0xa1c11384f704a2 0x8fc05e83b307da 0x34c189414184ae)))) (q (q (q (w 0xaec17380130022 0x2f411383c5098a 0x1da069c033047e 0xedc1d2425784e6) (w 0x2f406982e90b5e 0xb840a040d3847e 0x34e11f80bd01a6 0x50611f80bd05c1)) (q (w 0x70409480990489 0xbfc0e581ef0bf2 0xc2c0c680ff0bee 0x2b427b80090be2) (w 0xba42d880f30952 0x26611f80bd0b5e 0x97c07f85f10219 0x824079850f0bc2))) (q (q (w 0xc1c04c41298b62 0xe7c0a7812909ee 0x8fc05e85af05d2 0x84c124409981a6) (w 0x23c1cd412983da 0x8fc05e814106fa 0x34c086822d073e 0x2642f88535049e)) (q (w 0x9fc0ad853a848b 0xec076839f02f2 0x926095839a82f3 0x5e41f6823f011e) (w 0x8fc05e837d048a 0x26604c814101a6 0xf3a06cc0d906f9 0x10fc2ca41418a22))))))) (q (q (q (q (q (q (w 0xdf41cd41798286 0x23c0698455045e 0xc8c1c6422f847e 0x34c2f083e705c2) (w 0x16c411f808f07da 0x8bc254822f0412 0xbfa117c0990066 0x115416741298252)) (q (w 0xcdc06c81290b62 0x23c11780ed0632 0x26401980d3047e 0x34e00484b68133) (w 0x10dc12d82350b69 0x2dc00b8033040e 0xe12094c061072a 0x9ec020419d833a))) (q (q (w 0x11c12d805100ee 0x1062cc801d0242 0x5402881fd054d 0x36c07380190036) (w 0x151405c819d0082 0x45c01980170252 0x9200cc061016e 0x95a00dc12f035e)) (q (w 0x49c1c7402584f2 0x1022020c1d10142 0x6e1f183bf0036 0xde405f816109e9) (w 0x6600c8396822f 0x7cc29082e3004d 0x6a093c2c104ce 0x8c01c83ed085e)))) (q (q (q (w 0x49c1aa834d04ba 0xc6c113823f011e 0x6625981170032 0x45c00c85a10635) (w 0xf14173824a8033 0x13c41ca80bd04de 0x6404c822900da 0x13ba00cc117047e)) (q (w 0x3c1d6401b81ae 0x79c07881e2824f 0x4be079857c8253 0x6be17980ff0bdd) (w 0x40610c810105fd 0xdc07681070169 0x7ca0f1c067020f 0x5dc23941fd821a))) (q (q (w 0x58c2d6809e8433 0x7f610281fc813f 0x6340d281690835 0x1802099c1330bea) (w 0x16c2d341a5839e 0x3c004846a845f 0x92e0b4848e848b 0x95e07e80f505e9)) (q (w 0x12d212fc0f10631 0x4dc0c381bd0242 0xc84144418781de 0x9ee1ab842884e7) (w 0x10a2143c06b020d 0x54421442a7887a 0x104c21784fe82a3 0x6ca160c3ed077e))))) (q (q (q (q (w 0x3fc03d41b386a6 0xf3a07fc10105fe 0x9a4214405780ae 0x5760ae842884d3) (w 0x10a20afc15f0851 0xd2c21442f38692 0xb8e1718428860f 0xba2189c33906b1)) (q (w 0xd0421442e98672 0xca61a284288633 0x9ba196c33f0851 0x994214426f8672) (w 0x99e133842884cb 0x9c2136c33904d9 0xd0c21442718672 0x5860b08428866f))) (q (q (w 0x10a2173c33905cd 0xce42af433f8a02 0xd0e2b484288683 0x16421a2c4490851) (w 0xce42c943498672 0xd3623084288697 0x10a20b7c16f0851 0x15cc21443538ba2)) (q (w 0xd5e29b842886ab 0x10a21acc6010851 0x15b421443798b0e 0xe162c2842886fb) (w 0x10a213bc2770851 0x94c21443958b8e 0xb8619c82e084a7 0x10b21cbc339076d)))) (q (q (q (w 0xce4259439b8672 0xe9619c8528873f 0x24a195c3390655 0x19421440938672) (w 0xeb6237842880cb 0x10a21d9c4630851 0x22c214421f843e 0xed628184288117)) (q (w 0x10a21dbc4770851 0x46c21440bd817a 0xeee19c85828237 0x10a21e0c3390b65) (w 0x61421443018602 0x59619c8164830b 0x10a215dc3390575 0xac421443c587ce))) (q (q (w 0x6960d284288563 0x10a20ffc1ff0851 0xce40b34195832a 0x906120842882cf) (w 0x10a21c6c3390719 0xce413d43c98992 0xa7614e842884f7 0xf6a16fc2df0861)) (q (w 0x72c0de4339804e 0xb7c0ea83388797 0x3c414383fb06c2 0x81e103825885bf) (w 0x6e4103857707b5 0xd840ea82df08d6 0xdc26c808907f6 0xddc1ed4207850e)))))) (q (q (q (q (q (w 0xb7e134822a850f 0x116a1e6c09307b5 0xd2421243d183da 0x30606083ce87a7) (w 0x4441a8c03706a1 0xf5c174812887af 0x1b40b343d787da 0xe9603683a482cf)) (q (w 0x8a2068c01901a1 0xa7c20c4229851a 0x98402a8455053f 0x14f21ecc0610452) (w 0x9ac13881f1054e 0x143c13381f287bb 0x1314069810d05d2 0xf7417bc00905ee))) (q (q (w 0x3c11483d90012 0xa1c13342298022 0x18141d78386850f 0xa160078285026a) (w 0x47e0e0811f071d 0x33c2c4818f0a0d 0xe1408f81c5039e 0x8842f5411f88f2)) (q (w 0xcdc14283ed023e 0xbb41ed80bf0702 0x8fc047826708ce 0x34c086800500de) (w 0xb9412782af056a 0xcc40048011098a 0x9b2037c4790452 0x109c069806f094e)))) (q (q (q (w 0x1be0048011098a 0x1bc12d82ed050d 0x131411f808f0662 0x8a4004801101a6) (w 0x1be008800f05ee 0x34e28a831f0841 0xcc4212831f0671 0x7c4116800f054e)) (q (w 0x24008824f04d6 0x23c114806f04e2 0x99408a406f847e 0x12b40a2411f80de) (w 0x1ba0a2c3e1077a 0xb140a241c580c6 0x7aa0a2c4730366 0xe140a781a30206))) (q (q (w 0xf2a0d9c3ef028a 0xca40a781a30206 0xfbc0d981450616 0xa9c002811f07da) (w 0x7cc109824f001e 0x9941488009021a 0xa3411481c5089e 0xa9c0c0400580de)) (q (w 0x9140378291001e 0x1162081c229000a 0x91408183e301a6 0x2ec00782a7000a) (w 0xa4402a811f038a 0x914118400580de 0x23c04983e309ca 0xdec1148055047e))))) (q (q (q (q (w 0x18c1dc4005800a 0x1312002c06f000a 0x1bc14880050012 0xcf41fe82ce800b) (w 0x8a411f808f001e 0x1413482e906ee 0x8a40f2400980de 0x1400481b9064a)) (q (w 0x7f2069c23f011e 0x113c007844d0a1e 0x1bc0698265051a 0x40c17481c88207) (w 0x1bc148828d01a6 0x8b422e40d3800a 0xa34148834103e2 0x40e004800500de))) (q (q (w 0x9fa05dc0630175 0x8fc04780a90046 0x2414880550176 0x45403780d3000a) (w 0x16037810304ca 0x15414f400980d2 0xbdc0fc406f84c2 0xe400782290662)) (q (w 0x240378011000a 0xa9c198806e811f 0x44047822704e2 0x16c1148009001e) (w 0x136c0024009800a 0x119a002c0110012 0x192004c28f0546 0xe7c1ed406584de)))) (q (q (q (w 0x7c4163806480df 0xc7427a83da80cb 0x23e20481d3084e 0x2a62a580050971) (w 0xe140ec811d01b5 0x7ca05dc2e30222 0xbc05a40d384c6 0xdec24c839e8207)) (q (w 0xabc274410d8046 0x47615a83ba822b 0x47e17d802d0a3d 0x89c0e681458772) (w 0x53e086837706f6 0xa5405c8451023d 0x4540a7851b0b8a 0xdec113839f044a))) (q (q (w 0x139a08ac10d06ee 0x44423580ed023a 0xddc1bd811507da 0xb9a08ac39f0046) (w 0x476235855901e2 0x148408fc4370289 0xfb408684af05ce 0xe7c08a837b023a)) (q (w 0x51600983770046 0x10dc22380cd0041 0x4c4016824c8043 0x8418b8311020a) (w 0x159c27382630172 0x4c003814501e6 0x12bc0bd833b01ba 0xdec08e83ed021a)))))))) (q (q (q (q (q (q (q (w 0xddc011839f022a 0x860808014800f 0xada066c20b05ea 0x47c1c5820101a6) (w 0x3341738521061a 0xfb408684af000e 0xe7c08a837b023a 0xfb2003c3770046)) (q (w 0x442628245025a 0xddc00380690046 0x1722003c39f06f6 0xdec1e640cd8072) (w 0x32606484c281a7 0xa4a086c1950371 0xd3208ac1f306a6 0xd0c08a81ed0416))) (q (q (w 0xd32086c10d05c6 0xa6208ac20b03fe 0x159c10582f10652 0x10641d381e0823b) (w 0x134c0b481a6823f 0x3b41f54131831a 0x5160e981d507e6 0x51403381310315)) (q (w 0x7540e983f305ae 0x3842cf84808263 0xfac16b81d507e6 0xb8a0a2c1d30262) (w 0x51424080e90692 0xfac09880e105ae 0x3a60ea81d307e6 0x15402e806b023d)))) (q (q (q (w 0x4c407082d70316 0x74c1f581d507e6 0xb5a035c1d30816 0xfcc09880e1073a) (w 0x3ec1f581d503a6 0x1ae09880e900d6 0xb5a070c06705ad 0x1334070806b020e)) (q (w 0xf6c035c1d507f6 0x1382074c16d01c3 0x1ac1e1410783f2 0x4c617680e0823f) (w 0x2920a2c06b05dd 0x1ac0f440a580d6 0x29e03580a6829f 0x48a0bdc06b02f9))) (q (q (w 0x1ac1cc412380d6 0x60603584be82fb 0xe320cac06b0555 0x1ac12141a380d6) (w 0x6ce03582c0834f 0x9ea0e2c06b0479 0x1ac1e641c980d6 0x1be035806e83a7)) (q (w 0x34a0eac06b0551 0x1ac12440d380d6 0x7862bb80e080d7 0x2ee21880bb0aed) (w 0x10620f2c23f0541 0xe6c070411f823e 0x7ae18e80e083d3 0x8d20f6c37701c1))))) (q (q (q (q (w 0xca42b841f1802e 0x1f405341f985ca 0x7fe10683ec83fb 0x382109c023014d) (w 0x1b42e4422188aa 0x8b617182808453 0x8c600e81d10141 0x83e05483d1041d)) (q (w 0x8da11ac3210821 0x5c0b9423d8496 0x1440f9423f80c6 0x9261b382888487) (w 0xc1a125c27507d9 0xfb20b4c17502d2 0xd8407041758216 0x98605f80e0849b))) (q (q (w 0x382055c0ab02f5 0x14bc14a42638372 0x1540bd405380a6 0x99601380e082f7) (w 0x2610b80090151 0x1c406d83370081 0xcbc1b081d68083 0x634020818a83af)) (q (w 0x75c1fd852b033a 0x104c0058003016e 0xafc18d81910186 0x142c061806501be) (w 0xfb4034858f086e 0x3401780b7041a 0xf0414c40418072 0x8ec02240df852e)))) (q (q (q (w 0x10405940458092 0x312020c069016e 0x1a40208371005e 0x11e40f88450805f) (w 0xbc05b83b30772 0xee2020c3c906aa 0xd5402082c3054a 0xb0a020c02f0172)) (q (w 0xbc1dc80b9039a 0xd6c043806e8093 0xc41f6832f0082 0x7c02380330826) (w 0x5c05b80b908a2 0x1a601784790772 0x1bc01781cf0171 0x104c1978069013a))) (q (q (w 0x11c018803307da 0x2dc228801f06b6 0x5c05c80490082 0x10601783b908f2) (w 0x27407d812101b5 0x80410d40498096 0x7c00e81f301b6 0x742268046803b)) (q (w 0x8fc03b807900a2 0x11e403180170082 0xbc05b83b90172 0x11e405b853e8083) (w 0x1a601783b9005e 0x7204ec02f0771 0x8fc03c807700a2 0x2740318479002e)))))) (q (q (q (q (q (w 0x7601780b700d2 0x1fc031801700a5 0xbc05b801d0352 0x24402485f0803b) (w 0xc4025814d0602 0x2e400f80b7008e 0x434070404988f2 0xfec1b082fd084a)) (q (w 0x142c0c880650092 0x12c09f80630082 0x104c01883ed065e 0x2dc00b80470066) (w 0x11e405c8451003e 0xbc1dc802f003a 0x7e0178478803b 0xbc00f80170771))) (q (q (w 0x4f407d841a803f 0x6340d040338276 0x4841c78313066e 0x11401980fb028e) (w 0x7cc03280130472 0x734298844d052e 0x1e403b805104b6 0x7c00e80b7047e)) (q (w 0xee403184790172 0x5e41f64013805e 0x3dc2b082f50083 0x2840b880db01f6) (w 0x2dc03885cd0462 0x8ec21980b904a2 0x4c00e847908a2 0x382023c02f0772)))) (q (q (q (w 0x158408983110846 0x14ac1fd836108f2 0x3d400a40498772 0xbcc14e8049007e) (w 0x36c137852b013e 0xe240e781d10162 0x8e411d825b012a 0x2dc03a804f08f2)) (q (w 0x109200ac3b90172 0xc4c19682f1088a 0x13c00a838f069e 0x2dc145804700ea) (w 0xa6c03180b9003e 0x8e423282110866 0x4c00e82a308a2 0x111200ac02f0772))) (q (q (w 0x8e414d838f069e 0x82c21284510866 0x4c03180150532 0xfe00e802f0772) (w 0x13c06d814b0081 0x2e41dc80b700ea 0x5c40aa404188f2 0x82c01f81d10082)) (q (w 0x542858299008a 0x2e400f8251016e 0x4c228847900c6 0x4e00e802f0772) (w 0xfb200ac0fd0089 0x4e41f6401d8996 0xbe09483ec803f 0x7f201fc17d07d9))))) (q (q (q (q (w 0xdac07040418046 0x8f40198236808b 0x45420c404781de 0x12e052804980b2) (w 0x16ba027c06d0a39 0xd6c0d3405185c6 0x382029c37b0826 0x1b410b4063846a)) (q (w 0x68c191817480cb 0x1022029c35b00a6 0x84c0044069858a 0x123c0fc81ae8013) (w 0xbac1f680ef046e 0x10642688055022a 0xea2038c40906be 0x65c02681590002))) (q (q (w 0xfb40a1802b036a 0x15408a8417008e 0x1c40ed85150046 0x5dc204835f0832) (w 0xb8c0e340018946 0x6000841e8057 0x11e000832100d1 0x15dc026c02b07d9)) (q (w 0x11c26080e10646 0x6ac02640698002 0x104420380630846 0x11a026c00100d2) (w 0xb14201404780a6 0x18c025857680c7 0x28c023808107ea 0x11e029804d0002)))) (q (q (q (w 0x1240a281ad0149 0x101c1fc80e10846 0x40268047046a 0x4541b9400180a6) (w 0x41a024c053008f 0x106410281db0046 0x4204804906be 0x6c40004049883e)) (q (w 0xe0c125805305c6 0x112000c0490812 0x11600084230092 0x109a025c31d0589) (w 0x12c213404d83d6 0x107c02280010092 0x104c24a81a68003 0x420483830026))) (q (q (w 0x90c07f4045883e 0xd4c17183b70af6 0xac24a824a8093 0x6400080530026) (w 0x1254026404b808a 0x11400c80010026 0x3740ef404b8096 0xc8c1f680350092)) (q (w 0xc6c23c849301c2 0x28c05c80b70772 0xfec238804500a6 0x400984190096) (w 0x4c238804c806b 0x402580350846 0xc841ad82888003 0xb6201ac4090826))))))) (q (q (q (q (q (q (w 0x9d2022c145035a 0xac1f681ab008e 0x69c02284188057 0xac25183fb02de) (w 0xd417180010812 0x104193402b8826 0x2a41028065054a 0x1041954035841e)) (q (w 0x42c01a82270576 0xfb201ac0010056 0xd41fd81dd0a4e 0xd6000802b044e) (w 0xd417181b10875 0x22015c0010056 0x814152832700fa 0x99c11640098152))) (q (q (w 0x12541398408806b 0x10601584130026 0x1160fd825d048d 0xd2c00280170049) (w 0x89c02282c308be 0x4c05b80010082 0xac23c80b90772 0x148402440058146)) (q (w 0xfda012c2e301e6 0xe8400780eb06fa 0xb8c29083530092 0x2dc0008017004a) (w 0x28c23c80b90772 0xb82002c0050056 0xddc07082e90aca 0x141bb81d3000a)))) (q (q (q (w 0x5e0028577001f 0xfc2012c457023d 0x14174800f0362 0x9a42b8400f802e) (w 0xae134804e802f 0x15dc27a8017023d 0x5e00780050002 0x142bb84f50329)) (q (w 0xd7c0684017802e 0x6000802b0832 0x14000851707e1 0x23a000c00f002e) (w 0x600084a3000a 0x7b2002c16707d9 0x4013400f85da 0x62c0ae8032802f))) (q (q (w 0xfb403680ed0bd2 0x10623980e08057 0x382022c15d0ac5 0x5e00b800109f2) (w 0xfb2018c03107d9 0x424d40478566 0xc842094001802e 0x12e2d58352802f)) (q (w 0x93a026c1b107d9 0x58c179404f8ba6 0x18e08883ec80a7 0xfb2032c0ed07d9) (w 0x3c41f6403b8076 0xde01b83ec80d3 0xfb2036c13707d9 0x3bc1f64071827a))))) (q (q (q (q (w 0x1de09583ee80eb 0xfb201ec03d07d9 0x5241f6407f8296 0x24609583f08103) (w 0x55a04ac4d507d9 0x9641f6409d8256 0x28607283ec813f 0xfb2051c5df07d9)) (q (w 0x11ac1f640a98aae 0x3962f483ec8163 0xfb2076c4a107d9 0x4d41f640ef8bea) (w 0x3d62eb83ec81e3 0xfb207dc5e507d9 0x71c1f640fd896a 0x41e09585f281ff))) (q (q (w 0xfb2085c60507d9 0x4ac156410d843e 0x44e16883ec8223 0xfb2094c5c307d9) (w 0xc3c1f64135892e 0x4e60c183ec826f 0xfb209dc2cb07d9 0xac41f6413d857a)) (q (w 0x51e1c883ec828b 0xfb2099c13307d9 0x9141f6414983c6 0x53612f83ec8297) (w 0xfb2095c12b0365 0xd441f64155830e 0x56610383ec82af 0xfb205dc0bb07d9)))) (q (q (q (w 0x13c1f640338066 0x58e0098418809f 0x9920b3c00107c5 0x3820b7c49b0432) (w 0x5c12441718636 0x5e60b781750812 0x5e41b0832300dd 0x5e6171802e80df)) (q (w 0x7740bec06f02de 0x61e11983948307 0x40617181010a59 0x131a07bc0f701b5) (w 0x3740bd807902e6 0x4040c180b706c2 0x1e60bb816f00de 0x354083825300a5))) (q (q (w 0xb8c03c85ef01ae 0x5dc0b7806f02fa 0xd410181f280a7 0x38404e831b044a) (w 0x14c1e780570302 0xc8c0b183610326 0x4c025817d05c6 0x1bc0bb816f0306)) (q (w 0x12e174804c806b 0xae404d827904d9 0x244070404d8592 0xd4176824c80a7) (w 0x15e204803509e6 0xd412681750aed 0x15c1b0803500a6 0xd6204803509e6)))))) (q (q (q (q (q (w 0x42a029c39b0261 0x19c03280470266 0x11e01a816707f6 0x9d202bc03507f5) (w 0x882000c001078e 0x1dc0008067019a 0x602b8019008e 0xd240b3404780a2)) (q (w 0x15c023800100ae 0x82401c8020808f 0x16bc03383b10b62 0x40b3804700ae) (w 0xd400283fa8003 0x400b839f023e 0xefc014816a800b 0x86209832304aa))) (q (q (w 0xf4a01cc50507a9 0xe7c19180e106c6 0x140b3803507f6 0xae01b802a800b) (w 0x3bc0c6815d0065 0x59c0328067006e 0x110a01bc00500ae 0x4ba023c26904fa)) (q (w 0x9c110405185c6 0x59c0158001002e 0x5e002803507f6 0x5040fb84bb0041) (w 0x420980470832 0x1401a83fb02ce 0x1aa010c017084a 0xd7400b80210636)))) (q (q (q (w 0x1740a04021884a 0xd41fd81670042 0x32401c4017802e 0x45421381090256) (w 0x1441fd40218286 0x12540478067006a 0x102400b80370042 0x59c002803507f6)) (q (w 0x2dc1d540058002 0xd400283fb02ce 0xd7c0428170802f 0x30c0628321018e) (w 0xfec0b180010826 0x5c0b38035000a 0x89c01d804e8003 0x102002c00100c6))) (q (q (w 0xc5416d4017804e 0x109400082e7026e 0x18c032806d027e 0x72a010c001002e) (w 0x5c0108359028a 0x14218800100c6 0x861fe800e800b 0xb2415c83090745)) (q (w 0x21c0e7833b02fe 0xeec00040278002 0xd60ad80008057 0x201bc15f0001) (w 0x18c0004039821e 0x11e04380008083 0x2027c0890001 0x20c00040518376))))) (q (q (q (q (w 0x18e0de800080af 0x2032c1c10001 0x73c000406b837e 0x1e60e1800080df) (w 0x2041c1610001 0xcfc0004085836e 0x2260548000810f 0x2047c0b10001)) (q (w 0x16fc000401d803a 0x27625880008137 0x2054c5f70001 0x38c00040b186f2) (w 0x31e1c28000818b 0x2064c0fd0001 0x43400040cd875a 0x35e2a1800081ab))) (q (q (w 0x206ec3b50001 0xb4c00040e38252 0x3f609b800081df 0x200fc01f0001) (w 0x2f400041078272 0x4260ec8000817b 0x2085c11b0001 0xb34000410d868e)) (q (w 0x46e1808000821f 0x2094c1850001 0xf14000412b82ca 0x4c61ab8000825f) (w 0x2099c13d0001 0x90400041378292 0x26604c80008273 0x209ec14b0001)))) (q (q (q (w 0x5540004145829a 0x52e11180008293 0x2045c08b0001 0xf5c000414d82b2) (w 0x5660d2800082ab 0x20adc4990001 0x25406d40018176 0x8200ec14b003a)) (q (w 0xbb400b4021800a 0xec1144095800a 0x45c029403b8132 0x20c0a8822080a7) (w 0x45c17282ed00a6 0x5a002c005012a 0xb9c04440178936 0xfe0c9803e80a7))) (q (q (w 0x22401dc03b002d 0x232044c00505ce 0x10404480dd02b2 0x3a2044c017000a) (w 0x22406c839b0076 0x4e201dc017000a 0xb9401d808301ca 0x1600b80050112)) (q (w 0x4f40a980430165 0x494099801f01ea 0x3f40298135007a 0x3a00fc2e70082) (w 0x534010801f08aa 0xfc1fd400f800a 0x14413b401f8082 0x53400880ed05ca)))))))))) (q (q (w 0x25400f8147013e 0x98a007c005001e 0x254002814d08aa 0x3e00f800f02da) (w 0x2dc06b81ff0181 0x12007c005001e 0x2a2002c00f026e 0x982007c07f0102)) (q (w 0x12c00240118126 0x860ba8004803f 0x38c01085770021 0x38c2bb82608023) (w 0x3b8042 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,113257348980782),(2,1884206),(3,118205755318287),(4,581901642010853766051817324575),(7,824257149978943534),(8,819752999052009518),(9,1761313),(10,70427492918818678030581896),(11,1884342),(12,13893034107),(13,12148154512),(14,93468824289326),(15,128656752926766),(16,1695790),(18,1040455772629057646),(19,120410349068445),(21,100066967896179),(23,15503999022),(24,9731956782),(25,833264898251276334),(26,12282405043),(27,12148170866),(28,15772000427),(29,97866870603822),(32,15771983918),(34,824258247879999602),(35,14698127515),(36,581901641457230741620535795826),(38,66196584677129196416483443),(39,14698143899),(40,12013887643),(43,10671595675),(47,17594266599438),(49,12617924778),(50,12617859226),(52,15503515694),(53,12617924762),(54,96768433111086),(55,1548445),(56,93469629595694),(58,127005875298350),(59,15435948079),(60,11946770586),(65,12282388594),(66,12685041835),(67,100616455241842),(69,129204898603122),(71,129203757498414),(72,15704383535),(73,12214788211),(75,121508115734677),(76,14362992823),(77,14698234013),(78,12416622746),(80,1040428282355720238),(81,11812552750),(82,17594266632214),(83,17594266632206),(84,100617327837352),(85,69519949774139553869062166),(86,127007553347743),(88,101167352037490),(92,10604478497),(94,12281856078),(95,15704932475),(96,10470228001),(97,10470162465),(98,101167352086678),(99,15168086130),(100,101716369686574),(102,127008022913138),(104,113811735363694),(105,119858982183022),(106,846769099258085422),(107,10738720925),(111,981902929555538035),(112,8188248174),(113,129204562903086),(114,118209782366254),(119,14698152095),(120,11812397102),(123,101716906573991),(125,128104447197230),(127,127008761110574),(128,129208119533682),(129,87421510402193),(131,824257148502597678),(132,15772434605),(133,100615649935474),(134,6567594858835437936654),(135,6567594876428630622239),(136,8633846428353745231919),(137,127558852730926),(138,129208120172658),(139,15704973435),(140,495439944778072078),(141,12282093682),(142,1040449723436286066),(143,14362296430),(145,100065759068192),(147,15503999127),(148,13356163186),(149,100067169353843),(150,113260301246479),(151,1040440377856041074),(152,12349530226),(155,12282224686),(156,1017933376915955826),(157,127007485935662),(160,10200932384),(162,129208119599150),(164,1040432131183296558),(166,14429708334),(167,3758489632),(170,127004264259630),(171,127005002817582),(172,100616723734642),(173,120407194779790),(177,704545),(180,115461137539186),(186,15503843374),(188,129208119345198),(195,71032915316054894205812850),(204,86871619608606),(205,355810211233259542),(209,119854687215726),(220,15705260155),(226,67078128787503),(228,15704416366),(234,117659958984814),(238,3691372576),(240,128656685875318),(242,648578824783085582),(243,15503999119),(244,126452025417838),(250,8117414156033902870561),(263,8671010166568365187224),(266,1053962171786944566),(277,1053962723422486682),(279,113810125045913),(298,13825605713),(299,127006882013353),(304,128654806794350),(314,8188248111),(315,1017933376915914866),(318,12415524896),(321,70730204155713530868023338),(339,1058472919313989746),(349,986405979695562867),(362,481939042305957930),(367,8634062633025789968498),(368,14362271859),(369,129208120270962),(371,15436898419),(372,15705333875),(377,134155586650226),(381,927825091356909600),(386,977382834770772112),(396,134705409581170),(404,124808731189362),(409,12215058489),(418,1058473471284658290),(426,120411020517490),(436,100065222270992),(439,824250001340620832),(443,15704481907),(445,14630740083),(459,126458199466099),(461,15436013683),(466,981902930159788147),(475,1058473471284396146),(476,10604445729),(483,126454441369630),(484,120410952818802),(495,117658348347422),(511,128655075237994),(526,119858982215770),(550,14497276047),(568,14362787959),(572,10604380193),(582,113261912449102),(593,1491063),(605,10671562897),(661,12282306713),(672,10738720922),(678,127005942538393),(685,10671570977),(693,972895730301067417),(723,113810125045910),(731,824246703410585742),(733,15638143153),(741,15638143144),(748,495422350444281870),(752,15638077608),(753,14362542169),(757,3758481440),(760,12349530255),(771,118209849516198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x123416f82d50839 0xb7401d847107fe 0x1ac071838905e6 0x1e408280210022) (w 0x784020801e8023 0x7e049804106ee 0x474105825701e1 0x6e423881e08077)) (q (w 0xca4115803b007b 0x7c06a8175005e 0x440028041010a 0x1b201fc02b0077) (w 0xec032812100d2 0x3412b4043800a 0x10c06d801d0142 0x1401f8011006e))) (q (q (w 0x3ec2e540118076 0x7541aa83c90226 0x1040088051017e 0x7c00280210002) (w 0xb7414180e0803b 0x14405f8105005e 0x8400080410022 0x7600e801f000a)) (q (w 0x1200fc0470171 0x54a010c01d0276 0x514051812b04ae 0x740348071001a) (w 0x4ec0f04037800a 0xddc049801d000a 0x178c1ba4037806e 0x25c067807b0666)))) (q (q (q (w 0x5e41c7803d0592 0x1134031831908e2 0xbe42dd8121024a 0x95c17a80db0342) (w 0xc400680030036 0x1a401780a300e2 0xdc00e80110042 0x3242f84003800a)) (q (w 0x10403680650242 0x1d407f82e9011e 0x53a006c0050006 0x41c0c5818f08f2) (w 0x52409f800f001a 0x1d4174804100da 0x36002800301fe 0x2c404e811b0065))) (q (q (w 0x2941ef400f80ea 0x7bc135801f01c2 0x4bc17a816905fe 0x1f408d81290066) (w 0xc8402a80e5001e 0x20c04380b1022e 0x3fc00682e3017a 0xe002800300ea)) (q (w 0x5d4028800104c1 0x440aa817902ae 0xc0a6800508e2 0x1608c84128003) (w 0x600181370001 0x1bc026400383ba 0x3e13a8000801b 0x83a008c5eb0001))))) (q (q (q (q (w 0xc1fd40098012 0x6e013809a8007 0x17c079805506dd 0x760018001025a) (w 0x17ac0c7854d0331 0x760008003003a 0x4073827d0c0d 0x1c084810d0152)) (q (w 0xc000801d05ce 0xe6c000832301c2 0x14ac0a04007803a 0x424087803501b6) (w 0x31200fc00105ce 0xbec03085eb031e 0xb9c0848001003e 0xc8c070801d0006))) (q (q (w 0x7400383970002 0xd6c070400787c6 0x419181c8803b 0xc0688007800e) (w 0x2600483a4803f 0xc003801f05c2 0x7c1748024803f 0x7a400180070032)) (q (w 0x6600180070032 0xc0488009000d 0x26400c800100ee 0x1e1f18003000e) (w 0x2dc05c80470019 0x3a004c0070026 0xdec003816306ca 0x82c06f40078012)))) (q (q (q (w 0xd9402781a28013 0x50c091400d82c6 0x2d401185d8801f 0x40a1800f00b6) (w 0x3e003802b020a 0x1c007804f01a5 0x181c00d8304801f 0x2e1bd800b089a)) (q (w 0x2c15d821d0009 0x40c05785a706f6 0x7403380b50046 0x19c2d3810304aa) (w 0x7a2002c00f000e 0x19c027837b0012 0x13c007837b023e 0x41918007000a))) (q (q (w 0x1c0068540800b 0x41918005016e 0xee41998010800b 0x260c78130800f) (w 0xee4002800b8022 0x15403e810a801b 0x2f4000819b014e 0x34003400f800a)) (q (w 0x4016800e800f 0x452006c005017a 0x15c2ad400f800a 0x1440c340118182) (w 0x49c0ad80b504ee 0x4e00282e303ce 0x419980110bd5 0x242f54011800e)))))) (q (q (q (q (w 0x1400580108013 0x19c08d80b28017 0x4400580b7000a 0x3e42f04007800e) (w 0x2b41048345054e 0x24001400b800a 0x122004c001000a 0x1c1db81e7002a)) (q (w 0x36c075800505c6 0xb8c0808109018e 0x2405c8479016e 0x1640c980ab000a) (w 0x240b183fb06da 0x1a008c3e30002 0x11407b401580c2 0xe400a80870312))) (q (q (w 0x1c002808302b2 0x2600480b90022 0x2f2006c00d0005 0x1408b8001038a) (w 0xf1c06683de8023 0x14001800d0022 0x44404d40038012 0x107c02382c903ea)) (q (w 0x2e4000837f00de 0xc23c8009084e 0x24000809101c2 0xc0b183fb06da) (w 0xc1af8162801b 0x244006811701c2 0x8ba001c0090002 0x3c0094009809e)))) (q (q (q (w 0xcd2005c0030016 0xe4c21381e50606 0xda40a7400d8286 0x104c0a1800d0052) (w 0x407780cb04aa 0x24001800b000e 0x852004c003000e 0x2c004800103ba)) (q (w 0x425182748013 0x12ec06140018012 0x1c00080b701ae 0xb92000c0170006) (w 0x1cc2b581390116 0x46c09480f30b6e 0x114027819f01b6 0x174043810b0312))) (w 0x1400180010106 0xe 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h48 h67 h95 h126 h128 h136
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u67 Z1781 67),Z4047,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z634,(R u98 Z2161 98),Z634,Z634⟩,⟨(R u82 Z1012 82),Z2700,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1375,(R u63 Z3139 63),Z1375,Z1375⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1880,Z4127,(R (R Z298 u66 66) u69 69)⟩,⟨Z723,(R u60 Z2233 60),Z723,Z723⟩,⟨(R u82 Z1113 82),(R u63 (R u56 Z2814 56) 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R u63 Z3247 63) u64 64) u191 191),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z395,(R Z1979 u167 167),Z395,Z395⟩,⟨(R u32 Z789 32),(R u126 Z2361 126),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u32 Z1190 32),Z2947,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3912,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z546 67),Z2064,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z948,(R (R (R Z2513 u17 17) u33 33) u50 50),Z948,Z948⟩,⟨Z1274,(R u63 (R u60 Z3025 60) 63),Z1274,Z1274⟩,⟨(R u63 Z1573 63),Z3971,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u67 Z1791 67),(R (R Z4056 u48 48) u112 112),(R u67 (R u65 Z125 65) 67)⟩,⟨Z660,(R Z2195 u171 171),Z660,Z660⟩,⟨Z1038,Z2736,Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u128 (R u126 Z3216 126) 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z310,(R (R Z1900 u69 69) u97 97),(R (R Z4138 u48 48) u112 112),Z310⟩,⟨(R Z749 u143 143),(R (R Z2275 u112 112) u124 124),(R Z749 u143 143),(R Z749 u143 143)⟩,⟨Z1126,(R u63 Z2821 63),Z1126,Z1126⟩,⟨Z1447,Z3560,Z1447,Z1447⟩⟩,⟨⟨Z404,(R Z2006 u111 111),Z404,Z404⟩,⟨Z805,(R u126 Z2365 126),Z805,Z805⟩,⟨Z1211,(R (R Z2960 u123 123) u125 125),Z1211,Z1211⟩,⟨(R u32 Z1503 32),Z3924,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R u67 Z556 67),Z2102,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z952,(R (R (R Z2539 u81 81) u97 97) u114 114),Z952,Z952⟩,⟨(R u82 Z1316 82),(R u63 Z3035 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R u32 Z1631 32) u64 64) u160 160),Z4017,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R (R u32 Z1631 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u98 Z1836 98),Z4104,(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z670 u69 69) u73 73),Z2211,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1064,(R (R Z2750 u119 119) u125 125),Z1064,Z1064⟩,⟨(R u32 Z1400 32),(R u63 Z3237 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u67 Z332 67),(R u98 Z1936 98),(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R Z774 u95 95) u111 111),Z2309,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R Z1154 u151 151),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R Z1468 u157 157),Z3773,(R Z1468 u157 157),(R Z1468 u157 157)⟩⟩,⟨⟨Z498,Z2011,Z498,Z498⟩,⟨(R (R Z829 u96 96) u112 112),(R u63 Z2394 63),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u60 Z2968 60),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u126 Z1546 126),Z3935,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z607,(R (R Z2116 u73 73) u97 97),Z607,Z607⟩,⟨(R u67 Z962 67),(R (R Z2641 u119 119) u123 123),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u82 Z1325 82),(R (R (R u60 Z3093 60) u64 64) u188 188),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1739 98),Z4029,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u98 Z1841 98),(R (R Z4115 u48 48) u112 112),(R u67 Z175 67)⟩,⟨Z706,(R (R Z2222 u111 111) u123 123),Z706,Z706⟩,⟨(R u82 Z1103 82),(R u126 Z2788 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R u63 Z3242 63),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩,⟨⟨(R u67 Z344 67),(R u98 Z1943 98),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z780 32),(R (R Z2325 u111 111) u125 125),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2912,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1481,Z3902,Z1481,Z1481⟩⟩,⟨⟨Z531,(R u56 Z2030 56),Z531,Z531⟩,⟨(R u82 Z910 82),(R u63 Z2401 63),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1259 u17 17),(R (R Z3015 u114 114) u124 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z3964,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨Z616,(R u98 Z2152 98),Z616,Z616⟩,⟨(R u82 Z1000 82),Z2647,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1363 u155 155),(R u63 Z3135 63),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z1777,Z4040,Z1777,Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u67 Z1782 67),Z4053,(R u67 (R u65 Z115 65) 67)⟩,⟨Z647,Z2170,Z647,Z647⟩,⟨Z1021,Z2708,Z1021,Z1021⟩,⟨Z1381,(R u63 Z3140 63),Z1381,Z1381⟩⟩,⟨⟨Z300,Z1881,Z4128,Z300⟩,⟨Z724,Z2253,Z724,Z724⟩,⟨(R u82 Z1114 82),(R u63 (R u56 Z2815 56) 63),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1443 u96 96) u124 124),Z3325,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩⟩,⟨⟨Z399,(R Z1982 u167 167),Z399,Z399⟩,⟨(R u32 Z791 32),Z2362,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2948,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3918,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z547 67),Z2091,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u67 Z949 67),Z2525,(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z3029 63),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R Z3972 u48 48) u112 112),(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R (R u32 Z1628 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u67 Z1792 67),Z4059,(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z665 u69 69) u73 73),Z2198,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1051,Z2745,Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),(R u128 (R u126 Z3217 126) 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z314,(R (R Z1901 u69 69) u97 97),Z4153,Z314⟩,⟨Z751,(R Z2299 u173 173),Z751,Z751⟩,⟨Z1129,(R u63 Z2823 63),Z1129,Z1129⟩,⟨Z1456,Z3639,Z1456,Z1456⟩⟩,⟨⟨Z405,(R (R Z2008 u111 111) u119 119),Z405,Z405⟩,⟨Z808,(R u126 Z2374 126),Z808,Z808⟩,⟨Z1214,(R (R Z2961 u123 123) u125 125),Z1214,Z1214⟩,⟨(R u126 Z1533 126),Z3928,(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩,⟨⟨Z557,(R (R Z2112 u73 73) u97 97),Z557,Z557⟩,⟨(R u67 Z953 67),Z2594,(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R u82 Z1319 82),(R u63 Z3036 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4018,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u98 Z1837 98),(R (R Z4105 u48 48) u112 112),(R u67 (R u65 Z130 65) 67)⟩,⟨Z701,(R (R Z2217 u111 111) u123 123),Z701,Z701⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2752 u119 119) u125 125),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R u63 Z3238 63),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩,⟨⟨(R u67 Z333 67),(R u98 Z1937 98),(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R Z775 u95 95) u111 111),Z2311,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1156,(R (R (R u56 Z2881 56) u64 64) u184 184),Z1156,Z1156⟩,⟨(R Z1470 u157 157),Z3896,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u56 Z2014 56),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2396 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u60 Z2969 60),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3940,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z610,(R u98 Z2145 98),Z610,Z610⟩,⟨(R u67 Z963 67),(R (R Z2642 u119 119) u123 123),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u82 Z1328 82),(R (R (R u60 Z3094 60) u64 64) u188 188),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4034,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z184,Z1850,Z4118,Z184⟩,⟨Z720,Z2223,Z720,Z720⟩,⟨(R u82 Z1107 82),(R (R Z2802 u114 114) u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u60 Z1414 60),(R u63 Z3243 63),(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨(R u67 Z345 67),(R u98 Z1944 98),(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z782,(R (R Z2326 u111 111) u125 125),Z782,Z782⟩,⟨(R (R Z1180 u95 95) u119 119),Z2917,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1490,Z3906,Z1490,Z1490⟩⟩,⟨⟨(R u67 Z543 67),Z2041,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 Z2402 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1262,(R u63 (R u60 Z3019 60) 63),Z1262,Z1262⟩,⟨(R u63 Z1569 63),Z3965,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z617,(R u98 Z2154 98),Z617,Z617⟩,⟨(R u82 Z1007 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1364 u155 155),(R u63 Z3136 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨Z1778,(R (R Z4041 u48 48) u112 112),Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1789,Z4054,(R u67 (R u65 Z116 65) 67)⟩,⟨Z648,(R Z2191 u171 171),Z648,Z648⟩,⟨Z1023,(R Z2726 u181 181),Z1023,Z1023⟩,⟨(R Z1388 u95 95),(R u128 (R u126 Z3214 126) 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z308,Z1886,(R (R Z4135 u48 48) u112 112),Z308⟩,⟨(R Z747 u143 143),Z2258,(R Z747 u143 143),(R Z747 u143 143)⟩,⟨(R u82 Z1115 82),(R u63 Z2817 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1445 u96 96) u124 124),Z3328,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩,⟨⟨Z400,(R Z1983 u167 167),Z400,Z400⟩,⟨(R u32 Z794 32),(R u126 Z2363 126),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u56 Z1192 56),Z2958,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1500,Z3919,Z1500,Z1500⟩⟩,⟨⟨Z548,Z2093,Z548,Z548⟩,⟨Z950,(R (R (R Z2537 u81 81) u97 97) u114 114),Z950,Z950⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z3030 63),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R (R (R u32 Z1629 32) u64 64) u160 160),Z3975,(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R (R u32 Z1629 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u98 Z1826 98),Z4060,(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z666 u69 69) u73 73),Z2200,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1053,(R (R Z2747 u119 119) u125 125),Z1053,Z1053⟩,⟨(R (R Z1393 u95 95) u123 123),(R u128 (R u126 Z3218 126) 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z320,(R (R Z1903 u69 69) u97 97),Z4155,Z320⟩,⟨Z755,(R Z2300 u173 173),Z755,Z755⟩,⟨(R Z1151 u151 151),(R u63 Z2824 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨Z1457,Z3641,Z1457,Z1457⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2009 u111 111) u119 119),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z826 u96 96) u112 112),(R u126 Z2375 126),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2964 u123 123) u125 125),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u126 Z1535 126),Z3930,(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩,⟨⟨(R u67 Z558 67),(R (R Z2114 u73 73) u97 97),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u67 Z960 67),(R Z2615 u179 179),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u82 Z1322 82),(R u63 Z3037 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1735 98),(R (R Z4025 u48 48) u112 112),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u98 Z1839 98),Z4108,(R u67 Z139 67)⟩,⟨Z703,(R (R Z2219 u111 111) u123 123),Z703,Z703⟩,⟨(R (R Z1072 u69 69) u81 81),Z2753,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u60 Z1404 60),(R u63 Z3239 63),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z336,(R u98 Z1938 98),Z336,Z336⟩,⟨(R (R Z776 u95 95) u111 111),Z2320,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1176 u95 95),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1473 u157 157),Z3897,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z512,(R u56 Z2021 56),Z512,Z512⟩,⟨(R u82 Z906 82),(R u63 Z2398 63),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R u126 Z2997 126),Z1235,Z1235⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z3952 u48 48) u112 112),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨Z612,(R u98 Z2148 98),Z612,Z612⟩,⟨(R u82 Z997 82),(R (R Z2645 u119 119) u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R (R (R u60 Z3096 60) u64 64) u188 188),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1746,Z4038,Z1746,Z1746⟩⟩⟩,⟨⟨⟨Z287,Z1852,Z4121,Z287⟩,⟨Z721,(R u60 Z2226 60),Z721,Z721⟩,⟨(R u82 Z1108 82),(R u63 (R u56 Z2808 56) 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1423,(R u63 Z3244 63),Z1423,Z1423⟩⟩,⟨⟨Z346,(R u98 Z1948 98),Z346,Z346⟩,⟨(R u32 Z783 32),(R (R Z2328 u111 111) u125 125),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2938 u185 185),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3908,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z544,Z2044,Z544,Z544⟩,⟨Z917,Z2488,Z917,Z917⟩,⟨Z1265,(R u63 (R u60 Z3023 60) 63),Z1265,Z1265⟩,⟨(R u63 Z1571 63),Z3969,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z618,(R u98 Z2157 98),Z618,Z618⟩,⟨(R u82 Z1009 82),Z2683,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1366 u155 155),(R u63 Z3137 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R u67 Z1779 67),Z4044,(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u67 Z1790 67),Z4055,(R u67 (R u65 Z117 65) 67)⟩,⟨Z654,(R Z2193 u171 171),Z654,Z654⟩,⟨Z1027,Z2732,Z1027,Z1027⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 (R u126 Z3215 126) 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z309,Z1892,(R (R Z4136 u48 48) u112 112),Z309⟩,⟨(R Z748 u143 143),(R (R Z2270 u112 112) u124 124),(R Z748 u143 143),(R Z748 u143 143)⟩,⟨(R u82 Z1121 82),(R u63 Z2820 63),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3496,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z401,(R (R Z2005 u111 111) u119 119),Z401,Z401⟩,⟨Z804,Z2364,Z804,Z804⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2959 u123 123) u125 125),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u32 Z1501 32),Z3923,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u67 Z555 67),Z2096,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u67 Z951 67),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z3031 63),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z3976,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u98 Z1827 98),Z4103,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),Z2205,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1058,(R (R Z2748 u119 119) u125 125),Z1058,Z1058⟩,⟨Z1394,(R u126 (R Z3228 u125 125) 126),Z1394,Z1394⟩⟩,⟨⟨(R u67 Z331 67),(R u98 Z1932 98),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R Z773 u95 95) u111 111),Z2307,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R Z1153 u151 151),(R u63 Z2826 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1467,Z3756,Z1467,Z1467⟩⟩,⟨⟨Z497,(R (R Z2010 u111 111) u119 119),Z497,Z497⟩,⟨(R (R Z827 u96 96) u112 112),(R Z2377 u112 112),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2965,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u126 Z1536 126),(R (R Z3931 u48 48) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩,⟨⟨(R Z561 u73 73),(R (R Z2115 u73 73) u97 97),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z961,(R Z2616 u179 179),Z961,Z961⟩,⟨(R u82 Z1323 82),(R (R (R u60 Z3092 60) u64 64) u188 188),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1736 98),Z4028,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u98 Z1840 98),Z4109,(R u67 Z172 67)⟩,⟨Z704,(R (R Z2221 u111 111) u123 123),Z704,Z704⟩,⟨(R (R Z1074 u69 69) u81 81),(R u126 Z2787 126),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R u63 Z3240 63),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩,⟨⟨(R u67 Z343 67),(R u98 Z1942 98),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z777,(R (R Z2323 u111 111) u125 125),Z777,Z777⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1478,Z3901,Z1478,Z1478⟩⟩,⟨⟨Z522,(R u56 Z2027 56),Z522,Z522⟩,⟨(R u82 Z907 82),(R u63 Z2399 63),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1248,(R u126 Z2998 126),Z1248,Z1248⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3963,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨Z613,(R u98 Z2151 98),Z613,Z613⟩,⟨(R u82 Z998 82),(R (R Z2646 u119 119) u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1341,(R (R (R u60 Z3097 60) u64 64) u188 188),Z1341,Z1341⟩,⟨Z1763,Z4039,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z288,Z1866,(R (R Z4124 u48 48) u112 112),Z288⟩,⟨Z722,(R u60 Z2231 60),Z722,Z722⟩,⟨(R u82 Z1109 82),(R u63 (R u56 Z2811 56) 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1428,(R u63 Z3246 63),Z1428,Z1428⟩⟩,⟨⟨Z389,Z1958,Z389,Z389⟩,⟨(R u32 Z785 32),Z2329,(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1182,Z2946,Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3909 u48 48) u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z545,(R (R Z2063 u112 112) u120 120),Z545,Z545⟩,⟨Z935,Z2499,Z935,Z935⟩,⟨Z1268,(R u63 (R u60 Z3024 60) 63),Z1268,Z1268⟩,⟨(R u63 Z1572 63),Z3970,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z628,(R u98 Z2160 98),Z628,Z628⟩,⟨(R u82 Z1011 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1370,(R u63 Z3138 63),Z1370,Z1370⟩,⟨Z1780,Z4045,Z1780,Z1780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
