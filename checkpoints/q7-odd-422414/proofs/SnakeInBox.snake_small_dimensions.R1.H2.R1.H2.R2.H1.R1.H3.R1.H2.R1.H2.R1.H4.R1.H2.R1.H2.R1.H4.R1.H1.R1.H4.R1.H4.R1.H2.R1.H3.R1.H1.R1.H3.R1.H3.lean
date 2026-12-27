import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2342736 : Store4 := (node (node (node (node (node (lf 90119) (lf 12684992683) (lf 105181121517887267174711324) (lf 13087653934)) (node (lf 113810124972175) (lf 106115288604825) (lf 1657386792527724592) (lf 113810124972175)) (node (lf 17044376608787) (lf 4899528713) (lf 3178789) (lf 17044376608787)) (node (lf 53330676293657) (lf 132506252353741) (lf 85771570872336) (lf 53330676293657))) (node (node (lf 9597689991) (lf 1450033) (lf 139103053652125) (lf 1876026)) (node (lf 97317584773263) (lf 106115557138589) (lf 1693419988130267224) (lf 97317584773263)) (node (lf 51131384569883) (lf 99740291233316286277107722) (lf 3375425) (lf 51131384569883)) (node (lf 123705863938193) (lf 981901281160872082) (lf 10200989720) (lf 123705863938193))) (node (node (lf 110512261243017) (lf 132504104607917) (lf 1876195) (lf 15705071722)) (node (lf 14161207443) (lf 106115557105825) (lf 8389566525) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 3539279) (lf 8117414155484147122316)) (node (lf 1417385) (lf 1777875) (lf 123155772080156) (lf 1417385))) (node (node (lf 95118293082253) (lf 12685058197) (lf 1062978719843958954) (lf 16913309820)) (node (lf 10671546503) (lf 1679561) (lf 3449251) (lf 10671546503)) (node (lf 35736342749213) (lf 114363102478478) (lf 3441009) (lf 35736342749213)) (node (lf 11879653513) (lf 123709622395033) (lf 10604134430) (lf 11879653513)))) (node (node (node (lf 1335431) (lf 12684992653) (lf 123709890977949) (lf 475190)) (node (lf 96217938911367) (lf 4094124075) (lf 132506990543024) (lf 96217938911367)) (node (lf 50031738724379) (lf 14027399367) (lf 3244331) (lf 50031738724379)) (node (lf 106113677910173) (lf 123709085524113) (lf 105562780467216) (lf 106113677910173))) (node (node (lf 11208351879) (lf 62126769446957) (lf 1585320401323032608) (lf 933946)) (node (lf 6493974569610265067656) (lf 139101174472861) (lf 1024115) (lf 6493974569610265067656)) (node (lf 103914654638235) (lf 129207314800843) (lf 3522881) (lf 103914654638235)) (node (lf 123708011454617) (lf 6241820693) (lf 119856968712216) (lf 123708011454617))) (node (node (lf 5033287691) (lf 132504104607889) (lf 1612345848116297766) (lf 119860592590926)) (node (lf 954862087250813074) (lf 106115489988768) (lf 139104597410012) (lf 954862087250813074)) (node (lf 1288047087694594062) (lf 15906513101) (lf 3440993) (lf 1288047087694594062)) (node (lf 1368103) (lf 1630359) (lf 131951865233436) (lf 1368103))) (node (node (lf 25840603766799) (lf 31339772796951) (lf 110016824868412175078228012) (lf 983154)) (node (lf 84122774184073) (lf 1876181) (lf 3211529) (lf 84122774184073)) (node (lf 53328528793625) (lf 53331750412361) (lf 3539313) (lf 53328528793625)) (node (lf 1400875) (lf 121510733439179) (lf 475171) (lf 1400875)))) (node (node (node (lf 1335443) (lf 1360112928808026126) (lf 121510733389981) (lf 983094)) (node (lf 7600770206283894702214) (lf 1548349) (lf 7852679219) (lf 7600770206283894702214)) (node (lf 120407060603027) (lf 15638077641) (lf 3522863) (lf 120407060603027)) (node (lf 123705863954585) (lf 8265082710607389065360) (lf 15369109520) (lf 123705863954585))) (node (node (lf 7305658333200028598407) (lf 132503030849709) (lf 123709823844560) (lf 119859653066816)) (node (lf 7674638256168252850312) (lf 1135011022027194524) (lf 942187) (lf 7674638256168252850312)) (node (lf 121506572230805) (lf 8043708269824413548682) (lf 3293509) (lf 121506572230805)) (node (lf 1368227) (lf 14295916693) (lf 10201481240) (lf 1368227))) (node (node (lf 10403029131) (lf 63225610002451) (lf 131957033566376) (lf 138553095848026)) (node (lf 30238650327059) (lf 811075) (lf 1139544861982818492) (lf 30238650327059)) (node (lf 720663361889681550) (lf 15906480269) (lf 3539297) (lf 720663361889681550)) (node (lf 3825541159) (lf 66526963769417) (lf 10940039198) (lf 3825541159))) (node (node (lf 43432789794823) (lf 66524279136309) (lf 139104127639757) (lf 43432789794823)) (node (lf 119309428007049) (lf 56630151012359) (lf 3522841) (lf 119309428007049)) (node (lf 18143888220177) (lf 62128917192721) (lf 3449251) (lf 18143888220177)) (node (lf 783720904639398026) (lf 990912328639266970) (lf 13825761358) (lf 783720904639398026)))) (node (node (node (lf 1006706695) (lf 792729753094504590) (lf 139103322218701) (lf 13825065018)) (node (lf 82209907429036952849072136) (lf 35738221977629) (lf 138554908639444) (lf 82209907429036952849072136)) (node (lf 711654513434574986) (lf 15638012041) (lf 3522871) (lf 711654513434574986)) (node (lf 88521223381137) (lf 8855446076609772716176) (lf 138548129792016) (lf 88521223381137))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 106994141370980030466244642) (lf 13826023502)) (node (lf 1812127763) (lf 1441187618913386528) (lf 745531) (lf 1812127763)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 3244363) (lf 6936696433977169445004)) (node (lf 368681) (lf 16443482325) (lf 10940022812) (lf 368681))) (node (node (lf 11476885643) (lf 3825639445) (lf 7181262891) (lf 138553498501216)) (node (lf 87421443301511) (lf 1859779) (lf 3227907) (lf 87421443301511)) (node (lf 87421510402190) (lf 1504246261309030414) (lf 3539303) (lf 87421510402190)) (node (lf 12416524455) (lf 15101272265) (lf 119857371365406) (lf 12416524455))) (node (node (lf 87420906365063) (lf 66524279136297) (lf 1974385) (lf 87420906365063)) (node (lf 7969822186296669536392) (lf 13893165191) (lf 3440927) (lf 7969822186296669536392)) (node (lf 53328528777233) (lf 132505178595529) (lf 3342715) (lf 53328528777233)) (node (lf 3288702989) (lf 1810525) (lf 933923) (lf 3288702989))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218155) (lf 123709890978005) (lf 113261375242286)) (node (lf 113811198713999) (lf 105565532881064) (lf 1657386792259289136) (lf 113811198713999)) (node (lf 17044376608779) (lf 5973352521) (lf 3260709) (lf 17044376608779)) (node (lf 53330676293649) (lf 123709085556881) (lf 86871082516496) (lf 53330676293649))) (node (node (lf 10134560903) (lf 35737416622097) (lf 8265136760400524181660) (lf 835642)) (node (lf 114909770817679) (lf 139101174472885) (lf 1693419988130267192) (lf 114909770817679)) (node (lf 85837127663781805736280084) (lf 129206509478091) (lf 3440961) (lf 85837127663781805736280084)) (node (lf 123708011454621) (lf 1744981) (lf 10201022488) (lf 123708011454621))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 1908965) (lf 933955)) (node (lf 14161240211) (lf 869298094524989600) (lf 8389369917) (lf 14161240211)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 3244381) (lf 8117414157133615890572)) (node (lf 1482921) (lf 1777815) (lf 15369207836) (lf 1482921))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 129758144315562) (lf 933990)) (node (lf 1253401) (lf 1745097) (lf 3482023) (lf 1253401)) (node (lf 53328528793629) (lf 114363102445710) (lf 3457393) (lf 53328528793629)) (node (lf 15637815465) (lf 1794139) (lf 138549069316126) (lf 15637815465)))) (node (node (node (lf 1597575) (lf 1433647) (lf 139103053766869) (lf 12885426230)) (node (lf 113810124955783) (lf 4094124059) (lf 132506722107568) (lf 113810124955783)) (node (lf 87421711769747) (lf 14564270279) (lf 3326251) (lf 87421711769747)) (node (lf 123705863954589) (lf 132505178546321) (lf 13087408144) (lf 123705863954589))) (node (node (lf 13355835527) (lf 62126769446953) (lf 1585320401054597152) (lf 983098)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 1024107) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 120410416439435) (lf 3547567) (lf 121506840682651)) (node (lf 123708011454609) (lf 14564368595) (lf 123155503644696) (lf 123708011454609))) (node (node (lf 2885902347) (lf 7084346957107568115856) (lf 1612345848116068390) (lf 13825359950)) (node (lf 954862087519248530) (lf 106115221553312) (lf 139104597409980) (lf 954862087519248530)) (node (lf 1288047087694561294) (lf 14027432077) (lf 3473761) (lf 1288047087694561294)) (node (lf 56628540203047) (lf 118761350283414) (lf 10469916700) (lf 56628540203047))) (node (node (lf 43432789811215) (lf 1396146674501828630) (lf 139104396091627) (lf 16912449650)) (node (lf 101715094462613) (lf 1026937276964864194) (lf 3326217) (lf 101715094462613)) (node (lf 35736342749201) (lf 62128917192783) (lf 3252619) (lf 35736342749201)) (node (lf 90068884532266470469812234) (lf 121510733373595) (lf 1335354) (lf 90068884532266470469812234)))) (node (node (node (lf 1597587) (lf 97318524510351) (lf 139103053766813) (lf 12885426234)) (node (lf 7600842263877932630150) (lf 35738222026805) (lf 2007157) (lf 7600842263877932630150)) (node (lf 120407060603019) (lf 14027399305) (lf 3359031) (lf 120407060603019)) (node (lf 106113677910161) (lf 8855378520966094717072) (lf 128652524994576) (lf 106113677910161))) (node (node (lf 9740205152083657170950) (lf 106114751783081) (lf 123709823844512) (lf 123158187999296)) (node (lf 7674638256168252833928) (lf 1581121) (lf 942171) (lf 7674638256168252833928)) (node (lf 103914386186381) (lf 8634004080183119200394) (lf 3342661) (lf 103914386186381)) (node (lf 1400995) (lf 14832836821) (lf 10201530392) (lf 1400995))) (node (node (lf 10403045515) (lf 12013813906) (lf 128108407095464) (lf 15369764960)) (node (lf 30238650327047) (lf 1630403) (lf 3162371) (lf 30238650327047)) (node (lf 87971601793174) (lf 1695823) (lf 3309923) (lf 87971601793174)) (node (lf 2751782921) (lf 66526963769369) (lf 10603675678) (lf 2751782921))) (node (node (lf 43433863667727) (lf 35737953558569) (lf 139104127639725) (lf 43433863667727)) (node (lf 6789122479188201341064) (lf 12027736542807803314182) (lf 3391773) (lf 6789122479188201341064)) (node (lf 35736342732825) (lf 123709085573325) (lf 3539321) (lf 35736342732825)) (node (lf 1053936882281627786) (lf 120960977617050) (lf 14631067738) (lf 1053936882281627786)))) (node (node (node (lf 2617319431) (lf 96768768688270) (lf 123709890863261) (lf 14630469690)) (node (lf 97316511015053) (lf 35738221912093) (lf 138554908639412) (lf 97316511015053)) (node (lf 981870491076804746) (lf 8560262142083443769480) (lf 3522875) (lf 981870491076804746)) (node (lf 106113677893785) (lf 14698586323) (lf 85772107743256) (lf 106113677893785))) (node (node (lf 110511187370119) (lf 132504104607919) (lf 125359560868002) (lf 14631329882)) (node (lf 10134659219) (lf 1441187618644951072) (lf 13946297028757492023354) (lf 10134659219)) (node (lf 8117288054694580748428) (lf 7315529805) (lf 3342667) (lf 8117288054694580748428)) (node (lf 10773348927599370633250) (lf 14832803989) (lf 10469457948) (lf 10773348927599370633250))) (node (node (lf 13624369291) (lf 12685090997) (lf 130307900137643) (lf 15705350250)) (node (lf 10671562903) (lf 11953940565911115726914) (lf 3293443) (lf 10671562903)) (node (lf 1318945) (lf 1504245711217672206) (lf 3244397) (lf 1318945)) (node (lf 11342766217) (lf 15101272217) (lf 123155906297886) (lf 11342766217))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 62129454063665) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 927851487757353094) (lf 3473695) (lf 7969822190145161576584)) (node (lf 53330676293661) (lf 132506252353743) (lf 3416479) (lf 53330676293661)) (node (lf 7315267629) (lf 53332555767837) (lf 1335410) (lf 7315267629))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 123709890977997) (lf 119858445107246)) (node (lf 96217938911371) (lf 101716906541208) (lf 132506990739664) (lf 96217938911371)) (node (lf 32437673631771) (lf 7047159881) (lf 3309861) (lf 32437673631771)) (node (lf 88521357631641) (lf 132505178579089) (lf 10939924496) (lf 88521357631641))) (node (node (lf 11208302727) (lf 62126769446959) (lf 1843297) (lf 15704342586)) (node (lf 97316510998665) (lf 106115557073053) (lf 1693419988130136120) (lf 97316510998665)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 3473729) (lf 85837127663781805736280076)) (node (lf 106113677861009) (lf 6241853525) (lf 105563317338136) (lf 106113677861009))) (node (node (lf 900812294652502150) (lf 106114751733905) (lf 1941733) (lf 1597554)) (node (lf 99516339658901) (lf 106115490054320) (lf 139104664527037) (lf 99516339658901)) (node (lf 1302559) (lf 15906480331) (lf 3318163) (lf 1302559)) (node (lf 1482925) (lf 1728711) (lf 10469818396) (lf 1482925))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 129207784521898) (lf 15704408170)) (node (lf 84628054252200188107210772) (lf 1876169) (lf 3514795) (lf 84628054252200188107210772)) (node (lf 18144022437905) (lf 113813011087502) (lf 3482023) (lf 18144022437905)) (node (lf 15637881001) (lf 6241869899) (lf 11678277678) (lf 15637881001)))) (node (node (node (lf 1335435) (lf 1360113478899417102) (lf 121510733455517) (lf 1597494)) (node (lf 113811198697607) (lf 3959775259) (lf 1085497268139327664) (lf 113811198697607)) (node (lf 87421711769739) (lf 15638012103) (lf 3359023) (lf 87421711769739)) (node (lf 88521357598865) (lf 132506252353681) (lf 119856431841296) (lf 88521357598865))) (node (node (lf 13355901063) (lf 62126769446929) (lf 123709890961617) (lf 16912449594)) (node (lf 7674638247921714299016) (lf 139100905906333) (lf 1024091) (lf 7674638247921714299016)) (node (lf 86322065875085) (lf 129206509461643) (lf 3178821) (lf 86322065875085)) (node (lf 352291) (lf 14832804051) (lf 15369175064) (lf 352291))) (node (node (lf 5033517067) (lf 8855234388183685070992) (lf 1908841) (lf 123159932829786)) (node (lf 1237015) (lf 581699) (lf 139104597278908) (lf 1237015)) (node (lf 88521357615247) (lf 15906611405) (lf 3490145) (lf 88521357615247)) (node (lf 96218610196615) (lf 1777753) (lf 10469965852) (lf 96218610196615))) (node (node (lf 43433863553039) (lf 1396146674501730326) (lf 132507057873101) (lf 43433863553039)) (node (lf 119309428007063) (lf 1630279) (lf 3457297) (lf 119309428007063)) (node (lf 53328528793617) (lf 53331750412305) (lf 3375481) (lf 53328528793617)) (node (lf 129204361732267) (lf 120410684874907) (lf 12886237248) (lf 129204361732267)))) (node (node (node (lf 873787397950750854) (lf 792729753094504590) (lf 139103322218709) (lf 548922)) (node (lf 82208726765350394861289480) (lf 35738222026797) (lf 66528306159701) (lf 82208726765350394861289480)) (node (lf 120407194820755) (lf 15638143177) (lf 3424567) (lf 120407194820755)) (node (lf 123705863954577) (lf 8855446076609906966672) (lf 131951059927056) (lf 123705863954577))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 123709823778976) (lf 12885835840)) (node (lf 1204243) (lf 1441187618913452080) (lf 942139) (lf 1204243)) (node (lf 103914386137229) (lf 6241755211) (lf 3162439) (lf 103914386137229)) (node (lf 1466531) (lf 16443449557) (lf 138548666662936) (lf 1466531))) (node (node (lf 11476787339) (lf 1482805) (lf 1925227) (lf 128657893703776)) (node (lf 87421443301523) (lf 1663171) (lf 3187075) (lf 87421443301523)) (node (lf 87971601793166) (lf 1504246261309063238) (lf 3342691) (lf 87971601793166)) (node (lf 3825606697) (lf 15101272277) (lf 105563719991326) (lf 3825606697))) (node (node (lf 87420906365067) (lf 35737953558553) (lf 139104396091597) (lf 87420906365067)) (node (lf 7969714099905612644488) (lf 13893181639) (lf 3359007) (lf 7969714099905612644488)) (node (lf 53328528777241) (lf 132505178595533) (lf 3187075) (lf 53328528777241)) (node (lf 4094009387) (lf 120960977551514) (lf 15033720928) (lf 4094009387)))) (node (node (node (lf 4764852231) (lf 96768768655502) (lf 139103322218653) (lf 15033172026)) (node (lf 97316511015049) (lf 68723839311901) (lf 134705476960436) (lf 97316511015049)) (node (lf 1286173) (lf 1663051) (lf 3277117) (lf 1286173)) (node (lf 123705863938201) (lf 120410819158163) (lf 86871619387416) (lf 123705863938201))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 827491) (lf 15033983072)) (node (lf 10403094675) (lf 106115557171377) (lf 2072701) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 5436448781) (lf 3359055) (lf 8117414157133615939732)) (node (lf 1384611) (lf 16443416725) (lf 105563585773596) (lf 1384611))) (node (node (lf 13624500363) (lf 12416622741) (lf 129758144512202) (lf 933989)) (node (lf 10268893319) (lf 1646787) (lf 3326211) (lf 10268893319)) (node (lf 18144022470681) (lf 114912858300559) (lf 3285391) (lf 18144022470681)) (node (lf 15637749927) (lf 14564270233) (lf 15369224222) (lf 15637749927))) (node (node (lf 113809185431687) (lf 66524816023577) (lf 1657386792527921232) (lf 113809185431687)) (node (lf 7969822190145161560200) (lf 1646665) (lf 3490079) (lf 7969822190145161560200)) (node (lf 35736342700049) (lf 123709085573265) (lf 3383707) (lf 35736342700049)) (node (lf 7315365933) (lf 53332555702301) (lf 16912769148) (lf 7315365933))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 139103322218715) (lf 11677876270)) (node (lf 113810124955787) (lf 4094124083) (lf 132506990739632) (lf 113810124955787)) (node (lf 50029859676187) (lf 5973286921) (lf 3326245) (lf 50029859676187)) (node (lf 88521357631633) (lf 132506252353737) (lf 9664151568) (lf 88521357631633))) (node (node (lf 10134610055) (lf 62125695688721) (lf 1585320401323098144) (lf 16107044922)) (node (lf 114910844559501) (lf 139101174472877) (lf 1693419987324829752) (lf 114910844559501)) (node (lf 88521223397525) (lf 120410282221707) (lf 3506497) (lf 88521223397525)) (node (lf 123705863905425) (lf 5973385237) (lf 13087473688) (lf 123705863905425))) (node (node (lf 1812062219) (lf 132503030800529) (lf 2007269) (lf 16913031292)) (node (lf 117108525703317) (lf 106115490054304) (lf 139104127525053) (lf 117108525703317)) (node (lf 1288047087694594070) (lf 14832771277) (lf 3375457) (lf 1288047087694594070)) (node (lf 1026919682631073954) (lf 1728663) (lf 128653330300956) (lf 1026919682631073954))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 1941613) (lf 16107061360)) (node (lf 84628054252200188107210760) (lf 1745101) (lf 3547567) (lf 84628054252200188107210760)) (node (lf 35736342749209) (lf 1712209) (lf 3506545) (lf 35736342749209)) (node (lf 15637749897) (lf 6107521051) (lf 1335350) (lf 15637749897)))) (node (node (node (lf 1597579) (lf 1360113478899384334) (lf 139103053766861) (lf 933942)) (node (lf 113811198828687) (lf 11584825526706189451290) (lf 7852679267) (lf 113811198828687)) (node (lf 120407194837147) (lf 14564335817) (lf 3457327) (lf 120407194837147)) (node (lf 106113677910169) (lf 8855446076609906966728) (lf 123154966773776) (lf 106113677910169))) (node (node (lf 13356032135) (lf 106114751783085) (lf 123709890896033) (lf 13087801408)) (node (lf 7674638256168252850316) (lf 864795044384964764) (lf 1024059) (lf 7674638256168252850316)) (node (lf 103914386186389) (lf 129207314768011) (lf 3227973) (lf 103914386186389)) (node (lf 811043) (lf 16443416787) (lf 131951596797976) (lf 811043))) (node (node (lf 9597722763) (lf 8855301943827363070096) (lf 66528037642343) (lf 14630666330)) (node (lf 30238650343447) (lf 614467) (lf 139104060407996) (lf 30238650343447)) (node (lf 720663361889681550) (lf 14832738445) (lf 3514795) (lf 720663361889681550)) (node (lf 92370185240710) (lf 66526963769429) (lf 138548935098396) (lf 92370185240710))) (node (node (lf 43432789794827) (lf 1515577) (lf 132507057873069) (lf 43432789794827)) (node (lf 119309428007061) (lf 56630151028807) (lf 3522833) (lf 119309428007061)) (node (lf 53330676293663) (lf 62127843434513) (lf 3424633) (lf 53330676293663)) (node (lf 129204361715851) (lf 120960977617098) (lf 1597603) (lf 129204361715851)))) (node (node (node (lf 1105927) (lf 96768768688294) (lf 123709890928797) (lf 1597498)) (node (lf 82209907429036952849072140) (lf 35738222026781) (lf 139104664330421) (lf 82209907429036952849072140)) (node (lf 120407194820747) (lf 14564270217) (lf 3506487) (lf 120407194820747)) (node (lf 123708011454623) (lf 8855446076609906933904) (lf 9664610320) (lf 123708011454623))) (node (node (lf 92918464454791) (lf 132503030849705) (lf 123709555343520) (lf 12885884992)) (node (lf 1812111379) (lf 1441187618913452064) (lf 876603) (lf 1812111379)) (node (lf 121508719730837) (lf 5167996941) (lf 3162443) (lf 121508719730837)) (node (lf 1859747) (lf 14564368533) (lf 86871887822876) (lf 1859747))) (node (node (lf 13624270987) (lf 4094107701) (lf 7315742795) (lf 15033319520)) (node (lf 10268893331) (lf 1728707) (lf 3195139) (lf 10268893331)) (node (lf 87971601760398) (lf 1504246261309063182) (lf 3359079) (lf 87971601760398)) (node (lf 11879653543) (lf 14564368537) (lf 13087522846) (lf 11879653543))) (node (node (lf 113809185431691) (lf 66524816023607) (lf 139104396091565) (lf 113809185431691)) (node (lf 7969822190145161576596) (lf 13490512007) (lf 3408159) (lf 7969822190145161576596)) (node (lf 35736342732817) (lf 123709085573321) (lf 3219847) (lf 35736342732817)) (node (lf 3020251149) (lf 120410617757850) (lf 15704809578) (lf 3020251149)))) (node (node (node (lf 2617434119) (lf 96218677297294) (lf 139103053717661) (lf 827450)) (node (lf 114908697059465) (lf 95509714816837451367415836) (lf 66528306077753) (lf 114908697059465)) (node (lf 33537051025421) (lf 43435877294091) (lf 3350935) (lf 33537051025421)) (node (lf 106113677893777) (lf 14698569875) (lf 10939990040) (lf 106113677893777))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 893029) (lf 1876163)) (node (lf 10403111059) (lf 106115557171361) (lf 8389566557) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 3457359) (lf 8117414157133615939724)) (node (lf 1482915) (lf 9003002018649834406036) (lf 13087506460) (lf 1482915))) (node (node (lf 86321394720907) (lf 16443187381) (lf 129758144512170) (lf 1876082)) (node (lf 10671546515) (lf 1745091) (lf 3350935) (lf 10671546515)) (node (lf 18144022470673) (lf 114363102478534) (lf 3375473) (lf 18144022470673)) (node (lf 12416589993) (lf 123709622493337) (lf 131951999451166) (lf 12416589993))) (node (node (lf 96217938927759) (lf 106115288703129) (lf 1657386792527921200) (lf 96217938927759)) (node (lf 1269787) (lf 5436416071) (lf 3522847) (lf 1269787)) (node (lf 53328528744465) (lf 132505178595473) (lf 83572547584016) (lf 53328528744465)) (node (lf 11879686315) (lf 68725987057693) (lf 11677417518) (lf 11879686315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa336c36b06a9 0xc241b0466f861e 0x15f42ab467186ca 0x13d62be84f48aaf) (w 0x19d60a386738a42 0xae233bc57d0a41 0x139c29446798ce6 0xaec27285268a53)) (q (w 0x15c42b7467b89fa 0x128c33fc5230cfb 0x1a0e1ee82ea8d03 0x1522342c57d0a19) (w 0x10ac2b7c56f0ae2 0x10aa343c4a50ae3 0x13d42a3468982de 0x151a346c14b0d17))) (q (q (w 0x1514282468f8afa 0x1432282c1bb0a62 0xca41f7450d8cee 0xb5416c845c8cef) (w 0x1a4e1a0866e8d23 0x13fa34ac57d0abd 0x15ac2ad44ff89ce 0x11a616d84690a5e)) (q (w 0x13ea2adc2250575 0x55a34bc50f0aca 0x5ac2c7469981b2 0xc34229469b82de) (w 0x1a7e34b81488d3b 0x1a860b480cf0295 0x1212351c19702ad 0xaa409f46a588d6)))) (q (q (q (w 0x10d41d586928d4f 0x1aa61fa83f30866 0x52a355c46b08b9 0x10da356c2b90ce6) (w 0xaa430946af87c2 0xdec21b46b18c5a 0x1ad606d81528d67 0x55235bc0db02ad)) (q (w 0xaa42f146b9811e 0x153c2a646bb8baa 0x10a435fc5270d7b 0x14fe2b2853e8d83) (w 0x1452361c387086d 0x1a2c21444e189c2 0x44408980148a2b 0x185c2f5861b0d8b))) (q (q (w 0x18ec2f980148d8f 0x18ee36082b88be7 0x17b631785ed0029 0x17d62fa863d0029) (w 0x17ae30b85eb0029 0xbaa31ec2050561 0x10dc20c841506ee 0x105417546c18866)) (q (w 0x81c16446c98832 0x1a0a365c2a7099e 0x23c32443d787ae 0x138c28746058c0a) (w 0x1926292820f0a1f 0xbaa341c18f0d69 0x4c08c46cd86e6 0xb5c1f746cf801e))))) (q (q (q (q (w 0x19fc25246d185aa 0x9b427285168da7 0x111c26444e589fa 0x138427c44fd888a) (w 0x120c27385688a2f 0x18342f380148dab 0x183627385108bcf 0xa9c36bc22f0591)) (q (w 0x1b6e20782ea8db3 0xb6a043c08702a9 0x111c26546dd8a5a 0x17f40e346df888a) (w 0x137c28345fd8cc2 0x96428244df8376 0x2140aa425985b6 0x141e06a81528a0b))) (q (q (w 0x54a324c6490571 0x15f429e4661822a 0x13ea370c5470afb 0x90416446e38a7e) (w 0x4dc0654241854e 0x4de05d82610776 0x1b9605e812f0195 0x1b9e2e582970c51)) (q (w 0x52a225c44f0895 0x180400a467b8cf6 0x4c406545e58bca 0x52098c0bd0776) (w 0x114a2f8c6390be2 0x180624484870622 0x18e618783150915 0xa12374c4e30ac5)))) (q (q (q (w 0xaea375c1c1038a 0x6140a946ed8446 0xd92378c0db0ddf 0x96c15846f385f2) (w 0x1a76221869c8563 0x134a37ac18f0d6d 0xc28086f78aea 0x125425246f98376)) (q (w 0xede1db80ca892b 0x1436106850d0571 0x134e26a84d30005 0x1356087818902a9) (w 0x16ce13a82770b65 0x7c237dc2750c11 0x1b1602a86c5011a 0x146a37ec37905d5))) (q (q (w 0x110421d44e789ce 0x22c0ab443b836e 0x16402d84648883 0x1bfe19483648a37) (w 0xe42380c0e10be9 0x1c0e24384890622 0x1c1602a805708c9 0x14f2383c46b08bd)) (q (w 0x138c292453d8d2a 0x1a56017821c89c7 0x1332271c4e30ac5 0x13222b1c4930522) (w 0x1540aa470988d6 0xbd41cc470b80b2 0x1b6a386c36506c2 0x1c3e1f786db8816)))))) (q (q (q (q (q (w 0x1c4602a808303e1 0xf2a389c3b50939 0x1c5600983d701ae 0xfbc16982f50db5) (w 0x98c264471786ca 0x75c10d4719899e 0x1c7612280a88e37 0xfda38fc3b9099d)) (q (w 0x14da390c2d505ae 0x65c0a945378aea 0x1c961bd84308e47 0x1796045808f0bc9) (w 0x179430180890be1 0x54c0298605022a 0x22c34c45e582ae 0x180e13d86368be3))) (q (q (w 0xbaa302c05306c1 0xecc1754637880a 0x1c9e04783608d33 0xd7a394c40507dd) (w 0x78c229472b85ea 0xbaa396c4850912 0xaba397c3d507b2 0x62c21a4731840a)) (q (w 0x18de20186368e67 0xd92366c3770d99 0xdec1af4735811e 0x144636a85108e6f) (w 0x167e2d3859f0029 0xb6c00186f70a59 0x6f60de80148a5b 0xb2416381df0509)))) (q (q (q (w 0x1bde1c382ea8dab 0x10ca39cc07502a9 0x1a8a39dc437068e 0x10ca39ec155017e) (w 0x132239fc435061e 0x72c3034741876a 0xdc421547438cc6 0x153e2a785668e8b)) (q (w 0x1d1e207832507e9 0xfca3a4c32906bd 0x101c266474b8812 0x6ac1c184348e9b) (w 0xfbc02d83328e9f 0xa7415b475187e6 0x1b4e36982b68ea7 0x10c421981a10725))) (q (q (w 0xbaa3aac2e705c6 0x1bda3abc3e107be 0x1a2c21543818702 0xdb437bc1490d17) (w 0x15c4253475980d6 0xcc22b8c44f07a6 0x1d6e16a82eb0736 0x1d762bf815f0b35)) (q (w 0x2cc05780210089 0x1c6e38d821e808b 0x117202dc05b0c09 0x1d7e191860588e2) (w 0x55a3b0c08106c5 0x153c2a64763831a 0x153e08781548a9b 0x53e03a818d029d))))) (q (q (q (q (w 0x1d9621586e106a9 0x51a28bc51704d5 0xdac23e47678d16 0xda61b4842a8ed3) (w 0xb6a3b5c2a9058d 0x1a3c28945338a66 0x146629585188a27 0xd7e1b0802b06bd)) (q (w 0x1202347c1a9058d 0x14bc16d476d86d6 0x1ca619287288a5f 0x1cea16dc53105b5) (w 0x7ec2344531832e 0xd5c37084288e77 0x10da3b8c06b0edf 0x19da3b9c4350766))) (q (q (w 0x1ac0a447758806 0x10ee16c843a8eef 0x127224cc4470931 0xb5c1d0449d888e) (w 0x7c60d981f08743 0xcc20f9c1b303e5 0x6c40e7433185aa 0x6d60da8252839f)) (q (w 0x126a129c2d305f5 0xb5419942fb888e 0x126e16a86928667 0x114a228c44308a1) (w 0x111c38944538886 0xb3616682f28d27 0x7aa167c2cf0641 0x6bc21c41ad835a)))) (q (q (q (w 0x7ae0d986c4835f 0x1c42179c4170ea9 0x136c00143218366 0x136e26e80028873) (w 0xa26bc4d70005 0x14040dd400389b2 0x6ee28181ba89b3 0x13ca25dc5790975)) (q (w 0x159427644dd8af6 0x13be29584ee89db 0x14d2278c52b09e1 0x15dc26b44f38aea) (w 0xe2b5800289af 0x6ea280c56b0a5d 0x151421c41bb8aba 0xb6e2a282da8873))) (q (q (w 0x142a275c51f09d5 0x147c26d45038a3e 0x6c60d8801489b7 0x520dfc1bf0029) (w 0x6cc00a41b7836e 0x142e2e880148367 0x5228fc5fb0029 0x17dc00a452b8b72)) (q (w 0x562c280148a5f 0x71a004c009038d 0x440e3400d801a 0x71e2f781c68023) (w 0x6be21e82d1035d 0x6da168c1dd0d39 0x18fc0e341b785b2 0x10f62eb850a838f))))))) (q (q (q (q (q (q (w 0x14aa285c6450a3d 0x1904297451f8b7e 0x562c580148a57 0xada297c16d0eb1) (w 0x138c2404535852e 0x157637181488a8b 0xa94164435b86b6 0x15ae37484808acb)) (q (w 0x4fc05d82610191 0x10d205dc1530276 0x32620d83830342 0x129a09fc5450571) (w 0x11342a2c2bb0cfe 0x15d624484850442 0x46a2aec55d06ad 0xdbc2ae4577800e))) (q (q (w 0x119c22e457980d6 0x16161d784cc8af7 0x16e6264846708f9 0x12922e8c0290361) (w 0x55a2b1c2b70ac6 0x124425145ef80f2 0x17de270867d04d6 0x17ee30384b50bfd)) (q (w 0x120a2ffc1910d6d 0x9bc24f82cb0442 0x12842af856d094e 0xf54219449f8ada) (w 0x15b607f83f48943 0x18fe15d84e30905 0x1272320c263099d 0x1a7626484cf04c6)))) (q (q (q (w 0xb32362c34308b9 0x11ac396401d803a 0x107c21082ea8e23 0x1c4e1d987408843) (w 0x60415b47418d3a 0x1d66171869c8eab 0x1de618683090909 0xc462448311090d)) (q (w 0x761ab801d06a9 0x1002199c3450665 0x1172200c5010a86 0xb3a2a1c46d064a) (w 0x1261ac83550092 0x11f4241833f0e75 0x1afc213473b889e 0xcbc1fa477b856e))) (q (q (w 0x145628a81468efb 0xc5618783150d49 0x11f23bfc43b08b9 0xe0421a47818af6) (w 0x3ec09b80fc8f07 0x12843c14137858e 0x11d623a869c8f0b 0x1036208840d05d5)) (q (w 0x12602485370db9 0x19ba208c46d08b9 0x1812337c3b3068e 0xc742bd4605864a) (w 0x11cc15684ce8af7 0x1e260ff824a8f0f 0xbaa3c5c0cf028d 0xfe42b6478d868e))))) (q (q (q (q (w 0x1e3e23b84ca8adb 0x7c23c8c3ab0ced 0x11cc26547938406 0xee41d786768f2b) (w 0x1e662a684808f2f 0x1e6e17584710d39 0x10423c8c3b30f21 0x15bc21344118646)) (q (w 0x1e7617184228adf 0x8a6114822b09bd 0x1a623cfc19f058d 0xcb41b046998686) (w 0xdd61ba86fc8f43 0xbaa37ec3790e55 0x1cae23583150e26 0x1e8e23e854d0855))) (q (q (w 0x11d204ec09d0085 0xd24175447585ce 0x1e9e2a684828f4b 0x4e22dcc4930b71) (w 0x1cbc21b47a98542 0x1e6e364879a8f57 0x1c923d6c3d90d91 0x1e643a247af880e)) (q (w 0xe9c12c479986e2 0x48c0ea81f9067a 0x9f43084123824a 0x7560708156824b) (w 0x7e61e9827d0ef5 0x96620d841705d5 0x119219ec07b0439 0x8c410d43a78876)))) (q (q (q (w 0x1c6c0e7821e8c23 0xfd406183ee8ef7 0x1ece236872e8f63 0x1ed61d983ab07e5) (w 0xb2a370c6e106ad 0x1ee612287b78502 0xa843ddc27f058d 0x159611f85648f7b)) (q (w 0x1516112844f0a89 0x2cc0f383190089 0x4f41048062808b 0x5e42db413b8276) (w 0xc6636d83f283cf 0x1e32288c511041d 0xeb61fb83f5075a 0x128a330c0df0cc1))) (q (q (w 0x1be23c6c5610cfa 0x6c410f46f983ea 0xb5439a41b18366 0x5dc15c47bf85a6) (w 0x1e4c22e47c1852e 0x37c0a9479388ca 0x1f1606f859e8f87 0xd941b083090759)) (q (w 0x1f1e08b8154875b 0x161a3e4c32908c9 0x104c1fa4227844e 0xd9c24047cb821e) (w 0x102c2c283188f9b 0x5622c2c72105c6 0xd1423247cf80ce 0xdbc24147d188be)))))) (q (q (q (q (q (w 0x1e8e1b587a28fa7 0xdac370c6e10855 0x17540b685888fab 0xdac1ab47d78c66) (w 0x165c11c86348fb3 0x34004850a8fb7 0x242f547dd8cbe 0x141a3efc621001a)) (q (w 0xa40e74507822a 0x1742014c21b042e 0x174610d821700a6 0x10f23efc0110fbd) (w 0x442ee8009001a 0xe7c1e5443d8bba 0x15be2b784a48fc3 0x1f8e0ef81d9042d))) (q (q (w 0x12723f2c18d0bdd 0x11cc22f471f8e3e 0xe7c1f947e783da 0xbee38f82fa8fd3) (w 0x1c7e0bf83710ae1 0x188a3f5c46b090d 0x42c3e147ed889e 0x10d41a581428f87)) (q (w 0xedc07947ef8836 0xe606c803901f6 0x3ca0eac08903a9 0x5fc3cc43b783c2) (w 0x73419e479987a6 0x73403d8214867b 0xe24175407b846a 0x1b6c21147f18706)))) (q (q (q (w 0xee421083470d92 0xcbc08983f48fe7 0xc1c00d80328feb 0xe5417083968037) (w 0xe561b58428860f 0x178c25686370bb1 0xe5e2ee85d70d92 0x1f8c10e805503e5)) (q (w 0x7660ef81d90382 0x1c2223fc44f08fd 0x133a2ecc46b0c82 0x10c22eec4cb0fe6) (w 0x11ac26543818702 0xe2e1c582ea8c83 0xd823f9c3f9099d 0xb9c1c947f78652))) (q (q (w 0xc9c1f847f985c6 0xd440314327880a 0x4f40a184cf00a2 0xb843ab86c287e3) (w 0x78c0ee821c8ff7 0x1e2e0ae878a83bb 0x1a6c2c181830bb5 0x1016202872e8d37)) (q (w 0x18ee14b817b0c75 0x179e06a80d90bcd 0x1ef234dc69b0fad 0x6943dc419b8336) (w 0x1ef601781ce8f73 0x6a34cc2d50d31 0x3643f2401b83a6 0x18460f6861083a7))))) (q (q (q (q (w 0x16123a8c6d10ea1 0x70c01c458585d2 0x117c02e83308073 0x1c01c47d788ba) (w 0x7e60c081f88073 0x1f9632c81630b9d 0x4623efc6210fbd 0x1ec23fec005000e)) (q (w 0x142bb47ff880e 0x200619483ac8aef 0x116c02e820303e5 0x110c222848683e7) (w 0x200e08681548407 0x1740f84805810a 0x1daa22fc45f08ba 0x113c334476b8312))) (q (q (w 0x440d848078cc6 0x202e1f5845c9013 0x1172300c2030c01 0x1e3a1aec48906ba) (w 0x1cba3c7c47705f6 0xdbc325441b8836 0x6ec28e480d8b2e 0x23434a83648377)) (q (w 0x1a5622784a28a3b 0x203e081810109b5 0x1332408c3c107e5 0x78409b4813893a) (w 0x20560d482cb0866 0x24240bc1a90595 0x3843e240918146 0x34008859e8f8b)))) (q (q (q (w 0x20662d680090b5a 0x4400680090a55 0x240d9465b8cb6 0x73410b481b8022) (w 0x207e036864a903b 0x189625a84b10c49 0x3400880090be9 0x5e40ba857e9043)) (q (w 0x4f402880629047 0x5a42c740518286 0x3400a482582ca 0x194e3298820802b) (w 0x1a323eec0110fb9 0x1e2a346c39500e6 0x64c1644821820a 0x128c2478448904f))) (q (q (w 0x20a60138152891f 0xada415c2250571 0x1a92416c27502ce 0x10a417c49906ea) (w 0xb2204fc313013e 0x8fc16448318472 0x1abe0c886ae9067 0x55241ac1cd0439)) (q (w 0x9f43aa4837832e 0x20e619784648eab 0x137a1b4c3d106d1 0x552138c27904e2) (w 0xcfc234427980fe 0x137e086873888d3 0x1fc239cc32906bd 0x1d5c21b8433082e)))))))) (q (q (q (q (q (q (q (w 0x72410a44178192 0x34e06984d2842b 0x120421484670fe5 0x149429386e90d7a) (w 0x20ee18886da8fe7 0x10c241ec3490ead 0x124c384483f8d9a 0x10d41ef87f09083)) (q (w 0x9fc34748438866 0x7943f581d88d1f 0x1ede0c787b683b3 0x122431c834d05d5) (w 0x34606880d28c73 0x10d2069c46b0911 0x18e2422c195071a 0x34426c43b38766))) (q (q (w 0x10cc41e87408c73 0x122a41ec407086a 0x1b24219448b86f6 0x1c1402c83ac908f) (w 0xe141c5405988ca 0x76611b81d8870b 0x193a1c5c1a71085 0x1a5c10843ad8952)) (q (w 0x6ec14f42118296 0xa7e25683ac8377 0x19aa1d6c08d043d 0xa7e14f86510966) (w 0x1682256c51304d5 0x1692092c5b3024a 0x52a289c5b30c06 0x3440d45a180e6)))) (q (q (q (w 0x197c3ee45b3838e 0x15ae2b584fa8c07 0x17602e845b0665 0x118a199c2250ed9) (w 0x15343b44651865e 0x1e9c1ca454d872a 0x7440dd469786d6 0x14ca0ddc25703ea)) (q (w 0x1b4a0fac3fd07f6 0x2a21fdc4c3097e 0x4400a44bf807a 0x19c05440158012) (w 0x5ec0c185808987 0x1da606380fc8e0b 0x3400480110a3d 0xab415587de8edb))) (q (q (w 0x436086814e855b 0x184a0a7c1630b79 0x7fc2d947a7896a 0x12dc33241ff83c6) (w 0x1e3a2d9c6250c52 0x1a5431547dd854e 0x160240dc6230c4e 0x178a421c16302da)) (q (w 0xa8c3dd47e58fca 0x70c0e2824c8f77 0x210c0f385829093 0x186403985d283cf) (w 0x89e11386269087 0x19aa425c4b50bc1 0x213e25a884d895e 0x213c31684a90c51))))) (q (q (q (q (w 0x21460af85c08c5b 0x214e16a832f0379 0x215625984b90c51 0x215e0b781690b49) (w 0x215430d84b50c9d 0x5bc0c0859c8c37 0x16a425c85a290b3 0x15fc11f88188b53)) (q (w 0x166a40cc16d02d2 0x16da42dc16902c6 0x216e42d859d02ea 0x209a42ec3d30c55) (w 0x164400a4827847e 0x166c0bf8580802b 0xa9c41345919046 0x209e42e85a29047))) (q (q (w 0x21760b6817f0b39 0x21742c181690afd 0x67c11f82c290bb 0x2186150860290bf) (w 0x1f723cfc2a90f3d 0x11ac22f47dd838a 0x217e152885e88bf 0x165a2b2c19f0ac9)) (q (w 0x1e52431c64b06da 0xa9c23982fb054e 0x81e103824c85f7 0x1db2126c69f0419) (w 0x1c2c0f844738b86 0x1c2e03a87c68d3f 0x27a3b6c81f0b2d 0x36c3e2409f8042)))) (q (q (q (w 0xbee0e282fa8f2b 0x1fea26fc18709bd 0xa0440a42dd85ba 0x1f1e40c88568f8b) (w 0x11a23c7c1c50f1d 0x66420b443f887e 0x111e223882e882f 0xb72234c1970e79)) (q (w 0x80c1d942dd85ca 0xb961b683568407 0x127421887970ff1 0xece203874d0d26) (w 0x165c39ec4b50b0d 0x1fee25a85a28ff3 0x12e42c648158b62 0x5942c0458d8b0e))) (q (q (w 0x1d763ae859c9033 0x207e2f1815d0b9d 0x177e2ef815d0b91 0x2062417c2a10585) (w 0x1e0a40cc75d02ba 0x13323c1c43307be 0x142a349c4330d26 0x21442ed48658f62)) (q (w 0x1b5a0f3c1e70b1e 0x177c2d746d7854a 0x177e0ae85c08b5f 0x10d2428c72f0865) (w 0x160a433c3d90d92 0x20643ae85b702e2 0x206642585d28ebb 0x212e3ef84b50c05)))))) (q (q (q (q (q (w 0x195a434c4b50c45 0xfd2435c61d096a 0x12d4313486d898e 0x21c625a862a90df) (w 0x8cc16548738cd2 0x187425b865490eb 0x107415486928cab 0x21de12282c28d27)) (q (w 0x17522a2c27d0a89 0x162243cc85710b2 0x6042d1487b82fe 0x1fc3b1487d8c26) (w 0x6c63df81b08ec7 0x169203bc0770f41 0x12e42f947a190f6 0x66407945f38bd6))) (q (q (w 0x21ee19487928f7f 0x20e20a7c14f0ba9 0x12e4318483983de 0x12d430c46318c26) (w 0x5ec0b785b690ff 0x104c1f9414f829e 0x1fa620987e89103 0x117c38382010f1d)) (q (w 0x220e1eb80f888bf 0xaba263c4c71075 0x6042bf483b84b6 0xdfc03b48858306) (w 0x16f40bc858880ef 0x10ec3c9437f8e0a 0x1d32382c0050652 0x23c0d847938252)))) (q (q (q (w 0x110c22284848363 0xcac02d83f48887 0x1d4419783ee80b7 0x1cbc1a487408657) (w 0x1d46233813e888b 0x1ca639783c10e51 0xc8e16a83230e5d 0x1cdc39682d30f65)) (q (w 0xb4e39283d90646 0x1b4a191c4510635 0x1b4e26784930522 0x17ba39bc1770afd) (w 0x13f43cd45ef81c2 0x36c3b144fd87aa 0x5cc0be85808ec7 0x221e1a287408f67))) (q (q (w 0xf2a39bc7370b35 0x45c3be488985ee 0x222e0cb84328efb 0xac2446c72f0d81) (w 0x1bae16582c90dd6 0x3d407d825d0195 0x224623587d6911f 0x182a39bc7b30e6d)) (q (w 0x5842c045138a26 0x20942ed458182d6 0x1752305c85d0b56 0x1ece2de85a502ba) (w 0x19d2412c1670b35 0x163a33ac82d019e 0x20b644285ab02fa 0x1161a3834f0089))))) (q (q (q (q (w 0x21d21a7c1611049 0xe2421b48258502 0xe240d3843690bb 0x17040b085da90eb) (w 0x51a0a7c14f0c66 0x11ac188488589ca 0x1e76170879c8623 0x18ca449c1c3055d)) (q (w 0x21723d0c82d0f42 0x67c418485d8356 0x16740b985b6912b 0xada1a7c7b3069e) (w 0xdb43b847b3824a 0x90c12387de8ee3 0x91e11b88348487 0x4e23b8c16d0ee1))) (q (q (w 0x13942d047df81d6 0xe240ca843689cb 0x16dc0bb8582906b 0x11ac2ee872c8b6f) (w 0x16042db46df8dbe 0x88403382148b03 0x146415d814b04da 0x51a10ac52909fe)) (q (w 0x8418d45b789fe 0x1b3c39048978056 0x226e035814a9133 0x227607080df0a15) (w 0x200e0c4880302ae 0x52244fc6bf0855 0x19ce08287c10ce6 0x22863c28203086d)))) (q (q (q (w 0xaea371c6e30fb1 0x4140a447f38fe6 0x229604185969147 0x1a2e2d0836b0d15) (w 0x2de1d480b70a59 0x12c00f81d10df1 0x524107820d0172 0x95c27f860d0296)) (q (w 0x7c02584da83a3 0x524107820d0172 0x1cc27a86850b42 0xaec0e882b88097) (w 0x42c28541d18a52 0x43608681d302a6 0x95e03c80750a15 0x172c0c1810d0b2d))) (q (q (w 0x17840c085b102f6 0x1f2a086c15b02de 0x186c31685b3065e 0x16c406d810c8753) (w 0x4360b781810bc2 0x5fc296c0db0b61 0x142a37cc4df0b2e 0x180a06ac0d901aa)) (q (w 0xa9415081330e3a 0x18d412b88028e3b 0x16c40bf8597021a 0x1be606f86f901aa) (w 0x1be42e581750a59 0x217c12286028a5b 0x3a407580c50152 0x3ae089861a81d3))))))) (q (q (q (q (q (q (w 0x3f4089c27f0c05 0x50c337823f048a 0x197c07480ab0152 0x1e7c24c40ab8c8a) (w 0x3f40da8267076a 0x1c74122860304fe 0x4b62e5812d00c2 0xb0c0dac2810225)) (q (w 0x1c740558061025a 0x3ac28580270046 0x165c2d88635017e 0x35c28540238b96) (w 0x9e2e5805f01ba 0xa843018245097d 0x9c0748139054a 0xaa442640278b96))) (q (q (w 0x17e0da82c30c52 0x91430180c50f51 0x217a02fc05f0136 0x17c03082a50fbe) (w 0x165c2e58023004e 0x5a40b681630b62 0x18d40ad852d0bc2 0xaa43164023821a)) (q (w 0x180c12282c3004f 0x17e2b281b5018a 0x3cc09c803d10c1 0x17e2b281b500be) (w 0x4d4030c8770c05 0x180a055c1b5018a 0x3cc01e80a5105e 0x15940da805f0156)))) (q (q (q (w 0x5b40b185970b96 0x18d40ad81530bc2 0x180a02fc023021a 0x6d4079803d0336) (w 0x4bc0628060807b 0x2ca01ec1b5007a 0xf2030c0f50cde 0x58c2cb85cb0aca)) (q (w 0x43431a815b02da 0x186a01ec05f0046 0x45430d40a5821e 0x5e42cb82570157) (w 0x17840ab80a50b96 0x8c0ad805f007a 0x42c12b8156807b 0x17842cb85cb02a6))) (q (q (w 0x16c40b4817f02ea 0x8e0ad8023007a 0x1cbc219885d04b1 0x56c322865f0192) (w 0x10d201ec0230cae 0x56c322865f0836 0x2ea02fc0230cae 0x1cbc1ea834b014a)) (q (w 0x1784011865702b6 0x17c33785b102ca 0xf42cb865f0c8a 0x17e204829e807b) (w 0x8c32b80b3883a 0x195c0ad803d0866 0x12f4316403d8046 0x197c433843681d3))))) (q (q (q (q (w 0x8c32b815b0c8a 0x1fc420a84a081d7 0x56c322865f01d6 0x5c42cb80230cae) (w 0x19ac2d8803d0b96 0x1b2414f403d81d2 0x3d2075c4350c6e 0x42e1ed84330262)) (q (w 0x54c0e081c5013e 0x195c351803d02b6 0x1abc075410d8046 0x56c322865f021a) (w 0x36c01e80230cae 0x36c01e40eb807a 0x1f1404f8136821b 0x27204fc433086e))) (q (q (w 0x180c13080f30042 0x78437280f2813b 0xf841ef809d0386 0x4343518153013e) (w 0x3ac0da82cb058e 0xf4011865702b6 0xf41ed87c4813b 0x3da04fc0230cae)) (q (w 0x27c301826107b6 0x56c16582c7040a 0x27e01e80230cae 0x1fbc2cb815f0b95) (w 0x6d40ad82bd047e 0x195c322865f0eae 0x3ae01e80ef0046 0x57c2cb80610715)))) (q (q (q (w 0xb2410482a50b96 0x197c07780f101d6 0x8c32b815b0c8a 0x27c0da809d0bc2) (w 0xa9c3164061807a 0x172c349805e81d7 0x3be11f859702be 0x18421980eb0592)) (q (w 0x56c04f827f036a 0x178401e80230cae 0x3bc2f04061813a 0x10cc0da827f013a) (w 0x195c0ad806101da 0xb22030c03d0046 0x56c0da806101d6 0xa8c316403d807a))) (q (q (w 0x165c12280618c06 0x2742f085cb02be 0xf416582c7040a 0xf4163802702b6) (w 0x21d42cb402782b6 0x1b242e583e102ee 0x195c322865f083a 0x17c01386350046)) (q (w 0x8c32b81770b96 0xf62cb80270c6a 0x8c32b80750bfd 0x2ac0a9405f807a) (w 0x74c02f80d50a16 0x172a02fc15b007a 0x17c2f08161082e 0x8c32b86450cbe)))))) (q (q (q (q (q (w 0xf601e80270c6a 0x19a402fc2770c1d 0x191432f838a80eb 0xf601e80230cae) (w 0x172c0b586f10bc1 0x18d401e859702ee 0x5dc2e580a5004e 0xf42cb816b0bc2)) (q (w 0x96201ec0270c6a 0x172a04ec433106a 0xf42d881730166 0x8c32b80270c6a) (w 0x186c0878880813f 0x10d43f883ab0c5a 0x165c2e5809d013e 0x59c0be81730bc2))) (q (q (w 0x9c31a803d0b62 0x197c0ad80230cae 0x33c30740238c8a 0xf61eb85b0804f) (w 0x195c1b58767004e 0xca4333864b07aa 0x43c2d985e10e12 0x197c387888101fe)) (q (w 0xb8c1e680230c8a 0xeac31683b505ce 0x61c031409d8c36 0x227a04fc141027a) (w 0x195c334875506d6 0x197c1eb872f0b62 0x2202052c3cd0c8a 0x186c316810f0782)))) (q (q (q (w 0x197c443872e81ab 0x204419840ed8c8a 0x51c03380ff06c6 0xc2c24d80230296) (w 0x191432f834505d6 0x19f4290856281df 0x3ba078c4f909ea 0x8c13e80f1004e)) (q (w 0x19a406a85e1079a 0xd141eb85b1013a 0x3be322865f0e82 0x39c00c8047016d) (w 0x13c4350814701ca 0x15bc2b9833909fe 0x9ec06784a50d0e 0xaa4266860f0926))) (q (q (w 0xbf42d880ef0c6a 0x1d041a282eb07ae 0x1974322865f0cd2 0xf3401185f90c86) (w 0x195c06a85e1013a 0xdc4343401981da 0x6600c862c808f 0xae204ec5450cc5)) (q (w 0x148410782bb0376 0x93427d84f50a1e 0x2de11280730292 0x6430d83c107dd) (w 0x3563fa861a8033 0xf2a00cc0190b66 0x15ec24040e584a6 0x14942be86e906aa))))) (q (q (q (q (w 0x203411687c10a42 0xbaa073c64b0b2e 0x1b6c1f7839b0c0a 0x195a076c65f0c8a) (w 0x19b405280ef8862 0x1c4433340a58046 0x1b6c1aa8367014a 0x18b40768325063a)) (q (w 0x197c2d9861b0876 0x81430040a58c8a 0x176426782af0382 0x74c3d940f188d6) (w 0x39c3fe85410a52 0x199c21d8253014a 0xbb42e586e701e2 0x192c18c80230c52))) (q (q (w 0x18b436d85b30cee 0x191432f82eb0736 0x1322052c2b30c36 0x8d422d8603092e) (w 0x165c303821d043e 0xac017806b00e6 0x4442f0850b06b6 0x8c1768787021e)) (q (w 0x192c18c80ff07de 0x1b6c2d986770656 0x197c175839b0c5a 0x1d92073c61b0c8a) (w 0x16c40c9886307a6 0x1a8c37a81570cae 0xfbc18e80e70ffa 0xd4c01182ed0c36)))) (q (q (q (w 0x94c334802b005a 0x39c05240f186a6 0x18d430d83ef063a 0xdac07740a581e2) (w 0xfd432740e786ce 0x7a412680ff07ce 0x8c22b866508c6 0x12ea077c467063a)) (q (w 0x52422c83e7051a 0x183427f804b041a 0x3bc24085690abe 0xd5c01185f90c86) (w 0x3be0c781528097 0x1d22078c3d30cd1 0xd5a086c30f0616 0x10bc1b1412d8a7a))) (q (q (w 0x4de12d84cc826b 0x202209cc3430661 0x1844006c00d0012 0x496092851282db) (w 0x5fe0ca87f10869 0x61e0ca8835108d 0x6ee20e818b0865 0xc6418e80ff0ab9)) (q (w 0xe741df41c587de 0x1772104c261037e 0x1f5a11fc46b0d22 0x10a2126c45d0682) (w 0x59c33a425387f2 0x99e2dc84a284af 0x1e2a146c1e308a1 0xca41fb4107820e))))))))) (q (q (q (q (q (q (q (q (w 0xb7412c87828543 0xaf612f8282854b 0x129c15d847b0855 0x13d433e85210a8e) (w 0xeec065432b89f2 0xd161b884288663 0xe2c36483e110e9 0xd6e1b5842a86ab)) (q (w 0x7d2152c19d0549 0x12d4307438b89d6 0x80c21a43bb8c12 0xf7e235869c8407) (w 0x18da1f0c4b50c11 0xc2c34c43e7870e 0xd8e1b083630617 0x184a20bc3d909f9))) (q (q (w 0x156a20ec62b04ee 0x183c31a866904ee 0x115e42b863288a3 0x11660e084770c01) (w 0x11de30d87f70b65 0x186a23dc41307bd 0x12863168499880e 0x1192252c4e30665)) (q (w 0x1c22196c32d03de 0xde41ba86db0f2e 0xac3d881bc86f3 0x1d243fb832900b6) (w 0x1bc31c81468057 0xa2c14a829304e6 0x15f415c82bb06ae 0x15a42af852909fe)))) (q (q (q (w 0xca402c42738902 0x181c44a859680b3 0x1202149c07300d6 0x10ec28d412d825a) (w 0x68c00c8432852b 0x4bc12e8812897f 0x37401d80fb01ea 0x8c078876689c7)) (q (w 0xdac3a4864a81e3 0x16c401380f106ce 0xe6c17582f709c6 0x199c23886450cbe) (w 0x10cc32b80ff08d6 0x129441540278032 0x11c61d385b281e3 0x3e20f5c1eb06c9))) (q (q (w 0x33c2db44a58076 0x129423e85b10ad2 0x97c0f5864b01ce 0x183c266849d100e) (w 0x9c0948127078e 0xbdc233846b0cce 0x1b4421d80ed08ba 0x1f2c2f080190046)) (q (w 0x1ec428583f501fe 0x104c1f7839b0f0e 0x9e2d984710c36 0x225432b82e50b2d) (w 0x18d415484bf0526 0x181c135828704ae 0x13ec0e584e10a7e 0x9ec0a3888509f2))))) (q (q (q (q (w 0x292093c413019e 0x16c406e83cb05ee 0x198c334860f024e 0x3fc08783ed0bc2) (w 0xc7420980190046 0x88413987da814b 0x1ac03986070436 0xd5c03381590bc2)) (q (w 0x201c23e855f0afa 0x119c22d866701ce 0xf1c307869d08f6 0x8c32e86430bf2) (w 0xc7420980190c52 0xe6c2d983290c96 0x18a4052861b1102 0x9c194864b064a))) (q (q (w 0x1fa200cc61b0b66 0x186c00c850b0222 0x9e0d087728033 0x189c2ec824301a5) (w 0x16cc013886b06d6 0x9e1b3861b0826 0x21ac313872b0861 0x9c3fc836d06de)) (q (w 0x104c36885b305d6 0x9e1b386210c36 0x1332052c43b0c09 0x18643cb802b055a) (w 0x2941758367004e 0x104c36886210b66 0x8d405440278c36 0xe6403e80370e0a)))) (q (q (q (w 0x4cc156835f0866 0x1c2426686c70252 0xca43cb879107ea 0x1b4431080a505d6) (w 0x1cbc179407d8826 0x2941758709071e 0x1f420986d10c42 0x2a642a861b0b66)) (q (w 0x90c01b84c30389 0x21ac1c7839102de 0x1ac409481330866 0x1f430c8027097a) (w 0x206442a86c7076a 0x2a41d783f3021e 0x18842d980a505d6 0x70c30d84130da2))) (q (q (w 0x7ae179838e824f 0x125c11f81271095 0x1e1c05483b503d6 0x1b4431080a505d6) (w 0x186c2d9807d0826 0x78c35240a990aa 0x9f4343412781a6 0x5bc121c815104e)) (q (w 0x43c094881901fa 0xebc1de83f310e6 0x1ac430d84130926 0xab40f081df097a) (w 0x20540ad876881fb 0x15a429487550572 0x132423388730902 0x104c218886b01fa)))))) (q (q (q (q (q (w 0x12f435882910c36 0x8842d981270c4e 0x3f615681e103be 0x159c43586bd0d11) (w 0x4a424088190ee6 0x1c4c3da8467021e 0x186c11080fd079a 0x49c31384bd0d62)) (q (w 0x17ea07ec5b3055a 0x21ac2e8816f016e 0x1c3c40c877308b6 0x3fc08781110252) (w 0x47438987b50756 0x1f430c85e90c3e 0x189c25e86b110aa 0x2a407e82ad024e))) (q (q (w 0x16cc05282eb004e 0x186c20986d10c42 0x4bc1cd83be816f 0x894096412f8c36) (w 0x1ec05885fb00ce 0x116c09d85eb006e 0xfd41d8839d063a 0x119c262812f1102)) (q (w 0x12f4358861b0826 0x16cc15681270c4e 0x1fe201bc019096a 0x7142bc8067015e) (w 0x4cc18e881902de 0xfcc38780ff021e 0x186401b84c9075e 0x12f4358885500fa)))) (q (q (q (w 0x3f415681270c4e 0x16cc05282eb004e 0x10c443586d10c42 0x6425a80a9016e) (w 0x17ea01bc61b0826 0x119c22d80f1103a 0xebc1ce84c90bd6 0x56c094888107ea)) (q (w 0x2dc218886b006e 0xab4093862701fa 0xbac25e82910d62 0x104c3688621014a) (w 0x16cc03e8619004e 0x12d405488550c36 0xb2430940378032 0x210c0e2815b02de))) (q (q (w 0x188436885d10bf6 0x87c2fd40af8c32 0x75c096806700e6 0x116c43580af0442) (w 0x10c43138819063a 0x43c088870f1096 0x125c1da846708d6 0x13342678585075e)) (q (w 0x1f430c80a9006e 0x1e1c05282eb004e 0x104c36885b310aa 0x6425a86210c36) (w 0xde1cd83ee804f 0x186c2098759004d 0x1d5435f868880fb 0x2a64398815104e))))) (q (q (q (q (w 0x90a04fc10f013d 0x18c30c819906d6 0xfd40a0813d0652 0x20640b788730b66) (w 0x21ca031c61b013e 0x3343df40af8486 0x2c629787670ff2 0x2de1e680dd01f1)) (q (w 0x1294194830f06bd 0x1d9c05880cd0c32 0x2c601d85b30c36 0xd9c1b587390c31) (w 0x1b1c01d80b70162 0x21540b7806301fe 0xb8404f88190b66 0x67439f40b18c36))) (q (q (w 0x2c40cd8612816f 0x104c3c380b710d6 0x16cc23586270c36 0x13142498019096a) (w 0x1274132825f00fa 0x1862058c02705c6 0x26c06784770d16 0xb0c30485fb014e)) (q (w 0x19c204dc169112a 0x186403380a78652 0x3e6195836b0292 0x26c309827d015e) (w 0x4f41f8814301fe 0x186c20985b30f0e 0x20540b4882710e6 0x2bc07f80f88137)))) (q (q (q (w 0x21cc2d9806304fa 0x206440a8169104e 0x18e30d82e1013e 0x18243fc827b008d) (w 0x26c0318613033e 0x11ac313882702d2 0x21cc2498019096a 0x99404f881904be)) (q (w 0x1e1c03e84c5093a 0x9c17085b305c6 0x2c440a861b0826 0x148c33e881a808f) (w 0x184c116827d0576 0x6840ad81a30ff2 0x2054023886b0e7e 0x104c01388730162))) (q (q (w 0x16cc23586270c36 0x1f42498019096a 0x186c20984cc808f 0xf5c2714063808e) (w 0x1b1c09482e305c2 0x104c31086d110aa 0x1fb43d1409b8c36 0xa341838896813f)) (q (w 0xbdc10b803100f6 0xe7c2f581cd01ba 0x3c42fd809f079a 0xca422d88730c32) (w 0x5bc04d888107ea 0xab402080b710d6 0x12f403182910d62 0x119c013861b0826))))))) (q (q (q (q (q (q (w 0x16cc03e846b0c4e 0x1002018c019096a 0x7e405484950672 0x185430f8855104e) (w 0xadc291867d096a 0x20540b3887304fa 0x10c411687cc8083 0x1cfc0d083d90ff2)) (q (w 0x1494374804110d6 0x474439827d056e 0x1ac440a816705fa 0x186c20984bd0522) (w 0x11ac3138467004e 0x6425a85b300fa 0x186c20984cd0062 0x62c39f4031808e))) (q (q (w 0x1fe4116812c8083 0x11e38d807f00ce 0x21cc15a82770bcd 0x15a4033852902a2) (w 0xccc096815b10fa 0x11c2fd822501e2 0xab4020886b06d6 0x18c14882a90d62)) (q (w 0xc74194845b0c32 0xc440c810f0f96 0x1f4233846b0c4e 0x104c00c84b5004e) (w 0x6625e861b0b66 0x8941ca81d10aa1 0x10ec383402780e6 0x9d4067867a8063)))) (q (q (q (w 0x49c3c480d2808f 0x150402540318062 0x190c2fc807303a2 0x120a025c0230cba) (w 0x9d43074063900e 0x1f6083860e80f7 0x34c04dc311047d 0xc041c5801a813f)) (q (w 0xd6404c84290856 0x15f427686bd041e 0x148429285270d0a 0xdac2b8401b86da) (w 0x15642b9848e8133 0x176c0b384568153 0x16c2057c8790b56 0x1932058c5b50952))) (q (q (w 0x8e416540b78972 0x2fc0ab40f18356 0x156a07cc08f0d72 0xe7c38a40fd8d02) (w 0x4462078474820f 0x476203872f0701 0x49e171839b0631 0x4b6116856b0eed)) (q (w 0x4be0c884070865 0x4ce12282810585 0x16f42ea815f0b11 0x694099413b8b02) (w 0x11e0b380468267 0x1cb2093c2e9024d 0xdec169413d8886 0x360e3800c8283))))) (q (q (q (q (w 0x8220a8c1610ce5 0xb8c0f5415f84c6 0x4b61b7812c8333 0x6a013c16f004d) (w 0x1b6c0e2401b80da 0xdf4040836082df 0x16600780588103 0x6620afc2df02bd)) (q (w 0x5ac096419985ce 0x66e2168444825b 0x52200dc1790035 0x67603482230cf2) (w 0x67e140827f0011 0x52a0d1c10f0ddd 0x6c37641c58dc6 0x1e941b041c78446))) (q (q (w 0xe6c08e41d78ce2 0x216c2ef85aa83bf 0x12240ff848483d7 0x7fe3e8846d049a) (w 0x168a0f2c1e50505 0x7b401442098df6 0x7b620e86088053 0x1fca10bc1ff1121)) (q (w 0x33c272421f845a 0x26613d8098847f 0x862021c3dd0085 0x114c39681e308b6) (w 0x20ea0f1c2d1061a 0x35400c4219857e 0x18b42d9861b0826 0x186c052862c8033)))) (q (q (q (w 0x12d432240d58b66 0x12d431a42438c2e 0xdc410f424d8c26 0x18cc0bb858e843f) (w 0x189a0bbc37f0b82 0x840ab425786d6 0x166206cc15b01b2 0x173a132c587095e)) (q (w 0x48a135c5bb095e 0x6a441e41238606 0x9d620b843284e7 0x1fc43d54283880e) (w 0x1fc41c68198851b 0x3243d5872f06fa 0x188425a865e8193 0xa362df828c8333))) (q (q (w 0x132a149c2a30d1d 0x97407a42ad893a 0x58415d42b581f6 0xb0e15486d4857f) (w 0x4da168c2250901 0x48c213413784be 0x151c15c82b70852 0x13dc27a84dd0a42)) (q (w 0x1ca42184123852e 0xc1421f4297880e 0x7fe2a181fe85a7 0x166c2d5817b0b49) (w 0x1af41fc834485bf 0x11f42498567099a 0xba61b8844f0d2a 0xbaa179c1110e55)))))) (q (q (q (q (q (w 0x1cca086c791021a 0x1b14448430184b2 0xb7431b430388d6 0x82c22f42dd8f0a) (w 0x43c414854e861f 0x74603481d0864b 0xcae32185e10b2e 0x18720e8c22303a1)) (q (w 0x1f2429540b7816e 0x17cc0db85eb096e 0x30405f82a08667 0xd1c1a6848c8183) (w 0xce6116863e8543 0x2242f54347889e 0x15da1afc1550a0a 0x3840ab81590312))) (q (q (w 0x3260d080c882b3 0x1eaa11fc27b047d 0x7721b0c78507ce 0x34c3f586010146) (w 0xca40f8823b0e06 0x11ac383845d065e 0x10ec2a1862d05f6 0x18021b6c5b30c36)) (q (w 0x7c411d82cb03b2 0x11ac383845d065e 0x16cc0f8c61b05f6 0x5ba1bfc43b0c5a) (w 0x192c171836700d6 0x1ebc0ef811d052e 0x1ca42f085970c5a 0xdfc1b681970356)))) (q (q (q (w 0x191432f843b0a86 0x476011861b0b66 0x13ec33e86e904cd 0x9ec067814b09f2) (w 0x101c14b85b106ce 0x186c322865f0352 0x201c33480230c1e 0x77e2d9811d0cce)) (q (w 0x1af40a4856d0689 0x11f42b4856709fe 0x99e1b8845d08ce 0xf441e7855f0e75) (w 0x1f643ea87710afa 0x99c18e83290c96 0x186c32e864306e2 0x99e01185b308aa))) (q (q (w 0x1ca420381df0865 0x186c2d986450cbe 0xb1c130860283bf 0x3340da87b901ee) (w 0x986350814b0b62 0xf441e781fb087d 0x127c23e84830852 0x13d42a384fb0dd2)) (q (w 0x1f2419087f683f7 0x16cc1b3836b0c96 0x982190c43b0c36 0x190c0fd86a1007a) (w 0x8c22a86450cbe 0xc8430d86050c1e 0x19a440382670b2e 0x199c25e86630876))))) (q (q (q (q (w 0xf62d982fb023a 0x6942d8827b0ae1 0x99c2cb8321007a 0x47417d8667100e) (w 0x198c30780230b66 0xf625e843b0cd2 0x7ee04480850a15 0x199a130c1cb0cc5)) (q (w 0x9ec28b4321823a 0x142a1b6c0cf0f16 0x201c190437f8a0e 0x10ac2a4867d094e) (w 0x218c2d883d304f6 0xd4c3078193031e 0x21b21c5c6690046 0x214c2858463022e))) (q (q (w 0xb1c151884b0072 0xbec00c8507036a 0x198a1c7c62d0b66 0xc841cec0230132) (w 0xe2c34f838f0b62 0x16cc316866905f6 0x198a190c61b0c1e 0xd6c1ca83cf0e76)) (q (w 0xda408e866706d6 0x13ec27a86e90a8e 0x6433485cb1146 0x197432184af096e) (w 0x178403980230c52 0x18b2039c6070642 0x191432f81a9107a 0x128406a88508643)))) (q (q (q (w 0x1cc32b865f0c8a 0x98411f866886b7 0x65c2f080230c1e 0x195c19085b106b6) (w 0x1ce30d860700e6 0x10ec11fc05910f5 0x1cc325865f0643 0x16ca039c5b30c36)) (q (w 0x21a190c65f0642 0x17c4283850b022e 0xd6e0da82ca810f 0x1ce402d832910c9) (w 0x60404e860680b7 0x2761e980730c6a 0xe2e194873910c9 0x19ac23586d30e11))) (q (q (w 0xe3e2d983f907f6 0xa4426086410cd5 0xe3c2b781f90926 0xf4c04e86670b66) (w 0x18d42d8818104fa 0x33c2d0409d80e6 0x27604e86688303 0x7e60338261041d)) (q (w 0x98619486fd0c6d 0x197c1e684310c36 0x27432b837b0c8a 0x186c130802a84fb) (w 0x1134237848b0496 0x19a413e84a70aea 0x197c37685230cfa 0x165c0be86070c8a)))))))) (q (q (q (q (q (q (q (w 0xdec03986350b62 0x16c403d809d0cae 0x18d2015c0730c6a 0x119c3bf424b80f6) (w 0x1ba419482d104c3 0x92c37685250c36 0x5f4303802b0cce 0x1cc31a85b10b2e)) (q (w 0x6b4235884e8057 0x14ec16885030cce 0x7dc23182cf08ce 0x7a418e804d066e) (w 0xf8c1068357012e 0x1a142be86e909da 0x1bb429085250c36 0x1cc31a822308aa))) (q (q (w 0x192c3b6807b0c0e 0x165c0be86070056 0xae03986350b62 0x1cc31a807b0b61) (w 0x1fdc0fc860e841b 0xac1b382230c36 0x83437685210d0a 0x1cc31a85b102fa)) (q (w 0x183a015c5970c0e 0xac3b6820f0e86 0x83437685210d0a 0x181c2cb822302fa) (w 0xae2d880730c6a 0x6042f084a11089 0xaec29084f50c1e 0x195c2d880730c6a)))) (q (q (q (w 0x7e6303802b013a 0x1d84422830b0d65 0x8361c681950102 0xd8c03380470c1d) (w 0x18d41c686b3086a 0x83e32f820d0bc2 0x13d42d8807d0c9d 0xc34245407d8bc2)) (q (w 0x1fdc3a486370142 0x8341c6864500fa 0x195c0d085cb0cbe 0x50403ec02b013a) (w 0xaec3258521041e 0x16c4011865f03f2 0x195c01580730c6a 0xe2c30d40a1813a))) (q (q (w 0x172c3a9852100fa 0x1cc31a80230342 0x28411080d30cd6 0x27432b8077071a) (w 0x80c35940778056 0xac1c6864500ee 0x284110809d0cae 0x191432f88a080ef)) (q (w 0x183a03ec09d0cae 0x50629084f50302 0x6842f085cb0ea6 0x1dc325807d032a) (w 0x28411080d30cd6 0x195c0118607071a 0x1cc31a85b1013a 0x5042ad40778056))))) (q (q (q (q (w 0x8c30380770cce 0x1f603986350b62 0x1c2c33085ef0a15 0xac03e85e1032a) (w 0x1f604e86570c36 0x20403380470bc1 0xdf419487f70c1e 0x89430d807d0c96)) (q (w 0x195c30380770cce 0x1cc31a85b1013a 0x18d42d8807b0056 0xda015c5b300e6) (w 0x192c1b38357063a 0xf6c39284310702 0x17840e8854100d2 0x17e4321865d0322))) (q (q (w 0x69c2cb80730c6a 0xac32f864505ba 0xde303861b0046 0x6e40fb80330129) (w 0x135c28484e9035a 0x2e408184ed0006 0x6743248525003e 0xa7415c86ad0a1a)) (q (w 0x18dc20382fd0cd6 0x1a41118151006e 0x69c2e585e10b2e 0x17e416e82a50322) (w 0x181c322865f0c86 0xac07180730c6a 0x186c01185b308aa 0x1b343cb84c88007)))) (q (q (q (w 0x12c168864b08ce 0x178419583670ad2 0xd54203812f0862 0x199c112862d097a) (w 0x181c32e85f90006 0x8c2d980730c6a 0x191401583db0c36 0xffc02540038cbe)) (q (w 0x17e41b5802707f2 0xc32b865d0c86 0x181c0398635044a 0x192c190861a803f) (w 0x642e5401f803e 0x117c316401f803e 0x199c013c5b30876 0xfe43b7401f803e))) (q (q (w 0xce1fb83f3063a 0xc742a3825307dd 0x3fc0a4855d09ea 0x1c2c1bf40338066) (w 0x1784015818d03a6 0x6c3e04037803e 0x43c31485cb008f 0x190c043864b0d6a)) (q (w 0xc32b80e30cba 0x88c00f85e10056 0x215432780370b2e 0x12e30380730c6a) (w 0x9c2023c223008d 0x12ec334860f0536 0x71c00d84550572 0x197432185f90b66)))))) (q (q (q (q (q (w 0xc011865701c6 0xdc2cb82230056 0x181c03986350c9e 0x1974321864b008e) (w 0x165c001865701c6 0x18d442a864f006e 0x6142e5860700e6 0xac00f85e10096)) (q (w 0x1cc3738634808f 0x1a4130813e80d3 0x16cc1bc83290cce 0x8c322865f008e) (w 0x165c111866b06ce 0x18d442a864f006e 0x12c0c2860700e6 0x7e015801f0bc2))) (q (q (w 0x7c023c4af0c51 0x6c02d864a803f 0xfe41d283050802 0xd142418745067e) (w 0xc43338371027e 0x149c37486bd0b66 0x165c11182b90a4a 0x190c30d83e3006e)) (q (w 0xac07186070cba 0x18d400180230cae 0x11c335801f00e6 0xe940fe82d28037) (w 0xd143a282d10906 0xdc411185510ad2 0x12e00c86e68057 0x181c039802308a1)))) (q (q (q (w 0xc4333802b0a52 0x8c32b864308aa 0x19ac00d801f0006 0x18d401b8597008e) (w 0x186c2d9860700e6 0xb1c36c81128007 0x6e001818f104a 0xa4400d804b0c69)) (q (w 0x55c05581fa803f 0xae001889d02a6 0xc01582950a09 0x7bc002877a8057) (w 0xe743344005810a 0xc047864b0063 0xc42d840378c1e 0x2941cc40478cae))) (q (q (w 0x11c32587f7014e 0xdc30784b90c9e 0x64c0cb86570c52 0x16c402586350056) (w 0x1c3200fc667003e 0x19c035864b0652 0xb1401e87db0472 0x16c413981b50cae)) (q (w 0xa1c2e5866906da 0x183c31480190516 0x186c302804b0c6a 0x178414886450cbe) (w 0xc21d87e7003e 0xae15c8634803f 0x18a201bc23d0ccd 0x8ec0154047909e))))) (q (q (q (q (w 0x2004327402b8442 0x191432f80ff0212 0x16e26387088097 0x1174034c3eb0e31) (w 0x198c333847f08ce 0x1ce33482210876 0x1de235880b0e11 0xae429286e900e6)) (q (w 0xb04398863504c6 0x10ec148815b0442 0xada039c1290c5a 0x228c27a852100ea) (w 0x56c033814d0bc2 0x18a409485cb0522 0x14a402f82b680eb 0x15540d784490ab2))) (q (q (w 0x72432e85f90452 0x195c18b879a80f7 0xdac05683a301ce 0x192c40682db07d6) (w 0xcec37f855308ba 0xbfc0d7846706ce 0x112423f848305da 0x14942ab86e90896)) (q (w 0x201c03d82b90a42 0x1d410e81c90cd2 0x98c31a80770cce 0x197432182550546) (w 0x56c22a86450cbe 0x181403286630522 0xc21d87e70a36 0x1ce03981290c5a)))) (q (q (q (w 0x1bc394803d0cad 0x192c17884390796 0xbb40d786ff0aa6 0x190c2fc844b0892) (w 0x198c22a86450cbe 0x220c2d840758c36 0x1d42ac84ff1042 0x30c05e86050bc2)) (q (w 0x186c05a8115017e 0x7240e681db0a16 0x183c10e8669100e 0x197c30182af0582) (w 0x146c31485cb0c8a 0xc21d87e70432 0x1d633381290c5a 0x1faa039c0730c35))) (q (q (w 0xabc03a81dd0582 0x10ec3f380730c06 0x1ce094862d0006 0x1ff4069835d0121) (w 0x11ac383814d0426 0x78c09a40758a36 0xee4223842306ea 0x19041f581390686)) (q (w 0x197c03a8073099e 0x11ac22e851b0c8a 0x133a03ac43b0006 0x11ac03a81290256) (w 0x23c0a485e080eb 0xa03bc00300ce 0x1d41f9402b8056 0x1f7430181d90596))))))) (q (q (q (q (q (q (w 0x16c1d786db0bb2 0xbac00180d30136 0x1ee322865f0622 0x18040e08019055d) (w 0x26c36d85d900f6 0x191432f80d30622 0x186c08885b308d6 0xd9c3a4886280fb)) (q (w 0x195c2e587790c76 0xfe420384130db6 0x8dc31a86030bb2 0x88411d823d0462) (w 0x16cc30d846b00fa 0x19ac00186450cbe 0x1dc23b4081895e 0x18ec1b3836b0c96))) (q (q (w 0x104c32b85cb0246 0x190c2fc83f9080e 0x199c257866b0cba 0x1de30d86350102) (w 0x1c62042c08308ed 0x204333801f0ea2 0x1dc257866b0c6a 0x10c406a872e810f)) (q (w 0x192c043836b0cae 0xc322865f010a 0x1de03b80810cce 0x16cc03b8367010d) (w 0x884040824f0c06 0x16cc21d87e680ef 0x12bc335800300ee 0x19a402f821e80ef)))) (q (q (q (w 0x6439840858cce 0x18d432b8085010f 0xc11a85970386 0x21404383b2810b) (w 0x204257866b0c36 0xc03b82350386 0x9a417440778b66 0x7c3318147051e)) (q (w 0x139c33e801b0bc2 0x15a42b085b109fe 0x183c11084810f32 0x1f6c040866706e2) (w 0x19a438c84670566 0x8bc30185b30546 0x19ac00180770466 0x8840314085895e))) (q (q (w 0xd142a586e906e2 0x199c32b808507f2 0x1dc15987db0102 0x9ec3c640858006) (w 0x19a403188070926 0x199c031c61b0e9a 0x8840408667101a 0x16c4151860f0472)) (q (w 0x8cc11786030526 0x19ac03b80850006 0xd9c1c54087895e 0xcb430d84a100c6) (w 0x16c404380030876 0xa8c2d980850526 0x8bc119860f0c06 0x19ac001822100ee))))) (q (q (q (q (w 0x18e0408667095e 0x9ec38f88a5014d 0x186c194866901da 0x10ec33180030b66) (w 0xa2c31440778c1e 0x142c18481068103 0x1dc41c80ed0b62 0x1474316865f0876)) (q (w 0xc30d85b30652 0xf42f0407781aa 0x1dc23b872700ce 0xca408e86670c5a) (w 0x21630d85b30006 0x16cc31680d500f5 0x1ac133407b8c36 0x6940c785970bc2))) (q (q (w 0x10ec22785b106b6 0xbec33486630062 0x199c314862d095e 0x183c042864b00f6) (w 0x4167407b8b66 0x13cc29b82cd003a 0xff439d86dd0092 0x10ac2148369079e)) (q (w 0x149c2be86e90d7a 0x61b585210a4a 0x76011805f0a69 0x10ec3a482f501d9) (w 0x4325832900ee 0x12bc2e58669003a 0x190c31480190c5a 0x16cc22a80230cba)))) (q (q (q (w 0x1ec31a861b07c6 0x199c03e862c803b 0xdac01b401d803a 0xde1a9800310c6) (w 0xca417c808d06c9 0x1f6c035803c8093 0x18b400e80030c6a 0xa8c00d85b0807b)) (q (w 0x8cc30786030062 0xac31a8667045e 0x88401180030572 0x199a00dc62d003a) (w 0xfe4093800107be 0x6c29386bd0852 0x197432180ff0102 0x16cc22a80230c8a))) (q (q (w 0x12bc316861b07c6 0x19a400c85cb0c52 0x180a015c01d006e 0x199c11b82310bb2) (w 0x1af421483f90002 0xc32e86430a4e 0xf8c2d984550046 0x18a4257862d0c36)) (q (w 0xdc33480190b96 0xa240314031803a 0x74011802b0036 0xf200dc0310c52) (w 0x41403182890572 0x8c018801b0bc2 0x172c314801d0442 0x7a41d3401b8032)))))) (q (q (w 0x74011810500c6 0xca400c85cb0c52 0x6c325861b0b66 0x7a401783ac8057) (w 0x45c08a80630a16 0x23c39a88010096 0x192c194802b0bc2 0x18a400c85cb0036)) (q (w 0x197c2d9861b003a 0x6e01180030c8a 0x195c30d8407008d 0x6c32b873f0036) (w 0x3b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3579438404525023410699940886058037714115362845),(1,1425522),(2,129204361617547),(4,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,810742502202146832),(12,157),(13,933985),(14,13490192498),(15,1139542662891585597),(17,933921),(19,1974446),(20,1058442681200779432),(25,542281209391555010140188172302),(28,55616823422433217888854151),(32,1013430875927601309),(33,8006643616849647968390),(34,70428083376767420421308561),(36,1058466322848276615),(40,544755279439118145865691332752),(44,8670996659618042208395),(45,5132053817309495511269981197672624),(46,130305953980587),(48,869298643475431538),(52,9335115471219240378523),(57,8670820983494151356530),(58,9335137998010651467890),(76,299615645461932311582196629529),(79,9335137998015148032176),(83,1058466322848489614),(84,130568453148416927244681254),(87,1008911880251703329),(88,16912678936),(89,15101304989),(91,15034171488),(93,544757696257681158551681302668),(96,1058466322848080019),(100,1026944423119003793),(104,117570471175457090184601610),(105,1139543212648169648),(106,205),(108,716156462586454049),(114,7969939309027394764934),(116,125),(117,12953559213),(119,869282149592932502),(120,1013416031379906705),(124,932341340871843987),(126,299616552525263421529146122272),(133,68008718901850589315121288),(134,71032804604064704868483266),(136,139104395944141),(142,16174817394),(146,12886147129),(147,1139531116543754394),(150,34156139256653302219358225),(152,121508115734677),(153,869298093518168209),(155,139102986379445),(157,864778000343892001),(158,132506990543048),(159,34156139261156903793066016),(167,1008911880251736097),(172,981890832310321287),(175,544759813944144032382082695302),(182,596758131740044746872449204366),(183,344403642764237293596977221545534171635726),(187,1008911880117420065),(191,68917073743775511530954897),(195,76472970819351583290286225),(204,229),(205,9335079445721696051394),(207,8412584594056007590023),(209,986375740105891990),(216,7637740263871517638790),(217,873792345753075846),(219,124804368777350),(221,1139534415279677597),(222,873791246241448070),(223,873797843311214726),(226,279803768244540444497489870862),(231,11275657350),(233,87421443252359),(234,96218006151303),(235,71637267482341324170477710),(238,128104850071694),(239,9335065917323714224142),(242,128105991053492),(243,1008893188419747873),(245,8264852999535111446559),(246,12885377081),(248,9335137998015013855392),(249,15906463915),(250,123314123386407213708361757),(255,72846451628441024945823924),(259,8855504605810728960144),(260,83567246262329),(264,14206428078128464511811598),(266,8782716688776668839248514517295126),(267,626470506330030860124707995828),(275,1080943079298834479),(276,123616834470152191827386402),(287,8670996659618042208430),(288,1139543209829310624),(289,195),(291,1085463728806281351),(294,1572928),(299,1080917242319331386),(300,8412728729037172129949),(306,16912613392),(309,16912711708),(313,76472970819353232558006425),(314,9335110970919288848544),(316,788217906391629969),(321,9335110970919221739680),(326,564568667813825037793311727644),(331,76473229087284363586568386),(335,2064602),(336,1085495068377850032),(342,1139540462325432500),(344,1135011022362738844),(346,7969808679346279465096),(350,134703060820136),(351,11806208971939439173661),(353,9334921794991900827800),(359,12175328519691929477130),(367,8265006121922442043416),(370,12322861933837510909966),(377,76473450479740094760296642),(381,139103993077933),(384,68917073689725718932742301),(385,76473450479738995382894798),(387,1080987069898670224),(391,1139543212648316975),(392,1139543212648112304),(394,1139543212648243401),(396,76472970792326687394119834),(401,72543519107176829709254792),(402,986376289995956359),(403,8302021236950171861131),(406,1058470171138973835),(408,995394484165582994),(409,932338591153078406),(412,34155991687204313848086545),(414,792729753027223687),(418,12987016787981905428497),(419,299615645461855742692017045521),(423,864778000343957537),(426,9335079445720152088721),(431,6457081089160232714298),(432,72846193360509345704984736),(438,36572035410387666330664985),(448,72846193360509896266252482),(450,8892357580805304238225),(458,12987016787981905813536),(459,1013431425616298014),(464,119860996235410),(467,15772237994),(468,10671595659),(475,55617118610871343442477204),(477,54),(491,1026940025743884441),(496,942134),(514,8412728729038447386818),(518,8412710713539151020189),(520,1085496717980852429),(523,9335110970919289036994),(525,8412728729038312980637),(528,9335079443521531822237),(541,227),(542,810742502202261534),(544,932333094467453063),(556,139104395591853),(559,1139543212648317102),(564,1013416029701955726),(569,810742502202245148),(571,13960339598),(575,13577348635934797389872),(588,16980386013),(589,1026940026280878283),(592,1843421),(594,65289410679054060817121415),(598,1589801458478759958),(617,14351864145614343323654),(618,986394431937814670),(620,14315123789751604543522),(621,15089733908562725388294),(623,87421711687819),(631,3547409),(639,3547423),(640,14647165200672710262850),(648,34155991687194967395319822),(650,29319845686869884500394006),(652,3547447),(655,702641815480746012),(660,3547457),(664,1013428677173059743),(665,15052993570294320398402),(671,3481935),(673,1085496717980950733),(678,34156139369260889183739936),(685,11806425149669892284448),(686,24181431311140196295327758),(695,36574286124867380446691360),(699,119857237680263),(702,3383631),(710,14630912016),(712,702645114417979425),(719,684627416971264024),(724,14630977560),(727,8855148809893817745441),(729,234),(748,1139543212648267957),(754,5903674258397220945966),(757,80273610948666),(758,864771402066083904),(759,87971601719431),(760,932333094467477639),(761,119856566452358),(762,1008886590141939808),(763,127243907144476693860114454),(765,1425454),(766,1135006073687965820),(768,132506990280872),(770,1139539913509396685),(773,1008893188151312417),(781,218),(786,1917043),(790,252),(792,14631305280),(795,8412728729038447247554),(798,1135011022027235484),(799,34155991687204313848217632),(808,1062978719373934731),(809,1008905284121591904),(810,15705309280),(813,1053941280395296874),(816,120407261962387),(823,1026942225639678146),(827,1058466873409683663),(830,3449209),(831,3088705),(833,106113543651481),(837,279803768576604364068803043350),(838,279803768724178316658479456278),(842,13872496542763753201720),(843,34155991763780352463994912),(845,1008911880251637793),(846,139104060408020),(851,76472675527300427052957836),(852,68917073743779359821660314),(853,1139543212648317130),(858,87971601793177),(859,87971601784974),(860,932341340871843994),(861,6973580914923319853086),(863,2892097),(864,76472970819351584162988192),(865,1085491219751575712),(868,9335079445721964413122),(869,1139531664957218976),(871,107212988186779),(872,14765744323),(874,869298094256423064),(875,869290946961080477),(876,1139516820342284448),(877,9335079443522806939842),(879,9335137998013269033148),(880,29319698112943136232964110),(884,3481969),(885,9298028304645458460824),(889,113813010628743),(890,106113543643278),(891,29319698112917294823981070),(895,1058466322848465038),(896,8264857500385557954656),(897,72846488503903778604712080),(898,1058466322848268423),(901,986376289995858059),(903,76472970792326687528386754),(907,76472970792326687863947406),(908,139104060407989),(911,36574175471427282584936465),(912,14698438810),(913,1013416029702013078),(916,8670996659068286476482),(919,1026944424662892738),(920,864795044385005724),(922,932356186829086879),(923,702645114417717281),(926,9664618512),(928,139104060408025),(931,1139539913039519898),(933,1013430326775750810),(934,1139544861244612796),(935,1013430876196315281),(941,68916557171886655438127242),(942,711654513233231905),(943,1139539913509298381),(945,96217938993297),(947,29319698112917294823981078),(949,1139516820946149533),(954,8670983144970466771151),(958,1058466873409265803),(960,111229846392185101606518864),(962,8892357587952868016288),(967,139104395690157),(969,76473561115163589048770715),(970,87421308977176),(971,1103511116020621519),(973,76473229087284363116740802),(974,1008927827197239452),(975,1139516820946133137),(976,1008911879848984609),(979,12885844032),(981,8412728721890614984864),(982,9335079445721964552386),(984,120960977551507),(987,869291496448450713),(988,106114214731921),(989,1139516820744831129),(990,13356040359),(993,87971601817747),(995,54408192786748712834834463),(999,87421510402063),(1001,13577312602188029493265),(1008,986407078938722451),(1009,101716571013289),(1010,9298167906338033598497),(1011,1139539913509036205),(1013,1139543212648366256),(1015,8301958174457740894356),(1016,8412728724089973784721),(1021,10201489432),(1022,86871888846983),(1023,1139534415481356435),(1026,788217906391654539),(1031,123615100178952994481725446),(1034,1245208),(1035,1013416031379914905),(1036,1294366),(1037,1693485409071743032),(1039,9297870667660967288857),(1041,1139516820207952017),(1042,869290946692645017),(1043,83569393999930),(1046,1008889889078911009),(1048,869298093920878737),(1049,869298093786661009),(1051,1013416029702013070),(1052,1058470171944280203),(1055,68917073743777711762563266),(1056,1139543212648267893),(1057,927828388549615631),(1060,1080963428250927248),(1061,12081004712),(1068,711652310518341665),(1069,711654513232846881),(1070,1013428676904624273),(1076,942182),(1077,1835104),(1079,16107069552),(1080,983155),(1081,120),(1087,13825368142),(1092,972892981723054215),(1093,1013430876934512799),(1094,76472970819346636159336608),(1095,534854175943384603354314457224),(1097,864795043848069276),(1100,120409610764444),(1101,10551893412126692392977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2342736,get4 s2342736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2342736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8b409f84670d39 0x199c0118635003e 0x178403581de8057 0x6c32b802b032e) (w 0x16cc2cb862d0c96 0xddc1c4801d085e 0x6c32b8367070e 0xa5c327401d85c6)) (q (w 0x195c322865f0972 0x18b431485b30036 0x8bc030401d803a 0x6a440b8825058e) (w 0x9dc13d86350b62 0x6c32b800304de 0xe4c1cd87748007 0x18b40d5879b0c0a))) (q (q (w 0x1ca408e84310866 0x191430d86370876 0xae00d86570cbe 0x28c24980730e99) (w 0x19dc33e83930d2a 0xe6c14b85230866 0x181415b83d5024e 0x198c011801f0f36)) (q (w 0x191430d86370876 0x18d400d86570cbe 0x18b200fc62d0cce 0xe6c3c283f300ea) (w 0xac00f854305d6 0x197c001861b0c6e 0x10ec00d86570c8a 0x183c334801d0b66)))) (q (q (q (w 0x6e0b2889a8007 0x137c2f787c30b3d 0x216415982df003b 0x7e0ad882d0b56) (w 0x1f1a011c4130d4d 0xb24266825f048a 0x56c20982a90f3e 0x16ac00e859d0162)) (q (w 0x7600f85a502b6 0x167c02780230161 0xc9433084d5021e 0x7c2d2801d0c16) (w 0x19842cf401d82b6 0x216c2c8870b0bde 0x16a42d5815b003a 0xb2442486d4803b))) (q (q (w 0x8e0678814803f 0x1b42015c40707e5 0x46c41b402f880e 0x59c2bf403188d2) (w 0x5ac2ce40378b06 0x161a01bc03702fa 0x1864421806d0326 0x17f4255865a807b)) (q (w 0x12e0448158808f 0xe42027c1891009 0x12d4001405f811e 0x18e0d4802280c3) (w 0x1ce17382e10f35 0x1d60cb81910249 0x1de175834b0175 0x1024020843507aa))))) (q (q (q (q (w 0x10d203dc18b021e 0x81422c407d82b6 0x60c2c640818f1e 0x1872042c631016e) (w 0x21e30985bb02f6 0x18bc2df81730b4d 0x128c33f82b68113 0x8ec04f408d84ee)) (q (w 0x256209861a8123 0x26e2d6815d0b85 0x26c40a815d0519 0x1d740f584150832) (w 0x26e04a814502b6 0x176a04ec0df0e01 0x198428f40a190b6 0x1e74051c70b0bde))) (q (q (w 0x25424c80a102b6 0x186a052c1750136 0x170c2df80a50db6 0x17d2052c09502ea) (w 0x186c2f7870b0cc2 0x2840ad80a50157 0x7404d80950932 0x5c42e040a58932)) (q (w 0x2942c8858f0b56 0x187204ac0950932 0x78402140a5896a 0x4c407980f701b2) (w 0x5dc0ad80db01de 0x5e4239404383ce 0xa8c02140b1802a 0x2540ad82c70596)))) (q (q (q (w 0xbec2d9404382ee 0x10c140827f0162 0x126404a8177014a 0x2960b1886a8087) (w 0x206405284b50b75 0x43430d40a58932 0x77400640b18b66 0x2e613b82b6816b)) (q (w 0x2ee08a81170bd5 0xaea061c36708f9 0x102436840d98d7e 0x66406440e38d9e) (w 0x10440cc81fe8193 0x3b60cc82ea81cf 0x1b02077c1990935 0x66436440f78332))) (q (q (w 0x41e0cc83d6820b 0x1b6a084c1990d51 0x66438b41138332 0x4760cc872e822f) (w 0x42091c1990eb5 0x66400440118332 0x4960cc87848013 0x1032094c1990cdd)) (q (w 0x6643cd412b8332 0x4c60cc8420825f 0xc6209ac1990e1d 0x6643f841398332) (w 0x5060cc8380827f 0x1eb20a4c1990335 0x66420d414d8332 0x5660cc888c82a3)))))) (q (q (q (q (q (w 0x5b20b3c19904b1 0x6641c2416b8332 0x360cc800c82db 0x5fa0bcc199030d) (w 0x6640b7417b8332 0x5f60cc87aa82df 0x1620bfc19906a9 0x6640eb40598332)) (q (w 0x6160cc819e8303 0x85a0c3c19904e5 0x66441f41898332 0x66e0cc83008323) (w 0x16a0cec199047d 0x664086405b8332 0x67e0cc82f2821b 0x27a0d0c19906c1))) (q (q (w 0x664039409f8332 0x1de0cc807680e7 0x24203dc19900f5 0x66420240918332) (w 0x2c60cc80b0834f 0x27a05ac1990169 0xaec05c82210522 0x2104046419984ee)) (q (w 0xc4422682910262 0x2362358487013e 0x4d20d4c0610c29 0xc540a040a7814e) (w 0x12b209ac2e3080e 0x5062b784270922 0x6b613d80cf02d2 0x21ac04380010ab5)))) (q (q (q (w 0x21c425884a90966 0x1e9c25a85bb0c3e 0x74c0ca82090352 0x21bc03687a70b0e) (w 0x1c14013887f007a 0x2ec00c85b30bf6 0x55c30d84b50f9e 0x2643fd402780ce)) (q (w 0x161c3b1803d90d2 0x1e9c0f682bb045a 0x642dd80010776 0x12a425984b50c3e) (w 0x12443f84b110e2 0x1b60d4861b0b66 0x21c403686f50079 0x16cc024887f0776))) (q (q (w 0xd1c434403d8c36 0x10c439e87a706ce 0x105c0ca888b00ea 0x16cc01e861d080e) (w 0x90c438862d096a 0xf630d815702b6 0x91c355806902d5 0xf4313846b0876)) (q (w 0x90c3e780bb004e 0x18b425a85b30c36 0x774300402780ce 0x1ac2c3823d0fd6) (w 0x10ec355832910fe 0x18b425a861b08d6 0x39201ec5b300ce 0x1a634e874105c6))))) (q (q (q (q (w 0x44c09483090795 0x76c1cf80ad00d2 0x8d419e821d0bd6 0x1f9c0328243096a) (w 0x117419480d50032 0x16cc30d862d0876 0x8743de83ca80d3 0x1a5c2d18221020e)) (q (w 0xfa4052886b0132 0x3438c83f90942 0x21fc035858700d2 0x19c30d845d0652) (w 0xeec06a80190486 0x113c316843b0fce 0x21bc43885b310d2 0x12d401385d3007a))) (q (q (w 0x2942a6886a801b 0x2b409f806987f2 0x9443f812707ea 0x7cc0e786f30ffa) (w 0x18b430d821b043a 0x21a422780190486 0xafa012c46710e2 0x1e9c0f685690a52)) (q (w 0x94110823908fe 0x642dd88710ba6 0x962338869096a 0xca41b283c5022d) (w 0x1ec43ff806880db 0xcf410d85eb03e6 0x1ac2c38025046a 0x34233806d10fe)))) (q (q (q (w 0x21a43f3844f00ca 0x18b430d80d50876 0x16cc00c887100ce 0x9c2e9803d10de) (w 0x1ec408c400d896a 0x10ec0ce402587ea 0x16cc30d85fb1086 0x9c006803d896a)) (q (w 0x1961e981ac801b 0x174c3fd83f910d6 0x35c1f9802b0776 0x17ac1cf80bf01be) (w 0x18b425a861b10e2 0x10c203ac00d00d3 0x9441b640a5827e 0x2b60d4880f09b6))) (q (q (w 0x1960d481f500c9 0x187420384170149 0x161c17e80ad00ca 0x1d1c035806f01da) (w 0x1fec43f85bb024e 0x643fe83bb0ba6 0x1bfc43885e90c3e 0x5c070802d01ba)) (q (w 0x186c00680750016 0x19c31684b50b66 0xf40f783a6801b 0x16cc30d800d065e) (w 0x21ac4138140802f 0x128404a83bb04f6 0x1df406687fb07f2 0x21c400b802701b6))))))) (q (q (q (q (q (q (w 0x18b425a85b30c36 0x704014400d801a 0x16240b285d4802f 0xd12013c0370b4a) (w 0x472014c18301b2 0x3242cc402d8e9e 0x207c0b481650cb2 0x176201bc6470bc6)) (q (w 0x10d201ec1890606 0x1402032c17d0832 0x6a429940678352 0x2960d484d280eb) (w 0x7d2056c1a901a1 0x6a400040bf8352 0x34607087228003 0x286050814503d5))) (q (q (w 0x61a06bc02f0269 0x1642d940d9805e 0x101c2ec40598876 0xce1b5803281cb) (w 0x2262071c0e30e41 0x6ca08bc6d10826 0x7bc32841198486 0x37401a82b4824f)) (q (w 0x50600c885a826b 0x2543b581370585 0x4de0a0862d02b6 0x4dc2c880a30c35) (w 0x740ba815b0282 0x43c05b401d884a 0xe9c32a40a3803a 0x2740aa805700aa)))) (q (q (q (w 0x740ad80a302a6 0x163c0ad80aa80ab 0x205402a85c102e2 0x534016401d803a) (w 0x15e14f805582f2 0x2ea04ec11b0026 0x1f0c2f940a380c2 0x17bc00e80a3013a)) (q (w 0x1842f5409d82b6 0x27439180df0157 0x2760ad85ef003a 0x274007870b00ad) (w 0x16ea02bc01d02b6 0x12d404ec58702e2 0x15c40a80030752 0x16540b885c8816f))) (q (q (w 0x43e032826481bf 0x43c1b9815904c9 0xdcc0ac826a821f 0x46c032826a8237) (w 0x20540ad810f02e2 0x171a087c057003a 0x4741358073096e 0xc021826a8237)) (q (w 0x27400e811b1116 0x166208dc81500ae 0x222c00180430952 0x1bac424863c826f) (w 0x12dc2c9401f803e 0x4dc08e801f00e6 0x56c23c811b02e2 0x15c04e801d0416))))) (q (q (q (q (w 0xd3409e401f902a 0x1ce1ec811d0252 0xc4049857701a1 0x49403985310342) (w 0x56c087801f01be 0x15c105801d102a 0x5c42df401f816e 0x15c40a801f0b16)) (q (w 0x5c42e7401f8032 0x15e07480318b32 0x11a039c4a90061 0x6fc0de84610586) (w 0xd0402581b70232 0x47403d819b0692 0x1b5c02787c307b2 0x11c0dd862c808f))) (q (q (w 0xc04a8072808f 0x7c2fd8243008e 0x74445815b102a 0x11c03280568097) (w 0x7c2fd8243102a 0x55a027c15b003a 0x15e025815b0786 0x16cc1ec83d5025d)) (q (w 0x164c0b885c680f7 0x1bac10984ab08c6 0xd2402b807b0062 0xf5408e804f01de) (w 0x20540ad80470096 0x90c00f85fb003a 0xac4100821a8063 0x8e403f80c900aa)))) (q (q (q (w 0x90c01880f11062 0x56c00e801f0bf6 0x20540748036803b 0x414219401f803a) (w 0x1941c18389023a 0xa1200fc15b003e 0x3c00981190fc6 0x20c412d801f0016)) (q (w 0x162a00fc15b01e2 0x992018c5d702ca 0x26c31640378552 0x5412e87ef00a2) (w 0xdc16482c70466 0x20540ad86d702ca 0x5600e801f0eba 0x9743f780b300a1))) (q (q (w 0xb241638233087a 0x3a435d40378dae 0x7c3ae8015006e 0x5600e82b302b6) (w 0x7400a80190141 0x14640548002802b 0x17140e5844f04da 0xeec0ae80cf0b9a)) (q (w 0x542fd8019102a 0x4741cb874e802b 0xe5a00fc5d707b2 0x7e00f843310ba) (w 0x64050815b002a 0xb42194015803a 0x173413d8014805b 0x56c00f815d0776)))))) (q (q (q (q (q (w 0x7440a80190142 0x5f402282a0802b 0x542d78249071a 0x7c0ae85bf005a) (w 0x20540ad80190142 0x2cc3ae4015803a 0x7e00e80150c16 0x10cc21a81490c59)) (q (w 0x543058031003e 0x560ad8815003a 0x761ed84a10865 0x194a00fc15b002a) (w 0xb6239843d02c6 0x540ad81331066 0x1f92018c019003e 0x1ee400a403781d2))) (q (q (w 0x3ac00f8019005a 0xa8c01b402d8062 0xb1c00c801f005a 0x56c00a802d04fe) (w 0xb400c81e6805b 0x81c156401f803e 0x464199402d8592 0x1edc14083b68063)) (q (w 0xc2008c0bd0022 0x1a0c35b80530be2 0x243b580388063 0x440188093030a) (w 0x1a0c35b805301b6 0xb2018c6cb0013 0x7041538241083e 0x1eec01880090086)))) (q (q (q (w 0xc0ad8015003e 0x1b64412884a805b 0x56c00a87bb005a 0x208c00880aa805b) (w 0x36c3dd802d0bde 0x1a0c0ad86b700a6 0x463168015003e 0x12a42cc81830cb1)) (q (w 0xc03c8011049a 0x68c0088084802b 0x1e4008810b02ee 0x56c07081530042) (w 0x50c1a884d0803f 0xaac09880f3057a 0xf6c0bb8015018a 0x70c15a83dd020e))) (q (q (w 0x2c008815b003e 0x55c010807901c2 0x9d200ac0e102b6 0x2c0ad862d012a) (w 0x1e42d980110f42 0x3840ad8157002a 0x3ec0f2831a802b 0xd41ee82f7026a)) (q (w 0x53c34d80dd0256 0x2c008815b015e 0x69c21b401f802a 0x1f4005815b003e) (w 0x8600c814e803f 0x186c00a801f0022 0xd3c0648026803f 0xf6c0b38432805b))))) (q (q (q (q (w 0x56c013869b0276 0xc4c00a800b0022 0x3241a7401f803e 0x4400f8035015e) (w 0xb200fc0150016 0x9e00a800b0022 0x10240b383a11111 0x2c00380c70866)) (q (w 0x9c1ed80dd01ea 0x10ca016c01f02b6 0xad407a802d0662 0x56c01380dd07b6) (w 0x54010801f000e 0x4fc03940078022 0x10cc21b84030006 0x44044881502b6))) (q (q (w 0xc9c39b85ec802b 0xf5408e81a702f6 0xac3308007002a 0x54c06d874b0112) (w 0x1c051801102b6 0x1c25a80ba802b 0x1e540a9401f8006 0x1984003851f02e6)) (q (w 0x1c2c39b402182b6 0x860ad80210d6a 0x20540b8870b0b11 0x842de85ed0d6a) (w 0x56c33080070022 0x10403b819a800f 0x7c00386b50812 0x56c00a82d70736)))) (q (q (q (w 0x16ec0b085d2800f 0x1e003861a802b 0xc00c84b5010d 0x1e9a003c0070022) (w 0xc00c84b5002a 0x55a003c011000e 0x5a008c08f078e 0x4642324015845e)) (q (w 0x52a009c01305aa 0xf3c03a401789fe 0x16c1d78138803f 0x44404f831101da) (w 0x154403880168043 0x4041ca80ad014a 0x2fa00bc1210206 0x9e28a876707a2))) (q (q (w 0x1bdc18f83d1003d 0x9c056806f0aba 0x8ac11484d9002e 0x2e415d829b0532) (w 0x943cb8792802f 0x101c07b819107ea 0x7e02c832901c6 0xfac3fe815f055d)) (q (w 0x8404f870302da 0x45c0cf846b01a6 0x161c03582e48043 0x15f400c8021047a) (w 0x18ac30e81990a42 0x20430281450c32 0xf422f812707c2 0x10ec235845d063a)))))))) (q (q (q (q (q (q (w 0x186a010c5b3096a 0x9e21d86ab0652 0x5a010c5b30042 0x16ec000860903da) (w 0x12f430c836b0032 0x186c43883e308aa 0x8431385e90c3e 0x161c1168028802f)) (q (w 0xfe420581810106 0x117400c802503da 0x5c0ce80590652 0x51408b843b0c4e) (w 0x21ac25a80210c36 0x30a00bc62d0b66 0x43400f402188ce 0x1cc422c82ae803f))) (q (q (w 0xa606b80e50dbe 0x94011805d0429 0x15cc2fd88390776 0x10ec104881b01fa) (w 0x35400f8019096a 0x51430d82430b66 0x133c434886f089e 0x18b425084cd0926)) (q (w 0x47c27780968057 0x1f4c096806b0ad2 0x5fc2c3836f045a 0xa4426784670056) (w 0x186400c85bb0942 0x16cc31680d5003e 0x12d40a2861b0486 0xae434886f089e)))) (q (q (q (w 0xf3426480210861 0x1ba434a84a70926 0xadc29185250cfa 0x21bc01581ed089e) (w 0x128431682430052 0x16cc25a801910d2 0x1e9c00b88710c36 0xdc419c40178006)) (q (w 0x180404688928043 0x204235823d013e 0x5e00380168057 0x19a016c2570c31) (w 0x14fc29c835905de 0x52c0e284fb059e 0x11ac30287028063 0x4240d58586806b))) (q (q (w 0x2c417a87e0806f 0x1243af81130bd6 0x18b41968329004a 0x185c21d861b0032) (w 0x940248068804b 0x51421d861b065a 0xc8a012c0610006 0x32c0d281c3060e)) (q (w 0xec0c284a5111e 0xe6c1e280ed0bd6 0xcc30283c1073e 0x64316800d1072) (w 0x5430b843b0c36 0x9430c80990b46 0x1874311862b0c4e 0xc0308609019a))))) (q (q (q (q (w 0xc743748780802b 0x340a581c509f6 0x9430c861d0876 0x1843158623089e) (w 0x9401680150006 0x16cc03086270c3a 0x69401f888e802b 0xe7c1cd822701da)) (q (w 0x3540198511020e 0x340ce8619005a 0x185c21d861b0032 0x18ac313844f0c3a) (w 0x188c00a85fb0396 0x182406785a3019a 0x186a019c00300c2 0xc201cc43b033a))) (q (q (w 0xe9419a804d07ca 0x1a343458211038a 0xe430c802d1086 0x187c0a284550066) (w 0x17ec0e586270c3a 0x1843118609002a 0xe200ac0070b66 0x1ee43004025804a)) (q (w 0x11ac22f823b006a 0xb621d861b0c5a 0xc7406983670dc1 0x1aac413823b001a) (w 0x10ec316802d08be 0x9400186190c3a 0x16cc0038061002a 0x8c031801c802b)))) (q (q (q (w 0x7a00ec609002a 0x185c30d862d01aa 0xda011c145002a 0x13e40a3801b01fe) (w 0x3643fd827b0bee 0x5430d862d0942 0x7431586090c2e 0x113c01186190006)) (q (w 0x18431186270c56 0x2c00780128037 0x340b7400b85b2 0x49c091836710fe) (w 0x67c3558431003e 0x90c235845f01ae 0x186c31684a101aa 0x6c00a81450876))) (q (q (w 0x3e2d980070006 0xca4008808f014d 0x17941e487348023 0x54a009c3530bf6) (w 0x1bfa00ac1150182 0x6dc220808b0792 0x4c105819d002a 0x4e02c83e30652)) (q (w 0x1607c80050361 0x16ca007c00f1031 0x4e30d800f0026 0x212c41287b90011) (w 0xbec04c87fb0f76 0x21fc434886f10e2 0x18b44358013001e 0x240f8862c8013)))))) (q (q (q (q (w 0x2ea004c5b30876 0x4e330835f03aa 0x261dd80090005 0x21c413d871f10d1) (w 0x5631385a30b0e 0x10ec0ce808f00d9 0x63c25a80148037 0x21ac004800f0326)) (q (w 0x39c02f40158006 0x34c18887eb016a 0x117c048823b0546 0x64c00a80810876) (w 0x16cc3168009001e 0x186c01782828013 0x1ae2007c00f032e 0x22002c0050aee))) (q (q (w 0x2631685b3001e 0x4940a886c302cd 0x5604785fa801f 0x17ea00ec2790bf5) (w 0xac2fd40118022 0x4e00985fa803f 0x22002c0050bf5 0x2062004c3bb000e)) (q (w 0x186a00bc009002e 0x1e9a00dc0170036 0x2ec00e40238012 0x1fec39e81d3031a) (w 0x404c855b0042 0x6425985bb010e 0x189c30c844f0c36 0x2430f861d0c46)))) (q (q (q (w 0x115425a802304ee 0x21c400d84bd002e 0xb9200dc0270003 0x14842c3857d001a) (w 0x18ac30c8199003e 0xc7400580090c3a 0x10ec18780070d56 0x12d4000801b0046)) (q (w 0x18fa000c62d0006 0x62c007400d86de 0x6e004824c801f 0x11da002c0110009) (w 0x113c116863f06ce 0x18431186270b0e 0x2c00a8005032a 0x9dc00080170032))) (q (q (w 0x4c30d40058036 0x36116800c8023 0x4600b80610021 0x18642c3844f0019) (w 0x65403086230c4e 0x6c13b80050022 0x2a2002c001002e 0x21bc227855b0a52)) (q (w 0x6c13b81cb0006 0x344348002801b 0xa430d4005800a 0x24002800b001e) (w 0x1c31680170002 0xeec001862510e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h61 h93 h95 h107 h123
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2342736 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1107 82),Z2354,Z4021⟩,⟨Z335,Z1437,(R (R Z2883 u55 55) u64 64),Z335⟩,⟨Z619,(R u34 Z1803 34),Z3488,Z619⟩,⟨Z796,Z2051,Z3896,Z796⟩⟩,⟨⟨(R u65 Z115 65),Z1182,Z2375,(R Z4058 u93 93)⟩,⟨Z387,Z1538,(R (R Z3092 u59 59) u64 64),Z387⟩,⟨Z681,Z1877,Z3614,Z681⟩,⟨Z818,(R Z2115 u121 121),(R Z3923 u91 91),Z818⟩⟩,⟨⟨Z187,Z1223,(R u98 (R u82 Z2577 82) 98),Z4094⟩,⟨(R u65 Z447 65),Z1646,(R u61 Z3184 61),(R u65 Z447 65)⟩,⟨Z722,(R u98 Z1932 98),Z3688,Z722⟩,⟨(R u82 Z906 82),(R u123 (R u107 Z2199 107) 123),Z3952,(R u82 Z906 82)⟩⟩,⟨⟨Z287,(R u82 Z1331 82),(R Z2749 u119 119),Z4152⟩,⟨(R u107 Z556 107),(R u98 Z1735 98),Z3333,(R u107 Z556 107)⟩,⟨Z780,(R (R Z2008 u111 111) u119 119),Z3828,Z780⟩,⟨(R u82 Z1008 82),Z2267,(R Z3978 u121 121),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1119 82),Z2359,(R (R Z4034 u91 91) u93 93)⟩,⟨Z343,(R u61 Z1456 61),(R (R Z2909 u119 119) u128 128),Z343⟩,⟨Z628,(R u98 Z1826 98),Z3521,Z628⟩,⟨Z806,Z2055,Z3903,Z806⟩⟩,⟨⟨(R u65 Z126 65),Z1197,(R (R Z2459 u47 47) u64 64),(R (R Z4062 u93 93) u121 121)⟩,⟨Z400,Z1542,(R u63 (R u61 Z3125 61) 63),Z400⟩,⟨Z700,Z1892,Z3619,Z700⟩,⟨Z822,(R u34 Z2135 34),Z3930,Z822⟩⟩,⟨⟨(R u1 Z207 1),Z1228,(R (R Z2616 u55 55) u59 59),Z4104⟩,⟨(R Z509 u66 66),(R (R Z1656 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R Z509 u66 66)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1943 98),Z3760,(R (R Z748 u31 31) u47 47)⟩,⟨Z917,(R u123 (R u107 Z2216 107) 123),Z3957,Z917⟩⟩,⟨⟨Z308,Z1344,Z2778,(R (R Z4165 u121 121) u124 124)⟩,⟨Z593,(R u98 Z1742 98),Z3352,Z593⟩,⟨Z784,Z2016,Z3832,Z784⟩,⟨Z1023,Z2307,(R Z3985 u93 93),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1155 u31 31) u55 55),Z2364,(R (R Z4048 u91 91) u124 124)⟩,⟨Z348,Z1500,(R u61 Z2919 61),Z348⟩,⟨Z651,(R u98 Z1837 98),Z3543,Z651⟩,⟨Z810,Z2059,Z3911,Z810⟩⟩,⟨⟨Z139,Z1212,(R (R Z2482 u111 111) u128 128),Z4069⟩,⟨Z404,(R Z1551 u93 93),(R u63 (R u61 Z3135 61) 63),Z404⟩,⟨Z704,Z1900,Z3639,Z704⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),(R Z3937 u121 121),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1251,(R (R Z2695 u115 115) u124 124),Z4132⟩,⟨Z524,(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),Z524⟩,⟨(R Z772 u111 111),(R u98 Z1950 98),Z3764,(R Z772 u111 111)⟩,⟨(R u18 Z972 18),Z2240,Z3962,(R u18 Z972 18)⟩⟩,⟨⟨Z318,Z1398,Z2787,Z318⟩,⟨Z611,Z1765,Z3439,Z611⟩,⟨Z788,Z2031,Z3861,Z788⟩,⟨(R Z1070 u93 93),(R Z2324 u111 111),Z3994,(R Z1070 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1178 u119 119),Z2369,(R Z4053 u93 93)⟩,⟨Z378,Z1512,(R (R Z3012 u121 121) u124 124),Z378⟩,⟨(R Z665 u93 93),(R u98 Z1841 98),Z3579,(R Z665 u93 93)⟩,⟨Z814,Z2063,Z3917,Z814⟩⟩,⟨⟨Z175,Z1216,Z2513,Z4080⟩,⟨(R u1 Z417 1),(R (R Z1630 u31 31) u64 64),(R u63 (R u61 Z3140 61) 63),(R u1 Z417 1)⟩,⟨Z718,(R u34 Z1916 34),Z3665,Z718⟩,⟨(R u18 Z890 18),(R u98 Z2160 98),Z3942,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1302 18),(R u61 Z2720 61),Z4140⟩,⟨Z543,(R u98 (R u65 Z1695 65) 98),Z3321,Z543⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1983 u47 47) u55 55),Z3792,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z998 82),(R u107 Z2254 107),Z3971,(R u82 Z998 82)⟩⟩,⟨⟨Z331,Z1403,Z2859,Z331⟩,⟨Z615,(R u107 Z1790 107),Z3463,Z615⟩,⟨Z792,Z2043,Z3872,Z792⟩,⟨(R u18 Z1088 18),Z2329,(R Z4011 u121 121),(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1109 82),Z2356,Z4022⟩,⟨Z336,(R (R Z1442 u91 91) u124 124),(R (R Z2884 u55 55) u64 64),Z336⟩,⟨Z620,(R u34 Z1810 34),Z3493,Z620⟩,⟨Z797,Z2052,Z3897,Z797⟩⟩,⟨⟨(R u65 Z116 65),Z1190,Z2377,(R (R Z4059 u93 93) u115 115)⟩,⟨Z388,Z1539,(R (R Z3093 u59 59) u64 64),Z388⟩,⟨Z694,Z1881,Z3616,Z694⟩,⟨Z819,Z2117,(R Z3924 u93 93),Z819⟩⟩,⟨⟨(R Z190 u66 66),Z1224,(R u98 (R u82 Z2583 82) 98),(R Z4097 u121 121)⟩,⟨(R u65 Z450 65),(R Z1653 u95 95),(R u61 Z3187 61),(R u65 Z450 65)⟩,⟨Z723,(R u98 Z1936 98),Z3745,Z723⟩,⟨(R u82 Z907 82),(R u123 (R u107 Z2206 107) 123),Z3954,(R u82 Z907 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),(R (R Z4155 u115 115) u121 121)⟩,⟨Z565,(R u98 Z1736 98),Z3335,Z565⟩,⟨Z781,(R (R Z2009 u111 111) u119 119),Z3829,Z781⟩,⟨(R u82 Z1009 82),Z2276,Z3980,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1129,Z2361,(R Z4035 u91 91)⟩,⟨Z344,(R u61 Z1457 61),(R (R Z2910 u119 119) u128 128),Z344⟩,⟨Z645,(R u98 Z1827 98),Z3525,Z645⟩,⟨Z807,Z2056,Z3905,Z807⟩⟩,⟨⟨(R u65 Z127 65),Z1200,(R (R Z2460 u47 47) u64 64),(R (R Z4063 u93 93) u124 124)⟩,⟨Z401,Z1545,(R u63 (R u61 Z3126 61) 63),Z401⟩,⟨Z701,Z1893,Z3620,Z701⟩,⟨Z823,(R u98 Z2145 98),Z3931,Z823⟩⟩,⟨⟨(R u1 Z211 1),Z1229,(R (R Z2619 u55 55) u59 59),(R Z4111 u121 121)⟩,⟨(R Z510 u66 66),(R (R Z1657 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R Z510 u66 66)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1944 98),Z3761,(R (R Z749 u31 31) u47 47)⟩,⟨Z935,(R (R u107 Z2218 107) u111 111),(R Z3958 u121 121),Z935⟩⟩,⟨⟨Z309,(R (R Z1364 u31 31) u59 59),Z2781,(R Z4166 u121 121)⟩,⟨Z594,(R u98 (R Z1745 u66 66) 98),Z3359,Z594⟩,⟨Z785,Z2019,Z3854,Z785⟩,⟨Z1048,Z2311,(R Z3986 u93 93),Z1048⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1158,Z2365,(R Z4050 u93 93)⟩,⟨Z349,Z1501,Z2965,Z349⟩,⟨Z653,(R u98 Z1838 98),Z3572,Z653⟩,⟨Z811,Z2060,Z3913,Z811⟩⟩,⟨⟨(R Z165 u2 2),Z1213,(R (R Z2484 u111 111) u128 128),Z4070⟩,⟨Z405,Z1606,(R u63 (R u61 Z3136 61) 63),Z405⟩,⟨Z705,Z1901,Z3641,Z705⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),(R Z3938 u124 124),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1287 u91 91) u93 93) u121 121),(R (R Z2697 u115 115) u124 124),Z4134⟩,⟨Z529,(R u98 (R u65 Z1689 65) 98),Z3317,Z529⟩,⟨(R (R Z773 u95 95) u111 111),Z1958,Z3773,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z973 18),Z2242,(R Z3965 u93 93),(R u18 Z973 18)⟩⟩,⟨⟨Z320,Z1399,Z2788,Z320⟩,⟨Z612,(R Z1770 u43 43),Z3452,Z612⟩,⟨Z789,Z2039,Z3864,Z789⟩,⟨(R Z1074 u93 93),(R (R Z2325 u111 111) u125 125),Z3998,(R Z1074 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1179 u95 95) u119 119),Z2370,(R Z4055 u93 93)⟩,⟨Z382,Z1514,(R (R Z3013 u121 121) u124 124),Z382⟩,⟨(R Z669 u93 93),Z1850,Z3596,(R Z669 u93 93)⟩,⟨Z815,(R u107 Z2091 107),Z3918,Z815⟩⟩,⟨⟨Z176,Z1217,(R (R Z2538 u115 115) u121 121),Z4084⟩,⟨(R u65 Z434 65),(R (R Z1631 u31 31) u64 64),(R u61 Z3149 61),(R u65 Z434 65)⟩,⟨Z719,(R u34 Z1917 34),Z3670,Z719⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2161 98),(R Z3945 u93 93),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2736,Z4144⟩,⟨(R u107 Z545 107),(R u34 (R Z1729 u2 2) 34),Z3325,(R u107 Z545 107)⟩,⟨Z777,(R (R Z1984 u47 47) u55 55),Z3813,Z777⟩,⟨(R u82 Z999 82),(R u107 Z2256 107),Z3972,(R u82 Z999 82)⟩⟩,⟨⟨Z332,Z1404,Z2878,Z332⟩,⟨Z616,(R Z1795 u115 115),Z3464,Z616⟩,⟨Z793,Z2045,Z3875,Z793⟩,⟨(R u18 Z1089 18),Z2342,(R Z4012 u121 121),(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),Z2357,Z4024⟩,⟨Z340,(R (R Z1444 u91 91) u124 124),(R (R Z2906 u119 119) u128 128),Z340⟩,⟨Z621,(R u34 Z1813 34),Z3495,Z621⟩,⟨Z804,Z2053,Z3899,Z804⟩⟩,⟨⟨(R u65 Z117 65),Z1191,Z2435,(R Z4060 u93 93)⟩,⟨Z391,Z1540,(R (R Z3094 u59 59) u64 64),Z391⟩,⟨Z695,Z1886,Z3617,Z695⟩,⟨Z820,(R u34 Z2128 34),Z3925,Z820⟩⟩,⟨⟨(R Z191 u66 66),Z1225,(R u98 (R u82 Z2586 82) 98),(R Z4098 u121 121)⟩,⟨Z497,(R (R Z1654 u95 95) u128 128),Z3221,Z497⟩,⟨Z724,(R u98 Z1937 98),Z3756,Z724⟩,⟨(R u82 Z910 82),(R u123 (R u107 Z2210 107) 123),(R Z3955 u115 115),(R u82 Z910 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),(R Z4159 u121 121)⟩,⟨Z588,(R u98 Z1737 98),Z3337,Z588⟩,⟨Z782,(R (R Z2010 u111 111) u119 119),Z3830,Z782⟩,⟨(R u82 Z1011 82),(R u61 Z2284 61),Z3982,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1153 u31 31) u55 55),Z2362,(R Z4037 u91 91)⟩,⟨Z345,(R u61 Z1467 61),(R Z2911 u128 128),Z345⟩,⟨Z646,(R u98 Z1828 98),Z3536,Z646⟩,⟨Z808,Z2057,Z3908,Z808⟩⟩,⟨⟨(R u65 Z129 65),Z1202,Z2472,(R Z4064 u93 93)⟩,⟨Z402,Z1546,(R u63 (R u61 Z3127 61) 63),Z402⟩,⟨Z702,Z1894,Z3632,Z702⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3933,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1231,Z2647,Z4124⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R (R Z3226 u125 125) u128 128),Z512⟩,⟨Z752,(R u98 Z1948 98),Z3762,Z752⟩,⟨Z949,Z2223,(R Z3959 u124 124),Z949⟩⟩,⟨⟨Z310,(R (R Z1366 u31 31) u59 59),Z2782,Z310⟩,⟨Z601,Z1746,Z3395,Z601⟩,⟨Z786,Z2020,Z3858,Z786⟩,⟨Z1053,Z2320,Z3988,Z1053⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1176 u95 95),Z2367,(R Z4051 u93 93)⟩,⟨Z374,Z1502,Z2968,Z374⟩,⟨Z657,(R u98 Z1839 98),Z3575,Z657⟩,⟨Z812,Z2061,Z3914,Z812⟩⟩,⟨⟨Z172,Z1214,(R (R Z2485 u111 111) u128 128),(R Z4076 u121 121)⟩,⟨Z406,(R (R Z1628 u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),Z406⟩,⟨Z714,(R u34 Z1910 34),Z3642,Z714⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z3939,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2700,Z4136⟩,⟨Z539,(R u98 (R u65 Z1692 65) 98),Z3318,Z539⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1979 u47 47) u55 55),Z3774,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z981 18),(R u107 Z2250 107),Z3966,(R u18 Z981 18)⟩⟩,⟨⟨Z328,Z1400,Z2793,Z328⟩,⟨Z613,(R u107 Z1777 107),Z3460,Z613⟩,⟨Z790,Z2040,Z3866,Z790⟩,⟨(R u18 Z1081 18),(R (R Z2326 u111 111) u125 125),Z4000,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1180 u95 95) u119 119),Z2371,(R Z4056 u93 93)⟩,⟨Z385,Z1516,(R (R Z3015 u121 121) u124 124),Z385⟩,⟨Z671,Z1852,Z3602,Z671⟩,⟨Z816,Z2097,Z3919,Z816⟩⟩,⟨⟨Z184,Z1218,(R u34 (R u18 Z2551 18) 34),Z4086⟩,⟨(R u65 Z437 65),Z1643,Z3177,(R u65 Z437 65)⟩,⟨Z720,(R u34 Z1918 34),Z3680,Z720⟩,⟨(R u82 Z901 82),(R u98 Z2163 98),Z3946,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R (R Z2747 u119 119) u125 125),(R Z4147 u121 121)⟩,⟨(R u107 Z547 107),(R u98 Z1730 98),Z3327,(R u107 Z547 107)⟩,⟨Z778,Z1988,Z3823,Z778⟩,⟨(R u82 Z1000 82),(R u107 Z2258 107),Z3974,(R u82 Z1000 82)⟩⟩,⟨⟨Z333,Z1413,(R (R Z2880 u55 55) u64 64),Z333⟩,⟨Z617,Z1799,Z3465,Z617⟩,⟨Z794,Z2046,Z3881,Z794⟩,⟨(R u18 Z1094 18),Z2344,Z4016,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),Z2358,(R Z4031 u121 121)⟩,⟨Z341,(R u61 Z1454 61),(R (R Z2907 u119 119) u128 128),Z341⟩,⟨Z622,(R u34 Z1814 34),Z3496,Z622⟩,⟨Z805,Z2054,(R Z3902 u93 93),Z805⟩⟩,⟨⟨(R u65 Z125 65),Z1192,(R (R Z2458 u47 47) u64 64),(R Z4061 u93 93)⟩,⟨Z395,Z1541,(R (R Z3096 u59 59) u64 64),Z395⟩,⟨Z698,Z1887,Z3618,Z698⟩,⟨Z821,(R u34 Z2132 34),Z3927,Z821⟩⟩,⟨⟨(R u1 Z205 1),Z1227,(R u98 (R u82 Z2587 82) 98),Z4102⟩,⟨Z498,(R (R Z1655 u95 95) u128 128),Z3223,Z498⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1942 98),Z3758,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u123 (R u107 Z2212 107) 123),Z3956,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z300,Z1337,Z2753,(R Z4162 u121 121)⟩,⟨Z590,(R u98 Z1739 98),Z3339,Z590⟩,⟨Z783,Z2011,Z3831,Z783⟩,⟨(R u82 Z1012 82),(R u61 Z2296 61),(R Z3984 u91 91),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1154 u31 31) u55 55),Z2363,(R (R Z4047 u91 91) u121 121)⟩,⟨Z346,(R Z1468 u31 31),(R u61 Z2917 61),Z346⟩,⟨Z648,(R u98 Z1836 98),Z3540,Z648⟩,⟨Z809,Z2058,Z3909,Z809⟩⟩,⟨⟨(R u65 Z130 65),Z1210,Z2476,Z4066⟩,⟨Z403,(R Z1547 u93 93),(R u63 (R u61 Z3128 61) 63),Z403⟩,⟨Z703,Z1898,Z3635,Z703⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3936,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1234,Z2652,(R Z4130 u121 121)⟩,⟨Z518,(R u34 (R u1 Z1666 1) 34),(R (R Z3227 u125 125) u128 128),Z518⟩,⟨(R Z771 u95 95),(R u98 Z1949 98),Z3763,(R Z771 u95 95)⟩,⟨(R (R Z967 u91 91) u115 115),Z2235,Z3960,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨Z315,Z1394,Z2783,Z315⟩,⟨Z607,Z1752,Z3399,Z607⟩,⟨Z787,Z2021,Z3860,Z787⟩,⟨Z1065,(R (R Z2323 u111 111) u125 125),Z3992,Z1065⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1177 u95 95) u119 119),Z2368,(R Z4052 u93 93)⟩,⟨Z377,Z1503,Z3010,Z377⟩,⟨Z659,(R u98 Z1840 98),Z3578,Z659⟩,⟨Z813,Z2062,(R Z3915 u121 121),Z813⟩⟩,⟨⟨Z173,Z1215,(R (R Z2486 u111 111) u128 128),(R Z4077 u124 124)⟩,⟨(R u1 Z411 1),(R (R Z1629 u31 31) u64 64),(R u63 (R u61 Z3139 61) 63),(R u1 Z411 1)⟩,⟨Z716,(R u34 Z1912 34),Z3661,Z716⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2158 98),Z3940,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),(R u61 Z2708 61),(R Z4138 u121 121)⟩,⟨(R u107 Z542 107),(R u98 (R u65 Z1694 65) 98),Z3319,(R u107 Z542 107)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1982 u47 47) u55 55),Z3784,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z997 82),(R u107 Z2253 107),Z3968,(R u82 Z997 82)⟩⟩,⟨⟨Z330,Z1401,Z2794,Z330⟩,⟨Z614,(R u107 Z1781 107),Z3462,Z614⟩,⟨Z791,Z2042,Z3868,Z791⟩,⟨(R u18 Z1082 18),(R (R Z2328 u111 111) u125 125),Z4008,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1181 u95 95) u119 119),Z2374,(R Z4057 u93 93)⟩,⟨Z386,Z1525,Z3086,Z386⟩,⟨Z679,Z1856,Z3613,Z679⟩,⟨Z817,(R u107 Z2103 107),Z3921,Z817⟩⟩,⟨⟨Z185,Z1222,(R u34 (R u18 Z2560 18) 34),Z4090⟩,⟨(R u65 Z443 65),Z1644,(R u61 Z3183 61),(R u65 Z443 65)⟩,⟨Z721,(R u34 Z1922 34),Z3684,Z721⟩,⟨(R u82 Z903 82),Z2166,Z3948,(R u82 Z903 82)⟩⟩,⟨⟨Z275,(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),(R Z4148 u121 121)⟩,⟨(R u107 Z551 107),(R u98 Z1732 98),Z3328,(R u107 Z551 107)⟩,⟨Z779,(R (R Z2005 u111 111) u119 119),Z3826,Z779⟩,⟨(R u82 Z1007 82),Z2262,Z3977,(R u82 Z1007 82)⟩⟩,⟨⟨Z334,Z1432,(R (R Z2881 u55 55) u64 64),Z334⟩,⟨Z618,(R u34 Z1800 34),Z3467,Z618⟩,⟨Z795,Z2047,Z3895,Z795⟩,⟨(R u82 Z1103 82),Z2345,(R Z4018 u93 93),(R u82 Z1103 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
