import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2480456 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 101717107957927) (lf 1892455) (lf 14362632278)) (node (lf 417811) (lf 127007486189767) (lf 1666395090623021106) (lf 14362894422)) (node (lf 53330676293657) (lf 123709085556881) (lf 3359007) (lf 16913416306)) (node (lf 8633913990596238000266) (lf 123709622509769) (lf 126453501706256) (lf 8633913990596238000266))) (node (node (lf 9597689991) (lf 136901614297269) (lf 136905372803273) (lf 119858445107246)) (node (lf 17044108140563) (lf 14564270279) (lf 9298276040563618513076) (lf 128656685744206)) (node (lf 417827) (lf 133605092925651) (lf 3244349) (lf 417827)) (node (lf 96218677297294) (lf 9150593986187708924056) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 900812294115631238) (lf 9150418326558640242840) (lf 139104396091565) (lf 128655075131446)) (node (lf 84628054252200188107210772) (lf 8634058123378647646346) (lf 2072819) (lf 15369715802)) (node (lf 1368103) (lf 14564368595) (lf 3375457) (lf 1368103)) (node (lf 132504104607917) (lf 139103322218709) (lf 15436316774) (lf 132504104607917))) (node (node (lf 783705509597364358) (lf 1663171) (lf 1974385) (lf 131953878499386)) (node (lf 10738704532) (lf 114363102445710) (lf 3162371) (lf 16108003440)) (node (lf 11879653543) (lf 119311441748119) (lf 3219847) (lf 11879653543)) (node (lf 133602945179827) (lf 123709823844560) (lf 14630469662) (lf 133602945179827)))) (node (node (node (lf 1597575) (lf 101167352135846) (lf 127558852821190) (lf 1876131)) (node (lf 14161207443) (lf 127008023109831) (lf 16309313715) (lf 1876163)) (node (lf 123705863938201) (lf 132505178546321) (lf 3522847) (lf 123705863938201)) (node (lf 15906250925) (lf 119311441666201) (lf 10470227992) (lf 15906250925))) (node (node (lf 10134610055) (lf 101717107875993) (lf 9150666052578913616040) (lf 128654538260526)) (node (lf 47832447049751) (lf 14027399305) (lf 1693419988130267224) (lf 16913121358)) (node (lf 1859747) (lf 133604958691475) (lf 3506497) (lf 1859747)) (node (lf 62125695688721) (lf 14698569931) (lf 16912678936) (lf 62125695688721))) (node (node (lf 13624500363) (lf 12550815914) (lf 9298226494919463764140) (lf 16912924726)) (node (lf 119307817394327) (lf 15906480331) (lf 1990891) (lf 133055537627226)) (node (lf 96218610196615) (lf 14832836821) (lf 3539297) (lf 96218610196615)) (node (lf 132503030800529) (lf 139103322218653) (lf 16644276344) (lf 132503030800529))) (node (node (lf 97317584773263) (lf 1646787) (lf 132507057856721) (lf 13087801408)) (node (lf 14765236372) (lf 53331750412305) (lf 3227907) (lf 2064613)) (node (lf 15637815465) (lf 972895731106496662) (lf 10470162448) (lf 15637815465)) (node (lf 8929043885775664726162) (lf 1859683) (lf 15704342558) (lf 8929043885775664726162)))) (node (node (node (lf 1335443) (lf 100617260679318) (lf 127008761233574) (lf 16241680498)) (node (lf 99516339626131) (lf 8486466157489772093634) (lf 66528306159701) (lf 16241942642)) (node (lf 106113677861009) (lf 8855378520966094717072) (lf 3211559) (lf 106113677861009)) (node (lf 97318524510375) (lf 136903762026649) (lf 102264782405656) (lf 97318524510375))) (node (node (lf 13355901063) (lf 136902151184565) (lf 15772442795) (lf 105565330604086)) (node (lf 118207768879239) (lf 1663051) (lf 136905641238745) (lf 126458199326806)) (node (lf 1482915) (lf 133605361344659) (lf 3293509) (lf 1482915)) (node (lf 132503030849709) (lf 123709890978005) (lf 12483526714) (lf 132503030849709))) (node (node (lf 25840603766799) (lf 106115288670369) (lf 925775) (lf 113262180548666)) (node (lf 6789122479188201341064) (lf 1062970472298815690) (lf 1925307) (lf 126458870415456)) (node (lf 100617059360903) (lf 14832803989) (lf 3506547) (lf 100617059360903)) (node (lf 8855301943827497287824) (lf 1843297) (lf 11677319198) (lf 8855301943827497287824))) (node (node (lf 792721505079378056) (lf 1745097) (lf 132506990739664) (lf 123158187999296)) (node (lf 18144022437905) (lf 114912858316945) (lf 3449251) (lf 136354877866086)) (node (lf 102816082665643) (lf 1777753) (lf 100065222246416) (lf 102816082665643)) (node (lf 16443154611) (lf 8929260084949279064226) (lf 2064414) (lf 16443154611)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 132506789404873) (lf 102266258800686)) (node (lf 117110136348821) (lf 5436416071) (lf 139104933028053) (lf 119860592590926)) (node (lf 864779649611399312) (lf 1728595) (lf 3408183) (lf 864779649611399312)) (node (lf 792729753094504590) (lf 136903761928345) (lf 117657945423896) (lf 792729753094504590))) (node (node (lf 92919001391241) (lf 136902151184537) (lf 139104396091627) (lf 119858981978166)) (node (lf 819738705199775878) (lf 129207314800843) (lf 136905574121688) (lf 136353804124246)) (node (lf 1482925) (lf 8929206034056095482002) (lf 3490135) (lf 1482925)) (node (lf 106114751783057) (lf 139103053766869) (lf 14362574934) (lf 106114751783057))) (node (node (lf 113809185431687) (lf 106115221553312) (lf 876591) (lf 12483076154)) (node (lf 7969822190145161576584) (lf 113813078204559) (lf 16980549853) (lf 136354475212896)) (node (lf 6715398561535624495238) (lf 1540279456911474758) (lf 3449251) (lf 6715398561535624495238)) (node (lf 63225610002451) (lf 1585320401323032608) (lf 548894) (lf 63225610002451))) (node (node (lf 7674638256168252850312) (lf 1876181) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 53328528793617) (lf 132506252353743) (lf 3178773) (lf 136355146301546)) (node (lf 129205167055019) (lf 66526963769369) (lf 113259361976336) (lf 129205167055019)) (node (lf 1396146674501828646) (lf 1876195) (lf 12483584058) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 128108608643271) (lf 14630469667)) (node (lf 679955) (lf 113812943986823) (lf 16443662515) (lf 14630469699)) (node (lf 53330676293649) (lf 132505178579089) (lf 3408159) (lf 16913465464)) (node (lf 8633913991695749628042) (lf 136904298930391) (lf 128652524994576) (lf 8633913991695749628042))) (node (node (lf 10134560903) (lf 106115288719529) (lf 136905372803241) (lf 123156980039726)) (node (lf 30238650343447) (lf 15638012103) (lf 9150688575524852891828) (lf 131955220676686)) (node (lf 1368227) (lf 118211795902611) (lf 3350935) (lf 1368227)) (node (lf 1450033) (lf 1558296054712647754) (lf 131951596797976) (lf 1450033))) (node (node (lf 900812294652502150) (lf 9150449853405299277976) (lf 132507057627309) (lf 131953610063926)) (node (lf 84628054252200188107210760) (lf 6241787981) (lf 2072811) (lf 126458467762266)) (node (lf 30239724199943) (lf 14832804051) (lf 3440993) (lf 30239724199943)) (node (lf 132503030833297) (lf 123709890928797) (lf 15704752234) (lf 132503030833297))) (node (node (lf 927820697673220230) (lf 1728707) (lf 7584161873) (lf 133053390143546)) (node (lf 120957017759892) (lf 113813011087502) (lf 3187075) (lf 16643981413)) (node (lf 12416524455) (lf 119311441649815) (lf 3416479) (lf 12416524455)) (node (lf 102816619585683) (lf 123709823844512) (lf 15033171998) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 101167352135830) (lf 127558852821158) (lf 15436374118)) (node (lf 14161436819) (lf 118211393151111) (lf 133605898215603) (lf 15436636262)) (node (lf 106113677893777) (lf 132506252353681) (lf 3178789) (lf 106113677893777)) (node (lf 129754184655018) (lf 136903762043033) (lf 10200793112) (lf 129754184655018))) (node (node (lf 11208351879) (lf 136901614297257) (lf 15906726115) (lf 131953073193006)) (node (lf 100615582834835) (lf 15638143177) (lf 1693419988130267192) (lf 119861129461846)) (node (lf 19596607522) (lf 133605361377491) (lf 3522881) (lf 19596607522)) (node (lf 62126769446929) (lf 120960977617098) (lf 1277982) (lf 62126769446929))) (node (node (lf 111062084075659) (lf 2588730) (lf 9298240007367613317292) (lf 105565599039546)) (node (lf 101715094446217) (lf 14832771277) (lf 1990875) (lf 136354072559706)) (node (lf 127005338443943) (lf 16443449557) (lf 3211625) (lf 127005338443943)) (node (lf 132504104607889) (lf 139103053717661) (lf 2064540) (lf 132504104607889))) (node (node (lf 114909770817679) (lf 1679555) (lf 132507057856689) (lf 113262583201856)) (node (lf 120957017759892) (lf 62128917192721) (lf 3252619) (lf 128658296356966)) (node (lf 12416524425) (lf 118761685926038) (lf 9663922192) (lf 12416524425)) (node (lf 8929061900174174208146) (lf 63229100089443) (lf 16107044894) (lf 8929061900174174208146)))) (node (node (node (lf 1597587) (lf 1515577) (lf 1908841) (lf 16644333688)) (node (lf 99516339658901) (lf 7896134315035445444742) (lf 139104933028083) (lf 16644595832)) (node (lf 123705863905425) (lf 8855446076609906966672) (lf 3309863) (lf 123705863905425)) (node (lf 97318524510351) (lf 136904298930377) (lf 105563317338136) (lf 97318524510351))) (node (node (lf 13356032135) (lf 136901614280857) (lf 129207851638955) (lf 13087719478)) (node (lf 118209782161559) (lf 120410416455883) (lf 136905641238713) (lf 128657222615126)) (node (lf 1417385) (lf 8043744303020015894674) (lf 3342661) (lf 1417385)) (node (lf 106114751783081) (lf 123709890977997) (lf 12886179904) (lf 106114751783081))) (node (node (lf 9961593105863934074886) (lf 12953518256) (lf 925743) (lf 117660227125306)) (node (lf 7969714099905612644488) (lf 1695823) (lf 1794235) (lf 128657893703776)) (node (lf 127005875364007) (lf 16443416725) (lf 3252619) (lf 127005875364007)) (node (lf 8855301943827363070096) (lf 53332555800657) (lf 12214255646) (lf 8855301943827363070096))) (node (node (lf 936836693155233928) (lf 1876169) (lf 132506990739632) (lf 15369502784)) (node (lf 35736342749209) (lf 123709085573321) (lf 3514795) (lf 16913317990)) (node (lf 96218878664843) (lf 66526963769431) (lf 102264245534736) (lf 96218878664843)) (node (lf 12416622741) (lf 8929278099347788546210) (lf 11678277678) (lf 12416622741)))) (node (node (node (lf 2617368583) (lf 66524816023577) (lf 132506789404841) (lf 105564793733166)) (node (lf 954862087250813074) (lf 7047094345) (lf 139104933028021) (lf 123159127523406)) (node (lf 1008894837687255184) (lf 63227757764691) (lf 3424567) (lf 1008894837687255184)) (node (lf 96768768688294) (lf 9150593986187843240136) (lf 119856968712216) (lf 96768768688294))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 132507057873101) (lf 123157516910646)) (node (lf 963853893275631750) (lf 120410416439435) (lf 136905574121656) (lf 16913186902)) (node (lf 1876141) (lf 6241820755) (lf 3539287) (lf 1876141)) (node (lf 132504104607919) (lf 121510733455517) (lf 14631010394) (lf 132504104607919))) (node (node (lf 113811198713999) (lf 106115221553312) (lf 843855) (lf 15369453626)) (node (lf 7969822190145161560200) (lf 114363102478534) (lf 16980484317) (lf 16913268832)) (node (lf 8486285992611741450374) (lf 1540279456911474710) (lf 3506553) (lf 8486285992611741450374)) (node (lf 11289920815357025861650) (lf 1585320401054597152) (lf 1597470) (lf 11289920815357025861650))) (node (node (lf 936845490254913672) (lf 1026937276964864194) (lf 1990771) (lf 136352327729216)) (node (lf 53330676293663) (lf 123709085573265) (lf 3375385) (lf 16913350762)) (node (lf 129204361715851) (lf 123709622509781) (lf 119856431841296) (lf 129204361715851)) (node (lf 1396146674501828630) (lf 1908965) (lf 12886237248) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 101717107859607) (lf 128108608643239) (lf 14631067738)) (node (lf 10134659219) (lf 127008023060679) (lf 134706483716307) (lf 14631329882)) (node (lf 88521223381137) (lf 132506252353737) (lf 3440927) (lf 88521223381137)) (node (lf 11879686315) (lf 123709622509721) (lf 131951059927056) (lf 11879686315))) (node (node (lf 11208302727) (lf 106115288719513) (lf 8855486620552901755048) (lf 15369355310)) (node (lf 47830836387863) (lf 14564335817) (lf 9298262528114529304756) (lf 133054732320846)) (node (lf 1400995) (lf 133605361361107) (lf 3375425) (lf 1400995)) (node (lf 35737416622097) (lf 121510733439179) (lf 133051108442136) (lf 35737416622097))) (node (node (lf 11476787339) (lf 1531963) (lf 9298240007368016167116) (lf 133053121708086)) (node (lf 101715094462613) (lf 14027432139) (lf 2072795) (lf 128657491050586)) (node (lf 10847144907794593103878) (lf 16443416787) (lf 3490145) (lf 10847144907794593103878)) (node (lf 106114751733905) (lf 139103322218701) (lf 16107405424) (lf 106114751733905))) (node (node (lf 927837190347636870) (lf 1859779) (lf 7584161841) (lf 136351925076026)) (node (lf 120957017759892) (lf 1712209) (lf 3195139) (lf 16644874360)) (node (lf 15637749927) (lf 118211661586583) (lf 3383707) (lf 15637749927)) (node (lf 133603213631667) (lf 123709823778976) (lf 1875998) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 828762948696850582) (lf 1044962122311188646) (lf 15704809578)) (node (lf 151738241949714) (lf 127007486173319) (lf 1099011914909499570) (lf 15705071722)) (node (lf 123705863938193) (lf 8855446076609906966728) (lf 3195173) (lf 123705863938193)) (node (lf 1433647) (lf 136904298930389) (lf 10939990040) (lf 1433647))) (node (node (lf 13355835527) (lf 136901614297241) (lf 15906726059) (lf 16912859182)) (node (lf 118207768879251) (lf 15638012041) (lf 1693419988130136120) (lf 123159664394326)) (node (lf 1384611) (lf 120410953375891) (lf 3547567) (lf 1384611)) (node (lf 106114751783085) (lf 1810525) (lf 1335452) (lf 106114751783085))) (node (node (lf 1171471) (lf 1581121) (lf 925803) (lf 12482797626)) (node (lf 101715631349897) (lf 15906513101) (lf 1990843) (lf 16913219674)) (node (lf 100616656707719) (lf 14564368533) (lf 3359091) (lf 100616656707719)) (node (lf 8855234388183685070992) (lf 139103053652125) (lf 286750) (lf 8855234388183685070992))) (node (node (lf 114910844559497) (lf 1745091) (lf 132507057660081) (lf 117660629778496)) (node (lf 1288047087694561294) (lf 123709085573325) (lf 3293443) (lf 131956831289446)) (node (lf 15637881001) (lf 118761685827734) (lf 10939924496) (lf 15637881001)) (node (lf 12416622771) (lf 133606435250403) (lf 16241279006) (lf 12416622771)))) (node (node (node (lf 873787397950750854) (lf 35737953558553) (lf 13282160193960349040712) (lf 2064419)) (node (lf 117108525703317) (lf 8486430125394151096454) (lf 136905641320661) (lf 2064451)) (node (lf 123708011454617) (lf 8855446076609906933904) (lf 3309875) (lf 123708011454617)) (node (lf 97318524477583) (lf 123709622395033) (lf 13087473688) (lf 97318524477583))) (node (node (lf 7305658333200028598407) (lf 106115288604825) (lf 15772246187) (lf 113261912113206)) (node (lf 118209782145171) (lf 129206509478091) (lf 136905641107641) (lf 131955757547606)) (node (lf 1482921) (lf 8929188018558074372242) (lf 3359063) (lf 1482921)) (node (lf 97318524493969) (lf 139103322218715) (lf 1597596) (lf 97318524493969))) (node (node (lf 96216999387275) (lf 12953518240) (lf 876647) (lf 119859250413626)) (node (lf 7969822190145161576596) (lf 114912858300559) (lf 1135040162709586106) (lf 131956428636256)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 3375481) (lf 127005338427527)) (node (lf 1466419) (lf 12986944727638820388896) (lf 12482723870) (lf 1466419))) (node (node (lf 936845489248256136) (lf 1745101) (lf 132506990543024) (lf 126456722931776)) (node (lf 53328528793625) (lf 132505178595529) (lf 3547567) (lf 131957099724906)) (node (lf 129204361732267) (lf 53332287348761) (lf 105562780467216) (lf 129204361732267)) (node (lf 16443187381) (lf 860261) (lf 12215148598) (lf 16443187381)))) (node (node (node (lf 4764852231) (lf 106115288719541) (lf 136904835915977) (lf 13087653934)) (node (lf 954862087519248530) (lf 5436416009) (lf 136905641074869) (lf 15369617486)) (node (lf 1008911880453030032) (lf 63228026216531) (lf 3506487) (lf 1008911880453030032)) (node (lf 96768768688270) (lf 8265118743802991411352) (lf 123155503644696) (lf 96768768688270))) (node (node (lf 110512261243017) (lf 7084382990303170461848) (lf 132507057873069) (lf 15369420854)) (node (lf 963870385950048390) (lf 129206509461643) (lf 136905573990584) (lf 123159932829786)) (node (lf 1876149) (lf 6241820693) (lf 3391835) (lf 1876149)) (node (lf 132503030849681) (lf 121510733389981) (lf 15033663584) (lf 132503030849681))) (node (node (lf 113811198697611) (lf 680003) (lf 843823) (lf 126456320278586)) (node (lf 3959676947) (lf 936862535504150670) (lf 139104664527069) (lf 15436914790)) (node (lf 8486322021408760414342) (lf 1540279456911376406) (lf 3539321) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 123709890961617) (lf 13825064990) (lf 102816619602099))) (node (node (lf 172051) (lf 1630279) (lf 64329148424243) (lf 16913006656)) (node (lf 35736342700049) (lf 132505178595473) (lf 3490073) (lf 136355548954736)) (node (lf 129205167022219) (lf 136903762043093) (lf 123154966773776) (lf 129205167022219)) (node (lf 1396146674501730326) (lf 1941733) (lf 1597603) (lf 1396146674501730326))))) (node (node (node (node (lf 1335431) (lf 100617327796375) (lf 128108608413863) (lf 15033720928)) (node (lf 12013723795) (lf 118210990497927) (lf 16309313747) (lf 15033983072)) (node (lf 106113677893785) (lf 123709085524113) (lf 3490079) (lf 106113677893785)) (node (lf 15906218155) (lf 136903762043081) (lf 16912613392) (lf 15906218155))) (node (node (lf 13355786375) (lf 136902151184567) (lf 9150634525732254580904) (lf 126455514972206)) (node (lf 47832447000599) (lf 15638077641) (lf 2039929) (lf 136353267253326)) (node (lf 1466531) (lf 120410819158163) (lf 3440961) (lf 1466531)) (node (lf 62126769446959) (lf 14832853195) (lf 136349643374616) (lf 62126769446959))) (node (node (lf 13624270987) (lf 12550824107) (lf 8855504637150434525356) (lf 136351656640566)) (node (lf 101715631349911) (lf 14832738507) (lf 2072763) (lf 131956025983066)) (node (lf 100617059377319) (lf 14295916693) (lf 3514795) (lf 100617059377319)) (node (lf 132504104607913) (lf 123709890863261) (lf 16241623154) (lf 132504104607913))) (node (node (lf 88520417992841) (lf 11953940565911115726914) (lf 7583965233) (lf 16912957498)) (node (lf 14765260957) (lf 62128917192783) (lf 3219847) (lf 2064485)) (node (lf 12416589993) (lf 118761685926086) (lf 83572547584016) (lf 12416589993)) (node (lf 133602945163411) (lf 123709555343520) (lf 15435874334) (lf 133602945163411)))) (node (node (node (lf 1597579) (lf 101167352037526) (lf 127558852591782) (lf 16107462768)) (node (lf 86321931657363) (lf 127008023044231) (lf 2007157) (lf 16107724912)) (node (lf 123708011454621) (lf 8265082710607389065360) (lf 3227941) (lf 123708011454621)) (node (lf 3154436111) (lf 123709622493337) (lf 100065759117336) (lf 3154436111))) (node (node (lf 11208417415) (lf 106115288703129) (lf 15772442827) (lf 102266795671606)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 1693419987324829752) (lf 15369683030)) (node (lf 1417379) (lf 133605092909203) (lf 3178821) (lf 1417379)) (node (lf 97318524526737) (lf 53332555817037) (lf 12215091254) (lf 97318524526737))) (node (node (lf 17043571204103) (lf 1441187618644951072) (lf 925799) (lf 13087752250)) (node (lf 119309428072601) (lf 15906611405) (lf 1925339) (lf 15369764960)) (node (lf 127005875314855) (lf 16443482325) (lf 3391859) (lf 127005875314855)) (node (lf 8855301943827497320592) (lf 8265136760400524181660) (lf 1335326) (lf 8855301943827497320592))) (node (node (lf 114910844690577) (lf 1679561) (lf 132506789224625) (lf 119859653066816)) (node (lf 1318945) (lf 132505178595533) (lf 3326211) (lf 133056342933606)) (node (lf 15637749897) (lf 118211594469526) (lf 95667175669776) (lf 15637749897)) (node (lf 12148170901) (lf 8634112179769926238370) (lf 16643981342) (lf 12148170901)))) (node (node (node (lf 1006706695) (lf 66524816023607) (lf 136905372803303) (lf 2064547)) (node (lf 117110136316053) (lf 8486466154191170060422) (lf 136905641320629) (lf 2064579)) (node (lf 123708011454609) (lf 8855446076609772716176) (lf 3359031) (lf 123708011454609)) (node (lf 96218744414351) (lf 136904298930329) (lf 113259898847256) (lf 96218744414351))) (node (node (lf 84122371432583) (lf 136902151184553) (lf 1062978719843958954) (lf 117659958689846)) (node (lf 118209782145159) (lf 113813212455051) (lf 136904835801273) (lf 133055269191766)) (node (lf 1876137) (lf 8929206032956583854226) (lf 3424599) (lf 1876137)) (node (lf 132503030849705) (lf 123709890977949) (lf 13825704014) (lf 132503030849705))) (node (node (lf 113809185431691) (lf 12953452704) (lf 876623) (lf 123157785346106)) (node (lf 7969822186296669536392) (lf 114912858267791) (lf 16980549869) (lf 133055940280416)) (node (lf 127005875298439) (lf 1761367) (lf 3424633) (lf 127005875298439)) (node (lf 63225878470707) (lf 1585320401323098144) (lf 12885426206) (lf 63225878470707))) (node (node (lf 936845490254913678) (lf 1876173) (lf 132506722107568) (lf 128655746220096)) (node (lf 35736342749201) (lf 114912858284177) (lf 3244303) (lf 133056611369066)) (node (lf 102816082649227) (lf 66526426882073) (lf 13087408144) (lf 102816082649227)) (node (lf 1499191) (lf 958565) (lf 12482723875) (lf 1499191)))) (node (node (node (lf 4765048839) (lf 101717107974297) (lf 136904835915945) (lf 113261375242286)) (node (lf 1237015) (lf 14027399367) (lf 139104664330421) (lf 126457662455886)) (node (lf 319523) (lf 120410953392339) (lf 3522871) (lf 319523)) (node (lf 96768768655502) (lf 9150562459341049888920) (lf 126454038577176) (lf 96768768655502))) (node (node (lf 756688309946753158) (lf 9150449853405433594024) (lf 139104396091597) (lf 126456051843126)) (node (lf 1253401) (lf 8634058124478226456770) (lf 136904768684216) (lf 14630559834)) (node (lf 1026919682631073954) (lf 7852433429) (lf 3318163) (lf 1026919682631073954)) (node (lf 106114751766673) (lf 139103053766813) (lf 1876124) (lf 106114751766673))) (node (node (lf 113811198697607) (lf 1630403) (lf 647215) (lf 128655343566906)) (node (lf 6107389983) (lf 114363102478478) (lf 139104597410012) (lf 15705350250)) (node (lf 8486322024707295297670) (lf 1540278906820018198) (lf 3187075) (lf 8486322024707295297670)) (node (lf 100617462112403) (lf 123709622460577) (lf 14362001438) (lf 100617462112403))) (node (node (lf 3422724115) (lf 118211393167559) (lf 1666395641519685682) (lf 13826023502)) (node (lf 53328528744465) (lf 132506252353741) (lf 3522841) (lf 16913399920)) (node (lf 6862972516324592599178) (lf 119311441764505) (lf 15369109520) (lf 6862972516324592599178)) (node (lf 1396146124410372118) (lf 2007269) (lf 13825761358) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186a382c32b06cd 0x15d20d4c1a90356 0x6a60d4856f034e 0x15be22784510d3d) (w 0xb7a383c2a504f5 0x189a384c2e3053e 0x18aa313c6ed08a6 0x189e313844f08ba)) (q (w 0x1972280c5650a01 0xde42cf470b81be 0x17bc06f86648e1b 0x13d4295470f8d96) (w 0x1b42388c24f0a57 0x14a2378c6f10e1a 0x1c36283824f09e6 0x149c389c5590aad))) (q (q (w 0x12ae12784ab0e2b 0x150a38bc38904f5 0x12b41ed85570ab2 0x1c6607d83da8aaf) (w 0x1502385c70b0d85 0x15942aa471b8a02 0x1c7e06f85ea8e3b 0x145a390c6c70cc2)) (q (w 0x594214471d8e3a 0x1c9601482e08e47 0x1c9e17082c50e0d 0x1ca617882f704f5) (w 0x142215bc2b704f5 0x148412544f589ea 0x92e095850f09d6 0x178a0bcc1790341)))) (q (q (q (w 0x37c2f344eb81be 0x1c7c36345098d86 0x1486058836c8a1f 0x1c7e22684550dd9) (w 0x15f2393c72705c5 0x109a395c0fb01ee 0xdb2396c2a3080e 0x3b2397c29f054a)) (q (w 0x11c2398c0f50146 0x54c20547338872 0x18c433a84170e6b 0x1cde33d86790c36) (w 0x5239cc2f907cd 0x151239dc6810c02 0x1cf629485458a8e 0xf9a39fc1c704b1))) (q (q (w 0x13c428d4741860a 0x1a14302801489e3 0x185c34b80148a37 0x19a42fd80148c0b) (w 0x181c34380148bf7 0x193c2fc80148c0f 0x1d0e179827a8bf3 0xf8c1f383c50782)) (q (w 0x1d1e14482da8e8b 0xf923a1c3b30e85 0xe3c13d83c505da 0x9ea3a4c745072a) (w 0x1c5a3a5c3c50782 0xbb413d471786fe 0x9ec30480148e9b 0x145e2b285168c13))))) (q (q (q (q (w 0x14da3a7c4f30a39 0x156628285378ab2 0x159429a475186ba 0x14123a9c5550a6b) (w 0x17d400a475589e2 0x5cc0ce45f58c66 0x1d5e0d682568c67 0x15023acc1530421)) (q (w 0x13cc283475b8a6a 0x141e1c584bc89e7 0x18ec33882170db1 0x1d7e0d9862c8ebb) (w 0x18063578601027d 0x4fa357c52f04cd 0x131c30bc6e90c2e 0x1bfa374c22f046a))) (q (q (w 0x11442ee476188a6 0x124c25e47638bd6 0x48c09382108ecb 0x97c131836e8ecf) (w 0x1dae0dd82528ed3 0x12e229ec5630a79 0x70412b476d8926 0xb6c02380608edf)) (q (w 0x97c14b477185c2 0x984163827a8ee7 0x3b23bac3e505b6 0xbb43ba47518ea2) (w 0x17ac22685e88eeb 0x1de60a9840e8eef 0x1243bdc1530341 0x17417082df052e)))) (q (q (q (w 0x177422b85e88efb 0x97c13284108eff 0x1c3638680ec8f03 0x17ce2f9861d0029) (w 0x18763b487670029 0x17fe33f85ff0029 0xdfc3b3c32306d5 0x56e091815a86ff)) (q (w 0x11d423982a7084d 0x115422786f48f07 0x7c424181ea8f0b 0xfec1ff84ba8907) (w 0xa9415584768f0f 0xa9416283168f13 0x18aa3c5c2e105c6 0x18a23c6c6f508b2))) (q (q (w 0x18a63c68453089a 0x188e31184590da5 0x1e361388275062d 0x9023c7c28d05c1) (w 0x93a3c8c1330272 0x15942a64793834a 0x153c2b185188a9b 0x1e561fe84488acb)) (q (w 0x142c2afc55f09c1 0x12b2285c12b0002 0x139400044918922 0xde425644e589ce) (w 0x153e2b1854e89cf 0x138627184e10001 0xb82271c29f0ee5 0x1c7425745638062)))))) (q (q (q (q (q (w 0x138c16f479783fa 0x6140c044e385c6 0x85410b85a68f33 0x1e760e382528f37) (w 0x139a3cfc2f504f5 0xfe41f844e78432 0xae417143f18252 0x1e8e10b824e8f43)) (q (w 0x1a4a3d2c2170bad 0x128a3d3c669042e 0x5840ce47a98696 0x1eb61a283348f57) (w 0x111a3d7c22304a5 0x68c23b444788da 0x1d0e1d8874288db 0x16123d8c2f907c1))) (q (q (w 0x6340d3862b034a 0x18ae10c867a834f 0xb8a3d9c1f509bd 0xecc13d47b58512) (w 0x1ede1a4827a8767 0x109a3dcc27f05b5 0x1eee238847502d2 0x1ef61bd838104f5)) (q (w 0x9ea3dfc28b06dd 0x131c33e47c18726 0x1f1609982428f87 0x12923e3c34304f5) (w 0x1f2625c84bf03ea 0x12b21d9c3b10765 0x4cc0e747cb86ee 0x5b421241cf83a2)))) (q (q (q (w 0x6820e8c4b9097a 0xbcc3a647cd82f6 0x1f3e17c82da8e9b 0x16362ca858d0029) (w 0x99c000855f0a5d 0x4b609680148a5f 0x1f222afc30504f5 0xf8a3e8c4b907fe)) (q (w 0x9d41cf83e70596 0x89c12a47d384de 0xfbe1fc83ee8fab 0xf6a3ebc2a10525) (w 0x1c5c29047d985d6 0x1f6e15c82da8a43 0x1f7625c816d0979 0xf923efc1df0415))) (q (q (w 0x103a3f0c1170602 0x3b23f1c2a7053e 0xc423aac1fb0eaa 0x9c41f083e3021a) (w 0xb3c224431184ea 0x1f960e384728893 0xf6a3f3c41708ed 0x9523f4c35d0eb6)) (q (w 0xe3c13d47eb820e 0x104c23b47ed872a 0x86c12784af0346 0x1f061c687c08fdf) (w 0x11222afc2ff0abd 0x112623b84710312 0x52c00a8173027d 0x110c13d47f182aa))))) (q (q (q (q (w 0xcda3f9c78908e6 0x10a3fac4cf0992 0x1fde03d80770042 0x6823fcc28906dd) (w 0x1d3c29c47ab8f56 0x3b23fdc1fb0e9f 0x102a3fec35b0ab2 0x17423ffc14f0836)) (q (w 0x14cc133480181be 0x200e08a87488a67 0x14e2402c4690971 0x14b428f45398a8e) (w 0xd9c018836a8a3f 0xb7c01682da900f 0x202e01482e29013 0x2022406c03105c5))) (q (q (w 0xa541b3480f85f2 0x202414b4811900e 0xbc0ad429785b6 0xf82409c2090416) (w 0x59c1074815900a 0x102c0b184be902f 0x53c2054819883e 0xa4a40ec41f1037)) (q (w 0x207e204840b0066 0x1042410c28d0821 0x12e2391c4090e46 0xac1704823882e) (w 0x209e15a8296904b 0x1092414c27b0e9a 0x14c4133482b82ca 0x14c605481fa84cf)))) (q (q (q (w 0xf9a416c09506a9 0xd9a417c3e50692 0x105c23848318512 0xfc613283f09067) (w 0x7aa1f7c12907dd 0x48c0ac41eb824e 0x57e091815e82b3 0x128a199c2630665)) (q (w 0xffc25244a387fe 0xfce09483f2894b 0xa4a148c25f0521 0x49c0f4429384be) (w 0xcde131833683d3 0x6020bfc12502fd 0x98c19a4181824a 0xce61318338866b))) (q (q (w 0x1cb20aec12302b9 0x97c14a472d87f6 0x12861ff84a0852b 0xb020c1c1250305) (w 0x98415f42c184c2 0x10961fd8424857f 0x112a214c3fb0851 0xff4222444b87fa)) (q (w 0x109e1fd8426888b 0x1eb2241c1270905 0xffc3d447ad84c6 0x1e6609287988f53) (w 0x1fd23ebc25f0fad 0xfd420a47f584c6 0x76e09081da882b 0xdfa0a2c11f0289))))))) (q (q (q (q (q (q (w 0xff4223437f815a 0xc461e18310888f 0x1df23f8c1250fe1 0x9bc3ba477d801e) (w 0x13b627680008eeb 0x2277c4ef0001 0x1434095400189d2 0x13a62a384fc8257)) (q (w 0x4aa27ec52d09fd 0x154c000412b8ac2 0x13b629f84ec8003 0x13ba133c53f04cd) (w 0x48c00a44ef8a46 0x4c609880148247 0x52094c1290029 0x49c00a4125824a))) (q (q (w 0x4be0978014824f 0x5227fc5cf0029 0x184400a450d8c16 0x14b630780148a47) (w 0x5229fc5ad0029 0x183400a45478c26 0x562b680148aa7 0x4fa003c007027d)) (q (w 0x4409f400d801a 0x4fe2fe813e8023 0xfca1f7c26507dd 0x59439643f387f2) (w 0x4a613281288ac3 0x111a09fc689027d 0x176c27f4447859a 0x1436345850c89ff)))) (q (q (q (w 0x14b2291c6910a45 0x16d429f452d8d1e 0x151e34985468a7f 0x522a9c68d0aa5) (w 0xc3be40158aee 0x16b613b87748adb 0x624099842708ed 0x49a2e7c7bb0f2a)) (q (w 0x18622fec00d000e 0x13b428a460b9002 0x12b43a9835a89db 0x183615982968a2b) (w 0xb6c307c0470581 0x6243ca461185c2 0x208a309c47108ee 0x2241994619892a))) (q (q (w 0x1a4608683e48d13 0x12ba396c3c70602 0x104c38ac24f0e2a 0x1dd623a84710346) (w 0x3400880070be5 0x200620b84488efb 0x95228ac0a70a29 0x8dc3be48358426)) (q (w 0xb8241bc6250462 0xb0402380030ee6 0x29c1ad4839852e 0x145610c85149077) (w 0x4ae095854b0829 0x105631084c50c59 0x105431684c70c15 0x152e40284de882b))))) (q (q (q (q (w 0x1df2305c02d06dd 0xf3413d46218c4a 0x5bc06c46258796 0xd9c04483368efb) (w 0x1064204480586da 0x95a41fc285107b 0xa1420448418396 0xa8c14f84709087)) (q (w 0x11d41538472908b 0x21261d680e6908f 0x39a425c4391089 0x144c0a2484d877e) (w 0x1044151840a8a27 0x21461728470909f 0x1cca429c28f06d9 0xf9242ac2a50556))) (q (q (w 0xdec1f148578abe 0xa7c402485990ae 0xa14402485b84e2 0x1064309485d84e2) (w 0x21404e485f84de 0x9ea042c0d901b6 0x94a1ddc3bd0776 0xcc0ac4861844e)) (q (w 0x7aa431c40b0812 0x2196108820f03da 0x9ea433c42104f5 0x10221bec38706fa) (w 0x10744214869883a 0x1024150881e9087 0xe641c8827a90d7 0x208c1a787c88733)))) (q (q (q (w 0xb2c383486d882e 0x10843e447078692 0x10ec238486f84e2 0x21ce11c84be90e3) (w 0x21d624d82210975 0x1fa20a2c5110289 0x12f2288c0f5014a 0x59c25f48778442)) (q (w 0x21e621c842308e6 0x129243dc03901b1 0x83a43ec425026a 0x3bc073487f880a) (w 0x21fe25b887e9103 0x21da438c55f10e1 0x70c23c4877892e 0x220e11684bc88f3))) (q (q (w 0x1092421c3ed1085 0xa24204488582d2 0xb6c1508296910f 0xa2c392836c9113) (w 0x222e02b82e28e4b 0x17ca446c34504f5 0x3822f9c05900ae 0xdd441d488f820a)) (q (w 0x9c413f88049077 0x224e02282de9123 0x11962578465049d 0x3b244ac0b50ff1) (w 0xac0ac48978152 0x226e16387b69133 0x11c244ec2a305b5 0x105c3a3889f8592)))))) (q (q (q (q (q (w 0xad416d48a185de 0x1e7e177879e856b 0x9ec17a84210c25 0x1ee617a87b89147) (w 0x11da413c26f104d 0x183c17048a582ce 0xe6a307c2890e8e 0x184a453c26f04ea)) (q (w 0xb1c3e3489f913e 0x22ae20e84b89153 0x2082456c417110d 0xa3420748af82ae) (w 0xd0419b48b182ae 0xdb404488309167 0x41407248b58512 0x22e610284bc916f))) (q (q (w 0x1c8a2a5c4990a95 0x154245dc4090556 0x8ec25f48bd8a72 0xa04434423b883e) (w 0x22fe0b0815890d3 0xd6a141c28305c1 0x25407248c1863a 0xd6618e83589187)) (q (w 0x1842462c0ef01d5 0x12c426f48c78542 0x215430848c988e2 0x12f242ac26f0542) (w 0x126c26f48cb8936 0x188424d84ba919b 0x20de0e081c7106e 0xf9c1f283930e95)))) (q (q (q (w 0x23460518754919f 0x11c2469c51f03f9 0x102246ac27b059e 0xbb43e048d7882e) (w 0x236e11b84be91b3 0x12ec46ec34b0949 0xbc044812291bf 0x238e145836c91c3)) (q (w 0x239632084570c69 0x1c9a323c21b0c8d 0x1efc145836d0682 0x23a602e82de91cf) (w 0x9ea277c0dd09dd 0xf84475c3c70786 0x4400685f491db 0x65445f48ef8c7a))) (q (q (w 0x37c31748bf8056 0x23ce262864891e3 0x23c2477c00711dd 0x6c40ce48f1898e) (w 0x174c478864891eb 0x23c4479863891e3 0x23de02e82e291e3 0xcca47cc3410755)) (q (w 0x3e42e948fb8682 0x1eac0ae81a091fb 0x240606f863891ff 0x1d6c38c49038c5e) (w 0x67c3cc81a08e33 0x24160c0819a8f33 0x1d42483c1bb04ad 0x6f40cf4751814a))))) (q (q (q (q (w 0x242e0a5840a9213 0xb02344c3410d11 0x18f4477490d858a 0x23be17d83e48c7b) (w 0x243e0e2823504b1 0x95a488c22f04a9 0xab43fb4913837e 0x5723fbc07b02de)) (q (w 0x52c0cd491582ca 0x8bc11a863c922f 0x246626285f08c7b 0x246e145805905c1) (w 0x1f263e4887d03a1 0x21f61b388e106d9 0x104420981410f2d 0x6c43c1491d8812))) (q (q (w 0x21c093491f8266 0x243648682e09243 0xdbc1b582a10529 0x248e26286a8852b) (w 0x682492c153041d 0x562493c1250246 0x566204841102ca 0xa2c3df834106d9)) (q (w 0x24ae14484109253 0x12ea0acc28902b1 0x75c23f492d83e2 0x24c63c386e4925f) (w 0x7e2499c2cb062d 0x221c36e493583ae 0x94a49bc3f907f6 0xa2420749398382)))) (q (q (q (w 0xaac151836c9277 0x24fe0228182927b 0x2506015802d0821 0x102a4a1c09b01d1) (w 0xf0c3a64945882e 0xb024a3c3e307ce 0x130c3664949885e 0x2536140874a9297)) (q (w 0x1dca4a7c2c70581 0xa843b949518546 0x2556210847092a7 0x15d24abc0a906b5) (w 0x256633885d701f2 0x12ea3fdc7fb1075 0x1cac4ac495b82ce 0x1d524aec0ef00f6))) (q (q (w 0x6b4003495f8152 0x6b42fe49618366 0x1c2fc49638366 0x66a4b2c65b001a) (w 0x3400381250246 0x444b24967827e 0x92426681e892cb 0x259e008896683d3)) (q (w 0x1794003800d09fd 0x17ea4b4c5e50022 0x19cc003800d0022 0x66c100824892d7) (w 0x11dc166879492db 0x213c149496f88e6 0x25c61f684108527 0x25ce0b381630335)))))))) (q (q (q (q (q (q (q (w 0xcca4bac4c30cf9 0x5d43cc49778686 0x110448f49798342 0xba417586a292f7) (w 0x4ec21e878285d3 0x1b2c1bc859a85d7 0x24f649e842692fb 0xdba4bfc55f08ed)) (q (w 0x10e4239498185ae 0x261604980e09307 0x261e1b588070171 0x9ea4c4c155033d) (w 0x67a4c5c301060e 0x25a24c6c029005e 0xfc24c7c1b70362 0x20aa1f8c4370992))) (q (q (w 0x264625d84bd0556 0xd2c138882b097d 0xc52415c991094a 0x17c2189c31304de) (w 0xc562f285db0e96 0x25cc0cf80450301 0x25ce0b381630266 0x264e0e181c912d1)) (q (w 0x9c4134855f10bd 0x265e20b8472932b 0x179a4ccc55f07c1 0x58c205899b88aa) (w 0x21e425f85e907e6 0x1f7424984230bb6 0x1d2c40a84de8fbb 0x130c22a85e8902b)))) (q (q (q (w 0x126c411899d8bce 0x26723eec7dd12d2 0x136c238499d882e 0x1f742ed85e50e0e) (w 0x135c4ad499f933a 0x17a24adc47108ee 0x268e26189a188b2 0x17424d2c98f0ba2)) (q (w 0x17a425d897308b2 0x260c21f827b0932 0x17942ed89a508e6 0x131c4b4895b054a) (w 0x1fea2e8c99d0fba 0x84c18e80a703ae 0x12ec2f685e10ba6 0x175426084c510ea))) (q (q (w 0x177c2c585e30936 0x10fc1be83990f82 0x26744cf85d1119a 0x17942ed84c70fba) (w 0x1f76184827a8ba3 0x10a2388c1a30e21 0x1fee25b816d0556 0x14524adc41f0815)) (q (w 0x16c16f451586ee 0xb1c308498385f6 0x137a4cec2970ee6 0x89c104499f8c4a) (w 0x269e019887c934b 0x9524d4c2a70851 0x89c25f49ab843a 0xdcc1bb859c935b))))) (q (q (q (q (w 0x169c1ba86d8935f 0xde42cc46d9935e 0x11bc0ce49af8d5a 0x1ae24d8c2a7084a) (w 0x82235cc6d9135e 0x187439d49af83e2 0x1b4c1ba85a08c3b 0x26d60d682529367)) (q (w 0x7aa022c0450335 0x26de1078209010e 0x67a4dcc2a90081 0x1fb43a04045808a) (w 0x7044b449bb84de 0x13242f649bd838e 0x230445e8480937f 0x5940cf48bd863a))) (q (q (w 0x26c417049c182d2 0xb0438449b192a2 0x108c4b749c384de 0xfec1ce84b8938b) (w 0x9e613983ff04f2 0x1cac2b581030bc5 0xf941bd874c8e57 0x27263de83e6938f)) (q (w 0x272e13782750739 0x111a1f9c26507e5 0x98c47044478312 0x1a261b0868891c3) (w 0x18f22f9c05b0be5 0x1cac4ac463d844a 0x256608389108e57 0x226a487c111121d)))) (q (q (q (w 0x98c454489b84c2 0x17f600885fc9153 0x25ea4e6c2f512a9 0xa9442d497b8276) (w 0x21be139886e90b7 0x16b242ac2a510a9 0x2429045ad84ea 0x14461ba85108a43)) (q (w 0xbaa4c8c7871321 0x4ec4cf42eb8266 0x271609989c4933f 0x18323f9c13b0fe5) (w 0x24473460d84de 0x17f609f85fc91cf 0x247a448c3871121 0x6ec41b491f8276))) (q (q (w 0x1eae3d589b0906f 0x600084f700a5 0x2592029c79104a5 0xa430544f78cb6) (w 0x196e0a888648c17 0x24524b2c1b904ad 0x94a4d8c033080e 0x27464b389cf843a)) (q (w 0x66c02281870301 0x88c10e896693a7 0x1e56137879493ab 0x19f24ebc4350339) (w 0x87431049d98982 0x140ad49db8446 0xff423949dd83d6 0x12244a049df87f6)))))) (q (q (q (q (q (w 0x54c0a3878293c3 0x1e563ca842693c7 0x83c4f2c1531321 0x27a621883f293cf) (w 0x10a6205884f0851 0xf924f5c4c10be1 0x17427f49ed9136 0x77c10449ef80be)) (q (w 0x27ce26185f093e3 0x344fac011124d 0x6b40d9813f12c2 0x34008854692c3) (w 0x10422a3c6e5000e 0xaf427142938526 0x230435646e58006 0x66a4fbc6d70d7a))) (q (q (w 0xab402149f982ea 0xbf417c811a8087 0x1ebe0e387ae93f7 0x1ef24fec0b30415) (w 0x11140c549ff878e 0x280610e8616888b 0x1c00680110251 0x54c21443f987f2)) (q (w 0x28160ee85fc9407 0x34503c0110245 0xd142524a09827e 0x28361a787c89417) (w 0x227621282a71139 0x2226444825f05b5 0x2ea507c031041d 0xa843db4a1186c6)))) (q (q (q (w 0xdbe1b5836f0ed2 0x23023dbc3e10bc5 0xa41074a1386ee 0xa9425f4a158056) (w 0xe5c05d4a17854e 0x7742524a198706 0x5440d044a583ca 0x2876059858a9437)) (q (w 0x82a3cac79512dd 0x54c1044a1f816a 0x83c0a78a049443 0x13242f44a058416) (w 0x237425f4a238bda 0x29c3cb4a258976 0x7ea3cbc21906ee 0x8ac1fc4a2783ae))) (q (q (w 0x1c2a94a298442 0x1b7e36f8011001a 0x28ae00880070249 0x4400680070bfd) (w 0x116437545ff8d3a 0x28b620a869d88ba 0x1972517c0df0b75 0x28bc518c65f08aa)) (q (w 0x130c5164a338ba2 0x28d63b584bb082e 0x188251bc41710c5 0x130c36f81c108b2) (w 0x1e743b58a350936 0x12ea3cec2530382 0x11542864a358926 0x3c009868d1473))))) (q (q (q (q (w 0x205451dc4c30012 0x12cc2108417096e 0xf742384a3d87f6 0xf8a1eec4b909be) (w 0x12d426c847304a2 0xf763ce8a3d07ba 0x12e424c84dd1331 0x4fc1fe843f0f82)) (q (w 0x8c411b83dd0882 0x108440a44b58f3a 0x4fc3e084b50966 0xf741fe8441087e) (w 0xf763ce82370462 0x4400384171471 0x110436f83fd001a 0x1e7411b82310872))) (q (q (w 0x188441b819a896b 0x3400381250246 0xff42208011027e 0x12d43ce82370462) (w 0x10e422086df08b2 0x12d63ce82370462 0x1b7226ec45d0a19 0x137400386dd88ba)) (q (w 0x20563ce82370462 0x8dc40a86dd0019 0x4240ac79d0462 0x8dc11888150dba) (w 0x89c0c68a370f3a 0x1e74118823707f2 0x6ec4ef89668dbb 0x8dc11886dd0c42)))) (q (q (q (w 0x1ac08d46218f3a 0x4c0ae899f033e 0x57402246dd800a 0x3c2864815825e) (w 0x20de2e0899f0012 0x1cec1ba80a71179 0x17d41b381d707d6 0x165428d85230c0e)) (q (w 0x114131825f0d1a 0x16f21f5c15d102a 0x289c28e85391076 0xf52291c0a7063a) (w 0x1af428e83750a8a 0x16e40538523144e 0x201c2e385890b5e 0x244cf827b0686))) (q (q (w 0x211c09d883707d6 0x11d416583ad05ca 0x23043ad83d487d7 0x201a1eac0a706ea) (w 0x17e22dcc0090f8e 0x194c2dc815d008a 0x1644317865507aa 0x1b741f586630cae)) (q (w 0xeb4165825701de 0x137c26184c5082a 0x105c25b82e5098e 0x11cc42384750966) (w 0x8dc11c82270426 0x70409d83dd0f3a 0xfae25a86210982 0x166605480a30b31))))))) (q (q (q (q (q (q (w 0x195a0c1c00f0305 0x1ac21eac52307aa 0x11742cf452388ba 0xf5422e86c28b73) (w 0x18fa1eac5230b72 0xf54291c64108aa 0x9b41a188110b8e 0xeb408582fd079e)) (q (w 0xf3e07782cb05ca 0x60e4cf81830315 0x12dc0c183cf0235 0x211c23a8257082e) (w 0x130c26284d908e6 0x8e41138213098e 0x13040e083dd0f3a 0xfac0c684b50c42))) (q (q (w 0x137c25984728307 0x12d431081c10306 0x3ac29f41838f3a 0x34008800706a6) (w 0x7041ff81f50946 0x1f9423984df04a2 0x14fa0c5c4c10306 0xf3e0068011000e)) (q (w 0xf5610e88630d39 0xf7620a83f3079e 0x3400880070c0d 0x12d622c86de87d7) (w 0x10541ee80eb03e6 0xff40b382510376 0xfcc1ea84b487bb 0x102c34e43d5882a)))) (q (q (q (w 0xfcc20a83d502c6 0x9f41ac863687ab 0x18d431f8409110e 0x190431c845708aa) (w 0x14d42a4851f126a 0x194a2dcc3db0a82 0x29c328865d110e 0x147c0fe845708aa)) (q (w 0x164431783db0a92 0x3bc10985b90cbe 0x1bbc44386b68b73 0x115c22a80a70d4a) (w 0x191437b85a503fa 0xf6c2a4851f0b72 0x1696077821307e6 0x11542cb88870b3d))) (q (q (w 0xfcc1bc85a108ae 0x1a9c44386f08b73 0x171e35c845708aa 0x17d60018009134d) (w 0x1ae42dc85c70df1 0x16960a083f30b4a 0x16e644384570d35 0xdc435c85f502ba)) (q (w 0xac0c0819c8b8f 0xd6435645f58006 0x57420485b904fa 0x147429c85c70bea) (w 0x1b5c35e863b126a 0x8bc2d286570da6 0x25cc4e989670282 0x84c1f983d513aa))))) (q (q (q (q (w 0x115c2db43d587fa 0x16e622b86988b4b 0x194a2d2c5a50b85 0x171e2c885d5014a) (w 0x16642c780a50c6d 0x43c17c85a48b33 0x11dc12b82e507aa 0x60c0c5844107ba)) (q (w 0x130426284c70986 0xf242df874a8317 0x3c407a857c87ab 0x70426184b487bb) (w 0x15f60068014896b 0x276a1f5c6cf07d5 0x6ec3f2821d096a 0x62c26d84730382))) (q (q (w 0x3c009853e896b 0x17d63a585a58012 0x6ec25a88631459 0x62c26d87e508e6) (w 0x94c26084c307e6 0x1af427586568317 0x12d622c86c488e7 0x188622c80df0bd1)) (q (w 0x197a31ac0df0bd9 0x105425a862108b2 0x131c262818b0376 0xbf423b418b8986) (w 0xa7c1528704896b 0x18de05481fc8c43 0x2e21b7c09f06dd 0x2c00182330442)))) (q (q (q (w 0x191622686d48c7f 0x1c32352c0df0d79 0x24ba353c1a500a2 0xfec25c46ad863a) (w 0x6a433c46b787fe 0x116435041a7834e 0x4e43e241a988be 0x1b76057820e8daf)) (q (w 0x2082377c47b136d 0x270421446f182aa 0x37c35546f78816 0x1d6e02c878e8e0b) (w 0x1e623cec05d0339 0xaec47047c580be 0x15c15d82de8f8f 0xae615c880e8fcb))) (q (q (w 0x12f2408c4170975 0x52c4ad4815872e 0x265c0c3896e9043 0x20ee17d83e6906f) (w 0xf9c1f183c31315 0x67a497c72d0fda 0xbb4306495b809a 0x25ce17687ec8c1b)) (q (w 0x3824d3c1ed0ed5 0xac48a49d5811e 0x276e3a683e0922b 0x1ac2382c4c50e09) (w 0x1c1432946b188aa 0xf8a382c5df0d76 0x262a51cc857071a 0x28f61f183e5071e)))))) (q (q (q (q (q (w 0x24ce384893305bd 0xf9426f84c3088d 0x28fe0778910888f 0x11d43c482cf04f5) (w 0x290e0e584b49483 0x1d34522c7c107cd 0x1f02523c3c3078e 0x29261f283e7078e)) (q (w 0x11d2525c4990f3d 0xc2c1f24a4d8872 0x177e2cc85de949f 0x2902528c11711dd) (w 0xbe423b4a418692 0x29563a583e294a7 0x11d423b844310cd 0x1f7618187dc90cf))) (q (q (w 0x26344904a5790ce 0x54c4928209008a 0x26440f8882a94b3 0x241602289049323) (w 0x1d9451a82ab1109 0x109415584bc8ecb 0x206a442c8750936 0xc2423b481b82da)) (q (w 0xedc34844198832 0x296e0f884de8d23 0xf8a52ec147136d 0x44c51e4a5f8f82) (w 0x1c7c3c286ea947b 0x76e27681da8e3f 0x11fa276c1a50f45 0x106c25a447f863a)))) (q (q (q (w 0x1e160cf8414896b 0x206090808103b5 0x1bea090c05f1311 0x17c0d041db88b2) (w 0x262622686c68f47 0x298622b844d0d45 0x1612156c2ad0081 0xb9e174857905ce)) (q (w 0x12ec1a482ab0739 0x72423b42e9897a 0x672531c2fd0846 0x5c60b88a65835e) (w 0x191e3cd86470b1d 0x18ae3cd862b0b25 0xd5c2cc80a70b15 0x299e22f86a88f37))) (q (q (w 0x29a60da8147033d 0x28ae09f800d1455 0x29ae24d82330979 0x170a536c16110c5) (w 0x114c3514a6f88b2 0x48c1044a7188be 0x29d606f866694e7 0x37c2b94a778d9a)) (q (w 0x29ee51785b094f3 0x16c253ec0df0d99 0x37c2eb4a7f81be 0x37c2bd4a818cde) (w 0x2a160d285689507 0x2a1e32c85f70495 0x195a0a7c14f136d 0xfd425446a58d4a))))) (q (q (q (q (w 0x2a0432543f787ee 0x2a2e20b84be9513 0x2a3635580a90c71 0x2a3e132825f0811) (w 0x15f600380110af9 0x2a4631383ed0c51 0x146c549c0df0bf1 0x2a5e06f86c0952b)) (q (w 0x29ca54cc165136d 0x37c3654a73824e 0x214620988509537 0x2a1a114c22910f5) (w 0x72425a487b81be 0x129625284bc896b 0x12ba54ec1030ad1 0x34a54fc21706e6))) (q (q (w 0x1432550c34906a2 0x14b2551c00f0026 0x2a9600680070022 0x12060eb831d0901) (w 0x20ca553c0df0c95 0x6145154aa9887e 0x199c06f85f0830b 0x2ab606f85dc9557)) (q (w 0x95a557c0f90ad1 0x2aac2dd4ab18222 0x1ba637487ea9557 0x198a559caaf0b55) (w 0x28bc2d546358c6a 0x2a6e54d8664956b 0x199c55bca7d0be1 0x3ec07a85929573)))) (q (q (q (w 0x2af606f85909577 0x2afe07d81010b15 0x4400680070a35 0x16ac07a85889583) (w 0x1b863708aa49587 0x15ca552c10b1225 0x37c3634a839506 0x2b02563c661158b)) (q (w 0x37c34c46c18d82 0x2a9c3374ac18ca2 0x2b262bf857c954f 0x1b860df81cb0dc1) (w 0x3fe07c80ff0b15 0x3fc2b580f50acd 0xf3e2df83ce81ff 0x38407383510135))) (q (q (w 0x2b3649885fc9597 0x2b3e08581bf04b5 0x1bea568c4cf0c51 0x29dc569c459099e) (w 0x2b5e06f865e95ab 0x11642618ad98d8a 0x1bea56acad5098a 0x131c56a845909a2)) (q (w 0xd2c1b54ad595aa 0x2b760748a7a95b7 0x2a0a56fc4cb1571 0x11d2570c0ed00a2) (w 0x183e30787470592 0x172a571c8bb06d9 0x4a204dc09b01d6 0x2b7a572c0b5016e))))))))) (q (q (q (q (q (q (q (q (w 0x6343144adf899a 0x2ab6556869895cf 0x133c55c4ae98ca2 0x2bb622f8ae895d7) (w 0x2b8a577c40708ed 0x222a571c289126e 0x1f1c3a3488b857a 0x1c8c4d4883110ba)) (q (w 0xa2449b88871176 0x2b8a3e3c4290802 0x4d40a749a98802 0x2b8e268869c829f) (w 0x1022578c4d10c51 0xa241b64af387f6 0x4fc0038a0695eb 0x9843934a07801a))) (q (q (w 0x2be6164861095ef 0x17aa57dcad50be1 0x268c57d4afd88a6 0xd8c3eb49a395aa) (w 0x25642be43638062 0x15f607c8aaf0afe 0xb8a0e6c1890399 0x2ac3ef47d795ee)) (q (w 0x2abe06f859a8fbf 0x20ae3c3882b136d 0x26da56ac03302b5 0x29ca409c81313ba) (w 0x1ad24eec2610576 0x1aca57bc5a306ea 0x5bc02149b39366 0x69e0c681a68087)))) (q (q (q (w 0x1b823cdc1f70f35 0x9cc4ca41c5838a 0x21c613b88708dc3 0x26ea413c26b104d) (w 0x9ac306499584d2 0x1e0e4ef87828c1b 0x1a9a497c105125d 0x4ec43346a781ee)) (q (w 0x26ee09d8a5690cf 0x21c24c8c7871321 0x9cc4ca487184d6 0x29064ef8a40932b) (w 0x28aa4ddc1c31375 0x110423a4a2b830e 0x2bee209818a94af 0x24f409a82231531))) (q (q (w 0x2bfe1bb85889533 0x172a580c4530da9 0x20bc1cf4b03821e 0x280412a439f87ce) (w 0x2c1647c83e29403 0x17842bd80f10b35 0x16240788568960f 0xe3e1c788569613)) (q (w 0x231c1cf485787c6 0xf923e9c7d307ce 0x1d7c12948c7876a 0x1aea3afc2231346) (w 0x280c38f4b0b86e6 0x268c316875f07e6 0x1bfc22786f2961b 0x194c1b98656961f))))) (q (q (q (q (w 0x1bb422d86a29623 0xdcc45e456f8ade 0x194c33186570caa 0x194c51787628ca7) (w 0x2ec02e87eb0b92 0x27c404f81d50252 0xfe44928209142a 0x1dec0cd81ad04a2)) (q (w 0x10a426783e90862 0x2c3458784d102a6 0x2c0c3af89a30c5a 0x194e22785c083ab) (w 0x198e0a9878114b1 0x277c4b3818712d9 0x1dac0dd821d0f06 0x115437946a38f5e))) (q (q (w 0x116c2e046ed8df6 0x1ac4359475f8b6e 0x259c21e86ec8d63 0x6ec10e878313be) (w 0x7543d784150ed6 0xb5c14946b39346 0x27a44a084750822 0x67c4ef8967030e)) (q (w 0x54c0dd821d0336 0x1ebc35984150ed6 0x1e0a0eac1d51346 0x116c35442938f2a) (w 0x1f3c1d389988d67 0x158413482710f12 0x277c4fd84770b9e 0x6b40d98a00874f)))) (q (q (q (w 0x268c0ea862d04ae 0x280c4d583f883ab 0x16f22b0c1ad0366 0x17437245cf9566) (w 0x1e5658586da8dcb 0x22f637f844d0df5 0x24124b6c56104ad 0xa4e4b7829302ca)) (q (w 0x17062e084550b85 0x266636184550d89 0x8420eacadf03a9 0x54c0cf898d13c2) (w 0x1dac20a498d8376 0x278602885829357 0x18b24fdc1910491 0x4d452e462d9346))) (q (q (w 0x26a40b287c69403 0x53a3e3c8871256 0x114435449a98446 0x12240d98428945f) (w 0x54c3c0820914b2 0x268e4d1841494bb 0x2b7e11181b314b1 0x1743b18a2f158d)) (q (w 0x1584128892515ca 0x1344267877b0336 0x2b7c50183f30862 0x2c3c0ea81530f02) (w 0x11457245618c5a 0x2974108896d04a2 0x2b7c50185610912 0x75431681530f02)))))) (q (q (q (q (q (w 0xc7c4bf4251961e 0x158622b869e8913 0x1a7e12886a31345 0x46c54c806b08ed) (w 0x61c1128205033a 0x1e0c149876b13a6 0x14fa112c1bb0f5e 0x287c4fe811b00aa)) (q (w 0x6744d3821d02a2 0x10f421689670336 0x1ebc3c189df044a 0x7544d1869f0376) (w 0x122414a411b84a2 0x8141d387691532 0x1dac4e9844302a2 0x1e0c4ef84d50526))) (q (q (w 0x89608a81bb0f5e 0x274214ac6b30de5 0x1ebc08d822505d6 0x9444d181bb13be) (w 0x260208dc69f03aa 0x1cbc13d830f063e 0x8143b48a9908ee 0x61c22189d3033a)) (q (w 0x1354149891f136a 0x28020c3c1bb13be 0x10f44e842258446 0x46c087810b030e) (w 0x1a7c112878313be 0x9444d181bb03aa 0x9444d181bb04ae 0xc8456d848c8217)))) (q (q (q (w 0x24f423b872f04f6 0x274c10282010ed2 0xa4c111891f0886 0x132426689ab07de) (w 0x277c0c681d50216 0x42e12889a30376 0x27a4495894100c5 0x18c19788948237)) (q (w 0x1ac08d898d024a 0x874515847504ae 0x67c0228adf14b2 0x42c0a9819b0f02) (w 0x9444d181bb13be 0x25ec4e8410b83aa 0xb8a08dc7af0376 0x97c007826100c2))) (q (q (w 0x2c242d541878012 0x151c1b983ea83ab 0x130c38f42018c02 0x1712111c10b043b) (w 0xdcc36a42518ca6 0x1992149c6fd0d6a 0x2bfc2e442eb9622 0x9660d98258861f)) (q (w 0xcbe33084c50a1d 0x178c06f84c50d79 0x277c08d43a78cae 0x42c11189a30376) (w 0xfcc1128a028237 0x130c4d184c1098e 0x18a111c10b0236 0x295c016806b05ae))))) (q (q (q (q (w 0x1044022819f0ede 0x6ec0a989cf12ce 0x1ebc1f983fb1346 0x130c11184c10316) (w 0x1f62085c10b0236 0x51c022411b81f2 0x89607085ca8447 0x10b655d8abf0bad)) (q (w 0x110e32581010b21 0x1226296844f0a19 0x1872287c0fb0be1 0x143c33e45478166) (w 0x84404588648a1f 0x23c08280d08117 0x41602e804a81a3 0x11922a3c5470b19))) (q (q (w 0x15242a1852b0e26 0x119c231871488cb 0x2c3a231c46507b6 0x2fc121421d843a) (w 0x151c539812d0262 0x16cc07d85aa88cb 0x19ac07d85dc88cf 0x19d407d85e68a8f)) (q (w 0x17ec07d84fe8b1b 0x187626287028c03 0x1c0234fc35301d1 0x131c35d46a3898e) (w 0x134426386ec8d67 0x19d422a86768d77 0x1c5602488928ceb 0x1052397c4c70df5)))) (q (q (q (w 0x11542a9476395c6 0x130c37947838a1a 0x1ebe4cd85e88de7 0x3923ecca3101be) (w 0x1aec3ec4893823a 0x1f642618ab88fb3 0x130c33346bb8d76 0x88e0db82228fb3)) (q (w 0x9bc13b82c90f75 0x1f2a13bc61105b6 0x296c0f547bb8436 0x6dc0a3819a83d7) (w 0x1aec4a589988f97 0x225622e84148d77 0x247e32e845b0ca1 0x131435d84cf0dd9))) (q (q (w 0x158437546bb8d76 0x24f63cf82da8ac3 0x158422a845b0d41 0x1c4638885488ac3) (w 0xb6a4b6c0ef01c1 0x2a742d9497f8576 0x179407d86729303 0x1f9617e87e4931b)) (q (w 0x1f124cdc2b30f81 0x3cc2cb47c582a2 0x26ae1f98410934f 0x1449483370f7d) (w 0x103c3fd820c93a3 0xfc2245c92b0916 0x11c17043f18896 0x2584319800c8897))))))) (q (q (q (q (q (q (w 0x97c13082da8c67 0x98c12f836693d3 0x127e24f84de93fb 0x11c2515c4c50b95) (w 0x22ea517c3fb07fa 0x9844cd48bb95e6 0x295e26783f29337 0x22d443e81291255)) (q (w 0xc7c3a648b58512 0x53e40d814e94b3 0x19222efc79b0bbd 0xe9416e479b842e) (w 0x206e50681d0874b 0x28361db85bf0765 0x21aa1b4c28706d1 0x28bc451486b882e))) (q (q (w 0x1ace35987049147 0x105c20581611389 0xbec2c349c5946e 0x29763de874494b7) (w 0x18c254cc17711fd 0xb1c15f4a9d8c56 0x298422886f4857f 0x2aee10c85a08deb)) (q (w 0xdb256dc9d308e9 0x15a2016c02d0052 0xf742f1456981ee 0x1a6a07fc0ff0b3a) (w 0x3ec33b43dd8a8e 0x3ec33745478da6 0x151c2f4469b8bc2 0x1b4e07985888a8f)))) (q (q (q (w 0x2bce26084cd1571 0x19a257fc2191239 0x125c4114b0981e6 0x19ac22b86769617) (w 0x2c3e2dc86c4961b 0x1b0a34dc69b0d79 0x1a82361c69908b6 0x1bd653086a18dea)) (q (w 0x742530c30707cd 0x8d412c41d18d6e 0xc1c08983e684b3 0xa1e14385209623) (w 0x1062233c4670b79 0x2b40694419837a 0x45c5304521811e 0x29864b280fe822f))) (q (q (w 0x3fa589c3810e95 0x16aa58ac0ef1082 0xf9a58bc5b30da6 0x5542084b19870a) (w 0x41c1204155851e 0x18ec07d85d2851f 0x2c760b387649637 0x16aa344c6890415)) (q (w 0x115c37d45698ad2 0xa450d4b1f8d52 0x237c21188da9437 0x60c09a8423046e) (w 0x16642ef85d291b7 0x2224517899a8b33 0x2b322efc38305f2 0x1a24246488983c2))))) (q (q (q (q (w 0x235c12f886a8d13 0x235e0198a0e90d7 0x15d246fc0f10ea1 0xc4a7499b81e2) (w 0xd7a14bc99d052e 0x6ec43045598ab2 0x8dc1188966929f 0x66c48a819c8463)) (q (w 0x245602880ec846f 0xf624cec02d1169 0x7d4505471b8e36 0x8f2505c8231516) (w 0x1cf41ed41f583ea 0xbfe17f8aa8847b 0x1cf611089af0979 0x55c14684d11355))) (q (q (w 0x2aa602b82e0941f 0x1d9a590ca4107cd 0x2dc4714767816a 0x12f4210888c91c7) (w 0x59c500488d897e 0x8844d788109647 0xc00580ba935f 0xcec041852e964b)) (q (w 0xcf403e852e8107 0xcb619687f88677 0x1f9a19ec4991045 0x1e4a0c4c8330312) (w 0x10f44cb423d847a 0x28403e80c08a5f 0x34c383807a80fb 0x1e4e4d6810a8143)))) (q (q (q (w 0x18da4d6c05700e5 0x5e2593c50509e2 0x1540b84b2982a2 0x5c602e812680ab) (w 0x3c42c94b2b8f46 0x243648682e2965b 0x622597c1530821 0x1d3c1ae4b3185f2)) (q (w 0x2cd629c83589667 0x27d259bc5d10bdd 0x18424fac00d000e 0x209a4a6c9e9129a) (w 0x27343cf827b1066 0x10fc21088389673 0x293423a87e708ee 0x130c14b483993d2))) (q (q (w 0x105c23584b309be 0x12ce41c89e90842 0x2a3a474c2bb11d1 0x29c3184b3b882e) (w 0x191c54e4b3d8b26 0xf2408683e28c8f 0x1a064fe8680953b 0x1a323a0c74114a9)) (q (w 0x2a3c40f4a558986 0x4c00a4b3f882e 0x3cc3384b41801e 0x21e41f94671885a) (w 0x2066211876d1032 0x11044cf84991375 0x176c06f864e90f3 0x2d1626181a89687)))))) (q (q (q (q (q (w 0x11044cb81b10c3e 0x208c24d88190bfe 0x10fc43486088c3f 0xfe4008800d000e) (w 0x187c3cf81891066 0x2a3c40c83ff0936 0xcf6411833d082e 0x135e23884d70971)) (q (w 0x4400680070f05 0x108c51784410872 0x130c3c1443989ae 0x28bc008800d000e) (w 0x28b2304c4d70846 0x11d430484c30362 0x224c53d44398872 0x182230fc0570c13))) (q (q (w 0x4c42e8861f00ea 0x20e43d883550646 0x7cc09c84c509b6 0x108421f827b08d6) (w 0x126c25e84c7145e 0x135c21c8a6b0086 0x130c3128a328087 0x12cc392804309be)) (q (w 0x126c25e84c50272 0x28bc26b84210872 0x10e4f4833d098e 0x170203ac45514a9) (w 0x18942a543238986 0xc8c35b82f50f3e 0x10e19e80431476 0x292a17ac4c714f5)))) (q (q (q (w 0x1314574432387fe 0x102219ec043098e 0x29921aac81f053e 0x424075443982ea) (w 0x135e17e84748967 0x152e4ca88eb10ad 0x12fa04ec3510139 0x2c420fac4b903ea)) (q (w 0x28f43a58609872a 0x11dc16b840c8c3f 0x4242a5440d833e 0x68c20984aa8a97) (w 0x2a2a255c47508e2 0xb8240fc81111ba 0xf242d74833917e 0x14942aa87ee9073))) (q (q (w 0x215e52083e48fdf 0x30c03e80170a15 0xa8444d407d81da 0xfa285c2df05c2) (w 0x58c0338021019a 0x12fc157840f05c2 0xe4c20e828107ce 0xfe430810a8043)) (q (w 0x14b2033c9410ef5 0x1bfa066c0b5016e 0x142c41d42af898a 0xbec1f282fb00b6) (w 0xd7454685e0881f 0x85c325452d86b2 0x11342e148dd8cca 0xe544f649418b8a))))) (q (q (q (q (w 0x10da4f6c83b05f6 0x70c438817f0806 0xad426884150ec2 0x20bc4f68749104e) (w 0x1fb4167838505f6 0x103c02b8a3d1076 0x103c20a874903b6 0xb3e537841482ff)) (q (w 0x27b417d817f05bd 0xd743a78a2682ff 0x1092207c0a70807 0x12ec09a84378556) (w 0x10ec59c47619056 0xc36188830c8877 0x3aa413c10701c9 0x3dc48a487180de))) (q (q (w 0x27b6088807a922b 0x2ea519c7071481 0x112520c383102a 0x7740f28a2502d2) (w 0x1bd2525c2070406 0x299602e881f09a2 0x109413882ab0949 0x12960ee81e5144a)) (q (w 0x1e1c2fe4a6b8406 0x2994535819b0362 0x80c0ee81e51496 0x17f2525c177040e) (w 0x1f2c0cd8a658362 0x1d428647cb83ba 0x1004268878280eb 0x29ac3c08aa294d7)))) (q (q (q (w 0x49e0f18127040e 0x178a0f1c2470341 0x10b6216859d0ce2 0x116426889ab0dd5) (w 0x43452f467188ba 0x1052375c8eb0e5a 0x285410381e30ce2 0x79409382030062)) (q (w 0x19c60bb87ca824f 0x1f2e1be83990175 0x794263881f0ec5 0x80c3c3867103ba) (w 0x1e2a338c207024e 0xcda1efc2e107be 0x5a42524763868a 0x2894525877b0332))) (q (q (w 0x81c10181dd03ca 0x49e09381770ce2 0x66645987630979 0x119a101ca410979) (w 0x263436744a581c6 0x1ed415e83f2903f 0x49c5784a419256 0x2892093c671098e)) (q (w 0x2642338c22b0846 0x8ac338820f140a 0x49c0ee81e50bfa 0x1e1c116827883bb) (w 0xb9c38d80ec83cb 0x9e63e6805d009a 0x2182173c0df0eed 0x2c744db45fd835a)))))))) (q (q (q (q (q (q (q (w 0x60c354467182c2 0x1f364f4867e8e37 0x264611084971021 0x78424b868910ed) (w 0xe5c25f46898442 0x2cec3474a05845a 0x1e242af839c944b 0x204454587e70696)) (q (w 0x29c1ae434b93be 0xa0c4144a4b86ea 0x28441ef42838e9a 0x22443d54a118192) (w 0x6e450887930f92 0x42c0178153032a 0x7c44da8acc8f93 0x83c10589e7028e))) (q (q (w 0x279e0858227094e 0x1aa22fec5fd0215 0x51c4f285ff0936 0x17fe2fe810b044e) (w 0x10441f984cf1559 0xd8c25d82ab084a 0x258c444873d03e2 0x89c3c384a70366)) (q (w 0x42c4d280870cfe 0x19442fe85ff04a6 0x17f64f3810b044e 0x17fe4b381471209) (w 0x9843c989530e4d 0x89c3c384e30f56 0x277444e46a98216 0x287c50887930f92)))) (q (q (q (w 0x20ac24e87d50d52 0x54c4f28191032a 0x89c3c3802f040e 0x1aa60d981b90216) (w 0xf7e1ef80311421 0x1e041ef802902e1 0x1f5439e81f10ec2 0x1aa44d289b7010e)) (q (w 0x5c60dc810b044e 0x104449580310175 0x21d406482ab084a 0x26dc04387d50e7a) (w 0xfcc0858227134a 0x126c4b040878986 0x5c404389e5032a 0x6cc08582270f0e))) (q (q (w 0x65424b8960810f 0x21c44489a513ca 0x17f401f81b3035a 0x89c3c384a713ce) (w 0x98417140878216 0xb14170417184be 0x1f5408542c585c6 0x21e04389a287bf)) (q (w 0x2092197c32f0dfd 0x1d2a0adc15b15aa 0x1d1446383e510aa 0x268a212c2f9145e) (w 0x21c2fec10b129e 0x18b4354c4c7010f 0x28244fd89ce8e4f 0x774104814702a2))))) (q (q (q (q (w 0x89c3c38727136a 0x21e04386a90216 0x89c4d28127041d 0x51e4d385dc824f) (w 0x11da0eec37307ad 0x84c3b546a98846 0xcc419580ba8e4f 0x1d1655487708663)) (q (w 0x16ca3b0c14d02b5 0x3ec36d47718ad2 0x60c19e47938cfa 0x861798020867b) (w 0x1d23d5c21f0fbd 0x27f443e40758012 0xa1e13782868f93 0x28ca0bfc11302fd))) (q (q (w 0x28bc22447df93be 0xd5654783548893 0x223209fc13f13e9 0xfd4095482584c6) (w 0x1d1600187448257 0x14b2041c25d0105 0x9c4186425d86ae 0x122e24587f8861b)) (q (w 0xa0a296c6b71035 0x3c03a42838012 0x9ce139828680eb 0xc32143c2211109) (w 0xa24245430d84ea 0x8d411780068917 0x1e963d285d28d6f 0xd9a40dc1a312b5)))) (q (q (q (w 0x43c1f14367890a 0x13dc06f8968890b 0x21241d1482b8d82 0x42c11386708747) (w 0x28d44d44671826a 0x21260858227083e 0x24c45668a070411 0x21f60858227094e)) (q (w 0x26aa338c8490ce1 0x232c14381e106c6 0x269404382d3026a 0x21260858227041e) (w 0x1e621efcb0307bd 0x10c650d84110862 0xa1c43e89b51025 0x42c11387650ce2))) (q (q (w 0xf7c01f84c7050f 0x204e26383de8ecb 0x2216043845f0829 0x54c43e84c31091) (w 0x19c44428849936a 0xf7c08582271026 0xf7e08588610eca 0x19c408582271091)) (q (w 0x131c4d1803f050e 0x10c2143c62d007f 0x1e044908a150062 0x54c5108925024e) (w 0x15ba218c10b044e 0x10c42b7c08705a6 0x9e42f54431850e 0xb441d6847308a2)))))) (q (q (q (q (q (w 0x10ac21784cf0f96 0x3bc1b1841107e6 0x22243ea83130e7a 0x2b7c0d681b912c6) (w 0x83c04f82870cc6 0x21c16989a5024e 0x42c11384a71262 0x2c007800307be)) (q (w 0x18b2043c56f0862 0xfc2b7808702a6 0x110c32b403f8bfa 0x2dc05a812e810f) (w 0x49e56185bc8217 0x245a113c1070ead 0x205a13cc90b02d2 0x224c555428782c2))) (q (q (w 0x14005806285a3 0xc4e06f84f680c7 0xd8e07780e708cd 0x18ba1efc7a50bdd) (w 0x85c37e442b91ba 0x342217c6430cf2 0x1c5c29040d1815a 0x110e48185d28863)) (q (w 0x2992239c0ef04ad 0x2cac0d0456f836e 0x18b64ac85ce8bfb 0x5ec2fe467181fe) (w 0x28840a980ab1242 0xbe438a45fd924a 0x7fc3a7835e8ecb 0xf601e80848f97)))) (q (q (q (w 0x2352042c39910e5 0x16f23eac3490e0e 0x96439545bd9302 0x6dc354481381de) (w 0x162c10d85ee8d53 0x1e7c22587b8902f 0x204c07f444b84fe 0x292418386ea9027)) (q (w 0x28f4304889a860f 0xc32375c9831076 0x1ef417d898b0616 0x1122186c72d1392) (w 0x17c2224c47109b6 0x1f5443644718792 0xc7428a472d882e 0x212611688148a2b))) (q (q (w 0x1712128c3c904a1 0x212c14848618792 0x1ccc2e04291857e 0x28bc3a582a31097) (w 0xed41e4829105f2 0xf242e2835704be 0xa8c39986b08523 0xbe4517874b04fe)) (q (w 0x130c15f427f84be 0xed4230829104fe 0xa461e4865310c2 0x9fc1ab89511095) (w 0xa441e482f9101e 0x130c2b0427f84a2 0x165a13fc27f0523 0x130c30842a388b6))))) (q (q (q (q (w 0xed41e2829105f2 0x96a128c25104fe 0xf43a5427f845e 0x4d409b82350fda) (w 0xf61e283c10792 0xafe330844d0cbd 0xf0606c81f301a5 0x165e1e485bf0be9)) (q (w 0x2aba2fac3770fdd 0x3dc2bd4653814a 0x1eec2cd46b18cde 0x1aae355866f0d96) (w 0x1d1c17080471169 0x51c33547338e4a 0x1eee23d886e828f 0xb364cb82cd0fcd))) (q (q (w 0xcea21dc2750875 0x58451b484b853a 0xab20b0c945132e 0x3dc2f5416f82de) (w 0x1b72156c6790b0a 0x152c59646dd845a 0x218633986690aea 0x159c2bb857f0a95)) (q (w 0x15fe43080f301ee 0xa24430c2bd11ed 0x278c0cf486d916a 0x21f601f842c90df) (w 0x2a9a442c03f13b1 0x22262eb84cf007e 0x1052446c3c31185 0x116433b489b8f8a)))) (q (q (q (w 0x17ec44d803f113b 0x87c0c2489b807e 0x226c01f8888918f 0x226e02f8b289113) (w 0x19d2465c4d11111 0xfc26683f3115e 0xfc2fd88891196 0x22262668a0e8ceb)) (q (w 0x1782465c03f0e55 0x1442f546b18d62 0x222457148d58b0a 0x78c1084889882a) (w 0x54444d890d0062 0x134c001888900be 0x25e40f2800683c7 0x17c0a8800303c6))) (q (q (w 0x47456585ca8423 0x59c5918a69146a 0x1401f821102d2 0x17c0a8819f03c6) (w 0x884496820882d3 0x382108c15102d2 0x22bc21b488980de 0x222416e84330e7a)) (q (w 0x67c3d1803f03a6 0x7bc46b813500be 0x4d60a882210412 0x4d448482e91125) (w 0x7bc0f88979007e 0x17c0a887990412 0x78c00181690442 0x1e6426182110b96))))))) (q (q (q (q (q (q (w 0xc0a881e300be 0x202209ac1510dba 0x9ea0b4c2cb058e 0x35c50b84bd06a6) (w 0x56c16281e50732 0x4d411680af0012 0xcc0a681570056 0x17b2012c6dd004a)) (q (w 0x105c458402b93d6 0x22bc2658a5681af 0x214c24589d0829b 0x22bc0ab800315ca) (w 0xc5c02c82e283cb 0xe7413a82c10c22 0x10741468003004a 0x35c0a681e51162))) (q (q (w 0x8340f08942804b 0x16b408c8169071a 0x1406b87fb007e 0x23643ad84b11092) (w 0x55c4b880250f82 0x2445883fb051a 0x9446c878f0052 0x25c445883fb0012)) (q (w 0x2a42012c28d02ae 0x5340f288af026a 0x5a430841ef81ae 0x73c222416987c2) (w 0xb04171805f127e 0x5a417d82ed0982 0x940f78877000e 0xa340ab803f12e2)))) (q (q (q (w 0xc45883fb083e 0x9606b814d03c6 0x5a620a84530e41 0x1e8c0ba873d027d) (w 0xfec20f815700be 0x22bc01283f31162 0xfec00488d902d2 0x35c0a681e31162)) (q (w 0x5a609a816882af 0x5340f281e302ae 0x78c0b4415781ae 0x35e06b814d03ca) (w 0x23b41a788490231 0x9ec3e0882f07c2 0x55c06b82b50eb6 0x10741fd802507e6))) (q (q (w 0x2414688b1115e 0x2bc1054025807e 0x8b440a8483045a 0x124c55c40d7800a) (w 0xc4e18296829b 0x227c31341578012 0xcc46b84b70f32 0x55c170880907c2)) (q (w 0xc01282830982 0x1a72019c0090e9a 0x2401283931052 0x55e019805f082a) (w 0x46447584210c4d 0x55c25c83e707c2 0x1d34019805900be 0x35c012803f0012))))) (q (q (q (q (w 0x13241604033829a 0x9d41c681d1101e 0x94001803304e2 0x130430b4033829a) (w 0xcc09e81370276 0x35e002865a8067 0x35c3cc84351019 0xc02f81510f46)) (q (w 0x1174012850881af 0x53601980d7082a 0x940a6845d0cb9 0xce01980d7082a) (w 0xcc06bc38311c5 0xcc267871e8067 0x228a0a6c1e3004a 0x1ec4021860d0762))) (q (q (w 0x53415c82f90bbe 0xb4c06b81e30066 0xce012803f0012 0x1a7206bc0290ac5) (w 0x8ac0ad88650992 0x10540f18005004a 0x53606b8033026a 0x35c0a68761041d)) (q (w 0x5360198135004a 0xfbc26086890135 0x47415982b51166 0xdf41c583871152) (w 0x1efc494891b1012 0x53447180b70516 0xfc0048005145e 0x1c4204dc033004a)))) (q (q (q (w 0x277c43e83db0426 0xe2c33986cf0f0e 0x24471837106fa 0xbbc1728033007e) (w 0x1bcc34e409b8136 0x26c09a841508ba 0xb8204dc0250066 0xa2c3c5803500da)) (q (w 0x67c09a88e3016e 0x26c019805f02a2 0x96012809b0c4e 0x254069834910e1) (w 0x207c03880730e52 0x232c02c803708ce 0x2bc01f800901de 0xd63cf82768067))) (q (q (w 0x21f202fc0030f89 0x17454c40338066 0x187c2e5409b8006 0x16fc58b8013016f) (w 0x4d601f877108ce 0x16401b817f00f1 0x1da02cc2fb0012 0x14fc007805702fe)) (q (w 0x3bc17d813500b2 0x16fc3b88b1708ce 0x2dc2334059807e 0x16fc12685690da6) (w 0x10a203bc5ab0b6a 0x16ca03cc40b02da 0x25cc1f1407780ee 0xbd42d540b787ca)))))) (q (q (q (q (q (w 0x20fa0a6c4c5026b 0x184c13d829f06ce 0x208c3b6827b1086 0x277c166837d0c32) (w 0x25120a8c4171676 0x20ca0abca0707f2 0xa24443892b08de 0x226401788e682b7)) (q (w 0x9ea0b4c92b02b2 0xe0c1f3416d858a 0x108c45284be839f 0xa2449b816c83cb) (w 0x7be418832102db 0xc320f8c75709ed 0x1a8c31a410d821a 0x131438042098d92))) (q (q (w 0xde411e42098412 0x1ce2080c1010436 0x2c841f2420b90ae 0x20ec0bf87de841b) (w 0x118a089c113147a 0x6dc206417f86f2 0x25ba107c41b0296 0xa40bc42118322)) (q (w 0x2bbc1704179805e 0x93608a80b6847b 0x1d6213bc50b07cd 0x124486428383da) (w 0x105c41b428d85c6 0xa7e0838258852f 0x11dc0cf89b105c1 0x54c3da80bc8567)))) (q (q (q (w 0x2c022805d0092 0xb5c20441218242 0xb1e3f384170573 0x1f0a15ac2ed0569) (w 0xfc4ba42e9807e 0x2cbc16b8474861b 0x2c34331815300f2 0xfc30d830d07e6)) (q (w 0x129c2268736862f 0x10040fb8317069f 0xfc18683f30cee 0xc340a9819313a6) (w 0xd3a0c9c03f0c36 0xfcc33b840103ee 0x2a0218bc03f061a 0xd9e2378b0d11d2))) (q (q (w 0x67c3cc83170852 0x54c325814f0326 0x186c18683f30e6a 0x1b5a0c9c247007e) (w 0xfc0c0812f0156 0x91c1b38044848f 0x192c39a866900f2 0x1d64510803105d2)) (q (w 0xc341f98b2f0326 0xc5c01f861b02a6 0x17422b866a80f3 0x1e4186877b0cee) (w 0x237a0c9c03f0c36 0x19b42c985d706ee 0x64c09880b50156 0x6f40d8857512d6))))) (q (q (q (q (w 0x9f4334867b0852 0x9e40a9819b165e 0x13418683f300ce 0xfc30d80790ef6) (w 0x19dc20081f7069e 0x19e01f830d07e6 0x7b42b7844d0cf1 0x66c03389250eb2)) (q (w 0x186c0a9867300f2 0x19e01f830d0cee 0x7842b74079910a 0x1052055ca210cc6) (w 0x131c2d441938336 0x6ec029896e83c3 0x9c42254053807e 0x91e0dd811883db))) (q (q (w 0x164213cc2890e65 0xba62cd80df098e 0x16a426285a90b16 0x2bcc31083b2861b) (w 0xdc40fa86d8862f 0xd9e4b88208869f 0x16721bbc4c10411 0x21342d44383957e)) (q (w 0xe362658208870f 0x26aa151c2a30b3d 0x3bc1c34393899e 0xe1e557859d1586) (w 0x27da1cec3b51299 0x29221d8c59d014e 0x21621e1c3c30abe 0xe3a206c7411626)))) (q (q (q (w 0xe3e4ca87410e96 0x82220dc2ab0891 0x28c1864423899a 0x10de26386948867) (w 0xb7a105c2f90415 0x2bcc104444585f2 0x9843e7867e8897 0xa3c3b7448384be)) (q (w 0xfc09c81331272 0x29b4205428f8306 0x124e0eb86668917 0x29ea253c4c90411) (w 0xf141ce44b9821e 0x6245858156873b 0x29c1c18b3c8983 0x13262be89688707))) (q (q (w 0x132e2b580f30acd 0x132c07e80f70b15 0x132e0d889f881fb 0x133615d83bb0755) (w 0x822195c32b0411 0x12341044497892e 0xfb61f68208891b 0xfca251c47b0945)) (q (w 0x121c10443f388f6 0xcde23d8336890f 0x822190c3210411 0xca41044325864a) (w 0xcd623d83348653 0x135219cc47b0671 0x11ec25044d588f6 0x125624a82088943)))))))))) (q (q (q (q (q (q (w 0x1eb20f3c1e70411 0x11ec3d4450988f6 0x158e23d87d08abf 0x8222b3c47b1009) (w 0x11ec42e45698c32 0x167623d885a8adf 0x1f1a2d6c47b1121 0x11ec50045df88f6)) (q (w 0x22e23d808a8bdb 0x53a0f5c47b03d5 0x11ec296414f88f6 0x183623d88da8a5b) (w 0x2c8a30cc47b1415 0x2644104461b88f6 0x66623d81988c43 0x2902198c3310411))) (q (q (w 0x11ec3b1463588f6 0x198e34482088cb7 0x822335c47b0e59 0x54410441ef83de) (w 0x19e23d806682a3 0x822055c0ab0411 0x11ec1c94317862e 0xec623d83b08727)) (q (w 0x32104c4c10411 0x197a0dac1b5035e 0x289a23dc65108ae 0x130c30244c18a2e) (w 0x1af41b986ca8cdb 0x19de26286fa8ce7 0xa5a048c09101d1 0x102a074c9450322)))) (q (q (q (w 0x11ac20542118422 0x6a420a446b93a6 0x1a2622c84148cf7 0x188631083ef0cc5) (w 0x198e04f87591519 0x37c351c9890d89 0x1b4e26286a28d93 0x1906320844d0c85)) (q (w 0xb9e36982e7057d 0x190e26184c71209 0x1b4e26284c30d45 0x1942321c6430829) (w 0xc4236bc66108a2 0xc4613a840d14ba 0x18ea36ec3c5114d 0xd4c25146f39072))) (q (q (w 0x3d42e9470181d6 0x18ea2c7c58f0de6 0x18ee2d783c911fa 0x18c412a8aa50c79) (w 0xf2431d85711636 0x2204077858f0b5e 0x128c1bb45718b5e 0x16be2b886488b1f)) (q (w 0x121608789c70909 0x23ac1e382f31391 0x2e21e3c10f090a 0xedc225406380c6) (w 0xc261848478890b 0x11ec3568565144d 0x1040e184d7161e 0x35406d809f0046))))) (q (q (q (q (w 0x7dc09c823f0d66 0x230435540238266 0x147428b85390aaa 0x21c35c8383144e) (w 0x7dc35980ef0046 0x70c07085bc8047 0x3bc3b78441108e 0x1dbc26284410046)) (q (w 0x8e077813b0e82 0x10642381c30e55 0x21e077876f0882 0x16f418181c308e9) (w 0x4e4251827b133e 0x3bc3b784410276 0xd441a984de847f 0x11040118087047e))) (q (q (w 0x8e077813b0e82 0x1dbc220899f08cd 0x123c077813b0e82 0x4ec3a080410046) (w 0x8e077876f0882 0xaac152844909bd 0x4e42af8441133e 0x1b7420d827a8083)) (q (w 0x137c09d87070692 0x110409c80230abe 0x2d02011c4c70986 0x1f3417e86870206) (w 0x19a422b867f0906 0x1dbc011800914aa 0xc142cb402381de 0x8e0118376810f)))) (q (q (q (w 0x103452a84570905 0x40e01180ef0276 0xf2c31288450acd 0xa9438084de854b) (w 0x70c2de84c30082 0xddc077813b0272 0xd4c25242a58882 0x119a155c0ef09be)) (q (w 0x211c11f82ab0796 0x8fe2208377054a 0x4c152c6010d0d 0x8fc155c009001e) (w 0x131401181030ede 0x130c586402381de 0xf7c0e184d701f6 0x8c3ae84410e56))) (q (q (w 0xe3c0fb80ef0ede 0x4ec3b7862b0f4e 0x233a011c02301de 0x3bc2da8a39010e) (w 0x8c0c18466810f 0x4c51280748207 0xc2211fc46100eb 0x1cac22088790842)) (q (w 0x8c0c18103047e 0x120c22d868a8207 0x21c1e48a39144a 0x118407780230206) (w 0x6c433d40878276 0x12c446487f30f3e 0x137c11f84990276 0x6c451b41038882)))))) (q (q (q (q (q (w 0xb4c2b08133132e 0x130c1f98103067a 0x40e220837703ee 0x8fe19e82d30521) (w 0x40c11f84d91045 0x1d603a8706847f 0x189426189cd0ac1 0x8fc03a81891476)) (q (w 0x110409d84610206 0xe6c1b7891c80eb 0x1e9c26f83c91476 0x97c136826b0d26) (w 0x1042af826904c6 0x110409d813906e2 0x1d414784c307e6 0x13145a186848083))) (q (q (w 0x211441e4103898e 0x4ec0818624847f 0x110426183f3047e 0x20c406f877e8207) (w 0x20c4587883108f6 0x195c175855684d3 0x1644255854b05ca 0x12a2135c64b0856)) (q (w 0x15141b983db10a2 0xa462a685550aa2 0xa442f187b10efd 0x145413586ad01be) (w 0x131c043813b03ee 0x123c2618041051e 0x1d409c84a304da 0xd5c220810309be)))) (q (q (q (w 0x9b63d885b884d7 0x9b435e83730aad 0x1b1410b84ab05ca 0x1314043826b0cde) (w 0x123c020828f0986 0x9ae220810309be 0x131413582690d65 0xd1402084c3098e)) (q (w 0x137c03a81390946 0x131438784410206 0x28b2020c075098e 0x1d4261804112f6) (w 0x1752020c14d06ee 0x1e7203ac637126a 0x1634368410382e6 0x263c3d989f0829b))) (q (q (w 0x2cbc23582d708ea 0xfcc4f784c702a6 0xdcc3db426986ee 0x1e94237877506e2) (w 0x6ec382840b0bae 0x1e7a0cac15b032a 0x131c0ca8475093e 0x25a42f289ef0026)) (q (w 0x174c0208b37041e 0x9ae23482b8832b 0x22fc1358aef0c21 0x1314263843f08d6) (w 0x1caa135c37707e6 0x3bc212826d8ce2 0x1044b4826b032a 0x16c13480130ba6))))) (q (w 0xddc1f989ef041e 0x2400782a4832b 0x255401a8560841f 0x18943ee823f108a) (w 0x136c262813d041e 0xf2c261837707e6 0x9b4077884108ce 0x4d3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891078),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,1121523315909451977),(17,9335169526507382431777),(18,136903090692231),(21,933918),(22,118761685377159),(25,1008920128266493985),(26,41210956509472332145473198879034360002),(30,626465670110090427011580559513),(31,1581239),(32,139104395567159),(33,76473745654660274002067534),(34,96768768655499),(41,623996742093032378955101233304),(42,842269349196734603),(44,113811735674913),(47,8634008573885799587975),(49,62266395009626398927216774),(51,1040432126954569774),(58,93698613726890970654892070),(59,12886179873),(60,127005874454574),(62,389329552765864932019075665589778470084630),(64,513446645296685062),(65,30226576958603994689978374),(66,75264192587193745604616345),(67,1139543208486166561),(69,7785363769252576936051),(72,120958427046035),(77,8486434621845811880075),(78,995394484165582994),(80,37887480772766443279360020708420886664),(85,72846304054465343981478002),(91,68917073743772762751893657),(102,8855405529915917942896),(104,64986551913254707258335368),(107,114363102060679),(116,623997044324487282064853688491),(126,83572547919905),(127,123155504037921),(128,36573585072016539659739153),(129,932341891634405515),(130,932356185285542027),(133,7932973750639742083210),(134,8412728725738234290321),(137,72846193360502747963793553),(139,1013428676904624273),(141,12987016787981636984849),(144,69823103827521103755141259),(145,873790146729820294),(146,873792345753075846),(147,123155772538913),(148,124804368777350),(149,504460889471647778),(150,873791246241448070),(151,873793445264703622),(152,873797843311214726),(154,16980328604),(159,8412526041763293757582),(162,1765467132109578246),(163,927847086555775009),(166,1035951072483262497),(167,8523413677836462268531),(168,9187564043225575850098),(170,1040455773166362759),(171,75264524642111064458494120),(172,69823804979453883109982342),(173,72846304045475188767637681),(174,1035927981128999046),(175,1035927981531652230),(176,75264524664630714949877934),(180,571997215260460429914624344232),(182,571993285735001815661434486886),(183,128102769434758),(184,13893132430),(188,1058448728514551943),(191,36574175444388092634726425),(192,1053944578930204810),(193,139104932995265),(194,1026919682966642856),(195,113812541128848),(196,1121528813870252205),(197,139104396050625),(201,96768433111086),(202,5132046387553492004674745706602526),(204,9187460449436949430387),(211,1080969473349263407),(212,15705161775),(218,8412526042863006523531),(226,869293696008462448),(230,8855504605810728960144),(231,1121520016703488160),(232,9187577558973267247304),(234,85772108693537),(237,16913350703),(238,12987052816778924843040),(240,12550602776),(241,113812004331655),(242,1121528812863619241),(243,100617327632498),(244,842273197957398674),(245,76473265944722270825103475),(246,72846193315466752160186507),(247,4685771473527907809369992995946598),(248,58337533795945429102493754),(250,75264192533143952200892568),(256,74961665921321318558793817),(257,75264635295529717749399686),(260,616566985868173859837609050226),(261,8892344067256636276896),(262,8892344067806392090784),(263,1008913531800797217),(264,5111763977949877277288987136196779),(270,1966310),(273,1085468127255666827),(274,16912744596),(275,869290946961055897),(276,65288746528717261354746001),(280,75264044855604722401665196),(283,8597218666330316988586),(285,1121523315305160857),(286,72846303964405995347959950),(287,1085497268072366281),(291,72844311567401956903420048),(293,6711361570),(294,68917073743772762752163993),(296,139103657795805),(300,869290946692645017),(302,103371201177185291808202822),(307,14942313105852063088706),(308,76473450430196648017805345),(310,123157450194977),(313,118210990121095),(315,68917073748276913007493262),(316,8523368657784785199298),(319,869294245697290393),(321,8523229028602338467990),(323,100617193595030),(326,8634058125027579355278),(329,9150666047630171045977),(330,16913318094),(331,76171514199766513923522731),(335,869290946692620441),(337,126457662865432),(341,123158390112289),(342,1080969473349779489),(343,16107921520),(345,72845455409661261185933454),(346,1058469621383405766),(347,68916594069877852527411339),(351,131957100331066),(352,1053962173263995018),(354,113813212414094),(355,75264524642109966758838415),(358,1121528813870227632),(359,15704899740),(360,5111721883756784521211997343350928),(371,139104328958138),(372,1139530562692964376),(373,9150593984536695742522),(378,139102851923999),(383,9335174030110903509197),(387,75264044999724857205956753),(390,1245208),(391,1116978479696126039),(392,5132014198391834065817773072973981),(393,6862999537922154913823),(394,123709890822174),(395,68917073748280761432686706),(400,118211795902578),(401,76473745672688416541237442),(402,120410819158130),(404,117112149532786),(405,120410953375858),(406,8523382168583599734931),(407,16107651184),(408,8080624247379177029746),(409,981902380739747986),(410,963886882650996851),(411,981901281160478835),(412,981902380672106611),(413,247616118186611489771324874758),(421,616566985868110797346587410584),(423,574471885158684338592804446295),(426,8560329705974331482318),(428,12618090910408166268998),(433,123160067833889),(435,1058472919313989746),(436,7969961829224621981831),(443,2072690),(446,9187505488733838868674),(447,118211795427475),(451,8264825924603047305240),(454,1794162),(457,1040451923734741107),(460,9187505488733100589209),(462,626468390562272581384421376207),(463,74961702814824861019668632),(465,12765867561265159356490),(466,66801232157986431163744398),(467,139103254823008),(472,56829040619362911808916063675453464631),(473,8412728729038447247554),(477,8412710713539151020189),(480,7969808679346279465096),(481,616566985757479887344309108893),(483,68917073721254764615311517),(487,98967590600860),(490,1139534415615557826),(494,1008919579114192929),(495,1116998272918429726),(501,1008905284121591904),(502,129208120270962),(503,15705358563),(504,623994324020014191021168885930),(505,15705333875),(507,206716307021912),(508,124806650757288),(513,284752808613717738307371589654),(519,284752808613717738307371589657),(522,1425454),(524,1085494517279613073),(529,1532018),(530,9335137992516180656288),(531,1117020816129196200),(532,9150666051479267508390),(533,9150449853955188408377),(534,123158188458017),(535,9150666030035837517881),(536,4624921765511848427887129443590280),(537,83566574952471),(539,1531971),(540,1058442131310518414),(541,616566986015747811327707029698),(545,119859251167286),(546,1085491219147604110),(547,9335151503315935043744),(549,1785970),(561,36574175444400737622622240),(562,5030569954562493603929949803167830),(563,123158188490785),(565,596758736424482141547269578918),(566,132506722107441),(568,123709890469918),(569,12953452577),(573,128656686399546),(575,13651113095329869389874),(576,111829881506892948957519927),(577,132506252238926),(578,123709890470002),(579,15235440754),(580,1080990364205138054),(581,8560329705972183736494),(582,1099002567986659442),(584,13872496542212319518776),(585,1135009368396718131),(586,136905641074802),(587,136905640812658),(592,1135043461982355571),(595,1925234),(601,1013430872974762132),(602,1085494517682217105),(604,8302016724003420643359),(608,15237528551280588808214),(612,477899263172476094639711723553),(613,1085496714558021798),(614,564566854351322172346376364171),(618,1135035763589070963),(619,1085497266461343889),(622,1035908187906162735),(624,1751936541212688390),(625,8486466158039661658246),(626,1769950939722170374),(627,13872496542762679066649),(628,3514649),(629,123151745507387),(630,96718529974000387191210001),(631,15089733922307694649350),(632,3449143),(633,3514655),(634,3547423),(635,837768498281513018),(638,3547417),(639,80273610948638),(640,3383583),(643,1121530462063755417),(644,1103499570611110003),(645,8412710712440176369806),(646,1035908187906162790),(647,138551350796321),(648,3579060207452397232153),(649,1819510327638024198),(650,36574286205931623916429337),(651,3383607),(653,981864992377716826),(655,3547447),(656,65289927079803932852248712),(657,128658296979510),(661,3547457),(662,623997044287575774020696080499),(663,9187564045425672847533),(664,11437373169657520209951),(665,15052993570294320398402),(666,3383639),(667,3449175),(668,3514711),(670,3416411),(671,85771705991302),(674,3514721),(675,1053965470992777249),(677,8892357587951122882713),(679,3416435),(681,1053922586415644778),(684,1292580927314640918),(688,15705358542),(689,9298280537014675341427),(691,8043753311868605218931),(692,9187564043225643262066),(694,64685206127272410331078795),(695,8523377665534265466995),(696,139100435169313),(702,477896845173195353846318374943),(703,72846082531392026856136735),(711,1139547061609988276),(715,139103322218696),(716,117659959230487),(718,981902930294153331),(722,1597596),(726,9187460451637516640371),(727,12214255649),(736,15705358492),(739,963872585039691799),(743,123155772473377),(744,1139547611097038878),(751,74962256293718162583183475),(758,6863017558368448749683),(761,932325396946477102),(762,1020135437826175645975857856537),(764,837749804301860922),(765,864771402066083904),(766,4766938247725361725835215040094342),(767,579424854020289055635369484460),(768,7084207325725359611937),(770,138548264124550),(771,1008886590141939808),(772,123708548259985),(773,118211594018951),(774,1121528811319795827),(775,596757829619378413292138127536),(776,8634058125577939419334),(777,9298244509318241714380),(779,138550546104488),(780,76171514199764863649734771),(781,6863013051470286495859),(782,16644792440),(783,9335079445720152088721),(784,75264524655616365983866994),(785,128657894260832),(786,9335079443521531822237),(787,16108011694),(788,16108044462),(790,8265010639266032779297),(793,68915892971990466314748043),(794,69823399115032921807872115),(799,1121498024188764299),(800,131957100298294),(801,1139507474292064302),(802,131956428595296),(803,1116998272919207993),(809,8043465011113440305175),(813,1103501769634365555),(817,571994192503022884788084400151),(821,5111783787106089120697293175537779),(822,129202415288454),(825,9150593986729276547159),(826,932345737978658880),(827,15705268330),(832,14497112150),(836,1425515),(840,1013430326641533073),(845,1008926176184057889),(846,15705358383),(847,134704940097693),(848,131957100494954),(849,131957100593242),(850,1008926175781453855),(851,2398328957001978265617),(852,1121528812326477993),(855,14315123807345938333762),(856,981890281547448353),(857,1753174),(859,8412584594056007590023),(860,1117015867252736089),(861,230),(864,981883686357368922),(865,126458468614234),(868,1080992568059584543),(873,16980508762),(875,131955221282874),(876,1117015863091470423),(879,1053941280395296874),(880,9298244509318174744777),(882,8671005660219421614219),(884,869297543963713689),(885,564568667629312569306548215953),(886,16913350886),(887,6863017558368784269427),(888,1040455772629491847),(890,16108044494),(891,74962256293718159898493070),(898,14362820694),(899,1026942225639678146),(900,113813011112078),(901,1035947773545725983),(902,19647110820264355939139598),(905,3449209),(906,114363102224523),(907,8412692696941886718105),(908,12654903332112488210463),(909,1121528812192407630),(910,3088695),(911,16108044518),(913,74962256293719262832951494),(914,972895730972352647),(915,132504104591417),(916,8412670175645416308881),(917,123158188392481),(919,15705006186),(920,10551974489564368805902),(921,69823436044572960352682178),(922,1044962122311065775),(925,963850593868234838),(927,1085473625417785504),(929,68917073748282960456048834),(930,936862535235518603),(931,1040449725382910154),(932,76472970819346635487969433),(934,8412728724089973891266),(935,2810167),(936,26599578080260235488075790),(937,3088727),(938,16926990841650492131688462),(939,106114617548960),(941,1040445877024596103),(943,15436726428),(946,1085491219147350155),(947,972895731307700371),(948,14430003350),(949,132504104665263),(951,132504104575136),(952,105563586428961),(953,1035945575462789254),(954,596758433233301074223644999712),(955,16108044318),(956,1044962120432017583),(957,1040432130981970062),(958,70427898814747242860322966),(959,15705161758),(960,15503745190),(961,1053968766440915078),(962,96768164479022),(964,132505715417264),(966,1080987070167130256),(968,1116994424628682904),(969,1135030264284848159),(970,1135030265761964121),(971,4464580488031405129753),(972,8633913992245169733770),(973,1135007169776197689),(974,932341891634380939),(975,8892357580805304344770),(976,1058466322848465038),(981,100617461899411),(983,15705358366),(984,1085491220020134095),(986,1040449725315760270),(988,1085485721589465289),(989,9298280541962477576307),(990,8412728726839155589314),(992,9187505493132019597506),(993,12886433856),(996,972895730300936330),(997,26297162157928486757777430),(999,1085491219147604166),(1001,5030617005654120920731282910216344),(1002,72846340947973834647601346),(1003,8412692695292820635790),(1004,15772106810),(1005,1058466322915647686),(1006,8892357580805304238225),(1008,1013430876196315281),(1009,127007620407462),(1010,1085487920612253835),(1011,1121528813870252208),(1012,29319698144468883111936022),(1013,106115221397657),(1014,8412728726838417309849),(1015,1020135437826175646525613670425),(1016,571997214079711165617330774162),(1018,129206845071506),(1019,8597119583838906024081),(1020,1040449725517127830),(1022,26599578134303431016497166),(1023,1085494518957400233),(1024,623997044324487282064988283088),(1025,76472970819346635488239769),(1027,118761685926023),(1029,932356186828890247),(1031,1085491219147604103),(1032,1121530463808970936),(1033,1008902535140999201),(1035,1116976274834137118),(1036,9335174030110903435433),(1037,96218407903247),(1038,1121523315976364201),(1040,1121523315976298665),(1041,1121530463808970968),(1042,75264524628593670587252920),(1043,990898031430934676),(1045,981886985429156008),(1046,73752592536779443454320793),(1048,1040450275608510671),(1050,12953321529),(1056,132504104468625),(1058,132506990485703),(1059,132506990485680),(1060,1121530462734835865),(1061,2028471241696026172677569518837766),(1062,139102919065757),(1063,127008761258150),(1066,9335137988668561154249),(1068,72846193360509896198996128),(1071,9298244509318174605513),(1072,1058459725174530187),(1073,8560329705972183711912),(1075,75264524556531677361733805),(1076,1121523315976560841),(1077,75264524642109967430238414),(1078,581901641900173301612312649862),(1079,614091105974070521880817033358),(1081,1121523865061171353),(1082,1139547610493149365),(1085,12482994207),(1087,75264229494205337832972438),(1088,14765236257),(1089,1121530462130856089),(1091,1044962122311327951),(1093,1058459725174284427),(1094,1013427024885424281),(1095,86321931649169),(1097,67707963330589116305932432),(1098,1425511),(1099,10551929453568162258958),(1102,128655745876015),(1103,9298244509318241714379),(1104,9187564043225576104141),(1108,1026942225236975816),(1109,1121530463137759433),(1110,9187564043226314367183),(1111,1040455772629557383),(1114,69823436044572409723961478),(1115,990878239953158289),(1116,9187577545775973195927),(1117,9150666051479267909830),(1118,16913400042),(1119,100067437764751),(1120,12618090910408166268950),(1121,990909026748571801),(1122,120956816359457),(1123,68915597837597185557201049),(1126,1139547610761887925),(1128,16926990841650492131713038),(1129,1950089428668301334),(1130,1080943082922696719),(1136,116009685147786),(1137,972895730905047175),(1138,128656686366774),(1141,8412728729037172129949),(1142,68917073725758914401157277),(1143,1013430876330262673),(1144,1490998),(1145,14698332214),(1146,1085463729074946190),(1147,932356186829086859),(1148,990912329109119178),(1149,981904030141407378),(1151,8486322025257252274310),(1152,981884778284761119),(1153,981886985562406943),(1154,8633913992795529773222),(1155,132504104591520),(1156,1085463728604979342),(1157,1044962122311000233),(1158,8634058125027579117706),(1159,106114214731921),(1160,106115020095641),(1161,106114483224721),(1162,10551830369978246414353),(1164,1794078),(1165,968388282986668167),(1166,571996609764109550677930729494),(1167,126457663143994),(1169,14698528846),(1170,1040432681274695830),(1171,7158124910807975280774),(1173,1040455773166624934),(1175,8412728714190879137937),(1177,72543814313632103021019278),(1178,11437499272096421175334),(1181,1044962121573064870),(1182,72846193301955953345216706),(1184,16108044444),(1186,1121528813870399654),(1187,68917073725758364242411677),(1188,1022436975872401546),(1189,15772368986),(1192,1049465171377447046),(1194,1121528814205796553),(1195,12617969311018801094687),(1196,106115020071065),(1198,67707520608741791562473503),(1199,26296202859679909463449614),(1202,106114617442449),(1203,8412526042313250930856),(1204,98967590600734),(1205,864790096045736000),(1206,10537304097),(1207,9298244509318241452204),(1210,15772155968),(1211,995415378779332754),(1214,9150566928848098377817),(1215,986402681496584331),(1217,1013423729169260689),(1218,99516541018265),(1219,7969961829223346929810),(1221,8412728724089973784721),(1222,125906967076897),(1223,1085466478122491934),(1225,1085466478122246174),(1227,1121528814205984944),(1228,128658297274458),(1229,7084198277837396107289),(1230,69823436044572409724002442),(1232,15703859230),(1238,7674777867756701311112),(1239,9187564043223428407462),(1240,128106460790951),(1241,8634085150470546735193),(1242,106115221545133),(1244,941344690761965702),(1245,9187564032778806075537),(1246,1085473625149415454),(1247,15771516958),(1248,128104850071694),(1249,8634058125027780444298),(1250,623997044324487282064853745838),(1252,68917073721255315042222240),(1253,1008925627905581208),(1257,8744810635517526139046),(1258,87971467567251),(1259,1058457524674879630),(1261,68917073743777711762563266),(1264,8633724803119682150415),(1268,13960339651),(1270,7674714826158548066440),(1271,932341339932188702),(1272,828762948898177171),(1273,1925150),(1278,14497276099),(1279,68917073748281861346967709),(1281,74962256293718160435437736),(1282,1121523865665069209),(1283,1026919682631073959),(1286,1013431426891710658),(1289,103367622207080622914215958),(1292,9187491977930661314694),(1294,968374535332282392),(1296,1040432681274720431),(1297,7651278878),(1298,136904701403248),(1299,11437499272096421175318),(1300,1121521114201645228),(1301,1794204),(1302,15705358510),(1304,128658297012282),(1307,75264524642109965081100456),(1308,75264524628598618993475744),(1311,106115020038177),(1313,1085495067438227601),(1314,75264044999732556740444320),(1315,616563056637867653262143127709),(1317,12618009843414642122777),(1318,1139543212648169648),(1319,1085491220019675281),(1320,1013430876330533009),(1321,1085495068646301872),(1324,564568668072129022462250311874),(1325,1135030815182938128),(1328,8265010635967967723553),(1329,1121528812259319953),(1331,16913121327),(1332,824254950418817166),(1336,16107814959),(1337,7158165463545855164550),(1338,138550948093983),(1339,138553096355871),(1340,837748701635272720),(1341,119859250954271),(1342,138553095315487),(1343,102265051111455),(1345,981886983012081680),(1346,702640711069474863),(1347,1523770),(1348,119859653853248),(1349,1121528813870317752),(1353,6862846396840844943391),(1354,8043618165941666365471),(1355,125908711596063),(1357,1117012566838542367),(1358,1139534415279661201),(1359,113643491624268673533354039),(1360,8154420235271450837128),(1362,106114483200145),(1363,981890284365807647),(1364,936862535235281035),(1368,106114684493969),(1369,85771571437601),(1370,14631010363),(1371,16913219643),(1372,16913219770),(1373,8633760840166997958711),(1374,837753099681783832),(1376,981897980947316767),(1377,85772108308513),(1378,1080983764853022751),(1379,1080983769819512863),(1380,810742502202146832),(1383,869295894763380881),(1384,16107921582),(1385,16913227823),(1387,1053944574500364319),(1388,1053962172055240735),(1389,72846414644858892733243558),(1390,990911777272397855),(1392,708167595791243854139286085654),(1395,16108044335),(1396,119860593377358),(1397,16913359034),(1398,119860593377327),(1402,1040450275608486038),(1403,8855401009271242760281),(1404,71637488870292356540752070),(1405,139104395731049),(1406,16106512414),(1407,571996609764109550677863374870),(1408,131956428505135),(1410,8302025745498138820768),(1411,981868291314892833),(1412,878307482668359705),(1415,128657491869786),(1418,1085490668451856417),(1419,105563586494497),(1420,1013428127618302105),(1423,16913350862),(1426,117657945956491),(1427,10588822942266880737311),(1431,1040455772025577647),(1432,9187564043226247192749),(1433,1400667868462891030),(1434,15827824379233628250182),(1435,1139543208419590174),(1437,136905372786883),(1439,75264524642109967228846280),(1442,16980230191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480456,get4 s2480456 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480456 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192135c9c30ac1 0x25541358035037a 0x1f7411f8845108e 0x14009800b0c4a) (w 0x210423383cb04d2 0x130c26d826d07e6 0x4f40778377098a 0x1960098430806b)) (q (w 0x8fe21680ef13a9 0x3fa0e1c1c300f5 0x3bc11f884113aa 0x9ec01d89ec847f) (w 0xbd2134c1cb0fba 0x9ae00982690772 0x72c21f82cb08e9 0x16fc1358126851f))) (q (q (w 0x8fc23385cf051e 0x3211fc23f0b56 0x96c135c22f046a 0x2a8401480708523) (w 0x14fc004803704d2 0x15c401181270522 0xfc0c181cb051e 0x3bc23385cf0b7e)) (q (w 0x1adc54a4071847e 0x52134c1cb04b6 0x1a147c60701f2 0x24c14786b70e7e) (w 0x8fc077826901c2 0x8c03886e9077e 0x9a601f85710306 0x3bc134826b04a9)))) (q (q (q (w 0xfc2b881830046 0xec4ae4269962a 0x25aa135c72b085a 0x3ec13581c9006a) (w 0x1cac216803b0386 0x26141f5426b81de 0xec0e1895d0392 0x1f7413580ef085a)) (q (w 0x8fc107827b0e56 0x9a403883cb079a 0x1ec01a89928387 0x1cac21687dd0076) (w 0x70c2ed827b01de 0xd603883cb079a 0x13fa0e4c9591379 0x724148825b0d6e))) (q (q (w 0x60c58a85710046 0x3bc0e18035007e 0x2632011c071047e 0x8c1fd86cf0316) (w 0x13dc1df8a968047 0x4ec2f285bf098e 0x2af201ac13d026e 0x9540b3831312b2)) (q (w 0x1c607a80ef04ae 0x3e40388aa514f1 0x131c26186d30eee 0x9644b440718046) (w 0xf241df86a48317 0x49c1da82f48387 0x3d426381c28393 0x7241df82e90392))))) (q (q (q (q (w 0x70c03885e28387 0x7261e4842d0792 0x16744e4420f962e 0x16fc1da83c501de) (w 0x8fe2cb81c90b6a 0x17241b8848f1155 0x153c50988c108fe 0x289c28e85190a72)) (q (w 0x16c40eb8251106a 0x8fc35984c7014e 0xfc2b880ef0b2e 0x7241da85bb041e) (w 0x178a107c1c90b12 0x70c0e4820f1586 0x1d2453884148387 0x3bc09d876f0eae))) (q (q (w 0x1dc42d285cf0386 0x954117882a8393 0x169401e83b5098e 0x7243b881c301de) (w 0x18242cb403d8b9e 0x240201ec03d0386 0x70e31785d311e6 0x223a0e4c9c1027d)) (q (w 0xf5c1d840938126 0x7d2107c5390a8a 0x234c320423f9032 0x1eea128c35d0a76) (w 0x1f9a134cb3f10d6 0xd426f426b8376 0x4f430b83fd07fe 0x181a01ac13b026e)))) (q (q (q (w 0x1cac02b81378c02 0x4f607185aa8277 0x2244f788950bcd 0x288c26783388523) (w 0xa9604486890bd2 0x130c30c878d0fe9 0x287408085ef07a2 0x11c3a382e50ad6)) (q (w 0xd8420a85d709fe 0x27bc1488029054a 0x2bf215cc03f0112 0xae41f942cb915a) (w 0x287408085ef0596 0x13fc023874705ca 0x175c1488029054a 0x27bc20a856b007e))) (q (q (w 0xaa080c02b0112 0x134c19c42918672 0x22414842a58846 0x1d4c25742919232) (w 0x5ec3bb42b986b6 0xb2e4f7877b0eca 0x17541f084711569 0x1d3405984230662)) (q (w 0x98c148836111c6 0x25fc2b342e9806a 0xd94131874d05d2 0xa441b088e309fe) (w 0x179a174c0350112 0x105217ac5eb089e 0x17ac17a84530596 0x13fc17483430f62)))))) (q (q (q (q (q (w 0x224148836111c6 0x74445c86348597 0x5fa174c05703a3 0x7420bfc5ef102e) (w 0x17ac0bf82e90202 0x10b42f18a1d0bae 0xc841a280b3007e 0x238c27f82cb04e2)) (q (w 0x5fe14883610112 0xfc165811d0279 0xa441a183470166 0x4f417e8aa8827b) (w 0xd8447184ff06ca 0x4f60bf80890522 0xd40f682b71279 0xaec19b802a82ff))) (q (q (w 0xd8447184ff027a 0xb8a0f6c2910112 0x7b416585e30202 0xb72080c29106ca) (w 0x7b408080570e52 0x238c1b284ff027a 0x224131829106c2 0x22d426e4101806a)) (q (w 0x98c17180570be6 0x4f61b088e30112 0x4b408581d30335 0x98c02e88e1024a) (w 0xd84471803f0112 0x42c25386288217 0xd4131893d027a 0x7b4568856683db)))) (q (q (q (w 0xd84131893d0216 0x172a085c035027a 0x47407182cf0986 0x80c37e41ed807e) (w 0x19e438682130436 0x114c0f6830d0f9e 0x1054059803f013e 0x4f41b088e30112)) (q (w 0xd141a3804d0202 0x7b647b810b0686 0x80e07780e30ee1 0x4740718a850b65) (w 0x80c0f681a70f9e 0x2cc01f88f7082a 0x42c1a18347027a 0x84c0d1870c8217))) (q (q (w 0x3f40cdca730336 0x238409285fb00c2 0x98c04f804d0216 0xd84471803f0112) (w 0xb8c080813d0166 0x1a7415e850c8217 0x266c186413d88ba 0xaf444e41a781fa)) (q (w 0x22401f813d116a 0x42c1b088e304c6 0x18d43f181ee83db 0xe8c16741ef8802) (w 0xbe434486c5023a 0x2454281853d0c52 0x924541411d831a 0x7b40f78207023a))))) (q (q (q (q (w 0x22d415d82bd0092 0xac418c8263027a 0x2cc08582e1007e 0x224080836111c6) (w 0x1dec35d411d813e 0x47420a89270092 0xd84471810b04c6 0x66c03040498112)) (q (w 0x11c47081250bf6 0x27c0d38049009a 0x40401f808904c6 0x42c059836111c6) (w 0x12609e85f2808f 0xbf420a84530199 0x238c13182e1124e 0x22d4024808906c2))) (q (q (w 0xd84471808904c6 0x10b2024c0470216 0x7bc35d406187ce 0x8141b0826305c2) (w 0x126024804700ae 0xd8438f81d10bbd 0xbdc19083f3068a 0x98c170872905fa)) (q (w 0x42c15e804700ae 0x238c0248a73006a 0x11e044826306c2 0xa43d0805f1459) (w 0x11c04480bb03c6 0x15e26787828093 0x1260448049015e 0x2ada066c3a507c1)))) (q (q (q (w 0x117434e865d0986 0x129c02f410b882a 0xce405d81e30216 0x42e02380490112) (w 0x4c428d84230625 0x42c057812d025e 0x22413180490672 0x2b62024c0470202)) (q (w 0xd9c02f810b8d12 0x104409481e30672 0x1f8c192827a823b 0x1e8406b82c507e6) (w 0xd4014841104c6 0x1242088129023a 0x238402381010112 0xd41db80b68093))) (q (q (w 0x35c09d82e281af 0xc01f82bb00b2 0x231403b40d781de 0x25dc1998347007e) (w 0x40206bc26301ae 0xccc1a3897715ba 0x4760448047054a 0xdcc3fe413b871a)) (q (w 0x1be43d8804d0c46 0x220c344862905c6 0xcd428483410686 0x35c18c809f0276) (w 0xaec47b8101164a 0x12408e82a50e0a 0x47426780470112 0x105434489e0808f))))))) (q (q (q (q (q (q (w 0x280c23781208093 0x53c024877b0e6a 0x133c16f83f31106 0xaec04f80ed009a) (w 0x3bc1f1872a81af 0x280a06bc03f01ae 0x18a4441811d829e 0x35c3f284cf07e6)) (q (w 0xd7c3b9853b09ea 0x142413883410686 0xa94382838d066a 0x9f40808319013e) (w 0xd9404480310176 0x108c53d40d7808e 0xce41998347116e 0x3ec33c412192ee))) (q (q (w 0xa942598a7a8277 0x4f6199834712ee 0x15b40a7c4530829 0xa4c46a87fc8337) (w 0x1e342b6819b082a 0xfc39582710632 0x1564570419b8e0a 0x2aa0d3c705082a)) (q (w 0x54c0cf8223118e 0x66c0d3805d0ef6 0xfc395827d0632 0x4f42118883006a) (w 0x9c41a287730242 0x35c47d83330672 0xc405d8101013e 0x35e02383650112)))) (q (q (q (w 0xce428d84231525 0xc406b83650202 0x154a090c089008e 0x1343bd84cf0d12) (w 0x49410086bb0ffa 0x4c4097873b025a 0x4c633a860701f6 0x98c098822d14e5)) (q (w 0xecc4ed41318632 0x21244a8841d068a 0x4c41318a19140a 0xc405d80d70242) (w 0x224080804706ca 0x2da09ec035013e 0x10a41d987b10192 0x4f402b80350502))) (q (q (w 0x4b409481210262 0xc405d80d711c2 0x27c080804706ca 0xb8a023c08904c6) (w 0x2f401480310752 0x1c0a02bc0470112 0x129c16040bb8f2a 0xa4018800305c6)) (q (w 0x9d419c8047017a 0xc604480570666 0x275a02bc71906b5 0xa40bc82d10376) (w 0x2f604484c30172 0x25f451382130331 0xf6c53a86390caa 0x141428084f10a82))))) (q (q (q (q (w 0xb9404f8ae10d4a 0x3fc2f883610e4a 0xc404480470172 0x130c05e841509a2) (w 0xa439282e30f1a 0xd1c04480470172 0xd9425385670686 0x1c0a05ec03106c2)) (q (w 0x84c412897509da 0x6943868649006a 0x3b4280852512ea 0x209c53d40c980a2) (w 0x1812064c5870192 0x1344064841510c2 0x159c1a1834704ea 0xb6c15e84888193))) (q (q (w 0x98c064878d04f2 0x13fa064c5f10ace 0x209c2e740d7851e 0x130c06441018e56) (w 0x27c05e80b10202 0xd0c1a38089008e 0xd841b284a70ace 0x2c433640bd8062)) (q (w 0x53a064c0310112 0x37c37f866702f2 0x246c17e85f10d9a 0x11c06480b9017a) (w 0x32626180310112 0x4062ea80f50b21 0x4862f080f50b35 0xd9405e888b0191)))) (q (q (q (w 0x1c7a05ec4cf0062 0xcac1f988e11256 0xd9418f893d017a 0x32601a803104c6) (w 0x24f406488f70c51 0xc418f836504c6 0x3261d48035017a 0x682098c0291219)) (q (w 0x2f43d7413d851a 0x26743f1816c829f 0xd84399840111c2 0x1dda0bcc26306ca) (w 0x1ccc05e83210f3e 0x98c0a7836506c2 0x4d20cdc0350062 0x4d63c685f1116e))) (q (q (w 0xa3409a815b0f39 0xbc05c815913de 0xd1c1a1892b0f92 0x1ccc0cd856707e6) (w 0x11c0448263029e 0x2f4018836506c2 0xa343ce41358192 0xfcc0ac815b00ba)) (q (w 0x28c406f8998829f 0x17414688fe8337 0x53e3e4814f02be 0x141a0acc15902bd) (w 0x1542ef800d0c7e 0xbc0ac809b0296 0x1e3445b8a7b006a 0xbc05c8611029e)))))) (q (q (q (q (q (w 0x196c09a80470f92 0x9d405e83f30112 0xd942b38343068e 0xbe064803106c2) (w 0xd94516805d0279 0xc4017892b0192 0x1e0a09ac0bd07e6 0x22409a82c11016)) (q (w 0xd841b2856704ea 0xc4017892b0192 0xafa017c0bd07e6 0x1c7a09ac6a301be) (w 0x121c443413d84f2 0x100402e816d054e 0xc84131817f0e3e 0x2f41b0813d0c52))) (q (q (w 0xd94017832102fe 0x1faa09ec2630062 0x1e0a062c0e1018a 0x3241b280890262) (w 0xc8409e8179017a 0x1e0a017c031005e 0x2241318029133a 0xb8205ec03106c2)) (q (w 0x98c05e890d14b2 0xd4017803106ca 0xc7c3a680cc817b 0x17e2064c03504c6) (w 0x1f6c28d80df09a2 0xa427f803106ca 0xfc2066c089017a 0xbe417682d50986)))) (q (q (q (w 0x2674092812f019a 0xd8404482630052 0xa605e802f0062 0x33617184350341) (w 0x24aa070c6a70cf1 0xbe406686271292 0x1e8417082e3058a 0xd9447080bd0052)) (q (w 0x1d32014c02f0062 0x45412683e70686 0x38205ec03504c6 0x2bf42298585085e) (w 0x1d1420a82fb05f2 0x2e405e8365013e 0x22402380290006 0x2f60188361005e))) (q (q (w 0xc401483650e89 0x66406383e2819b 0x1d3418f83210686 0xd8413180bd019a) (w 0xc05c802f0062 0xd404480470052 0x1ddc04d819a817b 0xf8c06385070bbe)) (q (w 0x22a4190834507e6 0xb84179874d05f2 0x218402e88f70192 0xa400180b9017a) (w 0xc41b08365005e 0xd40448263008e 0xccc19a838c8053 0xc634486fa805f))))) (q (q (q (q (w 0xc05c81070189 0xfbc2464047807e 0xcdc2254089894e 0x2f601a810c8137) (w 0x259a062c2350e7d 0x4ba063c035044e 0x12ba064c0b113fa 0xdf44c340cd8176)) (q (w 0xef404d40e1806a 0xd413d410d84ea 0x4be01a8716824b 0x1ef2098c0350e99) (w 0xd43f8413d806a 0x56601a8722829f 0x1f020afc0350fad 0xd43f6416d806a))) (q (q (w 0x5fe01a880082f3 0x32008c0350021 0xd4003400d806a 0x66601a837c800f) (w 0x1c1a0cdc03510b1 0xd41dd41a5806a 0x74601a8398834f 0x18920f6c03511d9)) (q (w 0xd440141ef806a 0x80e01a898a8403 0x1e7a102c0350e85 0xd44b34207806a) (w 0x92601a8a468437 0x18ca138c035125d 0xd44ff4275806a 0xa4601a88ea84f7)))) (q (q (q (w 0x282152c0350fb9 0xd409f40a1806a 0x8c601a8230827f 0x142a153c0350a95) (w 0xd44e442b1806a 0xaf601a861e856f 0x1ca20c2c0350309 0xd42ff42c1806a)) (q (w 0xb2e01a8a06858b 0x1f52042c0350109 0xd418342cf806a 0xb5601a86ea85a3) (w 0x9da16dc0350875 0xd43354277806a 0x5a601a816885bb 0x21ba0abc03502ad))) (q (q (w 0xd408942e3806a 0x2de01a80b68227 0x28e2126c0350499 0xd452242e9806a) (w 0xbd601a831685db 0x822055c0350155 0xd41e14209806a 0xc0e01a84cc85ef)) (q (w 0x6d2182c0350739 0xd418841b5806a 0xc2601a83c6860f 0x192188c035128d) (w 0xd40e44065806a 0x1b6c26383a6806b 0x30442580c28393 0x25640c543138586)))))))) (q (q (q (q (q (q (q (w 0x4ba0c5c107044e 0x9e43a384750592 0x20c40148af4844f 0xb26450819904f3) (w 0x6ec14f8959018d 0xa7e3c889b4818f 0x6ec3b5852f0461 0x1a0c06f85d8862f)) (q (w 0xad615a813c8643 0x3b2192c30507c1 0x14ac27a824f1036 0xcc6026870c8657) (w 0xa2413c837b02bd 0x1a54262832082bf 0x12ba190c4370c9a 0xb941ed43338256))) (q (q (w 0x15d407885d6866b 0x165219bc0fd0b26 0xcb219cc5db1612 0x1f8409e433d816a) (w 0x1b6c05e85868687 0x17c42e580f501e2 0x129c37d43458d2e 0xeaa1a3c18d0d12)) (q (w 0xdcc1ed43518116 0xd7e1ba83da86a7 0x22ea1b0c9f10ddd 0x5ac06a43658512) (w 0x23c1c281090a42 0x54c16c879882d7 0x133c37a42d9965e 0xc441ca829086cf)))) (q (q (q (w 0x2bdc3f440b7816e 0x42405b43118d6a 0x1bfc263832e816f 0xadc1e283e48213) (w 0x1bd41b2871e856f 0x99e1908266865f 0x14ca1b2c3210d5d 0xc84270436f8642)) (q (w 0xdf619084e486eb 0x2021c1c32109dd 0xc8419d40818642 0x1f6190807c8677) (w 0xc4a000c3210001 0x2c02343138642 0xba617b82e8808f 0x83a0cac4c30329))) (q (q (w 0x11bc16f420f86ae 0x54c02e8735008a 0xfcc37d82bb0d12 0x17451642f7871a) (w 0xc1ab84e30643 0x15fc3b8438f8576 0xbdc19043958e56 0xc7c18185ca8643)) (q (w 0x3c16f8399840e 0xbdc1c787050f72 0x133c26983210576 0xfc30d81d285ef) (w 0x22c0a9821c8643 0x17438483030052 0xbdc1c682bb001e 0x134c17b8ad10b96))))) (q (q (q (q (w 0x4cc0ae4029898a 0x1dc416a8b168267 0xe6210ec0ef08ce 0x3c26282df0e12) (w 0x133c38f805d0576 0xb5602e82bb0f6a 0x4c2128c64704a1 0xb7c3848a0d160a)) (q (w 0xbde007805d0576 0x2594409826d04e9 0x9b602e80ef05ee 0x1e34499802f0755) (w 0xaec02e82df0016 0x11344d9402f85aa 0x4442cc87e90622 0x9f40e4802f12ca))) (q (q (w 0x133c16f82e511ee 0xb54359805d0576 0x2502136c26d0052 0x133c13682f7021e) (w 0x9d64d8896e84db 0x9b40dd80450206 0x131426788f70052 0x9d4022426d8576)) (q (w 0x11bc108804a84eb 0x131401488f704ea 0xb7c267838d07e6 0xaec00182d509c6) (w 0x6c4081421180ba 0x5cc02542118422 0x9d60d288f88097 0x9d425e81f30449)))) (q (q (q (w 0x74c160806f093a 0x102c37b841f006a 0xb7c02581050322 0xb54262800309c6) (w 0x133c15d838d07e6 0x844136800f00ba 0xd3c0fa8250806b 0x69c04c88b70b32)) (q (w 0x9d42e586b3001e 0x9f438489830582 0x9b426284cf05be 0xa44d881410422) (w 0x1140a7814b11ee 0xc16a84e30016 0x17415d8035033a 0x75c15f4003801e))) (q (q (w 0x19243bb80a90f96 0xbc50683ab0632 0xd402281410006 0x1314269838d0422) (w 0x9f416a86b3099e 0x3c02e88f70e12 0x172a001c0290576 0x13140184029816e)) (q (w 0xe2678003005f 0x161c2f880f90db5 0x1054267869c806b 0x26610c83128097) (w 0x12440ec837506c9 0x1e6420a410583f6 0x6460a989ae829f 0x74e1f1820507cd)))))) (q (q (q (q (q (w 0x85c256847d03f5 0x54c02d890883b3 0x1b5413885a283eb 0x171415680fb01e6) (w 0x81633c85eb0d1e 0xa7400b83af0675 0x30c06083d707b6 0x7ec28e84e90a8a)) (q (w 0x84605180f511a2 0xf5c1ed80170625 0x13cc2a280c30e62 0x5e05180f509d2) (w 0xcfc046837509f1 0x30c060801900fe 0x414040407f81ea 0xf6c00d83af0536))) (q (q (w 0x14042a4873107ae 0x7f403f84fb09fa 0x156c28e84e7095e 0x3d40518211002e) (w 0x129c0d4401786f2 0x117c483841480ff 0x3bc530842c8103 0x1fda046c0bf07a2)) (q (w 0x17ac17e8a430396 0x3bc21680ff0bba 0x1054229845f017e 0x2361e880f5011a) (w 0x1dbc4ac80c50991 0x2fe1e880ff01de 0x3062c280f90bd5 0x25643ab82591591)))) (q (q (q (w 0xf4407f80ef01f2 0x2fc0608453082a 0x30422984150316 0x2acc1e880ff017e) (w 0x3061e8872b017f 0x1752062c13b0bd5 0x2e2082c64b01f6 0x2e63b489fd070a)) (q (w 0x4ce0c081330f31 0x1b1a09dc9250829 0x24920d4c69908a2 0x37c58742118506) (w 0x6a606f81a8844b 0x1052128c7d908f5 0x6b4395426d8ef2 0x15f40c541ad835e))) (q (q (w 0x95c0dc81ad1566 0x25920c5c0ef04b2 0xf441c341ad81de 0x4020d7c08d0b16) (w 0x23604681af03c2 0x15da0d7c27b01cd 0x16120f0c5db01e2 0x15e412b81bb08a2)) (q (w 0x78418480ef01e2 0x9c60d681d5061a 0x25a40f9847101d5 0x1d5c12b82550366) (w 0x3bc0d681d504e2 0x2e2075c0ef14c2 0x2f400480b98026 0x11cc0e58b01007e))))) (q (q (q (q (w 0x2360758415011a 0xf8a08bc381022d 0xf541a241ad8686 0x45c07785b5035a) (w 0x236186808d024e 0x75418683c90689 0x29c208bc08d01fe 0x78418481170336)) (q (w 0x105404681d501fe 0x236077830d01d6 0xf9c148859d0909 0x1a5c1c283e3076e) (w 0x3ae1c283e30792 0xe141f1803d0b95 0xf6077808d01d6 0xe141f382f507c5))) (q (q (w 0x23407585a5007a 0x11c096403d81de 0x2ac404640eb8162 0x45e0d2807a81ff) (w 0x2344c284530389 0x3fc0dc841501de 0xf3c077891281ff 0x28fc07f808d121e)) (q (w 0xf431680ff811a 0xa3c2ed4127811a 0x4b6004800f0026 0xf407f896d0b9d) (w 0x2b2407c83ea8337 0x6b60e381c1137a 0x1e003800d01ad 0x1a06bc2850249)))) (q (q (q (w 0x3bc043825b046a 0xd40d6803f0b5e 0x2340cd808f024e 0x21e01e80ff0b9e) (w 0x21cc11c80eb0ef9 0x9c0b740eb8716 0x322013c0d906da 0x3ac0038027008e)) (q (w 0x3bc1c5823910e6 0x66c0478127025a 0xf407f85cf011a 0x11e01e81c8804f) (w 0x734038858f09bd 0x3bc12a8257046a 0x21c0cd8095024e 0x173c023818b004e))) (q (q (w 0x23401e80ff006a 0xd608680e6804f 0x3bc01b802d00e5 0xb41f3872a805b) (w 0x3bc030802701de 0xd4305402d804e 0x3bc01b8073000a 0x1cac2338009025e)) (q (w 0xd6013802d070a 0x2c5a01ec1050cad 0xb401a842d035e 0xb6004802701de) (w 0x1dc41c2829107c5 0x9c07783370e56 0xd601682a90012 0x10b4023c0bd162d))))))) (q (q (q (q (q (q (w 0x240138035006e 0xdec1838344806b 0x2c5c19b830d0406 0xb4004802701de) (w 0x6840b38184806f 0x26c1b44061833e 0x2541f183b70522 0x2c40698009000a)) (q (w 0xd40778037070a 0x1c404e83e280e3 0x2c41c283c101a6 0xd400280ef006e) (w 0xdc0138362806f 0x9cc4038125021a 0x2c40698095000a 0x119c216803501de))) (q (q (w 0xd60048027006e 0xb400481a506c5 0xb60138037006a 0x213401ac50f0db5) (w 0xde013846701de 0x28ac01b83b71101 0x1c610981f8806f 0xd12039c0ef07cd)) (q (w 0x9c58b830d153a 0x21e180800f027a 0x21c10180ef1119 0x21e0138077001e) (w 0x119203bc02700ed 0x80c09e82d10ece 0xb401380ef06ae 0xe144fe408d8602)))) (q (q (q (w 0x236013808d0672 0x23401680b90179 0x26e203bc08700ee 0x3bc056852102d6) (w 0x17ea043c385005a 0x5627f801501ee 0xdc35880f714f1 0xf8a046c02700ee)) (q (w 0xe14077808d08e2 0x9c03b83370ee2 0x1de01380371512 0x151a046c027006a) (w 0x9c1ee84570986 0x31203bc08d00ee 0x9c13c814d089e 0x22624a8088811b))) (q (q (w 0xbf4097808d09d5 0xf434d82ab05e2 0xdc013842d0e56 0xa44461403d80ee) (w 0x21c00a800f0262 0xbec17983370ee2 0x9c0778077007a 0x2c64395403d805a)) (q (w 0x1de01380ef066e 0xd2039c03d00e5 0x16c20a408d83de 0x11dc4e084268137) (w 0x81420a81bd00b6 0xf403b844f08ba 0x2760138073029a 0xec4d68065026d))))) (q (q (q (q (w 0x1cc233809d04de 0x1dc016802701de 0x22540a64065807a 0x2760328385004e) (w 0x27402d82b101cd 0x119c01e807701de 0x1960138065070a 0x1942168339008d)) (q (w 0x11e01e802700ee 0xce418682b70689 0x9c0778065885a 0x3bc58c4077807a) (w 0x53203bc077007a 0x1dc01383dd08b6 0xec0464047808e 0x119c21680ef135a))) (q (q (w 0x4201dc2ab0e56 0xdfc06a89bb0466 0x1de1c580ad011e 0x298c03b803b026d) (w 0xb42d681ef0a5a 0xe2c155872b08ce 0x9c07781cf085a 0x116c1ee403b8896)) (q (w 0x3bc0e7814d0076 0x119c01b80e7004e 0x9c077803d039e 0x15bc046403b808e) (w 0x119c1ab86810896 0xec0138073006e 0xde013807306c6 0xd8a01dc1bd0829)))) (q (q (q (w 0x119c1558389011a 0x1940138037070a 0xde01380ef007a 0xce458b80bd066d) (w 0x151c02a8688807b 0x3bc4ea813709a2 0x119c2168037005a 0x45a023c0270e56)) (q (w 0x7a40598229050e 0x3bc01b898501ce 0x2c155872b0072 0x10b42338985001a) (w 0x2e02380ef004e 0x5f420a84590a8d 0x9c01b800b02ee 0x3440b380a08017))) (q (q (w 0x261407180110072 0x2c09b80ad011e 0x119c216802d01de 0x11c01382ab0e56) (w 0xdfc10183e68017 0xe141ab868101de 0xd5c34082bd0c0a 0xe60058385005a)) (q (w 0x1dc400a808707cd 0x9c07783850072 0x9c01e800b005a 0x3c05e402d8016) (w 0x1f0a005c00b005a 0x161a013c037004e 0x172c2f880f70016 0x131c01b400b804e)))))) (q (q (q (q (q (w 0x78c02f400b8016 0xb604986de804f 0xb201bc3d10a8d 0xb601b890f159e) (w 0x1ec16082a50d41 0x6fc44780950196 0x1a34016822f0dbe 0xb601b890f01de)) (q (w 0xb42d080f50bd1 0x160c07c85e8805b 0x2b5a016c5c3005a 0xde36285e90e5e) (w 0xf4c170827d0805 0x74041403985ca 0x100c4ab83db0532 0x151429c895f0152))) (q (q (w 0xf60eb85310a3a 0x1474172854506bd 0x3a4163819c808f 0x58c3b540558376) (w 0xa34145828902ba 0xfc0dd819f033a 0xde33b803680cb 0x1052039c1d703fd)) (q (w 0xb943ba40778362 0x240c2fb801680f7 0xc7415c80df07ea 0xd7c161803c8107) (w 0x289c28e8545041e 0x180c35f86390caa 0x5c2ea403d8106 0x20e31785f70cb2)))) (q (q (q (w 0x262043c2190885 0x30c0fe83d70032 0x14d427e851f0a82 0x6652585110a76) (w 0x62046c4c30529 0xa7c48240198432 0x7641ad4093880a 0x25638984f10a6e)) (q (w 0x26627484f300f9 0x13d427e821500f9 0x18bc32585f70cb2 0x29446080df0a76) (w 0x289c04c851c80fb 0x19bc31c8655042a 0x29403e86030d7e 0x2661be814480fb))) (q (q (w 0x1be204ec6a90829 0x2861498373089a 0x252a052c0df0ce5 0x1c7449a40ad81be) (w 0x1ca058c413095e 0x13d407640738152 0x1e00880068167 0x225a05cc0611249)) (q (w 0xfdc37140bd964e 0x54c10880b88187 0x3cc153859a8173 0x31633786850b76) (w 0x37c064c7d90cbd 0x27c40f540cb88ae 0x3460a98a210dde 0x2c3a062c0c50d35))))) (q (q (q (q (w 0x32e16980cb1296 0x84c25740d39582 0x14d40f7855501a2 0x1c1417583590b62) (w 0x213c13e846b0826 0x54c59787351256 0x193c332865f0d12 0x11bc38a40d587e6)) (q (w 0x54c3bd82e30f32 0x130c06f80d481b3 0x1dd42d340d581a6 0x13410980cf0ea2) (w 0x9f406c870501a2 0x1cd4033892b08d6 0xfcc0c68153165e 0xbe41928371060a))) (q (q (w 0x19c3448ad680cf 0x35424184250986 0x29fa033c0cb01a6 0x4bc2c840d1854e) (w 0x247430780a305de 0x9e4144815b06e2 0x35631786650c9e 0xb94209846d049d)) (q (w 0x25402b82b90a4e 0x2a4332865705d6 0x3442c840578e0a 0xbe4192837100fa) (w 0x354382831d00ae 0x193c325862f0856 0x130c1f9806701a6 0xddc06f866701be)))) (q (q (q (w 0x19e091892a80af 0x1f64f482fd030d 0x15b40d183310f31 0x15c33340d195b6) (w 0x27c108405781be 0x97c597807c81a7 0x2cbc34440d584ca 0xa2426183f30d8a)) (q (w 0x77c33180d081c7 0x6c41b080110426 0xb5c02e8adb0a36 0x1cd4235884f01b2) (w 0x9c1f987ff165e 0x9e07181530986 0x9c26186890d89 0x32c02b86990cde))) (q (q (w 0x9e02b86cd06ee 0x36602b80ad0ca9 0x221c1b881410161 0xcca058c2791256) (w 0x19cc54f83530536 0x1b2c10b86030d7a 0xa9c2fa859a81c7 0x15142aa80e305f2)) (q (w 0x16ec298851d0a2e 0x3641f980b10e0a 0x1a6434284610802 0x19bc36582170196) (w 0x1954013863903ae 0x15c366837700ae 0xf7415385b6804f 0x1a9202bc1470cfe))))))))) (q (q (q (q (q (q (q (q (w 0xbf44f480ef084a 0x3ec1ca80cb00ae 0x44c55e40d9804e 0x31407980d90f26) (w 0x15c1ca82fd13d2 0x9e55380270196 0x21ec02bc6d30d99 0x9e41754027804e)) (q (w 0x1f6415f40c586e2 0xdcc13c87048197 0x38e23180d986e2 0x39e13c82890569) (w 0x2c92074c0b90829 0x1e6405c81b5130a 0x2e602d8153033e 0x1052075c4c50ccd))) (q (q (w 0x2a404a40f3823a 0x3fe2678026812b 0xe52011c0230069 0x9a01ac0ef149e) (w 0x2cbc20a41059456 0x44e2628026821b 0x3fc01384c5163d 0x49e089867c822f)) (q (w 0x48a096c61d004d 0x22bc001892b067a 0x23c410b80b08247 0x54c1b08a72825f) (w 0xc109802f0263 0x4f61f980d5115e 0x172c04f81a706a1 0x104c066855d0656)))) (q (q (q (w 0x54c26282d90502 0x48c0018b2f0e6a 0x4f401783f301aa 0x474314402f8c3a) (w 0xbe1f9802f019b 0xd4a08ec0eb004d 0x150c02681dd0072 0x75c054809512be)) (q (w 0x9c017879a8073 0x44c07f8117025a 0xdcc01c8648812b 0x1c1408980950db6) (w 0xfcc096811d025e 0x9c07f8117005e 0x3bc01180e4805f 0x1d6c09b842d011e))) (q (q (w 0x119c001872b05fa 0x19140178117004e 0x3fc017854701f6 0xe340134023824e) (w 0x16d450640238046 0xbe01a86e1076e 0x34201ac6910b85 0x84c067824301a6)) (q (w 0x22bc00181530262 0x1ec41f981230ffe 0x3fc3708a0d07ca 0xbe401380d50226) (w 0x3fc01881170046 0xc6089867d0226 0xc407f83f30199 0x3dc52d83e48063))))) (q (q (q (q (w 0x3bc2628059076e 0x8c01884c50cfa 0x9c1c68117004e 0x1c0c3f785a88063) (w 0x191c21981fb0a2e 0x4740eb8105054e 0x28343d8837111e2 0x9c17c84830dc2)) (q (w 0x45c169802301fe 0x44c45e80310226 0x49c013838d01fe 0x131401788bc8063) (w 0x9c07f80230062 0x2dc47783368047 0x8c35d402781de 0x130c2678a768047))) (q (q (w 0x37c2628998805f 0xddc53b40319462 0x16602f84148073 0x12ea02fc1e50411) (w 0x492047c4970466 0xfcc39a40958932 0xe0c1b740cd8986 0x10e4534813e819f)) (q (w 0x34e11585ec81a3 0x7fc06e811f0131 0x6e4488821a8133 0x35608882590eae) (w 0xdac1b6831f01ad 0x2660eb809881af 0x19a072c03f11e5 0x4540e940678252)))) (q (q (q (w 0x3ee01f88f081ef 0x2ca07fc03f1205 0x144a059c549009a 0xa6400f82c304ce) (w 0xd741ed83d70636 0x28200fc7fd0186 0x1164344801f0ed6 0x133c1e88705006e)) (q (w 0x13c429b854100e6 0x141428082130e26 0x2a4200889712be 0x28607281d70e0a) (w 0x1b641d684a11059 0x13142e4813906e2 0xd4c1ed83d9064e 0xb9410385450302))) (q (q (w 0x6ec159851d033a 0x249c0a082af00e6 0x1a2422686f10f32 0xc01f83f3006e) (w 0x134267817107a2 0x28638280e50142 0x422061cabb0df1 0x9343d880c3089a)) (q (w 0xa041ae8a0d06e2 0x5041c9827d04be 0x1414278853700e6 0x75c054889712be) (w 0x2840e4870501f6 0x12417c80348187 0x56201ac6290d12 0x9f417082f305f2)))))) (q (q (q (q (q (w 0x1cc28e853906ba 0xc01a87990282 0x7241f980fb0152 0x30c0508705009a) (w 0x74c087830e806b 0x5c401a837101ee 0x2840e480c3009a 0x3ac1c684cf0e0a)) (q (w 0xcb43b48066806b 0xcd40e440498006 0x3b4026815f047a 0x9e41b884f30a8a) (w 0x147424981fe8143 0x1314024809f0142 0x5040b2816902aa 0xcbc495888702b6))) (q (q (w 0xd413c88f107e6 0xd61c684cf007e 0x50c14c82c3019d 0x1cc1ae83db03ba) (w 0xc6c27885370a82 0x225c3fe85050a02 0x1ca024c3730152 0x13c429b8541003e)) (q (w 0x225c28285010e26 0x151408d401f8152 0x37404c80010a3a 0x7459981fe8003) (w 0x133c58f401b8036 0x240200ec035098a 0x180c0004035807e 0xb4c00f80df0036)))) (q (q (q (w 0x114c05281d70152 0xf443828035158a 0x177c05683f28003 0x32c00e84010002) (w 0x6e00e80fe8003 0x2bfa00fc453158d 0x1afc2cd801904fa 0x2a454d80df0c06)) (q (w 0xddc25388bc8033 0xf2000c001006b 0xdcc063859b0432 0xfc54d8a7b01be) (w 0x97201ec0a907a2 0xbf429c82e104fa 0x1440ff857b0a3a 0x1b2c024804d031e))) (q (q (w 0x2a406f86030d7e 0xf420a80a503ae 0x407f83d1007e 0xaca01ec705003a) (w 0x130c32f86890376 0x1342a083db05ca 0xc7446087fd0a6a 0xf432a80c50cce)) (q (w 0xfc38280ff0152 0xf600083d1003a 0x152428f807104a5 0x183c0a082e507b6) (w 0xdc41f9815b1256 0x2b401f827911e2 0x7401f88f103ae 0xe8201ec03d0002))))) (q (q (q (q (w 0x1da41a08207044e 0x12613c87890ff2 0x14601e86890191 0x31c2c88219002d) (w 0x199432a80510b62 0x23c401e86590bee 0x5e000801d007e 0xf634484a7006d)) (q (w 0x24c00c4051802e 0xfc53d80c700a6 0x129c1bb81bb003a 0x2ec000801700a2) (w 0x5c1e8801b06ee 0x21c04140198e0a 0x197c34480c70b22 0x199432a85b1094e))) (q (q (w 0x400e803f0032 0x2cc0324019802e 0x27c30782e507b6 0xf40dd84a70092) (w 0x5c00c827906e2 0x61e8801d0002 0x400bc0ad0449 0x60008251003a)) (q (w 0x1f6400e80ad0215 0x1f4a00cc01d0216 0x6e17c82a7021e 0x12600e80df00ad) (w 0x95a028c0b714f5 0x199c08783c9088e 0x164428a8a7b091e 0x195c073870500a2)))) (q (q (q (w 0x12432786650caa 0x7400080fb026a 0x120c21286cc8093 0x29ec35280df021e) (w 0x12400e800105a6 0x195c25c820a80a3 0x1240dd80510c9e 0x12600c8001003a)) (q (w 0x2be43e74051806a 0x294c56d8475080e 0x6ec25381c905f2 0x7400c804900a2) (w 0x7400b40018002 0x600082510002 0x5e26784c51179 0x5c0568019826a))) (q (q (w 0x6600c84c30cce 0xfc1f980551389 0x1204366401d8306 0x2b84281854f0c92) (w 0x1c1416d80850b32 0x1265218183007e 0x199a028cb3b0591 0x218c1f480510092)) (q (w 0x7418b84cf082a 0x2cec20b8183007e 0x7600080190c1a 0x117c000871b0031) (w 0x18a024c01d082a 0x5540cc80d700d6 0xa5c3b788f504d2 0x8e411883f3059a))))))) (q (q (q (q (q (q (w 0x1dac26781bb04d6 0x2cec0c1803f0092 0x12600e80010032 0x2bb420a831709a9) (w 0x640c1801d0092 0x50405e401d8002 0x23d44e98649009a 0x84c1188997052e)) (q (w 0xf43b581bb062e 0x7401f80510e0a 0xf600080190306 0x2c7a024c07f0829) (w 0x60c01e8049062e 0x6000801d0032 0x6620a8ad1003d 0x67c0a5827f0595))) (q (q (w 0x4840dc805b0872 0x7607786bd017e 0x96400381b90435 0x1e077875712b2) (w 0x7636480df0039 0x195c08080d5017d 0x5c00c8001003a 0x294417d8276803b)) (q (w 0x804014401f80b6 0x16c2014c685160e 0x15cc0788591016e 0x37c014403d8c9e) (w 0x6400f803d002e 0x5e000801d01de 0x6600b81a906ce 0x16c412c895903e1)))) (q (q (q (w 0x7607780f10b22 0x5e00b80190dad 0x66344802d0c45 0x48200fc001099e) (w 0x37c35286c104fe 0x72c26b843d01de 0x400b8019096a 0x3043524029803e)) (q (w 0x2ba2016c01f0002 0x117c00f802d0052 0x40778907082a 0x2934333401f802e) (w 0x6422f865105fa 0x1c2b984150396 0x195c2d8810101f2 0x1e00b8001003e))) (q (q (w 0x120c42f8a0d07c9 0x131416984cf05f2 0x29f200fc92301de 0x7c57480ef084a) (w 0x407780810906 0x82a00fc007002e 0x193c077803d0396 0x83418585728053)) (q (w 0x117c20a81bb003a 0x7c32780290ca2 0x40778017000e 0x1c2a003c71f0003) (w 0x133c0034017899e 0x1c00ec4c314ee 0x7e3938754800f 0x38412040298146))))) (q (q (q (q (w 0x52418f8139136a 0xbbc1038181000a 0xacc0ce819f0266 0x6ec3828029009a) (w 0xc34581d7007e 0x167c06f89990ac2 0xe00085c1018e 0x167c05181d7003d)) (q (w 0x11c04c4005818e 0x634026804f0566 0x167c00180050146 0x17042b08581018e) (w 0x1c0dd803708aa 0x148a001c001007e 0xe0018001007e 0x406f838d1331))) (q (q (w 0x16c15940038006 0x6ec2b0800585fa 0x1c0018001007e 0xa8a001c0370d12) (w 0x7e000875f018e 0xe00184cf0159 0x5e20a845d002d 0x1a001c0030391)) (q (w 0x6400180ef120e 0x1400f40198006 0x3d401f81bb017e 0x1c00c8001002e) (w 0x28c2001c1c90006 0xc3ec80030002 0x43c2128a768007 0xc169848314f6)))) (q (q (q (w 0x247a00bc4cf003a 0x1b0a00cc0170002 0x133c00c800101be 0x65c11b4017802e) (w 0x6ec56d8a530566 0xbe400b8001007e 0x4003804b0006 0x6600080170ac2)) (q (w 0x43c17483090035 0xc00b80010ac2 0x6453d80070032 0x16d41db83aa8003) (w 0x98413180df0d0a 0x600180010c9e 0x241c344400393e6 0x400180370eee))) (q (q (w 0xc0008776800f 0xc00087ae802f 0x1c1457d87968033 0xddc0a083f30162) (w 0x1a243bf81bb120a 0x1c083858b0432 0x175400c8003006e 0x5c0208001166e)) (q (w 0x42f880010b56 0xbe416d82ec8007 0x5e0bd8414800f 0x105200cc1750829) (w 0x54c20a401b836e 0x7e02e8414803b 0x1052014c1730829 0x263c20a402d8ada)))))) (q (q (q (q (q (w 0xf64c18414806f 0x1052022c0450829 0x1cd420a40478ef6 0x12e0c68a368093) (w 0x1052027c6e50829 0x2b6c20a40538446 0x15e410841480ab 0x105202dc4190829)) (q (w 0xb1420a405d9216 0x1962fe841480c7 0x1052035c18d02c1 0x634245407190da) (w 0x20e05584148103 0x1052042c2470829 0x65420a40878996 0x26608184148127))) (q (q (w 0x1052050c46b0829 0x87420a40a38642 0x2ae0fa8414814b 0x1052056c1910829) (w 0x33420a406180c2 0x1f60c6807c8163 0x1052002c0050829 0x34c20a40b381a2)) (q (w 0x2ee0988414816f 0x12f205cc0b90829 0x174a04ac41d012a 0x6000803f0006) (w 0xe000802313e5 0xfe1b9807b06a5 0x9a03dc4c315d5 0x12013c0ef0492)))) (q (q (q (w 0x2c00340058076 0x1e169848301de 0x3f4185805b073d 0x7f201dc00b01de) (w 0x25425f405b8e9e 0x8cc0ab409583a2 0x2cec0e88a8b0476 0x9e01380a4817b)) (q (w 0x4c130803d0029 0x260138009001e 0x3e00080230be1 0xb9a00ac07b0e3d) (w 0x1ec45e802780f6 0x29603d8ae6807b 0x2fe00080230bad 0xf6c25782990255))) (q (q (w 0x14e42a2855504ba 0x50403a851d0a2e 0xf402084610c86 0x17a422a85cd07be) (w 0xfcc09786b301b2 0x7dc54385ef017e 0x1ec3bf87af098a 0x184203ac0010046)) (q (w 0xfc13e82e5087e 0x14d42a2825d07b6 0x68c12785250a52 0x1439584c500ea) (w 0x1ebc09780d90d66 0x178c1ef85ef0efe 0x2fc000802303ee 0x2a1c03d83f3007a))))) (q (q (q (q (w 0x166426087ee807f 0x1dd421f81790b16 0xbe4097832506e2 0xf405f877f0f5e) (w 0xfc543807b07e6 0x176c2f781f707be 0x1dfa03ac0010046 0x176c03a80ef084a)) (q (w 0x1ec01e80010046 0x268201fc377007e 0xfc000802300f6 0x2540cc834a807f) (w 0x20421f881902c6 0x105c205806b0096 0x24d410988108097 0x102c0ab81410936))) (q (q (w 0x105c02083f300ae 0x174403d803080af 0xc601e803f0082 0x1644053805b1495) (w 0x2cd42cd405b8cae 0x16c02b840f0a3a 0x233421f81990d66 0x84c11984c5059e)) (q (w 0x208c40883710542 0x50413e81570936 0x102c025840900ba 0x10403d81f707e6) (w 0xfc20b8461144a 0x12e0188377007a 0xbfc0b680bd047d 0x12c0188a25082e)))) (q (q (q (w 0x10423081f70002 0x199c018c03f007a 0x106018800e807f 0x12e03d80310dd9) (w 0xe202bc07710cd 0xa9c3b84039871a 0x1a7c2b1403b8076 0x14e41ae83711046)) (q (w 0x50405480730a3a 0xfcc204827d128a 0x22fc16f405b882e 0x17620b87e7113e) (w 0x1acc01f805b0be1 0x289443482dd00a2 0x12c02083f308c2 0x172c03d803d0062))) (q (q (w 0x23c4e5403f8062 0x17c04e861302ae 0x224a02dc4170312 0xe441a685cb0002) (w 0x16c10385690692 0x7dc0288005007e 0x104512807b0062 0x2c7c025803d08c2)) (q (w 0x1ec0ed803100f6 0x24409440058062 0x274042801f02ae 0xf841cb880f1662) (w 0x5fc1f2844500d2 0x251420b889f14a6 0xc400282f900ba 0x104025803d03ee)))))))) (q (q (q (q (q (q (w 0x25141f9834700f6 0xc40fb82f900ba 0xf4025804100f6 0x1ec0188b1f000a) (w 0x4ec0578064800b 0x178c0718213102e 0x17ac2f785db0bae 0x401180050ba6)) (q (w 0x3cc2e940318d76 0x8c002803107e6 0x1dda018c6bb0002 0x40118031094e) (w 0xfe04c80628063 0x2ae2020c01f0c09 0x70a025c377071a 0x88405d4051800a))) (q (q (w 0x11c3c28017030a 0x5e00e8781016e 0x27c2e3808b0ff1 0x17542b981ab0e1a) (w 0x2d443f405b8cc2 0x1c449580671276 0x17600e8781004a 0x64c0d186530e19)) (q (w 0x7402080110032 0x133c2f8804d00f2 0x88402d805d0e0a 0x7c05d8213045a) (w 0x9400b804d0136 0x743c080b700f2 0x9c018801500a2 0x1bc1c880da802f)))) (q (q (q (w 0xb04116809700da 0x1c5459281850146 0x11c0a787850052 0x24ac3c080b701d2) (w 0x22f200cc01d07e6 0x5e01a8027002e 0x4dc04d87ab0165 0x13c019872b085a)) (q (w 0x16bc0058001004f 0xa638f8005002e 0x26c059821f00c9 0x1e04019872b085a) (w 0x2e42334031803a 0xc400580ef0e56 0xce00080050b5e 0x3a00bc0170052))) (q (q (w 0xfcc079400f86ee 0x14400080230056 0xf9a014c07b002a 0x8b425b81ed0232) (w 0x26c00f82d70176 0xfcc00c810d0092 0x16400e87810002 0xa4010805100f6)) (q (w 0x560258015002e 0x14c0068077007d 0xca4044400d802a 0x15c04e8010802f) (w 0x4c0f38017040e 0x46253838d0c42 0x1dd41ea87ab0d71 0x1540508093006e))))) (q (q (q (q (w 0x24ac3c08079002a 0x8c2f7801d109e 0x14408682d70002 0x13fc10985f10d76) (w 0x1643c0814f0176 0x14400e800307e6 0x4e00080230d76 0x5e022846f0059)) (q (w 0x124495884f0026 0x7400a800307e6 0x14ba009c0510d76 0x25140ab83f300ee) (w 0x4c05680b70033 0x14435d801d002a 0x622007c00f0027 0x28a4136806105ae))) (q (q (w 0x3c20b80ad128a 0x1aec00e80130106 0xc2007c01500a2 0x1e0403c80ab0076) (w 0xc541f24013803a 0x53c16b8033003f 0x434024884f002e 0x1aec00e801307e6)) (q (w 0x3bc00a80010046 0x1400785af0016 0x2c00380268027 0x53422a8546800f) (w 0x5400080070012 0x1400785af0026 0x740568018800f 0x5400980b7000e)))) (q (q (q (w 0x1e002800f0b5e 0xcc17c86e1003d 0x8c4df837701de 0x3c35d80070002) (w 0x4409b400b802a 0x188400680090066 0x2c01284a7071a 0x5400785af000e)) (q (w 0x2682003c0050002 0x401180070006 0x2605280068007 0xbc005c69d000d) (w 0x62419184de801b 0x251440e82cb0882 0x215416784c307e6 0xb4c0218875098a))) (q (q (w 0x34569800f882e 0x144004800700fa 0x3c53b80010006 0x4028800700fa) (w 0xe40018009001a 0x2e00589f3001b 0xac03e800f0be1 0xc000800d0016)) (q (w 0xe004800700a2 0x8c00189f30efd 0x2342b040018002 0x21c1fc40078006) (w 0x1405888f08013 0xfca005c03d082e 0x2b400e80b70012 0x1400586490092)))))) (q (q (w 0x2d14004c03d082e 0x299c00080070006 0x1c00080030012 0x23c405681568013) (w 0xf400280770036 0xa5c00e81928017 0x5441aa83ed11ca 0x141bb800b0fce)) (q (w 0x1fc01e84170006 0x1c00080030012 0x2001c2450003 0xc1254001898e) (w 0x86e70c2a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h95 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2480456 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1369,Z2594,Z3996⟩,⟨(R u13 (R u1 Z423 1) 13),Z1778,(R (R Z2938 u59 59) u61 61),Z4082⟩,⟨Z796,Z2052,Z3460,(R Z4166 u62 62)⟩,⟨Z1074,Z2254,Z3912,Z1074⟩⟩,⟨⟨(R u65 Z115 65),Z1424,Z2690,Z4024⟩,⟨Z513,(R u98 Z1827 98),Z3013,Z4109⟩,⟨(R u18 (R u1 Z838 1) 18),Z2093,Z3601,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2275,Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),Z1444,Z2794,Z4045⟩,⟨Z588,Z1903,(R u127 (R u125 Z3151 125) 127),Z4126⟩,⟨Z917,(R u98 Z2145 98),Z3758,Z917⟩,⟨Z1223,Z2367,(R Z3955 u14 14),Z1223⟩⟩,⟨⟨(R Z347 u79 79),(R u98 (R u65 Z1692 65) 98),Z2859,Z4061⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R (R Z2009 u111 111) u119 119),Z3317,Z4146⟩,⟨(R u82 Z997 82),Z2200,Z3868,(R u82 Z997 82)⟩,⟨Z1265,(R (R Z2482 u111 111) u128 128),(R Z3971 u79 79),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z4004⟩,⟨(R u65 Z447 65),Z1789,(R u125 Z2956 125),Z4090⟩,⟨Z816,Z2056,Z3467,Z816⟩,⟨(R u82 Z1115 82),Z2258,(R Z3918 u14 14),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1428,Z2699,Z4029⟩,⟨Z531,(R u98 Z1838 98),(R (R Z3092 u59 59) u64 64),(R Z4113 u62 62)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2100,Z3618,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R u125 Z2319 125),(R Z3939 u62 62),Z1192⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2804,(R Z4049 u62 62)⟩,⟨Z598,(R u98 Z1937 98),(R u127 (R u125 Z3161 125) 127),Z4130⟩,⟨Z949,(R u98 Z2154 98),Z3764,Z949⟩,⟨Z1227,Z2371,(R Z3959 u14 14),Z1227⟩⟩,⟨⟨Z387,(R u98 Z1730 98),Z2897,Z4066⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z2020,Z3321,(R Z4152 u62 62)⟩,⟨(R u82 Z1009 82),(R Z2218 u111 111),(R Z3896 u14 14),(R u82 Z1009 82)⟩,⟨Z1285,Z2488,(R Z3976 u79 79),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z4012⟩,⟨Z491,Z1793,Z2968,Z4098⟩,⟨Z820,Z2060,Z3500,Z820⟩,⟨Z1156,Z2265,Z3924,Z1156⟩⟩,⟨⟨(R u65 Z129 65),Z1433,(R u125 Z2744 125),Z4035⟩,⟨Z547,Z1852,Z3111,Z4118⟩,⟨(R u82 Z903 82),Z2109,Z3639,(R u82 Z903 82)⟩,⟨Z1212,Z2356,(R Z3945 u14 14),Z1212⟩⟩,⟨⟨Z308,Z1649,(R u63 (R u55 Z2814 55) 63),Z4053⟩,⟨Z612,(R Z1955 u70 70),(R u127 (R u125 Z3165 125) 127),Z4135⟩,⟨Z960,(R u98 Z2161 98),Z3840,Z960⟩,⟨Z1233,Z2435,(R Z3963 u79 79),Z1233⟩⟩,⟨⟨(R Z400 u70 70),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z4070⟩,⟨Z782,Z2041,Z3333,Z4156⟩,⟨Z1051,Z2223,Z3901,Z1051⟩,⟨(R u82 Z1323 82),Z2538,(R (R Z3980 u62 62) u79 79),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,Z2679,Z4018⟩,⟨Z504,(R u34 Z1800 34),Z3003,Z4104⟩,⟨(R Z824 u79 79),Z2064,Z3574,(R Z824 u79 79)⟩,⟨(R Z1176 u95 95),Z2269,Z3929,(R Z1176 u95 95)⟩⟩,⟨⟨Z184,Z1439,Z2781,Z4040⟩,⟨(R Z559 u79 79),Z1892,(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨(R u82 Z910 82),Z2116,Z3722,(R u82 Z910 82)⟩,⟨Z1216,Z2361,(R Z3950 u14 14),Z1216⟩⟩,⟨⟨Z333,(R (R Z1657 u95 95) u128 128),(R u63 (R u55 Z2821 55) 63),Z4057⟩,⟨Z616,Z1997,(R u125 Z3209 125),Z4139⟩,⟨Z964,(R (R Z2191 u47 47) u59 59),Z3861,Z964⟩,⟨Z1251,(R (R Z2459 u47 47) u64 64),(R Z3967 u79 79),Z1251⟩⟩,⟨⟨Z404,(R u98 Z1742 98),(R Z2911 u128 128),Z4075⟩,⟨Z786,Z2045,Z3412,Z4160⟩,⟨Z1064,Z2242,Z3906,Z1064⟩,⟨(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3986,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,Z2623,Z3997⟩,⟨(R u13 (R u1 Z424 1) 13),Z1779,(R u125 Z2945 125),Z4083⟩,⟨Z797,Z2053,Z3462,(R Z4167 u62 62)⟩,⟨Z1075,Z2255,Z3913,Z1075⟩⟩,⟨⟨(R u65 Z116 65),Z1425,Z2691,Z4025⟩,⟨Z518,(R u98 Z1828 98),Z3015,Z4110⟩,⟨(R u82 (R u65 Z859 65) 82),Z2094,Z3613,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R (R Z2297 u47 47) u61 61),Z3936,Z1182⟩⟩,⟨⟨(R Z191 u66 66),Z1446,Z2795,Z4046⟩,⟨Z590,(R u34 Z1916 34),(R u127 (R u125 Z3152 125) 127),Z4127⟩,⟨Z934,(R u98 Z2148 98),Z3760,Z934⟩,⟨Z1224,Z2368,(R Z3956 u14 14),Z1224⟩⟩,⟨⟨(R Z348 u79 79),(R u98 (R u65 Z1694 65) 98),(R u55 Z2865 55),Z4062⟩,⟨(R (R Z719 u70 70) u77 77),(R (R Z2010 u111 111) u119 119),Z3318,Z4149⟩,⟨(R u82 Z998 82),Z2205,Z3875,(R u82 Z998 82)⟩,⟨Z1273,(R (R Z2484 u111 111) u128 128),(R Z3972 u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4006⟩,⟨(R u65 Z452 65),Z1790,Z2958,Z4092⟩,⟨Z817,Z2057,Z3488,Z817⟩,⟨(R (R Z1126 u70 70) u94 94),Z2259,(R Z3919 u79 79),(R (R Z1126 u70 70) u94 94)⟩⟩,⟨⟨(R u65 Z126 65),Z1429,(R u125 Z2731 125),Z4030⟩,⟨Z541,(R u98 Z1839 98),(R (R Z3093 u59 59) u64 64),Z4114⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2102,Z3619,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1202,(R (R Z2324 u77 77) u111 111),(R (R Z3940 u14 14) u79 79),Z1202⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2805,Z4050⟩,⟨Z605,(R u98 Z1942 98),(R u127 (R u125 Z3162 125) 127),Z4131⟩,⟨Z950,(R u98 Z2157 98),Z3794,Z950⟩,⟨Z1228,Z2374,(R (R Z3960 u14 14) u62 62),Z1228⟩⟩,⟨⟨Z388,(R u98 Z1731 98),Z2898,Z4067⟩,⟨(R (R Z723 u70 70) u94 94),Z2031,Z3322,Z4153⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),(R Z3897 u79 79),(R u82 Z1010 82)⟩,⟨Z1286,Z2499,(R Z3977 u79 79),Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1394,Z2647,Z4014⟩,⟨Z497,Z1794,Z2992,Z4100⟩,⟨Z821,Z2061,Z3505,Z821⟩,⟨Z1158,Z2266,Z3925,Z1158⟩⟩,⟨⟨(R u65 Z130 65),Z1436,Z2745,Z4037⟩,⟨Z548,Z1880,Z3112,Z4119⟩,⟨(R u82 Z906 82),Z2112,Z3641,(R u82 Z906 82)⟩,⟨Z1213,Z2357,(R Z3946 u14 14),Z1213⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 (R u55 Z2815 55) 63),Z4054⟩,⟨Z613,Z1958,(R u127 (R u125 Z3166 125) 127),Z4136⟩,⟨Z961,(R u98 Z2163 98),Z3854,Z961⟩,⟨Z1234,Z2446,(R Z3964 u79 79),Z1234⟩⟩,⟨⟨(R Z401 u70 70),(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z4072⟩,⟨Z783,Z2042,Z3337,(R Z4157 u62 62)⟩,⟨Z1052,Z2229,Z3902,Z1052⟩,⟨(R u82 Z1328 82),Z2539,Z3982,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1413,Z2680,Z4019⟩,⟨(R Z509 u66 66),(R u34 Z1811 34),Z3004,Z4105⟩,⟨(R Z825 u79 79),Z2067,Z3575,(R Z825 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2270,Z3930,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z185,Z1440,Z2782,Z4041⟩,⟨(R Z560 u79 79),Z1893,(R (R Z3119 u123 123) u128 128),(R Z4123 u62 62)⟩,⟨(R u82 Z912 82),(R u34 Z2122 34),Z3724,(R u82 Z912 82)⟩,⟨Z1217,Z2362,(R Z3951 u14 14),Z1217⟩⟩,⟨⟨Z336,(R (R Z1658 u94 94) u128 128),(R u63 (R u55 Z2823 55) 63),Z4058⟩,⟨Z617,(R (R Z2005 u111 111) u119 119),(R u125 Z3211 125),(R Z4140 u62 62)⟩,⟨Z966,(R (R Z2193 u47 47) u59 59),Z3863,Z966⟩,⟨(R Z1260 u26 26),(R (R Z2460 u47 47) u64 64),(R Z3968 u79 79),(R Z1260 u26 26)⟩⟩,⟨⟨(R Z405 u70 70),(R u98 (R Z1745 u66 66) 98),Z2912,Z4077⟩,⟨Z787,Z2046,Z3432,(R Z4161 u62 62)⟩,⟨Z1065,Z2250,Z3908,Z1065⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3988,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1375,Z2624,Z3998⟩,⟨(R u65 Z434 65),Z1780,Z2946,Z4084⟩,⟨Z814,Z2054,Z3463,Z814⟩,⟨(R u82 Z1103 82),Z2256,Z3914,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1426,Z2696,Z4027⟩,⟨Z519,(R u98 Z1836 98),Z3016,Z4111⟩,⟨(R u82 (R u65 Z862 65) 82),Z2096,Z3614,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,Z2307,Z3937,Z1190⟩⟩,⟨⟨(R u65 Z232 65),Z1447,Z2800,Z4047⟩,⟨Z594,(R u98 Z1932 98),(R u127 (R u125 Z3153 125) 127),Z4128⟩,⟨(R Z940 u20 20),(R u98 Z2151 98),Z3762,(R Z940 u20 20)⟩,⟨Z1225,Z2369,(R Z3957 u14 14),Z1225⟩⟩,⟨⟨(R Z352 u79 79),(R u98 (R u65 Z1695 65) 98),(R u55 Z2866 55),Z4063⟩,⟨(R (R Z720 u77 77) u94 94),Z2011,Z3319,Z4150⟩,⟨(R u82 Z1000 82),Z2211,Z3881,(R u82 Z1000 82)⟩,⟨Z1274,(R (R Z2485 u111 111) u128 128),(R Z3974 u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1391 u123 123),(R Z2643 u119 119),Z4008⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1791,(R Z2962 u123 123),Z4094⟩,⟨Z818,Z2058,Z3489,Z818⟩,⟨Z1129,Z2261,Z3921,Z1129⟩⟩,⟨⟨(R u65 Z127 65),Z1430,(R u125 Z2735 125),(R Z4033 u62 62)⟩,⟨Z542,(R u98 Z1841 98),(R (R Z3094 u59 59) u64 64),Z4115⟩,⟨(R u82 Z901 82),Z2103,Z3620,(R u82 Z901 82)⟩,⟨Z1210,Z2329,(R Z3942 u14 14),Z1210⟩⟩,⟨⟨Z300,Z1606,(R u63 (R u55 Z2808 55) 63),Z4051⟩,⟨Z608,(R u98 Z1943 98),(R u127 (R u125 Z3163 125) 127),(R Z4132 u62 62)⟩,⟨Z951,(R u98 Z2158 98),Z3833,Z951⟩,⟨Z1231,Z2375,(R Z3961 u79 79),Z1231⟩⟩,⟨⟨Z398,(R u98 Z1732 98),Z2901,Z4068⟩,⟨(R (R Z749 u31 31) u47 47),Z2039,Z3325,Z4154⟩,⟨(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),Z3899,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2525,(R Z3978 u79 79),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1400,(R Z2670 u20 20),(R Z4015 u62 62)⟩,⟨Z498,Z1795,Z2994,(R Z4101 u62 62)⟩,⟨Z822,Z2062,Z3560,Z822⟩,⟨Z1161,Z2267,Z3927,Z1161⟩⟩,⟨⟨Z139,Z1437,(R u125 Z2746 125),Z4038⟩,⟨Z554,Z1881,Z3113,Z4120⟩,⟨(R u82 Z907 82),Z2114,Z3716,(R u82 Z907 82)⟩,⟨Z1214,Z2358,(R Z3948 u14 14),Z1214⟩⟩,⟨⟨Z329,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 (R u55 Z2817 55) 63),Z4055⟩,⟨Z614,Z1988,(R u125 Z3175 125),Z4137⟩,⟨Z962,Z2166,Z3858,Z962⟩,⟨Z1235,(R Z2457 u47 47),(R Z3965 u79 79),Z1235⟩⟩,⟨⟨(R Z402 u70 70),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4073⟩,⟨Z784,Z2043,Z3339,Z4158⟩,⟨Z1053,Z2230,Z3903,Z1053⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3984,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1421,Z2681,Z4021⟩,⟨(R Z510 u66 66),(R u34 Z1812 34),Z3007,Z4107⟩,⟨(R Z828 u79 79),Z2076,Z3578,(R Z828 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2271,Z3931,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z187,Z1441,Z2783,Z4043⟩,⟨(R Z564 u79 79),Z1894,(R (R Z3120 u123 123) u128 128),Z4124⟩,⟨(R u82 Z914 82),(R u34 Z2135 34),Z3735,(R u82 Z914 82)⟩,⟨Z1218,Z2364,(R Z3952 u14 14),Z1218⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2824 55) 63),Z4059⟩,⟨(R u13 Z630 13),(R Z2006 u111 111),Z3220,Z4142⟩,⟨Z967,(R (R Z2195 u47 47) u59 59),Z3864,Z967⟩,⟨Z1262,Z2472,(R Z3969 u79 79),Z1262⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z1746,Z2922,(R Z4078 u62 62)⟩,⟨Z794,Z2047,Z3437,Z4163⟩,⟨Z1069,Z2252,Z3909,Z1069⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3992,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1381,Z2630,Z4000⟩,⟨(R u65 Z446 65),Z1781,(R u125 Z2955 125),Z4086⟩,⟨Z815,Z2055,Z3465,Z815⟩,⟨(R u82 Z1109 82),Z2257,(R Z3917 u62 62),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1427,Z2697,Z4028⟩,⟨Z522,(R u98 Z1837 98),Z3071,Z4112⟩,⟨(R u82 (R u65 Z864 65) 82),Z2097,Z3616,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,(R u125 Z2310 125),Z3938,Z1191⟩⟩,⟨⟨(R u65 Z233 65),(R u125 Z1491 125),Z2802,Z4048⟩,⟨Z597,(R u98 Z1936 98),(R u127 (R u125 Z3154 125) 127),Z4129⟩,⟨Z948,(R u98 Z2152 98),Z3763,Z948⟩,⟨Z1226,Z2370,(R Z3958 u14 14),Z1226⟩⟩,⟨⟨Z384,(R u34 (R Z1729 u2 2) 34),(R u55 Z2869 55),(R Z4064 u62 62)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z2019,Z3320,(R Z4151 u62 62)⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3895,(R u82 Z1007 82)⟩,⟨Z1277,(R (R Z2486 u111 111) u128 128),(R Z3975 u79 79),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4010⟩,⟨Z486,Z1792,Z2965,Z4096⟩,⟨Z819,Z2059,Z3491,Z819⟩,⟨(R u55 Z1148 55),Z2262,Z3923,(R u55 Z1148 55)⟩⟩,⟨⟨(R u65 Z128 65),Z1432,(R u125 Z2743 125),Z4034⟩,⟨Z546,Z1850,(R (R Z3096 u59 59) u64 64),Z4117⟩,⟨(R u82 Z902 82),Z2106,Z3632,(R u82 Z902 82)⟩,⟨Z1211,Z2331,(R Z3944 u14 14),Z1211⟩⟩,⟨⟨Z305,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z4052⟩,⟨Z610,(R u98 Z1948 98),(R u127 (R u125 Z3164 125) 127),Z4134⟩,⟨Z952,(R u98 Z2160 98),Z3835,Z952⟩,⟨Z1232,Z2377,(R Z3962 u79 79),Z1232⟩⟩,⟨⟨Z399,(R u98 Z1735 98),Z2904,Z4069⟩,⟨Z777,Z2040,Z3327,Z4155⟩,⟨(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z3900,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),Z2537,(R Z3979 u79 79),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1401,Z2678,(R Z4016 u62 62)⟩,⟨Z501,Z1796,Z2995,(R Z4102 u62 62)⟩,⟨Z823,Z2063,Z3572,Z823⟩,⟨Z1167,Z2268,Z3928,Z1167⟩⟩,⟨⟨Z172,Z1438,(R Z2749 u119 119),Z4039⟩,⟨Z558,Z1882,Z3117,Z4121⟩,⟨(R u82 Z909 82),Z2115,Z3719,(R u82 Z909 82)⟩,⟨Z1215,Z2359,(R Z3949 u14 14),Z1215⟩⟩,⟨⟨Z330,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 (R u55 Z2820 55) 63),Z4056⟩,⟨Z615,Z1991,(R u125 Z3208 125),Z4138⟩,⟨Z963,Z2170,Z3860,Z963⟩,⟨Z1248,(R (R Z2458 u47 47) u64 64),(R Z3966 u79 79),Z1248⟩⟩,⟨⟨(R Z403 u70 70),(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),Z4074⟩,⟨Z785,Z2044,Z3385,Z4159⟩,⟨Z1063,Z2233,Z3905,Z1063⟩,⟨Z1341,(R u34 (R u18 Z2561 18) 34),Z3985,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1423,Z2682,Z4022⟩,⟨Z512,(R u98 Z1826 98),Z3010,Z4108⟩,⟨(R u18 (R u1 Z833 1) 18),Z2091,Z3579,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2273,Z3934,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z188 u66 66),Z1442,Z2793,Z4044⟩,⟨Z565,Z1899,(R (R Z3122 u123 123) u128 128),Z4125⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2137 34),Z3756,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1222,Z2365,(R Z3954 u14 14),Z1222⟩⟩,⟨⟨Z345,(R u98 (R u65 Z1689 65) 98),(R u63 (R u55 Z2826 55) 63),Z4060⟩,⟨(R u13 Z634 13),(R (R Z2008 u111 111) u119 119),(R (R Z3229 u94 94) u128 128),Z4144⟩,⟨Z969,(R (R Z2196 u47 47) u59 59),Z3866,Z969⟩,⟨Z1264,Z2479,(R Z3970 u79 79),Z1264⟩⟩,⟨⟨(R u1 Z414 1),Z1777,(R (R Z2935 u59 59) u61 61),Z4080⟩,⟨Z795,Z2051,Z3439,(R Z4164 u62 62)⟩,⟨Z1070,Z2253,Z3911,Z1070⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3994,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
