import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15705071722) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12416639155) (lf 6241869907) (lf 3547567)) (node (node (lf 14161191059) (lf 16913350762) (lf 14161191059) (lf 14161191059)) (lf 1646787) (lf 8929278099347788546210) (lf 3178869)) (node (lf 417827) (lf 8634058123378647646346) (lf 9298240007367613317292) (lf 1277987)) (node (lf 8633913991695749628042) (lf 133604958691475) (lf 2072825) (lf 126455514972206))) (node (node (node (lf 11208302727) (lf 131955220676686) (lf 11208302727) (lf 11208302727)) (lf 136901614297257) (lf 139103322218715) (lf 3490127)) (node (lf 14429905049) (lf 56630687883271) (lf 1612345848116068390) (lf 3408255)) (node (lf 1026919682631073954) (lf 44535523139599) (lf 1990771) (lf 16107405424)) (node (lf 1450033) (lf 14564368595) (lf 3293443) (lf 126456051843126))) (node (node (node (lf 43433863536647) (lf 126458467762266) (lf 43433863536647) (lf 43433863536647)) (lf 12550815914) (lf 9298167940976811344028) (lf 3490145)) (node (lf 10738704532) (lf 5436416071) (lf 132506789404873) (lf 117657408552976)) (node (lf 127005338427527) (lf 53331750412365) (lf 1099011914909499570) (lf 13825761358)) (node (lf 8855301943827497320592) (lf 14430134471) (lf 3195173) (lf 128655343566906))) (node (node (node (lf 113811198697607) (lf 15705350250) (lf 113811198697607) (lf 113811198697607)) (lf 106115288670369) (lf 12986944728738332016672) (lf 3457387)) (node (lf 10805813393) (lf 50033081294923) (lf 130307900334251) (lf 102264782405656)) (node (lf 58827831894059) (lf 114912858284177) (lf 66528305946681) (lf 16241680498)) (node (lf 133603213598867) (lf 103972048106303450790821912) (lf 3211569) (lf 133053792796736)))) (node (node (node (node (lf 1597575) (lf 16241942642) (lf 1597575) (lf 1597575)) (lf 1515577) (lf 120960977617098) (lf 3260741)) (node (node (lf 151738241949714) (lf 136355683172466) (lf 151738241949714) (lf 151738241949714)) (lf 1745097) (lf 893029) (lf 3252619)) (node (lf 1466531) (lf 7315497035) (lf 62129722499121) (lf 12483526714)) (node (lf 1433647) (lf 133605361344659) (lf 2040049) (lf 136351119769646))) (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (lf 136901614182553) (lf 139103053766861) (lf 3473751)) (node (lf 1499271) (lf 118211393167559) (lf 127558852821158) (lf 3539327)) (node (lf 56628003266567) (lf 12322848423588720590862) (lf 63228563054643) (lf 11677319203)) (node (lf 62126769446929) (lf 14832836821) (lf 3449251) (lf 136351656640566))) (node (node (node (lf 113809185431691) (lf 136354072559706) (lf 113809185431691) (lf 113809185431691)) (lf 4362592311) (lf 6510338127) (lf 3195235)) (node (lf 14765236372) (lf 7047028745) (lf 128108608430249) (lf 15369109520)) (node (lf 8486322021408760414342) (lf 62127843434513) (lf 1675403390463279188) (lf 15033172003)) (node (lf 32439284424723) (lf 66526426882133) (lf 3326245) (lf 16912957498))) (node (node (node (lf 82209907429036952849072136) (lf 16242221170) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106115221553312) (lf 15101304993) (lf 3244397)) (node (lf 12953329817) (lf 12175256455500821782594) (lf 129758144512170) (lf 113259898847256)) (node (lf 96218878664843) (lf 8855446076609906966728) (lf 1693419988130136120) (lf 2064547)) (node (lf 12416622771) (lf 123709622509769) (lf 3473719) (lf 13826023502)))) (node (node (node (node (lf 1335443) (lf 2064579) (lf 1335443) (lf 1335443)) (lf 66524816023577) (lf 120960977617098) (lf 3211591)) (node (lf 1253523) (lf 1876181) (lf 1941733) (lf 3473785)) (node (lf 1417379) (lf 14027432139) (lf 1657386792527724592) (lf 13825704014)) (node (lf 11142112669538808283150) (lf 8929206034056095482002) (lf 1974465) (lf 12214362166))) (node (node (node (lf 900803498022609030) (lf 126458199326806) (lf 900803498022609030) (lf 900803498022609030)) (lf 1531963) (lf 123709890928797) (lf 3359067)) (node (lf 963870386017157254) (lf 127008023109831) (lf 1908841) (lf 10939924496)) (node (lf 10847144912192639614982) (lf 114912858267791) (lf 1666395090623021106) (lf 12482723875)) (node (lf 132503030849709) (lf 1761367) (lf 3383707) (lf 13087752250))) (node (node (node (lf 11745239183) (lf 126458870415456) (lf 11745239183) (lf 11745239183)) (lf 4228309039) (lf 1843297) (lf 3424615)) (node (lf 1318945) (lf 13490512009) (lf 59930565173323) (lf 133050571571216)) (node (lf 15637749927) (lf 53331750363153) (lf 136905641320629) (lf 1876131)) (node (lf 100617462112403) (lf 66526426882121) (lf 3162411) (lf 117660629778496))) (node (node (node (lf 936845489248256136) (lf 2064613) (lf 936845489248256136) (lf 936845489248256136)) (lf 680003) (lf 1859683) (lf 3441009)) (node (lf 15101075617) (lf 129207314784459) (lf 62129722712141) (lf 10201374744)) (node (lf 102816082649227) (lf 63228026200147) (lf 16712016089) (lf 11677491246)) (node (lf 16443187381) (lf 119311441666201) (lf 3326265) (lf 15033172035)))) (node (node (node (node (lf 4764803079) (lf 13825253454) (lf 4764803079) (lf 4764803079)) (lf 136901614297269) (lf 53332555817037) (lf 3293515)) (node (lf 1499289) (lf 56630151028807) (lf 57731273252903) (lf 3219847)) (node (lf 1876137) (lf 15906513101) (lf 16175145137) (lf 1278053)) (node (lf 96768768688294) (lf 6241853525) (lf 3187075) (lf 119858981978166))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 12550815914) (lf 139103053717661) (lf 3318163)) (node (lf 12416458905) (lf 7896134315035445444742) (lf 66528037642313) (lf 105562780467216)) (node (lf 127005875314855) (lf 114363102478478) (lf 133605898215603) (lf 1597475)) (node (lf 106114751783057) (lf 1540282755513507910) (lf 3277077) (lf 123157785346106))) (node (node (node (lf 13892706443) (lf 136354475212896) (lf 13892706443) (lf 13892706443)) (lf 4362543153) (lf 53332287299617) (lf 3342697)) (node (lf 53330676293649) (lf 15638143177) (lf 1630362445917470762) (lf 10200834072)) (node (lf 15637881001) (lf 132505178595533) (lf 9150688575524852891828) (lf 15704809578)) (node (lf 133602810945683) (lf 66526426865689) (lf 3440943) (lf 15369502784))) (node (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 1728707) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 8265006124671490523280) (lf 129207314768011) (lf 132507057873069) (lf 131951596797976)) (node (lf 6862972516324592599178) (lf 133605092925651) (lf 16980484317) (lf 119858445107246)) (node (lf 1396149973103861810) (lf 9150593986187843240136) (lf 3440961) (lf 1876163))))) (node (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (lf 12416639143) (lf 6241869899) (lf 3178821)) (node (node (lf 1466515) (lf 133057014022256) (lf 1466515) (lf 1466515)) (lf 1679555) (lf 1876069) (lf 3277173)) (node (lf 811043) (lf 1679437) (lf 1974385) (lf 1335452)) (node (lf 11879686315) (lf 133605361377491) (lf 2072817) (lf 128654538260526))) (node (node (node (lf 13355786375) (lf 133054732320846) (lf 13355786375) (lf 13355786375)) (lf 106115288703129) (lf 123709890977949) (lf 3359063)) (node (lf 1499283) (lf 98530627489893313900199942) (lf 1612345298024710182) (lf 3441023)) (node (lf 1368103) (lf 43435743043599) (lf 64329148555347) (lf 16241623154)) (node (lf 35737416622097) (lf 14832804051) (lf 3318163) (lf 128655075131446))) (node (node (node (lf 1216014781417381894) (lf 128657491050586) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12550815914) (lf 9298167940976811278492) (lf 3514795)) (node (lf 120957017759892) (lf 5973286983) (lf 132506789404841) (lf 119856431841296)) (node (lf 127005875298439) (lf 53331750412361) (lf 133605831098546) (lf 14362001443)) (node (lf 8855301943827497287824) (lf 118761685926086) (lf 3227941) (lf 131953878499386))) (node (node (node (lf 13892968591) (lf 16107044965) (lf 13892968591) (lf 13892968591)) (lf 12953526449) (lf 15101305049) (lf 3506539)) (node (lf 12953329821) (lf 58829174317131) (lf 130307900137643) (lf 105563317338136)) (node (lf 1342104577880973346) (lf 132506252353743) (lf 66527500640313) (lf 16643981347)) (node (lf 6863008549520194945170) (lf 123709622509781) (lf 3359031) (lf 136352327729216)))) (node (node (node (node (lf 1204363) (lf 16643981379) (lf 1204363) (lf 1204363)) (lf 35737953558553) (lf 120960977617098) (lf 3293509)) (node (node (lf 86321931657363) (lf 16913416306) (lf 86321931657363) (lf 86321931657363)) (lf 1876169) (lf 958565) (lf 3375481)) (node (lf 1859747) (lf 6241787981) (lf 62129454063665) (lf 12886179904)) (node (lf 11142112670088899674150) (lf 8043744303020015894674) (lf 2040033) (lf 16912859182))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 7084382990303170461848) (lf 121510733389981) (lf 3490135)) (node (lf 1761415) (lf 127007486189767) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 56628540137479) (lf 12322848423038629232654) (lf 1666395641519816786) (lf 11678277678)) (node (lf 1369155862660497424) (lf 16443449557) (lf 3482023) (lf 16912924726))) (node (node (node (lf 9731956871) (lf 16913219674) (lf 9731956871) (lf 9731956871)) (lf 4362592303) (lf 6376087639) (lf 3309923)) (node (lf 120957017759892) (lf 14027399367) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 11879653543) (lf 62128917192781) (lf 1675405039932047444) (lf 15033720928)) (node (lf 63225878470707) (lf 53332287348809) (lf 3162407) (lf 12885450816))) (node (node (node (lf 114910844690577) (lf 16643981413) (lf 114910844690577) (lf 114910844690577)) (lf 1597507) (lf 15101272225) (lf 3342701)) (node (lf 15100813465) (lf 120410416455883) (lf 129758144315562) (lf 117657945423896)) (node (lf 129204361732267) (lf 8855446076609772716176) (lf 1693419987324829752) (lf 100067235512366)) (node (lf 12148170901) (lf 136904298930391) (lf 3506487) (lf 14362001475)))) (node (node (node (node (lf 1597587) (lf 117661569302606) (lf 1597587) (lf 1597587)) (lf 1405189058262908952) (lf 14698561738) (lf 3293511)) (node (lf 12282175635) (lf 1026937276964864194) (lf 2007269) (lf 3506553)) (node (lf 1482915) (lf 14832738507) (lf 1657386792259289136) (lf 14362574934)) (node (lf 97318524510351) (lf 1744981) (lf 1843393) (lf 13087719478))) (node (node (node (lf 900812294652502150) (lf 128657222615126) (lf 900812294652502150) (lf 900812294652502150)) (lf 3959840811) (lf 139103322218701) (lf 3391835)) (node (lf 1253401) (lf 118211393151111) (lf 66528037642343) (lf 95667175669776)) (node (lf 100617059377319) (lf 113813078204559) (lf 134706483716307) (lf 12483584058)) (node (lf 106114751783081) (lf 48934106587207) (lf 3162383) (lf 113262180548666))) (node (node (node (lf 13892722831) (lf 128657893703776) (lf 13892722831) (lf 13892722831)) (lf 1581121) (lf 53332555800657) (lf 3457383)) (node (lf 35736342700049) (lf 14564335817) (lf 59930565173291) (lf 136349106503696)) (node (lf 12416589993) (lf 62127843385361) (lf 139104664576213) (lf 15435874339)) (node (lf 133602945179827) (lf 66526426882073) (lf 3309867) (lf 119859653066816))) (node (node (node (lf 936845490254913678) (lf 128658296356966) (lf 936845490254913678) (lf 936845490254913678)) (lf 811075) (lf 63229100089443) (lf 3457393)) (node (lf 88521223381137) (lf 129207314800843) (lf 1639370194860933196) (lf 15369175064)) (node (lf 129205167055019) (lf 63228026216531) (lf 1121530463204868280) (lf 13087653934)) (node (lf 16443154581) (lf 136903762043033) (lf 3244349) (lf 15033983072)))) (node (node (node (node (lf 2617368583) (lf 15369617486) (lf 2617368583) (lf 2617368583)) (lf 106115288719529) (lf 1567303803656110156) (lf 3359055)) (node (lf 1761433) (lf 56630687899719) (lf 56631493189671) (lf 3416479)) (node (lf 1482925) (lf 15906611405) (lf 132506789224625) (lf 1876124)) (node (lf 96768768688270) (lf 7852466261) (lf 3195139) (lf 123157516910646))) (node (node (node (lf 111062084075659) (lf 16913186902) (lf 111062084075659) (lf 111062084075659)) (lf 12550815914) (lf 139103053652125) (lf 3375457)) (node (lf 119307817394325) (lf 8486430125394151096454) (lf 13282160193960349040712) (lf 9664225296)) (node (lf 127004935774343) (lf 114363102445710) (lf 134156727894226) (lf 1335363)) (node (lf 132504104607919) (lf 1540282755446358086) (lf 3522841) (lf 12483076154))) (node (node (node (lf 113811198697611) (lf 16913268832) (lf 113811198697611) (lf 113811198697611)) (lf 4362543137) (lf 12986944728738600517712) (lf 3359083)) (node (lf 1297071879269580816) (lf 14564270217) (lf 1630362445917274154) (lf 10939990040)) (node (lf 15637749897) (lf 114912858316945) (lf 9298276040562678857908) (lf 16107044899)) (node (lf 102816619585683) (lf 66526963769417) (lf 3457327) (lf 126456722931776))) (node (node (node (lf 679955) (lf 16913317990) (lf 679955) (lf 679955)) (lf 1859779) (lf 133606435250403) (lf 3424627)) (node (lf 1335331) (lf 8634058124478226456770) (lf 139104127639757) (lf 133051108442136)) (node (lf 8633913991695816810658) (lf 118211795902611) (lf 139104597410012) (lf 123156980039726)) (node (lf 1396149973103861798) (lf 9150593986187708924056) (lf 3473729) (lf 15435874371))))) (node (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 12282388647) (lf 12765570287955625001034) (lf 3195205)) (node (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (lf 1745091) (lf 827491) (lf 3309941)) (node (lf 1368227) (lf 5436448843) (lf 62129722695761) (lf 11678220334)) (node (lf 15906218155) (lf 120410953375891) (lf 2072801) (lf 131953073193006))) (node (node (node (lf 1171591) (lf 136353267253326) (lf 1171591) (lf 1171591)) (lf 136901614280857) (lf 139103053766869) (lf 3408215)) (node (lf 1761427) (lf 98531217785703672605851654) (lf 128108608643271) (lf 3473791)) (node (lf 30239724199943) (lf 12322848423588720623686) (lf 64329148555315) (lf 16644276344)) (node (lf 62126769446959) (lf 16443416787) (lf 3326211) (lf 131953610063926))) (node (node (node (lf 9731956875) (lf 131956025983066) (lf 9731956875) (lf 9731956875)) (lf 2588730) (lf 6510338139) (lf 3539297)) (node (lf 120957017759892) (lf 7047094345) (lf 136904835915977) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 62128917192783) (lf 2007157) (lf 14362632278)) (node (lf 8855301943827363070096) (lf 1777753) (lf 3260709) (lf 133053390143546))) (node (node (node (lf 7600842263877932630150) (lf 16108003440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12953526433) (lf 15101305041) (lf 3539307)) (node (lf 15100813469) (lf 58829979623499) (lf 129207851638955) (lf 10201096216)) (node (lf 1342130966965346338) (lf 123709085573265) (lf 1693419988130267224) (lf 16644333688)) (node (lf 8929043885775664726162) (lf 136903762043093) (lf 3408183) (lf 16913006656)))) (node (node (node (node (lf 1335435) (lf 16644595832) (lf 1335435) (lf 1335435)) (lf 66524816023607) (lf 14765744338) (lf 3342661)) (node (node (lf 117108525703317) (lf 16913465464) (lf 117108525703317) (lf 117108525703317)) (lf 1745101) (lf 1876195) (lf 3424633)) (node (lf 19596607522) (lf 7315529805) (lf 1657386792527921232) (lf 1278019)) (node (lf 11142112670088899674126) (lf 8929188018558074372242) (lf 2040001) (lf 102266795671606))) (node (node (node (lf 1630343) (lf 14362124374) (lf 1630343) (lf 1630343)) (lf 9150449853405433594024) (lf 139103053766813) (lf 3539287)) (node (lf 1761463) (lf 113812943986823) (lf 127558852591782) (lf 10470162448)) (node (lf 10846928735012479320070) (lf 114912858300615) (lf 1666395641519816754) (lf 12214255651)) (node (lf 106114751783085) (lf 16443482325) (lf 3514795) (lf 105565599039546))) (node (node (node (lf 96216999387271) (lf 15033213024) (lf 96216999387271) (lf 96216999387271)) (lf 4228341815) (lf 6376087631) (lf 3342691)) (node (lf 1319055) (lf 14564270279) (lf 9150666052578913616040) (lf 128652524994576)) (node (lf 12416524455) (lf 62127843418129) (lf 139104933028083) (lf 1876003)) (node (lf 63225610002451) (lf 66526963769431) (lf 3211559) (lf 13087801408))) (node (node (node (lf 792721505079378056) (lf 16644874360) (lf 792721505079378056) (lf 792721505079378056)) (lf 581699) (lf 15101206689) (lf 3285391)) (node (lf 12953329809) (lf 129206509478091) (lf 129207784521898) (lf 119856968712216)) (node (lf 102815948431499) (lf 1728595) (lf 16712114393) (lf 102266258800686)) (node (lf 16443154611) (lf 123709622509721) (lf 3522871) (lf 14362894422)))) (node (node (node (node (lf 873787397950750854) (lf 119860592590926) (lf 873787397950750854) (lf 873787397950750854)) (lf 106115288719541) (lf 1810525) (lf 3342663)) (node (lf 14429659283) (lf 1630279) (lf 1892455) (lf 3539321)) (node (lf 1417385) (lf 15906480331) (lf 16175177905) (lf 14631010394)) (node (lf 96218744414351) (lf 6241820755) (lf 1135043461647171776) (lf 113261912113206))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 483379) (lf 123709890863261) (lf 3490139)) (node (lf 10330573028833030774804) (lf 127007486173319) (lf 62129454243913) (lf 100065222246416)) (node (lf 96218610196615) (lf 114363102478534) (lf 134706483716275) (lf 12885426211)) (node (lf 97318524493969) (lf 12617996333166656897094) (lf 3211535) (lf 117660227125306))) (node (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 35738356228145) (lf 53332555800609) (lf 3506535)) (node (lf 53328528744465) (lf 15638077641) (lf 59930564976683) (lf 16912613392)) (node (lf 11879653513) (lf 62128917192721) (lf 139104664576181) (lf 15436374118)) (node (lf 102816485367955) (lf 66526963769429) (lf 3359023) (lf 123158187999296))) (node (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1630403) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 106113677893777) (lf 120410416439435) (lf 139104396091627) (lf 126454038577176)) (node (lf 129204361715851) (lf 50033618214931) (lf 16980549869) (lf 113261375242286)) (node (lf 1499191) (lf 123709622493337) (lf 3350935) (lf 1876035)))) (node (node (node (node (lf 4764852231) (lf 126457662455886) (lf 4764852231) (lf 4764852231)) (lf 106115288719513) (lf 123709890978005) (lf 3440975)) (node (lf 12282175623) (lf 56630687948871) (lf 1612345848116297798) (lf 3359103)) (node (lf 1876141) (lf 1062970472298815690) (lf 16174948529) (lf 15436316774)) (node (lf 96768768655502) (lf 7852499029) (lf 3219847) (lf 12214640694))) (node (node (node (lf 1171471) (lf 123159932829786) (lf 1171471) (lf 1171471)) (lf 1532082) (lf 9298167940976811344076) (lf 3440993)) (node (lf 7969822190145161560200) (lf 8486466154191170060422) (lf 13282196222757368004680) (lf 13087408144)) (node (lf 100617059360903) (lf 113813011087502) (lf 134156727894194) (lf 1597603)) (node (lf 132503030849681) (lf 14564384979) (lf 3293473) (lf 15369453626))) (node (node (node (lf 11745222791) (lf 15436914790) (lf 11745222791) (lf 11745222791)) (lf 4362477601) (lf 12986944728738600517664) (lf 3391851)) (node (lf 1297089471455625232) (lf 15638012041) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 2039929) (lf 16107462768)) (node (lf 133603213631667) (lf 53332287234073) (lf 3506479) (lf 128655746220096))) (node (node (node (lf 1220755) (lf 131957099724906) (lf 1220755) (lf 1220755)) (lf 696393) (lf 8634112179769926238370) (lf 3506547)) (node (lf 319523) (lf 8043708269824413548682) (lf 139104127639725) (lf 136349643374616)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 778303) (lf 11677769774)) (node (lf 1396149973036711974) (lf 1794139) (lf 3506497) (lf 15436636262))))) (node (node (node (node (node (lf 1335431) (lf 16241279043) (lf 1335431) (lf 1335431)) (lf 101167352135846) (lf 121510733439179) (lf 3227973)) (node (node (lf 14161436819) (lf 16913399920) (lf 14161436819) (lf 14161436819)) (lf 1679561) (lf 860261) (lf 3342709)) (node (lf 1400995) (lf 6241755211) (lf 62129722695729) (lf 12215091254)) (node (lf 15906250925) (lf 133605092909203) (lf 2072769) (lf 133052584837166))) (node (node (node (lf 11208351879) (lf 16913121358) (lf 11208351879) (lf 11208351879)) (lf 106115288604825) (lf 121510733455517) (lf 3424599)) (node (lf 14429905043) (lf 98531217821732469624815622) (lf 127558852821190) (lf 3506559)) (node (lf 56628540203047) (lf 12322848423588720623630) (lf 64329148424243) (lf 2064540)) (node (lf 62125695688721) (lf 14295916693) (lf 3350935) (lf 133053121708086))) (node (node (node (lf 96216999387275) (lf 133055537627226) (lf 96216999387275) (lf 96216999387275)) (lf 4362592315) (lf 6510338135) (lf 3162467)) (node (lf 14765260957) (lf 7047159881) (lf 136904835915945) (lf 9664503824)) (node (lf 8486285992611741450374) (lf 53331750412305) (lf 66528306159701) (lf 14631067738)) (node (lf 1466419) (lf 53332287348821) (lf 3309861) (lf 136351925076026))) (node (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 12953460897) (lf 123709890896033) (lf 3178861)) (node (lf 10805780625) (lf 58829979639883) (lf 129758144512202) (lf 13087473688)) (node (lf 102816082665643) (lf 132505178595473) (lf 1693419988130267192) (lf 2064419)) (node (lf 8929061900174174208146) (lf 119311441764505) (lf 3424567) (lf 13825065027)))) (node (node (node (node (lf 1597579) (lf 2064451) (lf 1597579) (lf 1597579)) (lf 66524279136281) (lf 14765744330) (lf 3162439)) (node (lf 954862087250813074) (lf 1876173) (lf 1908965) (lf 3449251)) (node (lf 1384611) (lf 7315628109) (lf 1657386792527921200) (lf 1597596)) (node (lf 11142112670088899641358) (lf 8929206032956583854226) (lf 1974497) (lf 105565330604086))) (node (node (node (lf 13356032135) (lf 15369683030) (lf 13356032135) (lf 13356032135)) (lf 9150449853405299277976) (lf 139103322218709) (lf 3211609)) (node (lf 14429905031) (lf 127008023060679) (lf 127008761233574) (lf 9663963152)) (node (lf 10847144907794593103878) (lf 114912858300559) (lf 1666395641519685682) (lf 12215148598)) (node (lf 97318524526737) (lf 14832803989) (lf 3547567) (lf 12482797626))) (node (node (node (lf 113809185431687) (lf 15369764960) (lf 113809185431687) (lf 113809185431687)) (lf 4228341807) (lf 6376054863) (lf 3359079)) (node (lf 1310862) (lf 15638012103) (lf 1925227) (lf 131951059927056)) (node (lf 11342766217) (lf 62128917192777) (lf 136905641320661) (lf 1335397)) (node (lf 102816619602099) (lf 53332287348761) (lf 3309863) (lf 113262583201856))) (node (node (node (lf 936836693155233928) (lf 2064485) (lf 936836693155233928) (lf 936836693155233928)) (lf 614467) (lf 1013430876934635680) (lf 3375473)) (node (lf 15100813457) (lf 113813212455051) (lf 1941613) (lf 123155503644696)) (node (lf 129205167038635) (lf 50033618231379) (lf 16712114361) (lf 105564793733166)) (node (lf 12416622741) (lf 136903762043081) (lf 3211577) (lf 14631329882)))) (node (node (node (node (lf 1105927) (lf 123159127523406) (lf 1105927) (lf 1105927)) (lf 101717107974297) (lf 53332555817045) (lf 3244363)) (node (lf 1253511) (lf 47834058006599) (lf 57731273482279) (lf 3187075)) (node (lf 1482921) (lf 14832771277) (lf 16175145169) (lf 15033663584)) (node (lf 792729753094504590) (lf 7852433491) (lf 3162371) (lf 117659958689846))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 3959840811) (lf 139103322218653) (lf 3244381)) (node (lf 10330573028833030774792) (lf 127008023044231) (lf 66527500755017) (lf 102264245534736)) (node (lf 127005338443943) (lf 936862535504150670) (lf 134706483585203) (lf 12886237248)) (node (lf 132503030849705) (lf 1540282755513507922) (lf 3522833) (lf 119859250413626))) (node (node (node (lf 11745222795) (lf 133055940280416) (lf 11745222795) (lf 11745222795)) (lf 35738356228129) (lf 53332555735073) (lf 3211625)) (node (lf 53330676293657) (lf 14027399305) (lf 1630362445917470794) (lf 10470227992)) (node (lf 15637815465) (lf 123709085573325) (lf 134706483601589) (lf 15704342563)) (node (lf 133603213615283) (lf 53332287332377) (lf 3408175) (lf 12885729344))) (node (node (node (lf 1204243) (lf 133056342933606) (lf 1204243) (lf 1204243)) (lf 1663171) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 123705863905425) (lf 129206509461643) (lf 132507057873101) (lf 128653061865496)) (node (lf 129205167022219) (lf 120410953392339) (lf 16980549853) (lf 117659421818926)) (node (lf 11437260579666835947558) (lf 123709622395033) (lf 3375425) (lf 1597541)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 136902151184567) (lf 123709890977997) (lf 3457359)) (node (lf 14429659271) (lf 47834057990151) (lf 1612345848116297766) (lf 3383707)) (node (lf 1876149) (lf 1695823) (lf 1085497268139327664) (lf 15704752234)) (node (lf 96218677297294) (lf 7852433429) (lf 3252619) (lf 15369420854))) (node (node (node (lf 43433863553039) (lf 15369715802) (lf 43433863553039) (lf 43433863553039)) (lf 1532074) (lf 8265136760400524181660) (lf 3473761)) (node (lf 6107389971) (lf 1646665) (lf 136905372803303) (lf 113259361976336)) (node (lf 127005875364007) (lf 1712209) (lf 134156727763122) (lf 13825064995)) (node (lf 8855301943827497320616) (lf 14564384967) (lf 3178789) (lf 126456320278586))) (node (node (node (lf 13892706439) (lf 15704342629) (lf 13892706439) (lf 13892706439)) (lf 11806208975238511067168) (lf 12986944728738600452128) (lf 3441003)) (node (lf 10805813401) (lf 1663051) (lf 130307900334283) (lf 100065759117336)) (node (lf 1400875) (lf 132505178595529) (lf 66528306077753) (lf 16241279011)) (node (lf 133602945163411) (lf 66526963769369) (lf 3522863) (lf 131954281152576))) (node (node (node (lf 12013707411) (lf 136355146301546) (lf 12013707411) (lf 12013707411)) (lf 11953940565911115726914) (lf 8929260084949279064226) (lf 3539315)) (node (lf 352291) (lf 8634004080183119200394) (lf 8855504637150434525356) (lf 16912678936)) (node (lf 8633913990596238000266) (lf 120410819158163) (lf 25636356158) (lf 15369355310)) (node (lf 101717107957927) (lf 51133398278219) (lf 3522881) (lf 15704342595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea447c3830785 0x13ca448c6c5034e 0x6a43b748938912 0x69435c4895834e) (w 0xc9244bc8950d66 0x127244cc3450892 0x127a44dc26d04e6 0xa4a44ec0fd0206)) (q (w 0xcec176889f85a6 0xcfc19c48a1867a 0xcf416583389147 0x229e0d486d2914b) (w 0xf0c1c3809f0029 0xbdc17682930552 0x22ae44b85129153 0x1762456c69f0c9d))) (q (q (w 0xd6c07c48af8d1e 0x23c19c80cf0192 0x2162458c00b006a 0x1bd2459c8510966) (w 0x1a7c2fb48b587be 0x21541ef86f8916f 0x22c400a48b9910a 0xd6c19c48b1814a)) (q (w 0x159c2d586909177 0x16bc2ff48bd8ca6 0x21e445a88508bff 0x22fe347868c916b) (w 0x1a3c33848c18bf2 0x231628988c38d1a 0x52463c1a904bd 0x232e05588c9814a)))) (q (q (q (w 0x14cc1e182d307f5 0x16142c084e7066a 0x129a466c5530aea 0x12c445988cf88f6) (w 0x160c2c288550b02 0x941c3801491a3 0xb5416c833b0786 0x235644b818c91a7)) (q (w 0x54176803509d5 0x228404a809f0526 0xa4a46bc3c307e2 0xbb445488d987e2) (w 0x124c46b853309ce 0x1752454c5530aea 0x9243b548d78d3e 0x1a3c31e48db8496))) (q (q (w 0x237e23088dd8d1a 0x12cc2b248e18ad2 0xe1c055801491c7 0x239645488cd05ee) (w 0x20c473c0250029 0x23941e185431142 0x233417b85530926 0x1a9c2bf48e59152)) (q (w 0x23ae34e857e91d3 0x23be34588ed8b62 0x2322478c69f0d15 0x14cc1e188a1004a) (w 0x22a446682f711ca 0x18ea450c5530926 0x1a7c34e48c98d3e 0x1184466c57f0c76))))) (q (q (q (q (w 0x23ce456868a91cb 0x23d625988e3093a 0x23de43a83550d95 0x43430586390b8d) (w 0x26c45848f984fe 0x13ac15985870b0a 0xa4c17685770aea 0x194a458c4930552)) (q (w 0x23f625188fb8b56 0x15542a988b11141 0x41c08584e89143 0x23fe124857e9163) (w 0x1dda480c1df0f2e 0x1e5c0f1812702e6 0x4b4125857e9207 0x1734482c90303ea))) (q (q (w 0x128423c86490b3a 0x1fac3a1852111ea 0x240432784b3105a 0x238c34585b10d3a) (w 0x11e4482849e8b9b 0x16742d186490b9e 0x173415186110c26 0x1a744808015002e)) (q (w 0x238c34585b10c9e 0x1fac3a185210966 0x77c00a45a3905a 0xcec0b58027028a) (w 0x129c0a882d50242 0x20c42e6c2ab095e 0x155418f85450b46 0x160c41a85811072)))) (q (q (q (w 0x20a422282f709d2 0x22c4450882b05e6 0xbb414982bf0b0a 0x124c2a9857509ce) (w 0x168e47788e2857f 0x150c324c0850715 0x139c1798553057e 0xafe2ba88b11142)) (q (w 0x8342d8868b0acd 0x1752482c7970d3a 0x154c3244907916e 0x22c445084e705e6) (w 0x241448046498aea 0x23c42f1490183be 0x8340fb856711e3 0x71c3cb89030492))) (q (q (w 0x241606f87129207 0x240400a809d1205 0x150c2e688310966 0xafc1ef86eb0c92) (w 0xbb44148293088a 0x139c27482f705e6 0x15542a985450926 0x161441585811072)) (q (w 0x15d445888a1106a 0x26437542bf8b06 0x240647183df0c93 0x139419e803511cd) (w 0x1ed4123857e91cf 0x127414a88e70476 0x1a2c2d8864f0d3a 0x12cc23888b11202)))))) (q (q (q (q (q (w 0x240e17984089203 0x159a484c1730475 0x242e124820d11de 0x242c3cb80a31201) (w 0x12cc4818829088a 0x11ec29985351062 0x20e44158835057e 0x160c2c085451142)) (q (w 0x15d445885770b0a 0x9dc13d84e6857f 0xafe2ba82bf1143 0xb54480c1510999) (w 0xac425784a7066a 0x1e8a486c5830b02 0x12cc2a280ad1216 0x2434439858110fe))) (q (q (w 0x160c43e84931066 0x161415f8853088a 0x243604d83fa9217 0x1e8a487c33505a6) (w 0xf7c10686f70142 0x244625988e30ace 0x1022489c0530d99 0x242c42189158706)) (q (w 0x242e15f88330aee 0x5248bc0250675 0x227a48cc025006e 0x247619d891b8622) (w 0x247e1e180831232 0x77c34e88ff0f45 0xbbc34580150b62 0xacc43982931222)))) (q (q (q (w 0x111448f82b10552 0x124c2a1840d1086 0x1d642a985770a8a 0x21fc2c1887d1002) (w 0x20cc2c288530b02 0x5247fc90b057e 0xaa4159829305de 0xc4448b80149223)) (q (w 0x247e400875905de 0x1a74490c69f0cdd 0x12cc2bf85131247 0x91c0d48873124b) (w 0xb543e086cd094e 0xcec11e833f06c2 0x247c1808293006e 0x14dc42184451222))) (q (q (w 0x242c47f8383070e 0x20043ac85530926 0x160443f858310fa 0xafc419858510a6) (w 0x1034143830091ff 0xdc48c809507f6 0x243c1e1891b0676 0x11f429982b10786)) (q (w 0x1d64400883311fe 0x16142c08493057e 0x63a15fc5530aee 0x48c09f87830496) (w 0x83425887a3095a 0x238c2b4856510e6 0x16c42d485d50d1a 0x6a4230863b0c7a))))) (q (q (q (q (w 0xd8414948ff81b2 0x1b34487c35b1217 0xcd401e833f11fe 0x20042a28493067a) (w 0x171e2e3810c9223 0x15941b784b911f1 0x16a4311868d076a 0x118431d863d0b62)) (q (w 0xc0c1ad86cd01b2 0x124c19f82cb0526 0x20043ff87570a8a 0xa5422383cd10be) (w 0xaac18e82929237 0x16a434688e310e6 0x124c06c84610c7a 0xf3448988010a8a))) (q (q (w 0x24c3d1431d888e 0x247e108820d0dee 0xc74493c3551225 0x210c488891b0672) (w 0x154c2bb85750812 0x21fc1e6858310fa 0x161442984470b02 0x22c065431d857e)) (q (w 0x3cc14982ef002a 0x1c7c15582b50dee 0xd5443982110d9a 0x1a2c23088e30ad2) (w 0x1d642a284930c76 0xbbc14940cb9002 0x16c431183b881e7 0x154c2bb80cb1237)))) (q (q (q (w 0x21fc1e6858310fa 0x161442984470b02 0x32e14a831d057e 0x32c494c0d1019d) (w 0x23fa065c31d0666 0xf402786cd06aa 0x12b40a187a29257 0x238c2b48873041a)) (q (w 0x118431e85a90d1a 0xd8416a86cd01b2 0xcec19f83110526 0x20042a284931256) (w 0x91c06c88e49257 0xcfc1b087c10d9a 0xe419d8293047e 0x2004249803705de))) (q (q (w 0xc442068300925b 0x23fc489492f9002 0x24bc19d8927007a 0x151418e80cb125a) (w 0x160c43e85530aee 0x111c2c0887f079a 0x32e15f858510a6 0x1f042d8824711d5)) (q (w 0x247c2b4823d0d16 0x160443f83cd0a8a 0xafc2c28853088e 0x244218ec0cb0a6e) (w 0x16b434948eb9256 0xed4439862b11c6 0x15144758295056a 0x103a475c447079a))))))) (q (q (q (q (q (q (w 0x23ac00a88ff85ea 0x32c1b6831d0716 0x200443e887f10a6 0x16142c185810eb2) (w 0xafc1d885530aee 0xcf445282bc8197 0x13ac273803508f6 0x238218ec00305ee)) (q (w 0x1b2c3d080d9041a 0xc74016801491d7 0x24462ba88b10762 0x139c2a182f30715) (w 0xcec176890a9227 0x19a2485c04f067a 0x13cc2e1891f8d12 0x144420c8927821a))) (q (q (w 0x16c431d866f08be 0x24ae123857f0d3a 0x9fc279891f0c0d 0x167c2f98244923f) (w 0x24ac122c10d0b86 0x111c06c81a906aa 0x67a2cfc76310d6 0x24ae09e85f382e6)) (q (w 0x8fa496c1270315 0x167c424492f82be 0x239c273493185e6 0x2164369893109d6) (w 0x16142c18581110a 0xc7400a89111216 0x15d445882bf0762 0x239e24985530196)))) (q (q (q (w 0xd54462c8c511c5 0xcd2498c4b30352 0x239248cc33b1232 0x111c48c8933867e) (w 0x139a48cc0d9079a 0x15d417984090a66 0x18449549358aee 0x1e143e187a51257)) (q (w 0x1e0449587be926f 0x24dc1aa893111d6 0x246412582470492 0x160c2a28447079a) (w 0xc7400a89111216 0x154c2ba88b10762 0xcfc48b48eb8926 0x1a342d486710a26))) (q (q (w 0x235c33749198352 0x1bbc04e879a9257 0x238c2b383d3041a 0x215446888511232) (w 0x16142c1854511d6 0x22c41d8831d002a 0x8ea468c9110aea 0x1ad40b988eb83ba)) (q (w 0x91c12486b30d6e 0x16c434e857f0496 0xf3425985650d16 0x1b1436786cb088e) (w 0x160c2a288e711a2 0x54488890b0b0a 0x22c415f83b1063a 0x124c2a980cb0aea))))) (q (q (q (q (w 0x5442e684cc91a3 0x129c25784e90a86 0x24441c588d108f6 0x154c2c185810926) (w 0xc7449a88b10aaa 0x15d415f83b10196 0x239e0d2825e91a3 0x150a488c3550e41)) (q (w 0xa4c2e68919810a 0x124c23d84e705da 0xc7445885550aa6 0x24a218ec5750762) (w 0x63412f8937807a 0x16c42d485d50bf2 0x8342b4868b0d1a 0x92c0d280a30f42))) (q (q (w 0x21d40af85450f02 0x24e62c088790b06 0x1e8249dc8ef0ad1 0x84410686f50126) (w 0x1efc123893d9276 0x111c1e6893902e6 0x16042a2887910a2 0x8f249cc31d0b0a)) (q (w 0x15142d1493f83c2 0x1e9404986f89283 0xf34108820d1282 0x250622389390b06) (w 0x18c02988d50f11 0x24437e48d5807a 0x250405187a90416 0xa5419e49418b02)))) (q (q (q (w 0x176c1e788d50772 0x16ac37e84e50c4e 0x1a9404885430b52 0x15fc04180850d46) (w 0x2214223815f0b0e 0x15fa46ac5810b06 0x1a2c2d8869d088e 0x250446a83cd0ad2)) (q (w 0x24c3cd48d58a8a 0x159c1e9820d0dde 0x1a742d8868b11c6 0x22cc42c85450afe) (w 0x160c2c288550b02 0x161446a883d0896 0xc7649c831d126a 0x92449f80a30f19))) (q (q (w 0xcea18ec31d048e 0xa5435b805306c2 0x1f0c1e688f51262 0x16043dc87bf0f8e) (w 0x168a46ac5850b06 0x91c1e6893d048e 0xd843694931888e 0xf414a833b0b3e)) (q (w 0x694093818f0946 0x67c0a581488b3f 0x167c3c480630336 0x176c05188790f52) (w 0x1a942d485ab0ca2 0x24c4424857f0d46 0x111c12380050a8a 0x1e94106893a8b3f)))))) (q (q (q (q (q (w 0x167c44283cd0146 0x167e1238545088e 0x83409182070f35 0x19442b3849f0412) (w 0x1a8c2d885a90d16 0x20f4225857f0d3a 0x215442c88511166 0x151446a82470b3e)) (q (w 0x22c42c285830b02 0x8ec2ba84e908e2 0x11ec29a82ed0526 0x234418e84e909d6) (w 0x15d415f85530926 0x32c45080cb126a 0x9342bf40cb8aea 0x244a15fc78f0f5a))) (q (q (w 0xafa18ec7cd1232 0x1b8a15fc1df03c2 0xd5423080d5012e 0x54156890b0d72) (w 0x1a7431e831d057e 0x1a2c34685b10b52 0x1f7c2a287db11c6 0x1f4c22287370b06)) (q (w 0xbb414982f7126a 0x1f343ee857509ce 0xf341d884930aa6 0x32c3ea85810fc6) (w 0x64218ec5850b0e 0x16c43b785d5049e 0x1a2c0b5803d0f5a 0x1594090833b047a)))) (q (q (q (w 0x12c40a882d50246 0xaac2e684a7095e 0x15542a283cd063a 0x16043f185850faa) (w 0x13a40af82f70e6e 0x15d427382ed0526 0x161c06587cd0fba 0x118218ec4930aa6)) (q (w 0x150a2cfc35501aa 0x242c00a8387057e 0x1a7431e859f0d72 0x1a2c34685b10b52) (w 0x1b8c3ed83df11c6 0xaa446988a9094e 0xbb4149831d0fa2 0x151424984e705ee))) (q (q (w 0x1f7c3e685530aea 0x1cdc2c087e30b06 0x1f7449a87d3088a 0x16142c380cb0faa) (w 0xc76127876e857f 0x1eb419d80550afe 0x1394149823b06c2 0xcd22e6c7cd05da)) (q (w 0x17363e685cd121e 0x22542eac0630339 0x1ae41aa85130342 0x19c424f81230b9a) (w 0x16c42d4864f0d3a 0x23d4345868d052a 0x11142a2849311c6 0x1b8a2e6c4b308e2))))) (q (q (q (q (w 0xf7c3e8868d8136 0x14d43ed85cd079a 0x24d43e982bf08f6 0x1f543ee87df0fc6) (w 0x16142c185810196 0x1e32065c5530b0e 0x20a215fc2470492 0x20f22e6c445088e)) (q (w 0x17362e6882b0896 0x22aa44ac91d0679 0x5840c648a98966 0x92c123876c9157) (w 0x23462b185129163 0x18ec337825f08c2 0x50425648d38bee 0x4240f0801491ab))) (q (q (w 0x20a415888409217 0x246610681f69227 0x193a48ec1f10ab5 0x24d628689319242) (w 0x12a249cc1e903c5 0x1f6c25f893d827e 0x1f8c3ef876f0f1e 0x250e27a84e69283)) (q (w 0x1e5a4a2c09b0eed 0x204a4a3c0990136 0x2526067809b00c6 0x524a5c063019d) (w 0x1e524a6c7ed0e8a 0x524a7c76b00c6 0x1e4c397895180ae 0x25443c549538ed6)))) (q (q (q (w 0x19024a8c7691022 0x255e2fe89558c86 0x7f230fc6750c3d 0x190c3104959846e) (w 0x179a2eec5dd0c43 0x1a7c318495b8b52 0x1fbc3a380148c63 0x1da440880148e8f)) (q (w 0x1f3439b801492bb 0x1d2c3f9801492bf 0x1ec439980148e97 0x25861ae82928e67) (w 0x25824b1c2b10669 0x1a8c2bf4961883e 0x10cc217829292cb 0x259e17a87ce8867))) (q (q (w 0x25a621482eb081d 0x176a46cc3e711b1 0x17ec0c7896b8b56 0x1d2c02c881692db) (w 0x204c02c801492df 0x25bc22387ed0e8a 0x1124227882a92e3 0x26c4b8c97112e7)) (q (w 0x18c3bd49758122 0x111c3e84977902e 0x18c3bb49798faa 0x25ee4bb84471026) (w 0x205c3a582f50075 0x1ddc223877a92fb 0x26061ab829292ff 0x524c1c7d90f9e)))))))) (q (q (q (q (q (q (q (w 0x261614987518ea2 0x261e13b82790811 0x262642d84451095 0x25324c5c69f0bc5) (w 0x262c2fb498d8136 0x189a4c8c1fb131f 0x1a7c31146278d1e 0x524cac68b1327)) (q (w 0x1a924cbc7930e5e 0x15fc2ed89998cea 0x177a4cdc18f0bb7 0x26760c785df8b5e) (w 0x20e230ec6270c39 0x267e3e88797041a 0x1ea2214c4290525 0x26863cd8797079a))) (q (q (w 0x188a4d1c9930c75 0x83442c48b7916e 0x17024d2c79b0faa 0x17be08685ef0d32) (w 0x16b62d6864108bd 0x1eaa4d3c059019d 0x18c0cd49a98b0a 0x20bc3a281209357)) (q (w 0x26b6301827e8e8b 0x1da643887690241 0x169e08685a70b91 0x33a2e4c167047d) (w 0x9443b789af80ae 0x26c6048878f12be 0x14f24d9c09112bd 0xcf24dac48d0926)))) (q (q (q (w 0x26e620989b78782 0x26ee3a584450e8d 0x26f63dc84470f69 0x26fe3bd81710e95) (w 0x1dd24e0c05912bd 0x1f3a4e1c05900ae 0x9443b749c19382 0x257c1248996938b)) (q (w 0x27260b984ea938f 0x10324e5c47b09d1 0x1a7c30d49cd8842 0x18ca4e8c63b139f) (w 0x11ec2a146338d36 0x27561b1888693a7 0x275e09b84c30959 0x12844ecc8fb0c51))) (q (q (w 0x22bc2f349db8772 0x277613a82bc915f 0x67a4efc13f0959 0xaf401c89e1827e) (w 0x278e02d833b0672 0x279643b83731081 0x1f7a4f3c171033d 0x162c2c787e30966)) (q (w 0x9d413d84ae93d3 0x27b625984a093d7 0x84a498c9310a25 0x8fa2f7c86b0bde) (w 0x1dcc00a49ef82e2 0x1d0400a49f18e56 0x11cc42947418fd2 0x1234249853a93e7))))) (q (q (q (q (w 0x27de0b8819a93eb 0x4140a349f980b6 0x1a9e32186a6828f 0x1e224fdc5ab0ce5) (w 0x14024fec777079a 0xdaa4ffc4910632 0x196a500c289051a 0x280e345865b8d3e)) (q (w 0x1434502c8c30ad5 0x282615a833a940f 0x97a505c1a304bd 0x25b62be81a312da) (w 0x283616f836d0825 0x19ea507c44710b5 0x76c11e467b8d1e 0x16be2d7867e9423))) (q (q (w 0x25b233fc05f0029 0x71c11d496d824e 0x104a50ac15f1427 0x15aa50bc27704f2) (w 0x7a411e4a198d16 0x287612187b49437 0x20f250fc1c70479 0x165a510c817089a)) (q (w 0x42df8a238d2e 0x166c0004a25821a 0x14c35b459b8b3a 0xf7c2b4459d8f66) (w 0x19e634d8678944f 0x1ba2514c1610321 0x1f72515c7cf01d2 0x2516c87f041a)))) (q (q (q (w 0x27722cbc5990b2e 0x38c06745998596 0x28c6016833a945f 0x23c60fd88f10ad5) (w 0x166619e85990671 0x8f2519c18302fd 0x83437e4a358106 0x5843c44a378416)) (q (w 0x8343b74a398f8e 0x11244114a3b8ed6 0x11243ca4a3d90ae 0x11244124a3f8f36) (w 0x112442d4a4190b2 0x112440a4a43904e 0xa4a510ca21088a 0x49c0c84a4586be))) (q (q (w 0x25e410586ea948f 0x289e1078a269493 0x128a525c0870479 0x123423f4a4d824e) (w 0x16ac2f4447f8216 0x83c07486ee949f 0x294642c81f5134a 0x13b2529c2f30679)) (q (w 0x204a52ac035006e 0xbcc52bc817088e 0x97a52cc9730b9a 0x69c2894a5b841a) (w 0x12cc2b54a5d86aa 0x298627a84e894bf 0x17ea490c9210c35 0x144a531c6730b56)))))) (q (q (q (q (q (w 0x8344064a05940a 0x72c2984a658f9a 0x10a6212842894cf 0x11243f44a698812) (w 0x25cc52b4a6b8fe6 0x291e2be8a4694af 0x1032536c42d0819 0x19d43304425884a)) (q (w 0x29be0a5819a8cc3 0x136a527ca4f0ca5 0x1a6c32e4a7182c2 0x1d2c22487408cbb) (w 0x29ce1af833a8d37 0x63253ac0e30e25 0x10b4389492b9256 0x28fc02c867e94ef))) (q (q (w 0x1ee233fc7930e5e 0x7da397c7b30892 0x11143dc4a79824e 0x11144204a7b8f6e) (w 0x11144214a7d90a2 0x112440e4a7f90a6 0x11245154a8190a2 0x2904528820d041e)) (q (w 0x258620e89609457 0x294602f806313e1 0x15aa541c2f30825 0x15f44634a858962) (w 0x1e140d186ce918f 0x2a260c481a5150f 0x7ea543c897150d 0x264c3374a8b8246)))) (q (q (q (w 0x2a3e2c287e4951b 0x83c3f1497992f2 0x2a4e0f8822e9523 0x1c2a54ac3830825) (w 0x1a3c3284a9781ca 0x2a6e158833c9533 0x1f3c3e6835d1305 0x2a7620f82929307)) (q (w 0xce254fc46d019d 0x11cc47e4aa180c6 0x17b42d785309547 0xcd22d7c1fd08e6) (w 0x17c4e04aa58552 0xc4c20649c18f9e 0x2aa654787d4954f 0x111422489670fa5))) (q (q (w 0x2aae08d81c492cf 0x62c24f84d30a1d 0xf8c1f48292955b 0x22be457818a955f) (w 0x1eb2558c115045d 0x5843d64ab3847e 0x2ade20e8a9c956b 0x1eb24cec99d0d29)) (q (w 0xf4c2b44ab9847a 0x70c08a81c09577 0x259c02c89b68383 0x1f3c39b87cd1196) (w 0x259c20987d50892 0x1cdc3e687d51196 0x1f6c23987dc8387 0x232e23480ce8e6f))))) (q (q (q (q (w 0x70a4b3c3830819 0x262c33741c3951e 0x2af62228aa8936f 0x2afe2508a4f03f5) (w 0x19bc2ec86531559 0x17a42d885a90b56 0x12cc0fd85e30bce 0x16a6093857d041e)) (q (w 0x70e0e18abd0fa5 0x104a2d5c175033d 0x280c2b545b185f2 0x179e33084da8bb3) (w 0x26020e1c1c312f1 0x24ac288497986ba 0xd9402983369257 0x2606031833c866f))) (q (q (w 0x297a501c3630669 0x26762be8127133a 0x27ac25381510289 0x2034107899d0ffa) (w 0xf141f587930dce 0x1cf41e180ad0136 0x4c4f8827b04ea 0xcf401e8009001e)) (q (w 0x27c45018805034e 0x1fb419b86bd1302 0x4c13a87ef0896 0x5219bc009001e) (w 0xcda36dc6e70db6 0x20fa19bc27704f2 0x180a4cec81b089a 0x180e13f80011446)))) (q (q (q (w 0x2892511c045019d 0x2af60928aad8392 0x12cc0938931093d 0x43e08780149263) (w 0x2b063a3844d0e81 0x209a561c4710a79 0x113c3bb4ac5889e 0x104c19b4ac78eea)) (q (w 0x7f219bc27704f2 0x22be093857d115e 0x2b263bb844b0ef1 0x114565c0ef019d) (w 0x11f6246847c959b 0x2b3e40f844910a5 0x2b463ba84490ef5 0x110a569c2cd0571))) (q (q (w 0x1182220c441051a 0x190c33b444386aa 0x2b5e0ee823c95ab 0x103456cc3ad0a75) (w 0x5dc11f4adb86fa 0x2b7e179833495bb 0x263e0fc898f04bd 0x150a553caa70825)) (q (w 0x233422e4ae183ba 0x101431986a095c7 0xb843014ae58afe 0xb5416584ac95cf) (w 0x7b429b855895d3 0x137411b85308a6f 0x104c272824295d7 0x8c168803295db))))))) (q (q (q (q (q (q (w 0xee44d184608047 0x2bbe2c087aa85a3 0xdd61ba836f0c05 0xfd61fb83f50525) (w 0x12cc1ef88df0ad5 0x237e2c0885887ef 0x3840674af190b6 0x2bd6065853e95e7)) (q (w 0x1902537ca6f033d 0x110c454864195aa 0x1dbc359835501b2 0x2b5607380ce9153) (w 0xbac45d4af780a6 0x2be602980ce9177 0x154c3c54afb81a2 0x11844e8832495fb))) (q (q (w 0x2c0627a878a95ff 0xd142864b038f0a 0x2c1e1a18460960b 0x14ea584c3df08b9) (w 0x2c3626f8b0b95fa 0x1a9e2bf86a70c55 0x9fa350c6a10afd 0xbc254460d8c1a)) (q (w 0x2c460bb88ea961f 0x12742bf89990ca5 0x1b724ccc7850966 0x16043c54b138142) (w 0x15cc2c484ca962b 0x8fc0f18939022e 0x14ec29f84e10106 0x15aa265c54f07ca)))) (q (q (q (w 0x1e14259849d11e6 0x23242f144e18f02 0x2c5e02c833c8bc7 0x1cac04183bf002a) (w 0x2c6657e853f0ee6 0x28ec58dc5870f15 0xf0c14a8b0109c2 0x2c7e04d86dc963b)) (q (w 0x2c6458e8b2187be 0x1e2457e853b08e2 0x2b4395877f0996 0x2c662c2878a8997) (w 0x12cc49ac9350939 0x2c8e58c877a963b 0x270c00a44cb8996 0xc7c3b9872b0106))) (q (q (w 0xaf419e8afd0a7e 0x281a265c7730996 0x2c0c503c4b3068a 0x1b74277876b041e) (w 0xf943bd8789015a 0xf0c1e28aaf07ce 0x1e0414687730efe 0x1a74464845a964b)) (q (w 0x12cc1a289349193 0x18ae321862a926b 0x13bc14e89351605 0x1a042a488e2964f) (w 0x191c33a86970d22 0x24d428684790ce6 0x1dc43c284b3068a 0x13bc267877d0e52))))) (q (q (q (q (w 0x5dc48546818726 0x27f45808680926b 0x1e243bb829d0a42 0x9542c9876e8d03) (w 0x19bc352850f0afe 0x193c329869f0cea 0x1e1427084b3093a 0x14ec2388b010f02)) (q (w 0xa7422684ef15fa 0x2c54340877b0f12 0x1dcc15d8b250eee 0x1e043bc84cb0eea) (w 0x11bc217878a84ab 0xcfc1a486b301ee 0x193c34f866f0a1a 0x2c0c1e284b3093a))) (q (q (w 0x1b7457e853b08e2 0xa74277825507a6 0x2c54340877b0f12 0x1dcc15d8b250eee) (w 0x3de3c084cb0eea 0x3da12ac0eb0161 0xbdc00a40f78826 0x10be1e182bb0106)) (q (w 0x143207bcb0d01ed 0x1e1425988e31186 0x18042f644cb8f02 0x15fc0fc86a90bdb) (w 0x230e01b80ce8d03 0x1e2a581c20f0d01 0xb41e14425884a 0x2ca606b8ae2964b)))) (q (q (q (w 0x2cae19c80290669 0xacc596c0250679 0x83c057876a965f 0x1dec36e8789140e) (w 0x2abc1f383e50eea 0x1dfc5928b2f078a 0x1e221f3c28d0ee6 0xcf414a8581163a)) (q (w 0x2cac19f836b009e 0x1e143c0828d09de 0x16043c44a0789ea 0x281c3ba8b27163b) (w 0xf9c3bb877b0f02 0x1e142a9853b08e2 0x13bc3c080f709ea 0xf9e2c089fc81ef))) (q (q (w 0x2c343c5858501ed 0x1e141a284ca81ef 0x13d623d8b0a8997 0xaec1e140f781ee) (w 0x2cac15e42bb964a 0xd1428842bd866a 0xd449a8178940f 0x2c3627d878a9617)) (q (w 0x1dcc07b8b278526 0x2a341da40f78efe 0x2a361a2829d0a1a 0x19cc33a8629076d) (w 0xaf419f8b318a1a 0x1ddc4fe8a8d0eea 0x12cc586829306f2 0x1dfc3c28b150f12)))))) (q (q (q (q (q (w 0x3dc1b684ef0ee6 0x2c043bd84450f02 0x11e42a488f4961b 0xcec3258685052a) (w 0x1acc305804f0c72 0xd3c1aa834b04fe 0x1df43948771067e 0x5459887850f02)) (q (w 0x12cc546877505ee 0x1e1458a878913fa 0x13bc26785210e56 0xe041c9844506da) (w 0xc5414983790eee 0x1e0407b877f0ee6 0x23d63bd8b0d1602 0x23d43bc837d164d))) (q (q (w 0x23d63bf877301ee 0x23d2491c9230afd 0xde459348f59632 0x2a3607b87730efe) (w 0xeda586c4b30939 0x103a598c63d0c4e 0xdf414983150636 0x2cd609c84a89667)) (q (w 0x74c29e4b37898e 0x181c13f4b398aa2 0x4e449a81e28c0f 0x1dcc3bf8b269677) (w 0x5417b82b8964f 0x13b425384a9005e 0x2cf608a8185099a 0x12a40e982b50289)))) (q (q (q (w 0x2cfe2668121094e 0x129c25482b51675 0xae259dc11708f6 0x2d0625384a9005e) (w 0x4ec5a1c2b5095d 0x118209dc2f7002a 0xcfc061863b01a2 0x2c2c31183390d3e)) (q (w 0x12bc14a82b5076a 0x11ec2768b3b02a2 0x4ee23d8b3f0276 0xa5433a86290769) (w 0x54428684af0ce6 0xd145a084b1099a 0x2cf4382813b0eea 0xe8c3bb89fd0a7a))) (q (q (w 0xe041bc83a7074a 0x1dcc3bf872b164e 0x11ec07b836d09de 0x111458a878511ea) (w 0x129c48084ae8277 0x4ec59987788c47 0x4ee3bf80f70ee6 0xe0459e85850a01)) (q (w 0x1dcc3958b27051a 0x4ec3bd8a8d01ee 0x2c5447a877f08f6 0x15343c540f79602) (w 0x182e305827e8277 0x12742a284710a75 0x1a3c345865111c6 0x12cc34e86a30d3e))))) (q (q (q (q (w 0x150c0f6855a8ca3 0x24d457a46738a76 0x1dba347c4cf0ee6 0x15fc458869d8b0e) (w 0x194c33a86a50d1e 0xa5448683c28d1f 0x139c238868f093a 0x3dc1768b2f09d6)) (q (w 0x11143bf87730526 0x199c27946a38ef6 0x191c2a286970996 0x1dc423884790a76) (w 0x133c290877d0e52 0x118412b869c8997 0x193c34f857f0c76 0x12cc328849d09c2))) (q (q (w 0x1e141a284450f02 0x1a8c48682ba84af 0x2c543c484b30ee6 0x16143c587810f0a) (w 0xbc453444e18f16 0xd6c2c388a889e7 0x1e043b982ed057a 0xa74265825686b7)) (q (w 0x1e044fe835b0eea 0x1de43c487850606 0x1e2c2798ac90eee 0x1dea1adc77f0ee6) (w 0x13841ad84cb8b0a 0xa4c3c584f30ef2 0xd6e58a877f0ee6 0x2512270c8c90afd)))) (q (q (q (w 0x160c3c544f38762 0x117a1adc35b0c9f 0x18d2328c32713a2 0x168c3c246358c86) (w 0x1a764cc87808c87 0xaea321c6430f01 0x1dcc5688ac707c6 0x2326029836a8d47)) (q (w 0x194c33a86290771 0x1e043c284b3093a 0x1e0414e82568ca7 0x84406b83f684af) (w 0xa5419d86dd067e 0x1ddc329805315ee 0x16143bd88a90ede 0x160c3c085870f0a))) (q (q (w 0x1dec4fe82570eea 0x11c43c585830b0a 0x1ddc58a87890a76 0x139c01c82fc84af) (w 0x2bf412b465389d2 0x2c343c2425786b6 0x84458946758f02 0x13aa454c76f1476)) (q (w 0xa5421786750d1e 0x1cac15d83c3164a 0x14fc12b80f70ee6 0x11c458a87890b06) (w 0xd6c3c585530a76 0x95c1d4857a84af 0xd6c07b878b0aa6 0x95c212877884af))))))))) (q (q (q (q (q (q (q (q (w 0x10743bd425786b6 0x1ddc56484471206 0xd454f8338884b 0x20c217801509d6) (w 0x1dcc39583e3164a 0x1de2217c6a3084a 0x19d63bd84451506 0x151423888bd0939)) (q (w 0x14fc2a184b3052a 0x10bc3c283c31152 0x19d42c783e30b26 0x3dc12b86a3084a) (w 0x1e0458a878906b6 0xd6e19f851284af 0x2262212c29d0649 0x12c42b2442f853a))) (q (q (w 0x1e243b98b4113fa 0x1a3e15883c28ceb 0x1c1227ac4f504ad 0xadc00a807f0192) (w 0x186c34f868b0cea 0x1cac31182951132 0x1dd43c287730efe 0x150c29d85450276)) (q (w 0xa4c18982ed0c9e 0x1dfc58c877b09ea 0x139c01c82df0ee6 0x3dc12b89cb08f6) (w 0x4ee105825e80ff 0x11f212bc27b08fd 0x4240f3447d8216 0x516082814483cf)))) (q (q (q (w 0x15621c5c2790715 0x42c240447f8926 0xae613a82b88903 0xe3a0f2c10903c9) (w 0x41c0bc438f84f2 0x5ee083817a82f3 0x5f20bfc10702fd 0x9dc17e417d820e)) (q (w 0xe3613c838c85fb 0x5221c8c2790721 0x4240f14149820a 0x13d6249891c83c7) (w 0x6022acc4930ab5 0x9dc1804181820e 0x13fe24884fe8603 0xbea17fc27705fd))) (q (q (w 0x123c26642fb84ee 0x14062488500899b 0x27a22adc1091271 0x94c543461b8b26) (w 0x1a7e02c8a508ceb 0x2b4a351c1071465 0x124c29b472b84ea 0x12ee24384ba8a6f)) (q (w 0xa9a2a4c48b0a91 0x9bc17442a784da 0x59607f816485d3 0x152a25ec4870979) (w 0x3f4096454b8916 0x58e07f8162825b 0x4ba098c0fd0261 0x9b4152412f81fa))))) (q (q (q (q (w 0xa8e13682a2854b 0x11d223bc10308ed 0x40c23c44758206 0x16ae02b85aa88f3) (w 0x17ba454c2491231 0x16446545ef8ec6 0x232e00789e2917b 0xb4247ac0ff1449)) (q (w 0x9bc57342d1888e 0x240e2248afe9203 0x21bac27106e9 0x169400045a18b42) (w 0x16962df810c8003 0x4322dfc5c10219 0x171408645c18b86 0x170e302827e821b))) (q (q (w 0x15fa13fc60904fd 0x1a942bf45c58d52 0x16de30085b68aff 0x191a2ddc6010b75) (w 0x1a5c30746018d2e 0x16ce34b85b28c0b 0x17422e5c6970b95 0x1a642df45d18d2e)) (q (w 0x170e34c85c28b7f 0x181a2e0c6890b81 0x19b408646078d12 0x9fe336827e821b) (w 0x184a2dec6390b79 0x18e430c46098c72 0x168631c85a08c1f 0x17c2305c6390c15)))) (q (q (q (w 0x17d400045f18bea 0x41608280148003 0x52089c1130029 0x3ec00a410b8216) (w 0x41e083801481f7 0x52084c1090029 0x1cec00a41118222 0x184e3a780148beb)) (q (w 0x5230cc7550029 0x1d7400a46398ec2 0x19b638180148c8f 0x52344c7650029) (w 0x1ac400a46978eb2 0x1e0038120802b 0x482006c00d0241 0x1cf409040118022))) (q (q (w 0x11de13984768243 0x11e223ac27308e9 0x121423b447984e6 0x11d6242847488ef) (w 0x1d4223cc48508f1 0x9ec23e46998ff2 0x120624684808d4b 0x42a29bc3a50a6d)) (q (w 0x1ce407d410b84f6 0x17d613585f481f7 0x482309c7f70c25 0x25cc4bd41218ff2) (w 0x18663fe86188d53 0x191a31cc8090c71 0x1c3c3364647900a 0x1a2640686888cdb)))))) (q (q (q (q (q (w 0x5234bc8010d2d 0xc46540158d7a 0xf441e4860a8d63 0x42415b838a8793) (w 0xb9c21243d1810e 0x1c0e100855a884b 0x1cee00680070211 0x17da25bc4b711f1)) (q (w 0x26541db473d91da 0xbac15e474f8ad2 0x1d461d18ad8857b 0x1d5629e83a50a85) (w 0xc023acc03d019d 0xcec19a875d806e 0x165c05f81628ec3 0xc3c30589ad0ba6))) (q (q (w 0x1374202829f052e 0x198431a832509ae 0x1df42bf88e90c3e 0x174e17387290ee2) (w 0x180e14f82970c05 0x1d9605480a30215 0xe2a465c0850715 0x43264919810e)) (q (w 0x24e601a817c923b 0x15aa4a2c73d04bd 0x27c2460c25f1182 0x25ee0068011000e) (w 0x265625881230959 0x10324ccc1c71585 0x278e1db89d186da 0x27c24f4c37d0819)))) (q (q (q (w 0x1402519c0a90146 0x29a62768a51830a 0x83c3a74a8789ce 0x16fc32b84ba8e9f) (w 0x2a3601b89f08caf 0x103a54fc2f3081d 0xddc2064ac385be 0x2a1e1798a86958f)) (q (w 0x298e12f8a630a25 0x174c44c829f06e9 0xd14394877d05ce 0x25ea2e9c8e90c42) (w 0xb9c572497b8efe 0xa9e00e82a69593 0xa4a270c34509c1 0x1012569c4390876))) (q (q (w 0x18441534ad986da 0x114c2e18327064a 0x2c844fe4ae587b6 0x2bd63c484e115cf) (w 0x1ddc57bc373076d 0x118406b86dd09e6 0x2bf61ed88f889e7 0x2bd420c841709e6)) (q (w 0x18ac1a285870ede 0x1e243c588e912aa 0x13ce3be87710e52 0xa5457fc36d0785) (w 0xe3a580c899080a 0x5121c7c3c3010a 0x35c58f4b0b8142 0x2c7e32787849627))))) (q (q (q (q (w 0x2c6c3b744f389e6 0x2cce5738788964f 0xa9e19382a70649 0x2c7a589cb130edd) (w 0x11ec3394af595ea 0x2cee14f83b8963f 0x139a59ec8cf0f05 0x160c3c24b3f88f6)) (q (w 0x2d1e20a80c6968b 0x2c4e23085871625 0x1e141a288e912aa 0x1e2c2c18b330f16) (w 0x2d2e2a485649693 0x2d361da83ff1131 0x1e0423b85d31679 0x1df4305864b0f0e))) (q (q (w 0x2d2c258829d0ee2 0xa5414b827f0d06 0x189c45f8621169a 0x1dc43be896511d2) (w 0x1ddc5a284170832 0x1e242798b331692 0x14f213fcaf50f16 0x174e0e984f38aaa)) (q (w 0x2cce18583070649 0x106e30386370835 0x189c3bc841513c5 0x9fc3bb89fd12ca) (w 0x13dc17884e68c6f 0x1e141a28b12967b 0x23a44aa86370c9e 0x2b0c5724b138f16)))) (q (q (q (w 0xec420a87710efa 0x2b0e474862107aa 0xc1c15386090b8d 0xec4394877d1586) (w 0x23a4310845307b6 0x1de431b87891626 0xc3c48f42a784fe 0x2b96259850d1587)) (q (w 0x1dc43be84cf168a 0x135a5a2c78b0f12 0x23e45a4c30f060e 0xa9c5a2878308e6) (w 0x1a842bf865d13f6 0xf6c39487710efa 0x1e24589845307aa 0x105431b89670f0e))) (q (q (w 0x196213fc27f0ef2 0xabc1e142a78b4e 0x2c4e4ab845c8c6f 0x31a5a2c4290819) (w 0x9fc57a4b4d885a 0x2bd620a840c84ff 0x103a5a7c2df0825 0x7b423f4b5185f2)) (q (w 0x2d4e0e7823c88ff 0xb3e25782cf0951 0x11725aac5770a75 0x13bc2bd4b319662) (w 0xc4c3294b578a8a 0x7e2329c47b167e 0x17dc12f4b59838e 0x27c04a89f096b7))))))) (q (q (q (q (q (q (w 0x2b6616f8ad896bb 0x14025afc29d0769 0x5be27684e702de 0x2d8614482af071d) (w 0x103a13fc27f1645 0x7741034b2385fe 0x2d962d3868696c7 0x10ae21584270525)) (q (w 0x139c276831b14a1 0x9fe2c0827e94a3 0xd142d6c5ad11d1 0x9fe13f878a96cf) (w 0x14c25b4c02f0289 0x2da42534b6b93a2 0xb1c47c4b698952 0x2dbe27b84e696db))) (q (q (w 0xfbe1f783e50525 0x227a5b8c4c5094d 0x58a44fc3a9062e 0x14aa0b1c5a50ba2) (w 0x2d7a5b9c9650cf6 0x150a353c6a706e6 0x18c45804b5f8712 0xc5c1494631939e)) (q (w 0x15440eb853e9603 0x14ec48c853c96eb 0x11e430085a49233 0x2de60f4823a96ef) (w 0x103a5bdc05315e5 0xac42534b7d94a2 0x2e060c2817896ff 0x6ae0d585bf0bc1)))) (q (q (q (w 0x23e2159c2b3122d 0x1244f845bf896a 0x152c295404f809e 0x245e1e783b68bc3) (w 0x258c1598a8d0675 0xbcc5be4a8d8562 0x292e52584129707 0x2e1634780851519)) (q (w 0x2e1e14482a9071d 0x13b45c4c0350671 0x13c5004b8b85ee 0xac4347838f06f6) (w 0xf7c5ae86dc86f7 0x2dbe1768b6e96bb 0x2c2a5c6c9930769 0xf7c5ae86dd0006))) (q (q (w 0x27c405381449617 0x258c19d82f5004e 0x11725c7c1510562 0x151c47c48dd91ba) (w 0x1e14321834f0696 0x190e39487710efa 0x10fa308c5c30c21 0xd2c47c4b918512)) (q (w 0x2e5629381f89727 0x27c403f83810525 0x1dfc3b982b50556 0x2e5e14a849c80ff) (w 0xa4a5ccc2ad13e1 0x2c543c44b9b92d2 0xa3403f8622973b 0x1fe23d877f0512))))) (q (q (q (q (w 0x1aca5cfc4b10959 0x117422d835515f6 0x1e1413f8775119a 0xbdc19c4ba18ef6) (w 0x2e962a7853a9747 0x2b9a5d3c3890825 0x1dec5d08b9d0aba 0xd661ac8a4495cf)) (q (w 0xcea522c35f1549 0x1d7615889630eba 0xfe6143828d07f1 0x2b9a0f0c1e10485) (w 0x182c3424aa58c9e 0x2e76320846095cf 0x2dfa5d0c3cd08c1 0x130c58544bf897e))) (q (q (w 0x2c2e1588b7f095e 0x2a945d4c415153d 0x1e225d5c27f0eea 0x103225fc4bf1616) (w 0xe242064b0b86fe 0x50c15a84ac975b 0x31c05d83fa975f 0x13c1698a010192)) (q (w 0xac417b833d06f6 0x137c2bd40bb951a 0x225431183ab09bf 0x10543bf877305a6) (w 0x137a5d8c2b1067a 0x2c941c78623074a 0x1dfc19e8bb1170e 0x10541588581151a)))) (q (q (q (w 0x9fc3ba878b154a 0xe3c1978b2e871f 0x160454680bb13e2 0x1e2c55284150e0a) (w 0x1a3a05dc27f0eea 0x29405d438f810a 0x14c19d40bb8eee 0x2a362c0862289bf)) (q (w 0x118419f8b8505b2 0x120425388ed0c76 0x1dec3bf87730176 0x9fc3ba82b10f16) (w 0x2ee3c585830eee 0x11843bd86431639 0x1dec3c588ed0c76 0x1e1c05d86438b06))) (q (q (w 0xbdc5ae40bb8f16 0xdec2c0833d0f12 0x1dec1588b850b06 0xf6c572437b878a) (w 0x23b43378b1d08a6 0xdec3c085830f0a 0x105c3b8877d099e 0x1dd4552877b0ef2)) (q (w 0x12fc546437b84fe 0xf143bf82b116c2 0x1e2c34e8b1c897f 0x178234ec78108e6) (w 0x7c24f84b315fe 0x182c30286850546 0x1a7414a82c3135a 0x10643b8877d0f0a)))))) (q (q (q (q (q (w 0x1ddc3bd8aa5082e 0x19e423983c504fe 0x1e044b28a990d42 0x1e0c24084bf0b06) (w 0x1dcc3bb80bb06f6 0x1e1c3c5827f0eea 0x188a05dc77b0ef2 0x19f21bdc4a705b2)) (q (w 0x18ac1db44bf8c56 0x18161b985e191d2 0x19f63bc87870176 0xec433e8b1513f9) (w 0x2e6a05dc77b0176 0x1dfc3b9840d06ee 0x2dfc2578b8f05aa 0x1dcc1588bab0902))) (q (q (w 0x1e2c05d8aa5082a 0x2dc233ec27f0eea 0x10544e8469d8556 0x178405d8aa5151b) (w 0x19f41f3867d0eee 0x1e2a33ec78b0ef6 0x190e3c3867d0c86 0x2d7233ec3190525)) (q (w 0x16043c489fd11fe 0x2ec13f8775082a 0x2a94321877b0f16 0x15ac285825e8177) (w 0x255445f85f708c2 0x190e474896511da 0x1e243bd80ad1476 0x1e142c3876f0b02)))) (q (q (q (w 0x1dec590878b0b06 0x28ee3c585810f12 0x1fc07b82f7167d 0x11ec06589190512) (w 0x1fe2c18581099e 0x11dc5a5850509ad 0x26b430586010d0a 0x22fc32e8461069e)) (q (w 0x259435083ff12aa 0x1fc3c185e111d2 0x125451d877713fa 0x9fc3ba87710efa) (w 0x105c20c80bb0a42 0x1e243bd8aa50ef2 0x1e2c2c187850b02 0x1a144778b4a80ff))) (q (q (w 0x2334230834f0c16 0x105c20c8afc81ef 0x1fc3c084b301ee 0x16042c187890f0a) (w 0x1df43bc8419082e 0x2a943bd87290ee2 0x1fe3c580bb0a42 0x110c3598bad009d)) (q (w 0xa4c155833b119a 0x1dec3bf877312d2 0x2ec3c58aa5082a 0x27a413f877500fe) (w 0x160c3c28aa5082a 0x24cc03f80bb0f16 0x1e2c3bd83e70ef6 0x190428940f79476))))) (q (q (q (q (w 0x225c320c3550886 0xbd45cc47298d66 0xa4c1b088a50676 0xdf41c4804f1176) (w 0xcea027c77f0ee6 0x13c2064361855a 0x1e243c284b30e52 0x1dec2c085870b06)) (q (w 0x1e2c05d8aa5082a 0x1e0413f877500fe 0x1e2c51d83e701ee 0xdcc1da404f8ef6) (w 0x1c140688b4680ff 0x8f2027c04f154a 0x2c6402740bb9216 0x3de3108662809f))) (q (q (w 0x188a13fc4b31189 0x46c280437d88f6 0x4121f3c5750ab2 0x11f2331c02b010a) (w 0x1ca60b9819d0282 0x1e6c22380ab0f2d 0x16942e881648efb 0x12cc25687a082cb)) (q (w 0x18fc4fd85130962 0x111c3d489a108c2 0x265a2e8c7970f36 0x1b7c0678091008a) (w 0x34406c80d70d6a 0xb841ba83b69177 0xa7c16f84130f32 0x264c1948327052e)))) (q (q (q (w 0x1cb4230863b139e 0x160c3d548c58f3a 0xd14499c7a511df 0x1e5c36f83cf118a) (w 0x265c04280a50122 0x14c0228795147e 0x231645d8451007a 0x28ee46d89ef057d)) (q (w 0x2a9635a80e10e0d 0x110a51dca3b132d 0x1e9402286b5119a 0x265c51d87ab0b06) (w 0x18ec2218aa495fb 0x1e9457e80cf11da 0x28ee51d87ab0b06 0x1e5c57ec2f51371))) (q (q (w 0x28fc22284470f32 0x28ec33fc4510cfe 0x12c45d4a3b932e 0x34406c86b5019e) (w 0x2c562c387aa9177 0x26a43cd4b1d8f1e 0x1e942c8878e9643 0x1742597c1a70346)) (q (w 0x161c3d2878f1176 0x2cbc3d585810b06 0x1ad44d4879b068e 0x9c01487950ed6) (w 0xec402f805d0096 0x34c04886de96bb 0x2e16042841296e3 0x1e941aa88ed11a5)))))))) (q (q (q (q (q (q (q (w 0x1eac2c085830f52 0x22ec2238b2f0496 0x2312597c9a90f36 0x2c8459786b516ba) (w 0x16042c289a0918b 0xca400c8a24965f 0x18ec2db89cf00d2 0xd540d484430c8a)) (q (w 0x161459787a50f36 0x1ad45b887ab0b06 0x253c0288077089e 0x1e44462876b12a6) (w 0xec401e879d0e5a 0x1ea200ccb1d16ba 0x2943cb40698422 0x26c36f45b78032))) (q (q (w 0x1ea451d88c587be 0x1e5c45d87ab0b02 0x16dc4d4879b0032 0x254a00cc025163a) (w 0x26822dbc05d014a 0x22ee22887a9118a 0x265a462c47b09d9 0x111c3cb80a50cfe)) (q (w 0xac57785d08cff 0x1e3c0d48451005a 0x33c0688355162a 0x2a9449980190156) (w 0x17465908019019e 0x22ea499c1770485 0x3440058a3b15de 0x2c543c78019019e)))) (q (q (q (w 0x253e4d4879b0ba2 0x1e9416883551549 0x1e5c1e787ab0b06 0x265c04880a50dbe) (w 0x174406780d1129e 0xcec14a89a90f36 0xf3c3cb494f8032 0x2a9604880a50dbe)) (q (w 0x26a43cd85d10cfd 0xdcc17987988cff 0x14fc25387a70902 0x12c42a287a1067a) (w 0x15ac2b483f7052a 0x22fc10882d1076e 0x18f436f87971326 0x21404180a50c76))) (q (q (w 0x1e9451d84610122 0x16042c187a91176 0x1e4c4a7833f0f56 0x1e3c00c80cf01a2) (w 0x26a43cd85d1162a 0x2bb415f494f8cfe 0x1e9c1b988e90f32 0x1514253853f0902)) (q (w 0xedc2b585690962 0x255414a8993117e 0xb443d0863b0c7a 0x8441a283f708c2) (w 0x16042c187a90f4a 0x1e3c06780d10f26 0x253c3ca867f162a 0x1e6c5528083010a))))) (q (q (q (q (w 0x1e5c04886df1352 0x19fe3d58019014a 0x3442c088bb1475 0x2c543c78019019e) (w 0x19fc4d4879b0ba2 0x10c414940198f56 0x344cb467f886a 0x22ee003879f0022)) (q (w 0xeae1d583a10a75 0x8fa026c04d0339 0x11ec1d5494f82e6 0x28ee06480f88757) (w 0x2a965378149033d 0xbc0cf4aed82ea 0x2c761088568962b 0x67a54ec3a91539))) (q (q (w 0x12a2351c19d0d46 0x22fc2b24b21826e 0x2d7607280ce965f 0x232a5b8c0630675) (w 0x264c50c43a18742 0x2e1e18883009197 0x1522481c3471205 0xc5417e4b8f96ca)) (q (w 0x2d2a5ccc4ed09d2 0x1e7c45d4ae795ce 0x1cc0aa80229177 0x1540ce4b4b80de) (w 0x230625988c09757 0x23cc2504bb1834a 0x84425988f38ad6 0x2ed60a881489767)))) (q (q (q (w 0x29a659f847b14d1 0x2ede0eb85510a79 0xa4a5dcc1370331 0x2ef64b48bbb8556) (w 0x104a342c6850a91 0xfcc3774bbf8782 0x2b1a5e0c20b134a 0x2a6424f4ac78852)) (q (w 0x2f160f681e49787 0x170617485c10c2d 0x23c230bc6630785 0x129c25784b10246) (w 0x2f262c1885a978f 0x940844bcb90aa 0x293c2514bcd8106 0x2f3e2ef818c949f))) (q (q (w 0x1a6a5e8cb451485 0x18c3548bd3814a 0x2f560c4805700ba 0x17dc2c188c710a9) (w 0x82c0fc898b1486 0x38c07081c30d8a 0x33c068857d0e2e 0x26c37780ad147e)) (q (w 0x290a5ebca5717aa 0xe0c29f840d0aee 0x2f5c0e381cb10ae 0x295c51080ad147e) (w 0x2f664df823e97af 0x2940558bd70f72 0x25f25ebc18914ae 0x6240488097137e)))))) (q (q (q (q (q (w 0x814121497d863e 0x2ac0528bd897b7 0x263a5ecc7b90312 0x17440d0898f8416) (w 0x42401580a9033a 0x5c40e380830dde 0x173411f823d12fa 0x2f543f9857d17b2)) (q (w 0x3440e187b917ae 0x25f64c8825e8ba3 0x4224c8c0ab0e95 0x8f40158bd98106) (w 0x174413389f9033a 0x2f543f987b9019e 0xe8c58045d197ae 0xb2c580c413081e))) (q (q (w 0xbd44c08aa10597 0x1fcc427874b17bb 0x29643514bdf97ae 0x2ac016802b1302) (w 0x2d1442d4be18006 0x1fcc427828917c7 0x8c45f08bdf010a 0x2f965ea8bd70ba2)) (q (w 0x5245f3c11502fd 0x216a5f4c6a3154a 0x1204206853f0aee 0x2f9414982d5094e) (w 0x20c3f9884f0676 0x29645f482eb010a 0x2f7c00580a3014a 0x2f5c2e8823117c2)))) (q (q (q (w 0xaac5f14be597aa 0x213c52c8be917ca 0x214052800b0fe6 0x8c45f08bdf0146) (w 0x104c5ea8bd70ba2 0x2f545f08bdf010a 0x2f7e2e8823117ae 0x150c29d81ed03c5)) (q (w 0x2e1e5c3833a97c7 0x4ac5564be59302 0x17dc4c581fb03f2 0x38c0e1820b04be) (w 0x3441588a7d0e2e 0x68401c80cf1302 0x1fc42be819d033e 0x26c3778749109a))) (q (q (w 0x2943a580ad0f36 0x8c45f08bdf0b9a 0x17465ea8bd70ba2 0x262c2fb88c71795) (w 0x1b140e1820b03f6 0x33c5bd80d101c6 0x1e6c04d86ef0afa 0x2f5c5ef85cd015a)) (q (w 0x1c5c2e8812317aa 0x15c02e8bd28ba3 0x150a5eaca57019e 0x7b42a14bd78706) (w 0x150a5efc3830a76 0x2f861c18bdf03c6 0x111c22480ab1025 0x38c3884beb8ba2))))) (q (q (q (q (w 0x263a5f7c1c317db 0x1ba45f7898f8afa 0x204c0ce81a10136 0x3442e884470892) (w 0x2f540e580cd17aa 0x27bc3a04bef947a 0x204c5f787b3014a 0x2fac2e884470892)) (q (w 0xdc01c819e97df 0x2fac5f78a9517a6 0x111c22488131442 0x2940824bd38ba2) (w 0x174422384491026 0x2fae5f58bd314d6 0x66a5f7c0e10e21 0xe42fb825f0342))) (q (q (w 0x10b40fd840f1316 0x15f43e780f90416 0x2f4c0918bd501a2 0x2fac02b809b0dd2) (w 0x174422484471026 0x2fbc41385871442 0x2f4e2e8844917aa 0x204c5e980ad147d)) (q (w 0x2f4e2e884470892 0x20bc3f68bdd1299 0x111c05680a30152 0x26025eacbd30ba2) (w 0x2c25dfc2f5177e 0x111c0058bbf120a 0x2f4c03180cf0ba2 0xaac5e3490597aa)))) (q (q (q (w 0x20e42408be907be 0x104c2c082f3047a 0x15f4524883b168a 0x1fb44178bd50f2e) (w 0x24437580850106 0x2f4c0318905129a 0x33c53a85d1088e 0x17442238bd300c6)) (q (w 0x10342bb883a968b 0x20c0428b450a7e 0x24142e88447129a 0x41c082819e968b) (w 0x9d413b8980977f 0x2d140528bbe97bb 0x2f4c5ee8063120a 0x137424b8512920b))) (q (q (w 0x262c32d89fb03f6 0x2ba42fb85fb1062 0xdac0e18a49118e 0x1b0428e8267106a) (w 0x684035815f1066 0xb7c17982eb067e 0x260419d819d033e 0xb401580970efa)) (q (w 0x3445ea89050156 0x1744223857d019e 0x2a9228ecbd300c6 0xcec19c82b10072) (w 0x72c2a188468efb 0x26c376898f038e 0x11f40b887b70f32 0x26041e08bdd02ea))))))) (q (q (q (q (q (w 0x18c0568aa50072 0x2f4c05580a50e8e 0x111c222851d1052 0x38c38a49058ba2) (w 0x68406889050386 0x24162e884450a3a 0x70c524c20b12f9 0xe40cf812304ce)) (q (w 0x68448282b11302 0x26c37680630afa 0x2943a380ad0f32 0x147422388290156) (w 0x3445e985d1088a 0x11cc52781fc920b 0x150c42381cb149f 0x52423e811703c6))) (q (q (w 0xa5448982b10782 0x5d401c88431302 0x6740cd87b70246 0x18c2be890513f2) (w 0x1d1c056879917ba 0x111c41480ab014a 0x2f4c2e884450a3a 0x11f65e98063019e)) (q (w 0x147605580a50e8d 0x129c25781510289 0x211e48e84788ba3 0x2416093857d12f9) (w 0x1472489c0d70dd9 0x33c2e68a2100b2 0x2944b780ce923b 0x288418f85cd0156)))) (q (q (q (w 0x1e6a48ec91d088a 0x34c463497d9782 0x68c069890493f3 0x11c426e4b458416) (w 0x216c5a687169783 0xc6c2804bd3923a 0x2fa62c38a4297ab 0x2e062768b8109cd)) (q (w 0x71c0e582430f65 0x2fbe0d1898e97d7 0x2fac5f78be90385 0x1afc54a80d5147a) (w 0x1ba40228037006a 0x29404d80190e82 0x204c3ba8025015a 0x1124223891d08fa))) (q (q (w 0x29441d4a9597a6 0x17c2c3844712ba 0x2fa65e98a9500b2 0x1bac5f5c0a50db5) (w 0x2b4051897097df 0x2fce15884ae97e3 0x54082896d0c32 0xf434f89710216)) (q (w 0x25c602f805300b2 0x6340af81611439 0x97c41985f711ae 0x1b0420981a305e6) (w 0x25c405280850d52 0x2fa40e180d70416 0xf45e984470afa 0x247450b8bd900a6))))) (q (q (q (q (w 0x17c5f8801900b2 0x25d45f746a9952a 0x1645e984470d52 0xcd2354ca9500be) (w 0x247614382eb1602 0x25c62068a771075 0xce2354c6a9019d 0x1742165c33d0596)) (q (w 0x3b40e149758562 0x69407687d4943b 0x11f43bd86a91122 0x29de0e5852e9123) (w 0x184613686110545 0xdaa54ac1a51491 0xce41548317862e 0x2a540e180ed067a))) (q (q (w 0x1bfc17a8127081e 0x11f42be895d0f16 0x29428186a901a2 0x1eac4c480ab0136) (w 0x2b400c4b01815a 0x14be33c852e97a7 0x62a498c1a71261 0x161c0e14be98bbe)) (q (w 0x3442be8bf1952a 0x2f4c09386a91602 0x1bbc22286ec97eb 0x1dec222877897ef) (w 0x2bf45fb8bf517f3 0x2fc25fac09b08fa 0x2fd44f886db024e 0x15f4052809b0156)))) (q (q (q (w 0x2c0435480d108fa 0x72c0fb4b0197a6 0x123c5bf885c97a7 0xbd40854bf1891a) (w 0x2fd61588a9b0ba2 0x2b45fa8afd0c31 0x2c0405280ab08fa 0x2fd62c3898895fb)) (q (w 0x70a09dc1a50275 0x19942ff813b17ea 0x8fc53d816109ba 0x2fdc16f80d10afa) (w 0x11c401c86a90136 0x2944dd82f714fe 0xac405680ab0ba2 0x2bf453e8a9b08fa))) (w 0x9bb9602 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1490998),(17,109412682498185),(38,792729752825897095),(39,95663820357678),(52,9150404751430072582169),(63,103367400751576146292432966),(93,1094481374629412998),(101,1139545412208287850),(121,68916594069877852527411339),(123,2974031),(125,80273610948643),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,26911473698),(135,873791246241448070),(136,873793445264703622),(137,873797843311214726),(144,107214464712872),(150,1324087980348203014),(151,1324114368627269638),(152,1324114369164140550),(157,792315779695403472208487776281),(162,819750800968704134),(163,1035923583082487942),(164,1035927981128999046),(177,450391851661615138),(178,477436539975327778),(183,76171182131347189529133243),(188,837765199746654346),(189,1053944579064430763),(190,1053937981860438154),(191,1053944578930204810),(192,1053944579064422538),(213,4132521059414798778384),(224,1080969475564880016),(225,12885680192),(240,133603213525139),(241,837769598330101906),(242,1089971177462849682),(243,1089973376486105234),(290,6711361570),(298,8301998703555919364230),(299,16242229475),(319,36574286196931021798768688),(337,12027664488512367419398),(338,12027736546106405347334),(339,24227119138),(345,118211460325511),(348,963883583378350214),(349,69521204589670402503540930),(350,569518614656042153484305891522),(351,102266795728959),(357,8412701699742960730254),(359,127008761258150),(360,3579064714900986708000),(372,1486237360290627659),(381,1053962173398221003),(382,981897982156300426),(383,1053955576194228362),(384,1053962173263995018),(395,8855446083207178027152),(398,864786790262235195),(411,123708951257183),(428,8892357580805304344770),(429,1657439569421598768),(432,936862535436583047),(442,247615514129579597174357114886),(445,74962256293719262833090758),(446,614091710584585833374241325254),(453,981902380739747986),(454,1089988771796639890),(455,1040450275608486035),(456,1089990970954113170),(464,119861331804371),(469,1094503917571219669),(484,122408203798455938494070850),(488,571994192429384540482069487754),(499,9150688574425945243852),(503,9187505488733838868674),(506,8412728726838417309849),(507,2454451367624149564049094705676313),(508,1117015867454570701),(525,30226576990133590396829762),(530,826976288808761382545797021775),(532,9335079443522806939842),(533,8412710713539151020189),(535,100949475365906288218857546),(537,9335079445721964413122),(544,1135030266232520860),(545,106389641527148872540094481),(570,194620672491619),(571,194621209362531),(572,194621209395299),(574,15033819231),(575,1117027414004367539),(576,133056612294850),(603,299613227610306595872917962786),(605,1621357445551800392),(606,1621361843598311496),(607,3039575),(613,139099898642478),(614,1117024664621220008),(623,114363102445713),(624,34155733495852522252394558),(633,1139544311555596466),(634,1135043461982617785),(639,1080994218401956012),(640,1135039063399170220),(654,119861196963930),(663,1878064824006098994),(667,136355885244595),(676,204517015437396),(677,204517216788564),(684,1135043461982617780),(685,837771247731761298),(703,28454928446),(715,1751936541212688390),(716,8486466158039661658246),(717,1769950939722170374),(718,837748151007264784),(719,106389641527148872540037137),(720,1823994135250616326),(721,36574286196931022201487422),(722,26039058466),(723,27448344610),(724,2454451368833296749082463590277145),(725,129204361674891),(726,3579091739247529934880),(727,284758551601710762999385833510),(728,129207314825355),(729,3186959),(731,7932919703044153065518),(733,3547417),(734,3318049),(735,279806186981740511474531975202),(736,3689754181594428039202),(737,14499591248083033849922),(738,28991799358),(739,27112800290),(740,12550791341),(741,3186983),(742,123159933796447),(744,8523413684433464967302),(745,1139544311555612853),(746,113811266068646),(748,1634873192169013304),(749,20334755902),(750,2744623),(751,3547439),(752,423386749323591742),(753,2892087),(755,1914089222441615402),(758,3547447),(759,1116958682111197208),(760,3350841),(761,1058448728514674830),(762,80273610948675),(767,3547457),(768,3187043),(769,2028456387322359838346025126608914),(770,4243174525351855054910),(771,14647165200672710262850),(772,3318087),(773,14942313105852063088706),(774,15052993570294320398402),(775,3318091),(776,247614002861602096447494873094),(777,80273610948709),(779,7969961822627082592394),(780,1035908187906162790),(781,123702105399360),(782,2810191),(783,3481935),(784,3514703),(785,74962256293719262832951494),(787,3449175),(789,3514711),(792,68625776815219043325679982822327705674),(793,3416411),(794,3514715),(795,1040450275608510665),(796,1089951383434608754),(800,279805884528897659532103385105),(801,2454451365810650127132864987725856),(803,1080944184179867760),(804,117660025798680),(807,16174661678),(808,240188780772685958084458446862),(809,601710194387062244390360170690),(811,4132543606553617956898),(813,3383659),(814,3416427),(816,3481963),(817,116011497218186),(822,85771705991302),(825,76171477315282266889027794),(826,1080959577744744497),(828,3416435),(829,3449203),(830,8744783628215627874498),(831,8412728729037172129949),(832,423372453591834674),(834,222109201481812),(836,1116972981198831736),(838,118210385412120),(839,1040450275608510671),(843,1053922586415644778),(844,125903880405126),(845,8265069166818728394847),(846,1121523315976560841),(847,113809252540462),(848,27918057534),(849,8633913992245169733770),(850,15705358563),(851,284757342343890301735884415038),(852,15033696351),(856,64685206127272410331078795),(877,684627416971264024),(897,102266997989522),(916,562083417637688967639709368455),(917,977398780709625990),(919,1008919578711679034),(921,837749804301860922),(923,8634112159971199967296),(925,68915929865480813025755282),(926,21542715454),(928,927821796849270862),(930,963869287847886934),(931,981864992377716826),(933,1008886590141939808),(935,299616551824215101230518034457),(936,133605831188693),(938,133605831123122),(940,1310735),(942,70730683825120790760251596),(944,8634058125577939419334),(946,15235211402),(948,138550546104488),(958,532377088673105276788441964678),(1059,34458297014653207179313158),(1095,1094495120471548102),(1096,1008868445381189681),(1097,200118431989836),(1098,68916778559838786648817806),(1099,864786795631353905),(1100,12322934001327489499206),(1101,196819561537603),(1102,196819561537571),(1103,1026942225639678146),(1104,15839617219),(1105,113813010628689),(1106,113813011112078),(1107,9150233644884560453681),(1108,11437526296992653131814),(1109,91277847263391892245962766),(1110,3383655),(1111,31133344984176176581173290),(1112,102266258858047),(1113,9150621011627119288416),(1114,9150621011629736509529),(1115,2810177),(1116,9150666047626010296409),(1117,819754099772031030),(1118,123709890879627),(1119,3449209),(1120,2454451367623817392041483135483936),(1121,13624410251),(1122,1094503917571096746),(1123,96718234961208694821617681),(1124,72543814259588907627249807),(1125,1544801199621603384),(1126,23690199102),(1127,1094503917638443206),(1128,111225640025567413313937456),(1129,68457696234288978104637167672406442016),(1130,1044962120431952007),(1131,3383599),(1132,8412692696941886718105),(1133,100067235602495),(1134,13909281932424078098464),(1135,139103254282336),(1136,299616551934922587820161171488),(1137,13872496542763753201752),(1138,3579091737048506679328),(1139,96718234826099056733184032),(1140,28723363902),(1141,133603213631658),(1142,27716730942),(1143,16174727222),(1144,36573843362460719949209638),(1145,36573843430029008950460454),(1146,450396249506594822),(1147,8855473062466563088465),(1148,3689727158896883679266),(1149,3481959),(1150,1914086473058533414),(1151,120960977592459),(1152,2028466290842674116885172300431366),(1153,29319698108436787558088721),(1154,255044362479333145473284694048),(1155,2629935),(1156,129205167079599),(1157,8965991420966902775942),(1158,9150593986187910349000),(1159,8412670175645416308881),(1160,1080949678986108945),(1161,8043465016613079097377),(1162,1094495670428688586),(1163,12618009847264073891865),(1164,9003105606939157643476),(1165,1860038329056813126),(1166,8412701699743162089666),(1167,32947139744648418761965634),(1168,3023183),(1169,24763940926),(1170,36574175471425634928410672),(1171,490950640211165218),(1172,1163297),(1173,279807092827383838476777897998),(1174,91277699689437103546294314),(1175,1531947),(1176,299615645461936815731579936785),(1177,129205167079563),(1178,73450914385104509913620614),(1179,270351),(1180,1053937981860438159),(1181,4464634535077439062072),(1182,1044962122311065775),(1183,16308986003),(1184,559606930624056423382736355374),(1185,1139543212648317130),(1186,3468280653921793736736),(1187,10268360758),(1188,788217905988419662),(1189,13892968608),(1190,963850593868234838),(1191,15772115119),(1192,1134987380043857966),(1193,6715272446999947296814),(1194,3514721),(1195,2892097),(1196,11437260581316103331878),(1197,3449143),(1198,138548264124550),(1199,864771402066083904),(1200,68917073748282960456048834),(1201,1040449725382910154),(1202,28186492990),(1203,133605428519127),(1204,139102919450829),(1205,3481903),(1206,2089323417430697127716597451071502),(1207,8264798949191549976654),(1208,120410886258774),(1209,123159664386127),(1210,69823804979453883109982342),(1211,1008884938055467054),(1212,8412728724089973891266),(1213,810743601982406702),(1214,554662729758529199673098903609),(1215,1008923975952883758),(1216,113813011087535),(1217,8301989711202151415872),(1218,64080595611984007657504902),(1219,14765744323),(1220,138553499271263),(1221,3383607),(1222,689131016598634582),(1223,28714386540302495658541081),(1224,1008924523830001760),(1225,3383639),(1226,127006881423399),(1227,819735405792378934),(1228,134156726853683),(1229,3468267135425726169102),(1230,125908712800351),(1231,9150548936445525671993),(1232,9150593984536427307062),(1233,2892119),(1234,9150593972441799458873),(1235,13892845707),(1236,15100985398),(1237,113811266068650),(1238,14315123807345938333762),(1239,11745362059),(1240,58035154677005092674601023),(1241,864775250356781120),(1242,16309330098),(1243,3023159),(1244,986406529787314318),(1245,554662125000246269264571850799),(1246,1008923976758190138),(1247,67706745750898610778406958),(1248,864771402401169472),(1249,78624410157102),(1250,864786790262235191),(1251,7084369459710260199487),(1252,1062978718233223343),(1253,1094504467595583658),(1254,139103322202322),(1255,3383631),(1256,14765744211),(1257,1094503917571162290),(1258,1135030815182938224),(1259,1085494517078286505),(1260,2941271),(1261,31435871762646292033486886),(1262,1035945575462789254),(1263,1044962120432017583),(1264,1040432130981970062),(1265,12618563858738187010135),(1266,8929260079443331440723),(1267,842269348726947979),(1268,133605428519125),(1269,15503745190),(1270,13208413754460270542886),(1271,12550791307),(1272,783706608773414958),(1273,8634085096041432768608),(1274,16309330130),(1275,842269899086741643),(1276,96718234961208694821560337),(1277,3481969),(1278,9150548926544216793134),(1279,1135039063399211180),(1280,1080987070167130256),(1281,1085491219147604166),(1282,36574175475925936020848688),(1283,13577312604388260962352),(1284,1040445877024571527),(1285,96716463925153882595131409),(1286,14697521227),(1287,138553498263639),(1288,12550856851),(1289,12550750259),(1290,12549775403),(1291,1794243),(1292,1855549573910167608),(1293,12550873269),(1294,88520417599552),(1295,1531955),(1296,123159933730911),(1297,10738606219),(1298,450396248902615046),(1299,13872496542762679066649),(1300,91277847263391892178780174),(1301,74961665885282071011074103),(1302,9150639008432972570679),(1303,12953297038),(1304,114363101986951),(1305,100616992014382),(1306,1532051),(1307,1116976274834137143),(1308,9150422825756194070571),(1309,67707963330591315329187984),(1310,1089994268951330911),(1311,1008919578443243574),(1312,1117015866715603039),(1313,138553499172959),(1314,1085485721589465289),(1315,91277699838055891182370830),(1316,19647332212727234408218649),(1317,120410080764051),(1318,13208332681418425950255),(1319,284758551601656719803857387558),(1320,9298240006267967611082),(1321,1058466322848465038),(1322,129207784038539),(1323,123159665295455),(1324,1058469072097337439),(1325,96718529974004236018909216),(1326,13577312602189237444625),(1327,13872496541113814548536),(1328,1139543212648317098),(1329,279805883901577742343670726688),(1330,1116999922856960055),(1331,13651108582383788974135),(1332,76171292834334579537576138),(1333,123159128334431),(1334,139102919475357),(1335,96218677321870),(1336,13355929156954310008879),(1337,1085481323140268174),(1338,117660697501782),(1339,13651113095329265180727),(1340,93695551328666912121307183),(1344,1035951073422786655),(1345,129207314825423),(1346,1693481561116835896),(1347,76171182131347190535807180),(1348,1080943079768596527),(1349,1396207697866981431),(1350,14697603155),(1351,15101067328),(1352,9150449786876590481433),(1353,9150688548034176155800),(1354,279794096210708668811854479385),(1355,123707944345664),(1356,3449191),(1357,1040449725315760270),(1358,68917073748282960992862402),(1359,129207382008015),(1360,114363102478511),(1361,15680250435441051353126),(1362,8486322025257252274310),(1363,14698561741),(1364,12885688384),(1365,8855301946026721869968),(1366,30225580726326077035921414),(1367,8412728726839155589314),(1368,9150449853405299318936),(1369,105564525297722),(1370,7084387452663326171179),(1371,8412728729038447247554),(1372,105565062168634),(1373,13872496542762007986201),(1374,247607957310063223079140909090),(1375,31435871654545605244936230),(1376,8043708237934213775455),(1377,32947139744653367101161538),(1378,138552290304087),(1379,76472970792329437045653698),(1380,32342234076958386819817534),(1381,15100682382),(1382,15100682379),(1383,1053965471932301407),(1384,1008919577906372654),(1385,9335079443521531822237),(1386,10268844174),(1387,16308986039),(1388,12766097270135124099163),(1389,133605831172309),(1390,15772115083),(1391,1058466322915647686),(1392,1094498968359362743),(1393,3579091739248066805792),(1394,500915750973232424705161973518060919259202),(1395,62476170255734852596722090179832643650),(1396,127007620407462),(1397,916185041101089603360561643579),(1398,71032878224384719387189382),(1399,16711598134),(1400,15033368672),(1401,10537279630),(1402,14698561629),(1403,12618090912057635045463),(1404,13892845713),(1405,13892722721),(1406,67707926540711247435669599),(1407,118761685827667),(1409,4464535438291236175897),(1410,13577312604388730871887),(1411,106389051217824415813804064),(1412,106389936675054052161355801),(1413,120960977641619),(1414,13208413754460270772294),(1415,1044962122311196807),(1416,1094503914618151051),(1417,11843246596168608317472),(1418,896312544523829383),(1419,113813011087499),(1420,15100919854),(1421,12953436206),(1422,13872496542762075168793),(1423,623996742166823858302160109778),(1424,1044962122311000233),(1425,8634067138824441004170),(1426,118761685926023),(1427,11677466670),(1428,29319919527920163474620441),(1429,114363102478471),(1430,113813011087495),(1431,1896081971361939544),(1432,29319919527920164951179296),(1433,12322848430735546228806),(1434,1044962122311065769),(1435,1121523315976364201),(1436,1121529913046130869),(1437,12617996333166656872455),(1438,1085496717980950733),(1439,1094504467595583690),(1440,70126220951341723301773506),(1441,1040455772629418119),(1442,31133345029214921566658577),(1443,10738704477),(1444,1630361895557636173),(1445,7674741838960152158350),(1446,139102919065757),(1447,14698561611),(1448,129207382007947),(1449,12550856885),(1450,1139544311555924178),(1451,139102985822317),(1452,1396214294936748087),(1453,15200409884801068564512),(1454,15100780686),(1455,1094498968963268755),(1456,8929264583050610270409),(1457,1094477526137757862),(1458,25032425506),(1459,34155733495852521648275488),(1460,8560329705972183711912),(1461,13651581526867331268658),(1462,31737992514565309171515426),(1463,1085496717980852429),(1464,114363102445743),(1465,4280162592940142247998),(1466,1121529911972421813),(1467,513468638348206114),(1468,102816753819818),(1469,13892821137),(1470,9298240006267967594698),(1471,1044962122311327951),(1472,8670987639222433071242),(1473,9298240006267967594703),(1474,14698496147),(1475,70730204160228680669446282),(1476,936862535503929483),(1477,1058470171206344843),(1478,15237433991633413226566),(1479,526983835276705826),(1480,8265136760399987286172),(1481,279804675603033005059975168034),(1482,93696068076206600116174903),(1483,1612398074985767010),(1484,8670987648019868237962),(1485,76472970792327787375558850),(1486,13614134027244456771616),(1487,127006881923177),(1488,106389936675054051826204704),(1489,1058460275534053515),(1490,1121529913046376658),(1491,133605361270931),(1492,129207314800733),(1493,932341891634348177),(1494,133605428519059),(1495,1044962121035997319),(1496,2454451367623817392041483135475744),(1497,299615645461891774238419107865),(1498,1049465169229701254),(1499,1121529913046163637),(1500,1040428282691272873),(1501,69823878752919380542677186),(1502,626467483757186866425871524034),(1503,7158124910807975280774),(1504,1630427866859126826),(1505,1896072624640639014),(1506,1103514961828012178),(1507,571996609764109550678333390903),(1508,16175071328),(1509,15033303136),(1510,106664641552522),(1511,15975159617400802197518),(1512,564568365840651598057436627039),(1513,93695994050526330485137446),(1514,1135039063399309484),(1515,1094498968963571890),(1516,106664641511558),(1517,102816619511975),(1518,13893132463),(1519,1094498968963571893),(1520,73450582456316567458594962),(1521,8966135548799832473746),(1522,70730204160225930346872970),(1523,1053944578863079562),(1524,15975159617400802197542),(1525,968357492030488600),(1526,113262650990670),(1527,684623018655924248),(1528,125908511481958),(1529,1040455773166624934),(1532,1008926174976139310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ee3cd84450f31 0x29ec4dd847d17f1 0x21124ddc0ad15fa 0x2892222c855088a) (w 0x2622512c273090a 0x11164dd84450b06 0xbd4323858312b9 0x111405280ab1372)) (q (w 0x112442744459376 0x38438b49899036 0xf14157888e9373 0x15141d685690526) (w 0x28ac0fc81c70a7e 0x2624535857d1482 0x2a9c20680ad147e 0x26ee35484451442))) (q (q (w 0xeb429f855b0ae5 0x223c25282af0526 0x17b445f89bb07de 0x1a9426e86650cbe) (w 0x26245358be108e2 0xb7c553840d015a 0x11f456881610462 0x1a6c20982f9159e)) (q (w 0x111451080a50156 0x28841578bd0875b 0x29ac4c483ef0786 0x49c527455b888a) (w 0xf0c14a855b1502 0x2b44535857d07de 0x28f40e5898908fa 0x156e22280ad147e)))) (q (q (q (w 0x26245358bd11441 0x197c15785d08cbf 0x198426e84731502 0x156c51581f90bd2) (w 0xeb451e84810396 0x2b44535857d02c2 0x2a9c0568a3f08fa 0x104c17c8acf05be)) (q (w 0x294055869b0d52 0x1cba1d6c4451442 0x104c01c83ad047e 0x294055869b1442) (w 0x49c2d743ad888a 0x1744540455b8afa 0x156e56784810ab6 0x29ac0e3823f02ee))) (q (q (w 0x2b451f847d15a2 0xdb405280ab0d36 0xeb41c18a3d0782 0x16be11e84451442) (w 0x29ac20782f90ab5 0x2ac34d847d15a2 0x72c1e0836d014a 0xe0c51e85af0e5e)) (q (w 0x2b451f8a21075a 0x61401d455b888a 0x2a042398ace8bd3 0x290c2bc85d109ce) (w 0x179433c853108e2 0x11f42be8a2b03f2 0xf041b680ab0d52 0x28f42d7872f0396))))) (q (q (q (q (w 0x101c0568a3f0706 0x111451083ad0ab6 0xeb42c08a42875b 0x283429843ad888a) (w 0x175c32e867909ba 0x8fa222c473148e 0xa4257455b806a 0x3341d64027804e)) (q (w 0xd5444143ad8d52 0xeb423e897e8b5f 0x197e2238a748bcb 0xe9404081f3011d) (w 0x13bc4b8857b0192 0x1c4c26d80df085a 0x5840c685d70cba 0x15f416f82f31066))) (q (q (w 0xe96216840e83e7 0x26f441d81f30e26 0xeb42e68a570d52 0x7ce2f281a7088e) (w 0x295c20788a50851 0xeb42e687ed105e 0x2a4051894c8853 0x63450a81f88baf)) (q (w 0x97c2fb88d71316 0x175c3cb8581133e 0x10a417a85870386 0x295c35480d10afa) (w 0xeb42e685e5034e 0x199601684ae8853 0xeb40f984291075 0x7ce35480cd088e)))) (q (q (q (w 0x10a652b8a590595 0xeb42e687ed105e 0x1b0407087128d37 0x111c1d686a903e6) (w 0xe8c56b838c83e7 0x175c17a8413081e 0xbd4165472f8146 0x1bac04b894d111f)) (q (w 0x8f40e38083131e 0x20bc068872f0f2e 0xe8c20749718fda 0x2c24bfc413071a) (w 0xdaa4c4c0030016 0x295c504891d15d2 0xeb42e6802d0056 0x16a42c68838923b))) (q (q (w 0x2f6411e45a99066 0x16a4418891d1377 0x1bac39787971312 0x25c40e180e901da) (w 0x140c2f28a570d52 0x111c34d87ed105e 0xeb42e681f3007a 0x69450e86c08b53)) (q (w 0x197c354469b834e 0x10a42e6465f875a 0x12ac4184429875a 0x48c23884970962) (w 0x27ec0c584dd0a26 0x17dc2fd88d70cb6 0x8442c08838892f 0x20ec38980df0dd6)))))) (q (q (q (q (q (w 0xcfc196849704be 0x197c0e180d10afa 0xf4214883302c2 0x26f441787ed03e6) (w 0x1794223869b0b52 0xeb452b82df0d52 0x2ef41bf894c8853 0x10345a288311412)) (q (w 0x38421686eb0d82 0x20bc389883b01be 0xcec2eb87970fda 0x295c16582f50852) (w 0xf432f81c30b9a 0x111c41787ed03e6 0x7ce1d686a90bca 0x15f412f821115e1))) (q (q (w 0x7cc44886a901a2 0x15141e98b1c86ff 0x136c277857b15e2 0x17dc2fc865b117e) (w 0xbcc429816106fe 0x10b41d286ef05be 0x1aa438b885b01be 0x20ac2f285cd14ae)) (q (w 0x1c5a1bfc3ad03e6 0x1aa41bf81c301c6 0x2a45ec437f83e6 0xbd43318429840e) (w 0x1fcc52b840f081a 0x125e1d685cd03e6 0x104c255c3a30719 0x10a405181dd05ea)))) (q (q (q (w 0x81411e45a9840e 0x1fcc52b84970b52 0x17341bf89bd03e6 0x80411e4497875a) (w 0xeb41bf89bd092e 0x11142e88850892f 0xbcc19988530902 0x21c0af88570826)) (q (w 0x8f411f81c71216 0x26f43f985e508fa 0x125c3cd85cd06fe 0x17c4b78059007a) (w 0x7cc1d6897314ae 0x3b44c781c2888b 0x2f6404b891d0dde 0x22bc42882cb05ea))) (q (q (w 0x8f411f81c702be 0x26f424b879b088a 0x213c3f9889106fe 0x1aa4068850303e6) (w 0x17941d685cd14ae 0x20d4223885483e7 0x21420f9c1f3075a 0x160c507437f824e)) (q (w 0x7cc2c1883b03e6 0x23c06441f3875a 0xab61568a72875b 0x29221afc35f13b9) (w 0x212a222c0d30afa 0x17c504447d8b0a 0x112c23e81f2892f 0x8441e988c088fb))))) (q (q (q (q (w 0xc5427645a98afa 0xd2428945cd89d2 0x236c4e2878e8bcb 0xdfe1bf879a8bf7) (w 0x13a32fc8710525 0x13e4274469b94f2 0x1aa60d287e489f3 0x15ca397c345064d)) (q (w 0x1f82448c2d305aa 0x18e2457c6d10372 0x2306434800d000e 0x236e0d981ad000d) (w 0x24760d981ad0e75 0x1c08381050331 0x90a4b8c121001a 0x41a4b9c1070212))) (q (q (w 0x8fc0b381710242 0x27c40b6823e931f 0x24404b898f12f6 0x64128824d0f92) (w 0x25c60088970931f 0x88c1138587131d 0x444af4223843a 0x59c0b88007044f)) (q (w 0x26f611f898f8fb2 0x1f64003800d044d 0x14f43aa84f4844f 0x271602e895e89eb) (w 0x282602b805d0225 0x41a4e2c0571389 0x6640ce816900ba 0x37c3854a0d8362)))) (q (q (q (w 0x237646e8568941f 0x8b412681e91571 0xb9c328422d8f1e 0x1eb2328c57d068e) (w 0xb3c15c431d863a 0x287623d84ae942b 0x28863ed829d0fa1 0x662515c47b0951)) (q (w 0x12ba51ec153029a 0x22b424f4a3f852a 0x290e18488f89483 0x67c0ce8153131d) (w 0x263c0a689bc931f 0x26f61118a0e931f 0x26c62fd805d1361 0x26408b82250459))) (q (q (w 0x26c44c742258446 0x1eb42fd89bd044a 0x88c04c878f049a 0x8961d1838a8447) (w 0x8b60cf816b0d45 0x13a24c7c29d1719 0x33a4d8c16b09fa 0x25c04880b912a6)) (q (w 0x88c124824b0132 0x54c0a681968173 0xd1c1aa88208447 0x1c941ef86d6937b) (w 0x21241ef86ec948f 0xc76458831c949f 0x1f9252bc5850f91 0x29ae3f18a598b02))))))) (q (q (q (q (q (q (w 0xfda539c0e30d59 0x38c3844a7586aa 0x29d606a8a7494f3 0x1acc3c0877b0f0a) (w 0x1e3a53dc7890dba 0x29f615f87ad049a 0xc9a53fc0e30e0d 0x16dc0674a81939e)) (q (w 0x934056824f0ed6 0x2b453e824d14fe 0x2b3e2c387c88b6f 0x16de05685b714fa) (w 0xc92568c64d08ed 0x1440674afd85ce 0x5258ec0ed1603 0x2d1602e805100ae))) (q (q (w 0x257a5c6c0a5019e 0x265c00a824901da 0x9845bc822a977b 0x2ef40b882230336) (w 0x16dc05c80ab015a 0xbfa111cb45171a 0x88a130c413154e 0x2940834223814a)) (q (w 0x5c450b8b8d8156 0x16dc0b88b8c977b 0x1f9412487aa971b 0x2e363878b8c97a3) (w 0x2ac05680a5138d 0x16dc0b88b8d01c6 0x27141248952938f 0x33c4a9c18900ba)))) (q (q (q (w 0x1c3a5fac0a5171b 0x3543288415018e 0x19442c989be8ca3 0x1a5c36d87470e82) (w 0xf402e8063020e 0x2fd45de81730312 0x33c0b880a5015a 0x88c2db80b9138e)) (q (w 0x25ea111c5b7047e 0x17ea328c2270496 0x1eaa4dfc223015a 0x79411e49c784a2) (w 0x27c4128899697eb 0x26fe13289be97ef 0x1c9a46ec57d11b9 0x2b45fb4bf981c6))) (q (q (w 0x156e2ad80ce97f7 0x26fc05280ab17f6 0x8f2111c5b70446 0x2cc22dbc0cf179a) (w 0x156c2db49bf8afa 0x2fdc00989ba8b6f 0x2f3601280ce9377 0x156e5e6855b1375)) (q (w 0x8fa170c2e106e9 0x28d436d41938326 0x156c067805d00ae 0x9a25fbc0911377) (w 0x2fdc4a981938326 0x33c4dd80b90ab6 0x2e365c6855a9377 0x1740c982230161))))) (q (q (q (q (w 0x2cc2ad8b8d019e 0x5cc5cc41939376 0x89c12488ba8ab7 0x1c1c124870a9377) (w 0x2e660b984ec971b 0x2c5fbc08504c1 0x64e51a819297f7 0x2ff6012802b0339)) (q (w 0x139a5ffc16b09f1 0x117a600c4e90072 0xd40bf4c03868a 0x45451e8c05833a) (w 0x143a603c153029a 0x302e0d28c098966 0x18761da861d0649 0x11440f982491651))) (q (q (w 0x303e0eb823c981b 0x233a608c16109b1 0x2da2609c2d9059a 0x4540b58c15899a) (w 0xae4002838a982f 0x306e2ee818e9833 0xa4a3a7c3d30e9d 0x251227bc4f70982)) (q (w 0x15fa60ec0d70416 0x1dea47ec47311fa 0xf4c37049fd93fa 0xf4c36f4c1f8f8e) (w 0xb542664c218f52 0x309612680189847 0x309e36d83d30d11 0x30a61e683d30ddd)))) (q (q (q (w 0x30a437e83cf10b1 0x20ac1ef86ea9857 0x30be1c58542985b 0x20e2618c9810f9d) (w 0x215a619cc2b185a 0x66261ac6fb079e 0x20c0f34c37806a 0x2b461941e7840e)) (q (w 0x2b43e84c398b1a 0x1b8c3ea83cf1877 0x164c3f24c399872 0x30941238c390b0a) (w 0x30f604c80189873 0x1df2126c24d1872 0x30dc0ce477d80b6 0x2bdc25f8530986f))) (q (q (w 0x5440ce44bf86e6 0xc044524c3982ae 0x15c4fb4c3f850e 0x310e14e82d09883) (w 0xdcc25189d90775 0x1d02622c57d08e6 0x2f62623c10517ba 0x312611e823f02e2)) (q (w 0x312e3cb82490fa1 0x33c01280451319 0xd143ca498d8122 0x2d2c19d4c4d8f4a) (w 0x31462168706989f 0x198a240c27b0901 0xef41d0466384f2 0xcde19b81f28743)))))) (q (q (q (q (q (w 0x30b22ebc0ad0bad 0x4439d4c299852 0x2bde2258af68e77 0xf424a9c9530bf5) (w 0x113421243d184f2 0x25f6129897c884b 0x13da512c1031449 0x27d433944f78922)) (q (w 0x1a9e22686a68ce7 0x4ea3bec0030ef9 0x113c59d413b8492 0xaf614382bc9677) (w 0x12da524c2491491 0x7cc53d44b7890e 0x1876227861c94f7 0x2a5260ec2491839))) (q (q (w 0x92c5d84a958496 0x13a401c82fc9763 0x48439d4c2d89ce 0x245e22389168e77) (w 0x1cba03fc44b00fd 0x1124601472f8892 0x138622484e09807 0x1ca2564c44d1591)) (q (w 0x18c5f247298012 0x314e0c284fe97cb 0x31563aa85590a79 0x233c23d8b0f0571) (w 0x315e239849e961f 0x1c12096c01f0259 0xd1c36a4c5981c6 0xd1c3884c5b904e)))) (q (q (q (w 0x8544b84c5d8d5a 0x4c4af4c5f8436 0x160c3f24c61801e 0x31962c8824718c7) (w 0x1f52250c29d0941 0x5d44af4c678b1e 0x27140ce819b027a 0x31ae16887d498d3)) (q (w 0xd7e550835f1301 0x31b6413829d10f5 0x28c4e24c6f876a 0x31a2639c19d18e3) (w 0x4fc29e86a50146 0x5a40884c7598e6 0x74c0ef822718ef 0x28c63b4c7998c2))) (q (q (w 0x31e463a8551044e 0x4cc09e8c610336 0x163418e8c7118e6 0x31ce61282470462) (w 0x8c418e8c711849 0x24a41684c75848e 0x31de12387d1049a 0x31a43148aa30fb9)) (q (w 0x15f414e80a30772 0x48c63987e1049a 0x31d40ce813f0fb6 0x91c118831d184a) (w 0x2a8e61282471876 0x2f94634cc3f13b9 0x31ee01c859898e7 0x1f3c05180ad12be))))) (q (q (q (q (w 0x4fc0cd82471546 0x309463a819d027a 0x2a8e2c68231063a 0x30c24edc57d13b5) (w 0x12cc4ed8295053a 0x48c09f80390fb6 0x27144af819d0336 0x2a405680a30fa2)) (q (w 0x8c418e8c25049a 0x319412387df0fc6 0xb3c2664c319546 0xa544ef4c758952) (w 0x28c0834c7d8962 0x66461b802518ff 0x320661289eb033a 0x1d02641c0cd04d1))) (q (q (w 0x28c2eb83b9053a 0x12cc2b5868b1326 0x824612824d0afa 0x321e0518618990b) (w 0x1a22642cc25190a 0x30946428c898146 0x28c3234c859546 0x1740318c851917)) (q (w 0x30dc6408c65184a 0x6746188c83033a 0x2b462188349903 0xd1c0688c25049a) (w 0x321607187209907 0xa7425988cb0771 0x12cc4464c8d8afa 0x9a46184c8f90f6)))) (q (q (q (w 0x32466408c250406 0xe4649c0a30209 0x25dc5ee8aa10336 0x93c3628349102e) (w 0x3c46128c81027a 0xcfc6488c3101da 0x25dc1aa86ac92ef 0x324461880ed01c6)) (q (w 0x30c40718c650e42 0x2b44ee49779922 0x325601c833d114a 0x30c40718c650e41) (w 0x32546494c659922 0x4f40318bdd0336 0x324e6128c81027e 0x27b414e80ad0e25))) (q (q (w 0x1c5c230863b115a 0x324c392871d0e22 0x3c4071897718ca 0x30c4551824d0afa) (w 0x3094640813f0246 0x30c24bbcc9101a2 0x25de12789771636 0x13a4273803902f1)) (q (w 0xa9e15384bc9547 0x12f61278247164d 0x41214dc29b06e9 0x1c2a58dc429027a) (w 0x144593c0cf01c2 0x3092618c247097a 0x2a45df4c658152 0x30c435c4c818146)))))))) (q (q (q (q (q (q (q (w 0x29cc0674c31848e 0x25dc0dc86bf00c6 0xd541a28c31097a 0x30c607880ce94e7) (w 0x1ae461880a31689 0x28c3a04c918d8a 0x3202649c05d00c6 0x30c440b8c9797ba)) (q (w 0x18c64b4c939926 0xd2464987cf192f 0x12f461282471922 0x2a44af4c9194e6) (w 0x32440dc80a31927 0x12f44bb8c25048e 0x48c30d89da9923 0x27840cf87d10fb6))) (q (q (w 0x2a8414a8039015a 0x1ae41a487cf16e2 0x9343ea89af01de 0x29cc19f8c25048e) (w 0x30c230dc4bd00ae 0x12f4648861b00ae 0x276c2c688b29933 0x67c41588510246)) (q (w 0xa5401c80ad13c2 0xd2440b8b711542 0x186c0dc8c990d8a 0x30941268c9100ae) (w 0x29cc19f84bd12ee 0x1b141a488168c37 0x32460168bd894e7 0x81a64cc0611461)))) (q (q (q (w 0x74c24041d183a2 0x32760e982069937 0x1402338cb2f0ce1 0x21fa597c4e90b9a) (w 0x2efa64fc8730966 0x93413f4ca18022 0x9fe30d89770342 0x68412686710a25)) (q (w 0x2812338c61b12ee 0x186c4bb81a1049a 0x328e10a8010940b 0x1c00680110d11) (w 0x85410f8ca590da 0x2962653c153035a 0x28542574ca9848e 0x32ae060870a942b))) (q (q (w 0x329c654cca90fc5 0x12f44bb8c25048e 0xc17b8598994f 0x32a61238ca8995b) (w 0x28c58d80090d11 0x32a46538c250b1a 0x2bdc4154ca7897a 0x32c642b8caf907a)) (q (w 0x329a659c58d1951 0x1c92653c4bd135e 0x32a46598ca701c6 0xb440688caa994f) (w 0x2b344ef87d5052a 0x12c425981c50fb6 0x8bc502811b03de 0x25dc126820902a6))))) (q (q (q (q (w 0x329c2ae861b0a06 0x2a44af84bd0132 0x309405687d10146 0x120463a41ef848e) (w 0x167c5544ca998f2 0xa541dc89930c76 0x6d40ab86b913be 0x25dc126857d1952)) (q (w 0x1f4404c86e30a06 0x67c0f78207015a 0x16ac4e28ca70aba 0x309405180a912be) (w 0x19ba0f7c247097a 0x1f3c289829d1236 0x7bc3ed8c950966 0x684126857d033e))) (q (q (w 0x2714653861b12ee 0x28c054895f097a 0x91c61280ad0fa2 0x11c42a087e083df) (w 0xedc24f836d0a46 0x144c3378993115a 0x1f6c13f84b30a8a 0x7bc091813f040a)) (q (w 0x91c126857d0fa2 0x186c25e89770342 0x7be61280ad194e 0x269c2cf80f110ad) (w 0x150437d88230da2 0x127c62384710a46 0x2a40518099053a 0x25dc09181ef0372)))) (q (q (q (w 0x22b46128205097a 0xedc1b6867712aa 0x15f433789930772 0x329c3388545049a) (w 0x167c2c9885084ff 0x26413f86cb0dea 0x25dc09f81ef0372 0x19dc4aa8c25097a)) (q (w 0x22ca13fc24d0afa 0x1b2c37a859f0b26 0x19dc4aa827f0966 0x329c2ae824d0afa) (w 0x4fc0f781b90132 0x9fe61284bd12ee 0x144c2ae8587191d 0x329c30d81a104fe))) (q (q (w 0x12f44bb813f03de 0x164c415427f984a 0x144c33b89550b3e 0x1b0437588310966) (w 0x9342be813f04fe 0x264653861b0342 0x7bc0dc8c25015a 0x67a13fc977097a)) (q (w 0x25744a88c6d192a 0x93c2be883b0772 0x2a405184bd049a 0x264c13f8c25015a) (w 0x25dc0d085130cde 0x93e0f785870c36 0x12342d58c9b0019 0x93c4f58c751636)))))) (q (q (q (q (q (w 0x6b4051855d0a06 0x25dc25e81ef0366 0x329c5028209040e 0x33a127c27f184a) (w 0x25dc30c805704ce 0x309405480a3097a 0x329c12784b303de 0x85464e8480849f)) (q (w 0x1234085800d0b56 0x6cc13f824f18ea 0x28c05481ef035a 0x30942818ca70aba) (w 0x31d20f7c4bd12ee 0x81c0e984810b1a 0x4fc2d5800d042a 0x2c6c10a88da849f))) (q (q (w 0x9fe0dd88650c8e 0x93c13f8ca30851 0x6ec0d681b310ca 0x44a127c13f13d6) (w 0x3094632827f8146 0x1f7c0db81b1044e 0x91c4bb84bd03de 0x285428d8aa08a47)) (q (w 0x31dc3ea459f8952 0xcf419f8363052a 0xe412387df1542 0x148c02b819f015a) (w 0x27ac4bb81ef049e 0x186e25e8c25027e 0x10543ea80d1137d 0x103c2c780cf06da)))) (q (q (q (w 0x137417387d30826 0xa541dc86290cc2 0x7bc3ef824d0afa 0x1f3c61280ad0fa2) (w 0xb9c26e4671848e 0x19c428c89de8cef 0x11c40af85ab0fba 0x2b430d80390b3e)) (q (w 0x148c0018057033e 0x93c3ef813f13d6 0x25dc25e81ef048e 0xd1c621424f984a) (w 0x33c3ea80d10b3f 0x6f435c824d0b1e 0x25dc25e81ef0fbe 0x91c61280ad0fa2))) (q (q (w 0x91c12787db0c37 0x12f41af87cf0ce3 0x2b412781ef0fbe 0x1f3a46dc247184a) (w 0x93c3ed82f70c36 0xd8c635461b848e 0x91c3ef824d067e 0xa24617491b83de)) (q (w 0x31143f0891b0d62 0x1f4c3e884bd184a 0x155c2a0491b848e 0xedc57b836d0fc2) (w 0x1f54230863b1326 0x2dc419f836306b2 0x1f4c068891b052a 0x19c43e782f5019e))))) (q (q (q (q (w 0x1a940cf8123040a 0x320430d80390fba 0x2b43e888db0146 0x1f64612824d0afa) (w 0x6c4113824f0fb6 0x12f40f787df036e 0x9361238c6112ee 0x93230dc5450a81)) (q (w 0x91c25e8c2518e2 0xc0048522848f 0x32140674247848e 0x91c0dd81ef00c6) (w 0x2152126c977097a 0x1b3c0678c8301e2 0x208412788750372 0x12f412381bb049a))) (q (q (w 0x15c126c1ef12ee 0x174645424f897a 0x6ec612824f049a 0x7bc4bb84bd048e) (w 0x91e1ef88dc83df 0x2aba126c1dd09e9 0xf64308424f886a 0x12f62468c5e87b3)) (q (w 0x42a291c2150ed1 0x1234003800d0022 0x236e0e7873a8ce3 0x1e5a46ec0110209) (w 0x12cc2b3491b9842 0x9dc141816e92ef 0xe0c29d4a0584f6 0x30960de819a9843)))) (q (q (q (w 0x2c22617c1cf0471 0xf4c57b4c438afa 0x1a9415b84ac988b 0x2cbc0c384e8988f) (w 0x31860ab8c7498bf 0x2852632c13f040d 0xf4c4784c778272 0x72c0fc48f1841e)) (q (w 0x2de451e86709907 0x864110867096f3 0x5646488206990b 0x4e425484af13d6) (w 0x32562c781f29923 0x326e0f781930dc1 0x7cc64ec5850dfd 0xec40558bee9947))) (q (q (w 0x28c05486da97df 0x440038106994f 0x86c3388c549953 0x49c3ca4cab843e) (w 0x7bc3b64cb3903a 0x9443c64cb5809e 0x49c55f4cb783de 0x1b841ef8ae2957f)) (q (w 0x1d2a65cc1f30f72 0x32ee0068011000e 0x525e9c1ef17a5 0x213c65d4cbd801a) (w 0x4400386189977 0x230265fc85d001a 0x177419348c18022 0xb7c26d4cc1831a))))))) (q (q (q (q (q (q (w 0x2fa65f485c49987 0x33163d4812710f1 0x22a424f85451331 0x22fc4ad8a990ace) (w 0x13a428a8c5e9333 0x7260e481fc998f 0x1f7a53bc37314ed 0x78a664ca89112e)) (q (w 0x8344a24ccb8016 0x9e41428672928b 0x64c3d94ccd84f6 0x77429f4ccf83de) (w 0x31040518b1a99a3 0x33560288c2499a7 0x2ac266bc29d0651 0x4d40ce4ab18236))) (q (q (w 0x20d460587d0826b 0x20ca66cc5830b0e 0x11c427784d109ce 0x160c41d4cdb85be) (w 0xdc423c4cdd906a 0x18043038417080a 0xbcc33386691052 0x336c40984e71126)) (q (w 0xd3c1a5834509de 0x27ec31a85130a1e 0x20b43f5857f11d2 0x20ac0f9883308e2) (w 0x1b021b8c83b0b0a 0x181e06880d91602 0x1ed2333cb930a25 0x12cc1b84669929e)))) (q (q (q (w 0x25321b8ccdd1072 0x2b9422f4cdb813a 0xf541ed860d0696 0x255445f856b0b4e) (w 0x15fc474896513f6 0x20ec2c281f31056 0x20b43f5825d04b2 0x20e42598cdf8e86)) (q (w 0x182a1b8ccdd06e2 0x20ea670c3d507b6 0x33963e88ce38b0e 0x253c3bb437186e2) (w 0x20ec2c387d10496 0x20cc1b881ef0f6a 0xce40af8cc286e3 0x2b8a661c0550336))) (q (q (w 0x199c1ea88e3073a 0x1d0c41687eb0c0e 0x144c1a78965117e 0x15fc4fd88390966) (w 0x97c22c856a99cf 0x33a4108864899d3 0x1ddc0c581270f2e 0x143c28984d319ce)) (q (w 0x1f4441588390966 0x15fc4b589fb0b0e 0x259445f85c50bfe 0xdc441d858503e6) (w 0x159c1ea8b8e89a7 0x13c467046498ad6 0x15fc4fd850d11ca 0xd146618812971f))))) (q (q (q (q (w 0x171c5c7833f0a12 0x6a43bb86c10c0e 0x198426981a1034a 0x1d0c41687eb0afe) (w 0x7cc41c84b306e2 0x161c3e885851056 0x3442db44d39076 0x33863f6825f0a13)) (q (w 0x161c674cad7133d 0x134e2698cdc99d7 0x1ed41298ad71895 0x20dc2698ce503de) (w 0x330a1b8c37108e6 0x20ea269c813067e 0xdc61b88cc38b02 0x2c1a676c2f909d9))) (q (q (w 0x26343604b0787b6 0x34406b80d90dd6 0x33be29081e6931b 0x2f9a5a1c1411685) (w 0x2f9e63a8199186e 0x4fc63a8c371921 0x2ff461b894c9923 0x134c22f4cf1827e)) (q (w 0x4fc63044d39806 0x4c2630cc91127a 0x4c60c5818d0036 0x81a261c4c31641) (w 0x55c0ac8cf10106 0x11c449e813f18ea 0x16042c183711062 0x1d0c41685a69923)))) (q (q (q (w 0x33ce1b884750c9a 0x48c2d38bd315a1 0x25144ad81a117ce 0x267c67984cf12ca) (w 0x20b43038c910f2e 0xdc441884710e86 0x161441581f304a6 0x20ec2c088390b06)) (q (w 0x251c3754ad18f6a 0xd5403886c097cf 0x55c0ad8513067e 0x48c2548c750962) (w 0x177c455818b007a 0x58447685c50cde 0x2b443bb81a519e6 0xdc441884710f6a))) (q (q (w 0x20d42c2882b03e6 0x2b4641d85810b06 0x11c463089450f2d 0x20e40f983711062) (w 0x1614415898d0b02 0x23b267ac83b0b06 0x33de41d858503e6 0x199c1ea85470ac9)) (q (w 0x48c497818a8ccf 0x177c33384b10952 0xd3c67588370b8a 0x19bc34588d319c2) (w 0x33d43bb8cf70bee 0x11c43a1882d0fd6 0x20e40f983711062 0x20ac568898d0b02)))))) (q (q (q (q (q (w 0x20ec2c188350b0a 0x159c29281f8925f 0xf5447c45258c92 0x134c26d88e5060e) (w 0x149425c85070a16 0x17142bf85ed0cc2 0x7cc3a1882d0fd6 0x18ec3cb8cf3131a)) (q (w 0x33dc11f815f0d16 0x20c4630899f1072 0x1604129847106e2 0x161441581a90d82) (w 0x6943bb8ad10342 0x20ec2c18835125e 0x149606b8be686e3 0x24be2548c3918e9))) (q (q (w 0x182a1b8c37119c9 0x32443bb4ad187aa 0x161c3e88c4b0496 0x8ea1b8c83b06e2) (w 0xa45ec4be782e2 0x56461c8c37040e 0x4fc2578c7502ae 0x10244144c61927a)) (q (w 0x7cc673882a8813 0x3184418883b0b0a 0x1f4428187ed1986 0x181c0f989449053) (w 0x20e441d85851056 0x1f4441487971986 0x324616782929053 0x1bac5c5809319b5)))) (q (q (q (w 0xcfc1a282111026 0x7d429288d304be 0x20e42c2882b03e6 0x1d266dc5f70b02) (w 0x204c0a5814f00a6 0xcfc1a284a916d2 0x143c28888310962 0x1614415877719b2)) (q (w 0x253266cc5811072 0x33642778c010122 0x35c36086eb012e 0x267c47380d101b2) (w 0x33dc2fb866f19b6 0x160441487770fa2 0x20cc41d85851056 0x16942e5813099b3))) (q (q (w 0x4c41ce88e299b7 0x177c1ea85cb15c6 0x169c2e2860d0b4a 0xb7c204413182c2) (w 0x135c20a836d07fe 0x198433c8ae30a56 0x1a842b1855f0a0a 0x33ac41b86670afe)) (q (w 0x20b43f581310f6a 0x239c0f983710e86 0xd2c2c088390a4a 0x234c2c2882b069e) (w 0x161441581f30a4a 0x19bc2fb85811072 0x1d6445544098d16 0x1ed42e285df09af))))) (q (q (q (q (w 0x83412f8ce101a2 0x336467b85f70812 0x16142c081f31072 0x1f4441487771076) (w 0x14ae0ed89088813 0x1544f084e50671 0x20a619f83550d82 0xd5419d80550d81)) (q (w 0x20a44094cd9867e 0x1ac43514829868a 0x4fc66c80550556 0x1b041a28813067e) (w 0x8346414cd986aa 0xe5457145258a4a 0x157c2b1860b16e6 0xd2c1a786670b8e))) (q (q (w 0x17b429288d304be 0x1d0c41687eb0b8a 0x1a2c33785f706e2 0x143c1a589268a4b) (w 0x11ec41884b30a26 0x1d0c4168525106e 0x33dc33784090fa2 0x20e42c2882b03e6)) (q (w 0x1496419883b0b02 0x24c08580491745 0x1bac40986c1013a 0x84419f834506aa) (w 0x263467088d3133e 0x20ac41c85250f6a 0x20ec2c2858103e6 0x33dc2fb84090fa2)))) (q (q (q (w 0x135c3bb45259066 0x1dda26bc0d10c0e 0xd3c4cf813119b2 0x234c12f89450696) (w 0x1ed42e285df09ae 0x17dc3a1882d0fd6 0x133c3528cf70d16 0x149466188390812)) (q (w 0x161441581f30fa2 0x33a467041319076 0x17dc3e88cc30262 0x1494267848119ee) (w 0x4b424f41318812 0x204a096c4b3161a 0x127c14c81231756 0x10262598371161a))) (q (q (w 0x204a26bc1cb0d01 0x71c599853d0196 0x48c1ea88a90c1a 0x12a447285ad052a) (w 0x142c25c85a7094e 0x187c45f86490962 0x17142bf89650bda 0x135c41b88390fd6)) (q (w 0x330c6308797133e 0x20ac30387ed0a06 0x20ec2c281f30eee 0x1d0c3e88131034a) (w 0x5d40cd4525905a 0x4c2333ca550ac7 0x20e425987d119be 0x14944c6c8311986))))))))) (q (q (q (q (q (q (q (q (w 0x1834183872e8a4b 0x1541ea83db1026 0x67447285ad007a 0x1e5c09f88290b4e) (w 0x1d0c41687eb09ae 0x181c0d486c10342 0x1f4409881a50eee 0x11ec41b857f0c3e)) (q (w 0x33c404986ea860f 0x684183899f0422 0x1f4409881a50eee 0xd1415143079072) (w 0x1494183898c8547 0x20ec2c281f31056 0x1ddc33488331986 0x20cc3e88131034a))) (q (q (w 0x9c02a82b8860f 0x14960ce82cf095e 0x173c30482a3171d 0x1024096849f003e) (w 0x15fc30388fb161a 0x20ec2c281f31056 0x6841b8882d0fd6 0x7d418381a90d82)) (q (w 0x1ddc63088310966 0x140c3e88131034a 0x4b666188390fda 0x1924119850709b1) (w 0x198445f84d71152 0x17142bf89650bda 0x20ec2c281f31056 0x20b441885250246)))) (q (q (q (w 0x1ddc0d083710e86 0x4c40d486c1034a 0x267c3cb88390fa2 0xa8e1838cc3025a) (w 0x171c306834b171d 0x19242b385470b4e 0x102647d88bf0812 0x20ac2bf89650c0e)) (q (w 0x12cc41d858503e6 0x1d0c41687eb0546 0x1b040d287770342 0xc1c3e881310352) (w 0x330c096899f1072 0x17b450f88a88547 0x4b43cb88390b8a 0x48c15187b51986))) (q (q (w 0x6840d486c10a4a 0x1ddc41d858503e6 0xa8e3e88131034a 0x1fac2bf840912c9) (w 0x1b040d08743105a 0x4b44cf83070352 0x20e415188310966 0x20ac30381f31986)) (q (w 0x6943bb883b0b0a 0x2b42096c7d10262 0x171c26988e51692 0x1924283850b0972) (w 0xdc43a1882d0fd6 0x20e40d486c10342 0x4b424085211986 0x1ddc4158607099e))))) (q (q (q (q (w 0x19843e88131034a 0x25544b288bf0afe 0x20ec2c281f311d2 0x1f440988259060e) (w 0x4c602389f6825b 0x4b2151c05b0335 0x184351412d99c6 0xdc617a8662860f)) (q (w 0x3372204c2f50671 0x5c42eb412d825a 0x312c3e8824b0eee 0x4b40f787b50b0e) (w 0x4b40f787b5047e 0x37c4a4412d9076 0x135e0d485e489a7 0x14962a187550715))) (q (q (w 0x22a215ec3570579 0xe5c2a545cf8246 0x229418b83388a97 0x181e52a82ca862f) (w 0x14c2304c3db08b5 0x11d42a5c52d0a96 0x16942d386010d0e 0x19a65bb849e8c93)) (q (w 0x32423a1c08703c5 0x31a2a9c47b0aa6 0x28523cbc43701ca 0x18bc1f0482988f6) (w 0x61c27543e18b86 0x2ff45ec45c38306 0x18be09f8207186e 0x2cd2416c4730a61)))) (q (q (q (w 0x11ec2e9483382b2 0x13ee27d85529073 0x159c2b5839b0a91 0x1a8432e84dc8737) (w 0x144565455388e6 0x26360ef8b5e9293 0x79a4cfc2e714e1 0x83438349f78266)) (q (w 0x29c60d18a5a943f 0xeea568c0df0e4d 0x221a599c26d04e2 0xa745264b3586aa) (w 0x2dce030819e96bf 0x2dde3928c5d1741 0x26f435f83450d9d 0x26f626384ac8d7f))) (q (q (w 0x1a651b80690dbd 0x1b7e51b8a910dc5 0x2a46371824b0db9 0x2e3e090800d1951) (w 0x18ea4cdc1271335 0xd4447c4a419482 0x2e7e14a8b9e86a3 0x23025d0c9f510d1)) (q (w 0x694503486990d2 0x281e17c84ea9183 0x1ae25d5c105040d 0x1dea625c7cf007e) (w 0x257a3bdc7d50496 0x239a4f8c9f10496 0x165a62ecc0312ae 0x104190840500f6)))))) (q (q (q (q (q (w 0x49c60d8cd680f7 0x1eec39882448643 0x79e09c81e69837 0x159624584870ac9) (w 0x324613d8275094d 0x32f2654c8db0479 0x1cea65ec0070022 0x4245d541ed83da)) (q (w 0x330e106888c9757 0x21fa66cc41911f1 0x6944a24a399472 0x337e0e3868099bb) (w 0x1ab2670c09712b9 0xd0c3044ce381b2 0x128609384a08c13 0x339610683cd0ad5))) (q (q (w 0x209250fca1f0e49 0x3292673c795041a 0x14c245dc8bb041a 0x23e2674c1cb06e6) (w 0x33ae3ad88631006 0x10422d0c0bf0b41 0xa6c1dc441186da 0x60c5c7429b876e)) (q (w 0x315e0938c5699e3 0x33ce39d80110a49 0x33d63e3816110fd 0x207a67bc73b0a49) (w 0x21f267cc7b31156 0x1b5267dc7c302c2 0x32dc65a4cfd834e 0x57265bc0e90326)))) (q (q (q (w 0x13bc495415d8246 0x35c3ef492b82be 0x19c467b4cff8df2 0x1c3a34cf78022) (w 0x21d2680c011001a 0xf7c4124d03853a 0x20fc6804d058dd2 0x32f63648cbc9a03)) (q (w 0x2cfa683c4b30fb5 0x2232684c8c5030a 0x1182685c6ff07be 0x110c4434d0d98b6) (w 0x3d43934d0f8daa 0x1bfc1e7883a81eb 0x344e6858d0c9a23 0x22e268ac8cd1a1d))) (q (q (w 0x117422f8d05068a 0x5844404d1788a2 0x346e06a86fe9a33 0x7bc3e44d1d8daa) (w 0x31c1d7808e9a3f 0xe7457343af8182 0x348e52a8cac9a43 0x32aa692c34511c9)) (q (w 0x1b52655c2150e76 0x2bc0854b35966a 0x8c0384d27814e 0x208c1a386d080e3) (w 0xcb6196840a9a53 0x1f22695c3550da9 0xd144134d199a32 0x2d841b889629a5b))))) (q (q (q (q (w 0xdec3118c230d1e 0x12541588bf116fe 0x45c0f3437198ea 0x34be24784a683cf) (w 0x2a0631d83471501 0x34090800711b9 0x28664768a1891bb 0x29d435b4d318966)) (q (w 0x34ce3e387bf0f86 0x1a2c1a5834f1a41 0x23b44728ae30b46 0x248c2f24d218966) (w 0x12cc52e4923834e 0x34d61db812c94bb 0x12a2320c1a70c81 0x16c269bc13902ae))) (q (q (w 0x1da2255cb510956 0xf3c41a45b196a6 0x24443564d398df2 0x1b841e787b49223) (w 0x2e8e02c8ba29a77 0x2b46198d1d1a1d 0x1634476863b08a2 0x10a2687cd1f0b22)) (q (w 0x25720a1cbab0286 0x3b405480a31446 0x138438840ed9a1e 0x2640764d0f8e42) (w 0x87410a83ae81db 0x34cc37042158146 0x33340888caa9a67 0x87e34c821b043e)))) (q (q (q (w 0x1b403982d70065 0x80c4f5811080db 0xfc41242038146 0x62466442d78da6) (w 0x2fbe04d8bee9957 0x17ea653c099194d 0x3c2eb4cb7996e 0x22ae0f788aa9993)) (q (w 0x2bf266bc44f19ad 0x3845114afd889a 0x34fe0f788ec9a7b 0xaf2583c449160d) (w 0x92c50542bd8506 0xa9e24382a69417 0x2b0a0b1c0ff02c5 0x40455e4ac38912))) (q (q (w 0x13ee24984fa957b 0x266a538c24b14e1 0x94466e499b84a2 0x80e054820299bb) (w 0x251255fc251157d 0x40455649458492 0x111e2238b768203 0xa6a03dc44d00f5)) (q (w 0x1594573429b8896 0x2b9e23d853a955b 0x320a5bbc57d196d 0x92c4734c8383de) (w 0x1126224860891cf 0x3172225c44b097d 0x94419044bf8496 0x18260548c7e8643))))))) (q (q (q (q (q (q (w 0xe341d1828d1645 0x60c49c4b2384c2 0x6240678269047e 0x16da49ccbf901da) (w 0x2fe449c8591140a 0x85439340ed81da 0x2e3a076cbf901da 0x12cc3204215830a)) (q (w 0x28160c1817c9273 0x216c076c58701d9 0x31fe69e874a98bb 0x1ed265bc4730895) (w 0x323c50c4c1f983e 0x2bdc14e88409a83 0xd2466b4d438772 0x21e416b88251a8b))) (q (q (w 0x2ccc3f542d78da6 0x351e0ed81089667 0x16c26a0cd41110d 0xf3441d41ad835a) (w 0x148e2e485228b63 0x1ee26a4c13f18e9 0x1be23dac7b5079a 0xf4c37a4d4b87a6)) (q (w 0x27ac31748319062 0x16c6564d4d827e 0x16c62d8885a9a9f 0x184624f801f0c21) (w 0x1c5a62ecc5d0f15 0x45c4fb4d51948e 0x34ae695851293ef 0x2dfc5f9815106e1)))) (q (q (q (w 0x354e2ef88aa86e3 0x66231bc6370525 0xf3465d4c05980a 0x2152652c745194a) (w 0x35564428835079a 0x1f1a6abc34505a1 0x48c4f64d598f6a 0x357601f88aa9ab7)) (q (w 0x31762c9858718b9 0x994133881119a5 0x161c3934cd38b0e 0x148e10d85229abf) (w 0x334c13481b30359 0x2e3a0d6c58718ba 0x148c0d64cd382ce 0x34aa0d6cc5d0b0e))) (q (q (w 0x221c446887b0966 0x161c68f857f13f6 0x6e40d081ad0b22 0xf3468a41b998ba) (w 0x4b468f888d01a2 0x6b405685870b22 0x161c07a81b904d2 0x66a07ac1b904d2)) (q (w 0xbe435241b98072 0x148e0998c3684d3 0x164c2c380f510b5 0x3456060872681eb) (w 0x24740f582670b0e 0x81c3178083091a 0x317409f89eb18c2 0x350207ac0f50b22))))) (q (q (q (q (w 0x41c597462f9a16 0x161c68f862e923b 0x87410481ad0b22 0x6b62c3888d01ea) (w 0x9942c3807d1a29 0x17410f421d81ea 0x67461b8587043a 0x66425e816b0902)) (q (w 0x6b46a48263027e 0x164407a821b18ba 0x3d62c3859310b6 0x2ec20b5cd3d0e4d) (w 0x191c36d81ad8422 0x1b6a10dc61912be 0x1ae210ec95f0422 0x92c3ed87df1272))) (q (q (w 0x1dbc1088a7a843f 0x87e5488451043e 0x15aa131c0d50d71 0x17fc45f88e71a0e) (w 0x99623086450c7a 0x12f64e280d91689 0x18be05180d1019e 0x24e63d680d70dc1)) (q (w 0x2c443528b5318a9 0x61c4ff49c583ba 0x16c0cd84eb0672 0x34c20c3c17505ee) (w 0x21043e986ed0422 0x1f7c12587849083 0x42c1268baa93ff 0x27164e28a7b999a)))) (q (q (q (w 0x1c2a588cd3d0c8d 0x2cbe051821b1a7a 0x33c35c804513e1 0x27c606880d50146) (w 0x1dbc10f80f5165d 0x3d454889f101ea 0x284371421f8132 0x87c1e683df0fa2)) (q (w 0x27443bc421f81ea 0x2b43bb8c45076e 0x264c4aa8c43082a 0x8442b5868b0d26) (w 0x1e1c07a8a9101ae 0x87c12587810966 0x2b44fe49f18132 0x114410f824b13e2))) (q (q (w 0x22b45cb421f95ae 0x2e5e0078c4893e3 0x1d04621cbdd177d 0x29d41fb8b45068a) (w 0x284436d821d0c32 0x30ca10ec099172e 0x18bc10e4a118132 0x182210ec0f5043e)) (q (w 0x2ecc091819f0072 0x1ecc5b88aa1052a 0xfdc028833f068a 0x1ec437082111a66) (w 0xc7404c81ef0f7e 0x3d40f7821d0f5a 0x11440568d58843f 0x26449c462f83de)))))) (q (q (q (q (q (w 0x3d410e862f043e 0x2e5c323421d83de 0x1f0c12587850146 0x3d40f7821d0fbe) (w 0x8fc0b68ca8843b 0x190410886aa843f 0x992317c4b31762 0x18bc37a88f70422)) (q (w 0x2ec410886d684cb 0x9961328d3d0e3a 0x1b0a317c2a91735 0x181636886c10c0a) (w 0x8fc11e81db020d 0x190459786b88d83 0x99402787db0966 0x114407a80ad1866))) (q (q (w 0x2cc2132c21d009e 0x104c207836d082a 0x99604c82648c83 0x23e247bcb9d0a25) (w 0xd2c44d889d0912 0x19bc4698a991816 0x12cc0d288ed12ca 0x297451186b8913b)) (q (w 0x13c3ed88ed0cde 0x288c3554a5d81a2 0x29d606c80d70132 0x1b8a52ec0d114ba) (w 0x264511826384c6 0x29741324b2f81a2 0x257a132c21d01ea 0x297613280f50146)))) (q (q (q (w 0xf5469085470b45 0x302c44d889d0912 0x24943378a99069e 0x12cc0d288ed12ca) (w 0x226e1798b808b47 0x99464385a3009d 0x1b6a44ec21d14ba 0x35c05189258132)) (q (w 0x9961328a5d113a 0x105c69e83510d9d 0x2394571830b0e42 0x211443188030eb6) (w 0xf344a388b886a3 0x34d244ec45103ea 0x1054206836d015a 0x18ac44e8ae306a2))) (q (q (w 0x322c132821d11d2 0x28c588435184ca 0xd4406c87210d9e 0x99607a82650fbe) (w 0xa546908b711039 0x159459983b915ee 0x3494345862b067e 0xd4647688e911ca)) (q (w 0x18ac20a89e31081 0x4b44748ae306a2 0x3d405680991866 0xd46132821d08a2) (w 0xe6a420c0a1148d 0x3444d7489d96ca 0x257c06b8924928f 0x3d40518947124b))))) (q (q (q (q (w 0x20824a3c35104ca 0xa5414e833f16e2 0x20d46aa83b911ca 0x114447480ad0c56) (w 0x251c132821d10ea 0x84425b8a18843b 0x87404c8cfe84cb 0x152a10ec0f5128e)) (q (w 0x222443f847316ca 0x8fc0e381dd02ee 0x1d8c3508679047a 0x1e2443c824b10d6) (w 0x33624a3c80d0d82 0x144c2d68399096a 0x19bc31d83550886 0x34f436949e391da))) (q (q (w 0x1d8c42489e314bb 0x694392886b1016 0x3d43f188850496 0x126c5f449e38f12) (w 0x21fc51c889909ba 0xb7c17a82f9104a 0x1c944f1842d081e 0x23a435086210cba)) (q (w 0x22143c481a50496 0x21e444680f50fc6 0x87407a87e3128e 0x27bc24dc21d1912) (w 0x251c40686c0928f 0x30cc2214947843a 0x26bc5bd80df0da6 0x7bc476863b08a2)))) (q (q (q (w 0x126c05687c70e4a 0x278e10e8947110a 0x144c20c84170b7d 0x278c41283451806) (w 0x18ec435880b0ec6 0x221443c88ed0cde 0x21244a387c703de 0x6a452e45bf843a)) (q (w 0x3d43f187250b7e 0x106a2dfc21d110a 0x1444289830f096a 0x11c0dc840e9473) (w 0x28e40d081a90da6 0x349460184150732 0xff44f18825068a 0x23b431d866f0b7e))) (q (q (w 0x3d43f1886b1016 0x7bc24d888510f2 0x322410e89470f8e 0x34f434441b9843a) (w 0x36439286d30146 0x3d410e87e30372 0x876509844a8373 0xff602c85990072)) (q (w 0x28841a382e70c39 0x1f6c23983fd0f9e 0x34f435c87d106e6 0xf343858add0fba) (w 0xff63f087d30fa2 0x87224dc5830e4d 0x1e1c3c1877708e6 0x1fc375421d8f02)))))))) (q (q (q (q (q (q (q (w 0xcec10882950df6 0x17fc313833f1416 0x17144b288e50c0a 0x37c619821d0496) (w 0x1642cc80cf0072 0x240a10ecd3d08a2 0x1dd4359829d05ce 0x1e044fe87830eee)) (q (w 0x34322dfc4510496 0x1816476863b0b06 0xe4359cbdb033d 0x126c02c8599043a) (w 0x6e407a8ad707fa 0x16fe2df8604843b 0x16fc0b880570d65 0x2646198d3d043a))) (q (q (w 0x3d456b83fd0936 0x208a10ec4510372 0x2bdc4f285bf853a 0x4b44c983b70772) (w 0x348c5308d130c76 0x34f412b821d02ee 0x2b5c24d80991866 0x282a10ec4510372)) (q (w 0x3402302c24b0e7a 0x31045378c2f0362 0x1de2359c17100ae 0x1b0c10886b30c0a) (w 0x34f404c821d0dda 0x6e407a83fd0936 0x222a10ec0ad15ae 0xe45c443fd8b06)))) (q (q (q (w 0x1b0e2c188808d67 0x20b239ec0471849 0x28c4ae482d86e6 0x6e410e85831207) (w 0x13b413b8108843b 0x14ae29581730486 0x2bdc1dc85bf10ed 0x251e2c187c88b7f)) (q (w 0x9944f1c0990dfd 0x28340db8b8e84cb 0x74c102819f033a 0x91c1b685450a82) (w 0x356437089bf0422 0x2b402b8099025a 0x1eb4005800f08a2 0x106413242478f7a))) (q (q (w 0x1d9c4078ae3082e 0x7bc1e6887b0fca 0x1506056812c84cb 0x160c07a894704ca) (w 0x148a10ec21d0372 0x331c3334265836e 0x298462a452382ea 0x42c08381130212)) (q (w 0x6e42c1884a937f 0x6dc099819893fb 0x87610e89fc941b 0xe44fec00b12fd) (w 0x285c11f86c11427 0x29764f786c09473 0x12aa588c0cd1901 0x28e410e44ab8016))))) (q (q (q (q (w 0x5cc6764b31815a 0xbe436d4b658a56 0x29c1ef84130142 0x2baa5c4c3cd025a) (w 0x1034207836d05be 0x11cc33d865d082a 0x22044b286a115c6 0x347c43d888b0f92)) (q (w 0xe14637812c972f 0xdb417c82f312ba 0x18ac20a840d081e 0x2e5c68f88e915c6) (w 0x1502598c21d1662 0x6e42c18b31079a 0x18ec4c787b29663 0x1054203845d06be))) (q (q (w 0x25721afc36d0f7e 0x18ac1da8c6d05ea 0xc7409683cd11d2 0x1ecc2cf86b6931f) (w 0x1ccc01c82f50e7a 0x1f3a39ec1ef0f7e 0x1cf42f04b979442 0x263c0dc89c5025a)) (q (w 0xe0c4e2812d079a 0x1034207836d0712 0x178610e8b3101ea 0x210435284270ce5) (w 0xf3409683831712 0x105410e8b3115c6 0x3d418e84278bc2 0x91a18ecb3115ae)))) (q (q (q (w 0x104c051873304d2 0x91e56b81ef082a 0xe0c6ac835f0259 0x6e422881ef048e) (w 0x109c07a821d15ae 0x160c59885e1063a 0xd6419a421d8372 0x36406b86aa848f)) (q (w 0x34453a8b2e84d3 0x3d410e80a3124a 0xc7653687e4843b 0x10f21afc2f90749) (w 0x338c38544278ea2 0x1cf62c1888c8bc3 0x1c92420c21d0372 0x28e2492c6d301c2))) (q (q (w 0x113c388498f815a 0x27162c981f2889f 0x16a644685a90dfd 0x2aba53ac58503e5) (w 0x4f41834b2f90e2 0x67c0a98cd2860f 0xf642b54b31833a 0x17e445688bf093a)) (q (w 0x231c1a683530bee 0x15f425981a914c6 0x1134413434d8422 0xf6653a83539096) (w 0x1084226c4230e4d 0x2e6e0318c429713 0x29d4562cac50259 0x2ec623e812c973b)))))) (q (q (q (q (q (w 0xf8c1df89790669 0xdc19d4bb383e6 0xf8c1d086729817 0x231c35643a187d6) (w 0x9d413b8334918f 0xddc19683c2984b 0x9e413a83c2865b 0x31060728726985f)) (q (w 0x23fc53a80a91205 0x2eac04c822e9207 0x1c9a621c113021e 0x240c2118c5d94ea) (w 0x2ec40568b9d03e6 0x34bc1bd4903815a 0xa0413a862286f7 0x1a6608586991886))) (q (q (w 0x2fca461c8c3081d 0xac41c786170216 0x10ce2198352871f 0x25e455783790d1d) (w 0x31760728c5c98df 0x2412643c83303cd 0xbd44fe4905841a 0x9dc1768aae9917)) (q (w 0x1d74177838e9953 0x71c30d4cc792c6 0x159e2be81f90ace 0xe3a30dc5930385) (w 0x334e159896305ee 0x25821f5c3eb185d 0x3943904cd990e2 0x4c5604ce383e6)))) (q (q (q (w 0x2a9a560c009001e 0x261c0f98b2f077a 0x2a9e0f9858507b2 0x2cbe35680d30dad) (w 0x108443888111539 0x2b042194a9d83e6 0x7cc5538a9d133a 0x7cc620846e8867)) (q (w 0x107432f499d8866 0x30bc0f9899d083e 0xf640f985850866 0xf4c374441f973a) (w 0x197e06986ac8867 0x2676084811318a9 0x1a941d04a9d80be 0x2a9e0f989630743))) (q (q (w 0x2dc2560c0a512b9 0x4ac5244b9d877e 0x1b240e181a9069a 0x3ac07780f10de6) (w 0x1e7c24181f301a2 0x1df45df434d9206 0x240c0f98b190d3e 0x32ac4824a49866e)) (q (w 0x70c48180190b1e 0x21ec482c1f30b26 0x331c07780d10b0a 0xcdc0f9846b0566) (w 0x16140528a49111a 0x11ae20f81f30566 0x27e45b889f10bed 0x1bfc36a878b08e6))))) (q (q (q (q (w 0x21ec25989051116 0x163c2c981c30e42 0x241638f81f30b0a 0x22f44cec10b1339) (w 0xcdc23782b3014a 0x42a4f8c1f30b0a 0xac424b837b014a 0xbbc1d081f30b1e)) (q (w 0xcdc4f88aaf154e 0x11ac0f98585083e 0x83432f89048743 0x640f985930386) (w 0x33c029888d1206 0x11bc33f809b1946 0xdc42358585066e 0x12040f9858f083e))) (q (q (w 0x323c443446b8742 0x7cc2c785850ad6 0x1b3c06986f8920b 0x29264fc86d493e3) (w 0x19d412f89f10dfe 0x70c2c785850afa 0x225233ac1f30b26 0xefe0f983e3077e)) (q (w 0x241434a85ff0ce9 0x1b7c240858f06e2 0x7cc2c989030032 0x1e24069896c87c7) (w 0xf8c37e86d310f2 0x1b7c1df803d00a6 0x11ac1e283ed173a 0xcdc1d0848106e2)))) (q (q (q (w 0x240c00c858f083e 0x21c40f985930386 0x313a1d0c1f30b0a 0x7cc1f680ef00a6) (w 0xf8e052899c877f 0x2472235ca35020d 0x95c05286758222 0x163c1598cd307c6)) (q (w 0x7cc19b8ba30b0a 0xcdc6548bb287c7 0x7cc20f83a107c6 0x1a542ff89f8923b) (w 0x21941df8a5f0d92 0x247443686f317e2 0xf8c1e283ed0dbe 0x163c2c980190386))) (q (q (w 0x107c48181f30742 0x103c17589848743 0x23fc206838506ee 0x7cc1d08337156e) (w 0x1614438841f0566 0x125c085437783e6 0x43c63a43858d4a 0xefe24b83a1820a)) (q (w 0x25741f6c05f1461 0x103c17582931616 0x309455b88ff0b0a 0xddc096847d03e6) (w 0x42c1df4377883e 0x21c41bb43bf892e 0x1d821bbc1f30b0a 0x4b41f482a907c6))))))) (q (q (q (q (w 0x11f41bb828703e6 0x31740f943e387b2 0x247662081f2883f 0x7ca33ac10b0ce9) (w 0x107c237844d889a 0xddc0f983e914ea 0x107e56283e987c6 0x107a227c44f0e25)) (q (w 0x6a42d4441f94ea 0x34436a887b110e 0x3c40e180ef01d6 0x2eb41df85a983e6) (w 0x163c2c283770502 0x11a447f83e9025a 0x25b620f83e303e6 0xaac24b8b710ba1))) (q (q (w 0x267620f83771206 0xbcc4b684810b52 0x163c0968469081e 0xfa420f83e30b0a) (w 0x2e2420645a983e6 0xcd417a83850712 0xaac0f98adf133a 0xe161f1841f06ee)) (q (w 0x19cc02f83890161 0xa2448186a5019e 0x16a41f4841f06ee 0x42a4b6c38507c6) (w 0xbcc5438b851656 0xa1c0f988bd12da 0x325420f83e306ee 0x1b6c069801492db)))) (q (w 0x1a7c02f80530436 0x2eb41e282cd112a 0xa040f9846f11fe 0x107c1bb828b0512) (w 0xe141f18c950b52 0x21b84a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098310),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1490998),(17,109412682498185),(19,127008760782983),(38,792729752825897095),(39,95663820357678),(52,1116992773347090489),(54,53198934889711963091353734),(56,62871485216827957081940110),(61,64640729236572871077548868048787881999),(63,12618090910408166268998),(92,12416393279),(93,1094481374629412998),(101,1139545412208287850),(118,869295339906777135),(121,68916594069877852527411339),(122,136352395354206),(123,2974031),(125,80273610948643),(128,3689646084756601200646),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,26911473698),(135,873791246241448070),(136,873793445264703622),(137,873797843311214726),(144,107214464712872),(150,1753174),(151,1324114368627269638),(152,842269899086766219),(154,792729753027199111),(157,96718234826095207838384153),(161,8523269561548874596490),(162,819750800968704134),(163,1035923583082487942),(164,1035927981128999046),(174,8560118009301033877543),(177,54979474079787),(178,477436539975327778),(181,16912621707),(183,76171182131347189529133243),(188,837765199746654346),(189,1053944579064430763),(190,1053937981860438154),(191,1053944578930204810),(192,1053944579064422538),(195,9298240006266692165771),(201,102816552321087),(213,4132521059414798778384),(214,299615645461891771488432029721),(220,74962256289190918019096670),(224,1080969475564880016),(225,12885680192),(228,11437260581316103290899),(232,828762948898177171),(240,133603213525139),(241,837769598330101906),(242,1089971177462849682),(243,8929264565456276480169),(246,1103507265045233832),(247,516155),(249,1835103),(257,1040433231030493322),(266,1067478468093370536),(269,614091709846594429798029451329),(270,74961887142613322434355294),(271,1026923531659968651),(273,14429921343),(274,995415378779332754),(275,864790096045736000),(278,6862977020473640075402),(290,6711361570),(291,72846193301955953345216706),(294,76171477315281164759933111),(295,68917073748281861346967709),(298,8301998703555919364230),(299,16242229475),(304,1053962723422486666),(305,7084234350619175419937),(306,1085468127255666827),(308,684626314707607585),(319,873798945171652742),(333,6936839130323467267478334730420230),(337,932341891634380939),(338,12027736546106405347334),(339,540489686490611746),(342,1085481323139809415),(345,118211460325511),(348,963883583378350214),(349,69521204589670402503540930),(350,8486515704233438339277),(351,102266795728959),(357,8412701699742960730254),(359,127008761258150),(360,3579064714900986708000),(363,6774938895399978805198602399047727),(368,2028466291749516073564784185065478),(372,1486237360290627659),(381,1053962173398221003),(382,981897982156300426),(383,1053955576194228362),(384,1053962173263995018),(387,70729798237272470224715911),(395,72543814313632103021019278),(398,986403780001243200),(400,2089320948200596116642836349575182),(406,66499000725604620700360911),(411,13893132383),(422,4645070452503057890960273020993614),(424,41210936217144999832714471385328238624),(425,138553096519775),(428,8892357580805304344770),(429,1657439569421598768),(431,1139539913039126667),(432,936862535436583047),(440,74962330121229603585056975),(442,247615514129579597174357114886),(443,136353402126431),(445,9150666051479267909830),(446,614091710584585833374241325254),(447,8486511180284925698087),(450,1117026313754509407),(453,981902380739747986),(454,1089988771796639890),(455,69823436044572409723961478),(456,1089990970954113170),(461,13873626949019069382712),(464,614090803558139176332473483398),(466,139102919409821),(469,1094503917571219669),(470,8117522254519789093010),(471,810735904394248338),(479,614090803558058118689227686026),(484,122408203798455938494070850),(488,69823509818040105039192202),(492,14631419999),(496,2434136767347830231678982132613144),(497,136354073280607),(499,9150688574425945243852),(500,136353871954015),(501,136904298913987),(502,13960339591),(503,9187505488733838868674),(506,8412728726838417309849),(507,2454451367624149564049094705676313),(508,1117015867454570701),(510,16242319474),(516,986402681496125579),(520,120960977551443),(525,30226576990133590396829762),(527,136353402175583),(530,100949254004974105169363023),(531,76171292771278136769462476),(532,873799495061913738),(533,8412710713539151020189),(535,100949475365906288218857546),(537,7600743172038122463310),(544,1135030266232520860),(545,106389641527148872540094481),(546,28714386540301395475767313),(547,871584748658485019619367772192),(548,12987052816778924777545),(549,4243192539750364536882),(550,138553297952863),(551,117661569876063),(565,873801143523819654),(570,194620672491619),(571,194621209362531),(572,194621209395299),(574,14630510679),(575,1117027414004367539),(576,16242262243),(587,127007553347719),(589,1974428),(592,108202698242195238399959087),(597,1090000317138518155),(603,36573880323514957749043234),(605,1621357445551800392),(606,7084337934513203847201),(607,279803768724178326555694850080),(609,1085494518957334697),(613,139099898642478),(614,1117024664621220008),(617,788216256720977998),(619,13577312602188029632529),(623,114363102445713),(624,4169401060405654708286),(633,1139544311555596466),(634,9298276039463032791218),(635,72846525446946367144100034),(636,1085496717980573866),(637,626471715551038917278556504230),(639,1080994218401956012),(640,1135039063399170220),(644,13020651553),(654,119861196963930),(657,1135036313881665675),(658,8966135553199758000274),(661,71032730672954528108724358),(663,1878064824006098994),(667,136355885244595),(672,1499222),(676,204517015437396),(677,13726043988680449474610),(681,34760565381074806249078826),(684,1135043461982617780),(685,71032730812578761746538634),(689,1058442681200525451),(690,206716307021912),(691,62480003950575349193990899324324085815),(703,28454928446),(715,1751936541212688390),(716,8486466158039661658246),(717,1769950939722170374),(718,837748151007264784),(719,31133418919791602167971857),(720,14942272563558670942214),(721,2454451367624149564040848771244064),(722,26039058466),(723,27448344610),(724,136353401806943),(725,129204361674891),(726,3579091739247529934880),(727,8929305058264664907793),(728,1135030265761964121),(729,3186959),(731,13020651680),(733,3547417),(734,3318049),(735,846824135369716860208856891479),(736,3689754181594428039202),(737,129206173704365),(738,28991799358),(739,27112800290),(740,12550791341),(741,3186983),(742,129207784546474),(743,11437733493362508881970),(744,8523413684433464967302),(745,1139544311555612853),(746,113811266068646),(747,12282052694),(748,1634873192169013304),(749,20334755902),(750,2744623),(751,3547439),(752,864776900026572833),(753,2892087),(754,13577312602188029493265),(755,1914089222441615402),(756,1067464173972209803),(758,3547447),(759,1116958682111197208),(760,3350841),(761,1058448728514674830),(762,80273610948675),(765,105565331505215),(767,3547457),(768,3187043),(769,2028456387322359838346025126608914),(770,3468280650622654742545),(771,581900735574761486513669161099),(772,106664910217354),(773,14942313105852063088706),(774,15052993570294320398402),(775,3318091),(776,487301631484064890391735115939970007236679),(777,80273610948709),(779,7969961822627082592394),(780,1035908187906162790),(781,15100272704),(782,26599578134329822517215302),(783,3481935),(784,3514703),(785,74962256293719262832951494),(787,3449175),(789,3514711),(791,626466576730762747728709083330),(792,68625776815219043325679982822327705674),(793,3416411),(794,3514715),(795,571997214891525551191091675330),(796,1089951383434608754),(800,66196141545407572781752352),(801,2454451365810650127132864987725856),(803,1080944184179867760),(804,916111901088998416896095567906),(807,16174661678),(808,7084360467906450227263),(809,601710194387062244390360170690),(811,4132543606553617956898),(813,3383659),(814,3416427),(815,702640711069343769),(816,3481963),(817,14161338506),(818,127008760971399),(819,1058470169058599051),(820,886399526425369468378483572770),(822,85771705991302),(824,124806650757288),(825,9298276039463033012434),(826,76171182131329593450250374),(827,13355924648408021327914),(828,3416435),(829,3449203),(830,8744783628215627874498),(831,8412728729037172129949),(832,423372453591834674),(834,222109201481812),(836,1116972981198831736),(838,118210385412120),(839,1040450275608510671),(843,1053922586415644778),(844,614090803557986047897828933766),(845,767575416430541658444316205106),(846,1121523315976560841),(847,113809252540462),(848,27918057534),(849,8633913992245169733770),(850,15705358563),(851,34760417753075723381891134),(852,1135012666797334575),(856,64685206127272410331078795),(857,114363102224523),(863,1080977169931051089),(864,873801144329126022),(865,16175153258),(877,684627416971264024),(879,1116998270905163831),(897,102266997989522),(916,68613440138143526198296711),(917,977398780709625990),(919,12322934001327489499150),(921,837749804301860922),(923,8634112159971199967296),(925,1026919683100868776),(926,16644972664),(928,927821796849270862),(929,950361788171845811),(930,963869287847886934),(931,981864992377716826),(933,1008886590141939808),(935,36574286111353832382849049),(936,133605831188693),(938,133605831123122),(940,1310735),(942,70730683825120790760251596),(944,8634058125577939419334),(946,15235211402),(948,138550546104488),(957,1008911881324986431),(958,7933036814229268979851),(971,16980385949),(986,8265105217604838694970),(1044,73450914551752541345202310),(1046,111829881547431942942285874),(1048,8486466127797655748697),(1049,1040455771153162409),(1052,9335147005214604058805),(1056,9150620989088540139614),(1059,34458297014653207179313158),(1076,1089970077414260850),(1095,8412701699742423433355),(1096,1121530461661241528),(1097,200118431989836),(1098,68916778559838786648817806),(1099,864786795631353905),(1100,12322934001327489499206),(1101,71032730817082911062605962),(1102,113643491669308518970097698),(1103,1026942225639678146),(1104,15839617219),(1105,113813010628689),(1106,113813011112078),(1107,9150233644884560453681),(1108,11437526296992653131814),(1109,11142315338119512449038),(1110,3383655),(1111,8929021365024385925136),(1112,102266258858047),(1113,9150621011627119288416),(1114,9150621011629736509529),(1115,2810177),(1116,9150666047626010296409),(1117,74960116241692341310070841),(1118,123709890879627),(1119,3449209),(1120,111225344855148633803726895),(1121,120960977207435),(1122,1094503917571096746),(1123,792328778562779598690661629984),(1124,72543814259588907627249807),(1125,1544801199621603384),(1126,23690199102),(1127,1094503917638443206),(1128,111225640025567413313937456),(1129,68457696234288978104637167672406442016),(1130,1044962120431952007),(1131,3383599),(1132,8412692696941886718105),(1133,8412557571359201657000),(1134,1026919682631073959),(1135,139103254282336),(1136,299616551934922587820161171488),(1137,13872496542763753201752),(1138,3579091737048506679328),(1139,11806425149669892284448),(1140,28723363902),(1141,133603213631658),(1142,27716730942),(1143,16174727222),(1144,36573843357957120254591001),(1145,36573843430029008950460454),(1146,450396249506594822),(1147,279805884528897659534250999840),(1148,3689727158896883679266),(1149,3481959),(1150,34760565381074805980643366),(1151,120960977592459),(1152,2028466290842674116885172300431366),(1153,1499231),(1154,113648177664730143484739640),(1155,2629935),(1156,129205167079599),(1157,8965991420966902775942),(1158,9150593986187910349000),(1159,8412670175645416308881),(1160,1080949682140356689),(1161,8043465016613079097377),(1162,1094495670428688586),(1163,1540284404713799705),(1164,9003105606939157643476),(1165,9150548930945954291766),(1166,16912752735),(1167,32947139744648418761965634),(1168,3023183),(1169,34155991750262405615443985),(1170,136350247354384),(1171,490950640211165218),(1172,1163297),(1173,586835264369383258416033947662),(1174,91277699689437103546294314),(1175,74962256293718159898493070),(1176,299615645461936815731579936785),(1177,129205167079563),(1178,73450914385104509913620614),(1179,270351),(1180,7084387477404552478753),(1181,4464634535077439062072),(1182,1044962122311065775),(1183,16308986003),(1184,559606930624056423382736355374),(1185,1139543212648317130),(1186,4464535439940503601184),(1187,16174759994),(1188,15100928145),(1189,13892968608),(1190,963850593868234838),(1191,15772115119),(1192,1134987380043857966),(1193,864791193812328511),(1194,3514721),(1195,2892097),(1196,11437260581316103331878),(1197,3449143),(1198,138548264124550),(1199,864771402066083904),(1200,68917073748282960456048834),(1201,1040449725382910154),(1202,28186492990),(1203,133605428519127),(1204,139102919450829),(1205,3481903),(1206,76171477315278417389879391),(1207,8264798949191549976654),(1208,8412526042313250930856),(1209,873801141846098054),(1210,69823804979453883109982342),(1211,13872496542763753201720),(1212,8412728724089973891266),(1213,810743601982406702),(1214,67707852753721205614714937),(1215,1089991520709853330),(1216,113813011087535),(1217,8301989711202151415872),(1218,64080595611984007657504902),(1219,14765744323),(1220,117659959230603),(1221,3383607),(1222,1094498968963309715),(1223,1089991518897758342),(1224,1008924523830001760),(1225,3383639),(1226,127006881423399),(1227,819735405792378934),(1228,8539496118570289373311757392994342),(1229,3800452647788931833870),(1230,1117019716349198431),(1231,109411771653779054783848495),(1232,9150593984536427307062),(1233,2892119),(1234,9150593972441799458873),(1235,13892845707),(1236,15100985398),(1237,113811266068650),(1238,14315123807345938333762),(1239,11745362059),(1240,1139539913509036205),(1241,864775250356781120),(1242,16309330098),(1243,3023159),(1244,123156108025952),(1245,7084369478404239851583),(1246,1121523314097201318),(1247,614091710621479301175191879814),(1248,864771402401169472),(1249,78624410157102),(1250,1581151),(1251,138550679429167),(1252,1062978718233223343),(1253,1094504467595583658),(1254,139103322202322),(1255,3383631),(1256,14765744211),(1257,1094503917571162290),(1258,1135030815182938224),(1259,1085494517078286505),(1260,2941271),(1261,31435871735624143372541990),(1262,1035945575462789254),(1263,1044962120432017583),(1264,1040432130981970062),(1265,16912932888),(1266,8929260079443331440723),(1267,842269348726947979),(1268,133605428519125),(1269,15503745190),(1270,13208413754460270542886),(1271,12550791307),(1272,8855121781696299016225),(1273,8634085096041432768608),(1274,16309330130),(1275,8929061902373466005673),(1277,3481969),(1278,1089991520709853323),(1279,1080969475363045439),(1280,1080987070167130256),(1281,1085491219147604166),(1282,1053939631262097546),(1283,1062978719373934731),(1284,873797845257437327),(1285,11806208971939372072977),(1286,1085468127255675049),(1287,105563922047040),(1288,1117015867252990041),(1289,1089991520709599371),(1290,8523413693231168536710),(1291,1794243),(1292,4464580491881910616120),(1293,12550873269),(1294,1094503917571063974),(1295,1116992773615525945),(1296,8486466149785069477952),(1297,10738606219),(1298,6643924998),(1299,13872496542762679066649),(1300,91277847263391892178780174),(1301,1094503917638443174),(1302,9150639008432972570679),(1303,12953297038),(1305,100616992014382),(1306,1532051),(1307,1116976274834137143),(1308,8929210537654112149638),(1309,67707963330591315329187984),(1310,101716571013289),(1311,127008760971335),(1312,1589827849979445286),(1313,32946918311656992138608674),(1314,1085485721589465289),(1315,1116978479696191577),(1316,792357792782450349790854578201),(1317,120410080764051),(1318,13208332681418425950255),(1319,9150566928848098377817),(1320,9298240006267967611082),(1321,1058466322848465038),(1322,129207784038539),(1323,15101018170),(1324,16711680064),(1325,96718529974004236018909216),(1326,873801144329429126),(1327,13872496541113814548536),(1328,1139543212648317098),(1329,279805883901577742343670726688),(1330,1116999922856960055),(1331,13651108582383788974135),(1332,76171292834334579537576138),(1333,12885884992),(1334,139102919475357),(1335,96218677321870),(1336,96718529974000387191210001),(1337,8265069165717538734161),(1338,2072671),(1339,111829918476942290041921591),(1340,106115355648058),(1341,623996742166607659126263726214),(1342,105565600006207),(1343,106115087212598),(1344,106691282672723124969152526),(1345,129207314825423),(1346,1693481561116835896),(1347,76171182131347190535807180),(1348,1080943079768596527),(1349,1396207697866981431),(1350,14697603155),(1351,15101067328),(1352,864786796167815192),(1353,9150688548034176155800),(1354,34154552728566677006188569),(1355,123707944345664),(1356,3449191),(1357,1040449725315760270),(1358,5111781311830288897712881663074442),(1359,129207382008015),(1360,114363102478511),(1361,8707921672960638042284),(1362,8486322025257252274310),(1364,12885688384),(1365,8855301946026721869968),(1366,7626485626920758319577906935300162),(1367,8412728726839155589314),(1368,1116998273120706712),(1369,105564525297722),(1370,7084387452663326171179),(1371,8412728729038447247554),(1372,105565062168634),(1373,13872496542762007986201),(1374,30225580726326077036027943),(1375,3837386676579871416367),(1376,138552894636166),(1377,4021867640762111950914),(1378,138552828084319),(1379,76472970792329437045653698),(1380,3948017612972844769342),(1381,15100682382),(1382,15100682379),(1383,12953534522),(1384,16912752793),(1385,9335079443521531822237),(1386,10268844174),(1387,16308986039),(1388,12766097270135124099163),(1389,133605831172309),(1390,15772115083),(1391,1058466322915647686),(1392,1094498968359362743),(1393,3579091739248066805792),(1394,500915750973232424705161973518060919259202),(1395,1099011915513651410),(1396,127007620407462),(1397,916185041101089603360561643579),(1398,71032878224384719387189382),(1399,16711598134),(1400,15033368672),(1401,10537279630),(1402,14698561629),(1403,1540294300586934359),(1404,13892845713),(1405,13892722721),(1406,12322906976431257542726),(1407,118761685827667),(1408,11745362065),(1409,4464535438291236175897),(1410,13577312604388730871887),(1411,12987052816778052313120),(1412,106389936675054052161355801),(1413,120960977641619),(1414,13208413754460270772294),(1415,73450914556265487358607560),(1416,873798944769187978),(1417,11843246596168608317472),(1418,896312544523829383),(1419,113813011087499),(1421,7158165463547801387146),(1422,12953444497),(1423,623996742166823858302160109778),(1424,1044962122311000233),(1425,73148646149317541103812746),(1426,118761685926023),(1427,105562848215104),(1428,29319919527920163474620441),(1429,114363102478471),(1430,113813011087495),(1431,702645114417717281),(1432,68915671633582329186009230),(1433,188030850416707),(1434,1135039057157169233),(1435,1121523315976364201),(1436,1121529913046130869),(1437,1540279456911450119),(1438,1085496717980950733),(1439,1094504467595583690),(1440,70126220951341723301773506),(1441,1040455772629491847),(1442,96217066496016),(1443,10738704477),(1444,1630361895557636173),(1445,7674741838960152158350),(1446,139102919065757),(1447,14698561611),(1448,129207382007947),(1449,12550856885),(1450,1139544311555924178),(1451,139102985822317),(1452,1396214294936748087),(1453,15200409884801068564512),(1454,15100780686),(1455,108202661326189092844003375),(1456,8929264583050610270409),(1457,1094477526137757862),(1458,71032730817071915745009798),(1459,34155733495852521648275488),(1460,8560329705972183711912),(1461,13651581526867331268658),(1462,31737992514565309171515426),(1463,1085496717980852429),(1464,114363102445743),(1465,932341341542989959),(1466,1121529911972421813),(1467,100067236323391),(1468,8375664084311025746090),(1469,13892821137),(1470,9298240006267967594698),(1471,1044962122311327951),(1472,8670987639222433071242),(1473,9298240006267967594703),(1475,70730204160228680669446282),(1477,1058470171206344843),(1478,105565331357759),(1479,1026919682631098536),(1480,8265136760399987286172),(1481,279804675603033005059975168034),(1482,93696068076206600116174903),(1483,8486466157489234174016),(1484,1058470170803527855),(1485,932341339932147846),(1487,127004733939783),(1488,15369650290),(1489,129206576603275),(1490,1121529913046376658),(1491,133605361270931),(1492,129207314800733),(1493,7158165463545855164550),(1494,133605428519059),(1495,1044962121035997319),(1496,14631485535),(1498,1049465169229701254),(1499,1121529913046163637),(1500,1040428282691272873),(1501,69823878752919380542677186),(1502,986406528444915883),(1503,7158124910807975280774),(1504,1630427866859126826),(1505,1896072624640639014),(1506,1103514961828012178),(1507,571996609764109550678333390903),(1508,16175071328),(1509,15033303136),(1510,1310855),(1511,15975159617400802197518),(1512,138551351492671),(1513,11437499272096421175334),(1514,1135039063399309484),(1515,1094498968963571890),(1516,106664641511558),(1517,102816619511975),(1518,13893132463),(1519,1094498968963571893),(1520,73450582456316567458594962),(1521,8966135548799832473746),(1522,8634058125027579388042),(1523,102816284008587),(1524,3468267135425726201894),(1525,968357492030488600),(1526,113262650990670),(1527,14429536280),(1528,125908511481958),(1529,1040455773166624934),(1530,1089973926376145042),(1531,1053962723153567882),(1532,16913014945),(1533,128657558978707),(1534,11812593799),(1535,1085496717980590253),(1536,129758144512139),(1537,12987016787981905813536),(1538,8633913992795529773222),(1539,1053944579802652841),(1540,13577348635934797389872),(1541,936862535571259531),(1542,3579082729848245248025),(1543,16308986037),(1544,13355929156955920621615),(1545,1094503917571219657),(1546,614090803558139179633424580776),(1547,5030631863957386563715866889134251),(1548,65894353330339971014918343),(1549,1523770),(1550,3579091724402445123609),(1551,9150548933144977547322),(1552,1099011914909573335),(1553,1117024664621293736),(1554,13960339651),(1555,74959009283906837427200087),(1556,1008923974476701785),(1557,1117015863091470423),(1558,8707921672962785788108),(1559,14497276099),(1560,15101075598),(1561,1117015867252736089),(1562,8929233021562488823895),(1563,96768768655499),(1564,128104850071694),(1565,105565397893184),(1566,1253430),(1567,8634058125027780444298),(1568,16913277089),(1569,74960559017599351705911430),(1570,12618117945200271351833),(1571,8634121186418619629703),(1572,106665178685574),(1573,7600923328665922953231),(1574,8855364996965891448886),(1576,1139532216457936950),(1577,1080994218401956011),(1578,9298276039463032750258),(1579,108203104088588605979025455),(1580,106114550341678),(1581,1135020365459497041),(1583,9298240006267967250602),(1584,74962256293718161173700783),(1585,16174809152),(1586,1040432681274720431),(1587,132504036835392),(1588,4746653365566915461945481910894726),(1589,554655169286210679480819122208),(1590,1135033563759697991),(1591,4929197530902579479962050457338050),(1592,864791745514299456),(1593,4746653365566915461932287771361414),(1594,9150666051479267508390),(1595,69823804974949733793865862),(1596,4929100957977402469016370397888576),(1597,69521130766643865874161798),(1598,1040432130981437511),(1599,8264848490437457002592),(1600,873798944769032330),(1601,1396179110363332663),(1602,1121521114201645228),(1603,8929264587446643253417),(1604,1116993322163945592),(1605,1089991520709894283),(1606,299615645461891783585207672888),(1607,1135043460975173737),(1608,15571148995),(1609,864791743568101440),(1610,1974367),(1611,113811735830666),(1612,114363102257287),(1613,819743103312715800),(1614,15100739608),(1615,9150639029324163661929),(1616,4624869764775942602002249773301894),(1617,10201325592),(1618,74961665921321318558793817),(1619,12282052632),(1621,1080969473349263407),(1622,8671005660219421343883),(1623,103371422700298190545748056),(1624,103372086810108647520862296),(1625,8486430115490425069607),(1626,102266259095598),(1627,34760565381073157921366066),(1628,554653358258817627955743113248),(1629,1008905284121591904),(1630,810742502202146832),(1631,1035926881885814886),(1632,1906744597028558015456429025345550),(1633,1135043449901752375),(1634,9150620988537844391975),(1636,13087727702),(1637,837769598330101899),(1638,138555110088899),(1639,927841589534507071),(1640,1099011913835569335),(1642,132502896590993),(1643,12322888959833724805134),(1644,76170628665970735504285890),(1645,6125540270296251815459789973307426),(1646,36574175430877293685628960),(1647,806196014507032631),(1648,138548733952138),(1649,131952200777823),(1650,113643491624268673533354039),(1651,9150512902143969075257),(1652,111829881506892948957519927),(1653,1080925488857841736),(1655,6863017558368784269427),(1656,1026919682966642856),(1657,601707776203323071159241900200),(1658,9150639005135377129515),(1659,73450656238788712510881960),(1660,6125867118507732276264404146053134),(1661,8855491099955487432747),(1662,1134986278518267951),(1663,8855301930079440609313),(1665,8855473044873370263623),(1666,9150512885652569923662),(1668,1094503917571096749),(1669,1135043455740551257),(1671,72543149938050993176117310),(1672,1135024764042879065),(1673,7140032177226189380179673486180384),(1675,7140022271288023457882377219178528),(1676,1135035761440448555),(1677,1134990675490906129),(1678,1134990678645547041),(1679,16912957503),(1680,164715609380841482454918317593030358974496),(1682,34155733495850322625019936),(1683,124808999657610),(1684,8929151952371149709393),(1686,1135020363379122257),(1688,36574175471425635465281592),(1691,1040455771018895529),(1692,8855401009271242760281),(1693,7896044216647773003834),(1694,10537279627),(1695,27716730939),(1697,846820508149126330986011484239),(1698,100949475365900790123339790),(1699,7158178974346951868550),(1700,74962256293718160435437736),(1701,8855121769051915493463),(1702,1040432681274704047),(1703,8671005660219421614219),(1704,1117015863360421977),(1705,15975362285431414972430),(1706,9150666047630171045977),(1707,34155733468828175105048608),(1708,9150593984536695742522),(1709,13208620924441847455814),(1710,91277847339953085911261201),(1711,1581212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc10d842112d9 0x2a74067421b87c6 0x107c1bb82810d4a 0x19d21c2c3850b52) (w 0x22f41c282f31656 0xfd42c2809108de 0xa1c14081f30436 0x16a420f83770516)) (q (w 0x223410dc3e3192a 0x225402f8688870b 0x11bc47f8bad059a 0xa2c144828103e6) (w 0xf8c2d4841f06ee 0x25b4210838492db 0x186c1f181f30436 0x2b7c240421b83e6))) (q (q (w 0xf8c1bb82ab133a 0x221a10dc21b083e 0x33c2ff80531492 0xf4c10d89050d2a) (w 0x16a41f4841f025a 0x240c0348725192a 0x328c1f181f30846 0x103210dc1f30c36)) (q (w 0x17c4ae8385810a 0x11bc166889511fe 0xa2414081f30436 0x107c1f183770516) (w 0x17c4ae421b8b52 0x24423788bd019e 0x16a453a821b07ea 0xa04143828b083e)))) (q (q (q (w 0x7cc2c581f306ee 0x86c23281f28437 0xf641b1872086ef 0x298a1f1c21b03e6) (w 0x1b541f4c1a9191e 0x15f4034865f07c6 0xf641b2833f1206 0xf8e059821b03e6)) (q (w 0xd5c24a8bf118dd 0xfd619b81f30436 0x86c19f857d07d1 0xfa648180b300d2) (w 0x1b4c36584b30acd 0x262c45f83e90d6a 0x338c46385f70bf2 0xd941b180d101ca))) (q (q (w 0x1a9410d81f307b2 0x70c48180b300d2 0xf0c19880cf01e2 0xd5c4bc8aaf06f2) (w 0xfd419b81f30436 0x298a059c87107b2 0x12cc0d480cf01a2 0x1aac37c806900b2)) (q (w 0x26c5f786fd0dea 0xd8c19f89030afa 0xfd410d81f306ca 0xcc604d86f281e3) (w 0x7cc05980f10c35 0x3941f140b387b2 0x269c32340f183e6 0x86c0f983d906c6))))) (q (q (q (q (w 0xfa606983e887c7 0x12041b883650daa 0x7cc1ec83630166 0x2ac1f143f58436) (w 0xdc407883f5014a 0xf641b180b30902 0x70c37f821b03e6 0x7cc2c2809b138a)) (q (w 0xcfc49840b39762 0x5c455240f18436 0x7cc2c580b287b3 0x230c18882fe8167) (w 0xf8e059821b081e 0x24741f1844d0165 0x70e4e281c287c7 0xf8e0f9858507c5))) (q (q (w 0x7cc1ae8337156d 0x2abc19643f58436 0xd741ab83370526 0x2cc1fa821b03e6) (w 0x252c3bf432d87c6 0x2174239834d01e2 0x1b24610886916fe 0x21b43cf886110ca)) (q (w 0x464249811d091e 0xd94196811f091a 0x7cc1f1831f06c6 0xec4059821b1206) (w 0x108c22781f30b16 0x2042078c0b303e6 0x33640f980b30842 0x7cc05980f10842)))) (q (q (q (w 0x27541f140f18436 0x7cc2c281f30436 0xad44ca8a62865b 0x6a41f480d3088a) (w 0x1b54196833f0afa 0x25e4585895d06ca 0x86c0f9898710e2 0xf8c07880b311fe)) (q (w 0x240c3d5888d041e 0x257404b86ff0386 0x86c43889791616 0x261c1f188ff03e6) (w 0x7cc2c280f10166 0x9e40098be28167 0x162c05940f184f6 0x2ac33a40b383e6))) (q (q (w 0x163c23688c3014a 0x2cc4c3821b03e6 0x206040808e8387 0xddc1a981c31589) (w 0xcb652a80ce8387 0x47c08c811d0ed1 0x7cc23689a6869b 0x29433a43538436)) (q (w 0x2cc19b80ab06a6 0xcde10d81f306c6 0x4b21a9c20b0dfd 0xcde0e1847d066e) (w 0x9ec2468ab7081d 0x2cc19b82f3150e 0x70c1ae836306ae 0x21ea059c21b03e6)))))) (q (q (q (q (q (w 0x29d405941c3824e 0x7ce36f878e8167 0x29410dc0ab12b9 0xbee18982fa866f) (w 0x1b8c3ea83df1431 0xd5e05981f30fc6 0xd7605980d108bd 0x216c3f280d908bd)) (q (w 0x36436643658166 0xf8e48987d286ef 0xfa63ee80d70ded 0x24e21fac03f1981) (w 0x83c5e3441f8136 0xa1c144843c888b 0xdde1bb8852889b 0xd1c01f8a8108bd))) (q (q (w 0xdb4564444f8166 0x1bbc06986c488fb 0x159e04d826984d2 0x15f6413847d0575) (w 0x216c62d83650da9 0x34f45e6895c86cb 0x23a44aa836501c2 0x163c22081ef082a)) (q (w 0xd962c880b3014a 0x2cc09385db0321 0x11ec18d84268b53 0x27d431b44278ca6) (w 0x2c7c56c8a688bb7 0x20c381461b8166 0x18cc30d88808c6f 0x2cc43886a11592)))) (q (q (q (w 0x176c1b6858b0c37 0x10543938431086a 0xd94425882703de 0x18c605986308c67) (w 0x35c32fc09b0dfd 0x18c431d8c030d93 0x216c213888105ce 0x212c41384150c66)) (q (w 0x1c0e1b288870fca 0x1b540528d3d0435 0x23b433784d70437 0x221c41381ef191e) (w 0x1c0c393858b0166 0x16b2381c3650fca 0xd1405984150d92 0x209c0f7870310b6))) (q (q (w 0x1b261b288870fca 0x34f436a809b1a35 0x300c05280ab12ba 0x220417386310c76) (w 0x18cc220885b084e 0xd94443884b082a 0x164c3644365904e 0x16a409389588c67)) (q (w 0x33c01e802512a2 0x2b43d585c50bda 0x2cc43d81ef01c6 0x110422682bb070e) (w 0xd9636483650c66 0x1c9a220c03f0029 0x18ce4388365049e 0xd941d4844d1219))))) (q (q (q (q (w 0x7bc59446c98c66 0xf1420a83f30dfe 0xd9442d87e50d92 0x1b221b2c0b30c66) (w 0x1c7a1b2c3650b1a 0x2f8a319c1ef1592 0xd92364c0a5015a 0x1a043c747038b0a)) (q (w 0x1bda38fc0b303e6 0x2554429887f1612 0x21a605988e91592 0x2cc41e8a4f15c5) (w 0x22f659486e8912b 0x2ca2434c41510d1 0x1f4c41e86ed149e 0xfa442948c38166))) (q (q (w 0x230c4348ac907d3 0x160c1b24869882a 0x255468b87169187 0x26c05981ef11d2) (w 0x1c8444c8716918f 0x18841b683c3052a 0xb9c0f788e90c66 0x26c1f446338166)) (q (w 0x231c38a863311ff 0x230c38184150e22 0x26c68288bc8c67 0x2cc20a88170f9e) (w 0x21f447f8c02918f 0x23a4564895510a6 0x176c1b680b3082a 0x7bc463843b0872)))) (q (q (q (w 0xf8e1f18894918f 0x1054463883d0136 0x18cc461870303de 0x134c65a48c786ca) (w 0x8c40f785a31a2e 0x134e0598821104a 0x134c06b809b0dd1 0x1f3c40e88e912aa)) (q (w 0x7bc20a83b1102e 0x26c43444d38166 0x230c38181ef09a6 0x1a94364836d0c66) (w 0x150a269c231118e 0x6722d1cbe30106 0x15e43294633837a 0x21a647387208d93))) (q (q (w 0x2272381c7030e2d 0x21342c188551166 0x2692463c8590e92 0x23b434588c7015a) (w 0x134c0f785210d92 0x1c0c0598365086e 0x23fe1438b90918f 0x25542c1809b1a2d)) (q (w 0x7bc059841511d2 0x1c2a481c365118e 0x247c5824905965e 0x112427084b307aa) (w 0x1c6438687210e3a 0x18ec33787110e4a 0xc0c05981ef11da 0x23fc15d83a3087e))))))) (q (q (q (q (q (q (w 0x133c20a85830d92 0x231c228836509a6 0x159c69e8bee8607 0xd5a21fc45101ae) (w 0x1f8c3ef84b30136 0x7bc056843f0fb6 0xc0c2c186c908a2 0xd942698903118e)) (q (w 0x9a413187d48607 0xd942c0830284c7 0xb3c01585d08607 0xc0a1abc47b055e) (w 0x1ba2181c3650b0e 0x10fe3e78795181a 0x206c4fa847d10c1 0x105468787028893))) (q (q (w 0xc0c46183c503de 0x71c340879a88fb 0xdb42a2853f015a 0x7bc20a8ac91276) (w 0x8440598853102e 0x2142269c8590dde 0x8442698c131a62 0x215456988d90dde)) (q (w 0x7bc42788590faa 0x10dc4618303078a 0x2cc1b2847d0876 0x138445e87ce89a7) (w 0x2b8c46c856799fe 0x1c0e05983c50892 0x2cc1e2856715c5 0x206c27088648acf)))) (q (q (q (w 0x134c1e2856711b2 0x230c18181ef082a 0x134e1b2847d0876 0x20fc41e88d907c5) (w 0x11f421b843b09a6 0xc0c1b281ef082a 0xf8e4ef8cb48607 0xc0a23ec06904bd)) (q (w 0xd92181c3650b0e 0x10f2181c3030b02 0xa0c1428ccd07d6 0xc0c66480f086cb) (w 0x1b52181c3b10462 0xc0c38443eb8352 0x159e29c823c89a7 0x220245ec3030f91))) (q (q (w 0xd241fa457d8afa 0x1f743ef86b905ce 0x1ad2461c0b31956 0xea35ac6cb024e) (w 0xee11f873300ae 0x2b43e38a7d1971 0x162401d810702e2 0x1ee4173844e8077)) (q (w 0x1ecc3e08cb50d6e 0x1b7c340444f8166 0x8f400c85fb038e 0xec22780ad0b12) (w 0x113e05980a50156 0x1de42c4824b1129 0x2ac227803b0fa6 0x105406f80e1014a))))) (q (q (q (q (w 0x163c06882fb0606 0x59c39d403b8e4e 0x27bc05d42fb83ae 0x205c682843e889f) (w 0x8fc17d823c887f 0x2ac40b88b7885f7 0x29c050824d14f6 0x93609f80af16c6)) (q (w 0x1f22026c1410099 0xee01d83030b6e 0x214a20fc41f0f71 0x71c34d48959592) (w 0xaec2a1895b12fa 0x1e6c44a836d12ca 0x2cc35287d510a2 0x225607185b68d37))) (q (q (w 0x176a01dc5910075 0x231e2188435049e 0x71c167895b0b9d 0x1e5411e867f12ca) (w 0x2cc40d87cf104a 0x176c1b685670c36 0x93423484630326 0x93621a8431082a)) (q (w 0x209a120c15f0481 0x118e20a85fb0c36 0x2b5c1b684350862 0x11a6126848d118e) (w 0xdb4126843508c5 0x2b5c21884690ce6 0x1c9c01d87c90b2a 0x34f436d424d8606)))) (q (q (q (w 0x118e15b88d48863 0x50462384c705f5 0x26f2234c48d089e 0x11a43e445cf826e) (w 0xadc0a084ae88d3 0x1f24234844f0c37 0x1b12234c24d0606 0x63401f86cf097e)) (q (w 0x230c12f85f711ae 0xebc69e80d11956 0x14d42b982090452 0x19c451a817d047a) (w 0x57c2fd804f16ea 0x5b405d42298166 0x2c9456b823f0452 0x1f241e184a5104e))) (q (q (w 0xec393858b08d2 0x8a612684150606 0x1ba406b8b130275 0x205c3e788210f2a) (w 0x4ec37b44a58166 0x19dc3ee87a310fa 0x191431d85ff0cb6 0x57c068885b08ba)) (q (w 0xf14238823f075e 0x13c252893f0166 0x162c20a8ad70bf6 0x2cc1f983c516ea) (w 0x93423487c90452 0x159c181803b0e4e 0xfd2114c3030f92 0x215436282e714e6)))))) (q (q (q (q (q (w 0x5721d7c0b310a6 0x177c12f818b0412 0x1afc1ae86450bfe 0x230c5c784c7075e) (w 0xc4485815f02da 0x8fc06881c11956 0x26c2db80e1047a 0x2edc018c0b3009e)) (q (w 0x10542c587c9104e 0x12ba0aec5fb051e 0x57400182b70c2e 0x12920aec7c915ae) (w 0x2b5c2fd804f0062 0x2cc1f983c5176e 0xa3c2c584150156 0x1d4421e87c902ba))) (q (q (w 0x162c22684690452 0xec3938303049a 0x5764aa8c028063 0x1f22018c0311095) (w 0x1c9c0188303112a 0x70607285b68063 0x8a639383030f92 0x2254114803b0b29)) (q (w 0x93639383030f92 0x9321aec171020d 0x2ac22743af8b16 0x11a618187c907eb) (w 0x23a443e83e902b9 0x14ec1b680b31592 0x1a9404d857d0ada 0x209c23485fb0d36)))) (q (q (q (w 0xebc226824d082a 0x1f2456b803b0062 0x212c126858d0606 0x2c9429c855a8063) (w 0x5cc22789ef0476 0xc6c18989c88077 0x936106899882bb 0xea61d183a90575)) (q (w 0x139c48685670575 0xea421e831b0626 0x8a4213844d117a 0x300c3e142bb8062) (w 0x23b431d8589083e 0x10543d987b914fa 0x2cc11482bb0606 0x11a6055846a875f))) (q (q (w 0x11ae43a81270f49 0x197c06b820b097d 0x209c3f2885b0f56 0x17ec0278589110e) (w 0xaec20a83af02ba 0xc421383a9087a 0x16340598229089a 0x5dc693415d8576)) (q (w 0xc4c27384eb117a 0x11341d4843d0636 0x5740188229084e 0x306a0aec6c90063) (w 0x112441f42298606 0x150c2f68b588577 0x1054564836d0b8a 0x337c11e43138166))))) (q (q (q (q (w 0xf7c346431b8166 0xebe04d86de8753 0x2e3438382290636 0x239c12685f8884f) (w 0x207425987951966 0x11264128ce71042 0x2152226c0970dad 0x1296059885919ba)) (q (w 0x21f4564870315fd 0x156e10684bf108a 0x214a2b3cb671109 0x113a2bec83d0626) (w 0x112421f8775013e 0x15f44668d16887f 0x2cc35284150dbe 0x118c26482fa8893))) (q (q (w 0x33744104463889e 0x2092264c0b30ab6 0x13c25284c90ace 0xaec56982af08c6) (w 0x194c21b843b082a 0x2cc01885830af2 0x1e6c5b387a48577 0x8a420a82bb0f2a)) (q (w 0xc42c18427086e 0x26c22442bb8166 0x10dc15d8583087e 0x105411484270062) (w 0x1e6456487a28893 0x14ec1b6843f0892 0x10dc11484150d4a 0xc42bb8583084e)))) (q (q (q (w 0x11a427542bb8576 0x10ec15d8add05fa 0xc42bc84270452 0x176a15dc2290a12) (w 0x2b241b68ae3078a 0x10fe05987cf0fba 0x10fc609803b06ad 0xebc189403b8fa6)) (q (w 0xc4e3e786a50fba 0x27bc2bc82fd1391 0x11c452043578876 0x1f7c6168c030966) (w 0x13c09385830af2 0xec3ed831306ae 0x8a421c843b082a 0x1e3c3f187cf0fa6))) (q (q (w 0x1f6456984370faa 0x2cc01884270576 0x17ea01dc2290a12 0x161c114803b07ea) (w 0xee01885810062 0x18ec22f80a11271 0x8a605983450c62 0xfdc25f83e30f7d)) (q (w 0xb6416686e10422 0x1f0c1a2822907e2 0x2b4c3dc8583083e 0x1f0417384d3086e) (w 0x1edc3d987c70f5a 0xc418184150f7a 0xea114c0b30076 0x872114c22915ae)))))))) (q (q (q (q (q (q (q (w 0x10dc3dc815d015e 0x8a401d803109a6 0x2b5c05983030f8e 0x161c018403b8076) (w 0xc601885810076 0x9ec13c8b5506c9 0x29c08340318062 0x2cc1da403b815e)) (q (w 0x8a6059846082bb 0x101215dc0b308b9 0x2cc22f42cd8166 0xc0e059845a85b3) (w 0xeea189c0b30771 0x2cc1db43578166 0xebe05988d286cb 0xca2193c0b3064d))) (q (q (w 0x2cc19243298166 0xcae059832a864b 0x110a1dac0b315c5 0x2cc34043b78166) (w 0xeee0598b028773 0x24ea1f1c0b311d9 0x2cc2e243f18166 0xfde059896487eb)) (q (w 0x23a2202c0b30d41 0x2cc2bf441f8166 0x10e6059874e884f 0x13a21dc0b31a7d) (w 0x2cc472404f8166 0x110e05988fc887f 0x2ca2224c0b311c1 0x2cc60e445b8166)))) (q (q (q (w 0x117e05985ac88bb 0x32d2230c0b31981 0x2cc4a244638166 0x1296059855288d3) (w 0x266a25fc0b317d1 0x2cc19044c98166 0x134e0598d128643 0x3372284c0b31a2d)) (q (w 0x2cc69045538166 0x3b605980ec8ab7 0x248a2b3c0b31a61 0x2cc6a1457d8166) (w 0x16b60598a188aff 0x3d22e2c0b31665 0x2cc47b40f58166 0x876059821c8bb7))) (q (q (w 0x16fa302c0b30c09 0x2cc0dc45bf8166 0xd4605983508373 0x190a318c0b31a49) (w 0x2cc32046438166 0x2ce05988408c83 0xc4a329c19b009d 0x1544679465b8c56)) (q (w 0x67402745519232 0x19c62c087268cbf 0x1f82340c2a70a25 0x1604445468d8b1a) (w 0xf5c1ee860c8d37 0xb9c0b0846087af 0x1a864ab822888c3 0x1442364c5851115))))) (q (q (q (q (w 0x18ec33782d9061e 0x106416c47038696 0x54c4fb474f8682 0x19142ff8a0a8f2b) (w 0x1a863508a0a9083 0x1a02449c1611125 0x1a6c44446818cde 0x12c0228638917b)) (q (w 0x25c69e86389187 0x1c8c36888c78122 0x233606b80d90df6 0xf3420f89550605) (w 0x234c2c6888891a7 0x26c5bb8837168e 0x35469486fb0132 0x33c368805700b2))) (q (q (w 0x23343f080d11a7a 0x25c0488638919b 0x34446180ce91ab 0x235437d80d50da2) (w 0x1f406048c3919a 0x1f639180d11186 0x215a060c2950625 0x1f603e88c38d92)) (q (w 0x11fe2bd858108fd 0x2c9a466c34f11f1 0x18a430f832b007a 0x236614e835705ce) (w 0xd1c3ea8b5d0e15 0xcac01e88d90d72 0xd5c314861f15fa 0x1f8a46cc29d05ce)))) (q (q (q (w 0x2b744af48e18b02 0x2cc2472c0a30152 0x2bdc3e948e99436 0x23de5c3833c91db) (w 0x1f6a47cc37311b1 0x23f624088f9095e 0x1a2c47fc9930625 0x20c0f78ab89207)) (q (w 0xf4c4818568921b 0x15142a687e303e6 0xec42578a210a76 0x1f3c04b86e30056) (w 0x24344af802d17ca 0x1f82481c7e50bf6 0x236247ec7dd11fa 0x12bc48187db06da))) (q (q (w 0x2f943e788fd0fba 0x257c015802d0bf6 0x176246cc90d0fa6 0x12c43f181f31856) (w 0x12b42c0858509ba 0x11c4352819f02be 0x1f3c17387e511b2 0xac016809717ca)) (q (w 0x24344a985fb12be 0x26222ecc7d30fba 0x64c1d885d9141e 0x9822ecc1ef0f5a) (w 0x324203842b055a 0x1c0e2823d03d6 0x7bc3d687cd0fb2 0xab608b8bf483d7)))))) (q (q (q (q (q (w 0x254c2e48bfd03d6 0x7bc3d689ef12be 0x257c04b80f90bf6 0x7bc3d6819313de) (w 0xa341c641eb8bf6 0x1ac5b8826105fe 0xf3c3208bfd03d6 0xb406883b10faa)) (q (w 0x27bc4af80970dc6 0x7bc3d681930bb2 0x7120f5c90d0bf6 0x3bc64c8363055a) (w 0x27bc4af8bfd0b92 0x17ec0f787ad0326 0xec44f781eb1646 0x1eb42ec85fb121a))) (q (q (w 0x27a44c141eb83de 0xdb418e42ad88ce 0x8a431d8993122e 0xab43ea80f9079e) (w 0x32645fe833f00d6 0x64c06885fb063e 0x7ac0f787ad0bb2 0x24344af80970dc6)) (q (w 0x1ae40de87de855b 0x18ec1148347068a 0xf3c48b899317fa 0x1eb40c980d10bf6) (w 0x2aa404b86e303de 0x1f3c2ec826106da 0xab6486895f055a 0x5c42e48a6f0019)))) (q (q (q (w 0x5c412181d705ff 0x17ec3ec81eb055a 0x7bc3d6890d12a6 0x7bc3d685fb129e) (w 0x7bc56b87ac83d7 0x162c3f142ad83d6 0x1b8c1e787d507a6 0x1f4a215c1eb0132)) (q (w 0x257c1d888f913fa 0x23943ee890d0152 0x1f840f787ad03d6 0x1f6c63b821e88cf) (w 0x12043ec87cf08ce 0x2a44af82ad11ca 0x1eb41d8890d03d6 0x11b43ea42ad83de))) (q (q (w 0xce414a833f05a2 0x34421582ad067a 0x7bc55940cd819a 0x2a44af80cd0072) (w 0x1f6a066c90d03d6 0x12042338205142a 0x270401a88eb0486 0xec40678059006e)) (q (w 0x257c0f787ad11ca 0x33448681eb0152 0x7ae09f84ae819b 0x8fa117ca1b045d) (w 0xdaa156ca15032a 0x2944af442b80d6 0x2ac62444678156 0x17ec0f787ad0f9a))))) (q (q (q (q (w 0x33606687d1015a 0x1e00680071941 0x5fc001805b18f5 0x82c3cd417b82f6) (w 0x1906509817c8bb3 0x2d020f9c06903e5 0xf8c5ad48d99922 0x23e61b9835691cb)) (q (w 0x13a204c0590811 0x34c30245fb8bf6 0x240e33d83f691fb 0x109a486c2110dd1) (w 0x339c3e7491393f6 0x247e0d48510923b 0x109c47289fb11a1 0x14be297840491a3))) (q (q (w 0x109a2f3c5e7084d 0xbac5dd49238cc2 0x24c648783390676 0x8a249dc35505b1) (w 0x5045b94945868a 0x2566310841e92a7 0x1e322f3c2e70bcd 0x109a4b2c1ef0326)) (q (w 0xc14174496d92d6 0xf1c1e5860c85d3 0x1ea452f87a0860b 0x10964ac842492fb) (w 0x2bda4c1c3cf0451 0x26561e782291346 0xa744ccc65b083d 0x26760f7843e9337)))) (q (q (q (w 0x128a4dec37502b9 0x3d24e2c4790252 0x9c4f040f58b1a 0x67c02381c49393) (w 0x5c430449d5986e 0x221a4fac23f100a 0x18ac20f49f98b02 0x248e49184dc93fb)) (q (w 0x283e3e3820d0f59 0x6fe088810f037d 0x62a509cd3d0e2d 0xb4c1b5418b834a) (w 0xbdc0ba84ec85a7 0x181e179860686d7 0x8fa4d1c9a30451 0x1eec1224a1998a6))) (q (q (w 0x28c610581fa9443 0x290619f829505a1 0x197e0d081a50cbd 0x292624984910af5) (w 0x1cbe42d872f104d 0x1cea527cbc307ed 0x28340cc873b8362 0x160440841cf839e)) (q (w 0x19b2506c1db0212 0x1fa252ac7f316ba 0x20b44094a75867a 0x2054411881f103a) (w 0x27ce4f9885094f7 0x215c415844b1079 0x2a061e786aa94fb 0x189c1da8a8d06c9))))))) (q (q (q (q (q (q (w 0x2a45064a8787ee 0x23e614e88f8941b 0x1de2476c8ed0fa1 0x1ddc3c18781196e) (w 0x92c0664a9d8f0e 0x266c4f28364954f 0x2aa6688885a93cb 0x3b442b89f314f9)) (q (w 0x1644f340ed9862 0x7740e380ec94fb 0xa54189812c81db 0x10fc2c58cb09567) (w 0x189c559833b067e 0x3440768aa707ee 0x2b454e8059019e 0x7741028a0d14fa))) (q (q (w 0x2a9c20f40ed838e 0x2aa62c08aa8956f 0x2aa255ccd3910a9 0x3b405680990b16) (w 0x2b1632d8ab681db 0x12a459b848f043d 0x1204506820501da 0x279409640ed83ba)) (q (w 0xfdc315867b14f6 0x2aa454e8aa7156e 0x2b40018481142a 0x283407680f50132) (w 0x3b60e381dd040a 0x27960b88057033d 0x162c506820501da 0x2b451c8a0d15ba)))) (q (q (q (w 0x3b6506800303ba 0x2152354c6a9110d 0x1202506c6bf14e6 0x29ce5f98a9b05ee) (w 0xca253dcc250fd1 0xb141534a9d8692 0x2b4e1e783129553 0x2ff256ccbdd1891)) (q (w 0x7d40c98ad904ce 0x332133c249019a 0x252c0f7824914f2 0x2fb4667426784ce) (w 0x99c12480cd03ea 0x1db462c819284cf 0x92412880cd04ce 0x2652133c1ef03ea))) (q (q (w 0x1b7401c87791146 0x26451987771472 0x76c34f80ad0152 0x16dc11f823d01a2) (w 0x1e1c0f7876d0ee6 0x1db20edc4cb0eea 0x1e2c0ed81ef15ae 0x2a9a0edc2670ed6)) (q (w 0x29fc4b2476b81ea 0x99c0ed8aa70ed6 0x99e13380188ed7 0x32046a7817513c1) (w 0x1db60318bdd015a 0x1dd60b88bdb14f9 0x1dd4451c1ef14ad 0x18c5ee82671902))))) (q (q (q (q (w 0x1dd464049658ed6 0x1dac0318bdd04ce 0x26045208aa08eeb 0x2cc2c087c8932b) (w 0x34ec4ca803913c2 0x9a43ba87b9025a 0x2a405680991902 0x18c5ee826703de)) (q (w 0x3d406689650ed6 0x1ac0ce477584ce 0x25964f0813f0d66 0x214442a88b313b5) (w 0x19c461980b31056 0x1ac0918b71052a 0xe44d5819f19aa 0x252c56689650b32))) (q (q (w 0x2b404c8c811a7a 0x1dd40318bdd0152 0x1eca3bac2670ed6 0x1d044e181ef13ce) (w 0x62413380a90146 0x5c45ed87750ed6 0x1ecc05480a30e82 0x7bc3b582670eea)) (q (w 0x25c40998c0484cf 0x9d413b833c8ed7 0xcf4188833a8eeb 0x42c13c8ae08623) (w 0xf3415d4965820e 0x26561e6822892e3 0x2b1a4e1c0ed040d 0xc5427f49db8512)))) (q (q (q (w 0x103c0b385370af6 0x160c11f823d081a 0x124410a43158b02 0x13fe0d28cfa842b) (w 0x25c29bca230d2d 0x76c02749e78122 0x15362a6853a83b7 0x185a496c2511259)) (q (w 0x92c0c54617985e 0x276e14889da8317 0x33e251ccc8d04cd 0x9d43174a4184ce) (w 0x11860f784608c5f 0x195a003c121000d 0x18c6394121890e 0x8762ae821c8caf))) (q (q (w 0x181a2d4c2510b51 0x15c17f4607801e 0xd462ae835085ff 0x4d238fc0cd0e3d) (w 0x26ac027413580c2 0x29e612f88e70342 0x213a152c4990549 0x19f419c44998b0a)) (q (w 0x15141f8467d914a 0x29f601f86ce914b 0x212a53fc9591a89 0x14fa563c88105ce) (w 0x344411446378c6e 0x24e43dc4adf8762 0x2b8e2808c2c9273 0x223437f8a270f55)))))) (q (q (q (q (q (w 0x8443e34a2790b6 0x83c1f84aff8dc2 0x2c840ab8bb89607 0x2c2e66581789613) (w 0x209c4438ac70e5d 0x2c4e0d488d08e5f 0x2212507ca0f0f19 0x2c663d287df041a)) (q (w 0x107a592c6311109 0x6b2284c50912aa 0x208437488251a0a 0x3dc1954b27903a) (w 0x6dc39d40f78cee 0x2ca614e815c8e77 0x13b216cc5e305b1 0x33a10ac4e7042a))) (q (q (w 0x178e18f80a31382 0x26ca595c3630d65 0x101c18a4b33812e 0xb435187e51302) (w 0x18c042895f0056 0x258418e80f8862b 0x32645fe806b081a 0x1f643e6894b1666)) (q (w 0x258654b894a863b 0x2a1a32dc2950cb5 0x1f444b087d5079e 0x2ccc05280d10dc6) (w 0x33418e895f1296 0xb45298314863b 0xc74031808512be 0x18c3ec87cd111e)))) (q (q (q (w 0xc7606885e2862b 0x1c5a2f1cd031041 0xd143e745e18bc2 0xd143e149618fbe) (w 0x40c1398846952f 0x5d44ea410396be 0x275606f80ce908f 0xaa41ac8c0b1489)) (q (w 0x25f648d897c948b 0x2cde01f81a70641 0x21fa5a0c00311ed 0x296e3ee87a314b6) (w 0x2d1e14e84731619 0x1f4a5aac161103d 0x247a5acc6ed0416 0x694288491f8692))) (q (q (w 0x2d865578b6096b7 0xe3a044c5b90111 0xacc4b1833b006e 0x1276308849c8567) (w 0x84438380f50e15 0x2c9442c45b9841e 0x3643694611904a 0x16e436b4b2590b2)) (q (w 0xfd42f68c828b73 0xd925b9c24916cf 0x262e4c9898b172a 0x1b5c38b80d70e15) (w 0x1f0423987be96eb 0x2de61e6843e96ef 0x67c552802f1681 0x5844964b4180c6))))) (q (q (q (q (w 0x2e1e310832a970b 0xd5a4c7cad7131d 0x85c1134b8993fa 0x2e5647d84269723) (w 0x19a621388fb0cd1 0x13b25cec4b318ad 0xdea495c4e71256 0xa4a2b8c4a70ae2)) (q (w 0x10fa1d5c3ab1826 0x33404d86e307be 0x3d46494bb18fc6 0x2ede07a8c629767) (w 0x2ee60e389030a61 0x1702489c9130a25 0x3292184c4890612 0xf340ae45c18b02))) (q (q (w 0x2f0e30286d49777 0x221a0d6c1ad0ddd 0xc344934bdb8b0a 0x2fb62c0876897d3) (w 0xd925fac2ed1701 0x160442d4c058c56 0x1ae41db87de9817 0xc1834c0d8faa)) (q (w 0x176e0d285da860f 0xf62541c0851505 0x1c9a1ecc00300b6 0x35c2264c138b0a) (w 0x35c04d86d6889b 0x6840d28652983b 0x30c60d288e48ca7 0x87a555c1171555)))) (q (q (q (w 0x1c2438282ff022e 0x1c6c0f78aa7171a 0x35c04c86d6988f 0x34451185e0989f) (w 0x1c94228855318a7 0x3166338870704a6 0x316462dcc130e2d 0x313e627871698b3)) (q (w 0x2a9c468c8d1087d 0x313c62ec1a504a6 0x316439385850e2e 0x316a62cc6710e4a) (w 0x11a262ccc59068a 0x94c383872518a6 0x314e39385850ce2 0x4b448a84190e29))) (q (q (w 0xf341ed84150c1a 0x117c2d3872307aa 0x1c2401c8b73087e 0x1ab402381310ca6) (w 0x314c0d081a904ba 0x1c9c2c28717068a 0x1c643838b8d143e 0x19c4392870d0e02)) (q (w 0x4c662c870504a6 0x4fc61b81a111a1 0x1c5c6278345043a 0x19c43928585188e) (w 0x316438282530006 0x1c2a098c7270262 0x3172098c1311abe 0x12402785e11222))))))))) (q (q (q (q (q (q (q (q (w 0x140c338872500b6 0x1c5c098871104ce 0x1262c3870b0b0a 0x239447d8d5b0cbd) (w 0x166450f8c1d084e 0x19c4392871d0372 0x1c5c13385030006 0xa542c3870b0b0a)) (q (w 0x1ab60988711067a 0x1c4c380c3cd1331 0xcf414a86ad1536 0x1c4413386710e4a) (w 0x1242c287170262 0x161c38540498e4e 0x1ab628987270ca6 0x49c383821d18b5))) (q (q (w 0x27b4091819f009e 0x1ab419f833b052a 0xf8c213866f11f6 0x19c4392871d0966) (w 0x1c1e1e683128d5b 0xfdc31386710e4a 0x1d74389833b052a 0xbdc35682f5067e)) (q (w 0xc1338039006e 0x4c4388804905de 0x24a41d746ad98b6 0x194c39385850e2e) (w 0xf8c3568d5f0e16 0xe413386710e4a 0x1260988049006e 0x124098c49b0e41)))) (q (q (q (w 0x67428c84a88093 0x19ca1d7c141004e 0x2b6c29d840d0aee 0xac332449b8712) (w 0x9c0a0892e8a33 0x12a40ac8c748aef 0xb740ad84cc8ca7 0x53c10e814882b7)) (q (w 0x27c33640218042 0xf34523812d012a 0x316c33887250092 0x28c054866c812b) (w 0x357c0248b8d013f 0x239c4ab894485bb 0x1ab6024809e8ccb 0x35c33680910dad))) (q (q (w 0x160c3908c31089a 0x12460987170e4e 0x19c43568a1f05ba 0x2c042f040498e16) (w 0x126024870501a2 0x1c5c02486430261 0x287c16e80950e4a 0x304c38586710d5a)) (q (w 0xf045f140499abe 0x35400a40958ba2 0x4c605280ab17de 0xb765f9802b12e9) (w 0xac45f883110525 0x17863478379089b 0x285231bc6370ae5 0x4fc0f58671805a))))) (q (q (q (q (w 0x99c18f86708d5b 0x1ab2382c1eb027e 0x1c4e133831f015a 0x1c4a338c671095d) (w 0x17435147138902 0x11ec38247158216 0x26bc02e87328e0b 0x74c292475d819e)) (q (w 0x24460758c1e91a3 0x17923aec0a30eb9 0x29431c49159242 0x4ba31cc0ab1a7a) (w 0x202452e412f803e 0x1f8412487a70152 0x8441e98a388f4f 0x2a9c3d387869013))) (q (q (w 0x222c2c381ef0f8a 0x1f161a78b928f4f 0x226a490cabd03f5 0x161c44546078c0e) (w 0x1e1c3d38c309137 0x226c3f0821101ae 0xff61fe888292af 0x22f645e86fb12ae)) (q (w 0x23324abc5831105 0xed421f84170832 0x105c1a1860c919b 0x1d3c1eb83b5087e) (w 0x1a821ebc41f12aa 0x1a8606b821107be 0x294a45ec8bd1185 0xa743834a53805a)))) (q (q (q (w 0x2af62c088888e0f 0x22f25b9cb6d1225 0x2dca45ec723118e 0x1c0c49d83b70732) (w 0xf8c31d81a306aa 0x1f445e86d112ae 0x226c3f086c910ae 0x201c43387a70f0e)) (q (w 0x1d621dbc88b0ebe 0x2c4c55e46c981be 0x1e1e1aa87a7087e 0x2272403c5870fc1) (w 0x1d7e433875f04b2 0x2c0242bcbe90a25 0x26bc46a486781c2 0x7ea44dc3b701be))) (q (q (w 0xf4c18948bd841e 0xffe1ff8324918f 0x1f8445781bb0b5d 0x18e441b41bb876e) (w 0x23da2d7c89b186a 0x30fa31cc33d0072 0x22be4ee85990072 0x1c8c21f84510b5d)) (q (w 0x201a2d7c07d0f4e 0x1b4403e888b0f0e 0x1bea1fec3fd0b5e 0x1a6c44482111136) (w 0x1f43d388e50e46 0x16be162812080fb 0x22fc4ab850b0ebd 0x1f41fe87a707ee)))))) (q (q (q (q (q (w 0x87203ec5811112 0x222a285c13d027e 0x1a36346807d80fa 0x220c03e85910fc1) (w 0x1a6e1fe8823068a 0x20da37dc5911105 0x27b443b82b10e02 0x48c14a85911106)) (q (w 0xedc02a819d0676 0xcfc3d383f71532 0x222403e87e10376 0x6ee34d83fd0d1a) (w 0x6ec36883550df5 0x230c1fe807d0fc2 0x6ee0318a1480fb 0x13ac2e185150389))) (q (q (w 0x28f409f819901ea 0x278401b804718ca 0xede05180f512be 0xedc0ba87cd0c11) (w 0xf4c2d643b781ea 0x1f442588c850fc6 0x8b425684af0dc6 0xb4012809d015e)) (q (w 0x319410483b70006 0x253c09f80f5019a 0xede4ac8a9c845b 0x1f3405485ab17b1) (w 0x1dbc07a822d027e 0x29c50a422d81ea 0x18c07a876f027e 0x1dbc1168481004e)))) (q (q (q (w 0x9c0bf811101ea 0x8b424087cd006a 0x3d452c402781ea 0x2a840568a1487fb) (w 0xff463a84eb8a36 0x67435180030072 0x24f409f8c87004e 0x3d43b7822d0902)) (q (w 0x312469b8bfc804f 0x1f34013816711b6 0x1dbc11684810fb2 0x24c558402781ea) (w 0xff607a817f0222 0xff461b803909d5 0x8f449e87cd0ca6 0x7ac0138c65005a))) (q (q (w 0x1dbc09f822d0902 0x30dc10144eb81ea 0x1f6410c8cf1044e 0x9c6328833027e) (w 0x3d43b7822d0902 0x15c4f0402789d6 0x9fc07a876f004e 0x1f3463a81b1044e)) (q (w 0x2724584813f0332 0x1dbc013822d0902 0x245454e420381ea 0x16c02387cf0d72) (w 0x15744a080a312be 0x12c424a81f50406 0x27240f58295127a 0x278401e822d0902))))) (q (q (q (q (w 0x4fc01381990342 0xc4a013c0f50ede 0x3d4638404798fa 0x35340e9873a8407) (w 0x80c3b7427f98ca 0x3341db420381ea 0x2de453543b7852a 0x3343ea8355063a)) (q (w 0x2a3c18ec0f50d72 0xedc3e782b10fa2 0x1f7c0e2815713be 0x6744f081830d72) (w 0x3d43b7813f0406 0xcfc14a8c6a876f 0x2a844c08b2b01a2 0x2a6c3e883d3135e))) (q (q (w 0x30ea275c0390dc6 0x3341a380d516f2 0x13ac3e78c6701ea 0x1b8c2c487e30d72) (w 0x89c3ec827f042e 0x27840c183b7036e 0x9c09f8203033a 0x278430480f50ede)) (q (w 0x3d43b787cd0406 0x1a8c4748b628407 0x85e01e80f50fb2 0xede07a81531721) (w 0x55c4ef865b083d 0x9c0668c6518f2 0x1dbc09f819d13c2 0xc8c189451581ea)))) (q (q (q (w 0x107c238862b1246 0x71427587cf142a 0x1b8c1e9851502a6 0x57c3ee80cd0132) (w 0x85c001819d0306 0xf44f0813f004e 0x1f44116876f0406 0x16240e244eb81ea)) (q (w 0xc74395451581ea 0x14d429c858b0c6e 0x54c2e787df18ca 0x145469b826502ae) (w 0xc0b884eb0fc6 0x9c11687d1042e 0xf40ce89e10306 0x3d43b7813f0406))) (q (q (w 0x18ac0234183815a 0x1f441e9841f0b5a 0x86437187e3015a 0x74c6328209076e) (w 0x3340d781b5044e 0x60c01380f50ede 0x3d411783fc808f 0x24c1168d4d14b2)) (q (w 0x1f340cc8c3712be 0x60c023804d027e 0x2292101c0f50ede 0x301c3f18cd107a6) (w 0x1f4437182030442 0x257c01d80850126 0x66461b804d0412 0x9c0c180471a9a))))))) (q (q (q (q (q (q (w 0x3343b7813f045a 0x2b12013c0f50f9a 0x15bc549403b87a6 0x32ac45540478a7e) (w 0x60e1448a44809b 0x2bf20ccc2b10565 0x160437f420392b2 0x8b65bd86e8842f)) (q (w 0xc92117ca1d00f9 0xd5c1e5845905c2 0x18ac310829d1336 0xa7c194431d883e) (w 0x115416689010082 0xb361e58459078e 0x116466b80410639 0xc0a18ec41f0c42))) (q (q (w 0x271417043b787fe 0x180403d832b05ce 0xd0c1a08457135a 0x18d44aa88fb076e) (w 0xdcc5538ab7084e 0x9a203dc29d06de 0x1ea170c0d11602 0xb8436e8ab70c42)) (q (w 0x94c37886e50db2 0x34f45f5407b8dde 0xf1e37583b78156 0x1ee13486d700f6) (w 0x1b74548831d078d 0x1bc436c807b05c2 0x9a437782530dae 0x9a41db86d680f7)))) (q (q (q (w 0x10641a0830285c3 0xa7c1d98375063b 0xa5e37886d9052e 0xd0422c8b3b1379) (w 0x1bfa14fc3250686 0x1bdc59f8ae70aea 0xa5c14f82df05ce 0x107c31d86210c56)) (q (w 0x1bc436c8c9b07c6 0x1bd41b680d10dde 0x1bac1b9807d00f6 0x28c218407b85c2) (w 0xb341b242978152 0x1dc310862b0c6a 0x1bac02586db083e 0x1bc436c83b7019e))) (q (q (w 0x2c0436e82971936 0xa5c03d8d3d01a2 0x1ee13486ef0dae 0x243c14982a909bd) (w 0x1b5c03d822c852f 0x2d3437f407b84d2 0x34436b807b0dda 0x9a65eb807c845b)) (q (w 0xa7e13d82771731 0x2122154ca4b12fd 0xd5c1b986ed07a6 0x124c0f642cd8626) (w 0xb862a1807c83db 0x9d413b8a030fd1 0xd0e21089868683 0xdb4238852905c1))))) (q (q (q (q (w 0xece64887fc86eb 0x19221e3c423018d 0xd2459b43cb8cf6 0xffe2c2888c87fb) (w 0x78403e442190b2 0x10c611686e283c3 0x2b9a22bcc9f10f9 0x1d0222ccb1f0aae)) (q (w 0xfc65944418882 0x29f441044eb8d6a 0x14a64e5807c8a2b 0x1f21c1c38300f9) (w 0x75c03e41d383a6 0x7660ec807c83af 0x1f229cc55500f9 0x14ec03e453d8a7a))) (q (q (w 0x14fe29f807c8a77 0x1f223dc47b00f9 0x148424045439216 0x14d629a807c8903) (w 0x792299c53300f9 0x32c03e41e58a42 0xde61bc807c8197 0xe321c0c38100f9)) (q (w 0x14841c8438d8a42 0xe261c4807c8723 0x1f21c3c38700f9 0x153c03e41dd83ba) (w 0x77e0ef807c8a9f 0x95a2aac93f00f9 0x2b8403e42578a42 0x15be56d807c8aaf)))) (q (q (q (w 0x1f22bac67300f9 0x2c7c03e45c3926a 0x18de467807c8c6b 0x1f2329c75100f9) (w 0x2cfc03e465b8eaa 0x1a3648c807c8ce7 0x1f234dcba700f9 0x2eb403e437d86fa)) (q (w 0x1b465f0807c8d6b 0x1f236bcbdf00f9 0x13d403e46d994d2 0x1b7662a807c89eb) (w 0x1f2375cb0f00f9 0x23ac03e46f19842 0x1c065b1807c8df7 0x1f2279c4f300f9))) (q (q (w 0x2f8c03e4723999a 0x1d4641c807c8e77 0x1f22e9c5d300f9 0x149403e47559672) (w 0x1d7e462807c8a4b 0x1f227dc4fb00f9 0x14841b847879a12 0x1e9e573807c86e3)) (q (w 0x27da0f3c52103cd 0x14842df47d98a42 0x1f864c6807c8b7f 0x321a403c9bf00f9) (w 0x148464548238a42 0xc6018807c9067 0x1f2227c44f00f9 0x27a403e45a38b46)))))) (q (q (q (q (q (w 0x20e656b807c906f 0x1f217dc2fb00f9 0x3c403e424d849a 0x2ee05d807c81e3) (w 0x1e52255c5210955 0x148432047958a42 0x21de2908b228c83 0x1f2441ccf700f9)) (q (w 0x153403e45518aa2 0x11fe290847e8a9b 0x1f2444c5211789 0x28ac03e488b93a6) (w 0x22964b2807c9137 0x1f2461c52114e5 0x2e9403e48c5936a 0x2356290897e919f))) (q (q (w 0x2d8246dc96700f9 0x303c03e48e98a42 0x2346468807c91d7 0x1f2382c70500f9) (w 0x148438943ab8756 0x25604a807c8e27 0x1f22f0c5e100f9 0x9fc03e449b8936)) (q (w 0x20a6414807c84ff 0xaa2023c04700f9 0x116403e42a98a42 0x144c1878b6c80fb) (w 0x202c3b189fb16b6 0x62a187c1a510d6 0x1edc422884302c2 0x14864ad83f688b3)))) (q (q (q (w 0x19da124c2490199 0x26bc56047b788e6 0x2fe2480c5870156 0x2406480890b8b0e) (w 0x12ba487c20b0771 0x2fbc30c820b1516 0x41c491827508e6 0x257c173823f02be)) (q (w 0x1d041fb895b0216 0x240412480ab1736 0x1d1c5de823e922b 0x2fba48ac0ab122a) (w 0x41a487c1c7121e 0x243c12182e104f2 0x24044af8249122a 0x1a5a480c0ab0216))) (q (q (w 0x2940558901129e 0x243e05689969203 0x27bc0558901014a 0x6d40d7800c9203) (w 0xc02b8aec835f 0x2e6c01c89aa922b 0x7ea48cc0631536 0x48c12485218a42)) (q (w 0x26bc06888e4926b 0x92449a8c370342 0x82c10b81f2926b 0x85e05682530136) (w 0x85c49a8b670e65 0xafc12980a50c36 0x212210bc901015a 0x21ea15fc83d079a))))) (q (q (q (q (w 0x1164231461b88e6 0x48c07a813f0fa6 0x1444554850e88b3 0x1efc62b878c926b) (w 0x35c03d493b8f82 0x24fe1138cbb00f7 0x1e3a4a0c0ab18fd 0x1a0c2a5495798ae)) (q (w 0x1f6c4ab87dc92b3 0x25964fe8af692af 0x4dc0da80510339 0x25fe62887aa92cf) (w 0x25e24c3c36d0a75 0xace1e182b306f2 0xc824c6c94f16d1 0x2c943f149b58346))) (q (q (w 0x1f1c5c28878937f 0x27265bc8724938b 0xa8a4e5c8bf1509 0xd2c18142a382d2) (w 0x274e1e685668607 0x29469e80ab12bd 0x2d2c16d83c293bb 0x2944c842db80de)) (q (w 0x51450485629323 0x9a22b1c113022e 0x236a134c6d10106 0x30e400346d192fe) (w 0x17425e874a91b7 0x123c46c44bd80ae 0x259442548d98516 0xa0426683b292ff)))) (q (q (q (w 0x44c53289968767 0x27a62f9848093bf 0x543a580d912bd 0x280e12d8c8293ef) (w 0x236250ec10b1429 0x5040cf48d9891a 0x2a043624a2b80ba 0x22de45b8a0a948b)) (q (w 0x82c1b989170fa9 0xdcc48b4a6596b2 0x76c06b8d5694d3 0xf4c14a84cb14e7) (w 0x4e40ac8789095a 0x1e143bb876f0442 0x2e454885fb0b06 0x25ea0acc587009e))) (q (q (w 0x12b20acc1591436 0x251414a863d1396 0xf4c0ed80d714e6 0x270c3c484cb0422) (w 0x28cc548821f0272 0x160c3c281590132 0x13c3b7877f0eee 0x28720acc5870bf6)) (q (w 0x5cc2f98a2b0d3e 0x31d42bb810e83b7 0x132e4f581db0902 0x12020ddc1bb125d) (w 0x140dd85fb929e 0x16042c189ef0996 0xecc08244cb82b2 0x132c09b8141146a)))))))) (q (q (q (q (q (q (q (w 0x27bc24a85830b02 0x2d0c56c415982b2 0x26ba1d9c94f0902 0x33a265c98901d2) (w 0xab234fc15917f2 0xecc34f805d0bf6 0xecc2fd8a14855b 0x7544a845fb80ba)) (q (w 0x23740ca805d0472 0xecc2fd813711b2 0x2444ef41d582b2 0x28ac082423983e6) (w 0xa7c2f98add146a 0x14844cb45f382e6 0x2f4411c8a350246 0x2b444c441418282))) (q (q (w 0x5060a089af0473 0x2662290c09119c1 0x148461985fb947e 0x17cc2408bd1025a) (w 0x246a34fc19f02e2 0x4b40f985fb0636 0xc6c07580ce8637 0x17cc2408bd10d3e)) (q (w 0x30e459041418282 0x17cc24081410ed2 0x5060ac82ad03aa 0xc6e24083b30ce1) (w 0x1f943d58a310dfd 0x48c1fb895b0bf7 0xc6c5e880cf15a2 0x75415681590be6)))) (q (q (q (w 0x4fc4f486ac855b 0x1e2c1d981d5055a 0x2fb4436415982b2 0x24f442780a9043a) (w 0x46408e848d091e 0x126443842ad823e 0x1944156831b88a2 0x47408f81191376)) (q (w 0x23143a18ba0855b 0x160c1a643b3823e 0x12a409184be869b 0x694156848f091a) (w 0x47408f8119044e 0x20fa24cc34d10ca 0x15ec21685c70b42 0x32fc25f871b0252))) (q (q (w 0x2a8c43081610932 0x12442418493091a 0x6943de87f50e9a 0x46411382ad009e) (w 0xd34432811d023e 0x126605781b88253 0x213c14884930d1a 0x123c49e834d0636)) (q (w 0xd921d9c3b3091a 0xecc3788745194a 0x4a42c083f70c4e 0x123408f8ba106da) (w 0xab408e84930232 0x82467741298636 0x1604436850b13a6 0x123408f893d197e))))) (q (q (q (q (w 0xab4247811d0232 0xd34432831b109e 0xf3432143b38252 0x2c0465e45f3841a) (w 0x1262328c0d101b2 0x213c247848d127a 0x1c6a338c34d0636 0x124c34fc57b085a)) (q (w 0x1f1422f47438922 0x190c1ea857b082a 0x1d3424884830926 0xc6c42782ad0fea) (w 0x22ec436834d10ca 0x7d408c811f044e 0x26c49f4483823a 0xc6c08e811f0232))) (q (q (w 0x120e2c084828e8b 0x120c3cf85810ce1 0x1d0c41f882f0e8a 0x17cc2c0886c8907) (w 0x47408f8119044e 0x219418d884f055a 0xecc3cf8651069a 0x47408f8119044e)) (q (w 0xece241831b109e 0x32fc41f82351059 0x48c2bd84a9085a 0xfdc25f871b0cf6) (w 0x12442478493091a 0x47c08c8227034a 0x5841a68865023a 0x1262241c2ad009e)))) (q (q (q (w 0x12fc093879f0b02 0x69418d884f092a 0x47408f8119044e 0x13c0b0834d10ca) (w 0x2bf2328c82f055a 0xa541a2818b0bba 0x12a4253881b0246 0x20fc328885d17e2)) (q (w 0x464113848f091a 0xc6c427811d023e 0x13c0b0834d10ca 0x1a7c241882f055a) (w 0x12341d98aa310c2 0x1ef408e84910926 0x47c08c87690252 0x35c1984129823a))) (q (q (w 0x47408f8119044e 0x4a2198c31b109e 0x2bc1a841299202 0x15cc5bf886d1176) (w 0xed460183c51036 0x213c2478493091a 0x89c61882090636 0xcc408e811f0232)) (q (w 0x4a402783e30c76 0x4a6156834d10ca 0x4a420a857b10e1 0x1da2094c4910926) (w 0x47c08e84151492 0x47c2e043318232 0x4a418d811d0232 0x213c1568871076a)))))) (q (q (q (q (q (w 0x1bca094c3310636 0x34f44c280d70122 0x36438d8cbd179a 0xa3c145812901a2) (w 0x46411387f90522 0xc6c427811d023e 0x46408f87690b0e 0x20cc1c84119823a)) (q (w 0x27f41b2411d9072 0x4a64658364823f 0x4640c180f3048d 0x230c57485e081e7) (w 0x99c5c44183892a 0x16c44464227863e 0x1f545bc87e2848f 0xa3e2c3885a8517))) (q (q (w 0x14f2061c3a30185 0x18e40cf429187ce 0xc6e01e833c855b 0xcc62c2858f0ce9) (w 0x25e41d380c30091 0x1614620811904f2 0xd36042895c8187 0xcec06783c104a9)) (q (w 0x16141f6834d00b2 0x1f8a061c0c3010a 0x1c9a01dc6e30076 0x162c621805916ba) (w 0x3d404282790b0a 0x5ea061c0c30152 0x26ac0ce82a3027e 0x223c1c5417b80c6)))) (q (q (q (w 0x1ac212ac11904f2 0x954144828d0856 0x1db408e80cf02f6 0x21413c8063177e) (w 0x47605680a90186 0x9520bdcd3d0091 0x30c042817b1402 0x35c21f417b815a)) (q (w 0x329c5d9874b079e 0x150405480c3010a 0x5ea12ac31f04ce 0x5ee19f825500b2) (w 0xcec1a6c2951711 0xc7c133854106da 0xcea1a8c17b00b2 0xd5400a805300e2))) (q (q (w 0x43c32381bf04aa 0x4740bd83510e96 0x3d4061808504f2 0x81a038c0a90132) (w 0x38404f411d8412 0x282c0d0801500ea 0x57431685ff04be 0xdb414a80230666)) (q (w 0x2e6c027810f0132 0x15041e7831f04ce 0x9e45ec811d01ae 0x2a43318ca71766) (w 0x23f400a4023810a 0x2e6c027802309be 0x2f6408e831f04ce 0x198c6538bb304f2))))) (q (q (q (q (w 0x572011c0850152 0x14c14a8015116e 0xdb40118339066a 0xc7c1338b9b009e) (w 0x47406b8541079e 0x329c5d9827917b2 0x8e04280a90cc6 0xd9c11488410029)) (q (w 0x35c08e8023067e 0x2ecc5ec804f079e 0x99c5cd8663194e 0x2a40428279063e) (w 0x3442011c0710a82 0xcfc1148c330b02 0xe9c51d409f81b2 0x10241c58225019e))) (q (q (w 0x30ac1b2411d80b2 0x18ec4c9836d0b12 0x3d4033811d013e 0x1c9c5bd86d480cf) (w 0x19a04fc0710b06 0x1c42a080990186 0x27c04280ad0046 0x1c45e48071176e)) (q (w 0x43404440238186 0x2d40fc839f00f2 0x10e431685bb0bda 0xdb4615885906ca) (w 0x1f54105884d0e92 0x892033c79b0dde 0x30c5784071880e 0xc7c13380670aba)))) (q (q (q (w 0x17da033c0c30046 0xc7c1338a7907c6 0xee4119816280f3 0x21344f986051246) (w 0x1e6c42986ef0416 0x22410b85d08113 0xde41b384810d8a 0x1e442a80f30676)) (q (w 0x26444b782f70072 0x19c09680ab0782 0x1e6c3ea86ef0416 0x21413c831f04ce) (w 0x19e16f80230186 0xfb41b2833f1345 0xdb409680b11866 0x1e601180c3010a))) (q (q (w 0x18ec11480c9148d 0xd641d383a307c6 0x9e418f8267067e 0x181400a40898232) (w 0xcec26f804f006e 0xc7c133808916e2 0x1e41e080ab010a 0x7ca044c0670b12)) (q (w 0x318c01180890b12 0x27e530895c8113 0x186402781271529 0xe3c5f78b9b132e) (w 0xc7c133864708ce 0x2ac011808504f2 0x16042fd40f3877a 0x1f6a08ec1fb03e6))))))) (q (q (q (q (w 0x49c23586f50276 0x2bbc0f9411d823a 0x4743c787a51862 0xf8c2fb83f712b6) (w 0x474552804e823b 0x2ac011831f04ce 0x26ba08ec0f300b2 0x25d416a89190856)) (q (w 0xb640fd413b96fe 0x224406486df082a 0x3e400c822b0102 0x246453789af1556) (w 0xcfc02c831f04ce 0x11f45d8408186f2 0xf8c0a685f71122 0x20402781451956))) (q (q (w 0x14cc1bc85e1052e 0xcfc091813b0902 0x47424a81990306 0x21413c831f04ce) (w 0xef405580230186 0xe408c80f300b2 0x19c07982f705de 0xbac1c540818112)) (q (w 0x34441b24089851a 0x160456f863b1326 0xb419d833f00f2 0x20409680b100be) (w 0x8c042836d00ce 0x99c619811e80cf 0x4b4061836d063e 0x257203cc0670b1a)))) (q (q (w 0x2ac04280818b0e 0x16448580ce81e7 0x19c03c80f3023b 0x43c089888280cf) (w 0xbcc17b83910222 0x26c04b808504f2 0x272203cc11900ce 0x3ce39384530b02)) (q (w 0x1d84079833f08bd 0x1c5c315829506ca 0xc7c133841f1712 0x30c06780df06da) (w 0x2241808059025a 0x1e404280670136 0x113 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1842008533760098310),(3,8412526041763293757582),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1490998),(16,1035919732711039073),(17,14161666231),(19,127005874454574),(24,995415378846400626),(29,74960485050426290113871919),(35,63475689912756135013843058),(36,156),(38,747788326361744865268194467854),(39,11677450286),(51,950373334452994080),(52,1116992773347090489),(54,53198934889711963091353734),(56,995413179554685074),(60,1058461924801994784),(61,8264825945497660825633),(62,623996741871657937073822146674),(63,12618090910408166268998),(64,106112671105158),(68,981900731136696352),(74,4685796232327918672648607036915826),(79,72846451619403035338424454),(89,1117019163707097185),(92,12416393279),(93,873801141309194354),(96,188029843734615),(97,15101223119),(101,1139545409791606890),(102,12885426239),(118,136901748514995),(120,107214867447922),(122,1581239),(123,264948790447315183715521740814),(125,80273610948643),(128,3689646084756601200646),(129,59485265268544222981318674349803323398),(130,873790146729820294),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(134,26911473698),(135,873791246241448070),(136,873793445264703622),(137,873797843311214726),(140,229),(142,13893116043),(144,504460889471647778),(148,4464580488583308787768),(150,1753174),(151,1324114370305048615),(152,968353093983674401),(154,932341891634372743),(160,5030609574688195362243500925935662),(161,8523269561548874596490),(162,819750800968704134),(163,1035923583082487942),(164,1035927981128999046),(172,8523359635189950996526),(173,136355549880457),(174,1540279456911474758),(178,477436539975327778),(181,16912621707),(183,76171182131347189529133243),(188,837765199746654346),(190,1053937981860438154),(191,1053944578930204810),(192,1053944579064422538),(195,9298240006266692165771),(197,11142342363015744405542),(201,102816552321087),(213,4132521059414798778384),(214,37221467107853044957138850601087918112),(215,8412526042863006523531),(220,9150666050926625734753),(221,614090803558139187329536147590),(224,123708078776477),(225,1135033553625931815),(228,11437260581316103290899),(231,596756014607177867081553363110),(232,828762948898177171),(233,100617462112370),(234,571992982581065577734001811502),(235,102816485367922),(236,99517816004722),(237,4766938249840723615202039720656942),(238,102816619585650),(239,100617327632498),(240,102815746908274),(241,837769598330101906),(242,819754100241612915),(243,8523233532751855820915),(245,1040455772025577647),(246,134702188298408),(247,516155),(249,1116998272919207993),(257,3948013103325702045758),(266,1058470170803470504),(269,138552894791696),(270,1035928528602734689),(271,1026923531659968651),(273,14429921343),(275,113805292617798),(276,1585320401054597152),(278,1008889883777048600),(279,1058472919313989746),(284,1135024766056669323),(288,12550815787),(290,6711361570),(291,1135043460573347929),(292,12885418039),(294,1042382087290659613793833115686),(295,68917073748281861346967709),(299,15436898419),(304,1053962723422486666),(305,1008911879848984609),(306,1085468127255666827),(307,639039),(308,8338914727845095194738),(319,72846304054465343981478002),(325,614085966415388617040558800928),(327,15033966688),(328,614090803779500115116485394546),(333,6936839130323467267478334730420230),(335,129205704024239),(337,932341891634405515),(338,98531328466168114862940166),(339,540489686490611746),(340,986405979695833203),(342,70730204160225930347069582),(345,4685801187111497316487635278512242),(348,963883583378350214),(349,1585320401323098144),(350,8486515704233438339277),(351,9150593986729276547159),(357,8412701699742960730254),(358,103372308143979643743690822),(359,127008761258150),(360,3579064714900986708000),(361,8855446081008154804368),(363,6774938895399978805198602399047727),(365,532377693172994132397702389902),(366,8523413693780991590574),(368,124258908258418),(372,1486237360491970635),(381,1026923531123097714),(382,981897982156300426),(383,1026923531458699403),(385,12987016787981905887309),(386,123314123386405015691821122),(387,8634008573885799587975),(388,490941842641739810),(391,70620267610795126376670532507357683759),(392,113813212414094),(393,188022394642502),(394,986402130733948992),(395,72543814313632103021019278),(397,113813011087375),(398,12986944727089064566861),(400,255041945181199821217651351566),(402,1504246261309063238),(403,1504246261309063182),(404,1504246261309030414),(405,1504245711217672206),(406,129207784177803),(408,8670983131222074540166),(411,16913195146),(416,132506252238926),(417,139103322202307),(422,109407246106686),(425,1134990673343619127),(427,188022327492678),(429,1657439569421598768),(430,7158178969948368552070),(431,1139539913039126667),(432,936862535436583047),(434,188022394642514),(437,1058470171138973835),(440,74962256293718162583183475),(442,97863179329587),(443,8634085111984552419361),(444,118211795902578),(445,9150666051479267909830),(446,614090803705735665615608791154),(447,8486511180284925698087),(448,117112149532786),(449,120410953375858),(450,14765744275),(451,118211661160562),(452,120410684416114),(453,981902380739747986),(454,963886882650996851),(461,13873626949019069382712),(464,614090803558139176332473483398),(466,139102919409821),(468,7932964709350526099520),(469,71032915325061543570718834),(470,8117522254519789093010),(471,1085494518957334663),(474,436899747295903776),(475,968360241749172248),(476,34088619008050),(477,544969643463688217),(479,614090803558058118689227686026),(483,123709756276893),(484,122408203798455938494070850),(485,1042381785096107204935806238754),(488,69823509818040105039192202),(491,8275470735617547397922289581555737),(492,8486434621845811880075),(496,2434136767347830231678982132613144),(497,3383358),(499,9150688574425945243852),(500,8634085138375918829601),(501,1134986278518399025),(502,13960339591),(503,9187505488733838868674),(504,544999332492329016),(506,3539006),(507,3440702),(508,1117015867454570701),(510,34155954825249060334985233),(511,16644841592),(514,3407934),(520,120960977551443),(525,30226576990133590396829762),(527,3506238),(528,16643981408),(530,32342566113845914806902846),(531,3473470),(532,873799495061913738),(535,100949475365906288218857546),(536,1008911879848075288),(537,7600743172038122463310),(541,3383355),(543,436897547735777312),(544,62265066808017147323080719),(545,4243233078742872473638),(546,571996609764109550678333382681),(547,871584748658485019619367772192),(548,36574286124865180886564896),(549,4243192539750364536882),(550,571993285735001815661434486886),(551,873801143792222322),(555,9150666053128802877545),(556,6125881982252345275668867631603802),(557,3579082729848245305369),(558,436884901674221593),(559,436899746759032864),(560,264946674421302480245042307086),(561,12483674158),(563,118210386018368),(564,544971292731113504),(565,8855473083357954695207),(570,194620672491619),(571,194621209362531),(572,194621209395299),(573,129208120270962),(574,792356585258758908656197435424),(575,9335115471769600155763),(576,15705333875),(587,127007553347719),(588,9150666050928773619809),(589,1117016967099867250),(590,59485062437019639940397353020015870024),(592,108202698242195238399959087),(594,4243233078743140909098),(597,1058466323317743731),(603,36573880323514957749043234),(605,1621357445551800392),(606,8265006132367400755233),(607,279249568330498086),(609,1085494518957334697),(612,463901001410535438),(613,963876435344613515),(614,1117024664621220008),(617,871585959134056320822714048544),(619,13577312602188029632529),(623,114363102445713),(624,4169401060405654708286),(629,69520835506133846053937167),(633,1139534962686836850),(634,9298276030114432434290),(635,72846525446946367144100034),(636,1085496717980573866),(637,626471715329668978993280630898),(639,72544183090809514660061227),(640,1135039063399170220),(644,614090802635468652944632037408),(645,824254950284402785),(650,8855364976076176875535),(652,15503999111),(654,119861196963930),(656,16912687242),(657,1135036313881665675),(658,8338910223695174844530),(660,1062978720179241074),(661,71032730672954528108724358),(663,522480784197009458),(666,134705409581170),(667,8633796882710530146410),(668,139104664068210),(669,134155586912370),(670,134155586650226),(671,134154512908402),(672,1499222),(673,7158178972145177116786),(676,204517015437396),(677,13726043988680449474610),(678,1139547610090717298),(679,136905641074802),(680,5050884560279532621497785340199026),(681,4464621008333423632416),(682,12550561906),(683,1017928977057505394),(684,1135043461982617780),(685,20106885910747251276235142890544152608),(689,581890458081810129848624103558),(690,206716307021912),(691,4464621029226359275576),(695,124259512524914),(696,1080990919330308294),(698,9298276030116244635762),(699,9150666051479267565703),(702,4169432578454475628561),(703,103371644061172647422779471),(715,1751936541212688390),(716,8486466158039661658246),(717,1769950939722170374),(718,837748151007264784),(719,31133418919791602167971857),(720,14942272563558670942214),(721,1017928976990388338),(722,26039058466),(723,27448344610),(724,463901001343385614),(725,129204361674891),(726,544992735422562360),(727,504460889471721506),(729,3186959),(731,13020651680),(732,85772108505145),(733,3547417),(734,3318049),(735,103371644007129452095668311),(737,71031550081331611405697138),(738,22952984643),(739,27112800290),(740,12550791341),(741,3186983),(742,129207784546474),(743,1121523314097250473),(744,8523413684433464967302),(745,1139534962821079154),(746,113811266068646),(747,12282052694),(748,8264961052934981230617),(749,279805884528870633537433624608),(751,3547439),(753,8855473096552094556231),(754,13577312602188029493265),(755,3984978655114472964138),(756,1067464173972209803),(758,3547447),(759,1116958682111197208),(760,3350841),(761,299615645240526339005296861216),(762,80273610948675),(767,3547457),(768,3187043),(769,2028456387322359838346025126608914),(770,292764765259038737),(771,71032804635591001771557038),(772,106664910217354),(773,14942313105852063088706),(774,15052993570294320398402),(775,3318091),(776,614090803299794646622169186336),(777,80273610948709),(779,972895730300936330),(780,1035908187906162790),(781,1135033557652955235),(782,26599578134329822517215302),(783,3481935),(784,3514703),(785,74962256293719262832951494),(787,3449175),(789,3514711),(791,76472970792329436978602183),(792,4169401058206027333664),(793,1085463728604979342),(794,623996741871657937073956601970),(795,1058473471284658290),(796,8634058125027579355278),(800,70730241085226080816947315),(801,299615645240530842604924239904),(803,1080944184179867760),(804,916111901088998416896095567906),(807,16174661678),(809,124259646742642),(811,579425459663930110099156189318),(813,124259109585010),(814,3416427),(815,6124958605745427300401),(816,3481963),(817,14161338506),(818,279803768576604373966018437152),(819,1058470169058599051),(820,282282369328673183423078383650),(822,85771705991302),(825,1062978720179503218),(826,76171182131329593450250374),(827,13355924648408021327914),(828,3416435),(829,3449203),(830,71637267482341324170477710),(831,8412728729037172129949),(832,1020098864315165357197767344162),(834,222109201481812),(836,1116972981198831736),(838,9003029041347177382002),(839,1040450275608510671),(843,1053922586415644778),(844,614090803557986047897828933766),(845,120410080436338),(846,1121523315976560841),(848,36573585072016539659739153),(849,8633913992245169733770),(850,15705358563),(851,34760417753075723381891134),(852,1135039060378001455),(854,8523413693231168676015),(856,64685206127272410331078795),(857,114363102224523),(858,120960977100914),(863,1080977169931051089),(864,873801144329126022),(865,16175153258),(868,10537345039),(872,986406528108871734),(875,1017933926738862194),(876,76171182131349938308202610),(877,684627416971264024),(878,9298276030114096889970),(885,71032952232058840738758770),(888,1099002568590942322),(893,102816619511922),(896,842274297670320242),(897,15200626076826045120544),(898,71032915261992455143047231),(899,12618117938603604238415),(905,8634116658627051675711),(906,70730536107031019956355210),(911,9150449851754151936050),(913,138555109695602),(916,68613440138143526198296711),(917,977398780709625990),(919,827020117424760866123944673294),(921,837749804301860922),(923,8634112159971199967296),(925,8338874179505261527154),(926,16644972664),(928,927821796849270862),(931,981864992377716826),(933,1008886590141939808),(935,12986944727088460570656),(936,9335110974215340597362),(938,1121520564311597170),(940,1310735),(942,837770147750215738),(943,1058472919582457970),(946,15235211402),(949,579424854020289055635369484460),(950,129206509297839),(954,13893132430),(957,1008911881324986431),(958,7933036814229268979851),(963,1058472919582482546),(970,6863013051470286495859),(971,16980385949),(979,1099007517198532722),(986,8265105217604838694970),(987,109412029908202684592807978),(994,34155844189823364875436066),(1004,6863017558368448749683),(1008,1017933924591100018),(1027,614091105937023891002551746674),(1028,36574175471421785631088665),(1041,8523413677836462268531),(1044,71032915262005098922950770),(1046,111829881547431942942285874),(1048,8486466127797655748697),(1051,120960977641586),(1052,12550856818),(1059,594282250333222840224126910603),(1067,911158025090311642410440327202),(1075,11745337489),(1076,96722920708922994317451296),(1083,70730241085243671257890931),(1092,1103481976277581939),(1093,1058472920119394418),(1097,13429720619805338624043),(1098,106665581437085),(1099,864786795631353905),(1100,12322934001327489499206),(1101,1058473471284396146),(1102,113643491669308518970097698),(1103,1026942225639678146),(1104,15839617219),(1105,15101018175),(1106,56524034345510701504708722),(1107,9150233644884560453681),(1108,11437526296992653131814),(1109,11142315338119512449038),(1110,3383655),(1111,4746653365566915461945483857084550),(1112,102266258858047),(1113,9150621011627119288416),(1114,9150621011629736509529),(1116,9150666047626010296409),(1118,11437526295343385591833),(1119,3449209),(1120,111225344855148633803726895),(1123,1540297598853234713),(1124,72543814259588907627249807),(1125,1544801199621603384),(1126,2292159902540304663390247098531872),(1127,1121520566325100658),(1128,68312352552513623454531698),(1129,4464548965584940433470),(1130,986405979695497331),(1131,3383599),(1133,8597209658031483486350),(1134,1026919682631073959),(1135,139103254282336),(1136,139101106798656),(1137,13872496542763753201752),(1138,292768064398032928),(1139,11806425149669892284448),(1140,4685801187111571103462281050603635),(1141,12550840434),(1142,103371201321342812893675584),(1143,16174727222),(1144,36573843357957120254591001),(1145,36573843430029008950460454),(1146,450396249506594822),(1147,8634058125027579117706),(1148,12618090917005437362255),(1149,3481959),(1151,227055057428550),(1152,14429937839),(1153,3039294),(1154,864776900563828769),(1155,2629935),(1156,129205167079599),(1157,1581217),(1158,7600743172037384085561),(1159,968354193495605302),(1160,74961702814812763773935674),(1161,508963937866727472),(1162,1058472368484507787),(1163,1540284404713799705),(1166,9150512907648506642489),(1167,13577312604387052888081),(1168,6287794585089438593128317122404399),(1169,481939041164967978),(1170,136350247354384),(1171,490950640211165218),(1172,1163297),(1173,4766925866810822756533348409401358),(1174,11142297321521979711530),(1176,571997215002192502084613578894),(1177,129205167079563),(1178,111225603132089712731619362),(1179,270351),(1180,8265006138415116664865),(1181,7261682063565781206096727329161263),(1182,1044962122311065775),(1184,8265109705263225643104),(1185,1139543212648317130),(1186,12987016787981637378080),(1187,16174759994),(1188,15100928145),(1189,13892968608),(1190,963850593868234838),(1191,15772115119),(1193,1040445325121503367),(1194,3514721),(1195,7261682063566002567025611843829807),(1196,14759061656808184365106),(1197,3449143),(1198,138548264124550),(1199,864771402066083904),(1200,8855365002463449587776),(1201,1040449725382910154),(1202,517963990832963646),(1203,127005338443921),(1204,139102919450829),(1205,3481903),(1206,2482238),(1208,12987052816778924843040),(1209,873801141846098054),(1210,69823804979453883109982342),(1211,13872496542763753201720),(1212,8412728724089973891266),(1214,7626800098753644282063944331755574),(1215,9298140861096205672510),(1216,113813011087535),(1217,12986944724889504055321),(1219,134155586125907),(1220,117659959230603),(1221,1022573837773095336523359256631),(1222,71032952232065436533309608),(1223,120409074098310),(1225,3383639),(1226,12987052816778589241376),(1227,819735405792378934),(1229,463919145969901630),(1230,436897547735752736),(1231,109411771653779054783848495),(1232,9150593984536427307062),(1234,9150593972441799458873),(1235,13892845707),(1236,15100985398),(1238,14315123807345938333762),(1239,11745362059),(1240,1139539913509036205),(1241,864775250356781120),(1242,2089303614924388980454844436455438),(1243,3023159),(1244,123156108025952),(1246,56826525286097205461726660409856114694),(1247,9150593972439249518625),(1248,864771402401169472),(1249,1121499123901980838),(1250,6125901788082387373775800200724527),(1251,138550679429167),(1254,139103322202322),(1255,3383631),(1256,14765744211),(1257,36574175471427284665614392),(1258,10537345166),(1259,1085494517078286505),(1260,2941271),(1261,1139531116678127810),(1262,968379483538202688),(1264,1040432130981970062),(1265,16912932888),(1266,102816082608267),(1267,1053930284003762282),(1269,15503745190),(1270,13208413754460270542886),(1271,12550791307),(1272,8855121781696299016225),(1273,8634112177563386011744),(1274,1080966727188471920),(1275,67706930105748257946779681),(1276,16712073328),(1277,3481969),(1279,1080969475363045439),(1280,1080987070167130256),(1281,11437499275395157385249),(1282,1053939631262097546),(1283,1062978719373934731),(1284,873797845257437327),(1285,11806208971939372072977),(1286,1080987069696835665),(1287,9150449853955188408377),(1288,1117015867252990041),(1289,123155034234976),(1290,8523413693231168536710),(1291,1794243),(1292,1080994218401956027),(1295,1116992773615525945),(1296,12482723874),(1297,10738606219),(1298,6643924998),(1299,113648325319804157141647476),(1300,91277847263391892178780174),(1301,127005338452103),(1302,9150639008432972570679),(1303,12953297038),(1305,100616992014382),(1306,1532051),(1307,1116976274834137143),(1308,36574175471422336863297592),(1310,101716571013289),(1312,747786513489713412628992614414),(1313,32946918311656992138608674),(1314,8264825971336050040848),(1317,120410080764051),(1318,13208332681418425950255),(1319,468430992672538662),(1320,9298240006267967611082),(1321,1058466322848006279),(1322,7194887792366908915808),(1323,15101018170),(1324,16711680064),(1325,6490985162157264901172992024117280),(1326,873801144329429126),(1327,13872496541113814548536),(1328,1139543212648317098),(1329,279805883901577742343670726688),(1330,56829040619356262716908178265109618713),(1331,13651108582383788974135),(1332,12618090913706902478873),(1333,12885884992),(1334,139102919475357),(1336,96718529974000387191210001),(1338,909835989467381838),(1339,111829918476942290041921591),(1341,13960241230),(1343,34155954825249060804501518),(1345,129207314800787),(1347,8080110801832989147168),(1348,1080943079768596527),(1350,14697603155),(1351,15101067328),(1352,864786796167815192),(1355,8855274878243026100282),(1356,3449191),(1357,1040449725315760270),(1358,12322933991431280402446),(1359,129207382008015),(1361,8707921672960638042284),(1362,8486322025257252274310),(1363,12885418031),(1365,1080969475833340048),(1366,7626485626920758319577906935300162),(1367,8412728726839155589314),(1369,188030851276888),(1370,7084387452663326171179),(1371,28724166703),(1372,8855446079355061403737),(1373,13872496542762007986201),(1375,3837386676579871416367),(1376,138552894636166),(1377,4021867640762111950914),(1379,1135035763588194379),(1380,3948017612972844769342),(1381,15100682382),(1382,15100682379),(1383,12953534522),(1384,16912752793),(1385,1540284404713701401),(1386,10268844174),(1390,15772115083),(1391,106394769969700992501547040),(1393,623994324019996184319509495980),(1394,500915750973232424705161973518060919259202),(1397,916185041101089603360561643579),(1399,16711598134),(1400,15033368672),(1401,10537279630),(1402,14698561629),(1403,1540294300586934359),(1404,13892845713),(1405,13892722721),(1407,9150422813657874776121),(1408,11745362065),(1409,4464634531777159290905),(1410,13577312604388730871887),(1411,12987052816778052313120),(1413,56221766037669437796352171),(1414,13208413754460270772294),(1416,873798944769187978),(1418,896312544523829383),(1419,113813011087499),(1420,9150666030035837517881),(1421,7158165463547801387146),(1422,12953444497),(1424,1044962122311000233),(1427,41210936217151951820151936521968410656),(1428,12618036865563303231567),(1429,1085491219147350155),(1430,113813011087495),(1431,702645114417717281),(1432,68915671633582329186009230),(1433,105563385053248),(1434,1135039057157169233),(1438,1085496717980950733),(1440,70730646931628243549544618),(1441,1040455772629491847),(1442,96217066496016),(1443,886401642377635721902182555727),(1444,1630361895557636173),(1447,14698561611),(1448,129207382007947),(1449,12550856885),(1450,8634004010904221769771),(1451,139102985822317),(1454,15100780686),(1455,108202661326189092844003375),(1458,71032730817071915745009798),(1460,8560329705972183711912),(1461,13651581526867331268658),(1463,1085496717980852429),(1464,114363102445743),(1466,1008911880117485601),(1467,8634112156672665083962),(1468,4464548962835691454496),(1469,13892821137),(1470,9298240006267967594698),(1472,8670987639222433071242),(1473,9298240006267967594703),(1474,91277847448039477437923375),(1475,1932087675817869326),(1476,47834259308606),(1477,1058470171206344843),(1479,1026919682631098536),(1482,2940990),(1483,8486466157489234174016),(1484,1058470170803527855),(1485,932341339932147846),(1486,886401642377635721902182293551),(1487,127004733939783),(1489,129206576603275),(1492,129207314800733),(1493,7158165463545855164550),(1495,1044962121035997319),(1498,1049465169229701254),(1500,806207561795256382),(1501,12618117935304398225478),(1503,7158124910807975280774),(1504,1630427866859126826),(1505,9297807567233841750048),(1507,571996609764109550678333390903),(1508,16175071328),(1509,15033303136),(1510,1310855),(1511,15975159617400802197518),(1513,11437499272096421175334),(1514,1135039063399309484),(1516,106664641511558),(1517,16107970672),(1518,13893132463),(1522,8634058125027579388042),(1523,102816284008587),(1527,14429536280),(1529,1040455773166624934),(1530,71032730763038616022532234),(1531,1053962723153567882),(1533,128657558978707),(1534,11812593799),(1535,1085496717980590253),(1536,129758144512139),(1537,12987016787981905813536),(1538,235851150450770),(1539,1053944579802652841),(1540,13577348635934797389872),(1541,16711942240),(1542,871582331471090706600543387680),(1544,13355929156955920621615),(1545,1843356),(1546,614090803558139179633424580776),(1547,5030631863957386563715866889134251),(1548,65894353330339971014918343),(1549,1523770),(1551,9150548933144977547322),(1553,1117024664621293736),(1554,13960339651),(1555,74959009283906837427200087),(1556,1008923974476701785),(1557,1117015863091470423),(1558,8707921672962785788108),(1559,14497276099),(1560,4169256928722756689952),(1561,1117015867252736089),(1563,96768768655499),(1566,1253430),(1569,74960559017599351705911430),(1570,12618117945200271351833),(1572,106665178685574),(1573,7600923328665922953231),(1574,8855364996965891448886),(1582,36574175444396339576037408),(1583,9298240006267967250602),(1584,74962256293718161173700783),(1585,16174809152),(1586,1040432681274720431),(1588,4746653365566915461945481910894726),(1590,1135033563759697991),(1594,9150666051479267508390),(1595,69823804974949733793865862),(1600,873798944769032330),(1601,1396179110363332663),(1604,1116993322163945592),(1607,1135043460975173737),(1608,15571148995),(1611,113811735830666),(1612,114363102257287),(1614,15100739608),(1618,74961665921321318558793817),(1621,1080969473349263407),(1622,8671005660219421343883),(1623,103371422700298190545748056),(1633,1135043449901752375),(1634,9150620988537844391975),(1636,13087727702),(1642,132502896590993),(1643,12322888959833724805134),(1645,6125540270296251815459789973307426),(1650,113643491624268673533354039),(1652,111829881506892948957519927),(1653,1080925488857841736),(1655,6863017558368784269427),(1656,1026919682966642856),(1658,9150639005135377129515),(1661,8855491099955487432747),(1662,1134986278518267951),(1663,8855301930079440609313),(1666,9150512885652569923662),(1669,1135043455740551257),(1672,1135024764042879065),(1676,1135035761440448555),(1678,1134990678645547041),(1679,16912957503),(1686,1135020363379122257),(1691,1040455771018895529),(1694,10537279627),(1699,7158178974346951868550),(1700,74962256293718160435437736),(1701,8855121769051915493463),(1702,1040432681274704047),(1704,1117015863360421977),(1705,15975362285431414972430),(1706,9150666047630171045977),(1707,34155733468828175105048608),(1708,9150593984536695742522),(1710,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x540d1858d1381 0xf402987331156 0x2e6c02780cf0486 0x19b406f831f04ce) (w 0x2a1c1fa8ca50bbe 0x43c5ec81130d2e 0xbd43a581070222 0x25c09680790112)) (q (w 0xc7c13380670136 0x56061808504f2 0x8c19e80250ba1 0xf041ab812c80cf) (w 0x26ba03cc36d052a 0xdb4113408981be 0x3ce1e0812d052a 0xcf401280590215))) (q (q (w 0x3cc4c0808500ce 0x5842d44025802a 0x13b412186970e66 0x42c5ec833d007a) (w 0x8c4cb8279020e 0x13c04280250c32 0x99c00a80f31302 0x3cc58b4025863e)) (q (w 0x2cb40124067802a 0x56079801500ce 0xcbc5148b810d2d 0xfd42ef80cf007a) (w 0x2f64068823b0e66 0x49c13c81070216 0x13c01180150032 0xc7c13380851736)))) (q (q (q (w 0x19e3158078804b 0x4b45c482a10201 0x1e40fe84df0262 0x107c1fb862b12b6) (w 0x49c012823b0e66 0x8c00a801906da 0x17d4061874b17b2 0x13c3098279020e)) (q (w 0xc7c13380851736 0x99c1a685d0804b 0x25d4096836d063e 0x42c5cd80250c32) (w 0x2f32011c023010a 0x8e011801501a2 0x8c00a80d1134d 0x1a5c0938442802b))) (q (q (w 0x28ba011c9970c32 0x13ac5e7402580b2 0x25fa03cc4bf07ea 0x46414940c3938e) (w 0x43e08c897881e7 0x188a088c119155d 0x46431a411f8232 0x4608c80108263)) (q (w 0xfba006c1190019 0x46444f413b8232 0x58e08c837c829b 0x2e3a0bdc1190595) (w 0x46410f41838232 0x6fe08c862e8333 0xbea10bc1191661 0x464127421f8232))))) (q (q (q (q (w 0x89e08c867e844b 0x1542003c119000d 0x46417f422b8232 0x95608c8cf0849f) (w 0x2372149c1190ed5 0x4640e742978232 0xb2e08c867c839f 0x24c216ac11911d1)) (q (w 0x4641d542d98232 0xbee08c860685d7 0x9fa03ec11900f9 0x4640d7427f8232) (w 0xace08c82b2835f 0x13d208cc11911b5 0x161c40741e983d2 0x118c0b0892285ff))) (q (q (w 0x1ebc0f7827304de 0xcbe00a868e8603 0xcba19ac583101d 0x9cc533413b8276) (w 0x16143f8434d84e2 0x9cc1368a4c86a3 0x34413585b686af 0x203c2c0880b0aa6)) (q (w 0xd6619a88030f96 0x202c1bec581101d 0x5960b2892c871f 0xd6617f83590ee1) (w 0xfc3f88acb0d75 0x187c1958899007a 0x944137826d084e 0xe4619a88030ee2)))) (q (q (q (w 0x9441a6c9030699 0xe8e1ac87af0ee2 0x9b40ae83cd06a1 0xbea1a8c7eb04e2) (w 0x94420f43ab88f6 0x203a1d9c62b0ee2 0x9b45dd43ef8b0a 0x11ec16e440784e2)) (q (w 0x1fec5ca835685bb 0x202c20387eb05ba 0xe8c1d987ff06fa 0x1dc412881f50602) (w 0x1fc41c887e706b2 0x27641a8425187de 0x2c341c742dd961a 0xd360f7834c8603))) (q (q (w 0x9b41fb8a990601 0x200c3fd81ef04e6 0x942180c7af066a 0x202a180c3011202) (w 0x9b4407858105ba 0xb7619a880304e6 0x1fea17fc2ff0491 0x222a16ec30105ba)) (q (w 0x2d0c1b5801517b2 0xbfc20f430188f6 0x1ffc120892286a3 0xbfc139826f1212) (w 0x9c41398bb904a2 0xd343d7424185fe 0x18ac2e242418482 0x1c321a6c0a506a2)))))) (q (q (q (q (q (w 0x2d0c2fa435796ba 0x11ec128834d06d6 0x1fc21a6c2dd0482 0xcac44c803d06ae) (w 0x9bc136834d0fce 0xd4431083351006 0x8dc10683b8869b 0x113c2c387af0f96)) (q (w 0x1fc444c87e712a6 0x203c2c0880b0b0a 0xd343ff892302be 0xb741a886210482) (w 0x9cc135826f04da 0xbfc12883351006 0x90604c86e4846f 0x1e420dbc1b70339))) (q (q (w 0x17d2128c237015a 0x1e4405189a70152 0xf3c0ae426b846e 0x37c20f86e50c56) (w 0x9b418f826b04ce 0x9ae12887eb04e2 0x187c07087590655 0x5741a386290d76)) (q (w 0x9c4137826d0c3a 0x9ac3f382510fd6 0x9ac1e7824084d7 0x9443f582370f22) (w 0x8de1f7870d0fe2 0x4c2120c13d16c9 0x58c30b82890716 0x11ec2c7858b0ae2)))) (q (q (q (w 0x16140028003045e 0x15c4291861684a3 0x1744117858f0b0a 0xcea135c25108f6) (w 0xbf41f384e9032a 0xa1c14486d90d1a 0x161429184cd1846 0x18dc0a8858f0b16)) (q (w 0x94423d85d1045e 0xa24098426b84d6 0x13e427e858b02c6 0x11ec29d82e103da) (w 0x14a4117863702a2 0x162c27c816283db 0xa241bc88d1052e 0x8bc31b815108f6))) (q (q (w 0xa420b1c26b03da 0x3cc27b84c5040a 0x11ec29485cd02c6 0x3c1358637045e) (w 0xa1c36c41638016 0x174c32d84f7099a 0x19cc10a81d30eaa 0x11ec00781630072)) (q (w 0x9ac117863702a2 0x46c2c286dc82c7 0x20e4082817903be 0x54423d84cd0502) (w 0x9ac09f82510c6e 0x162c2c78163045e 0x196c0ef810482a3 0xf9c34641ed850a))))) (q (q (q (q (w 0xbf417584f70566 0x14a43af85cd04ee 0x58c0f6858b02a2 0x8bc31b825104d6) (w 0x162c098415188f6 0xbf4005838b0b0a 0x1d7c07982ab055e 0x54413a847b0b9a)) (q (w 0x41417b86ea82c7 0x45463a84cd005e 0x163c13a847b0a02 0x1d7c294838106f2) (w 0x58c14481510b9a 0x1cea017c58b08f6 0x31d42668205131a 0x14a42c78501022a))) (q (q (w 0x58c32d82890b9a 0xbe017858b08f6 0x317c0cd81151829 0xbf4199858f0a02) (w 0x14a4017800b03be 0xa240a885cd0ebe 0x162c23d81630cb6 0xbb4079402f8b0a)) (q (w 0x44a0b1c2750556 0x306436e82b7070e 0xa1c2c5813107a2 0x9d423d8163185a) (w 0x19cc01c858502a2 0x4645904163805e 0x76460b8b0b0306 0x170c198858b03be)))) (q (q (q (w 0x30b42c78333056a 0x58c144828d0cb6 0x9d423d86730072 0x1b6208cc02f02a2) (w 0x161414681638b1e 0x66e017811909c6 0x162c09883c11831 0x7660cd858502a2)) (q (w 0x138c2c2828702c5 0x15620b1c02f0232 0x20e40a281170b16 0xad42c2819517ea) (w 0x1a3407983191716 0x764165847b0562 0x138c0a8827502c6 0x5160cd802f0232))) (q (q (w 0x65608b84c70ab1 0x12a40ca822b18e9 0x2dbc15881450d1a 0x66c0b180f303b2) (w 0xbc2c28119030a 0xbe23d815104ea 0x257a08cc137036d 0x51605180a91a7a)) (q (w 0x15aa0a8c9f50f85 0x36435e41638242 0x8a20cac7f30f9a 0x66e1f1863b166a) (w 0x2b7c55c83551489 0x6de1f1863b0336 0x2a9c61883b90f49 0x7b62d383d683b3))))))) (q (q (q (q (q (q (w 0x282a10ac47b0db9 0x2474618422b81a6 0xe6418742519042 0x269430883451806) (w 0x30c400c855307fe 0x94420f8955084e 0x2c640fd426b84a6 0x256c13587a508d6)) (q (w 0x7b2135c25307ee 0x1d6c43182370496 0x7b61298cff0df2 0x7bc07a815113fd) (w 0x3d4485819282a3 0x22c20c9c5871a3e 0x7bc3c680cd0eba 0x1c22125c1930492))) (q (q (w 0x24446ac425381ca 0x160468f426d83de 0x1f1c054821c84df 0x7bc3c687b904de) (w 0x92a138c1930492 0x94e0f7827104a6 0x1e3412587b11621 0x334458824903de)) (q (w 0xe7c52142718326 0x136426e85690592 0x198434580b7016a 0x18b431489930b76) (w 0x1eec39883650252 0x57c3e087c701a2 0x11c4125826d025a 0xc7c00180ad142a)))) (q (q (q (w 0x26457f86e104ce 0x9c42d5805713c2 0x1e3412988b1027e 0x7bc0c980cd0492) (w 0x14fa05ac23704de 0x31940f880b506da 0x2784389825503a6 0x9c402b85ab186e)) (q (w 0x7bc3c68253027e 0x64c06688b10492 0xb4445187b8816b 0x12b40698349052a) (w 0x1b840a8812d183e 0x26413f80ad02ae 0x99c3898c070526 0x1e340998115022e))) (q (q (w 0x22c44b386b70492 0x7bc05a8193019a 0x307c51c8150816f 0x2b41328aff025a) (w 0x4cc3d884290132 0x22c4124878d016a 0x7bc3e38193019a 0x28f461b86088253)) (q (w 0x2d409987b102a6 0x7bc3c680cd1162 0x15ca0a9c1930492 0x14d425680b70e56) (w 0x2a469b81570e0a 0x31946a680ad03ce 0x2d40998267063e 0x22c412481ef0f1a))))) (q (q (q (q (w 0x4a205ac193019a 0x54c05a87bf04de 0x2de41c80b583de 0x56408a81991465) (w 0x4a605a8193154e 0x4fc38985ab03b5 0x64c55381290146 0x2b405a8839016a)) (q (w 0x1de432082428253 0x128c32a862b11f2 0x814499878308e6 0x2d40018147022a) (w 0x1e040568777053a 0x99c0948193154e 0x64c5538a330246 0x51e0bb8a608267))) (q (q (w 0xdb44e6821d0ef5 0x11cc41685310ef2 0x19e43c581470f06 0xf4c0a883130c4a) (w 0x2640e38a911012 0x10a410387890152 0x33412b81331386 0x1ddc14e8773016a)) (q (w 0x64c5538781015a 0x2de05b82670252 0x1fbc25189d911f1 0x155c130829d08e6) (w 0x175c30c8b1b0d2e 0x28c133831f0cc6 0x242435281230152 0x4a410280b5016e)))) (q (q (q (w 0x81405b80b517ce 0x11cc22587ee819b 0x309c13c880104c2 0x2f642eb86190a56) (w 0x2dc0518267063e 0x95c4e180990152 0x71c09480b50e02 0x3344f280cd040e)) (q (w 0x90a05bc0b7016a 0x2d4051820106ba 0x2a9c3bb80a90fda 0x3360c980b70446) (w 0x5c405480a31149 0xb9c07b4129816a 0x11cc14e82610e8e 0x41c34b861904f2))) (q (q (w 0x57c0668267063e 0x2a9c01e81d50146 0x2a40c980b70446 0x2d40b9817102ce) (w 0x2d4c05a40f78252 0x2dc05a80f7042e 0x88c0ac883881ef 0x2a9c05a816d016e)) (q (w 0x22b45a341298326 0x12cc2b588390d16 0x2dc10480b504ce 0x542066c0cd07a6) (w 0x4a43c080cd0c9e 0x1e0c05b80b91522 0x64c55380b502ee 0x86400640b981ee)))))) (q (q (q (q (q (w 0x5b405c87890442 0x2dc05a8193154e 0x64c5538a3301ee 0x2e605a823f01ee) (w 0x2e40ff823d0169 0x64c1248019016e 0x1f429c87a6816b 0x2de06f844680fb)) (q (w 0x2e60e385450a79 0xfd2066c0b5149d 0x2d421f40f7816a 0x4ce11b86028253) (w 0x8ba0a3c1d119dd 0xdea0a8c02b056e 0xfcc1b841538562 0x29b4443416d865e))) (q (q (w 0x25b445541778e42 0x64e05a804f10fa 0x8aa0bbc08502ed 0x6842ea41998416) (w 0x27c40cc825f009e 0x1c840918b7b0d9e 0x2d437c820b03f6 0x218c49081f883a3)) (q (w 0x2d41fa85ed0f4a 0x3540db41d3846e 0x161c442858b10aa 0x252c02781d3041e) (w 0x1be45bd80e30d9e 0xfd42f681d10fbe 0x29441a83e30bee 0x2d404880a30f4a)))) (q (q (q (w 0xdbc09940e38e42 0x2ae448b8ad3063a 0x1be4431875b10aa 0x18ac1f1863b1042) (w 0x4ce05a8835083e 0x311455d85450a7d 0x4cc2c58885041e 0x1be403b80850106)) (q (w 0x18ac1f1868b01c6 0x20d40bb8845083e 0x1de05a8091014a 0x1de03b80a30f49) (w 0x20d455c89650aa9 0x2440bb8845014a 0x20e05a80770f86 0x20c39080130381))) (q (q (w 0x63a03bc0770f86 0x2d40c64083816a 0x4ce05a819081c7 0x7e20c6c0b504bd) (w 0x2d40fd418f816a 0x70605a81f68323 0x23d20e8c0b503f9 0x2d41da41d3846e)) (q (w 0x76e05a83b883ab 0xf8a0f3c0b50775 0x2d41f841ef816a 0x7de05a84e083e3) (w 0x10120fcc0b507ed 0x2d420f41fb816a 0x7fe05a842683fb 0xf22100c0b51591))))) (q (q (q (q (w 0x8dc0004207846e 0x85e11b8ae48003 0x182a10ec2370835 0x8dc4d64223846e) (w 0x8be11b860c8457 0x166a121c2370b2d 0x2d43534249846e 0x13e05a804e8497)) (q (w 0x12da129c2371559 0x2d45e3425f846e 0x99e05a844284c3 0x117a136c0b508b5) (w 0x2d4478426f816a 0x40611b810084e3 0x2b0a139c0b50949 0x2d425f4289846e))) (q (q (w 0xaae11b85a08523 0xabe11b80b50ab5 0x336a159c0b50acd 0x2d42be42b7816a) (w 0xb2e05a85ac8593 0x18c216ec0b514c5 0x2d432142ed816a 0xbfe05a847c85ef)) (q (w 0x234a187c0b50889 0x2d44724319816a 0xcce05a899a863b 0xc1219ac23707c1) (w 0x2d44914305846e 0xd4605a85e6869b 0x2a1a1abc0b50849 0x2d42974359816a)))) (q (q (q (w 0xdbe05a8a7e86d7 0x14221bcc0b50c21 0x8dc3e2437b816a 0xe1e05a898a86fb) (w 0x7221c7c0b51605 0x2d452d41c9816a 0xe7e05a8c308723 0xe8e11b80b507ad)) (q (w 0x24aa1d9c0b51225 0x2d432f43b5816a 0xeee05a86688773 0x2de2101c0b50405) (w 0x2d401143c9816a 0xa2e05a828a8047 0x17ca03cc0b500f1 0x2d44e943d1816a))) (q (q (w 0xf8605a8b8887af 0x28a21f1c0b512c9 0x2d446643e7816a 0x2d445e4237846e) (w 0x66e05a819a87df 0x9420dbc0b5036d 0x2d41354251816a 0x3dc2f68190816b)) (q (w 0x1e94027846b04d7 0xfd6227804e87e3 0x1ea1fbc9ef009d 0x3d40a2407b88a2) (w 0x101607a84ca828b 0x1a62203c0f51885 0x24040a0440981ea 0xbd400a84128283)))))))) (q (q (q (q (q (q (q (w 0x106e2dc872485eb 0x107e07a87950389 0x3da212c1150291 0x169c11744278bbe) (w 0x68c01f80e2845f 0x20ec688859e8853 0x8a42c682468857 0x20ec66b89cf0c76)) (q (w 0x10144ae422988a2 0xfc048804f012e 0x8a643d842b0452 0x24404b89af12b9) (w 0x10144da804e880b 0x20ec11487e50eb2 0x335a114c87b0856 0xd1c11444058eb2))) (q (q (w 0x8a62158ad1092a 0x10aa21cc94f009d 0x8a611487ab0132 0x3012215c1ef0d01) (w 0xe3c0ed81fd0a4e 0x2444ae438f841e 0x15a4293818e887f 0x163c4434443841a)) (q (w 0x1bfc108888c888b 0x2ca42a28986888f 0x2a3415d444b91c6 0x17f44c9895506ca) (w 0x2ad43ee42bb8bee 0x209410786e8889f 0xa0413a811e88a7 0x116e433804e823f)))) (q (q (q (w 0x191a22fc47b0e75 0x252c0274463812e 0x7e44ad8a0288d7 0x9e4085873a88fb) (w 0x256c0e84483820e 0x1ccc0e5848d83f2 0x41c13a84af0246 0x250c4ae448f8216)) (q (w 0x124e5c081808923 0x42c247879303d6 0x123e083827704ea 0x7ac0c0878702f1) (w 0x9d4085848f0906 0x9120bcc10704ee 0x606118861301f6 0xc8c53a417982f2))) (q (q (w 0x11cc2d4834d007a 0x9d40af86970046 0x18644cb810704ee 0x1242191c04f02f2) (w 0x1f32241c2770216 0xa440d2848f8b0e 0x191c0278127009e 0xa0c085848302de)) (q (w 0x57c4cb832304ee 0x9dc24981790c32 0x29ea0b7c10b020e 0x201435e832386ce) (w 0xf407181a50346 0xc7c0ff896b0eea 0x68e07a895f009e 0x253414e837307c1))))) (q (q (q (q (w 0x1d04209890f0e8e 0x57c0b781f50346 0x1864083827704f2 0x57c2d4416f82f2) (w 0x9dc24988a5132e 0x18640b7810b020e 0x20120d1c04f02f2 0x10bc258833f0a3e)) (q (w 0x120e17384a106ae 0x30bc29d856d07f5 0x1d2c241894d15aa 0x1d1c14282810216) (w 0xa1613b82790826 0xa140778ad500d9 0x7f40ff862111f6 0x6140d1803d0882))) (q (q (w 0x1a5c0be8a05022a 0x124c4528997009e 0x5bc085810704ee 0x1b618f81790c32) (w 0x41c0c2c5851021 0xfee2598b04850b 0x15344a1880d0c8e 0x42c46b88110cde)) (q (w 0x123a209c27704f2 0x42c4a186470316 0x1d2c209895d04ee 0x1b427384ef050a) (w 0x22944cb812702be 0x42c08382770926 0x13c0bc861902de 0x1dd401e81a280db)))) (q (q (q (w 0x1b6083806d0fd2 0x1b40838bdd0fd1 0x42c056873a82df 0x109435141a384f2) (w 0x1c1c406417f82fe 0x7f431588110a9a 0x9e408581a3129a 0x68e0bc861902de)) (q (w 0x2ed428f4285820e 0x201435e81bd0c66 0x10bc277833f068e 0xb9c1a883570c42) (w 0x240434b894d03fa 0x57c14288a5053e 0xf40bc861902de 0x295403681070e8e))) (q (q (w 0x25320dec107007a 0x7f431580ad11f2 0x41d186da850b 0x7444a6812b0136) (w 0x19b45ae874b11f2 0xa144cb81cb017e 0x1edc40081730e66 0x7e4315866112b6)) (q (w 0x57c0de81fd03fe 0x18640b7861301f6 0x1b43a3803d02f2 0x41c50b8937020e) (w 0x4ae50b81068003 0x6f614e8b8703f9 0xb9c0de89011299 0x40b781790c32)))))) (q (q (q (q (q (w 0x1b4083829f0d2e 0x41c0d1812b0e8e 0x191c27783fa8347 0x20344ae89431142) (w 0x19bc13b810b0b1a 0x19843db880103de 0x4ac3a381a303fe 0x41c0bc861902de)) (q (w 0x53c0a441bd82be 0x3840ce80ad00ea 0x1af45a281a1129a 0xd1448f851119ae) (w 0x2284323836909de 0x9dc140810b1286 0x114430c831f0506 0x6f44af866d12ba))) (q (q (w 0x19840d187b71002 0x7bc0ff86210cde 0x18640b7815f03fa 0x4ac3a3800102f2) (w 0x1fca000c10700da 0x60838001030a 0x1b637c85e3118d 0x2f520a4c175140d)) (q (w 0xbe402b85e90af2 0x20a4cb510292 0xb1c15341798026 0x68e289863b128a) (w 0x161c06a821b0e4d 0x3542c386fe81ab 0x6f6052894081ab 0x3562c980d5051d)))) (q (q (q (w 0x2da210dc225018d 0x49c0c8422588f6 0xa7e1bf8290850b 0x214c3dc8d5301ed) (w 0x35604d80d4854f 0xb1e08581090db9 0x1f4c3ee834908c1 0x27043d686b90fbe)) (q (w 0x13a1a3ccab007a 0x53406343518d46 0x294055866c829b 0x26c5118b2e86d3) (w 0x35438580d106d2 0x2fba1b4c0d1078e 0x3543a5895f01ae 0xdfe1b480a50156))) (q (q (w 0x26c0688a2304c5 0xda61b480d506fe 0xdfe06a809b16e9 0xdfa1e3c3c5065d) (w 0x1ec23343fb837a 0x104e06a809b0a3a 0x104a212c00109d9 0xdfc69e83fb06d2)) (q (w 0x1cc0aa803286ff 0x26c131403380de 0x2412037c37f01aa 0x1b52039c0d50136) (w 0xd241da415581a6 0xdc1a382d504ae 0x225c01887cf1896 0x26bc4d380cf009e))))) (q (q (q (q (w 0x35435c87df12be 0x89c06880a50156 0x55404d8c9c8063 0x163c23780730062) (w 0xc606885850222 0x34421a821b08dd 0x161440880730062 0x34423280c68063)) (q (w 0x1bc1b480730062 0x1ce2c283368063 0x1ba06accd5009d 0x1bc0188acd00e6) (w 0x84401381f28063 0xd411f803080df 0x2ac0c080d1019e 0x602018c031014a))) (q (q (w 0x1ce69e80ab014a 0x202088c113058d 0x20605580a51a7a 0x2fbc093820b04d5) (w 0x2e6c4ba804f0c32 0x44e055810b132e 0x584323809f0d2d 0x42c26485a9034a)) (q (w 0x1ccc3ac86190002 0xb0c194409f814a 0x6941a282ed0856 0x5560fe86210aa6) (w 0x55432385831581 0x27c24a8af3007a 0x3ec4cb8031009e 0x2044ee81130e82)))) (q (q (q (w 0x38405580a51a7a 0x48c0cb409f815a 0x11742f681910342 0x1441db80f70416) (w 0x2044ee809f0136 0x6f469e89970002 0x1cc05680ab014a 0xce16d80328003)) (q (w 0xcc00780e10299 0x11400180e1077a 0x161c44040338136 0xfa44f3837680e7) (w 0x1cc06884510fba 0x52c0ab84ac8103 0x3ee1ed8216813f 0x1922089c3870c75))) (q (q (w 0x88c342414b8396 0x55620c822e829b 0x7600d801d04cd 0x13a0abc1b1009d) (w 0x59c02741818b92 0x65e2e7804e82cf 0x2d7c0e881c706e9 0x105c11741b1824e)) (q (w 0x86e2bb804e837b 0xd9210fc21f009d 0x22fc4ad86270886 0x89e09181908447) (w 0x189c1f1857f1029 0x2e64027426783f2 0xb0e4118d4884d7 0x109216ac3d11089))))))) (q (q (q (q (q (q (w 0x1a2216dc01304ee 0xbb443a432993de 0xb9c2174347903a 0x355415f882510fe) (w 0xd3c0944369879a 0xdd61e682ae869f 0x21e21bbc54d1021 0xa1c15c437f87a2)) (q (w 0x21fc1a283568573 0x2094424888510f2 0x806100882486af 0xd3418e8a2d0f45) (w 0x300c4b88824870f 0x4cc27f8082876b 0xede2b2886a8267 0x4b21dec3fd0da9))) (q (q (w 0x28468243c7878e 0x4160828bf28143 0x42c02d863913c1 0xf9a02dc30703d6) (w 0xcec09183e7807a 0x29c02d43e9895e 0xcbc096405b8562 0x68a1fdc3c5079a)) (q (w 0x11ec63043fd868a 0x54e0a9832e8827 0x104e09f89eb0825 0x109624384890a1d) (w 0x10ae3cd89a105ed 0xa5c0af84fd0a51 0x1d4409181390316 0x10d633783fc8273)))) (q (q (q (w 0x51c5d5809d0dd1 0x4b204ec2090422 0x28641283cd0142 0x33bc3ec811b108d) (w 0x28417b8209013a 0x2764128821027e 0x4b2050c2c3009d 0x1c409842c38516)) (q (w 0x1c623d841d14a2 0x13a220c47b0add 0xed444241eb83d6 0xe435143b592e2) (w 0x1224582444393c2 0x16bc1654451890e 0xe4c10e44618252 0x51c5d542d985b2))) (q (q (w 0x24c0234147827e 0x42c603838903be 0x11e17a830704fe 0xb1a049c1210595) (w 0x9fc02387e103d2 0x1d6a023c2f5060e 0xd3207ec0fd0316 0xf5407d4121969e)) (q (w 0xf5410b40fb8cde 0xd141768c03160e 0x8340c741df88a2 0x256c3d081e98396) (w 0x8d42a5421783f2 0x7e433d85a70d0e 0x215c604423588e6 0xb721a6c4b304b2))))) (q (q (q (q (w 0xd561aa82dd8352 0x25c2183c307009d 0x3ec13743939752 0x212207dc1ef05da) (w 0x1eca1eac87911f2 0x16044134465952e 0x120e3b3864888df 0x2042110c2210fb1)) (q (w 0x19bc0d144898b06 0x42c08241a383de 0xcbc1f2844c820b 0x20921f2c775092a) (w 0x15416944338866 0x1561978a9b12c6 0xc3a169c3f905d5 0x9ec08f42eb852a))) (q (q (w 0x22ac04082a6823f 0x2a740918b9e854f 0x214a041c0830bca 0x2cf407940818102) (w 0x2a92187c47b0882 0xd3a1fcc33d162a 0x10cc52f434f87b6 0x208440e882508a6)) (q (w 0x2400782da87b7 0x108c20542db84f6 0x10c12485b48817 0x7544b883c68493) (w 0x136a1e3c1fd12aa 0x1004201836b16ae 0xdae0fd865d082a 0x213442a88b30775)))) (q (q (q (w 0x66a200c8510e92 0x5439d4403848e 0x269c0528104889b 0x17c52944538156) (w 0x161c2c88a830cea 0x1ad41df448f85ea 0x19d21dfc33f082a 0x161c2c880a5023a)) (q (w 0x70c1f3411d8156 0x70e2408153019e 0x114c35280150b45 0x1cc4a5804f0386) (w 0x3d43e48403023a 0x163457c80f70bbe 0x161c42d85870b22 0xdea08ec0f50032))) (q (q (w 0xf3417641c38136 0x1c9a1f3c88706f7 0x114e26984038002 0x161c0fe89550136) (w 0xf9c4464491823a 0x124409683e7904e 0x216c2c6811d0b0e 0x127208ec5910b0e)) (q (w 0x12cc20c8417069e 0x2054410882508e6 0x7e454c881d1032 0x124e03b86468923) (w 0x17b414e81b107c1 0x21ec0fc8a9901ee 0x309446487748363 0x2042140c2830502)))))) (q (q (q (q (q (w 0x476485811d0b0e 0xa0e1e2832f1169 0x212a180c301009d 0x48224ec6ff14d2) (w 0x7e433d853106da 0xa0e1418c328243 0x128607b85ed0509 0xe3a251c1e30a79)) (q (w 0x12cc138438f87a6 0x24404b867484e3 0xeea253c9af094b 0x12cc03643bb8966) (w 0x212c1a4820280db 0x221c36a882718da 0xe8608583a08953 0x13a0bac175009d))) (q (q (w 0x4f4027417382e6 0x186030804e827b 0x19202ec05d009d 0x67402740658312) (w 0x5f60c4817c833b 0x13a0cfc19f009d 0x4fc027417182e2 0x6ce0d9804e827f)) (q (w 0x13a02bc057009d 0x18c027405180a2 0x4de09b804e80c7 0x13a0dac1b5009d) (w 0x1ac4027416982d2 0x12de2d5804e895b 0x13a25fc18916d1 0x1ca402744c793ae)))) (q (q (q (w 0x13360c48b808997 0x13a26cc77d009d 0x2efc02744e197ca 0x13a60c485d089c7) (w 0x13a275c18912e9 0x2ffc02744ed97ba 0x13de5a2804e89eb 0x13a27ccc37009d)) (q (w 0x320402744ff9892 0x144e64b804e8a13 0x13a28ecbfd009d 0x2824027451f96e2) (w 0x14ae4d7804e8a4f 0x13a297cc99009d 0x195c027453393c2 0x14e649e804e8a6b))) (q (q (w 0x13a261c4c3009d 0x199c027453b98c2 0x15160c48aa28a7b 0x13a17dc18905f5) (w 0x29740274187830e 0x996132804e8a97 0x13a291c523009d 0x1c027454d9602)) (q (w 0x1546484804e800f 0x13a127c24f009d 0x26c4027455793ea 0xa4e149804e8ab7) (w 0x13a0e7c1cf009d 0x4d402745658eda 0xc5618a804e826b 0x13a04ac1890129))))) (q (q (q (q (w 0x2d040274567963a 0x15c6356804e8adb 0x13a2b9c715009d 0x6245fa43d987b2) (w 0xebe1d7804e8aef 0x13a2bec949009d 0x142c027427f84fe 0x6ee0dd804e8a17)) (q (w 0x13a1aec35d009d 0x2d0c02740898112 0x6be0d7804e8b2f 0x13a151c2a3009d) (w 0x28ac027459b922a 0x16865cd804e8b3f 0x13a2d1c901009d 0x12f402741418282))) (q (q (w 0x906120804e897b 0x64a08cc119009d 0x107c02741938312 0xfc60c483f0883f) (w 0x13a0a4c149009d 0x624112417f82fe 0xca6194804e844b 0x13a0c4c1890755)) (q (w 0xab402742218442 0xeae221804e855b 0x13a0a3c147009d 0xfe4027405580aa) (w 0x16e02d804e87f3 0x13a04ec09d009d 0x104c0274047808e 0x13e253804e8827)))) (q (q (q (w 0x5e6004800f02f1 0x2892221c0310259 0x27b40e480cd0542 0x129e068846a819b) (w 0x9433a45ab823a 0x16465645ad8122 0x1f240e581d08b63 0x16d609380f70bda)) (q (w 0x16b22dccafb0239 0x10040248d1d012e 0x133c09385b50b72 0x4742d582810b0e) (w 0x1012140c58710f6 0x1482200c44301a2 0x1bfa202c0d11446 0x1014446888704e2))) (q (q (w 0x4742218567024e 0x13c68e885a84e3 0x209a202c0d105b6 0xef62028887077a) (w 0x110c1de858704e1 0x21ec2c38281023a 0x209a138c5910b0e 0x163413841b18362)) (q (w 0x285c29382c684e3 0x2fec0678bcd10ee 0x9c423580310b0e 0x163408e80d10a56) (w 0x16442b384a88503 0x34423582810b0e 0x9c4039811d0886 0x5843ac85a88503))))))))) (q (q (q (q (q (q (q (q (w 0xa042c387c910f6 0x474068827100e6 0xa065fd887684e3 0x36c1dec5bd0b8d) (w 0x10163ac88aa81b7 0xe82293c04b019d 0x960128091012e 0x5da2b3caf91a39)) (q (w 0x14c1d082a719fa 0x2b3c0678bcd007a 0xbd407b85df08d6 0x16342c8811f091e) (w 0x4742c380d104e2 0xd9454681f682ef 0x189c4438247104e 0x161c221803103f2))) (q (q (w 0x161c42d858d0b22 0x2b4a0bbc177023a 0x127437f847b05d6 0x3440128566854f) (w 0x16342c8811f0092 0x216c08e858704e2 0x33a423d40258b0e 0xcb433a42eb88e2)) (q (w 0xa9c04882eb0a32 0x47c446884b048e 0xbf2153c67b0c4e 0xae626684e90572) (w 0xc406882a703f1 0x16342c8811d0886 0x161c0bb8acf04e2 0x1ce2c3885b00e6)))) (q (q (q (w 0x7f431087590e5d 0x164403984cf01a2 0x4742c38177004a 0x962c980f50032) (w 0x1ce1eb844301f5 0xbcc2738579153d 0x37c38f411d84ae 0x49c0e8417788d6)) (q (w 0x17b4385817704e3 0x1eb43ed81cb01ee 0x6720bbc02503ea 0x22a4091812700c6) (w 0x11a410b85ed0342 0xa9e0e581f501ee 0x17dc0c681a10a39 0xa9e1538c1a85d7))) (q (q (w 0x1ee43df83d70f85 0x72c10681da85fb 0xa9c22182fd091f 0x6720bbc177041a) (w 0x2f4c18e81230342 0x11aa153c0f70bda 0xa9c51b82fd81be 0x17b40e5827100c6)) (q (w 0x9c417e44e781ee 0x1c942f684e700f6 0x212443c81cb01ee 0x5dc3e387e310b2) (w 0x110a08ec025023a 0x7f407d862b0e0e 0x1f543ef89610f9e 0x5de01287d70fb6))))) (q (q (q (q (w 0x1f0c23280730f65 0x8343dd87b90f7e 0x133c0bb848f02ee 0x1443694073823a) (w 0x5de18e82a70352 0x1444138c4b50511 0x5dc144c2590766 0x2d41bc826f0732)) (q (w 0xd1443c84cf03ea 0x19bc4428859104a 0xe941ea41778876 0x110c392842f05be) (w 0x7f4310862b02ee 0x2164412888510f2 0x47403987c70fc6 0x1c22039c583004a))) (q (q (w 0x8403a411d8002 0x1c2419f819d01c2 0x25540c689950342 0x339434a86930bfe) (w 0xd5435b811d025a 0x7d450787ad0f72 0x1efc3e384b3004a 0x17e2010c4a700c6)) (q (w 0x283c3d688e7049a 0x1f1c259802503ea 0xd6c19d4075824e 0x23cc348829513f6) (w 0x3643da8ce50b3a 0x69403a80310886 0x283c2598021024e 0x1efc3e187c70f5a)))) (q (q (q (w 0x1cc01281f50f72 0x2ac2d04021863e 0xdd43e88075814a 0x1f5c2cd846b01a2) (w 0xeea08ec0250fb6 0x1f7c08e8177824e 0x1f5c3ed87e30faa 0x133c0fa80250e6a)) (q (w 0x1d4096411d80e6 0xbac2d0407587a2 0x8340f7807500ee 0x1d60fa859b023a) (w 0x8340f7868b1139 0x21541aac8b3049b 0x1cc03a8749109a 0xfc203ac4a7023a))) (q (q (w 0xd6e10681f50aa6 0xd921ddc075023a 0x4343418549072e 0xf341eb875308cb) (w 0x1dc23143d7890e 0xb2c0f8862b07ae 0x8b422183cd156e 0x16c4106802501ae)) (q (w 0x5dc42a44b58062 0x12d43a4884d10a2 0x1cc26780750776 0x24942354075823a) (w 0x1c921ddc31d0352 0x129c1dd8a3705fa 0xeee03a8885023a 0x17b425ac23303a1)))))) (q (q (q (q (q (w 0x22140d280f70522 0x24404b868889cf 0xeec66284e68a23 0x7d4010811d00ea) (w 0x258407d87ce8043 0x1f5c3ed87d50fbe 0x2fba03ac4cf004a 0xf4417b812d07be)) (q (w 0x7d42cd8075041a 0xb7436240fb8042 0x232c463411d941a 0xb7641586ef1866) (w 0xd563a4884d06a9 0x1cc010807501f6 0xbae0f782ea81f7 0x83407d80770c8e))) (q (q (w 0x7d42cd802100ea 0x7f4310840081f7 0x1f6c3ea89610f9e 0x12f427143bb804a) (w 0x8b404b80910803 0x159e01284e781ae 0xb7404b80910e95 0x215440b88b3053a)) (q (w 0xeec106856710a2 0x8407d80310886 0x3ee16d81f50b36 0xeee36989250a99) (w 0x6a42f28271123d 0x9bc33783990776 0x1f8c26781ef06f2 0x21644128345004a)))) (q (q (q (w 0x3ec0108879110a 0x1444ea822c84e3 0x9c44df872501ae 0x9407d87e310b2) (w 0x7d405a807481f7 0x1f7a03ac0fb0042 0x1cd43eb87db02ee 0xf5c1f84177804a)) (q (w 0x2adc16581f10c56 0xf3410681f5004a 0x3ec03a844302ee 0x2afa138c4cf00e6) (w 0x215440b88b3053a 0x5dc106827110a2 0x1cc26780750886 0x2d203ac0fb0042))) (q (q (w 0x5de01287e303ea 0x17b454c81c90205 0xc8402080f703f2 0xd140d281770886) (w 0x20944428879198a 0x1d43e387e310b2 0x7d4012802101f6 0x862c18073099e)) (q (w 0x1652039c0250fc9 0x1ca03ac0250042 0x89c0ce40fb8042 0x3dc0d085ed0207) (w 0x18c07d820d08d2 0x193423c8a4c82ef 0xcec2d38bd3052a 0xd9c02985ed1532))))) (q (q (q (q (w 0x49c36a80f703f2 0x1d9c437887b0c0a 0x133c0bb820d0f92 0x5de07d80750042) (w 0x11a419b82290355 0x1d9c437882710f6 0x3ec0bb80750a06 0x5de0fa859b0042)) (q (w 0x3dc2f6828510f5 0x83401081770357 0x5de010885b01f6 0x139c0bc80d50329) (w 0x8340d540d58b36 0x5dc07d80d50042 0x216c01281f500ea 0x86010888d0042))) (q (q (w 0x39423540758b0a 0x3ee091819e81ab 0x2f4c05cc0b90381 0x17b40f7868b12ee) (w 0x49c24f847101ee 0x5de0fc8a990966 0xa9a0cac57d0d6d 0x323c36a824d00a2)) (q (w 0x6a40ca876710de 0x221c039820d08d2 0x842c780750042 0x942a987e4832b) (w 0x84222819500ea 0xf4c465419580ea 0x1ca0d5c29d118e 0x129c0ca41c180ea)))) (q (q (q (w 0x1b40d586fe8453 0xf6c0fe862b041a 0x1d40ca8443094a 0x1a2c0e081f50b36) (w 0x1d443d822903de 0x86010858f05b6 0x84039820d0941 0x8603a887b00ea)) (q (w 0x8601080751119 0x684081406d8b02 0x1d607b85ed063a 0x40e39881650f7d) (w 0x59624584850a59 0xa143df87530295 0x14435b414b84b6 0x1d618e80750352))) (q (q (w 0x1eb43e181a50205 0x3dc2ef80250f76 0x72c0b2814a8207 0x65603687c88297) (w 0x1c9a0d5c06d00e5 0xa9c10586ff05fa 0x1b401280630fca 0x14436a41c1832a)) (q (w 0xa2418e82a70352 0xd141768c030732 0x216c43d8887104e 0x18ec33781c10fca) (w 0x1b4267802503de 0x49c24641c1832a 0x40c0e5887b0453 0x70603684cf0382))))))) (q (q (q (q (q (q (w 0x1c2406c845b0d6d 0x9c601287b90f5a 0x8b2142c0910979 0x6ac42d80d70a42) (w 0x70403681f50b36 0x16c404b8732845b 0x3dc2f6814a8513 0x6ac0ca81f90cf6)) (q (w 0x157426781c1045a 0x162c010414b8042 0x3840db414b8296 0x4b4024846b05fa) (w 0x1b42cd885b066e 0xfac22e419583ea 0x34440d5c6ff0002 0x209c1768727094a))) (q (q (w 0x1f940dbc85b110e 0x3c40368025032a 0x6560fa859b0296 0x293426482950635) (w 0x7e454c887b0d52 0x9417d82f308e2 0x12d40c541c180da 0x177c43d8887024e)) (q (w 0x40c3f280f70bda 0x1b42678025032a 0x98a081c0210b16 0x94068804f0a9a) (w 0x52c0fa80f100da 0x6c40e0804f8206 0x13c081844300da 0x24e404882888297)))) (q (q (q (w 0x6560818031004a 0x244124801712b9 0x49c264807b0392 0x21ec354884b01b2) (w 0x3dc2f6876710b6 0x16c40ca87e5063e 0x40c018806d004a 0x13c0d8814b009e)) (q (w 0x162c081844300da 0x5e01085890042 0xe8a010c0e70a99 0x7e433d81650b4e) (w 0x117437f404f8396 0x1ee0128c6280db 0x1f4c081c3cd07c5 0x21220a5c7e30faa))) (q (q (w 0x224599419585aa 0x70638586e30363 0x1f3c17681c987be 0x8b63f187d50fbe) (w 0x224124c0a50741 0xdec3e742898156 0xa9e3f187d50fbe 0x394055852b0491)) (q (w 0x1d43d64249823e 0x1f0c01281f5141e 0x48c25b89b285ab 0x17b4371809703a2) (w 0x1f8c0e580f703ce 0x103404283308637 0x2160728423179a 0x1922190c1cb03b5))))) (q (q (q (q (w 0x594190820d0ec6 0x12540e581f90cf6 0xb5418d837b899e 0x2cca16ac025002e) (w 0x1f8c0f386e30a56 0x15344df43a381a2 0x72c1d180d1091e 0x9c616a802504e2)) (q (w 0x7c15543a394ae 0x11d432581d107c2 0x1d8c424837319d2 0x133c2958085091e) (w 0x17b422180d1092a 0x72c0fc867b01ee 0x7c2478724803f 0xb5401280170636))) (q (q (w 0x7e16d83a304e2 0x1ec00f4271928e 0xb560448520803f 0x7c138837b002d) (w 0x2260448510803f 0x1f1c3d685530f85 0x3032138c025003e 0x943ea80010752)) (q (w 0xa9c1c9814a8637 0x1c2a1bdc7d50fc6 0xc6c3854393804a 0x18ec1bd83a3825a) (w 0x9c401287e30876 0x7d410681d886f7 0x9c40e58025003e 0x7e21bdc37b003f)))) (q (q (q (w 0xeee3b1886b0796 0x5c24a84cf06f6 0x2a3a1bdc2710396 0x7c1bd83cb804a) (w 0x133c13881cb0776 0xd9200fc017092a 0x9c6216840d06da 0x1f921b2c03111d9)) (q (w 0xf341b2870b04e2 0x7f431584430faa 0x7c01287e3151e 0x8341908c1a84e3) (w 0x11f43e3436584e2 0x7e00f827106ca 0xd9c26f42718b06 0xdee09281d086cb))) (q (q (w 0x9c4446848f0fc9 0x7e012801f128e 0x22e40c889b70a1d 0x48c0d084ef0962) (w 0x14f4600863704c2 0xe840f983c1096e 0x3c4052809b08be 0x7c23d821b03ea)) (q (w 0x2622130c025002e 0xcb40e2827181ce 0x13cc04381090ac6 0x6ec09b829700fa) (w 0x11ec2c1821b0ab6 0x68422e87e2826f 0x14f41308af10dfa 0x4dc052809b0742)))))) (q (q (q (q (q (w 0x942c285830436 0x7d400b80f108f6 0x29404a4137803e 0x55204ac47b02a2) (w 0x1f4c1a781d5082e 0x1f7c3eb873505f6 0x4b41e6847b0b06 0x5c00f8137012a)) (q (w 0x13a20a8c1f5004a 0x55604b8313052a 0x160c3ea8151054d 0x9409b8095025a) (w 0x54600f81f5002e 0xe7c3ad8d550125 0xb141654093841a 0x24c42a8d550792))) (q (q (w 0x24e106812d073e 0x2542c1849502a2 0x7d400b801f026e 0x1c0c493893482a3) (w 0x1d8c0f7866f0377 0x1f8c44281a510d6 0x1254267815110b2 0x5c09b8583004a)) (q (w 0x198c50a41518b0a 0x294008830100fa 0x13d41d784c3100e 0x126c017401188f6) (w 0x4410d85950742 0x1ca008c47b0a46 0x4404a84950126 0x5c00f81f501e2)))) (q (q (q (w 0x544446802502a2 0x45c0f1821480fb 0x4c42608389097e 0x4423d8441061e) (w 0x33920e2c02501e2 0x216c3b383c90b5e 0x125403981ef0d16 0x3c40088095025a)) (q (w 0x7c03e8503004a 0x22340a881f5002e 0x198c167407d82a2 0x2d4426682f101e6) (w 0x714098838900e2 0x25403e802f0882 0x11ec01281510022 0x7c0fa801701e2))) (q (q (w 0x7c42f680b88023 0x12c444d407d81ee 0x11ec03e82cb0246 0x226c0a784be80fb) (w 0x7ca04ac47b02b6 0x7f403e862b02aa 0x943f187d5079a 0x4409b847b0886)) (q (w 0x2e600f81f5002e 0x117c27480670bd5 0x48c04880970322 0x5c00f813708f6) (w 0x13ec251406783ea 0x45c08a85450122 0x160c078806718ea 0x5c00f813708f6))))) (q (q (q (q (w 0x30cc03e406783ea 0x44018820d00ce 0x53e05c801f002e 0x117c1d0835f0715) (w 0x2f40488097011a 0x35c21880670412 0x2e40a788590e4a 0x344078802505a6)) (q (w 0x160c04a80110062 0x7d400b801f026e 0x943f280678b0a 0x110c1e6807c811b) (w 0x234008820d10b6 0x22340338017003e 0x2f34088407d80ce 0x4c41c4807116a2))) (q (q (w 0x1f40178441038a 0x44068803100ce 0x5c0fa801f01e2 0x1c8400086ce8023) (w 0x19e0d2850e803f 0x120a038c5810021 0x1f2203ec1cb02ca 0x9dc02a408d80e2)) (q (w 0x19ec03e40558276 0x157424a84cf03f2 0x1c40088017011a 0x1f616a872680e3) (w 0x6ea046c381119d 0x1d9c43788870d52 0x25642d81ef0cde 0x125426780250602)))) (q (q (q (w 0x4407885810aba 0x2e603881f5002e 0x160423d8523036d 0x3c42c080250fca) (w 0x1c40fa80170022 0x133c01280950172 0x442c0855d092a 0x256008858b002e)) (q (w 0x2c046857701e5 0x2e62808544811b 0x78c1c5811b051a 0xc04046845f0a4a) (w 0x11ec2c08b830d3a 0x244131408d81e2 0x148c28c84010a9a 0x3c423d8581004a))) (q (q (w 0x1c40fa80170022 0x442c5809501a2 0x4c617c8b7c817b 0x131411281150171) (w 0x4c426682f101e6 0x3c423d85810882 0xa3408d8ae28173 0x117c292838b03c6)) (q (w 0x2c15c411588f6 0x2e423d8115000a 0x254018808d017a 0x7d400b80110b02) (w 0x46008858900e2 0xbd41a8812303a1 0x4407b85ed002f 0x7ca038c0630396)))))))) (q (q (q (q (q (q (w 0x320c457809b0b02 0x1c42b68639005a 0x17b40fa802500c6 0x14c2038c01101ee) (w 0x258439b826f151a 0x2360fc867b0faa 0x21fc40f81df10e5 0x19bc31d885310fa)) (q (w 0xed4096409583de 0x19ec5b540b98386 0x21e205ec1cb03f2 0x2e438b4115842e) (w 0x11cc05e8415085a 0x18ec0fa8095022a 0x72c038808d03de 0x160401280111836))) (q (q (w 0x2f62c0822c811b 0x212419a82990405 0xd1419085610416 0x7bc31d8491128a) (w 0x14b4298839702ca 0x2d240e581f90cf6 0x45423981fb0cba 0xf441ab413183ea)) (q (w 0x2c1c67541318262 0x4c44428821026f 0x7bc31d80b91692 0x14c41cb81fb0cba) (w 0x7d408a84730a5a 0x4c60e581f90cf6 0x25409889a50641 0x23405e858103ea)))) (q (q (q (w 0x306c008802500e2 0x44031801680e3 0x18ec57a8c02802f 0x11cc298836d03de) (w 0x209c0e581f90cf6 0x5c443888110f6 0x1c40e580f70bda 0x1c442d8c1b0022)) (q (w 0x324555808e802f 0x674046ca01062e 0x48c05284d90072 0xb40e888af02fe) (w 0x18e439382fd08b6 0x7d401280630ada 0x72c00880f70bda 0x23e00b80711836))) (q (q (w 0x1c9c02782d50dfd 0x23c3b388271096 0x216c60d8071002e 0xa14131401780e2) (w 0x1c62a680cf009f 0x9400b808f81a2 0x1f2404ac585002f 0x25c295843e817b)) (q (w 0x82c19040c981d6 0x5c3f280c90dfe 0x5e05e8095004a 0x74c08681cd12b1) (w 0x12cc099818b003a 0x1f043d687c3024e 0x1eec3df8b771276 0x177c0fa80250e62))))) (q (q (q (q (w 0x7e433d8a9901ee 0x304200ec0170022 0x1cdc4ab8b850a0e 0x7d43ed87df0fba) (w 0x72c1148872812b 0x2f60088017003a 0x49c5c2825917a5 0x3242c081148193)) (q (w 0x9400e8095017a 0x3dc2f685df03ea 0x7ec32e81f91532 0x1eb205ec0170022) (w 0x3dc2ef8025012a 0x7ec32e81f91532 0x21ea04ac0170022 0x2f400e88810192))) (q (q (w 0x177c2f68017012a 0x70200bc01101ee 0x1eb40e587e303ce 0x1d200ec581004a) (w 0x740fa8025141e 0x1c9203ac5810f86 0xc841068a370112 0x7600e80750b02)) (q (w 0x24a42c28051009d 0x1f2400ec01d004a 0x14603e86fe809f 0x943f283210416) (w 0x1c200ec04f003a 0x3f2027c0d1004a 0x1604507407181fe 0x7bc2fb87c311ce)))) (q (q (q (w 0x7d43e480250f5a 0x14c16c4075803a 0x30341f1830b0296 0xfec1e3812d0252) (w 0x1f340f7863b06e2 0x1f7c3ea87e3069e 0xa9c1d14095804a 0x5c24087e3012a)) (q (w 0x19ec0b281ef0c76 0x72c012801103f2 0x1c2a04ac58100ea 0x9404a80bd8f2e) (w 0x21f40d28390812b 0x43618281548193 0x22ac17f86c9143d 0x7bc2fb81a511ce))) (q (q (w 0x4560fa80f70bbe 0x11a404980011511 0x32408a8721110a 0x7bc2fb849503ea) (w 0x2542c285810193 0x4400e8017004a 0x456039809580ea 0x209c0b6810d0259)) (q (w 0x15741fe870300da 0x12040fa885b0192 0x18ac3378017092a 0x7bc44385a703fa) (w 0x1c40fc867b02ca 0x45401281cb0d52 0x3dc2ef8075012a 0x330a00bc01d0022)))))) (q (q (q (q (q (w 0x221c47380170b16 0x7bc2fb8095022a 0x22c1c64017803a 0x10b453680c5074e) (w 0x151c160822a80eb 0x1fc18c83030486 0x1f4c1b580bf14ee 0xf340f386e300ea)) (q (w 0x7f431581ef0c76 0x1f5c39a81f90cf6 0x2f43ea40758396 0xdec38588e100ea) (w 0x1f7c3ee81cb02c2 0x3dc2f680250f5a 0xc40688011003a 0x288203ac0170886))) (q (q (w 0x3dc2ef807500e2 0x5c03a847d003a 0x1f2203ac073003b 0x11f400b401d803a) (w 0x15200bc01d00ea 0x7603182b10622 0xfc1a484d5064d 0x93201fc429123e)) (q (w 0x72415740558966 0x1f5c3ed87d50fc6 0x93443f4075804a 0x1fe42f875708ae) (w 0x15b40bf800b0899 0x7d413480630156 0x152045c0110d4a 0x6a436586c70d5e)))) (q (q (q (w 0x1c64157405588d2 0x438e87171aa2 0x117204ac0550136 0xa6436983350352) (w 0x105c39282030002 0x20940e183450e9e 0x21e442c83791092 0x9a4045809510d6)) (q (w 0x1fc0f7863b025a 0x5c0fa86a500ea 0x26e402a40958022 0xbfa02ac01707a2) (w 0x2f617e89250352 0x7d423580550e4a 0xd5202ac1ef0bee 0x10441f040bf87a2))) (q (q (w 0xa74217841505be 0xde441283690172 0x15405f887910b2 0x5c03a80950762) (w 0x7f431081ef0c76 0x105c09b40558022 0x70c42288210832 0x1a9400b82690116)) (q (w 0x22140fa88550c76 0x1d602a801103de 0x22e185839d04bd 0x25c44ca8ce503e2) (w 0x2c6403a812d1aaa 0x21d43ef8855110a 0x18ec0fa80550eb6 0x15601281ef0d16))))) (q (q (q (q (w 0xdd40f9809b0259 0x1f6c3ea87e302ee 0x271203ac1f50fae 0x1d42a9807f034a) (w 0x3dc2ef8c1b002e 0x1d601280550022 0x1d43ef835b1109 0x13c02ac02500aa)) (q (w 0x1fe295846280eb 0x1f8c09384b30199 0x2a6407b85ed0fb6 0xf5c0f8409583f2) (w 0x271467283cd041a 0x7d404a81a5053e 0x177c0f7868b002e 0x940fe862b01ee))) (q (q (w 0x306c03a81610886 0x25600880550102 0x1f7c05cc25d1709 0x20403a809510ea) (w 0x306c07b85df00aa 0x303202ac011004a 0x119c19783930066 0x18ec01287d507f6)) (q (w 0x1f8c02a822d03de 0x2b4c3714033804a 0x147c1c982950362 0x4b41e482a7067e) (w 0x1f8c0fe862b0066 0xbda019c0250faa 0x436286ab07be 0x116c36240758512)))) (q (q (q (w 0x12403a812d07a2 0x1d610684690352 0xa2400088a705fd 0x7bc2fb81f50e4a) (w 0x18c05e80ce812b 0xde40448c32817b 0x1d404a8725017a 0xcc0fa81ef0bee)) (q (w 0x5c0fa805501e2 0x255418d83928067 0x943f18033156e 0x14141ca825280eb) (w 0xb7c14a84db02ba 0xd2c02983390676 0xa9c4b88c0d067e 0x1d409683cd0792))) (q (w 0x1f543f18161069e 0x18ac60d80170fba 0x7bc3458ab712aa 0x4401981fb0cba) (w 0x75804a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123159732002961),(3,810742502202130478),(6,98967590600843),(8,15772106807),(10,1728719),(11,131953878523959),(12,1490998),(14,75264487748620720365232174),(15,1080987070300553232),(16,10268844078),(17,4746653354684074017435684610555951),(18,1581242),(19,127005874454574),(23,1058472921126355058),(24,1761313),(25,614090803299704570779116355616),(29,74960485050426290113871919),(31,7464753769368126177029977337618449),(35,23021416408437425075417872862135054920420713971758),(36,156),(38,747788326361744865268194467854),(39,123157784936481),(40,16911810584),(42,9150666050929377624119),(43,9597706286),(45,579425761895389517356815802414),(46,9597673518),(48,113809051148334),(49,13892706350),(50,7600707155339020124207),(51,13577312604388730609711),(52,1116992773347090489),(54,9297843613623650803760),(55,614088082035865699156912095257),(56,1360219033223684131),(57,16912957504),(58,614090803299704570779720409120),(59,16107331696),(60,69520835506133846121111594),(61,16174760000),(62,16912687150),(63,8855157815443402391598),(64,128657893703713),(65,61151262878699353175269125449089949710),(66,8670983144969191268490),(69,36574323054390372534460450),(70,2676394351554716286702243293245462842868629646),(71,123158187589665),(73,41210936202299088056690980762176315424),(78,1520415187328538283635044034249110255061054370558100488224),(79,127006882013353),(80,614090803558139171936909811758),(89,1117019163707097185),(90,614090803521155609590000640032),(91,7140022261010493788720833726439456),(92,747748126294366422968725528609),(93,873801141309194354),(96,188029843734615),(97,76170370235856135377313839),(101,1139545409791606890),(106,123708950945838),(109,3689637063811974496272),(113,1360113478899417102),(118,136901748514995),(121,116561924391106),(122,1581239),(123,432),(125,93468018196519),(126,11142914320168420458531),(128,450392402021474310),(129,544998783340732503),(130,69823399115048315239088262),(131,873792345753075846),(132,873796743799586950),(133,124804368777350),(135,1013426478418354370),(136,76171477094560799264915570),(137,106692020637066614201057335),(140,1085494515131858990),(142,39881383643373515845804563701952872480),(143,136355549864131),(144,8080191877072380379178),(148,53332220182560),(149,986382336437338246),(150,1753174),(151,1324114370305048615),(154,932341891231440942),(156,50183488872411938757207944012799418415),(157,9187518998432672481474),(158,100616522227758),(159,127005875298350),(160,74961924054142260064706606),(161,8523269561548874596490),(162,100615851221056),(163,4685716995400618433612464750747694),(164,1080993117883162670),(165,74961665939342310312173632),(166,4317051578586774470728),(169,9150666051479267893455),(171,132503030833198),(172,8523359635189950996526),(174,1540279456911474758),(177,930967483681179397312951549986),(179,102815948431406),(180,95119232557102),(181,16912621707),(183,770195809891303502),(184,102815813951534),(185,129205167022126),(186,129204093018158),(188,1597611),(189,986402131405193358),(190,1053936882281431087),(192,12550774830),(193,98967590625448),(194,1843395),(195,9298240006266691870766),(196,71032915284523648157630511),(197,11142342363015744405542),(198,1441187618644951072),(199,170428060852274),(200,170428060852262),(201,72544182757539843632652302),(202,5030631858814507490390259154739232),(203,1121523314097201198),(204,11806208971389616201745),(205,9298239956231530414112),(206,96768164479022),(207,93469629595694),(209,2434168957718266375670545084858400),(213,5111721882243376563732597348769847),(214,37221467107853044957138850601087918112),(215,810745249437671470),(217,106114751733806),(218,97318121644078),(220,9150666050926625734753),(222,30226724577600827246051362),(223,9335038907827156017351),(231,72844680538322124657705006),(234,53332488683552),(235,102816485367922),(236,594269254011231641747702800416),(237,3758546994),(238,102816619585650),(240,102815746908274),(242,819754100241612915),(243,66524144877593),(244,11437526324481114988599),(245,1040455772025577518),(246,594257162170635459568094158895),(247,413),(248,66528238829624),(249,1116998272919207993),(251,508960090381549647),(252,420),(253,416),(254,428),(255,424),(256,74961001415156162498355282),(259,14942407690241203429452),(269,9150666051479267237934),(270,3689767698990916796488),(271,102815612420142),(272,9187316318854703898670),(273,127243907144467899847548983),(275,170435509944375),(279,450406147326279714),(282,36272017821517620126900258),(283,34155844189827213635633184),(284,1135024766056669323),(288,71032730817071915744944174),(290,6711361570),(291,1135043460573347929),(292,74962256293717612826959918),(293,4243215057748501389391),(294,36574212369420679503077410),(295,102816417931310),(296,5030631855191235327246594361122848),(298,98967926169768),(299,15436898419),(305,1008911879848984609),(306,1085468126852767790),(307,8486484171882576412759),(308,8338914727845095194738),(309,1058470170803527726),(310,436899747295928345),(311,53332488618016),(312,963870386621128843),(313,517972787932512298),(319,8892371076209278074926),(320,8634062632476034023539),(321,9150593980686123450457),(325,74961665822190993291083808),(327,15033966688),(328,26391433527334),(329,70729023460508926341382190),(331,98967590600871),(333,6936839130323467267478334730420230),(337,932341891499909166),(338,98531328466168114862940166),(339,614090803299794686204520693792),(340,986405979695833203),(341,1824007880823816198),(342,70730204160225929742893102),(345,544997684231733304),(347,747746615026361894596247896098),(349,11843796036972146516000),(350,8486515704233438339277),(351,9150593986729276547159),(353,74961665921327909453692960),(355,623996740358795194363834056818),(356,508963937799495697),(357,66527433523256),(358,103372308143979643743690822),(359,127008761258150),(360,3579064714900986708000),(362,138549002444846),(363,6774938895399978805198602399047727),(365,1925315),(366,5030592243526353820075877636554808),(368,124258908258418),(372,1486237360491970635),(373,608021687581392928),(374,508960090113040416),(378,14698537099),(382,113809990819886),(383,96723215973969593341706272),(384,8671010159969885372462),(386,15052993577442018517068),(387,8634008573885799260206),(388,490941842641739810),(394,986402130733039662),(398,35737886392352),(400,63225878478903),(401,1085481322737180750),(402,1504246261309063238),(404,9150427313963598282798),(405,1504245711217672206),(407,127008090284239),(408,8670983131222074540166),(409,56630755123279),(411,16913195146),(416,132506252238926),(417,139103322202307),(419,72544035606949261717733408),(422,7464226349789387355821756234801186),(423,544997683828957216),(424,8633913987295756763182),(425,1134990673343619127),(427,5030631863655118179298559530901591),(428,986341650614378528),(430,7158178967747667476526),(432,936862535436583047),(434,132505044304017),(439,4169428079254035374094),(440,74962256293718162583183475),(443,1121520566123651186),(444,74962256262181963698995232),(446,4169414573953047470114),(447,5030607068279603516866679823327264),(449,120410953375858),(450,14765744275),(451,41210814428603631377170854271051448352),(452,120410684416114),(455,544998782669348889),(457,12483526720),(461,13873626949019069382712),(463,508942495779250208),(464,74962256293700565766062214),(466,139102919409821),(468,7932964709350526099520),(469,579425761341856577560853463086),(470,8117522254519789093010),(473,62129386946608),(474,871584749913088770774127009824),(475,206724829847640),(476,747675611052908593),(478,19395280930),(479,41210936219631762937215174877127614545),(483,8523328073703642333216),(484,544988887064903712),(485,15101018176),(488,36574175444400187866800160),(490,846825948758500339643409162319),(492,8486434621845811585070),(496,5839142982),(497,63228026224727),(498,9187518998432672448654),(499,76171477301759364720943136),(500,6125859696912937899834266526113839),(502,13960339591),(503,1396182408629633049),(504,8855473083357954768943),(506,873801141040594990),(507,12550496302),(508,69520872489714884996612142),(509,1040445321497026649),(511,16644841592),(513,138553499246737),(514,11142554055288780357679),(515,9150458859502760444038),(516,74962256293694518452109446),(517,1013430326776119453),(521,74962256311735307723489326),(525,136349912072249),(527,594267440659900174887608541230),(528,16643981408),(530,202317723639856),(531,303),(532,11142189240628413808657),(533,41210611658976957437749214670743846944),(535,100949475365906288218857546),(536,1008911879848075288),(537,9150512885652033036366),(538,8356649896469834682729152039370784),(540,15772114990),(541,3383355),(545,704545),(547,1135043455740289081),(548,36574286124865180886564896),(549,62480652945560966867165760774480781391),(551,8633941019883402027051),(552,1657386792058101839),(553,7140032177226853746727192105852960),(556,6125881982252345275668867631603802),(557,10537279534),(560,299615343193583924725353300000),(561,1080948033007468656),(562,103367474628629381480374306),(563,118210386018368),(564,544971292731113504),(565,13892845614),(567,16711794766),(570,194620672491619),(571,194621209362531),(573,129208120270962),(575,9335115471769600155763),(576,15705333875),(580,1974467),(585,131950657454192),(587,127007553347719),(588,9150666050928773619809),(590,103372455717932233420185687),(595,13891911713),(596,623994323835492708184163704919),(597,1058466323317743731),(598,64685206127272410330783790),(603,129203757473838),(605,1621357445551800392),(611,1085494517078237230),(613,68613440138141325228826670),(617,871585959134056320822714048544),(619,13577312602188029632529),(620,7933036814229268684846),(624,8634058125027579084846),(625,7157994304219489812526),(629,69823804979453883109654575),(630,13893132334),(635,80273945772048),(636,96768164454446),(639,106665178349614),(644,873798942554406958),(645,824250549150687278),(649,113811735527470),(650,8855364976076176875535),(654,11812266030),(659,10738606215),(660,1062978720179241074),(661,10738556974),(663,114363101929518),(665,1040432130646196270),(666,579425459663930110096673128494),(667,8633796882710530146410),(668,1044962122311065646),(669,74962256293718161173700654),(671,134154512908402),(672,1499222),(673,7158178972145177116786),(676,204517015437396),(677,873801144329093166),(679,136905641074802),(680,129205167079470),(681,4464621008333423632416),(682,12550561906),(683,1080966727187955758),(684,1135043461982617780),(690,129206509297710),(695,124259512524914),(696,8523413693231168675886),(697,70730536107026070811787310),(698,9298276030116244635762),(702,15100682286),(703,103371644061172647422779471),(715,1040455772629164078),(716,8486466158039661658246),(719,127005002620974),(720,932325396476641326),(721,14429937710),(722,26039058466),(723,27448344610),(727,504460889471721506),(728,1058472370632253579),(729,3186959),(731,13020651680),(735,103371644007129452095668311),(739,27112800290),(741,3186983),(748,8264961052934981230617),(749,279805884528870633537433624608),(751,3547439),(753,8855473096552094556231),(758,3547447),(759,1116958682111197208),(760,3350841),(767,3547457),(768,3187043),(770,292764765259038737),(772,106664910217354),(775,3318091),(780,1035908187906162790),(781,1135033557652955235),(783,3481935),(784,3514703),(787,3449175),(789,3514711),(803,1080944184179867760),(804,916111901088998416896095567906),(809,124259646742642),(814,3416427),(818,279803768576604373966018437152),(827,13355924648408021327914),(829,3449203),(845,120410080436338),(848,36573585072016539659739153),(850,15705358563),(857,114363102224523),(858,120960977100914),(863,1080977169931051089),(864,873801144329126022),(865,16175153258),(872,986406528108871734),(875,1017933926738862194),(878,9298276030114096889970),(888,1099002568590942322),(893,102816619511922),(897,15200626076826045120544),(913,138555109695602),(921,837749804301860922),(926,16644972664),(928,927821796849270862),(933,1008886590141939808),(936,9335110974215340597362),(938,1121520564311597170),(943,1058472919582457970),(946,15235211402),(954,13893132430),(979,1099007517198532722),(1008,1017933924591100018),(1041,8523413677836462268531),(1044,71032915262005098922950770),(1048,8486466127797655748697),(1051,120960977641586),(1052,12550856818),(1076,96722920708922994317451296),(1083,70730241085243671257890931),(1092,1103481976277581939),(1097,13429720619805338624043),(1098,106665581437085),(1104,15839617219),(1109,11142315338119512449038),(1113,9150621011627119288416),(1116,9150666047626010296409),(1120,111225344855148633803726895),(1123,1540297598853234713),(1128,68312352552513623454531698),(1130,986405979695497331),(1135,139103254282336),(1141,12550840434),(1142,103371201321342812893675584),(1143,16174727222),(1147,8634058125027579117706),(1148,12618090917005437362255),(1149,3481959),(1151,227055057428550),(1155,2629935),(1158,7600743172037384085561),(1163,1540284404713799705),(1172,1163297),(1178,111225603132089712731619362),(1186,12987016787981637378080),(1194,3514721),(1198,138548264124550),(1199,864771402066083904),(1200,8855365002463449587776),(1201,1040449725382910154),(1204,139102919450829),(1205,3481903),(1208,12987052816778924843040),(1209,873801141846098054),(1214,7626800098753644282063944331755574),(1217,12986944724889504055321),(1220,117659959230603),(1223,120409074098310),(1226,12987052816778589241376),(1230,436897547735752736),(1231,109411771653779054783848495),(1232,9150593984536427307062),(1234,9150593972441799458873),(1235,13892845707),(1236,15100985398),(1246,56826525286097205461726660409856114694),(1249,1121499123901980838),(1256,14765744211),(1261,1139531116678127810),(1265,16912932888),(1269,15503745190),(1270,13208413754460270542886),(1272,8855121781696299016225),(1273,8634112177563386011744),(1275,67706930105748257946779681),(1276,16712073328),(1277,3481969),(1286,1080987069696835665),(1288,1117015867252990041),(1289,123155034234976),(1292,1080994218401956027),(1295,1116992773615525945),(1297,10738606219),(1299,113648325319804157141647476),(1306,1532051),(1312,747786513489713412628992614414),(1317,120410080764051),(1324,16711680064),(1330,56829040619356262716908178265109618713),(1333,12885884992),(1334,139102919475357),(1336,96718529974000387191210001),(1356,3449191),(1369,188030851276888),(1371,28724166703),(1379,1135035763588194379),(1382,15100682379),(1384,16912752793),(1390,15772115083),(1391,106394769969700992501547040),(1397,916185041101089603360561643579),(1399,16711598134),(1403,1540294300586934359),(1407,9150422813657874776121),(1411,12987052816778052313120),(1414,13208413754460270772294),(1420,9150666030035837517881),(1427,41210936217151951820151936521968410656),(1429,1085491219147350155),(1431,702645114417717281),(1443,886401642377635721902182555727),(1449,12550856885),(1450,8634004010904221769771),(1454,15100780686),(1466,1008911880117485601),(1469,13892821137),(1474,91277847448039477437923375),(1483,8486466157489234174016),(1486,886401642377635721902182293551),(1489,129206576603275),(1495,1044962121035997319),(1504,1630427866859126826),(1505,9297807567233841750048),(1508,16175071328),(1509,15033303136),(1510,1310855),(1516,106664641511558),(1517,16107970672),(1529,1040455773166624934),(1531,1053962723153567882),(1533,128657558978707),(1536,129758144512139),(1537,12987016787981905813536),(1541,16711942240),(1542,871582331471090706600543387680),(1544,13355929156955920621615),(1545,1843356),(1549,1523770),(1554,13960339651),(1556,1008923974476701785),(1557,1117015863091470423),(1561,1117015867252736089),(1566,1253430),(1573,7600923328665922953231),(1574,8855364996965891448886),(1582,36574175444396339576037408),(1588,4746653365566915461945481910894726),(1590,1135033563759697991),(1594,9150666051479267508390),(1595,69823804974949733793865862),(1604,1116993322163945592),(1607,1135043460975173737),(1608,15571148995),(1614,15100739608),(1621,1080969473349263407),(1623,103371422700298190545748056),(1633,1135043449901752375),(1636,13087727702),(1650,113643491624268673533354039),(1658,9150639005135377129515),(1661,8855491099955487432747),(1663,8855301930079440609313),(1669,1135043455740551257),(1672,1135024764042879065),(1676,1135035761440448555),(1686,1135020363379122257),(1694,10537279627),(1699,7158178974346951868550),(1701,8855121769051915493463),(1706,9150666047630171045977),(1707,34155733468828175105048608),(1710,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc1c382ab0611 0x24d42e3864d024a 0x33d42d384350316 0x6942a9886b10b2) (w 0x19bc2ef807500e2 0x7d401981ef01ee 0x9460d80170022 0x13e2019c055092a)) (q (w 0x17b40d08647044e 0x1f7c07b846905d6 0x1dc0fa8b19110a 0x7c0494075804a) (w 0x221458c80750c0a 0x940fa80330fbe 0x23c00fc055092a 0x25c4fb4033804a))) (q (q (w 0x269c5bd82630122 0x69c6ae407581a2 0x136c171821c8113 0x532047c161133e) (w 0x12e41ce808f09e2 0x7ec32e82cb03e2 0x23c10780da811f 0x1d43e781f70112)) (q (w 0x1cd404080f70bbe 0x110c3ea83cd0fae 0x11940f840758e16 0x7bc34583cd076e) (w 0x22610681fd0c56 0x13c410389bd0611 0x304426e84b9054a 0x185434384770736)))) (q (q (q (w 0x21342d385c70c9a 0x7f4315868b0112 0x62c09281fb0cba 0x83407b85df02c2) (w 0x23c0fb408983de 0x7bc33783cd08a2 0x4040f380dc811f 0xfc047884d077a)) (q (w 0x8340c581250112 0x110c24a807500e2 0x3dc2ef81ef0cde 0x2040b081fd0c42) (w 0x10c33b884880eb 0x11dc26e82df074a 0x169c2d2864d0b66 0x22ac092876310d6))) (q (q (w 0x21640d2818b01b2 0x58403a87e30e4a 0x7ec2ef865d0066 0x12540128c1b01ee) (w 0x7c040801700aa 0x1dc03f40438022 0x1dc4d3846280eb 0x24e08081da80ff)) (q (w 0x208412e81930082 0x2c6467f807500fe 0x10c43187df10aa 0x306c008801f01a2) (w 0xcba020c1f5004a 0x1604020404387e6 0x21bc647824c8083 0x221c3b38017111a))))) (q (q (q (q (w 0x1fe020807280eb 0x110c446808f0111 0x3dc2ef80711986 0xcc02a84950fca) (w 0x306c02080110102 0x221c00f8025002e 0x7e020885b0082 0xe6420c83dd045d)) (q (w 0x26c13781290dfe 0x9a426c884b067e 0x1a9400b81f5066e 0x104008886f0ece) (w 0x260c1ca837c8067 0x1bfc688826d122e 0xcc02ac12d15a2 0x7bc31d807f08d6))) (q (q (w 0x21bc3b381fd0c56 0x6aa019c041110e 0x221c03f872705aa 0x274456340898082) (w 0x4b4636842f07c2 0x209c60184150112 0x18ec43d88870066 0x1040fe862103de)) (q (w 0x7402a40338022 0xcc03f801f08d6 0x18ec443886f0ece 0x1040fe862b03de) (w 0x4b41e78050803b 0x10d40d486d50806 0x7bc00e882705da 0x15740208767110e)))) (q (q (q (w 0xcc24a807f003e 0x21ea00ec04110b6 0x221c0d28881170a 0x10460d80f70bbe) (w 0xce008801d00fe 0x137415582e90251 0x4940968477060a 0x62c021860f0c02)) (q (w 0x209c2e385a50b4e 0x10d4440886f1a32 0x1b438185df0cba 0x7bc07b81fb0ece) (w 0x15740208c1b002e 0xcc24a8011003e 0x221c00e807f034a 0x5e020885b0082))) (q (q (w 0x216c06b807d0861 0x40412d81da803b 0x21bc443818b024a 0x3dc2ef808102c2) (w 0x4460d8041003a 0x5e00b802500fe 0x943f2801d8b0a 0x231c2e5812e803f)) (q (w 0x1bfc09685a507de 0x21bc16a888d0492 0x17b431587270ece 0x125400b80f703fa) (w 0xce00f801d00ea 0xcc00bc58b002d 0x220401f86d48067 0x1b5406986fe807f)))))) (q (q (q (q (q (w 0x62c00d80928083 0x22044378d191156 0x3dc2ef8c1b034a 0x7c0198011003a) (w 0x7c00e8cc3110e 0x165c2d04017802e 0x5a00dc2f50122 0x7e3e4801d8b06)) (q (w 0x752019c01d00e5 0x289c16581290116 0x83439382d51a16 0x1d9c42d887b111a) (w 0x740f7868b03ea 0x163c00b85890066 0x8340c84043802e 0x17b443d888d024e))) (q (q (w 0x10c00e803301ee 0x13c021c0170b12 0x13c05c887a809f 0x177c0408033003e) (w 0x10c008801d01ee 0x1182008c0170b1e 0x83439382d51a16 0x140c3b3885b111a)) (q (w 0x7400b8011092a 0x10e00b858f0066 0x3dc2f681e91119 0x13e00f8033003a) (w 0x4b41cd85af1329 0x1b542d380010d0e 0x1d9c437885b0e4e 0x5c281820d14e2)))) (q (q (q (w 0x18ec2fb8011092a 0x223400e81ef0d16 0xcc021801d009e 0x1522000c0170b1e) (w 0x196434384bb04fa 0x91c67285690b4e 0x1a2c3b3886f10b6 0x7c190820d03de)) (q (w 0x4424a8503041a 0x110c018801d002e 0x7444680010066 0x5c2c480170b1e) (w 0x1b3406986f68003 0x5e2b280188023 0x5a00ec0010f55 0x400c40178002))) (q (q (w 0x84461482ca803f 0x1f5417e86ef015a 0x21644598049004a 0x7c18381b910aa) (w 0x6c3cc4031802e 0x268421583e300d2 0x1e3c3d287a9025a 0x5c24080a106e2)) (q (w 0x6e01880250002 0x3e2019c4130031 0x1acc235806b011a 0xd441d5819d0132) (w 0x4fc021c0a30a66 0x6c0198063003e 0x6e00080250062 0xc62c081870a25))))) (q (q (q (q (w 0x2baa019c01b003e 0x7ec32e81f90cf6 0x160400d404f86e6 0x21bc11a887a80a3) (w 0x1f242ae87671102 0xce00d803300a2 0x13b403182f50a11 0x402887aa80ab)) (q (w 0x1a6151829280a3 0x3e42a7843d0759 0x5404c82050a7e 0xe417781af033e) (w 0x14d4005852b00d2 0x1a943aa80ad0b32 0x2a42c080550062 0x940198063003e))) (q (q (w 0x8640a340318036 0x14cc0ce817504aa 0xce09f89eb0442 0x11ac359806b083d) (w 0xcc0ce835102d2 0x7c054813f0a66 0x6e00d803100c6 0xce09d828707c9)) (q (w 0x10a01cc00115dd 0x4fc4f5830100c6 0x94018801b00a2 0x44d4401b894e) (w 0xd4417a82ac8063 0x1c9c2c2801a8087 0x23da00dc01b01aa 0x1204050405198d2)))) (q (q (q (w 0x4477801a80d7 0x20f4027885280db 0xb7c05987b913e6 0x2b4183812d0b32) (w 0x6c00b858f00aa 0x6c2c4806300da 0x340ab8068809f 0x138a006c01b04ca)) (q (w 0x1a63ba8051014e 0x2c00680ad11a1 0xc1c352805500d2 0x1b402780630aca) (w 0x13e428d84ac801b 0x13c0318350809f 0x120429c8bf3059e 0x3409f801b002e))) (q (q (w 0x23fc2fb401780da 0x68414a8c33031a 0x10c1a88b2b0132 0x4b4031819f033a) (w 0x942b2804700b6 0x160c09f89eb004e 0x3400b827f0412 0x6c2c4806d0036)) (q (w 0x2a40dc400d894e 0x6e0518406802f 0xb6c00f80ad0b62 0x101a021c01f0152) (w 0x84464e40478152 0x94227404f873e 0x13c417284da80b7 0xbd41e987d30536))))))) (q (q (q (q (q (q (w 0xec4af86e30542 0x2b409680a30132 0x1f743ef87d70e6a 0x10c02d87e30fb6) (w 0x7ec32e81fd0c56 0xee00f800d004a 0x13601e80530099 0xee00f80a90075)) (q (w 0x21544288c330359 0x14c0278bda80a7 0xec0dc8099015a 0x6e4210801f001a) (w 0x13e00f80a9003e 0x26405185370021 0x284c3a5401181a2 0x24a4027405384c6))) (q (q (w 0x134051873280b7 0x177c008805b00b2 0x10c00f804f01ee 0x2a401d8025001a) (w 0x2cc5e44011803e 0x442c7801f0022 0x44054801e8023 0xecc18688928023)) (q (w 0x11d4296855f00ce 0x169c119864d0cd6 0x19bc2ef867b056e 0xe7c0f780f703f2) (w 0x177c15b403b834a 0x2f02021c1a501ee 0xac44b183e905be 0xec3c7404f82c2)))) (q (q (q (w 0x1e74396878d004a 0xc2c0de405b8002 0x1e641a78c5d078e 0x133c24a805b0312) (w 0x1e7439680250f1e 0x1ea43cd800d0002 0x16e00880010f4a 0x1f0c1cf809915fd)) (q (w 0x34034c0250f5a 0x1d60a2870a80db 0x7f41fd8955181a 0x16c00880250faa) (w 0x2e8c01d849280fb 0x177c19f83b700e2 0x7bc07b81290d16 0x3400083fb099e))) (q (q (w 0xea03fc011092a 0x1fc42a884d0e92 0x125400680010152 0x16c03684cf0022) (w 0x543d3407d80fa 0x133c01285950196 0x8cc324407f8022 0x1d8c0fc80430cf6)) (q (w 0x1f443587e3110a 0x34000802500da 0x4403f84cf092a 0x4477405b80b6) (w 0x1a844f1407d80b6 0x3419f83670daa 0x2265d1801a80ff 0x1ec054858300fe))))) (q (q (q (q (w 0x160c408805b00fa 0x16c2c1885b00b6 0x16e02d8583111a 0x4a419f8c250035) (w 0x7c00880a907f6 0x2a417a8c8905ea 0xf8c22c407b803e 0x31d407b812d0bbe)) (q (w 0x16c240882302a6 0x441fd807b003e 0x1fe02d86c300fb 0x212a03ec58300f9) (w 0x1f24027812d07c6 0x177c32e833f00fa 0x1fc07b81fb0252 0x1ec008800d07f6))) (q (q (w 0xa0c1f1854080fb 0x1ec03e88490132 0x1ee00f8011092a 0x1f540b080431795) (w 0x1ee4426874910a6 0x34000802500f6 0x1ee008805b092a 0x47c1e383bf0251)) (q (w 0x441fd807b05ea 0x2ebc28b849680fb 0x160c39180a3080e 0x584021407f85ea) (w 0x1d2442987d510aa 0x22e0008025109a 0x1d8c67a80431109 0x22c03e886b0fc6)))) (q (q (q (w 0x4012807f00da 0x16c0088495001a 0xe4a03dc07b003e 0x25540128c0d028a) (w 0x8dc421407d83fa 0x3dc2ef807110fa 0x13c559833a80ff 0xedc03e807f009a)) (q (w 0x1a2c2ef865d067e 0x3dc0fd81290c56 0x9403681fd03de 0x1ec00f805b001a) (w 0xcea026c01107f6 0x6c036c0590182 0x309424b804f025a 0x18ac2ef865d067e))) (q (q (w 0x3dc0fd87c90252 0x1342c1888103fa 0x4402d800d07f6 0x2f24045401b803e) (w 0x1cf4442404d8f72 0x1f8c3b18cf50086 0x94026801b10d6 0x4424a800d0002)) (q (w 0x136018801b80b6 0x221c3b3886f0075 0x3400087c900e6 0x6c2c284cf092a) (w 0xd04044404f8022 0xc7c054804f06c6 0xba027c04d0036 0x44006804f0312)))))) (q (q (q (q (q (w 0x21bc021402f8036 0x221c038888102c2 0x3dc2ef806900e6 0xbc24a800d0002) (w 0x13400d80110b0a 0x6a006c01b0b1e 0x2dd2006c00d07fe 0x269c1d0401b8132)) (q (w 0x101a017c0a90146 0x269c4fb84090646 0x344054831f0146 0x34408f802e809b) (w 0x44000800d0032 0x400c804d0b1e 0x360128011001a 0x32008c00115de))) (q (q (w 0x9452c402f8b02 0x264688819a809b 0x2a44ae8d3d015a 0x44017885b0e4e) (w 0xc142f88212805f 0x44051802e809f 0x342c5800d0b12 0x269c5bd89f68023)) (q (w 0x344054801b0146 0x4400080190b16 0x4b2006c025001a 0x344b0828b0932) (w 0x4012878f004e 0x25c4864011809a 0xf3440e81b90566 0x9441287e9013a)))) (q (q (q (w 0x7c056812d001a 0x2844176402f8022 0xbe00f80ad005e 0xc09e805d06a1) (w 0x3424085710372 0x84404b86f880b7 0x142c25b864705d6 0x16c017888500ee)) (q (w 0x46008801f015a 0x278a017c0ad003d 0x16e0f7863b1306 0x4b402d800d1a59) (w 0x442c0802f00b7 0x342374069803e 0x4403489f880e7 0x4056879a8023))) (q (q (w 0x1bbc108856a80d3 0x216445980991856 0x1ac25b876480f7 0x1e6c03d80a1027e) (w 0x1a2c01287d50002 0x2154034812d03de 0x460088c0b0022 0x1a60068b550f65)) (q (w 0xa9a035c00d0e21 0x4b4006802514b2 0x25c593407d805e 0x6e403e800d0022) (w 0xf3c2f7407f803e 0xd141cf82ed18ba 0xbc096800100fe 0xea03fc01100fa))))) (q (q (q (q (w 0x1cfc40c804302c2 0x3400087b3104a 0x31743b181a28113 0x224046c345034a) (w 0x1f4008807f092a 0xbb44c1804e80ff 0x10941cf8703068a 0x13e0d281ef0cde)) (q (w 0x157455b895500e6 0xbc096807d00fe 0x1f60088001004a 0x191c03fcd3d0e41) (w 0xf2450680898152 0x10a403f86ce811f 0x943ef84ab19f6 0x3407b85df1042))) (q (q (w 0x4401780a90c8e 0x1fe03e8077003e 0x1fc422809903d9 0x7c03e87df1042) (w 0x1f60068011004a 0x1fe10880990ddd 0x216c46f839f0f36 0x4403e87d510aa)) (q (w 0x1e3a008c001004a 0x1f60008025015a 0x4b44ce83cd14d5 0x943d6896100fa) (w 0x5c00f4093801a 0xde4176890c812b 0xee404c8c2b063a 0x24c29d857300ae)))) (q (q (q (w 0x28c09f802f025a 0x25400f8413023e 0x16a049c00d0022 0xbc00f80930b02) (w 0x1e3c57780b4805f 0x2b40068001004a 0x16044d0405b805e 0x1e34626899d003a)) (q (w 0x5c02d800d0002 0x13a00ec04d002f 0x40128ab712aa 0x157400e8073009f) (w 0xbc02d812d002e 0x7603a86b8802f 0x46268c5d0f51 0x1f4056805b801a))) (q (q (w 0xe60568039005e 0x9400689610586 0xbc02d804d809a 0x4034804280b7) (w 0x1a600688190e7e 0x3441484270271 0x4441380690152 0x21fa034c495001a)) (q (w 0x57c0b085290792 0x1c446084ef056e 0x18fc24385df13f6 0x25142ed8aff0c8a) (w 0xd1404c8c2b0cca 0x44000805b00d2 0xe40968017092a 0x5e017804d034a)))))))) (q (q (q (q (q (q (q (w 0x5c2ae804f00e6 0xbc01c812d009a 0x2b4047812c802f 0x1e9403b800d110a) (w 0x5c4fc8001002e 0x31dc27e8296802f 0x11ec41487511802 0x1a2c03d8540805f)) (q (w 0x1f54000879b03de 0x5c42a8c0b004a 0x2164037831c8073 0x68460586ef0faa) (w 0x2a404c874b09f2 0x1e6c01280a3027e 0x13601c8001002e 0x125400b808b0f71))) (q (q (w 0x1d2a026c04d0072 0x13405480a3005e 0x1e6c01c80ad10b6 0x3400880170002) (w 0x304a00bc0310023 0x4425582db010a 0x209a017c017015a 0x22340ff88fb168e)) (q (w 0xbc2c2887b1102 0x2b4096800d0022 0x2b400b402f802e 0x205421985be8063) (w 0xf54418857e8073 0x2641668039053a 0x7f43158031025a 0xbe00b800d005e)))) (q (q (q (w 0x4b404c8d4b0665 0x344108017015a 0x162c017888510ea 0x162c008402f8022) (w 0x405686d08073 0x16140518110809b 0x2c32027c0a90292 0x23ec286832509a2)) (q (w 0x1f740ff89fb0c3e 0x15f435c8349009e 0x1f6c3f18b970966 0x3401287cd0f9e) (w 0xb6c027405b809a 0xf4c04c86aa809f 0x1c94259844b09ae 0x1ac4fd868b0c56))) (q (q (w 0x1a940ff81ef03fa 0x14ac5e6840680d3 0x4b2037c0e500d7 0x1bc2be805b00d2) (w 0x5c02786a50fc2 0x1c74008802f009a 0x13c35287e100de 0x1360178011002e)) (q (w 0xbc02683430e45 0x1bc390402f8022 0xbc3d2880500ee 0x442c580110002) (w 0x28c2958330805f 0xb6c39380a901ca 0x1aa026c0110b0a 0x304c027c0e50146))))) (q (q (q (q (w 0x1a6008801700b7 0xcac4f6803d01f5 0x1fbc400829d05ce 0x201440687e90ffa) (w 0x23ec03481791992 0x3402681ff0c3e 0xbe01c8017005e 0x3bc0518a23008d)) (q (w 0x103c01b8064808f 0x39421180cf179a 0xbc00b80470092 0x442c5800d0022) (w 0x12cc164801c809b 0x1f7c3e787db0fc6 0xe7a00ec00d004a 0x26439080658836))) (q (q (w 0x2a405184071a7a 0x1ae0178017003a 0x27ec43d84a90699 0x1c416b858503fe) (w 0x27ec4b5861f084a 0x3400881ff073e 0x4b401780251956 0x740358bdb0062)) (q (w 0x13400b802f0022 0xbe00881850072 0x20a018c03900d1 0x42026c6b91896) (w 0xec32440698796 0x8cc0b081f90cf6 0x7fc4fd84250086 0x10dc01f403b834a)))) (q (q (q (w 0xf43af80c71482 0x50c06780371a7a 0x57c05180e50076 0x26457f804300ca) (w 0x27ec4b5842500e2 0xe7c0ff86210412 0x440008025156e 0x5c017800d092a)) (q (w 0x5e0188069034a 0xe400b8bdb0021 0x442c5802f023e 0x101c69e801a8023) (w 0x6401280a90146 0x98a00bc0010022 0x64012802f8132 0x5e00b80010022))) (q (q (w 0x76000801d0031 0x5c00080470031 0xde0008c3c8063 0x5c000805b0031) (w 0x161401b80408073 0xe400e80310022 0x1614020401d802e 0x28c69e84068073)) (q (w 0x13c04c8b2e8077 0x1343e74027804e 0x187c01c800d004a 0x32ac0ff89fb12d6) (w 0x6400e8017004e 0x9401880110002 0x1dc0444017806e 0x27c200ec0010032)))))) (q (q (q (q (q (w 0x943ef801d0132 0x5c00080110032 0x7606b8052802f 0x10c45ba80a3028a) (w 0x9401780a90132 0x5c2c580010032 0x10240dc40178022 0x4c00780090fe6)) (q (w 0x400c8017030a 0xddc47c84428013 0x9ec3fe81fd0c56 0x1fcc20587ef0fd2) (w 0x3e13c827701ae 0x13bc64884b100cd 0x101440040139142 0x7fc337896b0026))) (q (q (w 0x3c0f581a50876 0x264373827504f6 0x1ec4402800d0012 0x1f3406880010032) (w 0x1c3c00b8011004a 0x3e2c78009802e 0x216a008c45b0e4d 0x160c006863b09a6)) (q (w 0xba006c0090132 0x640a28025001e 0x74218400f8002 0x4e0688bcd0132) (w 0x1ba437688f90de9 0x34054803a802f 0x160c39381ef003e 0x36004858f0012)))) (q (q (q (w 0x28c0128013001d 0x6c00680010032 0x40068019004a 0x22000c0090b1e) (w 0x22000c0010b12 0x8c4000c0010912 0x3621c80008013 0x42a007c23f0001)) (q (w 0xfe434d826b00c2 0x40b983d905e6 0xbcc13582571072 0x541e140138002) (w 0x11fc20a81d5078a 0x44ed81bf047a 0x9cc4b8887e8037 0x103416f801d882a))) (q (q (w 0x7e0008a4b010e 0x222416f801d0af5 0x8f4096801f11aa 0xdfc3d0401d8002) (w 0x286400d812d003a 0x57c0f7863b12d2 0x186c090401b8002 0x76000823d038e)) (q (w 0x200fc15f001d 0x5cc000402583ae 0xbe2a18000804f 0x2018c23b0001) (w 0x7740004037847a 0xee0b380008073 0x201fc1710001 0x132c000404195ba))))) (q (q (q (q (w 0x11e0f080008087 0x2026c3f70001 0x1554000404f8b6e 0x16e0c0800080a7) (w 0x2032c4ff0001 0x2d4c00040678df6 0x26004824480d3 0x2035c54b0001)) (q (w 0x1b04000406f92e6 0x1ce1fa800080e3 0x203ac8390001 0x2254000407d843e) (w 0x21605d80008107 0x2043c5510001 0x155c0004089849e 0x23e51a80008117))) (q (q (w 0x2049c9c30001 0x73c000409581da 0x2864758000813b 0x205cc3d90001) (w 0x263c00040bb8552 0x2fe1ae8000817b 0x2060c5a30001 0x56400040c58282)) (q (w 0x3261208000818f 0x2065cd470001 0xe2417040018652 0x4d4066c0bf005e) (w 0xec05081830366 0x194c20640d3807e 0x1b5c37883830ab2 0x35e139887e81ab)))) (q (q (q (w 0x19c04e82570191 0x2fa033c027010e 0x1aa043c0a7015e 0xfc0438877000a) (w 0x1b72035c00f00ce 0x16242c1803900d2 0xe603386a500d6 0x2ca033c1c7006d)) (q (w 0x25401840698152 0x355400d800e80d7 0x161c096831506b2 0xa04060800d0b06) (w 0x6e060800d009a 0x16541ac80e91865 0x27606b8878810f 0xf344b882230c79))) (q (q (w 0x3c18a815f013a 0x103420a80870b22 0x5ec00a801905be 0x34096806308d6) (w 0x134140801b0182 0x9ca00dc0c1001a 0x2ec00782df02be 0x3400d885110a6)) (q (w 0x11ac140401b8182 0x134006801b01a2 0xb4028401b8182 0x14603180b909c2) (w 0x30400d8087801a 0xd1c1258820813b 0xa9c1e683d1032a 0x161c2c183570032))))))) (q (q (q (q (q (q (w 0x29e060800d025a 0x29c39382d50939 0x3040fc8627025a 0x20f447c8816814f) (w 0x189c05380af90a2 0x6c096809d03f2 0x304028409d8182 0x144133812c80a3)) (q (w 0x802053c0c1001a 0xafc1e6845506e6 0x144040812d014e 0x6c060800d013a) (w 0x1440fc8627015e 0x304096801b001a 0x29b415d885a8037 0x68461980f905fe))) (q (q (w 0x1c28e8097036a 0xc541708025005e 0x11ac02d80d3002a 0x4b403182f5001e) (w 0x6c00686a50182 0x30cc04b8000800f 0x178a000c0c1079a 0xdb41bc815d07a2)) (q (w 0x105435a840d0002 0x160c00c82a7076a 0x96060812d0b0e 0x15d41c4800106b1) (w 0x7bc313863b004a 0x4b4003856f03f2 0x6c00686a50182 0x47401082dc8003)))) (q (q (q (w 0x216c2c188551166 0x1f544d28817053a 0x4428828f10b2 0x6060812d000e) (w 0x2fec02e812b001d 0x344295846b019e 0x34028800d0002 0x7cc03381da8003)) (q (w 0x6c0398097000f 0x9600c85870043 0x82017c091017d 0x9409683e70b22) (w 0x216c00c80010182 0x1740424001804a 0x34400d80cf0a56 0x1a2c03d40018002))) (q (q (w 0x3d43ea80c11056 0xe404581b903de 0x6e00080a900aa 0x20ac04c8c3307c5) (w 0x30403a8069107a 0x9ba000c0010036 0x1054032852f067e 0x2fa00ac015081a)) (q (w 0x34007804d17ee 0xf3c6ab401b802a 0x31b441386ff110e 0x6c04b85890b02) (w 0x3040968001002a 0x21a00ac0011816 0xf3c133401b8182 0x5c01780308043))))) (q (q (q (q (w 0x7f4315804d17b2 0x4b400a801b0042 0x5a012c0730182 0x4450640218042) (w 0x25c2c4858115be 0x6c0f780250c76 0x54060812d0002 0x5604b80208023)) (q (w 0x4442d85810001 0x86068804e8023 0xfc30440118022 0x4008806b004b) (w 0x57c00e88808003 0x3c01380010b0a 0x762c280d48023 0x9e087836101e5))) (q (q (w 0x9a017c41d106d 0x7406682bd00c2 0xbd4009800f0d4a 0xb32009c001005e) (w 0x11ac27080eb052a 0x7f4315800d025a 0x15f4254401d8182 0x16140268881003a)) (q (w 0x4008800d0b1e 0x2572008c0c1025a 0x14ac0678bfb00ba 0x394024401d8b0a) (w 0x4009800d003a 0xdba006c01b0022 0x1d0430c8647007a 0x25c29580cf09ee)))) (q (q (q (w 0x1e92008c0eb0122 0x19c0c7401392fa 0x1a2c00881f30026 0x4b407b81ef0bda) (w 0x3400085930182 0x42c580010b1e 0xc4006c0250003 0x15c102819e8023)) (q (w 0x2a400680110196 0xa426340018002 0x45c03e400d8232 0x46c06280a08023) (w 0x10c016809e8027 0x60c039805d0436 0x3c000803b018a 0x31a009c0010026))) (q (q (w 0x6e00080c100b6 0x60c0cb802d00e5 0xec000801b0026 0x46007801b0022) (w 0x60c0068053017d 0x44000801b0076 0x167c02382c6801b 0x42c18089001a)) (q (w 0x6008801b0b12 0x408b801b00f9 0x400d80748003 0x1e3c5ce87dc8003) (w 0xa42006c7db0fc6 0x25ac0714011824e 0x4443d401383fe 0x3fc07e87348023)))))) (q (q (q (q (q (w 0x212c1238af68037 0x9617a8070803b 0x1ba013cbc30fc9 0x29405580cf008a) (w 0xbe070804e8053 0x1e201cc035001d 0xf3c168401f803e 0x1f545cb86e312c2)) (q (w 0x176400b403b8762 0x560fe862b002a 0x12200bcbd9006d 0x9c4067402f805e) (w 0x46c0be403d808a 0xfe01b800f03ca 0x145442d81a3104d 0x1574007815f0026))) (q (q (w 0x283465584950b02 0x3dc2ef801b005e 0x1401f40138002 0x34446ab402f8006) (w 0x4b4413885b18da 0x1dc04880a50087 0x2ac0218886808b 0x104022806f012e)) (q (w 0x1ba021c0130b02 0x4c2c0804502d6 0x21a443b8014808b 0x33c09680e10076) (w 0x1402580970156 0x3dc2ff80450006 0xe00980010086 0xc0098cab003d)))) (q (q (q (w 0x25401b40038002 0x412001c003000b 0x269a009c03300b2 0x4c4ae80158472) (w 0x4e04780030b02 0x12bc24084e5001d 0xad4015805f067a 0x21a2009c0030026)) (q (w 0x32ac008401f86a6 0x463d5801f01c2 0x3c4d3815f0136 0x3dc2ff800100de) (w 0x5bc0848030803f 0xc00f87e48057 0xaa00fc5810026 0xc7c2c0801f002a))) (q (q (w 0x299200ac08f0006 0x1b8c0c883cf06b2 0x3dc2f681fd0c56 0x1e3c093878f0faa) (w 0x3c0af80110fb6 0x33c2c080f70bfe 0x2ac02f8097025a 0xc0008013002a)) (q (w 0xbb2001c021000a 0x1f7c3ea87e30752 0x2344d240058f9e 0x2d424a8251073e) (w 0x58c07388b88023 0x2c1c18e8cab0052 0x4442a8b19110a 0x1405a8251092a))))) (q (q (q (q (w 0x7bc34581fd12aa 0xc07b85df0036 0xf435f40058002 0x355442a86470252) (w 0x1409682a70022 0x5a002c0030002 0x16002800b8016 0x7cc4ca81130891)) (q (w 0x2ac04b812d1866 0x1f543c789610fc6 0x2ac6aa81628027 0x2c644428495160e) (w 0x2554345875b10aa 0x7bc00880b504a2 0x4002801303fa 0x13ac00640058006))) (q (q (w 0x104233400d8902 0x40fc8a99001a 0x363ef80050006 0x1bc1c780910dc5) (w 0x4b43c7800505ea 0x4600187e3001a 0xf3400883e30fa5 0x1f543f1800d025a)) (q (w 0xe7c1f8400d8006 0x26c24081f309d6 0x23c01540118082 0xc00080110027) (w 0x460068005063e 0x32ac06f8a1f0639 0x4c4d3803d1312 0xc000800d0022)))) (q (q (q (w 0x23b2002c005063e 0x7f431587d506b2 0x3403381d8801b 0x25c0968c2b03e6) (w 0xc00080050156 0xa9c012814a800b 0x1400180ad0fa2 0x4605e8004801b)) (q (w 0x209440a81031025 0x4e0dc8495011a 0xe7c009807f10b1 0x140018001015a) (w 0x2bda006c011001a 0x18ac05688351aaa 0x44006884503fa 0x3a006c0050006))) (q (q (w 0x4a419f80118d66 0x1c404c8c33195e 0xc0fe862b015a 0x2a4002800d004a) (w 0x1624001c021000a 0x36020806e800b 0x1400c809b000d 0x7f44aa84528027)) (q (w 0x33c05b80b0802b 0x3c0378035007a 0x4b400281fd12aa 0x10a4362401b8026) (w 0x57c01e88170faa 0x4007806f0036 0x4e00980f70bbe 0x160c42d85830029))))))))) (q (q (q (q (q (w 0x160c00140158122 0x75420a83848037 0x1400180151866 0x30a00fc0130122) (w 0x30cc096801f0b06 0x2440028003002a 0xc5e480010026 0x25c61983588027)) (q (w 0x1400980ab025a 0x4b461980c2802b 0x540558583012e 0x4c0018001000a) (w 0x5600d885a8027 0x26426940138026 0x7c0b58070803f 0x16242c181fd12aa))) (q (q (w 0x4c05480130006 0x23c0064013802a 0x1e6c0cc86ee802b 0x160c56f86d50fca) (w 0x7f407b89550bfe 0xfb40968365067e 0x540558097005a 0x7e00180130002)) (q (w 0xa5405280110045 0x1204275836706ca 0x7cc01340118002 0x160c008809b000a) (w 0x4c00f80030002 0x5e17a80168023 0x4c00b80050039 0x4409681fd0c56)))) (q (q (q (w 0x400f802f0036 0xcfc036883a800b 0x7f43158caf0252 0x1c42c185891866) (w 0x9400180ad0132 0x1405480050026 0x20c39340038042 0xe00180058b0e)) (q (w 0xa008c039007d 0x2b3403740138b0a 0x162c00140178006 0x7cc5e1870a8037) (w 0x4c00080170036 0x5c0088b5c802f 0x2c00080150006 0x32c08380308017))) (q (q (w 0x57c03540158016 0x82404981230522 0x162465587e5063a 0x111c5e140178002) (w 0x2b3400980170fca 0x4001800b002a 0x149a005c00b0146 0x241c214401581de)) (q (w 0x209c3d586d50332 0x400987e50dfe 0x3c0af8003002a 0x11b41f6400f8016) (w 0xc007805f019e 0x2e00580a90016 0x24404b800d0021 0xc04c80eb019e))))) (q (q (w 0x14010800b0002 0x82c1cf88868007 0x16043f286ff0002 0xc03a80190b12) (w 0x1d400380188003 0x1401080010006 0x13c06f80488003 0xe39c80018002)) (w 0x22000c7f70001 0x10006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h75 h79 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u11 := (R u75 Z512 75)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4094,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u75 Z1370 75),(R u13 Z2283 13),Z3620⟩,⟨⟨(R u65 Z441 65),(R Z4161 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u98 Z1730 98),Z2539,Z3842⟩,⟨(R u18 (R u1 Z838 1) 18),Z1903,Z2805,(R Z3941 u14 14)⟩,⟨Z1075,Z2100,(R u128 (R u127 Z3291 127) 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1429,Z2358,Z3686⟩,⟨(R u75 Z548 75),Z1766,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R u82 (R Z916 u66 66) 82),Z1962,Z2912,(R Z3957 u14 14)⟩,⟨Z1182,(R u98 Z2145 98),Z3325,Z4044⟩⟩,⟨⟨⟨Z319,Z4127,Z319,Z319⟩,(R (R (R Z1498 u77 77) u94 94) u125 125),Z2378,Z3762⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 Z1800 34),Z2679,Z3907⟩,⟨Z962,Z2013,(R Z2962 u123 123),Z3994⟩,⟨Z1232,(R u75 Z2211 75),Z3489,Z4060⟩⟩,⟨⟨⟨Z345,Z4144,Z345,Z345⟩,Z1649,(R Z2460 u64 64),Z3806⟩,⟨(R u79 Z805 79),Z1854,Z2733,Z3924⟩,⟨Z1038,Z2044,Z3087,Z4012⟩,⟨Z1280,Z2247,Z3546,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z4165,(R (R (R Z484 u2 2) u14 14) u26 26),(R (R (R Z484 u2 2) u14 14) u26 26)⟩,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1911 34),Z2875,(R Z3945 u14 14)⟩,⟨Z1129,Z2109,(R u128 (R u127 Z3295 127) 128),Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1440,Z2363,Z3721⟩,⟨(R u79 (R u75 Z555 75) 79),Z1777,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z936,(R Z1983 u55 55),Z2932,Z3981⟩,⟨Z1202,(R u98 Z2154 98),Z3333,Z4048⟩⟩,⟨⟨⟨Z330,Z4131,Z330,Z330⟩,(R u63 Z1560 63),(R u63 Z2390 63),Z3767⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u34 Z1815 34),Z2683,Z3911⟩,⟨Z967,Z2021,(R (R Z2990 u26 26) u62 62),Z3999⟩,⟨Z1247,Z2226,Z3496,(R Z4064 u62 62)⟩⟩,⟨⟨⟨Z378,Z4148,Z378,Z378⟩,(R (R Z1653 u94 94) u95 95),(R u128 Z2477 128),Z3813⟩,⟨(R u79 Z809 79),(R Z1874 u5 5),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨Z1052,Z2058,(R (R Z3094 u59 59) u64 64),(R Z4016 u62 62)⟩,⟨(R u82 Z1316 82),Z2254,Z3577,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4102 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1413,(R (R Z2327 u77 77) u125 125),Z3644⟩,⟨(R u79 (R u75 Z539 75) 79),(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R (R Z2883 u55 55) u64 64),(R Z3949 u14 14)⟩,⟨(R Z1155 u55 55),Z2116,(R u128 (R u127 Z3299 127) 128),Z4036⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4118,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1447,Z2368,Z3733⟩,⟨(R u75 Z562 75),Z1789,Z2647,Z3899⟩,⟨(R Z941 u20 20),Z1991,(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨Z1212,Z2170,Z3341,Z4052⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4135,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u63 Z1571 63),Z2435,Z3787⟩,⟨Z777,(R u98 Z1829 98),Z2706,Z3915⟩,⟨(R u82 Z1000 82),Z2029,Z2995,Z4004⟩,⟨Z1264,Z2231,Z3517,Z4068⟩⟩,⟨⟨⟨(R Z402 u70 70),(R Z4152 u62 62),(R Z402 u70 70),(R Z402 u70 70)⟩,(R u34 (R u1 Z1668 1) 34),Z2488,Z3828⟩,⟨(R u79 Z813 79),Z1886,Z2756,Z3932⟩,⟨Z1063,Z2070,(R u128 Z3114 128),Z4020⟩,⟨(R u82 Z1329 82),Z2258,Z3587,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4106,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1424,Z2331,Z3668⟩,⟨(R u79 (R u75 Z544 75) 79),Z1752,Z2604,Z3868⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R u128 Z2903 128),(R Z3953 u14 14)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3318,Z4040⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1494 u77 77) u94 94) u95 95),Z2374,Z3756⟩,⟨(R u75 Z597 75),Z1794,Z2664,Z3903⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z2958,Z3990⟩,⟨Z1216,(R (R Z2195 u11 11) u59 59),Z3417,Z4056⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4139,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u30 Z1617 30),Z2453,Z3800⟩,⟨Z797,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u82 Z1011 82),Z2040,Z3015,Z4008⟩,⟨Z1271,Z2239,Z3539,Z4072⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4156,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u98 (R u65 Z1694 65) 98),Z2513,Z3835⟩,⟨Z829,Z1898,Z2783,Z3936⟩,⟨Z1070,Z2093,(R u128 Z3217 128),Z4024⟩,⟨(R (R Z1364 u11 11) u59 59),Z2270,Z3616,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u75 Z1375 75),(R u13 Z2285 13),Z3632⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4162,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u98 Z1731 98),Z2541,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2859,(R Z3942 u14 14)⟩,⟨(R u82 Z1103 82),Z2102,(R u128 (R u127 Z3292 127) 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4111,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1432,Z2359,Z3716⟩,⟨(R u79 (R u75 Z550 75) 79),Z1768,(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z917,Z1971,Z2920,(R Z3958 u14 14)⟩,⟨Z1190,(R u98 Z2148 98),Z3326,Z4045⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4128,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2379,Z3763⟩,⟨(R (R Z719 u70 70) u77 77),(R u34 Z1801 34),Z2680,Z3908⟩,⟨Z963,Z2016,(R (R Z2964 u123 123) u125 125),Z3995⟩,⟨Z1233,(R (R Z2217 u111 111) u123 123),Z3491,Z4061⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4145,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u128 Z1650 128),(R u128 Z2473 128),Z3808⟩,⟨(R u79 Z806 79),Z1855,Z2736,Z3925⟩,⟨(R (R Z1044 u5 5) u22 22),Z2045,Z3091,Z4013⟩,⟨Z1282,Z2250,Z3572,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4099,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1400,(R (R Z2324 u77 77) u111 111),Z3639⟩,⟨⟨Z486,(R Z4166 u62 62),Z486,Z486⟩,(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2878,(R Z3946 u14 14)⟩,⟨(R Z1151 u55 55),Z2112,(R u128 (R u127 Z3296 127) 128),(R Z4033 u62 62)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4115,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1441,Z2364,Z3722⟩,⟨(R u79 (R u75 Z556 75) 79),Z1778,(R Z2644 u123 123),Z3895⟩,⟨Z937,(R Z1984 u55 55),(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨(R (R Z1205 u20 20) u22 22),(R u98 Z2157 98),Z3335,(R Z4049 u62 62)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z4132 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u63 Z1562 63),(R u63 Z2394 63),Z3773⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1826 98),Z2696,Z3912⟩,⟨(R u82 Z997 82),Z2025,(R (R Z2991 u26 26) u62 62),Z4000⟩,⟨Z1248,Z2228,Z3498,Z4065⟩⟩,⟨⟨⟨Z399,Z4149,Z399,Z399⟩,Z1659,(R u128 Z2480 128),Z3817⟩,⟨(R u79 Z810 79),Z1880,(R (R Z2750 u119 119) u125 125),Z3929⟩,⟨Z1053,Z2063,(R (R Z3096 u59 59) u64 64),Z4017⟩,⟨(R u82 Z1322 82),Z2255,Z3578,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1418 u20 20) u26 26),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3649⟩,⟨(R u75 Z541 75),(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R (R Z2884 u55 55) u64 64),(R Z3950 u14 14)⟩,⟨Z1158,Z2117,(R u128 (R u127 Z3300 127) 128),Z4037⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4119,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u30 Z1452 30),Z2369,Z3735⟩,⟨Z565,Z1790,Z2652,Z3900⟩,⟨Z948,Z1997,Z2946,Z3986⟩,⟨Z1213,Z2172,Z3382,Z4053⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4136,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1606,Z2446,Z3789⟩,⟨Z794,(R u98 Z1836 98),Z2707,Z3916⟩,⟨(R u82 Z1007 82),Z2030,Z2997,Z4005⟩,⟨Z1265,Z2233,Z3524,Z4069⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4153,(R Z403 u70 70),(R Z403 u70 70)⟩,(R u34 (R u1 Z1669 1) 34),Z2499,Z3829⟩,⟨Z814,Z1892,(R (R Z2778 u22 22) u62 62),Z3933⟩,⟨Z1064,Z2076,(R Z3121 u123 123),Z4021⟩,⟨(R u82 Z1334 82),Z2259,Z3601,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4107,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1425,(R (R Z2354 u14 14) u62 62),Z3680⟩,⟨(R u79 (R u75 Z545 75) 79),Z1754,Z2610,Z3875⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2904,(R Z3954 u14 14)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3319,Z4041⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),(R Z4123 u62 62),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2375,Z3758⟩,⟨Z604,Z1795,(R Z2670 u20 20),Z3904⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨Z1217,(R (R Z2196 u11 11) u59 59),Z3439,Z4057⟩⟩,⟨⟨⟨Z342,(R Z4140 u62 62),Z342,Z342⟩,(R u30 Z1618 30),(R Z2456 u64 64),Z3801⟩,⟨(R (R Z798 u14 14) u15 15),(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨(R u82 Z1012 82),Z2041,Z3017,Z4009⟩,⟨Z1273,Z2240,Z3540,Z4073⟩⟩,⟨⟨⟨(R u13 (R u1 Z424 1) 13),(R Z4157 u62 62),(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,(R u98 (R u65 Z1695 65) 98),Z2525,Z3837⟩,⟨Z830,Z1899,Z2787,Z3937⟩,⟨Z1071,Z2094,(R (R Z3228 u94 94) u125 125),Z4025⟩,⟨(R (R Z1366 u11 11) u59 59),Z2275,Z3617,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u75 Z1381 75),(R Z2297 u61 61),Z3633⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4163,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u98 Z1732 98),(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2871,(R Z3943 u14 14)⟩,⟨(R u82 Z1109 82),Z2103,(R u128 (R u127 Z3293 127) 128),Z4030⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4112,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1436,Z2361,Z3718⟩,⟨(R u79 (R u75 Z551 75) 79),Z1769,Z2623,Z3884⟩,⟨Z934,(R Z1979 u55 55),Z2921,(R Z3959 u14 14)⟩,⟨Z1191,(R u98 Z2151 98),Z3327,Z4046⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4129,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u63 Z2385 63),Z3764⟩,⟨(R (R Z720 u77 77) u94 94),(R u34 Z1811 34),Z2681,Z3909⟩,⟨Z964,Z2019,Z2965,Z3996⟩,⟨Z1234,Z2223,Z3493,Z4062⟩⟩,⟨⟨⟨Z349,Z4146,Z349,Z349⟩,(R u128 Z1651 128),(R u128 Z2475 128),Z3809⟩,⟨(R u79 Z807 79),Z1860,Z2745,Z3926⟩,⟨(R (R Z1048 u5 5) u22 22),Z2046,(R (R Z3092 u59 59) u64 64),Z4014⟩,⟨Z1285,Z2252,Z3574,(R Z4078 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4100,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1401,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3641⟩,⟨⟨Z498,(R Z4167 u62 62),Z498,Z498⟩,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u34 Z1917 34),(R (R Z2880 u55 55) u64 64),(R Z3947 u14 14)⟩,⟨(R Z1153 u55 55),Z2114,(R u128 (R u127 Z3297 127) 128),Z4034⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4116,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1442,Z2365,Z3724⟩,⟨(R u79 (R u75 Z557 75) 79),Z1779,(R (R Z2645 u119 119) u123 123),(R Z3896 u14 14)⟩,⟨(R Z938 u20 20),Z1985,(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨Z1210,(R u98 Z2160 98),Z3337,Z4050⟩⟩,⟨⟨⟨Z332,Z4133,Z332,Z332⟩,(R u63 Z1566 63),(R u63 Z2396 63),Z3774⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z1827 98),Z2699,Z3913⟩,⟨(R u82 Z998 82),Z2027,Z2992,Z4002⟩,⟨Z1251,Z2229,Z3500,Z4066⟩⟩,⟨⟨⟨(R Z400 u70 70),Z4150,(R Z400 u70 70),(R Z400 u70 70)⟩,(R u34 (R u1 Z1663 1) 34),(R u128 Z2481 128),Z3823⟩,⟨(R u79 Z811 79),Z1881,(R (R Z2752 u119 119) u125 125),Z3930⟩,⟨Z1057,Z2064,(R u128 Z3109 128),Z4018⟩,⟨(R u82 Z1323 82),Z2256,Z3579,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4104,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1421,Z2329,Z3651⟩,⟨(R u75 Z542 75),Z1746,Z2594,Z3864⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u128 Z2900 128),(R Z3951 u14 14)⟩,⟨Z1167,(R u34 Z2122 34),(R u128 Z3316 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u30 (R u13 Z1453 13) 30),Z2370,Z3739⟩,⟨(R Z588 u11 11),Z1791,Z2653,Z3901⟩,⟨Z949,(R (R Z2005 u111 111) u119 119),Z2947,Z3987⟩,⟨Z1214,(R Z2191 u59 59),Z3384,Z4054⟩⟩,⟨⟨⟨Z336,Z4137,Z336,Z336⟩,Z1611,Z2448,Z3791⟩,⟨Z795,(R u98 Z1837 98),Z2710,(R Z3917 u62 62)⟩,⟨(R u82 Z1008 82),Z2031,Z2998,Z4006⟩,⟨Z1267,Z2235,Z3536,Z4070⟩⟩,⟨⟨⟨Z404,Z4154,Z404,Z404⟩,(R u98 (R u65 Z1689 65) 98),Z2511,Z3830⟩,⟨Z817,Z1893,Z2781,Z3934⟩,⟨Z1065,Z2077,(R u128 Z3214 128),Z4022⟩,⟨Z1341,Z2262,Z3613,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4108,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1426,Z2356,Z3683⟩,⟨(R u75 Z546 75),Z1763,(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R u82 Z912 82),(R Z1955 u70 70),(R u128 Z2905 128),(R Z3955 u14 14)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3320,Z4042⟩⟩,⟨⟨⟨Z300,Z4124,Z300,Z300⟩,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2376,Z3760⟩,⟨Z617,Z1796,(R Z2671 u20 20),Z3905⟩,⟨Z960,(R (R Z2010 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3992⟩,⟨Z1218,(R u75 Z2200 75),Z3473,Z4058⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4142,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u30 Z1620 30),(R Z2458 u64 64),Z3803⟩,⟨(R (R Z799 u14 14) u15 15),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨Z1021,Z2042,Z3071,Z4010⟩,⟨Z1274,Z2241,Z3542,Z4074⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z4158,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u34 Z1720 34),Z2537,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),Z1900,Z2788,Z3938⟩,⟨Z1072,Z2096,(R u63 Z3246 63),Z4026⟩,⟨(R (R Z1367 u11 11) u59 59),Z2276,Z3618,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3635⟩,⟨⟨(R u65 Z452 65),(R Z4164 u62 62),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z2872,(R Z3944 u14 14)⟩,⟨(R u82 Z1115 82),Z2106,(R u128 (R u127 Z3294 127) 128),Z4031⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4113 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1437,Z2362,Z3719⟩,⟨(R u75 Z554 75),Z1770,(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z935,(R Z1982 u55 55),Z2922,(R (R Z3960 u14 14) u62 62)⟩,⟨Z1192,(R u98 Z2152 98),Z3328,Z4047⟩⟩,⟨⟨⟨Z329,Z4130,Z329,Z329⟩,(R u63 Z1557 63),(R u63 Z2388 63),Z3765⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u34 Z1813 34),Z2682,Z3910⟩,⟨Z966,Z2020,Z2968,Z3998⟩,⟨Z1235,Z2224,Z3495,Z4063⟩⟩,⟨⟨⟨Z353,Z4147,Z353,Z353⟩,(R u128 Z1652 128),Z2476,Z3810⟩,⟨(R u79 Z808 79),Z1866,(R (R Z2747 u119 119) u125 125),Z3927⟩,⟨Z1051,Z2047,(R (R Z3093 u59 59) u64 64),(R Z4015 u62 62)⟩,⟨Z1286,Z2253,Z3575,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4101 u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1404,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3642⟩,⟨(R Z509 u66 66),(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),(R (R Z2881 u55 55) u64 64),(R Z3948 u14 14)⟩,⟨(R Z1154 u55 55),Z2115,(R u128 (R u127 Z3298 127) 128),Z4035⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1446,Z2367,Z3726⟩,⟨(R u75 Z558 75),Z1780,(R (R Z2646 u119 119) u123 123),Z3898⟩,⟨(R Z940 u20 20),Z1988,(R (R Z2935 u59 59) u61 61),Z3984⟩,⟨Z1211,(R u98 Z2161 98),Z3339,Z4051⟩⟩,⟨⟨⟨Z333,Z4134,Z333,Z333⟩,(R u63 Z1568 63),(R u63 Z2399 63),Z3784⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),(R u98 Z1828 98),Z2700,Z3914⟩,⟨(R u82 Z999 82),Z2028,Z2994,Z4003⟩,⟨Z1262,Z2230,Z3505,Z4067⟩⟩,⟨⟨⟨(R Z401 u70 70),(R Z4151 u62 62),(R Z401 u70 70),(R Z401 u70 70)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2483 u111 111),Z3826⟩,⟨(R u79 Z812 79),Z1882,Z2753,Z3931⟩,⟨Z1058,Z2065,(R u128 Z3110 128),Z4019⟩,⟨(R u82 Z1328 82),Z2257,Z3582,Z4084⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,Z1423,Z2330,Z3665⟩,⟨(R u79 (R u75 Z543 75) 79),Z1751,Z2598,Z3866⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R u128 Z2902 128),(R Z3952 u14 14)⟩,⟨(R Z1176 u95 95),(R u34 Z2125 34),Z3317,Z4039⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u13 Z1464 13),Z2371,Z3745⟩,⟨(R Z590 u11 11),Z1792,Z2655,Z3902⟩,⟨Z950,(R Z2006 u111 111),Z2948,Z3988⟩,⟨Z1215,(R (R Z2193 u11 11) u59 59),Z3399,Z4055⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4138,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1612,Z2450,Z3794⟩,⟨Z796,(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),(R Z3918 u14 14)⟩,⟨(R u82 Z1009 82),Z2039,Z3001,Z4007⟩,⟨Z1268,Z2236,Z3538,Z4071⟩⟩,⟨⟨⟨Z406,Z4155,Z406,Z406⟩,(R u98 (R u65 Z1692 65) 98),Z2512,Z3831⟩,⟨Z821,Z1894,Z2782,Z3935⟩,⟨Z1069,Z2091,(R u128 Z3215 128),Z4023⟩,⟨(R Z1363 u59 59),Z2267,Z3614,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1427,Z2357,Z3684⟩,⟨(R u75 Z547 75),Z1764,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R u82 Z914 82),Z1958,(R Z2908 u119 119),(R Z3956 u14 14)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3322,Z4043⟩⟩,⟨⟨⟨Z310,Z4126,Z310,Z310⟩,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2377,Z3761⟩,⟨(R u13 Z637 13),Z1799,Z2678,Z3906⟩,⟨Z961,Z2011,(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨Z1230,(R u75 Z2205 75),Z3488,Z4059⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4143,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1631 u64 64),(R Z2459 u64 64),Z3805⟩,⟨(R u79 Z804 79),Z1852,Z2732,Z3923⟩,⟨Z1023,Z2043,Z3086,Z4011⟩,⟨Z1277,Z2242,Z3543,Z4075⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u34 (R Z1729 u2 2) 34),Z2538,Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),Z1901,Z2802,(R Z3939 u62 62)⟩,⟨Z1074,Z2097,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4027⟩,⟨Z1369,Z2281,Z3619,Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
