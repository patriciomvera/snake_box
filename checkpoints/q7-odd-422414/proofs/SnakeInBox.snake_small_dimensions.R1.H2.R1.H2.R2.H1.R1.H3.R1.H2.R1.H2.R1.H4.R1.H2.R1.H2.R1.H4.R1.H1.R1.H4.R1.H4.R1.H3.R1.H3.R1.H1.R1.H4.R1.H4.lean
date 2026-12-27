import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 4362592303) (lf 545000433883349080) (lf 1161964990027153414)) (node (lf 14698127515) (lf 1695823) (lf 102264245534736) (lf 14698127515)) (node (lf 15637749927) (lf 66526963769417) (lf 102266795671606) (lf 15637749927)) (node (lf 7852236853) (lf 127558852821190) (lf 133055269191766) (lf 7852236853))) (node (node (lf 1171471) (lf 1745101) (lf 16443482301) (lf 1171471)) (node (lf 87971266216078) (lf 62128917192721) (lf 102264782405656) (lf 87971266216078)) (node (lf 15772016811) (lf 120960977551514) (lf 117660227125306) (lf 15772016811)) (node (lf 101717107957911) (lf 129758144315562) (lf 15436914790) (lf 101717107957911))) (node (node (lf 114910844690577) (lf 1646665) (lf 3326211) (lf 114910844690577)) (node (lf 10805813401) (lf 1744981) (lf 10469507100) (lf 10805813401)) (node (lf 96218744414351) (lf 6376087631) (lf 1876032) (lf 96218744414351)) (node (lf 101717107974297) (lf 62129856716849) (lf 16241279088) (lf 101717107974297))) (node (node (lf 117659959230615) (lf 129206509478091) (lf 3293511) (lf 117659959230615)) (node (lf 56628540203047) (lf 4353854987594686316566) (lf 983075) (lf 56628540203047)) (node (lf 97318524526737) (lf 1876069) (lf 117661569302606) (lf 97318524526737)) (node (lf 103366643826858) (lf 13724904574675183108148) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 4764917767) (lf 292768064666533936) (lf 8255332459) (lf 4764917767)) (node (lf 1532059) (lf 4058707078566841466894) (lf 117657408552976) (lf 1532059)) (node (lf 15637881001) (lf 119311441666201) (lf 117659958689846) (lf 15637881001)) (node (lf 16443154611) (lf 1908841) (lf 126458467762266) (lf 16443154611))) (node (node (lf 11745239183) (lf 56630687948871) (lf 1007727) (lf 11745239183)) (node (lf 10738647182) (lf 114912791167120) (lf 117657945423896) (lf 10738647182)) (node (lf 11879686315) (lf 53332555817037) (lf 15369453626) (lf 11879686315)) (node (lf 101167352135830) (lf 15906726061) (lf 1876080) (lf 101167352135830))) (node (node (lf 99516339658901) (lf 14564270279) (lf 3326245) (lf 99516339658901)) (node (lf 88521156264080) (lf 16443416787) (lf 10469769244) (lf 88521156264080)) (node (lf 96768768655502) (lf 436900847076180000) (lf 16241279040) (lf 96768768655502)) (node (lf 101716906541208) (lf 4501537042520553046098) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 101715631349897) (lf 15772262603) (lf 3342691) (lf 101715631349897)) (node (lf 127005338443943) (lf 118761685926086) (lf 11677491246) (lf 127005338443943)) (node (lf 1466419) (lf 1876195) (lf 126457662455886) (lf 1466419)) (node (lf 1548349) (lf 8121147507) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1400973) (lf 581699) (lf 8255266875) (lf 1400973)) (node (lf 1286173) (lf 114363102445710) (lf 126453501706256) (lf 1286173)) (node (lf 58827831894059) (lf 67626206978131) (lf 126456051843126) (lf 58827831894059)) (node (lf 12685058197) (lf 128108407095464) (lf 14630715482) (lf 12685058197))) (node (node (lf 113811198713999) (lf 98531217821732469624815622) (lf 974943) (lf 113811198713999)) (node (lf 53328528777241) (lf 120410953392339) (lf 126454038577176) (lf 53328528777241)) (node (lf 15906250925) (lf 14832853197) (lf 133053390143546) (lf 15906250925)) (node (lf 35737953558581) (lf 7584210991) (lf 1876088) (lf 35737953558581))) (node (node (lf 1237015) (lf 15638077641) (lf 3350935) (lf 1237015)) (node (lf 1417385) (lf 14832803989) (lf 10469900316) (lf 1417385)) (node (lf 35737416622121) (lf 63229100089443) (lf 14630469699) (lf 35737416622121)) (node (lf 4501284810151336230938) (lf 134706483585203) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 7969822186296669536392) (lf 15772377291) (lf 3277175) (lf 7969822186296669536392)) (node (lf 126455515512999) (lf 1777753) (lf 11677728814) (lf 126455515512999)) (node (lf 133602945179827) (lf 1892455) (lf 13825409102) (lf 133602945179827)) (node (lf 35738221977629) (lf 7986896999) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1400987) (lf 11953940565911115726914) (lf 2007229) (lf 1400987)) (node (lf 8117414155484147122316) (lf 53331750412305) (lf 9664659472) (lf 8117414155484147122316)) (node (lf 12550774955) (lf 4501428942383386017818) (lf 12214796342) (lf 12550774955)) (node (lf 4353710855362368126998) (lf 4501501008774590709802) (lf 15704342624) (lf 4353710855362368126998))) (node (node (lf 13892968591) (lf 127008023109831) (lf 778303) (lf 13892968591)) (node (lf 35736342700049) (lf 119861130461395) (lf 10201530392) (lf 35736342700049)) (node (lf 4058562945784431853606) (lf 6510338139) (lf 14362001472) (lf 4058562945784431853606)) (node (lf 66524279136281) (lf 7449927759) (lf 15436021862) (lf 66524279136281))) (node (node (lf 12282175639) (lf 1663051) (lf 3293509) (lf 12282175639)) (node (lf 1876141) (lf 4353854988144777773126) (lf 14362001443) (lf 1876141)) (node (lf 62126769446957) (lf 133606435250403) (lf 15704342595) (lf 62126769446957)) (node (lf 103916399648923) (lf 134156727763122) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 50031738724379) (lf 14832771277) (lf 83572547584016) (lf 50031738724379)) (node (lf 3825606697) (lf 48934106505241) (lf 128654538260526) (lf 3825606697)) (node (lf 133053122248883) (lf 4353927054535982366758) (lf 15369683030) (lf 133053122248883)) (node (lf 12685058205) (lf 7986798647) (lf 12685058205) (lf 12685058205))))) (node (node (node (node (lf 1543626759) (lf 4228341815) (lf 545000433883349048) (lf 1543626759)) (node (lf 12550643867) (lf 4058707078566841499718) (lf 9664200720) (lf 12550643867)) (node (lf 12416589993) (lf 53332287234073) (lf 12214337590) (lf 12416589993)) (node (lf 12416622771) (lf 127558852821158) (lf 14362280022) (lf 12416622771))) (node (node (lf 43433863553039) (lf 1876181) (lf 15906611389) (lf 43433863553039)) (node (lf 87971266216078) (lf 114912858316945) (lf 10201071640) (lf 87971266216078)) (node (lf 15772115115) (lf 120410617757850) (lf 119859250413626) (lf 15772115115)) (node (lf 101717107859607) (lf 129207784521898) (lf 15704342629) (lf 101717107859607))) (node (node (lf 7674566190327676371080) (lf 5436416071) (lf 3350935) (lf 7674566190327676371080)) (node (lf 10805813393) (lf 7852466261) (lf 113260167282716) (lf 10805813393)) (node (lf 792729753094504590) (lf 6376054863) (lf 15435874368) (lf 792729753094504590)) (node (lf 101717107875993) (lf 1990771) (lf 983152) (lf 101717107875993))) (node (node (lf 1253401) (lf 13893214411) (lf 3318163) (lf 1253401)) (node (lf 88858040197222780681601030) (lf 119311441748119) (lf 100067235512366) (lf 88858040197222780681601030)) (node (lf 97318524493969) (lf 827491) (lf 119860592590926) (lf 97318524493969)) (node (lf 103366643826842) (lf 13724918087123332661300) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 4765048839) (lf 292768064666533920) (lf 8255332443) (lf 4765048839)) (node (lf 1794203) (lf 114363102478534) (lf 119856431841296) (lf 1794203)) (node (lf 15637749897) (lf 119311374647496) (lf 119858981978166) (lf 15637749897)) (node (lf 12685090997) (lf 66528037642343) (lf 128657491050586) (lf 12685090997))) (node (node (lf 13892722831) (lf 47834057990151) (lf 1007711) (lf 13892722831)) (node (lf 10335993998) (lf 114912656949392) (lf 119856968712216) (lf 10335993998)) (node (lf 12684992683) (lf 53332555816989) (lf 126456320278586) (lf 12684992683)) (node (lf 101167352037526) (lf 7584211051) (lf 16241279077) (lf 101167352037526))) (node (node (lf 117108525703317) (lf 15638012103) (lf 3162407) (lf 117108525703317)) (node (lf 319523) (lf 14295916693) (lf 15369207836) (lf 319523)) (node (lf 96218677297294) (lf 436900847076114464) (lf 983104) (lf 96218677297294)) (node (lf 1531963) (lf 4501537041969656250418) (lf 1531963) (lf 1531963))) (node (node (lf 119309428072601) (lf 129207314800843) (lf 3285391) (lf 119309428072601)) (node (lf 127005875314855) (lf 118761685926038) (lf 113261375242286) (lf 127005875314855)) (node (lf 32439284424723) (lf 1908965) (lf 128656685744206) (lf 32439284424723)) (node (lf 35738222026805) (lf 8121147495) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 1269903) (lf 614467) (lf 8255135803) (lf 1269903)) (node (lf 121508719763613) (lf 113813011087502) (lf 128652524994576) (lf 121508719763613)) (node (lf 102816082665643) (lf 4501428942933745877066) (lf 128655075131446) (lf 102816082665643)) (node (lf 16443220149) (lf 1925227) (lf 827488) (lf 16443220149))) (node (node (lf 1433743) (lf 118211393167559) (lf 974911) (lf 1433743)) (node (lf 35736342732817) (lf 133605092925651) (lf 128653061865496) (lf 35736342732817)) (node (lf 15906349229) (lf 14832853149) (lf 12483231802) (lf 15906349229)) (node (lf 35737953558569) (lf 7449960551) (lf 128658296356966) (lf 35737953558569))) (node (node (lf 47832447000599) (lf 15638143177) (lf 3178821) (lf 47832447000599)) (node (lf 1482921) (lf 9003002018649834406036) (lf 133051376877596) (lf 1482921)) (node (lf 35737416622097) (lf 106993846205060452603936802) (lf 786499) (lf 35737416622097)) (node (lf 4501284810151336165402) (lf 133605898215603) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 7969822190145161576584) (lf 14027432139) (lf 3342711) (lf 7969822190145161576584)) (node (lf 126456052383911) (lf 48934106603545) (lf 11677769774) (lf 126456052383911)) (node (lf 133603213615283) (lf 65427854647335) (lf 119861129461846) (lf 133603213615283)) (node (lf 12685107381) (lf 7986896983) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1663131) (lf 1679561) (lf 1941725) (lf 1663131)) (node (lf 10805797015) (lf 62127843434513) (lf 85772107743256) (lf 10805797015)) (node (lf 129205167038635) (lf 121510733439131) (lf 12482773050) (lf 129205167038635)) (node (lf 4353710855362368028694) (lf 130307900334283) (lf 917600) (lf 4353710855362368028694))) (node (node (lf 97316510998665) (lf 117661570236615) (lf 549504033107984446) (lf 97316510998665)) (node (lf 53328528744465) (lf 133055269994707) (lf 95667980976156) (lf 53328528744465)) (node (lf 4058562945784431853582) (lf 6510338135) (lf 14630469696) (lf 4058562945784431853582)) (node (lf 66524816023605) (lf 7449927727) (lf 15704391786) (lf 66524816023605))) (node (node (lf 14429659287) (lf 50033081294923) (lf 3342661) (lf 14429659287)) (node (lf 1876149) (lf 3468384250458863616022) (lf 786467) (lf 1876149)) (node (lf 35737416572945) (lf 128658297356515) (lf 917571) (lf 35737416572945)) (node (lf 103916399583387) (lf 1099011914909499570) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 50031738707987) (lf 15906513101) (lf 85771570872336) (lf 50031738707987)) (node (lf 11879653543) (lf 66526426882073) (lf 11677859886) (lf 11879653543)) (node (lf 133053390684339) (lf 4353927053985891008550) (lf 126458199326806) (lf 133053390684339)) (node (lf 12684992669) (lf 7986667575) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 2617368583) (lf 4228341807) (lf 545000433883217976) (lf 2617368583)) (node (lf 14698127515) (lf 3468348217263261270030) (lf 9664225296) (lf 14698127515)) (node (lf 11879653513) (lf 66526963769369) (lf 12214362166) (lf 11879653513)) (node (lf 12685058227) (lf 127558852591782) (lf 14630518874) (lf 12685058227))) (node (node (lf 43433863536647) (lf 125358554317000) (lf 134156258083004) (lf 43433863536647)) (node (lf 10738679958) (lf 114912858284177) (lf 10201096216) (lf 10738679958)) (node (lf 1053944579064430763) (lf 1810525) (lf 12483035194) (lf 1053944579064430763)) (node (lf 100617327796375) (lf 62129722712109) (lf 15705350250) (lf 100617327796375))) (node (node (lf 7674638256168252850316) (lf 5973286983) (lf 3178789) (lf 7674638256168252850316)) (node (lf 10805780625) (lf 14564368595) (lf 117658213859356) (lf 10805780625)) (node (lf 96768768688294) (lf 53332555800657) (lf 15704342592) (lf 96768768688294)) (node (lf 833265998702641304) (lf 67627817787491) (lf 16241328242) (lf 833265998702641304))) (node (node (lf 31338296188951) (lf 129207314784459) (lf 3162467) (lf 31338296188951)) (node (lf 88859811120682653817520134) (lf 119311441649815) (lf 102266258800686) (lf 88859811120682653817520134)) (node (lf 97318457409704) (lf 860261) (lf 13825212494) (lf 97318457409704)) (node (lf 103366643761306) (lf 16443662549) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 109962438246537) (lf 292768064666468384) (lf 8255332411) (lf 109962438246537)) (node (lf 14698373275) (lf 936862535504150670) (lf 9664462864) (lf 14698373275)) (node (lf 1400875) (lf 119311240331416) (lf 12214599734) (lf 1400875)) (node (lf 12416622741) (lf 66528037642313) (lf 14630649946) (lf 12416622741))) (node (node (lf 11745239183) (lf 98530627489893313900199942) (lf 1007679) (lf 11745239183)) (node (lf 1318945) (lf 1728595) (lf 10201333784) (lf 1318945)) (node (lf 15906218155) (lf 53332555702301) (lf 128655343566906) (lf 15906218155)) (node (lf 100617260679318) (lf 7584211047) (lf 16242221170) (lf 100617260679318))) (node (node (lf 116560313385109) (lf 13490512009) (lf 3211559) (lf 116560313385109)) (node (lf 811043) (lf 14832836821) (lf 126454307012636) (lf 811043)) (node (lf 1450033) (lf 436900846807679008) (lf 13825065027) (lf 1450033)) (node (lf 67624059232307) (lf 134706483716307) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 7969714099905612644488) (lf 14698537163) (lf 3309941) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 118761685827734) (lf 117659421818926) (lf 127005875364007)) (node (lf 63225878470707) (lf 1941733) (lf 13825343566) (lf 63225878470707)) (node (lf 35738222026797) (lf 8121147479) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 1400975) (lf 680003) (lf 2007277) (lf 1400975)) (node (lf 121508719730837) (lf 1712209) (lf 9664593936) (lf 121508719730837)) (node (lf 11745468587) (lf 4501428942933745877018) (lf 12214730806) (lf 11745468587)) (node (lf 1499191) (lf 67627146567755) (lf 1876064) (lf 1499191))) (node (node (lf 1695887) (lf 127007486189767) (lf 909407) (lf 1695887)) (node (lf 53328528777233) (lf 133605361361107) (lf 10201464856) (lf 53328528777233)) (node (lf 1433647) (lf 14832803997) (lf 548928) (lf 1433647)) (node (lf 35737953558553) (lf 7449960527) (lf 15435956326) (lf 35737953558553))) (node (node (lf 47832446984211) (lf 15638012041) (lf 3195205) (lf 47832446984211)) (node (lf 1876137) (lf 1761367) (lf 10469965852) (lf 1876137)) (node (lf 62126769446959) (lf 106994141352965631956762658) (lf 1876035) (lf 62126769446959)) (node (lf 4501284809600976371738) (lf 134156727894226) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 7969822190145161560200) (lf 14832738507) (lf 3187075) (lf 7969822190145161560200)) (node (lf 1384489) (lf 66526963769431) (lf 15369355310) (lf 1384489)) (node (lf 133603213631667) (lf 4353927054535982596166) (lf 14362083414) (lf 133603213631667)) (node (lf 12685107373) (lf 7986896951) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1663147) (lf 1745097) (lf 1941693) (lf 1663147)) (node (lf 10805797007) (lf 62128917192781) (lf 95667712540696) (lf 10805797007)) (node (lf 12550791339) (lf 120960977617098) (lf 12482797626) (lf 12550791339)) (node (lf 4353710854812276670486) (lf 129758144512202) (lf 16241279072) (lf 4353710854812276670486))) (node (node (lf 114910844559501) (lf 126457663258823) (lf 3162371) (lf 114910844559501)) (node (lf 53330676293657) (lf 133055538430163) (lf 100066027552796) (lf 53330676293657)) (node (lf 4058562945784431820814) (lf 6510338127) (lf 786496) (lf 4058562945784431820814)) (node (lf 66524816023593) (lf 7449731119) (lf 133056611369066) (lf 66524816023593))) (node (node (lf 118209782161559) (lf 58829979639883) (lf 3162439) (lf 118209782161559)) (node (lf 125356406571176) (lf 4353854988144777773078) (lf 1876003) (lf 125356406571176)) (node (lf 62126769446953) (lf 133056343867619) (lf 16241279043) (lf 62126769446953)) (node (lf 102816351084699) (lf 133605831098546) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1286299) (lf 14027432077) (lf 95667175669776) (lf 1286299)) (node (lf 12416524455) (lf 66526963769429) (lf 133052584837166) (lf 12416524455)) (node (lf 7852171315) (lf 128108608643239) (lf 128657222615126) (lf 7852171315)) (node (lf 4362592315) (lf 113038991888536552793096246) (lf 4362592315) (lf 4362592315))))) (node (node (node (node (lf 4764852231) (lf 4228309039) (lf 545000433077911608) (lf 4764852231)) (node (lf 120409073885339) (lf 4058707078566841499662) (lf 113259361976336) (lf 120409073885339)) (node (lf 15637815465) (lf 119311441764505) (lf 113261912113206) (lf 15637815465)) (node (lf 12148170901) (lf 127008761233574) (lf 15369715802) (lf 12148170901))) (node (node (lf 1187983) (lf 1630279) (lf 1007735) (lf 1187983)) (node (lf 10738679950) (lf 114912791199888) (lf 113259898847256) (lf 10738679950)) (node (lf 4094042157) (lf 53332555817045) (lf 12483076154) (lf 4094042157)) (node (lf 101167352135846) (lf 15906726093) (lf 917605) (lf 101167352135846))) (node (node (lf 3422740499) (lf 14027399367) (lf 3195173) (lf 3422740499)) (node (lf 88521223381137) (lf 14832804051) (lf 119857237147676) (lf 88521223381137)) (node (lf 96768768688270) (lf 436900847076180048) (lf 917568) (lf 96768768688270)) (node (lf 101717040857256) (lf 64329148555347) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 101715631349911) (lf 14698520779) (lf 3309923) (lf 101715631349911)) (node (lf 100617059377319) (lf 118211661586583) (lf 11677466670) (lf 100617059377319)) (node (lf 97318323159184) (lf 958565) (lf 15369617486) (lf 97318323159184)) (node (lf 102816283967642) (lf 16443662517) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1269901) (lf 292768064398032928) (lf 8255266907) (lf 1269901)) (node (lf 14698373275) (lf 114363102478478) (lf 15369109520) (lf 14698373275)) (node (lf 32438747504683) (lf 1794139) (lf 15369420854) (lf 32438747504683)) (node (lf 16443187381) (lf 128108608430249) (lf 133055537627226) (lf 16443187381))) (node (node (lf 13892722831) (lf 98531217785703672605851654) (lf 974959) (lf 13892722831)) (node (lf 35736342732825) (lf 63228026216531) (lf 15369175064) (lf 35736342732825)) (node (lf 12685025453) (lf 14832853205) (lf 12483166266) (lf 12685025453)) (node (lf 1515577) (lf 7584211023) (lf 983141) (lf 1515577))) (node (node (lf 116560313417877) (lf 14564335817) (lf 3326247) (lf 116560313417877)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 128653330300956) (lf 10773348927599370633250)) (node (lf 35737416622125) (lf 1859683) (lf 14362001475) (lf 35737416622125)) (node (lf 67624059232299) (lf 134706483716275) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 7969822190145161576596) (lf 15772278987) (lf 3342709) (lf 7969822190145161576596)) (node (lf 100067236446375) (lf 118211594469526) (lf 119858445107246) (lf 100067236446375)) (node (lf 102816619602099) (lf 2007269) (lf 133054732320846) (lf 102816619602099)) (node (lf 35738222026781) (lf 8121147447) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 1663119) (lf 811075) (lf 2007261) (lf 1663119)) (node (lf 8117414157133615939732) (lf 62128917192783) (lf 133050571571216) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 4501428942933745811482) (lf 133053121708086) (lf 129204361732267)) (node (lf 4353710855362368127014) (lf 4501501009324950700074) (lf 15435874400) (lf 4353710855362368127014))) (node (node (lf 13892968591) (lf 127008023060679) (lf 909375) (lf 13892968591)) (node (lf 53330676293661) (lf 133605361377491) (lf 133051108442136) (lf 53330676293661)) (node (lf 61026184060967) (lf 14832738461) (lf 13825065024) (lf 61026184060967)) (node (lf 66524816023607) (lf 7449960495) (lf 133056342933606) (lf 66524816023607))) (node (node (lf 47832446984199) (lf 8560262142083443769480) (lf 3260741) (lf 47832446984199)) (node (lf 1482925) (lf 65426915254355) (lf 12482723875) (lf 1482925)) (node (lf 62125695688721) (lf 106994141370980030466244642) (lf 15435874371) (lf 62125695688721)) (node (lf 103916399648939) (lf 134156727894194) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1269787) (lf 15906480331) (lf 3219847) (lf 1269787)) (node (lf 3825541159) (lf 53332287348761) (lf 126455514972206) (lf 3825541159)) (node (lf 102266796671155) (lf 4353927054535982596134) (lf 14362124374) (lf 102266796671155)) (node (lf 12685107357) (lf 7986798679) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 909820593553129612) (lf 1876169) (lf 1810621) (lf 909820593553129612)) (node (lf 10805764239) (lf 62128917192777) (lf 100065759117336) (lf 10805764239)) (node (lf 129205167055019) (lf 120960977617050) (lf 113262180548666) (lf 129205167055019)) (node (lf 101717107957927) (lf 129758144512170) (lf 983136) (lf 101717107957927))) (node (node (lf 114910844559497) (lf 126458200129735) (lf 3187075) (lf 114910844559497)) (node (lf 53330676293649) (lf 133055538446547) (lf 102265050841116) (lf 53330676293649)) (node (lf 97318524477583) (lf 6376087639) (lf 827456) (lf 97318524477583)) (node (lf 66524816023577) (lf 62129856913489) (lf 15704457322) (lf 66524816023577))) (node (node (lf 14429905047) (lf 120410416455883) (lf 3211591) (lf 14429905047)) (node (lf 1368103) (lf 4353854988144777674774) (lf 15704342563) (lf 1368103)) (node (lf 62126769446929) (lf 133056612303075) (lf 983107) (lf 62126769446929)) (node (lf 846779546229620890) (lf 2007157) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 12550643867) (lf 8707854109071898132620) (lf 100065222246416) (lf 12550643867)) (node (lf 11342766217) (lf 53332287332377) (lf 11677925422) (lf 11342766217)) (node (lf 7852204085) (lf 127008828350631) (lf 14362214486) (lf 7852204085)) (node (lf 4362592311) (lf 66528440164409) (lf 4362592311) (lf 4362592311))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c22e3c2b705d1 0x139a2e4c48d02ae 0x120a2e5c15702be 0x172e2e5847d02aa) (w 0xa0a2e6c3af0505 0x173e14b83af067a 0x17461d683af0ad1 0x174e06580cd06ed)) (q (w 0x9842eac24f0449 0xa3a2ebc2930522 0xba22ecc293048e 0xd3c1e68375044e) (w 0x151429c826f073a 0xfac1ba45db882a 0x16d41d884f68bbb 0xeb41dd84fa8bbf))) (q (q (w 0x54c10745df8bbe 0x178e070837a8bc3 0x16e428c84ff07f2 0x179e02d82ea8bcb) (w 0x894130839d079a 0x10541b783e50466 0xa8c06445e985e2 0x13414780a70132)) (q (w 0x17ae00a80190022 0x17b62cb838b0b3d 0x12d22f7c3050961 0x17c62e1859b060a) (w 0xe822f9c015051d 0xa3a2fac2610bd6 0x17e601885f78546 0x17be2dc85ef0b2d)))) (q (q (q (w 0x8cc11285e90be9 0x106420b841506de 0x83a2f4c3e707ca 0x6dc20145f582be) (w 0x9bc1ce45fb87d6 0xba42ffc3cd0bfb 0x17a620a82f10bd2 0xf34174824f0619)) (q (w 0xf9420a839d0516 0x180e1ac83808c03 0x89413080150741 0x175e17483090bae) (w 0x175a302c3090449 0xf9420a836f0bfe 0xe2c1f584008baf 0x8040ff84e28bff))) (q (q (w 0xfac0db84048c0f 0x104c21d46098a2a 0x18361f784048c17 0x175e2eb826f0c01) (w 0x16e428881b70c19 0x16d415084908c03 0x7fc1fc860a8c1b 0x164428c85330672)) (q (w 0x170a305c3ad0bfe 0x18041ef860b0c12 0x105c18e823907be 0xdbc119822504c2) (w 0x17962ef85e48c17 0x18042f285ff0c11 0x89c1ef860b023e 0xe741a783a10472))))) (q (q (q (q (w 0xdbc119822504c2 0x3f40d445e5882a 0x37408b80f08c03 0x18260d681a901fa) (w 0x1794304805d0bd5 0x10541d082390832 0x8cc1128261082e 0x17fc2cb45e586de)) (q (w 0xf3c2f2859b0b3e 0x894130839d079a 0x17a42eb82390466 0xf9420a83df06de) (w 0xeb421d45d787ce 0x65a2f4c3eb0bcb 0x17f22f5c1ff036e 0x37c1bb45fd882a))) (q (q (w 0xfac20181af034e 0x14241a783ad0716 0xf3c2bd838b0bf6 0x160c2bf85fd06b2) (w 0x17fa1e7c3df0bae 0xde411382ed05e2 0xe2c1f581ad01be 0xe422ebc05f075a)) (q (w 0xe0414580eb04a2 0x175c2d98239070e 0x16fc2dd83df06de 0x17ee08083908baf) (w 0xe1c1c0828b04a2 0xfbc20146098472 0xf7c2eb8513036e 0x18242d985bf0716)))) (q (q (q (w 0xf3c2dd836f0afa 0x12cc02e85128baf 0xbc418281b705d6 0xfac1c585ff0806) (w 0xf7c2eb83d10c17 0x18242d985bf0b32 0xf3c2dd836f0afa 0x182615b831c8baf)) (q (w 0xa442eac2730ba9 0x184617480170c1f 0x184411c860b0b65 0x16ec1f283df06de) (w 0xf3c2be85990b7e 0x98c112460b8bae 0x16ca30ac2330c27 0xe040fe84130bd2))) (q (q (w 0xa440f182510a5a 0x98c11280170036 0xf442c583390c2a 0xdbc2eb860b056e) (w 0x16fc2dd83e50832 0xf461e7857d0b32 0xc322ebc0170521 0x1844145824f00b6)) (q (w 0xf3411c82e905de 0xf3c2be83d106b6 0xd321e6c3e506de 0xa9411243cf817e) (w 0xf3c24983d18546 0x182e1b7828b052a 0xa8c308c3cf0925 0xdbc14a8247044a)))))) (q (q (q (q (q (w 0x124a30ac33b05ea 0xbd41e78617805e 0xa8430b46198676 0x182c30a828f0c32) (w 0x16fc17a85bb07ca 0x182e1e685990676 0x17fc2d982350c25 0x16ec1f283df06de)) (q (w 0xf342cc85bf05ea 0xa841e746138c16 0xa541528610879f 0x5c1318291044a) (w 0xf94305861306de 0x166419d85bf05ea 0x89c16c4263879a 0xa4c2ec823e8c17))) (q (q (w 0xe7400a83590c23 0x52a309c26f0742 0x38409c4615823e 0x186614a834c8c2f) (w 0x98a30dc17503c1 0x10541e682d50c26 0xf360aa820e84c7 0x184e2c6832b09a1)) (q (w 0x134230ec3df0bfd 0x2ec1a6461f83de 0x17f42a246218542 0x81427345fd84c6) (w 0xbc417a85da8c47 0xeb41c583eb0c3a 0x152c2fe83590a86 0x98c29e85450a8e)))) (q (q (q (w 0x14e42f384a284c7 0x176e17882f5060a 0x179e20784110a45 0x17f60fe81ff0a01) (w 0x18761f583ed0af5 0x18961d583b30b69 0x189e19c833b0ae5 0x18742dc83f70b05)) (q (w 0x15d419f85848c53 0xfb4276462b8c4e 0xfec28c462d89fe 0xfbc284462f87da) (w 0xa4a318c62f0b06 0xfbc288460f8c1e 0xfe42dc463387d6 0x1452319c6330a32))) (q (q (w 0xc8231ac5b501d6 0x9b414986378026 0xe1408481a68c73 0x44409d463b81d6) (w 0x8040fe84e48c7b 0xcac06084c48c7f 0xbd418285730952 0x1906056834d0696)) (q (w 0x190e2b982390b11 0x4e2322c05f0155 0x93c176464782aa 0xe2c1bc4649848e) (w 0x19361c584068c97 0x5c1d0464f87d6 0x194e07683828ca3 0x29232ac1f70a35))))) (q (q (q (q (w 0x142232bc4ed00b6 0x1966052805900b6 0x138a32dc039014d 0x7f4106465d8066) (w 0x198611c828a8cbf 0x1812331c26d0a6d 0xe42b14605860e 0xd42b1466589de)) (q (w 0x19a601a85648ccf 0x19ae19e83430ae9 0x19b629e833b0a71 0x19be2b2826d003d) (w 0x19c6276833b09e1 0x14e428481b70b05 0x19d607681ac8ce7 0x146233bc3310449))) (q (q (w 0x19e6286850905ea 0x19ee29e81b70b3d 0xfb42cf467d8a1a 0xd4053467f8aea) (w 0x51a341c0890d03 0x15e406e46858072 0x1a2622982188d0f 0x1a2e29083ed0a65)) (q (w 0x110e06784430891 0x52a224c0370295 0x9b4190468d8026 0x1a4601980a68d1f) (w 0xf5a349c08f03c9 0x1a5e1b4869586de 0xc8c34cc2e70525 0x78c00c81e08d37)))) (q (q (q (w 0x1a7e00a81e68d3b 0x23405546a1814e 0x149419d85208d47 0x1a9e08e84f08d4b) (w 0x13aa354c0350a6d 0x2aa355c0350066 0x1abe04486ad8066 0xe82358c20709cd)) (q (w 0xe405546b3823e 0x152c1f485488d6b 0x140c1f7854a8d6f 0x14341f7859e8d73) (w 0x14e41f985488d77 0x1afe1ac839e8d7b 0x6441688095009d 0xa4400b828a812b))) (q (q (w 0x14b4209858a8323 0x9b418e42d18bce 0x1b0e07683848d83 0x74362c0ed0295) (w 0xa44147823f0d8f 0x7bc26646c9806e 0x7bc29846cb8a56 0x4740a546cd89a6)) (q (w 0x139c1de85368d9f 0x13e0c3804e8da3 0x61e1b4836f07a9 0x1b4e01b811d028d) (w 0x1b561d983ad0b75 0xa4c12782730555 0xedc27d424f8522 0xeac27c46d78b76))))))) (q (q (q (q (q (q (w 0x13fa36bc6d70762 0xaaa36cc4ed05ea 0x178236dc21d0442 0xbec20246dd8872) (w 0x7460b681d08dbf 0x16c370c0c10149 0xbc36e848a8dc7 0xce42b1853b0cca)) (q (w 0x3842c44665867a 0x62c0f146dd8a16 0x5b40ce46e58306 0x15941a085848dcf) (w 0x1bae23a843c8dd3 0x1bb60678001088a 0x10f621f843d0001 0x66a21fc1b90335))) (q (q (w 0x37c0cd46ef836a 0x6d40db84b88de3 0x167419e856e8de7 0x143419e85068deb) (w 0x167c19e85708def 0xce419e85628df3 0xda41ae46e98dd2 0x5b40f3852486bb)) (q (w 0x6c1d146fb82d2 0xe8a37fc0190dfb 0x1582380c015002e 0x4f2381c5650676) (w 0x6dc107470581c2 0x1c2607081968e0f 0xf2a385c16d032d 0xcbc33b470d82da)))) (q (q (q (w 0xc8a33bc31d065f 0x19ac381470f8116 0x1c46119832e8e07 0x1c4e095812f028d) (w 0x52a38ac0fb028d 0x7a410647178032 0x1c6e01a86f68e33 0x1c7628f833d0a49)) (q (w 0xa0433483390ccd 0xce42c446678dd2 0xcf42b4471f8b2e 0xcf429b47218b2e) (w 0x19ee37c867b036e 0x1be627d81530929 0x1be2391c13502aa 0xf7c20146f98b96))) (q (q (w 0x1c9e04583208e4b 0x14ea394c1b90a95 0x1cae19c833d0cc6 0xc8a396c23305d9) (w 0x1aa4055472f856e 0x180630080f08e63 0xa3a399c2390525 0xb3411247358026)) (q (w 0x1cde01c828e859b 0xbaa39cc08b0155 0x35c0b3473b8492 0x9d613a831e8e7b) (w 0x146a0eac16903a9 0x22c398473f83c6 0x14f419e83390a76 0x1cac01a86988e83))))) (q (q (q (q (w 0x1d0429e833d0a6e 0x14f4395808b0646 0x1cae07083768d33 0x1d0618e801b063d) (w 0x4840a54743856e 0x14ec19c853c8e8b 0x9c419146998d32 0x19b634c866c8e8f)) (q (w 0x3c234cc0390525 0x18040d6474981fa 0x10161ef84048e97 0x1bac229474d87b2) (w 0x1caa375c2190002 0x9c053472b8716 0x1d461a783d68e9f 0x4f23a9c1750359))) (q (q (w 0x5d40f3475582ae 0x10c421c819c8eaf 0xcfc277475981c2 0xda41ad475b89da) (w 0x15ac19e859886b7 0x13ac19e84f08ebb 0x1d86150834c8ebf 0x22c272841309dd)) (q (w 0xadc17547638112 0x1d9e0f7865e8ecb 0x102c27c874709dd 0x10b410547478812) (w 0x1dae135828a8ed3 0x163239dc73b05dd 0x103420985c1056e 0x9d613a83228edb)))) (q (q (q (w 0xd723b7c17507b9 0xfa421d477186fe 0x1bae12d86ea8ee7 0x1dd612882470709) (w 0x10023bbc08d03c5 0xa5c143477987be 0x9741cc477b875e 0x3a408a80dc8efb)) (q (w 0xe2c18284068eff 0x1e0e11c82ee8f03 0x52a3c2c26307b1 0x6c39a47158e2a) (w 0x1e1e0df84068e6b 0xfac21d4789893a 0x1e361d3839c8f17 0xbc3c7c0c50151))) (q (q (w 0xf3e1e7847c8f23 0x6c308479389ce 0x1e5601780c5014e 0xf5a3cbc25f0bed) (w 0x314050479982ea 0x14416f40a1804e 0x1e7619583488f37 0x1d5a3cfc07d0975)) (q (w 0xc941a447a18246 0x1e9611482de8f47 0x127222dc45b0431 0x19603280ad00de) (w 0x177c037c38b0bb9 0x2aa3d3c4f709f6 0x89c3d347a9806a 0xa4a3d6c2ef0f57)))))) (q (q (q (q (q (w 0x1eb417287af806a 0xb961f283d5069e 0xb943d5c7ab05d1 0x13fc1f283d5069e) (w 0x88401782aa85cb 0xb9411f828b0526 0x6e432784fa85cb 0x13fc02f849d09c6)) (q (w 0xbbc17482f1060e 0xe2c1ba47ad89ee 0x13ec3d9c3b90f63 0x8a41f283d5069e) (w 0x1ed627f84ed07ee 0xe8c3dbc34f06e9 0x8f43d687b48f73 0xb9627b82e509d6))) (q (q (w 0xe6c3d6c3e507a9 0x5c05342e585ca 0x1eee05e83488f6b 0xd223dec295068d) (w 0x8a43d947bf816e 0xb941ac87ac8f83 0xe04137823a85cb 0x8f417447ad8746)) (q (w 0x1f1611f828a8f87 0xd1a3e3c2f1068d 0x48c0bb47c9852e 0x8923e5c38301d6) (w 0x13d417287cd874e 0x1f3e11e82ec85cb 0x1923e8c22905b1 0xb741a681af00a2)))) (q (q (q (w 0x13ac3e28295080e 0xb1427686d90fa2 0xe9c11282b30596 0x13ec27f83eb0716) (w 0x13dc17282ad09ea 0x13aa032c4f10672 0x13aa3e9c7c50fa2 0xab436c87d104de)) (q (w 0xacc27683f70672 0xb9427a8277044a 0x196278806509ee 0x1f4a3eac33b05b1) (w 0xcec13b827b0db2 0xad4276822507ee 0x13c403284ef056e 0x13dc17282ad09ea))) (q (q (w 0x119423a845280cb 0x40c0d544538432 0x1f5e07583828fa7 0x3741c1817101dd) (w 0xd643e547d98722 0x13d43e647cb81a6 0x4b41c887ac8fb7 0x182c1c347ad81a2)) (q (w 0x1f2e3e5860b8202 0xe8a3eec23b0701 0x1f6413783590f96 0x182c1c847cb86b2) (w 0xf5c3d687cb0fba 0xb24276862d0db2 0xab427a87db0566 0xce4032835905ca))))) (q (q (q (q (w 0xe042fd83868c17 0x18b436c87d48bf7 0x182c27782b709da 0x17ec11382e5055a) (w 0x13c427a806506b2 0x9bc2f983a280cb 0x182e2ef843a85cb 0xa4a22cc4590431)) (q (w 0xd3c2ee8227002a 0x19413083a1073a 0x1eb627f84f5044a 0xfac1a7877907a9) (w 0x1de627d84f70716 0xbba3e5c1230741 0x1de43d3822700b6 0x1eb43e182f1061a))) (q (q (w 0x13ec27f838b0bbe 0x2bc105430d89ee 0x1f0e13286768f5b 0x9843e282a30f25) (w 0x1de63bc87a68547 0x1b6415184eb0452 0x13b427f84fb09ee 0x13c427a87c30eb6)) (q (w 0xa8e27a8225061a 0x2b405b879f0cad 0x23c191430d85aa 0x104c03c83168eb7) (w 0x1f0e11487a68f3f 0x1eca3eac3eb0c15 0x12c16947b387d6 0x1f0e3e184f685a7)))) (q (q (q (w 0x1e5424e81bf0f01 0x13c43c984e707d6 0x1f0c27584f709f6 0xf541a784f10db2) (w 0xe723c9c4ed09fe 0x1f0e1cf8795803a 0x1643ecc0890149 0xa8c1f287928fb7)) (q (w 0xd3c27f87ab0f27 0x1eae15183e507aa 0x1eac17886050f11 0x1e4c27d84e70716) (w 0xfac151822109ea 0x1f02151c4f709fe 0x9ac387478987d6 0x1d7c278833909de))) (q (q (w 0xc941a542a38546 0x1e4e11c82e88e1f 0x1e5635f83590f29 0x2a2151c0650546) (w 0x1f0605287ab8026 0x82a3eec3f70fa1 0x89c14447df837e 0x1f8e0da820e8fc3)) (q (w 0xf821c8c36b0721 0x84411843e186ce 0xf8e1b383e28463 0x392071c0cb01c5) (w 0x84411740cb8196 0x8b6108822c81cb 0xd4a117c0cd06a9 0x3341ab4353819a)))))))) (q (q (q (q (q (q (q (w 0xd5e019874486ab 0x672313c6270c81 0xcec16f46418406 0x1bae10986ea8e8b) (w 0xdd23f2c33d0699 0xce418a4375875a 0x622080008fcf 0x33a220c445019d)) (q (w 0x115410c40cf888e 0x86622b8218888b 0xff2223c47107f9 0x11d423243fd88e6) (w 0x115e23a845c88ab 0x33a225c4750895 0x11dc22240cf88ee 0x8662358218888b))) (q (q (w 0x116222ec46308c1 0x1144227445988c6 0x62288000889f 0xd4a117c217045d) (w 0x85c1aa4353842e 0x8be1b1822e86ab 0xd521a9c36306a5 0xda41af435586c6)) (q (w 0x11461f785ea86bf 0x1e02230c33d0ef5 0xd0c3ee446387d6 0x11ae01a828e88cb) (w 0x10ea238c2270515 0x103c21d44738766 0x11de133832088eb 0x17ae1eb82c907b9)))) (q (q (q (w 0x10ea3bdc3b508e9 0x11d427c47818dae 0x1fc0f147dd8dae 0x1fae04480a68fd3) (w 0x1a723f6c00108d1 0x5a43a847ef82ea 0x1fc6208843a8ea3 0xa423f9c0790629)) (q (w 0x10ea3fac017047e 0xebc21d47f78816 0x1fee2fd84f68ff3 0xc823e8c2af0fa1) (w 0xab416c47b58f6a 0x1ffe204843a8ffb 0x13d411382290ff5 0x20060bd81a68ff7))) (q (q (w 0x1fe2401c2b10e81 0x10ea402c4ff07d2 0x22c0534807881a 0x202e136828e9013) (w 0xbaa3fcc7f909f5 0x7bc106480d855a 0x204627a80dc901f 0x8c2409c7c909f5)) (q (w 0xa1c2e78007800e 0x892118c297075e 0x8c240ac335066e 0x103c12e843b07d6) (w 0xbd4180806509f2 0xf9415982d2902f 0xa0c22f800685a7 0xc041a28445050e))))) (q (q (q (q (w 0xa0e186849c800f 0xba240cc2ad05d1 0x2f4141481b857a 0x201640284fa8507) (w 0xa5c1a5830d09cd 0xc1424e86d909f6 0x16c176430d89fe 0xc3618687c8903b)) (q (w 0x13ea141c28309cd 0xd641ce430d861a 0x96412e84f90f93 0x13a427984f7000e) (w 0x1e17a83270652 0xbb240fc14d0cbd 0xbc440b8821846e 0x13cc180844508be))) (q (q (w 0x13dc193832909d2 0x17427e84fb000e 0x10bc1f583ef09c6 0x1b64182849d0ff2) (w 0x1e186880509fe 0x5fe203817f07c1 0xc361f282b307a9 0xbb20bfc17f0801)) (q (w 0xf9c1eb444580ba 0xd32402c17108bf 0x1fe431680070506 0xd32003c4fb052e) (w 0x5c19048178db2 0x209605b84e69047 0x1fe2413c62d0ff1 0x209c3a184fd07d2)))) (q (q (q (w 0x1c27784ff064a 0x94c17448279026 0x20a615182370c06 0x13f4415c05d0ec9) (w 0x1fe41f783e909c6 0xbc436c8305093a 0x13fc00384ef104e 0x13940478746800f)) (q (w 0x9c41904747881a 0x1c2413c08f0ff3 0x1d8c190482d809e 0xe0a3b1c00704e2) (w 0x204a125c3870496 0x1b643b18813864a 0x20be14b834c8ec7 0x234053802708f9))) (q (q (w 0xa5c1a680ad017e 0x139436c84fb09ce 0x1c3b184f90822 0xf5420a87c28ec7) (w 0xc441a3483186b2 0x20c427b822905b2 0x13f421384fb052e 0x13bc20784f90816)) (q (w 0x20c621382d88623 0xd643fd821d0571 0x103c27c840b09fa 0x13bc18882ad1062) (w 0x1c27686d90ec6 0x1fec11484f68ff7 0x1c18882ad1062 0xc463b186d909da)))))) (q (q (q (q (q (w 0x1d8e0f2818502f1 0x209c27c47fb83ce 0x13f4206840909ca 0x20c61888743000e) (w 0xc14175805b0939 0x13ec14b834705e2 0xc9420684fd056e 0xd2c05686569067)) (q (w 0xc6c4098305093a 0x13f427d82970e8e 0xc44418832505aa 0x118a32bc4ff000e) (w 0x1f1c17447478372 0x1732409c297064a 0x89c047872f04b2 0xadc27d82971026))) (q (q (w 0x20c441984e50cae 0x195e188800709fe 0x5fe22c846d02fd 0xe2c1a38329064e) (w 0xd5412d84529027 0x89c14b87b30b9a 0xbc417e82e904b7 0x13dc27d82971026)) (q (w 0x13cc15188290482 0x13f427c84ef09d2 0x89413487ca88a7 0x114c15984f500ca) (w 0x13e427f84270622 0x139420584fd081e 0x1c32b84ef0826 0xf9c0b983d684d3)))) (q (q (q (w 0xe3c1d4881108a7 0xd6411b86030f86 0x1274178881c871f 0x204c17e825b060a) (w 0x9a4120838f09ee 0x13a427984fb052e 0x1394188842709fe 0x13e420584fd0826)) (q (w 0x1c32b84ef081e 0x90604181e4800f 0x8dc40d425b8246 0x8ac3754269843a) (w 0x1e00384f08457 0x13e436b84090ee5 0xe3e0ba81a68623 0x1fe2143c25d050d))) (q (q (w 0xa5c1a545cd8116 0x20406187b48caf 0x1dce07783828dd7 0x6b40d5818302f5) (w 0xbb401087e08f67 0x108c0f247b58156 0x175616285d48847 0x7823c6c2650f19)) (q (w 0x2fc1a547cb82f2 0x1f461f887d08fc3 0x78a409c2790449 0xae41ea482982ea) (w 0x20ce056820e9063 0x20d61aa84550881 0x29a238c25908e1 0x20e601788378186))))) (q (q (q (q (w 0x11c616c84710625 0xb6241dc2390701 0x5f41f1483d855e 0xa3a0bec3c90796) (w 0x102423943c98056 0x175c33043e389f2 0x1f405344738472 0xa841e4847c8baf)) (q (w 0x1fde2ef87f68793 0x11f241fc19303c5 0x2407247e18fc2 0x11c2004c2dd05b2) (w 0x11cc27540e5855e 0xac36d4471800e 0x1f1c40dc2391036 0x11c414a800709d6))) (q (q (w 0x9bc399447189e2 0x1c27584710f8f 0x102c27f83e90c16 0xd2a238c4fd09de) (w 0x1984420c2950506 0x13c400384eb04d6 0x2104172447188e2 0x13ac278847106ba)) (q (w 0x102c0724471800e 0x39600384eb07d2 0x1c27583c9068d 0x9ac39a83208793) (w 0x9ac1e484fa9083 0x13ac27e80e509de 0x3963de84ed000e 0x3921e4c7bd05c9)))) (q (q (q (w 0x13fc27884710db2 0x11c6136866081cb 0x13f4072831109fd 0x5640ae844281cb) (w 0x198612c828e8623 0x1e42151c2330545 0x94417247bd80b2 0x13d41ac86030bf6)) (q (w 0xa0c1a442e58472 0xf22421c4f10507 0x1f7400384eb06b2 0xac40543c98c5a) (w 0xd1c14a82a108fa 0x13ac42183c909de 0x39427d84f1000e 0x89c3fe87788793))) (q (q (w 0xa8423e802b0522 0x1c2758347052a 0x13b427b83eb09f6 0x13c427f83c90506) (w 0x9bc147428381ca 0x11f43bcc02b0793 0xba23fec2950542 0xa943bc42a38546)) (q (w 0x138c11c8444854b 0x11161f583ef09ee 0x171c27782e50fb9 0xc1424e84450472) (w 0x1c27582f10db2 0x89413085f69017 0x1f8427a82a50056 0xa8c15987fd09ce))))))) (q (q (q (q (q (q (w 0x8b2151c00709d6 0x10ea152c3770016 0x1c2758445888a 0x1b64182849d0bbe) (w 0x1d0a2fbc80b05e2 0x1c4627a85c70e22 0x1c44277840f0bed 0x13fc36c82a309f2)) (q (w 0x13ac27d828305e2 0x39607284f1000e 0xc2a141c2610515 0x29a110c21b0442) (w 0xc2e14982a38036 0xf2a2fbc22705bd 0x1864239471182d2 0xa541a684f08c33))) (q (q (w 0x13ac07283251082 0xfa427f47e1800e 0xb1415e47fd89fa 0x13ac30c84ec9017) (w 0x13f43fb84f1000e 0xa4a3fbc4ef0ffa 0x8e4239881b04de 0x13f4205860b05e2)) (q (w 0x1c27584ef0ffa 0x8e413485fa9037 0x13fa421c2f109ea 0x211627b83510f4e) (w 0xddc1c5881902f9 0x115c236822d0016 0x89c122868908b2 0x13a427984fb108a)))) (q (q (q (w 0x13c407283270652 0xd44178800709da 0x210c20584f70766 0x1fdc40d84f906be) (w 0x1c27584ed0ffa 0x17ea0bec4ef09fa 0x22116c38104a6 0x13a4279868908ae)) (q (w 0x91615783f3000e 0xca4122829f0699 0x5f427d8371064e 0x13c407284fd09de) (w 0x5f41f9840b0c16 0xb5436c84ef09fa 0x1eba0bec4f102fa 0x1c275823904d6))) (q (q (w 0x1e0c02f80ee848b 0x89412f87ae88b3 0x8e427a84590562 0xe1c239810104a2) (w 0x8e4122835f1076 0x91600384eb02fa 0x5f427886d90fc1 0xfcc3c0425f848a)) (q (w 0x13e4204824509da 0x5f2122c4fd04be 0x13dc1f883e30fc2 0x89212fc4fd048a) (w 0x16c324427b84f6 0x13d4420878d044a 0xf8e00384eb064a 0xd443d382270c71))))) (q (q (q (q (w 0x200c24e83e309f2 0xc9427f86d9060a 0x5f400384eb09fa 0x13c4122835d09ee) (w 0x17720bec0e504be 0xc0417a8355054a 0x13c2122c4750716 0x97e00384eb0c32)) (q (w 0xbc418284450939 0x13e436b840f04be 0x13c400384eb05ca 0x97e27f84ef02fa) (w 0x194152c26f0f91 0xd641318831043a 0x97c31687dd0726 0x13bc0be800709d6))) (q (q (w 0xd3414f817e80cb 0x115422b824484bf 0xc9c19483010d12 0xfac1c5825f07d6) (w 0x13ec03284f70bbe 0x13bc194832709fe 0x13c400384e909e6 0x1960be83c301ca)) (q (w 0x5f407283250e85 0x1d8423e424580ca 0x89413685d884bf 0x13d415a802b0f2e) (w 0x13c427d825f0d82 0x1940be80e5064a 0x91436c800709d6 0xabc16e406589e2)))) (q (q (q (w 0x916302881c82fb 0x97e23e80bf09cd 0xcac25d807d1071 0x1c27584f101ca) (w 0x13c4277806504be 0x209437584ba800f 0x3941928065000e 0x194278825f09e2)) (q (w 0x196314843a800f 0x1902072c32b062d 0x164054425f82da 0xc061a7837685cb) (w 0x2a218bc433080d 0xbdc27643e3805e 0x115602080c8888b 0x12f422cc0270bad))) (q (q (w 0x2b405f80b708fe 0x12f43ce850a88db 0x37223ac07d0116 0x51c389818501f6) (w 0x4740f281e70296 0x1452279c6070bfa 0x141c1a685dd852e 0xc94190826d0c17)) (q (w 0x107c0f2462d88ea 0x18b631683488c73 0x190619581f70979 0x143c100865d09e5) (w 0x1b06207851289e7 0x48c0f286410691 0x103c20985130a02 0x18b428584f30876)))))) (q (q (q (q (q (w 0x1a6c055447588ea 0x142404584f384da 0x1bdc19c833b0a16 0x1e8c190462d8e36) (w 0x144c1da85068c83 0x1902375c27104da 0x141a375c6eb0116 0x1d0e32e8035077a)) (q (w 0x14523c0c3af0a29 0x141c13785130756 0xeb428a47978f02 0x1d1428482390a22) (w 0x1443cb8293044e 0x1e5e3c085070156 0x1e5c03e879d0979 0x11d43a186eb0a16))) (q (q (w 0x186431944758c5a 0x186623a862d0c62 0x20ba375c11d03c9 0x1e5e30c85070c5a) (w 0x182e31686190c15 0x1cd42eec5dd0a0d 0x142c195834b052a 0x18b403e808b097a)) (q (w 0x18bc33c84748c33 0x4ea23ac46d05aa 0x11d428647a7821a 0x6fc28c44758a06) (w 0x1f8602d849e8fbb 0x1e5c17883050f6a 0x142423685190a2a 0x4c38d874308ea)))) (q (q (q (w 0x143401a85070532 0x11b6281802708fe 0x79a23ac32b0695 0x1efc281471b823e) (w 0x19e418287e08e87 0xcac3a187978a32 0x142c03e84bd0c5a 0xd641d1462d8116)) (q (w 0x18b6316850c8e87 0x2a405686190a19 0xd3230cc46d0c5a 0x79a316c2f70676) (w 0x1e5c30547e18246 0x11b405380ad0156 0x11b628186190a1a 0x1102305c1550419))) (q (q (w 0x51a0a7c14f02a2 0xcac3df47978062 0x1ff61f888068fef 0x79a2fcc2610bf1) (w 0x20660f28803830a 0x110a40dc50f01b9 0xcac3f3481d837a 0xb3c16283d48fcf)) (q (w 0x20c60fb81e4904b 0x7923c0c7810a0d 0xd741d14841823e 0x21161ac88249087) (w 0x211e38a80f30295 0xe0a424c37f0295 0x3a40a2484b81d2 0x1e9e3d381e6909b))))) (q (q (q (q (w 0xe5a0bec3f302f9 0xcbc18f43978222 0x21461a78398909f 0xe62378c6f1070d) (w 0x1d9c33648538222 0x1ba242ac0ad029a 0x6d410548578116 0xac442748598872)) (q (w 0x216e0f788588563 0x19b442ec1b50331 0x14442fc4310872 0x16c256805f0dee) (w 0x1c0c01988570156 0x218e20b831e90c3 0x5b42ce82b707b2 0x17c37b886102d2))) (q (q (w 0xcc42b80ab0dd2 0x216433648618e06 0x219e0f281e910cb 0x12b443085250d4e) (w 0x17c02d80ad0dee 0x1c0c42b80ab014e 0xaaa430c033026a 0x19bc39b85d904fa)) (q (w 0x4d406286a704da 0x219213ec08d0502 0x149413e84ad015a 0x79a13ec03310c2) (w 0x21960a5866f834a 0x2ac13e846d0d4e 0x14940198135011a 0x143442c84ac84fb)))) (q (q (q (w 0x2166056805f00b6 0x2164434c0890155 0x1494019827d0c56 0x21a4292427d8cda) (w 0x26c35381e490b3 0x1494019813510b2 0x149213ec27d03d2 0xcc13e88598fd6)) (q (w 0xc84163881284fb 0x21ae12388138646 0x9b404586990e6e 0x5da430c8610b2a) (w 0x21b61ee83d50312 0x9f400c8855028d 0x132401980ab0152 0x21be1a8837a84fb))) (q (q (w 0xcc055807d04f9 0xa442ea82ec84fb 0x2b43f1866c8bab 0x52c0a68019014e) (w 0x16c25684390292 0x2184315805f0a1a 0x19b2438c03304fa 0x14421884390dde)) (q (w 0x17c286805b095a 0x37c13e88610c56 0x8e4423427d90e2 0x29c00d80190d32) (w 0x218640486e88ddf 0xbbc17582490479 0x21ce15b83dc90e3 0xadc1ea818907b9))))))))) (q (q (q (q (q (q (q (q (w 0x6240bb83dc8313 0x4743fd4189856e 0x10c421c885c90eb 0x16c42f84a690bb) (w 0x52c00c80ab00a2 0x9f419d833d0ac2 0x21de37a816d0066 0x21dc28f808d10e9)) (q (w 0x654374827d067a 0x5c00e814a90ef 0x158437488770e5e 0x21de13e833b067a) (w 0x10c421c867b0335 0x2ac028887701be 0x191243bc8570066 0x1bdc42b88798066))) (q (q (w 0xcec19e856110ee 0x3b40d5487784fa 0x204e2bc881290f7 0xe405582e70645) (w 0x91c409826d0d32 0xcec13686990e6e 0x91e045887704fa 0x131c04488550a45)) (q (w 0x9f419c824700fa 0x2a40558019028e 0x211a409c8770072 0xa441478239003a) (w 0x12ac21c87e290ab 0x204c02f850b00b6 0xcec19c82470ae6 0x534056866d04fa)))) (q (q (q (w 0xf74373858e90fb 0x3cc1ad80d302ee 0x7434c823905ce 0x51c29180df0242) (w 0x10e443e86d30292 0x142c02880390862 0xcec2b9881300be 0x21dc13e8339048e)) (q (w 0x15cc409805f0dde 0xce443b8039048e 0xc2a079c27d0676 0x4040774247806a) (w 0x1f8a13ec381070e 0x199c054430b817a 0x6d4255805b0703 0x216c26346d38c56))) (q (q (w 0x224255807d0a46 0x199405480a700b6 0x1b9e05e84aa8ccb 0x1b4c1c0805b0cca) (w 0xe02332c5850c56 0x19b21c0c62b00be 0xe061c0850b0cca 0x1f426480af10b5)) (q (w 0x16c02f84ad0a1a 0x199c05480a710b2 0x19b41c083390c56 0x199605987668703) (w 0x22c1408669014d 0x1bec42e46678702 0x5c00a872f0dea 0x17c02d86f7095a))))) (q (q (q (q (w 0x218442b80a500a2 0x14f41c086670e06 0x5b40f3851e8ccf 0x215c05246d382d2) (w 0x1bd4369885e8ddf 0x129c00b80150e5e 0x14402f805b08da 0xe042b088570dde)) (q (w 0x199e333833d0676 0x83a369c239070d 0x18f42be46ef8ce6 0xd433346fb84d6) (w 0xa4c435828e8ccf 0x199c40483809027 0x199e11b82248703 0x6a242cc23904f9))) (q (q (w 0x3c406980fd02f6 0x7bc336485b8f66 0x10e42c5811103a6 0xce427780770856) (w 0xe2c2c8485d81e6 0xe8c1a7858d06ea 0xa4c113864310ba 0x6c00c82d50862)) (q (w 0xce4291807d098e 0x1d2a321c0890116 0x1dc215843903aa 0x1494278811106e2) (w 0xe0404d80890c86 0x55429e41d581e6 0x143242ec0f309e2 0x10e408881d50c2e)))) (q (q (q (w 0x22429284f1086a 0x190c2cd885d01e6 0x167c1c5837483ab 0xa4c11383a3069e) (w 0x6421881d50b32 0x1c7c321859b0036 0x756045801b0e66 0xaaa1bac1550fc5)) (q (w 0x1914236427984f2 0x9b434d464383aa 0xdd4336469b83aa 0x190c1c080ad0872) (w 0x12b419c84aa8c87 0x13c419c84ee8e3f 0x3cc34d871f0c86 0x10e41ba464380b6))) (q (q (w 0x75432180aa8d37 0xdac41d85a08c87 0x2b4433471f86d2 0x1ccc2ea87828fc7) (w 0xce42c645d58472 0x3841bc485f8b36 0x219e1a8837690c3 0x754279864310bd)) (q (w 0x159c19e859483ab 0x2b421c880e89e7 0x215c05546438702 0x21440c4485783aa) (w 0x96402f842b086a 0x3cc3af81110396 0x26c19182710eba 0x75437488570702)))))) (q (q (q (q (q (w 0x129c19e84ac8ebb 0x217e33d819890a3 0x10e43ae86f502da 0x17c37b80510862) (w 0x1c723aec1d510ae 0xc8c00e875d0fc6 0x1bdc1c0809b0dd2 0x215c02d885100be)) (q (w 0x9f4390475d83aa 0x794091835f0eb2 0x1d7c0b48179030a 0xe0404d805101e6) (w 0x215c173805f0dee 0x754374875d056e 0x7420f83208eb3 0x26c3ac81e703c6))) (q (q (w 0x75437488570702 0x10c421c885e8eb3 0x1d6438e816d00a2 0x17c37b82b70dea) (w 0x754374875d10ae 0x10e433d819683ab 0x1d7c39080e10862 0x3cc42d86f702da)) (q (w 0x27c43882b70dea 0x1c7437481d50702 0x5431c8320832f 0x7541c0809d002e) (w 0x3220cbc1970dd2 0xcc41998237048a 0x9c0cb84f3065e 0x1ba41c0809d0642)))) (q (q (q (w 0x75401a81d5002e 0x65c0798670832f 0x10d421c86fa81e7 0x204199832083ab) (w 0xcc433284c48663 0x1c0c352866d03aa 0x55c19d81970c56 0x204c38141d581e6)) (q (w 0x65c315808d0af2 0x18ac279c70304da 0xd419d81d5032e 0x190a0eac1970e06) (w 0x1e9a321c0f302aa 0xc8416382bb02ea 0x1a6c284826d0eb6 0x5543218521011a))) (q (q (w 0x30c33684a9098a 0x10e40ea8489018a 0x1c0c1c080ad086a 0xcec07981970c56) (w 0x10d6136881283ab 0x1d6c15d82c70641 0x13ca332c26d0c87 0x18ac0ea80210676)) (q (w 0x55433641d5832e 0xe04056865e89e7 0x9b419846718cda 0x19b433881ef098a) (w 0xcec27981d50d4a 0x3cc0cb862b0e06 0x83c0df859e81e7 0x21741c080ad0872))))) (q (q (q (q (w 0x132406084ad01e6 0x756079838103de 0x19b2279c0df0271 0x217432f41d583aa) (w 0x7541c080ad01e6 0xb1c15d41d58cda 0x65c33586688577 0x23421a438181e6)) (q (w 0xe0407985950e06 0x65c31581d50d4a 0x15fc19d859a81e7 0x165a079c0f3032e) (w 0xad4427419781c2 0x8405541d5844a 0xe06029843e8677 0xe8a21fc1530419))) (q (q (w 0x140a13bc39f04ee 0x1432303c6070d62 0x16b406e4197832e 0x197e29480dc8c57) (w 0x51a334c08d03cd 0x2240f2466b8026 0x19c633581e48cdb 0x52a33dc54101b9)) (q (w 0x1a9608e869b8066 0x80c0c1818b0e7d 0x71a358c503038e 0x1ba607e8183033e) (w 0x139c04482050a35 0x22428d46f581da 0x1bd637a85030406 0x146a37bc2990695)))) (q (q (q (w 0x92c11d46fb8c46 0x1c7601986068e07 0x67c390c08903cd 0x1d661ac83868e7f) (w 0x1d762a182290a71 0x140a3afc3590705 0x146c33d82030382 0x47c08b81030f4f)) (q (w 0xc023f1c14b0292 0x4c42a3839f0716 0x47c08b87a6909f 0x21460c581e08f4f) (w 0x80c28d86e9038e 0x1f8c07e87a70a06 0x152c427854290af 0x215c0e080ed0cf6))) (q (q (w 0x37c07e87a7028e 0x1e9e21b84330fc6 0x1f8e08180fd0289 0x3923d3c0330f4d) (w 0x13041d0853d04b2 0x1dc046807f0a76 0x46c1d481f503ca 0x7040e1851b0cf6)) (q (w 0x1e9c2738607040a 0x19b2072c439085a 0x19ec08c87a783ea 0x219a427c1c10386) (w 0x215e1c584370866 0x215c2a4872507ad 0x3b42a1835b0716 0x6bc21981ad01be))))))) (q (q (q (q (q (q (w 0x152c02c80e50a8a 0x3962a3820509ce 0x67c01987170d59 0x814273805901ca) (w 0x1f2a072c84f0a36 0x3f40e3420583ea 0x1ac2427c6cf038f 0x1c7442780d30112)) (q (w 0x140c101851b0c0e 0xea41cf40e581ca 0x79208bc1170d63 0x205a089c1130e26) (w 0x10e421b87b50872 0x13ac2788299015a 0x294062847d006a 0xcac19084ee902f))) (q (q (w 0x1ac40b484f864a 0x1ab40728201014a 0x197405348178156 0x80440b805900ce) (w 0x2142033c0e503fe 0x1864033465d8306 0x50a30cc0e503fe 0x15b240bc10301fa)) (q (w 0x1492428c2990542 0x11d429148578112 0x2fc03e808b097e 0x10e429784810542) (w 0x215c0f0885b83fa 0x52c3898161033e 0x19c07281fd028e 0x18fa389c0330c32)))) (q (q (q (w 0x1c4c07280670112 0x1c4c044865e8e27 0x70403380e503fa 0x19c00c86190386) (w 0x18fc37a874a80cf 0x10b43f340e580be 0x130429d853d0c33 0xab4045807d00ee)) (q (w 0x67c07280ed10e2 0x186425f46f580be 0xab403e807710ae 0x67c07280ed10e2) (w 0x1bd40fe852300be 0x115433546198116 0x19c07286190e6a 0x4c054807d0032))) (q (q (w 0x126a072c19f00be 0x1bea30cc4d5060a 0x3940a586f58c7e 0x39643c80130032) (w 0x1bd237dc46309f5 0x1bec27840e581ca 0x1bee27f849d09ee 0x140a389c4630a5d)) (q (w 0x17f62fe851b0406 0x1f9e292832b097d 0x17f2310c3050c41 0xcc3f580e581ca) (w 0x60c0c581de8bfb 0x26c08e8817038a 0x17f4072806700be 0x39401988690066))))) (q (q (q (q (w 0x77e04e81e4838b 0x17f633d82011021 0x714303873f01c9 0x19c0fb80c88e7f) (w 0x76405580a5004e 0x181c02f81ad01ca 0x39439f81df038a 0x714303805f0fb2)) (q (w 0x22432241df81ca 0x181c07281df0e7f 0x5439f41df838a 0x215e00a80aa9023) (w 0x20440ef485d80be 0x39607281c50c0e 0x29c0e2c01503c9 0x8c14441df8112))) (q (q (w 0x1fae38e87ea9023 0x217e33d81ff1035 0x219e25e81ff0981 0x21a608e8029028d) (w 0x7840f3812f0cd5 0xa9c10d82a8825f 0x1f8c00a8148854f 0xd32154c10301fa)) (q (w 0xd04143442b8856 0x1fce20987f2850f 0x180a3ddc0f30f75 0xa3a129c2530492) (w 0x1b64278486b84d6 0x14cc17d84a08db3 0x946128839090ef 0x12b243ec20308d9)))) (q (q (q (w 0x167a43fc2f505f6 0x220643f84b905ee 0x160c2ba83050951 0xcac3f948839102) (w 0x12dc17b859c8fe7 0x221e00a8144910b 0x128c29e83050a95 0x1643e0488983fa)) (q (w 0x223601980a89117 0x13c16585db0a95 0x14e417a854a809f 0x3410d824d048a) (w 0x150429e804f00e2 0x39c44680c50182 0x11b402c81ab0352 0x1bd403381fd05e2))) (q (q (w 0x360e582031112 0x522027c03710a9 0x4040a44203910e 0x8a43a2421b820e) (w 0x14240ff8538848b 0x18f61db863c8bb7 0x21560f780b70419 0xb4a443c33f02f9)) (q (w 0xd043e842d3860e 0x20f61f9883c8fa3 0xe5a444c33d105d 0x7fc1ba43978822) (w 0x8c619e823086eb 0xa1a447c2010275 0xd0c16c4891876a 0xc2e0ff830a9127)))))) (q (q (q (q (q (w 0x1bc244ac2010799 0xce41a446f187de 0xb4e19a82d2912f 0x195a19fc33f1079) (w 0xedc1cb433d867a 0x195e19c87f6872f 0x1dea3bec3b50ef9 0x2f43ef43418682)) (q (w 0x1f7e1f987fe8ef7 0xc7a037c3ad00dd 0x8ec30147f7864a 0x180e13588128477) (w 0x51a3ffc00b01c5 0x2266019883d8242 0x10cc114879b0155 0x3b42a1800d0872))) (q (q (w 0x52400c86450a72 0x1bd4019887d028e 0x224a3cdc1fd0396 0x6140d4489b8452) (w 0x5c408a867a913b 0x72c01986f4822b 0x228600c80aa913f 0x228402f801d0c21)) (q (w 0x7f43cd85371143 0x227c0a480ed028e 0x1e6e0e586f510fa 0x130244fc0190cd5) (w 0x92c1c848a38162 0x10cc3d248a58706 0x10cc12248a78872 0xc5e00683169153)))) (q (q (q (w 0x11da455c0330bad 0xd720eac1d5065e 0x342ff43d387a6 0x17fe02c80a488ef) (w 0x188a071c44d01c5 0x1e7429d444d83fa 0x2b406184c104da 0xb400684390546)) (q (w 0x1cdc0fe844d0a6e 0x11340fe84830a6e 0xa8e14a82a1052e 0xa8e15181fd0a79) (w 0x188e246829b0ac9 0x14f2153c2a704ad 0x16c406e473788c6 0xe1e38183868f3b))) (q (q (w 0x1842381c1fd0a95 0x221c2ba48ad84de 0xd3429e48af8b0a 0x6ac09f80a9015a) (w 0x21f40fe800d0872 0x4fe151844d0f36 0xe2c0d680ed0a85 0x40c0e483170306)) (q (w 0x7f409f81af00ce 0x1c0c226879b10fa 0xa8e1138744827f 0xe2c2a186c30a7a) (w 0x10cc0d783170712 0x11343818051001a 0x21f409f805f0a72 0xd7c452431783fa))))) (q (q (q (q (w 0x17dc3614115822a 0x10e42198115020e 0x14e4028879b001a 0x52c18b81a700be) (w 0x21f409f83570066 0x14da08ac1fd089a 0x4542a188a10f4a 0x3421c84330296)) (q (w 0x14e4226803300a2 0x7f443e813f00be 0xd3c1ed8548822b 0xb741bb82ad078e) (w 0x150c23b838b07be 0x45406f80ed034a 0x10e421b84330a72 0x1c0c22681fd001a))) (q (q (w 0x21f409f805f00a2 0x340fe8546801b 0x45607281a8801b 0x229a09fc05d0351) (w 0xda406e41fd85f6 0xf1e0b780dc862f 0x19c21edc01b03c9 0xadc1ea4439823e)) (q (w 0x21e0438320889b 0x79222dc31108b5 0x92416644778026 0x221a166c2eb05de) (w 0x4c36245f785f6 0x1e6e38086148e07 0x38a37ec6fd03c9 0x41c45240cf819e)))) (q (q (q (w 0x1e9607681a681c7 0xf1a3fbc2ad0fed 0x21f60d481ab01d6 0xc5a450c05f10f5) (w 0x78a32ec65d0fc6 0x20fc3cc48b183e6 0x6400e872e907f 0x22d625780dc9167)) (q (w 0x141a45bc5a501b9 0x74a45cc56901c2 0xedc2d941d3801a 0x3427248bb8776) (w 0x3431e48bd800e 0x74620681d0917f 0x14b2460c0230add 0xde2461c40d0812))) (q (q (w 0x1c2a1bcc0e107f2 0x165406e470b801a 0x231e2d080dc918b 0x232628c80e10b71) (w 0xadc13a82cd063d 0xe8420d831c84eb 0xb3615b88b304e2 0x104c2c2840d0b3a)) (q (w 0xe82465c4110b32 0xc74191841b0032 0x106c19048cd84e2 0x9c400a80130742) (w 0x106c3db839c919f 0x166c2f684270852 0x22b42b2822904e2 0x16642098585119e)))))))) (q (q (q (q (q (q (q (w 0x232c2ba83710822 0xc8400c87b88f6f 0x22b42b282290f6e 0x232c2ba8271119e) (w 0x16142cc859b0bda 0x10a41b884130822 0xf4c0f347b7884e 0x1d6c04781230746)) (q (w 0x5a438486a687a7 0xf5c0f2850d0cfa 0x167420b841f0f32 0xf4c2cc835b0812) (w 0x10b41b8808f0642 0x105e3db8525084e 0xe84353c41d0cd9 0x103c2cc87098246))) (q (q (w 0x1edc29284170b0a 0x44c07d88c4882f 0x7940c281470296 0x19f4104475b83ce) (w 0x16623dcc53d085a 0x16741ae84090f86 0x166c0aa87b89197 0x107429e88cb02ea)) (q (w 0x79c0f4875b09e2 0x6c00b801d03ca 0x1edc2928371082e 0x100c1e28376882f) (w 0x1d421e2c4270852 0x100c228837707be 0x1d6e0b484508ea3 0xe02358c11b0d61)))) (q (q (q (w 0x5ac0ce47b781c2 0x1ee6006843a82d7 0x151a465c0f30875 0x592391c7230b96) (w 0x4160228043020a 0xa220b2c17507b1 0x822468c2290772 0x234e21981eb0376)) (q (w 0x235607988830699 0x9c05448d78aea 0xe8a46dc05911b3 0x2fc10648dd84e2) (w 0x131403e865891bf 0x83405680b70cb3 0x220c10481b711c3 0x12a2471c5830aea))) (q (q (w 0x101c0db81bf11c2 0xe2c1b8862911c6 0x23862ba85830afe 0x1314471c02d0bad) (w 0x2b405f80b70912 0x10340f6883491cb 0x148408f86fc906b 0x83c0de81bb106a)) (q (w 0xd3c26c857711ca 0x232c0f485750afa 0x15fc1d6858311c2 0x122237ec3710c52) (w 0x15d4470c0bf11b6 0x19cc0df80ad0952 0x239e2c18209041a 0xeb41b886291195))))) (q (q (q (q (w 0x2b447048e98afe 0x11c00187ec91c3 0x4f4228819b06aa 0x238428480e1078a) (w 0x15d410780bd0952 0xdc431484d90a9e 0x160c2bf838b075a 0xe47486fd09da)) (q (w 0x160420588270ae5 0x1f0c20d84150f32 0x6ec41a80478a42 0x239c00181bd0ce6) (w 0xd3c26c857711d2 0x19c2001c57d0b06 0xf1608f839f083a 0x6ec37ec1eb0415))) (q (q (w 0x10341aa84690886 0x15d447283c50a42 0x5640ae84ed11d2 0x15dc001814d02aa) (w 0x15f42c1834f09b2 0xdc403240038afe 0xe001853880cb 0x13b408f86a7073d)) (q (w 0x3429085390402 0xe1a7857d0006 0xf84237c31108dd 0x101c20182fd0302) (w 0xecc03246a78416 0x77a032c0f30006 0x83c0f483b3815a 0x106434e47ed8412)))) (q (q (q (w 0x19cc41ac79902ea 0x13b447286a691c3 0x148447087ed02aa 0x15d429c80650822) (w 0xd3c26c85770716 0x16042c183710c52 0x1482032c00306a2 0x1fc3a748e98fda)) (q (w 0x2b405b88eb898a 0x1942bf48ed8416 0x78c04682b880cb 0x1dbc2f588ef8832) (w 0x14842ed879902ea 0xd442c08065001a 0x19c2001c34f0006 0x43c09c4065823a))) (q (q (w 0x2dc475848886a3 0x80a475c0ad017e 0x196425448f181da 0x194c07680e28cb3) (w 0x1406540e391e2 0x18c2002c1390276 0xd3c07140cb81c6 0x83a479c0030af6)) (q (w 0x23d6339857511ca 0x1bf418848f791e6 0x15dc1a9846911ee 0x23942bf800309b2) (w 0xc4647986730aea 0x3cc18883ab0fe1 0x110a188c5210afe 0x6dc0de8005021e)))))) (q (q (q (q (q (w 0x13642bb82090376 0xec40aa85210b06 0x113c2bf831109da 0x43e001835308d2) (w 0x232c06f81cf0271 0x7ac22180f5114a 0xd4c234810f03da 0x15ec1a784d90aee)) (q (w 0xec40aa85210006 0x1fc42bf831109da 0x148418884ed0762 0x1bba087c57f01e6) (w 0xc2bd834f01c6 0x43a188c57511d6 0x23742b944438fda 0x1604002840b021a))) (q (q (w 0x110c47081b7037a 0x160c079834f0876 0xc1a98469089e 0x15f418884ed0762) (w 0x13b2188c57f021e 0xc440a68155078a 0x43c2bf834f0afa 0x160447087ec8623)) (q (w 0x3cc1a7843b0812 0x15fc18883ab021e 0x1dfc3cb856086a7 0xe241c683830462) (w 0xc2bd834f0af2 0x1a9c2c1857f0aea 0x8bc229846708ba 0x10ec20483950b02)))) (q (q (q (w 0x160c07984d90aee 0xc441d5857511d6 0x19cc0af8489029a 0xd4c0aa84ed01c6) (w 0xc2bd810f0afe 0x2f432c410f869e 0x2072118c0ad016e 0x8341e681ed03d6)) (q (w 0x13642bb852102aa 0x15fc31888f309da 0xc1f4822f08d2 0x160c08783ef0462) (w 0x2384107422f8aea 0x13b40aa8231045e 0xfbc1f488f30b02 0x15fc2c1810f0c62))) (q (q (w 0x2292087c34f0aea 0x14e210dc3830436 0x38c276410f821e 0xd3c29c85db0402) (w 0xe08780030af6 0x12a2087c11d025d 0x8be0d5812f80b2 0xddc0d781bf01be)) (q (w 0xe2c3148003041e 0xeb42ba88e50b06 0x23d429c80e30af6 0x239c29c43118a72) (w 0x6bc0df822e86a7 0x73c09c80df079a 0x65411885830762 0x11e27680470aea))))) (q (q (q (q (w 0x15ec117c24b0449 0xf5406f80e1056a 0x10542b9858108a2 0x104c20681cd074e) (w 0x13b42bc85210f86 0x142433987ed0b06 0x14e421d8353008e 0x3cc18884ed0762)) (q (w 0x83c0df812e808f 0x3ac1c181090356 0x10541eb81710d0e 0x18a431887950752) (w 0x16042ba83ef0462 0x15f4023858307d2 0xad447740478a72 0x15cc3cc876f02ea))) (q (q (w 0x102420785210b02 0x112c002412f8822 0x37c45280f50882 0xe5c4698139074a) (w 0x3d61f583b10222 0x160407a88350a41 0x4bc21d862907d2 0xc26c8577032a)) (q (w 0x160c07984ed0762 0x4be20888e881eb 0x10ea1a9c72b0af5 0x3d43398631025e) (w 0xc4427683b10a72 0x1852023c04701e6 0x48422440f5806e 0x1584188c0ed025f)))) (q (q (q (w 0x15f41d683af0af6 0xa5c3b58560871b 0x7b40674395852a 0x83c10681bb037a) (w 0xe2c3d883770016 0x10342c083590af6 0x239400184d90aee 0xf1c0f0400b89da)) (q (w 0x1b0c20e83a9020e 0xa2412c82270d66 0x842b0829708c2 0x3b436280f5028a) (w 0x47c2ba80f30af2 0x37c32e838e819f 0xe2c30d837703ea 0x47c067857b06ba))) (q (q (w 0x160c21d800b0a42 0x6541c680f30aea 0x2e276857d0006 0xa8414880310911) (w 0x7a410440cf852a 0x2c47a84ec81eb 0xd4a005c539008e 0x48c34941bd86b2)) (q (w 0x15cc10681e903db 0x1604206840b0a42 0x15d40ca82310afa 0x6bc02c81aa86a7) (w 0x15cc1ca88d7041e 0x15d40ca82310826 0x6bc44a438d844e 0x37c1c68521071e))))))) (q (q (q (q (q (q (w 0x15ec1c587b106ee 0x654118835306b2 0x160c2ba857d0006 0xd4e1d880f30876) (w 0x6f42c0840d11d1 0x10ec1a985090ce6 0x2c1d880f30b06 0x15f402385390006)) (q (w 0x6f60f4869c8017 0xd642c04353841a 0xe362c1862907d2 0x2e023857d0016) (w 0x5d42ba88eb06a5 0xd7c208852106a7 0x3cc21d80470726 0x1bbc29c800b0756))) (q (q (w 0x10ec208852111d6 0xeac29c80f30aea 0xffc1a643958016 0x160c1f78231041e) (w 0x1b22118c4310aea 0x158414a80cf046a 0x8433040cf852e 0x13b4088863d0732)) (q (w 0x18c414b8561019e 0x148411882950aea 0x33e21383ab0006 0xe5406783530c61) (w 0x2c1c9835f06b6 0x20f2005c0470a72 0x5341d785610062 0x554276815f0912)))) (q (q (q (w 0x11e2be85390016 0xdda067c02d014d 0x112c1c587b10ffe 0x20f20ddc1bb0882) (w 0x13b42be82318e02 0x2c0a6853902aa 0x3cc02387fc86a7 0x6ec1c586a686ef)) (q (w 0x5660ae815502b2 0xddc0ac81b70d4d 0x16020acc57b0716 0xd4c0ac8359100e) (w 0x15f400184d90aee 0x239407980470b06 0x2c0aa84ed0aea 0x19cc47640038a72))) (q (q (w 0x7d40f9868701ce 0x47c338814503d2 0x5342ba80030a42 0x57c244815509da) (w 0xe2be85390016 0x18c4314838d01c5 0x554276857d0006 0x232a001c5390016)) (q (w 0xc20880478756 0x564434852082b3 0x12240aa84ed029a 0x56629c800b02be) (w 0x2c0aa80cb09d9 0x56431481590a72 0xd6c47886308197 0x554276814d0196))))) (q (q (q (q (w 0xc1c985390016 0xd641c3400382b2 0x32e13883d28017 0xd5a001c0030afd) (w 0x474390415981da 0x13b4006852102bb 0x6ee00185390402 0x14e4100811d09d9)) (q (w 0xd4e001800d0a42 0xf1a1bbc0e70d35 0x6ec1a983770f4e 0x14e42ed820109da) (w 0xc00685210af2 0x6ee006820a8007 0x1ad21a9c2610741 0x17ac15c437780ee))) (q (q (w 0x37c228438d87ba 0xe5e14e845a872b 0xa3a0e8c00d03a1 0x1c2a13cc5d904f2) (w 0x114209bc137085e 0xf94117439981c2 0x64409422f86b2 0x111a1d2c3a30e02)) (q (w 0x4c41d042198432 0x343fe43c58252 0xf761f4858087a7 0x1f5a20ac4110f71) (w 0xd6440244318212 0x8be1d3822e8887 0x100c20382c307c1 0xf8617888888587)))) (q (q (q (w 0x1792223c3250679 0x62c0d34449801a 0x39c400444b830a 0x1176011888e88b7) (w 0x119e31286d50b65 0x12f226cc1b70415 0xfcc2e24575836e 0x474120457787da)) (q (w 0x17ae02888868bb7 0x1c5231ec3b70fbd 0x8a42f14659806e 0xed41d5856c8bc7) (w 0x121c14b84948cbb 0xfdc288466190a2 0x1f7424f451187f6 0x1ca4251449f8de6))) (q (q (w 0x80424e46738de6 0xe9c1a9449d8946 0x102c20785bc86a7 0x7d40f988c48d37) (w 0x1b261dd87048d4f 0xf3236ac32b112d 0x61c2d643cd836e 0x1bce20785988ddf)) (q (w 0x1bf62b584090add 0x1172382c6610699 0xec42b6445d82a6 0x6dc23f470b877a) (w 0x82c0a9847f8932 0x9c41d04729841a 0x14dc01184828e57 0x1dfe20485a48ed7)))))) (q (q (q (q (w 0x13c23cac20b0cf5 0x13da3cbc53d0402 0x13bc27584fd0fa2 0x1ec611488608f4f) (w 0x20023ebc7670985 0xd9420047dd81d6 0x6bc0d5436586ce 0x4f410780df06cf)) (q (w 0x12f41f784d48803 0x162c204858e8fbf 0xf1c458458b8d36 0xd6436b47ed81ba) (w 0x7e404b47f18bbe 0x2fc23d40498092 0xf742c14097816e 0x13cc0d543dd8aee))) (q (q (w 0x6dc17a840689e7 0x16ec207858c880f 0x178e1fd85e28b07 0x13523fec20111bd) (w 0x6dc2b845758aea 0x6dc3ce47ff8a0e 0x15d410448019036 0x15ec1fc8508900f)) (q (w 0xcac19e45098a22 0x15ee05086f88a23 0x7e60fd81f90cbd 0x2820fdc2010419) (w 0x2dc26146f980fa 0x207607f80f09037 0x14ea35cc6b90875 0xcac2604851910e)))) (q (q (q (w 0x21a6206851a90c3 0x22da447c12901b9 0x16f2469c65f0822 0x235e46185310822) (w 0x237628f84110ad5 0x237e29981110b7d 0x23862c883ef0a15 0x239629984110b7d)) (q (w 0x239e2df840f0b21 0xee01f803b04fd 0xfe28084110a25 0x4fe02e882d027d) (w 0x9fe28083ef0a65 0x4fa416c3ed0ae1 0x2f42a3413f843a 0x14c2475c4b511d3))) (w 0x163a476c40b0826 0x23b64768523081a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(1,1753174),(2,5963300801112129927959924936359976),(3,95663820357678),(4,6612357715470792692375182931247176),(5,8966176092743230144678),(6,516155),(29,71334740848004539675189385),(31,1053944579600900150),(35,549504033309417534),(36,8117382631936224346265),(39,968388282986971311),(50,103366643810479),(51,12416393279),(55,544997684231815238),(67,990912328102273181),(74,14832607381),(75,702640713217089569),(80,84672664223889),(101,129208053096635),(103,96218006110353),(113,127008761110703),(114,14429921343),(121,95),(122,851216067862134832),(130,62870562861605474578579596),(135,102816284008621),(137,842269349196808334),(138,968374537145204799),(139,129207784300717),(151,129206509232294),(155,34760712756848120325087279),(159,534855084150508445653022220424),(167,117269494144196338226946082),(172,129208119910575),(174,12550815919),(178,1099011913835569335),(181,35665599340639317773172755),(190,4243174525351855054870),(191,20106967042861848192901968291642802242),(195,16309330130),(196,8966135553749580988598),(200,13960339654),(203,1035927976296177703),(221,292766965087797280),(222,12550815805),(226,103366643630223),(227,101717040857255),(232,517946946456313882),(233,549472143847800858),(234,1094500068475076762),(239,12617998496),(246,129207314645179),(252,851282595429982266),(253,292766964349526048),(254,36573806464478319221088278),(257,11812593830),(258,8929066404873380405418),(268,163355310700935027896652610293898863460406),(269,1040455770481934478),(272,14564376781),(277,16617195862012337906097615703833329682),(278,1040456873416532166),(279,74055672636498179599925414),(280,129207784308911),(285,73450914556265487358607560),(288,103366643761309),(290,35667112144808293027143702),(291,13893157024),(293,127008761258150),(295,977394931881607310),(296,15638077608),(297,1094503917571219657),(301,129205234262173),(303,4353949547791886106646),(305,134706483552362),(308,8929264583050610270409),(314,8966144560948835467414),(315,129207784546474),(316,995409330659524750),(317,1067478470241165512),(318,1040455772025569454),(319,102266796171322),(321,1058460275534569670),(323,4058765631409378418702),(337,7342335619424651501590),(338,1094504467595583695),(339,70125667458940372104904840),(340,12416573609),(344,8412701704141745488026),(349,133055739773139),(353,112434565867713786131447860),(358,133606435152087),(360,128657491705979),(361,1094492921246490777),(370,100616052613262),(384,8375353294700285845542),(389,436884901674221593),(390,133605831139541),(392,1058472919918108847),(395,124806650757288),(407,125359158419656),(408,14698496157),(413,10335993871),(414,508960090381475872),(415,517963990832963654),(416,531483586009358398),(424,33247747701406211737231398),(425,129206509478058),(426,194621209395299),(427,15772016806),(429,15705358563),(430,16242229475),(431,16242262243),(434,66528373153880),(435,100616455241785),(442,4169256924873861890073),(443,113811198754843),(444,4058752127206894788655),(448,36574359866791184122036249),(451,1040455773099507878),(454,1094498968896454834),(455,1094477526137757862),(456,15638003880),(458,752167662586880050),(459,153824247165813226898073070772647151149090),(460,4464575972337149952047),(466,8670996659618042208458),(473,12617998369),(482,129206173704365),(483,8412557571359201657000),(484,129206576603278),(486,36574175300271255224442912),(487,430846659170219523820350873646),(488,1026937277300465809),(489,517974437200117819),(493,111613048217770),(494,16242098295),(496,977343248056573984),(497,113810192122001),(510,123314861355260900778098742),(512,3712052372727899697046269599154190),(514,1103448437078818872),(515,36574359943371621388525623),(522,531485236350664763),(523,8255234144),(529,1067474620272427162),(533,553996086386753568),(536,1040455771153162409),(538,1026941125456511118),(540,1058449279075877039),(542,1751936541212688390),(543,2398355985747641892881),(544,14315123789751604543522),(545,1094503917570941109),(546,7895990143215137570841),(547,995357646566055968),(548,4501537040870480265275),(549,103916131229862),(550,1099011914909573335),(551,3350823),(552,544971292731129894),(553,133605830910133),(554,941349639705297048),(555,3187015),(556,10738704529),(557,73146875104243433854066857),(558,4058639516323945988113),(559,133605830860978),(560,508960089509019662),(561,4464621029226963206169),(562,463919145969926223),(563,15705358447),(565,13960339658),(566,1490998),(567,112736502093620529255030818),(568,1040451924875935951),(569,127008023118031),(570,3579091738697773875229),(571,103366643761295),(575,819734301381173264),(590,95667712679960),(591,100065759207481),(620,4464404833902378016800),(633,455617248347785962607578832938),(644,126458199982199),(648,4169401059855294529565),(698,819740898450939932),(699,16241320023),(701,6420160576116245405745),(705,128657491189872),(709,133056612221051),(739,1094495120471548102),(740,783705507583754289),(741,95667176218673),(742,15772385499),(743,508960089509019718),(744,126457662546031),(745,531485236149411875),(746,8523422700980246069390),(747,10738704526),(748,113813011112078),(749,103366643802269),(750,927841585306673206),(751,15436464239),(752,2398355983548618637329),(753,33249260510082084012220463),(754,4501537040870480265278),(755,119859250684011),(756,4501550551669362376766),(757,680106771759169623),(758,126451421356128),(759,126454038577241),(760,10201464921),(761,114363102478507),(762,4169256928722756567057),(763,4464630029828476837910),(764,1058459725644292241),(765,1040456873416392902),(766,810743601982406719),(767,100616052621465),(768,8486326530506415726742),(769,8670996655768945770638),(770,1026940026482163865),(771,12215238719),(772,1094495670428688586),(773,4169256928723025125408),(774,1035907085978312785),(775,8412692695292820635790),(776,1035945575932575886),(777,981870488190722141),(778,1058448728514674830),(779,33249260347934903160397866),(780,702645111263797276),(781,1094478076094898346),(782,126458199482487),(783,702623118883528763),(784,4464621025928226742289),(785,927820695659610193),(786,15435948139),(787,8043744274976428793936),(788,15436791927),(789,1089970077414260850),(790,436896997979717657),(791,12214788183),(792,14362787959),(793,15436529783),(794,761200153763561526),(795,120960977551503),(796,121508585619610),(797,1040440377856114857),(798,4243233073796210999343),(799,102266258858047),(800,66196141802114401211973664),(801,8929210537655118815386),(802,118209782169742),(803,34156212980577554080808998),(804,118211527385238),(805,36574359983911165934223398),(806,4464643552723061112888),(807,544997684231733304),(808,129758144053391),(809,1044962122311065775),(810,103914385440826),(811,436899197540114461),(812,113811198918825),(813,113811198836890),(814,13825335403),(815,837768498281513018),(816,113259362132049),(817,120410146979904),(818,8929210537655454359706),(819,8523422700980582056135),(820,120409074057386),(821,96768768688283),(822,12617998506),(823,6899906535768877908119),(824,846779546095444138),(825,10201014327),(826,1040432131183337622),(827,1026941125658230984),(828,117659958714422),(829,98967590600768),(830,12214599737),(831,14362271840),(832,13892845722),(833,13893066912),(834,113811266068650),(835,963869287847886934),(836,14315123807345938333762),(837,117660227395642),(838,96218677297307),(839,120960977592474),(840,11745362074),(841,120409141239978),(842,133606032556210),(843,16309330098),(844,113813011087535),(845,133056611442779),(846,12617998514),(847,102816283836559),(848,102816283885722),(849,120409073827982),(850,12550791334),(851,103916399558752),(852,9597206592),(853,9597206574),(854,11745312918),(855,12550791318),(856,129207784399021),(857,1062978718233223343),(858,113811198787734),(859,16241320000),(860,6715164342464264273982),(861,12214788192),(862,133055269232704),(863,1094504467595583658),(864,1053942376617959478),(865,1044962120432017583),(866,1040432130981970062),(867,1040443126635159694),(868,3800308532600855977998),(869,8486340029205837258813),(870,8929061886975671803965),(871,102816082608270),(872,113261375512640),(873,1040455773166624934),(874,436899197539844125),(875,15704899695),(876,117659421843502),(877,14295900304),(878,8486484158686758821927),(879,4464643554371254550553),(880,86321998798998),(881,118208037339289),(882,102816753819802),(883,8043465016613079097377),(884,12416606375),(885,103366643802266),(886,247607957051759260403119570950),(887,15369650290),(888,571996609764109536384279568406),(889,128651115626587),(890,12483674175),(891,3579091739247462580241),(892,86321931665553),(893,1035923582007836718),(894,1089999766509543502),(895,15772434587),(896,15772434575),(897,1040432130981970075),(898,7600707130047299518496),(899,4464404833902042415136),(900,15772238011),(901,13825335343),(902,36876591447815424003498039),(903,995348850271715360),(904,6604483882421463040082),(905,56219515188070186161209369),(906,96218677321870),(907,96218408771726),(908,851216067862069280),(909,1058448728716075162),(910,12214984767),(911,125908511481958),(912,12550815914),(913,95667175694383),(914,1103448437078949944),(915,14765744330),(916,55011437747526920466456608),(917,129758144454826),(918,972895730905194646),(919,1094495120404332698),(920,84672462307392),(921,1040449725315760270),(922,13960339611),(923,4464621029224748613657),(924,14698070158),(925,118211594494102),(926,99517681959056),(927,118210050842766),(928,14765744338),(929,1094503917571096746),(930,4353868498943659786262),(931,4464621029226963197977),(932,126456253759655),(933,1035928531555958934),(934,73449991975806942420074552),(935,10738679953),(936,40377754835715960060350258083011158054),(937,1094477526070509718),(938,34156212967058508257304590),(939,1094477526070542490),(940,1094503917571063974),(941,806210858115325990),(942,1035945567341568064),(943,1094503917638443174),(944,4169401061505165950993),(945,8929066404873313271962),(946,1094495120471548054),(947,292766414593589277),(948,553978492321464352),(949,927820692370874383),(950,968389926616694843),(951,1094498968359362743),(952,133056142303399),(953,8560329705972183711912),(954,127007620407462),(955,120409141239986),(956,129206576603281),(957,4464548950739855573017),(958,4501487493027436552234),(959,128658229387379),(960,113261912383542),(961,1040449725517127830),(962,1094490172064940138),(963,4464643547774251966489),(964,4464621029227030569039),(965,4501550550020094935102),(966,129207784661197),(967,84122707042446),(968,113809722359953),(969,1040450275608510671),(970,54408008319258495233228832),(971,11677728831),(972,1099011914909311159),(973,1058470169796796582),(974,98967590600824),(975,3468402267055859392541),(976,1094503914618151066),(977,995348850271780896),(978,1040432681274720431),(979,599232500292460147552742465582),(980,13892796566),(981,10738688150),(982,2398355985748245848089),(983,13893189830),(984,292187098568775833105761493039),(985,1089973376687325334),(986,534855082416361340200658010191),(987,299617156619161784526542594073),(988,549504033107984443),(989,436899747295928345),(990,113811735650449),(991,3579091739248066830365),(992,1310870),(993,15839617250),(994,8486466158589753508040),(995,1058472920455176334),(996,1094504467595583690),(997,8929070911221921120426),(998,1067482319605629128),(999,8486475169637231820950),(1000,4243215057748501389391),(1001,824256049930616982),(1002,69519654644284510375231550),(1003,62265435445620908900089888),(1004,12550668438),(1005,102816619430041),(1006,73148535320217816925634729),(1007,100066028085276),(1008,129205167079578),(1009,101716571013289),(1010,436897547735916576),(1011,837755298839748666),(1012,103366643826845),(1013,102816552321087),(1014,8412557571358731862170),(1015,133603280773303),(1016,133605897912431),(1017,3579091738697908314141),(1018,8486466158589753516232),(1019,120406858768467),(1020,129207382007962),(1021,1089973926376063130),(1022,3578961117264002539537),(1023,927841584031473721),(1024,6715425585332478287929),(1025,851283146058317978),(1026,133605830877365),(1027,55011880469384689495703580),(1028,14698152078),(1029,133055538471123),(1030,118761685434451),(1031,2398355985197953187869),(1032,33248928387619565297066001),(1033,8412701699742960402574),(1034,125359158263965),(1035,833262149740863630),(1036,102816485294234),(1037,7600761173241754034209),(1038,126455515504777),(1039,797172872199495712),(1040,1040450275608436886),(1041,120960977158287),(1042,133605831155925),(1043,129207382007995),(1044,1094478076094898330),(1045,8966104026902921928857),(1046,113257684328526),(1047,4169401061505166336032),(1048,102815746990234),(1049,725115278295760944),(1050,133605830910135),(1051,86321998733454),(1052,113809990828177),(1053,1044962122311327951),(1054,129204428857486),(1055,73450582312183786861117594),(1056,1058449279075868826),(1057,1090000317876617386),(1058,1094503917571219669),(1059,1035927981598785678),(1060,8523418188582378356878),(1061,1044962122311000233),(1062,1040428282691272873),(1063,61057174051084099417128989),(1064,8043298378478862729238),(1065,36876296263881447094837295),(1066,3578961118364252373021),(1067,11476877462),(1068,8523413693780991590574),(1069,6862886932533542920255),(1070,118209782309018),(1071,819754099772031039),(1072,702614874425614400),(1073,134704872964250),(1074,56524034363538295227605134),(1075,100066027626524),(1076,102262836715584),(1077,1058466322915647630),(1078,1094498968359354550),(1079,35667554925223303646330918),(1080,1035946125889749142),(1081,1094498968963571890),(1082,1089973926376104090),(1083,837753099548024890),(1084,118209782341786),(1085,1040432681274695830),(1086,69823878640316744065187990),(1087,83571004612695),(1088,10201276503),(1089,14362542169),(1090,1089954680358510679),(1091,517963990832963606),(1092,508960090113040416),(1093,12282232985),(1094,11745362070),(1095,1026919682966642856),(1096,481935193277063182),(1097,4353827965996922167366),(1098,508942495779250208),(1099,436899747497443360),(1100,15772025007),(1101,4353895520541424107599),(1102,851281496925184150),(1103,11812593819),(1104,1040449723772100783),(1105,702614872478982169),(1106,127008760987814),(1107,3800425643785434161174),(1108,31133418919791602168225814),(1109,11745362077),(1110,1058472370632253582),(1111,8043744249685983559702),(1112,102816485359770),(1113,133605361377451),(1114,810742502202212376),(1115,1053941280395296874),(1116,8486430115490425069607),(1117,128658296397871),(1118,102266259095598),(1119,481917598943272974),(1120,8929151935873978343439),(1121,128655343706227),(1122,98967590600800),(1123,1035926881885814886),(1124,1035927977906790439),(1125,67078129041470),(1126,15772377298),(1127,15772377231),(1128,3800452665383265624078),(1129,8633913994994351669371),(1130,963853889651212320),(1131,133056611958907),(1132,10738647185),(1133,100616052613265),(1134,1053955574985613390),(1135,1053944575439527979),(1136,119858982215770),(1137,96218006134929),(1138,128655343706232),(1139,128657491189880),(1140,61579160985625),(1141,83570400698401),(1142,133055538217083),(1144,127005875372207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23be25584130941 0x23ce28a83ef0b85 0x16d247ac5a901b9 0xc142b848f78452) (w 0x161c06e48f9894e 0x23f6182853291f7 0x1282247c48f01b9 0xa5c2f848fd91fa)) (q (w 0x23fe1a4834b11f2 0x15ca2b0c82d0ac1 0x13122b9c59107da 0x122a416c4d507da) (w 0x122c3aa85630046 0x170a3aac70b0b1a 0xd6a480c57f07da 0x104429749038f42))) (q (q (w 0x10442d949058b76 0xdfc17749078a56 0x242e11682ec9213 0x24361f483eb0b6d) (w 0x242a487c3f10b89 0x9a2485c2390e3e 0x8b42fd825108e2 0xdc411c871f1076)) (q (w 0x9461b8890a845b 0x16e2134c0d30fb9 0x170a238c90d121e 0x8e417645fb87d2) (w 0x147c20985628fbb 0x1db63b6852e9217 0x1c4e29987130a55 0x148a307c2390c1d)))) (q (q (q (w 0xdcc14447e78fce 0x55c1dd843b027a 0x4fe09f823c82af 0x16821b9c4cb01b9) (w 0x9b4235490f87d6 0x11ec15084d088d7 0x1a0603e86809223 0x244e25082f70a41)) (q (w 0xf2248ac07d0149 0x9c40443c9806a 0x9c02f80a89013 0x1c4e38984a0922f) (w 0x9d248cc0350ba9 0x61e15b808b030e 0x125a48dc05f0f81 0x17c08a48c19182))) (q (q (w 0x1c8e09a8722822b 0x23420fcc1f703f1 0xce43f943438686 0x116606184588fe7) (w 0x1b7a3bec40f0ef9 0x5bc41f46df87da 0x178610085e0907f 0x178a203c3ef080d)) (q (w 0x62c44e45e38772 0xe061f78380913b 0x1b22117c36f045d 0xee43d846c9840e) (w 0xf3610383cc8f63 0x1c1a468c3bd0275 0xce40be491d83fe 0x5fe1b2817e82fb))))) (q (q (q (q (w 0x1ec219cc35907a9 0x3442a436587ee 0x1ec600b864287ef 0x11ea04ec09d0e7d) (w 0x37242ac48b0656 0xfb424c412d825a 0x8c1a144898912 0x24862068480923f)) (q (w 0x1282491c40d0941 0x122a492c4b30822 0x1482493c4810826 0xbec259487790ee) (w 0x3b4452457d8afa 0x12043b085249253 0x1492495c00d0a5e 0x15b2290c52105ea))) (q (q (w 0x17462e885b50772 0x14ca496c0371159 0x11262e185b90892 0x147a497c0330e7d) (w 0x34c22d49319112 0x1b4c080822c88b7 0xbc4406422d9076 0x14ac2098588901b)) (q (w 0x24ce20981569077 0x1a1c3ce82f51189 0x197c206862a8f3b 0x1494206859c8cbf) (w 0x24de206852e926b 0x170c2bf82f50b35 0x24ee20685329273 0x91428f493d8b8a)))) (q (q (q (w 0x9142cc493f8a4a 0x91649f84110ad6 0x15f2290c5210a65 0x15f643b88e50822) (w 0x166249fc32b0b21 0x250e29289418822 0x80a4a2c02311a1 0x9c4397494781ce)) (q (w 0x251e4a380dc9293 0x225241ec0291079 0x1d84241494b837e 0x1bea4a6c2010a8e) (w 0x12744a684e7037e 0x253e05d84828df7 0x254628d80bd0941 0x18060ba86010ea5))) (q (q (w 0x1902231c1bf08c5 0x164357495384e2 0x2b402c888c92ab 0x255e38c81e2911b) (w 0x150a016c02d0f1d 0x5f429c478f8f16 0x2aa4acc05100be 0x198c321495b804e)) (q (w 0x256429c853b1152 0x1bec4ad805100be 0x198e04485490a86 0x2ec05380270905) (w 0x12740448663015a 0x1bee41785368cc7 0x17fc05680c51299 0x198e04484e70cc6)))))) (q (q (q (q (q (w 0x30401a881d027d 0xbb4072891b0356 0x14e4251805d0e7e 0x198c17882f5060a) (w 0x10cc3c3849c827f 0x4fc10084f70716 0xf3c06287da8cc7 0xf3e09f82010cc6)) (q (w 0x30419e884f0975 0x1aac0098017015a 0x1b6424e873f1236 0x4fc10083cf060a) (w 0xf3e2108320827f 0x743cc8663871a 0x1e840f181e706b6 0x5d408a808903c7))) (q (q (w 0x7d43f6413f827e 0x7dc2ed46d983ca 0x22401988648bb7 0xe3a3c3c11d0d5e) (w 0x4c06e80e7102e 0x186c0f381f303ea 0x4fa30dc175023a 0x6fc389413f8f0e)) (q (w 0x24aa389c00d0942 0x1bd43898059005a 0x1c4e006813f0a36 0x16443c802d10b5) (w 0x1f6e00688fd0a42 0x1f6c389888d12a1 0x3409f86f50a36 0x3240b18142827f)))) (q (q (q (w 0x29c36c81f7034a 0x22401986eb03ce 0x255435785a9023a 0x151c297820109f6) (w 0x4fe006813f0287 0x14ec321826d0df5 0x1bee29c854902fa 0x1bec0f1c17503c5)) (q (w 0x144044805f0df7 0x1f6e207853a8e27 0x1c4e25183050e25 0xe8240bc08912b5) (w 0x209c13884238846 0x1d8440b8482909f 0x1c4e38984a3060a 0x130440bc1f703bd))) (q (q (w 0x128c38980ad0162 0x14e43da86a88e27 0xa843b082f105ea 0x17fc05580c50906) (w 0x1fb242dc08900b2 0x17fa36cc6d90232 0x1c4c42d8089015a 0x6fc23c47138bbe)) (q (w 0x12aa3f6c8950ec2 0x20bc0be84a70cca 0x22540df84a9096e 0x129e028805f03c6) (w 0x129c05580270fd9 0x129e389813f000e 0x129a254c94b0961 0x17c44144a78112))))) (q (q (q (q (w 0x5441880c88963 0x199605580a5004e 0x129e25384b10112 0x2dc05e88170935) (w 0x129e38984a7015a 0x2ac06280350e09 0x12c625380590bfe 0x13ce0f2810d09e5)) (q (w 0x1c6644a81af0e32 0xa258c0890961 0x102c2b1482f80ba 0x20bc38c48318ade) (w 0x1c38981550bbe 0x12c417a84a7027e 0xd9e1b388948963 0x12c2389c77f0b59))) (q (q (w 0x17fc25344b18112 0x129e04484b1015a 0x190c138863d0b75 0x78c2e085f70b1a) (w 0x14402f80070afe 0x129c09f84b50cca 0x13cc0f487fc8963 0x177c050857b092a)) (q (w 0x70c2a3813f000e 0x129e25385a90db2 0x129a279c4090b75 0x129e04484b100b2) (w 0x22b429b875d0e89 0x9c3c584110a8a 0x150c28d87610906 0x17c00180510bbe)))) (q (q (q (w 0x6fc477878a8963 0x195c266457b912a 0x1fe22fbc57b0b12 0x1e2c3df8925064a) (w 0x18f644a81bf0936 0x10ec19287f9120d 0x17dc31e84cd0f7e 0x220c25887ed08b2)) (q (w 0x1c2ef805f0c52 0x12c602c84a7027e 0x1aa424189330a75 0x17de01085430a36) (w 0x4f406f8367000d 0x172c01080070bee 0xd9c387832086cf 0x9c01a80170cc2))) (q (q (w 0x1a1b3c5df0156 0x12a600384a90af6 0xa5414b87791215 0x10ec49382d1069a) (w 0x249a2bdc3eb0ec2 0xb4414a82a10ef2 0xe741b687cc8b97 0x9bc119806f069e)) (q (w 0x22522fbc2d1044e 0x151231ec43b07fe 0x12c41b3466592a6 0x11e21b3c4a7027e) (w 0x2fc05e85ff0e9e 0x1c3e4a784a28963 0x12c405685ff0e9e 0x14da1b3c367015a))))))) (q (q (q (q (q (q (w 0xd3414a82970ef2 0x128a258c7610906 0xbd418280031056 0x15142a484b105e2) (w 0x104c208840d0a76 0x128a258c51b0f1e 0x2a426080590162 0x1c6600980ad00fa)) (q (w 0xea258c5df0962 0x41440a82250262 0xa3411980450086 0xa5c3068569018e) (w 0x24341a682d3052a 0x1334254843b0c3a 0x3c00d85890cae 0x12c43c585a10026))) (q (q (w 0x129c09f85df06ce 0x187415b890c801f 0x3c3d1831d0876 0x4fc2ef83670036) (w 0x12c400385df0c7a 0x3e09f84a706ce 0x242c49386611021 0xacc11385f7018a)) (q (w 0x17417582ed0152 0xbd4182800311de 0x23b441d857b05e2 0x177c009800f0116) (w 0x4fc2538367000e 0xee3eb851e801f 0x2a403e80590935 0x3c05e80b7015a)))) (q (q (q (w 0x4c09f84a70962 0x24e43d1400f86ce 0x1704138872f0642 0x1044206858d0b76) (w 0x4fc2ef878b0826 0x3c2da84a70a5e 0x1163ea85b48087 0x114209808b0b19)) (q (w 0x3c297813f0086 0x116424a4043894e 0x10c05b80bf09a2 0x14ea007c00f0a8e) (w 0x17a420984110cca 0x19142a186fb0a36 0x10e01980ab00a2 0x1742022c11d10c9))) (q (q (w 0x23ba063c467115a 0x241a082c83b08c6 0x1904138826d048a 0xc063843b020a) (w 0x18a44418043008a 0x2ac322805100b2 0x10e007813f0066 0xe7c073836d0db1)) (q (w 0xb0a022c11d0f36 0x82c107818108de 0x6ac1e181af0806 0x1bc06f83630f66) (w 0x4161c585d30c96 0x7c1d3803d0555 0xdc0a3828f0bb2 0x1744090826f0742))))) (q (q (q (q (w 0x106c1d0401f88ce 0xf613883210242 0xd3414b85cb1215 0xbb411381048303) (w 0x109c41d88ef00ba 0xa5c39a8568820b 0x5343354245852a 0xd3421d83ff041e)) (q (w 0x4fc3c7878b048a 0x9160218019001e 0xf9c0b882b307b1 0xe9c1ae8317044a) (w 0xe8c1e286590b42 0x31c33585d90742 0x6c23385d1075a 0x162a146c0190026))) (q (q (w 0x6c047861b1086 0x119429b42ab8032 0x14e430882ad05ea 0x15142a482cd119a) (w 0x104c208840d0a76 0x6c2a082ab0a36 0x1e6434d42c38026 0xda41b785870746)) (q (w 0x6400d808f0556 0xc1408280028557 0x4160c082f105ea 0x201446981610e09) (w 0xe8a0c0c35b11ae 0x37c07381810602 0x109c335814b0c22 0x89c32541818716)))) (q (q (q (w 0xb4e009801b0526 0xadc43981a510e1 0xd7218ec35b11ae 0xb4c18e83a3059a) (w 0x4c00d814b01be 0xb0c08284270032 0x3c14682450556 0x602082c043027e)) (q (w 0x6c082800305ea 0x91415580190026 0x4160078043051a 0x21433586cb103d) (w 0x41429585431076 0x6414682450556 0x83a021c00f0086 0x1522082c34d0782))) (q (q (w 0x14ea0c0c5450812 0x14ea122c51b0826 0x41421d428d90c2 0x7e00f878a820b) (w 0x10c00780ad0d21 0x2dc05e849a8587 0xb0c446871900fa 0x1632021c00f0086)) (q (w 0x16d2161c52f0826 0x10c007813f003e 0x170402284f2803f 0x4740f3817506ba) (w 0x163401e85ba808b 0x11429784130822 0x7e021800f003e 0x3740b882b30f09)))))) (q (q (q (q (q (w 0xe9c1d4835d044a 0xe841d186590bb2 0x119c31285d1018e 0x6c00980190f16) (w 0x16d42d4800f027e 0x203a01ec01f0086 0x21433584d1029a 0x14bc209858d0032)) (q (w 0x4fc00f803d0556 0x7e0218547001e 0x10c00f888d11d5 0x8042f2400f801e) (w 0x11c40ba8956803f 0x55410085b9003e 0x170a01ec5c309fe 0x7e27f854b003e))) (q (q (w 0x14cc27f815507ed 0xa840ab85708087 0x191424c8021006a 0x18a42a5820108b2) (w 0x13542dc84ff003e 0x170c2a5803d0086 0x11243c3801f801e 0x21e4314403d801e)) (q (w 0xc5200fc01f007a 0x171201ec349101a 0x104c205853303c6 0x102413885be8087) (w 0x16440f185c50c86 0x20f427f40458086 0x5340af81550932 0xc8419984d507ee)))) (q (q (q (w 0x11429988e504e2 0x170c2a580430b22 0x1712021c01f001e 0x104c20585330f42) (w 0x16fa022c59111ce 0x1cbc2e284090196 0x10242e2408584da 0x209c18f85bf056e)) (q (w 0x1140428571088e 0x23944a4893c810b 0x7c0218045010a 0xe8200fc00f0b86) (w 0x22400f4043883a 0x18a43dc8532808b 0xf2042c5b9075a 0x21403b859100be))) (q (q (w 0x3c02285c3003e 0xcac03e84d4807b 0x3c00f8591007a 0x164201ec01f0116) (w 0x11429984130116 0x7e007801f007a 0x2fc26a84590931 0x3c2a5801f016e)) (q (w 0x7e06085fe801f 0xaf410e82c50f9d 0x742f9403d90e2 0x21601a8644808b) (w 0x31e349801d0c85 0x1c209fc2710c85 0x74a0abc249049a 0x1d7429b41d383de))))) (q (q (q (q (w 0x16dc20485b28493 0xaae02f803c849b 0xaf605f80bd08f1 0x25c26080b50905) (w 0x31c42e8692812f 0xb160ba863a818f 0x1ea2169c08d0c89 0x4740f3431d8116)) (q (w 0x1c0437f864486bb 0xd9e047864286c7 0x1a3a1e0c0ad1129 0x208c05543e78116) (w 0x7ea1fbc05f0116 0x23c19041fb83d2 0x1a7a133c26707ff 0x100e39f81750112))) (q (q (w 0xd9a134c43104d1 0x16c016443b84da 0x14541cc85b4888f 0x125405c84b48733) (w 0x118e03080aa8893 0x211a1ccc39909f5 0x16a41124465823a 0x11e6138860888df)) (q (w 0xe72253c701014d 0x140a254c36906da 0xebc2dd44b18ce6 0x44446844f38cba) (w 0x15ee07986b88ad3 0x159429b80bf090d 0x172e05f84928b13 0x24522e9c0f30f3d)))) (q (q (q (w 0x17ce05685e980b6 0x12ca2fbc6e70a75 0xd22304c545017a 0x3042f4434981e6) (w 0x172e2e585988bd3 0x1232306c0f30ded 0x2e615e84ad0172 0xaf6060807d0bfd)) (q (w 0x13ce32e84f30ad5 0x20da2b5c0f30f71 0xfe428a461d8066 0x3cc1a546258b6a) (w 0x18a61f585b48697 0x1632051c0270145 0xc52321c563052e 0xdac3b9431581e6))) (q (q (w 0x1662325c36901aa 0x144435d46098c12 0x23fa32ec8f30fbe 0x18a42e1466581e6) (w 0x6ee0f781ba8c53 0x16c2007c0f3001d 0x2dc263468f921e 0x1c3c29e469b8a76)) (q (w 0x206c29b469f8172 0x187e30f85468d73 0xc4a305c2010c15 0x1fc371431381e6) (w 0x1b8e08688d08d97 0x82c0a681e90ce1 0x1b9e0db87508ce3 0x1bde2da80e10a29)))))))) (q (q (q (q (q (q (q (w 0x151237dc0b70b31 0x83a382c4cf016e 0x1ae42b246718ce2 0x134405b859a8d73) (w 0x12cc20784aa8e1f 0x1b06360850a8957 0x1c661f783f50b89 0x1c6428b83e90a31)) (q (w 0xb6607982d88e7f 0xd1a1a6c0f30699 0x3cc16f434781e6 0xb8607982e085bf) (w 0xc6216ec0f305b9 0x3cc16d431981e6 0xa26079828885b7 0x1d82142c0f30509))) (q (q (w 0x3cc3da475181e6 0xf4e07983d28ebb 0x22003c0f3000d 0x3cc310400981e6) (w 0x105607984148c43 0x11d23b0c0f31179 0x3cc3c5447581e6 0x179607985e48ef3)) (q (w 0x18f2082c0f30209 0x3cc320463d81e6 0x19060a3800681e7 0xb7a3bfc05305bd) (w 0xab41704785844e 0xbb411382888f17 0x1e6e01680068f1f 0x83a3cfc05b0f81)))) (q (q (q (w 0xcf42ce47a38866 0x53447880068f6b 0x15223dcc20d0c16 0x22242b747bf82aa) (w 0x1f3e14a834a8f9b 0xf7222dc10308b5 0x1c6428b84711142 0x1c6402f85168fab)) (q (w 0x125c05f820e8faf 0x40c0c1862b02c2 0x1f540d787d7035a 0x16742198145029a) (w 0x11c407683dd0a92 0x24a23eac7190a2e 0x484101845b06be 0x11c407687d5023a))) (q (q (w 0xf723eac7190a2e 0x1f5e38c851700be 0x8622bbc5770b01 0xd3210cc30505fe) (w 0x109c21784330c7a 0x125c15085c505ff 0x1f5427e85c10b3a 0x6fc3d1463d8a92)) (q (w 0xd7c1418605096e 0x15bc11682390fba 0xd341ee8295052e 0x15242ce85ad0b8a) (w 0x13f42e087bf0fae 0xcb419e42838faa 0x134c25b83030432 0xb543e080c3018a))))) (q (q (q (q (w 0xdc43eb855d0b56 0x17042ce82830c7a 0x1eac2ff42198e32 0x8642c08885018a) (w 0x18f43eb87190a2e 0x1f742bb42198506 0xa0c17882190ade 0x125a10cc4710fae)) (q (w 0x2fc25b84d30df2 0x1f5c10c80bd016e 0x232a10cc59d0a92 0x86446542838762) (w 0xcb613883308607 0x125a2bbc3bd1195 0x2dc05f84d308b2 0x2243f045ab8a92))) (q (q (w 0x1be61d788ca8c7b 0x232a2d5c5ab0b39 0x1ef425b47a38402 0x222428b81bf0ade) (w 0x16ac10c83cd020a 0x22447647ab8402 0x12dc06280a71012 0x13f401785ab1296)) (q (w 0x17142d587ab0f9a 0x3143cf47ab89fa 0xc142c084b70f3f 0x1eae2e287ab05ea) (w 0x1e8a3dec8950b81 0xbec2a547bf8762 0x1f3602c84a30f83 0x14ec443805f0a72)))) (q (q (q (w 0x2243d08549027e 0x1f56028805f0a72 0x151a3ebc43305b9 0xbec16f47e18ea2) (w 0x1fe614d82888fdb 0x14f23fec7ed0a95 0xf7c36f480d801e 0x1b7e08f884687bf)) (q (w 0x44e38a811301b9 0x4742a081e702e6 0x181c43a800d0a36 0x146c3f5809b0e3a) (w 0x474089480f801a 0x18ec11387fc8227 0xb5421985fd03c6 0x5d402c84a300a2))) (q (q (w 0x20a43ab812b023a 0x203c006851b0112 0x1f0402887d683c7 0x78c0c98165055a) (w 0x3428d80891052 0x78e40780590946 0x214231dc7cd101d 0x14416a863b06ce)) (q (w 0x78c2a4800d0a36 0x78c2f585488c77 0x203c02c84a30f82 0xe1c12487fc8bd7) (w 0x14ec13681e7034a 0xd7c31d801d0bd6 0x14416a843303c6 0x1f5402c84a30112)))))) (q (q (q (q (q (w 0x78e006851b101e 0x17f22f5c2f71111 0x3b4075889d0256 0x18ee3a987571052) (w 0x2ac31d82d50f61 0x3428d81e3011a 0x1ec604687b08c77 0x2340f180ab05aa)) (q (w 0x1d2a3e0c00d0a36 0x5d43a987570282 0x234055863b0f82 0x1c740f1800d0a36) (w 0x146c29d808d0156 0x151a0a0c1e3001a 0x1f6428d463b8536 0x14f43138753801a))) (q (q (w 0x50418781e305aa 0x78c3a946278c76 0x21fc36a84c08c77 0x2b406280c30a7a) (w 0x120a0a0c63b0282 0x1cc20a0c1410c4e 0x3428d81410112 0x120a0a0c54b03c6)) (q (w 0x246c3f541e38fc2 0x1bac0c281128c4f 0x189c04f809b0a82 0x17c303800d0a36) (w 0x3a04dc1410a72 0x6ac04e86d901d6 0x14e431380e50a82 0x14f4006851b0282)))) (q (q (q (w 0x1c74055409f8136 0x146c044809f0136 0xd74303409b801a 0x50429c809b022a) (w 0x146c044800d0a36 0x7d40f2409b801a 0x128c0298502813f 0xd7624f84b08283)) (q (w 0x1a0e8c1ef03a1 0x22436c449f8ca6 0x181e30380068963 0x189e006840d1195) (w 0x232a31dc7ff0a6d 0x197447046d58c62 0x1c7600a84628cbb 0xa42398c2a10695))) (q (q (w 0xeec30b4753805e 0x1524205853a8c2f 0x1f3615b81788f83 0x3a3eac32b0ba5) (w 0x7d447a47d990f6 0xa40b347e183e6 0x1a323f5c2030296 0x119c465468d834a)) (q (w 0x14cc0db851a8ffb 0x203e1f688ca8fff 0x145c2a483cd0b89 0x1aec02f867e9023) (w 0x18f40918762902b 0x206e1fa856a8ec7 0xd223bfc2fb0efd 0x73c30b481f85ea))))) (q (q (q (q (w 0xa0c00341cf841a 0x20ae1db856a9047 0x20be13781210745 0x22221d2c26b0749) (w 0xccc043483785ea 0x96c0f2858b003a 0x235a043c08303ee 0x21e04388ed065a)) (q (w 0x2222421c26b0bb1 0x102c47d485b817a 0x3ec30a462b8c56 0x8120a3c11f028e) (w 0x47c2d680d10962 0x162c0198146840b 0x814315485d91da 0x19b2102c58b11da))) (q (q (w 0x47c42e820503e6 0x1cc2102c58b11da 0x1eac2ce47318656 0x48c4764205840a) (w 0x81424b47ab8b16 0x8162e0859d0542 0xd2a120c1f70481 0x134c19580b7040a)) (q (w 0x163c47687ab0482 0x131a102c7c10b3a 0x2102120c0b30482 0x964359841d0026) (w 0x1634476858b08c2 0x84102840b0b0a 0x96401b883084b3 0x7cc0fa862a84b3)))) (q (q (q (w 0x1a343ec446191da 0x5a437484510a16 0x37c230884103c2 0x47c12c81470c2a) (w 0x1614476858b0f82 0x786102840b0b22 0x122c0f48241087d 0x23b4044802703ca)) (q (w 0x78400382050816 0x23b409187c1085a 0x17dc2c242418b16 0x10fe0fb87e884b3) (w 0x832230c1550b19 0x1f0423081e904b2 0x102c21681e1000e 0x18f42c541e1840a))) (q (q (w 0x1643b1420591da 0x8140ec81e10156 0x76647682410b16 0x162c0ec81230cd9) (w 0xe2c1bc41d991da 0x81617a834c83c3 0x1e3a120c0e3001d 0x177c465425987c2)) (q (w 0xd243fb82dc86f3 0x166c3df853c87c3 0x118642885388817 0x1114245c2010135) (w 0x232a222c49d0f2e 0xd4367450b8916 0x17de222817c8b1f 0x188e33086230b35))))))) (q (q (q (q (q (q (w 0xd7a315c3b10b35 0x1986369873304de 0x1792336c11f073d 0x1744465468d87d6) (w 0x1ba620988ca8d67 0xe323c7c4130b09 0x1b9406e47ab82ea 0x3b41c347c181fa)) (q (w 0x1fa60ff809a8fb3 0x1fde006808909c9 0x1e5a418c0590f51 0xf0c21d84ef0bee) (w 0x13b4028800d09ca 0x1d122fbc4e300be 0xa4c1138797088a 0x13f43ab801d0866))) (q (q (w 0x17c01a84ed0bee 0x138c00684e500a2 0x13ac3fb88310f52 0x122c271c7e909c6) (w 0x13ae3f4846c89cb 0x17c49681210d89 0x19bc2c745f78072 0x13942758089023a)) (q (w 0x10cc15186988b1f 0xe340be85308547 0x1b1429181a506b6 0xa8c00e826d0296) (w 0x163c29280031226 0x14402f80590bee 0x139401c84eb001a 0x1cd43f387ce82fb)))) (q (q (q (w 0x34292808b00fa 0xe405480ad0d6a 0x5f6272817d0d5e 0x5f428f86af09c9) (w 0x1b3c28f42a3801a 0x139409a86ab001a 0x22408e866f02fa 0x13ac0be851f0546)) (q (w 0xa420bec00d09ca 0x232a139c29304e6 0x7a43bd42a382fa 0x2ee05d834c89cb) (w 0x13ae14a82050005 0x29a291c1750e41 0x55410680ad002a 0x148c0ed811d000e))) (q (q (w 0x14dc2b6817d03d2 0xb6a2c7c1750d3a 0x220420c8165055a 0x20d41ad87330006) (w 0x8fa355c7ef00a2 0x17418b83910706 0x176411386ab0386 0x48c00a801d0526)) (q (w 0x1fbc225838f0256 0x1dba11fc1750e42 0xa4c308835b05ce 0x20fc1b780dc8897) (w 0x3ac1bf861187ae 0x5400e82930896 0x2243ab87a10256 0x8fe3f78175047e))))) (q (q (q (q (w 0x1f04225c3170d29 0x3f40ba87570256 0x10641eb46958316 0x1d22355c1750833) (w 0x1aac1bf8317021e 0x1a5400d80130526 0x6b40d480fd0316 0x43e0ba87ef047e)) (q (w 0x1a54414423f8b1e 0x163e0ba81a9035a 0x2b405785ff0965 0x1bf4044875c8d2b) (w 0x12dc001805d0fba 0x10ac178830505ea 0x10ae46b85ab0852 0x8b4126800f082d))) (q (q (w 0x162c46b835f0876 0x3c14b842a8d57 0x1aac37e85c50b82 0x2294126442b8b3a) (w 0x114406980df01c2 0x9361af816902f2 0x16ac2e0842b1021 0x170419287b48857)) (q (w 0x5c0a546ab8b56 0x196437e86ab0642 0x21d408e86d901ce 0x1c2c5808f0e26) (w 0x10ae46b842d0856 0x166400787b90b75 0x133c34a81e9085a 0x23c215840903ee)))) (q (q (q (w 0x196646b81810b16 0x82a158c21d0561 0x10b42df81b70df6 0x7dc267818103d2) (w 0x102432c851311ae 0x741ff46598856 0x196446b858b0d26 0x1aae1af82408d2b)) (q (w 0x196446b811d0f95 0x10242cc835f0482 0x23406342418856 0x162c32c88d7018f) (w 0x1ad41e685128d6b 0x133c05b8241000e 0x162c21686950666 0x16642df85bb0302))) (q (q (w 0x235a120c42b0812 0x1a722c5c6590766 0x16fc32c88d7049a 0x93621584090a26) (w 0x10242df87070a25 0x102621681810856 0x1c204814d00c9 0x196446b842d049a)) (q (w 0x1a72032c58b0302 0x235c120806502de 0x7cc3f780658cb2 0x9061ad84188303) (w 0x6bc0e187ad0965 0x3ac120424d885a 0x22dc267824d071e 0x1940fa81f70a8a)))))) (q (q (q (q (q (w 0x1943f781e90302 0x76c1b486d88303 0x184407580650fde 0x4ac0ed838f01d6) (w 0x198a120c0650fde 0xd6c1eb87ef0c8a 0x76c00a801d0482 0x19429180650fde)) (q (w 0x93629180648483 0x372096c36d0259 0x1eb429d44098896 0x106621684c70956) (w 0x220c10580f30a79 0x7420c80a7015a 0x10b40fb805f002a 0x7a40d78181081e))) (q (q (w 0x4ac20481c303b6 0x19412687ef0316 0x2242c7412b8482 0x1512095c0650256) (w 0x252a0c0c51b0822 0x9062978525017a 0x10442dd86091295 0x10b407680070482)) (q (w 0x6a402c89250302 0x69e09581a711ca 0x69c1ad83df07ad 0xc49288e5037e) (w 0x6040d4805f00b2 0x16ea0d3c12b00ca 0x29420880ad112a 0x3b4003808b0482)))) (q (q (q (w 0x3f40e4845f06b6 0xb440c0842d0346 0x69c0d7812b00ca 0xab43a641a380c6) (w 0x6bc21381c985ba 0x6b402f8003034e 0x3220d1c0650346 0x29400b80270662)) (q (w 0x4ac168808b0156 0x17c2be81a28483 0x4ac031824100a2 0xbd44a085208347) (w 0xb4403281870006 0x24241ad424180b2 0x218a126c873056e 0xb4403283d90116))) (q (q (w 0xdf415343df8256 0xdf620283d6854f 0x754034806b054e 0x22c05287a90142) (w 0x1a602c81ad035e 0x89c034835b06f9 0xc1ef82ad05b2 0x234c06c8241049a)) (q (w 0x70c02c81c1035a 0xb4421381a3124a 0x69c0d7812b00ca 0xb72034c12b11ca) (w 0xcbc3a0406b884e 0x171c1b4835b046e 0x1012050c873056e 0x124a095c3d905e2))))) (q (q (q (q (w 0x20240d1c4810822 0x250c1688181017e 0x104426741a7815a 0x23435041c1897e) (w 0x1c120eac1a7015a 0x1612120c69b081e 0x10fc120424d8de6 0x69e0ea81a7049a)) (q (w 0x185a0eac4e3000d 0xebc3fc42a7840e 0x4fe046813e86fb 0xac21efc2010c8d) (w 0x1fd43e242b18446 0x1026453817c880b 0x15a20fec1fd02f9 0xfcc16f4419801a))) (q (q (w 0x44e04481128857 0x73a21fc2010e51 0x80420041cf8402 0xf7e1d883de8803) (w 0x44a225c3b10ef1 0x26c2bd41138066 0xfe61fc86e688bf 0x722259c7db0a89)) (q (w 0x109c47382fb0372 0x1a4360805300ca 0x1c740f341c98956 0xb5403481c9011a) (w 0x14f417a80f28393 0x29c062843f0a96 0x10b40038015003a 0x7a40e481a700d2)))) (q (q (q (w 0x47404681e70eee 0x10fa271c08d03ce 0x5425980a7018a 0x138c0d381e903b6) (w 0x574216800700d2 0x16ca0aec69d0392 0x57439041c9881e 0x76e04086e082bb)) (q (w 0x1bb221fc4d70dd9 0x10fe21f841109be 0x56c0a8879b0345 0x76c0e04151885a) (w 0x149a0adc2d103e2 0x1aa0d1c5a30822 0x104428e406b85ea 0x54421f41db8ab2))) (q (q (w 0x10b4105820f024e 0x82a093c1db0346 0x15c492812702b6 0x1ac028805300aa) (w 0x1d340db842d055a 0x69c032842705ea 0x57401f88e5036e 0x6040ae894300d2)) (q (w 0x7cc18b405782ba 0xd242cf406b83ea 0x239c0d38741064a 0x284001412785e2) (w 0xb42050c06500ae 0x69c216820b037a 0x1814197826682a3 0xfc36080a10612))))))))) (q (q (q (q (q (q (q (q (w 0xc34b835d036e 0xfe032806900ae 0x109c15b812b0141 0xfc03280570006) (w 0x4ac01f81508257 0x133c20784c6807f 0x54601f84b28257 0x10843a0415b8eee)) (q (w 0xadc1ec815b02bb 0x54403280570006 0x28201fc03f0302 0x15c00182b7024e) (w 0xfe01f88e700ca 0x15e2ec827b051d 0xb42050c0790991 0x1252034c06902ea))) (q (q (w 0x254429241278046 0x12840df853282a3 0x212c083884c82b7 0x3ee07d87d28347) (w 0x170a0d3c7ff0a01 0x6f628a8547036e 0x16920f8c0e107f1 0x1b72133c587081e)) (q (w 0xb420e4c0e10392 0xb4412081f70766 0x6dc44a85828483 0x239c0ba86c10966) (w 0xb4401f824d0482 0x474338427b83b2 0x5d436084b3036e 0xfc126824111ce)))) (q (q (q (w 0x9ec00381d905a2 0xf34473427b885a 0x72436043178b06 0xb440ec803f02ea) (w 0xc8415d83228393 0xe7409683a28577 0xa0435485d6825b 0xfe604d88ca8767)) (q (w 0x37c2a4871904bd 0xd5c28d88470e86 0x140c044801b0032 0x2a402880a70bee) (w 0x2b41d9425f8072 0x14f424180b50982 0x151c1d68542816b 0x103e47b856c8767))) (q (q (w 0x10b6280840d0a2d 0x36c06a80d90cbd 0x161c2098528887f 0x14f4059848c8943) (w 0x14da04bc0970992 0x16d2059c547052e 0x165a26bc56d0686 0x104c2c84417882e)) (q (w 0x4843f544df8a66 0x144e1d685a089c7 0x148e29783ab0a59 0x1b2293c1c908a1) (w 0x117a036c073031a 0x6fc260418d8966 0x15ee05b859e8ad3 0x15f62cf80bf0931))))) (q (q (q (q (w 0x161e26a80c30931 0x11022b4c5690935 0x6c40d9814f06a2 0x15602a816a829f) (w 0x5ae0328173007d 0x5ce159830705d5 0x128a0d8c7bb1145 0x6ce24d84ad016e)) (q (w 0x6c60d880bd0519 0x14f4175c0af0991 0x1fea0d8c1b30362 0x107c06343078786) (w 0x5c02f858f07fe 0x3ac36c43518c8a 0x15043d48351007a 0x22421ffc05f0b1e))) (q (q (w 0x8429d85470536 0x9c24186a90a8a 0xf1c0e180c88883 0x72c2a0865503ea) (w 0x6ac01384410d26 0x29432283ff035a 0x4cc32841cb80be 0x15041e3811b03ca)) (q (w 0x151c310853c8237 0x46c0e1854b0946 0x9c24181ab035a 0x21f208dc64500be) (w 0x5c01e83a10266 0x7940cf86a90502 0x163c2a0885703ce 0xd44322811b00be)))) (q (q (q (w 0x46c00a81ca8237 0x5c31b411b8c8a 0x183435441338966 0xccc0138483012e) (w 0x12cc09983250a7a 0x67e1ac87008267 0x72e07083bb06f5 0x8e41a8c26f0d31)) (q (w 0x21141298224878f 0xffe102854a84a7 0x2ea220c2050a71 0xbd416c40bb8532) (w 0x168e09a83788b17 0x166a034c06903b1 0x78c29e45b38f7e 0x35406c88d283c7))) (q (q (w 0x17de3c785248b8f 0x18260ec87990941 0x1940ec841f104d 0x76403281ed021e) (w 0x23c31c410f821e 0x17da0f6c8270246 0x37c1ef460d801e 0x185e087860c8c23)) (q (w 0x9b419780350bb1 0xe7446945d987ce 0xda406a80d906da 0x43c13685d901b6) (w 0xbec03888ee8bb3 0x10c43af82d90216 0x22b415682cb01d6 0xc3441283d50006)))))) (q (q (q (q (q (w 0xa4c02b822707ca 0x2014380839d025a 0x43c25084df084e 0x1764034826f03b2) (w 0x15c1ac860c80af 0x43c2ec806903b2 0xc3c583d480af 0x1d643698227045e)) (q (w 0xd6422180dd01d6 0x128402b8051084e 0x43c03483a903b2 0x185a038c10f0c1a) (w 0x7640348071054a 0xcbc01a884280d3 0x1a41f3826b0952 0x8d43ba828a80e3))) (q (q (w 0xf9c1978943001e 0x15c13681a5021e 0x171c038803f00d2 0x1c4032803f02e2) (w 0xdc2324057821e 0x2f42ff81b280d3 0x5543204071815a 0x2b4172410f829a)) (q (w 0x82410685690aea 0x227c348428b89aa 0x8240a68155000e 0x8262ba820b015a) (w 0x474009810f0515 0xa2e069873c821f 0x12ec08980d30961 0x342458867097e)))) (q (q (q (w 0x5bc10442a58996 0x5be15281f30d3a 0x4741d08017028d 0x7ce1ca814a828f) (w 0x51c104861b0d55 0x7940fa841d06e6 0x132c08e816f021e 0x1b12087c2a50992)) (q (w 0x1324104800f0066 0x1cbc4164147854a 0xd7c3be88cb098e 0x82400780e3069e) (w 0x7409084cf0382 0xa94264810d0032 0x43e0a383af021e 0x1d0c1a787890999))) (q (q (w 0xb3413884c50746 0x103420984d3098e 0x51e26a84bf0382 0xe2c25e81f103b1) (w 0x1354266800f0196 0x1d0c20e83da82df 0x23c42741f18d7e 0x13240b781f103b2)) (q (w 0x1940ba880682df 0xebc0a3816f007e 0xa94087800702aa 0xb2e17f87be82df) (w 0x2f404b88db0935 0x82416582cd815a 0x182a104c4c909aa 0x8240b7801900e2))))) (q (q (q (q (w 0xa5c152810f000e 0x1c0aa88070992 0x12fa038c2a5021e 0x20240ef84c70dd2) (w 0x13541e680ad012e 0x122c03881e9075e 0x1322087c7df097a 0xbfc3d1416f859a)) (q (w 0xb94062847a8413 0x89c14480210046 0x1864001805d05da 0xd3426a82f105ea) (w 0xebc08784c902de 0x43c14b84c8821f 0x5a400981f2821f 0x135408e869d03ca))) (q (q (w 0x70409081468027 0x7a400988cb028f 0x12ec3ef8867097a 0x4e1d78071021e) (w 0x6bc2b4805d10f5 0x17626a882d041e 0x51c08e87030dd5 0x80c0a6805d1196)) (q (w 0x13240b7800f01da 0x1c40f483af054a 0x1304009810f0976 0x9b4137812a8027) (w 0x104c38484be80bb 0x130c02e84c70256 0x22c40940718026 0x17426588cf021f)))) (q (q (q (w 0x4ae03880130986 0xc84409841f0389 0x1c409581c1011e 0x4c26184cb00ba) (w 0x25c488820880bb 0x135401b802b000e 0x17400984c302fa 0x43c015c4c10992)) (q (w 0x1c600984c30996 0x64424410f8756 0x204c14984bb099a 0x1c446783b1075a) (w 0x132c08784cf074a 0x20ba038c0130986 0x133c266812f06fe 0xec41d583ad0976))) (q (q (w 0x1332087c0130986 0x1740be84d50ef2 0x4c2618293021e 0xb7c0288790821f) (w 0xbd41a681b1012e 0x43c39984c5105a 0xa3c1498295044e 0x1c400984c309aa)) (q (w 0xec400340718992 0x5f403880370056 0xa8a015c0130986 0x9bc26783ab00ba) (w 0x4e00984c30056 0x4c3ef86451059 0x1344015801b002e 0xe0c08488a48027))))))) (q (q (q (q (q (q (w 0x95408583908057 0x1761c58406806f 0xc9402d86650d75 0x29c056826d063e) (w 0xadc0458323002e 0xc1fa8219030e 0x28a038c19507f6 0xb9c43640a380fa)) (q (w 0x67c10c410984fa 0x42e0ca863307ea 0x43e1ac86ff0155 0x5342a5835d1065) (w 0x42437f82310d22 0xfbc219810f00b6 0x86431983590216 0x6541fd800307ea))) (q (q (w 0x86409181f08217 0x42c0ca863307ea 0x44c08e88028217 0x2c432e410f8dd6) (w 0x4ae2b887df0d76 0x199411c87cf0ea5 0xc048832b0192 0x1c4470863307f6)) (q (w 0x2460ca86bb015a 0xd7404885f50b0d 0x65405685c30866 0x15c2048c3ef0a96) (w 0x3042ea87df0a22 0x18cc1fd800300b6 0x170c03888e10b62 0x65435d80ad07de)))) (q (q (q (w 0x1ccc09540918122 0x16c03e84b90036 0xc04880a70152 0x654038863307f6) (w 0xa6c143409187de 0x9c048412b8932 0xd42b885c30256 0x42c2df80910042)) (q (w 0xfbc217807111c2 0x9cc1124071832a 0x4ae19283468217 0x183a097c1950c65) (w 0x28a0a3c369006a 0x1c7c085416f8186 0x42e3c982b30472 0x13f40ba81150f55))) (q (q (w 0x228208ac48b0dea 0xa04076838701ca 0xd5c1af419f82fa 0xd7c0cf41b18786) (w 0x13f44818114833f 0x45637a848b0c0e 0x5f414082ab09d9 0x4541e1848b0c0e)) (q (w 0x7ce0908846838b 0x143425683810b3d 0x9ce106854884ab 0x79c245811d09f9) (w 0x13f2143c00d0a62 0x34298848b0dd6 0x17140fe84b68513 0x1b1402880590b6e))))) (q (q (q (q (w 0x24bc2c080330156 0x7fc27e81d70a2e 0x14c42a4848b0512 0x14c20fec287001a) (w 0x7f60fe800d0112 0xa0c2e041ff8606 0xa2602b88ca850f 0x15242d587bd09f9)) (q (w 0xa3c0df85c4851f 0x2022147c549096e 0x1b3214dc28f018a 0x230420042a3810e) (w 0xa3c408805900ae 0x152424b81530b56 0x170414184fd0762 0x13f414d81fd0432))) (q (q (w 0xa3c0ec8286851f 0xa1e0fe821909fa 0xa1c17a83c70b01 0xebc2b785ab069a) (w 0x17041d685b70b8a 0xb0417a817e851f 0x8d411c82250b02 0x125c01885f90522)) (q (w 0xa8414f829d077e 0x16b42ae828f052a 0x17141d7856f0432 0xa1c2e083ad0b6e) (w 0x21020bfc59d0063 0x7641518235811e 0x232c143854903d2 0x5fe0bf81fd0432)))) (q (q (q (w 0x832147c0c11155 0x5fe2a481fd02fe 0x16f414dc3ab0ad5 0x170410c817f00ca) (w 0x60c33a417f829a 0x86602c887a8307 0x3a14ec8f1001d 0xa7428b42a381da)) (q (w 0x16ac14381bb036e 0x14c404384d30b8a 0x32a0ddc54903fe 0x1c6c0c2817901da) (w 0x10e408f866b028a 0x7fc03281d90376 0x7f413940cb850e 0x7a4065814d0b56))) (q (q (w 0x7640328287046a 0x16ac0bf417983fe 0x32e0bc85310196 0x5e634c87710745) (w 0x5fe2de83ab0b81 0x32c0bf80310195 0xe41c340318b3a 0x46e044811a8197)) (q (w 0x5fe07680330c29 0x3b40a283c502cd 0x5c01487a50fc6 0x138a0a2c1210d8a) (w 0x3b422d817b01ae 0x23c4273817f028a 0x4c435f417b89ce 0x23c4083888f0cf6)))))) (q (q (q (q (q (w 0x3b42a0875f02e2 0x4c6273817b028a 0xd7c07682691149 0x1baa0a2c4e70262) (w 0x139c0a281d703ba 0x51401587a4828b 0x139c076813106be 0xd7c0d188a4828b)) (q (w 0x139c07681450262 0x5ee113837c828b 0xffa0bfc03309cd 0x120c29e82a1016a) (w 0x5ec29b82390a72 0x151c0b381070d86 0x52436281290906 0x2d627380ed02fe))) (q (q (w 0x146c2a2829b0a8d 0x84362811d0302 0xfb409884e7016a 0x3ea0bdc54b0a72) (w 0x3b4010814900be 0x524094817b02ce 0x3b405a80210d8a 0x1df429b40b589ce)) (q (w 0x7445987330a76 0x151401486c5021a 0x3b4015834f0262 0x19ec0a281710f4a) (w 0x2d4273816102c6 0xa440785388053 0xeac0b8803f0a96 0x5840b185470cf6)))) (q (q (q (w 0x4c42a284e70136 0x139c47880b5028a 0xbec1f682de8053 0x2d61fa88ca8057) (w 0x1d7207dc3ab0829 0x19cc0cd412980be 0xc9c19486888263 0x586030816e828b)) (q (w 0x58e05c84590365 0xf4411282330ea5 0x15942e4894482df 0x5ee003848d0b36) (w 0x165c246891f0ac9 0x9520bfc62309e2 0x14c28a4185832e 0x21541a441b3896a))) (q (q (w 0x8c26b41bb8ea2 0xe7a0ebc281092a 0x75c2b641dd8dc6 0x7f60b184a283af) (w 0xc2093c1270ad9 0x5c401841ff8d7e 0x8d61eb803082e3 0xc212ac3d90061)) (q (w 0xf0c1af426986b2 0x98e131803084e7 0xc2143c2b30061 0xf0c15f429b856a) (w 0x5d60ba8030853b 0x1ada152c3c30d79 0x1cbc01842ab8786 0xad63d080308567))))) (q (q (q (q (w 0xc215bc30d0061 0x209401842bf8f92 0x6260c480308583 0x21d2165c3c30f65) (w 0x8ec01842cd8786 0xbfe22680308477 0xc2181c7990061 0x594018430d871e)) (q (w 0xc7e436803082cb 0xc2190c8b30061 0x9d401843278eca 0xca6229803084eb) (w 0xc21a3c4430061 0x1d0c018434f871a 0x8be117803086b3 0xc21afc3c30f4d))) (q (q (w 0xf0c1ee43738fe2 0xe061e1847086fb 0xc2116c3c30459 0x61c01843398672) (w 0xe1e1e187b0830f 0xf21c6c3c31269 0xf0c063403d8786 0xe3e2018030818f)) (q (w 0x10ea1b3c3c306cd 0xf0c39f43958786 0xefe3f780308747 0xc209fc3c3027d) (w 0x1d7c01843c58eae 0xf5e1e1876287ab 0xc211fc23f0061 0xf0c40543d98b1e)))) (q (q (q (w 0x7661e181d887b7 0x1982032c3c300c9 0x1a5c01843dd8786 0xaee1e182ba87cb) (w 0xc2162c2c50061 0xf0c216440388f2 0x21e1e18086882b 0x10fa20ec6010061)) (q (w 0x7c4018441f8786 0x94e129803083e3 0xc20cfc3c3033d 0x42c01841098212) (w 0x5ce0b980308217 0x5e2216c7ab0061 0x2c01841798786 0xc623f84828017))) (q (q (w 0x8921e1c61f0a5d 0x4b4130846f0a26 0x253a096c4670ba2 0x24fc2cf4261817a) (w 0x19ec3bd88b48863 0x43c2d887e90d4e 0x7a40fa846d0e2a 0xcc08e81e51032)) (q (w 0x1abc02d808910f2 0x7ce01981f283cb 0x1a1221cc07d0d59 0x10ee01c8733003a) (w 0x232a21fc3a31195 0xedc003444383b2 0x1fcc26a43b7886e 0xe5a226c5330b3e)))))))) (q (q (q (q (q (q (q (w 0x2f40b1429f853e 0xe5e33d88c502c7 0x232a229c3f30885 0x15ec26a424d849a) (w 0x15f42a5445b8a96 0x17dc05f892688cb 0x2dc292446f848a 0x1352238c51b097e)) (q (w 0x10c61a582050862 0x74223cc8fd0691 0x2842c2407980f2 0x9f6333827c8143) (w 0x118623080bd115d 0x1ec41c822b0ac9 0xb8418a831300ee 0xabc05c859309b6))) (q (q (w 0xbe417985850a7a 0x7f41f981d905ee 0x118419283330006 0x98203dc33303fa) (w 0x2e2115c0ad0146 0x144115853d0146 0x7f4056815100f6 0x28e2bb860680f7)) (q (w 0x1ee03d80ad102d 0x7f429e845904c1 0x65445580a28457 0x340ec80ad07ea) (w 0x28c48b846c8147 0x205c0b781510aca 0x8ac05c80bd0b2a 0xccc19b807b03fa)))) (q (q (q (w 0xbaa03dc0ad066a 0x228c29e40a3817a 0x1ec051c1fd0146 0x34c44c80ee80f7) (w 0x150c05b84cc8173 0xa9422140ef8b2e 0x26c08d83c506ce 0xfe20b7c089077a)) (q (w 0x4ca115c4e7077a 0x5400b830706b2 0x4cc038822a8267 0x540b785030112) (w 0x1aa401984e7002e 0x4cc36485428267 0x54391816f0a06 0x1aa42738027002e))) (q (q (w 0xaca099c0210066 0x220b7c08b04e2 0x2241664009855e 0x14bc3f984d08457) (w 0xa96011840084c3 0xbec278885b03a9 0x13b427381d589fe 0x1c033849d09f6)) (q (w 0x1640ea849c859b 0x13b427d82cd10fa 0x181c00384e709ea 0x3b40d880e283ab) (w 0x32e065821a8363 0x6c60ea81b10455 0x16a20eac68d0b61 0x255425781630bd6))))) (q (q (q (q (w 0x24bc343859502fa 0x36c06c800d0a52 0x19ec42f85fd01aa 0x86e06c80db01aa) (w 0x8ae1b783690c11 0xdb41b4826b0739 0x1e74400864e859b 0xc0c11d88c70b62)) (q (w 0xdac1b7821f05fe 0x36406d80d50cf6 0x16a409f82cd06d2 0x77401082d2827f) (w 0xda4336800702aa 0x35433d821b06da 0xb342b380d901b6 0xe7c08682a683bb))) (q (q (w 0x774287864b118e 0x19b40038155027e 0x35433d836d06d2 0x16a410d80d901b6) (w 0x8ec44d88c6827f 0xab40bb80570ace 0xf9437786870f3a 0xda409f841f05fe)) (q (w 0x3541b5836f043e 0x4fe21380d901b6 0x231c07084510b61 0x143c3258169000e) (w 0x128411583e50cda 0xdb41b4813f03b2 0x36406d80d50cf6 0x1e7432640e18436)))) (q (q (q (w 0x36433d85b11002 0x109c46380d501b6 0x36413382ff0b52 0xdbc032830301aa) (w 0x36c07085c706d2 0x132c05b84d8827f 0x165410d81e903f2 0x16c428785a50822)) (q (w 0x36c2e383030cf6 0xda4070836f00ca 0x1dca0eec0d501b2 0x774212831b0dd6) (w 0x171c3778303027e 0x36c070826700ca 0xdac1b780d506d2 0xfc446580e186da))) (q (q (w 0x4fe10d80070776 0x77606d817707c9 0x36c09683b1093d 0x88c06a821f06d2) (w 0x4b62d4821b06d6 0xda40fcc6110705 0x36c06a867b06d6 0x20aa10fc5a901b2)) (q (w 0x1694088821f0d1e 0x3841b683690f86 0x87e10d80070a52 0x16a4070821b0d19) (w 0xda41b58653118e 0x36c06a80d903ba 0x231a0eec21f0b62 0xda406d865303aa)))))) (q (q (q (q (q (w 0x86c1b580d901aa 0x4120eac5a901c2 0x1e5210fc1b705ea 0x86c06c80db01aa) (w 0x247414f834a8447 0x7a40f58425064a 0xdbc082822305fa 0x155426e836d06c2)) (q (w 0x16a407085950436 0x19ec40085b107ea 0x3640ca80d501b6 0xe5c223848e83d7) (w 0x36c06a867b017e 0x231a111c59501b2 0x143c096865307a6 0x36c2bc822303d6))) (q (q (w 0xdac06c80d506d2 0x16c2096c1dd0a52 0x36c06a867b043e 0x3842ca821b01b2) (w 0x123a0f5c3f30b52 0x2dc05f84cb11c6 0x75428781eb015a 0x36406d80d50cf6)) (q (w 0x4b609681dd0b2a 0xda409f81f90b41 0x36c06a867b06d6 0x1c08885a901b2) (w 0x4b43e185a50436 0x774294836d06d2 0xc0c1f485b081ab 0x36606a836f06d2)))) (q (q (q (w 0x36428783ef0b61 0x19b402385a481b3 0x38410d836d06d2 0x208c06c80d50b52) (w 0x38410d80d90b52 0x8fc1ca829c81ab 0x9bc45d40d98502 0xf743ba810a81b7)) (q (w 0xffc29e40e186e2 0x4b636d81908217 0x91a09fc3e70539 0xa0eac06105ce) (w 0x10d415c41dd80be 0x205407d41eb81aa 0x3ee2cd85990a4a 0x3ec102844d0b21))) (q (q (w 0x36414a81dd055a 0x16422c80a300be 0x4fc06a83d10536 0x3541e882c700be) (w 0x89c44082da81f7 0x14407d826f0526 0x3ee02c81dd055a 0x1b6c15c808b03d5)) (q (w 0x3ee01a805f01f6 0x2354256802b0b3d 0x1cd411380a7015a 0x77402c80510522) (w 0xae07d805f006a 0x15cc15087f30b0d 0xb841f689010d16 0x11ac39a8227014e))))) (q (q (q (q (w 0x77415680510522 0x3ec02f80d9006a 0x2054170402b8056 0xab40288291044e) (w 0x3ec015803503ba 0xa040be87fc8057 0x4c423640d984f6 0x38406f828102fa)) (q (w 0xac02880d908e6 0x11b206cc03505c6 0x9bc06c80350122 0xac030802b04da) (w 0x3661a284308123 0x3641a582950809 0x1c06d824d05ba 0xa040be8509108e))) (q (q (w 0x36e00e80350006 0xb740c880d90f9d 0x5f4170824d044e 0x8d206cc2ad0502) (w 0x37c1bf819d02d2 0x5f40a5846d025a 0x7401a82c90502 0x36c31880d90dae)) (q (w 0x14405380c50182 0xa740158003055a 0x6c01a82b9043a 0x9b4137809100b6) (w 0xb9c17080028123 0x3661568051044e 0xac17380030c5e 0x752048c0910f5e)))) (q (q (q (w 0x36e04880ad0056 0xfec06c80ad048d 0x11b406d805b0006 0xba4015c02b0122) (w 0x36604388ca8123 0x181206dc0d50449 0x35419740e181aa 0x37606a80dc81f7)) (q (w 0x21f2096c0d50ced 0x35413a413181aa 0x64606a8918827f 0x12c2089c0d50225) (w 0x35444741d581aa 0x7ae06a83a483bb 0x180a0fcc0d5128d 0x354129421b81aa))) (q (q (w 0x43e06a810e8447 0x157a06ac0d504f9 0xedc429422587d2 0x76c10b82130ec2) (w 0x1f72115c51d0726 0x1c3211dc7930056 0x93610a8217081a 0x94e10a82110b15)) (q (w 0x1472133c3770631 0x84c1334275849a 0xe243924267842a 0x85c10881ca84fb) (w 0xa4e1f7855e8397 0x6dc2ad83c103bd 0x157c0db80f50abe 0x3d62ad8155040e))))))) (q (q (q (q (q (w 0x14d20e5c1cb0aad 0x173a07ac4e901ea 0x154a14fc2130422 0x1ba42a842a18b9e) (w 0x9a40e542a78762 0x81c0ca82a70312 0x156428e855b09d2 0x93407a82930456)) (q (w 0x3d607a851d0526 0x84416c82f50aa5 0x72e2a783fb042a 0x7aa07ac0f50abe) (w 0x1bc2af420784d2 0x156c2ab82170422 0x9362f2855680df 0xa9e10982110541))) (q (q (w 0xf1c1b342c78ab6 0x1474163854d04d6 0x3d4206806503b2 0x68c06e42c980de) (w 0x9a408f83290d62 0x15440c481ca823f 0x47c28e84130abe 0x68e07a819504d2)) (q (w 0x76c0b5811301e9 0x44e03782c90346 0x1dc18c808f0aa1 0x68e10a82130e36) (w 0x68c023c0470ab1 0x3d408987e90ab6 0x44c10a82170e22 0x85410b83ca8347)))) (q (q (q (w 0x68e0d182748397 0x68c134882f01e9 0xa842a6406f80de 0x156c109821100de) (w 0x1fa42ad8113008e 0x84416c40478526 0xa7c11f406f842a 0x3d62a980470a0a)) (q (w 0x44e02382890a09 0xeac27483110ab1 0x11c28281130762 0xa7c2a68057049a) (w 0x141407a851d001a 0x157a07ac553008e 0x153c2ad80f507da 0x9b404582b281eb))) (q (q (w 0x3d607a82c70a9a 0x94a089c05f030d 0x62c09841a387da 0x35c33a8125077e) (w 0xb1c11f40d782e2 0x154a092c0470a0a 0x62e2a7855f0346 0x1474209805f04cd)) (q (w 0x153407a8551024a 0x68e02385050316 0x155a0edc1250455 0x156413787330896) (w 0x1474209800d03b6 0x153407a8551024a 0x68c274855f0316 0xa9c2a680350ab6))))) (q (q (q (w 0xbc409440f58ab6 0x30c24282990fca 0x141402f80a5015a 0x1002092c07d008e) (w 0x153401c84e902a6 0x19140108535024a 0x2940618485015a 0x11c282805f00fa)) (q (w 0x13a41d8855a824b 0xa120a9c0390253 0x4940a9854d0532 0x29401080c3090a) (w 0x84402f807d0c8a 0x49602385050426 0x155c2ac815909d1 0x14141dc83b5077a))) (q (w 0xbdc16c4153808e 0x84434080c1094a 0x4942a783f3042a 0x844449415981ea) (w 0x4942a783f3042a 0x5660ac854d01ea 0x5640c5c2f50abd 0x92c1250a9e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098310),(1,1753174),(2,5963300801112129927959924936359976),(3,11677450286),(4,6612357719400096767539256075337800),(5,8671010163818981802098),(6,516155),(7,15436537953),(9,1277980),(15,100615851294873),(20,127005874454574),(21,14161666199),(22,96217536315537),(24,100065222270992),(27,1908873),(29,62266542601553249636319264),(30,8486484176836486152307),(31,15704932475),(33,129206173802666),(34,13960339627),(35,548919),(36,8117382631936224346265),(39,968388282986971311),(42,35666521691356002297102355),(43,13893034107),(46,36574175471427284665638967),(50,15704481907),(51,12416393279),(52,1035941726299537583),(53,124807254859944),(54,7969808679346279465096),(55,64877092331587),(56,974903),(60,4243161000257375363101),(61,121506236358689),(66,118211393020058),(67,10537099379),(72,972895730905170071),(74,14832607381),(75,10470162465),(77,524351),(78,968376736504094875),(79,102815948423322),(80,981870487116668955),(81,10470228001),(89,113256207884352),(90,549502383840280631),(92,1058445980138340519),(93,436897547668365329),(99,986391685038006387),(101,1040455773099253926),(103,96218006110353),(106,69823804979456633365512366),(107,70730683667476109621117042),(108,707130020401627198),(109,14228750536),(110,12081004712),(112,119311441690777),(113,127008761110703),(114,14429921343),(119,126454307012641),(121,8080583716078418067488),(122,933955),(125,14832853192),(130,2474746159650508610282520186388512),(132,571996610391591634844800704626),(133,47834125041696),(135,12550791322),(137,120410953146482),(138,8486484154293007827007),(139,129207784300717),(141,118210050842688),(143,1058472918575865970),(146,10536886339),(147,927820695592099855),(148,11677851715),(149,121502545150032),(150,120410617757896),(151,15436013623),(152,8523238036351483216022),(153,12550529088),(155,34760712756848120325087279),(159,986406526230118514),(160,819738700904136727),(161,100612830650426),(162,117269494288334069109948482),(163,8523418198480667705551),(167,528136512374640449199211136474513553014818),(168,102264782405665),(169,7449731139),(171,7416487435122425118868),(173,837753097937174585),(174,134704872964285),(176,963870386352750737),(177,83569393803297),(178,1098993770350174322),(181,128655411290235),(183,129207314866290),(184,100617462112370),(185,968391028141899890),(186,102816619585650),(188,71032029764229323174502515),(189,7600842263874777890858),(190,639039),(191,8486430111096808144983),(192,128655343706176),(193,8523229028602338467990),(194,69519949927283933579821103),(195,120410952876146),(196,8338914727845095194738),(197,53332287348803),(198,1053962171786838080),(200,127008023109782),(203,1035927976296177703),(207,8634116658627051675711),(211,102266795671609),(216,8523359635189950996526),(217,819738702582046743),(221,65892213201728762660192288),(222,12214730809),(224,1053944577856069660),(226,8486484154293007597631),(227,101717040857255),(228,8634112174265387573287),(229,549504033443307570),(231,304564381902401096526481186848),(232,4243043903368260198426),(233,4501298320399321505818),(234,12550856872),(235,69520835334979470712504367),(236,14630740083),(238,98967926169768),(239,12617998496),(240,36574175502955779451183151),(241,79170743304224),(242,14429937839),(245,129207784661199),(246,15772377275),(248,1058472918575825010),(249,129208052793519),(252,824257699667894444),(253,851216066922536992),(254,10200817688),(255,1062978720179241074),(257,11812593830),(258,544988887064903712),(259,1058472920723611762),(260,2474753587291223978450729214271520),(268,1040432681274695833),(269,1058466322848104590),(271,20273181399470013918718412642582978592),(272,14564376781),(273,1058472920589369458),(274,7986896963),(278,1040455773166624883),(279,9039972078437486870642),(280,129207784308911),(282,134155586650226),(285,127008090284239),(287,102816619053134),(288,1053962167827308577),(290,119859250683968),(291,13893157024),(292,1035945575864393792),(293,127008761258150),(295,977394931881607310),(296,1040455773166624918),(298,134154512908402),(300,4361089480953107879933768672477198),(301,129205234262173),(303,1058459723630903360),(304,6862891418540984459346),(305,134704066871402),(308,129208120270962),(313,15705333875),(315,129207784546474),(316,995409330659524750),(317,15705260155),(318,1103510009931546680),(319,102266796171322),(321,549504033309048879),(323,118211795902578),(325,12148154512),(326,981870487184056384),(327,11745337497),(333,120410819158130),(334,119861130453107),(337,100617059360865),(338,3712052372728416219391132348710929),(340,12416573609),(341,7986896960),(344,120410953392282),(346,1058448729051447410),(347,124259244089458),(349,986405979695562867),(350,12282208409),(351,1062978720179503218),(352,124259378307186),(353,119859250684016),(354,8523287577596651708530),(357,837770147146154099),(360,128657491705979),(367,531473140380385302),(370,100616052613262),(383,1099002568590942322),(384,8375353294700285845542),(385,1099002566443196530),(387,842273197286178931),(389,436884901674221593),(390,842274297670320242),(395,70730203781850436070662176),(398,14698537110),(399,1017928976990388338),(400,120410953048178),(403,986407080079573106),(406,15772377245),(408,14698496157),(412,1099007517198532722),(413,10335993871),(414,508960090381475872),(415,517963990832963654),(416,531483586009358398),(417,463918595744325646),(419,1058472918307479666),(420,53332488683552),(422,53332220182560),(423,1017933376915914866),(424,129206509420719),(425,129206509478058),(426,194621209395299),(427,15772016806),(429,15705358563),(430,12215058489),(431,569518312129286171674941251630),(433,129207784628407),(434,3837386685927263756335),(441,124806247628911),(442,4169256924873861890073),(444,1035923579995078718),(446,14362271859),(448,15436013683),(451,986405978688839795),(454,102262836715616),(455,118210050842738),(456,15638003880),(460,69519950026376870955065394),(465,12214788211),(473,15435948096),(479,103366643867762),(481,102265051283517),(482,842273747041992818),(484,15772287183),(486,4464621008333423632416),(487,1103502318786551962),(490,1058473471284396146),(491,1058448728984338547),(492,842273745968218226),(493,119861331779699),(495,508942495175229478),(496,542264285204920222572702072854),(497,113810192122001),(507,120960977658039),(510,123314861355260900778098742),(512,453131393155261185790444830734),(513,1058466873409724530),(515,4464580493531110973495),(516,463919145969770518),(517,67078128926767),(519,1035941171509780551),(522,837769594504372278),(523,15436046432),(524,3947959048583220944910),(526,8486344547653704138866),(529,8670965121224363294874),(533,517962341498273814),(534,8338910223695779127410),(540,11745337494),(541,1040449725315547311),(542,1751936541212688390),(543,819722210109145150),(544,7895751452434283102240),(546,963865987970179135),(548,684626315714240545),(549,4501550551669362114607),(550,837755300651688018),(551,3350823),(552,544971292731129894),(553,981847948068053054),(554,941349639705297048),(555,3187015),(556,1286289),(557,10469965857),(558,4058639516323945988113),(559,100063746310208),(561,963870386151424142),(562,9664659489),(563,15705358447),(566,1490998),(567,981886983012835361),(568,102265050841121),(570,436899197002973213),(571,103366643761295),(572,6862873395895801954336),(580,117657408823312),(581,516143),(590,95667712679960),(595,129207784177818),(597,1053962169773678616),(601,128657491189824),(620,4464404833902378016800),(623,119859250684024),(626,6973414248747798872089),(629,963885227343355936),(633,15705161839),(645,67078129041455),(648,4169401059855294529565),(656,117660227149882),(657,128655343607866),(659,4746653365563557767140825700384815),(688,117661569572942),(697,119861129699418),(705,128657491189872),(707,88518739329040),(708,113259361976353),(721,1035894992423862319),(729,549504032168222767),(741,1053921484755968033),(742,15772385499),(743,508960089509019718),(744,15436726383),(745,414381198463688733),(747,10738704526),(749,12550791325),(750,927841585306673206),(751,15436464239),(752,292764765259038737),(753,3800470679781707800623),(755,119859250684011),(756,14429692057),(758,126451421356128),(759,126454038577241),(760,10201464921),(761,118208037330977),(763,119859250684000),(765,7986897008),(767,100616052621465),(773,508942496047685664),(777,981870488190722141),(782,96217804783761),(783,85769423659067),(785,13825605713),(786,126456051982448),(787,64878904459323),(788,15436013680),(789,7449870383),(790,436896997979717657),(792,14362787959),(793,15436529783),(794,761200153763561526),(797,113261912113209),(798,15772115122),(799,102266258858047),(801,981897974974726225),(802,118209782169742),(804,118211527385238),(806,4464643552723061112888),(807,544997684231733304),(811,436899197540114461),(813,113811198836890),(818,927825092632346656),(820,120409074057386),(823,6899906535768877908119),(826,1040432131183337622),(828,117659958714422),(830,12214599737),(831,14362271840),(832,13892845725),(833,13893066912),(838,549505682576826430),(840,11745362074),(841,120409141239978),(847,10201727009),(849,120409073827982),(850,12550791334),(854,11745312918),(855,12550791318),(857,1035941172181123134),(860,113260167282721),(861,12214788192),(864,1053962171786944566),(866,1040432130981970062),(867,1040443126635159694),(868,463901001410535438),(869,118210050629785),(872,113261375512640),(874,963870384003596350),(875,15704899695),(877,14295900304),(878,8486484158686758821927),(879,8671005645374336917646),(882,102816753819802),(888,571996609764109536384279568406),(891,1035927977369919527),(892,549504033309188158),(895,15772434587),(901,13825335343),(903,85769423691809),(904,6604483882421463040082),(907,96218408771726),(913,9664077871),(915,14765744330),(917,129758144454826),(918,972895730905194646),(920,4169401059852140388369),(921,1040449725315760270),(923,4464621029224748613657),(924,14698070158),(925,118211594494102),(930,4353868498943659786262),(931,4464621029226963197977),(933,1035928531555958934),(935,10738679953),(936,508960090112655377),(938,65894057876123486882488358),(941,806210858115325990),(947,292766414593589277),(948,553978492321464352),(949,927820692370874383),(950,968389930844643440),(953,8560329705972183711912),(955,120409141239986),(956,549505682375499838),(957,4464548950739855573017),(959,4464643538427195088921),(960,113261912383542),(961,1040449725517127830),(962,896281202939060246),(963,12550856879),(966,129207784661197),(975,14429659281),(978,1040432681274720431),(980,13892796566),(987,299617156619161784526542594073),(989,436899747295928345),(991,549504033309073455),(993,15839617250),(995,1058472920455176334),(998,8080642294215360282803),(1000,4243215057748501389391),(1002,436899196600541213),(1003,396364601467854870),(1004,8523413693231168676015),(1008,103916399558768),(1012,516151),(1014,4464643538427194843158),(1017,436899197137412125),(1020,4169459600052776476686),(1030,15436537920),(1034,10134413408),(1035,12550668445),(1037,549502383840256055),(1038,126455515504777),(1039,544988887400505376),(1040,1040450275608436886),(1043,129207382007995),(1046,117658214129692),(1051,4464621025927757422624),(1052,113809990828177),(1053,1035947773545898086),(1054,129204428857489),(1068,8523413693780991590574),(1076,102262836715584),(1077,1058466322915647630),(1079,35667554925223303646330918),(1083,963872585039945786),(1085,1040432681274695830),(1088,10201276503),(1089,14362542169),(1092,508960090113040416),(1093,12282232985),(1097,4353827965996922167366),(1098,508942495779250208),(1099,436899747497443360),(1104,1040449723772100783),(1106,127008760987814),(1109,11745362077),(1110,1058472370632253582),(1112,102816485359770),(1116,8486430115490425069607),(1119,481917598943272974),(1121,128655343706227),(1124,1035927977906790439),(1125,67078129041470),(1127,15772377231),(1132,10738647185),(1134,1053955574985613390),(1135,1053944575439527979),(1137,96218006134929),(1138,128655343706232),(1139,128657491189880),(1140,61579160985625),(1141,83570400698401),(1145,12214788208),(1148,927825092632322126),(1152,14362271856),(1154,128655343706224),(1155,1053968769125146726),(1163,118209782218897),(1165,14429905056),(1168,837748703783444496),(1169,837753101829955608),(1175,118210050842799),(1176,62266542407908912563437600),(1179,102262836715632),(1180,14362214489),(1181,102262836756595),(1185,128655343706208),(1194,102816619552921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x147417b89550949 0x14d410084e9001a 0x56644980470a0a 0x153a092c1250aa5) (w 0x1474274892f02b2 0x34219817d0402 0x141429a82150422 0xfcc0374159808e)) (q (w 0x173c2ad406f81ea 0x72e0e580f48347 0x1532037c18b00dd 0x84c10880570346) (w 0x72a0c5c0470a0a 0x154c0b4818b044a 0xfc41bd418b81ea 0x68e07a82170422))) (q (q (w 0x1ddc45881f501b9 0x10340ec851d011a 0xa0c2ad41cb81ea 0x19d427481cb044a) (w 0x3f406f81a30aae 0x17c0c581a9035a 0x3d40ac806f0a9e 0x1be2a980470a0a)) (q (w 0x6434884550089 0x3b436280590406 0x153409480390cea 0x11c282812502a6) (w 0xeb42ad401980de 0x642ab404780de 0x10a42178711008e 0x3d410a821700de)))) (q (q (q (w 0x11e00e82be8033 0x13042e9828d0a79 0xcea037c25d061e 0xe3207ac1d90116) (w 0x1734192807b08f2 0x1940ec80f500b6 0x108c413407b881a 0x9c403d8123011e)) (q (w 0x10fa03dc06503b2 0x30c48b40f583b2 0xf5413e823481fb 0x5a406f803f04d2) (w 0x4961f781990336 0x2082094c18704f5 0x9da0a9c0db0446 0xadc0a983a7008e))) (q (q (w 0x4a6094804784d2 0xd241a6832b0c85 0x64012843c82a7 0x177c319850a82b3) (w 0x340a1418b826a 0xc43b84088287 0x72e02882de8347 0x34299815b0c99)) (q (w 0x14820adc09b0866 0x3c29241db801a 0x8063f4800d0a02 0x1440ed87d70005) (w 0x77438b864501ae 0x67c10180330d8a 0x80431f80ed06ae 0x3404d87e90a02))))) (q (q (q (q (w 0x35c156825481af 0x7740b887a5031e 0xd5c10186c5033e 0x140410080ed0066) (w 0x26c31f87e9001a 0x89c3a2852481af 0x1440018877070a 0x21ec10c88a1020e)) (q (w 0x34c21982a903f2 0x1fa428080e701a2 0x3406b809b0c7e 0x16402f81a2820f) (w 0x35c07381ab00a2 0x26c31f87e90a02 0x26e006852b001a 0x39443b815b0285))) (q (q (w 0x41c295809b0386 0x1fa4006850101ae 0xc3407581d4801b 0x7d4063409b801a) (w 0x122c04d81b1053a 0x3440ea409b801a 0x122c00681b101a3 0x19bc08c80dc81af)) (q (w 0x3ac1df80890326 0x5940ba830d0352 0x26e006809b01ae 0x26c02f80d10261) (w 0x55c12b409b801a 0x3ec06483090c92 0x31c08080950126 0x71401380f107ee)))) (q (q (q (w 0x107404e881d0c8a 0x17c48d81e50356 0x24e04d800d05aa 0x8401387f908f9) (w 0x2ac245817d086e 0x24c27682290286 0x2240be848b09ee 0x13e204ac09b001a)) (q (w 0x2540d2863d10de 0x8a400684370866 0x122c27b809309da 0x25606f817d0136) (w 0x127204ec6a30019 0x13fc02880590fda 0x8a421980950356 0x122c27b809309da))) (q (q (w 0xc0a049c17d0136 0xf141ad801d079e 0xefc04482b5022a 0x24e049809b001a) (w 0x24c07381d50019 0x24e049800d0d4a 0x24c03380e50889 0x22400640958fa2)) (q (w 0x24c07280028137 0x34608e800c818f 0x14406e87850589 0x10cc0d883d90dca) (w 0x24c063809b01ca 0x35e245800d0232 0xa041ec809d06bd 0x31c04d800d02fa)))))) (q (q (q (q (q (w 0x13dc11481cb0916 0x5f421982fb01ae 0x24c033849d018e 0x122c27f80d10916) (w 0x13ba033c01501a2 0x340be8387012a 0x122c063809301ca 0x26c00683c50156)) (q (w 0x25624584f700ce 0x6c204ec1e70019 0x2740d08095013e 0x19c1e280e50916) (w 0x25600680930136 0x24c0f381a10d5d 0x25404d800d00ce 0x232c006c7e908da))) (q (q (w 0x24e102857080cf 0x24da04ac00d0331 0x241204dc1d903da 0x276032803f02ea) (w 0x11c0ba87870e95 0x109204fc09d00be 0xb3c25a839b09ca 0x99406d80e10582)) (q (w 0x1cec07d812d0b36 0xb0c3b685c3064e 0x27402f8547013e 0x26e04e809b001a) (w 0x9a41d382b701a9 0x170a04ec11f03fe 0x26c04e85470732 0x11da04fc63d02d2)))) (q (q (q (w 0x27c36f80170086 0x160c0ec8123013a 0x23cc46540178136 0x30c0ef4043801a) (w 0x1eec105861303d2 0x1454178800d036a 0x26c2f084948137 0x166c25a88eb036a)) (q (w 0x342a380070a2a 0x134438781528137 0x166c2a3809b0d96 0x82a04dc28105e2) (w 0x27600685470786 0x1aca04fc46700cd 0x8420040c3801a 0x34600687b6818f))) (q (q (w 0xb0a06ac00d09b1 0x3409e4017802e 0x396006813a81af 0x83a073c00d0271) (w 0x3410640f1801a 0x406006819a81f7 0x672083c00d0415 0x341a04115801a)) (q (w 0x600c80008233 0x1a08ec00d0ef5 0x343784007801a 0x160068004825b) (w 0x1de2098c00d0ea9 0x343464139801a 0x41600681048277 0x15209ec00d0895))))) (q (q (q (q (w 0x340a74055801a 0x53e00682828287 0x5ea0abc00d06f1 0x3437c415b801a) (w 0x6600c814482cb 0x10fa0a2c00d0309 0x3410f4171801a 0x36600680d882f7)) (q (w 0x1b520bec00d08a5 0x3405a4185801a 0x3d600680f4816b 0x168a092c00d0249) (w 0x224087400d801a 0x63e2c18066821f 0x18940abc06902ad 0x1c37b81008327))) (q (q (w 0x4fa0ccc6250a2a 0x5c033408f811e 0x66e0b48094827f 0x12d40f4811d0b85) (w 0x166c2a3805b0d26 0x64a047c321011e 0x18a4033411d847e 0xa0411d811c8327)) (q (w 0x1c3c36588ea823b 0x4720cec59b0a8e 0x1f8208ec08f002e 0x5d40d683bf0c6a) (w 0x170c1b888f307de 0x8f402385bb0232 0x4742b6808f0b1a 0x17440c9411985da)))) (q (q (q (w 0x47400b8119046e 0x26a08cc08f05da 0x134404185db07b2 0x6742cd808f02a6) (w 0x20e2b6811905e2 0x9443c18287028d 0x8fc479801702ae 0x23c08c80830502)) (q (w 0xa0411f80688107 0x1a40de819880d3 0xa0411f808300a2 0x21641b9804280d3) (w 0xa0411f808f002e 0x13ca034c1e500d2 0x10a04dc5d1023e 0x1a404d808f002e))) (q (q (w 0xef4047813e8087 0x1c47980690ada 0x10e041805f0086 0x1dfa02ac3fb00a9) (w 0xfec08a406987da 0x23e09181f08107 0x78204dc3eb01a1 0xfb40bd40d1875a)) (q (w 0xc740158322822b 0xd3208cc26d0116 0x6bc083411d8cf2 0x4fe0ec8066823f) (w 0x238a031c0630d3d 0x2c40098063015a 0x2c612f853680c7 0x18c00383b111d1))))))) (q (q (q (q (q (q (w 0x54e056868080c7 0xebc00380b10a89 0x2c62a383b10756 0x25a0abc28f012d) (w 0x1c1de848702a6 0x54e03181fd02ae 0x2fc340828f0da1 0x2b40fe809702a6)) (q (w 0xebc35c406380c6 0x9a418f41538e1e 0x1c455815282af 0x54e05680b10e16) (w 0x4c056802f0bad 0x18c05680b1016e 0x84053406382a6 0x106c090872a8163))) (q (q (w 0xebc2c6417b8b9a 0x60c43d41938ac6 0x67628884bc8307 0x19a0cfc3f50c4d) (w 0x9a43b941a180e2 0x69638580668347 0x189a080c0510201 0x1b7409841a98762)) (q (w 0x6ae23780668263 0x6b617683db05dd 0x150c24880bf0b2d 0x52c08181dc8363) (w 0xebc2cd41038292 0x16c46c80968297 0x8ea0dac0ad0146 0x11640da41c385e2)))) (q (q (q (w 0x7142f9869e838b 0xeb403341b5836a 0x6fc014835c838b 0x76e22c869e8397) (w 0x14f429b80b304b1 0x116426741dd836a 0x2de2a285cb016e 0xd1414882270855)) (q (w 0x66c01f41e1852a 0x3e407b80e68337 0x3de1d5806681cf 0x19a07cc37d00cd) (w 0xb4403341e5848a 0x7b644a85c283cf 0x66e0dc819b00cd 0x90c00484570031))) (q (q (w 0x261a4834d067e 0x163200cc7d9000d 0x40c43d41b9822a 0x167c09d859a8207) (w 0xbd40dd413b8b2e 0x3ee0f480fa8377 0x61aa800108d1 0x40e07681830205)) (q (w 0x8220c1c1c30005 0x3b416541c38e16 0x147c0b2852e83e3 0xbc411d852082cb) (w 0xbd411d800283eb 0x80608281f985e2 0x7d40d381050a49 0x7d60af80f0820b))))) (q (q (q (q (w 0x38a081c103000d 0x19a071c00704d2 0xea40ff42038a46 0x3ac1ef80dd021a) (w 0xd320ffc34701be 0x42c001420b8a42 0x83614d81568217 0x170a082c1050a5d)) (q (w 0x19a107c5bf0756 0x21a403342119276 0xcf419284028427 0x38439680da842b) (w 0x5c620a8170842f 0x1a0a5c14b0ac9 0x884111421986a2 0x2de05b8598843f))) (q (q (w 0x7aa000c0cd0001 0x24410b40cd8602 0x24606d823301c2 0x60a061c12f0185) (w 0x177a070c349103e 0x1bfc253418383e6 0x5ee0bd8006842f 0x88604582710575)) (q (w 0x220c178823b0bdd 0x8960bb82348447 0x1a090c121000d 0x3b400341498292) (w 0x89e09a85de81db 0x1a019c033000d 0x3a400340398072 0x8a609a86d681d3)))) (q (q (q (w 0x1dca115c357000d 0x13c0034233826a 0x8d609a8858809f 0x1a11bc6c5000d) (w 0x1ab400342318462 0x90e41e8006847b 0x1a067c0cf000d 0x45c003424d8cb6)) (q (w 0xb60168006822f 0x1a084c1350211 0x22ac003410f821e 0x56e09a815a84a3) (w 0x1a0bfc13502fd 0xa8c003417982f2 0x32e065800684a7 0x1a12ac28f000d))) (q (q (w 0x10e400341f383e6 0x96638b800684af 0x1a12fc43b000d 0x4d40cc42658c3a) (w 0x4d609a81a28333 0x1a0d1c1f1000d 0x6d400140078d8e 0x99e01a88ac83e3)) (q (w 0x20e02880df0105 0x19a136c4070005 0x76409781950306 0x30434041838232) (w 0x1744097821284eb 0x31404580ce8427 0x22540fa89231242 0x76404384710e8e)))))) (q (q (q (q (q (w 0x1494295852f038a 0x189c10981b7025e 0x8440c185d1025e 0x21e09781830ba2) (w 0x146a067c19503e5 0x60e0ca81a7112a 0x33c0c1840703e1 0x14bc299851b0716)) (q (w 0x9120c1c5250a56 0x152c1d981390232 0x4bc00641c58a86 0xf3408c82c283e7) (w 0x7ce06781c503e6 0x9ac198864f01dd 0x844327883a8423 0x9ac1984211836e))) (q (q (w 0x3410882c30e1e 0x8460f8812f05ea 0x17b403380cd0bed 0x8442cb859b032e) (w 0x654067822703e6 0x53a066c1c5025e 0x65e2e18155039e 0x33c0cb81b504cd)) (q (w 0x60c0e280cd0b72 0x7d424640cd825e 0x91410a84408307 0x151c059853700ce) (w 0x4be2e8812f0a7a 0x3520cbc895019d 0xb0c2e683330c3e 0x62c0db81970a5e)))) (q (q (q (w 0x33c0668087025e 0x924068412f832a 0x20ea068c5430a8e 0xb0a077c0ef065a) (w 0x3bc02e870f065a 0x6d40f880d10186 0x17606680cf025e 0x166c2b285ed06c9)) (q (w 0x4bc0f8805d0b2e 0x62a02ec0cf019a 0x16e42998195039e 0x30e2a585c302aa) (w 0x9402a80010bc5 0xa5c06181f10686 0x15c42e185b91192 0x33c02e85330b3e))) (q (q (w 0x21c1c98195019a 0x960b980908003 0x99202ec8950585 0x11c405f848100fa) (w 0x86a043c5250a36 0x41401c81d90116 0x8e410c40918a36 0x2617a8008817f)) (q (w 0x30e2a5853d0a76 0x128c0a081e10c59 0xbd444b828d04ea 0x6542a5853d0a76) (w 0x6e42c840cd8072 0x9d40308256819f 0x1612077c19501a3 0x45426a40cf819e))))) (q (q (q (q (w 0x33c15782610fe6 0x742067c003081a 0x28606784c90142 0x46400180cd01de) (w 0x65400080710122 0x2482048c001017e 0x3c40a6815f0486 0x146c0d3852f02ca)) (q (w 0x130412a84a2817f 0x14ec4448475060a 0x14f42a380b30a6e 0x189c05f40cd8a96) (w 0x33e0388091032a 0x52c47c83af0be1 0x11643118255069a 0x1e400940ef8296))) (q (q (w 0x334067819301de 0x1c404880bf02f6 0x20dc29b4013832a 0x152c29e80798a8e) (w 0x4840bc822a8123 0x67a00dc24d0036 0x2b400d808702a6 0xf3429740138026)) (q (w 0x4c00dc5330a36 0x222408c80c2810f 0x151a05fc2f50122 0x21c00980710352) (w 0x3c409b881a8187 0x21c00981b7081a 0x53c2e140c38186 0x4c03880c3019b)))) (q (q (q (w 0x362043c087081a 0x1c429784710762 0x18aa061c0870026 0x30c313806380c6) (w 0x4e043801300e2 0x55c1ae82e70259 0x654023805100b6 0x21e000801304d2)) (q (w 0x59c11e80c500c1 0x37405c86ff042e 0x9a408b80cb01d2 0x534185854a80c3) (w 0x8c4043859f0972 0x9a4030804700b6 0x18600981950002 0x424023401b8036))) (q (q (w 0x7ac0f2408784d2 0xc038809104d2 0x40098061010e 0x73408340b9832a) (w 0x92c06f806708a2 0x1c4106878d01b6 0x654000801304d2 0x6e05c81b70036)) (q (w 0x6dc00d805d00cd 0x6e03080710172 0x87406983910269 0x55c1a782b902ee) (w 0x21c134870b03d6 0x152c0f6806080bb 0x1540ac80d68173 0x36c12580df0286)))))))) (q (q (q (q (q (q (q (w 0x81c106878d0c76 0x55405c806709be 0x152c27085af0b86 0xc038801b0a66) (w 0x184134805d010e 0x6e0ca80010026 0x81c059812b0b99 0x14f417a80130002)) (q (w 0x8ca02ac01b03e2 0x9a401b83d501fe 0x152c02a81e4806f 0x4030805d00e2) (w 0x71a02ac013032a 0x37c080807300da 0xdc00d80ad00e2 0x654000801300c2))) (q (q (w 0x1f0c117822480bb 0x9a402e88a501a6 0x1760ca80010026 0x1b634f81610145) (w 0x6d410f81b700ba 0x4c0ca80010036 0xcb415c407380aa 0x6bc03a804b02ae)) (q (w 0x116c05e81fd00ba 0x87c02a80730b3e 0xdc00d81b5015a 0x654000801300c2) (w 0x230c1fa809e8003 0x230c05a40138002 0x3dc2a2401b8002 0x446180378a8e)))) (q (q (q (w 0x344050404b87ea 0x9cc11685230232 0x654009800109e6 0x962009c01b0096) (w 0xe412680a90106 0x6c279852302da 0x400980ad03e2 0x6e11480668027)) (q (w 0xfd400088c30026 0x12e00082028027 0xd6c1c5818904d9 0x14bc28d8013120e) (w 0x429685e711ca 0x1440924055832a 0x447280130252 0x148408c89308027))) (q (q (w 0x179c0d380550026 0x14b40ca85250096 0x65413f852f0002 0x12e0a3823a8027) (w 0xccc040804902ed 0x40ca8241007e 0x5442388067015a 0xfec00085230a4a)) (q (w 0x27a009c01303e2 0x992024c0710002 0x41c0f781c10102 0x2dc44a81f50926) (w 0x241420882d1036e 0x12402ac18111ca 0xda024c0130002 0x166201bc0710002))))) (q (q (q (q (w 0x83c1d581b70402 0x401b806709e6 0x93a01bc04900e2 0x97c02782470082) (w 0x13e01c82390476 0x13c06883c301a9 0x40ca81a109e6 0xdc00d85c30a8e)) (q (w 0xde02480710002 0xdc05b807101ed 0x6c12840498002 0x2b402485470e1e) (w 0x1540388001006e 0x4ea000c0130002 0x42368057001e 0xde000846c8027))) (q (q (w 0x1262cb81390b3d 0x1b6c02680fb0131 0x10406482790516 0x44022824d029a) (w 0x964003814900b2 0x3b40148103046e 0x460098039006e 0x3b401982590499)) (q (w 0x44056846d0026 0x21ac14640118002 0xd340178459052a 0x14f407081f903c6) (w 0x1ccc27540298026 0x4c13783c9006a 0xdc02b80110b66 0x1bfc3d440298052)))) (q (q (q (w 0x9a413183390056 0xbe009802b8726 0x15c00880290199 0x17c0634029806e) (w 0x17ec1be81550f8e 0xbc014842f0556 0xa60098011006e 0x42017c05f0321)) (q (w 0xdc01480570036 0x88c15e844c8023 0x4642b9837105ae 0xbc008800307da) (w 0x122200dc013006e 0x20b403e88390ea2 0x4642b9801b0cae 0xfb42a5867f0b86))) (q (q (w 0x4c01b802f0006 0xb9405140118022 0x1641f1401388b2 0x1a0405680970146) (w 0x4008846d015a 0x6e1d880f88023 0x5c2014c05f0f05 0xbe00880010f02)) (q (w 0xd6007805f0345 0x441398019001d 0x64129822a8033 0x8f200cc02f006a) (w 0xbe01e805f0116 0xba016c0590059 0x4402f82cb01da 0xe3407c80010a1a)))))) (q (q (q (q (q (w 0x6600880190296 0xc1405480c50945 0x152c44480210ed6 0x64385853703ba) (w 0xbe01b805f0022 0x100201ac14f0031 0xbc0aa803500f6 0x17c00880190e16)) (q (w 0x233c322402f806e 0xdfc1b140358116 0xd402f82cb035a 0x37c1654035806e) (w 0xe0401a88df07be 0x6401783e90556 0xea017c03700be 0x3c01b40358022))) (q (q (w 0x230c11081d88073 0xfcc0088019034a 0x1002017c02f0006 0x17c01080270e46) (w 0x1c2c2fd86268077 0xbc008852f0032 0x1c2c152848c805f 0xf62cd81550aca)) (q (w 0xf2020c7670991 0x149402f804101fa 0x554000850d0022 0x64017859b0a7a) (w 0xbc2cd838d0036 0xcc08140198032 0xbe02f800f0037 0x22242b0403d806e)))) (q (q (q (w 0x16444080f303ce 0xcc081800704b2 0x13cc076803d0006 0x6401c803701c6) (w 0x177408e40078022 0x246c060806e8067 0xc1419384a30a76 0x17c023854505e2)) (q (w 0x14dc281854b1112 0xf600880010a36 0x82431180fd0069 0x554008870b0ae2) (w 0xf401b805f0252 0xd601c8019000e 0x113c00280e71129 0x69410483fd11be))) (q (q (w 0x4a40238035052e 0xf40aa803700be 0x1c38580190002 0xb5401c83710022) (w 0x44059810b000b 0x141c33c8888806b 0xde00280110002 0xf600888dd0f7d)) (q (w 0x11600881ff0015 0x4400c8561007a 0xf414b820a807b 0xe40028035006e) (w 0x106c3e1404d800e 0x74a027c2690b9a 0x2a4055858700ee 0x16fc45f845d0042))))) (q (q (q (q (w 0xa5c0aa820511be 0x15410288e480ab 0x64008870b009e 0xdc01e82970006) (w 0x1c01c8005006a 0xb4402a404f809a 0x64026804f008a 0xf400180110e16)) (q (w 0xe40028035006e 0x2204444404d800e 0xdc01e804d00b2 0xd400280030072) (w 0x116404e4005800e 0xb425a800f0396 0xbc00182050c46 0x1428a80110b86))) (q (q (w 0x49c20c40078002 0x1f5426880fd0e46 0x11c2c685bb04ba 0x428a805f0226) (w 0xb6008856d0a5e 0x1164055808b0c25 0x8141a48623004e 0x24e400185c30022)) (q (w 0x640038039005a 0x1164311402f800a 0x12d40df8205013a 0xb4001802f00b2) (w 0x151c00c85c30072 0x1c00080050a2a 0x105c02440058022 0x1e00280110296)))) (q (q (q (w 0x2c4a1881500cd 0x52c076801b00be 0x4002850d0022 0x102005c0070032) (w 0x1664088815b01fa 0x166c0aa805f008e 0x144a1840a8037 0x11429e402d8016)) (q (w 0xb4000850d0b36 0x1c005801b0cfe 0x428685250a7a 0x160088019000a) (w 0x1e05680270025 0x2e000800508da 0x7c1f680810355 0x25c34f8465075e))) (q (q (w 0x11b40f880110b12 0x2e0058001000a 0x134417280af0969 0x460568459004e) (w 0x151c008888b0891 0x1423680ad0016 0x1609180018002 0x2005c08d0001)) (q (w 0x1fc00040118112 0x660fb80008027 0x200dc1750001 0x96c000401f856a) (w 0xbe3498000805b 0x201ac1df0001 0xc3400040378606 0xf61c380008073))))))) (q (q (q (q (q (q (w 0x2020c3bf0001 0x75400040458c7a 0x1261eb8000808f 0x2026c23f0001) (w 0xf64000404f80d6 0x176183800080ab 0x2030c7770001 0x23c000406b82d6)) (q (w 0x1ce087800080df 0x203ac42d0001 0x46c0004077871e 0x1f640b800080f7) (w 0x203fc6690001 0x4cc00040818d06 0x602180008107 0x10e032801b007d))) (q (q (w 0x4fa043c1db0145 0x141d040898232 0x22e2e6841b04e2 0x19a00cc0190059) (w 0x1efc039402d8bf6 0x225c00c8612811b 0x662c6859b1272 0x118a047c17d03e1)) (q (w 0x9e3a780c5004e 0x8401d81dd0a8d 0x1912010c05f0c8a 0x15c046403b8076) (w 0x29c0da803c80af 0x1a7a01ec08f015a 0xf342864007800e 0x19942cd859f0a7a)))) (q (q (q (w 0x1c9c055832500b6 0x17400e80150576 0x561d1813f00e6 0x5600a83a30111) (w 0x5600a800b01e9 0x152c29c8371017d 0x14fc2a3880d0a7a 0x17600a807b0556)) (q (w 0x1efa02fc08b00c9 0x17c039802106fa 0x17c016801500ba 0x1cc01080f8805b) (w 0x8601681d9002a 0xb600a805d00ae 0xdf401483db0475 0xdc400440298702))) (q (q (w 0x170c2c6857f001e 0xb401d85a70b36 0x8414081190052 0x2600a807300ba) (w 0x3940f4810d005d 0x44004400f8c16 0x46404280188013 0x1c2c11480110092)) (q (w 0x2603980090762 0x5600480110079 0x6605685ff010d 0x1cc00480630029) (w 0x5605680808013 0x2010c00900dd 0x22240004029912a 0x152c18281b50a6e))))) (q (q (q (q (w 0xb600484a30a7a 0xb4001806d0121 0x1c8c3b586c8805b 0xf600d80448077) (w 0x120c22c80a30121 0xc1403b85390176 0x128c29b853d0a96 0xa2016c009005a)) (q (w 0x1cc0168009036a 0x1a42e1402986ba 0x225428a84b5081e 0x840a2816300e6) (w 0xc1ae802d00e6 0x2c1f040458052 0x22542cd81b3031e 0xc318806d1106))) (q (q (w 0x1c2c022835d0052 0xba014c02d00e6 0x9ec3b4832103d2 0xba022c1b50012) (w 0x1f3417f815d0642 0xbe01f806b04f6 0x1260a781b30331 0x12aa02bc8950969)) (q (w 0x240202ec58306ea 0x47c01c405f912a 0xd6c004804701d6 0x7a43938421006e) (w 0x18400c801f003a 0x6c016800b00fe 0xa200cc0090052 0xa200dc009007a)))) (q (q (q (w 0x19a00ec00900ee 0x13a00fc3bd00be 0x6bc01c804101d6 0x7403a835b003e) (w 0xb4039801b0086 0x640048029009a 0xaa003c029000e 0xac40c640198012)) (q (w 0x1cc11a804b0022 0x640048281009a 0x5040cd401b800e 0x1c400c801b0006) (w 0x1c140804d08da 0x6e2a584a30012 0x1cc022814f0001 0x66c2e1401d8012))) (q (q (w 0xc039805306ea 0x1c400c801b003a 0xa04026846d06ba 0x1cc02b8009000e) (w 0x24140804d06ba 0x64114801b000e 0x151a00cc00700e6 0xa04026835d0e6e)) (q (w 0x150c2a584a30012 0x5a00dc0070032 0xd74039816f112a 0x6c0048281009a) (w 0x26c2e14017800e 0x6c1ae88950b6a 0x5c00180730032 0x240038281009a)))))) (q (q (q (q (q (w 0x1341ae807300ae 0x6c00480070502 0x124000857e802f 0xd740398017029e) (w 0xa0402680190c66 0x1342368009000e 0x5e00480070502 0x40a7811904f5)) (q (w 0x17200ec00900e6 0x7400180490232 0x64319835d00e6 0x240038281009a) (w 0x11b200bc0170036 0x5c0048281009a 0x1e0038015000e 0x16c001811900f1))) (q (q (w 0x12cc2a580830e72 0xd200bc0070a7a 0x66039815503f6 0x1c004805b030d) (w 0x554214800e8037 0x8c01880f0801f 0x1592007c155001e 0x314311800f0126)) (q (w 0x5c00380730032 0x6600d80030042 0x294062872301e1 0x14540de809500a2) (w 0x109c00380730032 0x8400b803f02d2 0x1b02005c1190016 0x5c0058073062e)))) (q (q (q (w 0x443a7400b8042 0x660088026802f 0x117a00dc04b0469 0x1cc01082290016) (w 0x14642ee81c2803b 0x6c0a780710d76 0x1cc02d800102e6 0x61400580070012)) (q (w 0x84114800b003a 0x6404b400b80e6 0x2c05681b500fa 0x643cf80068017) (w 0x140c01d85428033 0x7633e81828037 0x13542c887310931 0xf340ce8506803f))) (q (q (w 0x400e801f0262 0x1c00485e902de 0x6039800b0036 0x5fc04581bb003d) (w 0x6403980010006 0x30403e401d8016 0x740eb401f800e 0x6431180010006)) (q (w 0x600f800b00e6 0x16c012800506a5 0x2c13380070012 0x31400b40018002) (w 0x22e42284005800e 0x149c47340178ae2 0x75c0198017001e 0xbc0b4800302fe))))) (q (q (w 0x188c00d818b007e 0x14005835b0012 0x151a001c0730002 0x12cc2a1854b027a) (w 0x7243ad86c0800b 0x14006803f11ce 0x18cc00080030232 0x2c2000c00b00e6)) (q (w 0x162431183430026 0x5400c81b1012e 0x2c00080ad03e2 0x16400880548003) (w 0x380090002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h69 h79 h95 h126 h128 h184
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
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
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u63 Z1562 63),(R (R Z3092 u64 64) u188 188),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u79 Z648 79),Z1958,Z3902,(R u79 Z648 79)⟩,⟨(R u82 Z1000 82),Z2240,Z4034,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R (R Z2641 u119 119) u123 123),Z4121,(R u18 Z1306 18)⟩⟩,⟨⟨Z300,(R u98 Z1739 98),(R u126 Z3222 126),Z300⟩,⟨(R (R u79 Z771 79) u95 95),Z2031,Z3924,(R (R u79 Z771 79) u95 95)⟩,⟨(R u69 Z1065 69),(R (R Z2326 u111 111) u125 125),Z4054,(R u69 Z1065 69)⟩,⟨Z1370,(R (R Z2750 u119 119) u125 125),Z4142,Z1370⟩⟩,⟨⟨Z399,Z1799,Z3327,Z399⟩,⟨(R u79 Z804 79),Z2117,(R Z3946 u96 96),(R u79 Z804 79)⟩,⟨Z1167,(R u63 Z2396 63),(R Z4072 u96 96),Z1167⟩,⟨Z1423,Z2869,(R Z4162 u120 120),Z1423⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1881,Z3649,(R (R Z562 u67 67) u73 73)⟩,⟨Z935,(R Z2196 u171 171),(R Z4013 u124 124),Z935⟩,⟨Z1211,Z2541,Z4103,Z1211⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2990 u62 62),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1628 u64 64) u160 160),(R u63 Z3135 63),(R u1 Z103 1)⟩,⟨(R u79 (R u69 Z658 69) 79),(R Z1983 u167 167),Z3907,(R u79 (R u69 Z658 69) 79)⟩,⟨(R u82 Z1011 82),Z2258,Z4039,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z2647,Z4127,(R u82 Z1323 82)⟩⟩,⟨⟨(R u69 Z329 69),Z1763,(R u63 Z3238 63),(R u69 Z329 69)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R (R Z2062 u112 112) u120 120),Z3929,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2331,Z4058,(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u126 Z2788 126),(R Z4146 u120 120),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z497,(R u98 Z1827 98),Z3496,Z497⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z2151 98),(R Z3952 u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2458 u64 64) u176 176),(R Z4076 u96 96),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z2933 u185 185),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨Z608,(R u69 Z1888 69),Z3774,Z608⟩,⟨Z950,(R (R Z2217 u111 111) u123 123),Z4020,Z950⟩,⟨Z1235,(R u98 (R u82 Z2577 82) 98),Z4108,Z1235⟩,⟨Z1500,(R u63 Z3019 63),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u34 (R u1 Z1663 1) 34),(R u63 Z3139 63),(R u69 (R u65 Z226 65) 69)⟩,⟨Z671,(R (R Z2009 u111 111) u119 119),Z3912,Z671⟩,⟨Z1038,Z2282,Z4044,Z1038⟩,⟨(R u82 Z1331 82),(R (R Z2699 u120 120) u124 124),(R Z4131 u124 124),(R u82 Z1331 82)⟩⟩,⟨⟨Z336,Z1770,(R u63 Z3242 63),Z336⟩,⟨Z790,Z2091,Z3934,Z790⟩,⟨(R u82 Z1115 82),(R u126 Z2363 126),Z4062,(R u82 Z1115 82)⟩,⟨Z1395,(R u63 Z2815 63),(R Z4150 u124 124),Z1395⟩⟩,⟨⟨Z512,(R u98 Z1837 98),Z3613,Z512⟩,⟨(R u82 Z906 82),(R u98 Z2161 98),(R Z3957 u120 120),(R u82 Z906 82)⟩,⟨Z1187,Z2499,Z4083,Z1187⟩,⟨(R Z1470 u157 157),Z2948,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨Z615,(R u69 Z1898 69),Z3855,Z615⟩,⟨(R (R Z966 u67 67) u81 81),Z2223,(R Z4025 u112 112),(R (R Z966 u67 67) u81 81)⟩,⟨Z1265,Z2594,(R Z4112 u124 124),Z1265⟩,⟨Z1512,(R u63 Z3029 63),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u34 (R Z1729 u2 2) 34),(R u128 (R u126 Z3216 126) 128),(R u69 (R u65 Z237 65) 69)⟩,⟨Z722,Z2020,(R Z3916 u124 124),Z722⟩,⟨(R u69 Z1057 69),(R Z2302 u173 173),(R Z4048 u124 124),(R u69 Z1057 69)⟩,⟨(R Z1364 u155 155),(R Z2726 u181 181),(R Z4136 u112 112),(R Z1364 u155 155)⟩⟩,⟨⟨(R u79 Z346 79),Z1789,(R u63 Z3246 63),(R u79 Z346 79)⟩,⟨Z794,(R (R Z2112 u73 73) u97 97),(R Z3938 u124 124),Z794⟩,⟨(R Z1151 u151 151),(R u63 Z2385 63),(R Z4068 u96 96),(R Z1151 u151 151)⟩,⟨Z1404,(R u63 Z2823 63),(R Z4156 u124 124),Z1404⟩⟩,⟨⟨(R u79 Z544 79),Z1852,Z3639,(R u79 Z544 79)⟩,⟨(R u82 Z912 82),(R Z2191 u171 171),Z3995,(R u82 Z912 82)⟩,⟨Z1197,Z2525,Z4093,Z1197⟩,⟨Z1479,(R (R Z2961 u123 123) u125 125),Z1479,Z1479⟩⟩,⟨⟨Z628,(R u98 Z1942 98),Z3895,Z628⟩,⟨(R u18 Z981 18),Z2232,Z4029,(R u18 Z981 18)⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2619 u179 179),Z4117,(R (R Z1285 u73 73) u81 81)⟩,⟨(R u126 Z1545 126),(R u63 Z3036 63),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u63 Z1566 63),(R (R Z3093 u64 64) u188 188),(R u1 Z99 1)⟩,⟨(R u69 Z652 69),(R Z1979 u167 167),(R Z3903 u96 96),(R u69 Z652 69)⟩,⟨(R u82 Z1007 82),Z2241,(R Z4035 u96 96),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R Z2642 u119 119) u123 123),(R Z4122 u124 124),(R u82 Z1316 82)⟩⟩,⟨⟨Z310,(R u98 Z1742 98),(R u126 Z3223 126),Z310⟩,⟨(R (R u79 Z772 79) u111 111),Z2041,(R Z3925 u96 96),(R (R u79 Z772 79) u111 111)⟩,⟨(R u69 Z1069 69),(R (R Z2328 u111 111) u125 125),Z4055,(R u69 Z1069 69)⟩,⟨Z1375,(R (R Z2752 u119 119) u125 125),Z4143,Z1375⟩⟩,⟨⟨Z401,(R u34 Z1800 34),Z3328,Z401⟩,⟨(R u79 Z805 79),(R u34 Z2131 34),Z3949,(R u79 Z805 79)⟩,⟨(R Z1176 u95 95),(R u63 Z2399 63),(R Z4073 u96 96),(R Z1176 u95 95)⟩,⟨Z1428,Z2912,(R (R Z4163 u120 120) u124 124),Z1428⟩⟩,⟨⟨Z565,(R u69 Z1882 69),Z3756,Z565⟩,⟨Z938,Z2200,Z4017,Z938⟩,⟨Z1214,(R u34 (R u18 Z2551 18) 34),Z4104,Z1214⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2991 u62 62),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1629 u64 64) u160 160),(R u63 Z3136 63),(R u1 Z104 1)⟩,⟨(R u79 (R u69 Z659 69) 79),(R (R Z2005 u111 111) u119 119),Z3908,(R u79 (R u69 Z659 69) 79)⟩,⟨(R u82 Z1012 82),(R (R Z2270 u112 112) u124 124),Z4040,(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),Z2652,Z4128,(R u82 Z1325 82)⟩⟩,⟨⟨(R u69 Z330 69),Z1764,(R u63 Z3239 63),(R u69 Z330 69)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2063 u112 112) u120 120),Z3930,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2333,Z4059,(R u82 Z1107 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2808 63),Z4147,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z498,(R u98 Z1828 98),Z3498,Z498⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),Z3954,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2459 u64 64) u176 176),(R (R Z4077 u96 96) u124 124),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1447,(R Z2938 u185 185),Z1447,Z1447⟩⟩,⟨⟨Z610,Z1892,Z3823,Z610⟩,⟨Z952,(R (R Z2219 u111 111) u123 123),Z4022,Z952⟩,⟨Z1247,(R u98 (R u82 Z2583 82) 98),Z4109,Z1247⟩,⟨Z1501,(R u63 Z3023 63),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u34 (R u1 Z1666 1) 34),(R u63 Z3140 63),(R u69 (R u65 Z231 65) 69)⟩,⟨Z713,(R (R Z2010 u111 111) u119 119),Z3913,Z713⟩,⟨Z1051,(R Z2297 u173 173),Z4045,Z1051⟩,⟨(R u82 Z1332 82),Z2700,(R Z4133 u112 112),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1777,(R u63 Z3243 63),(R u79 (R u69 Z340 69) 79)⟩,⟨Z791,Z2093,Z3935,Z791⟩,⟨(R u82 Z1120 82),(R u126 Z2365 126),(R Z4063 u124 124),(R u82 Z1120 82)⟩,⟨Z1399,(R u63 Z2817 63),Z4153,Z1399⟩⟩,⟨⟨Z522,(R u98 Z1839 98),Z3632,Z522⟩,⟨(R u82 Z907 82),Z2166,Z3958,(R u82 Z907 82)⟩,⟨Z1190,Z2511,(R Z4085 u112 112),Z1190⟩,⟨(R Z1471 u157 157),Z2958,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z616,(R u98 Z1932 98),Z3857,Z616⟩,⟨(R (R Z967 u67 67) u81 81),Z2227,Z4026,(R (R Z967 u67 67) u81 81)⟩,⟨Z1268,Z2614,Z4114,Z1268⟩,⟨(R u126 Z1533 126),(R u63 Z3030 63),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1735 98),(R u128 (R u126 Z3217 126) 128),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u79 Z751 79),Z2021,Z3918,(R u79 Z751 79)⟩,⟨Z1058,Z2309,(R Z4050 u96 96),Z1058⟩,⟨(R Z1366 u155 155),Z2732,(R (R Z4137 u112 112) u120 120),(R Z1366 u155 155)⟩⟩,⟨⟨Z391,(R (R Z1794 u67 67) u97 97),(R (R (R u63 Z3247 63) u64 64) u191 191),Z391⟩,⟨Z795,(R (R Z2114 u73 73) u97 97),Z3943,Z795⟩,⟨(R Z1153 u151 151),(R u63 Z2388 63),(R Z4069 u96 96),(R Z1153 u151 151)⟩,⟨Z1407,(R u63 Z2824 63),(R Z4158 u120 120),Z1407⟩⟩,⟨⟨(R u79 Z545 79),Z1854,Z3641,(R u79 Z545 79)⟩,⟨(R u82 Z914 82),(R Z2192 u171 171),(R Z3999 u112 112),(R u82 Z914 82)⟩,⟨Z1199,(R (R Z2537 u81 81) u97 97),(R Z4095 u120 120),Z1199⟩,⟨Z1481,(R Z2962 u123 123),Z1481,Z1481⟩⟩,⟨⟨Z637,(R u98 Z1943 98),Z3896,Z637⟩,⟨(R u82 Z997 82),Z2233,(R Z4030 u120 120),(R u82 Z997 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2620 u179 179),Z4118,(R (R Z1286 u73 73) u81 81)⟩,⟨(R u126 Z1546 126),(R u63 Z3037 63),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u63 Z1568 63),(R (R Z3094 u64 64) u188 188),(R u1 Z100 1)⟩,⟨(R u69 Z653 69),(R Z1980 u167 167),Z3904,(R u69 Z653 69)⟩,⟨(R u82 Z1008 82),Z2242,Z4036,(R u82 Z1008 82)⟩,⟨(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),(R Z4124 u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨Z319,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 (R Z3228 u125 125) 126),Z319⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2044,Z3926,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R Z1071 u81 81),Z2329,(R Z4056 u112 112),(R Z1071 u81 81)⟩,⟨Z1381,Z2757,Z4144,Z1381⟩⟩,⟨⟨Z403,(R u34 Z1801 34),Z3488,Z403⟩,⟨(R u79 Z808 79),(R u98 Z2145 98),Z3950,(R u79 Z808 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2446,(R Z4074 u96 96),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1441 u96 96),Z2917,(R Z4165 u124 124),(R Z1441 u96 96)⟩⟩,⟨⟨Z571,Z1886,Z3765,Z571⟩,⟨Z941,Z2205,Z4018,Z941⟩,⟨(R (R Z1230 u96 96) u120 120),(R u34 (R u18 Z2557 18) 34),(R Z4105 u112 112),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u126 Z2997 126),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1630 u64 64) u160 160),(R u63 Z3137 63),(R (R Z190 u66 66) u67 67)⟩,⟨(R u79 Z660 79),(R Z2006 u111 111),(R Z3909 u112 112),(R u79 Z660 79)⟩,⟨Z1023,(R (R Z2275 u112 112) u124 124),(R Z4041 u112 112),Z1023⟩,⟨(R u82 Z1328 82),Z2664,(R Z4129 u120 120),(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1768,(R u63 Z3240 63),(R u79 Z334 79)⟩,⟨Z777,Z2064,(R Z3931 u112 112),Z777⟩,⟨(R u82 Z1109 82),Z2344,Z4060,(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2811 63),Z4148,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1829 98),Z3500,(R (R Z509 u66 66) u73 73)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3955,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R (R Z2460 u64 64) u176 176),Z4079,Z1182⟩,⟨Z1454,Z2946,Z1454,Z1454⟩⟩,⟨⟨Z613,(R u69 Z1893 69),Z3848,Z613⟩,⟨Z961,(R (R Z2221 u111 111) u123 123),Z4023,Z961⟩,⟨Z1248,(R u98 (R u82 Z2586 82) 98),(R Z4110 u120 120),Z1248⟩,⟨Z1502,(R u63 Z3024 63),Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u34 (R u1 Z1668 1) 34),(R u128 (R u126 Z3214 126) 128),(R u69 (R u65 Z232 65) 69)⟩,⟨Z716,Z2011,(R Z3914 u120 120),Z716⟩,⟨(R u69 Z1052 69),(R Z2299 u173 173),(R Z4046 u120 120),(R u69 Z1052 69)⟩,⟨Z1341,Z2717,(R Z4134 u112 112),Z1341⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1778,(R u63 Z3244 63),(R u79 (R u69 Z341 69) 79)⟩,⟨Z792,Z2096,(R Z3936 u120 120),Z792⟩,⟨Z1129,(R u126 Z2374 126),(R Z4065 u96 96),Z1129⟩,⟨Z1400,(R u63 Z2820 63),(R Z4154 u120 120),Z1400⟩⟩,⟨⟨Z528,(R u98 Z1841 98),Z3633,Z528⟩,⟨(R u82 Z909 82),Z2170,(R Z3959 u124 124),(R u82 Z909 82)⟩,⟨Z1191,Z2512,Z4088,Z1191⟩,⟨(R Z1473 u157 157),(R (R Z2959 u123 123) u125 125),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨Z617,(R u98 Z1936 98),Z3866,Z617⟩,⟨Z970,Z2229,Z4027,Z970⟩,⟨Z1274,(R Z2615 u179 179),(R Z4115 u112 112),Z1274⟩,⟨(R u126 Z1535 126),(R u63 Z3031 63),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u98 Z1736 98),(R u128 (R u126 Z3218 126) 128),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u79 Z752 79),Z2025,Z3922,(R u79 Z752 79)⟩,⟨(R u69 Z1063 69),(R (R Z2323 u111 111) u125 125),Z4051,(R u69 Z1063 69)⟩,⟨(R Z1367 u155 155),(R (R Z2747 u119 119) u125 125),(R Z4138 u112 112),(R Z1367 u155 155)⟩⟩,⟨⟨Z395,(R (R Z1795 u67 67) u97 97),Z3317,Z395⟩,⟨Z796,(R (R Z2115 u73 73) u97 97),Z3944,Z796⟩,⟨(R Z1154 u151 151),(R u63 Z2390 63),(R (R Z4070 u96 96) u112 112),(R Z1154 u151 151)⟩,⟨Z1412,(R u63 Z2826 63),Z4159,Z1412⟩⟩,⟨⟨Z548,Z1866,Z3642,Z548⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2193 u171 171),Z4002,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1200,(R (R Z2538 u81 81) u97 97),Z4097,Z1200⟩,⟨Z1490,(R (R Z2964 u123 123) u125 125),Z1490,Z1490⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R u98 Z1944 98),Z3900,(R u79 (R u69 Z646 69) 79)⟩,⟨(R u82 Z998 82),Z2235,Z4031,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),Z2624,Z4119,(R u18 Z1297 18)⟩,⟨(R u63 Z1557 63),Z3042,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u63 Z1571 63),(R (R Z3096 u64 64) u188 188),(R u1 Z101 1)⟩,⟨Z654,(R Z1982 u167 167),Z3906,Z654⟩,⟨(R u82 Z1009 82),Z2253,Z4038,(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),(R (R Z2646 u119 119) u123 123),Z4126,(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1746,(R u63 Z3237 63),(R u79 (R u69 Z328 69) 79)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2061 u112 112) u120 120),Z3928,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),Z2330,Z4057,(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u126 Z2787 126),(R Z4145 u120 120),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1826 98),Z3489,(R u1 Z420 1)⟩,⟨Z814,(R u98 Z2148 98),Z3951,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2456 u64 64) u176 176),(R (R Z4075 u96 96) u120 120),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1442 u96 96) u124 124),Z2920,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z597,(R u69 Z1887 69),Z3773,Z597⟩,⟨Z948,Z2211,(R Z4019 u96 96),Z948⟩,⟨(R (R Z1234 u96 96) u120 120),(R u34 (R u18 Z2561 18) 34),Z4107,(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u126 Z2998 126),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1631 u64 64) u160 160),(R u63 Z3138 63),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u69 Z664 69),(R (R Z2008 u111 111) u119 119),Z3911,(R u69 Z664 69)⟩,⟨Z1025,Z2276,Z4043,Z1025⟩,⟨(R u82 Z1329 82),Z2683,Z4130,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1769,(R u63 Z3241 63),(R u79 Z335 79)⟩,⟨Z789,Z2076,Z3933,Z789⟩,⟨(R u82 Z1113 82),(R u126 Z2361 126),(R Z4061 u120 120),(R u82 Z1113 82)⟩,⟨Z1394,(R u63 Z2814 63),(R Z4149 u124 124),Z1394⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1836 98),Z3506,(R (R Z510 u66 66) u73 73)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3956,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1184,Z2488,Z4081,Z1184⟩,⟨Z1456,Z2947,Z1456,Z1456⟩⟩,⟨⟨Z614,(R u69 Z1894 69),Z3849,Z614⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2222 u111 111) u123 123),Z4024,(R (R Z964 u67 67) u81 81)⟩,⟨Z1262,(R u98 (R u82 Z2587 82) 98),Z4111,Z1262⟩,⟨Z1503,(R u63 Z3025 63),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u34 (R u1 Z1669 1) 34),(R u128 (R u126 Z3215 126) 128),(R u69 (R u65 Z233 65) 69)⟩,⟨Z720,Z2019,Z3915,Z720⟩,⟨Z1053,(R Z2300 u173 173),Z4047,Z1053⟩,⟨(R Z1363 u155 155),(R Z2722 u181 181),(R Z4135 u112 112),(R Z1363 u155 155)⟩⟩,⟨⟨(R u69 Z342 69),Z1780,(R u63 Z3245 63),(R u69 Z342 69)⟩,⟨Z793,Z2102,Z3937,Z793⟩,⟨Z1136,(R u126 Z2375 126),(R Z4067 u96 96),Z1136⟩,⟨Z1401,(R u63 Z2821 63),Z4155,Z1401⟩⟩,⟨⟨Z532,Z1850,Z3637,Z532⟩,⟨(R u82 Z910 82),Z2173,Z3985,(R u82 Z910 82)⟩,⟨Z1192,Z2513,Z4091,Z1192⟩,⟨Z1478,(R (R Z2960 u123 123) u125 125),Z1478,Z1478⟩⟩,⟨⟨Z618,(R u98 Z1937 98),Z3868,Z618⟩,⟨(R u18 Z972 18),Z2230,Z4028,(R u18 Z972 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2616 u179 179),Z4116,(R (R Z1282 u73 73) u81 81)⟩,⟨(R u126 Z1536 126),(R u63 Z3035 63),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R u98 Z1737 98),(R u128 (R u126 Z3219 126) 128),(R u69 Z244 69)⟩,⟨(R u79 Z755 79),Z2028,Z3923,(R u79 Z755 79)⟩,⟨Z1064,(R (R Z2325 u111 111) u125 125),Z4053,Z1064⟩,⟨Z1369,(R (R Z2748 u119 119) u125 125),(R (R Z4139 u112 112) u124 124),Z1369⟩⟩,⟨⟨Z398,(R (R Z1796 u67 67) u97 97),Z3318,Z398⟩,⟨Z797,(R (R Z2116 u73 73) u97 97),Z3945,Z797⟩,⟨Z1161,(R u63 Z2394 63),(R Z4071 u96 96),Z1161⟩,⟨Z1413,Z2865,(R Z4160 u124 124),Z1413⟩⟩,⟨⟨(R u79 Z557 79),Z1880,Z3644,(R u79 Z557 79)⟩,⟨Z917,(R Z2195 u171 171),Z4007,Z917⟩,⟨Z1202,(R (R Z2539 u81 81) u97 97),(R Z4099 u124 124),Z1202⟩,⟨(R Z1494 u95 95),Z2965,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z647 79),Z1955,Z3901,(R u79 Z647 79)⟩,⟨(R u82 Z999 82),Z2236,(R Z4032 u124 124),(R u82 Z999 82)⟩,⟨(R u18 Z1303 18),Z2636,(R Z4120 u120 120),(R u18 Z1303 18)⟩,⟨(R u63 Z1560 63),Z3081,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
