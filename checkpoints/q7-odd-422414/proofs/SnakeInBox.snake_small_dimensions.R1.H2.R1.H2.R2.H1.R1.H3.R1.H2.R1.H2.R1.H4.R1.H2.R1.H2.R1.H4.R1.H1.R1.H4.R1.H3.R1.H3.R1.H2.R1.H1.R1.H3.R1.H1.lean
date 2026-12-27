import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 119856968712216) (lf 286727) (lf 286727)) (lf 123708011454609) (lf 13490512009) (lf 139104127639757)) (node (node (lf 43431850270727) (lf 1425462) (lf 43431850270727) (lf 43431850270727)) (lf 11879686315) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3227941)) (node (lf 8043618172539877081226) (lf 139100906021021) (lf 12986944727638820388896) (lf 3195235))) (node (node (node (lf 11208302727) (lf 119857237147676) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 120410416439435) (lf 132507057856721)) (node (node (lf 113810124955783) (lf 12885426230) (lf 113810124955783) (lf 113810124955783)) (lf 11745452199) (lf 132506252353681) (lf 1711436585663037500)) (node (node (lf 118208171532435) (lf 133055269191766) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558581) (lf 1558296054712582170) (lf 3473723)) (node (lf 8117414155484147122316) (lf 105565599940766) (lf 958565) (lf 3441009))) (node (node (node (lf 900812294115631238) (lf 119857371365406) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 14832738507) (lf 134706483585203)) (node (node (lf 6493974569610265067656) (lf 117660227125306) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 120410953375891) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 68725718605853) (lf 3293509)) (node (lf 53328528793629) (lf 811075) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (lf 129205167038635) (lf 114912858300615) (lf 139104933028053)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 63225878437907) (lf 14295916693) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 138554572243056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35738222026797) (lf 123709890863261) (lf 3359063)) (node (lf 53330676293649) (lf 127008023109831) (lf 129758144512202) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 352291) (lf 1044949476249747592) (lf 139104396091565)) (node (node (lf 9961593089371192508422) (lf 13825851470) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11879686285) (lf 123709085573321) (lf 8121032793)) (node (node (lf 47830836387863) (lf 126457662455886) (lf 47830836387863) (lf 47830836387863)) (lf 16443154611) (lf 53332287348761) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 139101174472877) (lf 15101296800) (lf 3309929))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 1482925) (lf 981897982156300426) (lf 132506990739664)) (node (node (lf 1187857) (lf 14630469686) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 8855446076609772716176) (lf 139104664527037)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 121510733373595) (lf 3350935)) (node (lf 1288047087694594070) (lf 1441187618913452064) (lf 128108608643239) (lf 3539313))) (node (node (node (lf 1812062219) (lf 131951999451166) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 15906513101) (lf 134156727763122)) (node (node (lf 7674638256168252850312) (lf 126456320278586) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 1089988771796639890) (lf 3449251)) (node (node (lf 828750302635262088) (lf 16241279077) (lf 828750302635262088) (lf 828750302635262088)) (lf 33539064422427) (lf 123709890978005) (lf 3342663)) (node (lf 35736342749201) (lf 1745097) (lf 136904835670185) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 14631067738) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 114363102478478) (lf 1135043461982617780)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 1761367) (lf 3375389)) (node (lf 102814874558611) (lf 68723570860085) (lf 9298167940976811344076) (lf 3391835)) (node (lf 123705863954585) (lf 963883583378350214) (lf 129207784521898) (lf 133050571571216)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 1400995) (lf 50033081278475) (lf 1135039063399415980)) (node (node (lf 87420906365063) (lf 1425509) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 123709085573265) (lf 136905641238713)) (node (node (lf 30238650327047) (lf 136353267253326) (lf 30238650327047) (lf 30238650327047)) (lf 16443220149) (lf 53332287234073) (lf 3309875)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 106994141352965631956762658) (lf 3457387))) (node (node (node (lf 9740205152083120300038) (lf 10940039198) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 127004935774343) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 82209907429036952849072136) (lf 15704342582) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416572945) (lf 63228026183699) (lf 139104597409980)) (node (node (lf 88520954929301) (lf 133055537627226) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023577) (lf 120960977617050) (lf 3473729)) (node (lf 10805829783) (lf 12953559201) (lf 127558852591782) (lf 3211639))) (node (node (node (lf 5033517067) (lf 1425443) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 15906480269) (lf 68727597867123)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 7852433491) (lf 3383707)) (node (node (lf 32437673631771) (lf 133056342933606) (lf 32437673631771) (lf 32437673631771)) (lf 1414162721943142426) (lf 139103053766869) (lf 3408207)) (node (lf 35736342732825) (lf 47834058006599) (lf 59930564976683) (lf 11678122000))) (node (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 3288703019) (lf 53331750412365) (lf 991287)) (node (node (lf 14161436819) (lf 14630469699) (lf 14161436819) (lf 14161436819)) (lf 3825639475) (lf 5839151127) (lf 3359007)) (node (lf 120409073885339) (lf 68723839311917) (lf 9298154428528259072156) (lf 3318163)) (node (lf 106113677893785) (lf 5973286983) (lf 68726792478765) (lf 86871619387416)))) (node (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (lf 434211) (lf 113813212455051) (lf 1657386792527921232)) (node (node (lf 113810124972175) (lf 16241770610) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510351) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 118207768879251) (lf 14362124374) (lf 118207768879251) (lf 118207768879251)) (lf 3825655831) (lf 51133398278171) (lf 3424567)) (node (lf 6936696433977169445004) (lf 1581215) (lf 133056612294818) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 105563719991326) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583015338118) (lf 5436448781) (lf 7852679219)) (node (node (lf 114909770817679) (lf 16912449590) (lf 114909770817679) (lf 114909770817679)) (lf 97318524526737) (lf 118211795902611) (lf 3162371)) (node (node (lf 101715094462601) (lf 126458870415456) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 53332555817045) (lf 3178821)) (node (lf 1318945) (lf 869298094524989600) (lf 108807751456828358694338600) (lf 3219847))) (node (node (node (lf 10403045515) (lf 12482723875) (lf 10403045515) (lf 10403045515)) (lf 10994520700901422022666) (lf 1504246261309063238) (lf 136905641320661)) (node (node (lf 5570256915) (lf 117660629778496) (lf 5570256915) (lf 5570256915)) (lf 32439284441139) (lf 7852499029) (lf 3293453)) (node (node (lf 50029859659795) (lf 136355146301546) (lf 50029859659795) (lf 50029859659795)) (lf 12550824091) (lf 139103053766813) (lf 3162451)) (node (lf 53330676293661) (lf 127007486189767) (lf 130307900334283) (lf 9664225296))) (node (node (node (lf 918828892453732493) (lf 16241680498) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288702989) (lf 62127843434513) (lf 843863)) (node (node (lf 99516339658901) (lf 16107044931) (lf 99516339658901) (lf 99516339658901)) (lf 3825639445) (lf 14430126278) (lf 3490079)) (node (lf 120409073868939) (lf 103916399665309) (lf 1585320401323098192) (lf 3490145)) (node (lf 123708011454621) (lf 7047159881) (lf 110016824868412175078228012) (lf 102264782405656))))) (node (node (node (node (node (lf 155659) (lf 123155503644696) (lf 155659) (lf 155659)) (lf 7084274890716363292816) (lf 15638077641) (lf 139104127639725)) (node (node (lf 43432789811215) (lf 12483674170) (lf 43432789811215) (lf 43432789811215)) (lf 12684992683) (lf 123709085573325) (lf 8121131113)) (node (node (lf 17044108140563) (lf 119860592590926) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 53332287348821) (lf 3260709)) (node (lf 1286173) (lf 106115557138589) (lf 123709890896033) (lf 3309923))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 129206509461643) (lf 132507057856689)) (node (node (lf 113811198697607) (lf 548918) (lf 113811198697607) (lf 113811198697607)) (lf 11745452175) (lf 8855446076609906966728) (lf 1711436585662906428)) (node (node (lf 118208171532423) (lf 136353804124246) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558569) (lf 1558295504352788506) (lf 3506491)) (node (lf 8117414157133615890572) (lf 1581121) (lf 1892455) (lf 3457393))) (node (node (node (lf 900812294652502150) (lf 123155906297886) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 15906480331) (lf 133605898215603)) (node (node (lf 7674566190327676371080) (lf 119859250413626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 133605092909203) (lf 3293443)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 864792845361676440) (lf 68725987057749) (lf 3342661)) (node (lf 18144022437905) (lf 696393) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 13624500363) (lf 14362001443) (lf 13624500363) (lf 13624500363)) (lf 129204227498123) (lf 114912858300559) (lf 139104933028021)) (node (node (lf 12013707411) (lf 128655746220096) (lf 12013707411) (lf 12013707411)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3424537)) (node (node (lf 87421711769747) (lf 136355683172466) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026781) (lf 139103322218653) (lf 3211609)) (node (lf 88521357631641) (lf 118211393151111) (lf 129758144512170) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 417827) (lf 1663051) (lf 132507057627309)) (node (node (lf 87420906365067) (lf 14362722390) (lf 87420906365067) (lf 87420906365067)) (lf 15906250925) (lf 132505178595529) (lf 8120901689)) (node (node (lf 47832447000599) (lf 128656685744206) (lf 47832447000599) (lf 47832447000599)) (lf 12685090997) (lf 66526426882073) (lf 3309867)) (node (lf 121506840682651) (lf 139101174472861) (lf 15101198496) (lf 3342697))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 98967590600866) (lf 1053955576194228362) (lf 132506990739632)) (node (node (lf 26939175854093) (lf 15033172022) (lf 26939175854093) (lf 26939175854093)) (lf 35737416605713) (lf 1728595) (lf 139104664395965)) (node (node (lf 48932092846103) (lf 126458467762266) (lf 48932092846103) (lf 48932092846103)) (lf 35737953542169) (lf 120410684874907) (lf 3375425)) (node (lf 1288047087694594062) (lf 1441187618913386528) (lf 128108608413863) (lf 3277173))) (node (node (node (lf 2885804043) (lf 133051511095326) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 14027432077) (lf 1099011914909499570)) (node (node (lf 7674638256168252833928) (lf 128655343566906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 1089990970819895442) (lf 3482023)) (node (node (lf 1269787) (lf 16643981413) (lf 1269787) (lf 1269787)) (lf 1414163272303001642) (lf 123709890977997) (lf 3162443)) (node (lf 53328528793617) (lf 1745101) (lf 1080992019110232232) (lf 85771570872336))) (node (node (node (lf 95118293049483) (lf 15033172003) (lf 95118293049483) (lf 95118293049483)) (lf 6862972516324592599178) (lf 114363102445710) (lf 991347)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 837768498751226002) (lf 5973401683) (lf 3391773)) (node (lf 120407060603027) (lf 68723570860077) (lf 8265136760400524181660) (lf 3473755)) (node (lf 123705863954577) (lf 1035941177416278150) (lf 1941613) (lf 136349106503696)))) (node (node (node (node (lf 89070240874630) (lf 11678220316) (lf 89070240874630) (lf 89070240874630)) (lf 1466531) (lf 99739700883462732043010058) (lf 1080994218401956012)) (node (node (lf 96216999387271) (lf 15436464230) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488486540) (lf 132505178595473) (lf 16712106216)) (node (node (lf 47832447049751) (lf 138552290541646) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 66526963769369) (lf 3326259)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 133606435250403) (lf 3506539))) (node (node (node (lf 9740205152083657170950) (lf 11678236702) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005338427527) (lf 6241755211) (lf 1990771)) (node (node (lf 114908697059469) (lf 16107044918) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 139104597278908)) (node (node (lf 84122774184073) (lf 136354072559706) (lf 84122774184073) (lf 84122774184073)) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3506497)) (node (lf 10671579287) (lf 12953526433) (lf 127008761233574) (lf 3252619))) (node (node (node (lf 9597722763) (lf 1425571) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 8707854109071898132620) (lf 68727597867061)) (node (node (lf 3422724115) (lf 138550948364346) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 6241853525) (lf 3424519)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (lf 12685107379) (lf 121510733455517) (lf 3457359)) (node (lf 53328528777241) (lf 47834057990151) (lf 1630362445917470794) (lf 9664118800))) (node (node (node (lf 112711552966797) (lf 15704342563) (lf 112711552966797) (lf 112711552966797)) (lf 3020251149) (lf 53331750412361) (lf 942183)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187605) (lf 5839052823) (lf 3408159)) (node (lf 120407194820755) (lf 68723839311901) (lf 9298167940976408625308) (lf 3375457)) (node (lf 123705863938201) (lf 7047028807) (lf 68727060930637) (lf 10939990040)))) (node (node (node (node (lf 79187223900077411688054791) (lf 10469531676) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 368681) (lf 129207314784459) (lf 1657386792527921200)) (node (node (lf 113811198713999) (lf 16644423800) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 132506252353737) (lf 16712007864)) (node (node (lf 87421443301511) (lf 126458199326806) (lf 87421443301511) (lf 87421443301511)) (lf 3691405335) (lf 51133398212635) (lf 3211577)) (node (lf 8117288054694580748428) (lf 1532079) (lf 827491) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 7315628109) (lf 64329148424243)) (node (node (lf 114908697043081) (lf 105565599039546) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849709) (lf 133605361361107) (lf 3187075)) (node (node (lf 101715631349909) (lf 128657893703776) (lf 101715631349909) (lf 101715631349909)) (lf 106115288604825) (lf 53332555817037) (lf 3195205)) (node (lf 18144022470681) (lf 581699) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 11476787339) (lf 12483584058) (lf 11476787339) (lf 11476787339)) (lf 10994736873683535806474) (lf 1504246261309063182) (lf 136905641320629)) (node (node (lf 5570453523) (lf 119859653066816) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 7852433429) (lf 3244303)) (node (node (lf 32437673615371) (lf 138554169589866) (lf 32437673615371) (lf 32437673615371)) (lf 102816351084699) (lf 139103322218709) (lf 3277139)) (node (lf 35736342700049) (lf 127008023060679) (lf 130307900334251) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 62128917192781) (lf 843831)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 118211594469526) (lf 3522847)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 1585320401323098144) (lf 3514795)) (node (lf 106113677861009) (lf 5973286921) (lf 139104396091627) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671624773784) (lf 14027399305) (lf 130307900154029)) (node (node (lf 43432789794827) (lf 12886327360) (lf 43432789794827) (lf 43432789794827)) (lf 15906218155) (lf 132505178595533) (lf 8121131097)) (node (node (lf 17044108140551) (lf 123159127523406) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 53332287348809) (lf 3309861)) (node (lf 85835946946058649289785356) (lf 139101174472885) (lf 15101296848) (lf 3342691))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 129207314768011) (lf 132507057660081)) (node (node (lf 113811198828687) (lf 13825065014) (lf 113811198828687) (lf 113811198828687)) (lf 11745419407) (lf 8265082710607389065360) (lf 1711436585126035516)) (node (node (lf 711652314142883974) (lf 138552827412566) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953558553) (lf 121510733439179) (lf 3522875)) (node (lf 1302559) (lf 35738221944865) (lf 7047274567) (lf 3482023))) (node (node (node (lf 1138699) (lf 126454441230366) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 13758980237) (lf 134156727894226)) (node (node (lf 7674638247921714299016) (lf 123157785346106) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 133605361344659) (lf 3326211)) (node (node (lf 828750302635278484) (lf 15435874405) (lf 828750302635278484) (lf 828750302635278484)) (lf 1116998273120764072) (lf 68725987057741) (lf 3162439)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 7453250302387237781643) (lf 14362632278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167055019) (lf 114363102478534) (lf 136905641074869)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 16443416725) (lf 3522841)) (node (node (lf 87421711769739) (lf 138554706460786) (lf 87421711769739) (lf 87421711769739)) (lf 68723839311931) (lf 139103053717661) (lf 3293529)) (node (lf 88521357631633) (lf 127007486173319) (lf 1062978719843958954) (lf 128652524994576)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 811043) (lf 50033081294923) (lf 139104127393965)) (node (node (lf 96216999387275) (lf 14631157850) (lf 96216999387275) (lf 96216999387275)) (lf 12684992653) (lf 114912858284177) (lf 66528306077785)) (node (node (lf 30238650327059) (lf 131955220676686) (lf 30238650327059) (lf 30238650327059)) (lf 12416622741) (lf 53332287332377) (lf 3326251)) (node (lf 86322065875085) (lf 139100905971869) (lf 123709823778976) (lf 3359083))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1053962173263995018) (lf 132506990543024)) (node (node (lf 26940249612303) (lf 827446) (lf 26940249612303) (lf 26940249612303)) (lf 62126769446957) (lf 63228026200147) (lf 139104127525053)) (node (node (lf 84626873552489231146975240) (lf 128657491050586) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023605) (lf 120960977617098) (lf 3408193)) (node (lf 1288047087694561294) (lf 1441187618644951072) (lf 127558852821190) (lf 3309941))) (node (node (node (lf 5033287691) (lf 136350046027806) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 15906611405) (lf 133605831098546)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 1089990970954113170) (lf 3514795)) (node (node (lf 17044376608787) (lf 128658296356966) (lf 17044376608787) (lf 17044376608787)) (lf 1414163272303001626) (lf 139103322218715) (lf 3342667)) (node (lf 53330676293663) (lf 14228750536) (lf 1117024664621220008) (lf 86871082516496))) (node (node (node (lf 95118293082253) (lf 15033720928) (lf 95118293082253) (lf 95118293082253)) (lf 8633913990596238000266) (lf 113813011087502) (lf 991335)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 5973401671) (lf 3490077)) (node (lf 102814874558603) (lf 68723570860061) (lf 9298167940976811344028) (lf 3490139)) (node (lf 123708011454623) (lf 1035945575462789254) (lf 68727060930667) (lf 138548129792016)))) (node (node (node (node (lf 4764803079) (lf 10469425180) (lf 4764803079) (lf 4764803079)) (lf 1859747) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 113809185431687) (lf 15704899690) (lf 113809185431687) (lf 113809185431687)) (lf 97318524510375) (lf 132506252353741) (lf 136905574121656)) (node (node (lf 84023517546404981246148614) (lf 119861129461846) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825655859) (lf 103972048106303450790821912) (lf 3473717)) (node (lf 121506572181645) (lf 1581243) (lf 128658297348258) (lf 3539307))) (node (node (node (lf 84122371432583) (lf 10603642910) (lf 84122371432583) (lf 84122371432583)) (lf 783718705347707014) (lf 7315497035) (lf 7852679267)) (node (node (lf 88520417992841) (lf 16241279030) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446929) (lf 120410953392339) (lf 139104060407996)) (node (node (lf 101715094462613) (lf 138553095848026) (lf 101715094462613) (lf 101715094462613)) (lf 106115288703129) (lf 120410617757850) (lf 3522881)) (node (lf 10671546511) (lf 12953460897) (lf 1908841) (lf 3449251))) (node (node (node (lf 10403029131) (lf 442403) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 1695823) (lf 112434528969722038816768052)) (node (node (lf 3422740499) (lf 12885450816) (lf 3422740499) (lf 3422740499)) (lf 8855301943827363070096) (lf 7852466261) (lf 3211529)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648939) (lf 139103053766861) (lf 3539279)) (node (lf 35736342732817) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234859) (lf 62128917192783) (lf 942167)) (node (node (lf 29138736029715) (lf 15435874371) (lf 29138736029715) (lf 29138736029715)) (lf 7852171315) (lf 12617969311018801217558) (lf 3440927)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 1843297) (lf 3408225)) (node (lf 106113677893777) (lf 5973352521) (lf 68727060930605) (lf 11678187544)))) (node (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (lf 10773348927599370633250) (lf 120410282221707) (lf 1657386792527724592)) (node (node (lf 113810124955787) (lf 16912859260) (lf 113810124955787) (lf 113810124955787)) (lf 97318524477583) (lf 123709085524113) (lf 2072701)) (node (node (lf 118208171548823) (lf 128657222615126) (lf 118208171548823) (lf 118208171548823)) (lf 11437233557518980268054) (lf 1558296054712647754) (lf 3359035)) (node (lf 8117414157133615939732) (lf 1532063) (lf 860261) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 113260301500446) (lf 110512261243017) (lf 110512261243017)) (lf 3288670247) (lf 6241755149) (lf 7718199347)) (node (node (lf 114910844559501) (lf 12482797626) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 133604958691475) (lf 3195139)) (node (node (lf 101715094446217) (lf 131956428636256) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184553) (lf 68725987057755) (lf 3227973)) (node (lf 18144022470673) (lf 614467) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 13624270987) (lf 12885426211) (lf 13624270987) (lf 13624270987)) (lf 96218878664843) (lf 1504246261309030414) (lf 139104664576213)) (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32439284424723) (lf 14832804051) (lf 3457297)) (node (node (lf 50029859659787) (lf 133057014022256) (lf 50029859659787) (lf 50029859659787)) (lf 1548349) (lf 123709890928797) (lf 3293523)) (node (lf 53328528744465) (lf 118210990497927) (lf 130307900137643) (lf 117657408552976))) (node (node (node (lf 17043571204107) (lf 16644333688) (lf 17043571204107) (lf 17043571204107)) (lf 7315365933) (lf 62128917192777) (lf 712759)) (node (node (lf 954862087250813074) (lf 16643981379) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074901) (lf 14430126230) (lf 3178789)) (node (lf 8043618172539944263826) (lf 103916399599773) (lf 1585320401323032608) (lf 3539297)) (node (lf 123705863905425) (lf 14027399367) (lf 132507057873101) (lf 113259898847256))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 8265006124671624741008) (lf 15638012041) (lf 139104396091597)) (node (node (lf 43432789794823) (lf 1425475) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 114912858316945) (lf 8121131065)) (node (node (lf 30238650343447) (lf 13825253454) (lf 30238650343447) (lf 30238650343447)) (lf 12148170901) (lf 66526963769431) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 123709823778976) (lf 3211625))) (node (node (node (lf 11208351879) (lf 128653330300956) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 1053962173398221003) (lf 132506789224625)) (node (node (lf 6420178585566483398790) (lf 14362001462) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 139104664527069)) (node (node (lf 963857191810515078) (lf 123159932829786) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524816023607) (lf 121510733439131) (lf 3326269)) (node (lf 17044242358287) (lf 1441187618913452080) (lf 128108608643271) (lf 3506545))) (node (node (node (lf 1006739467) (lf 128653464518686) (lf 1006739467) (lf 1006739467)) (lf 12416524455) (lf 14832771277) (lf 134156727894194)) (node (node (lf 7674638256168252850316) (lf 12483076154) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 981902380739747986) (lf 3350935)) (node (node (lf 828750302635278472) (lf 16107044965) (lf 828750302635278472) (lf 828750302635278472)) (lf 1531963) (lf 68725987057693) (lf 3211591)) (node (lf 53328528793625) (lf 1679561) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 9887797121270329483274) (lf 14630469667) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129204361715851) (lf 936862535504150670) (lf 1135041812513849524)) (node (node (lf 10403111059) (lf 133053792796736) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 1098999269653364884) (lf 3244315)) (node (node (lf 120407194837147) (lf 138555109113976) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 139103053652125) (lf 3359067)) (node (lf 123705863954589) (lf 127008023044231) (lf 129758144315562) (lf 131951059927056)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 1368227) (lf 58829979639883) (lf 1135039063399416012)) (node (node (lf 113809185431691) (lf 15033811040) (lf 113809185431691) (lf 113809185431691)) (lf 15906349229) (lf 132506252353743) (lf 66527500640313)) (node (node (lf 47830836371475) (lf 133054732320846) (lf 47830836371475) (lf 47830836371475)) (lf 16443187381) (lf 66526963769417) (lf 3162419)) (node (lf 103914386186389) (lf 139100905906333) (lf 1859683) (lf 3391851))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 1679437) (lf 132506722107568)) (node (node (lf 44532435656719) (lf 15435874358) (lf 44532435656719) (lf 44532435656719)) (lf 62125695672337) (lf 63228026216531) (lf 139104597410012)) (node (node (lf 84628054252200188107210772) (lf 131956025983066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953443865) (lf 990912328639266970) (lf 3440961)) (node (lf 1288046537603203086) (lf 12953559225) (lf 127558852821158) (lf 3342709))) (node (node (node (lf 2885902347) (lf 138549069316126) (lf 2885902347) (lf 2885902347)) (lf 12416524425) (lf 14832738445) (lf 2007157)) (node (node (lf 1543675923) (lf 133053390143546) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 5973385299) (lf 3547567)) (node (node (lf 17044376608779) (lf 131956831289446) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272302936090) (lf 123709890977949) (lf 3359055)) (node (lf 18143888220177) (lf 1630279) (lf 1925227) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 1712209) (lf 991319)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 5973401623) (lf 3522845)) (node (lf 120407060603019) (lf 68723839311925) (lf 9298167940976811278492) (lf 3539291)) (node (lf 88521223381137) (lf 1646665) (lf 68726792478797) (lf 85772107743256)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 368675) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 96217938927759) (lf 16107552880) (lf 96217938927759) (lf 96217938927759)) (lf 11879702699) (lf 123709085556881) (lf 16712106168)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 3825655847) (lf 1794139) (lf 3359031)) (node (lf 121508719730837) (lf 1581231) (lf 133056343859362) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 102265185058846) (lf 110511187370119) (lf 110511187370119)) (lf 1035920284480454790) (lf 7315529805) (lf 7852679251)) (node (node (lf 97317584773263) (lf 16643981366) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783085) (lf 133605092925651) (lf 1139544861982818492)) (node (node (lf 101715631349911) (lf 15033213024) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184565) (lf 1810525) (lf 3547567)) (node (lf 720663361889681550) (lf 106115557171361) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 13624254603) (lf 1335350) (lf 13624254603) (lf 13624254603)) (lf 58827831861259) (lf 44535523139599) (lf 139104933028083)) (node (node (lf 5570224147) (lf 113262583201856) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 5973385237) (lf 3326217)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 12550824107) (lf 121510733389981) (lf 3211601)) (node (lf 53328528777233) (lf 118211393167559) (lf 1630362445917274154) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 53331750412305) (lf 942135)) (node (node (lf 86321931657363) (lf 15704342595) (lf 86321931657363) (lf 86321931657363)) (lf 4094107701) (lf 118211661586583) (lf 3473695)) (node (lf 120409073868947) (lf 106115557187741) (lf 53332287299617) (lf 3473761)) (node (lf 123705863938193) (lf 7047094345) (lf 110016382146554406048989228) (lf 10200989720)))) (node (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 129207314800843) (lf 1657386792259289136)) (node (node (lf 113811198697611) (lf 12482723894) (lf 113811198697611) (lf 113811198697611)) (lf 11879702671) (lf 132505178546321) (lf 1711436585663037532)) (node (node (lf 118207768879239) (lf 131955757547606) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 1558296054712647706) (lf 3391803)) (node (lf 8117414157133615939724) (lf 1433759) (lf 893029) (lf 3408241))) (node (node (node (lf 756688309946753158) (lf 117658348077086) (lf 756688309946753158) (lf 756688309946753158)) (lf 3825606697) (lf 14027432139) (lf 134706483716307)) (node (node (lf 114910844559497) (lf 113262180548666) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849705) (lf 133605361377491) (lf 3227907)) (node (node (lf 101715631349897) (lf 133055940280416) (lf 101715631349897) (lf 101715631349897)) (lf 136902151184537) (lf 53332555816989) (lf 3260741)) (node (lf 35736342749213) (lf 680003) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 1504245711217672206) (lf 139104664576181)) (node (node (lf 10134659219) (lf 12885729344) (lf 10134659219) (lf 10134659219)) (lf 63225878470707) (lf 16443416787) (lf 3424531)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026805) (lf 139103322218701) (lf 3342675)) (node (lf 53330676293657) (lf 127007083520135) (lf 129207851638955) (lf 119856431841296))) (node (node (node (lf 17043571204103) (lf 16912769148) (lf 17043571204103) (lf 17043571204103)) (lf 7315234829) (lf 62128917192721) (lf 13798705061769037660214)) (node (node (lf 954862087519248530) (lf 16912449603) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852236853) (lf 14430027926) (lf 3195173)) (node (lf 8043618172539944263818) (lf 139100906021037) (lf 1585320401054597152) (lf 3162467)) (node (lf 123708011454617) (lf 15638012103) (lf 132507057873069) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22124b4c4bf09f1 0x25b63e8896b856a 0x24444b7c47508b1 0x11a24b8c95f1282) (w 0x13e24b9c46d07fa 0x1f1c3784975879e 0x6a44bcc72b12ef 0x25f63e3872a92f7)) (q (w 0x6a24bfc9790755 0x16c053498182be 0x261624384689307 0x1b3c39a49878136) (w 0x1cca4c4c3ad0e6b 0x262e37c83ad0d9a 0x16b24c6c15f1189 0x7342bf498f8b26))) (q (q (w 0x264e4bb87729323 0x1f8a4cac7c70e39 0x14b24cbc94f08fe 0x9242e64999883e) (w 0x2676012846a9337 0xf324cfc7c70f39 0xf324d0c487091a 0x1b3c37d49a38832)) (q (w 0x1cf43d987968df7 0x17822fcc3c50bf2 0x47c27f473d8c7e 0x26960af81aa8f2f) (w 0x19bc44549a7839a 0x22da4d5c89b1353 0x229a4d6c66f0cfa 0x26b44d7c9230ce2)))) (q (q (q (w 0x19b433888ae9363 0x22dc33d89529367 0x7243f049539366 0x1a3c30f49b3839a) (w 0x1dcc3ce83ad0afe 0xba4009468f8e56 0x1edc38749b58426 0x87417186fd0e1f)) (q (w 0x26e61b283a6936f 0x13fa4ddc30f0cd1 0x41c0d649bd87fa 0xc0c17549bf838e) (w 0x270e4ca872a9383 0x7341b283a90696 0x271e2fd8628938b 0x6b24e4c6570c91))) (q (q (w 0x234a4e5c3ab12f2 0x22ea1bbc8eb06ee 0xdde1bb838b0702 0xe2e3de87bf0ee9) (w 0x20ca4e6c48f0b15 0x4a4e7c399072e 0x1b443dd49d190ca 0x27563bd877893a7)) (q (w 0x27662be89d78e66 0x162a3a9c7a50ea5 0x1b2438c49db8936 0x1c664c9857c8d93) (w 0x27763de87bf0e59 0x277e0b5816f0025 0x1dcc4f0c7c70ecd 0x2796366872293c7))))) (q (q (q (q (w 0x1bcc38fc7bf0e3d 0x27964f2876c93cf 0x27a642d89df1185 0x5b4434c8690025) (w 0x5a64f4817102d2 0x4a4f4c9e10f75 0x217c00949eb90fe 0x21b6436801290bf)) (q (w 0x1d0a42dc85b0025 0x27b638383c50d8e 0x156c4f7c4890799 0x27c62c4858b0abe) (w 0x27ba4f9c3e108c9 0x156c1e649ef8a96 0x340be49f58abe 0x120c1e6417d82fe))) (q (q (w 0x1c5e3e3871682ff 0x1d824fbc2d70699 0x267c37847618f8e 0x244433888a48de3) (w 0x236433e88a093f3 0x20d433e883e93f7 0x215e42b801293fb 0x236445383271245)) (q (w 0x280633e88b893ff 0x22da501c5550799 0x281645588a70a0e 0x1ef23b0c7610ee5) (w 0x1b3437c4a078f7e 0x245c33789408df3 0x2196432822a9413 0x8aa505c7390789)))) (q (q (q (w 0x19bc426487f90fe 0x19c44264a0d907e 0x1b1c3834a0f906a 0xbe43a186c7843a) (w 0x3ac29842f9878a 0x284632b86968e0f 0x179a509c9d70755 0x19c4474426584ca)) (q (w 0x19c44a04a159142 0x1de42be8a179156 0x195c32346cd8d9a 0x274e4e9874e9433) (w 0x1d3a50dc5930bc5 0x287e3b98a1d8f8e 0x1a4a510c7bf0ed1 0x1d4c37b4a238cae))) (q (q (w 0x246a513c45d144b 0x18b2514c91f0b76 0x16fc2d84a2b8c0e 0xc7c34b4a2d845e) (w 0x222451381ac945f 0x1740534a319066 0x14b2519c46b08ca 0xd8c4174a358842)) (q (w 0xd8c4674a3786ca 0xdcc44e4a399056 0x262c0d64a3b9026 0x28fe4298012947b) (w 0x1792430c8610025 0x179620b825f0c0a 0x29062b3838f0341 0x18ba521c4b909f9)))))) (q (q (q (q (q (w 0x2092522c2450492 0x291e464884502a2 0x1662524c6cb0f45 0x226a525c0610bce) (w 0x249a526c88b0a0e 0x293e41189430a82 0x2946141828f0bcd 0x294e1e483cb0951)) (q (w 0x18aa3c6c7c70f19 0x92c1694a558bd6 0x29664ee83a894af 0x4a52dc2510811) (w 0xd3252ec1230242 0x29861d48a5f9386 0x1bf4531c7b70d71 0x18b2532c21d000a))) (q (q (w 0x1ae40024a678552 0xff41f646b98d76 0x29a6503879e8d77 0x1a82535c02d08d5) (w 0x1aec2344a6d8c9e 0x13742b946bb88da 0xc94193880c94df 0x29ce4e1834e94e3)) (q (w 0x1c9253ac48b0799 0x17ac35246cf8d9e 0x165e10a85968e4b 0x17a253bc9950f75) (w 0x11b253cc05f00c2 0x1742f44a7b883e 0x17ec2f14a7d80b6 0x1d3e4cf874e94ff)))) (q (q (q (w 0x1b2e3d186cb0e61 0x280a3d1c5fb0d5d 0x267e29685518aa2 0x1aba3c8c7a50f21) (w 0x1e3a501c6b50622 0x1894309478f8f7e 0x2a0e2de86289503 0x1d6639c87b70eb1)) (q (w 0x104c39c87b70e95 0x15244f7474b878a 0x2a16247858493df 0x28605080a5147d) (w 0x1a92543c41f0a69 0x16d43494a898bda 0xca619488e89517 0x13fa546c39f1109))) (q (q (w 0x118427f4a8f87ae 0x13f41e684dd0b0a 0x12fc29a4a91951e 0x2a562f6861c9527) (w 0x11a254bc3e108d9 0x152c1e64a9980b2 0x2a761b688189537 0x119254fc0a508d1)) (q (w 0x2a3441c4aa187ae 0x2a8e2208530951b 0xb52552c4030b09 0xff41e64aa78452) (w 0x299e2f58a669553 0x199a555c4dd0799 0x2ab6349869b061e 0x2a6a557c3050721))))) (q (q (q (q (w 0x6c42c44a9b8a92 0x16d432786929563 0x2ad618183429567 0x1a4c34b82510b95) (w 0x2ae611a85ae956f 0x4a0bfc48902fd 0x1eec35247f38fe6 0x298c39c46d18da2)) (q (w 0x2992531c3c5000a 0x19a255dc2d905ba 0x162255ec6ab0622 0x4a55fc4fd09ba) (w 0x126c1e6421f843e 0x162c22385889583 0x27b64f6821c9587 0x15ea562c35d0d69))) (q (q (w 0xf2c2b74a139426 0x1dec3d3456d8ada 0x1e9e25f84fc8adf 0x14c4563c4e30c89) (w 0x107c2324ac98976 0x17262e486929597 0x94634982510d2d 0x2b36223844f0189)) (q (w 0x6a2551caa30a69 0x1efc3794acf8212 0xd344f381aa95a3 0x298a569c3650392) (w 0x16c2208c40d0822 0x191256ac40307fa 0x279c1a74ad78b26 0x2b3e0a88acf15b3)))) (q (q (q (w 0x10aa56dc28f0d5d 0x2b76298852d00c2 0x129a56fc3730751 0xf242c2858903ee) (w 0x113430a4ae18796 0x1474368876695c7 0x2b9627b84e68da3 0x18ba573c5ed0ba5)) (q (w 0x2b443b44ae98b76 0x57c29089810ed3 0x2b0624a8ac095a3 0x2bae20781530a41) (w 0x18bc314828b15c5 0x2bb64c9857e95c7 0x5440d44aef8356 0x1f240de87ee95e3))) (q (q (w 0x2bd61f0850095e7 0x28ca57bc53d0a41 0x2a6257cc46b004e 0x278c2bd4a9980c2) (w 0x25b41d64afb8a3e 0x2bfe30085e095fb 0x186a2b7c56f0ef1 0x22322dbc5b70566)) (q (w 0x287c22c4b01897e 0x6a2582c57f1607 0x11d430c4aed95da 0x2c26239857e960f) (w 0x1fd2585c4a10fa1 0xe044094b0d838e 0x1d0e3a183c48703 0x2202587c66d1125))))))) (q (q (q (q (q (q (w 0x2c4e4498b118cf6 0x221258ac9dd0d49 0x18843494b17939e 0x22141b288829633) (w 0x273e41989cf073a 0x26d258dc6791125 0x1504409426984d2 0x2c7e0fe858a963b)) (q (w 0x2c86175800d04d5 0xdb41a68a770d49 0x3b400981791106 0x277c409814b05ae) (w 0x264c0d449df90a6 0x2c8e1ce88329327 0x2c9627c802d09f9 0x1192593c46f08c9))) (q (q (w 0xd32594c4690052 0x2c6c4454b2b86da 0x18642b785789637 0x1d3e3a78618965b) (w 0x226c597c6711101 0x2cce32286591663 0x13e259acb130b26 0x1f4259bcb2507d6)) (q (w 0x2b40dc82a9018e 0x26441940ad80f6 0x119459483ec8133 0x112422685849673) (w 0x2c8259ec3cd1677 0x16b42d7802f04d2 0xc2411586690b86 0x164c322864d0bd2)))) (q (q (q (w 0x110c30086051626 0x2c864298b35079a 0x6a259fc9e30af9 0x11242c24b418226) (w 0x2d1625b8b3c9687 0xf143bf87b70e71 0x1dfe20586d08e73 0x6e40e0819b1025)) (q (w 0x2d2633e8880968f 0x91c34d4b4b9116 0x27025a6c5c30b5e 0x196c323869706ae) (w 0x17a44298b4d0456 0x130c1e684430c0a 0x164c590888b096e 0x11a25a7cb491626))) (q (q (w 0x22243e88b470132 0x147c23a847f0296 0x1dd43b385790af6 0x1ef43dd87bf0f8e) (w 0x193c33483130d3e 0x1a7a04cc89d0a7a 0x1de43bd87c30d06 0x222423a8b2d0af2)) (q (w 0x191c07884c713e6 0x145c44d84ab0132 0x26644e853d0b26 0x13dc2be81b90289) (w 0x17343df85ad0eea 0xc4c34f82270f7a 0x1de632789bb0cd2 0x1ef630c8a690d3d))))) (q (q (q (q (w 0x16b42d783e70469 0xd5c17549bb8b9a 0x191c4dd822710a6 0x1fd444484750ef2) (w 0x293428984c313e6 0x17a444e853d0132 0x1804226844908a2 0x17ac42983cd0886)) (q (w 0x225c58985931642 0xfa204ccb4f1136 0x16b43bcc5af005e 0x29361f285b29377) (w 0x2c8404c84b71355 0x266c2d94099969e 0x12fc4d5499b8b5a 0x2d3c5908099111a))) (q (q (w 0x26ac5a28b208133 0x2665a78099111e 0x26ac596c5bb0d25 0x17f41e684b709be) (w 0x2665898b210132 0xd444e7c15f139d 0x195c3574b218696 0x2c365868832968b)) (q (w 0x214c0098a5d0232 0x72c0f08b1694bb 0x2d1e01a80c2962f 0x22125a7c4171671) (w 0x15845a8c1ed1476 0x2d425a9c5850b16 0x2d4c223858903ce 0x2d4e32786a296a3)))) (q (q (q (w 0x14825aac1f70fa1 0x2d542c64b5782be 0xf125aac46f08f2 0xc2433447418e82) (w 0x2b0a5acc6450c9a 0x1b2c1d54b5b83da 0x116c50f857c96bb 0x220a5b0c08316bf)) (q (w 0xe060af81530702 0x220a3acc7590789 0xb5c12983571642 0x2d8e3bd876c9643) (w 0x220a5b2c1790a69 0x25f43b34b239646 0x55459147678752 0x3ec273497d82a6))) (q (q (w 0x178403184289647 0x156c3574b678bc6 0x17825b5c65d16d3 0x17344dd4b6d8816) (w 0x4c1358b25044a 0x10a429880ed06b6 0x173455c4b6f80c6 0xf944da826b044a)) (q (w 0x138c32c899b16de 0x18c32686450796 0xd54141826a9573 0x3b41ad82ea86ab) (w 0x18c42984290a62 0xf2c2718ab9150a 0x1914326830910a6 0x110421f858486b7)))))) (q (q (q (q (q (w 0x17841ad83cd1573 0x2645898a1b0b26 0x4c59289aa86b7 0x19344298ac901da) (w 0x18c21486450cb2 0x273c57b4b6f8796 0x1dec3dd876d0d46 0x220c38e87230f8e)) (q (w 0x1c7629e83571642 0x22323b6c3e109f1 0x22745b7841f0e3a 0x19343278a1b0cba) (w 0x164c2f0840b0c8a 0xd6c4478b130132 0x1ad438e889c8f8f 0xf3420d8441111a))) (q (q (w 0x193c1ad888f0f8e 0x18c1aa840b0c8a 0x286c2c9864d0bc2 0xd5642980991626) (w 0x1f421adc5bb0c51 0x6aa38ec8850402 0x289c0d547c78106 0x8542ca48538106)) (q (w 0xbb610982ec8b2b 0x8e211ac20f0469 0x8542cc4239841e 0x9ae108826a8b33) (w 0x8da136c21104d9 0x84c1754237841e 0x220e10989c085d7 0x2af204ec09d0141)))) (q (q (q (w 0x82412d40a189c6 0xf561dd83d484b7 0x16e2209c3bd0825 0x168432a45b98b3a) (w 0xb8e10582e28cab 0x12ca2fbc59f0bed 0x82412c44b3877e 0x1646106859084b3)) (q (w 0x29024e0c1191485 0x82c4db49cf80e6 0x289e2ae8ae0936f 0x1042520c2151495) (w 0x1b0c0024411877a 0x1b1636280048d87 0x1235ec6bd0009 0x1b0400246bf8d7e))) (q (q (w 0x6e369801a800b 0x87206ec6df01b9 0x1bfc10e46c18dfa 0x1b7e380821c8da7) (w 0x87237ec7030439 0x1c54180421d8e0a 0x1bfe39d83c48603 0x19fa1e2c73f0789)) (q (w 0x1efc375467f8f62 0x1b8e3da86e28dd7 0x37200dc7b50035 0x1e9436e40dd8f6a) (w 0x1bb63bd86ec8dbb 0x1bba372c7370dc9 0x1edc3a246ef8e6e 0x1c0e3dc87808e03))))) (q (q (q (q (w 0x1b4a35ec7b90d79 0x1ee437f46d38f72 0x1afe3d986be8dff 0x1236fc7b30dbd) (w 0x1e6c37e40058f36 0xf163cd83c48dfb 0x1d7236cc7710db1 0x1dc43b247058ee2)) (q (w 0x1b0e3b886c28e2b 0x1b5a39bc7710e81 0x1ca438646d78e52 0x1c4e39487128e1b) (w 0x1b12393c7290e4d 0x83c00946c58e52 0x88e1118012841f 0x4a10ac2150025))) (q (q (w 0x84c00942118422 0x88611080128427 0x4a394c8310025 0x21e4009473b90e2) (w 0x1d0643e80128e7f 0x8aa009c7cf0025 0x3c115400b8016 0x46008822a801f)) (q (w 0x8ae2cd83c10b21 0x29022c8c4491501 0x6ec567459b80be 0x1a5c1ab88828e8b) (w 0x191c54283e51336 0x12f426f84290422 0x18c1e684bb09ba 0x17841aa8a1b1572)))) (q (q (q (w 0x1d7658980990b26 0xd323b2ca210ea1 0x55459547718e3e 0x3c00582128ef7) (w 0x1e6e1b183a88f03 0x1e9626380f10c8d 0xeaa3d8c44d0c59 0xd242eb47b38e6a)) (q (w 0xeac365861c8693 0x1ede1b2834c8f6b 0xd8c3dcc1510699 0x1f3e20a8b388f7f) (w 0x2b1a3b8c7710de5 0x137c326483189ba 0x28940d548718c8e 0x21f602e842c90f3))) (q (q (w 0x2cc2512c46b08ca 0x222c27c85a70d26 0x137427188311692 0x4c455881249483) (w 0x38c2c484fd164a 0x4c632484e71696 0x2b9c0418b0b112d 0x2ac43c788331462)) (q (w 0xf3c08084590ea2 0x19bc44584f909fa 0x227444d846f0372 0x197432c85850b12) (w 0x2b74446840f0262 0xf34520889508aa 0x28c62c7875d1626 0x18a4317828b0c29)))))))) (q (q (q (q (q (q (q (w 0xf3452081309487 0x1db44d541319626 0x28c444481310cb2 0xf345998b13079a) (w 0x28c63b485228263 0xf3409884b71695 0x1acc14786128263 0x1482525cb691483)) (q (w 0x15040aa86a513d2 0x19645964a8186da 0xf4c1e88a629563 0xf4e1b28b5c87a3) (w 0x2baa55ec4b70ed9 0x1e445734ac78a82 0x2b86524861c959f 0x1f444b687c108f2))) (q (q (w 0x2d6c5a881eb0d4a 0x2c74585cac30d3a 0x1c7258ecac303ce 0x6ac352808306e6) (w 0x1dbc4f086fb0f76 0x2c2c419815315d6 0x14dc56181b90bda 0x1dba38ec5611026)) (q (w 0x22142908a3b0f66 0x18b415483b512fa 0x111c409871d112e 0x1a7429b844d0ac2) (w 0x1c7656181b9081e 0x187440981f912d5 0x2874510879d158e 0x20cc041845b0ea2)))) (q (q (q (w 0x1f4444b85ed163a 0x16142378497092a 0x1c762078ac30e3a 0x1ece3c6858f0ba5) (w 0x1d7444a871d0261 0x11044f98b4a8e3b 0x2bd2241c4830b0a 0x2be42d8475d8956)) (q (w 0x25f658a83aa92d7 0x2c4c38e84831111 0x2d5440944838262 0x8ac36287848e3b) (w 0x29a653486a095eb 0x102c20789f31111 0x440058a3e95f3 0x12ac3244b0b801e))) (q (q (w 0x2d1258ec2d7162b 0x21e422d4b219686 0x21e2595c08310f3 0x2cc2599c08308f2) (w 0x120c44e855f1642 0x16ec57144838262 0x17ac154897c9643 0x25f62dd86290c5e)) (q (w 0x161425f843f0a59 0x22345a58b438a96 0x1a8a098c1310906 0x12c42084483940e) (w 0x2d461e784588823 0x147a5aac7350751 0x274c22c4b5b93d2 0x274e2f6840f0d3e))))) (q (q (q (q (w 0x2d761b684830de5 0x2da62f6840f0da1 0x2dbe44c86771101 0x1da428f4b718262) (w 0x2dd62f5862c96e7 0x5545adcb5b0d45 0xea25bcc36d16ef 0x2d4427c4b7b92f2)) (q (w 0x2df6142861696a3 0x2e062f08b7f8bd2 0x2d9a5c1c10109fd 0x1cdc3cc4b858bf6) (w 0x28fa2fbc27d0bee 0x39c51f479980ba 0x14c403084fd164a 0x2e2625a8b878a5a))) (q (q (w 0x14ac54c8b29147d 0x2de62a08b788a57 0x2e2e0ba8173147d 0x1a8a5c6c5ed0c31) (w 0x18f431b877b14ee 0x1b3c3bd46378a82 0x198452086ae8c7b 0x2e3e33086ae9483)) (q (w 0x2e025c8c6751115 0x193c34b4b81883e 0x1ef25cac31f1727 0x1b2c30f4b978c9e) (w 0x150428f4b99875a 0xc4435a4b9b82a6 0x2e7e0148500973b 0x2e861e784ab09f1)))) (q (q (q (w 0x28744f0896f0a3a 0x17825d2c7731747 0x1d642594ba78882 0x2ea600c83d48eb3) (w 0x13f25d5c9d50af1 0x159c1e64bad823a 0x204c35a8baf8aca 0x14721c0c1530702)) (q (w 0x164c25585e10816 0x12dc5914bb186aa 0x77c1d44bb38cba 0x13e407584ca976b) (w 0x2ee61ed8bb789fe 0x2eee1ed85bd0b59 0x16b25dcc3c91771 0xf6c27f4bbd87b6))) (q (q (w 0x2f062c98bba977f 0x18a25e1c0d90965 0x18aa5e2c3ff07fa 0x13fa5e3c62d0806) (w 0x12dc27e4bc9823a 0x12cc38287829797 0x14742e980d90456 0x1eec4f0878d15ee)) (q (w 0xeb444247058d3e 0x14723c1c2a905a2 0x11625e1caf71786 0x1f425d4c45b1752) (w 0x15dc23b862d0f06 0x1cd43a98ba908de 0x1d6c5e1876f0ed6 0x17bc37f83c50e8e)))))) (q (q (q (q (q (w 0x103c44388910e0a 0x15de15483ac878b 0x2d62168c2d10c5d 0x36457a47838b26) (w 0x14742e980490032 0x2ea257ac45b0a42 0x1d6c3a384b30786 0x6406c80050d7a)) (q (w 0x116c290851d0092 0x1dcc50e89e108b2 0x164c2f040058af2 0x197425b86448033) (w 0x2f0e1ed85b08e8f 0x2f361e684bb06a9 0x2f3e2fe841b0bc1 0x14cc260816f147d))) (q (q (w 0xe0c0074bd18a5a 0x48c08f8b0c97a7 0x12fc5c34a5d94ba 0x2e1e363878a961b) (w 0x8d25e6c41b1799 0xf6c27c4bd58056 0x1a8c1c5857a97af 0xea44eb857a97b3)) (q (w 0x2cd659a878297b7 0x15425eecbd706a9 0x5bc5494bdf87b6 0xa141e3861697c3) (w 0x164c00c85e90132 0x16cc1ff85ae97c7 0x642208b6697cb 0xf9c27f4be78b26)))) (q (q (q (w 0x2f165e284f897d3 0x2f125f5c7190351 0x3bc2644bc58bf6 0x52c4fb44c98a66) (w 0x131a5f6c5310c92 0x18625f7c429001a 0x126c5b845f38be6 0xff45db4bf18b0a)) (q (w 0x16f45214bf38792 0x102c2994bf5878e 0x2dce5b981a897ef 0x29525fcc6c70f5d) (w 0x154c1e64a558552 0x2df25fec55717f7 0x2df62f085e9089a 0x1a8c18f864f0d29))) (q (q (w 0x1dd439a8a070752 0x25f4237857d0efa 0x1b7c384825a92fb 0x1c260918be88dbf) (w 0x25f25ffc6731125 0xe2c352497d8b76 0x30062a3836d0afa 0x1aba601c02f0469)) (q (w 0x300c2d64c058c0e 0x2c8444b4c038b5e 0xeb2603c46f08ea 0x137c5564c09863e) (w 0x300a605c5bb165a 0x17f42f04c0d969a 0x30462e283cc981f 0x17a4302805f04d5))))) (q (q (q (q (w 0x17042d64c138bc2 0x2ef62e08bbc982b 0x2ab2604c7351811 0x305e2dd8b2d09c6) (w 0x30661e485c51559 0xd943518b950751 0x102c2928b509837 0x30761258b0a96a3)) (q (w 0x1ad2264c4c90a59 0x1a6a60fc60314a2 0xd941d44c21867e 0x30963c485b89847) (w 0x1304613c16b0a61 0x30a65e8841d147e 0x2bfa615c3650755 0x100c5564aff8836))) (q (q (w 0x20c51e4c2d8792 0x30c62da85ac985f 0x292434f8ab30c31 0x30ce3ba8a070eee) (w 0x180c61ac38f0d69 0x18ac125869a986f 0x2c2a61cc5fb0b8e 0xa041694c3b8cc6)) (q (w 0x30fe1e48b70987b 0x22121e9c3d30c3d 0xe3c5854afd95fa 0x150438e4c41871a) (w 0x12b4208471d8a6e 0x284e1b28a128823 0x14fc4098c410d65 0x2b42be4c438a6e)))) (q (q (q (w 0x29243ba845b0c3e 0x2884222843f0ea6 0x11d42058b670ed6 0x225c5f180991762) (w 0x11542c985bb0b82 0x16d444e853d0a2e 0x31161ff84f8815b 0x2b4589435586aa)) (q (w 0x1a8a056cb3116de 0x164c6064a5994b2 0x220433d8c479126 0x2b65b78b31015a) (w 0x2f8a1aac4bf06a9 0x224c2dd85c1179a 0x2f361aa888b0cf2 0x2f8e25f8bdd1625))) (q (q (w 0x311a624c4c50c99 0x2f8c623c88b0cf2 0x2cc4056888d179a 0x2d12056cb6f111e) (w 0x2c4c2e0809917ce 0x195c22a85170d26 0x2f8e2a88b44979b 0x170458d4c4b8132)) (q (w 0x2234625869306aa 0x2dbc0568657179a 0x302434a40ad9662 0x2c2c2bd865b0efa) (w 0xaa416482cf03be 0x1f44168862f110a 0x11bc23a8477112e 0x18cc4288887000a))))))) (q (q (q (q (q (q (w 0x1d9a168cb3116de 0xb24318435586ca 0xd944be46318c16 0x18645d1879c8ecf) (w 0x14f420784750bda 0x225c2dd8b129637 0x22545988b1b179b 0x133c28e4c098b6a)) (q (w 0x15e43dd870513c2 0x274c619869f0b4a 0x103c23a85ed1636 0x2c2a58dc4e90a7a) (w 0x290c31483410c16 0x14168846f0fea 0x18cc5988851110e 0x14f444a840f16de))) (q (q (w 0x17ac1e24005913a 0x18cc288850d0e0a 0xb4629e840f16de 0x1e341d68a550ba5) (w 0xf163be87730e6a 0x11dc52186310fa1 0x7341e2857d08de 0x163c31f8bad1066)) (q (w 0xcfc6018b0b110a 0x1416887f50682 0x13a429e840f1126 0x225c34d831f0cb6) (w 0x3024349864f1636 0x2dbc3198895113a 0x165a58b111662 0x204c1c481d91109)))) (q (q (q (w 0xb461858c411616 0xf343ce87b31061 0x1ac42f5844d0c32 0x2e942be82d10d66) (w 0x220433d88930b82 0x94434b840f08ea 0x2dbc32b86930b6a 0xd745aa42d19662)) (q (w 0x22541688bcc878b 0x2dbc00286570d26 0x9446218b4b1662 0x2cc45b780050cae) (w 0x16e2002c0ad111e 0xbaa168c6550786 0xf0e18180ed06b2 0x14b2318c1070351))) (q (q (w 0x8aa382c44d0886 0x5bc0cd47398e72 0x19142f68b968f67 0x301c2dd85a7112e) (w 0x11542da83ff166e 0x13e429b889d112a 0x204c0e0883294ab 0x2d44549816f1716)) (q (w 0x1a7c52e87bb143a 0x1a4c619864f0afa 0x13f45928b0d0a6e 0x22742f68475097e) (w 0x2c4622383cc94bb 0x196458983db1642 0x295452e88970d26 0x225458684bf09f2))))) (q (q (q (q (w 0x29565988b6f1696 0x2c3425f8c450aa1 0x295432b86931696 0x2dbc0568005111a) (w 0x2e32002c88f1662 0x12ac59b40ad88ea 0x297603680c094ab 0x18a431785ff1839)) (q (w 0x2e2e30486b09637 0x2e5e1e686071689 0x2c4a3d2c7a50c89 0x140988bcd8b82) (w 0x2ef2603cb3116de 0x4c45898c098b26 0x2cc40028b6f183b 0x30ce5988b6f188e))) (q (q (w 0x28744f0878d15e9 0x1ef434f85a50f76 0x22542f6840f13a6 0x18cc42888871866) (w 0x301c349864f113a 0x16964468b3116de 0x22164428a3b14b1 0x19324e9cc1d1695)) (q (w 0xf6c29a859513be 0x2c344b48b51164a 0x6e452c49df897e 0x28744ef8b4a9477) (w 0x22542f6869f0f76 0x1a4c327889d13a6 0x2cc45b78131180e 0x22122d2c0050b4a)))) (q (q (q (w 0x162c0dc81f70402 0x169423784790fa2 0xc7c349864f113a 0x2cc40028c070d36) (w 0x6e40fc8afc8b4b 0x196c58d8a42910b 0x2b042e286930d36 0xf1c61f85a5112e)) (q (w 0x2cc40028b6f0262 0x2dbc55281308b4b 0x127444249d3800a 0x30ca442c5850b12) (w 0x277e2d2853713a6 0x7e4398896d15c1 0x16142c48885093a 0xc7c4ef88950bda))) (q (q (w 0x2cc438e89d30d36 0x4c42a088130a6e 0x22744468b6f000a 0x2c345a5471d8b4a) (w 0x14dc5f888970e3a 0x16960028b6f0b4a 0x4c432b8bcd0d25 0x1438ecb3116de)) (q (w 0x27cc5ff40058b4a 0x22161f085ac8b4b 0x13223a5c0510e95 0x105c1e644c9882a) (w 0x274e142826a92db 0x13fa11ec23d13d9 0x2ada4cec3e3133a 0x11b24efc3c90cc2)))))) (q (q (q (q (q (w 0x23c51f49ed811e 0x137c4cc4a3f812a 0x29041e64af589c6 0x13261e584c89483) (w 0x2c6257ec4030d25 0x2e3c1e64af595ea 0x1e642354b1b8aa2 0x1e661f089f3133a)) (q (w 0x14ca5a8c1ad1065 0x3ac27f4b8f97fa 0x1e663b683e10f32 0x1ec08081b516a1) (w 0xf241eb8bb696a3 0x2fc602d8468979b 0x11925ffc4230bd2 0x105c6074c0787b2))) (q (q (w 0x14cc077852a981f 0x1a8a295c41f1332 0xf242b54c1d8ca2 0xab415986c69867) (w 0x302404c8bb09883 0x311617889b69763 0x2ec65ee8bb11601 0xf325eec40b08d1)) (q (w 0x1ebc1684c47897a 0x90413b86c70f16 0xb4617f86190c3a 0x168c168846f0f31) (w 0x292431988511122 0x281c34f86a50eee 0x1952168c5ed0eea 0x623d6c7370f5a)))) (q (q (q (w 0x1d1c04c83cd082e 0x2c4c5a585931812 0x147204cc0051112 0x11ac57c8b510eba) (w 0x1dcc4f0877d0df6 0x11241c0475d87c2 0x2744de84a91066 0x102c2368b51147e)) (q (w 0x1bec3ae851d0a3e 0xf843b989e10efa 0x1db425584c31602 0x123455e83cc813b) (w 0x2c5c3cc87d1090e 0x276447809d0703 0x226c1688bb11129 0x225c5a5877313c2))) (q (q (w 0xb460028889113a 0x1e6423783810af9 0x144448b4b0703 0x2fe432a42d185a2) (w 0xbfc26a87ac890f 0x2dbc1688b1285ff 0xffc23242d1911e 0x12a632c8644891b)) (q (w 0xbfc34f475d896e 0x26416842ff8d4a 0xe0204cc89b16de 0x223c0028889013a) (w 0x26444a8b6f05a2 0x2665a4888b1626 0x26204ec4171309 0x110c3144099965e))))) (q (q (q (q (w 0xe062428a7485a3 0x2cb43b6863f1109 0x171452147d18b76 0x2c4a428c3cd0916) (w 0x22245b780990fa2 0x122c55047d1800a 0x225626184fc9123 0x2d2a44bc3c7169d)) (q (w 0x1df23e8c89b0fa2 0x92c31749859312 0x27cc43e846a9313 0x12dc1c0487d87c2) (w 0x2224587876d0f32 0xc141754a75800a 0xb461688a429543 0x2645b78a751351))) (q (q (w 0x17ec5e340998fa2 0x26a62208aaa8fa3 0x191a53ac5c10d25 0x15bc2bf4af985ae) (w 0x16ec4424b018c32 0x19ac339889b1126 0x165c6098b809137 0xf8c236802517d2)) (q (w 0x107c2998bd102e2 0xac61483cc82e3 0x1e6427f85b30806 0x224c1f088851712) (w 0x14dc0b885990ce6 0x14f444685471026 0x22244478099113a 0x22645c88899000a)))) (q (q (q (w 0xf3425a8b9082e3 0x14ac4cc84850916 0x26429e888d0a6e 0x144448899111e) (w 0x222444d888a8a57 0x14ac2cc8675000a 0x5c644e889902e2 0x5c4295c5371619)) (q (w 0x26444e853d111a 0x309a0b8cb4b111e 0x3ac3b64799898a 0x16c2409c3e109fe) (w 0xd0434d489b848a 0x3052587c5c3161b 0x91411a4b1387b2 0x2cbe22483cc962f))) (q (q (w 0x310a5a4c9f70c91 0x5c4598865704a2 0x223c04c888d16de 0x2dbc295809882e3) (w 0x162a04ccb4b02e2 0x22240b8cc3f02fe 0x14ae04c81f7000a 0x223e1eb84c309f1)) (q (w 0x262598c17f0b09 0x5c6002888902e2 0x28ce1eb899d1465 0x224c1ec85c112d5) (w 0x28cc44586791356 0x5fc5b8817103ce 0x144448099187e 0x11042d241718a56))))))))) (q (q (q (q (q (q (q (q (w 0x5fc2c281710ae2 0x2640028889187e 0x16964f2834e8a57 0x13e2295c52b1721) (w 0xf5c23288938a4a 0x144448c3f02fe 0x2e444b5c09916e2 0x222461f817f0b0a)) (q (w 0x14ae04c852b000a 0x30fc0bf85710b09 0xf1c0b880051112 0x26429588990262) (w 0x30fc0bf858512d6 0x2d2c04c80051112 0x12fc1eb84f8800b 0x26438e800482e3))) (q (q (w 0x2661d9869a800b 0x1a6a295c65f0d65 0x55428f471d867a 0x266e2c9899a92d7) (w 0x26ae01580eb041d 0x254a509c53d1425 0xbe2519c9b107c2 0x8fc13c843909ae)) (q (w 0x215a17cc189030e 0x17b4458416382c6 0xcc619888b69697 0xeaa5a7c11d0fed) (w 0x27646154b5186c6 0x144c5a74b6f8a7a 0x28162ba88b7140a 0x1a925a7c5930bd1)))) (q (q (q (w 0xf8c27f4b7186da 0x58e0b281629713 0x2a525c8c41f1151 0x56c3624bb18d96) (w 0xbec3514bd182ae 0x30aa5fcc36f0752 0x1b0a609c36514e6 0xf3260ac15902ba)) (q (w 0x1614613c5610aba 0xd7c19583a89853 0x28ae24c8a2a9887 0x215a4c3c417130d) (w 0x2c5a625c011001e 0x312a013c027053a 0x163c618429d8016 0x30c61cf8880962f))) (q (q (w 0x179a625c09f08d9 0x30c441a4c4d8892 0x1a9453383aa989f 0x14cc077852c94cf) (w 0x314e1c686b298a3 0x315645083991069 0x10b262bc22f0b5d 0x278c28e4c59887e)) (q (w 0xe1c1c1829c98b7 0x67c07081a28707 0xa1c14586b481c3 0x317e124823698bb) (w 0x2dfe00c859316fd 0x312642b89b51891 0xb96172865b0c8d 0x1d2346c68d0d3d))))) (q (q (q (q (w 0x1d60cd819d051a 0x31860738a9910ad 0x318e19a833b0539 0xf32632c1530355) (w 0x75c4084c6787b2 0xf8c04a846a83af 0x31a62a88530812b 0xa9a5ffc44917fd)) (q (w 0xe441128287046e 0x13e44d584fe98d7 0x31be21f84a498db 0x84a539ca730755) (w 0x13745884c7181d2 0xbaa588c5350a66 0x19343228c738612 0x316662c846a98eb))) (q (q (w 0x193263bc4bf0c99 0x31e625f86450612 0x12fc63c82eb0c99 0xad45d88c2a98f7) (w 0x31f6215852e9763 0x16b42d982490469 0x1782640c3db18ff 0x16ca4e9c5e913a6)) (q (w 0xff45884c8387c2 0xf32642c46d08d2 0xf8463f4c8787b6 0x2a542b785809913) (w 0x1ac4226856a8adf 0x29a430d45818d66 0x1a6c34b85b50c9e 0x322e1f084fe94d3)))) (q (q (q (w 0xd0a646c3ff09fd 0x1a5c128830b076e 0x2f762378bdc876f 0xd2a647c5bb0b5d) (w 0x5fa648c2d906d2 0x18a2649c58b0aba 0xdfc3584c958b8a 0x220c18187810c06)) (q (w 0x1914078869704a2 0x17a264bc6570c8e 0x187a64cc5e30886 0x11d45804c9b88f2) (w 0x20e40e587d69603 0x17fc2f14c9d91ba 0x22a433e8914993f 0x328e1cd80049943))) (q (q (w 0x191c32280f11106 0x2c39f4ca58d2e 0x13742654ca7801e 0x3c39445278a4e) (w 0x217a654c0110016 0x32ae005800f0022 0x18ac31784490c29 0x91c18183448c2b)) (q (w 0x32b65f283e8868b 0x16ba657c5930b65 0x13742634cb18b26 0xde01b81429967) (w 0x32d623b847f1219 0x32de29e853f105d 0x32e649985131001 0x8aa65dcac10c5d)))))) (q (q (q (q (q (w 0x1162363c6c70f0a 0x103c22d4cbd881e 0x14d4551842a997f 0x20842a389349983) (w 0x2b0c2b84cb7996e 0x195c3584cc38b12 0x331e32c817e998b 0x184a392ca070e49)) (q (w 0x193c58a4cc9889a 0xf1c1e48570962b 0x293e65b8a4e9997 0x1aca65bc5ed108d) (w 0x492664c6b11992 0xf32666c4fd164a 0x32a2667c497093a 0x15442b54cd1850a))) (q (q (w 0x138c5d7844713ea 0x335612f8c9e99a7 0x129266bc16f0a65 0x19f441a4cd98796) (w 0x337623a857c99b7 0x50a66fc8310b09 0x2b045fa4ce18076 0x540194bf58792)) (q (w 0x2c42bf845d07f6 0x2e743d1401588ee 0x334c35a40338bf6 0x16ec31540b18d62) (w 0x334e2d384f8973b 0x2622671c06102f5 0x2b042c249898b8e 0x339e33b883499cb)))) (q (q (q (w 0x19841284ce99096 0x33b633186ae99d7 0xf32677c40f0a41 0x16ec4224cf1893e) (w 0x2edc00483ea99e7 0x164c6524cf58996 0x33e629e884099ef 0x8bc175800d13a5)) (q (w 0x193432d82691952 0x32a267dc5930c8a 0x164c32d8cfd969a 0x642c98bfe99ff) (w 0x325c5bf4bff8846 0x3c4394842317fe 0x164c67f8647165a 0x105c6234bff87ca))) (q (q (w 0xa1413180190e52 0x98e1ec83e517fe 0x108c1e684bd0e51 0x164c13185e91932) (w 0x16ba131c3d907ca 0x33ec6548bff8b86 0x326420b80190c0a 0x191432c865b079a)) (q (w 0xf641f2859304c6 0x1816133883284c7 0x98e1f082631419 0x2836654825f1065) (w 0x311e1f48009098d 0x33fe1f384c30e51 0x311e1e6841b188d 0x2fbc26284250e51))))) (q (q (q (q (w 0x34061cd8c0297df 0x642f4828519f9 0x164c1e383df17de 0x283c32d865904c6) (w 0x642e18cd087bf 0xf3462389bb1932 0x98c2c98cff07be 0xf7e507865b0cb2)) (q (w 0x170c2d7802f19f5 0x164c00c82851952 0x9a41354c47941e 0x170c2d7802f045e) (w 0x334650785931952 0x25bc408863d0ea9 0x3b407188430342 0x20f41e787290b0a))) (q (q (w 0x2417541a185ae 0xa0c13088370342 0x21041ad884919a2 0x10fc2208443088a) (w 0x3264623840b0836 0x196c32c8263079a 0x6862c9864d141e 0xf7c0d083db13f9)) (q (w 0x3c417541a1909e 0x164c0d08ca484c3 0x164c64b41a1941e 0x11161cd8c0c87bf) (w 0x9a464c83cd0b82 0x164c32c865b05d6 0xf7c0d0800d000e 0x283c2c98ca5141e)))) (q (q (q (w 0xf341ed8bee84d3 0x1c13185e91932 0x193450783df0342 0x18142c9826910e2) (w 0x68650783df0342 0x98e2fe85bd0799 0x164c003826718fd 0x8cc39442698342)) (q (w 0x1914323826b01e2 0x8a4507865b05ca 0x9a40d085930b66 0x164c2d98249141a) (w 0x283a134c1a1131e 0xe6c17542e587be 0x191c302c8330452 0x9242e683c90cd2))) (q (q (w 0x8a40d0898f0b66 0x178c1728c990c2e 0x21c231ec59304d2 0x18f42e083cd0c0a) (w 0x178c0d0898f0c2e 0xb942c982691932 0xb942dd8a0e85cb 0x21c2172c1a1131e)) (q (w 0x327c1318ca905ce 0x6844c785b30492 0xb942c982690bc6 0xf2432c899a84c7) (w 0x18f62e083cc8c0b 0x32a4301860516b2 0x92407882e70c8a 0x178c0d0898f0b66))))))) (q (q (q (q (q (q (w 0xb942c982691932 0x180c33442e584c6 0x197c30b46059952 0xf342e086050452) (w 0x98c172864710e2 0x92413485e31932 0x164c0d0898f0b66 0x98e03081808343)) (q (w 0x11a2134c41f08d1 0x1732172c4910136 0x142c40146058806 0x14244a045078a0e) (w 0x1ffa283c507101a 0xbb2284c9170a26 0xbb6184864101e2 0x141e28385091245))) (q (q (w 0x13f2284c40f12b5 0xffc59b450b81de 0x184c35b466989f2 0x33ca309c3cb0ab6) (w 0x1ade41a8a0f0cf6 0x13f432280e918e5 0x212a419c871096e 0x1852506c8450342)) (q (w 0x6ec3184bef8b8e 0x13e41ff869a8c63 0x1f340f08842981b 0xb1c14e49b39366) (w 0x11d44524c47859a 0xb2c14e4c739166 0x153c2c44ca9858a 0x313621f8c4c99a3)))) (q (q (q (w 0x2202679c0f90291 0x6cc0cc4cfb872e 0x3e467981430616 0x45c08d885699fb) (w 0x1bc1c886b499ff 0xa2c2c84d0388a2 0x149e07785268b23 0x327251fc09b147d)) (q (w 0x443c049b39366 0x1d661df87588f03 0x2fba3d6c5a10f59 0x78c67e4bef844a) (w 0x1f3e1e387ce993b 0x2eca038c0711a05 0xdb431b4bb38aca 0x1c622780708c6f))) (q (q (w 0x22635f86db0111 0x1b6e4a181c1105d 0x5ea5cfc025173d 0x32ea67ec0070012) (w 0xdcc52c4d038586 0x263c2c987789a0b 0x341e20f8c848ef3 0x317e01785ab18bd)) (q (w 0x1fb2684c9d50af5 0x2a02685c91308ee 0x10fc2144d0d881e 0x34465038a889a1f) (w 0x12ac3264d138eea 0x16bc5f285cc9a2b 0x2e1e5c385b88b5f 0x345e3f084791209))))) (q (q (q (q (w 0x3466051809f0e51 0x185a60ec36d1839 0x1d0268dc5e31932 0x3476005800f0022) (w 0x148a656ccad0b65 0x27a43514d1f881e 0x1da691cb9b1a43 0x4410a445188a2)) (q (w 0x83a692c00b001e 0x137c3334d278022 0x1fa423c890e8ccf 0x172c201848c9a53) (w 0x34ae25f8644891b 0x3372696c4bf1649 0x4143624d139a26 0x2d962128b649a5f))) (q (q (w 0x1a6a698cb530d2d 0xa2c2f14d338806 0x2c543514d359a36 0x107c59c4b158a3e) (w 0x212c0d088469673 0x17c0318a929a6f 0x34ee1cf87f49a73 0x84256dcadb0d65)) (q (w 0x218269ec0110016 0x2186008800f0016 0x34fe34a86a90c55 0x18b26a0c5c70d35) (w 0x19841e686070162 0x350e34d85c50d2e 0x351635886230d29 0x350a6a3c1511041)))) (q (q (q (w 0x16ec6014d459a8a 0xe5c61d8d449a93 0x30ee6a182c71a82 0xe24585c3971615) (w 0x249a6a0cc3b070a 0x351a6a1c905081e 0x171c69f4d4582be 0x30ee61d8d41059a)) (q (w 0x2b4269fc9f50b11 0x18245854d41881e 0x351e61d833d066e 0x30ec19e83371615) (w 0x2aae5558b24867b 0x30ec31586911715 0x351c19e8389058e 0xe2633d8950867b))) (q (q (w 0x254608981070ffd 0x3c008800b10d9 0x5540af88109617 0x1fdc08488a69717) (w 0x71c3f0410992a2 0x2c39d4c3b8386 0x329a6a3c00f0022 0x124c3174ca78022)) (q (w 0x35361ff89689a97 0x19a26a7c3fd12d1 0x169c07482130842 0x20c469689690c92) (w 0x2a4c6a683cd09c6 0x12fc2988aa30f4e 0x35460a886309a9b 0x354e19281c50751)))))) (q (q (q (q (q (w 0x49238ec5c30e39 0x355600680070672 0x15a26abc5eb1435 0x35660ce819900de) (w 0xb8c32a87130f5d 0x19f4490471385ea 0x3417547af8cee 0xdcc2a08d229ab7)) (q (w 0x357607484fc9a47 0x31a2d2c5a50a41 0x1f726afc2910516 0x6e423780af018e) (w 0x11ee23d85f2815f 0x15142a182fb0f59 0x17b454486a10752 0x15142a187428be7))) (q (q (w 0x2be63278af89ac3 0x2c226b1c4250bd1 0x194c3634b098a1e 0x8cc52646538ca2) (w 0x293662087848d8f 0x150c31a847d0e71 0x2a243508a950a8a 0x1cb43988a071492)) (q (w 0xfe42bf46358756 0x18d223ec47d0c32 0x1a342bc46358bda 0x2be03d80ae8d1b) (w 0x246a39cc0690331 0x359633d87af0b26 0x207a2fcc43b0bf1 0x14f42a389150f32)))) (q (q (q (w 0x107c6284d678a6e 0x274659489d09ad3 0x34226b5c41f1651 0x1a8c52c87c30d16) (w 0x1a1c3428bda9a13 0x56c35c4bdb9a12 0x34262dd869482b7 0x24744538d650c8d)) (q (w 0x2ffe1178bfe9adb 0x19ec48d4d6f8b26 0x196c4328d6f1ae3 0x97c4538d6d1362) (w 0x97e45387af123a 0x28a45ce82850c29 0x247a6b6c5a3123e 0x11f42f94d73965a))) (q (q (w 0x1cd44ea879d0f76 0x17543ca87930f1a 0x7346b985f38bda 0x35b26b9c25311de) (w 0x7cc2c44d75852e 0x54429b881f1aef 0x354c1a78a890ffe 0x1e3439a86cf0f76)) (q (w 0x35d42f685d50f2a 0x26c43388d73122e 0x229c323858f0b2a 0x20fc46c83650d3a) (w 0x230412f85cf04a6 0xaec43247958c66 0x247c6b68d73857e 0x8ac52689b89adb))))) (q (q (q (q (w 0xd2c64885d5062a 0x1eec39a86cf0f1a 0x35b42f686a10f8a 0x26c433d865b1236) (w 0x218c48c87950c9e 0x23641b2869d114e 0x230412f85cf04a6 0x97e45387af0c66)) (q (w 0x359c299816f13a1 0x175629e89150a6e 0x1e562fe84170bcd 0xea422c80af08bd) (w 0x1cd450e83cf063e 0xa2c480898f0d36 0x17043e287bb0522 0xf3435088651626))) (q (q (w 0x193c32d85eb0816 0x178c2f488711ade 0x359448d8ca51932 0xd9445389b10cf6) (w 0x162a057c91d11b2 0x1ebc45349d18922 0x333a057c0af149b 0x32462c585890aba)) (q (w 0x229a6b6c7dd103e 0x110c5214d719ae2 0x16ec34e85d506b6 0xe022eac547103e) (w 0x7344be85d51562 0x150c29e874a8bab 0x2b9c2f9847d0a8a 0x175448f85ed1512)))) (q (q (q (w 0x173c48c88ef08aa 0x2e722f9c1cd0c66 0x196c35085eb1ae6 0x1a823a5cb2d0c9e) (w 0x247c2f680ad1566 0x29b43234ab38e96 0x17cc48f858f0bda 0x275455989010baa)) (q (w 0x1ccc3c68a071492 0x19c4395872d0e62 0x245c0e683a91362 0x162a536c5cf114e) (w 0x196c5964d738372 0xafc15d88651aeb 0x35e62dd8ab11976 0x281c54485370b09))) (q (q (w 0xd946b983a90e5a 0x292454586189af7 0x17b41b283a90e62 0x6fc6b6461988de) (w 0x35ec30c81b90392 0xec1e646199362 0x1b42c680cb0ac2 0x1f7440f8865199e)) (q (w 0x7240df82a9161e 0xea44dc87ff0372 0x1a843e287351aa6 0x186432786590cb6) (w 0x26c46bc891f0bda 0x20fc1b288a714da 0x18662dd869a8b1b 0x11ec115841315cd)))))))) (q (q (q (q (q (q (q (w 0x2e1c3c2874d160e 0x11f41568c410092 0xeac4c081ad0352 0x1bec3c68a4913aa) (w 0x1eec3e087c30e6a 0x1a5c32786a10f8a 0xc6430c891f0bda 0x218c48c8917039a)) (q (w 0xc7c2d1863306ca 0x104e1908323064e 0xad43ee8ccf163d 0x196451485ed14d2) (w 0x1ffc20986970d36 0x163418f89ff064a 0xd944538d710b46 0x1ebc057883f11b2))) (q (q (w 0x2be46088a704be 0x7240df8d6d122d 0x326a12fc1b9039a 0x21c42634413856a) (w 0xe7c057447b8c9a 0x12ac3278b5a815f 0x133c1fa87ac8b1b 0x15f42bd82d90862)) (q (w 0xd3457b851f0d46 0x1c7c5108a070ee6 0x1d3629e86f312ee 0x26e65038a211629) (w 0x10dc1fa84db0f59 0x1a942be81870d46 0x6ba514c5470af6 0x1a5a534c34f13ce)))) (q (q (q (w 0x2ba536c65b066e 0x62c4cc40af872e 0x107c2f48643150e 0x33cc00f81268317) (w 0xb9c1838303028a 0xc841558a64803f 0xea41d5810d0646 0x1f437c872b0352)) (q (w 0x2b4c391899500fe 0x2452183c365069a 0x1f74183815f19a2 0x218c48c88ef1922) (w 0x24746b28d349517 0x246c34e8ab30e96 0x18d448f474b8cf6 0x62c48e85d50be6))) (q (q (w 0x19ec48d874b1202 0x23bc48b86711362 0x1cac3c688a71232 0x1cc4524872d140e) (w 0xaa41d5873313aa 0x342416a418b8372 0xbb448d82270452 0x26c433d82eb1106)) (q (w 0x153c0fb87990a62 0x94c48a881f0316 0xd2c0a5815f02a2 0xeac3958995069a) (w 0x2bc16b88a70552 0x230441f88d906ca 0x44435c418b8372 0x220c1768d0885ab))))) (q (q (q (q (w 0x1d9c29b8d670a62 0x359c63a45d59182 0x3594652857d05da 0x2ec4399891d13aa) (w 0x247c15a847f0756 0x26c433d891b0baa 0xc1c0a5815f122a 0x7cc0f789170fba)) (q (w 0x229c431891911de 0x23041b280af05ae 0x94c15343078372 0xd2c03d822d0be7) (w 0x1c5c4ca81ad063a 0xc946a9872b12ee 0xd9445387ff0212 0x1a8c29b8ce4845b))) (q (q (w 0xad43278659123e 0x245c0fe87dd0d2e 0x27fc19383211452 0x1eec1d483ab063e) (w 0x265437689d50e56 0x207c0a8834d0e46 0x6e40c5822d060e 0x2bc16b88a711de)) (q (w 0x18cc41f88d906ca 0x18d4573418b9182 0x3214205841f123a 0x24042ea829f123e) (w 0x26c433d874b1236 0x1e34453891911de 0x1cc4524872d140e 0x24541a582530296)))) (q (q (q (w 0x1cac4ca834d02be 0xb5c1b282a90756 0x245a183c8c1015e 0x245440f830719a2) (w 0x26541a6815f02a2 0xb5c15483ab0e56 0xc1e4608365015e 0x18741298d571239)) (q (w 0x281c524834b1566 0x1cac3968731132a 0x175623a83650756 0xea231ac0870d71) (w 0x1c5e4c0872b0632 0x57c1a6874d132a 0xbaa3a5c67106ca 0x1d9c6b3874d803e))) (q (q (w 0xbb45434ab39182 0x240448e8d65194a 0xad423f85d51762 0x245433d891b1362) (w 0x2bc16b86330e96 0xbb647788c1114e 0x1e640a1803b17f9 0x7c17580e901c6)) (q (w 0x1d2c48a82ed0fba 0x2bc16b883f0c66 0x7e47788c1114e 0x38e05780ed0e99) (w 0x38c00f8ab3123d 0x229c4d8867b1236 0x7e46c818b015e 0x1c5a071ca8b107d)))))) (q (q (q (q (q (w 0xd3439189950df2 0xbb641f891502be 0x1cac3dd8bf91451 0x1c8c4ca86ed13aa) (w 0x207c0a88547069a 0x229c477801f0ce2 0x23641b280af05ae 0x7e4608633107e)) (q (w 0x162434b853716a5 0x1eec1d4831f13fe 0x5441a689950e56 0x7c48b80e3103e) (w 0xd9405782d7114e 0x62c460883f11b2 0x7e41f88d904be 0x1ffc0e283070459))) (q (q (w 0xb5c460818b003e 0x1ebc41f88d9015e 0xaa41d5401f914e 0x7e1cf801e815f) (w 0x33c00b83f514c5 0x1a8c21c804709b6 0x6ac0d4857b0afa 0x27543dd8189030e)) (q (w 0x1c8c4ca86ed0df2 0xdb40a88547069a 0x57c29e8bea81c7 0x7e1cb801e8317) (w 0x8b61c6838f10c9 0x26c2183c6711245 0x195c4d845d5968a 0x26c23a5c6b30e2f)))) (q (q (q (w 0x2f1c2a8474d998a 0xc1e32b830690cb 0x2472480c03b0191 0x163c20585d90ba6) (w 0x14cc48a49238bd6 0xd32514c14b02be 0x28a40d489950636 0x1cac4bb878d1246)) (q (w 0x191c357835d0752 0x20fc46c88a70e2e 0xc7c50889fe9517 0x3ac0a14a8b9516) (w 0x65c01e8649098e 0x15945d786ab0322 0xf61168a8b0ab2 0x1dbc37d831b1301))) (q (q (w 0x12ac38b86488323 0x229c17681910a3e 0x236441f891502be 0x1a4c2e0891a832f) (w 0xbb645389b10cf6 0x2ebc17686a70e99 0x2494460803d0e96 0x248c357403d803e)) (q (w 0x6a451483070c8e 0xbb639589770f1a 0xbb46a9835d0e95 0x249445387ff0212) (w 0xbb6460801f107e 0x15ec25589c90a0d 0x25dc51087730a3e 0x245c0af89810de6))))) (q (q (q (q (w 0x14dc2ac8563122a 0x230401e810905da 0x7c492883f11b2 0xc2c34b89b0807b) (w 0x1d2c357828f0722 0x1752176c01f124a 0x24943a582ed0d52 0x298a176c03d003e)) (q (w 0x44402384d70872 0x61c2be857b021a 0x275457881ab0312 0x1cb439989770dd6) (w 0x27fa183c1510e56 0xc1c1d4831f0d2e 0x245c0cb855107de 0x229c431891911de))) (q (q (w 0x14dc46c8363107e 0x1b3c0c8834c832f 0x153448a896b0ede 0x229c32484ab032e) (w 0x20fc0a888d906c6 0x249417687170a6e 0x230401e881f003e 0x1aca0c8ca4d007b)) (q (w 0x8b20cbc3050612 0x26c432b86b304a2 0x8b600f8925149a 0x2d14359828f155d) (w 0x8b452689af0cae 0x64600f8191124a 0xb5c16f803d1241 0x354201ec8a71182)))) (q (q (q (w 0x298a116c1510ee2 0x134176c4cf0862 0x15ec2be810d0222 0x26044d28b570a3e) (w 0x1c8c37c8b6313aa 0xfbc48b815f069a 0x15645d78563122a 0x20fc431891911de)) (q (w 0x54452f43078a6e 0x44402386b88873 0x54457881ab021a 0x1be40c482790d82) (w 0xc841a687230dda 0x23bc1d583a90646 0x236445388631232 0x32ea023c1510a6e))) (q (q (w 0x10e402342798b8a 0x20fc4538307103e 0x44402582ec808f 0x147c2bd857d021a) (w 0x6a40d5835116ae 0x25dc4ca89e113aa 0xbb60af872b0e66 0x1341a889e516ad)) (q (w 0x43408886b90096 0x12e0af81a90356 0x147c2bd84ad0a29 0x1bcc4bb8a210ee6) (w 0x1c5450889210096 0xc9c19186c1043a 0x2464477831f13fe 0xfbc09488a710c6))))))) (q (q (q (q (q (q (w 0x2402026c8d902be 0x1f7448f81ef093e 0x1ec36082b10566 0x246447781ab0096) (w 0x12e154815f10c6 0x96c158840f0901 0x1c2c10e8c410eae 0x10c439b87430dfe)) (q (w 0x15ec2be8051099e 0x1dcc1a88b570a3e 0x1bcc4bb871f1442 0xbb402683ad0096) (w 0x24541f7891702be 0x207c2ac8baf0ac6 0x11c1b0836306be 0x229c431891911de))) (q (q (w 0x11e29b883f11b2 0x15ec1b084cf0479 0xeb4218851f063a 0x1b243b98d531886) (w 0x25dc1768beb1442 0x260456886f30dea 0x24541f7891702be 0x23bc2ac8baf0ac6)) (q (w 0xc9429b88631232 0x207c1b1822c8097 0x11c3ff81090096 0x229c460803d0322) (w 0x20fc46c801f124a 0x7e46c883f04be 0xd3201ec6570d65 0x12e1d48047862a)))) (q (q (q (w 0x7e1cb839f003d 0xb52026c15702b5 0x7c4454051821a 0x56e3308380803f) (w 0x16e20c8cad51505 0x9f430e861b07ee 0x17ec316422d84ee 0x96e084883e847b)) (q (w 0x27dc29e815f1371 0x103c5ab427782be 0x1bfc3b1851485ab 0xa0414585e685db) (w 0x18bc3058c10860f 0x1264678431d8c5a 0x31a1fbc31d06a3 0x127c317443180da))) (q (q (w 0x170434d44398b7a 0x12660fe85888903 0x97c41f839f1115 0x259c29e893284bf) (w 0xde41be829c893f 0x15ec278899286f3 0x13bc5b9437d95f6 0x1a8a1bec37d09d6)) (q (w 0x190c65244ad8a7a 0xa1c5ce44d78c82 0x11d43f34507851e 0x16c228accb50fb6) (w 0x19e445745d58b86 0x11dc481460b8cfa 0x190e2bd857f0a7a 0xcc653883310fed))))) (q (q (q (q (w 0xca653883290ff5 0x13a4084810b0fe1 0x1aae0078d3c8217 0x198c364c3390d2d) (w 0xdfc1bd8b0a8e17 0xb24167878086f7 0x1fac19387d28e2b 0x1d2e21285e68e2f)) (q (w 0x1f7a3a6c40f15ed 0x213a3abc7ed0a7a 0x57c1be476399f2 0x1dc638d833286fb) (w 0x1f6e48181551039 0x1f7640a86711059 0x17da00ac6d50029 0x10de34f86a3086e))) (q (q (w 0x1e02218c2c90861 0x240c043098612 0xd7414945f7800e 0x1ffe0af889e8dab) (w 0x66a40fc6031481 0x198434b483f80de 0x114c070826290c7 0x154c07d819a84c7)) (q (w 0x229e07c81409117 0x452460c5bf0c5d 0x1cac02549018dc2 0x12e37989770e3e) (w 0x2456301838f1989 0x67a2bbc72b0aed 0x350c49d426384c6 0x1afc3738160922f)))) (q (q (q (w 0x337445940d981b2 0x19ec33b8a0c82c3 0x1484208851e8d7f 0xce432d86968823) (w 0x242c2f6890c8dcf 0x24664eb8cdc9217 0x246e45283271221 0x2492490c0fb0291)) (q (w 0x182c6b849239402 0x21343368844924b 0xe4c146819a9327 0x191c0788882935f) (w 0x1f1435149c98c8a 0x27fe637835a93af 0x1a521bbc3771031 0x70440c46958cb6))) (q (q (w 0x2836303835a9403 0x1aaa514c53f15d5 0x293612682818502 0x3c00886770e7d) (w 0x22ba531c29d0016 0x22d2538c6770ce6 0x11ea1c4ca710712 0x3192545c7810022)) (q (w 0x22a2557c53f0e32 0x1f2a559c9330ce2 0x11ea575c1c10396 0x1b6c427447b8f02) (w 0x22e433889668db7 0x2bac0eb87cc95f7 0x2bae0e08af083af 0x20d2392c7250c59)))))) (q (q (q (q (q (w 0x19c446846bf8d7e 0x208a5a9c89f162b 0x71c3fd4b5b837a 0x77c3f84b63839a) (w 0x19c44af4b73839a 0x19ec4024bc79166 0x349423d4c658fee 0x144c488447b8022)) (q (w 0x144c3e44c9b8ffa 0x15f464d84770fd6 0x144c4b34c9b8af6 0x14f46854cb5901e) (w 0x32d2668c57f0af6 0x32d66688c9b0a7a 0x33460e581dd0fe1 0x33443e681c70f91))) (q (q (w 0x244c48586a499a3 0x7d416283b899e3 0x33e63c08a1883eb 0x1d5c49a8cb90c85) (w 0x7d2321cc9b196a 0x57c49a41f5870e 0x111c2b44c9b91a6 0x232433688d0996b)) (q (w 0xe1e1c38bd29973 0x2f4e48784770fd1 0x2eda4f6c42313d9 0x34261f0876d09be) (w 0x349e007800b1a4d 0xee269ac3db1705 0x20821c3c1f1070e 0x17a269ecaf11302)))) (q (q (q (w 0x2a244974d578422 0x183c2248d5e9acb 0x19b4499460f8c22 0x19b44ac46119256) (w 0x114614884509abf 0x292a052c0a51a31 0x16745c34a4b8ab6 0x83610686528b3b)) (q (w 0x17e213cc3c904f1 0x7bc648459f8b3e 0x38e0e080e28bf3 0x2aea116c21b0459) (w 0x1974525420b8416 0x8362d0820c8ca7 0x2aba1fbc2c907ed 0xf2466c4a4b8382))) (q (q (w 0x1aae14286aa955f 0x20ba55dc5ed1275 0x150440b4b8782aa 0x70c3e54cd99186) (w 0x2bce57987f09a33 0x359e42781bb105d 0x35b642481bb1051 0x346657981bb1a31)) (q (w 0x35c641281551255 0x75c3f08b5b1085 0x2d6e6b6880883af 0x14c26b6c3cf1705) (w 0xa642344d79897e 0x2c744b54d7b8bce 0x2c764ca89e1069a 0x1ee26bec4bf0a59))))) (q (q (q (q (w 0x6ec41547b986da 0x2afc6674d7f9016 0x2f5e5eb83cc957f 0x360627f8ac3190d) (w 0x2d6260ec5411839 0x73c3e64d839062 0x73e68c8af31022 0x14fc66e89e319dd)) (q (w 0x35144204af382aa 0x5546774d199716 0x211457888249b0b 0x362607382109b0f) (w 0x20e268dc2111a35 0x32f25b9cb6316e6 0x7bc39c4d8b88ea 0x280650088388e73))) (q (q (w 0x19226b1c2671ac5 0x7bc0cc4d8d896e 0x7640e688109b1f 0x73441e4a019402) (w 0x15642984d9191ae 0x23840e688449b27 0x217c0e687289b2b 0x365e01d80c290bf)) (q (w 0x31a3b2c7651979 0x18c5f84d9983de 0x2c9e2058b2680c7 0x30aa356c6ad10c9) (w 0xe0423248658552 0x366e1cf800497e3 0x19326cec30b0721 0x15a26cfc0ed01de)))) (q (q (q (w 0xd9413b4da19062 0xe443594da38e3e 0x19746c64adb95b6 0x369602e846a9b1b) (w 0x5fa6d3c659156d 0x10742964da99796 0x36b627081429b57 0x320a6d7c3ff07d5)) (q (w 0xf844098c6d042a 0x36ae6d58adc9b63 0x20f440e87b9117d 0x2b74212852c9b67) (w 0x36de25a817e9b6b 0x31f600680e718f9 0x96a6dcc3970009 0x108c6d8410b8216))) (q (q (w 0x8d212dc99d13e6 0x1024522829b0042 0x862de862f0b62 0x27d2292c52516f9) (w 0x26a45be4dbb87ae 0x332a6dec83116b2 0x36fe0f981371422 0x1f4c44f84791761)) (q (w 0x22cc45c88a51162 0x370e09088949b83 0x13ea68dc2211a35 0x85468d4dc587ba) (w 0x32414480769a37 0xdcc54440778186 0x371e64389688513 0x1a4c18f864f14b1)))))))))) (q (q (q (q (w 0x2ad43234dc98d36 0x22ca6e5c69704a2 0x373645287d30826 0x232c466828911a5) (w 0x12dc59b4289902e 0x1a6a6e8cab11b9f 0x2d342dd86650686 0xff427c4dd3965a)) (q (w 0xe9e36583a69bab 0x1b2e3e98bb1113d 0x227a6ebc14b0699 0x376645c88b307a6) (w 0x50c0a3830d01fd 0x376e22485e081ff 0x33ba6eec6711161 0xca445047658eca))) (q (q (w 0x244c67789348653 0x2e1c49a4ddf92b6 0x109e2208426970f 0x147c6b2cd651259) (w 0x37865038a211bbe 0x16843ad823f0df9 0x12cc6158bf904e2 0x1d6e1d486a309a2)) (q (w 0xa6014802509fd 0x23ac686c5ed1a19 0x206446d88e311ae 0x34344244de391ca) (w 0x210441e88471022 0x1d6e06d875a9bcb 0x1bcc5038a3714cd 0x1f2a533c9770e56)))) (q (q (q (w 0x20023e5c1c9037e 0x2d6c40387fd1a1a 0x147a403cde50376 0xc946174d0d82be) (w 0x1fe43ea82b5020e 0x7e40f981f71176 0x19b44844c2f8372 0x1da46864de79222)) (q (w 0x264c3088de99302 0x16f427c81010956 0x309c1ff8c8d0b8a 0x14dc0dc858315c6) (w 0x16f62ae8ac10b16 0x2fd457185c51971 0x1846613855d1582 0x1ccc4ea8643142d))) (q (w 0x1c9439646439856 0xcc432183a90552 0x2382321ca1506ca 0x30ac65cc8a10cf6) (w 0x103c28e876f0e6a 0x1bd7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,174),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,4371425231985412696714233838344356115507191822),(12,1094504467595583690),(13,127242025229758921382625287),(15,14362820694),(16,1085494517749588166),(19,11879637135),(20,14429577351),(25,1139543212648267957),(27,7416311777694326096007),(30,1139547611231649980),(35,11584825526706659319834),(37,86742825904327642453377050),(38,117570471193471488694116358),(40,117570471175457090184601610),(49,114363102224523),(56,76472122120488911333630093),(58,544755278406032920444406988938),(59,515044717463179285298995609736),(68,193138594659002634868287946758),(74,968388282986668167),(76,136904768495777),(78,1058459725644046478),(80,136355885326525),(82,932341339932188702),(86,111225787599529900205940815),(87,1441249191900184608),(88,1139540462124204220),(108,1683603422718953213516427619811334),(110,127242468005662085500534803),(112,8117414157133615882380),(113,2535548817783202240660741470543901),(127,64078972100324597892792456),(132,117657944973335),(133,963857191876878359),(152,133605763907758),(173,9335174032310597722319),(176,106394327000142494650777632),(177,716158662817660982),(180,707150362641645626),(184,1094495120404373705),(190,981886983952629915),(191,123709286916303),(197,309514329630138465305336471574),(200,1085497268072161446),(203,139102986346675),(208,1094503917570736158),(231,711654513233231905),(235,1008893188419747873),(250,869295894763380881),(261,2028404386284037923462673126735878),(262,37783396502000237560561704),(263,91819019944070),(264,94018043199622),(265,98416089710726),(266,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(277,194621209362531),(278,111234457600773039487164461),(282,95668787273862),(283,126455112851590),(284,126455515504774),(286,1139543212648169648),(296,16712106153),(300,1342104577746755594),(301,1058472920455184591),(303,117653516066849),(304,116010960453811),(305,321263112565330333312722423503567937839244),(306,1062978718233223343),(308,1058466322915647630),(309,837765199746654346),(310,1053944578930204810),(315,8458542304514273450104985848602655),(316,1121528813467541680),(320,98967926169768),(324,7707939643711617683618049972248634),(334,98967590600758),(360,9298244509318241714379),(362,104576031414278396255363103),(369,11289920813158069854226),(370,1013423729169260689),(373,102266662445202),(374,2434136767347830231678982132613144),(380,212523165492200682788326650029407069528578917757329434),(383,517249969341432039186687935647780430217282),(384,128150416794022560659816468),(387,129206173704365),(388,134702188298408),(398,9187564032779745624237),(404,1116998270905221177),(408,136349642924089),(414,139104932995265),(418,1116998273120755879),(420,109411771653769707727052827),(424,132505379938449),(426,12802603372845937917984),(429,1121528814205984976),(443,7084400972808057208860),(444,851283145185796150),(445,9335061411529963667552),(446,29319845736439718850330655),(448,132505379938511),(449,869298643206905910),(451,58337459990950886725853323),(452,1982694),(453,3121505),(467,1661864000654606384),(475,1121530460318736536),(481,12416606363),(482,1950162546862784544),(488,16617114724944771795730637837180223498),(489,309519165813032273038830600224),(490,12027736550504451858438),(495,1139547611231772903),(507,1121528812594897041),(520,57491443542417847953778846112267059206),(521,13577312602188029632529),(531,1053963823470985419),(536,72845455256526777952116878),(539,517249969260297448407461202620828797698114),(540,1085494517279621265),(546,1121523866068074683),(552,130302598029450),(573,8966099522201434030248),(574,111234162421339913628229664),(576,136904701452472),(577,1878069771875614780),(579,2434178864865468816020628893401122),(582,8855486620551492485288),(588,123709823328401),(591,9298276025712023183453),(596,1121529913046376658),(598,14020088509750865256508),(601,12470512451469814947858),(612,8929215044004330725581),(619,136905506840755),(643,1121528813870096557),(644,9298212923638247186507),(645,118207903088787),(650,1080977169931051089),(658,76171182131347190670123219),(659,133055739748507),(661,1139544311153000629),(680,139103053766856),(694,1135030266232520860),(695,2535581007247682056356713288040480),(699,1855580357618237472),(704,76473561110659443088392348),(710,74054491540395679445123098),(712,130307833077937),(714,15705358563),(715,16242229475),(716,16242262243),(717,1090000867430719627),(718,297137347494716228791800496162),(719,307042076882487431396084695084),(722,27808651491857247890653210),(727,9150666051479267508390),(731,13577348635934797078569),(732,13282196222757367775272),(734,41875570507363278666396168736751198267),(740,136905573867689),(746,1121523314097201318),(754,8670987641972487217325),(761,792729752825872427),(763,981886983952621703),(764,123705595469969),(770,1117024664621293736),(773,1884247),(775,76171182140358783877128334),(776,623994626214553097877681578042),(777,626471413208890032881357258924),(778,9298244509318241452204),(780,136905372786872),(792,10551785325185745502233),(794,963141229284086599958348816394),(795,4612203982417885093917),(798,1121524415823773900),(801,188591443217905772762927774815457355671162492595691552),(809,76473524289237686672859340),(810,13724918087124272185396),(819,1135041812513841332),(820,1049465171444646094),(831,14462787848422581518390),(838,7708187196958688130282974519984208),(839,1020099166546597742856454406176),(842,1121529913448792245),(853,130304208887976),(854,9335137990317962666160),(859,132506788806686),(860,14351864145614343323654),(861,8486466158039661658246),(862,14499438098204019736582),(863,15771877406),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,1040455772629491847),(868,136905573703833),(869,3772884750793626197420324711481376),(870,15828423431101860151328),(871,3547451),(872,37782916774058281973399612),(873,14499591230488700059682),(874,8707655931444491026493),(875,3350793),(876,3318029),(877,9298167906338033598497),(878,3481873),(879,262473513392650549699564290058),(881,3449113),(882,3547417),(883,136905506594969),(885,3416349),(886,3514653),(887,3547421),(888,3023135),(892,3514655),(893,3547423),(894,14794739135668052885538),(895,14499591248083033849922),(896,3187015),(897,3219811),(898,130306826453197),(899,990912324880752787),(900,127008022716551),(901,139104932503705),(902,3350827),(903,3186995),(905,36272091640008663909163026),(906,1085466478256726161),(907,1116971876787626000),(908,1292586425543950368),(910,136904701386921),(911,3416379),(914,126039408962314107372666940),(915,3350845),(916,711649014735487006),(922,3547457),(923,14942313105852063088706),(924,56825306493165181198278795),(925,1035908187906162790),(926,9039999100585275711690),(927,1089951383434608754),(928,1116972981198831736),(929,15052993570294320398402),(930,26296350451642499535708185),(931,1139544311555875029),(933,1062978719373934731),(934,104576695564622343550132250),(935,1508768004824694864),(937,3481935),(939,9298140877039728304144),(940,282280555275775397087943393298),(941,284378989985798848779419333305396402693296112412147744),(942,1121529913046393045),(944,2892119),(945,9298140884736309698590),(946,32342160285472444838887450),(947,5050916748228279694518374927654944),(948,2842911),(950,127008023134415),(952,118479157797546218477649944),(956,73450914556265487358607560),(957,11585118278274758623261),(959,61357597517900201402712124),(960,98968060395688),(961,76171477315286115515269330),(966,3383659),(967,3416427),(968,3481963),(970,1085496716705767594),(971,118210788794503),(972,1094495670428213395),(973,11806208973589243494429),(977,1139544862318485724),(978,9003105606939157643476),(979,133605361377430),(982,297140974714950986839901093940),(983,16242098231),(984,1085489020191482032),(985,66499000473371151367766155),(986,34156139261156903793066016),(987,11585118263981107462170),(988,11585118260681968443421),(990,37783212016548400826384464),(991,11584848044704326213661),(995,10551893412126692425745),(997,702640711069343775),(999,8486488679886492393677),(1000,1139543212648112304),(1005,8043708243427744768027),(1006,16644276252),(1017,684627416971264024),(1023,837719562094108699),(1027,326709956585053006364697732129486480351261),(1033,127008023109779),(1039,626472924366178059217324802221),(1048,133605831188693),(1049,1094498968695120058),(1055,66498483964537087903039633),(1064,76171514199766512648708300),(1065,24181431293125797785845777),(1067,80273610948662),(1069,837749804301860922),(1071,58034269170230913495998497),(1072,927840490828922958),(1073,139104932765880),(1074,11806713413031996907552),(1076,981864992377716826),(1078,1008886590141939808),(1080,133605831123122),(1084,24181431311140196295327758),(1086,70730683825120790760251596),(1087,1135006073687965820),(1089,102266997989522),(1090,1044962122311327951),(1093,66196547657538609962229900),(1095,1094492920844198035),(1096,1085485721589465289),(1097,995415928602190022),(1098,133605092409491),(1099,8671005660219488985293),(1101,1044962120431968425),(1107,55617266144289887205113992),(1120,1085494517749383337),(1152,118477903405421912725274630),(1157,8855491110951476633678),(1162,9335174031210683146397),(1163,8634085152673193787467),(1164,11843318655411913613344),(1165,1117005962520567865),(1168,7859141725703172726920),(1169,16913186940),(1170,1884374),(1192,963853886832238615),(1193,2031846),(1204,133605361377478),(1205,12765561280206010277917),(1206,1058462474557808840),(1207,12322934001327489499206),(1208,827018908498896205596313862214),(1209,113813011112078),(1210,14430126151),(1211,3383583),(1212,2629919),(1213,1445673074652561430),(1214,5050916748228279694518374927663136),(1215,1292568831210160160),(1216,10551947470165694996502),(1217,6420237140058287759494),(1218,1589806406348177440),(1219,1058459725644292241),(1220,1121528812326559913),(1221,1292568830941724704),(1222,8264979067335235330075),(1223,1094503917638443206),(1224,12986944725439260139551),(1225,136354878177310),(1226,3383611),(1227,8855473062466563088465),(1228,1058466873409683663),(1229,74962367014719950362837190),(1230,118211460325511),(1231,1139531116342493384),(1232,116562259992721),(1233,954876934080757899),(1234,10551947470165694996494),(1235,86441775180659589822799886),(1236,121510196502728),(1237,116009685147786),(1238,2031703),(1239,41875144472763757057525538908229812372),(1240,2031830),(1241,1008911880251637793),(1242,1094477525801844870),(1243,282280554095039643588122443794),(1244,1032515441575152628765896966170),(1245,8560329705974331457736),(1246,118211527385238),(1247,10551974489564368805902),(1248,118211795427475),(1249,2629947),(1250,309514328670813196232205615135),(1251,1139543212648366288),(1252,1099011914909302969),(1253,19647258394216945615552526),(1254,132506252337312),(1255,9334975834338937225364),(1256,123708950970513),(1257,8670987639222433071242),(1258,3514721),(1259,1945623766286172220),(1260,1445708812874547232),(1261,132506252288160),(1262,3121473),(1263,1139547611030405333),(1264,3383643),(1265,2892123),(1266,2842939),(1267,2580767),(1268,3121499),(1269,1134987379708313724),(1270,1058459725174284427),(1271,1013431426891784399),(1272,139103322103968),(1273,1040449725382910154),(1274,139103322218696),(1275,1414228693312036890),(1276,16644685902),(1277,14362869824),(1278,14362591262),(1279,5050916749743348250800121921994896),(1280,864778000343506977),(1281,139104060407989),(1282,9150301215920327696438),(1283,3416445),(1284,136354475982944),(1285,14315123807345938333762),(1286,9335174030110903369933),(1287,16644292638),(1288,139104933011640),(1289,309514329630174497402702397472),(1290,16644571200),(1291,16644833376),(1292,1139547611231699122),(1293,1094504467595583658),(1294,3383631),(1295,2892111),(1296,3416411),(1297,139104933011688),(1298,8634058125577939419334),(1299,1080987619922919581),(1300,104576031436796394391986205),(1301,1139543210634641553),(1302,1085494517078286505),(1303,16712106041),(1304,1292583126337929242),(1305,16644694215),(1306,990912328639307915),(1307,1134992872366907451),(1308,8929061886975671803965),(1309,48663876447975390342250552),(1310,19647110820264355939139598),(1311,113809252556943),(1312,76473745650166570851860680),(1313,9298244509318241714380),(1314,132505111175335),(1315,8486340030308973068315),(1316,3481969),(1317,3579078221848289452046),(1318,128105185681579),(1319,1135030266030686301),(1320,129206173802669),(1321,1080987070167130256),(1322,1035946125621264467),(1323,7084382987553988771984),(1324,37783211921949166198521888),(1325,7674750867052342616200),(1326,53199119357155448965939336),(1327,1445688469694595098),(1328,19647258443769736931311642),(1329,133052987965608),(1330,2028404384168011861222355525255174),(1331,47691166112753945995491317746042888224),(1332,18136064199188363872485390),(1333,936862532081139847),(1334,136905506693301),(1335,9298167940976341516444),(1336,1884275),(1337,19647258443765338347929626),(1338,136905574113481),(1339,3121467),(1340,129207784136843),(1341,1058466322848465038),(1342,129207784038539),(1343,1139543212648317098),(1344,4612172457219889520669),(1345,1085497268072218825),(1346,132506252443855),(1347,1058466323049865370),(1348,14020088508102268911676),(1349,73450582451812417672675496),(1350,12885426206),(1351,118211393167510),(1352,8302003220902328230038),(1353,1094495120404332698),(1354,13577366650333239574576),(1355,1040449725315760270),(1356,114363102093451),(1357,123709890977992),(1358,7084252354570109820987),(1359,936862535503962271),(1360,103916332540050),(1361,120410617782426),(1362,128108205932745),(1363,8855301946026721869968),(1364,116562259968199),(1365,995413728840712327),(1366,1135044011537268948),(1367,1008923428546789520),(1368,1121529914053157077),(1369,16644784218),(1370,864792845294567576),(1371,1121530463741853896),(1372,15101173963),(1373,8634085101539662078048),(1374,1094501717474189519),(1375,8302003221998886633617),(1376,132506252378321),(1377,15101173920),(1378,139104060407869),(1379,104576695564619044209549341),(1380,1094498968963555482),(1381,1058466322915647686),(1382,8154384215269987958920),(1383,15680295474736128606282),(1384,27808651491856696322809878),(1385,309504657042854804172140847118),(1386,127007620407462),(1387,1099011915513651410),(1388,1292566082363932698),(1389,76473561092630749182853276),(1390,8634067138824709456076),(1391,11806479192865420607517),(1392,1914091971287842864),(1393,9298244509318241820880),(1394,73752592532275843088703636),(1395,13356005721448725102666),(1396,1121528813870252208),(1397,10551974491763392094230),(1398,29319698112917294823981078),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1401,279806791223248854758038175773),(1402,616566986089566315569118585039),(1403,12765709902292852490266),(1404,133605830336563),(1405,16913465468),(1406,136905573933257),(1407,1139539913509396685),(1408,34156139369260888915304480),(1409,1589814654229102662),(1410,29319698112943136233275424),(1411,13577312604388730871887),(1412,12987052816778052313120),(1413,1008905284121591904),(1414,136904768299161),(1415,136904701190297),(1416,986403230916870298),(1417,1121523315976560841),(1418,136351924568119),(1419,127006881423459),(1420,1121530463809020113),(1421,9335174027361318961352),(1422,8377239354492949303023205873852442),(1423,123709018022033),(1424,76171514199766513923891408),(1425,9003002017000365203609),(1426,14430126215),(1427,113812741693515),(1428,114363102478471),(1429,24181431311140196295327761),(1430,136905574195431),(1431,130306356682952),(1432,123709823811791),(1433,34155069322960886986653713),(1434,76171477315286115515252910),(1435,1035946125889749192),(1436,71032878391039350506381512),(1437,15906644173),(1438,130307229122760),(1439,1562802403186180128),(1440,10551929453568162258970),(1441,1094498419207758029),(1442,1139547611231781084),(1443,62870046267194771252543623),(1444,94909679945346522674585626),(1445,1053911039865626678),(1446,136904701657257),(1447,1094503917571096746),(1448,11806208973588706623517),(1449,16644522042),(1450,1950094376806318112),(1451,12765561280205473407007),(1452,9298276039463033012434),(1453,8855148809893817745441),(1454,10588994112040552849437),(1455,29319845686895725909377038),(1456,240188175867049786649616834577),(1457,864774697848676383),(1458,1058466323049701515),(1459,8707921672962785788108),(1460,309519165923766794971811274812),(1461,1139544312227045589),(1462,129758144512075),(1463,309514329630138468605683433504),(1464,14020088505352482938909),(1465,864778000075071521),(1466,132505111232621),(1467,309520072064724675183499501597),(1468,4612208486017445355549),(1469,1292568831210225696),(1470,9298240006267967611082),(1471,76171292834334579537576138),(1472,76171182131347190535807180),(1473,14430027799),(1474,76473450479738995181469900),(1475,9298140883638609731611),(1476,118211392749703),(1477,711654509138894875),(1478,13577366650333239771216),(1479,986399382491603098),(1480,1058459725509378102),(1481,16711614581),(1482,16711065657),(1483,76473745663681218024734920),(1484,34155991687204313848217632),(1485,12765709898993713274909),(1486,1121528814205984944),(1487,118211594018951),(1488,14429085767),(1489,1022603456381929453790673100874),(1490,874050651667683820802778193994),(1491,1062978719844114637),(1492,827042477460455760500823244872),(1493,1932097572630626384),(1494,118211594150041),(1495,139103053611165),(1496,309519165923712737481087778833),(1497,9335146994218279608473),(1498,11806353092076122865689),(1499,1089990971021230278),(1500,1089998118048161993),(1501,1085494518957662409),(1502,1121523315976626377),(1503,127008023060630),(1504,8966203116541158547657),(1505,1044962121573015718),(1506,9335137998014275797193),(1507,16644964464),(1508,118210788843673),(1509,133605092925590),(1510,1089990971021189321),(1511,1085496717980950733),(1512,123615100291544634567647238),(1513,8929151952371149709393),(1514,95668787273879),(1515,1040449725651370188),(1516,37783211944482009621430304),(1517,37783396411922745173442592),(1518,113808983597131),(1519,9335092954321689174215),(1520,8966104026352293486731),(1521,9335174031210750632136),(1522,127008761258150),(1523,73450951463264434129682638),(1524,127008022642823),(1525,29319845686869884500394006),(1526,777500098112323837167787278395),(1527,9298280541963685331113),(1528,1085484072322023622),(1529,1089990971021205705),(1530,9298244509318174744777),(1531,120960977158219),(1532,114859759342597481028821024),(1533,995415927863967901),(1534,121510733349021),(1535,1121523315976298665),(1536,37782916796570231252451357),(1537,1044962122310992040),(1538,1139544862318362829),(1539,1040445877025063113),(1540,9187573052624927908041),(1541,9298280542513911357651),(1542,1121514518809747640),(1543,1085496717980852429),(1544,1121528814004502732),(1545,37781330205425513064038426),(1546,122407096840658888262115334),(1547,9298280542513911357661),(1548,1135044011537342665),(1549,940931153109499728499986358304),(1550,114852565094406981922807837),(1551,1139539913106604205),(1552,136904768495769),(1553,11806479192865622130720),(1554,14905509701243808317480),(1555,123709890822301),(1556,123709018407069),(1557,11806479192865622065184),(1558,1135044011537080521),(1559,4564002723181297032928555589623839),(1560,1302582),(1561,8265136760399987286172),(1562,1139540462862180509),(1563,1139539913106366621),(1564,1139547611097555113),(1565,1008885483583037465),(1566,7084346957107501006992),(1567,15101239470),(1568,123616834470152191827386402),(1569,11806208973589042167833),(1570,282280554205729115229634494482),(1571,1085473625149415478),(1572,73450582456301171074187318),(1573,932356186829086859),(1574,129206643695786),(1575,442398),(1576,120960977551507),(1577,1139544860908757149),(1578,4295409694),(1579,1044962122311000233),(1580,70730204160228680669446282),(1581,1589821252104241226),(1582,139102986313901),(1583,15637995687),(1584,7674777865008324853814),(1585,869296444452053046),(1586,15436283928),(1587,1040448076048335047),(1588,1139531116342476954),(1589,38219199569457789008807764962986541190),(1590,118210788909194),(1591,8265082710607321956496),(1592,98416425255046),(1593,1080977166776803382),(1594,1094498968359354514),(1595,1094498968963571890),(1596,1094498968963571893),(1597,8966135553749580988562),(1598,579422437386256546727319494803),(1599,1040455772025503878),(1600,8523413693780588871814),(1601,1040455773166624934),(1602,986402131404865678),(1603,1040449725651321031),(1604,8523413693780991524998),(1605,127008023109782),(1606,128107534688406),(1607,1121528813870399654),(1608,123705796829329),(1609,1013431426086076573),(1610,1121528814205796553),(1611,1139547611231772898),(1612,129207784546474),(1613,9298140900131283918875),(1614,6678437513345541177480),(1615,1085496717980573866),(1616,14631485530),(1617,187),(1618,136905574211810),(1619,1089970077414260850),(1620,869293696008462390),(1621,864790096045736000),(1622,8523413693231168536710),(1623,1094503917571063974),(1624,1094503917638443174),(1625,995415378779332754),(1626,9298167940976811344081),(1627,8633787863964255625246),(1628,15436611648),(1629,1085495068646342832),(1630,12322906976431257542726),(1631,12322906976431257542670),(1632,8634062630277010899082),(1633,9298172442926768193692),(1634,1139547611231781052),(1635,9187582064221826457807),(1636,9335151511563211866284),(1637,1135028616763613340),(1638,968389379210018962),(1639,123709286916241),(1640,711652313672720417),(1641,1049465722005807314),(1642,1085496717980590253),(1643,990912328102027403),(1644,8043618171438351753274),(1645,10603913246),(1646,12987016787981905813536),(1647,1094498969366208720),(1648,7416311777694326096017),(1649,7490215850328657715346),(1650,132506252443860),(1651,10604142622),(1652,16241639454),(1653,139104932765865),(1654,1139547610761887925),(1655,12765628834750780792858),(1656,940910601039015841510602686524),(1657,6789217058629136621704),(1658,599232500292500700848365093064),(1659,1121530463943221479),(1660,76473745663672969002844328),(1661,1581110),(1662,837756402579759239),(1663,716156463526002742),(1664,1044962122311098536),(1665,8892375602350840471697),(1666,37783211921949165929889821),(1667,1058466322848104590),(1668,9039994594235728453839),(1669,9298086833846011830353),(1670,12765561280206010277919),(1671,981899631557959818),(1672,15385147569556775731260),(1673,309519165923789313519502458912),(1674,133605830836307),(1675,8265069165717538734161),(1676,981871590654828571),(1677,9298240006262598221958),(1678,1116991675178483832),(1679,12765628834200420999194),(1680,1562817797959680060),(1681,37783211917454912755327005),(1682,124806650757288),(1683,98967590600871),(1684,8929151952371149840465),(1685,1099011914909573335),(1686,133605361377415),(1687,1012654900665982928595003260938),(1688,14020646993489933598780),(1689,136903225057464),(1690,127008023060503),(1691,1040418382992457758),(1692,1094495120404078731),(1693,10671554584),(1694,86446239585456102966550550),(1695,139103322046624),(1696,264946977058585753522872246294),(1697,8265123242997524987979),(1698,981870484633411611),(1699,1035926881885814886),(1700,9187564043226314031272),(1701,1085495067438088337),(1702,1094502817254269082),(1703,1094495120404390089),(1704,10551803352778528759833),(1705,11806208974138932191257),(1706,9187311814154826997899),(1707,8670987639219748421766),(1708,41875225666782005104206695762565955729),(1709,102266662445195),(1710,118211594313875),(1711,136355146186855),(1712,123315045737123898500644930),(1713,1058470171944280203),(1714,940906974040123966614305194044),(1715,9297870667660967288857),(1716,1058466873409659027),(1717,1058466322915647623),(1718,14428987415),(1719,9187573052624927580329),(1720,8486484144393913065499),(1721,15101198369),(1722,1121529914053157045),(1723,123709823361177),(1724,1094495670428688538),(1725,71335294263840300300902575),(1726,1094495670428688586),(1727,8928926776787827171359),(1728,8523409190181699584150),(1729,9298276039463033086162),(1730,104576031414278396255363101),(1731,708171221535739103332985470998),(1732,770200758566076550),(1733,100949475383920686996774982),(1734,1139544310817661106),(1735,56825306493165181198278796),(1736,7600923336364719194145),(1737,1139531116342124698),(1738,8486367051903113371681),(1739,62871558931738411075223692),(1740,62870636581023926715531404),(1741,159),(1742,7084401006901038776476),(1743,133605830647955),(1744,76171292771278136769462476),(1745,1032515439619671655611617468447),(1746,936862535571259531),(1747,9187573055373639852232),(1748,8966131047950527881366),(1749,8634067138824709456011),(1750,7859263322892843270280),(1751,1049465170840576134),(1752,1040449725315235974),(1753,777488611213829415970521333810),(1754,8117553796213143863435),(1755,8302021239699354034383),(1756,193),(1757,9335065932723656450247),(1758,623996742166846378499186073800),(1759,5050921698178590426475167734767767),(1760,5111761502068839273129533849911328),(1761,133605092483219),(1762,968389382095683719),(1763,8966158071747718054092),(1764,75264192123261402676166688),(1765,9187577560622266056856),(1766,111230030769521959713120310),(1767,8966153565948933161160),(1768,75264598474116210959696072),(1769,75264524642109967161622680),(1770,118211594559689),(1771,1414215499172503602),(1772,5111761487557965824537955056091168),(1773,1058470171273437386),(1774,15704465514),(1775,856730678146176996341057290266),(1776,69291121041790809157195973726378098714),(1777,5111761502069282085085689812615227),(1778,4868357726708844398926162876129310),(1779,136354878570574),(1780,27808651527885493341773846),(1781,313091681574728371800771732475398576275488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c3f2847716dd 0x32d26f6cdeb1276 0x6e42be4def955e 0x23ac0f0857c9be3) (w 0x19ec4954df39286 0x210a6fac8a91257 0x30ee66888031876 0x238a668cd911209)) (q (w 0x236a6c8c93b039a 0x57c3b24df7839a 0x37e606a89b68ecb 0x8fc15682f10632) (w 0x30ac1d48981069a 0x1f1439a86fb0d9e 0x235c0af836519e2 0x20f4483890d1206))) (q (q (w 0x2d5c4f48a88921b 0x24ec6a1884306ca 0x37ee46e893d124e 0x211a6fbcdf71081) (w 0x27846774dfd9b22 0x1416187d69bff 0xaa461588390f8e 0xb0c3ef4e019716)) (q (w 0x351453387c7000a 0x380e420893511b6 0x1692702cc271bc5 0x20e22d2c40f1716) (w 0x381e40c87fb0376 0x1fba704c2c30009 0x201c6f28e0b838a 0x31940ef8cb8900f)))) (q (q (q (w 0x239423a856e9c1b 0x17c4243456f9426 0x8fc43a894709a2 0x308c54484ad0d4a) (w 0xd22268c36517f2 0x13444728a890bda 0x33bc207851d0ade 0x1e344f0877d0e6a)) (q (w 0x15ec3ba8a070ee6 0x236c1b28d6489a3 0x11d45d587c28adf 0x2432509c92f0ade) (w 0x2562486c91319a2 0xb544244bab9bba 0xd2467742d5925e 0xd263c689e1081e))) (q (q (w 0x205c14489e9158d 0x15c2144c8d31196 0x2f9c2c9844d1062 0x1cac3278b1c9acb) (w 0x37761b68c2314b2 0x193c2dd8a551a45 0xc7c48d86970d36 0x235a52ac1bf1bba)) (q (w 0x20743ed8a551b72 0x1f6e4898903107a 0x17ac31684a10e2d 0x2a0470087c71bba) (w 0x1f7439a86fb037e 0x103c677876f141e 0xc9c6ee4a559716 0x209c4ac88b1037e))))) (q (q (q (q (w 0xc9e5c58a55108e 0x1adc6f587c70fc9 0x18b425582a90586 0x6e459d8b3714ce) (w 0x330c2b88b2115c6 0x141938dd11582 0x2e2c29b8ccb0fb6 0x380431643279b36)) (q (w 0x330c2b881b91676 0x1bec50a8dd11582 0x238c677876f0e6a 0x332c3ed8b8b064e) (w 0x18b2193c5371b36 0x2b042b88e031676 0x20840df8ab31ba2 0x1f6c193884111b6))) (q (q (w 0x36e429b8d9b1996 0x2b8c62f82a6864f 0x1fb427f84a10586 0x94c002807b0202) (w 0x16944d28d410f8e 0x20bc4278a37037e 0x256c677876f0df6 0x36e447545a58a6e)) (q (w 0x24d45c385a50fcb 0x366c29b87db064e 0xa5c1d043279996 0x11042f3862d076a) (w 0x330c2b885831676 0xc9c6b28b3709ba 0xc9e6cd83471996 0xed66a9810712f5)))) (q (q (q (w 0x1a6c15f865b0685 0x254c2e282790d26 0x276c0f98c271782 0x27dc4dc45a5984e) (w 0x16f42d280048fb7 0x276c0fc83271b36 0x15a2193c327184e 0x1fb22d2c3c70792)) (q (w 0x16f64a18d0b1be6 0x13f42d3811918e9 0x219450a482789f2 0x1dbc22687350c5a) (w 0x12ac26e8d0d0ad2 0x209c59b48658a6e 0x14dc507864310ca 0x26cc6f785a5068e))) (q (q (w 0x235a321cd9b064e 0xaa439a8ded1856 0x1134686862d0ede 0x20c425585690d6e) (w 0x190c5908595166e 0x366c4d98ae30b4a 0x190e1938def0a6e 0x2acc45487671255)) (q (w 0x14dc321892711b6 0x190e6cd83271366 0x27846d1891716ad 0x30ac395872d0d6e) (w 0x1da63b48cee90cb 0x246c6d1872d1845 0x37fc4ac4917920a 0x1a9450b8bdb0f76)))))) (q (q (q (q (q (w 0xaa4316815f0bd6 0x2c844328a0f122e 0x245e1b2853715c6 0x57c1a686cd0e45) (w 0x2ac43248a0f05ae 0x111c2b484dd09c6 0xd9429b891708de 0x18b415488648d9b)) (q (w 0x15a4223844d15c6 0x14dc36685951062 0x1134704862c8d9b 0x16544188569088e) (w 0xc9c6cd86cc90cb 0x24cc3b388648d9b 0xd94366892717b6 0x1b3632183270a6e))) (q (q (w 0x17ac34f868505fd 0x11c423982c30c5a 0x15f42bd800508de 0x33bc4f087730f76) (w 0x237441c88e302be 0x237c46d88d711aa 0x366c31985370d9a 0x2b8a17fc643064e)) (q (w 0x2ac450746b78d6e 0xc9c35b84470ad2 0x13742b446b79b36 0x17ac3168649088e) (w 0x1a9416182d70c9e 0x1eec002834d0d46 0x33bc3b789e10d9e 0x1b3629b8d9102be)))) (q (q (q (w 0x113431682c30741 0x16544188569088e 0x190c1a386cd0d6e 0xc9c6cd82ff19a2) (w 0xfdc30a46b786ca 0x28541fbc5bb1562 0x1adc65c80050586 0x37dc49346158c86)) (q (w 0xc9c17f86150c87 0x11346d042ff9b36 0x1dd230acbe70b26 0x2dbc2be82a90e4a) (w 0x210c41e87cd08ee 0x1b3c5a446b786ca 0x15a43e284dd09c6 0x14dc2f5844d0d4a))) (q (q (w 0x1cb44ca87da8d9b 0xaa461587258e56 0x1adc0af86cd0c5a 0x1ade1b285371bde) (w 0x2cda3b3c31f1845 0x111c2b487db89ba 0xc9c2d28e090c5a 0x1adc35f815f0d9a)) (q (w 0xc9c17f86151b36 0x1afc17f46b786ca 0x19ec45546cd9b36 0x1b340e688659272) (w 0xc9c17f86150d6e 0x11dc38c87c68d6f 0xbfc30a8cb88d9b 0x37d235bc6b7064e))))) (q (q (q (q (w 0x1adc19382ff0c2a 0x1ade22387b085ff 0x32d23d8c58f1b05 0xbfa46fcb211562) (w 0x137441342ff9b72 0x1adc2ca8da0904f 0x141618afb11be 0x23ac0e686cd0fda)) (q (w 0x244c427893502be 0x22e248bc5371286 0x185448dc9550cf6 0xbfc6cd8327122e) (w 0xd9467842ff9b72 0x1584643432791ae 0x1f7448bc4f90aba 0x17b45b48a810956))) (q (q (w 0x2f1c1b28bab081e 0xbfc4fc8537142a 0xd3457c86a29257 0x23a433688e093ef) (w 0x2acc495895294ab 0x28741e78cbc9257 0x2a2425587bb09f2 0x2eac533c47516d2)) (q (w 0xd9429b8a17178e 0x2b257cca1513f2 0x284c3e08a490d12 0x24bc2b78933125a) (w 0x24ac57c89271206 0x24ae6dc82ff0a6e 0x162a3bfc4ab0efd 0x35944a94a13893a)))) (q (q (q (w 0x17ac3bf4af99256 0x14dc5f38bd716fe 0x2be42ae856112a6 0x28523bfc2ff1256) (w 0x37e23bfc77f06ca 0x308c6158981047e 0x2d263ba8cdc95f3 0x1dfc5e0c61512a5)) (q (w 0x8945ea477f9256 0x36f45f283971b02 0x15745f385930c2e 0x254c6b281f90ac2) (w 0x2f043bf892b05fe 0x1a4a3bfcab31256 0x24ae2ae85610c7a 0x2adc0f38afd0b15))) (q (q (w 0x100c6b98c2295fb 0x18fc5be4bc1863e 0xbcc1398af897ab 0x6246d9834f0632) (w 0x1b3c69e8adf030e 0x1f140df86fb0dde 0xd1c4838327103a 0x9ce1b28b8b1bca)) (q (w 0x6e440388271985 0x1a5c349831f1846 0xc6445842f3868e 0x278469e8a5919de) (w 0x1f143dd81b90df6 0x193c27186a31986 0xd94392827305e6 0x35946f28b8b1c0a))))))) (q (q (q (q (q (q (w 0xbfc31985371996 0x16b2139cd9b0efe 0xbce2e083db0c7e 0x15844958c2717ae) (w 0x9cc403c55d0ddf 0xfe42ce42738efe 0xd3c3ad834c904f 0x1df43ba86cf1bc2)) (q (w 0x1d6e66e838b19ba 0x15f4239c4730eb1 0x1ccc4f089d50a3a 0x8fc24349078e56) (w 0x241c6118c2b17f2 0x17c420784d109aa 0x121e35286a30bde 0x15f4267847108e5))) (q (q (w 0x1f0c4f089d50a3a 0x103c26884870f76 0x2b4120882688e7 0x1dcc3ce8a950af2) (w 0x23742f6834908ea 0x217446b88e511c6 0xd261b2836906d6 0x11cc36780d50699)) (q (w 0x7343b786f31302 0x212416a815f1b46 0x23943198875128e 0x1d6a1b5c4e914ce) (w 0x211c0af81cd0e4a 0x18cc439895711c6 0x2b41e78b1688e7 0x1e345248cbd0ba6)))) (q (q (q (w 0x11d43dd87c1143a 0x121e2078a890bda 0x37ec486836b08e5 0x9cc30a83491b36) (w 0x18cc29b84e90b46 0x9ce3bf868105fe 0xd26484867b1149 0x31946e0832514b1)) (q (w 0x6e40f481eb0c9e 0x332c6f18cc3156e 0x22c20f4c3470a6e 0x103c1b5c94d0cf6) (w 0x1a8c3dd89e10a3a 0x12ac0f48afd0c9e 0x14dc2ca883118ea 0x1dfc6e1834905fe))) (q (q (w 0x2f520f4c273068e 0x332c59b8ab71352 0x7a43bf827305fe 0x14742058bd488e7) (w 0x1eec25589e109a3 0x193c1fe86a309f2 0x309c0f38afd0b16 0xbfc29b81e908e6)) (q (w 0x32e20f4c2730efe 0x9cc0f4847386ca 0x193c6908d0c83d3 0x379459b8ab70956) (w 0x345226ac5371996 0x27841a68d0d05ae 0x1f143dd815f0d9e 0x27da193c327107a))))) (q (q (q (q (w 0x1dbc4f086cf0f76 0x212416a815f0af3 0x17be074888285ab 0x17c627e8c0d0c9a) (w 0x343216acb6905a9 0xb54423815f0af2 0x309c19385f10956 0xd1c29b859509aa)) (q (w 0x7a43bf827305fe 0x12ac3278d2285ab 0x332c40e8b37156e 0x1a5c5e08692864f) (w 0xff46b9898089ab 0x12ac27e84f90202 0x1eec37d89e11a1a 0x15e632786a30f8a))) (q (q (w 0x1c941938c2709aa 0x14dc46b883d02be 0x7a43bf827305fe 0x2cdc2c68ab6864f) (w 0x163629b8ccb1716 0x7dc42484130f99 0x1c942c58a4902be 0x13542da84030e62)) (q (w 0x28ec2c544d58d26 0x13e460683fd063e 0x17c425584d08be3 0x193c35187bb13c2) (w 0x1346613853709aa 0x12ac2c581b91bd1 0x323433484030202 0x13542bc869289ab)))) (q (q (q (w 0x163461384d11072 0xbfc29b82d5064e 0x11cc0f4877f04e6 0x2df41b541e984e6) (w 0x1eec4f0851d081e 0x14dc327863f0d46 0x1dfc17f8ab70956 0x2cdc26e85690882)) (q (w 0x9cc0f485a50692 0x33ba0f4c27308e6 0x7a2139ca8913d2 0x1c7c13b41e99b72) (w 0x191216ac6f304ef 0x2122193c6930b4e 0x19ec4594473996e 0x19ec3e944d1929e))) (q (q (w 0x22a46a8880089ab 0x1f7c1cf81fd1082 0x6e461582b5000a 0x163619384f88af3) (w 0x15e22f8c4dd09c6 0x15bc3e287350df6 0x14dc4108d651986 0x17c437788db125e)) (q (w 0x15e60f4877f05fe 0x1466e839f1bed 0x18542b787c313aa 0x240c29b8579124e) (w 0x37d40f482ff125e 0xa45a341e983d2 0x7a66dc81e88af3 0x17c41d481b91985)))))) (q (q (q (q (q (w 0xd3445c8afb062a 0x377c3b787350d9e 0x14dc6b28b87146e 0xbcc49545f183d2) (w 0x15846138bd715f6 0xbce0f485f10aba 0x17c60e68b3f16ad 0x1cd41d683251171)) (q (w 0x203c3f6877d056a 0x6e40f181e51be2 0x256c20785f1109e 0x24d44a1891308ea) (w 0x6dc08e880e8ddf 0x16f466e808b03be 0x5943778ba30ee6 0x213c6e1870913d6))) (q (q (w 0x11d44ad840f0be2 0xbcc2b689430c2a 0x23ac49a89130a6e 0x246c17f81e912c2) (w 0x382a0f4cdb903d2 0x2aec49e42f3837e 0x16f613585e685ff 0x1bbe4818475125d)) (q (w 0x82392c40f15cd 0x37a441e475b87b6 0x3504507477f9206 0x1dfc3e0cab31756) (w 0xf6c25584ff0202 0x357c4a6481d97ae 0x207640e8952904f 0x20740dc8a13039d)))) (q (q (q (w 0x127624e8b1e839f 0x1e4148828d0d61 0xa84152863f00ca 0x100c56a85ad1356) (w 0x144a989bd07fa 0x6e42c583fd09f2 0x5f40e7849d103a 0x157c21385371b36)) (q (w 0xd1c2b189f50ab6 0xf743cb407983d2 0x1f746c28baa839f 0x1f72146c9e11566) (w 0x285a148ca1516a2 0x2f1c3ee8bab15e6 0x103c5d28cdc884f 0x157e5e38bab142e))) (q (q (w 0xaa438b8a2b0ad5 0x13f414883a909ba 0x1b341b181010e56 0x1f7450a87c1051a) (w 0x285c5c58537141e 0x2acc50b8a0113f2 0xa366cd807903d2 0x237441181bf1085)) (q (w 0x109c4fc42919402 0x1e41468ab30522 0x1d6c5d7428d9b36 0x31d4074864c884f) (w 0x11bc2f8471789fa 0x28545d58427081e 0x285c29b8a0f12a6 0x1e46cd828d13f2))))) (q (q (q (q (w 0x2eba213cab303d2 0x1d6e29b877f1a6a 0x1d6a3cbcbbf0799 0x15945eb84ab0abe) (w 0x157e29b81e90ace 0x19b449c896f129d 0x13fc3a983cf12e2 0x350467781010ed6)) (q (w 0x264c413815f081e 0x157e29b855f1bce 0x285c50781cd1429 0x366c03c855f0acb) (w 0x1e65598427051a 0x50a146c2c30871 0xf32213c0f70232 0x11343a3839f1902))) (q (q (w 0x157e5f385930e12 0x12ac27f81011bd1 0x159e0d08bd707b6 0x1e40f4855f12a5) (w 0x1d1c2b383cc8e13 0x14dc5f38593089a 0x1e4384895303d2 0x11343a3856a8acf)) (q (w 0x2aca384cbe70b26 0xf1c61945678ace 0xcb619686c08eb7 0x27d420183fd131d) (w 0x7a44a987090b16 0x1c262b381b900f2 0x7a43848563142d 0x1e0401d8cf28f83)))) (q (q (q (w 0x2dcc4c78249068a 0x180c35386471366 0x164c2af83db0b66 0xd162ba81b917ce) (w 0x366c52a81cd1325 0x1f043848baf068a 0x1e60f480790ace 0x1cac1cf82910751)) (q (w 0x5541b18005163a 0x195c49388dd1046 0x162c6df8dca868b 0x17042018c8d0b2a) (w 0x157e32b869313ea 0x13fc185811d0685 0x28646c685a70b02 0x9443498a111106))) (q (q (w 0x191a2b3cdc30cae 0x370c2b385951106 0x21222b3ca110cae 0x37a4408884715e6) (w 0x21046a28bea8e13 0x1dfc06585150e12 0x13fc0808139026e 0xd0c4418a190b4e)) (q (w 0x113c1858391050e 0x13742b58581088e 0x16ec2c684ab0986 0x284418f834504a2) (w 0x159c29b86570d26 0xd1c0f480790abe 0x191c26188828273 0x4e42ca8b37068b)))))))) (q (q (q (q (q (q (q (w 0x157c3ad86571422 0xa441a381e900f2 0x1e42af83470ace 0xd14334413983d2) (w 0x4e45d785c10b2a 0x195c3498a11068e 0x2d5209cc1e900f2 0x204441c876f06c6)) (q (w 0xd165c58de90a3e 0x21041b18b7b15e1 0x6c41a288db1042 0x32342c581010372) (w 0x1a4c29b89f50806 0xd16508831f0cae 0x26a41858a510721 0xd1c1a2875b0b02))) (q (q (w 0x13742558a110cae 0x4046f486be868b 0x2454692444f9bea 0x21945b98339192e) (w 0x2ebc6468d9b089e 0x19a425583450ac6 0x284429b813907be 0x1e432b869304a2)) (q (w 0xeb203ccdb903d2 0x55458e41398662 0xd161cd813083d3 0x1e4665856d16a6) (w 0x1fc40e88810889f 0x23aa179ce0705e6 0x2b7a2b3c82f037e 0x1a8c3278697063e)))) (q (q (q (w 0x1dbc4f087350f76 0x22ec20783730a3a 0x22fc46588d3102e 0x1e429b83451186) (w 0x2cdc2558cc30372 0x332c6e88ac11642 0x4c22b5c44f0ada 0x332c2b5858d872e)) (q (w 0xa2441b456b8ada 0xe6c1cf88bf1176 0x332c03c85370262 0x230a144c56d0ad6) (w 0x332c03c8289068a 0x15b4665858d0ada 0x1adc14b81308513 0x113459b89a90bce))) (q (q (w 0xa246b287db0ae2 0x2ada098c56d1996 0x15c422681310e7a 0x359459b87db1352) (w 0x4c6665844f0512 0x3332144c47716c1 0xe6c44e43459aba 0x2fd41e6444f91a6)) (q (w 0x3622b0c55d0ac2 0x147467780490102 0x1dcc50e89e108b6 0x12620784770afa) (w 0x227c33888df11a1 0xe6c03c81310ac2 0x1da40d54081800a 0x784144804881b3))))) (q (q (q (q (w 0x231435b82c30faa 0x22ec20786110ad2 0x216445f88cb117a 0x4c40c180790a6e) (w 0xe6c04085951062 0xe6c4464049800a 0x1e402480819186 0x16dc10640499b72)) (q (w 0x1e443dd87250d3e 0xdc43b589e11492 0x17b42078b690a3a 0x1eec34680ac8307) (w 0x1e4c3c689d50f3a 0x1c92106c4750bda 0x245c462820d0f62 0x233446881830956))) (q (q (w 0x22fc46588d31176 0x1c920c1c5a30a6e 0x60a106c76b0f22 0x4c402480050736) (w 0xe9454a418380f2 0x1e344ea879d19ba 0x1e72144c4750f26 0x96454a804f1bfe)) (q (w 0x8ac3c2870d1882 0xdbc1448ae70bae 0x121c2f6847506e2 0x22ec46688c5081e) (w 0x22fc46588c711a6 0x175212cc5a310b2 0x8cc2d94289845e 0xe6c12c436f87ce)))) (q (q (q (w 0x12403c86330a6e 0x140988183100e 0x60e17f89428093 0x20212cc9d519b9) (w 0x1266dc80790092 0x206464867b113d 0x12602480791946 0x99217fc07916a5)) (q (w 0xbfa132c44d0882 0x2021d2c0050736 0x4c4403844180f2 0x1102098c3a51946) (w 0xe9609880490c2a 0x15a41d282650009 0x169402486150fb6 0x157c58a40498262))) (q (q (w 0x15da098cdb9113e 0x18c422880c512ee 0x33146aa802902a6 0xd0c0928203106e) (w 0x36fc3fc81b1076e 0x19a42c584c30372 0xc7c64684070806 0x302450885c90d26)) (q (w 0x230c45d8b530cae 0x158c40b89f5113e 0x36e403c80490262 0x337459688cc8263) (w 0x20dc51489e10ee6 0x19ec4644265873e 0x7641328004874b 0x23144618537102e)))))) (q (q (q (q (q (w 0x2eba132c6571176 0x195c1d2826514ea 0x227c45f804916a6 0x36e403c88cb0262) (w 0xbfc1ef83a48263 0x12403c889f0262 0xad451e40499946 0xe6c44040798106)) (q (w 0x20440ea87cc8263 0x25040e6884c83ab 0x22ac0e6883484cb 0xe966928cf885ff) (w 0x662203c5c70c51 0x1f2c0ea416d82da 0x2cdc3ed8cf483ab 0x19dc4b144418092))) (q (q (w 0x19ac45b44518ce2 0x1dea243c451116a 0x309a2afcc1d14ee 0x2a6c22045619772) (w 0x15ae58c86ae8883 0x15b647383971131 0x42e084810b1069 0x2a2a18ec2c70639)) (q (w 0x18b22bbc7a50cb6 0x122c6c5ff060e 0x2ad432445a58576 0x16de32c84dd0d2e) (w 0x1726412836d1191 0x2d9a2eaca9b0b09 0x25aa2ebc4950c42 0x1adc2b8461193ca)))) (q (q (q (w 0x20c0d6461599ca 0x35fc5278bea8d1b 0x16240ce815f127e 0xecc1d788cf0bee) (w 0x138434b86af072a 0xf343b68d091556 0x11bc21f85990bb2 0xac674846b0b66)) (q (w 0x404091811f004a 0xf844988bcd1712 0xebe22883890f5e 0x107c2cc8c6d1905) (w 0xa9c00245f787c2 0x16ec4ae8b990552 0x11bc2cc85df0b6a 0x16cc2d881c5064a))) (q (q (w 0x239c674880b08d6 0x48c08f80250056 0x1c2fb8b89075e 0xe243d783e108a2) (w 0x24fc29e8964875f 0x233c2488a4115a2 0x257415a839b0fd2 0x1afe1cd88ce8bef)) (q (w 0x102c2fb8a2f1731 0x16d463f84ff0202 0x26a44988599110a 0x2cb44ae8bcd0eda) (w 0x289423784511a12 0xf2c1d78db10846 0xe243d783e1176e 0x6fc0cd882a8bef))))) (q (q (q (q (w 0x15c03085f70372 0x2f344d483af1b62 0x1db41f08bb709c2 0x212a2fbc7af0712) (w 0x31fc2fb8709873e 0x36c4211859907c2 0x10843d78389075e 0xebc3d783891b62)) (q (w 0x16641cb8c7e8bef 0x17dc4738db10846 0xe243d783e1075e 0xf846258898875f) (w 0x17de3d78389075e 0x17dc386c0291b61 0xe243d783af152e 0x17de1b986a2875f))) (q (q (w 0x1b040a7814d0c69 0xc6419081a9035a 0xc6c18c8a60829b 0x5440258af1029f) (w 0x18d6467882b1472 0x1ea418c86fb0d19 0x34a415a84131732 0x33a431a81ef0fd2)) (q (w 0x25742da839f0736 0x243c1c486190d36 0x36e44738451075e 0x308c4b247258372) (w 0xf343aa89cf0e6a 0xf3c1ed84b508ba 0x269449884ff09fa 0x1ebc1d7890f0712)))) (q (q (q (w 0x52c35f8db911ce 0xebc48780830f8e 0x10cc26982ec8e7b 0x116c4c8857d07e2) (w 0x25dc3a9877308ba 0x33a4041873d0dee 0x78c49f87e917a6 0x23ec4a481f303de)) (q (w 0xebc487867d0ce2 0x6e46dc88e70252 0x1cf61cd863489a7 0x1c243b4cdb911ce) (w 0x4ec53184d30e13 0x1c9418f8339026e 0x11441c48b0f0372 0x35b422e413b9132))) (q (q (w 0x151c38c814c89a7 0x1b4c00a414d8646 0xdc436e87530ee6 0x1a344e586f712ee) (w 0xa9a00ac083056a 0x3bc141873f00b2 0x3021b8c19b0346 0x39409e873f011a)) (q (w 0x6641e2877c827b 0xdc429b85270afa 0xad43f4806d027a 0x16d462f8b990552) (w 0x11d409d87690d26 0x243c6dc88e7000a 0xd04531831f075e 0xe24605895d08a2))))))) (q (q (q (q (q (q (w 0x199c6cd8ce908a2 0x2fa433386970d3a 0x1ebc34e84fd09fe 0x1a5a09ec4510712) (w 0x4f419c81450626 0x257209ec13b08a2 0x11444be83a91232 0xc4e1d7890f0712)) (q (w 0x20ac498806b0f65 0xdc629b85470a7a 0x20ac467806b02d9 0xc4c1ae837306ca) (w 0xd0409a8a6306e2 0x239c228831f0672 0x46439f813b1b72 0x1ae3d7813d023e))) (q (q (w 0x520b6c3650d7d 0x1a418987e90646 0x25240ce81990a6e 0x40409d812910ee) (w 0x18644ae800502da 0x243c6cd8ce90712 0x46439f806b075e 0x36e4473813d023e)) (q (w 0x66a00ac4510f5e 0x1045fe837180d2 0x5418886990b82 0xe6c467818b1262) (w 0x47c08c873f0202 0x25740028475027a 0x366c67483890c32 0xbbc11383af121e)))) (q (q (q (w 0x1ac09d8cf301f2 0x24c200ac4510f5e 0x52c0b78beb0a7a 0x4046cd8ce9002a) (w 0x4f408f81190e7e 0x1ac30c895d08ea 0x243c22883890f5e 0xab45704015875e)) (q (w 0x33740a687770bea 0x23ec4a485470626 0xebc487847510ee 0x1dd45038d30829b) (w 0x2574002816d19ba 0xebc48783890c32 0x11446dc88e700d6 0xae415e8a628627))) (q (q (w 0x2340cd81330182 0xad44e543c580d2 0x5bc1e287e90106 0xc4c29b853d1262) (w 0x5b40a6882b002a 0x1ac30c895d000a 0x40408c811f0e7e 0xebc4878389027a)) (q (w 0x36e447384510f5e 0x566cd8ce90276 0x30b46138ca30c69 0x5449f85890b16) (w 0x114434e8d9b19d2 0x5609d8db911ce 0x73c2ac873d0469 0x2c3c6dc88e71772))))) (q (q (q (q (w 0x17042d8801512ca 0xf6c5e48ce908a2 0x1c22035c7af0712 0x544b2806b175e) (w 0x141c35a406b9132 0x198453183cd0c1a 0xe242288b2d0cc6 0xe3c1bf86348277)) (q (w 0x1ad4357831114c6 0x1ac6dc88e7027b 0x544b28389161e 0x183440f414d88a2) (w 0x298c035813b029a 0x544b28b0f0e16 0x4f209dc4510712 0x4ec5de85990c06))) (q (q (w 0x298c0358db911ce 0x544b28b0f0e16 0x5622887af0712 0x212c035c39f1131) (w 0x17e44154015802a 0x7240df893f0fd2 0x540358ce9039a 0x158200acdb911ce)) (q (w 0x25d422e406b8a9e 0x2cb4672875309be 0x1e4346895d0dee 0x7dc23787e90106) (w 0xe2403585890b0a 0xc9408383af121e 0x114400a880b038a 0x202c0e2873d0f5e)))) (q (q (q (w 0x333209dc899002a 0xe4c05c80b301c2 0x8bc1cd82a70c6a 0x16641a185ff0bb6) (w 0x374c330866509be 0xf34596861909c6 0xb0c5ce862f0892 0x1ebc22885bb051a)) (q (w 0x5440581c50746 0x2ce1c48ce9000a 0x1b1401880f50259 0x14443a186d71882) (w 0x264404280870a1a 0x25dc37189d5137e 0x41c395872f0e66 0xacc23a81c5064a))) (q (q (w 0x143428887428173 0xbf40688a6481c3 0x26fc0978085010e 0x15fc3be86fb0dca) (w 0x1afa097c10715da 0x536620813d86be 0xd0c39b823b1849 0xc3c21d850d0a22)) (q (w 0x1a4c30e8cdd1322 0x16d452489d50d36 0xeb45cc87310e66 0x5b623a81c50746) (w 0x2e4070814d1aa5 0x24fc0b6800510ee 0x5440583250276 0x114433883af121e)))))) (q (q (q (q (q (w 0x2e64a488fb0cf6 0x29245d48435160d 0x11d43b98777143a 0x10ec3a78ba8829b) (w 0x16e40a68cdd0866 0x53623a87490f16 0x3104002813d1aa5 0x19f40e282b3029a)) (q (w 0x24fc4ae816d10ee 0x5440583250276 0x114433883af121e 0x4f64a488fb0cf6) (w 0x1b1401880d10259 0x26fc0d48085010e 0x1cac39789770dc6 0x2e40a686d7027a))) (q (q (w 0x41c33e88770a22 0x24fc0b682b3038a 0x5440583250276 0x114433883af121e) (w 0x25744a488fb0cf6 0x1df439a8d528063 0xacc018857f025e 0x257423a816d055a)) (q (w 0x23ec4a480a90166 0x19c4228867b10ee 0x71419283af121e 0x4ec49f80151016) (w 0xc3c1a1403199d2 0x2cb430c82890167 0x1bdc3a9845d079e 0x20c03c868d12ba)))) (q (q (q (w 0x1401887e917a6 0xc940e2813b127e 0x243c1c484510746 0x202c6748107075e) (w 0x566cd856d002a 0xc64d289791845 0x1d6200ac0151169 0x15f205cc4cf09d6)) (q (w 0x172a068c4710a76 0x5440d5412d991a 0x4ee08186c4825f 0x2ba209ec6611659) (w 0x16720a6c35b0516 0x158c2c4416d8486 0x1a40b2819a845f 0x90e19283a88477))) (q (q (w 0x1fea17eca1f08b9 0x316423643138386 0x8361068ac6875f 0x148a1e2ca210a39) (w 0x54c1bb44338816 0xc2c359437782be 0x30f221ac6630d2e 0x9a42f480b70532)) (q (w 0x8a43094299883e 0x1a6a1dbc343076e 0xa7c002443b9312 0x179c14b8b9c853f) (w 0xca214bc5990b2e 0x7dc2c443298662 0x19a434943318ac6 0x276c69f4451965a))))) (q (q (q (q (w 0x13ae2dd89ba899f 0x18ba283c6611631 0x182461a45278b8a 0x15862e38b0c8a8f) (w 0x288c5a68c390b31 0x28c44d2456d8b8e 0x11bc22d459d82be 0x1bdc29b87530b0a)) (q (w 0x36620781ab01b2 0x18245ce82bb1111 0x2cb4331856d10c2 0x181c58983cc8bb7) (w 0xe040a6835b1a4a 0x4f42b686630bb6 0x19cc6a3435b965a 0x18244c48663194e))) (q (q (w 0x288c314869b0d26 0x28643398ca68bb7 0x17d669287811a8e 0x184e2ed85c70c12) (w 0x16942ed85c70be9 0x18b22fac6130c5a 0x12bc28f46138b4a 0x199e2a886b28c6b)) (q (w 0x16dc5d789f50b01 0xc2c3338389007a 0x17d4331870b0d2e 0xd6c2ed85c50b8e) (w 0x2c7433988e68b03 0xddc2be88bb0ee6 0x236c40c88dd06fe 0x1a7441c8cab11c2)))) (q (q (q (w 0x24fa1bbc35d1366 0x208c46281e90ce6 0x15f41bd89271272 0xea4395873313aa) (w 0x19841ae89b306ee 0x122c23783811636 0x1604249848f090a 0x1aa4349437786b6)) (q (w 0x27641d4437b8c42 0xddc1c78cab1616 0x26cc1bd835d08de 0xdde2c0848f0926) (w 0xddc18f88630701 0x141c1c043778b02 0x33121bdc48b0162 0xdea283ca230c42))) (q (q (w 0xe021bbc58106ee 0xdde2c0837719d6 0xdee331830b0d2d 0xddc1bd85070711) (w 0x15aa1bbc58106b6 0x16041bb853702b6 0x2c62fd80b082b7 0x2d9a1bbcd9b02b5)) (q (w 0xd221bdc5e1087e 0x15f21adc35b06ee 0x7141da43778a6e 0x26ec1fe85ac876b) (w 0x13c627881a88a0f 0x7a2b5c4930c59 0x97e12f88d9072a 0x276c2c0cc270b11))))))))) (q (q (q (q (q (q (q (q (w 0x63401281428b5b 0x16de01a80cb0192 0x22c22edc0f70335 0x1a4a2fac91d0cfa) (w 0x328c00f46218b4e 0xcde19b86948d53 0x2ce34980b30d35 0x11a4235841518cd)) (q (w 0x11fc2be44159342 0x126424e89f48d2b 0x1b5e23a857e8d7f 0x1b7611486631991) (w 0x11aa2d6c1f30b59 0xd642984027804e 0x373445043598c82 0x1b8e54d85888c83))) (q (q (w 0x140e28185050e85 0x2a6a282cbb11141 0xac419646e58936 0xcb61d583a90556) (w 0x1c262968ce30a61 0x28743468d6d08bd 0x4fc01f472592ee 0x11ac12380b5003a)) (q (w 0x162c34d84090b62 0x1e6a00ec5c107b2 0x2d8c46e403f837e 0x4fe4f387b8816b) (w 0x3102123c6730029 0x1774136440986be 0x9b61538063050a 0xa1635a82830bc5)))) (q (q (q (w 0x57c5688b2717d5 0x11ac62f826c8e5f 0x26c6a5856b08d2 0x17a2136c4930586) (w 0x1c1a2b5c42304ce 0x7bc670470781ce 0x1cf620f89728e6f 0x14d239fc1e70b11)) (q (w 0x1f1a3a4c53314de 0x20123a7c2b512fe 0x1d664228939038e 0x200c42181c50169) (w 0x19d400a40b596e6 0x1dfe4ef817e8ed3 0x210a3c2c4df0995 0x345c49e478b8ec6))) (q (q (w 0x3044d945158a2a 0x265c5f5478d8372 0x13b422e4793908a 0x54c2788b9a89db) (w 0x11ca278c9e112ee 0x281c35284f10342 0x15043b4872b0e5a 0x17dc1b9864f165a)) (q (w 0x281c4268839108a 0x19e4395872d09e2 0x1bf20d0c5410cde 0x168432a87ab10aa) (w 0x2fe4352827f09b6 0x1eec0c481870bee 0x336c0a984f10dd2 0x150433786750cfa))))) (q (q (q (q (w 0x2b7c1b983ab047e 0x62633e81a11142 0x227a0d0c53d06f9 0x30a213fcca30cfa) (w 0x215a26dc693198e 0x11aa278c025013e 0x2bc22d0c46d087e 0x18ec256413f827e)) (q (w 0x2884503834d1a1a 0x26940af86f30e3e 0x26e439645f78a7a 0x13262aa84c88c77) (w 0x199a2aac23317c9 0x31a232ac3c90cc2 0xa42333c3c9096a 0xcec1dc46799b26))) (q (q (w 0x6f43eb46e98596 0x7560ea88191072 0xd6a37ec6570c89 0x122400e433d867a) (w 0x7ee0fd86e8803b 0x8ea1adc3cb0ca5 0x28d46d541e583ca 0x194e51a8db48477)) (q (w 0x31f2374c3c91b4d 0x72c366476981d6 0x1e6e1e487da8d9b 0x13f2104c2090dbd) (w 0x7bc2db40f181e2 0x1b7e04187248b6f 0x3c203cc1c900f1 0x123c2eb40f181d2)))) (q (q (q (w 0xcec19a800a8baf 0x25cc59784688e4b 0x1ebe31f84f88f57 0x14aa3d8c1f90b11) (w 0x17b46004385870a 0x2caa3d9c4750a57 0x11544938d4302be 0x17bc32447c18fc2)) (q (w 0xc9e32c83268f97 0xeaa3c0c1970f01 0x12ac28f463b8c76 0xd9416a89a68fb7) (w 0x18b4526862885ab 0x18a664c85fd06f6 0x6040be80550345 0x5f64d7819c80ab))) (q (q (w 0x20f4481815f117d 0x1fa60af8d1e8347 0x193226ac4d50fc5 0x9aa078c4c301e2) (w 0x29e40c048039ab6 0x130c174864c900f 0x204602c81809017 0x241449d87c11189)) (q (w 0x19ec41a47c19086 0x142449a4819908a 0x6e40cf82908a13 0x99613288e8903b) (w 0x129240fc6291709 0x18bc303835107fa 0xa3c5a248218c56 0xc646114823807a)))))) (q (q (q (q (q (w 0x2eac20785d2904f 0x244a2e9cab313f2 0x464079482b8a7a 0x205c1b988d281e7) (w 0x197c629484b946e 0x15602a819c90bb 0x13e2415c82b1205 0xd4c35948619b76)) (q (w 0x13e41fe83cd0cba 0x1aac2f448738b0a 0xd041d246ab8bc2 0x149432248758e16) (w 0x239423a88d68a4b 0x220e2128be090ef 0x172c076822705d5 0x12ec27186990c92))) (q (q (w 0x2ff42c983cd0e92 0x13f2076c41f16fa 0x18c25f8a931b12 0x111c44b85e71652) (w 0x2df42c980ed089a 0x245443a40ed883e 0x23323a4c75b1422 0x17f4203475b88ea)) (q (w 0x21d632d8ca4880f 0x31c407382150c99 0x2c9421284fd0a62 0x1aaa444cd7d097e) (w 0x9ec360488d90ea 0xea411f86a517f2 0x22242ca427b8756 0xd3416b8c77112f)))) (q (q (q (w 0x226625f85310296 0x10940748d2d0425 0xd340a58a930f4e 0x1914324859505ae) (w 0x226429b86a30c9e 0x84e503871f097e 0x82244cc3651b91 0xd341a5804f04e2)) (q (w 0x26dc0018208809f 0xbe61fa82f88007 0xf5c1c08da51121 0x24c01a8a5c8697) (w 0x1a9453b834e87eb 0x227605280048d4b 0x50a2afc2df0abd 0x42186c147061a))) (q (q (w 0x2e2c40b40118496 0x22d66a288c302a6 0x27d2467c6091505 0x195c12848d98b82) (w 0x239e02e845291bf 0x1f4a3a7c1c90e9d 0x22a247dc8a10392 0x6fc41447ff8ffe)) (q (w 0xe9c30e49079092 0x11ac02e8db0874f 0x25b2486c99d13e6 0x11ac23489df07ae) (w 0x96e22a833d04b6 0xea42be82f90af5 0x1bac39587730756 0xbe61b186f312ee))))) (q (q (q (q (w 0x3062487ca930091 0x180c14249158c66 0x2e742248ae8850b 0xf341c08526922f) (w 0x19241e186968a4f 0xe0458886590976 0xe921e1c41f0916 0xf450888df0616)) (q (w 0x24662c98d9e8917 0xed2033c43d00cd 0x21f4024443d82be 0x18a65e7862890fb) (w 0x1248ec9c90d2d 0x27c00242a38546 0x24c624e8a9a9257 0x122a49dc09b0009))) (q (q (w 0x2e9c5c2448b9046 0x92c6a3493f8bf6 0x32ec52185ff128f 0xf2456083c7192a) (w 0x1714349865b0d36 0x23ec41a49499832 0x1f5c2d6831291f7 0x7242d687c88627)) (q (w 0x1faa189c313038a 0x285447d81c90ce2 0x253e2118c4a929b 0x14b24abcdb107c2) (w 0x12fc2528c6f088e 0x46c0db44a59a9e 0x2ff44cc411b8122 0xf2468384bb19fa)))) (q (q (q (w 0x258e0af852292bb 0xf324b2cc930b11 0x1396699869709ca 0x25ae61189791301) (w 0x7a4b8c02514d5 0xaa436a49758c16 0x67a36ac3ad0752 0x1ce0398293089a)) (q (w 0x12149cc4b0009 0x18c2f3456b8ad6 0x39c54340638846 0x2afc2c5497981d6) (w 0x25f614881d50372 0x205224ec49d0dc5 0x89c55346e38cfa 0x262652f8c2292ff))) (q (q (w 0x1c6c33581050665 0x87436989b70d86 0x182a199c0d505e2 0x1a8408a85eb173a) (w 0x1b8417d8c43116e 0x1ae435e86c1065a 0x228c42a88ad06ca 0xbee15582b10552)) (q (w 0x322c11b8bef12a5 0xbec087801f1712 0xa9c452872b0f76 0x1ec041807f132a) (w 0x95c1998ad3069a 0x1a742e7834704a6 0x21544568365000a 0xac415481011146))))))) (q (q (q (q (q (q (w 0x193c25642ab8556 0x31ec34b88ab1bea 0x16541c489530b5a 0x1fdc0c28c8b102a) (w 0x43c08180cf003e 0x1fc05582fb019a 0x1f1c0d588a500fa 0x1bb437c872b0f76)) (q (w 0xaac1a78723132a 0x4041b285cf068e 0x19d408a40ab863e 0xcbc38886e105c6) (w 0xbc419986c30d7a 0x6ac1a6807f01aa 0x95c12a8977132a 0x2ac1d58c130e56))) (q (q (w 0x228c42a88ad06ca 0xaec15f829c8157 0xbd435085eb0c56 0x182c17185bb05de) (w 0x11a208ac675135a 0xe042558df50866 0xe24419864d18ee 0x45400f8c8b0b2a)) (q (w 0x1a0c389411585ae 0x18e426c82b50c36 0x22cc2f68a890d42 0x3543618711022a) (w 0x229403d807d00fe 0x29243e381ab069a 0x25dc4ca89e1140e 0xd1c395872d0e62)))) (q (q (q (w 0x21541b280050b9e 0x22ca03ec1011146 0x30ac1d482b50156 0x121a03ec36500fa) (w 0x2ae3198a710c32 0x148c32785d10d41 0x249463d8df50c8e 0x2ac00a86190b2a)) (q (w 0xa9a08ac5cf063e 0x8ec42b8233173e 0x14dc29188a9097e 0x1a1c35086a30ba2) (w 0x45445b89b112a6 0x5417180cd01b6 0x1b04459870f0156 0xaa415882b5063e))) (q (q (w 0x94c12a82d705e2 0xd3c1a68c2b0752 0x1c7c5108a070e56 0x1f40d486f312ee) (w 0x173c1a388ad10aa 0x6a203ec365000a 0xd9403e804b029e 0x2a84050864880fb)) (q (w 0x59404581b68143 0x31fc27b8c748157 0x19c46cd884c822b 0x114432c8dc6829f) (w 0x12fc3d381b31546 0xff43d78bba8367 0xf346048a43079a 0x245c5588b2d1446))))) (q (q (q (q (w 0x349464742ab8b76 0xb1c1d042b19a4e 0x35d412582b10576 0x19f435482ab0c32) (w 0x366c1a38677002a 0x188c5e183cc858f 0x363432f8a03180a 0xafc14d87811a3a)) (q (w 0xe1468e42e398ba 0x317417183a1059a 0x16c45ef887c859b 0xbd622686230b22) (w 0x1f7455981e90e55 0xd741c685510756 0x197c17a86b10322 0xaec14d894d1a3a))) (q (q (w 0x23a41d082c3057e 0x1aa416685371b72 0x366c42683470cfa 0x19dc00a85930552) (w 0x2fea0c8c671058e 0x25a4551853107b6 0x57c4168ab3097e 0x72403e814b02a2)) (q (w 0xb0c16087eb11d2 0x366c426867d0d52 0x19dc00a859312b2 0xb1c0c88afb0ce2) (w 0x162450b4191800a 0x9a0f4c1b90396 0xf844428c830c4e 0x12c1b28afa804f)))) (q (q (q (w 0x244402487c705c6 0x724559815f004e 0x1fac68e88e918f2 0xb0c15f82bb0582) (w 0x19f43548191000a 0xb1c4268677002a 0x12a013cd9b0ce2 0xc644c4419186ca)) (q (w 0xd940c889810636 0x57c1cb88e9059b 0x366c338884d1566 0x992171c2c715f6) (w 0x19c40dc8589072e 0xd7402587c685eb 0x181c51586b50fd6 0x1d1c1cb83cd11d2))) (q (q (w 0x19dc00a82f505c6 0x19f43548bbb004e 0xb1c4268ab302be 0x24440028d9b0ce2) (w 0x2e22025c671058e 0xb8e6418c890056 0x123c080818b142d 0x21342358c8b08de)) (q (w 0xf8433882c71b36 0x2acc152867d0d52 0xbee6cd82c705ea 0xa94196c5a10799) (w 0xb8c17d8afb0e8e 0x5402583e11906 0x1aa45dd82c70cee 0x367c298404b8cfa)))))) (q (q (q (q (q (w 0x1aa402584bf18f6 0xd1c33b80150cfa 0x14c407387a68097 0x34b43a042e3897e) (w 0x1aa425f823b05c6 0x542c986710cfa 0x1db435442e38cee 0x7a459542fb8cfa)) (q (w 0x1acc0748aa083d3 0x1d9424f865d1b1a 0x285c27c84fd079e 0x7a43f583510942) (w 0xd1c33e86a908de 0x2444207884d02be 0x542c9895905f6 0xb8c55986710cee))) (q (q (w 0x7a61638d9b0096 0x12199c0270c5d 0x2acc4c082f585ea 0xb1c426804b05c6) (w 0x174a1c2cd9b0ce2 0xe14379878f16ea 0xccc2d385010202 0x19f435482fb03d2)) (q (w 0x19dc00a85930b1e 0xb1c013804b05c6 0xb1c6cd82f483d3 0x174c1a88b7485eb) (w 0x1dac04187910fd6 0x115420787e90b3a 0x164c4ac858f109a 0x12c1718ab30ce2)))) (q (q (q (w 0x12ac1638d9b004e 0x19f435481e9096e 0xbee17a8677002a 0x11ac205807b0b39) (w 0x24441f0838117e2 0x12ac25b82f505f6 0x12c1718ab303d2 0x19dc00a867d0d52)) (q (w 0x19c41638d9b109a 0x7a61f0890c8097 0x2af41c042e38092 0x18ba17ac04905c6) (w 0xd1c4b487170b4e 0x12c17a84bf004e 0x19dc00a867d0d52 0x1f740a88bea85f7))) (q (q (w 0x13f45fe8a170202 0xbec2378d4f0dca 0x12fc29b8d9b109a 0x19c4163804b05ea) (w 0x19dc00a867d0d52 0x285c0e087dc85f7 0x1aa46a786e517fa 0xcce33b80150cfa)) (q (w 0x20b43f5843917f9 0x162c50b81c10396 0xbd417d81b90666 0xb1c42680270096) (w 0x19f435486711b36 0x3192013c677002a 0x7040e98845175a 0x12e33e86a90cf6))))) (q (q (q (q (w 0x18bc39d828b0021 0x1c5c2ca8883192a 0x3034349830f1a5a 0x4625f8bfd0b8a) (w 0x74e54d854d1291 0xf1c1e48bc50ae5 0x6d402c817a858f 0x2cdc1348a8712f2)) (q (w 0x1c5c2ca81d3058e 0xd1c00884bf0f4e 0x1aa401389530cf6 0x4633b80150cfa) (w 0x1c5c59b83c30b29 0x1aa425f80111a9e 0xd1c33b80150cfa 0x1a5a008c02712a6))) (q (q (w 0xe0432c81d38f96 0x101c140426989fa 0x196c1e686b70f2a 0x192a140c1d30cb2) (w 0x1ada163c6970bde 0x196c1e68d470b4a 0x2b8c2e382c70cb2 0xcf41eb82810b2a)) (q (w 0x9a422a84f909fa 0x254c33d80110092 0x19dc00a8347004e 0x11a2134c67d0d52) (w 0xd2c4d482819256 0x12dc1c0899d0e76 0x4402482690986 0x19dc00a867d0d52)))) (q (q (q (w 0xa02008c0270cf6 0x13f2134c4850832 0xa0625b865903a6 0x108c44882fb879a) (w 0x196416384fc8667 0x165442882c7896e 0x1aa4134833d0666 0xd1c33b80150cfa)) (q (w 0x9a622a802712a6 0xf344ce888f0e75 0x9aa199c2810702 0x17f42c6862d1af6) (w 0x9ae2428795082e 0x121459480f10e75 0x19ec199826b0b2a 0x19f4354834704d2))) (q (q (w 0x9c4a98677002a 0x351c32d891c81e3 0x110c2e3862d0b4a 0xf2c5cb80f105a2) (w 0x16540088485078e 0x9a433d833304d6 0x19f4354834712a6 0x3c60138677002a)) (q (w 0x1a6c317865b128d 0x10ea134c66908a2 0x14443d642d18b8e 0x1ccc4ea857b0a1a) (w 0x38345da842f14b2 0xce41b283cd18ca 0x1a5c47085c5063e 0xbbc32d8a6d0d26)))))))) (q (q (q (q (q (q (w 0x37d429e82d11a8e 0x19c413484bf096e 0x161449c80f111ea 0x122c4aa867d0d52) (w 0x254c0088677002a 0x3832134c0270cf6 0xa439d42ef8732 0x1f8c41284310156)) (q (w 0xe6447081e103b2 0x19ec6e182ef023a 0x19dc00a867d0d52 0x7d43f141d98372) (w 0x7040e5833f104a 0x76442287591b2a 0x254c00885851272 0x766134867b004e))) (q (q (w 0x308433484b70639 0x1aa44a98677002a 0xc6c6c3431d8cfa 0x209452380e30322) (w 0x21bc4a288f5068e 0x3662199c67b108a 0x1f8c03d82c900da 0x24240c887c70356)) (q (w 0xc744708333108a 0x208c4aa81d901e2 0x24e433b801504d2 0x19ec4a980110b0a) (w 0x35e46fa42c9804e 0x2114164814b02be 0x5433e86a90cf6 0xb2600880270cee)))) (q (q (q (w 0x22640db80291b5d 0x13fc0a58d7103c6 0x11c61141e3823a 0x147c3b787350d9e) (w 0x12ac6fa853d03c6 0xb2408e8bad0f4e 0x3c418e88e106ca 0x19f435485851272)) (q (w 0x44134882312aa 0x19ec33b801512a6 0x2962023c1d9004e 0xd9419283431726) (w 0x255411282290746 0x254c00882691046 0x76433d8677002a 0x78e013804718ca))) (q (q (w 0x78c164c39911c1 0x25542c289390a7a 0x254c00882691046 0x9c33d8677002a) (w 0x12fc44b871683c7 0x19dc00a867d0d52 0xc760088027068e 0x9c18e81e31be9)) (q (w 0xdac205858c83c7 0x21140838d4115a2 0xc746fa853d03c6 0x25540ec804718ca) (w 0x161449c82691046 0x444a98677002a 0x19ec01380f11212 0x2b0424d8dce808f))))) (q (q (q (q (w 0x78e1e48dce83b3 0x1b3429e848b1235 0x24e4484801102be 0x78c1a884d503b2) (w 0x19dc00a895301e2 0x19ec023867d0d52 0x375459b4011804e 0xc760f082c884d3)) (q (w 0x19ec0088d9b1089 0xd941214011804e 0x90e3be87350592 0xd4400884a51be9) (w 0x3c402381d903c6 0x5433e86a9004e 0x102c58140118cee 0x5ac3ac890f19ba))) (q (q (w 0x220c39d8dc30232 0x14dc1e38a230ae6 0x222459b8669079e 0x16543d389691a5a) (w 0xd1c484871708ea 0x12fc4a9801109a2 0x19dc00a867d0d52 0x1cea013c67b1272)) (q (w 0x2a1c4bc84471532 0x5c42ca83cd1332 0x12fc3d38d2d0e2e 0x1aa41a38027008f) (w 0x19ec33b80150cfa 0x17bc0768998804f 0x1d743d386490b2a 0xf2432c89df03c6)))) (q (q (q (w 0x254c0088347004e 0x5433e86a9097e 0x7b46c340278cee 0x341410988e10de6) (w 0x153c0dc88250b92 0x22242c5831f0a6e 0x16541348c0d12aa 0xf34080864f0cae)) (q (w 0x13f40e98717008e 0x12fc0138b430dd2 0x19dc00a867d0d52 0x19ec4a98011068e) (w 0x17242a08b76804f 0x2112023c347104a 0x1ec439f88e100f2 0x404349864f008e))) (q (q (w 0x34cc4de8403063e 0x24246fa801109a2 0x9a4255848b12aa 0x1242c28ccf09aa) (w 0x544a981e3004e 0x19ec33e86a90cee 0x31941b2843c80f3 0x79c0f988e1108a)) (q (w 0x2adc32780470f62 0x162413484ab00f2 0x25546fa80110b0a 0x1aa401380490916) (w 0x254c33b80150cfa 0x2ac4e940798cf6 0x38343f1811d073e 0x337420581b903c2)))))) (q (w 0xdac4f089d50a3a 0x1a8c5b487bb0f86 0x1aa433d88e106ca 0x4426883470cfa) (w 0x3b60138df50a7a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312457168329756901889176383086632),(2,174),(5,98967590600839),(7,98967590600843),(8,16173719607),(9,657604719695413264),(10,1982578),(12,1094504467595583690),(13,127242025229758921382625287),(14,1121523315909451977),(15,14362820694),(16,1085494517749588166),(19,126458534518839),(20,14429577351),(24,309512515282083774287235506190),(25,1139543212648267957),(27,7416311777694326096007),(30,1139547611231649980),(31,11806208973589243486237),(35,569499570790448389056774160443),(36,1094496220117393614),(37,8486448083158146752541),(38,117570471193471488694116358),(39,6368939089060312379133258705018920),(40,117570471175457090184601610),(42,4462669911486872350414054800654482),(49,1062978718636040331),(51,9887873682463994781706),(53,8929264586899236511901),(56,76472122120488911333630093),(57,507612242114560930430376452250),(58,544755278406032920444406988938),(59,515044717463179285298995609736),(60,1035951623178248247),(62,309517350985362219609727647761),(64,15436562490),(68,193138594659002634868287946758),(74,968388282986668167),(76,136904768495777),(78,1058459725644046478),(80,74962366929137810728763538),(82,932341339932188702),(85,5903674262249538723979),(86,111225787599529900205940815),(87,1441249191900184608),(88,9335137998013873062076),(89,1121523863450353816),(90,1008911880251703329),(92,34458075608697675058839570),(104,12986944727088460570656),(108,557105359801759038414996586510),(110,127242468005662085500534803),(112,123314123386405014953541657),(113,2535548817783202240660741470543901),(118,2564893344995415380363495604842339781117960247),(121,64987511238522682488291475),(127,64078972100324597892792456),(132,117657944973335),(133,117658348617751),(138,4929197530297747504649627273150598),(141,5903674260600472608903),(150,8855486620552029077654),(151,10551803340134145040398),(152,1531958),(156,11807033183448947097632),(157,1012654900665982928595003195398),(158,1139547611097522389),(159,37781108803955435071840278),(166,1121528813870252205),(167,16643448862),(173,76473745654655325192831054),(176,106394327000142494650777632),(177,716158662817660982),(180,707150362641645626),(182,297137347494716231541116469282),(184,1094495120404373705),(190,5111711971772808855189187672096916),(191,123709286916303),(193,9298240005718076661856),(196,58034269075629479643316253),(197,309514329630138465305336471574),(200,86745039536134485736423450),(203,139102986346675),(208,37782510941182860168790047),(209,8043708259925788049435),(217,616567590700032061075007062175),(231,118210990121095),(234,864778000343892001),(235,1008893188419747873),(241,1094501167718375630),(242,8117283551094550700171),(244,127008023118031),(250,869295894763380881),(253,869298093518168209),(260,32040223802813787805122570),(261,2028404386284037923462673126735878),(262,309519165923793816569373777949),(263,91819019944070),(264,94018043199622),(266,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(277,194621209362531),(278,111234457600773039487164461),(279,139103321718941),(282,95668787273862),(283,126455112851590),(284,126455515504774),(285,1053963273782313099),(286,1139543212648169648),(289,7160260090566524409679371659640857),(291,1982567),(296,16712106153),(300,15827815375333176762400),(301,76473745627638126549262478),(303,14362001441),(304,116010960453811),(305,321263112565330333312722423503567937839244),(306,9150593972440189042721),(308,1035946125889773774),(309,8892389103253648261258),(310,1085481322133446801),(313,309519165923766794971609792538),(315,1032515439619671655611281924127),(316,1121528813467541680),(317,64475265903537215234865257122017591328),(319,712762),(320,1121529912308179130),(322,1139539913509404845),(324,1121523314097250473),(326,1085494517279613073),(328,1008911880251736097),(329,113813011087499),(331,75264561580639609352175791),(332,4766925871952262943298156806602913),(334,98967590600758),(335,1450127),(337,1400975),(341,9187573055923462791344),(344,9187564043223227007144),(355,9187573047676051824826),(356,126454508339264),(358,309512515282083773737479692314),(360,136905372598441),(362,601676641603635984366515249166),(369,8966158072847431033040),(370,1013423729169260689),(373,102266662445202),(374,2434136767347830231678982132613144),(375,1035915335670964257),(377,864778000343957537),(378,8966203114341464228055),(380,390660774542806199975480254115423709274138),(381,9187573041627999568058),(382,1589814654229069838),(383,1008893182312103969),(384,128150416794022560659816468),(387,129206173704365),(388,134702188298408),(390,815239503753166984),(393,72846082531392026856136735),(398,8486218402328748498961),(403,9187573050424696651975),(404,136352327991353),(406,954876933879414926),(408,139103321694353),(411,1121529913448865973),(414,139104932995150),(418,968389380619354264),(420,15436726350),(421,8892299034010014261387),(424,132505379938449),(426,12802603372845937917984),(428,9039999091788108751027),(429,9335147007963584798933),(437,15705358442),(439,1040455773166362759),(440,66496823744058005491163275),(443,1585388571379499040),(444,851283145185796150),(445,8707921672962785812686),(446,29319845736439718850330655),(448,132505379938511),(449,869298643206905910),(451,58337459990950886725853323),(453,3121505),(466,9335174031206992150696),(467,34156139261156903793131568),(471,8634058125027579117706),(474,2398346975798534291481),(475,2821383229397899311282636729155942239196946584),(481,75264598474127206478651599),(482,1878051628255952970),(488,16617114724944771795730637837180223498),(489,309519165813032273038830600224),(490,12027736550504451858438),(495,1139547611231772903),(506,435807790716356108556700885127),(507,623997044398305785206686482577),(516,1012669107979486760398422941730),(520,57491443542417847953778846112267059206),(521,13577312602188029632529),(522,8523382166934332252302),(531,7932820613957418115208),(538,139104932823221),(539,517249969260297448407461202620828797698114),(544,8486515705333017067720),(546,1121523866068074683),(551,16912449594),(569,8855491084563197567006),(573,8966099522201434030248),(574,111234162421339913628229664),(576,136904701452472),(577,1878069771875614780),(579,2031858),(581,139104933011676),(582,8855486620551492485288),(588,123709823328401),(590,1013430323420274833),(596,1121529913046376658),(598,14020088509750865256508),(601,12470512451469814947858),(612,9335142492817743012045),(615,139104395993248),(616,16108011632),(617,12323393359143632035854),(618,15436218384),(619,136905506840755),(621,75264598433589311468798109),(626,1121511219872071829),(629,75264524642109967228846280),(630,12322825909438941618190),(632,7637740259473471168566),(641,123314123386405015691821122),(642,3894532163067044434132054464266257),(643,8560329705974331482318),(644,9298212975317508284491),(645,118207903088787),(650,1080987069696835665),(658,623995533241026763870011367643),(659,9187564032779678744752),(661,309519165923789306921090285597),(675,1139543211641249949),(680,139103053766856),(682,1040455772226838663),(687,37783396492986988307603485),(688,136905372278937),(690,1117015865776390177),(691,9298023790048297885727),(693,129207784562827),(694,1139547611097522345),(695,7707909931336695836263705259753531),(699,616567590146571189319584022696),(700,64987437370481044064665735),(704,123708481208477),(714,15705358563),(715,16242229475),(716,16242262243),(717,1090000867430719627),(718,27506087995559712257204238),(719,307042076882487431396084695084),(720,113813212414094),(722,16174686381),(726,132506251927705),(727,9150666051479267508390),(731,62870636581025026764054663),(732,13282196222757367775272),(734,71335294236807155785498762),(740,8486340029207381065789),(746,123709756670152),(747,72846451650959024357851345),(749,66496823744058005826723980),(754,8670987641972487217325),(760,240188176272882659873069162527),(761,792729752825872427),(762,15705227370),(763,2535585955985303143781221217329166),(764,123705595469969),(770,1117024664621293736),(775,76171182140358783877128334),(776,11621863147636018077725),(777,132506990543021),(778,76171218979794943164678300),(780,136905372786872),(784,1121530463137849543),(788,8892389113699075989684),(792,10551785325185745502233),(794,12765664863547799822362),(795,4612203982417885093917),(797,40378910950389088109584995642031472666),(798,1121524415823773900),(800,111230030769548350676860982),(801,8265123235304366096417),(809,990912328639283339),(810,1139547609620979900),(819,1139531116678127770),(820,1049465171444646094),(828,626465367804920604102992543777),(831,14462787848422581518390),(838,10551893412126692392977),(839,1020099166546597742856454406176),(842,12987016787981905428497),(850,37782916774041237999403034),(852,1753174),(853,1058470170803470504),(854,9335137990317962666160),(860,14351864145614343323654),(861,8486466158039661658246),(862,14499438098204019736582),(863,139103321661585),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,1040455772629491847),(868,136905573703833),(869,3772884750793626197420324711481376),(870,3579082724898160984081),(871,3547451),(872,37782916774058281973399612),(873,14499591230488700059682),(874,792352958149339777467081490464),(875,12987016787981637378080),(876,3318029),(877,9298167906338033598497),(878,9335174029561348718773),(879,124829523330987212035842065),(881,10469695516),(883,136905506594969),(884,1121529913986040021),(885,3416349),(887,8855419053355559501905),(888,3023135),(892,3514655),(893,3547423),(894,1139547611231699154),(895,14499591248083033849922),(896,3187015),(897,3219811),(898,130306826453197),(899,120960977133715),(900,66499000698567076326113426),(901,139104932503705),(902,1040449725315276938),(906,1085466478256726161),(907,1094498968695095482),(908,1292586425543950368),(910,136904701386921),(911,3416379),(914,869296444452053127),(915,3350845),(916,711649014735487006),(919,4198949041531298524770264944992278),(922,3547457),(923,7416298266895443984529),(924,56825306493165181198278795),(925,1035908187906162790),(926,1058466322848489614),(928,1116972981198831736),(929,15052993570294320398402),(930,26296350451642499535708185),(932,5132066197314351256866747389124761),(933,1062978719373934731),(934,104576695564622343550132250),(935,34155069282443883503108113),(937,3481935),(939,9298140877039728304144),(940,8486511167094544711713),(941,8855274878243026100282),(942,1121529913046393045),(944,2892119),(945,9298140884736309698590),(946,264946977058590268120166260767),(947,11806749441829015871520),(948,70730278001249820706267283),(950,127008023134415),(952,118479157797546218477649944),(956,73450914556265487358607560),(957,11585118278274758623261),(959,76473745650164372164190415),(961,76171477315286115515269330),(962,1103514964244193426),(965,9298167939323516395550),(966,554655172533157426116802183201),(967,3416427),(969,39881505218988893578570703974904840214),(971,1040449725651320982),(972,1094495670428213395),(973,1035949424760234190),(977,1139544862318485724),(978,9003105606939157643476),(979,133605361377430),(981,1067469673812541582),(984,123709823656093),(985,309519165923789306371334471709),(986,34156139261156903793066016),(987,11585118263981107462170),(988,11585118260681968443421),(990,37783212016548400826384464),(991,11584848044704326213661),(992,38884462676264130927647717288361721888),(995,10551893412126692425745),(997,9003105598140916899991),(999,8486488679886492393677),(1000,1139543212648112304),(1005,1558361475721682970),(1006,16644276252),(1010,16912449600),(1012,104576031409769848825667615),(1017,684627416971264024),(1023,981886976972283931),(1025,6862999541770848927915),(1027,71032730812567764683939986),(1029,1094498968694907027),(1032,8043618172539877081231),(1033,127008023109779),(1036,15436333086),(1038,554663635604325655665584472097),(1039,76473450479738995181469876),(1040,626470506219332373586554446000),(1041,1139547611231649965),(1043,96718677547955176427749399),(1045,9298140911124588765262),(1048,133605831188693),(1049,1094498968695120058),(1055,66498483964537087903039633),(1061,1135009371148263485),(1064,76171514199766512648708300),(1065,24181431293125797785845777),(1067,80273610948662),(1069,837749804301860922),(1070,1139544311152943261),(1071,58034269170230913495998497),(1072,9335065932723656474831),(1073,139104932765880),(1074,15436873824),(1076,981864992377716826),(1078,1008886590141939808),(1080,133605831123122),(1081,5132051336593160201176961126981811),(1082,136905506963637),(1083,8855365002463449587776),(1084,24181431311140196295327758),(1087,1135006073687965820),(1089,8966176086146227085451),(1090,1044962122311327951),(1092,1094503916833038551),(1093,66196547657538609962229900),(1094,9187573052624592257192),(1095,1094492920844198035),(1097,995415928602190022),(1098,133605092409491),(1100,75264192123261402676158496),(1101,1044962120431968425),(1102,113809252540446),(1107,55617266144289887205113992),(1114,8043618172539943247899),(1120,1085494517749383337),(1127,9335137995814782705837),(1132,9335174025712856998109),(1135,139104933011625),(1139,71334740861516985543000203),(1149,864777999537848353),(1152,118477903405421912725274630),(1155,8855148809891133005857),(1157,8855491110951476633678),(1158,1040449725382910150),(1159,8966113033551817031834),(1162,1135044011469906035),(1163,1121528813870227632),(1164,1094503917570711699),(1165,16913318012),(1166,1121530463943147706),(1168,7859141725703172726920),(1169,16913186940),(1170,1884374),(1173,13892706443),(1176,1013431426891325585),(1181,13892722831),(1183,76473450479738995382894798),(1191,1058459725174530187),(1192,963853886832238615),(1193,2031846),(1195,8671010164368804798598),(1198,4929207431702367910972120286478471),(1201,12765556771658043711519),(1202,123708950970525),(1204,133605361377478),(1205,309512515282083774287235506198),(1206,1058462474557808840),(1207,12322934001327489499206),(1208,114363102060679),(1209,113813011112078),(1210,15436791994),(1211,3383583),(1212,1058466322848080019),(1213,1445673074652561430),(1214,7932964729695451136033),(1215,1080969475833340048),(1216,10551947470165694996502),(1217,6420237140058287759494),(1218,1589806406348177440),(1219,1058459725644292241),(1221,1292568830941724704),(1222,8264979067335235330075),(1223,1094503917638443206),(1224,12986944725439260139551),(1226,3383611),(1227,8855473062466563088465),(1229,74962367014719950362837190),(1230,118211460325511),(1231,1139531116342493384),(1232,116562259992721),(1233,954876934080757899),(1234,10551947470165694996494),(1235,86441775180659589822799886),(1236,121510196502728),(1237,116009685147786),(1238,2031703),(1240,2031830),(1241,1008911880251637793),(1242,1094477525801844870),(1243,282280554095039643588122443794),(1245,8560329705974331457736),(1246,118211527385238),(1248,118211795427475),(1249,2629947),(1250,309514328670813196232205615135),(1251,1139543212648366288),(1254,132506252337312),(1256,123708950970513),(1258,3514721),(1259,1945623766286172220),(1260,1445708812874547232),(1261,132506252288160),(1262,3121473),(1263,1139547611030405333),(1264,3383643),(1265,2892123),(1266,2842939),(1267,2580767),(1269,1134987379708313724),(1270,1058459725174284427),(1271,1013431426891784399),(1272,139103322103968),(1274,139103322218696),(1276,16644685902),(1277,14362869824),(1278,14362591262),(1279,5050916749743348250800121921994896),(1281,139104060407989),(1282,9150301215920327696438),(1283,3416445),(1284,136354475982944),(1285,14315123807345938333762),(1286,9335174030110903369933),(1288,139104933011640),(1290,16644571200),(1291,16644833376),(1292,1139547611231699122),(1293,1094504467595583658),(1294,3383631),(1296,3416411),(1297,139104933011688),(1298,8634058125577939419334),(1299,1080987619922919581),(1301,1139543210634641553),(1302,1085494517078286505),(1304,1292583126337929242),(1305,16644694215),(1311,113809252556943),(1312,76473745650166570851860680),(1314,132505111175335),(1316,3481969),(1317,3579078221848289452046),(1319,1135030266030686301),(1321,1080987070167130256),(1323,7084382987553988771984),(1324,37783211921949166198521888),(1325,7674750867052342616200),(1329,133052987965608),(1332,18136064199188363872485390),(1334,136905506693301),(1336,1884275),(1337,19647258443765338347929626),(1339,3121467),(1341,1058466322848465038),(1342,129207784038539),(1343,1139543212648317098),(1344,4612172457219889520669),(1346,132506252443855),(1347,1058466323049865370),(1348,14020088508102268911676),(1350,12885426206),(1351,118211393167510),(1352,8302003220902328230038),(1353,1094495120404332698),(1354,13577366650333239574576),(1355,1040449725315760270),(1357,123709890977992),(1358,7084252354570109820987),(1359,936862535503962271),(1360,103916332540050),(1361,120410617782426),(1362,128108205932745),(1364,116562259968199),(1366,1135044011537268948),(1367,1008923428546789520),(1368,1121529914053157077),(1369,16644784218),(1371,1121530463741853896),(1372,15101173963),(1375,8302003221998886633617),(1376,132506252378321),(1377,15101173920),(1378,139104060407869),(1380,1094498968963555482),(1381,1058466322915647686),(1382,8154384215269987958920),(1383,15680295474736128606282),(1384,27808651491856696322809878),(1386,127007620407462),(1387,1099011915513651410),(1388,1292566082363932698),(1389,76473561092630749182853276),(1390,8634067138824709456076),(1391,11806479192865420607517),(1393,9298244509318241820880),(1394,73752592532275843088703636),(1395,13356005721448725102666),(1396,1121528813870252208),(1397,10551974491763392094230),(1398,29319698112917294823981078),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1402,616566986089566315569118585039),(1403,12765709902292852490266),(1405,16913465468),(1407,1139539913509396685),(1408,34156139369260888915304480),(1409,1589814654229102662),(1410,29319698112943136233275424),(1411,13577312604388730871887),(1412,12987052816778052313120),(1415,136904701190297),(1417,1121523315976560841),(1421,9335174027361318961352),(1424,76171514199766513923891408),(1425,9003002017000365203609),(1426,14430126215),(1429,24181431311140196295327761),(1430,136905574195431),(1432,123709823811791),(1433,34155069322960886986653713),(1434,76171477315286115515252910),(1436,71032878391039350506381512),(1437,15906644173),(1438,130307229122760),(1439,1562802403186180128),(1440,10551929453568162258970),(1441,1094498419207758029),(1442,1139547611231781084),(1444,15348200029416728420384),(1445,1053911039865626678),(1446,136904701657257),(1447,1094503917571096746),(1449,16644522042),(1452,9298276039463033012434),(1453,8855148809893817745441),(1454,10588994112040552849437),(1455,29319845686895725909377038),(1458,1058466323049701515),(1459,8707921672962785788108),(1460,309519165923766794971811274812),(1461,1139544312227045589),(1462,129758144512075),(1463,309514329630138468605683433504),(1464,14020088505352482938909),(1468,4612208486017445355549),(1469,1292568831210225696),(1470,9298240006267967611082),(1471,76171292834334579537576138),(1472,76171182131347190535807180),(1473,14430027799),(1476,118211392749703),(1478,13577366650333239771216),(1479,986399382491603098),(1480,1058459725509378102),(1482,16711065657),(1484,34155991687204313848217632),(1486,1121528814205984944),(1488,14429085767),(1493,16644915306),(1494,118211594150041),(1495,139103053611165),(1496,309519165923712737481087778833),(1497,9335146994218279608473),(1499,1089990971021230278),(1500,1089998118048161993),(1502,1121523315976626377),(1503,127008023060630),(1507,16644964464),(1509,133605092925590),(1512,123615100291544634567647238),(1516,37783211944482009621430304),(1517,37783396411922745173442592),(1518,113808983597131),(1521,9335174031210750632136),(1522,127008761258150),(1523,73450951463264434129682638),(1524,127008022642823),(1525,29319845686869884500394006),(1526,777500098112323837167787278395),(1528,1085484072322023622),(1529,1089990971021205705),(1531,120960977158219),(1532,114859759342597481028821024),(1534,121510733349021),(1535,1121523315976298665),(1537,1044962122310992040),(1539,1040445877025063113),(1540,9187573052624927908041),(1541,9298280542513911357651),(1542,1121514518809747640),(1543,1085496717980852429),(1544,1121528814004502732),(1546,122407096840658888262115334),(1547,9298280542513911357661),(1548,1135044011537342665),(1549,940931153109499728499986358304),(1551,1139539913106604205),(1552,136904768495769),(1553,11806479192865622130720),(1555,123709890822301),(1556,123709018407069),(1557,11806479192865622065184),(1559,4564002723181297032928555589623839),(1560,1302582),(1563,1139539913106366621),(1565,1008893188151312417),(1567,15101239470),(1568,123616834470152191827386402),(1570,282280554205729115229634494482),(1571,1085473625149415478),(1572,73450582456301171074187318),(1573,932356186829086859),(1574,129206643695786),(1575,442398),(1576,120960977551507),(1578,4295409694),(1579,1044962122311000233),(1581,1589821252104241226),(1584,7674777865008324853814),(1585,869296444452053046),(1586,15436283928),(1589,38219199569457789008807764962986541190),(1590,118210788909194),(1591,8265082710607321956496),(1592,98416425255046),(1593,1080977166776803382),(1594,1094498968359354514),(1595,1094498968963571890),(1596,1094498968963571893),(1597,8966135553749580988562),(1599,1040455772025503878),(1601,1040455773166624934),(1602,986402131404865678),(1603,1040449725651321031),(1604,8523413693780991524998),(1605,127008023109782),(1606,128107534688406),(1607,1121528813870399654),(1608,123705796829329),(1609,1013431426086076573),(1610,1121528814205796553),(1612,129207784546474),(1613,9298140900131283918875),(1614,6678437513345541177480),(1615,1085496717980573866),(1616,14631485530),(1617,187),(1618,136905574211810),(1620,869293696008462390),(1622,8523413693231168536710),(1623,1094503917571063974),(1624,1094503917638443174),(1625,995415378779332754),(1629,1085495068646342832),(1630,12322906976431257542726),(1631,12322906976431257542670),(1632,8634062630277010899082),(1634,1139547611231781052),(1638,968389379210018962),(1639,123709286916241),(1640,8265069192108837552161),(1641,1049465722005807314),(1642,1085496717980590253),(1643,990912328102027403),(1644,8043618171438351753274),(1646,12987016787981905813536),(1647,1094498969366208720),(1650,132506252443860),(1651,10604142622),(1654,1139547610761887925),(1655,12765628834750780792858),(1656,940910601039015841510602686524),(1657,6789217058629136621704),(1659,1121530463943221479),(1661,1581110),(1663,716156463526002742),(1664,1044962122311098536),(1665,8892375602350840471697),(1666,37783211921949165929889821),(1670,12765561280206010277919),(1671,981899631557959818),(1672,15385147569556775731260),(1673,309519165923789313519502458912),(1676,981871590654828571),(1677,9298240006262598221958),(1682,124806650757288),(1683,98967590600871),(1685,1099011914909573335),(1686,133605361377415),(1687,1012654900665982928595003260938),(1691,1040418382992457758),(1692,1094495120404078731),(1693,10671554584),(1699,1035926881885814886),(1700,9187564043226314031272),(1701,1085495067438088337),(1702,1094502817254269082),(1703,1094495120404390089),(1705,11806208974138932191257),(1706,9187311814154826997899),(1707,8670987639219748421766),(1708,41875225666782005104206695762565955729),(1712,123315045737123898500644930),(1713,1058470171944280203),(1715,9297870667660967288857),(1716,1058466873409659027),(1717,1058466322915647623),(1718,14428987415),(1719,9187573052624927580329),(1720,8486484144393913065499),(1721,15101198369),(1722,1121529914053157045),(1723,123709823361177),(1725,71335294263840300300902575),(1726,1094495670428688586),(1733,100949475383920686996774982),(1734,1139544310817661106),(1735,56825306493165181198278796),(1738,8486367051903113371681),(1739,62871558931738411075223692),(1741,159),(1742,7084401006901038776476),(1748,8966131047950527881366),(1750,7859263322892843270280),(1755,8302021239699354034383),(1756,193),(1761,133605092483219),(1762,968389382095683719),(1763,8966158071747718054092),(1771,1414215499172503602),(1772,5111761487557965824537955056091168),(1773,1058470171273437386),(1777,5111761502069282085085689812615227),(1780,27808651527885493341773846),(1786,15436824666),(1790,8634085138376321482785),(1796,16174686353),(1798,1035933477612822561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc0fd81f51a8d 0x12b43ac8d9506ba 0x1f8c3b987bb19ba 0x57c68686cd13c2) (w 0x3c649c853d108a 0x3b4706863f1759 0x1a8c3e189d519ba 0x1aa433d88e106ca)) (q (w 0x134433b80150cfa 0x9c6fa853d0022 0x134407883990c9e 0x25544848df50022) (w 0x1aa401380490916 0x19ec03c89390cfa 0x19dc00a865b0c9e 0x90c66e40ed92a6))) (q (q (w 0x3f40f284d503ba 0x370c5d6873b18ca 0x78c484801109a2 0x37d403c89390a7a) (w 0x9c024848b12aa 0x2c944a9865b0cf6 0x19f435480ed0956 0x3652078c677002a)) (q (w 0x21140c587591842 0x13f4334810101e2 0x25546fa80ed0956 0x1aa401380490916) (w 0x254c33b80150cfa 0x134403c893908ea 0x3b633d89090022 0x12ac3e1804b04b1)))) (q (q (q (w 0x20942e480470d46 0x13441a3864f01da 0x24e429e89090022 0x122c4aa8df500f2) (w 0x19f435480270092 0x19ec4a98677002a 0xcfc1cc87588097 0x366c6ca40ed8d2e)) (q (w 0x1e449c804b01da 0x13a076c67b12a6 0x2fe454482b3062a 0x13441b28b6f0752) (w 0x14f433d89450022 0x2112027c0271bea 0x12ac68680f18732 0x13c47086930cd2))) (q (q (w 0x1cd436789e1140e 0x33743be87730eea 0x11d429e804b01da 0x122c4aa80791272) (w 0x24246fa801109a2 0x254c01380490cf6 0x19f43548677002a 0x191c2618aa08097)) (q (w 0x211203cc6570dfa 0x96c2558de9036a 0x165427c80ed8202 0x14dc1ff8c8d0806) (w 0x122c5118ab7123a 0x441a3867d0d52 0x12c0138df50cf6 0x254c33b80150cae))))) (q (q (q (q (w 0x1d240da875881fb 0x3234201859504b6 0x122c5118ab7123a 0x19f4354857501fa) (w 0x9c33d8011068e 0x19dc00a86570096 0x3b42ca40fd92a6 0x6e4547853710c2)) (q (w 0x27c455b848b123a 0x3f449c86e902fe 0x5433e86a90cae 0x254c00883470cee) (w 0x12c0138df50cf6 0x1cb4413898081db 0x36540af82770322 0x37d433b8015108a))) (q (q (w 0x25544708365004e 0x346a07ec67b01da 0x1654246899d0846 0x944349888f0806) (w 0x19f43548ab7123a 0x441a38677002a 0x6d6076804b12a6 0x3c40e9c1071301)) (q (w 0x3194318884481e3 0xcfc0f688251ae2 0x1bec61188e103f2 0xc7c34f87c50e6a) (w 0x162c34d85370372 0x255402580271662 0x1964327867b01da 0x19dc00a8953036a)))) (q (q (q (w 0xcfc0788c6483b3 0x37d44a98c2311c2 0x19ec0768955004e 0x2ac39d40f1863e) (w 0x7841f180470fc6 0x2eb447084ff0956 0x370c177833f023a 0x19dc00a867d0d52)) (q (w 0x12c0138df512a6 0x193c33d80ed12aa 0x1d62023c1b9036a 0x3c402380fd067e) (w 0x1bec39a89530d36 0x24e429e869f0f8a 0x193c0138df503b2 0x19ec0768955036a))) (q (q (w 0x2646ac8982808f 0x172447084db072e 0x94c534835d06ca 0x57c23485e700f6) (w 0x40407380df082e 0x370c27e83cd108a 0x267439d84c3111e 0x17ac2f6836b00c6)) (q (w 0xd1c33e86a9008e 0x9c6fa801109a2 0x19ec07689550096 0x544a981b50cb2) (w 0x8942de40478cee 0x223c1e685cb082e 0x18c1cb899d0e76 0x1aa42f585ed06d6)))))) (q (q (q (q (q (w 0x4426883470cfa 0x19ec07689550096 0x11c33b80150cb2 0x272078c1b512a6) (w 0x16541e681af00f6 0x13f438b8c0d0202 0x1bec4f08d0d0956 0x1ef43e287bb132e)) (q (w 0x3f40af80f10d3e 0xd1c33e86a9108a 0x193c025801109a2 0x16d433b80150cb2) (w 0x6d44a980470d22 0x25540138df50a7a 0x11e6cd867b01da 0x17246b882b50c75))) (q (q (w 0x79c17588e109aa 0xd1c6e181ed03d6 0x9c6fa801109a2 0x14dc32d80ed12aa) (w 0x6e402586591662 0x19ec02389390b16 0x19f435481b512a6 0x260204ec677002a)) (q (w 0xd940c88a590632 0x193c33d80ed12aa 0x9c6fa815f036a 0x1f1437d81d281fb) (w 0x3c40ff869f18ca 0x27442280fd11c2 0x2cc42c585370372 0x9c6fa80471272)))) (q (q (q (w 0x19ec07689550096 0x254c0da86590c9e 0x3432023c677002a 0x1dcc27e89e10956) (w 0x72c3c9857d0202 0x19f4354884502be 0x268426a846f0022 0x11c0bf89390a7a)) (q (w 0x544a981b50cb2 0x9c6fa804b0cee 0x27633d80ed12aa 0x1b3c503804f0591) (w 0x15f43be87750e6a 0x5fc49c853d08de 0x254c0da8659008e 0x37d40258677002a))) (q (q (w 0x19ec0768955004e 0x135404e831d013a 0x11c0bf89a11272 0x6d432c804b0cf6) (w 0x9e33b801512a6 0x48c09081750429 0x11e25f87a71546 0xeb44b082b50fd9)) (q (w 0x1e401e404b9846 0x13e1f0832c807b 0x1a6203cc62109f1 0x334c163409d8f96) (w 0x11c38440ed896e 0x13e2023c4bf18f6 0x1c5a078c3cd064e 0x202a07ec4f90b4e))))) (q (q (q (q (w 0x3f627c80fd0b4e 0x6b40d4807f0099 0x6d60fb8c9080ff 0x7661bf86090d69) (w 0x2d7a0eec1950291 0x14d4298840b0a6e 0x1dcc1bb852c83d7 0x6ac43c89770816)) (q (w 0x4ba0f5c1eb0296 0x2c2097c7b913ce 0x16ec28340b18fa2 0x4ec07041f5829a) (w 0x2c6058823c8277 0x107c1f180a308d9 0xc604180308147 0x162a0fbc24d1135))) (q (q (w 0x70c34641fb83fe 0x84e1cd87f883ff 0x8f6402866d1019 0x90e40686710fed) (w 0xdb43fd83950ff1 0x6d43e4424d86e6 0x18b439a80ae84a3 0x55429085eb0ede)) (q (w 0x2be1b285411502 0x161467284b704d1 0xd2c3f94155950a 0xf241a54259911e) (w 0x20140aa8246858f 0x1fec0f687f08593 0x1cd437d8adf0d1a 0x6c43f842ef8372)))) (q (q (q (w 0x2a404c8202863b 0x2660d280490a9e 0x2643e48d030fe9 0x276c02487a7063a) (w 0x11043cd85c51832 0x306204cc23d0592 0x1922054c3c904b2 0x25ea164c4e309ba)) (q (w 0x1fec3f88adf02a6 0x4040dc83b30362 0x138c27e8697063e 0x54e4e68a8509ba) (w 0x1fd41608a9f0405 0x185455c8469016e 0x20043f78153079a 0x267405485d5184e))) (q (q (w 0x26454289cd091e 0x7a204cc80f047a 0x25a417a40a9891e 0x2edc0108a9a816f) (w 0x161427c84dd016e 0x2de335880c8043 0x2a6c1718015182e 0x2642c2802107b6)) (q (w 0x1fec1948d048043 0x15040dc8651072e 0x1fd4407880d002a 0x1fe4194803082a7) (w 0x1fec3f880050736 0x54c3f787b103ce 0x2a43fe81b90b06 0x8425087c90132))))))) (q (q (q (q (q (q (w 0x157c3fb4153901e 0x15743f780050426 0x2b0440681530b12 0x54e40780150042) (w 0x1504177824d13ad 0xc465187f88363 0x1ec40f387fb0fe2 0x2a43fe81b10fde)) (q (w 0x8425087c90132 0x4042c481b9101e 0x302c18f864f09fa 0x54c30c8b2d182e) (w 0x1c1c3f941538132 0x12d427e8b250ca6 0x2b040a988011536 0x54e01084950936))) (q (q (w 0x2b040a98ab10485 0xbd2010c0990042 0x3a417540998a9a 0x12dc0cb84fd10e6) (w 0x161467284951b1a 0x267412c40998132 0x15342ad85830092 0x133c04c815513ea)) (q (w 0x91c40241538042 0x39c3f941b182a6 0x199c32984fd164a 0x16146728495096a) (w 0x2da0f3c0210a9a 0x2ee44fa8ce5027a 0x79c00a81b10042 0x2364511402182a6)))) (q (q (q (w 0x19dc3fb40b78916 0x7241284153802a 0x34ec3f887fb05e6 0x2a6c22382e28363) (w 0x226407685c1079a 0x2a4c40041e78a6e 0x1d3c018840b0296 0x1ff43e4872b0dbe)) (q (w 0xc7c5988ccf0752 0x1fc4349869b0cb2 0x20240a981b11a76 0x1fec3fc83650042) (w 0xad43e440318b0a 0x16d407683d3199e 0x79c2c2846f0062 0x1fe43fd80b7101e))) (q (q (w 0x8440481530362 0x866518c650486 0xc604184d30d19 0x352a010cdb90041) (w 0x32bc00a40ed8586 0x14e429d8a0a82a7 0x155c2a98dc68363 0x84e63b801483cf)) (q (w 0x229211ec2770029 0x2442121c7d30106 0x82123c7eb0106 0x15342984107820e) (w 0x9463268014849b 0x9661b382db0699 0x2d1213bcbe70029 0x41c4a842c18092))))) (q (q (q (q (w 0xb8e44a8014820f 0x1262177c6771141 0xc764e8849d0092 0xc744fe432d93f6) (w 0x1b8c12f43338372 0x7540df82f3063a 0x75419981b90522 0xac218ec29105e6)) (q (w 0xcb2199c14d1aea 0xbcc0ea81b9063a 0x7143e4431d8522 0x7243f841c58f9a) (w 0x1de20e2c1c503b6 0x1eda196c5930bae 0x704295434782be 0xd9e50d80148697))) (q (q (w 0x521b9c59310e9 0xb9c00a4377897e 0xe16323801485cf 0x521c4c6450029) (w 0x164c00a43958c92 0xf4e4da80148767 0x521f0c6330b31 0x18cc26543e38c7e)) (q (w 0x10c632b8014880f 0x52219c65d0029 0x12ec00a4439896e 0x10f625e80148877) (w 0x52220c6330999 0x130c00a444d898a 0x123632c801488a3 0x166a174c2e90029)))) (q (q (q (w 0x2a4c00a44958c66 0x127631985968937 0x5224fc6331559 0x2d6400a44a59592) (w 0x12de5b58014895b 0x521adc35b0029 0x1e0c00a44bb9686 0x12fe3198bb6897b)) (q (w 0x52261cab10029 0x2ecc00a44c5931e 0x133659a80148997 0x52267c8310029) (w 0x1d7400a44d390e2 0x1366604801489ab 0x2ee200cc0190029 0x25a400a44db8c66))) (q (q (w 0x14865f680148a3f 0x5229ac63317e5 0x266c00a45538f4a 0x5c60b880148aaf) (w 0x522adc7990029 0x31e400a455f98f6 0x160e65280148aeb 0x522c6cb7f0029)) (q (w 0x33dc00a45919892 0x165e66f80148b27 0x522ccca190029 0x34b400a459b8ef2) (w 0x171e69580148b7b 0x522e4ccc50029 0x31d400a45cb9066 0x17be69c80148ba7)))))) (q (q (q (q (q (w 0x52305cbe30029 0x353c00a46159a9a 0x18863d380148c37 0x52311ca110029) (w 0x2d3c00a43df87be 0x18ae6b780148c4f 0x52318c63314c5 0x1ba400a463b95ae)) (q (w 0x19166c680148c7f 0x121a323cda90029 0x12400a44878c66 0x192638b80148093) (w 0x52325cd7d0029 0x135c00a464d9b8e 0xa5e319829689af 0x52328c6331815))) (q (q (w 0x15dc00a447b88f6 0x195e37e80148aef 0x5232cca230029 0x32c400a465b94da) (w 0xcde19b80148cbb 0x521acc3590029 0x18cc26443f787ee 0x197e31987848993)) (q (w 0x52193c3270029 0x208c00a44a98952 0xe961d280148cd7 0x52336c8890029) (w 0x217400a4683921e 0x1a4646f80148d0f 0x5234fc8830029 0x202c00a43c38786)))) (q (q (q (w 0x149629280148d63 0x5216ac2d50029 0xbd400a46b7911a 0xf601e801485eb) (w 0x305a023c0470029 0x246400a46df8c66 0x6ce0d980148dc3 0x52050c0a10029)) (q (w 0x45400a40f181e2 0x27604e8014822b 0x52245c48b0029 0x2f2c00a42818502) (w 0xaae15580148dc7 0x520f1c1e30029 0x3f400a46e592ba 0x1ae319806a81fb))) (q (q (w 0x520aac1550029 0x26400a42c98592 0x2de05b80148133 0x5217dc2fb0029) (w 0xb0400a41e783ce 0xcce19980148583 0x52319c6e70029 0xcb400a431d863a)) (q (w 0x561b98014865b 0xe9a1b9c9310931 0x24f44a1818306ca 0x1ba61bb8cc08dcf) (w 0x1bb615e82b9001d 0x1a82308c6110ef5 0x12ac3f446fd94ee 0x1c4623a8b048e1f))))) (q (q (q (q (w 0x2292389c677113d 0x1c5e45888b31b16 0x16c238dc087035d 0x2282118c3e70462) (w 0xe7444f43e799f6 0x19d4354473386da 0x10fc3368adc8e7f 0xf9a336c64b06ee)) (q (w 0x77c62a474785fe 0x6ec62a4749838e 0x33fa0ddc81503a2 0x7460db80c300d2) (w 0x22023acc6bf0e8d 0x30c43ac4097812e 0x1d640dd87f68eb3 0x77c19888aa8377))) (q (q (w 0x1d643fb83991142 0x8bc45541df8376 0x6ec0ef8835038e 0x6ee0dc87590fee) (w 0x30c40dd8cfb11f5 0x22840df8c4e8377 0x161a0efc81519f6 0x33fc3a341dd83ba)) (q (w 0x22820a0c1b90282 0x63465481d105fe 0x1a40ee814101f2 0x77c0dc80c30192) (w 0x228408d82fe8283 0x63407b83b910ae 0x77c03481b90326 0x1aa433788b68327)))) (q (q (q (w 0x6e40c9814883a3 0x248466740bd817a 0x2f60ef81b9017a 0xe4a0c9c1b90291) (w 0x7420eec287073a 0x6dc223811d09ca 0x7460ef81b9033e 0x7440b28cff028d)) (q (w 0x32a445082ff03ba 0x3042fc819301f2 0x6ec0dc8141017a 0x24442b40bd83be) (w 0x3dc3a380918116 0x2f60ef85f9017a 0x164073802510ad 0x6e405e81488283))) (q (q (w 0x5262fc82fe817b 0x3dc0c6811b10ad 0x1a40dc8cff0286 0x318c450814903be) (w 0x46e05e81df00da 0x77c0a4c1b91921 0x64e1438392831b 0x3041ce8c9d1b1e)) (q (w 0xbfc67f808b02ca 0x6ec0dc83a3031a 0x2f409a811b03be 0x3040a081988117) (w 0xcd419d8ca90706 0x4d609a81df0372 0x22820a0cc9105fd 0x46c05e81350116)))))))) (q (q (q (q (q (q (q (w 0xe9c1838b4a8117 0x227c0b383651a1e 0xbfc1ce80ab036e 0xd44667829d1166) (w 0xaa4125846f1342 0x6ec45c80c10186 0xc3408d80bd063e 0x6e4045814301f6)) (q (w 0x2440a040ab83be 0x22c0a180f70156 0x2202048c1df0372 0x32a405e8c6307ea) (w 0x22c18680911142 0x1aa2055c1df0372 0x1cc1e689bd0cde 0x2ac42b805b00b2))) (q (q (w 0x22dc1c180cb0182 0xcfc19d8c631952 0x3ec07b80911142 0x46c0458143061a) (w 0x1ce0ef81b9017a 0x33ec450809705fd 0x77a045c1df0bf2 0x111c06340918bf2)) (q (w 0x123414e83cd050e 0x2a841ca80a10622 0x1a45fe8cb30cea 0x33fc08b86a903ca) (w 0x58c0db8133023a 0xe0c1bc88a105fe 0xd401d81df0372 0x24404580730072)))) (q (q (q (w 0x4cc39c8cfe812f 0x77c0dc8163036e 0x25c0458073006a 0x23ea039c0910e8e) (w 0x1ce67d80731862 0x1f4c0e181db18a9 0x22e03987f7031a 0x1fdc04587491155)) (q (w 0xca4611407380e6 0x1ec2045c0731142 0x5fa048c1f91926 0x28cc27c890d0872) (w 0x25e4d88953090e 0x2864d884870091 0x2e62055c1b50fa5 0x1a4c15a831f0b6a))) (q (q (w 0x2cc426f88b30d2e 0x11bc039876d0152 0x287401840a98b0a 0x16ec320403192ee) (w 0x308c44f40bd8b6a 0x22cc2b688b90736 0xc7c1d682b51102 0x1e7405e869b0166)) (q (w 0x2a445280310e56 0x162423788a103e6 0x1ac2c287d30f62 0x121c33a86a9036a) (w 0x29c4618883500e6 0x160c2468b3080d7 0x281c35040a98766 0x11bc28241178e5a))))) (q (q (q (q (w 0x2dc61487b11172 0x7461380a91162 0x1f4c035889f00e6 0x2602054c8b3036a) (w 0x153c1eb88a91706 0x18fc4bb8b31184e 0xad461589250e56 0x1ac618883500e6)) (q (w 0x46e45981b50fa6 0x22e42b1877f0b09 0x2a404888a10236 0x153c5fb40a9913e) (w 0x57c50e88a908b6 0x30ac3a7872b0296 0x30c441a807306ca 0x122a08dc2b508f2))) (q (q (w 0x1ac08d88b90ac6 0x90c1f381b50fa6 0x22946188835036a 0x2a644f88b30152) (w 0x186465d824b0165 0x16b449284c30b76 0x311a08dc0a900d6 0x130c2dd8cbb066e)) (q (w 0x2a4035811b12ea 0x4762a780488237 0x47467284c302a9 0x46e054806b0236) (w 0x30a416885c50165 0x46c048848f0b5a 0x7cc4b240918152 0x25e04880968153)))) (q (q (q (w 0x1cc4d281b50485 0x25c44f8c31106a 0x52c3e380aa8237 0x1cc35483770a62) (w 0x1ac2a78c31106a 0x24408d88a9135a 0x26b2055c097114a 0x4742c4411b8122)) (q (w 0x22c0f9811b0d52 0x1ac05589770e56 0x22e44f80970122 0x25c035811d0f61) (w 0x22e048808b1362 0x22ca055c1f9045d 0xd7415482b50162 0x22c439583a90272))) (q (q (w 0x57c4d280d912ee 0xca42c2866d1152 0x1f4c452889f00e6 0x20d404b81b50486) (w 0x158c05588a11862 0x24404588b900d6 0x158c6bb811b0d52 0x22e098808b1172)) (q (w 0x2464a981e91361 0x76204bc01116a5 0x19dc4a9809705ea 0x2322055c67d0d52) (w 0x19ac2e482f506fe 0x19ec33b86090156 0x2ae33e86a90022 0x19ac2e482870d59)))))) (q (q (q (q (q (w 0x186c46740b18c12 0x254c04b81d90aa2 0x19f435480ab0162 0x366c4d940ab8cee) (w 0x21b40e580128163 0x36612686788027 0x157c10980e90c41 0x1f4c38a80c481d3)) (q (w 0x31623a84771166 0x1cc0628b030af9 0x1ccc52c88a0818b 0xc7c09b8ccd03da) (w 0x22e4256869b0b16 0x22ac045854d102a 0x229402e8057018a 0x5c442b83cf0802))) (q (q (w 0x102c30d85bd0a3e 0x126c55183cd0a6e 0x1cc30a84a50a62 0x171c327857506ee) (w 0x1654074821305d2 0x84c1ac85c6818b 0x2d94062411b81d2 0x2a8c2de864d10ae)) (q (w 0x84c17483770c42 0x16f42c840c581d2 0x31209ac0e902f2 0x31608d8135099e) (w 0x16f442b80e70c41 0xddc325853100c2 0x11bc5f588348237 0x52c42b8c6102ea)))) (q (q (q (w 0x16544558a8712f2 0x1cc0b8876d1536 0x46c29b80c506ee 0x4d631081010b7a) (w 0x15344e381611155 0x281c3b98b711172 0x2bc42f586f312ee 0x227c41a88150bce)) (q (w 0x2d940ba869f0bde 0x1cc29480e710ae 0x4042de811b0a6e 0x9a433488a50c42) (w 0xddc09a80c50766 0x21436280e08273 0x117c2bd8471010e 0x25dc3a9877308b2))) (q (q (w 0x143421b41418dee 0x1eec2be857b19ba 0x325445941618ee6 0x58450e896f12a6) (w 0x2bc440a85591172 0x504440839b113e 0x1cc4518855115a 0x4041e7811b0a6e)) (q (w 0xfbc45282690b9e 0x4d428f83b307d6 0x1fdc06685d90816 0x85409088350232) (w 0x31c41ca864f018a 0x188409c849b084a 0x2bc20a0c3770b7a 0x22041cd889f16ba))))) (q (q (q (q (w 0x22c2a688151172 0x20d432781411156 0x8546388121072a 0x1cc09c849b084a) (w 0x46c29b80c506ee 0x48631081010b7a 0x20d445981b31409 0x1bec4ea8af119ba)) (q (w 0x1a8c5ec87c50f86 0x1884080853700e6 0x2a6c4558135114a 0x22e45fe881506da) (w 0x3142ca83db0aa2 0x228209ac11b0a3e 0x38c41a839917b6 0xe5404e82d7116e))) (q (q (w 0x227c1b681350c9e 0x1cc4518855115a 0x169c310853706ee 0x2a6c4558bfd102a) (w 0x16541ed85511172 0x48408d851f018a 0xb0c48b40c58262 0x5ac0b788568237)) (q (w 0x2cb418782b08243 0xafc15d81318c32 0x4e62b680b2826b 0x23aa0a0c91509d5) (w 0x306a0b0c84b153a 0x21b20b1c7350f76 0x316c2be416590be 0xb1c4d18bf082cf)))) (q (q (q (w 0x23c4d0846682e3 0x26040af8a30831b 0x2b5421d83cc8333 0x29ec4b885a107c2) (w 0x66a0d9c0250b66 0x23120dbc05700c2 0xdc20ddc9270332 0x212c45d41d183de)) (q (w 0x6cc492416182c2 0x3ac093802d0056 0x10b40a989248367 0x131c1e5802508da) (w 0x6cc220802b000e 0x49e0758127005a 0x11b4237840b02cd 0x59e012802d12e2))) (q (q (w 0x3ac4d08a3f08d5 0x6ce093843909ee 0x7664ab83b318fd 0x49c27b811f12a6) (w 0x1bcc29e83c483b7 0x17a40d689eb0816 0x21b44348013074a 0x84410f82150442)) (q (w 0x76c00280a5013e 0x6cc07584ab0202 0x29603d8127023e 0x3ac052892b0445) (w 0x1cea052c127023e 0x77642b81db8cf6 0x764052846d0846 0x49c27b80eb023e))))))) (q (q (q (q (q (q (w 0x76629e8166814b 0x246a0efc65912a5 0x21940ef8df503b2 0x54c0d98c3b0956) (w 0x16841e684030056 0x267421c84f7004a 0x3ac0528125024e 0x6ec45a8bea814b)) (q (w 0x81c03a8a4f19ce 0x4041cd8181072e 0x4940038c3b0956 0x3ac32f87a30816) (w 0x21043b1816680eb 0x1d400241679086 0x2674236846f14a6 0xf2c0758125004a))) (q (q (w 0x29425f84dd09c2 0x66a03ac12709ee 0x37a4462418183e2 0x14f439741b38afa) (w 0x253c43689eb10b6 0x120efcca3000a 0x77c43481e5929e 0x77c0f2872883bf)) (q (w 0x164029818083bf 0x1ca2029c42308da 0x26cc0eb80530026 0x294c0f48a708027) (w 0x47c00981df0f46 0x3ac32f810100ea 0x29425f84dd09c2 0x18c2009c12709ee)))) (q (q (q (w 0x14e10f82210446 0x49c05280eb023e 0x6640ec844e80b3 0x328c0dd40758202) (w 0x22a203ac10100ea 0x59c03a81818cee 0x11b420580a50956 0x3ac02c8125004a)) (q (w 0x1aba03ac12709ee 0x121c4ef8c830bb2 0x94249846d00ea 0x197c02c8125012a) (w 0x29425f84dd01d6 0x26ac009812709ee 0x1d633b807280b3 0x4c4f680a500b2))) (q (q (w 0x17a2009c12709ee 0x940f28211042a 0x3ac0098a7b083e 0x29c2009c12709ee) (w 0x2564d580599906 0x49c009837707c2 0x29609384f70526 0xf8405284210129)) (q (w 0x256009812706ee 0x13a052c025075d 0x24344d5870d15aa 0x1a4c0a7416789ee) (w 0x13c201888507c6 0x20d4075889d0872 0x49c40c84f7121a 0x664469404f99ce))))) (q (q (q (q (w 0x66444f41bb926a 0x26cc0ebc6771152 0x312c1cd840b072e 0x29c424983e11912) (w 0x12fc1e58a2518da 0x77e644823883b3 0xa420f2c02b0736 0x77c0f281d7072e)) (q (w 0x11b4205806103a2 0x28940ec8a53011e 0x404636802b024a 0xf84075804f0956) (w 0x137427083cb0026 0x25409384f7097e 0x6e40db829080c3 0x49c030805883af))) (q (q (w 0x2ada02cc01307c2 0x37a46fa40618862 0x14dc25581d98102 0x2d4c6f48ab283bf) (w 0xf342b484030cb2 0x14dc0ef890d088e 0x312a0efc4390956 0x14740f2c0050816)) (q (w 0x6ce0d9877313c2 0x90415783690d81 0x2e3454a8a8900fe 0x326c37d8a49140e) (w 0x122c3be87770eea 0x24bc559857d17d6 0x24b449387df1186 0x6cc47888671252)))) (q (q (q (w 0x764486846f1342 0x1fe21c81710956 0x3c1f182b70229 0xcfc1c3865b0d2e) (w 0x1d5c5d888db0e3a 0x122c4d08a4f126a 0x37d44978ab3121a 0x5c449689271186)) (q (w 0x4940ef807f0872 0x16465180eb000e 0x13dc0098095009e 0x66208ac101024e) (w 0x122c469417183ca 0x5c44628b530a7a 0x77c03f84ab022a 0x25402780591946))) (q (q (w 0x40409384f70026 0x22ac29e891a822b 0x2046fa80270916 0x45423781e90122) (w 0x16465181df00fe 0x13dc0098095009e 0x26ca027c101024e 0x10e44d0807f9b72)) (q (w 0x246027812700b2 0x106402b8d970799 0x24403f808f031a 0x49c27b80590872) (w 0x6e40758007024a 0x9c040404f809e 0x3ac05281dc80af 0x59c009809509ee)))))) (q (q (q (q (q (w 0x49c02c8439009e 0x1c340ed84f08027 0x13e09380eb004a 0x13c1d78db708d5) (w 0x14009812709ee 0x29c1cd885a809f 0x162c0dc81fd0b3a 0x2b2c23288690816)) (q (w 0x1ec09384f70956 0x13c0128729024a 0x17a202cc0eb0026 0x84410a805908c6) (w 0x16602780eb004a 0x5fc21c80eb00a5 0x13dc02c801308d6 0x29c421c4053824e))) (q (q (w 0x1a5c302407f82fe 0xa9c4bf81f70686 0x16c464185df072e 0x123c248846d00fe) (w 0x14235817f09be 0x13c02c8053023e 0x4c09384f71356 0x4dc34b8486809f)) (q (w 0x26a421c84df0b12 0x312c235848902fe 0x1c0928005013e 0x49c27b8013009e) (w 0x1d8427a401381d6 0x366c009404f8afe 0x227c0c588b88027 0x20d403988ab1152)))) (q (q (q (w 0x166203804880a7 0x2b8a03fcc0f0c51 0x19f4455408f888e 0x1db40098c8a8123) (w 0xe6c00888bc812b 0xef44b140a5800a 0x4045f540a7877e 0x3244479411589fa)) (q (w 0xc740e481cd0fb2 0x49e0dc88d51076 0x1d4c645896f11d9 0x29c0cc876b0202) (w 0xe7c45e883b024e 0xef41dd839b072e 0x221c05288f9077e 0x23bc33d88f50cee))) (q (q (w 0x196447f40a78cfa 0x1e3c28f8ae70b4e 0x254476896f0ea2 0xe6c07483b311ee) (w 0x23e41e083bd0776 0x19ec47a8887014a 0x29c478867111fa 0x29e33b867d11de)) (q (w 0x49e1d9839b01d1 0x289c35b84430799 0xecc31584d906f6 0x2b9c2a088f71036) (w 0x1d44510878f0a3a 0x1242c2846f08b2 0xf041de83bb11e2 0x221c05288f9077e))))) (q (q (q (q (w 0x2dc47f809511da 0x23f433b867d11de 0x23cc33d88f50ce2 0xf6c17d40a5814e) (w 0x29425d851f0736 0x23f447780a711e6 0x19dc338867d11ea 0x29645188870cf6)) (q (w 0x452053c43b0951 0x155a08ac53708de 0x134c2cb84d70bae 0x4de26283b30792) (w 0x59e0a982330009 0x2541e680491549 0xe6c15085cb1932 0xecc63f84c502a6))) (q (q (w 0x10f4254417182ce 0x5fc2eb8605031b 0x924107842908d6 0x174c09b84c68367) (w 0x189c64c81b3001a 0x54c1cd82a1054a 0x59c1d98c7f098a 0x1a9c2c2413782e2)) (q (w 0x54c22284bc82a7 0x154c00684c70ba6 0xff41ff83db0852 0x189c1b383cd07b2) (w 0x59e09b83b31932 0x5c60b3848d0b25 0xbc10784230b35 0x185c11285af0b9a)))) (q (q (q (w 0x1c1f4402f8766 0x10e40178a850852 0x32643138367087a 0x59c26783c9026e) (w 0x1332017c1710766 0x327c18485bf18ae 0xecc1c4816709a6 0x174a0d9c171005e)) (q (w 0x185c11285cd1a02 0xf2464c83670366 0xbc0b883b302ce 0x10a42308596805f) (w 0x3264313802f001a 0xbe1d98167026e 0xd4c2308a270721 0x65c2c285890762))) (q (q (w 0x29fc30184330d66 0x59c26984cf005e 0x4dc1d983670c4e 0x8042198ada805f) (w 0xff425383cd0662 0x59e2c28589032e 0x133c35380490aa5 0x99c61f416782ce)) (q (w 0x10cc31d843d0422 0x59c1f283d9079a 0x17ec01783b306ae 0x54a0b3c1370c02) (w 0x59c1c284d31552 0x54e09b83b30c02 0x16120b3c17f06f5 0xf644b6417184ee))))))))) (q (q (q (q (q (q (q (q (w 0x640b3c16702e2 0x4dc1d98153096e 0x4dc1d9816682a7 0x11842c241678032) (w 0x59c1e584cf16ce 0x59e09b83b30032 0x172a0b8c3b30b2d 0x2a140b8832d06ae)) (q (w 0xf2c26984cf0b1a 0x17740a983b30792 0x59a0b8c02f02ce 0x300a0cbc171167a) (w 0x163465d8245052a 0xecc1e38be507fe 0x59c2ee8153026e 0xbe0cb8171005e))) (q (q (w 0x4de042815d0355 0x40e05281031a5d 0x122a0a9cccf0b09 0xb0450a415d8092) (w 0x19ec039416793f6 0x65e5bd81a882e3 0x35aa0d9c98b0355 0x7665c0841f1bb6)) (q (w 0xf320edcccf0b0d 0x31440bd41dd896a 0x81403b417b8a66 0x77e56c81a880ef) (w 0x1fec3eb81c31071 0x261434a41c5838a 0x19f435441e183c2 0x250c0da87ec83cb)))) (q (q (q (w 0x213c6b381c70386 0x71e1b780048387 0x1b8c3cb41e98766 0x3264133800483db) (w 0x200a0f7c3b303da 0xb9c1508235044a 0x1ac407e82510cba 0x7a40f7821108a2)) (q (w 0x3f61d981ed1932 0x15fa019c93f0065 0x127a0f6c75509da 0x7c657481ef955e) (w 0xf42019c033103d 0x93c0a241f7814a 0x7e607b81f3084e 0x247a100c5c30461))) (q (q (w 0x1c8c37c8b4109fa 0xe5c47289070f7e 0x212407780e70296 0xb7c0b5882902e6) (w 0x5ce4598177119a 0x6f449e83730fcd 0x20a44248b5b0382 0x19f4310891e82ef)) (q (w 0x39c00281731166 0xecc409842a82e7 0x1134074849b1546 0x22cc33e8677123e) (w 0x22ca0e0c173001a 0x70426842058cee 0x247c40986e88383 0x9441d988b30cfa))))) (q (q (q (q (w 0x2410283d3089a 0x7042688173001a 0x20a40bb813e82e7 0x279c3df41779092) (w 0x276461141c195d6 0x10142c542078a7a 0x10621381f90082 0x7e60d481370205)) (q (w 0x1b12107c0a50d85 0x2945054213814a 0x8860528742843f 0x1ae2111c0a50dfd) (w 0x29435e4225814a 0x8c60528c14845f 0x3582119c0a517a1 0x2940714235814a))) (q (q (w 0x146052805081c7 0x132105c0a50415 0x2942cf404d814a 0x38605280e08473) (w 0x140a120c0a505d9 0x2940444249814a 0x93605282f88113 0x4ea0d8c0a50361)) (q (w 0xe6c13640a5814a 0x9a60d288b48277 0x75202cc0591965 0x1ad2136c9b30626) (w 0x12d43d58a0318d6 0xe6c4b9899f0aa2 0x2a5c02f839702de 0x9de04f80070842)))) (q (q (q (w 0x6e414889d103a9 0x108454b8a708527 0x18941534295813e 0x89c11482370c2e) (w 0x15cc2f382c905d6 0x3a454d84470b2a 0x5bc13b82950c96 0x25cc006800700be)) (q (w 0x108454b839b08d2 0x27c2108c85013e 0x8a621d8326844f 0x1f4a13bc6a90cea) (w 0x1b2c45942959762 0x19f44fd85f51246 0xa5445c42a18d52 0x22cc45888a1113e))) (q (q (w 0x9dc4d082a0852b 0x1aec234846f1896 0x1084003809f044e 0x5e40b781750526) (w 0x19442964179872e 0x5e41c082290dbe 0x89c35d84691896 0x5e62108007013e)) (q (w 0x182a0adc45502b5 0x56c52084490992 0x11a44b981790aa2 0x5d41138421013e) (w 0xd2c455415b872e 0x22c444f88151172 0x1aa40ad89ac82eb 0x19d4313415b844e)))))) (q (q (q (q (q (w 0x27c35d86a902b6 0x89c003805f0842 0x1e210809f190a 0x22cc45586950fa5) (w 0x29c40748924813f 0x1e003800482b7 0x8540038d691aad 0x14c20bccc51000e)) (q (w 0x7343f2422786ee 0x21fc39288a68453 0x1bc06082cb058a 0x7343f688eb006a) (w 0x6e44a186db0396 0x73c1e68ac3109e 0x203c37181b913d6 0x27aa13bc2e30386))) (q (q (w 0x9de13b82e30052 0x250a149c1b91585 0x8a6149884f0452 0x3941e683dd13d5) (w 0x27044f540e581f6 0x1cdc0a183cd0046 0x1b6c27f84fd01ca 0x7ea011c2290372)) (q (w 0x8e0dc8023157e 0x159c0e681b51285 0x203c427802311d6 0x101c27d40238386) (w 0x157420283fd084e 0x1ec40fd854f184e 0x72c41788eb1286 0x8c3f681bd0392)))) (q (q (q (w 0x6e413b81c3101e 0x2fa448d4023909e 0xddc28481ba81cb 0x168448984f90956) (w 0x70c2d885c105f6 0x213c407891b15f6 0x47c012802d0056 0x9607281010246)) (q (w 0x9601281e91235 0x12142fe806304d5 0x16ec09a81f08057 0x8fc1388c44805b) (w 0x1964348812c80c7 0x48e1d985d281cb 0x4b645d81cd106d 0x6f642781cd11d5))) (q (q (w 0x2cb42b086650561 0xd3c4f286348387 0x7ae23a81ea8397 0x7c629e87191349) (w 0x2fa20fdc2670e95 0xfe40b64229823e 0xeac1d686d705ee 0x230211fc72b0ee6)) (q (w 0x8641ba426b859e 0x14ec07080a50e4e 0x87a10cc1050a7a 0x116c1ea840d0e02) (w 0x15f43b98a1d08ba 0xeb41d482ad0432 0x26940d681050256 0x143439a86fb026e))))) (q (q (q (q (w 0x41623a8a4b0a22 0xab42dc8239160d 0x9f411f42198566 0x8641d5861f0c3a) (w 0xf544bb80010e56 0x146c38087870356 0x15f410f82230a7a 0x117422d8cbf01a2)) (q (w 0x4143aa877d0f52 0x623a85110a1a 0x1ea465e82390c39 0x26041ba40d18eaa) (w 0xeac1d6832b0256 0x34606887350df6 0x56430f86f10351 0x86c08182130b72))) (q (q (w 0x1e1c1ea80d1042e 0x38411187010e4e 0x14f429f853b0362 0x21423a85110a1a) (w 0x1042068c001010e 0x1bd2081c57d13c6 0x22ea06ec0f501ba 0x240207ac8db02be)) (q (w 0x26040438105845e 0x22c2095c137134a 0xadc4d94217986e 0xd418642198572) (w 0x14d408e421b823e 0x36b427e411d984e 0x154438440ff81fe 0x147c31083db0232)))) (q (q (q (w 0x47c01b421f86ee 0x88e20e8b8e806f 0x30210cc2190009 0x296a064c0c90896) (w 0x1b41e6800b07ba 0x6e42bc406d80de 0x1bc2c589b280df 0x1be6cd8db90372)) (q (w 0x1bc117c58b0169 0x1be6cd8db90372 0x366c6dc81b9045d 0x309c0ca8036845f) (w 0x3ec03640378b0e 0xd410d81470286 0x8bc08f80371366 0x366c6dc81b900de))) (q (q (w 0xdc2c58290806f 0xde6cd8db90372 0x2312036cd951271 0x6d40e2406f825a) (w 0x65605a812d85e6 0x6e44d9858103a9 0xdc2028d9b1b72 0x2d40da82f2845f)) (q (w 0x366c6dc822f006a 0x366c6dc812c806b 0x309c02c8dc4825b 0x3ec0bf85890a9e) (w 0x47c0a180370012 0x3fc01a81b9025a 0x240dc812d023e 0x8640054009806a))))))) (q (q (q (q (q (q (w 0x32410d81470496 0x3ec01481cf079a 0x2d401a811f0286 0x6e46dc89b30522) (w 0x1ca004cd9b0012 0x5ac29740298ce2 0x335c0b240358982 0x36e41488009006a)) (q (w 0x5bc03a8682806b 0xa440048165000e 0x2ff201bc0351b72 0xdc08c80f70e6e) (w 0x26cc14880b5006a 0x36401140359b72 0x3408c84c102d6 0x366dc8291016a))) (q (q (w 0x12011c1bd1285 0xec06080378dda 0x107407c80fb079a 0x156403481d700ba) (w 0x6e4006802302ca 0x26cc14880b50012 0x64a006c0351b72 0x1a40e8819f01f2)) (q (w 0x3041fe88930193 0x222c1e6803b0186 0x6e4034805d083a 0x36e44d98291016a) (w 0xec213405d8d3a 0xc140be40d997fa 0x130407980d9033a 0x6e402e816501ee)))) (q (q (q (w 0x26cc14880b50012 0x59202ec69d1b72 0x3402e816f02d6 0x246dc8291006a) (w 0x153c0dc8588801b 0xdcc0ea4035801a 0x3401a8db905e6 0x4742c4400d9b36)) (q (w 0x6fc41b403592ca 0x1d418e405d902e 0x3660a48d9b1b72 0x75400681b90069) (w 0xd66dc8d9b01b2 0x28843f4878b0a39 0x36665e840f0ea2 0x111c22585db080d))) (q (q (w 0xe3400740f38796 0x17fc0e140ff871e 0x47622483cd0946 0x1b7c08fc0fb03a1) (w 0x4cc3c6412d86a2 0x31340e880c900b6 0x125409684a3088e 0x1a405a81b906f6)) (q (w 0x59409189b30522 0x99408e811909ee 0x241f5800d0052 0xd46dc80b507fa) (w 0x3bc203405b9b36 0x194425183cb01e6 0x99402d84fd01fa 0xa4405a81b90052))))) (q (q (q (q (w 0x341fe800907d6 0xa66cd80351b72 0x1c6c1d382b30415 0x60c49e831504aa) (w 0xd341a789371086 0x44207836515ee 0x1464544884880b7 0x594022805b02be)) (q (w 0x281c27e81010232 0x12ac37d86cf1442 0x3643aa87510022 0xd940148dfd197a) (w 0x1bc05a846f0046 0xd4668800d0c86 0x241e78d9b1b72 0x122c132402980e6))) (q (q (w 0x16e6dc86710cee 0xff40398029175e 0x366c6dc80350522 0x32621c84f88053) (w 0x1cc1a880f38cee 0x33ca08ecdb91366 0x2fe37680bf1aaa 0x103c11b83671bf9)) (q (w 0x52c02f8523054e 0x4cc251819b0892 0x2fc06080390076 0x334405a81b9011a) (w 0x4b64d9829100d2 0x21243c58b691a6d 0x95415986c08287 0xb746fe86e7044a)))) (q (q (q (w 0x17c313831505b2 0x6dc38d8347069e 0x4cc37d86cf0336 0x2fc09680c10ede) (w 0x24dc49e8005011a 0x50c0e6815f10d6 0x16c132802306ca 0x12fc02c867100ae)) (q (w 0x34321846f0372 0x11405a807319a2 0x4744d9829100d2 0x404037800902ca) (w 0xd427c84ab09fe 0x3cc0148db91b36 0x13fa02cc02900e6 0x2d401480590232))) (q (q (w 0xa66dc8d9b006a 0xf34223850b0335 0x6e421387370176 0xa4405a80f70232) (w 0x366c6dc80351366 0x2ee6dc82ee80b3 0x1d9429e81670045 0x112405d80191bfa)) (q (w 0xff41f583cd087e 0x190c037846f079e 0x20e400688dd19a2 0x246cd80350052) (w 0x2da46fe40f39b72 0x154224835d0032 0xec09983cd036e 0x1403d80bf0182)))))) (q (q (q (q (q (w 0x34343b786fb035e 0x285402d80230a7a 0x3344321806f0372 0x239441c80f511ba) (w 0x594034802906a2 0x26cc148800900b2 0x366c01a80b500e6 0x40400680491b72)) (q (w 0x3cc27c84ab09fe 0xd4039806f004e 0x3cc25f8db91b36 0x123450a4019801a) (w 0x2ec02484391646 0x2d414880290032 0x366c0068db9006a 0x1bc01380728033))) (q (q (w 0x36e400c8d9b012a 0x71405481d48047 0x36e400c80230922 0x4c27c40199b36) (w 0xa654783d70047 0x1201ac0191ae5 0xdc06540598276 0x5c403640378266)) (q (w 0x16e6dc81b90b16 0x20fa036c6650d91 0x270427e83cd01de 0x16a054c11901ee) (w 0x12202dcd9b0032 0x16c006809500ea 0x6e439b80a9016b 0x26ca054c0f70232)))) (q (q (q (w 0x36e40dc80a90082 0x25f408c8d9b0012 0x1066cd8db90232 0x183a054cae50191) (w 0x2a41e684531c12 0x3c188830b028a 0xe401d828701fe 0x17c06180c70c4e)) (q (w 0x66c0eb80551022 0x16c00680190372 0x24020816500d2 0x366c01a89b30522) (w 0x15603a80b51b72 0x1a400c81b9006d 0x26cc004804102ca 0xd4148805501f2))) (q (q (w 0x51a01bcd9b1b72 0x17e01c80cb0496 0x64c14788e7018d 0xf3402f80ff001e) (w 0x6e401b84ff07b6 0x594034805b0032 0x2d44d980090082 0xa4402a80fb01f2)) (q (w 0xde6cd8db9006a 0x3c1e6828b04c5 0x30c06380390076 0x3ec01b881d1022) (w 0x1a405a805501f2 0xd414889b302ca 0x340048db90372 0x65402080191b36))))) (q (q (q (q (w 0x266518db91b36 0x1932006c5370475 0x66078800f8792 0x122c32c85c10aa1) (w 0xde1b083aa806b 0x249a01cc1a104fd 0x16ec076403b931a 0x2e0058cac8083)) (q (w 0x24cc416853f06f9 0x7c3378a0911a2 0x22c43d988b280ab 0x16e452889f102a) (w 0x25dc37d877303d9 0x11dc346808300bf 0x20e17e857e80eb 0x1d633e80750fa5))) (q (q (w 0x20e27784f30105 0x44c3e9824308ee 0x90c04180748153 0xf3205ac67d114a) (w 0xb0c1468a2b0dc6 0x1b3457587d30202 0x22b442a853f049a 0x285c50a87dd16a6)) (q (w 0x2ee04b81a50522 0x285445c8bdb116d 0xa445278161142e 0x22a205fc097034a) (w 0x121c13480bf0176 0x25c0d2829100aa 0x1c3c27e4055800a 0xd1432240bb9162)))) (q (q (q (w 0x28b441084390996 0x151c14e82bf0b7e 0x11544d880a10d0e 0x285c29e8bda817f) (w 0x285445b8afb06ca 0x1540d280bf16a6 0x232a02ac097090e 0x1205fc8c50e9a)) (q (w 0x2acc0d2856500aa 0x26604c89b080ab 0x1f4c3ee84a1015d 0x2eac03e808b081e) (w 0xbc04c8a1515f6 0x121c04b8b5302be 0x12842c5409980aa 0x69404c81b904da))) (q (q (w 0x7a02acab300aa 0x266080811301fa 0x26c202ac05513f1 0x15602a80af812a) (w 0x292420983f302d9 0x1bdc0d9836106be 0xad423c88530e9e 0x57c12387eb134a)) (q (w 0x25400f40c190f6 0x31e02a8bc68187 0x32623a823f0c3d 0x1a41338a7d00c9) (w 0x6643a088070816 0x7a432484ab08a2 0x32f2032c1a50766 0x1944ac87e91742)))))))) (q (q (q (q (q (q (w 0x14fc51087530fba 0x26045f586f30dee 0x2d4c0af89b1142e 0x32f41f886d680cb) (w 0x1dac4f087530ee6 0x6c43af84b30fd2 0x14e404280510426 0x256420785f110f2)) (q (w 0x19404c8111021a 0x21ec45b80c1000a 0x11d44d685a31296 0x2d4c0af89f9142e) (w 0x65c204822080a3 0x14ec345850f0d1e 0x2fac57689770a72 0x2e2032c15f1302))) (q (q (w 0x1fa436b8b0901ae 0x1bcc4bb8a210ee6 0xd7c3a9830080d3 0x3540678c4112de) (w 0x2e640958221079e 0x1a2c289850f09fe 0x40433886890d0a 0x17c429d853900ca)) (q (w 0x1c3c28040b988ea 0x1c443b983cf13c2 0x14ec03480b90dae 0x3f4458840f0be2) (w 0x22b442a80650202 0x2d4c23a80510ce2 0x285c4fc89b1135a 0x14606384871566)))) (q (q (q (w 0x6d4194803f1059 0x6443958afb0d7e 0x76a01fc8b712ee 0x203408081fd0dc6) (w 0x30401f81d31302 0x57c4d889f9116e 0x1a61ad815280cb 0x1a445c85ed1501)) (q (w 0x19c404587d3102a 0x103c0af8b3300ca 0x2acc4fc80a116a6 0x31c028802f1756) (w 0x14624380550b46 0x14202acac50751 0x26c2028ca15015e 0x14602880658012))) (q (q (w 0x26c2034c79d0191 0x121c0288005024e 0x1cac01b80688143 0x1a633b88aa806f) (w 0x229205cc67d003d 0x1b8409140c18cee 0x31e1d984a50876 0x32654d89ef180d)) (q (w 0x5bc298822303b9 0x33e04b88b68197 0xed457d821f1019 0x20b40a883630a56) (w 0x11d445b88d1034a 0x2c943a040d79362 0x3b61bb855b0476 0x259c3ba83651a21))))) (q (q (q (q (w 0x3b429b855919ba 0x250446889b101ae 0x33c4af891112b2 0x694132848700a2) (w 0x6440d440cf8142 0x33e05780ce81af 0x6b2076c6710189 0x3b44d840ef8222)) (q (w 0x33c028848701db 0x25c06289b0819f 0x33e0678a14812f 0x3ce2a4854b0c99) (w 0x25e0288487012d 0xfc0d481010c41 0x102c0a58b330fd6 0x2f1c079864b044e))) (q (q (w 0x27e44d88b5301da 0x25c0288487019e 0x26c20a403f942a 0x194057803e80a3) (w 0x13449486c0807f 0xad40f0404d82be 0x25e20b8a9080cb 0x17ac04dc1170751)) (q (w 0xfe01f8952815f 0xbc415682b30005 0x1c7c39583471856 0x26040ef86f312ee) (w 0xe0af836512d6 0x308c61580d500c5 0x1c7c3958347069e 0x57c1b286f312ee)))) (q (q (q (w 0x191c04b846880c7 0x33e54783cc812f 0x2f7456840d58dc6 0x1862076c53d0316) (w 0x534574802d14ae 0x31bc14b8004805b 0x17ec01989c70a6a 0xcc0f7802c8067)) (q (w 0xfc2dd8675003e 0x1a4c3308350805b 0x9ac0984033938e 0x40402940f3829a) (w 0x11bc07bc65109fa 0x19dc33a801f01e6 0xfc2dd8033034a 0x4f41e6402d805a))) (q (q (w 0x33b42d28d268067 0x28343038447048a 0x323c5de8033122e 0x4d452b4033807e) (w 0x141c0fa8ae90c32 0xa6c16940f98b76 0x7bc0a68ae9148a 0x323c2dd80f90066)) (q (w 0xce01f802d07c2 0x2ba413582c31a91 0x3e409e835081f3 0xfc079803281f3) (w 0x11bc33b80f681f7 0xcc07c814101f6 0xfc0d2802d07c2 0x2d342ff8d26805b)))))) (q (q (q (q (w 0xecc32e807f16ce 0x1962019c5bb002a 0xb4419940f78b76 0x1207dc03f01f3) (w 0x7a07fc2ab026a 0x11bc3e080ff016a 0xb401981a501f6 0x3cc01f4033807e)) (q (w 0x130c1a840b58066 0xfc0168033016a 0xce33a801e805b 0x1f4c45280310f39) (w 0x7c01f8677017a 0x1ffc42940b58cea 0xf3c33b87d3114a 0x1a4c3308033097e))) (q (q (w 0xfc0168515016a 0x24f41b2874e816b 0x241401d87e11286 0x7c444f40bd918a) (w 0x19dc45c82431152 0xb428a80b5017a 0x2f633b8c72816b 0x1ffa079c069005a)) (q (w 0xb8406e40fb8cee 0x8940fc8c410962 0x14ec0d88221014a 0x214043810301a2) (w 0x628880010a1a 0x20542078baf042d 0x1c5a052ca4b10f2 0x90440a83f1186e)))) (q (q (w 0x14e429d853f0ea6 0x26045f586f70a6e 0x215c12e82a681a3 0x41427f80cd0b56) (w 0x21404380d10202 0x18c415c80a500f6 0x43fb870b0452 0x168c340867710aa)) (w 0x6ec5c309d2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,404446513938407883401695074654666185659606563849063035535047423901721),(1,1393951762444975517780758790507484058292051990),(2,174),(3,14698537099),(4,1761313),(5,571996610354788217590283305126),(6,1053962723421937757),(7,8523382168583398826098),(8,16173719607),(9,14161666199),(10,1121525515335147634),(12,75264155653179249926963314),(13,127242025229758921382625287),(14,1121523315909451977),(15,14362820694),(16,123709487775768),(17,118211393142935),(18,9298127389333140766834),(19,15435522103),(20,14430101705),(21,1085496716705767610),(22,4888632710486092024540750940471327),(23,1058472921126355058),(24,124829523335493560442282001),(25,14362820723),(26,1139547610426335346),(27,560805281397808215825753889620395223695392),(28,4612122917624860639263),(29,8265123232001669980187),(30,76473745587108479151587442),(31,136352328269855),(32,9187564043225038971025),(35,544759813907214513786699530354),(36,995415378846400626),(37,792357796324364807038459904032),(38,4421711386238358975924283461820422),(39,240186967199498103152342990870),(40,8523382166934332498065),(41,623989487689348250317785317398),(42,96723400684642093710639136),(43,15436562487),(44,16174932113),(45,4868357723081329061295083405885472),(46,6862900449927347257377),(47,86744006617557096286388238),(48,9335174029561080381554),(49,390664928725113805696076414406416201408535),(50,4169401060404111015953),(51,9887873682463994781706),(52,15033327712),(53,123705595158582),(54,136903493329049),(55,8265006138415519318049),(56,76472122120488911333630093),(57,442401),(58,43524908566333550380703766),(59,304927564827138246954231443308949397389448),(60,9187577554025263587538),(62,309517350985362219609727647761),(63,1085496717980836020),(64,15436562490),(65,29319661219454985995214862),(68,23575307942155871548686342),(69,15100780598),(71,9298244509318241820877),(72,15033172055),(74,15503909071),(75,71032693905580362717839474),(76,71032915135853724371771415),(77,37783211994006760236449824),(78,75264635327069211141005426),(79,106394327572128235501568032),(80,9150643533478849101855),(81,8670956121173276352647),(82,2821316522254183606084667605912191942401409038),(83,1121520566727778418),(84,510074821094143006808819884055),(85,139104395567159),(86,111225787599529900205940815),(87,71633467020638500919115808),(88,123158188392481),(89,1121523863450353816),(90,314458129840904500812151351837593857949727),(91,1139547610426384498),(92,14362820663),(93,7018293143787160762033833500917791),(94,1080977167984894033),(95,7018293146508572174869041974296602),(96,13825368142),(97,127007486066774),(98,120410952581174),(99,8671010166568230797426),(100,8523409193480704614602),(101,8117553798961519894667),(103,968390482010407062),(104,852707053967802492504198808723327344046647463025503240504990507401238),(106,968387733029568626),(107,309504657042877322720369131542),(108,343041848662144463806124594928179883851835),(110,31459474245692736476003598926474861169317598761638084296503035102318253532128528992296986),(112,15052993577442018426905),(113,309515236545769524621889232925),(114,76473745650164371492618354),(116,1017933926738903154),(118,4198810400709563766922617561538582),(119,10551785325735635435527),(120,75264155635162102235725938),(121,38386002177844787696795803370911957023),(122,8043645209524696244251),(123,1139547611097522290),(124,1121528813870252146),(125,981886981065924635),(126,1058472920454709362),(130,212942008510136900825406062598),(131,1013393482733314071),(132,117657944973335),(133,117658348617751),(138,547234484875516184432147161114),(141,9187564043224904753297),(143,66498779098929819039178891),(144,986374640459890742),(147,8671010166568364925042),(151,37781108803955435071840270),(154,1121528813869998255),(155,10551947481160811274251),(156,76473745654669071705702552),(159,37781108803955435071840278),(167,16643448862),(169,123709823811729),(170,8892366595152122929266),(173,126459005591738),(174,9335174017465445892210),(176,1135012671697158205),(177,1072180602567601174110311768096),(180,707150362641645626),(185,131956093378672),(186,5111746643765315294641683496878111),(187,4868320570371933720248125938352150),(188,8670960626971927199878),(189,66499000662538279307149450),(192,14630674522),(193,9298240005718076661856),(196,58034269075629479643316253),(197,309514329630138465305336471574),(198,1121520566324584562),(200,86745039536134485736423450),(203,19647258430245742634549270),(208,37782510941182860168790047),(209,8043708259925788049435),(218,15100780689),(221,5111707018196975146580953457221654),(224,29318849468124207614500886),(227,127008761372807),(229,284754017687187867269845041178),(233,86441553675610017862246425),(236,76171182131347190535807111),(239,18136064199188913963876374),(241,1035946126091075698),(242,1753143),(243,8523391177982414659698),(244,1058472920454586482),(245,542281209981927381692559122446),(251,2028456387322359838346022978994186),(253,1062978719373975691),(255,10551893411576533925905),(256,1121523315238051975),(258,16107069552),(259,309514329630138468605683499040),(260,32040223802813787805122570),(262,309519165923793816569373777949),(263,1823976541990764550),(264,94018043199622),(265,1841990940500246534),(266,124804368777350),(270,14905419600110310195234),(272,1837523629186318408),(274,1751918947952836614),(277,194621209362531),(278,111234457600773039487164461),(280,14942272545964605792262),(281,15089702383366206349318),(282,15053106169082507141192),(285,1053963273782313099),(286,1032479775902164654429017956383),(288,297135835857889432578000748568),(289,927820691699654671),(292,15052993577442018517068),(296,124258908258418),(300,11585073224685896048666),(301,76473745627638126549262478),(303,14362001441),(304,116010960453811),(308,981886983817388059),(313,309519165923766794971609792538),(316,1121528813467541680),(317,64475265903537215234865257122017591328),(320,1121514519010951282),(322,1139539913509404845),(324,1121523314097250473),(326,1085494517279613073),(330,5111761502068322764295470989099040),(332,4766925871952262943298156806602913),(334,98967590600758),(335,1450127),(337,1400975),(344,9187564043223227007144),(358,309512515282083773737479692314),(360,136905372598441),(362,309519467786282299260091490318),(370,1013423729169260689),(381,9187446934790850691186),(414,139104932995150),(419,94905288935630121780789279),(420,15436726350),(424,132505379938449),(426,12802603372845937917984),(437,15705358442),(439,1040455773166362759),(441,123709756219537),(443,120410953375858),(446,29319845736439718850330655),(448,132505379938511),(452,134155586912370),(453,3121505),(458,134154512908402),(473,129208120270962),(474,2398346975798534291481),(475,2821383229397899311282636729155942239196946584),(481,75264524660120517112094834),(495,1139547610694869106),(496,15705333875),(497,134705409843314),(499,524342),(507,623997044324487282061497999474),(538,139104932823221),(540,118211795902578),(541,120410819158130),(550,120410684416114),(552,118211661160562),(569,8855491084563197567006),(573,8043744285425212391538),(574,111234162421339913628229664),(576,136904701452472),(577,1878069771875614780),(581,139104932823154),(582,136905641074802),(588,123709823328401),(590,15436898419),(591,1135044010866016371),(594,1017933926604423282),(605,1013430327111688306),(609,1121528813870293106),(610,1058473471284658290),(616,16108011632),(618,1121520566459342962),(620,9187537021627811831922),(621,1040451375120064627),(644,9298212975317508284491),(655,120410953269362),(656,777500097263769101223275757627),(658,623995533130323776481479319666),(659,9187564032779678744752),(680,139103053766856),(682,1040455772226838663),(693,129207784562827),(694,1139547611097522345),(695,7707909931336695836263705259753531),(699,616562451916671906465533198450),(705,136905574072434),(714,15705358563),(716,1139547610090455154),(717,71032952232058840738758770),(731,62870636581025026764054663),(734,120410952753266),(745,1017928976990093426),(746,123709756670152),(754,8670987641972487217325),(761,792729752825872427),(762,15705227370),(763,2535585955985303143781221217329166),(776,37782326473739374294351901),(777,132506990543021),(780,136905372786872),(784,120410952876146),(785,139104932528242),(789,9187537021625127215218),(792,98967590600819),(793,136901345615986),(795,4612203982417885093917),(798,1121524415823773900),(799,1121528264047370354),(804,1017931727380103282),(805,990912328974811250),(806,8523382168583935721586),(809,990912328639283339),(810,1139547609620979900),(811,1139547610090717298),(815,1103501769634365555),(819,1139531116678127770),(831,14462787848422581518390),(850,37782916774041237999403034),(852,1753174),(853,1058470170803470504),(859,9187537018878160076914),(863,139103321661585),(867,1040455772629491847),(871,3547451),(872,37782916774058281973399612),(873,14499591230488700059682),(874,792352958149339777467081490464),(875,12987016787981637378080),(876,3318029),(878,9335174029561348718773),(880,1058472916428152946),(882,4766908538978287230469930816168050),(885,3416349),(887,8855419053355559501905),(893,3547423),(894,1418702609883955260),(897,3219811),(898,130306826453197),(899,120960977133715),(905,12483190842),(911,3416379),(922,3547457),(926,1058466322848489614),(927,1753203),(930,26296350451642499535708185),(935,34155069282443883503108113),(937,3481935),(941,8855274878243026100282),(947,11806749441829015871520),(948,70730278001249820706267283),(952,118479157797546218477649944),(965,9298167939323516395550),(986,34156139261156903793066016),(991,11584848044704326213661),(999,8486488679886492393677),(1005,1558361475721682970),(1023,981886976972283931),(1045,9298140911124588765262),(1064,76171514199766512648708300),(1067,80273610948662),(1073,139104932765880),(1074,15436873824),(1076,981864992377716826),(1083,8855365002463449587776),(1084,24181431311140196295327758),(1157,8855491110951476633678),(1162,1135044011469906035),(1165,16913318012),(1169,16913186940),(1170,1884374),(1181,13892722831),(1207,12322934001327489499206),(1211,3383583),(1212,1058466322848080019),(1216,10551947470165694996502),(1219,1058459725644292241),(1224,12986944725439260139551),(1226,3383611),(1234,10551947470165694996494),(1235,86441775180659589822799886),(1243,282280554095039643588122443794),(1245,8560329705974331457736),(1249,2629947),(1250,309514328670813196232205615135),(1262,3121473),(1264,3383643),(1269,1134987379708313724),(1274,139103322218696),(1277,14362869824),(1278,14362591262),(1279,5050916749743348250800121921994896),(1281,139104060407989),(1283,3416445),(1294,3383631),(1312,76473745650166570851860680),(1316,3481969),(1324,37783211921949166198521888),(1336,1884275),(1337,19647258443765338347929626),(1341,1058466322848465038),(1344,4612172457219889520669),(1348,14020088508102268911676),(1350,12885426206),(1357,123709890977992),(1361,120410617782426),(1376,132506252378321),(1382,8154384215269987958920),(1383,15680295474736128606282),(1389,76473561092630749182853276),(1390,8634067138824709456076),(1398,29319698112917294823981078),(1399,29319698112917294823981070),(1400,10551803340134145040406),(1402,616566986089566315569118585039),(1403,12765709902292852490266),(1407,1139539913509396685),(1408,34156139369260888915304480),(1415,136904701190297),(1417,1121523315976560841),(1421,9335174027361318961352),(1424,76171514199766513923891408),(1426,14430126215),(1429,24181431311140196295327761),(1430,136905574195431),(1433,34155069322960886986653713),(1436,71032878391039350506381512),(1437,15906644173),(1439,1562802403186180128),(1444,15348200029416728420384),(1446,136904701657257),(1449,16644522042),(1462,129758144512075),(1463,309514329630138468605683433504),(1468,4612208486017445355549),(1470,9298240006267967611082),(1476,118211392749703),(1479,986399382491603098),(1480,1058459725509378102),(1482,16711065657),(1486,1121528814205984944),(1488,14429085767),(1496,309519165923712737481087778833),(1502,1121523315976626377),(1503,127008023060630),(1524,127008022642823),(1525,29319845686869884500394006),(1532,114859759342597481028821024),(1534,121510733349021),(1535,1121523315976298665),(1544,1121528814004502732),(1551,1139539913106604205),(1553,11806479192865622130720),(1559,4564002723181297032928555589623839),(1568,123616834470152191827386402),(1575,442398),(1576,120960977551507),(1590,118210788909194),(1592,98416425255046),(1593,1080977166776803382),(1603,1040449725651321031),(1608,123705796829329),(1612,129207784546474),(1613,9298140900131283918875),(1616,14631485530),(1617,187),(1638,968389379210018962),(1639,123709286916241),(1642,1085496717980590253),(1644,8043618171438351753274),(1646,12987016787981905813536),(1655,12765628834750780792858),(1656,940910601039015841510602686524),(1670,12765561280206010277919),(1673,309519165923789313519502458912),(1676,981871590654828571),(1677,9298240006262598221958),(1682,124806650757288),(1683,98967590600871),(1691,1040418382992457758),(1705,11806208974138932191257),(1713,1058470171944280203),(1718,14428987415),(1725,71335294263840300300902575),(1741,159),(1742,7084401006901038776476),(1756,193),(1771,1414215499172503602),(1772,5111761487557965824537955056091168),(1777,5111761502069282085085689812615227),(1786,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x148a07fc6771159 0x2ec25585a716da 0x17ac4f084fd09fe 0x2c0433b87730202) (w 0x16d406e899115da 0x1c4c07d818101fe 0x33432f40bb89b6 0x13a4080810509fa)) (q (w 0x3340688aec819b 0x4a40528085010e 0x13a434080b30c62 0x215445486930cc6) (w 0x2b3402a40a58cee 0x2bbc3be807b0e6a 0xf8400086011322 0x2ffc15e824f0fee))) (q (q (w 0x22a442a80a50682 0x13a42d186810cee 0x19841e6869b063e 0x3ec07f84db0d26) (w 0x3cc10280bb0e26 0x304016803f016a 0x60198069000a 0x22e202ac2b30759)) (q (w 0x27843ed40a58cee 0x15f4080877309fa 0x68429e818b003e 0xc8402640b582be) (w 0x29405a81808177 0x403480bd0e26 0x1d6c45f4001805a 0x2960ae80b880d3)))) (q (q (q (w 0x29444f40b59156 0x2e629b848a814b 0x57400f80bd86fa 0x57465040a5814a) (w 0x2bda052c0b5014a 0x260422b831906aa 0x11d44b08191134e 0x277461140b582be)) (q (w 0x260404c831919e2 0x244c1b2815f0322 0x1bbc03480b51056 0xc8c02a40b598e6) (w 0x874116827a80ab 0x2fe411882250f12 0x21c07740c182b2 0x2fc04c8bea819b))) (q (q (w 0x4dc02a80cd0182 0x1bec4f08a49140e 0x1dcc3bb87750e6a 0x227c29e857d0efa) (w 0x216446988bf119a 0x22c202ac5a3118e 0x14f4139801f01fa 0x22cc08083650342)) (q (w 0x69402988b9114a 0xc640c5405382be 0x99c4f540bf840e 0x19241e684511932) (w 0x3061d984d909aa 0x14240dd8ba108b1 0x1d4c00280250182 0x9605f89810dee))))) (q (q (q (q (w 0x13fc25583cf01b1 0x40404c895b09fa 0x248c05f81a5004a 0x14c05f8913017e) (w 0x29405a868100aa 0x31c42288250804b 0xf3464c826710d2 0x136407e81e909aa)) (q (w 0xe2c2b740538766 0x6c3d040558afa 0xfc41fd847d010e 0xc8418b8241009a) (w 0x6e1b28c231aa6 0x33423e82330441 0x1cac39889771492 0x2ea00dc9910036))) (q (q (w 0x1cd437d8c23019a 0x150c06b801b0efa 0xacc15680550a8a 0x14c49685ed0f6a) (w 0x219c01f8681000a 0x230c1b2892f1252 0x16ac349401b89d2 0x193c129808d054e)) (q (w 0xaa404d89c510d2 0x1f7c18c831b08a2 0x13f427f87b5000a 0x24b42f68bb117d2) (w 0xfc00d81010132 0x230c1b2892f1152 0x9448189351942 0xb400080a5016a)))) (q (q (q (w 0xb34455401b807e 0x2314493803b1286 0xfc00080a50036 0x17f42e282fa8003) (w 0x6e1a8862d0c5e 0x6a012c00114e1 0x90c16a401b8586 0x6c6fa80271236)) (q (w 0x20449281e302ba 0xfc00081a50742 0x8f45a4401b804a 0x134448d83650a7a) (w 0x2494024848b0692 0x9400d8df50102 0x58a00dc001007e 0x14f457b876f13c2))) (q (q (w 0xdac1a4891b081e 0x12401e808102be 0x946fa89250b2a 0x2194000803f0036) (w 0xf1c007401b8002 0x20c02f81ac801f 0x52c37e834c804b 0xe2429882d70c9e)) (q (w 0x924027402d84a2 0x55c0d3823303ee 0xd3201dc085010e 0x1bcc620871f05e2) (w 0x2bb40d481970492 0x2e74304829c807b 0x186409a80b30672 0x19dc026c5bb0ada)))))) (q (q (q (q (q (w 0x2bc5ce404f8742 0x4d41b2831f0c9e 0x14e45c8619165a 0x69402783a10cee) (w 0x56a027c713007e 0x6c0278055893a 0xad40188036809f 0x1a5c0c78d9c8063)) (q (w 0x199c25a84e70c06 0xf3458d86610caa 0x804318405f8aa2 0x280c6288c1f042a) (w 0x17c300841b03f6 0x7ea041c3e10aa2 0x198c6368d270c06 0xf6c34985b10512))) (q (q (w 0xf841d080830b82 0x2bfc5de805e8107 0x6a46b6896e80bf 0x29cc4bb8a1d0ba2) (w 0x1dc201bc0370f6a 0xb6c62086d301c2 0x5440e0819715da 0xb8410740a58566)) (q (w 0x9643df8087043a 0x1cac4bb89950356 0x16ac34d831f0daa 0x215c022808d054e) (w 0x40427e84ff0982 0x54401b82b3014a 0xd741c78283102a 0x9bc15c860d0d6a)))) (q (q (q (w 0x10bc21a863100e2 0xdbc5de85511482 0xc43e988ad17fe 0x1a042d188551166) (w 0x694041805f1162 0x31cc0028677007e 0x13c3898677114a 0x6c02a80330036)) (q (w 0x1c1c3298214806f 0x1e427e8b2509c6 0x18f424f4045896a 0x17cc0ef4045808a) (w 0x2e3c10a814b0126 0x29440a8bfd0196 0xaa4156810101d6 0x169c6ec84ff09f2))) (q (q (w 0x106c24f85b50b52 0x1141e383cb085e 0x22cc42a88ad0d02 0xf8444f88b906ca) (w 0x22cc63980310fa6 0x168c44f88a510aa 0x128c03b40458d02 0x14c4551804317fa)) (q (w 0x13f403d80e70232 0x358c68d84c103d6 0x47c2154043834a 0x13f42978769024a) (w 0x1c65fe83cd096a 0x281c6118b950d41 0x2b43d4879f0e6a 0x17b41b2849f0b6a))))) (q (q (q (q (w 0x5d409080710796 0x2ffc1b780431162 0x1f4c0028045177a 0x22e44598c730062) (w 0x1a04452889f10aa 0x168c01b804f0036 0xcc33b81a5007e 0x27fa018c01b00aa)) (q (w 0xe84382864b0236 0xddc2dd80f1011e 0x3a41d9800f006a 0x2fac29b8046801f) (w 0x2a8c0a5816901ce 0x169c04e848d0c9a 0x18842de851f0202 0x1a407483770a2e))) (q (q (w 0x296418a81768067 0x27429b81e70c9e 0x40410a85a70476 0xddc31085bd0a3e) (w 0x25841b281730766 0x85201bc1a5006a 0x52c0738beb001a 0x274246864d1546)) (q (w 0x188428f81010b4e 0x362de83b306ee 0x375a01bc03708ea 0x1f1418a8aa30d9e) (w 0x1234350809b0c9a 0x147c2d3809d0c9e 0x10e1b283770c42 0xcc01b89131216)))) (q (q (q (w 0x3a401a83b3001e 0xc400d81a5018a 0x2a403a400f807e 0xa342cd83f68067) (w 0x229201bc5bb0586 0xdc33e80338066 0xc40d283a101ee 0x116007801f007e)) (q (w 0x10fc01e85b70215 0x14b456e814b0242 0x215445681a50a62 0x1d9c34c40478552) (w 0x2c043be85b50e6a 0xec01e84ef0dae 0x151402384ab07c6 0x344c3da85370a86))) (q (q (w 0xecc2fa805b0bda 0xd940198855115a 0x227c45980351172 0x2294639801f004a) (w 0x193c24187748067 0x11e29b852519ba 0x13e2e986e10a61 0x15541e6841b0d6d)) (q (w 0x11c027844d1a36 0xd944598d63018e 0x11e5ff889f1172 0x8d42da83ef1375) (w 0x43c27782131602 0xb4255803b007a 0x1ed429b85430a8a 0x11c2fa85ed1a26))))))) (q (q (q (q (q (q (w 0x22e41b28855115a 0x21c44f88b3006a 0x7c0128005010a 0x19f401988a518e6) (w 0x6c007801f008a 0x2492007c03f0062 0x18e43084025818a 0x62016cb790a82)) (q (w 0x22c200cc3770976 0x21e420585d10bce 0x14dc2f5858508de 0x77c35186a104a6) (w 0x544097836d0c72 0x321a019c06b102a 0xee27e84ff096a 0x94201ec48d0d2d))) (q (q (w 0xfb2022c01318e2 0x1cf453d83cd0dca 0xf5c01180ce808f 0x16540ad4023879a) (w 0x15633a80c2809f 0x16e2cc82610cad 0x32420f800702f5 0x17940024069883e)) (q (w 0x1c64c3800480d7 0x1203accd50009 0x18ac002407785ca 0x21e6bd800480f3) (w 0x12046c0a30009 0x49c002408f8d8e 0x10602080048127 0x1201bc0370009)))) (q (q (q (w 0x14c002404d809a 0x16028800480a7 0x2a028c00904bd 0x19f4028400b9a4a) (w 0x26e59f8cee80a3 0x20da016c6370059 0x2df40bc409d9b36 0x1f52051c41f03b2)) (q (w 0x20dc02e81c91922 0x1766dc88bb0372 0x8a052c4550679 0x21c31640238502) (w 0x21e2fe8485082e 0x24541e68af51671 0x1274052841f0bc2 0x2a62ff8612814b))) (q (q (w 0x17a4108897909f9 0x1c20f808d096a 0x102c2f586d0800f 0x23612985e90bc6) (w 0x2ce414f83c90a4d 0x366c01583c3008e 0xf4608869a8057 0x11ec23780a8807b)) (q (w 0xf418f8341040e 0x1ec076403d8c66 0xa6413c404785aa 0x123c2c582d10baa) (w 0x15c050814e815b 0x107c00540a19b72 0x2d3421a8d270d56 0x36e42a6805f050a))))) (q (q (q (q (w 0x17e6cd806e8017 0x186458783390561 0x17e6dc805e80df 0x6342bb806b0799) (w 0x15ac68d804501fa 0x2c4c0518079011e 0x284022c3df0766 0x2312035c0570cee)) (q (w 0x23e6dc88bb001e 0x62c46d809313f5 0x28e46e88eb10ee 0x15c33b809303c9) (w 0xf7c6dc80a30002 0x1ac04780990142 0x15c33b85cf1a6e 0x640f240019b36))) (q (q (w 0x15c0508001005e 0x3e2000c0510cee 0x1fc24683cd07fa 0x16ec00a8583098a) (w 0x28433b83b30002 0x17402f400180ae 0x16c18286dc80bb 0x17e33b80010b32)) (q (w 0x1ae02f80b70b29 0x1fe000867716a6 0x366c41b8095011d 0x23e33e80810d52) (w 0x3364139407f80fe 0x36e4617816104d2 0x230c46980011196 0x22fc0248589013a)))) (q (q (q (w 0x1aa404780950032 0x1fc33e808116a6 0x17203fc8cd0cee 0x53a02ec07f1b36) (w 0x2a3203fcdb9007e 0x572040cdb9007e 0x27ec049c035012a 0x17c2ca86771b72)) (q (w 0x19204cc07f0002 0x25400d40658172 0x26433e86a9006a 0x17c2ca86771b72) (w 0x27f204ec07f0002 0x16546cd809d0126 0x1fc33b800100be 0x34074405f80a2))) (q (q (w 0x3d429e809a801b 0x235c43b800d11b6 0x366c4fd8839012a 0x238c03f867700ae) (w 0x237402f88eb0002 0x244fd400d9b72 0x3a006cdb9001a 0x36e44278093812a)) (q (w 0x346dc80928137 0x27633e86a900ae 0x19f4354809500ad 0x10e02180e88143) (w 0x28441e8d130f16 0xd9404e8d3708e6 0x17c33b80010136 0x366c02b800d00fe)))))) (q (q (q (q (q (w 0x26e33e86a900ba 0x1aa404d80931091 0x36e402b8d9b0cfa 0x10c00d4093801a) (w 0x366c0138843012a 0x60c4a180910d52 0x17433b8db90126 0x3403f800100be)) (q (w 0x2ccc3eb400d80a2 0x378c46b81b5081e 0x6404a88db01ea 0x366c4fd80271072) (w 0x239447180990102 0x17433b80011b72 0x1ac03f4043801a 0x17e00686770002))) (q (q (w 0x244c3f685091655 0x270c025406b909e 0x20618d8319069a 0x211c3e68bb11091) (w 0x64404081a90123 0x7cc0b08d1900d6 0x17c0218db90932 0x11bc2c48d9b0002)) (q (w 0x6404a80490b0a 0x19f4354805d004e 0x20603f8677001a 0x1ae4278c9b00d5) (w 0x74c0d181ff0fbd 0x1cac4bb8107076a 0x20401083250096 0x1614237806b06ca)))) (q (q (q (w 0x9c00c80950092 0x19dc006867d0d52 0x402f8d9b00fe 0x1ac048804300ba) (w 0x366c02f80430002 0x254024858508de 0x1aa402e80270032 0x1fc33b800d0cfa)) (q (w 0x13f406f8ccc8043 0x333c246843909ce 0x1242c280810042 0x9c3548019012a) (w 0x19dc03f8d9b0cfa 0x36028800d00ba 0x166402d83030c45 0x34008808e8033))) (q (q (w 0x16ec03781388023 0x340558db900ae 0x1f3c428402180fe 0x10401b40278702) (w 0x19dc00880090162 0x3402b80211b72 0x2c842c2400980fe 0x8433b84c31582)) (q (w 0x3402b807f0002 0x2641a80018012 0x366c006cdb9007e 0x45400980e48023) (w 0x31424587ff04b6 0x165441a88ab124a 0x440008a710032 0x19418f86228027))))) (q (q (q (q (w 0x29c4009893b0fa6 0x22cc6dc88a10022 0x352009c0011156 0x4043ba809f00e2) (w 0x22a4023853d047a 0x22ac5388925018a 0x4c45c8365106a 0x46dc88a1113e)) (q (w 0xd1c06d8d0c8043 0x5c36789e10112 0x26943e287bb04ae 0x1f40318a890d4a) (w 0x22a43ff80ed0a7a 0x1654458815b0bda 0x215453884550042 0x20d445588b3115a))) (q (q (w 0x227c00988b906ca 0x5e0008db91142 0x24945b780c51151 0x24ec3e982b508fe) (w 0x22ac00988b9002e 0x36e4450889f1166 0x4e6cd8a710002 0x2f4454401780aa)) (q (w 0x227c04a801f006a 0x4c00b80011156 0x2b3c39040218022 0x2ff429685210816) (w 0x163c16b80e3102a 0x123421d80a7072a 0xd645688550792 0x36e43e9847f0529)))) (q (q (q (w 0x1201bc0011166 0x7c01c88a9006a 0x22e41b28037012a 0x227c6dc88a10042) (w 0x11445888ab1166 0x40088013002e 0x1ca002c001189e 0x1cc00240138002)) (q (w 0xc45c40058002 0x25c45480610202 0x22b42e780c50052 0xa8c2f340039166) (w 0xbec00184171676 0xfc33989250052 0x22bc44f8db91142 0x46278001000a))) (q (q (w 0x1da001c00100e6 0x37d454087d30816 0x22e42f6807d009e 0x165401f81510032) (w 0x22c4538808b102a 0x36e4450889f1166 0x313c00080050006 0xe00080730002)) (q (w 0x22c034873f005d 0x40028003012a 0x12442ea40179b36 0x1f40c487d31152) (w 0x7c02a80b71172 0xfc0a88095003a 0x22c40a8003106a 0x227c6dc88a1000a)))))))) (q (q (q (q (q (w 0x366c00080171162 0x292001c00100e6 0x12e442b4005810e 0x3b40808b8909fa) (w 0x72a003c0071152 0x1ffc257853d011a 0x1c00f80051152 0x228444f88b906ca)) (q (w 0x24541e6849d0ad6 0x21c0008455067a 0x160018db9007e 0xa8c2fb8b910bd1) (w 0xd9424e800500f6 0xfc22a833d1172 0x228444f8003106a 0x1600088ab1b72))) (q (q (w 0x22a401e810b008d 0x22ac00280230056 0xcf445c889f1142 0x20d401f8455010e) (w 0x1600080031b72 0x2b414e806d0ae1 0xb4422a833d00ea 0x123c2c582030b0a)) (q (w 0x20d401f8059010e 0x1404580031b72 0x2a414e40078002 0x80c003849d0c66) (w 0x123c04582d10b16 0x20d401f8059000a 0x366c00080031b72 0x1e19e8052800b)))) (q (q (q (w 0x36e4450800308aa 0x160028001113e 0x1400bc03f189d 0x9a002c0011b72) (w 0x52c3ff84a5018a 0x29c400c88b900fa 0xc01f80590fa6 0x22c444f8db91142)) (q (w 0x313c00280010b2a 0x1c00b40058002 0x36e4450800308aa 0x1cc0028001113e) (w 0xc445540038002 0x46dc88a1106a 0x3c01240058006 0x228441a88ab0036))) (q (q (w 0x1400180011b72 0x401240059b36 0x54a007ca71000f 0x1f4c492863f0092) (w 0x1ffc40a83630e9e 0x22cc04588a5007e 0x36e4450889f106a 0x29c400180050002)) (q (w 0x2a007cd9b001e 0x19d400f8db90106 0x2a6c24b85848017 0x82200bcbbf0076) (w 0xcc1978275010a 0xcac31c8a070d42 0x65c0ef813f0de6 0x22e400b810115e2))))) (q (q (q (q (w 0x22b41b987f70016 0x22841b18003114a 0x22c40a81511b72 0x7c000889f106a) (w 0x2b6a005c5cf0cea 0x161421a8ccf0cc2 0x136c01688b913ea 0x227c6dc800b1152)) (q (w 0x7c000808b102a 0x125c3b4400b8cea 0x5c54d81250b0a 0x19841db401786e6) (w 0x16142c48ccf10c6 0xb445c86bf13ea 0x71c5de80171152 0x7c00583e1169a))) (q (q (w 0x440018db90cea 0x22c40a889f001e 0xf32005c001000a 0xdcc1a1841b0902) (w 0xbc00a80a70d56 0x61a00ac3b300f2 0x26dc069818500ce 0x1c7c10e834d0db2)) (q (w 0x1bcc197832b0dd6 0x2bc40cb825504ae 0x7c08487f70e8a 0x22b442a80c506e6) (w 0x5446dc88a106c6 0x1f4c44f808b102a 0x8ac10640178002 0x19fc05b87031172)))) (q (q (q (w 0x205434085a309d2 0x2dc45c40198116 0x22a400c801f0312 0x2c00a88b1002e) (w 0xd8c0a8874f0fa6 0x22c4528835102a 0x46dc88a1113e 0x3c00280110006)) (q (w 0x1400088b2800b 0xf9a002c0131b36 0xc4012400b8002 0x46dc801b1156) (w 0x552007c00b0006 0x19cc49280070092 0x140018001115e 0x227a001c009001e))) (q (w 0x36e402640078002 0x2c02980050002 0x340028001000e 0x328c6cd80130006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h59 h91 h95 h97 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3930,(R u1 Z10 1),(R u1 Z10 1)⟩,Z823,(R u98 Z1829 98),Z2787⟩,⟨⟨Z307,(R (R Z4017 u23 23) u91 91),Z307,Z307⟩,(R u82 Z1103 82),Z2034,Z3071⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1311,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z670,Z1536,(R Z2461 u64 64),Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),Z1893,Z2897⟩,⟨⟨Z344,(R Z4035 u91 91),Z344,Z344⟩,(R u95 Z1166 95),Z2057,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z551,Z4121,Z551,Z551⟩,Z1395,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z722,(R u95 (R Z1600 u91 91) 95),(R u34 (R u18 Z2561 18) 34),Z3828⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3971,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R u98 Z1936 98),Z2948⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,Z1217,Z2103,Z3323⟩,⟨⟨Z612,Z4139,Z612,Z612⟩,Z1440,Z2339,Z3639⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z2681,Z3877⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1058,Z1985,Z3003⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1254,(R u98 Z2152 98),Z3424⟩,⟨⟨Z639,Z4164,Z639,Z639⟩,Z1502,Z2370,Z3716⟩,⟨Z797,Z1789,(R (R Z2747 u119 119) u125 125),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z836 1) 18),(R Z1850 u108 108),Z2794⟩,⟨⟨(R Z323 u23 23),(R Z4022 u23 23),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1114 82),Z2042,(R u59 Z3079 59)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R u82 Z1323 82),Z2230,Z3521⟩,⟨Z695,Z1541,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z910 82),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z353,(R Z4040 u91 91),Z353,Z353⟩,Z1182,Z2063,Z3221⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,Z1404,Z2311,Z3613⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2624,Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3977,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z404,Z4059,Z404,Z404⟩,Z1224,(R Z2114 u97 97),Z3333⟩,⟨⟨(R Z617 u108 108),Z4147,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1455,Z2356,Z3651⟩,⟨Z785,(R u98 Z1736 98),Z2693,Z3895⟩⟩,⟨⟨⟨Z275,Z3998,Z275,Z275⟩,Z1069,(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,Z2170,Z3451⟩,⟨Z650,Z1507,Z2376,Z3735⟩,⟨Z810,(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z862 65) 82),Z1867,(R Z2801 u114 114)⟩,⟨⟨Z331,(R Z4026 u23 23),Z331,Z331⟩,(R u82 Z1121 82),Z2046,Z3112⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,(R u82 Z1332 82),Z2241,Z3560⟩,⟨Z713,Z1547,Z2512,Z3806⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3962,(R Z164 u2 2),(R Z164 u2 2)⟩,Z953,(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨⟨Z378,(R Z4045 u91 91),Z378,Z378⟩,Z1199,Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z592,Z4130,Z592,Z592⟩,Z1413,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R u95 Z756 95),(R u95 Z1635 95),(R (R Z2645 u119 119) u123 123),Z3852⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3981 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),(R u98 Z1950 98),Z2966⟩,⟨⟨(R u1 Z411 1),Z4063,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,(R u34 Z2125 34),Z3341⟩,⟨⟨Z621,Z4155,Z621,Z621⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3682⟩,⟨Z789,Z1751,Z2710,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,(R u18 Z1077 18),Z2013,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u65 Z452 65),Z4083,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1290 18),(R u59 Z2186 59),Z3460⟩,⟨Z654,Z1515,Z2380,Z3756⟩,⟨Z815,(R u34 Z1801 34),Z2762,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3946,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z887 18),Z1882,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z335,(R Z4031 u23 23),Z335,Z335⟩,Z1158,Z2053,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,(R u59 Z1351 59),Z2283,Z3575⟩,⟨Z718,(R u127 (R u95 Z1589 95) 127),(R (R Z2539 u97 97) u114 114),Z3816⟩⟩,⟨⟨⟨Z184,Z3966,Z184,Z184⟩,(R Z969 u91 91),(R u34 Z1918 34),(R u59 Z2916 59)⟩,⟨⟨Z388,(R Z4049 u91 91),Z388,Z388⟩,Z1211,Z2094,Z3317⟩,⟨⟨Z599,Z4135,Z599,Z599⟩,Z1436,Z2330,Z3632⟩,⟨Z777,(R Z1658 u128 128),Z2671,Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3985,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1044 u23 23),(R (R Z1979 u47 47) u55 55),Z2994⟩,⟨⟨(R u1 Z424 1),Z4068,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1236,(R u34 Z2134 34),Z3378⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,(R u95 Z1485 95),Z2365,Z3697⟩,⟨Z793,Z1778,Z2732,Z3904⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4012,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1088 18),Z2021,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,(R u18 Z1302 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3465⟩,⟨Z664,Z1532,(R (R Z2456 u47 47) u64 64),Z3762⟩,⟨Z819,(R u34 Z1813 34),Z2778,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3931,(R u1 Z12 1),(R u1 Z12 1)⟩,Z824,(R u98 Z1837 98),Z2788⟩,⟨⟨Z309,(R Z4018 u23 23),Z309,Z309⟩,(R u82 Z1107 82),Z2039,(R u59 Z3073 59)⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,(R u82 Z1316 82),Z2224,Z3493⟩,⟨Z671,Z1538,Z2476,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),Z1894,Z2898⟩,⟨⟨Z345,(R Z4036 u91 91),Z345,Z345⟩,(R u95 Z1169 95),Z2058,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1399,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z723,Z1606,Z2594,Z3829⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3972,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R u98 Z1937 98),Z2958⟩,⟨⟨Z401,Z4055,Z401,Z401⟩,Z1218,Z2106,Z3325⟩,⟨⟨(R Z613 u108 108),Z4140,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1441 u91 91),Z2341,Z3641⟩,⟨Z782,(R u34 Z1720 34),Z2682,Z3878⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3995,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1059,Z1988,Z3004⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1259,(R u98 Z2160 98),Z3434⟩,⟨⟨Z645,Z4165,Z645,Z645⟩,Z1503,Z2371,Z3726⟩,⟨Z804,Z1790,(R (R Z2748 u119 119) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z838 1) 18),Z1852,Z2795⟩,⟨⟨Z328,(R Z4023 u23 23),Z328,Z328⟩,(R u82 Z1115 82),Z2043,(R u59 Z3081 59)⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,(R u82 Z1325 82),Z2233,Z3524⟩,⟨Z701,Z1542,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z356,(R Z4041 u91 91),Z356,Z356⟩,Z1196,Z2064,Z3222⟩,⟨⟨Z575,Z4127,Z575,Z575⟩,Z1406,Z2320,Z3614⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2630,Z3847⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3978,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R u98 Z1944 98),(R Z2962 u123 123)⟩,⟨⟨Z405,Z4060,Z405,Z405⟩,Z1225,(R Z2115 u97 97),Z3335⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R (R Z1469 u31 31) u61 61),Z2357,Z3661⟩,⟨Z786,(R u98 Z1739 98),(R Z2696 u114 114),Z3896⟩⟩,⟨⟨⟨Z281,Z3999,Z281,Z281⟩,Z1070,(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1282 u91 91),(R u59 Z2173 59),Z3452⟩,⟨Z651,Z1509,Z2377,Z3738⟩,⟨Z812,(R Z1795 u97 97),Z2753,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3943 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z864 65) 82),Z1874,(R Z2802 u114 114)⟩,⟨⟨Z332,(R Z4028 u23 23),Z332,Z332⟩,Z1126,Z2047,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,(R u82 Z1334 82),Z2242,Z3561⟩,⟨Z714,Z1548,Z2525,Z3808⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3963 u23 23),(R Z165 u2 2),(R Z165 u2 2)⟩,Z962,(R u34 Z1910 34),Z2912⟩,⟨⟨Z383,(R Z4046 u91 91),Z383,Z383⟩,Z1200,Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z593,Z4131,Z593,Z593⟩,Z1418,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R u95 Z762 95),(R u95 Z1638 95),(R (R Z2646 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3982 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,Z1955,Z2978⟩,⟨⟨(R u1 Z414 1),Z4064,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1229,(R u34 Z2128 34),Z3343⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,(R u95 Z1474 95),Z2362,Z3684⟩,⟨Z790,Z1764,(R (R Z2721 u55 55) u61 61),(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,(R u18 Z1082 18),Z2016,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z455,Z4085,Z455,Z455⟩,(R u18 Z1296 18),(R u59 Z2190 59),Z3462⟩,⟨Z657,Z1516,Z2381,Z3758⟩,⟨Z816,(R u34 Z1802 34),Z2767,Z3921⟩⟩⟩,⟨⟨⟨⟨Z113,Z3947,Z113,Z113⟩,(R u18 Z890 18),Z1886,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z336,(R Z4032 u23 23),Z336,Z336⟩,(R u95 Z1160 95),Z2054,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,(R u59 Z1357 59),Z2285,Z3582⟩,⟨Z719,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2551 18) 34),Z3823⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,Z970,(R u34 Z1922 34),Z2922⟩,⟨⟨Z392,Z4050,Z392,Z392⟩,Z1212,Z2096,Z3318⟩,⟨⟨Z603,Z4136,Z603,Z603⟩,Z1437,Z2331,Z3633⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2678,Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3986,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1046 u23 23),(R (R Z1982 u47 47) u55 55),Z2995⟩,⟨⟨(R u1 Z426 1),Z4069,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R u34 Z2137 34),Z3385⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,Z1490,Z2367,Z3703⟩,⟨Z794,Z1780,Z2733,Z3906⟩⟩,⟨⟨⟨Z300,Z4013,Z300,Z300⟩,(R u18 Z1089 18),Z2025,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,(R u18 Z1303 18),(R (R Z2218 u108 108) u111 111),Z3467⟩,⟨Z665,Z1533,(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z820,(R u34 Z1814 34),Z2781,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z826,(R u98 Z1838 98),Z2789⟩,⟨⟨Z315,(R Z4019 u23 23),Z315,Z315⟩,(R u82 Z1109 82),Z2040,(R u59 Z3074 59)⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,(R u82 Z1319 82),Z2228,Z3495⟩,⟨Z692,Z1539,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),Z1898,Z2901⟩,⟨⟨Z346,(R Z4038 u91 91),Z346,Z346⟩,(R u95 Z1172 95),Z2059,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4123,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1400,Z2307,Z3596⟩,⟨Z724,Z1620,(R u59 Z2602 59),Z3830⟩⟩,⟨⟨⟨Z194,Z3975,Z194,Z194⟩,(R u82 Z997 82),(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,Z1222,Z2109,Z3327⟩,⟨⟨(R Z614 u108 108),Z4141,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1442 u91 91),Z2343,Z3642⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),Z2690,Z3879⟩⟩,⟨⟨⟨Z244,Z3996,Z244,Z244⟩,Z1064,(R (R Z2005 u111 111) u119 119),Z3007⟩,⟨⟨(R u65 Z441 65),Z4075,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,(R u98 Z2163 98),Z3439⟩,⟨⟨Z646,Z4166,Z646,Z646⟩,Z1504,Z2374,Z3730⟩,⟨Z805,Z1791,(R Z2749 u119 119),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z840 1) 18),Z1854,Z2799⟩,⟨⟨Z329,(R Z4024 u23 23),Z329,Z329⟩,(R u82 Z1119 82),Z2044,Z3085⟩,⟨⟨Z524,Z4110,Z524,Z524⟩,(R u82 Z1328 82),Z2236,Z3525⟩,⟨Z702,Z1545,(R (R Z2487 u108 108) u128 128),Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z361,(R Z4042 u91 91),Z361,Z361⟩,Z1197,Z2070,Z3223⟩,⟨⟨Z586,Z4128,Z586,Z586⟩,Z1407,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3979,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z406,Z4061,Z406,Z406⟩,Z1226,(R Z2116 u97 97),Z3337⟩,⟨⟨Z619,Z4153,Z619,Z619⟩,(R (R Z1470 u31 31) u61 61),Z2358,Z3670⟩,⟨Z787,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3897⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z1074,(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,(R u59 Z2178 59),Z3456⟩,⟨Z652,Z1510,Z2378,Z3739⟩,⟨Z813,(R Z1796 u97 97),Z2755,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3944 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z866 65) 82),Z1880,(R Z2804 u114 114)⟩,⟨⟨Z333,(R Z4029 u23 23),Z333,Z333⟩,Z1156,Z2051,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z536,Z4114,Z536,Z536⟩,(R u59 Z1345 59),Z2247,Z3568⟩,⟨Z715,(R u127 (R u95 Z1583 95) 127),(R (R Z2537 u97 97) u114 114),Z3809⟩⟩,⟨⟨⟨Z172,(R Z3964 u91 91),Z172,Z172⟩,(R Z964 u91 91),(R u34 Z1911 34),(R u59 Z2914 59)⟩,⟨⟨Z384,(R Z4047 u91 91),Z384,Z384⟩,Z1202,Z2091,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z594,Z4132,Z594,Z594⟩,Z1432,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨(R u95 Z767 95),(R u95 Z1640 95),Z2647,Z3861⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3983 u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,Z1958,Z2989⟩,⟨⟨(R u1 Z420 1),Z4065,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1234,(R u34 Z2131 34),Z3352⟩,⟨⟨Z628,Z4157,Z628,Z628⟩,Z1478,Z2363,Z3688⟩,⟨Z791,Z1770,(R (R Z2722 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1083 18),Z2019,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z462,Z4091,Z462,Z462⟩,(R u18 Z1297 18),(R Z2192 u47 47),Z3463⟩,⟨Z659,Z1525,Z2435,Z3759⟩,⟨Z817,(R u34 Z1810 34),Z2768,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R Z900 u2 2) 18),Z1887,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z341,(R Z4033 u23 23),Z341,Z341⟩,Z1161,Z2055,Z3177⟩,⟨⟨Z545,Z4119,Z545,Z545⟩,(R Z1362 u31 31),(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z720,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2557 18) 34),Z3826⟩⟩,⟨⟨⟨Z187,Z3969,Z187,Z187⟩,(R u18 Z971 18),(R u34 Z1923 34),(R u59 Z2928 59)⟩,⟨⟨Z395,Z4051,Z395,Z395⟩,Z1214,Z2100,Z3319⟩,⟨⟨Z605,Z4137,Z605,Z605⟩,Z1438,Z2332,Z3635⟩,⟨Z779,(R u34 (R u1 Z1666 1) 34),Z2679,Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3987,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1052,(R (R Z1983 u47 47) u55 55),Z2997⟩,⟨⟨Z429,Z4070,Z429,Z429⟩,Z1247,(R u98 Z2148 98),Z3395⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1500,Z2368,Z3704⟩,⟨Z795,Z1781,Z2736,Z3907⟩⟩,⟨⟨⟨Z302,Z4014,Z302,Z302⟩,(R u18 Z1094 18),Z2028,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4099,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1305 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3488⟩,⟨Z667,Z1534,(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨Z821,(R u98 Z1826 98),Z2782,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,Z828,(R u98 Z1841 98),Z2793⟩,⟨⟨Z318,(R Z4020 u23 23),Z318,Z318⟩,(R u82 Z1113 82),Z2041,(R u59 Z3075 59)⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,(R u82 Z1322 82),Z2229,Z3496⟩,⟨Z694,Z1540,(R (R Z2483 u108 108) u111 111),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),(R Z1899 u97 97),Z2904⟩,⟨⟨Z347,(R Z4039 u91 91),Z347,Z347⟩,(R Z1178 u119 119),Z2060,Z3220⟩,⟨⟨(R Z564 u91 91),Z4124,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1401,Z2309,Z3604⟩,⟨Z735,(R (R Z1628 u31 31) u64 64),Z2623,Z3831⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3976,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z998 82),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z403,Z4057,Z403,Z403⟩,Z1223,(R Z2112 u97 97),Z3328⟩,⟨⟨(R Z616 u108 108),Z4145,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1447,Z2345,Z3644⟩,⟨Z784,(R u98 Z1735 98),Z2691,Z3881⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3997,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1065,(R Z2006 u111 111),(R Z3016 u114 114)⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,(R Z2166 u108 108),Z3445⟩,⟨⟨Z648,Z4167,Z648,Z648⟩,Z1506,Z2375,Z3733⟩,⟨Z807,Z1792,(R (R Z2750 u119 119) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z859 65) 82),Z1866,(R Z2800 u114 114)⟩,⟨⟨Z330,(R Z4025 u23 23),Z330,Z330⟩,(R u82 Z1120 82),Z2045,Z3091⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,(R u82 Z1329 82),Z2240,Z3553⟩,⟨Z703,Z1546,Z2488,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z950,Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z362,(R Z4044 u91 91),Z362,Z362⟩,Z1198,Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z588,Z4129,Z588,Z588⟩,Z1411,(R Z2324 u111 111),Z3616⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1633 95),(R (R Z2642 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3980,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1010 82),(R u98 Z1949 98),Z2965⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u34 Z2119 34),Z3339⟩,⟨⟨Z620,Z4154,Z620,Z620⟩,(R (R Z1471 u31 31) u61 61),Z2359,Z3680⟩,⟨Z788,Z1746,Z2700,Z3899⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,Z1076,Z2011,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u59 Z2180 59),Z3458⟩,⟨Z653,Z1513,Z2379,Z3741⟩,⟨Z814,Z1799,Z2761,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z886 18),Z1881,(R Z2805 u114 114)⟩,⟨⟨Z334,(R Z4030 u23 23),Z334,Z334⟩,(R u95 Z1157 95),Z2052,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,(R u59 Z1350 59),Z2276,Z3572⟩,⟨Z716,(R u127 (R u95 Z1588 95) 127),(R (R Z2538 u97 97) u114 114),Z3813⟩⟩,⟨⟨⟨Z176,Z3965,Z176,Z176⟩,(R Z967 u91 91),(R u34 Z1917 34),(R u59 Z2915 59)⟩,⟨⟨Z387,(R Z4048 u91 91),Z387,Z387⟩,Z1210,Z2093,(R Z3229 u128 128)⟩,⟨⟨Z597,Z4133,Z597,Z597⟩,Z1433,Z2329,Z3620⟩,⟨(R Z772 u111 111),Z1644,Z2665,Z3866⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3984 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1043,Z1962,Z2992⟩,⟨⟨(R u1 Z421 1),Z4067,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u34 Z2132 34),Z3359⟩,⟨⟨Z630,Z4158,Z630,Z630⟩,(R u95 Z1484 95),Z2364,Z3690⟩,⟨Z792,Z1777,(R (R Z2724 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),Z2020,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z486,Z4093,Z486,Z486⟩,(R u18 Z1299 18),Z2211,Z3464⟩,⟨Z663,Z1529,Z2453,Z3761⟩,⟨Z818,(R u34 Z1811 34),Z2776,(R Z3923 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),Z1892,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z342,(R Z4034 u91 91),Z342,Z342⟩,(R u95 Z1163 95),Z2056,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,Z1394,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z721,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2560 18) 34),Z3827⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3970,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z981 18),(R u98 Z1932 98),Z2946⟩,⟨⟨Z398,Z4053,Z398,Z398⟩,Z1215,Z2102,Z3321⟩,⟨⟨Z608,Z4138,Z608,Z608⟩,Z1439,Z2333,Z3637⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),Z2680,Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,(R (R Z1984 u47 47) u55 55),Z2998⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1248,(R u98 Z2151 98),Z3405⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,Z1501,Z2369,Z3706⟩,⟨Z796,Z1782,Z2745,Z3908⟩⟩,⟨⟨⟨Z305,Z4016,Z305,Z305⟩,(R u18 Z1095 18),Z2031,(R u59 Z3042 59)⟩,⟨⟨(R Z510 u66 66),Z4101,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1306 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3489⟩,⟨Z668,Z1535,(R (R Z2460 u47 47) u64 64),Z3765⟩,⟨Z822,(R u98 Z1828 98),Z2783,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
