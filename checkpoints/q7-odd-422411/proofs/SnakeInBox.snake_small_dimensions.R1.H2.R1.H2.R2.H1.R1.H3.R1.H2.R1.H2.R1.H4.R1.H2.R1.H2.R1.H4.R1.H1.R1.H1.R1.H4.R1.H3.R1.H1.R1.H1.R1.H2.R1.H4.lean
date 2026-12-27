import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2521581 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288703019) (lf 120410819158163) (lf 3424567)) (node (lf 43433863667727) (lf 4094107701) (lf 123709890977997) (lf 3383707)) (node (lf 10671546503) (lf 106115557187741) (lf 1974385) (lf 131954281152576)) (node (lf 10671595665) (lf 119860459298954) (lf 909375) (lf 10671595665))) (node (node (lf 13355786375) (lf 61026184060967) (lf 14832803989) (lf 3178821)) (node (lf 7600770206283894702214) (lf 1515577) (lf 6510338127) (lf 131951059927056)) (node (lf 50029725442067) (lf 4228341791) (lf 8255348787) (lf 138554572243056)) (node (lf 15100747921) (lf 100949364644900102929465414) (lf 3285391) (lf 15100747921))) (node (node (lf 756688309946753158) (lf 35737416622097) (lf 14564368537) (lf 3490145)) (node (lf 5570453523) (lf 101716906541208) (lf 7449944103) (lf 119857237147676)) (node (lf 120409073885339) (lf 1745097) (lf 1693423836420964440) (lf 120409073885339)) (node (lf 3154436103) (lf 62127843434513) (lf 3375385) (lf 3154436103))) (node (node (lf 13624500363) (lf 132503030849681) (lf 120960977617050) (lf 3424627)) (node (lf 117108525703317) (lf 35738222026805) (lf 68727060930637) (lf 119858445107246)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 139104664527069) (lf 10478164998020038606868)) (node (lf 12416589993) (lf 123709085556881) (lf 3227941) (lf 12416589993)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 7852433491) (lf 3391803)) (node (lf 113809185431687) (lf 12148170901) (lf 121510733455517) (lf 3506559)) (node (lf 10330573028832560988180) (lf 139100906021037) (lf 62129722695729) (lf 1687630)) (node (lf 12953313433) (lf 7315529805) (lf 8658067553) (lf 12953313433))) (node (node (lf 11208417415) (lf 91277957943849737030778894) (lf 1777863) (lf 3342661)) (node (lf 10035389090457605750792) (lf 532537) (lf 6375989279) (lf 105563317338136)) (node (lf 32437673615379) (lf 1581121) (lf 1666398940121808978) (lf 32437673615379)) (node (lf 1008893188419813520) (lf 114912858300559) (lf 3416479) (lf 1008893188419813520))) (node (node (lf 1812062219) (lf 35737416572945) (lf 123709622493337) (lf 3424615)) (node (lf 12013723795) (lf 94905178124558541550665754) (lf 1612349146315407398) (lf 138548935098396)) (node (lf 120407194820747) (lf 5302198343) (lf 1024123) (lf 120407194820747)) (node (lf 11678318759) (lf 53331750363153) (lf 3244315) (lf 11678318759))) (node (node (lf 1171471) (lf 1466419) (lf 53332555817045) (lf 3424633)) (node (lf 1677910035) (lf 33539064504349) (lf 139104396091597) (lf 138550143057966)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 139104597278908) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 132505178546321) (lf 3162411) (lf 15637881001)))) (node (node (node (lf 2617319431) (lf 15906218155) (lf 7852433429) (lf 3350935)) (node (lf 96217938911371) (lf 16443220149) (lf 139103322218709) (lf 86871082516496)) (node (lf 12416393353) (lf 139101174472861) (lf 111225898279995991998988336) (lf 1785946)) (node (lf 15101075615) (lf 14832738507) (lf 1056833) (lf 15101075615))) (node (node (lf 22541666230281) (lf 96218744414351) (lf 1728663) (lf 3359067)) (node (lf 14027202705) (lf 35737953542169) (lf 12987084341976450695248) (lf 1245208)) (node (lf 50031738740763) (lf 11806492703664705601584) (lf 1024117) (lf 50031738740763)) (node (lf 160532187676712) (lf 114363102478478) (lf 3547567) (lf 160532187676712))) (node (node (lf 5033517067) (lf 91882494582086001678942224) (lf 104576584825608357357961290) (lf 3375473)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 7584161833) (lf 113260301500446)) (node (lf 6862900449933387776138) (lf 13490512007) (lf 1007675) (lf 6862900449933387776138)) (node (lf 3825541159) (lf 114912858316945) (lf 3359007) (lf 3825541159))) (node (node (lf 43431850270727) (lf 3959840787) (lf 68725718605853) (lf 3539321)) (node (lf 2080563219) (lf 68723839311925) (lf 131957301805228) (lf 123157785346106)) (node (lf 10551960982613777399830) (lf 15638012041) (lf 1056891) (lf 10551960982613777399830)) (node (lf 32438747488267) (lf 8855446076609772716176) (lf 3408175) (lf 32438747488267)))) (node (node (node (lf 2617434119) (lf 15906218125) (lf 14295916693) (lf 3473729)) (node (lf 113810124955783) (lf 1396149973103820838) (lf 139103053652125) (lf 113259361976336)) (node (lf 17044376608787) (lf 532543) (lf 132506990739664) (lf 131956428636256)) (node (lf 12953297041) (lf 15906513101) (lf 3162371) (lf 12953297041))) (node (node (lf 110511187370119) (lf 96218677297294) (lf 6510288981) (lf 3318163)) (node (lf 1812111379) (lf 106115288703129) (lf 15101305041) (lf 95667980976156)) (node (lf 120407194837147) (lf 12953526449) (lf 139104664330421) (lf 120407194837147)) (node (lf 12081004712) (lf 53331750412365) (lf 3522833) (lf 12081004712))) (node (node (lf 11476787339) (lf 97318524493969) (lf 121510733439131) (lf 3506545)) (node (lf 10182981059645284720658) (lf 103366643761306) (lf 132506789159081) (lf 131951999451166)) (node (lf 33537051025429) (lf 5973352521) (lf 114852675792889672658419804) (lf 33537051025429)) (node (lf 11879653543) (lf 132506252353743) (lf 3490079) (lf 11879653543))) (node (node (lf 25840603750411) (lf 102816485367955) (lf 53332555702301) (lf 3416479)) (node (lf 87421443301511) (lf 68723570745373) (lf 7584210991) (lf 113262583201856)) (node (lf 10671579279) (lf 50033081278475) (lf 1007727) (lf 10671579279)) (node (lf 102816082649227) (lf 6107586579) (lf 3522863) (lf 102816082649227))))) (node (node (node (node (lf 141838208024582) (lf 4094009387) (lf 14698569875) (lf 3506487)) (node (lf 81605370723237347941498886) (lf 7852236853) (lf 139103322218715) (lf 3408255)) (node (lf 711652314142883974) (lf 139101174472891) (lf 62129856913489) (lf 138551351017536)) (node (lf 12953313437) (lf 1679437) (lf 778303) (lf 12953313437))) (node (node (lf 10134610055) (lf 91277957943850287122169894) (lf 16443416725) (lf 3227973)) (node (lf 7600842263877932630150) (lf 4362543157) (lf 6510338079) (lf 138548129792016)) (node (lf 32437539397643) (lf 516143) (lf 7852548179) (lf 32437539397643)) (node (lf 15101075609) (lf 100949364644900102929465358) (lf 3293443) (lf 15101075609))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 15101272265) (lf 3514795)) (node (lf 10403094675) (lf 105565532782744) (lf 7449894951) (lf 123155772080156)) (node (lf 102815008776339) (lf 1745101) (lf 1693423836420964408) (lf 102815008776339)) (node (lf 385063) (lf 62128917192781) (lf 3424537) (lf 385063))) (node (node (lf 24740957888523) (lf 132504104607917) (lf 120960977551514) (lf 3252619)) (node (lf 954862087519248530) (lf 35738222026797) (lf 68727060930605) (lf 123156980039726)) (node (lf 10478164998020038606860) (lf 14564270279) (lf 139104127525053) (lf 10478164998020038606860)) (node (lf 11879653513) (lf 132505178579089) (lf 3260709) (lf 11879653513)))) (node (node (node (lf 9799024774) (lf 7315234829) (lf 6241853525) (lf 3506491)) (node (lf 96217938927759) (lf 16443154611) (lf 139103053766861) (lf 3539327)) (node (lf 10330573028832560988168) (lf 139100906021021) (lf 62129454063665) (lf 131955220676686)) (node (lf 15100797081) (lf 5436448781) (lf 8658067521) (lf 15100797081))) (node (node (lf 13356032135) (lf 97318524510375) (lf 14564253847) (lf 3359055)) (node (lf 9731956873) (lf 3825541145) (lf 1843297) (lf 113259898847256)) (node (lf 50029859659795) (lf 35738222010417) (lf 1666398940121808946) (lf 50029859659795)) (node (lf 1008911880251736216) (lf 113813078204559) (lf 3449251) (lf 1008911880251736216))) (node (node (lf 2885804043) (lf 62126769446953) (lf 123709622395033) (lf 3457383)) (node (lf 12013756563) (lf 94905178124558541550600218) (lf 1908841) (lf 95668115193886)) (node (lf 120409073901723) (lf 5302181895) (lf 8389615707) (lf 120409073901723)) (node (lf 11275657350) (lf 62128917192721) (lf 3391773) (lf 11275657350))) (node (node (lf 17043571204107) (lf 3959857203) (lf 53332555817037) (lf 3449251)) (node (lf 17044108140551) (lf 33539064438813) (lf 139104396091565) (lf 105565599039546)) (node (lf 1302559) (lf 15638077641) (lf 139104060407996) (lf 1302559)) (node (lf 15637749897) (lf 132506252353681) (lf 3244331) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 14564368595) (lf 3375425)) (node (lf 113810124955787) (lf 16443154581) (lf 139103322218701) (lf 95667175669776)) (node (lf 14564139161) (lf 9298010295745849426076) (lf 111225898279995991730552880) (lf 131956025983066)) (node (lf 10537345169) (lf 15906480331) (lf 8657969249) (lf 10537345169))) (node (node (lf 40133852274697) (lf 96768768688294) (lf 1630359) (lf 3391835)) (node (lf 7674638247921714299016) (lf 4362543157) (lf 12987084341976450662480) (lf 131951596797976)) (node (lf 85232590957988797898440714) (lf 11806492703664705568816) (lf 958549) (lf 85232590957988797898440714)) (node (lf 1417385) (lf 114363102445710) (lf 3383707) (lf 1417385))) (node (node (lf 11476770955) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3441009)) (node (lf 15944596496403) (lf 102816351084699) (lf 7584161865) (lf 119857371365406)) (node (lf 8043492070650799079562) (lf 13893165191) (lf 8255135803) (lf 8043492070650799079562)) (node (lf 3825606697) (lf 123709085573321) (lf 3408159) (lf 3825606697))) (node (node (lf 25840603766799) (lf 483379) (lf 68725987057749) (lf 3187075)) (node (lf 2080563207) (lf 68723839311917) (lf 138554371571884) (lf 1523770)) (node (lf 10551960982613777399822) (lf 8560262142083443769480) (lf 1056879) (lf 10551960982613777399822)) (node (lf 1342097980676988938) (lf 1728595) (lf 3440943) (lf 1342097980676988938)))) (node (node (node (lf 9597689991) (lf 1433647) (lf 14832836821) (lf 3506497)) (node (lf 113811198697607) (lf 1396149973103820822) (lf 8265136760400524181660) (lf 119856431841296)) (node (lf 17044376608779) (lf 4362592303) (lf 132506990739632) (lf 138553498501216)) (node (lf 15100780689) (lf 15906611405) (lf 3187075) (lf 15100780689))) (node (node (lf 92919001391241) (lf 1450033) (lf 6510288969) (lf 3375457)) (node (lf 3422724115) (lf 106115288604825) (lf 15101272273) (lf 102265050841116)) (node (lf 102814874558611) (lf 106115490054320) (lf 16913440948) (lf 102814874558611)) (node (lf 1368103) (lf 53331750412361) (lf 3178773) (lf 1368103))) (node (node (lf 13624270987) (lf 132503030849705) (lf 121510733373595) (lf 3539313)) (node (lf 10182981059645553156114) (lf 846779546229620890) (lf 16108036264) (lf 138549069316126)) (node (lf 51129237069845) (lf 7047094345) (lf 114852675792889672658419772) (lf 51129237069845)) (node (lf 12416524455) (lf 123709085573265) (lf 3522847) (lf 12416524455))) (node (node (lf 43432789794827) (lf 12081062034) (lf 68725987057693) (lf 3441021)) (node (lf 10671562903) (lf 95509714816837451367415836) (lf 909391) (lf 119859653066816)) (node (lf 10671546511) (lf 120410416455883) (lf 1007711) (lf 10671546511)) (node (lf 95669055742090) (lf 1522266157712302098) (lf 3211569) (lf 95669055742090))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 119860996235410) (lf 3522871)) (node (lf 113809185431691) (lf 12416622771) (lf 123709890977949) (lf 3441023)) (node (lf 1253401) (lf 103916399665309) (lf 62129856913457) (lf 119860592590926)) (node (lf 15100797085) (lf 5436448843) (lf 14093889000143992897598) (lf 15100797085))) (node (node (lf 11208351879) (lf 91277957943850287122169870) (lf 14564352199) (lf 3260741)) (node (lf 26939175837705) (lf 4362543145) (lf 6376087631) (lf 85772107743256)) (node (lf 50029725442059) (lf 516127) (lf 7852548147) (lf 50029725442059)) (node (lf 15101075601) (lf 100949364644900102929432590) (lf 3326211) (lf 15101075601))) (node (node (lf 900812294652559497) (lf 62125695688721) (lf 15101272217) (lf 3539297)) (node (lf 12013707411) (lf 1531963) (lf 1612349146718289958) (lf 1277980)) (node (lf 120407194820755) (lf 14228750536) (lf 1693423836420833336) (lf 120407194820755)) (node (lf 319495) (lf 53331750395921) (lf 3490073) (lf 319495))) (node (node (lf 918828891648401546) (lf 132504104607913) (lf 120410617757850) (lf 3375481)) (node (lf 1237015) (lf 35738222026781) (lf 1639371844329504812) (lf 1425454)) (node (lf 10478164998020038557708) (lf 15638012103) (lf 139104597410012) (lf 10478164998020038557708)) (node (lf 15637815465) (lf 132506252353737) (lf 3309861) (lf 15637815465)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 7852499029) (lf 3522875)) (node (lf 113810124972175) (lf 12685090997) (lf 121510733389981) (lf 83572547584016)) (node (lf 10330573028832560971784) (lf 139101174472885) (lf 111225898279995991999184976) (lf 138552290541646)) (node (lf 12953313425) (lf 7315628109) (lf 1056881) (lf 12953313425))) (node (node (lf 7305658333200028598407) (lf 97318524510351) (lf 1728711) (lf 3490127)) (node (lf 11879456911) (lf 466985) (lf 106390194929471084095537232) (lf 119856968712216)) (node (lf 32437673615371) (lf 96718788228421268288241712) (lf 1666398940121677874) (lf 32437673615371)) (node (lf 1008911880251736208) (lf 114363102478534) (lf 3482023) (lf 1008911880251736208))) (node (node (lf 5033287691) (lf 62125695639569) (lf 1794139) (lf 3244397)) (node (lf 14161240211) (lf 94905178124557991190806554) (lf 925801) (lf 102265185058846)) (node (lf 120409073868947) (lf 13893181639) (lf 8389615675) (lf 120409073868947)) (node (lf 1384489) (lf 123709085573325) (lf 3490077) (lf 1384489))) (node (node (lf 43431850270731) (lf 434227) (lf 68725987057755) (lf 3473785)) (node (lf 2080579607) (lf 68723570860061) (lf 139104127393965) (lf 113262180548666)) (node (lf 17044242358287) (lf 14027399305) (lf 1139544861982818492) (lf 17044242358287)) (node (lf 1400875) (lf 8265082710607389065360) (lf 3309867) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 14832804051) (lf 3408193)) (node (lf 113811198697611) (lf 9002857885867424759956) (lf 139103322218653) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 9298023808193998979228) (lf 132507057856689) (lf 138553095848026)) (node (lf 12953297049) (lf 13758980237) (lf 8657969217) (lf 12953297049))) (node (node (lf 84122371432583) (lf 96768768688270) (lf 118761350283414) (lf 3490139)) (node (lf 1204243) (lf 4362543145) (lf 12987084341976316444752) (lf 138548666662936)) (node (lf 87421711769739) (lf 12953559225) (lf 958517) (lf 87421711769739)) (node (lf 1482921) (lf 113813011087502) (lf 3244303) (lf 1482921))) (node (node (lf 13624254603) (lf 132503030849709) (lf 104576584825608357357895706) (lf 3457393)) (node (lf 29139004497941) (lf 103366643826858) (lf 7584161833) (lf 123155906297886)) (node (lf 8043618171440365453450) (lf 113263121064070) (lf 2072701) (lf 8043618171440365453450)) (node (lf 7046832169) (lf 132505178595529) (lf 3440927) (lf 7046832169))) (node (node (lf 43432789811215) (lf 417811) (lf 53332555767837) (lf 3375485)) (node (lf 87421443301523) (lf 68723839311901) (lf 925807) (lf 131953878499386)) (node (lf 10551960982613777367054) (lf 1663051) (lf 1056863) (lf 10551960982613777367054)) (node (lf 1342104577746755594) (lf 6107603027) (lf 3457327) (lf 1342104577746755594)))) (node (node (node (lf 10134560903) (lf 26941189349391) (lf 16443449557) (lf 3522881)) (node (lf 113811198828687) (lf 1396149973103722518) (lf 9298167940976408625308) (lf 123154966773776)) (node (lf 32437673631771) (lf 4362592287) (lf 132506990543024) (lf 1966192)) (node (lf 15101075613) (lf 15906480269) (lf 3219847) (lf 15101075613))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 6510288921) (lf 3408225)) (node (lf 1812127763) (lf 105565532881064) (lf 123709823844560) (lf 105563585773596)) (node (lf 102814874558603) (lf 178126521466952) (lf 16443408564) (lf 102814874558603)) (node (lf 3154452519) (lf 62128917192783) (lf 3277077) (lf 3154452519))) (node (node (lf 11476885643) (lf 106114751783057) (lf 120410684874907) (lf 3359091)) (node (lf 86321931657363) (lf 102816283967642) (lf 15638003880) (lf 105564793733166)) (node (lf 51131384569877) (lf 5436416009) (lf 114852675792889672658288700) (lf 51131384569877)) (node (lf 11342766217) (lf 132505178595473) (lf 3178789) (lf 11342766217))) (node (node (lf 25840603750407) (lf 1482805) (lf 105181121517887267174711324) (lf 3539325)) (node (lf 10268893319) (lf 106115557187765) (lf 909359) (lf 123158187999296)) (node (lf 87421510402190) (lf 120410416439435) (lf 1007679) (lf 87421510402190)) (node (lf 102266125508746) (lf 14698586323) (lf 3359031) (lf 102266125508746))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 1744981) (lf 3359035)) (node (lf 96216999387271) (lf 12685058227) (lf 139103053766869) (lf 3473791)) (node (lf 10330573011789929414664) (lf 139100906021045) (lf 62129856716849) (lf 123159127523406)) (node (lf 10671562897) (lf 6241787981) (lf 1056893) (lf 10671562897))) (node (node (lf 13355835527) (lf 91277957943850287122137102) (lf 1777875) (lf 3293509)) (node (lf 10035389090457605750796) (lf 4362543129) (lf 6376087583) (lf 95667712540696)) (node (lf 50031738724379) (lf 4228243487) (lf 7852417075) (lf 50031738724379)) (node (lf 864778000343957648) (lf 114912858300615) (lf 3350935) (lf 864778000343957648))) (node (node (lf 1006739467) (lf 62126769446957) (lf 14564270233) (lf 3359079)) (node (lf 10403111059) (lf 94905178124558541550665770) (lf 1612349146718060582) (lf 131951865233436)) (node (lf 102815008776331) (lf 1630279) (lf 1693423835615526968) (lf 102815008776331)) (node (lf 96218610196615) (lf 62128917192777) (lf 3522841) (lf 96218610196615))) (node (node (lf 918828892453707914) (lf 132504104607889) (lf 1810525) (lf 3408249)) (node (lf 17044108140563) (lf 68723839311931) (lf 1639378441399271468) (lf 131953073193006)) (node (lf 14832345237) (lf 13490512009) (lf 139104597409980) (lf 14832345237)) (node (lf 12416524425) (lf 123709085524113) (lf 3326245) (lf 12416524425)))) (node (node (node (lf 1006706695) (lf 12684992683) (lf 6241820693) (lf 3277117)) (node (lf 113811198713999) (lf 16443187381) (lf 139103053766813) (lf 85771570872336)) (node (lf 12416393367) (lf 139101174472877) (lf 111225898279995991999184944) (lf 123159932829786)) (node (lf 15100797073) (lf 14027432139) (lf 1056865) (lf 15100797073))) (node (node (lf 13745036271623) (lf 97318524477583) (lf 14161600663) (lf 3293523)) (node (lf 14026940559) (lf 466969) (lf 12987084341976450695256) (lf 123155503644696)) (node (lf 50029859659787) (lf 11806492703664705601592) (lf 2007157) (lf 50029859659787)) (node (lf 1008911880117485712) (lf 936862535504150670) (lf 3514795) (lf 1008911880117485712))) (node (node (lf 2885902347) (lf 62126769446929) (lf 51133398212635) (lf 3309933)) (node (lf 14161436819) (lf 103916399648939) (lf 7584161865) (lf 105563719991326)) (node (lf 120409073868939) (lf 113812943986823) (lf 1007707) (lf 120409073868939)) (node (lf 3288670247) (lf 132505178595533) (lf 3522845) (lf 3288670247))) (node (node (lf 17043571204103) (lf 3959857203) (lf 53332555816989) (lf 3506553)) (node (lf 1677910023) (lf 35738221977629) (lf 138554573168844) (lf 119859250413626)) (node (lf 10551816850382935736334) (lf 15638143177) (lf 1139544861982818492) (lf 10551816850382935736334)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 3359023) (lf 32438747504683)))) (node (node (node (lf 4764852231) (lf 15906349229) (lf 16443416787) (lf 3440961)) (node (lf 96217938911367) (lf 3825623063) (lf 139103053717661) (lf 105562780467216)) (node (lf 1269787) (lf 4362592315) (lf 132507057660081) (lf 1835104)) (node (lf 15100780697) (lf 14832771277) (lf 8657838145) (lf 15100780697))) (node (node (lf 110510650499207) (lf 96768768655502) (lf 1777753) (lf 3244381)) (node (lf 1543675923) (lf 4362543129) (lf 15101305049) (lf 86871887822876)) (node (lf 102815008792731) (lf 12953559217) (lf 68727329169461) (lf 102815008792731)) (node (lf 1482925) (lf 1712209) (lf 3490065) (lf 1482925))) (node (node (lf 10403045515) (lf 106114751783081) (lf 121510733439179) (lf 3482023)) (node (lf 46731190542357) (lf 103366643826842) (lf 62129453998121) (lf 1294366)) (node (lf 1286173) (lf 5973286983) (lf 68727329235005) (lf 1286173)) (node (lf 7046766601) (lf 114912858284177) (lf 3473695) (lf 7046766601))) (node (node (lf 43433863553039) (lf 3959840787) (lf 68725987057741) (lf 3391869)) (node (lf 10268893331) (lf 68723570810909) (lf 7584211023) (lf 138550948364346)) (node (lf 10671579287) (lf 50033081294923) (lf 1056831) (lf 10671579287)) (node (lf 102816082665643) (lf 50033483997203) (lf 3506479) (lf 102816082665643)))) (node (node (node (lf 11208302727) (lf 26941189316623) (lf 16443482325) (lf 3547567)) (node (lf 6420178585566483398790) (lf 1396149972701069334) (lf 6510338139) (lf 1179664)) (node (lf 50029859676187) (lf 516155) (lf 132506722107568) (lf 2064508)) (node (lf 12953264273) (lf 1695823) (lf 3227907) (lf 12953264273))) (node (node (lf 110512261177481) (lf 35737416622121) (lf 15101272277) (lf 3440993)) (node (lf 5570256915) (lf 105565532881048) (lf 7047241767) (lf 113260167282716)) (node (lf 120407060603019) (lf 1679561) (lf 7852597337) (lf 120407060603019)) (node (lf 335911) (lf 53331750412305) (lf 3326229) (lf 335911))) (node (node (lf 13624369291) (lf 132504104607919) (lf 120960977617098) (lf 3391859)) (node (lf 117108257235091) (lf 1548349) (lf 1941613) (lf 113261375242286)) (node (lf 10478020865789331144716) (lf 7047028745) (lf 114852675792889672121417788) (lf 10478020865789331144716)) (node (lf 15637749927) (lf 132506252353741) (lf 3195173) (lf 15637749927))) (node (node (lf 43432789794823) (lf 7852171315) (lf 123709890978005) (lf 3359103)) (node (lf 10671546515) (lf 106115557187757) (lf 7449731119) (lf 1572928)) (node (lf 10671595673) (lf 113263389532298) (lf 909407) (lf 10671595673)) (node (lf 102266259726474) (lf 14295916691) (lf 3408183) (lf 102266259726474))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b76122824f0db9 0x1b7434982430d2d 0x1b761b483448d27 0xec2391c3b70761) (w 0x1b9a392c3b506c2 0x191a393c4f509fa 0x1a042e846478d02 0x5c4394c6130ba3)) (q (w 0x1cb633585f28e57 0x1aca397c6810c25 0x1872398c719087a 0x16bc30d461d8b62) (w 0x19a2399c5d90666 0x1cde30b87358cd6 0x194a39cc3330a86 0xcca39dc6690cd6))) (q (q (w 0x4c4378473d849e 0x1d0622383448e7f 0x18fa2f7c6810bdd 0x12cc3a1c6690cd6) (w 0x12ca3a3c5450e8b 0x13342a047498946 0x1d362e8863a8e97 0x1d3e2d9867f0b09)) (q (w 0x19fa3a8c6810cc9 0x161431d87538d02 0x181a3abc4b30eab 0x19ac30b46078d02) (w 0x192e2d6864a8eb3 0x16143a9c7530cc9 0x1d463a885fc8eb7 0xecc3aec38f0db9)))) (q (q (q (w 0xf441eb83448ebf 0xf5e2d885da87a3 0x139c31186630c99 0x190c2db44e7867a) (w 0x1d860e182228b6f 0x1b1a3b1c2430665 0x16123b2c71308de 0x16c434546898d12)) (q (w 0x175a2edc5db0b0a 0x1b1a3b3c5f50cae 0xf2c259476985ca 0x1db609881728ed7) (w 0x1b4a3afc75f0769 0x1b523b7c49f0946 0x1dbe3b7870f094e 0x13723b8c2a90531))) (q (q (w 0x1cec287477386ca 0x3b40ba450f8a8e 0x8442b3473b864a 0x181c3094775841e) (w 0x16842f181b08eef 0x166c2f481f28bc7 0x1684312833c8ef3 0x1c0c18086f68b43)) (q (w 0x1dee15c81b88c4b 0x1baa3bec2bb04a6 0x189631283110616 0x18f23bfc1f90015) (w 0xcc23c0c6770cf2 0x190c3204783862e 0x18b23c3c61b0f0b 0xc340dc462d8c86))))) (q (q (q (q (w 0x1e2e2d586008f13 0x18523c6c74d0961 0x2a3c7c6770cf2 0x18c209ec13b027a) (w 0x1e4631d86318d02 0x174c3c9c6790c11 0x6c43bc85dc8f2b 0xcf42d386288ef3)) (q (w 0xf4c1a247978bce 0x1a142c247998902 0x124c24883448d0b 0x1dee15d877a8f37) (w 0x1e76245837b08c5 0x1c123a0c4410e81 0x1c123cfc6e1013a 0x17d23d0c00b0126))) (q (q (w 0x186411387a38b5a 0x2c04987068f4b 0x1ea61d584348f4f 0x1eae383809d0dc5) (w 0x2a3d6c3cd0689 0x17f23d7c1450292 0x1cdc2a247b18d02 0x1ed63d886128f67)) (q (w 0x16bc30147b7853a 0x17523dcc5d9053a 0x1ee40b747bb8f16 0x144c2d8865a82df) (w 0x17d432b86868cb7 0x195e11385f58b0a 0xd123dec5b10bf1 0x19e433b47bf8916)))) (q (q (q (w 0x17662d785d88f83 0x12c23e1c2a90df9 0x6e22d7c5af0c82 0x94c0dc47c584ae) (w 0x1f2604e82348f8f 0xcf23e5c5490ab9 0x13dc36847cd8c42 0x169c2f347cf8db2)) (q (w 0x50c00545a78362 0xdf423145e7828e 0x1f1e12b87c68fa3 0xbfc19d820d05a9) (w 0x1f5617e81b88fa7 0x16762ce85df0361 0x18ea2efc30305ad 0x24436f47d78bde))) (q (q (w 0xe441bf47d98126 0x1f76048817c8fb7 0x2740be47df828e 0x1f8e12f833a8fc3) (w 0xa7c16487930bfd 0x1f9e3d283308fcb 0x18ec315c6810c55 0x1e6a1d2c3a50d03)) (q (w 0x19e431947e987ca 0x1fae1a683b28c67 0x1dca396c72d0c01 0x8dc1d9877383be) (w 0x1fbe1be845e8fdb 0x1fc617382e50d91 0x1614198872f0cfd 0x1cbe2a482f50cff)))))) (q (q (q (q (q (w 0x1ae635c82f50dd1 0x1fce36282f50e3d 0x5d2263c4cd098d 0x1c5a399c31d0e66) (w 0x38a3fac6d70946 0x7e411a47f78512 0x13723fdc0950ff3 0x1ff628e851b06d6)) (q (w 0x5d23ffc4f50e39 0xdbc28f48018bb6 0xe3c1f8480386d2 0xda61d983b506d2) (w 0x1c3a1f8c5ad0ca9 0x2016361871b08e2 0xafe16181b5057d 0xb0e0d981b70581))) (q (q (w 0xcca403c2410665 0x15fc2ba82410f4a 0x32c13d48098b06 0x1982405c2d505b2) (w 0xe3c1c046618cd6 0x1dba407c3b5101b 0x6cc18a81370282 0xb5416e828d057a)) (q (w 0x146c1cc84f29023 0x20560f488138a3e 0xe6440bc4dd0a3d 0x20663fe84f3067e) (w 0x1c1440dc3530765 0x20760a585e70f3e 0x2c1a9809b0765 0x12843b786d1029a)))) (q (q (q (w 0x128424f881d0946 0xd4c407481d8436 0x52c2f3879f0e0a 0x7ec10d881d0dae) (w 0x128c250849f00ba 0xc540bf86d6903b 0x128c40e82d7051a 0xaf240ec2bf0e2e)) (q (w 0x119240fc1b3036e 0x2743edc4610fb6 0x208e10d879f1043 0x76c0fd82370dae) (w 0xb4c15e800903c2 0x2074142827b019e 0x1c5c25184a1093e 0x10b41da42bd903e))) (q (q (w 0x1dbc368881d88ca 0x5f23b7c4a30942 0x18402c876f01f6 0x207c15e81fd00ba) (w 0xafa15ec717057e 0x1c22087c17d021e 0x55421a845d076a 0x76c0e580070056)) (q (w 0x76c0e441558472 0x207e1a9802c8edf 0x207c00581450e21 0x127c0aa87090ede) (w 0x44415e87170942 0xafc07d811302fe 0x50c142827a8223 0x52438841559022))))) (q (q (q (q (w 0x1c5c24f81550222 0x202434d4111857a 0x1bec3cf808d0386 0x1a4250849f0e0a) (w 0xaf604c800a82ab 0x1dbe38b84a10e12 0x552408c11100ae 0x1c5c1508811028a)) (q (w 0x44c3d441118222 0xafc07f840308ca 0x4440878093057a 0xaf63c7832e8227) (w 0x1e3e23d82f50f96 0xafc0bf85310d7e 0x160c2ba86f90e1a 0x20220bfc4a10542))) (q (q (w 0x1a6c37d87a98386 0x27404681130dc2 0x444087806902fe 0x43e38b849f0542) (w 0xeac088c7410869 0x100c07b846506f6 0x160c2ba878e8227 0x128c08786d682ff)) (q (w 0xff41a2410f8e2e 0x1e3e3a184b48dc3 0xeac24e841b0869 0x100c232846106f6) (w 0x151a24ec0ff028a 0x128438448118cca 0x209e07f800a904b 0x5f41be88298202)))) (q (q (q (w 0x147438e482b88ca 0x12d426f83b70796 0x1b1434f847b0ab2 0x19dc31f857b0aea) (w 0x199c33485a90b56 0xa8429885750a8a 0x43c0c683390306 0x1c5c21e87f50e2e)) (q (w 0xa1414682d68cd3 0x199e3e08666905b 0x43c0c486690d61 0x60c24e410f8fea) (w 0x19a604980990016 0x20aa087c10f0e3d 0x10d2415c17d0862 0x6e2417c36908ba))) (q (q (w 0x8dc11c81f703c2 0x20ce39682989063 0xb7441ac20f03f5 0x16441a483785ae) (w 0x1c3a41ac2d705ba 0x166241cc707094a 0xc2ee883b8ce6 0x14cc2a2483d8362)) (q (w 0x1b340468694907f 0x10f42a246cd8dda 0x1a7c40486fe9083 0x1c24388808d0cd2) (w 0x1c5c250849f00d2 0x202638b84a30dae 0x1f6a32fc6790cbd 0x2c0a288438806))))))) (q (q (q (q (q (q (w 0x129404880970e1e 0x1b8e3d586e3073e 0x2c0a284031045 0x1f643cf86df012e) (w 0x15143a882988dbf 0x1a9c068843d04d2 0x1274089846102ce 0x14c40a280ff0806)) (q (w 0x27404c86e90016 0x12843cf87d90dbe 0x20243fa86e3093e 0x1b920b3c5830aea) (w 0x128436f849d813a 0x70c3fa86e3093e 0x1974295416782ce 0xabc357465d8b66))) (q (q (w 0x1b42353c7c30312 0x62435546af8dbe 0xaa437f46df8df2 0x1c4436b86690ea3) (w 0x127c25084a30e12 0xa0b3c1670e2e 0x7f22ccc59b0b32 0x8e411b859b841a)) (q (w 0xcbc3bb82ca8cd3 0x160c2bd857505ce 0x1aec298817e8f3f 0x1bfc154871f0f3e) (w 0x166c107833b0e2e 0x166e08781ed03fa 0x2c40d7825f06d1 0x117421a859b046a)))) (q (q (q (w 0x2c1a983b50766 0x5240a581450272 0x59c4158177022e 0x207c1b680448163) (w 0xc4c19d40458392 0x7260d981b504ca 0x72408083dd0089 0x51400583530766)) (q (w 0x2c408781490296 0x20aa022c1670306 0x63441740b182ce 0x2c0808353076a) (w 0x2c40a48145008a 0xaa40bf404582ce 0x1c5c37f86c50a62 0x20ac02281390e3e))) (q (q (w 0x1174088404582ce 0x2c1a983b506f6 0x3ec0be8149028a 0x1182022c167008a) (w 0x209438b40b18296 0x2c0308464821f 0x116022810e82cf 0x20e424f84a10e09)) (q (w 0x5fe24f8710821f 0x1fd402283138e2e 0xda61ea8344808b 0x160c2bd82730599) (w 0x166e0e1822886db 0x21022d8c5b10c19 0x10f43c7860d855e 0x1bec15481548f1f))))) (q (q (q (q (w 0x3ec0be818902ab 0x11ec2ac479f893e 0x9cc16e86f08f57 0xaa419947c384d2) (w 0x202626685468fb3 0x8e22d6c5ad0c31 0x207a411c1bb03da 0x19520f1c1d903c6)) (q (w 0xb7c2b445ad8b5a 0x183416486558a5e 0x16cc2d486650c12 0x15ec2ba85fd0bfe) (w 0xaa4367481f8b06 0x1efe24387be905f 0x1ebc232483988be 0x5f23d7c42d06a2))) (q (q (w 0x1192420c4590862 0x166a422c14d0806 0x1dd22cdc5830afe 0x14f2423c1b70a7a) (w 0x1ed414d4849883a 0x3dc21a484b865e 0x211c0fd484d8e82 0xb64183827a909f)) (q (w 0x14bc2b44851906a 0x534230485388ce 0x215e1a9800a90ab 0x10b41a687bf0fdd) (w 0x1efa42cc37d076a 0x216e1da845f069a 0x217610782130469 0x72a42fc1d90469)))) (q (q (q (w 0x8d411c81d90052 0xc4c216885a83b3 0x1ebc1a2485b808a 0x43c22f84870916) (w 0x10b43fa804510b6 0x1594148853c8f5f 0x216e1c982918ad6 0x43c1bf845b0686)) (q (w 0x216a430c05f008a 0x1141c083430722 0x51442b886090b7 0x5f43d7805f10b6) (w 0xb223d7c7f50866 0x8d4372486384e6 0x7f428b81c310cb 0x207c10b84f10532))) (q (q (w 0x1ac42b48565055e 0x10d43a0875d083a 0x160c379882904e6 0x1143fa814b022e) (w 0x1c5c43083b306f6 0x17c42d845b08ba 0x20ac384475d8f5e 0x1fd43ae84a102fe)) (q (w 0x10c4232417f8e2e 0xed4412475d82fa 0x5fe38b87af02fe 0x9ea3d7c3d50765) (w 0x145c278481f8516 0x16ac3008298904b 0x6bc089879e9057 0x1e7e3fa817f011a)))))) (q (q (q (q (q (w 0xc0c3cf87db021d 0x20dc16c830b019e 0x1e7e004821b008a 0x1efc37a88030869) (w 0x119423082450756 0x1bbc37686cd0806 0x5fc0b580450f3e 0x127c11d87f501fe)) (q (w 0x179c37746cd8942 0x1fd424f86cd028a 0x1d6419746cd800e 0xc0c14c86fd0c02) (w 0xb643e186a705be 0x89c36686f10bce 0x160c2bf85750386 0x1c0bf8069008a))) (q (q (w 0x128437846cd8fea 0x15c04988510dda 0x5fc3fa80450016 0x1f0e0a582dc8eb3) (w 0x2643d3849f0f41 0x1bb2087c10f073e 0x1bc43ac84a10132 0x21423acc17f0fea)) (q (w 0x11408787590296 0x6ba3acc17f0fea 0xe441bf808d0226 0x240bf846508c2) (w 0x55438747a18fea 0xa620aac17f0fea 0x55424f86a70386 0x33c181830b0f42)))) (q (q (q (w 0x160c41a82d904d2 0x16ac300817f008a 0x86c3ac86cd0be6 0x127c37841558fea) (w 0x1b360a281430dde 0x8ec3d0c51f0e39 0x17cc25a82270796 0x18042d985ab0c76)) (q (w 0x10d414c836f0bfa 0x1efc157843d04e6 0x1bcc1d483ab08ce 0x1e7c23284610d62) (w 0x1a7c0a284030226 0x26404688290016 0x70c38887090126 0x7b438b849f0942))) (q (q (w 0x1142c1857f0aea 0xdbe0bf80690fea 0x1ac42f982af1055 0x44c2cd81c304e6) (w 0xdfc0bf80690b06 0x119400484610722 0x8ec28f44b58806 0xc4c1b784b48b57)) (q (w 0x16a4304836c8627 0xc4c08b859b0be2 0xc4e1b7817f00d2 0xc4c36681550de5) (w 0x107c2b541558fea 0x1dd410888470627 0x240aa81fb041e 0x9ea022c21b008a))))) (q (q (q (q (w 0x52c41a8155836e 0x7fe02c81ff03f6 0xaa415784a10dbd 0x1dbc0bf420f8d4e) (w 0x70c419436d8fea 0x24c139820f0b36 0x5fc03487f50b06 0x43c0ff875906da)) (q (w 0x1fd410d836f008a 0x1274357404582fe 0x114371849f0942 0x1160bf87f502d6) (w 0x1e62087c5310e19 0xf6425e417f88fe 0x83e04b800a83ff 0xdb62c185750e79))) (q (q (w 0x14421b7c3030ad1 0x90435044b58476 0x86c121859b8dce 0x166e349859a8b53) (w 0x19222d9c5751011 0x12041a245f18cd6 0x17f61a683ac8be7 0x146428e81e509b9)) (q (w 0x10fc22183448c03 0x192623f85f28c13 0x15942b4821709e1 0x1abe1e987ac8d4f) (w 0x1c422fcc65b0bf1 0x188232dc709094a 0x188619e80031076 0x35c0698033005e)))) (q (q (q (w 0x20f2019c1090216 0xd12135c26b04e2 0x1e5c0d8427187ca 0x107620e85648d9b) (w 0x196201fc03f0689 0x15c442546598c86 0x1ed419946df8afa 0x82e10586cc8dc7)) (q (w 0x1b9e2c287530a89 0x1d54257473d8a62 0xddc1bc86208ea7 0x117c02f837e8eab) (w 0x1eec0ba475988c2 0xbd4197476f8536 0xa2c29e47758b16 0x16443d9832e8f2f))) (q (q (w 0x1e7e1cd84f28f33 0x146a3d3c14b05ad 0x1a0425647ad84ca 0x12b627b83bd0746) (w 0x112622584490689 0x112e11d84cb0a3d 0x1e7a138c3df04e1 0xf7e28f8519042a)) (q (w 0x5c23a6c74d0965 0x151a3d9c321023a 0x13343a2c43d0e8a 0x202642f82388feb) (w 0x20a62298791095d 0xe82320c6590c81 0xa6a32cc4b30d02 0x1d340b846818f76)))))))) (q (q (q (q (q (q (q (w 0x20ae1dd84b28e9b 0x1d4a419c6830b09 0x19e4341483588f6 0xcf233bc5850cee) (w 0x16c434546298c52 0x20ee2c282cd0d07 0x211e322861d0ee9 0x1a2c302c61f0c09)) (q (w 0xeb2428c5850536 0x12c242dc3b1004e 0xe6425e485f8f22 0x188c19e48618736) (w 0x219e35c832e8c47 0xcf2434c13108a9 0x81c273433d8c4e 0xe961d284b289cf))) (q (q (w 0x1192313c6430c69 0x1a0c2c24635829e 0x211e42384ae8d07 0x1b2a341c6830591) (w 0xb7c19d46cb864a 0x21b618082d690d7 0x1fda437c07502e5 0xca42cd40c5818a)) (q (w 0x1d2e2c6874a8b37 0x1cea3a4c5970e91 0x163c306473b8946 0x1dae2c9876a8c1b) (w 0x12b23b8c3190ee1 0xc7c3f244ad8b26 0x1e3e2c7878e8fcb 0x19623b7c3250edd)))) (q (q (q (w 0x128c3a646598942 0x1fde24f88288e9b 0x1fd2397c58b0e5d 0x168c00147f58b1e) (w 0x16962d280028b47 0x6c2001c59f0005 0x17840d8459f8bba 0x6c62f281b08bbb)) (q (w 0x16122f0c68b0b09 0x19e42e545858d0e 0x170e33585c28b97 0x17322e2c6430b89) (w 0x187c2dc45cd8c86 0x171e30f85c68b73 0x17a22e7c61f0b9d 0x198c00145e58ce6))) (q (q (w 0x177633185dc8007 0x18ba2f4c6630c45 0x18e42d1461f8c72 0xcf631c833c8b47) (w 0x16922dfc6110b7d 0x105c3cb45a58c22 0x188e1cc88248c23 0x205a256c4a10959)) (q (w 0x18be27982150366 0xb9419746398c02 0x198e1cd851c8c87 0x54a335c05d03f5) (w 0x20da339c2d700ba 0x184a33cc009019a 0x13a430046878e9e 0xeb402d83808d17))))) (q (q (q (q (w 0x85427947978766 0x169a40bc5190a3e 0xfc4288482585e6 0x21c602c81fa9053) (w 0x151a439c6870665 0x132c43ac3330e6e 0x21de28e85190476 0x21aa43cc3030ad5)) (q (w 0xe3c22f486b8542 0x1a242ec8170871f 0xfe61fc875490f7 0x12d243ec61d065d) (w 0x105c2b444b589be 0x2206185856890ff 0x6e2441c0250015 0x19542a2426584ca))) (q (q (w 0xcf43274885865e 0x1ba2104c20909ca 0x1384366464f8a62 0x8ec289488789c6) (w 0xccc2d685129113 0x125c24c83448b5b 0xa4420d841c892f 0x126632684e4883b)) (q (w 0x139628e836b0a35 0xdfa326c23b0665 0x18dc23e488b8726 0x3041fd447d8bd2) (w 0x139a060c52b0a52 0x13342868513071a 0x139e3c084ae87f7 0x14a61978787095d)))) (q (q (q (w 0x17a616e830903f5 0xb5a31bc30305b1 0xa1c13d47878282 0x223e16e82d9111b) (w 0xcca448c78d02e1 0x3dc00548938c26 0x1a1c3c140f781fa 0x33c33c489585ce)) (q (w 0x1b9c32a832e8cf3 0x123424483448cab 0x12362f581f28913 0x157a2d7c5af0d11) (w 0xe5c36e45eb8f02 0xb9c19746dd8836 0x1e0e17387828f03 0xfe244bc3070ad1))) (q (q (w 0xedc28f43f987ea 0xaf615e855c9133 0x117a44dc0ed02e1 0x159a44ec39b0726) (w 0xbfc19d489f89d6 0x9442ce85fa9143 0x16761e584b084a3 0x2a2fdc0c905ad)) (q (w 0x190428840f981f2 0x229602c83b09147 0xcca2b6c6110ad9 0x1f2a282c5470a0a) (w 0x1d0c25748a78a62 0x1e2618787888e87 0x22a6123824b0b4d 0xda2455c3930a31)))))) (q (q (q (q (q (w 0xf542fe4369879e 0x22be1a68796915b 0x205a317c3930c5d 0x18bc30048ab9156) (w 0x1236001848c8c5f 0x22c628686410965 0x41a200c40108c1 0x13a414848b3805e)) (q (w 0xd0c27848b58686 0x151c2858332916f 0x1e1439a86130966 0x22e634486850e9e) (w 0x1e62320c6410a25 0x3b43b748bb8a62 0x98e13182648edf 0x7fa132c5b10595))) (q (q (w 0x8542b348bd8906 0x11ec2f584ae917f 0xf2c451876a8bd7 0x1cd4298874a9147) (w 0x8340fd48c18c7e 0x230e0938452841b 0x211a365c1890d95 0x11741da484788f6)) (q (w 0x134c26a888688bb 0x10f415b852889ab 0xacc178832e8a53 0x21a62a98868918b) (w 0xac617082b1065d 0x231e11e823f0361 0xb64464c28705b9 0x233623787f69197)))) (q (q (q (w 0x8d2467c087046d 0x72c11c48d184aa 0xa1c2b448d39012 0x17ce20d85f291ab) (w 0x203c46bc09d0765 0x12bc3c88450901f 0x1e462a6889488a3 0x225612184cd10e9)) (q (w 0x1f5246cc1df0395 0x32c16a47d585fe 0x158c3cf48db85b2 0x47c253817291bb) (w 0x238620b853c91bf 0x2a471c7bf08c1 0x239e04a88e58136 0x1ff2474c7ef0015))) (q (q (w 0x89a475c1b304aa 0x5140be45f98bf2 0xa9c42548ed81fe 0x212e17285830aea) (w 0x2a3dbc7b70665 0x6cc0fe48ef8192 0x17433488d30396 0x20341d948f191a6)) (q (w 0x23ce10881b8901b 0x223a47ac2031079 0x97c0d748f783f2 0xec403088d291f3) (w 0xb7417e827a91f7 0xe6c24d48fd85b2 0x1a7a47fc5690ace 0x197c2964901831a))))) (q (q (q (q (w 0x24163de82229207 0x150a483c2730531 0x199e29888a70cce 0xb5a484c79d0689) (w 0xd3c3d745e98bd2 0x205c1b283b28f5f 0x21fc47143d587aa 0x1c5240bc341090e)) (q (w 0x9cc425487f8a62 0x48406981609097 0x1dc04086909217 0x1b440398698921b) (w 0xf04289490d921a 0x164c1de88b08a27 0x1b4408e86be9163 0x13dc45846ed8dda))) (q (q (w 0x11bc42f84549163 0x243e2c1857d0aee 0x244626f846710f1 0x220a489c31f0de5) (w 0x220e11a823300ae 0xb640fb88db03ee 0x6e417f891583ee 0x1b2a48bc2bb0572)) (q (w 0x83a365c9170646 0x1b2c489420f8122 0xc8c37246cb8efa 0x220a365c6cb0efb) (w 0x101248bc2d911b6 0x1bfa20ac459082a 0x50c0be44598d96 0x1d0c2a240f581ea)))) (q (q (q (w 0x1d0e06784648d97 0x8ca48cc28d05a9 0x202a48dc1e103b6 0xc4c29e491d8612) (w 0x23ae27588ea8627 0xb6248fc09702f9 0x116242ec1f710ba 0xa1448c44598632)) (q (w 0xc4e189853a9233 0x14ee1df83cb0e15 0x2486236846f0d91 0x2332491c1f70dc9) (w 0x1a92466c57d0aee 0x10f43564925887a 0x24a6138851e924f 0x16042bb83bf0749))) (q (q (w 0x76c0e543a58b06 0x24b607780329257 0x2404497c3190dfd 0x247e080891e9203) (w 0x2c201882111d9 0x20860fc814b123e 0xd2c31587550745 0xe9431d85330692)) (q (w 0x11bc21e84b30f1e 0x1ac43888717077e 0xafc0c887090d8a 0x11642c185810aee) (w 0x1a448988211202 0x3fc0be80b5013a 0x244c0fc891f0016 0xe96298878e8697))))))) (q (q (q (q (q (q (w 0x148c31d86470991 0x10f43c784b1119a 0x1c4438b83bf08de 0x15dc38486c50d62) (w 0x132622c85830b02 0xd2448783f90fed 0x1c5c1df846f087a 0x1c2436286b10e22)) (q (w 0x3422c857d0aee 0x6ec015880f0992 0x20840fc8901046e 0xce40c8800b1226) (w 0x45c0bc8143125e 0xd2648981f90696 0x11641a48183057d 0xd2e22c82be8693))) (q (q (w 0xcd411a817905b1 0x244c1a4834b0672 0xd260a582d8866b 0xd2e416827b05ad) (w 0x1c5219ac3350ef9 0x116649086c108f6 0x1ac2264c5310d45 0x9ec16e4523887a)) (q (w 0x159c1cd84f08c8f 0x240614787558ad2 0x2012490c3250dad 0x71c467445988b2) (w 0xf841f38344900b 0x8c014823687cf 0x96c12a81b8919f 0x1e6c3df849a9263)))) (q (q (q (w 0x107e20f8497072e 0x12c21f6c34307d9 0x1640fe449b877a 0x6cc48d8933846e) (w 0xcea48dc1e103b6 0x107c2b549358606 0x154c461441f8ace 0x24de13884bc9187)) (q (w 0x118249cc3e90689 0x11b4369493b8282 0x24fe233856a927b 0x25062c3858f0e35) (w 0xfbe1a0834307dd 0x8ca4a1c1910dad 0x25447d494580b2 0x25164a2823691f7))) (q (q (w 0x251e0f281df046d 0x1c921eac33f07a9 0x1fe24a4c33f0702 0x7e447747f98122) (w 0x1d6a4a5c2d705b2 0xd123a5c74b09ea 0x110c2f9475b8a72 0x85610a8622929b)) (q (w 0x72a20ac0cd0829 0x162c3c146238056 0x21a625388688f07 0x21ba453c587114d) (w 0x129c3b6486f8952 0x23162c388c48edb 0x22c2158c3170561 0x164c24d48b18942))))) (q (q (q (q (w 0x144e27b85128937 0x1d2a47dc00511f5 0x161c39e474b8b1a 0xaf62c582bc8e7b) (w 0x228a294c58f0a51 0xc5c3c848a38b26 0x1e4618d8894862f 0xfea43bc59110ed)) (q (w 0xc843b643fb89ea 0x126e250849a8643 0x1cf23b6c00911ed 0x274407473d8a92) (w 0xc5e2c58316901f 0xfea3c8c5950f21 0x84427843fb8b1a 0xc2da8082912b))) (q (q (w 0x16d616188a08107 0x23de02f845b0701 0x1bdc4a7c2f50579 0x254e161833a92a3) (w 0x160c2be85770bd5 0x1c341df86a28bd7 0x1a3c1df86be92ab 0x251410881fc92af)) (q (w 0x6ec11b49598466 0x24cc119495b80d2 0x1b540d286909267 0x43405281648d23) (w 0x1c603880a8814b 0x59634e83c10e0d 0xd52383c0950015 0x97c38e495d8682)))) (q (q (q (w 0x344209811492bf 0x125c0b4441381be 0x258e4ac851c92c3 0x160c2bb83bf0e89) (w 0xf741ec81a88e8b 0xe761ce806692cb 0x1b5a4b3c2630675 0xc4c44f4969864e)) (q (w 0x94c450496b89d6 0x25be298872092db 0xa522f1c5e30c1d 0x150a14ac419082e) (w 0x1d0c16b460f899a 0x4642d24743829a 0x50423141198236 0x160c2bb859c8237))) (q (q (w 0x22a645486288b3b 0x24024b8c8cf0015 0xc4c2b34901836e 0x184420a85688627) (w 0xc4c45b853c8c23 0x25ce14788b78eaa 0x161c2a48677114d 0x25d60a688828cef)) (q (w 0xb5a4bbc2730535 0x15d43db4979860e 0x2743f647b78b06 0xcb63d2832c92f7) (w 0x14723d2c1f711b5 0x1b024bec4e9083e 0x5cc190897f823a 0x25fe098897e9303)))))) (q (q (q (q (q (w 0x8ca4c1c30305a9 0x1f6a4c2c1bb03da 0x15443794987819e 0x262e2c785ae9313) (w 0x241a4c6c58f0ead 0x7f411a4907863e 0x1ada4c7c005004a 0x72a35bc1270262)) (q (w 0x24142f04991931e 0x264e1ee851e920b 0x1a0a4cac11d1135 0xa9c1974683863e) (w 0x266607e800a932f 0x1c0218ec31d0dad 0x1c22349c5a90d26 0xaa443944ff89fe))) (q (q (w 0x266e40486e490e7 0xcf24cec1c7046d 0xbc4412499f88e6 0x209610b891685e3) (w 0x11ce23b84730c51 0x267a415c43b1055 0x9e416b447788ee 0x26862d28472933f)) (q (w 0x12624d1c12d0b31 0xfac28e44998bba 0x99613285e08bbb 0x8da289c24f0a25) (w 0xd8428f49a580d2 0x269e0dd877086c3 0x2a4d4c0f30b31 0xd643104987930e)))) (q (q (q (w 0x11c20880b70026 0x12bc258855d0716 0x58c0b0817302e2 0x17342ec87850cea) (w 0x11ec164860b0c0e 0x153418f82ed023a 0x1f8a023c5890946 0x24fa05bc287050a)) (q (w 0x1e1428884b109be 0x58630c861b07e2 0xeca0b1c3c31151 0x13943df42878c46) (w 0x173601288d88717 0x230a311c6af0979 0x8043bc48a988de 0xc7c2a888629187))) (q (q (w 0x24fe2c6860e90c7 0x176e27b85db10dd 0x1474401839b0689 0xab40de82988737) (w 0x268e09489a29357 0x3c44d449ad8b3e 0x7040de826a9353 0x168a0dec1ef03e2)) (q (w 0xe6a0e0c07d00f2 0x10dc25e41ef8836 0x106e1ec851e8737 0x24e24d7c7670449) (w 0xa342b343e387c6 0xfa428f4939851e 0x26c6040832087d3 0x1d624d9c4d90689))))) (q (q (q (q (w 0x152c38849b5882e 0x26e60fb8812936f 0xe00185c90265 0x4ce0ba87670451) (w 0x8da2e4c3b70165 0x8dc37247678136 0x1a40dd821f1377 0x924199421f8476)) (q (w 0xbee2f182fa937b 0x178e236854b0ab9 0x1b924dfc4370229 0xa8c2cf477f8efe) (w 0x270e17a86c49383 0x7d24e2c09b0471 0x1b924e3c5a30bda 0x1cc34749c98fc6))) (q (q (w 0x14ee29d869e9397 0x1b924dbc9b70e3d 0xefc38249cd8f8e 0x12bc259846d0e0b) (w 0xaa415786a8939f 0x274e15386b093a3 0x19fa4eac08102e9 0x70c32b49d78486)) (q (w 0x10ec310465789fa 0x276e2a7871093b3 0x175a4eec2a9065d 0x136428f45d79052) (w 0x226626588989053 0x38a445c0611115 0x126a061c0c30846 0x1a6a320c3bd0c82)))) (q (q (q (w 0x1b6a4efc6a308da 0xbd4390493d927a 0x15c0a949e18d8e 0x1b1c08f871293c7) (w 0x11e423a862893cb 0x8a4396877088eb 0x279e21c87cc8e5b 0x154e098855310f5)) (q (w 0x237a4f4c2e50d89 0xe2410449eb8bb2 0x54a104c5590aba 0x11ca0a9c005000e) (w 0xb9434742f185e2 0x13e412188728713 0x16544eb44738b22 0x275e13986828abb))) (q (q (w 0xfe622a83f908a5 0x204a3f3c31b0fcd 0x1c424f6c51b042e 0x1af24f7c71f08da) (w 0x33416b46258c4a 0x27c623786bc819b 0x24d24f9c30f12d5 0x183c38e49f58ef6)) (q (w 0x6dc18687548c1f 0x1c74122869e93ef 0x275e2a889d693f3 0x15462a885490ded) (w 0x27ee34a811d0d1d 0x1aaa4fec21b0e4d 0x10f434649ff887a 0x12bc25889ff077e))))))))) (q (q (q (q (q (q (q (q (w 0x280e03986949403 0x2552502c43d0d69 0x281e25984af08da 0x281c500846d1409) (w 0x27fc1de8730940f 0x1cc625584af0962 0x230638a88c10e25 0x1c7a4f9c1b713e5)) (q (w 0xef43ab49ff8a92 0x1c5449389ce9413 0x273e5008a0713be 0x2042505c3930a39) (w 0x22fc3aa48118e9e 0x28362668810917f 0x15ac29e84ed1369 0x67c34f49b58ad2))) (q (q (w 0x1aec08f86ee941f 0x255423d89569423 0x284e049817c92ab 0xe721c8c39111ed) (w 0xa4c06142198432 0xe7610d86928187 0xb2a164c31f0591 0xc7c16642cb863e)) (q (w 0xb1e18f82c6859b 0x144a349c28d1201 0x127c45445138b2a 0x22a625187b2893f) (w 0x265244dc3251135 0xc644cb48f7864a 0x16562ca87629203 0x1eaa250c4a11055)))) (q (q (q (w 0xc6c40347638b12 0x201e0db896a8f57 0x1902415c31f1301 0xc8c32b464189ee) (w 0x11ce19184728caf 0x1d1a41dc31f1075 0x128c44847478b1e 0xcb618d832c8947)) (q (w 0x1cb2439c31910e5 0x1624423472d8646 0x99618f8264908f 0xfe22edc4a90bb5) (w 0x164c0b043f98a9e 0x224618f897682c3 0x12822cac31b0b29 0xc8c4d544a18b1e))) (q (q (w 0x178e2c485e292d7 0x21ca320c5930c81 0x12941fc48738b22 0x25de1df83a287f3) (w 0x1d6a1f6c34107d9 0x1efc3adc569116a 0x26561df87089303 0x12f24cbc5310e3d)) (q (w 0x116433b49ab8906 0x1cc46f4a158e36 0x1b6c35187150d92 0x95c372496992d2) (w 0x286604381a8942f 0x286e27a84fb0e15 0x7243fe82171031 0x283627a8a0c8393))))) (q (q (q (q (w 0x72612f81c90fc5 0x150a50ec1df1265 0x24943614a1f8a62 0x288608e82c8924b) (w 0x1cd430742ed85da 0x288e27a86f48c1f 0x19a2512c1890d61 0x25fc3694a278376)) (q (w 0x139c2f14a298d6e 0x22c0d744e788da 0x1b944e98790835f 0x1e461a689088bc7) (w 0x18fc30e87350a09 0x140c43a45058c8a 0x140e28284b30a0e 0x22e2282c9f10df5))) (q (q (w 0x123c23045038a06 0xc6c34387aa8a0f 0x1a1e03088a48c7f 0xd1243ac2b51379) (w 0xe4c30048a58d16 0x22e63cb83ad067e 0x24261a183cf1149 0x19563a786130ca9)) (q (w 0x20a21c5c5630715 0xff41b4456386d2 0x235614588d49053 0xd8e1b183670229) (w 0xdca1b3c25b0a3d 0xeb201fc4d9007e 0x11ec35e49bd86d2 0x13ec38449f18e06)))) (q (q (q (w 0x1c16382869a9457 0x1c22516c6090089 0x1c42254c6d70952 0x1c2a253c6d7094e) (w 0x1a6a517c713094a 0x129443f4a31894a 0x254435d410f821e 0xaf243fc57b0b06)) (q (w 0xeca3f8c87f0fe2 0xadc2d6405b80b6 0x15fc2c18575099a 0x1143cd84bc90ff) (w 0xdb41c4869492a3 0x85c4da4389865e 0xff414884f1036e 0x26d602284830eb2))) (q (q (w 0x10626d804106e5 0x15ec2c182b70fe1 0x5160a284008fe3 0xe22200c1490fa1) (w 0x22921c4c5830aea 0x28ce1ec843f0886 0x28d602283d912a2 0xd5251bc2f50f31)) (q (w 0x12943864a3986ca 0x100c42a470d8e2a 0x1a6651886988e2b 0x129635f84a50d81) (w 0x1b0630483990839 0x1d62518c3fd0d5d 0x21844da438f871e 0x218a4dac0450522)))))) (q (q (q (q (q (w 0x109c44e4a3b822e 0x28f60228609083a 0x18224dac2711369 0x3b43584a3f86f6) (w 0x112521c6d71483 0x10fe022843f0d5e 0x1ede15481c30f6d 0xeb2522ca3f0089)) (q (w 0x12a4522845f084a 0x1eda522c045097a 0xa433486e50b36 0x6740cb86ff0206) (w 0x31c072804502a2 0x70c039816e82a3 0xfc4444416f8b06 0x150c372866d046e))) (q (q (w 0x1ac434f82af02de 0x15fc2ba84cd0dae 0xf641db871d0a62 0xa438f804507b6) (w 0x31c4cc80e50206 0x45c1d483a7086a 0x28b43f7846108be 0x12a40228a45079a)) (q (w 0x12a40228a451462 0x8544a984f08207 0x26640d3830310f2 0x1fbc1ed81511276) (w 0x31c1d483cd07b2 0x1b0422f83a7086a 0x40c35783fd08c2 0x40e2548045148a)))) (q (q (q (w 0x129a0a8c24f0b59 0x1f540e441038206 0x5be0d2809f0fc6 0x1bfa0e4c84d0015) (w 0xabc15486b10346 0x13640b7466d808a 0x5be242848307be 0x1fbe022894d0205)) (q (w 0x5bc16183391031 0x5be08180450906 0xce637f85310fe1 0xce4364884b0ded) (w 0x206410b821105b2 0x1bfc0d380ad0a3a 0x120c23386b102de 0x11fc2408345090a))) (q (q (w 0x116c0e480450206 0x39424188ab09b2 0x115c21a83b30046 0x22b41be87ef069a) (w 0x40c23f8481068a 0x19ea0b7c4a9008a 0xb7c45385310c1e 0x95c2ba81e70676)) (q (w 0xcec16f866683cf 0x79c1b984cb03d2 0x10438f82570aea 0x120c23381a5013e) (w 0x1c7a020c0450206 0xc540fd82d90672 0xdcc26d81b50366 0x1040d3808f0156))))) (q (q (q (q (w 0x120c1a284850d62 0x11423f848108ce 0xecc011810308b6 0x8c0e483ad06fa) (w 0x115c1be83b3086a 0x11fc1a2834d075a 0x1fbc254816f0cda 0x10608180450902)) (q (w 0x12a404fc17f0089 0xeba020c0410206 0x10425340ab88ae 0x40e1a6879a8083) (w 0x160c4b789e10f31 0x1040c886ff030a 0x1cdc1c4416f808a 0x63c0c2816f0b66))) (q (q (w 0x11402081910dfe 0x1040c8814b13a2 0x43c51b41c9808a 0x21da087c5830e1a) (w 0x64437f858309d2 0x24b20f3c0450082 0x18040e440018002 0x10dc3ac889d147a)) (q (w 0x109c2308045088a 0x1334127850e8393 0x79c20e8a2f09be 0x129434c8609021e) (w 0x64437f82a90392 0x15fc2ba8185031e 0x43e02284370082 0x43c32d894d0089)))) (q (q (q (w 0x1040c88044821f 0x79e41082dc8393 0x1dc212bc575143d 0x12f4022433984da) (w 0x43e0228649021e 0x1121c4c6490979 0x43c32d441d9356 0x160c1548774821f)) (q (w 0x14c44e182bc88ff 0x119c38f857b0b06 0x64437f82a9030a 0x22e2240c0450082) (w 0x129e08784a58852 0x19c430e836d0d3d 0x10dc253816f0b66 0x1bfc1548481097a))) (q (q (w 0x104022818f0322 0x1f840a188f082df 0x23ec1a9842b0016 0x178c020809d11ae) (w 0x64437f8a350e3a 0x1144a88437088a 0x5be0b7810f0082 0x1324351894f0d1d)) (q (w 0x10d21b6c57b0b06 0x10ae02083530202 0xe260b783890089 0x118c2128179075d) (w 0x28fc2f9804108be 0xe240b7810f008a 0x196c19f88ae821f 0x25bc3e5416f821e))))))) (q (q (q (q (q (q (w 0xaf21c4c72113c2 0x193a212c2f50a62 0x185c39a85430f6e 0xaa42c185750666) (w 0x1ae432782bc88bf 0x76422f82410dd2 0x5ec005846500c2 0x3fc080843102ee)) (q (w 0xdb42bd858301ca 0x1040c2818f0552 0x83c020445f808a 0xaa43d4864e841f) (w 0x18743d588668903 0x83c24085430ce2 0x10d4201884100d2 0x160c2ba836d08be))) (q (q (w 0x6141548467031e 0x132c1b280450082 0x76222fc0450886 0x10c40bb817b02ce) (w 0x59e02080ff0202 0x10d40a483510015 0x104476884102fa 0x83a0ecc0450886)) (q (w 0x7640bc80911086 0x1c220b3c04102ce 0xdb41c484cd0a26 0x18641f886150f82) (w 0x166c2c185750666 0x107422f83df02ce 0x104154818f030a 0x12f423381c90dfe)))) (q (q (q (w 0x43c0b780450886 0x726127887e82cf 0x5ec21a84570979 0x5bc02083ad0766) (w 0x59c1a680450886 0xedc0e4410f821e 0x10fc0874167821e 0x196c1ec871c82df)) (q (w 0x1a7a0bdc045021e 0x43c32d83db02ce 0x5420b3c17b008a 0x5ec0b3868d099a) (w 0x160c2ba818b0552 0xf6c1db80410afe 0x54608780450cb6 0x5440b3c1910dfd))) (q (q (w 0x234a0a8c0450082 0x9c438e417b83f2 0x11425c838f07fa 0x95a0e4c151021e) (w 0x11fc30b8735099a 0x1040c282a90d8a 0x1140b381c9008a 0x26d20b3c71f0082)) (q (w 0x120c1c783fd0d82 0x544087804502ce 0x27e04f810e82cf 0x10040b7842b0015) (w 0xf341a2814507fa 0x27c087804507a6 0x106020815102ce 0x1e02022c1bd0539))))) (q (q (q (q (w 0x3b4395409f863e 0xc5a087c0411202 0x17d411441458082 0x21ba0a8c0410386) (w 0x59e02083bf0f1a 0x1be20b7c3970cc5 0x217c43441c989f6 0x26c436a41d98082)) (q (w 0x164437f420f8e1e 0xc5e130823684af 0xdb602087b902e1 0xe2636883bd0db1) (w 0x1b621c7c58d0e39 0x1da438043978b1a 0x1076020867e8803 0x1f9a215c0ed0d49))) (q (q (w 0x96c4ce443f8386 0x117e0f682da8887 0x245a23fc137123d 0xccc197823b05be) (w 0x129e0f686368903 0xc0c3aa88bf0b69 0xc0c33989828953 0x10425887168993)) (q (w 0x6be0d7817c89b7 0x5c227dc0410d95 0x1040ba41718082 0x12ce02084b282eb) (w 0x5ca257c041095d 0x10422a41738082 0x114e020845288ab 0xe8a258c0410961)))) (q (q (q (w 0x1041d043a38082 0x143e02088008743 0x1cba289c0410e65 0x1043a945758082) (w 0x15fe020876a8af7 0x1eca2c1c0410e79 0x1043fa459b8082 0x16d602088508b67)) (q (w 0x1b9a2f1c0410e9d 0x1042f045f38082 0x17d602086848bc3 0x1a22300c0411065) (w 0x1042c2460f8082 0x193e020883a8b0b 0x14a232dc04110f5 0x10445145298082))) (q (q (w 0x199e02087568cc7 0x16ba336c0410e8d 0x1043a545af8082 0x19fe020889a8ce7) (w 0x19da342c0411055 0x10434146778082 0x1a2602088f68d07 0x263234cc04110e5)) (q (w 0x1044c546a58082 0x58602081608d73 0x195a360c0411209 0x10442346578082) (w 0x99602082648d93 0x281a365c0411401 0x10439846e78082 0x11ce02084728dd3)))))) (q (q (q (q (q (w 0x157237bc0410edd 0x1044eb455d8082 0x1c860208a0c8e1b 0x4ca395c0411429) (w 0x1044bb41338082 0x1cc602089ce8e5f 0x20d2399c0411021 0x10431f473d8082)) (q (w 0x139e02084e68c7f 0x140a3a3c0411411 0x1042a945038082 0x1d2e02089d48aa7) (w 0x114232ac0410ca9 0x27ac30740418082 0x1d3e12f86e488a3 0x8da012c0250395))) (q (q (w 0x173411a47538142 0x1d40ba45cd8466 0x1da603981748eaf 0x1944258838d0a21) (w 0x12c23b5c3c30c76 0x2a23b7c3b908d6 0x1e1425747818796 0x584199478d8c36)) (q (w 0x1ea608e817282c3 0x1eae03989af02e9 0x103e20780b90c41 0x13c00c81d111e9) (w 0x5cc1138225017a 0xa041eb87bd02ea 0x6630e83330662 0x39c08480b902e1)))) (q (q (q (w 0x2f63e086008173 0x174439a86131109 0x7462be85710baa 0xa0627c831b0ab9) (w 0x1c1a2aec14b08c5 0x20341da4707938a 0x217440481b88f67 0x47c31247b783f2)) (q (w 0xa342b446258262 0x1ee612d86e4851b 0x120c3cd834d1171 0x246440547cb83fe) (w 0x120c24988ae8fcf 0xd943cb47ef8f36 0x1fd624988b48fe3 0x191a400c4e90eb1))) (q (q (w 0x1b92323c00900c2 0x178c449480d9262 0x20ae03981729023 0xb2a419c1530695) (w 0x13f437247958f2a 0x1bc432186c2906b 0x2452361c2570dfa 0x26a40b846f184aa)) (q (w 0x240c30046fd80f2 0x210608f867e9077 0x1782423c3dd0a39 0x2674372484b90fa) (w 0x217618082d890a3 0x7dc17f8253122d 0x8d4012823284a7 0xd7c205820a804b))))) (q (q (q (q (w 0x144425880a703ae 0x1dac3c0857f0bf2 0x1e142db85930796 0x89c2f786510bee) (w 0x9ea053c4f9048a 0xf2c25841d7819e 0x82c48885108417 0xa2c45b440b8796)) (q (w 0xc4a2bfc1f70eaa 0x209440945b79272 0x1dcc11b45ef8a36 0x1ce22fcc09d101e) (w 0x147428c823b0996 0x1dae04683b28e73 0x5cc0ba80f30231 0xb5c33582d48f03))) (q (q (w 0x1d8627e87608cd7 0x1f8a2f7c9b90bdd 0x2f42af48258572 0x1fc619f87f0817b) (w 0x7fa113c9f9044d 0x11ec2d7485f8c12 0x13dc3a348678b12 0x11462a784508e8f)) (q (w 0x120c38989e508a9 0x153e2e9863308ce 0x18ce17b82f90b3d 0xc760b5831d0c85) (w 0x1baa439c4710d89 0x85c46e46eb8552 0x6cc27587fc842f 0x193e139864e89d7)))) (q (q (q (w 0x1a32111c2430445 0x259444a47fd855e 0x260c25e889d0eb2 0x21ee18184830ad6) (w 0x1ed644887b5013d 0xa9417189ad02e5 0x10741eb80f30546 0x95c2f0850f1022)) (q (w 0xb842cf487d8652 0x21fe0b689a90592 0x196c2da89a31381 0x17842d8826b10fe) (w 0x1fc135c32904ae 0x21f417182a500f6 0x178c30983310666 0x6aa43ec32904ae))) (q (q (w 0x1efc03380b3007a 0xeca01ec483091e 0x19e43ed487f8f22 0x17ea442c009029a) (w 0xe408a40c7818e 0x17ee11c86e48073 0x15c415486e30ee1 0x32c4f146e38afa)) (q (w 0x16b626685ac9113 0x16ca449c2a70ded 0x1b740f745b3877a 0x1b7631286fa83df) (w 0x1c6236ac93d0da9 0x1a3a0b2c53b02ca 0x163c27d471985ea 0x154e18f855289f7)))))))) (q (q (q (q (q (q (q (w 0x5de0bb81011295 0x5da3fdc7fb12e1 0x1bfc07f87fb066e 0xd4c3d941778632) (w 0x52c0a1800b0633 0x2740bb817d0fbe 0x1df438486d71226 0x5de01587b28287)) (q (w 0x50e0a1816b1241 0x1c941d88215083d 0x21e41c98894883f 0xa2c16b841f0722) (w 0x94c3aa82370f8e 0x161c38f43918606 0x1fee04783b28b0f 0x19fa44dc0c70015))) (q (q (w 0xb444ba489d83a2 0x79e0a581e69147 0x17a4455c8d504f5 0x19e444788af80c2) (w 0x22fe058814b0aba 0x11842318679115d 0x23560db891c915f 0x24da46ec9b31251)) (q (w 0x1b843ac48ed8c12 0x23b2370c7bf116a 0x16dc19d48ed8906 0x235427848f58606) (w 0x5540fd4895912a 0x55600380050bd2 0x23de003814b111e 0x26c1a9837b0769)))) (q (q (q (w 0x15c404080189203 0x238a00cc5790afa 0x1c5a471c34107fa 0x14a623384830a52) (w 0x133438b89370e39 0x1e642a1860d086e 0x45c36f88e30a42 0x79c36b810f01da)) (q (w 0x276c294871504f6 0xcbc30b8735060e 0xc0c37f82df054e 0x15c42be898913fe) (w 0x79e1fe8758821f 0x69c1ed83e707c2 0x10f438b84bd117e 0x43c08289db0a52))) (q (q (w 0xc0c37f857d05be 0x10dc4ff89890616 0x3b445f86d6820b 0x14a43cc85210dbe) (w 0x15f4153810f020a 0xc0c37f82df13b6 0x2a082c9ff1312 0x2c42ae86790c8e)) (q (w 0x1dc2058c14b11ee 0x148430987b10386 0x15f42b88799065e 0xc0c37f82a905be) (w 0xcba087c98913fe 0x119c24187170f1a 0xb7c4ed857d0ae2 0x27fc4c483030dfe))))) (q (q (q (q (w 0x43e08786e487c3 0x62c384872f0e2d 0x61c3f080690d3e 0x1b7c31580e502fa) (w 0x1e6419785210c26 0xb7c2bc857d0ae2 0x52c08781050d62 0xf844ed855d06ea)) (q (w 0x27fc18186ff0552 0x228c47145299312 0x218410a84f111da 0xc242228565097a) (w 0x364031815e842b 0x16fc2d381190b4a 0x1d24257835b08ea 0x3c42a382150e2e))) (q (q (w 0x172c39a878501e6 0x185c30d86d70dbe 0x148429a85330c2a 0x1e6419785290a5e) (w 0x15c415483e1021e 0x1bfc16f89db0afa 0x73418586c50606 0x27fc18383090372)) (q (w 0x18e08286b11312 0x15c41208073087d 0x1b841f740d98af2 0xe7c10a853d0682) (w 0x4143588989060e 0x120c0318437097a 0x16b2087c9db13fe 0x22f438e824f0552)))) (q (q (q (w 0x12f41db810f0e12 0x15e42be85710906 0x27fc18186ff13b6 0x1a7c03184371312) (w 0x18a41e284b0821f 0x17443c2878108ea 0x10e419786130c36 0x15f42b882a90876)) (q (w 0x1a7c08787170233 0x1b1418186ff05be 0x18c4ff89890616 0x1c741a6803e821f) (w 0xf0c1a283b70e12 0x238c25883830772 0x1e0408b84750c52 0x186c2e8878502e6))) (q (q (w 0x10ec21c832f0c26 0x15f42b887170552 0xc0c37f82df13b6 0x18c21b830b0d8a) (w 0x27fc18383090372 0x41435881a11312 0x115c21a403f821e 0x1e441b486a7021f)) (q (w 0x3dc471887f0a7a 0xb440fc881d0f3a 0x6e44ed87091012 0x1ac44ff83070612) (w 0x26240318437020a 0xef41fd849a82bf 0x1c741f486e0842b 0xfc43c28947042a)))))) (q (q (q (q (q (w 0x10e419786190c36 0x15f42b882a90876 0x1bfc16f854913b6 0x9641cf80630606) (w 0x1a40af80750d3e 0xc1c18481b9007e 0x11820afc98913fe 0xf3416886a711c2)) (q (w 0x1d438488bd1012 0x120c25e81a10d3e 0xfc034815f0e2e 0xc1c18481b913b6) (w 0x10dc08286b113fe 0x3e201fc98900c6 0x2a07cc17d01ea 0x3e404b809d1086))) (q (q (w 0xfc36b814b0eda 0x262408286b113b6 0x1a7c06c86d6807f 0xb7c24181a10162) (w 0x414358803f0dca 0x262418186ff060e 0x462058c9db13fe 0x70c19640f980e6)) (q (w 0x52c07d817d00d2 0x15e412080f90dae 0x1c5c01f86e50d8a 0x1ac403182a90162) (w 0xb7c4ed830b020a 0x26244ff83030dfe 0x242f440f98ae2 0x213208cc0e3018a)))) (q (q (q (w 0x221433c879d0f22 0x10bc1b9415f91c6 0x2cc0f081e5022a 0x1efc31a84b1076e) (w 0x22bc029864708ce 0x9ec44785e910e2 0xfc471811902be 0x186c3c280b10e2e)) (q (w 0x18c21b82a9065e 0x1bfc16f89db0616 0xec2b8857d0606 0xc240dc80f90d3e) (w 0x1ac44c489ff060e 0x17242584053820a 0xe0c23c81e300ce 0x20407287cd0e12))) (q (q (w 0x5c437e800b00d2 0x45c0a6814f02e6 0xfc37286c50ae2 0xec2be89db0616) (w 0x27fc18383090372 0x14c08286b11312 0x3e434f81870dae 0x184c30d85d10f0a)) (q (w 0xaa421d8439065e 0x1c5c2be82df0ae2 0x41435880630162 0x27fc4c483030dfe) (w 0x1ac44e8889c807f 0x27fc21b844500a7 0x52c36b81170652 0x79a031c9db1312))))) (q (q (q (q (w 0x1d62033c3e707b6 0x2252058c43506a6 0x3f405883fd126e 0x218425e8067034e) (w 0x5040a5832900c6 0x15ac0a6814f0016 0x276c4ff803f1312 0x147c414843480c7)) (q (w 0x150c35884cb01fa 0xd4c4ed85710c1a 0x1a422e843480cf 0x45c0b8817301ca) (w 0x184c32680668163 0x2c42ea85d10e6a 0x52c36b857d0ae2 0x27fc01f85690a5e))) (q (q (w 0x2c1a980630e2e 0x276c4c4814d029e 0x19fc35840678552 0x19c21b874103a2) (w 0x1b5c08b89ff0552 0x19e4ed89890296 0x27fc21b874100a5 0x52c36b81170652)) (q (w 0xe2029c9db1312 0x183414786b101fa 0xe2058c52f0a7a 0x19fc0b886b101ca) (w 0x2c4147867107ae 0xff41a280530a7a 0x45c2be80671002 0x1b5c0a6814f0016)))) (q (q (q (w 0x15a4061856b0296 0x276c0a089ff007e 0x225403187171312 0x26244ff803f0ad6) (w 0x2cc01a81aa80a7 0x19e2eb886e806b 0x15e42be8571049e 0x8ec15481608163)) (q (w 0x2c434f8087006a 0x19ac4808709077a 0x13b41cc84e90e3a 0x207c031871700a6) (w 0x15ac2b484df0432 0x27fc2bc857d0ae2 0x2c08b8329007e 0x1b5c0a0814d029e))) (q (q (w 0xd64ed89890296 0x122c4c485011129 0x14e4ff89db006a 0xdca031c0890f5d) (w 0x1914257843706a2 0x145413086e50032 0x6601b85710476 0x12bc01bc4370869)) (q (w 0x8c0b985d10c76 0x6401e8069004e 0x227c1f180630e12 0x15f42b880530e3a) (w 0x2c08b8329007e 0x52c36b814d029e 0x1efc24584671312 0x120c38b8415090e))))))) (q (q (q (q (q (q (w 0xd44ff856113b6 0xd3c4de88948033 0x6434f81670e12 0x2c08b857d0ae2) (w 0x52c36b814d029e 0x1efc24584671312 0x120c38b845b090e 0x664ff89db006a)) (q (w 0x3b435883510221 0xaa42a1402381ca 0xdc00e83730996 0xfc00c85670a5e) (w 0x175439a84a3076e 0x174431d84af086e 0x1efc20a802302e2 0x5340a7800b0916))) (q (q (w 0x52c36b81170afa 0x120c38b84671312 0x15c44ff89db006a 0x2c01a87bf06a2) (w 0x27fc4ed814d029e 0x6bc01e40199312 0x31401c808704c2 0xb5c1a58155100e)) (q (w 0x123c241848b05b2 0x109c3df8007000a 0xef41df871d0d3e 0x205c1948989076e) (w 0x27fc2418717007e 0x644ed87db0e12 0x20841a4401d800a 0x87c37b402791ee)))) (q (q (q (w 0xaa43b886b10fb2 0x9a406284270072 0x205c2be82d70696 0x9c36b87db0f7e) (w 0xfc00c8005000e 0x1914302861d1312 0x1c5c2b8801d0962 0x276c4ff848f0906)) (q (w 0x643ed843108ce 0x159a00ec00513b6 0x9e16b8895103e 0x2240d640358f5e) (w 0x123c24183290132 0x7401a89db13fe 0xfc00c8989000e 0x276c4ff87bf0916))) (q (q (w 0xd6063817c803b 0xd34392875f021d 0x226a01bc7bf102e 0x262401b872506fa) (w 0x276c3df803f0032 0x29a01bc01d13fe 0x1b5c38e80d905de 0x21404989bd0d3e)) (q (w 0x6440b857d06fa 0x1b142418717007e 0x1a44ed89ff091e 0xb6201ec1c3006e) (w 0x2624372803d109e 0xd3401f8019102e 0xf64ff89db0f7e 0x9a408988930d61))))) (q (q (q (q (w 0x27416b800b0dae 0x26244ed803d0eda 0x1a400e8019007e 0x261c16b4037806e) (w 0x6416b403d8eda 0x12ba029c989007e 0x1b5c3c281870a46 0x90404086030d3e)) (q (w 0x15c4371872d0ee2 0x120c38b84670af2 0xb640f682690e12 0x1b9402989ff0386) (w 0x6400e8037007a 0x764ed8989007e 0x118416b80cf1155 0x27fc4ed8019003a))) (q (q (w 0x118200cc03f1312 0x286200ec2d703ae 0xaec221841710f6 0xcec45b853d1092) (w 0xb4c00581fb0f8e 0x5340a58141029e 0x202c10888f3003a 0x19a00ec36f10f2)) (q (w 0x240434f87090782 0x8ec12e86d70016 0x52c0a7871d112a 0x1f8c49a8117029a) (w 0xa2c14782d70cd6 0xdbc26f801d036e 0x15e42be857110f2 0x1bfc01f89ff13b6)))) (q (q (q (w 0x10d200ec9890032 0x97c28f88cf06ca 0xedc00c86ff112a 0x18ec25784370946) (w 0x105401181710ba2 0x53c005848b0f7e 0x1b5c08b857d029a 0x1c5c23389890296)) (q (w 0x27fc4ed801d0906 0x107c29d40378ae2 0x23d412f822d04ba 0xfc4c1866b006e) (w 0x128c22d80190dfe 0x122c3df84150046 0x15f40a6814f0016 0x26240a586d708ce))) (q (q (w 0x27fc00e84830e2e 0xde08b857113b6 0x99c34f885b1329 0x207c14289f7126a) (w 0x8c25183b7006e 0x105422d86d70016 0x45c0a6814b029e 0x1bfc4c4857d0ae2)) (q (w 0x1efc24584670032 0x27fc00e84830e2e 0x12c2011c1b713b6 0x1c241df87610fae) (w 0x1b940fd887110b2 0x8ec13380b70d3e 0x7b413c8935004e 0x8c31b82d7105a)))))) (q (q (q (q (q (w 0xfc2be8571036e 0x119c4c480190dfe 0x7424187170916 0x158a011c9ff13b6) (w 0xc4c44a88f304c6 0x9ec004874306fe 0x121c3df848b05ae 0x202c4ff89db003a)) (q (w 0x6437f803f0046 0x8442db401d9312 0x7416980370fa6 0x6437f80231016) (w 0x6601f898913fe 0xbb200ec30b0f0d 0xc9c3a540238a9a 0xde24588b4804f))) (q (q (w 0x1d8201ec58b013d 0x164c105403f8646 0x18e1b587f080a7 0x50a033c31f0f51) (w 0x13d426340878e8a 0x27e2c484e68113 0x88a053c31f0c85 0x164443a40b18636)) (q (w 0x31619381328187 0x54206cc59703b1 0xc941b640f989fa 0x41619387aa81fb) (w 0x13ba087c58b0f69 0x162439e4111912a 0x4ce0a387b68233 0x140a0a8c31b13b9)))) (q (q (q (w 0x164439c41558b2e 0x5862c8865482bf 0x59e19482570661 0x1c82058c4f90161) (w 0xc8c07c41a78b1a 0x6be2c9874681f3 0x2672048c0910265 0x1f2437241338136)) (q (w 0x766177883c83a3 0x23b20f0c23b1349 0x163436341e387fa 0x79e2f1863a83cb) (w 0x82e33389550af5 0x1ba210ac0ed0d59 0xabc2f941e783ce 0x1a1450881728433))) (q (q (w 0x1c00480a08447 0x98e1df85ae8483 0x1662133c73b0dad 0x12d419d428b802e) (w 0xaa401e42ed8ad6 0xc6e15785b285df 0x230a191c7070471 0xb1e16482c7009e)) (q (w 0xd341b4805b1159 0xc960818a2a80b7 0x124c51583d90f2d 0x237a193c3250906) (w 0x1b1c38986d90a9e 0x1604241849509ea 0xdd439388d70af2 0xf4c1d98069075a))))) (q (q (q (q (w 0xc9c50d83250f36 0xc9e00287b2864b 0x159a194c7d90dfd 0x222416a432d8a7a) (w 0x1adc35d433185b2 0x47e4bf86ef023e 0x1e4c448886b10c5 0xd262ea878b0ba6)) (q (w 0x1b121a7c9470dc9 0xa3c146436b91be 0x255c2378704851b 0xc9a1b6c57b0cce) (w 0x27411c88d30056 0xdce1ae840e864f 0x199a1c1c0190bc1 0xda445c4399877e))) (q (q (w 0x1404a817a8773 0xf0646786e482f7 0x77600f81dd0395 0x33618180cd0991) (w 0x252c04881f91191 0x1a7c12786fe8123 0x18a429b81b08787 0x18821e6c4cf09a2)) (q (w 0x43403680e901ae 0xc426b80a90216 0x10f438b40318002 0x1b649789210322) (w 0x2a64978a251241 0x35e2cc80ef1165 0x10405f81250515 0x15dc4878659095a)))) (q (q (q (w 0x18a2020c1430b02 0x35a05fc40909a6 0x2fc466812102b2 0x169c020837706f2) (w 0xbe417b81d50b3e 0x152c2f586630ab2 0x14040b285810aee 0x2a40368143073e)) (q (w 0x18f43e086450b8e 0x63434f86c50b3a 0x6440c184590e2e 0x113449785551242) (w 0xbe01780708083 0x169431983cd013d 0x221a038c5990b46 0xbdc08383f706be))) (q (q (w 0x242c06980e908a6 0x2a4036854b0242 0x18c432285cf0b8e 0x1a7c362859d0c76) (w 0x60c22c8717031a 0x24bc2aa89210322 0x243a04fc041089a 0x2fe0a18379024a)) (q (w 0x138c036809f00e1 0x104284802f09c2 0x11642ce86450b72 0x2fc054869f089a) (w 0x5940c186c50e2e 0x50c1cf818d0a02 0x24bc2aa89210322 0xbc1558030805f)))))))))) (q (q (q (w 0x171c02084e10a12 0x1a7c2ce86450b72 0x60c22c86c50e2e 0x6342808165089a) (w 0x24840c88143073e 0x2a4036892f0aaa 0x18cc06a80a4805f 0xcc07485990b3e)) (q (w 0x171c2e782af0002 0x191427184e1049a 0x167445880bf0c82 0xbc36287170d3e) (w 0x14040b280a900da 0x11640c68143073e 0x155449081910306 0x21a000c44d125e))) (q (w 0x24840c6869f055e 0x24840c88717125e 0x24840c486b1125e 0xb044b6402f925e) (w 0x155440981b70366 0x63 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,68727060783167),(1,27202970889757340920266758),(12,123),(14,1139531114798792861),(17,11585118260681968443421),(18,96768768688296),(19,1288072927291629590),(23,852031),(24,596757223754376423344484581501),(26,6936818032266620067982),(27,139104395944141),(28,65289410679054060817121415),(30,1441220604597854264),(31,166029477404714),(34,767541564884107827507225780246),(35,4612122900030191558685),(41,1585329197751697425),(45,1085484072322015371),(49,128107736064201),(51,1288061931101593614),(65,23575750664013640577925126),(68,196820165247014),(72,56523739143566725542404230),(83,11806492703664504242205),(85,66801232157986431163744398),(88,11142342363015744405542),(91,1085473625216540847),(92,708186330525516752222712700947),(94,316950433490421316859829141564),(96,111838108862849959108231252),(97,1441187619047546897),(98,33247194222517308153315342),(99,103366643605651),(102,626463554120966713038775500956),(108,240188176272882659873069162527),(122,842260551761551502),(123,10268893322),(124,576527825667178510),(126,252222471934263318),(129,1139534415615615175),(130,33247231138525652732526609),(135,562985691509096470),(136,131957301805243),(137,8080606234080313499791),(140,37783433363960438070951965),(141,990912328102273181),(143,8043618172539943247899),(153,932341891634372743),(158,102814874558598),(161,639039),(162,563010430923399216),(168,1441222253865304111),(169,981871590655615111),(170,36876406899304394916347960),(175,72846488431796697214468152),(176,626464155299982222030581252152),(177,279803768429039432424491483185),(178,1080987069696835665),(179,1441187619047702576),(183,132505983885488),(184,1288063580369010710),(185,1288063580369010702),(186,1288063580368977934),(187,8043712753078981705863),(189,113812004266123),(191,1013431426891784399),(211,549501282852257848),(215,4501514514075243634750),(216,222104838832168),(222,265740418715836455),(224,1823983689688825871),(228,113262583472192),(232,932341891298746414),(235,14161445043),(236,160950642849342197247462424582),(238,1368201),(240,96218407903247),(241,9335137992516986101964),(242,131951865372700),(243,4868288382116490539759011220914238),(247,132505983983792),(255,1085491220020134095),(260,63140926257734657715737494368144728136),(261,41874860429884020550038010455246176318),(262,97318457401482),(263,708169410360627974136431861807),(266,981868287690530839),(267,15906611389),(268,38690127755700154541785113),(271,3288653839),(273,86446239720617420114878478),(275,747788324590704287064929910798),(288,927828394523099279),(296,33851841631294956146851856),(297,106115422871725),(299,1572993),(305,316949526353276192526797619217),(306,38690127728651067040546842),(307,1288116361356320782),(309,166076073260870159398888533439735866146822),(312,132506252378321),(320,549501281308737583),(323,936862533222195342),(326,139102986379445),(328,139104060408020),(330,7859263338288086687922),(344,11806492703664504217625),(350,309521886338902306919232798776),(351,12886417560),(353,12416557208),(355,6368978691052274390141319340474408),(356,11585104750433446281242),(357,11585104750433446215706),(358,11585104749883086422042),(374,61149619800487808919360614663321403472),(375,175930249584699),(376,37782510950181813489213480),(381,37478951172067865624117276),(393,139104060145844),(395,1085463728604979342),(396,981898527750832263),(397,62128917176345),(398,96718788228419618752159773),(400,1288079525166702606),(401,932341341542989970),(402,139103322218607),(403,981898529965686943),(404,1441257442465267760),(406,1139540462325432500),(408,65893393987035604224016527),(410,12416442431),(412,170428664815654),(414,222656742391880),(420,10589300389798348013590),(421,846779546699251858),(423,128104447197230),(432,1085495067035623600),(433,7416487435122425118868),(435,1085495067505189033),(436,132505379938511),(437,10552240221735673389070),(438,36225641447798128090196830449054711870),(439,1139544860908855483),(441,230281330858954635311359008774),(449,237503102435390),(452,8855364983771751915550),(453,9335137990317962666160),(455,1966209),(456,5132043903511762050329466895646862),(459,131951999590430),(460,316949526353276190327774363665),(461,123709823778905),(462,1080969473349263407),(464,12322920481182758551622),(465,12322920481182758551566),(466,563003285909930009),(476,1085487371192492230),(480,96767157788718),(481,105562780868657),(488,116562259992721),(490,1135039611141693582),(491,3547423),(495,1135039612819579088),(502,1008923428546789520),(504,3481969),(508,104575478007445987801645062),(509,111225750706034054863126600),(512,8855301932278463569979),(517,500954135271363485617536906129001884811281),(519,28110329535413350150782982),(521,527418073891008798754985894024),(522,14832787611),(525,1085495068646301872),(526,38690127728653816021090352),(530,37783433282878050847359005),(533,702645106834112535),(545,1085463728806281351),(548,123709622419609),(549,132505110650929),(552,38689684921226002723741710),(553,12765696388745191374874),(554,12765696388745191309338),(556,1135030266030686301),(559,846779546229489707),(569,67077793128495),(570,1837521980522823709),(571,1824026575072108616),(574,37480131907821365445066780),(575,842269348257308807),(576,792338148881836467957459828792),(580,121510733349021),(582,1697298636805591089158),(587,139103053611165),(588,4132561606655254822952),(589,1585329197751697487),(590,113810124955694),(591,12765583798204147130397),(592,193520556695625),(594,1085487371528044751),(595,1139516821147435051),(596,9335151511560460394648),(599,1585337444088905816),(600,1585337444088905808),(601,1585337444088873040),(618,4612194985115711602740),(621,1585390222727413840),(626,132506990485680),(629,139104395591853),(637,522470889263661112),(639,13825335343),(642,8043645193034236928064),(643,1139531116342124698),(647,38690127728652164672962574),(649,38688024556625685324677134),(657,10201342041),(680,16912957563),(681,4722861928860394709014),(694,9335115471769533120691),(698,4612181450124687704093),(701,38690127728671410220630078),(703,76473413374560222181712043),(705,563010432466927672),(706,1909596618937450558),(707,2064513),(714,1441214007528063023),(716,213856219643910),(717,1288061931101593622),(719,213308745809960),(720,220457719136328),(721,222652312666118),(722,224851335921670),(723,224853617901608),(724,1080943079768596527),(725,132506722107441),(728,3547451),(730,38690127728652166350913558),(737,3449113),(738,3514649),(739,3547417),(742,128104917229738),(744,3383583),(748,3514655),(749,316949526463875575679866322961),(750,1085497267669303441),(751,1139516821147631770),(752,1945625415956414526),(753,1860057023036375102),(754,3186987),(755,102815008776326),(759,9298244508215709925551),(760,3449191),(761,38690127755700154541785144),(762,1891582220427968574),(764,70427972705310178425430154),(765,93469629595694),(766,114363102478537),(768,1873567821918486590),(770,3547447),(771,3383611),(772,15101272268),(774,206715971444761),(775,1927611017446932542),(776,1139526716819398811),(782,3547457),(783,3318099),(784,3099395317538511470598),(785,1013430876934668495),(786,58035412769258448464633883),(787,3514715),(788,224306009833544),(790,3514703),(791,1135039611208818888),(792,3383643),(795,1139516821147566234),(796,1135039611208827080),(799,38690127728653815618330641),(804,123709890977992),(805,3481959),(807,4722915982501283708954),(811,576527825734328334),(813,38690127728652164672995350),(814,1860053724098740274),(815,3416435),(816,3449203),(820,837765749099577482),(821,846779546229653676),(822,522470888995160120),(825,549502933797634110),(827,563010432735363132),(828,116011027513491),(831,157232243359769),(832,1292567181674299414),(833,38690127728651067040612378),(835,114363102224523),(836,1288061931101593625),(837,1139543210836205768),(840,869281595943796752),(841,139104328556725),(844,67077591801904),(850,4501501003276361531454),(851,1139544862251253964),(855,123709286916303),(860,4501501003276629966910),(864,316949526353118542348436193318),(865,792349332072929274772731707448),(868,37782510927659966860296221),(869,106393072869272052497653852),(870,3099395317540793450536),(874,9298167939323516395550),(878,65893541569970098078474267),(883,871585957584286619852113453147),(884,106394327491067842671681628),(885,105565598990393),(886,7600896314770914394139),(888,1085470876840091821),(891,252229069004021774),(902,576521229469966362),(906,120960977428627),(908,5756032738067560767504),(913,113813010628689),(915,16107552879),(916,2629919),(917,623989487689213115941758943292),(920,871585958027251676400141205601),(921,38690127728675258242678840),(922,3449209),(923,3088705),(925,1288082821822488590),(927,8264979067335235330075),(928,14564294809),(929,986399381686542483),(934,316941969755170284161674199062),(935,132504104607790),(936,1572921),(937,510084495378747827149696221318),(938,1139544862250991788),(939,10551893428619366809617),(940,990912328639299788),(941,9335137989766931775669),(942,986399379740115086),(945,114852565098911132447154205),(946,8855419025868775497821),(947,932341891634348167),(948,10551816859179364302865),(949,936862535235395729),(950,102816082509963),(951,12987084341976249262157),(952,170428664791078),(953,15637995687),(954,11806479192865823457309),(955,2629947),(956,1918668573440794230794),(957,106115288629401),(958,1425471),(959,842267148361449518),(961,1441220604597854256),(962,3514721),(964,139101174472872),(965,3449143),(967,522470889263595545),(968,9335038906177552965786),(969,3416379),(970,10588980570453130428442),(971,981899081869263046),(972,4280040977606113722424),(973,139103322218696),(974,1139531116141191322),(975,138554371711148),(976,127557308907632),(977,3481903),(978,846779546028318867),(979,986391685037965471),(982,1085497268139204777),(983,1085481323139809415),(984,3383607),(985,981898531508961418),(988,132503030800430),(989,2547999),(990,3547439),(992,3416445),(993,986391134678106271),(994,869293696008708268),(997,9335137992516784750799),(998,213310893555784),(999,1080977170870689822),(1000,990912328437547147),(1002,106115557187752),(1005,986403780940742794),(1006,788217356300238987),(1007,842269348257251467),(1008,932341340804694166),(1009,1085473625686343855),(1010,36874451373274903330635798),(1011,103366643884202),(1012,1139543211977187537),(1013,114363102470286),(1014,8597119600882410184846),(1015,1139534415615623375),(1017,138548934615101),(1018,139104395993293),(1019,316949525873638328063060754458),(1020,842269899086880907),(1021,936862535235526801),(1022,83572547854352),(1023,1966191),(1024,76473450488742895968469198),(1025,132505715417264),(1026,792729753027223687),(1027,139104395690157),(1028,96218677321870),(1029,103366643843242),(1030,132503232192558),(1031,8043712770123626700938),(1032,38690127728653816021057584),(1033,1135039612819210412),(1034,9298244482376448442537),(1035,1139531116543705242),(1036,1135039609061081256),(1037,114363101986951),(1038,986402131404865678),(1039,16443138194),(1040,986391134476787871),(1041,96216797241383),(1042,8892199941622327533721),(1043,87421308977286),(1045,10551816859179364335633),(1046,102816753819802),(1047,105563719933982),(1048,6899915548466227757198),(1049,539798683541863223797553971335),(1050,1425519),(1051,842270998531358858),(1052,1139531116342493384),(1053,38690127755700154139131954),(1055,1693423834541760568),(1056,1288079523287638041),(1057,986401578427768970),(1058,120410080764051),(1059,1085497266461343889),(1060,16443449524),(1061,38690127728653816021090360),(1062,945868085222645907),(1064,792726452680319022),(1065,139100838338653),(1066,990912328639144083),(1067,113812809334922),(1068,1139531116140675211),(1070,869297543829495962),(1071,1085491220020060364),(1072,130307229155533),(1073,172627352576026),(1074,96768432914478),(1075,37783433363960437534081053),(1076,12765561280205473407007),(1078,869297544366366874),(1079,10551893428619366842385),(1080,95669055742095),(1081,85770296336475),(1083,72846488431781304051679288),(1084,1139540462862344379),(1086,302090617960550521088399245343),(1088,1139544860908806301),(1089,792729753094414482),(1090,986401580642582675),(1091,37783101318056363772248104),(1093,130305953980587),(1094,12685041810),(1095,102815746965650),(1096,170428262187030),(1099,1139544860908806325),(1100,132502963167313),(1104,869297544769175725),(1106,1139543211104665800),(1107,208915598639164),(1108,10551974491763392094230),(1109,139102986330258),(1110,132505044336841),(1115,1139542659738009772),(1116,1085487370924056774),(1117,4612082370932885651512),(1120,13024536355101066608728),(1122,1441220604597878837),(1123,1819489987075645487),(1125,102816485294234),(1127,96768768532615),(1128,1085463729074946190),(1129,96218677100678),(1130,139100771688618),(1132,15637733510),(1133,103366643761299),(1134,8892344070006086434985),(1135,10551947471814895312910),(1136,16443400372),(1137,139102919499930),(1138,932341339932188810),(1139,113811198722191),(1140,8117553796213210497158),(1141,139104395583661),(1143,98416425255046),(1144,837765748361379974),(1148,72846045570359781437407376),(1149,114363102257291),(1150,869297543829471378),(1151,76473561110659443088392348),(1152,986402131606364295),(1155,170428262187046),(1156,1139543210769096904),(1158,927828394320977935),(1161,1523775),(1163,846779546095444138),(1164,102816753819818),(1165,102266997956777),(1167,96217939001479),(1168,1294399),(1169,102815948431406),(1170,1008892088639234076),(1171,981868288160776281),(1172,1085495068646342832),(1173,12416508038),(1175,1572927),(1177,837766299459616934),(1178,1139516821147680944),(1179,1085491220020134100),(1183,206715971575864),(1184,16913268865),(1185,15101075486),(1186,96768768655499),(1187,128104850071694),(1188,981898531710288010),(1191,309521886338902306919232765981),(1193,869298093988094104),(1195,7600761199081552486428),(1196,1067455378080784550),(1197,96768767614991),(1198,117111814414470),(1199,106114751783024),(1200,76471937635017831065223308),(1201,8892267494516890919078),(1203,1085473625686343860),(1204,708177872841365309530366246959),(1205,170427658133545),(1206,869297544769167533),(1209,9335156015159752204460),(1210,8080516174183870578843),(1212,1139513522210095258),(1213,8597119600882410184863),(1214,9335137981520594567344),(1216,9335137989217175961781),(1217,1139516821147631786),(1218,96768767647783),(1220,1523835),(1223,6862981525173181931655),(1224,6862981525173181939879),(1225,1085495067438088337),(1227,2064501),(1229,93469830922286),(1231,846779546430816403),(1232,37782510950181810334679046),(1233,1751932692720738310),(1235,170435510018098),(1236,213857092165642),(1238,17833574498879822037737478),(1243,16913219707),(1245,96768164479022),(1246,1085484072322023622),(1247,6789090952341407989849),(1250,932341341542989959),(1251,2140020494574620327942),(1252,1085473625686343726),(1253,5756032695184325312527),(1254,106114953125934),(1256,12886147129),(1257,10201079865),(1260,29319735024444029135831046),(1261,1785979),(1263,9298140877039728304144),(1267,1747449987707011144),(1268,85766269542459),(1270,1135039612819316912),(1271,138553095626845),(1272,9298023790046486437952),(1273,139104395731117),(1274,9334921798841265389721),(1277,6862891436128740794384),(1278,16107036719),(1281,6862837345655286128655),(1282,1134990677303369817),(1285,1085481873164558512),(1287,12953264144),(1289,932332544376094859),(1291,106114751733806),(1293,16107815023),(1294,8597020504648110669993),(1296,94905178115550791935975453),(1297,131953878491194),(1299,837765747488931879),(1300,981871590654828571),(1301,1687663),(1305,1139543211977154767),(1308,128106930692230),(1309,172633727926331),(1311,1013430327245922507),(1312,10200801303),(1313,10604445719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521581,get4 s2521581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2000c0010e39 0x6243be800104be 0x132c49789211226 0x97c2f74001805e) (w 0x6240ca8330805f 0x25b417f88d10586 0x6e2018c81303ee 0x2342019c7d5104a)) (q (w 0x6240fb82ff0662 0x136a020c44d032a 0x157c26f851d076e 0x174c2e887c10c76) (w 0x11342aa84590a96 0x1a416f86d706d6 0xcc0f489470fc6 0x6240ca89410082))) (q (q (w 0x155422680310002 0x7a416188188083 0xc418087e30082 0x1040d48555089a) (w 0x18ec51585e280db 0x42a585550dce 0x1b43fc85f90e2e 0x155422680311282)) (q (w 0x7a440c40418082 0xb0c2aa844d0062 0x2f2036c041033e 0x23c28e8a2b09be) (w 0x1f544a38941015e 0x116403687e305be 0x155401880410332 0xc6000854b089a)))) (q (q (q (w 0x5d40b8806f1345 0xac44d64041863e 0x1be076810480db 0x3b433f82af0d01) (w 0x21e4f9866a80e3 0x21b204fc2450209 0x3b401340a58282 0x2a6247811a804f)) (q (w 0x2be11b831711f1 0x1262018c25f0061 0x6cc50e40bd840e 0x34e0fb88d4817f) (w 0x3561da80610f65 0xd6421c82830d99 0xcbc3998543040a 0x178c30985f50e6a))) (q (q (w 0x4163f6851e81af 0x1a2a083c5150b99 0x4356410d867e 0x254c40941218d6a) (w 0x16a092c25f13da 0x11ac3e6405b8682 0x18ec205415988d2 0x129c11242078ca2)) (q (w 0x9364158073022e 0x1a6a145c9730ea9 0x27e3698713013e 0x207a155c58f0965) (w 0x47450140cb8196 0x143c4e5865b0a1e 0xabc02280708563 0x3b42ea878b023a))))) (q (q (q (q (w 0x64436286d70d12 0x1c5c12b8577033a 0x68c35840458b1e 0x1c5c12b86f3008a) (w 0x1c436b40458b1e 0x45c0d181910d62 0x15dc4c1863704d2 0x161c12b858f0e2e)) (q (w 0x10a022c1ed008a 0x10d408a83630042 0x10e2c787168043 0x1182038c33f12f9) (w 0x250c12b42f98906 0xc5e1ec83b085ff 0x312198c7ef0b0d 0x243436880ed0386))) (q (q (w 0x1aac2b981a50322 0x11419882570346 0x7fa062c5870fd2 0x31438483319466) (w 0xd240b840c58b0e 0xd041b283b8867f 0x314021434989ba 0xd660d182c0818b)) (q (w 0x95a1b1c2570676 0x1dc34843658322 0x1de25582570102 0x1ac217fc2ff0085) (w 0x8a42fb85d9004e 0x95c0d185770ae6 0x64403b82ff0386 0x10c062804504ae)))) (q (q (q (w 0x9140378942804f 0x1142b981a50d3e 0x68c35880270e3a 0xb22013c04304ae) (w 0x2562022c2e904de 0x1be01386e51322 0x72c467802b0869 0x9c372825704be)) (q (w 0x284120883280ef 0x12f408883d90eb2 0x14f442488e10686 0x6941b28831128a) (w 0xd8c0ed8879033a 0xcec021836f051e 0x31612b80270dca 0x1b9419d891b06c5))) (q (q (w 0x3140218257004e 0x3141478568818b 0x1d4a062c2570676 0x1dc02e815300c6) (w 0x334416891909ba 0x95c01386e503d2 0x7a40dc806f050a 0x6941b2851f0a3a)) (q (w 0xcec0d182c3033a 0x120c12b84b9096e 0xcb202ec043018a 0x124c02e869309e2) (w 0x68c16180c50922 0x17602182570676 0x1b9402e825f071d 0x1b9202ec257004e)))))) (q (q (q (q (q (w 0xc3418780270f8a 0x172031c25700ba 0x10d2037c2570f12 0x28a43f2835501ca) (w 0x256440081bb131e 0x146c1f284bb0972 0x15c405f841b0a3e 0xc3c16f80270dca)) (q (w 0x1bc02e83030622 0x95c0c8827300c6 0x290408e833e80ef 0x1dc062c1e5072e) (w 0x68c02e83110322 0x1de03182570aee 0x31612b85770189 0xff45148a430fc9))) (q (q (w 0x146c49489590376 0x1dc0c880c5017e 0x15c403781a304e6 0xc4416f80270dca) (w 0x18c12b805d0606 0x17418186f30086 0x1f0a013c58704ae 0x183a021c7db019e)) (q (w 0x133438e405d804e 0x9cc15182c680c7 0x214c2bd406f83a6 0x1de013843d0432) (w 0x12ba062c0270665 0x9c2a240cd804e 0x796013854682a7 0x150a12bc0270a81)))) (q (q (q (w 0x9c288426f804e 0xa8e013850c850b 0x157a161c0270ab1 0x9c2ad42c7804e) (w 0xba601384b08593 0x143a17fc027065d 0x9c289430d804e 0xcb6013883e861f)) (q (w 0x16d2197c0270af5 0x9c3a64333804e 0xd9601387f686c7 0x17ca1b5c0270bc5) (w 0x9c2f04377804e 0xe3e01385f486f3 0x16121cbc0270c01 0x9c32d43b9804e))) (q (q (w 0xf4e0138682879b 0x1b021edc0270839 0x9c32b43e1804e 0x826013820887c7) (w 0x1b2a132c02704c9 0x9c37443e5804e 0xfa6013870c87cf 0x1cca1f7c0270e61)) (q (w 0x9c31f43f7804e 0x102e01385528813 0x120207cc02701f1 0x9c3b74417804e) (w 0x107e0138810883b 0x193a18ec0270639 0x9c2ed442f804e 0x29e01380a6887f))))) (q (q (q (q (w 0x11420a8c02702a1 0x9c105444d804e 0x1146013883a8417 0x79a1b6c02706d9) (w 0x9c42541e7804e 0x866013821888af 0xca2176c02705d9 0x9c1314329804e)) (q (w 0x1b6013806c84c7 0x35a1ccc0270731 0x9c1c140d7804e 0x81e01382068707) (w 0x1a5a013c0270561 0x100437a42b18552 0x11761a9880e8803 0x1c6a234c6b90e2d))) (q (q (w 0x1c7a23cc70f0002 0x1c4a240c8c10002 0x18c422986ad0636 0x1c5a18dc3e70c76) (w 0xf9e22c81e783ce 0xca2229c00508b9 0x114c515836b0c26 0x24bc04b82370476)) (q (w 0x117648f814b13b6 0x182421a82950809 0x1fcc0dc871d00e2 0x7dc11582d10786) (w 0x184c20b841f08ae 0x1bfc13489db06d6 0x63c15f89d10532 0x40423f80070316)))) (q (q (q (w 0x11740e3802b0376 0x276c497838f0f16 0xfe214ac91f0296 0x1b14384846f0942) (w 0x114c14a87170e22 0x18ec08b847f001a 0x24bc02e862706d6 0x28ac48f814b13b6)) (q (w 0x3648f814b08a6 0xdbc20a81ef0869 0x20640dc8935051e 0x94c0e3891f04be) (w 0x71e00681010056 0xcec19a828b07cd 0x220c168814b13b6 0x94c23f81891456))) (q (q (w 0x52c22981c7000e 0xa3e0068191123e 0xfcc21a84370901 0x50c23c831b07de) (w 0x32c254845908d2 0xa3c19b822b05aa 0x45c01581c702ca 0x114c51589db031a)) (q (w 0x6440c4891f0296 0xae23f8101001a 0x1c7c00089271181 0x1164234847907de) (w 0x1e3c38b400182ca 0x1cd430640cb82ca 0x1c5c3b282850ca6 0x32c233856b09be))))))) (q (q (q (q (q (q (w 0x425486b10a5e 0x2bc168823b02ca 0x28ac0158239046e 0x52c23f89db08a6) (w 0x6340c48191123e 0x1caa000c097001a 0x229c38f400d88f2 0xfbc015c63d0f82)) (q (w 0x20845158459001a 0x27b44a385cd013a 0x60c12f82df0faa 0x25e0c4818d0322) (w 0x1c6a057c1b31029 0x20b416040cb940a 0x62404b87e3015e 0x14f447f409784be))) (q (q (w 0x7a43f0851f07da 0x20840dc80ff0322 0x13ac416834b031a 0x60c31b8303126a) (w 0x177a04bc25f012e 0x25c31b83030afe 0x1ffc00c81e68287 0x1f840bd8826838f)) (q (w 0x1db402141e78002 0x1c7a021c82111fa 0x71c23c8121074a 0x79c0b2804308b2) (w 0x6340c18143012e 0x42f381910312 0x25e00085e68087 0x28aa090c0010015)))) (q (q (q (w 0x50e07f80970fc2 0x50c0c6c2a908ad 0x24bc46d82df0dfe 0x1c7a0a1c1210086) (w 0x10dc0f7858302c2 0xd5451c8360838f 0xf0c38e81c7086a 0xdac30983290552)) (q (w 0x22c3f0892f0002 0x25c07f817d045a 0x50c09080430dfe 0x48407f87e11456) (w 0x28ac0c6408b812e 0xb5c16f8043125e 0x10c37f808b019e 0x25c09080ff0fc2))) (q (q (w 0x22e15484248087 0x10a090c53104dd 0x404840438032 0x604b80430fbe) (w 0x10e37c81c904c5 0x2902048c1350fb9 0xf1c0b140978346 0x50e20a8434826b)) (q (w 0x1dcc2798393075d 0x8dc1ee8993108e 0x84c2754163811e 0x1cc1f1418d900e) (w 0x6cc0fb802480e7 0xfc423382ec804b 0x1bfa0e3c3b90d72 0xaa417f41c98d32))))) (q (q (q (q (w 0x7de16f87a683cf 0x1ae2109c3b70545 0x9140394135826a 0x2ae05584bc80e7) (w 0x8e636b87690d3d 0x2ae1fe86af0155 0x1b92122c37d1039 0x2bc40c426391a6)) (q (w 0x4241b9810a815f 0xb945104285870e 0x3140f08174851f 0x5ca0f0c61d07ae) (w 0x267a14ac07b025e 0x93c20f42a3860a 0x5cc39480c4857f 0xd141fe88388583))) (q (q (w 0xc1621e832e85db 0x5c218dc31f067d 0x24cc372431f8f2a 0xcde0d089d0866b) (w 0x244c3be80011241 0xd8600086e4867f 0x1721b9c88b0521 0xcfc1bc43a5867e)) (q (w 0xa544d48158875f 0x1a9419785d90776 0x5c202ec33f00ba 0xeee19f829b0f76) (w 0x8a2153c2a7014d 0x115c3de82df08be 0x892114c33f06f2 0xcfc0624225867e)))) (q (q (q (w 0x59e19f8166818b 0x5d20b8c33f02e1 0xcfc0b94175867e 0xa6e19f829a82e7) (w 0xbfa14ec33f0539 0xcfc14c42ff867e 0xa7e19f829e8533 0x15d2186c33f0619)) (q (w 0xcfc1974379867e 0xf1e19f8798865f 0x160a1f3c33f0ee9 0xcfc19943ed867e) (w 0xd8e19f83628667 0xdda1b5c33f06d5 0xcfc1c74377867e 0xe5e19f8396871f))) (q (q (w 0x21da1dcc33f0771 0xcfc1e643f1867e 0xfe619f886e879b 0x231215ec33f0579) (w 0xcfc45d4415867e 0x114e19f88de884b 0x1ae222ec33f0d49 0xcfc339445f867e)) (q (w 0x11fe19f867688f3 0xf821edc33f07b5 0xcfc36443e1867e 0x69e19f81a68903) (w 0x4621fbc33f07ed 0xcfc0d74119867e 0x55619f8154835f 0x105a0b0c33f02c1)))))) (q (q (q (q (q (w 0xcfc4a74417867e 0x124e19f87568917 0x1b0a20fc33f083d 0xcfc05c4499867e) (w 0x57e19f815e8173 0x10fa113c33f044d 0xcfc135443f867e 0x30e19f80c284d7)) (q (w 0x1132251c33f10f9 0xcfc433444d867e 0x82e19f820a894f 0xdb2228c33f08a1) (w 0xcfc22b436d867e 0x86619f821888af 0xca2111c33f0445 0xcfc4154329867e))) (q (q (w 0xe6619f83988953 0x9a126c33f0499 0xcfc06b4027867e 0xe0e19f838281af) (w 0x79a03bc33f00ed 0xcfc02141e7867e 0x22e19f808a8087 0x71a234c33f08d1)) (q (w 0xcfc11c41c7867e 0x78619f81e08473 0xafa14ac33f0529 0xcfc16042bf867e) (w 0xc1619f83048583 0x4d218fc33f063d 0x181414e4135867e 0x1c9c19fc1c3075e)))) (q (q (q (w 0x5ac08f44ad8dca 0x12be4c78932823f 0x15fa043c303010d 0x47413244b18606) (w 0x1a4042822684cb 0xebc30e81e6810b 0x5ec478881c844f 0x25604a837d000a)) (q (w 0x1c7c37f82ef0de5 0x19240bf85fc85df 0x11a2259c37d0fa2 0x13f400c83ad076e) (w 0x12cc1be846308ce 0x2121d6c0950dca 0xebc3de82450386 0x25437284fd0032))) (q (q (w 0xf8c11d816e810b 0xd341a280850032 0x2543728463075a 0xff41be824500d2) (w 0x1c7a042c37d08ca 0x1b14139802310b2 0x26241d785b10de6 0x1b9427e8057027e)) (q (w 0x1b5c042814f012a 0x1882011c0850292 0x15e14d832d04ea 0x167a042c6690dc9) (w 0xf6c20f82f3056a 0x2561b58613082a 0x4fe1e982970799 0xb3417082e30ef1))))) (q (q (q (q (w 0x5cc2e9879310c6 0x12c3bc414984e6 0x3c235840e848b 0x42406682ab06ba) (w 0x180c2e287850216 0x1bdc14d83bb0092 0x4bc142429781da 0x1cec06682ab001e)) (q (w 0x17643c2810b02e2 0xd92007c0ed0b8a 0x1484097846b0a4e 0x16ec2de85990b42) (w 0x4405d841101b6 0x9fc085810906be 0x11ac1ad80568177 0x334155812f002a))) (q (q (w 0x174432281710e76 0xa7405d85c10b8e 0x19bc301860d03ca 0x10f40768297001e) (w 0xabc07683ba801f 0x1dc441182cc802b 0x2ee139801480af 0x36e431877703cd)) (q (w 0x182c3b889850599 0xfd44ec412f8c06 0x3341748385009a 0x1e140b98869093e) (w 0x9fe23785d90c4e 0x8cc15081bb0531 0xb3416f81ed0676 0x9cc301860b10c6)))) (q (q (q (w 0xce01981ac8467 0x58214bc1e70dfd 0x16640ac42b588ce 0xe841d1801706ae) (w 0x4ae14a812b089e 0xa544d489e700b9 0x94202ec3a50bb2 0x1dc417082e3039e)) (q (w 0x11fa14ac1e70d32 0xbdc23f42f390e6 0xcb61e883b085ef 0xd5e11d851d0739) (w 0x1b921aec08f0dc9 0xc4372426184c2 0x17b44b581f286bf 0xbac4d485a30b3e))) (q (q (w 0x10bc1f480450096 0x19c08e80f301e2 0x9ba022c2731152 0x82444384d5055a) (w 0x1d8c23d843b0872 0x19942988119094e 0xbdc00c836b0cea 0x65436241f388f6)) (q (w 0x22da0f9c71f03e6 0x202c108877b12ce 0x1b92104c3030626 0x1a7c126820712be) (w 0xae419d819f0476 0x11437983030412 0x62436b81950d8a 0x16c430283d70f7a)))))))) (q (q (q (q (q (q (q (w 0x11600c836b0706 0x44c00541f383e6 0x4cc4a3833b05a2 0xcc05785cd0e22) (w 0x94c0178031033e 0x1c7c0ca825f02f6 0x1bcc1398046805f 0x1b5c255871f005e)) (q (w 0xbe0ca86c50312 0x106406f88e90e21 0x45410b836904fe 0x39407980f10676) (w 0xc6c15d87ad0a3e 0x7740e588d90466 0x1bcc49984af023a 0x97c00c81890dae))) (q (q (w 0xbc0c681950d8a 0x1ffc51584fd0dca 0xbc0c689f503e6 0x28ac3ff86e504be) (w 0x283a017c1f309fa 0x1c24515845d077e 0x11e402289968063 0xce00c871d0ffe)) (q (w 0x24241e7862f1379 0x110421480330062 0xbc21b8741088e 0x107402e402f8032) (w 0xc61b5863b0816 0x11ac095805d0799 0x10ec22f85d90c5a 0x286c0d783bd074a)))) (q (q (q (w 0xa7a019c71d0e12 0xc343028069144e 0xbc2914045875e 0x1a7c1e5845c808f) (w 0x97c12e871d0ffe 0x117444c83f680bb 0xdbc11986f28257 0x238c3c2852f022e)) (q (w 0xda4155866d090e 0x28ac092851f076e 0x1740d3871d0256 0x11c01786b1055e) (w 0x25ec03482668313 0x1e1415583b7020a 0x794338866f07ae 0x4ac51581890996))) (q (q (w 0xabc02e81a70e3a 0x64023802f0d62 0x1ac4157812a8313 0x97c38e89db005e) (w 0x66434f83cb0e3a 0xcbc22e846f0d8a 0x6560c489db0e22 0x147c3f181e90691)) (q (w 0x1a7c1e5871d04be 0x6244f783110332 0x99a0eec3b70e12 0xbc3588069013a) (w 0x17450587fe813b 0xf5c04e83b10702 0x23ec0ee80cd0c8a 0x6540c489db076e))))) (q (q (q (q (w 0xc443f141dd8e12 0x1dcc0e5812503b6 0x8dc11a80d506a6 0xf5c04e87ff04be) (w 0xbc0ee82ab0c8a 0x27638481950312 0x1bcc093805d0465 0xf5c42086d70002)) (q (w 0x11bc06686450f0a 0xbc358809d0d8a 0x60c489db0e22 0x41cf8a2b0329) (w 0x3c36b4001808e 0xbc35882af0306 0x155c23e400f8d8a 0x334206835b070e))) (q (q (w 0x1cd431d860d03ca 0x17542e88019063e 0xeec07e8171037a 0x3b421e82af06c6) (w 0x1760cc8238808f 0xaac06680110509 0x1e2c31d810b053a 0xabc2ea85d10b86)) (q (w 0x11c096805d087a 0x3c36280010dca 0xbc35886d701da 0x176405c80028023) (w 0x180c024807d0b8a 0x9a400a829b0dee 0x3b400886f3014a 0xabc00086e50dae)))) (q (q (q (w 0x1b1401786b1087a 0x1b140c1800f0e22 0x48c0f882ca8007 0xdbc03b86f305be) (w 0x11d438f87930b4a 0xe5c1ad852f08ce 0x8641fb832f0232 0x4372883508ba)) (q (w 0x3bc001843d055e 0x6401786b101d2 0x1b9427e832e801f 0x1ac400c843d0002) (w 0x5744314011805e 0x17143c9810902b6 0x5644886030bfe 0x1dc45580870e4d))) (q (q (w 0x5437983030e2a 0x11bc23d87110e3e 0x3c00c801108ce 0x4157843d0006) (w 0x79a000c02f0d62 0x18742b4800385be 0xaac33686450a5e 0x46440871e801f)) (q (w 0x641bb83ed0a5e 0x14bc2988010802b 0x9441e484768023 0x8840e781b105f6) (w 0xa6c14e820504da 0x19c430e86050652 0x441e381530cda 0x55423386f3002a)))))) (q (q (q (q (q (w 0x1b1400c80010dfe 0x7941db844a8023 0x184c33282ab0652 0x224430187b10f0a) (w 0x437f81550e3a 0x112c0f240158032 0x430986650652 0x1b5c0fb81e6805f)) (q (w 0x87c33881750c3a 0x8ec28f84cb03ca 0xa742e880010dfe 0xbc3d8829b04d2) (w 0x1cd426081e4808f 0xa7402380c50c2e 0x5841db802f0f62 0x11bc38f8711001e))) (q (q (w 0x5437980110902 0x1bfc0aa871d08ce 0x20d2008c0190002 0x1304483401584b6) (w 0x540dc88970de6 0xedc38f818d0a3e 0xaac29785310996 0x1cd43c2815303ca)) (q (w 0x184c30b861b0f62 0x1bfc0aa871d08ce 0xaaa00ac0190002 0x1ec43c2802f076e) (w 0x197401740478c06 0x15a41db852f0986 0x11c1398907001e 0x437f81550e3a)))) (q (q (q (w 0x25ec521402f8032 0x13f451581150dca 0xedc401851f06e2 0x3c146875b0526) (w 0x1c7401786f3112e 0x6400086ff02aa 0x118a017c23b01ca 0xedc1f884f30726)) (q (w 0xbbc29881410cda 0xbc38f89ef0fe6 0x55438e8467036e 0x79c16f80110032) (w 0x400a83290dfe 0xbbc3788834805f 0x79c16f81b9031a 0x1bfc0aa871d002a))) (q (q (w 0xbe01780190002 0x1fcc177862f0235 0x119c00086ff13de 0x15a42118114808f) (w 0x11c27488a50e82 0x25ec36b80ed0d62 0x7a427e8a2b0dca 0x147c1f884d903d6)) (q (w 0xca411d80e508ce 0x437f81e705be 0x14c4007871e808f 0xbc02383b70cda) (w 0x640aa871d08ce 0x437f80150022 0x75410286cc801f 0xe1c29a853306b6))))) (q (q (q (q (w 0xddc1fb8457083e 0x437f800f08ba 0x15a438f400f8032 0x46233852f0a62) (w 0xbec06084bf120d 0x187c19e847508d6 0x14aa00ac1b10b4e 0x541368771097e)) (q (w 0x4413781d505e2 0xe5c32f836b0cca 0x10ec00c83af0c0a 0xb7c00086ff0872) (w 0x142c3d04011840a 0xedc11d826f0996 0x1dc429284c4802b 0xe3c2f883af0c0a))) (q (q (w 0x14fc00086ff0032 0xf140e18250805f 0x4d401781cf01ae 0x117c00a853f0a6a) (w 0xca422b82050022 0x184c00084390dfe 0x4600c836b0cca 0x1b9200ac2b5065d)) (q (w 0x1cfc387402f882e 0x126195806e808f 0x9202ec13b0545 0x12401e402584aa) (w 0x1e4c1b58613028a 0x87c14e4049872e 0xbfc12782b080df 0x9a414c408782ce)))) (q (q (q (w 0x29621b83f6813b 0xe943c284a10061 0x2e617380da8063 0x132c3c1873704ad) (w 0x14c428e85190476 0x1e0c22582568183 0x19f433d861d0e6a 0xb9c06084df0592)) (q (w 0x10ec4d040c18a62 0xaf4096812901e6 0x2e605c810f084a 0x92c03d807f04d5) (w 0x13dc251830d048e 0xb9409f831c80f7 0x1fe1b58613023a 0x1c4206bc2e504c9))) (q (q (w 0xa52018c0190062 0xc4023820f07f2 0x184c37982730e12 0x1e2c1d285d906d6) (w 0x640b58a2b071e 0x6403f86c48063 0xb7c3a88456808f 0xfcc296852f0ad2)) (q (w 0x28ac1c786610eb2 0x123c02340e98032 0xdc379827301d2 0xc62808a2b0062) (w 0x4aa023c8ad05d9 0x1a6411d80e98022 0x4ba077c2a90032 0xc8416085d90476))))))) (q (q (q (q (q (q (w 0x3f609882a900d2 0x169c03582490581 0x10ec0ac86291352 0x36434f846b001e) (w 0x3f41d883b707ba 0x22b44848345080e 0x9cc15483bb0032 0x4c406d82e305c2)) (q (w 0xb340df8244801f 0x3663d886070ee2 0x15402f80e102d1 0x242424b8381068a) (w 0x15402d894880ab 0x64358800f01fa 0x36c16f80bb04e6 0x1b1427e86e50262))) (q (q (w 0x1c4409880db05ca 0x52402882cc801f 0xb042e982490f26 0x14609882730642) (w 0x184c4d480c30b3d 0x1a7c02880d9009a 0x6407e83b107ba 0xb8437282a904e6)) (q (w 0xdd409880db05c6 0x13f409883bb001e 0xc415480ef0e22 0x3e38b86f304e6) (w 0xaa400ac0110029 0x100c47240518032 0xda43c885070766 0x45c08e88e30d8a)))) (q (q (q (w 0xb0202ac8350046 0x16e03483a90b56 0x19a44048517050d 0x15ac083805b046a) (w 0xb7c17286c5091e 0x8c023805501b6 0x23ac0fe82a9106a 0x8c01b8051106a)) (q (w 0x1c5c01886f3001e 0x1ec43038056801f 0x128421c83fa8063 0x11e1de81af0936) (w 0x1c74154801102a9 0x1c5c00787ff0032 0x2e2008c71f001f 0x4417385310552))) (q (q (w 0x1c5c00786f30aa2 0x168c0358172801f 0x10407580e700da 0x460d8859f04a2) (w 0x24da020ca411121 0xdc24188170892 0x1d41fc8223022e 0x11243e54051832e)) (q (w 0x14435f83d9021a 0x1460cb81a10d1e 0x1561d285d90d62 0x15202bc1a10d1d) (w 0xb9416f800f056e 0xe3c3c5804080ab 0x1541d285d900a2 0x1bcc00782df05ca))))) (q (q (q (q (w 0x1061b5861303ce 0x10451583250661 0x15a020c71f001e 0x84a028c401057e) (w 0x93c02b405589be 0x9dc24640578d8e 0x874100804b0026 0x35c2cd8067051e)) (q (w 0xebc2d883a50bb2 0x1ac40cb86c48097 0x4202dc2e5056e 0x66c2d486a10492) (w 0x1542b740118d66 0x24fc21b852f097a 0x125400884cd034e 0x199432886130d8a))) (q (q (w 0xb7c1d285d906d6 0x107c17182e105ca 0x65c028401180b6 0x46172805b0022) (w 0x65c1ed804b00ad 0x4422b82b70d62 0x1c7c020800f0de6 0x4600c80410ffe)) (q (w 0x1062a4839b0181 0xacc164838d0179 0x115c23f867503a6 0x14042a4836b028a) (w 0x4437982e70a62 0x1a403386c48097 0x1dcc1a483b3090a 0x1e0c11d8963017e)))) (q (q (q (w 0x229c33e861d07ae 0x1b94020846707be 0x12c51584fd07b2 0x155400786f305ce) (w 0x1bac137400f8022 0x1bd41b584cd0cca 0x10629885491446 0x1042a482e7044d)) (q (w 0x3c3ff8011001e 0x1fac1a2400f8dfe 0x1e6c311401187a2 0xf5431783168083) (w 0x231c04a404b87b2 0x105403c81c10b32 0x1c7a028c36b0c26 0x438b40498092))) (q (q (w 0xc3400b80888003 0xe3c2f880f3038a 0xf740478104802f 0xc344ad829e80ab) (w 0x271a02bc38f0f16 0x3e41f1804f0402 0x13e07880f302da 0x1a3a02dc0970001)) (q (w 0x9740ce86bf0926 0xe942ec827300ae 0x202bc3cd023a 0x9cc022405f833a) (w 0x1ffc011801900b6 0x16c02b40458de6 0x1bcc00080190ffe 0x16c0134045808a)))))) (q (q (q (q (q (w 0x643ff805f034a 0x11602286e50002 0x400c81a5004d 0x8c42e6402780be) (w 0x97c4b1841b020a 0x9a02bc00107b2 0x15c41a86e500b6 0x124c4fd4027808a)) (q (w 0x17640b583cd0dda 0x28ac0d28097074a 0x17c0008019004e 0x6402d83cc804f) (w 0x17c3ff811f008b 0x13f4022405b804e 0x47c02d80570dca 0x11202bc02700be))) (q (q (w 0x17c08f80571456 0x117a013c6d7004e 0x1163e783890daa 0x1a3c49283990d7d) (w 0x281423d83e480af 0x9a02bc20b00ae 0x1b92013c0010322 0x26c372405b84ba)) (q (w 0x19e10d80a280bf 0x1b92036c21b03f5 0x8bc372407583f2 0x25611686e4811f) (w 0x1b9204dc2590dc9 0x86c33c40a38456 0x2ee3b686e48173 0x1b9205ec9170dc9)))) (q (q (q (w 0x1f8437240bf91ce 0x30e3d286e48183 0x1b9206bc9750dc9 0x271437240b7816e) (w 0x36e10d887081b3 0x1b92070c21b106d 0x86c33540e78b9a 0x3be10d888481d7)) (q (w 0x832079c4b10dc9 0x110c37240fd8436 0x4261c886e4820f 0x1b92085c9010dc9) (w 0xc8c372410d8266 0x46e40286e48233 0x1b9208ec3270dc9 0x1d9c372411f82f6))) (q (q (w 0x34e06986e48247 0x1b92082c1050dc9 0x58c3724025804a 0x24604886e4824b) (w 0x1b92093c1e10dc9 0x86c256412986ce 0x15602a86e48257 0x1b92096c7fb0dc9)) (q (w 0x45c06040318062 0xc6448803101ca 0x302097c2df07b5 0x184c07286071476) (w 0xf6173803d021e 0x1a5a02ac26100a9 0x1daa021c9f10086 0x9c37f410f87ba))))) (q (q (q (q (w 0x9c00786d68263 0x12602481308267 0x45c09c89e907d1 0x6ec14f80e50182) (w 0x9c37f8023010a 0x26243ff83af0c0a 0x302042c49d04e6 0x35421781170866)) (q (w 0x1274042811d03da 0x1c22042c9890ffe 0x18ec38b871d008e 0x11e3ff836b0ca2) (w 0x1bcc04280c18aaa 0x12208ec9890266 0x1bcc3ff811d1312 0x21604281328093))) (q (q (w 0x1b141e181931481 0x1c2403f84a300f6 0x9c37f89890dae 0x1ac415386c480f7) (w 0x1c7403d818b030a 0x184c01386ff010a 0x1244c487ff06d6 0x11cc38e40498de6)) (q (w 0x9c4c480490dfe 0x184c01382ee8093 0x614362407b86d6 0x2160f1875880ff) (w 0x1a640dd823b0669 0x1814098818d0ee2 0x26243798273075e 0x10cc06a411d8092)))) (q (q (q (w 0x7440fe80230122 0x24624e8049031a 0xaa413987b10061 0x2443624031893a) (w 0x184c06280a70476 0x4c451582a90062 0x47409986f31312 0xbec0e183388063)) (q (w 0x2440e189068123 0x181415484570aaa 0x1a6411f823d075e 0x2460ab81310062) (w 0xaa404880e90931 0x1241b58613004e 0x6409886990476 0x1a52024c03109fa))) (q (q (w 0x2460248133031e 0x4cc04880a700fd 0xdac30982a90812 0x4c401880490032) (w 0x1ea018c03109fa 0x412024c0310aa2 0xaa401e407b876e 0xc438f800f0dae)) (q (w 0x1bcc27e80270dfe 0x32007c0491456 0x1a7a006c45908be 0x3a013c6d70926) (w 0xfe43504031858a 0x1b5c0b281c70e16 0x25402d80a30212 0xa2c2ef8935022e))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c00c892301e6 0x1d5201ec00f0606 0x260c46d8049903e 0x3c181803d11aa) (w 0xedc096869e807b 0xa44233845f00a6 0x1e7447181110f22 0x1ffc00c836b0c76)) (q (w 0x116c148407f801e 0x17c08583b50222 0x22dc005853906a6 0x248c168814d0eaa) (w 0x1c5a048c00f00ea 0x1fe048871d00fe 0x123c283888b0ad9 0x50418580a9003a))) (q (q (w 0x1fc023401d801e 0xba023c0190aaa 0xdac30986ff0552 0x641d783d7007a) (w 0x11c03fc00f0ffe 0x18c3a88120808f 0x641b586650e3e 0x24600080638ffe)) (q (w 0x75c3ed4047808e 0x3c46582dd0176 0x2a613c800e814f 0x3a074c2fd001d) (w 0x53c0074109860e 0x4760a6800e8217 0x3a090c141001d 0x51c007412d8296)))) (q (q (q (w 0x4ce169800e8263 0x3a09ac137001d 0x4ec00741378602 0x4ee16a800e8273) (w 0x3a09fc2d9001d 0xb5c007414185b6 0x51e185800e828b 0x7d20a4c2dd001d)) (q (w 0x248c007414b8062 0x1d603a800e829b 0x3a0a7c303001d 0xc240074153859e) (w 0x55e168800e82ab 0x3a0acc5e7001d 0x2e4007415b905a 0x576450800e8173))) (q (q (w 0x3a0b0c855001d 0x1f54007416391b6 0x2ee05d800e82cb 0x3a0b3c637001d) (w 0x3d400740bd817a 0x5ae1a5800e81eb 0x3a0b6c743001d 0x30c007417b92f2)) (q (w 0x60e4c1800e8187 0xbea06bc0d7001d 0x4f400741898062 0xbe017800e827b) (w 0x3a070c0e1001d 0x202c00741938fce 0x65e42e800e832b 0x3a0ccc86d001d))))) (q (q (q (q (w 0x3bc00740eb81d6 0x31e063800e81df 0x3a079c0f3001d 0x1c5400741118222) (w 0xd601a800e834f 0x3a0d7c88f001d 0xd7c00741b18bbe 0x47e08f800e837b)) (q (w 0x3a069c0d3001d 0x1dfc00741bf9196 0x96012800e838b 0x3a0e3c361001d) (w 0x2114007405d80ba 0x3e114800e839f 0x6e2018c031009d 0x26c08d404f9336))) (q (q (w 0x6a4089834e8137 0x6640b281251026 0x514012874f029e 0x69c3dc838a8227) (w 0x46e01281090372 0x14c415e8467034d 0x46c37f871f0552 0x6402381c50226)) (q (w 0xba2089c14505be 0x11841db84670056 0xae1a983fd0766 0xaa086c7b90219) (w 0x20741bd834511c6 0x11c089805f0f5e 0x118a089c14505be 0x6e41bf87b90716)))) (q (q (q (w 0xde03a8109006e 0x184c16f8199052d 0x51400c8a2b06d6 0x9841ed80428237) (w 0x27c423f40438476 0x6e407481e70e06 0x28ac1b5861305be 0x1dec00d89be824b)) (q (w 0x21441e0820b00ae 0x1ee404d831501c6 0xdc08d8125036a 0x18ec20183fd0016) (w 0x44c3ed8a2b06d6 0x11c01281450e2e 0x206200dc01900ea 0xaa424540378e9e))) (q (q (w 0x1b1437f853108f6 0x9408680370e3e 0x260438b8057808e 0x17c08687af0372) (w 0xa3204dc047004a 0x27241e088030286 0x6aa071c3510e9e 0x15a41468293022a)) (q (w 0x200c4dd8143003e 0x260407183510782 0x1d408e800b02ae 0x6b200fc0470242) (w 0x5cc36b410d84c2 0x7c08dc0690227 0xf5c4c080e3021a 0x2c04d8a2b075e)))))) (q (q (q (q (q (w 0x55c0908075023a 0x41a00fc047022e 0x7c0dc80e38236 0xebc1eb8047004a) (w 0x474005809b1456 0x45c0ab812100ea 0xebc1eb80e2803f 0x8ec34c40e39456)) (q (w 0xdc37f8819020f 0x11c012801f01c6 0x474005809b1456 0x45c0ab812100ea) (w 0x41200dc0190036 0x7bc21a83ab074e 0x5b40b087db101a 0x71447780cf0152))) (q (q (w 0x54c0998075008e 0x12243f9401f8036 0xd141fe802b08c2 0x2dc37f881d06f6) (w 0x9ec0a987af1302 0x4cc00f805f000e 0x6aa015c0470036 0x260421384310072)) (q (w 0x2dc0a9816b003a 0x1c3ed827b0512 0x11444cb813300ea 0xac3ed8a2b07e6) (w 0x11c00c801f0e2e 0x6c099826900ea 0x39c1d481288037 0x20340dc804f08ca)))) (q (q (q (w 0x29c0df8149019e 0x2a00ec025035e 0x484406810900ae 0x7406b811d0216) (w 0x6438b80470036 0x10c08481b8803f 0xb7c38b801f1456 0x1d3c0908019004a)) (q (w 0x6c00e80d70f72 0x41c37f401f808e 0x7c005809b1456 0x42c08e80d70e9e) (w 0x11c00c801d0242 0xe54059401b8036 0x104c196801107a2 0x27441ae80f70076))) (q (q (w 0x6e417f80870542 0x5140bd82df0e3a 0x1ffc1d7861d0176 0x22da008c14d13b6) (w 0x4400fc1530152 0xf5c01e86ff029a 0x6c3ff89db075e 0x5dc091402b838a)) (q (w 0x2ec015803980be 0xf40e4402b8036 0x1ffc4ed83af07ae 0x1fc00d802b0476) (w 0xac4ed80c08057 0x20a015c0910036 0x11541e6804d01e2 0x5c312805308a6))))) (q (q (q (q (w 0x1bec36785050d7a 0xdac31d83af07ae 0x51c0f383a50c4e 0xebc30e855505be) (w 0x126c0f38504802f 0x187416f8147002e 0x5e1b5863b075e 0x5c30e81e70e01)) (q (w 0x24fa00bc2df075e 0x53415487550a5e 0x641b5866502ae 0xf437f871d0ffe) (w 0xac00c83af07ae 0x5da015c0910ffe 0x2f408c800b011e 0x1ffc08f801702c6))) (q (q (w 0xac00d800100c6 0x30400bc01b13b6 0xcc388402b8032 0x6c00c802b008a) (w 0x1b1200bc717002e 0x1dc410f845312c2 0x18141eb814504d2 0x4c03581d88057)) (q (w 0x4e40b981710d8a 0x92406f802b022e 0x81416f869f0d62 0x1cea009c3d7016a) (w 0x181400980ed00de 0x1ac2009c2a907ae 0x14bc2b48421022a 0xd240f481eb04de)))) (q (q (q (w 0x10dc21e851f0996 0xae17480cd076e 0x1b14211813d02d1 0xac233846f0ad2) (w 0x4c32286710057 0x71445680c7068a 0x1c401c838100ca 0x79c06282df0476)) (q (w 0x1a403d40138552 0x11bc22987b905d2 0x51c08486c50372 0xac1a24033804a) (w 0xe0403280c7115a 0xae01c8071038a 0x119c1c0872305d1 0x6e44a4875b1212))) (q (q (w 0xcc01587b9012a 0x186c2e887350f0a 0xaa400986130c2e 0x9402a811f0dfe) (w 0x1a422940138e22 0x51c08486c5009e 0x9a44d381188057 0x1ec4015813b02c6)) (q (w 0xaa401786130ba2 0x9438880130dfe 0x5c000801b0dae 0x11340c440138e2e) (w 0x9bc03485310506 0x2064265834f039a 0x37408a402b9026 0x206405781c503d6))))))) (q (q (q (q (q (q (w 0x215a019c0391026 0x2540dc87b300ba 0xce07b80330f72 0xe601280e71025) (w 0xba426f83b702bd 0x186c3e087850586 0xe411d80c50c2a 0x10dc21e86b10066)) (q (w 0xaa404584fb0d8a 0x6f4298846d0dfe 0x47c01287110e3e 0x6c0098017136e) (w 0x276c00a40138e2e 0x437f87511456 0xaa00ac0130036 0x1a640f3823b040a))) (q (q (w 0xebc30e80250552 0x28ac4db836b0cca 0x1b5c00086ff0e22 0x4c00d8015002e) (w 0x55406140138e2e 0x71c00940158372 0x11fc18686da8027 0x31c28e82df0ffe)) (q (w 0x10d4034809501ca 0x19243cf834d0766 0xbe451f846702fe 0x4c20181cf034e) (w 0x5e0e2814d0032 0x1b6c00dca410619 0x1bfc23388a70346 0x89c23082f90cea)))) (q (q (q (w 0xb7c03481d706d6 0x65413181490ffe 0x4c00b801d037e 0x5fc23040178032) (w 0x28fc1a983b30156 0x4c00b805f103a 0x29c42181c4802f 0x118a00ec0170176)) (q (w 0x2142012c48306e6 0xcca015c1b9139a 0x290413484930ffa 0x176407481a3028a) (w 0x1a400d4033874a 0x694019802b0346 0x18c51580130dae 0xff4012814d0e12))) (q (q (w 0x6bc3ed80190026 0x7400380170176 0x254051802c8037 0x1e7c1ef84e506e2) (w 0x6c13889370c92 0x5342188427085a 0x2ec3ed83fd004a 0x5c00e8007035e)) (q (w 0x8ec19440178026 0x7651581c88037 0xf644e481e90251 0x6c405480f30372) (w 0x342012c14d029e 0x1a9c2b5842302a6 0x10a431183430222 0x3543cd842d0866))))) (q (q (q (q (w 0x1b72016c0751292 0x2542aa81450022 0x1a401286d702e6 0x1ffc1d285d9005a) (w 0x7c00b89db0026 0x40c3cb4011829a 0x961ec87f510be 0xb602f835301a9)) (q (w 0x5c0128011038a 0xcdc17f40118026 0x6c416f86ff010e 0x28ac1b58613028a) (w 0x1c7400f803b93b6 0x27441aa884c803f 0x237417f834107fe 0xb7c0dc86ff0f72))) (q (q (w 0x184c0a2817b0362 0x1fd44ed8a2b06d6 0x4c0a681c5003e 0x10d44ae88dc807b) (w 0x23bc0dc880d0087 0x182401e80a9019e 0x4c0e2801f0fea 0x1c7200fc075029a)) (q (w 0x2234024403b8076 0xb7c14b403b8076 0xdac30981450362 0x49a01ec9db1456) (w 0x1b5c07280290ea2 0x1bfc1a88405086a 0x22ac05b879b0922 0x1fd4304803d04f6)))) (q (q (q (w 0xebc00f80070076 0x5c4ed80111456 0x222008c14d0026 0x3544dd83470376) (w 0x113410a401f942e 0x276c1d285d902ea 0xa4034801e8053 0x4dc0dc86c50346)) (q (w 0xee4325814d01d2 0x18c4ed86d70ffe 0x24ac4dd401f828a 0x1a4226403b8676) (w 0x67450b86c50076 0x54c0dc80630026 0x1b5c388801f0152 0x440a681c50e3a))) (q (q (w 0x7e00b80130ffe 0x7a01ec1a300c5 0x218200fc017005a 0x25428e84f3094a) (w 0x5c00f83d90096 0x7e008814d0026 0x4dc35888410d89 0xe942ec803b0346)) (q (w 0x276c36b801f1456 0xb600b80130e22 0xb44e6805b0065 0x1b5c00f87091456) (w 0xb600b801313b6 0x11340cd81a30855 0xb4034824102ea 0x7c51583a50bb2)))))) (q (q (q (q (q (w 0x71438889db0dae 0x4403180170026 0x204c050834e805b 0xce3a78037034a) (w 0x204c40c81df1375 0x27440528860806f 0xfac2ee81a10c72 0xdc26584d90482)) (q (w 0x4c51588131032 0x71401680330036 0x184c0088075029a 0x4c00f8a2b06d6) (w 0xcea00dc01713b6 0xac016c0e902b6 0x2904013402b829a 0x1764015805b0346))) (q (q (w 0x1b5c3848a2b074a 0x25c0ba402793b6 0x176436b802700d2 0x18c4ed8a2b074a) (w 0x5d4014842a804f 0xa64ed83a50bb2 0x68c0ce803700d2 0x276c00e402b8e9e)) (q (w 0x9ec0018144803b 0x7411d8819036a 0x9c36b802b0dfe 0xdac309801b000e) (w 0x534008801f1456 0xe009801713b6 0x17ea008c17701b1 0x6e4328a170396)))) (q (q (q (w 0x1a40d1819d0051 0x1c0d7401b8036 0x1ffc00186d70036 0x1bfa00dc0170026) (w 0xc09f82df044e 0x6c00b89db0ffe 0x59c3a780388037 0x20340128042803f)) (q (w 0x1c06780c9002a 0x6bc0df81490c12 0xc3a00ac0130fea 0x274436b86ff1482) (w 0xf7c03481ff088a 0x9e1ec804b0692 0xe411d87b9003a 0xc00d801f002a))) (q (q (w 0x10d2001c0170026 0x290422283530156 0x1b5c00ac3cd01ca 0x4c08e81c500be) (w 0x1ffc00c8003022e 0x25242148040802f 0x14e408d80750f66 0x45c0098755116e)) (q (w 0x17640018157029a 0x5c00c87ff074a 0xf3401e8a40802f 0x643ff81170026) (w 0x5e00180170dae 0x18e200dc05f1035 0xd340ff809502de 0x9445c84a50096))))) (q (q (q (q (w 0xf6400d81c5023a 0x5e0018013002e 0xfe452081a10d3d 0x641d285d9079a) (w 0x4c51587090dae 0x5c001801b822e 0x7605f804e802f 0x1c0437c843f0d2d)) (q (w 0xf3452081e70342 0x7436b836b0c26 0x47408b80130ffe 0x217c042401d8006) (w 0xb7c084801d0fea 0x120c45581830276 0x6408e801301a6 0x98a00ec003002e))) (q (q (w 0x17640b98069002a 0x1b5c00c87ff074a 0x12c02f800a802b 0x42c08b8013002a) (w 0x740018017023a 0x98a00ac0030036 0x44a008c11f0022 0x276c3ff83a50bb2)) (q (w 0x4a008c01100d2 0x1ee4013401b804a 0x6c01c823b0e9e 0xc08b80130022) (w 0xba008c015002e 0xf3404b86ff0552 0x5c00181170026 0x44515836b0c26)))) (q (q (q (w 0x71c36b801513b6 0xc4c108806c8007 0x9ec004814f0006 0x85404f40118362) (w 0x68c45384710da6 0x560d280008027 0xedc4b480130019 0x38436286870046)) (q (w 0x17640f682df026e 0x641b58675074a 0x9ec0a2801513fa 0x572006c0110006) (w 0x1b40d9800106b2 0xc006800901fa 0x1c2404080f8801b 0x7b400180190dae))) (q (q (w 0xbcc388400d801a 0x11fc23381608023 0xb7c05c871f0022 0x59c0cb8195035e) (w 0x3600189fd001a 0x46186803102e5 0xfa006c00d0dfd 0x90c1dc87a303da)) (q (w 0xb7c09f800313fa 0x64001800d0502 0x17940a5400d8e3a 0x9ec004806c8027) (w 0x5e0b381b113e6 0x70200dc1c30005 0xfc463877104ea 0xce41dc87a301f2)))))))) (q (q (q (q (q (q (w 0x4200ec38f0f16 0x4627e83a50bb2 0x74008821d0d31 0xc00d801d89fa) (w 0x3400b86ff0dae 0x12c00040178006 0x4403480810e12 0x14437f401b8006)) (q (w 0x4403e84fd01e2 0x1e2c38f8751053a 0x6c0e184fd071e 0x3400dc6d70006) (w 0x167a006c019002e 0x5434f40138026 0x4a00ac71d00e6 0x2c4008820300f2))) (q (q (w 0x1bfc1408595054a 0xee43d1836b0c26 0x9f438e81c313fa 0x3400186d7002a) (w 0x13f40e183e08023 0xee43d182248027 0x4600d8010802b 0x20bc00bc01d0dfd)) (q (w 0x59c0a082690532 0xe3c3c5801303da 0x4e08481c309fa 0xb437f801d0dad) (w 0x70c00880130476 0x3600c8003001a 0x3b434f819f0d61 0x70c00c80168023)))) (q (q (q (w 0x45c1e684a90022 0xc27e83af07ae 0x3600686d70032 0xc03388ef02f9) (w 0x7b403480148023 0x1b2009c13f006a 0x3840d7827b036e 0xc00880e0802b)) (q (w 0x61c03380f48023 0x6434c40178012 0x6e001871d0486 0x39407d89d10255) (w 0x6c37f401d9426 0x1d7200dc00313fa 0x6bc005806100b2 0x274c14e401f801a))) (q (q (w 0x276c1d786050386 0xb1c26f8356804b 0xedc4ab82f506f2 0xdac33a845908be) (w 0xc14354402793b6 0xcbc065892507ce 0x27441f7818108b2 0xebc30e83a50f0a)) (q (w 0x3ec012402993b6 0x16437f817d01ca 0x3400181af0016 0xb7c0b1401f803e) (w 0x1bfc275845700da 0x274400c80ef0052 0x5c0048067015a 0x7c07f817d0e2e))))) (q (q (q (q (w 0x5e00d800d0006 0x1c00280150005 0xa6200bc017003f 0x51419582690386) (w 0x18740a882df0026 0x4a012c3af0c0a 0x10cc0be402b825e 0xed2016c08d021e)) (q (w 0x36c50980610866 0xb7c403813f00da 0x32017c6ff02a2 0x9400a402d805a) (w 0x6400680230dfe 0x277c18240238006 0x1bfc204869d0d1a 0xb401180fb13a2))) (q (q (w 0x641d7861d005e 0x5c00d8003001a 0x70c04e800e8047 0x4c1d786050656) (w 0x2c37f815105be 0x8c509817d00d2 0x3400183af0c3a 0x52007c019002e)) (q (w 0xc0078005000e 0x115c16f8076800b 0x82003c9d10d62 0x64c30881b50512) (w 0xb7c21b80eb032a 0x1c0c3815106da 0x276c1d7861d026a 0x4c40368101025a)))) (q (q (q (w 0x1bfc0ac818d0e2e 0x9c0c38028800f 0x1bfc003871f0e2e 0x6c001812d026a) (w 0x12003c00d000a 0xc62007c00d02b2 0x4b4098800f0132 0x13f4003800d000a)) (q (w 0x1640d740058006 0x60008004800f 0xcfa002c0070029 0x140be80e513a2) (w 0xc27f8019001a 0x40c7800c800b 0x115c38c86a2800f 0x3e4e886ff0812))) (q (q (w 0x1400480070021 0xe740e44005801a 0xebc30e818f005e 0x72004c4fd0032) (w 0x2c04980090096 0x400280190006 0xac37f4009801a 0x18740c7802f073a)) (q (w 0x3c00c84fd075e 0x64001818509fa 0x340008005031e 0x2002c01f0012) (w 0x16002800d0316 0x1400081910019 0x1bfc204869e800b 0x13fc09689db13a2)))))) (q (q (w 0x3400280070006 0x64400680010316 0xc5a001c00d0002 0x43fa81790702) (w 0x34002812d0262 0x340c8801b0006 0x26402540078002 0x14000801b02b2)) (w 0x6440038003001a 0xd0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h53 h59 h80 h95 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z4045 u53 53) u91 91) u117 117)
  have u51 := (R (R (R Z4153 u53 53) u115 115) u117 117)
  have u57 := (R (R (R Z4159 u53 53) u117 117) u121 121)
  have u60 := (R (R (R Z4160 u53 53) u117 117) u124 124)
  have good : Claims4 f s2521581 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1077 18),Z2097,Z3575⟩,⟨Z320,(R u18 Z1299 18),Z2357,Z3881⟩,⟨(R u107 Z556 107),Z1529,Z2859,Z4075⟩,⟨(R u80 Z805 80),(R (R Z1903 u97 97) u117 117),(R u63 Z3245 63),(R u80 Z805 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1136,(R u98 Z2161 98),Z3632⟩,⟨Z348,Z1394,(R u63 Z2390 63),Z3914⟩,⟨Z625,(R u63 Z1569 63),(R u57 Z2919 57),Z4164⟩,⟨(R u80 Z821 80),Z1979,Z3324,(R u80 Z821 80)⟩⟩,⟨⟨(R Z188 u66 66),Z1190,(R u107 Z2253 107),Z3762⟩,⟨(R u1 Z426 1),(R (R Z1444 u91 91) u124 124),(R u51 Z2601 51),Z3951⟩,⟨Z654,(R u98 Z1736 98),(R u60 (R Z3092 u59 59) 60),Z654⟩,⟨(R u27 Z934 27),Z2021,Z3432,(R u27 Z934 27)⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨Z498,Z1501,Z2767,Z4024⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),Z3220,(R Z694 u16 16)⟩,⟨(R u82 Z1007 82),Z2052,Z3491,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),(R u34 Z2125 34),Z3591⟩,⟨Z333,(R u82 Z1322 82),Z2362,Z3885⟩,⟨(R Z588 u16 16),Z1535,Z2872,(R (R Z4109 u53 53) u117 117)⟩,⟨(R u80 Z809 80),(R u34 Z1917 34),(R u63 Z3267 63),(R u80 Z809 80)⟩⟩,⟨⟨(R u65 Z128 65),Z1155,(R u123 (R u107 Z2204 107) 123),Z3641⟩,⟨(R Z378 u16 16),(R u60 (R u27 Z1401 27) 60),(R u63 Z2402 63),Z3925⟩,⟨Z630,Z1606,(R (R u57 Z2933 57) u59 59),Z630⟩,⟨(R u80 Z825 80),Z1988,Z3331,(R u80 Z825 80)⟩⟩,⟨⟨(R u1 Z205 1),Z1199,Z2262,Z3787⟩,⟨(R u65 Z446 65),Z1470,(R (R u51 Z2620 51) u59 59),Z3960⟩,⟨Z659,(R u51 Z1752 51),(R u63 (R u57 Z3125 57) 63),Z659⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2029,Z3445,(R (R (R Z965 u81 81) u91 91) u115 115)⟩⟩,⟨⟨Z300,Z1235,Z2330,Z3860⟩,⟨(R u27 Z515 27),Z1506,Z2793,Z4033⟩,⟨Z722,(R u98 Z1836 98),(R (R Z3226 u125 125) u128 128),Z722⟩,⟨(R u82 Z1011 82),Z2056,Z3517,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1109 82),(R u34 Z2137 34),Z3613⟩,⟨Z340,(R u82 Z1332 82),Z2367,Z3897⟩,⟨(R u80 Z608 80),Z1542,Z2883,(R (R Z4128 u53 53) u117 117)⟩,⟨(R u80 Z813 80),(R u98 Z1936 98),(R u63 (R u60 Z3271 60) 63),(R u80 Z813 80)⟩⟩,⟨⟨Z158,Z1167,(R u123 (R u107 Z2212 107) 123),Z3733⟩,⟨(R u80 Z399 80),Z1406,(R Z2459 u16 16),(R (R Z3935 u53 53) u117 117)⟩,⟨Z634,(R Z1630 u16 16),(R u60 (R u57 Z2966 57) 60),Z634⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2008 u111 111) u119 119),Z3339,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z213 1),Z1205,Z2297,Z3826⟩,⟨Z455,Z1481,(R u51 Z2654 51),Z3969⟩,⟨Z665,(R u107 Z1781 107),(R u63 (R u57 Z3137 57) 63),Z665⟩,⟨(R u18 Z972 18),Z2041,Z3460,(R u18 Z972 18)⟩⟩,⟨⟨Z307,(R u27 Z1247 27),Z2339,Z3864⟩,⟨(R u27 Z524 27),Z1513,(R (R Z2802 u114 114) u117 117),Z4056⟩,⟨(R Z747 u16 16),(R u98 Z1841 98),(R u63 Z3232 63),(R Z747 u16 16)⟩,⟨Z1037,Z2063,Z3538,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1121 82),(R u98 Z2152 98),Z3617⟩,⟨Z344,(R (R u27 Z1363 27) u59 59),Z2375,Z3906⟩,⟨Z619,(R u63 (R u27 Z1560 27) 63),(R (R Z2906 u119 119) u128 128),Z4137⟩,⟨(R u80 Z817 80),(R u98 Z1943 98),Z3317,(R u80 Z817 80)⟩⟩,⟨⟨Z176,(R (R Z1181 u95 95) u119 119),(R u60 Z2235 60),Z3756⟩,⟨(R u1 Z411 1),Z1432,(R u80 Z2476 80),Z3943⟩,⟨Z648,(R u80 Z1649 80),Z3010,Z648⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2013,Z3399,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z232 65),Z1214,Z2309,Z3831⟩,⟨(R Z483 u2 2),(R (R Z1497 u95 95) u125 125),Z2692,Z3977⟩,⟨Z677,(R u34 Z1810 34),Z3198,Z677⟩,⟨(R u82 Z997 82),Z2045,Z3465,(R u82 Z997 82)⟩⟩,⟨⟨Z314,Z1267,Z2344,Z3875⟩,⟨Z543,Z1520,(R u63 Z2815 63),Z4067⟩,⟨(R u80 Z752 80),Z1867,(R u63 Z3238 63),(R u80 Z752 80)⟩,⟨Z1063,(R u57 Z2083 57),Z3543,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1081 18),(R u107 Z2103 107),Z3578⟩,⟨Z323,(R u18 Z1306 18),Z2358,Z3882⟩,⟨(R Z559 u91 91),Z1530,Z2865,Z4078⟩,⟨(R u80 Z806 80),Z1905,(R u63 Z3246 63),(R u80 Z806 80)⟩⟩,⟨⟨(R u65 Z125 65),Z1151,(R u98 Z2163 98),Z3635⟩,⟨Z349,(R u27 Z1395 27),(R u63 Z2392 63),Z3917⟩,⟨Z626,(R u63 (R u27 Z1571 27) 63),(R u57 Z2920 57),Z626⟩,⟨(R u80 Z822 80),Z1982,Z3325,(R u80 Z822 80)⟩⟩,⟨⟨(R Z190 u66 66),Z1191,(R u107 Z2254 107),Z3763⟩,⟨(R u65 Z437 65),(R (R Z1445 u91 91) u124 124),(R u51 Z2607 51),Z3952⟩,⟨Z656,(R u98 Z1739 98),(R u60 (R Z3093 u59 59) 60),Z656⟩,⟨(R u51 (R u27 Z935 27) 51),Z2025,Z3434,(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨Z255,Z1223,(R (R Z2326 u111 111) u125 125),Z3854⟩,⟨(R Z510 u66 66),Z1502,Z2768,Z4025⟩,⟨(R Z695 u16 16),(R u98 Z1827 98),Z3223,(R Z695 u16 16)⟩,⟨(R u82 Z1008 82),Z2053,Z3493,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1095 18),(R u34 Z2128 34),Z3595⟩,⟨Z334,(R u82 Z1323 82),Z2363,Z3886⟩,⟨(R Z590 u16 16),Z1536,Z2878,Z4110⟩,⟨(R u80 Z810 80),(R u34 Z1918 34),(R u63 Z3268 63),(R u80 Z810 80)⟩⟩,⟨⟨(R u65 Z130 65),Z1156,(R u107 Z2205 107),Z3680⟩,⟨(R u80 Z384 80),(R u27 Z1402 27),Z2435,Z3928⟩,⟨Z631,Z1617,(R (R u57 Z2934 57) u59 59),Z631⟩,⟨(R u80 Z826 80),Z1997,Z3333,(R u80 Z826 80)⟩⟩,⟨⟨(R u1 Z206 1),Z1200,Z2267,Z3789⟩,⟨(R u65 Z449 65),Z1471,Z2647,Z3963⟩,⟨Z660,(R u51 Z1765 51),(R u63 Z3127 63),Z660⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2031,Z3452,(R (R (R Z967 u81 81) u91 91) u115 115)⟩⟩,⟨⟨Z302,(R u27 Z1236 27),Z2331,Z3861⟩,⟨Z517,Z1508,Z2794,Z4050⟩,⟨Z724,(R u98 Z1837 98),(R (R Z3227 u125 125) u128 128),Z724⟩,⟨(R u82 Z1012 82),Z2057,Z3521,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),(R u98 Z2145 98),Z3614⟩,⟨Z341,(R u82 Z1334 82),Z2369,Z3900⟩,⟨(R u80 Z610 80),Z1551,Z2884,Z4129⟩,⟨(R u80 Z814 80),(R u98 Z1937 98),(R u63 Z3272 63),(R u80 Z814 80)⟩⟩,⟨⟨Z159,(R (R Z1177 u95 95) u119 119),(R u123 (R u107 Z2216 107) 123),Z3735⟩,⟨Z402,(R u60 Z1407 60),(R Z2460 u16 16),Z3936⟩,⟨Z643,(R Z1631 u16 16),(R u60 (R u57 Z2968 57) 60),Z643⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z3341,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1210,Z2299,Z3828⟩,⟨Z460,Z1490,(R u60 Z2664 60),Z3971⟩,⟨Z666,(R u107 Z1790 107),(R u63 Z3140 63),Z666⟩,⟨(R u18 Z981 18),Z2042,Z3462,(R u18 Z981 18)⟩⟩,⟨⟨Z308,(R u57 (R u27 Z1248 27) 57),Z2341,Z3866⟩,⟨(R u27 Z529 27),Z1515,(R (R Z2804 u114 114) u117 117),(R (R Z4060 u53 53) u117 117)⟩,⟨(R Z748 u16 16),Z1850,(R u63 Z3234 63),(R Z748 u16 16)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2064,Z3539,(R (R Z1046 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1129,(R u98 Z2154 98),Z3618⟩,⟨Z345,(R (R u27 Z1364 27) u59 59),Z2377,Z3908⟩,⟨Z620,(R u63 Z1562 63),(R (R Z2907 u119 119) u128 128),Z4140⟩,⟨(R u80 Z818 80),(R u98 Z1948 98),Z3318,(R u80 Z818 80)⟩⟩,⟨⟨Z184,Z1182,(R u60 Z2240 60),Z3758⟩,⟨(R u1 Z414 1),Z1437,(R u80 Z2479 80),Z3945⟩,⟨Z650,(R (R Z1654 u95 95) u128 128),(R (R (R Z3013 u114 114) u121 121) u124 124),Z650⟩,⟨Z917,Z2016,Z3412,Z917⟩⟩,⟨⟨(R u65 Z233 65),Z1215,Z2311,Z3832⟩,⟨(R Z484 u2 2),(R Z1498 u125 125),(R (R (R Z2695 u114 114) u115 115) u124 124),Z3980⟩,⟨Z678,(R u34 Z1811 34),Z3199,Z678⟩,⟨(R u82 Z998 82),Z2046,Z3467,(R u82 Z998 82)⟩⟩,⟨⟨Z315,(R (R (R Z1285 u81 81) u91 91) u121 121),Z2345,Z3876⟩,⟨(R u107 Z545 107),Z1525,(R u63 (R u51 Z2823 51) 63),Z4069⟩,⟨(R u80 Z755 80),Z1880,(R u63 Z3239 63),(R u80 Z755 80)⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R Z2086 u33 33) u43 43),Z3546,(R (R Z1072 u81 81) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),(R (R Z2115 u97 97) u121 121),Z3579⟩,⟨Z330,(R u82 Z1316 82),Z2359,Z3883⟩,⟨Z565,Z1532,Z2866,Z4104⟩,⟨(R u80 Z807 80),(R u34 Z1906 34),(R u63 (R Z3247 u59 59) 63),(R u80 Z807 80)⟩⟩,⟨⟨(R u65 Z126 65),Z1153,(R u107 Z2198 107),Z3637⟩,⟨Z365,(R u27 Z1399 27),(R u63 Z2396 63),Z3918⟩,⟨Z627,(R u63 (R u27 Z1572 27) 63),(R u57 Z2921 57),Z627⟩,⟨(R u80 Z823 80),Z1983,Z3327,(R u80 Z823 80)⟩⟩,⟨⟨(R Z193 u66 66),Z1192,(R u107 Z2256 107),Z3764⟩,⟨(R u65 Z440 65),Z1447,(R (R u51 Z2616 51) u59 59),(R (R Z3956 u53 53) u117 117)⟩,⟨Z657,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u60 (R Z3094 u59 59) 60),Z657⟩,⟨(R u51 (R u27 Z937 27) 51),Z2026,Z3437,(R u51 (R u27 Z937 27) 51)⟩⟩,⟨⟨(R Z296 u66 66),Z1226,(R (R Z2328 u111 111) u125 125),Z3858⟩,⟨Z512,Z1503,(R (R Z2776 u50 50) u53 53),(R (R Z4029 u53 53) u117 117)⟩,⟨(R Z697 u16 16),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),(R Z697 u16 16)⟩,⟨(R u82 Z1009 82),Z2054,Z3495,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),(R u34 Z2134 34),Z3596⟩,⟨Z335,(R u82 Z1325 82),Z2364,Z3895⟩,⟨(R Z591 u16 16),Z1539,Z2880,Z4113⟩,⟨(R u80 Z811 80),(R u34 Z1922 34),(R u63 (R u60 Z3269 60) 63),(R u80 Z811 80)⟩⟩,⟨⟨Z139,Z1158,(R u123 (R u107 Z2210 107) 123),Z3686⟩,⟨(R u80 Z387 80),(R u60 (R u27 Z1403 27) 60),Z2456,Z3930⟩,⟨Z632,Z1628,(R (R u57 Z2935 57) u59 59),Z632⟩,⟨(R u80 Z827 80),(R (R Z2005 u111 111) u119 119),Z3335,(R u80 Z827 80)⟩⟩,⟨⟨(R u1 Z207 1),Z1201,Z2276,Z3813⟩,⟨(R u65 Z450 65),Z1473,(R u60 (R u51 Z2652 51) 60),Z3965⟩,⟨Z663,(R u107 Z1777 107),(R u63 Z3128 63),Z663⟩,⟨Z970,Z2039,Z3456,Z970⟩⟩,⟨⟨Z304,(R u57 (R u27 Z1239 27) 57),Z2332,Z3862⟩,⟨(R u27 Z518 27),Z1510,Z2799,Z4053⟩,⟨Z735,(R u98 Z1838 98),(R Z3228 u125 125),Z735⟩,⟨Z1023,Z2059,Z3524,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),(R u98 Z2148 98),Z3615⟩,⟨Z342,Z1337,Z2371,Z3902⟩,⟨Z615,Z1552,Z2898,Z4132⟩,⟨(R u80 Z815 80),(R u98 Z1938 98),(R u63 Z3273 63),(R u80 Z815 80)⟩⟩,⟨⟨Z172,(R (R Z1179 u95 95) u119 119),(R (R u107 Z2218 107) u111 111),Z3739⟩,⟨Z406,(R u60 Z1412 60),(R Z2461 u16 16),Z3939⟩,⟨Z646,(R u80 Z1644 80),(R u60 (R u57 Z2969 57) 60),Z646⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3385,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1212,Z2300,Z3829⟩,⟨Z471,(R (R Z1495 u95 95) u125 125),(R u60 Z2665 60),Z3972⟩,⟨Z669,(R (R Z1795 u97 97) u115 115),Z3177,Z669⟩,⟨(R u18 Z983 18),Z2043,Z3463,(R u18 Z983 18)⟩⟩,⟨⟨Z309,(R u57 (R u27 Z1251 27) 57),Z2342,Z3873⟩,⟨Z539,Z1516,(R u63 (R u51 Z2811 51) 63),Z4061⟩,⟨(R Z749 u16 16),Z1852,(R u63 Z3235 63),(R Z749 u16 16)⟩,⟨(R (R Z1048 u17 17) u53 53),(R u57 Z2070 57),Z3540,(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1132,(R u98 Z2157 98),Z3619⟩,⟨Z346,(R (R u27 Z1366 27) u59 59),Z2381,Z3909⟩,⟨Z621,(R u63 Z1563 63),(R (R Z2909 u119 119) u128 128),(R (R Z4158 u53 53) u117 117)⟩,⟨(R u80 Z819 80),(R u98 Z1950 98),Z3320,(R u80 Z819 80)⟩⟩,⟨⟨Z185,Z1184,(R u60 Z2242 60),Z3759⟩,⟨(R u1 Z417 1),(R (R Z1442 u91 91) u124 124),(R (R Z2482 u111 111) u128 128),Z3946⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z3015 u114 114) u121 121) u124 124),Z652⟩,⟨(R u27 Z922 27),Z2019,Z3417,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,Z2320,Z3833⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),(R (R (R Z2697 u114 114) u115 115) u124 124),Z4019⟩,⟨Z690,(R u34 Z1812 34),Z3200,Z690⟩,⟨(R u82 Z999 82),Z2047,Z3488,(R u82 Z999 82)⟩⟩,⟨⟨Z317,Z1288,Z2354,Z3879⟩,⟨(R u107 Z547 107),Z1527,(R u63 (R u51 Z2824 51) 63),Z4070⟩,⟨(R (R Z776 u95 95) u111 111),Z1893,(R u63 Z3240 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1074 u81 81) u117 117),(R u107 Z2091 107),Z3572,(R (R Z1074 u81 81) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),Z2117,Z3589⟩,⟨Z332,(R u82 Z1319 82),Z2361,Z3884⟩,⟨(R Z587 u16 16),Z1533,Z2869,Z4105⟩,⟨(R u80 Z808 80),(R u34 Z1916 34),(R u63 (R u60 Z3265 60) 63),(R u80 Z808 80)⟩⟩,⟨⟨(R u65 Z127 65),Z1154,(R u123 (R u107 Z2199 107) 123),Z3639⟩,⟨(R Z377 u16 16),(R u27 Z1400 27),(R u63 Z2398 63),Z3922⟩,⟨Z628,(R u63 Z1573 63),(R u57 Z2922 57),Z628⟩,⟨(R u80 Z824 80),Z1985,Z3328,(R u80 Z824 80)⟩⟩,⟨⟨(R u1 Z195 1),Z1197,(R u107 Z2258 107),Z3784⟩,⟨(R u65 Z443 65),Z1469,(R (R u51 Z2619 51) u59 59),Z3957⟩,⟨Z658,Z1746,(R u60 (R Z3096 u59 59) 60),Z658⟩,⟨Z949,Z2028,Z3439,Z949⟩⟩,⟨⟨(R Z298 u66 66),Z1228,Z2329,Z3859⟩,⟨Z513,Z1504,(R (R Z2778 u50 50) u53 53),Z4030⟩,⟨(R u80 Z710 80),(R u98 Z1829 98),(R (R Z3225 u125 125) u128 128),(R u80 Z710 80)⟩,⟨(R u82 Z1010 82),Z2055,Z3496,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1107 82),(R u34 Z2135 34),Z3602⟩,⟨Z336,(R u82 Z1329 82),Z2365,Z3896⟩,⟨(R u80 Z597 80),Z1541,Z2881,Z4124⟩,⟨(R u80 Z812 80),(R u98 Z1932 98),(R u63 (R u60 Z3270 60) 63),(R u80 Z812 80)⟩⟩,⟨⟨Z146,Z1161,(R u107 Z2211 107),Z3704⟩,⟨(R u80 Z388 80),(R u60 (R u27 Z1404 27) 60),(R Z2458 u16 16),Z3931⟩,⟨Z633,(R Z1629 u16 16),Z2965,Z633⟩,⟨(R u80 Z829 80),(R Z2006 u111 111),Z3337,(R u80 Z829 80)⟩⟩,⟨⟨(R u1 Z211 1),Z1202,Z2285,Z3816⟩,⟨(R u65 Z452 65),Z1478,(R u51 Z2653 51),Z3966⟩,⟨Z664,Z1779,(R u63 (R u57 Z3136 57) 63),Z664⟩,⟨(R u18 Z971 18),Z2040,Z3458,(R u18 Z971 18)⟩⟩,⟨⟨Z305,(R u57 Z1242 57),Z2333,Z3863⟩,⟨(R u27 Z520 27),Z1512,(R (R Z2800 u114 114) u117 117),Z4055⟩,⟨(R Z745 u16 16),(R u98 Z1839 98),(R Z3229 u128 128),(R Z745 u16 16)⟩,⟨Z1025,Z2060,Z3536,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1120 82),(R u98 Z2151 98),Z3616⟩,⟨Z343,(R u27 Z1344 27),Z2374,Z3903⟩,⟨Z618,(R u63 Z1557 63),Z2901,(R (R Z4136 u53 53) u117 117)⟩,⟨(R u80 Z816 80),(R u98 Z1942 98),(R u63 Z3274 63),(R u80 Z816 80)⟩⟩,⟨⟨Z174,(R (R Z1180 u95 95) u119 119),Z2223,Z3745⟩,⟨(R u1 Z408 1),(R u60 Z1413 60),(R u80 Z2474 80),Z3940⟩,⟨Z647,(R u80 Z1646 80),Z2984,Z647⟩,⟨(R u82 Z910 82),Z2011,Z3397,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1213,Z2307,Z3830⟩,⟨Z472,(R (R Z1496 u95 95) u125 125),Z2666,(R (R Z3976 u53 53) u117 117)⟩,⟨Z671,(R u34 Z1801 34),Z3196,Z671⟩,⟨(R u18 Z986 18),Z2044,Z3464,(R u18 Z986 18)⟩⟩,⟨⟨Z310,(R u57 Z1254 57),Z2343,Z3874⟩,⟨(R u107 Z542 107),Z1519,(R u63 Z2814 63),Z4064⟩,⟨(R u80 Z751 80),Z1854,(R u63 Z3236 63),(R u80 Z751 80)⟩,⟨Z1051,Z2071,Z3542,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1135,(R u98 Z2160 98),Z3620⟩,⟨Z347,(R (R u27 Z1367 27) u59 59),(R u63 Z2385 63),(R (R Z3913 u53 53) u117 117)⟩,⟨Z622,(R u63 (R u27 Z1566 27) 63),(R (R Z2910 u119 119) u128 128),(R (R Z4161 u53 53) u117 117)⟩,⟨(R u80 Z820 80),Z1958,Z3321,(R u80 Z820 80)⟩⟩,⟨⟨Z186,Z1187,(R u107 Z2250 107),Z3760⟩,⟨(R u1 Z424 1),(R (R Z1443 u91 91) u124 124),(R u51 Z2598 51),Z3949⟩,⟨Z653,(R u98 Z1735 98),(R u60 Z3085 60),Z653⟩,⟨(R u51 (R u27 Z926 27) 51),Z2020,Z3420,(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,(R (R Z2323 u111 111) u125 125),Z3835⟩,⟨Z489,Z1500,Z2753,Z4022⟩,⟨(R Z692 u16 16),(R u34 Z1815 34),Z3201,(R Z692 u16 16)⟩,⟨(R u82 Z1000 82),Z2051,Z3489,(R u82 Z1000 82)⟩⟩,⟨⟨Z318,(R u18 Z1297 18),Z2356,Z3880⟩,⟨(R u107 Z551 107),Z1528,(R u63 Z2826 63),(R (R Z4074 u53 53) u117 117)⟩,⟨(R u80 Z804 80),(R (R Z1901 u97 97) u117 117),(R u63 Z3244 63),(R u80 Z804 80)⟩,⟨(R (R Z1075 u81 81) u117 117),(R u107 Z2094 107),Z3574,(R (R Z1075 u81 81) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
