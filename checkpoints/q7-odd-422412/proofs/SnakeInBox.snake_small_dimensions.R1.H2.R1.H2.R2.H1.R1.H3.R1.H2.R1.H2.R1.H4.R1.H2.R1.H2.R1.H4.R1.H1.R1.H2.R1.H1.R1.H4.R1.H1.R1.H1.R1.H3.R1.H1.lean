import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2570094 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 783718705347707014) (lf 5973352521) (lf 9298262528114529304756)) (node (node (lf 43432789794827) (lf 12885729344) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 133605361344659) (lf 3408159)) (node (node (lf 88520954929301) (lf 133056611369066) (lf 88520954929301) (lf 88520954929301)) (lf 16443154611) (lf 121510733439131) (lf 3277145)) (node (lf 18144022454287) (lf 33539064504349) (lf 13282128667113555558440) (lf 16912449552))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 99740291233316286277107722) (lf 15571026104)) (node (node (lf 3422740499) (lf 14362001486) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 16443482325) (lf 3309867)) (node (lf 17044376608779) (lf 100617327796375) (lf 68725718605909) (lf 3178857)) (node (lf 53328528793617) (lf 139100906021037) (lf 131407411962027) (lf 10201464856))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 13758980237) (lf 1958111)) (node (node (lf 29139004497941) (lf 14362214486) (lf 29139004497941) (lf 29139004497941)) (lf 105564995944616) (lf 122609976631447) (lf 3277117)) (node (lf 120409073885339) (lf 12953526455) (lf 995415378645057692) (lf 3539313)) (node (lf 319523) (lf 1441187618913452064) (lf 139104127393965) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 12482887738) (lf 11476885643) (lf 11476885643)) (lf 7315234829) (lf 62128917192777) (lf 3457291)) (node (node (lf 118207768879251) (lf 16241279072) (lf 118207768879251) (lf 118207768879251)) (lf 133602945163411) (lf 14564384969) (lf 3342663)) (node (lf 88521223397525) (lf 1414163272302936090) (lf 827491) (lf 10469212176)) (node (lf 1876137) (lf 1679561) (lf 134706483716275) (lf 1875998)))) (node (node (node (node (lf 1204359) (lf 786467) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 14564270279) (lf 843863)) (node (node (lf 9597698182) (lf 12885819456) (lf 9597698182) (lf 9597698182)) (lf 97318524510375) (lf 5973385299) (lf 3522847)) (node (node (lf 119307817394327) (lf 138554706460786) (lf 119307817394327) (lf 119307817394327)) (lf 16443220149) (lf 122610245001371) (lf 3490139)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 59930564976683) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 105564793733166) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 129207314768011) (lf 1711436585663037500)) (node (node (lf 5570453523) (lf 1876046) (lf 5570453523) (lf 5570453523)) (lf 35737416622097) (lf 5973401683) (lf 3506479)) (node (lf 32437539397643) (lf 100617260679318) (lf 68725987057741) (lf 3391851)) (node (lf 53328528777233) (lf 106115557073053) (lf 1062978719843958954) (lf 10940022812))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 6862972516324592599178) (lf 1504246261309063238) (lf 3195139)) (node (node (lf 117108525703317) (lf 14630559834) (lf 117108525703317) (lf 117108525703317)) (lf 63225878454323) (lf 972895731106496662) (lf 3408193)) (node (lf 981870491076804746) (lf 106115288703129) (lf 14967070935) (lf 3277175)) (node (lf 1368227) (lf 106115557171361) (lf 16040943791) (lf 286750))) (node (node (node (lf 15944059559947) (lf 12483076154) (lf 15944059559947) (lf 15944059559947)) (lf 15906218155) (lf 1712328) (lf 3522833)) (node (node (lf 118209782145171) (lf 15705350250) (lf 118209782145171) (lf 118209782145171)) (lf 8929061900174174208146) (lf 14564270233) (lf 3342667)) (node (lf 121508719730843) (lf 103916399583387) (lf 1876195) (lf 12214255632)) (node (lf 1026919682631073954) (lf 1876173) (lf 134156727894194) (lf 16241279006)))) (node (node (node (node (lf 1335443) (lf 835619) (lf 1335443) (lf 1335443)) (lf 3825541129) (lf 15638012041) (lf 16443580633)) (node (node (lf 44533509398541) (lf 14362001475) (lf 44533509398541) (lf 44533509398541)) (lf 96218744414351) (lf 5973385237) (lf 3260709)) (node (lf 6789122479188201341064) (lf 3825655847) (lf 999920078253801626) (lf 3375457)) (node (lf 18144022470681) (lf 95509714816837451367415836) (lf 1630362445917274154) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 119858445107246) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 5436448843) (lf 139104664527037)) (node (node (lf 14161191059) (lf 16241279054) (lf 14161191059) (lf 14161191059)) (lf 62125695672337) (lf 5839151127) (lf 3473717)) (node (lf 32437673615371) (lf 35737953558553) (lf 139103053766869) (lf 3244397)) (node (lf 53330676293657) (lf 139100905906333) (lf 68726792478797) (lf 105563585773596))) (node (node (node (lf 80396297311661228071944203) (lf 15369420854) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1417261) (lf 53331750412365) (lf 3350935)) (node (node (lf 17044108140563) (lf 14630649946) (lf 17044108140563) (lf 17044108140563)) (lf 92487031301390908245950482) (lf 53332287348821) (lf 3547567)) (node (lf 1286173) (lf 12953526441) (lf 1585320401323098144) (lf 3375485)) (node (lf 368675) (lf 106115490054304) (lf 1657386792527724592) (lf 12482723870))) (node (node (node (lf 112710479093899) (lf 12483166266) (lf 112710479093899) (lf 112710479093899)) (lf 12684992653) (lf 63228026183699) (lf 3424537)) (node (node (lf 963870385950048390) (lf 16242221170) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094107701) (lf 1558296054712647754) (lf 3490127)) (node (lf 103914386137229) (lf 103366643826842) (lf 7047274595) (lf 638992)) (node (lf 56628540203047) (lf 56630151028807) (lf 13724904574675183108148) (lf 12215148598)))) (node (node (node (node (lf 1543626759) (lf 917539) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 58829979639883) (lf 16376463576)) (node (node (lf 1204243) (lf 15704342595) (lf 1204243) (lf 1204243)) (lf 1071953480082866342) (lf 16443416787) (lf 3211559)) (node (lf 7969822190145161576584) (lf 11437233557518980268054) (lf 53332555817045) (lf 3514795)) (node (lf 18144022437905) (lf 139101174472891) (lf 131407546245291) (lf 10201333784))) (node (node (node (lf 92919001325703) (lf 128654538260526) (lf 92919001325703) (lf 92919001325703)) (lf 129204361732267) (lf 7315628109) (lf 139104597409980)) (node (node (lf 12013756563) (lf 14362124374) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 119311441748119) (lf 3391803)) (node (lf 102814874558611) (lf 106115288719541) (lf 139103053766813) (lf 3408241)) (node (lf 105563922071704) (lf 9298023808193998979228) (lf 110016824868412175078228012) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 3288702989) (lf 53331750412305) (lf 3383707)) (node (node (lf 47830836371463) (lf 1876064) (lf 47830836371463) (lf 47830836371463)) (lf 133603213615283) (lf 53332287234073) (lf 3260741)) (node (lf 51131384569877) (lf 1531963) (lf 1859683) (lf 3506557)) (node (lf 1384611) (lf 614467) (lf 7718330451) (lf 14362001438))) (node (node (node (lf 43431850270727) (lf 12885540928) (lf 43431850270727) (lf 43431850270727)) (lf 1433647) (lf 133605361361107) (lf 3391773)) (node (node (lf 48932092846103) (lf 917606) (lf 48932092846103) (lf 48932092846103)) (lf 93091568025198314593337364) (lf 122610379350227) (lf 3293523)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 6912794663) (lf 835600)) (node (lf 100617059377319) (lf 118210990497927) (lf 139104664576213) (lf 12886237248))))) (node (node (node (node (node (lf 286727) (lf 14362632278) (lf 286727) (lf 286727)) (lf 819747502366670982) (lf 7047159881) (lf 942183)) (node (node (lf 43432789794823) (lf 15369502784) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 981902380739747986) (lf 3440927)) (node (node (lf 84122774184073) (lf 138554169589866) (lf 84122774184073) (lf 84122774184073)) (lf 12685090997) (lf 121510733373595) (lf 3359067)) (node (lf 17044242358287) (lf 68723570860085) (lf 15638012073) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 15637881001) (lf 129207314784459) (lf 2072701)) (node (node (lf 5570224147) (lf 14630469710) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 14832803989) (lf 3359023)) (node (lf 32437673631771) (lf 101167352135846) (lf 68725718605853) (lf 3211625)) (node (lf 53330676293663) (lf 139100906021021) (lf 1071986469458690250) (lf 133051108442136))) (node (node (node (lf 1006739467) (lf 105565330604086) (lf 1006739467) (lf 1006739467)) (lf 129205167055019) (lf 15906611405) (lf 1949918)) (node (node (lf 46731190542357) (lf 133055269191766) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 999917878962176198) (lf 3326269)) (node (lf 120409073868947) (lf 101717107875993) (lf 1135028616763703452) (lf 3309941)) (node (lf 352291) (lf 1441187618913386528) (lf 1135037413930598572) (lf 10469900316))) (node (node (node (lf 13624369291) (lf 117660227125306) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 53331750363153) (lf 3326221)) (node (node (lf 100615582834823) (lf 16912449632) (lf 100615582834823) (lf 100615582834823)) (lf 133603213598867) (lf 119311441666201) (lf 3375433)) (node (lf 103914654638235) (lf 1414162721943142426) (lf 860261) (lf 245776)) (node (lf 1482925) (lf 1745097) (lf 134706483585203) (lf 835614)))) (node (node (node (node (lf 1335431) (lf 1335392) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 15638012103) (lf 843831)) (node (node (lf 11678113930) (lf 133053792796736) (lf 11678113930) (lf 11678113930)) (lf 97318524510351) (lf 7852433491) (lf 3178789)) (node (lf 101715631349909) (lf 1499191) (lf 120410684874907) (lf 3539291)) (node (lf 1288047087694561294) (lf 35738221912093) (lf 58830516477995) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 119860459298954) (lf 1711436585662906428)) (node (node (lf 82814444134824463330082835) (lf 835662) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446959) (lf 5973401671) (lf 3522863)) (node (lf 50031738724379) (lf 1515577) (lf 53332555702301) (lf 3457387)) (node (lf 53330676293661) (lf 139101174472877) (lf 1071985919098699946) (lf 95667980976156))) (node (node (node (lf 2885902347) (lf 119858981978166) (lf 2885902347) (lf 2885902347)) (lf 8633913991695816810658) (lf 1504246261309063182) (lf 3227907)) (node (node (lf 954862087250813074) (lf 15369715802) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225475784723) (lf 999917878962077846) (lf 3473729)) (node (lf 981886983818403986) (lf 12953526453) (lf 14967062742) (lf 3449251)) (node (lf 1400995) (lf 106115557105825) (lf 16040935598) (lf 1335326))) (node (node (node (lf 24740957921293) (lf 15369453626) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 1728595) (lf 3424531)) (node (node (lf 118209782145159) (lf 917605) (lf 118209782145159) (lf 118209782145159)) (lf 3825639475) (lf 977398781112287384) (lf 3359055)) (node (lf 103914654638229) (lf 102816351084699) (lf 1908965) (lf 12482723856)) (node (lf 1368103) (lf 1876181) (lf 134156727763122) (lf 16912449566)))) (node (node (node (node (lf 89070240874630) (lf 1335398) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 8560262142083443769480) (lf 16443580601)) (node (node (lf 82208726765350394861289480) (lf 14630469699) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 131403384971431) (lf 7852433429) (lf 3309861)) (node (lf 7969714099905612644488) (lf 3825655831) (lf 990912328639266970) (lf 3408225)) (node (lf 18144022470673) (lf 106115557187765) (lf 1630361895557480490) (lf 10201186328))) (node (node (node (lf 7305658333200028598407) (lf 11677728814) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884532266470469812234) (lf 6241755211) (lf 139104664395965)) (node (node (lf 10403111059) (lf 16912449614) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 5839052823) (lf 3359031)) (node (lf 50029859659787) (lf 35737953542169) (lf 121510733455517) (lf 3309933)) (node (lf 53330676293649) (lf 7084401006900703232156) (lf 68726792478765) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 12214648886) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 53331750412361) (lf 3482023)) (node (node (lf 17044108140551) (lf 133055537627226) (lf 17044108140551) (lf 17044108140551)) (lf 102816619602099) (lf 53332287348809) (lf 3178821)) (node (lf 33537051025421) (lf 12953526425) (lf 1585320401323032608) (lf 3391869)) (node (lf 434211) (lf 106115489988768) (lf 1657386792259289136) (lf 12885426206))) (node (node (node (lf 112711552966797) (lf 133053390143546) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 102158438002440724053245970) (lf 3522841)) (node (node (lf 1253401) (lf 16912449637) (lf 1253401) (lf 1253401)) (lf 3825639445) (lf 1558296054712647706) (lf 3539279)) (node (lf 121508719730837) (lf 103366643761306) (lf 7047274567) (lf 14362001424)) (node (lf 56628003266567) (lf 56630687948871) (lf 16980549875) (lf 12482723875)))) (node (node (node (node (lf 2617368583) (lf 1335408) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 50033081278475) (lf 16376463544)) (node (node (lf 1543675923) (lf 917571) (lf 1543675923) (lf 1543675923)) (lf 1071953480082866318) (lf 14832836821) (lf 3309863)) (node (lf 7969822190145161560200) (lf 101717107957927) (lf 53332555817037) (lf 3539297)) (node (lf 35736342749209) (lf 103916399665309) (lf 130307900334251) (lf 15369175064))) (node (node (node (lf 110511187370119) (lf 11677859886) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 6241755149) (lf 139104597278908)) (node (node (lf 14161240211) (lf 15369683030) (lf 14161240211) (lf 14161240211)) (lf 106114751783085) (lf 122610110881991) (lf 3473723)) (node (lf 120407060603027) (lf 12416639157) (lf 139103053717661) (lf 3457393)) (node (lf 12886220956) (lf 1581121) (lf 139104127639757) (lf 10469769244))) (node (node (node (lf 10403045515) (lf 138550679928886) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 62127843434513) (lf 3211529)) (node (node (lf 47832447049751) (lf 835680) (lf 47832447049751) (lf 47832447049751)) (lf 133602810945683) (lf 12691760790363645214744) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3539325)) (node (lf 1417379) (lf 680003) (lf 7718330419) (lf 14630469662))) (node (node (node (lf 25840603766799) (lf 117660629778496) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349391) (lf 133605361377491) (lf 3490077)) (node (node (lf 31337759285257) (lf 16241279078) (lf 31337759285257) (lf 31337759285257)) (lf 12416622771) (lf 122610379350219) (lf 3342675)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 13208337187768711561254) (lf 15704342544)) (node (lf 100616656707719) (lf 13423403142) (lf 139104664576181) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469667) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819750800901554310) (lf 5973286921) (lf 942167)) (node (node (lf 43433863667727) (lf 12885737536) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 1089988771796639890) (lf 3473695)) (node (node (lf 101715094462613) (lf 16241279088) (lf 101715094462613) (lf 101715094462613)) (lf 16443187381) (lf 122610245066955) (lf 3391835)) (node (lf 10551681742394114621454) (lf 68723570860061) (lf 128108407095464) (lf 10200793112))) (node (node (node (lf 13355786375) (lf 100067235512366) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 120410282221707) (lf 68726792364093)) (node (node (lf 3422773267) (lf 786510) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 16443416725) (lf 3408175)) (node (lf 50029859676187) (lf 101167352135830) (lf 68725987057749) (lf 3342697)) (node (lf 35736342732825) (lf 106115557138589) (lf 1071986469458690218) (lf 138548666662936))) (node (node (node (lf 1812062219) (lf 12214362166) (lf 1812062219) (lf 1812062219)) (lf 129204361715851) (lf 15906480269) (lf 3162371)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 32439284441139) (lf 8191327264458147414166) (lf 3350935)) (node (lf 120409073868939) (lf 12416639145) (lf 1135028616763637916) (lf 3342709)) (node (lf 417827) (lf 1441187618644951072) (lf 1067481769849749676) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 119859250413626) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 62128917192721) (lf 3457297)) (node (node (lf 118207768879239) (lf 835685) (lf 118207768879239) (lf 118207768879239)) (lf 6863008549520194945170) (lf 14564384921) (lf 3162443)) (node (lf 121506840682651) (lf 103916399648939) (lf 893029) (lf 1335312)) (node (lf 1876141) (lf 1876169) (lf 133605898215603) (lf 15704342558)))) (node (node (node (node (lf 1204363) (lf 1335397) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 13490512009) (lf 712759)) (node (node (lf 11678113926) (lf 138551351017536) (lf 11678113926) (lf 11678113926)) (lf 97318524477583) (lf 6241853525) (lf 3195173)) (node (lf 119307817394325) (lf 3825655859) (lf 999920078253867210) (lf 3244381)) (node (lf 1288046537603203086) (lf 68723839311917) (lf 1630362445917470794) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 11677581358) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 128656552321162) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 15704342606) (lf 10403094675) (lf 10403094675)) (lf 62125695688721) (lf 5973401623) (lf 3162419)) (node (lf 32437673615379) (lf 35737953558581) (lf 68725987057693) (lf 3506539)) (node (lf 35736342700049) (lf 139101174472861) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 12214599734) (lf 5033385995) (lf 5033385995)) (lf 8633859947400709554314) (lf 1504246261309030414) (lf 3293443)) (node (node (lf 954862087519248530) (lf 14630568026) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284424723) (lf 999917328870719638) (lf 3506497)) (node (lf 981886983818403978) (lf 12416622745) (lf 53332555800657) (lf 3187075)) (node (lf 1466531) (lf 869298094524989600) (lf 1657386792527921232) (lf 11677319198))) (node (node (node (lf 9887797121270329483274) (lf 12483084346) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686285) (lf 63228026200147) (lf 3162391)) (node (node (lf 819738705199775878) (lf 1876080) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094074931) (lf 1794139) (lf 3408207)) (node (lf 103914654638221) (lf 846779546229620890) (lf 1941733) (lf 12885426192)) (node (lf 56628003282983) (lf 125358554317000) (lf 133605831098546) (lf 11678277678)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 1663051) (lf 16443449529)) (node (node (lf 82209907429036952849072140) (lf 786499) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 131403384938639) (lf 14564368595) (lf 3326245)) (node (lf 7969822190145161576596) (lf 3691405335) (lf 999919527894007962) (lf 3473761)) (node (lf 35736342749213) (lf 106115557187757) (lf 131407546245347) (lf 117657945423896))) (node (node (node (lf 9740205152083120300038) (lf 15369355310) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082665643) (lf 7315529805) (lf 139104127525053)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 62126769446953) (lf 122610110882003) (lf 3211577)) (node (lf 50031738740763) (lf 35737953443865) (lf 139103053766861) (lf 3285391)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 68727060930605) (lf 10469621788))) (node (node (node (lf 10403029131) (lf 128655075131446) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 62127843434569) (lf 3514795)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 100617462112403) (lf 53332287348761) (lf 3195205)) (node (lf 51129237069837) (lf 12416524441) (lf 1585320401054597152) (lf 3416479)) (node (lf 368681) (lf 106115221553312) (lf 1990771) (lf 548894))) (node (node (node (lf 112161729912970) (lf 138550948364346) (lf 112161729912970) (lf 112161729912970)) (lf 15906218125) (lf 120410953392339) (lf 3244315)) (node (node (lf 48929945346069) (lf 16913309820) (lf 48929945346069) (lf 48929945346069)) (lf 7852204085) (lf 1558296054712582170) (lf 3162451)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 7047274535) (lf 14630469648)) (node (lf 88858040197222780681601030) (lf 56630151012359) (lf 16443662549) (lf 12483584058)))) (node (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 58829174300683) (lf 16376332472)) (node (node (lf 1812111379) (lf 16241279043) (lf 1812111379) (lf 1812111379)) (lf 1071953480082833550) (lf 16443449557) (lf 3162411)) (node (lf 1269787) (lf 101717107957911) (lf 68725987057755) (lf 3309923)) (node (lf 53328528793625) (lf 139100906021045) (lf 130307900137643) (lf 10201382936))) (node (node (node (lf 109962438189190) (lf 133052584837166) (lf 109962438189190) (lf 109962438189190)) (lf 129205167038635) (lf 14832738507) (lf 139104060407996)) (node (node (lf 14161436819) (lf 14362132566) (lf 14161436819) (lf 14161436819)) (lf 106114751783081) (lf 122610110881943) (lf 3506491)) (node (lf 102814874558603) (lf 106115288719529) (lf 139103053652125) (lf 3482023)) (node (lf 12886220952) (lf 35738221944865) (lf 139104127639725) (lf 15369207836))) (node (node (node (lf 11476787339) (lf 105565599039546) (lf 11476787339) (lf 11476787339)) (lf 4094009357) (lf 62128917192781) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 15704342624) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 102816619585683) (lf 14564384981) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 1414163272303001642) (lf 128658163130530) (lf 3383707)) (node (lf 1417385) (lf 811075) (lf 7718199347) (lf 786462))) (node (node (node (lf 43432789811215) (lf 119859653066816) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 120410953375891) (lf 3522845)) (node (node (lf 84628054144109948558278664) (lf 16912449638) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685058227) (lf 122610379350171) (lf 3178841)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 1908841) (lf 917520)) (node (lf 100617059360903) (lf 1646665) (lf 16980549845) (lf 639011))))) (node (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 99135754527527676485877768) (lf 942135)) (node (node (lf 95667109314694) (lf 128655746220096) (lf 95667109314694) (lf 95667109314694)) (lf 1360112928808026126) (lf 1089990970819895442) (lf 3490079)) (node (node (lf 101715631349911) (lf 16912449648) (lf 101715631349911) (lf 101715631349911)) (lf 12685058197) (lf 122610245066907) (lf 3473755)) (node (lf 1288047087694594070) (lf 35738221977629) (lf 1925227) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 102266258800686) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 129206375243915) (lf 1711436585663037532)) (node (node (lf 5570256915) (lf 827470) (lf 5570256915) (lf 5570256915)) (lf 26941189333009) (lf 1761367) (lf 3457327)) (node (lf 32437539397651) (lf 101167352037526) (lf 53332555767837) (lf 3359083)) (node (lf 53328528777241) (lf 139101174472885) (lf 1071986469458493610) (lf 10469228572))) (node (node (node (lf 2885804043) (lf 12214452278) (lf 2885804043) (lf 2885804043)) (lf 129205167022219) (lf 8707854109071898132620) (lf 3187075)) (node (node (lf 99516339658901) (lf 14630518874) (lf 99516339658901) (lf 99516339658901)) (lf 32439150206995) (lf 999917878962176150) (lf 3375425)) (node (lf 837755303000948874) (lf 12416639129) (lf 1135028616360984732) (lf 3252619)) (node (lf 811043) (lf 106115557171377) (lf 1135037413527748780) (lf 138548935098396))) (node (node (node (lf 7453250302387237781643) (lf 12483035194) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11611234445) (lf 1712332) (lf 3490065)) (node (node (lf 118209782161559) (lf 1876070) (lf 118209782161559) (lf 118209782161559)) (lf 8929043885775664726162) (lf 14564368537) (lf 3244363)) (node (lf 103914386186389) (lf 103916399648923) (lf 958565) (lf 11677319184)) (node (lf 1876149) (lf 1745101) (lf 134156727894226) (lf 917534)))) (node (node (node (node (lf 1335435) (lf 1876131) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 15638143177) (lf 1684408939645157430)) (node (node (lf 44531361898509) (lf 639043) (lf 44531361898509) (lf 44531361898509)) (lf 131403519221927) (lf 7852466261) (lf 3227941)) (node (lf 119307817394313) (lf 31339772698647) (lf 999920078253867162) (lf 3318163)) (node (lf 1318945) (lf 68723839311901) (lf 1630362445917470762) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 117659421818926) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 1679437) (lf 139104664527069)) (node (node (lf 12013707411) (lf 917582) (lf 12013707411) (lf 12013707411)) (lf 62126769446957) (lf 5839151175) (lf 3309875)) (node (lf 50029859659795) (lf 35737953558569) (lf 105181121517887267174711324) (lf 3178861)) (node (lf 53328528744465) (lf 139100905971869) (lf 68727060930667) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 12214640694) (lf 5033517067) (lf 5033517067)) (lf 8633913990596238000266) (lf 1504245711217672206) (lf 3326211)) (node (node (lf 1237015) (lf 128657491050586) (lf 1237015) (lf 1237015)) (lf 63225878437907) (lf 1777753) (lf 3522881)) (node (lf 981886983751221386) (lf 106115288604825) (lf 1585320401323098192) (lf 3219847)) (node (lf 1859747) (lf 106115490054320) (lf 1657386792527921200) (lf 12214255646))) (node (node (node (lf 95118293049483) (lf 128655343566906) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 63228026216531) (lf 3211543)) (node (node (lf 963853893275631750) (lf 16241279077) (lf 963853893275631750) (lf 963853893275631750)) (lf 3557187605) (lf 51133398212635) (lf 3457359)) (node (lf 121508719763613) (lf 103366643826858) (lf 2007269) (lf 548880)) (node (lf 30239724199943) (lf 1630279) (lf 2007157) (lf 12214255651)))) (node (node (node (node (lf 4764803079) (lf 15704809578) (lf 4764803079) (lf 4764803079)) (lf 12416524455) (lf 50033081294923) (lf 15638143161)) (node (node (lf 82209907429036952849072136) (lf 835651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 792729753094504590) (lf 14832804051) (lf 3162407)) (node (lf 7969822186296669536392) (lf 3691307031) (lf 1810525) (lf 3490145)) (node (lf 53328528793629) (lf 106115557187741) (lf 131407546245323) (lf 119856968712216))) (node (node (node (lf 9740205152083657170950) (lf 11677777966) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96218878664843) (lf 5436448781) (lf 139104597410012)) (node (node (lf 14161207443) (lf 14362083414) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 119311441748167) (lf 3359035)) (node (lf 85231410240267290920763402) (lf 11511025036863824265240) (lf 121510733389981) (lf 3375473)) (node (lf 10805805208) (lf 9298010295745849426076) (lf 110016382146554406048989228) (lf 117658213859356))) (node (node (node (lf 11476770955) (lf 12214730806) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 62128917192783) (lf 3547567)) (node (node (lf 47830836387863) (lf 827488) (lf 47830836387863) (lf 47830836387863)) (lf 133602945179827) (lf 53332287332377) (lf 3227973)) (node (lf 51131384569883) (lf 7084382990303170461848) (lf 12986944727638820388896) (lf 3473789)) (node (lf 10773348927599370633250) (lf 581699) (lf 7852679219) (lf 639006))) (node (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 133605092925651) (lf 3375389)) (node (node (lf 48929945346057) (lf 15704342630) (lf 48929945346057) (lf 48929945346057)) (lf 7852236853) (lf 1558295504352788506) (lf 3277139)) (node (lf 8117288054694580748428) (lf 1548349) (lf 6913024071) (lf 786448)) (node (lf 88859811120682653817520134) (lf 98531217821732469624815622) (lf 16443662517) (lf 12885426211)))) (node (node (node (node (lf 2617434119) (lf 16241680498) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 99739700883462732043010058) (lf 134155989614776)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 1071952929991475342) (lf 14564368533) (lf 3244331)) (node (lf 17044376608787) (lf 101717107859607) (lf 53332555816989) (lf 3359079)) (node (lf 35736342749201) (lf 103916399599773) (lf 131407411962059) (lf 128653061865496))) (node (node (node (lf 109962438312073) (lf 138550143057966) (lf 109962438312073) (lf 109962438312073)) (lf 129204227498123) (lf 15906480331) (lf 1139544861982818492)) (node (node (lf 29138736029715) (lf 128657222615126) (lf 29138736029715) (lf 29138736029715)) (lf 97318457409704) (lf 122609976631495) (lf 3522875)) (node (lf 120407060603019) (lf 106115288719513) (lf 1135028616763703500) (lf 3506545)) (node (lf 1335331) (lf 1441187618913452080) (lf 130307900154029) (lf 10469818396))) (node (node (node (lf 13624270987) (lf 12482797626) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 53331750395921) (lf 3293449)) (node (node (lf 100615582834835) (lf 917600) (lf 100615582834835) (lf 100615582834835)) (lf 133603213631667) (lf 119311441764505) (lf 3162439)) (node (lf 85837127663781805736230924) (lf 1414163272303001626) (lf 133056209641634) (lf 10200743952)) (node (lf 1482921) (lf 11953940565911115726914) (lf 134706483716307) (lf 827422))) (node (node (node (lf 43433863553039) (lf 12885688384) (lf 43433863553039) (lf 43433863553039)) (lf 11142049619144025096206) (lf 133605092909203) (lf 3359007)) (node (node (lf 84628054252200188107210772) (lf 15704391786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148170901) (lf 121510733439179) (lf 3211609)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 62129454243913) (lf 16241278992)) (node (lf 819750800968704162) (lf 5973286983) (lf 16980549813) (lf 1335374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x242e3bb82ad1065 0x20a2486c5650b71 0x1db2487c2ad0572 0x1d9e48787670556) (w 0xa0a487c4570891 0x1d7438f491180f6 0x244e3ae867e8e3f 0x245e0c389158d8e)) (q (w 0xf0a48cc75d0d8d 0x195c367491b922a 0xf1432a86cc8d9f 0x4741b8491d8d0e) (w 0x248609a8866923f 0x1a8a491c4e307d9 0x68c2aa49258eba 0x24a64898710924f))) (q (q (w 0x1d7435b492b8316 0x1de2497c711125b 0x1d8a498c8f908ca 0xc92499c7e708ca) (w 0x1a8a49ac329042e 0xcac19249199232 0x24e63ae8736926f 0x1cc2344c6570d11)) (q (w 0xf7c2dc86d70e8e 0x199e38c86668b73 0xdca49dc243053d 0xa0c08e893d8452) (w 0x196433f86a30312 0x38c0fe8326927f 0x250e49287369283 0x1f0a4a2c2ab0789)))) (q (q (q (w 0x1a124a3c8d10a3e 0xc924a4c6a70e7a 0x6bc2aa494b819e 0x394265494d88ca) (w 0x254609a8188929f 0x8b414149538346 0x255e3e687d112ab 0x25660d1819f0eed)) (q (w 0x256e0e682e30025 0xb44345874d0d59 0xc410046ad83ae 0xa6c02f85a692bb) (w 0x25864a4818892bf 0x62448fc377123d 0x194c36386850782 0x1a8e35186a70cb2))) (q (q (w 0x258e0ce80d50315 0x18e24b2c2fb05c9 0x1b1a4b3c26504d2 0x6d443f4969925a) (w 0x25b6272862092d7 0x62a4b7c5f30bd5 0x21d24b8c3c3122a 0x7a24b9c88d072e)) (q (w 0xe8c42e49758692 0x1c4a4b9c973075a 0x154c4bbc7530eaa 0x25ee401801292f3) (w 0x1c5a4bec6590ea1 0x2606366897f8e32 0x1cf437749838aa6 0x1bc638c86f08ddf))))) (q (q (q (q (w 0x25f433f49858d52 0x26264948552930f 0x1d54364498b830a 0x4fc009498d8ea6) (w 0x1d74381498f8276 0x1af24c9c7111323 0x1d5435c49958caa 0x1c224ccc681132f)) (q (w 0x263c4324995932a 0x201c009498f8fea 0x50409c813d100f 0x26443a8498f931e) (w 0x267641180129337 0x4a3fcc7f90025 0x1fd4009480b9016 0xf5413583b68feb))) (q (q (w 0x194436e499f87a2 0x25d24d0c69507be 0x137c4914975869e 0x248e23d84c289bf) (w 0xa14353c6530d4d 0x340a549a38d96 0x203c009414b829a 0x1d74359414d87da)) (q (w 0xb0c1af46b38d8e 0x15b42b78636901f 0x19fe49c867e934b 0x269e2e986570e81) (w 0x26a63e7860d0fb1 0x1aaa3f8c7f10025 0x8dc14d49ab8cae 0x26be15d83d2935b)))) (q (q (q (w 0xfb24d8c60d10b5 0x1d543a949b38a6a 0x195632a8686936b 0x7a2343c4e50c39) (w 0x1d3c34649b78436 0x7a235ac1d70d6a 0x200c0f449b98576 0x1b4c1ef48039176)) (q (w 0x72c0e6836e9377 0x15b42b78638937b 0x25d64de8975137f 0x208e47a882303d1) (w 0x19460eb86510d29 0xbce1ef82f30dba 0x187234ac05b053d 0xaf44dc49bd8be6))) (q (q (w 0xf3c131836e9373 0x17dc4db49c1872a 0x72430e86210ade 0x270e2b785e8936f) (w 0x1841b749c58ad2 0x249438849c786e2 0x154c4e5c2851393 0x273e4c083c2939b)) (q (w 0x274641982411015 0x274e0e481cd0651 0x169a4eac2430531 0x181444549d78486) (w 0x17cc2f449d990f6 0x25f64be86ea93b7 0xf0a4eec5d30f41 0x1d7437549df9346)))))) (q (q (q (q (q (w 0x11344f1c71113c3 0x1c124f3c55313cb 0x17cc30c49e98eaa 0x27b6377868493d7) (w 0x73419149ef889a 0x5cc06649f18392 0x62a183c3070946 0xbf419149f393de)) (q (w 0x26e64f889b9051e 0x27c61bf837d0f8d 0x27d6436837d0f7d 0x27de3e2837d10e5) (w 0xcda4fcc91d0315 0x1a541b943378d6a 0x4a34ac6410482 0x274c00946b58fda))) (q (q (w 0x1ffe3ff801293a7 0x231a4fdc2ff0199 0x179a4fec7bb024a 0x62a4ffc5690ade) (w 0x802500c2851292 0x180c4614a038392 0x48c3df4a058c12 0xdba503c86d0fc6)) (q (w 0x186a504c39305a6 0xc92505c56b0ade 0x1cea506c0df05ba 0x148c4634a0f8ca6) (w 0x169a508c7bb11c6 0x1c9a509c26504e6 0x8b41b04a158eba 0xaa41e24a17870a)))) (q (q (q (w 0x286e10b81fe9433 0x233250ec98d0781 0xdc250fc84b03e2 0xd7a510c2fb0606) (w 0x288e1e0896992d2 0x1a2c512c74d0c89 0xf0a513c1d7000a 0x12514c2831232)) (q (w 0x1642322c6470c8a 0x26d439c46478e4e 0x191e32c86468e4f 0x1a92515c263049d) (w 0x7fa35cc6b90eaa 0x195c35f41ff8392 0x73c2b4855e8caf 0x1afe49687508abf))) (q (q (w 0x28b603080630b55 0x28be02e805f0b55 0x174c375c9390dd5 0x194e32986ca9273) (w 0x1cea518c4a10a81 0x1dc14146538ca6 0x14c629889b28e77 0x38426249b38a1a)) (q (w 0x14041b944c589be 0x1f7403d87769467 0x28de39e872a946b 0x28e6132826b0535) (w 0x1ca251dc22d0b21 0x126424247298eaa 0x28fe2d6863c947b 0x1bd24a1c9430505))))) (q (q (q (q (w 0x1b9237ac6d30e9a 0x107c36986e58e9a 0xe6431d441f87be 0x20ec154877c9483) (w 0x291613c82ab1487 0x18b2521c7671485 0x11ec28a4a478b5e 0x292e2d785d09493)) (q (w 0x293601680310999 0x1862527c49b07d9 0x10fc2164a518bde 0x2956031842c94a7) (w 0x186431083050c01 0x29462be8a5094af 0xcac52cc57d0c41 0x297617d835694b7))) (q (q (w 0x186430e82230b09 0x2986110862094bf 0x280a355c9a70d55 0xca44d3c325042e) (w 0x1e1e3c3801294c7 0x29961ea830307a5 0x196632c87510c59 0xf7c0028a250da5)) (q (w 0x28962e4855c8da7 0xb1616282cd144d 0x299e03783a902e9 0xca20ecc1d90025) (w 0xb7c1ba4a6985be 0x26864d081d694d7 0x29b61ea826b07a1 0x15422aec5690ab9)))) (q (q (q (w 0xf9c2a249cf939e 0x11942aa45438a86 0x29be38c873e8a8b 0x1442538c47b098d) (w 0x253a539c5350846 0x12842f3494f89be 0x25a64b483c294eb 0x29de2c184e10c31)) (q (w 0x88e30c82230c39 0x29e62668409098d 0x4a53dc07b0ed1 0x154253ec0e901d6) (w 0x2a060c38a7f9252 0x2924286811d0a2e 0x143a541c47b0a92 0x61a542c515087a))) (q (q (w 0xb7c2f64a8781ae 0x2a2e3aa86809513 0x2a3620b841b0da5 0x1432547c2730c6d) (w 0xf0252ac50f14aa 0x19643814a91871e 0x16bc2c6465989e2 0x2a5609a81869527)) (q (w 0x1c1254bc1b507a1 0x13d454a8a8b9516 0x49427a4a99826a 0x1cf43834a9b8832) (w 0xc241b7472b8e56 0x24a42aa4a9d8602 0x1164550c189153f 0x48c0c34aa380fa))))))) (q (q (q (q (q (q (w 0x1d7c0c98782954b 0x2aa628e84f4954f 0x13cc555c9930aa1 0x2abe2dd85a2955b) (w 0x17a2537ca6f0e2d 0x11842e64ab185be 0x11ec4184ab38afe 0x2ade4f18448956b)) (q (w 0x2a7c0c34ab98aaa 0x17d426e8a5e9577 0x2afe22b85cc957b 0x29aa560c19d0f99) (w 0x115c41d4ac3848e 0x2b1e10a8a02958b 0x179a564c19d0f11 0x1c4c2a84acb8bea))) (q (q (w 0x2b3e1fd84c8959b 0x18244174ad194fa 0x20dc41a8abd15a7 0x7ec1a18326957b) (w 0x2b5e1cb8a9695ab 0x2a5a36ec6dd07bd 0x26343164ad9875a 0x2b76304883695b7)) (q (w 0x20ba56fc24712b5 0xfec2614add95ba 0x24a6494818695c3 0x2b8e38d86cf1521) (w 0x2b96261802f098d 0x20a2573c1a31051 0x2b8c2a84ae986fe 0x2bae17d861c95c7)))) (q (q (q (w 0x153a576c38506bd 0x18b2577c5cd14de 0x1882578c7550ea6 0x2bd62be8af3899e) (w 0x20b422b85cd0a9e 0x2be6305882495ef 0x20da570cae515c1 0x4d455d4afb95f2)) (q (w 0x33c3c487cd033a 0x130c26684cf09ca 0xbc1934afd904e 0x188257fc3fb0062) (w 0x115c2e84b01868a 0x1c4c39c8af69607 0x189c1a287530eaa 0x7a441f85e70bde))) (q (q (w 0x2bba57bc8350fda 0xd1430d84cf0afa 0x20b422b8b0594be 0xb5c0f48af70bc2) (w 0x16fc2d687ed15f6 0x16ec41f851d1076 0x2bde41a8abd07da 0x18840f483510ecd)) (q (w 0x1744267857d0bee 0x20b422b854f0b9a 0x1d4c3aa87130e72 0x2bdc2f585ef0c4e) (w 0x16fc2d687ed0a3a 0xfb42dd883f1076 0x280a57bc835157a 0x2c1e1918325005a))))) (q (q (q (q (w 0x2b4a57bcaf71065 0x2bdc418850d0a92 0xfb441b8443087e 0x7a255ec835157a) (w 0x2bde2f182d7160a 0x26dc38984cf0a9d 0x1d4c1a287550646 0x17bc2fb862703d2)) (q (w 0x20b422b8af70bd2 0x16b441a87ed0b2a 0x154a3a9c83b157a 0x68c3e64af79326) (w 0x2bec3a98642960b 0x16ec2df883f0a3a 0xfb423b8ad28ea7 0x20dc55e88350ea6))) (q (q (w 0x36c0c347539066 0x20c423d8adc9613 0x7a23a9cabd0ea6 0x178c2fb8325068a) (w 0x12d41f68a5f0b7e 0x20bc41284770982 0x20d43f686090c16 0x1d4e3a98837157a)) (q (w 0x63c0d183d31051 0x2c2e10e8326957b 0xc92586c33d0645 0xb5c2f44b0f816e) (w 0x1b5c1ef4b118bee 0x173439386268daf 0x20a41a083269627 0xdfc1fd8031005e)))) (q (q (q (w 0x2c5616f882715fa 0x1c643ac862b15f2 0x17bc2f688370e2e 0x179c2f9883f0a3a) (w 0x153c41d882d08ae 0x20b422b8ae1099e 0x17cc41f851d1076 0x4d43e64b178bce)) (q (w 0x2b0455d87cc9633 0x133456180cf023a 0x1fb41fd801315fa 0x2b842728789099e) (w 0x2b0641b860b104a 0x1c643668b150781 0x133c28e854f0e2e 0x2b8427287890362))) (q (q (w 0xddc36683c095fb 0x20fc38b86390e32 0x20a40d88afd0aaa 0xca419586150682) (w 0x2b0452680eb064e 0x20dc3a9860b104a 0x2b842728789099e 0x2b0641d882d08ae)) (q (w 0x67455d8135104d 0x2d405987cd06ea 0x241fd84cd019e 0x133c27287891582) (w 0x16844168ae108ae 0x18da560cb171076 0x2b243e64afd8be6 0x1fb400980e11593)))))) (q (q (q (q (q (w 0x8a420a85a6962b 0x2b065608642962f 0x13343e680cf1505 0x2a0e57084cf07f6) (w 0xcac1a08a911051 0x2a0c52680eb064e 0x69c41b860b104a 0x1b3457084e50f12)) (q (w 0x133c2a787170e32 0x20fc4168ae108ae 0x145c29b85310f56 0x2b0441884230a1a) (w 0x20cc41d883507da 0x2a0e30a83248e2f 0x4d41b14ac18bd6 0xb0c56f88271637))) (q (q (w 0x1f341fd84c91582 0x182c41285491062 0x132258ec229106e 0xb7c5348ac10062) (w 0xc941a08828963f 0xd8c1b082c306fe 0x2c7458f8827026a 0x20942a488310f9a)) (q (w 0x2c7611488370c16 0xc4590c347064d 0x674264878907f6 0x1c442a78553099e) (w 0x1f3458e86b70eba 0x147441b860b104a 0x1ade2a488311066 0x7a41a289b70645)))) (q (q (q (w 0x8fc2fb85e1163b 0x1adc25e8a7d14be 0x20d43f685a30b4e 0x20b422b86410ea6) (w 0x182c412883b1066 0xb8456046b7906e 0x2b0653e8ad10026 0x243c26783ef0991)) (q (w 0x1d5438886ed0a9e 0x13d438187050eba 0x2b0458f8827026a 0x1adc20a842714fa) (w 0x20c43e687ed0a3a 0x20cc41684570a92 0x20dc30588251076 0x8a4497835c8d6f))) (q (q (w 0x133c2d388270a9e 0x10f41bb82c305be 0x18e42f58a5f0a2e 0x1adc41f85f315fa) (w 0x1d4c41a860b104a 0x20b422b8641106e 0xfb438b883b1066 0x65c3e646b7906a)) (q (w 0x1c162d085ec8e07 0x1ade41b86b715a5 0x18aa38bc21b0b09 0xb5c2f5475d8bde) (w 0x1c5c193492f8bee 0x2b4609a84f49583 0x143236dc6db07bd 0x29341934b1f8846))))) (q (q (q (q (w 0x112c4f185529647 0x17aa593c07d164b 0x1bd41ef4aeb95d6 0x2ca64f285548deb) (w 0x1c22595c4e70c39 0x51428a47098e32 0x137441a8a5e965b 0x1ade56e86b70bea)) (q (w 0x16942d180650855 0x147431b883e965f 0x1bc42264b318a2e 0x2cd61f9890e9667) (w 0x2cde1b282650491 0xc9419482170401 0x80626583290062 0x80259cc07d0311))) (q (q (w 0x8fc58e42018c82 0x20942fb820114fa 0x20dc41a87ed0c16 0x1fb619883c48403) (w 0x29f6192802d0645 0x27be03e89ef0311 0x27ea58ec3410c39 0x73c2ae49fb815e)) (q (w 0xba60e682e88abb 0x1802102c1c90409 0x73417346018ade 0x9260e5824885cf) (w 0x93a125c1cb0495 0x72c126424f8396 0x80e0e48202849b 0x1712172c1cd05c9)))) (q (q (q (w 0x15ac2c245c58ada 0x171e2b685c68b0b 0x25922e1c56d0b85 0x15245244965839a) (w 0x290e1dd8a429493 0x28aa50dc1c91435 0x73c5124a2b8396 0x2cde0e68b36944b)) (q (w 0x2572118c1c30461 0xf5c1fb495d8392 0x10861ec842087ef 0x1602119c1c30465) (w 0x159c2f845818ac6 0xb460e282d08be3 0x16da0fac1c103e9 0xf6c23945b78aca))) (q (q (w 0x8be0e1822e88e7 0x156a0fbc1c103ed 0x38c56a455b838e 0x1ab60e286ac95ab) (w 0x12546c3d91519 0x193c002464d8c9a 0x192632480048c9f 0x142002c64b0009)) (q (w 0x19ac05540518cc2 0x192e34581d68157 0x75a330c68d03ad 0x1a440eb466b8d1e) (w 0x75e34981d68d17 0xf7a17cc6b105f1 0x1b641ef468d8daa 0x101e371840687bf)))))))) (q (q (q (q (q (q (q (w 0x19e2307c7490c1d 0x1d2c33846798eaa 0x2ae3a580aa8ce3 0x142332c73d0cc9) (w 0x1c6433d40518e7a 0x19a636886688cf7 0x19f2339c6d10ce5 0x1d3436f467d8da2)) (q (w 0x19b63a6866c8d1f 0x1a72348c74d0d2d 0x1d3c32446938e9a 0x19863a786608c93) (w 0x12346c74f0d19 0x1d1c33540058e8e 0x1a5e3a386d68cd7 0x1a2a32ec7350cb9))) (q (q (w 0x1cd41ef468b8e6a 0x197e387865e87bf 0x193234ec70f0df1 0x1c3c36d464d8e1e) (w 0x198e36286628d63 0x193a361c6c50d85 0x724009464f8d8a 0x73e0e780128393)) (q (w 0x4a0dfc1bf0025 0x73400941cb8396 0x76e0ed8012839b 0x4a362c7fb0025) (w 0x1f2c00946d1901a 0x1b5e40980128dab 0x4a36cc81f0025 0x1ea400946db9036)))) (q (q (q (w 0x1b8e40b80128dbf 0x7a2009c7650025 0x3c0f4400b8016 0x4600881e8801f) (w 0x7a62b083dd0ab5 0x25d22adc5691449 0xf1c4dc46f98732 0x1c3e0d08aa2878f)) (q (w 0xd7a38cc9e90dd9 0x4ac5764735932e 0x1d1e18e89648e7b 0x7323a4c0231405) (w 0xf023a5c00f0016 0x4ac3d5474d86fa 0x2405b8a628e9f 0xdc4132824c8eab))) (q (q (w 0x13ca3d4c3750ecb 0x16423e5c62b123e 0x194c2e8435b86b6 0x203654581888ff7) (w 0x29d239ac7350d01 0x12642f64813892e 0x27b40c448178bd2 0x171240fc44f1037)) (q (w 0x194248fc63b04e6 0x266c27a4975871a 0xe14291812b0c5a 0x28962918a9a9373) (w 0x120a53aca0f0ba1 0x2f42414aa3816e 0x2cee2ac85ec95db 0x1ad23fdc7fb0785))))) (q (q (q (q (w 0x2cf600780110016 0xb0c59fc46b0bd5 0x206e40d844a9683 0x2cea5a1c07d08b6) (w 0x2d0a59dc2c308d6 0xb0c49b4b458332 0x2d1e1cc863c926f 0x2d2607480eb0d69)) (q (w 0x1d9616f876514d5 0x13c25a5c4711519 0xfbc2244b4d8e32 0x261e4c38626969f) (w 0x1064313897d0891 0x106432c497d8b5e 0x2a2c27946598b5e 0x2d4e377844e96a3))) (q (q (w 0x2d562e686eb0891 0x18ea5abc5ad0b45 0x2d3c2614b598746 0x2d6e13485c6969f) (w 0x7225aec0cf0995 0xb0c4a54b5f8052 0x16dc358873296c3 0x18c35a473384be)) (q (w 0x2b94286850f0166 0x9ac15f4b63898e 0x17325b2c3d507a2 0x4740c34b678b5e) (w 0x247e48f863696d3 0x10542864b6b8bfa 0x2dbe23584c696db 0x2dc619585ef0c39)))) (q (q (q (w 0x2dce1e286530ba5 0x2dd6092852309e5 0x2a5a3aac0bd0ea9 0x20d459e4b77867e) (w 0x1bd637a8472967b 0x2de6235841909e1 0xfb25bdc97f0a9d 0x1bca5bec53b0a7a)) (q (w 0x4625bfc3c10d9e 0x12d43214b81844a 0x2e160d883c09707 0x121a5c3c9b50c4d) (w 0x2e2626584c3016e 0x1c722dbc7310b6d 0x29c0f484730d3a 0x285455484f10b1a))) (q (q (w 0x7a631387511322 0x1a762fc84770bcd 0x1f3238ec5fb0bd1 0x1c342974abd957a) (w 0xe94007452f8d2e 0x112402484208d2f 0x3945644049889a 0x11ec5b1470d962a)) (q (w 0x19443924ac98a92 0x292409f85468e4b 0x2d8e4bb8550962b 0x26042a84b8b8c56) (w 0xf841f18b14971b 0x2c5623d86b70852 0x14425c7c13f1491 0x45a5c8c1450852)))))) (q (q (q (q (q (w 0x10542254b9393f6 0x2e5e1cc8372972b 0x18e25ccc989030d 0x4f41b94b9b8bbe) (w 0x2cba5cfc247173b 0x8f41b94b9b9736 0xc8a5d1c3951743 0x27b42254ba585be)) (q (w 0x2d465a88186974f 0x154a5d4c6510e89 0x14cc1f64bab8a5a 0x110c5ad45338a6e) (w 0x8c25adc5a30b56 0x295a5d6c66b0d3e 0x1b944dd4baf8816 0xfe42654bb18092))) (q (q (w 0x2ed61a083ce9767 0xe142a989770c59 0xbec1744bb78a5a 0x18725dcc329064e) (w 0x13741f64bbb899e 0x180c41b4bbd89c2 0x13a427383ec977f 0x2f0e1a983d49783)) (q (w 0x2d3a5dfcbbf1079 0x18725a7c41509fe 0xd4c1e84bc58c02 0x2f262dd83ec978f) (w 0x62a5e5c3530c41 0xf025e6c09701ee 0xdfc1e14bcf86fe 0x12dc5b68ab897a3)))) (q (q (q (w 0x2db62a484cf07de 0x2f4e2ff833b0c35 0x18f2557c423155d 0x18ea5eac5bd0742) (w 0x16a25ebc5ff073a 0x29cc2dd863d06d2 0x2e41734a738846 0x29ca5ecc36f06e6)) (q (w 0x16a2539caaf0c82 0x10545ab4aaf8abe 0x130c1f7890e96af 0x189c52885cc97b7) (w 0x1c4c4da8715141e 0x2f7619d861c94a3 0x2f7e1cd82d306e1 0x18f25f0c3090c01))) (q (q (w 0x2cf25f1c5bd0762 0x77c3004be5847a 0x160c59e4be78b0a 0x2fae50a8a9297d3) (w 0x2fb61d783b11679 0x273a236c46d1695 0x2f8c3d54b4b86fe 0x13d25f1c5170a3e)) (q (w 0x12e45604bef9326 0x1824305882f104a 0x1adc30b8835106e 0x2a0c2f44ac1881e) (w 0xd04574835c9507 0x178c16f861b104e 0x16a41148a830586 0x138435b84b90ea6))))) (q (q (q (q (w 0x2c6658c882695d3 0x47457485a114d6 0x264427884f3082a 0x153c38d87110cae) (w 0x133c5c1883b08ae 0x1adc235860b104a 0x20dc304882f09c2 0x2ad428e8bbf1582)) (q (w 0x182441784e10d6e 0x2fa255acbbf106e 0x2d2435b892f047e 0x102c2644ae98982) (w 0x2f944134b838d6e 0xc9411181350676 0x11ac2f285df09e6 0x190c3e68ae91706))) (q (q (w 0x209c5618b4897cb 0x11ac08e81351706 0xf525f4c4f109ea 0x68c3c48829068e) (w 0x154c150818f033a 0x27a450787130ba6 0x15f43e68be90e0e 0x2fc620584c297d3)) (q (w 0x115c5f44bf38d6e 0x2fd62fb8bdc97d3 0xc942a9834115cd 0x2e0c4f485e50e26) (w 0x190c5748be50f9a 0x2fa420a85a30b4e 0x154a573c83b08ae 0x9cc22b8a51157a)))) (q (q (q (w 0xf842e3883b04de 0x147457385ad0ea6 0x20dc3058825107e 0x20a41a083d4957b) (w 0x154c150818f160a 0x27a450787130ba6 0x88c59e4ae98e0e 0xb7c535823d0402)) (q (w 0x20dc305882517ea 0x2ba4279811d1632 0x20ec22b8bf308d6 0x147455a8abd0c82) (w 0x182c412857d107e 0x20dc5698bbf106e 0x287650e862a8403 0x2af616f823d06dd))) (q (q (w 0x28741bb837f104e 0x20a459e87890362 0xcac1a08345068e 0x18842f785f715f6) (w 0x2efc28e82010c32 0x2fca100c83f156a 0x2b4e56e847b0a92 0x131c41b8b4915f1)) (q (w 0x2b2423d8549162a 0x2be624085ec95d3 0x8044188ae915b9 0x2efc419883f156a) (w 0x209c3a78aac8403 0x11ac1d081b10a7a 0x20a457e86391662 0x16ec35b8789167a))))))) (q (q (q (q (q (q (w 0x13945e983450682 0x20bc4128bbd09c2 0x186c41b86090c16 0x17cc41a84cf1582) (w 0x11dc1f085408d6f 0x19041d88bf314be 0x2f8c57e8ae70c72 0x20d45fa8b3d0b7a)) (q (w 0x1adc111861909da 0x20bc41285f31066 0x1ade41b86090c16 0x1d4c3a7c53115f9) (w 0x138456e4827906a 0x2ad45698618956b 0x17cc35b8831104e 0x2bba100cbbf0402))) (q (q (w 0x1c4235bc4570b5e 0x1adc2a7857117d6 0x106441b883b08ae 0x20fc28e84cf1072) (w 0x1eaa35bc2011066 0x145c28f863b17da 0x2ad62e58642904f 0x17cc2ae85e7096a)) (q (w 0x12bc2784ac1977e 0x1c444f08991121e 0x2b72257c4570a9e 0x1ade10086b71582) (w 0x112c27a81810f99 0x154c39b89e11322 0x115c2d78a510b9a 0x20ec0c0c51d0832)))) (q (q (q (w 0x13c2560c57d1072 0x1d440f489910912 0x294431385730a9e 0x115c2d7818112fa) (w 0x20ec253851d0832 0x2efc2ea86190bde 0x60641f8ac11072 0x12ac2548b4d121d)) (q (w 0x604417883b095e 0x20e420c883f0a3a 0xddc2d686388303 0x1b3c50783c10b9a) (w 0x6c42a9871b0e2a 0xd1c1a087891052 0x187422b8afb0656 0x2efc2f986190afa))) (q (q (w 0x88c41381811076 0x2efc35b81810be6 0x179a0c0c2011066 0x189c2f781e98aba) (w 0x16bc2a78713136a 0x3540c344af88ae 0x110c21f850c8d6f 0x20e4257883a904f)) (q (w 0x12be5df847b099e 0x20fc414c53515f9 0x15245de8827095e 0x2b745df883508f6) (w 0x60441882011066 0x25f606784cc895f 0x4742678b6d1576 0x67456285490a1e))))) (q (q (q (q (w 0x11ec27287890f9a 0x2b064bf872c8f13 0x20cc5df878915b9 0x12bc28b81811062) (w 0x15244138bbc895f 0x25fc2aa478988f6 0x130c2058ae0904f 0x4fc38187aa958b)) (q (w 0x1d444f08b4f1492 0x17bc2a986270e1a 0x2b2428b861914a2 0x115c2a4847b098e) (w 0x2b1441d883f0b5e 0x1c0e41c847b0a92 0x2b72386c2df06e1 0x14c2381cbbf0e06))) (q (q (w 0x2b2423d854917e2 0x17cc30c8add106a 0x60441884af0e06 0x6064198bbf0402) (w 0x17aa100c45716cd 0x20a2257c5f705b2 0x1502381cbbd0f12 0x17cc57e86390746)) (q (w 0x179c57685e88f13 0x20a61ca83ce8f57 0x161241ac2df160d 0x17bc30d48398442) (w 0x20fe13482489077 0x2b261f185fd14bd 0xfb2569c5bd0c71 0x29bc2e84add96d6)))) (q (q (q (w 0x2ba6299851095cf 0x1502576c1b707a9 0xad43284aef87c6 0x4740c44afb855e) (w 0x2c5606d818a960b 0x173a58cc2eb0d59 0x186c1e7857d0542 0x2cf61a083d09663)) (q (w 0x1d0e35887430be1 0x17c25a4c43d149d 0x123c3a14b4d9752 0x51456142f785ee) (w 0x11fc07484c6969f 0x2dae23b8aca96cf 0xbde31682f70c4d 0xdd25b6c2fd05c9))) (q (q (w 0x2a2c0c64b8385c6 0x17aa5d4c13509ea 0xb0c2f44bbf85b6 0x1734537855497c7) (w 0x2fa624a848697cb 0x15145f5ca6f0ba5 0x256c1b84bed88ca 0x26564ca836097e3)) (q (w 0x20b25f9c2c30645 0x17fc30e41818302 0x2fde2fd863a905b 0x28925fcc6f10e59) (w 0x9bc31c4bfb901a 0x2ffe15083ce97fb 0x186c600c49d0c01 0x119457385449807)))))) (q (q (q (q (q (w 0x77c0f182be95cf 0x301e09584f2980b 0x722604c57d0ba5 0x1572605c02d016e) (w 0xe8c3d64c0d8486 0x303e28e851f10b6 0xdca5a5c51d1695 0x12441794c118482)) (q (w 0x56c1078259086e 0x8a4141425982ba 0x12462968ae285e7 0xdd2571c71b0aa5) (w 0x1840e54c138486 0x14744c18bd0982b 0x3066114829a982f 0x292a56dcadb17a1))) (q (q (w 0x24641414c1b8ca6 0x4b4098864e983b 0xf0417a862a983f 0xa943254c218712) (w 0x4cc3264c238546 0xccc1e04c25825e 0x3c3f84c2786f2 0xdca614c8510022)) (q (w 0x2c6144c2b8282 0x127424a85e69853 0x30be1218372985b 0x30c609a8bef0a9d) (w 0x18ea619c4950905 0x2a43564c3585fa 0xa74515829e986f 0x144405d850c9457)))) (q (q (q (w 0x15544bb86289873 0x2a8e24a8aa29877 0x154461ec99309e1 0x310616c836e987f) (w 0x16ac2d2843f0855 0x31164f1844a9887 0x133c22c8c0f0aa2 0x30a64288c28988f)) (q (w 0xdc2624c34907a1 0x2b40bf4c4b85c6 0x256c57c40ad82f6 0x17dc2f44c4d8fe2) (w 0xe4c6144c4f85b2 0x2e41b74c29872a 0x1c442a84c5186e6 0x5e4138807498a7))) (q (q (w 0x4940c44c5582ee 0xcc4272879898af 0x316e1bb83c298b3 0xe1450b86bf148d) (w 0x31760f58284942f 0x295e52b8be714bd 0xa125f3c9ab18b9 0x8b44a146ab8d56)) (q (w 0xbf41dc49439496 0xdd2630c26b18bf 0x2d40e64c638642 0x179c18082e498cb) (w 0x10241fd4c678bda 0x31ae26684c718d3 0x11ec2f64c6d88fa 0x179c18085ec98df))))) (q (q (q (q (w 0x9545134c7188f6 0x31c417285ec98e7 0x306c5e84c7588f6 0x72414f4c778572) (w 0x6c43cb4c798396 0x316662c884c98f7 0xd7263ec4430b8d 0x20fc2d14c7f8d72)) (q (w 0xba4192483f8b56 0x2ee450181df042e 0x7cc0f68a269903 0x292c537855683db) (w 0x18e4221854083e7 0xab43b545578c76 0x1a4e349864a9907 0x1fb2642c4cf0c31))) (q (q (w 0x246414047ed8556 0xf742b08a269233 0x103c20584ca990f 0x18ce3198be09913) (w 0x1334263802b18d1 0x323622185a89917 0x171a647c4230a22 0x31fc1434c9184e6)) (q (w 0x324e1548bd098ff 0x2cb424284970a21 0x2fce0f58bf2890b 0x233a64ac1f111b5) (w 0x1ac5134c978b4e 0x17cc558406980d2 0x16a41b282e480d7 0x18dc31c843d05fa)))) (q (q (q (w 0xd942d44a278b76 0x13fe31b863909fe 0x1442519c6351465 0x190a64cc5ab0c82) (w 0x3262282c5970a0a 0x165e519863b06ce 0xd9432184f90c75 0x13fc28285970b32)) (q (w 0x103c3d5861b12ca 0x2f451383ed177a 0x30b42f985e90bce 0xb9427f87888b2f) (w 0x30b42cb81e70ada 0x17a42f380bd144e 0xe8431c44ff8be6 0xbec2b5874b0b7a))) (q (q (w 0x1874111861912ca 0x17a42f380bd09fe 0x10fc2d544ff8be6 0x182447c443f8b4a) (w 0x1d8a513c8c10b2f 0x1dc2519c07f010a 0x28ce51987d700f6 0x221464cc60b1085)) (q (w 0x211c30588aa9937 0x119422b8770993b 0x116c2e94c9f8ba6 0x327c45287771943) (w 0xa0c49287371947 0x604519857d0ece 0x215c30588f8994b 0xd941e78ca5194f))))))))) (q (q (q (q (q (q (q (q (w 0x88430b82290486 0x103c2c281df05ca 0x32962f485e7017a 0x236a5f2c45717c9) (w 0x32ae4268ca98c16 0x32b664e8ca717ca 0x32be0bb83d50771 0x1114657818f1959)) (q (w 0x2132658c5ad0886 0x311c3b44cb3992a 0x1552623c84b109a 0x32a4622c457188a) (w 0x133c64e8ca7188e 0x7340c7803300ee 0x10f42208427195e 0x32c65885a9082a))) (q (q (w 0x1eac27284b9096e 0x133c27f8c8f06e6 0x77438b86170afa 0x77c1728221044a) (w 0x19042f480bd0b0a 0x30b420783ed087e 0x27e2623c56b0bce 0x21fc62c80d50556)) (q (w 0x31143ee884d0f32 0x32b42d685a9082a 0x1dc0c08c9d194e 0x2e7c0dc4c8f899e) (w 0x12dc647803303b2 0x30b43d584e50972 0x2f40ef82e506ce 0x25c20dcc5e90bce)))) (q (q (q (w 0x22dc1c782ab01b6 0x213447187bb10fe 0x280225bc8df0fba 0x22840f882ab01b6) (w 0x1f5c42388ab10f2 0x5040dd4c8f97ca 0x2f40ef82e50372 0x10fc2e485e90bce)) (q (w 0x12dc6478a268373 0x16a42d687531466 0x13fc3d584230282 0xf3c21f85c9099e) (w 0x2f40ef82e506ce 0x329462386170bd2 0x30b41f685850442 0x15f4207856b0bce))) (q (q (w 0x109c0bf81488ea7 0x16b42d4843d0882 0xe3c3dd4c8f995a 0x11ec0658c8e9953) (w 0x133c0dc875309ca 0xf3c11287170afa 0x77c1728c4706ce 0x161411085e9017a)) (q (w 0x103c1f68ca50c2e 0x6e62b585e7185a 0x236c47e851d09e5 0x264414281f1119a) (w 0x328c3a087371356 0x290c4ac87e70f9e 0x11ac27f8c9b1466 0x1d4e0c085e7023a))))) (q (q (q (q (w 0x21fc3e981a10ed9 0x328e30487e2991f 0x323c4ac8cad8fb2 0x15f40dc875308f6) (w 0xb946238367079e 0x8842f480bd03be 0x10fc2e486170b0a 0x30b420783ed194a)) (q (w 0x239a0dcc56b0bce 0x212230bc8510c16 0x214a3a9c6090c16 0x211a623c8bd0c1a) (w 0x1d4c6234ca58c16 0x32c62f3847b195f 0x32d63cb819d0fb5 0x14743d2819d0fd5))) (q (q (w 0x115c2a78555196a 0x2e8c1a8874a996b 0x6c41e24cb785f6 0x47465b88430556) (w 0x1c44367899109e6 0x216c28e8cb50e36 0x215c412884d0f16 0xcac42888471096)) (q (w 0x6c43f64cb992ca 0x13cc08e8cb7110a 0x1c6c38886cf1322 0x23f43ce851d196a) (w 0x236c41b88e711f2 0x32e430588ab119a 0x139425a86430b92 0x186c4b28cb10f56)))) (q (q (q (w 0x2f423584ff0372 0x30b426785e90bce 0x1f5c09187b48373 0x48c3e1483790c2) (w 0x1542658c8710fce 0x3544fc4cb98a5a 0x212c30688b49977 0x18642b58a5e997b)) (q (w 0x323a660c1b9197f 0x2c544604cc392b2 0x244c50785cf10ae 0x33161e286c70d96) (w 0x14162f385050f55 0x222443f8767193d 0x327c52189f8993f 0x330c0c58685141e))) (q (q (w 0x331e30587e2993f 0x28cc64f8cc98f9e 0x18c2154ccb8302 0x141423d8ccd86e6) (w 0x16941398cc107c6 0x259411e843f0b56 0x88c30e82fb0e96 0x2f40dc86190ad6)) (q (w 0x327a282c5e90bce 0xcac07683531466 0x216a660c181019e 0x334647e8ccf8c16) (w 0x236c47c89310b99 0x2afc4264cd38c16 0x283c669884710ae 0x28cc0c781890d0a)))))) (q (q (q (q (q (w 0x253c0a480cb02fe 0x4740c08cc1000e 0xdcc17d8cc90a7e 0x33064b285ad04e6) (w 0x330413b83951995 0x17242be832b09fe 0x11ec20583e307c2 0x8f452f8c89019e)) (q (w 0x187417d874b12ca 0x17a42f380bd0446 0x19040dc86190ad6 0x33342d442778a0a) (w 0x330611e826f04d6 0x9d42d480590855 0xf8423d8cc104ee 0x1d2c4b2823d14be))) (q (q (w 0x2f4111861d05f6 0x18642b585e90bce 0x1d9c49c42778372 0x1f5c3ee8b3508ae) (w 0x327c3ec87e70fc6 0x2cd249cc0cf1466 0x1f8c3eb87d316fe 0x21ea59ac7d90fce)) (q (w 0xf040c5884301b6 0x112a5bfc6cf0d12 0x18244554c9f88ae 0x1bcc64f88a11983) (w 0xfcc2274ccb96fe 0x332c46088af11f2 0x12dc59a8b7f0de6 0xcc0898077031e)))) (q (q (q (w 0xe7c0c089fb1272 0xdcc0e6835706ee 0x10542858429196e 0x1d2c11e857d0656) (w 0x2f44b2856b05f6 0xaac43c49399436 0x286e2e685cf08ae 0x1fac3e98a910f4d)) (q (w 0x1d0436786890312 0x1e9a2cbc5971436 0x2cd666187d30356 0x21ec3ec82ab1989) (w 0x165e59a85971182 0x165c3ee8cc3096d 0x165e30488b6896f 0x62422683f30fb1))) (q (q (w 0x1d0439b868913c2 0x165c5138457157e 0xf4c623818f194a 0x28cc0c0832b096e) (w 0xdcc08e81410302 0x16a42d6827304de 0x104413b87ab1272 0x172452f83e30816)) (q (w 0x15ac3a5823d0a0a 0x18644b282fb0afa 0x13fc0dc861d0446 0x6e62f485e7017a) (w 0x10fc2d28c9106e5 0x21e404287d284ef 0x8bc32686a0896f 0x3c00586d8845f))))) (q (q (q (q (w 0xaec005450591e2 0xaec2824939857a 0xaec3a54b7f857a 0x9941274c47857a) (w 0x3c00587f49923 0x72414c4ca590d6 0x32de007800b0396 0xa6c14c805b16bd)) (q (w 0x32960088ca496bf 0x32da661cc5116bd 0x330c1b94cb78022 0x2c00786d49987) (w 0x33163f080110fc2 0x2c00780110ff1 0x38c1944ccb9106 0x9941b84ccd83fa))) (q (q (w 0xc0c1b74cd386ea 0x87410b829899ab 0x336624b848299af 0x171201dc03b0225) (w 0x336e31d86390886 0xa5a66ac2fb19a9 0x22ba66ec21d042e 0x1f1a66fc45908ca)) (q (w 0x17a2670c51d0a3e 0x16a42e54ce38ab6 0x131c30a85e699cb 0x219c28f87ae99cf) (w 0x33ae4f0844a99d3 0x112a676c4190891 0x11fc6354cef8832 0x1454542842c99e3)))) (q (q (q (w 0xfbc5a98706885b 0x7f41944b5389e2 0xd2c1a8800a99e7 0x33de22c855499eb) (w 0x235267cc5c91885 0x338667087b90a5a 0x292267dc5f30c71 0x90c67c4cfd80be)) (q (w 0x24ee2e4893a99f3 0x284259fc5ef167d 0xd441ea4a1199c2 0x34062d787e499ff) (w 0x340e2638ae501d9 0x1904013802d0539 0x3416193832318ca 0x186c30e840f0e2d))) (q (q (w 0xf8c38b86209a0f 0x12766838601093a 0x3426214813f0a21 0x119e23383e108d1) (w 0xc2454e806106e1 0x115c2a944698602 0xa7402e824e9a17 0x34362f0855e849f)) (q (w 0xf3a687c3a31855 0x5c01b4d118732 0x25c2aa844d080a 0x18c0a3401788b2) (w 0x17fc1ce86389a27 0x345e1a88d109a2b 0x13d268cc4bd064d 0x5042874d1b8832))))))) (q (q (q (q (q (q (w 0x347e1d7863a9a3b 0x24b4141804506c1 0x163a690c22d124a 0x14743ed458f845a) (w 0x34964c282849a47 0x18aa693c5170c79 0x34a6296897992f2 0xf52695c39506e5)) (q (w 0xd0431043c7878e 0xaf419e83d49a5b 0x34c605e82e89a5f 0x240a699c3010bc6) (w 0x13544504d358832 0xc041914d378f26 0x34ee69983249a73 0xf3a69ec55d0bd9))) (q (q (w 0xa6269fc2bb0756 0x2d41744d4180ba 0x190a6a1c3270646 0x34a43f54d458b92) (w 0xddc1848cc51a7e 0x11945d54d298bde 0x63c0da87630f4e 0xea41d28cc49a8f)) (q (w 0x257e122895e9a93 0x1f926a0cd410539 0x255c141844b162e 0x1d8c3eb8a3308b2) (w 0x86c14e49578f9a 0x64435b4b178442 0x130c20586208d6f 0x15ac27586189a97)))) (q (q (q (w 0x35361f2856f07d6 0xdc41b9824118c9 0x145c2878a109a9f 0xd4c1cb83d09aa3) (w 0x3556206803c9aa7 0x25643b181b30fb9 0x355e51f85d092b3 0x115c4234d598a2e)) (q (w 0x18244294d5b90ae 0xf841f384ea9abb 0x358625c8aa29abf 0x1c5a319c4a10c65) (w 0x152449147178ad6 0x275e2e489d69247 0x354a647c959191d 0x443a54d53836a))) (q (q (w 0x33ce0758cf28e97 0x31aa0e3c1c7190d 0x17244af4c878c82 0x352e2708d4a92bf) (w 0x2b2237ac3db0de9 0x159c3a14ac987d6 0x8be0e1822e8e87 0x322a683ca0b1a0d)) (q (w 0x7040f64c8b804e 0x22c003808c83db 0x23629a8a728117 0x32922e2c2690b89) (w 0x7f45dc4a7390d6 0x32961c78a1c9773 0x2682648cc91052d 0x11643c04d6384be))))) (q (q (q (q (w 0x11643da4d659166 0xce41e74d678ec2 0x26e620c89b89ad3 0xfa46b5c56d165d) (w 0x31aa6b7c5691adb 0x245014d7188d6 0xfec2654d7385d2 0x1c4c4da8a469aeb)) (q (w 0x35e668383269aef 0x9226bdc4570fb9 0x35f62d285a300ca 0x350a392c7250b01) (w 0xc2430d4d7f842a 0x1ddc22d88a49b03 0x36162be861a9b07 0xb5c2fb8d070645))) (q (q (w 0x169421f85c69b0f 0x3c0088c789b13 0x362e15d82bd1272 0x24e400780110dad) (w 0x5226c6c2bd0576 0x10645d34d8f8166 0x266c3154ba7830a 0x2cc1b84d9196ea)) (q (w 0x365607383249b27 0x190a395c72b0b25 0x9a41b74d978a92 0x20d410a8ba49b33) (w 0x367611a8cc29b37 0x367e14b831b06dd 0x2c0078011039d 0xb4c3a54da18ad2)))) (q (q (q (w 0x369600881c89b47 0xaec4144da7801e 0x36ae24c86009b53 0xe4c5048289079d) (w 0x36b603e88469413 0xf3a360c68b0d81 0x36c61a88daf857a 0x31441b980630291)) (q (w 0x36d62508a569b67 0x36de12185c91985 0x2b926dcc47b0bcd 0x35dc6854dbb88f6) (w 0x193a6dec52d1aef 0x283c2e94dbf81a6 0x370e0d487629b83 0x292a6e2c4291659))) (q (q (w 0x368a393ca470e4e 0x371e1ba8373073e 0xdb61cd82d306d9 0xdba6e4c1b719fd) (w 0xd041924dcb85be 0x373e5288d0a9b9b 0x34b26e8c1af0ec5 0xb41924dd3899e)) (q (w 0xc926eac2df174a 0x375e01681fb1b46 0x16126eccafb0db9 0x377630e8ddb881e) (w 0x293a41cc40f1071 0x102626384cd0812 0xf42527c5031b65 0x9c1934ddf836e)))))) (q (q (q (q (q (w 0xb4c3004de18052 0x16c51c4de385be 0x4f41b64de586ea 0x37966f2836e86db) (w 0x16926f3c26b1a81 0x1d8a6f4cd8904de 0x3a41924deb855a 0x37be39b8a4a9bdb)) (q (w 0xc9c08484bd01dd 0x368c11082151a5a 0x37c61b88bb507a2 0x12f46f9c6090fb1) (w 0x302c382824c9beb 0x157425c8a888e0b 0x1c14006824701de 0x4246008df50c86))) (q (q (w 0x7ec1cc8d2d0c36 0xc943f1821b03f2 0x331419e821507aa 0x18aa382c3950726) (w 0x1f7259fc4f3167e 0x63c26785ef1716 0x148c67f8d2d0c36 0x2cc36a81450fb6)) (q (w 0xddc192870506ea 0xe643f583970f4e 0x86c10a81fb067a 0xc8c1ca8393198a) (w 0xe541c98cc5067a 0x37d66018d2c8e0b 0x1f8a6fbc0eb064d 0x37ee3f48df98c06)))) (q (q (q (w 0x1e9a382c70505be 0x182c3e74dc39b86 0x3682382c7e30e0a 0x2b926fec33b068a) (w 0x37fe60086010932 0x2922700c39d06e1 0x1872701c06100ca 0x268c1df4e0586ae)) (q (w 0x3c0088786877f 0x268e3cd800b0f36 0x18ea703c4b30315 0x8444d04a8f951e) (w 0xf142a9843b04ba 0x1c4404a80970786 0x134c26886650d8e 0x2ce438786851226))) (q (q (w 0x2682269c07d08b2 0x974108840509a2 0xf1449385530876 0x1c4404a80970786) (w 0x1a1448986650d8e 0x3c00586e284bb 0xc9a202c8e90022 0x328221dc34303f2)) (q (w 0x1a144f78a0f0ae6 0x1f422d8951026a 0x314611a8c509343 0x3826008800b0395) (w 0x1ffa705c5491145 0x22a4008800f0016 0x22ac0f888469c1b 0xc9c07181b69c1f))))) (q (q (q (q (w 0x384e09187b89c23 0x20ea70ac18912a2 0x17cc30d483b8afa 0x229420c88c69c2f) (w 0x384e09a8e129c33 0xdba54cc4191531 0xe6431c4e1b8732 0x387e03f88b09c3b)) (q (w 0x202a710c60b11f5 0x388e00780110016 0x389609581350f4d 0x218a713c1250f5d) (w 0x38a63c687d101ae 0x38ae42a8cef108d 0x38b60cc819d0eed 0x38be141894912a1))) (q (q (w 0xa0a711c8d91c45 0x2c36b4e319392 0x38ce473800f0022 0x141271ac3a707a1) (w 0x7c450045058022 0x21b43e880d500f6 0x112a71bc78d0ed6 0x38ba71cc283130a)) (q (w 0x10242874e3b80f6 0x10262a4847b150a 0x38f6205840f1245 0x292471e8b491589) (w 0x38f623d85490a1e 0x38fe68580851255 0x1b1c720c2ab0785 0xcc40cd83c09c87)))) (q (q (q (w 0x213407588b69c8b 0x8c2723c60b0c12 0x39261ae835f0096 0x1602725c4450b8d) (w 0xc8a106c575041a 0x3940e54e4d8682 0x364c0e44e4f81c2 0xc94016830908d2)) (q (w 0xb618083050646 0x2dd2728c0851401 0x1a9c1794e539516 0x395615588de85e7) (w 0x395e154807b13f1 0x18ac2a885ef1775 0x15bc2b586189777 0xfcc20c88f69cb3))) (q (q (w 0x222272dc44d0896 0xb923b3ca450ece 0xc6c14c4a45801a 0x148c6c84e5d86de) (w 0xd547064d91871e 0xb7c2f54e5f869a 0x156c2d0824c9cc3 0x39961f9844c9cc7)) (q (w 0x38ea733c99509e9 0x16d43254e3b845a 0x39ae3678b849cd3 0x25d2736c5250d61) (w 0x68c3ec49758712 0x39c611485909cdf 0x8ca739cafb0e89 0xbd43a14047808e)))))))) (q (q (q (q (q (q (q (w 0x18a41e085290a4a 0x1b72119c5af148e 0x17c273ac5290a4a 0x18a429282f51ce6) (w 0x1ce44bf89b50aa6 0x1dca39cc5cd0e7e 0x17bc5f1473f8572 0x39ce21485aa97c7)) (q (w 0x11e14080470509 0x7da736c5291cd9 0x6e14082830036 0x11842e684030aa9) (w 0x39e60fc88029cef 0x39ee20a8c9f1141 0x115c20f4e7d80ee 0x107e28e85290a4a))) (q (q (w 0x22f26f2c2411bc9 0x107a73fc8490c16 0x25fc5238a4b1cee 0x1b2c36689b5141e) (w 0x107e2d783c30d92 0x6a740ca051179 0x16e200dc64b0d22 0x2c3c2f645b98872)) (q (w 0x14742a9464b85c2 0x3a0e3278e748d23 0x1b8632786e107ed 0x2d5e55f8b57193d) (w 0x291c742c52d0f6d 0x1912743c377072e 0x19ac2db4e898262 0x3a2e09187b68b6f)))) (q (q (q (w 0x120a746c2b91941 0x80a747c5ed102e 0x27a459f4e91842a 0xea44014b3f936a) (w 0xd8403b8c189d27 0xd3c4014c198312 0x3a561e983d50752 0x3a5e1d28349152d)) (q (w 0x342a74ac1b51d2a 0x195c60c4e998e22 0xaec4014c198d12 0x3a5674a8e97057a) (w 0x632749c3a51d25 0x3a761b08e9b9332 0x3a7e2fb834b0c39 0x1b4a348c4650d21))) (q (q (w 0x124c04d80190802 0x154c31584370086 0x56c0c481870aa2 0x19544bf875102ba) (w 0xd7c35e892d0cf6 0x661c281230a5a 0x10e09a851d1731 0xb0204dc5f30c75)) (q (w 0x260c1e2443783c6 0x1b4e1378cfa8cf7 0x17442a985ad1a4d 0x1b2c3668a0f12fe) (w 0x349e2d68afc9307 0xa6c14c80290405 0x3a865458a9a8407 0x22d2751c4f90bd5))))) (q (q (q (q (w 0x3a9608e81350a22 0xd7a753c51f180d 0x62a754c3c1061a 0x4b4744430f861e) (w 0x3aae15687269d13 0xa0a756c51d0c55 0xa841424eaf8542 0x3ace15687729d63)) (q (w 0xefa75ac0bd05c9 0xa0a75bc2a900f6 0x4d459f4eb99292 0x20c60f4ebb8a3a) (w 0x3aea75ec1870316 0x24b475fc135101e 0x2b42760c6c70d92 0x15f46424ec38832))) (q (q (w 0x18a455f85550bde 0x1b344da8a0f12fe 0x321622b86c90d96 0x8cc26788270eb1) (w 0x1ce42be857f0c42 0x32141e08bd10656 0x230445f84570b5e 0x224432185c9117a)) (q (w 0x23141bf88011172 0x22dc0d185d510c6 0x342c46042339142 0x3b16366897f104f) (w 0x3b1e19d83451005 0x2ec62bf85731761 0x39f614d8e7d0b4d 0x8e476389b71a09)))) (q (q (q (w 0x3b26320895f1cfa 0x100c5d883df0c1d 0x133c76482a10ba6 0x115c64285550b5a) (w 0x22e444885871182 0x278427685d50616 0x25fc3658a0f0d8e 0x3b1429285290d9a)) (q (w 0x3af40698c1e8c1f 0x32125d8c4d91cea 0x183c45f88c10b5e 0x23141bf83c10c1f) (w 0x22dc0d18e7f10c6 0x39fa60fc2331142 0x1bfc26d460f8c1e 0xff45d886ff8d1a))) (q (q (w 0x1bcc38b86891832 0x16b44af8ec91a0a 0x133c310857d0e72 0x154c2aa85290a4a) (w 0x175440088b91122 0x307c19586411cfe 0x8cc3078bd10542 0x218c0d188c506fe)) (q (w 0x228445b88c108ae 0x341411c8e789763 0x3066320895f1cfa 0x2afc41dc83b0c51) (w 0x283c4da8c190b5a 0x1c4438a871313c2 0x183c5e882a11762 0x23141bf88a10466)))))) (q (q (q (q (q (w 0x230443188b70346 0x39fc60f832b1b0e 0x133c2f78c3a9763 0x1ce42be86210c36) (w 0x115c5d888bf0b5e 0xcac3078bd11182 0x2284119854b183e 0x23141bf88011172)) (q (w 0x1f640d185d510c6 0x9bc2d34233916e 0x107c2c8460f84c6 0x285411685af1a42) (w 0xdfc15583c30d8e 0x1ce64cc8360883f 0x39ec68585171d49 0x244c4f0897f0312))) (q (q (w 0xaac1e186c70d9a 0x20bc45080851182 0xdfc3ec81a30466 0x2ec643188b7118a) (w 0x33c4928c5d064d 0x30661e189710d8e 0x27842d68e7b0b4d 0x1b1c6428229117e)) (q (w 0x115c1e18a291286 0x2ec432088c10556 0x8cc41788a1010a 0xdfc45b87d90346) (w 0xd72119c863118a 0x29458c4bb1845a 0x1122052c36106ba 0x1b7421083f108a6)))) (q (q (q (w 0x8cc7404c1f8dd2 0xc0424e423390f6 0x2d841af4c3b9a0e 0x244c4968a9516c3) (w 0x317609a83c30d8e 0x385a642cd411a09 0x2df241cc9bd1072 0x26f470b809b081e)) (q (w 0x2f4c2ff8ddc9a0b 0x1c726c3c1df1a43 0x33c08b471d85ae 0x39e622b85d29bbb) (w 0x273c2e785171a4d 0x26f470b84cf0afa 0x1b2c3018a0f1186 0x145c31b48c38786))) (q (q (w 0x25fc2f982731a16 0x230c3668a051d8e 0x230e73f83770786 0xcac3db8d051d01) (w 0x260c1e183c506fa 0x22f443188bb1186 0x8cc450873f08ae 0x39bc460887b116e)) (q (w 0xc8a39fc87b116e 0x169a461c2fd0606 0x2144a84d27972a 0x30de1758c369cdf) (w 0x350a51dc4191475 0x33c1934e7b83f2 0xd8273ec18b03d6 0x1ae611689550d72))))) (q (q (q (q (w 0x1552740c023022d 0x30940eb492b9256 0x8a40f5827e9d4b 0x4740678373064e) (w 0xf0c0c4818b06ee 0x9fe36789ab0d12 0x152a5cec2411739 0x115c3be4ebd894e)) (q (w 0x3c0e483289d8b 0x3b266d180110016 0x371c765c26702f9 0x9941dc4ecd873e) (w 0xa1a767c37106ea 0x8a44a4c18b1292 0xc941ba81eb019e 0x9a41b94ed18646))) (q (q (w 0x1ec5004ed384e6 0x274406781eb0552 0x2b5450683250646 0xe6c1cf8e230686) (w 0x2eea76ac37506e2 0x244c3888681136a 0x9f414e81809777 0x9f6150807703d6)) (q (w 0x3b5e51982a912e1 0x90c3bd807d1159 0x314a76cca330302 0xacc1e24edb899e) (w 0x3b2c1b942b3865e 0x154425889289d97 0x12b45a84edd955a 0x1132254cedd0952)))) (q (q (q (w 0x1c4434489e11c0e 0x12ac4f94b518e36 0x27ce5a88555095a 0x1da46ad884700fa) (w 0x18346ae4e078c1a 0x1b0636083909abb 0x33c76ecc3b064d 0xb7c08e8a0b030e)) (q (w 0x3b8630288fa9dbf 0x3b9616f8ee38c12 0x302c0e78a891dc5 0x3b94192832301c6) (w 0x3b9e1a38a0d027a 0xc9c10d8ecd1b45 0x187430d8109021a 0x2a774c3471416))) (q (q (w 0x5f2775cad51d9a 0x25c2776c37300ae 0xa640c08a431466 0x86c1108327019e) (w 0xddc1cf83651b46 0x188477581cd1dda 0x3ba46f18c010192 0x282c0c782df05a6)) (q (w 0x72a774c347141a 0x38c310821b001e 0xc8c1cd839f0212 0x3ba41ba8371064a) (w 0xd1c5068a0b1dce 0x37547714ee79aba 0x3bae506813d0daa 0x3bb616f86050fd1))))))) (q (q (q (q (q (q (w 0x424662821b0c41 0xc94191839b073e 0x3b9c7758eed06e2 0x169a773cd5d068e) (w 0xe3c3da4eeb8b7e 0x3b9e77381ba9ddf 0x1882778cbc10c39 0x1e9a779c3ed0b06)) (q (w 0x8f47754ef58a5a 0x1bbc73288849dd7 0x116403e8b150d0a 0x63c3e9876d10f2) (w 0x332a77bcee71086 0x86c09e84691d9a 0x38c310861d0ff2 0xc9419181090202))) (q (q (w 0x4061a38a0d1106 0x129c08082df13b1 0x4067738ef70376 0x4044ecc60d1099) (w 0x4f4071880a9d9b 0x3b565068ed5064a 0x3b9e16f860511c1 0x21fc0c787dd1daa)) (q (w 0x6ec76683470202 0xa6a080c1010eee 0x381a766c3730796 0x18343e74ed5831e) (w 0xf276aced51def 0x3b143b84ef98822 0x3b162a98cdf99be 0x60277dc9130e22)))) (q (q (q (w 0x28cc76c811d1d9a 0x63c58a8b0900ee 0x20a41318d2a9613 0x11a6234800e9d9b) (w 0x42476cc21b064d 0x18ac2f78b1d0c36 0x368c56a8df106ee 0xcfc5058a0d1d9a)) (q (w 0x1c4c34489b51dbe 0xcfc0c78ec50e36 0x14b430287c49dbf 0x3b7e16f81b51dbe) (w 0xb7c76f86051211 0x86c23481c89dbf 0x4240718bcb163a 0x3b7c19283231382))) (q (q (w 0x3b5419f8a0b141a 0x4945404edf8202 0xdbc0718c149503 0x1c14776832506e2) (w 0x3b5419f8a0d1dbe 0x3bb64ec8edf8202 0x2f2c58e821b08d1 0x270408480e31016)) (q (w 0x283477383250646 0x3b7c46c8eed067e 0x5941b841018202 0x3b7e0dd846982de) (w 0x3572776c4a11bc5 0x3b7e0808edf1dca 0x13a477ec717064d 0xcfc30e861b0212))))) (q (q (q (q (w 0x3b7c76a81011dda 0x26dc319861c9dff 0xc9419183710212 0xcfc27e8ecd1dfe) (w 0x3b7c0da8ed50a86 0x3b9c4264ed58202 0x3b444e84ee78c1a 0x388c4ec8a0d15aa)) (q (w 0xdc41c983950792 0x229403e8ee706ea 0x6d42a1877709fa 0x40476a87dd1dbe) (w 0x11644514101831e 0x274620784ea8793 0x3b5630e861b0936 0x1f3a76fc1010379))) (q (q (w 0x311447f4a7b94f6 0x3bc1934eff915a 0x3c0e042818a9e03 0x2c2c14e4f0581ae) (w 0x3c7044b0b83f2 0x2f5c04d82e69c13 0x3c1e1d1813902ca 0x3c262ff834d0c39)) (q (w 0x9340be85bb00e9 0xb9c134800d018a 0x1eaa03ac09b0c7a 0x88c6d042e78be6) (w 0x522785c5f313b6 0xa12786c011001e 0x26ac787ca190622 0xaa4348871b0d9e)))) (q (q (q (w 0x19243374f1180f6 0xcac50c466f81ba 0x3c4e15486cf04fe 0x2a026ccc3a11b31) (w 0x27fc4784a818a3e 0x1d603a83709e2b 0x14e41d1814117ae 0x3c5e0dd8bd79a1e)) (q (w 0x9a454784fd06e5 0x271c1264a8f8742 0x3a8c57e4f1986de 0x23c42824ea38be6) (w 0x368470485a48a0b 0xe845d04f1b8c82 0x3c5e78b854a9743 0x3c763208101094e))) (q (q (w 0x28a278fce310aa5 0x14c2790c2a900fe 0x29d43424f2389d2 0x1942ce8a5294eb) (w 0x26c31e8a3d0a26 0x14e41d181410c76 0xaac58140659a1e 0x28f621485a68b3b)) (q (w 0x25fc2e98af50aa9 0x294e36586cd141e 0x2bd615584570786 0xc8a581c6411479) (w 0x2c0078d0f8392 0x152c03281ba9e4b 0x190408084a71e4f 0x3c7678e8347141a)))))) (q (q (q (q (q (w 0xfa41f585411349 0x3cae0428ed09e53 0x77408b84110b09 0x3cb62a584e512da) (w 0x1ffc28e84591315 0x263c40586d50026 0x3cb406780e5133a 0x4f409c81610a96)) (q (w 0x63c0dd8a330282 0x342a0b0c11d06b2 0x2afa4c5c59d14de 0x12da4c7cd0b14de) (w 0x2fac6854f2d8556 0x17842d54beb88ae 0x5860b081809e5f 0x21e43b88f11115d))) (q (q (w 0x382c45987d7108e 0x241c28e88d09e23 0x25fc39b85530ba6 0x1d9c14186a9124a) (w 0x1dd2798c18119be 0x3cc2799c7810a3a 0x15f40c082291466 0x3cd62a5896d1956)) (q (w 0x230439b85af0b39 0x22fc1548283124a 0x21ec45088c50ee6 0x8f479a8549116e) (w 0xe7c51983730452 0x5840c08f1d031e 0xaac5f541618376 0x3cde25289fa9e6b)))) (q (q (q (w 0x1a241e281890fa5 0x1d9c2a9871b0d9e 0x4740c08a3319be 0x337c3b38f1e9e73) (w 0xdcc1148f1f8302 0x604519839f1e72 0x348e69187ea9e73 0x1c04219888107bd)) (q (w 0x1b1c26d844b1432 0xf5c1ff848d0dde 0x27bc38786851226 0x3b2a79dc4590312) (w 0x3ccc6918f3b023a 0x152c7888f390a2e 0x3b2e0c08a33073e 0x3ce4133851702f9))) (q (q (w 0xe7c765814106e6 0x249418b82849d97 0x286472b8f398d8e 0x21fc42687770552) (w 0x3cc5198ecb0fba 0xcac0c08f1d031e 0x42e0dd81610216 0x5863e1838f120d)) (q (w 0x3b2e3e1812511a1 0x3cee68589811289 0x15f479a831310ad 0x3bee0c08efb0316) (w 0x60466f87670cf5 0x28cc79a87e71df6 0x19ee0c08f110afa 0x81c00b865d0e01))))) (q (q (q (q (w 0x1994377871109b6 0x244c24683ff0e96 0x1c3c4f7836f0d0a 0x63c08e81630312) (w 0x377476b401788b2 0x1d2c1bb816b044a 0x2a7400b837506e6 0x5e154818f01e6)) (q (w 0x348c00b82291e61 0x3964519867b1e66 0x3c442be84e50c3a 0x5e0c0818f12da) (w 0x326a0b5c60b1109 0x58c1ba4017802e 0xd543a58e0906de 0x139472c8017069a))) (q (q (w 0x5e0858f1d0a96 0x1a2450c830f0509 0x42e15486cf1356 0x1494187c3ff0dfd) (w 0x11342a985550866 0x42c379871b0896 0x1f643b9865d88b2 0x21ec4508849118a)) (q (w 0x5c2a488911172 0x28cc78e818f01e6 0x5e0dd8cab0302 0x1c6c1b986891609) (w 0x337c78f85530452 0x377678b80168cf7 0x337c4578d590cf5 0x1dc4154810b0e82)))) (q (q (q (w 0x63c3eb884710f2 0x35661d181811466 0x2b8e22c810b15c5 0xbc412a820b0d81) (w 0x28641e18283050a 0x154c38d86cf1356 0x1fbc3b484590552 0x9543604efb909e)) (q (w 0xacc1e18283065a 0x1c6c36789ab1432 0x1d8c22c82a90aa6 0x3bec33d87c90fbe) (w 0x604519862306b2 0xacc33d87d28567 0x23ba159c1811466 0x136c38083df0c0e))) (q (q (w 0xf64219848d07fe 0x1c6c225844d0aaa 0xcb622c810b0de6 0x1d61d1807506e5) (w 0x25b4360c58307d9 0x3c6470485bb06aa 0x1d47838d9906de 0x145c31d863d0bfa)) (q (w 0x5441d18d590566 0x13947848e590376 0x1d600b818f1bba 0x16b43a0859d10ad) (w 0xd5411e8e088567 0x188446e8cfb155e 0x15f420a8e190b5a 0x360c746844b0ba2)))))))))) (q (q (q (w 0x42c379874111be 0xaa4452807f11b2 0x63c2728f090eee 0x1524426887f0302) (w 0x22dc0dd83a30fba 0x5e00b8f1d00ea 0x3a8203ac93f0d8d 0x23fc04281890a3e)) (q (w 0x1f0c3f38ecb11a2 0x28667508c56927f 0x3c341ba4d598a3e 0x1d41e24ddd9c12) (w 0x14ac29386dc80eb 0x16b42c48c969d43 0x1674685841509de 0x283c4bf8189193e))) (q (q (w 0x1b34114891313c2 0xf0c51486c70d96 0x162604286410556 0x13940648e811405) (w 0x25b407383270436 0x174c4574c97868e 0x15f413f874119be 0x25b41548a330fae)) (q (w 0x228445288790ee2 0x5c1a38f1d031e 0x145c2a9427f8302 0x3cac774871b1d03) (w 0x152c3ec81411e26 0x11641a3818f0c82 0x1dcc0dd807f116e 0xee990f6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948624),(11,67404698835513078512361625),(12,20771215915279992755492794126762762269),(13,411078048925814595148352666896638757109794),(22,134702725259445),(29,65289410570967669760229511),(33,309514329630138465305336471574),(35,747805852612901954708832616486),(36,827043686533867342118183862342),(40,128451098641342737766514699),(50,9335038907275722072210),(52,16616688715103144019930474951534026758),(53,1139544311555645623),(58,3813556014708317592197497857761294),(69,1425551),(70,9335110971468977643707),(77,139104530170044),(82,52174511276858908223245567086349860904),(85,127242468005662085500534803),(86,8117414157133615882380),(128,76171108290306255799656535),(133,1072075721095061590671534202894),(165,119859250954395),(166,7822338331537795268742),(176,1134992875521056829),(181,12885426231),(192,1425454),(220,1099011915513610422),(223,80273610948643),(227,29922832695026112912244742),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(244,134156727959762),(246,2089335797133173826439968242941962),(249,2535581007247682056356713288040480),(250,10846928735012546469894),(251,10847144912192706764806),(255,100067236446375),(256,111225787599529900205940815),(257,8781469930986696687784),(258,100067236438150),(262,197919140020263),(273,16376332457),(279,163425616307353245215308726278),(280,10994736874783114616842),(281,1135024766727962710),(292,837765199746654346),(293,1053944579064430763),(294,1053937981860438154),(295,589330187723269991831885406374),(300,212523165492200682788326650029407069528578917757329434),(302,214768032062890090241803503869556212477074084810858510),(315,76171108344370893549813914),(318,130845172359183),(319,67404698835508679593369678),(345,1069651829512432459720648212527),(354,16616688732438838669006218255830958086),(360,11289920813158069854226),(370,837769598330101906),(371,9335147000265929572564),(372,1089973376486105234),(377,1914123853098246158),(379,63140865383266934065693321275441217602),(380,128150416794022560659816468),(387,121508719665298),(391,247614909629780805311911182360),(406,22106293977371366671068201349232294712226512773134),(411,247605237042488134778759692312),(429,109411771653769707727052827),(438,6899906541816393212043),(479,19647258430254539801411598),(483,591804254671424299213551689888),(484,981838051121176593),(495,14794739153262386675778),(507,12027736550504451858438),(514,1053941280395296874),(515,124523196739434889154707464),(516,8966144560948835467414),(527,20771479611373918284407259527203119136),(528,12175328519691929477130),(534,8634076146023963771018),(539,105565264421032),(541,824254950418882710),(543,1071985919098724522),(563,209),(564,995398333932773533),(566,2332724719933924086383570313297926),(569,12470512451469814947858),(578,4908892835657731691631724427624587),(584,37782510927659966457446429),(590,9298249009616112746663),(596,29319845736439717038383130),(599,133604757168309),(603,105557411618831),(610,564567761230167837053526679699),(617,9135466937891663127740337780236323776850680823825),(623,1026940026482163865),(639,1139544312159944886),(642,1089970077414260850),(663,2515266406971510306941989988876316),(664,1139536064883155144),(665,1026942225773822109),(673,138553297944732),(674,12987016787981636993041),(683,9335151499467107565724),(685,16040878255),(686,1917155),(687,1982691),(704,1621353597059530792),(706,15638003880),(708,37056652227601894265845969801175105567),(711,13355929156955920621615),(715,14362140768),(718,111225344855148633803726895),(731,2271899778577775211286597128749090),(732,2515288693821595332952751874785324),(737,138554371817644),(738,130307833036971),(739,138554371571884),(760,1675403390463148084),(768,1135041812513849524),(775,1071985917487882413),(779,1876150),(793,134706416558269),(802,14351864145614343323654),(803,1860046026913169450),(804,14499438098204019736582),(805,1094498966614499475),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3023169),(810,3514655),(811,3547451),(812,309519165923766794971811274812),(814,93545240256114317298695885878675153545541881339977742),(815,3318025),(816,14499591230488700059682),(817,3350797),(818,3481873),(819,3514641),(820,3547409),(821,14647165183078376472610),(822,3186967),(823,1744450650320982378149293051691014),(824,3449113),(825,3547417),(828,3416349),(829,3894688165879593995202542696652814),(830,3547421),(831,3023135),(835,134154848501913),(836,3547423),(837,14794739135668052885538),(838,14499591248083033849922),(839,3187015),(840,106390084321065885076029457),(841,11031603344631304355874),(842,8228094636420488282251),(843,68915893012521213693763723),(846,1139544311555875029),(849,750248187656341085507639566350),(851,3481903),(853,34155991687194967395319822),(854,282280554095039643588122443794),(856,14942313105852063088706),(857,2629943),(858,783706608773414958),(859,10551785325185745502233),(860,32340979549718945017839630),(863,3121467),(864,1049464071731642537),(865,3350845),(866,80273610948675),(871,3547457),(872,80273610948709),(873,1139544309005426861),(874,80273610948638),(875,80273610948710),(876,1089951383434608754),(877,80273610948720),(878,15052993570294320398402),(879,702641815480746012),(880,2069018727022511956627962493747206),(881,1053922586415644778),(882,3187019),(885,3023183),(887,3481935),(888,3514703),(890,282280555275775397087943393298),(892,9334921798841869369497),(895,247614909629780805311978291224),(897,9335147001365508333783),(898,106115557187614),(900,3514715),(902,1094478076094898330),(903,3579064710499651502097),(907,15638003879),(908,2842959),(910,1139544311555612853),(911,3383655),(914,259998239548003133278107533346),(915,37783101309053563100954672),(916,3416427),(917,1562807901146923050),(921,2271899778577775247328590166507581),(922,1292566082363998234),(924,1292566082363932698),(925,1360165705768886314),(926,11585118278274758623261),(927,117660630597718),(929,35365286459720864111280180),(931,837771247530205330),(932,95668787273865),(933,1026919683100868776),(934,11806208973589243494429),(935,9335147005764158841032),(937,14362787943),(938,116010759078035),(942,1711502556964552764),(946,73450877460088965743984778),(947,105564793610287),(963,684627416971264024),(964,76473524271214491197866171),(980,8633918497494601515146),(981,9003105606939157643476),(997,7708172360418669915138071471022162),(1014,96718234826095207838384153),(1016,819735405792378934),(1018,837749804301860922),(1020,864771402066083904),(1021,34156139261156903793066016),(1023,80273610948686),(1025,963869287847886934),(1027,981864992377716826),(1029,80273610948704),(1030,1562766664964194318),(1031,1414228693312036890),(1033,133605831188693),(1035,133605831123122),(1037,24181431311140196295327758),(1039,23879015370781403396653070),(1041,1135006073687965820),(1043,106393367769450662224060448),(1044,869297544769175725),(1046,139102717935797),(1050,8965959894120512471208),(1051,102265051004955),(1052,139104529875121),(1053,14020354227077420752956),(1055,71939757254709658328088714),(1121,103916131229862),(1157,95665095704625),(1158,13429788191944845393964),(1159,12322934001327489499206),(1160,11142049619144025038865),(1161,3383583),(1162,2629919),(1163,1445673074652561430),(1164,1445681871819456550),(1165,1292568831210160160),(1166,1292568830941724704),(1167,1139544861848600780),(1168,837722313356206107),(1169,1094495120471548102),(1170,3383599),(1171,12986944725439260139551),(1172,1589788262728417302),(1173,29319698112917294823948302),(1174,3383611),(1175,133604757135541),(1176,6845898833),(1177,6510223390),(1178,100617260703894),(1179,100615380738099),(1180,8412584591307564245127),(1181,1058448728514674830),(1182,103366643630123),(1183,579421830598615573430073155616),(1184,828762948495417479),(1185,309519165923712734181814820878),(1186,11806425149669892284448),(1187,981870488190722141),(1188,14206428078128464511811598),(1189,101167352135703),(1190,12987016787981636935697),(1191,68916963040788673358667911),(1192,10551947470165694996494),(1193,86441775180659589822799886),(1194,11142315338119512449038),(1195,6775072595343180259322842516422686),(1196,532513),(1197,1094477525801844870),(1198,109413085282471),(1199,1062978716488294539),(1200,1364608281359892494),(1201,10551974489564368805902),(1202,837771247731761298),(1203,139104596893867),(1204,19647258443766438262210586),(1205,725165861937872960),(1206,127557778735257),(1207,139104530088114),(1208,19647258394216945615552526),(1209,851266649557827642),(1210,123617277192009961460531234),(1211,3121505),(1212,37783211944482009084559392),(1213,963850593868234838),(1214,999917328870719511),(1215,3514721),(1216,2892097),(1217,794833976715789493584905240608),(1218,2744623),(1219,1292601820317581404),(1220,1292586425543950368),(1221,279807093454708262015361998880),(1222,3121473),(1223,34156139369260889183739936),(1224,3383643),(1225,2892123),(1226,1562782060006162458),(1227,3416379),(1228,2580767),(1229,3121499),(1230,1134987379708313724),(1231,76169447916704787734986908),(1232,2292167328366708793777896890294289),(1233,810742502202212376),(1234,16980418780),(1235,6752310067380087865478),(1236,14362787870),(1237,3547439),(1238,8781442908839042203787),(1239,869298093920985248),(1240,138550679928919),(1241,76472970805842434749710536),(1242,3416445),(1243,1094493469056270503),(1244,37782916841612276182507549),(1245,14315123807345938333762),(1246,139104530137272),(1247,16980418748),(1248,869297544769192109),(1249,133606032556210),(1250,16309330098),(1251,103366643826827),(1252,2892079),(1253,1589797059895279630),(1254,240188175866910160218164035598),(1255,29319845722916825407553568),(1256,1049458024551973016),(1257,824241204979908742),(1258,8781708627814328426662),(1259,1062978718233223343),(1260,12214599767),(1261,139104530219186),(1262,13577488242573564051480),(1263,19647258394225192422604814),(1264,3383631),(1265,2892111),(1266,1589814654229069838),(1267,29319845686895725640941582),(1268,3416411),(1269,139104530268376),(1270,2744607),(1271,24181431293125797785845777),(1272,1134992872366907451),(1273,29319661219454985995280398),(1274,837755299443515453),(1275,8929061886975671803965),(1276,19647110820264355939139598),(1277,116560246309013),(1278,981870487116439579),(1279,16309330130),(1280,14508844000472858901004302),(1281,95668787273862),(1282,16242098279),(1283,102265051201563),(1284,58337570707452373950128295),(1285,1876152),(1286,842274297670213779),(1287,3481969),(1288,138553096110173),(1289,1071985917487980717),(1290,3383659),(1291,309519165923766777377276010522),(1292,264946977058585738679398146062),(1293,111228259463236327041671215),(1294,37783211921949166198521888),(1295,981884780365078567),(1296,102816753819802),(1297,19647258443769736931311642),(1298,104576695564619044209549341),(1299,1753200),(1300,19647258394225192691040270),(1301,71939720181062681064751242),(1302,1071985919098314891),(1303,1071985919098216587),(1304,1103503419372044444),(1305,385039),(1306,6442835983),(1307,3481963),(1308,1071960626908471438),(1309,109411771653779054783848495),(1310,8781713157805120503947),(1311,139102986403949),(1312,1139544860908855483),(1313,11677474865),(1314,837769598330101899),(1315,14020088508102268911676),(1316,1094495120404332698),(1317,13577366650333239574576),(1318,999917328870465671),(1319,66800641758581733673107611),(1320,106695673137442950270910544),(1321,97023085934853205961080864),(1322,8634076146574324023500),(1323,9298249009618260492488),(1324,14497022057),(1325,14496374841),(1326,7084382990303103352984),(1327,134155721179336),(1328,118759605280937),(1329,824256600021844102),(1330,106115020226720),(1331,58337054090517623562469515),(1332,1094477526070509718),(1333,1094477526070542490),(1334,106115221528736),(1335,3023201),(1336,8966117539351138853014),(1337,837768498281513018),(1338,1292595222710714416),(1339,134154848641193),(1340,999917328870744214),(1341,100059182391311),(1342,101167352135815),(1343,1292586425544015904),(1344,29319808829410534100279318),(1345,8966135552647921811606),(1346,999919527894032538),(1347,10551929440923711389721),(1348,1094498968359362743),(1349,2842911),(1350,2028466290842674116885172300431366),(1351,76473561169208987493032109),(1352,11806479192865420607517),(1353,13356005721448725102666),(1354,10551947470165694996502),(1355,869298094524833945),(1356,264946977058585753522872246294),(1357,104576031414278396255133725),(1358,134702725243050),(1359,1292586425275514912),(1360,29319698112917294823981070),(1361,981904030141407383),(1362,10551803340134145040406),(1363,702645106968354840),(1364,12765709902292852490266),(1365,1562802403186245664),(1366,29319845736440270149648410),(1367,1090000867967975594),(1368,1099011914909311159),(1369,13577312604388663763017),(1370,15705292974),(1371,1589814654229102662),(1372,29319698112943136233275424),(1373,29319698112917294823981078),(1374,8966176069101918019757),(1375,13577312604388730871887),(1376,2974049),(1377,8966176068551893532811),(1378,1049460773465284818),(1379,97318457368710),(1380,16980312277),(1381,133605831123154),(1382,1873550777474809888),(1383,7969961829224554872966),(1384,12765561280205473407007),(1385,1139544861915447469),(1386,100616656593031),(1387,869297544769020057),(1388,1139516820946133145),(1389,309517654212968340240143351840),(1390,9335106468968929001672),(1391,8966176068551625236614),(1392,999917878962176200),(1393,16118755626189814193650019795971743758),(1394,999917878962176135),(1395,34156139337730741036646417),(1396,68916963058801972490772634),(1397,1099011914238410933),(1398,869295894964699288),(1399,995415378108162204),(1400,1878069771338743868),(1401,15570763865),(1402,455596090190448224845433266208),(1403,1562802403186180128),(1404,1094498968963268755),(1405,123616834470152191827386402),(1406,139104530301148),(1407,109964518949047),(1408,127557845835945),(1409,8707921671313585160331),(1410,1288114707726852110),(1411,828762948696916136),(1412,5801358464440648186087010864652319),(1413,8781474434036165427342),(1414,869295345343209638),(1415,950360688727310483),(1416,133605830877365),(1417,37783212016548400826384464),(1418,10551929453568162258958),(1419,1071984816164249742),(1420,282280554205729115229634494482),(1421,11584965138294637936671),(1422,134154915684535),(1423,8670969634721743126733),(1424,100616455266454),(1425,67103316034420703403098247),(1426,29319845686895725909377038),(1427,240188175867049786649616834577),(1428,29319698112943135964528654),(1429,134154714284185),(1430,8191340772507713495179),(1431,8781713157805590659276),(1432,111230178284951948858630252),(1433,1932088225909227534),(1434,105563586043937),(1435,851278747542053002),(1436,10551893412126692425745),(1437,133597307232307),(1438,106115490046112),(1439,1032515441575152628765896966170),(1440,134156726722611),(1441,34155069322960886986653713),(1442,34155069322960336895287313),(1443,1139540462862344379),(1444,1026942225639629000),(1445,309514329630174497402702397472),(1446,289712427268365146958739079202),(1447,8966176086144348250251),(1448,106690913674791253176475662),(1449,60147454136610015368790030),(1450,34156139369251542462447686),(1451,61151262720244241241677378726547546126),(1452,1139544860908806301),(1453,9298230999068712870090),(1454,999917878962077719),(1455,8781442908838840983698),(1456,94907466065759236446699543),(1457,1715924790516842528),(1458,869295894830579872),(1459,8966117537701804040339),(1460,1288114707726852118),(1461,133605831139541),(1462,851282596369686674),(1463,999917878961684563),(1464,14496473145),(1465,34155991687204313848217632),(1466,12765709898993713274909),(1467,869298094457725081),(1468,12766097217358431739983),(1469,1932097572630626384),(1470,1139536064882999453),(1471,73147133340642768407642226),(1472,70427898814747242860322966),(1473,1094477525197996179),(1474,11806353092076122865689),(1475,1878069771875745884),(1476,73148203422957272563351750),(1477,37783211944482009621430304),(1478,1445708812874612768),(1479,8966104026352293486731),(1480,8670969634721742938251),(1481,534854176828931903333271257224),(1482,1504313881341321230),(1483,1139516821147566234),(1484,29319845686869884500394006),(1485,5132051340522759500811255714250940),(1486,846779546028187787),(1487,1058449279075721355),(1488,1139539910891774106),(1489,1058452027854921882),(1490,1094477526137757862),(1491,2170443156859309796560849382588430),(1492,27808651491856696255627278),(1493,12987070831176628568093),(1494,2150183021712667094620374800023562),(1495,76171255886792789954470087),(1496,11585037196439035723823),(1497,8191327264457543041159),(1498,106115490046128),(1499,37782916796570231252451357),(1500,73146875099735434166681735),(1501,86747216522172054309928992),(1502,125358889951436),(1503,1099011913835520147),(1504,125358889861273),(1505,106114684551321),(1506,9298249003020922060980),(1507,106115489857689),(1508,9335119983616638746824),(1509,127557845917849),(1510,47525417885100442990887960881211252750),(1511,11806479192865622130720),(1512,11806479192865622065184),(1513,139103791669429),(1514,1139539913106481325),(1515,76472638606802777638412441),(1516,8929070911221921120426),(1517,6774874518287027935400158346993738),(1518,134154915602613),(1519,842273747780214938),(1520,1135041812513849533),(1521,133605830336563),(1522,34156139369260888915304480),(1523,1950150451093954574),(1524,1089990971155439762),(1525,34155991763780352463994912),(1526,34155991763778151360233489),(1527,1589821252104175642),(1528,8965964399367460831366),(1529,101167351095335),(1530,133605159788725),(1531,1139544311153000629),(1532,2974031),(1533,2535566147130843000300927109513230),(1534,1139544858761240749),(1535,106115490054193),(1536,1135041812513890484),(1537,9298249011817350627508),(1538,12148154542),(1539,12765561280206010277917),(1540,1657452763560935472),(1541,116009685147786),(1542,124807120543915),(1543,57128644878783260614418486),(1544,846779546028163211),(1545,1058448728716075162),(1546,94018647244934),(1547,309514329630138468605683433504),(1548,3732416472773544201412099336036366),(1549,11843372707404541722672),(1550,1445681871819456526),(1551,4549806655356813774617112663118893514687528970),(1552,114859759342597481028821024),(1553,117269494144196338226946082),(1554,122407096840658888262115334),(1555,11806208973589042167833),(1556,7121294495598012334134),(1557,986391685037899933),(1558,133605831155925),(1559,1058449279075868826),(1560,240188176272918691969226989599),(1561,981904030141407378),(1562,1139544860908757171),(1563,282280555164973319511150526504),(1564,999920078253801619),(1565,9298249009616112738471),(1566,1589821252104241226),(1567,29319845736440270149992480),(1568,1094478076094881962),(1569,8781708649257623699594),(1570,34155733468823776722681870),(1571,68915892971992665942253714),(1572,869298094323531929),(1573,1094478076094660755),(1574,601707171482019217629267410998),(1575,133605830910133),(1576,846779546028318867),(1577,1855536378965327904),(1578,66498447071048940483936394),(1579,10551947455322220896270),(1580,8006855301971831169081),(1581,1441255788969852960),(1582,3732416480631746550397719739105311),(1583,9298023808193931870364),(1584,9298023808193931911324),(1585,6899906535768877908119),(1586,98416425255046),(1587,8966135548799832473746),(1588,14564253830),(1589,999917328870326406),(1590,8191340775253002576006),(1591,1094498968963571890),(1592,1094498968963571893),(1593,16616688737389691836617105506075492358),(1594,73450582456316567458594962),(1595,309519165923712737481087778833),(1596,8781438389294415822982),(1597,8043465016613079097377),(1598,138554371711148),(1599,18136064235225958058344462),(1600,73146875099734884410867846),(1601,837731656990597167),(1602,71939314343690258917744806),(1603,1076478522535624838),(1604,1049460773398061206),(1605,999917328870269063),(1606,8670987649669068832938),(1607,1572897),(1608,579413066993516285054074077322),(1609,96718677547955175890878481),(1610,52780249505831),(1611,7933059319032729280665),(1612,105565330923584),(1613,12886392896),(1614,1491022),(1615,12322934001327489499150),(1616,13577312602188029493265),(1617,712734),(1618,37783211921949165929889821),(1619,1491056),(1620,702630267789516861),(1621,1491040),(1622,1753118),(1623,1753270),(1624,102265051283483),(1625,100062000963623),(1626,871585958027008460576632012879),(1627,71939498793112749145948328),(1628,12987070831177165439005),(1629,160949132097932079029763121166),(1630,119861130215514),(1631,16376332488),(1632,712782),(1633,8781496958631842013354),(1634,98967590600734),(1635,450590),(1636,1490974),(1637,864790096045736000),(1638,824256600088977543),(1639,138550679928935),(1640,16912924796),(1641,102816283992218),(1642,102816753819818),(1643,1071958427885191337),(1644,995415378779332754),(1645,1139544861848338604),(1646,833262149740863630),(1647,794705),(1648,1135026963334570077),(1649,1099011915781652655),(1650,8818606641003596464298),(1651,73450582469827367951343766),(1652,837755298839748666),(1653,1860030631871332366),(1654,12322906976431257542726),(1655,12322906976431257542670),(1656,8966117537147685855366),(1657,968374537145409671),(1658,1026926830329102471),(1659,12986944725439192760337),(1660,8670987648018593210506),(1661,139104530301116),(1662,8966104026349072146571),(1663,106114684625056),(1664,1053911039865626654),(1665,67103352950441142543122578),(1666,9335147001363427688605),(1667,16376070311),(1668,8670969634721742692491),(1669,12987016787981905813536),(1670,16443531443),(1671,6789226075723257692294),(1672,1139516821147680944),(1673,914332989407846546),(1674,139104060137653),(1675,1139516821147615401),(1676,8228225256203448934566),(1677,12765628834750780792858),(1678,8191345281055680061597),(1679,1139544860908757149),(1680,1139511873076895912),(1681,1135026959375114270),(1682,1508732266602610702),(1683,827015886036822736235708145678),(1684,333508791041749035210866800737594751827997),(1685,869297544030929050),(1686,127557845917879),(1687,869295345141883040),(1688,1089987120784113843),(1689,134704335896755),(1690,9298212923638247186507),(1691,963853889651286094),(1692,1103483076057931942),(1693,9039854957905986379926),(1694,133606367969458),(1695,1139516820946280621),(1696,1071953480082833547),(1697,8929061902373466046630),(1698,15772401839),(1699,871568124268244830591187165214),(1700,869298643206905886),(1701,999917328870744248),(1702,15369683096),(1703,6936818041062713122950),(1704,9298158927726081425501),(1705,106115422724249),(1706,109412682375302),(1707,111230510447942460804562992),(1708,264948488215860256965866528782),(1709,100062068351030),(1710,1491031),(1711,119311374590104),(1712,119861331779735),(1713,18112759891526742782501747786997104674),(1714,138546787393617),(1715,85768417189916),(1716,869298094457921712),(1717,8781708650907428405452),(1718,1071985919300223194),(1719,130857656164570),(1720,999917324843663443),(1721,73146875086226835918618791),(1722,8191327264457475932294),(1723,309519165923789313519502458912),(1724,134152768118934),(1725,62127843434526),(1726,71939794188743396533059756),(1727,73146875104243433854083241),(1728,127556033904821),(1729,7584088145),(1730,16376070249),(1731,139100570443957),(1732,9298230999068712468650),(1733,71939498851661743459262606),(1734,8412584591307564245094),(1735,981870491076845706),(1736,37783211917454912755327005),(1737,846779546229465235),(1738,968375087236792473),(1739,15973703895),(1740,1139541010403442861),(1741,8965959894120512495790),(1742,8781496958631842013357),(1743,465521978879489530049099808910),(1744,124806650757288),(1745,8412557571359201657000),(1746,68915413320611904489603206),(1747,8412526040113757872262),(1748,869297544769167533),(1749,1135041812513841332),(1750,819684821075894287),(1751,869298094524981417),(1752,106115489980585),(1753,8043694750228364476572),(1754,76171366630314224668836040),(1755,1058449279075877039),(1756,1099011914909573335),(1757,8966117539351138852999),(1758,309519165923789306371401580573),(1759,1012654900665982928595003260938),(1760,1914091971019407408),(1761,85768416796702),(1762,8670969634171383144587),(1763,68915671624569631903293594),(1764,869291496448426136),(1765,1094478076094898346),(1766,106115154460822),(1767,4381309993554721494374273266606112),(1768,53328528785433),(1769,127556302331993),(1770,1094477526137757831),(1771,68915671629080378624761991),(1772,18777373889419200718953653516160606242),(1773,15638143144),(1774,564566551271195432012400099484),(1775,869298094524825752),(1776,101167351849095),(1777,9298262511619103187123),(1778,8781492450084345192587),(1779,8781501455634198216843),(1780,9298230999068712509610),(1781,62125695688734),(1782,968375087236792467),(1783,15200680128819680116784),(1784,310374574777248958692169823461098669621382),(1785,14362140702),(1786,76171255904794542201036980),(1787,968375087236694151),(1788,942110),(1789,1982494),(1790,124806986391724),(1791,76171366630310925731004551),(1792,1139513522210095258),(1793,1094495120404078731),(1794,73752444854723418277609624),(1795,819708464334110751),(1796,1026919682631098536),(1797,122609975640142),(1798,98967590600782),(1799,100060793004071),(1800,6789226069127194706055),(1801,981870484633411611),(1802,86446239585456102966550542),(1803,139104530268344),(1804,119853948862539),(1805,1139516821147631786),(1806,1139544861982597307),(1807,1089933785140699151),(1808,16241279031),(1809,98967590600800),(1810,85768014356507),(1811,6862891406993494630427),(1812,963872585039691799),(1813,100953939833753197487767566),(1814,2214846489),(1815,225322920576877649162462814222),(1816,1589797059895312398),(1817,98967590600806),(1818,1139516820946329760),(1819,56220658683517682506391584),(1820,24181431311148993462222862),(1821,264946673646399610962649014289),(1822,8966167083895043580058),(1823,279803768724178316658479456278),(1824,11806425149670160719904),(1825,15200626059232718217248),(1826,11806208974138932191257),(1827,83022188437600),(1828,777516413555760094553181634604),(1829,138554371309709),(1830,106115154460838),(1831,968367938397724810),(1832,23878056036510077672480790),(1833,10588994098295986184221),(1834,52780920610863),(1835,19647110815760756311769105),(1836,1876184),(1837,100953939423923432374001678),(1838,589316285113278448538756702378),(1839,101716369547342),(1840,1099011913835569335),(1841,1076485117055426698),(1842,12322888959833724805134),(1843,27808651491857247890653210),(1844,960679253586773158480243392546),(1845,15975317252734481530905),(1846,122408351372412926619615298),(1847,86441553765684210439553055),(1848,1630397080600928330),(1849,8781708649257690808459),(1850,123315045737123898500644930),(1851,111234162421339913628229664),(1852,13577312602189237706800),(1853,73146875104243433854066857),(1854,86444985328445285539766286),(1855,14362787926),(1856,1585388571379499040),(1857,20771215915288153484462596383238602758),(1858,7895909093815544946774),(1859,63142670713340669229180433065040420950),(1860,117570471193471488694116358),(1861,7895909072372517560347),(1862,13577312602188029632529),(1863,8966135553199758000274),(1864,100067437764742),(1865,7896075762190894997590),(1866,7896075754493575372886),(1867,106115020071065),(1868,15200626076827052007456),(1869,1418650926796947470),(1870,18136064199188363872485390),(1871,133605159870645),(1872,123314123386407213708361757),(1873,9335147005763823296690),(1874,16617195810009183558124995084640542726),(1875,12765583798204147130397),(1876,792376528217830102324822147098),(1877,309519165923766788923020664849),(1878,14020088509750865256508),(1879,1360184397399408654),(1880,1360184397399375886),(1881,963832448436019247),(1882,950361788171845811),(1883,19647258430253989441560593),(1884,1292559484488859662),(1885,8458366497383650357368226083987487),(1886,14967062615),(1887,8458542304514273450104985848602655),(1888,794830952076878642830650073119),(1889,104576031414278396255363103),(1890,193520556802080),(1891,963872037365186646),(1892,68915671624575129729958038),(1893,981870488190181403),(1894,869297544769151130),(1895,76169411027718040785748122),(1896,3793266213132243371059007497429006),(1897,130304678666394),(1898,1098999819476074648),(1899,19647258389713345988182033),(1900,1049439880529387670),(1901,1855602349998571552),(1902,76171255886775195822088342),(1903,76171108290309006323621975),(1904,16241180759),(1905,1982551),(1906,102816619585623),(1907,102816350470231),(1908,343041682427599556381616155141850742251567),(1909,8781708637711678005421),(1910,9298262516566905512115),(1911,702630266581557309),(1912,1099003667095683225),(1913,8412688191692991824041),(1914,702630267856855070),(1915,12214525982),(1916,128104380047494),(1918,1049448676689633430),(1919,70726071594096980478132238),(1920,64684320575451787437424774),(1921,10551893420373096783894),(1922,86441406191725022686732313),(1924,139102717911193),(1925,9335146994765821001900),(1927,6491118808599336832133614406869006),(1929,8782746403266620561577615816794126),(1930,15369650290),(1932,8633923006042299809964),(1933,71335294353921087464898728),(1934,67404698835508679593369687),(1936,23878683284360327426474001),(1937,9335079443522807079065),(1938,564556275254154755074738684050),(1939,76472786302358055684415634),(1940,139103590629532),(1941,3793266213132243371076600690114591),(1942,864753254150823951),(1943,74055672641001777280737450),(1945,1135026959375114256),(1946,279805884528888647386187292704),(1947,134702188167317),(1948,11843057419692470886414),(1949,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570094,get4 s2570094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec30e8c971bc5 0x3c747748d9509ca 0x9fc0c08017068e 0x27360f589cc84ff) (w 0x3ba61a38a0d1e4d 0x121c77dc95d0991 0xb7c193821b192e 0x1394073896d0376)) (q (w 0x9fc77485491b2a 0x5e00b8347141a 0x9fe38d8be7064d 0x315a599c3ef1665) (w 0x4d42544be78d12 0x63c70389d88953 0x5c39f8ef70e7e 0x7c46928e649dd3))) (q (q (w 0x3c1e15587e69def 0x133c084827f124d 0x62c1c4825c84ff 0x26f425688751dae) (w 0x18145a88873124e 0x116403f87d104fe 0x63c3b582a910c2 0x3ba41a3873f0302)) (q (w 0x5c434885f0fe6 0xe2c105833684ff 0xf0c1e28285070e 0x23f2786c6a90d9a) (w 0x30641bf8f118c12 0x290c5198347031e 0x3c765dd81889e2f 0x6025a8cb51124d)))) (q (q (q (w 0x12b45a84f179e2e 0x23bc22c825d0316 0x22c43bf881d113a 0x18141bb83790136) (w 0x290c1bcca331832 0xd1c0c781bb0a72 0x9fc78b81810a96 0x9fe00b873f1dd2)) (q (w 0x244c4968b611549 0x20dc1be83c30d8e 0x26f25a8c3470f6a 0xddc4fb809b1e46) (w 0x2d440428c190c0a 0x1ed25a8c3471416 0x328a5b0c8a30256 0x9fe00b873f04fe))) (q (q (w 0x63c1bf8e551831 0xddc68288e09947 0x6ec1548c190c0a 0x238c505818f0eee) (w 0x60445280851946 0x219c77483470e7e 0x9fc3ee801704fe 0x328e59c877684ff)) (q (w 0x63c3b6845913e5 0x60443c84b710fe 0x1f4c00b827f0e7e 0xec4539427f84fe) (w 0x17cc04d8f090446 0x145c28e832d10ea 0x395643280f315c6 0xa142648b330d51))))) (q (q (q (q (w 0xc9430e81eb1a66 0x21040738347064e 0x152425384e51caa 0x1dac43084590552) (w 0x2cce0dd8a33031e 0x395635386c71e1d 0x254c15486851226 0x28cc4238e0b0ee2)) (q (w 0xc4c18b8eb69dd3 0x212c46a837f1dae 0x244c72a885a9d6f 0x3adc7378c170d0a) (w 0x3c2a72ac4590552 0xec41118eb78e96 0x145c196809b0be6 0x349a196ce5915c6))) (q (q (w 0x215411486ef0566 0x38ec71786850d12 0x3c24196884b1cde 0x190415484591caa) (w 0x182c3bc42b381e6 0x3ba4159832d8ed2 0x13945198549094e 0x34cc10d8efa8567)) (q (w 0x36544b6861d064e 0xacc693c0e7068e 0xc9a159c18109ca 0xa141e281eb0656) (w 0x63c1598b329cab 0x9fc0dd80170302 0x32cc0738b208377 0x1a14353828503d6)))) (q (q (q (w 0x231c3bb8e6f0552 0x28cc0dd8867114a 0x152400b8181031e 0x342c43841bb84fe) (w 0xf0c13d83609643 0x1efa13dc6cd0d7a 0x1ab2599c7ad0c16 0xbbc2ee830d109e)) (q (w 0x56c05482a3054a 0x3a9c1e183c106be 0x19e4599837d0a3e 0x1b1c34089e9132e) (w 0x349c3e742ef9226 0x5c0dd84e5198e 0x146437f41bb84fe 0x2204387855307fe))) (q (q (w 0x105c22c89ef10ee 0x3cc3b684590896 0x1f4c43f84a7031e 0x1c442a4887d10f2) (w 0x4d434289130dde 0x1f4c25b887d12a2 0x9fc2a481bb10ba 0x5e0c780170302)) (q (w 0x30620ddc84f066d 0x9fe03d82a90346 0x381a19bc229050d 0x3b9476845dd8346) (w 0x50445081a3068e 0x228451985dd0302 0x1542599c1810a96 0x118c75086b109a2)))))) (q (q (q (q (q (w 0x97432881d708be 0x9761c3838b065e 0x1eb4786865518ad 0xcbe0d1884f0fde) (w 0x3b5c72b871104b9 0x2c5415480db1226 0x28cc3b887b5108e 0x228444787fd114e)) (q (w 0x97659981810346 0x196c2318211006d 0x36432480950126 0x1d408f81530242) (w 0x19541bb81890316 0xd1c786827f0cce 0x223c450830b01e6 0x60415488a70ffa))) (q (q (w 0x28cc3b887b50346 0xde0c08b3304ba 0x189c31584350e65 0x153460486208127) (w 0x4863a0811f899e 0xe84108c23b06e5 0x1c004814884bb 0xf044a281608717)) (q (w 0x3b4c11e85a488bf 0x127c4fd44638c82 0x3802268c1190222 0x37722a6c00f1b46) (w 0x8ec706465b8e96 0x1cce5ef88a91b8e 0x1ff60a281430ffd 0x99c0bd85170cf5)))) (q (q (q (w 0x249a33dc39f06e6 0x2312187c44d061e 0x22e43b988490cba 0x197604281a31122) (w 0x1972108c39f0421 0xdc0c080f30bba 0x19ee0a0867a8cbb 0x19762a58bd70cb9)) (q (w 0x3caa4fdc1f111f1 0x5041a38b339dca 0x39b25ebc1a30302 0x154c49381d707fe) (w 0x1c6c1c48207089a 0x9fc1c68da30de6 0x231433d84591e26 0x224445c88010ee6))) (q (q (w 0x3cac505808517ae 0x1940d181810282 0x5c32e8347141a 0xc3a032c0370a96) (w 0x1bcc38d852b0a4e 0x1edc22c810b15c6 0x224445c87731092 0x2140d180f30bba)) (q (w 0x42e03280370302 0x6fc36882a91e19 0x13420dfc6df0026 0x38c53e83270046) (w 0x62432a81be861f 0x6fe0d1811d028a 0x6021ffc38f04fd 0x6fc1a381a31666))))) (q (q (q (q (w 0x152c0c0808501e6 0xc3c506830b006e 0x5c032810b068e 0x2540aa8188837f) (w 0x1c6c33386550aa6 0xaa422c8f131e1a 0x1dcc18580850346 0x1edc40088b901e6)) (q (w 0xdc032810b037e 0x240a740378302 0x4d44204065800e 0xdc2ee873e8217) (w 0x60413f8770837f 0xdc459886106fe 0x462187c1bf068e 0xfb42088b070642))) (q (q (w 0x2f04310861d0bfa 0x18f2268c3471416 0x14ae1d8853d0b82 0x18844de821b1a85) (w 0x19763a58f248bbb 0x68c3b882a906f1 0xc3c2a588610a72 0xd1c01b873f0302)) (q (w 0x337c4f9430f837e 0xde60c080850346 0x343a33dc6090ef1 0xde418746d1839a) (w 0x1eba187c0370e7e 0xde643a876b07fe 0x1e04091852d1e39 0xde44f8827f0ec2)))) (q (q (q (w 0xd1c0d181811466 0x134c0ab855286f3 0x9fc786838712fe 0x1dac3d782a908b2) (w 0x1fcc42f886910c2 0x55e519830b0346 0x3cc0ab8a4316a1 0x152c1a381a30302)) (q (w 0x1cfc18781bf06f2 0x4f43994037806e 0x86c0118f370ffe 0x454506896d0c3a) (w 0xd1c19383250232 0x139400b8c9d01ce 0xc4c7284023806e 0x3ce44fc41578622))) (q (q (w 0x9fe0ab83c5037f 0x215a187c0850346 0x1d40dd82131e6a 0x3cc1bb8389071a) (w 0x21418787ef0346 0xc4c2c488568627 0x68c187884b0a3a 0xde62c488d08627)) (q (w 0x214a189c3130301 0x26f442c83878c06 0xcbc1d180750656 0x3cc187884b10b6) (w 0x21427285490346 0x1d60c085490626 0x602189c54911a1 0xdc01180750ece))))))) (q (q (q (q (q (q (w 0x46410d87488047 0x1d61a3832712da 0x5c272802301ce 0x7c3374023806e) (w 0x6241428133025e 0x25c43638913124a 0xacc3dc432f8786 0x152443281a306fa)) (q (w 0x382c0d1818106f2 0x3ba443043798a92 0x1d821c4c1a30302 0x68c3b582b306fa) (w 0xe360c0830f0552 0x4d473782b305dd 0xe240d1838d1082 0x60401b802306f2))) (q (q (w 0x265c3638ea88567 0x4d473786811226 0x60418782a90ed6 0xbac0dd42ef8346) (w 0x265c363835f0782 0xa8c15286811226 0x210419781351cde 0xbbc04287ef108a)) (q (w 0x129c0d180f30566 0xdc01183790712 0xec467d40238302 0x139403a41bb8b7a) (w 0x5c011807581ce 0xf6440f4023806e 0x182446d403787ae 0x8c45b80230567)))) (q (q (q (w 0xc3e4ec88b685df 0xdbc4e38a7d0395 0xde615988b6865f 0xe261ae8bf3050d) (w 0x10a42d585e50a25 0x1904193832318ca 0xffe6f1861c871b 0x325c30e8de31b29)) (q (w 0x236a269c4e5068e 0x19be47085898c06 0xbbc00b80751955 0x11643b140238046) (w 0x1f643e787e31dee 0x8c3e68a330fae 0x1433a813685df 0x342c42b4137814e))) (q (q (w 0x1cce3208c428ceb 0x6ce0d581b30ec1 0x1fa23a4ca330505 0x1f64302832f05be) (w 0x1b5240fc347141a 0x207a4ecc0e301be 0x8c17787d10046 0x16bc22b8b1285df)) (q (w 0x18742be85ef0fce 0x207e27287d712da 0x290e2be82010fcd 0x11b627a846d09e5) (w 0x187408a8f371b29 0x39c272834709a6 0x14ac66244d38fa2 0xc9c79b821909a2))))) (q (q (q (q (w 0x187408a8d950232 0x39c27283471e12 0x8c1778cc909a6 0x8c3e68f07002e) (w 0x28cc22c8ef685df 0x16bc45744d18ec6 0x1cdc60444d3915a 0x26c64d888c48a57)) (q (w 0x3c00580110dbd 0x2c4e0118cc895c7 0xddc3f3895915e9 0x1f5c1778b13068e) (w 0x22f2177c0230f9a 0x18f23e6ca051dc2 0x4436d4a058a72 0x1ed257ac00f0016))) (q (q (w 0x14744674b138356 0x9c40bb4b339206 0x13443f14271876a 0x18c42dd8ef089a3) (w 0x9946be4b519416 0x25925ebc6410b4a 0x2fce2f385e9017a 0x30262f38eb50bd1)) (q (w 0x26f45a8855f17ad 0x8c3f14c1989ca 0xbbc1ac873f0c12 0xbbc03a8cc885df) (w 0x18f2177c023002e 0x19045eb85a3087a 0x325e13985a49887 0x8e01182ef0fb9)))) (q (q (q (w 0xbbe3208c43165d 0x326a621cac91de5 0x17dc30d4cc78046 0x21ec2a4887c9a1f) (w 0x377622b88889a4f 0x1d4700c60910f5 0x8c4428cc7002e 0x8e3018884802f)) (q (w 0x18f203ac5e10c35 0x19042d18bd709f6 0x2c6e1168b1a998f 0x2a6a72bc51f0f61) (w 0x1cac5684a9b8a3e 0x331c177472b845a 0x39b64cd862685df 0x884750c2631c11))) (q (q (w 0xe1e30383869d4f 0x38861c38e2110b1 0x3aa63eb8e650fc5 0x3c62768c549116d) (w 0x30045f081e30602 0x139e5e5861b09ce 0x65c769c1230311 0x65c5f3870a9dc3)) (q (w 0xd3c7114ee59536 0x10640928b429dd3 0x3bce0ef85849de3 0x17cc70b84e91812) (w 0x3a3a274c353137a 0x3b8277dc74b0022 0x22b43f287c1010a 0x65c70a4ee190de)))))) (q (q (q (q (q (w 0x228c3ed87b9010a 0x15742744f0790ca 0x3682274ce21002e 0x1322785c3ab074e) (w 0x262462b4f0d88fe 0x6843b04f0f8a3e 0xe9c66d4f13832e 0xe645e34f1783c6)) (q (w 0x344441c8e209e33 0x1f62274c4e9002e 0x1a244f081891d52 0x1f9a78ec71b0e22) (w 0xa140c48deb9bd6 0x13a278fc9ab0d12 0x3c1a274c01706a6 0x6843b44f2398ae))) (q (q (w 0x3c964d4860d1c0e 0x25544038ebb0d49 0x1d2c0078cc51466 0x101441180110016) (w 0x15244b6822114e6 0x38840c08e97195e 0x9ac1508a0b09d2 0xd4c1e883771786)) (q (w 0x77c5b24ebb802e 0x2f0c1358ebb076e 0x13a400b835307a2 0x21844aa88ac9d77) (w 0x21c411688fe9e4f 0x68418b87689e57 0x1a241428189031a 0x250c3be418d9356)))) (q (q (q (w 0x3cc63b5877b0f02 0x26a673f8e071351 0x3ce643a89510fd5 0x207c7878e150f5d) (w 0x1a247708f071e72 0x152450885530e36 0x28cc66f83531352 0x5c75d818f036a)) (q (w 0x200a40fc4e90302 0x312275dc65b0a92 0x141c1ba4f3d8726 0x3684704874b0bda) (w 0xc5c70388489e7f 0x26ac34482850316 0x2f2c26785550e36 0x88466f8a331e26))) (q (q (w 0xa8479e854b1e7e 0xe546a98a0b1786 0x21261a983d10e0a 0x15244b682210cb5) (w 0x354c1e883951092 0x2f0c79e83531416 0x207c7108181002e 0x2fac15687809093)) (q (w 0x32744da893f0c56 0x154c2f7857d0e26 0x152c508868712da 0x3aaa703c35319be) (w 0x1edc3b988bf0a5a 0x381c2a489b11182 0x337c1a983cf06ee 0x8844b68cae9c0f))))) (q (q (q (q (w 0x292a755c353057e 0x1f6445f818d0e82 0x1faa79fc9b11182 0x283c3eb87e51486) (w 0x154c38d8715031a 0x3cfc2a4896d1422 0xa847558ecd023a 0x337c51983531c0e)) (q (w 0x21240c781b50202 0x5c32084e9103e 0xeac774418d8302 0x13a61e983d514ca) (w 0x14240fc3a71891 0x7bc03482c5083a 0x95c1c082cd054e 0xd841b18283050e))) (q (q (w 0x1a0434289970d4e 0x1f7451981230312 0x63c0da87bb0eee 0x229444a880911ae) (w 0x88470b4051845a 0x219c02884e9069e 0xeac369406991ba 0x13a440f80691c46)) (q (w 0x1a646e886700a2 0x1ddc6c1807f1285 0x2f0c15081ef914a 0x14446f806911c6) (w 0x38840c0801710ce 0x1460c6884d11ba 0x1c9c3068ed11421 0xf446c1890b06ee)))) (q (q (q (w 0x3c64471834f15ae 0xe545e34069802e 0x3cf446f80691c46 0x63442688dd002e) (w 0x3bdc46d405180a2 0x3bc44638549116e 0x229446f8d831216 0x1eec0c7884d11ba)) (q (w 0x6343ee8777036a 0x60400b80511466 0x197409187bc80a3 0xb0c19280df198a) (w 0x3312034c36106ba 0x1aec3538283010a 0x1014539822d00d2 0xddc40f8ad91c1a))) (q (q (w 0xf5415083d10756 0x385c6a14069867e 0x1a40c6c221042a 0x1a619f83d5103e) (w 0x3652153c0110cb9 0x144a162c0e71726 0x20dc6588c9f082a 0x17cc3198d33023a)) (q (w 0x1c446838f1d13c2 0x15542a58325064e 0x177426784e50212 0xe9c0c78a0b054e) (w 0x1a45198cdf0756 0x5c19f8ad90302 0x17cc6bf42cd80a2 0x10766028cdb057e)))))))) (q (q (q (q (q (q (q (w 0x33ec28b89cd1a85 0x60420e826f0c7a 0xb341e78c050542 0x1a40c78a3319be) (w 0x6040288017067e 0xb36740863c80d3 0x1f04770852d1775 0x3c4c6e1441d9206)) (q (w 0x1f041c2841c89d3 0x1f4220ec86f1206 0x292a32ec861010a 0x1b4e41b8cb108ae) (w 0x1f9445f81a113e5 0x250c3f3481f915a 0x24aa424c7d10fd6 0x2f2c26788490342))) (q (q (w 0x39c5198f31103e 0x88410a8327019e 0x6d41ea8b650542 0x207e66f833f0302) (w 0x1a044cb822d0711 0x218a1c4c6850d4e 0x62c1c4886113e6 0x31fa4e6c0cf01ce)) (q (w 0x320c4384a43845a 0xc9c16181eb1486 0x337c6f589cd064a 0x37bc4384a659466) (w 0xa14521892510ea 0xc9419382c303d6 0x337c5328849139a 0x328443849cd9466)))) (q (q (q (w 0x1a9c2be89551e4e 0x62c3428bcb141e 0x3cc41e880cf0212 0xddc1e782a11092) (w 0x13a420e8a33139a 0x5c028833f103e 0x29960c0806919be 0x62436981530f8d)) (q (w 0x199c32a8737012a 0x7ac14286a9124a 0x3cc44248a65064e 0x27341bb83cf0542) (w 0x207c51984e9083a 0xcfc0c0806919be 0x37c2034c01700a2 0x38c632814504ba))) (q (q (w 0x28341cc832f137e 0x39c2a58153867e 0x107668587e684bb 0x2d1c0c485170fae) (w 0x9bc32a897f023a 0xa146d186a91d9a 0xc9419381eb042a 0xa840c78a3304ba)) (q (w 0xe6468889bf07a2 0x5c028833f0302 0x14b471f425d80d2 0x230446287b71142) (w 0x23da369c0cf01ce 0x2736480881f8c06 0x29964608549127d 0x180c6ac85491199))))) (q (q (q (q (w 0xab43bf87610ee6 0xb7c4e684e914ca 0xab43b84a65864a 0x28cc5328b93915e) (w 0x230474388c494cb 0x25fc2a98a110a92 0xa1435286a9136a 0xb7c0f589cd14ca)) (q (w 0x1c143698325064e 0x19041ea83cf0202 0x2b5c2748a3319be 0x2e942734a65867e) (w 0xe5415f8221042a 0x1a412e8a65067e 0x139e00b818100a2 0x1b4e07386d30fb1))) (q (q (w 0x154c0c48ef50fd5 0x3b3432a897f023a 0x85414282bf0d52 0x404369832703d6) (w 0x299415084e707a2 0x97466f8a3309d2 0x604320806915ae 0x1a600b8051067e)) (q (w 0x1a9c1bb8bff12a9 0x2ce212ec6850712 0x6d43dd87dd0246 0x28cc1c484e7831e) (w 0xf541e783770eee 0xd821c4c8a5067e 0xf444cb812306ee 0x2b6427386a50f76)))) (q (q (q (w 0x1f74471825d12aa 0xa843bb81ef00fe 0xcfc433822d0712 0x229446f88dd002e) (w 0x7be034818100a2 0x242c39385491421 0x4041bb88b71b06 0x34441ea83cf11c6)) (q (w 0xe2600b8ad70c82 0x2d9410a8ee70645 0x2d1a369c017067e 0x388c766826f09fa) (w 0x4040a98327042a 0x231c2a488b70da6 0x1ddc60281931de2 0x2b5c3dd87dd0712))) (q (q (w 0x229446e88df03de 0x1904028833f00d2 0x15b45eb4051802e 0x1eb477b87be80d3) (w 0xa844b68a331cfe 0x1f3a0a9c3d50442 0x133c5e541ef89a2 0xe2648987110aaa)) (q (w 0x39fc1c48ed303dd 0xa840a9896d1466 0x88456c84e919be 0xe2458a415387aa) (w 0x3c3c43285491cfe 0x54c42087af0fa2 0x28cc56c84e919be 0x22c20a9c3d50442)))))) (q (q (q (q (q (w 0x54c42386071c2e 0x6041ea8b650442 0x32541424153802e 0x62434286a703df) (w 0x1fc3ee81230326 0x213443387bb0eee 0xa8456c8153114a 0x54e00b818107aa)) (q (w 0x2f5c6c4856d1c11 0x38fa1c4c6411b42 0x134606d852d032e 0x1a1a369cf251cfd) (w 0x25b2532c3d10612 0x29941c48ad98442 0xf4413580510da6 0x54e0a9801707aa))) (q (q (w 0x32aa369c1971549 0xab4650415382a6 0x2f1e0c789a894cb 0x3c8c3d74bd782a6) (w 0x30645eb4bff9c2a 0x2f5e00b83cf00a2 0x154c28b8d57128d 0x1a144898a0f0e22)) (q (w 0x2f1c2a48cc917fe 0x60451981b5031e 0x5c1e582a119be 0x2ffa5e3c15317ae) (w 0x154c664871b0d12 0x28cc4d485491422 0x48c20a8b429353 0x2f1c66f89a897af)))) (q (q (q (w 0x6040a981b5031e 0x242c0f749a9802e 0x139c34286a711be 0x229442688670eee) (w 0x6040a98a331352 0x2f5c0094153802e 0x3c57185ab0db6 0x15b4704800b0022)) (q (w 0x38346628da11afa 0x28c20f7c64114e6 0x1dc24d4c639087a 0xd4c0a94a318342) (w 0x35b432d4153802e 0x38225e3cda10c82 0x368432087331ada 0x23b426887bc97af))) (q (q (w 0x36242a48e091006 0x36847118823178e 0xe543828c291c1a 0x134632083990726) (w 0x8f430785091b65 0x13441e782bf1746 0x604028864115ae 0x3272268c153002e)) (q (w 0x13423deccdf13ce 0x2f82268c01706a6 0x12941f780cd1e1a 0x139411281170f7a) (w 0x13a40ef868712da 0x1c6c344818b019e 0x2b5c66f84e90aa6 0x32ac1cc8a33069e))))) (q (q (q (q (w 0xd3c56b854b1422 0x1c141cc818109a2 0xdd23dec153002e 0xa0c1148d890bc2) (w 0x1c6c78e89ab023a 0x186c2678c010aaa 0x190415082211796 0x337c51981dd03be)) (q (w 0x279e1a78ad709d2 0xa1408781eb044d 0x1c6c2be89ab1796 0x14b4156855317d6) (w 0x1edc46288a10ee6 0x279c1ea81011182 0x13a466f8a330c82 0xe64087c34f15ae))) (q (q (w 0x1443de8549061e 0x5c26881530302 0x1ef64b6854a861f 0x133c1148e310aa9) (w 0x63c70b8bcb17b2 0x279e1e782a107a2 0x13f42848f2f0c75 0x19045cb8bd906de)) (q (w 0x28cc66f89e689fb 0x15240ef810f0302 0xc3c1e782210f7a 0x6040a984d1069e) (w 0x1a12087c01700a2 0x40458484fd05e6 0x43c42687dd116e 0xa8411087bd0a92)))) (q (q (q (w 0x28cc18783d1079e 0x54c26881df069e 0x161c00b86410302 0x1a43a5410f80a2) (w 0x64c3dd40699b42 0x331c2b682a682a7 0x2c1a179c3a71e16 0xbcc1c4830f85fa)) (q (w 0x144087833f0a96 0x1a2268c26b002e 0x9ac2688d9505fa 0x5c087833f00a2) (w 0xbce1d582f280d3 0x351a268c33f061d 0x1fac3f3844b13c6 0x72227eccdf0fae))) (q (q (w 0xc941918a7d01be 0xc9c7088c648f7b 0x1dac091876093cf 0x2182584ccb1055a) (w 0x1bcc4cb844b06be 0x28cc0c48f1f0d02 0x2c24692844a97b3 0x279c0f58bd9106e)) (q (w 0x105427e87bd0586 0x9cc1328a131606 0x190466f84d10712 0x28cc0da818f06ee) (w 0xbcc0c0806907aa 0x144087833f0a96 0x20da179c379002e 0x154c5ec871119d6))))))) (q (q (q (q (q (q (w 0x6d40c78cdf09fa 0x27f45a143899466 0x22943ee88df0eee 0xeac20a8a110712) (w 0xbf40f581ef1426 0x39c6ca83270586 0x63c0da82f30a92 0x19041bb806907aa)) (q (w 0x1440878181067e 0x1cf43e84069802e 0x3ce42a98d671e46 0x265c32a897f1e0e) (w 0x7be51986a50d52 0xbce45980190f69 0x7be51981ef0509 0x1eec1c287351c29))) (q (q (w 0x219c3ee89fd11c6 0x7be5198a1103de 0x9bc30789a90c79 0xb0c0f581ef057e) (w 0x152c0738d95064e 0x2a5c02881810c82 0xf3c15083d1031e 0x5c087833f00d2)) (q (w 0xe26745886283df 0xbce44788a705e5 0x1554225811f115d 0x28cc0c78cdf0aa6) (w 0x1dda268c97f0de2 0x1344452886709ce 0x1aa449286550e6e 0x1ef44f381eb050a)))) (q (q (q (w 0x9bc3078b03082a 0x28cc0f782bf04c6 0xf4454b83cf0542 0x144320818100d2) (w 0x1a600b810f067e 0x15b42d28365160d 0xe4c1ca82a71b42 0x36cc30741ef8c82)) (q (w 0x36541698bc7047a 0x1b52268c6410a96 0x7ac3fe86b51ca2 0x29f41b889c7019e) (w 0x402273c3250646 0x19046d18803137e 0x1424307410185a6 0x365c27381011746))) (q (q (w 0xf3c0c782a109a2 0x283456b81ef07a2 0xcfc028864100d2 0x1dd2034c017021e) (w 0x25b2080c7611e1e 0x39c19381ef8436 0x43c034833f0a96 0x19ec3b944d1802e)) (q (w 0x13f665684e78342 0x133c08d81670719 0x154c2aa82290a2e 0x244c35387110506) (w 0x32b427e818b0d0a 0x350c067837919be 0xa8410f8215064e 0x77c19f81b507aa))))) (q (q (q (q (w 0xe362a48a3315aa 0x177227ec42903b1 0x14260ef83270212 0x1f6414289851d51) (w 0x169a39aca331bd6 0x2e4c225841516a2 0x1bcc35382870452 0x2c240c48f1f0d0a)) (q (w 0x337c39a8a330c82 0xe247328a068e7b 0x19543788189106e 0x1cd439e82850d52) (w 0x28cc66f850903d6 0x77c0ee83b70a92 0xfcc46d4509831e 0x1eec6c1812313de))) (q (q (w 0x1f7446f8777116e 0x63c28488a510ce 0xe342a4833f07aa 0x144087818109a2) (w 0xedc0c68069002e 0xcfc02884d1071a 0x60403481dd03be 0x2f2a1c6c017021e)) (q (w 0x88410a83270212 0xe34268c3d1079e 0x5c0878069067e 0xf3c1b28d88871b) (w 0xb7c10a855f1a22 0x19040738d95064e 0x19a284c33f03ba 0x5141238b031c96)))) (q (q (q (w 0x13f40ee839903b2 0xcfc50685090a96 0x22c1c684d115aa 0x144087833f00d2) (w 0xe9c1534017802e 0x271c0a440518756 0x424193406986e2 0xe3676a863a821f)) (q (w 0x14263d081b11111 0x1bc60d1819d0f1d 0x1cd60d181b10f09 0x1cf63c5860b0f39) (w 0x18ec13983af1995 0x201a1d7c5f315fa 0x1ef6008800f0016 0x26a60d0819d0ebd))) (q (q (w 0x1443e688391b91 0x279e1a08ddf0682 0x2b560ce81970f05 0x2b543c281a70f4d) (w 0x2bd64768af49607 0x3c1454fc457153d 0x115c0918aa096a3 0x1e843c9878d010a)) (q (w 0x3c742aa4bc78f06 0x279a5ecc08508ae 0x279e13c80171a9a 0x1a2478384191dc1) (w 0x115c62285550e36 0xd046ef493f927e 0x22ac30188b097c3 0x2ffc042893e97ff)))))) (q (q (q (q (q (w 0x385c3188d0d05de 0xc94193821b1a0e 0x1442ee84cf097a 0xd045f08399074e) (w 0x5c4f385491e52 0x5c6ef42ef84f2 0x12f43a7854a927f 0x160c55f83270b5a)) (q (w 0x1fa470b857d0436 0x155438a8603141e 0x1f9c26787e308ae 0x1c141d380510bba) (w 0x1f843eb8341127e 0x5c581827905de 0x232c3de405184f2 0x17760b2863c85df))) (q (q (w 0x26fc153826f1d9a 0x1ef61d683cf07a2 0x26ac3448e7d0509 0x9bc66f82cc927f) (w 0x9e415f42cd875a 0xeb41e7871b059a 0x337c579855493cf 0x24fc38d89e70442)) (q (w 0xd041e782a11466 0x5c4d48051075a 0x27844ab49e784f2 0xb3438d87111356) (w 0x190415387bd04de 0xeb41e782a10fc2 0xc9c25e8620859b 0x14e451f8ae68f7b)))) (q (q (q (w 0x8843de854b15e6 0xa843f382cd042a 0x30141d68763079e 0x1441d68341079e) (w 0x1e146e889e704f2 0x14613c801713ce 0xb3634486691799 0x106442e8ba1110d)) (q (w 0x4742a4887d12a2 0x3c140c4844b10f6 0x1c6c388868913c2 0x1ef6011888a8cd3) (w 0x19a42a98517075e 0x1bc43c78ccb1bba 0x21ea1d7c279002e 0x254442e46698a92))) (q (q (w 0xd1419d83ae93cf 0x1443e984b710f2 0x2f7c4f3887c875f 0x62443d811d0a92) (w 0x37742aa49e79e0a 0x21744b9893c947f 0x21f40f58951050e 0x33c08e8549064e)) (q (w 0x3c140c5818910f6 0x21e249ec9ab0d12 0x5c3e986f1147e 0x133c4de87bc947f) (w 0xebc49e871b147e 0x12dc3c788790c46 0x5c02887d30de2 0x135433443af84f2))))) (q (q (q (q (w 0x349a334c55510fa 0x20b249ecf0518ae 0x3c3c3344a3f8676 0x24f448987111bba) (w 0x12dc37883af0f62 0x1443e988790f1e 0x386a028c279002e 0x382c45043af9c12)) (q (w 0x152474288c48cd3 0x14b4459493d9422 0x37443c24ba18f6a 0xafa4d4c9a9179b) (w 0x24fc4ab8be184de 0xa8432082791466 0x1c444f0871b1356 0x154428e8d649803))) (q (q (w 0x24fc0904c198aaa 0x154c28e8d23120e 0xa845198c1919be 0x3006600812189da) (w 0x30663ec85490fb5 0x11647544c29927e 0x30a449f87630fae 0x1c444f082a11466)) (q (w 0x15243b94c498e36 0x31fe33484590eea 0x154c08f83131181 0x30a463f87410aaa) (w 0x155208fca330542 0x337c4ee431399be 0xc4c26a8af30afa 0x9e400b893f0e82)))) (q (q (q (w 0x135467b49dd8542 0x27743c287630fae 0x9e400b8a33023e 0xf440c78c011892) (w 0x1f0a4eec341079e 0x2b9a579c9070a5a 0x1d8c3f389570b5a 0x190413c8a33127e)) (q (w 0x1c444f089579356 0x8846e983130e36 0xf441e7818f0542 0x47a4eec9dd067a) (w 0xafc76681411d7a 0x277413c8017036e 0xf3c09083cf07a2 0x1e9426a88c4823f))) (q (q (w 0x47e1a0811e8243 0x5047668bdf054d 0x129c49f854b0fc2 0x5c51981b71852) (w 0x37dc0e6493f84f2 0xa1416e813d03d6 0x152c15f89c11d9a 0x28cc0db893f09da)) (q (w 0xf444d58279002e 0x19a249fc3cf0542 0x61c042879301ae 0xd0449f46698312) (w 0x47e4ee811f0e36 0x8541108ba51be9 0x77c19e83cf127f 0x5c4d489dd023e))))))))) (q (q (q (q (q (q (q (q (w 0x5c576411f84f2 0x47c13583a904f2 0x9e4505830f054e 0x3bfa187c341023e) (w 0x38a420a84fd1486 0x233a4eec5490a26 0x2ef4114822d087e 0x27742a5886506ba)) (q (w 0x34cc2f082e102de 0x34b430d8df519fe 0x86c0fd82150586 0x33c193832503d6) (w 0x1904334818b023a 0x77c1bb8279002e 0x28cc1cb833d03c2 0x19a46f589568cd3))) (q (q (w 0x1c44344865713c2 0xe5c19e83130e36 0x34da189c30f023e 0x19a62a48513172a) (w 0x228c3ba8a6511a1 0x5c50786ef0cd2 0x1f62334ccdf04f2 0x1e143ed84d50a92)) (q (w 0x34cc33486850316 0xc8c0b78163019e 0x88410d8cff064e 0x133c58e8d2d0afa) (w 0xcf413c80170626 0xc3c519811f072e 0x186c25e8ed88627 0x3ce2334c33d163a)))) (q (q (q (w 0x1c4c34489b51d5a 0xab44d049578e36 0x21d4459890711fa 0x154c28e8d231e66) (w 0x19a42f7895719be 0x28cc18984ed0a96 0x47c1cb830f06ee 0xcf40ef893e8627)) (q (w 0xd601a80fc8cd3 0x9e400b86691b91 0x7740ef8313076e 0x5c4d4811f061e) (w 0x182446640fd84f2 0x3c44462411f916a 0xc4e26a879c861f 0x24fe3c981a70f69))) (q (q (w 0x255e3d081a70f85 0x18b24eec8c31a85 0x2222521c8b309a6 0x8cc532c87916a2) (w 0x1f4c378878f0a92 0x21e2119c279002e 0x154438d86891cde 0x2234119887d0a3a)) (q (w 0x5c3e986f110ba 0x342c444423384f2 0x39bc489871116a3 0x152443e88790a3a) (w 0x1e3c11984d510f6 0x1f4c378888d10ba 0x14407e8279002e 0x1ec40a08bde8467))))) (q (q (q (q (w 0x300628e852d10fa 0x21e426a8a7f1e09 0x1bc43c7854910f6 0x29fe13c80170fa6) (w 0x279e4f38c570f61 0x1c442a884cf17b9 0x21e425b89e71226 0xb46008a7f10fa)) (q (w 0x1f4c378878f111a 0x9e400b805101fa 0x3b7c133817a805b 0xe7c0a0887b06e6) (w 0x14b443e87b10a92 0x223432085170a3a 0x180c10481f693cf 0x8a44458283050e))) (q (q (w 0xdc41b9869905be 0x4740998649073e 0x62404f80d30f62 0x26ac344818b18ae) (w 0x1fdc18585510e36 0x1bc44f3887d10ee 0x3f413c80170f1e 0x1144225464980a2)) (q (w 0x4cc3278a8d0dba 0x62c0c4809f01a6 0x1c6c388868913c2 0x192426b84d916a2) (w 0x29fc43e8879096e 0x1bc40168ccb13ce 0x9e400b878f0fa6 0x3f444088770fee)))) (q (q (q (w 0x32a016c23300a2 0x128e0ba817b0946 0x1e3c3e984d514c9 0x3f43e986498de2) (w 0x220613c801700a2 0x33c19282df0f79 0x154438d86890316 0x1ef6446887d0a3a)) (q (w 0xc9c44480cf1c7d 0x1ef42678b010436 0x21e425b851d068a 0x220443d854910fa) (w 0x3f444687d30de2 0xb413c801700a2 0x282c3a5402d8466 0xea41d282ee80a3))) (q (q (w 0x28cc66f892a81fb 0x1ef606b819d0467 0x1ef2440c74b13b5 0x160c27547bd89aa) (w 0x385c4de8c2d1257 0x29961a0883493cf 0x2e0c54485a10ec9 0x3bc00687550166)) (q (w 0xb7c6ea8643064a 0x9bc50281b68ecb 0x29a2502c3d1079e 0x2cc28a4a7f804e) (w 0x7ec077875516a3 0x2f7619e8b0d064a 0x17b40fd848101dd 0x300619e8b0d064a)))))) (q (q (q (q (q (w 0x17842f28ed50a19 0xb343794c298b3e 0x312620a8c450896 0x98c1378c290b52) (w 0x3a4c1e787730542 0x6404284570f6e 0x22e443188a11182 0x200c46288011122)) (q (w 0x2006161819d01e6 0x14542868165036d 0x76c0758b229173 0x1d2c53688b90852) (w 0xb84400847b13fe 0x1ef43218b0705ae 0x9e41dd802d01e6 0x13340188c6a9003))) (q (q (w 0x9e455a48b9864e 0x2c8e1dd802d14db 0x62c0c38085106d 0xd044008b229853) (w 0x30042cf8bdc9003 0x2c74495861a9647 0x24ae19e84791a66 0x47428b8f1d0aa5)) (q (w 0x24ac62485150a1a 0xeec0168773055a 0x115c042819d01e6 0x9e459187bd1142) (w 0x190c07988011182 0x24ae1dd802d0f7a 0x24ac45f8eb31285 0x2284460808508ae)))) (q (q (q (w 0x24ae3de88c510c6 0xfec4898edb1245 0x47428b8d4b030e 0x3a427e8a490a1a) (w 0x11ec45c80cf01d6 0xb453684fd867a 0x674400892b0776 0x119415689429003)) (q (w 0x1c44413492b80f6 0x228428e8e6f1226 0x209e45a88c510c6 0x29b630d84e10b09) (w 0x8ca591c341163a 0x33c6968bdd899e 0x34cc6a588b90b0a 0x9e41a08b071646))) (q (q (w 0xf3a600c3bb005a 0x8fc2d4827304de 0x31fe28e8e3e9893 0x1ef44008c01104d) (w 0x3ce446a4c01833a 0x2c345ee89b69907 0x3256067833d03ba 0x331e6998d611639)) (q (w 0x352c1fd8bdd0985 0x33c0758c95198e 0x2f7619e83bb005a 0x22e410d8d330c35) (w 0x2f7464ac325064e 0x300419e83bb005a 0x20043de819d104e 0x21d409a88d49003))))) (q (q (q (q (w 0x1dd409a876a904f 0x2f760c5818700f6 0x16843448b6914d5 0x12e42a88a890e36) (w 0x34b432180cf099e 0xf3c10d83971422 0x20d46cd876509fa 0xb7c1a08325174a)) (q (w 0x3a407581ce89fb 0x1d9423d8d609803 0xc942ae8d2d1512 0x299419e8b0d0436) (w 0x200427ec2df09fa 0x3cc1dd802d04f2 0xe946b44765833a 0x78c5b282bf036e))) (q (q (w 0x299613c8b069003 0x9e44004b0d8682 0x2c3405a82e90682 0x1a5a400c76501e6) (w 0x282c61d46978752 0xc9461dc327161b 0x11643bf4cc78682 0x70c1794ceb9162)) (q (w 0xa1414080850cba 0x33de0428c4485e7 0x349643a822d1205 0x20063b28801198d) (w 0x77c6a181e10939 0x2006400833d0eca 0xe5c4d58eb1079d 0x2d942aa81b70e36)))) (q (q (q (w 0x331e13c8a3319be 0x674693c0cf0465 0x282c76e8b069a8f 0x9e43b28d578682) (w 0x103c5e24d599a8e 0xb4c6fa858507c6 0x23e25e2c341160e 0x35b64828d678c06)) (q (w 0x33fc6bfc397036d 0x20046ac8669176a 0x31fc4604d5981e6 0x31fe4628d37116a) (w 0x20043b282791789 0x133c5628c7e9a6f 0xd9c24c80cf0a1e 0x18041938e4d0c66))) (q (q (w 0x34b430e849d079e 0x133c1dd802d0cd2 0x34dc19e81e103be 0x3cc3b288011ab2) (w 0x22e2300c7bd033a 0x2c6d2476588f6 0xeac5024801801e 0x2ff65fe8cda940b)) (q (w 0x17cc4de8d610bcd 0x3c741d6838898ff 0x115c10a8555079e 0x23044508803010a) (w 0xeec0168a050eca 0x1d9619282d7064e 0x228445a813517b1 0x2b4a502c8c110c6))))))) (q (q (q (q (q (q (w 0x34cc6834ad38756 0x3cc3b28a051172 0xeec01687bd033a 0x351c19283270c02) (w 0x1ef62f98d068ecb 0x26f23b2c3410ec9 0xf3a502c341099e 0x2f661918b07042a)) (q (w 0x1d963008a050ec9 0x2c1c591830105d1 0x349c64a88b90eaa 0xd041dd802d04f2) (w 0x2417447558f9a 0x350c10d8a03160e 0x2816696861d0bfe 0x9e43aa84cf0682))) (q (q (w 0x1d563b28601033a 0x331a3b2cce910c9 0x349c19381eb042a 0xe641a08bb51647) (w 0x2c8e5918d10992b 0x6dc5ea81651745 0x34b41108b071b46 0x26fc1a08bb5167a)) (q (w 0x8546d14ba38732 0x26fc6888325064e 0x2e8c2e54cc78732 0x9e464a84cf0c86) (w 0x67407983bb005a 0x1132300c6010eaa 0x37ac51985d30ae6 0x115c3f187e70fae)))) (q (q (q (w 0x283c30087d70fce 0x1d56388871513c2 0x1f5c3f384570aaa 0x18040798bcd0c02) (w 0x1f9c3aa8d0a9747 0x1fa23aac6010fae 0x1f8c562860308f6 0x1f6469687551a46)) (q (w 0xb45d184cf09aa 0x3cc5e686010776 0x38941af47558c02 0x1d3c32b87db1747) (w 0x2f942aa85ad0e36 0x1f5c3e887e108ae 0x39341bb83ad0586 0x3614267840f176a))) (q (q (w 0x385c4de88390f7a 0xd043f38bcd0be6 0x325630187e8979b 0x180407987e3179a) (w 0x2cc60a47558eaa 0x1c141b8836f064a 0x2f366fd82df1baa 0x18061a086010eaa)) (q (w 0x1d5600881c91c99 0xea4007874b0016 0xab44e54c159d2e 0x21922a2c07b0a8a) (w 0x33a63d789cb824a 0x30565058c15152d 0x349e60283091769 0x34de462892b10c5))))) (q (q (q (q (w 0x1e843cf892b0ebd 0x23026a3c78d0f4a 0x34de45f87731a6e 0x6842a2857517d9) (w 0x15e42264d59855a 0x1cdc4d589e1050a 0xab46508d858e82 0x34b42be87931b4b)) (q (w 0x1e842328d59099e 0x18043af879d00f6 0x33c27382329ab3 0x854110832712da) (w 0x139e0da8c151786 0xb0c0f58b0905e5 0x1a2419283270312 0x8cc38d80cf1356))) (q (q (w 0x28cc27384e90aaa 0x8845e1423399be 0x154a179c1b5182a 0x244c03187111aa2) (w 0x38c6328c291892 0x3cdc2088117019e 0x1d2c2c28d331a1a 0x187466f8a0b160e)) (q (w 0x34b417984e917ea 0xeec0168233099e 0x2ed2273cd5904f2 0x139c0ee8221076e) (w 0x133c6968bf505e6 0x350a119cd590466 0x2c72273ca0b093a 0x349c6ab8b650212)))) (q (q (q (w 0x356411984e703be 0x39c45c423384f2 0x11dc10c82c49613 0x86607384c7064e) (w 0x30a65838d731a85 0x312630082331a8d 0x23f447b892b0ef1 0x34da495c8f910da)) (q (w 0xc9c0738d378c12 0x6d41ea82151256 0x24ae6248233182a 0x225c47280190f7d) (w 0x305643688fd1022 0x2c246a3cd330c39 0x34dc584cb0709ca 0x312411983bb005a))) (q (q (w 0x9e458382c3182a 0x34b2119c92b09d2 0xedc2684c158212 0x312411981df03ba) (w 0x25b46f942339256 0x1f8c300878505e6 0x86458442f38466 0xbcc3f18df309ca)) (q (w 0x1e141dd802d04f2 0x1f8c64a82330c02 0x341210cc3410466 0x8641d68b770f36) (w 0x14ac69642338c02 0x151414284cf124a 0x119403d8d4303d6 0xa843af8c050466)))))) (q (q (q (q (q (w 0x9e41e883cf031e 0xeb45bb87a10f0a 0x8ce1a086010432 0x8644de84cf178d) (w 0x8cc300878515aa 0xbce301879c8467 0xd0430082330f46 0x1ef40878bc28467)) (q (w 0x8cc19f89bd1072 0xab45f6410f8432 0x2a9454a87b889a3 0x1f342728a048a57) (w 0x864119810f067e 0x180c3d1410f84f2 0xb413c879d09fa 0x86608786010776))) (q (q (w 0xc9410d8c1507a9 0xb7c5d288351b36 0x43c10c833f04f2 0xc9c07387cc8467) (w 0x282c5e281df093a 0x8cc087833f04f2 0xe5c59e42198432 0x2b8a119c18f15aa)) (q (w 0x2f0c1c983950cd2 0xcfc6a98a0b167a 0x8640c781970466 0x25841414219821e) (w 0x13f612386d08467 0x2e5a2a2cd9b1a21 0x2f841318b4702ca 0xf440db8d11057e)))) (q (q (q (w 0x133c591475f8732 0xe641e8818f1a5a 0x1d7c110810f0432 0x43c10c8d1104f2) (w 0x293c55785ca8ebf 0x98c5a38b970c86 0x9e42a282bf17c2 0xe6468883bb005a)) (q (w 0x43c10c875f15ae 0xf4460a8cc6857f 0x1d7c11081dd0732 0x8640878d11057e) (w 0xcfc5e642198682 0x86408786010f0a 0x1e8426a88c0821f 0xafe52388d08433))) (q (q (w 0x15163df86090f6d 0x18063c184d50f6d 0x1ee43e08a3b0f69 0x24ae70f877e8ebf) (w 0x1d9a4b0c5491b75 0x15ac71e476784f2 0x84609e8210940b 0x2c2a51dc8e71b19)) (q (w 0x2d46c94ad58c82 0x2b8e3208c8495af 0x16da392c5630e49 0x15942dc45b78aca) (w 0x2c260cf8ed68b73 0x620c9c1931de1 0xd046fa4019832e 0x293e52783729617))))) (q (q (q (q (w 0xb3224eca0b0939 0xce450442cd8332 0x2a060cb8a809413 0x3c3a0d5c1ab0921) (w 0x16bc3bd4491832e 0x2dde1348e089647 0x9321d7c74b075d 0xce471a424d84c6)) (q (w 0xc9469888b89787 0x2f362d788dc978f 0x1d825f6c6ef1cc9 0x2a9c3c241998332) (w 0x30161cb8c2a954f 0x66655381910331 0x144005800f0ea9 0x282c1c986690eab))) (q (q (w 0x2332334c26b0682 0x116c4a14aa787e6 0x285e0958a169287 0x27560fc85c913a9) (w 0x1f7260ac2dd0399 0x54e274877702a6 0xaf415d83a515e9 0x26ba615c3d507a2)) (q (w 0x4945d349af8752 0x312605d8b5e974f 0xa6a5aec3ef16b9 0x2d046034c858472) (w 0x301e496899106be 0xf3a64ac1df1cf5 0x250a698c3a90576 0x11ec2864943855a)))) (q (q (q (w 0x1f5c22d88489a6f 0x28cc3f28deb0ec6 0x355e091835e9093 0x148c50b4d59870a) (w 0x1f443f287a70fb6 0x21243f34a178fce 0x2dbe2678b6e9093 0x1ebc3b5807b18ad)) (q (w 0x40fb4d7390ca 0x71433086ad0d32 0x15842b2858e8003 0x95c17682090002) (w 0x255458d8361050e 0x265c39486a7045a 0x609a86810d0a 0x2c6a0e2c33d1929))) (q (q (w 0x1d2c2f441f78586 0x2b4c31c8da10ada 0x95e1d38d688413 0x32da127c24f0531) (w 0xaf41ea42ed867a 0x342c4c98d1a8ac3 0x2d0a2c7c12b0a3e 0x35cc3e84661826a)) (q (w 0x2140008e6e8d33 0x35ce16e8dec8003 0xa26191828906dd 0xa226c6c2351c11) (w 0xb846f642899b46 0xa6c5af8cfc9b27 0x72c6c44b5f9c06 0x1bc439a87d299fb)))))))) (q (q (q (q (q (q (w 0x6be0d7876c9b37 0x36ce1408f2d050d 0x36ee42e81b10f19 0x269e16f89a714d1) (w 0x370e16e80e914c5 0x2d8e28e8b631d59 0x37261b983a10a99 0x8ee6e4823b0a99)) (q (w 0x72a2a6c5ad0c7d 0x18fe1b9837105ba 0x251248cc9190785 0x6bc3c74dc98ca6) (w 0x37461228e72835f 0x1f5a6e9ce5710f9 0x1f8a6eec8790346 0x2be26efc8850346))) (q (q (w 0x1c646764af985c2 0x1296252817c8e33 0x121c1f184951ae9 0x304431f4d7598d6) (w 0x2c3e05e8b0e8c7f 0x1dd2608c3011869 0x2ec2f643c98792 0x346c3eb4c358172)) (q (w 0x12541f64deb8fca 0x1f840d18882892b 0x265c1bf8ebe8fc3 0x37c607484089bdf) (w 0x1af41e0893706bd 0x8746c649378d9a 0x132a6c6c29d053e 0x16fc5574df38062)))) (q (q (q (w 0x9041ba45bf847a 0x37de2c18b009beb 0x26b66c589ad001d 0x17b2703c0cb02f9) (w 0x38461708e0b88fe 0xb1270dc4250a19 0x3a463642c5868e 0x10940a2851098db)) (q (w 0x38a620583fa9c3f 0x173a70dce1b14a9 0x35644304e318556 0x191a71ac7d70f6a) (w 0x16bc5c346478452 0x297e6da8a5e970f 0x1ae24a1c07f1285 0x4a432246b986fa))) (q (q (w 0x76c67e4127824e 0x1c9e15c87268253 0x17a2094c1cf0251 0x297630e822314ba) (w 0xfb2393c38f0e4d 0x2c40654cfd91da 0x36d612381ca8163 0x235238cc7191a35)) (q (w 0x38f648188b31a36 0x13cc15fc2bf119d 0x392e4da89e91c7a 0x159c37b820f0d15) (w 0x11cc5e88c2104a6 0x1a2e1e0862b0916 0x21e444685af1371 0x22243d8887d110e))))) (q (q (q (q (w 0x2a6054868a8def 0x13ca4dcc07d0ee9 0x1f43c04e57826a 0x39ee5458e569ce7) (w 0x8b47174e7d952a 0x1e6471687dc9c5f 0x182c47b49a99352 0x10c4514e2d90aa)) (q (w 0x37744524e85914a 0x23740d188869bbb 0x3a2e0d1887c9d0f 0x1ab238cc1350e31) (w 0x266c52346ad8142 0x38643ee837f15a2 0x21fc46f88c711ba 0x33c38489369d27))) (q (q (w 0x3a2e74587da9d53 0x1dda743ce870fc9 0x1f7409a8eab9686 0x237c46388dd1c32) (w 0x3ace0d087809d63 0x3af620c8e251ccd 0x1ec43c781910fa5 0x1e0e0cd87829daf)) (q (w 0x106409583851ccd 0x31ee63d887c9db3 0x2d2c444845703e5 0x122c2d98b4c9697) (w 0x18b4107881911d6 0x30845e78a471d5a 0x16bc1ad4edb86fe 0x2d2c76d8889148e)))) (q (q (q (w 0x1b3c68d841909e2 0x1c4450a89910e36 0x2d2e2a88713136a 0x3b6e43e837f057d) (w 0x115c5bdcb7b0eb1 0x1a2a76ec8d11db6 0x395c1bf83610146 0x20544438135152a)) (q (w 0x26444da8b4b0fca 0x1c4c36786890cae 0x1a2e2a8871b0e22 0x1f9c22b8b7b148d) (w 0x30c25bdc37f0346 0x2dec44487d308ae 0x3b743458e870832 0x2dee03f8e388d17))) (q (q (w 0xf4c1508cdf03e5 0x1c4c4da8a4306ee 0x22b445788b30aa2 0xa845da88469863) (w 0x283c74285d101aa 0x6d438a8cdf0f26 0x145c618855102de 0x22cc2698543099e)) (q (w 0x28c63eb8a31115e 0x30c64688ec30fcd 0x264420c835b1a35 0x1f44b1435b942a) (w 0x2ed43ba884b1d0f 0x5bc66f8a4b0542 0x1c54507871b0d12 0x3b7603e876a9d87)))))) (q (q (q (q (w 0x3af276fc22d1db1 0x35448b4ebd845a 0x15a46b54ee19c8a 0x203e4078b3e9ad7) (w 0x3b9e1f083e30a7d 0x2ec42c98b3b09e1 0x26444968419045a 0x6b43bb4593942a)) (q (w 0x346a0d6c7350f32 0x24b44074b3b9516 0x2ce2407c6c70d92 0x395a774c4591312) (w 0x39ba4cac135132a 0x2d45674e7b9cf6 0x182c4254ef18012 0x187477889649deb))) (q (q (w 0x125c25085eb163a 0xd7c5f1862a92cb 0x27841f78cec97c7 0x291c23587510986) (w 0x342a77fc4570cb2 0x11fc1724f078e26 0x63c77487789e17 0xd84054835e9e1b)) (q (w 0x1c6c38986571c96 0x2a668589771a16 0x154c37ac4530de9 0x1b344c8897f09e2) (w 0x83c5a64f0f8d8e 0x3c3c5e78bd11842 0x16cc20c8b4b091e 0x16c6316862b0b62)))) (q (q (q (w 0x154c24484510de9 0x1d644c8897f09e2 0x10645a585b10ea2 0x195c050835e8913) (w 0x1c2c3408a950912 0x30c409a8def0346 0x175440c88eb0fce 0x68c40780a88913)) (q (w 0x23fc44387e5026a 0x1d1a054c5d5102a 0x39b468d45b1816a 0x1a443b845b38b5e) (w 0x1f5c6ee8def0e26 0x1bd645288af10f2 0x33b42c685771bbd 0x29444f08a151a16))) (q (w 0x291c2d784570ea2 0x3a4c05484190912 0x15d42e940a9894e 0x115c0c08db30556) (w 0x1f9c3ee85c90452 0x395c5ad85a90fc6 0x122628b846b0bbe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948624),(11,14966702233),(12,2535548817783202240660741470543901),(13,411078048925814595148352666896638757109794),(17,12885844032),(22,1004403328727646255),(26,381160117260342301880228378392609048100870),(27,2914887322415409610766),(29,65289410570967669760229511),(33,309514329630138465305336471574),(35,747805852612901954708832616486),(36,827043686533867342118183862342),(40,828761299496566952),(50,119859250946183),(52,8043627195683594010770),(53,1139544311555645623),(58,1094502268035072179),(69,1425551),(70,9335110971468977643707),(73,517249969260297448407461202620828797698114),(77,139104530170044),(82,52174511276858908223245567086349860904),(84,188590986420583331551937495883872769037689436269674555),(85,127242468005662085500534803),(86,8117414157133615882380),(88,954879131560116373),(126,8043649714780571410522),(128,539789008814419426257940905998),(133,6863008500583537827867),(135,106115153797167),(143,14631485530),(144,9298122867041077305433),(147,117570471193471488559898630),(148,9298230999063343480966),(155,1683603422718953213516427619811334),(165,119859250954395),(166,7822338331537795268742),(169,1277985),(171,23878388113937700028153887),(176,1134992875521056829),(181,12885426231),(192,1425454),(198,76471421108183664084525225),(201,34156102417216046910119953),(204,85772107784223),(213,4612122915974116999197),(214,10201079841),(215,864774697848930337),(217,85768417058849),(220,1099011915513610422),(221,1139544312159510685),(223,6510814431904284138174343830298638),(226,8929093428670369226921),(227,29922832695026112912244742),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(244,134156727959762),(246,2089335797133173826439968242941962),(247,968375086297178265),(249,2535581007247682056356713288040480),(250,10846928735012546469894),(251,94907281256061970101428255),(255,100067236446375),(256,111225787599529900205940815),(257,8781469930986696687784),(258,100067236438150),(260,626471413319574983329378107560),(262,197919140020263),(264,102815948316811),(268,963853890657984601),(273,16376332457),(279,163425616307353245215308726278),(280,10994736874783114616842),(281,14508844018487257410519054),(285,76472970648196653763477643),(292,837765199746654346),(293,1053944579064430763),(294,1053939631262097546),(295,71939720181063231424790694),(299,1139516820879220912),(300,212523165492200682788326650029407069528578917757329434),(302,710635920009830720334532567054),(312,41875144472763757057525538908229812372),(315,76171108344370893549813914),(317,1059696320886729280101571313679),(318,130845172359183),(319,195614173281016867888986054670),(324,4624854911611423452702424729747624),(339,8412544060560386654376),(345,786519),(351,114856586921469712085499964),(354,65289927314005407328051336),(358,1072082975572320985181528924174),(360,11289920813158069854226),(370,837769598330101906),(371,9335147000265929572564),(372,1089973376486105234),(374,4827778044664508610275629688283308),(375,981883686357368922),(377,10201489432),(379,63140865383266934065693321275441217602),(380,128150416794022560659816468),(387,121508719665298),(391,16913186940),(393,684603224963620951),(406,1490960),(407,6936818046012461826194),(411,1360181098864492558),(429,1022571117394871315027036971067),(438,6899906541816393212043),(444,1753184),(451,1491059),(452,7896044218846057586715),(453,119857237680263),(454,9335151497266473664664),(471,76472970675220451356410024),(479,19647258430254539801411598),(483,591804254671424299213551689888),(484,119853277724753),(495,14794739153262386675778),(507,12027736550504451858438),(511,76170296584027418222059699),(514,1053941280395296874),(515,124523196739434889154707464),(516,8966144560948835467414),(526,12986944727638216015902),(527,20771479611373918284407259527203119136),(528,12175328519691929477130),(534,8634076146023963771018),(539,105565264421032),(541,824254950418882710),(543,1071985919098724522),(559,96723363430780763346690080),(561,8670987650767372263578),(563,209),(564,995398333932773533),(566,57491443542417847953778846112267059206),(569,12470512451469814947858),(578,4908892835657731691631724427624587),(580,18481908708813197112526107057138493736717226054169694254407739),(584,3579078221848289452046),(586,1026940026213728456),(590,1135040159353831591),(593,465519862336850895076083253388),(594,74054823978158554413744268),(596,29319845736439718850330655),(599,133604757168309),(603,105557411618831),(610,564567761230167837053526679699),(616,34155991763778151293124625),(617,128651249950798),(623,1026940026482163865),(627,9298248986526368587956),(628,10469777441),(638,71031291813405979613216902),(639,1139544312159944886),(642,1089970077414260850),(644,864774698855833633),(661,86446239585456102966550550),(663,2515266406971510306941989988876316),(664,1139536064883155144),(665,1026942225773822109),(673,138553297944732),(674,14362574876),(678,1139544860908814445),(683,9335151499467107565724),(685,16040878255),(686,1917155),(687,1982691),(688,869295894897696928),(704,1621353597059530792),(706,15638003880),(708,942176),(711,279806791223248854758038175773),(713,8377236837509392865375709563412527),(715,14362140768),(718,111225344855148633803726895),(728,102266997989527),(729,309520072839559989372977274906),(731,277331515939561726010775109666),(732,307042076882487431396084695084),(735,8929282590301354418349),(737,138554371817644),(738,130307833036971),(739,138554371571884),(750,9335115454173991379099),(760,1675403390463148084),(768,7895909108658951888924),(775,1071985917487882413),(779,1876150),(793,134706416558269),(799,6936818045462168944774),(802,14351864145614343323654),(803,1860080661596823626),(804,58034047588597604995686431),(805,1094498966614499475),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3023169),(810,3514655),(811,3547451),(812,309519165923766794971811274812),(813,68916815340722098231640220),(814,102258474082319),(815,3318025),(816,279801954855811037397201969169),(817,3350797),(818,3481873),(819,3514641),(820,9298028311794096201905),(821,14647165183078376472610),(822,3186967),(823,1982560),(824,3449113),(825,3547417),(826,106392187177829944342790176),(828,3416349),(829,712720),(830,3547421),(831,3023135),(835,134154848501913),(836,3547423),(837,318540520795415704128162269511905847140411),(838,14499591248083033849922),(839,3187015),(840,106390084321065885076029457),(841,11031603344631304355874),(842,8228094636420488282251),(843,8412584596254762442891),(844,86446239720617419846574112),(846,1139544311555875029),(849,750248187656341085507639566350),(851,3481903),(853,34155991687194967395319822),(854,282280554095039643588122443799),(856,14942313105852063088706),(857,2629943),(858,783706608773414958),(859,10551785325185745502233),(860,264938815628572115872812056590),(863,3121467),(864,1049464071731642537),(865,3350845),(866,80273610948675),(871,3547457),(872,828762946549137542),(873,10551974491763392094230),(874,80273610948638),(875,80273610948710),(876,1089951383434608754),(877,80273610948720),(878,15052993570294320398402),(879,702641815480746012),(880,2069018727022511956627962493747206),(881,1053922586415644778),(882,3187019),(885,3023183),(887,3481935),(888,864774697848676383),(890,8965982379676881502267),(891,76170960693838416429187131),(892,9334921798841869369497),(895,247614909629780805311978291224),(897,9335147001365508333783),(898,106115557187614),(900,3514715),(902,1094478076094898330),(903,3579064710499651502097),(907,15638003879),(908,264946977058590268120166260767),(910,1139544311555612853),(911,3383655),(914,31738066224962816010682402),(915,309519165923766788923356061713),(916,3416427),(917,264948790484262715057731133471),(921,8670987650769452613770),(922,83569393803297),(924,1292566082363932698),(925,1360165705768886314),(926,12215058456),(927,117660630597718),(929,35365286459720864111280180),(931,837771247530205330),(932,166029477404714),(933,1026919683100868776),(934,11806208973589243494429),(935,9335147005764158841032),(937,14362787943),(938,68915892990009263676293288),(942,1711502556964552764),(943,896339318646545811890508259356),(946,981886983817895994),(947,12885303343),(961,5756068733877083168796),(963,684627416971264024),(964,76473524271214491197866171),(980,8633918497494601515146),(981,9003105606939157643476),(990,139104529875111),(997,7708172360418669915138071471022162),(998,1982678),(1008,125906967076897),(1014,96718234826095207838384153),(1016,819735405792378934),(1018,837749804301860922),(1020,864771402066083904),(1021,34156139261156903793066016),(1022,986391133134307406),(1023,80273610948686),(1024,1026919682631073959),(1025,963869287847886934),(1027,981864992377716826),(1029,80273610948704),(1030,1562766664964194318),(1031,794830952076856124832513220634),(1033,133605831188693),(1035,133605831123122),(1037,24181431311140196295327758),(1039,15704416362),(1041,1135006073687965820),(1043,9298140900131283918875),(1044,869297544769175725),(1046,139102717935797),(1050,8965959894120512471208),(1051,102265051004955),(1052,139104529875121),(1053,14020354227077420752956),(1055,71939757254709658328088714),(1060,1135035761440448542),(1088,76473524235190090077667496),(1116,8191322758107996020886),(1121,103916131229862),(1157,95665095704625),(1158,13429788191944845393964),(1159,12322934001327489499206),(1160,11142049619144025038865),(1161,3383583),(1162,2629919),(1163,1445673074652561430),(1164,19647258394225192691089440),(1165,1292568831210160160),(1166,1292568830941724704),(1167,1139544861848600780),(1168,837722313356206107),(1169,1094495120471548102),(1170,3383599),(1171,12986944725439260139551),(1172,1589788262728417302),(1173,133048557756431),(1174,3383611),(1175,133604757135541),(1176,6845898833),(1177,6510223390),(1178,100617260703894),(1179,1059731987518848873676346228762),(1180,8412584591307564245127),(1181,1058448728514674830),(1182,9298163401634934923350),(1183,702645111263707169),(1184,828762948495417479),(1185,37783101309046414865981457),(1186,11806425149669892284448),(1187,981870488190722141),(1188,14206428078128464511811598),(1189,101167352135703),(1190,12987016787981636935697),(1191,68916963040788673358667911),(1192,10551947470165694996494),(1193,86441775180659589822799886),(1194,11142315338119512449038),(1195,702645112270495777),(1196,532513),(1197,1094477525801844870),(1198,109413085282471),(1199,1062978716488294539),(1200,1094495120471548039),(1201,10551974489564368805902),(1202,601705660214190352736699556026),(1203,139104596893867),(1204,19647258443766438262210586),(1205,725165861937872960),(1206,127557778735257),(1207,139104530088114),(1208,19647258394216945615552526),(1209,851266649557827642),(1210,123617277192009961460531234),(1211,3121505),(1212,37783211944482009084559392),(1213,963850593868234838),(1214,999917328870719511),(1215,3514721),(1216,2892097),(1217,794833976715789493584905240608),(1218,2744623),(1219,1292601820317581404),(1220,1292586425543950368),(1221,279807093454708262015361998880),(1222,3121473),(1223,34156139369260889183739936),(1224,3383643),(1225,2892123),(1226,27808651527886044909617183),(1227,3416379),(1228,2580767),(1229,3121499),(1230,1134987379708313724),(1231,76169447916704787734986908),(1232,2292167328366708793777896890294289),(1233,810742502202212376),(1234,16980418780),(1235,8965959893570152480902),(1236,1245217),(1237,3547439),(1238,589328374592813001318297878667),(1239,869290946961080477),(1240,138552827887740),(1241,76472970805842434749710536),(1242,3416445),(1243,1094493469056270503),(1244,981834202091872271),(1245,14315123807345938333762),(1246,139104530137272),(1247,16980418748),(1248,869297544769192109),(1249,133606032556210),(1250,16309330098),(1251,103366643826827),(1252,2892079),(1253,8043618117555973234715),(1254,16242262122),(1255,29319845722916825407553568),(1256,1049458024551973016),(1257,824241204979908742),(1258,8670811988390934077609),(1259,1062978718233223343),(1260,824242854582894622),(1261,139104530219186),(1262,8929075414271926919334),(1263,19647258394225192422604814),(1264,3383631),(1265,2892111),(1266,1589814654229069838),(1267,76473524226176294021570712),(1268,3416411),(1269,139104530268376),(1270,2744607),(1271,24181431293125797785845777),(1272,1134992872366907451),(1273,29319661219454985995280398),(1274,837755299443515453),(1275,8929061886975671803965),(1276,19647110820264355939139598),(1277,61576342528039),(1278,981870487116439579),(1279,16309330130),(1280,14508844000472858901004302),(1281,95668787273862),(1282,1094502817254269082),(1283,102265051201563),(1284,7121285486199667286183),(1285,1876152),(1286,842274297670213779),(1287,3481969),(1288,138553096110173),(1289,1071985917487980717),(1290,3383659),(1291,70730204065627245071687710),(1292,264946977058585738679398146062),(1293,111228259463236327041671215),(1294,37783211921949166198521888),(1295,981884780365078567),(1296,102816753819802),(1297,19647258443769736931311642),(1298,104576695564619044209549341),(1299,1753200),(1300,19647258394225192691040270),(1301,71939720181062681064751242),(1302,1071985919098314891),(1303,1071985919098216587),(1304,5111746642859801796314987902910523),(1305,385039),(1306,6442835983),(1307,3481963),(1308,1071960626908471438),(1309,869293696008708198),(1310,8781713157805120503947),(1311,139102717927605),(1312,1139544860908855483),(1313,14020660531774391697468),(1314,837769598330101899),(1315,14020088508102268911676),(1316,1094495120404332698),(1317,13577366650333239574576),(1318,999917328870465671),(1319,8154375214670621786268),(1320,106695673137442950270910544),(1321,97023085934853205961080864),(1322,8634076146574324023500),(1323,9298249009618260492488),(1324,14497022057),(1325,14496374841),(1326,73753441132044478427087000),(1327,9298249009618596069576),(1328,118759605280937),(1329,824256600021844102),(1330,828762948696866863),(1331,58337054090517623562469515),(1332,1094477526070509718),(1333,1094477526070542490),(1334,1098997620519927976),(1335,3023201),(1336,8966117539351138853014),(1337,837768498281513018),(1338,1292595222710714416),(1339,134154848641193),(1340,999917328870744214),(1341,100059182391311),(1342,101167352135815),(1343,8965959893569615552647),(1344,3579078226246335963158),(1345,8966135552647921811606),(1346,999919527894032538),(1347,10551929440923711389721),(1348,1094498968359362743),(1349,2842911),(1350,2028466290842674116885172300431366),(1351,76473561169208987493032109),(1352,11806479192865420607517),(1353,13356005721448725102666),(1354,10551947470165694996502),(1355,869298094524833945),(1356,264946977058585753522872246294),(1357,104576031436796394391986205),(1358,134702725243050),(1359,10588940058399395668000),(1360,29319698112917294823981070),(1361,981904030141407383),(1362,10551803340134145040406),(1363,981834202629136455),(1364,12765709902292852490266),(1365,1562802403186245664),(1366,29319845736440270149648410),(1367,1090000867967975594),(1368,1099011914909311159),(1369,13577312604388663763017),(1370,15705292974),(1371,1589814654229102662),(1372,29319698112943136233275424),(1373,29319698112917294823981078),(1374,8966176069101918019757),(1375,13577312604388730871887),(1376,2974049),(1377,8966176068551893532811),(1378,1049460773465284818),(1379,97318457368710),(1380,16980312277),(1381,133605831123154),(1382,1873550777474809888),(1383,7969961829224554872966),(1384,12765561280205473407007),(1385,1139544861915488429),(1386,8228072111824878878862),(1387,103366643605651),(1388,968375086834065561),(1389,309517654212968340240143351840),(1390,9335106468968929001672),(1391,8966176068551625236614),(1392,999917878962176200),(1393,8228076619823022727334),(1394,999917878962176135),(1395,34156139337730741036646417),(1396,68916963058801972490772634),(1397,1099011914238410933),(1398,869295894964699288),(1399,995415378108162204),(1400,1878069771338743868),(1401,1134992875521319005),(1402,98967590600816),(1403,1562802403186180128),(1404,1094498968963309715),(1405,123616834470152191827386402),(1406,139104530301148),(1407,109964518949047),(1408,127557845835945),(1409,85772108308513),(1410,1288114707726852110),(1411,828762948696916136),(1412,2398346971400487747601),(1413,9298249011815740006580),(1414,1135040159353823399),(1415,116010826260627),(1416,133605830877365),(1417,702614873418768417),(1418,10551929453568162258958),(1419,1071984816164249742),(1420,282280554205729115229634494482),(1421,94904624852840169098043423),(1422,134154915684535),(1423,8670969634721743126733),(1424,106392334751782534019235872),(1425,1053911039865626640),(1426,29319845686895725909377038),(1427,240188175867049786649616834577),(1428,29319698112943135964528654),(1429,134154714284185),(1430,8191340772507713495179),(1431,8781713157805590659276),(1432,111230178284951948858630252),(1433,9298212975316300472413),(1434,105563586043937),(1435,851278747542053002),(1436,10551893412126692425745),(1437,10588913034053053702170),(1438,106115490046112),(1439,1032515441575152628765896966170),(1440,134156726722611),(1441,34155069322960886986653713),(1442,34155069322960336895287313),(1443,1139540462862344379),(1444,1026942225639629000),(1446,289712427268365146958739079202),(1447,8966176086144348250251),(1448,8191340772507713200275),(1449,60147454136610015368790030),(1450,34156139369251542462447686),(1451,61151262720244241241677378726547546126),(1452,1139544860908806301),(1453,9298230999068712870090),(1454,999917878961037335),(1455,601710798259604159010306146443),(1456,981870485908709403),(1457,37783211944481459865616416),(1458,869295894830579872),(1459,8966117537701804040339),(1460,1288114707726852118),(1461,133605831139541),(1462,851282596369686674),(1463,999917324843294803),(1464,14496473145),(1465,34155991687204313848217632),(1466,12765709898993713274909),(1467,1067478468093370536),(1468,12766097217358431739983),(1469,24181431311148993462222865),(1470,1139536064882999453),(1471,73147133340642768407642226),(1472,70427898814747242860322966),(1473,1094477525197996179),(1474,11806353092076122865689),(1475,15385147571206445949020),(1476,73148203422957272563351750),(1477,37783211944482009621430304),(1478,1445708812874612768),(1479,8966104026352293486731),(1480,8670969634721742938251),(1481,5234892847),(1482,1504313881341321230),(1483,1139516821147566234),(1484,29319845686869884500394006),(1485,5132051340522759500811255714250940),(1486,846779546028187787),(1487,1058449279075721355),(1488,1134992874514653262),(1489,11585257889863274291250),(1490,1094477526137757862),(1491,2170443156859309796560849583915022),(1492,27808651491856696255627278),(1493,12987070831176628568093),(1494,2150183021712667094620374800023562),(1495,76171255886792789954470087),(1496,11585037196439035723823),(1497,8191327264457543041159),(1498,106115490046128),(1499,37782916796570231252451357),(1500,73146875099735434166681735),(1501,86747216522172054309928992),(1502,125358889951436),(1503,1099011913835520147),(1504,125358889861273),(1505,1139516820879220896),(1506,76171255729150858131521704),(1507,599230082330050387363522576534),(1508,9335119983616638746824),(1509,127557845917849),(1510,1053911039865626720),(1511,11806479192865622130720),(1512,11806479192865622065184),(1513,139103791669429),(1514,1139539913106481325),(1515,71032620132100024831377546),(1516,7121289990349184712878),(1517,6774874518287027935400158346993738),(1518,86446239720557494717898774),(1519,842273747780214938),(1520,130304007585960),(1521,7708093149182888012823166202634266),(1522,34156139369260888915304480),(1523,15975290212992829071374),(1524,1089990971155439762),(1525,34155991763780352463994912),(1526,15680196381248863199246),(1527,1589821252104175642),(1528,8965964399367460831366),(1529,9003105606937009922230),(1530,133605159788725),(1531,1139544311153000629),(1532,2974031),(1533,2535566147130843000300927109513230),(1534,1139544861848338609),(1535,1982542),(1536,1022435325195247754),(1537,9298249011817350627508),(1538,986394433816969373),(1539,8377239354492949303023205873852442),(1540,9003105606937009897652),(1541,116009685147786),(1542,124807120543915),(1543,57128644878783260614418486),(1544,139102986346675),(1545,1058448728716075162),(1546,842273747645841542),(1547,309514329630138468605683433504),(1548,122601586999326),(1549,11843372707404541722672),(1550,1445681871819456526),(1551,4549806655356813774617112663118893514687528970),(1552,114859759342597481028821024),(1553,117269494144196338226946082),(1554,122407096840658888262115334),(1555,11806208973589042167833),(1556,73146875104243433854058664),(1557,7121271971001329229936),(1558,133605831155925),(1559,1058449279075868826),(1560,104580126681543549288833083),(1561,981904030141407378),(1562,133605830647955),(1563,282280555164973319511150526504),(1564,999920078253801619),(1565,9298248985426789818518),(1566,1589821252104241226),(1567,29319845736440270149992480),(1568,1094478076094881962),(1569,9335079440773021106345),(1570,34155733468823776722681870),(1571,68915892971992665942253714),(1572,8781600535375890432155),(1573,1094478076094660755),(1574,601707171482019217629267410998),(1575,133605830910133),(1576,846779546028318867),(1577,1855536378965327904),(1578,66498447071048940483936394),(1579,10551947455322220896270),(1580,8006855301971831169081),(1581,1441255788969852960),(1582,3732416480631746550397719739105311),(1583,9298023808193931870364),(1584,9298023808193931911324),(1585,6899906535768877908119),(1586,98416425255046),(1587,8966135548799832473746),(1588,14564253830),(1589,999917328870326406),(1590,8191340775255217168518),(1591,1094498968963571890),(1592,1094498968963571893),(1593,16616688737389691836617105506075492358),(1594,73450582456316567458594962),(1595,309519165923712737481087778833),(1596,8781438389294415822982),(1597,8043645190835213647905),(1598,138554371711148),(1599,9335147000265929326743),(1600,73146875099734884410867846),(1601,86447494243346117275418638),(1602,8781708621766947348622),(1603,1076478522535624838),(1604,1049460773398061206),(1605,999917328870269063),(1606,8670987649669068832938),(1607,1572897),(1608,579413066993516285054074077322),(1609,96718677547955175890878481),(1610,8929061902373466005673),(1611,8781708649255677567146),(1612,105565330923584),(1613,12886392896),(1614,1491022),(1615,12322934001327489499150),(1616,13577312602188029493265),(1617,10551969999158948126746),(1618,37783211921949165929889821),(1619,1491056),(1620,702630267789516861),(1621,1491040),(1622,1753118),(1623,1753270),(1624,102265051283483),(1625,100062000963623),(1626,871585958027008460576632012879),(1627,71939498793112749145948328),(1628,12987070831177165439005),(1629,160949132097932079029763121166),(1630,119861130215514),(1631,16376332488),(1632,712782),(1633,8781496958631842013354),(1634,98967590600734),(1635,76471679376112044857458838),(1636,1490974),(1637,864790096045736000),(1638,824256600088977543),(1639,138550679928935),(1640,16912924796),(1641,102816283992218),(1642,102816753819818),(1643,1071958427885191337),(1644,995415378779332754),(1645,1139544861848338604),(1646,833262149740863630),(1647,794705),(1648,1135026963334570077),(1649,1099011915781652655),(1650,8818606641003596464298),(1651,73450582469827367951343766),(1652,8043618171433854951451),(1653,133048558166097),(1654,12322906976431257542726),(1655,12322906976431257542670),(1656,8966117537147685855366),(1657,968374537145409671),(1658,1026926830329102471),(1659,279803768576604378913216659487),(1660,8670987648018593210506),(1661,139104530301116),(1662,116561924391024),(1663,106114684625056),(1664,1053911039865626654),(1665,67103352950441142543122578),(1666,9335147001363427688605),(1667,16376070311),(1668,8670969634721742692491),(1669,12987016787981905813536),(1670,16443531443),(1671,133606233538741),(1672,1139516821147680944),(1673,914332989407846546),(1674,139104060137653),(1675,1139516821147615401),(1676,8228225256203448934566),(1677,12765628834750780792858),(1678,8191345281055680061597),(1679,1139544860908757149),(1680,1139511873076895912),(1681,1135026959375114270),(1682,9298212957725321977899),(1683,1103488023860256942),(1684,333508791041749035210866800737594751827997),(1685,869297544030929050),(1686,127557845917879),(1687,869295345141883040),(1688,869295894897729693),(1689,134704335896755),(1690,9298212923638247186507),(1691,8966117539901095993546),(1692,1103483076057931942),(1693,9039854957905986379926),(1694,133606367969458),(1695,1139516820946280621),(1696,1071953480082833547),(1697,8929061902373466046630),(1698,15772401839),(1699,972893530472513715),(1700,869298643206905886),(1701,999917328870744248),(1702,15369683096),(1703,6936818041062713122950),(1704,9298158927726081425501),(1705,106115422724249),(1706,109412682375302),(1707,11584825526706189361181),(1708,11585118260681968443421),(1709,100062068351030),(1710,1491031),(1711,119311374590104),(1712,119861331779735),(1713,18112759891526742782501747786997104674),(1714,138546787393617),(1715,942192),(1716,869298094457921712),(1717,1071985919300157644),(1718,1982576),(1719,130857656164570),(1720,999917324843663443),(1721,968376736571383955),(1722,73148203422956718444920966),(1723,309519165923789313519502458912),(1724,134152768118934),(1725,62127843434526),(1726,71939794188743396533059756),(1727,869298644482007192),(1728,127556033904821),(1729,7584088145),(1730,111527207249060129654824974),(1731,139100570443957),(1732,9298230999068712468650),(1733,71939498851661743459262606),(1734,589328374371474593181169139854),(1735,981870491076845706),(1736,37783211917454912755327005),(1737,1094492919300546707),(1738,968375087236792473),(1739,15973703895),(1740,1139541010403442861),(1741,105563317608481),(1742,8781496958631842013357),(1743,465521978879489530049099808910),(1744,124806650757288),(1745,8412557571359201657000),(1746,279805884750195533073965260814),(1747,8412526040113757872262),(1748,869297544769167533),(1749,1135041812513841332),(1750,819684821075894287),(1751,869298094524981417),(1752,106115489980585),(1753,11142698173774585741350),(1754,1058448728246075526),(1755,1058449279075877039),(1756,1099011914909573335),(1757,7084387477404552478753),(1758,309519165923789306371401580573),(1759,1012654900665982928595003260938),(1760,1914091971019407408),(1761,7932942225442417565830),(1762,8670969634171383144587),(1763,68915671624569631903293594),(1764,13614206068893428342816),(1765,1094478076094898346),(1766,106115154460822),(1767,4381309993554721494374273266606112),(1768,8781708649257690849419),(1769,8043645193034236928064),(1770,1094477526137757831),(1771,68915671629080378624761991),(1772,18777373889419200718953653516160606242),(1773,15638143144),(1774,12885540897),(1775,105559962165281),(1776,101167351849095),(1777,9298262511619103187123),(1778,8781492450084345192587),(1779,8781501455634198216843),(1780,9298230999068712509610),(1781,12766200791903456444442),(1782,968375087236792467),(1783,1032515439619671655611617468447),(1784,73450656243292862095245459),(1785,8191327264455261339783),(1786,842270998598467723),(1787,118760746180777),(1788,942110),(1789,1982494),(1790,124806986391724),(1791,76171366630310925731004551),(1792,117660629917760),(1793,1094495120404078731),(1794,73752444854723418277609624),(1795,4462655056206179551408873255616652),(1796,1026919682631098536),(1797,1094498968694833299),(1798,98967590600782),(1799,100060793004071),(1800,1094498968694874259),(1801,981870484633411611),(1802,86446239585456102966550542),(1803,139104530268344),(1804,119853948862539),(1805,8634076146574324023435),(1806,1139544861982597307),(1807,8191345281055344517259),(1808,1982646),(1809,98967590600800),(1810,85768014356507),(1811,6862891406993494630427),(1812,15637995654),(1813,100953939833753197487767566),(1814,15704965226),(1815,264946673646399610962649014286),(1816,13577312604388730609711),(1817,98967590600806),(1818,11585393033590585540658),(1819,56220658683517682506391584),(1820,24181431311148993462222862),(1821,264946673646399610962649014289),(1822,104581381609640741120475162),(1823,279803768724178316658479456278),(1824,11806425149670160719904),(1825,15200626059232718217248),(1826,11806208974138932191257),(1827,83022188437600),(1828,777516413555760094553181634604),(1829,1032518163724700932701751312410),(1830,106115154460838),(1831,968367938397724810),(1832,23878056036510077672480790),(1833,10588994098295986184221),(1834,6491118844266153468700924303376398),(1835,12765561280206010277919),(1836,1876184),(1837,100953939423923432374001678),(1838,589316285113278448538756702378),(1839,101716369547342),(1840,1099011913835569335),(1841,1076485117055426698),(1842,12322888959833724805134),(1843,27808651491857247890653210),(1844,960679253586773158480243392546),(1845,15975317252734481530905),(1846,1562817797959811164),(1847,86441553765684210439553055),(1848,1630397080600928330),(1849,1134975281120141327),(1850,123315045737123898500644930),(1851,111234162421339913628229664),(1852,13577312602189237706800),(1853,227808473316528048292839555103),(1854,27808651527885493341773846),(1855,14362787926),(1856,1585388571379499040),(1857,20771215915288153484462596383238602758),(1858,539779639012119122019931643926),(1859,86441775126610894857117713),(1860,117570471193471488694116358),(1861,981890278393331745),(1862,13577312602188029632529),(1863,8966135553199758000274),(1864,100067437764742),(1865,70730204092631798459891771),(1866,7896075754493575372886),(1867,106115020071065),(1868,15200626076827052007456),(1869,1418650926796947470),(1870,18136064199188363872485390),(1871,133605159870645),(1872,1026919682966642856),(1873,9335147005763823296690),(1874,16617195810009183558124995084640542726),(1875,1049464069583937707),(1876,859185698018648258062359674903),(1877,34155696534800481059594266),(1878,14020088509750865256508),(1879,1360184397399408654),(1880,8634058063996697141280),(1881,1134975282328117279),(1882,950361788171845811),(1883,76473524235184592519528616),(1884,1292559484488859662),(1885,564568062428469947000065065046),(1886,386269634417324117662334672943),(1887,8458542304514273450104985848602655),(1888,794830952076878642830650073119),(1889,264166149347047654302017820242120216650341577451102233),(1890,193520556802080),(1891,963872037365186646),(1892,68915671624575129729958038),(1893,981870488190181403),(1894,869297544769151130),(1895,76169411027718040785748122),(1896,122610244124758),(1897,10551803340134145040398),(1898,1098999819476074648),(1899,864776900563173409),(1900,309517351981630540618521722909),(1901,940905160060981640721525850171),(1902,837712965292777487),(1903,309517351981630540618521763869),(1904,19647258425742143007178777),(1905,1982551),(1906,32342344752912628957028366),(1907,138553297944777),(1908,29319845682366284873023505),(1909,8781708637711678005421),(1910,9298262516566905512115),(1911,702630266581557309),(1912,7969961829224555110547),(1913,15638003893),(1914,119858982084698),(1915,255041945181199821217651351566),(1916,128104380047494),(1917,601707776203323071159241900200),(1918,1049448676689633430),(1919,302206635342707132235077984652217075490876),(1920,64684320575451787437424774),(1921,10551893420373096783894),(1922,86441406191725022686732313),(1923,15348200029416728420384),(1924,139102717911193),(1925,73450176591902205642440883),(1926,48663027812179607722123290),(1930,15369650290),(1931,1139544861848379573),(1933,71335294353921087464898728),(1935,15975092057907826737166),(1936,23878683284360327426474001),(1940,139103590629532),(1941,1053944574902657067),(1945,1135026959375114256),(1946,279805884528888647386187292704),(1947,134702188167317),(1949,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366c40ac3471b29 0x1f9c3ee8d0b1697 0x17841b081351992 0x19042d38b5b0452) (w 0x283c4bf848915c2 0x10f44d586571322 0x1d443ab87590886 0x1284315853f0eb6)) (q (w 0x1bd40548ee70bde 0x2a67738cbf0a2e 0x1226523899b1a35 0xd7c68582c31695) (w 0x1d6c3ac865712fe 0x32fc28b85ef0c56 0x21fc09a860b1086 0x2a444487d3110a))) (q (q (w 0x1d0a054c6f51dce 0x123c29f83f1085e 0x1a2c40987190b66 0x175428b855d110e) (w 0x222422b888510ee 0x123e3e9813510fe 0x1c4440a86f11a15 0x11ac6998e571322)) (q (w 0x13223abc3590a2e 0x33cc12283fb1802 0x169c2d181810bc2 0x1d5c5708641005a) (w 0x128429f8443087a 0x32fc43f88891dce 0x22143058843091e 0x2a41bf83830fa6)))) (q (q (q (w 0x2a62538ee70dea 0x1a041c1c9971d7d 0x195c0fb85e8891f 0x346c395870b0ab2) (w 0x21220fbc1350832 0xc5458d455986b2 0x2ea442b870b0cae 0x4d420c85b31a36)) (q (w 0x35471f4315810a 0x68434846f5833a 0x189c3ac877112fe 0x229445787d709a6) (w 0x1d5e68087e68e57 0x4d47748d1b0ef5 0x26444da86270eae 0x337c2a987110e26))) (q (q (w 0x6023bdc18f1d62 0x156666289af0ab2 0x212620285b315e9 0x179c2f4834b1e15) (w 0x1a4258dcb1d0c3a 0x134c3b88cdf14a2 0x373a528c8a5115e 0x1f9c3ee8d7b0eae)) (q (w 0x2c8c3be4b4b831e 0x1a243a88b390c4e 0x4d472b870b1322 0x2c8e0c78a511696) (w 0x1f5c2698e6d1cad 0x3bfc1bb8b3c9697 0x1f9c3ee87e51992 0x38b42d98ca69753))))) (q (q (q (q (w 0x1d445f18377167a 0x395c38589910cae 0x2c8c5a58ba9026a 0x22940878c9c9647) (w 0x182c08787ce9697 0x39ec5d4c7e30fba 0xf4a680cb4b031e 0x1c2c1bb89ab1d5e)) (q (w 0x2ea472b8995010a 0x17240c08b4b1a02 0x2c8c2d485a30452 0x17bc570846b0bbe) (w 0x298467f4995997e 0xc547164a6186a2 0x4d442489af0302 0x29842c285591a5a))) (q (q (w 0x32fc2f7872b0ef6 0x33c6e68c9c862b 0x22940c78cdf1d0a 0x1cae30783d28ab3) (w 0x298470688498752 0x26da2acc7d70ab2 0xd047268bd91a62 0x2d2e0b78cc91647)) (q (w 0x298478d8d490e55 0x1cae3208e591696 0x1da25a5c60b1099 0x32ac7868ee90c16) (w 0x5bc591818f026a 0x212478d4b238a2e 0x15643958b2314c2 0x190418a85a30bc2)))) (q (q (q (w 0x17dc221843d132a 0x3b9c65f896507da 0x39641ac85170a86 0x17bc4bc40a98152) (w 0x231c22b8cbf1d16 0x145c43e837f1dce 0xc5605488d11146 0x252a2acc5c90301)) (q (w 0x1a24425818b0682 0x1dd438d860b00fa 0x1cae0c785530fb6 0xf4c4d7826319c9) (w 0x190c53080fd05de 0x2b8469985df0e56 0x231c22b85430a2e 0x2a446688d11146))) (q (q (w 0x10f42218cbf0bee 0xc5477389650a7e 0x2d6c46740fd86b2 0x154c3cb8d0d1d86) (w 0x145c0c781b50e56 0x233446888a308ae 0x212c37a81808e57 0x2f2c69689af0f2e)) (q (w 0x1cac530858505de 0x10f407e86410fb6 0x259465f853f0bee 0xc542a18ee7118e) (w 0x145c05488a311a2 0x2bdc56840a986b2 0xc5620c80fd8346 0x4d47598ee90f01)))))) (q (q (q (q (q (w 0x22cc46a88e30fd6 0x1e0a054c5170152 0x1a2c749472b832a 0x1e0e5e688de8d17) (w 0x2b32424c1b1182d 0x252e3eb8ddd1bde 0x21e24b2c32b1709 0x252e45288a31296)) (q (w 0x145c253868b8d16 0x25e605484cf0baa 0xc361ae830d0149 0x16dc2d382ab0ab1) (w 0x96c18681c30452 0x2f3c610862d041e 0x159c3678657136a 0x273c5c5871b0e26))) (q (q (w 0xd761bf85870aa2 0xaac2accd450301 0x66c4078bd111be 0x1f743cc837f026a) (w 0x139428b88c710fe 0x110c217835c8acf 0xd7628b84cf087a 0x21f43e98e6f0ab1)) (q (w 0x154438d868906ba 0x25e44a585671b36 0x133c2ea851709ca 0x159e054849b0a7e) (w 0x213459e818f1945 0x236c5f1860b06ee 0x1a2432b87510aba 0x4d4568870b1322)))) (q (q (q (w 0x237420c85170fba 0x2bc22dbc8c7114a 0x153c388871306b6 0x38b465384570b5e) (w 0x2bd40b78db086b7 0x292a4bccd311856 0x36c45da84050542 0x10140b783c6880b)) (q (w 0x115c2a78715141e 0x156c6988b1112f2 0x6041a085170c86 0x145c518835b021e) (w 0x14fc1f48543099e 0xf4a1e3c5b70936 0x3b0c1bb81f30542 0x26d446882bf08ae))) (q (q (w 0x1f6c0ce85510e26 0x228c3cb81f3919e 0x145c2db84e5078e 0x159c0548543099e) (w 0x1ddc48589a0857f 0x2682202c18f078f 0xf5415087771352 0x32ac1a08d45080a)) (q (w 0x22943ee88db11be 0x2a415f84e5118e 0x43c2ac44058ace 0x10c06a87688b6f) (w 0x115c0ce89798e1e 0x3324653873d026a 0x265626784e5193a 0x2654566cef51199))))) (q (q (q (q (w 0xafc05484050b6e 0xd3c2b042bf8ace 0x6d474b89af1b42 0x15862ea868a880b) (w 0x3ac22b3ca311149 0x30c447f468b9352 0x28c620c8a92932b 0x145c3cb81f3118d)) (q (w 0x1dec62383d483e7 0xd0401685ef0302 0x179c5418e111622 0x7cc345855d06b6) (w 0x159c1dd8543097a 0x133c25a89ff0ac2 0xafc27284a70a2e 0x34346bc41f38152))) (q (q (w 0x2f3c195835b864a 0x4d4770880f109a 0x1e643ee837f0336 0xc922b0c8c710fe) (w 0x60416182391bfa 0x182c73783631086 0x22143448657026a 0xd7438d887d0fa6)) (q (w 0x252c2b08d9b0aa2 0x12f426785d50a2e 0x169c11485a309ca 0x12d44ff8b4903e6) (w 0x14fc22186411dce 0xd76054849b057e 0xd8e4638e6f0fb9 0x25e21adc34106b5)))) (q (q (q (w 0x115c566819d026a 0x32746538cc90e7a 0x168c1ae835b1956 0x2d2422184e503e6) (w 0x12f44ff8ee70a7e 0x133c15f8641096a 0x1e020f9c0a90936 0x23543f581351672)) (q (w 0x6c42a8871b0d12 0x145c27287a51166 0x2a4471888d099e 0x67455542bf83e6) (w 0x106428b87eb15a2 0x133c45988d51206 0x333a1aec4e50f4a 0x216a2b0c8e30b6e))) (q (q (w 0x168c47e860b06b6 0x23f42b08641097a 0x2d2422182bf06ba 0x23d477388e30a7e) (w 0x2a6054849b03e6 0x7ce4518e7d0fad 0x1f7215fc3f9129d 0x2cd443f87bb032a)) (q (w 0x314070811286bb 0x15861f08aee87f3 0x32fa2b3c0eb1765 0x2a4345c5610be6) (w 0x17a423f87468ef7 0x2df4644855d158a 0x39644de83590ef6 0x1d1e05485f30c32))))))) (q (q (q (q (q (q (w 0x21fa3bdc561197d 0x1f720d7c1ad035e 0x1562407c8c71cfa 0x1f4c3f385599e76) (w 0x33c1958e7d03e6 0x21f42ac88d083e7 0xcac40781f31146 0xd1c5a541f3819e)) (q (w 0x236c3ee819b0f32 0x6ec6d0455990fe 0x366c1a6834709fe 0x2df464481f30ab2) (w 0x1d1c562846b0d16 0x88c72c89bd0a2e 0x7ce05485f30c32 0x1d1e26085b112dd))) (q (q (w 0x231c45281f70fb9 0x7dc3f3480f91ba 0x286a0fbc8af11fe 0x234247ac9450ca6) (w 0x366c47a41f783ee 0x604407802d03ee 0x18e45fe82990b5a 0x1d2c1a383b112ce)) (q (w 0x17a45f9831b05f6 0xd6428b868b0aba 0x26f419582231cb2 0x2a42f986190afa) (w 0x388a0fbc1f30c82 0xa840c08077190a 0xf144a2895117ea 0x182c3678689109a)))) (q (q (q (w 0x237c3ee8e570e16 0x203e463887f11b6 0x395c64e89911d31 0x2e6a47acca71992) (w 0xf0455f83770b5a 0x1c6c38a86cf141e 0x228c43e88d11a16 0xcac111880f11ea)) (q (w 0x17cc30c857d137a 0x366c2ac480f88d6 0x3adc7848bf5101e 0x2df420584c90376) (w 0x1d1c0fb868b0a7a 0x186411181f30c82 0x145c2f989bd1cb2 0x179a0f9c0a906b2))) (q (q (w 0x190c2ae8ce31e16 0x156606a894883ef 0x3684345cad30ab9 0x26f41118b1b0696) (w 0x2a41ac81f30be6 0x1d1e589887883e7 0xd7c161855d13b5 0x4ac68d870b0cae)) (q (w 0x203e45288dd0f76 0x195c2c98b6106c1 0x164e116871b0e22 0x1d1c284c4570a11) (w 0x179a3a3c5510a9e 0x15747168c9d16f2 0x2e8c5a084f291eb 0x264438d86571c4a))))) (q (q (q (q (w 0x253e3a3894b8e22 0xddc40784e5099e 0x7cc2f9849b0aae 0x7a24bcc5170152) (w 0x164c2a841e9896a 0x301a49fc8ad127e 0x1c442c987c10256 0x153c22b89568b27)) (q (w 0x164e2c9893f0aa2 0x1f062ae8c7f1af1 0x17cc78b81f70682 0x25e42c9818103d2) (w 0x133c1ac8517101e 0x126c2ab837709ca 0x7de0f980a90be6 0xcac19887c11095))) (q (q (w 0x154438d86cf170a 0xddc267851710fa 0x2a42f9849b0aae 0x13943cb87b9034e) (w 0x164e0f981f7118e 0x182c63f83271095 0x385c10d88cd0aba 0x3c5c1d582ef06a2)) (q (w 0x126c2ab81f70b26 0x7de05485f303e6 0x13c44418e6b0e15 0xcac20c8377075a) (w 0x23a43cd89bf08d6 0x232c45489ff1416 0x145c0fb8b7d11b2 0x7cc27084e50152)))) (q (q (q (w 0xfc42bf840683ef 0x2bec07d86dd08aa 0x30c46f83c30782 0x1b1c33b815b0182) (w 0x21fc09581a5180e 0x22943cc87bb11b6 0x133c46b88951012 0x30e1bb84e50be6)) (q (w 0x3ee15581b1139d 0x17cc267894f0185 0x395a061c37709ca 0x265c4f48ba31682) (w 0x1f740c883630d02 0x6463dd88a50302 0x8a403b80d51d39 0x169c58b87dd109a))) (q (q (w 0x6446a285c915c6 0xd4470b88390f7a 0x1e643dd8e230256 0x15420c8c5f315a6) (w 0xe9c0c88b031296 0x13942f984cf0186 0x230c1d940c386ee 0xcc450987bd1096)) (q (w 0x6045c285c90656 0x234438d82ab0d9e 0xd6443e8747139e 0x1ee40d38377099e) (w 0x30c46384e50f2e 0x15042178443087a 0x7dc2f9849b0aae 0x6460f985170152)))))) (q (q (q (q (q (w 0x3041fa812702b5 0x1cc4372866b0092 0x2fac12d890d0e5e 0x2784507857d157e) (w 0x1c4438a8e170cfa 0x342c10383510e36 0xe9c46882ef08ae 0x23340d3819115a6)) (q (w 0x228c46387970f72 0x30c44988c9100a 0x10bc221843d06ee 0x188c28b85410aae) (w 0x139405485f30936 0x1260fb858703e6 0xeb40c080fb1105 0x26fc67e85c906ee))) (q (q (w 0x2df446c8d6b0f36 0x13840fb80490a7a 0x7cc267849b09ca 0x1e9a024c5170152) (w 0x3b5c3958785034a 0x30e77788b28153 0x3ee5348df3134d 0x1ebc3e88e530d31)) (q (w 0x2fea093c86510ea 0x64647f87e71d96 0x1da20d2c4d30c4d 0x15620d3c77903e2) (w 0x1e843f3885713f6 0xb6411a874a83e7 0x96e22c8b2683ef 0x4da1b1cb9d17e1)))) (q (q (q (w 0x13c468d804500f2 0x1c444f089910896 0x1d8c20c84590aa6 0x1e63f287d50f92) (w 0x4de1b981f706e1 0x1ea20fbcb3b0311 0x11ac5a9440792b6 0x72a22ac4c70996)) (q (w 0x372c38680610272 0x33240d18c988ab3 0x2a0a2c9ccab1bbe 0x4e40e7467d9ac2) (w 0x1b962608a688d33 0x292a395c45711fd 0x25fc39b8d0b077a 0xef622b872d142a))) (q (q (w 0x256c09c81cb06dd 0xd8e5ce83630e5b 0x1e4c0d88b8d0fd9 0x229443c88af108e) (w 0x1a6609e86988e5f 0x113c22684190e55 0x1cc63ab898a8e57 0x215447f86f50f3d)) (q (w 0x62403c87dc8f3f 0x1c2c6478a330d12 0x54428b811d09e6 0x1fb63c188e28f83) (w 0x1e7e68d879f1bd5 0x203e09e81390ffd 0x1ddc20c8d8316f5 0x1cb242ac8dd11be))))) (q (q (q (q (w 0x844007472d827a 0x101e39684069107 0x1e6415580851975 0x213446f8c590fba) (w 0xc4400d490d90fe 0x39042b182f104be 0xaac5f58f3b1316 0x66c486401b8382)) (q (w 0xc4643f87dd0f32 0x2a2218bc3171c55 0x96a33ec2df0cfa 0x133c573425b8342) (w 0x22bc3b88a511726 0x1dc645288b309a6 0x215646f890b10a9 0x278414383171e05))) (q (q (w 0x1c6c38889ab0d12 0xc5e51980790aa6 0x63c3b8885519be 0x8a402b82d90946) (w 0x101c1b98c4b06e2 0x354c1cb81510e5a 0x6743b844078302 0x354c45287d70f26)) (q (w 0xdcc11488548e5b 0x7da42ac39702ca 0x98c1b989a9023a 0x21541e983d119ea) (w 0x236446e87dd010a 0x7de6a983970a2e 0xdcc66f8229062d 0x54428b818f02ca)))) (q (q (q (w 0x62403c4317872e 0x1c2c3448a331352 0x9341b940798f3e 0xc5c1e98079023a) (w 0x101c003872d03ee 0x354c1cb81510a2e 0x15dc51840798302 0x1c444f08a15121e)) (q (w 0x21743e881a31a16 0x218443784190a2e 0x546433887510e2 0x34ba0fbc60b1081) (w 0x34c45398db102de 0xd04588810f0302 0x21b4433815103ee 0x9040e541518aba))) (q (q (w 0x2b842f18cbe849b 0x1d443238372862f 0x10642d98627023a 0x1c4465a44078b5e) (w 0x133c47a89911956 0x191e0768c6a8aef 0x94c68583c310fd 0x191c00a822f191e)) (q (w 0x29c114804b1706 0x19642c8846b07b6 0xddc3678a1512fe 0x4743ad87510eb2) (w 0x17bc2d98627080e 0x106465385af0aee 0x13947168cd104f2 0x154c2b98dde814f)))))))) (q (q (q (q (q (q (q (w 0x1bbc3888ced0b9a 0x26442d78457141e 0x10642788ca70e0e 0x11ac6558e2d0aef) (w 0x3b9c0538ae119a2 0x150c0248151193a 0x88414c40a78a2e 0x1d2c66b8621136e)) (q (w 0x11ac2c885ed0452 0xe7c3a88659142a 0x16bc203862706ee 0x15746278419194e) (w 0x191e65f85ef1c5a 0x31643ee819b1439 0x366c5b1472d90fe 0x17bc20383770e5a))) (q (q (w 0x38b42f38ca70e7a 0x191c26784e5096a 0x3b9c053864119a2 0x204c29f8c9d07d2) (w 0x150c02481510aba 0x2e1c38940a78a2e 0x17bc2678551194e 0x15dc23585e715c2)) (q (w 0x32ac2c98cd11c5a 0x66c72045778aba 0x342a2c9c87f0fba 0x1b3c4bf85931b36) (w 0x189c1bb875b0eb2 0x2972203c5af080e 0x101c2f785e7096a 0x33447168ca70e7a)))) (q (q (q (w 0x29c0c08577002e 0x150c0a88517193a 0x29e2ae8ee70092 0x15640b4824d06e9) (w 0x2ad4203c2df19e6 0x1dc22acc55d1c22 0x1c3d487c1191e 0x6042ac84c1134e)) (q (w 0x3844544846b080e 0x54428b80a705be 0x29e2ae80490a86 0x4dc2acc16507a5) (w 0xe5c1b18db11272 0xb7c1a08bd88aef 0x29c1cb857700f2 0x544627853f07d2))) (q (q (w 0x157440985430092 0x3bd4708840680f3 0x1e443288cd0a86 0x262a053c55d0092) (w 0x145c43e88c71d16 0x54646a85af1146 0x231c08786f51095 0x5446a987db0f2e)) (q (w 0x233c46880a71062 0x145c03c88a310ca 0x275a03cc5430092 0x342a053c443087a) (w 0x126c57041518346 0x5443e74407892e 0x5464238857109a 0x15de1f483eb0a7d))))) (q (q (q (q (w 0x164e24b84a11cc1 0x1240fbc1f710d9 0x27a44da87ca8c8f 0x236c6ef801a8e5b) (w 0x544653860b1b66 0x1cb436486a50e26 0x81c64d8c9d19a2 0x16a4114823d1c12)) (q (w 0x11ac2f785f70bbe 0x6e5708cbf062e 0x262c61083351cd1 0x1b3c4da86451e76) (w 0x106c3f7884f1086 0x1c4c06980d107b2 0x38fc67b86f50e36 0x329c664873d0aa2))) (q (q (w 0x1cbc1888cd11b36 0x145c00d84cf09ca 0x177c65f401b8302 0x15dc00d441b95c2) (w 0x191c053843d0886 0x1e477384070a7e 0x594530800a8037 0xdbc1b881cb047a)) (q (w 0x32fc18b847f0bee 0x5961cb8b9f15c2 0x4742bc833706e5 0x1a244f08189089a) (w 0x1c6c38888531356 0x153c04286f5033a 0x32ac22b8cc90e7a 0xc5e1cb8c9d194e)))) (q (q (q (w 0x354c0c08165099e 0x145c00d8d450c8e 0x15dc03c8ee70a86 0x12bc1118e048037) (w 0x32fa0b2c4970942 0x3b9c29f8bbd0942 0x296c5f543378aee 0x32ac39a82ab1e76)) (q (w 0x128664e8c9b194e 0x8cc1ec87ef1d49 0x34c10385650b6a 0x21467b86f50666) (w 0x382471f898b1e76 0x366c1558cc90e7a 0xc446688ca7095e 0x128464e84cf096a))) (q (q (w 0x5c0c082291936 0x10f40538eeb0b4e 0x145c0fb83370886 0x19042bb80790092) (w 0x11a453042078036 0x32fc2fb8d0d1b42 0x3bac0c08317099e 0x110c21e80a70b46)) (q (w 0x81c3238d53066e 0x150c28b801b0c82 0x342a00dc0791dce 0x8a40d182831392) (w 0x106c2d487d10cba 0x60415588610a2e 0x11a103c8711a8a 0xcd419985750d26)))))) (q (q (q (q (q (w 0x3cec5f589ab0b6a 0x1e346dd871b1316 0x81c26784e50a9e 0x145c6a281810556) (w 0x21b443487f30b0e 0x2184438845710ba 0xaac32e8282840f 0xc9c0fe86d08623)) (q (w 0x9146fe8c011b26 0x26ac18881810472 0x8a40d18d0b0e36 0x19042d185a70fa2) (w 0xcdc221843d040e 0x21d442e886710e2 0x3b9c024851710c2 0x16a2103c01b00f2))) (q (q (w 0x106c5b380eb1b6a 0x5a453540fb81f6 0x3ec33e85a11b96 0x110c77385430c86) (w 0x164c29f80a7087a 0x13f207dc0790036 0x3bac6fe8dd51ae6 0x3ec32085a30b4e)) (q (w 0x164c29f8443087a 0x3ee00d8079040e 0x169c1ad82451801 0xcdc221843d0b46) (w 0x219c08781810b92 0xb7c1cb832e82d3 0x3ec1a08d9302d2 0x1e42a180490036)))) (q (q (q (w 0x36dc1508bea8037 0x3ee1cb84051352 0x11a0b4c01b1599 0x19ac4d581eb0d3e) (w 0xccc38d85b5174a 0x342c4c5832b066a 0x31ec46882ab1e76 0x145c43e88150f2e)) (q (w 0x235440288c90b0e 0x20c445188c705be 0x5a42c9853f014e 0x6c03c804910ca) (w 0x14fc0538831021e 0x21940b48593118e 0x6e02480790036 0x11e3d88a19110d))) (q (q (w 0x1f7203cc21d1071 0x237446f87770326 0x21f2053c8c70f76 0x3b2c7468169808e) (w 0xa5c03b81011dd2 0x40670b87bd0afa 0x33741e0807702d1 0x1b3c50781010656)) (q (w 0x1d1c664871b0e2a 0x1e41ae80a719be 0x133c272874b193a 0xddc1d0836507d2) (w 0x313c2ab8541197e 0x190c2ae8ce30d3a 0x15842f986470a2e 0x126c0b241018036))))) (q (q (q (q (w 0x4060808ab482cb 0x88a0b4cda11101 0xe741d08ebb03d2 0x17cc25381650aae) (w 0x9bc66141659e52 0x196c1d0823519f6 0x139478480170446 0x4043208f2902ca)) (q (w 0x40600d85f30c8e 0x236c0f881ad13bd 0x5963b3884d10fe 0x21f43d88be70fa5) (w 0x5943a389cf0e36 0x13941ae87671466 0xe846d08223099e 0x101c2ab8377073a))) (q (q (w 0x145c6a281810ac2 0x40427f85f30c8e 0x12d44b741658036 0x3aec1b282230327) (w 0xe741d0843d0b4e 0x129c2ab85410c6a 0x32fa0f4c6410be6 0x5942b081e90936)) (q (w 0x191c08084ff0ad2 0x1dea080c01b0be6 0x38744df8443177a 0x17cc32381010732) (w 0x4f40ba41018036 0xafc0828107039a 0x330c00b41079912 0x297417181070c82)))) (q (q (q (w 0x17142ae827513b6 0x18646828cdb17fa 0x17cc1d189bf177a 0x166c66a8da0820f) (w 0x29dc08384ff0b7a 0x2df42f9853d1a0a 0x2e5a083c3a3137e 0x8245bb8bfd0ab2)) (q (w 0x341453b81070696 0xe8c3c489bf16fa 0x17cc080853d0a76 0x372a080c01b0c8e) (w 0x3902083c70d00c2 0x1f5c4578187122a 0xe8455e416590f2 0x1f4412d876a83d3))) (q (q (w 0x145c437841910ce 0x81e024886110ca 0x2ef453b8bf514e5 0x17cc29e81bb16fa) (w 0x3ba43b541bb90d6 0x219c3e881b3024a 0x217410381bb0f5e 0x12428b886510c2)) (q (w 0xc920d9c01b0202 0x7a46fe89bd1ac2 0x1ac16f8e610aba 0x257c2ae41bb8be6) (w 0x35e415e8c7f1802 0xe9c1d5818114e6 0x219c2218cfb021e 0x6cc1a08b1d177a))))))) (q (q (q (q (q (q (w 0x4042f981bb10d6 0xc9200dc0490036 0x1267648da319aa 0x1240fc8cd7064d) (w 0x379c34a40498c82 0x3b9445541018c82 0x236c3df88cd0fc6 0x26d452141b380ee)) (q (w 0x315c77286810377 0x31241ba42078b0e 0x82632082df1512 0x1f143f4820711c1) (w 0x28440d9860311a6 0x8241bb829b00ee 0xd741d085870aba 0xeec3208cc3073e))) (q (q (w 0x81e59c877e8367 0x234c4588a9b11c1 0x1c2c34482068413 0x234c09281950412) (w 0x1a240c342079162 0xafe6c681808413 0x2102028c2d700a1 0x17dc77d43119c6e)) (q (w 0x27a451243178f56 0xcde2fa8222865f 0xd6e3df838510d9 0x1f6c3f28ebd0fa1) (w 0x28643d744078fae 0x106e432886110de 0x11a620c8e5b117d 0x12860c38a951c4d)))) (q (q (q (w 0x13f61a08d3b1639 0x280229dc07d0315 0x6fc4a2453f83d6 0x21415581570556) (w 0x15061858e20837f 0x14ea2a1c38f0c55 0x2d7422645578d12 0x158615c877e8ab3)) (q (w 0x25c22bbc51d11a5 0x1b722c9c07d0572 0xd5a2d4c4d709b2 0x24545e745b5860a) (w 0x14ea2efc9510b8b 0x34e430e4635819e 0x18d419346478676 0x1aac3a081eb0d12))) (q (q (w 0x62231ac0851942 0x2614226465b922a 0x19f616a8dec8cd7 0x216408782ab1115) (w 0x1882349c8e10a82 0x10e42e8469d8822 0x117438887370aa6 0x7c04f80dc8d57)) (q (w 0x1cb60c582850312 0x2494396807b0efd 0x19b41ef86ab1226 0x3cc26d86fd0e02) (w 0x68c771889d11de 0x150442c810f1116 0x173a079c8e10fd2 0xcd40eb825f14b2))))) (q (q (q (q (w 0x3904358832b0666 0x1b1c39b86ab128a 0x222c40e889d11de 0x23842a08859021e) (w 0x83422e8dc08d63 0xf1439089bb0d96 0x34c07c804b0c8a 0xa140c4828301a2)) (q (w 0x244c492892b0316 0x23bc07987a30d62 0x68c267881d113a 0x150442c810f1116) (w 0x1132079c8e10fd2 0x146c2a9420d810a 0x3cc48246b188a2 0x1dfc232809681e7))) (q (q (w 0x1e8c36580f70cca 0xcac1a383c513f2 0x23840d1854110b2 0x1aac6b185d0812f) (w 0x244c1998335141e 0x62c4fc89710d0a 0x29645b940f78346 0x227447780f701f2)) (q (w 0x23840d184cf103a 0x25e3f48905012e 0x25c332c4650efd 0x22c204bc90511c2) (w 0x27c06e8021089a 0x244c4f0818b0312 0x19b41ef845d0d56 0x25c26d86fd0e02)))) (q (q (q (w 0x150444e88ef0346 0x241477187e911c2 0xc0469f85048043 0x20541938097961a) (w 0x2384087818101ce 0x3762a088590682 0x60419380970649 0x21641a088e1021e)) (q (w 0x19942e940978a82 0x33c0c58685141e 0x3743d1819d012e 0x34b42be8b1d11c2) (w 0x1f342a088591116 0x22c42ab871a81bb 0x23840ce877f129a 0x133c3e684e50f46))) (q (q (w 0x186c04b80cf0fd2 0xd043e684e10b0a 0xf7e2a088591116 0x34fc6888c950a09) (w 0x150442c810f0302 0x2b8c56244db91c2 0x2dfc26d849d1b56 0x2384087818101d2)) (q (w 0x21646968b1d0682 0x7e404b44db8a82 0x23840878181064e 0x136c2a088590682) (w 0x25e2a08859163a 0x1dfc06e807d1161 0x77c1848bb50542 0x222c58e87e9012e)))))) (q (q (q (q (q (w 0x25e3e6854110b2 0xc9c06ec1091afd 0xaf467f8c951b62 0xd0404b83df03f2) (w 0x2164445810f0302 0x25e48288e10a82 0x152423181b31201 0x6ce04b854110b2)) (q (w 0x821efc0e90db1 0x1fa404b82b900fa 0x1a2429d877e89b7 0x241422b89270e36) (w 0x366c06787e91162 0x1f3404b83bb01ce 0x155e470854110b2 0x9040a28c63052d))) (q (q (w 0x136e26d877e8ccb 0x22c42ab84d909ae 0x1f3447080e70f46 0x155e482854110b2) (w 0x19b617483011a0d 0x21642ab8325064e 0x8ea355c00d0a82 0x19046ba8b0d028a)) (q (w 0x23c435582410536 0x7f40fc87cd064a 0x150442c8557064e 0x1c9c3e246ab801a) (w 0x14444808dc70a2e 0x8ec6ba890904ee 0x25c4788da30366 0x1f342af854110b2)))) (q (q (q (w 0x33ac336800d120a 0x17402d805f0efe 0xc9400686ab052a 0x155c19381fd03f2) (w 0x176470854110b2 0x254c0d9c9ed193d 0x1ccc46989010832 0xa444588bc70a92)) (q (w 0x157c04b88e100ee 0x21cc19282d5120a 0x7f402e81c91ae6 0x21643e68557064e) (w 0x145c18a42918a82 0x1524586863d11a6 0x23844588bc708ae 0xc941938905012e))) (q (q (w 0x21cc2a088590f9a 0x28e45bb82391202 0x321c28282910536 0x7246b98b0f05aa) (w 0x7f40fc88f100ba 0x1f342ab8325064e 0x1763f4854110b2 0xa463e680eb07bd)) (q (w 0xd214ac54110b2 0x75c326865f013a 0xcd4041825f0afe 0x14ec2e885d305e2) (w 0x283c1e183c50316 0x1c5436786890ce6 0x68c55d89270e36 0x1f43bf403588ae))))) (q (q (q (q (w 0xd426b84d901ee 0x207444e88ef08ae 0x25c3f4805d0542 0x1e8c02088b111c2) (w 0x33c14a87cd01ce 0x241447d854110b2 0x1741dd8436806b 0xd419381f9012e)) (q (w 0x1f1204ec54110b2 0x51409e8901040e 0xba4586823b145a 0xa3c19288f1001a) (w 0xc9c0fc809d0abe 0x1742a08859006a 0x2df207bc0970fd2 0x242427281170d3a))) (q (q (w 0x5d45e8817d037a 0x2e4057887313ee 0xf0c07b81c91ae6 0x9b43bf846514a6) (w 0x241404e850504d6 0xc940fc81fd0f9a 0x1fa40d18035064e 0x2384478805d0542)) (q (w 0x150442c80970776 0x21641488328806b 0x32242c2405d8a82 0x15844c183c4813b) (w 0x6c4195890508ae 0x25c47083470f46 0x22c42a08859006a 0x149c26c84da815f)))) (q (q (q (w 0x22c422b8d0b0aaa 0x25c47087a30362 0x1b344bf89050f8a 0x2bc1bb83b1170a) (w 0xd1419d85050656 0x216401a83470f46 0x2be04b88e10a82 0x1b4048808f0041)) (q (w 0x1d0c33180c102be 0x18b42a984350b52 0x1b3433c89b512fe 0x136426b8a1d0d92) (w 0xe3c0d5852d1522 0x23840d8889d11de 0x33ac4704021812e 0x32c135817c80db))) (q (q (w 0x130c18f8475052e 0x1bc11b800d0996 0x2eba047c549027e 0x234c04783fb07c6) (w 0x154c26785170a3a 0x23840d888f10aaa 0x843e28007012e 0x2bc48480410f9a)) (q (w 0xcac1a387a304a2 0xd41a2833b0a0a 0x86036854110b2 0xa8443983771b3d) (w 0x1b3c1e28bcf0782 0x6c419580210e36 0x25c47083470f46 0x141411b80af1212))))))))) (q (q (q (q (q (q (q (q (w 0x216401a83450676 0xddc25140218a82 0x6c454883c10f8a 0x1b604b88e10f46) (w 0x34406984d91d05 0x25fc29d85550aa6 0x1b436386cd1226 0x6f44588ceb0fd2)) (q (w 0x8402d80530efe 0x2274477800d0082 0xcec19583bb103a 0xd41a387a30362) (w 0x25c470854110b2 0x193a010c0af1212 0x136473a805381a2 0x154c0c4818b009a))) (q (q (w 0x33ac3f4844b0aaa 0x227447780151162 0x25c47081b1103a 0x1b1c4f0891300ee) (w 0x2412036c6cd12fe 0x134327408f8572 0x2462a9844b1cea 0x222060c54918d9)) (q (w 0xd41a387a300da 0x2bc484854110b2 0x23c3bf406d8042 0x6c4195806d078a) (w 0x216401a83470f46 0x1b604b88e10a82 0xf144828ceb1835 0x24ec6cf89010542)))) (q (q (q (w 0xcec282832b046a 0xd1c3d181b1068a 0x242404b88e1006a 0x21640fe806d015e) (w 0xba402e408f8a82 0x1b640fe80350676 0xa5a02ec54110b2 0x17411a808f04d6)) (q (w 0xcec28286d903fa 0x150442c8035068a 0x291a010c06d0042 0x24044da80c10aee) (w 0x172436487cd120a 0x23841bb8a39170a 0xcec282832b012e 0xd41a387a3068a))) (q (q (w 0x2bc484854110b2 0x176010800900da 0x22c406085771a15 0x24470854110b2) (w 0xd1c3d181b10f9a 0x242404b88e1006a 0x150442c8021015e 0x21ca047c6cd12fe)) (q (w 0xf145e782a11b3e 0x6c41958905011e 0x216401a83470f46 0x242404b88e10a82) (w 0x17602e806d015e 0x1fa409a80c111a5 0x1b1c49683610f9a 0x8d4439837f179e))))) (q (q (q (q (w 0x84004805d0452 0x141419580af1212 0x1e8c0d883450676 0x150442c8035068e) (w 0x371a010c09711c2 0x3ae40c540358282 0x1c00680ee80bb 0x23e0d187e880db)) (q (w 0x3ca057ca9f1e05 0x20f447084d909ae 0x82c63940f38042 0xa0c04f804b003e) (w 0x26ac0c58189050a 0x193a07bc2f10d12 0xa0c04f801f0096 0x24947818189050a))) (q (q (w 0x1c9200fc0851226 0x3dc1e1404b8426 0x395207bc6cf078a 0x3bf20afc6cf1356) (w 0xd1c26586210816 0x1552103c01709ca 0x3cc04280f70e36 0x207444e88ef0fd2)) (q (w 0x115c41e8693012e 0x1e8c48288e11162 0x842ab87cd040e 0x25c047854110b2) (w 0x108c5de402191c2 0xbfc08680ca811f 0x15c0be817b093e 0x4f4006837306e2)))) (q (q (q (w 0x3ce1298650812f 0x1532103c4571651 0x283c1e1859d06ee 0x155438d87150d9e) (w 0x273a105c4570556 0x2442109c51f0556 0x293c5574283855a 0xa561a283268523)) (q (w 0xb5616e80b306e9 0x379218ac2dd064a 0xec632081010636 0x172449d855f145d) (w 0x7f416e81c887bf 0x112a21ac327064a 0xb443f44378dd6 0x31fc38189bc805b))) (q (q (w 0x1c5450782008947 0x186c267857d0aa2 0x2b0451844c38c3a 0x14160a1854a89b7) (w 0x190403b8085057d 0x1874181863a857f 0x2a2c27b45278bfe 0x153621e842a8a83)) (q (w 0x1ddc46e8e3b0fb9 0x15861be8e668aaf 0x15de22589ed1671 0x128629584a110c9) (w 0x21343cc89fd1dc1 0x6b443f465f90fe 0x19b66fb83ec8cc7 0x2b8a339c19b1dc1)))))) (q (q (q (q (q (w 0x2dca349c34503f2 0x4e4747469d8556 0x1b662918b3e8d57 0x1ed2375c19b150d) (w 0xddc1cf83c1032a 0x12c625881868dfb 0x325a234c4690895 0x36ba380c6410472)) (q (w 0xa241e74721867a 0x79c1c98da90e42 0x1c8609286b68513 0x1dcc45b81a10fb1) (w 0x20bc08788b68e4b 0x1c9e39f8e7f1d2a 0x96a396c51d0aa1 0x1d9420d472f8832))) (q (q (w 0x1f6c2c787e48e6b 0x1f5c3e887dd0fce 0xaac35c458f8f4e 0x22bc45188ad0256) (w 0x4ae3da886110f2 0x360235cc39706e5 0x21413f47478606 0xe5415d8cc284ff)) (q (w 0xd2c6874765846a 0x1dee00b84ea8ee3 0x16d630c85b50c41 0x30723bfcc2d066d) (w 0x1e261558945010a 0x342a3cfcbc11379 0x11942a947a38a3a 0x1f0622b85548f53)))) (q (q (q (w 0x336a3e2c5ad17c9 0x120a3e5c1e30bfe 0x125e24b85010176 0x1f3a280c41909ed) (w 0x1f42bb47e98342 0x207610e8ea08aef 0x20be2868d130a1d 0x22bc66f84190aed)) (q (w 0x1d32418c77d11fe 0x16c14b474d832a 0x21566e58d6c907b 0x90c11a87cb1c11) (w 0x21660fc88ed10aa 0x21ce1ce83a115e9 0xc9242cc1f910b2 0x23b46d18af50606))) (q (q (w 0x31bc513488183f2 0x23fc51288d11ada 0x28e42e4855b115e 0x244c4c8818900ee) (w 0xc941958a910d8e 0x4741b387e7032a 0xe544448859120e 0x2166440839f0f86)) (q (w 0x2164445ca6b1ad9 0x2c3242cc88104ca 0x7f431f48818636 0x8d442a489d90b2) (w 0x18442a48b190b2 0x18419d843480c3 0x21640fc88b115ea 0x29a46b64061913a))))) (q (q (q (q (w 0x1d94176406180c2 0x3502176c64115c6 0xd1457a42c18582 0x245c1e048598676) (w 0xddc08e819b113b 0x33c1b783750fce 0x8d4030831d0656 0x1e841a0888910b2)) (q (w 0x15745444859868e 0x9041218ba51816 0x22c416a86da9163 0x234e42c80611baa) (w 0x1b6a470cc030c41 0x2302477c0e901d6 0x241403088ef0c0a 0x2e946b648c191a6))) (q (q (w 0x16c44548d390b2 0x1a02445c8c10482 0xe840c38907065e 0xc243e18af5032a) (w 0x23fc08e813d11a2 0x22bc1ba86651a0e 0x2164067829b0b92 0xc843f388c10482)) (q (w 0x222446981f900c2 0x47448b432f9116 0x1f0c0ca83750786 0xa841358af506da) (w 0x9040678377065e 0x18419087e71182 0x215444488d303f2 0x2bd2030c8c10482)))) (q (q (q (w 0x1846d48d07153a 0x230412088d303f2 0x285c3f5406190b2 0x1ee456887ae865f) (w 0x4d4438436d8f4e 0x1bc443f47b991a2 0x215623d8e208de3 0xf52140c2ab0501)) (q (w 0x19a61a08b3d0cd2 0xa22390ce530e41 0xe5472e42898672 0x19046d482bb046a) (w 0x35640918e9a90b3 0x230630180209117 0x1672469c46b09ed 0x196c1e146538ca6))) (q (q (w 0x119453a81888cb7 0x10dc2e848f580f6 0x194e3298e40886f 0x32ea104c0d50411) (w 0x21422748fb8662 0x6d45d283b69203 0xcfc4118d2f03f2 0xae448d8b38867f)) (q (w 0x111c5de866c920b 0x1dfc23380ef00be 0x156c01380890b86 0x1a4c14c82971a8a) (w 0x311c19f816d02de 0xedc1da8d431a5e 0x1d2c0fc8327016a 0x67c2c940899416))))))) (q (q (q (q (q (q (w 0x145425c8a5e82db 0x2e9c46a84850a22 0x34bc3e38583031e 0x5b444689731616) (w 0x1fac02f878108b6 0xddc03b802718ca 0xd6448380b5019e 0x240c320836705be)) (q (w 0xa6414b88b30b92 0x22416f88e10442 0x282c3a581f9064e 0x22142c987788113) (w 0x1f7219fc8c117fe 0x1d5c3eb844797ca 0x133c0678c8f067e 0x121406e8d2e890b))) (q (q (w 0x8844ea83770afa 0x238410d832700c2 0x61476289fc81bb 0x1d6c3ac868912fe) (w 0xbb43828d510c56 0x144c1cb837700ee 0x43c337405f80be 0x17c04441858302)) (q (w 0xd941b38c65030a 0x34441e78a5f1b56 0x29841108583031e 0x33c16982df03ba) (w 0xc7450580270642 0x17e58e85ef1a5a 0x17c3a58da90115 0x17e18e8a0b05a6)))) (q (q (q (w 0x21c02d8b971789 0x1d2c4148da904c6 0x282c01382d305be 0xb7c0c24087863a) (w 0xd9406e808885db 0xbb415e8db11a22 0xb7c02f808703ba 0x37ea02fc31d05a6)) (q (w 0x18fc043c377067e 0x16c01380cf05be 0x9e030805f191e 0x16141f1840f07fd) (w 0x17e16982df11c2 0x2292044c4bd0ef5 0xb7c3e640dd8a76 0xcfe60a80eb05db))) (q (q (w 0x2d945f085dd036d 0xffe1d08ecd1a22 0x2342242c7670e91 0x6743ce41918322) (w 0x3ab2289c7e311b6 0x1faa2c9c3c3131a 0x1f943eb87e70402 0x177613c85ca8b87)) (q (w 0x311c14b8365079d 0x1e045a288b28cdb 0x3ba382c9070f4a 0x2c223a4cbbd1782) (w 0x23f43df8779071e 0x12946f1477b910a 0x1fb471844a59dda 0x237a3bfc87f11be))))) (q (q (q (q (w 0x9c19f42198432 0x1d243198e1e9053 0x1d2c11086210c36 0x18fc414866504d6) (w 0xb7416f81450a92 0x282c19f800705a6 0x33c043463f863a 0x282c33682df00c2)) (q (w 0xc8416e82d3063a 0x230455d87e2810f 0x133c5ff80a708ae 0x37ea332c2210c42) (w 0x2ffc05384571732 0x17c137863d0a2e 0x2e7408e86650e96 0xb4c14b80871a9e))) (q (q (w 0x282c0038321019e 0xcfc1208061063a 0xcfc01382df0c7e 0xc8416f83de804f) (w 0x26a40134087867e 0xcfc00380ef010e 0x1264243402785ba 0x9e0138180810f)) (q (w 0x9e01380e705d9 0xc740c783d1191d 0x5f400b80ca87bf 0x160c2e58b7d0c86) (w 0x25a243ca0b0c42 0x17f424387490a7a 0xdcc0ee805719b6 0x1c5cf813d0476)))) (q (q (q (w 0x91c55740979416 0x121e21e84430b96 0x121c31e85bb0b95 0xf841f380890c86) (w 0x1efa243c0070e92 0x273446687e31dca 0x28cc053c0a71182 0x3bc2a4863f97fe)) (q (w 0x172c332c643002e 0xcfc00382dd05be 0x18fa336c02704f2 0x19b2414c373028a) (w 0x9c13c82d3012e 0x19b618e82dd067e 0x2f542dd86c10e95 0x17f4310863d0cda))) (q (q (w 0x9e416984870c3a 0xb7419f8a0b004e 0xa422fec31d05be 0x18bc4148291848e) (w 0x17f450584870c3a 0xc740138279012e 0xb7c19f82dd05a6 0x160c298863e8cdb)) (q (w 0xa44336836b0476 0x187431085fd0c5e 0xb7416f8097090e 0xc74505833f05a6) (w 0x23f204bc02704f2 0x23044e68d6d0986 0x145c7768bff0cde 0xb7c04b831d07be)))))) (q (q (q (q (q (w 0x43424f80ca890f 0x12940be817b0c3a 0xdca086c2d305ba 0x121c09e810d00ae) (w 0x199418e8097067e 0xcfc00382dd0b96 0x15e16f802704f2 0x1f5c43c80c312e1)) (q (w 0x1a145078a1a8187 0x22940c384d3021e 0x4363eb88af1166 0x1dea223c4470fcd) (w 0x30c26784471182 0xf9c3b38a3314ae 0x8842c185c7079e 0x2abc2d6805f03ba))) (q (q (w 0x91c5cf837300c6 0x25c470857d00ae 0xcfc06782d305be 0xf7c013831d1416) (w 0x22240b083c280af 0x244c50786c70b9e 0x2abc55a40978d0a 0x103c21e84430112)) (q (w 0x187430d87490936 0x22650580070c66 0x30e00b854901dd 0x30c3218b910b95) (w 0x21c30e40c3800e 0x2b14176408797d2 0xd9404480c3010e 0xcfc013827900ae)))) (q (q (q (w 0xc7431082df05ba 0x157c2d2863e82c3 0x6141dc42ed8c62 0x1904176805f03ba) (w 0x224061861d02c2 0xd9416e82d304f2 0xcfc18e802700ae 0x3cd43e9416185be)) (q (w 0xbb63f387d70fba 0x237c3e18a8111a1 0x317c0ee805e87bf 0x9e40c2831d00ae) (w 0x21fa0c2c2df004e 0x3c0c05789131c86 0x229454088a28887 0xf7e1ef84430f6a))) (q (q (w 0x1f4c3d382130fb5 0xd741ef87e70fba 0x58426781850732 0x2240618377019e) (w 0x9c13c805706ca 0xb7c16e831d067e 0x1f7469182ec82c3 0x84e71f8bfe830b)) (q (w 0x23043638e411109 0x84a176cf031226 0x22cc45188a50a3a 0x323c0c28d6d05da) (w 0xe5c1d188e10afa 0x33c16980c302c2 0x15c1b2808906ee 0xc7419f802704f2))))) (q (q (q (q (w 0x1f72013c2df05ba 0x27b448040579a46 0xaac2c940899e06 0x1f4c3f587db0187) (w 0x228a0b0c7e70fba 0x22cc45288790186 0xe3c0b040c3915e 0x5863e987a70fd6)) (q (w 0x23620c2cca910fd 0x360c46f42138fc2 0x15c39842dd99be 0x1f5c3ee87d30fd6) (w 0x4f4508433f8fce 0x28b413b43df828a 0x127213bc641048e 0xb02080c1010762))) (q (q (w 0x15ac5058b0b0636 0x904080804903c2 0x190401382d305be 0x1d2c46088e68093) (w 0xb4c16f8327068a 0x40616f8881004e 0x4040ee80071405 0xafc05340498092)) (q (w 0x1f345ff87e30a92 0x29e10881e51182 0xc9c053855f04ed 0xb4c16f81010092) (w 0xd1461d4049804e 0x9c16982df0e96 0x282c1a38d4c814f 0x77416f8bc48203)))) (q (q (q (w 0xd041ff421190b2 0x84442c801703ba 0xcf40138cc68423 0xb4c1cc89bf0e96) (w 0x282c05342bf8422 0x84610882bf0682 0xa2614481f9054d 0x5c3348d7f17b1)) (q (w 0x393450589c10512 0x1ad215fc3410422 0x271c56b880b021e 0x29f414482bf0732) (w 0x393450589c1064a 0x6a108c2110682 0x1eaa144c6411b2e 0xafe40985e709f2))) (q (q (w 0xaf40fc833d15c5 0xb4e2b982068583 0x26bc274433d97ca 0x35942a943b1831e) (w 0x23f2221c62b07ff 0x152430485450a5a 0x17bc2218ce1127a 0x12ac22644439a0e)) (q (w 0x1a044da8442888f 0xddc69889130e22 0xa641a08d3f0762 0xaec3208bb504ca) (w 0x1f1c76987ea8887 0x252c60c448790ea 0x154c69488c10c12 0x77476987e31266)))))))) (q (q (q (q (q (w 0x28e403b83771a62 0xe2224dc52d0c82 0x62443285490c12 0x126c43687d118ae) (w 0x190451c8077090e 0x15121c4cd3f1a62 0x1ebc3d38e150a92 0x190451c80770712)) (q (w 0xd045da83b11a62 0xe2622182bb0422 0x3b421d8c75d1a0d 0xec450884438c12) (w 0x1dc7698681136a 0x1eec0c787dd11b6 0x2b8c1bb8a3911c6 0x2ed469f8d3107aa))) (q (q (w 0x219c15d86410682 0x341a1c4c2110712 0xce41d8c8c30612 0x121e1c482c11c46) (w 0x231a24dc9a11149 0x110e3ee849b0886 0x126e0c788df11b6 0x126a221c18f0885)) (q (w 0x35a41e887770542 0xb047118339090e 0x121e10888670712 0x35e224dc3b107a1) (w 0x127e19c83250602 0x1dc423c810913a1 0x12962a4892f17ea 0x2fd2255c49f1182)))) (q (q (q (w 0x127c460892f1546 0x13a628e872e8987 0x130c260892f1181 0xe32255c49f0956) (w 0x28fc2ff84bd0212 0x152425287cc871b 0x24c43f18043119a 0xe34255886d11fa)) (q (w 0xce424382110796 0xe360c7849f019e 0xce41c683b1079d 0xa9a1c6c3390936) (w 0xe241a08a0b0582 0xab422142c1871a 0x219c3bb88df11b6 0xb041088181021e))) (q (q (w 0x43c25e83788713 0x298467f8215064e 0xa9c16081810712 0x2292153c3411416) (w 0xa0c3bb43799cde 0x2ec435d86a70fba 0x1bbc5ca4283845a 0x3745da86850c1e)) (q (w 0x1ddc6c189a90752 0xd043208b65036e 0x229404288df03ba 0x152445b80d70302) (w 0xb0400b87990fba 0x19544d4837881bb 0x1f7409a835f0d7a 0xa0c46e80dd118e))))) (q (q (q (w 0x60446f8867002e 0x2cc20dbc2110582 0x350c47185e10c4a 0x145c0f5863d1c9a) (w 0x283c3538ad1050a 0x1a04342841513d2 0x155c1bc860f0b4a 0x9bc150818f0c82)) (q (w 0xf443ee807b04c6 0x60443388df0682 0x2ed43bb82110582 0x3c12141c2a706ee) (w 0x229445b88dd04ba 0xa0c463854901ba 0x63c3bb87dd00f6 0xd040c0837707a2))) (w 0x1e641088867054e 0x6ec2c1002e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948624),(11,14966702233),(12,2535548817783202240660741470543901),(13,133605495619799),(15,8377647825138995449960361045000223),(16,1982578),(17,12885844032),(19,102816619585687),(22,1004408282301333551),(26,68916852234211894783967389),(27,2914887322415409610766),(29,65289410570967669760229511),(33,309514329630138465305336471574),(35,38883813485617791311710777597212483598),(36,9298163418683137220747),(37,31738066224965565326655522),(40,8965946382771606093992),(41,1012654900665982928595003195398),(43,138553095594014),(46,14508844018487257410486286),(47,9298001287447284441256),(48,102816619552880),(50,119859250946183),(52,8043627195683594010770),(53,1139544311555645623),(54,117657945956491),(58,1094502268035072179),(60,139104529817769),(67,1089990970752565394),(68,23879015370789649801011222),(69,1425551),(70,9335110971468977643707),(71,8670996655769617359051),(72,2158003661430264906565246617357488003359393888857611157510),(73,517249969260297448407461202620828797698114),(75,710653751960696344657049026592),(77,139104530170044),(78,1049460773397790870),(82,52174511276858908223245567086349860904),(83,9298185936681274073260),(84,105563586494497),(85,127242468005662085500534803),(86,8117414157133615882380),(87,279803768576604364068803043350),(88,954879131560116373),(96,986406528176251014),(97,623987673341072840585403293728),(110,8228117152219936849981),(121,123616354638624696568184866),(123,71946493676246668789299004826024402958),(125,319903145665030648619228295298939544633423),(126,240188176272882659873069162527),(128,15369683127),(131,1094478076094898315),(133,6863008500583537827867),(134,5111746631370800026246588049604630),(135,106115153797167),(143,14631485530),(144,9298122867041077305433),(147,623987673119892057884872532000),(148,9298230999063343480966),(149,579421831927114445545112199182),(155,73450656103665879947215002),(165,119859250954395),(166,7822338331537795268742),(168,1585367130567090230),(169,1277985),(171,23878388113937700028153887),(175,1072111387911702669827462397966),(176,623987673341253005460346503198),(178,58031317303819517389127702),(180,9335147001362890719400),(181,12885426231),(182,34155069282443883503075345),(192,1425454),(194,864776898751496253),(198,76471421108183664084525225),(200,4746623636264338460439069143048206),(201,9335146998616595030194),(204,85772107784223),(210,14020579407059326042190),(211,100058712563728),(213,4612122915974116999197),(214,10201079841),(215,12886147105),(217,10588940058398791647246),(219,67404735710981874384338994),(220,1099011915513610422),(221,15385719593228898517052),(223,34155069282441135797829663),(226,8929093428670369226921),(227,29922832695026112912244742),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(244,9335147005211651268781),(246,2089335797133173826439968242941962),(247,968375086297178265),(249,55011733107093034760405006),(250,10846928735012546469894),(251,12483739706),(255,100067236446375),(256,111225787599529900205940815),(257,8781469930986696687784),(258,100067236438150),(259,34155733468823776454246414),(260,15975128083406243708953),(261,42041784819369028507202486142413168672),(262,12322785372643577421855),(264,122608500039863),(265,15369502753),(268,117657945636953),(273,16376332457),(279,163425616307353245215308726278),(280,10994736874783114616842),(281,14508844018487257410519054),(285,76472970648196653763477643),(292,837765199746654346),(293,1053944579064430763),(294,842269349062525062),(295,71939720181063231424790694),(299,1139516820879220912),(300,212523165492200682788326650029407069528578917757329434),(301,3579082724901046706193),(312,41875144472763757057525538908229812372),(315,9298217483321826828427),(317,1059696320886729280101571313679),(318,130845172359183),(319,23878683261842879380979743),(320,11142342363015744405542),(324,133605629862103),(328,599234314308446429700265574539),(330,100616656699542),(339,1004408832058097836),(345,786519),(351,9003105606939493245142),(352,122608500007087),(354,65289927314005407328051336),(358,1072082975572320985181528924174),(360,11289920813158069854226),(361,279806186981727002874874167310),(362,842273747041968275),(366,81),(370,837769598330101906),(371,9335147000265929572564),(372,1089973376486105234),(374,4908818527213859088539534682742806),(375,981883686357368922),(377,10201489432),(379,63140865383266934065693321275441217602),(380,128150416794022560659816468),(387,121508719665298),(390,6368958896100940945220405467365416),(391,16913186940),(392,56221765911502119319756832),(393,684603224963620951),(394,842274297670353043),(395,601707776203323071161389383848),(406,1490960),(407,76170960693835117894164510),(411,133605160034473),(414,279807093676091713846755196942),(415,76170960693838409114058782),(429,837755300987322429),(430,12886179873),(433,8965964399368870273158),(438,104580127014836859749089308),(449,1032515439619671655611281924127),(451,1491059),(453,119857237680263),(471,76472970675220451356410024),(478,7362824205291480153206371719323709),(479,19647258430254539801411598),(483,3529419076617651189518803168133151),(484,119853277724753),(495,1135009920837574749),(507,12027736550504451858438),(508,65289927079803932852248712),(511,12987642803173852938272),(514,1022423230030520473),(515,579421831705618373486196416542),(516,8966144560948835467414),(525,4746623645332425715597820526059534),(526,12986944727638216015902),(527,20771479611373918284407259527203119136),(528,12175328519691929477130),(534,8634076146023963771018),(538,6899911046515867697290),(539,34156139261164601313984526),(541,824254950418882710),(543,1071985919098724522),(547,12322825909438941618190),(554,4503229787092939360284676012457998),(559,96723363430780763346690080),(561,8670987650767372263578),(563,209),(564,100953939977868385563828238),(566,57491443542417847953778846112267059206),(569,12470512451469814947858),(578,166039141081130),(580,309519165923766794971609792538),(583,710651029405472784137509625887),(584,3579078221848289452046),(586,1026940026213728456),(587,121510397894811),(590,1135040159353831591),(592,86446239720617418101612566),(593,76473524235190092426576023),(596,29319845736439718850330655),(599,133604757168309),(600,10551929468961325047834),(603,105557411618831),(610,564567761230167837053526679699),(616,34155991763778151293124625),(617,128651249950798),(621,106692315775975040398090319),(623,1026940026482163865),(627,9298248986526368587956),(628,37782879903088132489469969),(638,7969943805479257301142),(639,1139544312159944886),(640,12765628834200420999194),(642,1004420377198420115),(644,7084234324779578548257),(649,10201382945),(659,139102986633397),(661,86446239585456102966550550),(663,2515266406971510306941989988876316),(665,1026942225773822109),(669,10551893412126692392977),(671,50474424068028620913950734),(672,1292583126337929242),(673,14020088509750529499165),(674,14362574876),(678,121510666264714),(684,827011049595584393299989028878),(685,16040878255),(686,1917155),(687,1982691),(688,227808473021317092718367973402),(691,8191327264457543311495),(699,24181431311140196295327761),(704,1621353597059530792),(706,15638003880),(708,942176),(711,8634058113479887552542),(715,14362140768),(718,111225344855148633803726895),(724,123314123386405014953541657),(728,102266997989527),(729,309520072839559989372977274906),(730,8560262133286075433112),(731,1058467971176259681),(732,307042076882487431396084695084),(735,8929282590301354418349),(737,13577938674006167920670),(738,10588994084000791724064),(739,138554371571884),(750,16040935471),(751,309512515282083774287235506190),(760,1675403390463148084),(768,7895909108658951888924),(775,1071985917487882413),(779,1876150),(794,250478230436384089981877696714356117725201),(802,14351864145614343323654),(803,118759538204838),(804,58034047588597604995686431),(805,1094498966614499475),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,279807093454649707523289243680),(810,3514655),(811,3547451),(812,309519165923766794971811274812),(813,19647258394216945615585294),(814,102258474082319),(815,4422040717583030599662610818531359),(816,279801954855811037397201969169),(817,105563317600289),(819,3514641),(821,1364634672860545038),(823,1982560),(824,3449113),(825,2398346975798534291481),(826,106392187177829944342790176),(828,3416349),(829,712720),(830,968375087236817043),(831,3023135),(835,134154848501913),(836,3547423),(837,1139544861378617517),(838,14499591248083033849922),(839,3187015),(840,106390084321065885076029457),(841,1004403334030155945),(842,8228094636420488282251),(843,8412584596254762442891),(844,1022419930287661190),(846,34155991687204313848209440),(849,750248187656341085507639566350),(851,3481903),(853,601707171445247329423250923675),(854,282280554095039643588122443799),(856,12986944727088460570656),(857,2629943),(859,10551785325185745502233),(860,869297543829495962),(863,3121467),(865,3350845),(866,80273610948675),(871,3547457),(872,828762946549137542),(873,10551974491763392094230),(874,80273610948638),(875,80273610948710),(876,1032515441575152628214060523546),(877,80273610948720),(878,15052993570294320398402),(879,702641815480746012),(880,2069018727022511956627962493747206),(881,1053922586415644778),(882,73450471757835527735664806),(885,10551929459065653248025),(887,3481935),(888,864774695634083871),(890,279803768724178321057532600345),(891,76170960693838416429187131),(892,9334921798841869369497),(894,792338753787481616352167788575),(895,247614909629780805311978291224),(896,8670987650767506497709),(897,9335147001365508333783),(898,9297843628467661561882),(900,3514715),(902,1094478076094898330),(903,3579064710499651502097),(907,15638003879),(908,264946977058590268120166260767),(910,1139544311555612853),(911,3383655),(912,37782289539703984942719001),(914,14362001441),(915,963872585376014422),(916,3416427),(917,100953939450947229094297614),(918,12987070831177367224352),(921,8670987650769452613770),(922,579421831705618354792619565070),(924,1292566082363932698),(925,1360165705768886314),(926,12215058456),(927,117660630597718),(929,35365286459720864111280180),(931,15570804917),(932,8412692690891015602310),(933,1026919683100868776),(934,11806208973589243486237),(935,9335147005764158841032),(937,14362787943),(938,68915892990009263676293288),(939,128651249950750),(943,896339318646545811890508259356),(946,1071962826737049773),(947,12885303343),(952,133606233612469),(959,111230473617506906588053551),(961,128651249950816),(963,684627416971264024),(964,279798327561762288056119066655),(975,9335147001364501430425),(977,106390084321065885076414496),(980,12987016787981905428497),(981,9003105606939157643476),(988,981886980864598043),(990,139104529875111),(992,12987016787981637378080),(994,71633024244755130426712096),(997,139103925928117),(998,1982678),(1008,125906967076897),(1012,819708462119526417),(1014,138554169466976),(1016,819735405792378934),(1018,837749804301860922),(1020,864771402066083904),(1021,34156139261156903793066016),(1022,986391133134307406),(1023,80273610948686),(1024,1026919682631073959),(1025,963869287847886934),(1027,981864992377716826),(1029,80273610948704),(1030,1562766664964194318),(1031,842259452384034894),(1034,118209782366361),(1035,133605831123122),(1037,24181431311140196295327758),(1038,1026922431947088043),(1039,15704416362),(1041,1135006073687965820),(1043,9298140900131283918875),(1046,139102717935797),(1047,67103500542408130997485714),(1048,70726292955027511441612826),(1050,8965959894120512471208),(1051,102265051004955),(1052,139104529875121),(1053,14020354227077420752956),(1054,6494042137350181707915),(1055,71939757254709658328088714),(1060,309514329630138468605683433497),(1066,120410953375926),(1081,1139514622124294256),(1089,8412557569709195894923),(1093,37781108803954885181751310),(1102,19647258430245742634549270),(1112,73449143452635238231269527),(1116,8191322758107996020886),(1120,1982567),(1121,103916131229862),(1129,1558361475654434842),(1136,1135040162575089844),(1143,968374535333167216),(1146,2292179709579346624818027962777617),(1149,19647073926776208520060942),(1152,12322780866295170981919),(1154,279798327561780294207553093649),(1157,95665095704625),(1159,12322934001327489499206),(1161,3383583),(1162,2629919),(1164,19647258394225192691089440),(1166,1292568830941724704),(1167,1139544861848600780),(1168,837722313356206107),(1169,1094495120471548102),(1170,3383599),(1172,1589788262728417302),(1174,3383611),(1175,133604757135541),(1177,6510223390),(1178,100617260703894),(1179,1059731987518848873676346228762),(1180,8412584591307564245127),(1181,1058448728514674830),(1182,9298163401634934923350),(1184,828762948495417479),(1185,37783101309046414865981457),(1186,11806425149669892284448),(1187,981870488190722141),(1188,14206428078128464511811598),(1189,874059421176295198406792937531),(1192,10551947470165694996494),(1193,86441775180659589822799886),(1194,11142315338119512449038),(1196,532513),(1197,1094477525801844870),(1198,109413085282471),(1200,1094495120471548039),(1201,10551974489564368805902),(1202,11806749426435853090841),(1203,139104596893867),(1204,19647258443766438262210586),(1205,725165861937872960),(1206,127557778735257),(1207,139104530088114),(1208,19647258394216945615552526),(1210,123617277192009961460531234),(1211,3121505),(1213,963850593868234838),(1214,999917328870719511),(1215,3514721),(1216,2892097),(1219,1292601820317581404),(1220,1292586425543950368),(1221,279807093454708262015361998880),(1223,34156139369260889183739936),(1224,3383643),(1225,2892123),(1226,104580717454738217274826811),(1227,3416379),(1228,2580767),(1229,3121499),(1230,1134987379708313724),(1231,76169447916704787734986908),(1232,2292167328366708793777896890294289),(1233,810742502202212376),(1234,16980418780),(1235,8965959893570152480902),(1236,1245217),(1237,3547439),(1238,589328374592813001318297878667),(1239,869290946961080477),(1240,138552827887740),(1241,76472970805842434749710536),(1242,3416445),(1243,1094493469056270503),(1244,981834202091872271),(1245,14315123807345938333762),(1246,139104530137272),(1247,16980418748),(1249,133606032556210),(1250,16309330098),(1253,8043618117555973234715),(1257,824241204979908742),(1260,824242854582894622),(1261,139104530219186),(1262,8929075414271926919334),(1263,19647258394225192422604814),(1264,3383631),(1265,2892111),(1266,1589814654229069838),(1267,76473524226176294021570712),(1268,3416411),(1269,139104530268376),(1271,24181431293125797785845777),(1272,1134992872366907451),(1273,29319661219454985995280398),(1274,837755299443515453),(1276,19647110820264355939139598),(1278,981870487116439579),(1279,16309330130),(1280,14508844000472858901004302),(1281,95668787273862),(1282,1094502817254269082),(1283,102265051201563),(1284,7121285486199667286183),(1285,1876152),(1286,842274297670213779),(1287,3481969),(1288,138553096110173),(1289,1071985917487980717),(1290,3383659),(1295,981884780365078567),(1296,102816753819802),(1297,19647258443769736931311642),(1299,1753200),(1300,19647258394225192691040270),(1301,71939720181062681064751242),(1302,1071985919098314891),(1303,1071985919098216587),(1304,109412398870107956041179215),(1305,385039),(1306,6442835983),(1307,3481963),(1308,1071960626908471438),(1309,869293696008708198),(1310,8781713157805120503947),(1312,1139544860908855483),(1314,837769598330101899),(1315,14020088508102268911676),(1316,1094495120404332698),(1317,13577366650333239574576),(1318,999917328870465671),(1322,8634076146574324023500),(1328,118760209195168),(1329,824256600021844102),(1330,828762948696866863),(1331,58337054090517623562469515),(1332,1094477526070509718),(1333,1094477526070542490),(1334,1098997620519927976),(1335,3023201),(1336,8966117539351138853014),(1337,837768498281513018),(1339,134154848641193),(1340,999917328870744214),(1341,100059182391311),(1343,8965959893569615552647),(1344,3579078226246335963158),(1346,999919527894032538),(1347,10551929440923711389721),(1348,1094498968359362743),(1350,2028466290842674116885172300431366),(1351,76473561169208987493032109),(1352,11806479192865420607517),(1353,13356005721448725102666),(1354,10551947470165694996502),(1355,869298094524833945),(1356,264946977058585753522872246294),(1360,29319698112917294823981070),(1362,10551803340134145040406),(1363,981834202629136455),(1364,12765709902292852490266),(1366,29319845736440270149648410),(1367,1090000867967975594),(1368,1099011914909311159),(1369,13577312604388663763017),(1371,1589814654229102662),(1372,29319698112943136233275424),(1373,29319698112917294823981078),(1374,8966176069101918019757),(1375,13577312604388730871887),(1377,8966176068551893532811),(1378,1049460773465284818),(1379,97318457368710),(1380,16980312277),(1381,133605831123154),(1382,14631223386),(1383,7969961829224554872966),(1386,8228072111824878878862),(1387,103366643605651),(1388,968375086834065561),(1389,309517654212968340240143351840),(1390,9335106468968929001672),(1391,8966176068551625236614),(1392,999917878962176200),(1394,999917878962176135),(1395,34156139337730741036646417),(1396,68916963058801972490772634),(1397,1099011914238410933),(1398,869295894964699288),(1401,1134992875521319005),(1404,1094498968963309715),(1405,123616834470152191827386402),(1406,139104530301148),(1407,109964518949047),(1408,127557845835945),(1409,85772108308513),(1410,1288114707726852110),(1411,828762948696916136),(1412,2398346971400487747601),(1414,1135040159353823399),(1415,116010826260627),(1416,133605830877365),(1418,10551929453568162258958),(1419,1071984816164249742),(1420,282280554205729115229634494482),(1422,134154915684535),(1423,8670969634721743126733),(1424,106392334751782534019235872),(1426,29319845686895725909377038),(1428,29319698112943135964528654),(1429,134154714284185),(1430,8191340772507713495179),(1431,8781713157805590659276),(1433,9298212975316300472413),(1435,851278747542053002),(1436,10551893412126692425745),(1438,106115490046112),(1441,34155069322960886986653713),(1443,1139540462862344379),(1444,1026942225639629000),(1446,289712427268365146958739079202),(1447,8966176086144348250251),(1448,8191340772507713200275),(1450,34156139369251542462447686),(1451,61151262720244241241677378726547546126),(1452,1139544860908806301),(1455,601710798259604159010306146443),(1457,37783211944481459865616416),(1460,1288114707726852118),(1461,133605831139541),(1462,851282596369686674),(1463,999917324843294803),(1464,14496473145),(1465,34155991687204313848217632),(1466,12765709898993713274909),(1467,1067478468093370536),(1472,70427898814747242860322966),(1476,73148203422957272563351750),(1477,37783211944482009621430304),(1479,8966104026352293486731),(1480,8670969634721742938251),(1483,1139516821147566234),(1484,29319845686869884500394006),(1487,1058449279075721355),(1488,1134992874514653262),(1490,1094477526137757862),(1492,12952395806),(1493,12987070831176628568093),(1494,2150183021712667094620374800023562),(1498,106115490046128),(1499,37782916796570231252451357),(1500,73146875099735434166681735),(1501,86747216522172054309928992),(1502,125358889951436),(1503,1099011913835520147),(1504,125358889861273),(1505,1139516820879220896),(1508,9335119983616638746824),(1509,127557845917849),(1511,11806479192865622130720),(1512,11806479192865622065184),(1513,139103791669429),(1514,1139539913106481325),(1515,71032620132100024831377546),(1517,6774874518287027935400158346993738),(1518,86446239720557494717898774),(1519,842273747780214938),(1520,130304007585960),(1521,7708093149182888012823166202634266),(1522,34156139369260888915304480),(1525,34155991763780352463994912),(1526,15680196381248863199246),(1527,1589821252104175642),(1530,133605159788725),(1531,1139544311153000629),(1532,2974031),(1535,1982542),(1536,1022435325195247754),(1538,986394433816969373),(1540,9003105606937009897652),(1542,124807120543915),(1543,57128644878783260614418486),(1544,139102986346675),(1545,1058448728716075162),(1546,842273747645841542),(1547,309514329630138468605683433504),(1551,4549806655356813774617112663118893514687528970),(1552,114859759342597481028821024),(1553,117269494144196338226946082),(1554,122407096840658888262115334),(1555,11806208973589042167833),(1556,73146875104243433854058664),(1558,133605831155925),(1559,1058449279075868826),(1561,981904030141407378),(1562,133605830647955),(1563,282280555164973319511150526504),(1564,999920078253801619),(1566,1589821252104241226),(1567,29319845736440270149992480),(1568,1094478076094881962),(1569,9335079440773021106345),(1570,34155733468823776722681870),(1571,68915892971992665942253714),(1574,601707171482019217629267410998),(1575,133605830910133),(1576,846779546028318867),(1577,1855536378965327904),(1578,66498447071048940483936394),(1581,1441255788969852960),(1582,3732416480631746550397719739105311),(1584,9298023808193931911324),(1586,98416425255046),(1587,8966135548799832473746),(1588,14564253830),(1589,999917328870326406),(1591,1094498968963571890),(1592,1094498968963571893),(1594,73450582456316567458594962),(1595,309519165923712737481087778833),(1596,8781438389294415822982),(1598,138554371711148),(1600,73146875099734884410867846),(1601,86447494243346117275418638),(1602,8781708621766947348622),(1605,999917328870269063),(1606,8670987649669068832938),(1607,1572897),(1608,579413066993516285054074077322),(1609,96718677547955175890878481),(1613,12886392896),(1614,1491022),(1615,12322934001327489499150),(1616,13577312602188029493265),(1617,10551969999158948126746),(1618,37783211921949165929889821),(1619,1491056),(1621,1491040),(1622,1753118),(1623,1753270),(1624,102265051283483),(1625,100062000963623),(1627,71939498793112749145948328),(1628,12987070831177165439005),(1630,119861130215514),(1631,16376332488),(1632,712782),(1633,8781496958631842013354),(1634,98967590600734),(1636,1490974),(1637,864790096045736000),(1638,824256600088977543),(1640,16912924796),(1641,102816283992218),(1644,995415378779332754),(1645,1139544861848338604),(1647,794705),(1649,1099011915781652655),(1650,8818606641003596464298),(1651,73450582469827367951343766),(1652,8043618171433854951451),(1654,12322906976431257542726),(1655,12322906976431257542670),(1656,8966117537147685855366),(1657,968374537145409671),(1660,8670987648018593210506),(1661,139104530301116),(1663,106114684625056),(1665,67103352950441142543122578),(1667,16376070311),(1668,8670969634721742692491),(1669,12987016787981905813536),(1670,16443531443),(1672,1139516821147680944),(1674,139104060137653),(1675,1139516821147615401),(1676,8228225256203448934566),(1677,12765628834750780792858),(1678,8191345281055680061597),(1679,1139544860908757149),(1680,1139511873076895912),(1681,1135026959375114270),(1682,9298212957725321977899),(1683,1103488023860256942),(1685,869297544030929050),(1686,127557845917879),(1688,869295894897729693),(1689,134704335896755),(1690,9298212923638247186507),(1691,8966117539901095993546),(1694,133606367969458),(1695,1139516820946280621),(1696,1071953480082833547),(1697,8929061902373466046630),(1698,15772401839),(1699,972893530472513715),(1701,999917328870744248),(1705,106115422724249),(1706,109412682375302),(1707,11584825526706189361181),(1709,100062068351030),(1710,1491031),(1711,119311374590104),(1712,119861331779735),(1714,138546787393617),(1715,942192),(1719,130857656164570),(1720,999917324843663443),(1721,968376736571383955),(1722,73148203422956718444920966),(1723,309519165923789313519502458912),(1724,134152768118934),(1726,71939794188743396533059756),(1729,7584088145),(1730,111527207249060129654824974),(1731,139100570443957),(1732,9298230999068712468650),(1733,71939498851661743459262606),(1735,981870491076845706),(1736,37783211917454912755327005),(1740,1139541010403442861),(1741,105563317608481),(1742,8781496958631842013357),(1744,124806650757288),(1745,8412557571359201657000),(1746,279805884750195533073965260814),(1747,8412526040113757872262),(1748,869297544769167533),(1750,819684821075894287),(1752,106115489980585),(1756,1099011914909573335),(1758,309519165923789306371401580573),(1759,1012654900665982928595003260938),(1761,7932942225442417565830),(1762,8670969634171383144587),(1763,68915671624569631903293594),(1764,13614206068893428342816),(1765,1094478076094898346),(1768,8781708649257690849419),(1769,8043645193034236928064),(1770,1094477526137757831),(1771,68915671629080378624761991),(1772,18777373889419200718953653516160606242),(1773,15638143144),(1774,12885540897),(1775,105559962165281),(1776,101167351849095),(1778,8781492450084345192587),(1780,9298230999068712509610),(1782,968375087236792467),(1783,1032515439619671655611617468447),(1784,73450656243292862095245459),(1786,842270998598467723),(1788,942110),(1790,124806986391724),(1791,76171366630310925731004551),(1792,117660629917760),(1793,1094495120404078731),(1795,4462655056206179551408873255616652),(1796,1026919682631098536),(1797,1094498968694833299),(1798,98967590600782),(1799,100060793004071),(1800,1094498968694874259),(1801,981870484633411611),(1802,86446239585456102966550542),(1803,139104530268344),(1804,119853948862539),(1805,8634076146574324023435),(1809,98967590600800),(1810,85768014356507),(1812,15637995654),(1814,15704965226),(1815,264946673646399610962649014286),(1816,13577312604388730609711),(1817,98967590600806),(1818,11585393033590585540658),(1820,24181431311148993462222862),(1822,104581381609640741120475162),(1823,279803768724178316658479456278),(1824,11806425149670160719904),(1826,11806208974138932191257),(1827,83022188437600),(1828,777516413555760094553181634604),(1829,1032518163724700932701751312410),(1830,106115154460838),(1831,968367938397724810),(1832,23878056036510077672480790),(1835,12765561280206010277919),(1836,1876184),(1839,101716369547342),(1840,1099011913835569335),(1841,1076485117055426698),(1842,12322888959833724805134),(1847,86441553765684210439553055),(1848,1630397080600928330),(1849,1134975281120141327),(1850,123315045737123898500644930),(1851,111234162421339913628229664),(1852,13577312602189237706800),(1855,14362787926),(1856,1585388571379499040),(1859,86441775126610894857117713),(1860,117570471193471488694116358),(1863,8966135553199758000274),(1864,100067437764742),(1867,106115020071065),(1871,133605159870645),(1872,1026919682966642856),(1873,9335147005763823296690),(1875,1049464069583937707),(1876,859185698018648258062359674903),(1877,34155696534800481059594266),(1878,14020088509750865256508),(1882,950361788171845811),(1888,794830952076878642830650073119),(1891,963872037365186646),(1895,76169411027718040785748122),(1897,10551803340134145040398),(1898,1098999819476074648),(1900,309517351981630540618521722909),(1901,940905160060981640721525850171),(1902,837712965292777487),(1903,309517351981630540618521763869),(1905,1982551),(1908,29319845682366284873023505),(1909,8781708637711678005421),(1912,7969961829224555110547),(1913,15638003893),(1915,255041945181199821217651351566),(1916,128104380047494),(1920,64684320575451787437424774),(1921,10551893420373096783894),(1923,15348200029416728420384),(1925,73450176591902205642440883),(1930,15369650290),(1931,1139544861848379573),(1935,15975092057907826737166),(1936,23878683284360327426474001),(1941,1053944574902657067),(1945,1135026959375114256),(1947,134702188167317),(1949,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c16081dd160d 0xd0415380dd036e 0x3761608181021e 0x238c4528edf0f75) (w 0x284443388c711ba 0x3741608d26836f 0x1f9c042819084bb 0x64645789070f86)) (q (w 0x244c09284b116e9 0x1b1c3f182839322 0x124c5a642a78c12 0x150c610862d04c2) (w 0x19dc3a8815d02b6 0x1f8c47281250506 0x2a441e1820f1022 0x148c3048605071e))) (q (q (w 0x56e30482a7110a 0x1aaa0aec51d0951 0xe7c55e870d0aba 0x3b8c16f84a70a8a) (w 0x1132130c15b09da 0x984657428388b6 0x24d418b4261894e 0x3a3c40b856f016e)) (q (w 0xa9e16f8ab11512 0x304c2a281fd0d31 0xb7c253855d1276 0x1ec3bc43179dc6) (w 0x2e921bcc6090fc6 0xde40c043899bfa 0x151218bc077062e 0x3b8c2538dd50d32)))) (q (q (q (w 0x129c77182a71bfa 0x85c5108e0886f3 0x6044a487e2871b 0xe3419288b1019e) (w 0x29ac114838903d6 0xa9c2b4831706f2 0x129c1308d5d05be 0x56c27686091dc6)) (q (w 0x986304886d02b7 0x31ac153c6091141 0x35e40fe8d331156 0xc5e1a08327064a) (w 0xa5c03b888b0fad 0xde606782c30642 0x1a24637852b0fad 0x18a4304875b1142))) (q (q (w 0xde47268d070bde 0x9946a284d30aba 0x1ed40c788ab06ee 0xf541e784e71166) (w 0x78c15d8d3f1a62 0x218418b80cf0682 0x38342fb88c086f3 0xd040fc8d071156)) (q (w 0x376c30d438986f2 0x311c1d8c6470602 0x2d41a08a0b057a 0x11ec15343cb9c9a) (w 0x337c02188a30a1e 0x58c0b787d7114a 0x63c43088b3076e 0x58c25182a682c7))))) (q (q (q (q (w 0x230c4ee8d450aba 0xf2c1ea83cf1156 0xd0450583790712 0x93a0b1c317019e) (w 0x1f72127ccb703f2 0xa9e46f890b1402 0xc5e0c0810f1149 0x3484706416382c6)) (q (w 0x1c5a1bcc3411a7e 0x3a7c3b88e4d081e 0x230c1e8438985ae 0xe1446a43cb8672) (w 0x27a41af84f506da 0x384c70a8681132e 0x58c160831687a3 0xce619c8d8682c7))) (q (q (w 0x58c1cc8db106f1 0xe245ff4379862e 0xc8c0fc81fd1b4e 0x282c18b8da9014e) (w 0x29e0b183790682 0x39340b1c027064d 0xbc53443178682 0xa453f402f8062)) (q (w 0xde61a28e0c8053 0x110e16a826515ad 0x9941c68da11385 0xc0c10b82df14d6) (w 0x372c56b81ca871b 0x110c7318a88890f 0x110e00682d5016e 0xc94194838d0e19)))) (q (q (q (w 0x156c4d3438d85be 0x24221838d186a 0xddc51983be8887 0x22bc43c8dcb0556) (w 0x156c0c0855d0b42 0xcac0f58643014e 0xefe16f8329064a 0x132c747850b19c9)) (q (w 0x110c1b482730c2a 0x2c0178a89071a 0x85c2f483050ade 0xda616f8329064a) (w 0x2c1b48abd0b95 0x15bc19482170c86 0xb7c19285e9060a 0x124e6c887d686d3))) (q (q (w 0xda61df8369134d 0xe8445184931165 0x369c40787fd0f6a 0xa4c0fe88791b96) (w 0x17bc2b7830506d2 0xefc54485e908d6 0xca4192838d042e 0x85e32182df014e)) (q (w 0x1bf43fe832b1ba9 0x244c36c86c71146 0x1f5c0ca81870d02 0xddc43c87b51166) (w 0xb7c1cf8ecf023a 0x33c05381e30742 0x230c6718a02832b 0x1ffa149c1df0612)))))) (q (q (q (q (q (w 0x1ef45d243698886 0xee47478da10686 0x3bc1b4813d028a 0x85c0ca8443014e) (w 0xd0e16f86430526 0x1ac2ad81650301 0x29c09e83b90152 0xa4c0ca8377019e)) (q (w 0x39c08e82df0c86 0x110c3ff82170686 0x9042e541658c86 0x59453581cb1586) (w 0x37520b2c6430886 0x5946ea830306f2 0x38220b2c217032a 0x338c4548305068a))) (q (q (w 0x372c32182df046a 0x59408384871baa 0x24743754195842e 0x1e4c45082ab0336) (w 0x60445788790fae 0x38c075832b032a 0x41c08e84871baa 0x29c10b81650e1a)) (q (w 0x6565de856682cb 0xfb20b1c1630645 0xd140b14195832a 0x2144a4421783f6) (w 0xc161a288228527 0xa1a1a1c56d16ed 0x31ba1b4c0850d46 0xaac79543798aba)))) (q (q (q (w 0x22340d188e2877f 0x126e2e48dd08927 0x179a24fc5491a6d 0xa2415f44a58be6) (w 0x12ae0048dc2857f 0x121a060c0090181 0x148c76c4107820e 0x12c60cd88fa890f)) (q (w 0x3ba2162c4e50589 0x70c5d644c38342 0x2f605e8ef089eb 0xa42285c45b1b49) (w 0xab447a4291973e 0x90c2e4829a8a47 0x14c619d8d208a57 0x142a2abc00d16bd))) (q (q (w 0xd740b0450b80fe 0x1ec154865a82c3 0x159e27289608553 0x164e1a783490015) (w 0x3c5a2d0c0850301 0x125c2f545fd8bf6 0x17fe1cc83711482 0xe761d0839d1b41)) (q (w 0x62a302c1451be9 0xe7431d41b38366 0x21464281808c4b 0x6c31b462f80ee) (w 0x18c62b7856d11e2 0x22d229fc0cf0a7d 0x11a6234844d154e 0x14fe192853f0645))))) (q (q (q (q (w 0xeba319c3a717ed 0x3a1d7c399137e 0x18ee3208bd71ade 0x63231fce131395) (w 0x6020c6c1df0682 0x282c3aa464783f2 0x77c298465b8682 0x2f0c0c6865a8ccb)) (q (w 0x13aa334c34107aa 0xc9c084840f0946 0x15744de8e17185a 0x351432d81c503f2) (w 0x13ae1a08a0b1a7e 0x3b52251c4a313cd 0x165457e874f0036 0x190c20785cb0946))) (q (q (w 0x350c2f989bd1c2e 0x128e1a08a0b064e 0x350c1e78be119f5 0x78c0ee83ab1a7e) (w 0x128a2cac3170682 0x350c32d89bd0212 0x16543348341064e 0xb1c0024109862e)) (q (w 0x13c11884f50d3e 0xddc1b0835f0386 0xac42b285af176a 0x32842e682a1056e) (w 0x1a141fa8997141e 0x2d0c01b89ef0d02 0x142c03e845b1672 0x110c321404f814e)))) (q (q (q (w 0x196c69f8c288463 0xd0441c818d0a62 0x43c3de866e831b 0x95c06e81810212) (w 0x344406e84eb0682 0x4261a083d504ae 0x140c2a6418d831a 0x2d1c2e58aaf0522)) (q (w 0x196c5cb8dcb04de 0x190c14783391d42 0x58c1cc8211042a 0xd045058109031a) (w 0x63626685968213 0x2c1c4ae85e30642 0x78c0ee849d01ba 0x4240c0810f11b6))) (q (q (w 0x2c32108c3411a0e 0x4241a08b0700a2 0x63c1e3886680a3 0xf5440587dd0462) (w 0x8540fd849d01ba 0x29c108805103be 0x43c46d88df0682 0x2d42028c1090302)) (q (w 0x190c192855d0b3e 0x202c1708b0f15f2 0x9740ef81fb093a 0x8461a08d070212) (w 0xc8402f8d330319 0x9741088b0712ba 0xd046838051118e 0x4240c0810f11b6))))))) (q (q (q (q (q (q (w 0xc9c7238c6480a3 0xd0446d80511c9a 0x3512028c181021e 0xec202fc0510582) (w 0x4241a084e7038a 0x63618b8e4d00a2 0x17c49c8c911769 0xc5c1a08a0b1bc2)) (q (w 0x1b44028818d0712 0xd047268327016a 0x6361a0864a80bf 0x115c0e2c5af176d) (w 0x1b6c37187f50dbe 0x63c0c6880b133a 0x196c6988da9133e 0x4241a080a70712))) (q (q (w 0x157402f81fd03f2 0x37b43e6418d80a2 0x4240c68b0d0392 0x14402f81fd0682) (w 0x14602882c11a8a 0x380c5de8d0d1919 0x34b4214849f0a7e 0x26842be88c70c36)) (q (w 0x35140c0890b0c6a 0x236c02883411416 0x1ddc03e88df1b06 0x2814463405f814e) (w 0x15f4027811d026a 0x182445b810911c6 0x4d42bb404f91be 0x20f20c6c8c71c32)))) (q (q (q (w 0x31ac5428321188e 0x63423d8e0318de 0x20cc0278d2d177a 0x17c2ae88dd1286) (w 0x182445b88c10712 0x219c46d8d830fba 0x282c46f88e30eee 0x3400381090682)) (q (w 0x2bb2027c0a700a2 0x311c07383ed0a6e 0x2dac6358d4b1c36 0x282c1c4847b18de) (w 0x14400680070682 0xb343a0405f8aba 0xf3c1508a4b15ce 0x1efc74b83a50f3a))) (q (q (w 0x230447e81c50b5e 0x337c1a0805f09ce 0x424027810f0302 0x3c020c6c0a700fa) (w 0x196c1ea81f9036a 0x34c43e683891476 0xd0447e81c50f7e 0x604028800d000e)) (q (w 0x1272108c109021e 0xc941938301136e 0x34c426780ef163a 0x16bc3db833d0e4e) (w 0x84430488c5038a 0x340038341031a 0x43c0c08cdf00a2 0x29c03e8109009e))))) (q (q (q (q (w 0x22fc02f88c0831b 0x6040c688f70c12 0x6046a2804f021e 0x47a0c6c04f021e) (w 0x11a4379868912a2 0x133c27e8c6a8423 0x1c4429d87c1019e 0x29c37989e10d12)) (q (w 0x31ac6998d788463 0x1440038341064a 0x15f410088d484af 0x133c59986210832) (w 0x283c38887c10f52 0x33c0c586851226 0x8441188c9f04ae 0x1c1a0818d0b6e))) (q (q (w 0x4240278cdf00a2 0x20c20c6c0a700fa 0x13c46887b90b6e 0x16dc02f4211831a) (w 0x23e41088a271182 0x13c0878181031a 0x182402f8772831b 0x13c08781811182)) (q (w 0x43c0c08d450ef2 0x95c3b94211809e 0x3ccc02184a9019e 0x6343c082110eea) (w 0x636084804f19be 0x170c3f2857319d9 0x1c544f08a0f0b6e 0x348c3ed85530e22)))) (q (q (q (w 0x1f62108c109014e 0x230430485b700be 0x8443f1810f0302 0x13c66f818d0fc6) (w 0x84620c8864831b 0x16dc02f8c9f10de 0x182443188c10462 0x43c0c08051000e)) (q (w 0x1f44368871009e 0x6343e880a70ed6 0x2c7425e806c809f 0x5c1c48d271902) (w 0x1c02780dd0582 0x269a027c051001a 0x28cc24e82a7019e 0x4240c08d27021e))) (q (q (w 0x341c0f58051000e 0x17e1a0804f02c6 0x36a40fc8a090cb5 0xd04027816300be) (w 0x85418489ac809f 0x341c563828f051a 0x22da02fc0071416 0x236c30489a909ca)) (q (w 0x196c0c08a61021e 0x17c72683cb188e 0x63c59e83d504d6 0x341a08a0b009e) (w 0x14b4261404f80a2 0x281c3f187790f7e 0x324c3b1405191fa 0x19543638c8317ba)))))) (q (q (q (q (q (w 0x28cc1af86bd125a 0x1dac58487d080bf 0x280c19380cf00be 0x6f40bb811d00ca) (w 0x6b458382c30a92 0x604027802d002e 0x1b60de8c5480bf 0x8b45f18b3311b9)) (q (w 0x265c4da83611a4a 0x642053c1890d02 0x37650881b71a16 0x24da084c41b0fa1) (w 0x385405386551802 0x4244f884071c26 0x1524027802d1422 0x12f419589bc814f))) (q (q (w 0x13c01689370782 0x43e2d6875e8213 0x8b420c851f0ac1 0x1f943d387d11c4a) (w 0x6363eb87db0fba 0xddc1be810f0c79 0x1c4409580dd0212 0x244c32a87290d8e)) (q (w 0x1cd47098e150d02 0x15240c0802d031a 0x376027835d0512 0x34f2084c3770135) (w 0xd7c49b82c30982 0x13c1ae82890212 0x21e46e980468213 0x2f8a023c87d10fe)))) (q (q (q (w 0x28444f88e3d0aba 0x27a44da80470212 0x38543408655132e 0xd742c787351c26) (w 0x1f72023c549009e 0x259470b4109883a 0x2afc520857d0fa6 0xddc4a587e70fa2)) (q (w 0x17cc57e809b0b5a 0x1c6c36787a70a3e 0x1f5c0848715141e 0x1f6c3ee87a70a3e) (w 0x12d473087d08213 0xcac2f7861d1296 0x147c39681ab16c6 0xe3c2a487db0fba))) (q (q (w 0x43e3d3804f0fa6 0x26d45488b710a85 0x107438d87130d9e 0x13c3e9810f099e) (w 0x4243f5851f0fae 0x1f743d38b030512 0x33243c285490fb6 0x43e608874a8213)) (q (w 0x2f42095c80d09e5 0x254a0c6c37f1d82 0x33e20c8c37f091e 0x171c59741b784ee) (w 0x8c66f4829a845b 0x5e40544257945e 0x35442540a9831e 0x3a44661425d8f2e))))) (q (q (q (q (w 0xa3612086410d2a 0xa3e3f588271c79 0x53c0a5805502fd 0x60404280dc8297) (w 0x32943da42918212 0x22cc0c08291005a 0x9c40bc42b18522 0x26a4582837284e3)) (q (w 0x62215bc39f04ce 0x5f40bf811d031e 0x69215bc39f056e 0x22cc28e84f31336) (w 0x366431e41a59146 0x39c41b742c18742 0x2844383839f146e 0x237420c85b309ee))) (q (q (w 0x229447188df0f06 0x305c3ba42c7918e 0xb363b5876d0f02 0x1f443f58c170fa5) (w 0x4d443042e18fb6 0x2c0a184c7d71146 0x14020bbc18f02ee 0x28cc1e84317826a)) (q (w 0x6f40bf4127824e 0x22940c688608673 0x4942d9433d9146 0x21d443788710f5e) (w 0x288a1a0c86110ca 0xd0470986f713e2 0xe26508835d0b1e 0x58418880971c29)))) (q (q (q (w 0x5f464787671466 0x3413b8a2d0196 0xd0c13a83cf0e66 0x2cbc2d6827304de) (w 0x19040ee858507c2 0x25e0c080170afa 0x5860c78cff1b35 0x63c0b08cff0cc5)) (q (w 0x27845078b5682c3 0x190468587110e2a 0x5840f98c9d04eb 0x38e464e43b19956) (w 0xf1e66f8f33055a 0xa1c0c484ef143d 0x2afc3a089ab0d12 0xf1c20a85a30b5a))) (q (q (w 0x7cc1d88057193a 0x8840b08cab1466 0x25c6c4863b0452 0x152432080170302) (w 0x184c2be8b6b0512 0x13bc12e40978372 0x1d0434481890316 0x10542d185ad157e)) (q (w 0x97428e882683e7 0x115c0f981b31036 0x7ce02b8ca71956 0x7cc6558275194d) (w 0x7ce2a48641193a 0x80e31d82390405 0x7ca1d8c64102c2 0xf1e2a481b71352)))))))) (q (q (q (q (q (q (q (w 0xf2e3208ea71bd1 0x332101c6410405 0x24121e8cf371c16 0x219c3bb837f026a) (w 0x229447188df12d6 0x101e0c787dd118e 0x21d444682b91341 0x3ccc566851d11fa)) (q (w 0x644444441b84ea 0x107648388d110e2 0x106e20e841b1939 0x1f5c02b82750fcd) (w 0xf440da84070836 0x393c08b8119031e 0x6dc0dc8b6b078e 0x36246a080770a92))) (q (q (w 0x77410d8225162e 0x184c04b83cb0406 0x15246b7857d0c22 0xcb204bc1b90c82) (w 0x9d66648c9d00fa 0x190422284410b45 0x190440e8de88797 0x1441698ca687a3)) (q (w 0x6f41e58c67015a 0x133c5de84b503e6 0x18844b68c9d1956 0xf4411c83b5191e) (w 0xa246f4828b1b16 0x6dc13a86411ade 0x15cc42940ad8a92 0x329c344820712c6)))) (q (q (q (w 0x155438d8cc90e7a 0xb4e22b8ca68517 0xec464e8cab0516 0x18844b684cf078e) (w 0x2f42f644078a92 0x15cc4f240bd88fe 0x5f450880510aa6 0xf2c05e80cb029e)) (q (w 0x32ac169822d07c2 0xf1c1d883b5193a 0x101c30a835506a2 0x80c0ee8d89048a) (w 0x19040db8275015a 0x6e45b582890a92 0x3cec3c4805680a3 0x32746558c9b194e))) (q (q (w 0xf441a881610a92 0x36241148d6f0656 0x2b6320854903ba 0x12120dcca450491) (w 0xf3c2a8871b1356 0x26ac39d427582c2 0x85410f871b0066 0x9d40bb85510542)) (q (w 0xdac065817d1422 0x6e4171836515be 0x12d425e84bb0bda 0x32ac0568621099e) (w 0x362411682290796 0xa242a4864103ba 0x1440c0801716d6 0x327c4f18d0a815b))))) (q (q (q (q (w 0x21464e41b9993a 0x4240dcc1b9042b 0x5dc0be8ca71422 0x152400480650196) (w 0x60400b8b6b0512 0x327414581f282ef 0x28cc4d48cdf099e 0xf840bb8129017a)) (q (w 0x32ac41f8b2f082a 0x99411f826704d2 0x60400b8641047a 0x32aa05ec5490c76) (w 0x4240c78ca70372 0x16d40be83d31422 0x1645de82730196 0x37a40068a2d082a))) (q (q (w 0x1ccc2d5843f0b4a 0x604056863b017a 0xa2404b8051002e 0x19042a48d6f16d6) (w 0x8f410b8e0880a3 0x35bc13b87330396 0x189c41340978c82 0x1d9c3528233136a)) (q (w 0x28440848a33090a 0x16b451680a902fa 0x35f412483b50796 0x6041448641045a) (w 0x25c00b80cb009e 0x15245b580511c22 0x18fc1b640ad8452 0x1d9c352823313d2)))) (q (q (q (w 0x28440848a33090a 0x53c0be84150152 0x99411f8267107e 0xa243208229015a) (w 0x5c065804f0302 0x2dac0288e11012e 0x262c18440ad8a92 0x1c12094c9fd0f72)) (q (w 0x28cc0948189130e 0x2a40be8a110212 0x105402c85ad04e6 0x1ccc2d585a5145a) (w 0xb404b80ad1b12 0x190400b81810196 0x38445b582890a92 0x238a04bc051009e))) (q (q (w 0x26d4388862707fe 0x622056c6811226 0xa52094ce1519d2 0x18ec0e581f901d6) (w 0x16b42d28239048a 0x2b62a48641015a 0x2b5431d82390461 0x128409480cf00ee)) (q (w 0x38443208109015a 0x152404b81b700a2 0x5de516814e815b 0x2b62a48a110159) (w 0x9c20dcc7010769 0x2a405641f3837a 0x2dac14480cb03e6 0x6e43208e1102ee)))))) (q (q (q (q (q (w 0x13c04b8549036e 0x95c39940ad80a2 0x10ec31d823902ef 0x25c05680e70373) (w 0x1462a4864100a2 0x5c0db81b91811 0x19040bb40978c82 0x5de111863a815b)) (q (w 0x152425a80ad0472 0x2b602885ef0bce 0x179c2a484b502ed 0x4a20bbc0510bde) (w 0x42436389131466 0xcac0f980a908be 0xc9c027802d04e6 0x8fc5018c090b4a))) (q (q (w 0x19040038277145a 0x152426080970196 0x6042f3847f16d6 0xa2402885ef015a) (w 0x4220dbc17703ba 0x10540548a11024e 0x19441f804f02fa 0x76c11e80bd04ce)) (q (w 0x7740db8733166e 0x32c056818102ee 0x11ac260847f012e 0x17bc2f485e70586) (w 0xa242a4864100a2 0xb8c2f6405196d6 0xc24086409788fe 0x10741558e78815b)))) (q (q (q (w 0x283c3bf80ad010a 0x15f419f8bdd0d0a 0x604016862102c2 0x93c06780e7097a) (w 0x15243208ba5064e 0x1440f081dd009e 0x377420f88ae815b 0x229c45288ad1166)) (q (w 0x2f6042865d111e 0x62408e81bd02f1 0x43614286a90caa 0x2a2093c41d11bd) (w 0x432054c18f0296 0x2f406e81270556 0x15241da80a9067e 0x60401680170512))) (q (q (w 0x13044d3410d809e 0x5c065810d1512 0x38440f581fb03f2 0x4365b5805103ba) (w 0x2b20b0c6e51511 0x17b418e86210442 0xa5408684bd0982 0x115c3c140ad821a)) (q (w 0x27844da820d0c52 0x1e2436386c91a4a 0xddc09380c31c82 0x1bc19f8339017a) (w 0x4361f781db1352 0xb4086806503e5 0x13c2a480510512 0x4367088b6b0196))))) (q (q (q (q (w 0x350414e802b03b5 0xe24264810d0302 0x1d2c2f78615068e 0x152432089ff0bce) (w 0x2b40278e1100a2 0xcac19482c302c2 0x1b4023402b864e 0x350414e814f00ee)) (q (w 0x13c14485490c82 0x436045803280db 0x34943bf84570679 0x1a740af8a290e82) (w 0x2f409383770556 0x26a4037833f0672 0x2f4197415f809e 0x4340ed815f008e))) (q (q (w 0x1d2c0368181005a 0x15f420883e10196 0x186465f83471cb2 0x1445b582890a92) (w 0xcac056804f1c22 0x34cc25f84b5064e 0xae19481610056 0x6f45198271014d)) (q (w 0x1b60278289191e 0x331466587e10319 0x208c53982ef1c46 0x2c140be40a78e96) (w 0x2f436380dd1226 0x604016833f078a 0x2f602782890a92 0x1dc0de817f008d)))) (q (q (q (w 0x32c05480bd053e 0x13c14485490c82 0x98c135826d0542 0x2f602d814e8153) (w 0xa8405383470151 0xca4193832b0056 0x13c2a4805116d6 0xae0b080ad1c22)) (q (w 0x3152053c04f0671 0x1bc03981bd029e 0x99414c805e8153 0x2a4053837704d6) (w 0x13c2a482890c82 0x1d2c70880cb02c2 0x17b418e80ad13fe 0xac0738b6b0982))) (q (q (w 0x28ac11b829e80bf 0x38d4148804700ee 0x1a044cb89e9051e 0x2844084835d0942) (w 0x17b43a582c300be 0x33c07384c113fe 0x14432081610056 0xae056804f0a92)) (q (w 0x17e19084c10bd9 0xf144f88e4b0d91 0xd0415086f71c26 0x7f40e482370536) (w 0x17bc19582b1009e 0x17a4192880108d6 0x384432089c50bda 0x2844015805f015a))))))) (q (q (q (q (q (q (w 0x424027835d0a92 0x29e028804700ee 0x37618d84b51a8d 0x1bdc70989f112d1) (w 0x43614d83410542 0x1ffc37184870fe9 0x8dc36f899d100e 0x13c0fe810d0452)) (q (w 0x4345198180821b 0x27fc2f3874b0bde 0x1dc05382c301ba 0x1443208109008e) (w 0x284401580ad1c22 0x11e027835d0a92 0x25b420885e3159d 0xd1c162881509ca))) (q (q (w 0x5c0fe805f16d6 0xc6c34340a78056 0x11c05380dd8bd2 0x64444340478056) (w 0x29e3f288cf10de 0x132206ec0dd0055 0x13944b685e31c52 0x7f406e8347102a)) (q (w 0x376015805f002e 0x5fc13880bd1471 0x396425a89fe817b 0x2a40de80bc821b) (w 0x19403640a9809e 0x2a40c08a03000e 0x1524320810d1002 0xac05680510512)))) (q (q (q (w 0x2dac06e80cb008e 0xda40d240479c22 0x323c016833f058e 0x372c0fe82290302) (w 0x13c441839f0392 0xb640082df03d6 0x5241c58de51405 0x474400832b005a)) (q (w 0x17bc2b7832508d6 0x2ac416f8a89071a 0x2b4015805f008e 0x1442a486411c22) (w 0xb628e8acc8057 0x34d446a404799a2 0x233427488fc80bf 0x212c274885a80db))) (q (q (w 0xcb4664806d0c16 0x15240288e2d193a 0xae0158cab0056 0x14600b80e70875) (w 0x26c57e82730e95 0x1ac46ec406d93b6 0x1b1c38885d1184e 0x115c3428913141e)) (q (w 0x1b425a82228153 0x18c414485f3094a 0xae2a485d50056 0x2b60a4838b0519) (w 0x237a05ec0cb0671 0x10643ee88a51d56 0x37646388a511ba 0x43602b85771e65))))) (q (q (q (q (w 0x10640868bef0aa5 0x32fc27280bc821b 0x18c21583e107ce 0x9b42ae860f015a) (w 0x15243208d9d0eca 0x178416f82e31b42 0x2b61b982890056 0x2f61ab8a6d0c39)) (q (w 0xfc25e84bb0065 0x73c1f08cbf0116 0xdcc2a480630856 0x1a446554033802e) (w 0x3344566832d0e22 0x2ea415b8913194e 0x1324076838b1466 0x63c1f1840b0196))) (q (q (w 0x2ef41e98619197e 0x2f40198eeb0c1e 0x15a42a4864103fe 0xb7c17185e51b42) (w 0x60400b83730c4a 0xa2401585e1015a 0x1572019c02b0aba 0xac6d08033047a)) (q (w 0xfe2ae802a8067 0xfc10180170179 0xcc1ca839f18c2 0x15242f082df0c4a) (w 0xce0158da10512 0x28cc66f881b0185 0x42432f82030302 0x132430a84e5064a)))) (q (q (q (w 0xf842f583fb0bde 0x73c2158d8f08fe 0xd741c5841500c6 0xe541cf826b1426) (w 0x190411e836f06ee 0x47414482c10a92 0xac6d0803319a6 0x1572019c02b0aba)) (q (w 0x130c19640ad8406 0x4d402780bd8a3a 0x13c65581f719a2 0x13c664804f159a) (w 0x13c0198c9d0a92 0x30c1d5809a8187 0x30e0158da10512 0x32e04d827315f9))) (q (q (w 0x1f5c459833d10f1 0x10dc63b82108293 0x1f409380a70b5e 0x323c0a48cdf059a) (w 0x219c09a80dc814f 0x4d408640dd918e 0x323c42e887d110e 0x209c0868902829f)) (q (w 0x337c0a780a711aa 0x29e647814901ba 0x29c3ee893305c1 0x21e2053c2a1191e) (w 0x1f9a06ec8611bde 0x1984196410d824e 0x4346648acd03ee 0x337c166410d991e)))))) (q (q (q (q (q (w 0x1f4664414f8eee 0x10540a4810d029e 0x9ac3078c8f0c7a 0xfc10182a104de) (w 0xa242a48641002e 0x30c019802b1b42 0x337c03e82e082bf 0x169c20a8cab021a)) (q (w 0x3a8413780a7029e 0x26a40a48da10ad2 0x3342053c641015a 0x33245668135017a) (w 0x6044d48cab0622 0xac2a48149014e 0x30c0af89a90066 0x29c0618766814f))) (q (q (w 0x2f40568180817b 0xac2a480a70542 0x2b62588798814f 0x2f62c68bf90895) (w 0x21f40c583310b89 0x212c432825d0f2e 0x1e4c1bf8672821b 0x211c184886110f2)) (q (w 0x57e06a80428293 0x368414480cb014d 0xa2406540a78056 0x634150862e82c3) (w 0x1e5c3c687a50322 0x5de3cc87930f1e 0x6347398d651035 0x328a0c6c2a1026a)))) (q (q (q (w 0x238c5e886c71226 0x6361508135031a 0x223428e825b029d 0x183c20a818d10fe) (w 0x10720a7c6410542 0x21fc446851d1a16 0x135c2dc80a8831b 0x1c443e08d0b09b2)) (q (w 0x208447981271226 0xdc2c382510322 0xde3178951026a 0x104583827909e9) (w 0xcac1078c010586 0x24dc1b0835f0153 0x238c1bf8bd10bbe 0x634613803711ae))) (q (q (w 0x19544cb86c70e22 0x18bc4a886811226 0x5dc2c38251029e 0x15240d781610aba) (w 0x61a01bc1350c82 0x1c4c2a883c101f2 0x14741bf86c90d02 0x2294459887901ba)) (q (w 0x15740bb8135006e 0x19042a481af02c2 0x15cc15a85d2806f 0x60c612844d03ae) (w 0x14ec3b540dd81a6 0x374261876a824f 0x30844388457024e 0x1a244f08a0f136a))))) (q (q (q (q (w 0x1c4438a87130d9e 0x21b428e8b210e36 0x217c434887510ba 0xdc43388610fe6) (w 0x5842ae817704a2 0xde3208549035e 0x2f4206ecb390ee9 0xd7c5e78c270152)) (q (w 0x265c363893706c2 0x37434089130caa 0x23242ae858704a2 0x2a61bf85491146) (w 0x19442948525183d 0x2f44195820f1776 0x1bbc3638bcf184e 0x3761bf86851226))) (q (q (w 0x18bc32680d30315 0x2f4410782a103ae 0x49e1288641179e 0x1a8435782d11c91) (w 0x34c322864d1846 0x1904150862f0316 0x277a0a7c58704a2 0x1abc1688e4903da)) (q (w 0x62c069864d0d42 0x49c363892d029e 0x49e1bf858704a2 0xf243e084d90121) (w 0x2324449880511a2 0x1b344f0897f1146 0x34c0938c270d8e 0x4c406e89b90316)))) (q (q (q (w 0x21f446680a9025a 0x232445188d510ca 0xdc46388051126 0x161c18582510baa) (w 0x6bc0b0855d02ee 0x30fa01bc6410a92 0x169c2f884150916 0xc3432882290e8a)) (q (w 0x24410782e08123 0x17bc2d6861d099e 0x3084315862d0656 0x1b3c32b89b5179e) (w 0x1f242a9871b0e26 0x1fac1bf87db0fbe 0x15c49987d10fa6 0x17542ae80370fba))) (q (q (w 0x5840d782510c82 0x17846bc40378a92 0xdc0738815068e 0x29c6d080330186) (w 0x137c1fc40338056 0x24626e8336806f 0x2bf40488a771791 0xac2b482890be6)) (q (w 0x316c61740918066 0x1c6c0fb811d0d9e 0x147434881910986 0xcb465582b900fa) (w 0x334464e8acd194e 0x323c2a480911936 0x88403a40a79992 0x7746fe86930646))))))))) (q (q (q (q (q (q (q (q (w 0xac01980a703f2 0x326c1558ca680eb 0x329c016898a814f 0x216c25887a4805b) (w 0x2b6056884c8153 0x147407b871b02a1 0x9fc42588450fde 0x2a4056802d0aca)) (q (w 0x6bc6648c9b014e 0x3322016c549193a 0x604048802d042a 0x3462016c075002e) (w 0x26da03ac2231a0e 0x178449a8323097a 0x7740158dfd00ea 0x22ca016c02d0066))) (q (q (w 0x21445740758a3a 0xb42ae40a78fce 0x7bc14c402d8056 0x7741db86410486) (w 0xd3c1e7802b080a 0xb40198017057a 0x1572019c02b0aba 0xac01980918122)) (q (w 0x246048802a8067 0xb4054c04f1991 0x37601989a88187 0x135c26880fb0301) (w 0x2a342b987ad1082 0x254409783f507e2 0x1fbc42788530922 0x1f459c828304b6)))) (q (q (q (w 0x1a244f0832d1d0e 0x115c685871b0e22 0x37464e8ca70e7a 0xb402780330a3a) (w 0xae061802b007e 0x3342019c04f1599 0x13c2a480330056 0x13c6558091005a)) (q (w 0x64c293402b805a 0xb601582891822 0x17ac25a8bf51955 0x32aa019c02b0bee) (w 0xce015803305ae 0x3a7c3b884e11de5 0x17dc343403f8056 0x246015834d0056))) (q (q (w 0x30e015847f177d 0x4a412e818309e5 0x1b1c48989910942 0xcac18183c100d2) (w 0x17ac23584b50c3a 0x244084803f06ba 0x284401585f70186 0x7da06ec549005a)) (q (w 0x1c4c6688acd0706 0xbec30e84cf0aa2 0xd7401980dd05b2 0x17dc0488109007e) (w 0x15240168a110056 0x1ebc1c7887481bb 0xb6403440fb93e2 0x152406e837701f6))))) (q (q (q (q (w 0xac2fb80c3005a 0x11ac2678aea80d3 0x223406a87211502 0x210c43e878f0f62) (w 0x42401680690bee 0xcc01585490122 0x17ec68f402d807e 0x24608688d480d3)) (q (w 0xcc418c86b3179d 0x1e5c12e88d510ca 0x1524343884b10fa 0x7dc6f787128187) (w 0x133c6688c9b0e5a 0xcc06180dd8c3a 0xa240168069007e 0xbec16c83010586))) (q (q (w 0x37401940c38056 0xa240168069007e 0xac17d82d90602 0x23441e48b7281bb) (w 0x2442be833104fa 0x21f4343861b0f2e 0x190406180dd1096 0x1a401f80330a92)) (q (w 0xb641808289005a 0x5e2048c02b05f6 0x63c04840c38296 0xbfc17e82db0186) (w 0xa24016802b05b2 0x228a048ccc90a92 0x30340c0407580ea 0x1e4a061c12b010a)))) (q (q (q (w 0x30c38588470412 0x11ac6278acd09e6 0x4741b78047095e 0x17dc30e834d06e2) (w 0x33241cd84af096a 0xb414480690122 0x11e2a4802b0066 0x154a061ce5703ed)) (q (w 0x30c4c8871105a6 0x52472f861c8187 0x11ac25a80c31166 0x24466481e30bd6) (w 0xfc016828900d2 0x11c2a4802b0066 0x1524566802b0bee 0x2462a48acc808f))) (q (q (w 0x11c048851d19a1 0xac01680690066 0xb601f8c8f0512 0xb401584b517e9) (w 0xae015802d125e 0xb64d48e9702a5 0x21c2019c37f15b5 0x13c73f403f88ae)) (q (w 0x14242a740478e7e 0x115c43c40698aa2 0x10a45c740919112 0x16f45098cfa8187) (w 0x2cc0e785ec81bb 0x10a4263850f18ca 0xac24f847b15ca 0x2ec05c896e81f7)))))) (q (q (q (q (q (w 0x304424a85ea8213 0x205c0a6410d8bf6 0x1d2c0058da10022 0x39d2086c10d001e) (w 0x49e2a8855508a6 0x31bc2ae808f01f5 0x143c08e835f0586 0x11ec2a488e7093e)) (q (w 0x7345de8960811f 0x10245428429016a 0xb0c1af811d1492 0x17bc2f385eb0aba) (w 0x11ec04785170c56 0x26d44cb88e70a92 0x4a62008258811f 0x3bda095cdd5134d))) (q (q (w 0x88a0a4c07f055a 0x2ce43b4414b8be6 0x67c482414d908e 0x42e085884a829f) (w 0xf042a981290aa1 0x19e436387110786 0x4a61be86811226 0x33c20a8ca490035)) (q (w 0x2520b0c0090056 0x199c4bf87a902aa 0xc0c0b4409588ca 0x26c4de814b1cb2) (w 0x1f45f686848297 0x22120aac53b08b2 0x11ec64541779c02 0x256c60941838a92)))) (q (q (q (w 0x64e065814a831b 0x345a0d2c3931881 0x17fc0d2874b00f2 0x1e7c76a40798be6) (w 0x11c437041a58be6 0x13c400e804508de 0x264467784491a36 0x3be200ec41913c2)) (q (w 0x67c3f34045844a 0x13da0dbc8890efa 0xe3c3df41b9826a 0x269408741bd91fa) (w 0x2f3c48a8a94821f 0x260048bb883af 0x3a3c05d80b70719 0x1f020f6c2df1512))) (q (q (w 0x1c4a0f7c9451302 0x582047c35b011e 0x7ce63385ed016a 0xf8c26e847715c1) (w 0x23c2a741ff8056 0x23f424f85170a6e 0x133c5de87030846 0x182c455845711ce)) (q (w 0x11ec0f9855d194e 0x39fc303802106b2 0x2ada047c30b0c1a 0x144c0a88d0b082a) (w 0x30c36b80e10276 0x145c1f089eb0a8e 0x3ec5708ac507de 0x23c538892312c2))))) (q (q (q (q (w 0x22ac0f984570aba 0x11ec65383590056 0x84185860d1cfe 0x7fc30588db0c0e) (w 0x84185860d1cfe 0x130c3bc408f8c0e 0x236c28e87e3026a 0x64c47e88ab159a)) (q (w 0x183473f808f0036 0xc2c30380210c16 0x1cf40af87e283e7 0x115c0478acd09ca) (w 0x7cc46d88ab194e 0x182c185860d1cfe 0x1394305851282bf 0x80e185860d1cfe))) (q (q (w 0x12942f487471e15 0x16ec5f2855d0afa 0x2bf404d85f30b5a 0x236c101815f19a2) (w 0x6c0f984cf177a 0x843068e7f1156 0xc2c65383590c0e 0x23e047860b11ce)) (q (w 0x12942f4847f16d9 0x420afc09b0be6 0x236a0f9c3a50752 0x145c59242038626) (w 0x82628a850f082a 0x10543888e810a19 0x4740c4881b1226 0xd1c19242098412)))) (q (q (q (w 0x14e02985a88423 0x13c07580e90ff1 0x146428d89ba842b 0x8b663780208447) (w 0x1da2118c3830041 0x178c52042339b5a 0x3b8c73f4237892e 0x17cc4b34239809e)) (q (w 0x17cc34584a4847f 0x8fc695836f046e 0x1e211bc3990472 0x33ec66d84ff0b36) (w 0xe644df804f0be6 0x8de11c8079846e 0x1ddc06d807b054d 0x8203dc84d1966))) (q (q (w 0xe9c3e542398bda 0xe04164835e847f 0x9264b780208487 0x310a127c01b15f9) (w 0x20b212bca0b177a 0x116c0a44259977a 0x5860b080208293 0x36740d2801706ad)) (q (w 0x189431c826f0b82 0x15a43208da1073a 0x66203cc02b00f2 0x6660c786f1135e) (w 0x69609a837f06bd 0x96212ec39b1b41 0x8fc68a82370b76 0x8211fc34b03ce))))))) (q (q (q (q (q (q (w 0x1754174425988f6 0x99e16b802084cb 0x82137c5f70041 0x17ac01042718bce) (w 0x9de4ad802084eb 0x8213ec5f30041 0x11e4010427f8bf2 0xa2e24080208513)) (q (w 0x82146c47f0041 0xb7c010428f8bc6 0xa562fa80208523 0x8214cc2e30041) (w 0x17542af429b9492 0xac65448020854f 0x8215bcac30041 0x29a401042c195fa))) (q (q (w 0xb1e4978020858b 0x82164c5d51711 0x1c0c01042cd9246 0xb4e3d5802085a3) (w 0x8216bcbf50041 0x30b401042d9906a 0xb7e63a802085b7 0x82170cc710041)) (q (w 0x313c010406b80d6 0xba6626802085c7 0x82177cce70041 0x258401042fb93b6) (w 0xbfe6dc802085fb 0x82180cdd50041 0x372c01043099562 0xc465d28020861b)))) (q (q (q (w 0x37fa189ccfb0041 0x398401043198baa 0xc7670b80208637 0x82190c4af0041) (w 0x1024010432f957a 0xce62ea8aae866f 0x8204dc09b0041 0x1c74010433d937a)) (q (w 0xd065888020867f 0x821a6ce8f0041 0x17543e643579d46 0xd962ea8bfe86b7) (w 0x821b4c7bd0041 0x3844010436d934e 0xe0e57c80208703 0x821c4c5d51ae9))) (q (q (w 0x37c4010438b8aae 0xe4e2ea85be871f 0x821cacc350041 0xd8c010401b8036) (w 0xe9624f802086c7 0x8209bc1370041 0x29ac01041e983d2 0xb9e1738020874f)) (q (w 0x821d5c4a50041 0x22c401043b19d3e 0xede3868020876b 0x820b2c1650041) (w 0x175447042bf857e 0x21e2ea8086878f 0x821c6c38d0041 0xde40104107820e))))) (q (q (q (q (w 0xf2e2b3802086f3 0xbb21e8c4430041 0xa401042ed8baa 0xf4e4e280208053) (w 0x82017c02f0041 0x32c01043e79596 0x52e0a580208197 0x82084c1090041)) (q (w 0x5a401040dd81ba 0x3ee07d802082d3 0x820a8c1510041 0x1b401043f98c66) (w 0xae015802080db 0x82061c0c30041 0x4340104097812e 0x4ae0958020821b))) (q (q (w 0x820c8c1910041 0x1754004415f82be 0x64e0c980208013 0x820c6c18d0041) (w 0x29c401043ff969e 0x7fe0ff80208803 0x820f6c1ed0041 0x17f401041838306)) (q (w 0x93e1278020880b 0x10b2010c0790041 0x133c30f407984b2 0x102635f8628880f) (w 0x2ef2205c4571571 0x1fa4426441b90a2 0xb4647441d8ed2 0xd241a7800e8857)))) (q (q (q (w 0x202c0d080128693 0x10b6072880a8027 0xaac3658a0f0b9d 0x2d419b443b9c82) (w 0x2d616f822d072a 0xac12c8a850835 0x106e22b8856872b 0x107420d8ab70aa5)) (q (w 0xb341f78847109a 0xa6c28b8415072a 0xe5612c802b0a1e 0x32e221fc2590755) (w 0x1f3c21f885b1252 0x347428787ad023a 0xac26680cf083a 0xb3442684cf04b2))) (q (q (w 0x53221fc851016a 0x1c4448987cf083a 0xba417e84cf0aa2 0x10741ca811d028a) (w 0x213428b8851016a 0x213420d8ab8829b 0xba417e84cf108e 0x10fc20a814507de)) (q (w 0x2d40a683a50a1e 0x9640158851083a 0x534211855c829b 0xbf44288bbd074a) (w 0x13346348400872b 0x18c1ca87f10166 0x96401583a50a1e 0xfbc119820680c7)))))) (q (q (q (q (q (w 0x25f43e78847083a 0x54408e87cf1732 0x145c12c802b1692 0x2144031884d08ae) (w 0x138420e84cf108e 0x19d4426415190ae 0x1eb455289130e22 0x371406188410f9e)) (q (w 0x145c20e80b30fe2 0x100406782fd00c6 0x9640158151108e 0x20432785a8872b) (w 0x113c2a884510106 0x244c37787110892 0x135c049441b8d0a 0x1d442a985511a16))) (q (q (w 0x243c42b40938e22 0x14e442d809313c2 0x6344208aa50f5a 0x213c20d8f03104a) (w 0x145c20e88450fde 0x161c06783ef00c6 0xb341fd83fd108e 0x3843c58099082a)) (q (w 0x17bc0a681cf0f9e 0xa6c2148c6504ea 0xbf40158401072a 0x1574426825902a2) (w 0x214c3a98063829a 0x8042d7883a8127 0x1c4c4da8715141e 0xe601c81108133)))) (q (q (q (w 0x79c1e98eb51e29 0x14e431882d2829b 0x79c31b89bf0766 0xfac0f2856f0ad2) (w 0x3ac00441518ada 0x63628b8d0a8013 0x544100c60311cd 0x1e6c42488ca82a3)) (q (w 0x32fc08084e505fe 0x15a40a688a908ae 0x21ac46c856f07ca 0x60415581511046) (w 0x7940f381e11996 0x2cba080c20111da 0x38cc30488bb05fe 0x79c08085c90402))) (q (q (w 0x7942b781e10ad2 0x101a080c56d07d2 0x25fc5e785510656 0x291c3ad87590d9e) (w 0xbfc465851d0426 0x15a471986091176 0x23b446c856b0ade 0x332c0a8882306fe)) (q (w 0x21ac0f281e703c2 0x406100810111d2 0x15bc2b482010611 0x185a080c6170202) (w 0x154a080c101009e 0x4d42a0414d987a 0x4c36a4151952a 0x23540a888748027))))) (q (q (q (q (w 0x79604781f683c3 0x222442e81c51119 0x7163d8887f110e 0x120c1f18499197d) (w 0xc8a05bc0b71ac2 0x29bc34841e78656 0x215465742019496 0x334423282008427)) (q (w 0x329c7168acd065a 0x10c42d42019956 0x1074426884b1082 0x139407842d38f9e) (w 0xe56027800701da 0x2f2a1d9c1010d2d 0x13c00380ed008a 0x299c1a443d3872a))) (q (q (w 0x3b40da83d30236 0x4041ca804f000e 0x13c1c3801a87a7 0xe1c2ae82de87c7) (w 0x19c1f184290d72 0x1bc131808b02f6 0x6d41e6804f0576 0x5ee027838680df)) (q (w 0x1bc00782211795 0xe540da80f1079a 0x3b41e980c7020a 0x1be080804f000e) (w 0x81456c8583044d 0x31e1d98007009e 0x3424212824b00cd 0x19c0f282d280cf)))) (q (q (q (w 0x5c16e80c707da 0xeb4067804f0116 0x19e08083970752 0x5c403382bd19fd) (w 0xecc07881030192 0x1c07681b5020a 0x1bc02783d302e6 0x46c1128bca80cf)) (q (w 0xea41d981670692 0x3b2037c101036a 0x2a5c027800706a6 0x3b41ca806700de) (w 0x76a033c04f000e 0x2ef4681406f81ca 0x4041f6408b8202 0x32608084de818f))) (q (q (w 0x42078c1010989 0x40400740118202 0x2e080800a801f 0x2b72081c1011779) (w 0x40416841058202 0x5c6080853282cf 0x1d2a0b9c1011781 0x4044d941b58202)) (q (w 0x89e0808c46840b 0x371a125c1011b45 0x4046eb42638202 0xb7e080833685a3) (w 0x2ba219bc1011c11 0x40411d43958202 0xe3e080838e8477 0x220a09bc101026d)))))))) (q (q (q (q (q (q (w 0x40401a43978202 0xeb60808ea0806b 0x1d221d9c1011001 0x4042c943d38202) (w 0x656080819487c7 0x1b20b4c10102d1 0x404086406d8202 0x7ce08081f2821b)) (q (w 0xd2201bc101006d 0x40405a43498202 0x4060278caa816b 0x78c19d82d102c5) (w 0xf6c1ec81b887cb 0x1f540cf876e8373 0x182c44b419f90ee 0x79618581e487d3))) (q (q (w 0xfae377890f1129 0xfb64488609112d 0x1f5442f86d30f65 0x1b1406783ff0186) (w 0x964015889518d6 0x101e1f488450182 0x133c3c881b10815 0xf641eb82fd0796)) (q (w 0xfa4422804f10ee 0x106e44d83ed112a 0x157454983ab113d 0x9641ee84071132) (w 0x1ca4379868907da 0xf6444a890f0dda 0x223c20d83d71136 0xf6c1ec814c87bb)))) (q (q (q (w 0x14740c9889e829b 0x6b455c814d099e 0x205400d889508ae 0x13c43b83d907ae) (w 0x594148889b1126 0xf741f488450c82 0xddc08e83b6829b 0x5342ae81ec835b)) (q (w 0x5361f4884507ba 0x7ac3ea819f1ca1 0xa441928323019e 0x20ac155864102ca) (w 0x13c43b814d0b92 0xc8e44d83e9108a 0x1ecc26781ab1129 0xcbc1cf84cb113e))) (q (q (w 0xc41d9831f03d2 0x172432088771406 0xcac1f6804f029a 0x2114191833b068a) (w 0x67c044403187d2 0xc419480cf0faa 0x5940a685c91056 0x13c1ec83d70c82)) (q (w 0xc61f488450522 0x536018802b0c85 0x152a018c0310c85 0xc601883dd029a) (w 0xf5c0dc83eb0e0d 0x217c1ee889307b2 0x1f5444d888f0062 0x5361be8d568063))))) (q (q (q (q (w 0xc60188603112d 0x67e1f28217066d 0xaa0dcc54714a9 0x6220bbc1770046) (w 0x36fa18fc0810266 0x4da068c03101a2 0x85c005425d84ba 0xdf6015854a8647)) (q (w 0x22721d9c9150781 0x274c0cd81e7019e 0xd3440a87870392 0x47434c86d50ff2) (w 0x13c09e81410272 0xe6c1cf83230522 0x62209cc30d06ee 0xb440e5413d923a))) (q (q (w 0x31a0e4c247047a 0x30e40a341e788ea 0x31e42d041478a22 0xb4603b87ff0daa) (w 0x6121a6c739030d 0xd8e1bb88e306c6 0x2ab216dc2db05cd 0x6c04d42e78a3a)) (q (w 0xede1f283228737 0x22f21ebc3a106e5 0x111c2aa42038406 0xcd407943d98de6) (w 0x3ce3a68c270786 0xd14580821b02c5 0x9a40878387066b 0xe8c1b9863d06e2)))) (q (q (q (w 0x233428b851d11fa 0x1ac400e8710821f 0x16a426c810f08a2 0x23344728811099e) (w 0x311447c401d8062 0x10643ce864f003a 0x305447b8017002a 0xe5c6698463046a)) (q (w 0xa9c4088e3304c6 0xc45ef88db119a 0xe8c0388e06802b 0xf1c08184dd0a7a) (w 0x35cc36b821b0c42 0x1441a2821702c6 0x8d42d0401d97be 0x747198263002a))) (q (q (w 0x4bc43687bf17be 0x377c09a81250266 0x13c3f188cd11b6 0x4741ad83870a92) (w 0x8b41c1897a802b 0x73200ec27705d2 0x11c031822d0702 0x1824301860b003a)) (q (w 0x1f9c12d877c803b 0x16ec1604051915e 0x43e6b3802a80e3 0x237c46882e7120d) (w 0x133c235825903d2 0x132c2668323023a 0xbc07583e5071a 0xbe0878d67194e)))))) (q (q (q (q (w 0x43e0a181450db5 0x2e2c2f785d704e9 0x145c4838019070a 0x40c2118147040a) (w 0x15242638a79099e 0x2cc4758819001a 0x50c43880bb0172 0x4ec3e188df032e)) (q (w 0x157451380310fce 0x329c47c86030706 0x329c6b3838e8033 0x29200cc019144e) (w 0x195c1e183c1041e 0x86403440a58d9e 0x26640a6406991be 0xf4432140b38da6))) (q (q (w 0x640ad88d08173 0x3842634125809e 0x1601880048267 0x193a09dc0310c99) (w 0xc429741478062 0x56e01889ba829b 0x1a320cbc0310db9 0xc432242058062)) (q (w 0x98e01882f684b7 0x8ba134c0310e85 0xc420f422f8062 0xba60188e8885cf) (w 0x3da17bc0310b71 0xc42d440f78062 0x7e018801e8647 0x49a1b8c0310dfd)))) (q (w 0xc409441278062 0x88e01882228253 0x329a018c03100a5 0xcac30d821b0622) (w 0x154438d86cf0782 0x21cc1cc89471112 0x14e13e83770746 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(2,1787947744971800582),(4,7932937721842857205875),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,80273610948641),(10,1004365945667969051),(11,14966702233),(12,14698045552),(13,121510666362994),(14,1017933921571094631),(15,1022662088029581465168818470943),(16,5132053813077812236093083429961842),(17,12885844032),(19,102816619585687),(20,842273745229897842),(21,14967038066),(22,12953493537),(23,8670938091376771727392),(24,16617317561419300461217300369379508230),(25,37782916774043986778521632),(26,8080516178031825715357),(27,64987289796530653948436616),(28,55616823422429918951276679),(29,65289410570967669760229511),(31,837722862441324602),(33,309514329630138465305336471574),(34,15637487750),(35,14362820694),(36,9298163418683137220747),(37,31738066224965565326655522),(39,1581239),(40,61579161469002),(41,5131989428709645615605243152367648),(43,138553095594014),(46,14508844018487257410486286),(47,9298212975317508284491),(48,102816619552880),(49,986406528108871734),(50,119859250946183),(51,869281049879920779),(52,106393368197325613918027855),(53,1139534963089530994),(54,9335070435771178877042),(55,7932879158553416450186),(56,1139539913106628722),(58,1135026959375114318),(60,70730351788231059991249010),(61,55012544691796674510848031),(67,981900729592725619),(68,23879015370789649801011222),(69,67103316034431698452283538),(70,9335110971468977643707),(71,483383),(72,105559626489920),(73,120408737988662),(74,8701433523733667265032464413892622),(75,1017931725836279922),(76,874041282935375731036481249340),(77,139102986403954),(78,1049460773397790870),(82,71946777714161043026866710741162213408),(83,7516577807),(84,1581086),(85,127242468005662085500534803),(86,55011733035045336729772046),(87,279803768576604364068803043350),(88,954879131560116373),(89,29318849468124207614500886),(90,8338914727845095194738),(91,119861130453143),(92,999901933895573618),(94,32644945174223510810738702),(96,120410953146515),(97,8670956121169920614514),(99,14228750536),(100,119311441690777),(101,139102986281074),(104,15089589791725851959306),(110,9335124487214520967282),(120,67103316034431699526033555),(121,4560937971145839686183611232787326504962072601),(123,8782530966035846037480816169443342),(125,8670960626972531286130),(126,240188176272882659873069162527),(128,1581152),(129,14564384972),(130,1139539363350806728),(131,6936818045460558168178),(132,139098623991922),(133,8043618185727237677083),(134,626464158805286995980201558130),(135,986391133134307440),(143,14631485530),(144,9298122867041077305433),(146,56524034237412763830509600),(147,1010265462141132823407404638240),(148,47688082829932397421023843468236267546),(149,6899911046515800588402),(153,8191327264458147045523),(155,6936818041063652671602),(156,6899906535768206827634),(157,1823976541990764550),(158,19647110820264355939172366),(163,1841990940500246534),(164,34155954825249060334985233),(165,1139531666500714610),(166,307039356319764441765379637276),(167,34155069282443883503108113),(168,27506087995559712257204246),(169,1277985),(170,255044967754003262176997064721),(171,23878388113937700028153887),(173,1747451636638908488),(174,37782510941182860168790047),(175,76472897009856740022730866),(176,118207567519858),(177,102816686727334),(178,999901933895303246),(179,1139531116812361842),(180,1139509673315336306),(181,12885426231),(182,34155069282443883503075345),(184,121510733349021),(185,14564294809),(187,14966849600),(189,1581171),(192,1425454),(193,986406525491798130),(194,864776898751496253),(198,12987503185538090393632),(200,309519467786282299260091490318),(201,139102986633330),(202,8191322759208849825927),(203,1837523629186318408),(204,6457139632101057110047),(207,842273747176349831),(210,94905288935630121780789279),(211,100058712563728),(213,4612122915974116999197),(214,842273743283134491),(215,12886147105),(217,279803768244540444497489870862),(218,98968060395688),(219,12885819425),(220,623992510151619887963641053340),(221,15385719593228898517052),(222,1134992874849968189),(223,34155069282441135797829663),(226,623992509044666593958313852960),(227,29922832695026112912244742),(228,71031291813405979613388946),(229,94018043199622),(230,98416089710726),(231,124804368777350),(235,309512515282083774287235506198),(236,92918531571846),(237,95117554827398),(240,5111707018196975146580953457221654),(242,1523767),(243,986406530055766216),(244,9335110950026084720754),(246,8338910223695779127410),(247,279803768576604373966018437152),(249,869298643206906003),(250,10846928735012546469894),(251,12483739706),(255,14430150770),(256,9298212975321400344608),(257,117657945555033),(258,1769969634775760968),(259,34155733468823776454246414),(260,4503237213220062389126429973667854),(261,42041784819369028507202486142413168672),(262,12322785372643577421855),(264,100617260572822),(265,14698569910),(266,968374535333167168),(267,102816619503751),(268,117657945636953),(273,14315123814493904920648),(275,7121253958802984001682),(278,1017933926738837618),(279,17531121683048928624328710),(280,1032479775902164654429017956383),(281,100059182260239),(283,139102583791803),(284,124258908258418),(285,9334894775043940892811),(287,139101174456501),(289,11585073224685896048666),(292,139102315233394),(293,842273747646120104),(294,842269349062525062),(295,1139540462728306802),(299,1139528916916437161),(300,120410953375858),(301,1751918947952836614),(302,562081301574764766021884788850),(304,7084112724291507142688),(305,7707625168855826912316079257256008),(306,837768498751094899),(307,100617462112370),(308,4317051569790144544820),(311,16443154546),(312,134155586912370),(314,134154512908402),(315,842271545871089778),(317,1059696320886729280101571313679),(318,16980549746),(319,139104664330354),(320,11142342363015744405542),(321,12322933991431280402446),(324,120410819158130),(325,120410684416114),(326,118211661160562),(327,134704335839346),(328,102816619585650),(329,23878019120503932116525078),(330,16443416690),(332,102816350888050),(333,986406529451376754),(339,1859699),(340,19647258389713345988214801),(344,1017928977057505394),(345,786519),(347,8670811988389457387634),(351,1099002568859426930),(352,139104060407922),(354,842273746773524594),(355,115461003321458),(356,67103426741923787801411699),(358,986407080079966322),(360,1071936984925126671),(361,76170370253907366989185046),(362,842273747041968275),(363,118759538204786),(364,6899911046515800735858),(365,9335070434674150654066),(366,81),(367,986406526230118514),(368,1017933926738862194),(369,124257364779122),(370,837769598330101906),(371,2535581007247792759326507889188896),(372,14351832620417824284678),(374,3894507404265225618779837653311510),(375,68312500130984656433758322),(377,10201489432),(379,37480722275694266527842348),(380,128150416794022560659816468),(381,139103388975218),(382,986407080079450226),(383,1099002568590942322),(384,842274297670066290),(386,9297992279698072502396),(387,121508719665298),(388,1099002566443196530),(390,846779546565165170),(391,16913186940),(392,842274297670320242),(393,139104060145778),(394,842274297670353043),(395,104576031409769848825667615),(396,76171366540235082543718515),(397,1098993770350174322),(398,139103791677554),(399,10551947481160811274251),(400,115461271756914),(401,15052993577442018426905),(406,1490960),(407,8670816494190054449266),(410,118759806656681),(411,98967590625448),(412,1062978718233084019),(414,139102717935730),(415,1139534962821079154),(416,124257096343666),(417,130304208887976),(420,869296444452053131),(422,18136064199188913963876374),(427,9335115473419337351282),(429,1753203),(430,12886179873),(433,623979815139043647926636904509),(434,942158),(436,139100570312818),(438,6899906537966760149106),(440,30226429398166602210934808),(444,1053962723757801586),(446,14967062642),(449,1017933924591100018),(451,1491059),(452,67103426737384449616429171),(453,71939166909345409331716210),(454,842273745968218226),(457,8670893063630325391475),(458,8191340768109532520602),(461,1139530566922109042),(462,1139535512979595432),(466,990912328974811250),(467,842273747041992818),(469,139103389237362),(470,98967926169768),(471,9334921798841533825192),(472,118760209293426),(473,1292568831210225696),(474,56524071293057989585592434),(475,102816619528327),(478,7362824205291480153206371719323709),(479,8633913931764177690667),(484,119853277724753),(485,986406526162886770),(489,977393279460065414),(491,1139513521673158810),(492,1069686582993754852333218693134),(495,1135009920837574749),(497,869296444452053127),(498,102816619602055),(499,124259109847154),(507,12027736550504451858438),(508,1139531664957284466),(511,8670956105778502656114),(512,8191340775807120490610),(514,1139539361538678898),(516,1418702609883955260),(517,34155733468823776722993184),(526,12214255649),(528,12175328519691929477130),(533,1482785),(534,7932789085461021802592),(538,6899911046515867697290),(539,34156139261164601313984526),(541,34156139369243294849949728),(554,4503229787092939360284676012457998),(563,209),(566,57491443542417847953778846112267059206),(569,12470512451469814947858),(580,309519165923766794971609792538),(584,3579078221848289452046),(585,1135012667535400991),(587,121510397894811),(589,1058470171944280203),(596,29319845736439718850330655),(597,968376736504201363),(603,105557411618831),(617,128651249950798),(621,106692315775975040398090319),(642,1004420377198420115),(657,279807093454505574191325200401),(661,1058448728581857422),(669,10551893412126692392977),(674,14362574876),(678,121510666264714),(684,827011049595584393299989028878),(685,16040878255),(686,1917155),(699,24181431311140196295327761),(704,1621353597059530792),(706,15638003880),(708,942176),(718,111225344855148633803726895),(720,95662813470735),(728,102266997989527),(750,16040935471),(768,7895909108658951888924),(770,986391134678147211),(775,1071985917487882413),(803,100616656707630),(804,58034047588597604995686431),(808,15089887040847405711394),(809,279807093454649707523289243680),(810,3514655),(811,3547451),(812,309519165923766794971811274812),(814,102258474082319),(818,16980041909),(821,1364634672860545038),(824,3449113),(825,2398346975798534291481),(829,712720),(830,968375087236817043),(831,3023135),(836,3547423),(839,3187015),(844,1022419930287661190),(851,3481903),(854,282280554095039643588122443799),(856,12986944727088460570656),(859,10551785325185745502233),(863,3121467),(865,3350845),(871,3547457),(872,828762946549137542),(874,80273610948638),(875,80273610948710),(877,80273610948720),(887,3481935),(890,279803768724178321057532600345),(892,9334921798841869369497),(900,3514715),(903,3579064710499651502097),(908,264946977058590268120166260767),(911,3383655),(914,14362001441),(917,100953939450947229094297614),(918,12987070831177367224352),(924,1292566082363932698),(926,12215058456),(939,128651249950750),(964,279798327561762288056119066655),(977,106390084321065885076414496),(980,12987016787981905428497),(992,12987016787981637378080),(994,71633024244755130426712096),(1014,138554169466976),(1020,864771402066083904),(1021,34156139261156903793066016),(1023,80273610948686),(1025,963869287847886934),(1029,80273610948704),(1034,118209782366361),(1037,24181431311140196295327758),(1039,15704416362),(1041,1135006073687965820),(1047,67103500542408130997485714),(1051,102265051004955),(1102,19647258430245742634549270),(1116,8191322758107996020886),(1129,1558361475654434842),(1143,968374535333167216),(1152,12322780866295170981919),(1157,95665095704625),(1161,3383583),(1164,19647258394225192691089440),(1167,1139544861848600780),(1168,837722313356206107),(1170,3383599),(1174,3383611),(1178,100617260703894),(1179,1059731987518848873676346228762),(1182,9298163401634934923350),(1184,828762948495417479),(1186,11806425149669892284448),(1188,14206428078128464511811598),(1192,10551947470165694996494),(1194,11142315338119512449038),(1196,532513),(1198,109413085282471),(1206,127557778735257),(1208,19647258394216945615552526),(1210,123617277192009961460531234),(1211,3121505),(1215,3514721),(1220,1292586425543950368),(1221,279807093454708262015361998880),(1223,34156139369260889183739936),(1224,3383643),(1225,2892123),(1226,104580717454738217274826811),(1227,3416379),(1230,1134987379708313724),(1233,810742502202212376),(1236,1245217),(1237,3547439),(1240,138552827887740),(1242,3416445),(1260,824242854582894622),(1264,3383631),(1268,3416411),(1273,29319661219454985995280398),(1274,837755299443515453),(1276,19647110820264355939139598),(1283,102265051201563),(1286,842274297670213779),(1287,3481969),(1288,138553096110173),(1290,3383659),(1296,102816753819802),(1299,1753200),(1304,109412398870107956041179215),(1305,385039),(1306,6442835983),(1310,8781713157805120503947),(1312,1139544860908855483),(1315,14020088508102268911676),(1318,999917328870465671),(1329,824256600021844102),(1330,828762948696866863),(1341,100059182391311),(1346,999919527894032538),(1347,10551929440923711389721),(1351,76473561169208987493032109),(1354,10551947470165694996502),(1356,264946977058585753522872246294),(1360,29319698112917294823981070),(1364,12765709902292852490266),(1369,13577312604388663763017),(1373,29319698112917294823981078),(1375,13577312604388730871887),(1378,1049460773465284818),(1380,16980312277),(1382,14631223386),(1392,999917878962176200),(1401,1134992875521319005),(1405,123616834470152191827386402),(1407,109964518949047),(1412,2398346971400487747601),(1415,116010826260627),(1418,10551929453568162258958),(1420,282280554205729115229634494482),(1423,8670969634721743126733),(1428,29319698112943135964528654),(1429,134154714284185),(1430,8191340772507713495179),(1443,1139540462862344379),(1450,34156139369251542462447686),(1452,1139544860908806301),(1460,1288114707726852118),(1463,999917324843294803),(1465,34155991687204313848217632),(1472,70427898814747242860322966),(1480,8670969634721742938251),(1483,1139516821147566234),(1484,29319845686869884500394006),(1488,1134992874514653262),(1493,12987070831176628568093),(1499,37782916796570231252451357),(1509,127557845917849),(1511,11806479192865622130720),(1512,11806479192865622065184),(1513,139103791669429),(1514,1139539913106481325),(1517,6774874518287027935400158346993738),(1525,34155991763780352463994912),(1538,986394433816969373),(1543,57128644878783260614418486),(1546,842273747645841542),(1547,309514329630138468605683433504),(1555,11806208973589042167833),(1561,981904030141407378),(1563,282280555164973319511150526504),(1567,29319845736440270149992480),(1576,846779546028318867),(1577,1855536378965327904),(1582,3732416480631746550397719739105311),(1589,999917328870326406),(1595,309519165923712737481087778833),(1598,138554371711148),(1607,1572897),(1613,12886392896),(1614,1491022),(1615,12322934001327489499150),(1618,37783211921949165929889821),(1619,1491056),(1621,1491040),(1622,1753118),(1623,1753270),(1624,102265051283483),(1628,12987070831177165439005),(1630,119861130215514),(1631,16376332488),(1632,712782),(1636,1490974),(1638,824256600088977543),(1640,16912924796),(1641,102816283992218),(1644,995415378779332754),(1654,12322906976431257542726),(1655,12322906976431257542670),(1657,968374537145409671),(1669,12987016787981905813536),(1672,1139516821147680944),(1698,15772401839),(1701,999917328870744248),(1705,106115422724249),(1706,109412682375302),(1709,100062068351030),(1711,119311374590104),(1715,942192),(1720,999917324843663443),(1723,309519165923789313519502458912),(1730,111527207249060129654824974),(1752,106115489980585),(1758,309519165923789306371401580573),(1762,8670969634171383144587),(1764,13614206068893428342816),(1769,8043645193034236928064),(1788,942110),(1799,100060793004071),(1804,119853948862539),(1805,8634076146574324023435),(1809,98967590600800),(1812,15637995654),(1814,15704965226),(1815,264946673646399610962649014286),(1816,13577312604388730609711),(1817,98967590600806),(1823,279803768724178316658479456278),(1824,11806425149670160719904),(1826,11806208974138932191257),(1829,1032518163724700932701751312410),(1832,23878056036510077672480790),(1842,12322888959833724805134),(1847,86441553765684210439553055),(1851,111234162421339913628229664),(1855,14362787926),(1876,859185698018648258062359674903),(1878,14020088509750865256508),(1891,963872037365186646),(1895,76169411027718040785748122),(1897,10551803340134145040398),(1898,1098999819476074648),(1901,940905160060981640721525850171),(1902,837712965292777487),(1921,10551893420373096783894),(1923,15348200029416728420384),(1935,15975092057907826737166),(1936,23878683284360327426474001),(1949,279803768724178326555694850080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570094 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c276801b144d 0x14e276890700a6 0xadc3f380cf16d1 0x12ac01781cf06da) (w 0x3ab2017cca70aba 0x11ac2f784f3035a 0x329c28e82b10612 0x264438d8689005e)) (q (w 0x1cb438989b50e22 0x329a017ca2700a6 0x329a017c02f00c2 0x4e41d34053809e) (w 0x25241dc82290273 0x77c0ee80cf020e 0xb6409581eb06d2 0x60419583010622))) (q (q (w 0x13c444819b00c2 0x3c0c1bb83b28257 0x6b606780eb020e 0x132c53181fb12b9) (w 0x29c09581ad0652 0xa4444481810336 0x22bc653804f00c2 0x622053c02b0fce)) (q (w 0x4ae363811d1226 0x2a1407580e50115 0x6412c802b05be 0x3fc0ac85508117) (w 0x1a0c48986710e22 0xcc406a86730d6e 0x3ac19440ff8346 0xf2c3d041598522)))) (q (q (q (w 0x4740a087c301fe 0x237c02988890116 0x56442b82fd099e 0x1f9c0158259149a) (w 0x105428b80508117 0x22c08785150a1e 0x14612c802b11be 0x1e8465382911029)) (q (w 0x133c017408b814e 0x14c46f81b70116 0x1002017c05111a2 0x3403340518a92) (w 0x14e01582ee801b 0x252033c1a10a45 0x152403c408b8352 0x1e0415487ea80f3))) (q (q (w 0x2edc3b04095911a 0x1ea43b440a78ed6 0x1f7207fc857109a 0x32ba03dc18100f6) (w 0x11a087c387016a 0x152418741598c12 0x68612c850e8337 0x194204bc0970169)) (q (w 0x65c36782b5184e 0x15cc1f8871b16e6 0x30fc20587c10a32 0x238c26781b108ae) (w 0x20844798907197e 0x94446a805f11fa 0x96414783e1085e 0x6543d281b508d6))))) (q (q (q (q (w 0x7fc1a3834500a6 0x99c2ae83270656 0x13c67981fd111a 0x3344459802b10ea) (w 0x2d40758cd0816b 0xa1205ac02b1a8a 0x174c2ba85730cd6 0x13c24941a39b0a)) (q (w 0x14ac2d081648353 0x62446280770056 0x1b1c48987eb150e 0xddc135811d0782) (w 0x223411e832f074e 0x47404a4077809e 0xa440f1839f1d9e 0x2561bb8181009e))) (q (q (w 0x1e020d6c3030609 0x6b419280cf1612 0x22341488377012a 0xc9204ac181009e) (w 0x6b61488301020e 0x22344598789120d 0xcac1148181009e 0x25604a81ad061a)) (q (w 0x157402f88d30471 0x1b1c1e182a10a56 0x1a0448988d513d2 0x26740c3860500b6) (w 0xddc1d382d5023a 0xc940d680cf076a 0x13c44682910602 0x17c469405b812a)))) (q (q (q (w 0xac1bc8c6b11aa 0x264416288c503fa 0x227436380cf01ae 0xe9c1bb811d0782) (w 0x1e9411a807706de 0xcec1a383451046 0x2234148805b0656 0x1fac4598095009e)) (q (w 0xac0d487ea8057 0x83c1298b188057 0xd540b9811a80b7 0x25622b820880ef) (w 0x254208dc5af131d 0x28f20b9c51d1312 0x37e41be41a9848a 0x100c02541b18a92))) (q (q (w 0xf0c1e287c105e2 0xdf2025c6c70e22 0x1de20dbc54906ca 0x78e2a4837d0c06) (w 0x6c40f180150e1d 0x15241be8603036e 0x1b0c0e9839083c7 0x147428d83230062)) (q (w 0x1a3c0ad41d381a6 0x113422583f7082e 0x74c2a9871113c2 0x3e41e283c1055e) (w 0xc7c4a8818b01a6 0x136426b86cf0d12 0x2afa0e9c4570922 0xad4157858105ee)))))) (q (q (q (q (q (w 0x174412f804a83f7 0x1b1c0fd83c30ba6 0x6241fb89130006 0x1474277868f0e46) (w 0x1ac42a9815b040a 0x1d04226844b19de 0x135c0e986f30e36 0x1742001c45709b2)) (q (w 0x1bcc3a08ced05ee 0x3e454a839083a7 0x1a241e183c50666 0x61a0e9c1d30d9e) (w 0x160409785d30cfe 0x7440ea80d1028e 0x1b0c39183f703a6 0x88c19182050d1e))) (q (q (w 0x135c28e851f0a36 0x20c040845709b2 0xcac31041d18006 0x1c6c2be86cf078a) (w 0x133c0e8855317d6 0x264c23641d388ae 0x2ac34141d58aa6 0x11c416580ab817e)) (q (w 0xc412d8651030e 0x75428d82230646 0xad41578811002a 0xc040808303a6) (w 0x359c26c860308ae 0x6c40db804f02ee 0x78c253854906fa 0xc7c0688186802b)))) (q (q (q (w 0xdf400a8386817f 0xdf430188cd0a92 0xdf430188e50a92 0x2c3c04340158a92) (w 0x25b42728e290992 0x5c07383471282 0x542a4837d05e6 0x1cac1e4844c802b)) (q (w 0x21f409a885c810f 0xdf400a838681a3 0x16241be40158a92 0x10b200ac0150a92) (w 0x181c20e41b181c2 0xdf40dbcc8f009e 0x76200ac0150a92 0x2a0e9c0e5001a))) (q (q (w 0xe607283e30072 0x26a4070800d0025 0x9426541d982a6 0xe403980c90226) (w 0xf320f1c01501ca 0x7ee1a78111043e 0x1cc01b8d5501e1 0x4c05d81fb0022)) (q (w 0x5fc02a81e303b2 0x26a40c7801502f2 0x45201bc02d02a6 0x1ce1a7805589ca) (w 0xea401c81d903e6 0x26a40168153006e 0xd2402a40bb831e 0xe40ec80bb0026))))) (q (q (q (q (w 0xb40a980370752 0xea01bc18f1352 0x132a01dc4e301ca 0x7640898055881a) (w 0x540b884e30076 0xdc0a989a9031e 0x542718054806f 0xec039803c8077)) (q (w 0xee0ec89a9031e 0x76401d83530221 0x19201dc9a9031e 0xdc13681751aa6) (w 0x63c01680390752 0xde4d4803b02a6 0xea401b83530799 0x26a40c7803b0072))) (q (q (w 0x4a01bc02d02a6 0x2e02005c00b001e 0x13945e5835303a6 0x132c0128044801f) (w 0x1ba009c0150232 0x3c0058013001a 0x63c27283531796 0x26a401b80c5005a)) (q (w 0x10941ca400d82a6 0x4e213860e801f 0xeb2006c00d191d 0x9614e829f043a) (w 0x602016c4e50325 0x3840b04037852e 0xee0278e2c8073 0x1600286e70841)))) (q (q (q (w 0xc3201ec0150a95 0xc82022c33b0686 0x1140108a21092e 0xafc00a839d0c72) (w 0x11606e855c8043 0x305202ac0cf126d 0x8d40c040498092 0x1be304820280cb)) (q (w 0xd6a039c0150f2a 0x51411d40bb802a 0x50c0a281da818b 0x82024c04919a6) (w 0x200c065833d04fa 0x39fc023833505ae 0x17bc6524021802a 0xc6c300893d0656))) (q (q (w 0x12428381410602 0x334c0108121007a 0xa4419a887b1006 0x39fc023804f05ae) (w 0x5426784d50e4a 0x22da010c0bb00e6 0x86010801500de 0x50419581851139)) (q (w 0x21fc6698301023a 0x1f7402782910092 0xdec1e1406f8336 0x9741cf813680e7) (w 0x3860d587b681bb 0xedc07740e58656 0x141c1458a8f071a 0xa4413e824906ae))))))) (q (q (q (q (q (q (w 0x3c600a8e7f008e 0x8a41da82930301 0xc940f580ef062a 0xa4476383b702c6) (w 0x544508e7f008e 0xc040a080e48223 0xac088804919a6 0x8401e88b701e2)) (q (w 0x5473f80470522 0x504070802a8093 0xcac45b803d01e2 0x124067838d064a) (w 0x39fc023887b0522 0x12605d8021002a 0x357c27c840f0219 0x5a416b82c717a6))) (q (q (w 0x1f1451340e1802a 0xc7476a857d0582 0x541a288db1156 0xafa072c27d0042) (w 0x38406584fb008a 0x116320827d01ca 0x186c144840f018d 0x9bc163833b1abe)) (q (w 0x38600a8e3305ae 0xdfc513816d0cf5 0x35c00a886d1156 0xa241f340e58c12) (w 0x66c072817681e3 0x2ec0248609008a 0x2bc09240e5807a 0x58c07781f90302)))) (q (q (q (w 0xd1449a88db1156 0x8400a83b701c2 0xa4430480450336 0x1c4465c8544815f) (w 0x4740a08a871226 0xa44057806f19a6 0xf4022819b01ca 0x35c05d8021002a)) (q (w 0x1f02010c0490c12 0x8465740458132 0x546564021802a 0x32ba010c1af0042) (w 0x540108049809e 0x1e54304879c8043 0x231a010c021002a 0x6436d406f9242))) (q (q (w 0x70c0e082868133 0x2e008800a815f 0x244c344871107b1 0x19ec22c853b00fa) (w 0x116403e8b2881af 0x35c3bc84ad0966 0x5402386091156 0x11c1598015195a)) (q (w 0xe9a06bcc8f002a 0x73c0e582b10a0e 0x14141c640e18176 0x181466680e101be) (w 0x5c05d80150522 0x35c657803d0042 0x5600a8049002a 0x5e14383bf0509))))) (q (q (q (q (w 0x8622b804b0ba5 0xf622885290aa5 0x1944024c323024d 0xf12025c03d0666) (w 0xae409e808b0d9a 0x1cdc010408b80fa 0x79a010c6c700e6 0x5409f850f001e)) (q (w 0x3b4c28b8128801f 0x643e18cb1105e 0x82422b881911d6 0x8b200cc015010a) (w 0x2062039c1cd039e 0x9205dc1c10502 0x7f4679832704ce 0x1bea012c0eb0b92))) (q (q (w 0x73206bc473028e 0x38600a82391c36 0x9204ac0150129 0x145c07d40258306) (w 0x3963e08d0b099e 0x16a086c655126d 0xd845e78bd10142 0x244c4cb86c7034a)) (q (w 0x16e09a837f0d02 0x113c218804d0009 0x1cb2002c0d91cca 0x27a438884f316de) (w 0x5428e86811226 0x2860948188809b 0x3664d580af01ed 0x238c46f837f029d)))) (q (q (q (w 0x219c452806f0eee 0x11c416780aa81ef 0xc412d80bf15f6 0x74428d8223032e) (w 0x135c040808303aa 0x2182001c4d90006 0x6c016403f807e 0x154c4bb8eda805b)) (q (w 0x2fe19d867c8157 0x21b2074c0e902c1 0x546a241118c06 0xdc41fe83fa8227) (w 0x8208ac0310996 0x180c6b388110556 0x15208cce6f1226 0x115c685804312fe))) (q (q (w 0x15608981808087 0x4861b281110232 0x2a5418b80cf1ae1 0x49600a89131322) (w 0xff41fd8ac90591 0x1f04267800306e2 0x146428d81250e22 0x204422b841901fa)) (q (w 0x180c6b3881f11ca 0xe00a8135094e 0x49e20c851d01f9 0x207c00188fd08ae) (w 0xd9408886031ace 0x4641b240038012 0x48408880030302 0x180c466400386b6)))))) (q (q (q (q (q (w 0x15640c540038006 0x1c444f0871b0d12 0xaac0d14119802a 0x21c4430865d0243) (w 0x21b401f80550253 0x1c40818192826f 0x8209ec90700e3 0x4f422b82ab0346)) (q (w 0x244c0c886a7015e 0x4f673780850d0a 0xdfc5e882310d91 0x22bc15580711166) (w 0x6c0898181027a 0x51e0ae830e827b 0x604267820b144d 0x51c13e81130326))) (q (q (w 0x11c66084a90a2e 0x4de0018137027a 0xd140fc84b9064d 0x4f60c9806d0756) (w 0x46c2a9857109b5 0x6c09e88750a3a 0x4a43048181008e 0x2184438803f10de)) (q (w 0xfe2ae834110da 0x1a1423586ef17b5 0x4a600a8a9503c2 0x133c09480cf0229) (w 0x129c09287110f82 0x2d400a882111e6 0x146428d80810106 0x241c22b80fd1036)))) (q (q (q (w 0x17e09a890300be 0x23fc4ca8ea91531 0xdfc28e8043026a 0x15741a0813d00be) (w 0x10e00d803f026a 0x1cac2bc800111ed 0x1a1435386ef002e 0x10c0c08e6f010a)) (q (w 0x1ab2000c03f0616 0x2f3c54a81a505d6 0xabc36786890cae 0x291c019875b056a) (w 0x22cc03a837f09a6 0x5e45688af114e 0x60421d857d0639 0x4f42d68377068a))) (q (q (w 0x5c127809b00da 0xc2c00d8001115e 0x601f855d0682 0x145c0a382db0325) (w 0xfc00080470952 0x600181370aba 0x15400bc0850241 0x23341e488a311a2)) (q (w 0x2f3c17a8268807f 0x283c36386291cee 0x1a043428913136a 0x10e1bf818b0232) (w 0x29438f858b0af5 0x7d45aa87410e6e 0x1a6c2bf83f11566 0x5c174813b02b6))))) (q (q (q (q (w 0x4c43fd82af056a 0x39dc1b8405f825a 0x10c08c873701a6 0x21c10384cf13c2) (w 0x10e253808307ea 0x1c44073804b0f2d 0x61c44e8913021a 0x1b61bf88c9100a)) (q (w 0xdc41a383fd15fd 0x133c01884cb0f2e 0x6244bf80810f82 0x1b4067810d126e) (w 0xad4157804300be 0x16bc29485250ff6 0x4f446a837f0156 0x219418584a70036))) (q (q (w 0x228c46880170302 0x233440288c90792 0xfc2ae8341119e 0xc000811f002a) (w 0x6c03880f68003 0x236c3018609008e 0xad461b40038002 0x8ac4cb8c5d034a)) (q (w 0xd340a886810656 0xdfc1858a9503ae 0xc5c05180d6802f 0x254418f87090106) (w 0x5c067805b126e 0x238c1bf84890a42 0x235c404830b027a 0xaac7174017894e)))) (q (q (q (w 0x6c00b4031946a 0xd0470c88c7114a 0x237c018818102b2 0xc2ae88dd0b12) (w 0x219c46d88c700de 0xe1c380018002 0xdfc28e82311e0d 0x1c464e8ca719a2)) (q (w 0x2b340fb8caf0036 0x49a00bc0010006 0x38b464e8cd11ab6 0x157400d815f011e) (w 0xc5668caf03ee 0x46558001002e 0x1efc50380a08003 0x622001c8e51022))) (q (q (w 0x14e400140178e72 0x138400740318a2e 0x115c68580030232 0x1b1c07940038062) (w 0x5c55089130646 0x27d43df8a071da6 0x2394082800f085e 0x71a007c0311022)) (q (w 0xad415785db05f2 0x34c07c80f506ee 0x5f421b80bd0dde 0x16421c8c9f0366) (w 0x281c288814d082a 0x13b408e8123025a 0x10422b860311ca 0x2bea00bc015091a)))))))) (q (q (q (q (q (q (q (w 0x840cb814d0486 0x1a044898433132e 0x123400b81891036 0x247c08c85ef0f82) (w 0x3c1f083fd09c2 0x1e7405880310006 0x8241328475102a 0x239427686230cca)) (q (w 0x207c6b384571022 0x180c00486d70936 0x1de2001c015054e 0x115c00188fd18ee) (w 0x1b5c24d881f1ace 0xa9c06086030012 0x2603e87788007 0x180c00081110006))) (q (q (w 0x4c421984208007 0x255464f86e91a16 0x278400f871b0312 0x8406c8913124a) (w 0xc0c080850556 0x180c6b388e51022 0xd6c000811109da 0x44c2ae400386ca)) (q (w 0xbf4070400f8756 0x2e6455d8517099e 0x3b7404a401784b2 0x21c4304804704b2) (w 0x2404a402190da 0x822018c25911f2 0xc000825905ba 0x30c168403f802a)))) (q (q (q (w 0x16c46a540418b92 0x3ac020855d045a 0xb7c542854702e2 0x3c0ff80e90a1e) (w 0x29a021c01504b2 0xb743c081a90b5a 0x172401282d10082 0x5c22b87c280b3)) (q (w 0x74067813f0166 0xb0c08e825918d6 0x5e00a855d045a 0xbf407586151171) (w 0x1642ae82ff002e 0xc401f807d0086 0x8412c80e9001e 0x3e00a80010006))) (q (q (w 0x17bc08e840906bd 0x8e4138850f0586 0x244f94017802a 0x11c513860908ae) (w 0x2544384009801e 0x214436815904b2 0x2241f782cc801f 0x105406780eb07a6)) (q (w 0x96428a82df150a 0x1054480401d802a 0x133429b83ef074a 0x4fc04c88ef032a) (w 0x62434286ef0032 0x7fc04a801d023a 0x3c042825901d2 0x115c513400f802a))))) (q (q (q (q (w 0x3c023808513e6 0x400180090302 0x59c56286188013 0x3e00a825904fa) (w 0x1ffc34080c30375 0x33c07585170316 0x47441b82df0342 0x156c1c54019802a)) (q (w 0xb0c1508181045a 0xd7c1e18e410ffe 0x4344cb86c701d6 0x640c486811226) (w 0x2184459837f115e 0xb9c06188ac8033 0x10c07581810ffe 0x229c08e883705be))) (q (q (w 0x3c45980e910c2 0x33c5d08b988043 0x94635804105ba 0xc600a80e904b2) (w 0x145c31586bf06bd 0x8e400b85ef0586 0x9642ae84d305fe 0xc9a01fc00f1166)) (q (w 0x131c13a8a4d0c2a 0xd7c06782c318d6 0x1b1c32a892d030e 0xc40c08e4104f6) (w 0xdfc00c8021007e 0x3a4457800f1166 0x56400a886104b2 0x400180091156)))) (q (q (q (w 0x31f2004c5890007 0x6a441785470026 0x172440580c30716 0x4e00a8259004a) (w 0x145c01982b90eed 0x4c2ae87ed002e 0x7fc074825911be 0x219c00788e306fe)) (q (w 0x740958e408027 0xdfc0098181146a 0x219c074800f11c6 0x236c0ac88df114a) (w 0xe00080030012 0xc00082a7021d 0x155439683c88013 0x5e00a8b1e8027))) (q (q (w 0x2a00cc2951655 0xf5415e82bb0856 0x1834392400b831e 0x13c00ec41d001a) (w 0x1574027810e8043 0x16bc0338768804b 0x21340c0803b10b6 0x13c42b80250216)) (q (w 0xbec14682e48063 0x101465780338756 0x5ec2ae804f0062 0x8cc4a8403183ca) (w 0x216c0858caf009a 0x13c012884b0202 0x1c44131872c807f 0x244c230845d136a)))))) (q (q (q (q (q (w 0x33c0c382d30d02 0x216c28e85af007e 0x215c42781010076 0x180c012810b1096) (w 0xca012c04f10a6 0x180c6578025080a 0x7942ae804f10a6 0xd2c0cc89a2804b)) (q (w 0x2c1dd835306a2 0x94080819d0017 0x546a280258062 0xce02780928063) (w 0x6c0b9807119a1 0xcc4258d5b14f6 0xc4426817b0302 0x32bc02781e5004a))) (q (q (w 0x7dc027801d009e 0x11f4099401d809e 0x740544025802a 0xab40f88284803b) (w 0x1f0c3b087bf00fe 0x5426640318f6a 0xee00a86428067 0x2b8201fc0151509)) (q (w 0x545c84041802a 0x16600a8b2c809b 0xc6202dc0151b89 0x541c4405f802a) (w 0x1b600a845480cf 0x592037c0150139 0x540ca4075802a 0x1fe00a81b880fb)))) (q (q (q (w 0x682040c0150171 0x7f40c04015802a 0x23e1208180810f 0x60204cc2791215) (w 0x9e416c409d8ab6 0x28e11381808143 0x602052cccd0301 0x36c40c040a799e6)) (q (w 0x2c662881808157 0x12aa059c27906d9 0x10d40c040b584f2 0x18603081808173) (w 0x60205ec6050301 0x3740c040c1849a 0x34e1b181808187 0x60203dc27900f5))) (q (q (w 0x2c0c040d7827a 0x10e02181808017 0x1c6038800f0035 0x9206cc01d191d) (w 0x634160402589ca 0x194c36685ad12fe 0x16b44c540dd9c82 0xddc04d83130a2e)) (q (w 0x1f9c3eb80dd81ba 0x8a073c7d30fba 0x33640c940f3803a 0x243e740f59866) (w 0x24c00040099086 0x22000c8430f9e 0x37e2004c1e5003a 0x3cc004801d0006))))) (q (q (q (q (w 0x79400e80008013 0x3ce12c80948003 0x1c4446817310fa 0x24425b89f3008e) (w 0x22243e9887910fe 0x2402a801d10ba 0x1f6c4bf80e481ef 0x32b45e88c170d9a)) (q (w 0x115c15580e70fd6 0x1f443eb87e70fba 0x2400080f70006 0x206a07bc01d00aa) (w 0x21e4068887d0832 0x6c06b40d1803a 0xcfc3048047001e 0xc9a07cc01d110a))) (q (q (w 0x1fe410a808700a6 0x96404a8043027e 0xc074887f10f2 0x15cc38c4043803a) (w 0x10c43e851d0236 0x22340e28609008e 0x244442855d01f2 0x222443c887f110e)) (q (w 0x3dc00e800310ba 0x6a021c0090002 0x199465680d705fe 0x14e13e803b013a) (w 0x14c3f58c770ec5 0x1f9c3ee87e508ae 0x10c3e887d30fae 0x2400080f7003a)))) (q (q (q (w 0x34407980468087 0x221c04884b713e6 0xc444887910fe 0x2400080f7003a) (w 0x39c3f540018086 0x1f9c3ee87e505ce 0x43e887df0fa6 0x7407b80090086)) (q (w 0x38c04383268003 0x606c80008007 0xeaa004c03d0091 0xd64000401d81ea) (w 0x10e6028000807b 0xeba005c19d0015 0x411f83990156 0x12611e8000808f))) (q (q (w 0x2029c2470001 0x514000409d84ee 0x3460a180008157 0x206bc1410001) (w 0xd9c00040d986d6 0x3ce1b7800081cf 0x207bc3730001 0xa4400040f986ea)) (q (w 0x196032800081fb 0x2047c08f0001 0xe8400041058532 0x4361cf80008217) (w 0x2087c6f90001 0xac40004111941a 0x45616280008227 0x2026c04d0001))))))) (q (q (q (q (q (q (w 0x23400040a18142 0x4665ea8000811b 0x208dcc0f0001 0x2d1c000406b80d6) (w 0x16602c8000823f 0x2091c2e30001 0xf41174125972e 0x4a66888000824f)) (q (w 0x2095c24b0001 0x354c000405b80b6 0x4c61868000825b 0x2099c3110001) (w 0x2c40004135865e 0x2ce05980008163 0x205ac0b50001 0x1a6400041378726))) (q (q (w 0x4f61d380008277 0x205cc0b90001 0xd4000413f9482 0x1860308000806b) (w 0x201ec03d04c1 0x2f4000407580ea 0x50610b8000817b 0x20a1c1630001)) (q (w 0xe340004027804e 0x41e0838000828b 0x20a3c3df0001 0xa4000414d875e) (w 0x53e5ac80008053 0x20a8c3ff0001 0x8dc000415383da 0x56e0f4800082b3)))) (q (q (q (w 0x2060c0c10001 0x67c000415d87ca 0x30e061800082bf 0x20b0c3b70001) (w 0x72400041398272 0x34e069800082c7 0x20b2c3d70001 0xac00040818102)) (q (w 0xbe01780008057 0x20b3c1ad0001 0x36403c4001818a 0x15740478caf045a) (w 0x32ba047c38700aa 0xf3a007c387001e 0xfc02080e70c2a 0x10c051807f07c2))) (q (q (w 0x6d420680768083 0x31c086816f059a 0x3b4183807f0206 0xb7c00a803f000e) (w 0x5612c80f700f2 0x38b444281bd0089 0x32ac3058c9d19a2 0x27417e84cf0c2a)) (q (w 0x10400a80d70156 0x8b417f82e101e2 0xbc0318259012e 0x23c1c380550aba) (w 0x402007ccaf001e 0x3c64780a90016 0xd143238142801f 0xcdc05f835a802b))))) (q (q (q (q (w 0x1940af80c10706 0x3c00a80550aba 0x180c05386d6807f 0x3e405e80d106b6) (w 0x23f2020c00f007e 0x3dc0b283771b7a 0xcac04587788087 0x1efc02180ab0172)) (q (w 0xd9440f88850fc6 0x104013812b0c06 0xd4030804f00aa 0x1624007803f002a) (w 0x21c01480368083 0x2f41dc81db04d6 0x1ac1c181310682 0xfc01a804101fa))) (q (q (w 0x13c02a855d002a 0xc0604029801e 0x541a380350222 0x13c01481af06ba) (w 0x1940234003801e 0x1b3c722400f824a 0x30fc38d811b1ba6 0x2b3439e87c10832)) (q (w 0xddc2678c9d1c5a 0x26c065814b029e 0x3d4017802d0036 0x9f41d5810508d6) (w 0x1542ae838705f6 0x3e001800f1992 0x424073839b01e9 0x3c1c382fb0756)))) (q (q (q (w 0x3e00180550aba 0x20c0978255024d 0xc7c6778aa90b22 0x1a244f08991142a) (w 0x154c6bb871b0e22 0x115c2d784190a3a 0x32747168cd1159a 0x3c6648055194e)) (q (w 0x2c647400f8006 0x256405487d28017 0x2e655800f0016 0x3e032815f0181) (w 0x46008810b0161 0x59408e85770ef1 0x233471984570832 0x180c1b2881f0fc6))) (q (q (w 0x44007806100aa 0x13c2008c0150cca 0x1c4451889910bb2 0x14746bb8d0b077a) (w 0x233447e88850832 0x443018365103e 0x154001804f00c2 0x460db85890016)) (q (w 0xddc5088e4b1e0d 0x4f40988139023a 0x44c074846b001e 0x1542ae82fb02a6) (w 0x18403a80fd0006 0x1962007c00b0022 0x76c069813d028e 0x3a4053846b00ca)))))) (q (q (q (q (q (w 0x54c0898e230056 0x157446e812305f6 0xc00788c700aa 0x1d407e8015009e) (w 0x3e005801100c2 0x54c052813b0185 0x3c00681af06ba 0x13c00a801101fa)) (q (w 0x1612001c0030016 0x1474629400b844a 0x26c401e8cbc801f 0x2ec3fb40119cfe) (w 0x14c19c40158386 0x9cc63e40298852 0x2ac029802901ee 0x180c36b4029809a))) (q (q (w 0x41a28256806b 0x40c564807d006a 0xc05a82a7011a 0x16f42a683388003) (w 0xd40b080490232 0xddc1764037816a 0x33c01380f306ca 0xdc003805300ce)) (q (w 0xc05a804f0002 0x4da000c3871ace 0x1bc30c81030846 0x5740b080eb00be) (w 0x2d401480350282 0x7bc46d40078006 0xcac26783650c06 0x17c037861b0c32)))) (q (q (q (w 0xa60a0815d01d6 0x51c1b28e3f0b11 0x33c013805301f2 0x1c0148067006a) (w 0x13c0008023016a 0xd6c6b38003070e 0x177401d40019bf2 0x3ca000c0030002)) (q (w 0x25c402e83770452 0xf02003c0cf004e 0xa8c152804b12ea 0x1b1c38880238012) (w 0x2784267800e804f 0x21420c890100da 0x27c1f98004801f 0x159471888ea800b))) (q (q (w 0x6dc00040298ac6 0xd61a381428003 0xde0008071195d 0x1c40b080ef0165) (w 0x4001815b0102 0x4740a2403f806e 0xc7818189019e 0xc042800100ea)) (q (w 0x21fa020c00100ea 0xcc442340438c92 0x7c00440458f26 0x32746688cab0e7a) (w 0x1b344bf86c70556 0x540148cc9128a 0x1b1c3658925141e 0xc01f8c9b128a))))) (q (q (q (q (w 0x26000802f035e 0x32ac4298d5b0345 0xbc155808502ae 0x5602280030002) (w 0x543c283310f9d 0x260d780091936 0x21343c5802310b5 0x23940134015909e)) (q (w 0x182c6688cab0e7a 0x1b1c38880af002a 0x3c0c34289130d4e 0x32ba00ac08513f2) (w 0x1e8c43e40098012 0x182443d802f01ca 0x221402089130e22 0xac03a87d310fe))) (q (q (w 0x6bc01f80090002 0xa1c1148138803f 0x77c0ee81eb0772 0x4050813302ce) (w 0x58408340238006 0x8a414381eb022a 0xf041bb8131026a 0x1a9c36380230656)) (q (w 0x21402086851226 0xa6001800100ea 0x1d426a81ef0fcd 0x3ea022c0030002) (w 0x7bc28b8057099e 0x1143ec802f1e76 0x1e1400080750006 0x8a448c40458fba)))) (q (q (q (w 0x1f9c1dc82ab0272 0x77c0ee81eb06ee 0xcac050813302ce 0x6bc00f8029008a) (w 0xfc00480030002 0x133c166887c8013 0x8342aa8cef07de 0x2b200fc0010006)) (q (w 0x401782ab01ba 0x6bc64e8003010a 0x35400a40299936 0x9c72840158662) (w 0x3c0c04489130af2 0xcc2358c3e808b 0x3c03683ef099e 0x147420c8045019e))) (q (q (w 0x213c0318853159a 0x32ac39e80150fde 0xc0428e2d19a2 0x240148c9d0002) (w 0x3e6578c9b035e 0x1d5c0178dc90b39 0x332200ac0010006 0x24400f400f801e)) (q (w 0x1d40018085003f 0x1c4434286ef0002 0x21ea014c0411226 0x21fc44380290086) (w 0x6bc00780090006 0xce2ae806a8053 0x7ac09940438002 0xaac4a282850656))))))))) (q (q (q (q (q (q (w 0xca022c0010006 0xce000800f0012 0x2443f801f110d 0x403a8003010a) (w 0x244c38886850dde 0x7e00781af0082 0x21400f8045005d 0x1a9c00080750006)) (q (w 0x10448986c70d0a 0x51200fc00f035e 0x9c579800701ae 0x237c47580690026) (w 0xcc01587a10432 0x11400f80af0e22 0x1a9c48986c70052 0x1d404280410d0a))) (q (q (w 0xc00781af0002 0xcac1bb8166800f 0x1d5c01780150ca6 0xac00080750006) (w 0x1f4c65687dd0002 0x240d78033000e 0x21404a4007801e 0xc3f188ab11b6)) (q (w 0xec2ee80028013 0x22009c03f001f 0x412c802f0c16 0x32ac28e86f48013) (w 0xc64e8cd1159a 0x1c0178013009e 0x13c66480090002 0x1c027873d000e)))) (q (q (q (w 0x68c156832c8013 0x211c429884d1ab6 0xc027800914f6 0x32bc0008007005e) (w 0x1e4d48007009e 0x145c36a8e3f0ffd 0x16c004c0cf0362 0x144012802f01f6)) (q (w 0xc1e584e504b2 0x2a009c001000e 0x4c657400b8822 0x20407186d08027) (w 0x3f4108834702a2 0x1ca00ac001000e 0xf2c12c802500b6 0x4a00fc001000e))) (q (q (w 0x2407d4013802a 0x1c001805105fa 0x26000825900b6 0x1a244f080050311) (w 0x5a002c71b0e22 0xe400480c90a6a 0x1c0008259005e 0x5ac0df8c9c8013)) (q (w 0x56000802f0006 0x29ec4298d5b0241 0x32ac00a8843108e 0x33240018001005e) (w 0x5601b80130022 0x84440a80b70491 0x4c00080fd000e 0x4e41dc4013802a))))) (q (q (q (q (w 0x29940b181df03ba 0xd406f80e3020e 0x1c0018211068e 0x54009800101fa) (w 0xb7c73f4013991e 0xeaa00ac0cf01b6 0x5e2ae80010426 0x38402c843d0a8d)) (q (w 0x964012822d013a 0x407880070796 0x5e00b855d195e 0xfbc20a80891939) (w 0x1c27282cd0536 0x5465780010006 0x4c000801701ae 0x540008092802b))) (q (q (w 0x414016801c802b 0x5e003800105f6 0x401782ab0401 0x157400b8c9b0006) (w 0x542ae80170022 0x10c008ccc90026 0xd1c01140158026 0x1a143538085000e)) (q (w 0x5400180750082 0x1d8a00ac0110002 0xddc00182291e42 0x2ac01e87da802f) (w 0x1f640158017027a 0x205402189d902ce 0x3f40038211068e 0x1f4c00080750026)))) (q (q (q (w 0x466478011002a 0x27847078283034d 0xfbc3a087371e3e 0x47415084130ba2) (w 0x4940948221043e 0x43c0a680c9018e 0x9fc2d685bb0b32 0x4fc08f811907f2)) (q (w 0x119c01780090036 0x401d804f05ba 0xc5198159001a 0xc2ee80070022) (w 0x2eac01840098076 0x1a1448986a70e22 0x1f8c0a487e6801b 0x3458a87630fae))) (q (q (w 0x1407f400d9466 0x214c3d681550a5a 0x1f3c3f788470ed2 0xb7473f807b001a) (w 0x4b4010801f061e 0x24008804f000e 0x161c0018a3309da 0x154c04c4005801e)) (q (w 0x244c50787110ba6 0x45c067818b0d0a 0xec4066857d0016 0x139401c802f12da) (w 0x6409682dd0006 0x4008800706a6 0x845088cc9195e 0x440278007025a)))))) (q (w 0xc51980050012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570094 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z966 u115 115),(R u34 Z1810 34),Z3016⟩,⟨⟨Z315,Z4071,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),Z2109,Z3462⟩,⟨⟨Z592,Z4159,Z592,Z592⟩,(R u82 Z1323 82),Z2309,Z3729⟩,⟨Z726,Z1506,(R Z2671 u60 60),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z1877,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4103 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,(R u98 Z2160 98),Z3524⟩,⟨Z620,Z1381,Z2335,Z3793⟩,⟨Z786,Z1535,Z2739,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,Z1063,(R u98 Z1938 98),(R u127 Z3260 127)⟩,⟨⟨Z471,(R Z4120 u120 120),Z471,Z471⟩,(R (R Z1234 u72 72) u120 120),Z2209,Z3602⟩,⟨Z654,(R u124 Z1427 124),(R Z2377 u112 112),Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1629 u31 31) u64 64),Z2799,Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4053 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1095 18),Z2028,Z3366⟩,⟨⟨Z542,(R Z4138 u112 112),Z542,Z542⟩,Z1277,(R u124 Z2257 124),Z3651⟩,⟨Z698,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),(R Z3896 u72 72)⟩,⟨(R u82 Z909 82),(R u98 Z1735 98),Z2947,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3999 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R u98 Z1827 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4075 u120 120),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1156,(R u34 Z2119 34),Z3467⟩,⟨⟨Z598,Z4166,Z598,Z598⟩,(R u82 Z1332 82),Z2317,Z3739⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,Z2710,Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4019,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z1898,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),(R Z4107 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1190,(R u59 Z2173 59),Z3542⟩,⟨Z626,(R (R Z1393 u95 95) u123 123),Z2343,Z3803⟩,⟨Z792,Z1540,(R Z2751 u125 125),Z3942⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,(R (R Z1979 u47 47) u55 55),Z3319⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,Z1242,(R Z2220 u123 123),Z3615⟩,⟨(R Z666 u79 79),Z1432,(R u127 Z2420 127),Z3855⟩,⟨(R u82 (R u65 Z859 65) 82),Z1644,(R u127 Z2847 127),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z249,Z4057,Z249,Z249⟩,(R u82 Z1109 82),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3399⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,Z1286,(R u124 Z2269 124),Z3670⟩,⟨Z707,Z1481,(R u98 (R u82 Z2577 82) 98),(R Z3901 u72 72)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4005 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z984 18),(R u98 Z1841 98),(R u124 Z3111 124)⟩,⟨⟨Z369,Z4081,Z369,Z369⟩,Z1167,(R u34 Z2132 34),Z3493⟩,⟨Z612,(R u59 Z1350 59),(R Z2326 u125 125),Z3758⟩,⟨Z778,Z1525,(R (R Z2724 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,(R u34 Z1906 34),Z3221⟩,⟨⟨(R u65 Z441 65),(R Z4111 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1198,(R u59 Z2186 59),Z3568⟩,⟨Z632,Z1400,Z2361,Z3813⟩,⟨Z796,Z1546,Z2761,Z3946⟩⟩,⟨⟨⟨Z218,Z4043,Z218,Z218⟩,Z1076,Z2013,Z3328⟩,⟨⟨Z513,(R Z4129 u120 120),Z513,Z513⟩,Z1259,Z2224,Z3620⟩,⟨Z671,(R u124 Z1438 124),(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨(R u18 Z886 18),(R (R Z1655 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z282,(R Z4061 u120 120),Z282,Z282⟩,(R u82 Z1119 82),Z2083,Z3434⟩,⟨⟨(R Z564 u79 79),Z4148,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3686⟩,⟨Z714,(R (R Z1496 u95 95) u125 125),(R u59 Z2596 59),(R (R Z3906 u72 72) u103 103)⟩,⟨Z935,Z1752,(R Z2989 u60 60),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4009 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),Z1866,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R Z1177 u95 95),(R u98 Z2151 98),Z3500⟩,⟨Z616,(R Z1362 u31 31),Z2330,Z3763⟩,⟨Z782,Z1530,Z2730,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z175,Z4029,Z175,Z175⟩,Z1053,(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,Z2200,Z3591⟩,⟨Z650,Z1421,Z2365,Z3827⟩,⟨(R (R Z826 u79 79) u112 112),Z1552,Z2778,Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1088 18),Z2020,Z3341⟩,⟨⟨Z530,(R Z4134 u112 112),Z530,Z530⟩,Z1268,Z2241,Z3637⟩,⟨Z690,Z1447,Z2488,Z3878⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1666 1) 34),(R u59 Z2926 59),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z307,(R Z4067 u103 103),Z307,Z307⟩,Z1129,Z2096,Z3452⟩,⟨⟨Z575,(R (R Z4154 u115 115) u120 120),Z575,Z575⟩,Z1311,Z2303,Z3704⟩,⟨Z720,Z1501,(R u59 Z2614 59),(R (R Z3912 u72 72) u115 115)⟩,⟨Z948,Z1781,Z2997,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3996,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z967 u115 115),(R u34 Z1813 34),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z318,Z4072,Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),(R Z2112 u97 97),Z3463⟩,⟨⟨Z593,Z4161,Z593,Z593⟩,(R u82 Z1325 82),Z2311,Z3733⟩,⟨Z735,Z1507,(R u124 Z2693 124),Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1011 82),Z1886,Z3177⟩,⟨⟨(R u1 Z421 1),(R Z4104 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1184,(R u98 Z2161 98),Z3536⟩,⟨Z621,(R (R Z1389 u95 95) u123 123),Z2339,Z3794⟩,⟨Z787,Z1536,(R Z2747 u125 125),Z3937⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4035,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1064,(R u98 Z1948 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z472,Z4121,Z472,Z472⟩,Z1235,(R Z2217 u123 123),Z3604⟩,⟨Z663,Z1428,(R Z2378 u112 112),Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1630 u31 31) u64 64),(R Z2801 u120 120),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4054,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),Z2029,Z3380⟩,⟨⟨Z546,(R Z4140 u112 112),Z546,Z546⟩,Z1280,Z2258,Z3652⟩,⟨Z700,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),(R (R Z3897 u72 72) u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1736 98),Z2948,(R (R Z3975 u79 79) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R u98 Z1828 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4076,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1158,(R u34 Z2125 34),Z3488⟩,⟨Z603,Z1341,Z2320,Z3741⟩,⟨(R (R Z749 u31 31) u47 47),Z1514,Z2719,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,(R (R Z1900 u97 97) u103 103),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z429,(R (R Z4108 u103 103) u115 115),Z429,Z429⟩,Z1191,(R u59 Z2178 59),Z3543⟩,⟨Z628,Z1394,Z2344,Z3806⟩,⟨Z793,Z1541,(R Z2752 u125 125),Z3943⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1071,(R (R Z1982 u47 47) u55 55),Z3321⟩,⟨⟨(R Z509 u66 66),Z4126,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1245,(R Z2221 u123 123),Z3617⟩,⟨(R Z667 u79 79),(R u124 Z1433 124),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),Z1646,(R (R (R Z2855 u103 103) u115 115) u120 120),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,(R u82 Z1113 82),Z2064,Z3405⟩,⟨⟨Z558,(R Z4145 u120 120),Z558,Z558⟩,(R u18 Z1290 18),(R Z2271 u112 112),Z3680⟩,⟨Z709,Z1490,(R u98 (R u82 Z2583 82) 98),(R Z3902 u72 72)⟩,⟨Z917,(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4006 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),Z1850,(R u124 Z3112 124)⟩,⟨⟨Z374,Z4083,Z374,Z374⟩,Z1168,(R u34 Z2137 34),Z3495⟩,⟨Z613,(R u59 Z1351 59),(R Z2327 u125 125),Z3759⟩,⟨Z779,Z1527,(R (R Z2726 u55 55) u61 61),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z139,(R Z4025 u112 112),Z139,Z139⟩,Z1048,(R u34 Z1910 34),Z3222⟩,⟨⟨(R u65 Z443 65),(R Z4113 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1199,(R u59 Z2190 59),Z3572⟩,⟨Z633,Z1406,Z2362,Z3816⟩,⟨Z797,Z1547,Z2762,Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4044 u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),Z2016,Z3335⟩,⟨⟨Z517,Z4130,Z517,Z517⟩,Z1262,Z2228,Z3632⟩,⟨Z679,(R u124 Z1439 124),(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨(R u18 Z887 18),(R (R Z1656 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z293,Z4062,Z293,Z293⟩,(R u82 Z1120 82),Z2088,Z3439⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,(R u18 Z1302 18),(R (R Z2299 u47 47) u61 61),Z3688⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),(R u59 Z2602 59),(R Z3907 u72 72)⟩,⟨Z936,Z1763,(R u124 Z2992 124),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4010 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),Z1867,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4095 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1179 u95 95),(R u98 Z2154 98),Z3505⟩,⟨Z617,Z1369,Z2331,Z3764⟩,⟨Z783,Z1532,Z2733,Z3933⟩⟩,⟨⟨⟨Z176,(R Z4030 u120 120),Z176,Z176⟩,Z1057,(R u34 Z1923 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1210,Z2201,Z3594⟩,⟨Z651,(R u124 Z1424 124),Z2374,Z3829⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1606,Z2787,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4049,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z2021,Z3352⟩,⟨⟨Z531,(R (R Z4135 u112 112) u115 115),Z531,Z531⟩,Z1271,(R Z2247 u60 60),Z3639⟩,⟨Z694,Z1455,Z2512,Z3879⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1668 1) 34),(R u59 Z2927 59),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z308,Z4068,Z308,Z308⟩,Z1132,Z2102,Z3456⟩,⟨⟨Z579,(R Z4155 u115 115),Z579,Z579⟩,(R u82 Z1316 82),Z2304,Z3706⟩,⟨Z721,Z1502,(R Z2617 u55 55),(R Z3913 u72 72)⟩,⟨Z951,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2998,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3997,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z969 u115 115),(R u34 Z1814 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z320,(R Z4073 u115 115),Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),(R Z2114 u97 97),Z3464⟩,⟨⟨Z594,(R Z4162 u120 120),Z594,Z594⟩,(R u82 Z1329 82),Z2313,Z3735⟩,⟨(R Z746 u47 47),Z1510,(R (R Z2696 u115 115) u120 120),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),Z1887,Z3197⟩,⟨⟨(R u1 Z423 1),(R (R Z4105 u103 103) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1187,(R u98 Z2163 98),Z3538⟩,⟨Z622,(R (R Z1390 u95 95) u123 123),Z2341,Z3800⟩,⟨Z789,Z1538,(R Z2748 u125 125),Z3939⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4036,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1065,(R u98 Z1950 98),Z3317⟩,⟨⟨Z486,Z4123,Z486,Z486⟩,Z1236,Z2218,Z3613⟩,⟨Z664,(R u124 Z1429 124),(R Z2379 u112 112),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1631 u31 31) u64 64),(R Z2802 u120 120),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4055,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),Z2031,Z3395⟩,⟨⟨Z547,(R Z4141 u115 115),Z547,Z547⟩,Z1282,(R u124 Z2259 124),Z3661⟩,⟨Z701,Z1478,(R u34 (R u18 Z2560 18) 34),(R Z3899 u72 72)⟩,⟨(R u82 Z912 82),(R u98 Z1737 98),Z2958,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4003,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),(R u98 Z1829 98),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4078,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1161,(R u34 Z2128 34),Z3489⟩,⟨Z604,(R u59 Z1345 59),(R Z2323 u125 125),Z3745⟩,⟨(R (R Z750 u31 31) u47 47),Z1515,(R (R Z2721 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4022 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R (R Z1901 u97 97) u103 103),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4109 u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1192,(R u59 Z2180 59),Z3553⟩,⟨Z630,Z1395,Z2345,Z3808⟩,⟨Z794,Z1542,Z2753,Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4041 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,(R (R Z1983 u47 47) u55 55),Z3325⟩,⟨⟨(R Z510 u66 66),(R Z4127 u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1247,(R Z2222 u123 123),Z3618⟩,⟨(R Z668 u79 79),(R u124 Z1436 124),Z2446,Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1653 u95 95),(R (R Z2880 u55 55) u64 64),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4059 u115 115),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1114 82),Z2070,Z3422⟩,⟨⟨(R Z559 u79 79),(R Z4146 u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1293 18),Z2276,Z3682⟩,⟨Z711,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3903 u72 72)⟩,⟨Z924,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),Z3982⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,(R u82 Z997 82),Z1852,(R u124 Z3113 124)⟩,⟨⟨Z377,(R Z4085 u112 112),Z377,Z377⟩,Z1174,(R u98 Z2145 98),Z3496⟩,⟨Z614,(R u59 Z1357 59),(R Z2328 u125 125),Z3761⟩,⟨Z780,Z1528,Z2727,Z3929⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4027,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1051,(R u34 Z1917 34),Z3223⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1200,Z2197,Z3582⟩,⟨Z634,Z1411,Z2363,Z3823⟩,⟨Z815,Z1548,Z2768,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2017,Z3337⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,Z1264,Z2230,Z3633⟩,⟨Z680,(R u124 Z1440 124),(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨(R u18 Z890 18),(R (R Z1657 u95 95) u128 128),Z2912,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4064,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u82 Z1121 82),Z2091,Z3445⟩,⟨⟨Z569,Z4152,Z569,Z569⟩,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),(R u59 Z2603 59),(R Z3908 u72 72)⟩,⟨Z938,Z1765,(R u124 Z2994 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),Z1868,(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4097,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1180 u95 95),(R u98 Z2157 98),Z3517⟩,⟨Z618,Z1370,Z2332,Z3773⟩,⟨Z784,Z1533,Z2736,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4031,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1058,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4118 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1213,Z2203,Z3595⟩,⟨Z652,Z1425,Z2375,Z3830⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z1620,Z2788,Z3954⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1093 18),Z2025,Z3355⟩,⟨⟨Z536,(R Z4136 u112 112),Z536,Z536⟩,Z1273,(R u124 Z2252 124),Z3641⟩,⟨Z695,(R (R Z1469 u31 31) u61 61),(R (R Z2537 u97 97) u115 115),Z3881⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),(R u59 Z2928 59),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z309,Z4069,Z309,Z309⟩,Z1135,Z2103,Z3458⟩,⟨⟨Z587,(R Z4157 u115 115),Z587,Z587⟩,(R u82 Z1319 82),Z2306,Z3725⟩,⟨Z722,Z1503,Z2647,(R (R Z3914 u72 72) u120 120)⟩,⟨Z960,Z1799,(R u124 Z3003 124),(R Z3993 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,Z1824,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4074,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R (R Z1155 u31 31) u55 55),(R Z2115 u97 97),Z3465⟩,⟨⟨Z597,(R Z4164 u120 120),Z597,Z597⟩,(R u82 Z1331 82),Z2315,Z3738⟩,⟨(R (R Z747 u31 31) u47 47),Z1512,Z2700,Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4018,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,Z1888,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4106 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1188,Z2170,Z3540⟩,⟨Z624,(R (R Z1392 u95 95) u123 123),Z2342,Z3801⟩,⟨Z790,Z1539,(R Z2750 u125 125),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4038 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1069,Z1955,Z3318⟩,⟨⟨Z497,(R Z4124 u112 112),Z497,Z497⟩,Z1241,(R Z2219 u123 123),Z3614⟩,⟨(R Z665 u79 79),(R u124 Z1430 124),(R Z2381 u112 112),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),Z1643,(R Z2805 u120 120),Z3960⟩⟩,⟨⟨⟨Z244,(R Z4056 u112 112),Z244,Z244⟩,(R u82 Z1108 82),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3397⟩,⟨⟨Z548,(R Z4142 u115 115),Z548,Z548⟩,Z1285,(R u124 Z2265 124),Z3665⟩,⟨Z703,Z1479,(R u34 (R u18 Z2561 18) 34),(R Z3900 u72 72)⟩,⟨(R u82 Z914 82),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),(R (R Z3977 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4004,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),(R u98 Z1839 98),(R (R u59 Z3042 59) u60 60)⟩,⟨⟨Z357,(R Z4079 u103 103),Z357,Z357⟩,Z1162,(R u34 Z2131 34),Z3491⟩,⟨Z609,Z1349,(R Z2325 u125 125),Z3756⟩,⟨Z777,Z1516,(R (R Z2722 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z1905,Z3220⟩,⟨⟨(R u65 Z440 65),(R (R Z4110 u103 103) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1197,(R u59 Z2184 59),Z3560⟩,⟨Z631,Z1399,Z2354,Z3810⟩,⟨Z795,Z1545,Z2755,Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4042,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1074,(R (R Z1984 u47 47) u55 55),Z3327⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1254,Z2223,Z3619⟩,⟨(R Z670 u79 79),Z1437,(R (R Z2456 u47 47) u64 64),Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1654 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z281,Z4060,Z281,Z281⟩,(R u82 Z1115 82),Z2076,Z3424⟩,⟨⟨(R Z560 u79 79),Z4147,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1296 18),Z2285,Z3684⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z3904 u72 72)⟩,⟨Z934,Z1746,Z2965,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z998 82),Z1854,(R u124 Z3117 124)⟩,⟨⟨Z378,(R Z4091 u115 115),Z378,Z378⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3498⟩,⟨Z615,(R u59 Z1361 59),Z2329,Z3762⟩,⟨Z781,Z1529,Z2729,Z3930⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4028 u115 115),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1052,(R u34 Z1918 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),(R Z4115 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2198,Z3589⟩,⟨Z639,(R Z1418 u60 60),Z2364,Z3826⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1551,Z2776,Z3950⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4046 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),Z2019,Z3339⟩,⟨⟨Z519,(R Z4133 u112 112),Z519,Z519⟩,Z1265,Z2236,Z3635⟩,⟨Z681,Z1441,(R Z2461 u64 64),Z3877⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1663 1) 34),(R u59 Z2916 59),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z300,Z4065,Z300,Z300⟩,Z1126,Z2093,Z3451⟩,⟨⟨Z574,(R Z4153 u115 115),Z574,Z574⟩,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨Z719,Z1500,(R u59 Z2608 59),(R (R Z3909 u72 72) u112 112)⟩,⟨Z941,Z1770,(R u124 Z2995 124),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),Z1874,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨(R u1 Z417 1),Z4101,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1181 u95 95),(R u98 Z2158 98),Z3521⟩,⟨Z619,Z1375,Z2333,Z3784⟩,⟨Z785,Z1534,Z2738,Z3935⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4033,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1059,(R u98 Z1937 98),(R Z3228 u125 125)⟩,⟨⟨Z462,Z4119,Z462,Z462⟩,(R (R Z1231 u72 72) u120 120),Z2207,Z3596⟩,⟨Z653,Z1426,(R Z2376 u112 112),Z3831⟩,⟨Z830,(R (R Z1628 u31 31) u64 64),Z2789,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),Z2026,Z3357⟩,⟨⟨Z541,(R (R Z4137 u112 112) u120 120),Z541,Z541⟩,Z1274,Z2253,Z3642⟩,⟨Z697,(R (R Z1470 u31 31) u61 61),(R (R Z2538 u97 97) u115 115),(R Z3895 u72 72)⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),Z2946,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z310,(R Z4070 u112 112),Z310,Z310⟩,(R Z1150 u31 31),Z2106,Z3460⟩,⟨⟨Z588,(R Z4158 u120 120),Z588,Z588⟩,(R u82 Z1322 82),Z2307,Z3726⟩,⟨Z723,Z1504,Z2653,(R Z3915 u72 72)⟩,⟨(R Z965 u115 115),(R u34 Z1801 34),(R u124 Z3004 124),(R Z3994 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
