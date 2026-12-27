import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1428682 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138555109113976) (lf 90119) (lf 90119)) (lf 1466419) (lf 121510733389981) (lf 3391851)) (node (lf 1543675923) (lf 139101174472861) (lf 1630362445917470794) (lf 10200924184)) (node (lf 121506572230805) (lf 7315496973) (lf 113643749955258445950812216) (lf 1876003)) (node (lf 1482921) (lf 65426781003799) (lf 3309861) (lf 835651))) (node (node (lf 11208417415) (lf 12685058227) (lf 6376054815) (lf 3539315)) (node (lf 47830836371475) (lf 680003) (lf 13577380161132188991536) (lf 86871887822876)) (node (lf 87971601793166) (lf 62127843418129) (lf 139104127525053) (lf 548910)) (node (lf 7046832169) (lf 66526963769369) (lf 3473723) (lf 835670))) (node (node (lf 15944059559947) (lf 33539064487979) (lf 1859683) (lf 3506557)) (node (lf 972865490711117960) (lf 1630279) (lf 68727597867123) (lf 138548935098396)) (node (lf 123705863954589) (lf 63228026216531) (lf 8658034785) (lf 12482953274)) (node (lf 12483649698) (lf 12765570287955625000986) (lf 3244363) (lf 15369764960))) (node (node (lf 86871083442310) (lf 33539064438813) (lf 56631493189671) (lf 13087408144)) (node (lf 120407194837147) (lf 15638012041) (lf 139104933028021) (lf 133051511095326)) (node (lf 7084274890716363292816) (lf 14832804051) (lf 3522833) (lf 1572965)) (node (lf 26941189349415) (lf 53332555816989) (lf 3244381) (lf 16912449637)))) (node (node (node (lf 13020446854) (lf 12550840499) (lf 123709890863261) (lf 3375473)) (node (lf 3422773267) (lf 4228341807) (lf 1941613) (lf 13087473688)) (node (lf 18144022454295) (lf 13758980237) (lf 16712106216) (lf 868387)) (node (lf 1876149) (lf 103367511432038939215052822) (lf 3359023) (lf 917571))) (node (node (lf 40133852274697) (lf 16443220149) (lf 106390194929471084095537232) (lf 3375481)) (node (lf 10268893319) (lf 1728707) (lf 65428794531891) (lf 12886179868)) (node (lf 18144022470681) (lf 62128917192721) (lf 139104060407996) (lf 15033172014)) (node (lf 11879653513) (lf 136903762026649) (lf 3244351) (lf 16643981398))) (node (node (lf 112161730035853) (lf 11584834534455804051482) (lf 125359560868002) (lf 3408255)) (node (lf 32437673631771) (lf 12027736542807803314182) (lf 68727329415221) (lf 102265185058846)) (node (lf 123705863954577) (lf 102158438020455122562727954) (lf 3260675) (lf 15369453626)) (node (lf 4094042157) (lf 121510733439131) (lf 3359063) (lf 133055940280416))) (node (node (lf 82209907429036952849072140) (lf 11658617006051033448476) (lf 13208400238163494748198) (lf 9664503824)) (node (lf 119857371906203) (lf 58829979607051) (lf 9298276040562678857908) (lf 1335342)) (node (lf 352291) (lf 14564368533) (lf 3490077) (lf 1572976)) (node (lf 11142112670088899674126) (lf 53332555767837) (lf 3440993) (lf 16241279078)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 8265136760400524181660) (lf 3482023)) (node (lf 29139004497941) (lf 106115557105825) (lf 68727060930637) (lf 10201374744)) (node (lf 86441664369572614550765582) (lf 14832738445) (lf 2072701) (lf 16241279011)) (node (lf 56628003266567) (lf 53332287348761) (lf 3506479) (lf 16643981379))) (node (node (lf 900812294652502150) (lf 1458342) (lf 106390194929469984315408416) (lf 3473785)) (node (lf 31337759301641) (lf 1679555) (lf 13651122103080490516530) (lf 119857237147676)) (node (lf 53328528793625) (lf 14027399313) (lf 974943) (lf 868398)) (node (lf 1400875) (lf 136903761928345) (lf 3195205) (lf 15369715802))) (node (node (lf 25840603766799) (lf 103916399648939) (lf 958565) (lf 3539327)) (node (lf 50031738724379) (lf 7047028807) (lf 112434676543674628493180980) (lf 10603905054)) (node (lf 123705863938201) (lf 5973385299) (lf 3416479) (lf 133053390143546)) (node (lf 12684992683) (lf 990912328639266970) (lf 3490135) (lf 1876070))) (node (node (lf 114910844559503) (lf 139101174472891) (lf 62129454243881) (lf 9664593936)) (node (lf 85835946946058649289785356) (lf 1679437) (lf 7986896999) (lf 1573027)) (node (lf 1400995) (lf 52232775721043) (lf 3440927) (lf 704579)) (node (lf 62125695688749) (lf 105181121517887267174711324) (lf 3539297) (lf 16241279082)))) (node (node (node (lf 11208302727) (lf 7852171315) (lf 6510338135) (lf 3391859)) (node (lf 47830433718291) (lf 106115489988768) (lf 70926084186217) (lf 10201464856)) (node (lf 88521357582479) (lf 1663119) (lf 14020102025498824769596) (lf 16912449571)) (node (lf 1384489) (lf 53332287332377) (lf 3309875) (lf 14630469718))) (node (node (lf 5033287691) (lf 66524279119897) (lf 123709823844560) (lf 3391869)) (node (lf 720660063086346376) (lf 1876169) (lf 134156727894194) (lf 10469851164)) (node (lf 53328528777233) (lf 1008921229187940496) (lf 8658067577) (lf 16912449582)) (node (lf 58827026554891) (lf 1794139) (lf 3162439) (lf 133055537627226))) (node (node (lf 87420906365063) (lf 103366643761306) (lf 2007269) (lf 10939924496)) (node (lf 50029859659787) (lf 14564335817) (lf 136905641320629) (lf 15369224222)) (node (lf 106113677861009) (lf 7852466261) (lf 3383707) (lf 1597632)) (node (lf 15906250925) (lf 1810525) (lf 3440987) (lf 1876080))) (node (node (lf 7674566190327676371080) (lf 106115557138589) (lf 136355080077480) (lf 85772107743256)) (node (lf 85837127663781805736230924) (lf 5167996941) (lf 66528306077785) (lf 14630469667)) (node (lf 1384611) (lf 52232775721031) (lf 3178789) (lf 15033172035)) (node (lf 106114751733905) (lf 123709890977949) (lf 3408231) (lf 16643981424))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878454323) (lf 139103053766813) (lf 3441003)) (node (lf 1812127763) (lf 139100905906333) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 121508719730837) (lf 14027432139) (lf 113643749955258445145505848) (lf 1876131)) (node (lf 1876137) (lf 103367511432038939215151174) (lf 3326245) (lf 1597542))) (node (node (lf 13355901063) (lf 12148170901) (lf 1843297) (lf 3277173)) (node (lf 47830836371463) (lf 811075) (lf 13577380161132188794928) (lf 10940022812)) (node (lf 87971601760398) (lf 62128917192777) (lf 139104597410012) (lf 1597486)) (node (lf 11879653543) (lf 66526426767385) (lf 3506491) (lf 868438))) (node (node (lf 24740957921293) (lf 32439015923739) (lf 63229100089443) (lf 3539325)) (node (lf 1269787) (lf 56630687899719) (lf 66528306159701) (lf 10603487262)) (node (lf 106113677910169) (lf 63227757748243) (lf 8657969249) (lf 119859250413626)) (node (lf 1417261) (lf 12765570287955624935450) (lf 3342667) (lf 15033221216))) (node (node (lf 1187857) (lf 68723570860061) (lf 13208400238713586335814) (lf 9664380944)) (node (lf 120409073885339) (lf 8560262142083443769480) (lf 9298276040563618513076) (lf 136350046027806)) (node (lf 8264866511433774596240) (lf 16443416787) (lf 3522841) (lf 1876160)) (node (lf 26941189349391) (lf 68725718605909) (lf 3318163) (lf 16913309820)))) (node (node (node (lf 1105927) (lf 16308936883) (lf 139103322218653) (lf 3408241)) (node (lf 5570256915) (lf 4228341791) (lf 68727060930667) (lf 10201251864)) (node (lf 17044242358287) (lf 14832771277) (lf 16712106200) (lf 1335402)) (node (lf 1026919682631073954) (lf 1777753) (lf 3408175) (lf 1597552))) (node (node (lf 110510650499207) (lf 16443154581) (lf 106390194929471084095537184) (lf 3408249)) (node (lf 10671546503) (lf 1859779) (lf 63228563054643) (lf 10469531676)) (node (lf 18144022470673) (lf 15101206733) (lf 1056887) (lf 827438)) (node (lf 15637815465) (lf 136904298930377) (lf 3350935) (lf 16912449622))) (node (node (lf 1171471) (lf 11584834534455803985946) (lf 827491) (lf 3441023)) (node (lf 50029859676187) (lf 13490512007) (lf 68727597867093) (lf 12886196254)) (node (lf 123708011454623) (lf 133605361361107) (lf 3293443) (lf 12483084346)) (node (lf 7315267629) (lf 121510733373595) (lf 3408215) (lf 136354475212896))) (node (node (lf 82209907429036952849072136) (lf 106115557187765) (lf 1908841) (lf 15369109520)) (node (lf 119859250954395) (lf 12175256454401242972170) (lf 8121147507) (lf 12482723875)) (node (lf 417827) (lf 16443482325) (lf 3522845) (lf 16241918066)) (node (lf 11142112670088899641358) (lf 68725987057741) (lf 3473761) (lf 16643981414)))) (node (node (node (lf 4765048839) (lf 3825639475) (lf 9298154428528259072156) (lf 3506545)) (node (lf 116560313417877) (lf 106115489988768) (lf 68727060930605) (lf 15369175064)) (node (lf 86441664369572064459407374) (lf 1712331) (lf 68727329366109) (lf 16241680498)) (node (lf 10846892702916925472774) (lf 66526426882121) (lf 3522863) (lf 16644595832))) (node (node (lf 1006739467) (lf 1458326) (lf 123709890961569) (lf 3187075)) (node (lf 48929945346057) (lf 1745091) (lf 13651122102529593851954) (lf 123155772080156)) (node (lf 53328528793617) (lf 15101206673) (lf 974911) (lf 917550)) (node (lf 32438747504683) (lf 1117015867454554312) (lf 3227973) (lf 14630568026))) (node (node (lf 25840603750411) (lf 103916399648923) (lf 1876195) (lf 83572547584016)) (node (lf 32437673615379) (lf 5973352521) (lf 112434676557187076642734132) (lf 119857371365406)) (node (lf 106113677893777) (lf 6241820755) (lf 3482023) (lf 136351925076026)) (node (lf 15906218155) (lf 120960977617050) (lf 3539287) (lf 868453))) (node (node (lf 114910844559501) (lf 139100906021045) (lf 66528037642313) (lf 133050571571216)) (node (lf 85837127537679366701088780) (lf 5436448843) (lf 7986896983) (lf 1597603)) (node (lf 1466531) (lf 48934106587207) (lf 3473695) (lf 1597526)) (node (lf 62125695688721) (lf 123709890978005) (lf 3195235) (lf 16643981418)))) (node (node (node (lf 13355786375) (lf 4094107701) (lf 6510338079) (lf 3424627)) (node (lf 17044108140551) (lf 12953452704) (lf 62129722695761) (lf 133051108442136)) (node (lf 87421577519247) (lf 114362766901390) (lf 14020102025498287898684) (lf 16912769148)) (node (lf 3288670247) (lf 66526426865689) (lf 3211577) (lf 15033172054))) (node (node (lf 2885902347) (lf 66524279021593) (lf 123709823844512) (lf 3416479)) (node (lf 972865490711134356) (lf 1745101) (lf 134156727763122) (lf 10469900316)) (node (lf 53328528744465) (lf 1728595) (lf 8658067569) (lf 12886425658)) (node (lf 58827831861259) (lf 51133398278219) (lf 3211591) (lf 136354072559706))) (node (node (lf 9731956871) (lf 102816283967642) (lf 57731273482311) (lf 9664053264)) (node (lf 50031738740763) (lf 15638077641) (lf 139104664576213) (lf 10604036126)) (node (lf 123705863905425) (lf 7852499029) (lf 3326223) (lf 1572950)) (node (lf 12684992653) (lf 53332555817045) (lf 3473755) (lf 16242221170))) (node (node (lf 7674638247921714299016) (lf 139101174472885) (lf 128108407095464) (lf 86871619387416)) (node (lf 103914654638235) (lf 6241787981) (lf 66528306077753) (lf 14631067738)) (node (lf 1417379) (lf 48934106488855) (lf 3195173) (lf 15033983072)) (node (lf 97318323159184) (lf 139103053766869) (lf 3424615) (lf 16912449648))))) (node (node (node (node (lf 1335431) (lf 11289668610479358230546) (lf 139103322218709) (lf 3457387)) (node (lf 3422740499) (lf 7084401006900703232156) (lf 1630362445917274154) (lf 12886147096)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 136905641238745) (lf 835619)) (node (lf 1482925) (lf 103366625961301253300994070) (lf 3211559) (lf 868419))) (node (node (lf 13356032135) (lf 16443154611) (lf 53332555800657) (lf 3309941)) (node (lf 87421443301511) (lf 1630403) (lf 13577380161131920359472) (lf 10469359644)) (node (lf 87421510402190) (lf 53331750363153) (lf 139104597409980) (lf 704558)) (node (lf 11342766217) (lf 136904298930389) (lf 3522875) (lf 917590))) (node (node (lf 95118293082253) (lf 94902964506261946789871642) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 17044376608787) (lf 56630687883271) (lf 66528306159669) (lf 10940039198)) (node (lf 123705863954585) (lf 63228026183699) (lf 3162371) (lf 123157785346106)) (node (lf 3288703019) (lf 12765570287405265141786) (lf 3162451) (lf 15033253984))) (node (node (lf 26939175837705) (lf 68723570810909) (lf 13208400238713586335782) (lf 119856431841296)) (node (lf 120409073901723) (lf 1663051) (lf 9150688575524852891828) (lf 138549069316126)) (node (lf 8265006124671624773784) (lf 14832836821) (lf 3244315) (lf 1572966)) (node (lf 34637770743847) (lf 68725718605853) (lf 3375457) (lf 868454)))) (node (node (node (lf 1543626759) (lf 16308986035) (lf 139103053717661) (lf 3441009)) (node (lf 5570453523) (lf 4228243487) (lf 62129722712141) (lf 119856968712216)) (node (lf 86441664369572614550798358) (lf 15906513101) (lf 16712007896) (lf 917539)) (node (lf 1368103) (lf 53332287348809) (lf 3440943) (lf 16241279043))) (node (node (lf 92919001325703) (lf 12013854871) (lf 106390194929471084095471648) (lf 3424633)) (node (lf 86871620378758) (lf 11953940565911115726914) (lf 13651122103080490647634) (lf 13087506460)) (node (lf 53328528793629) (lf 14027432081) (lf 1056863) (lf 1876014)) (node (lf 15637749897) (lf 123709622395033) (lf 3547567) (lf 123159932829786))) (node (node (lf 25839664226315) (lf 11584825526706189451290) (lf 860261) (lf 3473791)) (node (lf 32437539397651) (lf 1646665) (lf 68727597867061) (lf 10603749406)) (node (lf 88521223381137) (lf 119860996235458) (lf 3326211) (lf 12483117114)) (node (lf 7315365933) (lf 120410684874907) (lf 3424599) (lf 138553498501216))) (node (node (lf 82209907429036952849055752) (lf 106115557187757) (lf 66528037642343) (lf 9664512016)) (node (lf 1286173) (lf 14698520779) (lf 8121147495) (lf 12483584058)) (node (lf 811043) (lf 14832803989) (lf 3359007) (lf 16644571256)) (node (lf 11142112669538808283150) (lf 53332555702301) (lf 3490145) (lf 16912449638)))) (node (node (node (lf 9597689991) (lf 4094074931) (lf 9298167940976408625308) (lf 3539313)) (node (lf 1237015) (lf 12953551024) (lf 139104127393965) (lf 10201382936)) (node (lf 88521357615255) (lf 14027415695) (lf 14020102025498824900700) (lf 16643981347)) (node (lf 11342766215) (lf 66526426882073) (lf 3162419) (lf 16912449603))) (node (node (lf 1812062219) (lf 1360022) (lf 123709890896033) (lf 3219847)) (node (lf 84628054144109948558278664) (lf 1679561) (lf 134706483585203) (lf 15369207836)) (node (lf 18143888220177) (lf 123709085556881) (lf 778303) (lf 16241279022)) (node (lf 58827026571307) (lf 1008925627771322520) (lf 3293509) (lf 14630600794))) (node (node (lf 25840603750407) (lf 103366643826858) (lf 1908965) (lf 85771570872336)) (node (lf 50029859659795) (lf 14564270279) (lf 139104933028083) (lf 123155906297886)) (node (lf 123705863938193) (lf 7852433491) (lf 3514795) (lf 138550948364346)) (node (lf 12685025453) (lf 120960977551514) (lf 3359067) (lf 1876074))) (node (node (lf 114910844690577) (lf 139100906021037) (lf 66528037642281) (lf 136349106503696)) (node (lf 85837127663781805736280084) (lf 6241755211) (lf 7986798679) (lf 704547)) (node (lf 1859747) (lf 65426915254355) (lf 3490079) (lf 14630469699)) (node (lf 62125695672337) (lf 123709890977997) (lf 3342691) (lf 16912449642)))) (node (node (node (lf 10134610055) (lf 7852204085) (lf 6376087639) (lf 3473779)) (node (lf 47830836387863) (lf 581699) (lf 62129722499121) (lf 136349643374616)) (node (lf 720663361889681550) (lf 1712209) (lf 139104664527069) (lf 12482723886)) (node (lf 3825541159) (lf 66526963769417) (lf 3359035) (lf 827478))) (node (node (lf 5033385995) (lf 1405154423310975000) (lf 123709823778976) (lf 3441021)) (node (lf 972861642219094152) (lf 1876181) (lf 133605831098546) (lf 133051376877596)) (node (lf 88521357631633) (lf 63227757764691) (lf 8658067553) (lf 12482797626)) (node (lf 90067113590792198824411146) (lf 51133398278171) (lf 3342663) (lf 138553095848026))) (node (node (lf 10671497359) (lf 1548349) (lf 57731273482279) (lf 102264245534736)) (node (lf 85232590957988797898440714) (lf 15638143177) (lf 139104664576181) (lf 10604068894)) (node (lf 123708011454617) (lf 7852433429) (lf 3375377) (lf 14631305306)) (node (lf 15906349229) (lf 53332555817037) (lf 3490139) (lf 16643981413))) (node (node (lf 7674638256168252850316) (lf 106115557073053) (lf 59930565173323) (lf 10200834072)) (node (lf 121506840682651) (lf 5436448781) (lf 113643749955258445950943320) (lf 15033172003)) (node (lf 1482915) (lf 65426915254295) (lf 3227941) (lf 1876035)) (node (lf 105564995944592) (lf 121510733455517) (lf 3457383) (lf 136355683172466))))) (node (node (node (node (lf 1597575) (lf 11289920812058490978322) (lf 139103322218701) (lf 3285391)) (node (lf 5570224147) (lf 9298010295745849426076) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1302559) (lf 15906480331) (lf 136905574121688) (lf 1335398)) (node (lf 1876141) (lf 103367511432038939215151126) (lf 3309867) (lf 1597546))) (node (node (lf 22541666230281) (lf 12685058197) (lf 53332555735073) (lf 3252619)) (node (lf 10671562903) (lf 1663171) (lf 1990771) (lf 102265050841116)) (node (lf 1318945) (lf 62127843385361) (lf 139104597278908) (lf 14630469678)) (node (lf 15637749927) (lf 123709622493337) (lf 3277117) (lf 16241279062))) (node (node (lf 112160656195725) (lf 11584834534455804051498) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 17044376608779) (lf 12027664485213765386246) (lf 68727329415253) (lf 10603577374)) (node (lf 106113677910161) (lf 102157552558725185994768402) (lf 3227907) (lf 12483076154)) (node (lf 4094009387) (lf 121510733439179) (lf 3342675) (lf 15033303136))) (node (node (lf 82208726765350394861289480) (lf 68723570745373) (lf 13208400238713586106406) (lf 123154966773776)) (node (lf 102265185861787) (lf 58829979623499) (lf 9298262528114529304756) (lf 376867)) (node (lf 319523) (lf 16443449557) (lf 3326235) (lf 1572970)) (node (lf 11142112670088899674150) (lf 68725987057749) (lf 3408225) (lf 917606)))) (node (node (node (lf 4764852231) (lf 1089973376486105250) (lf 139103053652125) (lf 3457393)) (node (lf 15944596496403) (lf 1432179320012783646) (lf 62129722712109) (lf 123155503644696)) (node (lf 86441664369572614550798350) (lf 15906611405) (lf 136905574121688) (lf 1335408)) (node (lf 56628003282983) (lf 66526963769431) (lf 3457327) (lf 16241942642))) (node (node (lf 900812294115631238) (lf 11946737814) (lf 106390194929471083827036192) (lf 3449251)) (node (lf 1253401) (lf 1646787) (lf 13651122103080490647602) (lf 10469687324)) (node (lf 18144022437905) (lf 15101206729) (lf 1056831) (lf 835630)) (node (lf 1044931881915957384) (lf 136904298930329) (lf 3178821) (lf 14630559834))) (node (node (lf 25839664226311) (lf 11584834533905444192282) (lf 893029) (lf 3506559)) (node (lf 32437539397643) (lf 5436416071) (lf 112434528969722038816768052) (lf 13087522846)) (node (lf 106113677893785) (lf 133055135768770) (lf 3350935) (lf 12483166266)) (node (lf 11879686315) (lf 120960977617098) (lf 3473751) (lf 835685))) (node (node (lf 97316511015049) (lf 106115557187741) (lf 62129454243913) (lf 9664544784)) (node (lf 51131384569883) (lf 119860459299010) (lf 8121147479) (lf 1572899)) (node (lf 1368227) (lf 16443416725) (lf 3408159) (lf 16913006716)) (node (lf 1450033) (lf 68725987057693) (lf 3514795) (lf 917610)))) (node (node (node (lf 10134560903) (lf 3557187605) (lf 6510338139) (lf 3359091)) (node (lf 17044108140563) (lf 12953551008) (lf 130307430383788) (lf 10201415704)) (node (lf 88521357615247) (lf 1712271) (lf 14020102025498824900668) (lf 16644333688)) (node (lf 92370185240710) (lf 66526963769429) (lf 3277107) (lf 16913031292))) (node (node (lf 2885804043) (lf 11946737814) (lf 123709622460577) (lf 3375485)) (node (lf 119307817394327) (lf 1745097) (lf 134156727894226) (lf 10469818396)) (node (lf 53328528777241) (lf 123709085524113) (lf 1720445434319323198) (lf 16643981358)) (node (lf 58827831894059) (lf 1117012018828214424) (lf 3342661) (lf 14630649946))) (node (node (lf 9961448974183116652550) (lf 103366643826842) (lf 1941733) (lf 86871082516496)) (node (lf 32437673615371) (lf 13490512009) (lf 136905641320661) (lf 10604027934)) (node (lf 123708011454621) (lf 6241853525) (lf 3547567) (lf 1572931)) (node (lf 11879686285) (lf 120410617757850) (lf 3391835) (lf 917605))) (node (node (lf 6493974569610265067656) (lf 139100906021021) (lf 136904835670185) (lf 138548129792016)) (node (lf 85837127663781805736280076) (lf 7315497035) (lf 2039929) (lf 1335382)) (node (lf 10773348927599370633250) (lf 48934106587159) (lf 3522847) (lf 14631329882)) (node (lf 106114751766673) (lf 139103322218715) (lf 3359079) (lf 16241279088)))) (node (node (node (lf 11208351879) (lf 7852236853) (lf 6376087583) (lf 3506547)) (node (lf 47830433718279) (lf 614467) (lf 13577380161132188991568) (lf 138548666662936)) (node (lf 87971601793174) (lf 62128917192781) (lf 139104664395965) (lf 1572910)) (node (lf 3825606697) (lf 53332287234073) (lf 3391803) (lf 1876054))) (node (node (lf 5033517067) (lf 1531963) (lf 123709555343520) (lf 3473789)) (node (lf 972865490711134344) (lf 1026937276964864194) (lf 2007157) (lf 136349911810076)) (node (lf 106113677910173) (lf 63227623530515) (lf 8658034801) (lf 13087752250)) (node (lf 11544125602) (lf 12765570287955625001034) (lf 3162443) (lf 15033213024))) (node (node (lf 10671480967) (lf 33539064504349) (lf 65427989127207) (lf 12886081552)) (node (lf 102815008792731) (lf 14564270217) (lf 139104933028053) (lf 10604118046)) (node (lf 123708011454609) (lf 14564368595) (lf 3490065) (lf 15033958496)) (node (lf 8707709976289488486540) (lf 68725987057755) (lf 3539291) (lf 16644874360))) (node (node (lf 7674638256168252850312) (lf 139101174472877) (lf 59930565173291) (lf 10939990040)) (node (lf 103914386186389) (lf 7315628109) (lf 113643749955258445950943288) (lf 15033720928)) (node (lf 1417385) (lf 47834326425623) (lf 3260709) (lf 1876163)) (node (lf 105564995911824) (lf 139103053766861) (lf 3359083) (lf 138554706460786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200e33381f30e51 0x197c402c1f30e3d 0xa741518462900f 0x59c0b684649013) (w 0x203616c82be9017 0x1292407c4ed08c5 0x1440f44811900e 0x205632385f69027)) (q (w 0x1f2a2b6c6470ad9 0x18b240bc7c308da 0x18bc30648198c5e 0x191c2c4481b8c5a) (w 0x207e31785e8903b 0x13b427e462d8c5a 0x15b42f2482188da 0x14da412c1111047))) (q (q (w 0x1912413c5590c8a 0x14dc2f288298c8e 0x1672416c42f1057 0xca4336482f8c8e) (w 0x154c2fe48318fce 0x18a2234c4690bfb 0x20ce29b88299052 0x1822181c3031019)) (q (w 0x20d6322880d8c8e 0xcb61968331057d 0x157a41bc5570aed 0x834119455f8bde) (w 0x20ee40e86089073 0x20f63db83e10d75 0x194241fc64f0a6d 0x15de2bb85370aae)))) (q (q (q (w 0x21062c786110ae5 0x10ba421c0950465 0x1c7a422c3290276 0x13bc3d048478512) (w 0x10643cc484989da 0x13d43d4484b882e 0x1eb2426c8490fd6 0x212e425879b083a)) (q (w 0x1c92427c0db021d 0x2042428c73709de 0x6dc0f4481188da 0x21560b9800890a7) (w 0x15e42cac6330b29 0x17da42bc177040e 0x210408745f7901a 0x216e0a5812290b3))) (q (q (w 0x21760a781510ebd 0x1d743af83f70edd 0x10f41af830290bf 0x21861ea83d30876) (w 0x218e3b7826f0ea9 0x218c14082770e75 0x18e431d85e690c7 0x1dcc37b800890cb)) (q (w 0x1c6c3cb800890cf 0x21ae2ac863690d3 0x143a436c5ef0bd9 0x115422c87df075e) (w 0x21c6411842c90df 0x1752439c41d0da5 0x21d62f285d58c8e 0x15bc43bc63b0b3d))))) (q (q (q (q (w 0x1cfc376800890f3 0x1ddc37d80088ddb 0x21f62ea863690f7 0x21fe3ac86f10011) (w 0x1bfe37f877b0011 0xa6c440c1d5050d 0x153c2db4883852e 0xafa442c583055a)) (q (w 0x101c2028887865e 0x221a444c43b087e 0x192c29b488787ea 0x222e195843c8c97) (w 0xeb41d382bf080e 0x101415f488d9112 0x76414c488f880e 0xf52448c27f0a52))) (q (q (w 0x22561ff889385da 0x163a44bc3f710c1 0x1064433458f8aa6 0x207431b48998dfe) (w 0x1d7c20c875a9137 0x1c9420c8728913b 0x228619582be913f 0x10843d548a38ec6)) (q (w 0x10843ad48a58dca 0x1c0c00448a78d96 0xaa41e748a9857e 0x116429148ab854e) (w 0x18bc2e648ad88ae 0x1722458c571115f 0x29c05c45c98c8e 0x164e2ab85929167)))) (q (q (q (w 0x179245ac3ff057d 0x18ec31c48b78b92 0x15d62aa85749173 0x1f2a45dc1a70315) (w 0x10b245ec79b09de 0x1d522aac5550bda 0x22fe39f8749111a 0x23063cf86f70315)) (q (w 0x62a461c5af0559 0x160a38dc7e30e36 0x142a2a7c1770a9e 0x106436a458389aa) (w 0x73c12a48c58842 0x22ea463c26d052a 0x142c286845909b2 0x50c45948bb82de))) (q (q (w 0x232e40e85e49193 0x10643a048cd83d6 0x39443d48cf8e8a 0x1d6c279876a91a3) (w 0x2356432843091a7 0x175a46bc4d50971 0x172e2e588d98c76 0x1f2a46dc53f0ed9)) (q (w 0x1f2a46ec53d0a72 0x62a46fc53f0a86 0x142c28682290356 0xc1421e48e183aa) (w 0x5bc0b9823091c7 0x13dc1d7886f11c2 0x21be0ae82970536 0x89c1b681030125)))))) (q (q (q (q (q (w 0x1b1c21087248207 0x1b64210879e91c3 0x239e110823091cb 0x23a606081030875) (w 0x23ae363828b0e39 0x23ac14682890d91 0x1f7c277879e91d7 0x89c07f809291db)) (q (w 0x22cc474811f06d2 0x3fe0ae8297014e 0x1e62439c8730da1 0x21ce4398421083e) (w 0x22ce36784210ee5 0x1daa474c6cf0011 0xa3438f48ef8682 0x11b423348f18d96))) (q (q (w 0x1b8c21087a888cf 0x1ba4391800891e7 0xdb408080928dd3 0x1e6c20d86d08203) (w 0x110c36e436d918a 0x110c3e248c58dc2 0x1acc06587ac91eb 0x114c22c84b691ef)) (q (w 0x7ac420811091f3 0x5bc0cb48fb851a 0x13d427887a691fb 0x1b6c06486b691ff) (w 0x17bc32749018e96 0x240e2bb81108c9f 0x237c3e385410ff1 0x9ac104825491bf)))) (q (q (q (w 0x115422c8508920b 0x183e2a9860e920f 0x2426392838f0e6d 0x1acc3e683e50f59) (w 0x243632385fe9217 0x6dc125490f8c52 0x17c44c491184c6 0x244e317861a9133)) (q (w 0x17fa48ac0e302c5 0x185a2ffc4a1101a 0x17c433480d8c8e 0x24664868636922f) (w 0x185a48dc80d0c11 0x18a4281486b90d6 0x247e45c862a923b 0x15e42a2c6330a89))) (q (q (w 0x6e4490c1770006 0x17c37f4923836a 0x249e26086e2924b 0x18a2494c63b0c31) (w 0x12ba495c4af101a 0xdb2496c5590c2e 0xdb248bc419122e 0x17e248bc917124a)) (q (w 0x24a30cc6190c76 0x2fc135836986d2 0xba492c2970172 0x249c372492f85be) (w 0x24c61728480924f 0xa52499c0ab0011 0x7040df826d039e 0x24de45c860a926b))))) (q (q (q (q (w 0x162a49cc4bf0a2d 0x24f62cf893b8c76 0x1cda49fc2870529 0x16924a0c753036e) (w 0x20bc31b45578aae 0x250e02f81228b4b 0x251619481f30949 0x12fc29149478a5a)) (q (w 0x22d61fd88b49293 0x149a4a5c36709c9 0x1844302494d844a 0x254631d8600929f) (w 0x14a24a9c363069d 0x18bc30149558912 0x180e25684810c36 0x7a230dc557048d))) (q (q (w 0x24ec300483b9076 0x24ee29a848703d2 0xf5a4abc36b0a51 0x17124acc2a70552) (w 0x18cc2df45c58c66 0x16fe15682eb0b5e 0x221a4adc14b023d 0x221e21d843f07e6)) (q (w 0x149a4aec05f0dd1 0x122c28d495f84e2 0x258e02f887e92c3 0x12943b6846b0a0d) (w 0x16242ac86091022 0x1cec1b181b703ce 0x10d40728807079e 0x1da43b282bf086e)))) (q (q (q (w 0xcac1998123024a 0xc6c38f831d065e 0x14b443f805f0042 0x6343b187590a6a) (w 0x10743ae88a7113a 0x222c4c7670eb6 0x1d643788589004a 0x259610082328b13)) (q (w 0x1dba4b3c4e90971 0x97413184890a52 0x167c300824b090a 0x6dc0f3858b0aa2) (w 0x1cec38f8769100e 0xf2c07281490d52 0x49409180c301c2 0x229c44e818d0a6a))) (q (q (w 0x1d9c3ad841d0eba 0x24010858905ca 0x229c4b186f10eb2 0x17c01081248b13) (w 0x227624584a28c03 0x228a2fdc62f0bf5 0xafa317c759065e 0xd9415f48a387ea)) (q (w 0x7c012831a92d3 0x25b6189843892d7 0x8da4b7c3ab057d 0x185c25649718402) (w 0x6dc39d46178ab2 0x16262c4823492e7 0x120a4bac9630249 0x181425081e708ba))))))) (q (q (q (q (q (q (w 0x15442a986090b16 0x16742cf85a10ab2 0x14b4131848b0496 0x228a22ec1b70a6a) (w 0x5fc0fe455187e6 0x6ac28641fd83fe 0x1bc43ac893283ff 0x156645385890aa7)) (q (w 0x11722c4c2870531 0xcbc454459d83e6 0xf3c08d83f50636 0xcbc450459f87ae) (w 0x22a416a859e8de3 0x1bc421e843f07ea 0x52c49980050e06 0xc6c08d83d68b3f))) (q (q (w 0x229e2ce87869143 0x1ab43cb87830e46 0x39407083f70e7e 0x19841eb83cf0186) (w 0xa94450878b0666 0x167c1f983ce854b 0x7ec14c42a5854a 0x5f41e783f7050e)) (q (w 0x52c004817902f6 0x1e2a0bdc0e101ca 0x146a2cfc783114e 0x6dc24581e91136) (w 0x1e5a44dc5350a5a 0x1ab41e783f70b3e 0x1ba40bd86610e7e 0x17406180e501c2)))) (q (q (q (w 0xa9442d811f00be 0x10743b9417b8296 0x107443342a58eee 0x19fc004459f90f6) (w 0x7ec14d467f8d12 0x16ba450c181030a 0x151615680030a8a 0x16be28f822909d1)) (q (w 0x10ea0bcc1790011 0xedc453c43f0616 0x167a4bbc2b50576 0x125c291497980be) (w 0x224bdc2bf06ce 0x238a37bc6f7054a 0x1bda471c2ef0626 0x1bde4bc885b0156))) (q (q (w 0x1bec4bc893310b5 0xa9615286f7083a 0x8c237bc20d04b5 0x9620cbc181032e) (w 0x22140bb46fb84da 0xa6c0ea8296910b 0x10f416c843a9267 0x25f612e852892f3)) (q (w 0x259a4bfc3670a45 0x5cc0ba87030756 0xfdc1fa80091152 0x10fc154835f069e) (w 0x17c450817b087a 0x52c02e8319062e 0xf240bd4319854a 0x16743ea47038796))))) (q (q (q (q (w 0x19ac3a487d10fb2 0x1ad445687e30e5a 0xc4c0bd835f0de2 0x22ac21e843b0666) (w 0x38407280c30e06 0xa940a583190242 0x1c9420e872682f7 0xc662298448854b)) (q (w 0x184a224c329085d 0xdac25b459d8bde 0x149a309c34b07a6 0x208c215466b87ee) (w 0xc141e94703821a 0x27408648a187ae 0x83425e48a98842 0x260631d856e92cf))) (q (q (w 0x260e0af83350879 0x130429b88290a01 0x20ac215482989d6 0x261e46c8648930b) (w 0x12ca4c4c1dd0a45 0x1202121c4870486 0xb5c018498b8916 0xa2c086401b8036)) (q (w 0x53c14b403181b6 0x175e4c085d685af 0x26061d683a7057d 0x176a4b7c3a512dd) (w 0x121c1df86050c22 0xa2c064810c8c0b 0x194c09586788c23 0xf0443a842a931b)))) (q (q (q (w 0x263e106871c90eb 0x12e22cec59d0bd9 0xc8c24f45ed841a 0x207c215499188de) (w 0x22c408845cd8b9a 0x7e414d481f870e 0x264e0d188fc9163 0x17424cac281052d)) (q (w 0x14da327c5370c9e 0xfbc4c249978c92 0x1ce413b86a49333 0x8d24cdc3df07c2) (w 0x9bc16b499d832a 0x18e431d8648933f 0x145431dc5370c73 0x16de2db82ac8c93))) (q (q (w 0x22324d0c6370a2d 0xe94285488d82ba 0x127c2fb84629347 0x17462f785d08bef) (w 0x18e629b86390a35 0x93c4d2c5570ca1 0x208c08649a78a6e 0x26ae0a288f09353)) (q (w 0x11b4410881b093d 0x10e24d6c72f0e66 0x98c12449af863a 0x208e411810e9363) (w 0x23ac4d9c14b0e3d 0x20ce4198820936b 0x8c4119802111f9 0x26e606d89a6936f)))))) (q (q (q (q (q (w 0x142a4ddc20d11d5 0x26f615f896f06c6 0x14da4dfc8a90d8d 0x57438f4835906a) (w 0x1cbc27a87249383 0x23c413888ea9387 0x203e236880e938b 0x17a44e3c8af070d)) (q (w 0x272e1af850a9393 0x14522d9c5b30559 0x148a4e6c49f126e 0x1ca444789cf89aa) (w 0x1cb429d85430e72 0x69c23d49d18e46 0x275625f850893a7 0xca432d49d78a2a))) (q (q (w 0x16d62da82ac93b3 0x12dc25e822509d1 0x27760a588a693b7 0x10aa316c62d09f9) (w 0x17bc2ee49df825a 0x26964d285368bbb 0x142a4f0c3650a15 0x20cc39949e392de)) (q (w 0x2042419c72f09da 0x1a04323815d0c12 0x20cc29b83950c8a 0x1916399872f09da) (w 0x48a323c15d1355 0x269412448118156 0x26ae2028522934b 0x68c11849e589b6)))) (q (q (q (w 0x14dc4c383c093cf 0x10f41b2843e930f 0x27ae447852293d3 0x8da4f6c15f11e1) (w 0x14fc39b49ef832a 0x5d418c49d193a2 0x5ce0b9820e8633 0x1392107c2a90699)) (q (w 0x1164273434d88b2 0x6fe0b881be89cb 0x138a1a7c2a9069d 0x116427444e388b2) (w 0x7060b881c089cf 0x125a177c2a705dd 0xa9c181449788ae 0x11e622a84788607))) (q (q (w 0x254a23dc45508f5 0x11644a544e98552 0x16be1b585ae9297 0x1342410c53f1041) (w 0xa7c17544d188a2 0xbae22884d2853f 0x81a267c451099d 0x5ac102420782d6)) (q (w 0x64e0b38192840b 0xd1a1a4c2a10691 0x5a40de43478542 0xb2614e82c8837b) (w 0x111a163c29d058d 0x5b4222444782da 0xc620f803082db 0x2112222c0a91339))))) (q (q (q (q (w 0x5c449a44d38a86 0x11262a18448908b 0x65a0b5c16b10ad 0x1b14474417d82fa) (w 0x5a60b48922832f 0xa20bc41710e9 0x1534001454b8a96 0x151e2a380028a9b)) (q (w 0x5da001c5490005 0x15ec0bb45498af2 0x15ee2be81768af3 0x5da2bec57f02ed) (w 0x16a414741778b02 0xab62d882ac851f 0x14da2bfc6510a6d 0x17bc2b445378c9a))) (q (q (w 0x15862d685608ad3 0x15aa2b1c5ad0ac5 0x18cc2dc456b8b5a 0x16a631a85f28b03) (w 0xab22bcc6350af1 0x189c2a342ad8c6a 0x15ee313857a8a8f 0xa2d6c6270b65)) (q (w 0x181c2be40038c0e 0x152e2f1854a8afb 0x156a2d8c5e30b69 0x16ac2b3455b8b56) (w 0x15362d5854c8acf 0x220b7c16f0011 0x5c4004417582ea 0x16ae383800882e3)))) (q (q (q (w 0x222d9c7130011 0x1a8c00445b58e1e 0x178e38b80088b73 0x222f7c70b0011) (w 0x140c540098cb2 0x62e379818a800b 0x5b2223c2a3088d 0x112c223416d8546)) (q (w 0x5b6225816c8547 0x16ba223c2ab0631 0xaac0ba444b88b2 0x62e3bf818a82eb) (w 0x16aa2d7c30d092d 0x1e3c2d945ab8f06 0x16d63c585b48b67 0x178a2dcc6ad0b71))) (q (q (w 0x1e1c2f745e38f26 0x2633080088bdf 0x238a2f9c2891221 0x191c3404607854e) (w 0xccc4d68645072a 0xc7439887330916 0x8344da46278a72 0x1c9415286268c67)) (q (w 0x10e421d87390e6e 0xd9c26d84d706d6 0x1c8c18c84b7097e 0x122c4f587388c6b) (w 0x1c8c236849f0912 0x1cdc326c7310e5a 0x14dc3078733137a 0xafc39284f506c6)))))))) (q (q (q (q (q (q (q (w 0x194639787230e5a 0x1cda32cc53f0e65 0x18cc3288659137a 0x10e421d84b9063a) (w 0xd841af8363054a 0x1cb415f83190c6a 0x2ac37446358e46 0x198606889b08ca3)) (q (w 0x1a8e1f281570d49 0x25b2362c5a50a2d 0xfcc25b83cf06ce 0x1cb415f86350696) (w 0x23f231ac7230632 0x1442a46f38032 0x1b1c06d88a88e0f 0x49c0a881410d02))) (q (q (w 0xc74326873282a3 0x1c2e0ab871e8c9b 0x1c3e31a82bb041d 0x1a9420481511115) (w 0x265c2ba88770cc2 0x12da0a8c4f5107e 0xaec10787230632 0xcac21c46618c6a)) (q (w 0x1cb44ed84070e27 0xb4c44247178576 0x1c8c18c87168eff 0x18cc44547178c6a) (w 0xe2c15288328f07 0x12f44ed84070f06 0xaec39183190e5a 0x1c5c39b84bf0c6a)))) (q (q (q (w 0x83414347178cc2 0x1c7c2048933052e 0x135426c86330f06 0xa940a8898e8c67) (w 0x12f410086330e4a 0x18d439787230632 0x1c5c26a87390e4e 0x7440df41518cc2)) (q (w 0xa9612d81d184ae 0x1cda0a8c70f02a1 0x14ec39946338cb2 0x1354387c7390cb3) (w 0x152c2cc47178c66 0x198438b815090af 0xfd417683ce82a3 0x8cc01086e88cc3))) (q (q (w 0xfd43c182310e2f 0xeda3c1c1510c6a 0x193421e84391382 0x182439b83f50576) (w 0x1c9427a8783104e 0x193639781510c6a 0x10e418e83350c89 0xe2c4194645914e)) (q (w 0xfd432684bf0c8a 0x18d40a887830e4a 0x5141db46458e6e 0x2384195843d0872) (w 0x18d41fa82bb0c8a 0xfd4389464582a2 0x1c4e138866a8c9b 0x1b1c176895d0635))))) (q (q (q (q (w 0xe0c1c382c1013a 0xcac327887589ea 0x5ec38f488b89ea 0x1a0444588a791c2) (w 0x1914326838b075e 0x198419d87250f06 0x191631a81510e5e 0x2744399464d8c66)) (q (w 0x19823c1c30d0cc3 0x224a330c3cf060e 0x49c1fa88a90186 0x238e4d986c69117) (w 0x1e0c21e852f1116 0x21d42e9883707ea 0x1c9434086610676 0x1e0c21c838b075e))) (q (q (w 0x1cbc322852d0c9a 0x54631a815107ea 0x12f231ac95f0e71 0x25ea322c4b906c6) (w 0x5244f6464d9122 0x262c4a785368cc3 0x20123c1c7310e66 0x18dc25185150d46)) (q (w 0x77424b46a38c12 0x26ac43ac527100b 0x28c050854c9117 0x128c0f7829a8147) (w 0x244646c899691d3 0x102419a81550879 0x24d649b85169247 0x12da4a9c4bf0bd9)))) (q (q (q (w 0x14374495f841e 0x263e06588a892f7 0x5740ab86810d4a 0x122c31c499d824e) (w 0x271a31cc7310e66 0x14a24d5c571072a 0xcec1e949b184e2 0x271e1c380c31367)) (q (w 0x74610681d10ded 0x14522bbc5771151 0x110c24584ad10d6 0xd0439884c109d6) (w 0x43237bc7330e5e 0x1c924e8c83f0aea 0x101439c83d90dee 0x1cb415f83f30e4e))) (q (q (w 0x1cdc0a887350e46 0x17e645c85f88def 0xe1a43ec87d0781 0x2742e5c3c10b96) (w 0x27b62758341072a 0x1cb415f836b13c1 0xf0237bc6f70e46 0x32c45489f18bae)) (q (w 0x52c0ae86c70d02 0x11f428a49f3824e 0x11f645c83bf095a 0x27d61ca89c10d01) (w 0x149a4fbc9f30e3d 0x1bdc21d49f986c6 0x27f60f7829493f7 0x183c39c84a5138a)))))) (q (q (q (q (q (w 0xe1c4f685cf07ca 0x52c363809d0196 0x1a943238681072a 0x1c7c27583410e16) (w 0x54439a872f08da 0x10e4392831d0e66 0x267436345cf8dee 0x280638f89ff8296)) (q (w 0x13ac501c83f0aea 0x173c39281510e6a 0x26aa2e7c73713f6 0x13ac1a0899d013a) (w 0x574340814b0d8e 0x130424589ac933b 0xc74398864d0e72 0x1bdc0a88735087a))) (q (q (w 0x1c8c396838b0e66 0x804421464d8e3e 0x173c32687369087 0x27b41f286348c9b) (w 0x1c7c0a586c70196 0x18d638586a5136a 0x193431a899d0e3d 0xe9c1b387250d02)) (q (w 0x1c8c39682bf0b9e 0x54439a87370dee 0x274097881e8b9f 0x2741c34635872a) (w 0x267618983ce8c9b 0x148a313c4c10c4d 0x189c39c866b100a 0x10e4392899d06c6)))) (q (q (q (w 0xafc0a887350876 0x189e37b87230e5a 0x10f2402c0590245 0xafc313835f133a) (w 0x26ae37b87230e5a 0x110c410890f1315 0x1cd4398872f0982 0xf3c17287330e6e)) (q (w 0x243c3898738921f 0xd9c38f89ab136a 0x544313838b06be 0x1bdc391872d057e) (w 0x189e2e787270e6e 0x270434088a911c5 0xf4c061857f106e 0xe1a389c12709d6))) (q (q (w 0x1a04471809d0c9e 0x27d4389833b1382 0x13ac37b843b0e4a 0x1c9c39b81510e6a) (w 0x10f2389c6270b9e 0x4bc45448e3863a 0x1b1c328885a921f 0xccc18a865b121e)) (q (w 0x15fc38f8837087a 0xf3c1e980c309d6 0x20dc0a589be862b 0xc54093857f0e3e) (w 0x1a041e980c309d6 0x1c4c1af83a70e4a 0xafc2e787270c4e 0x1cdc37b87230e5a))))) (q (q (q (q (w 0x238218ac1510e6a 0x173e38f843b0296 0xc52313c1ab0535 0x12444424315914e) (w 0x7bc25244918926 0x7ea27dc4fb0536 0x1c4e14d829703aa 0x182431484fb0a05)) (q (w 0xa5a27dc62909fa 0x20d424f48a784ba 0xc541d289fa921f 0x26ae391872d057e) (w 0x1c9435183410c2d 0x1cbc2858443097e 0x10e4399831d0916 0xe9437b81510e6a))) (q (q (w 0x14cc391872d057e 0x26ac330865b062a 0x148a30bc7310e4e 0x26fe26f89ad90ea) (w 0x1bdc30b89c18e72 0xc54391872d057e 0xc4c4de83ce8c2f 0x1bdc30b89bd8872)) (q (w 0x1cb415f8315074a 0x137c28546178e46 0x15342de82c893db 0x27d627987248b7b) (w 0x13c425f88270d45 0xc7439a872f1346 0x122c21c83330cb6 0x26ac30b87270e62)))) (q (q (q (w 0xe9437b873302a2 0x1c8c39682bf062a 0xafc18a86f71382 0x26f230bc7230e5a) (w 0x1bdc30b82bf074a 0x185e18a87230e5a 0xc5430b83a50b9d 0x1c8c39682bf0dee)) (q (w 0x32c1f283c0862b 0x185e114834c8b9f 0xa6c0ea81a903f5 0x14a2351c0ff052e) (w 0x1c7a30bc5230c2e 0x1cb44bd46f7932a 0x14a4140871e92f7 0xf644cd85289347))) (q (q (w 0xeee1dd84ac9337 0x1036206840f057d 0x25fa207c4eb107d 0x26ae30b897f86ca) (w 0x13fa121c2430789 0x26f623a84a5033e 0x1a924e0c48b0a29 0x49c09686f78dee)) (q (w 0x140c10e84d093f7 0x137425c44d189fa 0x28160a6868089bb 0xe0c1c480870691) (w 0x148c1b18616810f 0x48402c86e8940f 0x9ec0fc897a80b3 0x196c44882970536))))))) (q (q (q (q (q (q (w 0x282609381390e3e 0xfc62d685e107e1 0x16b61c3833b096d 0x12bc256808d068d) (w 0xbfc17a8480811b 0xbfe432842a85eb 0x13044e043478a32 0x270625f84b88bc3)) (q (w 0x10aa505c27104b1 0xfbc4ef49c99392 0x38c07286a50d8e 0x21c6438810c93bf) (w 0x6fa506c09d1205 0x284614c8a0f839e 0x30614b81030181 0x2702081c20d0461))) (q (q (w 0x27c408644418882 0x27c61f7842c9383 0xff620083fd057d 0x1202200c555107d) (w 0x4f402c45138a26 0x144c256405981c2 0xf4c1ea833b05ca 0x144e1f786a501c2)) (q (w 0x10b42aac8650a35 0xafa432c3ef04c6 0x142a509c3b10752 0xd3c1e74a1589ca) (w 0x2866235850c942f 0x286e4138609093e 0x2ce03580b30221 0x149a50ec4e10a11)))) (q (q (q (w 0x1cca50fc4e104e6 0x12b2510c46b093e 0x1392511c64b1226 0xaec18a4a258452) (w 0x6042724a27856e 0xd142a64a2988f6 0x16dc38e82430376 0x1cac1ee83db1336)) (q (w 0x122424386e70e42 0x22d44e742438902 0xc3c18383ce9337 0x28b618582be9457) (w 0xa5203bc04500ed 0x8344db4a2f84da 0x28ce4fa87349463 0x1b1a51ac1ab08f5))) (q (q (w 0x25408480c3023e 0x17442ee83870782 0x229c38f4a37824e 0x261451cc1270c72) (w 0xe2c394872509e6 0x48251dc7350e72 0x1a9432d80e100ba 0x4c409b813b0d8e)) (q (w 0xfc2df4a3d824e 0x145424184c7147f 0x290e09d86809483 0x28de41f8a371309) (w 0x1ca439284f30682 0x285a522c38b0e6a 0x22d415f8a4785da 0x2612524c3b10752))))) (q (q (q (q (w 0x2924340838b147a 0x1c8c52287271466 0x28ce51d87290e5a 0x1ba20cdc19b1109) (w 0x12fc2854a3b80b6 0x12cc10c82ea947b 0x28f425642eb895a 0x26fe4df82be948b)) (q (w 0x2902525c2bb148d 0x1c8439587830916 0x265c4a888270c6e 0x2882520c7330e62) (w 0x4e42164a4d85e6 0x8041184a4f8652 0x142c25f84af14a3 0x110c2358465031a))) (q (q (w 0x27d432589130bf6 0x1cbc398850d0e6a 0xdcc50c846293eb 0x27d651989f49433) (w 0xf52519c59d0945 0x130428c43fd87fa 0x12840e2848294a7 0x16c40ce8177091e)) (q (w 0x130c262850308ca 0x20cc2368323063e 0x1b9c390872b0e66 0x209c31486090886) (w 0x265c4a8864b0bf6 0x10a40e2c4eb0e5e 0x13ac41385e51212 0x295639a87310e6e)))) (q (q (q (w 0x1ca252bc2ad0b75 0x25ea4fac9f514aa 0x5aa52ac27f04f6 0xb04231416b8426) (w 0x11ac0f784a08427 0xa5a52cc509052a 0x13d43974a5b82a6 0x17944e1882694bb)) (q (w 0x16c431284ce94bf 0x1cbc27a8a3894c3 0x1ce452f842b0e4a 0x13d44134a398e52) (w 0xb2252fc5e50e5e 0xc144b44a63801e 0xf1c43a89ce92d3 0xe0a43ac4d505da))) (q (q (w 0x21d418d82c10c9e 0xcec51d8a370e4e 0x1cbc18c84f5096e 0x10a418e83290cb6) (w 0x28e426a872514be 0x27d439487230e6e 0x12fc4af48758e66 0x254e4a9871c946f)) (q (w 0x1b1a415c4ed1055 0x49c04a812313f6 0x12fc2e885ac93f7 0x1cbc2768833107e) (w 0x196c51d89fb0b5b 0x20ac21584290652 0x28e439787250632 0x27d4394872310ea)))))) (q (q (q (q (q (w 0xd64530482b8e66 0x21d628d8515043e 0x188c23881c90af9 0xc7c267849f0946) (w 0x145443a8359043e 0x18e430486371322 0x270c398848b104e 0x1c8439587390e5e)) (q (w 0x27d425387290dce 0x27d42c1882b0e66 0xd6639b882b0716 0x20ac1ac84f71211) (w 0x135c28543598e52 0x20ae04a8234899f 0x18922cbc5970409 0xd7c4f648758b62))) (q (q (w 0x12ee10684ba93eb 0x27ee1c585831211 0x183c2418991147d 0x265c29b878312a2) (w 0x1c8439584f10886 0x28e639887330916 0x22bc1c48a631205 0xe40874a3f8c96)) (q (w 0xe60dd80d7090a 0x230c2c080a3147d 0xf9c21283230b6e 0x277c4d940a387d6) (w 0x1604164871d0706 0x28c46180010072 0x1c84395842f0646 0xfac1f383d90dce)))) (q (q (q (w 0x1ca41ac83df0e4e 0x15d441385e50916 0x265c4a8883f0ba2 0x109450d89088003) (w 0x28e424580010716 0x1ccc39284f30e62 0xd641ef83eb07ce 0x639c87350e52)) (q (w 0x265c4a889290a25 0x1c9c1ec87310886 0x1cbc394835907be 0x4363872509e6) (w 0x1fa000c7390e6a 0xe1c015809d140a 0xf4c309833b057e 0x15a015c72d0e46))) (q (q (w 0xac061810f006e 0x1b1c22d84a103de 0x1643c184850dd2 0xb1418d82e505da) (w 0x156c2e280870582 0x196c2db88c31476 0x1ccc24584490646 0xfac1f387210e56)) (q (w 0xf641f786a5094e 0x15d430487230632 0x265c4a8883f0ba2 0x209c2f2842f063a) (w 0xf7c39380010e62 0x1cbc27a873906b2 0x1432000c7290e4a 0x209c24586091442))))) (q (q (q (q (w 0x297439c87310e66 0x41c584251212 0x61ac87290e4a 0x11cc015c62d085d) (w 0x174430f40378646 0x15e25f84b08073 0x16dc12182e90a99 0x12cc00882c3010a)) (q (w 0x254449483870706 0x20fc4cb85d10bba 0x1cac398872f0886 0xf7400086e70e42) (w 0x13cc394835907b6 0x1c9c39a87250682 0x265c49482ea80b3 0x189439787310886))) (q (q (w 0x1641c7838d0b62 0xf6c39284f30682 0x1c84395872707ba 0x428883590e52) (w 0x6ec38e40598e6a 0x1c7c1a182710a9a 0x119425f8013011a 0x126c294852308c6)) (q (w 0x171424384810912 0xf3c2db88c305ca 0x1c84395833b06a6 0x13c41dc83d90dce) (w 0xbaa009c44305ea 0x4c256835b10ea 0x10bc17a81c50646 0x17944a889290bf6)))) (q (q (q (w 0x110c41389970c96 0x1c8439587310e66 0x428883590e52 0x1cd439784f100b2) (w 0x189450c82ea8027 0x24241c7838d0b62 0x1444390872b0e4a 0x1cd4221838b09e2)) (q (w 0x24a42fd82f50e5e 0x110c4cb864b12a2 0x13c400983570e62 0xd6439487350e5e) (w 0x12244d140138002 0x1354419873680b3 0x16424f4085897e 0x1ccc23688270c12))) (q (q (w 0xf84352800107b2 0xd64394872f084a 0x1354042873709da 0x16639780130002) (w 0x257c043c2bb092d 0x16429185270506 0x4c1ec87230632 0x1c9c1f086a50002)) (q (w 0x129202cc72906b2 0x23619484490b3a 0x30c12989a50e39 0x7741008497112a) (w 0x148c29384b904ba 0x27ec051c319010a 0x164392872f09ea 0x1ca439180010026))))))))) (q (q (q (q (q (q (q (q (w 0x23a2000c35907b2 0x1c7c4e188270c12 0x1ce439887330916 0xd640008427024e) (w 0xd041c340138e52 0x6ee1a0838280b3 0x49c0098a090ded 0x1ca41ac83d90002)) (q (w 0x4e26088328003 0x13cc04e8341103d 0x1c941a089f6838b 0x2642a242438002) (w 0xe1c00882c3098e 0x1a041a081bb095a 0x1cac1c583af0e4a 0xa0e27886e70e42))) (q (q (w 0x71c26382cf0335 0x118c23284a1043e 0x11ac31c8515093e 0xa0c21c850d07b2) (w 0x183c17482e70906 0x17ec48989511172 0x265c29b87830ba2 0x13c4221883f0c96)) (q (w 0x1b9c390872b0e6a 0x1cb40008a270de2 0x1cc4245872f0e46 0x104a0cdc7390e66) (w 0x71e21f84390e16 0x66c0a882b50756 0x1cb40008a270de2 0x1e0a0cdc7270e46)))) (q (q (q (w 0x110c26085e10776 0x192c48987270e66 0x1cdc27689971172 0x1ce4398872f0336) (w 0xe2c51b8832843f 0x1cdc3918319144e 0x410f87350336 0x1cd40a882b5038e)) (q (w 0x451386f1043e 0x285a0cdc7230e5a 0x1cda0e3c96f07ea 0x1c8c1c581c70026) (w 0x66c0008a270e5a 0x13c4221878305ca 0x1ce4398872f0e6a 0x14345268a408027))) (q (q (w 0x178418a8737059a 0x4c21c83d907ea 0x14dc3c188b90c1e 0x1cd42788443132e) (w 0x1cb40008a270de2 0x1cc4245872f0e46 0x66c1dc87390e66 0x257442d871e8027)) (q (w 0x16b404a809d0d8e 0xeb439b87250d02 0x1c8c18c838b0756 0x87e000801302a2) (w 0x22e413189530a29 0x1c9427a89970c72 0x10e41ec83f90d4a 0x122c0cd8013043e))))) (q (q (q (q (w 0x1cc439783190e66 0x451386f10e72 0x2802009c7230e5a 0x13cc501419b906e) (w 0xeac4478725087a 0x1c8c3968a270de2 0x12ca10fc0010026 0x634392834114a2)) (q (w 0x244c221846d08ca 0x192c398872f0bf6 0x1ccc10f873709d6 0x1c9a10fc7270e6a) (w 0x1cd41ec843f0486 0x87c21c840b0d4a 0x1c8c3968a270de2 0x1c9210fc0130002))) (q (q (w 0x257a0cdc57f0336 0x1c8c1c58319010a 0x410f8013144e 0x90e26a895e810b) (w 0x410f8013144e 0x66a10fc7230632 0x1cbc10f873709da 0x289c3788085087e)) (q (w 0x439387230e5a 0x7741a6866a810b 0x25bc30b8497030a 0xfdc21c8a4707ee) (w 0x289c3788013010a 0x66e00087230e5a 0x5441d588510145 0xfdc21c838b0336)))) (q (q (q (w 0x289c3788013010a 0x639687230002 0x142a009ca55052d 0xd044f9408589c2) (w 0x10f41d5888e8147 0x155c125419b887e 0x87e2a1873283bb 0x28c35242838002)) (q (w 0x2051c72502ae 0x22bc32642e78e1e 0x27fc0a585710d8e 0xd0438f80010a56) (w 0x1c943408735087a 0xebc0a8888f0656 0x1cb439183ab12de 0xb9c14187290e4e))) (q (q (w 0xbae00086330716 0x222439380a30e69 0x1cb417383d905d6 0x160c14187290e46) (w 0xa0c39482eb0872 0x4319871f05ce 0x14fc4f687368147 0x405187330de2)) (q (w 0x1c8c173872d05d6 0x291a051c2830e52 0x25bc1d283f702a2 0x1ce410f87290756) (w 0x439687230cb2 0xcac4b742838146 0xbae07383d285cf 0xa0e00082830c65)))))) (q (q (q (q (q (w 0x1ca421c83f70e1d 0x39c1ea42f5843e 0x14ec4df87388633 0x1bc419783f30e66) (w 0x87c39482f50656 0xa0c319872d0e46 0x1492000c0010146 0x28d414d40a383b2)) (q (w 0x9bc475421f85ba 0x15542154283827e 0xa0c35282f587de 0x6ac245829504ba) (w 0x4297847b0e62 0x1ce410f81270e66 0x87e16e838b0e52 0xcbe517826b12f5))) (q (q (w 0x146c1acc48b0e61 0x10ac2f388b9071b 0xeee14186a507de 0x14241edc36709c9) (w 0x109e4dd823087bb 0x54c0fd818507b9 0x275a22dc297052a 0x179c45c87310916)) (q (w 0x116c35283ef0856 0xe2c39c87330a5e 0x116e0008297024e 0x17ac30783590945) (w 0x196c263c3290892 0x14bc22d81f90a27 0x7bc1c587390e66 0x414b8127052a)))) (q (q (q (w 0xca4519844888b7 0x7e40fb897a8aab 0x1cc424585550cb6 0x14bc22d850909b2) (w 0x7bc1c587390e66 0x414b8127052a 0x142222dc21f0e52 0x5cc11844d98452)) (q (w 0x22e44ea85188ab7 0x1a941f7842b0bce 0x429781270506 0x131a2c0c25d0e72) (w 0x196c13786a50272 0x25ec0d181f90ab6 0x160414d81ef03aa 0xe2c39c87330a5e))) (q (q (w 0xd1a263c00109b2 0xa0c352858187de 0x974000852f024e 0xfbc09c83468b5b) (w 0x17163288234868f 0x7544bd81a3084e 0x142425f85ad0536 0x422d84d9098e)) (q (w 0x87c1c587290e72 0x132c1338884843f 0x146c18f832308ea 0x22e425184a10a2a) (w 0x10ac2f585e70c1e 0x1a944bd83ef0422 0x196c0fc815303ee 0x1b9c390872b0aaa))))) (q (q (q (q (w 0x49c0f780010a5e 0xa5414b83590423 0x116e39b838b0e52 0x48a263c1a30ab5) (w 0x1a0402e84d9814e 0x29c52185548b5b 0x68c0fc82350cb6 0x9bc13c88eb12f6)) (q (w 0x7540f780010a5e 0x1284236872e8c2f 0xfbc28d863f0c1e 0x1cc424586170d4a) (w 0x4297829b03de 0xeea30bc25d0716 0x116c12e8617024e 0xe2c39480010a5e))) (q (q (w 0x9a428c43bb8e6e 0x15f424885a707ce 0x206428089bd0472 0x179c2f4860f1172) (w 0xca4224828b0bd6 0x4fc32d86810d8e 0x1cac0768153029e 0xdc24986e70e42)) (q (w 0x14bc29981270982 0xcfc10242698002 0x16540b684ad095e 0x12442a785490bea) (w 0x994131847502db 0x206428c84fd1042 0x179c2f4880d1172 0x1a941f7842b0bca)))) (q (q (q (w 0x1cac260803704d2 0x14cc29786e70e42 0x124c24581270002 0x9a61af820e806f) (w 0x48a19fc3bb0e65 0x87c19f43bb80ba 0x194408f421f8e72 0x132c24840e181c2)) (q (w 0xd7c1a7433f899a 0x11cc0b6445b87a6 0x99c132826308ea 0x178428a84fd1042) (w 0x14cc29784c10a32 0x179c45c85e5101a 0x1a020b6c5e91032 0x8ec2d6449389b2))) (q (q (w 0xc8c19484910cb6 0x1cac25284a10a06 0x14cc29786e70e42 0x14bc23a8503033e) (w 0xdc28a44d98a66 0x1406000852f0982 0x14bc23a823b0a05 0x109c39a45498a66)) (q (w 0x68c28787370982 0x23ac135897b0356 0x414b829b03aa 0x11cc252450f897e) (w 0xcfa2cac52f0646 0x1334265859509b2 0x12fc287850b0e6e 0x22e440c85190a36))))))) (q (q (q (q (q (q (w 0x17ac2f385e90c1e 0x14bc37387210e56 0xa5c12e829b03de 0x4dc24944d98002) (w 0x9e447586a500ba 0x196c0fc897b04d6 0x136421584290652 0xa5c14d81d50a5e)) (q (w 0x38447544938002 0xfbc39386a504de 0x7fc4bd44d987be 0xa6c0ea850b0452) (w 0x1bc389450f852e 0x165605f81230352 0x1364249850f1211 0x124e3998001052e))) (q (q (w 0x143423583590941 0x14bc21585eb0c1e 0xd660f781270002 0x1cd44dd8717084d) (w 0x22e41ac87370a02 0x49c297842b0bce 0x144a1acc001052a 0xa540f78359028e)) (q (w 0x49c000852f0e66 0x1ce4394821f0926 0x109e06883c086b3 0x22e41ac825d0719) (w 0x4297842b0bce 0x87c24981270e66 0x1c921acc7390e52 0x564340838d8722)))) (q (q (q (w 0x129426cc3290cb6 0x140629785eb0c1e 0x140426cc4d90859 0x4297850d08d6) (w 0x1292280c1ef024e 0x99428c450f88d6 0x128c23a84f90922 0x179c30788b9094a)) (q (w 0x196c194842d0bd6 0x1a0416b81590d4a 0x1cdc1cb839d0742 0x1cac14a81ef0a02) (w 0x429786e70e42 0x28f428c4397824e 0x1362280c52f09f3 0x14bc280864110da))) (q (q (w 0xe5c12e81270002 0x146419f851a89b3 0x10b40cc85e71172 0x196c4758329065e) (w 0xe8434081590286 0xa4426c8737073a 0x1cac1ac839704ba 0x429786e70e42)) (q (w 0x87c24981270e66 0x842197c7390e52 0x143439b83a1006e 0x73c39a81fb0356) (w 0x38c12b82591376 0xa0c34088eb052a 0x1a940a9814f027e 0xcbc1ef83ef0e4e))))) (q (q (q (q (w 0x1ce439980010926 0x124201bc21f0e52 0x1532108c47308ea 0x209a06bc0d301ae) (w 0x38c12c421f89e2 0xcbe1f084168507 0xcfe1b3835f096d 0x228a1acc2210a4d)) (q (w 0x504090435f86ca 0x21d4268439781be 0x11d6199843c873b 0x2602249c279052d) (w 0x6a400d44d99246 0x14a200dc07900fa 0x51c14d407d83b2 0x16627980588a03))) (q (q (w 0x144e065841f021d 0x25822d3c1390d41 0x169613185f30b4a 0x25822d6c8b507a5) (w 0x142a30bc32911aa 0x12b2312c50d1452 0x78424146198c32 0x17f44a784a108ca)) (q (w 0x18b6298852d0c1e 0x18ce44e81b71075 0x28b231cc62d0c7d 0x19361eb83d506c2) (w 0x106432cc0ab10cd 0x1c2e02f88108def 0xdb2387c36d0dfe 0xdb238bc9170246)))) (q (q (q (w 0x1c5c38784190cb2 0x1c5e0b982328e1f 0x1d7a3c1c1470ab1 0x1c3c1b68803028e) (w 0x6440c789209023 0x22742ce8430903f 0x20ee1f785a49067 0x1282428c1f30cb9)) (q (w 0x142c23584bf126a 0x241c3ef48758a1a 0xa7452b82c69147 0x230e49484b0858f) (w 0x1aea46ac59303cd 0x147c51248e984c6 0xfbc44d87a29213 0x156409f86af04c6))) (q (q (w 0x7cc20c870f06da 0x854442489b913e 0x10c4127824b0732 0xf3c1eb83d90186) (w 0x24d626a85089247 0x12da4a9c9f5069e 0x24ec22187a709aa 0x1ea44a9892305ca)) (q (w 0x9c014846b08da 0x251c25183010086 0x21b4304806900d6 0x164440e88770abe) (w 0x1e840db81e90b16 0x1abc34584470f46 0x14d4296813f0286 0x1e743b886f5024e)))))) (q (q (q (q (q (w 0x156419481f30832 0xdb4467889b0f56 0x227c20c884b0e1e 0xa60558854804f) (w 0x394034c6590249 0x1064425836d004e 0x198a013c36d1132 0xdb4013806b8f06)) (q (w 0x492013c4190e1e 0x9e013804b0dee 0xc06425836d01ca 0xdb2035c1f300d5) (w 0x63411b4027804e 0xfa41cc84308abf 0x11bc246854f0b6e 0x18244a384a308e2))) (q (q (w 0x79c2c8881d10da 0x80412f82610abe 0x14d4296824f0496 0x10643ce87710dea) (w 0x8d212fc1b70652 0x16842c781e7031a 0x6dc3d0825f0863 0x4543d184190a6a)) (q (w 0x1a2c33180270186 0x4fc0a181470d5e 0x1ac18088cf024e 0xdb4387889f0832) (w 0x12fc41040278ab2 0x76440c852500d7 0x68c0f381fb0b1a 0xa4118425f831a)))) (q (q (q (w 0xa5412f8029846a 0x1dec44f8535072a 0x50c347879b1022 0xdb43e1870f028e) (w 0x13540b9425f804e 0x2ac29282330603 0x7ec47e818503b2 0x51c14a80290346)) (q (w 0x1f140db825f0f96 0x4fc35982630f9a 0x1c3c1b6825d0ab2 0x8fc013877b113e) (w 0x227c0db87c484bf 0x2ac37f446f804e 0x30c48b812508e3 0x7a42c588770496))) (q (q (w 0x97c408889f0a6a 0x153e237802706da 0xdb237bc1d9092d 0x92a238c02708e2) (w 0x11c409280c30862 0x97c408889f0a6a 0x12c237802706da 0x634528425f8a9e)) (q (w 0x164c2ab81e7048e 0x11be30086fe8863 0xa2238c91f0a2d 0x394013877b08de) (w 0x212c12f88cf06da 0x97e1b0834e804f 0x9c3d284190f8d 0xfec4fc85ac804f))))) (q (q (q (q (w 0x24fa1b0c959056e 0x23f40c0817f0346 0xdb611982310156 0x14a220cc1ab0e25) (w 0x216c2ac446f892a 0x16b60a585588a9f 0x167e43980ab0b3d 0x167c091805f10f5)) (q (w 0x10f2387c41d10e6 0x1e0e013843b05ce 0x21cc01385ad0e1d 0x1c3e24585168b5b) (w 0x1bc4173836b0a15 0x10402189209023 0x10e22184ae8083 0x4cc32f484b8a62))) (q (q (w 0x1aea44cc75f0d96 0x226e3a786df0192 0x15fa44fc3ef0855 0x152c2c348cf8c36) (w 0x142d941bd837a 0x1437645878fb6 0xe3c20b47498e92 0x247e1a08416922f)) (q (w 0x248636c8005032d 0x21fa27fc92b09fd 0x1cea491c763000a 0xd0448b492b908e) (w 0x255c1a649178a5e 0x83e322820e9277 0x251e106844712ce 0x1b02271c93b09c5)))) (q (q (q (w 0x48a49dc3df07c2 0x7cc2aa4953828a 0xcba4abc5350a5e 0x122c4ab432f8a5e) (w 0x1ac41f787bc9347 0x13043f8493b9276 0x19dc26086729367 0x176448984b0937b)) (q (w 0x14d429985ca9387 0x14922e5c3e50682 0x173402c49d789aa 0x14cc29789c88b9b) (w 0xda405c49c98a6a 0xb6052802d017e 0x125a1b4c26b052d 0xadc209430f861e))) (q (q (w 0x24ec4854413856a 0x104e20989789217 0x149a49dc48b0db9 0x1552187c525061e) (w 0xafa4efc3a10276 0x209a19ac335066e 0x22d420849f389da 0xdac206830b111e)) (q (w 0x142c16e89d293eb 0x274c28649f78a12 0x27dc2728367056e 0x86c17d877e93a7) (w 0x145424f81c9033e 0x72629d84a10a2e 0xa0a10dc46d0941 0x9c414a428384ee)))))))) (q (q (q (q (q (q (q (w 0x14944fa85288eff 0x27e627986d093eb 0x6f24fdc8c50db5 0x854120826702d2) (w 0x145c162803f0686 0x120424184ad095e 0x243440688b90da2 0x17dc24f86090c16)) (q (w 0x1b0c36e88c50916 0x12fc18e86d70d9a 0xb6c23d819908d6 0x137c37286df0a76) (w 0x1bc426b86e109e2 0x5a636d86d90d9e 0x1b2a0dec0e307a5 0x10ec0b486a102ae))) (q (q (w 0x141436c86cf1022 0x13c430c846282d3 0x14ec245890e842b 0x17de0db84828483) (w 0x23743e685411001 0x20460b782308c33 0x11a429b48dd90aa 0xe5434144698886)) (q (w 0xe54392490f8ea6 0x2ac33f49ff8e6e 0x19fc1ca85e29403 0xe3c1ca868e9407) (w 0x1a741c887ca940b 0xe843454a05940a 0x282650287a90f36 0x12d611284b502e5)))) (q (q (q (w 0x12f250cc85f0871 0x21ac28b4a1b8676 0x28861c886d090d7 0x5ba2fcc5f908c9) (w 0x14344ff4a25855e 0x277421f82bf05b6 0x1c8c1c5814b144e 0xe3439449dd8e5a)) (q (w 0x24ac475868113ba 0xe36144852f047e 0x75411381a912f5 0x2ec05f82970536) (w 0xe2c4958143014e 0xe361c68289047e 0x24ae371838f0da1 0xe3611f838d11d5))) (q (q (w 0x195c350832913e1 0x27760938159029e 0x27c613e82791241 0xd0402c80390965) (w 0xe2c2868a088073 0xf641e9890a93ff 0x28b613782969453 0x27ce41089f30c51)) (q (w 0x1532519c3f910c1 0x16ba51bc5b700a6 0x5ec01345af83b2 0x24261b5890882f7) (w 0x22c251cc14f0925 0xa9c4b44a3b82b2 0x227629d889c92d3 0x258251fc53914a5))))) (q (q (q (q (w 0x107402c49618a76 0x173e20f85ce80b3 0x6ea427c41f109d 0x4a44c741bb89e6) (w 0xde0138036931f 0x169247cc8f913b5 0x256432645a58a76 0x20ee2a1883a8c9b)) (q (w 0x27da15ec2bd06c1 0x6040164361920e 0x276e29f89f2805b 0x2732414c5391051) (w 0x108431a49cd8a76 0x124622784908c6b 0x8422aac5430aa9 0x14f41a34211889a))) (q (q (w 0x71620f81c4868f 0x185a40fc167103d 0x14ec41946178a86 0xae2a0802a9067) (w 0x71a4efc54113bd 0x150c4ee41c7874a 0x15de210857693bb 0x21d227dc53f09f5)) (q (w 0xa2421848758a76 0x1c1e0c587068863 0x213a4c8c5431321 0x10740dd428b8516) (w 0x178629f85e08377 0x219231ac4ef0c69 0x13c4234484f8a7a 0x21960a189dc88d3)))) (q (q (q (w 0x209a319c53b0c65 0x74c24b49dd89e6 0x81401e885693e7 0xefc041809f0432) (w 0x16425984ad0782 0x14d429984430682 0x20e1e582ee807b 0x81632284e70971)) (q (w 0xf4a273c341065d 0x734442485787b2 0x3cc07883e907da 0x247a078c0cd011e) (w 0x7361f080f381a2 0x3ce1c6852f01e5 0xbd21f6c44308c9 0xa6a17ac5350a5e))) (q (q (w 0x7411a4885827e 0x14d42978580923f 0x179c45c89608b03 0x8cc112817293ef) (w 0xc0618083609483 0x1c9439383e101e5 0xa2435287290e6a 0x290e0c5816e81e7)) (q (w 0x45427483d301e5 0x49c11f8a411212 0xda526c13f0296 0x52c1448a4d09aa) (w 0x12244bf83b4949b 0xca42f5860f093e 0x196c01b872909a6 0x11ac16e87330d02)))))) (q (q (q (q (q (w 0x52c526850b0a12 0x14d42978143028e 0xa6c475838d0512 0xa2438f823f052a) (w 0x1b540af865692ff 0x294e1848048949b 0x29563f6846d1001 0x119a52bc3e10cc9)) (q (w 0x19405a44678a66 0x152c04780f10132 0x140c10e81cb02ee 0x14cc01584a5093e) (w 0x183c2f8856b0ac6 0x17a440c85490bd6 0x14d4297838d085e 0x19626185b68057))) (q (q (w 0x23aa036c04100d9 0x2d6144823f0ca2 0x11fc01580cf0499 0x119c23282c50586) (w 0x8d4119818d0402 0x1cac3738533016a 0x221435281270e42 0x17c42ab829504ba)) (q (w 0x11b424f85e5102a 0x14bc194897f0e6e 0x196c26985eb0c1e 0x50c340838d028e) (w 0x1ca4399853511d6 0x8fc423829b136a 0x1cc414487250512 0x2652015c2890e5e)))) (q (q (q (w 0x68c2e240b5827e 0x72e328823281e3 0xdb2126c13f0925 0x4c14b84678442) (w 0x61412681fb028e 0x68c01445498302 0xac07888ea8ac7 0x3ca078c289047e)) (q (w 0x1294236873713ae 0xca422485eb0c1e 0x49c4da8729006e 0x7dc0ec82970cb6) (w 0x14bc078897b03aa 0x1cbc0f7838d0a6a 0x23ac38f85490e66 0x3c611f82890056))) (q (q (w 0xa5c0ea856312f5 0x152439180f1027e 0xa2401588eb0e3e 0x7e400940f1847e) (w 0x2ac38b4013828e 0x13542ad81a311fa 0x11b439b8a1d0a12 0x17ac30784a508d6)) (q (w 0x2d435281390892 0xdc009865b0652 0xe3429a852f0e52 0x8fc475802b03de) (w 0xa24399872f0e3e 0xc0c0a88a168027 0xfdc21e89790876 0x38414340f38e5a))))) (q (q (q (q (w 0x3cc2a481d50296 0x4c513814b052e 0x23ac015852f01e2 0x4e144871f047e) (w 0xae28482250465 0x1ff2070c9f1052d 0x178a078c7e908da 0x1552079c7df000a)) (q (w 0x1643cd41518916 0x1eaa144c7c90f5a 0x65a1c6c7a70982 0x6fc4824549800e) (w 0xfdc4d84563830a 0x196e22382048b8b 0x1ce2373c3410da1 0x172a38bc6e5051a))) (q (q (w 0x172e45087270196 0x122c22185f90a2d 0x12422fcc5330a5e 0x68c0814721864e) (w 0x13043f1472b9462 0x161a423c7df0fb6 0x142f188690982 0x11c0ef4847908e)) (q (w 0x114c0028174808f 0x114e104870683bf 0x1fda442c36309c9 0x1eea4bfc7fb0982) (w 0x12824dac6bf07ca 0x110c23684af1236 0x10e248dc5330a5e 0x1b8252ec2ed12de)))) (q (q (q (w 0x3a412c4a5f924e 0x298e1b5862494c3 0x3d404780910081 0x3142a6408f81ee) (w 0x15ec1474091818e 0x127c25181a103e6 0x316009852f0652 0x7e40fb85631241)) (q (w 0x6860ac8296818f 0x99c36580c50cae 0x22e44b0825d04ca 0x1b0c2f585e70c1e) (w 0x293a062c48b0dae 0x2482132c5350a5e 0xa6c0fc81f706d2 0xa3e0fc892084cf))) (q (q (w 0x99a1b4c2670d95 0x4c364853510ca 0x31413286570d96 0x49c1b48656818b) (w 0x1b2429a8581068e 0x99c32b43698026 0x15ee36581270272 0x1b5433d80c50db9)) (q (w 0x24dc44e40c58dbe 0x267c478458192c2 0x1b2433d80c50d42 0x227436e40c58026) (w 0x4ec21685eb0c1e 0x14d429781f30652 0x114a49bc6df0d8e 0xa4c527c1f703f2))))))) (q (q (q (q (q (w 0x9bc49b865702a6 0x4c36488f10db2 0x17241618388926f 0xcf426485e50922) (w 0x27241b4842b05ea 0x25436886db0722 0x114c0cc8195046a 0x293c14a825d04da)) (q (w 0x1b6429a85330a5e 0x1b8436f86c30d9a 0x4dc00986c9041a 0xbd606286d50d42) (w 0x28fc28c89d50dc5 0x11ac14b852f04ba 0x179c30788b9094a 0x9940f983290bd6))) (q (q (w 0x1a8417a865702c6 0x2bc36a852f126e 0x23c436f86c7018a 0x4c364820d0dc2) (w 0x140ca823085eb 0x1b2412a826b04da 0xbd40cb86d90026 0x95217ac8f1032e)) (q (w 0xbfc2f04369841a 0xbfe29a852f0742 0x49c09b8a2d0d41 0x24de47880130d92) (w 0x4c36488c7037d 0x14324e4c2f511e2 0x6ac4ab8a658716 0x31c37184530cae)))) (q (q (q (w 0x1b8414a82ff039e 0x4c364820d04a2 0x1b7c36e848b0db2 0x24dc47886c71392) (w 0x31636a80c505ea 0x83408180210465 0x6542298232818f 0x167444e42518042)) (q (w 0x11ea17ac329085a 0xb7451a42ff85ba 0x9b414a850b0b3b 0x24de00986c911e2) (w 0x13fa271c4e30a49 0x3a227fc5330a5e 0xe5402c495787ee 0x138c043834c9393))) (q (q (w 0x28ac24b4087861e 0xf2e1e58a60869b 0x12ba4f0c4df13c1 0x22d40744a2b93f6) (w 0x9642a486d9081a 0x24b245ac0130d92 0x15ec21585e5118a 0x1b8429a85330a5e)) (q (w 0x1b2412a820106d2 0x1b2a496c3d90026 0x24b435080fd052e 0xe2c16e8509097e) (w 0x22d400986c904b2 0x3f414b88f0946b 0x19ec05480bc94c3 0x24b40cb86d10722))))) (q (q (q (q (w 0xb8425f8a610d42 0x1b6c51a850d0a16 0x96412a82090202 0xb8645a80130d92) (w 0x3a245aca4f02c5 0xb8436a83f70816 0xb8600986c904b2 0x114c0d5877f11e1)) (q (w 0x4c36486d9092a 0x76451788f0925b 0x24b415f847708a6 0x152412a86d90a1a) (w 0xb84294852709be 0xa52496c0130d92 0xec43658297116a 0x1b2421182550db2))) (q (q (w 0xfa42df48b58026 0x120c215803f07c2 0x253c43689910902 0x12bc30e861f0c1e) (w 0xbc436f86dd118a 0x1b642bd88b5057e 0x14cc29786d70d9a 0x95410086e10a6a)) (q (w 0x149c26f84bf0a92 0x1b6c17085290912 0x1a8400986c906d2 0x3a201fc92d0716) (w 0x1b544b78307038e 0x96436c892d007e 0xb84294854906d2 0xc6a01fc0130d92)))) (q (q (q (w 0x94411a801d0046 0x1b641838495061a 0x247a0e3c0130d92 0xb64286401f803e) (w 0xb2c18d42d985b6 0xd044e183c485b7 0xb6416d86d105ca 0x65c0e382bf003e)) (q (w 0x1b6401f82830da6 0xda437085350a66 0x96406182550402 0x137c25f85290a92) (w 0x4c36482e10a4e 0xfc13886ca807f 0x2b201fc0130d92 0x82427241c7875e))) (q (q (w 0x9441184283841a 0xd9c1ed8283030a 0x1b640cb80c70a12 0xb8601f80130d92) (w 0xf4c36988c50071 0x14cc1a783b50866 0x1b44370838b0a6a 0x1b541f780c485e3)) (q (w 0x9bc35082f1074a 0x1b6c14a829b04a6 0x23c449b89210356 0x2a404a80c705ba) (w 0x8c41048201046a 0x4c364850506c2 0x65c170803f0dca 0x5c3)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6308741166),(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(9,516155),(13,62871485144761566481203340),(15,1171591),(19,1835103),(20,13020479647),(21,136904768397462),(22,6235720160275852370055),(24,10551947470165694996502),(27,138553499066414),(28,2393609089062083725809225067544598),(30,2268352339660451890939053325606752926706107787283620184089),(31,9335173991073340448798),(32,16616688715103144019930474951534026758),(33,111829992268435379989569586),(35,584369360696268336208670851216),(43,13651694061332678197298),(44,12618090910408166268950),(50,1010195646379969729036085166146),(52,87421510336598),(53,13873054991866326212696),(54,203543699298603833271004418297796624095009789439967238),(59,53199119357155448965939336),(62,1139531664621707437),(65,121509726740635),(66,139104932790453),(67,9335169527058145902764),(70,2596428235151942711924780267995153),(71,25942769225118331704186684376394212782683042488326),(72,123615100178952994481725446),(81,1139544858761240749),(89,3189376806225323373304488776745499767196491790),(90,139101174227101),(96,8154433764212744593544),(98,8264852982488654929950),(99,16308985991),(107,123615100291544634567647238),(112,7121199905160819875870),(120,1117025756146180201),(121,1116991675178483832),(127,1013416029702004872),(128,121508115734677),(129,16308986022),(168,2535581007247682065363910395166737),(180,75264672225069206068248606),(181,34458075464564892649193490),(182,3936251688831021646868733900778557884997058589),(183,13020487814),(184,13020520582),(185,133053390684339),(186,1859718),(187,14905419600110310195234),(188,13020504198),(189,12953313375),(190,12148162694),(197,107214464712872),(201,1324083581899038726),(203,10604298270),(205,76473745596118426715701408),(208,106115489800337),(221,12618090910408166268998),(222,990912328639144093),(223,1409195),(224,1523883),(226,2332702436106670082195404007612430),(227,9187491977931131117702),(228,34714767393885933500583382057903757640672481845282),(229,11946680366),(230,2596433184796258281169247512297501),(232,16308986010),(238,15975159623998677270554),(239,124806650757288),(254,12886352016),(255,136903694622889),(258,9298276039463032750258),(259,1378164161628233746),(263,1094498968896430258),(264,2535600816102142132265419658395682),(265,13208765037980051890274),(266,35063091988392191936053318),(269,111225898316026438285582384),(271,15237587128865224638526),(288,309520677302469803284835729470),(289,9335174031210079535316),(294,106115020087453),(296,1026923530921762951),(303,16242155731),(306,106389641527147771350720529),(307,7121285473553739816990),(308,14631510227),(321,1135041810500378803),(324,103372086810108639601950742),(325,10551947470165694996494),(327,58337312421504095767109662),(335,1486237360156401674),(337,194621209362531),(338,12550815898),(342,14499591248083033849922),(350,1139531116543705242),(355,30226318708690562383929350),(356,1468229558448218118),(363,106115489833113),(364,16711819465),(365,936859786657513607),(368,9187455923295588179998),(371,9187505493132019638466),(373,8117553796211801309340),(375,14631403723),(378,21270183513565901648526279073903935505),(383,15638143144),(384,9335173999870910816423),(385,1026940026280878283),(391,139104597016748),(394,1013422079767216174),(396,8117553791813754798236),(406,1026937277300359313),(407,240187873930756292923244126234),(410,8412728724089973784721),(415,133605831155925),(419,309520072249205630018011766801),(420,12470512453668838203410),(422,130306826453164),(423,16242082003),(428,1139544860908757171),(431,68917073748282960992862402),(432,16712106151),(436,133603280773290),(438,9298028310144224583836),(454,1135040155125456982),(459,1013412731167154318),(462,34346715893769085497495991580828807711499473190978),(477,87971601760401),(485,547230857286301562250231775387),(493,1135041812513890484),(494,9298280542513307263156),(502,108203214805083494590242854),(504,2515266406971510306941989988876316),(510,68916852301775236653883546),(512,316948316947827721182359568416),(518,9335079443521531822237),(519,15790989454375851376702),(521,9298172442926029996188),(523,316941969902793790644325449754),(524,1049444827928985744),(531,104575551798932480008347677),(536,15975150616248928559146),(544,133602609111139),(546,11342651527),(547,227),(548,106389641527148872540094481),(549,136355885326525),(553,1026923531391565992),(557,1089992070801334426),(558,20771479611374824904953459660200058906),(563,76169447930216686195826844),(564,316947410622438425180156444710),(567,1139531665762648237),(568,13909421561056567590972),(570,123709823385745),(572,16644907176),(573,15638003880),(574,38094512531770451473069501516647638381518255775826),(584,2535581007851665260734022372622370),(585,106115020095645),(587,15906472108),(602,134704335896755),(605,134156727763131),(611,1089973376486088873),(615,136905506881749),(616,62481261175213735669985597362130321492),(617,106389641527148872540037137),(620,68917073730254814561116305),(622,1139544311555596466),(625,9335169527061367193780),(626,1135041812513849524),(627,2332717292293872877564855278870554),(628,16443654355),(636,114857140314786375599358012),(637,8356830649921149799590268708257872),(639,299616552599050415966396022834),(640,106114684543121),(647,13577853047339735449648),(649,86441553689108172293513230),(667,1909596618668884030),(674,2028448957264014187361744988487686),(675,14647012050793696149510),(676,13087522846),(677,14942159955973048975366),(678,15089733908562725388294),(679,1013397337400262751),(680,8412728729038447247554),(681,12886204567),(682,279807093454717274161278091281),(683,3547451),(684,1572959),(685,133053390684326),(687,11946606631),(688,3547409),(689,12953542837),(691,3350811),(692,3514653),(693,3547421),(694,3383583),(698,3514655),(699,316948316578748691531455217689),(700,14499591230488700059682),(701,6899793905637025628189),(702,14794739135668052885538),(703,1945625415687847998),(704,37783101309053563100954672),(705,139104933011672),(707,1089970077414260850),(708,623980117333627604528285352092),(711,3481903),(713,3547439),(714,65289115499627532967420054),(715,1801471740275482642),(718,15638143153),(719,14630969439),(722,309519165923766777377276010522),(723,5829873742162616893457),(724,3219811),(725,1097830),(726,14630510679),(727,15906513073),(728,14942313105852063088706),(729,16241442930),(730,1097840),(731,15052993570294320398402),(732,10470080540),(734,252561531298705554139634548742),(738,9335115474518849102011),(740,3383639),(741,2341857302976765104214186011693657286345203734),(742,21269980649851854681295169527417667606),(743,12765709898993713274909),(744,3514711),(746,3383643),(747,2842911),(750,3514715),(752,114852565094406983399596124),(753,16644096120),(758,134156727894203),(759,1097834),(761,94905289007684416478355482),(763,13355929156955920621615),(764,20771540478413699246004402463181340710),(765,3449191),(766,3481959),(767,13392912720395093475376),(768,91819892490375),(769,292188912363356153665662107722),(770,264948790558054204299589271594),(771,123709689520288),(775,3481969),(776,86441664356061815668711446),(777,1094498968963555482),(779,2535581007247682056356711945732113),(780,138555109933185),(781,15975159623998677336106),(786,9298280542512233480392),(787,128106058031264),(790,8620303888645783627377463232553007),(791,123709286916288),(793,2535581007247054731934273276076046),(794,299607786669183913019509448718),(796,7727877866085110128723784175968303),(797,1715941834691952702),(802,133605831123122),(803,123705863905343),(804,316950433342874385868051415102),(805,1891582220159402046),(806,8412701700842472407194),(807,1544805048851873854),(808,10671546414),(812,10671546454),(813,1135043461848137906),(816,123705863839807),(821,1139544861244612796),(831,10201645080),(849,8301904115868982517904),(866,11622025295916583190588),(883,711631969150722078),(884,1097774),(886,12483346490),(888,1026944424327389378),(889,11275657353),(891,15906472113),(893,869297544030929050),(895,15033483360),(897,21269615559050744104900861743958540310),(899,1026919683100868776),(901,10738720903),(903,114852675792886373922201660),(905,106114147680400),(907,138549069316159),(909,1135006073687965820),(912,20771479616320842147974504603294384145),(917,16308986033),(932,837768498281513018),(959,139101174456496),(961,9187505490381696663647),(1025,1008885488952279089),(1026,720663361621205127),(1027,105562780868657),(1028,1612353544764842051),(1029,1612353544764842019),(1030,3383667),(1031,13208413754460270772294),(1032,13020577926),(1033,91276186993368266130579473),(1034,3383655),(1035,1117015860474355808),(1036,3449209),(1037,3088753),(1038,3383599),(1039,2089335797133173826439968242941962),(1040,13872496542763753201752),(1041,106691171848117653227126798),(1042,106691171848117653227094030),(1043,1860057022767808574),(1044,37783396492988639521259576),(1045,1359895),(1046,316948316947827718983336312864),(1047,3383611),(1048,79171683098705),(1049,2535581007247682056356713288040480),(1050,1661898639163506750),(1051,3547423),(1052,16308986006),(1053,309519165923789295375412863002),(1054,981870488190722141),(1055,1927611017178366014),(1056,2482463),(1057,417815),(1058,1581227),(1059,76171477310752275358351477),(1060,991351),(1061,111829918476951087208980530),(1062,2031735),(1063,309517654397566396361548759069),(1064,6862837375892594237487),(1065,91277847263391892245962766),(1066,13020586118),(1067,120410617364573),(1068,91579599102934788543299598),(1069,1013416029701980302),(1070,88521223381088),(1071,995401079087431770),(1072,68917073743779359821660314),(1073,103914385932346),(1074,7139886074005461652203005257957406),(1075,1097814),(1076,16912531580),(1077,13688060632172052971580),(1078,3514721),(1079,136904298733721),(1080,21269615559050743809752956564605714454),(1081,14631026783),(1082,75263601827462591728287792),(1083,3416379),(1084,2580767),(1085,14630830170),(1086,14056842373115293614106),(1087,1572998),(1088,9298010295745849467036),(1089,9298028310144358809756),(1090,1135041812513841332),(1091,8412728727938734244000),(1092,9335079445721628819616),(1093,9335151503315935338700),(1094,9335079445720152416409),(1095,9335079445721964413122),(1096,1139531664957218976),(1097,120960977576090),(1098,139102919434394),(1099,76472970819353232557736090),(1100,1008911880251637793),(1101,837756402579406875),(1102,13577366650333239574576),(1103,871548477895258300936769241117),(1104,120410617782426),(1105,1876088),(1106,138549069316191),(1107,12953321533),(1108,86441406115155582617075737),(1109,14765744323),(1110,16980418780),(1111,3449175),(1112,106114214789265),(1113,13087522911),(1115,2892119),(1116,3416445),(1117,1121529912374952103),(1118,136354475204704),(1119,8301872590671188033594),(1120,98967590600790),(1121,15385116046009188368434),(1122,1089957978155278366),(1123,106115422896301),(1124,869282149525782664),(1125,2892079),(1126,13023680565607273906190),(1127,316948316837003123958430973994),(1128,842260551895662682),(1129,16241918071),(1130,15975159617400802197542),(1131,1139547611231699122),(1132,3416411),(1133,136352327802993),(1134,1589382),(1135,16644833409),(1136,10603978798),(1137,123709823385681),(1138,15369224287),(1139,12685058214),(1140,702630268863225915),(1141,12483543103),(1142,16644874359),(1143,1089976669047545939),(1144,12886196287),(1145,136350046027871),(1146,1008869545362612320),(1147,8265123215508995563547),(1148,9298276039463033012434),(1149,232747236229651964539936358414),(1150,11275657350),(1151,16241320039),(1152,837756402579324955),(1153,316948316837003108563388907534),(1154,106115422920874),(1155,2040037),(1156,134706416558269),(1157,1135030266030686301),(1158,3383659),(1159,9150422813659485626426),(1160,1562819447361355838),(1161,3449203),(1162,554663333188281714081323483280),(1163,2454456317570733495200563322945562),(1164,3121515),(1165,20106926480521241346459497879342301232),(1166,124524082331790107717861432),(1168,810742502202261534),(1169,105565197271208),(1170,58337570599351137607008392),(1171,9298275992726473170974),(1172,3416435),(1173,1116979575516766238),(1175,977373487780929670),(1176,1630414672786972770),(1177,12953428128),(1178,139104933011688),(1180,14020628948305098670140),(1181,711637468185468958),(1182,2580783),(1183,76169447916702588443394204),(1184,1116994970223206443),(1185,87971601760391),(1186,111225898279992692725637137),(1187,16309239995),(1188,139104060407925),(1189,1117027414004408500),(1190,1139531664621740211),(1191,3481963),(1192,3416427),(1193,1013397337601654926),(1194,139102986403949),(1195,9335065932719830827163),(1196,14698438810),(1197,1013416029702013078),(1198,10671480878),(1199,1099011914909565140),(1200,14020088508102268911676),(1201,12886204559),(1202,1228851),(1203,133605831098555),(1204,1026942225639629000),(1205,114362766647431),(1206,123709823844555),(1207,9187505493132019597506),(1208,11141300275),(1209,864793390217551915),(1210,105563787837590),(1211,1117016416404635800),(1212,123709823721632),(1213,98967590600750),(1214,139104060407869),(1215,1135040155125457008),(1216,8412728726838417309849),(1217,1013430876196315281),(1218,316948316947827721182896439328),(1219,316948316837138248991225921562),(1220,1139544860908822701),(1221,13356005721448725102666),(1222,5756068777307792465944),(1223,86441553801714655652192281),(1225,11879637126),(1226,139101174235293),(1227,1873567821649920062),(1228,2596457949944125929702580897972253),(1229,626472924476854024459007885506),(1230,120960977617105),(1231,106115422724249),(1232,15200693646216236204092),(1233,2535581007247682038328568668487697),(1234,316948316837003123958430973978),(1235,316948316837003123408071114778),(1236,106691171848117653227126806),(1237,9335169527061367455961),(1238,139104597278924),(1239,123709823844433),(1240,1139540462862344379),(1241,1089939837421527146),(1242,9150566931049000927325),(1243,1458344),(1244,2596440611529799511630940947693599),(1245,133602676555839),(1246,9298248963432396005392),(1247,76473745596115677668245698),(1248,1906774311216573471323296314376214),(1250,139100905783359),(1251,6937128844259199331200007646961686),(1252,103367622207080622914215958),(1253,136905573966035),(1254,37783212016548400826384464),(1255,1139547611231781084),(1256,316948316837003108563388940310),(1257,9298280542513038524583),(1258,16712007797),(1259,1139547611231781052),(1260,648580475258544174),(1261,36574286196931022201487422),(1262,15237587128864620601406),(1263,299615645646399760565159534609),(1264,139104932831445),(1265,9187577552375861838018),(1266,1139544312227045589),(1267,11946827945),(1268,123709354016928),(1269,76473561164708137047490754),(1270,139104932790485),(1271,97867877499015),(1272,7121294485151041167390),(1273,15906472107),(1274,76473265980763713637466300),(1275,13023964328121953124412),(1276,86869405491230),(1277,133051510972446),(1278,12953550897),(1279,127558382452825),(1280,87421376192536),(1281,1116976279464910935),(1282,1117015863091470423),(1283,9335169527061367455955),(1284,136354475475033),(1285,1139516821147566234),(1286,2596440611529651937663506589097998),(1287,1450155),(1288,106115489947808),(1289,9187505488733100589209),(1290,9298280542512233480372),(1291,1089992070801293514),(1292,68010047283617017535135834),(1293,133605830836307),(1294,139104932921525),(1295,1139547609687875765),(1296,711622073411420185),(1297,316948317648898574874971881534),(1298,13490249862),(1299,123709353361454),(1300,9298167934925336166493),(1301,916148774912970704318062018590),(1302,106115422748829),(1303,106115422879917),(1304,16308986024),(1305,68917073739262014017216666),(1307,136126905203972540194209550650157849239558),(1308,106115020071065),(1309,106114214731921),(1310,16711876725),(1311,14020088512500852293692),(1312,134706416271510),(1313,810742502202335366),(1314,111834825765744304433414226),(1315,1089992070801293517),(1316,626472924439924502566633226393),(1317,133055672705229),(1318,7121168378859754864656),(1319,8412584595155989176465),(1320,1359923),(1321,111611974221965),(1322,1135043453861634153),(1323,8043428987816261165072),(1324,911199133549191299052908453996),(1325,106115489833105),(1326,616563056637863156260525400258),(1327,9298276038908713017374),(1329,76171514217785309808754888),(1330,16712007769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428682,get4 s1428682 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428682 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3140b4c1690871 0x142c1e986d307ca 0x24241b186a10a1a 0xa54272825304de) (w 0x69c0d581030462 0x1b9400986c90302 0x23c4286850b007e 0x840cb40c585c2)) (q (w 0xadc23d42f18466 0x241449088c70506 0x23c4285850d018a 0xfc00986c905c2) (w 0xf9443e8a3e807f 0x8c2062c3410a6a 0x6540cb42e185e2 0x18dc4068a2a85e3))) (q (q (w 0x1b7c36e848b0a2e 0x1b844e286e5124e 0x14bc1708201041a 0xfc00986c90a66) (w 0x11b42fc42e184ba 0x11b436f430d8982 0x65a1b3c03f0dc6 0x614104823104a2)) (q (w 0x65e00986c90db2 0x4c36482e104a9 0x17841ab81c88a0b 0x76427141c98916) (w 0x16fe3bf8357810e 0x18dc41081c90dca 0x1874406860f0c52 0x1b7446284af09fe)))) (q (q (q (w 0x14cc36b86c30d9a 0xda4370803f0dc6 0x65c00986c905c2 0xd9c36f85050402) (w 0x7260f98656832f 0x65e36d81970d95 0x249c12a82090b7d 0xfc1b486e1032e)) (q (w 0x23c400986c905c2 0x9ac1788920807f 0xb8619d8856832f 0xfe01f88450d95) (w 0x140c26280b100d9 0x18342b0881909fa 0x28fa036c4a50c2a 0x65a178c5390c76))) (q (q (w 0x1620cbc23104da 0x25429d86d30c9e 0x8d436f84f31142 0xe940d386d1069e) (w 0x142c28489e30716 0xfc36c84bf124e 0xd9e2a486e10dca 0x265c27fc53b0dbd)) (q (w 0x1b8401f84b11252 0x1432282c6e10dce 0x13fc37243dd87ba 0x146417084b089ff) (w 0x192c36986371226 0x97401f8505104e 0x27e437283670dc2 0x24240b443678dc2))))) (q (q (q (q (w 0x65c106850b0a1a 0xd3c450887282d3 0x1b640b4896f074a 0x94c27f83670a92) (w 0x24840cb8201041a 0x5a6138826d04d6 0x122c425862d0c39 0x1b7c36e88c508da)) (q (w 0x1b9436d86e10d8e 0xd9c0b486e3124e 0x9b4135892109fe 0x1b8412982710402) (w 0xbc20b4c197041a 0xe2c27c42f189d6 0x14f441389850c6e 0xfc17886e313f2))) (q (q (w 0x9742bd86e10dca 0x9c437283ef041a 0x9c36a826f0d42 0x3020b4c19702d2) (w 0x57414d843b0352 0x8441c984fc8183 0x145a0cbc5390922 0x14ec260846d0c72)) (q (w 0x21ac25743678916 0x1a4c002867e8727 0x13e64c485268923 0x13fe3ea80050bdd) (w 0x1c72282c00502e1 0x1ac22a4c0010026 0x15ee087828b0192 0x20422dfc46b13a9)))) (q (q (q (w 0x183638385f9800a 0x95231cc0c90d71 0x704023463b84e2 0x193e00286fe8383) (w 0x19fe2dc81390011 0x1b9e09c81370ca5 0x1a9a408c5411059 0x2743a048578196)) (q (w 0x199a435c6830d92 0xa2a450c12f0262 0xa2e00981e91082 0x7a2327c7c10c9d) (w 0x142d548b59196 0x9ec14b48cb8fa2 0x19bc02886dc920b 0x144145491f836e))) (q (q (w 0x235646a857e8517 0x24b6009853b0a6d 0x269249bc1470531 0x8740bb49898026) (w 0xa224c8c451033a 0xa3401f49a58ba2 0x116422a85069387 0x201e403876888ab)) (q (w 0x26024e2c48b0bed 0xa62356c6b50d5a 0x181c18d49d583ee 0x181e378805f0596) (w 0x4824fcc051021d 0x6dc1454a358296 0x298602886d08517 0x16da533c3e70b61)))))) (q (q (q (q (q (w 0x299a534c3eb07ce 0x2a411a4a6787d6 0x29b64a7848294d7 0x142a534c54d14d1) (w 0x3243574a6f875e 0x122c536892c94e3 0x7760ee857e94db 0x246624189190a2d)) (q (w 0x1364539c333087d 0x83e10784bc89b3 0x291a53ac27d1181 0x29d253bc2bb07ea) (w 0xb4c2a24a7584f2 0xcc1ae8081001a 0x10ac216851905fa 0x3dc07a810f021a))) (q (q (w 0x15a42ba886d0c6e 0xfbc12485a3105e 0x106c00982630192 0x64497400d8a7a) (w 0xce11380bb0172 0x21ca040c6f10871 0xcd205cc02707ee 0x3d621d843d074e)) (q (w 0x230207bc4d50a4d 0x110428b422784fe 0xfd44b742fd8bee 0xd760af8a730f06) (w 0x106e0ab83f90f05 0x110600981b7119d 0x10f421f840912dd 0x89e13d82268813)))) (q (q (q (w 0x1e8a23ac15f08e9 0x21040f445698882 0x21060db82468f07 0x5aa467c20b136d) (w 0x4c12582470112 0x24be2218a6c82d7 0x29b61b0822513a5 0x1e9a53cc4430965)) (q (w 0xf644c24a7b89d6 0x160c2ce893494fb 0x3dc16e840c8b3b 0x1372206c583126a) (w 0xb9418d44dd8416 0x30c4b8824e94ff 0x79c025818d023a 0x155c0db801310a6))) (q (q (w 0x2544243411d8b26 0x25c647f8443132e 0x20aa040c9ed0101 0x2a06088882b831a) (w 0x92a07ac15b01e9 0x24f60db8853127a 0x8840c08033045d 0xa6c0fc8a748067)) (q (w 0x89a541c75b052e 0x1d6c14b829b03f2 0x1af426086c0950b 0x13bc27987fc950f) (w 0x2a2e1a084b09513 0x15962a3856501b9 0xd2406e85670b8d 0xe044d440dd8116))))) (q (q (q (q (w 0x27021a4c4170856 0xd261a4837506fa 0x142a1bac3290ff5 0xd042e7405780ae) (w 0xe06065870286fb 0x99220bc3290801 0x15ba2b3c3ef02da 0x13cc28983411186)) (q (w 0xdae1b582828b8f 0x1f1a381c9090a15 0xe4434249a98a76 0xd9416e83b49383) (w 0x17321b2c50b0a12 0x3c2b24a8d87be 0xe1c1c4808b006a 0x20dc2e488a90222))) (q (q (w 0x3e04e85f10bca 0x149201ac18b0a09 0x16da045c45908ae 0xddc1e044578122) (w 0x15451b45058bba 0x144c1a2835105e6 0xb4c41b83c10786 0x10042bf898511b2)) (q (w 0xb4e06583e1132e 0x1ae43e987850e12 0x14144e842f38fe2 0xd161a48985107e) (w 0xe1a1a4c3e10701 0x26144e885d1077a 0x6fc12a4351907e 0x24e1b780928703)))) (q (q (q (w 0xf0e33b83df0cc9 0x141635d80cb0f6d 0x144a1f8c7af07e1 0x36c1a24565906e) (w 0x2a3e06d89d0946f 0x2a4633283c3146d 0x1136228844d09f9 0x1af2228c60f0941)) (q (w 0x69411a4a9387de 0x25064a087f2952b 0x142a108c2110949 0x29ec3d44a978506) (w 0x63446a4a7b9512 0x143e304850e9513 0x1fa254cc0050b71 0x2a6e47f87a109e6))) (q (q (w 0x16d254ec4030a51 0x6943794a9f800a 0x1fd41ef87b4834b 0x2a8613484b68de7) (w 0x1aa254aca95017d 0xcf42a2486390c6 0x1cec0db89b8867b 0x1aa22a2c201041a)) (q (w 0x135455049b9825a 0xf843544aa18b06 0x16408483c09547 0xba41e241098682) (w 0x73c01a42e981b2 0x2a9e1388086954b 0x77a2b2c5650bbd 0x19520efc27f04f6))))))) (q (q (q (q (q (q (w 0x1b7a2efc12d0266 0x14f43fd41c98392 0x6dc3f74aa98a86 0x62c3064aab8e9e) (w 0x186a476c8ed0c1b 0x7ea30dc5f1036e 0x195a556c181030a 0x1d3a2d3c5df0b4e)) (q (w 0x4b4308485190a2 0x19740648654955f 0x1002558c89b03e6 0x29c43a04ab389e6) (w 0x1b8c1c7808c94e3 0x72436f86570da2 0x2ade22185f6956b 0x195c37083291565))) (q (q (w 0x215c1a24ab38dbe 0x2dc11a4345946e 0x2ae6098868490af 0x2a3e3468a8f0d05) (w 0xd461c8809d06a1 0x19cc26980511049 0x134e1c884f30fee 0x198c412c0511205)) (q (w 0xfc61a983f09577 0x20b255ec00510f5 0xd2435f4abf8652 0x3244e84ac18f76) (w 0xd4435887431587 0xf841a24a8f951e 0x2a3c04e86790d1a 0x4c40968678951f)))) (q (q (q (w 0x19ec09b86a0958b 0x1f6454f4ac7958a 0x1ec63d88abc953f 0x7aa55ec3a10ea5) (w 0x15840594a819502 0x7dc49b40b3906e 0x114c01a863a8ac3 0x4ec32a49378116)) (q (w 0x2a62373c6e70cf2 0x1582564c491026e 0x2af4341456184fe 0x2b2e1f786be957b) (w 0x1eaa566c0510221 0x2a7a567c69f0722 0x2b2c4004ad183ee 0x2b4e04e8acc9597))) (q (q (w 0x2b5645480510ca5 0x27e43684ad7821e 0x54c14d49f98cc6 0xf7256dc1f915b3) (w 0x6040d181ab0206 0x1eac4c786c095bb 0x2b41194adf8d3e 0x19ea570c20d018e)) (q (w 0x194a571c1330276 0x2b9657186570262 0x19d43fc86170fe5 0x1fe441987f295cf) (w 0x1e6427a87b29067 0x124409b86b495d3 0x239c2ad4ac99592 0x1edc0b687b895d7))))) (q (q (q (q (w 0x1eec35887bd0df2 0x34c534416d8eea 0x34e191805300aa 0x20c2534c8a30e0d) (w 0x29a413e829503ee 0x161a576c9b70416 0xa5c577c27d04f2 0x1b8404e84d302a6)) (q (w 0x13bc27989c315da 0x134e27a86b709ea 0x192c4e888af138d 0x195a576c09d138f) (w 0x2bc636f832914b6 0x134c57686a113e2 0x134e1f783d91386 0x113c3e985f70e8d))) (q (q (w 0x16ec2d482ad0546 0x61c15f82cd0592 0x26dc14e820b14d2 0xbb419d834b070a) (w 0x13cc45583d507a6 0x271214ec4f509de 0x35c2fa87f10546 0x1d443c687110fee)) (q (w 0x30c02a829d0547 0x270c04e88a90222 0x13d436d84f509e6 0x20dc2e4890d107e) (w 0x10bc2f885e510da 0xf9c1ec89c309a6 0x4c4070429d87d6 0xa74070c127158e)))) (q (q (q (w 0x54c499429d815e 0x19b41058707055b 0xa8c45189b71202 0x261427984ef09ea) (w 0x22a4088805100aa 0x17c441b89c3013a 0xa7421585e5121a 0xb2627a86da8547)) (q (w 0xa744e182a3130a 0x1fb2070c0af01c2 0x4c4576429d89ea 0x4c414e82a394fa) (w 0x3864e180e10dca 0xd2e13e82790f61 0x1d3a1c2c3df15d1 0xa5a1f3c7b7146e))) (q (q (w 0x2a4435881530696 0x1443a58a37155e 0x10ac2f888370222 0x38427a809d070a) (w 0x13d43f689c30262 0x240c069882c870b 0x1dd43d787b713a2 0xe141ef87430df2)) (q (w 0x384098809d1386 0x7e456d893e87d7 0x5460f98150889f 0x4c43f3866d0fca) (w 0x60422784f50722 0x14441c2851102fe 0x5443db444f8722 0x14441ef83c30de6)))))) (q (q (q (q (q (w 0x16a61408a5a89a7 0x9ec0ef870711ad 0xd9426a80f709f2 0x213454d87d109aa) (w 0x16ee27a80af0846 0x17d649a82ff0b05 0xe161c885bb0709 0x160c19f84770769)) (q (w 0x1bce22385bb926a 0xe1414e884d1536 0xa760578423089e 0x2bc14e8ae11535) (w 0xed40ef833e853b 0x160c1b282dd01ee 0x1ef21c2c4d5126a 0x3841a8898507d6))) (q (q (w 0xa741c881311386 0xfae1ec8aec81c3 0xa8e1c881310545 0xc8c06483f1070d) (w 0x1dd43db88af05f6 0x2614325882d0e86 0x1444151835113a2 0xe4409889c301c2)) (q (w 0x58a070c29d013a 0xa540fb81d9153a 0xd6c1ce43f1852e 0x1c4602881c4889f) (w 0x3823c6c7bd0cee 0x38c37d47d39462 0x24cc0e781f702c6 0x108c4db8453145e)))) (q (q (q (w 0x235e48380e1015e 0x242c499815309a5 0xd444c284530f7a 0x108c48388d7136e) (w 0xa741c881311386 0x270c15148d781c2 0x2a343fb493f853a 0x1eca51bc7fb0f6e)) (q (w 0x1ee43dd84c113b6 0x24fc51b83510f7a 0x4c44e187d311ae 0x1f4e14e809d0722) (w 0x83412b80c30aed 0x21a2bbc2710262 0x27ca043c2710ac6 0x95c4d88453092a))) (q (q (w 0x261406183d91416 0x1f4c138808b13a2 0xe4409889c301c2 0x2b2070c29d013a) (w 0x1f4e1188233032a 0x1dd43d780d30f6d 0x20b43de87430df2 0xd444e889851206)) (q (w 0x24fc04e83910262 0x14a2069c9c3053a 0x12d40b18403069a 0xa5c14a830f03f2) (w 0x16a4332434d82fe 0x1edc4168329151e 0x2bc4e18351127e 0x34c14e83910262))))) (q (q (q (q (w 0x134c1378a5a81a7 0xd444c287bd1216 0x4c44e184230546 0xa8e069829d0722) (w 0x100c0de82bd069d 0x3c22442bd81c6 0x199437c87750f6e 0x58c0768351057a)) (q (w 0x15dc3bf829703f2 0x34c11f82a304e2 0x108c1c8829d01c2 0x3e09880af1386) (w 0x7bc02883290c65 0x29d40a982950cc6 0x1c1c00689330d5e 0x1bd44db82010416))) (q (q (w 0x34e3cf879d0ee2 0x14419481f30c65 0xa760a98a8281c3 0x3435780e10cc6) (w 0x1e8c06987d30402 0x1dc43ce87410f4a 0x34e4e187ab0dea 0xa5c14a81f902c5)) (q (w 0xa8e0bf8181050e 0x3c09880af01a5 0x7e456c82a281a7 0xf0c26983748547) (w 0x290a1a8c42f0856 0xab40a9829704f2 0x20c427687f88787 0x1972269c42f0892)))) (q (q (q (w 0x434028866501b6 0x65443345778222 0x60432d4633846a 0x2bc57080d28df3) (w 0x58c13c829481a7 0x1dd60c2871303f6 0x235e1f780c90b49 0x3435781530ee9)) (q (w 0x1bd43b8879d0e82 0x88414b84230f56 0x2bc4db820102e6 0x1dd6069800f0262) (w 0x24fe27584ed0fd1 0x2aea52dca930ffd 0x13b433a4a7d94f6 0x20fc21784d31062))) (q (q (w 0x134e2b685750bca 0x8d22b6c4f1125d 0x24be483823314da 0x1f74400800d0d7d) (w 0x1c563a987910e2a 0x1e463fd88290fed 0x1f7654388210d6d 0x2a0e3aa81b70fe9)) (q (w 0x1fcc4a0856d0ff1 0x1d4c40087fd0fd6 0x19742458ab68adb 0x19bc33886730cee) (w 0x112455581ec8fd7 0x164c4a887eb00a2 0x15fc4cb883110da 0x15b449f8811107e)))))))) (q (q (q (q (q (q (q (w 0x270c21182a313a6 0x6340c18131015e 0x1dd406981810ab6 0x156c0d389fe8adb) (w 0x108c3ba856d0302 0x28ba2b6c0d3015e 0x28523bac453149e 0xf7423d82b705ba)) (q (w 0x1f423f5c9b70412 0x3cc22988471042 0x208250ac209153e 0x19d44188671137a) (w 0x28540c38774950f 0x209c31487eb136e 0x5da50ac7eb14f6 0x299c0e182390476))) (q (q (w 0x1c343eb8a9f0f22 0x158c3fd87f90f12 0x28545438449064a 0x20fc413886d0c52) (w 0x1fac53d882d130a 0x15b406981311386 0x1fdc27587f88387 0x1fdc27887e6864b)) (q (w 0xfbc4fb842a8f23 0x1ffc3f886bd13ef 0x1f944fb86b6942b 0x1e4450a84f10fda) (w 0x1ec52983d48f23 0x12c18e83d91216 0x1e44481882d130a 0x9bc129809502c6)))) (q (q (q (w 0x6b411a823104ba 0xf744e982950536 0x6044e1842315ba 0x1ea0d6c18302fe) (w 0xbb40bc8049002e 0x9bc48588ab07aa 0x14454381f9052a 0x274448180c30096)) (q (w 0xc740bf8423012a 0x18a44c283d9105a 0x18cc3c8ca7b104e 0x70c00789c3035a) (w 0x2bc09880d30ada 0x36402a854c835b 0x16dc086811101aa 0x2734321831f106e))) (q (q (w 0x1e9424583df0a2a 0x1dc43ce87a30f32 0x282206ac7ab0dea 0x34c05784230fd6) (w 0x35206cc1ad0ada 0x94c1b1809507a6 0x139411a82311212 0x274c14a846b097e)) (q (w 0xe2c56e850d0a16 0x36450481830302 0x15b40d68399073e 0x2bc4e1842301a6) (w 0x15a2069c00f0262 0x3a206ac741109a 0x5ba06cc0fd0792 0x24720b7c18b000a))))) (q (q (q (q (w 0xfc446041ad904e 0x97406a41c3844e 0x1f4c2dd8201069a 0x70e22384dd0386) (w 0x1abc42682810819 0x1e6406d834913a2 0x1dcc3cf87410386 0xc3a113c9c30846)) (q (w 0x134c2bb40a38146 0x1adc1a487b2861f 0x2bc04a82268693 0x89e069800f0262) (w 0x269c42685bb0be9 0x1e8c3cc81b701b6 0xd821a6c4470e82 0x70c1a6436389aa))) (q (q (w 0x270c21182330402 0x89c069800f015e 0x89e23681ac8387 0x8c44db81a30529) (w 0x108c2c18a08869b 0x34c05781c30716 0x5cc13d894c8387 0xe7e0b989b68733)) (q (w 0x142c270855b034e 0xfa416343c98a1a 0x119423186af0322 0x17dc331849b053a) (w 0x25442fd8329063e 0x20b44c284430646 0x1d043d189970c96 0x1e9c54d87a10f4a)))) (q (q (q (w 0x8ca0c8c1310f3a 0x244353429d8732 0x20241ad85b701ae 0xc8c23689db1016) (w 0x2b0441e8349089a 0x274448185a900aa 0x17ec4138629061e 0x20b44c282fb0c96)) (q (w 0xe2c1e48a088123 0x70c05784230322 0x35e069800f1386 0x73c4d880d90531) (w 0x6fc4b380d983a6 0x8341b48257088e 0x64606980d704e2 0x8cc11a81a308a5))) (q (q (w 0x70e138808b0efe 0x198c10081f9136d 0x110c4948329095e 0x1e943d18997105a) (w 0x12fc3d38a9b0f42 0x270c13882950146 0x14419480b2858f 0x2a6c3d286630afe)) (q (w 0x7bc0d589b7149e 0x22c4e182950a1a 0x644163838b04e2 0x34c06b800f0262) (w 0x35c0c882c71412 0x108c098800f01a6 0x2b6c4f8400f815e 0x195c069c153052e)))))) (q (q (q (q (q (w 0x195a06bcac715c6 0x4c636f81c90aaa 0xfbc131861b0855 0x34c4db86a10402) (w 0x108c24581310546 0x1b2437280af1386 0x3c36e800f0dbe 0x3c05780d71442)) (q (w 0x26dc105892081a7 0xb74379847a8263 0x64621189350b06 0x122424e897d0861) (w 0x1b7446281b70bee 0x15fc4cb83d912a2 0x13c41c5882d130a 0x1b6c0c886e10792))) (q (q (w 0x2bc4e180d70dbe 0x35e069800f0d92 0xb1e0938995158d 0x18a418f8323089d) (w 0x209c408898513b6 0x270c187c46d09da 0xe8428886d70d9a 0x1b6c06986df094e)) (q (w 0xb1c00780d70dc6 0x10c218fc0d3015e 0x1a840d981f104c2 0x8ec2d885a902ee) (w 0x6b426184c50cae 0x11b44ed84490646 0x20444c282fb0dbe 0x34c36b86c30d9a)))) (q (q (q (w 0x87c2f2857f0742 0x270c364831f0dc2 0x35c37186db09da 0x34c05782c7001e) (w 0x5a40b8825481a7 0x35e367820d018e 0x6ce0938a2d158d 0xfbc350816915e1)) (q (w 0x20fc4368985085e 0x6ac0b4829483e3 0xe84371850d0fd6 0x6cc0f842618716) (w 0x1b8436d84f104c2 0x34c05789c301ae 0xa3a057c00f0dca 0x26c450f865703b2))) (q (q (w 0x261441683d90652 0x9c414b81270efe 0x1b8436d84f10dbe 0x7dc04341b381ae) (w 0x1b8c236808d0cae 0x1dfc0f789c30366 0x1b7c1388297024e 0x1b6c06980af01ae)) (q (w 0x3e0078a21001e 0xda44b380d904ad 0x24f2043c271041a 0x1aec338826300a2) (w 0x1fec3a787ef1136 0x208c22440af9386 0x1ae433780c900a2 0x235c32a40d38e9a))))) (q (q (q (q (w 0x36624585550cba 0x6dc02888b50891 0x34c06c87550cee 0xa5c0f78159015e) (w 0x2be4e182d7052a 0x6ce51c827d153d 0x7c651c827d09fd 0x98651c827d0c19)) (q (w 0x2ac432e883b0ca9 0x24f206cc0d903e6 0x19dc064805103e6 0x36606c87550d82) (w 0x14422481f31199 0xbee277868a858f 0x1aea18fc1d903f5 0x1e2438687d7001a))) (q (q (w 0xbf21a4c7fb0e9e 0x110431b89510402 0x27e217ec827132e 0x19521d0c9c314e2) (w 0x13ac46a43e9801a 0x3cc0f7818d036e 0x156c3a484ff0b0e 0x28e416b827d0536)) (q (w 0x124c24843f1829e 0x241c13082d6889f 0x3664e180d884c3 0x17ca108c2110945) (w 0xa52229c56f10ee 0x19d2114caad0452 0x105e3fc8acb082e 0x1ed433280e10e85)))) (q (q (q (w 0x242c1a283e70f7a 0x3843a043458846 0x38432943e78f56 0x1a0c34f86990d2e) (w 0x198c1f387a4898b 0x7bc14943e78f46 0x53c313826089a7 0x156a270ca3907ba)) (q (w 0x2512272c90713a6 0x9447e451588da 0x15a6263829a8aab 0x210c557456d8e26) (w 0x1a445628679001a 0x113a2bbc6870cfa 0xa8e0a982ad0546 0x24cc0fc88cf050d))) (q (q (w 0x1622227c2970536 0x16260c0817f03f2 0x26dc1cf8221052d 0x270c26245b78b12) (w 0x3c21182a3001e 0x15dc06484528547 0x1a7c34b82a30cf2 0x1102151c00f0d06)) (q (w 0x1c1c3a487d109da 0x9740f8827d01e6 0x19b20f8c20105ae 0x1d2c3f687e501c2) (w 0x122c10d40e18fce 0x131633b866f0ce2 0x9844db820b03e1 0x1974220866e8aef))))))) (q (q (q (q (q (q (w 0x16ec0998acc8b77 0xf9c27a883f0aea 0x8d411880950402 0xa6c12e81a301c2) (w 0x4ce2bb814f05ae 0x7e413081f1136d 0x7c60a78a390536 0x182412e84d30435)) (q (w 0x122c27688270882 0x13fc3a4871b0fa2 0x82c5348707153e 0x1f92269c9b70402) (w 0x1fca2bbc74b0882 0x4ca2f9c7530882 0x4ce15189c303e2 0x1e043e7800d0d6d))) (q (q (w 0x363a587ed0e0a 0x12d415a841505d5 0x1434285847b09ae 0x2bc12e80d883e3) (w 0xd140f8838b01a6 0x270c21183e70692 0x169c4db82010546 0xfa432e40af8266)) (q (w 0x202c40486690cee 0x17ec1a4846d0a2a 0x13b4413864b0c12 0x344e180af0e2a) (w 0x4cc2d389b70402 0x182402884c4801b 0x13d438a88271206 0x2dc10083e70a1a)))) (q (q (q (w 0x38411a8231012a 0xa540f781ab0346 0x6040bf8287052e 0x270c2d3800d015f) (w 0x134a006c1330546 0x56414b829b03aa 0x4cc00681590b12 0x10a006c2a31386)) (q (w 0x10e3fb87ef12fe 0xfc206cc48b1365 0x130438740e189c2 0x1f9c3f687e90fca) (w 0x3840c085688267 0x3415189c3029e 0x8840fd829481c3 0x2bc4db839f030a))) (q (q (w 0x169c00682a31386 0x5642db40af81c2 0xa8c00680e1015e 0x1854194889c801b) (w 0x7e421886df0cae 0xa6c12e89f103de 0x1b740a781b705ae 0x1b24372800f0cf6)) (q (w 0x6ac09840af801a 0xa6c25f81d50a12 0x18dc4328519052e 0x1b4427a88270bca) (w 0x1a8413183ef0db6 0x113c32b40e18d92 0x179430488650a2a 0x38437184ed104e))))) (q (q (q (q (w 0x19ec4e180af0dbe 0x3436d86e5001e 0x169c2c4847a81c3 0xe2c1d8842b024e) (w 0x1b8c25f850b0a12 0xfbc13182f10a32 0x179431b80af0d42 0x1b6c07086e1043e)) (q (w 0x3433d86c90dca 0x2612006c00f1386 0xbec34e40af9412 0x1a24349840d01c3) (w 0x3414082d7001e 0x1a543048514830b 0x1a740c281f1904e 0x1a4c34489c3081a))) (q (q (w 0xb5c2d486530d32 0x616007800d0502 0xe2c40e850f0a19 0x156c0c682c703d6) (w 0x7c2151c32900a2 0x1a6c151869d09d6 0x7bc3298aad030a 0xa5c14a85a9024e)) (q (w 0xb5c34c867b1386 0x616007800d0502 0x3c07081910019 0x274442189a681c3) (w 0x1a5c0f8c1b70323 0x2b144e180e10547 0x19ec0c286790192 0x1a2a070c00f0d06)))) (q (q (q (w 0x384007869b09e6 0x32456289c30546 0x1a0c33d81850cf2 0x215c14d40e1801e) (w 0xa8e2c1859d06c6 0x25040c842c7909a 0x1d4c35f812d0192 0x6144e182c70546)) (q (w 0x21240c8c00d01c2 0x26141ec89c6858f 0xe3c27b80918122 0x324355830e85af) (w 0x34a17dc9011136 0x2aac0db825d0342 0x113417d89a70492 0x209c2bf86290aae))) (q (q (w 0x25411982011386 0x14444e1838f05ae 0x3425380e1030a 0x7c20d0c2c70322) (w 0x270c0d087a314e2 0x2320d0c2c7030a 0xe3c18741f183e6 0x1cf43a7874b0e82)) (q (w 0x14444e181a10e8e 0x6460c8800d094e 0x9ec0d0c1f91531 0xa5c14d89330d6a) (w 0xb1e093812d0bbe 0x6460c2800d0322 0x1ac216bc1591509 0x1ed217dc6110062)))))) (q (q (q (q (q (w 0x68c53442f385e6 0xa5c14d893304f6 0x2544b2824e868b 0x15ec17d81b70216) (w 0x1d44169874285f7 0x1bac3a3873d0d4e 0x20fc2ba82f305f6 0xf22179c57f0aae)) (q (w 0x1afc44a89591426 0x15d44e88aaf0186 0xbee4518a9b107e 0x1fcc069838b0791) (w 0x42c0f640d38fde 0x56406981b7049e 0x8d4100818d068a 0x164c17d80950466))) (q (q (w 0x2a6c179857f0aae 0x1d4c52483c881a7 0x228c17980d30e7e 0x64454d89c3030a) (w 0xe82069c00d01c2 0x25414e410b85ae 0xe3c4c2809107b2 0x34085893f09ee)) (q (w 0x20fc2ba80e1030a 0x644069893f1386 0x2460c2800d058e 0x1b8c36f892b061d) (w 0x14444e184a70546 0x1b5c36680e1001a 0x1b4a069c0910db6 0x26141ec83e1148e)))) (q (q (q (w 0xf241c583a91426 0x42e54d86cf0db2 0xa6c13f827b051d 0x1b8a0c8c159052e) (w 0x87c08586090a2a 0x34c36d86e10dbe 0x1a840c886570b4e 0x340c280e10122)) (q (w 0x258434b400d9386 0x974137867907de 0x2b7441382950c6e 0x1a6c3f5869909e2) (w 0x1a7c34e869515c2 0x246006800f1386 0x1fdc35d82d30f6d 0x34e3c4870d0fae))) (q (q (w 0xa6c05b850d0bc5 0x28c43958233034e 0x2441068103018e 0x146433b40e1801a) (w 0x100441383290c6e 0xdac51483d301a6 0x142c54d84bf09d2 0x9741298159016e)) (q (w 0xa5414d8231046a 0x1fac0c08add13a6 0x267c4e18423120e 0x25843f940d3801a) (w 0x105c0ac829704ba 0x267c56588010ff2 0x34c53d88270c6e 0x24400689c301c2))))) (q (q (q (q (w 0x49c5168ac48123 0x9b456e8a9881a7 0x241c14b829b04d6 0x267c35f40e1933e) (w 0x49c09680d301c2 0x1a62048c00d0122 0x194c41386090a2a 0x270c137829702a6)) (q (w 0x3c34a84ed001a 0x19e41f780ae81a7 0x13dc4e1842301a6 0x3c34a84ed0d3e) (w 0x28b400640af8122 0x2be0578127158a 0x1782069c3ef0d69 0x16cc2dc85ef07de))) (q (q (w 0x28c2070c8690b6a 0x24427b820d0df2 0x34c2f0410b801a 0x1c6c54f84ff0e0e) (w 0x131433640d38b0e 0x1bec061810f00a2 0x28bc3ba81ef039e 0x18dc2ba80d3030e)) (q (w 0x824413883f0c12 0x2bc4cf89c3136e 0x13dc0858a7b001a 0xe3c53e40d38122) (w 0x344e180950f22 0x42c069809109ee 0x19bc1f68672830b 0x4cc021851508da)))) (q (q (q (w 0x6340d1829504ba 0x61411982350402 0x209c31b860901a6 0x192c2fd89971252) (w 0x13dc0858a7b1386 0x2bc0698a3b0122 0x34e42c81e88123 0x2752085c6b51531)) (q (w 0x267c2d3418584da 0x64600680af0122 0xa6c135826d0341 0x267c0d0c6b5052e) (w 0x49c0c8812d043f 0x24600680af0122 0x282a057c72b0efd 0xc7c0e789b101fa))) (q (q (w 0xa5c0b1877f03f6 0xe2c41640fd84e2 0xa5c09389c30a1a 0x13c4006809104e2) (w 0x4b6007869b0d2a 0x4b434e88350a29 0x1a6c194869509e2 0x68c0d581030d32)) (q (w 0x270c211865301fa 0x34048877f001e 0x2419485b481fb 0x4b604a80a910e2) (w 0x1c0c8c2d913e9 0x4b411a88fd12d6 0x282c1ec80c30796 0xc7c0e789b109c6))))))))) (q (q (q (q (q (q (q (q (w 0x270c0578aad03f6 0xa5c093877f0116 0x24407e899f04e2 0x14341ab412d801a) (w 0x9c414b81c3016e 0x40c0d5817f0302 0x1dfc09680fd0346 0x124207ec091001a)) (q (w 0x5640fb81f90ac6 0x3c3bf829701fa 0x246048800d04e2 0x1a841f78ab30da1) (w 0x1b944e1899f0b4e 0x34007867b01ae 0x56413340fd8122 0x26c41ec8400825b))) (q (q (w 0x1b7c19485a7063e 0x2dc0e1428f8cae 0xa7613882970a1a 0xa74371846d1569) (w 0x13c4147817f0356 0x267c2d386df0db6 0x1b8409680fd0efe 0x34048867b01ae)) (q (w 0x2372006c9c3001e 0x13d43d1400f8156 0xa9c46e40918fca 0x3f6218857e81af) (w 0x4b656584eb14b5 0xd1a147c48b13bd 0x98c0f984a50b7e 0x1fd43f7866f0d72)))) (q (q (q (w 0x2274474429d8e9a 0x1e92163c1b70862 0xa72169c6990722 0xa763f7866f0652) (w 0xb5e32a83290d75 0x1d3c0f983ef05e9 0x1d5432e874d0d4e 0xabc01442f38026)) (q (w 0x143426b82f5876a 0x2aac21842fb8a12 0x15fc30485150e9e 0x4ec4d1430f904e) (w 0x1a0c3aa874d0e9e 0x16ec2f9830f0026 0x27fc17d884d0aee 0x6ac0d182310402))) (q (q (w 0xa6c389825d03de 0x34211813f052e 0x1f9c27a87a485f7 0x1adc27a86ae861f) (w 0x1a0c1c88740868b 0x13d430b8662868f 0x98c4c28091061e 0xd2641882d707de)) (q (w 0xc3c1a2848b109d 0xd2441683a98122 0x1fec27a8abe8693 0xec633b87ab0fda) (w 0x19743a681510e9d 0x2420a8c3b10692 0x18dc2ab88271082 0xb5c13185190c86))))) (q (q (q (q (w 0xe443574349884a 0x10041f783b18cf2 0x142c25f83490752 0x5441c58acf068e) (w 0xbec1b682010dce 0x28240a84349801a 0xb1a0a8c6e70846 0x195435c86bb03e6)) (q (w 0x1d4c0f9828e858f 0x1a0c32e874d0e9e 0xbec1a48150851f 0x54617d86e705e6) (w 0x3409f824d0ad9 0x8a428442f382a2 0x2af42b342fb87ba 0x1cf43a386eb0ea6))) (q (q (w 0x129423582fb0026 0x7cc13285eb0c1e 0x1d443a783ef0652 0x4c3aa865d0d4e) (w 0x19540f886ba8693 0x258425487f686db 0x22e414e85191082 0x17ac2f385570c1e)) (q (w 0x98c4c2842b0be2 0x7c43fd429d87de 0x7c43a743a98cee 0xdb41d4829d0cba) (w 0x194c1c88662853b 0x21b4216832906db 0xfbc13185190c82 0xd1c56782d30762)))) (q (q (q (w 0xa741c5850b097e 0xd2437382fb08d6 0xb5a14ec15105e6 0xd1e4c2882d07de) (w 0x146a163c2d7058d 0x98c28c8ae701b2 0x179c30788b9058e 0x4b421585f10bd6)) (q (w 0x1b9c1478347064a 0xca42758810825b 0x19dc40087ff0ff6 0xa7450486e7025a) (w 0x54417983490846 0x48c00f88dc825b 0x29541d44151801e 0xdd433b428f8ff6))) (q (q (w 0x62a14ec347105a 0x54414d824d03f2 0x20120a8c147055a 0x544096424d8156) (w 0x119c1434151801a 0x51c14b829b03ee 0x4b6006812d02a2 0x54613081a30535)) (q (w 0xbe05f8a95005d 0xa5c14d81511101 0xabc159802f0766 0x8d400f88dd0416) (w 0x50c05381230466 0xacc1d980ba805f 0x23740b98223055e 0x29c0918233003e)))))) (q (q (q (q (q (w 0x220205dc14309c2 0x2ec14b829b0066 0xbe0538143005e 0x50c053812300ba) (w 0xce0068423025a 0x16cc32c85cd10f5 0xc1404140bb812a 0x24e11580928107)) (q (w 0x2642096c0a71401 0x7e4568415182ce 0x88e009824882cf 0x93a115c0130495) (w 0x4c12242498026 0x91e0098246848b 0xba2125c01310a5 0x14fc10d424f883e))) (q (q (w 0x986009893c8437 0x222a163c53f0a29 0x53426c42e9880a 0xbce55881c8829b) (w 0xff210fc159043d 0x4c4d3432592b2 0xe62798038868f 0x9a046c5430119)) (q (w 0xd7401343498836 0x77600981dc86bb 0x96215ec2770579 0x241c4e943758796) (w 0xd9e22183668767 0x29b21e5c2b70c0d 0x4bc05943e1920e 0x42620e81088167)))) (q (q (q (w 0x5b2021c4ed0085 0x14e4108416d8f5e 0xe76226839c8423 0x65a047c135011d) (w 0x4c01e419789de 0x1b6275806c807b 0xba21f3c0131081 0x107401c42e989b6)) (q (w 0xfa620f85448073 0x2152036c53f00d9 0x23721f7c25b00be 0xd8426b83b5055e) (w 0x9b408180c71176 0x9ac32d820d04ae 0x50c119811504ae 0x73c37d43f1841a))) (q (q (w 0x256446e43fd945e 0x25840f8866e8803 0x7c451b87a483e3 0xea41a885e71172) (w 0x198c545866483e3 0x209c43682650ce6 0x146431b8641101a 0xb4c1d8850b097e)) (q (w 0x242c0f8838b159e 0x25405582010802 0xa5411a823104ba 0x1fac54d8add034e) (w 0x4fc09382fb08d6 0xcc1f88143028e 0x5c20f8c423001a 0x17c09242658156))))) (q (q (q (q (w 0x146c06c897e8753 0x1f9a1d8cae70a32 0x20ca021c7f90086 0x2a1a206c6750652) (w 0x11b43f244158652 0x103420a889d094a 0x804021c043081b 0x97414a825703de)) (q (w 0x183c45c88190762 0x17ac2f385e9101a 0x108c48583510bca 0x28242008415851e) (w 0x108c1f881f10286 0xcc093813f028e 0xfba200c00d0156 0x4941f7c959108a))) (q (q (w 0x4fc09384150802 0x282401983f1028e 0x108c006814303e2 0x183c40c804283e3) (w 0x17942f585e9101a 0x28240f7842b051e 0x80412983e1052a 0x51c0938233046a)) (q (w 0x242c08a83f10286 0x3409f803301ca 0x1fba021c1f10846 0x1c343d287e7007a) (w 0x10343fb86990f12 0xec412e829503de 0x203430788b91032 0x17a40b685c90baa)))) (q (q (q (w 0xa742f285eb0bce 0x242c504842b051e 0x2ea01eca9b0846 0xec205dc0a71412) (w 0x179c45c828f114e 0x5b6211890b06a2 0x542f1838f10cd 0x48c0b6838b017e)) (q (w 0x10c006803d014e 0xa4c5078258807b 0x48205fc0df04de 0x24920b6c0e507de) (w 0x29c091867f002a 0x2fc0b6803d0dce 0x560218033001a 0x5417d84190535))) (q (q (w 0x2ec08f40158086 0x192201ec24d0846 0x16cc24584c1122e 0x17bc2da886710d2) (w 0xf406188d10bc6 0x16e201eca7b049a 0x93408f812d026e 0x3841a0887c8177)) (q (w 0x23442f188670b66 0x242c01e80bb0186 0x93421180bf02da 0xa6c56e87ea807b) (w 0xcc0068015007a 0xb438940158086 0x99442a825a805b 0x2564090811f003a))))))) (q (q (q (q (q (q (w 0xb433f403d81ca 0x1cac14d402d8dce 0x10c01980150177 0x138c0ec8aa6802b) (w 0xce3bf82710ac6 0x137c17a4043802a 0x68c0d585090a1a 0x22c50583fd006a)) (q (w 0xd63bf814304e2 0xc14185896b10a9 0x14a44f084110562 0x70c11a823303b2) (w 0x2ab401a811501ca 0x9c4211877f0086 0x340a3813f002a 0xb5c1948a568087))) (q (q (w 0x2fe4c2882d107a 0x541388043052d 0x38655683568087 0x161c08581cd0e91) (w 0x38209bc7b11182 0x5414a800d028e 0x73655684c682db 0x19740f9846d0119)) (q (w 0x2363a7874b0ea6 0x29ec05f81f18026 0x1d4c163865c817f 0x4c307874f0e96) (w 0x99621589850bd6 0xf4c44a8497140d 0x29ec05f826507b2 0x51c09f81270086)))) (q (q (q (w 0x108c00681431412 0x5b600a816d04fe 0x22ac0b989ef02f1 0x60405f826507b2) (w 0xe644db417394f6 0x5cc0f8898507b2 0x49c53d8043002a 0x50c5048147027e)) (q (w 0x340b681150846 0x2fc0fc813682db 0xa6c00680b50086 0x5b414b827f04f6) (w 0x3ac08f40bf802a 0x108c05f8a09014e 0x3405a816d0086 0x22ac0bc40bf802a))) (q (q (w 0x9940b983d90156 0x2d40218a7b03f2 0x2fc0b6829b001a 0x30c0ee40bf802a) (w 0x13fc02e81b70242 0x3405f87130e92 0x9ec12e804314f6 0x540b6829704fe)) (q (w 0x28240538594817f 0xe62075c29b0716 0x29c08f822f0202 0x68c0d486e71192) (w 0x9ec14d80b503f2 0x4742bf4101852e 0x1d2427f80a70026 0x3ac05f81011592))))) (q (q (q (q (w 0xa6c13d827f03de 0x3421180b5052e 0x10c0b68a7b002a 0x141948008817f) (w 0x2644888ad153e 0xed206bc0d707a9 0xf240ca84df144a 0x108c0c0855b06c2)) (q (w 0x10c05f839f0286 0xa5205fc00d002a 0x2fc080c27b155a 0x2fe00a800d028e) (w 0x4762ad81a3073d 0x2fc14b829b04f6 0x83a021c0150086 0x83412b80e5088e))) (q (q (w 0xac400740bf84e2 0x14a40d18497046a 0x1fba007c17f052a 0x47e22085bb0892) (w 0x83c08a80ab01ad 0x97408f82010466 0x9942f283d9001e 0x4c223884d104e)) (q (w 0x108c0a18a09011a 0x10c05f8127028e 0xa52007c00d002a 0x47c383825d00fa) (w 0x209c1ec85e5115a 0x804046801304ca 0x51c093884d136e 0x282400a8043017e)))) (q (q (q (w 0x3c211800d0286 0x1e940f9824a801f 0x404007407d8f46 0x3e0068147002a) (w 0x3c06bc6f30709 0x10c00684230286 0x28441b4400f802a 0x294408f413784e2)) (q (w 0xa5c14d825d0346 0x209c1ec85e50012 0x21340808265105a 0x3c09b808d0026) (w 0xe1a004c0150086 0xd1c2e882011436 0x13fc0db8013107e 0x48404a80c30e92))) (q (q (w 0x111c26e805d0246 0xb202eca85109a 0x108c0758009016a 0x260068015001e) (w 0x2a14079838f00b9 0x4dc00485611162 0x3c4828043001a 0x167414d4009802a)) (q (w 0x54021800f0012 0x3624587c48013 0x13f4318860f0436 0x200c3e588170f86) (w 0x51c3e587cd0982 0x22f43cd8a050f92 0x1f1c0a580090286 0x1c82007c14b0012)))))) (q (q (q (q (q (w 0x129426684cb0476 0xb627e85030942 0x4c131848b05f9 0x206440b802c8087) (w 0x4c496864b0c1e 0x200c00783f10e8a 0x1de40a386670f8e 0x22f437e868f0f96)) (q (w 0x1f343cd8143140a 0x11f2007c0090296 0x1dfa02ec8d91252 0x2360a3827101c2) (w 0x16c43e2848f02ed 0xc9c11c823b0986 0x12940d684fd0642 0x1efc37e87790942))) (q (q (w 0x14dc307864b1032 0x2343a28013102e 0x51c33387c71006 0x50c502868f0f96) (w 0x22f4004814b0f92 0x240a5800f0f36 0x149412e816a811b 0x6b425f8489091e)) (q (w 0x205c4ed818f0436 0x15fc30485570f86 0x1f2c0db88d5104e 0x200c3e280130f7e) (w 0x129c05f87450f8e 0x22f4502800f011a 0x52c0a381430f36 0x144540400f8012)))) (q (q (q (w 0x564046c6671006 0xd0c2de40e1824e 0xe1c1c4805500a6 0x13f404e84730222) (w 0x1de4502868f13b6 0x209c31486fd0f96 0x192c457857f106e 0x15fc2c7883701c2)) (q (w 0x1f2c26081270a6e 0x1f343e487c70012 0x270c53d879b0daa 0x1aca029c009001e) (w 0x274064868f10ba 0x144506869e80ab 0x270c49389bd0982 0x19c456986de81c3))) (q (q (w 0x178208fc9c30d32 0x1f940998ad701de 0x270c52a87dd0db6 0x14450640ef823e) (w 0x50e32a8679026f 0x5ae33781370d2d 0x13f408f89db01dd 0x18a431b883701c2)) (q (w 0x29ec4e188270afe 0x19cc09b869a81c3 0x29ec4e180e10dc2 0x8ec020806681c3) (w 0x2c404d80970472 0x209c53e88290aba 0x198c3d2805103e6 0x1dc435786d10f4e))))) (q (q (q (q (w 0x1a2c3d586f50f3a 0x10653d89c301c2 0x19d434e81370f51 0x19e53d89c30dc6) (w 0x96c48740418082 0x6c406180c90402 0xddc0f48ad70962 0x240c2c788371226)) (q (w 0x7cc29b857f0c96 0x1a6432984c100a2 0x19e433d869b0d3e 0x27e204bc9c3072a) (w 0x20dc04d832108ae 0x7cc2bf8a7d0166 0x1e941cd83a300a2 0x1dc435786d10cc6))) (q (q (w 0x25c34586f50f3a 0x29ec4e180670082 0x55c0af815d0083 0x14e007812700a6) (w 0x12ec04bc44b04ad 0x271c3a2833b041a 0x30c47b80c9070e 0x1acc41f89d10ba2)) (q (w 0x1440a986668137 0x1a3c04e89030136 0x1e6c4e181271412 0x14c00786d5117a) (w 0x3243a240b18012 0x15d4119810f041a 0x144481883f012a 0x56442e86670d66)))) (q (q (q (w 0x2445e86d50162 0x14c00789c3024e 0x122c10d86da8163 0x182436e811f0392) (w 0x270c41f88270aea 0x2ce36886e30dca 0x12ec4e3820d012d 0x14419d86650cba)) (q (w 0x17442ba8111070e 0x20e44354097907e 0xe5432940e1812a 0x44404b80510cea) (w 0x30c06580c901c2 0x20fc0a1857515ae 0x57c0ae80b31386 0x3c02980b102ae))) (q (q (w 0xe5434f4097824e 0x25441c83a081c3 0x270c41f89030aea 0x2cc04b866300a2) (w 0x55c029800f024e 0x2134058815d02be 0xd1c255848680a7 0xb9401986c9036e)) (q (w 0xfdc1e983cf0186 0x1641c386d30676 0x20fc2e880090daa 0x1b8436e8537129e) (w 0x19ac36940979386 0x12cc2578341097e 0x120c0d8863b0402 0x12244fd80b184e2)))))))) (q (q (q (q (q (q (w 0x1b84138856309c6 0xb0c03240b38dba 0xa7c1a081bb1446 0x7a4026854d0b86) (w 0x25c42fb82f70392 0x1b5c36686c3118a 0x1b4433d83950cae 0x15fc2c9883f0ba2)) (q (w 0x270c3708537129e 0x1b2436d86dd036e 0x14dc4a7815f0166 0x2644e1864b1226) (w 0x1b8c1ca8097013e 0x1b540ae867b00a6 0x13600786d10012 0x279429183f712bd))) (q (q (w 0x86c4ed8489097e 0x1b6c4e181c90dbe 0x209c3048395088e 0x57c0ae867b009a) (w 0x1b4437180090daa 0x13600789c300a6 0x1acc06480330e89 0x43c04e868f10ba)) (q (w 0x20fc2ba81271206 0x282c4f984e280cb 0x1d1444a82710ac6 0x22a406482890186) (w 0x282434786b3013a 0x144333815902a6 0x20fc2ba85d100ca 0x19609380090f36)))) (q (q (q (w 0x138c50581d3154d 0x267421c409784e2 0xfdc335894b09d2 0x27e204fc56304e2) (w 0x30c41f857515ae 0x49c2b180970167 0x134032815d02be 0x25e00789c300a6)) (q (w 0x32443588250cb9 0xe8456b814301df 0x25c09bc83f0aea 0x1940ab815f02ba) (w 0x14c00789c3024e 0x1540874065809a 0x20fc2ba81271206 0x15d40778ad680ab))) (q (q (w 0x25e4e1883f0286 0x2824347809d0135 0x144333815902a6 0x49c057874500aa) (w 0x194026800f1386 0x26e004879b00a6 0x6fc0e989571361 0x9c4106836904ae)) (q (w 0x5744e18137015f 0x19404d815702be 0x14c0078127009a 0x794232400f909a) (w 0x1f0c026c4430906 0x182440a890d104e 0x122c401846b0942 0x1f243e687c705f6))))) (q (q (q (q (w 0x3c0a380090f8a 0x49c04687c680a7 0x20fc2ba85370b1e 0x78c24140658012) (w 0x122c221846b0942 0x158c3e387c307ba 0x27448186110e8a 0x5640a9868f0d66)) (q (w 0x183c4a7857500ca 0x270c36a8537107e 0x3c09387c500a6 0x243e487cd0f36) (w 0x1044185831a80a7 0x944d880658106 0x3940e1823503b2 0xd408a81170dfe))) (q (q (w 0x1dfc05184df027e 0x15d4046403584e2 0x1b5429b883f0b1e 0x6dc544408d9386) (w 0xd43a2855b0026 0x40409387c5011a 0x3c02987c71006 0x293c12b40358012)) (q (w 0x3243a282710efe 0x274435989070186 0x270c36a868f013a 0xd40a3815902a6) (w 0x1e6c007812700a6 0xfc457040358012 0x8cc46388bb016e 0x1f1a029c20d0206)))) (q (q (q (w 0x1d143e686b30086 0x152021c13f0012 0x1f1402186d500a2 0x1d14009879b0cce) (w 0x24007803500a6 0x15604e86108087 0x54c36a868f0d66 0x15d4021814702b2)) (q (w 0x14c3a28013107e 0x3c01a879b024e 0xa8c06b40438012 0xd600780350086) (w 0xd4021c4f50f85 0x128201ac0090f36 0x14e37281c91276 0x9044b783d9135d))) (q (q (w 0x19940b58a7712c2 0x50c02880cb0cee 0x47c029890313a2 0x209c30785750c6e) (w 0x1c4e18537107e 0x8d412e8095015a 0x11ac56e81a7052a 0x241c09382fb0fd6)) (q (w 0x3c437815f02ae 0x10c2046c0350296 0x26e36e81b70392 0x35e4f1822909c9) (w 0x1b2435082630135 0x25c2bf809b8dca 0x57c0ab8127011a 0x52c4e1800f10de)))))) (q (q (q (w 0x254497408d806a 0x1b4433180511206 0x57c0078127011a 0x23601a814b1386) (w 0x2c436984890b89 0x288c4a789130682 0x28c25f85370c96 0x9c437086dd118a)) (q (w 0x25e0a589c30efe 0x63446a81b70db9 0x72404b855b0d92 0x52c4e186d10db6) (w 0x6fa04bc15f0202 0x270c0598a0b07fa 0x52c437815f024e 0x3c01a808d012e))) (q (w 0x2ce4e181368163 0x55c09380970162 0x57c007814b10de 0x26a046c08d006a) (w 0x49c4e1857f0166 0x234570815f02ae 0x3c01a886f0296 0x12f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6308741166),(1,14794586003383372562438),(2,1026919682631073927),(4,869265103337013295),(6,1008875043591921760),(7,9150454343807296847919),(9,516155),(10,9298028278252951027759),(13,62871485144761566481203340),(15,1171591),(19,1835103),(20,13020479647),(21,136904768397462),(22,281390219170923247352733849943014879452916979635265553),(23,76170591646363653221064848),(24,10551947470165694996502),(25,1139547061408506043),(26,8265010628269238370351),(27,138553499066414),(28,34760233285634986286137366),(30,120409073909919),(31,10603716638),(32,343045836832909663852975468829860893679648),(33,123153289052247),(35,584369360696268336208670851216),(38,60154828204094160420551370321521270831),(41,7464550703681497661265100073721886),(42,708130115437997659825648148505),(43,111834825765744304433283122),(44,12618090910408166268950),(46,567612258207651305079697460745479079551058),(50,554663938795119359537198620814),(51,41210976603691472672824956837924560928),(52,87421510336598),(53,13873054991866326212696),(54,407816507271813973339533161295000989058997432497122033091269533769734),(59,53199119357155448965939336),(62,11142220762527270313998),(64,76473745596118427521188034),(65,14832722075),(66,139104932790453),(67,76473524226164749350838430),(69,16980418748),(70,73147133255047433627090991),(71,3166841946425577600608726120151796729356886022),(72,974954),(73,16442949781),(75,76169447804084006563856431),(79,76473708765680674817974459),(81,139104597016753),(87,76473524221661149723345052),(89,253196336406527244372896303943972785750047),(90,139101174227101),(92,139103053267039),(93,133603616317600),(95,1139544309341053087),(96,1013428676367556761),(98,2535600816705940878209742134288410),(99,16308985991),(105,1906700021816972425492386522808334),(106,614074479258950565124234428463),(107,41875732786448055350201246337398685840),(108,8928787148157150437485),(110,282277532887434866873424109578),(112,9297843628470816153687),(117,9150593972990079393881),(120,1117025756146180201),(121,1116991675178483832),(122,8412728728487013326993),(123,1139547611231649980),(126,2596440611528729591467466404782122),(127,1013416029702004872),(128,139101174407312),(132,7018560508610361091499881717309471),(133,810742502202245148),(142,133053390684337),(150,10671546392),(152,1094469278726602782),(153,114857251112344407899947068),(166,8412728714190879137937),(168,1819518574713471015),(179,869293696008462448),(180,869298644481982494),(183,1026919682631073959),(184,13020520582),(186,1859718),(188,13020504198),(189,12953313375),(190,12148162694),(194,869297544030847121),(197,107214464712872),(200,76473745632148873069215932),(201,1324083581899038726),(203,4192710258614144095408718211193115768867061794),(205,76473745596118426715701408),(208,7121285473553605599260),(210,1368201),(214,316949224417000720346363969592),(217,7121294485150974025840),(221,12618090910408166268998),(222,990912328639144093),(223,1409195),(224,584369360696313373854413324432),(225,1139516821147582614),(226,2332702436106670082195404007612430),(227,9187491977931131117702),(228,711647909250457630),(229,11946680366),(230,1089973376284696720),(232,16308986010),(238,38689980082640883326205978),(239,1139535513248047272),(254,12886352016),(255,136903694622889),(258,9298276039463032750258),(259,1378164161628233746),(264,61147023406922231373257586619848196130),(265,13208765037980051890274),(266,35063091988392191936053318),(269,13577348635934797389872),(271,869297542688546844),(273,1414163272303001626),(275,2596448046424401983006437336924216),(277,1414163272302936090),(289,9335174031210079535316),(290,11584825526706189451290),(291,1414163272303001642),(292,1414162721943142426),(294,87971601719431),(295,12765628834200420605963),(296,1026923530921762951),(303,16242155731),(304,32340979549718945017839630),(307,7121285473553739816990),(308,14631510227),(321,1135041810500378803),(324,103372086810108639601950742),(325,264946673646399610962649014289),(335,1486237360156401674),(338,12550815898),(342,106114483200145),(350,1139543761330069661),(356,86869405261854),(361,83570400698457),(364,16711819465),(365,936859786657513607),(368,120406858768467),(371,9187505493132019638466),(372,1139544311488749772),(373,8117553796211801309340),(375,14631403723),(376,37783396492988639789695036),(377,56220880485848258837864475),(383,15638143144),(384,9335173999870910816423),(385,1026940026280878283),(390,2535600816706752625042968336105510),(391,974960),(394,1013422079767216174),(396,8117553791813754798236),(399,130304007536784),(402,8412701696994047139994),(406,1026937277300359313),(407,240187873930756292923244126234),(410,8412728724089973784721),(414,156546505898354161178027518096747805097990),(415,133605831155925),(418,10469957660),(419,38689980082640332966412314),(420,75264044972703261656326239),(421,8043649714780571410522),(422,12953551026),(423,16242082003),(427,9335169527058145902769),(428,1139544860908757171),(430,75264044972703261656227935),(431,68917073748282960992862402),(432,16712106151),(433,139104933011623),(434,1121530462668038296),(435,2535600816706752625042970483589167),(436,133603280773290),(437,1135041811104358579),(438,684626314707804176),(442,66800641758581733673123996),(446,104576695600647841765384221),(448,103366643826860),(454,1135040155125456982),(457,2596457949944827000563971568140338),(459,1013412731167154318),(462,4192714342501109069518553659715096171256545346),(463,133053390684328),(468,87421510402183),(473,1135044011536842919),(477,87971601760401),(481,7121199909009043366022),(485,564568668035172474570910457991),(493,1135041812513890484),(494,1135044011537268916),(496,1135044011536834727),(499,11585037196439035723823),(500,40379195037831944804481880463262474271),(501,298108623464231746716937703385005908287513),(502,108203214805083494590242854),(510,106115422855322),(516,75264044999732556069077149),(519,15790989454375851376702),(521,9298172442926029996188),(531,104575551798932480008347677),(536,15975150616248928559146),(544,316948317316762585062955171887),(546,11342651527),(547,227),(549,136355885326525),(550,13872528070710259392600),(552,15680308985535077875760),(553,86745039725285669549088794),(554,16711983320),(557,1089992070801334426),(558,20771479611374824904953459660200058906),(564,316947410622438425180156444710),(567,1139531665762648237),(568,13909421561056567590972),(570,123709823656081),(572,16644907176),(573,15638003880),(584,810742502202212376),(585,106115020095645),(587,15906472108),(602,134704335896755),(605,134156727763131),(611,1089973376486088873),(615,136905506881749),(616,62481261175213735669985597362130321492),(617,343045005071643557180116680798896698933295),(622,139104530219189),(627,2332717292293872877564855278870554),(628,16443654355),(636,139104597278893),(637,8356830649921149799590268708257872),(639,98967590600810),(640,106114684543121),(642,981870488190181403),(649,86441553689108172293513230),(667,1909596618668884030),(675,14647012050793696149510),(676,12483018798),(677,14942159955973048975366),(679,1013397337400262751),(680,8412728729038447247554),(681,12886204567),(682,13356040359),(683,3547451),(684,1572959),(685,133053390684326),(687,11946606631),(689,12953542837),(690,104877672438231267207782414),(692,8929093428670167851168),(693,3547421),(694,8929093428670167777424),(698,3514655),(699,460552384594280150634584227887),(700,14499591230488700059682),(702,14794739135668052885538),(703,1945625415687847998),(704,37783101309053563100954672),(705,139104933011672),(707,1089970077414260850),(711,3481903),(713,3547439),(715,1801471740275482642),(718,139104933011633),(719,14630969439),(722,309519165923766777377276010522),(725,1097830),(726,14630510679),(727,15906513073),(728,14942313105852063088706),(729,16241442930),(730,1097840),(733,3772884751700504971014242409242640),(739,19276138641317083673341247239772938254),(740,3383639),(741,2341857302976765104214186011693657286345203734),(743,12765709898993713274909),(744,3514711),(747,2842911),(750,3514715),(753,16644096120),(758,134156727894203),(759,1097834),(761,5030498134090282404323441779294255),(762,139104933011624),(764,8412589094907258699944),(765,3449191),(766,3481959),(767,13392912720395093475376),(768,91819892490375),(769,292188912363356153665662107722),(770,264948790558054204299589271594),(775,3481969),(776,86441664356061815668711446),(777,1094498968963555482),(780,138555109933185),(786,9298280542512233480392),(790,8620303888645783627377463232553007),(791,123709286916288),(794,299607786669183913019509448718),(796,702619819945746459),(802,133605831123122),(803,123705863905343),(805,1891582220159402046),(806,8412701700842472407194),(807,1008905284121591904),(808,10671546414),(812,10671546454),(816,123705863839807),(821,1139544861244612796),(849,8301904115868982517904),(854,8302012226449093894172),(866,11622025295916583190588),(884,1097774),(886,12483346490),(888,1026944424327389378),(891,15906472113),(893,869297544030929050),(895,15033483360),(897,1121529362955043005),(899,1026919683100868776),(901,10738720903),(903,114852675792886373922201660),(904,19109498356585841313412304174930141201),(905,106114147680400),(907,138549069316159),(909,1135006073687965820),(917,16308986033),(932,837768498281513018),(959,139101174456496),(961,10588710347877613125646),(966,2810190645167432801845787698094173507511640089),(984,981883686357368922),(1006,931007080798168448107478188060),(1013,1135044011536900264),(1025,1008885488952279089),(1027,12886081585),(1029,1612353544764842019),(1031,13208413754460270772294),(1033,91276186993368266130579473),(1034,3383655),(1036,3449209),(1037,3088753),(1038,3383599),(1039,2089335797133173826439968242941962),(1040,13872496542763753201752),(1043,1860057022767808574),(1044,37783396492988639521259576),(1045,319511),(1047,3383611),(1051,3547423),(1052,16308986006),(1055,1927611017178366014),(1059,76171477310752275358351477),(1061,111829918476951087208980530),(1062,2031735),(1064,837748699420827695),(1066,13020586118),(1069,1013416029701980302),(1071,995401079087431770),(1072,68917073743779359821660314),(1073,864795040625934364),(1075,1097814),(1076,16912531580),(1077,837756402310529047),(1078,3514721),(1079,136904298733721),(1081,14631026783),(1082,75263601827462591728287792),(1083,3416379),(1084,2580767),(1085,14630830170),(1087,1572998),(1089,9298028310144358809756),(1090,1135041812513841332),(1091,8412728727938734244000),(1092,9335079445721628819616),(1094,9335079445720152416409),(1095,9335079445721964413122),(1096,1139531664957218976),(1097,120960977576090),(1098,139102919434394),(1099,76472970819353232557736090),(1100,1008911880251637793),(1101,837756402579406875),(1102,13577366650333239574576),(1103,871548477895258300936769241117),(1104,1008885483583037465),(1105,1876088),(1106,138549069316191),(1108,86441406115155582617075737),(1109,14765744323),(1110,16980418780),(1111,3449175),(1112,106114214789265),(1113,13087522911),(1115,2892119),(1116,3416445),(1117,1121529912374952103),(1118,136354475204704),(1119,8301872590671188033594),(1120,98967590600790),(1121,15385116046009188368434),(1122,1089957978155278366),(1123,106115422896301),(1125,98967590600806),(1127,16308936872),(1128,842260551895662682),(1129,16241918071),(1130,316948316837003117360555835430),(1132,3416411),(1133,136352327802993),(1134,1589382),(1135,16644833409),(1136,10603978798),(1137,123709823385681),(1138,15369224287),(1139,12685058214),(1141,12483543103),(1142,1116991675178483831),(1143,1089976669047545939),(1144,12886196287),(1145,136350046027871),(1146,1008869545362612320),(1147,8265123215508995563547),(1148,9298276039463033012434),(1149,232747236229651964539936358414),(1150,11275657350),(1151,16241320039),(1152,837756402579324955),(1153,316948316837003108563388907534),(1154,139101174407328),(1155,2040037),(1157,1135030266030686301),(1158,3383659),(1159,9150422813659485626426),(1160,1562819447361355838),(1161,3449203),(1162,554663333188281714081323483280),(1163,2454456317570733495200563322945562),(1164,316950433269051380226706604074),(1165,20106926480521241346459497879342301232),(1167,5829819678077307150351),(1168,810742502202261534),(1169,105565197271208),(1171,9298275992726473170974),(1172,3416435),(1176,1630414672786972770),(1178,139104933011688),(1179,76471679380617293550944424),(1180,14020628948305098670140),(1181,711637468185468958),(1184,136351925076011),(1185,87971601760391),(1187,16309239995),(1188,139104060407925),(1189,1117027414004408500),(1191,3481963),(1192,3416427),(1193,1013397337601654926),(1194,139102986403949),(1196,14698438810),(1197,1013416029702013078),(1198,10671480878),(1199,1099011914909565140),(1200,14020088508102268911676),(1201,12886204559),(1203,133605831098555),(1204,1026942225639629000),(1205,114362766647431),(1206,123709823844555),(1207,9187505493132019597506),(1208,4908660071494326681020415236096042),(1209,864793390217551915),(1210,105563787837590),(1211,1117016416404635800),(1212,123709823721632),(1213,98967590600750),(1216,8412728726838417309849),(1217,1013430876196315281),(1218,316948316947827721182896439328),(1219,316948316837138248991225921562),(1220,38689980082640883326271514),(1221,13356005721448725102666),(1222,5756068777307792465944),(1223,86441553801714655652192281),(1225,11879637126),(1227,1873567821649920062),(1228,2596457949944125929702580897972253),(1229,626472924476854024459007885506),(1232,15200693646216236204092),(1234,129666223386726824151810070),(1236,123153960378464),(1237,9335169527061367455961),(1238,139104597278924),(1240,1139540462862344379),(1242,9150566931049000927325),(1243,1458344),(1244,864776896871931935),(1245,133602676555839),(1246,9298248963432396005392),(1247,76473745596115677668245698),(1248,864774697849135191),(1249,10603716655),(1250,109412398870107956040917039),(1252,103367622207080622914215958),(1253,136905573966035),(1254,37783212016548400826384464),(1255,1139547611231781084),(1256,316948316837003108563388940310),(1258,869298093786661009),(1259,1139547611231781052),(1260,648580475258544174),(1261,36574286196931022201487422),(1262,15237587128864620601406),(1265,9187577552375861838018),(1266,1139544312227045589),(1267,11946827945),(1268,123709354016928),(1269,76473561164708137047490754),(1270,139104932790485),(1271,97867877499015),(1272,7121294485151041167390),(1278,12953550897),(1281,1116976279464910935),(1284,136354475475033),(1287,1450155),(1291,1089992070801293514),(1292,68010047283617017535135834),(1294,139104932921525),(1297,316948317648898574874971881534),(1299,123709353361454),(1301,916148774912970704318062018590),(1302,106115422748829),(1303,106115422879917),(1305,68917073739262014017216666),(1306,1013416029702013070),(1308,106115020071065),(1310,16711876725),(1311,14020088512500852293692),(1312,134706416271510),(1313,810742502202335366),(1314,111834825765744304433414226),(1317,133055672705229),(1318,7121168378859754864656),(1319,8412584595155989176465),(1320,1359923),(1321,111611974221965),(1322,1135043453861634153),(1324,911199133549191299052908453996),(1326,616563056637863156260525400258),(1327,9298276038908713017374),(1328,711616023278788623),(1329,76171514217785309808754888),(1330,16712007769),(1332,810746350761476216),(1333,11141324935),(1335,136905574064281),(1336,837755298369495067),(1337,123709554950289),(1338,869298643206905942),(1339,133056008249549),(1340,111829992263927382047080498),(1341,16644980855),(1343,114362498007115),(1345,1135009369000632363),(1346,139098959519830),(1355,9298280528218313679027),(1357,1982583),(1359,98967590600816),(1360,1139547611231699162),(1361,864776896872423515),(1362,1026919682966642856),(1364,16912490593),(1365,102262097961003),(1366,12148154512),(1372,864774697848676383),(1377,2596440611528729586949022229438486),(1379,711654513232846881),(1386,47522984132123525248589631659452874767),(1389,106114214764689),(1390,1135044007845830825),(1391,708177870553942005196874301471),(1392,133603213426840),(1394,711652313672720417),(1397,133053592060070),(1399,8929093430318629888114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428682 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b240e481b701f9 0x2cc04dc9c30dba 0x2ce15484b68163 0x10cc07b825d0161) (w 0x23457080970b06 0x21bc0af8157024e 0x23601a814b001e 0xb2436840979536)) (q (w 0x7cc13182608163 0x1d2c48080ef80a2 0x3ba07ec7ed0cda 0x1eac331874114e2) (w 0xc3c1a280fd09ea 0x7cc33740ef8122 0x3ba07ec1b71556 0x57c0ab80b115c2))) (q (q (w 0x21bc0a58097011a 0xc6a046c00f006a 0x8c00f896f060e 0xd8c11a80ad000e) (w 0x148c2c1886f120e 0x160c26a84370866 0xd40a58097011a 0x134413400f801e)) (q (w 0x86c3048815121a 0x250c37f40358916 0x18a42e48289012a 0x7c37f404d9042) (w 0xf4075804c811b 0x2822026c7c70f96 0x1d1400989db005e 0x1f243e684c1009a)))) (q (q (q (w 0x3c3e187c70f96 0x93437f402f8012 0xbe0078009005e 0x16ac2f784430071) (w 0x254055887b1406 0x13611882350402 0x1fc204bc46d0069 0xf944f4831d0b02)) (q (w 0x1af43fb87b9057e 0x9744bb804d0f1e 0x13601e841303de 0x164162809900d9) (w 0xc7427d85c90376 0x4d415f839513d2 0x1fec3de8a550fda 0x20043ff86770d3e))) (q (q (w 0x1b043cb87190fc2 0x68c209804d0f2a 0x9bc0f781830332 0x29ec14b829b0e26) (w 0x3c0178977007a 0x11b401a87a2809b 0x198c3d087a503e6 0x1343d587a90f4e)) (q (w 0x27a41db403594f6 0x1a8c01a404d887e 0x5e201ac00f005e 0x10ec4bc83b70566) (w 0xa6c0e6871280db 0xd4058c00f0133 0x3ae1f282f0806b 0x3aa077c0131221))))) (q (q (q (q (w 0x1e6453a86af0026 0x9743d587a90e82 0x48406180c481d7 0x1341f2807105e2) (w 0x1c6c07987b11182 0x9ac20981a10b0e 0xa5c14d825d04de 0x3c01e88b1030a)) (q (w 0xa6a01ec02f006a 0x29c07f895300de 0x1c6307821a80df 0x1d4c1a080ef084d) (w 0x132077c7bb136a 0x16aa026c4130666 0x280c260801313b6 0x178c2da88690dda))) (q (q (w 0xf412685b310ce 0x3c017803500de 0xd60078296805f 0xf635f80ef1001) (w 0x1be055801f10b5 0x1a3c04e89a5081d 0x1e6c3e486d51412 0x2952077c9c30f96)) (q (w 0x19a07fc1ad1052 0x19d434e86e3025e 0x1b9456f87bc80cf 0x47e04e89c88207) (w 0x1b4c332812f0d19 0x1b844c786bc8243 0x195209bc69b0f4e 0x1a8433c8143825e)))) (q (q (q (w 0x48409b82f107ca 0x15d408180670082 0x40e4e18a7b107e 0x1244460898f0215) (w 0x40c45889210f62 0x974136826f04d6 0x3c41f80350aea 0x48601789c314f6)) (q (w 0x1f243e6890b05e1 0x424289416b8f96 0x19dc3de86c100a2 0x4264e18a3f0dca) (w 0xcac3bb83e50d59 0xe2c08483a70de2 0x265c46c883f0aea 0x209c31b864b115e))) (q (q (w 0x4ac28941099386 0x1ef4360816d80a2 0x5ce4e186e50cee 0x4243cc83e50d5d) (w 0x5cc17883d9087a 0x4264e1883f0aea 0x19cc3dc816d0d79 0x1b8a0b6c9c30dc2)) (q (w 0x1ea435f87bb06fa 0x3040b9816d0212 0x265c46c87130306 0x5ac53d883f0aea) (w 0x48414b825d04de 0x2401789c3001e 0x1c6c1be88c08213 0x87c13387b10b0e)))))) (q (q (q (q (q (w 0x265c46c81091162 0x9ac13689c314f6 0x3c0178121052e 0x48618e82108213) (w 0x42408182790ad9 0xd412e802f001e 0xd2c08f84908207 0x22bc026827913e2)) (q (w 0x7dc14d404d8c96 0x9f4079404d809a 0x3ac026803d04f2 0x2bbc09b404d9386) (w 0x40c458804d0f72 0x3c41f8575006a 0x3bc08489c314f6 0x65a026c009005e))) (q (q (w 0x262432782030332 0x36c51c851707c6 0x5ac3a284c105e2 0x1f3436a87c70f5a) (w 0x1f2c37e879b0f92 0x209c31b86290ef2 0x42405840ef94f6 0x10ec4c186ac8163)) (q (w 0x40e17883d907ca 0x1b0407a83d9084d 0xd0408187970eaa 0xbc41ec80f48207) (w 0x62408187bd0eee 0x10f2081c25d050e 0x1c043be82030242 0x5344c483d907c6)))) (q (q (q (w 0x1c6c0c580db05e2 0x28e44f8834b0e92 0x209c30481030366 0x9744e1899711b2) (w 0x1e4c0a6803c8207 0x22c407581030fbe 0x3bc0f78a7b0162 0xa5c12e829b03aa)) (q (w 0x270c084804d001e 0x1fc201ec009005e 0x1ee406d81dd036e 0x97401e86e10ea2) (w 0xbc084800f052e 0x3428b403d94f6 0x18dc14b825d009b 0x1f343e384c1104e))) (q (q (w 0x3c00487cb0f92 0x2c601789c314f6 0x1b02075c98d0cf5 0x1aea077c6e50252) (w 0x4cc23686df0252 0x18dc21d838b09fa 0xbc441383d90c52 0x10407580ef0982)) (q (w 0x19c01a825d04de 0xbc4e18a7b001e 0xe541f540678162 0x1c6c460812905e2) (w 0x9ac08584911242 0xa5c12e826d04de 0x3ca081c8b114f6 0xa5c084c26d04d6))))) (q (q (q (q (w 0x3c03388b10206 0x19e01e802f1386 0x18d41fc833b0379 0x19cc09780510082) (w 0x1ff43d3869b1386 0x9ac2c340418dc2 0x104458829704da 0xf4017800f00ce)) (q (w 0xc0c50b40418162 0xbc43c94067887a 0x19c1ec835f0f2e 0x60c06083ad074e) (w 0x3d424587d48207 0xbc431b83d90a2e 0x1c6c423818b104e 0x40c38980f3153e))) (q (q (w 0x9ac136825d14f6 0xd7c033411f852e 0x3041d683a700cf 0x47c3ed878f0b0e) (w 0x10414b826d04d6 0xbc4e1800f0162 0x276c3e14041807a 0x1f343e38a090982)) (q (w 0x2c64e180090f96 0x26600780410131 0x270c17883d908e9 0x3bc308411f84ba) (w 0x1c6c04e82790d82 0x1b943d5869f0eaa 0x20fc2ba81d5023e 0x29ec14b829b1386)))) (q (q (q (w 0x22c401780410162 0x1842058c00f0132 0x9e407940ef8252 0x27407786bf055a) (w 0x1a743a986e3052e 0x26445880b10f52 0x29ec41f8575001e 0x2c601789c30082)) (q (w 0x10f418e80f109f5 0x27407786bd07f2 0x1b843a887f7072a 0x1f2434d87a70ffa) (w 0xf400780090162 0x29ec41f8575104e 0x2c601789c30082 0x1f343e384c10099))) (q (q (w 0x270c41386370012 0x7ea026c29704ba 0xa6c0ea825d0206 0x122c27f40ef852e) (w 0xf42081c1d502ce 0x3d418182a901ce 0xe9c081818904f2 0x145c1ec843d0876)) (q (w 0x97431b84c1147e 0xcd44c0843e8207 0x3d607a83f307ea 0x22c408187e30f2e) (w 0x209c01e804d01de 0xbc4e1804114f6 0x3c058829b052e 0x1e4c07a80ee8083))))))) (q (q (q (q (q (q (w 0x2402087cb0fbe 0xf401789c3001e 0x3d404c402f8162 0xbc3ed87c90f1e) (w 0xf400780090162 0x3ac0948142805f 0x62c53485f8807b 0x241c27b826b15ba)) (q (w 0x6ac1ee404183aa 0x141e1404d8302 0x26da04cc2870ab6 0x241c38980990442) (w 0x13414b804103aa 0xbe017800f0536 0xa6c00484c70c9d 0x148447184a28133))) (q (q (w 0x9c42b440b18912 0x3c0178905052e 0xfdc4d5843a81df 0x7740db84fe81eb) (w 0x2c407a87b101a2 0x42c00988270c12 0x2640778749153e 0x9c413f828103de)) (q (w 0x241414b829b04ba 0x26653d800f005e 0x2c621d894b0a4d 0x9fc2ad81a302dd) (w 0x241c14b829b04e2 0x3c01789050132 0x1f142208744805f 0x1bc1ec806c8133)))) (q (q (q (w 0x209c45c88eb12c2 0x122c10d86090c16 0x1b612e87550e9a 0x182431483950059) (w 0x1fd438487850d2e 0x1b40098441104e 0x7bc06a857708da 0x3c45885bb0be6)) (q (w 0x68c11882010132 0xd412e802f0e56 0x11043f7402d8012 0xef406e406d8e9e) (w 0x1d341c3896106a6 0x11042f7406f8e82 0x44c541803b00de 0x22bc2c7857503d2))) (q (q (w 0x14dc41f80510c6e 0x270c04d88270c96 0x30435184450716 0x16ec04c806d005a) (w 0x8d40768201012a 0x22c40d182870462 0x129c00780090302 0x1cac0ea81ef04ba)) (q (w 0x1d22016c02f006a 0xd439581d5119e 0x4c269403b805e 0x1cac016800f0076) (w 0x2134017803503aa 0xee06885a4805b 0xb6007802d0535 0x1b63d183950d2d))))) (q (q (q (q (w 0x257a037c8bd0131 0xafc4bc83f70896 0x2664448977067e 0x26e288873f117e) (w 0x11043c3888d0131 0x9c412e84470136 0x8c4100806f0306 0x9c4017829b0346)) (q (w 0x3c016829704ba 0x24da037c84d0012 0x9c41b48299039e 0x21843d84099920a) (w 0x30c06884590896 0x6dc10081dd0972 0x62c27f810b0882 0x77c3a4864f11da))) (q (q (w 0xd412e827f0502 0x2414004806f0132 0x3e017802d001e 0x1cba016c3f70879) (w 0x122c11882011236 0x439b87310982 0x1ce40d187350e66 0x3c01b402f83de)) (q (w 0x6345288392806b 0xc34260848b0886 0x1cdc39887390e5e 0x29ec39a87330002) (w 0x3c017829504ba 0x86c40d8820805f 0x266238882080df 0x246204dc0cb0189)))) (q (q (q (w 0x1e8c3d0848b0886 0xe343d587a70f4a 0x1a9404d8726818b 0x1ba04dc7350e72) (w 0x1c206ac48b0982 0x208414a863103de 0x1a04260848b072a 0x1cc439c87250e5e)) (q (w 0x1c639a87330e6e 0x3c2001c0030b2d 0x1a5206ec1ad01fe 0x1c2076c7a1072a) (w 0x1c601a815d001e 0x1d3c3a5839501a9 0x1a0c3a087550ea2 0x32445440d58e9a))) (q (q (w 0x122c1c686e50d3e 0x3be009821b13b6 0x3c63f682630265 0x276c07780d90fe9) (w 0x4c3ee80f10436 0x122c07087aa81b3 0x36403680ed0436 0x226c45486de81b3)) (q (w 0x15d406c87a50d32 0x20fc30486290c6e 0x35606a8013104e 0x232a06cc0131585) (w 0x145c31e88191042 0x2a7c248848b072a 0x13fc46088470e36 0x38612e826b04da)))))) (q (q (q (q (q (w 0x122c48784c10131 0x1d543a8874f0e96 0x297a04cc74d0e82 0x15e42cd823d00aa) (w 0xe344de821d03ea 0x276c22687dd033e 0x15d4413862901ba 0x17ec236880b107e)) (q (w 0x37653d80130c96 0x1844221837b101d 0xe5433c867b0d36 0xe3438787aa81db) (w 0x18dc06e806d01da 0x15d432585fb104e 0x1b653d8013107e 0x1a6436f80550d75))) (q (q (w 0x4cc03687a501bb 0x209c41f86370aea 0x38406a80990026 0x1d4a036c25d14f6) (w 0x1b8c04e810901b2 0x1b43d486bf0d3a 0x9b44bd406d94f6 0x1b204cc54904d6)) (q (w 0x55c0ae814b02be 0x49c0178071006a 0xa5c12e8a3e805f 0x20841ec862b1172) (w 0xc54260839512f2 0x1ce4392872f0d02 0x3c39a87330e6e 0x1b6017803512ee)))) (q (q (q (w 0xeb436380670135 0x26445880c10d46 0x1c8c3968737144e 0x97401a800f0002) (w 0x1b4392802f052e 0x15240178a2d001e 0x52c570402f801e 0x401b80bb0c8e)) (q (w 0x1e9406e874e806b 0x3c01a854880cf 0x4a4359402f805e 0x1b6c2368052806b) (w 0x812029c6df0dc6 0x1b610684470ac6 0x1c613180c90445 0x1a8436983e50075))) (q (q (w 0xee36f86c90dba 0x21a019c033005d 0xda422381bf017e 0xbe01782710066) (w 0x26da019c11d0535 0x4d432b408793ce 0xf601e80eb0d42 0x3e017800f0a91)) (q (w 0x1ba017c06b0a4d 0x1ae25f85290912 0x1be20582810161 0x14a204cc27f13a9) (w 0xa0421e82990b5e 0x564056409b8816 0x3c43f40b1828e 0x2fe55c86ca8177))))) (q (q (q (q (w 0x1d72060c9b90d95 0xd0453c40d59546 0x376112835881b3 0x1562070c3430679) (w 0x39c00388e50692 0xf34378896a81d7 0x1c25e82370c8a 0x12e422c8027088e)) (q (w 0x17c2a740ed888e 0x3ac077c0270156 0x8c378831a81d7 0x3b432283cd003a) (w 0x2394003820d12ce 0x3ac0728027088e 0x9c05c808081db 0x221c013408191ca))) (q (q (w 0x8c4129829481e3 0x158c3f583b3009a 0x29dc4b780810ab2 0x3ac07288e501da) (w 0x1d6a075c027000e 0x9c2cf805f10b6 0x3ac076c5ad10e6 0x3d605583a881d7)) (q (w 0x10843d140ff81d6 0xbb44b741038dba 0x9c52e83d48213 0x1e942d286ae8217) (w 0x4762108a710e82 0xa7c10b82f901f1 0x17041f38485040e 0x15ac2ab890d0b32)))) (q (q (q (w 0x190c31b854b0a8e 0x122c4b080cd019e 0x1b7c13185a5036e 0x1b3436186a10d92) (w 0x25bc0788127023a 0xfdc1fa83f9114a 0x184c378810b07b2 0x9c0058007094e)) (q (w 0x35a066c8e50772 0xf52067c02706ba 0x33c2ac40d792da 0x33453b896f0102) (w 0x3ac00384470206 0x3fc01388e111ca 0x271424585fe819b 0x5ec2ac40cf8a5a))) (q (q (w 0x35e06b802681f3 0x143415f84770fd5 0x25bc04080d707e6 0x3e447281d114ee) (w 0x3ac0138007019a 0x21cc02f80688103 0x1a604085ad01d6 0x3c421e833f0de1)) (q (w 0x33c4524081804e 0x98c2188614819b 0x6dc29688a500a6 0x206401740538392) (w 0x79c002858d04fe 0x1629a818d032a 0x4c2017c06b0a4d 0xbc148827f035e)))))))) (q (q (q (q (q (q (q (w 0xafc16e82df000a 0x2e426e889501ae 0x19ec0e4839500a6 0x2394003815d02be) (w 0x1b6c36f806911e6 0x40c47081b70842 0x3bc01384470c26 0x23e41e382da800b)) (q (w 0x3c404083f706be 0x1a8430986f1000a 0x2394034800701ce 0x1b240138559088e) (w 0x202002c0ef0842 0x14e01383f902ae 0x182405c89550435 0x117440e825d0f56))) (q (q (w 0x1440f9807d04c2 0x1b4406487a50206 0xf6408e88a480d7 0x198c0af8475150a) (w 0x1d0435786d100d6 0x111c02980050f42 0x1a447988e5000e 0x9c2ac810311c2)) (q (w 0x116c06b400581de 0x98c1b3406b8172 0x39c350806b114a 0x1f637086c90206) (w 0x11d403781c90199 0x1f41fc81570926 0x1b6c370846d0886 0x1a447986c90dbe)))) (q (q (q (w 0x1be07780270206 0x1ac45282630189 0x1d0429680e70d5e 0x55c249803280d7) (w 0x10843a081b700d6 0x238403488f300de 0x3bc01385590206 0x26a002c01f000a)) (q (w 0x27c013403382ae 0xdc41bc821480d7 0x122c316863109fa 0x231403588a5124e) (w 0x40c298852d0dc2 0x23cc36d846d11c2 0x2ba037c4210dbe 0x1a4003806d00a6))) (q (q (w 0x3bc013844711ca 0x8041a64027800a 0x974316861d1096 0xd9c245846d0886) (w 0xe343d087a70f4a 0x9c035806f114a 0x40c03488f311c2 0x3b42ac80ef000a)) (q (w 0x1445988dc800b 0xa9c084400581f2 0x14e531850a804f 0x1fea034c0a51285) (w 0x1fe2035c53f0a72 0xf02036c5390a76 0xc42eb800501b6 0x1a3c45086d48063))))) (q (q (q (q (w 0x4a4365406f95ca 0x1da203ec6a90d0a 0x24ec36f40818a76 0x27e0ab84088137) (w 0x2002052c1ff0535 0x343e3406b80d6 0xcdc0ad843e801b 0x2e646d8768815f)) (q (w 0x1da2062c0c10ebd 0x21e412440cd8a86 0x1fcc29f87ee819f 0x1eec29f87b681af) (w 0x1b8c29f86de81d7 0x3be2b285ce81db 0x1f32035c06d00d5 0x2043b7400d801a))) (q (q (w 0x2aa44d487cc80db 0xcdc0a4843e8103 0x3e6002898681e3 0x432047c56b011d) (w 0x1408840ff800a 0x42600283828207 0x10aa085c005085d 0x14087410d800a)) (q (w 0x4460028112821f 0xefa089c0050781 0x14214411d800a 0x4860028386823f) (w 0x240a098c0050789 0x1447d4133800a 0x4de0028984826b 0x209a0a1c0050c21)))) (q (q (q (w 0x142bf414d800a 0x59e002864a82bb 0x20fa0b5c005132d 0x1429b416f800a) (w 0x5de002834682e7 0x20bcc00513a1 0x143024001800a 0x616002846882f7)) (q (w 0x27720c4c0051445 0x144ed418b800a 0x65e0028440831f 0x23520d0c00512e1) (w 0x1404b41a9800a 0x34e00280d2812f 0x52004c0050011 0x141134015800a))) (q (q (w 0x19e0028066835b 0x227a02ac00500a9 0x144cc41af800a 0x176002805c8367) (w 0x2ea007c005001d 0x150c3fb4005800a 0x2ce15580b28177 0x29a20a0c1410d51)) (q (w 0x1c0c21c41cd8416 0x776530866283a3 0x1b7c3d2834101dd 0x14bc29d87b70d76) (w 0x77e138804081df 0x40a0f2c0c9021d 0x47a0f8c0510f06 0x15041c7816f10da)))))) (q (q (q (q (q (w 0x1ce039810483eb 0x5da082c50d001d 0x7cc4094177836e 0x142a0fdc1071386) (w 0x139c1c580bd0126 0x30c43f80190eb6 0x1aa411a8963024a 0x3941ea4093814e)) (q (w 0x2f61008038814f 0x49c09c824d0cbd 0x7fe02c875c8273 0xf7c3af83e50281) (w 0x80e2a988f08283 0x80c47880e512e9 0x8163ae80130e76 0x248a103c38f065d))) (q (q (w 0x9d4139825313de 0xe5404b876f005e 0x254c0a48685100e 0x14bc43f89631286) (w 0x1d9c38f82030a66 0x1da43b280130e76 0x23c4101897511e2 0x23c41018974805f)) (q (w 0x37c10386a8812f 0x250c09281270186 0x80c009873b00be 0x1d7c00288f1040a) (w 0xd0429784f7005e 0x24c4e04005840a 0x1aa409c802f89ce 0x25c061887f01be)))) (q (q (q (w 0x81447880130e76 0x49c017405f8ebe 0x21fc06f86a91286 0x23c4009873b0186) (w 0xbe3af82050406 0x17e002805f0ed9 0x262c25689490edd 0x176c2ec894f1226)) (q (w 0x14cc17283070262 0x4e64b582348127 0x8141a0832b0126 0x80c092887f0186) (w 0x1da402f88f10ece 0x227402e860a8127 0x142c3b784bf0282 0x10e418e86f113da))) (q (q (w 0x201c221809312de 0x1d643b187670ed2 0x8141a085330a5e 0x23c410181230292) (w 0x143b6805f0eca 0x1cea002c8f112c6 0x143b580131072 0xee44a340058406)) (q (w 0x176009873b040a 0x1d7c01789170ed9 0x30c00283d9040a 0x250c093805d0ed6) (w 0x23c404b887f0406 0x17e041831a805f 0x223c1ca80530ed9 0x17c16082cb0376))))) (q (q (q (q (w 0x10cc21a81450d0a 0x22bc4b18943005e 0x1dac1a081130bb2 0x25c061887f00ba) (w 0x80c102800507b2 0x1647887590ec6 0x1d6a017c43500bd 0xd0407c4005800a)) (q (w 0x36c065886280a7 0x20e295860280bb 0x18bc049c0cd0ebd 0x2e403689ed012f) (w 0x1d6c1a0885e81b7 0x3e6066806d0a22 0x12c24c82130635 0x17f44a781e90906))) (q (q (w 0x14ac310861d0b26 0x5ec1728a450a5e 0x1da43b2885f0886 0x1b4288852b0ece) (w 0x10e41ec80cd0362 0x3e429780010126 0x1daa066c0930872 0x111c40380cd0486)) (q (w 0x36c0498439080a 0x702066c06d0172 0x101c28581d10a3a 0x48e2c184390816) (w 0x9d4285851d008d 0x101c06681fd0246 0x2e404984390816 0x11dc286404780da)))) (q (q (q (w 0x248c0c18759111e 0x10e403680b9008e 0x1b405c80850126 0x974115404781b6) (w 0x36e4f6806c819b 0xfdc21c88ab0de1 0x1b422a80db0126 0x24a023c0b9008e)) (q (w 0x11c06dc0b90756 0xfdc456896e8247 0xa9c17680b90126 0x12e20a0c06d008e) (w 0x29c223828501ba 0x3dc07d849502c2 0xafc21e899b09aa 0x22ac45686f1142e))) (q (q (w 0xebc1fb83a507aa 0x48c02380b90126 0xafa053c14100da 0x2f206ec7630eb2) (w 0xd8411a8231012a 0x258c18d40bd8172 0x6ec04e82c10d96 0x12b430f85d100b2)) (q (w 0xd0422180bd097e 0x1d9c22382430ed6 0x25c1c5852b0eca 0x1d743ad83a500da) (w 0x24c1d78685014e 0x16204bc0b9008e 0x17f42e884651056 0x12b424c861d0c3e))))))) (q (q (q (q (q (q (w 0x1d9c1a084430106 0x1d6c3b4875d0eca 0xc1c1828523097e 0xe9412180dd0ed6) (w 0x14ac05c8093088e 0x48c023838b00da 0x11e04b82e5014e 0x30c06588950eb9)) (q (w 0x90c477408380da 0x25e3ad806d0eba 0xcec04b8027079d 0x111c2b888af0242) (w 0x1d6c041809d1152 0x37435486cb0d0a 0x56c05c83ab074a 0xe2c093814902aa))) (q (q (w 0x14bc2958439087a 0x24c03688ad008e 0x11c19980928107 0x1dac26a84ba812f) (w 0x2364089833b01f2 0x14bc3ad88a90ade 0x1d7405c83d900da 0x160c3b540a78d0a)) (q (w 0x27439d803101f2 0x1b2c065875b014e 0x2bc07881270d0a 0xabc15c80db0336) (w 0x2e406e86a90eba 0xfdc20284070816 0x1b404183d90126 0x43a018c097008e)))) (q (q (q (w 0x30c0bc404780a2 0x2ac11a406d87a6 0x12bc48981668107 0x25e461816a8127) (w 0x29e135826d1181 0x133a057c94f02e5 0x5344d040b9867e 0xa5a05ec48b0a76)) (q (w 0x57c14d81f9014e 0xf94047815c814f 0x9c43d5408f8a76 0x1e64034868b011e) (w 0x1abc433825d0332 0xa5c38980c301ca 0x13c0a58a35072e 0x1e74053866303ba))) (q (q (w 0x12c39287710dea 0xaec15b89be809f 0x137c378406987f6 0x237a047c4390a4e) (w 0x29e018806b0066 0x7ac0f680fd10a1 0x42c45b805881b7 0x10cc17140dd8722)) (q (w 0x1cca078c435111e 0x57c36f867100a2 0xebc00d40f78296 0x223c15f806b0622) (w 0x6e3ec878b05aa 0x29c03c80990091 0x25a44b782df00d6 0x19c400d831b060a))))) (q (q (q (q (w 0x1f643c5873300a2 0x27a421f843d0096 0x1aa00dc03101ee 0x1f643c5840b0812) (w 0xf2c2da4049887a 0x5aa07cc7d90f16 0x121a07dc031000a 0x32c35c40af815e)) (q (w 0x48e223895e8197 0xa6a0a0cab90ebd 0x1c2020c2970082 0x14ec0b7407190f2) (w 0x58629d87f6828b 0x9645078a2f037d 0x23e4b7808e82f7 0x1ca0ccc05101a5))) (q (q (w 0x1ce196836f00ea 0x1f0a03aca6f0159 0xa3400a813311fe 0x215200ac169006e) (w 0x11dc3bf86250566 0x143400e820d0356 0x18652780608337 0x66c0d8c707145e)) (q (w 0x66e483801d0412 0x241c00e82090361 0x186030877e8363 0xa5403a80810029) (w 0x10402683db024e 0x12c04a820900c2 0x740cd81b1120e 0xb7454b4015841a)))) (q (q (q (w 0x8341ee847b056e 0x5443f401d8412 0x1dec18b843e802b 0x110c01c838b0722) (w 0x8044ac887b0b56 0x215410685b3012a 0x1964096811b0232 0x110c049404b8bde)) (q (w 0x56025801480c3 0x1e2a025c86f0159 0x12c37f80090a86 0x12e42a86e910fe) (w 0x28d40a58253052d 0xe41c8877b10fe 0xf5a01cc8550402 0x110c01c877711a2))) (q (q (w 0x16cc04a85ab0bde 0x215415382a9041a 0x12c32c812d002a 0x5e44948a2a802b) (w 0xe6002803101f6 0x5ec14b8a4f1229 0xa6a025c2710efe 0x50436a4075949e)) (q (w 0x1bc03a80ad817e 0x23d43e1406f824e 0x293c4ec80dc80eb 0xdc3bf87270e66) (w 0x4661b58364817f 0x46e44289cb069d 0x1b9435083910365 0x2a6c0bc867b0da2)))))) (q (q (q (q (q (w 0x1bc4e180950102 0x30c0de80ab120e 0x834104811b07a6 0x50600a80a90232) (w 0x434507807f06d9 0xd9428f83750626 0x1441e983d707b2 0x5e4099886d0186)) (q (w 0x270c034834f02de 0x5940188a9b120e 0x50402586cb057a 0x254106890700de) (w 0x5c054801f000e 0x482034c0150156 0x59c457813705c2 0x596034875e8283))) (q (q (w 0x46408d808100d9 0x13cc0b2806f0096 0x1f0436a87c90f36 0x82410689c300d2) (w 0x5405480ab012a 0x241c025803680d3 0x1a400a80a90156 0x12c00280008097)) (q (w 0x3743ad404b80d2 0xc43b5875d0d0a 0x1d7402e86ca80d3 0x9dc03d816d0072) (w 0x11ec28885290356 0x142c2868625097e 0xc141838309076a 0xc6c17782b50576)))) (q (q (q (w 0x57441b8069063a 0x5c01880051536 0x12c054890700de 0x54055801f0046) (w 0xe6100820d012a 0x59c48980750965 0x1e6c3d683411536 0x12c10080390f92)) (q (w 0x40028031041a 0x23dc0294039800a 0x2a6c3e4879b0f5a 0x9bc0b480091216) (w 0x8343bf82950102 0xe2c494805680bb 0x14408181c50ade 0x1eb433383411536))) (q (q (w 0x1b543e4879b0d1e 0xb4c388867080af 0x1b7c34c87b70f4a 0x15c00480bb0a86) (w 0x804000805d149e 0x1bc106804b012a 0xe448380ab0152 0x2fc3924057802a)) (q (w 0x270c39486810e6a 0x241c03780570a5e 0x254106804b0072 0xe600a80a90156) (w 0x55c025c0e902f5 0xe405581df052e 0x13400e4057802a 0xc1c37b401d841a))))) (q (q (q (q (w 0xfdc026c529079e 0xd3c0ef8057003a 0x14bc05589c3144e 0x15e00a820d0072) (w 0x278c352838b0b95 0xa0c129826f0a16 0x15c3bf82950e2e 0x289c39a8725069e)) (q (w 0x83429789c3007e 0xe448380ab012a 0x199202bc015000e 0x144027816d00b2) (w 0x4cc41b88af0a0a 0x40ae816702f2 0x14ec00d80ee809f 0x1e3434f401b82c2))) (q (q (w 0x13c00d87ff0f56 0x17440a2401b8002 0x1b4c36f86e500b2 0x10dc00d86e10da2) (w 0x2a6c0af81270716 0xf9404d89cc8037 0x1b4c36f86e50d42 0x2f40658178809f)) (q (w 0x3dc2e3405d8a76 0x1743fb87a50d76 0x2f43da405d824e 0x171a02ec05d0f6e) (w 0x1ef433b86c100a2 0x13c02e87ff0f56 0x142c0e884bf063a 0x9bc12e80010036)))) (q (q (q (w 0x6e54d815f024e 0x11dc00d855107a5 0xf7408d825308d6 0x1dfc14a829b14d2) (w 0x25410084f7145e 0x241c02b80a90156 0x5401c8209000e 0x13e00e801b841a)) (q (w 0x19ac1fb84e90099 0x77c1068039009e 0xa5c0ab804b0036 0x54055801b03be) (w 0x122c3b3401b8072 0x1824469814c8097 0x12c250404d8062 0x29fc242404f8062))) (q (q (w 0x4cc00081e30ece 0xc400280fb12a2 0x102403e4057863a 0x127c18e8057024e) (w 0x13c469804b0062 0x12e002804d120e 0x1dba026c01b0ed1 0x1c04a804d0096)) (q (w 0x6c01180a9003e 0xf7423580150156 0x1b2c1048039041a 0x12e00a80ab0036) (w 0x13637882e713d9 0x13e1fb840705dd 0x15e3b581ff0eb5 0xe2c0138167115e))))))))) (q (q (q (q (q (q (q (q (w 0x13418d804f0872 0x13601889071536 0x13e203827508dd 0x254106804d0095) (w 0xe4011801f000e 0x5600a801b000a 0x6e018800502dd 0x1b543e188ff02f1)) (q (w 0x8341f082348073 0x274081404b802a 0x17627a879a809b 0x1e6a034c1970f89) (w 0x1a43a2406d813a 0xccc20440698012 0xebc286406f82aa 0x394032852880fb))) (q (q (w 0x4940ec8993004a 0x137c4ae81c3046a 0xa5404380a3002a 0x14bc0078271016a) (w 0x108c00280130e3a 0x94c4f7897a80cb 0x4c38e827304ea 0xc54165805e816b)) (q (w 0xe040e9804f0a52 0x1bc4009871d04aa 0x1cb4391852f144e 0x4c417281388177) (w 0x804259861f0bba 0x2d439884430176 0x257437487250682 0x30c07287270ca2)))) (q (q (q (w 0x289c37887350a66 0x1cbc39687230a5e 0x49205ac0130e3a 0x2d405dc95d0ca2) (w 0x72a032c0650e52 0x4c38e8065041a 0x12cc221873080cb 0x176448982330402)) (q (w 0x14cc39283410226 0x1cbc39a873907ca 0x194406f86a5128e 0x1c7406180e50e4e) (w 0x19405d803f0026 0x94c3764065807e 0x4c08b801f052e 0xf642ee8112816b))) (q (q (w 0x76425985290c3e 0xf8403a879b0682 0x9443d682950f92 0x1bfc0728253041a) (w 0x80405a885b0e8a 0x14cc0098233046a 0x14bc00784f71146 0x77c37640b58186)) (q (w 0x2ac08a82970536 0x14bc0078013016a 0xa5c1388040816b 0x1040a586fe8083) (w 0x3c00980ab0dda 0x256c04640138a5e 0x2405a8013024a 0xfc03280050a5e))))) (q (q (q (q (w 0x4c14686e88027 0x54007403f8042 0x8c2032c0050a5e 0x41c4758065007e) (w 0x14bc007403f8026 0xb6419c4065800a 0x26c400f805f0616 0x293c0ec89930aaa)) (q (w 0x1dfc0e183fd0346 0x8cc11a872d006e 0x26c400f802e806f 0x1bec3f589930aaa) (w 0xbe517817f0082 0x5fc517831f154a 0x2340e1804a811b 0x26ec10480370cc2))) (q (q (w 0x19402082350466 0x1401f828d0e5a 0x41c4758013020e 0xd8c01c40138026) (w 0xa1c3a286b30192 0x2b6c280815f149a 0xa6c093817f00c6 0x6dc02e81a8806f)) (q (w 0x1d143e388030f8a 0x71a01fc0010f86 0xdc01f80658296 0x26dc14d81a7020a) (w 0x3c0be834d1326 0x63404a80010012 0x290a01bc22d0042 0xfe458829b03aa)))) (q (q (q (w 0x7dc14b81cd15d5 0x13dc280814703f2 0x7540e6408d8462 0x22c414b829b15d6) (w 0x1f1205ac23109ee 0x2ee3a2825d07ce 0x7e40fb81cd0071 0x15bc43b80bb052a)) (q (w 0x1d1435980c90286 0x49c0af8153149a 0x13dc031808d016a 0x8c410080950012) (w 0x13540514039801e 0x190c49c8a58811b 0x3413184310c2a 0x1b5409f86b30f9a))) (q (q (w 0x1f1c3e281b703e2 0x49c00487450cce 0x21d205ac29503de 0x1a8417582630866) (w 0xee36f803b0136 0x7c2038c0710285 0x1c432a86b9036e 0x114201dc1270076)) (q (w 0x4cc09a857308be 0x1b2424580510206 0x1d3c3a5874d0cba 0x1b9204dc1270076) (w 0x2fe541867703e2 0x10cc13480e71125 0xaa425a850b13c6 0x25400789070136)))))) (q (q (q (q (q (w 0x2fc0a581570402 0x23405a814b0137 0xa540f78aad0ab6 0xe40078231012a) (w 0x2d60938001006e 0xbcc07e80cf01fd 0x25404d81c910a2 0x52c0ab81270402)) (q (w 0x10cc01383188137 0x111c04d85831542 0x3c48381570296 0x1a4021879a8137) (w 0x2d412e8aeb0136 0xe411882010012 0x1b12021c001006e 0x2405d87cd001a))) (q (q (w 0x3612e82310402 0x145c187848b0121 0x20bc43b863702d6 0x1e2c24587868137) (w 0x145c1ec843d05ce 0xc7420440b58a32 0x2441f3889d0e7e 0x18fc0a6860f061e)) (q (w 0x24604d80b50c6e 0x1fb43d584f5032d 0x3404887550fea 0x142449a84bf050e) (w 0x239c0ea81ef0356 0x1c4c052825d15d6 0xe402182970536 0x241c01b82310402)))) (q (q (q (w 0x772006c001001e 0x14432a865300aa 0x168c2c7857503da 0x214407e82470b42) (w 0x247c06d40378392 0x18e436e403983ce 0x162c43b83e70446 0x21ac09a40438072)) (q (w 0x24632e86c900a2 0x55c0a580370086 0x29a201bc12702be 0xa6c0d1809b83aa) (w 0x63427b825d006e 0x14402640378402 0x1a8432a86790d5e 0x1b9402a87aa809b))) (q (q (w 0x13402182630d3e 0x24401c85910aea 0x49c0af81570296 0x21bc14a829703de) (w 0xe411080368073 0x80411a818d0002 0x34007886f0466 0x198c0f98042806f)) (q (w 0x2b540f640398f4a 0x16842d1858f0aea 0x72407e82f3048a 0xe601e80390086) (w 0xa540d1808d073d 0x4080803904ba 0x21bc1198201031a 0xdc019800d046a))))) (q (q (q (q (w 0x24145344033801e 0xe60af88b10132 0xf614d81a30e25 0x52c01988510121) (w 0xdc01c803d024e 0x634119800109ee 0x34007886f046a 0x91c13187cc8067)) (q (w 0x162c47f887706c6 0x6340db81e70352 0x4fc35987c50f86 0x80411a803d1006) (w 0x1d14007800d0466 0x400480330f8e 0xdc0a383ba806f 0x88404d4037801a))) (q (q (w 0x13dc14b829b1162 0x68c0fb8a688073 0x1f3403680708087 0x8cc1008a6904fe) (w 0x1363a286d50d66 0x1f0c49a88ff00d1 0x1340bf81a7050e 0x13dc021829504ba)) (q (w 0x49c01b8201046a 0xe40ac868f02a6 0xcc007800d0466 0xd82021c0010012) (w 0x8cc11a8043044a 0x1a3a021c00f001a 0x794359814f00da 0x4d40f585910aea)))) (q (q (q (w 0x199c401812700a2 0xdc36a8043007a 0x63401987450f8e 0x4004800d046a) (w 0xfc14b400d8026 0x21c14d4033920a 0x2c4019403782be 0x8cc01080370102)) (q (w 0x3ca019c00d0462 0x241404c8a9f0a7e 0x237c035815f1162 0x287417f8084806f) (w 0xcc01c815f0102 0xa5201fc00d006e 0x1c1a021c27f03ee 0x2040218907007e))) (q (q (w 0xdc019803902be 0x15d4033403f801a 0x1d3c44d82230b46 0x54c0ac81270402) (w 0x9740198039028e 0xdc01f81f9052a 0x22a43cd4043801a 0x32411185a30aea)) (q (w 0x1d143598a4d0d1e 0xa5412e80430a86 0x54c0a3803f03f2 0xe4093815902be) (w 0x18c01b80330402 0x8ca019c00d0026 0xe60c082350602 0xf4c21885d30511))))))) (q (q (q (q (q (q (w 0x1f1408a81b7069e 0x194401874502c6 0x147c26f838b016e 0xd8c286825d0502) (w 0x401e829506c2 0x4c0ca81a3034e 0x25400685430066 0x39c44a403f8072)) (q (w 0x2e41da82bf0296 0x2cc0c184471542 0xa6c05b82dd09aa 0x6ac14a82810b06) (w 0xfc021c55b126a 0x8d201cc1810072 0x16d201fc1810086 0xe601c803f032a))) (q (q (w 0xf414a8157050d 0xfe0bf81810346 0x2fc29d803b0e9d 0x142425a81270102) (w 0xa540f781ab0002 0x4c0ab814b050e 0x80404a818102fe 0x20401f82350462)) (q (w 0xee0198039001a 0xfe3c586f10091 0x14ec3cb86f1013d 0x29444183a5007e) (w 0x3401c80810076 0x156a01cc1830302 0x10f4016851f0246 0x156a016c2970de2)))) (q (q (q (w 0x68c01682bb05d2 0x237c3c981810536 0x7ea01dc18300d6 0x66201fc0011282) (w 0x324000894103e6 0x55c0a586bf0dc6 0x1d4c33a803b024e 0x156a01dc8df0a7e)) (q (w 0xf424b802d13ca 0xb6446814b12ee 0x7bc140889b01a5 0xa5201ec29b052e) (w 0x15bc0f78877019a 0x1aec44d81e501a6 0x4bc028803d02ae 0x40db802d01da))) (q (q (w 0x19c4446869901ae 0x1ac01d874f0f16 0x5fc0c1803911be 0xcc00680130302) (w 0x226c4fe80d2805b 0x144555810702ae 0x1e2c4468699025e 0xe63ec806b11be)) (q (w 0x34c07580c3112d 0xe414c81ef0516 0x22340288699025e 0x1e2c3388aab04fe) (w 0x237c3ec874f153e 0x1ac080800101ae 0x79405386be8073 0x164434e8575025e))))) (q (q (q (q (w 0x1e4c01f8051111a 0x14fc3a987df0cea 0x1ac46f80010072 0xfdc07c888e8073) (w 0x1f643c58a9f1122 0x1ac46f814b120a 0x223c1e585e28077 0x1e4c079889107ee)) (q (w 0x241401d853f0fbe 0x237c01c80ed0296 0xcc006801300d6 0x114c0874039805a) (w 0x3dc35d86df1136 0x2043fd81570296 0xa5201dc1270e9e 0x2a7c1cf827f0b3a))) (q (q (w 0x1c4c3f7803b0202 0xcc00680130002 0xe7a01dc039005a 0xb401981010bea) (w 0x2a0c06940398072 0x1b0437280c900a2 0x7cc09381570296 0x1d5433b80010e26)) (q (w 0xec29d80390102 0x4c0068033005a 0xb630c800e801b 0x80425f80750125) (w 0x1f0c05188ff0f92 0x2414a872b010e 0x4c000800d04e2 0x26c40c8805e8067)))) (q (q (q (w 0x23f40ec83fd003e 0x8d40e181a30aaa 0x1dec01cc087002a 0x3413882950116) (w 0x150c3c580388077 0xcc46f82950076 0xce00682710116 0x7614a801d0699)) (q (w 0xd8425f805d0179 0x7412e804b0462 0x1f143e3802d0f86 0x20400080090f9a) (w 0x2600680330026 0x4043bf872b06ad 0x3c035803704e2 0x5411a400f801a))) (q (q (w 0x73c017401d8462 0xf840e1877f03b2 0x3c00e8009002a 0x9c41d94015801a) (w 0x5446385630702 0x56006800f003a 0x231c11980651175 0x7400a820d018e)) (q (w 0x34004800f0082 0x4ec09689428013 0x36093865f1132 0x5c40ba82a912cd) (w 0x2443f400f86d2 0x31c0074015818e 0x760bf89b6801f 0x1d6c3b580d90eb9)))))) (q (q (q (q (q (w 0xb654d87670eca 0x1daa017c1671226 0xc43b3876500c2 0xde1fb808e8067) (w 0x208201cc3ff1495 0x4ac32f403b871e 0x15201ec6a90d96 0x14f40d7403f8252)) (q (w 0x10e25381a08083 0x14a024c4ed0359 0x13bc0fa404b89e6 0x14e15080e0809b) (w 0xfa2019c0050065 0x14fc0244055800a 0x15601880548093 0x1a3a02ec0090eb5))) (q (q (w 0x93201acac7006a 0x97c1eb405f827a 0x3443f406187aa 0xe3c02e400d8ebe) (w 0xd04004875c80bb 0x23c3b9878f012e 0x1410080311536 0x12fc02781870012)) (q (w 0x14a40e9825509f2 0x22ac01b406384ea 0x9d4027818700c6 0x29ec0048032806f) (w 0x74c12a8201097e 0x13e401b82750a52 0xc454d802e806f 0x9d412a82010012)))) (q (q (q (w 0x4c01b83f703a6 0x741008032805f 0x149400484bf1536 0x9d40078275005e) (w 0x7623c80f0801f 0x7f2017c18702fe 0x70201bc1d700f2 0xde378803700fe)) (q (w 0x8d40d28025005e 0x101c202800f030e 0x275c00f840b000e 0x61c01b402f8012) (w 0x3c2058407080a 0x8c00b801d0012 0x61c0bf801f005e 0x1292003c00713ae))) (q (q (w 0x1d7c2be8323033e 0xc426889eb0c46 0x1bbc3b087590ec6 0x2007c2cd0ede) (w 0x2bc16784a503c2 0x3c22183ed101e 0x183c0b385fb1032 0x12fc236803102e6)) (q (w 0x14024818f043a 0x3e245848f0912 0xe742d8815107d9 0x20643ab8761001e) (w 0x11b401881670bf6 0x123c002818f0092 0x64a007c48d0916 0x2bc2c285ed12e6))))) (q (q (q (q (w 0xc40ce84610af2 0x443778761000a 0x13442f85228023 0x1401881a9093a) (w 0x11fc000876f0912 0x424090801108ca 0x130c08e876b0eb6 0x122c007835506b6)) (q (w 0x22bc0b588d9091e 0x11b401881670bf6 0x1240c7821d097e 0x1d92002c0050eca) (w 0x3e004875b09ea 0x35427c80e51481 0x10409b876f07b2 0x49c0a486a90ebe))) (q (q (w 0x1794385805f0c02 0x1d6c3b580130316 0x4601080090062 0xc7424d89310635) (w 0x1e40ea8072802f 0xf6402280770a12 0x42c08f8127018a 0x1d643b180310846)) (q (w 0x1234029401d8012 0x10c24081210372 0xc6c34282e5013a 0x743af833300fa) (w 0x1bbc3b080110d96 0x1d6c0c585e50016 0xb4400c816f0ba2 0x1db40158923030a)))) (q (q (q (w 0x654235802108da 0x17f40c683ed002e 0x4c0b9894f004a 0x1da43b584430062) (w 0x4602d80090ece 0xdcc28384bf0311 0x11b43b680110716 0x6341f6818508d6)) (q (w 0x1d9c22187690eb6 0x4c0b985fd0ed6 0x622008c0090062 0x11ac2318373147a) (w 0x1d943b3844314ca 0x4c0b985fd0ed6 0x5e1c580090062 0x1d7c342815b14e5))) (q (q (w 0x5c3b6838f072a 0x43200bc0090716 0x100c42f83f7006a 0x15c01c89ad07b2) (w 0x25405486cb00b2 0x130411a80290ede 0x1d943ac8821097e 0x62c31485e50ed2)) (q (w 0xc43ad876b0026 0x1c2c056401d8012 0x50200fc009024e 0x27445480570186) (w 0x1a1400f80830d96 0x5bc2e885750eb6 0x108c00980090062 0x9c4c58a18803f)))))))) (q (q (q (q (q (w 0x16402b831b05ca 0xccc11a80950046 0x1db4535801f0ebe 0x253c0088017003a) (w 0x110c0b781730ba2 0x1c7c3b387650ed2 0x1d8c01880130ed6 0x1d6c43f800f00b6)) (q (w 0xe5400240118012 0x1aa4242806f0eda 0x1a1418d803f05ca 0x2ac05480230d96) (w 0xccc02d87590ec6 0x1d9c0db8769088e 0x5bc2ba871f0e76 0xc40098173129e))) (q (q (w 0x55451940058012 0x154064875d0d52 0x5dc06183a90d96 0x1d9c00282370402) (w 0x1d643b180310e3e 0x1d7c00a80090e76 0x14a2002c0090eb6 0x294c0ed876f000e)) (q (w 0x1ec244848b02aa 0x253c0f7848500fe 0x1da40db81730352 0x25ac00082e50ece) (w 0xccc002818d0032 0x16c01880130ebe 0x1600480150e76 0xe2c02e85830ed9)))) (q (q (q (w 0x1274093876f0216 0x7bc242807f0916 0x644b581a905ca 0x6dc3b4805b031a) (w 0x179438f873b0ece 0x4c0b9894f029a 0x12fc01d40078062 0x5e4e785230eda)) (q (w 0x4341c88a6b0d09 0x100c06080090062 0x5c1ec830505de 0x1214244848b0ede) (w 0x5e004876705ca 0x30c06483250d51 0x80402a81770eba 0xc6c16d8023046e))) (q (q (w 0x1d943b186cb002e 0x1cec3b381b70ed2 0x53431485e50e3e 0x4c00a8173129e) (w 0x5da00bc0090062 0xea411b80c30402 0x1c00b80198156 0x1c7c39d805b0062)) (q (w 0x1e00480150ece 0x344365805f0d51 0x30c326875d00aa 0xcb4322820102ee) (w 0x111c00383310626 0x1d8c018871f0ece 0x2400a873b0eb2 0x21fc3ad800f000a))))) (q (q (w 0x62002c0110012 0x7ec0d486cb031a 0x6dc32f8769100e 0xc400981730b1e) (w 0x243b3873b0012 0x2443f80130002 0xf402386ca800f 0x197c06180e301ca)) (q (w 0x207c264885e8023 0xdfc1bb8185021a 0x17943ab87610266 0xf641a180310316) (w 0x2f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,507950),(1,163425616528745694349412614150),(2,145),(3,12483428470),(4,193),(6,123158188392481),(7,119),(8,708167898244253400846215659567),(9,63),(10,1990843),(11,90923769143687643359233759057676396808512711537745455997872357386),(13,28724166774),(22,1666464917665349682),(24,1572993),(25,1089976670859722802),(30,864778000343892001),(33,38689869460746876731506730),(37,38689869393186286123597850),(48,133055605457050),(106,981890282352812125),(122,10671571079),(136,10551816850382935736334),(152,1558295504352788506),(156,114362766508167),(174,237503102500926),(181,228707009478718),(196,38689980181750314315694142),(295,12765628834200420605963),(338,12550815898),(687,11946606631),(698,3514655),(713,3547439),(750,3514715),(1027,12886081585),(1087,1572998),(1172,3416435),(1238,139104597278924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1428682 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x5c00683f90079 0xee400480130d96 0xf4c07a86cb00a2 0x10c19d81b50372) (w 0x80417284b30066 0x197c00882a500c2 0x5ac494801b0aea 0x21fc3b284430062)) (q (w 0x4c00080150ed6 0x1d6c0078005000e 0x4e2006c0090ece 0x1d7c3b789ad0656) (w 0xf6406a83e505ca 0x37c02581310d52 0x1b2c05580f50186 0xd04018801300a2))) (q (q (w 0x543b5875b0eba 0x157c0f540118012 0x2400980ab100e 0x2240508110802f) (w 0x5c365824f0006 0x62425f82190022 0xb43ae82010682 0x24a43b28443001a)) (q (w 0x5ac2ba85dd0b26 0x543b5801b02ba 0x1d5c01880130002 0x197c43f800b0dde) (w 0x3c0028007047e 0x487670eb6 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h61 h69 h73 h91 h92 h95 h103 h107 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s1428682 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4167,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1235,Z2364,Z3803⟩,⟨(R u1 Z408 1),Z1542,(R (R Z2721 u55 55) u61 61),(R Z3922 u87 87)⟩,⟨Z704,(R u34 Z1924 34),Z3094,Z4002⟩,⟨(R u82 Z907 82),Z2186,Z3495,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1319 82),(R u63 Z2401 63),Z3841⟩,⟨Z525,(R u34 (R u1 Z1668 1) 34),(R Z2881 u55 55),Z3940⟩,⟨(R (R Z774 u95 95) u111 111),Z2027,Z3223,(R Z4020 u87 87)⟩,⟨(R u18 Z983 18),Z2242,Z3594,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨Z249,Z1452,Z2488,Z3878⟩,⟨(R Z617 u92 92),Z1746,Z2966,Z3960⟩,⟨Z807,Z2076,(R u63 Z3270 63),(R Z4054 u107 107)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z2299 u61 61),Z3665,Z4134⟩⟩,⟨⟨(R (R Z347 u69 69) u87 87),Z1508,Z2610,Z3905⟩,⟨Z648,(R u98 Z1841 98),Z3004,Z3978⟩,⟨Z824,(R u98 Z2148 98),Z3399,(R Z4071 u32 32)⟩,⟨Z1130,Z2333,Z3745,Z4151⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u91 Z1262 91),Z2370,Z3826⟩,⟨(R u1 Z423 1),(R u63 Z1568 63),Z2753,Z3927⟩,⟨Z725,(R u98 Z1938 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4007 u117 117)⟩,⟨(R u82 Z914 82),Z2195,Z3536,(R Z4095 u120 120)⟩⟩,⟨⟨Z159,(R u82 Z1332 82),Z2456,Z3858⟩,⟨(R u91 Z546 91),(R u98 (R u65 Z1694 65) 98),Z2916,(R Z3946 u32 32)⟩,⟨Z778,Z2031,(R (R Z3227 u125 125) u128 128),(R Z4025 u87 87)⟩,⟨(R u82 Z1008 82),Z2265,Z3609,(R Z4122 u107 107)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1470 u61 61),(R (R Z2537 u115 115) u117 117),Z3882⟩,⟨Z621,(R Z1769 u39 39),Z2972,Z3965⟩,⟨Z812,Z2089,Z3323,Z4058⟩,⟨(R u18 Z1087 18),Z2309,Z3716,Z4138⟩⟩,⟨⟨Z377,(R Z1521 u32 32),(R Z2620 u55 55),Z3910⟩,⟨(R (R Z666 u69 69) u73 73),Z1872,Z3017,(R Z3982 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2158 98),Z3456,(R (R Z4075 u32 32) u120 120)⟩,⟨(R Z1153 u55 55),Z2342,Z3760,(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,Z2377,Z3830⟩,⟨Z471,Z1646,Z2767,Z3932⟩,⟨Z749,(R u98 Z1949 98),Z3177,Z4011⟩,⟨Z936,Z2230,Z3542,Z4099⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2461,Z3862⟩,⟨Z573,(R u98 Z1731 98),(R Z2935 u61 61),Z3951⟩,⟨Z784,(R u103 Z2044 103),(R u63 Z3242 63),(R (R Z4029 u87 87) u117 117)⟩,⟨Z1023,Z2269,Z3633,Z4126⟩⟩,⟨⟨Z308,Z1478,(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨Z628,(R u34 Z1802 34),Z2990,(R Z3970 u107 107)⟩,⟨Z816,(R u34 Z2119 34),Z3331,Z4062⟩,⟨(R u82 Z1107 82),(R Z2324 u111 111),Z3722,(R Z4142 u115 115)⟩⟩,⟨⟨Z389,Z1530,Z2654,(R Z3914 u120 120)⟩,⟨Z692,Z1905,(R u63 Z3029 63),(R Z3988 u32 32)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2171,Z3463,(R Z4081 u107 107)⟩,⟨Z1186,Z2354,Z3764,(R Z4159 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1297 18),(R u63 Z2388 63),Z3835⟩,⟨Z516,(R (R Z1656 u95 95) u128 128),Z2870,(R Z3936 u120 120)⟩,⟨Z755,(R u119 (R u103 Z2000 103) 119),(R Z3200 u61 61),Z4015⟩,⟨Z970,Z2236,Z3560,(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1410,(R (R Z2482 u111 111) u128 128),Z3874⟩,⟨(R Z612 u92 92),(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),(R Z3956 u117 117)⟩,⟨Z792,(R Z2063 u120 120),(R u63 Z3265 63),(R Z4033 u87 87)⟩,⟨Z1039,Z2276,Z3642,Z4130⟩⟩,⟨⟨Z331,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨Z633,(R u98 Z1836 98),Z2995,Z3974⟩,⟨Z820,(R u34 Z2131 34),Z3341,(R Z4066 u32 32)⟩,⟨(R u82 Z1115 82),Z2329,Z3737,(R Z4146 u120 120)⟩⟩,⟨⟨Z401,Z1538,(R (R Z2695 u115 115) u120 120),Z3918⟩,⟨Z697,(R u34 Z1912 34),Z3085,Z3997⟩,⟨(R u82 Z901 82),Z2175,Z3488,Z4085⟩,⟨Z1225,Z2359,Z3786,(R Z4163 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1242,Z2365,Z3805⟩,⟨(R u1 Z417 1),Z1546,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨Z716,(R u98 Z1932 98),Z3096,Z4004⟩,⟨(R u82 Z909 82),Z2191,Z3496,(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),Z2435,Z3847⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),(R Z2883 u55 55),Z3942⟩,⟨(R (R Z775 u95 95) u111 111),Z2028,(R (R Z3224 u125 125) u128 128),(R Z4021 u87 87)⟩,⟨(R u82 Z997 82),Z2243,Z3595,(R (R Z4119 u107 107) u117 117)⟩⟩,⟨⟨Z261,Z1464,Z2499,Z3879⟩,⟨Z618,Z1754,Z2968,Z3961⟩,⟨Z809,Z2080,(R u63 Z3272 63),Z4055⟩,⟨Z1076,(R Z2300 u61 61),Z3670,(R Z4135 u115 115)⟩⟩,⟨⟨Z353,Z1510,(R Z2615 u55 55),(R Z3907 u107 107)⟩,⟨Z654,Z1850,Z3013,Z3979⟩,⟨Z825,(R u98 Z2151 98),Z3439,(R Z4072 u32 32)⟩,⟨Z1132,Z2335,Z3756,Z4152⟩⟩⟩,⟨⟨⟨Z88,(R u91 Z1265 91),Z2371,Z3827⟩,⟨(R u1 Z424 1),(R u63 Z1569 63),Z2755,(R Z3929 u107 107)⟩,⟨Z735,(R u98 Z1942 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4008 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2223,Z3538,(R Z4096 u120 120)⟩⟩,⟨⟨Z174,(R u82 Z1334 82),Z2458,Z3859⟩,⟨(R u91 Z555 91),(R u98 (R u65 Z1695 65) 98),Z2932,Z3947⟩,⟨Z779,(R u103 Z2039 103),(R u63 Z3233 63),(R Z4026 u87 87)⟩,⟨(R u82 Z1009 82),Z2266,Z3613,(R Z4123 u107 107)⟩⟩,⟨⟨Z300,(R Z1471 u61 61),(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨Z622,(R u103 Z1779 103),Z2977,(R Z3966 u32 32)⟩,⟨Z813,Z2096,Z3325,(R Z4059 u115 115)⟩,⟨(R u18 Z1089 18),Z2311,Z3718,Z4139⟩⟩,⟨⟨Z378,Z1527,Z2647,Z3911⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1874 u39 39),(R u63 Z3019 63),Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3458,(R Z4076 u32 32)⟩,⟨(R Z1154 u55 55),Z2343,Z3761,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1290 18),Z2380,Z3831⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1653 u92 92) u95 95),Z2768,Z3933⟩,⟨Z750,(R u119 (R u103 Z1987 103) 119),Z3194,Z4012⟩,⟨(R Z938 u27 27),Z2231,Z3543,Z4100⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2474,Z3866⟩,⟨Z574,(R u98 Z1732 98),(R Z2938 u61 61),Z3952⟩,⟨Z786,(R u103 Z2046 103),(R u63 Z3243 63),(R (R Z4030 u87 87) u120 120)⟩,⟨Z1025,(R Z2270 u107 107),Z3635,(R Z4127 u115 115)⟩⟩,⟨⟨Z314,Z1479,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨Z630,(R u34 Z1810 34),Z2991,Z3971⟩,⟨Z817,(R u34 Z2122 34),Z3335,Z4063⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),Z3724,(R Z4143 u117 117)⟩⟩,⟨⟨Z395,Z1533,Z2664,Z3915⟩,⟨Z693,(R u34 Z1906 34),(R u63 Z3030 63),Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),Z2172,Z3464,(R Z4082 u107 107)⟩,⟨Z1192,Z2356,Z3767,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1299 18),(R u63 Z2392 63),Z3837⟩,⟨Z517,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2871,Z3937⟩,⟨Z761,(R (R u103 Z2006 103) u111 111),(R Z3201 u61 61),Z4016⟩,⟨(R u18 Z971 18),Z2239,Z3582,(R Z4115 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1414,(R (R Z2484 u111 111) u128 128),Z3875⟩,⟨(R Z614 u92 92),(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R Z3957 u120 120)⟩,⟨Z795,Z2064,(R u63 Z3266 63),(R Z4050 u32 32)⟩,⟨Z1043,Z2281,Z3644,Z4131⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1499 u95 95) u125 125),Z2597,(R Z3900 u87 87)⟩,⟨Z634,(R u98 Z1837 98),Z2997,(R Z3975 u115 115)⟩,⟨Z821,(R u34 Z2134 34),Z3390,(R (R Z4068 u32 32) u107 107)⟩,⟨(R u82 Z1119 82),Z2330,Z3738,Z4148⟩⟩,⟨⟨Z402,Z1539,(R (R Z2696 u115 115) u120 120),Z3919⟩,⟨Z700,(R u34 Z1916 34),Z3086,Z3998⟩,⟨(R u82 Z902 82),Z2179,Z3489,Z4086⟩,⟨(R (R Z1231 u87 87) u120 120),Z2361,Z3787,(R Z4164 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1256 u27 27),Z2367,Z3806⟩,⟨(R u1 Z420 1),Z1547,(R (R Z2724 u55 55) u61 61),(R Z3925 u32 32)⟩,⟨Z723,(R u98 Z1936 98),Z3111,(R Z4005 u115 115)⟩,⟨(R u82 Z910 82),Z2192,Z3500,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2446,Z3848⟩,⟨Z543,(R u98 (R u65 Z1689 65) 98),(R Z2884 u55 55),(R Z3943 u87 87)⟩,⟨(R (R Z776 u95 95) u111 111),Z2029,(R (R Z3225 u125 125) u128 128),(R (R Z4023 u87 87) u107 107)⟩,⟨(R u82 Z999 82),Z2261,Z3596,(R (R Z4120 u107 107) u120 120)⟩⟩,⟨⟨Z287,Z1468,Z2511,Z3880⟩,⟨Z619,Z1766,Z2969,Z3962⟩,⟨Z810,Z2083,Z3317,Z4056⟩,⟨(R u18 Z1077 18),(R Z2302 u61 61),Z3697,(R Z4136 u117 117)⟩⟩,⟨⟨Z365,Z1519,(R Z2616 u55 55),Z3908⟩,⟨Z660,Z1852,Z3015,Z3980⟩,⟨Z826,(R u98 Z2154 98),Z3445,(R (R Z4073 u32 32) u115 115)⟩,⟨Z1140,Z2339,Z3758,(R (R Z4153 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z1274 91),Z2374,Z3828⟩,⟨(R u1 Z426 1),(R u63 Z1573 63),Z2756,Z3930⟩,⟨Z747,(R u98 Z1943 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4009 u120 120)⟩,⟨Z917,Z2228,Z3539,Z4097⟩⟩,⟨⟨Z175,(R u91 Z1381 91),Z2459,Z3860⟩,⟨(R (R Z560 u73 73) u107 107),(R u34 (R Z1729 u2 2) 34),(R Z2933 u61 61),Z3948⟩,⟨Z781,(R u103 Z2041 103),(R u63 Z3235 63),(R Z4027 u87 87)⟩,⟨(R u82 Z1012 82),Z2267,Z3620,Z4124⟩⟩,⟨⟨Z303,(R Z1472 u61 61),(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨Z624,Z1799,Z2978,Z3967⟩,⟨Z814,(R (R Z2112 u73 73) u107 107),Z3327,(R Z4060 u117 117)⟩,⟨(R u18 Z1094 18),Z2320,Z3719,Z4140⟩⟩,⟨⟨Z379,Z1528,Z2652,(R Z3912 u115 115)⟩,⟨Z671,(R u103 Z1880 103),(R u63 Z3023 63),Z3986⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3460,(R Z4077 u32 32)⟩,⟨(R Z1155 u55 55),Z2344,Z3762,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1293 18),Z2381,Z3832⟩,⟨Z512,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2799,(R Z3934 u115 115)⟩,⟨Z751,(R u103 Z1988 103),(R Z3198 u61 61),Z4013⟩,⟨(R u91 Z951 91),Z2233,Z3553,Z4101⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2476,Z3868⟩,⟨Z587,(R u98 Z1735 98),Z2948,Z3954⟩,⟨Z788,Z2052,(R u63 Z3246 63),(R Z4031 u87 87)⟩,⟨Z1027,(R Z2271 u107 107),Z3639,(R Z4128 u117 117)⟩⟩,⟨⟨Z317,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z631,(R u98 Z1827 98),Z2992,Z3972⟩,⟨Z818,(R u34 Z2125 34),Z3337,Z4064⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),Z3733,(R Z4144 u117 117)⟩⟩,⟨⟨Z399,Z1535,Z2665,Z3916⟩,⟨Z694,(R u34 Z1910 34),(R u63 Z3035 63),(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2173,Z3465,Z4083⟩,⟨Z1198,Z2357,Z3774,(R Z4161 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1303 18),(R u63 Z2394 63),Z3839⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),Z2875,Z3938⟩,⟨(R Z771 u95 95),Z2011,Z3220,(R Z4018 u87 87)⟩,⟨(R u18 Z972 18),Z2240,Z3589,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1415 u27 27) u32 32),(R (R Z2485 u111 111) u128 128),Z3876⟩,⟨(R Z615 u92 92),(R u98 Z1742 98),(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨Z805,Z2067,(R u63 Z3267 63),Z4051⟩,⟨Z1044,Z2283,Z3651,Z4132⟩⟩,⟨⟨(R u103 Z335 103),Z1500,Z2598,Z3902⟩,⟨Z643,(R u98 Z1839 98),Z2998,(R Z3976 u117 117)⟩,⟨Z822,(R u34 Z2137 34),Z3392,(R Z4069 u32 32)⟩,⟨(R u82 Z1120 82),Z2331,Z3739,Z4149⟩⟩,⟨⟨Z403,Z1540,Z2706,Z3920⟩,⟨Z701,(R u34 Z1918 34),Z3092,Z3999⟩,⟨(R u82 Z903 82),Z2180,Z3491,Z4088⟩,⟨(R (R Z1232 u87 87) u120 120),Z2362,Z3789,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1259 u27 27),Z2369,Z3823⟩,⟨(R u1 Z421 1),Z1551,(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨Z724,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),(R Z4006 u115 115)⟩,⟨(R u82 Z912 82),Z2193,Z3524,(R Z4094 u117 117)⟩⟩,⟨⟨Z158,(R u82 Z1331 82),Z2450,Z3854⟩,⟨(R u91 Z544 91),(R u98 (R u65 Z1692 65) 98),Z2912,Z3945⟩,⟨Z777,Z2030,(R (R Z3226 u125 125) u128 128),(R Z4024 u87 87)⟩,⟨(R u82 Z1000 82),Z2262,Z3602,(R Z4121 u107 107)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1469 u61 61),Z2512,Z3881⟩,⟨Z620,(R Z1768 u39 39),Z2971,(R Z3963 u87 87)⟩,⟨Z811,Z2086,Z3321,Z4057⟩,⟨(R u18 Z1081 18),Z2307,Z3706,(R Z4137 u120 120)⟩⟩,⟨⟨Z374,Z1520,(R Z2619 u55 55),Z3909⟩,⟨(R (R Z665 u69 69) u73 73),Z1860,Z3016,(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3449,(R (R Z4074 u32 32) u117 117)⟩,⟨(R Z1151 u55 55),Z2341,Z3759,(R (R Z4154 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1286 u73 73),Z2375,Z3829⟩,⟨Z460,(R (R Z1574 u27 27) u32 32),Z2757,Z3931⟩,⟨Z748,(R u98 Z1948 98),(R (R Z3123 u92 92) u128 128),(R Z4010 u120 120)⟩,⟨Z924,Z2229,Z3540,Z4098⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u91 Z1388 91) u92 92) u95 95),Z2460,Z3861⟩,⟨Z565,(R u98 Z1730 98),(R Z2934 u61 61),(R Z3950 u107 107)⟩,⟨Z782,(R u103 Z2042 103),(R u63 Z3236 63),(R (R Z4028 u87 87) u115 115)⟩,⟨(R Z1021 u92 92),Z2268,Z3632,Z4125⟩⟩,⟨⟨Z306,(R Z1473 u61 61),(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨Z626,(R u34 Z1800 34),Z2989,Z3968⟩,⟨Z815,(R (R Z2114 u73 73) u107 107),Z3328,(R Z4061 u120 120)⟩,⟨(R u82 Z1103 82),(R (R Z2323 u111 111) u125 125),Z3721,(R Z4141 u115 115)⟩⟩,⟨⟨Z385,Z1529,Z2653,(R Z3913 u117 117)⟩,⟨Z681,(R (R Z1903 u69 69) u117 117),(R u63 Z3024 63),(R Z3987 u32 32)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2163 98),Z3462,(R Z4078 u32 32)⟩,⟨Z1182,Z2345,Z3763,(R (R Z4158 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1296 18),(R u63 Z2385 63),Z3833⟩,⟨Z513,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2802 u117 117) u120 120),(R Z3935 u117 117)⟩,⟨Z752,(R u119 (R u103 Z1994 103) 119),(R Z3199 u61 61),Z4014⟩,⟨(R (R Z966 u87 87) u115 115),Z2235,Z3559,Z4102⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2479,Z3873⟩,⟨Z598,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),(R Z3955 u115 115)⟩,⟨Z790,Z2055,(R u63 (R (R Z3247 u55 55) u61 61) 63),(R Z4032 u87 87)⟩,⟨Z1038,(R Z2273 u107 107),Z3641,(R Z4129 u120 120)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z632,(R u98 Z1829 98),Z2994,Z3973⟩,⟨Z819,(R u34 Z2128 34),Z3339,(R Z4065 u32 32)⟩,⟨(R u82 Z1114 82),(R (R Z2328 u111 111) u125 125),Z3735,(R Z4145 u120 120)⟩⟩,⟨⟨Z400,Z1536,Z2693,Z3917⟩,⟨Z695,(R u34 Z1911 34),Z3071,(R Z3996 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2174,Z3467,Z4084⟩,⟨Z1222,Z2358,Z3784,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1306 18),(R u63 Z2398 63),Z3840⟩,⟨Z521,(R u34 (R u1 Z1666 1) 34),(R Z2880 u55 55),Z3939⟩,⟨(R (R Z773 u95 95) u111 111),Z2025,Z3222,(R (R Z4019 u32 32) u87 87)⟩,⟨(R u18 Z981 18),Z2241,Z3591,(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),Z1447,(R (R Z2486 u111 111) u128 128),Z3877⟩,⟨(R Z616 u92 92),(R u98 (R Z1745 u66 66) 98),Z2965,Z3959⟩,⟨Z806,Z2074,(R u63 Z3269 63),Z4052⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z2297 u61 61),Z3661,Z4133⟩⟩,⟨⟨(R u103 Z344 103),Z1506,Z2603,(R Z3903 u32 32)⟩,⟨Z647,(R u98 Z1840 98),Z3003,(R Z3977 u120 120)⟩,⟨Z823,(R u98 Z2145 98),Z3397,(R Z4070 u32 32)⟩,⟨Z1126,Z2332,Z3741,Z4150⟩⟩,⟨⟨Z404,Z1541,Z2707,Z3921⟩,⟨Z703,(R u34 Z1922 34),Z3093,Z4000⟩,⟨(R u82 Z906 82),Z2185,Z3493,Z4090⟩,⟨(R (R Z1233 u87 87) u120 120),Z2363,Z3801,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
