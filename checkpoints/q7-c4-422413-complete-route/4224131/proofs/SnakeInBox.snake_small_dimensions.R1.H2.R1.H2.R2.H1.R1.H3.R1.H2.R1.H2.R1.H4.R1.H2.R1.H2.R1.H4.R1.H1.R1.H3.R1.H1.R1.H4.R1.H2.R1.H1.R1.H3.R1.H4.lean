import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2387079 : Store4 := (node (node (node (node (node (lf 90119) (lf 1482901) (lf 1711436585663037532) (lf 868430)) (node (lf 44533509398541) (lf 126457260597382) (lf 3342661) (lf 44533509398541)) (node (lf 8117288054694580748428) (lf 7852466261) (lf 95667712540696) (lf 8117288054694580748428)) (node (lf 1400875) (lf 127558852591782) (lf 11677417518) (lf 1400875))) (node (node (lf 9597689991) (lf 16711606425) (lf 3178761) (lf 15435874400)) (node (lf 10403111059) (lf 15638012041) (lf 3375457) (lf 10403111059)) (node (lf 53330676293661) (lf 118211661586583) (lf 105563585773596) (lf 53330676293661)) (node (lf 12684992653) (lf 1630362445917470794) (lf 12214362166) (lf 12684992653))) (node (node (lf 1812062219) (lf 35738222026781) (lf 3490079) (lf 131956831289446)) (node (lf 30238650343447) (lf 14027432139) (lf 3457393) (lf 30238650343447)) (node (lf 10773348927599370633250) (lf 136903762043033) (lf 827422) (lf 10773348927599370633250)) (node (lf 1450033) (lf 132507057856689) (lf 786490) (lf 1450033))) (node (node (lf 95118293082253) (lf 581699) (lf 3506491) (lf 95118293082253)) (node (lf 119307280490633) (lf 62127843434569) (lf 83572547584016) (lf 119307280490633)) (node (lf 127005875298439) (lf 15302680738) (lf 14362001443) (lf 127005875298439)) (node (lf 132503030849705) (lf 991347) (lf 131954281152576) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 3691405335) (lf 3162371) (lf 1015886)) (node (lf 114909770817679) (lf 4899528713) (lf 3244363) (lf 114909770817679)) (node (lf 1288047087694594070) (lf 14832804051) (lf 10201186328) (lf 1288047087694594070)) (node (lf 96218878664843) (lf 108807456308923179341512744) (lf 117659421818926) (lf 96218878664843))) (node (node (lf 11208351879) (lf 12953395353) (lf 3457297) (lf 16643981408)) (node (lf 14161240211) (lf 12175328511995280900106) (lf 3514795) (lf 14161240211)) (node (lf 106113677893785) (lf 118211594469526) (lf 10469916700) (lf 106113677893785)) (node (lf 1433647) (lf 1941613) (lf 12214640694) (lf 1433647))) (node (node (lf 13624254603) (lf 68723839311925) (lf 3260709) (lf 16107044970)) (node (lf 118209782161559) (lf 15906513101) (lf 3309941) (lf 118209782161559)) (node (lf 1482925) (lf 1728715) (lf 16107044894) (lf 1482925)) (node (lf 62125695688745) (lf 132506722107568) (lf 16107044922) (lf 62125695688745))) (node (node (lf 25840603766799) (lf 1679561) (lf 3375425) (lf 25840603766799)) (node (lf 17044376608779) (lf 62128917192781) (lf 100065222246416) (lf 17044376608779)) (node (lf 1384489) (lf 958565) (lf 1335397) (lf 1384489)) (node (lf 106114751766673) (lf 942183) (lf 639043) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 12953510069) (lf 3260675) (lf 126458199326806)) (node (lf 7674638256168252850312) (lf 14564270279) (lf 3457359) (lf 7674638256168252850312)) (node (lf 53328528793629) (lf 14832803989) (lf 126454038577176) (lf 53328528793629)) (node (lf 4094042157) (lf 132506789404841) (lf 126455514972206) (lf 4094042157))) (node (node (lf 13356032135) (lf 864791196094234776) (lf 3522841) (lf 16107044965)) (node (lf 29139004497941) (lf 5436448843) (lf 3309929) (lf 29139004497941)) (node (lf 105563922071704) (lf 66526963769429) (lf 11677319198) (lf 105563922071704)) (node (lf 1360112928808026126) (lf 132507057627309) (lf 131953610063926) (lf 1360112928808026126))) (node (node (lf 11476885643) (lf 106115557138589) (lf 3211559) (lf 136355548954736)) (node (lf 1253401) (lf 1504246261309063238) (lf 3449251) (lf 1253401)) (node (lf 1368103) (lf 68725987057741) (lf 11677319203) (lf 1368103)) (node (lf 62126769446957) (lf 2007157) (lf 12885450816) (lf 62126769446957))) (node (node (lf 43432789794823) (lf 1876173) (lf 3506497) (lf 43432789794823)) (node (lf 10537361555) (lf 132505178579089) (lf 9664462864) (lf 10537361555)) (node (lf 1384615) (lf 2007269) (lf 16107044899) (lf 1384615)) (node (lf 132503030800529) (lf 843831) (lf 15435874371) (lf 132503030800529)))) (node (node (node (lf 1543626759) (lf 12953510041) (lf 3482023) (lf 136353804124246)) (node (lf 1812111379) (lf 15638077641) (lf 3178841) (lf 1812111379)) (node (lf 35736342749201) (lf 5973401623) (lf 10201563160) (lf 35736342749201)) (node (lf 11611234445) (lf 136905372803241) (lf 136351119769646) (lf 11611234445))) (node (node (lf 900812294652502150) (lf 1414163272302936090) (lf 3359007) (lf 16643981413)) (node (lf 954862087250813074) (lf 7315529805) (lf 3539307) (lf 954862087250813074)) (node (lf 1368227) (lf 66526963769369) (lf 548894) (lf 1368227)) (node (lf 792729753094504590) (lf 1657386792527921232) (lf 12885426234) (lf 792729753094504590))) (node (node (lf 86321394720907) (lf 175926223011872) (lf 3506479) (lf 16644014200)) (node (lf 10268893333) (lf 1712209) (lf 3391869) (lf 10268893333)) (node (lf 127005875314855) (lf 53332555800657) (lf 12885426211) (lf 127005875314855)) (node (lf 106114751783085) (lf 112434528969722038816768052) (lf 12885729344) (lf 106114751783085))) (node (node (lf 79174434898054) (lf 98531217821732469624815622) (lf 3195205) (lf 79174434898054)) (node (lf 85837127663781805736280084) (lf 14430150867) (lf 136349106503696) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 128108608413863) (lf 16643981347) (lf 15637815465)) (node (lf 1482805) (lf 8121032793) (lf 16643981379) (lf 1482805))))) (node (node (node (node (lf 548871) (lf 2007221) (lf 1711436585663037500) (lf 16107044942)) (node (lf 82209907356971112272592904) (lf 1646665) (lf 3211591) (lf 82209907356971112272592904)) (node (lf 8117414157133615939724) (lf 6241820693) (lf 100065759117336) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 127008761233574) (lf 105564793733166) (lf 58827831894059))) (node (node (lf 11208302727) (lf 12953493657) (lf 3326217) (lf 868448)) (node (lf 12013723795) (lf 1663051) (lf 3408225) (lf 12013723795)) (node (lf 53330676293657) (lf 118761685926086) (lf 10469621788) (lf 53330676293657)) (node (lf 15906349229) (lf 1630362445917470762) (lf 12214452278) (lf 15906349229))) (node (node (lf 2885902347) (lf 68723839311931) (lf 3522847) (lf 15435972710)) (node (lf 84023517546404981246148614) (lf 15906480331) (lf 3482023) (lf 84023517546404981246148614)) (node (lf 1417379) (lf 1117012018828214424) (lf 1875998) (lf 1417379)) (node (lf 35737416622125) (lf 132506990739664) (lf 1876026) (lf 35737416622125))) (node (node (lf 112711552868493) (lf 614467) (lf 3522875) (lf 112711552868493)) (node (lf 14563877013) (lf 62128917192783) (lf 85771570872336) (lf 14563877013)) (node (lf 6715398561535624495238) (lf 1876069) (lf 14362632278) (lf 6715398561535624495238)) (node (lf 106114751783057) (lf 991335) (lf 12885835840) (lf 106114751783057)))) (node (node (node (lf 1335431) (lf 3691307031) (lf 3187075) (lf 14362083414)) (node (lf 6493974569610265067656) (lf 5973352521) (lf 3342667) (lf 6493974569610265067656)) (node (lf 1288047087694594062) (lf 16443416787) (lf 117657945423896) (lf 1288047087694594062)) (node (lf 95669055742114) (lf 108807751456828358694338600) (lf 11677728814) (lf 95669055742114))) (node (node (lf 13355835527) (lf 16711688361) (lf 3162391) (lf 1015904)) (node (lf 14161436819) (lf 13758980235) (lf 3539297) (lf 14161436819)) (node (lf 106113677893777) (lf 1777753) (lf 136349911810076) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 68727060930667) (lf 15369420854) (lf 1360113478899417126))) (node (node (lf 10403045515) (lf 68723839311917) (lf 3309861) (lf 933994)) (node (lf 118209782145171) (lf 14027432077) (lf 3252619) (lf 118209782145171)) (node (lf 1876141) (lf 120960373571738) (lf 933918) (lf 1876141)) (node (lf 35737416622097) (lf 7852679267) (lf 933946) (lf 35737416622097))) (node (node (lf 43432789811215) (lf 1745097) (lf 3408193) (lf 43432789811215)) (node (lf 32437673631771) (lf 62128917192777) (lf 105562780467216) (lf 32437673631771)) (node (lf 7046766631) (lf 1876195) (lf 15435874339) (lf 7046766631)) (node (lf 132504104607917) (lf 942167) (lf 14362001475) (lf 132504104607917)))) (node (node (node (lf 89070240874630) (lf 12282405017) (lf 3293443) (lf 14362165334)) (node (lf 7674638256168252833928) (lf 15638012103) (lf 3490127) (lf 7674638256168252833928)) (node (lf 18144022437905) (lf 9003002018649834406036) (lf 131951596797976) (lf 18144022437905)) (node (lf 7315234829) (lf 136904835915977) (lf 11677810734) (lf 7315234829))) (node (node (lf 9740205152083120300038) (lf 33539064422427) (lf 3391773) (lf 16108003440)) (node (lf 86321931657363) (lf 6241755211) (lf 3342697) (lf 86321931657363)) (node (lf 105563922038928) (lf 53332287332377) (lf 12214255646) (lf 105563922038928)) (node (lf 97318524510375) (lf 131957302001836) (lf 12214747190) (lf 97318524510375))) (node (node (lf 13624500363) (lf 106115557073053) (lf 3244331) (lf 16107143280)) (node (lf 10330320810210796666888) (lf 1504246261309063182) (lf 3187075) (lf 10330320810210796666888)) (node (lf 88859811120682653817520134) (lf 68725987057693) (lf 11678277678) (lf 88859811120682653817520134)) (node (lf 62125695672337) (lf 68727329415253) (lf 12885540928) (lf 62125695672337))) (node (node (lf 43433863667727) (lf 1876181) (lf 3522881) (lf 43433863667727)) (node (lf 10537361547) (lf 132505178546321) (lf 126453501706256) (lf 10537361547)) (node (lf 11342766217) (lf 1892455) (lf 16107462768) (lf 11342766217)) (node (lf 132504104607889) (lf 712759) (lf 868419) (lf 132504104607889)))) (node (node (node (lf 4764852231) (lf 16711688375) (lf 3514795) (lf 14362312790)) (node (lf 1812127763) (lf 14027399305) (lf 3211609) (lf 1812127763)) (node (lf 53328528793617) (lf 5839052823) (lf 95667980976156) (lf 53328528793617)) (node (lf 15906218155) (lf 9150634525732254580904) (lf 11677958190) (lf 15906218155))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 3408159) (lf 16644874360)) (node (lf 1237015) (lf 5436448781) (lf 3309933) (lf 1237015)) (node (lf 1400995) (lf 103972048106303450790821912) (lf 639006) (lf 1400995)) (node (lf 96768768688270) (lf 1657386792527921200) (lf 548922) (lf 96768768688270))) (node (node (lf 95118293049483) (lf 1441187618913386528) (lf 3522863) (lf 95118293049483)) (node (lf 10805780631) (lf 53331750412365) (lf 3416479) (lf 10805780631)) (node (lf 100617059360903) (lf 1585320401323098144) (lf 12886237248) (lf 100617059360903)) (node (lf 97318524526737) (lf 136905641074869) (lf 15369502784) (lf 97318524526737))) (node (node (lf 95667109314694) (lf 127008023060679) (lf 3227973) (lf 95667109314694)) (node (lf 85837127663781805736280076) (lf 118211795902611) (lf 9664692240) (lf 85837127663781805736280076)) (node (lf 1384585) (lf 127558852821190) (lf 16644333688) (lf 1384585)) (node (lf 4094074901) (lf 1693419988130267224) (lf 786510) (lf 4094074901))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 1711436585662906428) (lf 933966)) (node (lf 82209907429036952849072136) (lf 5973286983) (lf 3342663) (lf 82209907429036952849072136)) (node (lf 8117414155484147122316) (lf 7852433429) (lf 10201022488) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 1908841) (lf 11677491246) (lf 58827026554891))) (node (node (lf 13355786375) (lf 16711688373) (lf 3244301) (lf 16107044960)) (node (lf 14161207443) (lf 58829174300683) (lf 3473761) (lf 14161207443)) (node (lf 53330676293649) (lf 118761685926038) (lf 126454307012636) (lf 53330676293649)) (node (lf 15906218125) (lf 1630362445917274154) (lf 117659958689846) (lf 15906218125))) (node (node (lf 5033385995) (lf 68723570860085) (lf 3178789) (lf 136354877866086)) (node (lf 118207768879251) (lf 13758980237) (lf 3506545) (lf 118207768879251)) (node (lf 1417385) (lf 1810643) (lf 15435874334) (lf 1417385)) (node (lf 62125695688749) (lf 132506990739632) (lf 15435874362) (lf 62125695688749))) (node (node (lf 112711552966797) (lf 811075) (lf 3277117) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 53331750412305) (lf 9663922192) (lf 7969714099905612644488)) (node (lf 8486285992611741450374) (lf 860261) (lf 786467) (lf 8486285992611741450374)) (node (lf 132504104607919) (lf 991319) (lf 136352327729216) (lf 132504104607919)))) (node (node (node (lf 1204363) (lf 12282290327) (lf 3195139) (lf 14362124374)) (node (lf 7674638247921714299016) (lf 7047159881) (lf 3359055) (lf 7674638247921714299016)) (node (lf 1288047087694561294) (lf 14295916693) (lf 10201333784) (lf 1288047087694561294)) (node (lf 94569476931722) (lf 136905372803303) (lf 11677769774) (lf 94569476931722))) (node (node (lf 11208417415) (lf 16711688345) (lf 3277079) (lf 15436914790)) (node (lf 1220629) (lf 13691871370) (lf 3178857) (lf 1220629)) (node (lf 106113677861009) (lf 66526963769431) (lf 10469998620) (lf 106113677861009)) (node (lf 1360113478899417102) (lf 68727060930637) (lf 126456051843126) (lf 1360113478899417102))) (node (node (lf 11476787339) (lf 68723839311901) (lf 3326245) (lf 16643981418)) (node (lf 118209782145159) (lf 15906611405) (lf 3309943) (lf 118209782145159)) (node (lf 1876149) (lf 1810525) (lf 16643981342) (lf 1876149)) (node (lf 62126769446959) (lf 7852679219) (lf 16643981370) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 1876169) (lf 3440961) (lf 43433863553039)) (node (lf 32437673615379) (lf 62128917192721) (lf 9664315408) (lf 32437673615379)) (node (lf 7046832169) (lf 1908965) (lf 15436374118) (lf 7046832169)) (node (lf 132503030833297) (lf 942135) (lf 786499) (lf 132503030833297)))) (node (node (node (lf 1105927) (lf 16711606453) (lf 3326211) (lf 131955757547606)) (node (lf 1204243) (lf 13490512009) (lf 3539279) (lf 1204243)) (node (lf 35736342749209) (lf 1761367) (lf 10201481240) (lf 35736342749209)) (node (lf 11879686315) (lf 136904835915945) (lf 131953073193006) (lf 11879686315))) (node (node (lf 92919001391241) (lf 1414163272303001642) (lf 3490077) (lf 933989)) (node (lf 99516339658901) (lf 7315497035) (lf 3359083) (lf 99516339658901)) (node (lf 319523) (lf 66526963769417) (lf 475166) (lf 319523)) (node (lf 792729753094504590) (lf 130307430383788) (lf 136351656640566) (lf 792729753094504590))) (node (node (lf 9887797121270329483274) (lf 1581121) (lf 3359023) (lf 16643981426)) (node (lf 10330573015638421454868) (lf 1504246261309030414) (lf 3219847) (lf 10330573015638421454868)) (node (lf 100617059377319) (lf 14832803997) (lf 12214255651) (lf 100617059377319)) (node (lf 62126769446953) (lf 68727329415221) (lf 117660629778496) (lf 62126769446953))) (node (node (lf 96216999387275) (lf 125358554317000) (lf 3547567) (lf 96216999387275)) (node (lf 1286173) (lf 131955422757064) (lf 131951059927056) (lf 1286173)) (node (lf 15637749927) (lf 7047274535) (lf 933923) (lf 15637749927)) (node (lf 1466419) (lf 13798705061769037660214) (lf 16107044931) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 12282306713) (lf 3547567) (lf 827488)) (node (lf 10134659219) (lf 15638143177) (lf 3277145) (lf 10134659219)) (node (lf 53330676293663) (lf 119311441748167) (lf 100066027552796) (lf 53330676293663)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 12214288438) (lf 12685025453))) (node (node (lf 1006739467) (lf 1548349) (lf 3440927) (lf 1876092)) (node (lf 17044108140563) (lf 7315628109) (lf 3285391) (lf 17044108140563)) (node (lf 1466531) (lf 136903762043093) (lf 14362001438) (lf 1466531)) (node (lf 96768768655502) (lf 1657386792527724592) (lf 639034) (lf 96768768655502))) (node (node (lf 112710479093899) (lf 175926222913568) (lf 3359035) (lf 112710479093899)) (node (lf 14563877015) (lf 62127843434573) (lf 3539325) (lf 14563877015)) (node (lf 127005875364007) (lf 1585320401323032608) (lf 1335363) (lf 127005875364007)) (node (lf 132503030849709) (lf 136355885383860) (lf 126456722931776) (lf 132503030849709))) (node (node (lf 1187857) (lf 127008023044231) (lf 3260741) (lf 1187857)) (node (lf 85837127663781805736230924) (lf 14430134419) (lf 85772107743256) (lf 85837127663781805736230924)) (node (lf 1908905) (lf 127558852821158) (lf 1335420) (lf 1908905)) (node (lf 7852236853) (lf 16712016089) (lf 827470) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 1711436585126035516) (lf 16643981390)) (node (lf 88520417992845) (lf 7047028807) (lf 3162443) (lf 88520417992845)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 105563317338136) (lf 8117414157133615890572)) (node (lf 90067113590792198824411146) (lf 66528037642281) (lf 11677581358) (lf 90067113590792198824411146))) (node (node (lf 10134610055) (lf 16711590041) (lf 3326221) (lf 933984)) (node (lf 12013756563) (lf 12175202411205714526218) (lf 3490145) (lf 12013756563)) (node (lf 88521223381137) (lf 118761685827734) (lf 131951865233436) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 1630361895557480490) (lf 12214599734) (lf 8707709976289488486540))) (node (node (lf 9597722763) (lf 68723570860061) (lf 3227941) (lf 15436054630)) (node (lf 118207768879239) (lf 14832771277) (lf 3539313) (lf 118207768879239)) (node (lf 1876137) (lf 14832787611) (lf 868382) (lf 1876137)) (node (lf 35737416622121) (lf 132506990543024) (lf 868410) (lf 35737416622121))) (node (node (lf 1171471) (lf 11953940565911115726914) (lf 3350935) (lf 1171471)) (node (lf 1269787) (lf 62127843434513) (lf 95667175669776) (lf 1269787)) (node (lf 8486322021408760414342) (lf 893029) (lf 1335392) (lf 8486322021408760414342)) (node (lf 132503030849681) (lf 991287) (lf 12885917760) (lf 132503030849681)))) (node (node (node (lf 1335435) (lf 100617260679318) (lf 3227907) (lf 15369683030)) (node (lf 7674638256168252850316) (lf 14027399367) (lf 3408207) (lf 7674638256168252850316)) (node (lf 1318945) (lf 14832836821) (lf 15369175064) (lf 1318945)) (node (lf 1417261) (lf 132506789404873) (lf 15369355310) (lf 1417261))) (node (node (lf 13355901063) (lf 16711491737) (lf 3424537) (lf 1876074)) (node (lf 29138736029715) (lf 1679437) (lf 3211625) (lf 29138736029715)) (node (lf 88521156264080) (lf 53332287348761) (lf 1335326) (lf 88521156264080)) (node (lf 1360113478899384334) (lf 110016382146554406048989228) (lf 12214681654) (lf 1360113478899384334))) (node (node (lf 13624270987) (lf 95509714816837451367415836) (lf 3162407) (lf 16107061360)) (node (lf 819738705199775878) (lf 8707854109071898132620) (lf 3424633) (lf 819738705199775878)) (node (lf 1026919682631073954) (lf 68725987057749) (lf 1015838) (lf 1026919682631073954)) (node (lf 62125695688721) (lf 7718330419) (lf 1015866) (lf 62125695688721))) (node (node (lf 43432789794827) (lf 1745101) (lf 3473729) (lf 43432789794827)) (node (lf 32437673615371) (lf 101553901283135817486237712) (lf 117657408552976) (lf 32437673615371)) (node (lf 11879653543) (lf 1941733) (lf 1335402) (lf 11879653543)) (node (lf 106114751733905) (lf 843863) (lf 1876035) (lf 106114751733905)))) (node (node (node (lf 4764803079) (lf 12953510057) (lf 3350935) (lf 14362230870)) (node (lf 1543675923) (lf 14564335817) (lf 3211601) (lf 1543675923)) (node (lf 53328528793625) (lf 5973401671) (lf 136349643374616) (lf 53328528793625)) (node (lf 12684992683) (lf 136905372803273) (lf 11677876270) (lf 12684992683))) (node (node (lf 110511187435657) (lf 1414163272303001626) (lf 3522845) (lf 1876082)) (node (lf 117108525703317) (lf 6241787981) (lf 3391851) (lf 117108525703317)) (node (lf 352291) (lf 53332287234073) (lf 12885426206) (lf 352291)) (node (lf 96768768688294) (lf 1974385) (lf 12214829110) (lf 96768768688294))) (node (node (lf 9887797121271134789642) (lf 175926223011888) (lf 3457327) (lf 1015922)) (node (lf 10330573015638421438472) (lf 1504245711217672206) (lf 3375485) (lf 10330573015638421438472)) (node (lf 127005338443943) (lf 14832738461) (lf 12215148598) (lf 127005338443943)) (node (lf 62126769446929) (lf 68727597867061) (lf 12885688384) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 1630279) (lf 3178821) (lf 96216999387271)) (node (lf 33537051025429) (lf 114912656949392) (lf 9664610320) (lf 33537051025429)) (node (lf 1450153) (lf 6912794663) (lf 1335410) (lf 1450153)) (node (lf 98968060313746) (lf 2039929) (lf 933955) (lf 98968060313746)))) (node (node (node (lf 4764917767) (lf 16711606441) (lf 3383707) (lf 1876064)) (node (lf 14161191059) (lf 14564270217) (lf 3318163) (lf 14161191059)) (node (lf 53328528777241) (lf 119311441649815) (lf 10469457948) (lf 53328528777241)) (node (lf 15906250925) (lf 59930564976683) (lf 105565330604086) (lf 15906250925))) (node (node (lf 2885787659) (lf 35738222026805) (lf 3473695) (lf 15435907174)) (node (lf 17044108140551) (lf 7315496973) (lf 3375473) (lf 17044108140551)) (node (lf 1859747) (lf 136903762043081) (lf 786462) (lf 1859747)) (node (lf 96218677297294) (lf 1657386792259289136) (lf 14362001466) (lf 96218677297294))) (node (node (lf 112711552835723) (lf 106115489988768) (lf 3391803) (lf 112711552835723)) (node (lf 10268876937) (lf 53331750412361) (lf 3383707) (lf 10268876937)) (node (lf 127005338427527) (lf 1585320401054597152) (lf 639011) (lf 127005338427527)) (node (lf 97318524493969) (lf 134705476960436) (lf 12885770304) (lf 97318524493969))) (node (node (lf 44531361898509) (lf 117661167575174) (lf 3293509) (lf 44531361898509)) (node (lf 6936696433977169445004) (lf 6241853525) (lf 10200793112) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 1044962122311188646) (lf 100067235512366) (lf 15637749897)) (node (lf 1482931) (lf 136905574121688) (lf 15435874382) (lf 1482931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196e0e781d70b05 0x196c27381cd09d5 0x196e17182d089cf 0x10e232ec29704e9) (w 0x197e234843989be 0x11a2288c3390a21 0xce4289466189be 0x11ca331c6510c4a)) (q (w 0x199612e8473883a 0x144632285110c41 0x110412e841b08e1 0x133e26884ce8ccf) (w 0xd7a334c4df08a9 0x10e4250466b823a 0x1172337c10d0cdb 0x198422a445d89be))) (q (q (w 0x19c626f84be8cc3 0x12fa339c41d0885 0x73412e46758cd2 0x115c261843e8cef) (w 0x19ee12085268cf3 0x19f61f283f30b69 0x19f430c83e70b49 0x19fe0c181ac8cfb)) (q (w 0xf12340c46904b9 0xe2341c3c90592 0xa5c19340238046 0x3040864685851e) (w 0x11742344687822e 0x1a2e0ae837c8d13 0x160c2cf85dd071a 0x432346c5e50bc2)))) (q (q (q (w 0x128a347c25b0cbe 0x129a348c4d909b6 0x1a5623886938952 0x124a248c4c30921) (w 0x19b41ae44938952 0x136426d846a8d2f 0x117e26d845e8d33 0x15f4009469b8876)) (q (w 0x156e2ad80128d3b 0x115a2b3c5670025 0x11bc0d784578832 0x107c22a81ae8d3f) (w 0x11562ab8012883f 0x97a22dc41d08b5 0x57410741d983b2 0x136626d84d88aaf))) (q (q (w 0x53a20dc41b0881 0x99a220c60f0ac6 0x15f40a7456388ee 0x105c226457d8c7a) (w 0xbf419244178282 0x17941f085e2889b 0x17541f585e28c1f 0x1a7e34f825a8c7b)) (q (w 0x1284350c4df0919 0x194a352c2d50d47 0x10fa353c647071a 0x1842354c2d50922) (w 0x432355c615071a 0x5740df46a98d52 0x90c120852c8d5b 0x14a412085ca8a5b))))) (q (q (q (q (w 0x199e333810c8d5f 0xc922a9c5530025 0x4e40b242fb85f6 0xfbc1f4861682cb) (w 0x1514075852487df 0xa741e446b18b8a 0x106426046b3852e 0x12d235bc3bf0d6b)) (q (w 0x60c11c44b589be 0x1a6412c44df848e 0x1aee17c82748d73 0x8da35ec36f0769) (w 0x1022344c2590d12 0x1422286bf89a6 0x198412d46c18282 0x102400246c3835a))) (q (q (w 0x6540c644098816 0x17340c185988817 0x107620e84628d8b 0x1232231c45d09ad) (w 0x1064237448d8ce2 0x136c25b44198982 0x130633a81ac896f 0xa9c23b84d3090d)) (q (w 0x72c27a42a784ce 0x121e0d481cd0b2a 0xef2338c3ab080d 0x91c29046758756) (w 0xb401883288a43 0x1b260fa820e8d8f 0xf7a365c1830b71 0xffa366c3ff0406)))) (q (q (q (w 0x11da367c38507a2 0x11de13380050d7e 0x1afe02d825301fd 0x1b461ff83710d99) (w 0x962262c4a90989 0xb341da46d3849a 0xc8418f8312876b 0xc7e1d583a08627)) (q (w 0x9601282950071 0xe341e4417b82f6 0xf0c0cf83b4852b 0xec413a43b58792) (w 0x1ace35983c50dab 0x42c336c66d06bd 0x1b6607581088daf 0x24c04780210071))) (q (q (w 0x129e26284a68043 0x13161af86a305a1 0xee2336c66d0211 0xe441be46db85c6) (w 0x1204133439182b2 0x1a6634c84068903 0x1b76121812304b2 0x1b4a36fc2810645)) (q (w 0xc92370c4ab08e6 0xd6a017c323005e 0x12341dc46e18dc2 0xbe01786de8dc7) (w 0xdf236fc2e30779 0xdf2372c39502e2 0x11ec133415982b2 0xdf4018827e88f7)))))) (q (q (q (q (q (w 0xe341ff46e786f6 0x11fe23f82668dd3 0x11d405d84430219 0x1a96352835e8887) (w 0x1012375c33d005d 0xe341e146ed88c6 0x8e0b980228ddf 0x58a0b9c13d03ed)) (q (w 0xdc41ef41638272 0xd8609f836083ef 0x6320c5c13b0315 0x4e40b3418d8276) (w 0xdc61b883dc82cf 0xeca1cec36d0739 0xdb41cd43b386de 0xf7609d840a8737))) (q (q (w 0x9e21c4c3650711 0x98c154427984c2 0xe2e1b2838a8553 0xeba1ecc36907b1) (w 0x4dc0c3436786ce 0x54e09a8152826f 0x120c3c4130009 0x103400243af882a)) (q (w 0x102e207800487bf 0x502002c4110009 0x111c0a0440d888a 0x10462248140881f) (w 0x99a0a0c44b0281 0x11f4133441388f2 0xfd626683f484cf 0x10ba20ac4db0865)))) (q (q (q (w 0x130c214442f89a2 0x10ce25484348853 0x10da218c4750861 0x134c215443588ea) (w 0x10de269844e8857 0x104a1efc4d507bd 0x132c205441389aa 0x103e265840e8817)) (q (w 0x12222c4cb08f5 0x12f42084005897a 0x99e25e82668823 0x11fa0c3c49f030d) (w 0x119c2114447893e 0x109e23384268847 0x4a1d7c467075d 0x4fc00941398272))) (q (q (w 0x4ee09d8012827f 0x4a09ec13d0025 0x157400941438286 0x112e2b480128893) (w 0x4a227c52f0025 0x15dc00944678ada 0x11e62b9801288eb 0x4a23dc57b0025)) (q (w 0x2c0a740138ade 0x3e007814e8017 0xd82008c011029d 0x118c201414f86d6) (w 0x3c005813c86c3 0x11fe20c83bc88fb 0xf0c1e4819f0d79 0x92e1258416893f))))) (q (q (q (q (w 0x96a254c25304bd 0x11fc12d44bd8d32 0xed61c683b488ff 0xf241d481c10979) (w 0x96225ec38d0786 0xea41e344c388e6 0x133632f82588997 0x12c2268c0bb064d)) (q (w 0xeac1dc44d3888e 0x136e1c686e689ab 0xefa297c20d0649 0xdf22aec25d0832) (w 0x6c13c4569841a 0x9ec1c7837a8037 0x15be13d837a8adb 0x6e169801b05a1))) (q (q (w 0x97a168c1f30791 0x3cc2a945738256 0x16641f085968aa7 0x15ee00082788aef) (w 0x1666202869106b5 0x197e1c1829306f9 0x42234cc27d064d 0xe3c24f46f18d2e)) (q (w 0x9ac36646f384d2 0xd5c1aa82748deb 0x1bde26184aa86af 0x12f625e82d906ba) (w 0xe2a37cc2930d99 0xc741a544d389a6 0x1b9c13782c30d9a 0xdec37983c3093e)))) (q (q (q (w 0x101a161c14f071a 0xd4c123835d0d22 0xdec0188162893f 0x7fc0b9469186fa) (w 0xed42ca46fb841e 0x163c16c82e3076b 0x127c1ab851a8dfb 0xa941c581370506)) (q (w 0xc7c1d184b308a6 0xf541e58417081e 0x1004203816d0322 0x163c1d583b9077a) (w 0x128425a85510b1a 0x128c26c84a50d6a 0x9d209bc34d06ba 0xcf413a4191872e))) (q (q (w 0xe4c2b74283867e 0xc7e0668698854b 0xcf61bd82910dcd 0x1642207c3eb0b11) (w 0xb1c32e445387d2 0xe5c36642c7861e 0xe4c366455184d6 0x44428d835506ae)) (q (w 0xbe429743558b1e 0x1b34373837d0d22 0x14be1c685510dca 0x160c2b7c24304b1) (w 0x15dc26384730436 0x1976258838a8b23 0xef4146816d09a5 0xd442c085910772))))))) (q (q (q (q (q (q (w 0x16341ae835f069e 0x15fc1b983f70b0a 0x15dc2cd82e307da 0x884280416d8b2e) (w 0x15a419244d3822e 0xee41c286cd05f2 0x134c0b684a50d6a 0xfac2c483ed0afe)) (q (w 0x163c297859505c6 0x16541d585970aee 0x15dc2cd858f0a5e 0x134e078855282db) (w 0xb641a982c30a36 0x166c2c7835f06b6 0x154e121825a8587 0x11cc2a9821b0b05))) (q (q (w 0x16040e082c30956 0x45c1f6857f0d06 0xa0c1a0827d0a02 0x163c1c6833d06f6) (w 0xcac2bb859b0b2e 0xb0e2c9814f02da 0x45c2808341081d 0x134c1a5440f8aee)) (q (w 0xc7413e84c50546 0xe1428d837b04ee 0x16242c083b9093e 0xd7c25283eb0d6a) (w 0x165417183ab081e 0x165c0b6832b0586 0x114c2cd8593029e 0x5b629885970b16)))) (q (q (q (w 0xb40b8820d02c5 0x16520b1c32706fe 0x1bf42978355026e 0x15dc1fb858f06e6) (w 0x166c2c9814f0b2e 0xed20b8c59708a6 0xd042808117026e 0xdcc37e83eb0b12)) (q (w 0x166c2c9857707ee 0x5c4229858f058e 0x14c42c5816d0b2e 0x9ac14c86cc826f) (w 0x100436783b882db 0x128c26c84a50d6a 0xb0e35c840482e3 0x40218ec23d0985))) (q (q (w 0x48c1af435581e6 0xed6349835e86ff 0x105a207c2e309a9 0xf62229c1d103aa) (w 0xc041ecc4470992 0x7f6203840103fa 0xd7a180c6650955 0x161a200c3b9094e)) (q (w 0x29409c4137826e 0x474299402d805a 0x13261a986e08987 0x168a269c4190ce9) (w 0xe241fd450180e6 0xfee33081ac8713 0x146e07680ef075d 0x1032297c24904b1))))) (q (q (q (q (w 0x502206c1c3038e 0x11520a0c1c3038e 0x2c2d58011001e 0x15a603b81bc8a63) (w 0x6fa2bbc2fd0651 0xdf21eec1bd07ba 0x1a8c169458182ae 0x14c62d585308b0f)) (q (w 0x162e29981170b4d 0x14c2254c1e90951 0x82128c25304a2 0x1636049817f0542) (w 0x168a0b3c17502cd 0x55c0db417585c6 0x88c11485308b1f 0x137c23186708b23))) (q (q (w 0xb41934463848e 0x60c260402d8646 0x28c09e44c18cea 0xc9414882808147) (w 0x164e17e813d8652 0x134e0eb84d30aa5 0x6fa2cac2ad0695 0x6aa0dfc13b0272)) (q (w 0xa4c19341ab8cc2 0x109402a459b853a 0xac1c1440b8816 0xe341be40298052) (w 0x19860a886c8884b 0xf7e1ef845102a5 0x1146036807309c9 0x114429d806909d9)))) (q (q (q (w 0x139617383be88a3 0xd7a200c2e30801 0x148a2c3c2e30b0e 0x1ae62de853b01d6) (w 0x17242a480eb0a4d 0x1b3e1a9835a8d93 0x14da370c2e305a5 0x178a37ec5d300e6)) (q (w 0x11d237fc4f703c6 0x1c0631b800f0016 0x2c09d8139036d 0x156a381c011001e) (w 0x176c005800f0022 0xf2416486bc8e0b 0x197c13f46bd878a 0xb94176860284ff))) (q (q (w 0x14ac19c84fc8e0f 0xe6e2cd839a89fb 0x151a2cdc15b041d 0xb8c1ae47098756) (w 0x1c361c683c48e17 0x14ca180c30106b5 0x9d2387c54b07da 0xa741ce471185e6)) (q (w 0x8e214ec3fd02fa 0x19a422e81ad0082 0xc401640418306 0x113e065844e8e27) (w 0xa4e1918293005d 0xcbe28a832f0c4d 0x1c560de804d036d 0x54a38bc3990d79)))))) (q (q (q (q (q (w 0x12bc21b84130006 0xd940b5838b095a 0x5d60ba85b08007 0x7be0f481ef0a61) (w 0xd7a1b2c11b0b4d 0xd9429944af85c6 0x164610c859086cb 0x166a23ec01108f9)) (q (w 0x9b42a8459b819a 0xda61b483d88aa3 0x1aca0a2c1450e2d 0x56c37d43d98296) (w 0xc41bc81668d67 0x182417284fa82cf 0x138c172852289f7 0xdb41b783c489c7))) (q (q (w 0xdf432f839c8e2f 0x13c417385fa873b 0x6fe00881be89e3 0x2c007801108f5) (w 0xe0a38dc63b0e33 0xa8401c427f84fe 0x3c008813e8543 0x4e209fc36b0016)) (q (w 0xc2c0fb41398022 0xc2e03585a283ef 0xeba208c41108c9 0x79c0dd4465817e) (w 0x1c7e22984808e3b 0x1532227c59b089d 0xc6c086459b87c2 0x44005813a8637)))) (q (q (q (w 0x1a461c686908277 0x190a390c181036d 0x1c389472387e2 0x4400584668e27) (w 0x1c02392c62d001e 0x1cc33747018022 0xb5a394c70b0e4f 0x1cc2fd472b80e6)) (q (w 0x73412d472d8a7e 0x1cc608a82588e5f 0x5ae1ba816b0715 0xdd60e580690ccd) (w 0x1cce1f683f30c2d 0x121e24384e70bc1 0x14f2273c1e304bd 0xd3c2234735823a))) (q (q (w 0x926124824a8e6f 0x92e1a8834f0901 0xd7a39bc3510e6d 0xee617583b9051a) (w 0xd441a782e3054d 0x1a4c33886750772 0x11bc23884d90d6a 0xa9e1d5825b08d6)) (q (w 0x9e2338c3af0495 0x102239cc3af090a 0x66c35e473b81de 0xa2c23b46bd8e1a) (w 0xf418280970032 0xd6c1ae84050576 0x3ec07c810b0212 0x10cc20d869309ae))))) (q (q (q (q (w 0xd4c11b846108ba 0x1c7a00cc24701d6 0x3ac11b403d85d2 0x3e62bd82a8812f) (w 0x19ac1e8832b0dd1 0xf241d482d90806 0x184430a86ab0e1a 0x3b6076873a846f)) (q (w 0x6ba145c7330b49 0xf8430b42bb8382 0x1cdc0a043058c32 0x85410f8440880b) (w 0x78410a84408867 0x126c19d444183ba 0xa9c1d244778826 0x12d40c183ab0082))) (q (q (w 0x90c0e6825b08d2 0xf241d881908083 0xbc43884191878e 0xc121d2c191054f) (w 0x8da220c28b0882 0x11c426c869307d2 0x8de121860b08d6 0x90c2208259076e)) (q (w 0x185c18285bf0c36 0xeea220c53d0b12 0x12041ea838508a6 0xd3c20183b90d16) (w 0x1ad4349861106a2 0x11c41f786dd09b2 0x964285846b08de 0x158430685eb0442)))) (q (q (q (w 0x185c14585bf0486 0x53c2c483050c16 0x185430d86130756 0x1a427743b98882) (w 0x19a40e081ed0cfe 0x10cc12c8469046e 0x16fc30d82430516 0x184c30a8617060a)) (q (w 0x14f430980410772 0x182c2df860d0bd6 0x1cd42ea83b90c36 0x56211bc60b0baa) (w 0xbcc1e4415982fa 0x1994263417d871e 0xfc0c9840a85e7 0x101c05e80bf057e))) (q (q (w 0x136436c80fb0472 0x128c3398435083a 0xfe07582470956 0x3ee1f283eb0ca9) (w 0x181a0c9c66f06bd 0x19e40d842bf80d6 0xfa432243b9821a 0x1a8418d82d48817)) (q (w 0x10ce25584a10ce6 0xd7c18c83170d51 0x104412743178866 0x68c0ce870c849f) (w 0x1046044871c8633 0x10ce2d6838d0b61 0x1c1c27682e309e9 0xe061ca8380886b)))))))) (q (q (q (q (q (q (q (w 0x4321cac5010a65 0x5540de444180e6 0xf8428a415583be 0x126e1f0863a83bf) (w 0x1c0209dc00f0275 0x1b436144a38c6e 0x73436f406d8396 0x13d61f4862089df)) (q (w 0x129e38584a70db5 0x13da280c3e109f1 0x924125450b87c2 0x15ee1a985288ac3) (w 0x19322c4c19b0e19 0x82c20f45a58d8a 0xf84302420b88d2 0x16fe07d8304883f))) (q (q (w 0x175630083ab0c05 0x190a2f5c6950e15 0xfbe1f7861107d6 0x158a305c3e90bb9) (w 0x65409d460d8856 0x441f68474832b 0x46298800b001e 0x14c61f683e90b59)) (q (w 0x16b629887230b65 0x137a308c0eb0215 0x1964295854d01d6 0x60c32444df8b9a) (w 0x1cc29a46138b92 0xfa431f46198b7a 0x180c0e784ec8c37 0x47408b850689db)))) (q (q (q (w 0x47409184fe8c43 0x142419c860689ff 0x18fe1f0854a8a13 0x6bc1c3813507bd) (w 0x4d61f181cf077e 0x13821c3c3390b99 0x142417284f90672 0x19621efc35b06ba)) (q (w 0x1412270c5190672 0xd4c2954387870e 0x148c1a986088a0b 0x141628286588a33) (w 0x198a291c1a50119 0xd6c1ae850905c6 0x19262ea86088c8b 0x101a337c3e10945))) (q (q (w 0x2e22eac6090baa 0xc4607f81030622 0x64a33cc21b01f5 0x1ae234ac451086a) (w 0x1aa6086810900e6 0x1a417681cf0981 0x6bc16a84ec8d57 0x1a0a276c451086a)) (q (w 0xd0c13a832706f2 0x1a0e0a5856d03d6 0x198c32686ab09f1 0x1ae61c384e10672) (w 0x1b16129805b0209 0xd0a254c12b0951 0xfa432a46dd84de 0x1c6a288c3390a22))))) (q (q (q (q (w 0x344288466f8cde 0xf841f186428a23 0x137e26f864c87c7 0xf8428c82e30c9d) (w 0x128426f864506be 0x1aa421d843908be 0xc4c36a83c68c87 0xd7c05681eb05b2)) (q (w 0xdc405d80d50cde 0x14241ac82d48627 0xdb41c182770626 0xd34068837d0ada) (w 0x50c07986c486e3 0x2b427d835309c6 0x144406a866f06be 0x12841ef834d06e2))) (q (q (w 0x10fc21c842f0922 0x32c066810d087a 0x45c06885bf08a2 0x8440a7821b0176) (w 0xd341894371841a 0x10e421784a106b6 0x19bc25486a9087a 0x137a189c0bb022e)) (q (w 0x1cc254810d0d36 0xc4c19c85090e32 0xdf432f838306da 0x53c05d811701a2) (w 0x117c1f184de8627 0x19bc25486a90876 0x2ec08b85bf0626 0x834108821b06e2)))) (q (q (q (w 0xdc606886b88627 0xf7e05d81170d2a 0x138e32184a90cdd 0x1c6439484a90a09) (w 0xce428486630c76 0xf7c08b80d109c6 0x86c05d82110626 0xf7e079834a8627)) (q (w 0x138e30282e509ed 0xd0c187826f0b29 0x2ac19483250522 0x1bec107800d014e) (w 0xca41bc83c88523 0x1a0c13782f905ee 0x15b4068866f03d6 0x127c29442f7829e))) (q (q (w 0x137c1f085cb0cae 0xea41af84ab083a 0xcac16883c505b2 0xbe4194832506f2) (w 0x34433786830952 0xa4417b81f3029e 0xf6217bc0d10422 0x1b1c0f58327060e)) (q (w 0x5941cd866f0062 0x844182829105ee 0x19e4189821b0352 0x14aa018c0d1022e) (w 0x15e431c86590032 0x193a00cc5cd0bf2 0xb8c28c416587c2 0x14120f5c35b06be)))))) (q (q (q (q (q (w 0x5961ad81eb02ca 0x1964282803f0a55 0x45c2e685f90af2 0xa46039858683d7) (w 0x169413081350a15 0x6c427686130086 0x1ad4085839d02a2 0x129422d86730d42)) (q (w 0x2f405f84ab0942 0x114421a869506be 0x6a40a7820706e2 0x4d608b821b0062) (w 0x195c2948353007d 0xf842fb85cb0aea 0x141201fc11703d6 0xfc32281650672))) (q (q (w 0x1f4108866f0952 0xc406881170436 0x1aac3284135826a 0x173432c84f90c9a) (w 0x4d4018821b07c6 0xd6c1f1850482cb 0x1414231864c83d7 0xce433184fd01d6)) (q (w 0xfc0f5838709c2 0x1f4108866f0952 0x86c018813502ca 0x1952018c11701a2) (w 0xc201fc3e30816 0xb8c0c94031842e 0x107c303413580e6 0x64e1f0865082cb)))) (q (q (q (w 0x18120f5c3e90c81 0x4e217bc5ff07d2 0x153209cc00f0016 0xc6018821b0c7e) (w 0x145a182c3eb0a79 0x864018821b03be 0x23c14d80388063 0x5fc15041df8116)) (q (w 0x6a60d4848682ff 0xdd20b6c26d02d9 0x52c0c841198232 0x9b60a583a48323) (w 0x9b20b6c29702d9 0x484264426d83da 0x4ee0cd813a852f 0xe7214dc3ab0c45))) (q (q (w 0x94c0ec42a182ba 0x94e13b84d083b3 0x18a200cc0190c51 0x189a183c1370062) (w 0xc4e09b803107c2 0xc4c1a1c14f0541 0x25a1b8c03f042e 0x85c1a14097848e)) (q (w 0xdd41b8830686eb 0xc4c1834371807e 0x53c0148078860f 0x65c1e3825f0112) (w 0x85c10887030276 0x5740db81bd0e2a 0xc1c0f28717007e 0x17c167408986e2))))) (q (q (q (q (w 0x846065844c80bf 0x85e0dd819903bd 0x14da12fc0cb0b25 0x4c2183c62109fe) (w 0xc4e048808d00b2 0x2ae10780ab0df5 0x96a1b8c2e30ba5 0x106433b41ab8356)) (q (w 0x96e0e683f9077e 0xcac1968325046d 0xdd60398602865b 0x1c721c3c11d0a99) (w 0x14bc202439b80ea 0xbe187802e873b 0xc3e2a1811d0bb5 0xd2a1d2c1c10e29))) (q (q (w 0x16521e2c3dd00a2 0x1c821ecc00d0142 0xe3419e44058382 0xdf40b78144867b) (w 0x8c20b7c691071a 0xdf637486e507b6 0x2e21edc63304e9 0x9c193440b813e)) (q (w 0x304394402b8056 0x1c242a4441f822e 0xa6e14d8624889b 0x5f2228c1e70379) (w 0x4ac273417d83ce 0x121e33d85e088c7 0xe02254c15f0ad1 0x57c1c1438182ae)))) (q (q (q (w 0xa6c315415f84fa 0xbe184802e8537 0xc2603581d70ccd 0x48629381210c49) (w 0x169a1c3c3870c51 0xfb432a44c38986 0xf842da44c987ce 0x1532268c4c90b66)) (q (w 0x7d434440198032 0x1c0a26fc15d041e 0x432270c22b044a 0x3ac2e544ed80d6) (w 0x30430282e30de2 0x189c38785290a2a 0x43c103812b025a 0xef41cf864a825b))) (q (q (w 0x82c33344fb835a 0x1322105c1cd0cee 0x47431344fd845a 0x82e039820a89ff) (w 0x1a22284c3530cad 0x3ac26686d90412 0x8262e585290d5e 0x11cc285c56f0cad)) (q (w 0xc9c13b82d5092a 0x132439983410c0a 0x1ac2e584fd0bc6 0x13dc271870f0c0a) (w 0x43c10381270c4e 0x13f410485e28a23 0x36c288854b0413 0x94c16a40db821e))))))) (q (q (q (q (q (q (w 0x1ba410181f684a7 0x11d402581b88a23 0x40408380a9032e 0x11d403a808a8153) (w 0x12aa04fc09f01be 0xd1c1ae80ff063a 0x18404f80a9069a 0x15740e081d709ee)) (q (w 0x8241ff838502ce 0xb8c06d87330682 0x13f42f1820b026e 0x132411780110c0a) (w 0x14443278637040e 0x13242d687330682 0x1a640fb82070e1e 0x1ccc1a08325064e))) (q (q (w 0x89c10384c90b5a 0x17ac327409f8992 0x16b426484bd04b2 0xd52054c605040e) (w 0xd341a9852900b6 0x2a412185ca82cf 0x8bc06c801102ce 0x13241038637044e)) (q (w 0x11d406d84fd0bc6 0x1ccc04f80c7018a 0x2a602c8100813f 0x27e32b809f0c4d) (w 0x178c04f84ff0e1d 0x195a04fc20709fa 0xd7433583370ac2 0x12841e4873105b2)))) (q (q (q (w 0xe340e081c708d2 0x110432786670872 0x17dc31a820b00e6 0x81c2d684c90aea) (w 0x145408a80c10c0a 0xdf2062c627013e 0xb241418275029e 0x5f40f3870d0792)) (q (w 0x1ccc2648637071a 0x31409b809f04aa 0x31e10385ad0e1e 0x2b407b81050a51) (w 0x10c439880d5047a 0xb2c07384ab08e6 0xa0c163866d06be 0x1ccc26486370656))) (q (q (w 0x27c28a81150182 0xcc05780d2815b 0x12042118453075e 0x1bc0388333066e) (w 0x10bc34986870cd6 0x11a423684710872 0x75417181150182 0xccc19b8480815f)) (q (w 0x7ec04c86c081b7 0x1a1c06a806f00e2 0xd7c25586730862 0x195a07bc0c10cda) (w 0x5f606d81678492 0x754057873101ee 0x15d42fb863503a2 0xb8c04f8515022a))))) (q (q (q (q (w 0x65e15786050c4e 0x1a4c335832b0d99 0x9742ae8471070a 0x132431b826f032e) (w 0xb8c04f8515022a 0x19720cbc6050c4e 0xcdc118844702d2 0x19ac10182bd0666)) (q (w 0x1a4c1ff83bd0e16 0x11bc23883850d6a 0x45412a825d0aba 0x59c398416985c6) (w 0x7542ba80af01b6 0x18dc0cb828302d2 0x27c28a86270e66 0xfc426483e70c0a))) (q (q (w 0x2be31a85f7040e 0x92c1d6817106b9 0xad436d41678492 0x129435086b50036) (w 0x6a0b8c2e30942 0x1c2c15982bd0dc6 0x1214259838b02e2 0x59c32b401b85c6)) (q (w 0x4540ea82e30e62 0x18dc14181690aea 0x1454313864f0e66 0x13241f38605013e) (w 0x18d42fb820707e2 0xcc04c80d282cf 0x4240378071075e 0x11b421c842f0d0e)))) (q (q (q (w 0x6c211816708d2 0xfcc2ba8337015e 0x5a40ea81150182 0x1ccc31b81970506) (w 0x181404f85150c4e 0x81c1f884c907ce 0x6e32786350bee 0x3dc25584730e61)) (q (w 0x7440ea801b06be 0xb8c0cb828302d2 0x18dc03e80c70c9e 0xfc42ba85f70c6a) (w 0x18141f387330992 0x189c04f8515022a 0x8c200dc2070e1e 0x9dc37483810406))) (q (q (w 0x12441e482d5015a 0x193c21f81c1071a 0x1ac18484ed0cce 0x4dc00d84f709c6) (w 0x95408a8627018a 0x30430285ad0992 0x27c28a82070e1e 0x9dc0a7837a8037)) (q (w 0xe3430282e505aa 0x189c10385ad0992 0x44c086843f0922 0x1454060860500d6) (w 0x1044273406f813e 0x4ec18c814f0d22 0xb4438682250022 0x8ac03784f703e6)))))) (q (q (q (q (q (w 0x16b42648637071a 0x9bc17a406f840e 0xbd204cc16d0d9a 0x1c3c00d85e300de) (w 0x12a40ef40ad840e 0x19c03981370dfe 0x120c07c40af89ee 0xcdc22284130912)) (q (w 0xb4c385835f069e 0x1244250840f05aa 0x43421f84390d6a 0x15ec09640c5822e) (w 0x31405780c78256 0x2b415782cb0c4e 0xb640b68099070a 0xfc42fb86350c6e))) (q (q (w 0x1454060860507e6 0x1c3c037864f013e 0x16b4264822b09ee 0x195c00d85e3040e) (w 0x12a410b84e08133 0x19c03981370dfe 0x2b627b85e30c6e 0x86010858d0de9)) (q (w 0x1bfc27384e10342 0x2be27b85e30c6e 0x14a43138353083d 0x89400840c580c2) (w 0x18dc01080c50023 0x193c04f85150c0a 0x81c264822b00de 0x7a400840218cae)))) (q (q (q (w 0x132411586370042 0x2bc09b4021840e 0x8ac27b809f0042 0x189a010c5e30992) (w 0x195c04c8021018e 0x6c2f1806f0c9e 0x8627b82070e1e 0x4ac09685090a51)) (q (w 0x1bfc0de8157015a 0x1a1c2208067026e 0xb8c1af84ab0ce6 0x841958627022e) (w 0x18142d684c909ee 0x193c04f85150182 0x1c3c00d85e300de 0x74c02b4021840e))) (q (q (w 0x400b80850106 0x104c213848304f2 0xccc19b82b30902 0x4bc1af870b01ea) (w 0x14542fb86350c4e 0x42000c2e700fa 0x1c2c284852903b2 0x18dc1c086270002)) (q (w 0x16b41f984c907e2 0xb4c21c84a10852 0x10fc24882d504ee 0x14540608113021a) (w 0x84173806b013e 0x6c2f1806f0c9e 0x630282070e1e 0x42cb81cf09f5))))) (q (q (q (q (w 0x1ad422b849105a6 0xb9c089810d087e 0x1bc327802100d6 0x304302801b0bc6) (w 0x27c28a82070e1e 0x12a40a7827e8003 0x87c251401183b6 0x42d9815d0022)) (q (w 0x5e129810c8023 0x181200dc4390d42 0x148c251402180e6 0xc9c10a822102f6) (w 0xc4a02bc0010b66 0x32c0bf84750436 0xa0c02b80c9019a 0xf1c00085b30c6e))) (q (q (w 0x128a02bc3c90732 0x15c1d8806f842a 0xe641e380010b66 0x41409840578792) (w 0x2161fe83c88107 0x20a04cc0cb05f5 0xbc149830d0442 0x86c04c84750096)) (q (w 0x85425181910346 0x15c04380850056 0xf241c683970732 0x15e00085b3078e) (w 0x16cc01881cd0bc5 0x11d2041c6270002 0x16cc01580750422 0x66404640858002)))) (q (q (q (w 0x854110817b0946 0xb600085b3005a 0x6f4016818900dd 0x16cc04281550376) (w 0x18c037402d8002 0x5540de8023011a 0xb5413b85768047 0x32c1af84a10d42)) (q (w 0x1dc302847505c6 0xcfc011806700ea 0xb419583410506 0x15c3278083026e) (w 0x189c00085b30c6e 0x1840984023821e 0x884197402d811a 0x15e07d80010b66))) (q (q (w 0x12fc1ae82bd0779 0x30a031c2e90942 0x6bc085801d0136 0x19a40108085821a) (w 0x10ac13380630872 0x34419d8499093a 0x47402b85f70c6a 0x42d980310bc6)) (q (w 0x18e1fb86270a96 0x19da043c0210a95 0x16cc01885e308d2 0x1ada04cc6270002) (w 0x158c237816b05d2 0x10c204825d095a 0x42c0d680bd017e 0x19a4043810d035e))))))))) (q (q (q (q (q (q (q (q (w 0x18c28a80990872 0x15d42fb863507ee 0x16cc01885e3023a 0x18e313854b0002) (w 0x96c043c2e30c09 0x178c08e80630caa 0x152c00085b30062 0xac430640638c4e)) (q (w 0x1cc16b80850036 0x19a435082770c0a 0x32423483270872 0x195419c851504ba) (w 0x185c19585f70c6a 0xc42f1811d00ae 0x189c2a580010b66 0x1cc16d801a810b))) (q (q (w 0x47412e84690c0a 0x42d980310bc6 0x1cc16a40998c4e 0x17e1d8805e813f) (w 0x9dc350809f0c09 0xcac2a58617064e 0x61420440ad80ae 0x4640d680bd017e)) (q (w 0xe7c0d640af80d2 0x2bc177807305ae 0x63c32b81fd06ce 0x13641ac82150946) (w 0x11ac33486a1015a 0x12ec24b825d08d2 0x26422385630826 0x4742ba832704ee)))) (q (q (q (w 0x189c2a580310bc6 0x1454195821f07ee 0x185c03180850442 0x17dc00085b300ae) (w 0x8433340638c6a 0x16cc01885e3023a 0x18c05d86270002 0x154414040318a96)) (q (w 0xc9c055815d02b6 0x15c30b832b064a 0x43405d80010b66 0x10e42a58627023a) (w 0x189c08e825d08d2 0x18e01881370a96 0x18c042c21b0bc5 0xcb2031c0010b66))) (q (q (w 0x145406482190156 0xfc32a815d0672 0x15c30b862700c6 0x42d98031026e) (w 0x16cc1a1803e80c7 0x3b42e540998002 0xd741de82bd0ac6 0x189c2ba85f70c6a)) (q (w 0x1ad4349810b010e 0x11bc23880bf0872 0x974333851508d2 0x47400085b30442) (w 0x18c32780990c4e 0x18e2a58031026e 0x21600080850b65 0x42d980890bc5))))) (q (q (q (q (w 0x32c23a4085810a 0x2b616082f48133 0xd7a04cc0cd0131 0x85400840af89c6) (w 0x461f780010b66 0x75c0db85890c9d 0x4433384f70382 0xfbc1ee854b00ce)) (q (w 0x128c10780bb0132 0x1454091821f042a 0x189c00085b30442 0x97c2d940c1810a) (w 0x18a062c3ef0002 0x3f402a808100fe 0x36c1b484270162 0x1a4c203835d0572))) (q (q (w 0x11ac238841509b2 0x1b4c19b83330586 0x18d4126829706a6 0x21431381230bee) (w 0x18e03e84e280ab 0x18c27b81db0375 0x85425181890c4e 0x18e00085b3043e)) (q (w 0x6d405c819d0209 0xc9c191820d05f2 0x3cc02d8189001a 0xa0413586f880b7) (w 0xd74195834d00b6 0x189c091863706be 0x1542948007010a 0xec0c486ad07de)))) (q (q (q (w 0x88428a818f0cae 0x87c10a84a307ee 0x15603180010b66 0x11cc02dc56f0b95) (w 0x145409180550956 0x195c04286270442 0xc4202ac0010b66 0x1b4c12c8529047a)) (q (w 0x21431385150246 0x2fc19b867080c7 0x13b41af835d017a 0x11a423884390d26) (w 0x1814271854b00c6 0x12c02384f70266 0x3401d805500ea 0x9542ba85f70c6a))) (q (q (w 0x88428a8123042a 0x21431380010b66 0x2f41d740478cae 0x11419b824b00ab) (w 0xd7c1ae810b021a 0x1814271854b05a6 0x17dc31a801500ee 0x21431381230aea)) (q (w 0x11a4350843900ce 0xeba031c4710d26 0xd74169824b008a 0x193c26581fc80ef) (w 0xb641ac82e305b6 0x17dc31a833700ee 0x145409183f70aea 0x189c00085b30442)))))) (q (q (q (q (q (w 0x97a03bc657010a 0xb7c39b83f506e6 0x2fc03b866b06b6 0x152c18a810b021a) (w 0x18d40ed80110c0a 0x85425183f70bee 0x2143138123043e 0x11a4350843900ce)) (q (w 0x11c4349846b09b2 0x195c0318475012a 0x42d982210a2a 0x14540318079008e) (w 0x195c00085b30442 0x1454091805b008e 0x189c00085b30442 0x302008c657010a))) (q (q (w 0x11d40ad821502e6 0x16e02380010b66 0x312031c25f07dd 0x16cc356805b0012) (w 0x18a008c0110002 0x8d40fa80c102ba 0x90c2b7846908ba 0x2400881810b96)) (q (w 0x48c32b804700b6 0x42d982210a2a 0x199a008c0850c4e 0x2ec064854b060e) (w 0x95431380010b66 0xfe41da4047810a 0xbb412e855d08e2 0x76c32784f7024a)))) (q (q (q (w 0x5dc0ff84a303ba 0x19c0e08047041e 0x21431386ad036e 0xfc0ae86550b7e) (w 0x16e00085b30022 0x172c11a82430cad 0x7d402d8181010a 0x4401f815d041e)) (q (w 0x11a422e80010b66 0x16c28585ca80b7 0x4742a5405b810a 0x214313805b00c7) (w 0x1ac0f384f680b7 0x70433382a10c0a 0x152c1838177029e 0x2ec04c80c90e2a))) (q (q (w 0xfc2df815d00b6 0x189c00085b30022 0x165a008c08504aa 0x862a580110042) (w 0x16e04280630c4d 0xb64302872706bd 0x442cb86270792 0x1de2a5805b0176)) (q (w 0x1dc0f681f100dd 0xfbc00085b3071a 0x1be30b80570b7e 0x152c02b81350c09) (w 0x442cb80bb00b6 0x185c037864f0c4e 0xcdc199803080df 0x1de00885970c4e))))) (q (q (q (q (w 0x1e606a81fb0281 0x32428a830301a9 0x10bc00085b300de 0x10e4250835b087a) (w 0x152c05d8021021a 0x96203fc05b0c4e 0x15d431a804700f2 0x14540088597010a)) (q (w 0x42d9806f0192 0x10e4234843d085e 0x16c05d8021021a 0xb7c30240478a96) (w 0xadc03f8047088e 0x17dc31a835f06b6 0x43421c84a10c4e 0x152c02d80bb0042))) (q (q (w 0x189c16d8604808f 0xacc169860480f3 0x1244313807906ba 0x43421c84a1087e) (w 0x152c02d80bb0042 0x1dc0e3825902fa 0x43421c8469008e 0x1bc06485150042)) (q (w 0x16cc2ba85f70c6a 0x165c04286270002 0x152c02d80bb0022 0x145403b80ae8043) (w 0x189c00085b30192 0x10e425080850396 0x8427b8069021a 0x16c05d80110b2e)))) (q (q (q (w 0x15c05740478a96 0x128431380470c2e 0x16c034810d0872 0x2ec2a5802109ee) (w 0x212010c0110b2e 0xd7c255847304ba 0xa2401940478c4e 0x30c12c81fb01ae)) (q (w 0x14210840d085a 0xc6c00f80450812 0x27c169810b0136 0x71c30280730882) (w 0x10c435080470396 0x12ac25084730ce6 0x15d42fb863506be 0x165c04286270002))) (q (q (w 0x8fc2e540058022 0x1a8c16b4033810a 0x54c125837706b6 0x3a402281b1049e) (w 0x1cc07681870086 0x19cc220809b08b6 0x172a02dc437082e 0x16c00e81b10466)) (q (w 0x9640198141081a 0x42ba85f70c6a 0x189c00282df00e6 0x116c04281c3038e) (w 0x442cb86730882 0xe7432b40338c0a 0x18d401984ab06b6 0x165c04285750bee))))))) (q (q (q (q (q (q (w 0x1430282df0022 0xf5c1c440338c4e 0x92c39b84170962 0xfc32a83730cae) (w 0x189c2ba85f70c6a 0x165c0e181c7076e 0xf1a02dc0850022 0x68c08140698382)) (q (w 0xe642518023034a 0xf240e0829507de 0x105c29481f900d2 0x17dc31a824b0d9e) (w 0x165c0e181c70aea 0xd6c1a680850022 0x16c32b81c10c4e 0x11c4267869306b6))) (q (q (w 0xb64073803308da 0x1430282df09c6 0x92412c40238c4e 0x12841ad86570496) (w 0x8c085843908d2 0x15d42fb8635038e 0x442cb8073010a 0x189c002860505be)) (q (w 0x7402183ae8047 0x42c0d781ad0136 0x1cc21c86690882 0x195c1258681003b) (w 0x2142ba85f70c6a 0x181416f80110b2e 0xc040118627000a 0x152c04286270046)))) (q (q (q (w 0x8e0168090800b 0xac14083970791 0x884251817b0046 0x8412a8327042a) (w 0x42d9803f043e 0x165c0e584f70382 0x15c30b80850022 0x1452011c0050656)) (q (w 0xfc01180770442 0x8e00280010b66 0x195419a83310061 0x165c31383250a22) (w 0x185c19580210022 0xec435d402d80ae 0xc601083250c6e 0x42d982130945))) (q (q (w 0x9ec01883c68067 0x8401681c1064e 0x15c30b80230656 0x8740194031800a) (w 0xa5432a83390a2a 0x1401681c10c4e 0xc400085b30046 0x21400d86808003)) (q (w 0x1cc02b86170656 0x6e2a580110b2e 0xcac01082f90649 0x13dc15380570c2e) (w 0x181416c801b0396 0x2140088597000a 0xa52000c6370002 0x11a002c6ef033e))))) (q (q (q (q (w 0x165c000864f0106 0x193c31380870022 0xb8c00d40218002 0x432780830c4e) (w 0x181401080110b2e 0x6313808500c6 0x4607282c70125 0x6e08080e10125)) (q (w 0x1a92010c29f0071 0x123416a402385c6 0xc60ae8382805b 0x2e007800b037d) (w 0x19042d883fd0d15 0xc1c08a85d68067 0x11e0e6855c8087 0x15e373828f06f5))) (q (q (w 0x73433b807307f5 0xb8416e848080b7 0x1a601486ac80c7 0x1be06580cd08f1) (w 0x98c13283a10be5 0x1cbc20c84ee80ef 0x1fe0ee847c80f3 0xc1c28680430a7d)) (q (w 0x2060e686748087 0x1892041c30f0c3d 0x2b2042c43509e2 0xb9c16a40878532) (w 0x2561b7813a8123 0xf6204cc00904bd 0x9ac01740a5814a 0x2b61d5849e805f)))) (q (q (q (w 0x163a044c21b0111 0x1792057c58102f2 0xdd42a440b1870e 0x147c12685ce8183) (w 0x78403f40c38a5a 0xeec171864880ff 0x49c01240c5877e 0xa2a012c08f011a)) (q (w 0x1782047c2370112 0xb8c2e440c786e2 0xd7c16f824a8193 0x80407240d386b6) (w 0x35e12084cc81ab 0x38638682c90529 0x1aca074c6ed0471 0xb3408140ed8012))) (q (q (w 0x1092032c065034e 0x207ac139027e 0x1042ad40f787da 0x11e422584490026) (w 0x123427240138d3a 0x8ec33081b081f3 0x10ec21f845f08ae 0x49c00d40fb8216)) (q (w 0x15602a80da8037 0x9fa07ec38d0d79 0x2242c1815d0422 0x6340a1860f07fa) (w 0x53c345804d0052 0x183a014c0890b06 0xa40de8195042a 0x53c0ae85db02b2)))))) (q (q (q (q (q (w 0x183a014c0890b06 0x32c13f41098112 0x3e4048411382ba 0x1d407cc5d309d6) (w 0xfdc34681130ab6 0xe141b982070212 0x1a401882770d16 0x7043568067029e)) (q (w 0x160c0ae8029036e 0x3e42f040698112 0x7fc382807f03b6 0x19c0e080690aae) (w 0xa435681b7015e 0x1a2c018838504ee 0x160c0ae85db029e 0x94c27640298112))) (q (q (w 0xc2c274406980d6 0x2be15f84f880ff 0x13b207cc72b0bd1 0x2b2084c2e50d2e) (w 0x121c2e441138222 0xf2c1b08234822b 0xf342014117879e 0x12d420e84d7046a)) (q (w 0x90c08b83a30972 0x2242ee85c50c8e 0xea40c083e90a62 0x85415041178c36) (w 0x5640de80950782 0x1340a7815d0d16 0x3f204ac19b0316 0x25426884250366)))) (q (q (q (w 0x62c08b814f0766 0x40cd818d0336 0xf6175803c812b 0x14ca07ec2690db9) (w 0x166420e83cd012e 0x91c36783530956 0x1474195811f0b6e 0x134204bc5a70b3a)) (q (w 0x25e04b85030682 0x25e04b83eb0515 0x169a08bc58b0a05 0x44628e85330222) (w 0x167a08cc36509d1 0x9c22a411f8986 0x41a013c04b0142 0x8a40f782510022))) (q (q (w 0x44408785ab0446 0x164403080e301ba 0x47a008c111023e 0x37608880610b22) (w 0x944045802701fd 0x43c111822903de 0x37408f80d90222 0x8b4015867c804f)) (q (w 0x130c2cf81ef0116 0x43c01380dd01aa 0xf9414540e38022 0x12c03282750d0a) (w 0x22c0718455009a 0x7bc2da82510126 0x167c11682290b22 0x35405b80b30986))))) (q (q (q (q (w 0x4406e802701ca 0x46088810f0b56 0xd40888251023d 0xd5c08840278022) (w 0xd600880370b56 0xd408380610b21 0x9c261859f01be 0x464088810f0022)) (q (w 0x15bc2cf4011822e 0x10e43508068804f 0xde26c8402806b 0x8a4007404d88d6) (w 0x5bc26840618446 0xa2a032c14f0b62 0x16ac1f584d10506 0x196032853080d3))) (q (q (w 0x13a411582510ae5 0x2040e081cf0b3e 0x12942d786b50cea 0x1942d182e3095e) (w 0x169c04b80110656 0x19626885b70afe 0x22e1c2840f0865 0x16c427481e701c1)) (q (w 0x24e2d182e305ca 0x2ce07880f308a9 0x7040f285530b3d 0x1a400880e10b6e) (w 0x9dc04840d580ca 0x13a403f829d06f6 0x8ac1288463029e 0x16c42d18065012e)))) (q (q (q (w 0x1a8429985b7004e 0x12ac23980d50942 0x1a4032809306be 0x14c42d3832b0022) (w 0x3d2013c4d10b3a 0x7840ee86e90406 0x136c19e855080cb 0x30c29085e680ff)) (q (w 0x24e345862c8123 0x884349837f0a1d 0x95c1f6806908e2 0x9c424d86d10656) (w 0x90c30f836d04e6 0x52c0a3857d0e0a 0xb640e08001029a 0xdbc1b683c30e2e))) (q (q (w 0x33407640698b86 0xfa404985aa812f 0x41b6836b07da 0x4dc04180408127) (w 0x170c2be862f0126 0x51c38285ef06c6 0x18cc30f814b029a 0x3dc2d5406980d2)) (q (w 0x2a2034c0690112 0x30c2dc4083824e 0x1afc03040918122 0x22400380cf0252) (w 0x1c06780d900d2 0x9d2030c0f30112 0x1a4007409380d2 0x2a60348282801f)))))))) (q (q (q (q (q (q (q (w 0xa9a061c06906ad 0x1a400540d580d2 0x36603481388017 0x3e2032c06900c9) (w 0x98c13084590926 0x1a433f85ba80d3 0x41f485f080d3 0x14e40e6806881bb)) (q (w 0x3dc2d080890ba2 0x54415d870c80d3 0x17d403b84250752 0x1a42fc845b096e) (w 0x1cc1f08495091e 0x17cc0a785e90e56 0x14e4000826304c2 0x10141df406981ba))) (q (q (w 0x1a8425b84bf074e 0x17a432d82e3091e 0xf842fc84250bea 0x17b4132826304c2) (w 0x53c345838502ba 0x161407b85a10002 0x1a62f980dd00d2 0x1de03480bd08c9)) (q (w 0x1ce205ec0d5078d 0x26c00f8287008a 0xa4409a80230dae 0x7e03482e300e6) (w 0x2022c3eb011d 0x8842d8408f87d2 0x190204dc3ed0326 0x30430840dd811e)))) (q (q (q (w 0x184c11c84610836 0x149c2e4854901ce 0x3c42f08121022a 0x3dc2d840c1826e) (w 0x37a071c08901bf 0x28407180c10aae 0x3ea050c0dd014e 0xcc09b861300e6)) (q (w 0x8440378603029e 0x41f581930c2a 0xdcc2e4800d0b62 0x70436140a781ee) (w 0x214046861300e6 0x1314010813700f6 0xb1416081590066 0x90c1a5814f0546))) (q (q (w 0x30c312860304ee 0xd0405483290ca6 0x1bc2f0832b067e 0x185404482fd0422) (w 0xfb41f581930b62 0x172405386c90002 0xdcc050800d0012 0x10a004c54901ba)) (q (w 0xfb42d880890136 0x104a004c0010012 0x1a428d402180d2 0x1ee03487368067) (w 0x36a020c0690081 0x1a400e408580d2 0x26e0348476803b 0xf2031c06900c5))))) (q (q (q (q (w 0x1a4069403d80d2 0x15603480548143 0x942034c00908f1 0x3403040a78112) (w 0x30608d810880c3 0x14742db81130b4d 0x177a069c5af0b3a 0x47429a40db8d96)) (q (w 0xeac25340dd8b72 0x38405486e881bf 0xe0a072c20301c7 0x42076c16104fa) (w 0x3dc00840f587da 0x9ec04940f98112 0x3fe1f080b081f7 0xd2a06ec0dd0b81))) (q (q (w 0x3d2083c2fd01e2 0x41f080b10442 0x20a058c0f90086 0x12c08240b7816e) (w 0x3401c80b9011a 0xac1ee400d800e 0x1c92015c0070e26 0x564150404b842a)) (q (w 0x19c22880ae8173 0x1a3c1d2847a815f 0x2bc05d80cd0196 0x20a065c15d09be) (w 0xd441ae4083816a 0x21405040b585b6 0x2d402a80a0819b 0x1dc2b784710d26)))) (q (q (q (w 0x15bc32c4055817e 0x2fe12184cc8143 0x16fa07ac3e10b99 0x169407440f98ada) (w 0x6407583cd0196 0xf842df86590a56 0xd3407a80910033 0xb8c056865881d3)) (q (w 0x64c314864d0a56 0x3a407a83e102ca 0x53c07c40ad89a2 0x104018813681d3) (w 0x18a4326865904f6 0xf842df81930c72 0x3a426880f5029e 0x2b607f80ad0186))) (q (q (w 0xf8400c85050c51 0x9200cc0f50122 0xe4401881e700ea 0x11cc2b7402580b2) (w 0xea420384dd01d3 0x1cc36181c1078e 0x11ec01281370b4a 0xb94108831f0a02)) (q (w 0xd6c1ae832b05b2 0x196412181650b7e 0x12aa012c14f07c2 0xf8432c802501d2) (w 0x2ae19080aa804b 0xb5c24a84730141 0x2bc055834b0546 0xc40ae80e704ee)))))) (q (q (q (q (q (w 0x11a42b740a18196 0x23416c82d30d42 0xa8c04980b70072 0xf7c155804f0092) (w 0xbc400d404981e6 0x3c415682c501fa 0x6e23d81070422 0x12ac33980550219)) (q (w 0x20c28b80850cd6 0x50420b807b05be 0x35402f800f03f2 0x12417c83490126) (w 0x3b400d803b01e6 0x14040e081c70386 0x1694039806d0d86 0x941a880a1026e))) (q (q (w 0x15e431486590486 0xf842df81650c72 0x3e07a814f0722 0x6e356805307b9) (w 0x3e056800f0031 0x15b41c780570de5 0x3e268814f001e 0x181c32885a500b5)) (q (w 0x53c05c83e1026e 0x1b62007c4d1001e 0x3ac26f80d70176 0x2c400740198486) (w 0x3e01f80010c1e 0x961d4804d04b1 0x42a01bc0370875 0x13542e3403f81ae)))) (q (q (q (w 0x1c40864049870a 0xce077803300ee 0x5a026c0c90b79 0x128435084ab0ce6) (w 0x2a40fb8324802f 0x1992029c0e101c6 0x27c24a80530382 0x364106800505b2)) (q (w 0x4dc10f8425042a 0x53c1bd82770d16 0x53c03f8005871a 0xb202bc00f0b7a) (w 0x1a2c018804904ee 0x7341798080805b 0xd2a016c02d026e 0x2ac02880df069a))) (q (q (w 0x1ab400d83dd070a 0x4dc0ae868b0062 0x173c01680670c32 0x17242de85c7029e) (w 0x40228057009a 0x3c0028044805b 0x3941068052800b 0x60c024c1ab0382)) (q (w 0x10943458151026e 0x1824121814f0c02 0x3c0028045071a 0xfc2934005805a) (w 0x24437b404d8d92 0x1461a680c30e16 0x1a3c1a580670035 0x149c0e080f30186))))) (q (q (q (q (w 0x90c00c87150176 0x2435384790df6 0x660ae839306e6 0xcac24a84430649) (w 0x8e171802305aa 0x19c356801b0789 0x2ac00c80510046 0x57404b803104ee)) (q (w 0x660078393029e 0x1bea00dc0c30099 0x24034806f02c2 0x68c0a4800c8013) (w 0xbe41ed82cf0766 0x3cc046804f0696 0x1e003803900b2 0xee2006c0ab0705))) (q (q (w 0xd2c006815100aa 0x8842898007010e 0x134004803b01e6 0x1b0c0e081a90036) (w 0x18c435386130486 0x53c10f83730ae2 0x4dc039800f0726 0x1e01680050032)) (q (w 0x4dc00382e3008d 0x1401683850032 0x15405f8440800f 0x194c00485130076) (w 0x58a004c5710c62 0x27c25782770656 0x73433284950956 0x4dc110800905c6)))) (q (q (q (w 0x3c003814f0d16 0x1e0228005005a 0x3141a783d50079 0xe142ea840309aa) (w 0x11bc34584d90d6a 0xeac12c813708d6 0x180430482430082 0x157c30185fd029e)) (q (w 0x40168005000e 0x1e1f485c4800b 0x2629286b1007d 0xe6c0f380950179) (w 0xfa400cc4f308ce 0xd1409e80bb0182 0x1baa00dc34d005e 0x814205402385f2))) (q (q (w 0x1741a581030202 0x1f409982ab01e6 0x119c01180190126 0xbe19f8550805b) (w 0xb400c806b0011 0x6c1f4800f0046 0x26400380970442 0x260078005005e)) (q (w 0x70413681450095 0x90c03686c309e6 0xfa430d86470306 0x4dc039802f0046) (w 0x14003800f0012 0x2a004c00507de 0x5540dd8189042a 0x11fc27981c100ea))))))) (q (q (q (w 0x191c12183ab09a6 0x119c30d81eb05c6 0x3c04c83e9012e 0x2e0048005000e) (w 0x1c2c07782b30551 0x42c33f86e10916 0x19a4350801d0956 0x73434086650872)) (q (w 0x15ac005813700e6 0x2400383e903d6 0xbdc00283ef000a 0x1a2a002c001000a) (w 0x14a003c38d029e 0x7041dc80e50176 0x60c21286c302a2 0x4dc3968623029e))) (q (q (w 0x3c3158243000e 0x18a003c0050b82 0xf5426a83bb08a6 0x1a2c201838507a6) (w 0x1594311814f0536 0x11ac26c85fb0c3a 0x90c12c846f0d6a 0x1c31285c10c56)) (q (w 0x19fc3114009800a 0x2409b872d039a 0x90c12c84690cd2 0x170400386250c56) (w 0x1427a8045000a 0x58002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,114),(1,297137347494770285183347638311),(2,864791738131415071),(6,8523413693781260034214),(7,16644571167),(8,12214255649),(9,4868253717982370808606890626768928),(11,874050957662197947152369704974),(15,153825078034754829045910159355506726273055),(16,1769969634775760968),(18,8744319704667785756704),(19,119309226369078),(20,127005874454574),(21,118761685639303),(25,8296213653474466247241273599811609),(26,1022603762376443580140264611857),(27,1292601820317581372),(32,2535581007247792759326507889188896),(33,12886147105),(34,1753203),(35,4169432579004432769056),(36,2776770847804593915290735987069925539021373472),(48,106113409409163),(50,9187564043225642967215),(59,15089589791725851959306),(60,279807093454649707523289243680),(66,15052993577442018426905),(68,1581239),(69,61149538703032508463458321038026858550),(71,103),(73,14228750536),(75,118209782341767),(77,297135835857889432578000748568),(79,12322785372643577421855),(81,98416425255046),(82,120959970500755),(83,869298643206905910),(88,33),(89,819741454247182390),(90,12987070831176561827872),(91,66498779098929819039178891),(92,9150666051479267631279),(97,14832697501),(99,1080969470195408960),(102,8276094665860160089348510792810521),(105,6715317466499922706463),(109,105557411618859),(110,12885377057),(116,1950127362490720288),(123,55),(125,1040449725651321031),(131,990910129078771859),(155,1425454),(167,227),(175,1040455773166362759),(183,9187564043226314096814),(186,1080963972637270070),(264,118761685704851),(316,12027736550504451858438),(338,1121523315976626377),(360,1085495067505336465),(386,14362239006),(395,29319661219454985995280398),(399,1040450275608289415),(458,100059182391311),(497,1884281),(512,34156139369260888915304480),(519,111225787599529900205940815),(523,15089887040847405711394),(525,3514655),(530,1121528813870399654),(537,9187527987483609186358),(544,10551893420373096783894),(550,131949784834078),(551,64986515114354246910296094),(554,819735405792378934),(575,34156139261156903793066016),(584,3481935),(608,309519165923712734181814820878),(616,2031798),(664,15436529779),(691,80273610948704),(717,16643940382),(726,1884342),(773,126456723038272),(798,14362869824),(832,226503757791264),(837,1044962122311065775),(841,3514721),(844,1040450275608019079),(847,19647258394225192422604814),(848,3383631),(872,136904768684244),(884,1121530463808970968),(888,29319845686869884500394006),(894,105557411618831),(901,12987016787981905813536),(902,1121528814205984944),(903,1490974),(906,96768768655499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2387079,get4 s2387079 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2387079 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1c32003c3ed0b39 0x19412183d1004a 0x2601385b70dd2 0x53c0b7400b87da) (w 0x16b4003800f0016 0xd43404007800a 0xd3c001400b83ae 0x1a7c1d6870b051a)) (q (w 0x73403c8017003e 0x90c18a8073008e 0x33c05b82ac8007 0xbe4192834b014a) (w 0x131a00cc0c30126 0x1b441c2840f01d2 0x34c059801904de 0x53c152815f0b5e))) (q (q (w 0x2c2748003026e 0x9c2db85b102ea 0xfdc2d1859d0aaa 0x3c0028373000e) (w 0x142d6804507da 0x13a2003c0010007 0x5d4172838d05a2 0x2e04485a305b2)) (q (w 0xc9419382f901f5 0x6e04484d08033 0x12fc0f1803509d1 0x10cc1bc840f0e2a) (w 0x16bc36885b7070a 0x16da00ec3730112 0x12fc36885af0116 0x7409b809f0d42)))) (q (q (q (w 0x9bc13b82fd08aa 0x1a6400c8327064a 0x2c04485a306e6 0x9c05d80450033) (w 0x3dc04485a70036 0x3ac1a986f0803b 0x29416281048047 0x18422a809d020e)) (q (w 0x147405980a70186 0xac2db82a50046 0x8ac005859d029e 0x33a011c089004e) (w 0x120c0688279002a 0xc8c010809b05fa 0xb4c13b82850566 0xd7c24882ff013e))) (q (q (w 0x110400b843f06ba 0x640118137072a 0x16a42d18373062a 0x6c00583f7004e) (w 0x7407b80890b4e 0x2e0588001008a 0x400580890a61 0x2c044870e8017)) (q (w 0x560ae81368017 0x4da00cc715026d 0x113c09b401b8d16 0x8605c8136803b) (w 0x4da011c097026d 0xc29a40098012 0x9600585b90b82 0x36a013c00b01ba))))) (q (q (q (q (w 0x4c2b3402b8016 0x14cc00185a68027 0xe07b800b0b3e 0xb600580290c15) (w 0x4341ea8245006d 0x2d2017c077082e 0x5e1958085002e 0x5a00fc01f0801)) (q (w 0x4c283803b005e 0xcac1088221063e 0x13040e481c5003e 0x18f42ee85e70756) (w 0xb437e831707d2 0x175c2ef80c7001e 0x17642f085370ba6 0x94001800b0ab2))) (q (q (w 0x153401083e28027 0xc94051801c802f 0xc1400a8023001a 0x5400d801907fa) (w 0x11fc0e083e90a8a 0x5c2a7844d0486 0x14ec1718025029e 0x4c00285490a7e)) (q (w 0x153a006c0030016 0x14fc2a3800d0082 0x4c00285410a92 0x40058003004a) (w 0x88402140038162 0x166a006c0110016 0x3e000800b001e 0x2c00280070b4d)))) (q (q (q (w 0x23c2ee400581ee 0x1512003c0050016 0x167a003c007011e 0x4607b800b0052) (w 0x44004814f0035 0xc1c680f7004a 0xcc05a80cc8013 0x116420d86930216)) (q (w 0xac21281510362 0x179c1108507029e 0x174c2cf85d70dfa 0x3dc00585590bb2) (w 0x1c00480270006 0x60008005001e 0x60c21281510091 0x153c1218547029e))) (q (w 0x1c0018009060a 0x14d407b8533001e 0x152c000800b0a6e 0x3c07b800d0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h92 h95 h97 h103 h109 h112 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2387079 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u92 (R u82 Z1328 82) 92),(R (R Z3198 u61 61) u64 64),(R (R Z4109 u103 103) u117 117)⟩,⟨Z369,(R (R Z1795 u97 97) u103 103),Z3641,Z369⟩,⟨Z719,(R u34 Z2131 34),Z3922,Z719⟩,⟨Z1023,(R (R Z2645 u119 119) u123 123),(R Z4018 u93 93),Z1023⟩⟩,⟨⟨(R u65 Z115 65),(R u92 Z1430 92),Z3351,(R Z4135 u112 112)⟩,⟨(R u65 Z443 65),(R u98 Z1841 98),Z3758,(R u65 Z443 65)⟩,⟨Z793,Z2211,Z3946,Z793⟩,⟨(R u82 Z1119 82),(R (R Z2721 u55 55) u61 61),Z4036,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1503,Z3465,Z4154⟩,⟨Z518,(R u98 Z1932 98),Z3829,Z518⟩,⟨(R u18 (R Z900 u2 2) 18),Z2259,(R Z3973 u79 79),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2898,(R (R Z4056 u93 93) u112 112),Z1182⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1663 1) 34),Z3595,Z287⟩,⟨Z606,Z2017,Z3895,Z606⟩,⟨Z963,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3995,Z963⟩,⟨Z1215,(R u63 (R u59 Z3019 59) 63),Z4075,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u59 Z1357 59),Z3317,(R (R Z4113 u103 103) u126 126)⟩,⟨Z388,(R u34 Z1803 34),Z3665,Z388⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2148 98),(R Z3928 u103 103),(R (R Z747 u31 31) u47 47)⟩,⟨Z1052,Z2670,Z4023,Z1052⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1437 92),Z3395,(R Z4139 u112 112)⟩,⟨(R u65 Z450 65),(R Z1877 u45 45),Z3763,(R u65 Z450 65)⟩,⟨Z815,(R (R Z2222 u111 111) u123 123),(R Z3958 u121 121),Z815⟩,⟨Z1129,Z2753,Z4042,Z1129⟩⟩,⟨⟨(R u65 Z227 65),Z1513,Z3493,(R Z4158 u117 117)⟩,⟨Z548,(R u98 Z1943 98),Z3848,Z548⟩,⟨(R u82 Z910 82),(R u125 (R u109 Z2319 109) 125),(R Z3977 u79 79),(R u82 Z910 82)⟩,⟨Z1189,(R (R Z2910 u119 119) u128 128),(R Z4061 u93 93),Z1189⟩⟩,⟨⟨Z308,(R u98 Z1735 98),Z3614,Z308⟩,⟨Z620,Z2025,Z3901,Z620⟩,⟨Z970,(R u34 (R u18 Z2561 18) 34),Z4003,Z970⟩,⟨Z1222,(R u63 (R u59 Z3029 59) 63),(R Z4079 u103 103),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1421 92),Z3323,Z4118⟩,⟨Z404,(R u98 Z1827 98),Z3684,Z404⟩,⟨Z781,(R u98 Z2161 98),Z3934,Z781⟩,⟨(R u18 Z1087 18),Z2680,Z4028,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1441 92),Z3439,Z4145⟩,⟨Z471,(R u34 Z1906 34),Z3799,Z471⟩,⟨(R (R Z826 u79 79) u112 112),Z2235,(R Z3963 u79 79),(R (R Z826 u79 79) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2795,Z4046,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1538,Z3500,Z4163⟩,⟨Z565,(R (R Z1979 u47 47) u55 55),Z3861,Z565⟩,⟨Z917,Z2343,Z3981,Z917⟩,⟨Z1197,Z2965,Z4065,Z1197⟩⟩,⟨⟨Z318,(R u98 Z1740 98),Z3618,Z318⟩,⟨(R u109 Z651 109),Z2053,(R Z3909 u112 112),(R u109 Z651 109)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 (R u82 Z2587 82) 98),Z4009,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1227,(R u63 (R u59 Z3036 59) 63),Z4091,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 Z1426 92),Z3335,Z4122⟩,⟨(R u1 Z411 1),(R u98 Z1837 98),Z3725,(R u1 Z411 1)⟩,⟨Z785,(R u59 Z2180 59),(R Z3939 u126 126),Z785⟩,⟨(R u82 Z1108 82),Z2691,Z4032,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1471 u31 31) u61 61),Z3460,Z4149⟩,⟨(R Z509 u66 66),(R u34 Z1917 34),Z3809,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2242,(R Z3967 u79 79),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1178 u119 119),(R (R Z2880 u55 55) u64 64),(R Z4050 u93 93),(R Z1178 u119 119)⟩⟩,⟨⟨Z275,(R (R (R Z1629 u28 28) u31 31) u64 64),Z3542,(R Z4167 u126 126)⟩,⟨(R u92 Z594 92),Z2011,Z3874,(R u92 Z594 92)⟩,⟨Z952,Z2446,Z3987,Z952⟩,⟨Z1210,Z2989,Z4071,Z1210⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1770,Z3633,(R (R Z348 u79 79) u103 103)⟩,⟨Z694,(R u109 Z2091 109),Z3916,Z694⟩,⟨(R u82 Z1009 82),Z2630,Z4013,(R u82 Z1009 82)⟩,⟨Z1288,(R u59 Z3079 59),Z4099,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u92 (R u82 Z1329 82) 92),(R (R Z3199 u61 61) u64 64),(R Z4110 u103 103)⟩,⟨Z375,Z1799,Z3644,Z375⟩,⟨Z721,(R u34 Z2135 34),Z3923,Z721⟩,⟨Z1038,(R (R Z2646 u119 119) u123 123),Z4019,Z1038⟩⟩,⟨⟨(R u65 Z117 65),(R u92 Z1432 92),Z3359,(R (R Z4136 u112 112) u117 117)⟩,⟨(R u65 Z446 65),Z1852,Z3759,(R u65 Z446 65)⟩,⟨Z796,(R (R Z2217 u111 111) u123 123),(R Z3949 u103 103),Z796⟩,⟨(R u82 Z1120 82),(R (R Z2722 u55 55) u61 61),(R Z4038 u103 103),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1504,Z3467,(R Z4155 u121 121)⟩,⟨Z536,(R u98 Z1937 98),Z3830,Z536⟩,⟨(R u82 Z902 82),(R Z2275 u112 112),(R Z3974 u79 79),(R u82 Z902 82)⟩,⟨Z1184,(R (R Z2906 u119 119) u128 128),(R Z4058 u93 93),Z1184⟩⟩,⟨⟨Z289,(R u34 (R u1 Z1666 1) 34),Z3596,Z289⟩,⟨(R u92 Z607 92),Z2019,Z3896,(R u92 Z607 92)⟩,⟨Z964,Z2541,Z3996,Z964⟩,⟨Z1216,(R u63 (R u59 Z3023 59) 63),(R Z4076 u121 121),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u59 Z1361 59),Z3318,(R Z4115 u112 112)⟩,⟨Z400,(R u34 Z1810 34),Z3670,Z400⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2151 98),Z3929,(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2671,(R Z4025 u112 112),(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1438 92),Z3422,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u65 Z452 65),(R u109 Z1887 109),Z3764,(R u65 Z452 65)⟩,⟨Z817,Z2223,Z3959,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),Z2755,Z4043,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1515,Z3495,(R (R Z4159 u117 117) u121 121)⟩,⟨Z554,(R u98 Z1944 98),Z3854,Z554⟩,⟨(R u82 Z912 82),(R (R u109 Z2324 109) u111 111),(R (R Z3978 u79 79) u121 121),(R u82 Z912 82)⟩,⟨Z1190,(R u59 Z2914 59),(R (R Z4062 u93 93) u121 121),Z1190⟩⟩,⟨⟨Z309,(R u98 Z1736 98),Z3615,Z309⟩,⟨Z621,Z2028,Z3903,Z621⟩,⟨(R u18 Z974 18),(R u98 (R u82 Z2577 82) 98),Z4005,(R u18 Z974 18)⟩,⟨Z1223,(R u63 (R u59 Z3030 59) 63),Z4081,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u92 Z1423 92),Z3325,(R Z4119 u117 117)⟩,⟨Z405,(R u98 Z1828 98),Z3686,Z405⟩,⟨Z782,Z2166,Z3936,Z782⟩,⟨(R u18 Z1095 18),Z2681,(R Z4029 u117 117),(R u18 Z1095 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1455,Z3452,Z4146⟩,⟨Z486,(R u34 Z1910 34),Z3800,Z486⟩,⟨(R (R Z828 u79 79) u112 112),Z2236,(R Z3964 u79 79),(R (R Z828 u79 79) u112 112)⟩,⟨Z1156,(R (R Z2801 u117 117) u126 126),(R Z4047 u121 121),Z1156⟩⟩,⟨⟨(R u65 Z239 65),Z1540,Z3521,(R Z4164 u126 126)⟩,⟨(R Z586 u28 28),(R (R Z1982 u47 47) u55 55),Z3866,(R Z586 u28 28)⟩,⟨Z941,Z2345,Z3982,Z941⟩,⟨Z1198,Z2971,(R Z4067 u103 103),Z1198⟩⟩,⟨⟨Z320,(R u98 Z1742 98),Z3619,Z320⟩,⟨(R u109 Z653 109),Z2056,Z3912,(R u109 Z653 109)⟩,⟨(R u82 Z999 82),Z2594,Z4010,(R u82 Z999 82)⟩,⟨Z1228,(R u63 (R u59 Z3037 59) 63),(R Z4093 u117 117),Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u92 Z1427 92),Z3337,(R Z4123 u126 126)⟩,⟨(R u1 Z417 1),(R u98 Z1838 98),Z3726,(R u1 Z417 1)⟩,⟨Z786,(R u59 Z2190 59),Z3943,Z786⟩,⟨(R u82 Z1109 82),Z2697,(R Z4033 u126 126),(R u82 Z1109 82)⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),Z3462,Z4150⟩,⟨Z512,(R u34 Z1918 34),Z3816,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),Z2247,(R (R Z3969 u79 79) u103 103),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2881 u55 55) u64 64),(R Z4051 u93 93),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z281,(R (R Z1630 u31 31) u64 64),Z3543,Z281⟩,⟨(R u92 Z597 92),Z2013,Z3875,(R u92 Z597 92)⟩,⟨Z960,(R (R Z2458 u47 47) u64 64),Z3988,Z960⟩,⟨Z1211,Z3007,Z4072,Z1211⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1780,Z3635,(R (R Z352 u79 79) u103 103)⟩,⟨Z695,Z2094,(R Z3917 u126 126),Z695⟩,⟨(R u92 (R u82 Z1010 82) 92),(R (R Z2641 u119 119) u123 123),Z4014,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u18 Z1305 18),(R (R Z3097 u28 28) u64 64),(R (R Z4105 u103 103) u112 112),(R u18 Z1305 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),(R (R Z3200 u61 61) u64 64),(R (R Z4111 u103 103) u121 121)⟩,⟨Z378,(R u34 Z1801 34),Z3651,Z378⟩,⟨Z722,(R u34 Z2137 34),(R Z3924 u93 93),Z722⟩,⟨Z1039,Z2647,Z4020,Z1039⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1433 92),Z3375,(R Z4137 u112 112)⟩,⟨(R u65 Z447 65),Z1868,Z3761,(R u65 Z447 65)⟩,⟨Z797,(R (R Z2219 u111 111) u123 123),Z3955,Z797⟩,⟨(R u82 Z1121 82),(R (R Z2724 u55 55) u61 61),Z4039,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1507,Z3488,Z4156⟩,⟨Z542,(R u98 Z1938 98),Z3831,Z542⟩,⟨(R u82 Z906 82),(R u125 (R u109 Z2308 109) 125),(R Z3975 u79 79),(R u82 Z906 82)⟩,⟨Z1186,(R (R Z2907 u119 119) u128 128),(R Z4059 u93 93),Z1186⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1669 1) 34),Z3602,Z293⟩,⟨Z613,Z2020,(R Z3897 u79 79),Z613⟩,⟨Z966,(R u34 (R u18 Z2557 18) 34),(R Z3999 u112 112),Z966⟩,⟨Z1217,(R u63 (R u59 Z3024 59) 63),Z4077,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1375 92),Z3319,Z4116⟩,⟨Z402,(R u34 Z1813 34),Z3680,Z402⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2152 98),(R Z3931 u112 112),(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2678,Z4026,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1439 92),Z3427,Z4142⟩,⟨Z459,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3793,Z459⟩,⟨Z820,Z2229,(R Z3960 u126 126),Z820⟩,⟨(R (R Z1153 u31 31) u55 55),Z2767,Z4044,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1516,Z3496,(R Z4160 u117 117)⟩,⟨Z558,(R u98 Z1948 98),Z3856,Z558⟩,⟨(R u82 Z914 82),Z2329,(R Z3979 u79 79),(R u82 Z914 82)⟩,⟨Z1191,(R u59 Z2916 59),(R Z4063 u93 93),Z1191⟩⟩,⟨⟨Z310,(R u98 Z1737 98),Z3616,Z310⟩,⟨Z630,Z2031,(R Z3906 u103 103),Z630⟩,⟨(R u18 Z983 18),(R u98 (R u82 Z2583 82) 98),Z4006,(R u18 Z983 18)⟩,⟨Z1224,(R u63 (R u59 Z3031 59) 63),(R Z4085 u112 112),Z1224⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1424 92),Z3327,Z4120⟩,⟨Z406,(R u98 Z1829 98),Z3688,Z406⟩,⟨Z783,Z2170,(R Z3937 u121 121),Z783⟩,⟨(R u82 Z1103 82),Z2682,Z4030,(R u82 Z1103 82)⟩⟩,⟨⟨Z184,(R (R Z1469 u31 31) u61 61),Z3456,(R Z4147 u121 121)⟩,⟨Z497,(R u34 Z1911 34),Z3801,Z497⟩,⟨(R u18 (R u1 Z833 1) 18),Z2240,(R (R Z3965 u79 79) u93 93),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1176 u95 95),(R (R Z2804 u117 117) u126 126),Z4048,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z270 u2 2),Z1606,Z3536,(R Z4165 u121 121)⟩,⟨(R Z588 u28 28),(R (R Z1983 u47 47) u55 55),Z3868,(R Z588 u28 28)⟩,⟨Z948,(R u109 Z2362 109),Z3983,Z948⟩,⟨Z1200,Z2972,Z4068,Z1200⟩⟩,⟨⟨Z329,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3620,Z329⟩,⟨Z671,(R (R Z2058 u103 103) u112 112),Z3914,Z671⟩,⟨(R u82 Z1000 82),(R u59 Z2603 59),(R Z4011 u121 121),(R u82 Z1000 82)⟩,⟨Z1235,(R u59 Z3042 59),Z4095,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u92 Z1428 92),Z3339,(R Z4133 u112 112)⟩,⟨(R u65 Z434 65),(R u98 Z1839 98),Z3729,(R u65 Z434 65)⟩,⟨Z787,Z2198,Z3944,Z787⟩,⟨(R u82 Z1113 82),Z2699,(R Z4034 u93 93),(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1500,Z3463,(R Z4152 u126 126)⟩,⟨Z513,(R u34 Z1922 34),Z3823,Z513⟩,⟨(R u82 (R u65 Z864 65) 82),Z2252,(R Z3970 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2883 u55 55) u64 64),(R (R Z4053 u93 93) u103 103),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z282,(R (R (R Z1631 u28 28) u31 31) u64 64),Z3589,Z282⟩,⟨(R u92 Z601 92),Z2014,Z3879,(R u92 Z601 92)⟩,⟨Z961,(R (R Z2459 u47 47) u64 64),Z3991,Z961⟩,⟨Z1212,(R (R Z3013 u121 121) u126 126),Z4073,Z1212⟩⟩,⟨⟨Z353,Z1792,Z3637,Z353⟩,⟨Z697,(R u109 Z2103 109),Z3918,Z697⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2642 u119 119) u123 123),(R Z4016 u126 126),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u18 Z1306 18),(R u92 Z3117 92),(R Z4106 u103 103),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R (R Z3201 u61 61) u64 64),(R Z4112 u103 103)⟩,⟨Z381,(R u34 Z1802 34),Z3661,Z381⟩,⟨Z723,(R u98 Z2145 98),Z3925,Z723⟩,⟨Z1044,Z2665,(R Z4022 u103 103),Z1044⟩⟩,⟨⟨(R u65 Z125 65),(R u92 Z1436 92),Z3380,(R (R Z4138 u112 112) u121 121)⟩,⟨(R u65 Z449 65),(R Z1874 u45 45),Z3762,(R u65 Z449 65)⟩,⟨Z814,(R (R Z2221 u111 111) u123 123),Z3957,Z814⟩,⟨Z1126,(R (R Z2726 u55 55) u61 61),(R Z4041 u112 112),Z1126⟩⟩,⟨⟨(R u65 Z221 65),Z1510,Z3491,(R Z4157 u126 126)⟩,⟨Z547,(R u98 Z1942 98),Z3832,Z547⟩,⟨(R u82 Z909 82),(R u109 Z2309 109),(R (R Z3976 u79 79) u117 117),(R u82 Z909 82)⟩,⟨Z1187,(R (R Z2909 u119 119) u128 128),(R (R Z4060 u93 93) u117 117),Z1187⟩⟩,⟨⟨Z300,(R u34 (R Z1729 u2 2) 34),Z3613,Z300⟩,⟨Z618,Z2021,Z3900,Z618⟩,⟨Z967,(R u34 (R u18 Z2560 18) 34),(R Z4000 u112 112),Z967⟩,⟨Z1218,(R u63 (R u59 Z3025 59) 63),(R Z4078 u126 126),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1393 u95 95) u123 123),Z3321,Z4117⟩,⟨Z403,(R u98 Z1826 98),Z3682,Z403⟩,⟨Z777,(R u98 Z2154 98),Z3933,Z777⟩,⟨Z1076,Z2679,Z4027,Z1076⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1440 92),Z3434,(R Z4144 u117 117)⟩,⟨Z462,Z1905,Z3794,Z462⟩,⟨(R (R Z825 u79 79) u112 112),Z2230,(R Z3962 u79 79),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2776,(R Z4045 u117 117),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1525,Z3498,(R Z4162 u121 121)⟩,⟨(R Z559 u79 79),Z1955,Z3860,(R Z559 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2341,(R (R Z3980 u79 79) u126 126),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1192,(R u59 Z2927 59),(R (R Z4064 u93 93) u126 126),Z1192⟩⟩,⟨⟨Z315,(R u98 Z1739 98),Z3617,Z315⟩,⟨Z632,Z2034,Z3907,Z632⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2586 82) 98),(R Z4008 u117 117),(R u82 Z997 82)⟩,⟨Z1225,(R u63 (R u59 Z3035 59) 63),Z4088,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u92 Z1425 92),Z3328,(R Z4121 u121 121)⟩,⟨(R u1 Z408 1),(R u98 Z1836 98),Z3690,(R u1 Z408 1)⟩,⟨Z784,(R u59 Z2178 59),Z3938,Z784⟩,⟨(R u82 Z1107 82),Z2690,(R Z4031 u121 121),(R u82 Z1107 82)⟩⟩,⟨⟨Z185,(R (R Z1470 u31 31) u61 61),Z3458,(R Z4148 u121 121)⟩,⟨Z498,(R u34 Z1916 34),Z3803,Z498⟩,⟨(R u18 (R u1 Z836 1) 18),Z2241,(R Z3966 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2859,(R Z4049 u126 126),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R Z1628 u28 28) u31 31) u64 64),Z3540,(R (R Z4166 u121 121) u126 126)⟩,⟨(R Z591 u28 28),(R (R Z1984 u47 47) u55 55),Z3873,(R Z591 u28 28)⟩,⟨Z950,(R u109 Z2364 109),Z3984,Z950⟩,⟨Z1202,Z2978,(R Z4070 u112 112),Z1202⟩⟩,⟨⟨Z332,Z1746,Z3632,Z332⟩,⟨Z677,(R (R Z2059 u103 103) u112 112),(R Z3915 u121 121),Z677⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u59 Z2614 59),(R Z4012 u121 121),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R (R Z1286 u93 93) u121 121),Z3071,(R Z4097 u121 121),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 Z1429 92),Z3341,(R Z4134 u112 112)⟩,⟨(R u65 Z441 65),(R u98 Z1840 98),Z3756,(R u65 Z441 65)⟩,⟨Z790,Z2205,(R Z3945 u93 93),Z790⟩,⟨(R u82 Z1115 82),Z2710,Z4035,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1501,Z3464,(R Z4153 u117 117)⟩,⟨Z517,(R u34 Z1924 34),Z3826,Z517⟩,⟨(R u82 (R u65 Z866 65) 82),Z2257,(R (R Z3972 u79 79) u112 112),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2884 u55 55) u64 64),(R Z4054 u93 93),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z283,(R (R Z1656 u95 95) u128 128),Z3591,Z283⟩,⟨(R u92 Z605 92),Z2016,Z3881,(R u92 Z605 92)⟩,⟨Z962,(R (R Z2460 u47 47) u64 64),(R Z3993 u103 103),Z962⟩,⟨Z1214,(R (R Z3016 u121 121) u126 126),(R Z4074 u117 117),Z1214⟩⟩,⟨⟨Z357,(R (R Z1794 u97 97) u103 103),Z3639,Z357⟩,⟨Z718,(R u34 Z2128 34),(R Z3919 u79 79),Z718⟩,⟨(R u82 Z1012 82),(R Z2644 u123 123),Z4017,(R u82 Z1012 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z3118 u123 123) u128 128),(R Z4108 u103 103),(R u92 (R u82 Z1316 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
