import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117660227125306) (lf 155655) (lf 155655)) (lf 1417261) (lf 16174948553) (lf 9445854496202495295672)) (node (node (lf 43432789794823) (lf 16107044965) (lf 43432789794823) (lf 43432789794823)) (lf 12685058227) (lf 53332287332377) (lf 3522871)) (node (lf 101715094462613) (lf 1126003273486450858) (lf 958565) (lf 3506547)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 843855) (lf 14630469662))) (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 120410953375891) (lf 2056415)) (node (node (lf 5570207763) (lf 133057014022256) (lf 5570207763) (lf 5570207763)) (lf 101717107957911) (lf 138003542139091) (lf 3195205)) (node (lf 32437673631771) (lf 95507501207548606221221916) (lf 127558852591782) (lf 3441021)) (node (lf 1466531) (lf 15638012103) (lf 1153054011328954544) (lf 639011))) (node (node (node (lf 13490135177) (lf 15435874382) (lf 13490135177) (lf 13490135177)) (lf 16174686381) (lf 14295916693) (lf 3260681)) (node (lf 10182981059645284720658) (lf 66524816023605) (lf 68725718605853) (lf 3408215)) (node (lf 981870491076804746) (lf 1441187618913386528) (lf 1925227) (lf 126454038577176)) (node (lf 30239724199943) (lf 119860459298954) (lf 1126034063570518194) (lf 1015843))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 133603213615283) (lf 119311441649815) (lf 3178789)) (node (lf 47830836371463) (lf 106115288604825) (lf 53332555800609) (lf 3539297)) (node (lf 8117288054694580748428) (lf 680003) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 12416589993) (lf 15906611405) (lf 1117027414004498644) (lf 16643981358)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 63228026200147) (lf 16846250203)) (node (node (lf 11879424137) (lf 16643981413) (lf 11879424137) (lf 11879424137)) (lf 12416622741) (lf 119311441764505) (lf 3473723)) (node (lf 101715094446217) (lf 1548349) (lf 2007269) (lf 3252619)) (node (lf 53330676293661) (lf 127008023044231) (lf 7584194665) (lf 15704342558))) (node (node (node (lf 13355786375) (lf 639043) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 1089988771796639890) (lf 17248952513)) (node (node (lf 3422773267) (lf 16644014200) (lf 3422773267) (lf 3422773267)) (lf 101167352135830) (lf 122610245001371) (lf 3342661)) (node (lf 50029859659795) (lf 103916399665309) (lf 136905372803303) (lf 85772107743256)) (node (lf 1384611) (lf 15638143177) (lf 1666395641519816754) (lf 14630469667))) (node (node (node (lf 1006739467) (lf 16643981390) (lf 1006739467) (lf 1006739467)) (lf 16174817457) (lf 16443482325) (lf 3375385)) (node (lf 117108525703317) (lf 106115288719541) (lf 53332555702301) (lf 3359067)) (node (lf 1286173) (lf 141300197728417) (lf 13355929156955920744490) (lf 136349643374616)) (node (lf 127005875298439) (lf 7315497035) (lf 2007157) (lf 12885426222))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 122609976533143) (lf 3326245)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 1585320401323098144) (lf 3211625)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 132507057627309) (lf 128653330300956)) (node (lf 15637749897) (lf 5436465223) (lf 1693419988130267224) (lf 12214362166)))) (node (node (node (node (lf 89070240874630) (lf 12885450816) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 102157552558725185994768402) (lf 68727329366077)) (node (node (lf 936836692953890952) (lf 128658296356966) (lf 936836692953890952) (lf 936836692953890952)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3350935)) (node (lf 7969714099905612644488) (lf 68723570860077) (lf 6913024071) (lf 3449251)) (node (lf 12953329821) (lf 5436416071) (lf 7584161841) (lf 1015838))) (node (node (node (lf 11208417415) (lf 16241279043) (lf 11208417415) (lf 11208417415)) (lf 11142049619144025096206) (lf 7852433491) (lf 3227907)) (node (lf 12013707411) (lf 35737953558581) (lf 9224371956933029675162) (lf 3342667)) (node (lf 85232590957988797898440714) (lf 864795044787683500) (lf 136904835915945) (lf 100065759117336)) (node (lf 1482921) (lf 1663051) (lf 138005152948435) (lf 15436374118))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 63225610002451) (lf 1540279456911474758) (lf 3391773)) (node (lf 17044108140563) (lf 106115288719513) (lf 121510733389981) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 869298094524989600) (lf 130307900137643) (lf 10940022812)) (node (lf 3825606697) (lf 7315628109) (lf 68727597867093) (lf 14630469678))) (node (node (node (lf 13758472331) (lf 1876064) (lf 13758472331) (lf 13758472331)) (lf 8929061901273685835922) (lf 999917328870719638) (lf 3211569)) (node (lf 118209782145159) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 1288047087694594070) (lf 1745101) (lf 1080994217999302828) (lf 10469998620)) (node (lf 58827831894059) (lf 5302181903) (lf 141303956283609) (lf 12214640694)))) (node (node (node (node (lf 4764803079) (lf 12885688384) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 118211795902611) (lf 1711436585662906428)) (node (node (lf 936845490254872712) (lf 131957099724906) (lf 936845490254872712) (lf 936845490254872712)) (lf 1396146674501828630) (lf 1794139) (lf 3506497)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 128108608413863) (lf 3219847)) (node (lf 417827) (lf 7047159881) (lf 1153054011597586640) (lf 12215148598))) (node (node (node (lf 1188989886728839174) (lf 14630469710) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 62126769446959) (lf 7852433429) (lf 3449251)) (node (lf 14161207443) (lf 66524816023607) (lf 1810525) (lf 3162451)) (node (lf 120407060603019) (lf 35738222010417) (lf 136904835670185) (lf 117657945423896)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 138005018599603) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 133055269191766) (lf 10403029131) (lf 10403029131)) (lf 102816619602099) (lf 119311441748167) (lf 3408159)) (node (lf 47832447000599) (lf 136901614297241) (lf 121510263619740) (lf 3408225)) (node (lf 103914386137229) (lf 1153027619828400288) (lf 1062978719843958954) (lf 105563585773596)) (node (lf 11879653543) (lf 15906480331) (lf 136905641320661) (lf 15435874350))) (node (node (node (lf 1171471) (lf 16643981408) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 66526963769431) (lf 3359031)) (node (lf 1253401) (lf 103916399648939) (lf 1089999767986790562) (lf 3482023)) (node (lf 1318945) (lf 1630279) (lf 925743) (lf 12482723870)) (node (lf 129204227498123) (lf 53331750412361) (lf 1153058410180968664) (lf 136351656640566))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 131955422757064) (lf 16846315755)) (node (node (lf 43433863667727) (lf 16108003440) (lf 43433863667727) (lf 43433863667727)) (lf 12148170901) (lf 66526963769417) (lf 3359035)) (node (lf 88520954929289) (lf 1126003273486450842) (lf 1876195) (lf 3539315)) (node (lf 53328528793625) (lf 127008023060679) (lf 843823) (lf 786462))) (node (node (node (lf 4764917767) (lf 133053792796736) (lf 4764917767) (lf 4764917767)) (lf 3288719403) (lf 133605092909203) (lf 17181917406)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 121510733439131) (lf 3227973)) (node (lf 50029859676187) (lf 106115557187765) (lf 127008761233574) (lf 3506557)) (node (lf 1859747) (lf 13490512009) (lf 1990771) (lf 1335374))) (node (node (node (lf 110512261243017) (lf 15704342606) (lf 110512261243017) (lf 110512261243017)) (lf 12953460905) (lf 14832836821) (lf 3244301)) (node (lf 10182981059645553156114) (lf 35737953443865) (lf 68725987057749) (lf 3424599)) (node (lf 981886983818403986) (lf 1441187618644951072) (lf 7315742819) (lf 128653061865496)) (node (lf 100616656707719) (lf 128656552321162) (lf 1126034063570387122) (lf 1335420))) (node (node (node (lf 13624270987) (lf 15369715802) (lf 13624270987) (lf 13624270987)) (lf 102816619585683) (lf 122609976631495) (lf 3195173)) (node (lf 47832447049751) (lf 136902151184553) (lf 53332555735073) (lf 3162467)) (node (lf 8117414157133615939732) (lf 811075) (lf 132507057873101) (lf 10469769244)) (node (lf 15637815465) (lf 14832738445) (lf 1103514964915290292) (lf 1015854)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 63228026216531) (lf 16846250171)) (node (node (lf 14027202697) (lf 16644874360) (lf 14027202697) (lf 14027202697)) (lf 16443187381) (lf 136903762043081) (lf 3506491)) (node (lf 119309428007061) (lf 35738222026805) (lf 1892455) (lf 3375481)) (node (lf 53330676293657) (lf 117661167575174) (lf 7584194641) (lf 16107044894))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 3154468903) (lf 1089990970819895442) (lf 141303889133760)) (node (lf 5570256915) (lf 101167352037526) (lf 138003407855819) (lf 3162439)) (node (lf 32437673615371) (lf 103916399599773) (lf 132506789404873) (lf 10200793112)) (node (lf 1417379) (lf 14564270217) (lf 1666395641519685682) (lf 14631067738))) (node (node (node (lf 2885787659) (lf 1015886) (lf 2885787659) (lf 2885787659)) (lf 1466419) (lf 16443416725) (lf 3490073)) (node (lf 954862087250813074) (lf 101717107974297) (lf 68725987057693) (lf 3391835)) (node (lf 51129237069845) (lf 106115288670369) (lf 138004616012003) (lf 10201563160)) (node (lf 819747502366670982) (lf 6241787981) (lf 68727597867123) (lf 548910))) (node (node (node (lf 1207006484530044938) (lf 136354072559706) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 6863008549520194945170) (lf 999917878962176198) (lf 3244331)) (node (lf 118207768879239) (lf 1531963) (lf 1585320401323032608) (lf 3228009)) (node (lf 18144022454295) (lf 1679561) (lf 1080994218402152652) (lf 131951865233436)) (node (lf 8560118009301034123400) (lf 5436465167) (lf 1693419988130267192) (lf 12214452278)))) (node (node (node (node (lf 1105927) (lf 12885540928) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 102158438020455122562727954) (lf 68727329235005)) (node (node (lf 936845489046913160) (lf 131956831289446) (lf 936845489046913160) (lf 936845489046913160)) (lf 1499191) (lf 136903761928345) (lf 3375425)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 6912794663) (lf 3506553)) (node (lf 12953329817) (lf 5973352521) (lf 7583965233) (lf 376867))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 6241853525) (lf 3293443)) (node (lf 14161191059) (lf 66524279136309) (lf 9224371956933029609626) (lf 3359055)) (node (lf 102814874558611) (lf 851282596235411612) (lf 136905372803273) (lf 102264782405656)) (node (lf 1876137) (lf 50033081294923) (lf 138005152948403) (lf 15704809578))) (node (node (node (lf 2885902347) (lf 15369683030) (lf 2885902347) (lf 2885902347)) (lf 92484965266054652776169490) (lf 1540279456911474710) (lf 3490077)) (node (lf 17044108140551) (lf 136902151184567) (lf 121510666338508) (lf 3244381)) (node (lf 86322065875085) (lf 1153027620096901296) (lf 138004481728715) (lf 10469359644)) (node (lf 3288670217) (lf 7315496973) (lf 68727597867061) (lf 786478))) (node (node (node (lf 95118293049483) (lf 15435874400) (lf 95118293049483) (lf 95118293049483)) (lf 1482805) (lf 1777753) (lf 3162419)) (node (lf 819738705199775878) (lf 1414163272303001626) (lf 133606435250403) (lf 3309933)) (node (lf 1288047087694594062) (lf 1876173) (lf 925803) (lf 1335326)) (node (lf 90068884478223274941366282) (lf 12322785372643846045710) (lf 136905641238745) (lf 15369420854)))) (node (node (node (node (lf 1543626759) (lf 12885729344) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 133605361361107) (lf 1711436585126035516)) (node (node (lf 1543675923) (lf 133056611369066) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 1558296054712647754) (lf 3522881)) (node (lf 1269787) (lf 68723839311901) (lf 127008828350631) (lf 3375485)) (node (lf 811043) (lf 7047028745) (lf 1153054011597586608) (lf 12483584058))) (node (node (node (lf 10268778631) (lf 786510) (lf 10268778631) (lf 10268778631)) (lf 11216124826914795126824) (lf 14564368595) (lf 3514795)) (node (lf 12013756563) (lf 66524279136297) (lf 53332555817037) (lf 3293523)) (node (lf 120409073885339) (lf 35738222010401) (lf 8855486620552901755048) (lf 119856968712216)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 138005018468531) (lf 16241680498))) (node (node (node (lf 11476770955) (lf 136353804124246) (lf 11476770955) (lf 11476770955)) (lf 100617462112403) (lf 119311441748119) (lf 3440927)) (node (lf 30238650327059) (lf 106115288703129) (lf 14967070935) (lf 3440993)) (node (lf 121508719730837) (lf 9445602263833815416992) (lf 1126029664986939562) (lf 10469531676)) (node (lf 12416524455) (lf 13758980237) (lf 136905641320629) (lf 15704342574))) (node (node (node (lf 25840603750411) (lf 1015904) (lf 25840603750411) (lf 25840603750411)) (lf 4094107701) (lf 53332287348761) (lf 3408183)) (node (lf 31338296188951) (lf 138001394393267) (lf 827491) (lf 3359091)) (node (lf 18144022470681) (lf 47834058006599) (lf 876647) (lf 12885426206)) (node (lf 129205167022219) (lf 62128917192783) (lf 1153058410180968632) (lf 12214829110))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 1728595) (lf 16846315739)) (node (node (lf 9597698182) (lf 16241279077) (lf 9597698182) (lf 9597698182)) (lf 16443154611) (lf 66526963769369) (lf 3391803)) (node (lf 101715631349911) (lf 1126003273486385306) (lf 1908965) (lf 3309941)) (node (lf 53330676293663) (lf 118210990497927) (lf 647215) (lf 1875998))) (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 26941189316623) (lf 133605361344659) (lf 17249018097)) (node (node (lf 3422740499) (lf 16107143280) (lf 3422740499) (lf 3422740499)) (lf 100617327796375) (lf 122610245066955) (lf 3260741)) (node (lf 50031738724379) (lf 106115557187757) (lf 1908841) (lf 3539325)) (node (lf 434221) (lf 14564335817) (lf 64329148424243) (lf 14362001443))) (node (node (node (lf 900812294652502150) (lf 16107044942) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607913) (lf 16443449557) (lf 3178773)) (node (lf 86321931657363) (lf 66524816023593) (lf 53332555767837) (lf 3490135)) (node (lf 981886983818403978) (lf 106115557171361) (lf 7315742763) (lf 131951596797976)) (node (lf 127005875314855) (lf 1679437) (lf 1099011914909499570) (lf 12214255662))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 133603213631667) (lf 122609976631447) (lf 3227941)) (node (lf 100615582834835) (lf 136902151184537) (lf 53332287299617) (lf 3309923)) (node (lf 8117414157133615939724) (lf 630857) (lf 132507057873069) (lf 10469810204)) (node (lf 12416524425) (lf 8707854109071898132620) (lf 1117027413064843444) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 7315234829) (lf 63227757748243) (lf 16846119099)) (node (node (lf 14027202721) (lf 1015909) (lf 14027202721) (lf 14027202721)) (lf 16443220149) (lf 119311441666201) (lf 3522875)) (node (lf 119309428007049) (lf 35738222026781) (lf 7047274595) (lf 3408249)) (node (lf 10805813401) (lf 126457260597382) (lf 7584194609) (lf 16241279006))) (node (node (node (lf 11208351879) (lf 14630469699) (lf 11208351879) (lf 11208351879)) (lf 3154468879) (lf 1744981) (lf 3162371)) (node (lf 5570453523) (lf 100617260679318) (lf 120410684874907) (lf 3342663)) (node (lf 50029859659787) (lf 106115557138589) (lf 132506789404841) (lf 10939990040)) (node (lf 1482915) (lf 15638012041) (lf 1666395090623021106) (lf 1335392))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 63225878454323) (lf 1761367) (lf 3522841)) (node (lf 954862087519248530) (lf 136901614297269) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 51131384569883) (lf 141300197695665) (lf 130307900334283) (lf 10469228572)) (node (lf 1035920284480454790) (lf 7315529805) (lf 66528306159701) (lf 639022))) (node (node (node (lf 10537246859) (lf 14630748250) (lf 10537246859) (lf 10537246859)) (lf 8929043885775664726162) (lf 999917878962176150) (lf 3309867)) (node (lf 118209782161559) (lf 33539064487963) (lf 1585320401054597152) (lf 3342697)) (node (lf 18144022421519) (lf 1745097) (lf 1080994218402152620) (lf 133051376877596)) (node (lf 1400875) (lf 5302214727) (lf 1693419988130136120) (lf 117659958689846)))) (node (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (lf 12685025453) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 936845490254889100) (lf 136354877866086) (lf 936845490254889100) (lf 936845490254889100)) (lf 31339772796951) (lf 977398781112287384) (lf 3408193)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 128108608643271) (lf 3539321)) (node (lf 1335331) (lf 7047094345) (lf 62129454063665) (lf 1335342))) (node (node (node (lf 13356032135) (lf 1015875) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 7852466261) (lf 3326211)) (node (lf 10403111059) (lf 35737953558569) (lf 9224362949183415074970) (lf 3440975)) (node (lf 120407060603027) (lf 864795044384964764) (lf 136905372803241) (lf 105563317338136)) (node (lf 1482925) (lf 58829979639883) (lf 134706483585203) (lf 16107044899))) (node (node (node (lf 5033385995) (lf 128657222615126) (lf 5033385995) (lf 5033385995)) (lf 92487031301390908245950482) (lf 1540279456911376406) (lf 3522845)) (node (lf 30238650343447) (lf 101717107875993) (lf 121510666338460) (lf 3318163)) (node (lf 103914386186381) (lf 1153027620096901280) (lf 1126029664987136202) (lf 100066027552796)) (node (lf 7046832169) (lf 14027432139) (lf 112434528969722038816768052) (lf 827438))) (node (node (node (lf 11611119757) (lf 15704342624) (lf 11611119757) (lf 11611119757)) (lf 3825639475) (lf 53332287348821) (lf 3277107)) (node (lf 963853893275631750) (lf 1414163272302936090) (lf 1053968771944571042) (lf 3342701)) (node (lf 1288047087694561294) (lf 1876181) (lf 925799) (lf 376862)) (node (lf 102815948431499) (lf 1712209) (lf 136905641238713) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 126456722931776) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 120410819158163) (lf 2105595)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 1396146124410372118) (lf 1558296054712647706) (lf 3547567)) (node (lf 17044376608787) (lf 68723570810909) (lf 127558852821190) (lf 3391869)) (node (lf 1368227) (lf 14027399367) (lf 1085497268139327664) (lf 12885426211))) (node (node (node (lf 11342520455) (lf 827470) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 14832804051) (lf 3547567)) (node (lf 14161240211) (lf 66524279136281) (lf 68725987057755) (lf 3342675)) (node (lf 120409073868947) (lf 1441187618913452080) (lf 9150634525732254580904) (lf 10201333784)) (node (lf 1368103) (lf 129206375243915) (lf 133605898215603) (lf 16643981347))) (node (node (node (lf 13624254603) (lf 14362312790) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 122610110881991) (lf 3490079)) (node (lf 47830836371475) (lf 136902151184565) (lf 14967062742) (lf 3490145)) (node (lf 121508719730829) (lf 581699) (lf 1126029114627145898) (lf 10469621788)) (node (lf 11342766217) (lf 14832771277) (lf 134706483601589) (lf 16107044910))) (node (node (node (lf 43432789794827) (lf 15436914790) (lf 43432789794827) (lf 43432789794827)) (lf 4094074901) (lf 66526426882073) (lf 3424567)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 860261) (lf 3391859)) (node (lf 35736342749213) (lf 43435608825863) (lf 876623) (lf 639006)) (node (lf 837764100167843978) (lf 62128917192781) (lf 1153058410180837560) (lf 105565599039546))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 63227757764691) (lf 16846315707)) (node (node (lf 9597722761) (lf 16242221170) (lf 9597722761) (lf 9597722761)) (lf 12685090997) (lf 136903762043093) (lf 3440955)) (node (lf 101715094462601) (lf 1126002723126591642) (lf 1941733) (lf 3342709)) (node (lf 53328528777241) (lf 127007083520135) (lf 1974385) (lf 15435874334))) (node (node (node (lf 11208302727) (lf 12885917760) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 981902380739747986) (lf 17249018049)) (node (node (lf 5570224147) (lf 136355683172466) (lf 5570224147) (lf 5570224147)) (lf 101167352135846) (lf 122610245066907) (lf 3293509)) (node (lf 32437673615379) (lf 106115557187741) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 1666395641519816786) (lf 14362632278))) (node (node (node (lf 1138699) (lf 16241279054) (lf 1138699) (lf 1138699)) (lf 16174686377) (lf 14564368533) (lf 3277077)) (node (lf 99516339658901) (lf 66524816023577) (lf 68725987057741) (lf 3539287)) (node (lf 981886983751221386) (lf 141300197728441) (lf 7181262891) (lf 133051108442136)) (node (lf 127004935774343) (lf 5436448843) (lf 1126033512673722546) (lf 12482723886))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 133602945163411) (lf 118211661586583) (lf 3309861)) (node (lf 118207768879251) (lf 136901614182553) (lf 1585320401323098192) (lf 3342691)) (node (lf 8117414155484147122316) (lf 696397) (lf 130307900154029) (lf 15369207836)) (node (lf 15637881001) (lf 5436465227) (lf 2039929) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 12483264570) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 63228026183699) (lf 1130536563082215610)) (node (node (lf 792721504878035080) (lf 1876092) (lf 792721504878035080) (lf 792721504878035080)) (lf 16443154581) (lf 136903762043033) (lf 3244349)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 7047274567) (lf 3424633)) (node (lf 106113677893785) (lf 1646665) (lf 7584161873) (lf 16643981342))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 6241820755) (lf 3187075)) (node (lf 10403094675) (lf 1515577) (lf 9224371956933029675210) (lf 3162443)) (node (lf 50031738740763) (lf 106115557073053) (lf 136904835915977) (lf 10200924184)) (node (lf 1417385) (lf 8560262142083443769480) (lf 138005152948451) (lf 1876131))) (node (node (node (lf 2885804043) (lf 14362083414) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 47834326425623) (lf 3244315)) (node (lf 1237015) (lf 106115288719529) (lf 121510733455517) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 141300197695649) (lf 130307900334251) (lf 10469269532)) (node (lf 1035927981061849222) (lf 5436448781) (lf 68727329415221) (lf 14362001454))) (node (node (node (lf 11610988683) (lf 827488) (lf 11610988683) (lf 11610988683)) (lf 8929061900174174208146) (lf 999917878962077846) (lf 3359023)) (node (lf 118209782145171) (lf 32439015923739) (lf 1859683) (lf 3359083)) (node (lf 17044242358287) (lf 1876169) (lf 1067481769849749676) (lf 136349911810076)) (node (lf 32438747504683) (lf 5302214671) (lf 1693419987324829752) (lf 12214599734)))) (node (node (node (node (lf 2617319431) (lf 119859653066816) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 133605092925651) (lf 1711436585663037500)) (node (node (lf 936845490254889096) (lf 15436054630) (lf 936845490254889096) (lf 936845490254889096)) (lf 1396146674501828646) (lf 1117012018828214424) (lf 3440961)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 128108608643239) (lf 3187075)) (node (lf 352291) (lf 5436416009) (lf 141303419347177) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 14362001486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 6241820693) (lf 3350935)) (node (lf 12013723795) (lf 35737953558553) (lf 9224371956382669815962) (lf 3457359)) (node (lf 102814874558603) (lf 1581121) (lf 132506789159081) (lf 10201186328)) (node (lf 1876141) (lf 50033081278475) (lf 138005018599635) (lf 16107462768))) (node (node (node (lf 9597722763) (lf 131955757547606) (lf 9597722763) (lf 9597722763)) (lf 92487031319405306755432466) (lf 122610110882003) (lf 3359007)) (node (lf 47830836387863) (lf 136901614297257) (lf 121510666272924) (lf 3375457)) (node (lf 103914654638221) (lf 1153027620096835744) (lf 1126029664987136170) (lf 102265050841116)) (node (lf 7046897705) (lf 14832738507) (lf 112434676557187076642734132) (lf 1876014))) (node (node (node (lf 13758603405) (lf 16107044960) (lf 13758603405) (lf 13758603405)) (lf 4094074931) (lf 53332287348809) (lf 3309875)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 1089997568963535010) (lf 3285391)) (node (lf 1288046537603203086) (lf 125358554317000) (lf 925775) (lf 12214255646)) (node (lf 129205167038635) (lf 53331750412365) (lf 141303956185305) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 128655746220096) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 133605361377491) (lf 2105567)) (node (node (lf 3422724115) (lf 15704490090) (lf 3422724115) (lf 3422724115)) (lf 101717107957927) (lf 1558296054712582170) (lf 3178821)) (node (lf 17044376608779) (lf 68723570745373) (lf 127558852821158) (lf 3416479)) (node (lf 1400995) (lf 14564270279) (lf 1153054011597390000) (lf 12886237248))) (node (node (node (lf 11342651529) (lf 1876046) (lf 11342651529) (lf 11342651529)) (lf 132504104607917) (lf 16443416787) (lf 3383707)) (node (lf 14161436819) (lf 35737953542169) (lf 53332555816989) (lf 3359063)) (node (lf 120409073868939) (lf 1441187618913452064) (lf 9150666052578913616040) (lf 15369175064)) (node (lf 30239724216359) (lf 129207314768011) (lf 1126034063570518226) (lf 16644333688))) (node (node (node (lf 10403045515) (lf 14630518874) (lf 10403045515) (lf 10403045515)) (lf 102816485367955) (lf 122610110881943) (lf 3522847)) (node (lf 30238650327047) (lf 136901614280857) (lf 53332555800657) (lf 3514795)) (node (lf 6936696433977169445004) (lf 614467) (lf 1941613) (lf 117658213859356)) (node (lf 15637749927) (lf 15906513101) (lf 136905641074869) (lf 16241279022))) (node (node (node (lf 25840603750407) (lf 15705350250) (lf 25840603750407) (lf 25840603750407)) (lf 12416622771) (lf 66526963769429) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 893029) (lf 3424627)) (node (lf 53328528793629) (lf 47833655336967) (lf 876591) (lf 14362001438)) (node (lf 1053936882281627786) (lf 16174948557) (lf 1153058409375531192) (lf 12482887738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda455c5771081 0x22ac44948ad874a 0x15d42c187dc9127 0x1c9c32b48939126) (w 0x1d12455c6930caf 0x22be4518877090a 0x1a6234dc63d0d35 0x22c632e83430c76)) (q (w 0x1c3a459c11b0605 0x22de34b88b58e22 0xdda45cc4f30a39 0x1c9c33748bb891a) (w 0x22f638886da8cdf 0x17b427688bf8e1e 0x230e0c284ec9183 0x5d4462c6570dad))) (q (q (w 0x2326393870a918f 0x19e2341c7270d05 0xabc15448c99192 0x23360ef853e9197) (w 0xaa2467c3d51159 0x197a468c0e504ce 0x234e0b9865f8c7a 0xaa246ac2650551)) (q (w 0x3ac23748d7819e 0x236e097817291b3 0x71429081e7054d 0x684134801091bb) (w 0x19ce38b867291bf 0x9560d382550cc2 0x105c23684450b7d 0x14f2470c61f0c3a)))) (q (q (q (w 0xcf2471c3a10a32 0xa2c2f248e5861e 0x23a6013804491cf 0x23ae1ce83a508dd) (w 0x5d2459c3091165 0x9aa476c18301aa 0x1a0c34948ef84fe 0xc3c19f82f111e3)) (q (w 0x1c2435148f3830a 0x133626683690da6 0x5d2369c48f0bfd 0x6ea455c3411156) (w 0x1c7c36c48f585b6 0x23e627588f78e3a 0x1b7247dc63f0e35 0x23f634c86dd8dbe))) (q (q (w 0x1be435b48ff89d6 0x18e631c867c8d6f 0x2314275467d8536 0x1c7438f86948df3) (w 0x1b22481c3411203 0x241e36b89058e4e 0x1a12484c63b0d15 0x242e32c86858e3e)) (q (w 0x42484c9090d9d 0x1f0c00847ab8f56 0x1e7e3cf8010921b 0x423d6c7ad0021) (w 0xb8447a479b8f36 0x22ee24488ba91eb 0x50e0a2800b0285 0x5161bb87af0021))))) (q (q (q (q (w 0x17b233cc7270cf1 0x19e434947af916e 0x244631d867e921f 0x196c489c7110d85) (w 0x1afa48bc455122b 0x246638586bf8e4e 0x4248dc6390cb5 0xae442d47998f32)) (q (w 0x1b5a48ec8150fda 0x1c7c38e491f8d7e 0x18ee31d865c9243 0x21e232ec48f0bf9) (w 0x248e3f788190572 0x1e9e42987a70375 0x6ea429c69f06d1 0x1df23e1c88f0f86))) (q (q (w 0x149a492c78b0aee 0x204a493c5790b06 0x19a2494c8210aee 0xc0231bc1a70c6e) (w 0xd02334c30300ca 0x684156492b91fa 0x2ec008492d833a 0xbcc342867a925f)) (q (w 0x13cc2ab4931853a 0x1ace39386b29267 0x1f7249ac71f0d95 0xd5a49bc7d90a52) (w 0x245c0ba4939847e 0x24f63ba87cf1277 0x24fe3c385810ef9 0x2506187830d0ee1)))) (q (q (q (w 0x250e3a9831b0fc5 0x1f244a2c5851025 0x22c64588174928f 0x424a4c7950021) (w 0x1e8c008492d925a 0x33614180cc8f47 0x252e28185090b7d 0x1226244841908d9)) (q (w 0x14f20e6c19d0399 0x25362cf859b074e 0x253e19182590601 0x254628285090bf5) (w 0x254e07282630551 0x25561d283a90b41 0x255e44c857f0fb9 0x255c2bc85730fb5))) (q (q (w 0x19c2ad84f892af 0x1f3c23c87e092b3 0x1f4c2bf887492b7 0x21ec260885e92bb) (w 0x8742ad495f8ec6 0x1c9c37749618422 0xc4c0f882f48ddf 0x1bfe38886fe92c7)) (q (w 0x18404749658d0e 0x1c9c37d496780b6 0xcfa4b5c69312d3 0x1c7c33d496d9202) (w 0x23ee47d86fa92df 0xc0a4b8c5070add 0xcfa4b9c27f050e 0x1c5c31649758d26)))))) (q (q (q (q (q (w 0x69c001866112ef 0x17362e685ec92f3 0x1bf24bdc4850bd9 0x1bec2d446fd8e3e) (w 0xa31fc24b0c7e 0x16aa316c62f0c5a 0x23242f7462f8b96 0xae43a446fb8536)) (q (w 0x23c417a497d856e 0x1f1415c87c892ff 0x18f631e868c9303 0x13da346c2bd12f5) (w 0x1c6a27bc1a30a06 0x260e179897b8d06 0x15724c2c4cb0c29 0x18624c3c06500ce))) (q (q (w 0x18c2ae49839306 0x93c179498980c2 0x263629585989317 0x1a7c35cc7170d71) (w 0x1abe38b86ae931f 0x20924c8c5cb1095 0x107c25b4993857a 0xc4c3ac49958c0a)) (q (w 0xc401a8470932f 0x266e22183769333 0x16642cf81e30a79 0x12b6256846c933b) (w 0x178a4b7c96f0d95 0x267e2fc85ff0516 0x7324d0c47d0bd9 0x268e15682a903b6)))) (q (q (q (w 0xd5a396c72d0021 0x1a7a4d2c359050e 0x1a7e1b4800312ee 0x267a0d4c1a90021) (w 0xab24bbc5f90a12 0x99418349a784ca 0x13d628184f49353 0x13a24d5c39f0715)) (q (w 0xdc426b492b9256 0x76c0dd44d589aa 0xaa4156828703ee 0x135e1328303060e) (w 0x16fa4d6c8bb11b1 0x106c25889af8892 0x17e40f385fc9363 0x26d630e86689367))) (q (q (w 0x5c44dbc8c509d1 0x12dc1eb84b09373 0x26f606b81709377 0x26fe30382650b8d) (w 0x19624e0c25b0551 0x25bc14c49c38e3e 0x25be205824f093a 0xece1d983b70d3d)) (q (w 0x5d21dbc90b05e9 0xcfa4e2c2991236 0x1ebc19f49c78636 0x15be1f0856e9393) (w 0x272e31482450b35 0xe8e01483a30089 0x14a42d041e583ca 0x13b24e7c61f139b))))) (q (q (q (q (w 0x5c24e8c455123e 0x63c1aa49d3825e 0x1b2e4e186ca93ab 0x270e097849f13a6) (w 0x17bc11985250b41 0x15ba4ebc2c70686 0x27662d085990432 0x276e30486030855)) (q (w 0x2776142828d0601 0x5c24efc8c509d9 0x11ec48b49e18242 0x188a4f1c9bd01ae) (w 0x10541e049e58c0e 0x9402249e786ee 0x127a4f4c099012a 0x241c27449eb897a))) (q (q (w 0x1b7c38049ed893a 0x1ac24f7c6cf0b4e 0xc1dc86350d22 0x27c613285c08d63) (w 0x6bc0ec85a10ae1 0x17924f9c61f0396 0xa144f9829f0bfe 0x109c28f85bf0b8e)) (q (w 0x26ac1b683a1073a 0x180c2ab861f0716 0x159429f49f389e6 0x17742ec81bb13eb) (w 0x6ec2fe89f493ef 0x170421d825d053e 0x180c1bb89f70b7e 0x17924fac1df0c3e)))) (q (q (q (w 0x27e62df85c7050a 0x14ac4fdc5770fb9 0x148c0ef81cb13ea 0x13cc3eb87950a3a) (w 0x26040bc833e93eb 0xc9c0b083090f92 0x1f1c3a984d7060a 0x1b244f5812f0246)) (q (w 0x1c6c38f87270d2a 0x1f8c25e86150e3a 0x176422584490fc2 0x16fc3e983770b92) (w 0x118c1c184690eea 0x1f343e889f513e6 0xef402e80670abe 0x15742ab83b1077e))) (q (q (w 0x13cc30187d70f2a 0x1774135405d8016 0x1742df85c703f6 0x2c301879509e6) (w 0x135e2c087d88897 0x112e22586c98f9a 0x1f22393c9110d89 0x22f427449118492)) (q (w 0x24540ba46c38d86 0x22c08748bd88a6 0x27ce4ef81708117 0x245e071891702e1) (w 0x27d630181fb1351 0x7144fec52d0a3d 0x7e42ee81bb0ae2 0x1e54279805d0b7e))))))) (q (q (q (q (q (q (w 0x1761b886030fae 0x1b224ffc48509d1 0xd6202ec44b00ba 0x12f43f1444b8486) (w 0x280e27986c89403 0x157446f821303f9 0x17450186030b8e 0x77c4fb4a038f2a)) (q (w 0x136c1c5851d0a46 0x15342df83c10d92 0x1f5c3ca805d1406 0xaaa02ec3710c06) (w 0x2752501c1c305aa 0x1aa41b44a05864e 0x281e01d810e8d53 0x6ec2b881c713f9))) (q (q (w 0x147401a851e838f 0x17740e381af13ee 0xdc430184f30b7e 0x1e5402e86c9038f) (w 0x3b4397405d8fae 0x2826480861a93fb 0x1852505c3f509d5 0x18a43114a0d91ee)) (q (w 0x1b1636f86c4941f 0x7f2508c1fb11bd 0xd62509c26b0016 0xe3423548f591ea) (w 0x285e4ad87d2942b 0x2866370869b138d 0x11b2340c69d0d01 0x17aa50dc46b0066)))) (q (q (q (w 0xc3c3e44a1d855e 0x286650c84e8943f 0x1f1a510c31305e5 0xa743e24a238602) (w 0x14b428f81bd038a 0x15dc3ee85650376 0x185438e871f0cf6 0x157c3eb8795097a)) (q (w 0x11b43e687d3019e 0x11142ee85c900ba 0x16fc3f185c70496 0x1c7630186c909e6) (w 0x27dc512c38b0a39 0x28924fbc4f3035e 0x27dc2b881bb0a5a 0x71c1b887d10e3a))) (q (q (w 0x16fc2ee87950fae 0x1c7630186c909e6 0x26c42578067125d 0x16fc2e384490e3a) (w 0x1e5436484f3038e 0x17602e86030fae 0x5ca0e3ca1b1429 0x73238ec4eb118a)) (q (w 0x231615382a90062 0x1741bb85631125 0x2844509492f8fae 0x147428f8035038a) (w 0xa140dd85e50a62 0x13cc2df85c70aba 0xddc1ec8567125e 0x180c3eb879500ba))))) (q (q (q (q (w 0x24be0c2877480bb 0x27de184830f1445 0x1f22508c0e302e1 0x187c0bc818506ae) (w 0x1cbc12488f49427 0x5e40c281830f92 0x114a47ac7d70f2a 0xaa250ac6db1226)) (q (w 0x76c2ff4a238172 0x1572512c5310a3e 0x71428f4a2783fa 0x9742e04a298a62) (w 0x15dc3e64a2b8bb6 0x1a8c1b44a2d8fba 0x147c01a838a8d47 0x148a518c51d145f))) (q (q (w 0x17e2466c51d119a 0x289a519c5290c4a 0x72c2914a278782 0x98451380050716) (w 0x28c429681bb04ba 0x10fc2e084f30c06 0x158c1bb841b082e 0x1f5c3ca8a2d0aca)) (q (w 0x1b24279805d0c06 0x289e0ef853a80bb 0x127a51ac5c90c31 0x1a9c1b44a37825e) (w 0x28e61ff859e8d4f 0x121423680e70e5d 0x83c2cf4a3b88e6 0x263e4c78368947b)))) (q (q (q (w 0x1b3a488c1851221 0x4fc25b46cf8dbe 0x290606b8774947f 0xf02521c0e30531) (w 0x29162ab855500d2 0x1f244c082c713f9 0x291e22281c693fb 0x7f2524c3270605)) (q (w 0x1f1a17cc2f90422 0x26c408d82fd05ee 0x17a2525c24b03da 0x1f84518895b0a4a) (w 0x1c443438a4a949b 0x4450d8a4d0e1e 0x17243ca89b10176 0x16fc2ec84450b8e))) (q (q (w 0x167c1fa84ec9497 0x1c4410786db1426 0x1dd4296870f0376 0x136c518895b149a) (w 0x1f5c1e08a4b0c3e 0x1e5403482f9050a 0x1f4c1b885d9145a 0x24cc2e385bf0b92)) (q (w 0x180c02e84f30aaa 0x25ec30c470f8d92 0x1f1c3e4830f05e2 0x6ec10781f706a6) (w 0x1f5c3ca85310bea 0xa1412585c903da 0x289413381ca8beb 0x28c401a845d0022)))))) (q (q (q (q (q (w 0x12f42fa851d0a3e 0x16fc30f87e313f2 0x24cc2e3806905f2 0xeec3e887d30f2a) (w 0x15543eb870f06ee 0x1b24301805d09e6 0x17d6312862285f3 0x1c3c17c8a2d13f2)) (q (w 0x180c36484f30fae 0x1b26294859885f3 0x1c3e1548031054d 0x17f2388c0670781) (w 0x774474479585a6 0x2c605880cc91d3 0x9ba066c1a309e9 0x6740e5426f8342))) (q (q (w 0x73e0ce81ce8397 0x178a27ac5090bc1 0x68c27c45e18a12 0x9b60d0826c89f3) (w 0x7fa0fec19f03f9 0x68413841ff833e 0x178e28288e284e3 0x239a135c1a104d5)) (q (w 0x14242f248e38a12 0x14ee282853a8bcb 0x15c229fc5050a7d 0x141c2b545718a0e) (w 0x15b6283856c8ad7 0x23ba29ec5050a79 0x136c4ca48e78342 0x24ce301893291df)))) (q (q (q (w 0x149a0f9c19703e5 0xd7c1dc452789fa 0x175e28085d68773 0x95a2eac5010ba9) (w 0x66412942578332 0x158627f856084a7 0x1042209c3610825 0xd741c0441186c2)) (q (w 0x66e0cd84f086bb 0x12221c0c4fd124d 0x3a4501448981ce 0x249e30289b089e3) (w 0x1ac212ac19904a9 0x68c4ac46b186be 0xece1af83b292b3 0xa319c6330005))) (q (q (w 0x18c400146358c6a 0x18c633081a68007 0x69a330c663034d 0x199c0d346638cca) (w 0x19963508368834f 0x19421b4c6a506d1 0x1b7c32546518e3e 0x194e36f86528c97)) (q (w 0x1952326c69d0c99 0x1c5c37146558d3a 0x1a7638b86aa8ccf 0x1992330c7190cc1) (w 0x1c2437546658e32 0xe38480028d43 0x1a8a331c7090cc5 0x1bdc32046a38e12))))) (q (q (q (q (w 0xda637b83688c83 0x18ca352c6d50d75 0x1b5435346338daa 0x18d634886348d4f) (w 0x420cec19d0021 0x68c00841ad835a 0x6560ca80108347 0x420cfc19f0021)) (q (w 0x6ac00841a18342 0x1a463b980108357 0x42355c7b10021 0x1edc00846bb8f76) (w 0x1b7e3a880108dab 0x42371c7bf0021 0x240dd40118f66 0x3600681ba8013))) (q (q (w 0x66a007c00f0375 0x13e20cdc4fb06c6 0x77c2f141bb8a06 0x13e6032895886c7) (w 0x7f227dc18313c5 0x14f42d045e3847e 0x26744b88219035e 0x1bae0928a208a7b)) (q (w 0x1bde00680090341 0x5ca384c06503fd 0x18cc33b47178d96 0x196c45a85ee8e33) (w 0x1d4621e89ae8e3f 0x1dce2e0843f0b8d 0x5d407080dd0c69 0xc6618c86368f63)))) (q (q (q (w 0xd5a3d9c5d91465 0x28241a047b7865e 0x1efe05f84268f77 0xd024acc5e50b85) (w 0x22dc2f749958466 0x8cc292899d8686 0x25224d7c59f0b32 0x26c6006800f0012)) (q (w 0xd5c17082db047e 0x170a4f1c7d706aa 0x14a44ec4a03880a 0x232e12588ca9443) (w 0x16842af82330f75 0x25223ddc5290b32 0x4ec3e34a2d8392 0x271c19f8753061e))) (q (q (w 0x293e2e485be9497 0xeca528c38908e1 0xece24e849f081e 0x26c2529c55f0c29) (w 0x29563eb82dd05c6 0x167a52bc6cb0939 0x8cc52cc61b0abe 0x1bac2d2849c94b7)) (q (w 0x240c30c46eb8c32 0x240e2e584c10636 0x29762ae82130ae1 0x297e2b086a70de5) (w 0x1ba42934a618416 0x169a532c66114c7 0x2d44a445118a22 0x2522533c46d1436)))))))) (q (q (q (q (q (q (q (w 0x12bc25880b500ce 0x1054534c46d1436 0x22d434989d694d7 0x1ac2536c65b0cae) (w 0xc941ab43c98792 0x46c0b84a6f847e 0x29ce2948a3094e3 0x1bae26081250dd5)) (q (w 0x130609184c10939 0x126a53ac24b0605 0xbc23849ef93de 0x17a4292859894ef) (w 0x26c253cc6cd116a 0xfa427349b18fae 0x24d448986d908a2 0x247c22846cd8d9a))) (q (q (w 0x126c1f383ed09ce 0x75c29343ed8d9a 0x247e48887748d9b 0x5ca53dc40b07d9) (w 0xec424d4a7d87de 0xbe427984050aaa 0x2a0612089b094ff 0x10aa541c18b067d)) (q (w 0x2a16237846b0172 0x166c1ad85251439 0x28760c289110f92 0x278e49789e30f91) (w 0x185430c820b0ac1 0x5cc00d83b2950f 0x2a2637885608767 0x2a2e1c1852b0a39)))) (q (q (q (w 0x1dd2546c2850605 0x1f6c2b28a8f91ea 0x1f2419787529523 0x1dd40c2817f143a) (w 0x2a4439088b5151e 0x13bc2d44a1d8b96 0x2a4e49787c89523 0x287430c830913c5)) (q (w 0xecc4e949e38b96 0x182c31143b3825e 0x1dd41d987c7143b 0x27aa54ac7930faa) (w 0xf143534a7d94fa 0x13bc0cd8a450dca 0x46c181824b0b52 0x1dd41d987c714fa))) (q (q (w 0x157c1848a950c42 0x25a449086150c32 0x1b5c36c865f120a 0x1f544f184eb0dc2) (w 0x1f6c24c87930f96 0x278e2e585810afa 0x9cc19582d51361 0x1f1412983030552)) (q (w 0x1d4c31a860b01be 0x4b406787c70496 0xecc2d4811b0246 0x24144b4817302ea) (w 0x2a1c392871b0cbe 0x66c4f7840f0eea 0x1aa437886750dca 0xfdc35183690d4e))))) (q (q (q (q (w 0x1f5427283e707d6 0x15f43ed87930f96 0x6343a943b38b02 0x24143ba8a7d0246) (w 0x13ac37086d70cbe 0x172c1d989e302f2 0x120c2bb87dd0fc6 0x1f84242872f08fe)) (q (w 0x286c51d8948881f 0x92c0fd85ab080a 0x13962398303060a 0x139408d8a7d0ee9) (w 0x1864184830f0f8e 0x197c48289691242 0x13ac37086d70db2 0x1f8c49785cb0766))) (q (q (w 0x187c30e86290f92 0x11fc242872f081e 0x1f743f0895b0906 0xece2be87db0aee) (w 0x298a207c24906ad 0x17b420481d70cca 0x241445a849b0bd2 0x126a272c71b0e42)) (q (w 0x1bc453c86a30812 0x139430a8a870abe 0xfd41f383f907ee 0x13962e5857d0b02) (w 0x1bd42938365150d 0x75c13d86370dda 0x18642f485ed0416 0x1b6c49088b50c2a)))) (q (q (q (w 0x139433ac4e70db2 0x1f2c3ea87e30b96 0x15dc3ee87e10f26 0x13961d9857d0b02) (w 0x1b9c125819b0b51 0x26044fe86370552 0x82c18b81d7055e 0x185430c85e90bda)) (q (w 0x1b6c4b48921116a 0x24bc27486d70db2 0x18a43e487e30b96 0xecc53d87cf09ca) (w 0x1e4c3ea85810afa 0x28042bb87dd0fc2 0x13962798a8a8767 0x1f7c02e86f589ae))) (q (q (w 0x166a390c57d0fb6 0x4524f1c59f074e 0x9842e088e3051e 0x148c0fe89b1004e) (w 0xe24075820f0a5a 0x108c4a4859f0b32 0xbe41de837107aa 0x13cc2728555148a)) (q (w 0x1c842c087d91266 0x12642be87db0c06 0xecc3ef895b08e6 0x27ec3f084850e5e) (w 0x27be1a187c8851f 0x252446cc38911b1 0x1f642798555077a 0x105c21183770b02)))))) (q (q (q (q (q (w 0x1f6c3ef87d705f2 0x11cc242872f0afa 0x15f43ed86f50e42 0xa3c30f861d0fbe) (w 0xecc3f0895b13f6 0x18a412485a0851f 0x298e2be87da93fb 0x24253cc6291525)) (q (w 0x5e4291802d004e 0x1b644a484e90712 0x24d41de83db07aa 0x1f642798a7f0aaa) (w 0x105c21183770b02 0xa3c39087d705f2 0x1f741d987df0c06 0x1f743ef86f50aee))) (q (q (w 0x1bd653183b30aee 0x1c8630184f313f1 0x1f5c02e836d09ae 0xfb420283b30fbe) (w 0x298c14786f50f9e 0x160427987d894fb 0x180c17c836b148a 0xfb420287df0932)) (q (w 0x1bd43e78a7d14c6 0x1552147c28f0766 0x280414743b389e6 0x2754520872e851f) (w 0x1154053841287db 0x5b43ba40a788a2 0x1bd60bb877482db 0x280602e852b1171)))) (q (q (q (w 0x1dd21adc91f06b5 0x130c3f14a419186 0x13b41f587b094fb 0x12cc30f877511ea) (w 0x4e41df865f0db6 0x25243638913008e 0x1aa4202842508a2 0xe3c1bc838713f2)) (q (w 0x1742b28a0106da 0x1e4c3e587d50fae 0x13cc304895b0f9e 0x29a023c57d0fb6) (w 0x1761f483f9131e 0x1f5c1bb841b05f1 0x10941c38948814f 0xdb429589f91172))) (q (q (w 0xecc03483bb014e 0x131c3a980471266 0x1f5c27987e30996 0x15f43ed86090972) (w 0x17a436685ec808f 0xd0c14a82528d9b 0x8cc12487c9061e 0x287c12947b184ee)) (q (w 0xc24157829507da 0xc0c3e3429584ee 0x263e184830f1496 0x1f2450fc19106ad) (w 0xc241258295131e 0x1f242a889f6852b 0x154630f8629095e 0x101420687b1052a))))) (q (q (q (q (w 0xfa4271845108aa 0x15f43ed86090972 0xa5612584cb0ea6 0x13b42028551151d) (w 0x185c12582950b4e 0x25a449086dd0b52 0x1c34389869b0d7e 0x66c36687150e16)) (q (w 0x1a9c37486e50cee 0x12e43e587d50cca 0x172c26386090b0e 0x15f43ed85650abe) (w 0x15462a684b4852b 0xc3c3e38a4d0276 0xc2415783ed0f92 0x248445a86170bda))) (q (q (w 0x1f3c3f086d90db6 0x263e2af860912b6 0x256c4c78a8f09d9 0x1534518498f8aca) (w 0x263c30f8597095e 0x1f3c2288455080a 0xd6a2cbc60912b6 0xabc19d87c90c52)) (q (w 0x13b42f6830902f2 0x248436d870b0c2e 0x165c36089130d7e 0xa541c783f906f6) (w 0x256c3e784b90abe 0x1d4c3f087df0b96 0x1f4402387e30996 0x16043ec857d0fb6)))) (q (q (q (w 0x1ec42d44295851e 0x1c2c34d89690682 0x17a40cd87c90e2a 0x103437286770492) (w 0x115435385250466 0x138c2cc859f08a2 0x1f541fa83e907f2 0x172c263857d0f96)) (q (w 0x83c50987748677 0xd6e30484af0ab6 0x5b622a816d07e5 0x24bc19082ed0de9) (w 0xec40b683f1089e 0x185c184827706b6 0x101454782010ac2 0x1b742d485a709da))) (q (q (w 0x197c35989691242 0x1c54385870d0e26 0x1bc437286cd0336 0x1a8c35386e90d1e) (w 0x161c3e587d50cca 0x9de2e5857d0fb6 0xaa4526824b1521 0x1f3c18483ed1302)) (q (w 0x256c2f682af019e 0x26c2176c7e10b96 0x272c11f83ed065a 0x8cc17683410f92) (w 0x17b429282af0b36 0x1a6c4b488b50bd2 0x13b437086d70db6 0x1f842e5895b0f9e))))))) (q (q (q (q (q (q (w 0x2a3c108835a85db 0x22a190c6090ab6 0x16642cd872f0192 0x17b429282af01f6) (w 0xddc35a88b50bd2 0xc841d883bb02da 0x101406782ed02f2 0xe3c1bd845108aa)) (q (w 0x12e43eb833b04ee 0x172c263895b0f9e 0x132c3a987e10fbe 0x1f6c3e880470fc6) (w 0xa3c2c087d90afa 0x234c3ba408b852a 0x12c4366811b0e2a 0x114433284050dd2))) (q (q (w 0xfa41f583f909c6 0x182425c87cb0faa 0x28b207dc57d0fb6 0x12c415583bf026a) (w 0x115420280cf095e 0x1b320b6c60908a2 0xdec13bc6650dd2 0x17b4157898102da)) (q (w 0x5b63ec87cb0faa 0x5b438986dd1481 0x187c31487c901f6 0x256c3e784b90116) (w 0x1f7c2e584c70b0e 0x1f8c26587530fc2 0x15f43ed87d1008e 0x22e14785810fb2)))) (q (q (q (w 0x166c1fa891f09d9 0xfe452040fb8b32 0x3ec31487c904ee 0x1b6c38585e90a4a) (w 0xa5404589130d7e 0x1f7c3f184c70b96 0x1f843e587d5008e 0x16043ec858712b6)) (q (w 0x27ec53e828f0fa2 0x169c0568410808f 0x1c2c4b4808b8b52 0x214c35c85cb04ee) (w 0x107c27282f8815b 0x2b4372819a81f7 0x22ec53340ad8d4e 0x12bc25883bf0776))) (q (q (w 0x5b630484db0fae 0xa562b183bb0aa9 0x1b742768a790c45 0xbb630484db0e26) (w 0x25241c489990a41 0x12bc25883bf026a 0x167219dc60909b6 0x4ec0fe820f07fe)) (q (w 0xeec2ad84b300ca 0xcec20a83770ac6 0xfe417685e90a4a 0x172c3a980ad071e) (w 0x1f543eb84cb098e 0x136c22684b90f96 0x1f6c07d87df0c12 0x1f642bb87dd0afa))))) (q (q (q (q (w 0x1f8c26187d10b02 0x2b6023828f0fc2 0x12cc21081391291 0x32176c4db095e) (w 0xf6c048433b865a 0xd6e0788a508123 0xddc4a483831359 0x136c3eb83bb077e)) (q (w 0xf6c46c82ec87b7 0x18240b68a6b0842 0x16042be87d90fb6 0x1f44265875309b6) (w 0x121439784730972 0x2b414780470fc6 0x107c53440478fc2 0x2a1a056c4db0c0a))) (q (q (w 0x9dc378870d1242 0x1bc20b6c5cb0d46 0xbb654386cd0d42 0x1b0435f89210e16) (w 0xfdc0b6840708a2 0x15f42c083e907f2 0x16042e586750b96 0x1f2c3ea87e30afa)) (q (w 0x15dc3e787e10f26 0x246402e416d808e 0xfdc1fc858104ee 0x75c31b86ec84ef) (w 0x17b4366820b04f6 0x1c2c30a86190bd2 0x114436086bf1242 0x9dc2168721080a)))) (q (q (q (w 0x9de1fc83e90b02 0x129454785650765 0xa3c3e886050c46 0x16043ec857d0fb6) (w 0x244c36d84e914f2 0x17242e885bf00ba 0x1f543eb83f704ee 0x1f3c3f087930f96)) (q (w 0x1f6c3f184f30c0a 0x11c2bb87dd0afa 0x16043ec816d0fbe 0x299202ec28f0fa2) (w 0x82c13d81d7071e 0x18642f485ed149a 0x1f843c987d50c2a 0xeec05342778fb2))) (q (q (w 0x22e4500852b0766 0x101452740a78c0a 0x248445a845104ee 0x1b5c36c86db0d7e) (w 0x1f3c02e87e309ce 0x29c1bc84f30c0a 0x16043ec857d0fb6 0x15dc3ee816d0fbe)) (q (w 0x17614787d1008e 0x1b6c49088b505d9 0x1682053c5cb0db2 0x5b62f48525123e) (w 0x1dd42af89110b3d 0x5b438689210c2a 0xfdc05384e914f2 0x172c3ee83f507f2)))))) (q (q (q (q (q (w 0x2a1c1b3808a814f 0x1a9433386f10336 0x9ec0d386310cc6 0x17a42f6820b03ae) (w 0x248445a86190c2a 0x1b5c36c86db12d2 0x1f542e580a709ce 0x3ec3ef844d0f26)) (q (w 0x16043ec857d0fb6 0x1f843f187d10fba 0x23bc09c84d8814f 0x11c2bb80a682db) (w 0x13a202ec28f00ba 0x13a2053c61911ee 0x260a105c33f11fa 0x1d4c3e38313049e))) (q (q (w 0x12dc08d8139027e 0x252407683bf0f8a 0x11cc51d846d1436 0x172c242872f09b6) (w 0x23ec04542778c12 0x1bcc35c819b150e 0x9ee35388530dca 0x72c0218401075d)) (q (w 0x26b4237852101da 0xf141bb83830a56 0x150413b841504f6 0x11cc3e587d50fae) (w 0x136c23f84790906 0x161c242872f0fa2 0x1f7c531850b0b96 0xdb40b6427789ae)))) (q (q (q (w 0x107c17c83bf06d6 0x28ec50d894914c6 0x11c13b841f015a 0x1f444ad84db08e6) (w 0x1f8c3f0805d051e 0xfc0f5404793f6 0x148c1d0851e80bb 0x5b650a84e8815b)) (q (w 0x13cc1d983d71489 0x9ee1c4846e84ef 0xc12147c6f902e1 0x10a2176c1fb026e) (w 0xc121b3c4b3017a 0xebe192838f83ee 0xf161b683831509 0x1f4a1ebc265054d))) (q (q (w 0x133c1bb4047808e 0x9241ac43db89a2 0xabc2e485fa87db 0x1a6c490833f0c32) (w 0xfd427586e10db2 0x19ac0f944078f76 0x14a4203440d8cc6 0x189c1a944078c4a)) (q (w 0x23dc30d442985a6 0xd40e5442d89d6 0x9ba227c51f0a3a 0x136615682ab04fe) (w 0x17f2271c6251441 0xabc1a1456188e6 0x166c0f08a808b2f 0x158c1ff85988b3b))))) (q (q (q (q (w 0xa5630482948c6f 0xdda332c53306ed 0x9ea335c48b090e 0x18944fd467581e2) (w 0x1f4430486778c46 0xde427d468f808e 0x76c08d872f0a42 0x15344d884b505ce)) (q (w 0x10fc518859d0aca 0x267c2ff85df06da 0x1f4c3eb85291466 0x1f1a27dc7cf0c12) (w 0x29543e283af049e 0x13ec4fd46a185a6 0x136c30f80470eea 0x28c227dc7d10d1e))) (q (q (w 0x165a351c51d073e 0x1b842fd87c90d36 0x233c27684450492 0x1664119891107ea) (w 0x11c3eb854d0b36 0xdda2cbc4730fa6 0x1cbc352c4930922 0x24442b1893d01ae)) (q (w 0xfa41f589cf0b32 0x1f3c30f87d707ea 0x27ca35ac52908e6 0x1cbc08d818301ae) (w 0x11cc21d8491096a 0xaa414285e08923 0x1cbc3e282d90bf6 0x1ae606780d701c6)))) (q (q (q (w 0x27cc47a85650641 0xc8630484b50236 0x17243e486a10bf5 0x1b6c2d385ad1186) (w 0x114c36089130dfa 0x1ae41908405094e 0x1f3c30f86090922 0x14a423987df09b6)) (q (w 0x1a8c27785970d6a 0x187c02387d30a52 0x1a3c27d89fb09b6 0xd62190c7750fa2) (w 0xc8426b449185ca 0xfa41f5893c8643 0x19ac39787cf01ae 0xf6c4cf849308e6))) (q (q (w 0x1f242038943099e 0x16841f089110492 0x1f8c3eb83f50b32 0x11c29486250972) (w 0x28cc224899e89f7 0x27ba2cbc5290c4a 0x17ec11982af14aa 0x18541bb85c912aa)) (q (w 0x1f5c2af83e10aca 0x1a3e22186250972 0x1a8622183dd1159 0x16642d089110d1d) (w 0x1b6434d89210d42 0x165c23984e70dc2 0x1f8c3eb852909f6 0x13ee02386250972))))))))) (q (q (q (q (q (q (q (q (w 0x18941b68533133d 0x27ec27d84d68d1f 0x1f443ba83210fa6 0xd9e1b384ae8643) (w 0x13ee31382e50bfd 0xd0235ac30f067d 0xc8453146b9861e 0xc1405d826c8643)) (q (w 0x35c4e8426d8602 0x15944d846c18306 0x17fc2ef859d05ce 0x1f742948a33133e) (w 0x1f5c2c085770fb2 0x177c529859c8d9b 0x28cc4cf85ff0b92 0x1bc63f187d70a52))) (q (q (w 0x273a33bc677008d 0x26c427581e107ea 0x167439185650dba 0x267c2ff85df0de2) (w 0x1cbc2948a330306 0x15dc36687d90fba 0x187c3e987d70b02 0x1bc616685fc8d9b)) (q (w 0xc0a1c7c32b071d 0x1dd2379c32904b2 0x12f402386770d9a 0x19de3e983210fc6) (w 0x152c2b28a251361 0x267c2ff85df0b3a 0x18743eb85291466 0x135c33b804713f6)))) (q (q (q (w 0x16042bb89368b3b 0x16762ce8a628cef 0x18942be86370fb5 0x19ac2bb87dd0a52) (w 0x11cc53d87cf0fae 0x11c3ef8321097a 0xc3c49543218b3a 0x1f4c19087e28b3b)) (q (w 0x116417c432189ae 0x22e4279839f0d46 0x18de2ed86f085f3 0x1862366c2410b3d) (w 0x7dc18046f192da 0xc2418787c704ca 0x26c4397818b0de2 0xb4c16b82d90f92))) (q (q (w 0x113a37ac2af0c06 0x7e42ae46f9944a 0x171c21284a51292 0x188c31b829f1362) (w 0xaa2397c6030bfe 0x91c2d0445b88b6 0x1ec618784068f27 0x135a3ddc2650605)) (q (w 0x11c531867705f2 0x19dc02342f98642 0x17242ed86f489af 0x189451985ff0df2) (w 0x1f643ee87db09e6 0x135c2c085770afa 0x1f4c0238321097a 0x1cba26bc7e305f2))))) (q (q (q (q (w 0x289428f844f070e 0x13cc31280fb1462 0x1f643ee87db1172 0x16042bb857d0cee) (w 0xe1e03a808e81f7 0x1bd62b282410b35 0xc8426b80fb0fa1 0x1702023c2f9008e)) (q (w 0x231207dc5bf0f7e 0x5bc24e42f984ca 0x135e18986ea8643 0xd72375c56306ed) (w 0x18d435886ad06ca 0x127401180550146 0x28e22984510936 0x19c21b2c21303f9))) (q (q (w 0xee211dc23b0cc2 0x7321dcc8530d5e 0xc0a338c5350a52 0xf6c25946ad851a) (w 0x1144011835c8d5f 0x102c051402388a6 0x17bc2c883428147 0x16462e5861886bb)) (q (w 0x5d2358c8bf09d1 0x9d412a46f981c6 0x1cbe169835484ab 0x175635387050ba9) (w 0x1c1621180ef08d9 0x16823dfc6030be9 0xa0413547c783c2 0x1afc48280a28fa3)))) (q (q (q (w 0x10aa051c4e90dae 0xb9c2ff47d58876 0x102c22947d78a62 0x1f6e20584508fb3) (w 0xbd23eec5cb1391 0x11c3e647e19212 0x22b606a89c4808f 0x233e1bb83e10b31)) (q (w 0x1782469c2e30bfd 0x23d62fd88d9888a 0x188a47ec23d06ad 0x49424e49098c06) (w 0x233627988cc9223 0x246601880b90339 0x167248fc1fb0609 0x132c50c459d897a))) (q (q (w 0xc6c265892a925f 0x24f616387f8926f 0x23fe25e88ff0d71 0x30631686450181) (w 0x1faa4a1ca090d71 0xb1c105495b8106 0x16143e2420b890a 0x25b62c287ea8f8b)) (q (w 0x2606093812b0c69 0x260e1608317067d 0x263e11a82370c61 0x267e187897f0d71) (w 0x4a6094812d0c65 0xafe18582bf067d 0xc2e11a8237034d 0x1fcc007800d0f31)))))) (q (q (q (q (q (w 0x1f163e287ea8f33 0x1faa3ccc0090f31 0x182431149b18b02 0x111421d85be939f) (w 0x1fd64d887f493df 0x185a4d8c4f313dd 0x2f425749f78a8a 0x189436449fb8966)) (q (w 0x24ee06b893a8d93 0x241e27489070935 0x15742ab83d90781 0x1e663f987989403) (w 0x1fce12182e106b1 0x1eda504c2db06a9 0x2bc0b44a13847a 0xeb44f440af82ca))) (q (q (w 0x297250ac09903d2 0xdda50cc3b309e6 0x176c2e04a218752 0xc8c3cc4a2d84c2) (w 0x2ec1804799864a 0x4944b14a3b860a 0x2906091817292c7 0x11ba525c6050b8d)) (q (w 0x1bea526c46b1232 0x14742918525037a 0x28fe3068a3e949f 0xf0c22186090961) (w 0x25fc1a04a5186ee 0x1f563ea846e92ff 0x9aa529c0b70341 0x29562e385bf050a)))) (q (q (q (w 0x11b41c6c39f0719 0x107c2e34a5d88e2 0x16fc14285c694c7 0x9ac2e34a67883e) (w 0x2942533c41f14ce 0x72a528c4b71376 0x29a628e852303be 0x1552535c6290b41)) (q (w 0x299a1b2c55d06ca 0x25942d54a678c0a 0x29e612785aa92cb 0x1aa53dc9511115) (w 0xe32035c0030c86 0xe36238846d005e 0x190e016802f0a45 0x11c4236838314a1))) (q (q (w 0x29f61c1846e94a3 0x147a53fc47308dd 0x25543754a818a52 0x2a16110800c8dd7) (w 0x239c0dc8a210bf5 0x12943114a2184d6 0x155c1ec855c950f 0x2a3e03b809887b3)) (q (w 0x7f400289ab14d1 0x1df4090875c9357 0x15dc41d4a918ffe 0x9844d54a9390ee) (w 0x141c2b385310dee 0xecc50c855d0d46 0x242422b80fb094a 0x27bc2e085bf017e))))) (q (q (q (q (w 0x7842fd45679126 0x1bdc1bb853912aa 0x157451681f70a0e 0xa542528a210aaa) (w 0x159c2fa845701f6 0x17042df80bf13de 0x159e2b2855688af 0x1574388c7110609)) (q (w 0xddc20d8557043a 0x9fc37b81f707b2 0x2fc2fe88e71366 0x115c2fc85050b82) (w 0x2a1c07d441b8b7e 0x107c38849ab8b7e 0x87420d836d1356 0x7dc1ec855d0aae))) (q (q (w 0x17f413f86f711ce 0x115c2fc85051366 0x106e2e085bf017e 0x115e40980830ef5) (w 0x221c00680090d75 0x34004879a8e23 0x1e14006479b900a 0x26ce3c280089357)) (q (w 0x26ae4d989ab0d21 0x1e6a4d9c19306ad 0x3c4d5479b801e 0x1dcc47147858f0a) (w 0xf7c4b849ab8b82 0x17b24b8c59b0b42 0x2b41c546b18d62 0x286627985228717)))) (q (q (q (w 0xc02510c4f30a3d 0x10f42134a2d850e 0x9fe13f8a2c950f 0x28b625e84bf0ee1) (w 0x2a563b784850e51 0x2a5e43584850e75 0xf9254cc4bd13d9 0x132c4364a9b89aa)) (q (w 0x211a54eca2d0ec2 0x182c0ff4a9f9322 0x1b0e36187d883ff 0x28c2501c5c91405) (w 0x208a550c36f0a0a 0x2a744af4aa38b86 0x17f41d48a2692bf 0x289c2ff4a9d8bf6))) (q (q (w 0x2a742f0844506da 0xefc09c84b2944f 0x155c0348554954b 0x1941814aa78c3a) (w 0x1884142828d13ba 0x2aae1fd84ea9553 0x64c556c0410221 0x2ac63b98376955f)) (q (w 0x127a559c5290b35 0x10041bb4ab5876a 0x4ec30684b0956f 0x2aee2c2877c9573) (w 0x2af61d4839f1171 0x7f2528c4db14a1 0x16143ba4abf80d2 0x26ac15447758efa))))))) (q (q (q (q (q (q (w 0x7640ee80929583 0x158c29583769587 0x2b1e1928304958b 0x14fa564c0351499) (w 0xb4c2ff43a7874e 0x11e423e873c9597 0x1d2423d8878959b 0x121439c4acd959a)) (q (w 0x2fc137484f909e 0x216a2dac2850b6a 0x20da427cacd109e 0xa9a566c73708f6) (w 0xe840e34acf850a 0x2dc13743a188d6 0x1e12568c2ab054e 0x1baa569c32f065a))) (q (q (w 0x17fc4b885fb088a 0x106e301841a8dd7 0xbee56882fb054d 0xb94193862706a9) (w 0x2b5e2ef837695ab 0x5d256cc0c70231 0xb7c56c495b92b6 0xdc424a4ad98d4a)) (q (w 0x141c2b74adb86d6 0xece30183b28adf 0xeba33bc5850ced 0x180c4d843af8c16) (w 0x2b2e3138aca9363 0x2b52531c60514c5 0x18a45374ad5831e 0xbb630582ec94df)))) (q (q (q (w 0x1bda248c6270921 0x140c27c46f7801e 0x1a3e1b7868e89f3 0x27e2562c5071589) (w 0x14042ea49f99296 0x1b0623d86c08bab 0x2a721afc35f0771 0x62449b43b992a2)) (q (w 0x6e60dc8ad8926f 0x1e5213bc60304ed 0x62c10547958c4e 0x21ec0bf87708417) (w 0x1e6e402879a953b 0x20163b985e50b81 0x12c253bc02b14ed 0x13cc5174ad98972))) (q (q (w 0xf541e04a2f9172 0xdcc2838a4495bb 0x73256fc50306e7 0xbec570c26f000e) (w 0x141c2cd42fb8502 0x2b429f4ae38a0a 0x2afc2aa4ae58a3e 0xa342fd4abf8aae)) (q (w 0x17ec14282a895cf 0x155c1ec857095d3 0x3400786e295d7 0x148a576c88b0012) (w 0x172c42e438b8716 0x2d40a0485990b2 0xeb61d6804495df 0x2d417f81ff0605))))) (q (q (q (q (w 0x1c2418141ff8016 0x1c2619181b5129e 0xaa24a7c24906a5 0x181c1804af181da) (w 0x2bce13289aa8603 0xf5c40281c50199 0x7641eb4af584ca 0x172c44742f985f2)) (q (w 0x1c42445c88b110e 0x3c371890d0b96 0x222e4458009001a 0x24006800f0345) (w 0x96437b4af78a06 0x2bee007819c95f3 0x50221fc43f0bc1 0x19e51d830500ce))) (q (q (w 0x1e122f0c41f0b7d 0xd6419283230486 0x5e40c4877b06aa 0x2bfe0c9835495fb) (w 0x17f251fc3bf147d 0xcac57c4a35946a 0x2be2580c307060a 0xc02581c23d0486)) (q (w 0xc4154430184ca 0xd4a582c26507ae 0x17c3484b078486 0x266a584c02b016a) (w 0x266e2368471073e 0xaaa585c3890a41 0xaa2586c02d0056 0x101456c4b0f81de)))) (q (q (q (w 0xaac0e28af895b3 0x7141c54b118552 0x23ee47d85909627 0x280e24e8a030c31) (w 0x23de27488f70b21 0x249258ac8f51595 0xb843954b178c52 0xc9c3a6818715fa)) (q (w 0x2bf619283230f0a 0x10b258cc52d127d 0x166c535855f07ea 0x2bf449282451632) (w 0xc8c3c28309162e 0x1e443c184cb064a 0x17fa57ec3270e9a 0x1bea58bc5fb11b2))) (q (q (w 0x1bee15e847d01b2 0x72a58cc24f0531 0x14840ed82a30062 0x189422f84690bfe) (w 0xb5c57b44698a52 0x1ab44f84b1b859a 0x1a447746ad8c0e 0x3c3964b1d80ca)) (q (w 0x1cfc004873f001a 0x10144b282f68e5b 0x1cfe25984af0236 0x3c00680090021) (w 0x240cf487f90fe 0x2bdc4024965801e 0x20e258fc2d3059e 0x243d14b2189b6)))))) (q (q (q (q (q (w 0x2c8e41f800f001a 0x22462c1857f1121 0x236c592c1210ec1 0x14a42274b2782e6) (w 0x20ec1da885e9653 0x2c960978b249657 0x1ce2596c3b51385 0x1eb239cc0e301aa)) (q (w 0x1eb6006800f0012 0x2b2631080051591 0x496092812f0e99 0x1ce439880d70fd9) (w 0x1eb643887ac8e73 0x3400780090d55 0x3c388487190fa 0x26ec4cd84b08e23))) (q (q (w 0x231a43ec4db083e 0xa6a463caab0106 0x3a4529499b81c6 0x2cbe529846c9377) (w 0x20ea598c1f70601 0xa9a599c7830106 0x18945594b3585a6 0x2cde2c2883a9567)) (q (w 0x7fc0ce47d38fa6 0xc414681b51552 0xa1414582a70552 0x13d622284f49553) (w 0x58c0af807709a5 0x29e62058a789673 0x186427485c90ac1 0x142428285f88ac3)))) (q (q (q (w 0x18402b8a849677 0x2cf62bf8842950b 0x7d41804b3f8b0a 0xb9c5914b41864a) (w 0x9942e14b4385be 0x2fc05b846c968b 0x1f8424f4b478c3e 0x87c10c80949693)) (q (w 0x2d3626186a69697 0xc62541c2c71505 0x22dc19e4319862e 0x130c354433d8bde) (w 0x7ec4ee4b4f898e 0x23541eb88051232 0x2bcc4f88265137e 0x2d362638b4c91ab))) (q (q (w 0x1f3c5a8c585106d 0x235630e88d48f9f 0x2d4e0e480e90555 0x1874099825f0605) (w 0x26ee1df89ba96ab 0x2d3a5abc4050b4d 0x132c3af4b598c6a 0x14fe29f8a3096b7)) (q (w 0x18b2518c08302e5 0x14a42fd4b5d8256 0x198e3318a8896bf 0x1aa2544c1210ebd) (w 0x10442d64b61878e 0x158c1dd855a8823 0x171c3b9842696c7 0x248449a8a0296cb))))) (q (q (q (q (w 0xcb416d89d49407 0x2da6146833296cf 0x242e17a890b02ed 0x2dae2ed82dd0bf9) (w 0x26c00d83930d3d 0x18641e780490872 0x5cc0b884e909d6 0x1b7438d8151029e)) (q (w 0x1a2c34186530c76 0xc4c09084cb05e6 0x4bc25e828e8137 0x194e10b815e879f) (w 0x175a488c4bf1221 0x111c0b445d78862 0x1a4c341898a96db 0x282e505859e96df))) (q (q (w 0x2dc62e484731465 0x167c4aa83e106ed 0xaec0df829692ab 0x2d760938b5c837f) (w 0x66a5b9c4bd0c31 0xe02318c6310cce 0x1c2c2f685eb0732 0x175c2d6438192d2)) (q (w 0x175e383819b0b52 0x1c1e03f807b0c65 0xd422ebc6e70bad 0x1ce43bf4b758326) (w 0x2556221895496ef 0x28da5bcc4f30715 0x8642ad4b7b876a 0x15a43324b7d841e)))) (q (q (q (w 0x2ada2b4c59f0b42 0x15a62b4866587fe 0x9e452f81f105e1 0xf3421a85d5034a) (w 0x1a0c490861b0c32 0x167434986950726 0x12f4187834111fe 0xbc40548254834b)) (q (w 0x1d404a425585ea 0x23fe2bf88548bab 0xee61dc8285144d 0x289e29584010b41) (w 0xb6429784930bfd 0xa0414382a6956f 0x2e0604188da96ff 0x166a5c1c0c70661))) (q (q (w 0x83403546eb8dd6 0x34406983d30096 0x27840a882f50c36 0x197c32a863d1242) (w 0x48418986e10db2 0x1db42e587708097 0x83615c833e80d7 0x13721e9c71904ad)) (q (w 0x1541af4655889a 0xd7e30984e880ab 0x1b5c309c5ed067e 0x196c32b88b50d26) (w 0x1a4c38586128e33 0x184e33f86790dba 0x24006819d0559 0xcfa5c2caf9001e)))))))) (q (q (q (q (q (q (q (w 0x1a4c50884e9029a 0x19fc33c863b0dba 0xc1c1088334829b 0x22925c3c6210606) (w 0x14942ca82330b42 0x22d434985ef0686 0x27cc32d865707ea 0xfc4409459582e2)) (q (w 0x197c35f86f908aa 0x38c27486e10dae 0x1d643f384790996 0x2e263bd8827104a) (w 0x38406e811f0c65 0x1fac041817502e6 0xb0437081a70cbe 0x24bc2748237046a))) (q (q (w 0x1fa43aa84cb126e 0x1d5623c87f10f2e 0xe001864f0261 0x184c4cd822f02e9) (w 0x4c615c80e30e32 0x24ba309c4790eaa 0x184c3bb874d0572 0x20c458461388f2)) (q (w 0x2e1c139884b0616 0x4740e0824b0c66 0x266c14c811b023e 0xae4071814d0b2a) (w 0x1fec3e087710f22 0x11e43098835111a 0x47438341c18c3e 0xc2c32f86f91422)))) (q (q (q (w 0x24bc27482b10dc2 0x2122139c4cb126e 0x186a327c6f90106 0xac418586a7079a) (w 0x1b5c1a084eb138e 0x196432b89210d26 0x9cc23b84750c9e 0x1fe43c784cb0636)) (q (w 0x22243de88a90ede 0x2e2402381c11066 0x29c20e0c18d02f2 0x16143ae4273819e) (w 0x25e23aac0470d4f 0xd842e187b9110a 0x1ec03f811d080a 0xa340ba817108a6))) (q (q (w 0xaa45c38303019e 0x247c35d47978c42 0x18840d784f1066a 0x13744dd82aa8d77) (w 0x156c4a6859b0a2e 0x2be42b281f70ace 0x221c450889b0d76 0x188430f826504b2)) (q (w 0x7ec3c446bb92a6 0xc1c3cb80e90d22 0x188422686bb0552 0x18cc18546bb92a6) (w 0x9943dc88851062 0x1fc06780dd0552 0x1e5e0b9817100f6 0x1e3409f8b050d21))))) (q (q (q (q (w 0x1aec08d87970caa 0x1afc49085910afe 0x1b8436b86d90cbe 0x8e411b82350582) (w 0x24dc49784e90466 0x254c3aa84cb0636 0xc1211cc479008e 0x137232ac21d0426)) (q (w 0xc1419a8961077e 0x212a19ac62103f6 0x1e3602386bb8b0a 0x15fc44e42398472) (w 0x3a40ce81fb0f2f 0x188415382a9060e 0x160c44a47b992a6 0x1fa607482ab0392))) (q (q (w 0x1fa437183350f2d 0x254c22687b904b2 0x5e40c68239008e 0x21ac5018658866b) (w 0x674067813f02e2 0x9941eb8b050552 0x24a3cbc11b0c42 0x17c02c8693132a)) (q (w 0xa3c371865707ea 0x33c08180e902e2 0x40e08d878f02f2 0x13dc2ae857b1139) (w 0x5040e484a9112a 0x5ca2bdc6210dc6 0x197c1a086e38452 0x102c26086d10d36)))) (q (q (q (w 0xbf42bd813f10d6 0x229c08182a90556 0xc6c19a811b0f2e 0x22a43b7878f0996) (w 0x6340bc80470472 0x1014551410392a6 0xa3418484530b22 0xaa45c38303019e)) (q (w 0x18c217ec8270c42 0xc742a181d70a1a 0x17b42d485e9063e 0x208c2e58591130a) (w 0x1e7440d824b04ca 0x1b6449086d712d2 0x132c27486db116a 0xaa413982fc83af))) (q (q (w 0x1afc370865f03ae 0x13a436c89210dae 0x209c3ac84cb08f2 0x704081877b104a) (w 0x1d4a081c18d02f2 0xabc23c892f0c26 0x7dc4d789568383 0xc241fa83050426)) (q (w 0x1db403587dd1182 0x188430f8b8704ca 0x1442a44273925e 0x1da431984ef03da) (w 0x69c13289ab0602 0x18440ea806b1662 0x260c2f785ed0612 0x1bbc45a833f0686)))))) (q (q (q (q (q (w 0x1b8436b86db0d36 0x1d943ad82af0c42 0x2d6217ec2010e9e 0x13b43ae807d07f2) (w 0x38406e82fd09d2 0x9cc08d817102e6 0x70416a82cb170a 0x1d943a787670e9a)) (q (w 0xabc49787190eb6 0x130440b41c188f2 0x208c5a28405094e 0x22d42f685c90b96) (w 0x2e1c36b86db120a 0x132c0eb82cb09d2 0x7043bd87591712 0x70623c82af0c42))) (q (q (w 0x46c1258973170d 0x38c0a685950532 0x11e415786210c3e 0x227a0a6c771104e) (w 0x7dc0ebc0470afe 0x1a6c19f8309060a 0x167a139c6210dc2 0xfec45282410caa)) (q (w 0x9cc27683f51096 0x9ce41386210c3e 0x7540d387070fc5 0xd0c0b985ef062a) (w 0x1a6c32f88b5067e 0x223441a86e10db6 0x5ca100c2010f82 0x168403e85250e3e)))) (q (q (q (w 0x1aa445286350482 0xfd442583f907f6 0x13a427684c50992 0x165407080dd0402) (w 0xb2c5c282730236 0x1e440a687fb05aa 0x209c44787c10ee2 0x11e40e08835111a)) (q (w 0x285a06ec2af0c3e 0x53622687f90c9e 0x157c2c586cd1145 0xb2c57683f50c36) (w 0x1b74275814d05aa 0x1a5434c86571242 0x132c18d892f0d26 0x22a43b7878f138e))) (q (q (w 0xabc08280dd104a 0x187c0bc818d0206 0x40e2c2804681bb 0x174c2e880490181) (w 0xc6c3788151029e 0x1264e386950ca2 0x1582060c0dd0fa5 0x1b5c32c89210c3e)) (q (w 0x89402340dd8cae 0x66405483d2820b 0x5362bf80468153 0x1baa0a7c31b0eb9) (w 0x66612381518a6a 0x15e442084071089 0x1d320e0c5850b06 0x85455942018996))))) (q (q (q (q (w 0xfe44e84225843a 0x11a139c37b08ee 0x1d5418d84cb0382 0x3040c6878d02f2) (w 0x2112060c7d3128e 0x54217ec57d0ae6 0x160c4204151848a 0x26e218ec585062b)) (q (w 0x187c0a8431f8246 0xcd6310866882a3 0x2122060c1930181 0xea424a437b8b0a) (w 0xea62fe85fb0886 0x1e4a1e9c4bd0d85 0x15e442244a78a6a 0x11c262c5850983))) (q (q (w 0x25f449e87308993 0x25f44c987348a87 0x1ce406c872a8a93 0x2cfc023444d889a) (w 0x15fc2c180a28ac3 0x1e8441c8847097a 0x20c0ba45739052 0x161439b457b81ae)) (q (w 0x165600689648b17 0x5022d0c61f1675 0xc7a308c00f001a 0x245437c431f897e) (w 0x193e44387108c27 0x34153c19d054d 0xc6c0e046518012 0x19a642588130eba)))) (q (q (q (w 0x19a232ac6210ca9 0x136c5a846698b0a 0x24c02f81408d87 0x19a64af86688d9b) (w 0x1bae31083291519 0x63459b86c30cd1 0x19a602380c102f2 0x47c06f83f70d3d)) (q (w 0x5cc0ba84eb023a 0x11fc24186570dba 0x132c49786930d32 0x24743af8083138e) (w 0x1fb442e877f10b6 0x21443d28815106e 0x36c024411d9056 0x195c0b9817100fe))) (q (q (w 0xae409189c70d26 0x212441487a10eba 0x212c3be87eb1026 0x136c4af85851642) (w 0x19a40c687d3023a 0x11c060817901f2 0x165430883068093 0x3043e7411d8c42)) (q (w 0x9942798ac08183 0x197c520411f8c42 0x240c2c882290e4a 0x160c420811f108e) (w 0x1d74425831b167e 0x257c4248b210efa 0x3b42c2861189b6 0x304334804702f2))))))) (q (q (q (q (q (q (w 0x1264a3818d0092 0x1a4c17a82230681 0x30632c86570d0a 0x702334c5850ffd) (w 0x1614425875d0996 0x1bbe33489410d87 0x5ca388c1030ffd 0x235c4f0471f8182)) (q (w 0x135a398c0dd0496 0x2b423a7c9051242 0x8b417a4753838a 0x8b44cf475b8d06) (w 0x4bc06088db0452 0x8b44bf4765861e 0xc3406081730452 0x16140c6875d1522))) (q (q (w 0x124023866902f2 0x140427e85e88093 0x251c0248774861b 0x2c843b2884a8093) (w 0x14a42ff45018b0a 0x18641e68a608edb 0x18e44cd43cd8c2a 0x1be4458865b044e)) (q (w 0x266a3c9c18501c6 0x9042ea4797921e 0x17f41f186a48bab 0x187c375816302be) (w 0xf8e06382df0652 0x614375c7970685 0x196c113867c8f2f 0x61433ec1751162)))) (q (q (q (w 0x124c51788d88f73 0x14a430f8b5f0bfe 0x1f041c78b428f83 0x20fc310813b07c6) (w 0x160c42084c5167e 0x1b0c18d884a871f 0x1e5a1c7c38f0eba 0xae43c98229045e)) (q (w 0x20dc0c2838f1092 0x11c02484dd0fd6 0x1b0e31086f287c7 0x502379c07502c9) (w 0x4720a0c005000e 0x83c047411d8dee 0x2c8a3c9cb0100ea 0x20fc3108b0103ea))) (q (q (w 0xfd404c47978d86 0x2c343c980088fc7 0x1b0c310803b09e2 0x14b40e281ea8f27) (w 0x160c2628841048e 0x1e8c3cb803f0fd3 0x4ec41f89530f26 0x2c8c0fb8b3c8f27)) (q (w 0x18843c982d51602 0x11c09d86c3107e 0x4fc09e87a28d87 0x6141c784dc827b) (w 0x212209fc049008e 0x20dc361813f0472 0x1374024818507c6 0x11e4497884a827f))))) (q (q (q (q (w 0x4fc15782d91092 0x137441b86c30eba 0x4fe0c2804907c6 0x8e616085d31391) (w 0x4fa1c7c319169d 0xa1437b413f8206 0x14003814687c7 0xc3c0608a108ba7)) (q (w 0x6143ff87eb1096 0x46c09f87cf008e 0x1b0e18482208183 0x1a940208ad70bf9) (w 0x1bd20dcc61f0372 0xa340b146f58c3e 0x2d0c3e08b5f018e 0x70429484b90dea))) (q (q (w 0x212c59f8841061e 0x187c2c184c50ffe 0x4fc0c280470092 0xac07b40c18182) (w 0xddc29985fe8383 0x582299c61f0d4a 0x3023c9c1651706 0x1bdc46240c18206)) (q (w 0xb644a88ab70a72 0x11240b145398c3e 0x17f429c83770192 0x6e435283310bfe) (w 0xcc630f82d912a2 0x4d43d18b530629 0x11a18ac2d90272 0x3240b044c18982)))) (q (q (q (w 0x14cc26044cf899e 0x14ce30f82d912a2 0x59410a85690981 0xc54267853309a2) (w 0xb644a8804700ea 0x13c40d443158c3e 0xcc45918139026a 0x187c16c89510372)) (q (w 0xcc6063810e8373 0x3a4278803b0012 0x1e4c09c81350f46 0xc540dc84d100ee) (w 0x254409f804909ba 0x12630f80c105b2 0x1e8a060c6f70ca1 0xa9a0dcc139026a))) (q (q (w 0x40c02442a78342 0x61437780468093 0x4c2024c049027e 0x1fac425884908f2) (w 0x1f3c02381850b0a 0x9542d282f08263 0x17bc2f484530672 0x1a1445a8913061a)) (q (w 0x6140ba86590cb6 0x61438f425588f2 0xc343ad8692861b 0x2d3a18ac1850682) (w 0x115403f83911302 0x1a4c35f892b1156 0xd0434c86dd1186 0xbc2268c30f030a)))))) (q (q (q (w 0xaa412581a703de 0x69e15782c1058a 0x2d3c0d383950679 0x33c07086331302) (w 0x1a0c36e88c309a2 0x1a4c34c812b024e 0x6141a0892b062a 0x11520d3c30f08f2)) (q (w 0x196c293891306fe 0x1ba4070817504aa 0x61418586610c66 0x8d423c85830af2) (w 0x8e41118229046e 0x8a4186812b024e 0xa4c0c2830f034e 0x20f4424884b08f2))) (w 0x16143ff88290f42 0x12409887cf008e 0x49827e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1825580289944514897476308764278790),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(17,846849518089030855946956030024),(35,46),(36,67405510514754371782713375),(37,58654720843010786032086032583426809881),(42,262473514573395310948597170203),(46,8560118009301034123417),(51,75565907420664551783612572),(53,1089956879851757596),(69,916177787583101432530488442964),(72,7674768884197953224840),(77,20771215915279992755492794126762762269),(81,1282437145588709876344517400990511179273355296),(83,37783211944482009621430304),(84,282270278373146871828672757766),(86,127008761258150),(87,8117414157133615882380),(88,116560246309013),(96,68915560944110687472648338),(102,15705358563),(110,5821668117791996939387748397580320),(125,75566866831521262576779476),(129,79),(130,3288653839),(142,564568063572199609165763903644),(143,614091710400100373837838213270),(146,85768014356507),(148,122407096840658888262115334),(158,986391133134307406),(160,119857237680263),(161,119859250954395),(162,7822338331537795268742),(166,107),(167,702630266581557309),(168,616566985757470864751220588713),(182,29319845722928921511723030),(202,80273610948643),(204,77380440019377841409196201),(205,194620672491619),(206,91819019944070),(207,94018043199622),(208,98416089710726),(209,124804368777350),(210,11419319741546961422224856298497859665496098856992),(212,92918531571846),(213,95117554827398),(214,99515601338502),(220,986374640459890766),(221,16242262243),(223,11437526291494759424041),(224,963870385950048399),(227,8486502191785355919560),(229,100066833784966),(230,126455112851590),(231,126456052375686),(235,1917052),(242,109413823348873),(249,10994736874783114616842),(254,102266125508746),(255,6936818042713188524179),(256,702630267856855070),(261,4464548965583463874585),(262,11806461178467179749408),(274,1121528813870096557),(285,277328793864097632646026559522),(297,11289668611578937106450),(299,11289920815357093109778),(309,837769598330101906),(310,75566792796825545340256426),(311,1089973376486105234),(312,1089973376620322962),(313,3579060206902842753046),(315,8966180598543021744346),(317,8523395679932774531207),(319,1126002723596443818),(327,29319845686869884500394006),(330,1085496717980950733),(339,828762946549137542),(351,11806208973589042167833),(374,1058449279075721355),(380,8966153550553824026801),(381,5091484043015791735335549048086696),(382,1966187),(384,1094478076094898346),(389,122105197422654854925770786),(396,123617277192009961460531234),(398,1884207),(399,29319808829410534100279318),(400,104575478007447634317598735),(408,55617266144289887205113992),(410,1004406083547447435),(413,68915893012521213693763723),(429,8523395679382683443335),(430,931027628072796158036596424736),(431,106390084339080283384422432),(433,136355079839911),(434,9224430507025579327626),(435,619043167846122103570580537546),(436,14794739153262386675778),(441,1126029114828669146),(445,16643981359),(448,112141151969989257175883816),(451,6494033124652764741768),(453,1040455773099180166),(454,8486502191235264069775),(455,20771215915288153484462613428554760226),(464,8597218688323234226386),(465,109412682498185),(467,1117024664621293736),(468,77380440032884794013974680),(470,1049431082355728518),(471,1058452027854921882),(473,1094504467595583690),(475,1292566082363932698),(476,5192913425823259307701112717861031),(482,73148535482366097423524041),(484,269902967976462551764787347462),(486,517249969260297448407461202620828797698114),(487,309514329630138465305336471574),(489,309519770017737215563647942678),(491,1094477526137757862),(492,1126029114627170474),(493,1026942225773822109),(497,1103507265045233832),(502,1153054008711512224),(515,5050916748228279694518374927663136),(518,2150183021712667094620374800023562),(519,1153054008711544992),(520,7505328435577908255056601729613842),(521,12470512453668838203410),(525,77380440032896890051510454),(532,1121502422705299632),(534,37782916796576829731733536),(543,134706416476340),(549,1153027619828342944),(550,819738700904062999),(551,1044962122311057576),(555,105557411618831),(557,8006855317920656318642),(564,9187564043226113040535),(580,999917329071677587),(584,1121502421899804825),(595,1153058409979445417),(598,67103463635411934616182934),(608,1966158),(610,1966127),(612,240),(614,2028478672963555933725056765018140),(615,66196547657538609962229900),(618,14832844956),(619,940939013525403965817992208413),(620,8929061901822569136274),(625,75264524655623515829674192),(626,8966203116541158547657),(632,100616656593031),(634,136355885498585),(635,16242229475),(636,9224462037722206527627),(637,1121523865061171353),(640,67405546836233686123544607),(648,13651113095330674655303),(659,13282160193960348811304),(669,1080992019110232232),(670,5192910949640727921108022722134216),(671,74962256293718162516017320),(673,1116992773347090489),(676,1116998270905163831),(680,619041657168494456948043432090),(688,234),(691,9224457533572756381866),(692,77380440019377843288277165),(693,131957302051020),(694,131957302050988),(695,130307833176236),(696,131957301805228),(697,4908882903723343596067153391247392),(701,86441406191725022686732313),(709,10200932376),(712,14020088512500852293692),(714,1026919682631098536),(715,75264561580636860640370904),(718,309514329630174497402702397472),(720,136904567415000),(730,134704335896755),(742,13872496542212319518776),(745,119859250946183),(746,8892267487368991449230),(747,8276139231400080858977336694308914),(752,9224471048769685381335),(753,8892199940522547437706),(754,136355885252788),(762,137455665553630),(776,337597164577134569959538984668702223753248),(777,12654858277971051143182),(790,14351864145614343323654),(791,13651153631026661179442),(792,262474119626695491017844785186),(793,14942159955973048975366),(794,15089733908562725388294),(795,9445854495651665469621),(796,3449143),(797,3514655),(798,3547451),(799,1860085060180271202),(800,3285257),(801,127008760782983),(805,3514649),(806,3547417),(807,1089970077414260850),(809,56826044448500371395133588),(810,1067475719784079514),(811,3383583),(814,9445854496201354182809),(815,3547423),(816,14499591230488700059682),(817,2271899778577775211286597128749090),(818,132506453704913),(819,3187043),(820,12482723887),(821,1121521666105204940),(823,3383599),(824,1121528814004134022),(825,3186995),(826,8523395679932774801543),(827,16712015951),(828,3383607),(830,160949132097927575430135726094),(832,3547447),(833,3383611),(834,3416379),(838,13872496542762679066649),(839,1121529364297220297),(840,80273610948638),(845,3547457),(846,3187015),(847,2028448957264014187361744988487686),(848,125359158403281),(849,1044962122311344342),(850,1121521666105114777),(851,10469367836),(852,15052993570294320398402),(853,1035908187906162790),(854,73450582312183786861117594),(855,619038936605748939422052884634),(856,36574286124867380446691360),(857,3383631),(858,11806479192865622130720),(859,3481935),(860,11806479192865622065184),(861,1015855),(863,3383639),(864,3579060207452397232153),(865,8707655931444491026493),(866,3514711),(868,1121528814205984976),(869,2842911),(870,539804727765002321282685042824),(871,3514715),(873,9445854489604284416153),(874,1080944184179867760),(878,3514721),(879,702641815480746012),(881,10551758312384275669018),(885,215421213946507966182341214239),(888,37783211921949166198521888),(889,8117414164280642871450),(890,1085496718383636653),(891,1026919683100868776),(892,10551929453568162258958),(893,4464580488031405129753),(894,3416435),(895,3449203),(898,8966117537701804040339),(899,122406174417886809864421391),(900,75566497671438364191400114),(903,101167352135815),(904,1523770),(907,1562766664964194318),(908,710615365946220198338247458848),(910,29319845686869884500393998),(911,160950341171321142648986877966),(912,74962366992199753001500882),(915,2810167),(918,810742502202212376),(919,9445854468161995727008),(920,22747106014530043508780804132958833374459397922845),(924,963870386016215063),(927,41542878107970445126276395387788345386),(935,1032566825940000651199203729437),(936,1126033512673812693),(937,73148535320217816925634729),(938,1277980),(946,37782289463144991374442527),(950,9445854494553160745144),(953,1126033512673747122),(954,30),(962,98967590600734),(966,124),(970,1121530462130938039),(972,7121294495598012334134),(973,837768498281513018),(975,864771402066083904),(977,80273610948686),(979,963869287847886934),(981,981864992377716826),(982,98967590600800),(983,1445722008624758840),(984,5050916748228279694518374927654944),(985,9187573055923462799573),(987,9445602257236007321757),(988,240180014732215571130098040846),(989,9224466514930870706330),(991,1121529914053189854),(993,98967590600828),(994,1490998),(995,9445818460806795698345),(999,1753174),(1000,851282596369686674),(1001,96),(1002,599230082440861471039386992786),(1003,9445854489054595588249),(1004,12618090910408166268950),(1005,12618090910408166268998),(1006,309521584070535900715876286496),(1008,1562782060006162458),(1009,792721504743784529),(1012,6789226070774783787055),(1017,1153027618821636249),(1018,15436529718),(1026,9224489063168194543794),(1063,136353804386393),(1065,14315123807345938333762),(1068,1089988765688963158),(1080,1035926881885814886),(1086,75566829870475272254603414),(1087,1053941280395296874),(1093,9150675030637351862389),(1096,15705358383),(1097,1966310),(1109,19647258394216945615552526),(1110,16926990841650492131713038),(1111,1117024659184681049),(1112,19647110820264355939139598),(1113,1126002723125698587),(1114,3449209),(1115,3088705),(1116,1094503917638443206),(1117,1026940026482163865),(1118,26599578134303431016497166),(1119,3088737),(1120,36574286124865180886564896),(1121,12986944725439260139551),(1122,1035929081647349928),(1123,279803768724178316658479456278),(1124,3088695),(1125,100615380738099),(1126,614091710584585833374241325254),(1127,633898146455062674582663725256),(1128,1094475876802961555),(1129,9445854489604351598761),(1130,77682634589804401647902903),(1133,10551947470165694996494),(1134,1040440377856114857),(1135,1094477525801844870),(1136,9482720952855404650646),(1137,136355885252793),(1138,11806479192865622130736),(1139,837771247731761298),(1140,109962371203209),(1141,999917328803635350),(1142,10551974489564368805902),(1143,1094495120404332698),(1144,2629947),(1145,309514328670813196232205615135),(1146,77380440023883642274513076),(1147,309521584070576447957808676896),(1148,1715924790516776992),(1149,13688047119174080364604),(1150,1153027620096811168),(1151,128657222451247),(1152,3121473),(1153,309521584070549411513952895005),(1154,3383643),(1155,29319845736440270149992480),(1156,140753797734622),(1157,18136064199188363872485390),(1158,80273610948732),(1159,2629943),(1160,12765583798204147130397),(1161,3449175),(1162,2810143),(1163,26599578080272879938953242),(1164,116009685147786),(1165,2547999),(1168,3416445),(1169,1116998272918749241),(1170,1966110),(1171,8966135555399117086874),(1172,16107700288),(1173,29319845722916825407553568),(1174,824241204979908742),(1175,37782510927659966457446429),(1176,18136064257745605194104854),(1177,1094504467595583658),(1178,3416411),(1179,4612122915974116933661),(1180,9445818439364976681120),(1181,26599578080260235488075790),(1183,1884190),(1184,85766269542459),(1185,309517654212968340240143351840),(1186,12885426223),(1187,1572928),(1188,80273610948654),(1189,137455262802130),(1190,633900262407324427256386158760),(1191,1153054008711545016),(1192,140754200338616),(1193,842274297670213779),(1194,77380144812922020824744112),(1195,1966314),(1196,75567014405466155134648498),(1197,86444910960509036817276950),(1198,1917024),(1199,14631010397),(1200,1126029113016426669),(1201,94905289007702009469853725),(1203,792727553399939208),(1204,3383667),(1205,3039553),(1206,12214255663),(1207,2332704912893443004169322554933270),(1208,9445818461907917865132),(1209,1126002723596443802),(1210,1855518784631537696),(1211,9445854495102983667924),(1212,2028404384168011861222355525255174),(1213,3121467),(1215,19647258443765338347929626),(1216,123615100291544634567647238),(1217,11806479223652350337056),(1219,1126029114626760843),(1220,1126029114626662539),(1221,11585073225236054728730),(1222,9445818463007362646217),(1223,117269494144196338226946082),(1224,66528306159694),(1227,7084252354570109820987),(1228,999917328870465671),(1229,11437373169657520111647),(1230,36573843362462369216593952),(1232,13872496542762007986201),(1233,1035928531555762310),(1234,1153027619627073696),(1235,1094477526070509718),(1236,9224466514380846350490),(1237,9224489063168194584754),(1238,68916963040788673358667911),(1240,1094503917571219669),(1241,1153027620096835737),(1242,1157528470878044299),(1243,1292586425544015904),(1246,10551929440923711389721),(1247,1094498968359362743),(1248,828762948898046099),(1249,27808651491856696322809878),(1250,16926990841650492131688462),(1251,11806479192865420607517),(1252,36574286084320138514333728),(1253,1085497268139204777),(1254,9445854494553160679600),(1255,140753260757211),(1256,29319698144468883111936022),(1257,10551947470165694996502),(1258,9445602263833815261337),(1259,62480206806862360130151595710674632729),(1260,77380144839949666641223888),(1261,1130532713315066002),(1262,1126034609567867050),(1263,1292586425275514912),(1264,10551803340134145040406),(1265,1153054011597332656),(1266,140753797628091),(1267,68916704768357243251392650),(1268,62871522110316105037971596),(1269,12765709902292852490266),(1270,29319845736440270149648410),(1271,1126033512673779925),(1272,9224471048769685119159),(1273,29319698112917294823981078),(1274,8966176068551893532811),(1275,14020088509751536091179),(1276,9224489063168194805970),(1277,9224371956933029609619),(1278,132506722107585),(1279,12987052816778924392473),(1280,9224430507026652938378),(1281,8458383848191200402402953375744026),(1282,9445602263284059447449),(1283,6789122479188201341063),(1284,9445602263833613959321),(1285,871587167801756639599761522720),(1286,1589839395724034140),(1287,137455128527041),(1288,10551929453568162258970),(1289,1153027619090071709),(1290,8597119583838906024076),(1292,1094503917571063974),(1293,999917878962176135),(1294,140753260757179),(1295,1153027620096835741),(1296,1094503917638443174),(1297,950360688727310483),(1298,9445854489055267061929),(1299,1153054011261788336),(1300,1121523315976364201),(1301,9224493566767821938869),(1302,85768417288283),(1303,8966176093294126874824),(1304,10551893420373096783898),(1305,1121530463808970968),(1306,940911810296795772580843454524),(1307,12765561280205473407007),(1308,1153054011597365424),(1309,1126003273486385299),(1310,9445818463005818855595),(1311,8670969634171383144587),(1312,10551947455322220896270),(1313,11437373169657520209951),(1314,9224435015574619898060),(1315,74055192953587272416641224),(1316,9224241334399142174874),(1317,1094498968963530930),(1318,8191327264457341853834),(1319,571996609764109550677930729494),(1320,5071174398127919812001342900322442),(1321,98416425255046),(1322,75566829861463123251609746),(1323,1292583676697788442),(1324,940911810001611834206425153596),(1325,940911810001611806166663790641),(1326,8486502191235264069766),(1327,2271899778577775247328590166507564),(1329,1094498968963571890),(1330,2271889873848535090615370251567138),(1331,73450582456316567458594962),(1332,1040455772025569414),(1333,1085495067505336496),(1334,5821685454393598548673618205999129),(1335,1085473625619144864),(1337,9187564043226314358984),(1338,1126003273486254131),(1339,999917328870269063),(1340,111829918476942290041921591),(1341,140752857792632),(1342,8523395679932774949014),(1343,999917328065019993),(1344,1121528813870399654),(1345,11806461196059701379097),(1346,584376614251204040031361687691),(1347,995415378779332754),(1348,7895909072372517560347),(1349,1085494518957662409),(1351,7674768869354546372744),(1352,102265051004955),(1353,1966176),(1354,9150287705671201398812),(1355,9150566928848098377817),(1356,37782510941183411468107802),(1357,71334667074540694664347788),(1358,85770228736031),(1359,133049028091982),(1360,127008962789590),(1362,75566534695549045161828491),(1363,1157554862378729611),(1364,1103504516803125429),(1365,12987016787981905813536),(1366,7969898751338826875028),(1367,7969898769480768733332),(1368,75566829870479119807479986),(1369,1121528814205984944),(1370,12765628834750780792858),(1371,9445854489053589069977),(1372,8191345281055680061597),(1373,385054),(1374,1094503917571219657),(1375,9224435015574619635884),(1376,75567014405473849904087190),(1377,936841642433953932),(1378,8892398125847945208020),(1379,9224241334398806737050),(1380,1130522268155568263),(1381,1121523865061171383),(1382,963853889651286094),(1383,1103483076057931942),(1384,8929061902373466046630),(1385,869298643206905886),(1386,1121502422637977753),(1388,9224371956378910826579),(1389,119311374590104),(1390,119860794843274),(1391,137454725931226),(1392,73148498426727470214742183),(1393,140753663467696),(1394,9150666051479267508390),(1395,9445854489602539585717),(1396,77380439978821255440015510),(1397,9224453029973129003178),(1398,1116991675178483832),(1399,981870491076845706),(1400,968375087236792473),(1401,75567014405473850172580023),(1402,5071216492623280614692678891110569),(1403,124806650757288),(1405,68915413320611904489603206),(1406,106115557187614),(1407,1153027620096901273),(1409,8412584595156257628337),(1410,1094477526137757831),(1411,1153027620096901289),(1412,85222285762590),(1413,1044962121572728967),(1415,968375087236792467),(1416,69823878640316744065187990),(1417,8523413693229625057414),(1418,633900564675654784318671610036),(1419,9445854495102983405748),(1420,11437499272096421175318),(1421,1121521114201645228),(1422,1094495120404078731),(1423,619043469007508205172270973100),(1424,122609975640142),(1425,98967590600782),(1426,981870484633411611),(1427,86446239585456102966550542),(1428,9187564043226314096808),(1429,119853948862539),(1430,264946977058585753522872246294),(1431,67103352950441142341681286),(1432,8966176069101918019757),(1433,6442835983),(1434,1121502422369714342),(1435,786479),(1436,65894279435249244284600468),(1439,1916975),(1440,8965986917367544127627),(1441,1121498023584800846),(1442,9224471048768611377335),(1443,1157543865919889555),(1444,27808651491857247890653210),(1445,1067467472507240590),(1446,122408351372412926619615298),(1447,123315045737123898500644930),(1449,1040432681274515591),(1450,9482473233433140371603),(1451,1666447868389384290),(1453,7895909093815544946774),(1454,117570471193471488694116358),(1455,9445854496203099398328),(1456,123314123327853821684154434),(1457,9224457533572286881962),(1458,75566829861467523177136274),(1459,1153027619626918041),(1460,1103485825038254236),(1461,9445854495651665551541),(1462,66498926925102680015872140),(1463,11843327642267988451354),(1464,1121528813869506649),(1465,14020088509750865256508),(1466,869298094524989593),(1467,963870386016665623),(1468,8966176092743229816966),(1469,104576031414278396255363103),(1470,1126029113016328365),(1471,103916131229862),(1472,86441553765684210439553055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a436986f51685 0x21042628b3f0c3e 0x4c602385850b06 0x126c24e83c700a9) (w 0x211c27985bf080a 0x11fc1e685c90b96 0x12f427484eb0906 0x241441e88290c42)) (q (w 0x1b7434a89210d26 0x4fe42580558d32 0x2c8459f857f0af2 0x161442485831082) (w 0x127c5b084ea834f 0x24d436b848308fe 0x5cc32c86570e32 0xc5c18c830b0252))) (q (q (w 0x7be11b8185097a 0x8a43dc80df1096 0xae40d3833f0686 0x20a459081850fd6) (w 0x1614424883d0f42 0x254c5a987a2834f 0xbb402a8343055e 0x15fc2bc86111096)) (q (w 0x160c4208b21167e 0x3b402385851092 0xc2409f83408473 0x15fc2bc81850472) (w 0x160c4208b21167e 0x4fe02385851092 0xe0400082530b51 0x19cc2e5833903de)))) (q (q (q (w 0x8dc33086e9131e 0x18fc5784001846a 0xcfc30c82af0e36 0x172c333819b0002) (w 0x1544c18847131e 0x8a4425811f097a 0x69c14980ed027e 0x20f442081311092)) (q (w 0x2cfc59088290f42 0x16142bc85830afe 0xbac0248185008e 0x15625e884a8003) (w 0x11c2c285010ffd 0x974578411f830a 0x47c02441318596 0x2c4a000c7d30002))) (q (q (w 0x1594110404989e6 0x1dd208fc07503ee 0x188450040018002 0x1fac15c8848827f) (w 0x2400786de834f 0x25440cc41ef801a 0x3c36a41998c3e 0x1d7211cc00d0012)) (q (w 0x8744b842538312 0x12f443342558b36 0x259c0fe42c5913e 0x155c1088abe861b) (w 0x44a343158c42 0xcf60bf87588003 0x209a1bfc21d0b35 0x15dc41043818b96))))) (q (q (q (q (w 0x134610785948937 0x187c502450183c6 0xc1c19285948a67 0x5ca29cc6210606) (w 0x2d922abc17f0242 0x155a308c6f7001e 0x210c3c487690106 0x5fc59345579012)) (q (w 0x20e43c087610106 0x240e5463f9006 0x187c3f941cb95ca 0x1dbc4b1886a8ca3) (w 0x1986406889d1152 0x1e42333ca410c7d 0xc8c50446df953a 0xc9447e46e98c3e))) (q (q (w 0x30600780c08ddf 0x187c38cc19307d9 0x1de23c0c2d10eb7 0x23c9c7ff0106) (w 0x141c2ca475b8eb6 0x188457b831515d6 0x132c0bf88c68f2f 0x5fc4f047b981c6)) (q (w 0x11c3ad84c48f83 0x199e33387568eb7 0x93c04d47ed964e 0x24cc3ae884702fe) (w 0x1e844148211065e 0x8fc2b289b3107a 0x1df4591884b1082 0x16142c187ff0fd6)))) (q (q (q (w 0xb6c17080470c3e 0x2cdc00085610eb6 0x10420147f1808e 0x1fce04a808f07aa) (w 0x13dc252836d12b1 0xf5429083c10806 0xbc1358099074e 0x214003802d004a)) (q (w 0x258418a87f300c6 0xd5c3cb821d0436 0x1584310861f0326 0xb943f882db05c2) (w 0x1b52012c0010eb6 0x72c016c6ab0aea 0x141c004800f001a 0x188411e8af7157e))) (q (q (w 0xb8416d87f1004a 0x42b0875b05ca 0x15742548538804b 0xc9c2ca86f7023a) (w 0x29bc1ab8ae315ee 0x64c12486510dd2 0xd5a0e5c6210c3e 0x86e30f8327031e)) (q (w 0x2bdc31083730239 0x4fc1b98594862b 0x158209fcaf70c42 0x72e01280010396) (w 0x1e9c44187b90ecd 0xc5457584db0b2a 0x2c8c57b87ad0f86 0xc8c1928afd0f32)))))) (q (q (q (q (q (w 0x14cc57f83158c42 0x402385610c3e 0xc521b9c1cb004a 0x15e44414315864e) (w 0x188457b8aeb0b2a 0x86c11e84a585b6 0x11c01281cb06e6 0x26ca10dc0010ac2)) (q (w 0x187c033853396fa 0x14ca033c62103ee 0x12941d780670952 0x187c1b983150436) (w 0x402385610c42 0x1942012c1cb004a 0x401280678326 0x11c26280010f02))) (q (q (w 0x9654488008003 0xcd409e85851291 0x72e310870f0606 0x86e04d83130e61) (w 0x2204417876b1016 0x86a18ac8a50f6a 0x21b443087a9105a 0x1cd210dc8030ec2)) (q (w 0x1caa1b9c1850306 0x1caa252c1850316 0x1cdc39d87331702 0x90c1648aec8953) (w 0x6441ab8355047a 0x243d545338c3e 0x1cb229cc00f001a 0x1dba2aec183047a)))) (q (q (q (w 0xaa22bac86b063e 0x2c0c181833515de 0xcd6310861f06a6 0x19460c1817f0e51) (w 0x194439581870e99 0x8e644182388d57 0x1ba62bd83fb13bd 0x72a012c0251461)) (q (w 0x8f458182a903fe 0x21220e5c61f06a6 0x23f20ffc737090a 0x14e2398c61f0322) (w 0x1214406453990c6 0x7fc2548b810eb7 0x1cc43c24761952e 0x2e04398879a8edf))) (q (q (w 0x1e06370865f0ede 0x13a425e87310f85 0x2c8a3c0c7810f2f 0x1e063c087998e62) (w 0x22a23d4c7310e59 0x1cb23dcc74b090a 0xb243988533090a 0x43c0853385a6)) (q (w 0x1e4c33347818592 0x1e8402546678ef2 0x1d743be87799096 0x4944f6858506c2) (w 0x1b8432f84a90cce 0x12644af800109d2 0x1d6e3ad87328953 0x1fc6000858503fd))))) (q (q (q (q (w 0xb4c3c084a98952 0x1fce59088368f03 0x1e9a3fdc7310a71 0x1fee3fd84db0e62) (w 0x20563a5857b0f21 0x1e6616485850f31 0x208e42784db152d 0x18fc26d80250efd)) (q (w 0x2d6c42e40258fe6 0x923bfc95f09b6 0x1dfc27486e10cbe 0x1cdc54889bc905b) (w 0x197c2c2877d105f 0x4411882d0dc2 0x8042bd8728905b 0x20c600088150996))) (q (q (w 0x20ce3ae84cb1095 0x218627488358b0a 0x1e044118799105a 0x1d323c0c2d30002) (w 0x157439581870ede 0xb243c0817906ae 0x2aaa0c3c0010c3e 0x1e443be878b0402)) (q (w 0x86e4af821a8f03 0x197c5c087790eb9 0x253c26247798dc2 0x61e30f818710c7) (w 0x61c442c2cf160d 0xfec44141878c3e 0x13a44af88330396 0x9241aa819109da)))) (q (q (q (w 0xcd2446c61f06a6 0x11cc41185a10396 0x61c0008191111a 0x220a0e5c61f06aa) (w 0x28b419a883f1556 0x72c24c81910492 0x187c1a98355030e 0xcd612482388397)) (q (w 0x1fec1ab8b230dd2 0x64439887a90ede 0xcd22d0c0010c3e 0x168441a4335847a) (w 0xb24000882309d2 0x28b22d0c1cb05a6 0x1b32374c4e90f2e 0x87c0a08a3b075a))) (q (q (w 0x167c08e86550426 0xcd41fa89fd15c6 0x28b455584eb115e 0x1264374853303fe) (w 0x4310861f0b42 0x72c16982c9030e 0x50630f8862823b 0x2c8c26d857b0f4d)) (q (w 0x72e29c87850e5a 0x2c8a109c3af167d 0x1e640a043ad8b0a 0x1cdc06b87f2875f) (w 0x14ce0b981710106 0x72c109811b1576 0x504164865f0002 0x72e0c3811d0dc2))))))) (q (q (q (q (q (q (w 0x156a109ca410d4d 0x2cfc26281f70aca 0x1d74091849f0762 0x28b431082130106) (w 0xebc0e583ad1576 0xb2436b89050cbe 0x61c08e86e10282 0x1e1208ec61f110a)) (q (w 0xb24167855d047a 0x4740bc835506ae 0xf0a08ec0010c3e 0x2d42b884b5157e) (w 0xea41b8843b0016 0x117c24a84dd01ea 0x17ec28b8b5f0a5e 0xaa4462870f0f2a))) (q (q (w 0x6d4140828d16fe 0x13a20a0c6210c3e 0x61e2c28acd1066 0x72e10d800109b6) (w 0x1e443c082011415 0x1cca0e5c61f0396 0x20bc2bd87290242 0x197c0128abb0a66)) (q (w 0xcbc00081cb0dc2 0x9608e821d042a 0x1ec03f80a50c69 0x236c04d87c10d52) (w 0x1ffc3ae80dd0902 0x20f439b87a11052 0xc5455583fd1096 0xfd41c9859f0f02)))) (q (q (q (w 0x430f84e909d6 0x25842ab40a5945a 0xbd424f81f10762 0x18f44828667024a) (w 0x29437086d70cbe 0x8740128499145a 0x504060832f042a 0x4310861f12a2)) (q (w 0x2182012c11d0612 0x37600080a59046 0x37451687f109d1 0x199c4e98aba81bb) (w 0x1b84416865f0932 0xa0415480cf01ba 0x29206ec11d065a 0xcbc2548001105a))) (q (q (w 0x9406e80a5875a 0x23dc4434025823a 0x29ec4f884cb090a 0x1cb457b85090ece) (w 0xc9c19280c10f86 0x188430f80250646 0x9608e83090002 0xb4c05283250759)) (q (w 0x9608e80250592 0x2b4c19781830e59 0x401286ab065a 0x6441ac4025823a) (w 0x30630f80a58486 0x20ca06ec025059e 0x212a092c77f1062 0x13120a0c85d102a))))) (q (q (q (q (w 0x6bc16781b302a2 0x20c5204151804a 0x72e3b8884b0367 0x426d80dd030d) (w 0x7a42c287e8830f 0xb3c30d855f1396 0x49436c89210612 0x1b8432f84db0282)) (q (w 0x47401280dd030e 0x2962092c4c50002 0x13a427587b907ea 0x196432b89210dae) (w 0x161441c41418c3e 0x15d418f806a830f 0x77c15583d7019e 0x186430d855f1396))) (q (q (w 0x13a436c8921059e 0x2bf40c381cb12be 0x5040d781b10666 0x4944af8025048a) (w 0x474184815101ba 0x6cc54a406b8002 0x504035882303fe 0x2bf41848001048a)) (q (w 0x940d781b10666 0x4944af8151023a 0xfec457406b81ba 0x37627484eb03fe) (w 0x1aaa035c06b0989 0x94167806b0182 0xa7c57240258002 0x216c42c861880d7)))) (q (q (q (w 0x944a340c190ba 0x12f44db89d2804b 0x2cfc3048a0e823b 0xcbc3148a1e824b) (w 0x4942624141847a 0x2bb43138a7a824b 0x8f41a841518dee 0x6441f641878322)) (q (w 0x6443db41b38c52 0x77e313872e8397 0x14e2100c629081d 0x20e2109c32f065a) (w 0x80208ec7ff023a 0x189c4f2421b8322 0x1aec2c2811c862b 0xcdc01281250647))) (q (q (w 0x49606b847b0306 0xea63ec891513a5 0x23521d7c62913c9 0x2cc21e1c90909e6) (w 0xebc2624325864a 0xfb60928337004a 0x161423d85730d75 0x283c26243fb8306)) (q (w 0x18341fec337004a 0xf4c4504125824a 0xfea1e9c8a510d2 0xff2092c3ed024a) (w 0x18a426243ed8c0a 0xd4c197875e87f7 0x2144400823f0136 0x1e9c42e87a51056)))))) (q (q (q (q (q (w 0x6443af440f8c52 0xd452e445f8136 0x2a4201ac2ab08e2 0x12060ba81710106) (w 0x125a24ac36d148d 0x125447144a993de 0x6c41998b06892b 0x180c50744b5835e)) (q (w 0x2aac42a88570a5f 0x195c49a86d7156a 0x4bc25e8b810cb2 0x213442e8801106e) (w 0x17ec245853a8a67 0x18fa29dc2d30f2a 0x1b8432f866713a6 0x1e6c25e89c28aaf))) (q (q (w 0x3722aec5390f86 0x18fa2abc95f0aae 0x197c48287ed0642 0x155c06e86e10dae) (w 0x6440b4432192be 0x199c3bc863e8ae7 0xcdc01286228aeb 0x21fc1da855c8af7)) (q (w 0x19822aec5391646 0x195c34286d713fe 0x27b22d0c95f0cb2 0x1d84333863f025e) (w 0x60c07c895f0b42 0x4bc24289ec8c7f 0x1e6c0a88655897a 0x19860c185390f86)))) (q (q (q (w 0x1f0c3cd865515d9 0x194a32ac1830a72 0x27a21a5c32f0696 0xf741b5823d0322) (w 0x2c7a329c57309a6 0x472353c2c90dee 0x161408ec84b03fe 0x1b3615480cf0d77)) (q (w 0x7240ce80730ca5 0x19840658ae5065e 0x108c366825d0b7a 0x940928533082e) (w 0x189c2028321066e 0x60c1f6857b0c52 0xe9c50a465381f2 0xab4233852100ea))) (q (q (w 0x15cc1b584d2874f 0x6742378073092e 0xe9c0e482a30a36 0x32c19b80251356) (w 0xe9e21184170592 0x19541d385bd00d5 0xb241a7834d068e 0x3e420283210ca6)) (q (w 0x60c09283ed0a66 0x189c3148337004a 0xa94572406b8af6 0xe9e39084f311c2) (w 0x11c20c3c32f030d 0x155a2dec2ab0a36 0x155e3138629030e 0x11b42de83830951))))) (q (q (q (q (w 0x1bdc2ab80cf08e2 0xcdc01286cd04ba 0x25a254c94b0c4e 0x1c140d585bd950a) (w 0x1114022856b0806 0x13cc471836d06e2 0xd6c4a589ab0b86 0x15ac20185bc8ca7)) (q (w 0xe0c1d1849706e2 0x6841d3847108da 0x1a9c32982670542 0xb241a7834d068e) (w 0x1ac4a5835b0952 0x4941f6853301f2 0x18a419b80250306 0x1982035c57b0c4e))) (q (q (w 0x60c07c8321030e 0xe9e46286290c4e 0xd437b80cf0aad 0x9741d384051296) (w 0xfb429980f9118a 0xcdc0128183024a 0x8821d3c06b0af6 0x17c26983dd1696)) (q (w 0x2ce40b4814700ca 0xc8432a80cb00ea 0x3e42028423082e 0x60c09283ed0a66) (w 0x189c3148337004a 0xd1c1a6834f0592 0x25a254c57b074e 0xe1424b83710806)))) (q (q (q (w 0xe34238846d0746 0x12542e182a114ba 0xe9c1a7834d0952 0x15ec314862700d6) (w 0x4941f6853301f2 0x1ae19b80250306 0x16c42dd845b0f29 0x17ec28b85c48543)) (q (w 0x11ac2f9851c869b 0x118428c8aca869f 0x2cd41a685af069e 0xd36150861d0552) (w 0xd3e15284610a45 0xd3c155851908e1 0x16e42d987950bf6 0xa8630e82a1069a))) (q (q (w 0xd360c180f90d99 0x6cc04185a102e9 0x33c152811d15ca 0xd4a1a7c18301f2) (w 0xdfe30e823f06fe 0xe9e19780730ae5 0x37422dc3610ae9 0x3764af83210b42)) (q (w 0x110c37b837f074e 0x146424b8375088e 0x11c4236892d0706 0x16ec1ad834f0556) (w 0xd3412e82670b72 0xfb429980f90542 0xcdc0128183024a 0x148a150c06b0c06)))))))) (q (q (q (q (q (q (q (w 0x262151c2a308ce 0xdac474823d0322 0x1cc1d384d307ba 0xa8c15681c9033a) (w 0x16dc31f86550196 0x3e42028423082e 0x60c09283ed0a66 0x1ac3018337004a)) (q (w 0xa8e15082d30592 0x20c0ba81cb0b41 0x3e408e855d047a 0x11142e243218306) (w 0x11b41c1851b092e 0x3e415182ad08e2 0x940c181250a66 0xb4c19080cf066e))) (q (q (w 0x187430182a10592 0x13a2151c3ed00d6 0x257c2d0863f08b6 0x11cc37b823f0396) (w 0x2b9428f846d0a0a 0xa8c2dc85bb053e 0xb241698321019e 0x4941f685330542)) (q (w 0x187419b80250306 0x15a20e5c06b0c06 0x1e5429d823f090e 0x231412e85b302a2) (w 0x14cc2f382d312a2 0x940c1812507da 0x72c035861d066e 0xc840678034853f)))) (q (q (q (w 0x14cc462825d0b76 0x940c1812507da 0x1ac301861d066e 0x287a01ac29f0396) (w 0x1954065832f0696 0x266420284170c7e 0xab44d180070ba6 0x60c092853301f2)) (q (w 0x33c0e58337004a 0xa7c01a82c90642 0xfb4035861d0c06 0x257c22d863e8197) (w 0x87437081670cbe 0xfd44a684ed043e 0x87e0c1853d047e 0x8f404b819101b9))) (q (q (w 0x110c37b821f0806 0x125c1ba8371088e 0xe8c1c284730ba6 0x11c42368a5d071a) (w 0xc8406780cb0b76 0x72c14f80350592 0x3e4035861d0c06 0x60c09283ed0a66)) (q (w 0x12d201ac337004a 0xff430e806b814a 0x284a01ac035059e 0x12c3af80a58322) (w 0x1e9c42784bd09d2 0x21743d2882b1002 0x12e0c180f9109a 0x1140f283ab08dd))))) (q (q (q (q (w 0x32e1648b1e808b 0x16406ec05f011d 0x26d44fa81dd0692 0xf0c0d188c505f2) (w 0x1f3c31388d5161e 0x32c1eb8b0513ca 0x32e1328607064a 0x3be07780f10345)) (q (w 0x72423884231259 0x2d0407789a70a36 0x189c40280cd15ee 0x32c38489e50f9e) (w 0x2bd2077c2650c0e 0x1c2407782cf062a 0xd430382650196 0xd60928337004a))) (q (q (w 0x14a456584730645 0x188c3048183098a 0xb4c4628337004a 0x2002065c0cf167e) (w 0x1e94415885108be 0x64454d40ef90ba 0x154c2a58071011a 0x254429181ad0cd6)) (q (w 0x72e304879505a6 0x72c0eec2490a75 0x3bc07884610c46 0x72e3ca8337004a) (w 0x3bc230852303b9 0x77c3ca81cb0376 0x9bc14082850852 0x32c12580b7054a)))) (q (q (q (w 0x32e01a81250306 0x2a5c54a84d7114d 0x13a43ad87b9090a 0x188c30486ba8377) (w 0x33c0658337004a 0x2dca065c0f90306 0x1f0c29c888b0612 0x72e0c880a50402)) (q (w 0x1b5c0e5895f0375 0x195c34289351242 0x47404181750cb2 0xcea08ec18301f2) (w 0x161441f41bb865e 0x32e0658b3e8397 0xa0417d85291629 0x92421441dd85a6))) (q (q (w 0xaa450781dd03cb 0x276c23841dd85a6 0x1e5428c80ef090e 0xa1412d8ae903be) (w 0xaa412582ab0502 0x1d7a077c62305a6 0x20ac42888010136 0x2fc238885d0f4a)) (q (w 0x5441378519030e 0x7741dc80ef162a 0x92c15589510bce 0x2c52077c2d30552) (w 0x7920a8c2d315d2 0x19c4003826f0502 0x77c04683e483bb 0x6d4140856d0852)))))) (q (q (q (q (q (w 0x19ac137892d00e2 0x11bc05f84ab0942 0x183c16982a908e2 0x72428c862311fe) (w 0x3bc0a881dd0772 0xb4c4a882a90556 0x166a038c337004a 0x8740e684710a32)) (q (w 0x103c1998007017e 0x6cc1a9828104de 0xaa4155824b0492 0xd40658337004a) (w 0xbda046c183024a 0x18f43f6866702de 0x156437081ed0cbe 0x4741e084ed014a))) (q (q (w 0x167c2cd83f50a2a 0x1bdc11f8565129a 0x11cc24b837506e2 0x92c238846d073e) (w 0x1364156800b017e 0x9450786090096 0x1c404682c9066e 0x3e40c180350196)) (q (w 0x18c2ac40ef824a 0x166c1a28517011e 0x1bc0fc85650442 0x18e1248ae3001a) (w 0xd8c1bb841908e1 0x15942cf859b07fe 0x114031819d001e 0x2b8c16481c9144e)))) (q (q (q (w 0x159400440458492 0x2b8c02281cd129a 0x182402580ef0492 0x1c419b8025141e) (w 0x60c09280350196 0x2cfc04682c901f2 0x12e2bc8856808b 0x1161fd80450989)) (q (w 0x1aa031c1b10ea5 0x224c02282cf0c52 0xd402282cf00c6 0x9450e8b3e806b) (w 0x18a401a8045866e 0x15e44514035898a 0x340048afa80df 0x1e4c097883880e3))) (q (q (w 0x2360ba81710106 0x2aea065c19102c5 0x3345794035806a 0xcbc11c40cd9662) (w 0x67459a40ef96ce 0x3437b8009001e 0x4763138b67065e 0x1aaa092c1930921)) (q (w 0x2cfa0a8c72d065a 0xcdc01286271212 0x8540358150839b 0x1ae0bc835506b2) (w 0x15fc4ab87190e85 0xd419b80251212 0x7762bf874282a3 0x18a410fc5790e89))))) (q (q (q (q (w 0xd42110c151006a 0x14fa12dc18f0376 0x15c4006836b0262 0x2dd212ec50709e6) (w 0x2a9c12e821d047a 0x18a42798ae5033a 0x255a14fcb5311a2 0x88414f82a18c52)) (q (w 0xd420e6c1cd02a2 0x2a9c12e821d0432 0x18a42798ae5033a 0xd4210ecb5311a2) (w 0x124150425d8666 0x7340e282ab01da 0x5460a8822116a6 0x2d7c58a828d03c9))) (q (q (w 0xd410f41cd8a52 0x197c067848083cb 0x13a414086e10552 0x47410a895f0666) (w 0x25440c981df06b2 0x188c30481cd03ca 0x5440318337004a 0xa362bc876a8443)) (q (w 0x5e40bf81df023a 0x25440e681e50442 0x1d3a0e6c15100c6 0x1b5c36c87290c7a) (w 0x1ac27481b30dc2 0x1d2c3a3873b097a 0x12f447b406b8e66 0x84c3e1864f0612)))) (q (q (q (w 0x7965b389d5065e 0x8863ab81231005 0x54401a871900d5 0xcdc01286230c12) (w 0x2d9c0f28aec80d7 0x3042bc83d283cb 0xaa45788921019e 0xccc27482810db2)) (q (w 0xc2410a81e512be 0x87c0c9835506b2 0x15e407740c1806a 0x5fc1aa828d01df) (w 0x1ac10f80c102f2 0x943118609039a 0x5440318035066e 0xd438c81dc80d7))) (q (q (w 0x4744ea40c180d6 0x3044ab411d92a2 0x3944e0406b80d6 0x1ae1fd806a8183) (w 0x3b457885bb08d9 0xd438c858a81cb 0xd410f81518c52 0x12407682aa839b)) (q (w 0x189c5a9821d038a 0x189c08e40499212 0x63c0778354823b 0x18c08e806e81df) (w 0x63c19b80250092 0x2d1c063826e80df 0x4760768af10226 0x4743e7847900dd))))))) (q (q (q (q (q (q (w 0x63c024806301de 0x1262398337004a 0x12440ef821516d1 0x11cc31385fd0326) (w 0x1ac0a881cd0092 0x161423c884880c7 0x1104058404b8096 0x3b4578846d0226)) (q (w 0x12403181930096 0x11cc19b8025039a 0x255a024c15100d6 0x1d02024c04902a2) (w 0x12e02480350b06 0x94024852f1125 0x90c12e4063866e 0x2b42035c1b1035e))) (q (q (w 0x57a037c8c515c2 0x2bac0fe805b00ca 0x2d9c19680c70c3a 0xd6430e8aea8163) (w 0x1bc01f8243061a 0x64c0d981870162 0x80444940b189ee 0x1ac462806f0502)) (q (w 0x12c0c980630162 0x2aec02488910092 0xb240a0872c8093 0xd402482d1059e) (w 0xd402482d1043e 0xfd447c85908097 0x1594484859f0e8e 0x1d0c10f8629047e)))) (q (q (q (w 0x1ca426583130afe 0x1d2c3a4804b0ca2 0xb3c396872b0e66 0x12416482d105a6) (w 0x11401a8337004a 0x7d409b8ac6806b 0xd61fd8034808b 0x7ba024c1930895)) (q (w 0x63c1a8404b8ece 0xcbc49c4063864e 0x18142f0406b8c52 0x2c63038b4480df) (w 0x2d7a077c32916a9 0xa4c226411d8c4a 0x54619787308283 0x27c20e6c2430669))) (q (q (w 0xb3457441dd8c0e 0x79612c86ac83bf 0x2bca08fc241023d 0x13fc52f41ef8c0e) (w 0x80627f866283fb 0x26a0ccc1af0331 0x6dc2b4409b82fe 0x6de0d88af4835f)) (q (w 0x87627986030b7d 0x47a10fc60510f9 0x2b8c4aa411f8656 0x6be12081ae84bb) (w 0x24ba120c17f063d 0x181c0db426f8312 0x29dc01787d4836f 0xa362c0883a8503))))) (q (q (q (q (w 0x1eb214fc035166d 0x6741c542a1865a 0x676004800d001e 0x21ca14fc29f008d) (w 0x1604425428d851a 0xa9625e84e88547 0x21920bdc17b0ec5 0x15e402342c9897a)) (q (w 0x107c30284ae859f 0x7362bc81cc85a3 0x224402342d3865a 0xa8e151889685f3) (w 0x1dea17dc263161d 0x24a186c373094a 0x67a049c09702ae 0x55e182830304c6))) (q (q (w 0x12cc20284b902d9 0x634087416d896e 0xcf43bd4263818a 0xc560c6815e8627) (w 0x1b6c34d88b506b9 0x163c4ce431f8dc2 0xc7e18f84ed0b26 0xc4c0c481850e99)) (q (w 0x204c0c2877c8313 0x20740c287868627 0xc8e30389a88643 0x292a0b3c28302cd) (w 0x11a133c267084a 0x160441c4325863a 0x684402433390ca 0x68630181a3035a)))) (q (q (q (w 0xcd640e85811025 0xcee40385810ffd 0x171a05fc0bf1445 0x134a19ec0bb017a) (w 0x232c17943458ea2 0xd2634c868b067e 0xa020f7c1ef1609 0x141c2cc4007800e)) (q (w 0x15bc2cf42818a0a 0xd364b585a68697 0x1bc20a0c14116ed 0x17fc2fc82af0b92) (w 0xd6e29486a2869f 0xd7621e84490b89 0x1f9a1bac39d08d5 0x15dc44c437f8a92))) (q (q (w 0x1a0c4ba42fd85fa 0xac237438b85ea 0x18741a7402f805e 0x16ec1b182ac869f) (w 0xd8e310846d08de 0x443d18b2d0f55 0xe3606780f10d22 0x24b42dd8ac90559)) (q (w 0x1c14301838d08da 0x4bc24e438d8c42 0xe8e4e986cb073f 0x167c11981a5008d) (w 0x10f426983dd07c2 0x21241a787b10742 0x204c39b830f0416 0x20ec41e88291072)))))) (q (q (q (q (q (w 0x187431085a30972 0xc3c10541a58b0e 0x207c44e8743069f 0x296c47243a790ea) (w 0xc3c30e86930e36 0x1ac124834a8757 0x24142a38a3680d7 0x210c0d383ab0716)) (q (w 0xd2e1878839025e 0x12e41a584e305f1 0xd8a1a5c61d0502 0x188407680e505b2) (w 0x1df41a5881281cb 0x1e3c1a7872a8697 0x11a1c5c7830ef6 0xeae2be881f0eca))) (q (q (w 0xeac1dcc57d10cd 0x180c1a586030eea 0x20ec1e788388697 0x2cb41e788748757) (w 0x33c3ba83ab0772 0xf74269843d08da 0x188425c834b07ea 0xc4c41d434b8c06)) (q (w 0x21d40c2881e8627 0x180c3ba857d0757 0xd2e1a583b98626 0x1e141e0c43d035d) (w 0x138c29a86370742 0x39431084b90716 0x180c30e828113b2 0x205c1a7873a8717)))) (q (q (q (w 0x33c596885f10d6 0x3943018363074e 0xe841e0800c869f 0xd3c27185350c6e) (w 0x188425c838d034a 0x187414089d901ca 0xd3e1a5838b0c06 0xc3440c81810e79)) (q (w 0x2764072838b069e 0xd2c301861d0502 0x15f418981a481cb 0x71c0768a33074e) (w 0x134c21e844908da 0xd2c07283dd0802 0x39630186210972 0x1bdc1ee835d0289))) (q (q (w 0x2457b800d13c6 0x25c40f3806b001e 0x64457189a50ade 0x187412480a50366) (w 0x2e04023406b8c06 0x61451b86d10cbe 0x212c4368827076a 0x39443d8791113e)) (q (w 0x135430184b900d6 0x3963018956814b 0x3920c8c3ab0f11 0x15f440440a5814a) (w 0x180c05287ff01cb 0x1a6c35c40a58c0e 0x6ce0f88046834b 0x1e0c187812f1692))))) (q (q (q (q (w 0x217c43a88191656 0x7c630184b910f6 0x7c4035c06b09a9 0x7c417e883a83e3) (w 0xc4c2ce41f18c06 0xa0642588391026 0x205c40f8b7b0ef5 0x1b5c34d89050d72)) (q (w 0x180c1dc84e90dc2 0xd2e23982330502 0xa041a5857d113d 0x187425c825d0466) (w 0x134c1ee84730c06 0x255c0f880a50886 0x180c4ab806b0c06 0x1ffc30180e480d7))) (q (q (w 0x202a035c60700d6 0x176c51940a58aee 0x13cc1f0834481cb 0xabc51a41f184ee) (w 0x15840f8832484bb 0x1f841cf406b80d6 0xbf442141f1825e 0x21a42bb883884ef)) (q (w 0xbf616c8af08503 0x5440338b670f85 0xd162bb88a482a3 0x189c311434b9096) (w 0xd761c289ac869f 0x20643b1817d0f05 0x94c409417d8312 0x53e0a7884a8313)))) (q (q (q (w 0x269a129c57d10fd 0x67a1b1c1c901e2 0xc043dd80650266 0x4dc09987a280cb) (w 0x204c458877c8603 0xe3654f88488717 0xe86179897b0b21 0xe9e1f783e70e39)) (q (w 0x1b5c0b983eb09d5 0x127c36889050cbe 0x14d446943a7874e 0x6c429a82e311ea) (w 0x1ce40a0877685c7 0x3ec2ed86108283 0x1e015800681f7 0x10fa1d5c6250ed9))) (q (q (w 0xed651983ab0516 0xee61668acf0239 0xf06002800b01e9 0x2ae21780ab0d3d) (w 0xf0e21b809d0d3d 0x1721e7c6251399 0x1760e2852d05aa 0xf4e3648219079d)) (q (w 0x5c21ebc5651565 0x27606880fd013a 0xd62068c585108d 0x1a8408c43598c3a) (w 0x1a8404c416182c2 0x3443ef43dd8222 0xf8608d817681a3 0x20621f2c2d70551))))))))) (q (q (q (q (q (q (q (q (w 0x172c4d043e7804a 0xfee48d8b1887db 0xdfa136c27f04d9 0xf54522437f8a86) (w 0x69c40943fd8aaa 0x11f406b84528803 0x22cc0c089bc8807 0x188434d865f067e)) (q (w 0x181c3dd440f8302 0x10961708a048833 0x54c214c02b0221 0x10de01d8099012e) (w 0xffe03b83ff0131 0x2b9a223c22f0535 0x2834152444b850e 0x116e0ea8a64889b))) (q (q (w 0x10f425180bd084d 0x13cc1ce8ab0884f 0x11dc354445f9172 0x1c2c4eb446188ea) (w 0x784268446b8d26 0x25e223ac35706aa 0x74c00a820704fa 0x3fc1a1809d01fa)) (q (w 0xc24485420782ea 0x81e103833e84fb 0x2d2223bc18510ed 0xae43fe4481861e) (w 0x4bc4054491901a 0xdcc40c449590d2 0x125e1e8820086e7 0x1a1449089f705e1)))) (q (q (q (w 0xe60e98038893f 0x36422a87271631 0x2c6448786b483a7 0x128e1f884548943) (w 0x2ab2048c3d50121 0x35445843d5831a 0x4cc0af44a5856e 0x45606481148953)) (q (w 0x12ae16582590551 0xdca25ac1930131 0x1cf43c183738302 0xc743e6430d861a) (w 0xd044808b72896f 0x134630585668997 0x3d600084db01e9 0x134e40585770ffd))) (q (q (w 0x2fc47183e501f5 0x2d943b985090172 0x99430381dd137e 0xb342ed811c817f) (w 0x11ec06c845481f7 0xf9605d819e83bb 0xd602380351075 0x13561cf85a516e5)) (q (w 0x1a1449a892105e6 0x12f446d812f0cb2 0x7bc09e81e489af 0x7961328607100a) (w 0xa9c0c4806902d9 0xa1c0608329019e 0x11e430380350956 0x1894424883b106e))))) (q (q (q (q (w 0x4f420c832313ca 0x2bdc16a81b68183 0xc8c20c82110182 0x794192813d09e6) (w 0x332060c9e50c4a 0x2bdc0e4875d0656 0xabc16582ad04de 0x3042788b0501d2)) (q (w 0x204c132860703ca 0x20dc23c884b006a 0x279431288491076 0x1d7419580648183) (w 0xabc16a826f15ee 0x33601a88130c0e 0x3a6279814d1085 0x6263038265100a))) (q (q (w 0x6240da80e9017d 0x279431280c1064a 0xde42028450817f 0x172446e86bf0162) (w 0x2a0c4e48b230d26 0x194184832b0652 0x62c3038265064a 0x1cdc163826f0eba)) (q (w 0x20ec41b8479017e 0x279442586251092 0xc72060c0351026 0x269c01980470a42) (w 0xce58281c303ce 0x4ec2028a991071 0xa2c4b980b10236 0x304582803305d2)))) (q (q (q (w 0x62c163826f0eba 0x20dc23c80bf0e6e 0xd4409883b0c0e 0x279431288491096) (w 0xcc1b184b68067 0x20e420f8ab8817f 0xc2410584b9097a 0xb1c137875d00ca)) (q (w 0xd44098607090a 0x33428d8a7e806b 0x2bc40768805055a 0xc9401a87370262) (w 0x212c4248033017e 0x279431282651076 0x13a2019c4c10c0e 0xb841a8403588f2))) (q (q (w 0x136c16840658486 0x3063138b6a817f 0x1342066c0f906e5 0x64c03240e983ee) (w 0x3e63048aa480cb 0x172098c62905c5 0x18940d7405d848e 0x62e1b5835c8313)) (q (w 0x10320c0c1810949 0x13f422d4197832e 0x6de0c68436835f 0x117a055c3610155) (w 0x18245b141c38c06 0x62e1b7818a83cb 0x7be17082db0011 0x82e001804d0df1)))))) (q (q (q (q (q (w 0x266a108c4790d61 0x63c23a4105820a 0x2b7c006424796ce 0x1cf209fc621027e) (w 0x12720bdc6ab02f6 0x2b043f542878e2e 0x27e43588465057a 0x1774142884903fe)) (q (w 0x60c31085c90bb6 0x13cc3ba80010e6e 0x11c42584bd063a 0x20ec26d88390ac2) (w 0x2b1455f42858206 0x118c20b82611172 0x6d4142821d0b82 0xc7427984c50c42))) (q (q (w 0x28f20dac561008e 0x2b141ec8b2307fa 0x105c45c83770a5a 0x136c310861f08c6) (w 0x13942798103107e 0x11c2628561063a 0x14042cc4261836a 0xf642b183fd0b3e)) (q (w 0x12f40ff844c850b 0xddc2af884b0bb2 0x16fc2e48285148a 0x13cc27281b504c2) (w 0x1cdc18e84c50306 0x20fc2b08001008e 0x1dd408188391076 0x6d626d86210c3e)))) (q (q (q (w 0x51c0a1805902d1 0x20e409787fe80b3 0xedc59341438efa 0x9a42e34261964a) (w 0x17c0a342698846 0x9d613a80a8854f 0x1792168c4910fc9 0xae435a42e3888a)) (q (w 0xc8e073826285d3 0xca63c580831089 0x25043ab831b101d 0x16602c81628637) (w 0x250a02ac0551071 0x1a84467435d861e 0x28ac20d43618886 0x68c2e343638bb6))) (q (q (w 0x11b42588a53016a 0x2fc20f8a1b077e 0x80c0cb40bf836a 0xbcc1788053032f) (w 0x68e1e884cc80a7 0xe1a1b7c0c50951 0xd842cb43738076 0x160439b43d18a52)) (q (w 0x886592822087fb 0x11aa206ca5702e1 0x4fc129441988fa 0x11cc152413f9646) (w 0x11541f488c284a7 0x195c36b865b1226 0x1116477806a886f 0xf3a226c5a30d1d))))) (q (q (q (q (w 0x2b2228cab307be 0x6d41c18abd149a 0x27bc597445b89e6 0x117e20b81b50ee6) (w 0x1a32142c2950509 0xf0a1c0c7150702 0x7403d8463872e 0x5c407f80fd0536)) (q (w 0x197c326868111da 0x13b427483cb0702 0x12143ce88111036 0x23b203dc0d5019a) (w 0x1b8432f8681088e 0x1cd406a804700f6 0x1ee1bf87e7104a 0x33607380eb0f3d))) (q (q (w 0x29e21bfc62507a1 0x2af41bb43818b96 0x10ec08843d19362 0x119623b878a888f) (w 0xd0c19f82330d85 0xb2e165833088d7 0xc6a198c441088d 0x2b92223c309060a)) (q (w 0x1be20f3c51f03ce 0x197c3408343020a 0x164c21641058d36 0x17c410e442d8b1a) (w 0x2bdc54044759212 0x1f1c2ff447780e2 0x71a248c6250a6a 0x189c32e437586ea)))) (q (q (q (w 0x9ac3e88166893b 0xcb4197800e82cf 0x12a63058a0e894b 0x91e193824705fd) (w 0x292210dc3270435 0x17d217fc60d0276 0xaf414d44b78c12 0x13461f48916899b)) (q (w 0x13660f181d90a41 0x5c2271c29f0f91 0x97435a420b8416 0x2864068425d861e) (w 0x120625e848089e3 0x2fa27bca6301a1 0xff43a040bf87a2 0x13f630380d087fb))) (q (q (w 0xf8a1d7c3af01a1 0x16d423643e38a12 0x14062e380d089ff 0x11da282c0e30f9d) (w 0x1be2072c3d301ca 0x1b5c32f86bf0946 0x138a251c0e30dc2 0x1d943ff43e787ce)) (q (w 0x141e2c2884b1072 0xbca284c9a51645 0x872179c12f061e 0x14a28ac7210bba) (w 0x14e0e8824f0562 0x5d41f883eb13a1 0xfc606b847b086e 0xd8a21bc93301a1))))))) (q (q (q (q (q (q (w 0x1ac21b1c60309e6 0x1ac228bc38d00aa 0x34228cc38d1066 0x1814068441f883e) (w 0x148e2ed80d08a3b 0x342299c5c101a1 0x171406845358b86 0x14f630180d08a77)) (q (w 0x342279c4f301a1 0x168c215453f91be 0x105e20b80d08857 0x9c2211c42301a1) (w 0x99406842718b46 0x150e2ec80d084cb 0x25da27cc5a309f1 0x249c06845478b46))) (q (q (w 0x152e4fc80d08a93 0x3422a9c72101a1 0x139406845578f66 0x156645c80d089cb) (w 0x3422aec5a30b2d 0xecc06845678f7e 0xf162d183c48767 0x3421b3c5a306cd)) (q (w 0x24240684569919a 0x15b653380d08ad7 0x34220dc41b01a1 0x2014068456f9356) (w 0x15ce51780d08ae3 0x222a037c06f01a1 0x2c406845758b46 0x15ee52a80d08163)))) (q (q (q (w 0x3422becb1d01a1 0x28ac068421f843e 0x162e50180d08b07 0x342297c52f01a1) (w 0x99c068421d843a 0x1e2d1800684cf 0x3420d0c1a101a1 0x1ac068433d867a)) (q (w 0xe362d1838c80d7 0xed2098c5a30261 0x168c13643b58b46 0x30606080d084db) (w 0x34221fc5a3087d 0x288406841c38386 0xce01980d08b1b 0x13d207dc0fb01a1))) (q (q (w 0x168c58b44f58b46 0x111622280d08b1f 0x3420dac1b501a1 0x116c068426984d2) (w 0xdfe2d1837e88b7 0x3421e8c3d101a1 0x11d4068445f88be 0x164e5bc80d088eb)) (q (w 0x34205fc0bf01a1 0x145406840e581ca 0x3461b180d08a2b 0x14621b1c5a30a2d) (w 0x123c27f45178b46 0xb6432e82fd01da 0x157c30d42fd8c42 0x146630e89b289ff))))) (q (q (q (q (w 0x51e057814702c9 0x165e3b4817f0f11 0x166e257843b06cd 0x172c2c881a30c2d) (w 0x14d422485e48347 0x17ac45b833e8b3b 0xec08c459f8572 0xb8400645a183de)) (q (w 0xa2400645a385b6 0xa261ab835503c2 0x13dc19e80b7043d 0x29219ec51d0ada) (w 0xb4419d87ff0756 0xa7414d824f055e 0xb4628b8848814b 0x2a821aac8fb0701))) (q (q (w 0x2b3441d43818a06 0xb3458d819c8a07 0x9b20cec38105ae 0xa7c1ab83510c3a) (w 0x29cc1ad844c84db 0xc6c4cb8826859b 0x72e0e5804685af 0x1e406783e11611)) (q (w 0xb5c18d87fc86af 0x6ee0e581ba85af 0xdda18dc42b00d5 0xdd40f584170086) (w 0x22ec00081c3039e 0x3e41e240438396 0x3240ad81cf06ee 0x10c01f811903d6)))) (q (q (q (w 0x95453585631176 0x4002829f1396 0x63c170824506a2 0x462021c1cb0c52) (w 0x22ec1bb81c70882 0x14dc0f483ff0396 0x109413580430a5a 0xa7c0d882e1048a)) (q (w 0x10e0008629031e 0x56e0e5824904b5 0x8fc03980dd02bd 0x56c08081070b46) (w 0x63c26480430376 0xa7c00280f701e6 0x40c3d140438396 0x7ba039c04301d6))) (q (q (w 0x1cc07b802b070e 0x72c083818f053e 0x72c142402b8492 0xdc41dd836680e7) (w 0x9243148a3881bb 0x72c1bb40f38ac6 0x41e0e588ba81ef 0x154a0adc1cb13cd)) (q (w 0x72c00741b18396 0x360e5800c801f 0x1572004c1cb0011 0x72c33541c38396) (w 0x73e0e586a0838f 0x1a920f4c1cb07b5 0x72c2b441eb8396 0x9560e586f6848b)))))) (q (q (q (q (q (w 0x2c4212dc1cb14a1 0x72c10f426b8396 0xa160e58594843f 0x19921adc1cb0d5d) (w 0x72c1ee43678396 0x5860e5816086eb 0x7ba038c1cb00e1 0x72c1b041ef8396)) (q (w 0xdde0e5837e86c3 0x91a1bfc1cb07a1 0x72c23b42478396 0xf460e584a48703) (w 0x145205fc1cb017d 0x72c07243db8396 0xf760e585a081cb 0xa221f0c1cb0b45))) (q (q (w 0x72c19e42898396 0x1ce29e80728397 0x3fa06cc0d90999 0xcf61e580fd08c6) (w 0x9fe4ee827f0c01 0x58a212c5851051 0x2fa220c1e9026a 0xa5403780f70892)) (q (w 0x972037c4f309ca 0xbb40ab40bf84a6 0x97621287ca84a7 0x109603e812d02e5) (w 0x1482224c1b509b9 0x9ec48c815b0a56 0x21ea0adca1b0712 0x62c07b44638306)))) (q (q (q (w 0x1296211819e88ef 0x9d21dbc3b702e1 0x1be414e899b009a 0x97432f86811422) (w 0x1336298858c84eb 0x29f2231c4630f21 0x13960da80f706fe 0x6d4236827b0949)) (q (w 0x1544838838894b 0x24228acb370b0a 0xecc1d8851502f2 0x24602382450ac6) (w 0x2442f985f70835 0x7240138405083e 0xdfc2ac84f108e2 0xe24321845b08e6))) (q (q (w 0x13cc0da800504f6 0x108c22f81b0800b 0x9e279853d0016 0xdfc272841708d9) (w 0x158c2624091836a 0x67c03483b3008e 0x2441ec8005004e 0x32013c53d09e6)) (q (w 0x13cc29e8a290b06 0x3456184cc80d3 0x916279853d1312 0x98613082871005) (w 0x88413085790651 0x1dd44af817d05ae 0x304291853302ce 0x15ec22c8405048a))))) (q (q (q (q (w 0x158c1ef806914d2 0x7ec2228555008e 0x261c02d83bd03f2 0xf640f680050016) (w 0x9c29e84f30122 0x1294211847480b7 0x6d4013805b033e 0x13cc04883d9000a)) (q (w 0xf9427b40278a7a 0xf64013857d043e 0x14f427980050122 0x16e3058252804f) (w 0x1a612585c90a65 0x13b2048c47909d9 0x246c0b840c188f6 0xe2427841678532))) (q (q (w 0x2082002c0050062 0x1bb4293403188ca 0x7e646485ec836b 0x12c406e841d01ed) (w 0x115210fc60903d2 0x8861f483eb0c26 0x18d2122c25d0c65 0x9741b4425384ba)) (q (w 0xb5e12e885284c3 0x4a2194c25d0c59 0x974051412984ba 0xda612e89808147) (w 0x2d320fec25d03f9 0x9745a743b384ba 0x26e12e809a877b 0x2d721ecc25d0e0d)))) (q (q (q (w 0x97400143df84ba 0xf3612e83cc8007 0xf0a054c25d0151 0x97410343c384ba) (w 0xf9612e8460840f 0xe3a105c25d0415 0x9740d1438f84ba 0x97612e833c8347)) (q (w 0xf9a134c4fd04d1 0x2c021433d853e 0xc6e18d8a868087 0xfc217ec61d05f9) (w 0xb641d543e78306 0x105e128829c87e3 0x107629083790d81 0x1b7c3a58151104d))) (q (q (w 0x1e4430f8183030a 0xaf412e415190f6 0x111619482d68847 0x94614c85cd04a2) (w 0x61441380f30689 0x212c0eb879110f6 0x3dc1c2890c83af 0x2432059c0c90166)) (q (w 0x44407b80290912 0x11bc23680b307aa 0x41c0bc86df02a2 0x2ce231874b03ae) (w 0xd020a8c53d0a01 0x120454941d796de 0x10941f782530bae 0x5cc00d824f0b02)))))))) (q (q (q (q (q (q (q (w 0x80c422817101b6 0x1a1c37f88690f6a 0x1a4c19f82b1041a 0x262c345863b0d06) (w 0x8ec24a880b03ae 0xcfc11482b50562 0x1a0c31d869302e6 0x22044c581d70d16)) (q (w 0x6e24a880b0f6a 0x1b742298ad909d1 0xad634986990d7e 0x27422a80190415) (w 0x192c31d86c501fe 0x82e06a8a430cfe 0x3fc04e80150005 0x12ec1e14003809a))) (q (q (w 0x13a42768397002a 0x192c36e80ff01fa 0xa640b3804d0cfe 0x13606a8183115a) (w 0x13b400a812d04b9 0x3fc0b888ed09d2 0x60c325863b0dba 0x16944f6401581aa)) (q (w 0x98412b812d0976 0x191432386730652 0x5c04f84390186 0x60c07f80fd0736) (w 0x944054409d84f2 0x4b400e84bb072a 0x5c447684e909da 0x192432686570dc2)))) (q (q (q (w 0x17bc14d8279013a 0x54389867f0d1a 0x12140c180d5009a 0x761cb8038802b) (w 0xe642482bd0e6d 0x1b52026c1830ee9 0x11a04ec7a30aee 0xc4a04fc2f10456)) (q (w 0x7ac08c40a98206 0x71c519412d85ce 0xe9c409425188a2 0x1e3212bc30f025e) (w 0x13ac36c89210c2a 0x9441fa855f0b92 0x94619283cf1566 0x13220b3c0d502cd))) (q (q (w 0x1604164425184a2 0x152130c0550546 0xd1402a42798b0a 0x11a14cc281097a) (w 0x94626d825104f2 0x13a42a7847304fd 0x195c1fa86d70b32 0x1fac06a8171051e)) (q (w 0x187c09f81df1652 0xc742948b3f0c42 0x11741d5427f808e 0x2b72147c1e109b2) (w 0x3a41e9830509f2 0x83c10a821916fa 0x1cdc234828f04fe 0x11c0008b3f063a))))) (q (q (q (q (w 0x136c2248621074e 0x86626482510eea 0x188410782150609 0xc94203884a841f) (w 0x1d7418483271026 0xeac22e8520842b 0x7840ec81e3064a 0xf8c08e832483b3)) (q (w 0x4fc4b982150606 0x83c26d84c903b2 0x48c081862104a2 0x4763ba82190236) (w 0x78626d81030285 0x71c2b183670d91 0x8fc40941e3890e 0x28cc1458507027e))) (q (q (w 0x11c59f81e30756 0x1dd426d81e1074e 0x47412884c903b2 0x40c41c411d864a) (w 0x9e20ecc4db027f 0x76408e804709b6 0xaf40b3411d8fa6 0x6960d286e082cf)) (q (w 0x59a0ecc2eb0a0d 0xcf43f58167849e 0x1cdc424814303b2 0x112402380010b0a) (w 0xbac08e877509b6 0x7fc163836283b3 0x23c410641e18e6e 0x120c22241e39316)))) (q (q (q (w 0x13ac1e380510812 0x5cc51b891109d2 0x12fc31d86cf0dba 0x112400081e080a3) (w 0x47442487d309b6 0x786081829f1026 0xe406a82410029 0x1fac000873703fe)) (q (w 0x20f43d0884903c2 0x1f4c08e87750206 0x5626d813f03b2 0xb5a01cc61f094d) (w 0x40c39b411d8d3a 0x43e98183027f 0x13439541d9802a 0x543e9800103b2))) (q (q (w 0x766026813e802b 0x61e1a881870541 0x26d20ecc1d90fa5 0x1b40af82890506) (w 0x10c0d441e1865a 0xffc26441a981d6 0x6a408b803f020e 0x90c01f82e10646)) (q (w 0x51208bc17903b2 0xf840f7807711d6 0x4041c3808f012e 0x5402c80c90212) (w 0x1d43e1414586a2 0x6a61a8816505b6 0x83e196832f0f85 0xa9c02f80e70165)))))) (q (q (q (q (q (w 0x1d405781448167 0x6a416d87c30166 0x76408b820f06a2 0x17c0a240b382f2) (w 0x1d40b28147015e 0xd4416d85390353 0xcbc0d442158426 0x12f40c382db0f5a)) (q (w 0x5e40ec80b3042a 0xba059c4b9022e 0x1d40d581690216 0x79c016402f802a) (w 0x324084809906ce 0xfec1ab402d82d2 0x54c0838111019e 0x72c0168077010e))) (q (q (w 0x2bdc0f7879b00e2 0xb94157829f005e 0x4e409a835105b6 0xd9408384ac805b) (w 0x1b54008802b03ca 0xa1402385790afe 0xb6c00a8af703de 0x21e09c813503b2)) (q (w 0xb404383730355 0xa7c3e281350272 0x146405984b9022e 0xb60ec817906a2) (w 0x11bc1ce8085012d 0x42408081ef01ee 0x1d403680c90216 0xb40b280cb00ee)))) (q (q (q (w 0x5e40ec801506a2 0x1824008402d8972 0x17b43868623093e 0xb941a38aed0aea) (w 0x21e0048309055e 0x15142c482050401 0x17a430b82b30576 0x1c2c38d82f10bda)) (q (w 0x18bc38189690c7a 0x12741278aed0aea 0x6e204bc405087e 0x32e24784fb0cee) (w 0x1494286851f10e1 0x2bb42ba85e90b52 0x1a1c45a86ff0196 0x25c258811b1316))) (q (q (w 0x654270808706b2 0x1eb426381cb049e 0x2bdc3cd800900e2 0xcbc0dd83d1041e) (w 0x2cc0168309065a 0x1f140bc80150972 0xb608b81d9053e 0x1a0431e809f0539)) (q (w 0x16441d0872502d6 0xa7c3e2824f010f 0x4940438aec812f 0x2bdc3cd81cb049e) (w 0xcb41978ad3041e 0xa7c3e281d90612 0x11a043c02d022e 0xd4416d8117075a))))) (q (q (q (q (w 0x27e0ec8179010e 0x62c1c381e9005d 0x2ce00a81ab0076 0x7a408488eb0131) (w 0x10c09c816502be 0x5404f80750166 0x5e4043835103b2 0x11042468aae813f)) (q (w 0x21c04f80e7018a 0x11b2043c17903b2 0xc541ba80bd021a 0x3140078075028e) (w 0x2e00a800b01ce 0x54236843d0635 0x73c547409f80b2 0x16404f8107021a))) (q (q (w 0xa9c3798af6813f 0x10ac18d81450ae2 0x27c064810b08da 0x239c1728519002a) (w 0xa7c1a882db0016 0x6ac1678238813f 0x27c07580430056 0x7641a882db0016)) (q (w 0x2e043811702f2 0xae004802b0139 0x18ec0bb822f008d 0x262c127868b1262) (w 0x20c3d1409d825e 0x162c32c804702ee 0x33c0158359013a 0xae3cd812f0012)))) (q (q (q (w 0x14cc29e81b310fd 0x1c6c4c58b730b92 0x7c436889050c7a 0x1e6c0978af7073e) (w 0x2bb404b853a813b 0x1014236848f05c6 0x1e6c3d6802b013a 0x84c3e8820f15ee)) (q (w 0xcbc56981bb07a2 0x21c0058309065a 0x1f140bc8015005a 0x2e08b81d9053e) (w 0xa1412a826d0add 0x1c1c3402b95ee 0x9b40fa819f0076 0xba003c327002a))) (q (q (w 0x6ac01d838700d6 0x14640228063000e 0x1141b780b3064e 0xb6c28c802b00ea) (w 0x2c0318ad5064e 0x1e08b817903b2 0x281a005c1cd008d 0x4dc0f0402b81d6)) (q (w 0xb6c063802b035a 0x1c11e81790016 0x3bc123400b83b2 0x2c099800f04be) (w 0x1c11e811703b2 0xa4427a806a8017 0x1104057815f0176 0x44c0208089091e))))))) (q (q (q (q (w 0x3e06380e70646 0x1ac13884f50521 0x57c0b4848f0272 0x6b4021806d0226) (w 0xb6c063802b001e 0x76400581cd053e 0xb4c003804702f2 0x1eb2003c007008e)) (q (w 0x2e025878502fe 0x1dd43e9817f0ea9 0x18c42d44007800e 0xe0c07b400f837e) (w 0x1e00380a88057 0xc2016c32110e5 0x2cda017c3130aee 0x16040164031809a))) (q (q (w 0xc4a021c313005b 0x60c3c440458b0a 0xb84024404b8e86 0x98c05a81608093) (w 0xd9c13b404d818a 0x1340e0810f0192 0x1c14f808f0132 0x21fc1708243007e)) (q (w 0x5e40c8832f065a 0x219c1628354809b 0x10ec031c4b10a6a 0x70404983a501ee) (w 0x1fdc00387cf0fa2 0xc9c4048309053e 0xcb443f8243113e 0x18a035c191065e)))) (q (w 0xb8c03580b70172 0x464087812d113a 0x5740ac815500ee 0x19c01f8359009a) (w 0x227c43f82e10486 0xc9c196832f1012 0x1c3e781790612 0x1360c8829f0fee))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1826969),(1,214036185039945389884543622185169514101459907418177551),(2,1058472920454586482),(3,1761313),(4,98967590600839),(5,810742502202245153),(6,98967590600843),(7,276895188119542529707702894009510433681369394770706466),(8,1053922586415644778),(10,1827031),(13,326707297479799010224456539914513796038687),(14,1188994835135143942),(17,846849518089030855946956030024),(18,1004403328727646255),(19,1058472920454709362),(21,1040449725651321031),(22,126456722743329),(23,16107700257),(24,3154386969),(25,999901933895303246),(26,12987052816778924843040),(28,1121528813333381289),(33,15436611617),(34,12885286945),(35,46),(36,140750441750681),(37,1053925882802741281),(38,70729134023864930181849121),(40,321026965525019457111936381779941646952060755439140870),(41,427413762655321143917864083924467887513646),(42,119853277749326),(44,544759510679549847462585991314),(45,71031328720404924974973062),(46,1085494516071604377),(50,106115489931417),(52,1126024159509233715),(55,75566756115030772146692210),(56,98967590600871),(57,77380144844449966189871218),(61,614076294640189571752417296415),(69,916177787583101432530488442964),(70,86446239720557494717898774),(72,12987052816778589241376),(77,309515236545769524621889232925),(81,156547503123621811077211596800599508926496),(82,6288081825264291465718382450753558),(83,37783211944482009621430304),(84,1572897),(85,2028471242300489109506482273075206),(86,127008761258150),(87,8117414157133615882380),(88,1098993770350174322),(95,4237620758467755823035434722096331082307166240),(96,12986944724889504055321),(102,7932964726946336424000),(104,9445854491254625575026),(108,11437526309087280939033),(110,619041052225937777969524744307),(114,75264524642104469267742834),(116,1085496717980688557),(121,132506923409601),(122,1004423123561496710),(123,14228750536),(124,8670969634721742692491),(125,9187564043223428407410),(129,79),(130,130869429999517199419834399),(131,119311441690777),(138,65289853400914029070958728),(142,1472732059369308232),(143,1085496715363328157),(148,14942272545964605792262),(152,1121528811319795827),(158,986391133134307406),(159,1245208),(160,117659959230487),(161,119859250315291),(166,107),(167,85767141990461),(168,1058470171340324978),(171,75564800543959784178663558),(173,4888632709881555368296136372732039),(179,299616248301339463385859964953),(182,41542878105489425341999258353432526870),(189,85772107784223),(190,12886179873),(192,2398324453952106733582),(196,136905372631213),(200,128655746220065),(203,262473513392673069347169959946),(204,1121528813333184681),(205,194620672491619),(206,9187518997881440100524),(208,9150643486745980616818),(209,517249969361716922252418954640481151582236),(210,13023964301730452471840),(211,1116992768381034553),(215,277330306866150144393750085666),(216,9150643533480191475826),(218,15053047625036465766440),(219,65289668897444495090720903),(220,986374640459890766),(221,869298643206905995),(225,9187564043225978830963),(227,136903762043084),(231,14832836817),(233,284752808613717738307371589657),(235,284745856294081232413839851546),(238,12618009843414642122777),(239,9445854489602136907926),(241,299616248522722925113529073690),(242,1085496717511073962),(244,121510733349021),(245,136903761952921),(249,10994736874783114616842),(252,1400686012351053880),(254,33853944816845430664527916),(255,1116976276981882958),(259,29233222134314316329594321042099601097795785900042),(261,1003653327783565184292127319654322263709417497),(262,11806461178467179749408),(264,36574286124867380379582496),(269,132504104689821),(270,1099007517198532722),(271,4766915968432169989640401739473011),(272,217903744039531901117022855190),(274,1121528813870096557),(285,277328793864097632646026559522),(290,1823976541990764550),(297,1841990940500246534),(298,98968060395688),(299,3894532158230787802892022227140639),(301,619039843189415175948126568586),(302,25577393817150391245278141298661327990851740188678),(304,126458467721309),(306,102816619585650),(307,1017933924591100018),(308,1017931725836279922),(309,8523238036351483216022),(311,4612122915974116999197),(313,3579060206902842753046),(314,71946777681972486200700469567958466566),(315,16108044394),(317,8523395679932774531207),(318,57123921881760154756759566),(320,16107913306),(323,27808651527870649867649038),(326,1884256),(330,1085496717980950733),(332,131956025860189),(335,1581239),(337,1884284),(338,12987070831177367224352),(346,53340344482982234131238060359843840022),(351,11806208973589042167833),(357,55315034689386229911437448),(358,9187564043226314358899),(360,614065411835701621388577538080),(363,1747451636638908488),(372,96718677800160054364004384),(374,1058449279075721355),(377,94905288935630121780789279),(380,1917158),(381,968376736571383955),(382,9261387039519393898649),(383,986394433817034909),(384,842259452384034894),(389,122105197422654854925770786),(390,12886147105),(393,12885540897),(394,6936682921528952782988),(396,123617277192009961460531234),(398,1884207),(399,36574175444400737622622240),(402,230),(408,7859263322892843270280),(409,15436824666),(410,15436611648),(413,15436562490),(414,14966775872),(420,1059731987518848873676346228762),(421,1966204),(422,1445719259778662482),(423,137455665397953),(429,75566055066682432951656602),(430,37782916774043986778521632),(431,106390084339080283384422432),(432,9445818460807668375752),(433,5030577360136991922315807670337568),(435,16174973137),(436,15089702383366206349318),(439,56826413324833400894414988),(443,9187564043225978699891),(445,16643981359),(447,1058472920589369458),(448,9187564043223227007144),(451,6494033124652764741768),(453,58031317285805668635426830),(454,136347294523470),(455,2535548817784198423395765091368994),(463,12765561280206010277919),(465,27808651527885493341773846),(467,29319845736435318991872026),(468,284753715345052498618726211606),(469,1121528813870317752),(471,1085489568940515442),(473,14942425704640249831496),(474,9187564043225643245683),(475,18136064199188913963876374),(476,9187564043223428407462),(478,15053106169082507141192),(480,117657945956491),(482,69823657419017042332819571),(484,269902967976462551764787347462),(486,63140865388219903370051416335550390344),(491,9187564045425672847533),(492,14942074387581001416719),(493,9150643533480057020530),(494,65289115477109534427873415),(495,14351832620417824284678),(498,15052993577442018517068),(499,3579060206902305873945),(502,113643639274792352479641625),(504,9187564043225643016345),(510,15436283928),(512,1116998272918601785),(513,12618117929806504124441),(518,27808651527870649867649046),(519,8782835536162544072894824801624089),(520,7505328435577908255056601729613842),(521,12470512453668838203410),(523,11437499269896189689875),(524,8356986654850057351666474860937241),(525,77380440032892491400659058),(526,574473999819255121857583767577),(527,120410953375858),(529,209531928449054416897175884165599798392596960473333766),(531,121510397894811),(532,65287897906425678936473735),(534,37783101264017565484982304),(539,1062978720179241074),(547,9224137734563671056445),(548,14967062642),(549,1153058409375310005),(550,1121528812863561843),(551,1044962122311057576),(552,1121528813870227632),(555,105557411618831),(565,792352958149339777467081490464),(571,8191322759208849580167),(580,999917329071677587),(584,1121528812863619241),(587,277331515939638287204440408098),(589,131954280882240),(592,309519768837001462063827255318),(593,106690950599804599530684447),(596,1085496717712302267),(597,842273747780182166),(602,7674714826158548025480),(603,1121528814138802395),(608,1966158),(610,1966127),(612,240),(613,309520072249192106574746091552),(615,66196547657538609962229900),(616,217903744039531901117022855194),(617,16107651130),(618,517286689366230118061172669833153459150879),(619,2535585955985303143781221217329166),(625,12281446446),(632,1058472919313989746),(633,129208120270962),(635,1017933926738837618),(637,1121523865061171353),(638,16845856882),(639,1711498158918041660),(640,1126024165750882418),(641,117657945448526),(642,117651435413527),(643,8043618121405337698335),(644,77378373691276822760915022),(648,13651113095330674655303),(652,1130509621959983257),(663,1085496717712302194),(666,1126034061355532402),(670,16846250098),(671,842271545871089778),(673,136905641074802),(675,9445854489604351754355),(676,8338928240844812271730),(677,9224489053821406429298),(680,619041657168494456948043432090),(683,9187564043225643262066),(684,1058473471284658290),(688,234),(691,1121528814138802290),(693,140753260757106),(697,8671014676764995158130),(710,1058473471284396146),(711,9445854489602204008563),(712,14020088512500852293692),(713,8671010163816297185394),(715,1053928081825996833),(717,619037123143232549430729719923),(718,75567014306385861807587442),(719,36574286156377732552253472),(746,8892267487368991449230),(753,8892199940522547437706),(762,137455665553630),(791,13651153631026661179442),(796,3449143),(797,3514655),(798,3547451),(800,3285257),(805,3514649),(806,3547417),(811,3383583),(815,3547423),(820,12482723887),(823,3383599),(826,8523395679932774801543),(828,3383607),(830,160949132097927575430135726094),(832,3547447),(833,3383611),(834,3416379),(845,3547457),(856,36574286124867380446691360),(857,3383631),(858,11806479192865622130720),(859,3481935),(860,11806479192865622065184),(863,3383639),(864,3579060207452397232153),(868,1121528814205984976),(871,3514715),(873,9445854489604284416153),(878,3514721),(881,10551758312384275669018),(885,215421213946507966182341214239),(887,1153027620029702304),(888,37783211921949166198521888),(890,1085496718383636653),(892,10551929453568162258958),(893,4464580488031405129753),(894,3416435),(895,3449203),(904,1523770),(911,160950341171321142648986877966),(927,41542878107970445126276395387788345386),(938,1277980),(954,30),(966,124),(975,864771402066083904),(977,80273610948686),(983,1445722008624758840),(984,5050916748228279694518374927654944),(994,1490998),(999,1753174),(1001,96),(1003,9445854489054595588249),(1004,12618090910408166268950),(1005,12618090910408166268998),(1006,309521584070535900715876286496),(1009,792721504743784529),(1018,15436529718),(1049,85768417288270),(1087,1053941280395296874),(1109,19647258394216945615552526),(1114,3449209),(1118,26599578134303431016497166),(1119,3088737),(1120,36574286124865180886564896),(1139,837771247731761298),(1145,309514328670813196232205615135),(1147,309521584070576447957808676896),(1153,309521584070549411513952895005),(1154,3383643),(1161,3449175),(1163,26599578080272879938953242),(1164,116009685147786),(1168,3416445),(1169,1116998272918749241),(1170,1966110),(1172,16107700288),(1173,29319845722916825407553568),(1179,4612122915974116933661),(1181,26599578080260235488075790),(1183,1884190),(1186,12885426223),(1187,1572928),(1195,1966314),(1197,86444910960509036817276950),(1198,1917024),(1204,3383667),(1206,12214255663),(1207,2332704912893443004169322554933270),(1209,1126002723596443802),(1215,19647258443765338347929626),(1217,11806479223652350337056),(1221,11585073225236054728730),(1222,9445818463007362646217),(1223,117269494144196338226946082),(1224,66528306159694),(1229,11437373169657520111647),(1232,13872496542762007986201),(1234,1153027619627073696),(1246,10551929440923711389721),(1250,16926990841650492131688462),(1251,11806479192865420607517),(1252,36574286084320138514333728),(1255,140753260757211),(1269,12765709902292852490266),(1273,29319698112917294823981078),(1277,9224371956933029609619),(1287,137455128527041),(1288,10551929453568162258970),(1294,140753260757179),(1298,9445854489055267061929),(1299,1153054011261788336),(1311,8670969634171383144587),(1314,9224435015574619898060),(1319,571996609764109550677930729494),(1332,1040455772025569414),(1334,5821685454393598548673618205999129),(1335,1085473625619144864),(1338,1126003273486254131),(1345,11806461196059701379097),(1349,1085494518957662409),(1352,102265051004955),(1353,1966176),(1364,1103504516803125429),(1369,1121528814205984944),(1371,9445854489053589069977),(1372,8191345281055680061597),(1373,385054),(1382,963853889651286094),(1389,119311374590104),(1413,1044962121572728967),(1420,11437499272096421175318),(1425,98967590600782),(1433,6442835983),(1439,1916975),(1449,1040432681274515591),(1451,1666447868389384290),(1462,66498926925102680015872140),(1464,1121528813869506649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568800 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18e1a8824912ad 0x5e403a887f05b6 0x19e0c8804d00ca 0x5e41a8824904ed) (w 0x12d2035c191009a 0x42036c1cf021a 0x17e04a81b700be 0x239c0718b190a69)) (q (w 0x1fdc09b87891012 0x10a41c34087855e 0x172404380110076 0x1b6c34088b50bda) (w 0x17c1fa84e70dc2 0x5a425c842700da 0x19c14f8179062a 0xb9444e8479055e))) (q (q (w 0x8f428c80070f9e 0x19403582db10fe 0x255a008c191009a 0x324084809906ce) (w 0xb6c43f823d0022 0x134032817900d6 0x1672008c0670322 0x25bc43f823d0a32)) (q (w 0x1fdc15782e505b6 0x109c25c8065053e 0x38c03183150236 0x4d405d878910ce) (w 0xdbc05783151012 0x1340338011018a 0x1fdc00387cf02f2 0x165c0258191053e)))) (q (q (q (w 0x11541c884ec8023 0xee26383bd07ca 0x3041f483eb1275 0x12e42a8404b8946) (w 0x3dc1b387b1131a 0x2aa42ef80b50ffe 0xf0407a891915b6 0x77c1d585fb0392)) (q (w 0x187c012819d0772 0x1bd418e80150c42 0x20ec0008b3f098a 0x82c09d8a74804b) (w 0x128413787ff0eba 0x126431087a1056e 0x20dc06b883b0306 0xb741a9404d802a))) (q (q (w 0x1fac02689470492 0x34422582cd004a 0x131459f831d0c3e 0x20ec0c185031096) (w 0x9600a80010e6e 0xe40ed83f50839 0x20dc0128b230332 0x131437a831d002a)) (q (w 0x439b883b167e 0xe6127829c804b 0x1372012c025008d 0x40c281405f802a) (w 0x1ec3bd4063802a 0x543e740659032 0x197c326820680cf 0x27cc370812b0d36))))) (q (q (q (q (w 0xf9c3c7406b8182 0x191a036c8251092 0x30c00c801d0c82 0x3fc22984550142) (w 0x1afc261834301fa 0x230418b869b0c9a 0x9bc38a870b0d62 0x1e341f685cb0fba)) (q (w 0x6614f806d058e 0x19c00c80d70ee9 0x6619e87d300c6 0x1fe43c7804b1091) (w 0x7415e87c4803b 0x18c00a80190f9e 0x1f9402587fe80f7 0x30412e84e8810f))) (q (q (w 0x4ac32586dd003e 0x20f43d0867f138a 0x74c58c824f02ce 0x50404387c50096) (w 0x5400c87cf003a 0x132043c07b00c6 0x1fac3c687dd0612 0x1f3c02f801d07ce)) (q (w 0x1ec03180150032 0xbfc125820a809b 0x1e8440982d10292 0xbac02687c50096) (w 0x643e78063010e 0x1ec02f8499002a 0x11a00cc7d30eea 0x6600c804d8062)))) (q (q (q (w 0x1014058407b8892 0x1c5420189a10b92 0xb1c132840f0d8e 0x1b6036885a810f) (w 0x104c21784310421 0x115400f82530d7a 0x1afc09581270806 0x29b420c89bd02ea)) (q (w 0x1ffc422806b07ea 0xf9c043883d0f42 0xb1c18f806701ae 0x126419e877500da) (w 0x18c00a861f00f6 0xc343e9829f0032 0x13cc527401f853e 0x143c28986fa80cf))) (q (q (w 0x13a400b842280d7 0x1a0436b80ff0536 0x1b1c35f812b0c9a 0x5e0ee89170d82) (w 0xde4033806b1081 0x52c2744067857a 0x193436b80fd0006 0x5c36386bf0cbe)) (q (w 0xaf40ee89171276 0xc03385608007 0x1f14025883d0f42 0x640318775003a) (w 0x1ec0a084990f9e 0x1343e9801f002a 0x28c28887da8007 0x1afc25e840b0b96)))))) (q (q (q (q (q (w 0x5615286d712d2 0xe8a001c003027d 0x251a00bc40b097a 0x22f200cc0470a0e) (w 0x1614012401d880a 0xc02384c50a52 0xe3ba832500be 0x8942ab844316d9)) (q (w 0x14a00fc0750312 0x88404840258672 0x38c01c404b8946 0x13607183a88073) (w 0x1f8a000c0010005 0x12e40f484eb0082 0x38c3e24003831a 0x17e202850080a7))) (q (q (w 0x1fe4454830f1315 0xc3c0f14063904a 0x38c01387ce80cf 0xba4425406b819e) (w 0x204c3ff88490fd6 0x13623c804c80db 0x1ee08183130031 0xefc25c84ff0ab5)) (q (w 0x1824042806101f2 0x131c27540618002 0x133c1b3408787ee 0x1d60c680750baa) (w 0x3e439186dd0005 0x4042805700c2 0xd6c1dd81068007 0x10606380410226)))) (q (q (q (w 0x8c437280210489 0x16ac2d382ef0336 0x4ac09384b1080a 0x15040b988ab0236) (w 0x25a433786570c12 0x8600083410d26 0x1af401d819b0115 0xbd40b783690dce)) (q (w 0x130c010807f045a 0x248436e86190972 0x1a6434186bf12d2 0x12641a086930d2a) (w 0x125a010c30f0a82 0x1a4c30b86191306 0xee32c86571242 0x1d459180410595))) (q (q (w 0x4c07080030f9e 0x1cdc122805d031a 0x1ad4541830b055e 0x20f430480471306) (w 0x33c119830f0f42 0x93424b40038002 0x248417886170c32 0xc34986950d06)) (q (w 0x46c09581271522 0x88c01d817302ea 0x8411b82350452 0x20ec1c6884b061e) (w 0x161441e87a11092 0x15042858711008e 0x17aa001c58700f6 0xe3c0d784eb117e))))) (q (q (q (q (w 0x4e4608483062e 0x37c0f982450cd9 0xe6449081a28043 0xfca020c6950866) (w 0xecc04083f906fa 0x16b40cd86e5048a 0x12c425984050762 0x430485410972)) (q (w 0x8141fc81fc80af 0x18641ae84eb086a 0xbc404380571256 0x1acc4b489210dba) (w 0x46c09581270d06 0x75c34986950d32 0xc3c12785410d72 0x82402b861a80c3))) (q (q (w 0x8ec35b86ff0e36 0xac434486870d06 0x93c2a081d1004a 0x49c095811b061e) (w 0x12841018020804b 0x4ac093802511e6 0x86030824f0a82 0x1af4261819b0821)) (q (w 0x36c12984eb0dce 0x284403e808107d6 0x1b7437f817302e2 0x18c34586870c76) (w 0x22242a084990042 0x1fe412788a90f7a 0x2aa010c8490b0a 0x37c3178483098e)))) (q (q (q (w 0x25a43ee86f10256 0x93c18780670942 0x10041c6884b0d26 0x20f43d0806d0fd6) (w 0x161c28580210206 0x8603d80030e22 0x167c37881210081 0x172c03382e90fba)) (q (w 0x21ec3f78923061e 0x1c44010886f10f2 0xe03d84990006 0x1824000862b0c45) (w 0x6c2001c00300f6 0xf7c2a480e1003a 0x7600084f30236 0x8b415a811b12fd))) (q (q (w 0x8600088ab0682 0x88c4c7801d076d 0x8630480210452 0x2b4014811501ed) (w 0x3e43d181c909e2 0x24dc495875d0972 0x4279826706fe 0x263c00e871e804b)) (q (w 0x8406780250452 0xabc16382c10e6e 0x21244258479061e 0x8a010c83d0f42) (w 0x10141ca83cb023a 0x8742f78091006a 0x174435f88b50dba 0x1a4c34b86990b92))))))) (q (q (q (q (q (q (w 0xc3c28586b51392 0x84023402388f2 0x212c3e780230802 0x1ec304829500de) (w 0x21243ff883d09e6 0xc081883b0982 0x1c0c34080a48007 0x14842d480cf037a)) (q (w 0x2a2c1c184ef08de 0x1d640f4852b091a 0x1e7441385cb0136 0x1ff43f3824f1036) (w 0x11dc3cf40218002 0x1d640f680f903ca 0x209c2e5809b0e7e 0x844fd84af082a))) (q (q (w 0x206c3ce807b0c12 0x1ff43f3824f104a 0x13444f940218002 0x11e4071816d0236) (w 0x1f9c03280210f9e 0x1ec304894509c6 0xc4098819104a 0x10843cf40218002)) (q (w 0x41c066815b08da 0x38c02540238002 0x19401187cf08f2 0xefc4a284e30fce) (w 0x209403d80210776 0x8600188131032 0xfac16b801d122d 0x24404384c307d2)))) (q (q (q (w 0x14c13984a3006a 0x11e44a284e30fce 0x8403788270f9e 0x206c3ce807b0c12) (w 0x204c40c88250ffa 0xc409849b0006 0x37c0ba40038152 0x860018560803b)) (q (w 0x241449084d505e5 0xc3c34986950d06 0x9602781968047 0x185406f804f0791) (w 0x5c40b982f713d6 0x197c31e86cf0e36 0x12f4381870112d2 0x13a41c983cc8053))) (q (q (w 0x46c0b6404189d6 0xc92025c00102e2 0x159403840218042 0x1cc1bf8a45144a) (w 0x344279853d0b1a 0x392027c5290c4a 0x20400e40538922 0xddc24581c2803b)) (q (w 0xed41dd81c680af 0x15c30484b10966 0x72458540618002 0x18629480610372) (w 0x1132031c4df0799 0x42fa40658916 0x11bc20a802a80cf 0x283a015c00108da))))) (q (q (q (q (w 0x41c015406d8002 0x44e785608057 0x3a037c4c90c52 0xacc37083110d02) (w 0xd8c27488f70052 0x20f402a838d1096 0x93c41c88490f42 0xbdc115829c801f)) (q (w 0x196432d86850c72 0x16140a187ff011a 0x534285800e8053 0x93c01480db0286) (w 0x16143f5806f0ffe 0x6ea007c29f008e 0x10f43d18059007e 0x3dc24480c90662))) (q (q (w 0x4236818f01e6 0x16611682f6807f 0x12fc02882870d16 0x11b4202803f0eba) (w 0x3c23983c504f6 0xa406780db01be 0x1340b387cf0e6e 0x212441c8143049e)) (q (w 0x20f43ff87a10fd6 0x11c2c284c5167e 0x3e000806f053e 0x154125805f0819) (w 0x13cc29e806b0052 0x2cfc3f588390286 0xa7c00780470b0a 0x372007c7d300de)))) (q (q (q (w 0x13ec0f5849306c2 0xfe00086090c4e 0x1362a682491565 0x1b5c4c5835f0b51) (w 0x196432b86850dfa 0x1340b6804b0236 0x212c277883b0a06 0x1fac071824f0c12)) (q (w 0x1f3c01f8001053e 0x2cfc0988529089e 0x1ffc14f800f0992 0x79201fc0470b0a) (w 0x3e407b84510bc6 0x26c257875d082a 0x1e8441e883b009a 0x1fac12786091096))) (q (q (w 0x19402b87ff053e 0x161459f803f0002 0x14a414f8047089e 0xfe00784c90262) (w 0x1f3c39b848f09f5 0x93c01480e301aa 0xa7c2c287ff0fd6 0x1324294803f008e)) (q (w 0x15ac4ab4029801e 0x4014800f0c4e 0x11c2b38b3e807f 0xa401f804b8002) (w 0x444ae400f801e 0xcbc1ee4011829a 0x12c40b187a30876 0x18240038179043e)))))) (q (q (q (q (q (w 0xa600080c901f2 0x18ec342805902ed 0xd4201fc67f0cf6 0xabc115822f04fa) (w 0xe601f8b190072 0x37407b80290236 0x9243ae8a2703d2 0xc441d873702fe)) (q (w 0x1f3c07181790c12 0xa7c3e2824f000e 0x18a400880470b0a 0xa6000800f0992) (w 0x1f3c07181790071 0xa7c3e2824f000e 0x161401482490286 0x1c4400784c9008e))) (q (q (w 0x3c2978010800f 0xc9400084c9000e 0x3e23c8014800f 0x1dd2008c47f0081) (w 0x15401a4007800e 0x423740159092 0xc600084b28053 0x11b201ac001095d)) (q (w 0x433a40398002 0x1060008a1c807f 0x2ae2026c0010ad5 0x451f40518002) (w 0x166000835a80af 0xeba019c0010065 0x4254405f8002 0x1ae00084b680cb)))) (q (q (q (w 0xd3a037c0010b35 0x415a40758002 0x1ee21681d68003 0x1b74349871b017d) (w 0xcd203ec68b0d06 0xc3be407f800e 0x11c2c28007064a 0x20625c86f08007)) (q (w 0x22d414b80690bd9 0x1a637086db0d02 0xd61da81c30069 0x216001806b0991) (w 0x95c00d812f00f5 0xd2c49489250532 0x150400382811526 0x1c017808509a6))) (q (q (w 0x1f5c16f83808037 0xbe31281eb0756 0x151a03dc3b50071 0x1894017848f06e2) (w 0x1543d8402f8a52 0x251433485851076 0xc19280070f1a 0x6e023801b010a)) (q (w 0x6a042c0071289 0x6e0038047008a 0xdfc07b839d00a5 0x106c2ac80730a86) (w 0x1324312852901a2 0xc94001801b09e6 0xc640da40038526 0xe00185608037))))) (q (q (q (q (w 0x1dd2029c6cf0691 0x1fd2010c0070042 0x14c1cf40738006 0xc3c205812f019e) (w 0xccc13087cf002e 0x13403582fd0546 0xcec146807300ce 0x1324312807f05f2)) (q (w 0xb0c01240178042 0x1ad435c82f5107a 0x8c03e83a7057e 0xccc13084d7025e) (w 0x134151806b061e 0xcec1fe828d0a82 0x84312807f05f2 0x24fc18e80170992))) (q (q (w 0x8e0428046802f 0x132423983f11599 0xd2012c0030fd6 0x694276403580de) (w 0x1b2455983f50466 0xb3401280350a9a 0x1ec441984b900c2 0x18243f5883b1096)) (q (w 0x8c59f80190b0a 0xc00380470cd2 0x12c26480170042 0x5e3ba80210992) (w 0x5a200cc0070086 0x7ac22580c700ee 0x2adc1d5858f06ee 0x1c186817d05b2)))) (q (q (q (w 0x5c3e281790c4a 0x132400c85290006 0x1741c040198042 0xc3401680fb003e) (w 0x1f1400c817d0626 0x1c010801702f2 0xbac001c4c90006 0x5e12c8002800f)) (q (w 0xa00cc60b0005 0x7ec001401f83ee 0x8e29f80028043 0xa012c13b0005) (w 0xc1c001402d8606 0x10e3068002806b 0xa025c4fd0005 0x29bc001404d8656))) (q (q (w 0x186176800280a7 0xa020c0410005 0x25cc001405180a2 0x15e02b800280d7) (w 0xa039c26b0005 0x47c0014077827a 0x1fe377800280fb 0xa042c2fb0005)) (q (w 0xc04001408782ae 0xce01980028113 0xa045c0e90005 0x9a4001408d8956) (w 0x17e02f8002811f 0xa048c21b0005 0x1c13a406580ca 0xe02d8002800f)))))))) (q (q (q (q (q (q (w 0x266c003801d0801 0x6a003c0e30d02 0x8342f585ed0732 0x6e15c86930e16) (w 0x105a00ec0430061 0x44152403181b6 0x1b5c32c8921097a 0x89c14d40118cae)) (q (w 0x10e06a82b70302 0x6a02dc1d50685 0x842ad401b8b96 0x6403a4093877e) (w 0x1ee247807a80eb 0x15941eb821708d5 0x1b4c01782af003e 0x18e434980430e6e))) (q (q (w 0x14a4312865b0cae 0x1ec39b402f8b0a 0xbc0ba80cf01aa 0x1d72017c0470b0a) (w 0xeac02882af138e 0x14642581c3076a 0x124c1b083bb00dd 0x189400c805103d6)) (q (w 0x2dc42d340518a52 0x14441c840b0fb2 0x1a4c2c280430e6e 0x195c37e86391226) (w 0x1be427786590cb6 0xbc3e782cd01c6 0xbe0238075128a 0x64023806d1289)))) (q (q (q (w 0x8dc00d40438992 0xcdc0ba838b0cae 0x17aa028c7a1107a 0x22d4349801b00b6) (w 0x20200dc65b0cae 0xeec02c801d029e 0x212c00c802b06d6 0x10141a68342803b)) (q (w 0x11cc18b80390616 0x20ec25e83630de2 0x20e409486e50336 0x15042858047003a) (w 0xe3442587a1107a 0x14140b9811b1092 0x35406f87370036 0xe344248051019e))) (q (q (w 0x20f43d0884b034e 0x11c01780430b0a 0x13242c383250a16 0x131200dc0471576) (w 0xbe023801900ce 0x1b9401c819b16ad 0x17b41ec80cf08e6 0x25a445a80310536)) (q (w 0xd0c34986970cf2 0x142c03288130802 0x20c42487a10a82 0x204c20086ea8063) (w 0x11f415e81f88073 0x14c284404381b2 0x10c39b81930092 0x1f3c01c86290492))))) (q (q (q (q (w 0x132411782290062 0x20c017838d1092 0x2aec023801b064a 0x1f140238b3f008e) (w 0xb1c5a987368037 0xbe14f8813055e 0xa018c077010d 0x1840a740398112)) (q (w 0x7c03840438612 0xab401a806b038a 0x2cfa01ac0190552 0x132402386250082) (w 0x101402b825a80a3 0x6401a824b0c5e 0xaac28d808a80a7 0x11cc157802900e6))) (q (q (w 0x173c18b80a70de2 0x120c23f80628053 0x22d419c85ed0026 0x196432d803b1242) (w 0x4c11481748027 0x20e201dc235046e 0xbc18480430062 0x5d41c588ab0022)) (q (w 0x212c14f8813107a 0x7fa018c0190a82 0x22d402985ed01da 0xd0c349869712d2) (w 0x10e424829f1026 0x3b401585630125 0xbc04287370f46 0x204c02182af058e)))) (q (q (q (w 0x212c4248991053e 0xc24001402b8032 0xd0c1a08755005e 0x20dc23c8001126e) (w 0x212414f88130056 0xda000c0191096 0x7241c480f1007a 0xb4001801704aa)) (q (w 0x1f3c3aa830900fa 0x20e400781230996 0xec00c811b0002 0x21244c8884b0a82) (w 0x20f43d0829f1026 0xb602385870a16 0xd0c000802f00ed 0x195c00886931072))) (q (q (w 0xc403c802d02e2 0x142c2c380470076 0xa7c40987a1107a 0x212c02888491322) (w 0x6c26485410206 0x17b400e81fe8003 0x1f441940119092 0xabc19c80730b22)) (q (w 0x25a4385871b0022 0x212c424899100a6 0x23da008c29f1026 0x7c03e84471066) (w 0x1cdc02e808d1646 0xa7c40980d708f2 0x6606780191096 0x1cc12a82d50e6d)))))) (q (q (q (q (q (w 0x1d54094807d01a6 0x20e401481230616 0xd4008801700aa 0x20f408d80190f9e) (w 0x33c42588490f42 0x1b8c14f8813008e 0x11c11a82370026 0x1e8441e850b0b0e)) (q (w 0x21244c8829f1026 0xd0a008c5411096 0x11cc3ee40138f5e 0x9401f802f029e) (w 0xa7c409802b00ee 0xa00bc84b1092 0xbc0128073009a 0x24dc0098755055e))) (q (q (w 0x204c00b883708f2 0x212c4248991053e 0x11cc01f80388007 0x1f403982af06c6) (w 0x132c3e787550612 0xc41c800f1206 0x150400080cf0022 0x264414f88130f42)) (q (w 0x40c42580511092 0x11c59f801b0992 0x11c18e81031076 0x2a000c0471576) (w 0x1244d2817900fe 0x18a40bc817b0492 0x132400089470122 0xc19b80448007)))) (q (q (q (w 0x63ba8001008e 0x1b1c32f800712b5 0x29a40de837908aa 0x11c27987750b26) (w 0x15ca001c7cf0002 0xf6c1b680090a5a 0x13cc045804b0a96 0x262c28032800f)) (q (w 0x13dc00280570045 0x2e00084f3083e 0xc45e8405000d 0x115c41284790007) (w 0x43ba80471032 0x1b1c22a40078f9e 0x11e4527810506f2 0x11c1bd80e30572))) (q (q (w 0x3e00084f30c4a 0x3c4918b330cf9 0x1dd402380e3000e 0x1324312800b0f9e) (w 0xc3ba40078082 0x25b2001c7cf0002 0x241928047000e 0x13a003c001008e)) (q (w 0x1c264831d0002 0x15430a400b808e 0x24842c2883b1096 0x16340de829d0cf6) (w 0x34125855f0a5a 0xf6c0a884370b92 0x6842338021043a 0x1404780cf14d2))))) (q (q (w 0x13cc0458047004e 0x8bc03440058002 0x212423c80150006 0x38c2c2883b0802) (w 0x12c02380050f9e 0x13cc00584c9000e 0xc94023896d0002 0x402380090eea)) (q (w 0x251c0c287d28007 0xe2b087750006 0x11c000805f0989 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h72 h79 h87 h95 h97 h103 h112 h123 h126
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u72 Z2056 72),Z3123⟩,⟨⟨Z318,Z4145,Z318,Z318⟩,(R u82 Z1319 82),Z2236,Z3579⟩,⟨Z594,(R Z1495 u95 95),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z783,Z1769,(R u63 (R u55 Z2823 55) 63),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,Z2103,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),Z4162,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1370,Z2308,Z3633⟩,⟨Z621,Z1521,(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R Z2910 u119 119),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4108 u103 103),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u72 Z1224 72),(R u98 Z2152 98),Z3355⟩,⟨(R Z483 u2 2),Z1407,Z2339,Z3718⟩,⟨(R Z666 u79 79),(R (R Z1630 u31 31) u64 64),Z2700,Z3934⟩,⟨Z934,(R (R Z1900 u97 97) u103 103),(R Z2960 u123 123),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1268,Z2205,Z3488⟩,⟨Z530,Z1437,Z2448,Z3764⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2776,Z3951⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R Z3012 u126 126),(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2070,(R u127 Z3164 127)⟩,⟨⟨(R u72 Z391 72),Z4149,(R u72 Z391 72),(R u72 Z391 72)⟩,(R u82 Z1328 82),Z2253,Z3594⟩,⟨Z605,Z1500,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z793,Z1792,(R u55 Z2860 55),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4079 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u55 Z1139 55),(R Z2114 u97 97),(R u127 Z3299 127)⟩,⟨⟨(R u1 Z423 1),(R Z4167 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1390 u95 95) u123 123),Z2317,Z3641⟩,⟨Z631,Z1532,Z2678,Z3918⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4112 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u72 Z1228 72),(R u98 Z2160 98),Z3432⟩,⟨Z498,Z1421,Z2344,Z3733⟩,⟨Z671,Z1648,(R Z2725 u61 61),Z3938⟩,⟨Z963,(R u34 Z1911 34),Z2965,(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,Z2214,Z3496⟩,⟨Z546,Z1446,(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z2795,Z3956⟩,⟨(R u82 Z1012 82),(R u55 Z1964 55),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4065,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),Z2086,Z3195⟩,⟨⟨(R u72 Z401 72),Z4153,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1337,Z2265,Z3613⟩,⟨Z613,Z1509,(R u55 Z2606 55),Z3861⟩,⟨(R u72 Z817 72),(R u34 Z1800 34),(R u55 Z2866 55),(R (R Z3980 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1150 u31 31),(R u34 Z2125 34),Z3321⟩,⟨(R u65 Z440 65),Z1395,Z2325,Z3670⟩,⟨Z643,(R Z1548 u126 126),Z2682,Z3923⟩,⟨(R u82 Z907 82),Z1852,Z2944,Z4006⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1251,(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨Z513,Z1426,Z2364,Z3741⟩,⟨Z695,(R Z1653 u95 95),Z2736,Z3942⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z2977,(R Z4024 u87 87)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4134 u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,Z1287,(R Z2222 u123 123),Z3546⟩,⟨Z558,(R (R Z1469 u31 31) u61 61),Z2511,Z3813⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R Z2805 u126 126),(R Z3960 u126 126)⟩,⟨Z1038,(R u55 Z1977 55),Z3109,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4070 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1115 82),Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u72 Z405 72),Z4158,(R u72 Z405 72),(R u72 Z405 72)⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3618⟩,⟨Z617,Z1515,Z2630,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R Z2906 u119 119),Z3984⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4104 u103 103),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1191,(R u34 Z2137 34),Z3333⟩,⟨(R u65 Z447 65),Z1401,Z2329,Z3697⟩,⟨Z653,Z1617,Z2693,Z3929⟩,⟨(R u82 Z914 82),Z1875,Z2956,Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4121,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1262,Z2198,Z3462⟩,⟨Z522,Z1430,(R (R Z2381 u112 112) u126 126),Z3759⟩,⟨Z714,(R Z1657 u95 95),(R Z2749 u119 119),Z3946⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2994,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z300,(R Z4139 u112 112),Z300,Z300⟩,(R u18 Z1297 18),Z2229,Z3572⟩,⟨Z565,Z1478,(R Z2539 u97 97),Z3830⟩,⟨Z777,Z1746,(R u63 (R u55 Z2815 55) 63),(R Z3965 u79 79)⟩,⟨Z1059,Z2016,(R Z3118 u123 123),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),(R u127 Z3161 127)⟩,⟨⟨Z320,Z4146,Z320,Z320⟩,(R u82 Z1322 82),Z2240,Z3589⟩,⟨Z596,(R Z1496 u95 95),(R u98 (R u82 Z2577 82) 98),Z3841⟩,⟨Z784,Z1780,(R u63 (R u55 Z2824 55) 63),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u55 Z1133 55),Z2106,(R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4163,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,Z2309,Z3635⟩,⟨Z622,Z1527,(R (R Z2646 u119 119) u123 123),Z3878⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2912,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z187,(R Z4109 u103 103),Z187,Z187⟩,(R u72 Z1225 72),(R u98 Z2154 98),Z3375⟩,⟨(R Z484 u2 2),Z1411,Z2341,Z3719⟩,⟨(R Z667 u79 79),(R (R Z1631 u31 31) u64 64),(R u55 Z2701 55),Z3935⟩,⟨Z951,(R (R Z1901 u97 97) u103 103),(R Z2961 u123 123),(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1273,Z2207,Z3489⟩,⟨Z531,Z1438,Z2450,Z3765⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2782,(R Z3952 u112 112)⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R Z3016 u126 126),(R (R Z4033 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z2076,(R u127 Z3165 127)⟩,⟨⟨(R u72 Z398 72),Z4150,(R u72 Z398 72),(R u72 Z398 72)⟩,(R u82 Z1329 82),Z2257,Z3595⟩,⟨Z607,Z1501,Z2594,Z3858⟩,⟨Z796,(R (R Z1794 u97 97) u103 103),(R u55 Z2862 55),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u55 Z1142 55),(R Z2115 u97 97),(R (R Z3316 u112 112) u126 126)⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),Z2319,Z3642⟩,⟨Z632,Z1534,Z2679,(R Z3919 u79 79)⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R (R Z2935 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4113 u103 103) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1235,(R u98 Z2163 98),Z3437⟩,⟨(R Z509 u66 66),Z1423,Z2345,Z3735⟩,⟨Z678,Z1649,Z2731,(R Z3939 u126 126)⟩,⟨(R Z964 u87 87),(R u34 Z1916 34),Z2966,(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4131,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1282,(R Z2217 u123 123),Z3521⟩,⟨Z547,Z1447,(R (R Z2459 u47 47) u64 64),Z3795⟩,⟨Z725,(R u98 Z1735 98),(R Z2800 u126 126),Z3957⟩,⟨Z1021,(R u55 Z1968 55),(R (R Z3093 u59 59) u64 64),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4067 u103 103),Z88,Z88⟩,(R u82 Z1109 82),Z2089,Z3196⟩,⟨⟨(R u72 Z402 72),Z4154,(R u72 Z402 72),(R u72 Z402 72)⟩,Z1341,Z2269,Z3614⟩,⟨Z614,Z1510,(R u55 Z2613 55),Z3863⟩,⟨(R u72 Z820 72),(R u34 Z1810 34),(R u55 Z2869 55),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u34 Z2128 34),Z3325⟩,⟨(R u65 Z441 65),Z1398,Z2326,Z3680⟩,⟨Z650,(R Z1551 u126 126),Z2690,Z3924⟩,⟨(R u82 Z909 82),Z1854,Z2945,Z4008⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4117,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1256,(R (R Z2193 u47 47) u59 59),Z3456⟩,⟨Z517,Z1427,(R (R Z2376 u112 112) u126 126),Z3745⟩,⟨Z702,(R Z1654 u95 95),Z2743,(R Z3943 u87 87)⟩,⟨(R u18 Z982 18),(R u34 Z1924 34),Z2978,(R (R Z4025 u87 87) u112 112)⟩⟩,⟨⟨⟨Z281,(R Z4135 u112 112),Z281,Z281⟩,Z1288,Z2223,Z3553⟩,⟨(R Z559 u79 79),(R (R Z1470 u31 31) u61 61),Z2525,Z3816⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1740 98),(R u63 (R u55 Z2808 55) 63),(R Z3962 u79 79)⟩,⟨Z1046,(R Z1980 u47 47),Z3111,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4071,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2096,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z618,Z1516,Z2636,Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R Z2907 u119 119),Z3986⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4105 u103 103) u112 112),(R u72 Z172 72),(R u72 Z172 72)⟩,(R Z1205 u8 8),(R u98 Z2145 98),Z3337⟩,⟨(R u65 Z449 65),Z1403,Z2331,Z3704⟩,⟨Z654,Z1618,Z2696,Z3930⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,Z2957,Z4012⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1264,Z2200,Z3463⟩,⟨Z524,Z1432,(R u127 Z2420 127),Z3760⟩,⟨Z716,Z1658,(R Z2750 u119 119),Z3947⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z2995,(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z314,(R (R Z4140 u112 112) u126 126),Z314,Z314⟩,(R u18 Z1299 18),Z2230,Z3574⟩,⟨Z571,Z1480,(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z778,Z1751,(R u63 (R u55 Z2817 55) 63),(R Z3966 u79 79)⟩,⟨Z1069,Z2019,(R Z3119 u123 123),(R Z4049 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),Z2064,(R u127 Z3162 127)⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4147,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,(R u82 Z1323 82),Z2242,Z3591⟩,⟨Z597,(R Z1497 u95 95),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z787,Z1781,(R u63 (R u55 Z2826 55) 63),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1135,Z2109,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z420 1),(R Z4164 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1381,Z2313,Z3637⟩,⟨Z628,Z1528,Z2647,Z3879⟩,⟨(R u18 Z894 18),(R u98 Z1836 98),Z2922,Z3995⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4110 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1226,(R u98 Z2157 98),Z3412⟩,⟨Z486,Z1412,Z2342,Z3722⟩,⟨(R Z668 u79 79),Z1644,(R u55 Z2704 55),Z3936⟩,⟨Z952,Z1905,(R Z2962 u123 123),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1274,Z2209,Z3491⟩,⟨Z541,Z1439,Z2453,Z3773⟩,⟨Z721,(R u34 Z1719 34),Z2783,Z3953⟩,⟨(R u82 Z1010 82),Z1955,(R Z3017 u126 126),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1095 18),Z2080,(R u127 Z3166 127)⟩,⟨⟨(R u72 Z399 72),(R Z4151 u126 126),(R u72 Z399 72),(R u72 Z399 72)⟩,(R u82 Z1332 82),Z2258,Z3596⟩,⟨Z611,Z1503,(R u55 Z2595 55),Z3859⟩,⟨(R u72 Z814 72),(R (R Z1795 u97 97) u103 103),(R u55 Z2863 55),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u55 Z1145 55),Z2117,Z3317⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2320,Z3651⟩,⟨Z633,Z1538,Z2680,Z3921⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),(R (R Z2938 u59 59) u61 61),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1242,Z2170,Z3439⟩,⟨(R Z510 u66 66),Z1424,Z2351,Z3737⟩,⟨Z681,Z1650,Z2732,(R Z3940 u79 79)⟩,⟨(R Z966 u87 87),(R u34 Z1917 34),Z2968,(R (R Z4022 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4132 u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1285,(R Z2219 u123 123),Z3524⟩,⟨Z548,Z1453,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z729,(R u98 Z1736 98),(R Z2801 u126 126),Z3958⟩,⟨Z1023,(R u55 Z1970 55),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4068,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1113 82),Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u72 Z403 72),Z4156,(R u72 Z403 72),(R u72 Z403 72)⟩,Z1344,(R Z2271 u112 112),Z3615⟩,⟨Z615,Z1512,Z2623,Z3864⟩,⟨Z830,(R u34 Z1811 34),Z2878,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4101 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,(R u34 Z2131 34),Z3327⟩,⟨(R u65 Z443 65),Z1399,Z2327,Z3683⟩,⟨Z651,(R Z1552 u126 126),Z2691,Z3925⟩,⟨(R u82 Z910 82),Z1866,Z2948,Z4009⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4119,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1259,(R (R Z2195 u47 47) u59 59),Z3458⟩,⟨Z518,Z1428,(R (R Z2378 u112 112) u126 126),Z3756⟩,⟨Z705,(R Z1655 u95 95),(R Z2747 u119 119),Z3944⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z2989,(R Z4026 u87 87)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4136 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u18 Z1290 18),Z2224,Z3559⟩,⟨(R Z560 u79 79),(R (R Z1471 u31 31) u61 61),(R Z2537 u97 97),Z3817⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1742 98),(R u63 (R u55 Z2811 55) 63),(R (R Z3963 u79 79) u87 87)⟩,⟨Z1057,Z2011,Z3112,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4073,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2097,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z619,Z1519,(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R Z2908 u119 119),Z3987⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4106 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,(R u72 Z1222 72),(R u98 Z2148 98),Z3339⟩,⟨(R u65 Z450 65),Z1404,Z2332,Z3706⟩,⟨Z663,(R (R Z1628 u31 31) u64 64),Z2697,(R Z3931 u112 112)⟩,⟨Z917,Z1888,Z2958,Z4013⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4123 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,Z2201,Z3465⟩,⟨Z525,Z1433,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3762⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),(R Z2752 u119 119),(R Z3949 u103 103)⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z3001,(R Z4030 u87 87)⟩⟩,⟨⟨⟨Z315,Z4142,Z315,Z315⟩,(R u18 Z1305 18),Z2233,Z3575⟩,⟨Z588,Z1490,(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z780,Z1753,(R u63 (R u55 Z2820 55) 63),(R (R Z3969 u79 79) u103 103)⟩,⟨(R Z1070 u87 87),Z2025,(R Z3120 u123 123),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2067,(R u127 Z3163 127)⟩,⟨⟨(R u72 Z380 72),Z4148,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u82 Z1325 82),Z2252,Z3593⟩,⟨Z599,(R Z1499 u95 95),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z790,Z1782,Z2859,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4078 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 Z1136 55),(R Z2112 u97 97),(R u127 Z3297 127)⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1389 u95 95) u123 123),Z2315,Z3639⟩,⟨Z630,Z1529,Z2670,Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z194,(R Z4111 u103 103),Z194,Z194⟩,(R u72 Z1227 72),(R u98 Z2158 98),Z3417⟩,⟨Z497,Z1413,Z2343,Z3724⟩,⟨(R Z670 u79 79),Z1645,(R u55 Z2716 55),Z3937⟩,⟨Z953,(R u34 Z1906 34),(R Z2964 u123 123),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1277,Z2211,Z3495⟩,⟨Z542,Z1440,(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨Z722,(R u34 Z1723 34),Z2789,Z3954⟩,⟨(R u82 Z1011 82),(R u55 Z1961 55),Z3071,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4064 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2083,(R Z3175 u126 126)⟩,⟨⟨(R u72 Z400 72),(R Z4152 u126 126),(R u72 Z400 72),(R u72 Z400 72)⟩,(R u82 Z1334 82),Z2259,Z3601⟩,⟨Z612,Z1504,(R u55 Z2600 55),Z3860⟩,⟨Z815,Z1799,(R u55 Z2865 55),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u55 Z1148 55),(R u34 Z2122 34),Z3318⟩,⟨(R u65 Z437 65),Z1394,Z2323,Z3661⟩,⟨Z634,Z1540,Z2681,(R Z3922 u87 87)⟩,⟨(R u82 Z906 82),Z1850,Z2943,Z4004⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4115 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,Z2185,Z3445⟩,⟨Z512,Z1425,Z2362,Z3739⟩,⟨Z694,Z1651,Z2733,Z3941⟩,⟨(R Z969 u87 87),(R u34 Z1918 34),Z2972,(R Z4023 u87 87)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4133 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,Z1286,(R Z2221 u123 123),Z3536⟩,⟨Z554,Z1464,Z2488,Z3801⟩,⟨Z735,(R u98 Z1737 98),(R Z2804 u126 126),Z3959⟩,⟨Z1025,(R u55 Z1974 55),(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4069,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),Z2093,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u72 Z404 72),(R Z4157 u126 126),(R u72 Z404 72),(R u72 Z404 72)⟩,(R (R Z1363 u31 31) u59 59),(R Z2275 u112 112),Z3616⟩,⟨Z616,Z1513,Z2624,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z2896,Z3983⟩⟩,⟨⟨⟨Z139,(R Z4103 u103 103),Z139,Z139⟩,Z1187,(R u34 Z2135 34),Z3328⟩,⟨(R u65 Z446 65),Z1400,Z2328,Z3684⟩,⟨Z652,Z1606,Z2692,(R Z3928 u103 103)⟩,⟨(R u82 Z912 82),Z1867,Z2955,Z4010⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4120,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1260,Z2197,Z3460⟩,⟨Z519,Z1429,(R (R Z2379 u112 112) u126 126),Z3758⟩,⟨Z711,(R Z1656 u95 95),(R Z2748 u119 119),Z3945⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z2991,(R Z4027 u87 87)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4137 u112 112),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u18 Z1293 18),Z2228,Z3560⟩,⟨(R Z564 u79 79),(R (R Z1473 u31 31) u61 61),(R Z2538 u97 97),Z3823⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2814 55) 63),(R Z3964 u79 79)⟩,⟨Z1058,Z2013,Z3114,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4074,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2102,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z414 1),(R Z4161 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1369,(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z620,Z1520,(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R Z2909 u119 119),Z3988⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4107 u103 103),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1223,(R u98 Z2151 98),Z3341⟩,⟨(R u65 Z452 65),Z1406,Z2333,Z3716⟩,⟨Z664,(R (R Z1629 u31 31) u64 64),Z2699,Z3933⟩,⟨Z922,Z1898,(R Z2959 u123 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4124 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1267,Z2203,Z3467⟩,⟨Z529,Z1436,Z2446,Z3763⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2753,Z3950⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z3007,(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z317,Z4144,Z317,Z317⟩,(R u82 Z1316 82),Z2235,Z3578⟩,⟨Z590,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z781,Z1755,(R u63 (R u55 Z2821 55) 63),(R Z3970 u79 79)⟩,⟨(R Z1072 u87 87),(R u72 Z2053 72),(R Z3122 u123 123),(R Z4053 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
