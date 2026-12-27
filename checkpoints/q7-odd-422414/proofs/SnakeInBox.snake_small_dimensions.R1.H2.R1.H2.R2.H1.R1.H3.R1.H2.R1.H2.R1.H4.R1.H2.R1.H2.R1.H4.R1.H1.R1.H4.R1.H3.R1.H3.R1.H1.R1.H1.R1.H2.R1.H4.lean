import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1112074 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 876619) (lf 3473761) (lf 141838208024582)) (node (lf 972878684850667656) (lf 108203214782563847118798886) (lf 126454307012636) (lf 972878684850667656)) (node (lf 91277957943850287122137102) (lf 111830139851395168316571698) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 33539064487979) (lf 1056889) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 2885804043) (lf 7583965201) (lf 3342701) (lf 2885804043)) (node (lf 1237135) (lf 131957033582792) (lf 105565599039546) (lf 1237135)) (node (lf 132503030849681) (lf 139104933028083) (lf 132503030849681) (lf 132503030849681)) (node (lf 35738222026781) (lf 3277079) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11745222795) (lf 8120901717) (lf 3375485) (lf 11745222795)) (node (lf 127005338427527) (lf 1639378441600868428) (lf 136355146301546) (lf 127005338427527)) (node (lf 1089973376620322962) (lf 136904835801273) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 4362592311) (lf 3424567) (lf 4362592311) (lf 4362592311))) (node (node (lf 86321931657363) (lf 761945) (lf 100065222246416) (lf 86321931657363)) (node (lf 129204361715851) (lf 909415) (lf 129204361715851) (lf 129204361715851)) (node (lf 1515577) (lf 114852675792889672658419772) (lf 1515577) (lf 1515577)) (node (lf 178126521466952) (lf 3293509) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 4764852231) (lf 14832738507) (lf 3162467) (lf 4764852231)) (node (lf 3959644179) (lf 127558852821158) (lf 138548935098396) (lf 3959644179)) (node (lf 96768768688294) (lf 134156727894194) (lf 96768768688294) (lf 96768768688294)) (node (lf 67624059232283) (lf 3187075) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 11476885643) (lf 1728595) (lf 3482023) (lf 11476885643)) (node (lf 532509) (lf 59930564976683) (lf 138550948364346) (lf 532509)) (node (lf 132504104607889) (lf 138554908754132) (lf 132504104607889) (lf 132504104607889)) (node (lf 68723839311925) (lf 3227941) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 936845489248256140) (lf 136903761928345) (lf 3506557) (lf 936845489248256140)) (node (lf 3825606697) (lf 139104127639757) (lf 138554572243056) (lf 3825606697)) (node (lf 65424767508531) (lf 136904768684216) (lf 65424767508531) (lf 65424767508531)) (node (lf 4228309039) (lf 3391803) (lf 4228309039) (lf 4228309039))) (node (node (lf 30238247673875) (lf 63229100089443) (lf 128652524994576) (lf 30238247673875)) (node (lf 1941675) (lf 111225898279995991999184976) (lf 1941675) (lf 1941675)) (node (lf 35737953558553) (lf 139104597278908) (lf 35737953558553) (lf 35737953558553)) (node (lf 13423403142) (lf 3359055) (lf 13423403142) (lf 13423403142)))) (node (node (node (lf 11208351879) (lf 5436432455) (lf 3424615) (lf 11208351879)) (node (lf 10537361547) (lf 66528037642343) (lf 1425454) (lf 10537361547)) (node (lf 1450033) (lf 2007157) (lf 1450033) (lf 1450033)) (node (lf 94905178124558541550600218) (lf 3326211) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 1171471) (lf 14564368595) (lf 3277173) (lf 1171471)) (node (lf 19596214312) (lf 109412288176132714901618730) (lf 1966192) (lf 19596214312)) (node (lf 63225878470707) (lf 8121147447) (lf 63225878470707) (lf 63225878470707)) (node (lf 139101174472891) (lf 3359023) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10403094675) (lf 1558312546783019034) (lf 3408255) (lf 10403094675)) (node (lf 32438747488267) (lf 16175177933) (lf 32438747488267) (lf 32438747488267)) (node (lf 93696104730989123407855638) (lf 8389615675) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 4362575921) (lf 3522875) (lf 4362575921) (lf 4362575921))) (node (node (lf 10268893319) (lf 133606435250403) (lf 102264782405656) (lf 10268893319)) (node (lf 1941693) (lf 132507057856721) (lf 1941693) (lf 1941693)) (node (lf 66524816023577) (lf 974959) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270279) (lf 3539279) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 13356032135) (lf 1504262754050555918) (lf 3391851) (lf 13356032135)) (node (lf 12550627467) (lf 136905372803303) (lf 128655075131446) (lf 12550627467)) (node (lf 11216124835161333628944) (lf 68727597867093) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 103366643761306) (lf 3514795) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 3154239495) (lf 14564368533) (lf 3424633) (lf 3154239495)) (node (lf 30239724199943) (lf 129207784521898) (lf 128658296356966) (lf 30239724199943)) (node (lf 133603213598867) (lf 2039929) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980123837) (lf 3522863) (lf 16980123837) (lf 16980123837))) (node (node (lf 12013756563) (lf 8389369885) (lf 3539327) (lf 12013756563)) (node (lf 15772016811) (lf 925807) (lf 15772016811) (lf 15772016811)) (node (lf 101167352135846) (lf 8255266875) (lf 101167352135846) (lf 101167352135846)) (node (lf 106115490054320) (lf 3408193) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12282159239) (lf 1892455) (lf 95667980976156) (lf 12282159239)) (node (lf 61026184060971) (lf 132506722107568) (lf 61026184060971) (lf 61026184060971)) (node (lf 136901614297241) (lf 8658067577) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638143177) (lf 3473755) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1204359) (lf 614411) (lf 3490145) (lf 1204359)) (node (lf 1269787) (lf 108203214782563847118569510) (lf 128653330300956) (lf 1269787)) (node (lf 91277957943849737030778894) (lf 134706483716275) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 33539064487963) (lf 1056881) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 5033287691) (lf 132505178579089) (lf 3285391) (lf 5033287691)) (node (lf 10335993998) (lf 136355080093896) (lf 1523770) (lf 10335993998)) (node (lf 12953460881) (lf 136905641320661) (lf 12953460881) (lf 12953460881)) (node (lf 68723839311931) (lf 3293463) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11745222791) (lf 8120901705) (lf 3391869) (lf 11745222791)) (node (lf 127005875298439) (lf 139104396091627) (lf 138554169589866) (lf 127005875298439)) (node (lf 4094107701) (lf 136905574121688) (lf 4094107701) (lf 4094107701)) (node (lf 4362592303) (lf 3522871) (lf 4362592303) (lf 4362592303))) (node (node (lf 117108525703317) (lf 761937) (lf 102264245534736) (lf 117108525703317)) (node (lf 129205167022219) (lf 7449927727) (lf 129205167022219) (lf 129205167022219)) (node (lf 35737953558581) (lf 114852675792889672658288700) (lf 35737953558581) (lf 35737953558581)) (node (lf 14228750536) (lf 3342661) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 4764917767) (lf 15906480331) (lf 3260771) (lf 4764917767)) (node (lf 3959644171) (lf 127558852591782) (lf 100067235512366) (lf 3959644171)) (node (lf 96768768688270) (lf 134156727763122) (lf 96768768688270) (lf 96768768688270)) (node (lf 32439015923739) (lf 3227907) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 13624369291) (lf 1522279351851835410) (lf 3539313) (lf 13624369291)) (node (lf 204817) (lf 109412288176133265261609034) (lf 1572928) (lf 204817)) (node (lf 1466419) (lf 138555110105300) (lf 1466419) (lf 1466419)) (node (lf 11658900736126696718364) (lf 3260709) (lf 11658900736126696718364) (lf 11658900736126696718364))) (node (node (lf 1812127763) (lf 1558312547454173258) (lf 3539325) (lf 1812127763)) (node (lf 7046832169) (lf 16980484331) (lf 138554706460786) (lf 7046832169)) (node (lf 65424767508519) (lf 8389615731) (lf 65424767508519) (lf 65424767508519)) (node (lf 1581121) (lf 3440955) (lf 1581121) (lf 1581121))) (node (node (lf 1252013892092182534) (lf 194620672491619) (lf 131951059927056) (lf 1252013892092182534)) (node (lf 1548465) (lf 111225898279995991999184944) (lf 1548465) (lf 1548465)) (node (lf 66524816023607) (lf 139104060407996) (lf 66524816023607) (lf 66524816023607)) (node (lf 1646665) (lf 3408207) (lf 1646665) (lf 1646665)))) (node (node (node (lf 13355835527) (lf 5436432399) (lf 3457383) (lf 13355835527)) (node (lf 12550643867) (lf 62129454243881) (lf 102266795671606) (lf 12550643867)) (node (lf 35737416622121) (lf 68727597867123) (lf 35737416622121) (lf 35737416622121)) (node (lf 94905178124557991190806554) (lf 3350935) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 25839664226315) (lf 14832804051) (lf 3342709) (lf 25839664226315)) (node (lf 1368103) (lf 129758144512202) (lf 1982578) (lf 1368103)) (node (lf 102816619585683) (lf 7986896999) (lf 102816619585683) (lf 102816619585683)) (node (lf 12685107357) (lf 3408175) (lf 12685107357) (lf 12685107357))) (node (node (lf 12013707411) (lf 1810525) (lf 3441023) (lf 12013707411)) (node (lf 58827831894059) (lf 16980484301) (lf 58827831894059) (lf 58827831894059)) (node (lf 93696104730989123407757334) (lf 1007731) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 4362543153) (lf 3277117) (lf 4362543153) (lf 4362543153))) (node (node (lf 12282175639) (lf 15705358563) (lf 1245208) (lf 12282175639)) (node (lf 1941645) (lf 132506990739664) (lf 1941645) (lf 1941645)) (node (lf 94300641436780481642561560) (lf 974911) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15638012103) (lf 3162451) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 84122371432583) (lf 1712209) (lf 3457387) (lf 84122371432583)) (node (lf 121506572230805) (lf 132506789404873) (lf 131953610063926) (lf 121506572230805)) (node (lf 12953460911) (lf 68727597867061) (lf 12953460911) (lf 12953460911)) (node (lf 102816283967642) (lf 3547567) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956875) (lf 16443482325) (lf 3449251) (lf 9731956875)) (node (lf 56628540203047) (lf 1941613) (lf 136354877866086) (lf 56628540203047)) (node (lf 102266796662930) (lf 113643749955258445950943288) (lf 102266796662930) (lf 102266796662930)) (node (lf 139101174472861) (lf 3244337) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14161240211) (lf 139103053717661) (lf 83572547584016) (lf 14161240211)) (node (lf 12550758539) (lf 7584210991) (lf 12550758539) (lf 12550758539)) (node (lf 101167352135830) (lf 1007675) (lf 101167352135830) (lf 101167352135830)) (node (lf 12953551032) (lf 3522881) (lf 12953551032) (lf 12953551032))) (node (node (lf 828746454143238280) (lf 57731273482279) (lf 100066027552796) (lf 828746454143238280)) (node (lf 25841409253391) (lf 1990771) (lf 25841409253391) (lf 25841409253391)) (node (lf 136902151184537) (lf 8658067569) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638012041) (lf 3490139) (lf 15638012041) (lf 15638012041))))) (node (node (node (node (lf 9799024774) (lf 13691871370) (lf 3514795) (lf 9799024774)) (node (lf 32437539397651) (lf 108203214782563297027211302) (lf 131951865233436) (lf 32437539397651)) (node (lf 97318524477583) (lf 134706483585203) (lf 97318524477583) (lf 97318524477583)) (node (lf 33539064422427) (lf 1056833) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 5033385995) (lf 132505178546321) (lf 3375473) (lf 5033385995)) (node (lf 237593) (lf 136355549880520) (lf 128655343566906) (lf 237593)) (node (lf 16174817457) (lf 138555110105330) (lf 16174817457) (lf 16174817457)) (node (lf 68723570860085) (lf 3244315) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 5435957263) (lf 8120901657) (lf 3416479) (lf 5435957263)) (node (lf 100067236438150) (lf 132507057873101) (lf 133057014022256) (lf 100067236438150)) (node (lf 7852236853) (lf 136905574121656) (lf 7852236853) (lf 7852236853)) (node (lf 4228341815) (lf 3277113) (lf 4228341815) (lf 4228341815))) (node (node (lf 116558702747794) (lf 1585337443753328720) (lf 1179664) (lf 116558702747794)) (node (lf 1450155) (lf 909359) (lf 1450155) (lf 1450155)) (node (lf 66524279136309) (lf 114852675792889672121417788) (lf 66524279136309) (lf 66524279136309)) (node (lf 1630279) (lf 3162439) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208302727) (lf 15906513101) (lf 3309923) (lf 11208302727)) (node (lf 10404224881745549475850) (lf 127008761233574) (lf 102266258800686) (lf 10404224881745549475850)) (node (lf 96768768655502) (lf 1099011914909499570) (lf 96768768655502) (lf 96768768655502)) (node (lf 94905178124558541550665770) (lf 3260675) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 13624500363) (lf 14228807826) (lf 3391859) (lf 13624500363)) (node (lf 532505) (lf 109412288176133265261609002) (lf 1884262) (lf 532505)) (node (lf 32439284441139) (lf 8121147507) (lf 32439284441139) (lf 32439284441139)) (node (lf 12953559227) (lf 3309861) (lf 12953559227) (lf 12953559227))) (node (node (lf 5570224147) (lf 1558312547454173210) (lf 3359103) (lf 5570224147)) (node (lf 7046897705) (lf 139104396091597) (lf 7046897705) (lf 7046897705)) (node (lf 65424633258023) (lf 8389615723) (lf 65424633258023) (lf 65424633258023)) (node (lf 35738222010417) (lf 3473723) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 10268893331) (lf 194621209362531) (lf 85772107743256) (lf 10268893331)) (node (lf 1941681) (lf 111225898279995991998988336) (lf 1941681) (lf 1941681)) (node (lf 66524279136297) (lf 1056831) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047159881) (lf 3457359) (lf 7047159881) (lf 7047159881)))) (node (node (node (lf 11208417415) (lf 1504262754050588742) (lf 3342697) (lf 11208417415)) (node (lf 102814874558603) (lf 66527500754985) (lf 1490998) (lf 102814874558603)) (node (lf 35737416622097) (lf 66528306159669) (lf 35737416622097) (lf 35737416622097)) (node (lf 103366643826858) (lf 3449251) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 3154255887) (lf 16443416787) (lf 3252619) (lf 3154255887)) (node (lf 30239724216359) (lf 129758144512170) (lf 2031736) (lf 30239724216359)) (node (lf 133603213631667) (lf 7986896951) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980091067) (lf 3457327) (lf 16980091067) (lf 16980091067))) (node (node (lf 12013723795) (lf 1024093) (lf 3473791) (lf 12013723795)) (node (lf 12550791339) (lf 7584211051) (lf 12550791339) (lf 12550791339)) (node (lf 93696104730988573316399126) (lf 8255332411) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 96718788228421268288241712) (lf 3350935) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 100615582834823) (lf 16242229475) (lf 131951596797976) (lf 100615582834823)) (node (lf 1433647) (lf 132506990739632) (lf 1433647) (lf 1433647)) (node (lf 106115288719513) (lf 909375) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564335817) (lf 3359067) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 110511187435657) (lf 925777) (lf 3506539) (lf 110511187435657)) (node (lf 990895282651873428) (lf 136904835915977) (lf 136351656640566) (lf 990895282651873428)) (node (lf 11879702673) (lf 13724936101522781667380) (lf 11879702673) (lf 11879702673)) (node (lf 1548349) (lf 3383707) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 14832803989) (lf 3506553) (lf 9731956871)) (node (lf 100617059360903) (lf 68727060930667) (lf 131957099724906) (lf 100617059360903)) (node (lf 133053122240658) (lf 113643749955258445950812216) (lf 133053122240658) (lf 133053122240658)) (node (lf 16980091037) (lf 3359031) (lf 16980091037) (lf 16980091037))) (node (node (lf 14161436819) (lf 139103053652125) (lf 85771570872336) (lf 14161436819)) (node (lf 15772115115) (lf 909419) (lf 15772115115) (lf 15772115115)) (node (lf 101167352037526) (lf 2072701) (lf 101167352037526) (lf 101167352037526)) (node (lf 12953551024) (lf 3547567) (lf 12953551024) (lf 12953551024))) (node (node (lf 972861642219094152) (lf 57731273252903) (lf 102265050841116) (lf 972861642219094152)) (node (lf 91277957943850287122169894) (lf 111830139851395719213367346) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 105565532897432) (lf 1056893) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663051) (lf 3318163) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1543626759) (lf 7315497035) (lf 3539297) (lf 1543626759)) (node (lf 3959660571) (lf 127558852821190) (lf 136349911810076) (lf 3959660571)) (node (lf 96218744414351) (lf 134156727894226) (lf 96218744414351) (lf 96218744414351)) (node (lf 67624059232299) (lf 3162371) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 13624270987) (lf 131955422757064) (lf 3457393) (lf 13624270987)) (node (lf 237585) (lf 1925227) (lf 131953878499386) (lf 237585)) (node (lf 16174686353) (lf 136355885498580) (lf 16174686353) (lf 16174686353)) (node (lf 68723570860061) (lf 3178789) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 792713258540826760) (lf 136903762026649) (lf 3473789) (lf 792713258540826760)) (node (lf 126455515504774) (lf 16175177963) (lf 136355548954736) (lf 126455515504774)) (node (lf 31339772796967) (lf 136905573990584) (lf 31339772796967) (lf 31339772796967)) (node (lf 4228341807) (lf 3359035) (lf 4228341807) (lf 4228341807))) (node (node (lf 1237015) (lf 1859683) (lf 126453501706256) (lf 1237015)) (node (lf 1548459) (lf 62129722695729) (lf 1548459) (lf 1548459)) (node (lf 35737953558569) (lf 139104597409980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1468229558448218118) (lf 3293511) (lf 1468229558448218118) (lf 1468229558448218118)))) (node (node (node (lf 10134610055) (lf 15906611405) (lf 3342691) (lf 10134610055)) (node (lf 10537361555) (lf 1908841) (lf 105564793733166) (lf 10537361555)) (node (lf 96218677297294) (lf 133605831098546) (lf 96218677297294) (lf 96218677297294)) (node (lf 94905178124558541550665754) (lf 3293443) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10537279629) (lf 7852433491) (lf 3424627) (lf 10537279629)) (node (lf 532497) (lf 109412288176133265261412394) (lf 1917034) (lf 532497)) (node (lf 32439284424723) (lf 8121147495) (lf 32439284424723) (lf 32439284424723)) (node (lf 106115557187741) (lf 3326245) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 5570256915) (lf 1558312547454107674) (lf 3383707) (lf 5570256915)) (node (lf 1400875) (lf 16980517101) (lf 1400875) (lf 1400875)) (node (lf 93696104730989123407855654) (lf 1024123) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 4362575929) (lf 3506491) (lf 4362575929) (lf 4362575929))) (node (node (lf 100615582834835) (lf 194621209395299) (lf 95667712540696) (lf 100615582834835)) (node (lf 1548429) (lf 111225898279995991730552880) (lf 1548429) (lf 1548429)) (node (lf 66524279136281) (lf 1007679) (lf 66524279136281) (lf 66524279136281)) (node (lf 14027399367) (lf 3490127) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355901063) (lf 1504262754050588686) (lf 3359083) (lf 13355901063)) (node (lf 12550627475) (lf 13282196222757367775272) (lf 126456051843126) (lf 12550627475)) (node (lf 62126769446959) (lf 68727329415221) (lf 62126769446959) (lf 62126769446959)) (node (lf 103366643826842) (lf 3482023) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 3154239499) (lf 16443449557) (lf 3375481) (lf 3154239499)) (node (lf 56628540153895) (lf 129758144315562) (lf 2064508) (lf 56628540153895)) (node (lf 133602945163411) (lf 7986798647) (lf 133602945163411) (lf 133602945163411)) (node (lf 12953559197) (lf 3506479) (lf 12953559197) (lf 12953559197))) (node (node (lf 14161207443) (lf 761885) (lf 3506559) (lf 14161207443)) (node (lf 11745452171) (lf 7584211047) (lf 11745452171) (lf 11745452171)) (node (lf 101717107957927) (lf 1007723) (lf 101717107957927) (lf 101717107957927)) (node (lf 106115557171377) (lf 3375425) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 12282159251) (lf 16242262243) (lf 136349643374616) (lf 12282159251)) (node (lf 26941189349415) (lf 132506990543024) (lf 26941189349415) (lf 26941189349415)) (node (lf 136902151184567) (lf 14093889000144529899582) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638077641) (lf 3391835) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1812062219) (lf 663569) (lf 3539307) (lf 1812062219)) (node (lf 1269903) (lf 136905372803273) (lf 138550679928886) (lf 1269903)) (node (lf 106114751783057) (lf 13724936103172250435636) (lf 106114751783057) (lf 106114751783057)) (node (lf 35738222026805) (lf 3162391) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 11745239183) (lf 1777753) (lf 3187075) (lf 11745239183)) (node (lf 127005875364007) (lf 68726792478797) (lf 133056611369066) (lf 127005875364007)) (node (lf 133053390676114) (lf 113643749955258445145505848) (lf 133053390676114) (lf 133053390676114)) (node (lf 4362592315) (lf 3408183) (lf 4362592315) (lf 4362592315))) (node (node (lf 7748434236364146507923) (lf 121510263619740) (lf 95667175669776) (lf 7748434236364146507923)) (node (lf 102816082649227) (lf 7449960495) (lf 102816082649227) (lf 102816082649227)) (node (lf 100617260679318) (lf 114852675792889672658419804) (lf 100617260679318) (lf 100617260679318)) (node (lf 12953518256) (lf 3178821) (lf 12953518256) (lf 12953518256))) (node (node (lf 972878684850667668) (lf 108203214782563847118798918) (lf 1277980) (lf 972878684850667668)) (node (lf 91277957943850287122169870) (lf 111830139851395719213236274) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531963) (lf 8658067521) (lf 1531963) (lf 1531963)) (node (lf 630859) (lf 3375457) (lf 630859) (lf 630859))))))
set_option maxRecDepth 65536 in
private def p1112074 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133610e82d90429 0x10e21edc39b07b5 0x9c414344398876 0xec622783b0899f) (w 0x13460e181c10915 0xe761ce844d06ed 0x1132269c44f07fd 0x113c1e344d5889e)) (q (w 0x104e1cb8412878f 0x11ca26ac4d5086d 0x115c1bb44d7815a 0x123e0e3848e88af) (w 0x136625a832f0959 0x136e25a83310929 0xcbe1978331092d 0xcbc24e83370975))) (q (q (w 0x125e06980fe865f 0x12760e181bf0919 0x75226ec16b029d 0x9c15b44df8346) (w 0x10400240278216 0x100a271c48b09c3 0x10a41f64403880a 0xfbe20283ee87db)) (q (w 0xe541e043b7876e 0xf0622783f4872b 0xf3a1fac34f0951 0x11141e443998732) (w 0xe661cc83fa8953 0x76c272c0eb03bd 0x114e229837689cf 0xdac274c0ed03b9)))) (q (q (q (w 0xe5c1da44eb8372 0xef622783bc876b 0x7721dcc39b0771 0x12d2276c1b90236) (w 0x13be255849502d6 0x124a278c4450885 0x46c24644f3835a 0xd8a27ac4930392)) (q (w 0xe4c1d744f78696 0xc841a343938162 0x65c0148194875f 0xefe25483be8053) (w 0xad227cc3210611 0x113c1f444fb84e2 0xfde22283f687d3 0x13f625882990959))) (q (q (w 0x6e427fc12503b9 0x140e0ba84e68a03 0x12961ab835b0949 0x14411e809b00c9) (w 0x26e17084ac80a3 0xa8a06fc0df0215 0x8f617b82f503ee 0x131a282c3330965)) (q (w 0x56a263c3830702 0xbe2037c06f0266 0x109a0fac1f503f2 0x113c20b4397872e) (w 0x69c0698190882f 0x10be21d842e884f 0x1192227c0a908fd 0x29423f4507815e))))) (q (q (q (q (w 0x142e21f83868a13 0x14360588001074e 0xcf2287c28f0675 0x11142164511848a) (w 0xe241c38000885b 0xe262848472870f 0x552284c31106c1 0xeca289c18d077e)) (q (w 0xf421d9c3c9088a 0x5bc288439b8736 0xf2615d82b482df 0x3fa1e8c2c30569) (w 0xefc0c645118062 0x1456214841a877f 0x3ae07380eb0215 0x106228bc131031d))) (q (q (w 0xaec1b54419888a 0x146e1cd818c8a33 0x119228ec29b05e5 0x8ec1b5451f8156) (w 0xfce21f83f28a43 0xbb2291c2bd06c9 0x10ec2084525857a 0x10ee095815e8823)) (q (w 0xf7a293c0c702bd 0xf7e0f080010a16 0x142e096812f0a19 0x662294c13502bd) (w 0x21c23f452b835a 0x14be057845e8a5b 0xcf20b7c33102dd 0xc4c19ec37709aa)))) (q (q (q (w 0xfdc22844d5865a 0x954298c3770496 0x80c1ef453386fa 0xaf415541ff83fe) (w 0xbe2101c34d05aa 0x10a41fc42ab8532 0x804158824b0836 0xbd416881e2857b)) (q (w 0x95412743df83ea 0x7441b243f9869e 0xee01d80a28837 0xdda214c1bb03b5) (w 0x3a415c453588a2 0x6be0d781da8a6f 0xddc221844508a1 0x7821afc35f0887))) (q (q (w 0x134c13243e387c6 0xe6c22c4445889a 0x11461bb8193089b 0x11641e1c3dd0785) (w 0xbb21eec37702a2 0x640f444d3843a 0xd0a29cc2870512 0x294237453b8532)) (q (w 0x14f6188836288df 0xbda0f0c3e103c1 0x11141bb43e18446 0xfee20283fa888b) (w 0x1232202c44d06ed 0xb4102444d838a 0x63a016c2b50566 0x94c1324405880a)))))) (q (q (q (q (q (w 0xbce14c82f2891b 0x14fe0ad801502b1 0x13ca032c05300c9 0xe040b744f382ea) (w 0x137e0df84de82df 0x13d226ec1c109b9 0xd4421344f582ea 0x14ce1a78532884f)) (q (w 0x21c7c38f0001 0xe2c00043918722 0x61c680008717 0x2c21c6c3a70161) (w 0xeac05843a78752 0x2c61d680b08753 0xdda1d5c45906ed 0x10fc204437788aa))) (q (q (w 0xf9621f83e4875b 0xe2a1cfc43f073d 0x10d41d3438b886a 0x1026211840a874f) (w 0xea2000c4230001 0xff41d143a98846 0xf9e1fe83e68747 0x7821c7c3fd071d)) (q (w 0xf541c841e187fa 0xf561bf84de8723 0x109a1fec33109b9 0xfdc1f5440b838e) (w 0xc02b852687d7 0x66c07381968847 0x10d61ce83d6884f 0x8d61848235061d)))) (q (q (q (w 0x772191c3230a75 0x174116443f836e 0x1166114830a88ab 0x1de09b807702b5) (w 0xd8a26ec4f106c5 0x5840ed44df8882 0x18e031809c8a4f 0x76a2a0c16103b1)) (q (w 0x6b40ee4543833a 0x108a2a3c1250a8b 0x4440ee442380ba 0x152e0de836a8a93) (w 0x14c616e82010a61 0x13340f3c00903cd 0x153610e82d9042e 0x111616c821d0889))) (q (q (w 0x153e12d825d03c5 0x33c27d455186d6 0x15560dd81dc8aa7 0xbd22abc12903b9) (w 0x8522acc2f703ee 0x15620f3c21703ce 0x9c41594215824e 0x10561c984148ab7)) (q (w 0x7ce14681f30511 0x9c42ad82090059 0x15760da836a8413 0x25607180950331) (w 0x12071c2e70675 0x3740cc403d807a 0xe722b0c1ad0abf 0x4d40ac456386aa))))) (q (q (q (q (w 0xace29b82b28acb 0x31229bc1d3029d 0x6614482870032 0xd1a2b3c13f02bd) (w 0xa7c0f14569847e 0xa1c0f88538853f 0x92412381e283e3 0x1576165855c850f)) (q (w 0x6540cc80590279 0x152e165854a8ad7 0x19c2b6c0830145 0x15c60bb81de8adf) (w 0xd9a2b9c02f008d 0x11541844575859e 0x12c1c74455860e 0x9bc1d6838c8aef))) (q (q (w 0x15ee16682868af3 0x13da2bec2cb06cd 0x2dc140457f8626 0xa3c14540b7852a) (w 0x160e09181dc8b03 0x53a2c2c3fb049d 0xe640c8458782c2 0xca611b83288733)) (q (w 0x122c4c1f90549 0x122c5c01500ae 0x10d41ea458d802a 0x163e067810a886b) (w 0x148a292c2d50a49 0x44c1c6434d869a 0x164608980b08a47 0x1182199c3330ac5)))) (q (q (q (w 0x4140624563815e 0x48408541058022 0x165605384608b27 0xae415a820b0409) (w 0x1666091843e8b2f 0x102a09cc139032d 0x6740c84087810e 0x166e09882fc8817)) (q (w 0xc3a2cec0550009 0x2fc0ae459f8276 0x102e20581dc8b43 0x1fa2d1c0d301f9) (w 0x99c158407f80c2 0xece1d9818c8b4b 0x3f22d3c20f04bd 0x4c40a745a98772))) (q (q (w 0xf5c1de814e8b57 0x16b614782ea877b 0x1672288c0cf0a21 0x1e60ae815900f2) (w 0x71409681a50319 0xb2c0da836682b3 0xc24183805d0276 0x82c15c459d8642)) (q (w 0x7e4150420b856a 0x16be16382b48543 0xae40cc802b0409 0x37410582b501e2) (w 0xc1c184805d0276 0x82e10e82e88057 0x68c174c51b0755 0x724226451b86a2))))))) (q (q (q (q (q (q (w 0x13cc0e3848a889b 0x85a226c175089a 0xdd41b7824f07d6 0x151422681dc86df) (w 0x42c01f859486eb 0x7740db847b01ce 0x128a1bac17506ea 0xdd62a28375038a)) (q (w 0x7140e3811b0915 0x46c1ba43eb82ea 0x24c0538478889b 0x394091845f0332) (w 0x9641b5849e88bf 0xadc24c425984a6 0xd41b781fd0402 0x11ec12c82210392))) (q (q (w 0x11840cc80830126 0x3b42a381230936 0x113422f81c901ca 0xdd40eb83eb09ea) (w 0x2640cc41c982ea 0x8ec193422181b6 0xdbe1b5825986ce 0xcae18482350655)) (q (w 0x121bac1c90955 0x123c25043eb8132 0x117e0f981e8889b 0x6d416582590ab9) (w 0xc9e290832684b3 0xdd40df81330945 0x109c24e413382be 0x57e099815706ea)))) (q (q (q (w 0x66c083c1070145 0x66c0df84a28337 0xdd4099815702be 0x35407581988267) (w 0x10e02184e082af 0xf20afc1330146 0x70c297803b8076 0x28c0af813306ea)) (q (w 0x55c01f8562807b 0x6fc0e0849309a2 0x55a01ec03d06ea 0x1b4268849309c6) (w 0x6fc01e807300e2 0xf61ba81c10386 0x124c04980a908f5 0xdd40e0803d037e))) (q (q (w 0x57e19383248267 0x66e12a82570911 0x4ce09980bd021d 0x25c0e0c0af08c5) (w 0x6fc0e04325837e 0x42c08e832507d6 0x4ce01e83750266 0x4ce099809f0079)) (q (w 0x70604980a908f1 0xdd40e18133093a 0x70c0e04133807a 0xdd401e813301aa) (w 0xf61ba81bf0946 0x113206ac46f08f1 0xb0c17a4133893a 0xc96207826c8383))))) (q (q (q (q (w 0x116a193c32106cd 0x46c0ef4375814e 0x6b40ed41c98392 0x25c03680a287d7) (w 0x11361888458884f 0x89a1dec3bd03a9 0x7de10681f705e2 0xd1a113c0d90b5d)) (q (w 0xbba150c3450542 0xa6417a42f185b6 0x116e100824e88b3 0x1622230c22503c5) (w 0x34c15643418682 0x11e61a8837688df 0x11ee162829b03c5 0x139a0e2c1c50929))) (q (q (w 0x914239448982ee 0x7142448245896a 0x4fa244c1bf0956 0x762182c30500ba) (w 0x139c09941d98372 0x7242554133807a 0x12240df817f0266 0x9e07080268267)) (q (w 0x6ba06fc04101bd 0x73c26e40e182f6 0xd3c12a8535067a 0x94c28c82ec835f) (w 0x8741ce8445084a 0x95e12b824e8393 0x149219ec2df092d 0xd440ac448986f6)))) (q (q (q (w 0x122e1bc857e82b3 0x2da1a6c37b0699 0xd6423740b78662 0x11be1bc84d48663) (w 0x14c2222c3830889 0xe0c105448f86ae 0x124e0df851a8417 0x11ba198c2df0661)) (q (w 0xb7415e446f8696 0x82e16d820a857b 0x722249c37f0925 0x103c13741c98706) (w 0x6fe0df84aa892f 0x119e23380a70901 0x77c0e3803d01a9 0x2fc2b882a281ab))) (q (q (w 0x3c408482f50ab2 0x6fc0e282a381ce 0x352240c1bf03ba 0x35624081bf087e) (w 0x12060e28571037d 0x126614481f30549 0x42407381dd037d 0x126e0ef81be8213)) (q (w 0x9940dc81b70335 0xa4419f843d0806 0xdb60ee837306da 0x3ac0db803f08cd) (w 0x71408480bf037e 0x6dc05284868213 0x4cc084836d08ee 0x126c01e81610902)))))) (q (q (q (q (q (w 0x35425881bf03ba 0x4ce05283748213 0xfc02480ef03b9 0x87410d821f08d6) (w 0x124406a81bf0212 0x71c24840d5838e 0x42620a829681df 0x1e40e2c0bd0009)) (q (w 0x35408d80ee80f3 0x3be22f828c81ab 0x12da06ac0d5037d 0xac20dfc4b30626) (w 0xb3c1b541c78402 0xdb6148833a852f 0x56a1b9c1350329 0xdd609a8565002a))) (q (q (w 0x96606e837304b1 0x3e008800f02b9 0xad2008c1350651 0x110c245432981da) (w 0xd8a1a5c3790696 0x11041268379889a 0xd3c22b839d07f6 0x1056196834a849b)) (q (w 0x10f61a7839d09bd 0x62221c13102a1 0xc841a2444d8532 0x119e1ac819088bf) (w 0xd9a23bc1b10329 0x3542d544818362 0x3fc1db8216890f 0x122e2d483aa876f)))) (q (q (q (w 0x11e606a837b08f1 0x40407e80210a19 0xe542a0814e8043 0x61e0ce818708a6) (w 0xdca202c0d50809 0x4bc0aa449b81ba 0x121a24ec0d50096 0x10dc1e1833b04f6)) (q (w 0x9ee06a839d0756 0x15a219ac3350965 0xdfc21a449f8622 0x128601f8592886b) (w 0xe661ad8399049d 0x134607980ed0091 0x86c022804908c9 0xc4c18d8578808b))) (q (q (w 0x14d4278826106c6 0x6a60d483928093 0x11040d182630699 0xd8a130c4250912) (w 0xecc07e426384aa 0x30c03a815c8627 0x5b40b283928767 0x116018804489ab)) (q (w 0xd4425981bf0b35 0x9c425644dd896e 0x12ca26fc337066a 0x12d426c832d04e2) (w 0x138e15d855289c3 0xd1206cc0d909f5 0x3a422c44f38532 0x4441ea44f58962))))) (q (q (q (q (w 0x112c0f783db05f2 0x78c23d8361099e 0xb1418482350622 0xd4427d82710576) (w 0x12c408381a306fe 0xc02b82d901de 0x8d4187822d00b6 0xd22001c09b04e2)) (q (w 0x9c402dc4fd03e2 0x13bc04d82e105b2 0xe255800302c2 0x2cc1e58395090d) (w 0x484067810d031a 0x12c423284a1007e 0xd4406a82d9015e 0x12cc09883710346))) (q (q (w 0xa1c1628458820f 0x13f423283490242 0x11cc16c80af0962 0x41c0b084ef02d2) (w 0x12bc001809b04f2 0xe16e84ab092a 0x43405180270b15 0xc24185803f04e6)) (q (w 0x20c18882bb08ca 0x9341b18365015e 0x10d4220811104aa 0xdfc1a880d5073a) (w 0x128c00184ab0346 0x41e24a84ad066e 0x14cc132821104fd 0x99c114823f051e)))) (q (q (q (w 0xc241858347068a 0x104c12a83630622 0xe741bb83ff0882 0xcdc083816109de) (w 0xd4424a80d5095a 0xc25581a306fe 0x23c05141078946 0x8d4116406d80da)) (q (w 0x11041bc408f861e 0x7be12a839d0a66 0x80c06785930961 0x13d408542038562) (w 0x11041ea834d0222 0x80c20f841707b6 0x12bc10081ef09b6 0x1b4047826704e2))) (q (q (w 0x11cc232847f007e 0x35405680af0152 0x9540d1837f06a2 0x12c406784a08423) (w 0x105c1cd8261031a 0x7bc1018149083e 0x99c13884af0402 0x11fc01f806d011e)) (q (w 0x2bc05481d308ca 0x41c108816908e6 0xdfc1a8849501aa 0x128c00184ab0346) (w 0x19c0598154820f 0x119401f80a3021e 0xf0c04180cf015e 0x4c41d584050926)))))))) (q (q (q (q (q (q (q (w 0xc08384b3066a 0xdfc1a8849501aa 0xe25184ab0346 0x772083c4db0755) (w 0x46c21f40eb81d6 0x33c0598512821f 0x80e06a810b021a 0xa108c10f08fd)) (q (w 0x29c232411b8236 0x3ac23f803f04c3 0xe001811b087e 0x3ae143832303c5) (w 0x46e1558223044a 0x119401f806d0275 0x2b4057847f08e6 0x9fe00184ab0152))) (q (q (w 0xfc23280a70421 0x4ec02a80590146 0x153a001c00304fe 0x846167836b0ab2) (w 0x12bc25682cb01b1 0x84425882d505ae 0x9fe188850e81b3 0x136c19b811b0959)) (q (w 0x6241ee411b892a 0xcea0c4c0d50306 0x8bc18f42ab8196 0x164029809c845f) (w 0x167a02cc14100a7 0xda4181830500a6 0x6f406c405380b2 0x27608e846480b3)))) (q (q (q (w 0x36619081bd06d1 0x12dc06a8059020e 0x125409884b30006 0x36426d41078946) (w 0x2720a0c003096e 0x19c051409d815e 0x6442b7815285ab 0x5041e1839b09de)) (q (w 0xd6c06a810701b2 0x434059810b019e 0x2740578465007e 0xc25b84ab070a) (w 0x14d206cc4a3092a 0x3640c684a90282 0xd6c06a810b019e 0x1640578465007e))) (q (q (w 0x128c2558385013a 0x26a02cc003096e 0x24429a80050182 0x19c0c680a30952) (w 0x42c0868203019e 0x135c1ad80d500da 0x16425983350262 0x2bc232803f013a)) (q (w 0x12ac1c284950946 0x306045845080b3 0x12dc1b580e90215 0x119401f809d0006) (w 0x12ac02c819d015e 0x3541aa851680b3 0x41e05484aa81b3 0xda202cc05908fe))))) (q (q (q (q (w 0x742b941418642 0x2b42328473007e 0x274227854f015e 0xc25b84ab00b2) (w 0xe00184b709da 0x12bc25982cb064d 0x63200ec35906aa 0x53607e8059829a)) (q (w 0x13cc1a4823707bd 0x80e25684b109fa 0x14220a6c0d50299 0x8de27d802b0576) (w 0x9ba16bc2e50921 0x2c081828501a6 0xeb41cf806b000e 0x121c096812f0a46))) (q (q (w 0x35405d814f02a6 0xbdc111802c85c3 0x9c412a83650576 0x1374024846e805b) (w 0x68c153802d0966 0x114c217839d0882 0xd4421a811106fe 0xb625684b701aa)) (q (w 0x148c1d6826d038d 0x34c24981590262 0x10641cd802d095e 0x45423281130a6a) (w 0x114c20880ad05c2 0xdfc1d583b90786 0xd4421a81170962 0x13bc16b84b701aa)))) (q (q (q (w 0x124425584b509b6 0xb625184950006 0xe1c09780890809 0x58c0688039071a) (w 0x10d407e810102ce 0xeac1dc80bb0346 0x3541bf8351066e 0x1240e982e08093)) (q (w 0xeac1e183b9015a 0xd4419b84530822 0x12625680d506fe 0xf0c097849d0809) (w 0xbca0e3c0d50756 0xd2414382c50446 0xbce13c84b109fa 0xd2411f825504c9))) (q (q (w 0xbcc10e82ef051e 0x115c201843502c2 0xd4406a839d084a 0xb1c22c430586fe) (w 0xc1408881170962 0x2bc23280ad08e6 0x3f2182c4b70092 0xeac1dc8435028e)) (q (w 0x124c06a837f06a2 0x9b415d8330863f 0x148c25883ad08b2 0x4c418f8111022e) (w 0x12bc069849302b2 0x14d41cd8419060a 0xdfc1a880d50756 0xc1625b804904f2)))))) (q (q (q (q (q (w 0x13c40a684e306c1 0xf5c1ec83b1078e 0xc7e0d1837f06a2 0xbbc13281ed0211) (w 0x111c22483970806 0x68c1bf835106c6 0x1194179821d04aa 0x5840b3816308e6)) (q (w 0xc7c1ea80ad015e 0xcd402482790672 0x45c27e80188213 0x137c01583110212) (w 0xc1419a804904f2 0x125424884b705ae 0xec41e3814c8213 0x5240a58312829b))) (q (q (w 0x3540a683d707aa 0x5f20f6c1a306a2 0xbe4106822501d6 0x12c427e846508b2) (w 0x44408b81150406 0x42425780d303da 0x12413c8305066a 0x1254251802d05ae)) (q (w 0x12ac25b80030922 0x1261388236805b 0x3ae06a83bf029d 0x4260b680b5029d) (w 0x2d4286416d871a 0x149c243417d8172 0x80e137828083db 0x34405c80b50a15)))) (q (q (q (w 0x4c00b80a2841b 0x9c40f9828d03d2 0x22428640138106 0x2e405a840b0116) (w 0x35407f81030222 0x5e0ac82e506a2 0x84c0ff824304c9 0xd8c095831903de)) (q (w 0x12a422b8403031a 0xdf41a8853509e2 0x5b20f4c25501aa 0x2241c381e90306) (w 0xeac1e1801f0072 0xb9429a84a902b2 0x5b606a837d06a2 0x2d41fc80230a15))) (q (q (w 0x77408880fd0172 0x5b40c98191033a 0x12a422b83fb002e 0xb941d583b90a6a) (w 0x5e06a837d06a2 0x7f41f9822b0495 0xc6418d82b7071a 0x2241b283630576)) (q (w 0x62c0c2810904aa 0x13c422b83fb05f6 0xb941d583c30a6a 0x33c06a837d06a2) (w 0x9320b6c0d3095e 0x1014095837d04aa 0xdf41a882e503d3 0x9c419441ff81aa))))) (q (q (q (q (w 0x44408080bb095a 0x12540ff819d03ba 0xb417283ab0772 0x35425b837d06a2) (w 0x128c06984af019e 0x7a2109c0030922 0x7a61be835101aa 0x604115c58703b5)) (q (w 0x3ec0f48237833a 0xf0c00b816d0426 0x125406a82e50756 0x128c1a880030922) (w 0x12d425b837d005a 0x2e4035401789b6 0x5841cf80fd07ba 0x7740ed838d0222))) (q (q (w 0x12a40ac818d033a 0xd441d583b90a6a 0x95420a416d81aa 0x424027816d030a) (w 0xdf41a883ab0786 0x9aa0b6c0d50262 0xe340b083ad04f6 0x34c0ce81a503b6)) (q (w 0x5bc0b6845101b2 0x10dc26e82ff0212 0xe74254842d0786 0x4c417285350756) (w 0x136c00b84b3037e 0x124424a80d5096a 0xb425183510006 0x142a00bc4b706fa)))) (q (q (q (w 0x40c07e80cb0012 0x99c05d8281050a 0xaec2ad802b095a 0xd8c1b281fd0622) (w 0x125412a808b03de 0x10441d583b909e2 0x12a40c6812b08a6 0x3541be83510a6a)) (q (w 0x49421f416d85ca 0x9541a684b1034b 0x5b425781e98a5a 0xd44172853509e2) (w 0x14320b6c0d506fa 0x2e405a801f0096 0x58407e80ff07ba 0x60c0ee81db0222))) (q (q (w 0x12540ac816d033a 0xeac1dc85350952 0x3541be835105ca 0x40401880a2803f) (w 0x10fc0aa811100ce 0x124256852d0176 0x34c0c2818b095e 0x1254041801f019e)) (q (w 0xf0c1dc853509e2 0xdf41a882e50756 0xcc232401f81aa 0x2e405a81230a16) (w 0x10fc08880fd01fe 0x11440c881a708fe 0xeac1dc85350952 0x7fa0acc0d506a2))))))) (q (q (q (q (q (q (w 0x56410980fb046e 0x3541d583c3003e 0xdf42518351092a 0x124401682e5096e) (w 0x414051401f8006 0x14b402b80fb887e 0x137c1878235045a 0x125419b84ad0026)) (q (w 0x4440a640578106 0x14b40f4843f0882 0x125417284af06a2 0x14b402a80fa820b) (w 0x128c00980570276 0x125419b84ad005a 0x48c28f40558106 0x7740ed817b08e6))) (q (q (w 0x34c0828057833a 0x12442518055095e 0x5c25b802d0006 0xc441314055803e) (w 0x12541be84df0056 0x12c409284588057 0x12b41b2834d0576 0x110401584af04aa)) (q (w 0xd4406a8191078e 0xae24a833706fa 0x11040fe83c107f1 0x12bc26f80490572) (w 0x124401580cf01a6 0xcdc256837d06a2 0x7c02a8057092a 0xb425b80030946)))) (q (q (q (w 0x34c174401f802e 0xb52015c0d505be 0x5f408081550062 0x13c41e184f7062e) (w 0x11e429a83ab076a 0x4440d284b105b6 0x9540458089087e 0xdf41a880d50a5a)) (q (w 0xcd425980830262 0x12417284048093 0x4c419a837d06a2 0x5c00f80570966) (w 0xc24884950946 0x2da00bc02d096e 0x4bc2858391092e 0x2b417081d4803f))) (q (q (w 0xee41e18411005b 0x3541d5845307b6 0x1261718337070a 0x12202ac0ad05c1) (w 0x125425584ef06b6 0xe1406a802c8093 0xaa016c2e3066e 0x167427c84af0256)) (q (w 0xa3c140826700af 0x104405d8321068a 0x125419b82e308a6 0x70425840b781aa) (w 0x44408b828f01f7 0x1c00581010506 0x12bc06880b1071e 0x4c4015818d02aa))))) (q (q (q (q (w 0x59c0b180b70966 0xf0c208802d02c2 0x71c25483db0772 0x35429a83ab08a6) (w 0x2ec1718337070a 0x12ac024835b092a 0x128c0018491002e 0x12600182d6805b)) (q (w 0x34c25782c309f5 0x1ac0038103019e 0x4b425880b10746 0xff40a981170226) (w 0xee41e180ad03aa 0x1241d581c707b6 0x124424a84a301aa 0x4161c280170006))) (q (q (w 0x3ac1e180f90755 0x12cc0988487077a 0x125425180d5020a 0x3ae1c280030922) (w 0x3e60c8808b0a15 0xf6c0ea80f7031a 0x12429a83ab0952 0x2e41c284a301aa)) (q (w 0xc2488495016a 0x56607b81d4820b 0xd6c256810501d5 0xb425a84db09de) (w 0x12c2075c4a30956 0xaec088811708b2 0x12bc06982ad01fa 0x5b606a826704e2)))) (q (q (q (w 0xeac20c83b900ae 0x75202bc0d50a6a 0x53606a814d07ae 0x7d411882cd03c5) (w 0x45c258853b08b2 0x12bc069814d0222 0x52427c830b09be 0x16720a4c3210256)) (q (w 0x14ea0bec49509be 0x45c25884fd03e2 0xed428a80fd02da 0x12bc069818d079a) (w 0x35402b814902fa 0x15e19084ad092a 0xa1c25782c909f5 0xebc239802b019e))) (q (q (w 0x5840b48147031a 0x35429a81050952 0x12b40248057092a 0xc2488017070a) (w 0x15ec23941058946 0x12c4056853b08b2 0x34c0a68111022e 0x4140be814b095e)) (q (w 0x128c190804900ae 0x5c0018491092a 0xc0202bc4ad070a 0x9ac082c2fd045e) (w 0xe4c1d681498866 0x59c0b1814b871a 0x5340ac814e829b 0x10b41ed83c3031a)))))) (q (q (q (q (q (w 0xb9429a83ab0952 0x12cc19a81310056 0x125425180d500ae 0x5c1ae80030922) (w 0x167202bc339070a 0x12bc259815984e2 0x3ac02b835906aa 0x5c251802d095a)) (q (w 0x15407e402d8956 0xf0c20883fd0302 0x2ec1d584530772 0x1561c280d505c6) (w 0xff40c081d101f9 0x9fc144405781aa 0xcf2075c2710612 0x81c01182c1022e))) (q (q (w 0x3ac25782b1055a 0x35409581810a16 0x58e0cf83930842 0x3ac0f9854f00a5) (w 0x11fc0ce838504e2 0x12ac251802d0342 0x5c27784db096a 0x1144012857680a7)) (q (w 0x14c25780d30562 0xeb4136816307ba 0x2e405a80b1071a 0xf0c21c80570166) (w 0xeac22984190772 0x35417d80490a6a 0x154256819f070a 0xb425a84db09de)))) (q (q (q (w 0x124400b835d0956 0x14e25184950006 0x1341c780d10181 0x35429a842d0602) (w 0x12c056806a80af 0x15c13580d308a2 0x2c41c683a3075a 0xf0c24381090172)) (q (w 0x4c417283ab07ba 0x35402a80530966 0xe140018491092a 0x12ac251802d033e) (w 0xd6c27784db096a 0xa1c26b40538946 0xa0414780558686 0x96c12e845504ce))) (q (q (w 0xb8c19b83210282 0x73c24340c18176 0xf0c20880c10966 0xb8c05d83ab08a6) (w 0x6741c280d5066e 0x152060c1a108fe 0x5042a7825d053a 0x53202ac4ad0642)) (q (w 0x3540a781cd0b46 0x2241c7414d8262 0x9ac06984510116 0xe4c1d68433020a) (w 0x2e405a80b1071a 0x10b41dc83c3029a 0x4c417285350756 0x30402a84b3066a))))) (q (q (q (q (w 0x6741c2835d01aa 0xce40d0847f033e 0x12ac016805306b6 0xc24884950946) (w 0xc42b7402d802e 0x54c0b081d880a7 0x3f4081811100a6 0x22606a819100ab)) (q (w 0x3ea060c0bb05c6 0xa0c088828f0522 0xb8c003800b0202 0x40408881c08017) (w 0xa3c14880090962 0x103c1378281050a 0x7c005815309aa 0x35425780c101a2))) (q (q (w 0x119a004c0bb05c6 0x7e06a80d300aa 0x3440b2800b0a19 0x634084814f02aa) (w 0x22005c0bb01aa 0x7c257800b0262 0x12a41dc83c30822 0x14d41d58453038e)) (q (w 0x2606a82e30176 0x22406782cb09f5 0x12a41dc801f095e 0x3541d583c30a6a) (w 0x2e1c08009095a 0x14c080811103b1 0x3e200fc15502c2 0x2d405c80d5041a)))) (q (q (q (w 0xa3c17584b080ab 0x13ec14483d10576 0x33c07b808984e2 0x154015818d095e) (w 0x24256800b0166 0xe7421285350952 0x121a005c38101aa 0x7e06a8131003e)) (q (w 0x2c4135831505f9 0x5842144055881a 0x214025847f07ba 0x7c05c8055071e) (w 0xac0c6810901a2 0x2c259813101b2 0x12a421683b90786 0x2402485350756))) (q (q (w 0x124424a84a301aa 0x136c01680170006 0xc72004c4b50702 0x9bc12084090862) (w 0xe04140833b067e 0x12c409281c08017 0x2a00fc28f0522 0x22005c4390822)) (q (w 0x9ca004c4a306b6 0x4ac19384f90596 0x2dc0b0814f0372 0xeac1e180bb04f2) (w 0x12c416d8495066e 0x14b2058c0d50a02 0x14c08081110aaa 0x4c406c80b782aa))))))))) (q (q (q (q (q (q (q (q (w 0xee41e180b10966 0x2ec29a83ab0952 0xb6c24a80d5066e 0x2c628084b10706) (w 0x8fc081804504c9 0x10741a183b90806 0x3b4079829d083e 0x8cc15d81e30662)) (q (w 0xda41938253041e 0x13e418582670372 0x12c41c182db01aa 0x34c19084ad0a02) (w 0xaec1934045895e 0x30613381b90662 0x176183805d0275 0x6341e685150182))) (q (q (w 0x34c19080d50256 0x128c00b8159095e 0x14d206cc0030922 0x107c20c839b00b2) (w 0x36427c80450182 0x3540ac84af01a6 0x12c41c182db092a 0xb405884ad0a02)) (q (w 0x128c0018491002e 0x2dc20240458012 0xe0c1d583c30772 0x16609880d505b6) (w 0xbf418881b90af9 0x16b205bc4af04ce 0x2dc15a82890576 0x33c02c80b301ee)))) (q (q (q (w 0x10b421284af031a 0x14d41ce802b0952 0x11425983350262 0x128c06a80b1095a) (w 0xc24882db092a 0x2428084b10706 0x72022c02d002e 0x128c00480450372)) (q (w 0x2a004c02d002e 0x9bc207812d09aa 0x2ec19b82e30502 0xd74153801f0822) (w 0x10fc12f400b85f6 0xd9c186820f0466 0xe0419d831106d2 0xcc08c401d896a))) (q (q (w 0xa541d3850b0776 0x54c003801d0522 0x2ec19b81cb01aa 0x444096812b096a) (w 0x44400582730a82 0x3540c0810301fa 0x10e425a8279033a 0x80a005c2e30176)) (q (w 0x7617d82a7003e 0x7e22880530205 0x103c00e84af01a6 0x2c0a7815509aa) (w 0x114c1dc83c30822 0x35425a83810756 0x2e05d82e3066e 0x9cc00ec05d09f1))))) (q (q (q (q (w 0x2c19083270596 0x67401680170946 0x124424a82790012 0xee400f400b8006) (w 0x7b200fc0d50756 0x12d41c083ab0786 0xbc2019c19d01aa 0x1661c18045843a)) (q (w 0x841e2806902e5 0x1c02c82930752 0x50c05d82e30202 0x8408881868043) (w 0x10942438155003e 0xeac1ce83b90786 0xce428084b10706 0x2c25981310066))) (q (q (w 0x35419b82e30176 0xc24884950946 0x2401681cb002e 0x142c01182508017) (w 0xc44114833b0196 0xfec1388309061e 0x4ac229843908ae 0xf0c0a9800701fa)) (q (w 0xc2488103092a 0x128c06a83ab0772 0x142c18882aa8043 0xac415d802306ce) (w 0x5bc03540598662 0x103418883a300bb 0x164133826d0612 0x54c0038021095e)))) (q (q (q (w 0x40c07e81110a82 0x4ac09781830302 0xf0c29a8419033a 0xeac1dc84530872) (w 0x12cc06a84b50702 0x2c25680490066 0x1244016800909b6 0x5c25184950006)) (q (w 0x67401684950456 0x1241d583c30012 0x35425a838109b6 0xc4407140078946) (w 0x8c1b382c1067a 0xcc415882bb040e 0xe4c1d6842104da 0x3ac257850b071a))) (q (q (w 0x4ac0968181028e 0x12b40ce835d01aa 0xbec05a80b90166 0xcec17382c08043) (w 0xd9c1c883110842 0xac415d8207004a 0xe44192835d0662 0x544029804b067a)) (q (w 0x8e0ce808b01aa 0x961e980850355 0x8c019c1610a85 0x12b42288013095e) (w 0xf0c1dc85350832 0x35422984390756 0x224257401385f6 0x4c06780d301ee)))))) (q (q (q (q (q (w 0x14d420c84ad0042 0x114c21c83ab0772 0x2cc06a839d084a 0x51402e40138172) (w 0x41c383a1071a 0xeac1e184430096 0x3541c084530872 0xe04228808b0066)) (q (w 0x6259813101aa 0xbfc20783150725 0x15402b804d04d6 0x8606a8535085a) (w 0xe3c010852707b9 0x406980d100aa 0x2d400984b30262 0x14d421680070172))) (q (q (w 0x12d426d83810092 0x124424a84a301aa 0x67401680170006 0x12ba000c00b0012) (w 0x12cc0ac84f90182 0x1e24a812b0262 0xc8425780c10039 0xc24884a302b2)) (q (w 0x12b4000802d002e 0x103c0a440138016 0x3240668044803b 0x7c069801d0726) (w 0x10b40a781550286 0x10941d583c30a6a 0x761c180d5073a 0x354029854901fd)))) (q (q (q (w 0xea4012850c803f 0x7c0c481430116 0x72c1ae849508a2 0x1c1d583b9033a) (w 0x35417285350832 0x134221401f895a 0x9ac20783910286 0x52c0a282fd05fe)) (q (w 0x2d400f80d301a2 0x4c259801d0172 0x106421683c3000e 0x128c06a85350756) (w 0x12b4004835d092a 0x124400582e50672 0x140425883830006 0xe01680170002))) (q (q (w 0xc19a84e9064d 0xb400b84950002 0x128c1ad8009033a 0x12c413882268003) (w 0x432001c2d90136 0xfc0368027038a 0xd94232847f0576 0x44422080af0152)) (q (w 0xe140018435073a 0x354056847306a2 0xe00084a30346 0x4dc24980430b1d) (w 0x10d40f781110256 0xc25782dd0402 0x68c1a8838501aa 0xe12a80010946))))) (q (q (q (q (w 0xfc003c11d0219 0x136405f80af08ca 0x79a001c0010006 0x784103823d04f2) (w 0xf9410d82650486 0xaec291859105ee 0xd9425883190636 0x44408b83ef06c6)) (q (w 0x10d422b83ff0882 0x12d41a88385073a 0x28a004c1a301aa 0x7f42c2400b8076) (w 0x20c0c782b3079e 0xcac09581370016 0x12dc1a880d509c2 0x4e00080730946))) (q (q (w 0x17c13382290579 0x2c09b80610656 0x34c10083990106 0x11fc2328013095e) (w 0x1cc00480a9015e 0xb9412a80ad08e6 0x406a80030922 0x128c25b81a306a2)) (q (w 0x159c01f806c8007 0x2a405f846508fe 0x95420a809b015e 0x68c259800100e6) (w 0xd2a004c4a301aa 0x135c00482d704aa 0x35400184b3065a 0x12d425184b70346)))) (q (q (q (w 0x35c04e810a8007 0x2600080790082 0x101400280c309b1 0x119400580830122) (w 0xb9405480af08fe 0x57409580090922 0x403b807302b6 0x12dc0d18351070a)) (q (w 0x5c423981610946 0x26a004c4b50006 0x95420a80730b42 0x128c0d180d50002) (w 0x12cc12a841505ae 0x5840b884730012 0x68c06a84b50006 0xada001c4a3096e))) (q (q (w 0xa7a004c0e501da 0x4e17b82f905a2 0x8e4009822308c1 0x6c040807b024e) (w 0x1dc0058091000a 0x11cc232817900e6 0x2a405680af08fe 0x1e2009c0010006)) (q (w 0x14f415040178122 0x141e380c30882 0x4ac0418091031e 0x1dc0ad815d0016) (w 0x11940bc807304aa 0x2b4057847f08e6 0xe1406a80130152 0x128c25b81a306a2))))))) (q (q (q (q (q (q (w 0x28a009c0010006 0x1cc01f806d002e 0x33c1e48364802f 0x141419984930882) (w 0x35417984ad04ea 0x128c0d18351070a 0x56c09582550966 0x76000817900e6)) (q (w 0xac282805b0959 0xe1400e84af04ee 0x4ac25181a306a2 0x40bc807302b6) (w 0x63c018856c803b 0x3541d883c70202 0x99424f84f6803f 0x87400f83ff0882))) (q (q (w 0x68c1a88385022e 0x5c24882d7003a 0x56c0ae812b0166 0x11940bc807304aa) (w 0x2b4057847f08e6 0xc00984b30152 0x12ac00084a3096e 0x4e19684b28007)) (q (w 0x117c0a081f90a9d 0x89428e4017875e 0xa6c11282f8803b 0x1405e8006803f) (w 0xfc03680a30122 0x8542a7400780e6 0xe72010c2c306d6 0xa44178842506b6)))) (q (q (q (w 0x128c06a84ad09b2 0x8240af4023896a 0x8c165854b06ce 0x842588117043a) (w 0x124417281bd070a 0x64a011c001000e 0x2cc05180830876 0x35419e80fd0062)) (q (w 0x17a012c0d306b2 0x20c00580610846 0x74401584670256 0xddc25483b5004a) (w 0xe1406a84d90a6a 0x2bc23280a908fe 0xb94056847300e6 0x128c06983590002))) (q (q (w 0x742a840278922 0xee41cd8024803b 0x12c40f5854c804b 0xdac00e83e70a9e) (w 0xcb413682bb081a 0x107c1d582b1055e 0x78a015c27907e2 0x20c166854f00c6)) (q (w 0x12c4233801d003e 0x94088811703a2 0x9c100802b0736 0x8c257835901a6) (w 0xe1425180d5096a 0x124417281bd00e6 0x11cc0578465000e 0x4054847f015a))))) (q (q (q (q (w 0x4fc11f807e803b 0x35425685050392 0x40bc80170946 0x9241a4401f8962) (w 0x152a011c179053a 0x45c00f80230a9e 0xb9400080210962 0x14d420c82b0803f)) (q (w 0x10aa010c50504d2 0xaec1058117004a 0x14e41b5828f09fa 0x8425680230a9e) (w 0x12bc13b80d30402 0x5c0ad84b3003e 0xb9400e835b02f2 0x1cc0de80070922))) (q (q (w 0x2bc23f847308ca 0x128c06a80a9015a 0xc25583850002 0x76a003c5990007) (w 0x6e42c14017836e 0x76a00fc003003b 0x3a40cc40238372 0x11aa013c0f1004b)) (q (w 0x132a015c21f043a 0x10f2016c34f06a6 0x441a4403384aa 0xc9a008c29909e6) (w 0x12fa01dc1410b4e 0x157a020c35306ae 0x6d40124043836a 0x1160da8296804b)))) (q (q (q (w 0xdba024c11709a5 0x960cb8135004a 0x8ec17b822304bd 0x49c2ba82cf008a) (w 0xdd40148004808b 0x6c023404b826a 0x4e406d80e5000a 0x6e0d9802f0332)) (q (w 0xbe1d782470075 0x20403d823900c9 0x1d429f815d001a 0xee1088044801b) (w 0x24c04c800d0009 0x232023c06f008b 0x812026c38b074a 0x1c400240538132))) (q (q (w 0x24c04a80a300ab 0x13c0264057884e 0x2a424783fb07f2 0x80412a838508ae) (w 0x6e049801a809b 0x12bc0268335089e 0x25402a800a809b 0x1194026844f0126)) (q (w 0x70c01b8039006a 0x12dc018842705ca 0xde2488003092a 0x12da01cc2010905) (w 0xfe201bc037069e 0x66404180930072 0xfec1dc80ff019e 0xe1422b83ab0152)))))) (q (q (q (q (q (w 0xeda01cc34f0386 0x66423280cf043e 0x80422780930036 0x70c01c8335095e) (w 0x2a402b847e8037 0x141a00dc2e50036 0xddc19a81390016 0x33c17280ff076a)) (q (w 0x6c04f80a10332 0x12541a781c3070a 0xc25b80370922 0xa1c0fb83428017) (w 0xc8419382d309a2 0x2a4057845c8037 0xc9c01380930036 0x6c04f80268037))) (q (q (w 0x133427e401b864e 0xa34144820103ca 0x2cc05d84ad095e 0x9dc22b848b07de) (w 0x70c1c282e50082 0x15ac19a80cf01ba 0x113a013c4910036 0x169407740378126)) (q (w 0x5ac26084bb0402 0xf7428a80b30176 0xb940e183770916 0x1361ab84ae8073) (w 0x28c03380710072 0xe606783850062 0x3fc1da804d06ed 0x66409580cf0072)))) (q (q (q (w 0xe141728037032e 0xc0c2be404f8386 0x6540cc80990b2e 0x9c26d804f01ba) (w 0xe407f404f8922 0x6641dc812b019e 0x10401b83ab032e 0xe60e1838505ca)) (q (w 0x109c01b813d032d 0xd4c02484c480ab 0xec41da842506ee 0xaec17282c301fe) (w 0x33c02a803106de 0x136c02780390ad6 0x12440e18385004e 0x2e0058003092a))) (q (q (w 0x122c06780450331 0x12c0ae802d0166 0x70c1c2807305ca 0x12013c17900de) (w 0x141425683b30442 0xe60bc806f0096 0x30c0024027804e 0xa41398097000b)) (q (w 0x4d4294832b032e 0x66428880a28093 0xeac1dc80370097 0xb9403981c3070a) (w 0x4e00984b4809f 0x1cc024802d009e 0x12401b855e8093 0x1140254027804e))))) (q (q (q (q (w 0x1bc02083ab0772 0xe140bc801b0072 0xb9403980270386 0x1413940378922) (w 0x65c0148097011e 0x95a002c1350a52 0x24c257847f0402 0xfec1dc804b0106)) (q (w 0x70c1c284570756 0x1cc002804105ca 0x1cc01b80050026 0x11c02140298922) (w 0xa4248802702f2 0x1244013802904b2 0xf82005c00b0006 0x45c2584027858a))) (q (q (w 0xbd415d841a8053 0xe141ce84410222 0x65c0958536806f 0x93c27e80830176) (w 0x12dc12a8201006e 0xfec1e18495095e 0x70c1c284570756 0x10e01482e5022e)) (q (w 0x125419a811b08c9 0x45408880290086 0xd3c1ab84c28087 0x11a2021c043008b) (w 0x8425640498076 0x1242598201089a 0x9dc02080cf0962 0xe14021801b0ad6)))) (q (q (q (w 0x45408b81110386 0x2c001849105ca 0xc440d480328037 0x99c1368307081e) (w 0x20c0cc80cf0562 0xfec29983f90452 0xe141bb851508ae 0x6fc1fe80bb05f6)) (q (w 0xa3c0cb833b0256 0x9541fc80370106 0x12dc25a84ef0402 0xf0c21b8495095e) (w 0x115c1d5839d07f6 0xb9408981c3070a 0x86022802909b6 0x12c4019c03b08c9))) (q (q (w 0x8408a81170222 0x2c00d80030922 0x66402982b68037 0xda010c0dd058e) (w 0x9c010403784aa 0x454088802908ca 0xc00d84910016 0x3c04980a28037)) (q (w 0x57400880c7001a 0x36039817902b6 0x90c12082bf07c5 0xd2c0d7835f0352) (w 0x12cc0df8255065a 0x3425784b7096a 0x1cc1c280050082 0x44c0e182e50006)))))))) (q (q (q (q (q (w 0x1244005801b0052 0x33c0188102800b 0x66405180b30772 0xe4023815d0756) (w 0x70c1c2817905ca 0x36039849b005a 0x6fc0e9850f006d 0xe7421b84b7096a)) (q (w 0xb40e1838505ca 0x126c00680130936 0x2c01480050006 0xca002c01b0922) (w 0xa400181150222 0x16248800b000a 0xc00281b3089d 0x140bf8002800b))) (q (q (w 0x3942b540058956 0x400281ad03ba 0x360dd84fe8017 0x12e425e836d0981) (w 0x14d421b83f708b6 0x13419782e5073a 0x7ec00a807c801f 0x12641a082a5018a)) (q (w 0xc44181800f0032 0x11dc240808300a2 0x394076852b04a6 0x5840bd854709d6) (w 0x6c424881db03ba 0x3e00280010016 0xba008c1b109fd 0x44263817b01c2)))) (q (q (q (w 0x1400081b1001e 0xdf4264400b8016 0x34c25e400f8706 0xa2c25c4011894e) (w 0xbc4154828f04fa 0x8640f2801105da 0x40407f80b3042e 0xddc21283b907da)) (q (w 0x56172839d0756 0x6600085470009 0x12ba00dc17b07d5 0xac25884b70912) (w 0x136c1ce84250246 0x1142a281110036 0x1244002800f05ca 0x2e00580190002))) (q (q (w 0x2a007c17503bd 0x139a005c0050a06 0x2e002800b007a 0x11fa00cc35b07e9) (w 0x774049812304c2 0x1400581ad0ac2 0xd4232400b8002 0x2c0ba84e48037)) (q (w 0x2c0ba81db000a 0x6b42c14005800a 0xbc42c084d88017 0x242528011002a) (w 0x85c1b981e503fa 0xac1b3815f0432 0xfa42c1800d01da 0x6ec200839707fe))))) (q (q (q (q (w 0x3fc06781010166 0x6c20383b90222 0x11ca004c2e502ee 0x123427540118a3e) (w 0x914004800d0056 0x77407a800502ee 0x92004c0070376 0x6ec004800d8126)) (q (w 0x2ac22e400982ee 0x7400ac13308da 0x3d400280090037 0x2ac23140098046) (w 0x6ec00684710b06 0x354011801b02ee 0x12ac07a80050012 0x360bb80168013))) (q (q (w 0x128c23f8087095d 0x341c44017896e 0x42006c0f5000a 0x6e07a80050b06) (w 0xe7400984fb002d 0x99420383ff0736 0xbdc11e82e50436 0x6dc07880e70336)) (q (w 0x3d400282450032 0x874258401d8036 0x5c1e7840304ca 0x5e0cd84d909f6) (w 0x8623a80a50909 0x8422280170025 0x6dc07880e70336 0x139c00d81d7003a)))) (q (q (q (w 0x1400c800d048a 0x24c0cc400d81ea 0x7742c180e5002a 0x140068013835a) (w 0x1664231400d81ea 0x11c405280ab08fa 0x35407a80050026 0x72c00484ab001a)) (q (w 0x3608780048013 0x3e001800f0001 0x28a009c1ad0aad 0x37c036810d0b1a) (w 0x2a423f8093007e 0x48400780130956 0x2b400984aa802b 0x155a009c01508e6))) (q (q (w 0x4c00180010546 0x29423940138242 0x4a423f81df02ea 0x2c0018001000e) (w 0x5405684aa802b 0x11cc0098004802b 0x47c0074013802a 0x24052849108e6)) (q (w 0xdec003847f0002 0x4c258801f096e 0x1e08380018016 0x14049803f02ad) (w 0x1c23f80ad08e6 0x600080030956 0x44255800d08fd 0x423280af014e))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1112074 : (runProg 5 (evenMask 217) (s1112074,get4 s1112074 0) p1112074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h43 h79 h86 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u39 := (R (R (R Z4103 u43 43) u103 103) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u48 := (R (R (R Z4115 u43 43) u107 107) u112 112)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have good : Claims4 f s1112074 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u45 (R u39 Z1866 39) 45),Z3761,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z616 u80 80),Z2616,Z3955,(R Z616 u80 80)⟩,⟨Z1154,Z2938,Z1154,Z1154⟩,⟨Z1452,(R u63 (R u48 Z3270 48) 63),Z1452,Z1452⟩⟩,⟨⟨(R u1 Z206 1),(R u39 Z2021 39),Z3817,(R u1 Z206 1)⟩,⟨(R u111 (R u79 Z768 79) 111),(R (R Z2696 u84 84) u114 114),Z4050,(R u111 (R u79 Z768 79) 111)⟩,⟨Z1218,Z2992,Z1218,Z1218⟩,⟨Z1503,Z3427,Z1503,Z1503⟩⟩,⟨⟨(R u79 Z340 79),(R u48 Z2235 48),Z3873,(R u79 Z340 79)⟩,⟨Z962,(R (R Z2779 u22 22) u50 50),Z4160,Z962⟩,⟨(R Z1287 u81 81),Z3117,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u63 Z1560 63),Z3575,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z486,(R u48 (R u16 Z2448 16) 48),Z3901,Z486⟩,⟨Z1065,(R u63 (R u39 Z2823 39) 63),Z1065,Z1065⟩,⟨Z1394,Z3199,Z1394,Z1394⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3639,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1936 98),Z3765,(R u1 Z101 1)⟩,⟨(R u45 Z637 45),(R (R Z2642 u119 119) u123 123),Z3960,(R u45 Z637 45)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1457,Z3318,Z1457,Z1457⟩⟩,⟨⟨(R u65 Z237 65),Z2064,Z3830,(R u65 Z237 65)⟩,⟨(R u48 (R u16 Z793 16) 48),Z2710,Z4064,(R u48 (R u16 Z793 16) 48)⟩,⟨Z1228,(R (R Z3016 u90 90) u114 114),Z1228,Z1228⟩,⟨Z1513,Z3491,Z1513,Z1513⟩⟩,⟨⟨(R Z403 u80 80),Z2269,Z3878,(R Z403 u80 80)⟩,⟨(R u18 Z981 18),Z2787,Z4164,(R u18 Z981 18)⟩,⟨Z1345,(R (R Z3122 u123 123) u128 128),Z1345,Z1345⟩,⟨(R u63 Z1571 63),Z3591,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z515,Z2499,Z3913,Z515⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2880,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1400,(R (R Z3226 u125 125) u128 128),Z1400,Z1400⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3680,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u39 Z1959 39),Z3787,(R u65 Z126 65)⟩,⟨(R u79 Z646 79),Z2652,(R (R Z4023 u43 43) u107 107),(R u79 Z646 79)⟩,⟨Z1182,Z2965,Z1182,Z1182⟩,⟨Z1471,Z3327,Z1471,Z1471⟩⟩,⟨⟨Z300,(R u98 Z2145 98),Z3847,Z300⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2726,(R (R Z4120 u43 43) u107 107),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1248,(R u63 Z3025 63),Z1248,Z1248⟩,⟨Z1530,Z3536,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z437 65),(R (R u45 Z2302 45) u47 47),Z3882,(R u65 Z437 65)⟩,⟨Z1037,(R u86 Z2795 86),Z1037,Z1037⟩,⟨Z1364,(R u63 Z3128 63),Z1364,Z1364⟩,⟨(R u16 Z1620 16),Z3596,(R u16 Z1620 16),(R u16 Z1620 16)⟩⟩,⟨⟨(R u79 Z543 79),Z2525,Z3924,(R u79 Z543 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2897,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1413,(R u63 Z3241 63),Z1413,Z1413⟩,⟨(R u98 Z1827 98),Z3688,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u39 Z1983 39) u47 47),Z3803,(R u65 Z130 65)⟩,⟨(R u79 Z658 79),Z2678,Z4045,(R u79 Z658 79)⟩,⟨(R Z1208 u22 22),Z2977,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3337,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z2158 98),Z3860,(R u39 Z319 39)⟩,⟨Z934,(R (R Z2752 u119 119) u125 125),Z4153,Z934⟩,⟨Z1280,Z3071,Z1280,Z1280⟩,⟨(R u86 Z1541 86),Z3543,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R u65 Z449 65),(R u45 Z2339 45),Z3886,(R u65 Z449 65)⟩,⟨(R u86 Z1053 86),(R u63 (R u39 Z2814 39) 63),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3139 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3615,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z2594,Z3943,(R u79 Z555 79)⟩,⟨Z1133,(R (R Z2910 u119 119) u128 128),Z1133,Z1133⟩,⟨Z1430,(R u63 Z3265 63),Z1430,Z1430⟩,⟨(R u98 Z1839 98),Z3738,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u39 Z1867 39) 45),Z3762,(R u65 Z25 65)⟩,⟨Z618,Z2619,Z3956,Z618⟩,⟨Z1155,Z2947,Z1155,Z1155⟩,⟨Z1453,(R u63 (R u48 Z3272 48) 63),Z1453,Z1453⟩⟩,⟨⟨(R u1 Z207 1),Z2053,Z3823,(R u1 Z207 1)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2697 u84 84) u114 114),(R (R Z4054 u43 43) u107 107),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u86 Z1222 86),Z2994,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1504,Z3428,Z1504,Z1504⟩⟩,⟨⟨(R u79 Z343 79),(R u48 Z2240 48),Z3874,(R u79 Z343 79)⟩,⟨Z963,Z2781,Z4161,Z963⟩,⟨(R u18 Z1299 18),(R (R Z3118 u123 123) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u63 Z1562 63),Z3579,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z498,(R u48 (R u16 Z2450 16) 48),Z3902,Z498⟩,⟨Z1069,(R u63 Z2824 63),Z1069,Z1069⟩,⟨Z1395,Z3200,Z1395,Z1395⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3641,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1937 98),Z3771,(R u1 Z103 1)⟩,⟨(R u45 Z638 45),(R (R Z2645 u119 119) u123 123),Z4017,(R u45 Z638 45)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2961 u123 123) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,Z3321,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2088 u33 33) u43 43),Z3832,(R u65 Z238 65)⟩,⟨(R u48 (R u16 Z795 16) 48),Z2721,(R (R Z4068 u43 43) u107 107),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1235,(R (R Z3017 u90 90) u114 114),Z1235,Z1235⟩,⟨(R Z1526 u22 22),Z3493,(R Z1526 u22 22),(R Z1526 u22 22)⟩⟩,⟨⟨(R u1 Z417 1),(R (R u45 Z2297 45) u47 47),Z3879,(R u1 Z417 1)⟩,⟨(R u18 Z983 18),(R u86 Z2788 86),Z4166,(R u18 Z983 18)⟩,⟨Z1350,(R u63 Z3125 63),Z1350,Z1350⟩,⟨Z1606,Z3593,Z1606,Z1606⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3914,(R (R Z534 u15 15) u43 43)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2881,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1401,(R (R Z3227 u125 125) u128 128),Z1401,Z1401⟩,⟨Z1799,Z3682,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u39 Z1962 39),Z3789,(R u65 Z127 65)⟩,⟨(R u79 Z647 79),Z2654,Z4034,(R u79 Z647 79)⟩,⟨Z1187,Z2966,Z1187,Z1187⟩,⟨Z1473,Z3328,Z1473,Z1473⟩⟩,⟨⟨Z303,(R u98 Z2148 98),Z3849,Z303⟩,⟨Z917,(R (R Z2747 u119 119) u125 125),(R (R Z4121 u43 43) u107 107),Z917⟩,⟨Z1273,(R u63 Z3029 63),Z1273,Z1273⟩,⟨(R u86 Z1534 86),Z3538,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u65 Z440 65),Z2329,Z3883,(R u65 Z440 65)⟩,⟨Z1038,(R u86 Z2799 86),Z1038,Z1038⟩,⟨Z1366,(R u63 (R u45 Z3136 45) 63),Z1366,Z1366⟩,⟨(R u16 Z1623 16),Z3602,(R u16 Z1623 16),(R u16 Z1623 16)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3929 u43 43) u107 107),(R u79 Z544 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2906 u119 119) u128 128),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1420,(R u63 Z3243 63),Z1420,Z1420⟩,⟨(R u98 Z1828 98),Z3697,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨Z172,Z2011,Z3806,Z172⟩,⟨Z704,Z2679,Z4046,Z704⟩,⟨(R u86 Z1210 86),Z2978,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3339,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2160 98),Z3861,(R u79 Z328 79)⟩,⟨Z935,Z2753,Z4156,Z935⟩,⟨(R (R Z1282 u81 81) u90 90),Z3093,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1542,Z3547,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z450 65),Z2374,Z3895,(R u65 Z450 65)⟩,⟨(R u86 Z1057 86),(R u63 Z2815 63),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u45 Z3140 45) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3619,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z2598,Z3944,(R Z612 u80 80)⟩,⟨Z1141,Z2912,Z1141,Z1141⟩,⟨Z1439,(R u63 Z3266 63),Z1439,Z1439⟩,⟨(R u98 Z1841 98),Z3739,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3763,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z624,Z2620,Z3957,Z624⟩,⟨Z1161,Z2948,Z1161,Z1161⟩,⟨Z1455,(R u63 (R u48 Z3274 48) 63),Z1455,Z1455⟩⟩,⟨⟨(R u1 Z212 1),Z2056,Z3826,(R u1 Z212 1)⟩,⟨(R u48 (R u16 Z790 16) 48),(R (R Z2699 u84 84) u114 114),Z4060,(R u48 (R u16 Z790 16) 48)⟩,⟨(R u86 Z1223 86),(R (R Z3013 u90 90) u114 114),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z1507,Z3445,Z1507,Z1507⟩⟩,⟨⟨(R u16 Z362 16),(R u48 Z2242 48),Z3875,(R u16 Z362 16)⟩,⟨(R (R Z964 u81 81) u84 84),Z2782,Z4162,(R (R Z964 u81 81) u84 84)⟩,⟨(R u18 Z1306 18),(R (R Z3119 u123 123) u128 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u63 Z1566 63),Z3585,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u48 (R Z2456 u47 47) 48),(R (R Z3907 u43 43) u107 107),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u63 (R u39 Z2826 39) 63),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1398,Z3201,Z1398,Z1398⟩,⟨Z1746,Z3642,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1943 98),Z3773,(R u65 Z117 65)⟩,⟨(R Z639 u15 15),(R (R Z2646 u119 119) u123 123),Z4018,(R Z639 u15 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2963 u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1469,Z3323,Z1469,Z1469⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3835,(R u65 Z239 65)⟩,⟨(R u48 (R u16 Z796 16) 48),Z2722,(R (R Z4118 u43 43) u107 107),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1236,(R u63 Z3019 63),Z1236,Z1236⟩,⟨(R u86 Z1528 86),Z3495,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u45 Z2299 45) u47 47),Z3880,(R u1 Z421 1)⟩,⟨(R u18 Z985 18),Z2793,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1356,(R u63 Z3126 63),Z1356,Z1356⟩,⟨Z1617,Z3594,Z1617,Z1617⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3918,(R u79 Z539 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2883,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1403,(R u63 Z3236 63),Z1403,Z1403⟩,⟨(R u34 Z1813 34),Z3684,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u39 Z1979 39) u47 47),Z3800,(R u65 Z128 65)⟩,⟨Z652,Z2656,(R (R Z4039 u43 43) u107 107),Z652⟩,⟨Z1190,Z2969,Z1190,Z1190⟩,⟨(R (R Z1495 u95 95) u125 125),Z3333,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z2151 98),Z3854,(R u39 Z310 39)⟩,⟨Z922,(R (R Z2748 u119 119) u125 125),(R (R Z4122 u43 43) u107 107),Z922⟩,⟨Z1274,(R u63 Z3031 63),Z1274,Z1274⟩,⟨(R u86 Z1535 86),Z3540,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u65 Z446 65),(R u48 (R u45 Z2332 45) 48),Z3884,(R u65 Z446 65)⟩,⟨(R u86 Z1051 86),(R u63 Z2808 63),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1367,(R u63 Z3137 63),Z1367,Z1367⟩,⟨Z1628,Z3613,Z1628,Z1628⟩⟩,⟨⟨Z546,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3936,Z546⟩,⟨Z1129,(R (R Z2907 u119 119) u128 128),Z1129,Z1129⟩,⟨Z1426,(R u63 Z3245 63),Z1426,Z1426⟩,⟨(R u98 Z1836 98),Z3733,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨Z185,(R u48 (R u39 Z2019 39) 48),Z3808,Z185⟩,⟨(R Z720 u80 80),Z2681,Z4048,(R Z720 u80 80)⟩,⟨(R u86 Z1211 86),(R Z2990 u50 50),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1500,Z3341,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2161 98),Z3863,(R u79 Z331 79)⟩,⟨Z960,Z2755,Z4158,Z960⟩,⟨(R (R Z1285 u81 81) u90 90),Z3094,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u86 Z1546 86),Z3572,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u65 Z452 65),Z2375,Z3896,(R u65 Z452 65)⟩,⟨(R u86 Z1058 86),(R u63 (R u39 Z2820 39) 63),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3177,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3620,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z2604,Z3945,(R Z613 u80 80)⟩,⟨Z1151,Z2934,Z1151,Z1151⟩,⟨(R (R Z1441 u84 84) u90 90),(R u63 (R u48 Z3267 48) 63),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z1852,Z3756,Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u34 Z1911 34),Z3764,(R u1 Z99 1)⟩,⟨(R u45 Z628 45),(R (R Z2641 u119 119) u123 123),Z3959,(R u45 Z628 45)⟩,⟨Z1167,(R (R Z2959 u123 123) u125 125),Z1167,Z1167⟩,⟨Z1456,Z3317,Z1456,Z1456⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2058 u103 103) u112 112),Z3829,(R u65 Z233 65)⟩,⟨(R u48 (R u16 Z792 16) 48),Z2700,Z4061,(R u48 (R u16 Z792 16) 48)⟩,⟨(R u86 Z1224 86),(R (R Z3015 u90 90) u114 114),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1510,Z3488,Z1510,Z1510⟩⟩,⟨⟨(R Z400 u80 80),Z2265,Z3877,(R Z400 u80 80)⟩,⟨(R (R Z966 u81 81) u84 84),(R u86 Z2783 86),Z4163,(R (R Z966 u81 81) u84 84)⟩,⟨Z1343,(R (R Z3120 u123 123) u128 128),Z1343,Z1343⟩,⟨(R u63 Z1568 63),Z3589,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨Z512,Z2488,Z3912,Z512⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2872,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1399,(R (R Z3225 u125 125) u128 128),Z1399,Z1399⟩,⟨(R (R Z1770 u33 33) u43 43),Z3649,(R (R Z1770 u33 33) u43 43),(R (R Z1770 u33 33) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1948 98),Z3774,(R u65 Z125 65)⟩,⟨(R u79 Z645 79),Z2647,Z4019,(R u79 Z645 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2964 u123 123) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1470,Z3325,Z1470,Z1470⟩⟩,⟨⟨(R u86 Z287 86),(R u34 Z2125 34),Z3837,(R u86 Z287 86)⟩,⟨(R u48 (R u16 Z797 16) 48),Z2724,(R (R Z4119 u43 43) u107 107),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1247,(R u63 Z3023 63),Z1247,Z1247⟩,⟨Z1529,Z3496,Z1529,Z1529⟩⟩,⟨⟨(R u1 Z424 1),(R (R u45 Z2300 45) u47 47),Z3881,(R u1 Z424 1)⟩,⟨Z1023,(R u86 Z2794 86),Z1023,Z1023⟩,⟨Z1363,(R u63 (R u45 Z3127 45) 63),Z1363,Z1363⟩,⟨(R u16 Z1618 16),Z3595,(R u16 Z1618 16),(R u16 Z1618 16)⟩⟩,⟨⟨Z541,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3922,Z541⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2884,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1404,(R u63 Z3240 63),Z1404,Z1404⟩,⟨(R u98 Z1826 98),Z3686,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u39 Z1982 39) u47 47),Z3801,(R u65 Z129 65)⟩,⟨(R u79 Z656 79),(R Z2671 u50 50),Z4044,(R u79 Z656 79)⟩,⟨Z1191,Z2972,Z1191,Z1191⟩,⟨(R (R Z1496 u95 95) u125 125),Z3335,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z2157 98),Z3858,(R u39 Z316 39)⟩,⟨Z926,(R (R Z2750 u119 119) u125 125),(R (R Z4123 u43 43) u107 107),Z926⟩,⟨Z1277,(R u63 Z3036 63),Z1277,Z1277⟩,⟨(R u86 Z1540 86),Z3542,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u65 Z447 65),(R u48 (R u45 Z2333 45) 48),Z3885,(R u65 Z447 65)⟩,⟨(R u86 Z1052 86),(R u63 Z2811 63),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1369,(R u63 (R u45 Z3138 45) 63),Z1369,Z1369⟩,⟨Z1643,Z3614,Z1643,Z1643⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3938,(R u79 Z550 79)⟩,⟨Z1130,(R (R Z2909 u119 119) u128 128),Z1130,Z1130⟩,⟨Z1427,(R u63 (R Z3247 u47 47) 63),Z1427,Z1427⟩,⟨(R u98 Z1837 98),Z3735,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u48 (R u39 Z2020 39) 48),Z3809,(R u1 Z205 1)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2690,Z4049,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1216,(R Z2991 u50 50),Z1216,Z1216⟩,⟨Z1501,Z3422,Z1501,Z1501⟩⟩,⟨⟨(R u79 Z334 79),Z2223,Z3866,(R u79 Z334 79)⟩,⟨Z961,Z2761,Z4159,Z961⟩,⟨(R (R Z1286 u81 81) u90 90),Z3096,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u63 Z1557 63),Z3574,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z455,(R (R Z2377 u109 109) u112 112),Z3900,Z455⟩,⟨Z1063,(R u63 Z2821 63),Z1063,Z1063⟩,⟨(R (R Z1393 u95 95) u123 123),Z3198,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3632,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),Z2615,(R (R Z3950 u43 43) u107 107),(R Z614 u80 80)⟩,⟨Z1153,Z2935,Z1153,Z1153⟩,⟨Z1447,(R u63 Z3268 63),Z1447,Z1447⟩,⟨(R u45 (R u39 Z1854 39) 45),Z3758,(R u45 (R u39 Z1854 39) 45),(R u45 (R u39 Z1854 39) 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1112074 ok1112074)
