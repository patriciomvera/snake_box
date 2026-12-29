import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2521952 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 16443187381) (lf 132506990739664) (lf 15436636262)) (node (lf 114909770817679) (lf 927851487757353094) (lf 3522833) (lf 114909770817679)) (node (lf 53330676293657) (lf 132505178546321) (lf 105562780467216) (lf 53330676293657)) (node (lf 96218878664843) (lf 123709622460577) (lf 1335382) (lf 96218878664843))) (node (node (lf 11208302727) (lf 106115288719541) (lf 9150688575524852891828) (lf 14630469718)) (node (lf 117110136316053) (lf 129207314800843) (lf 3522863) (lf 117110136316053)) (node (lf 123708011454621) (lf 14295916693) (lf 105563317338136) (lf 123708011454621)) (node (lf 1360113478899384334) (lf 2007269) (lf 113261375242286) (lf 1360113478899384334))) (node (node (lf 13624270987) (lf 12550824107) (lf 136905641238745) (lf 15369764960)) (node (lf 119307817394325) (lf 114912858300615) (lf 3359063) (lf 119307817394325)) (node (lf 1384611) (lf 53332287348761) (lf 1278038) (lf 1384611)) (node (lf 132503030849709) (lf 136905372803273) (lf 136351656640566) (lf 132503030849709))) (node (node (lf 96217938927759) (lf 1859779) (lf 1925307) (lf 16913317990)) (node (lf 1288047087694561294) (lf 62128917192777) (lf 3457393) (lf 1288047087694561294)) (node (lf 100617059360903) (lf 139103322218709) (lf 10603905054) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 132507057873069) (lf 12885606464) (lf 8855234388183685070992)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 1990771) (lf 16241942642)) (node (lf 936836693155233928) (lf 7047159881) (lf 3490079) (lf 936836693155233928)) (node (lf 106113677910173) (lf 8855446076609906933904) (lf 123154966773776) (lf 106113677910173)) (node (lf 129204361715851) (lf 123709555343520) (lf 15436374118) (lf 129204361715851))) (node (node (lf 13355835527) (lf 106115288719513) (lf 991319) (lf 15435874390)) (node (lf 1237015) (lf 7315628109) (lf 3473729) (lf 1237015)) (node (lf 123708011454609) (lf 16443482325) (lf 15369175064) (lf 123708011454609)) (node (lf 792729753094504590) (lf 127558852821190) (lf 131953073193006) (lf 792729753094504590))) (node (node (lf 1171471) (lf 1581121) (lf 136905574121688) (lf 133055940280416)) (node (lf 7969822186296669536392) (lf 936862535504150670) (lf 3375457) (lf 7969822186296669536392)) (node (lf 1482921) (lf 123709622493337) (lf 15436316774) (lf 1482921)) (node (lf 106114751783057) (lf 59930564976683) (lf 113262180548666) (lf 106114751783057))) (node (node (lf 113810124955787) (lf 1679561) (lf 16980484317) (lf 133057014022256)) (node (lf 10738720910) (lf 114912858316945) (lf 3252619) (lf 10738720910)) (node (lf 6715398561535624495238) (lf 139103322218653) (lf 128653464518686) (lf 6715398561535624495238)) (node (lf 102816619602099) (lf 9298240007368016167116) (lf 126456722931776) (lf 102816619602099)))) (node (node (node (lf 1335443) (lf 101167352135846) (lf 16309313715) (lf 119860592590926)) (node (lf 188435) (lf 13490512009) (lf 3227941) (lf 188435)) (node (lf 106113677910161) (lf 47834460741651) (lf 133050571571216) (lf 106113677910161)) (node (lf 8633913991695749628042) (lf 8634112179769926238370) (lf 16241279011) (lf 8633913991695749628042))) (node (node (lf 7305658333200028598407) (lf 106115288703129) (lf 942135) (lf 16643981398)) (node (lf 87421443301511) (lf 14832771277) (lf 3293509) (lf 87421443301511)) (node (lf 8265006124671490523280) (lf 5973401623) (lf 16912678936) (lf 8265006124671490523280)) (node (lf 96218677297294) (lf 127008761233574) (lf 13087719478) (lf 96218677297294))) (node (node (lf 25840603750407) (lf 12953518240) (lf 2072819) (lf 15705350250)) (node (lf 6107389983) (lf 1712209) (lf 3539297) (lf 6107389983)) (node (lf 1876149) (lf 136904298930329) (lf 2064540) (lf 1876149)) (node (lf 132504104607917) (lf 15772442827) (lf 126456320278586) (lf 132504104607917))) (node (node (lf 113811198697607) (lf 1876173) (lf 3187075) (lf 16913416306)) (node (lf 18144022437905) (lf 132506252353743) (lf 3383707) (lf 18144022437905)) (node (lf 12416524455) (lf 9298154428528259072156) (lf 16912728094) (lf 12416524455)) (node (lf 133603213631667) (lf 1974385) (lf 136352327729216) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 100617260679318) (lf 136905641320629) (lf 131955220676686)) (node (lf 945853788350218387) (lf 8560262142083443769480) (lf 3162407) (lf 945853788350218387)) (node (lf 106113677893785) (lf 1089990970752647314) (lf 86871619387416) (lf 106113677893785)) (node (lf 129754184655018) (lf 893029) (lf 2064419) (lf 129754184655018))) (node (node (lf 756688309946753158) (lf 136902151184553) (lf 2039929) (lf 131956025983066)) (node (lf 100615985488007) (lf 1695823) (lf 3359055) (lf 100615985488007)) (node (lf 1400995) (lf 53332287348821) (lf 12483526714) (lf 1400995)) (node (lf 62125695688721) (lf 132506789404873) (lf 15369420854) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 614467) (lf 1990891) (lf 2064485)) (node (lf 14765260957) (lf 53331750412305) (lf 3244397) (lf 14765260957)) (node (lf 100617059377319) (lf 120960977617098) (lf 102265185058846) (lf 100617059377319)) (node (lf 132503030800529) (lf 1941613) (lf 136351925076026) (lf 132503030800529))) (node (node (lf 1187857) (lf 47834057990151) (lf 3514795) (lf 1187857)) (node (lf 53328528793617) (lf 123709085556881) (lf 10939924496) (lf 53328528793617)) (node (lf 15637815465) (lf 1585320401323032608) (lf 12886237248) (lf 15637815465)) (node (lf 12416622771) (lf 1657386792259289136) (lf 1597526) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443154581) (lf 132506990739632) (lf 15705071722)) (node (lf 114910844559497) (lf 1035937878814244998) (lf 3359007) (lf 114910844559497)) (node (lf 53330676293649) (lf 8265082710607389065360) (lf 13087408144) (lf 53330676293649)) (node (lf 129204361732267) (lf 123709823844560) (lf 14631067738) (lf 129204361732267))) (node (node (lf 13355786375) (lf 101717107974297) (lf 9298262528114529304756) (lf 15033172054)) (node (lf 117110136348821) (lf 120410416439435) (lf 3211577) (lf 117110136348821)) (node (lf 106113677861009) (lf 14832836821) (lf 13087473688) (lf 106113677861009)) (node (lf 1360112928808026126) (lf 1892455) (lf 11677646894) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 12550815914) (lf 136905641238713) (lf 126458870415456)) (node (lf 101715631349897) (lf 114912858267791) (lf 3424599) (lf 101715631349897)) (node (lf 1417379) (lf 66526426882073) (lf 14631010394) (lf 1417379)) (node (lf 106114751783081) (lf 136905372803241) (lf 16912924726) (lf 106114751783081))) (node (node (lf 113810124972175) (lf 630857) (lf 1794235) (lf 131957099724906)) (node (lf 88521357582479) (lf 62128917192721) (lf 3482023) (lf 88521357582479)) (node (lf 127005875364007) (lf 123709890928797) (lf 123155906297886) (lf 127005875364007)) (node (lf 8855301943827497320592) (lf 139104396091597) (lf 119859653066816) (lf 8855301943827497320592)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 16443662563) (lf 16644595832)) (node (lf 936845489248256136) (lf 14027399367) (lf 3522847) (lf 936845489248256136)) (node (lf 123705863954589) (lf 8855446076609772716176) (lf 126453501706256) (lf 123705863954589)) (node (lf 8633913991695816810658) (lf 1013430876934635680) (lf 15704809578) (lf 8633913991695816810658))) (node (node (lf 11208417415) (lf 136902151184567) (lf 991287) (lf 15704342614)) (node (lf 47830836387863) (lf 14027432139) (lf 3506497) (lf 47830836387863)) (node (lf 7084274890716363292816) (lf 14832803989) (lf 131951596797976) (lf 7084274890716363292816)) (node (lf 96768768688294) (lf 127558852821158) (lf 133052584837166) (lf 96768768688294))) (node (node (lf 25840603766799) (lf 1441187618644951072) (lf 136905574121656) (lf 136354475212896)) (node (lf 7969822190145161576584) (lf 114363102478478) (lf 3473761) (lf 7969822190145161576584)) (node (lf 1876137) (lf 136903762026649) (lf 16107405424) (lf 1876137)) (node (lf 132504104607919) (lf 1630361895557480490) (lf 12482953274) (lf 132504104607919))) (node (node (lf 113811198697611) (lf 1745097) (lf 139104664527069) (lf 136355548954736)) (node (lf 87971601760398) (lf 123709085573321) (lf 3449251) (lf 87971601760398)) (node (lf 8486285992611741450374) (lf 139103053717661) (lf 131951999451166) (lf 8486285992611741450374)) (node (lf 100617462112403) (lf 8855504637150434525356) (lf 128655746220096) (lf 100617462112403)))) (node (node (node (lf 1597587) (lf 101167352135830) (lf 1099011914909499570) (lf 123159127523406)) (node (lf 679955) (lf 14564335817) (lf 3260709) (lf 679955)) (node (lf 123705863954577) (lf 133604958691475) (lf 136349106503696) (lf 123705863954577)) (node (lf 11879686315) (lf 8929260084949279064226) (lf 16241680498) (lf 11879686315))) (node (node (lf 13745036271623) (lf 136902151184565) (lf 843863) (lf 2064470)) (node (lf 100615985504407) (lf 15906513101) (lf 3342661) (lf 100615985504407)) (node (lf 319523) (lf 5839052823) (lf 10604478494) (lf 319523)) (node (lf 1450033) (lf 1908841) (lf 113261912113206) (lf 1450033))) (node (node (lf 43433863667727) (lf 12953452704) (lf 2072811) (lf 16241279077)) (node (lf 10738704532) (lf 62127843434573) (lf 3309929) (lf 10738704532)) (node (lf 1026919682631073954) (lf 136903761928345) (lf 10940039198) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 15772442795) (lf 128655343566906) (lf 132503030833297))) (node (node (lf 113811198828687) (lf 1876181) (lf 3293443) (lf 16913465464)) (node (lf 35736342749209) (lf 123709085573265) (lf 83572547584016) (lf 35736342749209)) (node (lf 11342766217) (lf 1585320401323098192) (lf 11678277678) (lf 11342766217)) (node (lf 133602945163411) (lf 1657386792527921232) (lf 16913006656) (lf 133602945163411)))) (node (node (node (lf 2617434119) (lf 1515577) (lf 139104933028053) (lf 133054732320846)) (node (lf 86321931657363) (lf 58829979639883) (lf 3359023) (lf 86321931657363)) (node (lf 123705863938201) (lf 14564368595) (lf 10939990040) (lf 123705863938201)) (node (lf 1433647) (lf 1876195) (lf 2064547) (lf 1433647))) (node (node (lf 900812294115631238) (lf 136902151184537) (lf 8121032793) (lf 133055537627226)) (node (lf 711652314142883974) (lf 1504246261309063182) (lf 3457359) (lf 711652314142883974)) (node (lf 1466531) (lf 48934106603545) (lf 12886179904) (lf 1466531)) (node (lf 62126769446929) (lf 132506789404841) (lf 126456051843126) (lf 62126769446929))) (node (node (lf 87420906365063) (lf 1630403) (lf 1990875) (lf 2064613)) (node (lf 14765236372) (lf 62127843434513) (lf 3342701) (lf 14765236372)) (node (lf 127005338443943) (lf 1810525) (lf 105563719991326) (lf 127005338443943)) (node (lf 132504104607889) (lf 1639370194860933196) (lf 16912957498) (lf 132504104607889))) (node (node (lf 82209907429036952849072136) (lf 98531217785703672605851654) (lf 3547567) (lf 82209907429036952849072136)) (node (lf 53330676293663) (lf 132505178579089) (lf 95667175669776) (lf 53330676293663)) (node (lf 15637881001) (lf 1585320401054597152) (lf 1597603) (lf 15637881001)) (node (lf 12148170901) (lf 132507057856721) (lf 14631329882) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 1098979476296319124) (lf 132506990543024) (lf 16107724912)) (node (lf 114910844690577) (lf 7047028807) (lf 3440927) (lf 114910844690577)) (node (lf 88521357631641) (lf 8855378520966094717072) (lf 113259361976336) (lf 88521357631641)) (node (lf 102815948431499) (lf 123709823844512) (lf 15033720928) (lf 102815948431499))) (node (node (lf 10134610055) (lf 136901614297269) (lf 991347) (lf 827478)) (node (lf 954848893111279762) (lf 129206509461643) (lf 3277117) (lf 954848893111279762)) (node (lf 123705863905425) (lf 16443449557) (lf 10201251864) (lf 123705863905425)) (node (lf 97318524510375) (lf 128108608643239) (lf 123156980039726) (lf 97318524510375))) (node (node (lf 111062084075659) (lf 2588730) (lf 136905641107641) (lf 128657893703776)) (node (lf 7969714099905612644488) (lf 113813078204559) (lf 3539287) (lf 7969714099905612644488)) (node (lf 1482915) (lf 66526963769369) (lf 15033663584) (lf 1482915)) (node (lf 97318524493969) (lf 8855486620552901755048) (lf 105565599039546) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 11953940565911115726914) (lf 1135040162709586106) (lf 136355146301546)) (node (lf 87971601760398) (lf 123709085573325) (lf 3506545) (lf 87971601760398)) (node (lf 127005338427527) (lf 139103322218701) (lf 15369224222) (lf 127005338427527)) (node (lf 8855301943827497287824) (lf 139104396091565) (lf 123158187999296) (lf 8855301943827497287824)))) (node (node (node (lf 1335435) (lf 101717107859607) (lf 16443662515) (lf 2064579)) (node (lf 7674638256168252850312) (lf 14564270279) (lf 3178789) (lf 7674638256168252850312)) (node (lf 88521357598865) (lf 1728595) (lf 128652524994576) (lf 88521357598865)) (node (lf 8633859947400709554314) (lf 1859683) (lf 16107044899) (lf 8633859947400709554314))) (node (node (lf 13355901063) (lf 136901614297257) (lf 942183) (lf 16107044950)) (node (lf 87421443301523) (lf 14832738507) (lf 3522881) (lf 87421443301523)) (node (lf 8264866511433774596240) (lf 16443416725) (lf 133051108442136) (lf 8264866511433774596240)) (node (lf 96768768688270) (lf 1044962122311188646) (lf 16912859182) (lf 96768768688270))) (node (node (lf 43432789811215) (lf 106115288670369) (lf 136905573990584) (lf 16913268832)) (node (lf 7969822190145161560200) (lf 114363102445710) (lf 3490145) (lf 7969822190145161560200)) (node (lf 1482925) (lf 136904298930377) (lf 16241623154) (lf 1482925)) (node (lf 132503030849681) (lf 15906726115) (lf 123157785346106) (lf 132503030849681))) (node (node (lf 96217938911367) (lf 1876169) (lf 139104597410012) (lf 16913399920)) (node (lf 10671538318) (lf 132505178595529) (lf 3187075) (lf 10671538318)) (node (lf 8486322021408760414342) (lf 139103053652125) (lf 133051511095326) (lf 8486322021408760414342)) (node (lf 133602945179827) (lf 9298226494919463764140) (lf 131954281152576) (lf 133602945179827)))) (node (node (node (lf 873787397950750854) (lf 828762948696850582) (lf 139104933028083) (lf 15369617486)) (node (lf 12013723795) (lf 15638077641) (lf 3309861) (lf 12013723795)) (node (lf 123708011454623) (lf 981901281160872082) (lf 16912613392) (lf 123708011454623)) (node (lf 15906218155) (lf 8929278099347788546210) (lf 16643981347) (lf 15906218155))) (node (node (lf 84122371432583) (lf 136901614280857) (lf 843831) (lf 123159932829786)) (node (lf 100615582834823) (lf 15906611405) (lf 3293511) (lf 100615582834823)) (node (lf 352291) (lf 12617969311018801217558) (lf 1335452) (lf 352291)) (node (lf 35737416622097) (lf 13282196222757368004680) (lf 12214517814) (lf 35737416622097))) (node (node (lf 87420906365067) (lf 106115221553312) (lf 2072795) (lf 16242221170)) (node (lf 120957017759892) (lf 62127843434569) (lf 3342697) (lf 120957017759892)) (node (lf 1368103) (lf 1008925627771322520) (lf 95668115193886) (lf 1368103)) (node (lf 106114751733905) (lf 129207851638955) (lf 131953878499386) (lf 106114751733905))) (node (node (lf 6420178585566483398790) (lf 1026937276964864194) (lf 3350935) (lf 6420178585566483398790)) (node (lf 53328528793625) (lf 132505178595473) (lf 10470162448) (lf 53328528793625)) (node (lf 15637749927) (lf 12986944727638820388896) (lf 12215148598) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 1657386792527921200) (lf 13826023502) (lf 8929061900174174208146)))) (node (node (node (lf 4764917767) (lf 66524816023577) (lf 139104933028021) (lf 136353267253326)) (node (lf 99516339658901) (lf 12175328519691929477186) (lf 3457327) (lf 99516339658901)) (node (lf 106113677893777) (lf 14832804051) (lf 100065759117336) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 1908965) (lf 105564793733166) (lf 1360113478899417126))) (node (node (lf 900812294652502150) (lf 136901614182553) (lf 8121032761) (lf 136354072559706)) (node (lf 1253401) (lf 1504246261309030414) (lf 3490127) (lf 1253401)) (node (lf 1859747) (lf 53332287348809) (lf 1597596) (lf 1859747)) (node (lf 106114751783085) (lf 136904835915977) (lf 131953610063926) (lf 106114751783085))) (node (node (lf 96216999387271) (lf 1663171) (lf 1990843) (lf 133056342933606)) (node (lf 120957017759892) (lf 62128917192781) (lf 3285391) (lf 120957017759892)) (node (lf 100616656707719) (lf 139103322218715) (lf 13087522846) (lf 100616656707719)) (node (lf 7084346957107568115856) (lf 139104396091627) (lf 13087801408) (lf 7084346957107568115856))) (node (node (lf 88520417992841) (lf 127007486189767) (lf 3293453) (lf 88520417992841)) (node (lf 35736342700049) (lf 132506252353737) (lf 100065222246416) (lf 35736342700049)) (node (lf 1400875) (lf 123709890961617) (lf 13825761358) (lf 1400875)) (node (lf 16443154611) (lf 132507057856689) (lf 15033983072) (lf 16443154611))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 132506722107568) (lf 16241279043)) (node (lf 792721505079378056) (lf 4899528713) (lf 3473695) (lf 792721505079378056)) (node (lf 88521357631633) (lf 8855446076609906966672) (lf 9664380944) (lf 88521357631633)) (node (lf 102816082649227) (lf 123709823778976) (lf 1876131) (lf 102816082649227))) (node (node (lf 11208351879) (lf 106115288719529) (lf 991335) (lf 1876054)) (node (lf 954862087250813074) (lf 8634058123378647646346) (lf 3375425) (lf 954862087250813074)) (node (lf 123708011454617) (lf 14564368533) (lf 123155503644696) (lf 123708011454617)) (node (lf 97318524477583) (lf 128108608413863) (lf 15369355310) (lf 97318524477583))) (node (node (lf 2195532) (lf 2588736) (lf 136904835801273) (lf 131956428636256)) (node (lf 7969822190145161576596) (lf 114363102478534) (lf 3318163) (lf 7969822190145161576596)) (node (lf 1417385) (lf 136904298930389) (lf 1876124) (lf 1417385)) (node (lf 132503030849705) (lf 9150666052578913616040) (lf 13087752250) (lf 132503030849705))) (node (node (lf 96217938911371) (lf 1646787) (lf 16980549853) (lf 16913350762)) (node (lf 10738720918) (lf 132505178595533) (lf 3539313) (lf 10738720918)) (node (lf 127005875298439) (lf 123709890863261) (lf 126454441230366) (lf 127005875298439)) (node (lf 8855301943827363070096) (lf 132507057627309) (lf 15369502784) (lf 8855301943827363070096)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 134706483716275) (lf 13825130574)) (node (lf 1204243) (lf 15638012103) (lf 3195173) (lf 1204243)) (node (lf 123705863954585) (lf 50033618231379) (lf 131951059927056) (lf 123705863954585)) (node (lf 8633913990596238000266) (lf 133606435250403) (lf 16107462768) (lf 8633913990596238000266))) (node (node (lf 13356032135) (lf 136901614297241) (lf 942167) (lf 16241279062)) (node (lf 100615582834835) (lf 15906480331) (lf 3547567) (lf 100615582834835)) (node (lf 8265006124671624741008) (lf 5973401671) (lf 136349643374616) (lf 8265006124671624741008)) (node (lf 96768768655502) (lf 127558852591782) (lf 105565330604086) (lf 96768768655502))) (node (node (lf 43433863553039) (lf 12953518256) (lf 136904768684216) (lf 15436914790)) (node (lf 6107160595) (lf 113813011087502) (lf 3514795) (lf 6107160595)) (node (lf 1876141) (lf 123709622395033) (lf 16644276344) (lf 1876141)) (node (lf 106114751766673) (lf 15906726091) (lf 15369453626) (lf 106114751766673))) (node (node (lf 113810124955783) (lf 1745101) (lf 3162371) (lf 136355683172466)) (node (lf 1318945) (lf 114912858284177) (lf 3219847) (lf 1318945)) (node (lf 11879653543) (lf 9298167940976811344076) (lf 136350046027806) (lf 11879653543)) (node (lf 102816619585683) (lf 9298240007367613317292) (lf 133053792796736) (lf 102816619585683)))) (node (node (node (lf 1543577607) (lf 101167352037526) (lf 136905641320661) (lf 128656685744206)) (node (lf 14161207443) (lf 15638143177) (lf 3326245) (lf 14161207443)) (node (lf 88521223381137) (lf 1089987672217763986) (lf 10470227992) (lf 88521223381137)) (node (lf 15906250925) (lf 860261) (lf 16644333688) (lf 15906250925))) (node (node (lf 110511187435657) (lf 106115288604825) (lf 712759) (lf 128657491050586)) (node (lf 100615985488019) (lf 1062970472298815690) (lf 3342667) (lf 100615985488019)) (node (lf 1368227) (lf 1777753) (lf 12215091254) (lf 1368227)) (node (lf 62126769446959) (lf 136905372803303) (lf 123157516910646) (lf 62126769446959))) (node (node (lf 96216999387275) (lf 581699) (lf 2072763) (lf 16644874360)) (node (lf 120957017759892) (lf 62128917192783) (lf 3359083) (lf 120957017759892)) (node (lf 10847144912192639614982) (lf 1117012018828214424) (lf 100066161770526) (lf 10847144912192639614982)) (node (lf 132504104607913) (lf 1062978719843958954) (lf 133053390143546) (lf 132504104607913))) (node (node (lf 7600842263877932630150) (lf 1630279) (lf 3482023) (lf 7600842263877932630150)) (node (lf 35736342749201) (lf 132506252353741) (lf 86871082516496) (lf 35736342749201)) (node (lf 12416589993) (lf 1585320401323098144) (lf 12483584058) (lf 12416589993)) (node (lf 8929061901273685835922) (lf 1657386792527724592) (lf 704579) (lf 8929061901273685835922)))) (node (node (node (lf 9597689991) (lf 1405189058262908952) (lf 136905641074869) (lf 16913121358)) (node (lf 117108525703317) (lf 113813212455051) (lf 3506479) (lf 117108525703317)) (node (lf 123705863938193) (lf 16443416787) (lf 102264782405656) (lf 123705863938193)) (node (lf 1360113478899417102) (lf 1941733) (lf 13087653934) (lf 1360113478899417102))) (node (node (lf 11476787339) (lf 9150449853405299277976) (lf 8120901689) (lf 16913219674)) (node (lf 119307817394327) (lf 1504245711217672206) (lf 3539279) (lf 119307817394327)) (node (lf 19596607522) (lf 66526963769431) (lf 13825704014) (lf 19596607522)) (node (lf 97318524526737) (lf 136904835915945) (lf 133053121708086) (lf 97318524526737))) (node (node (lf 113809185431687) (lf 1728707) (lf 1925339) (lf 136354877866086)) (node (lf 1302559) (lf 62127843418129) (lf 3375473) (lf 1302559)) (node (lf 127005875314855) (lf 123709890977949) (lf 113260301500446) (lf 127005875314855)) (node (lf 8855301943827497320616) (lf 132507057873101) (lf 113262583201856) (lf 8855301943827497320616))) (node (node (lf 97317584773263) (lf 127007486173319) (lf 3457297) (lf 97317584773263)) (node (lf 53328528744465) (lf 123709085524113) (lf 102264245534736) (lf 53328528744465)) (node (lf 58827831894059) (lf 123709890961569) (lf 704547) (lf 58827831894059)) (node (lf 12416622741) (lf 132506789224625) (lf 1876163) (lf 12416622741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169628481b90b49 0x16721ccc39907b5 0x14021edc1b90376 0xf6e1ed84fb036e) (w 0xb2a27dc29304e9 0x18c22cec2cf0516 0x13c424146758866 0x19de27884a68907)) (q (w 0x19e603282e90595 0x92c256c47b0959 0x92c23c84aa8cf7 0x13c424d467d8912) (w 0x19fe07d837a8937 0x1a0607084830991 0x18e42ea80d10ad5 0x1a160ba83c68d07))) (q (q (w 0x1a1e16682ab09f5 0xbbe17482ef04e9 0x122a24ac495027d 0x126c26f448b88f6) (w 0x1a2e0db824a8d13 0x1a3624e84e3090d 0x18d631a80d10ac5 0xdea347c0d10add)) (q (w 0x18a2348c2e301fe 0x197a349c4270852 0x170233ac6930cea 0x16d2349c429086e) (w 0x1a4e34986310856 0x1ac02c81e50331 0x1a1c1674695807e 0x3434a81528d0f)))) (q (q (q (w 0x109c21585ba8d2b 0x170421a865e884f 0x67a213c4270cbf 0x15542ac869782fe) (w 0x3ec07b85088aab 0x1a6e1ee84008d33 0x16d234ec1630755 0x3a234fc0e70166)) (q (w 0x160400a46a180e6 0x133c26646a38bf2 0x12ea353c4ab0d4b 0x75c12a44bb89c6) (w 0x127c26784bc8d53 0x17ec2c18014897b 0x166c30680148b07 0x17742bc80148bf7))) (q (q (w 0x16142fe80148af3 0x171c2bb80148b0b 0xd941b082748aef 0x127623b849c86c3) (w 0x171e2c280690c25 0x522eec2e504e9 0x130a2c3c2750b0e 0x13c426044c389d6)) (q (w 0x18cc214867289d7 0xfe423d84e68bfb 0x16c42ba80148ce7 0x11ee23d84a08aeb) (w 0x862355c4370b85 0x13ac26446ad82c6 0x11e623c84888d5f 0x123a244c6770981))))) (q (q (q (q (w 0x130609f84a309de 0x19de31184290c95 0x6b2358c06901d1 0x16040a946b380e6) (w 0x166c0a945818c4e 0x10a42ec459b8cb6 0x10a42b7465b8b96 0x11d424b46b58ac2)) (q (w 0x19c0744475827e 0x1ade20a844c892f 0x68435cc49b0991 0x1af603980ec8d77) (w 0x1afe2f0842f0bdd 0x12e2360c1cb049d 0x1b0e26484b989e2 0x18a2362c4150891))) (q (q (w 0x94a363c62d076e 0x49c12846c983a2 0x10403a41278452 0xa0a365c2cd058e) (w 0xab413a46cd84b6 0x1b3e1c382c704ba 0x58c1d746d185ca 0x1b560b181b08da7)) (q (w 0xb3416582830086 0x61c0d846d780d6 0x96c13083b08db3 0x19f633e80e08db7) (w 0x52260c4c1043d 0x522b9c5730b3e 0x3822bec5f50afa 0x5aa36ec1a10d1a)))) (q (q (q (w 0x10340fa416b826e 0x10b4317440d83fa 0xe8422546df8866 0x7bc10946e1873a) (w 0xa5c20346e3815e 0xaac18546e58526 0x1b9e16682cf0526 0xfba374c47709c1)) (q (w 0xc2a1f7c39f0566 0x135a375c26b04de 0x64c0f344d789e2 0x1bb613f82cc89e3) (w 0xfd2377c1b50495 0x5dc0ee46898d12 0x1bce1cf83ec8de3 0x424684ed08dd))) (q (q (w 0x11bc00046f5827e 0xa2c366446f88e2 0x63a238c2cf0596 0x75c12746f78326) (w 0x1bee17682748df3 0xe4e09e839b0725 0xb3a37ec06f01d5 0x11dc25442a18542)) (q (w 0x2cc073447789c2 0x1a26344819e89c3 0x93a37fc16f0359 0x4540734701844e) (w 0x1c1617883828e07 0x6dc2d481b50a1d 0xc8c13a45a98336 0x1c2603982ca8e0f)))))) (q (q (q (q (q (w 0x9d2385c14d03cd 0x804211470d869a 0x78a387c449089e 0x6c20f1c1e5028e) (w 0xbac2ee41e58312 0x1c4603982ce8bbb 0x39a250c6730941 0x146c00a4673816e)) (q (w 0x154074451b8a46 0x5060a080148a47 0xe12389c2fd04e9 0xd5c38ac3890562) (w 0x94238bc26904de 0xa4c1c247198456 0x44c074471b870e 0xe6c1c8471d80aa))) (q (q (w 0x1c7e14682808723 0x1392390c2e306f5 0xa2c1d744cf899e 0xad41f64723852a) (w 0x1c960eb840287db 0x8e01182910079 0x94201ec3b7080d 0xd2413a42918232)) (q (w 0xd1c3864727869e 0x1c4e17b87128e1b 0x101c200819707d9 0x1bfe37f81b087db) (w 0xeaa266c4cf0999 0x992267c15f0776 0x1a407644b38966 0xfee1fd84488e53)))) (q (q (q (w 0x1cae1658029058d 0x5aa141c2c70506 0x1cb610882130056 0x113a1fdc3fb0705) (w 0x1cbe1df83ab02e2 0xefc398c15f0755 0xeac01782808e67 0x9fc1d847358752)) (q (w 0xea434283b08e6f 0x1ce61db84488d0b 0xf1239dc0270599 0x12c4132417582ea) (w 0xe1c191838884cb 0x1cf61db84008963 0xe4a39fc22b0899 0x4f41c8439384c2))) (q (q (w 0x7d609d81f48723 0xc520b4c13702d1 0xe84210431584be 0x108e1d084228843) (w 0xa021cac13d0729 0x4e40c5428184b6 0x63e09c818e8317 0xc5a0c6c1390319)) (q (w 0x97c18c431784be 0x5b609b816c8633 0x6420fbc13b03ed 0x97415341918272) (w 0xfae1cf83ea854f 0xf1a1e2c39d0789 0xe7c1f443c7873a 0x103609d840c87d3))))) (q (q (q (q (w 0x1c7a37bc1390ded 0x96414e471f84b6 0xa761cb83b484b3 0x9ea0abc13302ad) (w 0x19c0f2425784ae 0xed600786d684f7 0x2368c2690da1 0x123409f400188e6)) (q (w 0x1236247813e88e7 0x4fa247c491027d 0x138c23f413f8926 0x1206257848088ff) (w 0x1232248c4ed0931 0x13a4247448d89de 0x4fe26e813e891f 0x12d223ec4c708f9))) (q (q (w 0x131c0004493898e 0x99626382648003 0x5209bc1370029 0x4f400a4145828a) (w 0x4e609c8014827b 0x5209dc13b0029 0x154c00a41438286 0x12be2c480148933)) (q (w 0x5225ac5930029 0x14d400a44c78b1e 0x138e2cb801489bb 0x52274c58b0029) (w 0x1c0a9401589f2 0x360068152800f 0x54a008c01102a5 0x9841c841538af6)))) (q (q (q (w 0xe561cd83948723 0x54a09ec2610279 0x157424c41538bfe 0x12be30084ae8933) (w 0x131a25ac6090969 0x14f426e44c78c0a 0x138e30584e289bb 0x52274c60309d1)) (q (w 0xc1da40158a06 0x9c613886d0876b 0x13b600680070275 0xa9a277c04901d1) (w 0x13e616682c70082 0x100420381970de5 0x14d620b87388a07 0x14f605c80b70279))) (q (q (w 0xe1a2a9c0970629 0x15761b382f9023e 0x3400880070ae5 0x7cc05b82128ae7) (w 0xfb61db83ec8af7 0xb322c4c16f0421 0x104001858b8d9a 0x134e13284d28083)) (q (w 0xfe22c7c05b01d5 0xa422c9c24b08ee 0x169c2b945978452 0xdac1b682748ae7) (w 0xa3c145840086d7 0x101414a840286db 0x17fe23a84d48b4f 0xeaa300c0b10b1d))))))) (q (q (q (q (q (q (w 0x1a6a305c3b1051e 0xe1a34dc293052e 0xee428146d18e26 0x7c410846d784d2) (w 0x134e269829c8e83 0x5a23a1c22b049d 0x5a61d583a9005e 0x86410b81f903e9)) (q (w 0x1d1e05c81670e8b 0x1d262d5842f0b45 0x9d23a5c21b0495 0xef41d4474d8782) (w 0xea414687348e9f 0x1d2e256874a8ea3 0x1d4e1a9834b04e9 0x1ce43aac3290e1d))) (q (q (w 0xac427d4757876e 0xf0438744fb8646 0xf7c200475984d6 0x1d761db87508eb7) (w 0x1d7e20e82250895 0x113a3b0c2250899 0x1d961df8763845a 0xf0c2018177089d)) (q (w 0x3bc06c476787ba 0x1dae016871e8ed3 0x1d823adc7130eb5 0xa4c36b47618832) (w 0x1db60f8872c8daf 0x1dbe031810701d1 0x9d23b8c1790789 0xc7c13a43df87be)))) (q (q (q (w 0xf0c1db816a8ee7 0x1dde34083788eeb 0xb2a3bcc4cd07ed 0x474128477b807e) (w 0x1c1e15687068efb 0x1d263a484510b59 0x10023bfc2a50595 0xb9c37d4781855e)) (q (w 0x19ee33d84d08df7 0xdea3c0c7810a05 0x1e161f98783899a 0x1cda3c3c33f06f5) (w 0x9fc1d7473782ce 0xc9c06a478982ce 0xefc11e844e8f17 0x1d3e13e874e847b))) (q (q (w 0x1c84266c4cd07f1 0x1a6c27c478d85c6 0x113234dc269051a 0xca413a478f883a) (w 0xe1c1a683608f23 0xad420047938712 0xb94386479584ea 0x1e6619284228f2f)) (q (w 0x1de4390479b8896 0x18c075477985c6 0x1e7e1d983f88f3b 0x1e860158097026d) (w 0x1e8e1b3836304e9 0x342ba47a58706 0x1e9e00385b90022 0x6b202ec05d035d))))) (q (q (q (q (w 0x36c09847a98382 0x1eb618d83148f57 0x6c233fc4c90cfd 0x1c323d7c1af0dee) (w 0x6ba3adc3470eb6 0xc6c2a941cd839a 0x1ec615582a68aa7 0x1e9a361c6c30575)) (q (w 0xbcc1c347a78b72 0x1ed60e782528f67 0x8c611882370f4d 0x68211bc7550891) (w 0x25409d44a18942 0x1ec63d882cc8eab 0x58c10b47b78e22 0xd6615883588f73))) (q (q (w 0x1eee09c81370361 0x1c4612d825d0e21 0x31a3dec1cb0261 0x7d410947bf8136) (w 0x1d140b5814902e2 0x1f0e0fe844a8f83 0x195a3e2c1b909fd 0xac418547c78dc2)) (q (w 0x1f2e23d819c8f93 0x1f363e080270e89 0xec23e7c03f0321 0x15123e8c0270052) (w 0x2e43aa47d38212 0x36a3eac2170422 0xa3c16647d7814e 0xeaa176c2ed0a06)))) (q (q (q (w 0x5540ce4503876e 0x1f6e0b7824e8fb3 0xe141c483630bb9 0x1f7e03786ec8fbb) (w 0x1b321efc6e507bd 0xa34366428f851e 0x1f8e1e084008fc3 0x13da344c1b70d11)) (q (w 0x14123f2c04f00a6 0x1f963f2855f0096 0x1e123f3c2db07f1 0x3e4280478585ae) (w 0x193a3f4c5e50ab6 0x10cc31947eb886a 0x14440e485ee8fdb 0x3400384b48fdf))) (q (q (w 0x6f400347f18caa 0x6f427647f38386 0x1c2bb47f58386 0x3aa2bbc5cf001a) (w 0x4dc0d547f780da 0x54c00680070272 0x15de00885768ff3 0x12623fcc0110ff1)) (q (w 0x1fee2b28007001a 0x1fea3fec1930485 0x15e23fdc5650022 0xacc37947ff80da) (w 0x1ffa379c403080e 0x1b409c47ff80ce 0x7040d581af0302 0xc613f80309003)))))) (q (q (q (q (q (w 0xec2401c60b0501 0x5c40d54805871e 0xc7418a480782ee 0x6c40c187ae9013) (w 0xb6417186189017 0x203638984068c33 0x52407c3dd0805 0x2046036806100ce)) (q (w 0x154203bc07701d9 0x11840c648138212 0x27604e80d2831b 0x1c6c134826b06e1) (w 0x11741ca83aa86e3 0xbfc13a481588c2 0xac0d742f985f2 0x11641c94817804a))) (q (q (w 0xa5c0ba439387ae 0x113a1ebc44b089a 0x108c192826b02ea 0x9a4184481987ae) (w 0xb5c1bc4307860e 0x6bc01f818e8613 0x5c40a388071037 0xdc062414782ee)) (q (w 0x207e217856c903b 0xe0a410c3b70805 0xfec23648238e26 0x114440f43fb86c2) (w 0xc0413a481f8ac2 0x5ec14b83c6904b 0xefc1d54827888e 0xbcc03282ca9053)))) (q (q (q (w 0x20b61b5846c9057 0x942417c22b0421 0x8ac22748318442 0xcfc1a185269067) (w 0x14bc1a0864a8687 0xd1429243438686 0x89c12a48358c46 0xe1414a8790906f)) (q (w 0x6b23c8c3890e2a 0x20e614a83c507fe 0x20ee135826f0609 0x1c3e11b870f0706) (w 0x20d61a188350c61 0x192241ec1fd0421 0x93a41fc52d0682 0xfc0d54841837a))) (q (q (w 0x84404a81f4807f 0xfc0d74843842e 0x75c0e887fa807f 0x211622c856c8ff7) (w 0xc941ef4847884a 0xf7e22786f30896 0xa3e14788390599 0x1672176c26905d9)) (q (w 0x1122379c269054e 0xe84139839d06aa 0x40c2b1427384da 0x1e9a34cc69909ee) (w 0x16ca41cc1d703a2 0x1e9a2d9c5bd05ae 0x15d22dec1cf03aa 0xd52058c0ad0162))))) (q (q (q (q (w 0xe52134c26904de 0x97c3d0439584c2 0x5d61ce81748f43 0x1fa2118c2290461) (w 0x97438346998d32 0x2c605980b08e0f 0x1d62276c01109d9 0xa4c34d475984da)) (q (w 0x9c613782708d37 0x1e423a3c0050e8d 0x1b841eb4791873a 0x1fa60a7882c87af) (w 0x1eda276c15309d9 0x1bfc14747b780e6 0x15de2e78576851f 0x63a2e7c221049d))) (q (q (w 0x1bfe0d5803f032a 0x20b611382210ff1 0x212611382210ae5 0x212e0fa800502d5) (w 0x21361ce839f0805 0x862427c16307ad 0x1b32428c0b703e6 0x11c2379c7b70de6)) (q (w 0x213c10b47b78086 0x21561e9839490a7 0xf1e1d5860b078d 0x94242bc707070d) (w 0x17fc14e48598212 0x216e1ca83a88bff 0x21763ea8161026d 0x217e05b80b90f75)))) (q (q (q (w 0x218603987110d7a 0x218e22581fd0425 0x7b420c884f0421 0x219e00887ba90cb) (w 0x70c0a987f3001a 0x442714869837a 0x195c271c007001a 0x21ae22885f28caf)) (q (w 0x11c2401c8030761 0x79a436c003054a 0x10bc311486f8e66 0x1bac1aa48718c92) (w 0xf2e14d83ca90e7 0x90a43ac1d10e85 0x1c020c6c00b031a 0x5bc3a0470183ae))) (q (q (w 0xfa40cc47418eda 0x34008813c8edb 0x13b243bc39b000e 0x4409b487983d2) (w 0x21f60a9800d10f7 0x21fe28882db0c35 0x85a440c02f0599 0x21e41094883805a)) (q (w 0xe52442c02b02ba 0x7bc121488788c2 0x106c191844c9113 0x9c01282169117) (w 0xa54149844e911b 0x223e1a880ba852b 0x22460f881e90845 0x13da449c1610361)))))))) (q (q (q (q (q (q (q (w 0x5e41e348958372 0x22660b18210912f 0x84c10b815f10f1 0x227605f80ba9137) (w 0xf0c3cdc79b1065 0x112c3cc844e913f 0x89411688769143 0x2dc05c851a9147)) (q (w 0x34008851a914b 0x14a629480070a52 0x13a2199c33301c1 0x1944008800d000e) (w 0x44003813889d3 0x34003857c8ca3 0x112a30ac6150022 0x1b0c1ba43fd87fa))) (q (q (w 0x15f416c804f0536 0xcdc1bf82c70b0a 0x1134301858307fe 0x114c22a835b0896) (w 0x167c00a83fd08da 0x96c007801304ba 0x15221bac0ef0012 0x10b42dd457d886a)) (q (w 0x8422bec57d0b7e 0x304052458383d6 0x1dd42c140a5840a 0x4b2102c0050022) (w 0x167e3ea8217016a 0x17422a1c0d10a85 0x207c2a185d7085a 0x22342cf802b01da)))) (q (q (q (w 0x15f410284dd03b6 0xdac1db845508a2 0x10e43e3844b0782 0x1be40ed81d106ea) (w 0x944236844d06fe 0x8163608457049e 0x167e3e080bf06a9 0x342cf81f70149)) (q (w 0xdac10280030016 0x11341e083b706fe 0x11b444587c70896 0xdd421c845708a2) (w 0x93c0ed81d104a2 0x93c1fe86c10df2 0x10c41088838814b 0x1fc40e88153026e))) (q (q (w 0x13b4008800d000e 0x2941d08415083a 0x29612781d10df2 0x15d20fbc4150895) (w 0x3c00984b50862 0xf0422383fb0012 0x816228839d0886 0x1124236837d0801)) (q (w 0x100c126838486eb 0x8141ba844508ce 0x208a102c0a50456 0x1c34224841b08d6) (w 0xf940a9839f07c6 0x2941198239040a 0x110c1e083fa86eb 0xf8c0a9870d06ea))))) (q (q (q (q (w 0x8cc102839f07ca 0x1e9a102c0a50472 0x1c25a822b0862 0xe7c228800d0022) (w 0x29411c823307ca 0x1e9c21a84ae86eb 0x29411982390456 0x8ac21a87a686fb)) (q (w 0x193c05282330472 0x8e4119837d000e 0x1fac006437d814a 0x8e411587a706fa) (w 0x421bec0a50466 0x8cc3d3837d0fd6 0xdf6052822b0472 0x66c1be83b702d1))) (q (q (w 0x8cc11c88770456 0x21343fc437d814a 0x8cc1be85730396 0x4b21bec0a50472) (w 0x6bc040830300e6 0x14009816d0fd2 0x2400784ae8103 0x169c36f85490fd2)) (q (w 0x1d2415882530102 0x101422183b708da 0x8ec11584030b4e 0x74410280a50472) (w 0x2061ba837d08a2 0x4b631784310b69 0x186a0b6c4430805 0x34431d4205809e)))) (q (q (q (w 0x6421bfc5d70473 0x15f43f48199001e 0x119c20185a7076e 0x294115845708a6) (w 0xdd41be845103a2 0x11b2040c0810336 0xdf40e8808102da 0x1372040c0a506ea)) (q (w 0x44003832d01ba 0xe841008421001a 0x100c236824d03a2 0x5b622880810e4a) (w 0x138c11081690cbd 0x1c26e4191872a 0x109a1bac00d0022 0xdf6110816982d2))) (q (q (w 0x16121bac39506ea 0xfee0068011000e 0xff600884250fe1 0x6441ba80dd03fe) (w 0xe7c0bb824d0396 0x6441be83fc83ff 0xeac2134191872a 0xe540c8822702e2)) (q (w 0x153c084868e8323 0x16fa1bac63d0bb2 0xdd61ba84250856 0xdd21bec4250a59) (w 0x6461cf8191105a 0xdd631d84250c79 0x147c2ac80ab0b95 0x7fc0c88252873f)))))) (q (q (q (q (q (w 0x114c040816d07ca 0x5b6228845508ae 0xbf41b4854706c1 0x1fec06883748323) (w 0x15dc22884550102 0xfea0ffc1d108ae 0x1ae40cf42fd8c82 0xd6c1a284ef06e6)) (q (w 0x64417e434585a2 0x5fc0ff8657068a 0x13a40a985770a52 0x20411482211092) (w 0x6cc392845308ae 0x100c0e881cb049a 0x5a40b684690802 0x11a439284030396))) (q (q (w 0x114c1ca808102da 0x443f8416988a2 0x67c25e82ba82db 0x143402585688323) (w 0x21642a241ff82fe 0x153c212854c849b 0x5a442c84510102 0xbf6068856882d3)) (q (w 0x1a3a1a2c0d10ad9 0x17621a2c345084a 0xdd41a285d7084a 0x115c22a845102d2) (w 0xbd420341698102 0xdce0298680868b 0x19f21bac0530db9 0x18ba1fdc1b50096)))) (q (q (q (w 0x113a1fec431086e 0x10061a8844d0f22 0x10861d0839d0891 0xf6e2d483db0bd9) (w 0x18ca213c0d90a81 0x17e4313854106d6 0x11160258560886b 0x11260df81c50b01)) (q (w 0x210a233c0b5042d 0x58c44b44698812 0x640ab446b8d3a 0xdea00cc19d033e) (w 0xfce17083f30512 0x6225ec0d10c41 0x18ba00cc4730922 0x18c433a8425071e))) (q (q (w 0x138e02f86ec871f 0x200a274c06b0359 0x3442b044ef8fa2 0x151e15182ca8a53) (w 0x11322a4c3b70895 0x56c414457386a2 0x71c0e085808aef 0x167e17983888afb)) (q (w 0xe241c2836305f1 0x1f9a2d4c55d0e4e 0x8cc22645bb8376 0xbe41c445d18832) (w 0x193e17287268c07 0x12f232bc4510c65 0x195c09644bd88aa 0x195e1f28580825b))))) (q (q (q (q (w 0x197e36883470709 0xe141c3878b05f1 0xe1c1a482f88d1f 0x1f241654349870a) (w 0x203c0a3459d8b3a 0xe2232bc65702f6 0xd8c1b385dd0e1a 0xe241b3870c8d73)) (q (w 0x106c37d4367870e 0x602880008d87 0x189409f84a5048d 0x1252123c2490afe) (w 0x42c06c46d18002 0xe1237cc54106d2 0x1a340cf472586c2 0x89411685808d1b))) (q (q (w 0x101c1f3874c8e4f 0xbec41243e7880a 0x1a723a6c3e705f7 0x205c3aa47758766) (w 0x58c3dc8211007e 0xf5c0fe88188f17 0x1e9e212862e87af 0x1f26319863108a2)) (q (w 0x169c22187e90a81 0x1c9c2be86570806 0x169e09685f9044a 0x1b1c32bc4510dbd) (w 0x4b4316857d0ebe 0x12f625e85ca8afb 0x1e2c32bc6570c51 0x18b43e485a70afa)))) (q (q (q (w 0x15f6319812d0bf2 0xf1c2d3c4510729 0x19d4096814702c6 0x15f41f8863308a6) (w 0xe3c23546c78b46 0x168c2fc86750f16 0x11aa1c7c3f1025a 0xfc42fc878b0b4e)) (q (w 0x1b1c1c78675025a 0xe3e2d1857d0c66 0x1adc0fb82970ee1 0x1ba43ba83f888d7) (w 0x114425482e3072a 0x6cc224824b0a0e 0x10d423645a7825a 0xe5434e860b0886))) (q (q (w 0x58c2d386ff08a2 0x4b410d82250cae 0xf1414b844c886b 0x141a2d3c75f083a) (w 0x112419b83b30f1a 0xfc443286b703ee 0x13ec21344498366 0x11343aa83b5010a)) (q (w 0x1074016828103ce 0x1ccc30583b1029a 0x84422483951086 0x195c0b187b90f16) (w 0xfc41c78453086a 0x17e431385a30afa 0x18cc2f08623025a 0x5ee0bd8730871f))))))) (q (q (q (q (q (q (w 0x362213c4530c65 0x1b0c3f44435822e 0xf9439e836d0e6a 0xe5439983a90b02) (w 0x1d7c229854108a2 0x17e43138657076e 0xb2c307436d825a 0x1e1415982af0092)) (q (w 0x11b41ec83eb0d12 0xef4226836b066e 0x16043af841d0766 0x150422883950e66) (w 0x5fc2fc86270e4e 0xdb431686570c56 0xabe2e58623025a 0x1c841b584350a0d))) (q (q (w 0x106c19b828d06aa 0x92c10d844b089e 0x127c24d86a5094e 0xeac1d48155033a) (w 0x6dc31185f90c4e 0x14a21f5c36d0c5a 0x183c28382cd00c6 0xfe416882d705c6)) (q (w 0xe9c0ce849b09be 0x1154421862102aa 0xecc1de87e90886 0x4b431185f907d6) (w 0x5341b6862d036e 0x17fa1f5c5cb08a2 0x1a9426f83f507e6 0x210a1f9c49f0936)))) (q (q (q (w 0xecc1fa84e70e96 0xfcc0ce81550756 0x11441ca83eb07b2 0xe8c157814d0a82) (w 0x109c315817f0cae 0x10e41b6862d036e 0x15fc312838f0f92 0x1784311812d0b96)) (q (w 0x81c34f42af8c66 0xef41a9844e86db 0xdb42924353845e 0x3bc07d81010ac2) (w 0x1784311812d055e 0x34437c8560855f 0xabc31986210b96 0x210a157c63308aa))) (q (q (w 0x1f641d5436d82b2 0x1c341c2438f82fe 0xd26092834887d7 0x1cb21efc3df0805) (w 0xfce11583b70396 0x100e0da804f033d 0x109e214842f0cdd 0xd1221ac68106f5)) (q (w 0xccc15e43bb8776 0x6c2199c48b0972 0xb5c287444380e2 0xeba224c6190a0a) (w 0xca44484529877e 0xc8c14b83548afb 0x6b22c0c44d0896 0x14c07045a3837e))))) (q (q (q (q (w 0x6ba30cc0ab0bf3 0x1942315c1c502b2 0x1132328c153001a 0x153211ac41d046a) (w 0x86c3774657885e 0x5b632a816c8d13 0x1a7e0aa87cb09a1 0x1402363c1370421)) (q (w 0xc2237cc5df009e 0x1452184c2d7099a 0x3442ed44cd8096 0x150c29c46ff8c7e) (w 0x150e068863e8a73 0x210a31fc3b30f19 0x10a431e472782be 0x144e21485128e63))) (q (q (w 0x85a2f8c4290be1 0x92c0aa87718436 0xedc22747758342 0x144e28985068f0b) (w 0x1f26130825b0751 0xc232bc6570a81 0xd405a805f02ce 0x1aae35586328063)) (q (w 0x3320cac1951041 0x4ec36347cb8ea6 0x5ce0b982168d8f 0x11321ddc1d90775) (w 0x40c27a47d19122 0x109c3d386308fb3 0x1e9e423856e8c63 0x19723cfc4df0f3d)))) (q (q (q (w 0x18a636f8629085e 0x1f9e410865d88a2 0x32a3f4c4330cc1 0x1064225417382e6) (w 0x1fc61f1873c8fd7 0x190a328c1930ca1 0x174a321c649085a 0x3442af42fd85fa)) (q (w 0x174e0dc84f48abf 0x198a3fdc8950ad5 0x782331c5d502fe 0x1752407c149029a) (w 0x174c2a547c58f8a 0xbf617e86368a97 0x15c22e9c6350b99 0x15422a1c5db0a86))) (q (q (w 0x3d429046358522 0x40428c463781f6 0x12c340481781f6 0x10bc33485110d22) (w 0x10a429746818682 0x10a42a0481f8a4a 0x10a4307454f8a9e 0x4743da460f8c3a)) (q (w 0x175406886388c3b 0x188639886208c73 0x11a398c277075d 0x12c070482384c6) (w 0x14c41a08632904b 0x209605588249053 0x18ca354c2270d51 0x5fc333482d8fd2)))))) (q (q (q (q (q (w 0x18b4214866a9073 0x36419580a6908f 0x1f1c276432b81a6 0x10bc22d86709093) (w 0x114431846ff8dfe 0x1a043be865690cb 0x3d411580a508a2 0x1a0637f88650156)) (q (w 0x1a04217845d0ce1 0x18cc340c68108ae 0x14e606d85388dff 0x173a445c0db0aa1) (w 0x22a44ac14d03c2 0x218c3cd408b8046 0xb6428848978456 0x5f40cc42d98c36))) (q (q (w 0x176e41c85da914f 0x1d143e688810f81 0x1c9e0a487268f83 0x10d602982d70869) (w 0x1f361138149113d 0x340a9800710f5 0x8443ed872c9073 0x1bfc34084bc8fb7)) (q (w 0x15c425ec6ff08ae 0x1bfe3be85328d03 0x2254348869f1085 0x15ac0cd87fb09ee) (w 0x15a40bf80a50dfe 0x1c9c25e855908a6 0x1a46115868108a2 0x12f434883410ac1)))) (q (q (q (w 0x29423587428d23 0x10b42b640a58456 0x12f43488567014a 0x114434040a58d02) (w 0x159c212856c8acf 0x29625e80a50ade 0x15b42b3c42f0ac1 0x12f4052845d0adf)) (q (w 0x1aea25ec531014b 0x1a0602587210372 0x12f2348c1230e31 0xedc41944bd8c6a) (w 0x1b8440c88428c6b 0x1aee017816a8d3f 0x1bfe396884b1085 0x29425e82290a61))) (q (q (w 0x14bc228837c897b 0xdf625e8081014a 0x20ca3fdc4510979 0x68419b849b0f3e) (w 0x12c42181550d02 0x1094297468185c6 0x203c3fd852d0d02 0x1df407781b309e6)) (q (w 0x14640cd8251049e 0x2942cb837d0a56 0xdf4115881e86fb 0x1e32052c0a50b2e) (w 0x1fec32b437d8372 0x5e41d540a5814a 0x115c052452f82be 0x154442c80a5897a))))) (q (q (q (q (w 0x165e1928354897b 0x1a0612e82a30d8d 0x1df636381670fa9 0xea2c7c0b90b1d) (w 0xcaa01dc0cb02e6 0x42433982290442 0x32e2a884bd014a 0x2dc10686db0285)) (q (w 0x5ce10285108213 0x2292102c19b07b5 0x41c29142218166 0xf6e11288628453) (w 0xfca0c6c0950319 0x2043e643f38786 0x148e1cb85fe897b 0xfea2d4c1170b51))) (q (q (w 0x2e408443fb81ee 0xf9e0a783e68213 0x1e6a2ffc14f0e99 0x1b841eb474d8456) (w 0xf7e42683de87af 0x10122ffc1d30bfd 0x216432b440587ca 0x1e36318822b014a)) (q (w 0x20da3cdc80f0b9d 0x11443c641d583aa 0x1e3632680cb8196 0x17f23cfc11d0a89) (w 0x114432647cd90ca 0x1fee21787d58c92 0x18d240cc0cb0c46 0x4842a8481f8eb6)))) (q (q (q (w 0x212e2288819106f 0x195e40c81210cad 0x5fc33181b90a19 0x198e43a88488a1b) (w 0xd5a32bc84b0cad 0x1c5c18283890962 0xd5e05c86fc860b 0x1bf628b80f109e9)) (q (w 0x1c5e0a481790e99 0x195e32b87190c61 0x3400881371005 0x17f23a6c153000e) (w 0xf1a32bc65708a2 0xcfc2e6484b82c6 0x1b6c3c5433f8b96 0x10b433045cb82c6))) (q (q (w 0x1ac436442d8ce2 0x218e3608748909b 0x186a121c1a50485 0x1e342d64865809a) (w 0xdb60a4836c8f1b 0x1e2a436c2270e4d 0xdb243dc2270386 0x15542b44227844e)) (q (w 0x15a62c4872c8aab 0x1d222c4c6fd0a65 0x206c0d546578cae 0xe54113884a8dfb) (w 0x114c32b845108ae 0xa02396c5fd0cea 0x6bc20280290586 0x58c2e787f90762))))))))) (q (q (q (q (q (q (q (q (w 0xe741dc86570396 0x11440b48701072a 0x17f433a84530e5a 0x7bc0f487f48053) (w 0x5a60b182110f16 0x15421dcc159007d 0x195e0f184058452 0x1cb631b88170ab5)) (q (w 0x204240dc0ff0a01 0x19ca3ffc7ff0206 0x65c1f74811820e 0x1ac0d683930596) (w 0x15c20d6c189054a 0x1382152c5f301f6 0x1c443dd4393821a 0x2206256868a87df))) (q (q (w 0x22023c1c78307f1 0xdec3c184d1087a 0x11dc345443d836e 0x6dc21d843f07f2) (w 0x10fe40d85208877 0x11de29d80fb0a65 0x206e2bc80fb0931 0x1382440c32d01b5)) (q (w 0x10c3bd4895820a 0x35e09780d68ef7 0x6aa1dcc1c70771 0x13ca44fc1c702b2) (w 0x14ea452c1030202 0x3ec2f347d98fb2 0x1c43d745658aca 0xd742a845e782c2)))) (q (q (q (w 0xfbe03983ee86bb 0x22a612d825d058d 0x1b1c10c80b3047d 0x5140a081370276) (w 0x1dfe034877e828b 0xeb20bdc17b0e4d 0x3f428b43ad82aa 0x3f429548ab89ea)) (q (w 0x5041e3450f8a1e 0x53c2cd43c7826e 0x6420a5c1510296 0x13d20a7c29b02fe) (w 0x40c282415181ee 0x145a0c8c6130bbe 0x8cc42c429b81e6 0x149c07e85088a57))) (q (q (w 0xf0c3b1459b914a 0xbfc09283888ec7 0x10ee21d843c824b 0x14ea21ec4770a89) (w 0x10fc2f244779156 0xa6c299443f8b36 0x6ec28a429b8a76 0x1760b2805c914b)) (q (w 0x14a20b2c2290a35 0x44c1c4415b82b6 0x6ec33e452985fe 0x3ec2ab404d809a) (w 0x5dc23548ad8b6e 0x22c62a98212915f 0x19ba0a8c1510a65 0x1702215c42b0862))))) (q (q (q (q (w 0x109621585bf084a 0x2122215c0251125 0x22c4209443183da 0x220e01788829127) (w 0x141a458c1cb0e85 0x148c1fc4445888a 0x22ce20d86708a0f 0x1cc245ac71d0969)) (q (w 0x12e40d082bd02aa 0x3f412584a70936 0xb442d5851102e6 0x1cf40d981c103a6) (w 0x1cd41ca83e11042 0x5b4382852d0c36 0x17bc10d8201045e 0x1ce43b187590eae))) (q (q (w 0x182432a8635089e 0x1c161db83fd0b7e 0x7743abc1210a99 0x65c165838700fe) (w 0x1e0434e875d099e 0xe54406873d07da 0x1c343ad834705ee 0x16fc30486550e0a)) (q (w 0x1fc21f6c3b707fa 0xf9439e42f785ee 0x1d8c20d816d0e26 0x1d7c17b870d0e72) (w 0x182432a83b707da 0xbde31483fd0b7e 0x17741c283630a99 0xfb630486550f2e)))) (q (q (q (w 0x19c2267c78b0e91 0x182432a83ed0f26 0x6cc0dc84ce87db 0x64c42a886e8373) (w 0x160c4448842899f 0x1ac33e84b50436 0x58c22186d50092 0xe0a382c3fd0b7e)) (q (w 0x6bc3d188270586 0x1d3c34e83b10f16 0x58c3828855099e 0x19a40dd86090caa) (w 0x16fc17b85ef0a22 0xb7c02344cf87fa 0x11f40ab803300f6 0x11fc23984950922))) (q (q (w 0x12c07086dd090e 0x2ac0dd84cf0b56 0x47c2f7852d0a22 0x3bc2a681210236) (w 0x18bc36f862907da 0x19a41fe85910ca6 0xaf2019c56d05ee 0x12ec283807b050e)) (q (w 0x186424386e908fe 0x137a023c1b700a6 0xecc2dd84e70666 0x14b41178351089e) (w 0x1644288887f008e 0x19a421c83fd0b7e 0xcc30d805305ee 0x47c2a640478ada)))))) (q (q (q (q (q (w 0xa1e31780ef008e 0xf2419a830f04b1 0xa7425983f50676 0xaf415f82d505a6) (w 0x1354248815704f2 0x67c23a8473096e 0x130c374849d0976 0x18641ba8485090e)) (q (w 0x55e0db80530156 0x120c25384c10495 0xd941c54259836e 0x80c17c82750846) (w 0x17e405480c7065a 0x8bc1a8857304b2 0x19540ab852d06a6 0x164430386530c12))) (q (q (w 0x19a421c83fd0b7e 0x15b4019861b05ee 0x31e1d182870c5e 0x3cc29685a90a99) (w 0x15b43048655018e 0x144407b8046818f 0xe8c2b6862f018e 0x89441e844c808f)) (q (w 0x200c0c18394818f 0x1760df805d0356 0x10ac37b845f0471 0x7a405d85d70006) (w 0x1ee43c5821106a2 0x18241128583018e 0x11c3a481630ada 0x1e2a0abc3fd0b7e)))) (q (q (q (w 0x1740b6822d038a 0xff42df81630c12 0x1ee4016828080bb 0x1d94116815b069a) (w 0x10ac44388028473 0x1ee43c588430326 0x2ac296427982c6 0x9e410d822f009a)) (q (w 0x174288823902da 0x16fc304862f02ae 0x15b417b866907fa 0x11c3a480330c36) (w 0x31c0df816c8067 0x8bc1a8823d0f16 0x3cc07b852d0a22 0x11c3a481630066))) (q (q (w 0x15b41fe85bf0c12 0x17bc3ab87188067 0x18a41fe85bf0066 0xaf40b985aa8067) (w 0x129c1ca84b90d3a 0x6ec387824b08a6 0x19a432a807905b6 0x17bc30d862905ee)) (q (w 0x16fc227821b1066 0x163c140404787fa 0x11a026c1130a52 0x9dc026851101fa) (w 0x14b441985ef0066 0xff42df844f045e 0xe541d681a0808f 0x1c3c25384530936))))) (q (q (q (q (w 0x1e407e86ef009e 0xe141b08236809b 0x13428881130a52 0x11c36985ab036e) (w 0x17bc10d822f0a5a 0x182432a8833089e 0xff42df82f70cd2 0x11e30d86290066)) (q (w 0x136019811301cd 0x8bc2c980fd0a59 0x6ec1fe85bf0436 0x16ac0b984a082af) (w 0x55c10b87b902aa 0x14441fe85bf0376 0x1e4439f415790fe 0x1340ab85ef022a))) (q (q (w 0x19a430480470766 0xff42df803305ee 0x1c0c2f740478c52 0xbdc33483b302ae) (w 0x1d42026c6290066 0x112c3cc8453072a 0x16fc314804d07b6 0x8de023860907fa)) (q (w 0x58c2d581730341 0x8f61fe85bf02aa 0x186c0b987310579 0x20543a34173847a) (w 0x5cc3a486d30e3e 0x129c24d84b9047a 0x3f411b821b0496 0x144443f804d0376)))) (q (q (q (w 0xd4429682f70cd2 0x18a438185ef008e 0x18241fe85bf0066 0x1342ae854c809b) (w 0x182432a80470e1a 0x2e405b88b4808f 0x13601983fd0b7e 0x1ba42dd83b302e5)) (q (w 0x129c254849b0972 0x14440dd887f0c36 0x11b4220873482e7 0x9d41b087150566) (w 0x8de3c9883b052a 0x8dc143c10b0a99 0x86c3388453072a 0x182432a81730496))) (q (q (w 0xbdc33481bb0c52 0x14b4026851101fa 0xff42df80470166 0x13c436a42378066) (w 0x58c11c8067007e 0x92402682370e92 0x2dc25a862905ee 0xff42df80470172)) (q (w 0x45438c40478066 0xff42df80470bde 0x3a401940478066 0x1bc33984b4809b) (w 0xcc023804d00d2 0xec2023c3fd0b7e 0x9fc230804d872a 0xa1c023423782ce))))))) (q (q (q (q (q (q (w 0x17ba019c6310066 0xff42df80cb036e 0x1e12023c0330c92 0x8e6318883f045e) (w 0x175c143c4570ce1 0x12d2159c0d1053b 0xafe16586ed0546 0xfe41bc82a909a5)) (q (w 0x120c37484c907ee 0xb8c07c80e1090e 0xc2c34083588553 0xafc37583170e46) (w 0x18a401983fd0b7e 0x58c3dc80b510ca 0xaa4024804b0e92 0x14440dc82b30c76))) (q (q (w 0x192430386530c12 0x8bc3c286690066 0x6e631483fd0b7e 0x1d5440181890729) (w 0x1b543dc8211016a 0x186c029874902c6 0x18a41fe85bf0c12 0xb4e06388428567)) (q (w 0xa7c16ac8b304e9 0xb7e25a86090caa 0xb7c16582e905a9 0x182432a844d06a6) (w 0xff42df8031045e 0xce419881b90c52 0x192419e8427107e 0x15b421984290066)))) (q (q (q (w 0xa442a64031866e 0xcc32480fb0bde 0xa461fe85bf045e 0x8d60b682350ce1) (w 0x18243c581bf038a 0xb561fe85bf045e 0x38416a82590b55 0x1e1433485910ca6)) (q (w 0x1a442f78291045e 0xaca12cc3fd0b7e 0x6e412c80490062 0x10a4219856d066e) (w 0x192419c8341067a 0x20fc11786290662 0x109c1fe85bf0066 0x153408b87be8063))) (q (q (w 0xff42df822f015e 0x144402582a88373 0x1ee42d580470372 0x1e143348031015e) (w 0xce41988629045e 0x10a419e8427107e 0x16fc30386530866 0xcdc019864907fa)) (q (w 0xf043b940318ada 0xaf20dcc44f089a 0xc4317425980a6 0x58c0b482d28523) (w 0x18fc22542a98c52 0x210c38c81fd01de 0x5a410881b30fde 0x182432a81630f16))))) (q (q (q (q (w 0xcc32480cb0e92 0xff42df85ef0456 0xaa20b4c3370c52 0x32c3a486090caa) (w 0x17bc11580330c92 0x18c40b483fd0b7e 0xff401485be82d3 0x19a40e587430bde)) (q (w 0x17bc065874902d2 0xcc32483fd0b7e 0xaa63af867082d3 0x16fc304878b0c51) (w 0x1ee431442b387fa 0xb561fe85bf05a7 0xedc0f3808501d1 0x1a742bb88030e12))) (q (q (w 0x6c41ca81930086 0x12d40b1806704f6 0xb5405b80b90c52 0xff42df81690492) (w 0x2143e542d58566 0x79c1da86790106 0x7ec30580bb0a92 0x1c9c0fa839503fa)) (q (w 0x64c0c381890086 0x19540b186d50422 0xff42df82490c12 0xc0b482d50566) (w 0xb7e314806b0016 0xe5443c82a106fd 0x10ac0ad83b10326 0x8443aa888d04fe)))) (q (q (q (w 0x195416f862902c6 0xacc1fe85bf0c12 0xec20adc2d50ada 0x1d54016842b10aa) (w 0x182431481630422 0x19fa0c9c3fd0b7e 0x15c07082d90906 0xe540c486d50092)) (q (w 0x18a401881631006 0x3ec1fe85bf0c5e 0xcc32481690ada 0x2a40ad81930006) (w 0xff42df82d305aa 0x894032805c82b7 0x18a41fe85bf02b6 0x6ec33d872080bb))) (q (q (w 0x20fc405805d0a22 0x8940b6821b0c5e 0x8bc2968101045a 0x8240b480330c92) (w 0x64e0ad83fd0b7e 0x8260e083e50fcd 0x5b410481930cd1 0x16fc0ad822d044a)) (q (w 0x654334419387fa 0x14440d981bb0356 0x15b4024805d0cfa 0x2a431481091016) (w 0x8940b6821b0432 0x8bc2968101045a 0x19241fe85bf02b6 0x18a202ec1690066)))))) (q (q (q (q (q (w 0x16fc0c9805d02c6 0x153202ec45707fa 0xcc02b812f0656 0x8bc11281690492) (w 0x2c1fe85bf02b6 0x1b54314405780ce 0x60402b83fd0b7e 0x8b4112816d00ba)) (q (w 0x19c41fe85bf02b6 0x1760bb836c80af 0x38202bc0570c61 0x56e02581098d1a) (w 0x64e112883d0a91 0x656001800b0175 0x4042b680b30a59 0x19241fe85bf01f6))) (q (q (w 0x1532104c1690066 0x192439085110452 0x208c29142a18066 0x80c2c042b386fa) (w 0xcac06c80d30407 0x15341598511020e 0x92c10d849508fa 0x11c15084d1095a)) (q (w 0x5a432485910ca6 0x1b7c10480570b56 0x2dc05c84b50c62 0xcc317883f0852) (w 0xff42df856d0166 0x34c11282028543 0x16fc083832b01b2 0x80e318803307fa)))) (q (q (q (w 0x1dfc0ee83950a5d 0xb64203873d032e 0x19241fe85bf05a2 0x15c0b482490066) (w 0x57c0ee42b3876e 0xa343f183af032e 0xc941aa86e50526 0x92c10d85490f0a)) (q (w 0xacc1bd84d1095a 0x924324854d0406 0x12d4104805702d2 0x18bc41f80b70172) (w 0x19a41db80b30066 0x15b431886290542 0xf7a0eec3fd0b7e 0xe5410683dd07c2))) (q (q (w 0xbd41408735075e 0x208420385110602 0xedc0ee81b3036a 0x18a431882a10cd2) (w 0x16fc304856d0172 0x15c2d5816907fa 0x186c1b9837a83bb 0x1924203834505a2)) (q (w 0x2a402b85ab0066 0x5b2101c1dd0412 0x80c0e981d90552 0x18a41fe85bf076e) (w 0x37c31780310c62 0x24c19a41d983ba 0x141c24a82850002 0xc4419a40938f06))))) (q (q (q (q (w 0x124c132800104ae 0xb74000c49500a2 0x1ba4070809305c2 0x1324265848b09d6) (w 0x1644303865309a2 0xc421a80470852 0x2a410481dd01be 0xcc32480570b56)) (q (w 0x33c15f863a8407 0x124368808f811e 0x1644303865301c2 0x16ac05484350c36) (w 0x77406f803100ae 0x33e01986490412 0x164430386530001 0xb7417080a9086a))) (q (q (w 0x37c018820306f6 0x130c019864903ba 0x15c2d580cf090a 0x5fc12240018412) (w 0x129426c83f50732 0x42409f848f0a46 0x33c24386e90002 0x80c1bd82e105ba)) (q (w 0xcc32485910ca6 0xc421482090152 0x16ac02381dd01be 0x24c070400180ae) (w 0x132c24584eb0dd2 0xb441bd84d10992 0x76433480470002 0x1b7c31484290062)))) (q (q (q (w 0x164430386530c5e 0x15c2d580330c92 0x77406f82090152 0xb6413e83548003) (w 0xdec1d78325017a 0xedc3c28549043e 0x18a431884290062 0xcc32483fd0c5e)) (q (w 0x13240aa821b01be 0x123425180e10906 0x6d41fd804b0dba 0x77400085110412) (w 0x15c2d580a902d2 0x1c82049c6530b22 0x37c01986490522 0x12c07084830992))) (q (q (w 0x15c2d580010a22 0x60ee82090152 0x600080930cd1 0x1ec04880170de9) (w 0x1bd200bc04b01c2 0x3840d080910036 0x18a200dc48b08f6 0xbd4239846f011e)) (q (w 0x12402880530c36 0x194c00b85110036 0x15c2d585910c0e 0xdec26884810916) (w 0xd1200bc0330c92 0x6cc3148631076e 0x15c2d581b50a22 0x7437a405182d2)))))))) (q (q (q (q (q (q (q (w 0x186c2fc82590122 0x122c25c801700a2 0x194c1bd84d10992 0xcc32485910c0e) (w 0x5b200bc0570b56 0xf943af83950e66 0x7639e83b707ba 0x16fc31486310ce2)) (q (w 0x15b400b82d107fa 0x106c39c40178522 0x16fc11c862e80a3 0x14e19b803307fa) (w 0x18a203dc1050a99 0x12b4377405380a6 0xdec288808f89a2 0x14416882fb0436))) (q (q (w 0x18a4318801d0f0a 0xff42df86090caa 0x16ac0b480330c92 0xf2048c05300ae) (w 0x19c2049c73d032e 0x8f43b840918122 0x1344256847b0496 0xcc32482d906f6)) (q (w 0x14c1fe85bf0002 0x16ac28881b50c52 0x208205ec16900ae 0x5b40e980cf87c2) (w 0x1c7c1ca83af02be 0xff42df86090eba 0x5b206fc631076e 0x37c1dd834503a6)))) (q (q (q (w 0x152206fc631076e 0xdec19284d10e96 0x1522082c2d10df6 0x7404987990de2) (w 0x2f40da8105007a 0xa1c3a380df0a22 0x18a431883b707b6 0x195400b80530122)) (q (w 0x19241fe85bf0c12 0x16ac0b482490066 0xe6200bc00100ae 0x1364131801d82fe) (w 0x123c29180190bae 0x11ec125821b1136 0xdf43bc84d1095a 0x164432986550e42))) (q (q (w 0xcc32483fd0b7e 0x19a4023800102d2 0xe8c02b85ab002e 0x85c0af823480a7) (w 0xff42df883f045e 0x18bc19b80010066 0x19ca048c43900a6 0x410981f500f6)) (q (w 0x12d203dc3fd0b7e 0x59c03d86e30e52 0xc441f822f042e 0x401983fd0b7e) (w 0x11ec45380188063 0x1c843bc84d107b2 0x1ec018862e80f7 0x16443298091029a))))) (q (q (q (q (w 0x11c019864907fa 0x14441d185ab0cd2 0x5c0b4824903c6 0x137c283403180ae) (w 0x55c11e82890936 0xff42df8591042e 0x92c10d83a30002 0x10ec337803102e6)) (q (w 0xcc324851105c6 0x16ac00b8669008e 0x14a000c16900ae 0xb8c21d800100f6) (w 0x1644329851103c6 0x924019864907fa 0x5c334804702d2 0x61d180570b56))) (q (q (w 0x98c26d801d0539 0xfdc00c850708ea 0x1344265847b0dd2 0xff42c8865306f6) (w 0x19a402380330c92 0x7602b85ab002e 0x175c068876f0ad9 0x186c00084550c76)) (q (w 0x19241d1801d05ae 0x153400b86690066 0x18c200bc2870ce2 0x20fa00bc0170872) (w 0x16fc148862f0726 0x5c000803307fa 0x12b423d87748003 0x760008628802f)))) (q (q (q (w 0x15b429688950a99 0x5a400e80fb0202 0xff42df80330c92 0xc64198028803b) (w 0x4ea019c0670f51 0x14e221804780d6 0xc2a02bc1630761 0x1c433407b810a)) (q (w 0xa7c0224091801a 0xc03587b6817b 0x1f2206fc18b031e 0x14a439240fb876e) (w 0xe8438941058226 0x1f2439a41098e7a 0x3c00980148227 0x1cbc3b38394827f))) (q (q (w 0x4220abc3c30d8a 0x185a084c73900a2 0x114c2e48395071e 0x1bbc253849b08ae) (w 0x6440d981c10b42 0x17fc08488210a0a 0x1442ef861507ca 0x10740ab83b70f92)) (q (w 0x1e1410d8739082a 0xf8c3a785868213 0x21dc008800d000e 0x42437d80930e7a) (w 0x1f240ab83a1083a 0x14639c8051076e 0x1972084c0690a8d 0xe84361405180a2)))))) (q (q (q (q (q (w 0x1405c874482af 0x1cd414583a882bf 0x5b60dd83f682d3 0x18ca0b9c1830b45) (w 0x1c64014418388ae 0x63e09680ef0317 0x60e0c78183055d 0x4920c7c2330fd5)) (q (w 0xb5c1bd4125869e 0x15243cc87848323 0x6ee1b48536832f 0x39a0e9c42f0259) (w 0x14343e241d98162 0x4b20d1c1a10346 0x30c01c41dd886e 0xb340b8807d003e))) (q (q (w 0xe242278299075e 0x7e1a683bd04fa 0x19a401cc42f0c59 0x50c0a081de80fb) (w 0x5c631b85e48187 0xf120efc1b70339 0x112c0a481f5852e 0x45c40e42038d3e)) (q (w 0x826085871a822f 0x1b7206ec08501b9 0x15cc05d420d8096 0x22840bc803e843f) (w 0x83c10581e903e2 0x9ac14b87d0807f 0x7a40f888a1078a 0x8d60e084ec8467)))) (q (q (q (w 0x6ae0f4889f0356 0x7c427682790465 0x1b840d5800f03d2 0xfc10781870416) (w 0x10bc351403f80d6 0x6ae0f781f1096a 0x139c1fa80390001 0xe541d886288003)) (q (w 0x158c07981708073 0x18a20b8c72d0a4e 0x10bc00e423983e2 0x9163d882ce847b) (w 0x6ac01684610071 0x93a01cc1f1041e 0x47c1f541ab8fea 0x8ca124c7a30aba))) (q (q (w 0x95e10781790762 0x10b212cc7530175 0x7c40f48457032e 0x220444841978416) (w 0x11342a882638afa 0xb341c086e684cb 0xa0603486d884f3 0xfa40cc88130cad)) (q (w 0x61403480e9053e 0x115c2768185008a 0x8e41d58733073a 0x83c0f480690502) (w 0x7c41ca8039032e 0xe5440186288473 0x83c01c82390006 0x8ca11cc46103e2))))) (q (q (q (q (w 0xfc36a81a902f2 0x82c0f481f11142 0xe40c38197041e 0x7c411e8182807f) (w 0x22840cb8256830f 0x6a60f4820b03e2 0x10b20c2c1850331 0x6a40c284ed077e)) (q (w 0x113412c876b056a 0x3c00181ef0afa 0x228411c86e10072 0x115c1ca81e90416) (w 0xc9c053418583e2 0x36c06c844d0182 0x6140f481ef04c6 0x115c2a8820b08ae))) (q (q (w 0x159432040c188c2 0x16b4052864c830b 0x6ac00180bb024e 0xe400786e10472) (w 0x115c0f781e90416 0xf6400d8000814b 0x15bc31285f70afe 0x1241d983bf0d2a)) (q (w 0x10b411e8059040a 0x22840c386e10072 0x2943a481e90416 0xfc06081f10472) (w 0x992000c19708ae 0x904022829f04b2 0x3c00181ef0002 0x82c37080c10072)))) (q (q (q (w 0x2282000c23908ae 0xf5a00dc22d0786 0x8b400d82171136 0x40f481f109da) (w 0x1b8411782728037 0x12422487768073 0x18ca01fc1e500d6 0x6f43a140458156)) (q (w 0x5bc457884280b3 0x3062108602814b 0x61e11284190a91 0x7b420c88930ec1) (w 0x3ec3024197844a 0x21340c486d48333 0x6a6039871110be 0x84c420815910f1))) (q (q (w 0x210442441ab842e 0x84c429815903fa 0xa41158439042e 0x7a602c802883cb) (w 0x213c30a841d0c3d 0x7a4014822b02b2 0x1844071855e83df 0xe5442a845f0daa)) (q (w 0x112c14b83c50762 0x31c0fe87190ed6 0x10e40e187f50862 0x2542fa822b0dc2) (w 0x7bc1278029105e 0xa411585c903d2 0x56437e41e983ca 0x1d0c01441ef8ff2))))))) (q (q (q (q (q (q (w 0xc43f0868683e3 0x1b84238828f04ba 0x1a7c20f80290456 0x58c42781a5034e) (w 0x82e014822b0056 0x22743bd811510e5 0x6c413c802d0272 0x940234139817e)) (q (w 0x80c14b86db0272 0x1c6406381fd0896 0x82c4178843012a 0x11e0e480290456) (w 0x4e401680730175 0xa5c1e286db0762 0x1c64063875f017e 0x8ac4178843012a))) (q (q (w 0x4e622983950052 0x213c0d3841d10d1 0x8ac37080470272 0x11e0e181c90052) (w 0x213c0d3841910d1 0x6f40238431105e 0x7940f481f10386 0xa411586e10872)) (q (w 0x50c05e8274808f 0xac014822b0dc2 0x96c12e82ce817b 0xb3c15582cc8273) (w 0x15c426686dc834f 0x102c3a780bd016e 0x5540548029082e 0x2f622880ef0272)))) (q (q (q (w 0x1cfc22583a51125 0xa4115845b017a 0x9e205ec20f0e92 0x8ac39f844b074e) (w 0x1b742b041398052 0x70e08a823d088a 0xc9413c827d06aa 0x3bc0548749017e)) (q (w 0x69c0e1830a83cb 0xc41de83a7059a 0x3bc05e813903ca 0x194443e81cf0e32) (w 0x1b840d9856902de 0x2a43a480290456 0x93c107802b02aa 0x1e7a018c0290456))) (q (q (w 0x2f6065818b0252 0xc63a480310f36 0x191c2d286dd0ac5 0x4e409381948273) (w 0x94407780e300ea 0xac0aa80a90456 0x4e63a480cb0092 0x4e43a1807f0e31)) (q (w 0x158a018c0290062 0x19140bf815b0fa6 0x3bc06585cd0a12 0x15c203fc7430366) (w 0x4e62ed851502b6 0x24446802d0d0d 0x103439f821f068e 0x1fc08a813882b7))))) (q (q (q (q (w 0x203c421845908a2 0x2a411587430366 0x1d2401880bd0052 0x1b840ad403181de) (w 0x1fe04a80290456 0xc601480310e31 0x2f60ce81ff0345 0x13fc2ac839f0419)) (q (w 0x145c41285408273 0x127c23c853309ea 0x45409c80bd02b7 0x6cc07781290242) (w 0x1d2409387430e32 0xa4115821702aa 0x48438c40bd8062 0x1ed441888488273))) (q (q (w 0x11120b7c12903aa 0x1b2c16884a1047a 0x5543a483b3074e 0x944090854b00fa) (w 0xf5c44b81670e92 0x2f4229821308b2 0xa41158031042e 0xbcc25886ce80fb)) (q (w 0x45403e419d8252 0xef41d3819d04a2 0x114c22c83d7112e 0x84c10b86e1017a) (w 0x1f6014822b0062 0x93205ec0cb0a89 0x32c03e80290456 0x47405e419d8e92)))) (q (q (q (w 0x1d2403e80290e32 0x149c0558622817b 0x12c36e85450232 0x94428485a501de) (w 0x191c0ce8563017a 0xc410b815500fa 0x1d2406580290456 0x12e090853e8063)) (q (w 0x1d2401880cb0c26 0xc60148719008e 0x5d2023c115111d 0x17440c7882f052e) (w 0x38c2c5407d83da 0x74442440ab82be 0x198a05ec83104aa 0x466014822b0872))) (q (q (w 0xffc055807f0c85 0x2f408c81ed0e86 0x10342a4844b0782 0x8ac4178217012a) (w 0xc401480cb0872 0x15241ff87c080ff 0x7ac0f681fd07b6 0xd52055c22b041e)) (q (w 0x2ec071877f05da 0x1bec05f80470d8e 0x1e0205ec22b0dc2 0x2dc03a82cb079e) (w 0x1bec39e80bd0016 0x66431a8549083e 0x84c2b483f30056 0x1b841f881db0156)))))) (q (q (q (q (w 0x20e2015c7430456 0x8ac370874303a2 0x1d4015871880eb 0x1d60ad81a08057) (w 0x1d2403f802b0051 0x1aec39d402b8062 0x1c04015407f82d6 0x204014402b8062)) (q (w 0x12c015c0310056 0x1b2441886148097 0xac018804b0d52 0x12c06586128097) (w 0xa445887490056 0xc622b802b8062 0x1f6c3a087170465 0x2ea025c22b0e86))) (q (q (w 0x7840c681230222 0x84410981670ffa 0x1c5c02587190456 0xc43c6404b8e86) (w 0x21f412185ce8157 0x6c108815902c2 0x8ac37080ab1082 0xc601580310052)) (q (w 0x173c0d288890175 0x8440ac816110fa 0x21040d581150002 0x8ac3708719024e) (w 0x2ae018802b0052 0x14c2025c4570095 0x15c426686dd008a 0x85c3a181550366)))) (w 0x8ac3a4804b0002 0x45409480ef024e 0xa405584570e32 0x18c0310056))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121499123834839191),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1072111387911702669827462397966),(12,747746615026361894596247896098),(13,76171514141193877023252652),(14,1982578),(15,9187519003930297753801),(17,109412682498185),(20,16644579511),(21,106115355828302),(24,1090003064172503118),(25,8892118868581959327883),(28,136904567423159),(29,4381495706021814894946548746158214),(30,1121528813870252208),(31,326710121866309827087149380787813784739862),(32,8486439136441965019275),(35,616562149648228911029689663622),(38,1089999768187879590),(40,9335174030109896605774),(41,512565815771121345115649622159),(43,1040455772025577647),(44,1121502422369689773),(46,8929061901823307538601),(58,3205007000613714989477194407084046),(59,62266099893245867210129542),(61,72543814259587258091184289),(62,75264598469620856327168181),(63,8486439136440018600103),(64,139104932995265),(69,62871485216827957081940110),(71,13023694080804202479633),(72,68915929865478614002499726),(73,1121528813870252205),(78,99516541018265),(82,42041886280970012701146392644845707433),(88,716156463526002742),(96,75263934278737916188688529),(97,594269858843580798572375916678),(99,1121515066753458342),(101,106115153797167),(103,9187564045425672847533),(107,554663635604190547126873391248),(110,8117508742071639507089),(111,8634112168222302503083),(125,136905372786883),(130,76472970819351583290286225),(132,986402681496264843),(137,1044962122311254216),(139,65289410557456870878118033),(146,123708548259985),(147,123708011634841),(150,1491030),(155,873790146729820294),(156,1121520015226888349),(157,873796743799586950),(158,124804368777350),(159,107212048482320),(160,873791246241448070),(161,873793445264703622),(162,614076899472173896322188918918),(163,1053944579802652841),(165,2064613),(167,264946674421302480245042307086),(168,711654512695713825),(169,107214464712872),(171,76473745672688416541237442),(175,8929061901822569209991),(178,48060594291948071934803992),(180,8560329705973995913410),(182,13577312604387119996945),(183,68009198625298291727933560),(184,1008911880251703329),(185,1058442131310518414),(189,8929264587446643253417),(193,704545),(194,1031447472856350753),(195,9187573055923462529205),(197,12953510048),(198,842268799373861011),(200,12987016787981637378080),(201,9187564043223428407462),(202,86871620378763),(203,9187573047676252905653),(204,136904701403248),(211,113813212414094),(212,8670902060383414247575),(214,76171182131349388753494155),(220,616566985757439349450776002744),(221,1139534415615410230),(230,1085463728604979342),(233,1491059),(236,720663361822474294),(238,1490999),(239,11142342363015744405542),(241,1080969475564880016),(247,579424854020289055635369484460),(248,12953510064),(250,1080992019110371496),(251,1139547611231748280),(258,1080969473349263407),(260,1013430875927601309),(272,824246153117777944),(275,8929093428670369226921),(276,87421711687819),(280,869296444452053046),(282,72846193157825370428661928),(283,8929264577001349898375),(286,1982551),(290,8634058125027579117706),(291,1581142),(292,75264044999728158022541457),(300,5050884557558932928429125058838662),(308,123159866613912),(312,1013423729370775712),(317,1058442130840871051),(321,8486439136441897910466),(330,136903225057464),(333,864778000343957537),(338,1135012669817626657),(339,1053962173263995018),(343,12886425686),(375,8412670175645416308881),(380,8412728724089973784721),(382,1053962172055666794),(386,614090803336688178754885976208),(387,1080987069898670224),(388,34155991763780352463994912),(394,119860996235410),(395,133055135768722),(396,133055538421906),(405,810735904394248338),(415,1008908579233275962),(417,1117015863091470423),(420,8412728728487013326993),(427,932345738918355079),(430,123709890977948),(435,75264044999732556069077149),(437,9335079443521531822237),(438,8929061902373466005673),(440,9298172442926029996188),(456,15705358563),(458,16242262243),(463,837756402310529047),(474,7674777889749484298379),(476,1085468127255666827),(483,614090803558139176332473483398),(485,13355924648408021327914),(499,75264524556531677361733805),(503,7637740263871517638790),(505,75264524651099022461124785),(512,9187491965288492302489),(513,11142189240628413808657),(514,138549136597131),(518,134702658117778),(530,16644980918),(533,824254950485975175),(536,73449032767664997121982584),(541,36574175444396339576037408),(542,1008911880251736097),(543,1008911879848984609),(545,932341341542989959),(563,828762947891437703),(564,6863017558368784269427),(565,76473745663680668939780273),(568,1035941727305842822),(571,864776900563828769),(573,3547439),(577,3383583),(580,2810177),(587,96218006151307),(588,711649014735487006),(589,3383599),(598,3547457),(599,1035908187906162790),(604,3383631),(606,9187568552321285021865),(611,1080944184179867760),(619,3383659),(622,85771705991302),(624,100616052662425),(625,1040445877024596103),(628,932341891634380939),(629,3383639),(630,1026919683100868776),(631,1040455772562309263),(636,8634058125577939419334),(637,1026942225639678146),(641,1121528813870399654),(647,8855121781696299016225),(649,16644177936),(653,684627416971264024),(657,540489686490611746),(661,1121502422235340957),(663,1040455771018895529),(666,9187573055923462799573),(668,990911777272397855),(670,1022417731398590602),(673,138553096355998),(676,1121530463808970936),(679,2031772),(681,119861331779735),(682,747786512751789650465547075598),(691,10604142622),(692,8486331036855090684078),(697,1121530462734844057),(698,819735405792378934),(699,1121523315976298665),(700,864771402066083904),(701,1094475876803010707),(704,9187577550176569983128),(705,828762948898177171),(706,1008886590141939808),(708,711654513233231905),(711,824246703410520199),(713,34155991687204313848217632),(715,1103505068572344472),(717,1008889889078911009),(718,72543814313632103021019278),(719,1013428677307007121),(723,626472924366146514227314466984),(729,8855364996965891448886),(734,7121262966551994310710),(739,67705712620638843091812430),(741,1040432681274704047),(743,106115154485424),(745,1008926175781961824),(749,1135035761440448555),(750,8412728724089973891266),(755,70729798237272470224715911),(760,136352327458880),(765,138548264124550),(766,2064632),(768,720663361822531719),(775,16644685902),(782,106114483200145),(784,16644784218),(788,1982694),(789,824254950418817166),(792,2031858),(794,9187564043225643098295),(796,1080983769819512863),(807,68917073730263064254103705),(808,1026919682966642856),(813,16644522042),(814,2072806),(815,75264524628598618993475744),(825,100616052662419),(826,2031846),(827,16644833376),(833,1080983769819889776),(834,74962256293719262832951494),(836,11806749408842458857489),(837,11806425149669892284448),(839,68917073743765613644587153),(841,2031798),(843,11142315338119512449038),(844,1008911880251637793),(845,9335137988668561154249),(846,1044962122311065775),(847,5111783787408652625982233968566452),(848,113811198836895),(850,3514721),(851,2892097),(853,2064566),(854,1040432131183337622),(855,2892119),(856,113810192195723),(857,932341891634380959),(858,16644292638),(859,1139547611231617208),(860,616563056637867653262143127709),(862,113811198828694),(863,16241918016),(864,132504104665263),(867,7158165463545855164550),(870,126457260597382),(873,1044962120432017583),(874,1040432130981970062),(875,9298244509318174679241),(877,15503745190),(880,16711983288),(884,3481969),(885,1080987070167130256),(886,1040445877024571527),(887,11806208971939372072977),(888,7084382987553988771984),(889,4746653365566657063391271668760710),(892,7600923328665922953231),(893,8892357580805304344770),(895,599232499111769452597506064552),(899,1026942225639629000),(901,8855301946026721869968),(902,9187505493132019597506),(905,8892357587952331268290),(906,123709555318944),(908,136902151168160),(910,123705729622155),(912,12987016787981636993041),(916,113810125013131),(917,114363102478471),(921,1121523315976364201),(923,1040455772629557383),(924,1121530463808970968),(929,136902151168176),(932,1425454),(934,69823878815969223959216296),(937,9187505488733100589209),(938,873796744135131270),(942,75264524642109967430172866),(943,1139547610493149365),(944,1121529912375042229),(948,14765236257),(949,119310837670039),(950,76171182126831493394571434),(951,113810125070481),(957,114363102224523),(958,69822624248208381566926986),(960,9298244509318241714379),(961,34155991763778153507848224),(962,1121528813870317752),(963,12987052816778589241376),(964,1044962121035997319),(966,1135030264353185966),(967,1139547609419415733),(969,76473745596118426715701408),(970,596757225045801650684908077250),(971,75264044999737504878420162),(974,932333094467453073),(976,116009685147786),(977,8412728729037172129949),(978,68917073725758914401157277),(979,136355213721630),(981,67707963330591315329187984),(982,119861331779730),(983,8633913992245169733770),(985,1013430876330262673),(988,1040432681274695830),(989,7158124910807975280774),(990,596754805312387332284288794768),(993,1121523862913589427),(995,15369437304),(996,15571148995),(998,248),(999,1053944579064422543),(1002,15033319520),(1003,8117522254519789093010),(1004,864776900026572833),(1006,68917073725758364242411677),(1007,1040445877024710791),(1010,927828394320977935),(1012,16913317975),(1014,2064487),(1017,8412584591307564245127),(1018,564559297937638673671957897362),(1019,788217906391597191),(1021,15033172055),(1023,58034896418080613427060769),(1024,72844938756707060769087634),(1025,1040455772562309254),(1026,1094503917571063974),(1027,101716571013289),(1028,121510666330258),(1029,6862977020473640075402),(1032,824246153520504977),(1035,711652310518341665),(1036,123158255820847),(1037,58034269170230913495998497),(1039,41377110011421931281792250210439143607),(1043,131957033476281),(1044,138548666441817),(1045,1013423729169260689),(1046,2064614),(1047,1121502422369714342),(1050,136354475475033),(1051,138553566175393),(1052,1026919682631073959),(1053,1080981022584717456),(1056,106115221545133),(1057,8929061902373466046630),(1058,129203220398110),(1059,16644964464),(1060,6789212565475876470904),(1061,74962256293718160435437736),(1064,1094475325906346131),(1066,16242204843),(1067,68917073730262514229903520),(1068,106115221414045),(1069,1089999768255258822),(1070,58639691477383589835980938),(1072,932345739924988042),(1073,132504104665134),(1077,16309026880),(1078,8929264569304701395113),(1080,16242180192),(1082,1121528811319910573),(1083,124806650757288),(1085,8523269566496677159081),(1086,8412526040113757872262),(1089,109413756493959),(1090,68915671629080378624761991),(1093,16913236116),(1094,101167351849095),(1098,100615985537177),(1100,1040432681274720431),(1105,1121521114201645228),(1106,1134986278518399025),(1108,13960339651),(1109,702645114417717281),(1110,8264961087019841667105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521952,get4 s2521952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x8ac4178001042d 0xac22e80308003 0x11622e802a8063 0x1b5c02380bf0b2d) (w 0x15a40c686350a92 0x21f42e784610d82 0x22141098045097a 0x20400088750036)) (q (w 0xac11586e10e32 0x101a00dc0290062 0x54429d402b8786 0x11604080508063) (w 0xca00fc2eb003d 0x22a414140338302 0x1f240b440418082 0x12e0a98090808f))) (q (q (w 0x1bca040c25f0371 0x162403a409180e6 0xbcc03182ca80eb 0x2ee11285a68157) (w 0x29205ec0fb0eb9 0x2960a480290456 0x8ac1df81f710d9 0x20e410840bf8052)) (q (w 0x8ac21c87c71092 0x2fc05240e38052 0x5342288842814b 0x2fe01480010456) (w 0x2ec0f6876b0099 0x6c15c81490f1e 0xa41158217105e 0x44641b818a809b)))) (q (q (q (w 0x10ac1d883d30f5d 0x38c42086fe8233 0x8ac23580a50176 0x7c422b80bb8052) (w 0x115c088411d8222 0x4a43f280748243 0x4e409382b9022a 0x6c3a481b30052)) (q (w 0xa4115815504a2 0x2fc0b781e080eb 0x8ac21c8075105e 0x44409080a50052) (w 0x38c229804c80eb 0x1d4026c84102c6 0xa41158121014a 0xa43a1811d0222))) (q (q (w 0xa4115804c80eb 0x1360f880bb014a 0x1d24065845110e1 0x13622b8075009a) (w 0x29602680750f19 0x1d54446802d0231 0x22643dc80010db6 0xb6014822b02c6)) (q (w 0x7f406381f50895 0x134115869f044e 0x441780a5005a 0x1fcc3a140bb8052) (w 0x1f411584390f8e 0xa4052802d0176 0x20bc10b80950bf6 0x25602680290456))))) (q (q (q (q (w 0xa403e805901c5 0x294016809502b2 0xb6052802d0c52 0x1343f6804d0cc1) (w 0xc2401f856a80b3 0x96415b835b0ba6 0xf341e8827b08be 0x1dac1d983b1072a)) (q (w 0xc1c063844b01de 0x1fd420684310e32 0x21ec0d981bd0392 0x85c05480a50b96) (w 0x6c15c882f0002 0xa411584390f8e 0x2c007800300ea 0x1e32000c059005a))) (q (q (w 0x13402c800102c6 0x1dac42d400180ea 0x15a41f98635030e 0x8ac00d82b90426) (w 0x7440eb80e30052 0x75c218401b8002 0xa4115843903a2 0x2064431402d8002)) (q (w 0xfe01480010456 0xfcc00d80fb103d 0x8ac21c87c70ad2 0x40e5803f0052) (w 0x7f42a486288037 0x75c071801b005a 0x4014822b03a2 0xdea000c0290e86)))) (q (q (q (w 0x8742ec401b9052 0x11442b840298a3e 0xfe0e38234805b 0x163a026c0530361) (w 0x6240264053820e 0x22640b180af0eaa 0x215c2cf404d8f72 0x1661b882f30156)) (q (w 0x1e5203ac2f10ef5 0xaba03ec32309f6 0x1f642a24095848e 0xae0e3802a814b) (w 0x2be1b382ff0491 0x167c1a481250e0d 0x8bc2b940bb9056 0x32e16d816c817f))) (q (q (w 0x145c2a281010a75 0x446117846681c7 0x59c1d884110431 0x116c153411584fe) (w 0x45401282cf034e 0x17a413f8167100a 0x178435f80010866 0x5c208ac0010af2)) (q (w 0x46600080ef06ae 0x47622e82370c51 0x407783570d31 0x202c01c80068243) (w 0x1c40b08003023a 0x4bc19585508247 0x174315885d03ee 0x4091817902ee)))))) (q (q (q (q (q (w 0xc08e80050012 0x48e0388161035e 0x48c11287c30421 0x214069412582c2) (w 0x31c39b81f481a7 0x79c06982c907aa 0x1c40d784430002 0x8440fd88830292)) (q (w 0x35a063c161044a 0x406381cd0b02 0x8440fd81fd1016 0x217403881610f5e) (w 0x140048123044a 0x4942a8811d0006 0x47403887af08a6 0x584088800302c2))) (q (q (w 0xac4156872a818f 0x1134196827481a7 0xe43a980c9052a 0x2d4004807f034e) (w 0x59c01380c7045e 0x444010802f02ba 0x9e016856c8043 0x18e2016c3b70f11)) (q (w 0x912017c02d023a 0xc017856b00de 0x59c13f8805005a 0xbe08e8095047a) (w 0x1cdc22d845f0729 0xc2c02f82ce8073 0xd5413782a709f2 0xef413f80030042)))) (q (q (q (w 0x1be01680390f12 0xd1c10a81ed0fad 0x4138812b01a6 0xc01688270efa) (w 0x138c22080bf000a 0x2014037870d0f2e 0x1e241ce827f02ce 0x1e5c37680250012)) (q (w 0x1e241ce800900de 0x9613f8167100a 0x1394352801b0c99 0x1e241d981b707f2) (w 0x1d240018005022a 0x840008171018e 0xc3be86b70d06 0x9408e8009000a))) (q (q (w 0x164a037c02d0072 0x1e241d9806f0436 0x4540db80210232 0x31c3a48003000a) (w 0x844207844c80df 0x1fe012873702ce 0x32603782d10dd9 0x38417e817f073d)) (q (w 0x324024819f0aaa 0x1a2c25384830936 0xb443ef807f0436 0x45408e81b700de) (w 0x59c4028003000a 0x464063874904fe 0xe401780390042 0xe0c06984f88043))))) (q (q (q (q (w 0x1f3c0f1876c805f 0x114415382cf00e2 0x1c01782f305ca 0x201401280210ec2) (w 0xefc13f81670002 0x4740018789073a 0x25411e802d0072 0x11443f44007823a)) (q (w 0x9604a80070043 0x47401280070c51 0x18a40108094800f 0x31419180dc8043) (w 0x21c04482ef013e 0xd41ab843d030a 0x24077812100be 0x179a012c0b50002))) (q (q (w 0x6dc3c140038006 0x960128118805b 0x1372017c1490e15 0x64201ac0b70172) (w 0xe1201cc68b0d4e 0x39202fc3870c9e 0x81c0ee406f80aa 0x20e443b850280e3)) (q (w 0x92c452866c80ff 0x4f403687ae810f 0x2d60858672813f 0x1a3a062c10f09c1) (w 0x7343de40c786d2 0xedc02340c9835e 0x7e435640d38126 0x37605987b881af)))) (q (q (q (w 0x443580010d7d 0x172c0f6803e81cb 0x10dc28e403f9132 0x19cc0b241118a4a) (w 0x205c07781110b1e 0x4462cd85270a2e 0xd9a08cc4bf0579 0x7208ec3630e26)) (q (w 0x114400e412188ba 0x49622d801c8247 0x1482093c35f01b1 0x3cc27941118222) (w 0x3dc28c40f389ee 0x72079c0f301fa 0x7b400e412988b2 0x4e6209801c825f))) (q (q (w 0x720a4c4090729 0x102c00e414d8822 0x54e189801c82a3 0xc620acc409062d) (w 0x1024232415b8812 0x58620b801c82bb 0x720b2c1f30039 0x15ec00e41678a6a)) (q (w 0x5ae204885482d3 0x18a20b6c4090c61 0x10241b6416f8812 0x5e6204817a82eb) (w 0x57a0bdc4090849 0x102402e415f8812 0x6160c3801c80bb 0x720c3c1970039))))))) (q (q (q (q (q (q (w 0xfc00e418990a2 0x7140df800c803b 0x28e05180da807f 0x61a0c5c42f0129) (w 0x62a0c2c1850722 0x49a0c6c12308ae 0x6ec2db41278216 0x16f42958692831f)) (q (w 0x16bc27e853704a6 0x3d408080ff0aae 0x3d628e818f01de 0x8ec2e084290b69) (w 0x40c2ab85af10b2 0xda42db80f501f2 0x26c2ba40f98a6e 0x2c2037c06f022e))) (q (q (w 0x16e41b5806f0452 0x762037c6010b62 0x1bc27d808900aa 0x16e42d8836b006e) (w 0x94430e8230806f 0x13f401b88ad0b5e 0x3d429b836901f2 0x170c29b876901de)) (q (w 0x15609185c2806f 0x604274406f83a6 0x26e21781828113 0x19c03687ff0b09) (w 0x9b41ce81128163 0x3e600081d281eb 0x542c281030af1 0x3d61cd80f481ff)))) (q (q (q (w 0x1fa089c4890ddd 0x7043c287390402 0x228c3a64117838e 0x3d607a822d044a) (w 0x52c091842f0c4d 0x63e40d85848297 0x65e090846302b5 0x67604b815b004d)) (q (w 0x6760ce85670249 0x196a0cfc433095d 0x672068c62101a2 0xc5419088090a72) (w 0x10bc0928097032e 0x67604b8197012a 0x20220d0c1230aa1 0xe241c1810b06ba))) (q (q (w 0x4920d1c19d012e 0x1eb418d815982b2 0x6820d1c0970346 0x11542a841a582b6) (w 0xc6c1c2810b034a 0x65c04a41a5863a 0x6942ee41a7812e 0x37a0d2c14b04be)) (q (w 0x37e0d7808902c6 0x67404b81a50345 0x1cc06f86b28347 0x5660ac831481bf) (w 0x9ac137807b0769 0x65c07480df02b2 0x97c03987bb0352 0x67405c81a3012e))))) (q (q (q (q (w 0x67411481a080f7 0x5620d2c1a7085e 0x68c04b81a50dd6 0x10cc1d584ae834b) (w 0xd04080802d0766 0x14f408a8585098e 0x68c04b87a10442 0x1d240d3819d0172)) (q (w 0xb440d281ab80f6 0xdec3578334834b 0xc84091888a8373 0x4240ad83151012) (w 0x6ee0ce81a5012e 0xb320dec15b0fa9 0xb8c00a80630116 0x50426380c30356))) (q (q (w 0x1ec0d281bb0b0a 0x40d1809704be 0x1ee0ce80b90166 0xd2045c21b0421) (w 0x6cc00a808d020e 0x1314256824b0dde 0x9dc01182c5066a 0x504059830d0152)) (q (w 0x69c1a083ef0e92 0x97c3aa808b0202 0x2e43d08221022a 0x67a011c097033a) (w 0x14f40d380230762 0x25c0ce80b90f42 0x5408983348047 0xb2c163806304ee)))) (q (q (q (w 0x1d2418680a90046 0x4040d3834107de 0x45412f87550116 0x67405c87a10442) (w 0x23c00a4023812e 0x8c16882f506f6 0x1d241a081010116 0x1e8411081150eaa)) (q (w 0x2e404b825f07de 0x8e03d81a7033a 0xc6c41a80511051 0xae416886fb06f6) (w 0x52c081800104be 0x48c4148334806b 0x424166815b04ee 0x12ac27586a5006a))) (q (q (w 0xd6034830d094e 0x202407483210f55 0x1460348109062a 0x86c09180810bf9) (w 0xb9c18d842f0296 0xd412580510df6 0x97c03c8103036a 0x142a01ac14b0002)) (q (w 0xc7c21985130e72 0x97c17a86fb0636 0x1dbc28a40518296 0x4240ad81230aa2) (w 0x1ec0d3809700a2 0x61a028c19d0046 0xa8c1c8867502b6 0x20d2031c2cf0da6)))))) (q (q (q (q (q (w 0x9dc36681b90e72 0xed416883ff00c6 0x564135831b063e 0xee401980df0096) (w 0x40c01a87490352 0x2cc0d1830d0152 0x1a403d81a70172 0x25c0ce8023032e)) (q (w 0x17ca019c14b00a2 0x4151815b0246 0xb4413b81b8806b 0xd0401a82cb059e) (w 0x1e4019843f0a42 0x2a4011806900a2 0x40d18097061a 0x8e0d3819d0166))) (q (q (w 0x1d240d981a901bd 0x131425686ef0496 0xd0c3258335043a 0x142418d831f0e72) (w 0xb2c23882f50df6 0x69c186825f0152 0x179415c85c700f6 0x65c05985270002)) (q (w 0x68c05c80230b0a 0xce0a58097033a 0xc7c02087390ced 0xa8c2a9831504d6) (w 0x8c2c2807b0582 0x68c0ce80b9012e 0xcc17a843e806b 0x413b80350596)))) (q (q (q (w 0x8c2e3807b0166 0xae40ce80970172 0xa8c0de40338346 0x171c2c28033059e) (w 0x25c15c80b90046 0x1702011c1a3033a 0x74c09240338876 0x10dc02a40358046)) (q (w 0x8c04b812d02b6 0xe4409c4023806a 0x52c13a40358252 0x1460a586848083) (w 0x32008c14b0021 0x52c3c9400d8296 0x1e60a587a480c7 0x13b203dc14b0f2d))) (q (q (w 0x52c17c40818296 0x2360a586fa8117 0xd22047c14b0d71 0x52c1b340978296) (w 0x37e0a587a28187 0x412025c14b0095 0x52c32840e98296 0x4160a582ee8207)) (q (w 0x20e2083c14b03dd 0x52c03e41098296 0x1660a5805880fb 0x2ea057c14b015d) (w 0x52c03f40bb8296 0x17e0a5805e80ff 0x197a063c14b018d 0x52c00e41138296))))) (q (q (q (q (w 0x4560a5811c803b 0x1f7201fc14b007d 0x52c08b411d8296 0x14c1148578822f) (w 0x16c07640539022 0x1404078855a80b7 0x1da078c0f30a42 0x2dc00580051022)) (q (w 0x1de26b83ca800b 0x19b2079c58308d1 0xd3c06f412d8246 0x62202fc05f023a) (w 0x10bc096413982c6 0x46c02f41418c5a 0x14e000805280bf 0x512089c1150225))) (q (q (w 0x118c0c541158002 0x1740f3411b824a 0x2ec14d405d8002 0x2ee077843d0062) (w 0x1d220a2c4330129 0x58c0c9414b8f5e 0x56e350874882b3 0x13240c882890a45)) (q (w 0x35e06b87b88327 0x1d220c9c19307f1 0x5dc08141978da6 0x19320bbc1af0362) (w 0x3dc2bc419d854a 0xd200ac499002a 0x1943a440f782c2 0x68e0e08748833f)))) (q (q (q (w 0x212a015c02b0e91 0x5dc3dc417982f2 0x37611780dc834b 0x6960b180d70349) (w 0x64a063c11f018d 0x2740ca419385ae 0x6bc3d781a5007e 0x64a032c06502c6)) (q (w 0x5e43a4409d89be 0x64e2f8809482f3 0x1eba02bc0570e91 0x1b1a0d3c6d50086) (w 0x342079c16301e6 0x252068c16d024a 0x77c2c641ab8852 0x1ecc07841338266))) (q (q (w 0x1d2202fc0ef00be 0x45c37840038006 0x34c05e803d0f0a 0x187a01ec3b7008e) (w 0x18ac02540478246 0x8b40ba404b82e6 0x34e091882c817b 0x984133825b00a1)) (q (w 0x45e22985c280a3 0x1c407c800100a9 0x1d2403980c88003 0x3e609e83c68193) (w 0x1d22036c06d0e91 0x6c43a44173835e 0x58e0b1874882eb 0x1d22033c0670e91)))))))) (q (q (q (q (q (q (q (w 0x1ac3a4406180c2 0x1ce039874880d7 0x1d220c0c1810e91 0x201c3a441af84f6) (w 0x6d640087488363 0x1d220a3c1470e91 0x1af43a441b99056 0x6f643087488377)) (q (w 0x1d220dfc6d50e91 0x1a743a440918122 0x6b60d687488383 0x1d220e1c4970e91) (w 0x15dc3a441c58772 0x7263568748838f 0x1d22083c1070e91 0x6a43a441cb9132))) (q (q (w 0x13602687488353 0x1d2204fc09f0e91 0xfc3a4401d803a 0x2260448748807f) (w 0x12058c0b10e91 0x4e43a440058336 0x17602e87488273 0x1d2205dc0bb0e91)) (q (w 0x3743a4415982b2 0x5de0bb874881bb 0x1d220cdc7f70e91 0x12c3a440d781ae) (w 0x2f605e87488097 0x1d220d3c1a70e91 0x3cc3a441a5834a 0x196032874881e7)))) (q (q (q (w 0x17ca037c07100dd 0x2b405841cd8002 0x2c608f80ae815b 0x17e077808f00bd) (w 0x42c08e807b0185 0x1722047c55100f7 0x2ea08ec5d50072 0x6e400a405f80be)) (q (w 0x24007801304ba 0x37c06c400980be 0x36c01780a6802b 0x10fa017c6eb0b3a) (w 0x18407780e7015a 0x18609a813280bf 0x13c16d83c90575 0x199c28a84030196))) (q (q (w 0xc141b48208815b 0x14c205dc0ef1156 0x44a065c51501fa 0x68c1f340d98216) (w 0x6c1a5816681b7 0xfc40cc82d1011a 0x4f409b85028037 0x44e0d481ba81cf)) (q (w 0x45a08fc0d10f4d 0x6a40d2411780e2 0x47c03981170267 0x5e40bd41178cea) (w 0x45e33a81170292 0x15208fc0d10d69 0x4c202ac071022e 0x1dec0ad8085005e))))) (q (q (q (q (w 0x69c0b980b3005f 0x4e40d281bf0296 0x47c039805502c6 0x433a81170252) (w 0x45e0d681bc80ab 0x170c09ac18b0245 0x224083413780e2 0x41e03585fa8113)) (q (w 0x4f609181250a85 0x48c08b417b8316 0x5841b787d6822f 0x2cc10780350262) (w 0x6ec01f81750046 0x70c0448043053e 0x61c23880910016 0x48c08d81170722))) (q (q (w 0x5ec0398137000e 0x2e02a80010316 0x20c042834b0199 0x174082822f0142) (w 0x6043bd81950206 0x6940df814b02e6 0x8e0b186db017a 0x4bc040814d038d)) (q (w 0x6040ca822f0396 0x4a40d281bf0296 0x62c005813702c6 0x129c043403580aa) (w 0x86c05480e10906 0x41c0b281cb0392 0xd4024819f0ae2 0x62c09180e5000e)))) (q (q (q (w 0xd6005813700aa 0x5cc0a581a7005d 0x1cc06e813902ea 0x4dc0b18129006a) (w 0x402a800b0316 0x17c0d480ea805f 0x12c111804c806b 0x9434c8171033e)) (q (w 0x3bc01a81630db6 0x1a64032843c804b 0x1c401b802501de 0x2c0ad80258002) (w 0x150a005c02f01de 0x4ca017c45308be 0x1bc010802f00e6 0xd60a48178805f))) (q (q (w 0x8403780d1004e 0x4ac1c4403f805e 0x3cc117844700f2 0x7040cf806b0586) (w 0x40a4802300ae 0xbc00181630db6 0x2c01f801f00de 0x72a001c13d0042)) (q (w 0x14bc0a3801f829a 0x6040dc805d03ce 0x5d40a58173034e 0x58c017800300e6) (w 0x84005800100de 0x2e22985708007 0x71400681a30111 0x54c07b400d8006)))))) (q (q (q (q (q (w 0x36c01580108047 0x4c0b28023011a 0x460948125030a 0x1fc0a481a3019d) (w 0x5b40ac80bd0a06 0x4dc01081630006 0xae08988448047 0xbe01180d1004d)) (q (w 0xd6c35283770ced 0x32412580a30956 0x2cc0d9808d106a 0x5dc0a5807502b6) (w 0x6ec0b981a70596 0xac017807302ea 0x58c36d80e501a2 0x84011801d0436))) (q (q (w 0x24a015c1370006 0x228c0cb81770586 0xac1db81590a06 0x840b18023003a) (w 0xba015c003026e 0xbe01580ef02b6 0x240128011031d 0x4940c2800d02b6)) (q (w 0x8c01780070252 0xc01580ef006e 0x16a001c0710002 0x8a42a240098172) (w 0x62006c43f0b0a 0x4639084d108f6 0x1e72011c1230bf9 0x3bc05280e30166)))) (q (q (q (w 0xae0c58128804b 0x672017c1230399 0x55c236403f8246 0x10e08483e50126) (w 0x34a025c7810595 0x4d40e6404d82de 0x8a4008851480ab 0x1ca405988290aa2)) (q (w 0x1c42cc86590bb6 0x19b40bd8003036e 0x4d42fd80550c9a 0x1c015804d0746) (w 0x77a008c7cd026e 0x129c24d804d8bb6 0x62410d81550d16 0xc0e6842f02d2))) (q (q (w 0x4404a81350282 0x460bd802b026e 0x1ccc3af807d0085 0x19741db80fb0a06) (w 0x48c22a869b0292 0x1bc00882b9008a 0x572021c02b0f9a 0x116021802b0236)) (q (w 0x73202bc0431059 0x3ec073405b8086 0x1524256868880bb 0x6c28a816109a2) (w 0x12c07d82f5011a 0xc02d805d00d2 0x114021802b000e 0x15c1db806f02f6))))) (q (q (q (q (w 0x262001c7cd0022 0x2340a98167064e 0x59411681090126 0xc05b81690312) (w 0x4940c2805701f6 0x1bc0bd8011008a 0x252001c02b0f9a 0xe00180078ff6)) (q (w 0x62c0bd8123011d 0x48c30687cd0006 0x1dbc07f40038316 0xd5c01286730d62) (w 0x8bc200401181de 0x1ec02c88ab0037 0x26c001402581de 0x92017c02f0057))) (q (q (w 0x8bc01d4025824a 0x3f428d822106a2 0x4c12e80ab027e 0xbc0128267001e) (w 0x3bc1ab802b0246 0x5ec03880370022 0xe00187cd0002 0x1322007c0170231)) (q (w 0x18840c8866500ee 0x13ba008c60f0852 0x58c0d281c9029a 0x6fc0be80108027) (w 0x200c1a18067071a 0x4c05c80b3022a 0x58c09c8051024a 0x5ec00186750252)))) (q (q (q (w 0x460c58137012a 0x72403680670275 0x228c00f4013834a 0x27c03381bf0302) (w 0x7e00980b91006 0x58c09c86db0252 0xc09b80110042 0xca008c18b02f6)) (q (w 0x9600180710b66 0x14c10286f9029d 0xc023402b8a76 0xce0008192805f) (w 0xc2ef802b0b89 0xae03880010b5e 0x96008802500a9 0x13fa01dc0030c1d))) (q (q (w 0x12402780eb021a 0xa43c384d1002e 0xc2ec833f023a 0xb5c0bd81b7012a) (w 0x4402a80250076 0x10e02480ec802f 0x199404e849b0d2e 0x4a40db84290b2a)) (q (w 0x5ec04a818b0746 0x4401080550076 0x10a43324017802e 0x18400c817f0252) (w 0xa4268839708f6 0xd0c01c8191005a 0xec16b80170166 0x62c0bd8071004a))))))) (q (q (q (q (q (q (w 0x6dc04a80210746 0xba00bc01100aa 0x18404e40198316 0x6dc25f84b908f6) (w 0xcbc021800e804b 0x640bd82d7036e 0x4404a8055026e 0x11ec0aa804c801f)) (q (w 0x64410d84d1042e 0x2b2007c00f0072 0x132c23d86e9080a 0x17ec414819109a2) (w 0x48c05c80b70166 0xe8c0bd80250252 0x5c09b80190872 0x62c008802100aa))) (q (q (w 0x640918129001e 0x62c0088055026e 0x460d5866a801f 0x1c007818b0259) (w 0xecc10d844e800f 0x5e05c819a801f 0x42c05a81c3022a 0x5c0a284ae8033)) (q (w 0x9608580b50386 0x48a014c2950029 0x254016c60d085e 0x155c0058034805f) (w 0x9c01080d100e2 0x5ac0d8400b81a2 0x19cc06b810f047e 0x6bc07c80f30a7a)))) (q (q (q (w 0x40af8179006a 0x2c037802102c6 0x1bc00c81a1000e 0x4a2005c0070016) (w 0x31c2a7402782da 0x153a01ac0070bfa 0x19940a7863d024e 0x144c21482db009e)) (q (w 0x9c01a80950c1e 0xc01981b70cb6 0x211c08f800b000e 0x1a2c00783f88017) (w 0x682007c4a709be 0x2c05880278316 0x4e400f4033800e 0xc09186ab02c6))) (q (q (w 0x2b430f401f8252 0x86c34584a90dd2 0x3c14a849b0972 0x30c1c282d101be) (w 0x410280030216 0x7c0948123039a 0x84005817b0316 0x48c2a88033000e)) (q (w 0xb6c015400f8316 0x177c28085e30bd6 0x5200fc0030002 0xd3409185510216) (w 0x2c003818b001e 0x1e017814102f6 0x2e0528895087d 0x1c400380370002))))) (q (q (q (q (w 0x19cc38e8114801f 0x2ec06540158b1e 0x204411481148057 0x427080e28067) (w 0x47c077858f0066 0x540388007006e 0x1c01b811f01de 0x3c08f401580e2)) (q (w 0x2cc009400f802a 0x39400c86731156 0x314007401381de 0x1c0388037023e) (w 0xce04d80068033 0x11dc0948127003d 0xac01ac0070002 0x3c00980190066))) (q (q (w 0xc08f8675002a 0x440388007006e 0x25c19480c0801f 0x2bc14d8351017e) (w 0xa5438a80408023 0x30c1a8822f1076 0x434c803101e2 0xdc00780ef0006)) (q (w 0xfa009c071000e 0x4400080070066 0x3c07780010026 0x460388007006e) (w 0x204402981010019 0x163c270811101c6 0xdc000800b01de 0xd1c045400b80e2)))) (q (q (q (w 0x2bc2a880e900c6 0x3c008800b01de 0xa4061400d800e 0x5628785ec8027) (w 0x7a00cc0330251 0xcc01281230196 0x49c077801b002a 0xdc00780110016)) (q (w 0x40068071000e 0x50c07a40198032 0x32a00bc0170386 0xd407780d506d2) (w 0x29c00c8033002e 0x30c41d8013044a 0x400a8003016a 0x3c008800b0036))) (q (q (w 0x340778071006e 0x3400d8477000e 0x400780110016 0x1c4003803701de) (w 0x1c01681828017 0x62c01140078016 0x58c0da80f48017 0x172006c01d0272)) (q (w 0x2c00380090452 0x32004c17b026e 0x4dc005818b0006 0x48c416800702f6) (w 0xc0c049400d8316 0x1b5c11780f504d2 0xf40a887390a92 0x1409a80210012)))))) (q (q (w 0x4a40018001001a 0x62c09b800b02f6 0x9a000c027000e 0x2c0bd800101b2) (w 0x6090802f000e 0x40c6842f0c65 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h59 h62 h95 h107 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2521952 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1329 82),(R (R Z2906 u119 119) u128 128),Z4092⟩,⟨Z388,(R Z1794 u107 107),Z3399,Z388⟩,⟨Z796,Z2056,Z3903,Z796⟩,⟨Z1052,Z2479,(R Z3996 u107 107),Z1052⟩⟩,⟨⟨(R u65 Z117 65),Z1421,Z3015,(R Z4114 u107 107)⟩,⟨Z501,Z1892,Z3543,Z501⟩,⟨Z819,(R u98 Z2152 98),Z3925,Z819⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),Z4022,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R u125 Z1491 125),Z3111,Z4134⟩,⟨Z604,Z1985,Z3716,Z604⟩,⟨(R u82 Z901 82),Z2230,(R (R Z3950 u14 14) u107 107),(R u82 Z901 82)⟩,⟨Z1212,Z2690,Z4048,Z1212⟩⟩,⟨⟨Z334,(R u98 (R u65 Z1695 65) 98),(R u127 (R u125 Z3165 125) 127),(R Z4157 u62 62)⟩,⟨(R (R Z749 u31 31) u47 47),Z2028,Z3829,(R (R Z749 u31 31) u47 47)⟩,⟨Z960,Z2367,(R Z3970 u107 107),Z960⟩,⟨Z1231,Z2783,(R Z4068 u107 107),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,Z2912,Z4098⟩,⟨(R Z401 u70 70),(R u34 Z1813 34),Z3465,(R Z401 u70 70)⟩,⟨Z806,Z2062,Z3909,Z806⟩,⟨Z1065,(R (R Z2486 u111 111) u128 128),Z4006,Z1065⟩⟩,⟨⟨(R u65 Z127 65),Z1426,(R u63 (R u59 Z3024 59) 63),(R Z4118 u107 107)⟩,⟨Z512,(R u34 Z1922 34),Z3617,Z512⟩,⟨Z823,(R u98 Z2160 98),Z3933,Z823⟩,⟨(R Z1176 u95 95),(R (R Z2641 u119 119) u123 123),Z4030,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1606,(R (R Z3118 u123 123) u128 128),Z4138⟩,⟨Z615,(R Z2006 u111 111),Z3758,Z615⟩,⟨(R u82 Z907 82),Z2262,(R Z3955 u14 14),(R u82 Z907 82)⟩,⟨Z1216,Z2710,Z4053,Z1216⟩⟩,⟨⟨Z341,(R u98 Z1735 98),(R u125 Z3211 125),Z4162⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z2041,Z3854,(R (R (R Z774 u77 77) u95 95) u111 111)⟩,⟨Z964,Z2371,Z3976,Z964⟩,⟨Z1262,Z2800,Z4073,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1389 u95 95) u123 123),(R u125 Z2956 125),Z4104⟩,⟨(R u13 (R u1 Z417 1) 13),(R u98 Z1829 98),Z3491,(R u13 (R u1 Z417 1) 13)⟩,⟨Z811,Z2068,Z3915,Z811⟩,⟨Z1075,Z2537,Z4011,Z1075⟩⟩,⟨⟨Z139,Z1432,(R u63 (R u59 Z3031 59) 63),(R Z4122 u107 107)⟩,⟨Z543,(R u98 Z1942 98),Z3639,Z543⟩,⟨Z829,(R u59 Z2180 59),(R Z3939 u62 62),Z829⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),Z4037,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z317,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 (R u125 Z3151 125) 127),Z4144⟩,⟨(R u13 Z634 13),Z2011,Z3764,(R u13 Z634 13)⟩,⟨(R u82 Z914 82),Z2268,(R (R Z3960 u14 14) u62 62),(R u82 Z914 82)⟩,⟨Z1223,(R u125 Z2743 125),Z4059,Z1223⟩⟩,⟨⟨Z345,(R u98 Z1740 98),Z3318,(R Z4166 u62 62)⟩,⟨Z782,Z2045,Z3881,Z782⟩,⟨(R u82 Z998 82),Z2380,(R Z3980 u62 62),(R u82 Z998 82)⟩,⟨Z1274,Z2859,Z4077,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1393 u95 95) u123 123),Z2995,Z4110⟩,⟨(R Z455 u77 77),Z1850,Z3498,(R Z455 u77 77)⟩,⟨Z815,(R Z2116 u107 107),Z3919,Z815⟩,⟨(R (R Z1126 u70 70) u94 94),(R u34 (R u18 Z2560 18) 34),(R Z4015 u62 62),(R (R Z1126 u70 70) u94 94)⟩⟩,⟨⟨(R Z188 u66 66),Z1438,Z3071,Z4129⟩,⟨Z555,Z1958,Z3680,Z555⟩,⟨(R u82 (R u65 Z862 65) 82),Z2224,(R Z3945 u14 14),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,Z2679,Z4043,Z1192⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3161 125) 127),(R Z4151 u62 62)⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z2020,Z3813,(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨Z948,(R (R Z2324 u77 77) u111 111),Z3965,Z948⟩,⟨Z1227,Z2753,Z4063,Z1227⟩⟩,⟨⟨Z353,Z1764,Z3337,Z353⟩,⟨Z786,Z2052,Z3899,Z786⟩,⟨(R u82 Z1009 82),(R (R Z2459 u47 47) u64 64),Z3988,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R Z2884 u55 55) u64 64),(R Z4082 u107 107),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1334 82),(R (R Z2907 u119 119) u128 128),Z4094⟩,⟨Z398,(R Z1796 u107 107),Z3460,Z398⟩,⟨Z797,Z2059,Z3905,Z797⟩,⟨Z1053,(R (R Z2482 u111 111) u128 128),Z3998,Z1053⟩⟩,⟨⟨(R u65 Z118 65),Z1423,Z3016,(R Z4115 u107 107)⟩,⟨Z504,Z1893,Z3582,Z504⟩,⟨Z820,(R u98 Z2154 98),Z3927,Z820⟩,⟨(R (R Z1155 u31 31) u55 55),Z2594,(R Z4023 u107 107),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1494 u77 77) u94 94) u95 95),Z3112,Z4135⟩,⟨Z608,Z1991,Z3719,Z608⟩,⟨(R u82 Z902 82),Z2233,(R Z3951 u14 14),(R u82 Z902 82)⟩,⟨Z1213,Z2691,(R Z4049 u62 62),Z1213⟩⟩,⟨⟨Z335,(R u34 Z1719 34),(R u127 (R u125 Z3166 125) 127),Z4158⟩,⟨Z755,Z2031,Z3830,Z755⟩,⟨Z961,Z2368,Z3972,Z961⟩,⟨Z1232,Z2793,Z4069,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,(R u125 Z2943 125),Z4100⟩,⟨(R Z402 u70 70),(R u98 Z1826 98),Z3467,(R Z402 u70 70)⟩,⟨Z807,Z2063,Z3912,Z807⟩,⟨Z1071,(R Z2487 u128 128),Z4008,Z1071⟩⟩,⟨⟨(R u65 Z128 65),Z1427,(R u63 (R u59 Z3025 59) 63),(R Z4119 u107 107)⟩,⟨Z519,(R u98 Z1932 98),Z3618,Z519⟩,⟨Z824,(R u98 Z2161 98),Z3936,Z824⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z4031,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R (R Z1631 u31 31) u64 64),(R (R Z3119 u123 123) u128 128),Z4139⟩,⟨Z616,(R (R Z2008 u111 111) u119 119),Z3761,Z616⟩,⟨(R u82 Z909 82),Z2265,(R Z3957 u14 14),(R u82 Z909 82)⟩,⟨Z1217,(R (R Z2726 u55 55) u61 61),(R Z4054 u107 107),Z1217⟩⟩,⟨⟨Z342,(R u98 Z1736 98),Z3220,Z4163⟩,⟨(R (R Z775 u95 95) u111 111),Z2042,Z3861,(R (R Z775 u95 95) u111 111)⟩,⟨Z966,Z2374,Z3977,Z966⟩,⟨Z1264,Z2802,Z4074,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1390 u95 95) u123 123),(R Z2962 u123 123),Z4105⟩,⟨(R u13 (R u1 Z424 1) 13),(R u98 Z1836 98),Z3493,(R u13 (R u1 Z424 1) 13)⟩,⟨Z812,Z2100,Z3916,Z812⟩,⟨(R u82 Z1103 82),Z2538,Z4012,(R u82 Z1103 82)⟩⟩,⟨⟨Z146,Z1433,(R u63 (R u59 Z3035 59) 63),(R (R Z4123 u62 62) u107 107)⟩,⟨Z544,(R u98 Z1943 98),Z3641,Z544⟩,⟨(R u18 (R u1 Z833 1) 18),(R u59 Z2190 59),(R Z3940 u14 14),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2647,Z4038,Z1182⟩⟩,⟨⟨Z320,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 (R u125 Z3152 125) 127),Z4147⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z2014,Z3799,(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2269,Z3962,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,(R u125 Z2744 125),Z4060,Z1224⟩⟩,⟨⟨Z346,(R u98 Z1742 98),Z3325,(R Z4167 u62 62)⟩,⟨Z783,Z2046,Z3895,Z783⟩,⟨(R u82 Z999 82),(R (R Z2456 u47 47) u64 64),Z3982,(R u82 Z999 82)⟩,⟨Z1277,(R (R Z2880 u55 55) u64 64),(R Z4078 u62 62),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1394,Z3003,Z4111⟩,⟨Z486,Z1866,Z3536,Z486⟩,⟨Z816,(R u98 Z2145 98),Z3921,Z816⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),(R Z4016 u62 62),Z1129⟩⟩,⟨⟨(R Z190 u66 66),Z1439,(R u59 Z3079 59),Z4130⟩,⟨(R Z560 u107 107),(R (R Z1982 u47 47) u55 55),Z3684,(R Z560 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2227,(R Z3946 u14 14),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,Z2680,Z4044,Z1202⟩⟩,⟨⟨Z331,(R u98 (R u65 Z1689 65) 98),(R u127 (R u125 Z3162 125) 127),(R Z4152 u62 62)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z2021,Z3817,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z950,Z2329,Z3966,Z950⟩,⟨Z1228,(R (R Z2778 u22 22) u62 62),(R Z4064 u62 62),Z1228⟩⟩,⟨⟨Z378,Z1769,Z3339,Z378⟩,⟨Z787,Z2053,Z3900,Z787⟩,⟨(R u82 Z1011 82),(R (R Z2460 u47 47) u64 64),Z3992,(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),Z2897,Z4084,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1337 u94 94),(R (R Z2909 u119 119) u128 128),Z4096⟩,⟨Z399,(R u34 Z1802 34),Z3463,Z399⟩,⟨Z804,Z2060,Z3906,Z804⟩,⟨Z1057,(R (R Z2484 u111 111) u128 128),Z4000,Z1057⟩⟩,⟨⟨(R u65 Z125 65),Z1424,(R u63 (R u59 Z3019 59) 63),(R Z4116 u107 107)⟩,⟨(R Z507 u66 66),Z1894,Z3602,(R Z507 u66 66)⟩,⟨Z821,(R u98 Z2157 98),(R Z3929 u107 107),Z821⟩,⟨Z1156,Z2624,Z4025,Z1156⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z3113,Z4136⟩,⟨Z613,Z1997,Z3724,Z613⟩,⟨(R u82 Z903 82),Z2242,(R Z3952 u14 14),(R u82 Z903 82)⟩,⟨Z1214,Z2696,Z4050,Z1214⟩⟩,⟨⟨Z336,(R u34 (R Z1729 u2 2) 34),(R u125 Z3175 125),Z4160⟩,⟨(R (R Z772 u77 77) u111 111),Z2039,Z3831,(R (R Z772 u77 77) u111 111)⟩,⟨Z962,Z2369,Z3974,Z962⟩,⟨Z1233,Z2794,Z4070,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1375,(R u125 Z2945 125),(R Z4102 u62 62)⟩,⟨Z404,(R u98 Z1827 98),Z3488,Z404⟩,⟨Z808,Z2064,Z3913,Z808⟩,⟨Z1072,Z2488,Z4009,Z1072⟩⟩,⟨⟨(R u65 Z129 65),Z1429,(R u63 (R u59 Z3029 59) 63),(R Z4120 u107 107)⟩,⟨Z539,(R u98 Z1936 98),Z3619,Z539⟩,⟨Z825,(R u98 Z2163 98),Z3937,Z825⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2644 u123 123),(R Z4033 u62 62),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1649,(R (R Z3120 u123 123) u128 128),(R Z4140 u62 62)⟩,⟨Z617,(R (R Z2009 u111 111) u119 119),Z3762,Z617⟩,⟨(R u82 Z910 82),Z2266,(R Z3958 u14 14),(R u82 Z910 82)⟩,⟨Z1218,(R u125 Z2731 125),Z4056,Z1218⟩⟩,⟨⟨Z343,(R u98 Z1737 98),(R (R Z3229 u94 94) u128 128),(R Z4164 u62 62)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z2043,Z3866,(R (R (R Z776 u77 77) u95 95) u111 111)⟩,⟨Z967,Z2375,Z3978,Z967⟩,⟨Z1265,Z2804,Z4075,Z1265⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1391 u123 123),Z2992,Z4107⟩,⟨(R u65 Z446 65),(R u98 Z1837 98),Z3495,(R u65 Z446 65)⟩,⟨Z813,(R Z2112 u107 107),(R Z3917 u62 62),Z813⟩,⟨(R u82 Z1109 82),Z2539,Z4013,(R u82 Z1109 82)⟩⟩,⟨⟨Z172,Z1436,(R u63 (R u59 Z3036 59) 63),Z4124⟩,⟨Z546,(R u98 Z1948 98),Z3649,Z546⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2192 u47 47),(R Z3942 u14 14),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R Z2671 u20 20),(R Z4039 u107 107),Z1190⟩⟩,⟨⟨Z328,(R (R Z1657 u95 95) u128 128),(R u127 (R u125 Z3153 125) 127),Z4148⟩,⟨(R (R Z719 u70 70) u77 77),Z2017,Z3800,(R (R Z719 u70 70) u77 77)⟩,⟨Z917,(R Z2271 u107 107),Z3963,Z917⟩,⟨Z1225,Z2745,Z4061,Z1225⟩⟩,⟨⟨Z347,(R u98 (R Z1745 u66 66) 98),Z3328,Z347⟩,⟨Z784,Z2047,(R Z3896 u14 14),Z784⟩,⟨(R u82 Z1000 82),(R Z2457 u47 47),Z3984,(R u82 Z1000 82)⟩,⟨Z1286,(R (R Z2881 u55 55) u64 64),Z4080,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1413,Z3004,Z4112⟩,⟨Z497,(R Z1877 u5 5),Z3540,Z497⟩,⟨Z817,(R u98 Z2148 98),Z3923,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z4019,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1440,(R u59 Z3080 59),Z4131⟩,⟨Z565,(R (R Z1983 u47 47) u55 55),Z3686,Z565⟩,⟨(R u82 (R u65 Z866 65) 82),Z2228,(R Z3948 u14 14),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1210,Z2681,Z4046,Z1210⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1692 65) 98),(R u127 (R u125 Z3163 125) 127),Z4155⟩,⟨(R (R Z723 u70 70) u94 94),Z2025,Z3823,(R (R Z723 u70 70) u94 94)⟩,⟨Z951,Z2358,Z3968,Z951⟩,⟨Z1229,Z2781,Z4066,Z1229⟩⟩,⟨⟨Z384,Z1778,Z3378,Z384⟩,⟨Z794,Z2054,Z3901,Z794⟩,⟨Z1023,Z2472,Z3994,Z1023⟩,⟨(R u82 Z1323 82),Z2898,Z4086,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,(R (R Z2910 u119 119) u128 128),Z4097⟩,⟨(R Z400 u70 70),(R u34 Z1803 34),Z3464,(R Z400 u70 70)⟩,⟨Z805,Z2061,(R Z3907 u107 107),Z805⟩,⟨Z1063,(R (R Z2485 u111 111) u128 128),Z4004,Z1063⟩⟩,⟨⟨(R u65 Z126 65),Z1425,(R u63 (R u59 Z3023 59) 63),(R Z4117 u107 107)⟩,⟨(R Z509 u66 66),Z1903,Z3614,(R Z509 u66 66)⟩,⟨Z822,(R u98 Z2158 98),Z3931,Z822⟩,⟨Z1161,Z2630,Z4027,Z1161⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z3117,Z4137⟩,⟨Z614,(R (R Z2005 u111 111) u119 119),Z3756,Z614⟩,⟨(R u82 Z906 82),Z2261,(R Z3954 u14 14),(R u82 Z906 82)⟩,⟨Z1215,Z2699,Z4052,Z1215⟩⟩,⟨⟨Z340,(R u98 Z1730 98),(R u125 Z3209 125),(R Z4161 u62 62)⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z2040,Z3832,(R (R (R Z773 u77 77) u95 95) u111 111)⟩,⟨Z963,Z2370,Z3975,Z963⟩,⟨Z1234,Z2795,Z4072,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,Z2947,(R Z4103 u107 107)⟩,⟨Z406,(R u98 Z1828 98),Z3489,Z406⟩,⟨Z810,Z2065,Z3914,Z810⟩,⟨Z1074,Z2525,Z4010,Z1074⟩⟩,⟨⟨(R u65 Z130 65),Z1430,(R u63 (R u59 Z3030 59) 63),(R Z4121 u107 107)⟩,⟨Z541,(R u98 Z1937 98),Z3620,Z541⟩,⟨Z828,(R u59 Z2178 59),Z3938,Z828⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z4035,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z4142⟩,⟨(R u13 Z631 13),(R (R Z2010 u111 111) u119 119),Z3763,(R u13 Z631 13)⟩,⟨(R u82 Z912 82),Z2267,(R Z3959 u14 14),(R u82 Z912 82)⟩,⟨Z1222,(R u125 Z2734 125),Z4058,Z1222⟩⟩,⟨⟨Z344,(R u98 Z1739 98),Z3317,Z4165⟩,⟨Z777,Z2044,Z3868,Z777⟩,⟨(R u82 Z997 82),Z2376,Z3979,(R u82 Z997 82)⟩,⟨Z1273,Z2805,Z4076,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1392 u95 95) u123 123),Z2994,Z4109⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),Z3496,(R u65 Z447 65)⟩,⟨Z814,(R Z2114 u107 107),(R Z3918 u14 14),Z814⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2557 18) 34),Z4014,(R u82 Z1115 82)⟩⟩,⟨⟨Z185,Z1437,(R u63 (R u59 Z3037 59) 63),Z4128⟩,⟨Z550,(R Z1955 u70 70),Z3670,Z550⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,(R Z3944 u14 14),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1191,Z2678,Z4041,Z1191⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3154 125) 127),Z4150⟩,⟨(R (R Z720 u77 77) u94 94),Z2019,Z3801,(R (R Z720 u77 77) u94 94)⟩,⟨(R Z941 u20 20),(R Z2273 u107 107),Z3964,(R Z941 u20 20)⟩,⟨Z1226,(R Z2749 u119 119),Z4062,Z1226⟩⟩,⟨⟨Z349,Z1746,Z3335,Z349⟩,⟨Z785,Z2051,Z3897,Z785⟩,⟨(R u82 Z1007 82),(R (R Z2458 u47 47) u64 64),Z3986,(R u82 Z1007 82)⟩,⟨Z1287,(R (R Z2883 u55 55) u64 64),(R Z4081 u107 107),Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1418 u20 20) u26 26),Z3007,(R Z4113 u62 62)⟩,⟨Z498,Z1882,Z3542,Z498⟩,⟨Z818,(R u98 Z2151 98),Z3924,Z818⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),Z4021,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1446,(R u59 Z3081 59),(R Z4132 u62 62)⟩,⟨Z598,(R (R Z1984 u47 47) u55 55),Z3688,Z598⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2229,(R Z3949 u14 14),(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1211,Z2682,Z4047,Z1211⟩⟩,⟨⟨Z333,(R u98 (R u65 Z1694 65) 98),(R u127 (R u125 Z3164 125) 127),Z4156⟩,⟨Z724,Z2027,Z3826,Z724⟩,⟨Z952,Z2359,Z3969,Z952⟩,⟨Z1230,Z2782,Z4067,Z1230⟩⟩,⟨⟨Z387,Z1791,Z3395,Z387⟩,⟨Z795,Z2055,Z3902,Z795⟩,⟨Z1038,Z2474,(R Z3995 u107 107),Z1038⟩,⟨(R u82 Z1328 82),Z2904,Z4090,(R u82 Z1328 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
