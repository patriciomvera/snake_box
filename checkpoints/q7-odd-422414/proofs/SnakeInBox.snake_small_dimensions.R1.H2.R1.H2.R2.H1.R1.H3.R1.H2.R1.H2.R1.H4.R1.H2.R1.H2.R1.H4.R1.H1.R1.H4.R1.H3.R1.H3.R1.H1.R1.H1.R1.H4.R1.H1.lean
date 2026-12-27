import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s1987604 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 66524279136281) (lf 1080994218401956012) (lf 1687630)) (node (lf 1253401) (lf 4228341791) (lf 8389615707) (lf 1253401)) (node (lf 1482925) (lf 114363102478534) (lf 3424565) (lf 1482925)) (node (lf 62125695688749) (lf 68725718556701) (lf 85771570872336) (lf 62125695688749))) (node (node (lf 110511187435657) (lf 136902151184537) (lf 13577312605488242360368) (lf 128658296356966)) (node (lf 50029859659787) (lf 1630279) (lf 16980484317) (lf 50029859659787)) (node (lf 1035927981531660455) (lf 1080978823360118928) (lf 3162439) (lf 1035927981531660455)) (node (lf 132503030833297) (lf 194621209362531) (lf 86871887822876) (lf 132503030833297))) (node (node (lf 11745239183) (lf 102816351084699) (lf 134156727894226) (lf 11745239183)) (node (lf 103914386137229) (lf 15638143177) (lf 2040001) (lf 103914386137229)) (node (lf 58827026554891) (lf 14832803989) (lf 3457383) (lf 58827026554891)) (node (lf 133603213631667) (lf 127008761233574) (lf 100067235512366) (lf 133603213631667))) (node (node (lf 99516339658901) (lf 103916399599773) (lf 8121147447) (lf 99516339658901)) (node (lf 10671538318) (lf 14027432139) (lf 3178785) (lf 10671538318)) (node (lf 11879686285) (lf 16711884953) (lf 3375481) (lf 11879686285)) (node (lf 12685058197) (lf 109412288176132714901618730) (lf 105565599039546) (lf 12685058197)))) (node (node (node (lf 1630345) (lf 66524279021593) (lf 7584211023) (lf 138552290541646)) (node (lf 119309428007061) (lf 1581121) (lf 8255332411) (lf 119309428007061)) (node (lf 56628003282983) (lf 1712209) (lf 3522871) (lf 56628003282983)) (node (lf 62126769446959) (lf 139103053766813) (lf 105562780467216) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 9150449853405433495704) (lf 16174948529) (lf 138553901154406)) (node (lf 102815008792731) (lf 1646791) (lf 1007735) (lf 102815008792731)) (node (lf 15637749927) (lf 14698586323) (lf 3359067) (lf 15637749927)) (node (lf 8855301943827497320616) (lf 16242229475) (lf 1277980) (lf 8855301943827497320616))) (node (node (lf 11745353871) (lf 102816283967642) (lf 2007157) (lf 11745353871)) (node (lf 990878240020267148) (lf 1663051) (lf 3187075) (lf 990878240020267148)) (node (lf 129205167038635) (lf 14161600663) (lf 3457387) (lf 129205167038635)) (node (lf 1482805) (lf 66528037642313) (lf 131953073193006) (lf 1482805))) (node (node (lf 1237015) (lf 106115557073053) (lf 2039929) (lf 1237015)) (node (lf 4362330141) (lf 14832771277) (lf 3260709) (lf 4362330141)) (node (lf 1433647) (lf 104576584825608357357961242) (lf 3187075) (lf 1433647)) (node (lf 93696104730989123407855638) (lf 129758144512170) (lf 128655343566906) (lf 93696104730989123407855638)))) (node (node (node (lf 1368215) (lf 106115288719529) (lf 7449960495) (lf 131956025983066)) (node (lf 972878684850667668) (lf 12953559217) (lf 2072701) (lf 972878684850667668)) (node (lf 127005338443943) (lf 132505178595533) (lf 3473723) (lf 127005338443943)) (node (lf 106114751783085) (lf 995415378645057692) (lf 128652524994576) (lf 106114751783085))) (node (node (lf 112161730035853) (lf 33539064422427) (lf 67627817787443) (lf 133057014022256)) (node (lf 102265185861787) (lf 1892551) (lf 974943) (lf 102265185861787)) (node (lf 15637881001) (lf 133055538430163) (lf 3539291) (lf 15637881001)) (node (lf 32439284441139) (lf 108203214782563847118798886) (lf 105563719991326) (lf 32439284441139))) (node (node (lf 114910844559503) (lf 68723570860085) (lf 136905641320629) (lf 114910844559503)) (node (lf 990895282651824268) (lf 120410416455883) (lf 3449251) (lf 990895282651824268)) (node (lf 128655344107691) (lf 14094483606) (lf 3441009) (lf 128655344107691)) (node (lf 93091568025198314593337364) (lf 1117024664621465800) (lf 113261912113206) (lf 93091568025198314593337364))) (node (node (lf 10671562903) (lf 9298023808194401697964) (lf 13872496543862660726840) (lf 10671562903)) (node (lf 1946361873) (lf 14832738445) (lf 3359023) (lf 1946361873)) (node (lf 91277957943849737030778894) (lf 121510733373595) (lf 3539325) (lf 91277957943849737030778894)) (node (lf 101167352135846) (lf 68727060930667) (lf 138550948364346) (lf 101167352135846)))) (node (node (node (lf 10268844169) (lf 136901614297241) (lf 1974385) (lf 1966192)) (node (lf 50029859676187) (lf 1679561) (lf 14020088513050138345532) (lf 50029859676187)) (node (lf 12282355879) (lf 132505178595473) (lf 3522881) (lf 12282355879)) (node (lf 106114751783057) (lf 6376087583) (lf 100065759117336) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 94905178124558541550600218) (lf 111830139851395168316571698) (lf 138554706460786)) (node (lf 1286173) (lf 14564270279) (lf 2072825) (lf 1286173)) (node (lf 58827026571307) (lf 14295916693) (lf 3309923) (lf 58827026571307)) (node (lf 11289920815357093109778) (lf 127558852821190) (lf 126454441230366) (lf 11289920815357093109778))) (node (node (lf 936845489248256136) (lf 106115557187757) (lf 1117027414004367540) (lf 936845489248256136)) (node (lf 86441664369572064459407374) (lf 119860593524939) (lf 3383707) (lf 86441664369572064459407374)) (node (lf 11879686315) (lf 16711885013) (lf 3359091) (lf 11879686315)) (node (lf 16443154611) (lf 67627280850987) (lf 128655075131446) (lf 16443154611))) (node (node (lf 12282224791) (lf 4362592303) (lf 16711884985) (lf 12282224791)) (node (lf 1297071878934036496) (lf 44535523106831) (lf 3506479) (lf 1297071878934036496)) (node (lf 96768768688270) (lf 120960977551514) (lf 3441023) (lf 96768768688270)) (node (lf 1515577) (lf 132507057873101) (lf 128655746220096) (lf 1515577))))) (node (node (node (node (lf 1171593) (lf 66524279119897) (lf 1135039063399170220) (lf 126457662455886)) (node (lf 5972893719) (lf 4228309039) (lf 8389615675) (lf 5972893719)) (node (lf 12081004712) (lf 114363102478478) (lf 3359031) (lf 12081004712)) (node (lf 35737416622121) (lf 121510733455517) (lf 86871082516496) (lf 35737416622121))) (node (node (lf 2885902347) (lf 9150449853405433594024) (lf 132507057856689) (lf 131956831289446)) (node (lf 50031738740763) (lf 179227241021511) (lf 16980484285) (lf 50031738740763)) (node (lf 3825606697) (lf 1080978823360086160) (lf 3244363) (lf 3825606697)) (node (lf 106114751733905) (lf 194621209395299) (lf 102265050841116) (lf 106114751733905))) (node (node (lf 13892722831) (lf 103366643826858) (lf 134156727894194) (lf 13892722831)) (node (lf 121506572181645) (lf 14564270217) (lf 1974465) (lf 121506572181645)) (node (lf 10994736881380184383498) (lf 14564352199) (lf 3539303) (lf 10994736881380184383498)) (node (lf 102266796671155) (lf 1908841) (lf 105564793733166) (lf 102266796671155))) (node (node (lf 117108525703317) (lf 139100906021037) (lf 7986896999) (lf 117108525703317)) (node (lf 87421510402190) (lf 14832738507) (lf 3277089) (lf 87421510402190)) (node (lf 15906250925) (lf 1117012018828214424) (lf 3424633) (lf 15906250925)) (node (lf 16443220149) (lf 130307900334283) (lf 119859250413626) (lf 16443220149)))) (node (node (node (lf 1237135) (lf 106115288719541) (lf 7584210991) (lf 1785946)) (node (lf 119309428007049) (lf 4362575921) (lf 8255266907) (lf 119309428007049)) (node (lf 56628540153895) (lf 62127843434573) (lf 3359035) (lf 56628540153895)) (node (lf 62125695688721) (lf 139103053717661) (lf 113259361976336) (lf 62125695688721))) (node (node (lf 112711552868493) (lf 9150449853405299277976) (lf 1085497268139327664) (lf 131957099724906)) (node (lf 120407194837147) (lf 15503843527) (lf 1007727) (lf 120407194837147)) (node (lf 12416589993) (lf 16309199059) (lf 3391835) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 16242262243) (lf 128653330300956) (lf 8855234388183685070992))) (node (node (lf 13892837519) (lf 1548349) (lf 68727597867123) (lf 13892837519)) (node (lf 990895282651873428) (lf 58829979639883) (lf 3285391) (lf 990895282651873428)) (node (lf 129205167055019) (lf 14497235142) (lf 3285391) (lf 129205167055019)) (node (lf 7852171315) (lf 66528037642281) (lf 136351119769646) (lf 7852171315))) (node (node (lf 30238650343447) (lf 139101174472877) (lf 13872496543863466164312) (lf 30238650343447)) (node (lf 2080579601) (lf 15906513101) (lf 3309861) (lf 2080579601)) (node (lf 91277957943850287122169894) (lf 104576584825608357357895706) (lf 3375485) (lf 91277957943850287122169894)) (node (lf 93696104730989123407757334) (lf 129758144315562) (lf 131953878499386) (lf 93696104730989123407757334)))) (node (node (node (lf 1630359) (lf 106115288719513) (lf 7449927759) (lf 138553095848026)) (node (lf 972878684850667656) (lf 12953526449) (lf 14020088513050675347548) (lf 972878684850667656)) (node (lf 12282306727) (lf 114912858316945) (lf 3506491) (lf 12282306727)) (node (lf 97318524526737) (lf 1135028616763703452) (lf 131951059927056) (lf 97318524526737))) (node (node (lf 1171471) (lf 32439015923739) (lf 64329148424243) (lf 136355548954736)) (node (lf 119857371906203) (lf 7047028807) (lf 909407) (lf 119857371906203)) (node (lf 8560118009301034123400) (lf 14564368595) (lf 3318163) (lf 8560118009301034123400)) (node (lf 63225878454323) (lf 108203214782563847118569510) (lf 113260301500446) (lf 63225878454323))) (node (node (lf 792713258540826760) (lf 68723570860077) (lf 139104664576213) (lf 792713258540826760)) (node (lf 1302559) (lf 129206509478091) (lf 3482023) (lf 1302559)) (node (lf 1417261) (lf 1777753) (lf 3457393) (lf 1417261)) (node (lf 12416622771) (lf 1117024664621465768) (lf 119858981978166) (lf 12416622771))) (node (node (lf 12282175639) (lf 9298010295745849426076) (lf 16712114361) (lf 12282175639)) (node (lf 4362313753) (lf 15906480269) (lf 3408175) (lf 4362313753)) (node (lf 97318524510375) (lf 120410684874907) (lf 3359103) (lf 97318524510375)) (node (lf 101167352135830) (lf 68726792478765) (lf 113262583201856) (lf 101167352135830)))) (node (node (node (lf 11342651529) (lf 106115288703129) (lf 13577312605488510992464) (lf 1982578)) (node (lf 50031738724379) (lf 1745097) (lf 16980549869) (lf 50031738724379)) (node (lf 127005875364007) (lf 132505178579089) (lf 3547567) (lf 127005875364007)) (node (lf 132503030849681) (lf 6375989279) (lf 105563317338136) (lf 132503030849681))) (node (node (lf 25840603750411) (lf 94905178124557991190806554) (lf 134706483716307) (lf 138555109113976)) (node (lf 103914386186389) (lf 15638012103) (lf 2072817) (lf 103914386186389)) (node (lf 58827831877675) (lf 14832836821) (lf 3342691) (lf 58827831877675)) (node (lf 102816619602099) (lf 127558852821158) (lf 128653464518686) (lf 102816619602099))) (node (node (lf 936845489248239752) (lf 106115557187741) (lf 1135043461982617780) (lf 936845489248239752)) (node (lf 87421577519247) (lf 128657491853515) (lf 3473695) (lf 87421577519247)) (node (lf 12684992683) (lf 14564368537) (lf 3391859) (lf 12684992683)) (node (lf 12685090997) (lf 109412288176133265261609034) (lf 131953610063926) (lf 12685090997))) (node (node (lf 1302679) (lf 4362592287) (lf 136904835801273) (lf 1302679)) (node (lf 160532187676712) (lf 100949364644900102929465358) (lf 3522863) (lf 160532187676712)) (node (lf 96768768655502) (lf 120410617757850) (lf 3473791) (lf 96768768655502)) (node (lf 66524279136309) (lf 132507057873069) (lf 131954281152576) (lf 66524279136309))))) (node (node (node (node (lf 1237129) (lf 66524816023593) (lf 7584211051) (lf 128656685744206)) (node (lf 101715094446217) (lf 4228309023) (lf 8255332459) (lf 101715094446217)) (node (lf 1368103) (lf 114363102445710) (lf 3424567) (lf 1368103)) (node (lf 62125695688745) (lf 139103053766861) (lf 95667175669776) (lf 62125695688745))) (node (node (lf 5033517067) (lf 9150449853405433594008) (lf 16175177905) (lf 133056342933606)) (node (lf 50031738707987) (lf 13893181639) (lf 139104664395965) (lf 50031738707987)) (node (lf 11879653543) (lf 1080978823225868432) (lf 3457359) (lf 11879653543)) (node (lf 132503030800529) (lf 133606435250403) (lf 105563585773596) (lf 132503030800529))) (node (node (lf 96217938927759) (lf 103366643826842) (lf 134156727763122) (lf 96217938927759)) (node (lf 121508719730837) (lf 15638012041) (lf 138555110064320) (lf 121508719730837)) (node (lf 102816082665643) (lf 14564352151) (lf 3359083) (lf 102816082665643)) (node (lf 133053122248883) (lf 66528037642343) (lf 1425454) (lf 133053122248883))) (node (node (lf 116560313385109) (lf 139100906021021) (lf 7986896951) (lf 116560313385109)) (node (lf 2080612377) (lf 15906480331) (lf 3178789) (lf 2080612377)) (node (lf 15906349229) (lf 1794139) (lf 3449251) (lf 15906349229)) (node (lf 31339772796951) (lf 129207851638955) (lf 1523770) (lf 31339772796951)))) (node (node (node (lf 1368207) (lf 101717107974297) (lf 7449960551) (lf 126458467762266)) (node (lf 828746454143238280) (lf 11806208975238779568176) (lf 8255266875) (lf 828746454143238280)) (node (lf 56628540203047) (lf 62127843434513) (lf 3391803) (lf 56628540203047)) (node (lf 62126769446953) (lf 139103053652125) (lf 119856431841296) (lf 62126769446953))) (node (node (lf 112711552966797) (lf 1531963) (lf 1990771) (lf 136355146301546)) (node (lf 120409073885339) (lf 1695943) (lf 1007711) (lf 120409073885339)) (node (lf 11879653513) (lf 133605361361107) (lf 3473755) (lf 11879653513)) (node (lf 8855301943827363070096) (lf 1892455) (lf 95668115193886) (lf 8855301943827363070096))) (node (node (lf 13892968591) (lf 35738222026781) (lf 68727597867093) (lf 13892968591)) (node (lf 990895282651873420) (lf 50033081278475) (lf 3293443) (lf 990895282651873420)) (node (lf 102266259734699) (lf 14497235094) (lf 3375473) (lf 102266259734699)) (node (lf 4094107701) (lf 136904835915945) (lf 102266795671606) (lf 4094107701))) (node (node (lf 30238650327059) (lf 139101174472861) (lf 13872496543863466164280) (lf 30238650327059)) (node (lf 4362330137) (lf 14027432077) (lf 3326245) (lf 4362330137)) (node (lf 91277957943850287122169870) (lf 104576584825607806998102042) (lf 3391869) (lf 91277957943850287122169870)) (node (lf 93696104730988573316399126) (lf 129207784521898) (lf 133053390143546) (lf 93696104730988573316399126)))) (node (node (node (lf 1630375) (lf 101717107875993) (lf 7449927727) (lf 1884262)) (node (lf 1269787) (lf 106115490054320) (lf 14020088513050675347516) (lf 1269787)) (node (lf 127005875314855) (lf 132505178595529) (lf 3522875) (lf 127005875314855)) (node (lf 106114751783081) (lf 1135028616763637916) (lf 85772107743256) (lf 106114751783081))) (node (node (lf 25840603766799) (lf 94905178124558541550665770) (lf 111830139851395719213367378) (lf 138554572243056)) (node (lf 119859250954395) (lf 5973352521) (lf 778303) (lf 119859250954395)) (node (lf 1400875) (lf 14832804051) (lf 3514795) (lf 1400875)) (node (lf 32439284424723) (lf 108203214782563297027211302) (lf 119857371365406) (lf 32439284424723))) (node (node (lf 936828446616682632) (lf 68723570860061) (lf 139104664576181) (lf 936828446616682632)) (node (lf 2080595991) (lf 129207314784459) (lf 3514795) (lf 2080595991)) (node (lf 4094009387) (lf 66526426865689) (lf 3482023) (lf 4094009387)) (node (lf 12685058227) (lf 1117024664621220008) (lf 1490998) (lf 12685058227))) (node (node (lf 1253527) (lf 4362592315) (lf 136905641107641) (lf 1253527)) (node (lf 4362313745) (lf 8707854109071898132620) (lf 3440943) (lf 4362313745)) (node (lf 792729753094504590) (lf 120960977617098) (lf 3383707) (lf 792729753094504590)) (node (lf 101167352037526) (lf 68727060930637) (lf 1572928) (lf 101167352037526)))) (node (node (node (lf 13490135177) (lf 106115288604825) (lf 13577312605488510992432) (lf 2031736)) (node (lf 32437673615379) (lf 1745101) (lf 16980549853) (lf 32437673615379)) (node (lf 15503581351) (lf 132505178546321) (lf 3293509) (lf 15503581351)) (node (lf 106114751766673) (lf 1859683) (lf 1245208) (lf 106114751766673))) (node (node (lf 43433863667727) (lf 103916399648939) (lf 134706483585203) (lf 43433863667727)) (node (lf 121506572230805) (lf 14564335817) (lf 2072769) (lf 121506572230805)) (node (lf 32438747488267) (lf 16443449557) (lf 3359079) (lf 32438747488267)) (node (lf 133602945179827) (lf 1044962122311188646) (lf 131951999451166) (lf 133602945179827))) (node (node (lf 3422773267) (lf 103916399665309) (lf 8121147507) (lf 3422773267)) (node (lf 10671571094) (lf 1679437) (lf 3490079) (lf 10671571094)) (node (lf 15906218155) (lf 16711885001) (lf 3424627) (lf 15906218155)) (node (lf 12416622741) (lf 109412288176133265261609002) (lf 133053121708086) (lf 12416622741))) (node (node (lf 12282224791) (lf 4228341815) (lf 8389615731) (lf 12282224791)) (node (lf 1417385) (lf 100949364644900102929432590) (lf 3277107) (lf 1417385)) (node (lf 96218677297294) (lf 1810525) (lf 3506559) (lf 96218677297294)) (node (lf 35737953558553) (lf 139104127639725) (lf 136352327729216) (lf 35737953558553))))) (node (node (node (node (lf 1368201) (lf 66524816023577) (lf 7584211047) (lf 131955220676686)) (node (lf 119307280490633) (lf 4228243487) (lf 8255332443) (lf 119307280490633)) (node (lf 30239724216359) (lf 113813011087502) (lf 3473719) (lf 30239724216359)) (node (lf 35737416622097) (lf 121510733389981) (lf 102264245534736) (lf 35737416622097))) (node (node (lf 95118293082253) (lf 9150418326558640242840) (lf 16175145137) (lf 136354877866086)) (node (lf 50031738707979) (lf 15503794375) (lf 1139544861982818492) (lf 50031738707979)) (node (lf 12416524455) (lf 1728595) (lf 3490127) (lf 12416524455)) (node (lf 132504104607889) (lf 15705358563) (lf 119857237147676) (lf 132504104607889))) (node (node (lf 113811198713999) (lf 103366643761306) (lf 133605831098546) (lf 113811198713999)) (node (lf 846763051944411276) (lf 8560262142083443769480) (lf 3162371) (lf 846763051944411276)) (node (lf 129204361732267) (lf 14564253847) (lf 3391851) (lf 129204361732267)) (node (lf 133053390684339) (lf 66527500754985) (lf 126455514972206) (lf 133053390684339))) (node (node (lf 116560313417877) (lf 106115557138589) (lf 7986798647) (lf 116560313417877)) (node (lf 2080612369) (lf 13758980237) (lf 3227941) (lf 2080612369)) (node (lf 15906218125) (lf 104576584825608357357961290) (lf 3473785) (lf 15906218125)) (node (lf 93696104730989123407855654) (lf 129758144512202) (lf 126456320278586) (lf 93696104730989123407855654)))) (node (node (node (lf 1630351) (lf 136901614297269) (lf 7449960527) (lf 128657491050586)) (node (lf 972861642219094152) (lf 12953559225) (lf 8255135803) (lf 972861642219094152)) (node (lf 11745435815) (lf 62127843418129) (lf 3440955) (lf 11745435815)) (node (lf 62126769446929) (lf 1135028616763703500) (lf 1179664) (lf 62126769446929))) (node (node (lf 112161729937549) (lf 33539064487979) (lf 67627817787491) (lf 138554169589866)) (node (lf 120409073901723) (lf 15503843527) (lf 1007679) (lf 120409073901723)) (node (lf 15637815465) (lf 16309248211) (lf 3490139) (lf 15637815465)) (node (lf 1466419) (lf 108203214782563847118798918) (lf 100066161770526) (lf 1466419))) (node (node (lf 1187857) (lf 68723839311931) (lf 68727597867061) (lf 1187857)) (node (lf 8117414155484147122316) (lf 12175256455500821782538) (lf 3350935) (lf 8117414155484147122316)) (node (lf 128654538801323) (lf 14497136790) (lf 3408241) (lf 128654538801323)) (node (lf 7852236853) (lf 128108608430249) (lf 105565330604086) (lf 7852236853))) (node (node (lf 10671562903) (lf 139100905906333) (lf 13872496543863466033208) (lf 10671562903)) (node (lf 4362330129) (lf 15906611405) (lf 3162411) (lf 4362330129)) (node (lf 91277957943850287122137102) (lf 121510733439179) (lf 3416479) (lf 91277957943850287122137102)) (node (lf 101717107957927) (lf 1941613) (lf 136351925076026) (lf 101717107957927)))) (node (node (node (lf 891803995751956616) (lf 136901614297257) (lf 7449731119) (lf 1917034)) (node (lf 32437673631771) (lf 178126521466952) (lf 14020088513050675216444) (lf 32437673631771)) (node (lf 15503532199) (lf 114912858284177) (lf 3375425) (lf 15503532199)) (node (lf 97318524493969) (lf 6376087631) (lf 86871619387416) (lf 97318524493969))) (node (node (lf 43432789811215) (lf 94905178124558541550665754) (lf 111830139851395719213367346) (lf 136355683172466)) (node (lf 119859250970779) (lf 14027399367) (lf 14093861976347205419070) (lf 119859250970779)) (node (lf 32438747504683) (lf 16443416787) (lf 3162467) (lf 32438747504683)) (node (lf 63225878470707) (lf 127008828350631) (lf 1294366) (lf 63225878470707))) (node (node (lf 936845489248256140) (lf 106115557187765) (lf 134706483601589) (lf 936845489248256140)) (node (lf 17044242358287) (lf 129207314800843) (lf 3547567) (lf 17044242358287)) (node (lf 4094042157) (lf 66526426767385) (lf 3539313) (lf 4094042157)) (node (lf 12148170901) (lf 1925227) (lf 126456051843126) (lf 12148170901))) (node (node (lf 12282175639) (lf 4362592311) (lf 16712016089) (lf 12282175639)) (node (lf 4362280977) (lf 1695823) (lf 3457327) (lf 4362280977)) (node (lf 96768768688294) (lf 120960977617050) (lf 3408255) (lf 96768768688294)) (node (lf 100617260679318) (lf 68727060930605) (lf 126456722931776) (lf 100617260679318)))) (node (node (node (lf 92919001391241) (lf 136902151184553) (lf 13577312605488510795824) (lf 2064508)) (node (lf 32437673615371) (lf 14228750536) (lf 16980549821) (lf 32437673615371)) (node (lf 15503646887) (lf 1080978823360118984) (lf 3342661) (lf 15503646887)) (node (lf 132504104607917) (lf 63229100089443) (lf 136349643374616) (lf 132504104607917))) (node (node (lf 10671497359) (lf 103916399583387) (lf 133605898215603) (lf 10671497359)) (node (lf 121506572230797) (lf 15638077641) (lf 2040049) (lf 121506572230797)) (node (lf 58827831894059) (lf 16443482325) (lf 3424615) (lf 58827831894059)) (node (lf 133603213615283) (lf 127558852591782) (lf 136350046027806) (lf 133603213615283))) (node (node (lf 1220629) (lf 139100906021045) (lf 8121147495) (lf 1220629)) (node (lf 10671571086) (lf 6241787981) (lf 3522847) (lf 10671571086)) (node (lf 12685025453) (lf 14564270233) (lf 3252619) (lf 12685025453)) (node (lf 16443187381) (lf 109412288176133265261412394) (lf 136351656640566) (lf 16443187381))) (node (node (lf 1499287) (lf 4228341807) (lf 8389615723) (lf 1499287)) (node (lf 1482921) (lf 100949364644899552838074382) (lf 3309875) (lf 1482921)) (node (lf 1450033) (lf 68725718605853) (lf 3539327) (lf 1450033)) (node (lf 66524816023607) (lf 130307900154029) (lf 119860592590926) (lf 66524816023607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171231ec32f0695 0x170a31fc58f0316 0x1622320c18b031e 0x161632085850312) (w 0x190620384090c05 0xc0a321c2bd053d 0xd3a322c307056e 0x117c1d7464780ea)) (q (w 0x192e2c284208c93 0x171e311840b0b8d 0x171c20384150b91 0x19362ba853c8b8f) (w 0x159427a464f8a2e 0x194e0b5853f0ca3 0x195630a83c50c39 0x146232bc5750a2d))) (q (q (w 0x15942b1451989ae 0x158c2b285508cb3 0x3b42db45638842 0x19761d283b88cb7) (w 0xc1432fc00b069d 0x198e1af829e8cc3 0x1702332c57509e1 0x11aa333c27904ee)) (q (w 0x12da334c3c508be 0x1582335c4d90ae6 0x15d42b9466d8aea 0x19c632685608cdf) (w 0x101c1e28669075e 0x15d4285467388be 0x19d603880e08a17 0x15822a0c4d30a81)))) (q (q (q (w 0x19de25b866f8cde 0x19e622f8669080e 0x140a278c65709e1 0x2c18346578cda) (w 0x19ee16b83748cdb 0xdd233ec12907a9 0x2c182467f865e 0x1a0e17086428d03)) (q (w 0x15d42a64685860a 0xa7a2b9c5730d0f 0x137a344c313062e 0x52c0be44df89ae) (w 0x1a36086816a8d17 0xf9a2b1c5630cd1 0x1532347c3750876 0x15f425b46918cca))) (q (q (w 0x173c14285b08afb 0x122c24685e28d27 0x1a1634283068d2b 0x175e22f84610bad) (w 0x175c2ef84670c4d 0x192e1e2864a8baf 0x1a5e30583990b6d 0x163a34cc13f02d9)) (q (w 0x4741df469b81de 0x1a7e03e80e28d3b 0xa32350c1ff03cd 0x77c22d46a3849e) (w 0x113c12884948d4b 0xadc15e834e8d4f 0x14f6343853c8d53 0x1a0a188c311053d))))) (q (q (q (q (w 0x46c1dd46878666 0x1ab610d81028d57 0x1492357c07101b9 0x14d429345258aaa) (w 0x141227cc4f90a4f 0x15d429444d189a2 0x178c24085f08d63 0x144e26a85128d67)) (q (w 0x14ba35ac56f0a19 0x1ac42b545138a26 0xa5c267851e8d6f 0xaac18046b989da) (w 0x15e62bc84b68d77 0xde2356c21d0d59 0x198a35ec38505a2 0x134c27b466386b6))) (q (q (w 0x140e2ba85028d7f 0x15ea360c4f502dd 0x13de25b84f70aaa 0x135c27d46c382de) (w 0x1b162b7856c89f7 0x187226ac4d509b9 0x13762ea85f503fe 0x125a363c1910205)) (q (w 0x132c27e46c988fa 0x13b2265c4e90372 0x16ba267c0fb099e 0xa0c2e144ed84ee) (w 0x170e0a583ea89fb 0x1b2e2e784610bf9 0x1754366c4610c39 0x1b461d283e88d9f)))) (q (q (q (w 0x1412295c56f0a55 0x31403345058ca2 0x183a062c1e10682 0x17a634a85e9091e) (w 0xeca328c11b077d 0xe7c30b4695878a 0x32236ac61b0da7 0x26430546d7870e)) (q (w 0x6ec12146d98b52 0x134c2a946db84ae 0x1714208861689a7 0x187c1bf860a8aa7) (w 0x5941f546dd8b52 0x15d42a246df82b6 0x8e2371c5610dc3 0x892372c255027e))) (q (q (w 0x89a112c22901fe 0x1572113c0fd0202 0x15d42ac42298aca 0x157605780dc8ab3) (w 0x15d607e81010445 0x1832373c2ad002d 0xc1a2e9c5d3021a 0x4c416346e9855a)) (q (w 0x1bae2b08470858f 0x912376c0af01bd 0x182a377c1d303b6 0x131a378c601072e) (w 0x3ec00084e50ad2 0x1bd6073858e8de7 0x22adc56f0ab5 0xf7a263c4c9098e)))))) (q (q (q (q (q (w 0x1b142a744c98a8a 0x132626c84c88a8b 0x153e0f5865708e1 0x13ca37bc15902a1) (w 0x167a286c50d0ade 0x172a2cfc1fd03fe 0x16722e5c5ef027e 0x6dc11d46f981ca)) (q (w 0x145237dc4b5095a 0x1ec07044d789ae 0x1bf612785f28a2b 0x38237fc50b0ad5) (w 0xfbc1f447018096 0xb5c1834703826a 0x1c1e1e284708e0b 0xe6e300839b0b6d))) (q (q (w 0x1b9a384c69705ae 0x16a2096c125025a 0x3ac2c746e781ca 0x1522386c5b70e17) (w 0x1446288870f8aaa 0x8e2388c1b7046d 0x151a288c3df0a22 0x1a440b645478ade)) (q (w 0x1bc602586f08d23 0x11c2389c10d03cd 0x61c2c947158786 0x164e0b481890b92) (w 0x12622e4c4b10e0d 0xfc420f470787e2 0x14fe2b2853e8e2f 0xd4238cc2ab060d)))) (q (q (q (w 0xa7a38dc011002a 0xa94180471d8676 0x1c8600a834e8e3f 0xd42343c687069d) (w 0x6bc0fb4723855a 0x1c9e19a829e8e4b 0x1262394c00f01c1 0x1bca26cc4d90ad6)) (q (w 0x110a379c1b1036a 0x7040fb472b873a 0x1ae635c80fa8e5b 0xe4e1c9829d0729) (w 0xe561c282d506f1 0x1102323c6630c8d 0xcb41bb872f867e 0x1cc616b8300865b))) (q (q (w 0x72c21884cb01f5 0xdec17183768863 0x1cce0e084468997 0x19be25b866f08dd) (w 0x15da39ac45d0896 0x12dc1b387378a56 0xafc15b83be8e73 0xd9c26c85288e77)) (q (w 0x10141f883da89b3 0x1554296452988fe 0x12e430e45498a92 0xaac1a845558c3e) (w 0x1cfe0e084428e7b 0x11123a0c0a901bd 0x12da3a1c449035e 0x8540fa47458aee))))) (q (q (q (q (w 0x15bc2bb47478226 0x124c2b6c4b70ada 0x147e28f82968adf 0x12522bbc0190119) (w 0xa142e047498ad6 0xee400a83ba8e97 0x1d3e03e80e08e9b 0xf14324867108e1)) (q (w 0x106c29e83ae8c93 0x19c626b857e8a7b 0x14223a8c4b70476 0x7a42bf85098a36) (w 0x4c1a6451b896e 0x3c18047538696 0xab433647558606 0x95411b47578e46))) (q (q (w 0x1d6e1a987528eb3 0x1d7600a801303e9 0x12da3afc07f03e5 0xfc07045738ae6) (w 0xee433e83c08ec3 0x11d623a81f28cfb 0x1523b1c0a30475 0xe741d747658032)) (q (w 0x1d9e051836a875f 0x110214bc51d052d 0x76422d451d873a 0x1d823b4c441088e) (w 0x14d4297476180f6 0x14d633884b68a5f 0x8da338c2d907cd 0x1d2c2d645358a6a)))) (q (q (q (w 0x1d2e19d87528b5b 0x1cde25b873706d1 0xd2a3b5c25b0489 0x1bc434b476d8556) (w 0x1a9e24186a68de3 0x1a8a3a3c0730e8d 0x9dc350427584ea 0x1a8624186e484ef)) (q (w 0x1362325c4070c95 0x101c29e44d98902 0x626680008a7b 0x3ea266c4e501f5) (w 0x13a407d44e589ce 0x3ee27580fa89cf 0x12da0e8c50103a1 0x15ec25b44e98afe))) (q (q (w 0x7462b281d0896f 0x1482275c5690a6d 0x15a427745018ad2 0x13962af84e489df) (w 0x2273c54b09cd 0x14cc14b40018a66 0x9de2308276852f 0x382290c27f0d41)) (q (w 0x26c3ac4533801a 0xad615a86b88a6f 0x13fa20fc573083d 0xcd439744ff8002) (w 0x110c19b84468a97 0x37e04a80de866f 0x14722afc52b0e89 0xe74223451d864e))))))) (q (q (q (q (q (q (w 0x15a603d80dc8acb 0x15922bdc3270889 0x1caa2b2c1af064e 0xfc420f457f835e) (w 0x1a861588350883f 0x13661f882cb09b1 0x125c29b843306d1 0x14de0ae84028867)) (q (w 0xe7c33486e30a51 0x12c28a439f8896 0xfdc1fa86b88cd3 0xdfc04d84328d47) (w 0x1b8e15083508867 0xd9a372c00f06a1 0xb2c39c472b8596 0xe3414f472f881e))) (q (q (w 0x1ca41a747398716 0x1d66198834a8e53 0x1dbe04a832706d1 0xf9a3b8c3a50ed1) (w 0xcac2204773874a 0x1dc1a7445388a6 0x1dde22a84428eeb 0x1a823bcc2e700a9)) (q (w 0xcbc3a946a180fe 0x1df6153834a8ef7 0x1dfe1e082bb0775 0x129622284a50489) (w 0x9123c0c6a50ebd 0xb8c3384783815a 0xd3a338c3a50ee6 0x6bc0f447858562)))) (q (q (q (w 0x11540df84428f0f 0x63410282748f13 0xc2c1fa841a831b 0xa6c1538758840b) (w 0xe1c1c1829e8617 0xfb417785368707 0x1ec3c243f587ce 0x1e2e03d834e8a6f)) (q (w 0x71a3c6c0ab01b9 0x1e3e0fb81f503a6 0xa7a3c8c079023e 0x5321aec35d06b2) (w 0x1e4e1f383ed07fe 0x190a3cac07f0f09 0x90a321c33b05d2 0x11d422141c5838a))) (q (q (w 0x1e5e0a4824288eb 0x9123ccc2e9053d 0x9c029479b8382 0x1e7e0e0875e8f3b) (w 0xee2219c2550865 0x5740a647a18556 0x1986156866082bb 0x1b223d1c38306f1)) (q (w 0xa6c1c846c98896 0xf1c08583b08f4b 0xf1e171871c8217 0x1c7a169c2d30601) (w 0x7540e14315862a 0x1c9e17187268e3f 0xcc23d3c1af0885 0xb0433e47a98666))))) (q (q (q (q (w 0xbac14f47ab8772 0x1ebe28982388f5b 0x158a3d8c4d70471 0xe741d84563878a) (w 0xb0409783d48f67 0x113c22686a28f6b 0xb9e173802e8f6f 0x19f23dcc09b06d1)) (q (w 0xfc33a467d874a 0x1ef610385de8f77 0x1a123dfc14b0491 0x1c8c156834f0666) (w 0xf241e586a28e47 0x1c5e20287168f83 0x1d9a383c47f0e0d 0xf940be4767891e))) (q (q (w 0x91a3e1c11d0782 0xccc22047c5815a 0x1040bd47c7867a 0x1f2e1d287c68f93) (w 0x1bde0bd86f702f9 0x90a16dc2e105b5 0x193c1d847cd837e 0x1f3e00480548c9f)) (q (w 0x1f4613482670205 0x11460df84510885 0x14a23e9c00f069d 0x4440bb451d8a3a) (w 0x5e400681768223 0x17940e0861a8fab 0x16da3ebc48308fa 0x16723ecc5a901d2)))) (q (q (q (w 0x7f60fe84dd06c2 0x1eb23edc4c30c31 0x1eb639883e70d52 0x434392c7250ba9) (w 0x13ec2ac816f0872 0x12cc25a85570a9a 0x1c1a3eec4ad0962 0x148612a85210dfe)) (q (w 0x1bfe15680430609 0xe6a3efc53f0761 0x190c1a547578eae 0x148a33dc67b0e62) (w 0x72e16781cb09ca 0x1a12167c011069d 0x4142a744e58016 0x148e1dc83c10786))) (q (q (w 0x140c1df85610e29 0x11140d781e90e36 0x187410085230756 0xd6c19e83590b3a) (w 0x1a433d84b1096a 0x1db403f85d506a6 0xe6c39e86970556 0x1cf4155876d09ca)) (q (w 0xe7c30f43598736 0x10a420084a70c32 0x5f40bd8145047e 0x17941bb800b060a) (w 0x7a408681b70b8a 0x185425884b503d6 0xd4c33d861706b2 0x187410082c900d2)))))) (q (q (q (q (q (w 0xd4403f85d506ba 0x1d5c16886630b3a 0xcf419d86970736 0x12ec30f439f8696) (w 0x172423786190896 0xd4c25885030ac2 0x7ac082839e8803 0x1a425884b50802)) (q (w 0x17541ae861d0402 0x198c2ce835100fe 0x186c1a5875705a2 0xd6430a839b0d2e) (w 0xd2c1cd835109ca 0xe7c3e384e4873f 0x19ec1a58351074e 0xab41ac86970736))) (q (q (w 0x192c2aa43598736 0xc9c30f84bd0fba 0xd6434b832f0c36 0x72a1cfc63f0b8a) (w 0x10d408481410272 0x5bc0b685290872 0x153427d86e10ab2 0x1b541cf87170aae)) (q (w 0xeb41d487ad0c2e 0x12b425884b3096a 0x186c193836505ee 0xc240198345065e) (w 0xaf414f82dd001a 0x18fc2e283730602 0xca4342804d0086 0xe6c1ac83430d2e)))) (q (q (q (w 0x4d427d816c8273 0xeac21083eb0aae 0x18541df83c10786 0xbac2e2863f0272) (w 0xa7c026800d0086 0xc040198309057a 0x12cc25a83730d0a 0x1a5c194832f0736)) (q (w 0xde209cc3590686 0xf020a0c6970e12 0xca41cd8685001a 0x72e1ac83430d2e) (w 0xca41cd804d0d09 0xb761ac83430d2e 0x1af430f87dd0e2d 0xc9c1cd82bd064a))) (q (q (w 0x10642e283450c36 0x72c30a86d50c2e 0x1a5c1ac832f0756 0xb7431f81390282) (w 0x19543ee842085ef 0xbdc18082d106ba 0x186c193839b0966 0x1b542e283450686)) (q (w 0xcbc1d581cb0c2a 0x4e40a0869706b2 0x167209cc2dd0c7e 0xc04168866301d6) (w 0x10c2c781390612 0x16dc1a1839b001a 0x1a14019869706b2 0xd0c34b83290736))))) (q (q (q (q (w 0x1bfc38540eb86b2 0xb44331859d0d06 0xd642db83290736 0xc5418841398d2e) (w 0x3ac30c81390602 0xd64194839b0686 0x4fc34840eb8d2e 0x19b41a741398e2e)) (q (w 0xe6c156839b01d6 0x167418b870a8283 0xb4414f82a50c8e 0x5042db83590652) (w 0x3ac330839b0d2e 0x1d541cd40eb8736 0x1a5c1ac80eb06de 0xdbc00586448283))) (q (q (w 0x3ac174829f0d52 0x50434b83590652 0x145402480eb8736 0x1ea41a7414181d6) (w 0xa9628a80ea8397 0xdec1bc83350f31 0x11040ec81c285a3 0xb6c18242dd888e)) (q (w 0xbde343830485b7 0x11b2180c3f30929 0xcbc22343118cb2 0x11040ec8446862b) (w 0x70c22341d9865e 0x7d20ecc32f03b2 0x1bc407043178236 0x16a2192c0eb00f6)))) (q (q (q (w 0x17521acc58f01ea 0x3dc2c741fd83fa 0xd9607a858e81ef 0x3ac05585a9007e) (w 0xc9407582a50ad2 0xdee31f87da86df 0x15a4075439b8282 0xa9401f839a873f)) (q (w 0xe6e075836f0bea 0x1ad411d86fb0e49 0x4fc1cd816d09e6 0x171425684b3096a) (w 0x179404a80330282 0xcbc30d800d015e 0xe7c06d800f06a2 0xe6e19280eb054a))) (q (q (w 0x7dc0fa820b038d 0x100625e861e87e7 0x5741f3441984aa 0x10e41ce815d87da) (w 0x106411b850f0452 0x185c1f985d5036e 0xdcc197861b0736 0x340078351064e)) (q (w 0x2ac06d85e50b52 0xa941cf8095015e 0x50425684b1096a 0x3ac1b785f5064a) (w 0x3ae32b81e881b7 0xb420a0c2ab0781 0x7a61838303056e 0x5aa114c18b0b0d)))))))) (q (q (q (q (q (q (q (w 0x6dc0f342a589f6 0x1c6417b873c864b 0x13c40b542f78556 0xe6e15583be86df) (w 0xaee16082bb069d 0xe7e28b850303cd 0x100a1f9c03902dd 0x3c1e0441982ca)) (q (w 0xaec1e84429801a 0x10d608686148577 0x9f40d882510469 0xfa417283ec8873) (w 0xe401e858285cb 0x16cc01a858a895b 0xc3421044ad895a 0x199c27e85ce8963))) (q (q (w 0xa1c14185ae8967 0x10d621a85d4896b 0x1712272c02900b5 0xfec1f444f18e26) (w 0xfa420c824689e7 0xf42d8441985ca 0x65436344fd8be6 0x1bc02480e08a1f)) (q (w 0x12d625a85ac80df 0x13b6349827b09d9 0x1a92291c1450205 0x5f22a7c443066e) (w 0x12407145578092 0xf061d283c081c7 0x90a2acc3a50775 0x49c0bb458b83b6)))) (q (q (q (w 0x7404745ad8256 0xff61fe83e8803b 0xd8a2c5c1d30b15 0x9fc2f245af8552) (w 0x1f407080490b8a 0x191602485148b93 0x9f42e4827f0b82 0x133c29d83a084fb)) (q (w 0x9f613e85e48b83 0x38a2e4c0450a29 0x4640fb40e380f6 0x3c0e586e48c97) (w 0x195e05782468397 0x199e2e282830ba9 0xd3c19983310e5a 0x34007864506a2))) (q (q (w 0x1ec06e80af01c2 0x1914333427d84fa 0xa1614285b68667 0x38a199c3330baa) (w 0x96c14a40e38152 0x15ee224857a8ccf 0x1f22336c11d02f5 0x1040ba467b821e)) (q (w 0xa320bac197021e 0x440bd439f873e 0xb7c15a46878016 0x106c0ab8123039a) (w 0x48e20e84950926 0xc8a0abc40b0841 0x16b20e6c3210532 0x107215ac0fd02a2))))) (q (q (q (q (w 0x8404742df878a 0xc8613287c48043 0x160a191c5010999 0x1ee2210c5a101ea) (w 0xb2c1b54501891e 0xc7618e829e8b07 0x4c42d6c2c107a9 0x4fc1ee447b88f6)) (q (w 0xb0415c865c8d23 0x1a5e2a781f28d27 0xf52354c483096d 0xc2429e46bd857e) (w 0x71e0e381f08a7b 0x171414086450b6d 0x340fa427f84fe 0x9a414a428181c2))) (q (q (w 0x1d404946c7833a 0x16da378c01b0dab 0x104434c469b8d36 0x1a6e34d85f48d33) (w 0x10e21ccc3990ecd 0x1fc32544398906 0x81620482048c97 0x7f2085c4610215)) (q (w 0x102425841fd8512 0x1a4624686908963 0x1cba37dc00b0dc9 0x104409c47098916) (w 0x10ce24384328273 0x1cd2348c4110d21 0xe5c384471388fa 0xcdc22d84428e13)))) (q (q (q (w 0x19262038648866f 0x5ea0f4c2d703d1 0x1dfc1ea47158232 0x2c0fa43bb8776) (w 0x18a41e2863a8e4b 0x163c18686008c53 0xfa417284028c77 0x18941e286368e5f)) (q (w 0x96412b81028e63 0x4040a786da8e6b 0x1d5e03b81f28db7 0xf82188c4490621) (w 0x6ec08145498a92 0x1e661e2846c8ecf 0x11023d6c14b0fa9 0x2b41bc47b9865e))) (q (q (w 0x1c1c2a287168f8b 0x6740d187668a8b 0x1f860e082428fbb 0x44089876703e5) (w 0xd4415c871c8fc7 0x3cc2d047e5869a 0x1c9600687248fcf 0xfa23f4c3ef0839)) (q (w 0x1d9a0b1c72f02c6 0x1fae0f981f5022a 0x15b623e856d0d91 0x15ee1b4857b092d) (w 0x15f4335852f0ad6 0x11742b646c98902 0x83c10b81028adb 0x85e1088102841f)))))) (q (q (q (q (q (w 0x1fb6301810d0ba1 0x1882329c6530761 0x169a3f7c4150822 0x104428845a7812e) (w 0x144613f848d027e 0x1fc630082cb0c15 0x169a3f9c48d0471 0x4d40bb45a78146)) (q (w 0xbe01780d08feb 0x1682192c27f0649 0xbea2d0c09b0146 0x1d7a17dc16d09f2) (w 0xa9427444f9835e 0x177c0868626854b 0x132c3f283768fef 0xaf431e47f9865e))) (q (q (w 0x9fc35442b7856e 0x1f1c2d783508d53 0x7643bd807f0cc6 0x14d20ecc3150482) (w 0x4342e2453584fe 0x1bec03f817d0baa 0x19341a883b1020a 0x11ac33985610542)) (q (w 0x19542aa84a90956 0x12e41d684bb0c32 0xf941ce832f0892 0x187c24d849d0d1e) (w 0x182c24686170906 0x11ae244861b091e 0xd4c23581d907d1 0xb5419783770ea6)))) (q (q (q (w 0x186c24d849d0d1e 0x185c247860b0912 0x120c30f84b9091a 0x1fc371864883b3) (w 0x7542ce81c3040e 0xf8c16a84a70cc6 0x186425e85f506e2 0x2c21b8c39d0976)) (q (w 0xe141c487e500f6 0x2c63a9837106ea 0x175426e80eb08e1 0x2c43fc806900fe) (w 0x155411684a9095e 0x195425e848d0c2e 0x12e41d684bb0c32 0x6bc3dc84830c3e))) (q (q (w 0x123c305832f088a 0x1d6c0ec84890c36 0x182c244861b065e 0x4341cf40b1891e) (w 0x12a425785d509ba 0x3ae2fa81890bea 0x3ac2e2817506c9 0x18642fa81af047a)) (q (w 0x92c25c84bd0976 0x16a412f82630206 0x3ae05885e504ca 0xdcc09285570165) (w 0x52c3df85c30faa 0x434327828c8167 0xe9c05985c50312 0x3ac2218445073a))))) (q (q (q (q (w 0x12a425584af075a 0x12ec30c83c50bea 0x13742ea84910aaa 0x127c12584b9097a) (w 0x98c08184a304ca 0x2ce05885e504be 0x624086836f0519 0xfa409a814b0b8a)) (q (w 0x186c1d484850c2e 0xeb412584a30166 0x2c42f284ab095e 0x175425d86190bea) (w 0x2ce25c84bd09ba 0x14fc236842f0761 0x3ae25484ab0cb2 0x15440b587030839))) (q (q (w 0x121430b80eb09ea 0x12bc1d6861b0752 0x12442aa83c50956 0x186425e85f50312) (w 0xfa430b41d98976 0xec41f783d9073a 0x141c2698541083a 0x4d412181af03ce)) (q (w 0x179425484ab095e 0x12442aa83c50162 0x62405984b909ba 0x12ec30c84bd0bea) (w 0x15fa12fc5d5021a 0x9dc1d883658892 0x1964268853f08da 0x97c0b584f506df)))) (q (q (q (w 0x12bc0c4810d03b2 0xf142fa84a90956 0x12442aa84bb0c32 0x12e425e84dd0baa) (w 0xec41b2861a84bf 0x14fc075846d04ee 0x12a4255865909a2 0x12ec30c83c50bea)) (q (w 0x13742ea84910aaa 0x186a075c4b9097a 0x122c242860b062a 0xd96121814b0c2e) (w 0xa84245863d0c15 0xfa40bf87e886e3 0x186a1bac14b0faa 0xecc1d8842f06e2))) (q (q (w 0xd4c1ba85410c2e 0x140c2b0847108da 0xd940d781e70a0e 0x179425484ab095e) (w 0x12ec30c83c50162 0x13742ea84910aaa 0x171405984b9097a 0x3ae075855104be)) (q (w 0x90c28481af04ed 0xe9c1d8814b0a86 0x12ac1d680eb073a 0x17d405885e50952) (w 0x12ec30c83c5097a 0x2cc2ea84910aaa 0x1a6a075c25f0b8a 0x1a2c13bc0410092))))))) (q (q (q (q (q (q (w 0xc8432b87d886cb 0x185c245860b0bea 0x1714075810506ca 0x179425e80b304be) (w 0x1bb434d40b38162 0x182c13b817b032e 0x186c3c481030916 0xd941d38617090a)) (q (w 0xeb425e80eb020a 0x97c2e280b3028a 0xd92059c0b10bca 0x40a075c119097a) (w 0x1e7c0a2825f8256 0x186c0be817b0f12 0x185c1d3848504ee 0x3ae08c84bd01d6))) (q (q (w 0x9de2db80ed0b39 0x16da03cc07900e6 0x182c2ce80ed0aba 0x1e4396861b090e) (w 0x179405984bd0bea 0x5241fe43218162 0xc843a3810306cb 0x186c1d484850c2e)) (q (w 0x1e40fb872d0376 0x179405984bd0bea 0x1cfa03cc3ad0162 0x5ac1d384f50622) (w 0x98c3f081350292 0x4d41ce86528377 0x6ec081858b0eee 0x12bc0ec81c10f3e)))) (q (q (q (w 0x17140c484a90956 0x12442aa83c501d6 0x17d41d680b10bca 0x41425d8619097a) (w 0x3ae05980790226 0xea424283650c2d 0x7e43cf87e30c36 0x17941d6807901d6)) (q (w 0x1f8203cc0b30162 0x82c10b80b38292 0x2bc3ec40eb851e 0x76637781bb815a) (w 0x5241f582d50c8d 0x764115810307f6 0x7dc00a8113098a 0x1e7c07585f500fe))) (q (q (w 0x185c3eb84810c16 0x187c23e861b08fe 0x76605885e500f2 0x90c12483730dbd) (w 0x11cc10784450292 0x17943eb879f03b2 0x186c240860b0162 0x187c23f861708fa)) (q (w 0x11e43bd41d980f2 0x186c240860b042f 0x8ae03c861f08fa 0x1dec222833d0d49) (w 0x1204305822b065e 0x1e430f847d0c36 0xf40f486008457 0x22c150801683d3))))) (q (q (q (q (w 0xe7411283b500ea 0x112430c84410986 0x1584238846f078a 0x43428385030a82) (w 0xd4c34585c509e2 0xcbc3bd86fb0e36 0x12a425584af0c3a 0x120430580b10bca)) (q (w 0x11fc30b847d0c36 0x7642ea80790c3e 0x85c11581af03f2 0x11f430d84810c16) (w 0x9da10bc0790c3e 0x6ec3fc807500f6 0xcc0f441bb8bea 0x2c40dd85e483d3))) (q (q (w 0x11f430d84810c16 0x15a20ddc0790c3e 0x2c42f28225815e 0x1e430f84810c16) (w 0xcb419787688457 0x13d429f83b1073a 0x12ac25781e902de 0x186c240860b0952)) (q (w 0x187c23f861708fa 0x130c30c83c500f2 0x16dc0dd84c10c3a 0x7642ea810d0456) (w 0xfa412083148623 0xec420e839d07de 0x13d4332853f0a9a 0x2c42f284a90956)))) (q (q (q (w 0x11f430d84810c16 0x1e430f847f0c2e 0x18742618619078a 0xfbc29e43158982) (w 0xfac18182a1073a 0x180416b870507da 0x5bc09a8033007a 0x12bc188831502d6)) (q (w 0x120430584a90956 0x1e430f847f0c2e 0x18742618619078a 0x8ac2db81bb0982) (w 0x5ae0ec85d5021a 0xc417982d507d5 0x4cc15f83d08063 0xc4029805b001a))) (q (q (w 0x95c11f82590206 0x1be40568019052a 0x1062018c0ad0b52 0x5c41d88135073a) (w 0x10c215fc6bf0a82 0x11b40f581e700da 0x1f9216bc4a9095e 0x3641bb84cb00d2)) (q (w 0x92420c8023087e 0x13ec0b881350286 0x13bc1d183b10a86 0x7ec26784cd0a76) (w 0x159c26d850705ae 0x61401881e9057e 0x5ac0bf81810c7e 0xeb406d8169021a)))))) (q (q (q (q (q (w 0x179425484ab095e 0x186c240860b0162 0x187c23f861708fa 0x85c0ec85d500f2) (w 0x18742618619078a 0x8ac2db81bb0982 0x90c14887d48047 0x143c3ea40318296)) (q (w 0x17140a58031037e 0x2c42f281bb0046 0x11fc30b847d0c36 0x58a011c0790c3e) (w 0x100a018c3e9084a 0xf4300407985e6 0x31c014838e8163 0x9ec2db41438196))) (q (q (w 0x5ae14385b68297 0x6ee2c985850bf5 0x1a642ec810d0c41 0x104430241d982de) (w 0x4ac0d441e9882e 0x8ae1f88690842f 0x7be12181ef02ed 0x92624787af06d5)) (q (w 0x1d7a13dc0db0cd5 0x19dc23642bf8a9e 0x70415f42d788fa 0xc0e0548568857f) (w 0x7d2188c4490f4d 0xc8608f831580e6 0xc5a196c5390741 0x4bc09883658d0e)))) (q (q (q (w 0xdae355811b0776 0xf721b8c11d0f91 0x101420f43758e1e 0xe163e1830686ef) (w 0x1c521bbc47f06ed 0x27c26343898e4a 0xfc41ba86a8813f 0x13a21bac483080a)) (q (w 0x63c258439f8f62 0x1b14295857a875b 0x9fc24487108767 0x5c406b81ec876b) (w 0x27604e809e81af 0x35c1298107099a 0x13ec3a882350872 0x120c27484d70a12))) (q (q (w 0x1b4263409f84fe 0x7b61d183b080db 0x4dc09e81070de5 0xec60c287b68747) (w 0x21e8c5170519 0xc6c18e403b8076 0xc7609f82348637 0x4fc34c850d0fe5)) (q (w 0x11fc240860e87b3 0x6e627f81b887c7 0x6e21d9c4810765 0x134336405d80ba) (w 0xfa61ff83ea8373 0x101430343ed8292 0x105430143fb881e 0x11fc30b43fd882e))))) (q (q (q (q (w 0x100e0c9817887ff 0x10662cf87bd0b31 0x1b0a20fc57302ad 0x10962338415021a) (w 0x13a2217c48b0c2d 0x181a218c45d090e 0x14d221cc4170816 0x120c309446b835e)) (q (w 0x11ce08a81c688e3 0x33223cc13f0bf1 0x184046449b804e 0x11c624784708947) (w 0x2ca254c5cb0c59 0x6f43ab40b384c6 0x6dc29a4263841a 0x1a428d44ab88ca))) (q (q (w 0x122c31744af835e 0x181a1f1c3e30c26 0x16e2258c60507e2 0x2263c5bf08be) (w 0x1d8a000c0a5014e 0x15241cc40a5827e 0x124a053c411027e 0x56408144cb8d6e)) (q (w 0x17ac09f862a89b7 0x18ec01c813889df 0x6aa27ac6010b1e 0x17aa27fc0ff0202) (w 0x122425542298452 0x11c623886b28957 0x140e24484830c71 0x140c2f8847d0bd9)))) (q (q (q (w 0x16dc37a85a88a07 0x143624585828a0f 0x14ee2ff80390b19 0x163429d818b02dd) (w 0x126229dc4390c22 0x192258c6090962 0x19606380cd0682 0x1cb229ec19d0529)) (q (w 0x1eac1a745438016 0x1cf4155843f0a93 0x179c22f85ee8aa3 0x155e02187228aab) (w 0x157622e845f0c49 0x18c22b3c4630c6d 0x15222b9c6350e26 0x1af418245498556))) (q (q (w 0x15fe00883ba8af7 0x189a239c0ff08e5 0x18ca2aec55d0ace 0xaac1a745678ae6) (w 0x15ce33586ea8557 0x5640184583878a 0x16163e882950356 0x162e3af81bd0205)) (q (w 0x107e22f83c5083d 0xc822c6c3f10add 0x440f845938426 0xa5436387dd0fd6) (w 0xd4c3ca459984b6 0x14f612c853c8b3f 0x19e2140c07d0501 0xfc3a745af8896))))))))) (q (q (q (q (q (q (q (q (w 0x16fe21f83bc8b73 0x6ea03cc16700f1 0x9fc11b41bb82d2 0x8e613f8238846f) (w 0x8d211dc27f0475 0x9fc34c423584fe 0xc9623283248b97 0xc721ecc27f07b1)) (q (w 0x9fc09c431d891a 0x92613f82488273 0x10922f5c27f0519 0x122c05244258506) (w 0x29e24780a6814b 0x76217dc41705f5 0x9fc1cf41d984fe 0x10ce13f8432873f))) (q (q (w 0x13d2278c46709e1 0xa1c06b44f584fe 0xa1e1d2844081af 0xb7a2f6c4c309d9) (w 0xe5c28642df880e 0xc7613f831c872f 0x762052c27f0149 0x6bc11b41d98fde)) (q (w 0x13bc0c585908a1b 0x1c4c31444ef827e 0x99c14a45918ae6 0x16a408281c709fe) (w 0x18fc01a80e702de 0x71e30c81690b1e 0xf2c1e4830f0d71 0x4e61868138861f)))) (q (q (q (w 0x18521e4c11b0775 0x187c30d86190b5e 0x188c20986068b5f 0x164439845ef8c82) (w 0x104c30045918ae6 0x16442b345f18c2a 0x160e20385828acf 0x5aa2c8c63f0c31)) (q (w 0x195416b45ff84fa 0x186430e861f0896 0xcda16bc55d0c36 0x18260e083a70db6) (w 0x11b40ab83b10835 0x4240f643b1878a 0x147c14b84cf0a72 0x1584102846d089e))) (q (q (w 0xd5c1aa84d30a82 0x160c0a986a90cd6 0x167432a860108be 0x42624186150206) (w 0xd5c1aa86a30245 0x15fa091c2090406 0x1e840a085490252 0x4e60c581388253)) (q (w 0x8da0a0c21108e5 0x1e120a9c255012e 0x38405786fb0f52 0x172a0f6c07d01ba) (w 0x1c2c2ce420389f6 0x11ec2df81f6840b 0x1bec3c2811f0562 0x82603e828101c2))))) (q (q (q (q (w 0x1f4a14bc77d053d 0x103c301435586a6 0x2960d780a48837 0x11243dc84430c16) (w 0x15e426b865908da 0x195422f848d09d2 0x185430e86170b6e 0x11ce1d385e50c32)) (q (w 0x186a0a8c15102ed 0x185a244c5e50912 0x1872246c5e5091a 0x1a52267c61508be) (w 0xd3c0fa82a1020a 0xe5a28fc0770426 0x48c2ce45398136 0x7e42ff82d68247))) (q (q (w 0x48e28f81228a83 0xd4c362853f09a6 0x16bc3a28579096e 0x1504140816b05ae) (w 0x187432a80230896 0x12f430c86150c36 0x171c2e2855d0986 0x147e25e861f0986)) (q (w 0x14f43f580770df1 0x14f62db85a90a0e 0x14f42c985990409 0x167c23742058b6e) (w 0x15e432c820503f2 0x117422581ed02d6 0x186c30e840b08fa 0x12f430f84c30c32)))) (q (q (q (w 0x1e7a0f6c5c50a3e 0x7b425e860901d6 0x1fc08f872c81d7 0x3ae0f680eb040b) (w 0x1f0423681f90ebd 0x12540d781b30702 0x16a412a81530ada 0x13a426b844b0c32)) (q (w 0x15e432c87450d8a 0x120c13f861b08ba 0xbdc30041b38bca 0x4140b78033007a) (w 0xa540bf807f03ea 0x71c363810304ce 0x186c22e86a90d7e 0x1864205827f0c3a))) (q (q (w 0x19ba0a0c1410bca 0x6cc0a081f90b3e 0x112c28f87910b6e 0x102c30e861b08ba) (w 0x120c13f84c30c32 0x187c07585c50bca 0xd542c14141897a 0x1f414080e103f2)) (q (w 0x13e40a941b388be 0x9fc27484d70b52 0x187c2f284830816 0x16720e3c5c50b6e) (w 0x5bc3858105062a 0x102c2c7863f006a 0x44c0fa41ed8b6e 0x7b4363858b00fe)))))) (q (q (q (q (q (w 0x117c35486bf038e 0x102c13f861d0c2a 0x187c2f284c30c32 0x19820e3c5c5097a) (w 0xf5c1d881090612 0x11cc2ce835306ae 0x82c10982110b06 0x19640d981c703f2)) (q (w 0x117c354857909a6 0x1864205861d0c2a 0x1794241827f0986 0x12f430f80eb0b8a) (w 0x1be2084c141085a 0x8242db85a90642 0x6ce26181090282 0x40c363863f09e9))) (q (q (w 0x7cc08a8551037a 0x171430b807f03ea 0x16120e3c5e50c32 0x4540de81030d8e) (w 0xe9403f81f503e6 0x50430f81b3038e 0x3ac25e84c30212 0xac423d83be81d7)) (q (w 0x4240758795023e 0x5cc12140eb8986 0x148c0f7410983e2 0x82c1498211051e) (w 0x47e1488388822b 0x6440ca87670211 0x3ac08a811f052a 0x112c1a981228213)))) (q (q (q (w 0x195430d85af05ae 0x14fc335856b0a9a 0x1864203827f0af2 0x187430a845f0986) (w 0x187c08485e50906 0x6f42874115897a 0x3ac08a864b0712 0x1c940098384822b)) (q (w 0x156c3a284090c02 0x9fc22e844b086e 0x18642f2861d0c36 0x6f428183ab0c3e) (w 0xd940d7839d0a1e 0x46c18b81f106d6 0x3ac26184bd022a 0x1f4c0bd40138212))) (q (q (w 0x160c1a981190d0e 0x7e4075861508be 0x130c30c80130526 0x12f430f84830c3a) (w 0x42608485e504fe 0x1fc0fb843f0d41 0xf240bb81470756 0x84408181090236)) (q (w 0x3ac009820b0526 0x75c06740138986 0x3ae20d8620819f 0x3ac20684130c09) (w 0x4262a5838e81d7 0x132208ac339011d 0x1c9c1fa4119826a 0x4e208fc54b0ed2))))) (q (q (q (q (w 0x63c2a240398072 0x4e603d87288247 0x23c04981dd00cd 0xfec204862a8283) (w 0x6ce007865e831f 0x3be07780e90b01 0x16d42d987090b75 0x36c0518368837b)) (q (w 0x7b626381bc838f 0x7be2e784670bed 0x1c220f8c1b30d3d 0x1c342ce41f388ce) (w 0x82e01e84248413 0x163c127863b0245 0x48e2fa86190c2e 0x93c1cc86b70e0d))) (q (q (w 0x182c30b87f10b6e 0x16c2108c5f50c32 0x3962d2859b01ca 0x1c1a109c0ed0b29) (w 0x15ac1ef83970462 0x15f4335870f0a5e 0x36c1f8827f0d52 0x9fc23586c88463)) (q (w 0xa6c1c7429181b6 0x15941b3429b8532 0xb2c09f831d07c2 0x36c37086b10a16) (w 0x3de07b859c85af 0x18b425482cb0491 0x36c116829108c2 0xda404a8568862b)))) (q (q (q (w 0x119c27b8170863b 0x422190c0db021a 0x42633883a505de 0xcfc26b850d0889) (w 0x12641c78571066a 0x11c41be83ef05de 0x104c2fb433f845a 0x1e5430a43558be6)) (q (w 0xa4430e86cf08be 0xdf412785b70146 0x17da1abc22d08e2 0x1d14365845f0f2a) (w 0x17f405183970a56 0xd5c2f985b10bf2 0x8b4238827f06fa 0x8e21abc0db097e))) (q (q (w 0x28c0e382398a26 0x93c1b3c5b706cb 0xe0622f855e86d7 0x16c42fe85f7038e) (w 0xb8c1f5813506d6 0xc9c19a838f05de 0xdf41ab81090ea6 0x4e4116847104fe)) (q (w 0x185a1abc0db097e 0xfaa1b5c601081e 0xe3c19f813505c6 0xc9c19a824f06ca) (w 0xdac084875306aa 0xdf41ab85b70146 0x182c09c822d08e2 0x12c209cc61f0986))))))) (q (q (q (q (q (q (w 0x17e219fc5f3049e 0x14ac1488397049e 0xd5606d827f0e8a 0x17e4118c2cb0461) (w 0x36c26c43578bf6 0xa441aa86fc86cb 0x7260e4845a86ab 0x1ca205ac0b503e1)) (q (w 0xc4424b41f180fa 0x117c2fb4311846e 0xc4412783858bfa 0x14c435884d70ad6) (w 0x18121c4c0a3038e 0x18620c7c3fb031e 0x12641d8c61707e2 0x1b1419f8357049e))) (q (q (w 0x11c413f833f8e8a 0xd5e06d818f045a 0xd5c10881f10d9d 0xd5e09c860b06fa) (w 0xf2612a809b0521 0x180430b82310c31 0x8c60c7822d08e2 0xf5e06d80130d9d)) (q (w 0xd5c09c837d0462 0x407d42318c16 0x17d2000c3f7089e 0x125c30c8001031a) (w 0x13a428c82910932 0x9fc2f787450d8a 0x93c2fa400181b6 0x1852000c001031b)))) (q (q (q (w 0x8b4238800108be 0x4e41be81090c3a 0xc9c18e40018462 0x17bc3a2852b0ea6) (w 0x16dc18ec0db04fe 0xdf43a98327038e 0x4242f787450a56 0x8b423881390462)) (q (w 0x175a1abc0db04fe 0x408483570026 0x630580db0462 0x9fc1be818f067d) (w 0x36c09c822d08e2 0x28c14842318212 0x11c41be831c8523 0xc7609c8231045a))) (q (q (w 0xdf419381c70b6d 0xc743a9822d08e2 0x8c42f787450a56 0x4e4116847104fe) (w 0xb5c2b5423181b6 0xe7416e42d78e0e 0x1b841a6852900fa 0x1c1c1b2856b064e)) (q (w 0x185c11682cb0c32 0x8440c6831d8c02 0xcfe09c837d0212 0xd5e30184670ba1) (w 0xe5a0f7c24f03dd 0xda21b2c3f10996 0x4d42b480950472 0x11c41be831d07d6))))) (q (q (q (q (w 0xbbc1938139045a 0x1d4c19a838f05c6 0x8c40f881ef01b6 0x4d41b341ef867e) (w 0xe3c17782e307d6 0x8443a98327066a 0x11c409c81ef06fa 0x1adc1cb4139845a)) (q (w 0x63409c41ef8e0e 0x135c05284428273 0xe5c0538531073a 0x176a052c0a30596) (w 0x4e2053c62308ce 0x1d92000c0010982 0x430541398366 0x3a410940018c3e))) (q (q (w 0x3421f81f681d3 0xc520f8c6fb0852 0x175403786cb049e 0x38404a835503e2) (w 0x16da0f8c07101ba 0x1fd2109c3550146 0x1714124811b0336 0x185c05180a50596)) (q (w 0x98c22d80db0b6e 0x1314127869b0d9e 0x11c40f882130bea 0xdf4300836b045a) (w 0xa6c19d83630212 0x185a052c60b0002 0x63c0c6861905ae 0x7bc02280de83e3)))) (q (q (q (w 0x171430c81230c2e 0x844305818d03e2 0x42405284bf0c02 0x116116847106fa) (w 0x171411d824f08f1 0x15ac02481af0622 0x14c4358869709ae 0x2541aa83690bae)) (q (w 0x3ac1d380dd01c2 0xe2410940a581b6 0x3ac1d3827f03da 0x182c1168471014a) (w 0xe9c3b48327068a 0x2340fb8574814b 0x124001800d029a 0x38405e86e5087e))) (q (q (w 0x1c41f383eb01ba 0x37e19d8363045a 0x18542db845f0521 0x17c430e818d0247) (w 0xb8c177837d01be 0x11c41be80a50c16 0xe3c14d8393045a 0x29602280010676)) (q (w 0x16ea06fc2770be9 0xa040fe418d8e56 0x16e42ea41ed83f2 0x17ac28b866b08ce) (w 0x17242e2818903da 0x93c25f861901ee 0x9fc2fa86150be2 0x29423880db06c2)))))) (q (q (q (q (q (w 0x1161168001008a 0x294022836101bd 0x14ac1cb40458002 0x1b3c06e8745012a) (w 0x103c1b1801300e2 0x180413f84c101b6 0x13041eb40a58c2e 0x16dc1cc852b0e8a)) (q (w 0xcec13f837d014a 0x180430b82cb081e 0x8b4238860b01b6 0x29602280010536) (w 0x1c4372876f01b9 0x3e20f6c0db0cea 0x138c03680d9006e 0xe7408584e7099a))) (q (q (w 0x94c16683270ed2 0x28c1cc81c704a2 0x14fc0f685b70246 0x15f42bc852b09aa) (w 0x17c430e85d50e8a 0x9fc30586010c2a 0x204144822d08e2 0xd8c06d80130bae)) (q (w 0xa6c08484c10172 0xdf4000833b0726 0x630f8045014a 0x9fc38485010b55) (w 0x1f416e403781b6 0x14ac01b4045869a 0xde06d827f0e8a 0x182a052c2a90c8d)))) (q (q (q (w 0x16e407b4037806e 0x185c38485d7070a 0x1ce2085c37d0c16 0x12ec00041238552) (w 0x7be29c85a883db 0x4fc04d824d0491 0x36c30b85a90fe2 0x175c01b860083e3)) (q (w 0xe9c0228327016a 0x8b42f4837d0a6e 0xd3a01bc1ed031e 0x180408580710246) (w 0xc9c01b800104fe 0x8b429b83a7008a 0x1163ec85f4806f 0xe642db40b5806e))) (q (q (w 0x632085c6170fe2 0x1672091c0db038e 0x1ce407682a70eea 0x1d1436785f50b6e) (w 0xa5c19381230a56 0xe2c1c6827f06fa 0x14ac085412381b6 0x8b42f4827f0e8a)) (q (w 0x180409184cf01b6 0x8b42f4800106fa 0x7b40c780b5006e 0xdac2af40378c16) (w 0x8b42f4827f0216 0x128433840b581b6 0xbbc22983908217 0x1e92091c671074a))))) (q (q (q (q (w 0x123c0e3418d8532 0x18541c08500838f 0x123c13f861d0b52 0x42c000421181b6) (w 0x107c17c86948217 0x17540c48425021a 0x14fc2e485b90b8a 0x36c13f845f0af2)) (q (w 0xa841d782dc8427 0x16741a6834b00ee 0x16dc0e380ed064e 0x19541d6858f0426) (w 0x14bc29f84bb0c32 0x19ac2be85790a9a 0x42c2f8861508be 0xdf4300861d0bea))) (q (q (w 0xdc000822d04fe 0xde30580db091e 0xda076c0f70be9 0x1dfa01bc0010972) (w 0x1be42db40f7859e 0x12f401b410b8b52 0x7c42fa40378002 0x185c0f78600838f)) (q (w 0x9fc1be87450a56 0xa320f7c0db091e 0x7e40bb851902fe 0xc5c08d8531026a) (w 0x1dc30a83970492 0x1fc404d824d0b8a 0x71c367836308be 0x185c30085f50b52)))) (q (q (q (w 0x9fc1be818d0c3a 0xdc0f780db0676 0x14d203bc1ed031e 0xc9c22f86790e86) (w 0x84430a809b049a 0x18742fa85a90c32 0x17bc06d848f04fe 0xd4c1be80770246)) (q (w 0x182c01b800103da 0x6bc28d85d480ef 0x1f94222806900fa 0x1c2433783270892) (w 0x123c13f837d016a 0x26e06d86170c02 0xcc01f863b05f5 0x196c06d86010e9e))) (q (q (w 0x19442e28189027e 0x26c367845f0c2a 0x102413f86170fe2 0x18742ce82070c02) (w 0x185422f85828137 0x1674103809b0d26 0x1ce433182c10572 0x9fc30e85f50c32)) (q (w 0xe340f6803706a6 0x36c247800100ee 0x12e400084bd0c16 0x7043c040018002) (w 0x1f9c2cb40378e7e 0x147203bc0e501d2 0x163438485470892 0x1cb204dc2cb0e8a)))))))) (q (q (q (q (q (q (q (w 0x36c04d40b58e42 0x39601e83208137 0x13f42fb83210b9d 0x6fc29140e982d6) (w 0x48e34387848237 0x9120b5c0010bc9 0xdc208dc2470236 0x5ac181869b0336)) (q (w 0xcec0e4418d8726 0x6bc1a5844500ba 0x28417f851b0542 0xc0c2db803d01aa) (w 0x14ac2928327072e 0xb2c3a284b70e12 0x185c2ea84dd0d9e 0x1794216837d0c02))) (q (q (w 0x36c25985c503d2 0xe4c0c6800107c6 0x182c00085e5040a 0x1c2430b405d897e) (w 0xafc30085d70bda 0x41be85e50606 0x152c3b483270726 0x175202ec05d074e)) (q (w 0x35630b861503e6 0x13440fe81af09e1 0xc9c2bc8753088e 0x18542ea80d508ce) (w 0x36c1d380eb0bea 0x175410585b681d7 0x11d20c6c0db0c2a 0x12fc02e419b868a)))) (q (q (q (w 0x71e05486ae80bb 0x176261805d0c15 0x185c30c86cf0135 0x17426241c98c3e) (w 0x7be158869c83db 0x1600280550d35 0xac437d835100f6 0x1d4c1ae864305e2)) (q (w 0x6cc00241f183da 0x187a002c5370f0a 0xb2c1ed81f38762 0xda4296870f0c2e) (w 0x180412280db012a 0xf8c0f88327087e 0x1741ce85e5031e 0xefa0f8c37d0002))) (q (q (w 0x40c1e682b1022e 0x17940f8825d04c2 0x7c61c981ed0002 0x1617882e90009) (w 0xbc403280a901bd 0x1cca0fec36108a2 0xef20cdc1c10336 0xac408183cd022e)) (q (w 0x114400281fd04c2 0x7c42a5838f0bca 0x182c1c9800103da 0x6540988294800b) (w 0xac408e83bf07aa 0x72208bc5e504b6 0x18041be83e3031e 0x1d41b141c1840a))))) (q (q (q (q (w 0x7263a983510676 0x179410284b50381 0x45c2f283030002 0x17400283930536) (w 0x14260860b0002 0x45e10e8666800b 0x46c0df850f00ca 0x14ac1b48095048a)) (q (w 0xafc2eb83330e8a 0x36c12d83a7031e 0x1fb406b85d080cb 0x188419085d881af) (w 0x6bc06b8709007a 0x2541238245026a 0x14ac26886bf06d2 0x17143a28579096e))) (q (q (w 0xdc2eb8333037a 0x7b412d830300ca 0xdf42f2838f05e2 0x63c1f183930002) (w 0x152c3b4832700ba 0x182c06d8005074e 0x19604d8618806f 0x2542b58119048d)) (q (w 0xfc416583650926 0x110419380d48137 0x5d434d40d5874e 0x1b841ef81350206) (w 0x124c04d856b04c2 0x29c1f880d50892 0x63c1f182cb00ca 0x114430b861f09da)))) (q (q (q (w 0x179430080e3074e 0x17400280370002 0x3aa02ec37d0726 0x180402e84b307c6) (w 0x2d202ec00506fa 0x179402e819b00fe 0x141d38001006e 0x630580370982)) (q (w 0x170a002c3350e95 0xe3a01bc2ef05c6 0x5ac0008037000a 0x1960ff836e80bb) (w 0xa340bf80570d35 0x7e4378841880af 0x974074810300ae 0x6cc12287410496))) (q (q (w 0xc9c21f8369012a 0x1d14295837d0ea6 0x175c1fe866b0a2e 0x6343f6405781b6) (w 0xf0c215817f054a 0xff407481ff0ae6 0x71c2ea861d01b6 0x175c02b835306c6)) (q (w 0x120430f4057800a 0xf9c09a80570137 0xbc417183ed07d6 0x141c782e905de) (w 0x171414d816b0726 0x4084805d0966 0x29e26280578986 0x1a9400483470119)))))) (q (q (q (q (q (w 0x1d4c22281c906c6 0x25405e8369064e 0x1412d837d048a 0x12b40b640bd81b6) (w 0x2408b805502fe 0x1d4c37d81c906c6 0xfac09a843f0206 0xc0c2f7811f07da)) (q (w 0xbc417782e9000a 0x1afc05e81bf05c6 0x175c3a284b70a56 0xc0c25a85c50bde) (w 0x141c7809b01b6 0x408480570536 0x1741c9816b014e 0x44c131810280af))) (q (q (w 0x1fc05a872d06c6 0x141c782e307da 0x5ac02b80010536 0x1fb40c482a480af) (w 0x36c1fe860706ae 0x176c07285bc80bb 0x6240c640a78c46 0x1d04074805d014e)) (q (w 0x12cc2e283fd0366 0xc0c06f405d826a 0xfac04d805d06c2 0xe4c0b58037097e) (w 0xe3c17182ef00ae 0x13040008109000a 0x83c3cf403780ae 0xe3c171816b07da)))) (q (q (q (w 0xdc0008057000a 0x1a43c340018c16 0x13a43f284470a12 0xdf4384848b064e) (w 0x12bc06e400581b6 0x14ac1cb8095094a 0x1c2424583270e8a 0x19201bc0db06fa)) (q (w 0x1eec2c74057878a 0x16a407980f50b3a 0x185a02ec5f5008a 0x37a002c60b000a) (w 0xc9c14b806586be 0x182c30b8709006e 0x423081ff06fa 0x17140f4860102d6))) (q (q (w 0xf402b86c0806f 0x18642db810d0312 0x6b201ec4610c2a 0x5f40ac80bf00aa) (w 0xb140d981230236 0x7bc39d82c1079e 0x19c439c8037023a 0x128425d838b071a)) (q (w 0x5ac13285d50c3a 0x1201bc00100ba 0x7fc2308601074e 0xf42e240058c3a) (w 0x17bc00282d90b86 0x180430e85d5006e 0xe3425d84a10606 0x16000805d02d6))))) (q (q (q (q (w 0xe3425082d90b85 0x1600285f4806f 0x1425980e309d9 0x1cda002c16b00ba) (w 0x12f4002403d81b6 0x1600084b90002 0x127439f8205074d 0x15e002800102d6)) (q (w 0x11403e85330e59 0x1a6a02ec00502d6 0x85c003800d00a6 0x2fc03f879f0e5a) (w 0x99401b879b0152 0x5ac05984bb00ba 0xde000800500ae 0xdc009c0db0025))) (q (q (w 0x600084b9000a 0x18da002c0ef0841 0x177a01bc46108ca 0xde01b85dd08ba) (w 0xda202bc0db01b1 0x36c1b6405d81b6 0x1fe06d82fc80fb 0x146a04dc0db0e25)) (q (w 0x36c33740a781b6 0x2d606d84e88167 0x1d1205ec0db0af1 0x36c2be40bf81b6) (w 0x35e06d84b681ab 0x19e206cc0db0865 0x36c2b740e381b6 0x3a606d853481cb)))) (q (q (q (w 0xdda075c0db06e9 0x36c1d940ef81b6 0x27e06d809e81e7 0x10c207ac0db0549) (w 0x36c212410981b6 0x44e06d839e821b 0x159a08cc0db0955 0x36c2c1411b81b6)) (q (w 0x47e06d8572823b 0x35206dc0db083d 0x2c0e541238a5e 0x5ae1be870682b3) (w 0x15e02b84df0169 0x16a0bac6c5017d 0xf420c6c0c9010e 0xb6c183419b84f6))) (q (q (w 0x39e0738588835b 0xb620b5c24b02d5 0x4342e641bd85c6 0x17d20e0c1d90bce) (w 0xd642fa414b8296 0x72e26980d68393 0xf220ecc12f07a5 0xe942f741e986fe)) (q (w 0xdfc079418f831e 0x7b60a3840281e7 0x6a607f81010351 0x7c60a281910fa9) (w 0x11fc1f8827b0e91 0x8160a7824283fb 0x8a2103c4150d19 0x5c60b7817109de))))))) (q (q (q (q (q (q (w 0x39623e844b01c9 0x186a009c4c10025 0xb843bc420b88c6 0x29614c80a4841f) (w 0x1c72108c4870c15 0x24604680910586 0x1852109c7df0179 0x9e42fa42298da6)) (q (w 0x18ec30c423181aa 0x8ee373859c8473 0x1fa124c48f0c15 0xa1402b424d861a) (w 0x9f42db405781a6 0x34c009814a849f 0xc12069c333049e 0x150a0a5c30705c2))) (q (q (w 0x8fc3ea424f801a 0x186c2428616847f 0x68c10e829484bb 0x9de132878284c7) (w 0x12f413b82250089 0x169407385b0844b 0x8942464005800a 0x896217860a81cf)) (q (w 0xffc30f40e781ce 0x54a073c0e704ef 0xa0c10341538906 0x936204824c840f) (w 0xc8208ec45f0239 0x11740724279882a 0x7a624081e881cb 0x7f213cc28304f1)))) (q (q (q (w 0x102c06d41fd880a 0x46e234811a81b7 0x6e4097804d0af5 0x1bfa0dcc2af0d3a) (w 0x94c180427d8d12 0x163c31f83f284a7 0x182c0f485a884ff 0x17920f4c61f0bca)) (q (w 0x84a140c61f0906 0x185430d820b0452 0x1ac053420b84ba 0x16dc2ce861d0402) (w 0x37a109c5d50d9e 0x51c3ea42298982 0x976013805a828f 0x16da141c33d08b5))) (q (q (w 0x2dc06540b18162 0x8e0118614851b 0x23a091c123072d 0x168a148c09303ba) (w 0x169c2f180990b42 0xcac1ad834c8133 0xa9c34980f6852f 0xcbc37d40f7874a)) (q (w 0xa6e12b87cc8533 0x3a607483a30225 0xa961dc84770f55 0xa9e3e58693053d) (w 0x55e20581cb02ad 0x62630c81890caa 0x1e6173807907cd 0x72e17482e30ea9))))) (q (q (q (q (w 0x129a106c20d0945 0x59e13780d102ce 0xcb2124c2490bc9 0x4fc2e582070076) (w 0xec13c83a0855f 0x61426680fb09d6 0x4fc11582af0302 0x70c38f80ce8077)) (q (w 0x18041b58122819f 0x2b43b540fb8c2e 0x44005868a8247 0x6161e585c08303) (w 0x4d41bc816b048d 0xfc429483dd0592 0x38e06980e282d7 0x8ae22e844b03f9))) (q (q (w 0x1f3a13cc3c10c35 0x52e189814b0052 0x27e208813f013d 0x6dc0d881b50075) (w 0x35c04f84fb0e1e 0x1f201dc411016a 0xa1a04fc0a1059a 0x186a050c77108ae)) (q (w 0xcbc30d40d78da2 0x6d60df861a827f 0x186a0dfc4550c35 0x111430d42af8886) (w 0xafe1d2861a8573 0xeaa160c42d08b1 0x10fc30d42c3885a 0xb2e21d861a858b)))) (q (q (q (w 0x186a166c42d0661 0x10f430d42cf8656 0xb6621683a885af 0x186a16dc42d0eb1) (w 0x1dcc30d42dd8cba 0xba6216830a85c7 0x1e3a177c67d0c35 0x153c30d42f1885a)) (q (w 0xbee19b861a85f3 0x186a17ec77b0c35 0x10b408d42b7856e 0xa1e143861a8237) (w 0xda0acc42d02b1 0x430d4037885a 0xbfe33f861a8003 0x186a0e2c42d0389))) (q (q (w 0x3cc30d43018ab2 0x82e216820a81e7 0x186a0f4c1e90c35 0x10b4244424f849e) (w 0x3de07b861a8607 0x186a14dc29b0c35 0xa5c30d42a7854e 0xa6614c861a852f)) (q (w 0x186a0c7c18f0c35 0x3640f440a18142 0x14ac35a85e50172 0x186420480bf0d8a) (w 0x187c305848101a6 0x7a621387b481b3 0x29a185c353023d 0x12ec18f40a7836e)))))) (q (q (q (q (w 0xade17f82b705c2 0x24614e83410121 0x88a138c15f04e1 0xb543e2430d83b6) (w 0xc4601a810c85ab 0x18520d0c1a104b9 0x102420386010d76 0x180406c85a884bb)) (q (w 0x6e00d808c81b3 0x1c1a18ac19906e1 0xc420bac40502ea 0x1cc06f43118316) (w 0xb3c13e40738026 0xc5e03a820884fb 0x26402e427d84fa 0x14bc03e405d8dba))) (q (q (w 0x32c205809501aa 0x2660c0825b0b8a 0x28c1da851300f9 0x26414685e50496) (w 0x16dc30586190476 0x2c18c83070592 0x119403a80df0dfe 0x1cc19380d30baa)) (q (w 0xb6c19a83390422 0xc5c1a2834904fa 0x1cc005870480e7 0x1a2434040738692) (w 0x1f61948349062e 0x1f41a4800b0359 0x2005c07b00e6 0x1fb40b74073859a)))) (q (q (w 0x2d429384fb00fe 0xc0c053407d81aa 0xa741c380728133 0x1e641dd8614814f) (w 0x8220c0c2c30896 0xaba0d6c1770332 0x6b409a83dd073a 0x12f430f81f30302)) (q (w 0x13442a381eb020a 0x1ac05e80bf0cb2 0x77c0e9859d01ce 0x16dc2ea82850436) (w 0x185c30c84050c8a 0x130430e80130d9e 0x18183f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,121510666289266),(2,105563720745104),(5,14161666199),(9,1581239),(13,828755250437603476),(14,972888030699503764),(16,7969898747490334834833),(17,1884283),(23,66498447197157976588845200),(24,1135036313881682090),(27,136351656632435),(28,37783101309046414865981457),(29,20771662180298961391550052421941452831),(30,302093036956009496051142082586),(34,12886196380),(43,302093036955842829875822116878),(46,57494222524715809732948126087495958559),(50,119310502068382),(54,1751930493697449994),(55,11745353881),(57,995415378645115086),(59,105563720745112),(60,76171182131347187381174413),(62,2564866120743776164836080717567902570252722190),(63,12322920481182758518798),(72,995412627986522262),(76,3772820374889157925471486055211030),(77,37783396492997435614281784),(78,213858971279387),(79,104576584812092060111986699),(80,76171477279255118063509618),(82,1646745),(83,995411529951715485),(88,113260301246479),(89,302093943945630209039195947064),(90,1945622117153095742),(94,1891578921624649790),(95,1873564523115167806),(98,14832607381),(103,66497783087353573571510412),(105,63),(106,1927607718643613758),(107,1062978720179241074),(108,76171182054774999539220598),(109,302093943761104205012525252655),(111,12886196376),(113,4501550553319300980824),(114,37783396492997436956704830),(115,15704932475),(116,2474746158742449055900206039883802),(117,37783285803524145505853482),(118,12886147216),(119,37783285803524144297918512),(121,1032495794575179479080858001434),(122,302093036955874364420471996454),(123,129208120057970),(125,579418202566805151380090109978),(132,15938531878469265743934),(133,10604478616),(134,4501469454986541129742),(136,1040428282691272873),(137,36876591425276533602074650),(138,7969952822571901829256),(139,7121285482350571135129),(140,4243246565901516333082),(141,343044507361435821431098541716338131845176),(142,36876702119275416187813944),(143,302093943945603184142896840760),(145,986394433817034909),(148,1117024664487215311),(150,932342440987377806),(156,972891878990160012),(159,14698569842),(160,7969948288735704694920),(161,623987674079266906143974391953),(163,129204428857517),(165,932357833344819342),(168,8633913992795529773222),(169,11585118260681968443421),(171,302093037066743997640271593519),(172,14630903923),(174,1058470170803519662),(177,9298240006267967250602),(179,9335151500564001693844),(181,517289349728946471230243146315960614215778),(184,50183225198597609352348236050682134542),(186,309521886412783881898003251260),(192,72544183122400691608740008),(194,299615948062358138158036975660),(196,5030631862442207412534773432172591),(198,4462667441651053929332178511077516),(199,1080988718964031599),(205,302093036955887882916808032304),(208,8892267487368790024328),(212,1080969475833340078),(217,1769615),(218,102816485367922),(220,1117024664487059631),(221,1080969473349263407),(222,121510666289355),(223,139104664068210),(224,6125867125761287662359525789655054),(226,6936818044912748806259),(227,102815008792729),(228,12886179984),(229,14832754893),(230,131955422773392),(232,127243722429311588778786836),(236,1117024664621465777),(244,136355079987377),(246,1058442131310518414),(247,15571148975),(248,106115422871725),(249,138554573144173),(254,37783285817038243526852668),(257,15975362285431414972430),(258,8633923006042299809964),(259,11142297321521979711530),(260,10604445840),(261,70730646467704150381019174),(262,6752323568832181616776),(263,923349533773119624),(265,614073271440196823490585149490),(267,8855301948225745174700),(274,15705260155),(275,1116994424628682904),(276,16711401624),(277,37783396492999086156791868),(280,15791277685301960359983),(282,11585104750433446281258),(283,11585104750433446281242),(284,131955220938833),(285,10470227999),(287,851283145722814619),(292,14631256187),(294,12322933991431280402446),(295,102816619290738),(297,114852565098911132379734061),(302,114362766205039),(303,101716906614956),(305,869298093518168209),(312,9298023808194401697969),(314,11806479192865622130736),(315,16913350779),(316,1058472919313989746),(317,1860053724233056318),(319,6125718546961974746094437312880678),(320,16912957563),(321,1135043461982658740),(322,10603716663),(323,1099007517198532722),(326,66498963705999737104867476),(328,972877035583225992),(331,117108257243250),(332,14698012786),(333,869297544567799922),(338,1080990919330308294),(339,1058472920589369458),(341,127008090218646),(343,134155586650226),(346,1053944579802652841),(347,9335043413625605308530),(348,134154512908402),(349,1117024664621465750),(351,129208120270962),(352,1117027411990839411),(353,15705333875),(354,124808731189362),(355,65289669010057027776749704),(357,134705409843314),(359,14295916658),(360,986403230916870298),(361,1058460275534569670),(362,8670960626971792859293),(363,134704335839346),(364,15436898419),(366,1058473471284658290),(367,13577348635934797389872),(369,1062978720179503218),(370,129207784546474),(371,111611974123661),(372,1040451375187173491),(375,74962256311735308865028210),(376,837770147146154099),(379,127007485771918),(380,9298276030114432434290),(381,9298276030114096889970),(382,14698610802),(383,120960977551474),(384,1058473471284396146),(385,12483256435),(389,537302853751996836569909018680),(390,9150449855604658192552),(391,299615645535660742181189419025),(392,36876406926307849530499089),(394,127006546452625),(397,132505379938449),(401,179773641162792),(402,11437499272096421175334),(430,16711885004),(445,106114550202417),(449,121510733349021),(458,1139539913039519898),(461,127558852665510),(477,9150666051479267508390),(483,121510599155912),(491,16644579447),(492,32340979549718945017839630),(500,1058458625931321514),(502,1058458625931436205),(512,1581180),(532,15503999119),(538,126456051392551),(540,131955220668463),(568,138553096355963),(573,131957033476281),(582,15704998011),(589,8117414164280441520273),(598,927828394320977935),(614,213308745809960),(616,3449143),(619,3547451),(621,98967926169768),(622,136352328237113),(626,7674768869354344947848),(633,1085496717980573866),(637,3547439),(638,7600923336362504347663),(639,1080963428250927248),(642,2548015),(643,10604478608),(644,3547447),(647,106114953126063),(648,32644945066126123295170586),(650,1302670),(656,309519165923766777377276010522),(659,3514703),(660,13356005721448725102666),(663,3514715),(669,6125881977415719326687508350492710),(671,3449191),(675,3416427),(681,15704899695),(682,1117019163908300858),(683,13892763793),(689,299616552525290464019779026992),(692,1302682),(699,828746454143238289),(712,131953073455153),(726,1117024664621359272),(737,1062978718233223343),(739,131956831797359),(745,8486484158686758821927),(756,128657491705979),(759,131956832059503),(799,95667176218673),(801,14832836817),(802,1433759),(803,13691830425),(810,136354877808745),(812,3449209),(817,14564294809),(819,869297544769175709),(820,1695903),(826,10671562894),(829,96768768680081),(833,119311240405195),(834,977397681265098894),(836,116562259992721),(845,12886196368),(851,14020088512500382261301),(854,106115288629401),(855,10671571097),(861,127007553347786),(862,1117024664621293736),(867,869295894763380881),(870,16643973175),(871,16644489335),(874,118759605084296),(875,8080597228530393317516),(876,119857236664347),(878,138553096110173),(884,13893189774),(889,2176963526717732093962),(891,1053944579131490446),(893,1720463),(895,13960339601),(896,13892837526),(907,13577366650333239574576),(908,127007486197902),(911,103916332564659),(913,13892763790),(919,9298240006267967209642),(922,106115557187752),(924,139103053611165),(931,12282306713),(934,15571149026),(937,1769682),(942,13356171447),(944,1302673),(949,869297544366366874),(950,127008090243279),(962,15503917206),(965,14497136799),(966,120407194837142),(969,8670987640872774353070),(971,1058449279075893421),(972,113643491687329515422146616),(974,6494033123002691993736),(977,986399382491603098),(981,9150666051479267909830),(982,129205167063215),(985,108207236208804011422048294),(986,1117024664621359281),(1000,106115557032093),(1002,11812593834),(1005,1581168),(1019,9150620988537844391975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1987604,get4 s1987604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1987604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf741ce81c305f1 0x10140bb8135028a 0x12f40c880130c32 0xf741ce82fa828b) (w 0x6bc3ea84bd026a 0x7e40a2810503ce 0x2f426881f30322 0x12f413b80bf0a8e)) (q (w 0x130436781810206 0x4c2ea8645050a 0x51630b8619080a 0x7c408283250bc9) (w 0x112c3cc86150776 0x196426881450586 0x12f430f8277017a 0x191414281810206))) (q (q (w 0x185c30c84050baa 0x130430e80130d9e 0x2543b5414583f2 0x5ea0c0c0570476) (w 0x84c0d781810066 0x167403586cf050a 0x6b600985d50b6e 0x19140d684bd04ed)) (q (w 0x130430b8619080a 0x514093821d0256 0x10720a2c145056a 0x5fc07582df030a) (w 0x94c0fe8295045e 0xabc17d844903c6 0x9ec2b586a70a9a 0xf2c18540eb880a)))) (q (q (q (w 0x1a40f286f3069e 0x5e41db803300ae 0xc3c2c7406982ee 0x5fc0cc841d0e2e) (w 0x8cc0fe844d00d2 0x9409a822f0276 0xe741d3852907ba 0x151c2a685b701d6)) (q (w 0x187c30e86a7017e 0x1754142827b0ad6 0x12f413b85e503e6 0x4c26086cf028a) (w 0x185c3228619080a 0x18540dc8238804b 0x5fc0cc82df0e2e 0x12f430f861d00d3))) (q (q (w 0x1864202827b0a9a 0x4c2ea82850d9e 0x4d408883a681d7 0x9a411a82fb0206) (w 0x3ac14a824b04ce 0x16dc01281530b52 0xa1405a84d70c3e 0x9dc2f281f30baa)) (q (w 0x13043678145097a 0x191430c84050026 0x1a414a40258c2e 0x187c30e80250e3e) (w 0x9dc13d854d03e6 0x18642028145097a 0xa1426086cf0c2e 0x9600985d50c8a))))) (q (q (q (q (w 0x8f439a810f02ed 0x1a60da850f052a 0x5cc1ee839d0775 0x40c30a829b026a) (w 0x5fc0ca819105be 0x3ae30e8619080a 0x1b741ce823f02d5 0x95c12d817505f6)) (q (w 0x1a407582950496 0x15340f9861f004a 0x2fc2a3827b0ad6 0x1b3c0a284bd04ee) (w 0x175432282850982 0x185c30c84050026 0x18540948238804b 0x5fc0cc82df0e2e))) (q (q (w 0xb0c115824b052a 0x7cc13d854d004a 0x51425e861f04ee 0x101426086cf0c3a) (w 0x175414286170c32 0x9626186450026 0x2e3b6800b0555 0x134391406986ba)) (q (w 0x2c32186ba809b 0x3ae23e861e8017 0x1b3c3008417023d 0x1a6a088c4dd0c3a) (w 0xb8c261820f01c2 0x1c23b82ef07f2 0x3dc15382dd04f2 0xafc3c282b10852)))) (q (q (q (w 0xa94162835081ef 0xa1a09dc7850562 0x9e2050c0a1037e 0x51607b80110562) (w 0x52613081490389 0x5b20a9c0d302dd 0x34c0f5416b81a6 0x26e069809a82db)) (q (w 0x2ca0b7c0d304f5 0x34c05a40b381a6 0x2f606980bc816b 0x35205fc0d3017d) (w 0x34c07740d581a6 0x3d606980f481df 0x14ea084c0d30211 0x34c08d417381a6))) (q (q (w 0x476069811c8237 0x36a08fc0d3023d 0x34c01e40db81a6 0x5c60698170807b) (w 0x9fa072c0d301c9 0x34c105417581a6 0x6b60698212830b 0x3ea0c4c0d30311)) (q (w 0x34c0ab40fb81a6 0xee069803a82af 0x1f20dcc0d30455 0x34c04c407d81a6) (w 0x66e069819a8133 0x17d2069c0d30221 0x117c3cc41118986 0x5260808148837f)))))) (q (q (q (q (q (w 0x5d208dc45d0235 0x4642e741758812 0x6410741e58bc2 0x7ae15f82f883cf) (w 0x7c6013826f01a1 0x6460c981910d35 0x64e03a80190521 0x7f611684650131)) (q (w 0x82e00982270d8d 0x77e0ef81d30571 0x185c26180390c31 0x5640a240398bca) (w 0x18541bd810c8423 0x12f430f80390422 0x145402480330b8a 0x175405480ab0492))) (q (q (w 0x18043b0858f0026 0x130430e40398cd2 0xe42b440a98402 0x84e25e82728073) (w 0x16a407887610b1d 0x1bca01cc59d0072 0x8dc0898137027a 0x262078c0b509ae)) (q (w 0x19ea041c09b0106 0xf940bc40998332 0x52c03487190252 0x101c3008615008e) (w 0x1a630c81fd0812 0x4fc094c0b70285 0xa540ee81df059e 0x1304105810304ce)))) (q (q (q (w 0x940cc87ad097a 0x50c05480688287 0x1eb42f280990986 0x16dc012819900d6) (w 0x4c2ea82090216 0x5b2034c0390b3a 0x7ac2848099886a 0x17941408083016a)) (q (w 0x175430e82010c3e 0xf941de84348107 0xab40b680110d7a 0x142439186ff0dd2) (w 0x15c05a80330162 0x90c30580950902 0x1ac0418123048a 0x186420580390b6e))) (q (q (w 0x187c1eb80690b8a 0x17542ce861d0402 0x40c0e982670026 0xec2f240118416) (w 0x4430b80e7040a 0x40c133829503a6 0x12f41eb820b0c3e 0x175426186190982)) (q (w 0x16dc03485c50026 0xafc04c40118072 0x6bc10285e48107 0x9dc30c81ad0076) (w 0x4c25e84c30c3e 0x154c30b85b70b8a 0x3f410f828f07ae 0xf5c01d87da8133))))) (q (q (q (q (w 0x8a430f86170b6e 0xa542f2848d04da 0x4c2ea80990cce 0x4403485c50072) (w 0x142404182fa8133 0x2d410081af036e 0x4c1eb861d035a 0x171411485b700d6)) (q (w 0x17542ce803900d2 0xa5413680ff0026 0x20c20587da8107 0xa542f2826d0502) (w 0x4403485c50cce 0xe6c30a40838132 0x39e20b84150c02 0x5b428480230169))) (q (q (w 0x4c0fe8301086a 0xc04011414381ce 0xe6c058414b88fa 0x6bc0b68181086a) (w 0x52c05a81ad0a12 0x50c2f284bd0c3e 0x49c10f83d701ce 0x26404181f90262)) (q (w 0x17542db806b0022 0x171401c859d0026 0xba41ea401180d2 0x10d415883bf0b5a) (w 0x424284816d020a 0x187430c840b0c16 0x12f407581ac8107 0x4c0418123035e)))) (q (q (q (w 0x186420585b700d6 0x167430e820107ae 0x81c282816c8107 0x53c0a28615086a) (w 0x804041829b026a 0x4c26083d70c3a 0x40c2db806b02fe 0x68c2ce85c5034e)) (q (w 0x123405a4083833a 0x4840b681430a12 0x102c009843503b2 0xf5c2f285c50c32) (w 0x12f401d861e8133 0x2640a28617091a 0x102c2f281fd07ae 0x16dc26085c50c32))) (q (q (w 0x1ac05481a3034e 0x1a400880830b6e 0x4c2ea859d0072 0x1a615f874c8023) (w 0x82401c80110215 0xb440ac40118072 0xa4029805b05c2 0xe600f835f0cc6)) (q (w 0x28c02bc06d00ad 0x180430584e1013e 0x35429780f90bca 0xc9c30e84610b6e) (w 0x11c415782b9031e 0xb4401980390506 0x14c18982e10636 0x6341b0835f0cc6))))))) (q (q (q (q (q (q (w 0x24c03180c50182 0x70c03a808d0176 0x7c10e811704da 0xa2407f81a304c6) (w 0x4405c804f0102 0x6ca01cc0130baa 0x13e01380d10112 0x40a035c0390fa1)) (q (w 0x1ac14a821b0072 0xe0c027406d8022 0x20600c80a50f3a 0x1ac14a801100da) (w 0xcd439c812880d7 0x86146834d0042 0x198c045864309c9 0x16a010c28d0042))) (q (q (w 0x1b606180730d12 0x1b405b849b0205 0x18c0448085069a 0x1d414a821b0042) (w 0x1f4403580390022 0x5643ce40218072 0x4027406b8032 0x1d400c85570f3a)) (q (w 0x20412d866700d6 0x199c12d821b0206 0x8601c80110042 0x15da027c19d0205) (w 0x86c030806b80ea 0x440108039009e 0x50408a834c8043 0xfb401180fa8073)))) (q (q (q (w 0x182c06c86d90dba 0x3c14c82e1077e 0xac029805b001a 0xe41a986630136) (w 0x155c1ea86010812 0x187403a8019014a 0xf5c0fc82630c32 0x67400882950442)) (q (w 0x7b2015c4c3097a 0x17143008617008e 0x11e2058409080a 0x40c25e802b0c3d) (w 0xae008802104c6 0x13e09f805d0c15 0xbea015c02b0b6d 0x19c035405d8e3e))) (q (q (w 0x87400f86d506b6 0x1b601081030022 0x179404b80470231 0x96426185a90c32) (w 0x8400985d500da 0x11e2db802b0496 0x9425e814704e5 0x1ecc30a406d8332)) (q (w 0x35c02e80818caa 0x3a405e86170a7e 0x187c14083d70076 0x9ac0ad81650982) (w 0x25c12580130baa 0x102c2db85a90bca 0xac023806d0b8a 0xac01082130042))))) (q (q (q (q (w 0x1b7416482fe8077 0x7cc290851106fa 0x187c30c85a90c2e 0xee01d861880bb) (w 0x1d414b80670119 0x40c008821d003e 0xac010803b04b2 0x182a00fc4c3008e)) (q (w 0x46407982b9027e 0x17941eb8097017e 0x4c2ea85b70b52 0x13a015c61f0496) (w 0x284040403b864e 0x14fc09a803b0e5e 0x2f407481130a5e 0x404205805d01aa))) (q (q (w 0xaa01dc5e50c32 0x78c0ea8615080e 0x9403a829501ee 0x175401d85c50332) (w 0x4400f821b0026 0x13041eb84c30c32 0x16dc2f28255012e 0x8425e861f0b52)) (q (w 0x171418a86148057 0xac08c840b080e 0x16dc2f2809704aa 0x17542d484bd0c3e) (w 0x8426186190026 0x8425e82808043 0xcc17b80b08043 0x90c03a813502d6)))) (q (q (q (w 0xac0eb806a8057 0xae05a84fb0b8a 0x81c0c281350061 0xb6430a8655086a) (w 0x3ac05a84fb0056 0xae2e2840b02fe 0x3dc011843501e9 0xa6c102813500ea)) (q (w 0x102c1eb802b036a 0x18640bf81990b8a 0x130412b84c3052a 0x40410d8021097a) (w 0x4400985d5003e 0x133404e8056803f 0x54c09e8137020e 0x8605a84fb02d6))) (q (q (w 0x40407f84c30355 0x141c10d8267052a 0xd42015c011003e 0x2441c180730012) (w 0x1d4052804d011a 0xb9c2e180248063 0xc401780d105e6 0x44030821b0056)) (q (w 0x7c28382670202 0xbfc16c8078805f 0xb9c01780b70dee 0x344003800303de) (w 0xc404683d50196 0x130425e8075014a 0x184133802b0986 0x4407f81010436)))))) (q (q (q (q (q (w 0x40a003c01f0a0e 0x6e03a86ad0036 0x23c004c009069d 0x1d400d802d0cc6) (w 0x7c283801101a2 0x9a400d402b800e 0x7c28380110056 0x1d400e402b800e)) (q (w 0x441c1801d86be 0xbe015801f0a0e 0x7e408e803d0c19 0xc169808d044a) (w 0xd4c04a837d060a 0x190c03a82ad069e 0xf1c0058351064e 0x1d4156834f0cc6))) (q (q (w 0x5240f9400b803a 0x1184005800101ca 0x130430c861d0816 0x67c06385c5016e) (w 0x4c2ea81610a1e 0x6c134802f06fa 0x7439c861f000e 0x4400f85070056)) (q (w 0x1e140df86148017 0x26c0b783530ac2 0x40de825d0896 0x182c2408619039a) (w 0x72c331834e8003 0x2018c075055a 0x4c2ea846103f2 0x1ce430f802f0062)))) (q (q (q (w 0x187403a802b003a 0x9a400582950442 0x4428380070036 0x42000c4c3003e) (w 0x24049400b80ea 0x742004c00b0022 0x7ec0d8844f04a2 0x17942058021017a)) (q (w 0x7623085b70c32 0x8e4256802300f9 0xa8415882ad0b8e 0x130430e84610986) (w 0x171400985d5003e 0xcc08686148043 0x58c0908225002e 0x90c05682c50276))) (q (q (w 0x17542618247038a 0x5fc134800b0026 0x40c0c885c509b6 0xae00f80070a0e) (w 0x7401986850959 0x841a8802b0502 0x175430e806300be 0x21c248800b0026)) (q (w 0x5fc26084c30012 0x9a414a81910b8a 0x141c00380010206 0x72010c011003e) (w 0x762db858f006a 0x124414080130baa 0x1874261805f0b22 0x5a4000801f0982))))) (q (q (q (q (w 0xcc09684ac8057 0xa841268600805f 0x149c30a83bf0736 0xc620580d5021a) (w 0x163c018814b04ed 0x5fc0978125005e 0x141c01586670c32 0x130430e84610986)) (q (w 0x124400580130baa 0x1e8a015c021003e 0xaec214821107ca 0x141c099817702f6) (w 0x199c05d810f02a2 0xac2e28195052a 0xd7c043802101fa 0x141c00880010012))) (q (q (w 0x2c26084c3003e 0x18541e180688013 0x7418881570292 0x163c0c585b708c2) (w 0x3dc011401d8c32 0x51c2e2402181d6 0x187402f8021003a 0x2c00985d50982)) (q (w 0x1c000821d0206 0x7c28384c30922 0x1e00482930022 0x9430b863f01dd) (w 0x130430e8461000e 0x186400985d5003e 0xab411c40078986 0x22400f84c3069e)))) (q (q (q (w 0x2c00880010012 0x80c05a4001800e 0x1e30b848d0bca 0x1852000c0010801) (w 0x5fc097810d077e 0x2ec0e3829508e2 0x6c356810300ce 0xa64007800d0066)) (q (w 0x1c414b80490b8a 0x5d2004c6750d5e 0x13ec30c8601086a 0x2e2e28439016a) (w 0x2c23882590f2d 0x2e00982fb074e 0xf427d85d302e5 0x1b741728225016a))) (q (q (w 0x70c16281c70482 0x3f41ea83bf0016 0x171421c83270012 0xa6405286470df6) (w 0x124380800d001e 0x4c26184c10d9a 0x1d8435780950cea 0x12f400985d500e2)) (q (w 0xa52004c0110002 0x2e27f808d03c2 0x130c3b080490006 0x1c433a80090436) (w 0x2a004c0110002 0x1fdc0b8400b8436 0xefc16c811b02ba 0x19c04681f908f6)))))))) (q (q (q (q (q (q (w 0x10e405a84fb0016 0xd6c05780ab06e6 0x56437d85c506a6 0xc006800f0366) (w 0x4c3b080490e02 0x1abc33a803300e2 0x426084c301d6 0x4c2ea84650022)) (q (w 0x59a000c4bd0012 0x26044810305ae 0xa8a005c3610365 0xacc0e781550646) (w 0x41c08f80b30336 0x17d40a9816b03fe 0x2d429384fb00fe 0xcc366810d0462))) (q (q (w 0x240fa4011882e 0x17543a3820d03ee 0x12ec0dd82390022 0x724300800d0006) (w 0x66a004c3530c3a 0x163a008c3d90aaa 0x44430b8011030e 0x344125815b09e6)) (q (w 0x7e4044802d0852 0x7dc0fa8103058a 0xc0198747041a 0x1bec0e48647001a) (w 0x13140ac8249082e 0xe000800f0016 0x60c14580f10b0d 0x9d42f34011830e)))) (q (q (q (w 0xf0c1df8011021a 0x145c2fa81ff023e 0xc2ea86cd02de 0x9240ac80090c3e) (w 0x29c20b878d038e 0x18040e4861d06a6 0x2543c586470df6 0x171403d800101ba)) (q (w 0x3401f803300de 0xe005804b001e 0x2602c82ed00a5 0xe03d800301c1) (w 0x4070803f01d9 0x198a001c07b0006 0xbfc06f869b03ce 0xa6417e80030002))) (q (q (w 0x2c03283828017 0xc000804505fa 0x11405283828017 0x46001800101be) (w 0xdcc0e082d90f25 0xcc37d82f1077e 0x1d42e2800f001a 0x180420b80b509f6)) (q (w 0xd8430e845d0086 0x1714056800b0606 0x16c02a817f0082 0x6402286630052) (w 0x4001869b01be 0x4c21187b48027 0x4437d837305ea 0xa402a805b06c2))))) (q (q (q (q (w 0x37c00c80450cc6 0x4e00180010d36 0x186430b81b90c3d 0xc02282d504ca) (w 0x1a00dc24b0002 0x69400d8271072a 0x334030815f0206 0x180420b80130dae)) (q (w 0x104021817f0b8a 0x117402a805b0066 0xd84331861d0052 0x6402280110016) (w 0x400180df0d36 0x4ac0af8102800f 0xb1a005c05b019a 0x9c14f81030552))) (q (q (w 0x6cc02a40118052 0x23c04980630022 0x1d400c80070326 0x406f80450d36) (w 0x4e434d40078006 0x406f80030002 0x406f40138006 0x18c008401b8006)) (q (w 0x640c98093011e 0x4c00d80750d36 0xe2008c0030002 0x1dc00280750032) (w 0x1600180010022 0xcc30a80230219 0x1a6c02085c502fe 0x342008c0030002)))) (q (q (q (w 0x184106806b061a 0x1d40d081a50206 0xa400c805b06c2 0x1434d80450cc6) (w 0x2a009c0010006 0x175412781f5016e 0x1d40f483bf0022 0x564007800d06c2)) (q (w 0x29c00981a9000e 0x10402d80430df6 0x198c014801900aa 0xc002869b008a) (w 0xc00080df0002 0xc000869a800b 0x1c00c80de800f 0x136a003c0030002))) (q (q (w 0x2e0bd817d0256 0x119c30e82190ba9 0x37c23f80ef01b6 0xb5c0fb8222801f) (w 0x4625384b90582 0x4430f800f0c31 0x136c0af83e90c2e 0x5fc09585c5042e)) (q (w 0x5417580090016 0xd3c14f80a7041e 0x1a2405287530366 0x23c30a80630636) (w 0xc240c987850126 0x1a6c0228007000a 0x400180df00ea 0x171c0c481e48017)))))) (q (q (q (q (w 0x19ec1df83030b8a 0x4ac09382b7006e 0x99408180b7042a 0x34404a824b03b6) (w 0x22423d81f10192 0x1a2432180450612 0xc6c262866305da 0xd84002869b06b6)) (q (w 0x400180df0016 0x17a41e180d2801f 0x53400683eb0266 0x1a6c33d80090b8a) (w 0x5a006c0df0e8e 0x40c0068051024a 0x2ec132826f05a2 0xc6c26282eb0d12))) (q (q (w 0x11404680610d36 0x38c30c400d81be 0x1eac1f38615044a 0x112416082cb027e) (w 0x234030800d094e 0x1140038343001e 0xaf4321835300ea 0x198c17586830c3a)) (q (w 0x1a6c1ad831b098a 0x37c0058361000a 0x1862006c0010006 0xc2425384490ac6) (w 0x1314175861d06a6 0x240bf864306c2 0x185433180070df6 0x341a882b10bde)))) (q (q (q (w 0xd6c18d868900ea 0xc34d80df0016 0x13f2007c0050002 0xc0c2e2810d0312) (w 0x33c08182b9032e 0x2342ea80610176 0x1a6c02280df0eba 0x187430a845f02fe)) (q (w 0x440ed825e8023 0x3c24f826504de 0x1bec1a880090562 0x1c18484c5001a) (w 0xd843218075008a 0x1a6c1ad86890636 0x37c005866305da 0x280010006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h43 h48 h67 h95 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u107 := (R (R (R Z4115 u43 43) u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s1987604 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z1404,(R Z2802 u114 114),(R (R Z4105 u48 48) u112 112)⟩,⟨Z565,(R u63 Z1569 63),(R u63 Z3127 63),Z565⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),Z3566,(R u82 Z910 82)⟩,⟨Z1186,Z2348,Z3896,Z1186⟩⟩,⟨⟨Z185,Z1439,(R Z2884 u64 64),Z4153⟩,⟨Z633,Z1746,(R u128 Z3217 128),Z633⟩,⟨(R Z965 u81 81),(R Z2061 u112 112),Z3642,(R Z965 u81 81)⟩,⟨Z1224,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3940,Z1224⟩⟩,⟨⟨(R u67 Z332 67),Z1490,(R (R Z2959 u123 123) u125 125),(R u67 Z332 67)⟩,⟨Z714,(R u98 Z1839 98),(R u128 (R u127 Z3297 127) 128),Z714⟩,⟨Z1039,(R u98 Z2161 98),Z3789,Z1039⟩,⟨Z1274,(R (R Z2646 u119 119) u123 123),Z4017,Z1274⟩⟩,⟨⟨Z497,Z1534,(R u63 Z3025 63),Z497⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1932 98),Z3469,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R u107 Z2259 107),Z3858,(R u82 Z1114 82)⟩,⟨(R u82 Z1331 82),Z2726,Z4050,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1414,(R u63 Z2814 63),Z4113⟩,⟨Z607,Z1606,(R u63 Z3137 63),Z607⟩,⟨Z924,Z2011,Z3579,Z924⟩,⟨Z1191,Z2365,Z3903,Z1191⟩⟩,⟨⟨Z288,Z1445,(R u128 Z2905 128),Z4157⟩,⟨Z647,(R u107 (R u67 Z1781 67) 107),(R u63 Z3237 63),Z647⟩,⟨(R u82 Z1000 82),(R u107 Z2091 107),Z3733,(R u82 Z1000 82)⟩,⟨Z1230,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3952 u48 48) u112 112),Z1230⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1499 u95 95) u125 125),Z2965,(R u67 Z343 67)⟩,⟨(R Z719 u80 80),Z1852,Z3318,(R Z719 u80 80)⟩,⟨Z1058,(R u107 Z2211 107),Z3806,Z1058⟩,⟨Z1288,Z2664,Z4030,Z1288⟩⟩,⟨⟨Z512,Z1540,Z3071,Z512⟩,⟨(R u16 Z780 16),(R u98 Z1942 98),Z3493,(R u16 Z780 16)⟩,⟨Z1129,Z2299,Z3866,Z1129⟩,⟨Z1364,(R (R Z2748 u119 119) u125 125),Z4060,Z1364⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1425,(R u63 Z2821 63),Z4129⟩,⟨(R Z614 u80 80),(R u128 Z1647 128),Z3177,(R Z614 u80 80)⟩,⟨Z950,Z2040,Z3594,Z950⟩,⟨Z1210,(R Z2377 u112 112),Z3913,Z1210⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1455,Z2919,Z4162⟩,⟨(R (R Z665 u69 69) u73 73),(R u107 (R u67 Z1792 67) 107),(R u63 Z3242 63),(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z1011 82),(R (R Z2115 u73 73) u97 97),Z3741,(R u82 Z1011 82)⟩,⟨Z1236,Z2616,Z3966,Z1236⟩⟩,⟨⟨Z389,Z1507,Z2995,Z389⟩,⟨(R Z723 u80 80),Z1880,Z3333,(R Z723 u80 80)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3828,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1311,(R Z2694 u114 114),Z4038,Z1311⟩⟩,⟨⟨(R u107 Z545 107),Z1548,(R Z3096 u64 64),(R u107 Z545 107)⟩,⟨(R u16 Z788 16),(R u98 Z1949 98),Z3536,(R u16 Z788 16)⟩,⟨Z1155,Z2311,Z3879,Z1155⟩,⟨(R (R Z1389 u95 95) u123 123),Z2755,Z4064,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1430,Z2859,(R (R Z4137 u48 48) u112 112)⟩,⟨Z622,(R u98 Z1735 98),(R Z3201 u64 64),Z622⟩,⟨(R u67 Z960 67),Z2047,Z3619,(R u67 Z960 67)⟩,⟨Z1216,(R u63 Z2398 63),Z3923,Z1216⟩⟩,⟨⟨Z310,Z1471,Z2938,Z4166⟩,⟨Z671,(R u98 Z1827 98),(R u128 (R u127 Z3291 127) 128),Z671⟩,⟨Z1027,(R u98 Z2152 98),Z3773,Z1027⟩,⟨(R Z1260 u17 17),(R (R Z2641 u119 119) u123 123),Z3975,(R Z1260 u17 17)⟩⟩,⟨⟨(R Z404 u80 80),Z1528,(R Z3015 u114 114),(R Z404 u80 80)⟩,⟨Z750,(R (R Z1900 u69 69) u97 97),Z3341,Z750⟩,⟨(R u82 Z1103 82),(R u107 Z2252 107),Z3833,(R u82 Z1103 82)⟩,⟨(R u82 Z1323 82),Z2709,Z4045,(R u82 Z1323 82)⟩⟩,⟨⟨(R u67 Z555 67),(R u63 Z1562 63),(R u128 Z3116 128),(R u67 Z555 67)⟩,⟨(R (R u16 Z803 16) u48 48),Z1965,Z3542,(R (R u16 Z803 16) u48 48)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3883,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1394,Z2782,Z4074,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1410,(R Z2805 u114 114),Z4108⟩,⟨(R u16 Z572 16),(R u63 Z1571 63),(R u63 Z3128 63),(R u16 Z572 16)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2008 u111 111) u119 119),Z3572,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1187,Z2362,Z3897,Z1187⟩⟩,⟨⟨(R u1 Z211 1),Z1442,Z2898,Z4154⟩,⟨Z634,(R (R (R Z1770 u3 3) u33 33) u43 43),(R u128 Z3218 128),Z634⟩,⟨(R u18 Z981 18),(R Z2062 u112 112),Z3665,(R u18 Z981 18)⟩,⟨Z1225,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3945,Z1225⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1495 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R u67 Z333 67)⟩,⟨Z715,(R u98 Z1840 98),(R u128 (R u127 Z3299 127) 128),Z715⟩,⟨(R Z1048 u17 17),(R u107 Z2198 107),Z3792,(R Z1048 u17 17)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2647,Z4019,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z498,Z1535,(R u63 Z3029 63),Z498⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1936 98),Z3472,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R Z2275 u112 112),Z3860,(R u82 Z1115 82)⟩,⟨(R u82 Z1332 82),Z2732,Z4055,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1421,(R u63 Z2815 63),(R (R Z4124 u48 48) u112 112)⟩,⟨Z611,(R u16 Z1620 16),(R u63 Z3138 63),Z611⟩,⟨Z926,Z2014,Z3589,Z926⟩,⟨Z1192,Z2374,Z3906,Z1192⟩⟩,⟨⟨Z289,Z1446,(R Z2908 u119 119),Z4158⟩,⟨Z648,(R u107 Z1789 107),(R u63 Z3238 63),Z648⟩,⟨(R u82 Z1007 82),(R u107 Z2093 107),Z3735,(R u82 Z1007 82)⟩,⟨Z1231,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3956,Z1231⟩⟩,⟨⟨(R u67 Z344 67),Z1500,Z2966,(R u67 Z344 67)⟩,⟨(R Z720 u80 80),Z1866,Z3324,(R Z720 u80 80)⟩,⟨Z1064,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3823,Z1064⟩,⟨(R u18 Z1297 18),Z2665,Z4032,(R u18 Z1297 18)⟩⟩,⟨⟨Z518,Z1541,(R Z3092 u64 64),Z518⟩,⟨(R u16 Z782 16),(R u98 Z1943 98),Z3495,(R u16 Z782 16)⟩,⟨Z1151,Z2300,Z3873,Z1151⟩,⟨Z1366,(R (R Z2750 u119 119) u125 125),Z4061,Z1366⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1426,(R u63 Z2823 63),Z4132⟩,⟨(R Z616 u80 80),(R u128 Z1650 128),(R Z3198 u64 64),(R Z616 u80 80)⟩,⟨(R u67 Z951 67),Z2041,Z3595,(R u67 Z951 67)⟩,⟨Z1211,(R Z2378 u112 112),Z3914,Z1211⟩⟩,⟨⟨Z300,Z1464,Z2922,Z4163⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 Z1802 34),(R u63 Z3244 63),(R (R Z666 u69 69) u73 73)⟩,⟨Z1021,(R u98 Z2145 98),Z3756,Z1021⟩,⟨Z1242,Z2619,Z3969,Z1242⟩⟩,⟨⟨(R Z400 u80 80),Z1509,Z2997,(R Z400 u80 80)⟩,⟨Z724,Z1881,Z3335,Z724⟩,⟨Z1076,Z2223,Z3829,Z1076⟩,⟨(R u82 Z1316 82),(R Z2695 u114 114),Z4040,(R u82 Z1316 82)⟩⟩,⟨⟨(R u67 Z546 67),Z1551,(R u128 Z3110 128),(R u67 Z546 67)⟩,⟨(R u16 Z789 16),(R u98 Z1950 98),Z3538,(R u16 Z789 16)⟩,⟨Z1156,Z2320,Z3880,Z1156⟩,⟨(R (R Z1390 u95 95) u123 123),Z2762,Z4067,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1432,(R Z2880 u64 64),(R (R Z4138 u48 48) u112 112)⟩,⟨Z628,(R u98 Z1736 98),(R u128 Z3214 128),Z628⟩,⟨Z961,Z2053,Z3620,Z961⟩,⟨Z1218,(R u63 Z2402 63),Z3925,Z1218⟩⟩,⟨⟨Z314,Z1473,Z2946,Z4167⟩,⟨Z703,(R u98 Z1828 98),(R u128 (R u127 Z3292 127) 128),Z703⟩,⟨Z1032,(R u98 Z2154 98),Z3774,Z1032⟩,⟨Z1262,(R (R Z2642 u119 119) u123 123),Z3976,Z1262⟩⟩,⟨⟨(R Z405 u80 80),Z1529,(R Z3017 u114 114),(R Z405 u80 80)⟩,⟨Z761,(R (R Z1903 u69 69) u97 97),Z3464,Z761⟩,⟨(R u82 Z1107 82),(R u107 Z2253 107),Z3835,(R u82 Z1107 82)⟩,⟨(R u82 Z1325 82),Z2721,Z4046,(R u82 Z1325 82)⟩⟩,⟨⟨(R u107 (R u67 Z556 67) 107),(R u63 Z1563 63),Z3117,(R u107 (R u67 Z556 67) 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1982,Z3543,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3884,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1398,Z2783,Z4075,Z1398⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1412,(R u63 Z2808 63),Z4109⟩,⟨Z605,(R u63 Z1572 63),(R u63 Z3135 63),Z605⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),Z3575,Z917⟩,⟨Z1189,Z2363,Z3900,Z1189⟩⟩,⟨⟨(R u1 Z213 1),Z1443,(R u128 Z2900 128),Z4155⟩,⟨Z637,(R u107 Z1777 107),Z3222,Z637⟩,⟨(R u82 Z997 82),(R Z2063 u112 112),Z3684,(R u82 Z997 82)⟩,⟨Z1227,Z2525,Z3946,Z1227⟩⟩,⟨⟨Z334,(R (R Z1496 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z334⟩,⟨Z716,(R u98 Z1841 98),(R u128 (R Z3316 u112 112) 128),Z716⟩,⟨Z1051,(R u107 Z2200 107),Z3801,Z1051⟩,⟨(R (R Z1285 u73 73) u81 81),Z2652,(R (R Z4025 u48 48) u112 112),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1536,(R u63 Z3031 63),(R (R Z509 u66 66) u73 73)⟩,⟨(R u16 Z778 16),(R u98 Z1937 98),Z3488,(R u16 Z778 16)⟩,⟨(R u82 Z1120 82),Z2276,Z3861,(R u82 Z1120 82)⟩,⟨Z1344,Z2745,(R (R Z4056 u48 48) u112 112),Z1344⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1423,(R u63 Z2817 63),Z4127⟩,⟨(R Z612 u80 80),(R Z1628 u64 64),(R u63 Z3139 63),(R Z612 u80 80)⟩,⟨Z935,Z2021,Z3591,Z935⟩,⟨Z1200,Z2375,Z3908,Z1200⟩⟩,⟨⟨Z293,Z1447,Z2912,Z4160⟩,⟨Z654,(R u107 (R u67 Z1790 67) 107),(R u63 Z3239 63),Z654⟩,⟨(R u82 Z1008 82),Z2096,Z3738,(R u82 Z1008 82)⟩,⟨Z1234,Z2594,Z3963,Z1234⟩⟩,⟨⟨(R u67 Z345 67),Z1503,Z2977,(R u67 Z345 67)⟩,⟨(R Z721 u80 80),Z1867,Z3325,(R Z721 u80 80)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3826,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),Z2682,Z4034,(R u18 Z1299 18)⟩⟩,⟨⟨Z524,Z1542,(R Z3093 u64 64),Z524⟩,⟨(R u16 Z783 16),(R u98 Z1944 98),Z3496,(R u16 Z783 16)⟩,⟨Z1153,Z2302,Z3874,Z1153⟩,⟨Z1367,(R (R Z2752 u119 119) u125 125),Z4062,Z1367⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1428,(R u63 Z2824 63),(R (R Z4135 u48 48) u112 112)⟩,⟨Z618,(R (R Z1653 u80 80) u95 95),(R Z3199 u64 64),Z618⟩,⟨Z952,Z2043,Z3596,Z952⟩,⟨Z1213,(R Z2379 u112 112),Z3918,Z1213⟩⟩,⟨⟨Z308,Z1469,Z2933,Z4164⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 Z1810 34),(R u63 Z3246 63),(R (R Z669 u69 69) u73 73)⟩,⟨Z1023,(R u98 Z2148 98),Z3763,Z1023⟩,⟨Z1247,Z2620,Z3971,Z1247⟩⟩,⟨⟨(R Z401 u80 80),Z1510,Z2998,(R Z401 u80 80)⟩,⟨(R u16 Z725 16),Z1886,Z3337,(R u16 Z725 16)⟩,⟨(R u18 Z1081 18),Z2239,Z3830,(R u18 Z1081 18)⟩,⟨(R u82 Z1319 82),(R Z2699 u114 114),(R (R Z4041 u48 48) u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨(R u107 (R u67 Z547 67) 107),(R u63 Z1557 63),Z3113,(R u107 (R u67 Z547 67) 107)⟩,⟨(R u16 Z791 16),Z1955,Z3539,(R u16 Z791 16)⟩,⟨(R Z1176 u95 95),(R (R Z2323 u111 111) u125 125),Z3881,(R Z1176 u95 95)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2767,(R (R Z4070 u48 48) u112 112),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1437,(R Z2881 u64 64),(R (R Z4139 u48 48) u112 112)⟩,⟨Z630,(R u98 Z1739 98),(R u128 Z3215 128),Z630⟩,⟨(R u67 Z962 67),Z2056,Z3639,(R u67 Z962 67)⟩,⟨Z1222,Z2488,(R (R Z3931 u48 48) u112 112),Z1222⟩⟩,⟨⟨Z320,Z1478,Z2948,Z320⟩,⟨Z704,(R u98 Z1836 98),(R u128 (R u127 Z3294 127) 128),Z704⟩,⟨Z1037,(R u98 Z2157 98),Z3784,Z1037⟩,⟨Z1265,(R Z2644 u123 123),Z3977,Z1265⟩⟩,⟨⟨(R u1 Z423 1),Z1532,(R u63 Z3019 63),(R u1 Z423 1)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1905,Z3465,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u107 Z2257 107),Z3837,(R u82 Z1109 82)⟩,⟨(R u82 Z1328 82),Z2722,Z4047,(R u82 Z1328 82)⟩⟩,⟨⟨(R u107 Z557 107),(R u63 Z1566 63),(R u63 Z3125 63),(R u107 Z557 107)⟩,⟨(R u82 Z906 82),Z1983,Z3559,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z3885,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1400,Z2788,Z4077,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1413,(R u63 Z2811 63),Z4110⟩,⟨Z606,(R u63 Z1573 63),(R u63 Z3136 63),Z606⟩,⟨Z922,(R (R Z2010 u111 111) u119 119),Z3577,Z922⟩,⟨Z1190,Z2364,Z3902,Z1190⟩⟩,⟨⟨Z287,Z1444,(R u128 Z2903 128),Z4156⟩,⟨Z638,(R u107 Z1780 107),(R Z3228 u125 125),Z638⟩,⟨(R u82 Z998 82),Z2064,Z3686,(R u82 Z998 82)⟩,⟨Z1228,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3951,Z1228⟩⟩,⟨⟨Z336,(R (R Z1497 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z336⟩,⟨(R Z718 u80 80),Z1850,Z3317,(R Z718 u80 80)⟩,⟨Z1053,(R u107 Z2205 107),Z3803,Z1053⟩,⟨(R (R Z1286 u73 73) u81 81),Z2656,Z4028,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1538,(R u63 Z3036 63),(R (R Z510 u66 66) u73 73)⟩,⟨(R u16 Z779 16),(R u98 Z1938 98),Z3491,(R u16 Z779 16)⟩,⟨(R u82 Z1121 82),Z2297,Z3862,(R u82 Z1121 82)⟩,⟨Z1363,(R (R Z2747 u119 119) u125 125),Z4059,Z1363⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1424,(R u63 Z2820 63),Z4128⟩,⟨(R Z613 u80 80),(R u128 Z1645 128),(R u63 Z3140 63),(R Z613 u80 80)⟩,⟨(R u67 Z949 67),Z2027,Z3593,(R u67 Z949 67)⟩,⟨Z1202,(R Z2376 u112 112),(R (R Z3909 u48 48) u112 112),Z1202⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1452,Z2917,Z4161⟩,⟨Z660,(R u67 Z1791 67),(R u63 Z3240 63),Z660⟩,⟨(R u82 Z1009 82),(R u107 Z2102 107),Z3739,(R u82 Z1009 82)⟩,⟨Z1235,Z2615,Z3964,Z1235⟩⟩,⟨⟨Z353,Z1504,Z2978,Z353⟩,⟨Z722,(R Z1874 u33 33),Z3328,Z722⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3827,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1306 18),Z2683,Z4035,(R u18 Z1306 18)⟩⟩,⟨⟨(R u67 Z543 67),Z1546,(R Z3094 u64 64),(R u67 Z543 67)⟩,⟨(R u16 Z785 16),(R u98 Z1948 98),Z3517,(R u16 Z785 16)⟩,⟨Z1154,Z2307,Z3875,Z1154⟩,⟨Z1369,Z2753,Z4063,Z1369⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1429,(R u63 Z2826 63),(R (R Z4136 u48 48) u112 112)⟩,⟨Z621,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3200 u64 64),Z621⟩,⟨(R u67 Z953 67),Z2044,Z3614,(R u67 Z953 67)⟩,⟨Z1214,(R u63 Z2396 63),Z3919,Z1214⟩⟩,⟨⟨Z309,Z1470,Z2934,Z4165⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1826 98),(R (R u63 Z3247 63) u64 64),(R (R Z670 u69 69) u73 73)⟩,⟨Z1025,(R u98 Z2151 98),Z3765,Z1025⟩,⟨Z1248,Z2636,(R (R Z3972 u48 48) u112 112),Z1248⟩⟩,⟨⟨(R Z403 u80 80),Z1527,Z3001,(R Z403 u80 80)⟩,⟨Z735,Z1892,Z3339,Z735⟩,⟨(R u18 Z1087 18),Z2243,Z3832,(R u18 Z1087 18)⟩,⟨(R u82 Z1322 82),Z2700,Z4044,(R u82 Z1322 82)⟩⟩,⟨⟨(R u107 Z548 107),(R u63 Z1560 63),(R u128 Z3114 128),(R u107 Z548 107)⟩,⟨(R u16 Z794 16),Z1958,Z3540,(R u16 Z794 16)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3882,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2768,Z4073,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z1438,(R Z2883 u64 64),(R (R Z4140 u48 48) u112 112)⟩,⟨Z632,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z3216 128),Z632⟩,⟨(R u67 Z963 67),(R Z2058 u112 112),Z3641,(R u67 Z963 67)⟩,⟨Z1223,Z2499,Z3938,Z1223⟩⟩,⟨⟨(R u67 Z331 67),Z1481,Z2958,(R u67 Z331 67)⟩,⟨Z706,(R u98 Z1837 98),(R u128 (R u127 Z3295 127) 128),Z706⟩,⟨Z1038,(R u98 Z2160 98),Z3787,Z1038⟩,⟨Z1268,(R (R Z2645 u119 119) u123 123),Z3979,Z1268⟩⟩,⟨⟨Z459,Z1533,(R u63 Z3023 63),Z459⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1916 34),Z3467,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u107 Z2258 107),Z3854,(R u82 Z1113 82)⟩,⟨(R u82 Z1329 82),Z2724,Z4048,(R u82 Z1329 82)⟩⟩,⟨⟨(R u107 (R u67 Z558 67) 107),(R u63 Z1568 63),(R u63 Z3126 63),(R u107 (R u67 Z558 67) 107)⟩,⟨(R u82 Z907 82),Z1984,Z3560,(R u82 Z907 82)⟩,⟨Z1182,Z2339,Z3886,Z1182⟩,⟨Z1401,Z2789,Z4104,Z1401⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
