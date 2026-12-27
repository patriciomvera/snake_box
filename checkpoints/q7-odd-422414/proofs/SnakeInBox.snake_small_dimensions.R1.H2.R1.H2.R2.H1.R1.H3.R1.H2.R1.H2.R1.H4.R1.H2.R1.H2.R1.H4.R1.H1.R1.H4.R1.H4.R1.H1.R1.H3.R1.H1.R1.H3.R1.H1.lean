import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1303849 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 114363102478534) (lf 63228563054643)) (node (node (lf 43432789811215) (lf 11677769774) (lf 43432789811215) (lf 43432789811215)) (lf 11142112669538808283150) (lf 48934106587159) (lf 3260675)) (node (node (lf 17044108140551) (lf 15369715802) (lf 17044108140551) (lf 17044108140551)) (lf 12416622745) (lf 139103322218715) (lf 3342661)) (node (lf 121506840682651) (lf 113812943986823) (lf 1908841) (lf 3178869))) (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (lf 3288670247) (lf 62127843385361) (lf 134705476960436)) (node (node (lf 113810124955787) (lf 12483084346) (lf 113810124955787) (lf 113810124955787)) (lf 11216124826914660876304) (lf 66526426882121) (lf 3522841)) (node (node (lf 48932092846103) (lf 15705350250) (lf 48932092846103) (lf 48932092846103)) (lf 12550815914) (lf 9298167940976408625308) (lf 3359063)) (node (lf 87421577519247) (lf 15638143177) (lf 13355992207901063725098) (lf 3506557))) (node (node (node (lf 756688309946753158) (lf 10604134430) (lf 756688309946753158) (lf 756688309946753158)) (lf 90068884532266470469812234) (lf 8855446076609906966672) (lf 8255135803)) (node (node (lf 97317584773263) (lf 1597542) (lf 97317584773263) (lf 97317584773263)) (lf 63225878454323) (lf 67626206978075) (lf 3211559)) (node (node (lf 32437539397643) (lf 16107061360) (lf 32437539397643) (lf 32437539397643)) (lf 12416589985) (lf 106390194929471084095537184) (lf 3473761)) (node (lf 88521357631633) (lf 120410416439435) (lf 110016824868412175078228012) (lf 13087408144))) (node (node (node (lf 13624500363) (lf 1876003) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 5973385299) (lf 1056831)) (node (node (lf 14161191059) (lf 131955220676686) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 53332555817037) (lf 3211577)) (node (lf 120407194820755) (lf 1679555) (lf 1876069) (lf 3539307)) (node (lf 15100813457) (lf 14832771277) (lf 62129722695761) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 102265050841116) (lf 1597575) (lf 1597575)) (lf 1876149) (lf 1712209) (lf 13651140116928103333938)) (node (node (lf 25840603750407) (lf 131953073193006) (lf 25840603750407) (lf 25840603750407)) (lf 792729753094504590) (lf 47834326425623) (lf 3416479)) (node (node (lf 47830836371463) (lf 14630666330) (lf 47830836371463) (lf 47830836371463)) (lf 12416622745) (lf 139103053766813) (lf 3162443)) (node (lf 990878240020267148) (lf 7047028807) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 9597689991) (lf 102265185058846) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 123709085573321) (lf 13872528070710125199416)) (node (node (lf 113811198697607) (lf 12483231802) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 66526963769417) (lf 3408159)) (node (node (lf 84628054252200188107194376) (lf 983141) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33539064504349) (lf 6510338079) (lf 3490135)) (node (lf 87421510402190) (lf 50033081294923) (lf 129758144512170) (lf 3441023))) (node (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 50033618231379) (lf 68727329366109)) (node (node (lf 6493974569610265067656) (lf 933955) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 104576584825608357357895706) (lf 3244331)) (node (node (lf 50031738740763) (lf 16912449650) (lf 50031738740763) (lf 50031738740763)) (lf 1441952) (lf 123709890961569) (lf 3309923)) (node (lf 123705863954585) (lf 8634004080183119200394) (lf 139104127639757) (lf 123154966773776))) (node (node (node (lf 42333143965709) (lf 16107462768) (lf 42333143965709) (lf 42333143965709)) (lf 11879686285) (lf 14564368595) (lf 1720445434587758654)) (node (node (lf 12013756563) (lf 14630469718) (lf 12013756563) (lf 12013756563)) (lf 1515699) (lf 68725718605901) (lf 3440955)) (node (lf 120409073868947) (lf 1745101) (lf 958565) (lf 3408241)) (node (lf 417827) (lf 44535523139599) (lf 13577380161131920359472) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (lf 56628003266567) (lf 62128917192783) (lf 66528306159669)) (node (node (lf 113809185431691) (lf 12482797626) (lf 113809185431691) (lf 113809185431691)) (lf 96218677297294) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 10671562903) (lf 15369764960) (lf 10671562903) (lf 10671562903)) (lf 33539064422427) (lf 123709890863261) (lf 3440975)) (node (lf 17044242358287) (lf 7047028745) (lf 108807751488355205353373736) (lf 3539321))) (node (node (node (lf 11208417415) (lf 10603905054) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 132505178595473) (lf 8389615723)) (node (node (lf 1187857) (lf 704579) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 123709622395033) (lf 3522847)) (node (node (lf 7969822186296669536392) (lf 16107044966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 6376054863) (lf 3440987)) (node (lf 53328528793629) (lf 58829174300683) (lf 68727060930667) (lf 3309953))) (node (node (node (lf 9597722763) (lf 13825064995) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 63228026216531) (lf 114852675792889672658288700)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 837768498751226002) (lf 120960977617098) (lf 3440943)) (node (lf 102815008792731) (lf 680003) (lf 1013430876934635680) (lf 3424615)) (node (lf 10805813401) (lf 7315497035) (lf 139104396091565) (lf 128652524994576))) (node (node (node (lf 918828891648401546) (lf 16912769148) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349415) (lf 14832836821) (lf 8658034801)) (node (node (lf 99516339658901) (lf 835670) (lf 99516339658901) (lf 99516339658901)) (lf 1466519) (lf 53332555767837) (lf 3162431)) (node (lf 8043618171440365453450) (lf 1630279) (lf 2007269) (lf 3506545)) (node (lf 1466531) (lf 12322848423588720623686) (lf 132506990543024) (lf 123155503644696)))) (node (node (node (node (lf 1006706695) (lf 128653330300956) (lf 1006706695) (lf 1006706695)) (lf 11342766215) (lf 53331750395921) (lf 112434676557187076642734132)) (node (node (lf 96217938927759) (lf 119859250413626) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688745) (lf 48934106603545) (lf 3457297)) (node (node (lf 711652314142883974) (lf 15033319520) (lf 711652314142883974) (lf 711652314142883974)) (lf 94905178115550791936065562) (lf 8265136760400524181660) (lf 3162451)) (node (lf 86441664369572614550765582) (lf 15638012103) (lf 1925227) (lf 3391869))) (node (node (node (lf 1122313) (lf 15369224222) (lf 1122313) (lf 1122313)) (lf 15637881001) (lf 123709085524113) (lf 8255332443)) (node (node (lf 82209907429036952849072136) (lf 15033172035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030800529) (lf 1794139) (lf 3260709)) (node (node (lf 32437673631771) (lf 131957099724906) (lf 32437673631771) (lf 32437673631771)) (lf 4228341807) (lf 70925010313297) (lf 3318163)) (node (lf 18143888220177) (lf 120410416455883) (lf 68726792478765) (lf 9663963152))) (node (node (node (lf 11476787339) (lf 14630469667) (lf 11476787339) (lf 11476787339)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 16980541660)) (node (node (lf 5570453523) (lf 13825253454) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 990912328639266970) (lf 3244337)) (node (lf 102814874558603) (lf 1728707) (lf 63229100089443) (lf 3359083)) (node (lf 15100813469) (lf 14027432139) (lf 8855504637150434525356) (lf 138548129792016))) (node (node (node (lf 25839664226315) (lf 113261375242286) (lf 25839664226315) (lf 25839664226315)) (lf 11142112670088899674150) (lf 14832803989) (lf 3162371)) (node (node (lf 954862087519248530) (lf 983126) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279119897) (lf 68725718556701) (lf 3195205)) (node (lf 51129237020685) (lf 47834057990151) (lf 1612345848116297798) (lf 3424627)) (node (lf 1384611) (lf 114912858300615) (lf 64329148555347) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 114363102478478) (lf 13651140117479000129618)) (node (node (lf 43433863553039) (lf 15369355310) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510375) (lf 52232775721031) (lf 3293443)) (node (node (lf 47830836387863) (lf 14630568026) (lf 47830836387863) (lf 47830836387863)) (lf 1515689) (lf 123709890977949) (lf 3211591)) (node (lf 720662262378037388) (lf 109964519030918) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 62128917192721) (lf 66528306077785)) (node (node (lf 113811198697611) (lf 128655343566906) (lf 113811198697611) (lf 113811198697611)) (lf 11879702701) (lf 66526426882073) (lf 3244315)) (node (node (lf 31337759285257) (lf 16107044965) (lf 31337759285257) (lf 31337759285257)) (lf 12550815898) (lf 6510338139) (lf 3408215)) (node (lf 87971601793174) (lf 15638012041) (lf 13355992207350703931434) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 10604183582) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 8855446076609906933904) (lf 2072701)) (node (node (lf 114909770817679) (lf 15705071722) (lf 114909770817679) (lf 114909770817679)) (lf 63225475784723) (lf 67626072694811) (lf 3260711)) (node (node (lf 50031738724379) (lf 16107110512) (lf 50031738724379) (lf 50031738724379)) (lf 12349472928) (lf 106390194929471084095471648) (lf 3490145)) (node (lf 10805829789) (lf 129206509461643) (lf 139104396091627) (lf 113259361976336))) (node (node (node (lf 7453250302387237781643) (lf 1335398) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 6241820755) (lf 1007711)) (node (node (lf 10403111059) (lf 13825359950) (lf 10403111059) (lf 10403111059)) (lf 1098979476296319124) (lf 68725987057755) (lf 3326265)) (node (lf 102815008776331) (lf 1745091) (lf 827491) (lf 3244397)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 13577380161132188991568) (lf 95667712540696)))) (node (node (node (node (lf 1204363) (lf 13087506460) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 44535523155985) (lf 2007157)) (node (node (lf 43433863667727) (lf 11677876270) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688294) (lf 12617996333166656897094) (lf 3449251)) (node (node (lf 87421443301523) (lf 14630715482) (lf 87421443301523) (lf 87421443301523)) (lf 12416524441) (lf 139103322218709) (lf 3342667)) (node (lf 990879889489035404) (lf 4899528713) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 132505178595529) (lf 13872528070710125068344)) (node (node (lf 113811198828687) (lf 138550948364346) (lf 113811198828687) (lf 113811198828687)) (lf 11879702673) (lf 66526963769369) (lf 3440927)) (node (node (lf 101715094462613) (lf 1876088) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860085) (lf 6376087639) (lf 3539287)) (node (lf 1318945) (lf 58829174317131) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 63227757764691) (lf 68726792364093)) (node (node (lf 7674638256168252850316) (lf 1597554) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170899) (lf 104576584825607806998102042) (lf 3309867)) (node (node (lf 85232590957988797898440714) (lf 16912449656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12349472928) (lf 123709890896033) (lf 3342691)) (node (lf 10805829777) (lf 8634058123378647646346) (lf 139104127639725) (lf 9664503824))) (node (node (node (lf 86321394720907) (lf 1335410) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 14832804051) (lf 8658067577)) (node (node (lf 14161240211) (lf 15033172054) (lf 14161240211) (lf 14161240211)) (lf 1515687) (lf 51133398229021) (lf 3473723)) (node (lf 120409073868939) (lf 1876173) (lf 1876195) (lf 3441009)) (node (lf 811043) (lf 44535523106831) (lf 132507057660081) (lf 113259898847256)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 10846892702916925472774) (lf 53331750412305) (lf 68727329415253)) (node (node (lf 87420906365063) (lf 13087752250) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 1777753) (lf 3383707)) (node (node (lf 10268893319) (lf 15033221216) (lf 10268893319) (lf 10268893319)) (lf 94905178124558541550665770) (lf 139103322218653) (lf 3457359)) (node (lf 86441664234464075638292494) (lf 99135754527527676485877768) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 132506252353741) (lf 8389615707)) (node (node (lf 82208726765350394861289480) (lf 1597526) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 132503030833297) (lf 123159866671256) (lf 3178789)) (node (node (lf 1269787) (lf 933990) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 6376054815) (lf 3473755)) (node (lf 18144022437905) (lf 58829979607051) (lf 62129722712141) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 50033618214931) (lf 114852675792889672121417788)) (node (node (lf 5570224147) (lf 13825130574) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 990912328639266970) (lf 3457327)) (node (lf 120407194837147) (lf 811075) (lf 123709823844512) (lf 3457383)) (node (lf 123705863938201) (lf 6241787981) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 918828892453732493) (lf 102266258800686) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189316623) (lf 16443449557) (lf 8658034785)) (node (node (lf 810733705035423890) (lf 15704342614) (lf 810733705035423890) (lf 810733705035423890)) (lf 1368215) (lf 68725987057741) (lf 3350935)) (node (lf 1286173) (lf 47834058006599) (lf 57731273482311) (lf 3539313)) (node (lf 1859747) (lf 12322848423588720623630) (lf 132506722107568) (lf 10201374744)))) (node (node (node (node (lf 4764803079) (lf 131951865233436) (lf 4764803079) (lf 4764803079)) (lf 11745419399) (lf 62127843418129) (lf 139104664330421)) (node (node (lf 113810124972175) (lf 123157785346106) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 53332287348809) (lf 3490065)) (node (node (lf 1253401) (lf 15033368672) (lf 1253401) (lf 1253401)) (lf 94905178124557991190806554) (lf 9298167940976811344028) (lf 3277139)) (node (lf 88521357615255) (lf 14564335817) (lf 59930565173323) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 10604036126) (lf 13745036271623) (lf 13745036271623)) (lf 1400875) (lf 132506252353681) (lf 8255332411)) (node (node (lf 82209907429036952849055752) (lf 15033983072) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16174686353) (lf 51133398278219) (lf 3309861)) (node (node (lf 50029859676187) (lf 15704408170) (lf 50029859676187) (lf 50029859676187)) (lf 4228341791) (lf 53332555735073) (lf 3375457)) (node (lf 53328528777241) (lf 129206509478091) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 102158438020455122562727954) (lf 16980476124)) (node (node (lf 82814444134824463330082835) (lf 15369617486) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094107701) (lf 120410617757850) (lf 3162419)) (node (lf 120407060603019) (lf 1859779) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 10805780625) (lf 14832738507) (lf 9298226494919463764140) (lf 85772107743256))) (node (node (node (lf 43431850270731) (lf 11677646894) (lf 43431850270731) (lf 43431850270731)) (lf 11142049619144025096206) (lf 9003002018649834406036) (lf 3187075)) (node (node (lf 1237015) (lf 16912449622) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 68725718491165) (lf 3227973)) (node (lf 51131384569877) (lf 56630687883271) (lf 1612345848116297766) (lf 3473779)) (node (lf 1417379) (lf 114912858300559) (lf 64329148555315) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 114363102445710) (lf 13651140117479000129586)) (node (node (lf 25840603750411) (lf 11677777966) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510351) (lf 48934106488855) (lf 3326211)) (node (node (lf 47830433718279) (lf 128657491050586) (lf 47830433718279) (lf 47830433718279)) (lf 1515673) (lf 139103053766869) (lf 3342663)) (node (lf 990879889489084564) (lf 113263053914246) (lf 62129454243913) (lf 3375481))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (lf 2751782921) (lf 123709085573325) (lf 66528306077753)) (node (node (lf 96217938911367) (lf 131953878499386) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849709) (lf 66526963769429) (lf 3522845)) (node (node (lf 84628054252200188107210772) (lf 16108003440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12550750362) (lf 6510338135) (lf 3424599)) (node (lf 87971601793166) (lf 8560262142083443769480) (lf 130307900137643) (lf 3383707))) (node (node (node (lf 1812062219) (lf 138549069316126) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 8855446076609772716176) (lf 68727732084845)) (node (node (lf 114910844559503) (lf 16107044931) (lf 114910844559503) (lf 114910844559503)) (lf 63225878437907) (lf 104576584825608357357961290) (lf 3326247)) (node (node (lf 32437673615379) (lf 138554572243056) (lf 32437673615379) (lf 32437673615379)) (lf 1507504) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 123705863954589) (lf 129207314768011) (lf 132507057873101) (lf 9664380944))) (node (node (node (lf 15944059559947) (lf 15704809578) (lf 15944059559947) (lf 15944059559947)) (lf 11879686315) (lf 6241853525) (lf 1007679)) (node (node (lf 12013723795) (lf 13825409102) (lf 12013723795) (lf 12013723795)) (lf 12416606375) (lf 53332555816989) (lf 3359035)) (node (lf 120407194820747) (lf 1679561) (lf 860261) (lf 3285391)) (node (lf 319523) (lf 15906611405) (lf 13577380161132188991536) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 53331750412361) (lf 68727597867123)) (node (node (lf 87420906365067) (lf 11677925422) (lf 87420906365067) (lf 87420906365067)) (lf 96768768688270) (lf 12617996333166656897046) (lf 3482023)) (node (node (lf 10268893331) (lf 138553095848026) (lf 10268893331) (lf 10268893331)) (lf 1531963) (lf 123709890928797) (lf 3359055)) (node (lf 1302559) (lf 5973352521) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (lf 7046766601) (lf 132506252353743) (lf 13872528070709319761976)) (node (node (lf 6420178585566483398790) (lf 13825065027) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16174686383) (lf 66526426767385) (lf 3473695)) (node (node (lf 101715094462601) (lf 16913309820) (lf 101715094462601) (lf 101715094462601)) (lf 33539064438813) (lf 6376087631) (lf 3359067)) (node (lf 18144022470681) (lf 58829979639883) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 63228026200147) (lf 114852675792889672658419804)) (node (node (lf 1204243) (lf 983107) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 121510733373595) (lf 3359023)) (node (lf 87421711769747) (lf 581699) (lf 123709622460577) (lf 3359079)) (node (lf 123705863954577) (lf 5436448843) (lf 130307900154029) (lf 15369109520))) (node (node (node (lf 95118293082253) (lf 983075) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907596) (lf 16443416787) (lf 8658067569)) (node (node (lf 14161436819) (lf 827478) (lf 14161436819) (lf 14161436819)) (lf 1515671) (lf 68725718605853) (lf 3522875)) (node (lf 6862900449933387776138) (lf 1876181) (lf 1908965) (lf 3457393)) (node (lf 1368227) (lf 52232104534087) (lf 132506990739664) (lf 10201251864)))) (node (node (node (node (lf 873787397950750854) (lf 15369207836) (lf 873787397950750854) (lf 873787397950750854)) (lf 10847144904496058220550) (lf 62127843434513) (lf 68727597867093)) (node (node (lf 96216999387271) (lf 113262180548666) (lf 96216999387271) (lf 96216999387271)) (lf 26941189365777) (lf 53332287348821) (lf 3375377)) (node (node (lf 10671546515) (lf 128657893703776) (lf 10671546515) (lf 10671546515)) (lf 94905178124558541550665754) (lf 139103053717661) (lf 3490127)) (node (lf 86441664369572614550798358) (lf 14027399367) (lf 131957033566376) (lf 3219847))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 123709085556881) (lf 8389615675)) (node (node (lf 82209907356971112272592904) (lf 14630469699) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879653521) (lf 119311240331416) (lf 3195173)) (node (node (lf 17044376608787) (lf 983142) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 6375989279) (lf 3490139)) (node (lf 53328528793625) (lf 99739700883462732043010058) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 704547) (lf 13624254603) (lf 13624254603)) (lf 8633913991695816810658) (lf 63227757748243) (lf 139104597410012)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 120960977617050) (lf 3506479)) (node (lf 102814874558611) (lf 1630403) (lf 123709823778976) (lf 3506535)) (node (lf 10805813393) (lf 7315529805) (lf 139104127393965) (lf 9664610320))) (node (node (node (lf 1171471) (lf 11677491246) (lf 1171471) (lf 1171471)) (lf 34637770743847) (lf 14564368533) (lf 8657969249)) (node (node (lf 954848893111279762) (lf 16107044950) (lf 954848893111279762) (lf 954848893111279762)) (lf 101167016493206) (lf 53332555702301) (lf 3547567)) (node (lf 33537051025421) (lf 56630687899719) (lf 57731273482279) (lf 3359091)) (node (lf 434221) (lf 12322848423588720590862) (lf 1085497268139327664) (lf 15369175064)))) (node (node (node (node (lf 1543626759) (lf 10469916700) (lf 1543626759) (lf 1543626759)) (lf 783718705347707014) (lf 62128917192777) (lf 138554908639444)) (node (node (lf 113811198713999) (lf 12483076154) (lf 113811198713999) (lf 113811198713999)) (lf 62125695672337) (lf 66526963769431) (lf 3522833)) (node (node (lf 31337759301641) (lf 138553498501216) (lf 31337759301641) (lf 31337759301641)) (lf 102816351084699) (lf 9298167940976811278492) (lf 3293523)) (node (lf 88521357615247) (lf 15638077641) (lf 13355992207901063921738) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 128653464518686) (lf 22541666230281) (lf 22541666230281)) (lf 58827831894059) (lf 8265082710607389065360) (lf 8255266907)) (node (node (lf 88520417992845) (lf 1876035) (lf 88520417992845) (lf 88520417992845)) (lf 8855234388183685070992) (lf 67626206978131) (lf 3326245)) (node (node (lf 32437539397651) (lf 15704457322) (lf 32437539397651) (lf 32437539397651)) (lf 4228243487) (lf 106390194929471084095537232) (lf 3408225)) (node (lf 53328528777233) (lf 129207314784459) (lf 68727060930605) (lf 95667175669776))) (node (node (node (lf 11476885643) (lf 15033172003) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 116562394103954) (lf 1056891)) (node (node (lf 10403094675) (lf 13825261646) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 1810525) (lf 3277107)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 123705863905425) (lf 15906480331) (lf 9298240007367613317292) (lf 86871619387416))) (node (node (node (lf 25839664226311) (lf 119858445107246) (lf 25839664226311) (lf 25839664226311)) (lf 11142112670088899674126) (lf 52232775721043) (lf 3195139)) (node (node (lf 17044108140563) (lf 123159932829786) (lf 17044108140563) (lf 17044108140563)) (lf 1405154423310975000) (lf 123709890978005) (lf 3260741)) (node (lf 51131384569869) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 3506547)) (node (lf 1482915) (lf 114912858267791) (lf 64329148424243) (lf 10201481240))))) (node (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 113813011087502) (lf 13651140117478999998514)) (node (node (lf 43432789794827) (lf 128654538260526) (lf 43432789794827) (lf 43432789794827)) (lf 97318524477583) (lf 52232641470535) (lf 3350935)) (node (node (lf 47830836371475) (lf 131956025983066) (lf 47830836371475) (lf 47830836371475)) (lf 12416524441) (lf 139103053766861) (lf 3424585)) (node (lf 990879889489084556) (lf 1646665) (lf 62129454243881) (lf 3408249))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 132505178595533) (lf 13872528070710125199448)) (node (node (lf 113810124955783) (lf 12483182650) (lf 113810124955783) (lf 113810124955783)) (lf 11879702697) (lf 66526426865689) (lf 3359007)) (node (node (lf 84628054252200188107210760) (lf 1876082) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102816283967642) (lf 6510338127) (lf 3473751)) (node (lf 87971601760398) (lf 1663051) (lf 129758144512202) (lf 3408255))) (node (node (node (lf 2885804043) (lf 11677319203) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 1728595) (lf 70926889361469)) (node (node (lf 114910844690577) (lf 16107724912) (lf 114910844690577) (lf 114910844690577)) (lf 11289668610479358230546) (lf 104576584825608357357961242) (lf 3162411)) (node (node (lf 32437673615371) (lf 983154) (lf 32437673615371) (lf 32437673615371)) (lf 1507488) (lf 106390194929469984315408416) (lf 3539297)) (node (lf 10805829785) (lf 8043708269824413548682) (lf 132507057873069) (lf 119856431841296))) (node (node (node (lf 24740957921293) (lf 16107044899) (lf 24740957921293) (lf 24740957921293)) (lf 15906218155) (lf 7852499029) (lf 778303)) (node (node (lf 14161207443) (lf 138552290541646) (lf 14161207443) (lf 14161207443)) (lf 12416606359) (lf 51133398294557) (lf 3391803)) (node (lf 120409073901723) (lf 1745097) (lf 893029) (lf 3375473)) (node (lf 352291) (lf 1695823) (lf 13577380161132188794928) (lf 10201096216)))) (node (node (node (node (lf 1597579) (lf 10469687324) (lf 1597579) (lf 1597579)) (lf 56628003282983) (lf 44535523123217) (lf 66528306159701)) (node (node (lf 96216999387275) (lf 138550143057966) (lf 96216999387275) (lf 96216999387275)) (lf 96768768655502) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 87421443301511) (lf 15033213024) (lf 87421443301511) (lf 87421443301511)) (lf 33539064487963) (lf 139103322218701) (lf 3408207)) (node (lf 18144022454295) (lf 7047094345) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 123709085573265) (lf 8389615731)) (node (node (lf 7600842263877932630150) (lf 13826023502) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879686289) (lf 123709622493337) (lf 3490079)) (node (node (lf 7969822190145161576596) (lf 15704342630) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 6376087583) (lf 3391835)) (node (lf 18144022470673) (lf 50033081278475) (lf 1941613) (lf 3539327))) (node (node (node (lf 5033517067) (lf 1597603) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 63227623530515) (lf 114852675792889672658419772)) (node (node (lf 1812127763) (lf 1597560) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 120410684874907) (lf 3408175)) (node (lf 87421711769739) (lf 614467) (lf 123709823844560) (lf 3408231)) (node (lf 15100813471) (lf 6241755211) (lf 139104396091597) (lf 9664512016))) (node (node (node (lf 918820095555379338) (lf 1335416) (lf 918820095555379338) (lf 918820095555379338)) (lf 1433647) (lf 14295916693) (lf 8658067553)) (node (node (lf 29139004497941) (lf 1876054) (lf 29139004497941) (lf 29139004497941)) (lf 12013854871) (lf 68725987057749) (lf 3277117)) (node (lf 8043492070650799079562) (lf 1026937276964864194) (lf 1941733) (lf 3482023)) (node (lf 1400995) (lf 43435743043599) (lf 132506990739632) (lf 119856968712216)))) (node (node (node (node (lf 1105927) (lf 10469818396) (lf 1105927) (lf 1105927)) (lf 11745435815) (lf 62128917192781) (lf 68727597867061)) (node (node (lf 113809185431687) (lf 12482953274) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688749) (lf 66526426882133) (lf 3408145)) (node (node (lf 10671546503) (lf 131956428636256) (lf 10671546503) (lf 10671546503)) (lf 94905178124558541550600218) (lf 139103053652125) (lf 3539279)) (node (lf 86441664369572614550798350) (lf 14564270279) (lf 128108407095464) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 10604027934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637815465) (lf 132506252353737) (lf 8255332459)) (node (node (lf 82209907429036952849072140) (lf 14631329882) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16174686377) (lf 123159866572952) (lf 3227941)) (node (node (lf 17044376608779) (lf 16912449638) (lf 17044376608779) (lf 17044376608779)) (lf 11658617006051033448476) (lf 1843297) (lf 3539291)) (node (lf 53328528793617) (lf 99740291233316286277107722) (lf 68726792478797) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 1335382) (lf 10403045515) (lf 10403045515)) (lf 8633859947400709554314) (lf 63228026183699) (lf 16980541676)) (node (node (lf 5570256915) (lf 123159127523406) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 120960977551514) (lf 3522863)) (node (lf 120407060603027) (lf 1663171) (lf 123709555343520) (lf 3309929)) (node (lf 123705863938193) (lf 7315628109) (lf 9298240007368016167116) (lf 9664659472))) (node (node (node (lf 17043571204107) (lf 13087653934) (lf 17043571204107) (lf 17043571204107)) (lf 34637770711055) (lf 16443482325) (lf 14167680481138641338464)) (node (node (lf 954862087250813074) (lf 933974) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 68725987057693) (lf 3178821)) (node (lf 51131384569883) (lf 56630687948871) (lf 57731273252903) (lf 3391859)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 67627817787475) (lf 10201382936)))) (node (node (node (node (lf 2617368583) (lf 10469965852) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 53331750363153) (lf 138554908639412)) (node (node (lf 96217938911371) (lf 15369453626) (lf 96217938911371) (lf 96217938911371)) (lf 62125695639569) (lf 53332287348761) (lf 3391763)) (node (node (lf 48929945346057) (lf 1876070) (lf 48929945346057) (lf 48929945346057)) (lf 102816283967642) (lf 9298154428528259072156) (lf 3342675)) (node (lf 88521357582479) (lf 14027399305) (lf 13355992207901063921706) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 131951999451166) (lf 40133852274697) (lf 40133852274697)) (lf 90067113590792198824411146) (lf 8855378520966094717072) (lf 8255266875)) (node (node (lf 97316511015053) (lf 1876163) (lf 97316511015053) (lf 97316511015053)) (lf 1466419) (lf 51133398278171) (lf 3162407)) (node (node (lf 50029725442067) (lf 138554169589866) (lf 50029725442067) (lf 50029725442067)) (lf 1432179320012783646) (lf 106389051217826615441096736) (lf 3440993)) (node (lf 53328528744465) (lf 129207314800843) (lf 110016382146554406048989228) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 15033720928) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 119860928987282) (lf 1056863)) (node (node (lf 12013707411) (lf 128656685744206) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 53332555817045) (lf 3309875)) (node (lf 102815008776339) (lf 1646787) (lf 125359560868002) (lf 3457387)) (node (lf 15100813465) (lf 13758980237) (lf 1974385) (lf 10200834072))) (node (node (node (lf 25840603766799) (lf 123156980039726) (lf 25840603766799) (lf 25840603766799)) (lf 11142112670088899641358) (lf 48934106587207) (lf 3227907)) (node (node (lf 47830433718291) (lf 14630559834) (lf 47830433718291) (lf 47830433718291)) (lf 1515701) (lf 123709890977997) (lf 3293509)) (node (lf 85837127537679366701088780) (lf 98531217785703672605851654) (lf 1612345298024710182) (lf 3539315)) (node (lf 1417385) (lf 113813078204559) (lf 67627683438675) (lf 10201530392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25363e4829b10fd 0x253e1a683530af1 0x25460f281eb0af5 0x100a4a9c39b06dd) (w 0x9f24aac407072a 0x1e943a6495780fe 0x256e3d286a692b3 0x257648985831235)) (q (w 0x1fea4afc4ab0fed 0x25864a189170956 0x244a4b1c0590159 0xc8a4afc93512be) (w 0x1e2c3c449658266 0x1e243c5876a92cf 0x1b324b5c5e912d3 0x9f43c2896d8f4a))) (q (q (w 0x25c63c5873e92df 0x25d62a289738f12 0x160c31349778c56 0x25ee4ad873a92f3) (w 0x1e8c334497d8332 0x1e943c2497f8d26 0x1a2c3c4862a9303 0x26163d2873a9307)) (q (w 0x1cec4c3c7a50f45 0x262e2a289898cd2 0x25e42bc89590f09 0x1e94372498d8b06) (w 0x24c421187ce931f 0x264e34687529323 0x261c3c249958afe 0x13424cbc669130f)))) (q (q (q (w 0xf644a94999877e 0x1d9a4cec4051337 0x26863d1899f8f4a 0x15124d1c6690bd2) (w 0x1a4435849a58e76 0x1bec3c18762934f 0x1a6a2e0c35d0b82 0x934148469b8e8a)) (q (w 0x25ae4b589788df7 0x26a648384e51035 0x1eba3d6c7ad0cd1 0x1ac635886690d22) (w 0x26ae369876f0d59 0x10124d6c371080d 0xd6c2d349af86e2 0x6fc2a249b186ae))) (q (q (w 0x149447449b38846 0x14ac47e49b58a46 0x65a4dac9b511d6 0x267420349b78292) (w 0x26e611e827c933b 0x1b6a4ddc8271052 0xe642cb46db8f26 0xa642c785e4937b)) (q (w 0x26fe4cf874c8533 0x270631689690bc9 0x270e33585b10b06 0x195a4e2c9ab032d) (w 0x73c0d349c784ce 0x272e2e185ec9393 0x154c2aa84691335 0x1cf24e6c4d709aa))))) (q (q (q (q (w 0x155a4e7c7990f36 0x215c00a49d1885a 0x1d143a149d39166 0x1c4e3b7871293ab) (w 0x155a4ebc2b70695 0x1d1438a49d9886e 0x20ca4edc6d50e2b 0x56c00a49dd8a56)) (q (w 0x1e94396415b82ae 0x22aa4efc73b0e5b 0x1b9a4f0c8990c66 0x279635489e38f36) (w 0x224c426815b1131 0x22dc42d801482b7 0x5740aa815910b7 0x1cb43cb415b82b6))) (q (q (w 0x243429588fa916f 0x21c4468801493cf 0x217c45d801493d3 0x224c426801493d7) (w 0xd743438700909b 0x10a41b749ed8d7a 0x155c287850b13df 0x13fc4f749f18aa6)) (q (w 0x1ea63d4866893df 0xdbc28784250aa9 0x27ce4f884b1095e 0x27d6287850b06dd) (w 0x196c4fbc26b0691 0x141c1dc84d693f3 0x21f405588d493f7 0x14b429888e893fb)))) (q (q (q (w 0x22cc4f988d293ff 0x2806295852d11de 0x280e42d80a111a9 0x235a369c68d0da5) (w 0x52502c9eb0142 0x22cc42b88d30142 0x23aa503ca050a4a 0x281c504c5270a62)) (q (w 0x6940d1810b140f 0x2ac43f4a0b838e 0x2ac43d4a0d91ae 0x283e506852511a6) (w 0x23ea508c42506dd 0x234a509c8450a66 0x5b250ac82f0a66 0x20c250bc00f0026))) (q (q (w 0x285650a85350a62 0x2866477852b1201 0x134250dc1650029 0x195250ec35706b2) (w 0x1c9250fc56f0ae2 0x288e3558a218f16 0x1e943904a25891e 0x123c513c7850e43)) (q (w 0x267c3534a298c56 0x18841f186548d4f 0x1dbc3d54a2b86de 0x1b5e34886d6945b) (w 0x123c517ca210e21 0xa8c1a44a3187ea 0x28d6283836e9467 0x1e6251bc7210e75)))))) (q (q (q (q (q (w 0x1a3c3574a398f36 0x28ee05581a88d5f 0x1a3e34787430a85 0x223c51ec2a30415) (w 0x64a51fc92d10e2 0x18bc3284a41944a 0x28fc153888e9487 0x23bc42b820a947f)) (q (w 0x291e37b835c948b 0x29262b785710cad 0x21c649688710415 0x1af2525c2f30521) (w 0x135a343c1f70d0e 0x39c26a46bd8782 0x14cc2928834949b 0x28f61538a3c949f))) (q (q (w 0x29461a282650641 0x225a529c1670351 0x27aa52ac89b0a4a 0x216a52bc87f0496) (w 0x29660b3816302be 0x5252dc24d0515 0x123a52ec16302be 0xab41a24a5f9442)) (q (w 0x298e4e7854694c3 0x1352532c1610029 0x1e943864a678a02 0xfd4535c73b14d3) (w 0x29be3cd872e94db 0x29ce2638a718e46 0x1ab253ac66b1089 0x29e61fa8a778e26)))) (q (q (q (w 0x29ee337866b1235 0x29f641a86731085 0x29fe33886751235 0x21ea540c2b10691) (w 0x2b2541c8270a66 0x2a16202840100b6 0x23ba543c3550705 0x662544c8390a66)) (q (w 0xcec4394a8b944a 0xce44144a8d904e 0x20ba546ca8d067a 0xd1a547c8311462) (w 0x2a4e1828a9183be 0x23a24eec9dd1061 0x27764ee85330a5e 0x22ca54ac3c109a1))) (q (q (w 0xa2a54bc82d0a66 0x10b415285f104ce 0x2a6e2c1857c9533 0x23e254ec83b107e) (w 0x17a254fc8430a66 0x20fc2c18a9d137e 0x21dc00a49bf9076 0x214c00a48499092)) (q (w 0x14a44184853915e 0x20f254eca4f11d6 0x2452550c8410ab2 0xb7407c4aa38ab2) (w 0xb764df884281f3 0x26fe409813b11f9 0x2a9648986731269 0x165a553c1ed0439))))) (q (q (q (q (w 0x2aa62f885ef073a 0x2aae10b82a7051d 0x228441d8139102d 0x2abe3588198955b) (w 0x29fc48b86731285 0x2ac6164832094ff 0x2ace1cd83a10be5 0x1db255ac3d90889)) (q (w 0x2ade2f4876d8d1a 0x2ae643d849d1119 0x204c48e84ed11f9 0x15bc1f185dc9577) (w 0xd9c1b48444957b 0x2b06175828e957f 0x1e943ac4ac38526 0x18b2563c785158b))) (q (q (w 0x42c50d4ac992d2 0x71c0d381a5021e 0x26d425187f1021f 0x2ac42f891b1176) (w 0x293c298852511ae 0x244c56189c29437 0x2ac48d8a1b05ee 0x293c298852511ae)) (q (w 0x2b0e17681a69437 0x286c48b82ad1581 0x235c055891d122a 0x286e52785250a62) (w 0x2b06198823d062d 0x59c0a9889b1026 0x2b2e33386630266 0x1b9456582ed0351)))) (q (q (q (w 0x18ac3068918959b 0x128c56686930f0a 0xbdc32f81c70fe2 0x247448d89b5149e) (w 0x149450d887f122a 0x136a566ca4f1586 0x180c567c3a7088e 0x2b463ac87750b46)) (q (w 0x18ac11e87850d26 0x1fc419184a31136 0xbdc331865f060a 0x244c2ac82e9136a) (w 0x246430685251232 0x2b340538a0702c2 0x247448a8a1b10fe 0x14944da891b11ae))) (q (q (w 0x1de250dc531149e 0x267c3ac4a4f8f16 0x167c566c5e5133f 0x1e963d2877495a7) (w 0x167a56aca1b11d5 0x2b143cb4ad7933e 0x1e943b34ad98b3a 0x136c0a9852095b7)) (q (w 0xd641b08363143a 0xbb40d14add86ae 0x18b256fc1610386 0x267c2d04ae18f0a) (w 0x1e72571c5e7133f 0xcc43c486510d16 0x1e263068a550c56 0x13dc17488f70646))))))) (q (q (q (q (q (q (w 0x1fb42558adf101e 0x26d44e981611416 0x198c32f80a1014e 0x2a7456a8a1b05ee) (w 0x2b542938a1b11a6 0x2b962b785da95bf 0x23dc0b384f70f11 0x70c17681a9101e)) (q (w 0x2b7c17b86630cbe 0x2b0c54e8a1b15aa 0x2b542558a9d15be 0x2b0e51c87868f13) (w 0x1e2650d87890fd9 0x2b743c48857021d 0x26d456f8a9d1436 0x286c47c8a1b11f6))) (q (q (w 0x29c52e83228f13 0x29763c986789437 0x2b560fb80010d66 0x210a56fc60f0c55) (w 0x1e6c3bb4ae78c1a 0x2bae3d2878495d3 0x286c44b4aed8c0a 0x2a7442b88b311a6)) (q (w 0x1fb2577c5250a4e 0x8342bf4af19416 0x180c15f848705ea 0x198c3a687750c0a) (w 0x1dd61678a1a8e9b 0x16bc26b83fb0bd9 0xcc4521864f09ba 0x245c2c087751136)))) (q (q (q (w 0x204c25189790c4e 0x1e5c50581c30fe2 0x68c3a686930f0a 0x198c32f8559022a) (w 0x23ac48a885f1176 0x28405389eb02c2 0x26d454e8a0911ae 0x1d3a3a6c91b1232)) (q (w 0x246a505c7770f36 0x244c48c874d0c1a 0x21123a6c789123a 0xafc17a4a1b95ce) (w 0xa041898ae7841a 0x1e5c34986cd0dca 0x203c27b83311486 0x68c52a823d0386))) (q (q (w 0x58408a87750c1a 0x29c05089d311f2 0x22cc47d88d3141e 0x26d454e88f310ae) (w 0x1d34293852511ee 0x199c331865f00ea 0x19e4000474d8f12 0x1acc10886798cf6)) (q (w 0x23dc16081f711e2 0x19ee42a88b111da 0x101c2018395150d 0x2bd600183c115e7) (w 0x2bde08b81150029 0x6924c1c9830f39 0xd1257cc1530386 0x167a57dc25704ca))))) (q (q (q (q (w 0x2bda57ec6930eb2 0x2c060d48aff95ea 0x2b7442b8a0911a6 0x2c0e3a689b5153a) (w 0x17ca582ca390ed1 0x23d42c0887b055a 0x25e4313823d0812 0x1cf43c383170a8e)) (q (w 0x1e6434986890dca 0x183425586510f2e 0xcc447b88f911e2 0x2c0c099816714aa) (w 0x1fb440784f70376 0x23cc42b88fb021e 0x199c331865f11d6 0x26d454e8af915ba))) (q (q (w 0x25742f24b038e9a 0x194c3cc86890ed2 0xa4c15689170b62 0x2454331865f068a) (w 0x148422e84d4960f 0x101c20283b9157e 0x2bd416689eb0066 0x28f40b383230352)) (q (w 0xd1444d81cb055a 0x24744888331068e 0x2b7442f8af91026 0x2c2e01984049613) (w 0xb3422e89eb157e 0x59c19181a909aa 0xb3642f8af504b2 0x29360b08a4d0351)))) (q (q (q (w 0xab451e82a30599 0xc40e5828f0522 0x27ac48881a9034a 0xc6526885f15ea) (w 0xa42586c19b068d 0x28f415182cd0436 0x69c0e58911055a 0x29344f58031161a)) (q (w 0x235c57a8b0709ba 0x149442f89b51412 0x1e245848345153a 0x149446b8add123a) (w 0x26d454e8a091606 0x2b9c30240318e9a 0x1a2c367877904f2 0x1b9c374823d0d12))) (q (q (w 0x15640b38acb1136 0x246448981a90c1a 0x199c33181171236 0x27aa166ca9d136a) (w 0xb340d486e982c2 0x217c57a829315ee 0x2a74504852511ae 0xc443f8345136a)) (q (w 0x2c0c292891d122a 0x26d456e874d0f12 0x99412c4031953a 0x1d363cd86ce859b) (w 0xb3414747898dce 0x11ac2904a3d8522 0x7b40f782909597 0xadc1a24a3d947a)))))) (q (q (q (q (q (w 0x22a411e888c95cf 0x2c1e215836e9607 0x169a348c6910dd9 0x3b419146ed877e) (w 0x136c26b846b08ba 0x234c44b83bf02ce 0x149c01889b51166 0x6a2584ca9d0a4a)) (q (w 0xab455e4b0f81f6 0x86c2018b11851e 0x58412989d30156 0x99c584830d00ba) (w 0x23bc0f7855f0b4e 0x2a7456e88d3077e 0xc44da85250a4e 0x45451d82529627))) (q (q (w 0x135c235845d0016 0x169c1338b1309b6 0x2c241df830d0abe 0x26d456e88ef11a6) (w 0x2a7429285270062 0x157c2d64b0983de 0x215c46983bf1627 0x1494293803111de)) (q (w 0x2c2654e8add1612 0x7cc58ac56b0abd 0x263e4c78796962f 0x193258cc0a7034d) (w 0x2c244da4b1b89ee 0x2c762d7864e9613 0xd41338b1104a5 0x101c20185ad0b4e)))) (q (q (q (w 0x282446b83bf014e 0x217c45d8031162e 0x101a588c9b51612 0x2c444f54b1f877e) (w 0x2c240b3816102ca 0x10f2588ca9d136a 0x2c862f785f1073a 0x2c8e02c805b0b59)) (q (w 0x244442f88bb1625 0x282446b8031077e 0x94a589cb09136a 0x169c1338b258646) (w 0x136c0768b13162e 0x29c1df80a1140e 0x282454e88d70156 0x2c2442f88bb0062))) (q (q (w 0x1172589cb11136a 0x136c26b846b01ce 0x6a44da8b091176 0x2c465888b13153a) (w 0x2c441df8a0911ad 0xc60188b09136a 0x2c2646b852511a5 0x2c4650489b5077e)) (q (w 0x2c4e2a389730c59 0x2c9e211829b0bd1 0x160c3164b298cbe 0x2cb62e185a89657) (w 0xa3a597c60b0ca9 0x108c2f44b31806a 0x2b242f44b338b06 0x2cd62e186549593))))) (q (q (q (q (w 0x2cde48d852511f1 0xbd4055822f0439 0x1407380ed0352 0x135c282845d068a) (w 0x2c542d6421d89b6 0x26d458884db06b2 0x136c1ac8b149673 0x2c9258ac9b51622)) (q (w 0x2ce458a85a70b96 0x136c503801101da 0x67405080a70156 0x2c564da8b110062) (w 0x59c00a8b3104a5 0x31c26b8a4d15ea 0x17241b784450a0a 0x7bc2b785cb0b86))) (q (q (w 0xe541aa85ad0b4e 0x28d2592c4070806 0x2cc62688a358a0a 0x101c1aa8b171649) (w 0x26d45888031162a 0x2c265048b08962b 0x27aa58aca9d162a 0x2c9601989d30a4a)) (q (w 0x58459284071611 0x2a740d281a702ca 0x2ce658a89b51622 0x58426d80e70345) (w 0x2c4458480a7140e 0x2a7459c8b15136a 0x2c462398620940f 0x20fa58ac5810749)))) (q (q (q (w 0xb7c32c4b39855a 0x180c2d78b2e9677 0x2cf63058658965f 0x1bac59fc76f0ebd) (w 0x99c135828c9683 0xa425a2c65b1687 0x2d2651e8b4780ba 0x1d6a5a5c5af0ca9)) (q (w 0x2d042cf4b4d8f36 0x11b432c4b41862e 0x29345a8c45d169f 0x23bc5a9ca3509a2) (w 0xd544da8a9d0062 0x2c242038403072a 0x14944888b5296ab 0x100c1aa839516aa))) (q (q (w 0x26d454e8031080e 0xd042f94b539612 0x257415f891705ea 0x1bac2bc831b0b02) (w 0x1d7c344868d0e9e 0x198c2ac85a30eb6 0x69c5a983a70cce 0x21fc11e81331226)) (q (w 0x295450389151692 0x26d454e81a902ce 0xfe459280351232 0x2a74526801506e2) (w 0x26d458483c110be 0x13521fccb5306ae 0x2c96526816716a2 0x11725a8c6590061)))))))) (q (q (q (q (q (q (q (w 0xc0c1a24b5588da 0x17442f5820b16af 0x196c488885f0062 0xfe42028b510c36) (w 0x2d6629280311612 0x1a4c3b3895d0bc5 0x21fc11e85a10eb2 0x196c2d785d91686)) (q (w 0x198c32f8b59122e 0x102448a8911074e 0xfe42028b2514aa 0xc45038b090772) (w 0x26d45a983570a4a 0x8143104b25953a 0x26d45a983b90bb2 0x196c50389111612))) (q (q (w 0x2d44592836f0856 0xd5c01883f9080a 0x26d45848b530772 0x10121fcc5251222) (w 0x13345804b258856 0x2a74292885f07f2 0x2d4c1ab8b09136a 0x2d0e2f585d887f3)) (q (w 0xd5c54e81671601 0x215c4da8b0916a6 0x15642d14b0187f2 0x2d662ac894696a3) (w 0x2bfc54e4b5b926a 0x26d45848b5306ae 0x196a57fc3f910ae 0x198c2d08b5d8b5e)))) (q (q (q (w 0x2d0c32d4b5f8eb6 0x2d141468035080a 0x8ec11e887b1692 0x10125a2c8ef11e6) (w 0xd1401a826b1686 0x12ac31582f705ea 0x43c3f68b3711de 0x1a34375831b057e)) (q (w 0x16bc30585a10ebe 0x1a243c3865b0cb2 0x133400a8b4516be 0x2bfc0d4813302c2) (w 0x23cc42b8b0114aa 0xee41e083f911d6 0x2c245a98357074e 0x199c331865f136a))) (q (q (w 0x43e54e8a070062 0x16743bc878b0eb9 0xe9c22385af0c06 0x198c26b84d50cb6) (w 0x2bfe2ac88f087f3 0xe92568c66315a1 0xadc10e804107fe 0xbdc2c088f5068a)) (q (w 0x18ac31389790812 0x1a4c39d87850a8e 0x29542ac823d15a2 0x12cc47b877511e2) (w 0x197c26e8505146a 0x23bc50388f30062 0x540b08a09141e 0x22cc0508857014e))))) (q (q (q (q (w 0x26c3e281bf136a 0x12ac54e810f1612 0x876475811b166e 0x87447b8aff07f1) (w 0x540b08a0711e6 0x43c0508857014e 0x26d40188a9d1166 0x19433d421d9612)) (q (w 0x18242bf822d00ce 0x1d4405c80b71652 0x1a2c34a87670eee 0x1b3c36886930d12) (w 0x108c14d827d0d9a 0x82a116c6670cc6 0x17441a082b705c6 0x8b447a85ed0be6))) (q (q (w 0x1d41b883fd0732 0x182c3e281bf019a 0x28d40708447043a 0x23dc2ac880f11de) (w 0x142407381a311e2 0x8f404d803109ae 0x58426d80ed15de 0x215c0538015136a)) (q (w 0x23ac4598b090142 0x43c5078a0711e6 0x2cda066ca9d1412 0x1a4c39d85470956) (w 0x23d414d827d0d9a 0x33420084090856 0x137451a8aef047a 0x197c26d84d701da)))) (q (q (q (w 0x283c03a80310cce 0x23bc50388f31412 0x215c053801502c2 0x6fc4da88b30142) (w 0x2c2404d87c511d6 0x1d6a066ca9d021e 0x168c13e821d8e9a 0x225a116c6670cc6)) (q (w 0x283c11d823d064a 0x58450388f31412 0x28442b80a7002a 0x26d4459810f1612) (w 0x1d9c59443f9953a 0x1b345ad86930b06 0x199c14d827d045a 0x23cc2ac88f687fb))) (q (q (w 0xd1233dc8f1140e 0x12ac31686cd85ee 0x1a4c2c08785166e 0x168c14987590be6) (w 0xff447a867b045a 0x3341d383fb07f2 0x1d4331865f11e2 0x283c50388f311d6)) (q (w 0x2c2404d87c51412 0x5845788a9d021e 0x22cc05080a7002a 0x2a744da8b0910ae) (w 0x11dc32d40cd821e 0xd5c1ac84da87f3 0x19ee3c9871887fb 0x1c6621185831625)))))) (q (q (q (q (q (w 0x15e23a6c60b0c55 0x1a242f9874f0b02 0xa4c14d875b122e 0xe9c1fd822d0b46) (w 0x198c223848709b6 0x58404d87c900ea 0x8f448c8559136a 0x29c00a877514aa)) (q (w 0x22ec42f8b090142 0x283c5038525122a 0x2a740668531021e 0xd141818aa88e9f) (w 0xa4c14d85af122e 0x1b3c3ae827d0b3e 0x1ddc3bc86890d16 0x1d433386630c12))) (q (q (w 0x156404d87c91222 0x1dd452a823d1232 0x2c2405080a7002a 0x149448a88bb10be) (w 0x14c40878a0f140e 0x1d663a78a9d019a 0xbfc55485d10415 0xa6c17a89170606)) (q (w 0xa0413e820d0526 0x244403a80310cce 0x8f457b809b0f92 0x29c00a877514aa) (w 0x22ec42f8b090142 0x283c5038525122a 0x2a740668531021e 0x1c223acc759057e)))) (q (q (q (w 0xd741da86f70f26 0x16bc30586568e13 0x1d6c3bb859f0c06 0x1d3c3ac86cf0d12) (w 0x246452a8559047a 0x245401886630eea 0x542988a0f140e 0x149445d80a710be)) (q (w 0x3340878b090142 0x3342928913153a 0x3360e781a28063 0x27a2087c60d11cd) (w 0x29923a7c9e702c2 0x27ba3acc90b119e 0x154c2ab877789fa 0x215e216854e8ef3))) (q (q (w 0x217e05380ab1091 0x18b24dac5011435 0x197c59549e78946 0x281e2d8865293df) (w 0x1d442d183ed0afd 0x1b44344868b0eb6 0x156411e82810d9e 0x179a1f6c6670cc6)) (q (w 0x1e2c3a8468b8b62 0x1d6e27f836e8ea3 0x100a504c47106dd 0x26043864a0f8156) (w 0x17c411b85968e1b 0xe5c1b742378bda 0x9e42ba859e9303 0x1d9c367875f0bca))))) (q (q (q (q (w 0x1bac34986890d1a 0x16c418b86e50dce 0x199c331865f0662 0x13f43ad4689847a) (w 0x1a4e251862a8d1b 0x1b9633386631681 0xa42373cb2f0b39 0x10a450846eb849e)) (q (w 0x27de4fb8abc9423 0x100252ac0ab080d 0x14ac4e94a65885a 0x1f8400a4a9d90b6) (w 0x297437b47e18fd2 0x5237bc35d0002 0x10dc1b741f983f2 0x2b4604681a494bb))) (q (q (w 0x2bbe2ab83e10aa5 0x2bc61b28369096a 0x27fc46a852b11a5 0x69407189c895ef) (w 0x23bc29888da95ff 0x2c2608a81a29603 0x14c44e94b1382c2 0x27b40fb4b2990a6)) (q (w 0x15541cd855293db 0x2cde2398654965f 0x2d0646f853111e5 0x21ea5a2c11710a5) (w 0x23825a9c8790a62 0x22625adc8f50a62 0x240a5afc8970a56 0x21f25b0c8f10a56)))) (q (q (q (w 0x1fba5b1c87b0a56 0x241a5b2c7ed0a56 0x14725b3c8f50a56 0x151228dc51b06d2) (w 0x1d143b8451d8846 0x2dae1df840096d3 0x223a5b6c5010cb1 0x288c2464b6f8cb2)) (q (w 0x15025b8c663032a 0xf6c26a4b7392f6 0x40c0ca4b7589b6 0x1e6c3544b778a66) (w 0x19a44c3862a96f3 0x15025bdc60d130f 0x29bc3d349899312 0x49a5bec669098a))) (q (q (w 0x1bda5bfc03d05f6 0xf225c0c3a9075e 0x2e0e26a84d100be 0x176a5c2c2df0c41) (w 0x59c19145db87ca 0x18c42d8859c970f 0x123c51b85449713 0x52419d81949717)) (q (w 0x2e3e0e88346971b 0x1bda5bccb790e5d 0xdba224c4530892 0x17ca5c8c4b1095e) (w 0x10cc52e4b938b02 0xeb409d84c894bb 0x9ac2ed4b958c7a 0x1cca5cbc5f30bda))))))) (q (q (q (q (q (q (w 0x168c262875f0ede 0x2e6616f83208ebf 0x65c4bdc97b0a89 0xcec09c81949737) (w 0x12ac4ba862c973b 0x6bc3ed49758b06 0x138c2644b9f8f66 0xb45424ba18c66)) (q (w 0x15c2014ba3880a 0xbdc3154ba580be 0x131c4ef8540974f 0x180c3a2877c9753) (w 0x2da43a1477d8e6a 0x161420e85e28e87 0x151453583f096d3 0x2eb619188729757))) (q (q (w 0x19ac44485c3111d 0x25c42a04baf8ce2 0x288c0cc47258e4a 0x25ec0ca4971891a) (w 0x289651281949763 0x2a9a5d9c4ab0a81 0x1e9c3344bb5845e 0x2ee62718b6e976f)) (q (w 0x2ee25ddc4e31311 0x1e6c3d34bb989ba 0x19343ccc6690f32 0x2ef6380835c8f4f) (w 0x15e43348a2d0ea5 0x2eea3a9c8890b06 0x77c4f94a2d8c66 0x1e8c4c2853c93e7)))) (q (q (q (w 0x1ca63a287288f47 0xc6c4c2c6910f5d 0x25a42f14bbb8cd2 0x2214444858312f2) (w 0x2f060d18826977f 0x201a5e1c05b0349 0x10242f14bc58662 0x2f2609d8826978f)) (q (w 0x2f2e201802f0801 0xc525e6c4090a9d 0x1d0c29e4bcf8662 0x10b45e54bd18bc6) (w 0x10045e5838297a7 0x2f560e78a8c8707 0x209a4cbc99712f1 0x277c2a14bd78392))) (q (q (w 0xf941f1854e97b3 0x2f760e7882697b7 0x19a25efc1df0969 0x78421f49a19342) (w 0x15e25f0c54f0aa6 0x7743de4be38b06 0x2f9e510848c97cb 0x17ac1a54be98e7e)) (q (w 0x178c582864c97d7 0x2fbe016840497db 0xe0a5f8c1df0fc5 0xdbc5088bf38776) (w 0x2fde0e7855697eb 0xf845fcc1cf0aa5 0x13fc2684bfb97ee 0x5242644bfd877a))))) (q (q (q (q (w 0x123c51b853c97ff 0x1bfe37f835c946f 0x189a130c2610b81 0x89c2c845c192e6) (w 0x19a2113c5790afe 0x29ac2a145918f46 0xaec3de47a387e6 0x29b653685449803)) (q (w 0x1cd2601c1b71801 0x5ac26d47358e8a 0x26164c286688e8b 0x2212602c9971111) (w 0x301444247538ea6 0x2fc62518bf0980b 0x1841e34c07980a 0x1542604c5a90b4e))) (q (q (w 0x1546204841517ca 0x14944cc84fd10fd 0xd725f2c87b16c6 0x17a2380c7010b76) (w 0x11c42ab4c0b8812 0x13f44cc4c0d8aaa 0x30460a88322981f 0xc45a98be517e9)) (q (w 0xfc25f2c8771106 0x289c2454c1386ee 0x2040f087bc982b 0x1cbc3cd86a9032e) (w 0x201c296813b098e 0x1cbe0d5888f0c66 0x4ec60bc081032d 0x20453c81969833)))) (q (q (q (w 0x306e04087bc94f3 0x3076204843b07ea 0x3e258bc35b162d 0x7c416840df81be) (w 0xb462b8861c81f3 0xe1230ec5710c41 0x7bc129438586aa 0x9560f7825484a7)) (q (w 0x95a12cc1ef04b1 0xd5c1e3425783de 0x11761ac845c878f 0x26f222fc35908bd) (w 0x15c430f46218ada 0xf2e1ab83ca8c3f 0xf222ecc56f0bb1 0xd5c4cd43c986ae))) (q (q (w 0x16562b685949337 0x175a2eec56f0bb9 0x15b42cb45d78ade 0x217e050885e8b2f) (w 0x2c424dec35916a9 0x7bc1664b118ae2 0x157e0f9855e859b 0x25e25aac5711709)) (q (w 0xd3c1db49798ce2 0xed61a783b4876f 0x1862120c1e70481 0x7a416346198ad2) (w 0x84e0f28212858f 0x116a2dfc5670b7d 0xd4422c445b86a2 0x8fe0f3823e88b3)))))) (q (q (q (q (q (w 0xdfa10ac1e50429 0xd341be437f869a 0x156e0f5855a86fb 0x2d0a2aec1eb0ab9) (w 0x14bc5c64b438ade 0x1bae04f86ea970b 0x26ca5c6c5231741 0x19c414c49b38cea)) (q (w 0x2636338898c8533 0x1d6257dc1ef15f5 0x1d3c509475990de 0x2bd60508af48e9f) (w 0x2b0228ec6750a39 0x2a344dd4ac18c6a 0x2e2e2928b8a9377 0x2eaa1a7c34f1701))) (q (q (w 0x148c5164b818a4e 0x11261a88448945b 0x2ec251bc525146d 0x19d45e84ba18a52) (w 0x2ea62918ba89757 0x1dd253cc53514f1 0x19cc4ba47758022 0x28ae50f8a2a92eb)) (q (w 0x2e12547ca15151d 0x19d438c4bb18366 0x1a0e34180008e33 0x2342c6850001) (w 0x19fc000467d8cfa 0x634080008cff 0x7da06dc69f01b5 0x1ad40fb46818d66)))) (q (q (q (w 0x1ace35b81f68d3f 0x7da35ac6b903ed 0x1bc419f41f78d76 0x1ade37c835c867f) (w 0xe4a1aec6fd06b9 0x1ebc33443938e0e 0x19a63d586688d73 0x36a33bc7b10ced)) (q (w 0x1e2c1c940db8f36 0x1a663b786988727 0x1a8234ec6f50d39 0x1bd435246a18dea) (w 0x1aee3c986be8d4b 0xcfa35fc7930d8d 0x1e5433e433f8f26 0x1a7e3ca869e8cfb))) (q (q (w 0x19fa35bc7950d6d 0x1e0c359467f8f06 0x1b0e3b286c28d67 0x1ad2000c7650001) (w 0x1d941ae46b58eca 0x1b1e39c871c86bb 0x1bfa341c7390d05 0x1bcc36246f18e72)) (q (w 0x1b8e37986e28d8b 0x52342c6f30d09 0x7f400a41ed83da 0x7ce0f9801483fb) (w 0x520f7c1ef0029 0x7ec00a41f183e2 0x1bce412801483f7 0x5237ac8630029))))) (q (q (q (q (w 0x21a400a46f990d6 0x1bfe40280148dfb 0x52383c86f0029 0x1eec00a471d90ca) (w 0x1e003820a802b 0x82a006c00d0415 0x213c10540118022 0x156e1a9855a8417)) (q (w 0x156a2aec3530ab9 0x158c2ae455b8ac6 0x157e1ad855e8abb 0x7ca39cc46d16a9) (w 0x22fc10541f386b6 0x1d961f18b428417 0x1bd2379c82d0de5 0x232c37c46f59182))) (q (q (w 0x1bf646386fc8df3 0x1c1a37fc80b0dfd 0x230c38e4707919e 0x563e080148e3b) (w 0x28b23b7c3391581 0x125c37847838cde 0xdc4200478b8942 0x1e5660a89788f27)) (q (w 0x1c3a3cdc3ad1825 0x1e6c43c47ab94de 0x17ca3d7c409085a 0x2b9413581ff0b2e) (w 0x2f3a3ddc2370f63 0x1c0f847c18286 0x5245bb4805801a 0x74c0e287e3104e)))) (q (q (q (w 0x13742aa480b8356 0x213e1c689ec904b 0x27b2431cac312f1 0x1b7a432c5890b16) (w 0x2f1432846c78d8e 0x21ae02e825690d3 0x21be1918321040a 0x22fe191805d02dd)) (q (w 0x131a460c16f0645 0x26842f3496592ca 0x132c18885a09343 0x1e5c5378b4d0c9e) (w 0xc4631e897f176e 0x153a516c6830dbd 0x2d0e2aa8ac197be 0xfda5aac3b90705))) (q (q (w 0x173c11b4a2f945e 0x2f3e53b8196978b 0x6925e8ca710995 0x65c4134bdf8266) (w 0x100402d83ca9827 0x9ac5724c15880a 0x19a260fc5ed0be6 0x221c4448b89167e)) (q (w 0x42408386849843 0x13a42244c238332 0x69409984c90996 0x1d4040807b104e) (w 0xfcc3de837906e6 0x1554204843b07e2 0x2eda274c8471102 0x306c1f94c2594de))))))))) (q (q (q (q (q (q (q (q (w 0x155260dc4090876 0x309e288843503ae 0x2122614c05904ad 0x30ae0068011000e) (w 0xd2418583090562 0xfca616c883068e 0x140b84bcf979e 0x20420a8bce82e3)) (q (w 0x30be09d8b76979f 0x77c0ec87e3100e 0x16c44444c318356 0x1aac2518be69867) (w 0x30d65a6859c97cf 0x1f8a4d0c5b11341 0x73c0ef882716ee 0x4cc22384d4986f))) (q (q (w 0x30ee5bb8c39891a 0x40c5bb8b710d61 0x1eb43578194987b 0x31061498348987f) (w 0x1cce399876d0bd2 0xe9c1fd8bdf0991 0x13225efc5a71812 0x21f443b8bdf1792)) (q (w 0x1ccc5f285a7074e 0x1434403846b13ee 0x16c4443854b162e 0x21f431c840917da) (w 0x222426e888b09fa 0x220c1b7850b111e 0x1834444858310ee 0xdbc285888f1116)))) (q (q (q (w 0x1cce44288771106 0x1f8a5e4c1af14f1 0x21ec2518bdf860a 0x115c1a74be5911a) (w 0x259c5f2862a9887 0x19341a5879d05ee 0x21dc60485af0bd6 0x222c446860d0c72)) (q (w 0x2f9643e842d162e 0x11443d787ab0989 0x21e41d6852d0c72 0x2f94443887b085a) (w 0x142c447888b09ba 0x223439988850a96 0x220c1b784fd10fa 0x16bc326473390ee))) (q (q (w 0x22de45b84c697cb 0x31162638a710919 0x18e422884a30206 0x1f8c09d887b188f) (w 0x155c0e781df104e 0x1434403847109ba 0xdbc44584fd10fa 0x223439988771106)) (q (w 0x14bc5ee85569893 0x21f423887331892 0x21dc441836f09fa 0xeb461a870e8e67) (w 0x221c2ac85b10f36 0x18e443b88791812 0x2de4263479b90fa 0x209c3f1813b16ee))))) (q (q (q (q (w 0x30d60d581cf03be 0xcc40a188b71485 0x166c32648b78c72 0x166e51c84c50c06) (w 0x1e143c3872d0f4a 0x312e3068c498c72 0x16c0018a870809 0x17f42634c4d8796)) (q (w 0x311a2fec6510f82 0x40c61f4c4f8276 0xb841198c2a98a3 0x27e41a383490cb2) (w 0x288c0c94c539106 0x212262bc48d18ab 0x27b262cc117022a 0x99c2ee4c5b8b1e))) (q (q (w 0x317e2d385ad18bb 0x17a431682930d99 0x1c9c390876d0f0a 0x73c4138103091a) (w 0x11440ef87e30946 0x3186442887b0b06 0x1144618810317cd 0x77c3f181cf104e)) (q (w 0x3182618c87b17cf 0x1ccc2a785530812 0x3186444888b111a 0x1db432a85af0bc5) (w 0x122c3068727111e 0x318e2c183770f2a 0x319630685b1177d 0x209a633c02d03d9)))) (q (q (q (w 0xfec07d81031392 0x221c39085a7091a 0x1e6c4bc85b10f0a 0x27dc2af8885177e) (w 0x222444186430c1a 0x314c447479b8812 0x114425c879b13ef 0x124c4468733181a)) (q (w 0x318443d84af0fc6 0x222c43b888306de 0x311c2768b6e8f37 0x201c0e788270276) (w 0x21ec3f1879b03b2 0xdbc63084af08e6 0x223439988771106 0x6cc4b8479b9116))) (q (q (w 0x154a629c4a30206 0x2ba43014c618e66 0xbdc5f58c0898d3 0x1e143d7862b110e) (w 0x122c39387210e26 0x21dc2af888506ee 0x10b443c84b91106 0x1ebc30689f68f5f)) (q (w 0x11442498733181a 0x21dc441836f10f6 0x2cd444747af9116 0x1ebc6304beb8c1a) (w 0x313a3d7c79b111a 0x73c403882709da 0x313e0ef87e303b2 0x40c040813b18ad)))))) (q (q (q (q (q (w 0x78440388270f7a 0x128c0d581d9039e 0x21e462bc1df0fc6 0x662630c45110ae) (w 0x318443d4c6b8102 0x1c9a630c88b0e66 0x122c2ce8c6d967e 0x18e41d683770ab2)) (q (w 0x313c5b74c6f88a2 0x21ec239888b0e66 0x21dc441836f18c2 0x1e6e446879b0f5e) (w 0x2efa3d7cc651111 0x2db432d860b0b5e 0x266444387af111e 0x16bc3764b6f8812))) (q (q (w 0x157c3d78bbf110e 0x128c20488830c1a 0x223a376c1df0fc6 0x11b43768bbf96da) (w 0x10fc43d84a316de 0x77c3f181e10a9e 0x220c1b7888b0aa6 0xfc2376c73310ee)) (q (w 0x22141bb89790e1a 0x1c3626883a710f2 0x1c344cc87af110d 0x1ebe20488890c1a) (w 0x27da5b7c093034d 0x124c44585550f5e 0xdbc376846910f6 0x1ebe39988771106)))) (q (q (q (w 0x1c3643c84150e19 0x15644bc8ac71711 0x221c44289f78c1a 0x222c306870d1332) (w 0x13441d38889111a 0x1ebc0f087bd177e 0x124c234847310f6 0x21dc441836f0dda)) (q (w 0x1e6c43e888d0e66 0x1c440818a5e8ddb 0xe9c0b383f1104e 0x135a386c4d109aa) (w 0x30741d3882702ce 0x122c393871307e2 0x128c1bb870d088e 0x77c20487e310f6))) (q (q (w 0x154c2a7887917aa 0x2e23d7c88510ae 0xbdc08e834b0526 0x297c5f5862a94bf) (w 0x45c0dc81a700ea 0x259c4248807091e 0x5840a9869d1442 0xfc454687170e22)) (q (w 0x2e0c3de83770e1a 0x1024216843b10f2 0xe9c44288770aaa 0x1c3626a84d100be) (w 0x29061bb80811481 0x26be2478075135d 0x1d744d38a210326 0x16bc2ac859d0ec2))))) (q (q (q (q (w 0x21e44cc8237110e 0x1ef441381031482 0x6ac0f0854d039e 0x1f8c1d381330e1a) (w 0x11cc43d84d109aa 0x1ebc2498469095e 0xdbc33286ed110a 0x223439988771106)) (q (w 0x1bb63cd887d1116 0x30da386c73317c1 0x221c31b86b9134e 0x6ac26a89990266) (w 0x221c31b87a88f5f 0x2ddc09984d7077e 0x12343958a21134e 0x77c3f18bdd0206))) (q (q (w 0x2fc438687af088e 0x1ccc2a981ab10f6 0x2f2c424470d9116 0x2232267c4cf174a) (w 0x1bb43cd887d0e1a 0x40c52088848e1b 0x73c3f188270946 0x4cc3d7c1ab03be)) (q (w 0x154c42b887909aa 0x1ccc2a7843b0f7a 0x2b1e0408c5294bf 0x77c0e787e3104e) (w 0x297c5f0c44717bb 0x1ef42a9885710f2 0x297e399854f0876 0x1ef460d8a77182d)))) (q (q (q (w 0x297c43d4beb8876 0x1e6c43e888d0e1a 0x1834602470d8dda 0x30fa5f8c62f14bf) (w 0x2efa60dc103035a 0x6cc5bb4bbf97e2 0x30de2498bbe983b 0xfc4627c3771109)) (q (w 0x318620487ad0e2a 0x15540f087af0f79 0x223c317813318c2 0x21dc43c8b83166a) (w 0x1ebe26883a709aa 0x73c4038c1b104d 0x1554443863703b2 0x30dc3d7842d1332))) (q (q (w 0x21ec26a87e30266 0x1c3423484af08e6 0xdbc3cd887d0dda 0x223439988771106) (w 0x73c54146ed9116 0x45c4e4470d8aa6 0x584424885f1506 0x2a0c5a984d5152a)) (q (w 0x1bb4386846916c6 0x1ccc43b888306de 0x1c362288c568ddb 0x201c4138139182d) (w 0x7840ec81cf0f7a 0x1cce35c89a70356 0x27b23cdc4ed116d 0x17a245bc5bd0b76))))))) (q (q (q (q (q (q (w 0xbdc312834b0526 0x189c3b387850c5a 0x58442446258f0a 0x1c141bf4a9582ca) (w 0xefc62f437f8d0a 0x13b40a185fc966b 0x4ec27684c68bfb 0x209c60c87bc9837)) (q (w 0x1c36386887a9833 0x74c3de8ac70fc5 0x13b439741d383ae 0x2bba397c8070c86) (w 0x222c376888d0e1a 0x1312386c87d10f2 0x2e3a3bec6390efa 0xc141a34ac7860a))) (q (q (w 0x30de2af85a695df 0x30cc3264c579106 0x1cd42c087a1172e 0xeb462584c50c4e) (w 0x21ec2288c57110e 0x183432186391106 0xf9426e888d1116 0x1e8637683e107b6)) (q (w 0x21ec2288c631109 0x2224204888d0926 0xb443d085550866 0x1bb41b4888b0c86) (w 0xf8c32d47a18926 0x223c28785551867 0x21f443c86ed0f42 0x16042f647a18e1a)))) (q (q (q (w 0x315e2e282369897 0x196a615c8831855 0xeb45be4c5f89ba 0x3196208859098c3) (w 0x21ec2288c4f0915 0x313e31c87a91442 0x21e2638c5590b39 0x313e43e888b189e)) (q (w 0xdba382c6850e09 0x313a28ac5150a2e 0x1eb228bc87f1572 0x11c459b4c4f8c72) (w 0x31ce51c864c966f 0x163c2f482290c51 0x31de2d8864c98eb 0x12e429b83e70a2d))) (q (q (w 0x16fe3b185be8a2f 0x1ef43b1c2bb0691 0x30aa63cc1ab037e 0x17b263dc30b0612) (w 0x17ba63ec399072a 0x17ca1cec5f1073a 0x173c5c14c7f8576 0x32061f388770b86)) (q (w 0x15f411280190425 0x10342c4839307ea 0x21d444086c306ba 0x40c41340198ea2) (w 0xd1c5c781c30fc6 0x2dec1aec2f7044b 0x201c00c871b08b6 0x320444784f709e6))))) (q (q (q (q (w 0x1eb438a84dd10fa 0x123c0698463088e 0xddc3d48a210916 0xf4c1e783f08727) (w 0x104c60085f4879f 0x74342440d8812 0x1261fa83f10092 0x123c24580d3081a)) (q (w 0x211c43d83771572 0x16042c48bbd10ea 0x196c447860d0c4e 0xf3c00c871b08b6) (w 0x123c23180d30726 0x28844b387150916 0x22041bb87a90f5a 0x137428b888d10ea))) (q (q (w 0x116a00ccab910f6 0xe4e245848f01a6 0x31e43f181ab1859 0x116c024871e879f) (w 0x34e245848f01a6 0xd22206c3dd0791 0x64442445b83aa 0x1b0e2c188848033)) (q (w 0x34a38dc1ab068d 0x25e43a9848b0bf2 0x211c43a888506ee 0x2ae443d8517111a) (w 0x1ea44b38a210822 0x6444487ad0e2a 0x12341ae89868033 0x13c42318467100e)))) (q (q (q (w 0x2ae43d48a210032 0x116200cc88d10f6 0x34e302860301b2 0xd762e283bd0b4d) (w 0x1f8a28bc2bb0695 0x30060dd871b18f6 0x178c2f483d704c1 0xf3c4c442618b06)) (q (w 0x64632888907af 0x89611288068033 0x30b632889cf0a81 0x6263bc60d18ed) (w 0x21c34240199572 0xdcc4d38bbd032e 0x2e845c08747020e 0x13d40d880170a8a))) (q (q (w 0x201c413884909e2 0x4cc0ae816702d2 0x134426a83a7078a 0x211c43a888109ba) (w 0x5ac1e284d6810f 0x31e62fb89789743 0x1cfc39089670916 0xe9c1f94c818e76)) (q (w 0xb2426683229907 0xacc2d38c2b0cb6 0x1ef42e185f10572 0x102420884131112) (w 0x170c32d42b3962e 0x318c30587948573 0x320429e8087088e 0x2ae444682b91112)))))) (q (q (q (q (q (w 0xacc43d888506ee 0x18ec4398637110e 0x64445862f111e 0x170c1d385a6810f) (w 0x3204534888907e2 0x21c26e853d0e76 0x221458b83770566 0x18dc4478873110e)) (q (w 0x2234445862f0c76 0x21e55c887b0032 0xc8a159cbe90a81 0x18e44454be982ba) (w 0x6600c808710fa 0x272a043c6bb0425 0x1172109c39b0742 0x2ff4631c4d701d6))) (q (q (w 0x2ff61b484ff077a 0x21fc43d87af177d 0x2efe1f3888d0032 0x1a1c2dd832f0c9d) (w 0xb043a4874b0f16 0x11fc30186070ab6 0x15441f88c7506ee 0x220424984a30fc6)) (q (w 0x2efc306884710ea 0x259c51c87150eda 0x2edc3d68669149e 0xe9c3d788890f52) (w 0x223443d83e709a2 0xfc600c887f0b32 0x201c19887991485 0x223430684dd0a06)))) (q (q (q (w 0x1ef22a8c01910fe 0x21dc4e681e117ba 0x21fc43d888d1106 0x111c22e80eb0032) (w 0xb442a883f10e93 0x21fc5fe86ed06ce 0xfc6447888b0032 0x1bb4441843318ad)) (q (w 0x1e822a8c01910fe 0x6443f83e703b2 0x7140e988268f5f 0x2efe52e855483a7) (w 0x11440e98b2f0f5d 0x6443f887b10fa 0x18343cd8807111a 0x21ec43e8451111e))) (q (q (w 0xc3c32847af911a 0x29bc51c8607098e 0x13743d48bb7149e 0xfc443e84510f5e) (w 0x223c445860d10f6 0x1ccc5df430f911a 0x21fc441887706d2 0xd9c3a443f18032)) (q (w 0x21dc1f886ed1706 0xfc600c887f07ce 0xda4399c45d09a1 0x273437683d902ae) (w 0x201c0ec8b2f0aaa 0x22242d8864f0662 0x1834441887707e2 0x2edc51c888d1116))))) (q (q (q (q (w 0xfc600c887f110e 0xfc426e850310d1 0x222c306801910fe 0xfc65db8a39111a) (w 0x16c440584e91111 0x1e6c18884dd100e 0x21f422883ad18c2 0x269c537871507e2)) (q (w 0x221c35c8bb70f5a 0x21ec00c887f061e 0x2234447888b0c1a 0xc461d08c1e861f) (w 0x2efa187c30f10e5 0xda444188771582 0x31821f8c6ed0866 0x137427f887d08a2))) (q (q (w 0x1bb42a8888707e2 0x222c43d801910fe 0x124c17b898687e3 0x31aa274c557068e) (w 0x209c3f187bd0206 0x6ac0e781df03c2 0x222c306887b09d2 0x6443f8437111a)) (q (w 0x1ae44d3888f07e2 0x22340e9872e87e3 0x21ec228801910fe 0x10de1bb848a83a7) (w 0x204274c103155d 0x1cbe3f188270aa3 0x134426b816908b9 0xda427f8b4307b2)))) (q (q (q (w 0x2f5c25a43d98dda 0x21f43d0870d03a6 0xf9c376836907b2 0xc3c447801910fe) (w 0x124c5f841d39116 0x2fc21ecc88f0aae 0xf640ef87e30946 0x301c59743d9911e)) (q (w 0x1c36445860d10f6 0x16ec0fb878b1809 0x193440382630666 0x1c3426e85031486) (w 0x22041ec840918ea 0x222443d884710ea 0x2edc51c87a912ce 0x222c30686690eda))) (q (q (w 0x2f9c4464263911e 0x16ee43d801910fe 0x16ec59784dd12c9 0x21f42288607057e) (w 0x6443f81d304c6 0x1ea4527830f10f6 0x18341f88bb714de 0x74e446888f1116)) (q (w 0x78441385510f79 0x77c3974263839e 0x9242ee430f839e 0xc921f8c5ad0b4e) (w 0x18bc44545518492 0x135a0e9c88f03a6 0x30cc376470d874e 0xd3a397cb2f0aaa)))))))) (q (q (q (q (q (q (q (w 0x1234248849706f2 0x4fc41381a301f6 0x131c26281330276 0x1ea45db8a2114de) (w 0x2234423888108a2 0x21f443d8639070e 0x27d42898501100e 0x220c43b872f09ba)) (q (w 0x222c00c887f03a6 0x209c60b87bc827f 0x4cc35781cf03c2 0x221c26b86370f5a) (w 0x74c32d85c907ba 0x6ac445801910fe 0x173c32d472f827e 0x73c0f08c188e93))) (q (q (w 0x313c35781d9100e 0x21fc376872f10fa 0x4fc0d5888b0032 0x1ef40d5830e8e5f) (w 0x18742d28b98861f 0x2f742238b6d09a2 0x18dc43988870f17 0x10e43de830f0c76)) (q (w 0x4fc446888b0a9e 0x6443f81d30cb6 0x135a187c72f06ce 0x2c07587a18792) (w 0x21fa3d7cb8308ba 0x98e0d5801904c6 0x21cc0f0878b0f79 0x1f8c3d782630c76)))) (q (q (q (w 0x21dc32d830f0962 0x6443f81d307ce 0xd9409f888d1116 0x98e43d872f06ce) (w 0x21ec1318be710f9 0x2234445801910fe 0x18ec4bf4263827e 0x12c658b8c08861f)) (q (w 0x16ec43e472f8b86 0x74c09f82630a02 0x66445801910fe 0x169c2d683e518b9) (w 0x74e34787ac827f 0xe9c30186490b39 0x54c26a84d7088e 0x194a131c4f7100e))) (q (q (w 0xcc42a185bb939e 0xe9c373468f89ee 0x1b9e26a84d7088e 0x169a3c5c9f91801) (w 0xf844a945c58b8a 0x318c268480b88e2 0x2e408f819890d3 0x25962e5865a92a7)) (q (w 0x1afe34086bf047d 0x273e3d48a4f0c05 0x1bb2560c1cf0aa9 0x317a5a1c36706d2) (w 0x2f5e31c859d0b5e 0x1322226c44d1885 0x17ca4efc54113be 0x114421b4bfd8812))))) (q (q (q (q (w 0x300620485f0886f 0x1342603c5af0cad 0x2eaa604c3e507ba 0x27542a24c198b5e) (w 0x310e1f0836e9867 0x195a62bc06d0191 0xe9c3c94c5d8ba2 0x17f619885fc8f27)) (q (w 0x1cb424587930989 0xda443447938e42 0x21a2630cb35027e 0x2f02631c99908d2) (w 0x131c07d818f0266 0x6ac3948735091a 0x54c04d81a4831f 0x6fc41388070f7a))) (q (q (w 0x2f060d581b50376 0xe0a384c04f0e11 0x2622635c401072e 0x304a0c7c7ad031e) (w 0x21a2640c07510be 0x11440c74c858772 0x2a54609418f8c72 0x122c22384db0266)) (q (w 0x100c5e5837100ea 0x99c1294a958802 0x25c04888489827 0x31ce2d78c728123) (w 0x1862643cb170b4d 0x1866301860905b2 0x2662644c5cb0cad 0x3212645c47708da)))) (q (q (q (w 0x6f42a14c8d86d2 0x3941914c8f8846 0x65c09b8c229923 0x31861df8c609927) (w 0x217a64ac7430bcd 0x172432d410b8216 0x16420145c986de 0x171264bc3c30b5a)) (q (w 0x3ac26743bb8776 0xefc4cc84d7099f 0x122c64089ac8b8b 0x135c223813301d6) (w 0x290a4d6c3bf1332 0x25cc2a04c998c1a 0x179412e859e9937 0x1bc411181f70b6a))) (q (q (w 0x183c308862d0af6 0x30142c1841d082e 0x211c43a88811112 0x25fc3c287670ab2) (w 0x2edc5a687a90ea2 0x1c0a12ec637110a 0xd9c28c46b78d6e 0x30165f2888e8e07)) (q (w 0x30aa64ec1db068d 0x327418583091912 0x136c0ab8806993f 0x122c41384470362) (w 0x1ef404883710136 0x102421184030802 0x1ca443e853d077e 0x1eb40c789890e76)))))) (q (q (q (q (q (w 0x63e00c887912fe 0x6f440385090cb1 0x1e4a64fcc9f0f7a 0x63c444479388a2) (w 0x21fc55c887b1116 0x272c60285ec831f 0x14f431384090b02 0x25fc39d87850f2e)) (q (w 0x32862e18656980b 0x3014305860d111e 0x2ae4445888d031e 0x31ec64e418f90fe) (w 0x1cec12e853c980b 0x63c1eb888712fe 0x21fc55c888d1116 0x160c60c85a6831f))) (q (q (w 0x2a542048885162e 0x21fc55c887b111a 0x221c31c887d077e 0x21e4445818f0c6e) (w 0x1d1c4d388890032 0xd1a12ec73b0e42 0x1f8c64f860b174e 0x259c12e81ab1782)) (q (w 0x223400c88790e7e 0x18bc447887f1572 0x18dc443863910fa 0x187212ec88b031e) (w 0x327c2828c9d05c2 0x108c3f185c50f7a 0x150429e8bc10812 0x6443c888904ba)))) (q (q (q (w 0x18bc447887f1572 0x18dc443863910fa 0x30da12ec88b031e 0x221c1df825d0b86) (w 0x18e431b888f10fa 0x220c445818f0c5e 0xd1a0c7c01910f2 0x130c0ca425d83aa)) (q (w 0xf6c5044195891a 0x21e043868087af 0x2c1a261c3dd0bd9 0xadc6154a09884e) (w 0x2e9e1b28bf2960f 0xdba06ac0d50cf1 0x2cde2e18213166e 0x2fce203805f0349))) (q (q (w 0x100c3d8c3dd0f61 0x130c60f4c19846e 0x1ec63d882368987 0xb1a61bc5af0b4d) (w 0x5245d64c7b8dba 0xbdc3a64bad8266 0x178c3a185448e9b 0x167c5b48708993f)) (q (w 0x19a46108b4d0eda 0x21d44408559176e 0x22242d8862f0032 0x12742a24709910e) (w 0x15e42c08c1e96d3 0x101420183710772 0x328e58b8c609843 0x329665187091109))))) (q (q (q (q (w 0x13cc277801910f2 0x21fc0c784e310fa 0x26b2653c88f1116 0x1d1c39d89a70e42) (w 0x1714204887f0a8a 0x6443c818f09ba 0x21f443d8ab9135b 0x32a643f818f09c6)) (q (w 0x15e433c838f148d 0x65c0848489008e 0x111c26a8133187e 0x1924302860301b2) (w 0x2a541d385a30b3a 0x2ba43a885450812 0x1cec3578729169a 0x25fc3d68bb70f52))) (q (q (w 0x21d444088850ab2 0x13cc27784dd108e 0x21fc0c784e310fa 0x221c00c88790c5e) (w 0x222c4478ca910f6 0x30fc02280d4808f 0x12141bd8609155e 0x2ba43a8822708fe)) (q (w 0x22142ac8bb70f52 0x126c52386f10eae 0x221c43d8047093a 0x220465385df1952) (w 0x13cc277884710ea 0x222c317887f031e 0x2ba41314047911e 0x18bc2ac8bb7169a)))) (q (q (q (w 0x54c26b83bf110e 0x21f426e84f7100e 0x21e443f818f09c6 0x209c44280d58032) (w 0x11e447888b008e 0x26dc43982cf1759 0x1d404d8827032e 0xe3e2e18c5e84c7)) (q (w 0x1634244c5c10a89 0x98c04845c1883a 0x896272822484c7 0x1ef41b882630809) (w 0x151428e848b0812 0x1eb439d86af0e52 0x21e41c7888912fe 0x63c31c80470032))) (q (q (w 0x222c43d845110fe 0xecc342426390fa 0xdd40688bbd17ae 0x12342458609004a) (w 0x2edc3948b4d15d2 0x221c44285590f5a 0x211c43a888104c6 0x63c26f84e1008e)) (q (w 0x21ec228863910fe 0x21fc55c887d1116 0x65c0b08826804b 0x98e03a81331902) (w 0x16042f085ed1111 0x10142d783710af2 0x1514131859d0812 0x1cec3578b4d0ea2))))))) (q (q (q (q (q (w 0x25fc3d68bb70f52 0xe9c44386370ab2 0x21fc26884d51332 0x6443c818f09ba) (w 0x98e4458885004a 0x15143738409099d 0x2edc39d8b4d15d2 0x221c31b855912fe)) (q (w 0x944d6887a871f 0x137443f8263071e 0x21e40128047031e 0x9644588850032) (w 0x94023cab910fd 0x98e1b485d8804b 0xee44fd84cf09a1 0x14743a185e8871f))) (q (q (w 0x42c0d144cf8846 0x6dc413815315f2 0x42e5e087e30356 0x2442ce81570e19) (w 0x2d342f88c210b5e 0x1ea45db8c030ea2 0x1c2406a8559104e 0x13742e28887110a)) (q (w 0x222c31784f309de 0x13dc403810b0f7a 0x63c44784e310fa 0x6443c887f004a) (w 0x2442188ca48123 0x6443c810b0f7a 0x21f427984ef004a 0x223c27b880709c6)))) (q (q (q (w 0x246445887f031e 0x123206ac10b0f79 0x27e4602410b88a2 0x1386228848a89bf) (w 0x192644685830bd1 0x25fc3b383490526 0x6ac4458639110a 0x63c43e80250a76)) (q (w 0x941e7888910fe 0x6ac26f43cf90fe 0x14ee0d5878a89bf 0x21e45e084df0fc5) (w 0x9404883cf0032 0x35443f818f09ba 0x21e41e7853b100e 0x63c26e887f0032))) (q (q (w 0x222a012c091004a 0x1aa453784c508a2 0x40c44786330332 0x222a048c87b104e) (w 0xe844468c7f17e2 0x155c61384930dda 0x6443c8b431422 0x75c44788771106)) (q (w 0x11444b840d5804a 0x7642aa418f8206 0x945a18a1103af 0x21dc441801910f2) (w 0x137e0a68b08879f 0x1374048853b90be 0x140c5c887e310fa 0x10041d3840500ea))))) (q (q (q (w 0x14443768557072e 0x945a18a11079e 0x21dc441801910f2 0x6cc29d88268123) (w 0xe5c3f184050122 0x2d0c50885571722 0x21dc441801910f2 0x144437680d50f7a)) (q (w 0x1242048c025079e 0x24206ac4c514e2 0xe0a048c02503b2 0x155428f836507b6) (w 0x21e40128b431422 0x24443b88830032 0x21ec2288c34879f 0x9443e84ed079e))) (w 0x223c3178091100e 0x123 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,6420043450085575999534),(18,8264925041732094509102),(24,1835103),(35,123156979982382),(36,67963555842068352477073370509482319890),(67,247603725590029680316829155334),(72,623987672677044117470634819630),(102,123705729695894),(105,7505328437694192634765444486185044),(106,2474686732181540993629384373485590),(109,126033542186047456325828627),(111,116560246309013),(124,102266662445202),(133,103367400751576146292432918),(135,9298086821201158496334),(159,9298240006267967611082),(173,707150362641645626),(184,8043618171440365387911),(199,19109559211242595657995519003260559374),(202,465553800343662270243203302743298074206230),(233,316949525873647335811534274592),(235,123709823778973),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(251,14905419600110310195234),(252,873791246241448070),(253,873793445264703622),(254,873797843311214726),(261,107214464712872),(265,1139543212648243401),(266,1324114368224616454),(270,2973999),(274,455614526309260412630593814551),(275,7302553858654636807934968194465862),(278,264948790594866604011866636302),(283,1085497267870892232),(287,10994520702001000833034),(288,10994736881380184383498),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(302,12349317265),(304,33615965075103633936962293803352315611877976113218),(305,1080994218402029740),(332,13577348635934796931113),(345,2596388618048186536256528225402902),(348,139104396075228),(355,1378133375302656018),(358,1053944579265749130),(360,16913440980),(366,594258976149584119129943883806),(391,15237587128864620396603),(392,76171219020326789786992841),(415,1751934893556088862),(423,2028466290842674116885172300431366),(430,1085496717980950733),(446,12027664488512367419398),(447,2068998919981883390543564107759622),(449,936862535504167106),(450,13826056326),(455,626464158879091990524054585390),(457,6937420966373282454330931436748870),(462,132506990485680),(474,12175256455500821782538),(475,12175328519691929477130),(477,1085496717980852429),(483,981897982156300426),(484,1053955576194228362),(485,1053962173263995018),(491,8412710712439840768194),(492,2810220603475859170248567577014617922119122990),(502,2332742054721694262400277683683342),(504,76171182131347189529133243),(508,139104664518869),(510,14698438810),(518,1067481768373346442),(539,846785747288966696202599587919),(548,2028466291749516060052333485178886),(550,2332724719933924086383570313297926),(556,12470404365078758055954),(557,11812446353),(558,14228807826),(559,14631461010),(580,2596448045819607004784198213566496),(600,8707921668563933954242),(609,9298244509318241714379),(615,2596428235151942711924780267995153),(623,87971601817747),(624,103367400751576146292432966),(628,2596450515049966220705705782091790),(650,9335079443521531822237),(651,132503500488849),(653,1135030266232520860),(654,106389641527148872540094481),(680,129205167038618),(685,194620672491619),(686,194621209395299),(687,1868003),(712,316949525873647335812071292990),(714,16108036264),(715,15638003880),(717,38094512531770451473079405036961921423717448769618),(733,106692426510490925192151100),(735,14610325769466728251436),(736,2596448045819939046177524985438240),(738,71032509456154577713086510),(740,76473229087281614337671362),(747,1135039063399416012),(748,1080994218401956012),(749,9298226494919463903404),(750,1135039063399170220),(766,4237612590691432268234321509566406882228658205),(780,7545972485668694533214476157222994),(782,16443408564),(783,16913440948),(784,15637995688),(786,1020110954126849412237810663504),(804,911176461910068564952611160110),(820,1909596618937319486),(827,14905550244087023403104),(828,14351864145614343323654),(829,3187027),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,20771479611374824904953459660200058906),(837,111225898334040836727767088),(838,8412728729038447247554),(839,21270183535849124587118021083050278941),(840,3547451),(841,113643749955257344492765209),(844,3481873),(845,3514641),(846,3547409),(847,14499591230488700059682),(848,3547417),(850,3547421),(851,3023135),(855,3514655),(856,1292603469987561534),(857,14647165183078376472610),(858,14794739135668052885538),(859,12064621030353373036610),(860,1945625415956283454),(861,3186983),(862,990912328437547147),(863,2028384577127457100133599765872650),(865,783692863200108590),(866,3350823),(867,2777395),(870,1441849),(873,3481903),(875,3547439),(877,3186995),(881,3350841),(882,267427390867306544109615136794),(883,61484137663793039905343294851823525986),(884,67707926288481080732336224),(885,1058442130840871051),(886,8301953677456122576942),(888,14942313105852063088706),(889,711649014735487006),(890,80273610948710),(891,2028448957264014187361744988487686),(892,80273610948722),(893,1058448728514674830),(894,1080944184179867760),(895,702641815480746012),(896,1010196855158188369478356107330),(897,8265136760399987286172),(898,12064467880474358923270),(899,80273610948728),(905,3481935),(906,3514703),(908,2454451367624149555046293497446417),(909,1507361),(910,1053922586415644778),(912,3383639),(914,103670111835338168452448288),(916,3514711),(918,3383643),(919,76473450479734596329636034),(921,990912328773484690),(922,3514715),(924,16443400371),(929,3023201),(930,986403780672577675),(932,139104395952333),(934,13873055027051705081944),(935,9297857146967152361567),(936,3449191),(937,39880369329768038336877045477076877358),(940,5866762749257175728218),(941,68917073748282960657318082),(943,2474718920436061845925864246165546),(945,16174547089),(946,1067481768574460076),(950,3481969),(951,94905289007684416478355482),(954,7637825847658472956047),(955,68917073748282960456048834),(956,68917073739274111799541920),(958,287236849347507371761057022026),(961,4612122917624927993888),(964,2580783),(969,68625614536137894230927426415118450775),(970,2454458798286921186300601679102022),(972,1715941834960388158),(973,2596457949340327102683570464317469),(976,70730278001249820706291850),(977,2596388618048186500223332623056910),(978,3383667),(979,316950433490448338457727828030),(980,1891582220427837502),(981,2842959),(982,1927611017446801470),(983,70730278001253119375802562),(984,76171219020332837100937416),(989,76171219020332837100945608),(992,777464128104497185438401183773),(1008,684627416971264024),(1026,68915929865480813025755282),(1029,1026942225639678146),(1042,123709018079325),(1060,783706608773414958),(1062,837749804301860922),(1063,16617155289764583561958767352223170594),(1065,927821796849270862),(1067,1085491220020134095),(1069,981864992377716826),(1073,14056963983500848717912),(1074,20106703344301110340738612848971055138),(1076,120960977633482),(1077,1053937981860438171),(1079,1053945129290055854),(1080,1135006073687965820),(1115,20771479616325677961960456857401491490),(1119,65893357053015609914392722),(1120,65893357053008462954512522),(1190,8264925050529462878257),(1191,196819561537603),(1192,196819561537571),(1193,3189376806225323373304488776745499767196491790),(1194,113813011112078),(1195,91276186993368266130579473),(1196,3383655),(1197,3383583),(1198,123152886472800),(1199,123155503693913),(1200,1080987066072694873),(1201,6420237140058287759494),(1202,139103993299117),(1203,3449209),(1204,3088753),(1205,2596448045819939077707670179414064),(1206,3383599),(1207,13909124281145332416526),(1209,3088737),(1210,2454451367624149564049094705676313),(1211,2596448045819348736853068325781536),(1212,13872496542763753201752),(1213,86745150360733359738060832),(1214,106691171848117653227094030),(1215,1860057023036244030),(1216,8412692695292619317442),(1217,14056995511447220584504),(1218,1418704259553935422),(1219,316949526759190131641443401784),(1220,316949525873647335812071145504),(1221,316949525873647333612511019040),(1222,36574286196931022469922886),(1223,3121467),(1224,1080943082252017745),(1225,3481959),(1226,1914086473058533414),(1227,2596450523211285643983345752408126),(1228,1058466873409683663),(1229,1026940026280878283),(1230,68916778559838786648817806),(1231,13614246624932997447722),(1232,2596457951153642103677663677235248),(1233,316949526463988183266025259056),(1234,124524082223690521447628832),(1235,3547423),(1236,8855419025868775497821),(1237,2482463),(1239,846813858651195502013163159567),(1240,15839617219),(1241,106389641527148872540037137),(1242,68010231800578658364448798),(1243,708130115585585138057680773134),(1244,91277847263391892245962766),(1245,747772005199160331514836926478),(1246,16443400338),(1247,8265123215508995563547),(1248,316949224232551299505336025136),(1249,309521583996834513706558095408),(1250,91579599102934788543299598),(1251,139104596893867),(1252,123705729663118),(1253,1139543212648366288),(1254,68917073743779359821660314),(1255,316949526574718189504146587710),(1256,1085491219751624864),(1257,80273610948694),(1258,3514721),(1259,132503500562592),(1260,1085491219751575712),(1261,2744623),(1262,14631026783),(1263,21270122626719080242988137157304254490),(1264,1135026965348048954),(1265,3416379),(1266,2580767),(1267,113643749955250747422998553),(1268,1134987379708313724),(1269,1008886590141939808),(1270,2028448957264014187371642338213922),(1271,113643491664804369251631160),(1272,76472970819351584162988192),(1273,9335079445721024839833),(1274,9335079445721964413122),(1275,309521584070648513799190675530),(1276,139102986281120),(1277,1139531116141191322),(1278,8043496567099238236206),(1279,14630510671),(1280,9335065899184390135899),(1281,65892323891216899329704014),(1282,67705712620638843091812430),(1283,940873120095352196768440483900),(1284,8892357580805304344770),(1285,3039591),(1286,8264857495984155508782),(1287,936862535503962271),(1288,8412728724089973891266),(1289,138549069316191),(1290,13825720415),(1291,878304192523108507),(1292,15369715807),(1293,1134993975368638494),(1294,14765744323),(1295,16980418780),(1296,3449175),(1297,2810143),(1298,1906764406486890646808698917437462),(1299,3088727),(1300,2596448045819238029366477877346326),(1301,76472675612895760893886644),(1302,11326598117525976858630),(1303,12654889816365401161742),(1304,232759326963776813753937608718),(1305,11745468576),(1306,9335079443522806939842),(1307,316941969902780279295553617942),(1308,3416445),(1309,932341340804694166),(1310,8633913992245169733770),(1311,1135006074023149614),(1312,17115717210137279086189609387886297105),(1313,114852675792886374056296508),(1314,98967590600790),(1315,14315123807345938333762),(1316,2072805),(1317,96218677174414),(1318,990912325216264334),(1319,3449203),(1320,102816686686381),(1321,986391133402873998),(1322,932356186829086879),(1323,67706745750898610778406958),(1324,842260551895662682),(1325,1058448728581857446),(1326,8892357587952331268290),(1327,326699985549467197999012568549699166388270),(1328,16174743727),(1329,115154907121676045832028192),(1330,1085491219147604166),(1331,1139534415481421978),(1332,3383631),(1333,2892111),(1334,2596388618048038926270742678208526),(1335,3416411),(1336,2842967),(1337,103669890460897385476931610),(1338,1134993976173994014),(1339,2744607),(1340,198094285153421644000561152017),(1341,15033442429),(1342,123155906568222),(1343,16107962497),(1344,16174653600),(1345,95668115595310),(1346,62871780463815627174445190),(1347,13423403142),(1348,15369224287),(1349,1906764406486890646808698917404686),(1350,102266259619903),(1351,510079052002438734538831216654),(1352,15101001881),(1353,1843353),(1355,13087522911),(1356,8892344067255361183910),(1357,13208413754460270542886),(1358,981864992377716831),(1359,10604183647),(1360,1053929181136314398),(1361,8634085096041432768608),(1362,15033442406),(1363,95668787273862),(1364,1085497267870630056),(1365,11745435790),(1366,837756402579324955),(1367,316949525762822723192563613710),(1368,12550840490),(1369,132505715417264),(1370,8855446076609705607312),(1371,15680308985534809243696),(1373,9298167939323382202461),(1374,1135039063399211180),(1375,1080987070167130256),(1376,123709823778975),(1377,3121529),(1378,3383659),(1379,1286297),(1380,316949224232533276310196650032),(1381,9298167940976341516444),(1382,13392912720395093475376),(1383,120406858686539),(1384,720663361889640587),(1385,2596450520793138829827860309868586),(1386,2028404384168011861222355525255174),(1387,13614246624932997644330),(1388,14056968482702026883146),(1389,3039601),(1390,1135030266098114719),(1391,113643749955256794804297784),(1392,15200693644016407478328),(1393,2596450520793138829814664559722538),(1394,1135037413930401964),(1395,16174743721),(1396,3416435),(1397,3088755),(1398,13909394534510933852210),(1399,1310873),(1400,123708816752792),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1405,1053943479552794762),(1406,15237560103419438186538),(1407,1013397887760097422),(1408,15369617503),(1409,837765196256469035),(1410,3121521),(1411,8892141388779387977774),(1412,87971601793171),(1413,936862532081139847),(1414,101165741334679),(1415,87421510336535),(1416,16443449524),(1417,120407261962387),(1418,7969930299079226622057),(1419,227),(1420,932333094467453063),(1421,940873120095352198417775075357),(1422,114856697196610189892943932),(1423,1058466322848465038),(1424,72846488503903778604712080),(1425,129207784038539),(1426,1085481323140268174),(1427,111225898279992692725637137),(1428,927821796849270879),(1429,113643749955255696299327544),(1430,1139543212648317098),(1431,123709823721632),(1432,76472970792326687528386754),(1433,911162559004888579686309167121),(1434,76171182131347190535807180),(1435,76473450479740094625972418),(1436,797233351916126238),(1437,139102986346675),(1438,16980344949),(1439,3481963),(1440,128656685744223),(1441,1013427025824710702),(1442,7600774713732014096462),(1443,788221204657979531),(1444,8633913992245169840270),(1445,139104597278829),(1446,3416427),(1447,139102986608851),(1448,109412288198650713374015530),(1449,113261375381550),(1450,8080610766820489101506),(1451,1441961),(1452,65977879158883),(1453,131955220676703),(1454,16980344941),(1455,119859250454586),(1456,14630568031),(1457,119858445148206),(1458,119856968753176),(1459,131956025983071),(1460,871548477747684348347026112544),(1461,1058466322915647686),(1462,139104597319899),(1463,720663361621205127),(1464,2494954284993231810960938233970710),(1465,86745150360733360006561824),(1466,120410617782426),(1467,86441406115155582617075737),(1468,2842911),(1469,2596457951153937287611640585895992),(1470,316949525762957863620400726078),(1471,693282995252667918627511648273),(1472,316941969755170293510409076768),(1473,70730278001252019864174786),(1474,10551947470165694996502),(1475,120409074057375),(1476,13356005721448725102666),(1477,316941969755201819257287737366),(1478,12765709902292852490266),(1479,12349317273),(1480,8412728726838417309849),(1481,132505111232617),(1482,856686849419560108616812060701),(1483,76171219020335037466517712),(1484,134702725243050),(1485,21269615559049534883933341935431008270),(1486,86441664356061815668711446),(1487,5756068777307792465944),(1488,1058466873409495179),(1489,62871780463815627778539664),(1490,114363102093451),(1491,1058460275534569666),(1492,2596450515956845183492593700569114),(1493,279807093712985205293582057552),(1495,8744815132516929183790),(1496,86441553675596823252877329),(1497,871548477747684348347361263641),(1498,97318457368710),(1499,1873567821918355518),(1500,9002794787637979471918),(1501,316949525762822738037245820954),(1502,15052993570294320398402),(1503,72846193360509895997669536),(1505,914318695958003851),(1506,9335137994165515296968),(1507,13577744960948678787176),(1508,198094285153421643450671120401),(1509,114363102478471),(1510,123709823844433),(1511,2292145041819039744150326808363025),(1512,103669890460896835117072410),(1513,1085491219147604103),(1514,1013412182418006079),(1516,104879037654952797627088928),(1517,130307229155533),(1518,306283044203520495127665668525400915296273),(1519,101716502888472),(1520,306289192146771368574699953900137908387857),(1521,13208413754460270772294),(1522,114856697196610189892943964),(1523,37388066919375061215183656793949061166),(1524,120409074057373),(1525,2687546085282779695080740060252794408470306842),(1526,2596457951153752811171401891020880),(1527,936862535235461255),(1529,7637843847213575422091),(1530,71032804631083553853604034),(1531,123709555343519),(1532,123709823844511),(1533,123709555318943),(1534,132506721845329),(1535,856691382891383663475881893919),(1536,132506990280785),(1539,16980541549),(1540,130306826453197),(1541,13577744960948678754352),(1542,123709354016928),(1543,8670983144970466771151),(1544,102816283877533),(1545,1067455377946534026),(1546,8634058125577939419334),(1547,708130115142863265445177409553),(1548,623994626214566601531147747470),(1549,856692290618775049775289196573),(1550,86441406115155032525709329),(1551,9298244509318241714380),(1553,556749474090266561228193417926154848944138),(1554,1562819447629791294),(1556,1053937981860438159),(1557,810743601982406702),(1558,21270183535851542438757256940415844384),(1559,708129208743646459652649230361),(1560,4563973012619026027244098729525294),(1561,129662016957052695440130080),(1563,129207784521837),(1564,846817485871376203669716557846),(1565,3813816748534706075352523109547033485602136086),(1566,21269554696965141299829579432432189465),(1567,316949525762822723192563646486),(1568,1310769),(1569,8412710709691464351938),(1570,2474686732181540998135733316435990),(1571,2454456316664039130489589294383129),(1572,62642465759313500837753139731270164562),(1573,132506990542953),(1574,70730204164734479723225288),(1575,15790989451075907182654),(1576,2596450515049966220705705782099993),(1577,2454404321066399894675792362348558),(1578,103668857163972541377855502),(1579,53199119357155448965939336),(1580,783713756471443502),(1581,164715443065075300034506988143020549177378),(1582,139104597450925),(1584,9298240006267967594703),(1585,8670960626972598329546),(1586,2596450520792732942904845803315262),(1587,873790146729861258),(1588,15385134060407697981522),(1589,977395482241876162),(1590,2974039),(1591,2332744531810993868252225357930575),(1592,109412288198651263398502474),(1593,126039261028045509758976092),(1594,931042135440921994812029796393),(1595,7707632599821125231960260919255132),(1596,930968088476189158495442632787),(1597,1801471740275482642),(1598,132506990485703),(1601,12323339323644752551950),(1602,990912328773525709),(1603,15839617226),(1604,139104597401773),(1605,1103511116020621519),(1606,120960977592525),(1607,871548477452536443168008413201),(1608,102814673199251),(1609,556749474090266561228193417926154849067022),(1610,13023977838920902246448),(1611,1058470171206344843),(1612,114852675792889122835365948),(1613,113945981302062516437450784),(1614,12349284497),(1615,2596428236361126799470541478166560),(1616,139104597450987),(1617,1135039063265075407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1303849,get4 s1303849 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1303849 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0c50883d91119 0x220c00c8879004a 0x22321e7c87b10ee 0x223c249862f14be) (w 0xe5c5b58c1e87b3 0x2d0c50886ed0742 0x134a29dc8771106 0x2b40058ba508ba)) (q (w 0x100c25a81c903ba 0x13fc1dc85551796 0x28441ec853b06ca 0x6443c80251686) (w 0x77604888771106 0x16b406081cf12c5 0x100c1cc8b170be6 0x28441df8bcb0802))) (q (q (w 0xf6643b88831686 0x15e4301847f0c4d 0x1ea43a88a4f12ce 0x2e5c44285810ab2) (w 0x223430683d9110e 0x13fc37683cf10f6 0x2440ee85570a9e 0x21e40128b431422)) (q (w 0x18bc43b88830032 0x40c0cc4091911e 0x7760d581cf104e 0x1722048c0911115) (w 0x2f9c2aa43cf93ea 0x2d0c508887b111a 0x220c00c8879004a 0x13745be43d990ee)))) (q (q (q (w 0x100422883a707b2 0x28441e7839710f6 0x220c00c88791686 0x18e4012809110ee) (w 0x15643a943cf9116 0x28442028371110a 0x6443c80251686 0xf6631c88771106)) (q (w 0x284404889f51581 0x21e443b88831686 0xf6223fc0250032 0x209c09d819700ea) (w 0x6ac0ec880708fe 0x2d0c50889f50aaa 0x21dc441801910f2 0x1ae44d380250122))) (q (q (w 0x30521ecc639111a 0xf641b2847f872e 0x2d0c50883cf110e 0x220c00c8879004a) (w 0xf3e445887d10ee 0x220c37689f50e91 0xf66012809110ee 0xd941cb82131829)) (q (w 0x28441e783d90a77 0x6443c80251686 0xf3e04888771106 0x155c43e8c311119) (w 0x2d0c50883cf1116 0x6443c88771106 0x13a441343cf804a 0x171444386370356))))) (q (q (q (q (w 0x2e443f1887b1116 0x1bb41cb840500ea 0x14042aa854f071e 0x2d0c5088091079e) (w 0x6443c88771106 0x14042aa81cf004a 0x2d0c5088091079e 0x21e401288771106)) (q (w 0x19cc44640198032 0x2232048c87f004b 0xf6644783cf8cd6 0x19c444645c98032) (w 0x1552384c0191112 0xe844fa888b1862 0x1c36446888310ee 0x1d4e2aa8be71115))) (q (q (w 0x15243c5c2ff068d 0xadc615887b0ea6 0x1c342f685f30ba2 0x1cbc443470d911a) (w 0x305c3548a6f172a 0x209c40387bd0276 0x7640f084dd0a1e 0x155c2a781ab039e)) (q (w 0x21e443e88770e1a 0x1c242e480190122 0x142c23986588e1b 0x1d4e441887714ba) (w 0xeb44438baf0961 0x209c403813b17d6 0x6ac44681cf03b2 0x10cc28587530aa6)))) (q (q (q (w 0x1724384870d14ba 0x21e443e888310ee 0x1c8a048c0190122 0xac458344b198d2) (w 0x1c3634883168e13 0x222a3a9c0250031 0x155442fc87d1862 0x2443388889085a)) (q (w 0x1d4c43f8019111a 0x2224216853b13ea 0x220c43b888d0ce2 0x1d4c43f80910032) (w 0x217c4f849638b92 0x21dc2e4888312c6 0x244446875310fe 0x17262348b828123))) (q (q (w 0x217e2e785c306de 0x196a4b1c0ed08b9 0x1404441887710be 0x2e0c5f0887a90bf) (w 0x1ef442f83650426 0x2234338888903c2 0x223c28088770aaa 0x21e43a9887f079e)) (q (w 0x2222109c0910032 0xe6c446885f0ce2 0x21fc1e7888f0426 0x84e04880190ea6) (w 0xe3c1b7847316d9 0x220c43b8501085a 0x2e640b684d4871f 0x30ac5b68afb137a)))))) (q (q (q (q (q (w 0xadc1a083c1000a 0x17b45328a8504d6 0xe3c1d083971566 0x17140e781d903c2) (w 0x2224280842d0aaa 0x19ac338887f111e 0x64109888d0ce6 0x14041ec42138122)) (q (w 0x64012887f0a9e 0x320a012c2130122 0x111c35684d10e26 0x1f8c2048bdd03ba) (w 0x73c413808103be 0x19ac44785010aa6 0x1ef443c82130122 0x9433888890876))) (q (q (w 0x64446867310fe 0x140442b402590f6 0x21fc447888903bb 0x2234339866b0ce2) (w 0x640488213004a 0x9613586568033 0x24627b85bb0a81 0x84e2118c950a39)) (q (w 0x30b21c7c4f71859 0x27b21e7c4f7037a 0x163c30a83d9866a 0x19343298417083a) (w 0x1db451c85e70bca 0xb4c2a087410e7a 0xabc4038c2b09ee 0x84c3de82b503aa)))) (q (q (q (w 0x198442388751102 0x6ac14980190cca 0x17162c1896a8b77 0x290a3a9c60d1115) (w 0x22dc37784ef066e 0x18ac63a82f90d6a 0x1cfc3b68a3912ce 0x147419d87410e7a)) (q (w 0x1ef43f188270846 0x5cc0ea81d10386 0x16f442388751102 0x19840d5860d0b82) (w 0x113c163485f8032 0x1b6c2ad86030c0a 0x22dc34386810e96 0xccc198858f089f))) (q (q (w 0x259c521862712f2 0x1cf439f87a51472 0x201c27b85410e76 0x220430685c110be) (w 0x1994330884710ea 0x16f42d881ab0032 0x30ac15787bc8ab7 0x2b1c3f182ff1366)) (q (w 0x260c52145bd8466 0x69a2e0c6610c1a 0x170444546db8136 0x259c361862c90bf) (w 0x25ae2a086c38e7e 0x2ef419b84f30ca5 0x1ad434388b70dde 0x163430b861504b6))))) (q (q (q (q (w 0x18b43158c2b0b1e 0x28e44b382ff0606 0x147419d873d0e7e 0x7540e187bd104e) (w 0x211c43a888102e6 0xbdc00c86650cc2 0xf7c03843378356 0x163c2c6844e87bf)) (q (w 0x25e419a83330662 0x290c63b864d0c4e 0x1e9433286610c1a 0x259c39e8a390e76) (w 0x156c326444f8e7e 0x6433286610c1a 0x1cf451c888d1116 0x640d586610a82))) (q (q (w 0x223c43f83471112 0x1bbe0a184c68ca7 0x188c45b83330ca1 0x28e42f485e70b1e) (w 0x150c3a0873d0eda 0x76c40387bd0846 0x12a425587e3171e 0xd14149888d094a)) (q (w 0x198442388751102 0x194c0d580190cca 0x223c43f83471112 0x12ac2ad85ba8c47) (w 0x1f8c1a2888b111a 0x188c27b880703a2 0x21fc4478889068e 0x6433086c28ab7)))) (q (q (q (w 0x188e17f8c2a8b77 0x14f421187bd055e 0xd24119888d0b76 0x194e17b80190cc2) (w 0xd2444685bb0b79 0x222432984f7100e 0x12ac5ef45bb85ee 0x25aa2ddc5bb111a)) (q (w 0xbdc44480190cc2 0x156c2dd888d0356 0x22322dec88f10fe 0x16f427b8807066e) (w 0x21fc2ad85bb1112 0x12ac4464337911e 0x156c18287e3066e 0x83413d433790fe))) (q (q (w 0x1d042c18ab68ab7 0x16f62d88ad28b77 0x194e2c6858f116d 0x281a361c251064d) (w 0x19045ff496b8c62 0x1444286836e92e3 0x260e2728ba88a23 0x26b6270845114e5)) (q (w 0x1d6a503c3bf18c5 0x3ac268475b88e2 0x96414540eb89ae 0x297e0818a8a9487) (w 0x3002539c9670c4d 0x275432685470b5e 0x2a2e3c3878f1472 0x2a56238846909a9))))))) (q (q (q (q (q (q (w 0xfda55cc0ab0809 0x1c845704ad3874e 0xddc517843695f3 0x11445e88436945f) (w 0x132c538848a960f 0x16a41ee83c694e3 0x29ac1f94b7d8b5a 0x12cc1b384b69733)) (q (w 0x12de21785548967 0x2eb615a830b0695 0xd225d7c309068d 0xf6c4c04bc1855e) (w 0x1e4a4c0c403080a 0xe641c14bd18c72 0x2f76135865a97af 0x19145efc96712f1))) (q (q (w 0x19d429e8bab0e7e 0xc82322c5830cc6 0x65a5d5c32501d2 0x18725f0c13b0a5e) (w 0x6f44014be788da 0x2fc6056840297d7 0xcc43b7898f12d5 0x2ffe51a84d4931f)) (q (w 0x25aa600c3110f61 0x180a531c42314c6 0xac0f84a0b9416 0xa945544c0381ca) (w 0x2bac30142a583fe 0x9c42cf4aeb92f2 0x264c59f85e50af6 0x9c6331865f0eda)))) (q (q (q (w 0x310a072c0e503e1 0x301626d84d708d6 0xa42610c21b1479 0x2952613c1ef03da) (w 0x2fca52ac35506ae 0x5943744bf38142 0x16b460985a68dd3 0x87610e85a09827)) (q (w 0x101c20183951809 0x8441078ad4872b 0x1a2c3a18546980b 0x195c1f285188a8f) (w 0x15643014c2d8cb2 0xd3435b837c9863 0x30d61f084448d6f 0x2b52621cae90c0d))) (q (q (w 0xd122b1c3530ac6 0x2b3c3044c5f8562 0x2b3e5a68ae90b46 0x318e307861113d9) (w 0x31a608b811513a5 0x1d1422e846b09ad 0x31d663481a88e8b 0x176263fc60b12f1)) (q (w 0xd1432b8c8184d6 0x2b0e561864e9907 0x1012592c3811649 0x32562158c1f0732) (w 0xd9c2828b4f17fd 0x2a2c315450587fa 0x196a545c60d0956 0x73c0184b4f8baa))))) (q (q (q (q (w 0x30344c04bff93ba 0x10be21784b70aae 0x2a724c0c0310136 0x329650c80070022) (w 0xbd4553822f0695 0x280c584811501d2 0x2bdc4ff89dd014e 0x45454e4a0384de)) (q (w 0x69a653c9dd022e 0x27745ff8ca71406 0x8f44b74a038a56 0x16a45b3890513de) (w 0xd24132826b0562 0xbfc5b28ca50946 0xbdc33383050606 0x68c52c8b5f00ea))) (q (q (w 0x2bdc65381a7014e 0x28642af8b6113ba 0x14ac5018c411216 0x202c23f89f48abf) (w 0xc40e7855e92df 0x10a4543455f93ba 0x27be0188403080e 0x279a501c6631861)) (q (w 0xe6454349e78cbe 0x30c62d8864e96bf 0xc0d2805f13dd 0x2bdc2af80a117fe) (w 0x1b0410a455f93ba 0xe5c54346c18cfa 0xc5438bf293df 0x157c4fe81a7194e)))) (q (q (q (w 0x10a429589ff13ba 0x216a214caf70062 0x10a42028ba50066 0x27f40d381a501c6) (w 0x157c4ee89ff0a56 0x277401881cf15ee 0x1940338ad48853 0x157e2ac860480cb)) (q (w 0xf742d649fd8cc6 0x22c3db49ff8b52 0x1fc3e14bf38106 0xfd25ffcbf3105e) (w 0x10443e14ca586ee 0x32ae20a85e89953 0x327e33a8411193d 0x1512656c08b155d))) (q (q (w 0x19d42088caf9732 0x20bc09c880c9963 0x4e440d4cb3912a 0x150265ac8a5107e) (w 0x171c2d44cb789ee 0x9dc2ff897e9973 0xfd424585790afa 0xddc534872112b2)) (q (w 0x13945ec84c884ef 0x17fe33386650cc2 0x1b2a5ecc33d1115 0x1f5211fc23f0d06) (w 0x1c37c4cbb8556 0x1a65ec927001a 0x201265fc2a70546 0x2132660c2a70546)))))) (q (q (q (q (q (w 0x330e44f800d000e 0x199426487ab07e5 0x7b41454cc58cce 0x82c006800703de) (w 0x332624e8ba8998f 0xa34145805718cd 0x332e2288ba898cf 0x319a661c0111985)) (q (w 0x446634ccd9756 0x33366668324998f 0x343794ccf8486 0x20e40088839000e) (w 0x195c23b861c99a3 0x18a266ac65b19a7 0x2a8450d8aed95da 0x199433082bf1082))) (q (q (w 0xf8c5724cd79086 0x17fa1f1c5ef0be6 0x1e6a2ffc3ad0826 0x17fa3cdc4510c1a) (w 0x326c3154cd98286 0xb40558aa69937 0x3b607684da99b7 0x198420983ad0f45)) (q (w 0xba419047a38cce 0x259266fc24919bb 0x1512669c5cb19a6 0x11446644a6b94d6) (w 0x1872664c6650cc2 0x174415243f987f2 0xfe61fc861e99c3 0x338e209842311c1)))) (q (q (q (w 0x339627184e51041 0x1efc40485ff1131 0x594673c8a3112a 0x339a674c13302c6) (w 0x339e099815f02c2 0x1bfc42685ff14b1 0x339c00a871d10a6 0x27aa2ffc13319d2)) (q (w 0x339e44d816302be 0x33a610385c71551 0x1512675c2650691 0x199c330851d1952) (w 0x198414d82129953 0x6ec3f14ced8cce 0x6ec4044cef900e 0x19844c14cf18fca))) (q (q (w 0x12ac3ed49838cca 0x29742f94cf3903e 0x19842098a6c99eb 0x108c4ba4a6d8cce) (w 0x222467cc1bf19ef 0x1f8c3de888510fe 0x2d1c0d44cfb911a 0x13944044cfd813e)) (q (w 0x2d240d24cff9136 0x26404f80149a03 0x2dd41e44d03814a 0x59c1924b7589b6) (w 0xcdc545888a9a0b 0x19843f1888f111a 0xc1417b86670cca 0x204427b890c9517))))) (q (q (q (q (w 0x43c4714ce599ca 0x341e306893a821f 0x34263ec860d0fa9 0x326e33386611935) (w 0xc92685c4ab0c1a 0x34360b181a500b2 0x311633386651889 0x300e0d28c030645)) (q (w 0xddc20a80831461 0x1c940854a318cce 0x199c33082b28e4b 0x300e6868c028567) (w 0xea61d783a90891 0x29b21d7c3e50bb1 0x9345be444986ee 0xeb420a8ae29a1f))) (q (q (w 0x147a571c6650cc2 0x2aea688c36506ce 0x34445974abb99ca 0x6ec50d8c9a99cb) (w 0x210c40188410956 0x195c1d786589a27 0x154a170c2e1075f 0x20ba68ac4dd0926)) (q (w 0x345e20484151796 0x346625581bf0425 0x10d621a843906dd 0xf844fa8a350a31) (w 0x32e228ac4770a2a 0xf4c4274cb9848a 0x178c12f822905b6 0x19b42f2864f0c9a)))) (q (q (q (w 0xbe425688b68453 0x10242ab425f85f6 0x11041b2844285b7 0x10f61b4843c8883) (w 0x110e147805904b1 0xb1a427c5830bc9 0x196a68dc2d501a2 0x5b228ac6570a2a)) (q (w 0x19043774d1d80be 0x347e31b897e8ddf 0x1352690c3ad0991 0x282c2bc4d2382ba) (w 0x349611e859e9417 0x19a2693c4e31065 0xfc0944d298c6a 0xd1434382f7177a))) (q (q (w 0x27b2695c293053e 0xefc2014d2d807a 0x13f407586f29a5f 0x101c50880a30152) (w 0xefc41c882d16d6 0x2474339894a9a63 0x26543344a7b94f6 0x3524cac6370ab2)) (q (w 0x128c3f240d588a2 0x128c43d4d339152 0x131a69ac7e3111a 0x11441bb83f50f56) (w 0x137449a894711ca 0x2ac20481330eb2 0x154c03a80a5013e 0x210c4e48bf7019a)))))))) (q (q (q (q (q (q (q (w 0x124c24f84a31236 0x11443d586ee9a6f 0x13743f787db07ea 0x5840a683770812) (w 0x1f843f58bf70aa6 0x2ac3fb87fd0fe2 0x127402b8075014a 0x1f743ff81a3034e)) (q (w 0xcec33284931a6e 0xd223d5c3391a6a 0xeb447985ad050a 0x5841e388e9198a) (w 0x2ac09989d311a6 0x33403a80a5013e 0x137420481cf034e 0x1bac04f8d00998b))) (q (q (w 0x33141798c690dd7 0x2fec0e78bf70aa6 0x23e458b84ab11d6 0x2fee3f684931062) (w 0x45c17986eb0e0d 0x210c0e787ab022a 0x199c24f84a31236 0xcec19c8d3517f6)) (q (w 0x1bac3f04cc5861a 0x1eac08a811705e6 0x1ffc24e87f1039e 0xc345fd8cc50fba) (w 0xce469a833b0cce 0x1eae22886ee8dd7 0x2fee3f084a30e0d 0x331624e84a30fe1)))) (q (q (q (w 0x33143ff849f1235 0x23ac25587ec9a03 0x34e6181834a9a6f 0xda421f4d3b854e) (w 0x5940f64d3d86ce 0x34dc47c4d3f82c2 0x127c4694d419a02 0xa8c1a24d438fd6)) (q (w 0x16602c828a9a8b 0xc146a3c1c7068d 0x210a6a5c6eb1a93 0x20d46a6c831093a) (w 0xcec3758a931a9f 0x16414746eb9a96 0xadc1588cd080b3 0x10b421d8bfe9a97))) (q (q (w 0x32561b28c949aa3 0x354e1b283cb12a9 0x6a26aac15f0351 0x343c2ff4d5782c6) (w 0x5440d381ab0396 0x7cc52a81a902ce 0x35546ab81ed13d6 0x2e2a2ffc9c9061a)) (q (w 0x29544294d0f86ee 0x92c07241ed83da 0x2aea6aac323064a 0x2fc26abc4dd09aa) (w 0x2143424bf19796 0x186c1b74d59977a 0x1d9613587649ab7 0x176a02ac05507bd))))) (q (q (q (q (w 0x7445d743df8ade 0x2eb60ed8bac8bb7 0xf5a5d7ccc51a6d 0x280401843d786ae) (w 0x25c629789709403 0x2012345c66d0d15 0x19ac64c48058022 0x25ae336896a9933)) (q (w 0x3382085c52b0215 0x14b45ca4cc5840e 0x306e2978c1a972b 0x305a3e0c6330f81) (w 0x14bc4db4c178a6a 0x10de2968436936f 0x14ea617c1ad185d 0xc419b439b8736))) (q (q (w 0x14ee2938c9e866f 0x2f5a2b1c1eb0ac5 0x8146694bd786aa 0x334e31f8d24993f) (w 0x2dc23bac0130ee9 0x28745c14b718cca 0x311e2958c4699c3 0x263a63bc63718ed)) (q (w 0x79c11f498f8cda 0xdb61b68504847f 0x33a2282c1bd19b1 0x19c44cb4cd983fe) (w 0x2dee3358b7a932f 0x2d525f6c66d17d9 0x19d46324b5586ca 0x2f3e29a8bce98cb)))) (q (q (q (w 0x1a3a629c53318a5 0x159c45b468f8c6a 0x1cbe1af872e916f 0x29c2583c52d160d) (w 0x18e44d64a718a56 0x84e33a8212935b 0x194a3afc63d0ebd 0x19bc1e746538aca)) (q (w 0x63e297818e879f 0x298a602c1e51809 0x15944324a638cea 0x297e2998a5e90cb) (w 0x33ea2a3c66d0a8d 0x18e406a4ce98062 0x1226339848881ab 0x308a67dc6731a31))) (q (q (w 0x14c45204c238a66 0x1ebe50e87ae9483 0x17f261ec5331879 0x19c431245fd8c72) (w 0x1b9e31b86e68c4b 0x169c2d48061078d 0x20161058804878f 0x26da60dc6331835)) (q (w 0x14ac27049b78676 0x31de3388c7689c3 0xa92658c5271961 0x18bc5bd42a5840e) (w 0x149e2938c6496f7 0x1cba347c66f0d1d 0x18e4583472f86ca 0x26b629589ac960f)))))) (q (q (q (q (q (w 0x352517c531145d 0x14c463740d58a56 0x9de298827698cb 0x982637c52b17a1) (w 0x99c2ec42618ce2 0x104c04183f49a33 0x28b2692c52506ee 0x41416c82c7009a)) (q (w 0x180c26384c5019e 0x1564228810b0c12 0xf2a026c6670cca 0x330a16cc05f099a) (w 0x140b644c5913e 0x13b464c416d8006 0x330e2288982945b 0x29b45c58075161d))) (q (q (w 0x50c6654b0f8cc2 0x332a69bc4e51997 0x332e37586650cc2 0x5c26aec5590af5) (w 0x15020b8c1a90006 0x1e3c27b8d5f93aa 0x22342e8862d111e 0xbdc18182ff1856)) (q (w 0x1bac19c86670cc2 0x199433080909ac3 0x35841a240918cce 0x70c0d5887f100e) (w 0x73c2f885f30b02 0x358620483390692 0x2aac10b809f1485 0x358e17f83449487)))) (q (q (q (w 0x170c5218d65998e 0x104c3ec4a438ba2 0x104c4064d6791ce 0xcc40484d698f6a) (w 0x2463758d671ad2 0x1846b5c26704b1 0x2ac507828d0b4a 0x2b941b285969adb)) (q (w 0x183456186269adf 0x199433089191236 0x24742d785810dd6 0x24448e88130662) (w 0x16bc6b08a431ada 0x70c2f985f10ada 0x102418681cb039e 0x35aa048c3490356))) (q (q (w 0xd12521c28b00b2 0x2a345218ac385d6 0xbfc6634d61861a 0x35b61a28d6b8606) (w 0x2a342f885c71072 0x17c46b0833b061a 0x1572048c4090122 0x12421b857f0e96)) (q (w 0x1cec534872112b2 0x199c330853d146e 0x15fe1d68a2e8abb 0x2aa23a5c4e31991) (w 0x22326b0c20704ce 0x223a6b8c2f70c5a 0x1a3e2d785d10d1e 0x17ba311c3030c45))))) (q (q (q (q (w 0x1cfc4b3862d0b02 0x35d60e183489ae7 0x35ca6bbc1cf0691 0x33bc44685450d1e) (w 0x198417b83050c46 0x201c04886eb0cce 0x35d443f83450672 0x15bc2f740919aee)) (q (w 0xe742cb468f8ada 0xddc49b4cef8bde 0xbac5214d7391ce 0xd1415285c71aeb) (w 0x1a3c1868d63198e 0x24619c809116ae 0xbac65c8a431551 0xa961818d6b162e))) (q (q (w 0x244546833b1072 0xe3a048c345061a 0xe3e33386650cc2 0x2c3a521c5b10b3d) (w 0x13946654cb986ee 0x222c43d887d1997 0x35de19c880710fe 0x15146548ce30fa5)) (q (w 0x2d2654c6670cc2 0xddc4294d7980ca 0x3ec08a8c69091e 0x122c2fc85789af7) (w 0x28843a889791afb 0xddc1fa871112ce 0x246c48c88eb082a 0x199c4ae87c9141a)))) (q (q (q (w 0x1c4603a86eb0672 0x28361bb841107e9 0x23d44988449122d 0x21126bfc7d311c2) (w 0x1e144e38ac51486 0x18b4550883d07f2 0x33442c1824504ce 0x198441f88431076)) (q (w 0x244375833b0cca 0x11243eb49c78476 0x259c59588e511f2 0x73c3888ca90e7e) (w 0x24437586610356 0x28d449b4a4380ea 0xe9c481860d09ae 0x108c6588ccb12ee))) (q (q (w 0x23c448988170026 0x1bd43e7893311ba 0x1984521891f126a 0x6ac03a86eb0cce) (w 0x35fc0ce81c3039e 0x73c22084b3074a 0x1041c283490356 0x271c04c80a50156)) (q (w 0xc1418182ff0b2a 0x16403a834505ee 0x244375828f0516 0x66c65c88f480b3) (w 0x26620981ab0dd6 0xddc2c18af9091d 0x343a4e3c6670cc2 0x2be62088a438cc2))))))) (q (q (q (q (q (q (w 0x2cae41a81e10f6d 0xbf2687c411082a 0x252a34fc69f0dc2 0x23d26bfc9370b06) (w 0x360633388e1194a 0x15726c1c4e50f8d 0x141427288f506ee 0x2314433820d0dd6)) (q (w 0x2640d445059262 0x114c47a455d9a7e 0x241c0a189830a0a 0x86c37588e10aba) (w 0x1f4c48b89310356 0xcc430683ce88a7 0x141637586670cca 0xda4235843f0a9d))) (q (q (w 0x286c420455d86ce 0x16656180589307 0x33a2561c60f1779 0xd245ea81c70396) (w 0x164048830d151a 0x19405d40598672 0x169c03082528123 0x1b3402c4bd58b52)) (q (w 0x36160e1834680b3 0xabc6c3c623068d 0x19846b84d898396 0xd1a6b8c3390dd6) (w 0xac43118d8b839e 0xce41868a8d00b2 0x222c282888c9b1b 0xac46c34d8f911e)))) (q (q (q (w 0x21fa6c8c33900b2 0x36144038d8d1b1e 0xaec3de82b10c46 0xce41868a8d00b2) (w 0x36560538b249b27 0x7f46cbc2cb05e9 0x2bd462c8d95154e 0xeac4434c5990ee)) (q (w 0xe9c0b28bbd1826 0x2c3c07f80490896 0xddc521848b1702 0xe1c62c88790826) (w 0x222c43d8d77146a 0x29a43908d93162e 0x198426e85410e76 0x211c44186eb0cce))) (q (q (w 0x21dc44288751102 0x201c6c6887f037a 0x188c15b8c2b1b0a 0x16415d87bd0562) (w 0x2a346c881c70fc6 0xdba024c339061a 0x186c2e787af18b2 0x21dc44186590cb6)) (q (w 0xadc61582b90c46 0x21fc0de8d770562 0x188c6c288071b1a 0x16415d87bd0562) (w 0x12419c830d151a 0x201c6c6887f1b1e 0x2a3415886231b0a 0x16415d87bd061a))))) (q (q (q (q (w 0x35c41a340498672 0x199c5e88b0f8f0a 0x21ec445887d0dd6 0x2224442888d0b06) (w 0x316626e83390092 0x21e421b8721161d 0x1bac204855518b2 0x160c43d887d1116)) (q (w 0x1244448885111a 0xc345468339039e 0x28444128c6e961f 0x1894390843710f2) (w 0x19840e78b43161e 0x220c1868a8d0dd6 0x21ec445887d10ee 0x2224442888d0b06))) (q (q (w 0x892587c3390092 0x259c085853d1ae2 0x1dc43b5872113aa 0x199c33085e90ece) (w 0xce402c82930dd6 0x108c6c487bc844b 0x160c587887f044a 0x21f4445888d10f6)) (q (w 0x22141868a8d00b2 0x89619c80491112 0xce417b830519d1 0x1d043b68648961f) (w 0x361440381bd0a3a 0x36243de8423161e 0x1bac333866110fe 0xc3454680590526)))) (q (q (q (w 0xce40248889110a 0x223c198885e8093 0x13742818501100e 0x2bc444686ed165e) (w 0x73c6c582f7060a 0x1bac33082250092 0x12619c830d151a 0x309a112c4e513bd)) (q (w 0xefc5268b490436 0x45c6134649899a 0x292c51d485f822a 0x283c0558ba500c2) (w 0x332c32487c693bf 0x28ec0d581c30f6a 0x1f144ef885f034e 0x2954055830d0faa))) (q (q (w 0x16415587b7141e 0x69a324c0490676 0x19243e14a4b90be 0x16421184110556) (w 0x2722324c4090092 0x29360558a5510be 0x272457f81170029 0x2bfc5a24b0f839e)) (q (w 0x2bfe0e78a4d1392 0x2d163e4841511ad 0x27240d282f3168d 0x277c1558b45039e) (w 0x10240248059013e 0x105457f42f38c92 0x26b43e349df961e 0x2c240b083770266)))))) (q (q (q (q (q (w 0x543e287cf0faa 0xbfc17a4b0f882a 0x2c2400880e9168f 0x2c3c46d8853022a) (w 0x13744ef80a5050e 0x1bac0e78a4d0aaa 0xa8c15582f30812 0x277e02c8049054e)) (q (w 0x2936332845114e1 0xefc374821b1691 0x28ec0998a4d11fa 0x283c42f8371074e) (w 0x23ac5a28a551572 0x277c48989190e22 0x164375830d0556 0xbcc32484090092))) (q (q (w 0x25e44da883285e7 0x153c394878509c2 0x15f41cb875512b2 0xa1c2028371150e) (w 0x1416582f5041a 0x334417f84090dd6 0x105441782a70546 0x12402c82ab0f6e)) (q (w 0x20c44208649106a 0xbcc41d88430b06 0x3084379457d8676 0x1ba620183c1077e) (w 0x28e05480a30de5 0x286c40185130cb1 0x29343ca81430c16 0xdc41d3883308a2)))) (q (q (q (w 0x28c20284030dd2 0x1024375830d0cce 0xaac3db8415105e 0x192441a804900b2) (w 0x20c442188411076 0x286a374c33b05e6 0x25e42d7860b0cae 0x1c843b687850bca)) (q (w 0xa4c37586610e4e 0x210c2c1884100b2 0x1c4619d82f31076 0xe9c28089f71089) (w 0x34c420084d5107a 0x123c08583711066 0x3ec07180e70e22 0x210c41886e90afa))) (q (q (w 0x1bac333883b1082 0x1edc20a882f0812 0x20d402480590556 0xbce19d864905e6) (w 0x210a2bec0a91615 0x17a4324c83b0b06 0x20c424787270eda 0x199c330840506e2)) (q (w 0x16414986eb0676 0x286a374c0fb05e6 0x42c313883314ce 0x1d9c3b5872112ce) (w 0x210442185830bd2 0x38c07388311076 0x1bac33086e90146 0x16402482f30526))))) (q (q (q (q (w 0x210a374c0fb0676 0x1f744d9883b0b76 0x199c33080a3021a 0x1edc17982930dd6) (w 0xcec02c80490556 0x1f74078818a8b77 0x6f40df84dd1006 0x20c45c58a370356)) (q (w 0x1014201837100aa 0x3ec37488350b76 0x1edc17986eb0cc2 0xa9c1518cd10556) (w 0x156024833b00b2 0xefc41884e11065 0x1d9c03082cd0e42 0x160c10685e90522))) (q (q (w 0xdc4420884305ba 0xc3433084050806 0xbcc2ef82930dd6 0xcec02480591076) (w 0xa1c6cb80a281e3 0x334417f805501e2 0x16402482a70546 0xddc41d40558676)) (q (w 0x3c61988c988147 0x35f2166c33b0c91 0x210c41889790146 0x1bac333883b1082) (w 0x1c8419d8055105e 0x1dac4b3876712b2 0x16414982cd0bd2 0x196202ac66105e6)))) (q (q (q (w 0x1472051c3470a96 0x28c1a388350356 0x259c4bc860b1436 0x17a43b8876b13aa) (w 0x20ec42088430b06 0x1edc66882ff00aa 0x198415582a3054e 0xa4c375833b0cce)) (q (w 0x156179804900b2 0x1d9422283bf12a9 0x196432b83e10a32 0x1daa051cabf0882) (w 0x17a430682cd94e6 0x257448d8919123a 0x16414986eb0cc2 0x141440b444585e6))) (q (q (w 0x14162c187cf1266 0x332c2ddcc611215 0x251c47c881f127a 0x179c6bf85b10a0a) (w 0x15143a0876d0bd2 0x110405580a3088a 0xa4c37586670cc2 0xbcc2ef804900b2)) (q (w 0xe3a324cb1700aa 0x161419888b70c26 0x24d44a3881f0b0e 0x35fc282886d119a) (w 0x17a42f385af0cae 0x19842a287410eda 0x16414986eb0cce 0x2f4447e458585e6))))))))) (q (q (q (q (q (q (q (q (w 0x35f22c3ca0f077e 0x189c2c388d706ee 0x1c844ac89671906 0x1d9c3b584dd07ca) (w 0x11142f486590cae 0x246c489891911d6 0x6ac324858512ba 0xa4c37586670cc2)) (q (w 0xaac02a82f30bbe 0x292a222c04900b2 0x1772127c285049e 0xd1a2c2c5a913fe) (w 0x1546c282d3088a 0x24cc2c189468b0f 0xa1c6bd82f48c27 0x199c04f80a50156))) (q (q (w 0x192602480590dd6 0x161e02a8d8b0b0d 0x32fc0068011184d 0x1ba615182a70416) (w 0x24ac388c2f919f1 0x247c48887f50f9a 0x1c1c38887e08eab 0x1ba468189eb0dea)) (q (w 0x1d5465f800d0022 0x73c0e181c7088a 0x199c15582a3054e 0x161c02a804900b2) (w 0x160c3908624888b 0x1ba437a87070c92 0x32fc00688050022 0x161c02a82f30dd6)))) (q (q (q (w 0x12415382a3088a 0x1eac480464980b2 0x205429e89110a02 0x28fc50f8d8509ba) (w 0x27544b389790c1a 0x17a439687710ed6 0x249c49585830c4a 0xa9c5228649123e)) (q (w 0xce433386610546 0x12402c82930dd6 0x11142c3805505e6 0x1bac33085c48673) (w 0x111617980590526 0x1bac33082cd0bd1 0xb3617980590526 0x32fc00680110de9))) (q (q (w 0xbd22c3c2a70546 0xe922e2c21b022e 0x2bd451a83850882 0xa1c0d44385801e) (w 0x1bd408a816105ea 0x196c2e28041070a 0x332c2d789371206 0x244c10984b30a0a)) (q (w 0x205c0d581cf038e 0x161c16f8d85068e 0x1f3c49988f1059a 0xa4c3758667088a) (w 0x1654155857100aa 0x12419c860b054e 0x1d62020c5df00b2 0x73c0d4891b1996))))) (q (q (q (q (w 0xd1c40f82870356 0x4416f8d8505ea 0x15c4002800b022a 0x16402482a70546) (w 0x1712166c8f9128e 0xe162b88cbf05be 0x2bd40b28cb911c9 0x73c48d8ccb1216)) (q (w 0x36141a3881f0356 0x23e416683850e0e 0x1043eb8935128e 0x16437583390556) (w 0x10602a82f30092 0x1bd438385831591 0x16414986eb0cc2 0xbb467e82f705e6))) (q (q (w 0x15402082eb0092 0x2941a081a6859b 0x1241768059059a 0x2b2202ac0550082) (w 0x16414986eb0cc2 0xbfc2c342cd85e6 0x160c16642f3923e 0x12402082f305ee)) (q (w 0xbfc00842cd80b2 0x154166892b0546 0x12402c80410466 0x3400887068083) (w 0xbfc02ac92b000e 0xce611982a3059b 0xe9600183c315e5 0x84a222c1150351)))) (q (q (q (w 0x42c47545058b62 0x23ea2b8c91911fa 0x168a2cac8f70c1a 0x19841124649875a) (w 0x2f2a112c6670cca 0x28f463083bf0146 0x1bf458b821b070a 0xaac0b2816115fe)) (q (w 0x2ac37482ff07ce 0x23d2051c2ad124a 0x13944a089431992 0x2bfc0d389170356) (w 0x2ac52a83e710be 0x1640248041055a 0xc02f8af2870b 0x206c0518907070a))) (q (q (w 0x10415680ab061a 0x28e09980590092 0x28c0e1814f1495 0x28e0248a550156) (w 0xf0448381430449 0x2bcc48b881b074e 0x217c0d581cf0386 0x28c0d481a5022e)) (q (w 0x10437580ab14aa 0x28e02c8049055a 0x69404c81cf122d 0x24c415587d30352) (w 0x12415680a311c2 0x27c04cc04100b2 0xb2c5a342258092 0x1bf408a82cb8022)))))) (q (q (q (q (q (w 0x89404c80a5050e 0xab449282a70546 0x26602080590092 0xa1c0d082cb0df9) (w 0x249415382a3014a 0x13944d641a1855a 0x206c4a0891706ee 0x5344e488f5120e)) (q (w 0x1bac37e811502c2 0x4cc05188e11262 0x10415680990342 0x2ea112c0590092) (w 0xedc0fb8069007a 0x1a0c18c870b065a 0x3fc34e86910d0a 0x290c5c0874700f6))) (q (q (w 0x32a46658a6d0ff6 0x71c209881b06ee 0x25046c288f50356 0x8ec1278599122e) (w 0xa4451e89c9057e 0x5c10d81170b8a 0xb4c17f82250012 0x199433081a10dd2)) (q (w 0x1f4c14986eb061a 0x249446288670556 0x28c47089311246 0x10402c8049055a) (w 0x69a03dc0990266 0x272448b841308a6 0x28c47082ab0fa6 0x27c02e8291001e)))) (q (q (q (w 0x26403d814f1036 0x10402c8049055a 0x1ec00682ff161a 0xa8c15389250132) (w 0x1040248059055a 0x16402480411672 0x12ac64d40418676 0xd2c5408d6a8093)) (q (w 0x298202cc2ad0d1e 0x10b40f1407b9ad6 0xb9419040998862 0x28e156828b14c2) (w 0x1a3c051824300f5 0xbac530407b855a 0x1a3c1528a608147 0x30aa0d0c2ad00f6))) (q (q (w 0x1bca112cd4b067a 0x3322143c849067a 0x2a9c17a42a58276 0xc6600280e30597) (w 0x20c46a68449105d 0x2ffc41d87b7106a 0x204224433b867a 0x1ef443f887b10f2)) (q (w 0xcec0238827110a 0xbd40168035163e 0x77c0e8816f0226 0xd1c0d583450576) (w 0xbfc18c828710de 0xb24191805d0402 0xb60d08a8d1562 0x170c19dc5010cb5))))) (q (q (q (q (w 0x1b5c2ad82f4870b 0xfcc547871701f6 0xede20484a306ee 0x210c418882f074e) (w 0x13442a7883b0fba 0x11cc607833d17fe 0xb444de8b4309fa 0xeda168c6670cc2)) (q (w 0x20c441783a717fe 0x153c41d87dd1086 0x11bc19e84d11332 0x3d45a184fd08ea) (w 0x78c1c282d105c6 0xd1c333866102ba 0x21bc1a282bb0526 0xc8c18c8ab10476))) (q (q (w 0x80417f8a8d0592 0x20c2016c02d0342 0x210c41988350e96 0x223a07ac841108a) (w 0x21f443f887b0e96 0x3d419e888b111a 0x5bc0ec81810572 0x4cc02e8319005a)) (q (w 0x6ac558832310de 0x80417f82c9068e 0xd12016c1a1151a 0x183464d82f70e12) (w 0x21fc4478bb90956 0x222c3f1888d10fa 0xbdc64d42d18c3e 0xd1450d84ab09c6)))) (q (q (q (w 0x1f744218833106a 0xcf46a58841108a 0xb4601681a105a2 0x892171c2b716ad) (w 0xb40d082b1056e 0x340088286844b 0x8941a243b7800e 0xc0c66c83b68893)) (q (w 0x89434781a1005a 0x33421dbc225068a 0xc0c229c623067a 0xb40d0834b1502) (w 0x684229446f844a 0x2acc2a74453805a 0x17442e9851f0dda 0x7645a18a5d0be2))) (q (q (w 0xcf443b82070cc2 0x1e3c2718d5e8ab7 0x16042e8862d111e 0x199c33085f30be2) (w 0x223c2718a8a8b8b 0x18b42c085ef0ba2 0x10242a2873f12ce 0x156c43f84ab0b8a)) (q (w 0xbdc0d586670cc2 0xcf43f1887d111a 0x11bc11281a1060a 0x81c554455b88a6) (w 0x20bc04c85f28b8b 0x132431483ad0b02 0x1e5c3ce872d12ce 0x4cc4208a1b0c9a))))))) (q (q (q (q (q (q (w 0x174442284ed064a 0x200c2e285af04ce 0x199c332866103b2 0xc1417b8225151a) (w 0x20f40d0845308de 0x156c4198843076e 0x182c62e82d0876f 0xb4623781ab1936)) (q (w 0x138c42285d10cb5 0x12ac41982d109ba 0xedc3ee8843106a 0xbdc18284530ab6) (w 0x8945ab8225068a 0x34d40ef804685a3 0x20ec19e8884876f 0x211419e888e8ab7))) (q (q (w 0x1f740ef88348b8b 0x31722e9c4a3093a 0xc7a2f7c5d107f2 0x17c40ae826705d2) (w 0x326c20484f71006 0x17bc2e28a1b12ee 0x199c33084ab1082 0xb440d58225005a)) (q (w 0x114c23782f7151a 0x1f7442181a10606 0xc82016c449060a 0x17c4375c2e904ce) (w 0xccc4324709885a 0x18ac32783ab094e 0x2cfc3c287970b3a 0x286c302877b0f4a)))) (q (q (q (w 0xafc66b88411542 0x19842d782670642 0x208c415825b0cca 0x1714554883d1086) (w 0xc143ee820705ee 0x156c66c81d91006 0xc0c2298709105e 0x68454682250892)) (q (w 0x11bc19e802d106a 0xeac2e8833a8757 0xb4419e802d106a 0xb6224830308a6) (w 0x114c10382251551 0x326a19dc4490606 0x8fa1d5c4ab09ee 0x167c2ce80fd009e))) (q (q (w 0x1dec4d38b3f0326 0x156404086050efe 0x1ef4384855b10f2 0x5c1d5887f03c2) (w 0x2f6414388070c1a 0x4cc0ae816b057e 0xc845d588870b8a 0x99c2e385d1064a)) (q (w 0x22343f1833b0b5e 0x96c016882710ea 0xbdc182830308a6 0x11bc0d582d10892) (w 0x19940d08a8d044a 0x18aa016c0410cce 0x19843ce89671a6a 0x12b462d42258236))))) (q (q (q (q (w 0x8fe330862b0c52 0x2d405b811f1a55 0x199c20a80810326 0x17941c88d2c823f) (w 0x153c2498d2b0252 0x1db408f88791422 0x1e344d3869d0d42 0x5f40bb823f0f22)) (q (w 0x13e427d833302f6 0x894326864f09ba 0x199466f88870b62 0x209c2e2802d1112) (w 0x21d444088471106 0x96c3308b4310ee 0x7644038a8d0c46 0x337208fc1e10f7a))) (q (q (w 0x2a341a4812984ca 0x193a08fc11f0c46 0x3bc45b864d02f6 0x49c092844b0716) (w 0x1984081848f091a 0x40c5bf86670cca 0x1c8451c8bd910f6 0x1e443c287870d42)) (q (w 0xb444486610c56 0x1ef443a8847104e 0x7640f088071a6a 0x47c08d85c5068e) (w 0xd241578622823f 0x6ac0d987bd068e 0x209c54987e3023e 0x5de3538192823f)))) (q (q (q (w 0x21f43c284ed17a1 0xedc43d8c6112f2 0x220c44486671422 0x22343308b4310ee) (w 0x13b4623417b9116 0x2234366811e82fb 0x17a421088b6844b 0x193a11fc6610bca)) (q (w 0x25e412f84ad07b2 0x1da43b58a3912ce 0x198427c84fb047e 0x8fe17c85830cca) (w 0x19344bc84a704bd 0x1da43b58a3912ce 0x221a12fc6650cc2 0x32ac2d8887902f6))) (q (q (w 0x201c11f825f0bca 0x2a443f1834703b2 0x22044238661043e 0x156c2c1829310ea) (w 0xbdc1128b171112 0x1714016888d023e 0x16c42d4888682f7 0xbec11f825f0bca)) (q (w 0x7640ef88070fc6 0xaf41a3826504d6 0x211c3308b1702f6 0x160c14988751102) (w 0x47c17b82250ab6 0xb444485c5111a 0x12ec63b417b8162 0x7841a342258c06)))))) (q (q (q (q (q (w 0x47c17b817b0f7a 0x1d4c446411f911a 0x35aa08fc5c5023e 0x1ba20bdc341199e) (w 0x8fe1a48321050a 0x24ac493860d1259 0x27a43068cbc84bf 0x1c00680110e0e)) (q (w 0x1bc136428784be 0xbac145406f8bae 0xcee151824305a3 0x47c17f8303050e) (w 0xcee19d811e8717 0x24ac1c8c3391ad5 0x28e41128b8887b3 0x1e143c38ac50f4a))) (q (q (w 0x24842c185590c52 0x249c4968901123e 0x8963328661124a 0xbfc105817b047d) (w 0x9342d4417b8606 0xba40bd856f044a 0xe2c17b802d07b2 0x89608f8b170676)) (q (w 0x1c006801103e5 0x20140bd41f38ad6 0xbfc181833b023e 0x167c11d832082f7) (w 0x318449085b10ab2 0x128c08189c711b6 0xba43c28a45158a 0x89448f85830c52)))) (q (q (q (w 0xe2c17b86650cc2 0xbfc18181f319a2 0xb4492833b07b2 0x47c49383050fea) (w 0x201208fc17b125a 0x18344a0417b8592 0xa0c1a24225928a 0x179219dcab1047f)) (q (w 0x15642c1860515b6 0xd121c5c6650cc2 0x17c0b743d9854e 0x42a224cbab064a) (w 0xd5420044538206 0x12ee2a6846f98d6 0xc8a2adc5830c51 0xfc2076c16901da))) (q (q (w 0xd6e1ad835706c2 0xfc609b81350d09 0x15ae3338661191d 0xaf42e2c21905e9) (w 0x150422788428d4f 0x19846a788410e36 0x20dc411882b0cce 0x1d2e3ee8305106a)) (q (w 0x1d2c3a9c02d107d 0x1d56582868a8e97 0xb2418f476992d6 0x200c56387dc8eff) (w 0xe9c2d5474b8e96 0x4cc0ae8833171a 0x179c41e85af064a 0x1d04396876d0d16))))) (q (q (q (q (w 0x108c0df85430e76 0x209c33386610536 0x104414802d107e 0xabc15a817a8f57) (w 0x1edc0ea83431093 0x10441488390f56 0x21de424834490eb 0x220e02088291072)) (q (w 0x21d444181e3068d 0x21d63a5811b106a 0x1b451c8be504d9 0x18ac3db87871092) (w 0x286c0bd87ab0956 0xbdc1818d131086 0x1994330884110ea 0x20e402088290c86))) (q (q (w 0x20a2036c74b106a 0x1b43a5c0410642 0x1eae0aa831e80db 0xbfc1818ceb19a1) (w 0x21d60d583470356 0x210c2a0897312f1 0x19846a689831076 0x1b443a86430cce)) (q (w 0x1b641a802d107e 0x1bca3a1c7430d15 0x1184114487580ae 0x1e5c31386290c06) (w 0x2b144b38a4f0ece 0x2a842c1859f0eba 0x198441b88231056 0x210441e85b10cca)))) (q (q (q (w 0x220e42289831086 0x92413383f90cae 0xb417f883f19a2 0x104414883b0606) (w 0x81417043f98476 0xba41fc832085c3 0x2bb21fcc0411052 0x2eca4b9c6650cc2)) (q (w 0x20d24dac6670cc2 0x7540f0880309ee 0x27fe251810a93bf 0xebc66a82630c39) (w 0x12ac211897684c7 0x1122507c6670cc2 0x3c3794a37899a 0xac43a4a4b8012))) (q (q (w 0xe2e2d8838a90eb 0x1d4a533caa11075 0x20a2536c8430b06 0x8a2539c0411562) (w 0x19942d88c7708ca 0x98c1358cd488cb 0x2114546c3451517 0x1e143cb897908ca)) (q (w 0x25cc3bd87a50eda 0x20ac41e8aa10c0a 0xfe433288371046 0xafc53988411086) (w 0x29b4016883f0e96 0x25e42e9883088cb 0x16bc2f2876b12ce 0xd141498cd5068e)))))))) (q (q (q (q (q (q (w 0x29cc42183f90cc2 0x1d2e536802d107e 0x29b62c2826b0b51 0xb458b83f9068a) (w 0x1eda232c74b08ca 0xfe41a2474b8536 0x1196232883a94e7 0x60451b8b170b59)) (q (w 0x286c192860b0cb2 0x104414884108ca 0xfe41a28a8b068e 0x119450d83210592) (w 0x177c02088291082 0x98c44144658ea6 0x934121823b107e 0x20ec23280411052))) (q (q (w 0xe9c203882e8ea7 0x2b1424785a306ee 0x8ec33386650e42 0x27fc4194a8f88ca) (w 0x35bc1f14a918e42 0xddc68782dc9553 0x5bc01a8b1f105e 0x20ec18c8aa71062)) (q (w 0xaf406081d50646 0x994141822f04ae 0x19841a283470526 0x11941fc80411052) (w 0xb76106802d107e 0x5bc66a81d901e9 0x20bc2038b1f0b4a 0x209c12b87b71462)))) (q (q (q (w 0x119410082a7056a 0x294407d802d107e 0x21d409983451076 0x128c01983470356) (w 0x38c37981130fba 0xbd402088290646 0xfe416e88431062 0x7844ef806c81eb)) (q (w 0x2114441824d057a 0x119411d80411052 0x1b641d802d107e 0x10144178d0f1485) (w 0xaf40f080c7106a 0x277e0d5802d107e 0x2a3c305878512f1 0x93441e83af1542))) (q (q (w 0x128c07a806d13be 0x1bcc01981130fba 0xd141a380e310ea 0x20ec42188310646) (w 0xb7417a80fb14a2 0x11941fc80411052 0x2bea036c02d107e 0x20e40bd82430aa2)) (q (w 0x1b4232831d07f2 0x1d4a07ac0411052 0x20a403682c9005a 0x289c4bc42dd8082) (w 0x33544198a1b13fe 0x210416485a5077e 0x1f7407a81ff04ae 0x160c267883503be))))) (q (q (q (q (w 0x198433382930356 0x20fc4138a31105e 0x29cc42487b7005a 0xd1c2e9883b1072) (w 0x104414846500da 0xb74421883107f2 0xdb454887668ea7 0x16bc55e8a110bc6)) (q (w 0x1d4c2d38bcb1a2e 0x210418e8a31105e 0x209c16786f31496 0x2c5c07a81ff04ae) (w 0x133c41a81df0fba 0x20c42e9883b0b06 0x21243db81ab1086 0x20fc53982931072))) (q (q (w 0xd1c3308667005a 0x104414846500da 0x2423a9c2dd07f2 0x189c3168611023a) (w 0x1dcc3b5869d12ce 0x1e4c3c240918bd2 0x286c419897909da 0x20bc66a83bf108a)) (q (w 0x102468b84150b4a 0x1f743a980ff0122 0x20d40ec81df1006 0x6ac2e98583099e) (w 0xd1c41d88431062 0x29cc14988490f6e 0x7fc10f82dd04ae 0x2104379801701ea)))) (q (q (q (w 0x20e403682c9059e 0x198441b88231056 0x10441486670cca 0xb441f846507f2) (w 0x1b402e832280db 0x24623280411052 0x8ec13188831075 0x91c128802d107e)) (q (w 0x20a423282c900da 0x3262036c0910082 0x246335862f0f32 0x1f8207ac42d0be5) (w 0x13341e080a71612 0x14cc3ee846f080a 0x91e3f685310fd6 0x14cc3ee8bf70061))) (q (q (w 0xe5c12342dd8fda 0x13f41b782dd0a92 0xc427f87e90fea 0x1ddc5b2424796ca) (w 0xc43f487f5048e 0x5945e184da848f 0x1fac29887ec85bb 0x45c3f04247848e)) (q (w 0x443f043f9822a 0x1fd400387f5001a 0x34003871c88cb 0x2eaa2e9c9210022) (w 0x1c0f746678486 0x1c42947538022 0x1e4e46d8011001a 0x20c1d68b990a7d)))))) (q (q (q (q (w 0x1e661968c048a7f 0x1fd600c804110e5 0x26dc439c1391021 0x8744dc4875832e) (w 0x876020863f047a 0x228444c857f112d 0x14fa2bfc8a3114e 0x22643df889509ca)) (q (w 0xc445188091136 0x235c1d688fc8a7f 0x236e31f83169107 0x238a439c14910e5) (w 0x18dc45149df8106 0x19cc0e94a278c76 0x19cc25589889463 0x290e01889190ffa))) (q (q (w 0x34008800713d5 0x6f40dd87b29497 0x614029807094a3 0x19cc4c541858316) (w 0x50c0a488028317 0x20a4081889694e7 0x26ac4db4a8f8fca 0x524d5c04104fa)) (q (w 0x24445254a91801a 0x4400386f49497 0x32f255ec91f001a 0x276c1f94ac98022) (w 0x1fc4d549db84fa 0x2254209853e9357 0x20243df81bd0a6e 0x10c621885f28a7f)))) (q (q (w 0x2b6e020866d1a51 0x306a576c1cb0691 0x1ca42b84aff96f2 0x2c2e19e806c960b) (w 0xfcc1bb83ad125d 0x16c46694b0d87ea 0x2ce61558348961f 0x65a239c4730969)) (w 0x2d1e0a48b4580fe 0x5a4c1cf0349 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95663820357678),(18,139104596926637),(22,16174530623),(24,1835103),(32,516155),(35,123156979982382),(36,299616551934913566875400273945),(38,2268352339660451890939053325606752926706107787283620184089),(42,98967590600824),(44,16174669984),(50,16616688715103144019930474951534026758),(54,10603716638),(55,41875550224947326493763114630095437962),(61,16174768303),(67,247603725590029680316829155334),(72,37783396492988639789695036),(76,72845492303137862524829848),(81,16174669991),(102,123705729695894),(105,7505328437694192634765444486185044),(106,34760011924705551143452694),(109,126033542186047456325828627),(111,116560246309013),(114,873796744135131270),(117,120960977551507),(118,120410080764051),(120,114852565094406981989916701),(122,1085495068646301872),(124,102266662445202),(133,12618090910408166268950),(135,1135020363916157006),(143,76170628512829653052284974),(148,102816753787053),(159,9298240006267967611082),(173,707150362641645626),(182,837756402579759239),(184,65893320073950822701056135),(187,111526874991467631013445646),(189,1026923531391565992),(190,2535600816705940878192147867844633),(194,66498447125093785481150608),(197,302093943170767866656427851808),(199,2332702436106670082195404007612430),(202,465553800343662270243203302743298074206230),(208,1974447),(233,316949525873647335811534274592),(235,123709823778973),(238,9335137992516986142927),(246,52896666536813259746492494),(247,873792345753075846),(248,873796743799586950),(249,124806650757288),(251,14905419600110310195234),(252,873791246241448070),(253,873793445264703622),(254,873797843311214726),(261,107214464712872),(265,279807093454717274161278091281),(266,1324114368224616454),(270,32644945066125572801159182),(274,1135039055613829232),(275,7302553858654636807934968194465862),(276,284383374490721734512147088713562060227569061898690594),(278,264948790594866604011866636302),(283,1085497267870892232),(287,101166815207591),(288,10994736881380184383498),(291,121506236194840),(295,71031550036293416108949663),(297,837765199746654346),(298,1053944579064430763),(299,1053937981860438154),(300,1053944578930204810),(302,12349317265),(303,16913309813),(304,4103505916690493054526937070523963172245274690),(305,1139542662825017516),(312,8620303888645783627377463232553007),(315,68623991715583194259846392105979732015),(323,1135006073687965813),(332,13577348635934796931113),(338,20106906153539448792683014741570084893),(345,240188176162233725026115518486),(348,139104396075228),(355,1378133375302656018),(357,6789203555527574077574),(358,101716369670264),(360,101716638163114),(364,1053963822531436699),(365,123709554950225),(366,986403777853776011),(368,1139542662825058485),(369,1974441),(377,101716705271910),(391,15237587128864620396603),(392,76171219020326789786992841),(396,6789203555527574118547),(411,1135039062526509102),(412,101716705271928),(413,842274297536176295),(415,1751934893556088862),(423,2028466290842674116885172300431366),(429,1135039063264878779),(430,1085496717980950733),(438,139102919499930),(446,12027664488512367419398),(447,2068998919981883390543564107759622),(449,936862535504167106),(450,1139543212648308955),(453,20771641892938202267211529747220021296),(455,309520072249178594676352221213),(456,1026922431611502712),(457,6937420966373282454330931436748870),(458,68916852324294334302339214),(461,9335137988668561154249),(462,132506990485680),(466,129206508961931),(468,2028466291749516073564784185065478),(469,2535600817008393585952042715947033),(471,1139544862251368620),(474,12175256455500821782538),(475,95668316872750),(477,1085496717980852429),(483,8707921672962785788108),(484,1053955576194228362),(485,1053962173263995018),(487,2535603292888472296341775027773457),(491,1026942225639629000),(492,12349464745),(495,1135037413930541228),(497,9298244509318241452204),(502,2332742054721694262400277683683342),(504,123615100178952994481725446),(508,716155913770188824),(510,14698438810),(518,1067481768373346442),(532,14630510679),(535,68917073685218818488672398),(536,1085495067438088337),(538,8412728724089973784721),(539,103367400792108542938767439),(542,8265100726655300206736),(544,1080987069898670224),(545,70729023428980979902275750),(546,87421510377614),(548,8043694749677467713692),(550,2332724719933924086383570313297926),(551,3936251688831021646868733900778557884997058589),(553,103367400738063698075312153),(556,12470404365078758055954),(557,11812446353),(558,14228807826),(559,14631461010),(562,810742502202212376),(567,119310971953354),(569,134704738664600),(575,70730204205267426326708425),(580,299616552193190518950048956448),(600,12655015937498684342354),(601,15034163352),(603,1013430876330262673),(605,1013429227063165089),(609,9298244509318241714379),(610,837768498281513018),(615,2596428235151942711924780267995153),(623,87971601817747),(624,12618090910408166268998),(628,2596450515049966220705705782091790),(642,2535581007247682065363910395166737),(648,8412728729037172129949),(650,9335115476167445512386),(651,132503500488849),(653,1135030266232520860),(654,106389641527148872540094481),(659,36876406899306595483246654),(669,34156139369260888915304480),(671,38884340952089902338810253204984905775),(675,2535581007247682056356713288040480),(680,129205167038618),(685,113643749955257346237980728),(686,72543851184605551442641040),(687,111830139842387969665982514),(689,29922832695026112912244742),(693,106389641527147771350720529),(696,12618581872587074895894),(702,936862533691826311),(703,70730204065589858589425678),(706,9298240006267967209642),(707,1026919682966675558),(712,316949525873647335812071292990),(714,138546586230870),(715,15638003880),(717,38094512531770451473079405036961921423717448769618),(733,76171182131347189729787994),(734,2596457951153642103683162443218986),(735,14610325769466728251436),(736,309521584070553927758970847288),(738,828760199313670279),(740,579422437386288075773136437442),(745,1053941280395296874),(747,1135039063399416012),(748,1080994218401956012),(749,12147990681),(750,1135039063399170220),(759,139104395624621),(766,517286693199637728055689100903967705489437),(767,463042471359269038271310643263),(777,7651336297),(780,7545972485668694533214476157222994),(782,16443408564),(783,16913440948),(784,15637995688),(785,101716503920686),(786,124525262923408076350095440),(802,2535605770280298477968316596682832),(804,109412288162616967747461162),(809,2535600816102142132265419658395682),(819,102816082665619),(820,1909596618937319486),(827,14905550244087023403104),(828,14351864145614343323654),(829,3187027),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,20771479611374824904953459660200058906),(837,13577366650333239574576),(838,8412728729038447247554),(839,16175112368),(840,3547451),(841,113643749955257344492765209),(844,3481873),(845,3514641),(846,3547409),(847,30225248653401504820248600),(848,3547417),(850,3547421),(851,4868233920614587825662497872019591),(855,3514655),(856,1292603469987561534),(857,14647165183078376472610),(858,14794739135668052885538),(859,247614002861602096447494873094),(860,1945625415956283454),(861,3186983),(862,990912328437547147),(863,2028384577127457100133599765872650),(864,252559716766156402435941285894),(865,1058448728715903115),(866,3350823),(867,2777395),(870,1441849),(873,3481903),(875,3547439),(877,932333094467453073),(881,3350841),(882,267427390867306544109615136794),(883,7505387898412236316570225952514146),(884,1026919682966675598),(885,130304678764717),(886,8301953677456122576942),(887,104575551798932480008347677),(888,14942313105852063088706),(889,711649014735487006),(890,80273610948710),(891,2028448957264014187361744988487686),(892,80273610948722),(893,1058448728514674830),(894,1080944184179867760),(895,702641815480746012),(896,1010196855158188369478356107330),(897,8265136760399987286172),(898,12064467880474358923270),(899,80273610948728),(900,72846082598962516693745837),(902,130870721258093759498108954),(904,299615645461932319828399562769),(905,3481935),(906,3514703),(908,2454451367624149555046293497446417),(909,1507361),(910,1053922586415644778),(912,3383639),(914,21269980649851854681295169527417667606),(916,3514711),(918,3383643),(919,9335137998014477091017),(921,990912328773484690),(922,3514715),(924,16443400371),(929,13023964328121953026096),(930,8080583734224185606283),(932,139104395952333),(933,5829819707764255350814),(934,13873055027051705081944),(935,9297857146967152361567),(936,3449191),(937,68915929865476964667949194),(938,14056981996249687916592),(940,5866762749257175728218),(941,68917073748282960992862402),(943,264948790558054204299589271594),(945,16174547089),(946,130307833077937),(948,37783101309053563100954672),(950,3481969),(951,94905289007684416478355482),(954,932347937874403471),(955,68917073748282960456048834),(956,68917073739274111799541920),(958,287236849347507371761057022026),(959,102816485294234),(961,4612122917624927993888),(964,2580783),(965,1482912),(969,927840490828922958),(970,2454458798286921186300601679102022),(972,140212951860164038754699212614269315203082),(973,2596457950851484377201857268244509),(976,70730278001249820706291850),(977,2170458015767001613512579800506382),(978,3383667),(979,316950433490448338457727828030),(980,1891582220427837502),(981,842270998262947987),(982,1927611017446801470),(983,8634067138824843673804),(984,76171219020332837100937416),(989,76171219020332837100945608),(992,94905288935628472513347613),(1008,684627416971264024),(1018,102266259095598),(1026,1026919683100868776),(1029,1026942225639678146),(1042,123709018079325),(1060,1026923531391606929),(1062,837749804301860922),(1063,111225898316026438285582384),(1065,927821796849270862),(1067,1085491220020134095),(1069,981864992377716826),(1071,7158124917955404873866),(1073,14056963983500848717912),(1074,2454431560583041301546289728946210),(1076,120960977633482),(1077,1053937981860438171),(1079,1053945129290055854),(1080,1135006073687965820),(1081,981870484633411611),(1082,5801308935653081399160779732934670),(1083,1026923531727167633),(1089,8265123242997524987979),(1115,2535581007851665260734022372622370),(1119,65893357053015609914392722),(1120,65893357053008462954512522),(1133,94904624722236330264051738),(1190,8264925050529462878257),(1191,196819561537603),(1192,196819561537571),(1193,3189376806225323373304488776745499767196491790),(1194,113813011112078),(1195,91276186993368266130579473),(1196,3383655),(1197,3383583),(1198,123152886472800),(1199,123155503693913),(1200,1080987066072694873),(1201,14228807859),(1202,139103993299117),(1203,3449209),(1204,3088753),(1205,14020088508102268911676),(1206,3383599),(1207,42041582015113887117391614792538095810),(1208,12765561280205473407007),(1209,299616552599050415966396022834),(1210,2454451367624149564049094705676313),(1211,2596448045819348736853068325781536),(1212,13872496542763753201752),(1213,86745150360733359738060832),(1214,106691171848117653227094030),(1215,1860057023036244030),(1216,68916409543866678024216671),(1217,138549069258782),(1218,1418704259553935422),(1219,316949526759190131641443401784),(1220,316949525873647335812071145504),(1221,316949525873647333612511019040),(1222,36574286196931022469922886),(1223,309519165923766777377276010522),(1224,1080943082252017745),(1225,3481959),(1226,316947410622438425180156444710),(1227,302093943871829718097587798078),(1228,1058466873409683663),(1229,1026940026280878283),(1230,68916778559838786648817806),(1231,13614246624932997447722),(1232,2596457951153642103677663677235248),(1233,316949526463988183266025259056),(1234,124524082223690521447628832),(1235,3547423),(1236,8855419025868775497821),(1237,225322920576877649162462814225),(1238,34760011924706101771681818),(1239,846813858651195502013163159567),(1240,15839617219),(1241,106389641527148872540037137),(1242,106389936675052950703570969),(1243,10551947470165694996494),(1244,91277847263391892245962766),(1245,747772005199160331514836926478),(1246,16443400338),(1247,8265123215508995563547),(1248,316949224232551299505336025136),(1249,309521583996834513706558095408),(1250,91579599102934788543299598),(1251,2454451367623817491130021256298518),(1252,123705729663118),(1253,1139543212648366288),(1254,68917073743779359821660314),(1255,316949526574718189504146587710),(1256,1085491219751624864),(1257,80273610948694),(1258,3514721),(1259,132503500562592),(1260,1085491219751575712),(1261,1906744597028558015456429025345550),(1262,14631026783),(1263,927804198555361295),(1264,1135026965348048954),(1265,3416379),(1266,2580767),(1267,113643491624267574021652505),(1268,1134987379708313724),(1269,1008886590141939808),(1270,2028448957264014187371642338213922),(1271,14564253830),(1272,76472970819351584162988192),(1273,9335079445721024839833),(1274,9335079445721964413122),(1275,309521584070648513799190675530),(1276,139102986281120),(1277,1139531116141191322),(1278,111829918476951087208980530),(1279,103367622207080622914215958),(1280,1139498676923392091),(1281,111829918476951087208980562),(1282,67705712620638843091812430),(1283,1058466873409741007),(1284,8892357580805304344770),(1285,302092432677621179267322363974),(1286,826978102197504316937708625934),(1287,2454458798286699685742532838498321),(1288,8412728724089973891266),(1289,138549069316191),(1290,13825720415),(1291,878304192523108507),(1292,15369715807),(1293,1134993975368638494),(1294,14765744323),(1295,16980418780),(1296,3449175),(1297,2810143),(1298,1906764406486890646808698917437462),(1299,128655343706227),(1300,2596448045819238029366477877346326),(1301,76472675612895760893886644),(1302,114852565094406981922816029),(1303,284757342233196325944452268046),(1304,302093943170767868855451107360),(1305,11745468576),(1306,9335079443522806939842),(1307,66800641754068787391594651),(1308,3416445),(1309,932341340804694166),(1310,8633913992245169733770),(1311,1135006074023149614),(1312,2089306092920087586909012038434833),(1313,554643081282546271281826218016),(1314,98967590600790),(1315,14315123807345938333762),(1316,2072805),(1317,1008905284121591904),(1318,284753715345052506867613818906),(1319,3449203),(1320,684626314707345437),(1321,986391133402873998),(1322,113812541137055),(1323,67706745750898610778406958),(1324,842260551895662682),(1325,1058448728581857446),(1326,8892357587952331268290),(1327,217903743633626957657296543758),(1328,16174743727),(1329,2535581007247682056356711945732113),(1330,1085491219147604166),(1331,128653464461342),(1332,3383631),(1333,101252260196108909834534944),(1334,9298240006267967250602),(1335,3416411),(1336,302084875895047835114516561946),(1337,711654509138894875),(1338,1134993976173994014),(1339,2744607),(1340,198094285153421644000561152017),(1341,16913268865),(1342,123155906568222),(1343,16107962497),(1344,16174653600),(1345,95668115595310),(1346,62871780463815627174445190),(1347,13423403142),(1348,15369224287),(1349,1139542662825017521),(1350,1139542662825050292),(1351,837756402310529047),(1352,564555065922452710034360025104),(1353,1843353),(1354,120411087610010),(1355,13087522911),(1356,8892344067255361183910),(1357,13208413754460270542886),(1358,981864992377716831),(1359,10604183647),(1360,1053929181136314398),(1361,8634085096041432768608),(1362,15033442406),(1363,95668787273862),(1364,76171219033846932370194600),(1365,11745435790),(1366,837756402579324955),(1367,316949525762822723192563613710),(1368,12550840490),(1369,132505715417264),(1370,8855446076609705607312),(1371,15680308985534809243696),(1372,936862535235526815),(1373,1135030266030686301),(1374,98967590600806),(1375,1080987070167130256),(1376,123709823778975),(1377,1010195646379969729036085166146),(1378,3383659),(1379,1286297),(1380,1026919682631073906),(1381,9298167940976341516444),(1382,13392912720395093475376),(1383,8458307069008099142036405556232234),(1384,720663361889640587),(1385,12323339323644685369358),(1386,2028404384168011861222355525255174),(1387,13614246624932997644330),(1388,14056968482702026883146),(1389,1909594969065898043),(1390,1135030266098114719),(1391,113643749955256794804297784),(1392,15200693644016407478328),(1393,2292179712603247737977171568050193),(1394,1135037413930401964),(1395,16174743721),(1396,3416435),(1397,2474753588198102882672678827393106),(1398,11812462737),(1399,1310873),(1400,123708816752792),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1404,2292167330180429690711001501270038),(1405,1053943479552794762),(1406,15237560103419438186538),(1407,10588994098295986184221),(1408,15369617503),(1409,837765196256469035),(1410,15828315341412536877078),(1411,284757342233196325944452268058),(1412,87971601793171),(1413,10603716655),(1414,827014671871479240696946876430),(1415,109412398870107956040917039),(1416,16443449524),(1417,120407261962387),(1418,7969930299079226622057),(1419,227),(1420,932333094467453063),(1421,940873120095352198417775075357),(1422,114856697196610189892943932),(1423,1058466322848465038),(1424,72846488503903778604712080),(1425,129207784038539),(1426,1085481323139809415),(1427,111225898279992692725637137),(1428,927821796849270879),(1429,725166407867940880),(1430,1139543212648317098),(1431,123709823721632),(1432,76472970792326687528386754),(1433,911162559004888579686309167121),(1434,76171182131347190535807180),(1435,76473450479740094625972418),(1436,11745362065),(1437,139102986346675),(1438,16980344949),(1439,3481963),(1440,128656685744223),(1441,1013427025824710702),(1442,708130114515606412944642097169),(1443,5801001906877113450976767297970193),(1444,123705729695886),(1445,139104597278829),(1446,3416427),(1447,139102986543277),(1448,109412288198650713374015530),(1449,113261375381550),(1450,986402681496641730),(1451,1441961),(1452,65977879158883),(1453,131955220676703),(1454,16980344941),(1455,15637995654),(1456,14630568031),(1457,119858445148206),(1459,131956025983071),(1460,871548477747684348347026112544),(1461,1058466322915647686),(1462,139104597319899),(1463,720663361621205127),(1464,304559849242337851056201089046),(1465,86745150360733360006561824),(1466,8634062630277010899082),(1467,86441406115155582617075737),(1468,2842911),(1469,37783396492988639521259576),(1470,8670987648019868237962),(1471,693282995252667918627511648273),(1473,70730278001252019864174786),(1474,10551947470165694996502),(1475,120409074057375),(1476,13356005721448725102666),(1479,12349317273),(1480,8412728726838417309849),(1481,132505111232617),(1482,104576031414278396255133725),(1483,76171219020335037466517712),(1485,21269615559049534883933341935431008270),(1486,86441664356061815668711446),(1487,5756068777307792465944),(1488,1058466873409495179),(1489,62871780463815627778539664),(1490,114363102093451),(1491,1058460275534569666),(1492,2596450515956845183492593700569114),(1493,12550750355),(1494,11342651537),(1495,123155503849561),(1496,86441553675596823252877329),(1498,97318457368710),(1499,1873567821918355518),(1501,316949525762822738037245820954),(1502,15052993570294320398402),(1503,72846193360509895997669536),(1504,11611144337),(1506,9335137994165515296968),(1507,13577744960948678787176),(1508,198094285153421643450671120401),(1509,114363102478471),(1510,123709823844433),(1511,279798327893830694733579763729),(1513,1085491219147604103),(1514,8707921672960638042284),(1515,1049453076279804103),(1517,130307229155533),(1518,139102986313901),(1519,15532703509397612847192),(1520,86441553689108172293513230),(1521,13208413754460270772294),(1523,16443400372),(1524,120409074057373),(1525,5829873742162616893457),(1526,309521886338996906153726410832),(1527,936862535235461255),(1528,62871780481830025683927178),(1529,711647911263723535),(1530,71032804631083553853604034),(1531,123709555343519),(1532,123709823844511),(1533,5608467799828595417175),(1534,132506721845329),(1535,927828394320977935),(1536,623994626214566606479017214155),(1537,7158178961701226102935),(1538,2089335797133173826439968242941962),(1539,16980541549),(1540,130306826453197),(1541,13577744960948678754352),(1542,123709354016928),(1544,102816283877533),(1545,8670987639222433071242),(1546,8634058125577939419334),(1547,86441110967250403264249873),(1548,623994626214566601531147747470),(1549,12765709898993713274909),(1550,86441406115155032525709329),(1551,9298244509318241714380),(1553,67962582269071984779177599206112215050),(1554,1562819447629791294),(1556,1053937981860438159),(1557,810743601982406702),(1558,9335151502766045298844),(1559,86441553801714655652192281),(1560,940873120095352198418110701628),(1561,129662016957052695440130080),(1562,8855446083207178027152),(1563,129207784521837),(1564,846817485871376203669716557846),(1565,3813816748534706075352523109547033485602136086),(1566,2596366333011490163080674490400793),(1567,316949525762822723192563646486),(1568,1310769),(1569,15385134060407697850418),(1570,227808473537925018619830550550),(1571,299616249518986732073845473305),(1572,62642465759313500837753139731270164562),(1573,132506990542953),(1574,70730204164734479723225288),(1575,15790989451075907182654),(1576,2596450515049966220705705782099993),(1577,299607786669183913019509448718),(1578,103668857163972541377855502),(1579,53199119357155448965939336),(1582,139104597450925),(1583,16174743725),(1584,9298240006267967594703),(1585,20106946762926914808466907235166257186),(1586,284758853980834210783664201807),(1587,7158129430352400441490),(1588,87421308977238),(1590,2974039),(1591,1022601344229814078840305811543),(1592,109412288198651263398502474),(1593,126039261028045509758976092),(1594,716157012677836886),(1595,114852565094406983399596124),(1596,930968088476189158495442632787),(1597,1801471740275482642),(1598,132506990485703),(1599,13873054991866326212696),(1600,1080994218401956017),(1602,990912328773525709),(1603,15839617226),(1604,139104597401773),(1605,1103511116020621519),(1606,120960977592525),(1608,102814673199251),(1609,556749474090266561228193417926154849067022),(1610,9298244509316563935374),(1611,1058470171206344843),(1612,14020088512500852293692),(1613,299616551934913580619765579808),(1614,12349284497),(1615,16980467885),(1616,139104597450987),(1617,1135039063265075407),(1618,100949106390486919353589774),(1619,119856901996639),(1621,111225898279992691517685777),(1622,2596450515049671072808772833632278),(1623,2596388618048038926270742946643982),(1624,34155733468823776722681870),(1625,7600896314770914394139),(1626,8855274911783164182555),(1627,871548477895258300936769241117),(1629,97318524043280),(1631,1026919682966675591),(1632,68915929865480813361356946),(1633,2332717292293872877564855278870554),(1634,139104395583661),(1635,8412526042313250930856),(1636,2454456317570733495200563322945562),(1638,873801143859667114),(1640,810742502202261534),(1641,13355929156955920621615),(1642,16980476084),(1644,132506923172013),(1645,932337493050908815),(1646,12550873258),(1647,129205167136941),(1648,8634067138824709456076),(1649,1080977166776803345),(1650,9298172442926029996188),(1651,8264857502583775559738),(1654,279807093454690238819551412241),(1655,132506990280872),(1656,6862891440531216744481),(1657,702645111263797276),(1658,72846340947976033335263408),(1659,2454451367624149564035898955472913),(1660,299615645461932319828600889361),(1661,299615645646399760565159534609),(1663,8264979100320718872634),(1664,123155503587415),(1665,788217355763310608),(1666,120409073991839),(1667,1053911040402563178),(1668,1134986279055695888),(1669,2535600816706162261656624517349401),(1670,102815075917963),(1672,1135028616763613340),(1674,123705796304985),(1676,1080994218401956011),(1677,1378133375638200343),(1678,7490215850328657715346),(1679,15237587128865493073982),(1680,856691383371008017142481805338),(1681,990912328639144093),(1682,100949106403997718168330257),(1683,8043492053604476100638),(1687,1058466322915647630),(1689,837753099548024890),(1691,21270122671285828314719538528490094621),(1692,11812544672),(1693,11745435808),(1694,1080981022584717456),(1695,8080547694432385982598),(1696,15033630809),(1697,927825092632322126),(1698,12349464749),(1699,12349333657),(1700,1302681),(1701,1085466478122352670),(1702,86867928883230),(1704,8892344068353730928655),(1705,8634058125027780444298),(1706,7158178969947227742342),(1707,9298167934925336166493),(1708,136126905203972540194209550650157849239558),(1709,76473598022154291630325941),(1710,13208386729564038815782),(1712,1085464278830768296),(1713,1482928),(1714,1026917483809177768),(1715,9298086833846011830353),(1716,7600761199081552486428),(1718,125356138160300),(1721,1135020364117237831),(1722,8744810635518130127023),(1724,203543699298603833270842144165082365667243009937309702),(1727,138546787524713),(1728,827016489392373919539916169230),(1729,8043428987816261165072),(1730,12349333661),(1731,95669055651886),(1733,15101001887),(1738,1085481323139948679),(1739,828761848379785363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1303849 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c25b2c23d1355 0x13bc3784b8180fe 0x2e3660181a29717 0x2e6627984ef1779) (w 0x8525c5c4f31715 0x7e13c827d003e 0x274a13cc32f0d0d 0x1d4697415582aa)) (q (w 0x1a0435d801e8d0f 0x1aee57e8784803f 0x268257ecb3f0b3d 0x1a145cc49a18c62) (w 0x2ee604581969767 0x16fa568c14f15a1 0x4cc1ca45bf8d66 0x2f4609c880e9787))) (q (q (w 0x18d42d88afd15b5 0x1c3638686b895fb 0x2f6650a83bf13b9 0x155c2a9850d0869) (w 0x13dc20981d2886b 0x2ccc3e2450d901e 0x77c5c887789667 0x2ade2048ab69723)) (q (w 0x2f961b484ff1909 0x23ac21184f703a5 0x2e52601c66d0062 0x28442a74b9596f2) (w 0xc428089dc981f 0xc46a089869843 0x316621185e6984f 0x30d64aa8c350805)))) (q (q (q (w 0x305a62dc63b11ed 0xf941b74c6b8d62 0x10c2641c5f11566 0x2143414c858576) (w 0x78425b4c8f8112 0x320e2388c82896f 0x154a654c2b111e9 0x8f400f4cb993ea)) (q (w 0x99413585aa803f 0xc4e11e8312997b 0x2ff257ec55915f9 0x13744c44bfd8526) (w 0x2edc5a685a29997 0x22c4db4ccf8ab2 0x335e020830e936f 0xdba674cb4d19a5))) (q (q (w 0x7245004ceb8b26 0x26e43c488da8393 0x2f045224789847a 0x236e1a382ff0606) (w 0x280640e860d1041 0x269267ec62f1211 0x25f42a249a58826 0x127420988e492fb)) (q (w 0x52a687c5410a86 0x24f20a5c67f0d46 0x1242351c377132a 0x624cac34d06a2) (w 0x1d41068273051e 0x107c5cc42738526 0x2dc25ccc5410a8a 0x108c4a244bd897a))))) (q (q (q (q (w 0x18ce3198cfc9a27 0x33f6318862f1275 0x1f5a68bc0a90521 0x343e6878541093a) (w 0x34a640f8d6916d1 0x13dc4a58d6716d1 0x1f4a5b4cd0f1a52 0x338e67187c30822)) (q (w 0x2abc38a848507e9 0x2522687c7ad1316 0x18ce319890d0c72 0x74a60dc4511835) (w 0x12744a14d298846 0x34ae2a185410846 0x15ae27b844f0ad5 0x2f842288c430d51))) (q (q (w 0x114010814a9887 0x664246848f01ae 0x1cec4d3872116ee 0x2352010c1030e8e) (w 0x22c0cc40458f06 0x343a940d78206 0xfc45de47538416 0x1cd424084c69a5b)) (q (w 0x18e431e893a9a63 0xf340448d589a6b 0x13245f0845708c2 0x29bc1c689a7098e) (w 0x2edc0e986b91312 0xf3631c813b09ca 0x24f222bc07f0fad 0x1f42230c9430b86)))) (q (q (q (w 0x251a6a7c7d30b86 0x24a4436881f079a 0x84c4a04d59919a 0x34c461f4d5f8faa) (w 0x1232698c9890f5a 0x262461f8729097e 0x18e435c44bf8f5a 0x237c31b88e29ad7)) (q (w 0x2b264938ac89adf 0x10326b8cc931779 0x24d2206c0610b4a 0x1182351c9470d46) (w 0x241a230c9470c6e 0x1f1a6bbc94509c6 0x21126bdc7d909c6 0x4ec4834d279a4e))) (q (q (w 0x2e545f04d7d9036 0x13d42788bbc972b 0x362606c82c689eb 0x35ae6b589a717c1) (w 0x34c60a486411a61 0x24326c6ca691a49 0x15943134d8f8c6a 0x130425e45698ad2)) (q (w 0x269c3908194897b 0x15020cac7470e76 0x24220cac195097a 0x12f669a89050c6e) (w 0x23da0aac15902a9 0x2154474880f079a 0x2a420acc8b111da 0x1362260c0070022)))))) (q (q (q (q (q (w 0xd8c1ab83610a42 0x18bc3ea435986b2 0x176432d43638fb2 0x2a462728d3089b3) (w 0x24f2698c6411b1d 0x194c2f44b039606 0x34d669289348ca7 0x363e264844d098d)) (q (w 0x36464a286311271 0x3400380110dfd 0x3666284865a9b27 0x3400380110df9) (w 0x248c46289ec9b37 0x138c48249ed90ce 0x112c37b4d9d927e 0x1a8e35188e49b3f))) (q (q (w 0x36864178ca51075 0x36840cb8d0f1965 0x7440ed8bff19c6 0x1c4c35c89a70356) (w 0x18fc2e94d0f8cd2 0x18fc49d4da3898a 0x2012513ca27114e 0x36965248263056e)) (q (w 0x369e47b863711e5 0x36a646f8437125d 0x65a6d5c637127d 0x36be0d88dad8272) (w 0x14363e2850d11f5 0x36c61d6813b179d 0x1f426d9c49d130d 0x36d6451883d168e)))) (q (q (q (w 0x20f440c808b1b5d 0x21d26d7c8a311be 0x20cc408808b0362 0x1f426dbc89911aa) (w 0x1efa6dcc92f1a4a 0x24f26ddc8a11a4a 0x156e49789390ab6 0x36f60d881b70f69)) (q (w 0x20c26dfc205075d 0x269c53481971b42 0x20fa6d0c7470e76 0x4e43b7474b8e96) (w 0x22a44a5881f1086 0x370e31a88a29b83 0x22aa6dbcbe11b6d 0x237a318c63f0c62))) (q (q (w 0x24e26e2c8951372 0xaf26e3c8a5047a 0x145a6e4c201040a 0x2fac3db4dcb83b6) (w 0x22c4144beb9b7a 0xa6c3e14dbd912a 0x4e460b47c391c2 0x7440e38813106a)) (q (w 0xb419b4dcd8356 0x374631d88409b9f 0x2e724f0cd3113c1 0x36dc4044d318362) (w 0x18d44384db790ea 0x18d44a44dd3898a 0x18bc4534dd58c76 0x37666ea88ab1baf))))) (q (q (q (q (w 0x225a6edc95d1955 0xf140fc4bd197a2 0x12742674ddd86ae 0x20fc3db88311086) (w 0x36d44824ddf8e96 0x37862ac8cd29b6b 0x373c00c4de3902e 0x18e432088a69b9f)) (q (w 0x226431d89089bcb 0x19043f24de59bca 0x18e43fe4de78fde 0x127c0ca4de98fde) (w 0x65624f8103097e 0xd1c15782b50599 0x1c42d42cd8692 0x262a25fc011001a))) (q (q (w 0x2a444814deb8846 0x1f6a548c8a1102e 0x200a6f6c1b50362 0x37be6f687dd0376) (w 0xd1c1a282bb03c5 0x366e4928d9a9be3 0x25ee06b841112f5 0x32cc61f863b11c5)) (q (w 0x40c585897b112a 0x104409c8b9a9be7 0x1fec3f587e50116 0x2f445dc4b9b8fb6) (w 0x18ec6564bb991a6 0x40c47088a51282 0x2e6e5858b9b1be6 0x25ec52f83771261)))) (q (q (q (w 0x36842a24df38116 0x36da6d0c08b0822 0x18f46904db79616 0x163c0f286c09a43) (w 0x79614d85e904fe 0x22a225fc901097d 0x12ac3d946c18956 0x150c6a184130fae)) (q (w 0x1a744a945438a82 0xabc5764901934e 0x2bb63a9832092a7 0x37de5248df582f6) (w 0x1ed2260c7cd0981 0x294652887db037e 0x37e623281bb1b25 0x37ee40084ab1295))) (q (q (w 0x2112360c6c10fc9 0x1f926fec80101ae 0x25fc31a882901ae 0x1d1c4d3873b1bfa) (w 0x1fac6598b769bfb 0x380627b881e9bff 0x380e40684f711cd 0x32b2702c07f0331)) (q (w 0x382631a8e078206 0x382e4a284f71035 0x383615782bb1b35 0x3812700ce011295) (w 0x1fc3d94e058206 0x20c2707c19716ee 0x24225a2c7c5168a 0x380c2a04e1196f6))))))) (q (q (q (q (q (q (w 0x285c1ac4d439a86 0x285e04c85f086b3 0x200447d8c2f1041 0x6dc0df87dc9c27) (w 0x275e18189d69c2b 0x1f5c4a18a631279 0x250c2a3893c94c7 0x385e31989888a8f)) (q (w 0x386646a80830f8d 0x386e3f581bb1019 0x6fc3f784e31001 0x350467185911af6) (w 0x2dec56445918a6e 0x1fec0dd881a9c3b 0x11940dd88149c3f 0x38641f94df99bf2))) (q (q (w 0x238a710c4c911aa 0x234c40688d51986 0x241c22789089c47 0x242c408890d10b2) (w 0x34d447c4e25916a 0xbfc2624d358fae 0x23e42ca86509c4f 0x11e407b465191f6)) (q (w 0x2e1207bc183030e 0x338a0c3c4e316e6 0x381a23cc2af0562 0x2dce5858cd11ba6) (w 0xaec6e9cbff155d 0x381e4178b0b068a 0x21404481451765 0x23845578c3f083a)))) (q (q (q (w 0x18d4456885111b2 0x225408186351c0e 0x1efa428cb0b105e 0x22b658587b71c12) (w 0x2c2c4018e091011 0x20fc70488a491b3 0x23640ea85171616 0x21442098411115a)) (q (w 0x374a28bc54509ee 0x18d423c834903aa 0x22546a187930206 0x214608d8b0b105e) (w 0x2dcc456847908b5 0xbfc428841311b2 0x116e27b85450a2e 0x40c0cc825d17fd))) (q (q (w 0x46c585882f1bfe 0x46c5858dfd08f3 0x238a28bc747134e 0x37f4472862b0c1a) (w 0x1cfc4b3851705ee 0x116e08d8b0b08b6 0x1ea461f8a211871 0x21463188dc28a2f)) (q (w 0x56a28bc1030a2d 0x21441df84d71796 0x26ba456c4b90c6a 0x23663d48aaf1442) (w 0x325c4d7c3bf1825 0x2c2c45688d896e7 0x18d446c48ad8206 0x2c2c08188ad1012))))) (q (q (q (q (w 0x17b41978b1c915b 0x2c76313858110ca 0x259c4c188431076 0x2c2c5db87a91472) (w 0x20a431a88231056 0x22b41a28d4b05a6 0x102427984ef09ba 0x2362456c4f708b6)) (q (w 0x37546eb4bb38206 0x108c12e87b69873 0x30e45d98803107e 0x13dc5858409115a) (w 0x40c61d48ad88b6 0x1cec3908747134e 0x18d43d64d438a8a 0x15144ea8d431052))) (q (q (w 0x22b626e8b0b115a 0x10245858c391765 0x2c2c22d84dd1a86 0x350e5bd884088b7) (w 0x116c4218dc39616 0x334222dc8ad05ee 0x1edc1a382ff1782 0x116c0d58e15036a)) (q (w 0xabc62b445b8236 0x75409387930072 0x1d45ff82f705fe 0x35c0cc8dff08f2) (w 0xe608d8b0b0206 0x2c2c01c8dfd105d 0x1d1c35089a70236 0x262201cc45b0a82)))) (q (q (q (w 0x123c1b88b1f10a2 0x1d42a0873b0e42 0x269c58581030332 0xe422d85410e8e) (w 0x20a431a89888073 0xe622d8b0b0072 0x259c3d385e10c4d 0xa6413c44798f52)) (q (w 0x2dac41e85b112d6 0x291c33d839306e2 0x286c30a8617177a 0x102420b841d08f2) (w 0x28e4510873b0a7a 0x1ea44bf882f0eda 0x20fc2938adb176e 0x20a431a88430ec6))) (q (q (w 0x1edc4158823106e 0xe40d58e15036a 0x12e408d8b0b08b6 0x22c6b98a5e8073) (w 0x236213cc1b511ce 0xe4e4c582998812 0x6d408182791baa 0x2c2c01c88ab108a)) (q (w 0x22540c388d48073 0x6d45858392830f 0x278465681870206 0xe40da81031616) (w 0x2ffc671897c830f 0xa6c282445b9616 0x138c6bd8d9d120e 0x25ec4a0453d8c86)))))) (q (q (q (q (q (w 0x185624f81b511c6 0x2c2c6568cb3187d 0x22544bd88a48c2f 0x61c486467b8c76) (w 0x137428b4187832a 0x2c2c0c345179312 0xe624f8039036a 0x61e24f81b50a2d)) (q (w 0x37ca28bc37714bd 0x78a456c49f036a 0xd14157826b1b32 0x1c8461d48d9868e) (w 0x1a4c3c88785134e 0x25ae08186590c16 0x2f522f7c2050bdd 0x289c0c3497d8b86))) (q (q (w 0x17bc58b897c9877 0x9744fc8e2698af 0x61c0ea863b0a12 0x315c22d86151736) (w 0x46c585826f1876 0xe4081849f036a 0x42c5118b848073 0x32b444a88d511c6)) (q (w 0x6d458580391bca 0xe9201cc103093e 0xefc609845b9646 0x2c5c0c38a271447) (w 0x37941c94b9b84de 0x2c2c01c8b9b9736 0xe6081849f036a 0x32b424f804504f1)))) (q (q (q (w 0x11608181b50c66 0x238c499808b0a2d 0x6d413c81870c5e 0x2fa46f84279893e) (w 0x5ec28bc75305fe 0x169c2d6856f0b8e 0x36ac4a44be9877e 0x33f60c38cb399fa)) (q (w 0x46c29b8b1717d2 0x2fa6585803904f2 0x2fa4651cca319f9 0xe4a5f4cb0b04f2) (w 0x2fa40228cfd8c66 0x40c24f81b51616 0x5ec28b832097d3 0x2f7a28bca490bde))) (q (q (w 0x2ddc61e86ab0bee 0x23940bd83230266 0x23744708a49193e 0x185424f81b5115a) (w 0x35bc4bd8938915b 0x18540c38637115a 0x2c2c28b849f036a 0x14dc08d803917d2)) (q (w 0x3040638d2e915b 0xbfc6b18347057a 0x2c5c64f85ad0ea6 0x98a063ca49077e) (w 0x25ee524817b10de 0xba42ea8d190641 0x25ec10288d919aa 0x9bc28b88ad018e))))) (q (q (q (q (w 0xe45f4811b0a6e 0xd1c0c08df08a2f 0x1d4c17f886f0572 0x17bc0bd83210646) (w 0x7540b748ad9492 0x9441a38319057a 0xc8419182ff1ac6 0x292464f817b097e)) (q (w 0x5ec2ea8d1891b3 0x137419283230cb6 0x12f461f89890266 0x145c456819511b2) (w 0x9bc01c8be91492 0x6d408d8b0b0a6e 0x2daa01cc103093e 0x214449f45178812))) (q (q (w 0xb8c01c45d58c62 0x318451383928c63 0x6d458582790c62 0x18c658b8103093e) (w 0x18c44f083930089 0x40c24f81b51616 0x185433d81868c63 0x6d41378c3b12fa)) (q (w 0x65446a4187893e 0x6d40c38de5195a 0x18c458b8b9b0206 0x40c24f81b51616) (w 0x1120c3c03903fe 0xb8c651404584f2 0x6d4585804519fa 0x11601c8103093e)))) (q (q (q (w 0x348c191836d12c5 0x147213cc15d0a12 0x216445a89070042 0x5cc0ca82790f8e) (w 0xd1c15a82b703c6 0x61c1868045068a 0x14dc24f80390606 0x860da811b1616)) (q (w 0x236a01cc4111315 0x14f4689404583aa 0x61e2a285411af6 0x36d20cac1d51781) (w 0x4e44c7453d9616 0x387402a461589ee 0x370449e463190e2 0x214603f8aae8cf7))) (q (q (w 0x104c3ea48b58f8a 0x16544cb48d591c6 0x350447a88f11872 0x250246cc8fb11f2) (w 0x380a4b1c94516f6 0x263e2a085450822 0x35fa4f0c08b1961 0x261c3168a0109ee)) (q (w 0x205a5cdc7a912ce 0x24fa5efca0112f2 0x258a5f4c8ab047a 0x2e6e2a08e011736) (w 0x1e5c17c84ef1639 0x262420483d30f0a 0x18344c5897f130e 0x350447888d90c5e)))))))) (q (q (q (q (q (q (q (w 0x2154458889711f2 0x2c2c29b88f711f6 0x236601081b50236 0x24f45818afd1285) (w 0x22a44a58947126a 0x30e625588f895fb 0x104c70081950fad 0x30ee472898b1312)) (q (w 0x250a437c2c910dd 0x25e448f4c3d92c6 0x366c02a817b050e 0x34244bc4ca38592) (w 0x32c63eb89910fa6 0x247c67ec62f132d 0x5ec5648871050e 0x344e1648d9b00aa))) (q (q (w 0xd1419182b702f5 0x23a462f880f02ba 0x1e0c17b88f509ee 0x18bc4c389971312) (w 0x23ec47788f10b2a 0x6d458588f711f2 0x8461c88d90042 0x23be4d587d691b3)) (q (w 0x29124d5c97f15c1 0xb8c4564ae18bde 0x2d345ae859e915b 0x2edc11e855909ba) (w 0x289c44b88f31312 0x17bc47888ad12fa 0x14dc13788f7162e 0x840da811b1616)))) (q (q (q (w 0x46c29b8d4111b2 0x9601283ae9adf 0x1efa6ccc5831355 0x22a445088a519f2) (w 0x36ae31d803899f3 0x23dc47a889711a6 0x370659d80f89b6b 0x2b246cd8dab0989)) (q (w 0x2c2c6da4dab8f26 0x35bc01081b51872 0x84427886b69b6b 0x1142bd8579101e) (w 0x105c66987c50bc2 0x10745a687510846 0x1ea44c589890ab2 0x23d444b88f3176e))) (q (q (w 0x289c47688f711e2 0x374e67f8898882f 0x304c02283bf02b1 0x10242118c970f8a) (w 0x225c20b863b1316 0x2c5c0da88f711ea 0x36d461c83e704de 0x1166b780211616)) (q (w 0x23d44698da70071 0x14ec1d38c368073 0x234c01c858313c2 0x2c2c47c88f111ea) (w 0x840da8c39162e 0x369c6cc40399ade 0x14ee47888f511f2 0x97415a80c702b1))))) (q (q (q (q (w 0xd1414984cf0f8a 0x29124f0c8f504de 0x327c4f082ff0606 0x14ec54586cc93c3) (w 0x23d42c189e110de 0x9bc58588f911e2 0x35bc02280391872 0x860da802111b2)) (q (w 0xbfc181819519a1 0xbe450d8b1c8073 0x1e143cb8dc31082 0x25fc20484f309de) (w 0x2c2c41d818b1312 0x211431a88231056 0x8442184ab1052 0x38543b187b6808b))) (q (q (w 0x8408d80450356 0x193c19781f6808b 0x13bc3cb8b8b116e 0x25fc17d82f9083a) (w 0x286c5bd818b1312 0x18d441b88231056 0x210442184ab108a 0xd1a197c83f1616)) (q (w 0x37bc70a87b70072 0x46c022832f0356 0x334a01cc0211052 0x315c41e8aa116ba) (w 0x11641d882904de 0x7dc14b8b4b109d 0x183c30882fb0de2 0x265c20e89ab0c16)))) (q (q (q (w 0xf4c022883f0b06 0x20ac0c5898909ba 0x12ac01c88371046 0x2edc5a6830f0ece) (w 0x2c2c41488410c76 0x1c6c01088431076 0x182c62e883e852f 0x26ac4c38cd10b06)) (q (w 0xa5c17b82ff0606 0x12ac41d88410c76 0x2c2c41480391086 0x108c41f40398042) (w 0x75416487b71a96 0x5741a383450646 0x151441984f71006 0x1eb44ea87831312))) (q (q (w 0x265a14bc8410c5e 0x1c6c14b432f9436 0x211401c8b0b1a9a 0x12ac6a144ef8042) (w 0x211427782f71086 0x1cea277c0211616 0x20bc208854504ee 0xc640b78831018e)) (q (w 0x25ec190832304a2 0x97415782b510ee 0x210c2c184cf0f6e 0x21041a282931072) (w 0x22b441f83470356 0x14dc08d803909de 0x3534010883b04de 0x366441f42778042)))))) (q (q (q (q (q (w 0x20ec42088ad0c6e 0x33442558c9f107a 0xbdc17f83031086 0x8401c84ef04ee) (w 0x2c2c29b826f0236 0xe613582bc8043 0x185a13bc1d10685 0x2d121a1cb0b0726)) (q (w 0x36da277cb0b17a2 0x194c2f344f397fe 0x2c2c4c2867a8a77 0x8e01181e48c2f) (w 0x250c7008d290fad 0x194e2c18b2683cb 0x1fb46a08c231731 0x1cec3578197028e))) (q (q (w 0x6dc03f897f0f5a 0x1f9440087b30c6a 0x14dc3f987df0fce 0x2a9a43bc0211616) (w 0x2dcc5b448b7806a 0x1abc2048abb09de 0x1eb44c589890e76 0x2c2c29b826f12fe)) (q (w 0x36b246ccdd917d6 0x22a43eb881f00fe 0x2fac58584ef093a 0x2e3c46c86b112f7) (w 0x21dc58b8dd91616 0x262427b87da90ef 0x200438d825d1a82 0x376464e8b0b0a6e)))) (q (q (q (w 0x205a43bc02110ee 0x228449b892f0c2a 0x8942af46159262 0x341a46cc9411272) (w 0x183461849858b62 0x24c449b8933125e 0x17e62fc894893c3 0xf442dc844b10c9)) (q (w 0x273c302862705aa 0x18345bd8ccf19a6 0x1ff43ff823d0ab2 0x1fe43fb87ed1a82) (w 0x1f7c3f387e51002 0x2ba45a6897f0f0a 0xbd258ec5d5176e 0xe8c5d1813101be))) (q (q (w 0x1eec1b383990742 0x65a06fcc1f0ada 0x32c403f8653196a 0xd645aa80df0c2a) (w 0x2da407d84091576 0x25ec1a1818b1312 0x1cec1378beb09de 0x1abc4bf87850ece)) (q (w 0x2c745c786170f5a 0x175429b8b0b0042 0x21dc58e8c9d10ee 0x37e0108b0b0a6e) (w 0x7442ed8d4b0695 0x20fc6a689968263 0x1f744218a1b0262 0x210442286350042))))) (q (q (q (q (w 0x37c414883b1616 0xcc404888428263 0x2104098880309ee 0x2c2c06f8829108a) (w 0x2c2c29b8c2681bf 0x18343f2863505ee 0xc143ff88010ffa 0x8a06fc0df0042)) (q (w 0x65c13f8147028a 0x1fc14d8423155e 0x8e3d686af036e 0x97414989570f65) (w 0x17bc2324131868a 0x4c40a2c2ff0606 0x1fe411e86b90dae 0x1f943fe8c570c76))) (q (q (w 0x84585826f0fba 0x1d9c329414781be 0x18ec3ff897f0fee 0x2c2c12e87b30ffa) (w 0x2b1c0a387fb0fca 0x194c011418b8042 0x25fc35c87670dae 0x14244b287f88047)) (q (w 0x8c3f28de70c7e 0x1ffc23281950f66 0x1fec0c582ff0606 0x1f9c3ee87e5028e) (w 0x37c0108b0b158e 0x14dc0a28df08047 0x516010802301be 0x51e1df83a51825)))) (q (q (q (w 0x15ec06882c10f31 0x8f42ac8bbb0e1a 0x2c5c2c181470ff2 0x22c04287eb0fee) (w 0x1abc3a8819700ea 0x30fc3d687a90fde 0x1ff431d87ff079a 0x1f7c3f98b0b04de)) (q (w 0x1f6c09c8ded0fce 0x1fec3f287dd0046 0x133a068c021028a 0x76c46d41458536) (w 0x238c0458a0c8317 0x28321a1c9411266 0x229445088951b7a 0x225a1a1c3430c76))) (q (q (w 0x51c472435998b6 0x1abc0cb80750116 0x18ec09c890b0f5a 0x22a44a3881f1ab2) (w 0x9bc58b8b0b0046 0x1fc0ed87d68747 0x207c09c8197068e 0x289c3d686af1152)) (q (w 0xc140118b0b0746 0x12746d043a381a2 0x207447b88e30272 0xe96585863b1282) (w 0x104424e8a6b0685 0xe944528895112e 0x2ee468783468687 0xe9658587ad0d5e))))))) (q (q (q (q (q (q (w 0x119c4a8894f0ded 0x25e420e80850b06 0xefc4d488751522 0x4240838c971826) (w 0x15a41c9840907a6 0x1e1424e89891316 0x1d443d686af12fe 0x13ba2edc26f0f52)) (q (w 0x2dcc44c418b8316 0x26244c58cff0812 0xe940c5849d0bb6 0x2c2c29b87ad0d5e) (w 0xd0a1d2c26f162e 0x315c1d28de51446 0xc1401180df04de 0xd0e58b83a301a2))) (q (q (w 0x2ab41d2c5590dcd 0x13cc46a81970266 0x13ce5858daf17fe 0x4e440e83a51031) (w 0x2d421d2c133155a 0x1f3c3ea83a7047a 0x1d403f84030fa2 0x21d41d281968bb7)) (q (w 0xe965138b0b0bb6 0x13c403f841f1ae1 0x212c44888090f7e 0x137458584f3074a) (w 0x15a464e83d30812 0x62c24e89891316 0x1e143578b4d15d2 0x289c4bf87ad176e)))) (q (q (q (w 0x37c58583a30686 0x1c6c06883050046 0x1120c5c0d1060a 0x2d346a6898909ba) (w 0x20a4420863b176e 0x1160c58b0b01be 0xc3c3b386531085 0x11441d8841107e)) (q (w 0x20a464e87b717d6 0x8c06883050316 0x843ff40239616 0x263c7058988808b) (w 0x241a068c97f0e76 0x248c4a0881b079a 0x35c206fc8c510ce 0x1f5a0c5c07f0832))) (q (q (w 0x23e424a818b193a 0x74c3d6838d0d5e 0x380440f862f1312 0x23344368929128e) (w 0xc145858b8f1296 0x2e3c40f4045808a 0x1140d887ff060a 0x1dfc23240458042)) (q (w 0x4cc11d8c5f056e 0x194c0cb827d0ff6 0x1ae43b386af0dae 0x1fc317897f0f5a) (w 0x75414987b30ffa 0x8c5858347068a 0x1fb20c5c0210fee 0x1ff431789891a02))))) (q (q (q (q (w 0x14dc0c587db09ee 0x11401088011616 0x18bc3068c268317 0x11458585370ffa) (w 0x840c582f71002 0xc0c0ca84648317 0x37b43d9834705fe 0x840c581ab036e)) (q (w 0x1c7427b8c768317 0x27a437e86f90dfe 0xc3e5da8344832b 0x1cec5b4850d11a5) (w 0x7bc2d6434392fe 0xefc5d080eb1796 0x137455d8409143a 0xe8e29b89891316))) (q (q (w 0x23ec1df8c371635 0x12740ac880f0b2a 0x25fc3cb83430746 0x2b24317887082b3) (w 0xe964e2827c8747 0x4cc1d2807f06c5 0x358c191823b0526 0x5641d182c91562)) (q (w 0x11458b8b8f1616 0xc146e5802318be 0x20546c941598316 0x12744c484f706c7) (w 0x21bc6598871148a 0x2c2c1378c5f02b2 0x8c0c58305171e 0x108c7054159808a)))) (q (q (q (w 0x1e144c4898b1962 0x300c47d43cd92fe 0x12743e288f5101e 0x32741e9c537079a) (w 0x62c1828b8f1616 0xd1220fc159008a 0x9245364495857a 0x327424a44f1868a)) (q (w 0x56420f8cb309e2 0x62c182802304de 0x2b2c26d4159962e 0x4cc47183bf09ae) (w 0x269c53481971a4a 0x1fc2a087470e76 0x207449987d509ee 0x32cc31985370c5e))) (q (q (w 0x239c6c6873a883f 0x107c49b87d916d2 0x18bc47d441f893a 0x2b9a20fc41f11ee) (w 0x13ce0c58159060a 0xda41de813f10d1 0x32cc630841f027f 0x2eb427983d30c66)) (q (w 0x2c2c5c78b1702b2 0x1160c58305008a 0x1120acc55f123d 0x1160c583050e36) (w 0x99432d81810649 0xd1445682bd0072 0x52a0c5c34703c6 0x18e4108804b019e)))))) (q (q (q (q (q (w 0x9fc09881970332 0x1d9c36b89a712fe 0x1fdc3ff86530ee6 0x62c15b87fb0ffa) (w 0x78c3d9817300fe 0x14dc13787df0fce 0xa4c18680211616 0x1141a381ab068a)) (q (w 0x13342d3404b8046 0x21bc15c816f0b86 0xc8c3a9831900ba 0x292462f817b0642) (w 0x372401c8cd4819f 0xd141378b17019e 0x8c022804b171e 0x1f5c62c89428263))) (q (q (w 0xefc5ff81968297 0xc942d681330892 0x9f411d81739616 0x1fc3b986d7134e) (w 0xa4c58587d70296 0x62e1a381ab068a 0x15142f3849d11e9 0x338c3b6873b0423)) (q (w 0x11241df86ad12b6 0xd1414985ad02e6 0x8420b9c3470356 0x1b544b689d50ece) (w 0x2c2c6718bff04fa 0x1b542048c328423 0x127437e827d1796 0x1f4c47a80ed00fe)))) (q (q (q (w 0x2f2c00a40df81be 0x1f1220fc4090846 0x9f42a2807f093a 0x1dcc3b886d713aa) (w 0x10245f844f38bce 0x94410880df09e6 0x62c0b9823b0b4a 0x2c5c66a8a8b0b5e)) (q (w 0x2e3c0988201056e 0xa4c585826f0096 0x1141a381ab068a 0x31c3f5404b8046) (w 0xe9418c808b02de 0x21bc11d82510266 0x212423283210646 0x76c15d82af056a))) (q (q (w 0xa4c0d5804b04ba 0x2c2c1378345068e 0x1140118a490042 0x37e3758cd48097) (w 0xbfc182830308ca 0x8c01080450096 0x2c2c6a68296808b 0x8402287dd060a)) (q (w 0x2fac02288450046 0x843ee8305171e 0xc1464e404b808a 0xadc58b80ce8263) (w 0x160c6ef4173868a 0x5cc41f883b1086 0x4c40258b8f17d6 0x8c02287dd060a))))) (q (q (q (q (w 0x2622010c26f0042 0x14dc55d85d51a82 0x1cec6ec897e8047 0x350429b8abb0a82) (w 0x2bd44d740458a6e 0x376413780450686 0x2f52022ca51162e 0x1934158804b8b5e)) (q (w 0x26d439e8a39068a 0x229c45484f70c1a 0x1043f288ab1012 0x9bc6c28a51008a) (w 0x4c658b8dd90042 0x62e6b384f71ad1 0x33ca108c9891316 0x8442a18dfb09ee))) (q (q (w 0x8464bf873b14a2 0x24fc49b8ccf1291 0x21a427b83a717d2 0x165c31383671402) (w 0x10245aa8c1f0b02 0x1e1456e84dd1c02 0x84401189891316 0x14dc6a08dd912fe)) (q (w 0x1b746c4402394a2 0x1e9435a86050c06 0x1cec17d82f9066a 0x18344da8c9b071e) (w 0x229c454855909ee 0x22ac45188a11012 0x1043f2884b113a 0x36145288ae70046)))) (q (q (q (w 0x14dc6ec81311a82 0x108c40d41318042 0x101467142978f6a 0x16444c5438f8812) (w 0x36ec44a44f399c6 0x37ac4a2450d912e 0x361401045438fb2 0x12ac32987b28abf)) (q (w 0x7944af89610eda 0x14dc1e681e58cd2 0x157c5288dd90262 0x22a4360856a8b23) (w 0x104448889d1096 0x1efc40488a7114a 0x25122eac0411156 0xa5a0a2c7d9028a))) (q (q (w 0x16422edc98b09ee 0x4c6098855f0baa 0x19122afc5db1311 0x22a4450842309ee) (w 0x18d43df8809114a 0x35fc0a245918abe 0x37641e64145928a 0x176e08b8b6e8bab)) (q (w 0x1c1c02084f70121 0x1be442689e90dfe 0x21344f486ff0662 0x387c2938e1a8c2b) (w 0x72c1a346179312 0x846a380210262 0x191667c87e48263 0x14dc6a085910289))))))))) (q (q (q (q (q (q (q (q (w 0x25d440b459194a2 0x1ad63ed881b103e 0x324065839f0085 0x32e02089aa8087) (w 0x213437e839f8b06 0x2dea360c6f50e0e 0x1c1c42689e90082 0x2e4c31646e78df2)) (q (w 0x262c3c28e010812 0xeaa37bc97f1312 0x229c45488090c1a 0x1c3602087e51156) (w 0x1c3418180450045 0xc140d580210386 0x1752011c13105ee 0x70c386802303ca))) (q (q (w 0xbdc01085370356 0x8e6ec8131060a 0x694022c05101ed 0x79626f86e7029e) (w 0xa1c02084ab130d 0x2a0423284c500aa 0xc0c18282ff05ee 0x12ae09880231bb2)) (q (w 0x2c640d1815309e5 0x1042c881e5022e 0x8c6a084ab0c8a 0xbfc17b80210a6e) (w 0x8e6ec8131060a 0x12ae0208cf10e19 0x8401181cb0ec5 0x176c6a081e489e7)))) (q (q (q (w 0x26c30b41e58396 0x2c240b081a71576 0x12ac0e58dd9022a 0xbfc01184f303ca) (w 0x14dc6a082f70042 0x18c2279c131060a 0x6940298043055e 0x35042798615011a)) (q (w 0x79425581cb0bb6 0x8417f83030046 0x4c417b83050a6e 0x31a4392885a8047) (w 0x10e08a80fb0df2 0x14e3eb808311c9 0x122098c9df0fa9 0x1262328055050e))) (q (q (w 0x1f843838d0b13d1 0xf6c16c41e58df2 0xfe608883f885b3 0xc52279c2b51c19) (w 0x10418b43158082 0xc6e020831a862f 0x1f0219fc041067d 0x1044dc45918082)) (q (w 0x161e48f85868bab 0xc230ac5311949 0x14a469841c98392 0x7060e08ad08a53) (w 0x2e9a30bc36116a9 0x19bc58d46e786c2 0x1c36338884e8cdf 0xc4a38dc0410f11))))) (q (q (q (q (w 0x19c432943138c7e 0x47e585811e8c7f 0x1afa2aec4690ab9 0x3a418c41e783ce) (w 0xeae0dd83aa8633 0x283a329c04110e9 0xcf45a346bf837e 0x16fe2b385be8ee3)) (q (w 0x36c206bc53101ad 0x1045dd41af835e 0x1e2633989768eff 0x2c32267c675099d) (w 0x14d4656452b8a56 0x14962928d2a8f33 0x3732291c5230e49 0x28dc19247258082))) (q (q (w 0x17f602085fc8f83 0x310a29ac53518d5 0x14cc64947eb8c72 0x21d60d98900902b) (w 0x389243bccb313c1 0x18e46c748ad91fe 0x14ee335853a91a7 0x3482026c0410099)) (q (w 0x10418948d58a5a 0x14be29787708627 0xcea06bc33d01ad 0x19b44d0433b85fe) (w 0x23fe3478c828ee3 0x1c923ccc33d0f31 0x364446c472583be 0x4fe1ae813e91b3)))) (q (q (q (w 0x234a1aec637199d 0xbc4191452d8a5a 0x234e01180210336 0xefc0c58caf1c05) (w 0x240626e84d7074e 0x9ec3138575123d 0xa1c1d187530c0a 0xb2411d8ac900aa)) (q (w 0xc9414982b7057e 0x1b5c62f83450646 0x259c39d87a50e8e 0x34d447243a38e7e) (w 0x104e20983f292b7 0x1d448083a30a81 0x72c0b388d30352 0x8c6a081ab0386))) (q (q (w 0x240601081c70a6e 0x62e2a2818b0a81 0xc924afc05b0e89 0x59c0d489011852) (w 0x317c469802104de 0x1d41d149018046 0x2aec2a088d30352 0x35040d581c31202)) (q (w 0x840e385370046 0x386466487c48747 0x83413d80830262 0x388c11d831d05ea) (w 0x2c5c70b8b7d12b6 0x1cec53487470dae 0x4cc29b8abb0a82 0xc842b788048263)))))) (q (q (q (q (q (w 0x5fa13dcab10b52 0x16fc03480bb0246 0x1a4c326833505f6 0x2044169860d1932) (w 0x23a425f890d1216 0x216448487c70fde 0x10141d384090992 0xbd45538035080e)) (q (w 0xadc098827b063a 0x2c5c2ef83450526 0x18cc62f88d30396 0x1cb43a386a50d3a) (w 0x259c39e8a390e76 0x240455d85410e7e 0x9bc6a081ab0386 0x67409981c70a6e))) (q (q (w 0x166401083a302c6 0xa1c0ac40698046 0xafc40285d31592 0x317c1a28321056e) (w 0x58c034886f04ae 0x150439d87a50746 0x317c48086331576 0x8c6a081c30356)) (q (w 0x840e3853704de 0x2ee1b3843c80d3 0xc8a091cd251205 0x1a4011813185d2) (w 0xba466f8aec82b3 0x1e8c091417f8d1e 0x16546848db90106 0x2aec711895b1936)))) (q (q (q (w 0x282460c41238a6e 0x81c00481231aa6 0x5fc4c4804903ca 0x150423d873b14d2) (w 0x2aec28d845f01e6 0x59c0b1815f0c66 0x187c0ac8133033a 0xbdc18182ff0682)) (q (w 0x72c0e181ab00d2 0x14dc0118d410966 0x32da034c021038e 0xc7a091c3631bf2) (w 0xac173805103de 0x137c0d281a301ee 0x1e3c4ea812302a2 0x1541438d410c56))) (q (q (w 0xbfc182820b10e2 0x841a382f70606 0x8c0348a810a6e 0x31d424f804280a3) (w 0x19ba034c11707f2 0x21c414383630b62 0x48e65985d31b36 0x56608b811503dd)) (q (w 0x238446e810f12f1 0x179c6c08930821f 0xe9c2d385af0747 0xa4c13e810f07e6) (w 0x1db44b3834512b6 0x1d0439f86d714d2 0x338c0c587470e76 0x72c0e181ab014e))))) (q (q (q (q (w 0x1d411d81c71a82 0xc9412881590352 0x1441ad8537162e 0xc8a0c5c0210046) (w 0x9440c581ef059e 0x144011835b064a 0x250c46c89308317 0x1f5c2118546887b)) (q (w 0x151e2118cb0893f 0x1a2c2f48583125d 0x10f42dfc49f0a8e 0xc8c21ec293057e) (w 0x1e943b68967068a 0x61c39d87410e7e 0x19be0a285371576 0xc9c57d80610e89))) (q (q (w 0x62c337811505e2 0x9bc29b81c71a82 0x6ac01081c30396 0x1e8234ec02300a2) (w 0x2dd422e846b06d2 0x2bec19381f1014e 0x2ba352c3fd12be 0x1a94002800b0eea)) (q (w 0x62c337869d0352 0x1440e581c30356 0x71c6a0826f0046 0xc820c5c5370042) (w 0x1db44b38345087a 0x1cec3a0873f0f4a 0x2bec6a08541028a 0x58c0e381cb0356)))) (q (q (q (w 0x8c0c581671576 0x14429b80210386 0x1a9c1a2443d84de 0x13c42c2831d03de) (w 0x57c21e8b1706b6 0x72c0c5819b02c6 0x9bc010802300a2 0x24c402689388317)) (q (w 0x113a21ec86711ea 0x1f543e587d70f72 0x151c2df829b0d6a 0x1cfc4b387410eda) (w 0x10f43fd444f828a 0x32cc1e6844f1282 0x1cb439085371a82 0x2ea41a8873b0f4a))) (q (q (w 0x59c55d8187115a 0x350465983cd0266 0x70c0d581310a6e 0x8c02881c70396) (w 0x4c60c582f70042 0x218445e856b0f99 0x2b241b18d130ac2 0x15440bd80551b36)) (q (w 0x337c024443d8646 0x59c3198abb079a 0x6ac0988145087a 0xc0c17b81cb0386) (w 0x62c0e38d4105fe 0x14dc010802300a2 0x232427088b08263 0x8943494145869a))))))) (q (q (q (q (q (q (w 0x62e3fd894311ea 0x4446a08d0d0085 0x2aec0d281a30056 0x4c41a3434d8a6e) (w 0x4446a08042887b 0x14dc0d281a3011a 0x33243d340438bb6 0x27a437c85b10c1a)) (q (w 0x1c1c38e86fd13a6 0x4cc0b1815f14b2 0x15862ed8cb30086 0x2341fc81bb0dfd) (w 0x176c0d281a31612 0x1be4664855e87f3 0x296438389d313d2 0x12740af81630266))) (q (q (w 0x57c0b1870713a6 0x5640f883268abf 0x68c584802b12be 0x15ae0b383fd034a) (w 0x1be424e8cc91311 0x57c52c870713a6 0x176c021813302c6 0x514227818a8087)) (q (w 0x1cec39f872112ce 0xf3455d8187115a 0x14dc6a082f714a2 0x9a415e41459966) (w 0x54426f80f70692 0x61e18282ff0606 0xc14028826f028a 0x8c098856b087a)))) (q (q (q (w 0x6ec3f041458042 0xfe40b1815f0dfe 0x15ac29b8abb0ac2 0x2fc1a442698bb6) (w 0x54426f81a501ee 0x8c010814504d2 0xc1417f813100a2 0x2c541b740bf887a)) (q (w 0x16ac2d785cd0bc6 0x1241d382070492 0x62c014802f1c42 0x69c67184410422) (w 0x1cb43b6896708f6 0x2408b8b1914d2 0x1d0439f845f01e6 0x4cc0af855f0e76))) (q (q (w 0x2aec28d834d0a82 0x144137818714a2 0x3504259830305ee 0xbfc30f8537060a) (w 0x4c42b58633087a 0xa601180bf0042 0x2aec02189531bf1 0xc1417f83030a6e)) (q (w 0x8c2b58633087a 0xa601081310052 0x54460882e70345 0x4c401180210052) (w 0x33ec37e4023887a 0xa63f080150e0e 0x29a43b683a304f9 0x1d1c39d87410dae))))) (q (q (q (q (w 0xa40538ce30a8a 0x16bc17881a900ea 0x5ec66a8251056e 0x99416482cf1b4a) (w 0x292419283230476 0xa4c0e581ab0046 0x14dc01081c71a82 0x95c6d283208087)) (q (w 0x1464378cd504d6 0x240c05fc70d120d 0x1cb43b684c90296 0x3ce2a0873b0e82) (w 0x84c3e28a4d0f8d 0x3ce33280f31352 0x240c483884f1215 0x26243a086390eda))) (q (q (w 0x13943da40f78a82 0x3dc4d482130f8e 0x16b41b883a701e6 0x357c014831d006e) (w 0x8bc11a85af05ea 0xa4c6e482bd19aa 0x2c5c09985371a82 0xf6c30d85188053)) (q (w 0xae43a985a70cae 0xa459682b70b86 0x6740288c9f162e 0x66c0b3816302be) (w 0x292429b826f0086 0x71c0e581c30356 0xa601183450042 0x1f5a01bc2670ea5)))) (q (q (q (w 0x1f543e287c71992 0x23d4661881a8087 0x360a079c941120e 0x262c4d482970846) (w 0xdc66e40f79312 0xc0c17f813199aa 0xa60118a490052 0xc0c17f8c9f1be9)) (q (w 0x34341a3834900a2 0x841378a490052 0x372454540298046 0xd8c69b84c4828b) (w 0x52e25f8a451592 0x14641b283e1046d 0x82432d865708ee 0x2264637853e840f))) (q (q (w 0x1cec0208897114e 0x84651385411312 0x8d640e8de31031 0x240c4848de11209) (w 0x2edc5a6823509ca 0x1d941088dd30082 0x14dc0a582070b5e 0x8461378145144e)) (q (w 0x18740208ccb0cb1 0x28246254235898a 0x259c454850d0c4e 0x1cec39f804114d2) (w 0x137430585411312 0x926104865b0cae 0x2a9c12bc1151b2d 0x143457a8d95109a)))))) (q (q (q (q (q (w 0x262439d804114d2 0xb2a134c26f0a82 0x1ebc22e8d95022a 0x9a426e84d51676) (w 0x82412485cf06de 0x8441b683fd046a 0x9bc0a28c5f056e 0x35040e581c30356)) (q (w 0xd1429b8021038e 0x9260148a270046 0x9a645282130f7d 0x196207bcde501ed) (w 0x26241b684dd0c3a 0x10407b863b0597 0x2f542d78d5f04d2 0x327c62b8dc9162e))) (q (q (w 0x9bc1a282930492 0x70c0d580290046 0x840e38d410396 0x160c26742498a6e) (w 0x22a43df829b069b 0x1041d1c8a51142 0x1efa21ec0f707f3 0x229445088a90c7e)) (q (w 0x26243a080410eda 0x10426244418a82 0x1e94026444f9b56 0x26d439d87210e5a) (w 0x22a43f288991ba6 0x224445088a71096 0x350402088a3112e 0x18fc499404d8a6e)))) (q (q (q (w 0x1db43ea8941128e 0x262422fc7410c76 0x262a23dc0410a82 0xefc671854508be) (w 0x3dc23d84dd09ae 0x9bc62b83a30082 0x163c631445f8046 0x1afc12d85b30b1a)) (q (w 0x131414d8ced099e 0x227445487bf0fca 0x229444888a71096 0x3da23dc0411146) (w 0xb2e513847b0596 0x8d2259c5ef0989 0xb2c2f7814b06da 0x92417b830305fe))) (q (q (w 0xa4011845f144e 0x35040e581c30356 0x8d629b8021038e 0x287407c85c503f1) (w 0x11040b2816109ba 0x7e65138201087a 0xbd45538035071d 0x262c0b084dd1b82)) (q (w 0x7e41fc80f71312 0xa4011826f144e 0x35040e581c30356 0x6740cd8537038e) (w 0x16b201ac021046a 0x3e417a82191bba 0x113a0fcc201162e 0x7e424a4147828e))))) (q (q (q (q (w 0x3dc0b2816104a6 0x6ac014826f07f2 0x71c6a081cb0386 0x8411a819b0a6e) (w 0xd60118035193e 0x36cc2ad8b5919a5 0xe8c4c8860b0b5e 0xf9c32c865b082e)) (q (w 0x13744b38b4d19c6 0x26243d48bb71316 0xa40118a2708f6 0x71c6a081cb0356) (w 0xc0c17b85370042 0x3da0fcc03505fe 0x13140f98041028e 0xc0c17f81f9193e))) (q (q (w 0xa4011826f006a 0x35040e581c30356 0x8d40ce8537038e 0x51e57380358042) (w 0x6ac0a582111ac5 0x71c6a081cb0386 0x315c51380210a6e 0xd462f802904de)) (q (w 0x1a0a5c1470046 0x262455384dd143e 0x131407c804105ea 0x19643a48d5a81f3) (w 0x26920fcc209146a 0x3654286889514d2 0x224c3df884d03f2 0x186c6ca87ae8413)))) (q (q (q (w 0x19643a481fd03f2 0x1044c484dd143a 0x5940b080f90412 0x35040e581ab0296) (w 0x8d40cd8537038e 0x9bc62b8a270042 0x8c01a8c5f0052 0x2cf46d940f9828e)) (q (w 0x13742f78055148a 0xbfc25980411312 0x289c07c82f70606 0x71c6a0803518ae) (w 0x8429b826f0356 0xd1c01ac0290046 0x1c211801481f3 0x287c6cd8011001a))) (q (q (w 0x26244c584dd13f2 0xc6a0a3ca2708f6 0x2d3466981330bf6 0x262c2f081a50d22) (w 0x8f404d86b9176e 0x113c0208db31356 0x131402a8ac90ba6 0x51c46d89531b36)) (q (w 0x51e29b8d41144e 0x1b020a5c1450691 0x37e426f82098382 0x51c0a585db12a6) (w 0xc0c17f83051a82 0x9bc51380f905ee 0xa401180210a6e 0x1b6c4c84147806a)))))))) (q (q (q (q (q (q (w 0x104227898b05da 0x52e2628ac90c76 0xd2415e85db0411 0x160c0a58df909be) (w 0x3504020863b1356 0x366c26280551592 0xbdc18182ff060a 0x9bc0a38c9f01f2)) (q (w 0xa401180210a6e 0x378437a40f9806a 0x4400680070b5e 0x2d3426e8a1f0caa) (w 0x36cc5db89890c16 0x291456485d30082 0xc0c17b84c500aa 0xd1c1828d4105fe))) (q (q (w 0x3e41378c57144e 0x14dc0118029006a 0x1f3c2d78de0828f 0x2d340df86570ec6) (w 0x36cc5db81470c16 0x2b242e984650082 0x2a042628055148a 0xbdc18182ff060a)) (q (w 0x3e462b8a27068e 0xa4011826f006a 0x101455a84068047 0xd66e48d628053) (w 0x23cc47a829b0ba9 0x51e5778d4081f3 0x31ba0a5c2b51a71 0x245463088fd1576)))) (q (q (q (w 0x17a42d888d70812 0x1e343b6870d1956 0x257448986270f0a 0x70c48c860d162e) (w 0x71c680891b0f92 0x245c4a6891d11d6 0x73c011826f0396 0x23f44418a2e8413)) (q (w 0x12c4245421191ae 0x2dd4005895e8433 0x166a11ac219088e 0x9263178a6f15d2) (w 0x2aec44184510ebd 0x1843a28af311fa 0xbc44f583270476 0x67c0cd8117022a))) (q (q (w 0x2464489855911d6 0x47403a8d7880c3 0x102417c82fb01fe 0x10043158571080e) (w 0x1a5c391837106f6 0x8641d388830f0e 0x2aec228877d0492 0x217445c881311fa)) (q (w 0x183431788eb121e 0x86648c8559123a 0x2bd43ba80a713d5 0x235c1bb82348493) (w 0x8640b38a530492 0x6ac48a855900c2 0x183431788eb0fe2 0x186489891d1232))))) (q (q (q (q (w 0x45417886c313d5 0x180a10cc19b022e 0x293c11ac6270ae6 0x131c4d6873112ce) (w 0x8d4270424988a2 0x1e7439087a512ce 0x5ea11ac4510f2e 0x154419182e915ce)) (q (w 0x23f455d82490266 0x2474306862f1222 0x3b450242539226 0x3b61f383bf014e) (w 0xfdc11b8c730e1d 0x14841d383670176 0x2ee6ab84d509b6 0x1c9c26b871315a5))) (q (q (w 0x111c22e848b08d6 0x2bc1bb80050176 0x1d459180ed11ae 0x94c0b38a53027e) (w 0x1f240e180610432 0x71c68089110396 0x2464306862f11d6 0x244c58b891b123a)) (q (w 0x2f5448a4061839e 0x21942d7825b0b72 0x13ec27c86270c9e 0x2443c2879705f2) (w 0x1041988cd716f6 0x2c5c48980611136 0x9bc48c862f0c1a 0x246c45c81c31026)))) (q (q (q (w 0x71c680885d0fe2 0x8c0e7891d11d6 0xb8c52540618412 0x3b62f7886f0177) (w 0xa4c20485810be9 0xddc2ea86150af2 0x31bc46b413f8106 0x23f46168437157e)) (q (w 0x82632c84dd0e42 0x341422e85a509b5 0xb3c104816706da 0x8bc305821905ea) (w 0xd144bc81450072 0x1d9c3b582f712ce 0x33542d7870d1382 0x71c680891b0386))) (q (q (w 0xd4489891911d6 0x245c4ae81cb129a 0x301c3864145839e 0x265c3b3860b0413) (w 0x226c020863b19ae 0x72c48b894d028a 0x23ac0e38d011236 0x5160e789131232)) (q (w 0x33541648b87040d 0x2b0a103c0ed0b86 0x4144e783750d0a 0x114427083b301fe) (w 0x217445c88fd0ae2 0x24642ac88eb121e 0x2cc210cc7a91442 0x160422385ed0856)))))) (q (q (q (w 0x195c3058627139e 0xf4409f88d70432 0x167c1ae85af074e 0x1b5c3a88b4d0e2a) (w 0x1eb43c28559047a 0x245435c87a9176e 0x315c020863b19ae 0x244c0a282071136)) (q (w 0x1f240e1826f1232 0x24443f8891b0396 0x23ac0e38d011176 0x1860308023039e) (w 0x224042845506fd 0x16340cc848d091e 0x265c313810301ae 0x246c45c8d010fe2))) (w 0x269c4bf878510ba 0x2163d48a210d72 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,95663820357678),(15,3367558182780851596774696775971870285102383138),(16,711639116379045935),(17,70375254507567),(18,1139544862251368625),(20,72543814250577859678699662),(22,16174530623),(24,1835103),(26,131953543463056),(27,1067478468093370536),(28,8855504605810728960144),(32,516155),(33,539785382037014642608442654736),(34,445706776968492761190770008203),(35,123156979982382),(36,41874333126855661303987960048020553760),(37,8670987630425534726253),(38,579421831705618406474028408864),(40,9335106446426054705290),(41,927820696128970767),(42,98967590600824),(44,16174669984),(48,725166959771762735),(50,16616688715103144019930474951534026758),(52,296752645485339545119216525174485650472992),(54,10603716638),(55,41875550224947326493763114630095437962),(61,16174768303),(66,167630585475175007237823135918098633655290810467614751),(67,247603725590029680316829155334),(72,37783396492988639789695036),(76,72845492303137862524829848),(81,16174669991),(93,1085490667579605088),(95,911196412506542171149054984240),(99,76473413586246998733209768),(101,316949526759136088445914931256),(102,123705729695894),(103,5132046385134016889819271919812764),(104,343044506874742172981897534604898587885600),(105,7505328437694192634765444486185044),(106,34760011924705551143452694),(109,126033542186047456325828627),(111,1139513522478547117),(114,873796744135131270),(117,120960977551507),(118,76473450475234293961834592),(120,114852565094406981989916701),(121,4868318093885768800087791674589210),(122,1085495068646301872),(123,326707297479900530979896298887214130511904),(124,747788327911010132292324696078),(133,12618090910408166268950),(135,113648325283765460423868494),(143,9298172425882526007359),(145,7707939643711617656605253402067041),(148,102816753787053),(152,9335079424828827402408),(159,32704823770828254429652385815063218008570221420561),(163,15033696345),(165,11342708881),(170,842259452384034902),(172,873792346625597578),(173,707150362641645626),(182,837756402579759239),(184,65893320073950822701056135),(185,76473450263543120370319516),(187,111526874991467631013445646),(189,1026923531391565992),(190,2535600816705940878192147867844633),(191,72846451443770898490196136),(194,66498447125093785481150608),(195,594267742965128537444795523216),(197,113648325283735774079877176),(199,2332702436106670082195404007612430),(202,63143441561285570957349410247212474465),(208,1974447),(215,279806791001833873330267201553),(224,87421711687819),(228,1139498127167578203),(233,316949525873647335811534274592),(235,123709823778973),(238,9335137992516986142927),(242,41873765155004809406646418857875931168),(243,247605539200129040543652315146),(246,52896666536813259746492494),(247,873792345753075846),(248,873796743799586950),(249,124806650757288),(251,14905419600110310195234),(252,9335137989217176010933),(253,873793445264703622),(254,873797843311214726),(260,111230510555992018222112816),(261,107214464712872),(264,37222805957337297256416767353769615374),(265,279807093454717274161278091281),(266,1324114368224616454),(270,32644945066125572801159182),(274,1135039055613829232),(275,7302553858654636807934968194465862),(276,284383374490721734512147088713562060227569061898690594),(278,264948790594866604011866636302),(282,63307079749779829732696801790657232983),(283,1085497267870892232),(287,101166815207591),(288,10994736881380184383498),(291,121506236194840),(292,1427413770607943779546674611591988492005728282),(295,71031550036293416108949663),(298,1053944579064430763),(299,828761848379859091),(300,1053944578930204810),(302,12349317265),(303,16913309813),(304,4103505916690493054526937070523963172245274690),(305,1139542662825017516),(308,39880612758293131288223917202844549152),(312,8620303888645783627377463232553007),(313,423372453121941519),(315,101166882201753),(316,139102919286941),(317,8670987630975156306088),(323,1135006073687965813),(331,8855139796093801996316),(332,281775069933156337374108208896038387572758),(338,20106906153539448792683014741570084893),(345,240188176162233725026115518486),(348,139104396075228),(355,1378133375302656018),(358,10738606200),(360,101716638163114),(364,128657693171867),(365,123709554950225),(366,986403777853776011),(368,1139542662825058485),(369,1974441),(377,101716705271910),(391,101166748065926),(392,76171219020326789786992841),(393,11585037196439035723823),(394,11585104750433446281242),(395,11585104750433446215706),(396,828758000223346835),(397,11585104749883086422042),(407,343030880583976311155369050232444842131486),(411,1135039062526509102),(412,101716705271928),(413,102816485335207),(415,213859239837726),(417,41874860429884020550038003308219056160),(422,2454451367624149564053492215316497),(423,2028466290842674116885172300431366),(428,12483256406),(429,1135039063264878779),(430,316947410622438425180424880170),(433,810742502202245148),(446,12027664488512367419398),(449,936862535504167106),(450,1139543212648308955),(453,20771641892938202267211529747220021296),(455,8855328947281171587153),(456,1026922431611502712),(457,281775069933163766827769571109376727703574),(458,68916852324294334302339214),(461,9335137988668561154249),(462,132506990485680),(463,2596450523211174918477959016177720),(466,1906700021816972425492386522808334),(468,2028466291749516073564784185065478),(469,309521584107469920160161439769),(471,1139544862251368620),(474,12175256455500821782538),(475,95668316872750),(477,1085496717980852429),(483,8707921672962785788108),(484,1053955576194228362),(485,1053962173263995018),(486,343044505860591982238371164280938444603424),(487,2535603292888472296341775027773457),(489,343044505860591982238371272368979171590176),(491,1026942225639629000),(492,12349464745),(495,1135037413930541228),(497,9298244509318241452204),(502,2332742054721694262400277683683342),(504,123615100178952994481725446),(510,14698438810),(518,130305953980587),(521,100948885029553636389298190),(527,512568232405135836324976926801),(532,14630510679),(535,68917073685218818488672398),(536,1085495067438088337),(538,68917073725751215135105169),(539,103367400792108542938767439),(545,70729023428980979902275750),(546,87421510377614),(548,8043694749677467713692),(550,2332724719933924086383570313297926),(551,326705303637966283191929257871357973823520),(553,103367400738063698075312153),(555,648584320193388559),(556,12470404365078758055954),(557,129207784562827),(558,14228807826),(560,1139541006108000368),(562,810742502202212376),(567,119310971953354),(569,134704738664600),(572,174245343525708220801790931112325288697918),(575,70730204205267426326708425),(580,299616552193190518950048956448),(591,326709955083954137921727935107420544958496),(597,76169189527162169223274552),(600,12655015937498684342354),(603,123709823770769),(605,1013429227063165089),(606,15705260155),(607,981883686357368922),(608,810742502202146832),(609,9298244509318241714379),(610,837768498281513018),(615,279805884528897659532103385105),(620,9335133493865228107948),(623,87971601817747),(624,12618090910408166268998),(628,2596450515049966220705705782091790),(631,47523673768733227501240772875176378399),(632,76171182131347188388135085),(633,98967925956720),(634,123314123386407213708361757),(642,2535581007247682065363910395166737),(648,8412728729037172129949),(650,9335115476167445512386),(651,1058466322848464977),(654,106389641527148872540094481),(657,2596433184796295188168745448374294),(658,871582327928887973896339587089),(659,36876406899306595483246654),(660,10551974491763392094230),(661,100953939423923432374001678),(662,57491443542417847953778846112267059206),(663,86441553675605619815735313),(666,316949525209420400981277098001),(669,61147023406922231373257586619848196130),(670,47524647472956074956047890093449797664),(673,343044505617163451704368167410145482489888),(675,931007080724327424217991282769),(686,8855450582408893153424),(689,29922832695026112912244742),(692,1693423836756484184),(693,120409073909919),(696,12618581872587074895894),(702,936862533691826311),(703,70730204065589858589425678),(707,98967926202470),(712,11585118278274758623261),(714,138546586230870),(715,15638003880),(733,76171182131347189729787994),(734,2596457951153642103683162443218986),(736,309521584070553927758970847288),(740,579422437386288075773136437442),(745,1053941280395296874),(746,11142315338119512449038),(747,1135039063399416012),(748,1080994218401956012),(749,87971601719431),(750,1135039063399170220),(759,16980517037),(764,1134975283670835283),(766,63145348290971402350547985950191345693),(767,463042471359269038271310643263),(777,7651336297),(778,12322888959833724805134),(779,120410483581133),(780,7545972485668694533214476157222994),(782,16443408564),(784,15637995688),(785,101716503920686),(786,124525262923408076350095440),(792,623976187808150934638456979512),(793,16913219707),(802,594267439516053382294871162936),(804,109412288162616967747461162),(808,114857250598930749898539068),(809,708167594684214036332414230542),(819,102816082665619),(820,1909596618937319486),(827,14905550244087023403104),(828,14351864145614343323654),(829,777502515631768517173306130479),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,1058466322915647503),(836,20771479611374824904953459660200058906),(837,13577366650333239574576),(838,8412728729038447247554),(839,16175112368),(840,3547451),(841,113643749955257344492765209),(844,3481873),(845,3514641),(847,30225248653401504820248600),(848,3547417),(849,579418202788175088563102662694),(855,3514655),(856,1292603469987561534),(857,14647165183078376472610),(859,247614002861602096447494873094),(860,1945625415956283454),(861,13909394530112350470186),(862,990912328437547147),(863,299616552525231895232242720785),(864,39880612763253959754224750557202677816),(866,3350823),(867,2777395),(870,1441849),(873,3481903),(875,3547439),(881,3350841),(882,267427390867306544109615136794),(883,129206576603341),(884,1026919682966675598),(885,130304678764717),(886,8301953677456122576942),(887,104575551798932480008347677),(888,14942313105852063088706),(889,711649014735487006),(890,80273610948710),(891,2810221956462750580628123933592482482980585504),(892,80273610948722),(893,1058448728514674830),(894,1080944184179867760),(896,1010196855158188369478356107330),(897,8265136760399987286172),(898,12064467880474358923270),(899,80273610948728),(900,72846082598962516693745837),(902,13577348635934797389872),(904,299615645461932319828399562769),(905,3481935),(906,3514703),(908,2454451367624149555046293497446417),(909,32340979549718945017839630),(910,1053922586415644778),(912,3383639),(914,86444136643141245315014673),(916,3514711),(918,3383643),(919,9335137998014477091017),(921,990912328773484690),(922,3514715),(924,16443400371),(929,13023964328121953026096),(932,139104395952333),(933,8855148803289835233310),(934,13873055027051705081944),(935,9297857146967152361567),(936,3449191),(937,1026919682631098536),(938,14056981996249687916592),(940,5866762749257175728218),(941,68917073748282960992862402),(943,264948790558054204299589271594),(945,16174547089),(946,130307833077937),(948,37783101309053563100954672),(950,3481969),(951,94905289007684416478355482),(952,37783101309054662612598832),(955,68917073748282960456048834),(956,68917073739274111799541920),(959,38690127656592922642825242),(961,4612122917624927993888),(964,299616551934922587820161171488),(965,1482912),(969,927840490828922958),(970,2454458798286921186300601679102022),(972,38690127589032329954451478),(973,2596457950851484377201857268244509),(977,2170458015767001613512579800506382),(978,3383667),(979,316950433490448338457727828030),(980,1891582220427837502),(981,842270998262947987),(982,1927611017446801470),(983,8634067138824843673804),(984,76171219020332837100937416),(989,76171219020332837100945608),(992,8154375214119725023388),(993,8855364976073895190575),(1013,19276138641317083673341247239772938254),(1018,102266259095598),(1029,1026942225639678146),(1034,67962582269071984779177599206112337934),(1042,123709018079325),(1060,1026923531391606929),(1064,2596450515049043815948025893928977),(1065,927821796849270862),(1067,1085491220020134095),(1069,981864992377716826),(1071,7158124917955404873866),(1073,14056963983500848717912),(1074,2454431560583041301546289728946210),(1076,120960977633482),(1077,1053937981860438171),(1079,128655411290286),(1080,1135006073687965820),(1081,981870484633411611),(1082,71946372038738822674740844661039046670),(1083,940910601039015798631595556924),(1089,8265123242997524987979),(1110,7160314584412432151217942154641471),(1114,23928700374643535641595752889813557270),(1115,109413085282471),(1119,65893357053015609914392722),(1120,65893357053008462954512522),(1130,12765628834750780792858),(1132,916151800253308189284718403634),(1143,2920964116040508360546514882527263),(1151,8892326058356624605360),(1190,8264925050529462878257),(1191,196819561537603),(1192,196819561537571),(1193,11611136145),(1194,113813011112078),(1195,91276186993368266130579473),(1196,3383655),(1198,123152886472800),(1201,623994319813625056978570559544),(1203,3449209),(1204,3088753),(1205,23112448020375364287720309363034650625199646695449),(1206,3383599),(1207,42041582015113887117391614792538095810),(1208,12765561280205473407007),(1209,299616552599050415966396022834),(1212,13872496542763753201752),(1214,76473450479738993033724076),(1215,1860057023036244030),(1216,68916409543866678024216671),(1217,138549069258782),(1218,8633639242977797611629),(1219,316949526759190131641443401784),(1220,316949525873647335812071145504),(1221,316949525873647333612511019040),(1222,36574286196931022469922886),(1225,3481959),(1226,1540282755446235158),(1227,302093943871829718097587798078),(1228,1058466873409683663),(1229,1026940026280878283),(1230,68916778559838786648817806),(1231,13614246624932997447722),(1233,316949526463988183266025259056),(1235,3547423),(1237,316949526759136088445914955832),(1238,34760011924706101771681818),(1239,71032730817082911062605962),(1240,15839617219),(1241,106389641527148872540037137),(1243,86441553765684210439553055),(1245,747772005199160331514836926478),(1246,16443400338),(1247,8265123215508995563547),(1248,316949224232551299505336025136),(1249,309521583996834513706558095408),(1251,2454451367623817491130021256298518),(1252,123705729663118),(1253,1139543212648366288),(1254,68917073743779359821660314),(1255,316949526574718189504146587710),(1256,1085491219751624864),(1257,80273610948694),(1258,3514721),(1259,16174620832),(1260,1085491219751575712),(1261,1906744597028558015456429025345550),(1262,14631026783),(1265,3416379),(1266,2580767),(1267,113643491624267574021652505),(1268,1134987379708313724),(1269,1008886590141939808),(1270,594245071879327059109264850984),(1271,14564253830),(1272,76472970819351584162988192),(1273,9335079445721024839833),(1274,9335079445721964413122),(1275,309521584070648513799190675530),(1276,139102986281120),(1277,1139531116141191322),(1278,111829918476951087208980530),(1279,103367622207080622914215958),(1281,111829918476951087208980562),(1282,67705712620638843091812430),(1283,1058466873409741007),(1285,302092432677621179267322363974),(1288,8412728724089973891266),(1289,138549069316191),(1290,13825720415),(1291,596758433196655324194147631256),(1292,15369715807),(1293,1134993975368638494),(1294,14765744323),(1295,16980418780),(1296,3449175),(1297,8670987648569691291822),(1298,1906764406486890646808698917437462),(1299,15704998011),(1300,2596448045819238029366477877346326),(1301,76472675612895760893886644),(1302,114852565094406981922816029),(1304,302093943170767868855451107360),(1305,11745468576),(1306,9335079443522806939842),(1308,3416445),(1309,932341340804694166),(1310,8633913992245169733770),(1311,1135006074023149614),(1312,2089306092920087586909012038434833),(1313,554643081282546271281826218016),(1314,98967590600790),(1315,14315123807345938333762),(1316,2072805),(1317,1008905284121591904),(1319,3449203),(1321,986391133402873998),(1322,113812541137055),(1323,67706745750898610778406958),(1325,1058448728581857446),(1326,8892357587952331268290),(1327,217903743633626957657296543758),(1328,16174743727),(1329,39881586313959245351701369235456884768),(1330,1085491219147604166),(1331,128653464461342),(1332,3383631),(1334,9298240006267967250602),(1335,3416411),(1336,302084875895047835114516561946),(1337,711654509138894875),(1338,1134993976173994014),(1339,2744607),(1340,198094285153421644000561152017),(1341,16913268865),(1342,123155906568222),(1343,16107962497),(1344,16174653600),(1345,95668115595310),(1346,62871780463815627174445190),(1347,13423403142),(1348,15369224287),(1349,1139542662825017521),(1350,1139542662825050292),(1351,837756402310529047),(1353,1843353),(1354,120411087610010),(1355,13087522911),(1356,8892344067255361183910),(1357,13208413754460270542886),(1358,981864992377716831),(1359,10604183647),(1360,1053929181136314398),(1361,8634085096041432768608),(1362,15033442406),(1363,95668787273862),(1364,76171219033846932370194600),(1365,11745435790),(1366,837756402579324955),(1367,316949525762822723192563613710),(1368,12550840490),(1369,132505715417264),(1371,15680673785351567638576),(1372,936862535235526815),(1373,1135030266030686301),(1374,98967590600806),(1375,1080987070167130256),(1376,123709823778975),(1377,1010195646379969729036085166146),(1378,3383659),(1379,1286297),(1380,98967590600818),(1382,13392912720395093475376),(1383,8458307069008099142036405556232234),(1386,2028404384168011861222355525255174),(1387,13614246624932997644330),(1388,14056968482702026883146),(1389,1909594969065898043),(1391,113643749955256794804297784),(1392,1139543208956854358),(1393,2292179712603247737977171568050193),(1394,1135037413930401964),(1397,2474753588198102882672678827393106),(1399,1310873),(1400,123708816752792),(1401,113813010628742),(1402,120410416078987),(1403,14631419999),(1404,2292167330180429690711001501270038),(1405,1053943479552794762),(1406,76171182126821597655269470),(1407,10588994098295986184221),(1408,15369617503),(1409,1053944579064004651),(1410,15828315341412536877078),(1411,284757342233196325944452268058),(1412,87971601793171),(1413,10603716655),(1415,109412398870107956040917039),(1416,16443449524),(1417,120407261962387),(1419,227),(1420,932333094467453063),(1423,1058466322848465038),(1424,72846488503903778604712080),(1426,1085481323139809415),(1428,927821796849270879),(1429,725166407867940880),(1430,1139543212648317098),(1431,123709823721632),(1433,7464283299565219754229119975079984),(1434,76171182131347190535807180),(1435,76473450479740094625972418),(1436,11745362065),(1437,139102986346675),(1439,3481963),(1440,128656685744223),(1441,1013427025824710702),(1442,5801160379221589802771945644883994),(1444,123705729695886),(1445,139104597278829),(1446,3416427),(1447,139102986543277),(1448,109412288198650713374015530),(1449,113261375381550),(1451,1441961),(1453,131955220676703),(1454,16980344941),(1455,15637995654),(1456,14630568031),(1457,119858445148206),(1458,264946673646399610962649014289),(1459,131956025983071),(1461,1058466322915647686),(1462,139104597319899),(1464,304559849242337851056201089046),(1467,86441406115155582617075737),(1468,2842911),(1469,37783396492988639521259576),(1471,693282995252667918627511648273),(1472,711616023278788623),(1473,70730278001252019864174786),(1474,10551947470165694996502),(1476,13356005721448725102666),(1478,873801142785794202),(1479,12349317273),(1480,68917073739269163795890329),(1482,2170445636063934506370168323809294),(1483,76171219020335037466517712),(1485,3925274199447250225276629218938084038323666976),(1486,86441664356061815668711446),(1487,5756068777307792465944),(1490,114363102093451),(1493,12550750355),(1495,123155503849561),(1496,86441553675596823252877329),(1497,283149325649062251349742286191252532879385),(1498,97318457368710),(1502,15052993570294320398402),(1503,72846193360509895997669536),(1504,11611144337),(1505,68916852324294334302240795),(1506,9335137994165515296968),(1507,13577744960948678787176),(1508,198094285153421643450671120401),(1509,114363102478471),(1510,123709823844433),(1511,279798327893830694733579763729),(1512,837755298369495067),(1513,1085491219147604103),(1514,8707921672960638042284),(1515,1049453076279804103),(1516,129206240657503),(1517,130307229155533),(1518,139102986313901),(1519,113648324905416361943695388),(1520,86441553689108172293513230),(1521,13208413754460270772294),(1522,123709756661965),(1523,16443400372),(1524,9298212957725321977899),(1526,309521886338996906153726410832),(1527,936862535235461255),(1529,711647911263723535),(1530,71032804631083553853604034),(1531,123709555343519),(1532,123709823844511),(1533,5608467799828595417175),(1534,132506721067057),(1535,927828394320977935),(1536,623994626214566606479017214155),(1538,2089335797133173826439968242941962),(1540,130306826453197),(1541,13577744960948678754352),(1542,123709354016928),(1543,68917073743777711762563266),(1545,8670987639222433071242),(1546,8634058125577939419334),(1547,86441110967250403264249873),(1549,104576695600647841765384221),(1550,86441406115155032525709329),(1551,9298244509318241714380),(1552,139103053267039),(1554,1562819447629791294),(1555,554643081503911707615869517880),(1557,810743601982406702),(1559,86441553801714655652192281),(1562,72543814313632103021019278),(1565,343038856986371243713270071741000152760352),(1566,76171181577331859809353784),(1567,316949525762822723192563646486),(1568,1310769),(1570,227808473537925018619830550550),(1571,299616249518986732073845473305),(1572,62642465759313500837753139731270164562),(1574,70730204164734479723225288),(1575,15790989451075907182654),(1576,2596450515049966220705705782099993),(1577,299607786669183913019509448718),(1578,103668857163972541377855502),(1579,1139543212647989422),(1581,8255094843),(1583,16174743725),(1584,9298240006267967594703),(1586,284758853980834210783664201807),(1587,7158129430352400441490),(1588,87421308977238),(1590,2974039),(1591,1022601344229814078840305811543),(1592,109412288198651263398502474),(1595,114852565094406983399596124),(1596,930968088476189158495442632787),(1597,1801471740275482642),(1598,132506990485703),(1599,13873054991866326212696),(1600,1080994218401956017),(1602,132506722099345),(1603,15839617226),(1604,139104597401773),(1605,1103511116020621519),(1606,120960977592525),(1607,122406174417886809864421391),(1608,102814673199251),(1610,9298244509316563935374),(1612,14020088512500852293692),(1613,299616551934913580619765579808),(1615,16980467885),(1616,139104597450987),(1617,931007080724521115290885750872),(1619,119856901996639),(1620,97318389809238),(1621,111225898279992691517685777),(1625,16913350779),(1626,8855274911783164182555),(1628,76472970819351583693226144),(1629,97318524043280),(1630,129206173704365),(1631,1026919682966675591),(1632,68915929865480813361356946),(1634,139104395583661),(1635,8412526042313250930856),(1638,873801143859667114),(1640,810742502202261534),(1641,13355929156955920621615),(1642,16980476084),(1643,1860057022566481979),(1644,132506923172013),(1645,932337493050908815),(1646,12550873258),(1647,129205167136941),(1648,8634067138824709456076),(1649,1080977169931051089),(1650,9298172442926029996188),(1651,8264857502583775559738),(1652,15385071005063971299375),(1653,72846377841457033391915177),(1655,132506990280872),(1658,72846340947976033335263408),(1659,2454451367624149564035898955472913),(1661,299615645646399760565159534609),(1662,2535600817009057893944520312815678),(1664,123155503587415),(1665,788217355763310608),(1666,120409073991839),(1668,1134986279055695888),(1670,102815075917963),(1672,1135028616763613340),(1673,5111761487862964705440462034108478),(1674,123705796304985),(1675,932341341542989959),(1676,1080994218401956011),(1677,1378133375638200343),(1678,7490215850328657715346),(1679,15237587128865493073982),(1681,990912328639144093),(1682,100949106403997718168330257),(1683,9298140884736309698590),(1686,16617053857906804222867422093791944710),(1687,1058466322915647630),(1689,837753099548024890),(1693,11745435808),(1694,1080981022584717456),(1695,8080547694432385982598),(1696,15033630809),(1698,12349464749),(1700,1302681),(1701,1085466478122352670),(1703,9335119933581074186256),(1704,8892344068353730928655),(1705,8634058125027780444298),(1706,7158178969947227742342),(1710,13208386729564038815782),(1712,1085464278830768296),(1713,1482928),(1714,1026917483809177768),(1717,2596433183889563799334446870798350),(1718,125356138160300),(1721,1135020364117237831),(1722,8744810635518130127023),(1723,9298239996914467348573),(1725,9298140877039728304144),(1726,8855419025868774957083),(1727,138546787524713),(1730,12349333661),(1731,95669055651886),(1733,15101001887),(1738,1085481323139948679),(1739,828761848379785363),(1740,2596450523211174918477959016202296),(1741,1080962878159519856),(1742,9298212975316300472413),(1743,156546505898354161178027518096747805097990),(1745,8633913994994351669371),(1746,9335106442577898250412),(1748,846821716632224094443428053079),(1759,1139544862251368629),(1762,6125867118507732276264404146053134),(1763,8855491099955487432747),(1764,1080963428250927248),(1765,132503500431505),(1767,9298167915134260592686),(1768,86869673467934),(1772,16912957563),(1773,911191573482813743968937181201),(1778,14631256187),(1780,119856968982552),(1784,8892339551010209104024),(1787,1139513522142937256),(1792,1134992876058189917),(1794,5801001905668187577310696190451729),(1799,47522984132125641791178723186801106970),(1800,539779640524824210704341385272),(1801,708177870553942005196874301471),(1809,4422075372043935758774249076293658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1303849 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3424b84a10e01 0x1fc4898815132e 0x7443e4894d1026 0x1d9c4d3808503b6) (w 0x6ac137897f0d72 0x18bc487885d1172 0x216011891b0c1a 0x16e422582c110c9)) (q (w 0x334c4e786050b6e 0x19a459f860d0ab2 0x22631787a9149e 0x21bc1f182b71495) (w 0x2454044889b18be 0xbdc42e88b904de 0x18343138581130e 0x2474317897f0f0a))) (q (q (w 0x15d414040d78046 0x346c0fa86050482 0x1b8436486dd05fa 0x4dc33e867f0002) (w 0x40c3f881d11026 0x2abc0cb81070212 0x1b4c42e88b90356 0x293c35c89a70cd2)) (q (w 0x1f220a2c22b0f52 0x22c03f88d7190a 0x1fc40e8881283eb 0x514103c1030272) (w 0x16640fa8aaf032e 0x261c313858101ae 0x25fc3c2860d0356 0x247431786b9134e)))) (q (q (q (w 0xccc16340d78046 0x181c04886dd028b 0x4dc09c84fb0002 0x2ef408381090902) (w 0x1fc40a8aaf032e 0x76c0e887c91026 0x35c6a084970942 0x1ae43d489a7149e)) (q (w 0x183404289171226 0x20d448e89190c5e 0x246c42e890f11d6 0x2c2c0d580231172) (w 0x13a4400408580c2 0x286c684860d00fe 0x381441f40d79616 0x7d658587fb0fa6))) (q (q (w 0x1f6c10cc07f09d1 0x8643fb42538f6a 0x2ffc52f42198f9e 0xb0642288011ae6) (w 0x251c03f862f09d1 0x1f5c4a587ff11f2 0xdb658582cb9086 0x7d42c182191075)) (q (w 0x35c3c289a70c4e 0xdee585897f0d72 0x32cc3178c610581 0xdb4585837b0c66) (w 0x32cc63088e28583 0x297c55783770c66 0x1ff4499807f0206 0x2c2c16088410faa))))) (q (q (q (q (w 0x23d467e88f08583 0xb0447d88f70b2a 0xb061b68b0b162e 0x4e415f83271a65) (w 0x383c303823b0266 0x269c527848104fa 0x1ae43d48aaf0da6 0x183403f829b0cd2)) (q (w 0x20043fd87b30c5e 0x128c3ed87dd0ffa 0x34b45a2437b9616 0x21d44d381010836) (w 0x1fc14d86b9116a 0x23d425384ad0c5e 0x203c41888f70f8a 0x23ec42a88ed1162))) (q (q (w 0xdb4160837b0fda 0x352c1f142c19616 0x2244148c5f10de 0x1604585826f107a) (w 0x226422882b1046 0x20bc1bdc42d16d5 0x42c1b883771066 0x2ff405a437f891e)) (q (w 0x13b43d340b58166 0x17b469785af1066 0x2d403a8d5117fe 0x3fc082811d00ca) (w 0xbe441d808906fe 0x1f7442288030f6e 0x288434a88231056 0x160417b85690f52)))) (q (q (q (w 0x25fc3c286270456 0x2aba044cb0b130e 0x1b7c0008c8f0212 0x7a416a82c70dba) (w 0x293c4e7860506a2 0xa5412040b58f52 0x1ecc140827f0d96 0x42408181910d06)) (q (w 0x15642b98575091e 0x86405a81eb06a6 0x383c09a81370272 0x261c313808904a6) (w 0x1e1436989a71442 0x19a435c87a901ae 0x1fda044cb0b12fe 0x240c49b881702fa))) (q (q (w 0xdec6b940b5955a 0x200403f8a5f06e2 0x32cc31788450fb2 0xb0458580890c66) (w 0xddc1bd88e28113 0xdc43198cb31266 0x297c0cc89a70d72 0x1f543fe807f0206)) (q (w 0xb0458580891082 0x4e41918d328113 0x181c70782bf0266 0x1ea424086af149e) (w 0x18343178aaf0f5a 0x200425187b300fe 0x128c3ed87dd0ffa 0x2b52044cb0b0112)))))) (q (q (q (q (q (w 0x2cc5a28295026e 0x47434d86af00ca 0xbe417d810101fa 0x2c2c5bd8aaf0f5a) (w 0x18bc45888ed10aa 0x19641887c500fe 0x13ec30381450ca1 0x1c7c5de86df08b2)) (q (w 0x4dc09c83f10d06 0x129c2568b4517c2 0x3f43578797149e 0x25fc3d480650202) (w 0x18bc03f8aaf0f5a 0x203c41888f70f8a 0x215447688b10b2a 0x2c2c04487ed11f6))) (q (q (w 0x7640f081df0596 0x18458581ab010a 0x1f5c25187b280cb 0x2262518800810b) (w 0x1445b6874d0689 0x1dfc30085a2823b 0x17c08e8829047a 0x13542688133074e)) (q (w 0x123441984470a02 0x8c41a826f0216 0x1ca468f87851086 0x18dc3348b3f0f5a) (w 0x4765858841107a 0x4d63058b6d1065 0xafc304860508a2 0x18dc2cf823b0642)))) (q (q (q (w 0x21bc66a85af14ce 0x4de41e884104de 0x1d2c50b813f105d 0x2b0a09fc7b70526) (w 0x114427089cf06ea 0x1e4342870b076a 0xf4409f827d0106 0x2a841ae8cd30b5e)) (q (w 0x1edc41b882b1046 0x1c5441887dd0946 0x1ae436b87ad0e52 0x18dc3348b3f1326) (w 0x20f411e8b0b1082 0x76409b88291076 0x293c3348b3f03c2 0x210441e86370f52))) (q (q (w 0x47408280ff1616 0x1f7403288430946 0x20c4011883503be 0x16bc386411d80c2) (w 0xd43a5883f19aa 0x5fa09bc84304de 0x5cc18182ff0682 0x18e409a8978827f)) (q (w 0x1d9c3b5897f12ce 0x20ec09f883f026e 0x7644218b0b04de 0x2104011883503c2) (w 0x20ec025870c826b 0x20fc4bf8767162e 0x20a462b863b0e96 0x9bc08e8c9f026a))))) (q (q (q (q (w 0x128c0f080651616 0x8c41a81df0fba 0x18442088311086 0x3b44378a8c8097) (w 0x74440981391136 0x65c08187f1060a 0x1eb435781ab155e 0x47648c89150c6e)) (q (w 0x21bc1928d1919a9 0x4cc44d89fb01da 0x40c5bb81390ae2 0x7546a087f11026) (w 0x1fc46b87c903b6 0x1abc394811d0116 0x246448a86370f5a 0x6ac011826f11d6))) (q (q (w 0x99c6d28b5681db 0x29241928323006e 0x346466e411d99aa 0x153c1a28ce10132) (w 0x2c444de805117b6 0x14040b48b6d02d6 0x47466a81df03b2 0x383c5a2405190de)) (q (w 0x14425e87ad0d5e 0x9bc437811d0266 0x3b40ef81e10356 0x18458580650096) (w 0x2a3c42887be8133 0x383c12981358272 0x289c3d686af09de 0x7640f081df0132)))) (q (q (q (w 0x18458581ab01da 0x23f204cc04b00ca 0x1fc40f1818f04f2 0x246447581ab1a82) (w 0x8ec099832481db 0x1b5c4d3827d032e 0x25742d785e50ee6 0xa4c6e4891719aa)) (q (w 0xc140e8834502e6 0x9bc3e4807f01da 0x18458581ab0046 0xdc458f40ed80ca) (w 0x1d446b89bf091e 0x2abc3cc8c3f0e52 0x30c58f41378f5a 0xdc41bb88d716d6))) (q (q (w 0xefc5e18b768187 0x22c39588d7134e 0x30c52f848f00ea 0x40c09b863911fa) (w 0x76c0ea8d410fe2 0x2c2c0d5891301da 0x244404c804b00c2 0x8c48c88eb1176)) (q (w 0x2abc10381968187 0x3b63d686af0356 0x35043f88103026d 0x1fc3e481db03aa) (w 0x30c44d863b01da 0x6ac01188eb1232 0x26402580611616 0x9f438684568187))))))) (q (q (q (q (q (q (w 0xdc18183450526 0x383c09983250476 0x1abc36b876703ea 0x1eb435c897f0432) (w 0x9bc01a8a491616 0x31e43e941378b5e 0x5163ea87d70f9e 0xc0c0b9c2930689)) (q (w 0x292411d803704fa 0x25042fb862682fb 0x2ef20bfc5e51286 0x112c2f386c50836) (w 0x15dc4998931042a 0x9c0bf85650712 0x259c52f848d028a 0x28844ca86ad0eda))) (q (q (w 0x9e08181990d56 0x242c20485010a9d 0x251c23086390bce 0x9fc01384930946) (w 0x87c18183450526 0x1b4c0be832102f6 0x40c0cc86ad0eda 0xd466a85af1492)) (q (w 0x322c69e402784de 0x2db4588861d0a9e 0x18e43e341458a02 0x37a4013807f0faa) (w 0xd466a8b0b026e 0x1fc6b5402784de 0x203c47b87c511d2 0x4fc01a8145004e)))) (q (q (q (w 0x18458581ab04de 0x19404c8c9f0096 0x30c0ef81e103b2 0x1abc09a8e0e804f) (w 0x4d658587ad04a6 0x4de3ea863b0f7d 0x22944508c790919 0x4fe31d8d331152)) (q (w 0x5f6223899911c5 0x184c629829b1956 0x1db409f89471282 0x1aac35689671442) (w 0x4fe6f281030332 0x5fe3fe863b0fc9 0x4dc0bf807f027d 0x2c2c09a8de50a02))) (q (q (w 0x13bc31d86b0826b 0x315c09a88f7112e 0x7640f081df004e 0x6ac13780990186) (w 0x12c03280611616 0x167c13a857a804f 0x40c5ce404b8ab2 0x2f94640865a80c3)) (q (w 0x12c4bf40658a02 0x1c343b38959158a 0x339a025c62f0b62 0x15c407d81a31632) (w 0x1e141bb872111ae 0x23f422889790f2a 0x15ac0a3891911d6 0x26648b891b061a))))) (q (q (q (q (w 0x1044cb8d491a81 0x183431780991136 0x245c48d8919123a 0x26601380231226) (w 0x275c540878b1495 0x4d617b83468187 0x8c061413f984e 0x241204cc0270132)) (q (w 0x12c51c8819145a 0x18344bc85830f0e 0x13b411a8c988187 0x1834061881b120e) (w 0x105463788dc8187 0x13b43cb87690812 0x24c4497890310ee 0x18cc06187cf102e))) (q (q (w 0x12e2c1804a8187 0x1fdc3fd81478ff2 0xd1a061c0c30946 0x10246374191804e) (w 0x17a44828da90c96 0x1c842c189c30e1a 0x240c2768c7683d3 0x1db40f48817125e)) (q (w 0x1e143c3878d1472 0x1fda0f4c60d0c56 0x51e0f484a3028e 0x62c22884ed1891) (w 0x51c49c881b120e 0xaf2061c60d0186 0x64418183490252 0x12d2094c26f004e)))) (q (q (q (w 0x1c720a3c557181a 0x51a0f4c6f50096 0x23ca0f5caf1087e 0x23ec47888f50096) (w 0x81e3aa8c7683eb 0x1fe448284a30491 0x81e3068207125e 0x1043b5868b1145)) (q (w 0x124c5bd862b12ce 0x183410384dd0aa6 0x9bc0618afc840f 0x85668a8b7a8187) (w 0x2dec020857f1129 0x2c642ab80750926 0x81c08b84091392 0x1e12103c02703d2))) (q (q (w 0x866452818b19ae 0x137c099814f040d 0xbb4066414f804e 0x31040fa80c3029e) (w 0x64417b82191bb2 0x2bf401380991526 0x32a061c12904de 0x20044558d7f0946)) (q (w 0x2bf406188fb0197 0x64417b82191bb2 0x9bc04c8a930252 0xaf41328a6c8187) (w 0x9c06183030692 0x30e0c8826f162e 0x12e450804b1145 0x128c3fc82db0d15)))))) (q (q (q (q (q (w 0x2b6c4c3876d0926 0x32c306804b0082 0x376457e8c4103ea 0x7ea025c26f0432) (w 0x6940668b090056 0x9942d584cd078a 0x225a065c2bd0072 0x1042e0814f9a66)) (q (w 0x32c1a440918122 0x31840f5835f165e 0x26454980c30096 0x2c5c094826f004e) (w 0x12e0c8830305ee 0x128c02086131355 0x23dc4a388a71282 0x64417b804b0ffa))) (q (q (w 0x4a46ec80991526 0x30e2fe89068097 0x7a2065c0411849 0x270c48f800d0022) (w 0x15452285d30946 0xa4c279887108ca 0x7ba0f4c34912a6 0x34345c685a902be)) (q (w 0x254c0f485dd0416 0xbdc17f8ac9162e 0x52c2ed8af1068e 0x2640258953004e) (w 0x7be3b6870c83d3 0x261a065c0cb0ddd 0x15452280410946 0x37642628465050e)))) (q (q (q (w 0x81e5fd86c083eb 0xbdc17f895303e9 0x2a4c0f4814b0322 0x12e01380990096) (w 0x54426384ed06c5 0x27fc07d80cd0266 0x11443c287210e5a 0x15425f8a450d26)) (q (w 0x2b244388465050e 0xd1c31982f705fe 0x2a4c4eb8a810ad6 0xbfc15881f482a3) (w 0x275c1a3834905ee 0x26402581511526 0x16c269404b804e 0x24204cc165034a))) (q (q (w 0x2c146274091842a 0x23f46a087f10206 0x2c2c4758919106a 0x69616787aa82a3) (w 0x7a64d58b7b1afd 0x1ffc42181b306d9 0x384c48642158fae 0x40c4ff4219908a)) (q (w 0x2b242328055148a 0x4a41578cd1097e 0x18cc58587a91442 0xd1c17f83030692) (w 0x2072094c0270096 0x1ff447b8841185e 0x9c57781288457 0x906204853a8253))))) (q (q (q (q (w 0xcac2ab87e70fbe 0x124c69984a3092e 0x2ec2124cb7b0122 0x22ac48682538206) (w 0x92442287d91002 0x6cc29742759616 0x20c43e2889711d2 0x94c48442958fda)) (q (w 0x1ff442087d5114e 0xabc10a829504ea 0xbfc149818b03ea 0xd1c1a482f70606) (w 0x8c0a88129004e 0x1abc4bf87850ece 0x12c58586330f5a 0xbdc18181f48253))) (q (q (w 0x4a4182819082a3 0x8c09f891a8253 0x2474317860d15de 0x9c011891b1232) (w 0x1f7209fc04b1616 0x6b44104253973e 0x6b44074275908a 0x9d45bd84a31062)) (q (w 0xc940ae82c104a6 0xbdc18182bd04ca 0x9c13783470692 0x12c10a81291616) (w 0x11942518a4484a7 0xbfc15782658c62 0x52c1a3834905ee 0x9c12982cd04eb)))) (q (q (q (w 0x348a129c04b1616 0xb046298503088e 0x2c2c3ea81b300fe 0x21044a388f70ffa) (w 0x9c129894704ea 0x4fc094804b1616 0x15544cd8868827f 0x9c577813e84a7)) (q (w 0x18344cb8912827f 0x247448b8d41052b 0x376458580231236 0x129c19582408583) (w 0x215445888970aae 0x2dec12484930fda 0x35c34940918122 0x23ec3ec88010366))) (q (q (w 0xa4c0c58091108a 0x1d9c1a3834905ee 0x2c2c6ec897f0f0a 0x12c09f82c1042a) (w 0x2c2c13a4091804e 0x35e01380910096 0xb3210ac1ad1739 0x246013809101ae)) (q (w 0x155420486130c49 0x40c10a881d0a06 0x210445389410946 0x24643fe88f7128e) (w 0x4a401380230122 0x37643d686af12fe 0x2bbc0258b0b027e 0x99402a4091804e)))))))) (q (q (q (q (q (q (q (w 0xd1c06bc2f705fe 0x2c2c04889d71502 0x9c57780270096 0x17644b7865a8097) (w 0x4a61bb89028123 0x155209fc48f0216 0x3ec26e89c9018a 0x334422889ff0dde)) (q (w 0xc82062c041185e 0x2a2c2e5803702f6 0x7a10aca4919aa 0x1844369858f0b06) (w 0x309c33489ab122a 0x10431d825b193e 0x245c44d8a4b1a82 0x246c42e890f1232))) (q (q (w 0x19642898362803f 0x1ca439a860b018a 0x10462789870d5e 0x119426284bf0946) (w 0x15415e8ac9148a 0x2c4432c40c59bca 0x284423f42418aa6 0x142c28089f513e2)) (q (w 0x31464f80248493 0x142c30e850104de 0xa4c10a801f0482 0xbdc18183050692) (w 0x12c3c580230322 0x32c262401f804e 0xd8c31c84511bee 0x13742808513097e)))) (q (q (q (w 0x2b240118a4b0482 0x29143c589d71502 0x1e2c00f8a8113ae 0x51a00fc0270096) (w 0x1c32013c55708fe 0x2bc4013404b8b62 0x2ebc4ae89aa804f 0x23cc25187f8818b)) (q (w 0x446d182068197 0x465228007001a 0x25e20c8c5010aa9 0xedc103c70d12d2) (w 0x221c442860d0b62 0x28fc4458889111a 0x9961008293054e 0x246448a82111225))) (q (q (w 0x4ec62a421191d6 0x7c132834484eb 0x145c43c42658606 0x32ac2f4887d06e2) (w 0x1c843b689ff091e 0x40c4bc87850f1a 0x221441384a30b06 0x18340ef81cf0fc6)) (q (w 0xcdc446887b0f7a 0x28fc15a888b1112 0x80400f8293054e 0x85c52d420184ca) (w 0xc0c100834484cb 0xbd418e8a3a8403 0x2954141824b02b2 0xb2e177831e8583))))) (q (q (q (q (w 0x86c0f685ff02c6 0x2ac16082911756 0x1a445d416387ce 0x1a60d5819b10be) (w 0x1a417a831d0351 0x1a6141824b050a 0x86c2ff819b0595 0x1d43d141ed8522)) (q (w 0x216c429871d13d6 0x7b404f8d03014a 0x6ac0b180691756 0x13444d40698682) (w 0x6ac0208069009b 0x11e2034c1c70386 0x245c48a87710c1a 0x1a41e68a43123a))) (q (q (w 0x72c65981ab0526 0x71c6a081c31576 0xd8416781f080d3 0x674052806f063e) (w 0x1be121828d013e 0xbdc525804901ad 0x136020804c8093 0x1341e680c512c5)) (q (w 0xd1417b804900de 0x8040d580691ac6 0x72c659801f066e 0x71c6a081c31576) (w 0xa7c19f868080d3 0xf3453183350666 0x250c40f87d7093e 0x246c43689291296)))) (q (q (q (w 0x72c55d8d4100d2 0x7c0c681c3038e 0x8d2034ccb30356 0x2b2425f8123093a) (w 0x32cc2c38a45050e 0x434460409f8546 0x27c488416385ea 0x27e151817b0592)) (q (w 0xc84141824b02c5 0x108c3a1409f813e 0x250c49e87d70a4a 0x58e48d88f91296) (w 0x226444b82a5114d 0x1b404f889b1012 0xaac55d81630082 0x1e5c63b409f8526))) (q (q (w 0x247448c8917122a 0x58c04f83d312fe 0x32cc0d58abb03c6 0x27e15583410526) (w 0xa60878d530051 0x64c08c80810066 0xc8c09980e30086 0x92c14282f501f6)) (q (w 0xc840368d410506 0x1cfc4d389671946 0x10e6a085410e8e 0x249c492838b123d) (w 0xafc0bd825f125a 0x64c040802883db 0x1d1c39f89a712ce 0x464019838f0a8a)))))) (q (q (q (q (q (w 0x3ec191813301c6 0xa0c125828505ea 0x35ec0f680298642 0x350414980431b3a) (w 0x1834103404380da 0x245448982358b62 0x97e48e8919122e 0x344c69380291af5)) (q (w 0x97c65980431312 0x2292014c2931a82 0x9a445188ab0b62 0x1fbc4d989068087) (w 0x150c3c1873b1af6 0x10c020897f1312 0xa4c659825f0052 0x14143eb40299a82))) (q (q (w 0x246c4a58943127a 0x27c0e88d410052 0xa4c15183410556 0x29a429540298356) (w 0x104439d88ad0b2a 0x388c2a08c9b01e6 0xc7c09982111312 0x175c1b081fb059e)) (q (w 0x2f4047809504da 0x90c1468075013a 0x2aec17b8cb30356 0x290c0f48962813f) (w 0x32cc0d5809f009a 0x27e55d8d4105ee 0x1ffc48581030a45 0x251c48d88f91086)))) (q (q (q (w 0x2aec0f18049013e 0x27e1828d410356 0x1c6449b860d1265 0x2f664d8d09044a) (w 0xa1c6cd86bf08c9 0x35fc306861281e7 0x1cfc3c489670c5a 0x35ec6bb851d0846)) (q (w 0x156457540bd817a 0x244c47e860d08a2 0x23ac48c8917122a 0x3842108ccb3123a) (w 0x84405e85430f06 0x138c15940bd9966 0x242c22881030f06 0x23e44a588430ffe))) (q (q (w 0x75405e89471236 0xbdc1828d41013e 0x1a40148d63068a 0x7c19b82010356) (w 0xa140ac8a528053 0x59c68283fd0496 0x78c1e980410086 0xa4c12f8cb30356)) (q (w 0x5ec0f6892080d3 0x10c0ae8323013f 0x2ecc3fd40bd8082 0x338c2a388f5107e) (w 0x25fc4c587850812 0x97c03481c3017a 0xa4c65981ab1a82 0x652034c2ab0546))))) (q (q (q (q (w 0xbd412581690226 0x328c19d8ab10646 0x1cfc51c89670246 0x2e3c1a282a30e7a) (w 0x251428e87d8817b 0x15042a2829709ee 0xaac1498043017a 0x2fb2021cb8f068a)) (q (w 0x16c42c184f70846 0x23cc478880f0f8a 0x12742ca88fb11ea 0xd141558cb30086) (w 0x44c17a4043971e 0xc8419d816914ae 0x292c44d817b0646 0xd1415180431222))) (q (q (w 0x1d9c0254043866e 0x247448b89151226 0x10c02083d312fe 0x8040d58069171e) (w 0xaac14980291966 0x10e00f8337068a 0x380410981d11a01 0x24f43eb81630b62)) (q (w 0x246c47c894b1286 0xd1414982ab0086 0x10e00f83370356 0x1a607987cd0ea5) (w 0xf4c255806f1a0a 0xbdc65981ab03c6 0xc94121806880df 0x1a6020864502ba)))) (q (q (q (w 0x262c4b187850a8d 0x6ac037806912fe 0x1a66a082f71966 0xa34047809503c9) (w 0xbdc02482430cce 0xd8a024c30505fe 0xa1c43884650756 0x23c04a81fa80df)) (q (w 0x1bc1218667051a 0x12ac02484dd143a 0x12618282ff05ee 0x1244bf873b1735) (w 0x32cc0d5806903aa 0x35041a082ff05ee 0x90c1904049860a 0x25cc44d82bf00d3))) (q (q (w 0x2dec4ae85590082 0x245c48a89130c1a 0x124525891d1232 0xc146a082ff05ee) (w 0x7ec04a81e28093 0xa34192816b02ba 0x23e12186671a0a 0x1e1470081d50a8d)) (q (w 0x10466b89891316 0x250c02a808f1152 0x1244a3891b119e 0xbfc1a083051a82) (w 0x8040d580290086 0xa6659801f066e 0x226a021c24d04f5 0x229445087bf069a))))))) (q (q (q (q (q (q (w 0x37641e940498082 0x138c2a38906811f 0x26242a1898b0f0a 0x35046ec81ab12fe) (w 0x246414a8916812b 0x35040248095123a 0x226a05ecdd90356 0x124079c897093a)) (q (w 0x1e6c40940498082 0x23ac48c88fd1136 0x2f45c7808f123a 0x6ac1a282930092) (w 0x262c0e88bae811f 0x2f60d58ce30686 0x245c3e48ddb11ad 0x31844bf8767017a))) (q (q (w 0x2c5c0d58049011e 0x23e6ec83450526 0x74c6808b8f1c01 0x1f5c02084231316) (w 0x22a448d88f91286 0xaac0218dd9011e 0x2c5c0d583450546 0x9341ad8ccc811f)) (q (w 0x57602086450247 0x58e5258cdf1135 0x7540378cdf0955 0xbdc020816302ba) (w 0x576182834105fe 0x2c5c04a8c610179 0x2dec48c40959bb2 0x2aec4c440bd923a)))) (q (q (q (w 0x318406841639a82 0x2f404a81d502c6 0xbdc58b81ab02ba 0x48c6ec83051a82) (w 0xa4100808f0682 0x16ea04ac01f066e 0x1540208c3b0f06 0x254454891b1296)) (q (w 0xc146a081231bb2 0x2c5c04782ff0682 0x7c19b82010356 0xa4c0f740298052) (w 0x128c4bc83450f1a 0x1f8c306811f0b62 0x221c447887b110a 0x222c4448019111a))) (q (q (w 0x5bc07182f4811f 0xc8c141824b012b 0x16c42fc40d18642 0x12342d085a312f2) (w 0x1dac3908ac512ce 0x5762c185e90ece 0x24dc2d8899f0d15 0x101c20483a702ba)) (q (w 0x57601980fb0afa 0x123c2d083ef021d 0x1c8456289670326 0x1dcc3b3876b134e) (w 0x1f620b1ccb30e1a 0x58c2d888e71482 0x10540bb85e682c7 0x1f3c46e85b10102))))) (q (q (q (q (w 0x32cc0ae8163126e 0x156435d415d81f6 0x23dc47889790b62 0x32cc0ae859511f6) (w 0x11540008c7a82bb 0x64c24688d900ee 0x1d744d38a21149e 0x101c1d385a30ec2)) (q (w 0x15641698a4111c2 0x231447a8d9b0fa6 0x574498894110ce 0xcc00b80fb1966) (w 0x1e3455b857c8003 0x29042c1897911be 0x23cc3e8892f0c1a 0x449d8939127e))) (q (q (w 0x2b5c386400181f6 0x200400bc5590b62 0x23c20aec7f70ffa 0x128c47d88f7002e) (w 0x128c3fd401782ba 0x32c00b815d91ea 0x5a417a81190002 0x8ec14182850266)) (q (w 0x27c06883210646 0x1b41a28d450526 0x23c1868cb3023e 0xcbc41f409f803e) (w 0x464000883b1082 0xa14099816905ea 0xc84191823b0506 0xc346598d1301a2)))) (q (q (q (w 0x12c2c340018526 0x5c11d8ab1147e 0x4065815d0526 0x6ac00f82a30682) (w 0x6659897f0ece 0x5e4d581e90c25 0x12e47884a30fed 0x864306822b1211)) (q (w 0x1ff4306880082c7 0x160c31485950946 0x5e0c580170096 0x1e14000834505ee) (w 0x8040d5809f12fe 0x23c65981e103b2 0x7c01481df039e 0x102420288e48003))) (q (q (w 0x1d9c0c9868b0102 0x1d845628033134e 0x4cc0b4859f0232 0xc8c11d828505ea) (w 0x5ec06883210676 0xd146a2829300aa 0x1ffc08185b11256 0xa3204fc8f91086)) (q (w 0x35c557824300ea 0x40c04f8341023e 0x1ffc3eb88430ab2 0x252c4a1893d126a) (w 0x23c000894711f2 0x76410081ab003e 0xa40f081cf03be 0x128c11a40019966)))))) (q (q (q (q (q (w 0x22ac45388a51142 0x23e45187e5112e 0x2114400813916ed 0x1c344cb85b10b2a) (w 0xcc443b409f8082 0x261449f40d7926e 0x35c3868997013e 0x27e0208cb317be)) (q (w 0x1c342d8808911f5 0x22604f80cb0096 0x1fec65a8b77107d 0x1e5c357808911ea) (w 0x25fc3d687670f0a 0x226659808f0082 0xdc43b68bc70801 0x28a444a83a70f1a))) (q (q (w 0x160c4e389f712f2 0x2a3c69985b10c1a 0x22ac45388a51142 0x23e02088a3112e) (w 0x23c4bf8785002d 0x224149834505ee 0x4e461f40179966 0x210c40f81030082)) (q (w 0x5c47c87ff1152 0x7640d58cb30002 0x601481cf03be 0x10a00bc4f10579) (w 0x47c1a280171a8a 0x10c1518122802f 0x22400b80188113 0xddc6308894802f)))) (q (q (q (w 0x1c84085848f1132 0x128c30689790f0a 0x229c45288a1151e 0x22a43f288971156) (w 0x3184087408f962e 0x1e143578cab02c6 0x25fc3d68d090ece 0x27e58b8583132e)) (q (w 0x23744788c610169 0x2ab441d87cf0a6a 0x376458b809f1266 0x28e463080c2813f) (w 0x1aa447089e314de 0x206c0818c1d1482 0x1f4c3fd8cb5107e 0x24c44a0894511ea))) (q (q (w 0x27e0208b17013e 0x1f6c3fe80f11001 0x203c1988650816b 0x137405a84a311f6) (w 0x1e5c2f484090a9e 0x1042c1897f0ece 0x27c025815d0926 0xb4204fc08f1bb2)) (q (w 0x358c1a28151048a 0x7c3fa809f0526 0x207c09c8c50813f 0x27c47c87ff1086) (w 0x5c6ec808f0082 0x6ac00f8b170002 0x73c0ef81d90402 0x18a2000c02903c2))))) (q (q (q (q (w 0x12145f140178452 0x1f743fe8b9d0ab2 0x206a014c4a30fb6 0x23e3fd883f00c2) (w 0x1fec65a8c51107d 0xbec1d5409f91ea 0x211c43f860d0d02 0xccc19a888b1102)) (q (w 0xb940ce831e816b 0x331c133828b051a 0xab417f8cef0d1e 0x2d2061c2e314c2) (w 0x18341e78019067e 0x21fc3de87e3100e 0x72c061888b111e 0x1bac66340b5831a))) (q (q (w 0xab417f8cef0d1e 0x7c05a8dcf1be2 0x3504659800105c6 0x1cec016897e81af) (w 0x223470085410186 0x7c6a080d71236 0x35e65980010356 0xc140e38a611b9d)) (q (w 0x223433280b4821f 0x43c0e180c30032 0x1fa40c7882c816b 0x319c0ad81551196) (w 0xb9403a81a5063e 0xa2c14680d70436 0x1a3c66382670b8e 0x298415682ff19de)))) (q (q (q (w 0xc3405a8dcf005a 0x43c6a082e30356 0x226a05ac01f0002 0x2f2061c0410956) (w 0x23e206bcdd90dee 0x336c06180d70d46 0x8346a081ab0386 0x10244c580bc8187)) (q (w 0x37644d585810be6 0x1ffc2748842817b 0x30c01680bd11f2 0x171c145828d00ea) (w 0x33bc3478cc704ce 0x298415682f705fe 0x6ac05a8dd90fea 0x40878d4105c6))) (q (q (w 0x2aa467740b5803e 0x30e0cf82f4817b 0x73c01681a10031 0x600080b5003e) (w 0x239c6b9808114bd 0x23ec42287d91002 0x23ec40080b58946 0x18c40378a4a81af)) (q (w 0xd1c17b82ff0672 0xd246a082a3054e 0x174a037c33715de 0x28fc0448d9b1386) (w 0xa4c15182f31a82 0xbdc17f82330672 0x1bc1a38349158e 0x7c19b8001162e))))))))) (q (q (q (q (q (q (q (w 0xbdc17f81f480df 0x43e1a382a3054e 0xcdc037834915de 0xd1a037c001003e) (w 0x1bb4672856b023e 0x1bc578801f0032 0x128c4e141238002 0x28fc2328d9b148a)) (q (w 0xbfc19c82f30ba6 0xa4c1a3808905ee 0x48c044c2a3054e 0x2bbc000801f162e) (w 0xabc0c341238002 0xbfc00c8c2b023e 0x2c5c044411f8466 0x48c1a38ac7023e))) (q (q (w 0xd240378001003e 0x43c3fa406f8002 0x2bbc000801f00de 0x1be00083490002) (w 0x2a0402cc0591b0d 0x600f800100de 0x1fdc40b80611075 0x2292037c8f11142)) (q (w 0x210a044c8f5011e 0x1ffc454881f00c2 0x40c14c408f91f2 0x47e21086f0821f) (w 0x48e44d851d0f7d 0x13e110804f03cd 0x1fdc3e78cfb1225 0x5460e881d503b2)))) (q (q (q (w 0x47e0fb841b023d 0x55619881390629 0x2f82078c4ed01e1 0x226440487bf00fe) (w 0x1674027859e82b7 0x1e144ac8ac50af6 0x25cc31689c10c22 0xc843f182bf0946)) (q (w 0x16bc01b82f7060a 0x15640ff825b068a 0x221c1318cd51516 0x2204524830d10de) (w 0x22242c186651116 0x2be443f404f911a 0x21e2023c87b008e 0xc64023816f018e))) (q (q (w 0x9ec191810304a2 0xad4424806d0fc6 0x1ef412e81cb03b6 0x6ac58b887f099e) (w 0x22142c1801910f6 0x327c311888d1112 0x4ec62240478526 0x196443e84dd08a2)) (q (w 0xd430e8103028a 0x2d0c403806d0fc6 0x7640e781df03c2 0x188c1a283b7008e) (w 0x2214445804f193e 0x292400f887b0032 0x2fc48540478002 0xd1c1818214809f))))) (q (q (q (q (w 0x402383490f16 0xf6c0e78518808f 0x169c067861b099a 0xae42e181810cae) (w 0x1e2c191886f05fe 0x2c5c2f78df702f6 0x11c05fc2e31492 0x67414640478002)) (q (w 0xc0c66a811d006e 0x31e52483451ac6 0xc8c19d819b05e9 0xa8c1538a8b02f6) (w 0x31e52480c70682 0x210c41d806d132d 0x319448340cf907e 0x47647a893911c2))) (q (q (w 0x242c3eb8ae311c9 0x25020b1c207127a 0x24c208ec163023a 0x30fc08e893502a2) (w 0x16bc3b2857d019e 0x9e40c084bd0cb6 0x6ac08c8d4103c6 0x9430582ab0526)) (q (w 0x33e07180fb0266 0x1c1c00a849d0699 0x274c52b86fd0dea 0x6ac13780cf0226) (w 0x8ec1558293018e 0xbd40718ab10496 0x2a2c19183410676 0x11c15382a302f6)))) (q (q (q (w 0x196a00ac0011492 0x19428087af1812 0x26f400a81d901a2 0xcec30d82f501c6) (w 0x2a2c012817b0646 0x29241a082a3054e 0x560008047018e 0xd146b183030261)) (q (w 0x560008a49002a 0x327c02182a704c9 0xd243c58a8a8087 0x2c5c021801500cb) (w 0x359200ac001008e 0xb8c1568043998a 0x29240238015018f 0x26ec41e40158002))) (q (q (w 0x24544ae8d5c808f 0x33e48b89191226 0x7e00a801f0fe9 0x34602080491151) (w 0x34426282931ac5 0x1c44340411d8082 0x226c3df829d053e 0x227442588a10fca)) (q (w 0xcfc06888a9114a 0x86c69f41318082 0x2ac51e885f0352 0x137450e8ce315ea) (w 0x289c4c480f71316 0x265c30583ae82a3 0x54448b89131236 0x72c0e38d410262)))))) (q (q (q (q (q (w 0x63413781ab039e 0x46c2801f1a8a 0x1e4a0b1c015144e 0x2f8c1b883771572) (w 0x1ea42f487510812 0x335c02085830ece 0x13146cd80550ab2 0xa9c5648a450ba6)) (q (w 0x1e2c1a585870526 0x351400a8a2702c6 0x2afc4344163803e 0x2ac1df8d2f186a) (w 0x22941a688a082d7 0x184c26741779152 0x5de0bb863b1282 0x262c0b9c13702e6))) (q (q (w 0x361407b816b19c6 0x71c0988d4102c6 0x6340d581cf0396 0x5ae00a801f04de) (w 0xd140c3c2930411 0x265c3b3818b8c16 0x244c48d863b19ae 0x5ac44d89171232)) (q (w 0x71c0988d410002 0x6340d581cf0396 0x5ae00a801f04de 0x1c342d7824f0b51) (w 0x18ec02086690eda 0x2b242628d9b00aa 0x161c14982a70416 0x58c0b5878b0696)))) (q (q (q (w 0x7c6a28015162e 0x245c062891a82c7 0x70c17b8a2702a2 0xc140e581311a82) (w 0x6340d581cf02c6 0x4c600a801f04de 0x2af45258cf70f99 0x11946cd8055198e)) (q (w 0x7c0008131193e 0xc0c18282ff05ee 0xd040e581cf0356 0x18ec564413182c6) (w 0x128c0208d9902a3 0x13146cd8055157a 0x4c45198465148a 0xbdc17f83050606))) (q (q (w 0x4c600f801502c6 0x35140d583d90239 0x10444d864505ee 0x35141e0825882c7) (w 0xa3410d82eb15e6 0x75404e804d051e 0x2be444a81630556 0x229444b81ab151e)) (q (w 0x22a4079889b1142 0x110c145404d8082 0x474149809d842e 0xc140ed8d450092) (w 0x10445481ab009a 0x136153809c8093 0x196c4ff85011131 0x81c3c285af0e42))))) (q (q (q (q (w 0xa4c1d7860b0c4e 0x160c4538d45068a 0x6c043409d914a 0x49c247857b01de) (w 0x1c844ac8b7f024a 0x1e443c2825b0d42 0xbfc181862d0022 0x53c3df809d05ee)) (q (w 0x78440487e5151e 0x160c02481d903be 0x212c45088a30ab2 0x225c45388a5113a) (w 0x402088a9113e 0x4c400f826f002a 0x43c22740118356 0x291452584651316))) (q (q (w 0x2ecc3d9404999a2 0x102467187c50f6e 0x1eb44ea898b0a3a 0x2762da811e810f) (w 0x1c3417d85e90c1e 0x3143e4895d132e 0x22e442e89150fe2 0x2464489891b121e)) (q (w 0x3504334876d010e 0x40c1c98ce281df 0x245c41f87fb1316 0xa4c077810f91ea) (w 0x350402482d3068a 0x289c0088d45009a 0x5400f81310356 0x47e155834481df)))) (q (q (q (w 0x13d2077c01f01de 0x88c17e841d0dc6 0x1504308894f0af6 0x25e42c18d991316) (w 0x2af452585590ad2 0x2b242e98d9b00aa 0x259c3d689d506c6 0x1362092c7a90ea2)) (q (w 0x102467184dd0c2e 0x27544c5854101ee 0x272093ca270f5a 0x1c342f4860f0446) (w 0x1db44ae89971b32 0x243c48d89130cd2 0x1f2448b885d1172 0x49c48c8915019e))) (q (q (w 0x49416983450526 0x13451387a90ea2 0x5400f80011a8a 0x15424e8a4a809b) (w 0x2ccc478409d948a 0x1dc34240cf893a 0x65c084810709ea 0x126c09c85290a4a)) (q (w 0x22a440f88430fae 0x23e443688cd1252 0x127406788f48213 0x12142bc40cf8212) (w 0x20d44ae8559173a 0x246448989151026 0x33c44d88eb122e 0x74402683450526))))))) (q (q (q (q (q (q (w 0x4c4077811b03b6 0x1eb44ea86af0356 0x19a43b687a90ea2 0x13600a8a270022) (w 0x259c4bc860b0049 0x1bc04483450f52 0x1abc0d581df03b2 0x1ada067ca270f5a)) (q (w 0x32ac2538be30202 0x1f143f68559173a 0xa447b8831101e 0x33c0a780cb071a) (w 0x1c342f4856707aa 0x1bc2c183450526 0x77c0f08089011e 0x4c4000804d03b2))) (q (q (w 0x1d443d686af0356 0x44334876d0f52 0x1ba026c015144e 0x33e044808f1b32) (w 0x3146cc851d0f9d 0x3166a087ad13aa 0x18444c5841913d9 0x1f4c2c4858b15be)) (q (w 0x3144988941122e 0x1ea44b38c271356 0x14743eb40c59a82 0x75406289431236) (w 0x3504024825b019e 0x1eb44ea86af0356 0x1dc382837c8093 0x2f8c29a810101fa)))) (q (q (q (w 0x2f445ce8653095a 0x1f143f68b6d0ab2 0x182c47b8831101e 0x253c4a886290052) (w 0x33c2c1814f0196 0x784044808f00de 0xc14181804903b2 0x1d4402682f705fe)) (q (w 0x1eb43d486af12ce 0x540008a270022 0x58a008c1ab0262 0x37444144029823e) (w 0x1360a884c48093 0x7c098811f03c5 0x265c3058186818b 0x6ac04389131236))) (q (q (w 0x43c334876d1a82 0x2462043cd410356 0x5dc065c89b0c76 0xd141498087026e) (w 0x35040d580c504ba 0x5400f81310052 0x1341cf40298002 0x13146cd8055157a)) (q (w 0xa417b82ff0606 0x4464f80151a82 0x1a7c31640298002 0x1cfc24489670c22) (w 0xa7409185830846 0x226c3df80f3043e 0x229444e884b1142 0x47406888a9114e))))) (q (q (q (q (w 0x3ac20f40878082 0x338c26e83bf08b6 0x2c5c4c5898901ee 0x244c0c58996818b) (w 0x74418280c51236 0x46c04386690eda 0x76c0008011193e 0x31600a81ab0052)) (q (w 0x65c204868719c5 0x32d441f898b01ee 0x1eb435780c5122e 0x76c04381d10262) (w 0x4464f80290236 0x31600080150356 0x3464a0863b1149 0xc1406281730195))) (q (q (w 0x540d5802903b6 0x108c1308a30818b 0x22c447688f10f8a 0x42425284a9093a) (w 0x1db43d689d50d5e 0x106c2f440ef8cd2 0x19e454d8a4704e6 0x7403b8485020e)) (q (w 0x128424b8b9d003b 0x20d43e4895d01da 0x243c45c885d1026 0x226c47589131236) (w 0x1eb435781ab01de 0x19a43b687a90ea2 0x23d424e891680ef 0x18ec45440ed9286)))) (q (q (q (w 0x316c07940ef928e 0x1dc06580ef093a 0x74404380c501da 0x190c014811b03b6) (w 0x16640d58131002a 0xa60088001193e 0x13743c28c7f0cb1 0x27fc09d8c470e42)) (q (w 0x196c2d7820680ef 0x2db428080878c16 0x1f9414980771132 0x1de0ec880903be) (w 0x35b2062c27513fd 0x22944508a8f00ee 0x22a444f8897114e 0x77c64f804100da))) (q (q (w 0x25e417b818a8197 0x1db4067808f00de 0x1ea433486af12ce 0x77c0ec81ab0f5a) (w 0x77c0ec81ab013e 0x6ac17b896a80df 0x228403b8344813f 0x5f203bc1030c76)) (q (w 0x207409c8b711482 0x27c03b8933114e 0x5fc0ec81ab0206 0x1240f0813703be) (w 0xd640688de50a02 0x54065806f01de 0x40088131003e 0x740cb40498052)))))) (q (q (q (q (q (w 0x1abc3a8876d187e 0x1eb43d486690272 0x1f9c3ed87dd0f66 0x128c2c187f30fbe) (w 0x10425084970096 0x1be358808e803b 0x2aac0c38d631489 0x65c31480750c16)) (q (w 0x1abc4b3876d0242 0x1eb43d48669187e 0x160c41887ed17a2 0x6ac037804b003a) (w 0xd6200ec14f0082 0x12e0bf80ef0946 0x12c00e815d1285 0x7640ef81e10092))) (q (q (w 0x40088c9f0052 0x46098801f002a 0x7602681351b31 0x54262804100aa) (w 0x28cc69d8d9b157a 0x274008878b003e 0x4469d8a330f16 0x10400e4029803e)) (q (w 0x28cc3c58d3b098a 0x190414989a2803b 0x140418284bf0696 0x155c2a984650812) (w 0xa400e84930946 0x15455e80410b06 0x34ec6cd84c5148a 0x4008878b1466)))) (q (q (q (w 0x20a2008c01f002a 0x1a3c063401582b6 0x4008801f055a 0x7628982408023) (w 0x15541a487650cb5 0x38c6aa401f8a26 0x2bca014c1190026 0xddc4714049877e)) (q (w 0x13621380728097 0x42c247804b1265 0x1be5e2836e8097 0x8da039c5ef12f9) (w 0x10041b2836b07ba 0x109c0374077982a 0x16bc677408f86d2 0x2ed42f9409d8526))) (q (q (w 0x3a418c82f50462 0x15c579409f81c6 0x11546cf405f80be 0x33e1d38b508197) (w 0x176a068c0a71391 0xc2074c031039a 0x329c06840ed8ef2 0xc400189dd15ee)) (q (w 0x20f429988f281df 0x2c3c2d88acc81e7 0x59c06640f78cbe 0x2f542f583488203) (w 0x2cbc0f58a81020f 0xc60984cd0aaa 0x2940e78b1701d2 0xc408b89c91526))))) (q (q (q (q (w 0x2cbc28088e68213 0x2d6c3e181eb0d12 0x1404120410f8062 0xcc41a388e705fe) (w 0x274372411b8062 0x43c4eb811b0e36 0x2374406823d0ab2 0xc6a04ec89511c6)) (q (w 0xca44f18c05058a 0x1c6c1d886cf065a 0x1564331822d0baa 0x203c62083ed047a) (w 0x23c445888ed112e 0x2d0404e853111ee 0x2945a98a930212 0x54c0e789c900ea))) (q (q (w 0x3a408b80310266 0x40408b8031019a 0x45c06881170062 0x3dc509409d8062) (w 0x21e0438658814b 0x1d9c6108b5d0e19 0x3e4344896d11f6 0x23d4079807f0536)) (q (w 0x292068c8310272 0x2d2c38640a58e96 0x13543a5803517ce 0x2b146108767096e) (w 0xe9c4fb85a3108a 0x240188663072a 0x2a0c54f8a151512 0x20fc420883b0ab2)))) (q (q (q (w 0x12dc05240e9813a 0x5b428181d9003e 0x8f441f858301d2 0x20ec2ac8a831052) (w 0x2c5c4d780f31082 0x14cc3ee84a30006 0x2f9454480091722 0x27454f8a150062)) (q (w 0x215c0b68a94814b 0x1bc0a38c2103b2 0x2f4c2168b250f62 0x285454480090062) (w 0x3e60f0842e81d3 0x23ec00fc1d9003d 0x344080c0f7101e 0x160c07c87c50536))) (q (w 0x23c444b88f50ab2 0x2e4407480a511ee 0x2a0c54f8a890012 0x2f9458b89af01e6) (w 0x2740018a150062 0x21146108086814b 0x20fc3a5858301ee 0xe99052))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16912482398),(3,1026919682631073927),(6,1026919682631073931),(8,1048670),(10,47524322875165791460532466453152391200),(11,19084694424250957725304475070239090773818638117382170582990882),(12,95663820357678),(14,1139534412863766685),(15,139103926231197),(16,711639116379045935),(17,70375254507567),(18,1139544862251368625),(19,70730462464188057887441048),(20,6899870500373782519942),(22,16174530623),(24,1835103),(26,131953543463056),(27,1067478468093370536),(28,8855504605810728960144),(32,516155),(33,9335137994163367567528),(34,445706776968492761190770008203),(35,747786512751789650465547075598),(36,1058466322848006278),(37,103370758058997561430827030),(38,72845492303143909704466573),(39,111230030823545363965362224),(40,626468390340871099209384992926),(41,927820696128970767),(42,98967590600824),(44,132502695182382),(47,113809856487558),(48,708130115437997659825648148505),(50,139104328958112),(52,102816284008621),(54,10603716638),(55,76473450448206100537344194),(57,9335137998015013798062),(59,8892384605701536342214),(61,16174768303),(66,684626314170916880),(67,76472675203015411734609968),(68,5801363414084115209633526560047136),(71,76473450448203351556948162),(72,344405636910511688423648340675729368301740),(74,539797474283916647448687370378),(76,8117553796210056487051),(78,120407194656863),(79,72845455306074070300385414),(81,16174669991),(82,8080511669482516701279),(90,343038856682194527429620403550577699848217),(93,1085490667579605088),(94,9298244509314483323048),(95,139104395681966),(97,6789203551129057878159),(98,164715775148945458607670569150975611944974),(99,139104396017839),(101,19109680895795185690677187267669344262),(102,123705729695894),(103,109415276602720250028154922),(104,326709955367897963713938172293914739056657),(105,7505328437694192634765444486185044),(106,34760011924705551143452694),(107,5111677299174584857070750050795552),(109,126033542186047456325828627),(111,1139513522478547117),(114,873796744135131270),(116,2676342620159837838549949347024372497358643230),(117,120960977551507),(118,68916852364829479727792223),(119,14630838367),(120,114852565094406981922807837),(121,128653464518751),(122,1085495068646301872),(128,2609493461135827667987473867756555575318929436),(131,596758131666325327870489362592),(133,12618090910408166268950),(148,981834202629136455),(159,846816877571543629023542894614),(162,76473413586250298073448592),(163,1013424278790733976),(165,11342708881),(167,102264782659642),(170,94905289075238411090255901),(172,873792346625597578),(184,65893320073950822701056135),(189,1026923531391565992),(194,66498447125093785481150608),(199,2332702436106670082195404007612430),(200,1139534415481405600),(215,279806791001833873330267201553),(224,87421711687819),(228,1139498127167578203),(235,123709823778973),(238,9335137992516986142927),(248,873796743799586950),(249,124806650757288),(251,14905419600110310195234),(252,9335137989217176010933),(254,873797843311214726),(259,36574286196933771584536624),(261,107214464712872),(270,32644945066125572801159182),(275,7302553858654636807934968194465862),(278,264948790594866604011866636302),(283,1085497267870892232),(287,101166815207591),(291,121506236194840),(292,5132029054579331923503670416130208),(297,68917073743779361365590176),(298,1053944579064430763),(299,828761848379859091),(302,12349317265),(305,1139542662825017516),(312,8620303888645783627377463232553007),(315,101166882201753),(348,139104396075228),(355,1378133375302656018),(364,128657693171867),(366,986403777853776011),(368,1139542662825058485),(369,1974441),(391,101166748065926),(392,76171219020326789786992841),(393,11585037196439035723823),(394,11585104750433446281242),(395,11585104750433446215706),(396,828758000223346835),(397,11585104749883086422042),(413,102816485335207),(423,2028466290842674116885172300431366),(433,810742502202245148),(449,936862535504167106),(450,1139543212648308955),(456,1026922431611502712),(461,9335137988668561154249),(462,132506990485680),(466,1906700021816972425492386522808334),(468,2028466291749516073564784185065478),(471,1139544862251368620),(477,1085496717980852429),(483,8707921672962785788108),(484,1053955576194228362),(485,1053962173263995018),(491,1026942225639629000),(492,12349464745),(495,1135037413930541228),(518,130305953980587),(521,100948885029553636389298190),(532,14630510679),(536,1085495067438088337),(538,68917073725751215135105169),(539,103367400792108542938767439),(546,87421510377614),(548,8043694749677467713692),(550,2332724719933924086383570313297926),(553,103367400738063698075312153),(557,129207784562827),(558,14228807826),(562,810742502202212376),(567,119310971953354),(569,134704738664600),(600,12655015937498684342354),(603,123709823770769),(605,1013429227063165089),(607,981883686357368922),(608,810742502202146832),(609,9298244509318241714379),(610,837768498281513018),(620,9335133493865228107948),(623,87971601817747),(648,8412728729037172129949),(650,9335115476167445512386),(659,36876406899306595483246654),(661,100953939423923432374001678),(662,57491443542417847953778846112267059206),(670,47524647472956074956047890093449797664),(686,8855450582408893153424),(689,29922832695026112912244742),(696,12618581872587074895894),(702,936862533691826311),(703,70730204065589858589425678),(712,11585118278274758623261),(714,138546586230870),(715,15638003880),(734,2596457951153642103683162443218986),(740,579422437386288075773136437442),(745,1053941280395296874),(746,11142315338119512449038),(748,1080994218401956012),(759,16980517037),(778,12322888959833724805134),(779,120410483581133),(780,7545972485668694533214476157222994),(784,15637995688),(785,101716503920686),(804,109412288162616967747461162),(809,708167594684214036332414230542),(827,14905550244087023403104),(828,14351864145614343323654),(829,777502515631768517173306130479),(838,8412728729038447247554),(839,16175112368),(840,3547451),(844,3481873),(845,3514641),(855,3514655),(857,14647165183078376472610),(862,990912328437547147),(867,2777395),(870,1441849),(873,3481903),(875,3547439),(883,129206576603341),(884,1026919682966675598),(888,14942313105852063088706),(889,711649014735487006),(890,80273610948710),(892,80273610948722),(893,1058448728514674830),(894,1080944184179867760),(897,8265136760399987286172),(899,80273610948728),(900,72846082598962516693745837),(905,3481935),(906,3514703),(910,1053922586415644778),(914,86444136643141245315014673),(919,9335137998014477091017),(921,990912328773484690),(924,16443400371),(932,139104395952333),(933,8855148803289835233310),(935,9297857146967152361567),(936,3449191),(937,1026919682631098536),(940,5866762749257175728218),(941,68917073748282960992862402),(943,264948790558054204299589271594),(945,16174547089),(946,130307833077937),(950,3481969),(951,94905289007684416478355482),(955,68917073748282960456048834),(965,1482912),(969,927840490828922958),(978,3383667),(983,8634067138824843673804),(984,76171219020332837100937416),(989,76171219020332837100945608),(992,8154375214119725023388),(1013,19276138641317083673341247239772938254),(1018,102266259095598),(1029,1026942225639678146),(1042,123709018079325),(1067,1085491220020134095),(1073,14056963983500848717912),(1076,120960977633482),(1077,1053937981860438171),(1079,128655411290286),(1080,1135006073687965820),(1081,981870484633411611),(1089,8265123242997524987979),(1115,109413085282471),(1119,65893357053015609914392722),(1130,12765628834750780792858),(1143,2920964116040508360546514882527263),(1151,8892326058356624605360),(1193,11611136145),(1194,113813011112078),(1195,91276186993368266130579473),(1196,3383655),(1203,3449209),(1208,12765561280205473407007),(1212,13872496542763753201752),(1214,76473450479738993033724076),(1216,68916409543866678024216671),(1217,138549069258782),(1222,36574286196931022469922886),(1228,1058466873409683663),(1230,68916778559838786648817806),(1235,3547423),(1238,34760011924706101771681818),(1239,71032730817082911062605962),(1240,15839617219),(1243,86441553765684210439553055),(1246,16443400338),(1252,123705729663118),(1253,1139543212648366288),(1254,68917073743779359821660314),(1256,1085491219751624864),(1257,80273610948694),(1259,16174620832),(1260,1085491219751575712),(1261,1906744597028558015456429025345550),(1262,14631026783),(1265,3416379),(1266,2580767),(1267,113643491624267574021652505),(1268,1134987379708313724),(1271,14564253830),(1272,76472970819351584162988192),(1273,9335079445721024839833),(1274,9335079445721964413122),(1275,309521584070648513799190675530),(1276,139102986281120),(1278,111829918476951087208980530),(1279,103367622207080622914215958),(1281,111829918476951087208980562),(1282,67705712620638843091812430),(1283,1058466873409741007),(1285,302092432677621179267322363974),(1288,8412728724089973891266),(1289,138549069316191),(1290,13825720415),(1291,596758433196655324194147631256),(1292,15369715807),(1293,1134993975368638494),(1294,14765744323),(1295,16980418780),(1296,3449175),(1297,8670987648569691291822),(1298,1906764406486890646808698917437462),(1301,76472675612895760893886644),(1305,11745468576),(1306,9335079443522806939842),(1310,8633913992245169733770),(1314,98967590600790),(1316,2072805),(1317,1008905284121591904),(1319,3449203),(1326,8892357587952331268290),(1327,217903743633626957657296543758),(1328,16174743727),(1330,1085491219147604166),(1335,3416411),(1336,302084875895047835114516561946),(1337,711654509138894875),(1338,1134993976173994014),(1339,2744607),(1340,198094285153421644000561152017),(1341,16913268865),(1342,123155906568222),(1343,16107962497),(1344,16174653600),(1345,95668115595310),(1346,62871780463815627174445190),(1347,13423403142),(1348,15369224287),(1349,1139542662825017521),(1351,837756402310529047),(1353,1843353),(1354,120411087610010),(1355,13087522911),(1356,8892344067255361183910),(1358,981864992377716831),(1359,10604183647),(1360,1053929181136314398),(1361,8634085096041432768608),(1362,15033442406),(1363,95668787273862),(1365,11745435790),(1368,12550840490),(1369,132505715417264),(1376,123709823778975),(1378,3383659),(1380,98967590600818),(1383,8458307069008099142036405556232234),(1388,14056968482702026883146),(1392,1139543208956854358),(1394,1135037413930401964),(1400,123708816752792),(1402,120410416078987),(1403,14631419999),(1405,1053943479552794762),(1407,10588994098295986184221),(1408,15369617503),(1409,1053944579064004651),(1411,284757342233196325944452268058),(1413,10603716655),(1416,16443449524),(1417,120407261962387),(1419,227),(1424,72846488503903778604712080),(1426,1085481323139809415),(1428,927821796849270879),(1429,725166407867940880),(1430,1139543212648317098),(1431,123709823721632),(1434,76171182131347190535807180),(1435,76473450479740094625972418),(1436,11745362065),(1437,139102986346675),(1444,123705729695886),(1446,3416427),(1447,139102986543277),(1448,109412288198650713374015530),(1455,15637995654),(1456,14630568031),(1457,119858445148206),(1458,264946673646399610962649014289),(1459,131956025983071),(1461,1058466322915647686),(1462,139104597319899),(1468,2842911),(1472,711616023278788623),(1473,70730278001252019864174786),(1474,10551947470165694996502),(1476,13356005721448725102666),(1480,68917073739269163795890329),(1482,2170445636063934506370168323809294),(1483,76171219020335037466517712),(1490,114363102093451),(1493,12550750355),(1498,97318457368710),(1503,72846193360509895997669536),(1504,11611144337),(1507,13577744960948678787176),(1508,198094285153421643450671120401),(1509,114363102478471),(1510,123709823844433),(1511,279798327893830694733579763729),(1512,837755298369495067),(1513,1085491219147604103),(1514,8707921672960638042284),(1515,1049453076279804103),(1516,129206240657503),(1518,139102986313901),(1520,86441553689108172293513230),(1521,13208413754460270772294),(1522,123709756661965),(1524,9298212957725321977899),(1527,936862535235461255),(1529,711647911263723535),(1530,71032804631083553853604034),(1531,123709555343519),(1532,123709823844511),(1535,927828394320977935),(1536,623994626214566606479017214155),(1541,13577744960948678754352),(1542,123709354016928),(1543,68917073743777711762563266),(1545,8670987639222433071242),(1546,8634058125577939419334),(1547,86441110967250403264249873),(1549,104576695600647841765384221),(1550,86441406115155032525709329),(1551,9298244509318241714380),(1552,139103053267039),(1566,76171181577331859809353784),(1574,70730204164734479723225288),(1577,299607786669183913019509448718),(1579,1139543212647989422),(1583,16174743725),(1584,9298240006267967594703),(1588,87421308977238),(1590,2974039),(1592,109412288198651263398502474),(1595,114852565094406983399596124),(1598,132506990485703),(1602,132506722099345),(1603,15839617226),(1604,139104597401773),(1605,1103511116020621519),(1606,120960977592525),(1608,102814673199251),(1610,9298244509316563935374),(1615,16980467885),(1616,139104597450987),(1620,97318389809238),(1626,8855274911783164182555),(1628,76472970819351583693226144),(1629,97318524043280),(1630,129206173704365),(1631,1026919682966675591),(1632,68915929865480813361356946),(1635,8412526042313250930856),(1638,873801143859667114),(1640,810742502202261534),(1641,13355929156955920621615),(1642,16980476084),(1644,132506923172013),(1645,932337493050908815),(1646,12550873258),(1648,8634067138824709456076),(1650,9298172442926029996188),(1652,15385071005063971299375),(1653,72846377841457033391915177),(1655,132506990280872),(1658,72846340947976033335263408),(1672,1135028616763613340),(1675,932341341542989959),(1676,1080994218401956011),(1678,7490215850328657715346),(1682,100949106403997718168330257),(1687,1058466322915647630),(1693,11745435808),(1694,1080981022584717456),(1696,15033630809),(1698,12349464749),(1701,1085466478122352670),(1703,9335119933581074186256),(1704,8892344068353730928655),(1705,8634058125027780444298),(1712,1085464278830768296),(1713,1482928),(1722,8744810635518130127023),(1726,8855419025868774957083),(1730,12349333661),(1733,15101001887),(1738,1085481323139948679),(1739,828761848379785363),(1741,1080962878159519856),(1759,1139544862251368629),(1762,6125867118507732276264404146053134),(1763,8855491099955487432747),(1765,132503500431505),(1772,16912957563),(1778,14631256187),(1787,1139513522142937256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1303849 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc2c086cd13cd 0x8b43ae829312ce 0x2f4c21683a70b46 0x8f42ac84a301d2) (w 0x20a4420883b0fba 0x2a0c54f86630a66 0x2e44052809700ea 0xc45f28a890012)) (q (w 0x402074c09d142a 0x23d406885830536 0x2b82068c0f30062 0x1dbc47d82e31ac6) (w 0x1a44418880f17a2 0x156433185a30ec2 0x225c11e88f711e2 0x140c0eb40f79506))) (q (q (w 0xe9c116829301ee 0x8f40688bd3085a 0x23c444b87c50ab2 0xc407980e911ee) (w 0x25c03a8a83153e 0x26bc052809d142a 0x2c5c04e8a150006 0x31846458b6c812f)) (q (w 0xefc6978bd31422 0x25c10d80a9147a 0x240018031162e 0x25e04e8a151512) (w 0x146018805100c9 0x198c23e84831415 0x9c43c6862700cb 0x1445098a1b0b62)))) (q (q (q (w 0x3cc32f88411542 0x2a7c41d85831506 0x81a052c533107e 0x29404b40e980ca) (w 0x14404b40a5813a 0x1b1c16340f7813a 0xb5423180d901a6 0x18a430189fd18ee)) (q (w 0x9c43c6877b0f3e 0x3dc50985950b62 0x23c447a85590b06 0x198c32f80a511ee) (w 0x25c1868a9f0972 0x29604e8a8301e6 0x1c62f82b10e11 0x1eec261859310de))) (q (q (w 0x2945e9842d017e 0x28545f280971512 0x196a052c031013a 0x2a8407440bf9842) (w 0x21044c185b10b06 0x34e299883f1076 0x23d42ac85830b79 0x284c06988f711e2)) (q (w 0x198c32f8d19017e 0xc45f280f3153e 0xa3c1498d170476 0x285405280a90436) (w 0x7e400340d3813a 0x10b459282a90f76 0x345c147824301a6 0x2f94052821b0152))))) (q (q (q (q (w 0x285454480090062 0x2cd204bc097013a 0x28446458b1716da 0xefc5e98bcb084a) (w 0x2745448a15012e 0x2607780090062 0x20fa04bc05f1691 0x27641d884113ee)) (q (w 0x2964e985330de5 0x2a647885331075 0x34e47a8533107d 0x27641884a30139) (w 0x23dc2ac8ad918ed 0x16c454f809d0a66 0x137428082471426 0x43426d84d5074e))) (q (q (w 0xc433180e301ce 0x29406980a913ba 0x280a04ec0f30012 0x26343c284870f4a) (w 0x21a06cc06512f2 0x14cc3ee874b0946 0x1f142ac80d0810f 0x12dc04388f7112e)) (q (w 0x2a2454b80511722 0x27740188a1517ca 0x2a0c54f80f301a6 0x1e344bc40519842) (w 0x2a844c1827100ca 0x21e2c185331082 0xbdc15f830f05e9 0x1e343bd862913fa)))) (q (q (q (w 0x23dc2ca855904e2 0x14450985b1010e 0x160c079865f1506 0x34c004809d153e) (w 0xa8c6ba40518152 0x21e32d85d91a8a 0xb3c1938d19017d 0xc450a8be502d2)) (q (w 0x2f94610808713ba 0x2944ee8031142a 0x362028c0510012 0x14cc4208aa11306) (w 0x1e5c00b40878b06 0x1d7456289670ece 0x197c4fb8b89094e 0x15642d885830cc6))) (q (q (w 0xdc44ac8be2802f 0x1ddc63b84010f2e 0x156401880eb09ba 0x5c5c887ec813b) (w 0x23dc2ca809d074e 0x21c42a88b111da 0x3cc54f80511426 0x28545f28a89152e)) (q (w 0x34c05489dd0062 0x3aa00bc009014a 0x5c1df8c611842 0x277458b8009014a) (w 0x13f422e4017942a 0x14601884db09ae 0x277400583c100be 0x5e50a8009002e)))))) (q (q (q (q (q (w 0x2f1a043c4931799 0xe9c3c6846f0eda 0x197c24989f712f2 0x100204ec5830b62) (w 0x2db2054c35506ae 0x176205fc2051622 0x140432d80bf140e 0x3b2068c03117ca)) (q (w 0x287450f80d1039e 0x34601880170a02 0x21a2069c1650d79 0x2ca206cc36907ba) (w 0x39e075805102ca 0x3a608a81610199 0x3642ec83c51652 0x344073865b017e))) (q (q (w 0x2400b80310a02 0x5c018850117f2 0x1be4306809c81a3 0x1bf4383871d0dea) (w 0x2401880e913d2 0x34c58b80d118c2 0x5c0188bf9002e 0x5c0748030813b)) (q (w 0x1564032886281a7 0x18342d8864d0b06 0x1c1c38e86f50df2 0x197c4f486fd13a6) (w 0xf0402840658cc6 0x24069806502ca 0x2c5c0688c61002e 0x2d22032c09d09ba)))) (q (q (q (w 0x2ca4018801702ca 0x276032800901a6 0x59404e805b00a1 0x5c00480d31652) (w 0x25c018406580ca 0x25e00b80a10012 0x24204ec0cd0061 0x15544fc83fb1826)) (q (w 0xd1a048c03113e2 0x327c52280a18606 0x1e2c57880910492 0x22cc4748a190392) (w 0x57c4e480ab039e 0x31a400489d3013a 0x302a048c0310852 0x1f140a3876d0536))) (q (q (w 0x26046728a930f3e 0x2d8c048874f01e2 0x225c0e789c90156 0x2740a6815f101e) (w 0x23a450c80310cbe 0x274c47b88b316ce 0x10a447c8c690012 0x2d9c04b88f90b06)) (q (w 0x10a400b8b1716c2 0x5e0328af700ca 0x2941e08ba500a1 0x5c018842d0012) (w 0x8e404f405193ba 0x2acc0378597152a 0x101454280c10862 0x215c2aa89ef018e))))) (q (q (q (q (w 0x2a2454b80090a02 0x277400b8031085a 0x2f64600406580a2 0x10b430b8a890976) (w 0xc42037c9dd0062 0x1554237875b17b2 0x185c5448a9713a2 0x2464ee8031085a)) (q (w 0xdbc64a81e10159 0x244037885709fa 0xc42168617152e 0x33d204bca8913ba) (w 0x2dac0568b5f0182 0x10b400480970092 0x1440058a89152e 0x244037885709fa))) (q (q (w 0xc44ee801700ca 0x29846ba8a1680a3 0x2a5c5c8807b055a 0x140c21686171512) (w 0x194048806f10ae 0x144018801713ba 0x2d7c1428cf480f7 0x2f640248b6b0b5a)) (q (w 0x13f40288b1700f6 0x194048806f10ae 0x5c018842d0012 0x1265448a9713ba) (w 0x1463d8856d0985 0x12421685011581 0x130a032c0170062 0x11bc1df80510742)))) (q (q (q (w 0x1242168bf700df 0x19603280170062 0x27bc0478b3700ed 0x10b40048bf70736) (w 0x286402480170062 0x1ee03284291166 0x2d7c5438365183d 0x2b04018408f80ee)) (q (w 0x11c426f851e8123 0x24601880910a92 0x11bc04883c31539 0x23c37381cf13a2) (w 0x5c018842d0012 0x12603d80650092 0x1962b6856f0bd9 0xc40248ac11429))) (q (q (w 0x2ca422e82dc80f7 0x1ec27e85491626 0x28540188af70012 0x12450a8bf70092) (w 0x4c594407b8062 0x264594400f801e 0x242a684691626 0xc457b84fd142a)) (q (w 0x1ec52e84fd17f2 0x2bdc50a8b01001e 0x12401880170012 0xf045d284d68013) (w 0x4e22485ac801f 0xf1a00bc1cf1399 0x19ac4a240318b86 0x19ac00840498ce2))))))) (q (q (q (q (q (q (w 0x19ac336894280f7 0x240a484c6811f 0x42048cb8516f2 0x24008409794f6) (w 0x276204cc66b0023 0x25a04ec511038a 0x2de446a40978012 0xf841f28236813f)) (q (w 0x2ae3388010814b 0x2392024c0491295 0x155a03dc00900f6 0xd9438140c18872) (w 0x34e11e831a81a3 0x39e472867111c1 0x3a649e86711271 0x3b64858671120d))) (q (q (w 0x3be46b867311c9 0x3c6525867300a9 0x3ce4218671107d 0x245207bc6710fad) (w 0x1fd411e8b030ce6 0x30207cc009061a 0x19c449840c183c2 0x10543eb4101926a)) (q (w 0x23c02441098ce2 0x20a457f80148093 0x5644c88ab1012 0x23e004809f032d) (w 0x8da04fc8bf0641 0x43e52485c30a2a 0x122a08dc0090331 0x240cb411d8012)))) (q (q (q (w 0x48600484c8823f 0x123a091c009098d 0x2424841258012 0x4c6004848c824f) (w 0xfca09ac0090995 0x241fa41378012 0x54600483f6828f 0x1d7a00cc0090031)) (q (w 0x244ed41538012 0x576004865282b7 0x14f20b1c0090fe9 0x241d241658012) (w 0x8e004802282d7 0x30f2010c0090041 0x2409f416d8012 0x5ce0048412827f))) (q (q (w 0x182044c0090111 0x2400040618012 0x12e004804a8003 0x2892062c0090189) (w 0xf7462640098012 0x5de21685f10706 0x220beca6f0241 0x17c2004c6610206)) (q (w 0x20220bfc5c7197a 0x226444a88a3172a 0xeb429588f2830f 0x16444f28be08317) (w 0x23a44078831112e 0x114400a419391f6 0x2e043e240159132 0x1f1c03f8832832b))))) (q (q (q (q (w 0x666040811a832f 0x56a0cec65d159d 0x51a0adc3ad047a 0x3840c441a194ee) (w 0x62609c811e81c3 0x236049808d0df1 0x6fc049c1110ff9 0x1be2088c1c10faa)) (q (w 0x44608a8111022e 0x44440e81bb0125 0x8633a80208127 0x32ec064812d0695) (w 0x4ac12e41118faa 0xaec0108940822b 0x32409682768043 0x15c088888b0042))) (q (q (w 0x863ea87fd00d6 0x32618583091591 0x38c01081130df1 0x1be2010c81d0ffa) (w 0x20740358113021a 0x1ac08a818280d7 0x1ff43ea8021103a 0x21040da81b70362)) (q (w 0x972010c1ab0126 0x6c43ea881d060a 0x68c420806b836e 0x3612049c0210356) (w 0x124c2934111860a 0x3246e5812f1282 0x379402084e512a6 0x3740b088a71212)))) (q (q (q (w 0x26c04688e302be 0x44440e81bd0faa 0x24c0358841034e 0x69a035c0210356) (w 0x20740d1814d011a 0x6fc0dd88410faa 0x8403587fd036a 0x23fc2aa40218356)) (q (w 0x2502035c2bb0876 0x10d44a3806b0156 0x24640d588cb124e 0x2ac4a3406b8042) (w 0x2bc423a8184811b 0x2a044658927177e 0x8448c808d1282 0x2522049c1ab00d6))) (q (q (w 0x251c04985130132 0x42049c0211232 0x2744a489410cda 0x210404985530a26) (w 0x249c03587d50366 0x8448c81ab1196 0x1d8c4a0406b8ffa 0x20740dc87d5011a)) (q (w 0x1ae0d587fd00d6 0x1ac0108a931231 0x2c2c14d89568043 0x19cc4a3406b831a) (w 0x24e3e085aa811b 0x26616780e3064d 0x136201804d00c5 0x2f22031c4510269)))))) (q (q (q (q (q (w 0x297a04dc661082a 0x2994201837100ea 0x1c5c4d3811e813b 0x2040d081988157) (w 0x2d9441a40c98cc2 0x24d206ec7c9122a 0x197449e894718e2 0x18e1d380628223)) (q (w 0x3860ab80e109a9 0x1e403e80ff0cf1 0x186413e810b0f02 0x1d7423386d71442) (w 0x180c2d181530ec2 0x50c538407988a2 0x1eba03ec65d08a2 0x143c3a440ff8a02))) (q (q (w 0x1974258811c822b 0x4c41d48136823f 0xde41b98a210e26 0x46c06486ab0d5a) (w 0x322095c0810cc2 0x276465c40c98206 0x173c2e18ce0825b 0x140439789f4825f)) (q (w 0x4dc53b8c16826b 0x2ae0558136829b 0x2482064c3770191 0x22620a9c56d1396) (w 0xc5a06ac8a701aa 0x40c098415793ca 0x62c09b41318946 0x5860ec878a82bf)))) (q (q (q (w 0x1ed43ed81030331 0x60e0d581e103be 0x4452286711951 0x124000418591f2) (w 0xc0c17f81848003 0x6160d58349068e 0x62e12182a31999 0x3620ccc4e50241)) (q (w 0xc8206ccae507be 0x210a0d0c32310d6 0x7c53f41a394ea 0x1a342e4401f8092) (w 0x2040a641a586de 0x6660a18198829b 0x10140d3c39707ad 0x5f407641b18806))) (q (q (w 0x12409285010e46 0x23841f583e911ea 0x4cc26e84930362 0x2d242aa855701f6) (w 0x102449281cf1392 0x22220bec0750cba 0x20404587d31672 0x15540d385568363)) (q (w 0x6c44708403080a 0x220d3c075124a 0x12425185011afa 0x7640d588f51286) (w 0x20fc1b881df0ff6 0xee454a836e8363 0x249446381331afa 0x2447a41b5907e))))) (q (q (q (q (w 0x153c2498397036a 0x100c20283710362 0x1f4c3fd808111c2 0x6ac0f081d903be) (w 0x10240be883f034e 0x2846cd417d80ea 0x941a441a78f16 0x1e2c58881a71912)) (q (w 0x245c20480490aae 0xf741df85d8804b 0x153c32d88e1017e 0x297c280837709a2) (w 0x314c2518907088e 0x25044a188f5018a 0x20fc40d80490812 0x23d205fc66102fa))) (q (q (w 0x1fec41f80bf0206 0x7640ef81e10fa6 0x2fe49881ab039e 0x196426a87390645) (w 0x2fc012417d8a02 0x347426a4025922e 0x35140bd40bf89a2 0x85c492832105ca)) (q (w 0xa0c6b18752834f 0x85c49281a70486 0x6c611f8baa834f 0xbd20dac6610021) (w 0xba41a241b799ba 0x249416482cf1982 0x69c0db81bb918e 0xc041838d9a836f)))) (q (q (q (w 0x5b41708262837b 0x90c0de87fb0946 0x250c47a81b7049a 0x6d40dd82f505ee) (w 0xc0c6cd416d834e 0x5b4173806905fe 0x15c660828880d3 0xc941908925118e)) (q (w 0xac65f828880af 0xb24177805701ca 0x249446380990642 0x434014405782da) (w 0x92c0ac802b0dfa 0x303a014c16d118e 0x186c28088e1133a 0x1f4c1d7809f0192))) (q (q (w 0x1243398025003e 0x4415581ab14fe 0xcc3fd83470dd2 0x24c407186fd0226) (w 0x2494178832311ea 0x56441f82431286 0x5b403488c70496 0xa3c02b8029049a)) (q (w 0x1bf200fc0570052 0x92c00f821b0362 0x202200fc05700d2 0xa6401881112e2) (w 0x15e0ff85d119dd 0x21a2034c66b128d 0x1742d585c30aba 0x1be41e284d709a2)))))))) (q (q (q (q (q (q (q (w 0x269c0da811a8133 0x153c20481370e2e 0x229a04fc8410042 0x251c0be8c530082) (w 0x111c0ef88f70ffa 0x232c49384d5139a 0x39628088410102 0x102447b86151265)) (q (w 0x25043898b370a9e 0x10460b8bcf0d5a 0x3940998169114e 0x249c07583a7077a) (w 0x20428080211196 0x140404c88e31082 0x314c4a340218faa 0x27a016c841005a))) (q (q (w 0xb42ae8869074e 0x1ff43ea81030102 0x238c2a981df03c2 0x111c47b85011082) (w 0x140f08020805b 0x11a422e80ff04a6 0x33842808927005a 0xb60718c908043)) (q (w 0x23fa04cc07f02d5 0x2a8c489409f9016 0x39603f87ea81c7 0x436280850f0795) (w 0x24a089c50f169d 0x19cc011409384a2 0xbfc52580550c46 0x40c08d41598606)))) (q (q (q (w 0x2ae1d680aa82db 0x69e41a8a7d0045 0x22a44858b0311dd 0x6c60b180230ce6) (w 0x6c444d80dd11f9 0x6ac14982bb034e 0x3760b1878b1ac6 0x2c0c07c86731135)) (q (w 0x2a605488ae836f 0x196a001c00300bd 0x15f4203876505b2 0xb7c0fe83230066) (w 0xa441478dbf0496 0xa3c374802d0df6 0x100c3b28514805b 0x1fc0b6405f92aa))) (q (q (w 0x200c3da87db101e 0x366c338805482db 0x52c3c58bc10377 0x440a5ca7f03c2) (w 0x64581806a837b 0x304c031804e80d7 0xa6c22d85af135e 0xf6400c806b17aa)) (q (w 0x1ab4537876d0da6 0x251c0808c1d0d52 0x210c09c8b1711f2 0x2840ec81cf103e) (w 0x1f5c46789f30ffe 0x7fc32e86711152 0x12453f83030406 0x18e18183d8809f))))) (q (q (q (q (w 0xe9c0748dc716a1 0x2d3428084d11332 0x63c354844701da 0x6403f811b18a6) (w 0x19740d9810300c6 0x23d425181011282 0x29fc46389f30ff6 0x18e4a182030092)) (q (w 0xc0c0318d8b01e5 0x39c53f804f0fa6 0x13e0de8011036a 0x760ec878b0039) (w 0x73c42181030121 0x2844076802708a2 0x197426e850b0a02 0x29fc46789f30ffe))) (q (q (w 0x1aa013c92b0092 0x18414586ad0da6 0x73c1a2884305d6 0x196c4fc8bdd04ce) (w 0x23e44548c9f004e 0x27cc3ff81b9128e 0x19c440f892b119e 0x9e53f8049003a)) (q (w 0xe5c0768b6b0221 0x11bc25a810b074e 0x16bc508854f0926 0x29fc32c865b0c36) (w 0x251c467892b0092 0x3b4228809080c7 0x288403184dd0a02 0x18435486ab169a)))) (q (q (q (w 0x1e2c0e788430206 0x1ffc0dc802700aa 0x23e44a3881f13e6 0x22a449587d7119e) (w 0x12400e865d0ce2 0x2f9426c402794fe 0x3b422385011332 0x1aac51089ff0262)) (q (w 0x73c07980890206 0x23d44a18d9b0f16 0x29fc46389f30ff6 0x62031c9250092) (w 0x1aa41458b4d19a6 0x73c1a2808905d6 0x27e45ee85af04ce 0x26b2035c8a50cb6))) (q (q (w 0x3b460a814306e2 0x142c28785011422 0x3a42ac806b09ba 0x6e42518063193e) (w 0x250440d89f30ff6 0x250c46387d311ea 0x4040138925114a 0x39c53f8049003a)) (q (w 0x13c0de8011036a 0x1543358870804f 0x18e0c4816c809f 0x1ae55388b717dd) (w 0x1f6c3f7807d0ff9 0x1f60c98a5f0fca 0x1efc3d988730011 0x2603e807f032a)))))) (q (q (q (q (q (w 0x1f603f80850329 0x48401483311219 0x1aa44f18a6f062a 0x137403e802982ba) (w 0x124c0a7885710e6 0xd0417a82bf0012 0x30340d581df03b2 0x32142f983bf17ea)) (q (w 0x27242cb80510346 0x1946ec80330702 0x100c1d3840506e2 0x147a004ca7b085a) (w 0xd9c64a81d9077e 0x2a1c4e8885706ca 0x1014201800913de 0x215a004ca7b085a))) (q (q (w 0xbc4f78a871a22 0xa64398028805f 0xa400ac015114d 0xd0417a82bf0326) (w 0x137468885970be6 0x2522019c1ab1bb2 0x191c400890d08a6 0x1aac4f18a21062a)) (q (w 0x21cc0ae80290d52 0x566ec8193002a 0xbfc1a08cd9000d 0x124c00a82bf05ea) (w 0xe9c015803310ae 0xbc2008077150a 0x10b403580650032 0x77c0f081ab00ea)))) (q (q (q (w 0x29ec0e781a303b2 0xa60348948802b 0xbe08d8063151d 0x24dc49f8be9019d) (w 0x19ec1cc866b0802 0x29ec2168065172e 0x1aa44f18b4d1446 0x1bc42b868d005e)) (q (w 0x7640e781a3002a 0x640d581e103be 0x1d421680651bb2 0x13a00aca7b0052) (w 0x23fc15880338f16 0x2400a89d10aaa 0x29ec21680a900d6 0x6d400c8b170022))) (q (q (w 0x2601382e3004e 0x5606e81b11495 0x1fc3e486730fad 0x26f426a813302d6) (w 0x17ac007807101c2 0x142464686590cb6 0x6dc1a28293002a 0x2c5c2f7807302b2)) (q (w 0x6ac0ea81c3034e 0x3e17180110032 0x3c5408159068d 0x2a043c580f0801f) (w 0x2c5c596401593ae 0x262028c23b1606 0x336c06140638272 0x15642d183a700be))))) (q (q (q (q (w 0xd14008865d154a 0x672034c011002a 0x242c01d803d0ac6 0x50c09e81410166) (w 0xc6c19681750266 0x1a6c03482bf0626 0x1b3c36a89e3169a 0x233c495865d04fa)) (q (w 0x29f40e387ff127a 0xa4c15d87d700c6 0x4400a81ab068a 0x7f43ac84448077) (w 0x242c57a81f9164a 0x168c3ae8a4f00f2 0x23e41d385591a82 0x1974321805f154a))) (q (q (w 0x233c466886d1256 0xaec3eb8293127a 0x4400a81c70ffe 0x18c53e803b00ea) (w 0xb4c14982bb0fae 0x540d58055068a 0xb8c008808d0ce6 0x19cc454881f00a2)) (q (w 0x440078c570032 0xb8c013403b82b2 0x67c6cb8a0480a3 0xe00181a880bf) (w 0xf042d18c6d0ae1 0x66c0268d41074e 0x95c0fe800301f6 0xe45d8bb500be)))) (q (q (q (w 0x365408b81f902e1 0x38c001404d814e 0x71c02689151232 0xaec3e4806314fa) (w 0x1445258d630526 0xec44d88bb1026 0x197400c815904aa 0x540d581b5001e)) (q (w 0x240088c57036e 0x9c00485ef004e 0x3e31084048007 0x155425b81cf1509) (w 0x299201dc10d07fe 0x34007803b17ae 0x3d42f885d1000e 0xc0c17f842d00ca))) (q (q (w 0x30341cd84b4800f 0x1c1a089f10322 0x1e216806513e6 0x6442aa839b13e9) (w 0x36216806513e2 0x27d442b84730cb1 0x3e216806513e6 0x196400289bd017d)) (q (w 0x15241cd8397150a 0x160e781e1085a 0x1fbc41984a30139 0xee216890b11d2) (w 0x20c43e28b6511e5 0x269c0ae8046809b 0x1cdc09140478dae 0x134228804714e6))))))) (q (q (q (q (q (q (w 0x225c0a7818e80a3 0x6402887e51052 0x24ec5b2884080a3 0xec02888a70faa) (w 0xee00c807500b6 0x1cdc41e89711209 0x592023c047043a 0x1cdc4d3869101a6)) (q (w 0x11c0cb8a730242 0x2a3c06a889680b7 0xec20183a700b6 0x46417a82bf03e2) (w 0x354a01dc42d0032 0xa4c01d800b015a 0xe042f985af176a 0x30541b8839918fa))) (q (q (w 0x1442b81dd09ba 0x7840e7800f06ca 0x27cc003800d0356 0x10b400e80a900ca) (w 0x4432e8c570006 0xe01381b50012 0x358c17185ef0f25 0x1b4c0138dc50526)) (q (w 0x6ac41781890d5a 0x2ffc44a81d9101a 0x6d400c81e1039e 0x160138c570006) (w 0x275c540878b0f25 0x160018027000a 0x14004c07b11cd 0x3bc01140058006)))) (q (q (q (w 0x64001800511ae 0x9c5308003836a 0x331c02b88e6800b 0x1417f830300f6) (w 0x9c00182ad0d1e 0x331c1758a98800b 0xab434782ff0606 0x3c02b8a7a801f)) (q (w 0xbfc1818011198e 0x2984007c2ad0d1e 0xe0138003000a 0xbd2002ca7f0021) (w 0xc8419d8285005a 0xd14153817b00aa 0x19c4467818b1256 0xe440088049003e))) (q (q (w 0x19c449588cf0316 0xc00f801101ce 0x251c07288f8803b 0x6ea00fc7d7103e) (w 0x52c01a830301be 0x23d2011c0110092 0x1f4c40d894101ca 0x7c200fc01f0ce2)) (q (w 0x19642a580a91796 0xafc167801f0c16 0x116c07981ab0032 0x51400985a501da) (w 0xd1c0ec81cf162e 0x8c1a28cd51516 0x52c01a81b501ce 0x140088049003a))))) (q (q (q (q (w 0x25419140138006 0x116c01c822f0026 0x2a2c66a8b17028a 0xd1c1a281d9039e) (w 0x1240a580350046 0x14001801101ce 0x133428c4013803a 0x170c2d3818108ee)) (q (w 0x2bec15c83bb1942 0x1d4c02e82ff14c2 0x2c5c0bd83210646 0x25c2f782e31492) (w 0x44009800301de 0xc8c18c816e803b 0xb8c524809302f6 0x317c1c282b90b86))) (q (q (w 0x35446978bfe803f 0x8ec0b5816f00ea 0xa4c099805d0632 0xb8c1a283230642) (w 0x10b403240238032 0x8c164817b0f26 0x4400f81a305c6 0x73c0ec81e10356)) (q (w 0x6d40018c5f003a 0x3640bb401f8026 0x285c46780278b26 0x4403d866b01ea) (w 0x740e781d903be 0x285a016c013056e 0x234447380f5004e 0x4402782b7005a)))) (q (q (q (w 0x740e781d903be 0x5ec0d040278026 0x21bc01382e31492 0x4c0018c5f003e) (w 0x239a00fc01314c2 0x3c03d879301be 0xc0c17f80130006 0x82c2e18006801f)) (q (w 0x4c2f78cd50f26 0x3c18182ff003a 0xd043844007803e 0x4418182ff009e) (w 0x7400f80070012 0x32001c0130006 0x1e2c00a87930416 0xc4eb8a810066))) (q (q (w 0x1eba001c0130022 0x1d24670800788da 0x366758cf48013 0x3382007c56f006d) (w 0x18d40aa4013888e 0x7e0d68060803b 0x662013c5070e91 0x1040c4402d8c82)) (q (w 0xd631e86488067 0x5aa01bc68f013d 0xd940524039867a 0x106020815a8077) (w 0x31202bc1b30191 0xd44065405b8206 0x1360c2804c80bb 0x16a01dc36b0075)))))) (q (q (q (q (q (w 0x30441a405b835a 0x196202fc08b17e6 0x18628480098012 0x14041bb8013023d) (w 0x226c44b88a10ab2 0x4e1f388a71146 0x8648c85010041 0x19600183e70011)) (q (w 0x8456481cf0f15 0x8600183e71232 0xf541d8810500b9 0x334c2d181250c2a) (w 0x2d3451087150fe2 0x1b3c36886d5038e 0x20c031827d106a 0xaec0b181b70f92))) (q (q (w 0xe1c08f8a610526 0x28d41bb82ff1ac6 0x244c0718a4b0356 0x217400a88eb1176) (w 0x1942808813121e 0x197452482e30042 0xf9c03085ef0cc2 0xc00880270026)) (q (w 0x1fe400f883c8043 0x1cac0ef81cf134e 0x111c234811d025a 0x140407f837719c2) (w 0x2454479892f1032 0x4c01089211186 0xf9c03080270022 0x140400440138006)))) (q (q (q (w 0x10da004c00307ce 0x23ac51081c71a82 0x29843ae81a101ba 0x16bc17f8b3b0b3a) (w 0x220c171865b1496 0x246401880e3122a 0x23f458b87490bde 0x5432e800307ce)) (q (w 0x7e48980970022 0x170c09785cf000d 0xc1f3865b0cb2 0x1e04b801114fe) (w 0x4453f8673003d 0x70c40f4007800e 0x29bc4db802d1086 0x6ac38b870f134e))) (q (q (w 0x210c539808e803f 0x1f5c29c81cb03aa 0x6ac3308173026e 0x210a010c3ad0ce6) (w 0x8404580530396 0xeb433983e7003e 0x860638096803f 0x34942d78ce90e1d)) (q (w 0x9c47c85591642 0x242c49a83e7128e 0x223462b893d003e 0x246c454892b0042) (w 0xc0088097002a 0x349447c401f8fae 0xa4c13e86d50e2a 0xf9c02987d7003e))))) (q (q (q (q (w 0x24d4330891b0006 0x4445480f9111a 0x25c495802118ae 0x1acc36c82a0803f) (w 0xa0416b832d041e 0x278c36983170636 0xcc01c86a90d5a 0x210c40f81390116)) (q (w 0x7c05881cb03aa 0xc4548c5701f2 0x19742ef892910da 0x540d589350cc2) (w 0x8444680970022 0x1334068401f9256 0x170c08785a70302 0x21bc1918b170572))) (q (q (w 0xb8c2f7805502f6 0x25c00a8021003e 0x14467892b0022 0x182c6a08012803f) (w 0x1c9447e85af0cae 0x2d34357803519a6 0x246436786d50ab2 0x315c0db891504fa)) (q (w 0xa4c4898015061a 0x358c15d87c90106 0x8400c8003012e 0x198400f86731222) (w 0xc2009c0050022 0xec58b85a7099a 0xb2443783230b86 0xc1f380131136)))) (q (q (q (w 0x24440108097000e 0x1400f80110ce6 0x25c2f780ba800f 0x7c00280110ce6) (w 0x4e40ab4005800e 0x15240d1805f0066 0x197429b81ab039e 0xbfc158804e800f)) (q (w 0x4e02483470692 0x35a00ac0b511f5 0x6ac0ef81cf03c2 0xc1f382e30026) (w 0x1404024866b0cc2 0x337200fc0050022 0x198400a40219ac2 0x78400ac66b1002))) (q (q (w 0x9e0d581df039e 0x13c62f82b10041 0x1404024886f05c6 0x4a010c0050022) (w 0xb8c5818331000e 0x207c1b780211152 0x7c49588cf1296 0x13f433080030032)) (q (w 0x140402484ff0a06 0xa2a003c0050022 0xe7405e82670146 0x13f4467868d001a) (w 0x1c156868f09fe 0x1400885010092 0x77c0e78014801b 0xdc4ec80c10356))))))))) (q (q (q (q (q (q (w 0x3433588d10d1a 0xf9c00382ad0d1e 0x4428080490006 0x275c0094007800a) (w 0x442808049001b 0xbfc0114013800a 0xb8c126817b00aa 0x5fc2d6801d1152)) (q (w 0x54411383a70c02 0x1d443898757024e 0x1ab437889e31442 0x102c24c86a90d56) (w 0x40c02b8a5f0236 0x1ffc0d187d70102 0x6ac0ef81cf03c2 0x29741bb83870026))) (q (q (w 0x207c49a88f90d1a 0x233446789291296 0xa458b801f1256 0x140c02485df000e) (w 0x198400184fd0a02 0x297a003c0050022 0x19841bb8057010e 0xc49a88f90102)) (q (w 0x77c3ff81ab000e 0x1f5c00881cf0346 0x124006800503c2 0x9c2a940138022) (w 0x200200ac00307ce 0x23ec257840900ae 0x23444968bbf0aaa 0x7421d87d8803b)))) (q (q (q (w 0xf9c00ec0270aaa 0x5433589370006 0x4400380490026 0xf9c0d2401f800a) (w 0x2a4c57880150006 0x4c335892d11a2 0x440e78007165e 0x9bc0834021800a)) (q (w 0x845408b1700b2 0x7c42281cf0aaa 0x4c3358049000e 0x5a00fc0050022) (w 0x740d1401782ce 0x24dc00a801f002e 0x4c335892d11a2 0x4400183e70092))) (q (q (w 0x4ba009c007000a 0x196400183e7137a 0x5f40b480070cb6 0x338200ac013000a) (w 0x327c08983210e72 0xc1f381bb001e 0x196c32c80050022 0x3e00a8013000e)) (q (w 0x186c558840d0e65 0x196c32c800307ce 0xd140a28a8a802f 0x5400b800f0606) (w 0x14009817d02d2 0x424012400f800e 0x5e07b8d4e802b 0x32d402b86710ffd))))) (q (q (q (q (w 0x166400b814d17a2 0x196c08083dd0792 0x6ac0c6866107ce 0x5400781d903be) (w 0xc29b801103c2 0x1c07583a70016 0x22a2005c013000a 0x32d4338881f0272)) (q (w 0x19c43e94017831a 0x4c447a401d8fae 0x19c422387fb1286 0x2884080837711f2) (w 0x7453c8c170d56 0x5400580bf002e 0x4433085370006 0x77c0d5818d000e))) (q (q (w 0x140f0800f03b2 0x4c00382b88017 0x4c00580098012 0x2cdc5c1400b800a) (w 0x287c5df843308d2 0x28aa007c191143a 0x2cbc007814b1a7a 0xf9c0c885530f16)) (q (w 0x4c50e80110006 0x3ca003c007000a 0x1c0e7800b0012 0x1e00280110026) (w 0x210441884a3160d 0x20ec42181430006 0xc0038833075a 0x6841568d628013)))) (q (q (q (w 0x17bc171817b19a2 0x20e42cc80091052 0x20f2004c0110346 0x440d180090572) (w 0x77c3ee81d91006 0x20a2004c005039e 0x20f443783ad008e 0x20cc00185af0b86)) (q (w 0x142005c06d0032 0xb7c09a88410342 0x6ac1f3800b0cae 0x20e40f081d903be) (w 0x13740038833105a 0x2400881a30cba 0x20c6a582b10526 0xc03682ad0032))) (q (q (w 0x140e785371656 0x2c2a585f08017 0x3342004c0050012 0x358c00485d105c6) (w 0x73c00881a30016 0x3cc0084009800a 0x2600281cf0012 0x2e485866b1219)) (q (w 0x3e27584e70de1 0x4e3ec866b0fad 0x1aa40148a6f1835 0x19ac40f88f917c2) (w 0x2c33081d90356 0x440098081000e 0x24001800503c2 0x2c013894a8017)))))) (q (q (q (q (q (w 0x1400183e70022 0x128c081804a8017 0xc1f388f70ffa 0x19845f086ab1442) (w 0x6ac003881d1212 0x2400281d903be 0x128c081812a8027 0x743fd892310ce)) (q (w 0x170c64340178ce2 0xc09b83a7002e 0x140f081df0356 0x196a00bc00b0012) (w 0x54c2e189b1026a 0xc1f38409002a 0x166400281e10a6e 0x2f840c1401f8016))) (q (q (w 0xc00b8717134e 0x2400281d90356 0x24e200bc01f0cc2 0x7e6be80250156) (w 0x1c076801711e9 0x2c5c01840178ce2 0xf9c00b8021822a 0x2c00380050006)) (q (w 0xd8c02d8464802f 0x23a2011ca45097e 0x960af81470252 0x61c02885d51209) (w 0xbc35686d30cba 0x23a2013c6610032 0x3ec2bf813f009a 0x2cec2a782f50926)))) (q (q (q (w 0x834204802709ba 0x1b4c389827f004a 0xbc35586ad1442 0x2984149801910de) (w 0xb8c01182ff1ac6 0x1c00183e70bde 0x7640e781df0356 0x2c004800503c2)) (q (w 0x4e00b80130cc2 0x5c009801f01d9 0x1c29b80030ce2 0x2400281d90356) (w 0xc0c02a40138cc2 0xb0c06d401785fe 0x3c1a781f701fa 0x113429684e702f2))) (q (q (w 0x6c01f803d00ce 0xd1414980b9016e 0x3a44a38c9f002e 0x540d78bcf0136) (w 0x2c29b80031286 0x1ffc494886d119a 0x4ec0f087d703be 0x1ab434c86a914de)) (q (w 0x140ec881f17c2 0x198400380131216 0x8200ac1ab0012 0x14005800307ce) (w 0x103c0074017800e 0x4ec1d6808f029a 0x3c00b893c801f 0x242c00a85df0cee))))) (q (q (q (q (w 0x2334494881f0fae 0x14dc00186610026 0x7840ec81ab000e 0x2c3218009000a) (w 0x2aac021400f8022 0x1f34008801d055a 0x1d404580810f7a 0x784004800b001e)) (q (w 0x52a004c0050006 0x1302005c0090ec6 0xc02c80830f16 0x2a0400489d70016) (w 0x28cc0dd400f8012 0x20c3c580191a76 0x1984005800f003a 0x2e00880090006))) (q (q (w 0x2a02007c0090ec5 0x3400840138012 0x209446a400d8012 0x175420486cf14de) (w 0x561a482930082 0x13144be81430ba6 0xd8c6fb81f304de 0x14006878b097e)) (q (w 0x1644eb800b000e 0x3600180090026 0x16400580150005 0x140068161097e) (w 0x4c00489d7000e 0x5602780108017 0x7cc02c826f12fa 0x4c002800d02c2)))) (q (q (w 0x2ba00bc00913ae 0x2d24066802b008a 0x5246688a9309be 0x5c2e9800b0266) (w 0x3c00183e7098a 0x58425f805904de 0x275c0038005001a 0x52001c0130012)) (q (w 0x340b080031bee 0x2400289d70026 0xc0dd80108007 0x9ac66a8000800b) (w 0x243c580030692 0x405080048003 0x90f16 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h91 h94 h96 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1303849 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z2932⟩,⟨⟨Z309,Z4026,Z309,Z309⟩,(R Z1155 u55 55),Z2174,Z3323⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,(R u91 Z1423 91),Z2358,Z3641⟩,⟨Z701,Z1779,Z2647,Z3842⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3960,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z971 18),Z2030,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z341,(R Z4059 u115 115),Z341,Z341⟩,(R Z1208 u32 32),Z2231,Z3439⟩,⟨⟨Z575,Z4144,Z575,Z575⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2381,Z3716⟩,⟨Z761,(R u98 Z1839 98),(R Z2724 u55 55),Z3878⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3978 u121 121),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1048,Z2061,(R u63 Z3140 63)⟩,⟨⟨Z387,(R Z4092 u115 115),Z387,Z387⟩,Z1242,Z2286,Z3500⟩,⟨⟨Z626,(R Z4162 u121 121),Z626,Z626⟩,(R u96 Z1649 96),Z2458,Z3761⟩,⟨Z805,Z1893,Z2778,Z3905⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4002,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R u34 Z2119 34),(R u63 Z3236 63)⟩,⟨⟨(R u65 Z441 65),Z4110,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),Z2331,Z3582⟩,⟨Z657,(R u98 Z1731 98),Z2541,Z3809⟩,⟨(R u96 Z823 96),(R u98 Z1942 98),Z2871,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3945,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z914 82),Z2011,(R Z2938 u59 59)⟩,⟨⟨Z317,Z4030,Z317,Z317⟩,(R Z1176 u95 95),Z2185,Z3331⟩,⟨⟨Z530,(R Z4130 u121 121),Z530,Z530⟩,(R u96 Z1432 96),Z2365,Z3661⟩,⟨(R Z722 u94 94),(R u34 Z1802 34),Z2655,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3965,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z2042,(R Z3093 u59 59)⟩,⟨⟨Z345,(R Z4063 u124 124),Z345,Z345⟩,Z1215,Z2240,Z3462⟩,⟨⟨Z591,(R Z4149 u124 124),Z591,Z591⟩,Z1506,(R u63 Z2392 63),Z3722⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,(R (R Z2748 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,Z2065,Z3194⟩,⟨⟨Z400,(R Z4097 u121 121),Z400,Z400⟩,(R u91 Z1262 91),Z2300,Z3521⟩,⟨⟨Z634,(R Z4166 u121 121),Z634,Z634⟩,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2474,Z3773⟩,⟨Z810,Z1901,Z2787,Z3909⟩⟩,⟨⟨⟨Z262,Z4010,Z262,Z262⟩,(R u82 Z1114 82),(R u98 Z2145 98),(R u63 (R (R Z3247 u55 55) u59 59) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4114 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u123 (R u91 Z1371 91) 123),Z2337,Z3593⟩,⟨Z663,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),Z1962,(R Z2884 u55 55),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,Z2019,Z2969⟩,⟨⟨Z330,Z4051,Z330,Z330⟩,(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3339⟩,⟨⟨(R u91 Z544 91),Z4134,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1455,Z2370,Z3683⟩,⟨Z735,(R u34 Z1815 34),Z2673,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3970 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z2047,(R u63 Z3126 63)⟩,⟨⟨Z353,(R Z4081 u107 107),Z353,Z353⟩,(R u96 Z1223 96),Z2267,Z3467⟩,⟨⟨Z615,(R Z4154 u115 115),Z615,Z615⟩,Z1510,(R u63 Z2399 63),Z3737⟩,⟨Z781,Z1868,Z2755,Z3891⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3993,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z2076,Z3200⟩,⟨⟨(R u1 Z420 1),Z4102,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1286 u121 121),(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R Z2483 u111 111),Z3787⟩,⟨(R u96 Z815 96),(R u34 Z1911 34),Z2794,Z3913⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4016,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1130,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨⟨Z497,(R (R Z4118 u107 107) u115 115),Z497,Z497⟩,(R u123 (R u91 Z1383 91) 123),Z2342,Z3606⟩,⟨Z669,Z1746,(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),(R (R Z2909 u119 119) u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3956,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z951 91),Z2026,Z2991⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,Z1189,Z2227,Z3395⟩,⟨⟨(R Z560 u107 107),(R Z4138 u121 121),(R Z560 u107 107),(R Z560 u107 107)⟩,Z1472,Z2377,Z3697⟩,⟨Z749,(R u98 Z1828 98),Z2700,Z3874⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,(R u82 Z1011 82),Z2055,(R u63 Z3136 63)⟩,⟨⟨Z378,Z4085,Z378,Z378⟩,Z1227,Z2276,Z3493⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,(R u63 Z1568 63),Z2449,Z3756⟩,⟨Z788,Z1880,Z2762,Z3898⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3997,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1074,Z2086,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4106,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),(R Z2327 u125 125),Z3547⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),Z2499,Z3801⟩,⟨(R u96 Z819 96),(R u98 Z1932 98),Z2802,Z3917⟩⟩,⟨⟨⟨Z303,Z4022,Z303,Z303⟩,(R Z1151 u55 55),(R u98 Z2161 98),Z3317⟩,⟨⟨(R Z510 u66 66),(R (R Z4122 u107 107) u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1410,Z2348,Z3633⟩,⟨Z689,Z1764,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u82 Z901 82),Z1985,Z2920,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),(R (R Z2008 u111 111) u119 119),(R Z2933 u59 59)⟩,⟨⟨Z310,Z4027,Z310,Z310⟩,Z1156,Z2175,Z3325⟩,⟨⟨Z519,(R Z4127 u115 115),Z519,Z519⟩,(R u96 (R u91 Z1425 91) 96),Z2359,Z3644⟩,⟨(R Z718 u94 94),(R (R Z1796 u107 107) u115 115),Z2652,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z2031,Z3085⟩,⟨⟨Z342,Z4060,Z342,Z342⟩,(R u96 Z1210 96),Z2233,Z3445⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z2385 63),Z3718⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1841 98),(R Z2726 u55 55),Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3979 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,Z2062,Z3177⟩,⟨⟨Z388,Z4094,Z388,Z388⟩,Z1245,Z2295,Z3503⟩,⟨⟨Z628,(R Z4163 u124 124),Z628,Z628⟩,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2459,Z3762⟩,⟨(R u96 Z806 96),Z1894,Z2781,Z3906⟩⟩,⟨⟨⟨Z244,(R Z4006 u115 115),Z244,Z244⟩,(R u18 Z1094 18),(R u34 Z2122 34),(R u63 Z3239 63)⟩,⟨⟨(R u65 Z443 65),(R Z4111 u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u94 94),Z2332,Z3587⟩,⟨Z658,(R u98 Z1732 98),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z825,(R u98 Z1943 98),(R Z2880 u55 55),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3948,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),Z2015,Z2965⟩,⟨⟨Z320,(R Z4031 u121 121),Z320,Z320⟩,(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),Z3333⟩,⟨⟨Z539,(R Z4131 u124 124),Z539,Z539⟩,(R u96 Z1437 96),Z2367,Z3670⟩,⟨(R Z723 u94 94),(R u34 Z1803 34),Z2656,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3967,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),Z2043,(R Z3094 u59 59)⟩,⟨⟨Z346,Z4064,Z346,Z346⟩,(R u96 Z1216 96),Z2242,Z3463⟩,⟨⟨Z594,(R Z4150 u124 124),Z594,Z594⟩,Z1507,(R u63 Z2394 63),Z3724⟩,⟨Z777,Z1855,(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,Z2067,Z3197⟩,⟨⟨Z403,(R Z4098 u121 121),Z403,Z403⟩,(R u91 Z1264 91),Z2302,Z3524⟩,⟨⟨Z643,(R Z4167 u124 124),Z643,Z643⟩,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2476,Z3774⟩,⟨(R u96 Z811 96),Z1903,Z2788,Z3910⟩⟩,⟨⟨⟨Z275,(R Z4012 u121 121),Z275,Z275⟩,(R u82 Z1115 82),(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z450 65),(R Z4115 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u123 (R u91 Z1376 91) 123),Z2338,Z3594⟩,⟨Z664,(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u18 (R u1 Z840 1) 18),Z1965,Z2901,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z938 u27 27),Z2020,Z2971⟩,⟨⟨Z331,Z4052,Z331,Z331⟩,Z1182,Z2223,Z3341⟩,⟨⟨(R u91 Z546 91),(R Z4135 u115 115),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1469,Z2371,Z3684⟩,⟨Z746,Z1824,Z2692,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z2051,(R u63 Z3127 63)⟩,⟨⟨Z374,(R Z4082 u107 107),Z374,Z374⟩,Z1224,(R (R Z2272 u107 107) u124 124),Z3488⟩,⟨⟨Z618,(R (R Z4155 u115 115) u121 121),Z618,Z618⟩,Z1519,(R u63 Z2401 63),Z3738⟩,⟨Z782,Z1872,Z2756,Z3895⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3994,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,Z2077,Z3201⟩,⟨⟨(R u1 Z421 1),(R Z4103 u107 107),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R Z2324 u111 111),Z3540⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R (R Z2484 u111 111) u128 128),Z3789⟩,⟨Z816,(R u34 Z1916 34),Z2795,Z3914⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4018,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1135,(R u98 Z2157 98),(R u63 Z3270 63)⟩,⟨⟨(R Z506 u66 66),(R Z4119 u107 107),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u123 (R u91 Z1387 91) 123),Z2343,Z3613⟩,⟨Z671,Z1751,Z2597,Z3832⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u55 55),(R (R Z2910 u119 119) u128 128),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3957,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z960 91),Z2027,Z3010⟩,⟨⟨Z335,Z4056,Z335,Z335⟩,Z1192,Z2228,Z3397⟩,⟨⟨Z565,(R Z4139 u124 124),Z565,Z565⟩,Z1473,Z2378,Z3703⟩,⟨Z751,(R u98 Z1836 98),Z2706,Z3875⟩⟩,⟨⟨⟨Z146,(R Z3975 u115 115),Z146,Z146⟩,Z1023,Z2057,(R u63 Z3137 63)⟩,⟨⟨Z379,Z4086,Z379,Z379⟩,(R u96 Z1228 96),Z2281,Z3495⟩,⟨⟨Z622,(R Z4159 u121 121),Z622,Z622⟩,(R u63 Z1569 63),Z2450,Z3758⟩,⟨Z790,Z1881,Z2767,Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2089,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z429,Z4107,Z429,Z429⟩,(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨Z653,(R u98 (R u65 Z1695 65) 98),Z2511,Z3803⟩,⟨(R u96 Z820 96),(R u98 Z1936 98),Z2804,Z3918⟩⟩,⟨⟨⟨Z304,(R Z4023 u107 107),Z304,Z304⟩,(R Z1152 u55 55),Z2166,Z3318⟩,⟨⟨Z512,(R Z4123 u107 107),Z512,Z512⟩,Z1414,Z2349,Z3635⟩,⟨Z690,Z1766,(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R u82 Z902 82),Z1988,Z2921,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),(R Z2934 u59 59)⟩,⟨⟨Z314,(R Z4028 u115 115),Z314,Z314⟩,Z1158,Z2179,Z3327⟩,⟨⟨Z521,Z4128,Z521,Z521⟩,(R u96 (R u91 Z1426 91) 96),Z2361,Z3651⟩,⟨(R Z720 u94 94),(R (R Z1798 u107 107) u115 115),Z2653,Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3962,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z973 18),Z2039,Z3086⟩,⟨⟨Z343,Z4061,Z343,Z343⟩,Z1212,Z2235,Z3458⟩,⟨⟨Z588,Z4146,Z588,Z588⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u63 Z2388 63),Z3719⟩,⟨(R (R Z774 u95 95) u111 111),Z1850,Z2736,Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3980,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,Z2063,Z3182⟩,⟨⟨Z389,Z4095,Z389,Z389⟩,Z1254,Z2297,Z3506⟩,⟨⟨Z630,Z4164,Z630,Z630⟩,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z2460,Z3763⟩,⟨Z807,Z1898,Z2782,(R Z3907 u107 107)⟩⟩,⟨⟨⟨Z249,Z4008,Z249,Z249⟩,(R u82 Z1103 82),(R u34 Z2128 34),(R u63 Z3240 63)⟩,⟨⟨(R u65 Z446 65),(R Z4112 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1369 91),Z2333,Z3589⟩,⟨Z659,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R Z2881 u55 55),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,Z2016,Z2966⟩,⟨⟨Z328,(R Z4032 u124 124),Z328,Z328⟩,(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),Z3335⟩,⟨⟨(R u91 Z541 91),Z4132,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1447,Z2368,Z3680⟩,⟨Z724,(R u34 Z1810 34),Z2664,Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3968,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z986 18),Z2045,(R Z3096 u59 59)⟩,⟨⟨Z347,Z4079,Z347,Z347⟩,(R u96 Z1217 96),Z2243,Z3464⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,Z1508,(R u63 Z2396 63),Z3733⟩,⟨Z778,Z1866,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,Z2070,Z3198⟩,⟨⟨Z406,(R Z4099 u124 124),Z406,Z406⟩,Z1267,Z2311,Z3536⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2479,Z3784⟩,⟨Z812,(R u34 Z1906 34),Z2789,Z3911⟩⟩,⟨⟨⟨Z287,(R Z4013 u124 124),Z287,Z287⟩,(R Z1126 u94 94),(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z452 65),(R Z4116 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u123 (R u91 Z1377 91) 123),Z2339,Z3596⟩,⟨Z665,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),Z1969,(R (R Z2906 u119 119) u128 128),(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3954,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z941 u27 27),Z2021,Z2977⟩,⟨⟨Z332,Z4053,Z332,Z332⟩,Z1185,Z2224,Z3392⟩,⟨⟨(R u91 Z550 91),Z4136,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1470,Z2374,Z3686⟩,⟨Z747,(R u98 Z1826 98),(R (R Z2695 u115 115) u124 124),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z2052,(R u63 Z3128 63)⟩,⟨⟨Z375,Z4083,Z375,Z375⟩,(R u96 Z1225 96),(R (R Z2273 u107 107) u124 124),Z3489⟩,⟨⟨Z619,(R (R Z4156 u115 115) u124 124),Z619,Z619⟩,Z1520,(R u63 Z2402 63),Z3739⟩,⟨Z784,Z1874,Z2757,Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3995 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1071,Z2080,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨Z650,(R u98 (R u65 Z1689 65) 98),(R (R Z2485 u111 111) u128 128),Z3791⟩,⟨(R u96 Z817 96),(R u34 Z1917 34),Z2799,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z300,Z4020,Z300,Z300⟩,Z1140,(R u98 Z2158 98),(R u63 Z3272 63)⟩,⟨⟨(R Z507 u66 66),(R Z4120 u107 107),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R u91 Z1388 91) u95 95),Z2344,Z3620⟩,⟨Z679,Z1754,Z2598,Z3833⟩,⟨(R u18 Z894 18),(R Z1983 u55 55),(R Z2911 u128 128),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3958 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z966 u115 115),Z2028,(R (R Z3012 u121 121) u124 124)⟩,⟨⟨Z336,Z4057,Z336,Z336⟩,Z1198,Z2229,Z3399⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,Z1490,Z2379,Z3704⟩,⟨Z752,(R u98 Z1837 98),(R Z2721 u55 55),Z3876⟩⟩,⟨⟨⟨Z158,Z3976,Z158,Z158⟩,Z1038,Z2059,(R u63 Z3138 63)⟩,⟨⟨Z381,Z4088,Z381,Z381⟩,Z1231,Z2282,Z3496⟩,⟨⟨Z624,(R Z4160 u124 124),Z624,Z624⟩,(R u63 Z1573 63),Z2456,Z3759⟩,⟨Z792,Z1886,Z2768,Z3900⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3999,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),(R (R Z2114 u107 107) u121 121),(R u63 Z3232 63)⟩,⟨⟨(R u65 Z437 65),(R Z4108 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),Z2329,Z3559⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2513,Z3805⟩,⟨Z821,(R u98 Z1937 98),Z2805,Z3919⟩⟩,⟨⟨⟨Z306,Z4024,Z306,Z306⟩,(R Z1153 u55 55),Z2171,Z3319⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,(R (R Z1415 u27 27) u32 32),Z2356,Z3637⟩,⟨Z691,Z1768,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u82 Z903 82),Z1991,Z2922,(R Z3937 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),(R (R Z2010 u111 111) u119 119),(R Z2935 u59 59)⟩,⟨⟨Z315,Z4029,Z315,Z315⟩,Z1161,Z2181,Z3328⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,(R u91 Z1428 91),Z2363,Z3654⟩,⟨(R Z721 u94 94),Z1799,Z2654,Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z2040,(R Z3092 u59 59)⟩,⟨⟨Z344,(R Z4062 u121 121),Z344,Z344⟩,(R u96 Z1213 96),Z2239,Z3460⟩,⟨⟨Z590,(R Z4148 u121 121),Z590,Z590⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3721⟩,⟨(R (R Z775 u95 95) u111 111),Z1852,(R (R Z2747 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3981,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z2064,Z3193⟩,⟨⟨Z399,Z4096,Z399,Z399⟩,(R Z1256 u27 27),Z2299,Z3517⟩,⟨⟨Z632,(R (R Z4165 u121 121) u124 124),Z632,Z632⟩,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2461,Z3764⟩,⟨(R u96 Z809 96),Z1900,Z2783,Z3908⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,(R u82 Z1109 82),(R u34 Z2134 34),(R u63 Z3246 63)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1370 91),Z2336,Z3591⟩,⟨Z660,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R Z2883 u55 55),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3950 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z924,Z2018,Z2968⟩,⟨⟨Z329,Z4033,Z329,Z329⟩,(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3337⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,Z1453,Z2369,Z3682⟩,⟨Z725,(R u34 Z1811 34),Z2665,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),Z2046,(R u63 Z3125 63)⟩,⟨⟨Z349,Z4080,Z349,Z349⟩,(R u96 Z1222 96),Z2262,Z3465⟩,⟨⟨Z614,(R Z4153 u115 115),Z614,Z614⟩,Z1509,(R u63 Z2398 63),Z3735⟩,⟨Z779,Z1867,Z2753,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3992,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,Z2074,Z3199⟩,⟨⟨(R u1 Z417 1),(R Z4100 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1273 91),Z2320,Z3538⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3786⟩,⟨(R u96 Z813 96),(R u34 Z1910 34),Z2793,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4014 u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1129,(R u98 Z2152 98),(R u63 Z3267 63)⟩,⟨⟨Z471,(R Z4117 u107 107),Z471,Z471⟩,(R u91 Z1381 91),Z2341,Z3602⟩,⟨Z666,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,(R (R Z2907 u119 119) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3955 u115 115),Z88,Z88⟩,(R u91 Z948 91),Z2025,Z2978⟩,⟨⟨Z333,(R Z4054 u107 107),Z333,Z333⟩,Z1186,Z2226,Z3393⟩,⟨⟨(R u91 Z555 91),Z4137,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1471,Z2375,Z3688⟩,⟨Z748,(R u98 Z1827 98),(R (R Z2697 u115 115) u124 124),Z3873⟩⟩,⟨⟨⟨Z139,Z3973,Z139,Z139⟩,(R u82 Z1009 82),Z2054,(R u63 Z3135 63)⟩,⟨⟨Z377,Z4084,Z377,Z377⟩,(R u96 Z1226 96),(R (R Z2274 u107 107) u124 124),Z3491⟩,⟨⟨Z620,(R Z4157 u115 115),Z620,Z620⟩,(R Z1521 u32 32),Z2435,Z3741⟩,⟨Z786,Z1877,Z2761,Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3996 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1072,Z2083,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4105,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z651,(R u98 (R u65 Z1692 65) 98),(R (R Z2486 u111 111) u128 128),Z3799⟩,⟨Z818,(R u34 Z1922 34),Z2800,(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z302,Z4021,Z302,Z302⟩,Z1146,(R u98 Z2160 98),(R Z3290 u32 32)⟩,⟨⟨(R Z509 u66 66),(R (R Z4121 u107 107) u121 121),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1394,Z2345,Z3632⟩,⟨Z681,Z1763,Z2604,Z3835⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),Z2918,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3959 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z970,Z2029,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨Z340,Z4058,Z340,Z340⟩,Z1201,Z2230,Z3403⟩,⟨⟨Z574,(R Z4142 u115 115),Z574,Z574⟩,(R (R Z1494 u94 94) u95 95),Z2380,Z3706⟩,⟨Z755,(R u98 Z1838 98),(R Z2722 u55 55),Z3877⟩⟩,⟨⟨⟨Z159,Z3977,Z159,Z159⟩,Z1044,Z2060,(R u63 Z3139 63)⟩,⟨⟨Z382,Z4090,Z382,Z382⟩,Z1235,Z2283,Z3498⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R (R Z1574 u27 27) u32 32),Z2457,Z3760⟩,⟨Z795,Z1892,Z2776,Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R (R Z2116 u107 107) u121 121),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z440 65),Z4109,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2330,Z3560⟩,⟨Z656,(R u98 Z1730 98),(R (R Z2538 u115 115) u121 121),Z3806⟩,⟨(R u96 Z822 96),(R u98 Z1938 98),Z2859,Z3920⟩⟩,⟨⟨⟨Z308,Z4025,Z308,Z308⟩,(R Z1154 u55 55),Z2172,Z3321⟩,⟨⟨Z516,Z4125,Z516,Z516⟩,(R u96 (R u91 Z1421 91) 96),Z2357,Z3639⟩,⟨Z693,Z1769,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u82 Z906 82),Z1997,Z2929,(R Z3938 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
