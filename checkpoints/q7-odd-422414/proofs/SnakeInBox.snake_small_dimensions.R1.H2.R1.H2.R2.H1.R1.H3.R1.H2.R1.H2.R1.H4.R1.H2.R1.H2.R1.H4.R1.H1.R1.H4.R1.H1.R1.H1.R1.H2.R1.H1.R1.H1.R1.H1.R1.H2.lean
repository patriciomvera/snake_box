import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2255201 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 581699) (lf 2007269) (lf 113261375242286)) (node (lf 96217938911371) (lf 1679437) (lf 1990891) (lf 126458467762266)) (node (lf 10671579283) (lf 102158438020455122562727954) (lf 3350935) (lf 10671579283)) (node (lf 1400875) (lf 51133398278171) (lf 3506559) (lf 1400875))) (node (node (lf 11208302727) (lf 56630687883271) (lf 132506789404873) (lf 123157516910646)) (node (lf 5570256915) (lf 43435743043599) (lf 3195139) (lf 16241279077)) (node (lf 86441664369572614550798350) (lf 14564368595) (lf 3162451) (lf 86441664369572614550798350)) (node (lf 1360121175480778766) (lf 68725987057749) (lf 131951059927056) (lf 1360121175480778766))) (node (node (lf 5033517067) (lf 5973286983) (lf 68726792478765) (lf 15704342586)) (node (lf 47830836371463) (lf 53331750412305) (lf 3408159) (lf 47830836371463)) (node (lf 1368227) (lf 12617996333166656798742) (lf 3514795) (lf 1368227)) (node (lf 32439284424723) (lf 6376087583) (lf 131951999451166) (lf 32439284424723))) (node (node (lf 25840603750411) (lf 58829174317131) (lf 16443662563) (lf 128656685744206)) (node (lf 7896026205551422750854) (lf 123709085556881) (lf 3440943) (lf 7896026205551422750854)) (node (lf 88859811084653856798556166) (lf 14564384981) (lf 3424627) (lf 88859811084653856798556166)) (node (lf 12282380454) (lf 123709823844560) (lf 15033720928) (lf 12282380454)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 11677769774)) (node (lf 113810124955783) (lf 6241787981) (lf 68727329366109) (lf 14630748250)) (node (lf 14698111115) (lf 133605361361107) (lf 3260741) (lf 14698111115)) (node (lf 32438747488267) (lf 12765570287955625000986) (lf 10939924496) (lf 32438747488267))) (node (node (lf 13355835527) (lf 118211393167559) (lf 16175145129) (lf 128655075131446)) (node (lf 10403111059) (lf 12322848423038629232654) (lf 3326211) (lf 131956831289446)) (node (lf 87421510402190) (lf 14832836821) (lf 3490135) (lf 87421510402190)) (node (lf 1433769) (lf 15101305051) (lf 10940039198) (lf 1433769))) (node (node (lf 11476885643) (lf 14027399367) (lf 1974385) (lf 14362001475)) (node (lf 10671546515) (lf 53331750363153) (lf 3522847) (lf 10671546515)) (node (lf 434221) (lf 119311441649815) (lf 3424615) (lf 434221)) (node (lf 92487031319405306755432466) (lf 53332555800657) (lf 11678277678) (lf 92487031319405306755432466))) (node (node (lf 43432789794823) (lf 58829979607051) (lf 1099011914909499570) (lf 119861129461846)) (node (lf 14496743572) (lf 8265082710607389065360) (lf 3309875) (lf 14496743572)) (node (lf 127005338427527) (lf 15101272279) (lf 3252619) (lf 127005338427527)) (node (lf 171527639564328) (lf 106994141352965631956762658) (lf 15436374118) (lf 171527639564328)))) (node (node (node (lf 1105927) (lf 1745101) (lf 127558852591782) (lf 131953073193006)) (node (lf 7600770206283894702214) (lf 14832738507) (lf 1056831) (lf 128657893703776)) (node (lf 1810581) (lf 1089988771796639890) (lf 3211591) (lf 1810581)) (node (lf 90067113590792198824411146) (lf 120410684874907) (lf 9664225296) (lf 90067113590792198824411146))) (node (node (lf 11342520455) (lf 127008023109831) (lf 1630362445917470794) (lf 548922)) (node (lf 14161240211) (lf 936862535504150670) (lf 3514795) (lf 133056611369066)) (node (lf 87421510402190) (lf 14832803989) (lf 3391835) (lf 87421510402190)) (node (lf 1384593) (lf 15101305037) (lf 113260301500446) (lf 1384593))) (node (node (lf 13758505101) (lf 14564335817) (lf 1657395039200673872) (lf 16241279043)) (node (lf 14429708439) (lf 114912858316945) (lf 3227941) (lf 14429708439)) (node (lf 1368103) (lf 118761685827734) (lf 3457387) (lf 1368103)) (node (lf 7852171315) (lf 106390194929471084095537232) (lf 1335354) (lf 7852171315))) (node (node (lf 81605370723237347941498886) (lf 120410416455883) (lf 13724936101521842143284) (lf 126458199326806)) (node (lf 32437673615379) (lf 50033618231379) (lf 3522871) (lf 32437673615379)) (node (lf 3825541159) (lf 15101272277) (lf 3375485) (lf 3825541159)) (node (lf 1414164371814563866) (lf 1089999767986790562) (lf 16107462768) (lf 1414164371814563866)))) (node (node (node (lf 4764917767) (lf 56630151028807) (lf 62129454243881) (lf 12214362166)) (node (lf 1204243) (lf 8707854109071898132620) (lf 8658067553) (lf 15436914790)) (node (lf 18144022454287) (lf 6241820755) (lf 3342667) (lf 18144022454287)) (node (lf 1433647) (lf 1810525) (lf 123154966773776) (lf 1433647))) (node (node (lf 1812062219) (lf 1035941177416278150) (lf 68727060930667) (lf 15033172026)) (node (lf 30238650327059) (lf 1712209) (lf 3244303) (lf 16241361010)) (node (lf 319523) (lf 48934106488855) (lf 3375457) (lf 319523)) (node (lf 1466419) (lf 6510338127) (lf 10604027934) (lf 1466419))) (node (node (lf 17043571204103) (lf 14564270217) (lf 1666395641519816786) (lf 123159127523406)) (node (lf 118209782145171) (lf 132506252353743) (lf 3162411) (lf 118209782145171)) (node (lf 30239724199943) (lf 53332287348809) (lf 3482023) (lf 30239724199943)) (node (lf 11437260579666835947558) (lf 123709823844560) (lf 14362632278) (lf 11437260579666835947558))) (node (node (lf 113809185431687) (lf 129207314800843) (lf 1999080) (lf 14362312790)) (node (lf 50031738740763) (lf 50033618214931) (lf 3391803) (lf 50031738740763)) (node (lf 15637749927) (lf 1843417) (lf 3383707) (lf 15637749927)) (node (lf 4228341791) (lf 958565) (lf 1335420) (lf 4228341791))))) (node (node (node (node (lf 1138823) (lf 614467) (lf 1892455) (lf 117659421818926)) (node (lf 113810124955787) (lf 5436448843) (lf 1990875) (lf 128657491050586)) (node (lf 10671579275) (lf 120410953392339) (lf 3547567) (lf 10671579275)) (node (lf 32438747504683) (lf 51133398212635) (lf 3539327) (lf 32438747504683))) (node (node (lf 13355786375) (lf 98530627489893313900199942) (lf 15638257865) (lf 12214640694)) (node (lf 5570453523) (lf 12322848423588720623686) (lf 3227907) (lf 16242221170)) (node (lf 86441664369572614550765582) (lf 14832804051) (lf 3277139) (lf 86441664369572614550765582)) (node (lf 11142112669538808283150) (lf 68725987057741) (lf 133050571571216) (lf 11142112669538808283150))) (node (node (lf 9597722763) (lf 7047028807) (lf 68726792233005) (lf 16107044922)) (node (lf 47832447049751) (lf 62127843434513) (lf 3440927) (lf 47832447049751)) (node (lf 1400995) (lf 12617996332616565440534) (lf 3539297) (lf 1400995)) (node (lf 63225878470707) (lf 6376054863) (lf 133051511095326) (lf 63225878470707))) (node (node (lf 43432789794827) (lf 58829979639883) (lf 16443662547) (lf 131955220676686)) (node (lf 14563860629) (lf 132506252353737) (lf 3457327) (lf 14563860629)) (node (lf 100617059377319) (lf 14564384981) (lf 3506547) (lf 100617059377319)) (node (lf 12282380438) (lf 1859683) (lf 1335397) (lf 12282380438)))) (node (node (node (lf 1335435) (lf 1679561) (lf 1612345298024710182) (lf 15369355310)) (node (lf 113811198697607) (lf 7315529805) (lf 14020102025498824900700) (lf 15033213024)) (node (lf 120407194820755) (lf 133605361377491) (lf 3293509) (lf 120407194820755)) (node (lf 58827831894059) (lf 12765570287955624935450) (lf 95667175669776) (lf 58827831894059))) (node (node (lf 11208417415) (lf 127007486189767) (lf 8855486620552901755048) (lf 131953610063926)) (node (lf 12013723795) (lf 114912858300615) (lf 3416479) (lf 133056342933606)) (node (lf 10671571094) (lf 16443449557) (lf 3178841) (lf 10671571094)) (node (lf 1433745) (lf 14832853205) (lf 95668115193886) (lf 1433745))) (node (node (lf 13624369291) (lf 14564270279) (lf 13577380161132188991568) (lf 14630469699)) (node (lf 14429642899) (lf 62128917192721) (lf 3244321) (lf 14429642899)) (node (lf 10773348927599370633250) (lf 118211661586583) (lf 3457383) (lf 10773348927599370633250)) (node (lf 100067571941522) (lf 53332555800609) (lf 12214255651) (lf 100067571941522))) (node (node (lf 43433863536647) (lf 99739700883462732043010058) (lf 2007157) (lf 123159664394326)) (node (lf 14496743560) (lf 8855378520966094717072) (lf 3408183) (lf 14496743560)) (node (lf 6715398561535624495238) (lf 14564384969) (lf 3449251) (lf 6715398561535624495238)) (node (lf 32439015923739) (lf 106994141370980030466244642) (lf 15704342563) (lf 32439015923739)))) (node (node (node (lf 1543626759) (lf 125358554317000) (lf 127008761233574) (lf 133052584837166)) (node (lf 7600842263877932630150) (lf 15906480331) (lf 778303) (lf 131956428636256)) (node (lf 120956615032972) (lf 1089990970819895442) (lf 3342663) (lf 120956615032972)) (node (lf 129204361715851) (lf 14698569883) (lf 113259361976336) (lf 129204361715851))) (node (node (lf 11342585993) (lf 118211393151111) (lf 1630362445917470762) (lf 13825065018)) (node (lf 1220755) (lf 114363102478478) (lf 3547567) (lf 15704490090)) (node (lf 53328528793617) (lf 1761367) (lf 3490139) (lf 53328528793617)) (node (lf 1974441) (lf 1008927827197329612) (lf 117658348077086) (lf 1974441))) (node (node (lf 112159850864778) (lf 15638077641) (lf 132506990739664) (lf 1015875)) (node (lf 14429642887) (lf 123709085573321) (lf 3260709) (lf 14429642887)) (node (lf 30239724216359) (lf 118211594469526) (lf 3285391) (lf 30239724216359)) (node (lf 7852204085) (lf 106390194929471084095537184) (lf 13825064995) (lf 7852204085))) (node (node (lf 87420906365067) (lf 129206509478091) (lf 16443662549) (lf 128657222615126)) (node (lf 50029859659795) (lf 63227757764691) (lf 3277113) (lf 50029859659795)) (node (lf 7046766631) (lf 1777877) (lf 3391869) (lf 7046766631)) (node (lf 11584834533905444192282) (lf 827491) (lf 16241279011) (lf 11584834533905444192282)))) (node (node (node (lf 4765048839) (lf 56630687948871) (lf 13282128667113555558440) (lf 113261912113206)) (node (lf 1812127763) (lf 1695823) (lf 8657969249) (lf 15704342629)) (node (lf 18144022421519) (lf 7852433491) (lf 3359055) (lf 18144022421519)) (node (lf 25841409253391) (lf 53332555817045) (lf 15369109520) (lf 25841409253391))) (node (node (lf 5033287691) (lf 1035945575462789254) (lf 62129722712141) (lf 827450)) (node (lf 47830836371475) (lf 53331750412365) (lf 3211543) (lf 47830836371475)) (node (lf 352291) (lf 52232641470535) (lf 3408225) (lf 352291)) (node (lf 32439284441139) (lf 6510338079) (lf 15369224222) (lf 32439284441139))) (node (node (lf 25840603766799) (lf 15638012041) (lf 1666395641519816754) (lf 13825253454)) (node (lf 100615985488007) (lf 123709085573265) (lf 3309867) (lf 100615985488007)) (node (lf 56628540203047) (lf 1549287205854937160) (lf 3506545) (lf 56628540203047)) (node (lf 11437260579666835947542) (lf 15101296856) (lf 14630469667) (lf 11437260579666835947542))) (node (node (lf 96217938927759) (lf 120410416439435) (lf 1999064) (lf 123159932829786)) (node (lf 50031738707987) (lf 63227757748243) (lf 3473723) (lf 50031738707987)) (node (lf 1384585) (lf 1777865) (lf 3408255) (lf 1384585)) (node (lf 4228309039) (lf 1876195) (lf 100067235512366) (lf 4228309039))))) (node (node (node (node (lf 1204359) (lf 680003) (lf 1612345848116297798) (lf 119858445107246)) (node (lf 113811198697611) (lf 6241755211) (lf 1925339) (lf 131956025983066)) (node (lf 14698143899) (lf 133605092925651) (lf 3178821) (lf 14698143899)) (node (lf 58827026571307) (lf 50033349713947) (lf 86871082516496) (lf 58827026571307))) (node (node (lf 10134610055) (lf 98531217785703672605851654) (lf 15638257833) (lf 15369420854)) (node (lf 10403094675) (lf 12322848423588720623630) (lf 3260675) (lf 1876092)) (node (lf 86441664369572064459407374) (lf 16443416787) (lf 3342675) (lf 86441664369572064459407374)) (node (lf 11745419407) (lf 123709890978005) (lf 9664692240) (lf 11745419407))) (node (node (lf 10403045515) (lf 5973352521) (lf 132507057873101) (lf 16241279034)) (node (lf 47832446984199) (lf 62128917192781) (lf 3473695) (lf 47832446984199)) (node (lf 1466531) (lf 119311441748167) (lf 3309923) (lf 1466531)) (node (lf 63225610002451) (lf 6376054815) (lf 10604216350) (lf 63225610002451))) (node (node (lf 43433863536651) (lf 50033081278475) (lf 16443662515) (lf 133054732320846)) (node (lf 10067542152) (lf 123709085524113) (lf 3506479) (lf 10067542152)) (node (lf 127005875314855) (lf 123709622509769) (lf 3277173) (lf 127005875314855)) (node (lf 12282282134) (lf 63229100089443) (lf 1876131) (lf 12282282134)))) (node (node (node (lf 1335443) (lf 1745097) (lf 127558852821190) (lf 126455514972206)) (node (lf 113811198828687) (lf 7315628109) (lf 1711438235534524508) (lf 15369764960)) (node (lf 120407194820747) (lf 133605092909203) (lf 3342661) (lf 120407194820747)) (node (lf 58827026554891) (lf 12765570287405265141786) (lf 100065222246416) (lf 58827026554891))) (node (node (lf 13355901063) (lf 113812943986823) (lf 1925227) (lf 133053121708086)) (node (lf 14161207443) (lf 113813078204559) (lf 3449251) (lf 15436054630)) (node (lf 10671571086) (lf 14564368533) (lf 3211609) (lf 10671571086)) (node (lf 1974447) (lf 14832853197) (lf 100066161770526) (lf 1974447))) (node (node (lf 13624500363) (lf 15638012103) (lf 1657395039200706664) (lf 15704342595)) (node (lf 10671546503) (lf 123709085573325) (lf 3293473) (lf 10671546503)) (node (lf 1384611) (lf 118761685926086) (lf 3309929) (lf 1384611)) (node (lf 133052920774802) (lf 53332555735073) (lf 12215148598) (lf 133052920774802))) (node (node (lf 43433863667727) (lf 99740291179273090748661770) (lf 68727329415253) (lf 14362124374)) (node (lf 14496727176) (lf 8855446076609772716176) (lf 3424567) (lf 14496727176)) (node (lf 8486285992611741450374) (lf 1777879) (lf 3187075) (lf 8486285992611741450374)) (node (lf 1414164371814629418) (lf 133606435250403) (lf 15704809578) (lf 1414164371814629418)))) (node (node (node (lf 2617368583) (lf 1630279) (lf 1908841) (lf 11677958190)) (node (lf 1187857) (lf 14832771277) (lf 210015311609918) (lf 133055940280416)) (node (lf 1302559) (lf 1089990970954113170) (lf 3162443) (lf 1302559)) (node (lf 128654337392778) (lf 14698504347) (lf 117657408552976) (lf 128654337392778))) (node (node (lf 900812294115631238) (lf 127007486173319) (lf 1630362445917274154) (lf 14362001466)) (node (lf 1745045) (lf 114363102445710) (lf 3383707) (lf 133057014022256)) (node (lf 158331889238032) (lf 48934106587207) (lf 3539291) (lf 158331889238032)) (node (lf 1974417) (lf 6510338139) (lf 119857371365406) (lf 1974417))) (node (node (lf 1171471) (lf 14027399305) (lf 1990771) (lf 117661569302606)) (node (lf 100615985488019) (lf 132505178595529) (lf 3309861) (lf 100615985488019)) (node (lf 56628003282983) (lf 1777753) (lf 3375473) (lf 56628003282983)) (node (lf 1499191) (lf 106390194929471084095471648) (lf 13825761358) (lf 1499191))) (node (node (lf 113809185431691) (lf 113813212455051) (lf 134706416615636) (lf 131955757547606)) (node (lf 32437673615371) (lf 63228026200147) (lf 3309881) (lf 32437673615371)) (node (lf 7046897705) (lf 15101272265) (lf 3416479) (lf 7046897705)) (node (lf 4228341815) (lf 860261) (lf 16241680498) (lf 4228341815)))) (node (node (node (lf 9597689991) (lf 47834057990151) (lf 13282160193960214593576) (lf 117659958689846)) (node (lf 5570224147) (lf 44535523139655) (lf 3162371) (lf 15705350250)) (node (lf 17044242358287) (lf 6241853525) (lf 3457359) (lf 17044242358287)) (node (lf 1360121175480811558) (lf 53332555817037) (lf 126453501706256) (lf 1360121175480811558))) (node (node (lf 2885902347) (lf 1646665) (lf 62129722712109) (lf 1876026)) (node (lf 47832446984211) (lf 53331750412361) (lf 3244315) (lf 47832446984211)) (node (lf 417827) (lf 12617996333166656897094) (lf 3473761) (lf 417827)) (node (lf 63225610018867) (lf 6376087639) (lf 126454441230366) (lf 63225610018867))) (node (node (lf 43432789811215) (lf 1663051) (lf 1666395641519685682) (lf 15369617486)) (node (lf 118208171532423) (lf 132505178595473) (lf 3359023) (lf 118208171532423)) (node (lf 56628003266567) (lf 1549291054346960968) (lf 3539313) (lf 56628003266567)) (node (lf 11437260579666835849238) (lf 15101296848) (lf 14631067738) (lf 11437260579666835849238))) (node (node (lf 113810124972175) (lf 129206509461643) (lf 1900760) (lf 14630559834)) (node (lf 50031738707979) (lf 63228026183699) (lf 3506491) (lf 50031738707979)) (node (lf 1908905) (lf 1794139) (lf 3441023) (lf 1908905)) (node (lf 4228309023) (lf 1908965) (lf 11677417518) (lf 4228309023))))) (node (node (node (node (lf 1335431) (lf 811075) (lf 1612345848116297766) (lf 123156980039726)) (node (lf 96217938911367) (lf 7315497035) (lf 16242262234) (lf 133055537627226)) (node (lf 14698111123) (lf 118211795902611) (lf 3195205) (lf 14698111123)) (node (lf 58827831877675) (lf 12765570287955625001034) (lf 9663963152) (lf 58827831877675))) (node (node (lf 11208351879) (lf 98531217821732469624815622) (lf 16175145161) (lf 126456051843126)) (node (lf 14161191059) (lf 12322848423588720590862) (lf 3293443) (lf 128658296356966)) (node (lf 87421577519247) (lf 14295916693) (lf 3424599) (lf 87421577519247)) (node (lf 96218677297294) (lf 123709890977997) (lf 10603487262) (lf 96218677297294))) (node (node (lf 13624270987) (lf 7047094345) (lf 130307833233612) (lf 1015866)) (node (lf 10256777044238822162438) (lf 62128917192777) (lf 3490079) (lf 10256777044238822162438)) (node (lf 1859747) (lf 119311441748119) (lf 3342691) (lf 1859747)) (node (lf 63225878437907) (lf 6375989279) (lf 11677319203) (lf 63225878437907))) (node (node (lf 25840603750407) (lf 58829174300683) (lf 16309313747) (lf 13825441870)) (node (lf 118757323341960) (lf 132506252353681) (lf 3522863) (lf 118757323341960)) (node (lf 100617059360903) (lf 15101272279) (lf 3309941) (lf 100617059360903)) (node (lf 100617260679318) (lf 106993846205060452603936802) (lf 15435874339) (lf 100617260679318)))) (node (node (node (lf 89070240874630) (lf 1876169) (lf 127558852821158) (lf 128654538260526)) (node (lf 6420178585566483398790) (lf 14027432139) (lf 1711438235534458972) (lf 126458870415456)) (node (lf 1269909) (lf 981902380739747986) (lf 3162439) (lf 1269909)) (node (lf 58827831861259) (lf 14698569931) (lf 9664151568) (lf 58827831861259))) (node (node (lf 13356032135) (lf 127008023060679) (lf 59930564976683) (lf 12214829110)) (node (lf 12013756563) (lf 114363102478534) (lf 3482023) (lf 131957099724906)) (node (lf 10671538318) (lf 16443482325) (lf 3359067) (lf 10671538318)) (node (lf 16174669969) (lf 15101305045) (lf 10603675678) (lf 16174669969))) (node (node (lf 9731940491) (lf 13490512009) (lf 1657395039200706640) (lf 16107044931)) (node (lf 12282224791) (lf 132505178595533) (lf 3178789) (lf 12282224791)) (node (lf 15302197410) (lf 118761685926038) (lf 3391851) (lf 15302197410)) (node (lf 3825639475) (lf 53332287299617) (lf 475171) (lf 3825639475))) (node (node (lf 81605370651179753903570950) (lf 99740291233316286277107722) (lf 68727329415221) (lf 15369683030)) (node (lf 1269787) (lf 1728595) (lf 3473719) (lf 1269787)) (node (lf 8486322021408760414342) (lf 15101272277) (lf 3219847) (lf 8486322021408760414342)) (node (lf 1414164371814629402) (lf 1053968771944571042) (lf 16107044899) (lf 1414164371814629402)))) (node (node (node (lf 4764852231) (lf 47834058006599) (lf 62129454243913) (lf 12214288438)) (node (lf 9731956873) (lf 15906611405) (lf 8658067569) (lf 15033401440)) (node (lf 18144022454295) (lf 5973385299) (lf 3244363) (lf 18144022454295)) (node (lf 7315234859) (lf 990912328639266970) (lf 119856431841296) (lf 7315234859))) (node (node (lf 1138699) (lf 963883583378350214) (lf 1630361895557480490) (lf 14630469690)) (node (lf 1237015) (lf 113813011087502) (lf 3211535) (lf 16107143280)) (node (lf 1335331) (lf 48934106587159) (lf 3318163) (lf 1335331)) (node (lf 131953073651856) (lf 6510338135) (lf 123155906297886) (lf 131953073651856))) (node (node (lf 25839664226315) (lf 15638143177) (lf 64329148424243) (lf 119860592590926)) (node (lf 118208171532435) (lf 114912858284177) (lf 3309863) (lf 118208171532435)) (node (lf 56628540153895) (lf 53332287348821) (lf 3457393) (lf 56628540153895)) (node (lf 30239992635415) (lf 106390194929471083827036192) (lf 14362001443) (lf 30239992635415))) (node (node (lf 87420906365063) (lf 129207314784459) (lf 16376463576) (lf 133055269191766)) (node (lf 50029859659787) (lf 63228026216531) (lf 3359035) (lf 50029859659787)) (node (lf 1384615) (lf 15101272265) (lf 3359103) (lf 1384615)) (node (lf 4228341807) (lf 893029) (lf 1015843) (lf 4228341807)))) (node (node (node (lf 10134560903) (lf 56630151012359) (lf 16175145191) (lf 119858981978166)) (node (lf 3422773267) (lf 44535523106831) (lf 3187075) (lf 16108003440)) (node (lf 86441664369572614550798358) (lf 7852466261) (lf 3490127) (lf 86441664369572614550798358)) (node (lf 1360121175480811534) (lf 68725987057755) (lf 128652524994576) (lf 1360121175480811534))) (node (node (lf 5033385995) (lf 5436416071) (lf 68726792478797) (lf 15435874362)) (node (lf 30238650327047) (lf 62128917192783) (lf 3359007) (lf 30238650327047)) (node (lf 811043) (lf 12617996333166656897046) (lf 3490145) (lf 811043)) (node (lf 63225878454323) (lf 6376087631) (lf 128653464518686) (lf 63225878454323))) (node (node (lf 43433863553039) (lf 50033081294923) (lf 1666395090623021106) (lf 126457662455886)) (node (lf 118209782210711) (lf 132506252353741) (lf 3408175) (lf 118209782210711)) (node (lf 56628540137479) (lf 123709622509781) (lf 3391859) (lf 56628540137479)) (node (lf 11437260579116744491030) (lf 15101264080) (lf 15033172003) (lf 11437260579116744491030))) (node (node (lf 113811198713999) (lf 1053962173263995018) (lf 16376463576) (lf 15369715802)) (node (lf 10404369013426299748362) (lf 102157552558725185994768402) (lf 3522875) (lf 10404369013426299748362)) (node (lf 15637749897) (lf 52233044189211) (lf 3473791) (lf 15637749897)) (node (lf 4228243487) (lf 1941733) (lf 11677491246) (lf 4228243487))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aee15f83b90545 0xaca35ec2510425 0x67a35fc2b70492 0x15e425f46c180b6) (w 0x1b0e2b584e0897f 0x1fc362c2d10565 0x1b2607c86388d8f 0x84a1f6c3ed0819)) (q (w 0x15e426e436b86d6 0x1a0407c863e89bb 0x1b3625f85388d97 0x12d625a85770929) (w 0x15da367c5790a71 0x1b4624a85390af2 0x15e427b46d387ae 0x1aa4165859c89ef))) (q (q (w 0x170416585848dab 0x152e257854a8daf 0x9415a46d98816 0x1b7614786bc8db7) (w 0x15e42aa46df856a 0xb5c10946e18aee 0x9d410942d185a2 0xb5e25984c884eb)) (q (w 0x1552371c15b0339 0x160424a44dd89ba 0x125425985828dcb 0x156426244c98992) (w 0x33409746e789c6 0xed41db86688dd3 0x19ac1de867a8dd7 0x3e409046eb8dd6)))) (q (q (q (w 0x1b7e36f82b68ddb 0x1bbe1da83bb0b69 0x1bbc33d83c10b6d 0x1bc60c5819e8ddf) (w 0x84a379c5ab0b5e 0x1bd61248239059e 0x11f236ec3210db9 0xddc1ef46f786da)) (q (w 0x1bee068812e8df3 0x180c37ec0d10255 0x34430e46ff8b56 0x4b2380c12b019e) (w 0x17640074703811a 0x17ec046861a8e0b 0x1854040800e8e0f 0x150429f47098bf2))) (q (q (w 0x14762ac851c8e17 0xff4200837908fd 0x1c3e17183de8e1b 0x139428fc5410a3d) (w 0x1c4625684ec89cb 0x16d2366c6cd07a9 0x7d42d74713877a 0x14be2bc852e8e2b)) (q (w 0x13e227ec4b109f9 0x13f429944f98aea 0x17762ee800e89fb 0x3a38bc5f9001d) (w 0x174400747198bc2 0x1c6e16982128ba3 0x1c6a38ec231055d 0x15f424a471b874e))))) (q (q (q (q (w 0xdae1b1836a8afb 0x1c7e1df83c30cd1 0x1c862ee80830cad 0x1962391c4af09c5) (w 0x3a392c7190106 0xedc2ec86550106 0xf0c33547278e4a 0x1c9e39387298772)) (q (w 0x1cae32c808d0c0d 0xedc32a808d0c05 0xb34109472b8e56 0x16c41e286548e5b) (w 0xf1c1e185b28e5f 0xef433f472f8e5e 0x179400747318cde 0x15ac29345e58426))) (q (q (w 0x1cce2e6800e8a4f 0x125427185590afd 0x39239ac1a109c7 0x12cc2734737819e) (w 0x1ce62ba857289cf 0x11ea263c4b1098d 0x14fc1ea473b86da 0x20c09644b18962)) (q (w 0x19bc2ec814e8e7b 0x1cfe28282088bb3 0x17e635285f9029d 0x4aa352c0810259) (w 0xedc2db47418192 0x5140f34743878a 0x13e427541e78282 0x4aa275c1df03de)))) (q (q (q (w 0x15e428d47458216 0x14c23a3c5390a37 0x8a415a47498aea 0x1d3628e84c48e97) (w 0x1d3e33a841f0ce1 0x53a276c6c309d9 0x782361c47d02fa 0x1c343618141028a)) (q (w 0x11c047475186f2 0x17f2047c2b5055e 0x16ba3a9c5ab03f2 0x1d4c3aac1ff03ee) (w 0x1cdc087812a8ea7 0xf1c2d54757819e 0x1c4c2d947598c02 0xf141e086688e27))) (q (q (w 0x172400747138e26 0x79e0f3800e8eb7 0x16ca2eac5d5001d 0x1d0e3a1866b0776) (w 0x1a323aec3e50b7d 0x16a23afc5bb0776 0xd3a2f0c5e10776 0x5b2183c363060e)) (q (w 0x15042c0416d8282 0x1326264812286c7 0x16061fe840108f1 0xbb2257c4af0aad) (w 0xad22abc20d0422 0x15ac2b04761846a 0x1d8e044800e8ac3 0x1d9630f815b0d01)))))) (q (q (q (q (q (w 0x111a3b3c2b90569 0x35c3a2476987fe 0x1dae27681a28e8b 0xcee22f833b0815) (w 0x1db632c83bf0cf5 0x133c3b7c56d0939 0x6343b8c14b0002 0x1f42c74185830a)) (q (w 0x1c920c6c6330b5e 0x15d42af47738112 0x1dde0c581a28eeb 0xd204bc09701c9) (w 0x974218425984b2 0x127c24e80008ef3 0x127e124823a893b 0xad23bdc1050259))) (q (q (w 0x42c38c477d805a 0xadc24f82b28eff 0x1a541dc8664893f 0x18841dc861a8f03) (w 0xed41dc86568f07 0xb54109476d8eda 0x1e1e0ad81a28f0b 0x4c2259c4b309fd)) (q (w 0x56c20544ff816e 0x1e2e27b85708f13 0x19523c6c089025d 0x9e43c7c659076e) (w 0x116a3c8c7290dd6 0xeec2d8479388d6 0xf1c2db47958772 0x16b23cac7950cb2)))) (q (q (q (w 0x117a3cbc6210776 0x1ca43c747998386 0x1e1e24987868f1f 0x15422f0c5e1001d) (w 0x70c0f745518ab2 0x153e2ba854e8ab3 0x1e6e38c83b90ba9 0x67a3cec4b303d9)) (q (w 0x20c3b144dd89ba 0x1c822e6c5cd0f06 0xa6c0448725076a 0xed431c47218eda) (w 0x1a023b1c10b0c6e 0x14823cfc68f076a 0x152419d45218ada 0x138425584ad0abe))) (q (q (w 0xcee24981a309be 0x1414255c56d0a29 0x1c6a256c20904d6 0x2343ad4515874a) (w 0x224374455f8112 0x1c6e21c848e8dd3 0x15223d0c439089d 0x8c415b45498ad6)) (q (w 0xe9e1d382128ad7 0xaca3d1c3290425 0x8a415747a5811a 0xd7c1b282128f4f) (w 0x1ea6119835286cb 0xe9a3d5c4ed0339 0xaac1a643a5874a 0xe9e23584768557))))) (q (q (q (q (w 0x105423e47ad882a 0x1ec60be847c8f5f 0x10d23d9c193034d 0xb4c39647b58aa2) (w 0x1ede082812a8e5b 0x78a3dcc08d056d 0xefc33f40af815e 0x1dbc28247bb8cba)) (q (w 0x1dc2282c2090002 0x3a3b7c1bb0382 0xb8c109414d829a 0x1efe12982128f7b) (w 0xf6a3e0c0730259 0x19523e1c3df052a 0x1c7e38f8657077a 0xf6c3e2c3af0e59))) (q (q (w 0xdc439647c787be 0x101c20a84788f93 0x1f36054812e8f97 0x42c3a047cf825a) (w 0xf7412883da8fa3 0x124c3d581de8fa7 0xfec1f747ab82b6 0x1f56125823687df)) (q (w 0x156a3ebc2cb07ad 0x16c2c6455b8a82 0x15d426047d98bf6 0x1f7617083dc8fb7) (w 0x15ea368c6d107a5 0x12541c387df8e92 0xed424c839f0fc3 0x97c13285048fc7)))) (q (q (q (w 0x94c124841084bf 0xa5e14b844684cb 0x47a223c4390861 0x14c23f2c0f903f2) (w 0xe2c3f285318fb6 0xbc428247db81f2 0xdc410947e785f2 0xb7c3de47e986ee)) (q (w 0xa5e14b84528f7b 0xe2a3f5c23106a5 0x5dc0d347ed873e 0x12c02282b28fdf) (w 0x12a428085188fe3 0x14fa3f9c00104da 0xb1c225453f8ab6 0x1cc094455b882e))) (q (q (w 0x1fd615f844a8253 0x14a20b6c17702d9 0xd041b1c49506c6 0x1fe62bd84948fef) (w 0x15ea3fdc39f0da1 0x12542b9c5730aea 0x143410445758916 0x15ee02a81228a1b)) (q (w 0xf423fec36f08f5 0x14a2367c5770d9e 0x15cc24745298a82 0x7f43fb4573892a) (w 0x12cc2c147ff8186 0x200e24a81f31003 0x160c278c50309e1 0xd3a281c49503b6))))))) (q (q (q (q (q (q (w 0xaba402c34d005a 0xa415748078572 0x9415b48098566 0xada405c7a90466) (w 0x13c40ef480d805a 0x20461aa847c901f 0x204e40282390699 0x205615788090475)) (q (w 0x11ea40bc36708f5 0xc9423d481986f2 0x2076061811e9037 0x11ea370c6e10929) (w 0x20861aa881f88d6 0x208e09981b50b15 0x8da412c42508f9 0x209e206840f005e))) (q (q (w 0xf52414c2350825 0x32c007482b8a72 0xd54361482d8b92 0x15dc2bc853907a2) (w 0x182c2e4839f092a 0x15e613988148aef 0xf6a2e4c37907bd 0x5e421546c386f2)) (q (w 0xe2a417c47d0857 0xae41f0483181f2 0x142e285820887c3 0x101420581730839) (w 0x1076367849482e7 0x174152874707a9 0x14ce2a085328d9f 0x76a2a0c8010929)))) (q (q (q (w 0x15040f747478186 0x12543ef83889003 0x1aee10d86ba8fbf 0x1232419c2310699) (w 0x107c229478b8f16 0x20de1b383da906b 0x7321f7c14707dd 0x5040b541cd828a)) (q (w 0x11d6200847482d7 0x6521f8c14707e1 0x5040b741958286 0x72e0a281ca82df) (w 0x157a390c7210ddd 0x804113455f8106 0x9be101826e844f 0x9aa136c20304d9))) (q (q (w 0xfd420d426b8406 0x11c61fc84708837 0xc020e4c13d0391 0x81417f4301840a) (w 0x64609d819085ff 0x8920b0c13902c1 0x80411142258402 0x88e09f83e88403)) (q (w 0xfaa1f3c13f07cd 0x1cac3a143e9827e 0x1c9e393874287d7 0x1e5a183c0cb060d) (w 0xf043f245cd8b9a 0x1e5e04087b28e57 0x1f5a3d9c3b50fd9 0x7f440e47d78936))))) (q (q (q (q (w 0x1fb61d783da8fcb 0x1bca3f9c2030fe5 0x7d427546f38ea6 0x61609d818489d7) (w 0x1fea12fc20304bd 0x8143f347fb876a 0x129e25380008fcf 0x2254c4a90001)) (q (w 0x128c00044a18942 0x625280008947 0x52a252c4cf0295 0x134c0a544cf89a2) (w 0x52e26a814a89a3 0x822269c5070411 0x160c24a42098a12 0x12562bf849489ab))) (q (q (w 0x1362283c56d0a1d 0x15bc25044d98ada 0x134e2b784d28943 0x133a251c5690945) (w 0x154c00044cf8ad2 0x13462a984d08003 0x1332104c5530411 0x14dc25344cd8a6e)) (q (w 0x142629b850a894f 0x3a254c5010951 0x51c00741418282 0x4de09b800e828f) (w 0x3a0a1c143001d 0x178c0074145828a 0x142e2d4800e8a03 0x3a287c5e9001d)))) (q (q (q (w 0x17c400745378bea 0x15a62f6800e8aa7 0x53a007c589001d 0x2c0a74007800e) (w 0x36006814e8017 0xf9a0a7c2070445 0x81c1f44223840e 0x53e1f9814e87cf)) (q (w 0xf9a111c3f30445 0xfec1f843e787e6 0xfae39483ea87d3 0x1f6a1f8c3c50fc9) (w 0x12643fd456d8782 0x15fe1e287fe8adf 0xaa22c1c215055d 0x14741c68343023a))) (q (q (w 0x15f424a87490a4e 0x1ff410945898ff2 0x182c10984730c16 0x2c00381448b53) (w 0xde43e185a88bc7 0x17a6370844e8b53 0x13a22f6c3b107b9 0x9c440a44e9894e)) (q (w 0x17d63a681208be3 0x154394c0ef0259 0x1da63b484528e9b 0x184422385510929) (w 0xdc41ed47db8c1e 0x30405d84a88fcb 0x1ff602181128ff7 0x1fb23ffc103025a)))))) (q (q (q (q (q (w 0x2b418747ed86e2 0x20e620f8296903b 0x1f7241dc4a90a8d 0x12a429247dd8762) (w 0x34003875a907b 0xa92420c00b107f 0x17d602e82c30bea 0x183c30884390ae5)) (q (w 0x210e21c85e88ae7 0x47a422c8390c21 0x84a423c6e5098e 0x212e3058849875e) (w 0xd42426c55f0259 0x85c12f484f816e 0x20ec1114851843a 0x214e023875a9077))) (q (q (w 0x4ba42ac077025d 0x6cc41f485781b6 0x2dc095483f8c16 0x434085875a90b3) (w 0x217640f845890b7 0xf6a42fc41f08f9 0x182c109836f1096 0x1b86370844a9097)) (q (w 0x892430c4390895 0xd3a289c4a90a26 0xa41a9486385de 0x89e288822690cb) (w 0x1f82420c60b1081 0xa741e847e184c6 0x1d24385833d070e 0x15f43fc86e50a4e)))) (q (q (q (w 0x107615f841c90cf 0xd3a434c2f710cd 0xf8c22f486b81a2 0x21be0bf80ea90db) (w 0x21c610a82ef0699 0x2b41894873870e 0xe2243ac351069a 0x1bfc43580ef05de)) (q (w 0x21de111845a90d7 0x8741a080130551 0x10dc10d814e90f3 0xa14151487b8552) (w 0x4c254487d8512 0x21fe15382a30076 0x116c22c80a305fd 0x22062a282228147))) (q (q (w 0x10c2416c0d31059 0x1272441c28d050a 0x9342074037806e 0x1b3408f48858826) (w 0x221e3de83dc8d9b 0xcf2444c0c104bd 0x86c3fb488b8436 0xe1c07988888fef)) (q (w 0xd02444c3890686 0x444076488d8436 0xb8c16f884a911f 0x21d21ecc3d91123) (w 0x1da2449c20d0492 0x218a210c20b0842 0x2dc4464895816e 0xeb41d58212911b))))) (q (q (q (q (w 0x12c625886e4912f 0x210a44cc4850c09 0x10c244dc611057e 0xd141cb489d8912) (w 0x1da4413829308fa 0x107c206842108a6 0x20441eb442187d2 0xae420f86e50e16)) (q (w 0x1034017885b0842 0x181c14d841f081e 0x183c303889b07d2 0x3243ad48118c2a) (w 0x4ac096802500e6 0x227e08282c10b16 0x154153821b0dfd 0x16ac450c105025a))) (q (q (w 0x125428e889f1147 0x181c30288110c1a 0x1fda408c8990b56 0x1084095860d016e) (w 0xafc30881050dfe 0x16ac14d82b9079e 0x4b402a82a68843 0x107c2068105042a)) (q (w 0x216c02a812c8fef 0x103410a802f054e 0x10e42258415081e 0x147425787f70c22) (w 0x228a3fbc5ab092a 0x1fdc30684950a3a 0x181430a88110842 0x226430783e90c0e)))) (q (q (q (w 0x1034017816a8843 0xafc4224811881e 0x183a422c60b0572 0x1fde30a88450fee) (w 0x1b94385889f07a9 0x1bfc446812a908b 0x22842d583cf020a 0x1254293851d108a)) (q (w 0x16ac3fb860d0afa 0x22641f484210732 0x2172210c6050c0e 0x92c41346ff85de) (w 0xdcc10947f7881a 0x11d423c437b86f6 0xca414a86bc904f 0x1af6213847c8653))) (q (q (w 0x11f2422c44508a5 0xdb430144238846 0x217623a847a90b7 0x12d42aa87af0895) (w 0x10e442f8611057e 0x223630a885f0c22 0xa6c20f836d0fed 0x227e30783e9111a)) (q (w 0x155422584150fed 0xafc14d836d096a 0x223444f86110872 0x1fde30a860f07d2) (w 0xa0441680370e7d 0x117c109846d038e 0xd44177830308b2 0x87c10c8603069a)))))))) (q (q (q (q (q (q (q (w 0x105420282150436 0x182c35e85fd08fa 0x18542e385ff0c12 0x15f42b0854907ca) (w 0x184c30387f70c1a 0x226c30740378c1e 0xa7444e80a2838f 0x148410cc1730436)) (q (w 0xe84284873f0a9a 0xf5c36882bd0576 0x152425a853907ca 0x1fe42a7857d0ac2) (w 0x112401b83551046 0x18543fb860d038e 0x181430985ff0c12 0x226430784210c0e))) (q (q (w 0x71e129847c806f 0x18141d483db006d 0x13640c8429d806e 0x158422c4421894a) (w 0xde414e44d98afa 0x10542044037806e 0x122c3d6844a853b 0x14ec39c853d095e)) (q (w 0x1b94299886a8813 0x122e2d58603073e 0x217c30882bf0aed 0x14ee30380370c2a) (w 0x2dc3d6c12b0b55 0xd5c1a1888901de 0x21a410d838906b2 0x14a42e3860905ee)))) (q (q (q (w 0x184c01b86e50a66 0xe7c306848b0fef 0x204a245c0370c2a 0xafc17786110d7a) (w 0x122c07c85770712 0x1b9429987f70c06 0xe7c2fe853b0c1a 0x181c01b829b0c2a)) (q (w 0x14ee40f845c8917 0xf622bbc42908f9 0x122c35e884b0762 0x834108884a87b3) (w 0xe641f084508fef 0x207e3e1884a87c3 0x1eb2211c48b0846 0xd0c05b85fd01f2))) (q (q (w 0x3bc211860d0436 0x14a429983e10712 0x105425a86e50aaa 0x122c1ec847d0c22) (w 0xf6601b861305ee 0xdf443a824d103d 0x180c3fb847d006e 0x216a1ecc48b07b2)) (q (w 0xf641aa861310d2 0x181c30a8037073e 0xf8617b888a806f 0xf82211c7bd1089) (w 0xde401b436386c6 0x118423c403787b2 0xf86231847a87b3 0x21ea245c481006d))))) (q (q (q (q (w 0x142401e80390a8a 0x1ecc15e82bb0fce 0x14cc2a783d110f2 0x1fe429c851f0a52) (w 0x183c13184b50dca 0x180c43382f10916 0x17fc304839f06da 0x181c01b84550b8e)) (q (w 0xafc43042f186aa 0x1eb624186048917 0x11ec01b861505e2 0xbc4235848c85e3) (w 0x12d42b88607073e 0xbc601b87ad0c2a 0xbc42d482530df1 0x16a41ba847d006e))) (q (q (w 0x160a01bc2f1006e 0xbdc3f1833d04ba 0x14a41e882b910b6 0xbc625a86e50a72) (w 0xdc300861306aa 0x16a603e812c8b07 0x160e30a85831131 0xd5401b82f10c01)) (q (w 0xbc630286130c2a 0x84c2f8841f0ae5 0xdc300860b06e6 0x14e41e882b904ae) (w 0xdb41aa8607096a 0x1854303858305e2 0x160e118840c85e3 0x12b23d6c373104d)))) (q (q (q (w 0xbc43d640418082 0xabc125881485e3 0x1f9e0be8840895b 0x85430683e50809) (w 0x4aa40fc2af0e3a 0x211606b882d8202 0x1b6e11986db06a1 0xada3f3c7e708f9)) (q (w 0xbc43f3484b80ea 0x1cfc255826c85e3 0x107c430861084db 0x1012255c47d082a) (w 0x11dc24e84150442 0x116422f846b013e 0x744238422187ca 0xad20e8c45908be))) (q (q (w 0x8c438e86db10a6 0xcf400c822488e3 0x2b41a847e7867e 0x11c6419823108e2) (w 0x5ac18180d90fd5 0x9ec01382130eb6 0x1c7415a825704e2 0x5e4118860b08e2)) (q (w 0x11c6061812281b3 0xbc23adc0c91099 0xbc630a85730902 0x1e8a112c0170449) (w 0x9f415942918522 0x9ce13986c48ae7 0x1c74149c29308a5 0x20fa362c2cf083e)))))) (q (q (q (q (q (w 0x1d6c09547a38106 0x1e1616787848eb7 0x84c16a84270ed1 0x1e9e16a87a6907f) (w 0xd3a426c1b31081 0x21341784853861a 0x15e6105857885e3 0x213615b804b0259)) (q (w 0xf5a149c2930ed1 0x36415c844b0a7e 0x8c42c18413082a 0x10cc2ad804081b3) (w 0x12543ed854f095e 0x17fc30483e50ff2 0x183c3088439006e 0xadc16b857a8083))) (q (q (w 0x112c1c780b70aba 0xd541e4834d06a2 0x8c42c180d9082a 0xdc30082f10c0e) (w 0xd0411284c881b3 0x482112c57d0a4e 0x63c07a84350076 0x141c3fd82248a7f)) (q (w 0xf24163850d0e7e 0x14fc2f483a30742 0x1fe426a854f05ae 0x10430680d90c06) (w 0x17fc30486110872 0xe8c1d080370b8e 0x1814242860f0bfa 0x36630382f1073e)))) (q (q (q (w 0x1da2112c41f0b05 0x8541388405082a 0xe5a29fc2b50566 0x10ca2bdc353055a) (w 0x116422f848903d6 0x2dc077857b05de 0x14fc02a84c90242 0xae4112860d07ca)) (q (w 0x152416b853907ae 0x135425a854f0eea 0x17f41cc87f90afa 0x12141f480d90c1e) (w 0xbc430a839f0c0a 0xdc30086130c0e 0xc0c15583968af7 0x3bc29f82cf107e))) (q (q (w 0x1524264884700aa 0x105440f42ab8afa 0xe3c119847d0dea 0x2dc1a783510606) (w 0x18342a483e50556 0x183c30582250afa 0x1804309848507d2 0x180c2bd8355006e)) (q (w 0x12141f480d90732 0x181c178839f0c0a 0x209a155c6150c26 0x15ee20f87690422) (w 0x143411f82470809 0x30405d80f50952 0x14fc02a84c90242 0xae42bd860d07ca))))) (q (q (q (q (w 0x152416b853907ae 0x18242be84d5096a 0xdc30085c70bfe 0xe8c1d086130c1e) (w 0x12141f480d90bfa 0x181c178839f0c0a 0x91e30982ab0c2a 0xce442380f50441)) (q (w 0x18341f28173066a 0x1dd42a484af0956 0x18243fc857d092a 0xd641aa85c70bfe) (w 0xd6439f85090a9a 0x112415582470792 0x17f430783e901b2 0xe842ff8609090a))) (q (q (w 0x18541cf86050746 0x366309860705e2 0x18020b9c18f086d 0x16ac08280370eb6) (w 0x18541cf860501b2 0x1814241860705e2 0x181c1788615073e 0x886190831281b3)) (q (w 0x8c41a880ad1065 0x2c405487ea848f 0x12ae29485628557 0x10542b1c7ad08f9) (w 0xf3425a85550896 0x183c308843901b2 0xbc41cf8605090a 0x158a1e6c6150c0e)))) (q (q (q (w 0x16aa1e6c3cd083e 0x16aa2bdc8230f46 0xb742c581330ef6 0x15f42a4857b0a7e) (w 0xf34306804107ca 0xe8c1d084850c1e 0xbc41cf860501b2 0x184c01b86010c0e)) (q (w 0xe7c30284830c2a 0x10630382f10c2a 0xcf206cc2f7067d 0x1cb41ee42f185ee) (w 0xdc30080410fee 0x35409543cd8c16 0x1cb43f483de81ab 0xdc30087f70a7f))) (q (q (w 0x1041e683b10c16 0x1060dc81e0806f 0xf3630384990c29 0xf7c30585ed0fd1) (w 0xf344488037079a 0xdc30a84970c22 0xf3625981f0806f 0x4aa2bdc07d025d)) (q (w 0x2b40a0458b819e 0x40439945c78056 0x3d425445e98206 0x3dc25345ed81e2) (w 0xec442445ff81e6 0x3400587328c03 0x18941b546058c4a 0x182e160858c8c13))))))) (q (q (q (q (q (q (w 0x1812306c62506f5 0x6d42c64605800e 0x184604282b68c1f 0xc3a30ac109072d) (w 0x5bc0d346f58642 0xec3f9416f8fde 0x1eb601781a68f47 0xe5a3edc195034d)) (q (w 0x108c3f447ef820e 0xc8440e442386de 0x1fee147827e8fef 0xf72302c6250c09) (w 0x1d4399481d85b6 0xa41a8481f80f2 0x1ec3054823825e 0x186a305c5fb0e0e))) (q (q (w 0xb2c15f858d00fa 0x14e02981128e0f 0x1fc605487f10e65 0x1782413c36b0699) (w 0xd3a41fc3970152 0x202c41f436186c2 0x202e37787950e86 0x209e3af88270e85)) (q (w 0xadc1948045072d 0x202a41fc27b055e 0x9c4157883f0652 0x1d7c1a68353104e) (w 0x202e37787950e86 0x8cc2f087ef0ddd 0x225c3a1880b0f2a 0x202c11486ef0ebe)))) (q (q (q (w 0x225a3f7c7950e86 0x202c11486ef0ebe 0x1fbc30a87430f2a 0xc1c2f047ef8dde) (w 0x1fbc138827b0426 0x1d7c40582330452 0xc1e37787950e86 0x1bca2f0c5550f41)) (q (w 0xdb442e475f89ce 0x1d0c377830b0606 0x171c1a84307860e 0x12141f446ef869a) (w 0x139c0cf47438826 0x1e840c584dc8f2b 0x1fbe20a86f689bb 0xfac3cd87450ed9))) (q (q (w 0x6640408087011a 0x42c09843eb860e 0x4143b6480b81ae 0x1a3444b4827860e) (w 0x344098483f8eda 0xc1c3c783eb104e 0xfac0968306904f 0x216e11083509093)) (q (w 0x512430c0dd0e31 0x43409641458156 0x219e1f583070e32 0xac3dc87910fb5) (w 0xc1c00180dd005a 0x6560ca816e8f23 0x1e4443380a90259 0x4bc1f58307104e))))) (q (q (q (q (w 0x652433c3eb060e 0xad20cac16f0092 0x1243ed47fb8ff6 0xad436e835090d3) (w 0x8cc3d487b90dbb 0xfac097830690d7 0x1ee4118816e90f3 0x21ee096804b0092)) (q (w 0x1e4406f80d70e32 0x209c43386eb10f2 0x1e6a1f5c30707d6 0x4bc09680dd021a) (w 0x1e3c3b683071016 0xd3c12582389017 0x42c3cd423986a6 0x219e3b68307021a))) (q (q (w 0x50e0a18141034d 0x42c0a18791025d 0x209c0468849021a 0x3744354791860e) (w 0x21ec2ee4849811a 0x212443c80df01ae 0x2343c8867f0cd2 0xfac1db83b5104e)) (q (w 0x20c42643eb860e 0x37406b85dc8f23 0x104c0bc816a904f 0x2bc390416b881a) (w 0xc1c06f812f0256 0x209c41640af8dd6 0x1db418380830e42 0x1bac18386fb0dd6)))) (q (q (q (w 0x209e081812c82f3 0x37406b87250e32 0xc1c3b6829b0dd6 0x682392c179076a) (w 0xfac30384930e46 0x21260c58690905b 0x70c34a848103e2 0x20b427784fb03be)) (q (w 0x15439080ef0ec6 0x124c392812f0256 0xed4303815b060e 0x1c82277c3eb02f2) (w 0x2dc097812b0202 0x4aa277c30709de 0x4ba155c0d70556 0x1c8438c872581ba))) (q (q (w 0xc1c11887910556 0x5e41da86eb0eda 0x2bc27786208557 0x5e41da82ab0f3e) (w 0x1ea41908350815f 0x4343bf41798466 0x3543b9812c8467 0x215a155c3070536)) (q (w 0xc1c15582330112 0x212431c42ab815e 0x70c31c44ef890a 0x8bc41f83968dd7) (w 0x1eac347816b0696 0x37405b83eb0c0e 0x1e3c18380df0f06 0x1bac24284ef07d2)))))) (q (q (q (q (q (w 0x1e6c02384830f02 0x37c06e80d70f06 0xfac30380af0256 0x414183880b0f1e) (w 0x2ba117c307015e 0x33411946eb890a 0xc1c09780af025a 0x56c1f2833a8e43)) (q (w 0x8ac44b83968677 0xcec347816b055a 0x18e434a83e90386 0x181c346848309de) (w 0x1a44155862107d6 0x19ac05680550dd6 0x2bc119812b01ae 0x1c8404480830e32))) (q (q (w 0x77a117c307045e 0x124c0ad878709da 0xaae0e185d08467 0x49c06f80d50e4d) (w 0x8c420940d5860e 0xcee10a840a855b 0x42c1ca880d0e09 0xe56096812f021a)) (q (w 0xe5404487d10e4d 0x8bc1db83070f1e 0x8c40b5422f815e 0x70c119850f072b) (w 0xfac05b80d50b9a 0x120c29b814700aa 0x157c24285690316 0x1d1404480830ba2)))) (q (q (q (w 0x1edc18380af045e 0x219206ac307015e 0xc1c09388670726 0x1bf406a822f015e) (w 0x8bc37d8307045e 0x70c22e40af860e 0x49e14a82ec81ab 0x672117c77508b9)) (q (w 0x70c0ec423389ce 0xff42c1869883b3 0x1b743f5430787f6 0x1b7a1c9c2310ad6) (w 0x6821f5c321068a 0xa420944ed80be 0x54402044ef804e 0x139c259819d03da))) (q (q (w 0x78406d81448083 0x56c34740db83ca 0x1da412682b48abf 0x107c207456b85aa) (w 0x7d40dd81ec8b07 0x32406685dc8377 0x181e015812e8b9b 0x1b761ed87c907b9)) (q (w 0x92c11d46eb815e 0x1c9e04188268e43 0x1612213c42708a5 0x164a3b1c05f00da) (w 0x1d8e3b185b100b6 0x11423acc759006d 0x1b426447698586 0x157e2af86208edb))))) (q (q (q (q (w 0xa923b9c0c3067d 0x126c3fa477f857e 0x1e0e3ce84d48f03 0x6460c884a709b5) (w 0x1a8c00580070a6d 0x1e1e0d4800689b7 0x17423c7c1a90bc5 0x1e4631e800b000e)) (q (w 0x1e6e0668087025d 0x185a38ac7150b59 0x1e423cec1fd03f2 0x1e7438a4791801a) (w 0x1c005850a8e2b 0x16ee2dd800d0b76 0x69a11bc885046d 0xb2c331479f90d2))) (q (q (w 0x98c15147ab8582 0x1cc03b81e68feb 0xf9431341e781be 0x203620a840e9017) (w 0x16fa416c17b01c9 0xb94109483f8872 0x95c21542e185c2 0x20ba12bc47908f6)) (q (w 0x95c23a832b041a 0xcae10882e884af 0x103a215c2bf07a9 0x158422f482f82ee) (w 0x2136131838a9093 0x1b8624b84390dc1 0x16d242bc18b0865 0x13940d04867873e)))) (q (q (q (w 0xf9436c849490d3 0x21ae058834e8db3 0x9361a6824d1025 0x7940f080ab0399) (w 0x21e60d485ba839b 0x21ee10587e90e1d 0x1d8a442c1b30b75 0x170a16cc2d905ce)) (q (w 0x82c2b542e78902 0x22261bd80ec8ad7 0x186a445c1b30c09 0x1812446c62b057e) (w 0xd941ef48918362 0x32406687329133 0x1fde1a387f69137 0x20c244dc0cf1135))) (q (q (w 0x125c3d048318782 0x178e00685e28f43 0x1c6a16ac2d5084d 0xf143b94427892e) (w 0x3661de80d88e37 0x224a3b9c0cd10a9 0xf04376489384a2 0xf161e284708783)) (q (w 0x122a215c49b0855 0x80c13644718936 0xd8e1df836284db 0x17c20c8c13b0321) (w 0x126c20e448b8416 0x17c61e385f4883b 0x10222c4c3c70b11 0x7dc0204409892e))))))))) (q (q (q (q (q (q (q (q (w 0x156e24d855a8083 0xbc21e0c1f90781 0x7f41e242f1877a 0xf161dc877e877b) (w 0x1072215c3b90855 0xefc3f043b98772 0x137624b84dc883b 0x86c160805f054d)) (q (w 0x12e403843b7876e 0x18f43c845f58946 0x1dfe01288648ddb 0x7dc2fd81a90c09) (w 0xf9420341f583ea 0x199c10d86ac8f23 0x219614883dc8fc3 0x1d5e420817b0ead))) (q (q (w 0x7de0fb875303ea 0x36e06d81670281 0x59e2cc82c30cb1 0x22e04580850a15) (w 0x7e60fc887903ed 0x1e1c005800d0285 0x104a420c1a90f0f 0x9f424f4237846e)) (q (w 0x3406d489d8006 0x6a40fc81f50b02 0x36433540db83ee 0x2a0fac6950cf6) (w 0x6a406d81f98b02 0x98c21b40db83ee 0x227e006855283ef 0x1162450c0db0b5d)))) (q (q (q (w 0x340a3445985ee 0xfee1fd80070016 0x2c451c00d0281 0x11d61928474914b) (w 0x229e2d182c30cc9 0x22a6129825108f9 0x158a22ec4ab08b9 0x12042df44298852)) (q (w 0x158a455c5c30957 0x5ec44748ad884a 0x70c0ed48af87b6 0x2c00385689163) (w 0x175234ec69d001a 0x1974006800b000e 0x197c0ad861a8cbb 0xdc06d85fc9167))) (q (q (w 0x22d620f88108bfb 0x22de32c82630cf5 0x22e606d81fb0c2d 0x18a245dc05f0cc9) (w 0x1c6245ec6170316 0x22fe005800d000e 0xf020ecc0db03b1 0x1b9e06d819f0dce)) (q (w 0x22fa460c00b001d 0x1c287468d8d1a 0x1a6634c800b001a 0xa9226dc00d09b5) (w 0x1352272c19f09ca 0x125c24a42338466 0x36c40048bf81b6 0x230e012812a9003))))) (q (q (q (q (w 0x52a462c1c103bd 0x52e1fc817103a6 0x3520fac52903e9 0xff423b40d585ee) (w 0x56c35344018802 0x1a9e0d086f10c52 0x18ca463c43910ad 0x86c15348c981b6)) (q (w 0x22411682b49197 0xe84284422d8e5a 0x4b40818704919b 0xe8c1d0850c919f) (w 0x23361d188cc91a3 0x20a2469c545029d 0x1e43b0416982d2 0x1d862a8843280f3))) (q (q (w 0x8da414c39f07a9 0x40c3e044ef89de 0x235e07a849c91ab 0x236621c8761117d) (w 0xf7a1e6c3cd09a9 0xebc17048db85b6 0x1fa41ef88dd87b6 0x3e440048df8fba)) (q (w 0x23862d986690e26 0x122a471c1a90bb1 0xea437548e5859a 0x125c165882891cf) (w 0x13ae05b84ea9053 0x1b32474c0bf0939 0xeec06d80f9073e 0x120c33448eb8932)))) (q (q (q (w 0x1f9444348ed81f2 0x156606d855891df 0xf6c1ee837105c1 0x1afc09382b286e3) (w 0x23c60a78856824f 0x23b40f848f38882 0x36c26a84b301b6 0x23d633c84990c6a)) (q (w 0x19ca46bc0f111ad 0x23d447bc18b0902 0x180c31a80af0cd6 0x36c3c148f591c6) (w 0x21de0a5887691f3 0x19cc470c48511c1 0x12640e188f90316 0x2bc33588f50cee))) (q (q (w 0x19e447186030c3a 0x11f247ac5b30c6a 0x2e447444238846 0x16c0da859491d3) (w 0x1fe424b8675033e 0x16cc27d84f90e46 0x16cc47680db03e2 0x1cbc473871291db)) (q (w 0x1cbe33788ed0e27 0x6240ac81530edd 0x23dc39748e78306 0x180c31a867911ea) (w 0x1fa446d472f91c6 0x16c32a859504e6 0x23b6337805500da 0x36c27d8723033d)))))) (q (q (q (q (q (w 0x23ee1d488ee91ef 0x23f633780f90cd2 0x15ac46d88650565 0x23b416c86550b2a) (w 0x23dc02a806d00b6 0x19bc33a88fd03e6 0x18740e185b301b6 0x125c38988f883e7)) (q (w 0x70c33c866f03e6 0x23820f9c61d0cee 0xb6630e86770386 0xf6c1ef83310f79) (w 0x2dc1bc856b81d2 0x15aa32ac66f024a 0x19c22b5c66f016e 0x15ac0ef815b10be))) (q (q (w 0x18740e1860301b6 0xdbc1d888868ad7 0x130c388856b0fd2 0x125c33a88fd0caa) (w 0x19e406d866f05b2 0x62c33988ed0cee 0x1c4c30185b303e6 0x18d433788f50e5e)) (q (w 0x6cc2ec41f391c6 0x109c1b7c67505b3 0x120c334839f0ad7 0x1fe439c84810ce6) (w 0x19ac05780db0932 0xf3606d83cc8cab 0x195633c86550c69 0x109c235874f08f1)))) (q (q (q (w 0x62c3c14713891a 0x15427f472f81b6 0x1dc227fc1a103be 0x11bc27f815902a6) (w 0x1c8c39c84f1091a 0x19d445f87f909aa 0x15040f6818305b2 0x19a41cf80fd01f6)) (q (w 0x36c2eb866d0c92 0x121407781c30932 0x19dc0e1872f0ce6 0xb66057866b0932) (w 0x36c16c85410ab1 0x19dc3358499015e 0x180c30e86350caa 0xb660f9867911c6))) (q (q (w 0x68227fc54711e5 0x22fc1b7454180aa 0x36c0ce436f8e46 0xdfc2b546558316) (w 0x1ce40f884830cd2 0x195426f836f09f2 0x56c24086730316 0x1540cf437f81b6)) (q (w 0xdbc06d80ef025a 0x15ae24086730316 0x125c3a783d9081d 0x19540a8856b079a) (w 0x1204339818b06de 0x14fa1b7c37f0ce2 0xdfe37583af0762 0xdbc24183af8e3e))))) (q (q (q (q (w 0x19d21b7c6790cde 0x1fa415c82df0f42 0x1c4c1cc83db07ba 0x13ec27b84af0ae2) (w 0xec43f442df8cde 0xf661ee83b187be 0x238c301836f0c39 0xdbe0f982d90c6a)) (q (w 0x1504097872909d5 0x13de0ad80db09d7 0x77c27dc0ef10b1 0x138427c87110ab2) (w 0x121433444df89be 0x36c26f44e181f6 0x56c27b84df8386 0xdbc30e86770386))) (q (q (w 0x238c0f986350c06 0x36c26f84ea89ef 0x21dc28144df8386 0x7b405b85450306) (w 0x12cc2b0812b094e 0x15f407784e101fa 0x175c324880109aa 0x19cc0ac81c301b6)) (q (w 0x19cc2428669075e 0x19dc27b84df0cde 0x18d40f982d906de 0xebe47186030c3a) (w 0xebc0c582df03d9 0x19dc0e1867901b6 0xb641b784f70c3a 0xb7e31a88e30c06)))) (q (q (q (w 0x1d3c207842307d1 0x54416f84970cea 0x19bc27b867109be 0xdbc30e86770cf2) (w 0x7cc16c86350c06 0x18425341f391c6 0x13cc0f442d980ce 0x14b41ad42df89a2)) (q (w 0x62c0f6435b89a6 0xebe1f2845e86df 0xf943fc854f086d 0x134603683c08847) (w 0x722269c1b10bb1 0x12f407f41c989d2 0x27c0e440ff8946 0xe7c246409f827a))) (q (q (w 0x12f610d87888393 0x137e313841f0c55 0x168201ac25b0069 0x96e3d58593057e) (w 0x1a4a270c05d0991 0xcdc1c444e9892e 0x56c39a43378a66 0x1b9419b884689d7)) (q (w 0x86c36c43378da2 0x1a8c26d44f782b6 0x16941cf859689b7 0x14fe43385c48a5b) (w 0x211a19bc0f9066d 0x21a4465454181f2 0x5940e6456b82b6 0x19a4061861e8baf))))))) (q (q (q (q (q (q (w 0x1d24141838a8c07 0xe2e1ce87f90962 0x1876003800d1181 0x185a31ac56f0c5d) (w 0x2d4089464981f2 0x12ec06343ab8756 0x12ee3b581de818f 0x102a32ac1c31001)) (q (w 0x10e4331440b8436 0x40c094466f8cc2 0xdcc05a80e88253 0x2c003889e816b) (w 0x70c17b845e86e7 0x1acc1cf86828ce3 0x3ec07e84a68cf3 0x1c4e17985048dd7))) (q (q (w 0x1bb2394c15b0f21 0x4cc2c747358362 0x126c24c86b68e9f 0x18cc03685ae8ed7) (w 0x1e0e3d085c48ee3 0x17f23d5c1b30d19 0x1c2ee48599172 0xdca432c00d0016)) (q (w 0x19fc43243738d3e 0x166e2cd861c8cff 0x48a30ec05b0b1d 0x6d41b9469f80b6) (w 0x219e337866690cb 0x21a6333866f091d 0x1b4a43bc5810bc5 0x3e43444887857e)))) (q (q (q (w 0x3e42c7489f8c8e 0x48c08f805b0b2e 0x199416085a29173 0x191c0c586b2917f) (w 0x212e13e884a9183 0x228a470c23106a1 0x195a451c00b000e 0x47c036877101f2)) (q (w 0x782471c7550246 0x178c003800d0282 0x11e20a0c5810016 0x10940f0846588ca) (w 0x166a212c14102ca 0x6640db44798266 0x10942eb81408bc7 0x12042148140884b))) (q (q (w 0x158c0be81408853 0x160412b81cc8ac7 0x95e21284290902 0x10962c7872f0b3d) (w 0x131c21281330d3d 0x78405b81b90dca 0x6e60a0817703ca 0x1d540dc81b10281)) (q (w 0xb2c3d041b984ae 0x1042e085850aba 0x62c2dd88850362 0x6e42d785c50956) (w 0x109c34240418ac6 0x79c06f812e8373 0x7940bb814083cf 0x168a020c041019e))))) (q (q (q (q (w 0x23404542579176 0x52e09c814a8117 0x7ba212c1b110c9 0x36c0f841ef81b6) (w 0x7b606d81ec83e3 0x232a214c0db0de1 0xefc3fa44ab8786 0xed61da88288abb)) (q (w 0x1372210c13b0841 0x4f447344dd81b6 0x13ae0fd84ea8ac7 0x1b322ebc0db1005) (w 0x36c35343bb8776 0x1a9e09e876e8d3f 0x13da1e3c3c70ed9 0x7ec25d43c38786))) (q (q (w 0x8b6106822c8977 0x21ea249c49310b1 0x36c45844f7841e 0x1bc60fe87468d9b) (w 0x21320e4c4990391 0x36c1b743bf877e 0x1d1e24b884286df 0xf0a1e3c1ff078d)) (q (w 0x7ec2b543c383f6 0xcae106832a8ad7 0x103410a82a710cd 0x1036228844f082a) (w 0x1db63bf802910b5 0x1dbe29a84b303dd 0xe5a3bfc4390d21 0xb0c25543218642)))) (q (q (q (w 0x200e16184dc8feb 0x14b2414c215109d 0x139c21448438596 0x213e1aa8862909b) (w 0x131626287230851 0x1f6a379c6f30b7d 0x1314268472382a2 0x98c27244c580da)) (q (w 0x1f6e15f84aa89cb 0x195a42cc8d50aa5 0x39242dc6330a82 0x96407248638166) (w 0x213c1c4425981d2 0x2dc37285330da2 0x4fc22f484f908e 0xbdc1d74865827a))) (q (q (w 0x201e12e8806875f 0x1c4a433c785055d 0xc4c3d4471385f6 0x1db20bcc00502f2) (w 0x43439e4005800a 0x1ea604681428edb 0x114a43dc0470569 0x15ca1fec3fd07fe)) (q (w 0x51c15643ff8106 0x91e11882470dde 0x84a229c837015d 0x17c40145739152) (w 0x215606e8854906f 0x20ba429c0d710a5 0x2ba417c8b5083e 0x1eec30045c98b92)))))) (q (q (q (q (q (w 0x1eee2e488a9015e 0x114e3dd84530e3d 0x1c7e191832f08d1 0xf6c197c32f102d) (w 0x114c2e484010e5a 0x2ba2e4c0af06ce 0x1724229873106fe 0x114e06e882286ff)) (q (w 0xde42e4c3a907b5 0x20ea057c0af06fe 0x17c272437f840e 0x169433386891182) (w 0xd32272c0af0d66 0x94c124847708c6 0x9261ef84010c02 0x5160a281470e3d))) (q (q (w 0xd420a3c1b90d05 0x165a014c029004a 0x2bc2a084c900ba 0xe220dcc0af10b6) (w 0x14c4129c0af01f2 0xf8412643898e56 0x12041fe82971072 0xd3c06b8144852f)) (q (w 0xecc195832311aa 0x9242298297052a 0x14bc439855c828b 0xa5e05782630a36) (w 0x1b9a195c0f9109d 0x221434e867f0316 0x6b43ac87630366 0x11e434643e181b6)))) (q (q (q (w 0x5141f081b3110a 0x5160da84810492 0xf8605782971055 0x96c2fe805509b9) (w 0x40c46a86a5104e 0x196433086630baa 0x15440143fd815e 0x209c2cc84638bfa)) (q (w 0x1c6408188d50d4a 0x11e605786930d22 0x1b9e15f885904b5 0xf8434284390811) (w 0x1026057849907aa 0x103420a846108ed 0x15406f84510d3e 0x1a94413812b0bfa))) (q (q (w 0x102435785690206 0x14f4273851b095e 0x1b9c1ea85430a72 0x114c1fe84790932) (w 0x37e057848110a6 0xd3c29782ef04a5 0x23ac1ea80b70a72 0xcaa206c0af0932)) (q (w 0x19642d886570932 0x17f2195c0af01b6 0x1664230c4d10356 0x3e429a85f105ae) (w 0x1a4445b85b71062 0x2bc06d86930cf6 0x14d416b846089a3 0xafc12d85c11062))))) (q (q (q (q (w 0x2bc1cc83e104c6 0x1a1415f840888c3 0x102624c839908c2 0x1a0c35782bf0819) (w 0xcac26884090b7e 0x37e240839901be 0x1204429845307f9 0xff6019888e8657)) (q (w 0x16c409985930cba 0x1bf2195c6590656 0x10362a984098206 0x209c35284630b2d) (w 0xa5c2ee810311aa 0x118605784530bc2 0x103423084090ad1 0x114c23c84990dce))) (q (q (w 0x109a206c48110a6 0x16dc418852f0ae2 0x1a4c33d8691116e 0x4cc21285a088c3) (w 0xa5c2f044638b82 0x12642318297857e 0x165c0d8867e88c7 0x118c2da813308f3)) (q (w 0x167c1fe869c88c7 0x118423185bf0266 0xe6406f832b081a 0x139438440df8902) (w 0x114c38b88d5104e 0x17e2195c48110a6 0x171409985a50362 0x1dac15f83e10656)))) (q (q (q (w 0x1acc33386890d6e 0x36c0a280df0d2e 0x37e12484810732 0x37c0a2c1b30dd9) (w 0xcac14b86428657 0x18cc32086470932 0x92406f86390c6e 0x37e1b684810732)) (q (w 0x92629e84af0f41 0xa5e105820d0765 0x2bc0ad84e30345 0x94c27e81f08657) (w 0x23542b443b381f2 0xff641f85c087c3 0x1a62206c77f0d25 0x11862ce84538362))) (q (q (w 0x1702172c2e507bd 0x1632231c5b1057e 0x1b3a268c59d02b6 0x10ca271c0af0582) (w 0x139633386610cde 0x138a27ec40d0d2d 0x6a437644e38266 0x1aa40ad862a8a5f)) (q (w 0x1dac27486968a7b 0x150e05787de89d3 0x48a08fc0af023d 0x2bc19e4123815e) (w 0xf5e05783d6867b 0x4821e9c0af07a5 0x2bc0924121815e 0xe1e0578386824b)))))))) (q (q (q (q (q (q (q (w 0xf421eac0af07a9 0x2bc1a043d1815e 0xd0e05783428683 0xe3219fc0af067d) (w 0x2bc152438d815e 0xa9e05782a6854b 0xaa2151c0af0545 0x2bc26442a9815e)) (q (w 0x164e05786d08993 0x140a2f0c0af0fad 0x2bc25a4503815e 0x135605784d4896b) (w 0x1fe22bec0af0af9 0x2bc37245f1815e 0x125605784948cdf 0x175a367c0af10fd))) (q (q (w 0x2bc42345d7815e 0x1b96057887c8da3 0x1f9a01bc0af006d 0x2bc36946e7815e) (w 0x1b8605786e08da7 0x136236cc0af0db1 0x2bc25844d9815e 0x15d605785748963)) (q (w 0x20022fec0af0bf9 0x2bc46c4709815e 0x1cbe057872e8e3f 0x23e2398c0af0e8d) (w 0x2bc2114747815e 0x8ce05782328847 0x13aa19bc0af066d 0x2bc2b544eb815e)))) (q (q (q (w 0xe2e057838a8ad7 0x13821e6c0af0799 0x2bc32a44e1815e 0x10605780408cab) (w 0x238a3acc0af1171 0x2bc443476b815e 0x2be05785408eff 0x136a2a0c4990d71)) (q (w 0x1a8c1ec47bb8366 0x18043f287bc87b3 0xb8e1ec82e30d46 0x17921ecc5290681) (w 0x1c006800b0f86 0x11cc35e85770802 0xb8e1bc82e308f6 0x48a200c0550955))) (q (q (w 0x9c438e457780ba 0x1601280048bcb 0xa9a3dec029048d 0x13c08947d79052) (w 0xf7c197872c809f 0xad2089c36707b6 0xa34227432f80ea 0xb1429c855507aa)) (q (w 0xb1603682a6851b 0x1f7e15d839d07a9 0x1f9625f853907ad 0xc6618c80a10a09) (w 0x1dcc09581010a6d 0x1cc29b41298252 0xeac188407780ee 0x19bc38583d08fcf))))) (q (q (q (q (w 0x13ac45686aa8ff3 0x33c316854109b6 0x209c02a80810c26 0x3340648536819f) (w 0x200e0d884da9003 0x168a067c0cf1001 0x7c44448179006 0x208e263866e803f)) (q (w 0x4cc40b4829824a 0x33c415c5c3102f 0x33c095882a819f 0x12641cf87f89057) (w 0x22fc07586b906aa 0x1a1c044801d01b6 0x41409485370c8a 0x170c09780450202))) (q (q (w 0x33e067882b102e 0x22ba094c0db0c89 0x136c067869506f2 0x1fe60c585d6819f) (w 0x1b0608a87550d81 0x150a3aac7fb056d 0xbdc1c647fb85ee 0x14c6298838c902f)) (q (w 0x1e1410988350af1 0x70c32142d585aa 0x20ae0cb81f08af3 0x1272418c1c303bd) (w 0x16c09048358072 0x18fc27586169073 0xbdc1a1469f8d3e 0x20fe25784949077)))) (q (q (q (w 0xd0a423c4970ccd 0x8bc2f8484f8a52 0x36c2978752845f 0x494150834290a7) (w 0x1ed424a42a1871a 0x16cc3e788ce8f6b 0x134c33585950266 0x1d06080874090b3)) (q (w 0x1c14022858b03e5 0x4cc2d9874110b2 0x162e269866b0b2a 0x740f9810f0e6d) (w 0x162c066812b025e 0x165433581330b66 0x162e1bc84d389a6 0x134c2c588af0bb1))) (q (q (w 0x13dc30088ee89a7 0xf4e1cf83d289ef 0x1252271c26309c5 0xb2c1ea458b8aa2) (w 0xdde1bb82e48b2b 0x1ed22d9c51f0cdd 0x98c1c645d984c6 0x1c161d283da8cd7)) (q (w 0x143239bc0db0c2d 0x19ba3dac35706b2 0x216610d83d987b2 0xa4242dc0db0969) (w 0x92e15982b50496 0x16d2148c58b086d 0x162e17883410c06 0x21ce34280f90c85)))))) (q (q (q (q (q (w 0x1272407c80f09a9 0x70c2eb487d8076 0xb5622282d490ff 0x1914358818b0465) (w 0x15b440383ba910f 0xb8c35a43bb81f2 0x482171c6b9092e 0x7f445044979046)) (q (w 0x15b61bd847c83fb 0xcfa398c2bf0e61 0x11c42e2445d88ba 0x201e2df85b10b82) (w 0x20ea444c60106e1 0xc94189483b8436 0x886110847b0627 0x1a4a447c53f0b6d))) (q (q (w 0xf020b3c25b02ce 0xe7c271425b9046 0xcde1cf83368783 0x20a2271c2c3054d) (w 0x21020fec11503fa 0x208e06d808d0c7a 0x1f3604687cd0e05 0x2324411c8231141)) (q (w 0x17ea0eac1d50926 0x7560ea88a10eae 0x124c02087510c71 0x1060ea849101b6) (w 0x1020eac5811081 0x10606d86331046 0x18f40f080ab0f1d 0x10408a875301b6)))) (q (q (q (w 0xd261a487208157 0x2ac0b1c1630dd9 0x10408a875301b6 0x2ae02081150e2a) (w 0x792248c79d0081 0x2ac248875302c6 0x10606d8041022a 0x21dc0f081a51081)) (q (w 0xad2055c5810352 0x5b20b1c2b7051e 0x5940db416d8056 0x6c4452416582da) (w 0x5962c0802b02ca 0x7840b6c1b110ed 0x7340be8464834b 0x5940f081a5036e))) (q (q (w 0x5de0bb81b682cb 0x5dc0b2816d03c5 0x2ae055816503ca 0x23a0b2c8470cc5) (w 0xb4c37c416d865e 0x6960fd86e282ef 0xf4a0e6c49b0b29 0x126c14641e18932)) (q (w 0x7960ff875883c7 0x2ba0ffc1150ed5 0xc0b640af81b6 0x5960b2886882db) (w 0x162a146c2050631 0x81438942d38666 0xcbe01683488633 0xcaa107c20f0459))))) (q (q (q (q (w 0x126c3bf422d83f6 0x166c02e85ba8657 0x1a143fa86808693 0x16621e9c6690b2e) (w 0x16cc3fa446589da 0x2ac0d981408923 0x195c07c86328157 0x3e433541418b62)) (q (w 0x1c5444784b08937 0x1a4427e85d889db 0x162e274867b0cb2 0x218a2cac7e50241) (w 0x13b42db45d98196 0x195c1cf866689db 0xcf610d833c8c7b 0xcfa334c0ab03e5))) (q (q (w 0xafc321466b85de 0x1e1443d87a68dc7 0xd9446e42298452 0x15aa37cc7dd1132) (w 0xc3aa456b80be 0x1c5613182a48e27 0xf323a8c37910bd 0x85416247538316)) (q (w 0x1926324861e8eaf 0x1a1435783af0d51 0x91a1d7c6750d6a 0x1b6c38e82b5008e) (w 0x624032822c848f 0x19d605e88c480cb 0xa0e141828b0861 0x1b6e0ba8171080d)))) (q (q (q (w 0xd8216ac21105a9 0x6cc1fd4361860a 0x19041f2863e8e3b 0x1dae40586288eb3) (w 0x69c0b7802f0e25 0x62c0d2402f811a 0x7c63c581f08e27 0x14123bfc51f0551)) (q (w 0xbd40fb803d043e 0xaa4141823f05fa 0x1c5420e83e5077e 0x12542a8851d04c6) (w 0xf320fbc66f0a66 0x12c2141c7090ac6 0x5fc01a42f58daa 0x5fe13e8610806b))) (q (q (w 0xbf608288c30ef5 0x107617b80f90719 0x19b2282c83f08a1 0xfcc33e86a108b2) (w 0x16c2e0445987f2 0x1b4c0fa45638b42 0x943be41f58cde 0x1b561bb87048cdb)) (q (w 0x234a382c7c907b5 0x62c21481a505b2 0x13fc25242d9918e 0x75c09288d70bda) (w 0x12cc16b87470376 0x5640a984950aa2 0x7ec26a84e70346 0x228c1fd8582824b))))))) (q (q (q (q (q (q (w 0xc1c0b182128377 0x2ac24943078462 0x124c06d852e8927 0x47c02c88d68927) (w 0x135227fc0db0246 0xb8c34a45838252 0x151447847158a82 0x70435384a71056)) (q (w 0x170c09680ef0bae 0x54c02a805b00ae 0x8cc389819f02b2 0x18b435086510be6) (w 0x12cc273818b0156 0x4a424a85510b06 0x3e409685c280af 0x33c12d45d781de))) (q (q (w 0x1a1c09485c300b6 0xa0c0d047478b46 0x1944141c4d509ce 0x4a4055862d0d42) (w 0x19b430087048efb 0x4bc4138537041e 0x1df402a82570f9e 0x83e32287470d46)) (q (w 0x3bc09587271001 0x10540a8841084af 0x11440d082150d56 0x1ad445384e30fea) (w 0x168c09486a309ee 0x34433b47058cca 0x4ac02a82570e0a 0x12bc10780ef0bae)))) (q (q (q (w 0x135424a851f09ce 0x1d1c34381290cde 0x200c30986450e2a 0x11fc0be84da841f) (w 0x1ce41aa81c908d6 0x1a5409485f10ade 0x83c38a86870d72 0x22439241c9819e)) (q (w 0x10c3f38614841f 0x1dc04986fd008e 0x1f443bd810505fa 0xa6c25883990392) (w 0x1de0948541019e 0xafc45f81b50d69 0x1cfa03bc29b00ee 0xb1418e82850482))) (q (q (w 0xafc19583c50856 0x1eec35a409380da 0x2fc09088d70126 0x1324263851f0e16) (w 0x170c03680cf0cde 0x19442f9854100ee 0x2ac31681290d42 0x15a03bc6130c8a)) (q (w 0x168c24286b105c6 0x1ac202bc6a306e2 0x168c41b8093890a 0x15c1d283770d72) (w 0x191435188fb0d6a 0x72430980770d2a 0x2dc3db85c280af 0x1de09483d90afe))))) (q (q (q (q (w 0x1dc1aa87b109b5 0x5ac1ca82150cee 0x1c5424283e900f2 0x19940e480ab0c5a) (w 0x1e8435a407780ae 0x1ae403b82b905ba 0x4a43588495095e 0x15c33284850e2a)) (q (w 0x69435540778392 0x160c0c584e700ee 0x184c38a84850d62 0x72432280ab0c5a) (w 0x56c242888680ef 0x18b430981290d56 0x14da03cc1c90156 0x33e37487d10eda))) (q (q (w 0x19442f9818b0249 0x170c02d80930d42 0x2ac3168613019e 0x1dc2d181c90c8a) (w 0x15c33280790806 0xe3202bc7150d72 0x14cc07986d1013a 0x9743d940778cde)) (q (w 0x24e08186a480f3 0x136a04ec24b07bd 0xa8202bc0570352 0x1d52067c2f90176) (w 0x8a2026c2b7009a 0x16cc2ae4125841a 0x1743eb85768253 0xe6c1ce873e8393)))) (q (q (q (w 0x70c0e082d8841b 0x125439784e70aa2 0x120c02b41c189aa 0x163402e861a8453) (w 0x8de00182368497 0x17e212bc455090d 0x20ba150c68d0932 0x6cc15042d98e3a)) (q (w 0xf7c3f687be8543 0xb8e1bc847d0f86 0x13a415082f98e1a 0x1743fa42a185f2) (w 0xdde08686a480bb 0xdc21cec2c30ad5 0xda446d86d501be 0xa84036849686e3))) (q (q (w 0x18cc398864288ff 0x1412241c6470c82 0x4e425d44878542 0x33a09ec13b027a) (w 0x214415240cf81e6 0x9ec44b8614892f 0x70c0cd880e8933 0x7ee15081fb10fe)) (q (w 0x12be268805f1165 0x11f225dc36d01d1 0xc2c02b429d853a 0x11a623480568617) (w 0xfa2240c48100ad 0x119c02b43e988aa 0xf5e15083d688cf 0x15a182c30500ad)))))) (q (q (q (q (q (w 0x115418843098612 0xc5622a83148623 0x113a186c30d00ad 0xa84225444f8542) (w 0x123e150848e8897 0xf52226c2a10899 0xa841e843d58542 0x1236150848c87a3)) (q (w 0x1142239c47300ad 0xa8426444518542 0x136e15085928993 0x15fa274c2a10a05) (w 0x115443a45038542 0xfb61f680568a0b 0x12d229bc2a10b11 0xa8426a44b58542))) (q (q (w 0x1506150857c89ab 0x19ba2b5c2a10be1 0xa8424a457d8542 0x15fe15086d0892b) (w 0xd8a2c1c4551125 0xa8436943638542 0x164e22a885c8b13 0x13622d1c2a10db1)) (q (w 0xa843b444d98542 0x12c615084b08b67 0x15d22e1c4551159 0xa8438445758542) (w 0x17c6150872e8baf 0x8ca211c2a10845 0xa8427542338542 0xf1e15083c689d7)))) (q (q (q (w 0xf321c5c2a10715 0xa8427043cd8542 0xf0e15083c289c3 0x2ba2f9c2a10ca9) (w 0x115400240af8542 0x5e622a8178800b 0x8b206fc0df00ad 0xa842a1422d8542)) (q (w 0x6e615081b88a87 0x1fea309c2a10fbd 0xa8434f462d8542 0x11d622a84748c8b) (w 0x21621ddc2a10775 0xa8414846518542 0x1956150885a8523 0xf620fec2a103f9))) (q (q (w 0xa8419b43d98542 0x88622a8220866f 0x1242117c2a1045d 0x115418944918542) (w 0xebe22a83ae8627 0xf022cac2a10b29 0xa843fc43c18542 0x96e150825a8ccb)) (q (w 0x192276c2a109d9 0xa843a940658542 0xbd615082f48cdf 0x7c20fbc2a103ed) (w 0x115422c41f18542 0xd861b0805688b3 0x7d2141c2a10505 0x1da0fac2a108aa))))) (q (q (q (q (w 0xa8409440778542 0x70615081c08253 0x15a150c4550e85 0x21c392405786e2) (w 0x2040c9816e810f 0xf943b040818006 0x168c31f4193892a 0x1b5c22743718c82)) (q (w 0x1d9a22ac5c10b6e 0x1ca430b467780aa 0x18ca343c6410c7e 0x1a5632186390656) (w 0x150234fc1c30cc9 0x205a350c0d90a4e 0x226c072403b8076 0x1882351c7ff02f6))) (q (q (w 0x1a8c2d681330d86 0x1a8e448858d0c0a 0xbac355c25501d9 0xa5431283291122) (w 0x1aac17446b18d46 0xca444886b109ee 0xba635182950c4a 0x39c3bd80831135)) (q (w 0x4cc12a82970b5a 0x222c14a862105da 0x1f142c686250652 0x1a8c448862505d2) (w 0x17a439e873281cf 0x16b43a082958dd2 0x39c1d886210266 0x22442c686250d46)))) (q (q (q (w 0x18a42e183ec852f 0x124441b87d50c4e 0x5f40bd862b01da 0x15430286170366) (w 0x209c2fd87010dfa 0x1cdc00180930206 0x186c09985ad0c5e 0x39c1d88621052e)) (q (w 0x22442c686250d46 0x4bc00e80e481db 0x1d04076889b0e66 0xec431081330b5a) (w 0x163431286a301ce 0x4ac087801d9122 0x209431340e79136 0x18140d9862b0922))) (q (q (w 0x17c095870101c6 0x39c04981030bf6 0x74448858d0e6e 0x4441ed405f8c36) (w 0x1884071c01d06f2 0x163402f85ad0266 0xa542d6405f9122 0x17c07186210266)) (q (w 0x22442c6801d0166 0x17e02a84c8803b 0xb8a071c2d709a9 0x180436140e78c4a) (w 0x12fc28d81c881db 0x3b60bb80ec8223 0x12c206fc3a901bd 0x3bc2f94177873e)))))))))) (q (q (q (q (q (w 0xa56389868e82f7 0x3a214bc05b09d5 0x110c24742e38662 0x1c64099800e85d3) (w 0xbb643c85aa801f 0x21820fdc1fb03f9 0x52c22d433181ae 0x17c40c183b18446)) (q (w 0x564253854503da 0x77c07a80f102b6 0x13c40e181fb09d2 0x15042b084d50966) (w 0xfb408b85f287db 0x170c44881b6822f 0x22f421c81930c4e 0x11242fd84850c52))) (q (q (w 0x41c39943ed8c5e 0x122c1a28499072e 0x202424283e9105e 0xeb413882cf10ce) (w 0x41e312820b0422 0x12b412e88bd0845 0x121431486270c12 0x18aa083c199020e)) (q (w 0x1622167c3e9105e 0x121416781070572 0x18841aa801d0c56 0x1b9a083c19906f2) (w 0xfb430f434585ee 0xd5400e862f0ade 0x1daa1d6c3790c42 0x15bc30f8485059e)))) (q (q (q (w 0xd5431783790c42 0x189a1f6c3ad003a 0x152431482cf0432 0x15ac2a785410ac2) (w 0x148c466854d07da 0x41c30d82bd0412 0x15bc30f85fb075a 0x136c1d086230b12)) (q (w 0xde4310801d06aa 0x186430682810c5e 0x9dc22282988433 0xb042c680510432) (w 0xeb431581070c36 0x162430f83990572 0x741aa856f09b6 0x17ec30683790c42))) (q (q (w 0x137a028c4930c5e 0x1632083c41508e2 0xcac160862b035e 0x6be1aa801d0b12) (w 0x48428680c10bd9 0x1541d082c90682 0xacc317858d042a 0x186c13886c7055e)) (q (w 0x18642e58623035e 0x185c2d680510502 0x150429384db0c1a 0x162415c857d098e) (w 0xd5439b801d03e6 0x205a0d7c3790c42 0x6405d873f10fa 0x96c1cd80f9047e))))) (q (q (q (q (w 0x6bc30f82d30d42 0x15ac2c485270e92 0xd540f984db0a82 0x7430c85cb0c46) (w 0x183414083790c42 0xdb430b85ad0e6e 0x226c2f481308033 0x1624049879b0c16)) (q (w 0xde4310801d06aa 0x14400c87370332 0x1462b085408033 0x1742018c03101c9) (w 0x64a072c10b021a 0x9d4433410d8872 0xac2092c581024a 0x14c203ac07505a2))) (q (q (w 0x1b72098c72b01f2 0x18e20d7c5810752 0x1d2098c67b0262 0x213c2be40758b02) (w 0x1674394859e8433 0xc9c00f42758b1a 0xb401281630622 0x160405580ad01c2)) (q (w 0x7c1848572803f 0x94016866d02c6 0x160405580ad01c2 0xc9437a847a803f) (w 0x7e056801f061e 0x1cfa016c1330b2d 0x176c33e863709fe 0x227c1cf83a30c96)))) (q (q (q (w 0x162418e852d098e 0x58e258857d0afe 0x9de1ea83890c71 0x4c431c83830ab1) (w 0x156432342998c42 0xa641cf862f113e 0xae427c853904ee 0x79404784c1097e)) (q (w 0xeea047c2ef0332 0x1c6438b85d1073e 0x104047803702fe 0x17c15b408f8536) (w 0x10404785dd04fa 0xae40bb405f8536 0x1714285827d055e 0x10402f85b70b6a))) (q (q (w 0x1143fe405f8536 0x142a047c27d056e 0x17c047817f801e 0x2b405580b701a6) (w 0x12042828323064e 0x17e00f83470696 0x1c5c1cf83890ba1 0x34c28587190bba)) (q (w 0x7c05682ef016e 0x70c3b78252811f 0x1c5c1cf85d101f2 0x34c28587190bba) (w 0x1204047801d05de 0x212c05680ab003e 0x121400f834b00be 0xbf)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,981902925864427635),(3,15302197383),(5,15302197387),(6,15302197395),(7,67705232996282978609143839),(12,119309226369078),(14,12214255649),(15,963886332626845847),(20,118761685377159),(22,8043428987816059871263),(23,579425459663898571157869510815),(24,92918800089223),(26,128102769434758),(27,11677450286),(29,104576326557677773400432651),(32,639039),(38,8634058125027579355278),(39,990876590350147723),(40,3039294),(41,8117486211428514922634),(43,1026944424528191602),(46,100949475365900790123454481),(47,8670978636972389810327),(50,3800385095994014294027),(58,7822351843439678726283),(59,3357640721874572009491),(60,12766061198457352970266),(64,8671005642625087955083),(67,118209245339783),(69,932341339932188702),(73,11745353867),(75,82473305383055),(78,8412728729037709107342),(79,282270278373146871828672757766),(81,916177787583101432530488442964),(85,183),(87,409860003831472150),(90,1745046),(99,14462634693044599930886),(103,7018560560291902968517783527350291),(106,111829918476942290041921591),(108,12618090910408166268950),(109,516155),(111,1013431426623324274),(113,2351166),(114,986375739971518522),(115,15100985398),(118,15302664399),(127,222849156487367540645478612998),(131,7464503669212858663645988034043958),(134,37783175123059703584112682),(136,8377170021387825808525540441972753),(137,125359426822351),(139,2332640531245654936501490827927583),(143,10551816850933027127318),(144,10551816850933027127310),(145,10551816850933027094542),(146,8892299034010014236811),(147,72543814313632103021019278),(148,3948013103325702045758),(152,554663027599163558450585395222),(155,80273610948643),(158,247723820377620494),(160,981897979068268571),(161,788210208669253766),(162,1974330),(163,114856808354507320143347802),(165,1819518574713471015),(166,92918531571846),(167,194621209362531),(176,10847144907794660253702),(177,4421921849646781270939482921885718),(178,14020606488586513776718),(179,1080987069696835665),(180,1040455772629491847),(181,8523413684433464967302),(182,7674777888649368551563),(183,8486322025257252274310),(185,13355924648406880313355),(187,4612122917624391122976),(188,8043748803866770071667),(189,85219869155383),(191,67705675727151245697269793),(194,2170465435547780508135207559380998),(198,644057631560024080),(200,163425616307353245215308726278),(201,4243237584543737692202),(202,70730646769481062965952646),(210,1360143716006092842),(215,15101288655),(220,539804122121077502101504122902),(221,132506655162536),(224,20771479611363641123636919323794358303),(227,14497226953),(228,55501070128021961757398629006233034769),(229,12215279762),(230,12987016787981905428497),(232,112443752373284640605765714),(234,1433742),(236,11437499272096421175334),(240,12987070831177367224352),(241,1855545175393804320),(242,86446239531406310368337942),(243,968374535870103697),(246,172627285393450),(247,172627285393434),(248,4612208486565657526298),(249,14362787926),(250,4543799557756877097644406184607766),(251,156547669297411121435583051938136097832974),(252,1376395),(253,34758794277445106609111062),(254,247715023680618510),(255,86446239810629487265308694),(256,12027664488512367419398),(260,14794739153262386675778),(262,117269494288334069109948482),(263,118211392823431),(268,391858252256100374),(272,119860928594035),(273,194620672491619),(274,1085494518957662415),(275,14462706768234112671750),(276,1794162),(278,463901001343385614),(279,522480784197009458),(281,34088014921766),(283,8523413693231168536715),(284,8486470663288824971398),(291,8523368657784785199302),(292,1589839395522699344),(293,7600878292668978028559),(294,8597218685024632193230),(297,12765561280206010277919),(299,15705260147),(300,756687210703618182),(301,3357586677029776121870),(303,2028466290842674116885172300431366),(306,127007620407462),(309,12175256455500821782538),(310,262473514573395310948597170186),(311,12175328519691929477130),(313,1058459725644046478),(314,7261682063565633461007351812579344),(321,247607957420761704118930849806),(326,2028471242300489109506482273075206),(328,481939041164967978),(329,1085496168627699915),(330,747785305227620810179142410287),(331,463901001343295505),(334,1612407420767223846),(336,1040451923734741107),(337,1504246261309063238),(338,1504246261309063182),(339,1504246261309030414),(340,1504245711217672206),(341,5387070839946763231283),(342,1040455773166624934),(354,12322785372643577421855),(360,1026937277300465809),(362,8892389114799124504781),(363,3547423),(364,132506654785710),(367,3689605548510925881378),(368,1026944424327389329),(369,121510532128918),(370,123709555286161),(371,129203220398110),(372,1711436584052170797),(374,10603577374),(376,12618090910408166268998),(378,594280737404732086851956359200),(380,225),(382,14698143879),(383,12470404365078758055954),(384,12470512453668838203410),(386,118211795902578),(387,69823399137573463825432678),(389,120410953375858),(390,118211661160562),(392,963886882650996851),(393,1103501769634365555),(394,981902380672106611),(396,2332724718724998253256490438705158),(400,8117553800061904306330),(404,125359158403281),(405,4169401058206027333664),(407,126458401448087),(408,8265109706363072757856),(411,309514329630169992153807454239),(413,1612398074918617126),(414,12618036865563303231567),(415,1540279456911474710),(416,1540279456911376406),(417,1540278906820018198),(418,6937391256114866212516770131591240),(420,756691608481161231),(429,30226429398166602210934850),(432,118211795402866),(433,34760417753075723381891134),(434,1026944424662982860),(437,125358889951436),(439,1414189110826254383),(440,70730646467682157329858598),(441,16107503728),(443,120408268595339),(445,15302598860),(447,32040297801453765893636102),(451,1558296054712647754),(453,3579078220201102409754),(454,1558295504352788506),(457,8523422700980246069390),(458,69823804979453883109982342),(462,34155954825249060334985233),(466,1026944424931451080),(467,15571026037),(469,120410818691212),(471,7505085835300621971024521898885170),(472,67133519155187911042231414372339908647),(473,3394610782212584718367),(474,106390084321065885076029457),(475,100949106403997718168330257),(476,4169401060405654708286),(478,10551929453568162258958),(479,12765628834750780792858),(480,37782879903088132489469969),(481,34760565381070958293868591),(482,12322934001327489499150),(483,355810211233259542),(486,3959767066),(488,1585320401323098192),(489,6774919088359793276237139554197518),(491,1585320401054597152),(492,396364600662540310),(496,8633792379110902775914),(499,194621209395299),(500,15705333875),(501,8412692696942356586638),(503,15705358563),(504,10551929453568162258970),(509,1859752),(510,8855491084563197567006),(511,1058460275534192779),(512,12323069112615382417487),(516,14429708427),(517,13208332681419566997542),(518,8855491120847081283680),(525,1621353597059530792),(526,104576326557677776622018591),(528,247605539200129040543652315146),(530,1187952),(531,1711436585461702748),(532,1360145915297783822),(533,12987016787981905813536),(547,13356005721448725102666),(549,1657386792527921232),(550,202317723697256),(551,202317723697232),(552,202317723664464),(553,15436226662),(554,111230030850594452271890462),(556,1666451723256750181),(558,35063091916325800731099158),(560,15435874320),(561,8855364983771751915550),(562,747783488887362787500303441958),(563,15235440754),(564,1099002567986659442),(568,111225787599529900205940815),(569,16443416690),(570,16443400307),(572,14630469648),(575,2914864812663677116442),(576,1925234),(577,8855491110949597200442),(579,62129386946622),(582,208915598835804),(583,208915598770268),(584,34155954825249060804501518),(585,63),(586,3473470),(587,454633859402235799525011484646539853447182),(588,8412701701392563765387),(589,104576031409769848825667615),(590,14351864145614343323654),(591,8486466158039661658246),(592,14499438098204019736582),(593,14647012050793696149510),(594,14315123789751604543522),(595,14942159955973048975366),(596,15089733908562725388294),(597,12322888959833724805134),(599,69520835506133846053937167),(600,436899746759032864),(601,3547451),(602,3383358),(605,14429634708),(606,108202661326189092844003375),(607,3383583),(610,32342123337929554871451679),(611,3514655),(612,279240771163570190),(614,3318049),(615,14647165183078376472610),(616,8486322008206566809616),(617,14362001441),(618,3539006),(620,522480785270915134),(621,436899747295903776),(622,37783101309046964621795342),(623,1049438776252481590),(624,2914864804417272725521),(625,12322933991431280402446),(626,109416642166234889975349290),(627,3547439),(628,279253966913945622),(629,56628540203022),(630,67707889498577370117046302),(631,8523413693231168536719),(632,3547447),(635,16175104225),(636,3416379),(637,10670530583),(638,1080992568462647392),(639,7890565457472423925014783756255249),(640,80273610948709),(641,396364600662482975),(642,8043753311868605218931),(643,3187015),(644,14942313105852063088706),(645,711649014735487006),(646,15052993570294320398402),(647,1035908187906162790),(649,2068998919981883390543564107759622),(650,8412728729038447321295),(653,3383631),(654,3481935),(655,3514703),(656,3187027),(659,3449175),(660,3514711),(662,981863890114289680),(663,1433658),(665,3514715),(667,225331384312137681361747558431),(669,1666450617101074482),(670,8855473083357954695207),(671,981871586695684126),(672,3440702),(673,414381199000584218),(676,3449191),(677,3481959),(679,3416427),(680,3481963),(681,1080944184179867760),(683,1080987070167130256),(684,1414193508872806426),(685,13577312604388663763017),(686,12322906976431257542726),(687,8486511180284925698087),(688,3449203),(689,8855148803294063091727),(692,1053922586415644778),(693,3407934),(694,15571124428),(695,4612122917624927993888),(698,563013732344234046),(699,86441110967250403264217105),(700,1080927140004159539),(701,113810125013137),(702,3506238),(703,279240771163602966),(704,229),(705,981902930294153331),(708,436897547735777312),(709,594281949282553230755086450730),(713,14497251443),(714,240186966941153587736965496846),(717,11275468816),(721,4243233078742872473638),(724,113810125045905),(729,1657386792259280913),(733,11275583518),(737,15503532147),(739,116009685147786),(740,15101288664),(742,981872140075745370),(744,80273610948666),(746,927821796849270862),(747,3959832602),(748,14429610120),(750,981864992377716826),(752,12987016787981636993041),(753,131952670801967),(754,8523382168583667310797),(758,123615100291544634567647238),(760,58827831918639),(761,63225878470682),(762,1582191371073917348503010435743750),(764,1376380),(766,1425454),(767,122407096840658888262115334),(768,125359426871496),(769,8043744286519219970071),(770,12215189558),(771,91819892392071),(775,132503365402640),(776,932356186829086859),(777,12986944727088460570656),(778,990912328639266955),(782,648550235332927503),(790,4243165518152533000218),(794,55009703870691875865673760),(798,981897974974750798),(802,11142887389289425264654),(804,981884777949028379),(808,3800425643785434152982),(810,3383355),(814,13825802318),(818,481917599077490714),(820,1753174),(821,1540347076943732758),(822,114363102060679),(823,58827831894042),(824,111829881506892948957519927),(826,93694961032858202682998803),(827,113812741693455),(828,1053962166686457949),(831,14631108698),(835,886435798775101724901966823471),(838,15033761888),(842,72543814246012678272663584),(844,15436415078),(846,15704850538),(847,4243233054552609906714),(848,4243161012903638188054),(850,96217939001483),(851,2028404386284037923462673126735878),(861,100949475365906288218857546),(862,16175005897),(863,113813011112078),(864,1360112928807968785),(866,1085494518219399373),(868,1008859099196284955),(869,1035947767907999771),(870,11437499272096421175318),(871,8296332496021207130562548075782162),(875,8855148803293056737310),(877,1612345298024603689),(878,125359426863311),(879,8412692695292820635790),(880,4612194984016132833342),(881,1080917242319331386),(882,1504253408134668358),(884,13892837511),(885,122407096840672632358789126),(886,1376314),(887,972895730300936330),(888,11437373169657520209951),(889,11142887358501488934926),(891,1900759),(892,125359426822289),(893,14429708430),(894,14429708442),(895,1666450623543795810),(897,113811198828698),(899,55011991501157942717718582),(901,3514721),(903,132506252411081),(904,3449143),(905,11142315362309506523183),(907,80273610948732),(908,1008886590141939808),(909,12617969311018801094687),(911,4612194984015730008106),(912,1035947225669755014),(913,1053938529602715687),(914,118208171458695),(915,13892837515),(917,10551947470165694996502),(918,1026944424327389391),(920,4612194984015663063102),(921,819735405792378934),(922,1187898),(924,3416445),(925,1999063),(926,113810125045899),(927,14315123807345938333762),(928,1302675),(930,120410952949907),(932,3416411),(933,968388282987126926),(934,10670530575),(935,648571676547883039),(936,16175128801),(938,8634058125027579117706),(939,12323321301549594304543),(940,1053968764360220730),(941,113810125045806),(942,8633787858466026315806),(943,15975664081036233654286),(945,927828394320977935),(946,8486484158686758821927),(949,8634112154473641828406),(952,927828388549615631),(953,10671497351),(954,3416435),(955,91277847263391892178780174),(956,1630414672786972770),(957,14698143886),(959,1932087675817869326),(960,13577312604388730871887),(961,13577515269120942800926),(963,125356070994062),(964,13208332681418425950255),(966,113810125013127),(968,13208386729564038815782),(969,1666466560019808306),(970,1950092726666346510),(971,1058442130840871051),(972,13651108582383788974135),(973,11745353863),(975,1053938531213467790),(976,1657393389933256784),(977,262466865186225991416331493382),(978,936862535503962271),(980,7637740263871517638790),(981,16175071328),(982,896312544523829383),(983,1769577),(984,1769641),(985,12765709902292852490266),(986,123314123386405015691821122),(987,14698143894),(988,932356186829086879),(990,8523368657784717566090),(992,87421510361227),(993,15101264077),(995,125359426830543),(997,1612422813930242086),(998,113811198828691),(1000,14698143891),(1001,15101296841),(1004,6715398548333900587023),(1005,100949475365906288218857486),(1008,1035941172315086919),(1009,4612122917624525439038),(1012,125359426838732),(1013,1040449725517127830),(1015,1761385),(1016,62871780391747587306209334),(1017,262466865186225991416331452422),(1019,119861331779735),(1026,118761685926023),(1027,911196413097220814963944988702),(1030,127008760971369),(1032,8560329705972183711912),(1033,8486475169637500305608),(1034,8486466158589753508040),(1035,12765664862997775466522),(1036,1999073),(1037,14497259731),(1038,123709823770769),(1039,7637771781922016583734),(1040,958553),(1042,15503917225),(1045,1414190210337841178),(1046,11342626964),(1047,1085494518957392046),(1048,93695994050526330417889302),(1049,1040450275608510671),(1050,117570471080877648846643206),(1052,86440483710397902728937489),(1053,103367400792108542871592982),(1054,12507189738243388162054),(1056,15302254734),(1057,8043428996612623147089),(1058,14429708435),(1060,1896078671618916402),(1062,1950117466483318798),(1065,1294399),(1066,118208171483271),(1067,13355929156955920621615),(1071,16175128792),(1074,203417369329699),(1075,8892357580805170086086),(1077,972895727415115923),(1078,1666456664415027250),(1079,128107601535126),(1080,118761684885575),(1081,1080983764852793371),(1084,11745345566),(1088,222108463186019),(1089,1630361895557636173),(1090,16174530590),(1092,125359426699409),(1093,16174727222),(1094,8855364996965891448886),(1095,1008926173902381086),(1098,118761684885527),(1099,125359158419656),(1100,1026944424528707788),(1102,8671005660219421343883),(1103,119855089180699),(1105,15302197415),(1108,1712329),(1109,86869069873182),(1113,8486430115490425069607),(1118,1053942371987087403),(1120,128651182333995),(1128,123315045737123898500644930),(1130,10671497355),(1135,15302664337),(1136,1040450275608486038),(1138,8486515704233438339277),(1140,117570471175457090184601610),(1149,132506453811419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2255201,get4 s2255201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2255201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c1f282ab08bd 0xbbc01285690e66 0x15042b082b7015a 0xa6c02085c7055a) (w 0x17c18583e90156 0x121a047c01f0696 0x16dc2e086d70f5e 0x10541d384d884ef)) (q (w 0xa5c2cf827507ca 0x48a13ac5410a92 0x168434985630266 0x4cc02d84c884fb) (w 0x132214cc59d0d1e 0xa6413a801d0fb2 0x184401b839504ee 0x219c047800300ea))) (q (q (w 0xbbc05b829b0082 0xc0c1a583470156 0x17c00f830b07d2 0x142a03ac38f0b02) (w 0x23e00f80ad01a6 0x14fc1c3825d056d 0x16d42db834b05de 0x10403a857d0a66)) (q (w 0xda13ac01f0536 0x10402a808509d6 0x16f404782750536 0xc1a047c0ab0b5a) (w 0x100c2e387bd04ca 0x9961a58347048e 0xc1420181c7060d 0x22c2338394838f)))) (q (q (q (w 0xc141328003038e 0xd1c12380ab015a 0x22e00f808f0696 0x12c112804f0aad) (w 0x1bbc01583950c22 0xfa41938323055a 0x23c123808b0a0a 0x7c1a583470156)) (q (w 0x11ea045c07500be 0x1d41a380ad0626 0x70c424408f803e 0x143c2e883e50a82) (w 0x89639981c78ad2 0xad2123c8c10d81 0xa6c02084c900aa 0x1340b74275816e))) (q (q (w 0x131c02a81e5006e 0xa6c020857d0992 0x58c098404d8006 0x1844183825d047a) (w 0xbbc14d8041010a 0xae4168804d0806 0x792026c581060a 0xb44026803701c6)) (q (w 0x2dc14d804104ea 0xc14045805f00ea 0x2ac00f834b011e 0x7042d2404d8b02) (w 0x163c2c885870b3e 0x1a4426e863881c7 0x38c099805b048e 0x139c2be84c704fa))))) (q (q (q (q (w 0x214420413189aa 0x4c401b40858b02 0x10415c82d1010a 0x22c02f80b70536) (w 0xd2c0478305024a 0x2ac026801d003e 0x2140b6404d8b02 0x13600f834b009a)) (q (w 0x1d52007c0d3001d 0xa6c02084c900aa 0xd2c05680b7001e 0x134045805f00ea) (w 0xd2c13a400f803e 0xc1400782d10116 0x22e2c0801f011e 0x3c168834b0569))) (q (q (w 0x160400f808f060a 0x8b40c585d0824b 0x15401285690a1e 0xa6c0208037024a) (w 0x134132805f015a 0x7400f808f060a 0x1d52045c0ab0116 0x134007808b00fe)) (q (w 0x7c1a5805f00ea 0x3c089801e801f 0xc44114400f8b02 0xc3a026c30f003f) (w 0x120202fc21104e2 0x3440568279062a 0x12c39e4075801e 0x3c068805f04fe)))) (q (q (q (w 0x1742025c075015a 0xdc09680550852 0x139c14d80410f52 0x9ec1c8856909aa) (w 0x10406680750096 0x12e00780ad0536 0x2ac15b802502d5 0x17c10a821880bf)) (q (w 0xbbc05b829b0082 0x1c0c05581f307d2 0x8a4242804b001e 0xd2c3dc839480bf) (w 0x2ac007805f01ba 0x121411483e90096 0xd2c1a181f280bf 0x1d617780b7042a))) (q (q (w 0xadc01280830449 0x17c2be852900ea 0x2b4177829b0082 0x8a402580ab001e) (w 0x4140074025890a 0x206c1874025804a 0x3c01287f701a2 0x1d3c31c400f815a)) (q (w 0x740ad81df0386 0x15f4263829903ca 0x20c2012c5410e22 0x16f42d685af02b6) (w 0x962a08711004a 0x10624083ef08d1 0xdb42c087b10015 0x2e055800301c2)))))) (q (q (q (q (q (w 0xdc3b181fd0de5 0x12e42984d509ce 0x1e5202fc5810df1 0x1d611984d5095e) (w 0xdaa045c5810425 0x1604396408f8b02 0x3762c08364815b 0x1fa2092c5810dbd)) (q (w 0x160400641318b02 0x1e2c08006801b 0x225a0b1c5810651 0x16041bd42118b02) (w 0x8962c083928427 0xb82123c58107d5 0x160428a42658b02 0x9d62c088de84e3))) (q (q (w 0x180213bc5810749 0x16043c342798b02 0x9fe2c084f684fb 0xb4214cc5811131) (w 0x160444442ab8b02 0xac62c088a2855b 0xb52164c5810ad9 0x160404e42cf8b02)) (q (w 0x6ee2c081ba813b 0x23ea168c5810db9 0x160402b42d38b02 0xb562c0849880af) (w 0x3b2170c5810f8d 0x160408940ed8b02 0xc1612e87a48227 0xc02183c1a90d19)))) (q (q (q (w 0x86418b80a1107a 0xe4034821b0ca2 0xa9a050c4c90afe 0x2ac30c4301892e) (w 0x17f40c582908613 0x18c406d82070406 0x20cc00788e08617 0xc2e0d6830a861f)) (q (w 0x1b14188c08f061d 0x81410387988627 0xc2c240864c840b 0x14602882048617) (w 0x81631880db0616 0x18c2185c54b0929 0xdb4187431581b6 0x18c406d80508647))) (q (q (w 0x111c32940518902 0x14432684950aa2 0x81432782070406 0x492028c309062a) (w 0x36e118830f06be 0x80e03180f70241 0x81611788210d41 0xcfa0f3c84503cd)) (q (w 0x210c35b4207851a 0x14e41eb856f09b6 0x18d43104309896a 0x8c428181f2862b) (w 0x5c2894325842a 0x8641ac803901e6 0xbdc35084c90afe 0x1b6c0ed432980a2))))) (q (q (q (q (w 0x65c0c88421017e 0x115c1c282910862 0x1c442b5854f07ca 0x3cc07b85410a92) (w 0x57c3e5419780a2 0xe3441a852a83b7 0x14412f835d0552 0x4fc20585e6867f)) (q (w 0xc2c20343438272 0x124c26a430b8926 0x80c474820c868f 0x162426d84c7057a) (w 0xd2e24980510afa 0xf2410682410251 0x89a120c0510926 0xa9415484a1057a))) (q (q (w 0x15f4264851f017e 0x129a113c49300a2 0x1bc40ef814b02be 0xaa624980510186) (w 0x18ac0e185f10c85 0x1abc11480370156 0xde2498643090a 0xdc1aec1a90019)) (q (w 0x15f428f8300806f 0xbbc43643018926 0x6c0d1435f872a 0x143413684a9085e) (w 0x9b60288493050e 0x11cc13280ad05d5 0x20641ef87c31152 0x124c0d0426586f2)))) (q (q (q (w 0x67e249819e8343 0x68a0cec4930339 0x124c08f41a38926 0x48e2498122823f) (w 0x772090c4930241 0x124c0ef41dd8926 0xd9624984c883bf 0x136a0c2c0510309)) (q (w 0x124c3f1436b8926 0xdee249856e86f3 0x14da1c1c49309d1 0x124c25a43898926) (w 0xe3e24983b8871b 0x15aa1c8c4930a81 0x124c2be43938926 0xe9624984948743))) (q (q (w 0x21d6c0510945 0x144253400180a2 0xeee02884a88773 0x1422104c0510411) (w 0x14439f43c980a2 0xfae028850c87ab 0x12821f6c0510939 0x14436743ef80a2)) (q (w 0x1086249857e8817 0x17fa1b1c49306c5 0x1442f6442380a2 0x10c62498588885f) (w 0x1b820c8c0510321 0x124c2d144438926 0x112624984d8888b 0x15d222bc4930961))))))) (q (q (q (q (q (q (w 0x14446844678926 0x122e02886a6890f 0x3fa119c4930465 0x124c1c540ff80a2) (w 0x27e028809e8717 0x1baa24ac49309c1 0x124c195449780a2 0x126624985428657)) (q (w 0x18b20dcc4930371 0x124c2bb449d8926 0x128e24986508943 0x1ed21adc05106b5) (w 0x124c14844a780a2 0xf6624983d88523 0x17d219bc493066d 0x124c23244a980a2))) (q (q (w 0x8be249822e88cb 0x1652248c4930921 0x124c33a44ad8926 0x96e249825a895f) (w 0x7da17ac49305e9 0x20e20fbc49300a2 0x124c14144b18926 0x124c0fa428380a2)) (q (w 0x12d602884fe83eb 0x70203bc49300ed 0x1cc20e0c0510926 0x124c24144c98926) (w 0x11fe249847e8907 0x4a2106c0510419 0x124c0e441298926 0x33e24980ce8393)))) (q (q (q (w 0x1d2012c4930049 0x124c08840758926 0x436249810c8223 0x162a0e3c493038d) (w 0x124c10c44d58926 0x136624986948433 0x64a0bbc49302ed 0x124c3bb41938926)) (q (w 0xdc6249837089b7 0x45e0288493022d 0x282071c49301c5 0x80a028c0510926) (w 0x124c10240a18926 0x81624983088407 0x1a82184c4930629 0x124c19443158926))) (q (q (w 0x65e24981968653 0x2a249c0ab0c09 0x2ac0e5400b8012 0x138633687f089bb) (w 0x127e13d8003093d 0x155c093804d072d 0xb4613b82d0824f 0xaca0b1c1630641)) (q (w 0x49e13d8009024e 0x18ac31081cd0b19 0x168407185848643 0x16fc36b878281c7) (w 0xb42274c1330b82 0x164a168c27b0d7e 0xc0e1148303048e 0x13424f816310bd))))) (q (q (q (q (w 0xacc0048303024e 0x1afc16a82d104f6 0xc9c027404d84f6 0x9ec10882b30556) (w 0x9ec35f82d5009a 0x2ac07080ea809b 0x241278721009f 0x13404180030476)) (q (w 0x24001804e824f 0x5b2027c04d0106 0x7c16a416384aa 0x84c027401f8012) (w 0xeac00f820b02c6 0x1340418043010a 0x944075404f824e 0x7c11582af02c6))) (q (q (w 0xc070804f0756 0x214055827b0012 0x2602680830086 0xe5400fc48507d1) (w 0xe04280ab0006 0x12141a384e70c89 0x15404285fd0006 0x2ac0048229009a)) (q (w 0x167c34f858e8007 0x131c09084b10fb2 0xa004c5fd0742 0xa7c1a040038212) (w 0xa61b680288087 0xce420586e5094d 0xf242a6404d817a 0x113c0ba843b0836)))) (q (q (q (w 0x1ec42fc404f88a2 0xf6c13883de810b 0x426133817281c3 0x49e0f6803d03dd) (w 0x12920b1c82b091d 0x181c3d4416d87da 0x5d60d981ba82e7 0x12720ddc1a90b35)) (q (w 0x46c08c80d90796 0x46e1ab825e81b3 0xbdc067838906b2 0x14a4263821b06c6) (w 0xe82067c3a10a66 0x18aa105c21b0efe 0xa1422b42118af2 0xe8428f82bb054a))) (q (q (w 0x31e1f780c68427 0x215438b839f0bb9 0x8ae422852d11aa 0x17f211dc7110721) (w 0x6c42dd424f8356 0x95627881de84a3 0x97e05581170039 0x1c9c198878d0e31)) (q (w 0xfe42524271908a 0x60c0c4845b07da 0x122a13dc13b0386 0x7bc1e681830312) (w 0xd1a0c4c3470966 0x9562af81ef84aa 0x37e13c858301bd 0xf6c1d483df0226)))))) (q (q (q (q (q (w 0x1dc40fe411386d2 0x2c0a641fb83f6 0xdb407542a581a6 0xce01985d9054a) (w 0x6ac34e818b0bf9 0x14d425985590902 0x1bb407c82530766 0x7408b82288577)) (q (w 0x7e409b86ed0156 0x7c208bc007001a 0x1204235869d0316 0x97c15d82ef08d2) (w 0x4dc33f80f9073e 0xfec003868d022e 0x340e585f90dda 0x6ac2fe85bb03f2))) (q (q (w 0x44c055801d0066 0x34c01880068067 0x32c005817e8063 0xc425d81130066) (w 0x1c0fc817e8063 0x11f4152886e81a7 0x8c01a411786da 0x34a011c0eb06a2)) (q (w 0xcc01880b3022e 0x13a407140318226 0x18e442683468067 0x20b400640358d22) (w 0x12042b440a5814a 0xe7c1d08533077e 0x53438c82290cfe 0x11405285d50e2e)))) (q (q (q (w 0x15c42a86fd01de 0x15e06886fb00fa 0x1bea03ec55f08c9 0x43c12c40298052) (w 0x114052814d0167 0x34402b86fd0df6 0x532014c0310052 0x1bf437d80450e82)) (q (w 0x2cc0878096808b 0x1bf406886fb008a 0x41437e40458062 0x1bec0148045000a) (w 0x37c1ed40298062 0xc614c80dd05c2 0x14040f382830e65 0x17f442a884511aa))) (q (q (w 0x4bc077805500f6 0x23542e880d10256 0xd4a022c855108a 0x1a7202bc351048e) (w 0x19ac30a407b8362 0x1edc2b480b7008e 0xe6433c877b05fa 0x6cc35782cb07a2)) (q (w 0x1c2c29484d30d3a 0x16fc3a080290742 0x11e03d859f0266 0x1a740be83a70919) (w 0x1acc02383550796 0xf82023c3930e72 0x15a203dc7730e82 0x1ba433c87d10006))))) (q (q (q (q (w 0x10c41b582c10cc2 0x25e03d859f008e 0x1a72052c1ad0bf9 0x1ebc22840b38366) (w 0xb2c04b80d186aa 0x1ec2cf80b30d5e 0x1a7203dc38d0aaa 0x2340ca40978f62)) (q (w 0x2ce2fe86e90e06 0xd6c18b82530c81 0x119c122828b0a66 0x1a6c1bd81770742) (w 0x19e403d85bf008e 0xccc35982290d06 0x126206ec73b08d6 0x15a206fc421112a))) (q (q (w 0xd3c40280cb0016 0x19040e1822f05de 0xdb439d846b01ba 0x2e03d80ab0c52) (w 0x30c02380af0c81 0x2ac314800b0ce6 0x32e341807b0b7e 0xb7c27982e90411)) (q (w 0x74c24640dd83d2 0xd5c22e40dd81ba 0xdaa071c2f308da 0x2c339804706b2) (w 0x43e1c68570820b 0x41406e817103dd 0x70c35980e3021e 0x2c33980c30c82)))) (q (q (q (w 0x2ac314807b0b7e 0x70c1c185eb0d36 0x2ac31480c30c82 0x2c339807b0b7e) (w 0x19c127859e81bb 0x129c1ea842f096a 0x11c34d85eb06b2 0x18a400586730186)) (q (w 0x41603d85bf0156 0xf5c11f80170519 0x11c08283f0821f 0x1ec2df80ab0c52) (w 0xe82082c00b0ce6 0x70c0718105098e 0x2ac31480c30c82 0x2c339807b0b7e))) (q (q (w 0x38e35980dd0746 0xa7c15c82b50cc1 0x14e41a083d7042a 0x11c26184bf0a4e) (w 0x43c1a0410580aa 0xe84294870b0e36 0x38c08283f101ea 0x2c33980c3008e)) (q (w 0x1a6c2f5807b0b7e 0xe8c05586290c82 0xf5a071c6b301ba 0x121c2538341047e) (w 0xd5404b41058746 0x19cc061801b0682 0x16fc05586290016 0x10bc2ac401b80f6)))))))) (q (q (q (q (q (q (q (w 0x14e40ef81050036 0x12fc27c87110a4e 0x38c1de84c10986 0x19040e186b301ba) (w 0x30c023869b0bd6 0x2ac314800b0ce6 0x32c114807b0b7e 0x6e1dd84a68017)) (q (w 0x13c402a872303bd 0xa7203dc34706ca 0x25e007834d042a 0x1112065c0f30841) (w 0xa4206ec015002e 0x77a01ec03d007e 0xce420540e38386 0x14a402141058176))) (q (q (w 0x10e21883a106ca 0x5c01c8289040d 0xd941b58529047e 0x19ec1d083d90842) (w 0xc542ed867d03ea 0xd14283820c802f 0x10c429482f1047e 0xe42087c3a106d6)) (q (w 0x2c34841178a4e 0x48401f820a8017 0xaf419e831900c6 0xb5c293851d0dca) (w 0xe941b584310182 0x86c25183470722 0x5841dc84d6826f 0x1ec0a8823682c3)))) (q (q (q (w 0x5fe364867a82fb 0xe2c40b87a30241 0x6561d08533098e 0x72e1fd82b109dd) (w 0x38a0f3c4a10b1d 0x3041dd40e38186 0xca41c584a70176 0x8441d740c1821e)) (q (w 0xfaa087c3930eea 0x4e40d141ef882e 0xec12d41a38276 0x188430b86490182) (w 0x1dd443283a10a66 0x5fa01dc2f70726 0xec06183f10652 0x131c3ba845910ca))) (q (q (w 0x7cc17b83a10726 0x30600680d28077 0x151a069c3190431 0x1a0a0f8c3e70776) (w 0x21c42ae41f38382 0x147c1aa81c883eb 0xd1c1d0843105ae 0xfdc3c041c98582)) (q (w 0x2fc091420787ea 0x82e0f581de8247 0x107405d82850f45 0x10ca106c013093a) (w 0x22a108c1870882 0x9cc1b082ab0e96 0x8de05b859d0117 0xe7c1bd835501bd))))) (q (q (q (q (w 0x91e0bb8646847f 0x1b8c31942598c6e 0x1a6034812284b7 0x87c03b80a107d9) (w 0x115c13184c70482 0x19041d084310252 0x173c31f863304b6 0x8fc33340778c76)) (q (w 0x18dc12d82468143 0x87e1cc83968247 0x11da09bc4a7026d 0x1bfc4094241849a) (w 0x17ac38f85f6848f 0xc209dc13b027e 0x6ac0dc40318f86 0x6ac0dc858e849b))) (q (q (w 0x5c409c816084c7 0xf6c172827682c3 0xc61b3803084e7 0x5042fe84a104c5) (w 0x19a406183f103fe 0x4541d084c70062 0x8a4018c0ab01ce 0xc41b385c883ff)) (q (w 0x1d8c1ba82ac84c7 0x38a13bc1150b92 0xe4438881c302fa 0x5f61f486690186) (w 0x1284144c1ab0b1d 0x17f4242817d0c66 0x19a406183bd04ee 0xc41d084c704c6)))) (q (q (q (w 0xc605580e703fe 0x1bb20bec72b08f1 0x5f20ffc36d104a 0xe8426381b9012a) (w 0xbbc24d867e84c7 0xe842998825069e 0xe7c1294277816e 0xbbc32b86590cce)) (q (w 0x2c1b6834f04ee 0x14cc13180b70902 0x7fe01881ff0742 0x1a406586130035) (w 0x18ec2e786370086 0x50401c8539098e 0xe341d0826302fe 0x19a406183650842))) (q (q (w 0x6e018811503fe 0x10e2fe81ab0b19 0x18a431784c50782 0x185c30d861f0902) (w 0xcdc31741ff8156 0x188213bc66904a7 0xc400d80ab03fe 0xd3c177853a8037)) (q (w 0xe442b081ff86da 0xa660e1828b816e 0x98c061828b0cd1 0x17f2131c01b0386) (w 0xa2e1e384a10512 0x88214ec3a1098e 0xd541a780e9014e 0x2dc061834b0cd2)))))) (q (q (q (q (q (w 0x18e431b8633053a 0xc4131863b0b9e 0xb0430740a78036 0x2ac30d888d01d3) (w 0x6441284928443 0x2ac00d80a704c7 0x89c2f8826e8037 0x84c21780f50a32)) (q (w 0x1b603681a308fe 0x29e31c81c303fd 0x17f2109c1ab0375 0x100c0e1821300da) (w 0x1a41a384e706fa 0x19a40e483a1098e 0x17f412d875680db 0xdb40d5885f06a2))) (q (q (w 0x29c0e4806d0b1e 0x2dc06180b90cd2 0xe8428f801b0062 0x77a036c3910ac2) (w 0x70c36680f102c2 0x18c2fe828902c3 0xd9421083c70942 0x131c201806900da)) (q (w 0x18e1c887110742 0x2dc06181ff0cd1 0x7b2034c6330386 0xe400a81610336) (w 0x1a41b2842103be 0x12cc03186330386 0xe441a387110ac2 0x103442b40398806)))) (q (q (q (w 0x8a2031c6390d2e 0x163201cc01b0072 0x11c42aa81ab0222 0x11f4317841509be) (w 0x100c05584850c52 0x18a4083862e80d3 0x146c2aa848508fa 0x85403485fd058a)) (q (w 0x2ac30d840306a2 0x1b941f540698442 0xd5c1ac8339020a 0xe8422b84310a3e) (w 0x6c05b80690cd2 0x642e586230c36 0x2ac01886210442 0xf1c02140318072))) (q (q (w 0xe430d8031092a 0x6e00d82290156 0x5fc018c2b90861 0x8c406d8355056a) (w 0x19dc2184039861e 0x19a2021c32506ca 0x129a034c0c30646 0x217c217868503c6)) (q (w 0x176c1aa80e3002a 0xec00b817f0c6e 0xe4334845901da 0x1a41b2842100aa) (w 0x6c14d84030156 0xe442b08711071a 0x29c01885e48073 0xc3c1aa8367011e))))) (q (q (q (q (w 0x6c05b80c30cd2 0xc601c83910ac2 0x17f401dc1c30be1 0x2c183863900d3) (w 0x29e076801a80db 0xc0b4835d0285 0xd9402a848507d2 0x36e00d80310072)) (q (w 0x36c2fe803b0dd9 0x1b40218355104a 0xc424280a70016 0x98c00d80ab0072) (w 0xe611480318156 0x2ac30f82530c2d 0x29e3a8826480db 0xe4053806d0c41))) (q (q (w 0x1b605580310cd2 0x12b440f82cb0b19 0x15418686210c56 0xd541b386490d8a) (w 0x8a418882250fd6 0x6c05b806d061e 0x187a036c0ab0062 0x185c0368229015e)) (q (w 0x1bb2018c0310156 0xd54412867f01f2 0x1084076817f0086 0x6c05586690186) (w 0x6c19180390062 0xfa40d6882e8037 0xb3c16440318156 0x30c37b86688073)))) (q (q (q (w 0x10a402380348087 0x38c09c825e806b 0x134c1c8871100db 0x2ac00d801d0052) (w 0x7401d800a81b7 0x17f400d84850156 0xd54412800c820b 0x7411a83250ba2)) (q (w 0x3aa083c0ab0036 0x8401380b5024a 0x41c209816b0056 0x41400f80030156) (w 0x36c2fe401f835e 0x9b420a844a8043 0xe1c23e81c501ee 0xd5c10c820303fa))) (q (q (w 0xf3c1e5835906aa 0x18e418a82f701b2 0x842e786370c86 0x14cc2b084e708b2) (w 0xe441a385550a52 0x74061838d0742 0x6c01484d30156 0x3b400f85fd0536)) (q (w 0x6a40d580c0803f 0x6c013c1150043 0x27200fc01f0057 0x1fe03f881d05b6) (w 0x9ea00fc0ed003d 0x15840cf84290446 0x2761a384e70722 0x27411181d308b5))))))) (q (q (q (q (q (q (w 0x54c21785470852 0x139c09e80e302b2 0x46407887110ac2 0x7ec1c883470706) (w 0x30c20181150386 0xa426980ab003a 0xa3205ac01f0036 0x85c10e871b050a)) (q (w 0xe842948503071e 0x11ac11740c1807e 0x87407f847b038a 0x3041628355066a) (w 0xe8428f83c5007e 0x1dc431c82bf03f6 0x18ec2e786330c86 0x740618115016a))) (q (q (w 0x6c01484d30156 0x842fe40c1803e 0x3cc1ab830081b3 0x1dc431c825b062a) (w 0x7ec31d85cf0c66 0x30c08a80b50182 0xa426980ab003a 0x17f2060c01f0036)) (q (w 0x1042060c0c10056 0x138c0a88415042a 0x190c2c781a10b66 0x155428f84e704ea) (w 0x1dc41c683a1068e 0x7c08a80b50c66 0x7e404840b58182 0x6a40f68181034e)))) (q (q (q (w 0x5840d581510022 0x1c4425980f501c6 0x4541c883470be6 0x17f401484d30186) (w 0x46055801d0386 0x2461ee87d305d5 0x7c00d84030021 0x2d42fe852f016a)) (q (w 0xee42a383b08023 0x7b4078842f0306 0x70c2f9836f024e 0xd1c25983910ac2) (w 0x17f400fc1590272 0xe0c38880e30042 0x134c06181150722 0x2ac00e81c30052))) (q (q (w 0x163a010c4030036 0x30609980b5836a 0x6c01086390022 0x30c00f83828043) (w 0xe4438880e30386 0x2ac00e802909a6 0x9e41ed401f814a 0x100c00f40db8e1e)) (q (w 0x36a00fc0110036 0x74061831506aa 0x8416986370156 0xa4269801f0022) (w 0x11c34840118036 0x227c09e81f2803f 0x30c08c80f910e6 0x2ac00e802909a6))))) (q (q (q (q (w 0x3e4016817e8043 0x11e0088480805b 0xd1c27381190069 0x17f400d801f0cde) (w 0x163a00fc02b008e 0x18e4015c1330e6a 0x44053801b003e 0x22f438f862e8023)) (q (w 0x6e3b586290c56 0x1b400e401f8076 0x11e055802909a6 0x2c00880ab003d) (w 0x19ba00fc5fd0452 0x17f400580ab0c92 0x176c0e0406d803e 0x29e07c8873113e))) (q (q (w 0x75c06dc18b0465 0x1b405384210cca 0x1b600f85fd0016 0x7c03680210cdd) (w 0x87a00fc00b0bfa 0x97422f842705de 0x1dac086844703d6 0x2c11480ef0c4e)) (q (w 0x15841c685710c56 0x441c9854f0722 0x5ba010c0ab0c5e 0x92a036c2b70f5a) (w 0x60412e806d0356 0x2c3b5810d088e 0x2ac3158627003e 0x15400883930a9e)))) (q (q (q (w 0x18bc01081210452 0x8605583a1098e 0xe7c1aa80df0cd1 0xc1c3178309066e) (w 0x8430f8649003e 0x8c37b40218156 0x19a4011c1ab06da 0x116c18d82fe80db)) (q (w 0x30c03640a788be 0x61c0c9406d816e 0xf9422d814b087a 0x77c00a83b902c2) (w 0x4ec03683650d9a 0xe442b087110332 0x1b60e180f101ea 0xbfc29181db0001))) (q (q (w 0x116c154846b0636 0x1adc1f2821108be 0x70c03686a90bde 0xe442b085490e22) (w 0x3e400883930a9e 0x2c11480f101ea 0x51a036c021003e 0x19f41c68571090e)) (q (w 0xd9402c817c81bf 0x156c06f842f017e 0x21cc44f85db0872 0x2c07c806d0d96) (w 0xe342aa801f060e 0x4401083a1098e 0x10ac0e6807080b3 0xeb41dd84b9090e)))))) (q (q (q (q (q (w 0x108405b802280db 0x7c02c83f10cd2 0x8601083a1098e 0x7a011c1a90d31) (w 0x1b2a00fc021004e 0x8600f8011090a 0x114202cc485003d 0x54165806d082e)) (q (w 0xa641b281df02fa 0x19542aa85390332 0xe4438883a1098e 0x3d433e85db0386) (w 0x227c439802101e2 0x1b2010c0f900b2 0xef40718359002a 0x843348603002e))) (q (q (w 0x21cc44f85db0cfa 0x3d407c819900b2 0x131c32a853901e2 0x2ac1c887110742) (w 0x5e2428648802b 0x120400f80ab002a 0x12140bf4015803e 0x5600f80150043)) (q (w 0x19a4036c23f0c5d 0x2ac2f986210c3e 0x2ec067819480e3 0x172c310861f00e2) (w 0x4c2f986270c46 0xe8421084c70242 0x7c21680110156 0x7c2408059002a)))) (q (q (q (w 0xf1c45981de802b 0x2ee08e84ea80e3 0x3e4365876503be 0xe4438885fd0156) (w 0x19a2067c1c30022 0x10841f880df8532 0xe842638059019e 0x7ac0d240e3802a)) (q (w 0xf9c3f7840681d7 0x2fc301842f0a8e 0x1d9436583910a92 0x3e42ed80ab0022) (w 0x3ae07581de81e7 0x3e4365876501e6 0x139c1c887110156 0x195a079c011068e))) (q (q (w 0x4fc0f840a18142 0x28623f80a081ef 0x8dc02b815b0675 0x18433480f70142) (w 0x2dc05c80bf00aa 0x12c4210812107e2 0x10b4071848501e6 0xe8426385fd003e)) (q (w 0x4400a83910a92 0x10b424280f280af 0x15404586688143 0x4841f88659016e) (w 0x38c050847f0842 0x15c34782970b32 0x17f400f83a1098e 0x11ea02bc011002a))))) (q (q (q (q (w 0x19a4045c34f08ea 0x2dc242861f041a 0x5c23f84210242 0x641d084c70a66) (w 0x2ac2e585fd085a 0x38e11486488143 0x2ac30f806d0c41 0x5405080e30452)) (q (w 0x9dc0558057003e 0x188405082290c3e 0x2ac00f801500ae 0x17f411d8046802b) (w 0x56c105822c80af 0x134c061811900db 0x6ac01640a18052 0x7402385fd0be6))) (q (q (w 0x541c8871100b2 0xfd40c440158156 0x12bc07b830b0db6 0x1202016c15b03ba) (w 0x6b400ac01f002a 0x8a41168680803f 0x8a40f24059823a 0x131c0c580f900b2)) (q (w 0x17f401d80110742 0x10840eb82328077 0x17f40c5803b0cca 0x6fc2f8403b836a) (w 0x136c0da87d880b3 0x31a079c5fd0156 0x146413583c7026e 0x3e407a80f1085e)))) (q (q (q (w 0x64c14385cb0c46 0x44055818b0c4e 0x31c0da8008818f 0xa4427380f302ba) (w 0x17f40c5876b068e 0x2ac008803b0c4e 0xec05580e28013 0x7c2fe866f0012)) (q (w 0x88a004c0150016 0x151c29280a709d6 0x2fc08e81a3085e 0x158407880f90386) (w 0xee1a384e70722 0x17f40ef84850ec9 0x31c061803a818f 0x10b407c83910e22))) (q (q (w 0x37a01dc1c30bfa 0x2ac01d84210186 0x1204008801f0012 0x1e4159403b8012) (w 0x15424282dd0c3e 0x12c4090861b0b1a 0x131c299801708fe 0xec2fe83a10c5e)) (q (w 0x240558015003e 0x2c18380688013 0x2401080ab0c42 0x2ac31081c30bae) (w 0x139c38940178012 0x2c18383470bfa 0x2431080110d1e 0x2600b84810156))))))))) (q (q (q (q (q (q (q (q (w 0x5400bc1ad00ad 0x4640cf401f8012 0x19bc1a384e70316 0x2400580270bfa) (w 0xee0da859c8043 0x741c887110142 0x9c2fe81330156 0x15e00480150022)) (q (w 0x19c030802d0075 0xe440fe87110a92 0x7401484d30186 0x17f402b802d8156) (w 0x7c010842d004e 0x2400a80110266 0x62c05083cc803f 0xc1c1c885fd0e22))) (q (q (w 0x1a3c055801d0016 0x17f411d80a08043 0x2ac00e8015035a 0x44004801f0d1e) (w 0x70c02d802c8077 0x9c2fe825503fa 0x7c010842d0076 0xa4269801d0186)) (q (w 0x5400880ab0012 0x18e403b80fe8013 0xf430b80b9017e 0x562e786410eb2) (w 0xdc43c882430401 0xa4200fc6410c7e 0x65c1c281490322 0x75c22d845f014e)))) (q (q (q (w 0x144400a829b003e 0x2e400083ef0a46 0x173c31d80c3017e 0x15842a486170c7e) (w 0x19043ac803d0722 0x5624186388003 0x71407f401f8012 0x173c1be800300f6)) (q (w 0xd9406e8759007a 0x742010c63f0c82 0x7341da83810736 0x108c06585670952) (w 0x7c14d80210c6e 0xf4000836501ba 0x185c31f85cf0eb2 0xe3429c86410c72))) (q (q (w 0x4405583910ac2 0x60cc80090c86 0x15c421c839f091d 0x8a431b8647071a) (w 0x190c32086390002 0x1540ea40018012 0xe8426380010242 0x7140de81848003)) (q (w 0x1c441b281df00ce 0x106411980430722 0x190431d8687082a 0x185c0ad83910a92) (w 0x7e008863f0156 0x2ac30b80bb0c7d 0x191a010c0090022 0x8a431b8021047e))))) (q (q (q (q (w 0x185c31c80c30cd2 0x42fe801f0156 0x27a010c0090c86 0x7740338061039e) (w 0x84210836503be 0x42fe815b003e 0xe4438886170c7e 0x2432180110156)) (q (w 0x600486390056 0x139c0da861d0c89 0x400880ab068e 0x600080a50012) (w 0x200fc05b0169 0xdb404540218902 0x30c33480b70042 0x9e00480ab0c2e))) (q (q (w 0x18e432383b50511 0x424286370a72 0xb60048643071a 0xb42fe87350049) (w 0x840008115090a 0x440558009004e 0x8600486390056 0x1843f94025835a)) (q (w 0x191c090838b0f66 0x17f424280bb0c6e 0x18fc2e7829b004a 0x131c000842d0c72) (w 0x2fc00883a10a66 0x2ac00486170172 0x17f405d847e8003 0x43198025004f)))) (q (q (q (w 0x2430b80110c7e 0x7c2fe40018156 0x240008365004a 0x18e401080c10042) (w 0x2607680018012 0x4431f852f004d 0x18cc14580ab0c2e 0x7e1d084c70012)) (q (w 0xf7c1ed82e30159 0x4061866906d2 0x44c3344021816e 0x39c012c0010186) (w 0x7b2013c0010156 0x77c0a881a70302 0x12cc1c887110386 0xae1b28055068e))) (q (q (w 0x1084324824d019d 0x2401384850156 0x144334402d803e 0x1b2c0a085db00be) (w 0x45421080af0372 0x121401680010022 0x7e00f8009004e 0x2016c2d30001)) (q (w 0x9cc2c7403b84fe 0x18cc251805d06aa 0x30c000863f0c86 0xe8428f801d09a6) (w 0x10e00880ab0052 0x18fc31b883b0c65 0x3e41e9814080a3 0x17f42f981ab0232)))))) (q (q (q (q (q (w 0x13c42428051008e 0xe841a3851f0a52 0x30c00881150012 0x7c00e802909a6) (w 0xb601680578156 0x5c02dc11700a1 0x4402b8009005a 0x7401484d30186)) (q (w 0x5e24080ab003e 0x18fc319839d0b1d 0x10840778052803f 0x1fc01082cd065a) (w 0xf741ed80ad0006 0x19a2010c0010752 0x1284251858f00be 0xd540108633004a))) (q (q (w 0xe8426383a907b6 0x185c008863f0002 0xac11440218156 0x2ac00080e7004a) (w 0x239409840218042 0x8a2015c02901c2 0x244147839702f6 0xd5438d82ef0356)) (q (w 0xe8429483db07ba 0x7401580430752 0x4010802909a6 0x2010c0110156) (w 0x70c114402b835e 0xd940388771005b 0xd1c2788115004a 0x842fe80110156)))) (q (q (q (w 0x2ac00080e70056 0x10c0238228804b 0x842fe802b004a 0x4169834709e2) (w 0x9613a80008043 0x47c0dc81e70281 0x8408a8025004e 0x9e1d084c70012)) (q (w 0x190c297801f0bf9 0x7e01484d30022 0xdcc32e83490921 0xae0d481bb0046) (w 0x12c3b1806d0d95 0xd1c27881150bfa 0x30c012801f0056 0x39c013802909a6))) (q (q (w 0x8400080ab022a 0xec00480170022 0x1bc1f784b68003 0x17f427580130013) (w 0x16f42da80fd10f2 0x26c09585a70b5e 0x25414d8001016e 0x56c075401181de)) (q (w 0x16bc2de88790bfa 0x13c427380010b52 0x4b2009c0ef068e 0x5e00085af031a) (w 0x4624280110025 0x4e062837f0ce1 0x19a43f5817906bd 0x70c20180b70026))))) (q (q (q (q (w 0x116c0e9809c803f 0x151c25c822300de 0x5c40ac83bb075a 0x17f400f86cd03be) (w 0x16d407d80fd10f2 0x100c45581c3090a 0x13c4055842d0022 0x5c1c88561068e)) (q (w 0x16a42d3829b012a 0xd1a008c00101de 0xdba00fc0010ebe 0x17f41a3802d0966) (w 0xa6c04a80ef002e 0x16a400085bf0356 0x5640ce402181de 0x17f40c5801f0012))) (q (q (w 0x16d407d80fd10f2 0x139c00885bf0042 0xa6c04a8017068e 0x407785a90b4e) (w 0x1cd42f984808013 0xb641fe40118012 0x39200bc5c50156 0x19bc39a401f819a)) (q (w 0x440058009049e 0x115c0d686d68013 0xe5a008c0010bfa 0x441cc84890ef2) (w 0xf9422d845f05de 0x153c1c885610b7a 0x4600085c50726 0x4401883fd08a9)))) (q (q (q (w 0x2c2db838d0aaa 0x42e285af0386 0xd1c25981c306de 0x3bc00580010b5e) (w 0x4600484850452 0x16bc00885f30451 0x5cc3cf40118002 0x96381808d0f9a)) (q (w 0x18e2013c6e901c9 0x1f442e8402b852a 0xc013812d0112 0xb60e1836e804f) (w 0xd1c2598027804e 0x121401285fd0016 0x4600882290006 0x170401dc0011109))) (q (q (w 0xe8438585c5076a 0x161400885b50b6e 0x1eca021c0090002 0x96432382b9060a) (w 0x1c9c01240478c6e 0x17cc02386388097 0xe84299870301de 0x1744435812a808f)) (q (w 0xe442a4820f012e 0xbdc12e837880a7 0x1af40298669102a 0x56c1ff864306aa) (w 0x18fc15c82cb03c2 0x18dc2c782590c8e 0x14e2fe83a10e16 0x134429e83b50d59))))))) (q (q (q (q (q (q (w 0x5ec095405782b6 0x1760e181df016e 0x15c02fc1b30d31 0x14c02e815b0eca) (w 0x13c41d0870b0156 0xe2029c5fd068e 0x170c0db8313083e 0x44021804700a6)) (q (w 0x125c44040398012 0x9c433485f30ce2 0x19ec02e815b02b2 0x10b401c86390bbe) (w 0xe442b0834709e2 0x4402180470bfa 0x85414982ae8073 0x1a1c31f8789082a))) (q (q (w 0xb2c321882f0eb2 0x18e42c782590572 0xe400583e9005a 0x12cc05580470bfa) (w 0x241c88549068e 0x120401cc0430022 0xbc0248024808f 0xac005402f8e06)) (q (w 0xbd2024c5fd0057 0x1ab4340839f00be 0x1ec4197812480a7 0x137402081b708e6) (w 0x4b4097800f0152 0x3e2fe81a100aa 0x56c00787130289 0xbc2fe804900a6)))) (q (q (q (w 0x2c1a384e70156 0x1ec41aa85e0801f 0xbe2cb81b70d0a 0x8141aa8825036d) (w 0x5d41d0870b005e 0x544406402f8096 0x18c06d83e3089a 0x1eac20685fd0d26)) (q (w 0xbc31c8697060e 0xe4023800b001e 0xe342aa80110086 0x2600483930a9e) (w 0x1c9c37487410a1d 0x42c383812c801f 0x8d420a87330886 0x8a400d82a1081e))) (q (q (w 0x36c38f815107c6 0x17f445e86210c2e 0x18ac3178003004a 0x42d684850016) (w 0xfc33740118156 0x133c21f851704d6 0x1640c98211086e 0x153c2e586230ed6)) (q (w 0x8a405586270726 0xa6c31381550c5e 0x17f406d88bd06fa 0x121430b8003004a) (w 0xe05580010b5a 0x4400180310451 0xe00484850016 0xae42bd84e10b51))))) (q (q (q (q (w 0x18bc1cf81770642 0x187c31080010b5a 0x4605583a10e16 0xc00880ab1115) (w 0x1e6c2a940038012 0x56c02e4009806e 0x13b2008c50f0ba2 0x405585b708c6)) (q (w 0x1600287248037 0x35c09580b10471 0xd1c27880050022 0x1c5c0bb85dc805f) (w 0x18f411588450582 0x115c0d581668063 0x17f201bc0870062 0x6c01b802f805e))) (q (q (w 0x15a01bc003090a 0x1743b2815b08a6 0xd1c27883a10e16 0x17f401cc0ab0246) (w 0x6c05580370102 0x17201bc003090a 0x13c405586370eca 0x10040ea403f868e)) (q (w 0x59c22b863d0046 0x19a41d0851f0356 0x17f40018485006e 0xc242801b0072) (w 0x2040438718806f 0x1f42fe40398156 0x2ac02288450072 0x10632c834709ce)))) (q (q (q (w 0x15419f82450955 0x2dc06280bd025e 0x20ec10d8363063e 0x10433482f701aa) (w 0x177c33d868f0cb2 0x6c01b868b0c72 0x147c29485330ac2 0x121400183a10722)) (q (w 0xb0412885848037 0x405585b109da 0x6b4204802e806f 0xe42fe402f806e) (w 0x13c402e855f108a 0xbc2db8639068e 0x46a017c0010156 0xdec1bc80c5017a))) (q (q (w 0x9643238051057a 0x21941d085290c66 0xe61c8856105ee 0x1ab423082c102ed) (w 0xe402e815b1166 0x15842fe8459007e 0xd1c1c881ad09e2 0xdc01786690156)) (q (w 0x17cc27d8218806f 0x1a3c32c82f70436 0xdc2db86390cf6 0x121400d802f0cd2) (w 0x115a00dc0030002 0x59a017c463111e 0xde0188457008a 0x17cc07787c1036d)))))) (q (q (q (q (q (w 0x1740a880370f2e 0xbc091834709e2 0x401780050002 0x2dc277812e800b) (w 0xbdc338820307c6 0x158402e81510cfe 0xd1c1c881c309e2 0x1433485c30246)) (q (w 0x1214000802f0b86 0x1a32002c0030036 0x5d400d80050b86 0x5ec35240058036) (w 0xd6406e83188037 0xbbc12086690fb6 0x220c22d845f08d6 0x10ac3ae83550212))) (q (q (w 0x16f42e081c30656 0x16e42d385af0b62 0x15841d0870b0a3e 0xbe1c9854f0722) (w 0x17cc163803d0519 0x23c218836b0502 0x11ac177824106aa 0xf940af845b08be)) (q (w 0x174c33181c300ba 0x13c4319865f0cb6 0xbc1c88561068e 0x110c0e840378002) (w 0x90423b82ef082a 0x11240fa80a28073 0x14842b2803908d6 0x91c11e83d50412)))) (q (q (q (w 0x10ac1aa831d1106 0x190c3ac84d904b6 0xe84385851f0c76 0xe4c2a783910ac2) (w 0x1e4c12040398666 0x71c28782ef07ca 0xf6043874506ee 0xd5401e80930061)) (q (w 0xe84385832b0856 0xbc04383910ac2 0x6c2a940318002 0x17f404380310e82) (w 0xdc01c81c3005a 0x2c01783470966 0x6e0008003000a 0x844237818f02d9))) (q (q (w 0x117c17d866709ca 0xf940ab815f08b6 0x196c2e981c300ba 0xd1c27886330cbe) (w 0xe4c2a783910ac2 0x37406940318cd2 0xd6402686e504ce 0x86c35d87db0856)) (q (w 0x18fc32184d904b6 0xe84385851f0c76 0xde1c885490686 0x4b402a84ab009d) (w 0x13436685f301de 0x81c215831d06b2 0x1c2c28f832b057e 0x15541a384f10742))))) (q (q (q (q (w 0xddc0044039871a 0xb42fe8039021e 0x19a40188343006e 0x4055802f0036) (w 0x15241a384b30016 0x6e00280030722 0xc1c2fe855f01b5 0x6c00580ab0c72)) (q (w 0x96c068401b800a 0xe342aa864309b2 0x426485c4805f 0xdbc2fe40378016) (w 0x16c401b85c08073 0x114433140378002 0x1543cf812c807b 0x8540b3803d054e))) (q (q (w 0x103c20981ab082a 0xb402e85fd02a2 0xe8428f83e90016 0x15541a384b309e2) (w 0xbc01b803d871a 0xbe00d80050006 0xbc2db803d0c71 0x1400180010036)) (q (w 0x70c0d680388037 0x1bf2017c0010b5e 0x7da01bc2fd01ca 0x18dc12c839f053e) (w 0xf0c3c48669006e 0x18cc31f87590c8e 0x17f42a4863b0b9e 0x12cc1c8802f035a)))) (q (q (q (w 0x6b42fe802d068e 0x2c1a384b30f56 0x6c002800302ea 0x8a200dc481000b) (w 0x18f40b2402d800a 0x17e2017c38d0ae2 0xde0d884250992 0x1ec404284c906e5)) (q (w 0xdc0b3843106aa 0xc016800b005e 0x8a426a402f8036 0x18e418385fd0316) (w 0x2c0028003005e 0x56c06d40058036 0x18cc45980da805f 0x114c02940378156))) (q (q (w 0x17f40a280db02b6 0x1eac0168175035a 0x1600d800b000a 0x2ac00c87b10925) (w 0x6e2408019800a 0x187c1cf82490855 0x18ac446862f0452 0x2c055861b0c42)) (q (w 0xe600c8228805b 0xe430f80e902ed 0x18bc016861b0c42 0x14001801b0032) (w 0x3bc24e40038156 0x1a241618128800b 0x662d286670fc2 0x6e3a080930aa5)))))))) (q (q (q (q (q (q (w 0x1982011c0230bf9 0x6435b402d8062 0xc63cb85fc8033 0x17f201cc1991021) (w 0x664417403d8f36 0x10e13e85fc8083 0x17f2022c0930bf9 0x66400b40478102)) (q (w 0x9601285fc802f 0x17f2004c0090bf9 0x6c2fe404986ee 0x12e0d485fc8037) (w 0x1142026c02909a5 0x7a409a84190596 0x125c1d684f50996 0x56c0ec81df018a))) (q (q (w 0x3f407d846f05da 0x1340e185f301aa 0x16d42e284810b4e 0x16f42d785c1090a) (w 0xd1c278838d0aaa 0x42db83910ac2 0x36201dc03b0006 0x139c2df85bd0e26)) (q (w 0xc2d7803b068e 0x1c9c2e8403b8002 0x20c44e404f8e82 0x1ac036828280a3) (w 0x12f41f980f7018a 0x12bc1c8854900ca 0x19641a384f102b6 0x14e001804d0c72)))) (q (q (q (w 0x154096801f025d 0x18e432186330fb6 0x15e17b8202803f 0x3bc09580b70b9a) (w 0x70c1a384b30ab2 0x120402686ed00b3 0xc05580470096 0x42023c4850076)) (q (w 0x14402386e90e82 0x13c401d84810052 0x17ca008c003068e 0x5641118545092e) (w 0x14602e867102b6 0x2dc1cf80050255 0x2194028805b0c8e 0xd1c278803f05ee))) (q (q (w 0x1624083910ac2 0x1a3c2af805d00a5 0x10b401d80ab0c72 0x11c008834709e2) (w 0x12140238011000a 0xec001804d085a 0x4600f863e800b 0x2413083bb03dd)) (q (w 0xa8c1fc831b05f6 0x42422d845f080a 0x1241f2821b02be 0x153c1c885610a92) (w 0x70c1d0851f0726 0x13c4016805d0686 0x2cc1c88549068e 0x59c01182290156))))) (q (q (q (q (w 0x29428f8011049e 0x2c02680290742 0x2ac001803b0166 0x1e8400d4009800a) (w 0x93c00c8167007a 0xe342aa800b014a 0x2ac01d80b30012 0x26001804d000a)) (q (w 0x147c1db802f0b1d 0xbc39a40118742 0x114c002800b0012 0x18fc0c580748033) (w 0x13405580370022 0x6e374804e8023 0x4400d802f001d 0xd1c27380190056))) (q (q (w 0x2c004803b0006 0x3640014005800a 0x1d0402285d08013 0xc402c400f807a) (w 0xd1c278805d02a2 0x3c2428481009a 0x92007c0030012 0x10a008c75b0206)) (q (w 0x24008804b0396 0x140018029001e 0x3ec2b080128013 0x12641c8805701fa) (w 0x12142da888f05ee 0x169c2018003009a 0xb9c2d781c3085a 0x201a007c001000a)))) (q (q (q (w 0x170c0108039082a 0xf8c02085550d3e 0x2ac1c9854f10ae 0x42d7838d002e) (w 0x151426681348023 0xcc04a8011029e 0x5c42b83e30082 0x2c2db84030156)) (q (w 0x153c1c685550b5e 0x400780090726 0x123a008c0050006 0x442e2888f002e) (w 0x4007838d0ae2 0x1742000c009000a 0x33406485e300e6 0x1274077812b025a))) (q (q (w 0x18e43238637073e 0x170c24281750012 0x13400280010902 0x15c33f400f8006) (w 0x175c077812b016e 0xc026800f0386 0x424085c3090a 0x9c114400f800a)) (q (w 0xd1c259800b0002 0x52008c009001e 0xd4007800502ea 0x43bd80550022) (w 0x24007834709ce 0x9a424540118006 0x140433287b302c6 0x3400380ef073e)))))) (q (q (q (w 0x6c42d4867f0bf2 0x5342f140078e4e 0x3639381750dd2 0x40409680550069) (w 0xe342b88007001a 0x1d241a384b309ce 0x56400280110726 0x2c00d80db02a6)) (q (w 0x240018001001e 0xee404c8718800f 0x9a42098545046a 0x19ec21a83e3029e) (w 0x56400384fd00c6 0x36c0c581510272 0x100c39382570036 0x1400081750016))) (w 0x2400783930a9e 0x78022 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033679927),(1,1835040),(2,15436873783),(3,15034081335),(4,15032836142),(5,15705309290),(7,15772418103),(14,12214255649),(85,183),(186,1974503),(301,1080977166776803386),(380,225),(419,432),(454,413),(532,1360145915297783822),(627,3547439),(823,58827831894042),(934,10670530575),(976,1657393389933256784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2255201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (w 0x191c321825b0f41 0x1d34337400d8c72 0x341a384e70852 0x40ba800b000e) (w 0x3c1c68555000a 0x7400140018012 0x17c80ab0002 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h76 h78 h96 h97 h111 h119 h123 h124 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have good : Claims4 f s2255201 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z4022⟩,⟨Z340,Z1905,(R u127 (R u125 Z3161 125) 127),Z4127⟩,⟨(R u78 Z645 78),Z2089,Z3613,(R u78 Z645 78)⟩,⟨Z1023,Z2283,Z3885,Z1023⟩⟩,⟨⟨(R u65 Z117 65),Z1766,Z2679,Z4041⟩,⟨(R u1 Z424 1),Z1971,Z3319,Z4147⟩,⟨Z748,(R u98 Z2145 98),Z3697,Z748⟩,⟨(R (R Z1154 u24 24) u55 55),Z2341,Z3914,(R (R Z1154 u24 24) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1801 34),Z2762,(R Z4060 u93 93)⟩,⟨Z530,Z2020,Z3462,Z530⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2195 u59 59),Z3763,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1247,(R u63 Z2398 63),Z3977,Z1247⟩⟩,⟨⟨Z314,Z1855,(R u125 Z2943 125),Z4109⟩,⟨Z564,Z2052,Z3539,Z564⟩,⟨Z940,(R u124 Z2252 124),Z3837,Z940⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2487 u80 80) u128 128),Z4000,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z4026⟩,⟨Z344,(R u34 Z1916 34),Z3194,(R Z4132 u126 126)⟩,⟨(R u78 Z653 78),Z2096,Z3637,(R u78 Z653 78)⟩,⟨Z1037,(R Z2299 u61 61),Z3899,Z1037⟩⟩,⟨⟨(R u65 Z127 65),Z1777,(R u124 Z2691 124),Z4045⟩,⟨(R u65 Z443 65),(R Z1984 u55 55),Z3327,Z4154⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2154 98),Z3722,(R (R Z771 u80 80) u95 95)⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u78 Z2359 78),Z3962,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z2859,Z4081⟩,⟨(R u76 Z539 76),Z2029,Z3467,(R u76 Z539 76)⟩,⟨(R u18 Z894 18),Z2205,Z3787,(R u18 Z894 18)⟩,⟨Z1260,Z2446,Z3982,Z1260⟩⟩,⟨⟨Z318,Z1872,(R Z2962 u123 123),Z4114⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z2059,Z3560,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z962,(R u76 Z2256 76),Z3854,Z962⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),Z2512,Z4006,(R (R (R Z1420 u12 12) u32 32) u60 60)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z4030⟩,⟨Z348,(R u98 Z1936 98),(R u63 Z3236 63),Z4136⟩,⟨(R u94 (R u78 Z716 78) 94),(R Z2114 u97 97),Z3644,(R u94 (R u78 Z716 78) 94)⟩,⟨Z1044,Z2320,Z3904,Z1044⟩⟩,⟨⟨(R u76 Z175 76),Z1789,(R (R Z2721 u55 55) u61 61),(R Z4051 u93 93)⟩,⟨(R u65 Z450 65),(R Z2006 u111 111),Z3337,Z4159⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2161 98),Z3735,(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1225 88) 96),(R u78 Z2370 78),Z3969,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u78 Z288 78),(R u98 Z1836 98),(R (R Z2884 u24 24) u55 55),Z4097⟩,⟨(R u76 Z545 76),Z2041,Z3491,(R u76 Z545 76)⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z3806,Z917⟩,⟨(R u18 Z1297 18),Z2456,(R Z3986 u93 93),(R u18 Z1297 18)⟩⟩,⟨⟨Z323,Z1880,(R Z2991 u60 60),Z4118⟩,⟨Z630,Z2065,Z3579,Z630⟩,⟨(R u18 Z972 18),(R u76 Z2262 76),Z3873,(R u18 Z972 18)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z2539 u97 97),Z4010,(R (R Z1471 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1752,Z2654,Z4036⟩,⟨Z406,Z1955,(R u63 Z3267 63),Z4142⟩,⟨Z726,(R u34 Z2122 34),Z3670,Z726⟩,⟨Z1129,Z2329,Z3909,Z1129⟩⟩,⟨⟨(R u1 Z205 1),(R Z1795 u97 97),Z2755,(R Z4056 u93 93)⟩,⟨Z524,Z2011,Z3385,(R Z4166 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2179,Z3758,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1235,(R u63 Z2390 63),Z3973,Z1235⟩⟩,⟨⟨Z305,(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z4105⟩,⟨Z554,Z2045,Z3517,Z554⟩,⟨Z934,Z2228,Z3830,Z934⟩,⟨(R Z1363 u59 59),(R (R Z2482 u111 111) u128 128),Z3996,(R Z1363 u59 59)⟩⟩,⟨⟨Z333,Z1892,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R Z4123 u126 126)⟩,⟨Z634,Z2077,Z3591,Z634⟩,⟨(R u82 Z1000 82),(R u124 (R u76 Z2268 76) 124),Z3881,(R u82 Z1000 82)⟩,⟨(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),(R Z4016 u126 126),(R u63 Z1569 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1666 1) 34),Z2594,Z4023⟩,⟨Z341,(R u34 Z1906 34),(R u127 (R u125 Z3162 125) 127),Z4128⟩,⟨(R u78 Z646 78),Z2091,Z3620,(R u78 Z646 78)⟩,⟨Z1025,Z2285,Z3886,Z1025⟩⟩,⟨⟨(R u65 Z118 65),Z1768,(R u124 Z2681 124),Z4042⟩,⟨(R u1 Z426 1),(R Z1979 u55 55),Z3321,Z4148⟩,⟨Z749,(R u98 Z2148 98),Z3703,Z749⟩,⟨(R Z1155 u55 55),Z2343,Z3915,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1802 34),Z2773,(R Z4061 u93 93)⟩,⟨Z531,Z2021,Z3463,Z531⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2196 u59 59),Z3764,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1248,(R u63 Z2399 63),Z3978,Z1248⟩⟩,⟨⟨Z315,Z1866,(R u125 Z2944 125),Z4110⟩,⟨(R u76 Z595 76),Z2054,Z3540,(R u76 Z595 76)⟩,⟨Z948,(R u76 Z2253 76),Z3840,Z948⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2488,Z4003,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z4027⟩,⟨Z345,(R u34 Z1917 34),(R Z3198 u61 61),Z4133⟩,⟨Z657,Z2102,Z3639,Z657⟩,⟨Z1038,(R Z2300 u61 61),Z3900,Z1038⟩⟩,⟨⟨(R u65 Z128 65),Z1778,Z2696,Z4046⟩,⟨(R u65 Z446 65),Z1985,Z3331,Z4155⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2157 98),Z3725,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u78 Z2362 78),Z3963,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),(R Z2880 u55 55),Z4083⟩,⟨(R u76 Z542 76),Z2031,Z3471,(R u76 Z542 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2211,Z3789,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1282 u90 90) u93 93),Z2448,Z3983,(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨Z319,Z1874,Z2965,Z4115⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z2060,Z3574,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z964,(R u76 Z2258 76),Z3861,Z964⟩,⟨Z1464,Z2513,Z4007,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2646 u119 119) u123 123),Z4031⟩,⟨Z349,(R u98 Z1937 98),(R u63 Z3246 63),Z4137⟩,⟨(R (R u78 Z719 78) u80 80),(R Z2115 u97 97),Z3651,(R (R u78 Z719 78) u80 80)⟩,⟨Z1065,(R u125 Z2321 125),Z3906,Z1065⟩⟩,⟨⟨(R u76 Z184 76),Z1790,(R (R Z2722 u55 55) u61 61),(R Z4053 u93 93)⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R Z2008 u111 111) u119 119),Z3339,(R Z4161 u126 126)⟩,⟨Z786,Z2170,Z3739,Z786⟩,⟨(R u96 (R u88 Z1226 88) 96),(R Z2376 u126 126),Z3970,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),(R Z4101 u126 126)⟩,⟨(R u76 Z547 76),Z2042,Z3493,(R u76 Z547 76)⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z3823,Z922⟩,⟨(R u18 Z1303 18),Z2458,Z3993,(R u18 Z1303 18)⟩⟩,⟨⟨Z328,Z1881,(R u124 Z2994 124),Z4119⟩,⟨Z631,Z2067,Z3585,Z631⟩,⟨(R u18 Z974 18),(R u124 (R u76 Z2265 76) 124),Z3874,(R u18 Z974 18)⟩,⟨(R Z1473 u61 61),(R u34 (R u18 Z2551 18) 34),Z4011,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1763,(R Z2671 u60 60),Z4038⟩,⟨(R u1 Z417 1),Z1958,(R u63 Z3272 63),Z4143⟩,⟨Z729,(R u34 Z2125 34),Z3680,Z729⟩,⟨Z1141,Z2330,Z3911,Z1141⟩⟩,⟨⟨(R u1 Z207 1),(R Z1796 u97 97),Z2756,(R Z4057 u93 93)⟩,⟨Z525,Z2013,Z3424,Z525⟩,⟨(R u18 (R u1 Z836 1) 18),Z2181,Z3759,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1236,(R u63 Z2392 63),Z3974,Z1236⟩⟩,⟨⟨Z308,(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z4106⟩,⟨Z555,Z2046,Z3524,Z555⟩,⟨Z935,(R (R Z2247 u12 12) u60 60),Z3831,Z935⟩,⟨(R Z1364 u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3997,(R Z1364 u59 59)⟩⟩,⟨⟨Z334,Z1893,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4124⟩,⟨Z637,Z2080,Z3594,Z637⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u124 (R u76 Z2269 76) 124),Z3882,(R u88 (R u82 Z1008 82) 88)⟩,⟨(R u63 Z1571 63),(R u98 (R u82 Z2577 82) 98),Z4017,(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z4024⟩,⟨Z342,(R u34 Z1910 34),(R u127 (R u125 Z3164 125) 127),Z4129⟩,⟨(R u78 Z648 78),Z2093,Z3632,(R u78 Z648 78)⟩,⟨Z1027,Z2294,Z3897,Z1027⟩⟩,⟨⟨(R u65 Z125 65),Z1769,(R u124 Z2682 124),Z4043⟩,⟨(R u65 Z437 65),(R Z1982 u55 55),Z3323,(R Z4152 u126 126)⟩,⟨Z750,(R u98 Z2151 98),Z3706,Z750⟩,⟨(R u88 Z1161 88),Z2356,(R Z3917 u126 126),(R u88 Z1161 88)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1810 34),Z2782,(R Z4062 u93 93)⟩,⟨Z532,Z2025,Z3464,Z532⟩,⟨(R u82 (R u65 Z864 65) 82),Z2198,Z3773,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1251,(R u63 Z2401 63),(R Z3980 u126 126),Z1251⟩⟩,⟨⟨Z316,Z1867,(R u125 Z2945 125),Z4111⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z2055,Z3542,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z952,Z2254,Z3847,Z952⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2499,Z4004,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z4028⟩,⟨Z346,(R u34 Z1922 34),(R (R Z3200 u30 30) u61 61),Z4134⟩,⟨Z659,Z2106,Z3641,Z659⟩,⟨Z1039,(R Z2302 u61 61),Z3901,Z1039⟩⟩,⟨⟨(R u65 Z129 65),Z1779,Z2700,Z4047⟩,⟨(R u65 Z447 65),Z1997,Z3333,(R Z4157 u126 126)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z2158 98),Z3726,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u78 Z2364 78),Z3964,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R (R Z2881 u24 24) u55 55),Z4093⟩,⟨(R u76 Z543 76),Z2039,Z3473,(R u76 Z543 76)⟩,⟨(R u82 Z901 82),(R (R Z2217 u111 111) u123 123),Z3799,(R u82 Z901 82)⟩,⟨(R (R Z1286 u90 90) u93 93),Z2450,Z3984,(R (R Z1286 u90 90) u93 93)⟩⟩,⟨⟨Z320,Z1875,Z2971,Z4116⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z2063,Z3575,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z966,(R u124 (R u76 Z2259 76) 124),Z3866,Z966⟩,⟨(R (R Z1469 u30 30) u61 61),Z2525,Z4008,(R (R Z1469 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1746,Z2647,(R Z4033 u126 126)⟩,⟨Z353,(R u98 Z1942 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4138⟩,⟨Z724,(R Z2116 u97 97),Z3661,Z724⟩,⟨(R (R Z1074 u86 86) u93 93),(R u125 Z2322 125),Z3907,(R (R Z1074 u86 86) u93 93)⟩⟩,⟨⟨(R Z190 u66 66),Z1791,(R (R Z2724 u55 55) u61 61),(R Z4054 u93 93)⟩,⟨(R u78 (R u76 Z498 76) 78),(R (R Z2009 u111 111) u119 119),Z3341,Z4162⟩,⟨(R (R (R Z798 u12 12) u14 14) u32 32),Z2172,Z3741,(R (R (R Z798 u12 12) u14 14) u32 32)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u63 Z2385 63),Z3971,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨Z300,(R u98 Z1838 98),Z2912,Z4103⟩,⟨Z550,Z2043,Z3495,Z550⟩,⟨Z924,Z2223,Z3826,Z924⟩,⟨Z1341,Z2459,Z3994,Z1341⟩⟩,⟨⟨Z330,Z1882,(R (R Z3016 u90 90) u126 126),Z4120⟩,⟨Z632,Z2070,Z3586,Z632⟩,⟨(R u18 Z985 18),(R u124 Z2266 124),Z3875,(R u18 Z985 18)⟩,⟨(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z4012,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1764,(R Z2673 u60 60),Z4039⟩,⟨(R u1 Z421 1),Z1959,Z3317,Z4144⟩,⟨Z735,(R u34 Z2128 34),Z3684,Z735⟩,⟨(R (R Z1151 u24 24) u55 55),Z2331,Z3912,(R (R Z1151 u24 24) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1799,Z2757,(R Z4058 u93 93)⟩,⟨Z528,Z2016,Z3445,Z528⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2191 u59 59),Z3761,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1239,(R u63 Z2394 63),Z3975,Z1239⟩⟩,⟨⟨Z309,Z1852,(R (R Z2935 u59 59) u61 61),Z4107⟩,⟨Z556,Z2047,Z3536,Z556⟩,⟨Z936,(R (R Z2249 u12 12) u60 60),Z3832,Z936⟩,⟨(R Z1366 u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3998,(R Z1366 u59 59)⟩⟩,⟨⟨Z335,Z1894,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4125⟩,⟨Z638,Z2083,Z3595,Z638⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2276,Z3883,(R u88 (R u82 Z1009 82) 88)⟩,⟨(R u63 Z1572 63),(R u98 (R u82 Z2583 82) 98),(R Z4018 u93 93),(R u63 Z1572 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z4025⟩,⟨Z343,(R u34 Z1911 34),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4130⟩,⟨(R u78 Z651 78),Z2094,Z3633,(R u78 Z651 78)⟩,⟨Z1032,(R Z2297 u61 61),Z3898,Z1032⟩⟩,⟨⟨(R u65 Z126 65),Z1770,(R u124 Z2690 124),Z4044⟩,⟨(R u65 Z441 65),(R Z1983 u55 55),Z3325,Z4153⟩,⟨Z761,(R u98 Z2152 98),Z3719,Z761⟩,⟨(R (R Z1181 u95 95) u119 119),Z2357,Z3961,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1811 34),(R (R Z2804 u86 86) u126 126),(R (R Z4064 u93 93) u126 126)⟩,⟨(R Z536 u12 12),Z2028,Z3465,(R Z536 u12 12)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2200,Z3774,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1254,(R u63 Z2402 63),Z3981,Z1254⟩⟩,⟨⟨Z317,Z1868,(R u125 Z2955 125),(R Z4113 u126 126)⟩,⟨(R (R u76 Z613 76) u80 80),Z2057,Z3543,(R (R u76 Z613 76) u80 80)⟩,⟨Z960,(R u124 Z2255 124),Z3848,Z960⟩,⟨(R (R Z1393 u95 95) u123 123),Z2511,Z4005,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z4029⟩,⟨Z347,(R u98 Z1932 98),(R (R Z3201 u30 30) u61 61),Z4135⟩,⟨(R u94 (R u78 Z703 78) 94),(R Z2112 u97 97),Z3642,(R u94 (R u78 Z703 78) 94)⟩,⟨Z1043,(R u125 Z2319 125),(R Z3902 u93 93),Z1043⟩⟩,⟨⟨(R u65 Z130 65),Z1780,Z2710,(R Z4049 u126 126)⟩,⟨(R u65 Z449 65),(R (R Z2005 u111 111) u119 119),Z3335,Z4158⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3733,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u88 Z1218 88),(R u78 Z2368 78),(R Z3965 u93 93),(R u88 Z1218 88)⟩⟩,⟨⟨(R u78 Z275 78),(R u98 Z1829 98),(R (R Z2883 u24 24) u55 55),Z4095⟩,⟨(R u76 Z544 76),Z2040,Z3488,(R u76 Z544 76)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R (R Z2219 u111 111) u123 123),Z3803,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨(R u18 Z1290 18),Z2453,(R Z3985 u93 93),(R u18 Z1290 18)⟩⟩,⟨⟨Z322,Z1877,Z2972,Z4117⟩,⟨Z618,Z2064,Z3577,Z618⟩,⟨Z967,(R u124 Z2261 124),Z3868,Z967⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z2537 u97 97),Z4009,(R (R Z1470 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1751,Z2653,(R Z4034 u93 93)⟩,⟨(R u88 Z385 88),(R u98 Z1948 98),(R u63 Z3266 63),(R Z4140 u126 126)⟩,⟨Z725,(R u34 Z2119 34),Z3665,Z725⟩,⟨(R u18 Z1083 18),(R Z2324 u111 111),Z3908,(R u18 Z1083 18)⟩⟩,⟨⟨Z194,(R Z1794 u97 97),(R (R Z2726 u55 55) u61 61),(R Z4055 u93 93)⟩,⟨Z512,(R (R Z2010 u111 111) u119 119),Z3384,(R Z4164 u126 126)⟩,⟨Z830,Z2174,Z3756,Z830⟩,⟨(R u88 (R Z1231 u86 86) 88),(R u63 Z2388 63),Z3972,(R u88 (R Z1231 u86 86) 88)⟩⟩,⟨⟨Z303,(R u98 Z1839 98),Z2922,Z4104⟩,⟨Z551,Z2044,Z3505,Z551⟩,⟨Z926,Z2224,Z3829,Z926⟩,⟨Z1355,Z2460,Z3995,Z1355⟩⟩,⟨⟨Z331,Z1886,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4121⟩,⟨Z633,Z2076,Z3589,Z633⟩,⟨(R u88 (R u82 Z997 82) 88),(R u76 Z2267 76),Z3880,(R u88 (R u82 Z997 82) 88)⟩,⟨(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),(R Z4015 u126 126),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1765,(R u124 Z2678 124),Z4040⟩,⟨(R u1 Z423 1),Z1965,Z3318,Z4146⟩,⟨Z747,(R u34 Z2131 34),Z3686,Z747⟩,⟨(R (R Z1153 u24 24) u55 55),Z2332,Z3913,(R (R Z1153 u24 24) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1800 34),Z2761,(R Z4059 u93 93)⟩,⟨Z529,Z2019,Z3460,Z529⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2193 u59 59),Z3762,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1242,(R u63 Z2396 63),Z3976,Z1242⟩⟩,⟨⟨Z310,Z1854,(R (R Z2938 u59 59) u61 61),Z4108⟩,⟨Z557,Z2051,Z3538,Z557⟩,⟨Z937,Z2250,Z3835,Z937⟩,⟨(R Z1367 u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3999,(R Z1367 u59 59)⟩⟩,⟨⟨Z336,(R Z1903 u97 97),(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4126⟩,⟨(R Z643 u14 14),Z2086,Z3596,(R Z643 u14 14)⟩,⟨(R u82 Z1012 82),Z2280,Z3884,(R u82 Z1012 82)⟩,⟨(R u63 Z1573 63),(R u98 (R u82 Z2586 82) 98),Z4020,(R u63 Z1573 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
