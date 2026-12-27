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
private def s2404288 : Store4 := (node (node (node (node (node (lf 155655) (lf 855780697969049742) (lf 1777753) (lf 3490127)) (node (lf 96217938911371) (lf 9224227824150620029098) (lf 1585320401054597152) (lf 102265185058846)) (node (lf 14496743560) (lf 5973286921) (lf 139104396091597) (lf 131953878499386)) (node (lf 100617059377319) (lf 62128917192721) (lf 16846119099) (lf 100617059377319))) (node (node (lf 11208351879) (lf 132503030833297) (lf 15101272265) (lf 3162467)) (node (lf 97316511015049) (lf 16980091053) (lf 1908965) (lf 12483584058)) (node (lf 120409073868939) (lf 99739700883462732043010058) (lf 1990771) (lf 15369617486)) (node (lf 7046766601) (lf 8265082710607389065360) (lf 3326211) (lf 7046766601))) (node (node (lf 11476770955) (lf 133603213631667) (lf 1126020867820241098) (lf 3309941)) (node (lf 10403094675) (lf 581699) (lf 132506789404841) (lf 113261375242286)) (node (lf 1288046537603203086) (lf 6241755149) (lf 16980549875) (lf 14630559834)) (node (lf 129204361732267) (lf 981902380739747986) (lf 3473695) (lf 129204361732267))) (node (node (lf 13758734477) (lf 3691307031) (lf 139103053766861) (lf 100065222246416)) (node (lf 10671546503) (lf 47834058006599) (lf 1126029664987136170) (lf 123157516910646)) (node (lf 1417379) (lf 1504245711217672206) (lf 16443580633) (lf 16108003440)) (node (lf 11879686285) (lf 1761367) (lf 3424567) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 62125695688749) (lf 123709622509781) (lf 3359067)) (node (lf 113811198697607) (lf 1548349) (lf 15101264080) (lf 119857371365406)) (node (lf 32437673615371) (lf 13490512009) (lf 9298240007367613317292) (lf 14362001475)) (node (lf 127005338427527) (lf 123709085573321) (lf 1711436585662906428) (lf 127005338427527))) (node (node (lf 13356032135) (lf 16174686353) (lf 1794139) (lf 3342697)) (node (lf 114910844559501) (lf 1564831) (lf 7047274535) (lf 14630469667)) (node (lf 12684796045) (lf 129207314784459) (lf 134706483716307) (lf 133054732320846)) (node (lf 11879653513) (lf 8855446076609772716176) (lf 3514795) (lf 11879653513))) (node (node (lf 13624270987) (lf 8929043885775664726162) (lf 1126020317460381850) (lf 3187075)) (node (lf 14161207443) (lf 598083) (lf 16175145161) (lf 11677769774)) (node (lf 104464276209806) (lf 13758980237) (lf 139104664576181) (lf 131956025983066)) (node (lf 129204361715851) (lf 5973385299) (lf 3195173) (lf 129204361715851))) (node (node (lf 25840603766799) (lf 100617260679318) (lf 15101305045) (lf 117657408552976)) (node (lf 14429905047) (lf 127008023060679) (lf 1126029114627145898) (lf 128655075131446)) (node (lf 1876137) (lf 936862535504150670) (lf 16376463576) (lf 128658296356966)) (node (lf 1433647) (lf 5839151175) (lf 3506491) (lf 1433647)))) (node (node (node (lf 1335443) (lf 62125695672337) (lf 15101272279) (lf 3539291)) (node (lf 7600842271574581174410) (lf 16980091067) (lf 1053968771944571042) (lf 128653464518686)) (node (lf 12550660251) (lf 15638143177) (lf 1657386792527724592) (lf 15704342595)) (node (lf 8486322021408760414342) (lf 123709085573265) (lf 1139548161054572732) (lf 8486322021408760414342))) (node (node (lf 13490004103) (lf 32439284424723) (lf 1558296054712647706) (lf 3506539)) (node (lf 7674638247921714299016) (lf 12819292319) (lf 127558852821190) (lf 15704809578)) (node (lf 120958896783508) (lf 120410416439435) (lf 133605898215603) (lf 14362124374)) (node (lf 1400875) (lf 133605092925651) (lf 3227913) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 68725987057755) (lf 3416479)) (node (lf 1220755) (lf 1679561) (lf 1925227) (lf 131953073193006)) (node (lf 417827) (lf 15906611405) (lf 9298262528114529304756) (lf 126458870415456)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 3375405) (lf 8633913990596238000266))) (node (node (lf 25840603750407) (lf 33539064487963) (lf 16980353229) (lf 126453501706256)) (node (lf 118209782210711) (lf 127007486173319) (lf 62129722712109) (lf 12482797626)) (node (lf 1026919682631073954) (lf 1712209) (lf 16980599019) (lf 131957099724906)) (node (lf 1360113478899384334) (lf 119311441748119) (lf 3178821) (lf 1360113478899384334)))) (node (node (node (lf 9597689991) (lf 16174686383) (lf 1777879) (lf 3473761)) (node (lf 44532435656719) (lf 1548461) (lf 860261) (lf 11677319203)) (node (lf 12550627467) (lf 1663051) (lf 132506990739664) (lf 117661569302606)) (node (lf 2751782921) (lf 132505178579089) (lf 3162371) (lf 2751782921))) (node (node (lf 1138699) (lf 133602945179827) (lf 121510733439131) (lf 3457393)) (node (lf 1204243) (lf 1556668) (lf 1908841) (lf 16912769148)) (node (lf 1302559) (lf 1053955576194228362) (lf 1099011914909499570) (lf 131955757547606)) (node (lf 58827831894059) (lf 133605361377491) (lf 3490065) (lf 58827831894059))) (node (node (lf 112709673787531) (lf 16443154581) (lf 123709890977997) (lf 3383707)) (node (lf 30238650327047) (lf 1876173) (lf 1630362445917274154) (lf 12214362166)) (node (lf 1466531) (lf 1695823) (lf 843863) (lf 138553498501216)) (node (lf 11879686315) (lf 16443449557) (lf 3457327) (lf 11879686315))) (node (node (lf 87420906365063) (lf 1414162721943142426) (lf 1585320401323098192) (lf 138548129792016)) (node (lf 14563860629) (lf 1035945575462789254) (lf 132507057873069) (lf 123157785346106)) (node (lf 30239724199943) (lf 62128917192781) (lf 16846315739) (lf 30239724199943)) (node (lf 97318524477583) (lf 972895731106496662) (lf 3293515) (lf 97318524477583))))) (node (node (node (node (lf 548871) (lf 855780147877691534) (lf 53332287348821) (lf 3539279)) (node (lf 113810124955787) (lf 9224227824150620029082) (lf 123709823844560) (lf 10603749406)) (node (lf 14496727176) (lf 14027399367) (lf 132507057627309) (lf 133053390143546)) (node (lf 127005338443943) (lf 123709085573325) (lf 2072701) (lf 127005338443943))) (node (node (lf 13355835527) (lf 11879653521) (lf 15101272265) (lf 3309923)) (node (lf 114908697059465) (lf 1564859) (lf 1941733) (lf 13825761358)) (node (lf 8043618172539877081226) (lf 120410416455883) (lf 138005152948451) (lf 126457662455886)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 3350935) (lf 11879653543))) (node (node (lf 13624254603) (lf 133602945163411) (lf 990912328639266970) (lf 3342709)) (node (lf 12013707411) (lf 614467) (lf 15638257865) (lf 117659421818926)) (node (lf 105014032031895) (lf 14027432139) (lf 16443662549) (lf 15369715802)) (node (lf 129205167038635) (lf 1089988771796639890) (lf 3490079) (lf 129205167038635))) (node (node (lf 918828891648401546) (lf 11437233557518980268054) (lf 14832853197) (lf 102264245534736)) (node (lf 12282224791) (lf 118211393167559) (lf 1062978719843958954) (lf 12214640694)) (node (lf 1482915) (lf 114912858300615) (lf 16376463576) (lf 16241279077)) (node (lf 15906250925) (lf 5973401683) (lf 3359035) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 26941189333009) (lf 14564384981) (lf 3391835)) (node (lf 113811198828687) (lf 68723570860085) (lf 1859683) (lf 123155906297886)) (node (lf 50031738740763) (lf 14564335817) (lf 1974385) (lf 14630469699)) (node (lf 127005875298439) (lf 132505178595529) (lf 1711436585126035516) (lf 127005875298439))) (node (node (lf 1188989886728839174) (lf 8855234388183685070992) (lf 51133398212635) (lf 3359083)) (node (lf 114910844559497) (lf 12819325111) (lf 128108608643271) (lf 14631067738)) (node (lf 14832607381) (lf 120410282221707) (lf 134706483716275) (lf 138552290541646)) (node (lf 15637815465) (lf 1728595) (lf 3547567) (lf 15637815465))) (node (node (lf 11476885643) (lf 8929061900174174208146) (lf 1810525) (lf 3219847)) (node (lf 12013756563) (lf 630851) (lf 16175145129) (lf 15369355310)) (node (lf 104464276177038) (lf 14832771277) (lf 16980549845) (lf 133055537627226)) (node (lf 129205167022219) (lf 6241853525) (lf 3326245) (lf 129205167022219))) (node (node (lf 43432789811215) (lf 104465886920854) (lf 139103322218701) (lf 119856431841296)) (node (lf 118208171532435) (lf 127007083520135) (lf 1941613) (lf 131953610063926)) (node (lf 1482925) (lf 114363102478478) (lf 1900760) (lf 131956831289446)) (node (lf 26941189316623) (lf 5839151127) (lf 3522875) (lf 26941189316623)))) (node (node (node (lf 89070240874630) (lf 11879702701) (lf 15101272279) (lf 3318163)) (node (lf 7600842271574581174406) (lf 16980091067) (lf 1089997568963535010) (lf 131951999451166)) (node (lf 14698143899) (lf 14564270217) (lf 1657386792259289136) (lf 16107044931)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 1139548160517701820) (lf 8486322024707295297670))) (node (node (lf 11342585993) (lf 63225878470707) (lf 1558296054712582170) (lf 3539307)) (node (lf 936845489248256140) (lf 12819226783) (lf 127558852821158) (lf 16107462768)) (node (lf 120958896783500) (lf 129206509461643) (lf 1126034063570518226) (lf 15369683030)) (node (lf 32438747504683) (lf 133605361361107) (lf 3244301) (lf 32438747504683))) (node (node (lf 1155085) (lf 12685058227) (lf 68725987057749) (lf 3473789)) (node (lf 1482901) (lf 1745097) (lf 59930564976683) (lf 133052584837166)) (node (lf 811043) (lf 14832738445) (lf 942183) (lf 128657893703776)) (node (lf 4094042157) (lf 16443416787) (lf 3359023) (lf 4094042157))) (node (node (lf 43433863667727) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 128652524994576)) (node (lf 118209782145159) (lf 127008023044231) (lf 68726792478765) (lf 113262180548666)) (node (lf 1368103) (lf 62128917192783) (lf 16980599003) (lf 138554169589866)) (node (lf 1360112928808026126) (lf 119311441649815) (lf 3195205) (lf 1360112928808026126)))) (node (node (node (lf 10134560903) (lf 132503030849681) (lf 15101272277) (lf 3490145)) (node (lf 82209907429036952849072140) (lf 16980091053) (lf 893029) (lf 11678277678)) (node (lf 14698111115) (lf 58829174317131) (lf 132506990739632) (lf 119860592590926)) (node (lf 7046766631) (lf 132506252353737) (lf 3187075) (lf 7046766631))) (node (node (lf 1812045835) (lf 133603213615283) (lf 138003542139083) (lf 3482023)) (node (lf 1812127763) (lf 12752224432) (lf 13282128667113555558440) (lf 100067235512366)) (node (lf 1288047087694594070) (lf 1053962173263995018) (lf 1126033512673722546) (lf 133055269191766)) (node (lf 58827026554891) (lf 120410953375891) (lf 3522833) (lf 58827026554891))) (node (node (lf 11610988683) (lf 1499191) (lf 15101305051) (lf 86871082516496)) (node (lf 47832447049751) (lf 1876181) (lf 1630361895557480490) (lf 113261912113206)) (node (lf 1859747) (lf 1504246261309063238) (lf 843831) (lf 15435874405)) (node (lf 12684992683) (lf 16443482325) (lf 3506479) (lf 12684992683))) (node (node (lf 113809185431687) (lf 103916399648939) (lf 12986944727638820388896) (lf 10940039198)) (node (lf 10067542152) (lf 5973286983) (lf 139104127639757) (lf 15369453626)) (node (lf 56628540203047) (lf 53331750395921) (lf 16846315707) (lf 56628540203047)) (node (lf 105015105904807) (lf 118761685926038) (lf 3359055) (lf 105015105904807))))) (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 53332287348809) (lf 3162451)) (node (lf 113811198697611) (lf 9224227824150619963546) (lf 15101296856) (lf 113260301500446)) (node (lf 1269787) (lf 14564270279) (lf 8855504637150434525356) (lf 138550948364346)) (node (lf 127005875314855) (lf 132505178595533) (lf 1711436585663037532) (lf 127005875314855))) (node (node (lf 11208417415) (lf 16174686377) (lf 1843417) (lf 3342691)) (node (lf 114910844559503) (lf 1564855) (lf 2007269) (lf 14362001443)) (node (lf 12684845205) (lf 129206509478091) (lf 138005152948435) (lf 128656685744206)) (node (lf 11342766217) (lf 8855446076609906966672) (lf 3449251) (lf 11342766217))) (node (node (lf 10403045515) (lf 133603213598867) (lf 1126020867820241050) (lf 3162487)) (node (lf 10403111059) (lf 680003) (lf 15638257833) (lf 119858445107246)) (node (lf 105014031999119) (lf 14832738507) (lf 16443662517) (lf 126458467762266)) (node (lf 129204227498123) (lf 1089990970819895442) (lf 3522847) (lf 129204227498123))) (node (node (lf 1171471) (lf 104465887019174) (lf 16980353243) (lf 9664225296)) (node (lf 14429708439) (lf 127007486189767) (lf 1126029664986939562) (lf 15369420854)) (node (lf 1417385) (lf 114912858267791) (lf 1999080) (lf 16242221170)) (node (lf 15906349229) (lf 5973401671) (lf 3391803) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 62125695688745) (lf 14564384981) (lf 3473755)) (node (lf 6420178585566483398790) (lf 68723570860077) (lf 106994141352965631956762658) (lf 15369224222)) (node (lf 10671579283) (lf 15638077641) (lf 1657386792527921232) (lf 15033172035)) (node (lf 6715398561535624495238) (lf 114912858284177) (lf 1139548161054703836) (lf 6715398561535624495238))) (node (node (lf 9731907719) (lf 1466419) (lf 50033349713947) (lf 3391851)) (node (lf 792713258540826760) (lf 12819325103) (lf 128108608643239) (lf 15033720928)) (node (lf 103364428988556) (lf 129206375243915) (lf 134706483585203) (lf 119861129461846)) (node (lf 15637749897) (lf 102158438002440724053245970) (lf 3383707) (lf 15637749897))) (node (node (lf 13624369291) (lf 1482805) (lf 53332555817045) (lf 3375485)) (node (lf 14161240211) (lf 696393) (lf 15638012073) (lf 126455514972206)) (node (lf 53328528793617) (lf 15906513101) (lf 16980549813) (lf 138553095848026)) (node (lf 6862972516324592599178) (lf 7852466261) (lf 3211559) (lf 6862972516324592599178))) (node (node (lf 43433863553039) (lf 855784546461073558) (lf 15101305037) (lf 123154966773776)) (node (lf 118209782145171) (lf 127008023109831) (lf 68727060930667) (lf 133053121708086)) (node (lf 1876141) (lf 114363102445710) (lf 16376463576) (lf 133056342933606)) (node (lf 1360113478899417126) (lf 5839052823) (lf 3350935) (lf 1360113478899417126)))) (node (node (node (lf 2617319431) (lf 11879702697) (lf 14564384969) (lf 3375457)) (node (lf 1187857) (lf 1548469) (lf 1089999767986790562) (lf 133051511095326)) (node (lf 12550627475) (lf 15638012041) (lf 132507057856689) (lf 16241279043)) (node (lf 1384489) (lf 132506252353741) (lf 2056383) (lf 1384489))) (node (node (lf 13490266249) (lf 92487031301390908245950482) (lf 1558295504352788506) (lf 3375473)) (node (lf 936845489248256136) (lf 12819341489) (lf 127558852591782) (lf 16241279011)) (node (lf 990895282450497676) (lf 129207314768011) (lf 1126034063570518194) (lf 126458199326806)) (node (lf 58827026571307) (lf 120410819158163) (lf 3326221) (lf 58827026571307))) (node (node (lf 1207006484530044938) (lf 16443154611) (lf 68725987057741) (lf 3506557)) (node (lf 1745045) (lf 1876169) (lf 1630362445917470794) (lf 138550143057966)) (node (lf 1368227) (lf 15906480269) (lf 942167) (lf 131956428636256)) (node (lf 7315234829) (lf 14295916693) (lf 3408175) (lf 7315234829))) (node (node (lf 87420906365067) (lf 1414163272303001626) (lf 53332555800657) (lf 131951059927056)) (node (lf 7896026205551422750854) (lf 963883583378350214) (lf 139104396091627) (lf 117660227125306)) (node (lf 30239724216359) (lf 53331750412305) (lf 16980598971) (lf 133057014022256)) (node (lf 105015240155307) (lf 118211661586583) (lf 3293509) (lf 105015240155307)))) (node (node (node (lf 13355786375) (lf 11879686289) (lf 15101272277) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 2072765) (lf 958565) (lf 12214255651)) (node (lf 14698373275) (lf 58829979639883) (lf 132506990543024) (lf 123159127523406)) (node (lf 7046832169) (lf 123709085524113) (lf 3195139) (lf 7046832169))) (node (node (lf 9597722763) (lf 133602810945683) (lf 138003407855819) (lf 3506545)) (node (lf 5570453523) (lf 1556656) (lf 16175145191) (lf 102266258800686)) (node (lf 1288047087694594062) (lf 1679437) (lf 2007157) (lf 138552827412566)) (node (lf 102816082665643) (lf 133605092909203) (lf 3359007) (lf 102816082665643))) (node (node (lf 11611021453) (lf 3691405351) (lf 139103053766869) (lf 10939924496)) (node (lf 10671546515) (lf 125358554317000) (lf 130307900334283) (lf 117659958689846)) (node (lf 10773348927599370633250) (lf 1504246261309063182) (lf 712759) (lf 15436914790)) (node (lf 15906218155) (lf 16443416725) (lf 3522863) (lf 15906218155))) (node (node (lf 96217938927759) (lf 105015911276715) (lf 1585320401323098144) (lf 95668115193886)) (node (lf 118757323341960) (lf 5973352521) (lf 139104127639725) (lf 126456320278586)) (node (lf 56628003266567) (lf 62128917192777) (lf 16846250203) (lf 56628003266567)) (node (lf 855780697969082534) (lf 118761685827734) (lf 3408207) (lf 855780697969082534))))) (node (node (node (node (lf 1138823) (lf 26941189365777) (lf 1549287205854937160) (lf 3211609)) (node (lf 113810124955783) (lf 9224218816401005428890) (lf 15101296848) (lf 117658348077086)) (node (lf 32437673615379) (lf 15638012103) (lf 9298226494919463764140) (lf 13825065027)) (node (lf 127005875364007) (lf 114912858316945) (lf 1711436585663037500) (lf 127005875364007))) (node (node (lf 13355901063) (lf 132503030800529) (lf 1777865) (lf 3211625)) (node (lf 97316510998665) (lf 1564847) (lf 1892455) (lf 14362632278)) (node (lf 14832607387) (lf 113813212455051) (lf 138005152948403) (lf 131955220676686)) (node (lf 15637749927) (lf 8855446076609906933904) (lf 3482023) (lf 15637749927))) (node (node (lf 11476787339) (lf 6863008549520194945170) (lf 1126020867820175514) (lf 3252619)) (node (lf 12013723795) (lf 811075) (lf 128108608430249) (lf 123156980039726)) (node (lf 104464276209814) (lf 15906480331) (lf 139104664576213) (lf 128657491050586)) (node (lf 102816082649227) (lf 1089990970954113170) (lf 3178789) (lf 102816082649227))) (node (node (lf 17043571204103) (lf 104465887019158) (lf 139103322218709) (lf 113259361976336)) (node (lf 14429642887) (lf 113812943986823) (lf 9224435015574619766954) (lf 126456051843126)) (node (lf 1482921) (lf 114363102478534) (lf 1999064) (lf 16913309820)) (node (lf 15906218125) (lf 5973401623) (lf 3473723) (lf 15906218125)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 123709622509769) (lf 3490139)) (node (lf 7600842263877932630150) (lf 1548475) (lf 133606435250403) (lf 126454441230366)) (node (lf 10671579275) (lf 14027399305) (lf 1657386792527921200) (lf 15435874371)) (node (lf 8486285992611741450374) (lf 132506252353743) (lf 1139548161054703804) (lf 8486285992611741450374))) (node (node (lf 11342520455) (lf 32439284441139) (lf 1558296054712647754) (lf 3457387)) (node (lf 936828446616682632) (lf 12819292335) (lf 128108608413863) (lf 15436374118)) (node (lf 120956615032972) (lf 129207314800843) (lf 138005018599635) (lf 123159664394326)) (node (lf 1044931881915957384) (lf 120410953392339) (lf 3211529) (lf 1044931881915957384))) (node (node (lf 13624500363) (lf 4094074931) (lf 53332555817037) (lf 3391869)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 128654538260526)) (node (lf 319523) (lf 14027432077) (lf 16443416757) (lf 15369764960)) (node (lf 8633913991695816810658) (lf 14564368595) (lf 3309863) (lf 8633913991695816810658))) (node (node (lf 25840603750411) (lf 1531963) (lf 16980353237) (lf 15369109520)) (node (lf 118208171532423) (lf 118211393151111) (lf 62129722712141) (lf 138550679928886)) (node (lf 1876149) (lf 113813011087502) (lf 16980599027) (lf 138553901154406)) (node (lf 1360113478899417102) (lf 119311441748167) (lf 3547567) (lf 1360113478899417102)))) (node (node (node (lf 2617434119) (lf 11879702673) (lf 14564384969) (lf 3408225)) (node (lf 26940249612303) (lf 16980091061) (lf 827491) (lf 138549069316126)) (node (lf 14698111123) (lf 8560262142083443769480) (lf 132506789224625) (lf 16912449603)) (node (lf 3288670247) (lf 123709085556881) (lf 2048190) (lf 3288670247))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 138003542139091) (lf 3408241)) (node (lf 936845489248239752) (lf 12752224432) (lf 127008761233574) (lf 16241680498)) (node (lf 120958896734348) (lf 981897982156300426) (lf 1126034063570387122) (lf 128657222615126)) (node (lf 58827831877675) (lf 133604958691475) (lf 3457297) (lf 58827831877675))) (node (node (lf 9731940491) (lf 16443220149) (lf 123709890978005) (lf 3539325)) (node (lf 1237015) (lf 1745101) (lf 1630362445917470762) (lf 102266795671606)) (node (lf 1400995) (lf 8707854109071898132620) (lf 942135) (lf 133055940280416)) (node (lf 90673421238059478307651596) (lf 14832836821) (lf 3440943) (lf 90673421238059478307651596))) (node (node (lf 113809185431691) (lf 1414163272302936090) (lf 53332555735073) (lf 133050571571216)) (node (lf 10134659209) (lf 1035941177416278150) (lf 132507057873101) (lf 119859250413626)) (node (lf 56628003282983) (lf 62127843434513) (lf 16846315755) (lf 138554572243056)) (node (lf 97318524510351) (lf 118761685926086) (lf 3342661) (lf 97318524510351)))) (node (node (node (lf 10134610055) (lf 16174686381) (lf 1777877) (lf 3539297)) (node (lf 97316511015053) (lf 16980091061) (lf 1876195) (lf 12215148598)) (node (lf 120407194820755) (lf 58829979607051) (lf 132506722107568) (lf 13825253454)) (node (lf 7046897705) (lf 132505178546321) (lf 3293443) (lf 7046897705))) (node (node (lf 10403029131) (lf 102816619585683) (lf 120410684874907) (lf 3539313)) (node (lf 10134659219) (lf 1540272) (lf 132506789404873) (lf 11677491246)) (node (lf 1288047087694561294) (lf 6241755211) (lf 13724904574675183108148) (lf 123159932829786)) (node (lf 96218878664843) (lf 133605361344659) (lf 3408159) (lf 96218878664843))) (node (node (lf 13758505101) (lf 3691405335) (lf 14832853205) (lf 95667175669776)) (node (lf 14429642899) (lf 1630279) (lf 1126029664987136202) (lf 119858981978166)) (node (lf 1384611) (lf 1504246261309030414) (lf 1684408939645157430) (lf 15705350250)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3162419) (lf 12685025453))) (node (node (lf 113810124972175) (lf 7010609527555859234970) (lf 1585320401323032608) (lf 100066161770526)) (node (lf 14496743572) (lf 7047159881) (lf 130307900154029) (lf 128655343566906)) (node (lf 88859811120682653817520134) (lf 53331750363153) (lf 16846250171) (lf 88859811120682653817520134)) (node (lf 855780697969082510) (lf 118211594469526) (lf 3457359) (lf 855780697969082510))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a3bcc3b907ed 0xd6a3bdc66d041e 0xc2c16e477d86e6 0xdbc181836a8eff) (w 0x1e0e03481ee8f03 0x2322dec6590b79 0xe1c1b54785808e 0x1e2608586f88f0f)) (q (w 0xb723c5c48f0961 0x19642e9478d882e 0x1e3e2de86148ba7 0x19642f14791827e) (w 0x1dac1c086708bc7 0x1a4c1c0865a8f27 0x1e5e19784408f2b 0x1dfa3ccc01f06d9))) (q (q (w 0x1e761b6879b8686 0xb723cfc6590c69 0xb723d0c387071a 0x16ac2e247a3864e) (w 0x16e630e85b88b8b 0x14a426f47a58c7a 0x1ea62e986348f4f 0x1eae2ec863b0b81)) (q (w 0xff23d6c0e10295 0x42c09e47af81ce 0x1e763ce836e8f63 0x4a3d9c1b903dd) (w 0x177a3dac159048a 0x57411a85c70c92 0x147c1a6851a846b 0xc0c18583fc8bbf)))) (q (q (q (w 0x1ee63d5813c8f6f 0x1eee0ed81dd0b1d 0x1e6a3dec4f50a31 0x1214243879b879e) (w 0x15aa3dfc447088a 0x150429b47c18832 0x1f1621184888f87 0x51a1c7c38f0911)) (q (w 0x3940a547c78552 0xaa4153867c8f93 0x1f3607281468f97 0x1b723e7c67d0d86) (w 0x1f460a380e301ca 0x4a3e9c08b0291 0x20400947d58d4e 0x1f6635d869f0faf))) (q (q (w 0x1f5e35c87d70da9 0x17fa3edc61d0c35 0x10942b645ff8c76 0xaf22b6c4a1094a) (w 0xe6c24447dd844a 0x180630e86008fbf 0x16942f047e18bb6 0x17863c7847e8b4b)) (q (w 0x1f8e08b811b0025 0x18543f2c6590c11 0x1fa62d485e88fcf 0x16fc2f2c6510bc9) (w 0x1fa63f4860e8fd7 0x1f8e35087e30ded 0x464355c6ab0025 0x4563f1811d022a))))) (q (q (q (q (w 0x4a3f1c7e50c99 0x1ab400947ed8d72 0x1a8635080128d5b 0x172c16785a30bed) (w 0x1fc617683668fdf 0x119e235846705b9 0x15cc2308323088d 0x1e36206878c88d7)) (q (w 0x17623e9c2b30fa5 0xe0c16e45d98b4e 0x144c2d5863e8707 0x19fc2ae86868fe7) (w 0x1a7e34f80128feb 0x17723fbc0e301f5 0x6fc0ff47f98b56 0x1ff610982ba8ff7))) (q (q (w 0x118416e47ff8536 0x193e328864e9003 0x159a2d4c5a90b85 0x69c0b845c38832) (w 0x201604181489007 0x5c2403c21302e1 0xb3a353c7330d4e 0x12942c748098be2)) (q (w 0x1ae40b8480b8946 0x168c2e546b98ece 0x2040a445a382ba 0x172e2a085668103) (w 0x200a403c215100d 0x159c2b584a50a8a 0x564136480382aa 0x150429a480d82aa)))) (q (q (q (w 0x204624784e0901f 0x17ea409c5730b2d 0x205e30a88158cb2 0x1dda40cc6510c15) (w 0xdb240dc76f097a 0x15042b1481d85c6 0x20862ff85c0903f 0x208e39c84bd0e69)) (q (w 0x15ac12b81ab02e1 0xaea412c1df0ace 0x5641324827843e 0x15b4412882982aa) (w 0xa9415c82bd084a 0xd9c024808c8adb 0x94c132482586da 0x20a40c388071057))) (q (q (w 0xcc42204807854a 0x20b634d80129053 0x4a406c80d0025 0x71c0ff46a38d46) (w 0x1eac09f482f810a 0x5540c7483183e2 0x15642a9873a831f 0x128425285649067)) (q (w 0xc2c188851e906b 0x169e2d38638906f 0x18e60ed81e509c9 0x20e6251834d0a11) (w 0x20ee16982d70751 0xdb241ec6590c55 0x11c056483f85e2 0x1e7c31548418082)))))) (q (q (q (q (q (w 0x210e1d783f88c57 0x141a422c37106d9 0x19242cc48478946 0x21260ae80050b8e) (w 0x3ea425c1b903e5 0xc4c01b484d8142 0x166c2cc8004909f 0x166e18182f88b33)) (q (w 0x18da428c1130291 0x9c1b648538c9e 0xdbc2cd836a90ab 0x215e0ec81d08b37) (w 0x17aa42cc38b05b9 0x3240a345ab8b56 0x56c24f84928bd7 0x216e2f1864c8927))) (q (q (w 0x13a242ec32f06dd 0x17ea42fc0470092 0x13d42c645fb8f3e 0x117622e88008f3f) (w 0xfe63c680df07f1 0x7fa400c63b0c5d 0x8cc13a48618346 0x21960dc84d890c7)) (q (w 0x7ba316c6510c59 0x192430248678f52 0x22c41646058be2 0x21c3d64869810e) (w 0x21b6276858a90d7 0x21be2bc83b90891 0xdba438c4ed0a21 0x116416e487385da)))) (q (q (q (w 0x9401483fe90eb 0x21e61eb82dc90ef 0x21ee1a587b707f6 0xb7243ec2e306cd) (w 0x80a204c409081e 0xbbc1ff440f8566 0x22061e882dc90ff 0x158a22bc45710e9)) (q (w 0x220e25c88758a7a 0xe0a442c1ab0ad5 0x22c1b743838712 0x17763f985dc910f) (w 0xaf23f9c2050579 0x22260b3816b0456 0x16b62d6864d0b15 0x2122445c2530571))) (q (q (w 0x4a446c22f0462 0xe6c16e415f82be 0x224618682dc911f 0x1212449c0750291) (w 0xe0a44ac4890696 0x1224242889788d2 0x226e20e83829133 0x52444ec0c50295)) (q (w 0x1fbe3f7815c913f 0x1efa450c1df0571 0xf642c647bf88b6 0x124624f84909147) (w 0x1202452c30505e9 0x187431e48a78702 0x22ae1dc83fa9153 0x14ca3d7c78d0f5d))))) (q (q (q (q (w 0xecc22288ad87b6 0x22c61978366915f 0x22ce1ff830507f5 0x22d635d80690cc1) (w 0x11f245bc21703fd 0xd1422248b98f1e 0x19442df48bb8892 0x22f61cb84868ca3)) (q (w 0x22fe18683030969 0x1822283c3510a0d 0x11e22d6c42f0b5a 0x23061b9835d102e) (w 0x147a461c4ed09a9 0x42c09d48c5897a 0x182e328860a918f 0x19460858433118e))) (q (q (w 0x108e211841d05b9 0x141a447c395111d 0x232628f851903c6 0x18be317863b0c19) (w 0x232e18e84db085e 0x20dc28d850305b9 0x15f42bb83c4919b 0x23463c78480919f)) (q (w 0x1ac1ba88d3827a 0x235e155859691ab 0xebc19b48d98af6 0x15bc2c648db85ba) (w 0x237e17683fe91bb 0x80a470c4510865 0x1141b5486190c2 0x1f9c23e48e3809a)))) (q (q (q (w 0x22a430d47e78862 0x23961dc86c49153 0x4ea473c3070ad5 0xdcc28648e991a2) (w 0x23b611182bc91d7 0x14ca477c1a3031d 0xa3c15c48f18a86 0x17de2fb82ce91e7)) (q (w 0x23c2016c02d01f5 0x1f2c2cb48f5891e 0x23e6151859691ef 0x159a47dc065027d) (w 0x23fe2a188fd883e 0xa12480c41b0acd 0x132c2b249038546 0x1ed60e587b4920b))) (q (q (w 0x241e123800d0399 0xfea484c78f0275 0xd9a485c3f7004e 0xa942cb490d86e2) (w 0xdac0118366921f 0x244e2a185669223 0x21fc177801f06dd 0x245e15286ba922b)) (q (w 0x11e248cc2a90b2d 0x1aea48dc50d1152 0xbdc1fb491d8ab6 0x2cc32f491f9216) (w 0x25e0328097040a 0x4d2490c5590d85 0x1b32061c0cb0186 0x244417c4923923a))))))) (q (q (q (q (q (q (w 0x243c491492586ce 0x249e15282669247 0xaf2494c5771245 0xa2415c492b8356) (w 0x24be2088566925b 0x63a498c4110905 0x24ce1328267004a 0xa40c287b5120d)) (q (w 0x5c426284b10966 0x14cc29d84e904aa 0xd1c27f8929091e 0x1b2c34d88ff05ba) (w 0xf4c2b349078aee 0x197c0a6867c926b 0x24e62ac86cc926f 0xd34241493b8d86))) (q (q (w 0xec420882dd06a2 0x188432485f0927b 0x14f42b345f1859e 0xaf24a0c585127f) (w 0x21d42c249438452 0x12c430e83ef0caa 0x246c23c84b90c36 0x1fc422886c106e6)) (q (w 0xd1c27d834d0daa 0xec41dc82dd0d8a 0x123c48384eb0d96 0x15dc48748759252) (w 0x1b0c2ae86bb128b 0x12dc013826c928f 0x7340c582ab0482 0x13a4223804b0026)))) (q (q (q (w 0xb741a3835109fe 0x123c2bb83b3077e 0x1b4443a894684db 0x21d6262856a8557) (w 0x5c24a4c5450acd 0xf4c2a282dd09fe 0x1aea4a5c8750ace 0xee413686c30aba)) (q (w 0x24a448386cb0d36 0xaac200894a84db 0x24a448386cb0d36 0x340e684e88557) (w 0xb741e0834709fe 0x25341e7894a929b 0x1b0c2ae86bb11b2 0x9b415586c7127a))) (q (q (w 0x241c2bb86cb0d36 0x12ca136c929091e 0x14d2155c4c5030a 0x161249ec5450472) (w 0xbd24a5c50d10a6 0x253625884b30052 0x158a4a7c2f1096d 0xf3c1e98951897a)) (q (w 0x1b2c13684f705ba 0x1f2a136c929120e 0x106448f49078216 0x9e408588f692a7) (w 0x8d405e843092ab 0xa341458271032a 0x14f42a2858902e2 0x18244aa822d0a6e))))) (q (q (q (q (w 0x187432c85e90caa 0x114423c861b0c2a 0x1b2c364869b0d32 0x150446e46098a42) (w 0x1b542ad86088c37 0xdac1b8834b0c36 0x72c0e280470d7a 0x15dc19284e50362)) (q (w 0x7340b2818e8c13 0x90c07688d904d2 0x1a6c3048013123a 0x24542bb84e50d9a) (w 0x185423f4269864a 0x19560a688f68c13 0x3a448e46598cbe 0x9b4134840107f6))) (q (q (w 0x1b2c16e89530d9a 0xca4231844084d3 0xb742bb82690d8a 0xe0c24442698d96) (w 0x9a43638411123e 0x42c13c42698d96 0x1f2a47bc6bd0d37 0x10942424915829a)) (q (w 0x1b34134892092a7 0x24862bb859684d3 0x15ac4aac1a7099d 0x2566225895292af) (w 0xb3a4adc10b0865 0x122c29945f58bea 0xd7440b847e92bb 0xb3a4b0c06b12bf)))) (q (q (q (w 0x23fc13446058c0a 0x486090844884d3 0x8b40d8827d11ed 0x3541ef48f78f96) (w 0x137c027833687bf 0x163436a48ff89c2 0x1aea4b1c44b08a2 0xa2415b496581b6)) (q (w 0xa0e147828292cf 0x24c424185611299 0xb741a283250686 0x137c29986cb11e2) (w 0x9b42bb8269091e 0x183c48388e092d3 0x23dc35e85e90c3a 0xbb41fb45e984fa))) (q (q (w 0x9a42bb88f48c1f 0x1b542f485968c3b 0x17a629d85330a82 0x1b1242dc85b0b11) (w 0x187416e83290bd2 0xc6436589690d8e 0x9a4408848f09be 0x1462134c26d0aee)) (q (w 0x1ac09e45e9897a 0x12460ad84908c3b 0x632125c1590495 0x5540c9418d82aa) (w 0x154625285508327 0x92224ac15b0929 0x55c0e6424982b2 0x73e0ab81ce839b)))))) (q (q (q (q (q (w 0x6420e8c15703a1 0x564123419182aa 0x14162518504848f 0x1422267c4a1099d) (w 0x20c43445098946 0x215e0ab885690d3 0xc82408c5771021 0x126425d43218586)) (q (w 0x127624e853e8933 0x5fa1d6c2c50759 0x54c246417f829e 0x12362bc88ae82a7) (w 0x121211ac1510469 0x167c00244bb88d2 0x167e2d080048a7f 0x572002c59d0009))) (q (q (w 0x17240ae459d8b8e 0x75e2e881d682bb 0x157a167c5f3059d 0x18ec2db455f8c8a) (w 0x16de2f785ba8b43 0x157a2ddc6490c41 0x192c002455f8c92 0x576325815c800b)) (q (w 0x16c2167c64b059d 0x184c2fc45b18c8e 0x14fe309853e8b8f 0x16d22e4c6130be9) (w 0x17b42cf45b58bda 0x5560aa80128b3f 0x4a0b1c1630025 0x55c009415b82b6)))) (q (q (q (w 0x5660ac801282af 0x4a0b0c1610025 0x1abc00945d18cf6 0x17be35b80128bdb) (w 0x4a2f9c6b30025 0x197400945f58d62 0x2e00581708027 0x5c2007c00f02e1)) (q (w 0xb1c0a940118022 0x127c24a4153892e 0x1256156882e82e3 0x23522fcc57d0f2d) (w 0x11c4164613829a 0x62c123462186d6 0x191640c85fc8c77 0x150c365890105b9))) (q (q (w 0x562323c6cb05ba 0x191a324c00f0016 0x1472323c425112a 0xf44456464b86a2) (w 0x14d41e9853a8cbb 0x1abe410813c8cf7 0xcea358c13d0cf9 0x78c42346b38092)) (q (w 0x141235bc5190a3e 0x12123cbc59103ca 0x150c4a8482f883a 0x22be01e812e915b) (w 0xaea46ac10f0292 0xec430748f58532 0x2406178882c91ef 0x257220ec41d0975))))) (q (q (q (q (w 0x3241e049078756 0x25a625e88c892bb 0x14ea4b5c0cf0781 0x11b445e496d8916) (w 0x44005882c917b 0xeac29b496f801e 0x1abe357835c92e3 0x25b24b9c06b06ee)) (q (w 0x25924b6c22d0756 0x20b24b2c7cb054a 0x11024bac0ed01e6 0x15e449883b90686) (w 0x25a4368445988b2 0x25e6102896692ef 0x25ee276831d0b59 0x1b2c4bec46905b9))) (q (q (w 0x2606305843092ff 0x17ee28685fb06b5 0x19f24c1c8690291 0x77428449858276) (w 0x137c4c4c4e9130f 0x263606b83fc9317 0x20b24c7c02102a9 0x1e40a549918092)) (q (w 0x314026882c9327 0xfec4858441088a 0x20b24cbc3af132b 0x10fe21f88e31222) (w 0x8aa4ccc29d0261 0x266e15e82b903be 0x15aa4cec64f0b0d 0x25fc242499f897a)))) (q (q (q (w 0x106e36582dd0836 0x159a4bfc4ed0a19 0x1e5c2c649a18a96 0xcbc4c5454b8a96) (w 0x1e5e1d583fa8b1b 0xffa4c5c53d1295 0x50433e49a38046 0x25be365896e934b)) (q (w 0x1406280847111b9 0xfea1d6c6050759 0x11c416e460581ca 0xa742c9847188de) (w 0xc6421749a78d96 0x9a424783ab09be 0x151c1d883de9353 0x26ae0d6810087bf))) (q (q (w 0xfda451c3d71145 0x26b621782df0756 0xff41fb80c90789 0xba425f84b0935f) (w 0x4141d584309363 0x19f43e587cf0c0a 0x94074818c8f9f 0x26d617484b09367)) (q (w 0x137a4dbc2290a3d 0xecc13449b9891e 0x137a4ddc6cb05ba 0x20b24dec4f70652) (w 0x110422383bb0236 0x270614a800e937f 0x26562bc83b91329 0x26ea4e1c5a30c51)))))))) (q (q (q (q (q (q (q (w 0x46c43749bb8652 0x1e2c18883f6938b 0x27124e3c26905d2 0xb4428449c5866a) (w 0x26e4274826d03ba 0xbac25b49c9891e 0x273629e85349397 0x272e416818b1395)) (q (w 0x12ca4e7c48f0486 0xa124e8c4b7060e 0x23fa4e9c2a30522 0x275624789b9068a) (w 0x4ea4ebc2f307f9 0xc443de49d98bc2 0x223c24347bd8616 0xcdc00683c093b7))) (q (q (w 0xae40958102866f 0xb4c18189ae93bb 0xb4c17489ae93bf 0xb4425f86b693c3) (w 0x273624589cc897f 0xb724c0c9810275 0x261a4f1c46308be 0x261e26f84e906a2)) (q (w 0x1b324f2c0ef13ad 0xa40c649e78aa6 0x12024f4c4b30962 0xdcc4bb49eb8802) (w 0xff24bbc6cb06e2 0x137a4f6c2e9082a 0x15f44de49ef89ee 0x27c626482dc937b)))) (q (q (q (w 0x13a427f804b0399 0x130c25849f389be 0x26d626189b493eb 0x11e24fbc57d0b2d) (w 0x2532229c4530806 0xb724fcc4b1060a 0x1dfa4fdc427083e 0x15aa3bfc3d70696)) (q (w 0x243c35d49fd8986 0x155420c86c293ff 0xff4257826a9403 0x1aec07482a50ad6) (w 0x1b4c2aa86c30aae 0x281608b84449407 0x26fc195882d0776 0x28262aa86c2940f))) (q (q (w 0x279c3698a011405 0xa7415f4a018da6 0x282e150896e9407 0x15aa503ca0705b9) (w 0x12e42584a0d861a 0x1b4c2ab89fe941f 0xfdc16f877c9423 0x1432216c3ab085a)) (q (w 0x18642d385851106 0x159a441c6170c9e 0x15543694a138a9e 0x13f41508592942b) (w 0x132c2b54a178ae2 0xb4c16b841a9433 0x133c0b385508837 0xa7e14f8a0a9437))))) (q (q (q (q (w 0x10b6219842d085d 0x261606b80f11309 0x11e246bc57f11ad 0x1b4440c83730c2e) (w 0x9b42bb84bd1352 0x15dc2288a0b9246 0x1b3250ec3110802 0xca436185591372)) (q (w 0xb7450e86c50772 0xc44134826d079e 0x9a250ec5770d96 0x123c18289f907de) (w 0x280450e89290f16 0x25c23f4a1d86b2 0x169c30b835d0a26 0x20641a483430bfe))) (q (q (w 0xdcc18c88ff0c1a 0x1b444e4826d1352 0xd6424784bd0986 0x1b5422884290aee) (w 0xc1c1fb40978972 0x25c4944a1f84d2 0x21d44f440979402 0x287404b856a9443)) (q (w 0xee450f40978daa 0x130c4dd89c8943f 0x1b0c2ac86cd097a 0x24724ddc577143e) (w 0x271c1fd86cd12ea 0x15aa4bac3b9138a 0x287404b86c51376 0x25e50086c70daa)))) (q (q (q (w 0xc4413689631415 0x15042b284010aee 0x258e2a086c70ace 0x1b2c136845d0c35) (w 0x10543c5893a9377 0x24ea505c3050622 0x282c2b18a1f0986 0x15044b186c51376)) (q (w 0x246a04bca01012e 0x24ea48dc37309da 0x246c3688419097a 0x114420086cf0972) (w 0x280429185649237 0x258e18584be9277 0x157435d893b121d 0x1564366891b13f2))) (q (q (w 0x25c36a84190d86 0x164248dc3590d8e 0x10ba14fc44b053e 0x20543f2877d07d2) (w 0xfa61b984790c2a 0x12f426286d1053e 0x1b0c2b285590d9a 0x246c2a0856f0832)) (q (w 0xc743638a010802 0x10b214fc0970d9e 0x143431a88150fca 0x114418e837309da) (w 0x1df62928566885b 0x13244918359123e 0x280421686d1097a 0x11fa216c4b90d9e)))))) (q (q (q (q (q (w 0x10b42b5491b9152 0xf942fd442d8daa 0x1b441b984ed07d2 0x114418e84b9097a) (w 0x1b0c2b585590d9a 0x172c36786d5085a 0x25c3638a01053e 0x12741668498853f)) (q (w 0xd441a38440859b 0x10b6230861a87d3 0x1aec5008579121d 0x1b1420c86c30aba) (w 0x17c40a94461853e 0x13b42fd88c305c2 0x17c6152826a85c3 0x4da2fdc7db0c61))) (q (q (w 0xfa43c6493b83c2 0x262a4ddc5790772 0x12ac368853309da 0xc1c48f8977097a) (w 0x1b5436783590972 0xb724bbc3f70896 0x25dc2b5498b8696 0x25de2bc89950772)) (q (w 0xdcc25c893f1295 0x24fe25e86d109da 0x112c505c5790881 0x24fc22a82e10632) (w 0x280429086bf0d92 0x1f6c2298635107a 0x12e4276850d0c7a 0x1b3425e86d106e6)))) (q (q (q (w 0x114e152826485c3 0x4cc08d882d0316 0x14f429685870512 0x25bc22580610ace) (w 0x193c2628949127e 0xecc16e83bf0c6e 0x13b428686cb0986 0x12f436883730972)) (q (w 0x15ac3668a0105c2 0x1b0c2ac855d0d76 0x1b3c36a8a0112ee 0xa7c36284610b96) (w 0x25e3638a01012e 0x10b214fc37312fd 0xafa170c78d1376 0x25ac29a442d840a))) (q (q (w 0xc343e244558a66 0x118650080970c8e 0x15aa31ec48f1369 0x2804323842108c2) (w 0x1fc0a44097812e 0x414085867d08c3 0x24fe27b82dc8c8f 0x24924b5c2ed0961)) (q (w 0x17e2492c367060a 0x21a43584977879e 0xc9416e46b180ca 0xbb449a89ae9377) (w 0x154c36186cd0c1e 0x73250ec6d30aaa 0x4340a34a1f83ba 0x1e641fe4a2381d6))))) (q (q (q (q (w 0x1dc1b7479985de 0xff44d984b6944b 0x26ce176896b098a 0x289e03d80771059) (w 0x12e425e897f0da1 0xaf405081009453 0xf4c2fc40a19336 0x152c16e4a2b87b6)) (q (w 0x28b618685628a97 0x1fc43cc899106d9 0x414358499185da 0x28c64f18446945f) (w 0xbb44c880c907f9 0xb8c4d749918c1e 0x11c1b54a3385a6 0x28de19984e9146b))) (q (q (w 0x27ba4bbc3d712ed 0xeec51749ef864a 0x28e619785f9088e 0x111c21fc0cd087d) (w 0x237a51dc32f0bf2 0x20b40c683af01da 0xc8c198802105ba 0x26443f8836d0622)) (q (w 0x28f60d382ed0d96 0x119451fc29d0b21 0x260e06e89829483 0x15dc31e826d1351) (w 0x1b342ad89169353 0x165c30a87e51352 0x105413449178aee 0x1b124bac9750772)))) (q (q (q (w 0x245e5008975122e 0x23964e389a911c9 0xeac13489cf0a75 0xcbc19986c5085e) (w 0x1aec24789c90632 0x15dc2ac855d0d9a 0x1b0448b86c312eb 0x18543f28a01012e)) (q (w 0x26a618c836a922f 0x24a2134c2e304d1 0x1b0450084191322 0x245c23c8371012e) (w 0xedc16e49178d8e 0x280448b89469253 0x251e102850e922f 0x241e4618907085d))) (q (q (w 0x168c31486430599 0x1434288819d03a6 0xc8c36242cd84a2 0x264418c878d120e) (w 0x129c16683710fe2 0x148434c86c90d96 0x169c30a883d0fca 0x161429e858b0c32)) (q (w 0x18a627686170c9e 0xa24321c5950571 0x271e2ae89fe920f 0x241c31489cf8d86) (w 0x13b430b864f0b16 0x42c3e749ff8daa 0x1b1435e84310832 0x1aec1d583b90482))))))) (q (q (q (q (q (q (w 0x156c29985350d86 0x27fc36684910ab2 0x16142c5853d120e 0x185430b87e50c9e) (w 0x1b3c27680970d82 0x10644c847cf8daa 0x19403f89a493ff 0x10cc1f5831906d6)) (q (w 0x19342e287e50862 0x191c483858b0cae 0x1b142ca857b0d7a 0x191e04b86c10af2) (w 0x12762e486410939 0x1b4436784ed0c8d 0x6ac2a2896e8b93 0x15ac2b382b903be))) (q (q (w 0x17243618419057a 0xcc0c745c98b2a 0xff4135810105de 0x63e20c82a501d2) (w 0x1b044ff86cd123a 0x197c2e489cf012e 0x1f3c23c83710702 0x280436386d5122e)) (q (w 0x15bc4e345c98da2 0x157436146418d86 0x106447b82dc8f9f 0x27fc32f8387071a) (w 0x170a47bc6cb122a 0x241e50085c90a82 0x190248bc34510f1 0x172650085c9120e)))) (q (q (q (w 0x2812320c32f1391 0x15bc51383bf08ca 0x183c29789b2920f 0xe04323865e934b) (w 0x14f425c894b06e2 0x1b3c27685670ad6 0x1b444d286c30aee 0x191e04b86c10802)) (q (w 0x1f9431488e50d9d 0xde424e46298c2a 0x162c2c282cd04a2 0x1b244ba86cf09da) (w 0x25c36086990d7e 0x1f9436a86d10a42 0x193c30c85a70c2a 0x1b0c20284030c2e))) (q (q (w 0x191c25386d10c52 0xb3604b86c10daa 0xdc423f88f70b2d 0x1b0420089cf1322) (w 0x1b5432382cd012e 0x9ac0ef8802859b 0x165407482bd0572 0x156c2ac86bb0d86)) (q (w 0x100e16686cd0802 0x94612883cd0939 0xfea1e6c33306d5 0x23c2202c3bd01da) (w 0x9442c2449d8762 0x9a41fb42518b16 0xb34201892284d3 0x172c2e48a010d8e))))) (q (q (q (q (w 0xb362e484011402 0x1462201c3250f0d 0xe1425e87f1068e 0xaac0f1896e8b93) (w 0x177c2a285230a32 0x107c16e8565070a 0x12f4365857712c6 0x157435d85590d9a)) (q (w 0x25c36084190d86 0x1aec48782cd1402 0x18a620c86c30aba 0xd9a323c983028d) (w 0xe1442c4699864a 0x183c294896a8f0f 0x1ada401c4bd12a2 0x216616e838b0992))) (q (q (w 0x19f40a688b90f61 0x19403b80830cbe 0xc9c437836b0d8a 0xe143cc882d11c6) (w 0x1af44a2891310b2 0x156c35d840511b2 0x200c36686c70d96 0x1b0450082cd0c52)) (q (w 0x1e6431048e5812e 0x9b416e84e5070a 0xef41d885770d96 0xe2c43e462184d2) (w 0x23c61de83fa90fb 0x1b0c2ac899f0d99 0xb3431488e511ef 0x132419986208c53)))) (q (q (q (w 0xef43cc856b105a 0x9a41d8878704d2 0x134c13c42698d96 0xbf41d68251017a) (w 0x10c4219847f0792 0x179440c864f0c2a 0x42c3d885bf0b7a 0x20c32f867d029a)) (q (w 0xdac362806500ee 0x238c193833d10de 0x244c41686bd10b2 0x1b24365840511b2) (w 0x1b3c1f085210d7e 0x10043cc86d504d2 0x216217ec0970d82 0xbf448e433d9226))) (q (q (w 0x1b0420088030d9a 0xe1419e42fd812e 0x1b04365826905fa 0x100447b8401012e) (w 0xbf648982dc84d3 0x18a2202c3850716 0xb3450086c704d2 0x1ef445182dc84d3)) (q (w 0x12f42b244d389ea 0xf3c299849109eb 0x1b2c28084d305ba 0x159c21385410ade) (w 0xb3450082690a82 0x1fc4359836c84d3 0x1340a442cd85da 0x94c12344d386de)))))) (q (q (q (q (q (w 0x188630581408a03 0x2202314c10b0866 0x8b429a46b3868a 0x143445484808d7b) (w 0x12dc25c8a3d06e2 0x23ea364c2ed12d6 0x35c31f836f0b8a 0xfdc1fe850d087a)) (q (w 0x1b2425c840108ea 0x9a436382ed12d6 0x1b3450480970d82 0x1b3c36884ed0aa6) (w 0x9a422886c50afa 0x12f44b5443d8d8e 0x1ef62a986cd0a1b 0x1b142be8171087a))) (q (q (w 0x1b1c13486d508a2 0x1b0c04b86c10da6 0x171451c443d942a 0x1204177861f06de) (w 0x28ec1978371137e 0x9a422886c50896 0x200e04b86c10d8e 0x154c27686c90d99)) (q (w 0x1b0440186cf02e2 0x9a422886c5012e 0x1b2636886d30d8e 0x275c24989f30b19) (w 0x474177836f003e 0x16361978447137e 0x12dc1868025140d 0x25ac4cb899107fa)))) (q (q (q (w 0x5c42a986cd05da 0x1b2c36484010b1a 0x1b5422886c50896 0x25c36086c704d2) (w 0x1b4c504858d8da6 0x13e40e646c9887a 0x254424984df09d2 0x47408d8a2b12ee)) (q (w 0xe141c5844705ba 0x112c3658a3b065e 0x1b1c13484510d8a 0x1b0a401c0970d82) (w 0x155404b86c10f7a 0x10f4364880302e2 0x191a21ec6d50da6 0x44c04b86c10b2a))) (q (q (w 0x1144362843d0cfa 0x191e36382690daa 0xb74434838b1039 0x1b2c2c683af0776) (w 0x191c2238323088a 0x112c21e867d0226 0x114436280970d82 0x282436382690daa)) (q (w 0xc8c3c6438b8da6 0x1b2c4ca83b90882 0x15e404b86c10896 0x1b5422886c50716) (w 0x24e221ec6c704d2 0x15e404b86c10c82 0x1b5422886c50716 0x10f436186c704d2))))) (q (q (q (q (w 0xefc4e582dc8b1b 0x111424683310646 0x19062bc86cb088e 0x45c416818b129d) (w 0x12d2320c6410236 0x20b426182e70316 0xc8c1d983bf05ba 0x1b2c22384450662)) (q (w 0x211424046478af2 0x18c42e287db0d62 0x1b2604b86c10c66 0xdbc1b888d10d61) (w 0x1b2446183191222 0x46c08b882d05e2 0x19042458647020a 0x15642ae86cd0d76))) (q (q (w 0x1b5422886c50896 0x25c36086c704d2 0x1b4421e86c30716 0x28122c6c58d0d9e) (w 0x12d2358c579077e 0x46c416818b05e2 0x163425e86bb0c8e 0x1ac421e86c30aba)) (q (w 0x1b1c36a84510d8a 0x25c36082690896 0x10f436189390716 0x17042d38a288b1b) (w 0xbc40c5813b096a 0x44c367882d0cfa 0x191c24781050236 0xf9c36686bb0c82)))) (q (q (q (w 0x1b0435885590aba 0x1b0c2c68475012e 0x1144362838b087a 0x9a422586c70daa) (w 0x10f620c8a1c8717 0x183a23ac3cf0789 0x163617683fd0192 0x25c360843d0d85)) (q (w 0x275a21ec6d30aaa 0x16f400f861513d6 0xdbc0228a39105a 0xcbc1b883bb088e) (w 0x112c3638a3b0bf2 0xbb41c5857304d2 0x632320c0970d82 0x237c43b8105130a))) (q (q (w 0x28bc1b74647888a 0xeec16e832308d6 0x15cc3658647075e 0x1141b7464785da) (w 0x94191846b105a 0x265c2c683fd05ba 0x16f430a84810802 0x69c1b8830d0c8e)) (q (w 0x5c44b584b7147a 0x1b1c36582ed0c82 0x10f42b982690896 0x282404b86c10716) (w 0xb944fa46418da6 0x1b261a682dc8c8f 0x1906369864113cd 0x1642367c4c50ac9))))))))) (q (q (q (q (q (q (q (q (w 0x112c14e86d18a82 0xe2c320856f0f7b 0x10fc220438b84d2 0x144a21fc32308d6) (w 0xe04453846b9152 0x1b0c20c89b28c83 0x1b4c2be81710aaa 0x9a436a84510d8a)) (q (w 0x200e04b86c10d8e 0x279a422c8510cf9 0x2812401c6d31006 0x28421dac2dd076a) (w 0xcc448048039006 0x1f3a42cc36b06da 0x20a41b1882d0f5e 0xe3416e83b30882))) (q (q (w 0x289c35d8859070e 0x19542cb865f054a 0x112c358838b0d96 0x9a422886c50af2) (w 0x25c36088030d8e 0x21a449b46558daa 0x35407d47cf944e 0xb9c00e802705ba)) (q (w 0xdb41988323105a 0x1ac43e786cb06d6 0x1b5422886c51006 0x1b1c1c582690896) (w 0x1b0a173c0970d82 0x20b436585590f5e 0xecc220882906c6 0x197c1c3838d05ba)))) (q (q (q (w 0x200c35885790d96 0x114436280970d82 0x9a422586c70daa 0x53448a884486c7) (w 0x197c1b182e68cbf 0x112c358838b0f9e 0x1b5422886c51006 0x25c36086c704d2)) (q (w 0x1aea173c6550d9a 0x15642ad86c3031e 0xa84282418f8d9a 0x151c46e859104da) (w 0x1b2c1c3838d05ba 0x1ef4134426d8ade 0xa8621e82e70ade 0x1b2c17283b510b1))) (q (q (w 0x10fc4f3836386da 0x25c36082690896 0xed617382a10ae6 0x4dc51581e70a09) (w 0x15cc14e89a71482 0xe3436582dd01aa 0x25c36083b5070e 0x9a422582e70542)) (q (w 0x45c0688998871b 0x112c1c683b5944e 0x1b0415082e704d2 0x21640c7438d812e) (w 0x1b4c358890704da 0xa8404b86c1071a 0x9b6134844b05ce 0x10fc1da8363031d))))) (q (q (q (q (w 0x25c360826d0726 0x112c17382a10ae6 0xa842b9865904d2 0x63e173838b0d8e) (w 0xfda134c8bd0845 0x121a136c2e3077a 0x1b040c7841b0706 0x1222150c6cb012e)) (q (w 0x1b0420d83830846 0xa8423686cb012e 0xb8c1fb4097831e 0x992150c3b9031f) (w 0x119c24342e7845a 0x15042b243638842 0xd8e1b184888717 0xe3616e83510a31))) (q (q (w 0xd441dac5e91249 0x15941ec85508837 0x10f603f814a8843 0x51a031c34900c5) (w 0x3240aa443f81c6 0x43434f4547804a 0x196627286e88cab 0xcea32fc48f09d1)) (q (w 0x1e72360c36f070e 0x21fc17783fd079e 0x195608786548d8b 0x167e08381090b3d) (w 0x1a7a363c46d12f9 0x1b2e3728011001e 0x1b2a366c6e50f19 0x122c50746cb8016)))) (q (q (q (w 0xf641e785328f5f 0x1e3e3c787b08f7b 0x165a3e7c2170579 0x15c42cb4803854e) (w 0x20b624787bc9053 0x110a422c08506dd 0xf3c1e048598236 0x21840c8820290d3)) (q (w 0x80442b820290c3 0x21de08b844290af 0x1e7a440c23d0a71 0xf3c4ae479f8ae2) (w 0x23461a1833a9147 0xae2365c6e50d95 0x87447a48e5852a 0xa6414a86ca91eb))) (q (q (w 0x4cc060813691ef 0x1ec03b869e91f7 0x26e424789889203 0x243e18882dc920f) (w 0x8ee11d85450a69 0x24560a5802307f9 0xa0614280cb0501 0x247606288e30d3d)) (q (w 0x159a491c2e505b9 0x1ec1b6492587b6 0x105c1fb493785de 0x286c2b3493985c6) (w 0xd3451b494f8ad6 0x258e08d844692bb 0x25be1fb854707f9 0x7c2090c5810241)))))) (q (q (q (q (q (w 0x6e443345dd8bba 0xd0c1d0486790e2 0x11d623a83fc92eb 0x262a4bec0c702b1) (w 0x260e224844707a2 0x14ec2998255048d 0x2346468836c930b 0xff24c4c04b10ad)) (q (w 0x161a3cdc36d0f36 0xc1417b498b89e6 0x14ea17bc3ff07f6 0x95429d49918772) (w 0x14ea4cac3b90a66 0x265e1dc8995048e 0x9aa4ccc3390885 0x55410149a5830e))) (q (q (w 0x13c430420382ae 0x269e1b6836b05da 0x632269c08309a5 0x26ce25884b7034e) (w 0x52a4dfc10f0291 0xf3c1fe49c781de 0x137a177c2ef10fe 0x21e24e4c4e9143e)) (q (w 0xfec45984451176 0x272e17684b69167 0xdbc1b583031305 0x279e17482dc939f) (w 0x26ca4f5c2a90291 0x15e44cb49f385da 0x27d62b78596932f 0x5de0be81771091)))) (q (q (q (w 0x165a0bec20f0cc5 0xd2c1d448498afe 0x12844b5875c93ff 0x1e6c46f496b893e) (w 0x1e723cdc2ed10e6 0xdaa500c3cf07de 0xc6426d4a05864e 0x282617684b4940f)) (q (w 0x283e188830707f9 0x28460108023096d 0x26a250ac2e907f9 0x5cc17349a986e2) (w 0x1fe42d581ed04e6 0x286e1e883c285cf 0x12ca50ec17b0ea1 0xa2c1394a1f897a))) (q (q (w 0x940a5422f845e 0x24fe41b893e944f 0x226e242889b090d 0xbe2514c30705f1) (w 0x243c2b24a2b860a 0x5be123816f121f 0x94c273827b048d 0x13ec46e858f068a)) (q (w 0x14d429980cf121e 0x159c41a87bd0a82 0xa8c0b7427b8a82 0x1ef429a8533019e) (w 0x13841a384e882df 0x26cc1f782f489cf 0x237600381c9146e 0x133c46e82a70399))))) (q (q (q (q (w 0x59c168834d09ee 0x139c13e824702d6 0x12dc26748dd819e 0xfbc0fa81fb0a3a) (w 0xcb41a18455039a 0x159446e84df0652 0x9f4123816702d6 0x33c0b782d109ce)) (q (w 0x5be3de85350a66 0x7d603680730cb5 0x7d434280690ccd 0x237650e86e084fb) (w 0x5be2b3816f1241 0x1152487c37306b9 0x137c223850905ae 0x2876027804b130e))) (q (q (w 0x5ba517c30b1459 0x2c2f74a378af6 0x2a51cc765001e 0x28e251dc2150426) (w 0x192251ec2150426 0x1a82520c2150426 0x290e37d800f0016 0x2c0ab815503f9)) (q (w 0x1144c74a45801e 0x290a523c1ff03fa 0x15ec1244a438022 0x291a124c28504fe) (w 0x44522427f8502 0x6f413f82848503 0x17420dec68d0502 0x44346800b001e)))) (q (q (q (w 0xd34423427f8d1a 0x12da142c51b0a3e 0x123c2594847891e 0x103e4c4840e948b) (w 0x1c9a4c4c03101f9 0xd72524c3750702 0xc741ad4a4b902a 0x293e18e835c949b)) (q (w 0xce217bc3bd05ed 0x203219cc4491176 0x2036078807500f2 0x1412528c5410b1d) (w 0x12e42594a5386a2 0x295e0d480fa94ab 0xce24b8c53d12e1 0x295219cc00d0bd6))) (q (q (w 0x13b434845eb8916 0x163c529859094ab 0xa4614882ba94a7 0xe761cb839d05b9) (w 0x296600f80250401 0x124a52dc1dd04fd 0x138e27284e30aee 0x5ac156857f0379)) (q (w 0x6f60f281e302ca 0x15942b3831112a9 0xf64169895692ab 0x258a4abc9550aa2) (w 0x540154963866a 0xb441d340158602 0xb5c1d043a5874a 0x29761b9847e874f))))))) (q (q (q (q (q (q (w 0xa42295c52b0925 0x223c25f42918546 0x12f428d44bf85a6 0x298614b859094bf) (w 0xb72219c31d0865 0x12f4347439f873e 0x4742c0844494c7 0x29862ca8a608b03)) (q (w 0x33c2b3878d10d1 0x137626e83470a6a 0x1a22532c1b909ad 0xc143c54a6788a2) (w 0x344e44a698622 0x9fc0c28183048e 0x14cc29d85450f6a 0x1742535c48f0aee))) (q (q (w 0x15dc067852d143a 0x29b62ae867e943b 0x14d42a2827f030a 0x123c2738a6b143a) (w 0x26e427d84ff0d0e 0x15dc41682dd064a 0x287429a4a6f8d1a 0x12ca50ec5770a66)) (q (w 0x13ec50e856114de 0xb744f783251372 0x123c2bb868d105a 0x287617282f105da) (w 0x1514537c87504fd 0x26e4247895c94e3 0x9fa4aec5770666 0x241c13d82390556)))) (q (q (q (w 0x33c2e8833312ba 0x2874538853512a2 0x241e178848f0aee 0x26e42e883251251) (w 0x1a3448381dd038a 0x241e17282f10aee 0xccc16e83b70ba1 0x1a3448384e909ce)) (q (w 0xb94178848f0aee 0x241e26284b2876f 0x26e427f8a6b04fe 0x151416e84e7064a) (w 0x1a341db85330a86 0xb94178848f0aee 0x79c0f28134876f 0x241e041e58a12))) (q (q (w 0xef42e842f585ea 0xca417a44ff85e6 0xcd42e842f585ba 0x2c219bc337077e) (w 0x7cc0f6827d040a 0xddc28f86929253 0x2c432d81f506be 0x13a40ee8a6e83eb)) (q (w 0xc1417583371372 0xedc247857705a2 0x296a4aec5450a86 0x253427389b9098a) (w 0x13fc4ae82dd05ea 0xedc24785770d1a 0x29aa4a6c5450a86 0x9fc26284b30052))))) (q (q (q (q (w 0x123c2bb89b903ba 0x60c3da81cc92bb 0x9fc26284b30052 0x90c2e84a1d891e) (w 0x296e25989e90052 0x91a061c0c30ba1 0x30c00480270be2 0x70c0e08a5b095e)) (q (w 0xd2450e816503b6 0xb74273895d068a 0x14ec2a285430d1a 0x29b2061c48f0aee) (w 0xbac34385d10486 0x253429d80c305d2 0x5ba061c48f0aee 0x123c0edc5350472))) (q (q (w 0x20b417a45f18aee 0x165c15785671392 0x14cc29a80cf048e 0x28da17ac48f0aee) (w 0xbac2f882f50482 0x14d427f80cf0ba2 0x15dc34680c30a66 0x2042061c3b7091e)) (q (w 0xaac13f84fd0f76 0x150413d85350472 0x14ca175c48f0aee 0x13a419a868d09ba) (w 0x15dc06181c509c2 0xc144fe42f5891e 0x139c17a854305ba 0x8e4155827f038a)))) (q (q (q (w 0x123c2bb80c30d1a 0x28840de827e85eb 0xb7418284c310ea 0x91c3da84e109ce) (w 0x15dc34685430a8a 0x30c0068007091e 0x15dc17a816f05ea 0x1f8449442f5891e)) (q (w 0x19f40d181a503ea 0x724020827f1072 0x5cc34281b103ba 0xb741748336834b) (w 0xedc34684e909ce 0x19ec29d80c3000e 0x7d6247857705ea 0x217c1db82df0349))) (q (q (w 0x1314259804f1372 0x30c0fa81c504fe 0xbd429a854505d6 0x21d20d2c48f0aee) (w 0x69427b82dd106e 0x9fc26284b30346 0x7d402781c51372 0xbd429a867b0a8a)) (q (w 0x123c2bb868d0186 0x26cc49e827e8187 0x15dc00381c9038a 0x1e2c24784b7034e) (w 0x6242e841a58186 0x14cc29a81cd019e 0x9fc0c4c5450476 0x12dc0d3857703ba)))))) (q (q (q (q (q (w 0x694061878b091e 0x12dc0b5818883eb 0x15dc0d280c3091e 0x2449389b28313) (w 0x7041e9852d0782 0x1e2c0d3818904fe 0x123c06184b70a8e 0x18ec2e8423b834a)) (q (w 0x184219bc0cf05eb 0x25bc11d43b78ff2 0x130c2b082dd0652 0x1a3419b85350cf6) (w 0x15dc0fa89b9034a 0x69c0c4827f0386 0x30c3c5848f096e 0x2412189b283eb))) (q (q (w 0x14ea11dc4b705ea 0x7040e1823b03ea 0x15dc0d2818904fe 0x1e2c24784b7034e) (w 0x6f412341898186 0x5ba0d2c16b030e 0x1e2c26182dd0a86 0x15dc0c484e70186)) (q (w 0x7920d3c68d091e 0x69c120823b009a 0x19ec29981a507aa 0x130c16e85430cba) (w 0x1e2c346850902d6 0x139c27080c3096e 0x123c2bb818909d2 0x30c3c584bd05d6)))) (q (q (q (w 0x69e26182dc834b 0x1a3406785330a86 0x62427380c30f16 0x6960d2848f0aee) (w 0x139c0d2867b034d 0x123c061878b0312 0xdaa061c5770d1a 0x15bc4074189865e)) (q (w 0xa6014896e834b 0x1dca0d3c2150579 0x95413241bd863a 0xfdc183891e8383) (w 0x79602381fc8387 0x9ac13280c70495 0xa6414a827e83eb 0x8ee04289a683fb))) (q (q (w 0x1f7a0f2c1e50401 0x9fa100c2d10846 0x298a120c225043e 0x1a52125c67f0ab6) (w 0x24fa061c68f0186 0x15ac142856507b2 0x5be2bb816e85d7 0xfda17ac4cb0509)) (q (w 0x15bc528430791ce 0x12de15188f2866f 0x40a26ec309006d 0x1b9405384fd93f6) (w 0x2ac48e40a780be 0x2ae07f81030036 0x48c1b580c51099 0x238c4fd8463068a))))) (q (q (q (q (w 0x4dc37280ab0efe 0xaa415f80a7025a 0x275437640a78546 0x15642aa86e90dce) (w 0x1cc46086df063a 0x1b6c22589e306a2 0x1b2c06980a7026e 0x874111805f0dd6)) (q (w 0xad42ca86e50452 0xaa433f82a70d76 0x11ec3c786de8157 0x11ee372844b13c6) (w 0x4f404d85a10b81 0x4c409b810500a6 0xed227fc14d08f6 0x106a296c34906aa))) (q (q (w 0x1b6c2968137122e 0x13fc1c083750dd6 0x27ec20c84270802 0x106e21286e10dca) (w 0xdd437583b50db5 0x245c1a8847b0702 0x109c20082a30dae 0x53437289fb0832)) (q (w 0xaa433f84250dc2 0x89410f86ca876b 0x414029813288f7 0x17142db813d0136) (w 0x1bac1c088a70c3e 0x106c06983b508f6 0x2ac45a8661029a 0x19fc15a82a7040a)))) (q (q (q (w 0x100415186d70552 0x1b7437289fb084e 0x14e21286e10832 0x1b6a1dac4fb0b25) (w 0xed220dc6eb06e6 0x53446943b58b2a 0x4cc05581050cc2 0xaa433f82b5069e)) (q (w 0x1b943bf83710802 0x27ec37086dd0616 0x2ae02984250dca 0x22d436d838713f5) (w 0xa9c35d80ab00e6 0xaa433f80530dca 0x22d41c386da80a7 0x14a055c6bb00e6))) (q (q (w 0x6e432c40538832 0x18fc3fc81ef0362 0x16541a1834d0a26 0x13fe35d80ab06e2) (w 0x1214365821d0751 0x13fc16e83db0a9e 0x1b9418685170dd6 0xaa433f82a7040a)) (q (w 0x12e42b382a30dae 0x13fe029856b0356 0x153c1ee893b0d95 0x41409943dd87b6) (w 0x144c31f85c5027a 0x8ac0a6838103c2 0x1bac10288b50cc2 0x14b62a986ec8a2f)))))))) (q (q (q (q (q (q (q (w 0x164e37386cb0a8a 0xe04225891b0a25 0x8743308517029a 0xb7426185930a2f) (w 0x81437286eb07ba 0xaa433f82a7056a 0x15ac0d584b90ace 0x14c27f84890dc2)) (q (w 0x13242a782dc87bb 0x159c37283dd08f6 0x1b9a1eec0530ad6 0x11ec25e85450a5a) (w 0x1ba417686988a5b 0xdcc27686dd0db6 0x169c289850f0aaa 0x1cc0a0454f8b82))) (q (q (w 0x4b406b86db020a 0x153c02f80ff014e 0x151411586ef0dda 0x8140b5854d04b2) (w 0xb4426784b9056a 0x14b437581ab07ba 0x15ac27f84890dc2 0xaa433f80530ace)) (q (w 0x1b2a053c2a70d76 0x14b437580a70a2e 0x6ac27f84890dc2 0x14c2b3856b0972) (w 0x19fc15382b5040a 0x88c36540538552 0xd3427240a7843a 0xf76204848884b3)))) (q (q (q (w 0x1b6a27fc0d30205 0x38434f451780e6 0xfc4451452d81ba 0x18e02180628a9f) (w 0x141a029c2a500a5 0xa9c4b245078946 0x16862bb89b88b27 0x522f8c5771059)) (q (w 0x15e44c840158332 0x14b6071852c8c77 0x9ea324c0110c91 0xac4406427b8ade) (w 0xf7e20683de8cb3 0xc1a206c30b13bd 0xb141d64307882a 0x8ee003823a875b))) (q (q (w 0xce233ec83512a9 0x59417a4339823e 0x1a660b688cc85eb 0x5da3c7c57713a9) (w 0x1c0494177829e 0x15e44ca40918122 0x15d62ba89d28127 0xf7a3dac2a70ffd)) (q (w 0x105451943df88de 0x1eee37d8a4288df 0xaf23ffc01f1345 0xdd433c480d8432) (w 0x128c28d480f8e56 0x193c436451b8942 0x61c33e482d8c2e 0x228e27684d6909b))))) (q (q (q (q (w 0x165a466c04b148d 0x7640e648e78af2 0x204640885a1009e 0x1c7248dc9c30931) (w 0x52a48ec66d06ee 0x2142e8407d80fa 0x7f415c49278112 0x138427385089253)) (q (w 0x3c00882029277 0x24fe10982151476 0x253629b85770921 0x2724aac0e904cd) (w 0x440ad47a58f4a 0x257624f800b001e 0x3c4b2c01102a9 0x15461e985509323))) (q (q (w 0x265633b83770e51 0x242a4d1c215056d 0x20b452e49a78772 0x48619a8120905b) (w 0x214e436885310e1 0x26e6186830b0ad5 0x270e49d81e309c1 0x17424e9c20f0cb5)) (q (w 0x25c42c449d5818a 0x10842b549718862 0x10824efc4cb0843 0x6a44ee4a1d898a) (w 0x1642519c2bd090a 0x2c2fa4a378ae6 0x1d7e3af8011001e 0x28ee008800b02ad)))) (q (q (q (w 0x44007800b0d45 0x89415f47218e42 0x163c28a85649487 0x145615f82b90b2a) (w 0x163e23d805304c9 0x163a523c4bd13d1 0x2c51c81550aae 0x15343248011001e)) (q (w 0x290c28a84a50a82 0x145614e82bf043e 0x163e38e831d0e7d 0x1db2521c31d0ca1) (w 0x2c3564a518ab6 0xa252dc00f0022 0x293c36d4029800e 0x1eac3d84a638dd2))) (q (q (w 0x3c0094a6b83de 0x1d3e3a78a5a94db 0x3c008800b0bd9 0x4451c4a5b8eba) (w 0x7bc3f0835c9473 0x29be0348a6a8fc3 0x147a538c1b9029a 0xee44594a738726)) (q (w 0xc0c18587789167 0x2974039879094eb 0x29de15482ba8f23 0x142253cc01f028d) (w 0x66c24c435586aa 0x39c0ab419b8952 0x119451b449981be 0x1cea284c73d0e5a)))))) (q (q (q (q (q (w 0xda39dc5570aba 0x158a051c30f0146 0x1da2252c4a50942 0x7c43d986e902f6) (w 0x29ee2768a64946f 0x165437489210dd9 0x29fe006824694fb 0x19a2540c2170575)) (q (w 0x2661b880990166 0x42c541c0690279 0x29be0dc8a6e950b 0x2a1e0a4810f0fa9) (w 0x26235ec53d0d79 0x123c39a409980ca 0x20fa544c55b0e76 0x114423f407b80f6))) (q (q (w 0x2a2e04281fe907f 0x1662449c10f1125 0x60c48341098212 0x23822ccc48f0307) (w 0xc64197872d0216 0x13dc19284e4920f 0x9a41c88488951b 0x1214234839c84d3)) (q (w 0x22f421184890723 0x14ec33d83c0951f 0x22de0d888b68cf7 0x25c6327881912e1) (w 0x9e2548c2990d4d 0x4143df42318462 0x239435347bf8e66 0x2a4e15382150426)))) (q (q (q (w 0xaf254ac2a70579 0x2972549c2a71526 0xa545484a978c2a 0x2a663f581409523) (w 0x1efc3964a9b84ee 0xa9c47247bf8216 0x20fe1c0883e953b 0x2a7e085845113b1)) (q (w 0x42c3df85790e59 0xed61da82dc8f7f 0x1b42417c82f13b5 0x27fc1b546d18ade) (w 0xa6c35349db8f02 0x2a8612e827293ff 0xf6434c4aa383da 0x297c27a82eb0ad6))) (q (q (w 0x1cd439987391046 0x174c2f18aa285d7 0x20dc1a882dc87b3 0x15dc32f46998a3a) (w 0xf5432e81348cbf 0x1044c289cf0782 0x2724006885f0096 0x2a4c399848f0cbe)) (q (w 0x1bd448388378aee 0x2a9e21681ec954b 0xc64483835d0e31 0x13ac09f85a108ee) (w 0x9cc2c3858904be 0x206432785a90c02 0x1cd42ea85db0bca 0x278c09944778ab6))))) (q (q (q (q (w 0x1cb4334829900ba 0x414085820f0d4e 0x12cc54d8823098a 0x7cc0b9826113a2) (w 0x2a24399847703de 0x261202ec55b0e6a 0x6244e4800d0782 0x191c16e8387064a)) (q (w 0x1cc03487190cd2 0x15142a1805d00ca 0x15dc544816f0a7a 0x2a4c36186f50e66) (w 0x1b742ad87350e7a 0x29944e6858680bb 0x1ce411482ea8313 0x15e4334818909da))) (q (q (w 0x42c09f872d029a 0x9cc13b822d04be 0x1794316864f0b52 0x156c39e85d50bb6) (w 0x54c53d82ea8313 0x167c2f386251002 0x98412e8a9b04e6 0x7bc0f9820502f2)) (q (w 0x1cf435287090312 0x29ca0c4c55b0a42 0xc82175c7391046 0x1144190c6230b8e) (w 0x13644368153067e 0x178c400864d14f6 0x83444682730bce 0x81417584ed0412)))) (q (q (q (w 0x1c6435287310e12 0x114419081528413 0x162c53284d90682 0x75e32684f303ae) (w 0x143c126837d1235 0x1ce435384ed10e2 0x1cc41148223043a 0x17ac287420d8d4a)) (q (w 0x83417584ed14f6 0x5d42f3880103ae 0x14840f68aa302e6 0x18d42ad87350e32) (w 0x281c4e741d787b2 0x1cb4312857902a6 0x9dc082810b0b3e 0x75c2ea85e50c5a))) (q (q (w 0x1a438c86690412 0x194037807100e6 0x1c2402e87370312 0x2a4c36186a50e66) (w 0x156c29086f50e7a 0x10b40f7405d8dba 0x6ac4fc88748313 0xafc40881e30d4e)) (q (w 0x6242ea8819154a 0x1cd439e8a930d86 0x26ea0c4c16f0a8a 0x1cc38c88370c8e) (w 0x2a240b785430312 0x1cd454986c30e66 0x4220c4c6dd0ab6 0x2a6413c4107820e))))))) (q (q (q (q (q (q (w 0x9740ba859d020e 0x502084c17904c2 0x82613881d784be 0x13d452385290891) (w 0x29ec26d87390632 0x18942ce8153032a 0x1cc4384859f020e 0x1cd429086c30d4a)) (q (w 0x656085872d020a 0x1ce40cf84ed0a1d 0x5343348229041a 0x65406c82631062) (w 0x1654102820904f2 0x16a431a82b9057e 0x174c2f2862d0b4a 0x7cc2ea85d70bb6))) (q (q (w 0x1a9439887090212 0xa2436e855b0d86 0xbaa06cc28b051a 0x169c400820d14f6) (w 0x41c0a982790bce 0x5d40f5859d0b76 0x1a94398870904ba 0x1cc38c80710ab6)) (q (w 0xbaa0cac0690cd2 0x8c20cfc7390452 0x188c312853f0b3e 0x18b40cf8a7b02a6) (w 0x65455385d50bca 0x1cc03487190cd2 0x1cdc06c806f00e2 0xa24146828b0312)))) (q (q (q (w 0x1a94384855b00ba 0x1cf454986c30dba 0x288202ec5210dea 0x139c16e84c314d2) (w 0x2a2439a816f0a86 0x6e439b85770ab6 0x1bd4399805d0362 0x1cbc54986c30dba)) (q (w 0x1be083859c80bb 0x1a1c36e805d0e75 0x1c64134866880bb 0x7ca038c07300d2) (w 0x2a6c2f382610bb2 0x82413c40d984ee 0x17542ed85e50b52 0xa34145810903e6))) (q (q (w 0x1cc4384807101b2 0x1efc36e86a50e66 0x130c51040718d0e 0x150c273842305ba) (w 0x156c544873502de 0x1cdc2bb86dd0e66 0x1b0c03881b10372 0x1bd4549805d0e7a)) (q (w 0x1c639d86dc80bb 0xaa4490405d80ba 0x42654882b881b3 0x1ce40a9c2bd044a) (w 0x626396845110da 0xaf4326820507b1 0xaa439b88e70312 0x36402e41898dba))))) (q (q (q (q (w 0x6e4496818881b3 0x1b0c37a80d90e6e 0x1cbc02e82a91526 0x208c2b240d98e7a) (w 0x6262c4886d0a7a 0x36636e80d90e75 0x1cdc0dc87f303d9 0x1bd402e82a91242)) (q (w 0x21c20caca930d86 0xe5c39c8669041e 0x121c2118371072a 0x19340c4844b090a) (w 0x1ccc2f385e30b4e 0x25640c4419f8d86 0x9740ca85d50c9e 0x6e439e819f04e6))) (q (q (w 0x1b742ad89210e6e 0x1bd402e80d90552 0x108a0c4ca930d86 0x121c0cfc48908da) (w 0x7b612e827883d7 0x16ac4f58195020a 0x219c31f80650ff2 0x1ce40f5837110e2)) (q (w 0xa2415d820502a6 0x248439b81b90312 0x2a4c36186dd0e66 0x36415486f50e7a) (w 0x9ea02ec07100ba 0x9ea038c6dd1512 0xaa415e40d9891e 0x62614b89fe82a7)))) (q (q (q (w 0x1b720cac2a911cd 0x1b3c0c441eb8ab6 0x11f404c84788313 0x1fe43ed840103e6) (w 0x130c31986310ac6 0xb7453281e303ce 0xd441e884eb0a0a 0x6242c883370896)) (q (w 0x1ccc0d285370916 0x15042b787350a2a 0xcda04cc7370372 0x122c0c48a6509d6) (w 0x19742a541898a82 0x8262b782d305ae 0xa5c261845d0b21 0x33c22a82470716))) (q (q (w 0x20040c485330412 0x1ccc11682730bce 0x6e42a0856f0a2a 0x1bd402e80d90e6e) (w 0x2a82104ca930d86 0x2640c486330b56 0x1cdc0dc8209034a 0x7ac39a86dd01b2)) (q (w 0x2a4c361805d0e5e 0x82636e873b0dea 0x14cc0b580cf048d 0x1a1a067c505034a) (w 0x33a106c2b70552 0x1b4439b83510312 0x15bc06c8541066e 0xa2454986c30dea)))))) (q (q (q (q (w 0x1cd402e85150412 0x97404c40cf83d6 0x83204cc73b045a 0x26413c85090216) (w 0x6e428285ab03c6 0x33c39b83510c66 0x1c42a083370da2 0x1bd40f585150e76)) (q (w 0x160c54986c30dba 0x824144872f00ba 0x2661eb869880e3 0xd8c24289b908cd) (w 0x1c402e8733084a 0x217c02589ce80bb 0x181c203407189d2 0x78c27240cf859e))) (q (q (w 0x140c4f8418983b2 0xe7a104c51d0a3e 0x6e4139420d8732 0x79452c897c845b) (w 0xabc0c389a504ca 0x19f412a89568463 0x1b44188847084c7 0x1ec2134c5cb0716)) (q (w 0xc74432427180e6 0x9ee0c081f484e7 0xade22888b91509 0xae415e82231521) (w 0x12f410c893285d7 0x1eac0f94311854a 0x132c3754321827e 0xfac48443378d96)))) (q (q (q (w 0x26021a0c7e708fa 0xd061a083e307ce 0x1baa1b1c4510b11 0xda1c5c6e7097a) (w 0xdcc33a4315862a 0x1b9a1caca490cce 0x19fa1cbc55d0ab2 0x1cc09f439f8a2e)) (q (w 0xfae0078a3a87b3 0x88611082270c91 0x2972113c7651471 0x19aa203c37308d6) (w 0x1a5a22ac67908a2 0x42c1a0445d94ce 0x119e0c281f48683 0x29b2235c5b10b65))) (q (q (w 0x48a23bc00b0022 0x1b5a23cc0070012 0x17c09744878216 0x140e06a812e89eb) (w 0x15c057450588be 0x92c14f86928a13 0x155c061424b8972 0x13b439340c38ab6)) (w 0x7ac39a45178e4a 0x1eb872e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,145141507874825),(20,118761685573767),(22,82473305383047),(41,12819243062),(46,117660227911766),(49,111611974123661),(55,16616688732437931716369072554770653190),(56,619041052447325728451333800075),(61,1040445877024596103),(62,855780147139362961),(64,855780147139395723),(72,927837191354318991),(73,1094498968963571893),(75,1425454),(76,8892357585753643548848),(80,72543519026097190996197519),(81,941344690694856838),(83,819754100107386934),(85,63173938059685388611739663),(97,129203219914782),(103,30226429398166602210934850),(108,1139544312159985846),(131,117570471193471488694116358),(132,117660496232534),(138,85221144477754),(144,1058466323049701515),(169,1441951),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14499591230488700059682),(175,92918531571846),(176,95117554827398),(177,99515601338502),(183,1099011915513610422),(184,16242262243),(187,2089335797133173826439968242941962),(190,6862837375892594237487),(191,10847144912192706764806),(193,127008761045161),(196,1126029113016328365),(198,819750800968704134),(199,972895731106570441),(200,1035927981128999046),(201,1035927981531652230),(202,16309248159),(205,197919140020263),(207,125359426871504),(210,139104530219186),(211,12752117929),(222,9298212923638247186507),(224,1103486374592815270),(225,8597218685024632193230),(230,837765199746654346),(231,1053944579064430763),(232,1053944578930204810),(235,10551785336180995997710),(237,9224471048770289418421),(242,855780697969049739),(245,15436791990),(246,11584821020907001929754),(250,8929079917871487156390),(254,103915124408350),(256,132506453811401),(257,7010550958218298867846),(260,8892357580805236981933),(262,1085492868750647441),(272,8892357563211104788625),(275,1089970077414260850),(278,11585037196439035723823),(279,11585118260682304167978),(280,127005875372207),(282,282280554095039643588122443794),(285,64987437582170569999507595),(288,1085466478122352670),(291,837769598330101906),(292,470474041341868429699888398482),(293,7464503669214076229822394936188958),(296,63140865383266934065693321275441217602),(300,9224430497679931949226),(305,76171255940843683137872039),(308,139104530235580),(310,8966090515553747280019),(312,86441553765684210439553055),(313,109411771653779054783848495),(317,73147022687203222785220777),(318,927828394320977935),(319,810742502202261534),(320,68915782291526574283260072),(321,1126004372998078618),(322,9298244509318241452204),(328,16980074672),(335,111225787599529900205940815),(336,8966104026902922125513),(341,127008761110697),(347,2535541388330389455694742132350993),(358,70730683825120790760251596),(359,14499591248083033849922),(368,9335147001365508333783),(371,1072113504749349592342592872490),(373,117660496044118),(375,968391031765778567),(378,1135039612953428137),(379,73450730012249808406995078),(382,1094500068273782984),(387,14430126281),(392,8892380082858441973928),(394,1049431081818857606),(400,14206428078128464511811598),(411,8597002492448422625334),(412,75566497788542400333078675),(414,623995230935757858471153361100),(416,29319845736439718850330655),(426,1135039063398908045),(433,14020088509750865256508),(449,1026944424327389391),(453,1049438776252481590),(454,72846340947973834312122568),(455,132506252411087),(456,1026944424595824785),(458,1080977169931051089),(459,15436529751),(462,1026944424327389329),(463,7600878300365559554063),(466,1080987069898670224),(467,8265100726655300206736),(470,282280555275775397087943393298),(474,626468692683010984654203773116),(475,2842927),(486,1058460275534053515),(492,10551893420373096783894),(494,1026944424528707788),(495,139104530129109),(500,1126030213669077197),(501,1026919682631098536),(508,8412683686993852940435),(513,1058459725644046478),(514,8966203112691861168335),(515,34155991763780352463994912),(516,1026944424662982860),(518,1089990971021205705),(519,579413369224966680163468402830),(525,8855364996965891448886),(526,1843413),(528,138554707345588),(529,125359426838732),(534,1540145),(537,12765628834750780792858),(542,932349587141869713),(543,104465886863514),(553,12282380454),(554,9298140877039728304144),(555,1026944424931451080),(556,1094498419207758029),(558,9298140884736309698590),(560,932349587141902481),(563,73148535338233314946744489),(565,2203913),(567,1089990971021189321),(568,139103523545288),(570,73148055835491134084399250),(571,8412526040113757683728),(572,981886983952621703),(573,1085467577835462710),(579,6863008500583537827867),(582,1094498968963555482),(584,15705358563),(585,16242229475),(586,932347939015483531),(588,118208976838794),(590,1126033512673763541),(594,1876184),(603,187),(605,15101264085),(607,76171219020334487710736585),(615,1080992019110232232),(617,932353987268829323),(622,896308694488260742),(625,1062978720112394410),(627,1126029114627170474),(634,990904628299333777),(638,125358016987272),(639,14496997512),(640,851282596369686674),(641,120960574505100),(642,120410818691212),(643,1135037413930541228),(644,936828446616674440),(646,1085494518957662415),(650,2072817),(651,8855491110951476633678),(653,16175112368),(661,134705611301043),(662,87421308977206),(671,14942159955973048975366),(675,116009685147786),(679,119861331779735),(680,1135041812513841332),(687,1751962934055714870),(694,1843383),(698,139100771664026),(704,120960977617083),(710,1040450275608486035),(711,8265123242997524987979),(713,105009199300631),(716,1094503917570875561),(717,8486466158039661658246),(718,14315123789751604543522),(720,1094504467595583690),(721,15089887040847405711394),(723,3481969),(724,3514655),(725,3547451),(726,37782916774058281973399612),(730,3350797),(731,3547409),(732,3514641),(734,3383583),(737,1999063),(738,3547423),(740,1085494518219399373),(741,16980533464),(744,711649014735487006),(745,3383599),(748,3481903),(750,34155991687194967395319822),(751,132506722082992),(752,1292586425543950368),(753,3383611),(754,3416379),(756,132506990731472),(758,1035908187906162790),(759,1089951383434608754),(760,1094503917571219669),(761,1080944184179867760),(762,1053922586415644778),(763,15052993570294320398402),(764,1058466873409683663),(765,2974049),(767,3481935),(768,3514703),(770,118761685926047),(772,1855536378965262368),(773,2842911),(775,1040450275608510671),(777,3579064710499651502097),(781,139104530301148),(782,10551893412126692425745),(784,1562766114872803342),(788,27808651491856696255627278),(789,3023211),(790,3416427),(791,2974043),(796,1126029113016426669),(797,1094498968963571890),(798,1094503917571203273),(800,34155991763778151360233489),(801,2056380),(802,2842959),(804,1026919683100868776),(805,1085489020191482032),(807,3416445),(808,27808651491856696322809878),(810,819742553758810166),(812,7932924197847889485967),(814,1126033512673812693),(815,1094503917571096746),(829,75566829861467523177136274),(830,134156526600359),(845,11584965138294637936671),(847,819735405792378934),(848,837749804301860922),(849,927821796849270862),(853,981864992377716826),(854,1008886590141939808),(855,24181431311140196295327758),(856,133605428519059),(857,1026942225236975816),(859,9298244509318241714380),(860,1135006073687965820),(862,1126033512672960563),(864,579421832554398342737652990090),(866,8412683685340961161351),(867,125359426871496),(868,1067478470241165512),(869,819754099772031030),(870,977399330331082806),(872,139104530170044),(912,927840490828922958),(925,16242098231),(935,1008905284121591904),(943,1053941280395296874),(956,1094495120471548102),(957,8264925050529462878257),(958,138005018509523),(959,125359158403281),(960,113813011112078),(961,11142049619144025038865),(962,6420237140058287759494),(963,1085492868750647503),(964,8264979067335235330075),(965,1094503917638443206),(966,125358889951436),(967,73450951463264434129682638),(968,279803768724178316658479456278),(969,8855473062466563088465),(970,8855148803293056737310),(971,118761685434451),(972,972895730972352647),(973,8523422700980246069390),(974,8412692695292820635790),(975,1139544862318485724),(976,1026937277300465809),(977,8412670174545636294795),(978,111526358554691710335696904),(979,75566903725014908694847690),(980,3023151),(982,104464276111495),(983,127006881423459),(984,10551947470165694996494),(985,11142315338119512449038),(986,16979976365),(987,118211527385238),(988,1364608281359892494),(989,837768498281513018),(990,1126033512673779925),(992,1900759),(993,1139548160987381938),(994,15101198537),(995,10671571094),(996,118210251972750),(997,12818169886),(998,118210251972762),(999,12752117905),(1000,855771350710272054),(1001,113811198828698),(1002,963850593868234838),(1003,76168193357941247314985006),(1004,55011991514685236757053486),(1005,3514721),(1006,16174792873),(1007,132506252411081),(1008,24181431311148993462222862),(1009,3121499),(1010,3383643),(1012,2842939),(1013,2580767),(1014,1134987379708313724),(1015,2028448957264014187371642338213922),(1016,1040449725382910154),(1018,117659959279646),(1019,100615985463432),(1020,3547439),(1021,7010555477762925248651),(1022,104466222538925),(1023,118211594018951),(1024,3481963),(1025,2048175),(1026,932349587141902475),(1027,8523422686684984516783),(1028,14315123807345938333762),(1029,139105000005820),(1030,16174792879),(1031,9298086833846011830353),(1033,16980336830),(1034,3383631),(1035,2892111),(1036,3416411),(1037,1135035207524417638),(1038,968388282987126926),(1039,139104530268376),(1040,2744607),(1042,62871780463815627174445190),(1043,132503903371437),(1044,16980467902),(1045,855787845331624102),(1046,309519165923789313519502458912),(1047,132506453811420),(1048,14508844000472858901004302),(1049,16242098279),(1050,229),(1052,1135039063399211180),(1053,1080987070167130256),(1054,3383659),(1055,106390084321065885076029457),(1056,792727552393306248),(1057,8080646800016091431062),(1058,932356186829086859),(1059,1094503917571063974),(1060,15772139707),(1061,11142315338119445266446),(1062,1099010262756090023),(1063,977373487780929670),(1064,120409275228302),(1065,37783101309053563100954672),(1066,936862532081139847),(1067,70729171047969565449502858),(1068,990912328639266955),(1069,1418702609883824188),(1070,1058466322848465038),(1071,1126029114626662539),(1072,69520245210340538033750150),(1073,11585073225236054728730),(1075,309519165923712734181814820878),(1076,981904030141407378),(1077,113812205461639),(1078,14020088508102268911676),(1079,1094495120404332698),(1080,13577366650333239574576),(1081,1040449725315760270),(1082,15503917225),(1083,990912328639266963),(1084,1026942225639637192),(1085,8412710711340798976150),(1086,1085485721589465289),(1087,968389382498336903),(1088,9003105606938620502163),(1089,106695673137442950270910544),(1090,14496964777),(1091,932356186829086879),(1092,1080968376321687696),(1093,12752167091),(1094,16616688732438838669006218255830958086),(1095,1085492869623087313),(1096,1049464071731683532),(1097,104464276136075),(1098,15101264077),(1099,1026944424931369167),(1100,125359426830543),(1101,125359426863311),(1102,855771350777880718),(1103,104464276152462),(1104,12752134317),(1105,13356005721448725102634),(1106,977398780709625990),(1107,12987016787981636993041),(1108,3023201),(1109,1094495120471548054),(1110,1094507216106094805),(1111,990876590350131339),(1112,1058466322915647686),(1113,75566829870475272254603414),(1114,6715398548333900587023),(1115,855780146199773227),(1117,1126020317460406426),(1118,15101173905),(1119,127007620407462),(1120,34155733486843123370377230),(1121,13356005721448725102666),(1122,132506654998704),(1123,10551947470165694996502),(1124,76171219020335037466517712),(1125,32342381650910976496230442),(1126,7010555477761717321867),(1127,1130532713315066002),(1128,70730204160228680669446282),(1129,29319698112917294823981070),(1130,990896382297669771),(1131,15772115127),(1132,16308986039),(1133,564565645462391544464620978314),(1134,8486511180284925698087),(1135,1040449725517127830),(1136,12765709902292852490266),(1137,114363102093451),(1138,1556661),(1139,16309248190),(1140,29319698112917294823981078),(1141,13577312604388730871887),(1142,12752068753),(1143,1035925232752582790),(1144,1094493471136465043),(1145,1556667),(1146,12752101521),(1147,103916064014390),(1148,2048187),(1149,120958896726156),(1150,1999061),(1151,75566571647587286204924108),(1152,7637771781922016583734),(1153,1126003273486385306),(1154,16376537257),(1157,118761685926023),(1158,113813011087441),(1159,12322934001327489499150),(1160,114363102478471),(1161,16309223637),(1162,7969961818226687131783),(1163,1026942225639629000),(1164,2048159),(1166,8265069165717538734161),(1167,8486475169637500305608),(1168,16309379262),(1169,8523422699330979070151),(1170,14832828629),(1171,7637740263321761865758),(1172,104464880222238),(1173,15637921961),(1175,16376406231),(1176,123709823836368),(1178,14497259731),(1179,968388282986668167),(1180,118211594543305),(1181,76171551088751611135492266),(1182,1126033512673501365),(1183,8412571080508682133646),(1184,1711486614046081116),(1185,16174792849),(1186,16309379255),(1187,1657421977235587176),(1188,16309223605),(1189,37783212016548400826384464),(1190,9003105609138784846002),(1191,76171255940843682332836040),(1192,134156593717464),(1193,1843420),(1194,118210252169394),(1195,76171255940843683137880231),(1197,12765561280205473407007),(1198,124806650757288),(1199,29319845686895725909377038),(1200,240188175867049786649616834577),(1201,1126029114224631947),(1202,68915413320611904489603206),(1203,12752126013),(1204,76171219020334487710703824),(1205,125908511481958),(1206,1126033504149856307),(1207,972895730300936330),(1208,8458383848191200402402953375744026),(1209,34155069322960886986653713),(1210,8265082710607321956496),(1211,1058466323519676623),(1212,12751183921),(1213,309519165923766794971811274812),(1214,98416425255046),(1215,13577366650333239771216),(1216,27808651527870649867649046),(1217,75566276427615165891543194),(1218,75566829861463123251609746),(1219,76171551088751611135893706),(1220,972888030498160775),(1221,14020088509751536091181),(1222,118761685827607),(1223,91819019985034),(1224,8412526040113757872262),(1225,855771350442320007),(1226,8929151952371149840465),(1227,73450582456316567458594962),(1228,579422437386256546727319519370),(1229,1080968375851876496),(1230,1878069771875745852),(1231,16175128792),(1232,16980312277),(1233,104466222538921),(1234,1040435979809579158),(1235,1094495120471548039),(1236,113808983597131),(1237,128107601535126),(1238,104580053358429769665429575),(1239,8929206035155875692742),(1240,1085494518957662409),(1241,8523413684433464967302),(1242,127008761372873),(1243,132506722107537),(1244,1712329),(1246,1085496717980950733),(1247,104464276111499),(1248,1026924630433398923),(1249,76171551088751611135533226),(1250,1094503916765896843),(1251,968378384160768135),(1253,1040455773166624934),(1255,75566276427614066379538574),(1257,5829819707764255350814),(1258,5829869268256850755614),(1259,1040450275608019079),(1260,29319845686869884500394006),(1261,72543814313632103021019278),(1262,121510531940488),(1263,1135040163179036841),(1264,8929264583050610270409),(1265,125359158419656),(1266,1040450275608092807),(1267,8523422700980582056135),(1268,8560329705972183711912),(1270,127008023060630),(1271,9224457533572756660429),(1273,69823804979453883109982342),(1274,16980533438),(1275,15772377278),(1276,8560329705974532849870),(1277,15302598860),(1278,15503917257),(1280,8412692696942356586638),(1281,2072752),(1282,936862535705018507),(1284,1044962121573064870),(1285,1094495670428647626),(1286,14497226953),(1287,128107534688406),(1288,127008760782983),(1289,14497259701),(1290,1040450275608436886),(1291,139103993299117),(1292,16175005865),(1293,1089992620221554834),(1294,1135040162507948201),(1295,132506655146150),(1297,118210251972755),(1298,932356186828841099),(1299,855775749092786311),(1300,1049465171377447046),(1301,1035947225669755014),(1302,134154915815625),(1303,16376275145),(1304,9224398977979897151642),(1305,123709555196073),(1306,936862535503929483),(1307,747786514375139103323181146126),(1310,8929034876926873976946),(1311,139105000128732),(1312,8412526043962652614802),(1313,264946977058585753522872246294),(1314,1094503917638443174),(1315,8892371099298955641000),(1317,1860030631871332366),(1318,12322906976431257542726),(1319,12322906976431257542670),(1320,133056342933559),(1321,76473782561672416254722220),(1322,8633787863964255625246),(1323,97318121685140),(1325,1035926881885814886),(1326,12987016787981905813536),(1327,132506990731440),(1328,1139544860908839093),(1329,827014676003959742973000204302),(1330,13355929156955920621615),(1332,1094503917571219657),(1333,225322920576877649162462814222),(1335,264946673646399610962649014289),(1336,264948488215770193770485899281),(1338,1094495120404390089),(1339,12617908383),(1340,855771350710739079),(1342,1130503569679401014),(1343,837769598330101899),(1344,104466222538897),(1345,10551749296938616569873),(1346,86441553675605619815735313),(1347,64684541828283285107687510),(1349,7637807827213723451531),(1350,9224457533571481575594),(1351,15302664337),(1354,1441967),(1355,15200626076827052007456),(1358,1482927),(1359,309514329630138465305336471574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404288,get4 s2404288 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404288 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc39a85550ed9 0x2c00885f28a97 0x1c2c3f74583801e 0x19f22c3c7410d52) (w 0x15142b2452b8a56 0x167e0dc869a8b23 0xfaa2d2c7e30b09 0x16ce0d585b183b2)) (q (w 0x3c00885570bdd 0x19fa2ddc6cb0016 0x1b9a2e3c6950aae 0x1bb22eac5570aa6) (w 0x25722ebc5d514a2 0xa5c4ae45e7843e 0x294a14dc4c50536 0x1a4a14bc16b052e))) (q (q (w 0x192433d45eb93a6 0x1c040dc87708c0f 0x1896472874e8c47 0x191e37980730d01) (w 0x1a0434b88670d25 0x5f60be87008cf7 0x19f6393820f0ccd 0xaf40ef82250c49)) (q (w 0x30c33f46258572 0x1a5647287208187 0xada34cc1a30579 0x53454f42b7829a) (w 0x444ae86068d37 0x3c00586aa8c0f 0x1d842c146a58022 0x1a963a186a48b07)))) (q (q (q (w 0x1a9e10e82290b05 0x7d2361c5170e55 0x145c2c546cf9056 0x20d432446dd8e56) (w 0x1cb610e82be8e33 0x1a92398c2a50571 0x692399c299052a 0x83c43347358c92)) (q (w 0x138a3b0c0690702 0xa64396476d9072 0x1c14085874c8e5b 0x1efe1a584728f57) (w 0x1a4335810b0cc5 0x56a3f1c13f0276 0x27023f3c0ed01e6 0x6e43b947ef8532))) (q (q (w 0xccc51247f38e0a 0x119e0b384669023 0xafa411c16713bd 0xdd4525482b851e) (w 0xbb41fe48338c2a 0x3c0058964906f 0x191c085871a90cb 0x22e609f813b00e6)) (q (w 0xa123cec2ed0f39 0xa160b282250982 0x2c008815508a5 0xa64260c00f0c92) (w 0x1cc4324c2a511ca 0xfcc4524907906a 0x149c2cb43f3804e 0x131422985278aca))))) (q (q (q (q (w 0x242648382a5030a 0x53433788e508ed 0x19be3f782be88ef 0x241a48dc2570e61) (w 0x119e48482a508ce 0x1ce439e87610de9 0x241a37ac7370cd2 0x1ce615289211046)) (q (w 0x1084152892b120d 0x7d2210c2a511ca 0x222439ec83512ae 0xa940f48739128a) (w 0x88c324473988ce 0x20d439c82bd0e62 0x1d843384649854a 0x1dac37e876f0ed2))) (q (q (w 0x3a42ac86f48e73 0x8940d1873904d6 0x1bd648382a5057a 0xa9415e8223120d) (w 0x119e32484670dea 0x196c31f838110e1 0x90411182e70d26 0xaf414481fd040a)) (q (w 0x6e415288e50572 0xb9c490869085cf 0x119c3408697054a 0xa7439842e78842) (w 0x83c32042e785ce 0xb9e25b82e68843 0x7ba233c2a511e5 0x43c40246418f72)))) (q (q (q (w 0x1964078814a8c93 0xa9434c89068cb3 0xb9c15280e304d6 0xb9e14c882681c7) (w 0xd52051c0190145 0xa9c4d141e783ce 0x1a66045892686ab 0x1a9a157c2af1349)) (q (w 0xb5425f46a78446 0x1bd615488e4897f 0x24fa03ec2b300f9 0x59c50e4739854e) (w 0xc4626583108f73 0x822411c1511119 0x20d4131416d82da 0x98e15487c88413))) (q (q (w 0x802413c2a910a1 0x15e4459420185aa 0x1966158865885ab 0xe9a04cc51b0131) (w 0xd7c36143a785a6 0x144425c84b105be 0x8c23a48898a26 0x7741f544758ffe)) (q (w 0xfae15288ec83bb 0x9d23eec2a50fb9 0x1d4a3ffc6110b56 0x6e4320488d89da) (w 0x188c10786729167 0x224c35648f38372 0x249e1e784429213 0xa543a7492b890a)))))) (q (q (q (q (q (w 0x95c1888564925b 0xddc433431184a6 0xa94406809686ef 0x24fe10b89669267) (w 0x19c23fec2990ff9 0x26324a2c76b041e 0xa643a7495785be 0x138c0fb836a92b3)) (q (w 0x9ee0b3827a83ef 0x282a1bbc20f06ed 0x10043cb49658772 0x1b5407187588f2f) (w 0x259e15288e48dab 0x8d42e6800102fd 0x2992000c15102ba 0x65c00084970936))) (q (q (w 0x9dc0f981d3049e 0x17640dc87b30b3e 0x16fc2e085e50c5a 0xa940d340018216) (w 0x1cc000827082a3 0x57618e87e08003 0x29020cbc223057d 0x994118823f046e)) (q (w 0x24ea11ac187054a 0x46c518423782ae 0x93e44985f2847f 0xf32132c3731499) (w 0x34407d43cd80ee 0x3fc42780fa892f 0x1f860278a348b9b 0xd9a427c3191219)))) (q (q (q (w 0x33429d490d8f0e 0x1974239493b8196 0xcbc4c188b0931b 0xbbc1e2887e9347) (w 0x2423a42ef8012 0x80e045820288eb 0x3a43fc04906d9 0x14ea3fdc7390ff6)) (q (w 0x1462121c243077a 0x14724d2c4a10946 0x16ac13b49bb8a0e 0x25bc0ad89ca9383) (w 0xb724e4c2ed0b1a 0x3144cc49cd9372 0x6e426d4999801a 0x1fc41a282cc93a3))) (q (q (w 0x274e0368376859b 0x23c24c9c0ef1325 0x58411b48f181d6 0x279c3bc423782b6) (w 0x12cc0d182f493bf 0x20217aca47097a 0x222c12344b38566 0xf441ed85389117)) (q (w 0x27c6363848493d7 0x2182497c3db125d 0x3bc48a41c7838e 0x27fe1b283fc922b) (w 0x5720f3c1e709c5 0x1cac3a687f300da 0xfda0aec7730cf2 0xc3418185630a4a))))) (q (q (q (q (w 0x1fce24484a50d8e 0x281e4be815b13d5 0x8e011801f07f9 0x10c23efc7df0d8d) (w 0x1ac33c4a0b8216 0x231c3058a0a943b 0x28961d387be9443 0x23244b4877d0385)) (q (w 0x1df62bb856f134a 0x26ee17382291375 0x281a48ac5951229 0xf4444983fb01d6) (w 0x1df41a58473074e 0x15bc3f98595122a 0x1f944d68a4c874f 0x199a3bec31d102a))) (q (q (w 0x1a14392871b14e2 0x6e453549ad8e3a 0x814120875f0d4a 0x9f417388e5044a) (w 0x1d3a13ec219012e 0x1654472824108ee 0x141c28e827d044a 0x28941d3859505ce)) (q (w 0x9f62bb856f0fe6 0x9f41d3c5951285 0x18263be860884fb 0x25c032867d10cd) (w 0x224c04089bf072a 0x1c9439386a3021e 0x1941bb467d8e3a 0x26fc3368377812e)))) (q (q (q (w 0x1ab408788930102 0xe524a1c7550ea6 0x93e2ca8373049e 0x18243a484ed1105) (w 0x148c2b14a0788fe 0x144c51b88890972 0x25c03280f1041e 0x2044df81470ce6)) (q (w 0x1dc42fa810f1126 0x1fe440a85a7140e 0x11fc30f86150c32 0x245433e8943049e) (w 0x15dc2b7859511e2 0x1f941d58a0a81e3 0x11fc06b861507f6 0x1a52444ca9f0a47))) (q (q (w 0x16542ad872310ea 0x259c1f587208d2b 0xe5447a86950db6 0x1c74342871b1112) (w 0x22dc04b46958b2a 0x1ec413884d900ca 0x25cc2e288010cda 0x256c08586110c1a)) (q (w 0x1d4c2c7868b09da 0x2ca45bc7550e7e 0x19404b8353042e 0xf443d8827108e6) (w 0x35c30883fb0b8a 0xe543498a4312b6 0x182418e837106e6 0xdcc50340b38896))))))) (q (q (q (q (q (q (w 0x2ce22580b30e92 0x1d1c3b883731111 0x1a5445b80b30d22 0x15dc2ca844b01e2) (w 0x245433e40b38ade 0x3c62bb859511e2 0x1c841a9c03313b9 0x53433388e511ea)) (q (w 0x165438e80f10d0a 0x19f608787cc81e3 0x21b22f9c5950be6 0x1934288869592f2) (w 0x222627685950c6a 0x26fc04083770cd5 0x1df4355810f1126 0xdde48a85951112))) (q (q (w 0x17cc1bb867d0be9 0x23c448a8943049e 0x25a127c5770b2a 0x9cc436891d127e) (w 0x1f94400864d1112 0x1a2c276895b0c1a 0x1d5439f87530b1e 0x1a9c15e43778b2a)) (q (w 0x1a4c0a6867511ca 0x1df444445f38b2a 0x17ce2f9867d86e6 0x239447a88ed0d49) (w 0x17cc344814d0cd6 0xd4c3af45f38b2a 0x53433988e511ea 0x93c1bb85f30d22)))) (q (q (q (w 0x165422580b301e2 0x83c0ae40b38aee 0x224c4df86790fae 0x165447889150fda) (w 0x3c62bd85770ade 0x239447a88ed0d71 0x3c434b814d0cf2 0x1d343bb83730c12)) (q (w 0x2cc3ac87730e56 0x15dc2ca844b04fa 0x1bf2059c56f0fe6 0x3c637d855b12d2) (w 0x1eec0aec2250a39 0x289417388e50a0e 0x1fcc2bb8595074e 0x93e2bd856f0166))) (q (q (w 0x1c14127867d0e01 0x1be437b86f30dfe 0x15bc22587f30166 0x2ce20c857b0aee) (w 0x193c127c69510e1 0x9f630c86170b4e 0x11ca1a9c4a50fbd 0x10ba1bbc2d105a6)) (q (w 0x6e411684db12da 0x20f43f285e3063a 0x23e011808e874f 0xdd4036883308fd) (w 0x136e2a2895080db 0x51c0a5810f011d 0xaa4401808f81ca 0x29dc09387cc8a0f))))) (q (q (q (q (w 0x2cc15485070452 0x1a3c2ad867e824f 0x123c1a8898c8a0f 0x178430e45e38f1e) (w 0xd2c32545f386ea 0x282c3f482768c13 0x22b43df464b8216 0x2524120467d92d2)) (q (w 0x124432e84730c12 0xd4c059868d0cfa 0x38c4994241824e 0x19b415389ba8d2b) (w 0x1714138861d012e 0x1c743a984330c22 0x25a3bec10b0896 0x8141148219135a))) (q (q (w 0x1cc459478f8c12 0x8a410c8673012e 0x1e3c2f98609040a 0xd2c085844b0efa) (w 0x1f744a489588efb 0x1d442ad86e10e62 0x11dc2ad80528f1f 0x89410f82290ce2)) (q (w 0x124432e84730c12 0x11cc3be878f029a 0x129433e84910cba 0x49c1a980b30482) (w 0xd140c48608824f 0x159c1a887a68483 0x247c1e886b308e6 0x49c2f18377094a)))) (q (q (q (w 0x1a92093c0b306a6 0x15ac04b87fd0996 0x11de07182a51292 0x11dc3bec55b0dbd) (w 0x1cfc33e84778e8a 0x178c23b478f8e86 0x2cc093873f0f1e 0x1af42c4412786a6)) (q (w 0xb7c526435384ea 0xeac32683f7102a 0x11de1b9897b10da 0x135414f82df0f5d) (w 0x205441e85a7149a 0x13b41b9864d0ca6 0x1b6a26ac31d10da 0x1ba235ec7230ab6))) (q (q (w 0x10ca3b4c7690ab6 0x1b1a3c7c4ed0b4a 0x12943d3c4891372 0x1efe05989188f5f) (w 0x6e43ebc9c10cad 0x1a1439286dd0216 0x1cc0eb82748dbb 0xe9c34886e90216)) (q (w 0x195c32685c50b56 0xa942b3853d0b12 0x2cc40180970dba 0x75e05985970896) (w 0x9d62b184ab0a65 0x13b4139862b0495 0x92e349868b0d22 0x1c843b0872d0ccd)))))) (q (q (q (q (q (w 0x1c7439386850e4a 0x92e125856a874f 0x18442d5825f0b3d 0x1e3c21986290dd6) (w 0x97e039810b063a 0x814339814d080d 0x15ac15f872d0972 0x97c3b887530ebe)) (q (w 0x14f42a283a70496 0x75c14487310ace 0x2cc2258803012e 0x295434941d790ea) (w 0x1ebc2f181d68497 0x75e3df81270166 0x1a1428b85a51415 0x11dc144873084bf))) (q (q (w 0x1a4c34586910a0e 0x1dac2ad86ea874f 0x1cc43b4878f080f 0x16ac32683530512) (w 0x42c50586110fca 0x14a426f825f074e 0x159c29e891f0756 0xd4e44282bc84bf)) (q (w 0x97a1d3c55b0cc1 0x249416e8351068a 0x1efc0eb87af06ee 0x129409380b30896) (w 0x75c3a187a683af 0x11de15482b884bf 0x219a2c4c8750e66 0x16243448073085a)))) (q (q (q (w 0x1ccc1b98803012e 0x2cc2f1874710ea 0x1d2438d825f0e7e 0x1df212fc12703ae) (w 0x75c3a28597054a 0x23a0ebc0b304be 0x1fb408788930102 0x20647882a913ca)) (q (w 0x243c0398803012d 0x1a5c4ad860d0bfe 0x178c3b9831d0102 0x2cc22587af0eb2) (w 0x1cac09387770e9a 0x1884505408183ae 0x1efc34b810b00d6 0x19e41fb80d70756))) (q (q (w 0x12241ce83030f6e 0x1d9c22584690d8e 0x23e0eb874d0e56 0x241a093c55b0ddd) (w 0x156c37786d502a2 0x75c040876f011e 0x23e44687548103 0x18920ebc1cd09c9)) (q (w 0x13b4139425f8552 0x20620c808084e7 0xe7638d83730e91 0x10b639f82710d15) (w 0x14ae135852b04cd 0x27a22c4c77d0e89 0x5a624f81690942 0xfec4c280c70a75))))) (q (q (q (q (w 0x34406f80fc8943 0x18862ad86e08b4b 0x232a312c7e5152d 0xa9c540462b8372) (w 0x19ce15388288ccf 0x20233cc4b911d5 0x1b2040c4190b96 0xdd44b0406d863a)) (q (w 0x19f6252867c8dab 0x5a236ec4bf0d8d 0x11b425f82dd11b2 0x106433e446988d2) (w 0x11a437d86dc897f 0x19f6059880288d3 0x1222234c469097d 0x1b5a25fc411111e))) (q (q (w 0x11cc071834b01e2 0x1bec04b84bf0df2 0x12fe310875081e3 0x124432e84b701e1) (w 0x2cc040867d08d2 0x11a625b86f681e3 0x1b1a310c3730ee1 0x129620884a513fa)) (q (w 0x1cac392851709ad 0xd7c18e86208cfb 0x53436a462186c2 0x15ac31a86788dab) (w 0x243c46088150802 0x5f2323c6f30c8e 0xa6442987bb11da 0xaa437a84770512)))) (q (q (q (w 0xdcc40180970c8e 0x1c0437c831d09da 0x12dc37986ff0e0a 0x2cc23484a50896) (w 0x2502252c0f10102 0xeac21787e50c9a 0x112c20886c7060e 0x19e62ad86d68c8f)) (q (w 0x25c3fe81510f75 0x19e4152893d01c6 0xc7427686470df2 0x1bfc38287010dfa) (w 0x12dc24886fb0de6 0x2cc25280f10102 0x11ca078c08108d2 0x1ff20a8c2d905b6))) (q (q (w 0x10443d742d9854e 0x1dac0bd86ea85b7 0x11a633c86fc82f7 0x3c416d85e30102) (w 0x2492252c4b70166 0x5460a884730f1a 0x191e07888d70949 0x138c29581c90fcd)) (q (w 0x5441a8834509be 0x1be407180970d2a 0x178c2528647054a 0x3c404080b305b6) (w 0x1bec14e826881e3 0x18ca040c0f10102 0x257439a41518b8a 0xa4c405826885b7)))))))) (q (q (q (q (q (q (q (w 0x20607880b30102 0x5b2059c2390e31 0x62428e40f1843e 0x1ac09f416d89f2) (w 0x8e619187f08313 0xe1c03b878d1391 0x1c0a149c8730fe2 0x17140a0810b096e)) (q (w 0x144c2ee863f04c2 0x12e425e8775041e 0x1d2c369818d096a 0x1fc41b885c705da) (w 0xa4c33b887300ca 0x1d9439d825b0bae 0x14ae20c89c8894b 0xbb43dc84a5108a))) (q (q (w 0x178e39d825b0bae 0x21cc2f1801f08e9 0x11d639d825b0bae 0xbbe39d80e705dd) (w 0x1e340b8896f1395 0xbb43b28323065e 0x1cec00382ef0bc7 0x178a177c25b0bae)) (q (w 0xa9c3fd45e38662 0x26cc0c18a130c67 0x1240b8878d05ba 0x11bc2958333064e) (w 0xbb43b282ef0bc6 0x60e12d85d70e76 0x21d42b882590f19 0x1fc43b284a508ea)))) (q (q (q (w 0x5c443980470106 0x60c176884513e6 0x96c2eb873b000e 0xbbe01189c884b3) (w 0x20c2237c4190e75 0x22fc107814d02e6 0x233c4d187750eae 0xebc0b8890d0706)) (q (w 0x19dc36989f30b8e 0x2114041804504b2 0x8c17780d70526 0x11bc307858d07fa) (w 0x60c3f8887300ca 0x175c39d876505da 0x95c2dd418384b6 0x18fc2e283d884b3))) (q (q (w 0xa4e2ee851304c2 0x1cc33b8995041e 0x1d5a237c1830e52 0x11d61b883730912) (w 0x16ea149c0730525 0x95e15f82570e5a 0x11bc23a8293040a 0x21d40c187290eca)) (q (w 0x1dd42b584b90ace 0x175c39d8419133e 0x284131429384b6 0x28620c80e50552) (w 0xaf415c821d04b1 0x159c12d85d710ea 0x1ba237c73b0832 0x17140f781410366))))) (q (q (q (q (w 0x5e431f824d0ff2 0x144c2dd826102ea 0x1d94102821d0bba 0x96c35a87150ec6) (w 0x95c0c1872900e6 0x1d9423782a30e06 0x11d42b584b90ace 0x21d40f480a10b8e)) (q (w 0x96c2eb899f0eea 0x1cec0c187290832 0x5344f8875680df 0x171c149806f0cee) (w 0x21d43b281e90142 0x10642b584c3133e 0x1be12d85d70e76 0xaf415c821304b1))) (q (q (w 0x159c12d85d710ea 0x25c153873b0832 0xd7a037c76500de 0x15c097418392ae) (w 0x122449783828367 0x159a0f7c411090a 0x15b437641c18382 0x1dc1b6424d80de)) (q (w 0xf241f183ac84af 0x7060e081f484b3 0x89a0fac07306bd 0xabc10482550f6a) (w 0x3a4104c95504d6 0x1d5c0718097054a 0x3a603786ed049a 0x38c04b82a50411)))) (q (q (q (w 0x1bc376824d0eae 0x159c28580e88413 0x61c11a81c081d3 0x1d9407481c18a96) (w 0x1d5c0718097054a 0x3a603786ed049a 0x1d9411888070e61 0x9343ab80e3012e)) (q (w 0x152a11ac06f0dda 0x89a11ac2350832 0xa943da829104f6 0x1bc37680e3012e) (w 0x70a113c24d0eae 0x89c39e8551092a 0x3cc07685ef147a 0x1d5c0718097054a))) (q (q (w 0x1bb42b58567049a 0x60410440f380de 0x38c04b82a504d6 0x1bc376824d0eae) (w 0x3cc51e82308303 0x9343ab80e3012e 0x1bb42b3818101da 0x59c07440ed80de)) (q (w 0x1d940e0850b01da 0x1d5c0718097054a 0x8d403786ed049a 0x3a4406877481d3) (w 0x1bb415280e3012e 0x1be126875700de 0x133a071c821121d 0x78c46240e9941e)))))) (q (q (q (q (q (w 0x165415e40ed8bd2 0x6e00d84fc81e7 0x28ca0c0c0a9026d 0x1dc28441c1884a) (w 0x89e00688cc8413 0x208a118c3290f19 0x17642cf81f302f2 0x1704103820b0bca)) (q (w 0x1a45428a6f0b7e 0x205c1af42358372 0xc2c18288b0849b 0x9ee107878284ab) (w 0xdba148c451085d 0x2064217429391a2 0xeb63058434855f 0x19b43a98a6f0d15))) (q (q (w 0x11be2b7853287c7 0x11d61ae88210c39 0x23fa24aca3708d1 0x11fa252c4df0686) (w 0xe4c28e45098896 0x14ae19784488a17 0x152e15182a500b9 0x11b427a42eb85d6)) (q (w 0x152c44f8a8688db 0x1cbc334814d0d0e 0x3743e344f585d6 0xa3c12440dd821a) (w 0x114023843f00ba 0x152c47284f50faa 0x19a40a6868701ba 0x1cc2086c2eb0e5e)))) (q (q (q (w 0x6402e87f7024a 0x3843e3814b0222 0x1cbc0a68687021a 0x43617586690a96) (w 0x28cc0844111884a 0x426086854b0222 0x174147854b0571 0x804363882e80bb)) (q (w 0x446228847c821b 0x2da100c31d0da9 0x1ba2124c05f0732 0x240a175c7370aba) (w 0xc8c4914399851e 0x10fe3d0836b06da 0x120227ac38108fd 0xa8c141454b86e6))) (q (q (w 0x154618e84348507 0x112445f83bf131d 0x1e821dfc5791306 0x32c046853707b6) (w 0x15e44d9815b023e 0xdbc0b483bf0872 0x22fc4f140cb86ce 0xd9c1b780cb0042)) (q (w 0x23cc0be40cb82d2 0x28b208fc1f103e6 0x1dfc4c184490a52 0x32c00380451366) (w 0x15e41b7836702d2 0x5a615381a68197 0x245a0bec06b08e9 0x69e1b5836d060a))))) (q (q (q (q (w 0x5f20f9c2171529 0x1dc43938395063a 0x42c38043058cea 0xee42eb43bf8e92) (w 0x194442789d88873 0xcbc03844758216 0x15b6153881280e3 0xc5a2c6c9fb0ad5)) (q (w 0xc4c43c4317898e 0xd82189c0fb01fe 0x1a4418436180e6 0x1d64487872a898f) (w 0x2663bf80988b77 0x1a2a1e2c3d30789 0x24743aa45c788ba 0x1e4c4ec4395872a))) (q (q (w 0xf941af45d78d1e 0x806228820087cb 0x1f4a1a0c4510681 0xaf22eec08b113a) (w 0x246c39e45e3854a 0x61e1528187109a 0x61c2f7c6cf0e61 0xa942f74187854a)) (q (w 0x7e42a687388bdf 0x20d40c385ef109a 0x7e42a28738830f 0x61c0598453109a) (w 0x20d42f182150426 0xdbc1a1836c830f 0xa9447782bc83f3 0x6144cd45ef804a)))) (q (q (q (w 0x26420c2c5ef054a 0xa941f582bd03be 0x940c2873112ce 0x2cc3674185906a) (w 0xaf4111821d0e62 0x149a059c453054a 0xaf44cd86cf0356 0x61422980b30e62)) (q (w 0x77c38c40b3854a 0xaf40d1899a830b 0xfac12981848347 0x99c1528731057a) (w 0x9ac0d182a50166 0x2ce0c382a50166 0x7720c2c21b0a3d 0x95c41241878946))) (q (q (w 0x7762a0846e8347 0x14aa0efc3890f89 0xacc2ee421b8afa 0x99e2be896284a7) (w 0x262135c26f11e5 0x269446440998a36 0xe2609c88b8854b 0x17ca1f5c0c91331)) (q (w 0x1c0d14453829a 0x11be22884d48347 0x4fa251c7db0a95 0x1e8449b40e381c6) (w 0x1c3ce896e89ab 0x27cc4e58a1105da 0x1e04364836a8a4f 0x177629483f68a57))))))) (q (q (q (q (q (q (w 0x13022f7c28d1315 0x287434b44c1906a 0x163c085817c8be7 0x200a0bec3590e7e) (w 0x119c05943598afa 0x130418887308167 0x2cc2f1821f044a 0x5f60be866c8167)) (q (w 0xc4602280491305 0x4f213ac54304e9 0x1462233c4310c16 0x13dc252851d0b66) (w 0xfc09b44c189ce 0x189421845198246 0xe9e1d386708b67 0x14ea2f1ca7f0399))) (q (q (w 0x1be2305c3bd048a 0x1a2c38e875302fa 0x16ec0de874c82fb 0x1dba0dec72b0eee) (w 0x6ac3e04127824e 0x17ee2fd8a5c8b77 0x169224bc0df092d 0x146409845a58f1a)) (q (w 0x143c1b986c28a33 0x286c224461d8a26 0x61c2744625888e 0xcc411f418789be) (w 0xf5c3bf838c847f 0xf5e059805c871b 0xcbc4c3849f13c5 0x191e1b9870089bf)))) (q (q (q (w 0x19a62478875030d 0x76a0aec4f702b9 0x61e0c381db8a8a 0x19d648589d507f5) (w 0xb8c3c3887f10f9 0x19e63eb858a8cef 0x22f41ee84090721 0x1a1e34686c68723)) (q (w 0x2722243c4870dbd 0x1e643f8836d0092 0x1a5643780808d1b 0x2312004c00905ed) (w 0x144a17bca5f069a 0xbfe17f83010f4a 0x1302180c57b11f1 0xa142f344c1937a))) (q (q (w 0x25dc12a82dc8bcf 0x1ad642d827684ab 0x211218ac1ad0629 0x272417686c38666) (w 0x17c453482dc8d93 0x25d41a584408be3 0x1b3e53a83b90742 0x1b4e0898a7910a1)) (q (w 0x244221ac10b0869 0x215236ac34b068a 0x1f8427246dd803e 0x31410d46ed8666) (w 0x2140e346fb8192 0x1420e3c007055a 0x238c19380590fc2 0xa6c2b2405980ee))))) (q (q (q (q (w 0xab604084848537 0x1c0e4d983f51309 0x17238ac0e50f8d 0x96c2ae87298832) (w 0xc0c2ee89b08e5f 0x267a181c6b705ba 0x18f418145dd8e5e 0x22b44a8881f05ba)) (q (w 0x12f428d82f70f1a 0x21944ae8a1e85ef 0x146e0fc82dc8607 0x1a341668a69122d) (w 0x1ade04082ed06ce 0xee43ae830713c5 0x157402e85dd0ab6 0x1cc62ab806f04b6))) (q (q (w 0x16c2202c77f0809 0xb743048a8d02ba 0x15dc2b385430a8a 0x296c10f860882bb) (w 0x159c2a1854505ba 0xb8c0ae82a50996 0x20420283f70a2a 0x17742ad875d0e62)) (q (w 0x157402e855700de 0xadc1d3415d84b6 0x20c03b80970d1e 0x296c11e8159010a) (w 0x77429c876f043e 0x69c20085890922 0x10443a88099080a 0x1584265878d0daa)))) (q (q (q (w 0x1bc3988081071a 0x10542ad875d0aae 0x17740ae855d00ba 0x1bb40e641a784b6) (w 0x15dc546824103ee 0x245c04c8351034e 0x10140ae84150f1a 0x17742ad875d04de)) (q (w 0x157402e87310102 0x2662ab806f04b6 0x57636a878d0f31 0x12520d3c5771519) (w 0x1a3c04b8a0b076e 0x8140328083010a 0x69c359860906d6 0x17b433b87e105ba))) (q (q (w 0xef41d8878702ba 0x162404080990756 0x157402e844b0e62 0x1d74137855700de) (w 0x26612d85dd0ab6 0x1a3c04b814d0469 0x162404180850ed2 0xdac1d38751034e)) (q (w 0x16449887e112ca 0x157402e8385064e 0x1c3c12d855700de 0x2642ad85dd0eb6) (w 0x21f417e40398072 0xcf404cc78d0666 0x17401c878d0a2a 0x1d742ab806f0aba)))))) (q (q (q (q (q (w 0xe612d85dd0ab6 0xb743cc826d0bd9 0x1d743c689130f0e 0x14740fb81cc82bb) (w 0x69c19284f702da 0x22020b6c3850aee 0x1cbc3cc41f7877a 0x8d612d855d00ba)) (q (w 0x7de0fb890514b5 0x158452d82250bbd 0x5b424881f70a8a 0x5741c282350bda) (w 0x1742ab806f04de 0xe42ee825b0aba 0xe1407842418ab6 0xe42ad815d05ae))) (q (q (w 0x155c037855d00ba 0x296a152c5dd04b6 0x7dc12085451432 0x124411a85ed054a) (w 0xe40ae838502da 0x1bc2ae805d0ab6 0x96c2ee826f0aae 0x28644a48a5a8073)) (q (w 0x17742ad855700de 0x14ec063800882bb 0x10640ae4009930a 0x57612d855d00ba) (w 0x3c20b6c2a905cd 0x1bc2b581c30762 0x157402e84190aae 0x17740ae803904b6)))) (q (q (q (w 0x5761d8891e81e3 0x7de208888f0736 0x576169840b02b9 0x100422885cb024d) (w 0x1c8c085861308a6 0x8341d381f70ea2 0x155c037803902ba 0x1d74078855d00ba)) (q (w 0x8d62ee825b0ab6 0x252450c816d14b5 0x1a3c2ab806f0ab6 0x10642ee855b046a) (w 0x5b612d855d00ba 0x5b42c485790d9d 0x3c40fb815d041a 0x156c2ee875d0072))) (q (q (w 0x1bc12d855d00ba 0x118c4b240398aae 0x156c3ae878d0652 0x15e41dc80090922) (w 0x1742ab806f04de 0xd6a078c25b0aba 0x17b20b6c615102a 0x269c4e281f781be)) (q (w 0x2424880f11156 0x1741dc857904de 0x155c037825b0aba 0x238c2f640098ab6) (w 0x17e410d86fb0696 0x1284150849105ba 0x15e43ae88ab134e 0x278c4b240f18772))))) (q (q (q (q (w 0x3c420a878d0646 0x1743ae826f0012 0x155c037825b0aba 0x137c2fc40098ab6) (w 0x26840ae849d0922 0xe400482d30816 0x157402e83b90af2 0x262ab806f04b6)) (q (w 0x1bc2ae805d055a 0x296a078c25b0aae 0xd8c14481970e5a 0x114c3f286710c9a) (w 0x1144347810b1416 0xa6452d415d8ea2 0x574154847706a6 0x172c3b787230b12))) (q (q (w 0x14f42ad80f10012 0x96c2ab806f0a8a 0x70c168858c81e3 0x1d7407883ab123e) (w 0x156c12d855d00ba 0x157402e84190ace 0xef428040f184b6 0x15042b781dd0a6a)) (q (w 0x13ec238861a82bb 0x1bc137815d0922 0x1743c684150aae 0x96c2ad875d0aba) (w 0x65c23886d0832f 0x1d742ae805d082a 0x96c2ab806f0ab6 0x65e2ab806f0b96)))) (q (q (q (w 0x96c2ae85c300b9 0x17b40418a048387 0x1ea413d421b91e2 0xe9c4a281b90a1e) (w 0x17411d8059012e 0x1dbc27680f10aba 0xe4203855b032e 0x86c34781f704b6)) (q (w 0x1da448583fb0b2a 0x1d742a182dd0aee 0xfdc17184b90ab6 0x155c03781c30a4a) (w 0x96c2ae805d01e2 0x252c228875080b3 0x12e402c83710706 0x3c400485890eba))) (q (q (w 0x13b40e185430a7a 0x155c03785770ed2 0x101c2ad81970ede 0x1662b5825b0072) (w 0x133c192816503ad 0x1e642f6826d05ba 0x13b43b486ed1006 0x9bc2ae805d09d6)) (q (w 0x3c43ae8039080e 0x150c2ad81970ede 0x15ac02c855700de 0x100a0ebc1c304b6) (w 0x124416e814100ca 0xfec250830701ae 0x17143f28a0b0756 0x252c32b864d0f26))))))))) (q (q (q (q (q (q (q (q (w 0x1a3c08581d70b0a 0x101c137855d00ba 0x14f4078875d0072 0x1642ab806f0a86) (w 0x11440e1856b0972 0x1dbc12d80090b12 0x54a02cc55b032e 0x161432985a7128e)) (q (w 0x14f401c840703ae 0x11440e1856b0972 0x1dbc12d80090b12 0x16602c855b032e) (w 0x156c02c84890ea1 0x53429185d680b3 0x157402e868f0216 0x1e841d383710072))) (q (q (w 0x1641c1875108a2 0x155c03781c30a86 0x242c480f10eba 0x156c0cb876f04b6) (w 0x3944ff82628013 0x157402e80590012 0x17420c825b01e2 0x237a004c25b0aba)) (q (w 0x20c0ad83bd01d6 0x16624f879d010e 0x3c64b5808b0f39 0x149a0aec15d0da1) (w 0x25ac28d419792d6 0xa6400841c385da 0x9d41fb41d7852a 0x12820fbc78d05ba)))) (q (q (q (w 0xffa10dc3f70956 0x14cc29b84ab018e 0x86c255860a846b 0x86e11a856107ee) (w 0x4fc09d8067020d 0x1600285ae80cf 0x257a043c087138d 0x112422283190896)) (q (w 0x18542848440846b 0x4f435785bd0632 0x12ca11ac235020a 0x86454a423b821e) (w 0xdbc02782928433 0x98e16986768483 0xf6c1e8894d13d5 0x9be176868c84db))) (q (q (w 0x62213ac2a31091 0x1ba149c06b0306 0x113c40442a5908e 0x1e3417e42ad889a) (w 0x117c3c689de85fb 0x18ec037430788c6 0x198403586da864b 0x1b7c03686ba867b)) (q (w 0x1ba433086db0dc2 0xbac0dc86d680db 0x1ba1c2c05d0aba 0xc04037438d8af6) (w 0xbd42c881708603 0x1ba1cdc0b3097a 0x27d403743b78a76 0x15bc2a48296880b))))) (q (q (q (q (w 0x122420e8890852f 0x1076212856b112a 0xc0a226c7c300dd 0x17f2076c0ed09b6) (w 0x113e52784ed133a 0x622229c33d14c5 0x21620c4c3750bc2 0x76a22fc33113c6)) (q (w 0x3fa23bc577091e 0xee403740ff8832 0x12562bc806e8773 0x1ba11ec23d00dd) (w 0x14e4037449d8a6a 0x12ce2bb806e893f 0x5c2247c48f00dd 0x14c403741718a42))) (q (q (w 0x136e297806e899f 0x1ba26fc52900dd 0x150403745098ade 0xec61d8806e8a1f) (w 0xf0a1d9c3b300dd 0x14841e343c38a42 0xef61de806e878f 0x1ba28dc52500dd)) (q (w 0x91403745238a86 0x1496437806e848b 0x1ba249c5210925 0x186c037448d891a) (w 0x116622c806e8a53 0x1ba297c521135d 0xf7c03745318f16 0x14ce32e806e87bf)))) (q (q (q (w 0x1ba29ac63d00dd 0x14844f045378b42 0x14ee3bc806e8a73 0x1032170c2e100dd) (w 0x1ef4037440d8a42 0xa86150806e8a83 0x1ba2a1c92100dd 0x265c03745458d62)) (q (w 0x24e049806e8a93 0x253a0b7c16f00dd 0x694037456f8a42 0x15de4d3806e834b) (w 0x1ba2bcc5210f71 0x239c037457b930a 0x168653a806e8b0b 0x1ba16ac2d500dd))) (q (q (w 0x172c03745af8da2 0x9a6134806e8b87 0x1ba0cac19500dd 0x25c403745cb927a) (w 0x36606c806e8baf 0x1ba2eec65f00dd 0x90c03745998b32 0x177e49d806e8487)) (q (w 0x1ba040c08100dd 0x259403744a18942 0x18264ef806e8bf3 0x1ba303c60700dd) (w 0x207c03741dd83ba 0x186e4a4806e8c27 0x1ba31dca4500dd 0x32c03745918b22)))))) (q (q (q (q (q (w 0xf1629083c48197 0x1ba290c5210c49 0x1a5403742db85b6 0x18f6334806e8c4b) (w 0x1ba0edc1db00dd 0x182c0374653938a 0x61e0c3806e8c17 0x1ba0d3c1a700dd)) (q (w 0x1adc037415d82ba 0x17c62f8806e8caf 0x1ba02cc05900dd 0x26403741f783ee) (w 0x1976381806e8133 0x1ba32fc91300dd 0xbdc03746699156 0x86e10d806e85ef))) (q (q (w 0x1ba136c26d00dd 0xc1c03742fd85fa 0xa5e14b806e860f 0x1ba076c0ed00dd) (w 0xaa4511406f88ee 0x136631784d888ef 0x1442101c2b30405 0x48c09946778b4e)) (q (w 0x264c484412391f6 0x1bac13286da8d2b 0x14c15f42658dd2 0x10641eb46b18572) (w 0x155402e46b38aaa 0x137c22086de8d6f 0x1ba42b289f908de 0x1adc1cb8537098a)))) (q (q (q (w 0xd343d083430db6 0x17405b86eb0efe 0x106420f805f0492 0xa2407986e513f6) (w 0x23dc019829d0dde 0x13943b44249857e 0x1a7c36f8841089e 0x2ac00f86db1462)) (q (w 0xdc41a687a10686 0x35405b80ad05ba 0x14f405f81250252 0x40c43a84cd066e) (w 0x9242b585670202 0xa5447b86ef0066 0xa9c33f872d053a 0xaf407981530512))) (q (q (w 0x1a7a055c6e5057e 0xaa44c984771126 0xcde14e86b08493 0xc3c01b80a30f59) (w 0x704212848913ba 0x1b9427e40378552 0x70606980a68147 0x2bc05a805f0146)) (q (w 0x2be09482be8147 0x2a41a786e509fa 0x2d614a80a68153 0x1b94081877f0302) (w 0x28c05480ad0382 0x1d403c869e8147 0x28c05280aa80f3 0x2963728a8f0dc2))))) (q (q (q (q (w 0x4b2054c46d0845 0x2aa05ac0b7016a 0x2a437080b5013e 0x294372869f018a) (w 0x28c07d801f0206 0x4bc3598624813f 0x1dc024804501ea 0x27c006807500ae)) (q (w 0x28c08180fb003e 0x29405780b680eb 0x1d406980a700ea 0x1d401988f680eb) (w 0x14b407d40758d62 0xaa40a988d50352 0x5344a986e0813f 0x1ac447b809f0cfe))) (q (q (w 0x40a04fc0750cc2 0x1d41d180a3861e 0x27c1a586e50efe 0x43405183a0814b) (w 0x1b943bf8075014a 0x54a051c09f0696 0x19fc15488e508f6 0xe3c370814d014b)) (q (w 0x209c041852c814f 0xc3c1bb867f01fa 0xcdc37083a9029a 0x1b943bf80a70696) (w 0x1b9405188970cc2 0x1a7a051c09f00ea 0xaa44358655100a 0x1b840a6867f01ba)))) (q (q (q (w 0x1b9404f80a3033e 0x14c2053c0750cc2 0x229437386e90af2 0x1bac081855913a6) (w 0x1b5c11281ab0352 0x4b447b828f02a6 0x1aec3e887cd007a 0x1c11d810f137e)) (q (w 0x19fc15483370dde 0x1b8405386db029a 0x1b9404f80a3033e 0x3ea053c0750cc2) (w 0x14b434f814b0032 0x19fc15480dd014e 0x28c0cf86e1029a 0x1d433086e5013e))) (q (q (w 0x6409286b08033 0x27e154852d028e 0x23dc2ac88750dcd 0x51c3e880f90d62) (w 0x6404f810f0552 0x121409586b0813f 0x5343708019084a 0x1d4330809f0cfe)) (q (w 0x1d6372841c8033 0xa4a04fc6c712a5 0x27a051c5bd102a 0x116c040409f83be) (w 0x2a60df8a8a814f 0x4e356814d0025 0x2ae00389e71365 0xc942ef80c705a9))))))) (q (q (q (q (q (q (w 0x1b32057c4950a92 0x2d61dc84951176 0x1bac33082210161 0x2c6372837306ea) (w 0x64058816d08fd 0x2c403a86e08163 0xc2436d80490086 0x14ec150869f05be)) (q (w 0xc642d080b50aee 0x149445d82dd0896 0xee424a848d088a 0x2bc19282450126) (w 0x1602049c6e50922 0x2c637280af0772 0x182434f81210125 0x125445d878d0aee))) (q (q (w 0x2bc19282450772 0x1b94057811d0dca 0x24e05884950a66 0xffc17982310921) (w 0x17e404983b90dca 0x1a7a058c0e70aee 0x111402680b10a8a 0x2c61dc84950bf2)) (q (w 0x2d620a86e513c6 0x15dc06286530d3d 0x56a062c0b50cd2 0x149419a809301be) (w 0x2d42bb8669018a 0x124417489e2818b 0x1b9405a853b0126 0x1752049c0c50162)))) (q (q (q (w 0x1ca2058c553032e 0xa7c1c540b58aaa 0x46c34f40c58972 0x157437040f9822e) (w 0x206c0c28776821b 0x3ea087c371101e 0x5142cb402f805e 0x1e8c486411d886e)) (q (w 0xda2090c83504c6 0xeb20a3c0770f42 0x1be40a5c8c70216 0x20d40a3416d8e7e) (w 0xf0c1ea801a828f 0x3d4013801f03f2 0x6e41a80b30192 0x7e400d83b31399))) (q (q (w 0x3d400f80270dba 0x6e41a80b30192 0xf041e988690acd 0x11fa00dc0c90036) (w 0x17b2013c66d08aa 0x95c0c0c69f0ab6 0x3243d084d504de 0xec41fa83f10166)) (q (w 0x5ea0c2c8350036 0x4fc41885c10cee 0x1b2424789b282f7 0xd3451782dc832f) (w 0xccc42f84e509be 0xec404688250f0a 0xaba0cfc8350966 0x1fb418c85bf08a2))))) (q (q (q (q (w 0x4c16d84e9027e 0x56c0b086ad0d56 0x1a64042815702be 0x3241d580d7033e) (w 0x39c0c284b307ea 0x6ae41a80650036 0x6ac0b18085033d 0xfd407381850192)) (q (w 0xccc0c041858036 0x39c0cb818506de 0xfd41f880b30192 0x288437c41858036) (w 0x10ac431419788fe 0x5b6370816d0df2 0x1bbc3d588630e09 0xa240cb816d08a2))) (q (q (w 0xdc42f286150a32 0x1f8c41285bf0b7a 0x11d20b6c3ab03d2 0x1ab43f686a108a2) (w 0x9d40b680970d86 0x5b629783d107aa 0x30c0b685570dbd 0xdbc02288ae82db)) (q (w 0x4c2e8419f8666 0x17520cfc19f0027 0x5b43cf883b04de 0x2cc06b80e7033e) (w 0xf441ea80c9078a 0xfc41fa81850a5e 0xa242d6416d8036 0x13a414384eb0632)))) (q (q (q (w 0x414350857f09c2 0x1fb422889811442 0x25f435686ab1342 0x39c24c85d102b6) (w 0x14bc06483ab01ae 0x6c1f883f5030a 0x6ae2b88a3e833f 0xdb435080650c51)) (q (w 0x13a41c982750632 0x1ffa0dfc15b046e 0x42c1198a0b0512 0x6fc2bf86a10a32) (w 0x1ab435587ed08a2 0x35c07384990ba2 0x6ac00c83d50756 0x14bc1e8816d033e))) (q (q (w 0x6141e283f107ea 0x204406480b30036 0x5b600d83f502da 0x6340b284651071) (w 0x124c22384e5117e 0x1b0c02280470622 0x21742be832f00e2 0x13a20c2c8351162)) (q (w 0x24340c2815702b6 0x2174197857d003e 0x3240b683b9075e 0x20d400d83f50166) (w 0x151c4e585d482db 0xee40b880b3030b 0x2c20cfc01b02da 0xfd4059819f108a)))))) (q (q (q (q (q (w 0x6c1dc8171075e 0xcc40c2419f82da 0x2cc1dc8171033e 0x141a0c2c16d0036) (w 0x22fc0e1419f8166 0x1a34253854705de 0x70a0d5c3f507e2 0x6fe1d884a7141a)) (q (w 0xa1a0e0c4ad0ad1 0x1a5c33d886d0512 0x18dc294864f08ba 0xb74289834d0696) (w 0x70425a88bf0972 0x17ac26d84cf09be 0x1a64023809713e6 0x1c0df8065008a))) (q (q (w 0x1e1c3d086930356 0x2cc0c280c90762 0xdc4345816d0d22 0x67c1fa83f10d1a) (w 0x20ea0dfc8350036 0x2114026850d0366 0x272c4b7802513e6 0x14bc0b883d507a2)) (q (w 0x2cc0cf868d037e 0x5b400d83f507e2 0xf142b3419f830a 0x6c0c283f10192) (w 0x2141208398837f 0x133c14141c18232 0x4641c681c113e6 0x6140b681bf000e)))) (q (q (q (w 0x706059801b07ea 0x13b446e838102f5 0x83c0348127098e 0x101c3b480970b86) (w 0x6cc0e083a7038e 0x5b41f880d70232 0xfd41d88121033e 0x1a60df80b30036)) (q (w 0x16c031803d06dd 0x5ee08c828f0266 0x3dc0bd87a10411 0x6fc1d883f500d2) (w 0x184a034c8350036 0xd2c16e8473061a 0x5ee41a83b106da 0x4640bd80470731))) (q (q (w 0x6141f88069071a 0x1a600d83f5037e 0x5ee2348a210b11 0x10bc04b83191089) (w 0x18542e287e50fc6 0x16720cbc1970c3e 0x19c0ce82110516 0x193c4bf887110da)) (q (w 0x185c3d585c50b4e 0x27642e1861f0c32 0x19ac37b874908fe 0x1aa43a087470e7e) (w 0xdc43d081970e16 0x4841d5817b0d1a 0x1972033c8350762 0x3c28d84df0426))))) (q (q (q (q (w 0x21d4337861b0ace 0x1a406480070b12 0x6c1f88185037e 0xf8a0bdc8350166) (w 0x19820cbc7550ef6 0x9ac107827904ba 0x9742cf419d8a26 0x12e40ce86eb0ee2)) (q (w 0x19408f81731412 0x49a08fc10b10e6 0x65c228811f0b86 0x169c2ec8845012e) (w 0x16fc2e083190bca 0x1c1208fc8c70296 0x5ce37c84510b86 0x52c08f8319028d))) (q (q (w 0x4841d5817b02e6 0x6fc03480670762 0xfd40b68185033e 0x35c059801b07e2) (w 0x1b842288126823f 0x11a42c480090b86 0x19c08f837104de 0x6140cf81bf00d2)) (q (w 0x6c1f883f502da 0x11a2033c0d70166 0x200c4f940098012 0x159c28d84df0012) (w 0x1c0338019096e 0x6c0df83f10166 0x324073818080cf 0xec403381ab0166)))) (q (q (q (w 0x6a033c01b037e 0x6e41a806703de 0xf0c1988495139d 0x20fa033c8350782) (w 0xf02034c8711152 0x60208fc2d70646 0x12cc30341219392 0xf1c0b0815f02c6)) (q (w 0x384064832f0666 0x51e41a801b01ca 0x47c19d804d1009 0x51c064801b01ca) (w 0x1a7a08fc01b0552 0x17408f83310aba 0x6c06480e501c2 0x5144e740e18166))) (q (q (w 0x20d400d85950286 0x50e21c81ea823f 0x6c070811f0291 0x38400d8447023a) (w 0xfd444389f2823b 0x15542ea805d01de 0x47424a857d02e2 0x38607080b30036)) (q (w 0x38607081130035 0xf02077c88308fd 0x3842a780e5126a 0x1a200dc0c90036) (w 0xe9c09380c98702 0x12fc20387690b12 0x20d449c845e81c3 0x47e00d818e823b)))))))) (q (q (q (q (q (q (q (w 0x2620a2c0b30ba9 0x5142508491034e 0xa8c30780b3008e 0x1dba04cc8350b2e) (w 0x1d1437e86710d36 0x197a0a3c68f0ea2 0x2641b587870baa 0x26641a860f0166)) (q (w 0x3d400d860f0289 0x2a7a0a4c0b3000e 0xe9c09380190702 0x2423484070b12) (w 0x14403b80c3097e 0x1b5c54f86ee8297 0x19fc00c86e10dbe 0xdc40a3855b02db))) (q (q (w 0x6b40a587e11082 0xa5431c800f0ad6 0x51e41a80b3053a 0x1db2020c04103cd) (w 0x1040a388e30096 0xa8c31c82b5053a 0x4dc123826c828f 0x14ac41c80d502d6)) (q (w 0x114471804b09c6 0x1bb2025c8350082 0x4cc17e83510696 0x128424880410096) (w 0x10641a801b0c1e 0x10423883df0769 0xa8c2508491028e 0x35c04c81490b2e)))) (q (q (q (w 0x47408f860f03de 0x2cc00380f50036 0x124424f4041906a 0x2cc44581450966) (w 0xd4c007404b8b2a 0x165447282b90532 0x140a020c8350082 0xb8c02582dd07b6)) (q (w 0x20d430784b707ee 0xe640a484a08097 0x10c193804d0096 0x1041998491009e) (w 0x1c07a801b0c1e 0x1c07a84190166 0x106407a40418166 0x15ac021c0b3000e))) (q (q (w 0x20d43f7404b835a 0x15c18a856a809f 0x1c025804f025a 0x12e02181030086) (w 0x2cc04085390ba9 0x5c405585d480af 0x18242484099906a 0xcd41cc80990a92)) (q (w 0xd1416e80570876 0x1cb4048813300a2 0x2cc109805b03b2 0x3a02bc835057e) (w 0x3d415f8057110a 0x35406980430082 0x20d405980070096 0x16ec26681ae80af))))) (q (q (q (q (w 0x13c00380b30326 0x16c174831680b7 0x16e24283a5009e 0x99c19581cf00a1) (w 0x5b443a800880a3 0x16c16e80510133 0x2cc0488485072a 0x13c14c829d01ae)) (q (w 0x3d40b48835051e 0x35407b80430082 0x4ac02780b3000e 0x14602580570252) (w 0x1241b884470131 0x3cc05680b7090a 0x4ac09480510446 0x15c147829d009e))) (q (q (w 0x2cc06b804b01ee 0x6b42b540498086 0x12e02781250206 0xe42028c885057d) (w 0x130c17e4057906a 0x1cb41d2856b06ae 0x1214069800f03c6 0x155c00480810a32)) (q (w 0x20d405982bf0d62 0x46401f804b00a2 0x10c024804d0236 0x104059800701ea) (w 0x10e26587c08083 0x1c18a841909fd 0x8a410f800f0f82 0x10402188350cde)))) (q (q (q (w 0x106059800701ea 0x1302021c0e702c1 0xb72024c9ef106a 0x20d43c6404b906a) (w 0x14641a887a809b 0xe0a02dc83507f1 0x20d42044099906a 0x2b641a88da8157)) (q (w 0x3a008c8350021 0x20d4005400f906a 0x2de41a82e08017 0x278a06ac8350efd) (w 0x20d44fd40f7906a 0x46641a84708207 0x1e6a08ec8350d89 0x20d44e7411f906a))) (q (q (w 0x4ae41a8a008253 0xa02099c8350f0d 0x20d41344147906a 0x52e41a8a8e8293) (w 0x24320b9c8351461 0x20d4319417b906a 0x61641a86088303 0x1b1a0c7c83508ad)) (q (w 0x20d41064193906a 0x67641a83dc832f 0xc4a0cfc8350b61 0x20d43d041a7906a) (w 0x1c641a80708357 0xc420d6c83510c9 0x20d429341af906a 0x70641a858c837f)))))) (q (q (q (q (q (w 0x8fa0e1c83505b5 0x20d421f41c7906a 0x76641a8656839f 0x7da0efc8350be1) (w 0x20d418141e3906a 0x75e41a81d683cf 0x9520fbc8351135 0x20d417e4209906a)) (q (w 0x84641a8306841b 0x117a076c83501d9 0x20d444c421f906a 0x27e41a809e8443) (w 0x16920f7c83503dd 0x20d40574223906a 0x1262598048815f 0xaf415c82151259))) (q (q (w 0x1a5a118c2d9054e 0x17ac344869100d2 0x1a632d868b0d26 0x1562dc80550135) (w 0x1542ed819b03e1 0x17dc16785b50c4e 0x144c24d84f109de 0x83c17f83cb0a22)) (q (w 0x2ec00280148337 0x4f404e814f002e 0x17142db81f1027e 0x11fc0cd863f0ff2) (w 0x5fa002c20f114e 0x14fc2e784a904c2 0x53c00b80bb0332 0x4fc09e809d0a26)))) (q (q (q (w 0x17142db85a703e2 0x1430f86190ff2 0x12e42104005841e 0x1c2441b8a090802) (w 0x5e2ad855d0e1e 0x5c05dc0b30db1 0x4e40f480950122 0x26a00bc01f0042)) (q (w 0x9ec01d85db0b72 0x7e10781bb0c82 0x68402a846b0055 0x274288851303aa) (w 0x174c2dc86350136 0x152010c20f0bb6 0x1f6c453801508d6 0x230c2ba8716802b))) (q (q (w 0xae16382c30c62 0xac2dc80150139 0x7c413d86f1036a 0x1e1402280210f66) (w 0xc1648017011a 0x7a409c80050596 0x19400f820f012a 0x297c1cd85e68007)) (q (w 0x864523400585ea 0xa1412d830102e2 0x20da00ac51509a2 0x1bc200bc60f0036) (w 0x5a00ac0150072 0x862e4801f809a 0xae16282c30869 0x1bc400a82750e21))))) (q (q (q (q (w 0xaa42a140158072 0xb1416182908077 0x14406b89d880ab 0x542ad870e80a3) (w 0x114402b870c802b 0x1c2c4e9862b0cca 0x150c2c287170e22 0x15e16282c7080a)) (q (w 0x2bc24789d10e21 0x2064316802b0e16 0xb0c16083610bfa 0x15a015c6f1058e) (w 0xac34186f10552 0x1c4c25b80090aae 0xae12d86bf002a 0xae015855d0e11))) (q (q (w 0x1c2402bc419002d 0x12dc12d80090aba 0x6fa015c02b0e0e 0x12cc24780170a82) (w 0x246401802a811b 0x1c2c461862f00a9 0x142424a87110e2e 0xb1c16180910966)) (q (w 0x1562ab80150e26 0x12ec0c383470095 0x123c2cc8535094a 0x18b446187110966) (w 0x24c41b8835b0bfa 0xb1c16182c10102 0x1c1c01580150e26 0x10442e18717002e)))) (q (q (q (w 0x1c3c2ab855d0e12 0x5602a870d0ab6 0x116429d82e90419 0x1543868411002a) (w 0x155c2ae870f0e12 0xdc402840158ab6 0x5405d402b8896 0xca40568444802b)) (q (w 0x5c06a87f080a3 0x2461d7804a80ab 0x196204dc40108f9 0x285204ec2b11446) (w 0x5ba056c04b03be 0xa940c580bb8ac2 0x123c4eb82f30a62 0x2b41d883fa82df))) (q (q (w 0x172c00740ad83be 0x5fe24784b30556 0xfbc0ed84b30c79 0x72c0bf89b30af6) (w 0x3419681c9038a 0x123c05684e702de 0x5942f1417f8966 0x18ec11e81fb031a)) (q (w 0x90c10d83b70a86 0x5fc0ab83bd0c16 0x123c05684e702de 0x13b407740ad8966) (w 0x180c1f2848081df 0x9417982a482af 0xaa421e402582de 0x5fe284844c82df))))))) (q (q (q (q (w 0x9420c3c0150bed 0x540bb418b802a 0x41e00a810682ef 0xab2067c015019d) (w 0x96c0044015802a 0x63605988f68013 0x102038c57d00e1 0x5340c44041801a)) (q (w 0x21e15480868313 0x166a0ccc2b3081d 0x6420cdc331000e 0x24ac04c419182ca) (w 0x68610b80f28133 0x16540b488e50301 0x214198811b0252 0x276c0338442810b))) (q (q (w 0x63c0fb41699076 0x35606a89268303 0xcc4006816906d5 0x1b8427a866082d3) (w 0xb8c0e3418f8dd6 0x6ee5148562836b 0x602094c3310251 0x15ba0c0c3310f02)) (q (w 0x21cc1d7812b0266 0xcc43c0836b0ae6 0x267a094c129092a 0x5a4033819b01aa) (w 0xcc41b5800d0252 0xcc43c0821f0302 0x6ac1ea81b280cf 0x19c19880f706d6)))) (q (q (q (w 0x19e1988781043e 0x35605980f50201 0xbe400683091456 0x4a60338083000e) (w 0x20c006800701a9 0xc3c0d140d580ce 0x87c1e184948257 0x3520b4c00d038e)) (q (w 0x5a4168812b0206 0x20c01e80850a0a 0xf0a06ac12900ce 0xc2c0804103879e) (w 0x5a417283670256 0x1c07a80d50a0a 0x2140598331001a 0xf60338083007a))) (q (w 0xcc401e85570a49 0x26201ec0b30032 0xfbc08140998662 0x125404c81a30906) (w 0xcc40068443088e 0x116c0338083010a 0x133 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,2900664380113412069922025073008657),(2,76171219029343336433893550),(4,15436562487),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,67705675727151245697269793),(10,14315123814493904920648),(11,127008090284239),(12,12214255649),(13,14161666199),(15,127008023109836),(16,132506655056079),(17,118761685377159),(18,1058472920454586482),(19,871585958248666644077842006032),(20,118761685573767),(21,547234484875516184432147161114),(22,82473305383047),(23,92918800089223),(27,123709890486416),(28,16173719607),(29,15771885682),(30,986402128183517217),(32,10604437643),(33,968369037775093898),(36,8892389113699008675954),(37,14228750536),(38,14564384972),(39,12684951691),(40,41543141779295293078012624972941574282),(41,12819243062),(42,1040453024387555530),(43,15503909071),(44,571996912696964135681015406706),(45,968389382297403539),(46,14362787926),(49,111611974123661),(51,986402128183541899),(52,343044507442818028931646436756754576703518),(54,38884462676264130780145822292454588448),(55,129208119894130),(56,1058470171944542347),(58,15100985398),(60,6715330995445109481526),(61,1040445877024596103),(62,96217938968721),(64,995415378846400626),(66,120410416210059),(67,118211392823431),(70,71032915266509249380204658),(71,8855491120847081283680),(72,986406530055766216),(73,986406528108871734),(75,1425454),(76,1013430326574399627),(77,1585386372356341792),(78,118209782210705),(79,1843407),(80,1080982119747223711),(81,1022603762376443580140264611857),(82,132503365402654),(83,1013431426623324274),(84,7637807827213723476107),(85,123709622509772),(86,1058472920454709362),(87,8338914727845095194738),(88,68312241863055176149352563),(89,183),(90,14564114547),(91,1139531116812361842),(93,8671019177616044638322),(97,129204831371294),(98,7464503669212858663645988034043958),(100,309519165923789312967666040849),(101,4685783854137226491796772124737650),(103,3689749682393384058952),(108,1139539913844637810),(110,1302675),(112,41875550224955186282680709375343329312),(113,279803768244540444497489870862),(116,8855486620552029077654),(118,8892371093803142283378),(119,534827880072593335069107159072),(120,571993890308614609263431770214),(121,2056368),(123,14832853192),(124,986388384355237942),(127,14429634708),(131,14351832620417824284678),(132,14362001441),(134,123157516910679),(135,623984045936460745683290038353),(136,12987070831177367224352),(138,85221144477754),(140,16980353224),(142,968387729405624455),(143,1040449725315334286),(144,65289927291486858764173446),(145,66498963705999737104728202),(147,138553901629564),(153,132505379938511),(161,126458535764150),(162,1884275),(163,7010573492711325008040),(164,16980082802),(165,1843345),(168,2973983),(169,1441951),(170,91819019944070),(171,1069686582993754852333218693134),(172,98416089710726),(173,124804368777350),(174,76472897009856740022730866),(175,92918531571846),(176,95117554827398),(177,99515601338502),(182,5111721883151140974732571075592214),(183,113810125013137),(184,15705333875),(185,1126020316923494554),(187,255045873156951779398740230154),(189,1085484072322023622),(190,38884462676264130927647717288361721888),(191,139102315233394),(193,100953275899579284265820174),(194,69823546729544850863652978),(195,1837523629186318408),(196,3579082724898160951313),(197,7707625168855826912316079257256008),(198,12684951606),(199,871582331471045670604538036256),(200,1035927981464543366),(201,15101305032),(202,14698143858),(203,132505379938449),(204,70729023424472431600033934),(206,123709488234700),(207,98967926169768),(208,16845758609),(210,139103388975218),(211,121509726306452),(213,116562259992721),(214,98967590600871),(215,9224358440085557993611),(218,9224358443384563097739),(221,9003047054646175129734),(222,6774948801943641015287354764525582),(224,1900748),(225,1139509673315336306),(230,837765199746654346),(231,8523382166934332252302),(232,1053944578930204810),(235,12684951699),(236,8523391177432659263602),(238,139103389237362),(239,1058472920589369458),(241,75566387090065759529402482),(242,855780697969049739),(243,1085494515870302376),(245,15436791990),(246,11584821020907001929754),(247,15101255887),(249,1433745),(250,12322785372643577421855),(252,113813212414094),(254,103915124408350),(256,37782879903088132489469969),(257,7637740263871517638790),(260,1058466323519627468),(262,118211191832690),(264,1040453024656056434),(268,1974447),(272,15101264079),(273,118211191398536),(275,855780697968959627),(278,11585037196439035723823),(279,11585118260682304167978),(280,15033819232),(282,5071144682122309160996953009676302),(284,8523382168583667310797),(291,837769598330101906),(292,968373986114281526),(293,8855491084563197567006),(294,1589814654229069838),(295,940945658042619314900046676048),(297,113811198828691),(300,34458075608697675058839570),(303,132506184835168),(306,6774919089568276229852973167591478),(307,129207382007947),(312,86441553765684210439553055),(313,896306371543924372040243961903),(318,106694713906751117307117648),(319,810742502202261534),(331,1139542662825025650),(333,1139544861647331517),(335,111225787599529900205940815),(347,309514329630174494103362068497),(358,70730683838633239379574991),(364,1433773),(371,16174792877),(373,128657223237738),(379,1085494518219145330),(384,1532018),(386,39881586467469552325583787078661169178),(394,128102769434758),(400,14206428078128464511811598),(411,2072630),(412,75566497788542400333078675),(414,7600878292668978028559),(416,37782510941182860168790047),(425,14497071273),(426,12617900201),(428,15772377263),(433,14020088509750865256508),(450,8634040099083123023915),(452,708167596529302768272017711126),(453,1049438776252481590),(458,1080987069696835665),(462,8855419053355559501905),(463,7600878300365559554063),(475,1126024165750882418),(476,120410953375858),(478,118211661160562),(479,8855419042361449373723),(486,1058460275534078091),(491,1753174),(492,10551893420373096783894),(500,1126030213669077197),(501,70730278001249820706267283),(505,119310837670039),(513,1058459725644046478),(514,16980099186),(518,981902930294153331),(525,8855364996965891448886),(534,5801323809674264364125649811922976),(537,12765628834750780792858),(553,6774904225824438453131646983389215),(554,9298140877039728304144),(556,1013430327111688306),(558,9298140884736309698590),(560,932349587141902481),(563,27808651527870649867649038),(564,126456320933946),(572,981886983952621703),(579,8043618185727237677083),(583,129208120270962),(584,15705358563),(586,16846119026),(587,14429610120),(590,1126034062429274226),(591,1099002567986659442),(592,619038331921460193221548621938),(593,15827815375332908326944),(601,16846250098),(603,187),(607,126458871070816),(617,932353987268829323),(620,1562808451506716714),(622,896308694488260742),(623,134705409843314),(640,851282596369686674),(644,16980598898),(645,1085497266461343889),(647,16980549746),(650,2072817),(651,8855491110951476633678),(653,138005152686194),(656,75565944363699989470396531),(657,16443416690),(658,986406529451376754),(660,139104060407922),(667,1062978720179503218),(668,8523377665534265466995),(669,986407080079966322),(673,15772139634),(677,12987016787981637378080),(680,12765628834200420999194),(687,1751962934055714870),(694,16980336815),(699,986407080079450226),(701,75566202600093828680663154),(705,1080962878159519856),(706,14698397810),(707,539769061058762446553242501160),(711,8265123242997524987979),(712,15570739314),(713,105009199300631),(718,14315123789751604543522),(719,94904624852840169098043423),(721,15089887040847405711394),(723,3481969),(724,3514655),(725,3547451),(727,139102986403954),(729,279803768724232379098615513114),(734,3383583),(737,16980312178),(738,3547423),(739,9298167939323516395550),(740,1085494518219399373),(742,756687210703618182),(746,15436529779),(747,8458383828544200429253820173221914),(748,3481903),(750,1058472919582457970),(752,1292586425543950368),(754,3416379),(756,132506990731472),(758,1035908187906162790),(759,14020088509751536082989),(761,9297870661063897899023),(762,1053922586415644778),(764,990912328974811250),(765,13392845157603515949088),(767,3481935),(768,3514703),(770,118761685926047),(781,14496997490),(782,7464550728467797728579036809797680),(784,827016490425324027076103684110),(785,8855491099955487432747),(790,3416427),(797,1058473471284396146),(801,2056380),(802,2842959),(803,8855274878243026100282),(804,113812205461643),(805,27808651527886044909617183),(807,3416445),(808,27808651491856696322809878),(810,819742553758810166),(815,14497259634),(819,12617900177),(820,986407080079573106),(825,16980467887),(826,65289927304984464110731294),(828,37782916774041237999403034),(830,896344759624742151614636867626),(835,1013431425616298014),(842,67707778854142279064625248),(847,819735405792378934),(848,837749804301860922),(849,927821796849270862),(850,981883686357368922),(851,98967925956720),(853,981864992377716826),(855,24181431311140196295327758),(856,1540150),(858,37783211921946417352228890),(860,1135006073687965820),(862,126457663111246),(864,579421832554398342737652990090),(869,819754099772031030),(873,120409275228295),(890,1482911),(906,14429708442),(908,98968060395688),(912,927840490828922958),(918,1417361),(921,119859452379226),(935,1008905284121591904),(943,1053941280395296874),(948,128658296979562),(964,8264979067335235330075),(967,309520072839559989372977274906),(968,279803768724178316658479456278),(970,8855148803293056737310),(971,118207567044691),(984,10551947470165694996494),(987,118211527385238),(989,837768498281513018),(995,10671571094),(996,118210251972750),(997,12818169886),(999,12752117905),(1001,113811198828698),(1004,55011991514685236757053486),(1010,3383643),(1013,2580767),(1014,1134987379708313724),(1018,117659959279646),(1025,2048175),(1030,16174792879),(1034,3383631),(1036,3416411),(1038,968388282987126926),(1040,2744607),(1043,14698143886),(1044,16980467902),(1045,1532080),(1046,309519165923789313519502458912),(1057,8080646800016091431062),(1061,11142315338119445266446),(1067,70729171047969565449502858),(1072,69520245210340538033750150),(1073,11585073225236054728730),(1082,15503917225),(1083,990912328639266963),(1092,124528620248843890199330896),(1097,104464276136075),(1098,15101264077),(1104,12752134317),(1105,13356005721448725102634),(1108,3023201),(1114,6715398548333900587023),(1117,1126020317460406426),(1123,10551947470165694996502),(1129,29319698112917294823981070),(1135,1040449725517127830),(1136,12765709902292852490266),(1138,1556661),(1140,29319698112917294823981078),(1142,12752068753),(1146,12752101521),(1150,1999061),(1151,75566571647587286204924108),(1152,7637771781922016583734),(1172,104464880222238),(1174,1008910231923916896),(1179,968388282986668167),(1198,124806650757288),(1220,972888030498160775),(1225,968378384160792711),(1231,16175128792),(1236,113808983597131),(1237,128107601535126),(1241,8523413684433464967302),(1242,127008761372873),(1243,132506722107537),(1244,1712329),(1249,76171551088751611135533226),(1253,1040455773166624934),(1257,37783101309046414865981457),(1259,1040450275608019079),(1260,29319845686869884500394006),(1270,127008023060630),(1273,69823804979453883109982342),(1275,15772377278),(1281,2072752),(1285,12765561280206010277919),(1291,139103993299117),(1292,16175005865),(1296,27808651527885493341773846),(1297,118210251972755),(1299,855775749092786311),(1315,8892371099298955641000),(1319,12322906976431257542670),(1323,97318121685140),(1326,12987016787981905813536),(1328,1139544860908839093),(1329,827014676003959742973000204302),(1330,13355929156955920621615),(1333,225322920576877649162462814222),(1335,264946673646399610962649014289),(1342,1130503569679401014),(1345,10551749296938616569873),(1358,1482927),(1359,309514329630138465305336471574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404288 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6c1b387b7035d 0x3560da80670662 0x3542be81710161 0x149404280b3075e) (w 0x1542ea40b18662 0xcc429280b10886 0xe0400140558166 0x1742aa84948007)) (q (w 0x1122058c0b300aa 0x2cc19880b10286 0x17a400186ea81ab 0x1b8433086e906a2) (w 0xd94172855d0096 0x21404b80d50196 0x26401e806700ee 0x3429080b300ba))) (q (q (w 0x112422383d100aa 0x20c3fa83310162 0xe02a80b300ce 0xd4410481bb02f5) (w 0x13942ee807109be 0x111c1e88003008e 0x3405885210892 0x1c198806700aa)) (q (w 0x83c4548510801b 0x1984375818f0702 0x17404b800d0aba 0xc02384e509d6) (w 0x15405884470896 0x19c03b803d0132 0x43419880b3010a 0x2cc04c805500ba)))) (q (q (q (w 0x175405781ea8007 0xe08d8002801b 0xf624a83b90889 0x8a023c41907f5) (w 0x12cc1db40558832 0x19e044811c80bb 0x79a038ca270405 0x239417382bd044a)) (q (w 0x2161b982348107 0x22622885e10f61 0x2660e8819110ad 0x2c6310839d06bd) (w 0x1aaa065ca170dd1 0x224c4c987ed08a2 0x197a06aca2308aa 0x1f2c3e740f58816))) (q (q (w 0x23b44944103812e 0x14f4444849c823b 0xdcc219878f0fca 0x160c3f680d50bea) (w 0x155c01c81c30a86 0x1aac37a895d0e32 0x6206ac2a91446 0x1a52094c0b30aae)) (q (w 0x274c3aa412b9446 0x50e37c875304be 0x5a615f872d1259 0x29e0c9840d014d) (w 0x121422d848903de 0x1040af417b8826 0x1064080418181ce 0xce01984970302))))) (q (q (q (q (w 0x64614a82990d71 0x64e0198a03057e 0x5a20cdc733057d 0x5ec0c9819b08a2) (w 0x155c05741698066 0xa5414c895d0327 0x640b482bf0337 0x620b4c0330166)) (q (w 0xafc01980b30336 0x15ec00d86a28337 0x16fc04b814100e6 0x3cc2ab85d703e6) (w 0x2c4ae80b301ae 0x25a0a0c7bb0216 0x12cc0d0875f0372 0x218c1b1853d093a))) (q (q (w 0x18443f285ab0c9a 0x42c4ae8a0b0c96 0xeac02341a18f76 0x6443a781410342) (w 0x13c0eb87330a02 0xa7414a829903fa 0x5a40cd82bf0512 0xcc0bd80b30032)) (q (w 0x39c01640479056 0x34c06f80fe805b 0x58c02080fe809f 0xb6069802d009e) (w 0x257405981930031 0x270c2d3861c809f 0x12e4505860d0242 0xedc20c856b0756)))) (q (q (q (w 0x114432182050166 0x1c644ae819f0d72 0x70c0058011001e 0x1d3c02786a50252) (w 0xb43dd86a704fe 0x8a4019817b096e 0x1ad2016c047043a 0x17429e875f0372)) (q (w 0x4a40d083ab093e 0x13c352810b08a2 0x6443dd895d0e9e 0xa540fe81d70a02) (w 0xb4144828f053a 0x11c10b821d012e 0x5ec05980190066 0x6401c86f8805b))) (q (q (w 0x59c11584b70166 0xb414a82bf02d6 0xe4331403382f6 0xe43404047829a) (w 0x12dc0198019008e 0x5ac0b380b30456 0x2a740168295057e 0x39c017800a8067)) (q (w 0x37c0208012805f 0x20aa023c17b005a 0x13e017847903c2 0x17607d81a9057d) (w 0x18411184dd00b5 0x4c066805d0022 0x4dc01f804f008e 0xcc0bd802d0262)))))) (q (q (q (q (q (w 0x13e02380fe807f 0xcc01f8299005e 0x46c08b8012807f 0x4bc031817280b7) (w 0x6a401a80f300b6 0xbc02385cd01f6 0xcc0bd802d0532 0x210c0254035807e)) (q (w 0x13407e8031003a 0x16c073802f00c2 0xfc01a8131026e 0xc6019817b005a) (w 0xd620b80e71311 0x118c01a8047034d 0x11e2018c03101ee 0xc40f0812d096e))) (q (q (w 0x13c019802f0532 0x13c0178299057e 0x3c009402f8066 0xba4025400b8016) (w 0x15ac0c089aa801f 0x7418a40138832 0x10a00ec10107fa 0x4c005801d0082)) (q (w 0x34401984190ad6 0x4e0bd802d005e 0x54a016c32b02e5 0xbe060801114ae) (w 0x25408280d50d41 0x282018c2a91326 0x57c2ad85ed148e 0x114059802f02b6)))) (q (q (q (w 0xaa43e489930e2a 0xaa447a80e500fa 0xaa402a87c88067 0xae409285cc806b) (w 0x114017815f007f 0xcc38a82a90f92 0x64009803501ca 0x3740b0402f8166)) (q (w 0x1f240228035005e 0xbe00987150552 0x4e01786f50025 0x1212017c3bb10ed) (w 0xce0558221014e 0x61a021c82103e9 0xcc0ce40478b46 0x1a8c47680308067))) (q (q (w 0x3943e3816f0226 0x224c04e869f11ea 0x14a2018c9931446 0xbc4360404f89f6) (w 0xbaa02ac00700f6 0x17d202dc0130166 0x1c544eb8045019a 0xaa43e480e50c0a)) (q (w 0x2cc3b482eb0832 0x1d1c1dc8234808b 0x200c04b80730112 0x2284079405b80b6) (w 0xc0437f805b0b2a 0x1dcc392877106e6 0x170c00b899f0ebe 0xbac20c88750c36))))) (q (q (q (q (w 0x2cc37485570ed2 0x25a022c0450d22 0x8c42b405b83e6 0x612003c0070052) (w 0x8e02681e305a6 0x1cfa014c0450ea5 0x44005405d8f12 0x171430a81568017)) (q (w 0x93424040118b7a 0xf5a030c3e707da 0x18e06b80db015a 0xf5a03dc1551395) (w 0x1440b9407d802e 0x242028c2670afa 0xb608d8445005a 0x14f426b848b0939))) (q (q (w 0x2460db85ef09e6 0x42c08387410b39 0x6ac40e804a812b 0x1ba42a886da8097) (w 0x1e5c088409d8dbe 0x16f440c86150862 0x1942050c4510b7e 0x29e2288a9f1352)) (q (w 0x23fc43a84f90359 0x12cc31d804903be 0x12625e806f091e 0x1d22037ca1901d9) (w 0x1b5a055c3bf060a 0x1bbc19e86df0112 0x5600a847c8183 0x1abc18e81190195)))) (q (q (q (w 0x33632386f28197 0x147c27b84c90419 0x60c09f40d18a3a 0x185440a861f0b8a) (w 0x13c02685c281a7 0x13e05b85c2809b 0xb4416984150309 0x4f43f5827681ab)) (q (w 0x184008813e81bb 0x1862a68a608023 0x148c0c281151175 0x15dc29d84ab0ac6) (w 0x2bc1dc84950852 0x225401940df8832 0x1d42ae83d70822 0x116401140338166))) (q (q (w 0x1d2011c4950772 0x2cc01183d70aba 0x1d42ab80238066 0xb6435240338166) (w 0x19aa071c0e3063a 0x38c03585f3153e 0x11409c83950156 0x23d40a340e38462)) (q (w 0x38e2ca80e3042e 0x9c02289d30155 0x9e09c839502fa 0x1d7c2c182730d49) (w 0x18540de802711ea 0x17042de862d0bfe 0x25c1ec80730b7e 0x9e30d859501c6))))))) (q (q (q (q (q (q (w 0x11fc1e582fb0b0d 0x293c18d80910902 0xfdc1de82470b1e 0x1161af835d05be) (w 0x9e42cf839d00b9 0x8bc12e8175008a 0x6f401481b91096 0x193c2ec85ff0c2a)) (q (w 0x17042de85e50c5a 0x25c1ec80730b7e 0xcc05980271006 0x9e43a861b0072) (w 0x128415383f51365 0x9424785430966 0x960598027015a 0x8b4117828d0129))) (q (q (w 0x5e40ba81bd04f2 0x17942ff814f04ba 0x6e42df85c10642 0x9e01c83d900e6) (w 0x11624081110739 0x16f42ff8615037a 0x1cca02ec13f0b82 0x231c335866711da)) (q (w 0x1140874091854e 0x16f430a84810a96 0x8c402e806b0122 0x129c0148027012e) (w 0x12c2013c0390066 0x2b424780bb07e6 0x2cc0128401004e 0x13ac29b8516804b)))) (q (q (q (w 0x193c30a847d0316 0xdf42df85bd0632 0x2a7c228865106f2 0x1c743958727118e) (w 0xcc012871b0e3e 0xa6c2d740258072 0x9e059850f02ba 0x16a430080b10859)) (q (w 0x4e4039884b0bb6 0x200c28d8566808b 0xff416f8045012e 0x106401480d707f6) (w 0x1c84396801c808b 0x106430d88750ad6 0x35c0318261008a 0x9c0198039004a))) (q (q (w 0x3bc380401d8102 0x1eec10e82f7019a 0x16a012c61b10ea 0x44430f85c50712) (w 0x198c01480250802 0x1bdc22886f30312 0x1be404080270e0a 0x1e4404b40458066)) (q (w 0x1242a18701054e 0x1bdc22886f3008a 0x1be404080270e0a 0x9433140458066) (w 0x18c01482010832 0x1bcc3828451008a 0x9c01986f90dee 0xf5a00ec01d0102))))) (q (q (q (q (w 0x7600e80258aba 0xdc420d840100dd 0x1b84377816d0222 0x404b40458dbe) (w 0x142406c88030dd2 0x1b6c2538139008a 0x1b7c46385bd0c2a 0x1982022c0b30dae)) (q (w 0x4100809703e6 0x2b401386e90dde 0x1b6c36f84a70102 0x522000c0b30dae) (w 0x1261a086ef053a 0x1b84000805b87ae 0x35c05986d70dbe 0x6019801d008a))) (q (q (w 0x16cc375401d8aae 0x2d4377899f08a2 0x191413240458756 0x9c202ec6df013a) (w 0x17433980970086 0xb7c02285150836 0x1b7c1fd83fd0756 0x10e05980b50db6)) (q (w 0xdd425e89b70cc1 0x2cc36d83710836 0x19cc3338452808b 0x184414405d8166) (w 0x1cc0658a630d96 0x112c0c6805d012e 0x17fc022816d13b2 0x10c06b88c70b82)))) (q (q (q (w 0x21d42aa83d70a72 0x1b6c24386d7016a 0x400e86e10dbe 0x601981390166) (w 0xfec1fe83af001d 0xf5c20c8668801f 0x400ec0d701b6 0x23c53240438aae)) (q (w 0x212a02ec6f90eb2 0x21406f862303da 0xa4082800500ba 0x122c24788bb07d2) (w 0x2bc02780d503c6 0x179431685d90772 0x15742df85c107ae 0xcc0398043027e))) (q (q (w 0x125440180970166 0x19f2021c5570002 0x140dc813b02a2 0x22ec1f48029020a) (w 0x3540f1848b091e 0x2cc1dc80af009e 0x1bcc24a8803012e 0x155c021801d004a)) (q (w 0x1982002c0010066 0x79431a82170146 0x12e41c584af053e 0x15b4374856b0dde) (w 0x129c05982a706b2 0x1ba406286ee803b 0x111c02885730ad6 0x18d4225813d020a)))))) (q (q (q (q (q (w 0x180c40a847f0b8a 0x25c1cf81f501a6 0xeec34f832b003a 0x3c1fe83fb05be) (w 0x129c09c89ed13ae 0x3e02280b30db6 0x3c00ec55507ad 0x1b8405a800101ae)) (q (w 0x9600280b30066 0x4d2021c18d0ccd 0x2fc01783eb0692 0x63407b80410d3e) (w 0x5c400389b501f2 0x21d409c82a706b2 0x33a003c0b3016a 0x7d41ae82fb067e))) (q (q (w 0x11fc24085ff0796 0xe7c1ec80d30b82 0xf840078007012e 0x1b8c36d80010272) (w 0xcc3708045016a 0x7401280050166 0x25c1cf8010800f 0x24c1eb80451006)) (q (w 0x1b8436d8007092a 0x2cc0198001000a 0x56c03d40018272 0x1e02b83d6800b) (w 0x21d4007c18d0d61 0x460598557016a 0x22d200ec52311f9 0x372012c065039e)))) (q (q (q (w 0x17740b98385020a 0x70421382890646 0x131443a86b1039a 0xc36b800f02ca) (w 0x7424a8803004a 0xe05980010022 0xf5c24a85970b26 0xcdc377401d8022)) (q (w 0x2cc36f86d70682 0xf5c00e80230dc2 0x198200ec0b30022 0x1bac46989010702) (w 0x172403283bd0dc2 0x237c2008411090e 0x5c049801f023e 0x4400080d7003a))) (q (q (w 0xc04b401d8166 0xe00884951006 0x1b5a011c09f0dc1 0x2cc36f83d70092) (w 0x4400080030046 0x185400a40038166 0x23a42af85bd06fa 0x172437088c70dd6)) (q (w 0x100420886df090e 0xf8400b8093003e 0x1b8c36b801d0006 0x4400084a70166) (w 0x600080070aba 0x2cc25988030119 0x4c2ae81088007 0x40598019000f))))) (q (q (q (q (w 0x84c472800a8003 0xa9c15e8215042e 0x40a2400b8272 0x1244059800c8023) (w 0xa2435840158002 0x1bbc22884ed0cf2 0x1b8404b80290372 0x1bac00a84870dbe)) (q (w 0xef4123401d8166 0x7ac011c1dd034a 0x1244059801d052e 0x400480110002) (w 0x9600981ea803b 0x262017c4910019 0x81403381ff0152 0x1644070833d0d96))) (q (q (w 0xa241aa80e90086 0x1943738553054e 0x40f580a10f62 0x7411886ef090e) (w 0xce05980150dbe 0x6c435e806710c1 0x1940198679105a 0x121c15380a10f62)) (q (w 0x8c4228800103d6 0x13b400a86df003a 0x2cc37580290dde 0x18540c581108067) (w 0x16f41be83790c9e 0x35c09d816d0b7e 0x1bbc22884ed0066 0x7411880290272)))) (q (q (q (w 0x121c36f86eb0dc6 0x43738553002a 0xa5c01140158166 0x1b9c2a981eb002a) (w 0x2400084910166 0x2c00e40158002 0x442a1400b802a 0x12a00ac00b054e)) (q (w 0x4004401d8806 0xce04981ea8047 0x40194041890e 0x13409340338166) (w 0x106c1cf80810112 0x26a021c6df0272 0x49c02685c30896 0x1162de80a10c2a))) (q (q (w 0x4f433080650039 0x3d402180451506 0x10401986df01ae 0x43708011012e) (w 0x2cc011800b002a 0x4401986df00b6 0x7605980230dc2 0x288412c80b91201)) (q (w 0x4441bc837d031e 0x1bbc0b68451014e 0x1bac37086e30272 0x24dc0ac40338dbe) (w 0xac063818f079a 0xcc026817f0896 0x1b7c02180450036 0x7ac2de80930c2a)))))))) (q (q (q (q (q (q (w 0x44020801d0276 0x2c05980230dc2 0x2e0008015012e 0x2c009800103d5) (w 0x4610c800b8166 0x1244059800d090d 0x11a009c0230002 0xf24145837b06fe)) (q (w 0x37404482070416 0x22d453782b708ce 0x1b8c04b81b90cc2 0x238200ac4510d3a) (w 0xdac275831909b2 0x1941cf83930a16 0x2f418f81768037 0x176413c88e11096))) (q (q (w 0x74c14585e51032 0x119c06e85bf0b82 0x8a400d87b114d6 0x1b7c3778451002a) (w 0x1b8c009800d0a2a 0x25c0dc80230dce 0x2cc24880290022 0x3600580010272)) (q (w 0xdc409981970181 0x14c28a80f501a2 0x8c2ea80930a86 0x3405980010016) (w 0x12fc00080b303d6 0x2cc01280010166 0x2cc234400b8002 0x1d2000c00b0002)))) (q (q (q (w 0x600080b30046 0x40a005c2a908c1 0xaa44fb400d8002 0x94c03881988023) (w 0x1012009c7d30116 0x3ac00240158552 0x1641e784d307fe 0x5c176808713e6)) (q (w 0x762002c2a90166 0x6e01380b70696 0x8e4191834b0bf1 0x1dc1668122803b) (w 0xbb40fc838700be 0x93c03487ca8047 0x162c14480230f2a 0x186430b85a70c9e))) (q (q (w 0x171c34981110496 0x434586890d2e 0x8e00b84010052 0x7401180f10009) (w 0x8400b82d70036 0x155c1eb8003003e 0xe004855b0aba 0x1605a855500f9)) (q (w 0x433f802f032a 0x433f80110166 0x1a7a008c0b30006 0x7ac04386491446) (w 0x2cc000867f0552 0x6e10280c8802f 0x4c00682270cc2 0x19fc15481e90fa6))))) (q (q (q (q (w 0x322006c0b30002 0x15432a4013841e 0x4c330807f0016 0x29f4377800d012e) (w 0x165c00284050a86 0xaa437086eb002e 0x2cc36f80010cfe 0x2cc00080a4800b)) (q (w 0xe0018011000a 0xf5a002c5570a85 0x155c202400b8256 0x462ab8584801b) (w 0xa2432d801b0575 0x117434b882d023a 0x434286930d12 0xd401f40138052))) (q (q (w 0x10641a9871501ca 0x4c2ae83d70062 0x3400280030022 0x19b4086800a8023) (w 0x1c743ac80970286 0x34008868b0462 0x1400180010166 0x140418008800b)) (q (w 0xaa405980c2800b 0x13c3fa400b8002 0x18c2006c0010166 0x19d445184010946) (w 0x84401e802d0916 0x1fd406a80af0772 0x2cc00686970012 0x434986810372)))) (q (q (q (w 0x1fd40408026801b 0x2600080b30012 0x1a5c22e85fb04e5 0x1a4c00686890012) (w 0x1a0401486850d16 0x1a0400580390002 0x142ca82a90f96 0x1600180010aae)) (q (w 0xaa405a8353001d 0x1405980010cfe 0x433f803b0013 0x19fa005c0b3000a) (w 0x360598001002a 0x1f6403c89d30cc1 0x125419c88270da6 0x3e15480b30db6))) (q (q (w 0x1b7c228827d14b9 0x106c00686ef001e 0x1b6c37086d70dd6 0x2cc000867f0552) (w 0x3e28a800d8052 0x20340f5824900d9 0x161436f84510106 0x24006800f0dde)) (q (w 0x19fc37082a90016 0x40598003000a 0x109401b84848007 0x12144dc8686800b) (w 0x12004c4250912 0x400440058296 0x1c0014001800a 0x1400c8002800b)))))) (q (w 0x25b80010166 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h59 h76 h78 h96 h97 h111 h119 h123 h124
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404288 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1180 u119 119),Z2223,Z3686⟩,⟨Z340,Z1495,(R (R Z2460 u47 47) u64 64),Z3965⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u34 Z1814 34),Z2793,Z4061⟩,⟨Z948,Z2031,(R u127 Z3166 127),Z948⟩⟩,⟨⟨(R u65 Z126 65),Z1224,(R u124 Z2266 124),Z3765⟩,⟨Z385,(R u78 Z1546 78),(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨Z664,Z1874,Z2912,Z4107⟩,⟨(R u18 Z986 18),Z2059,Z3327,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1274,(R Z2323 u111 111),Z3848⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),Z2680,Z4022⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1923 34),(R u124 Z2992 124),Z4125⟩,⟨Z1053,(R Z2112 u97 97),Z3464,Z1053⟩⟩,⟨⟨(R u78 Z293 78),(R u59 Z1361 59),Z2363,Z3901⟩,⟨(R u76 Z543 76),Z1751,(R Z2748 u119 119),Z4041⟩,⟨(R u82 Z902 82),(R (R Z1984 u47 47) u55 55),(R u124 Z3111 124),Z4146⟩,⟨(R u82 Z1114 82),Z2170,Z3575,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1186,Z2250,Z3733⟩,⟨Z345,Z1500,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3971⟩,⟨Z632,(R u98 Z1829 98),Z2805,Z4081⟩,⟨Z962,Z2042,(R (R Z3200 u61 61) u64 64),Z962⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1228 96),Z2276,Z3800⟩,⟨Z395,(R u127 (R u96 Z1589 96) 127),(R u59 Z2603 59),Z3997⟩,⟨(R u78 Z714 78),Z1886,Z2946,Z4111⟩,⟨(R u82 Z1008 82),Z2063,Z3337,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1285,(R Z2328 u111 111),Z3866⟩,⟨(R u65 Z447 65),(R u34 Z1714 34),(R u124 Z2690 124),Z4026⟩,⟨(R (R Z774 u80 80) u111 111),(R u98 Z1938 98),Z2998,Z4129⟩,⟨Z1065,(R u34 Z2119 34),Z3489,Z1065⟩⟩,⟨⟨Z308,(R (R Z1391 u92 92) u123 123),(R u78 Z2368 78),Z3907⟩,⟨(R u76 Z548 76),Z1780,(R Z2752 u119 119),Z4045⟩,⟨(R u82 Z909 82),(R Z2006 u111 111),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4153⟩,⟨Z1129,(R u59 Z2184 59),Z3595,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1198,(R u124 Z2255 124),Z3741⟩,⟨Z350,(R u96 Z1530 96),(R Z2537 u97 97),Z3976⟩,⟨(R u78 Z647 78),(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z4093⟩,⟨Z967,Z2046,(R Z3226 u128 128),Z967⟩⟩,⟨⟨(R u76 Z176 76),Z1247,(R (R Z2299 u47 47) u61 61),Z3808⟩,⟨Z402,(R u127 Z1598 127),(R (R Z2641 u119 119) u123 123),Z4008⟩,⟨(R (R u78 Z720 78) u80 80),Z1893,Z2958,Z4116⟩,⟨Z1023,Z2093,Z3353,Z1023⟩⟩,⟨⟨Z244,(R u18 Z1306 18),Z2332,Z3875⟩,⟨(R u78 (R u76 Z486 76) 78),(R u98 Z1735 98),Z2700,Z4030⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3016,Z4135⟩,⟨Z1074,(R u98 Z2148 98),Z3527,Z1074⟩⟩,⟨⟨Z317,Z1453,(R u78 Z2375 78),Z3912⟩,⟨Z557,Z1791,Z2757,Z4051⟩,⟨(R u82 (R Z916 u66 66) 82),Z2011,(R u127 Z3152 127),Z4158⟩,⟨(R (R Z1154 u31 31) u55 55),Z2200,Z3632,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1217 96),(R u124 (R u76 Z2259 76) 124),Z3761⟩,⟨Z362,(R u96 (R u78 Z1540 78) 96),(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨(R u78 Z652 78),Z1852,(R (R Z2906 u119 119) u128 128),Z4103⟩,⟨(R u18 Z973 18),Z2053,Z3317,(R u18 Z973 18)⟩⟩,⟨⟨Z194,Z1265,Z2309,Z3829⟩,⟨Z406,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2647,Z4016⟩,⟨Z724,(R Z1901 u97 97),(R Z2962 u123 123),Z4120⟩,⟨Z1038,Z2102,Z3397,Z1038⟩⟩,⟨⟨Z277,(R u82 Z1334 82),Z2357,Z3881⟩,⟨Z529,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z4036⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,(R u63 (R u59 Z3035 59) 63),Z4140⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3540,(R u82 Z1103 82)⟩⟩,⟨⟨Z331,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3917⟩,⟨(R u76 Z595 76),(R Z1796 u97 97),Z2783,Z4056⟩,⟨Z934,Z2025,(R u127 Z3162 127),Z934⟩,⟨Z1161,(R Z2218 u111 111),Z3668,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1181 u119 119),Z2224,Z3688⟩,⟨Z341,Z1496,(R (R Z2482 u111 111) u128 128),Z3967⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u98 Z1826 98),Z2795,Z4062⟩,⟨Z950,Z2039,Z3177,Z950⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1225 96),(R u76 Z2267 76),Z3773⟩,⟨Z386,(R u127 (R u96 Z1583 96) 127),(R u98 (R u82 Z2586 82) 98),Z3994⟩,⟨Z670,Z1880,Z2943,Z4108⟩,⟨(R u82 Z997 82),Z2060,Z3328,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1277,(R Z2324 u111 111),Z3849⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R u124 Z2681 124),Z4023⟩,⟨Z762,(R u98 Z1932 98),(R u124 Z2994 124),Z4126⟩,⟨Z1058,(R Z2114 u97 97),Z3465,Z1058⟩⟩,⟨⟨(R Z296 u66 66),(R Z1362 u31 31),(R u78 Z2364 78),Z3902⟩,⟨(R u76 Z544 76),Z1777,(R Z2749 u119 119),Z4042⟩,⟨(R u82 Z903 82),Z1985,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4147⟩,⟨(R u82 Z1115 82),(R u59 Z2173 59),Z3589,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1188,(R u124 Z2252 124),Z3735⟩,⟨Z346,Z1507,Z2488,Z3972⟩,⟨Z634,(R u98 Z1836 98),Z2859,Z4083⟩,⟨Z963,Z2043,(R (R Z3201 u61 61) u64 64),Z963⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1231,Z2285,Z3801⟩,⟨Z398,(R u127 Z1592 127),Z2623,Z3998⟩,⟨(R u78 Z716 78),Z1887,Z2947,Z4113⟩,⟨(R u82 Z1009 82),Z2064,Z3339,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1286,Z2329,Z3868⟩,⟨(R u65 Z449 65),(R u34 Z1715 34),(R u124 Z2691 124),Z4027⟩,⟨(R (R Z775 u80 80) u111 111),(R u98 Z1942 98),(R u124 Z3003 124),Z4130⟩,⟨Z1069,(R u34 Z2128 34),Z3496,Z1069⟩⟩,⟨⟨Z309,(R (R Z1392 u92 92) u123 123),Z2369,Z3908⟩,⟨Z551,Z1782,Z2753,Z4046⟩,⟨(R u82 Z910 82),(R (R Z2008 u111 111) u119 119),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4154⟩,⟨Z1135,(R u59 Z2186 59),Z3596,Z1135⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1210 96),(R u76 Z2256 76),Z3756⟩,⟨Z351,(R u78 Z1536 78),(R Z2538 u97 97),Z3977⟩,⟨(R u78 Z648 78),(R u98 Z1840 98),(R (R Z2884 u55 55) u64 64),Z4095⟩,⟨Z969,Z2047,(R Z3227 u128 128),Z969⟩⟩,⟨⟨(R u76 Z184 76),Z1248,(R (R Z2300 u47 47) u61 61),Z3809⟩,⟨(R Z403 u80 80),(R u127 Z1599 127),(R (R Z2642 u119 119) u123 123),Z4010⟩,⟨(R (R u78 Z721 78) u80 80),Z1894,(R Z2959 u123 123),Z4117⟩,⟨Z1025,Z2096,Z3375,Z1025⟩⟩,⟨⟨Z247,(R u82 Z1319 82),Z2341,Z3877⟩,⟨(R u78 (R u76 Z497 76) 78),(R u98 Z1736 98),Z2710,Z4031⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R u63 (R u59 Z3029 59) 63),Z4136⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3536,(R u18 Z1087 18)⟩⟩,⟨⟨Z320,(R (R Z1469 u31 31) u61 61),Z2376,Z3913⟩,⟨Z558,Z1792,Z2762,Z4053⟩,⟨Z917,Z2019,(R u127 Z3153 127),Z4161⟩,⟨(R (R Z1155 u31 31) u55 55),Z2205,Z3633,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1218,(R u124 Z2261 124),Z3762⟩,⟨Z377,(R u96 Z1541 96),(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨(R u78 Z653 78),Z1855,(R (R Z2907 u119 119) u128 128),Z4104⟩,⟨(R u18 Z974 18),Z2054,Z3318,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1268,Z2310,Z3830⟩,⟨(R u1 Z417 1),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z2671 u60 60),Z4017⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1903 u97 97),(R Z2964 u123 123),Z4121⟩,⟨Z1039,Z2103,Z3399,Z1039⟩⟩,⟨⟨(R u78 Z281 78),Z1341,(R u78 Z2359 78),Z3897⟩,⟨Z531,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z4038⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3036 59) 63),Z4141⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3542,(R u82 Z1107 82)⟩⟩,⟨⟨Z333,Z1478,(R Z2457 u47 47),Z3962⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u34 Z1801 34),Z2787,Z4058⟩,⟨Z935,Z2026,(R u127 Z3163 127),Z935⟩,⟨Z1166,(R (R Z2219 u111 111) u123 123),Z3680,Z1166⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,Z2228,Z3697⟩,⟨Z342,Z1497,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3969⟩,⟨Z618,(R u98 Z1827 98),Z2802,Z4064⟩,⟨Z952,Z2040,(R (R Z3198 u61 61) u64 64),Z952⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1226 96),(R u124 (R u76 Z2268 76) 124),Z3774⟩,⟨Z389,(R u127 (R u96 Z1586 96) 127),(R u98 (R u82 Z2587 82) 98),Z3995⟩,⟨(R u78 Z703 78),Z1881,Z2944,Z4109⟩,⟨(R u82 Z999 82),Z2061,Z3333,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R Z2325 u111 111),Z3850⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),(R u124 Z2682 124),Z4024⟩,⟨Z767,(R u98 Z1936 98),(R u124 Z2995 124),Z4127⟩,⟨Z1059,(R Z2115 u97 97),Z3467,Z1059⟩⟩,⟨⟨Z300,(R (R Z1389 u92 92) u123 123),(R u78 Z2365 78),Z3904⟩,⟨(R u76 Z545 76),Z1778,(R Z2750 u119 119),Z4043⟩,⟨(R u82 Z906 82),Z1991,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4148⟩,⟨(R u82 Z1120 82),(R u59 Z2178 59),Z3591,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1189,(R u76 Z2253 76),Z3738⟩,⟨Z347,Z1509,Z2512,Z3974⟩,⟨(R u78 Z645 78),(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z4085⟩,⟨Z964,Z2044,(R Z3224 u128 128),Z964⟩⟩,⟨⟨(R u76 Z172 76),Z1235,Z2294,Z3803⟩,⟨(R Z400 u80 80),(R u127 Z1594 127),Z2624,Z4000⟩,⟨(R (R u78 Z718 78) u80 80),Z1888,Z2948,Z4114⟩,⟨(R u82 Z1012 82),Z2088,Z3341,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1288,Z2330,Z3873⟩,⟨(R u65 Z450 65),(R u34 Z1720 34),(R u124 Z2693 124),Z4028⟩,⟨Z786,(R u98 Z1943 98),(R u124 Z3004 124),Z4132⟩,⟨Z1070,(R u34 Z2131 34),Z3500,Z1070⟩⟩,⟨⟨Z310,(R Z1393 u123 123),(R u78 Z2370 78),Z3909⟩,⟨Z554,Z1789,Z2755,Z4047⟩,⟨(R u82 Z912 82),(R (R Z2009 u111 111) u119 119),(R (R u124 (R Z3123 u92 92) 124) u128 128),Z4155⟩,⟨(R (R Z1151 u31 31) u55 55),(R u59 Z2190 59),Z3613,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z1213 96),(R u124 Z2257 124),Z3758⟩,⟨Z353,(R u96 (R u78 Z1538 78) 96),(R Z2539 u97 97),Z3978⟩,⟨(R u78 Z650 78),(R u98 Z1841 98),Z2898,Z4097⟩,⟨Z970,Z2051,(R u127 Z3256 127),Z970⟩⟩,⟨⟨(R u76 Z187 76),Z1259,(R (R Z2302 u47 47) u61 61),Z3826⟩,⟨(R Z404 u80 80),(R u96 Z1634 96),(R (R Z2645 u119 119) u123 123),Z4011⟩,⟨(R u78 Z722 78),Z1898,(R Z2960 u123 123),Z4118⟩,⟨Z1027,Z2097,Z3380,Z1027⟩⟩,⟨⟨(R (R Z272 u2 2) u14 14),(R u82 Z1323 82),Z2343,Z3878⟩,⟨(R u78 (R u76 Z498 76) 78),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z4033⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R u63 (R u59 Z3030 59) 63),Z4137⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),Z3538,(R u18 Z1095 18)⟩⟩,⟨⟨Z328,(R (R Z1470 u31 31) u61 61),Z2446,Z3914⟩,⟨Z564,(R Z1794 u97 97),Z2781,Z4054⟩,⟨Z922,Z2020,(R u127 Z3154 127),Z4162⟩,⟨Z1157,Z2211,Z3639,Z1157⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1222 96),(R u76 Z2262 76),Z3763⟩,⟨Z378,(R u96 (R u78 Z1542 78) 96),(R u34 (R u18 Z2561 18) 34),Z3983⟩,⟨(R u78 Z654 78),Z1866,(R (R Z2909 u119 119) u128 128),Z4105⟩,⟨(R u18 Z983 18),Z2055,Z3319,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1271,Z2319,Z3831⟩,⟨(R u1 Z426 1),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u124 Z2678 124),Z4018⟩,⟨(R (R Z748 u31 31) u47 47),Z1905,Z2965,Z4123⟩,⟨Z1051,Z2106,Z3460,Z1051⟩⟩,⟨⟨(R u78 Z287 78),(R u59 Z1356 59),Z2361,Z3899⟩,⟨(R u76 Z539 76),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z4039⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3037 59) 63),Z4142⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3543,(R u82 Z1109 82)⟩⟩,⟨⟨Z334,Z1484,(R (R Z2458 u47 47) u64 64),Z3963⟩,⟨(R (R u76 Z613 76) u80 80),(R u34 Z1810 34),Z2788,Z4059⟩,⟨Z936,Z2028,(R u127 Z3164 127),Z936⟩,⟨(R Z1177 u119 119),(R (R Z2221 u111 111) u123 123),Z3682,(R Z1177 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1185,(R (R Z2247 u12 12) u60 60),Z3726⟩,⟨Z344,Z1498,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3970⟩,⟨Z630,(R u98 Z1828 98),Z2804,Z4079⟩,⟨Z961,Z2041,(R (R Z3199 u61 61) u64 64),Z961⟩⟩,⟨⟨(R u65 Z129 65),Z1227,(R u124 (R u76 Z2269 76) 124),Z3794⟩,⟨Z391,(R u127 (R u96 Z1588 96) 127),Z2594,Z3996⟩,⟨(R u78 Z707 78),Z1882,Z2945,Z4110⟩,⟨(R u82 Z1000 82),Z2062,Z3335,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1282,(R Z2326 u111 111),Z3854⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2683,Z4025⟩,⟨(R (R Z773 u80 80) u111 111),(R u98 Z1937 98),Z2997,Z4128⟩,⟨Z1063,(R Z2116 u97 97),Z3488,Z1063⟩⟩,⟨⟨Z305,(R (R Z1390 u92 92) u123 123),Z2367,Z3906⟩,⟨(R u76 Z547 76),Z1779,Z2751,Z4044⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4152⟩,⟨(R u82 Z1121 82),(R u59 Z2180 59),Z3594,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,Z2254,Z3739⟩,⟨Z349,(R u96 (R u78 Z1529 78) 96),Z2525,Z3975⟩,⟨(R u78 Z646 78),(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z4091⟩,⟨Z966,Z2045,(R Z3225 u128 128),Z966⟩⟩,⟨⟨(R u76 Z175 76),Z1236,(R (R Z2297 u47 47) u61 61),Z3806⟩,⟨(R Z401 u80 80),(R u127 Z1597 127),Z2630,Z4006⟩,⟨(R (R u78 Z719 78) u80 80),Z1892,Z2955,Z4115⟩,⟨(R Z1021 u92 92),Z2091,Z3352,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),Z2331,Z3874⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z2696,Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R u124 Z3007 124),Z4134⟩,⟨Z1071,(R u98 Z2145 98),Z3505,Z1071⟩⟩,⟨⟨Z314,Z1447,(R u78 Z2374 78),Z3911⟩,⟨Z556,Z1790,Z2756,Z4049⟩,⟨(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),(R u127 Z3151 127),Z4157⟩,⟨(R (R Z1153 u31 31) u55 55),Z2198,Z3620,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1216 96),(R u76 Z2258 76),Z3759⟩,⟨Z361,(R u96 Z1539 96),(R u34 (R u18 Z2551 18) 34),Z3980⟩,⟨(R u78 Z651 78),Z1850,Z2904,Z4101⟩,⟨(R u18 Z971 18),Z2052,(R (R u127 (R (R (R Z3263 u111 111) u119 119) u123 123) 127) u128 128),(R u18 Z971 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1262,Z2308,Z3827⟩,⟨(R Z405 u80 80),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z2646 u119 119) u123 123),Z4012⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1900 u97 97),(R Z2961 u123 123),Z4119⟩,⟨Z1032,Z2100,Z3395,Z1032⟩⟩,⟨⟨(R u78 Z275 78),(R u82 Z1332 82),Z2356,Z3879⟩,⟨Z512,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z4034⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,(R u63 (R u59 Z3031 59) 63),Z4138⟩,⟨Z1100,(R u98 Z2154 98),Z3539,Z1100⟩⟩,⟨⟨Z330,(R (R Z1471 u31 31) u61 61),Z2450,Z3915⟩,⟨(R u76 Z593 76),(R Z1795 u97 97),Z2782,Z4055⟩,⟨Z924,Z2021,(R u127 Z3161 127),Z4164⟩,⟨Z1158,(R (R Z2217 u111 111) u123 123),Z3641,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1223 96),(R u124 (R u76 Z2265 76) 124),Z3764⟩,⟨Z382,(R u78 Z1545 78),(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨Z657,Z1872,(R (R Z2910 u119 119) u128 128),Z4106⟩,⟨(R u18 Z985 18),Z2056,Z3325,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,Z2320,Z3832⟩,⟨(R u65 Z434 65),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2679,Z4020⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1910 34),(R Z2989 u60 60),Z4124⟩,⟨Z1052,Z2109,Z3462,Z1052⟩⟩,⟨⟨(R u78 Z288 78),(R u59 Z1357 59),(R u78 Z2362 78),Z3900⟩,⟨(R u76 Z542 76),Z1746,(R Z2747 u119 119),Z4040⟩,⟨(R u82 Z901 82),(R (R Z1983 u47 47) u55 55),(R (R u59 Z3042 59) u60 60),Z4144⟩,⟨(R u82 Z1113 82),Z2166,Z3553,(R u82 Z1113 82)⟩⟩,⟨⟨Z335,Z1494,(R (R Z2459 u47 47) u64 64),Z3964⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u34 Z1813 34),Z2789,Z4060⟩,⟨Z941,Z2029,(R u127 Z3165 127),Z941⟩,⟨(R Z1179 u119 119),(R (R Z2222 u111 111) u123 123),Z3684,(R Z1179 u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
