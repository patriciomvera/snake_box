import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128653061865496) (lf 155655) (lf 155655)) (lf 7315365933) (lf 50033618214931) (lf 63228563054643)) (node (node (lf 114910844690577) (lf 119858445107246) (lf 114910844690577) (lf 114910844690577)) (lf 16308936883) (lf 138003407855819) (lf 1720445433782452286)) (node (node (lf 121508719763613) (lf 131956025983066) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472885) (lf 123710025113761) (lf 3522875)) (node (lf 352291) (lf 14698520779) (lf 13355938164705535475786) (lf 3506545))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 34637904994319) (lf 14295916693) (lf 68727329415221)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 1368215) (lf 51133398229021) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 16912449637) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 614467) (lf 827491) (lf 3244369)) (node (lf 1876149) (lf 13758980237) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 42333143965709) (lf 128653464518686) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688749) (lf 12617996333166656897046) (lf 16980599019)) (node (node (lf 10330573015638421454856) (lf 16241918066) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11584834534455804051482) (lf 123709890928797) (lf 3359007)) (node (lf 53328528793629) (lf 1876173) (lf 13208364209916567142438) (lf 3318163)) (node (lf 7046766631) (lf 114362766901390) (lf 9298240007368016167116) (lf 9663963152))) (node (node (node (lf 9731956871) (lf 15033720928) (lf 9731956871) (lf 9731956871)) (lf 106114751766673) (lf 123709622493337) (lf 14020102025498287898684)) (node (node (lf 50029859659787) (lf 16241942642) (lf 50029859659787) (lf 50029859659787)) (lf 68723570860085) (lf 6376054815) (lf 3522857)) (node (lf 123705863954577) (lf 5973352521) (lf 7584161865) (lf 3309929)) (node (lf 58827026554891) (lf 15101206729) (lf 62129722695729) (lf 138548129792016)))) (node (node (node (node (lf 13020446854) (lf 86871887822876) (lf 13020446854) (lf 13020446854)) (lf 11611234445) (lf 102158438002440724053245970) (lf 1666395090623021106)) (node (node (lf 3422724115) (lf 126455514972206) (lf 3422724115) (lf 3422724115)) (lf 4094074931) (lf 9224371956933029675210) (lf 8658067569)) (node (node (lf 8117414157133615939724) (lf 15369764960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 1013431976714764448) (lf 3178821)) (node (lf 1400995) (lf 1679437) (lf 130307900334251) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 10940039198) (lf 13745036271623) (lf 13745036271623)) (lf 91277957943850287122169870) (lf 16443482325) (lf 139104664576213)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 1581225) (lf 68725987057741) (lf 3514795)) (node (node (lf 88521357582479) (lf 133056342933606) (lf 88521357582479) (lf 88521357582479)) (lf 1663171) (lf 1876195) (lf 3408215)) (node (lf 56628003266567) (lf 14027415751) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 112160656195725) (lf 11677319203) (lf 112160656195725) (lf 112160656195725)) (lf 62125695672337) (lf 53332287348821) (lf 16846315739)) (node (node (lf 10805780617) (lf 14630469699) (lf 10805780617) (lf 10805780617)) (lf 103916399648939) (lf 139103053717661) (lf 3490079)) (node (lf 18143888220177) (lf 56630687899719) (lf 128108608413863) (lf 3473761)) (node (lf 1384615) (lf 1712209) (lf 7584211051) (lf 12886081552))) (node (node (node (lf 96217938911367) (lf 15704342563) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607913) (lf 51133398278219) (lf 1139548161054703836)) (node (node (lf 120409073885339) (lf 827478) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810909) (lf 1827035) (lf 3408175)) (node (lf 123705863938201) (lf 14564270279) (lf 132506789404841) (lf 3506539)) (node (lf 102816082665643) (lf 15101206673) (lf 111225898279995991998988336) (lf 10939990040)))) (node (node (node (node (lf 4764852231) (lf 12886179868) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 133055135768770) (lf 1126034063570518194)) (node (node (lf 3422773267) (lf 138550143057966) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 9224371956382669815962) (lf 8657969249)) (node (node (lf 18144022454295) (lf 133055940280416) (lf 18144022454295) (lf 18144022454295)) (lf 4228341807) (lf 63229100089443) (lf 3342661)) (node (lf 1384611) (lf 6241787981) (lf 129207851638955) (lf 3408249))) (node (node (node (lf 900812294652502150) (lf 10603749406) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 48934106587207) (lf 1135041812513980596)) (node (node (lf 87421443301511) (lf 1572950) (lf 87421443301511) (lf 87421443301511)) (lf 12953395353) (lf 105181121517887267174711324) (lf 3244301)) (node (node (lf 720663361889681550) (lf 138554169589866) (lf 720663361889681550) (lf 720663361889681550)) (lf 11953940565911115726914) (lf 1892455) (lf 3539287)) (node (lf 11342766215) (lf 14027382927) (lf 132507057873101) (lf 3408255))) (node (node (node (lf 25839664226315) (lf 1572899) (lf 25839664226315) (lf 25839664226315)) (lf 97318524526737) (lf 53332287348761) (lf 16846119099)) (node (node (lf 17044376608779) (lf 1876163) (lf 17044376608779) (lf 17044376608779)) (lf 138001260044443) (lf 9298167940976811278492) (lf 3260709)) (node (lf 88521357631641) (lf 15503794375) (lf 127558852591782) (lf 3162467)) (node (lf 1384585) (lf 62128917192777) (lf 7449960495) (lf 119856431841296))) (node (node (node (lf 783713206245908614) (lf 16241279011) (lf 783713206245908614) (lf 783713206245908614)) (lf 8855234388183685070992) (lf 12765570287955625000986) (lf 9335178535360133824700)) (node (node (lf 119859250954395) (lf 16107044950) (lf 119859250954395) (lf 119859250954395)) (lf 106115557187757) (lf 53332555800609) (lf 3162419)) (node (lf 106113677861009) (lf 14027399305) (lf 1925227) (lf 3211631)) (node (lf 837765199746654370) (lf 132506252353737) (lf 132506990739664) (lf 10201096216)))) (node (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 7852433491) (lf 2007157)) (node (node (lf 46731190542357) (lf 12482953274) (lf 46731190542357) (lf 46731190542357)) (lf 16443220149) (lf 68725987057755) (lf 3227907)) (node (node (lf 34636696870935) (lf 15705350250) (lf 34636696870935) (lf 34636696870935)) (lf 12953559201) (lf 133606435250403) (lf 3342663)) (node (lf 1482921) (lf 100344827939109294114947084) (lf 1062978719843958954) (lf 3506553))) (node (node (node (lf 5033287691) (lf 123155906297886) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 52232641470535) (lf 206716776906856)) (node (node (lf 86871620378758) (lf 1876160) (lf 86871620378758) (lf 86871620378758)) (lf 34638710399019) (lf 123709890977949) (lf 3293461)) (node (lf 999886538786652302) (lf 1679561) (lf 57731273252903) (lf 3473755)) (node (lf 15503581351) (lf 14966939791) (lf 130307900154029) (lf 3539327))) (node (node (node (lf 25840603750407) (lf 1335382) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849705) (lf 5973385241) (lf 68726792364093)) (node (node (lf 50031738724379) (lf 15705071722) (lf 50031738724379) (lf 50031738724379)) (lf 1126003273486385306) (lf 6510338135) (lf 3211559)) (node (lf 88521357598865) (lf 1646665) (lf 62129454243913) (lf 3359079)) (node (lf 58827026571307) (lf 12396716465226405969936) (lf 62129856946281) (lf 126453501706256))) (node (node (node (lf 97316511015053) (lf 12886327342) (lf 97316511015053) (lf 97316511015053)) (lf 63225878437907) (lf 138003542139083) (lf 1056831)) (node (node (lf 51131384569877) (lf 14630559834) (lf 51131384569877) (lf 51131384569877)) (lf 103916399599773) (lf 106390194929471084095471648) (lf 3391803)) (node (lf 8264866511433774596240) (lf 58829040082955) (lf 59930565173323) (lf 3408241)) (node (lf 1417261) (lf 50033618231379) (lf 1085497268139327664) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131951596797976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234829) (lf 63227757748243) (lf 1666395641519816786)) (node (node (lf 6493974569610265067656) (lf 123156980039726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213615283) (lf 120410684874907) (lf 2056415)) (node (node (lf 6936696433977169445004) (lf 133055537627226) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 123709890961617) (lf 3277117)) (node (lf 417827) (lf 15772262603) (lf 13355938164705535475754) (lf 3359091))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 34637770743847) (lf 14832836821) (lf 8389566549)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 11946737814) (lf 68725718605853) (lf 3416479)) (node (node (lf 86441664369572064459407374) (lf 16913309820) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 680003) (lf 860261) (lf 3162451)) (node (lf 1026919682631073954) (lf 14832771277) (lf 62129722712141) (lf 3391869))) (node (node (node (lf 9887797121270329483274) (lf 131951999451166) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189333009) (lf 12617996333166656798742) (lf 16980599003)) (node (node (lf 10330573015638421438472) (lf 16913006716) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11584834534455803985946) (lf 139103322218701) (lf 3408159)) (node (lf 18144022437905) (lf 1876181) (lf 13208364209366475784230) (lf 3375457)) (node (lf 7046832169) (lf 122059750981774) (lf 8855504637150434525356) (lf 10939924496))) (node (node (node (lf 96217938927759) (lf 1876131) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607917) (lf 123709622395033) (lf 139105067180253)) (node (node (lf 50031738740763) (lf 16913031292) (lf 50031738740763) (lf 50031738740763)) (lf 33539064438813) (lf 15101321435) (lf 3162411)) (node (lf 123708011454623) (lf 7047094345) (lf 7584161833) (lf 3359083)) (node (lf 58827831861259) (lf 16174948553) (lf 62129454063665) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 102158438020455122562727954) (lf 134706483716307)) (node (node (lf 1812127763) (lf 128654538260526) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 8191345281055680184474) (lf 8658067553)) (node (node (lf 8117414155484147122316) (lf 126458870415456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905906333) (lf 1013431976714698912) (lf 3195205)) (node (lf 1466531) (lf 5436448843) (lf 130307900137643) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 95668115193886) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943850287122137102) (lf 14832803989) (lf 139104664576181)) (node (node (lf 47830433718279) (lf 138550948364346) (lf 47830433718279) (lf 47830433718279)) (lf 1581209) (lf 68725987057693) (lf 3547567)) (node (node (lf 122606352326799) (lf 138553901154406) (lf 122606352326799) (lf 122606352326799)) (lf 1728707) (lf 1908965) (lf 3424599)) (node (lf 10846892702916925472774) (lf 14966989003) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 112161729937549) (lf 11678277678) (lf 112161729937549) (lf 112161729937549)) (lf 62125695639569) (lf 5973401685) (lf 16846315707)) (node (node (lf 7969714099905612644488) (lf 14631329882) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816351084699) (lf 139103053652125) (lf 3522847)) (node (lf 53328528777241) (lf 56630687883271) (lf 127558852821190) (lf 3490145)) (node (lf 15637749927) (lf 62128917192781) (lf 7584211047) (lf 9664225296))) (node (node (node (lf 10671480967) (lf 15704809578) (lf 10671480967) (lf 10671480967)) (lf 132503030800529) (lf 51133398278171) (lf 1139548161054703804)) (node (node (lf 120409073901723) (lf 1876054) (lf 120409073901723) (lf 120409073901723)) (lf 68723570745373) (lf 14967070879) (lf 3457327)) (node (lf 106113677893777) (lf 15638012103) (lf 132506789159081) (lf 3178861)) (node (lf 129204361732267) (lf 16174948497) (lf 111225898279995991730552880) (lf 95667712540696)))) (node (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 1744981) (lf 1126034063570387122)) (node (node (lf 5570453523) (lf 12886425658) (lf 5570453523) (lf 5570453523)) (lf 1548469) (lf 1810525) (lf 3162371)) (node (node (lf 18144022454287) (lf 138553498501216) (lf 18144022454287) (lf 18144022454287)) (lf 4228341791) (lf 106993846205060452603936802) (lf 3162439)) (node (lf 1417379) (lf 7315529805) (lf 138004481532075) (lf 3424633))) (node (node (node (lf 900812294652559497) (lf 13087522846) (lf 900812294652559497) (lf 900812294652559497)) (lf 96218744414351) (lf 48934106587159) (lf 1103514964915290292)) (node (node (lf 10671562903) (lf 14631305306) (lf 10671562903) (lf 10671562903)) (lf 105565197238424) (lf 123709890978005) (lf 3326221)) (node (node (lf 999887088878043286) (lf 133057014022256) (lf 999887088878043286) (lf 999887088878043286)) (lf 1646787) (lf 57731273482311) (lf 3359067)) (node (lf 15503532199) (lf 14966988943) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 25839664226311) (lf 1573027) (lf 25839664226311) (lf 25839664226311)) (lf 132503030849709) (lf 5973401673) (lf 9298289549712696230074)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3309861)) (node (lf 88521357631633) (lf 13490512007) (lf 127008761233574) (lf 3195235)) (node (lf 1908905) (lf 53331750363153) (lf 7449927727) (lf 123154966773776))) (node (node (node (lf 1187857) (lf 16241680498) (lf 1187857) (lf 1187857)) (lf 8855301943827363070096) (lf 12765570287955624935450) (lf 1139544861982818492)) (node (node (lf 1286173) (lf 16241279062) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 53332555735073) (lf 3277107)) (node (lf 123705863905425) (lf 15638143177) (lf 61030211084387) (lf 3244399)) (node (lf 1053937981860438178) (lf 132506252353681) (lf 132506990739632) (lf 13087473688)))) (node (node (node (node (lf 10134610055) (lf 15369207836) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 14564368595) (lf 8389566579)) (node (node (lf 10182981059645553156114) (lf 119859250413626) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154581) (lf 53332555816989) (lf 3260675)) (node (node (lf 86441664234464075638292494) (lf 16107044965) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12953460897) (lf 8634112179769926238370) (lf 3162443)) (node (lf 1876137) (lf 14027432139) (lf 1126029664986939562) (lf 3539321))) (node (node (node (lf 5033385995) (lf 10604027934) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 52232641470487) (lf 206716776906840)) (node (node (lf 1253401) (lf 15436611686) (lf 1253401) (lf 1253401)) (lf 33539064487963) (lf 139103053766869) (lf 3424537)) (node (lf 1318945) (lf 1745097) (lf 61029808365639) (lf 3490139)) (node (lf 15503515783) (lf 14966907023) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 9961448974183116652550) (lf 14630469667) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 106114751783057) (lf 6510288969) (lf 14020102025498824900700)) (node (node (lf 32437673615379) (lf 16107044931) (lf 32437673615379) (lf 32437673615379)) (lf 1126002723126591642) (lf 6510338079) (lf 3326247)) (node (lf 106113677910169) (lf 5436416071) (lf 62129454243881) (lf 3408231)) (node (lf 58827831877675) (lf 15101206733) (lf 62129856946257) (lf 128652524994576))) (node (node (node (lf 97317584773263) (lf 11677491246) (lf 97317584773263) (lf 97317584773263)) (lf 11289668610479358230546) (lf 121510733373595) (lf 909407)) (node (node (lf 85837127663781805736280076) (lf 15369715802) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021037) (lf 106390194929471083827036192) (lf 3440955)) (node (lf 8265006124671624773776) (lf 58829979607051) (lf 59930564976683) (lf 3441009)) (node (lf 4094009387) (lf 63227757764691) (lf 1990771) (lf 10201374744))))) (node (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 63228026183699) (lf 1666395641519816754)) (node (node (lf 7674638256168252850316) (lf 11677769774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16308986035) (lf 138003407855771) (lf 2048222)) (node (node (lf 8117288054694580748428) (lf 138553095848026) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 123709890896033) (lf 3350935)) (node (lf 811043) (lf 15772377291) (lf 13355938164705535279146) (lf 3391859))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 61026049810447) (lf 16443449557) (lf 8389566517)) (node (node (lf 47830433718291) (lf 128655343566906) (lf 47830433718291) (lf 47830433718291)) (lf 1581237) (lf 68725987057749) (lf 3449251)) (node (node (lf 88521357615247) (lf 128658296356966) (lf 88521357615247) (lf 88521357615247)) (lf 811075) (lf 893029) (lf 3342675)) (node (lf 1368103) (lf 15906513101) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 9887797121271134814221) (lf 133051511095326) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 62125695688745) (lf 12617996332616565440534) (lf 16980598971)) (node (node (lf 10805780631) (lf 704579) (lf 10805780631) (lf 10805780631)) (lf 11584825526706189451290) (lf 123709890863261) (lf 3440927)) (node (lf 53328528793625) (lf 1026937276964864194) (lf 128108608643271) (lf 3408225)) (node (lf 10920940892388331929608) (lf 122059750949006) (lf 9298226494919463764140) (lf 95667175669776))) (node (node (node (lf 10671497359) (lf 15435874339) (lf 10671497359) (lf 10671497359)) (lf 132503030833297) (lf 119311240331416) (lf 139105067180221)) (node (node (lf 102815008792731) (lf 14630469718) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860077) (lf 1843423) (lf 3244331)) (node (lf 88521223381137) (lf 7047028745) (lf 108807456308923179341512744) (lf 3391851)) (node (lf 90067113590792198824411146) (lf 14027399313) (lf 111225898279995991999184976) (lf 86871619387416)))) (node (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 133605361361107) (lf 138005018599603)) (node (node (lf 3422740499) (lf 131953073193006) (lf 3422740499) (lf 3422740499)) (lf 1482931) (lf 9224371956933029675162) (lf 1056881)) (node (node (lf 8117414157133615890572) (lf 128657893703776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298010295745849426076) (lf 1013431976446263456) (lf 3227973)) (node (lf 1859747) (lf 6241755211) (lf 138004481728715) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 102265185058846) (lf 40133852274697) (lf 40133852274697)) (lf 91277957943849737030778894) (lf 16443416725) (lf 134706483601589)) (node (node (lf 47830836371475) (lf 1572931) (lf 47830836371475) (lf 47830836371475)) (lf 1384601) (lf 68725718556701) (lf 3383707)) (node (node (lf 87421577519247) (lf 131957099724906) (lf 87421577519247) (lf 87421577519247)) (lf 1859779) (lf 1941733) (lf 3473751)) (node (lf 10847144904496058220550) (lf 14027415695) (lf 110016382146554406048989228) (lf 3359103))) (node (node (node (lf 1171471) (lf 12482723875) (lf 1171471) (lf 1171471)) (lf 11215841098488869093392) (lf 53332287348809) (lf 16846250203)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 138001260109995) (lf 8265136760400524181660) (lf 3178789)) (node (lf 53328528777233) (lf 12027664485213765386246) (lf 127558852821158) (lf 3514795)) (node (lf 1450153) (lf 53331750395921) (lf 7584210991) (lf 13087408144))) (node (node (node (lf 11745222791) (lf 16107044899) (lf 11745222791) (lf 11745222791)) (lf 132504104607889) (lf 12765570287955625001034) (lf 1139548161054572732)) (node (node (lf 102265185861787) (lf 15435874390) (lf 102265185861787) (lf 102265185861787)) (lf 11658617006051033448476) (lf 1826975) (lf 3522863)) (node (lf 123705863938193) (lf 14564335817) (lf 1049465172316979368) (lf 3309933)) (node (lf 129205167038635) (lf 132506252353741) (lf 132507057856721) (lf 102264782405656)))) (node (node (node (node (lf 4764917767) (lf 10469687324) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 5973385299) (lf 1099011914909499570)) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (lf 1482901) (lf 53332555817045) (lf 3187075)) (node (node (lf 18144022421519) (lf 15436914790) (lf 18144022421519) (lf 18144022421519)) (lf 4228243487) (lf 106994141352965631956762658) (lf 3211591)) (node (lf 1482915) (lf 7315628109) (lf 1126029664987136202) (lf 3449251))) (node (node (node (lf 2885787659) (lf 10603905054) (lf 2885787659) (lf 2885787659)) (lf 96768768688294) (lf 52232775721031) (lf 1135041811574325428)) (node (node (lf 10268893319) (lf 15033958496) (lf 10268893319) (lf 10268893319)) (lf 1531963) (lf 123709890977997) (lf 3244303)) (node (node (lf 999887088878043278) (lf 138554572243056) (lf 999887088878043278) (lf 999887088878043278)) (lf 1679555) (lf 57731273482279) (lf 3391835)) (node (lf 127004935774343) (lf 14966939847) (lf 139104127639757) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 1597603) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783081) (lf 5973401625) (lf 2072701)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 1126003273486450858) (lf 1826911) (lf 3326245)) (node (lf 106113677910173) (lf 15503777927) (lf 1908841) (lf 3309923)) (node (lf 1400875) (lf 62127843385361) (lf 13503521126143666995246) (lf 9664503824))) (node (node (node (lf 44533509398537) (lf 16912769148) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 12765570287405265141786) (lf 1056879)) (node (node (lf 33537319477275) (lf 16912449622) (lf 33537319477275) (lf 33537319477275)) (lf 139101174472891) (lf 106390194929471084095537232) (lf 3309875)) (node (lf 123708011454617) (lf 1663051) (lf 61030211084363) (lf 3285391)) (node (lf 1053944578930204834) (lf 8855446076609772716176) (lf 132506990543024) (lf 10201251864)))) (node (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 34637904994347) (lf 14832804051) (lf 7852679253)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 1466535) (lf 51133398294557) (lf 3293443)) (node (node (lf 86441664369572614550798358) (lf 16108003440) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115489988768) (lf 8929260084949279064226) (lf 3342667)) (node (lf 1482925) (lf 14832738507) (lf 1126029114627145898) (lf 3187075))) (node (node (node (lf 5033517067) (lf 15369224222) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 47834326425623) (lf 206716776808536)) (node (node (lf 48929945346057) (lf 15705047146) (lf 48929945346057) (lf 48929945346057)) (lf 32439015923739) (lf 139103053766861) (lf 3522841)) (node (lf 18144022470681) (lf 1876169) (lf 13208364209916567371846) (lf 3539291)) (node (lf 8486285992611741450374) (lf 122059750981830) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 87420906365063) (lf 14631067738) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 6510288921) (lf 14020102025498824900668)) (node (node (lf 50029859659795) (lf 16107724912) (lf 50029859659795) (lf 50029859659795)) (lf 1548349) (lf 6376087639) (lf 3424553)) (node (lf 123705863954585) (lf 7047028807) (lf 7047274569) (lf 3424615)) (node (lf 32438747488267) (lf 16174948557) (lf 62129856913489) (lf 131951059927056))) (node (node (node (lf 114910844559503) (lf 13087653934) (lf 114910844559503) (lf 114910844559503)) (lf 11289920812058490978322) (lf 138003542139035) (lf 909375)) (node (node (lf 103914654638235) (lf 126458467762266) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021021) (lf 106390194929469984315408416) (lf 3473723)) (node (lf 8265006124671624741008) (lf 12175256454401242972170) (lf 61030076801099) (lf 3457393)) (node (lf 7315234859) (lf 63227623530515) (lf 64329148555315) (lf 15369175064))))) (node (node (node (node (node (lf 1597575) (lf 138548666662936) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 102157552558725185994768402) (lf 1666395641519685682)) (node (node (lf 7674638256168252833928) (lf 15369355310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1089973376486105250) (lf 138003407790235) (lf 1056893)) (node (node (lf 8117414157133615939732) (lf 15033213024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 1013431976714764496) (lf 3547567)) (node (lf 1368227) (lf 1053962173263995074) (lf 13355938164155175485482) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 10603487262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91277957943850287122169894) (lf 14564368533) (lf 112434676543674628493180980)) (node (node (lf 17044108140551) (lf 131953878499386) (lf 17044108140551) (lf 17044108140551)) (lf 1482905) (lf 53332555767837) (lf 3482023)) (node (node (lf 122606352326811) (lf 131956831289446) (lf 122606352326811) (lf 122606352326811)) (lf 1630403) (lf 958565) (lf 3359063)) (node (lf 56628003282983) (lf 15906611405) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 138549069316126) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 1777753) (lf 16846315755)) (node (node (lf 10805780629) (lf 1597526) (lf 10805780629) (lf 10805780629)) (lf 11584834533905444192282) (lf 139103322218653) (lf 3473695)) (node (lf 53328528793617) (lf 1630279) (lf 128108608643239) (lf 3440993)) (node (lf 11879653543) (lf 122059348295822) (lf 9298240007367613317292) (lf 102264245534736))) (node (node (node (lf 11745239183) (lf 15436374118) (lf 11745239183) (lf 11745239183)) (lf 106114751733905) (lf 1794139) (lf 139104664395965)) (node (node (lf 120407194837147) (lf 15033172054) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 15101321375) (lf 3359023)) (node (lf 106113677893785) (lf 14027399367) (lf 132506789404873) (lf 3457387)) (node (lf 90068884478223274941366282) (lf 16175079633) (lf 111225898279995991999184944) (lf 10200834072)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 119860996235458) (lf 1126034063570518226)) (node (node (lf 5570224147) (lf 133052584837166) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 9224371956933029609626) (lf 1056865)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (lf 9298023808193998979228) (lf 1859683) (lf 3293509)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 138004481728683) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 12886196254) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510351) (lf 52232775721043) (lf 139104664330421)) (node (node (lf 47830836371463) (lf 1597632) (lf 47830836371463) (lf 47830836371463)) (lf 12953493657) (lf 68725718491165) (lf 3490059)) (node (node (lf 122606218076303) (lf 133056611369066) (lf 122606218076303) (lf 122606218076303)) (lf 630857) (lf 2007269) (lf 3490135)) (node (lf 11745435815) (lf 14966988999) (lf 139104396091627) (lf 3383707))) (node (node (node (lf 17043571204107) (lf 12483584058) (lf 17043571204107) (lf 17043571204107)) (lf 106114751783085) (lf 6510288983) (lf 16846250171)) (node (node (lf 17044376608787) (lf 15033983072) (lf 17044376608787) (lf 17044376608787)) (lf 138001260109979) (lf 9298167940976811344028) (lf 3195173)) (node (lf 53328528744465) (lf 12027736542807803314182) (lf 1044962122311188646) (lf 3539297)) (node (lf 15637815465) (lf 62127843418129) (lf 7449960551) (lf 9664380944))) (node (node (node (lf 11745353871) (lf 16107462768) (lf 11745353871) (lf 11745353871)) (lf 7084346957107568115856) (lf 104575551798932480008470554) (lf 1139548160517701820)) (node (node (lf 119857371906203) (lf 15704342614) (lf 119857371906203) (lf 119857371906203)) (lf 106115557187765) (lf 1843297) (lf 3211569)) (node (lf 123708011454621) (lf 15638077641) (lf 1080992018976014504) (lf 3162479)) (node (lf 129205167055019) (lf 123709085556881) (lf 132507057660081) (lf 12886147096)))) (node (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 6241820755) (lf 1126033512673722546)) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (lf 2007221) (lf 53332555817037) (lf 3195139)) (node (node (lf 17044242358287) (lf 15704342629) (lf 17044242358287) (lf 17044242358287)) (lf 12953559217) (lf 106994141370980030466244642) (lf 3293511)) (node (lf 1417385) (lf 7315496973) (lf 1126029664987136170) (lf 3473785))) (node (node (node (lf 2885804043) (lf 119857371365406) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 48934106488855) (lf 1693423836420964440)) (node (node (lf 10671546503) (lf 1572965) (lf 10671546503) (lf 10671546503)) (lf 34638710399027) (lf 139103322218715) (lf 3522833)) (node (node (lf 999887088878010510) (lf 138554706460786) (lf 999887088878010510) (lf 999887088878010510)) (lf 1745091) (lf 61029942616135) (lf 3440987)) (node (lf 11745419399) (lf 13624729743) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 25840603750411) (lf 704547) (lf 25840603750411) (lf 25840603750411)) (lf 97318524493969) (lf 6510288981) (lf 68727329366109)) (node (node (lf 32437539397643) (lf 15704342595) (lf 32437539397643) (lf 32437539397643)) (lf 1126003273486450842) (lf 6510338139) (lf 3162407)) (node (lf 123705863954589) (lf 1035937878814244998) (lf 7584161895) (lf 3342691)) (node (lf 32438747504683) (lf 62128917192721) (lf 1974385) (lf 15369109520))) (node (node (node (lf 82209907429036952849072136) (lf 102266258800686) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878454323) (lf 122610379350171) (lf 1056863)) (node (node (lf 51129237069845) (lf 123159932829786) (lf 51129237069845) (lf 51129237069845)) (lf 103916399665309) (lf 106390194929471084095537184) (lf 3359035)) (node (lf 123708011454609) (lf 58829979623499) (lf 61030211084331) (lf 3375473)) (node (lf 1053944579064422562) (lf 1728595) (lf 132506722107568) (lf 119856968712216)))) (node (node (node (node (lf 13355835527) (lf 128653330300956) (lf 13355835527) (lf 13355835527)) (lf 34637904994343) (lf 16443416787) (lf 7852679221)) (node (node (lf 116560313385109) (lf 12483076154) (lf 116560313385109) (lf 116560313385109)) (lf 1466519) (lf 68725718605901) (lf 3326211)) (node (node (lf 86441664369572614550798350) (lf 16242221170) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 581699) (lf 8929278099347788546210) (lf 3457357)) (node (lf 1876141) (lf 15906480331) (lf 1941613) (lf 3219847))) (node (node (node (lf 80396297311661228071944203) (lf 126454441230366) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189365777) (lf 12617996333166656897094) (lf 16980599027)) (node (node (lf 10330573015638421454868) (lf 16107700336) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11584834534455804051498) (lf 139103322218709) (lf 3522845)) (node (lf 18144022470673) (lf 1745101) (lf 13208364209916567371814) (lf 3244381)) (node (lf 3288670247) (lf 999913480043151502) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 96216999387271) (lf 15033172003) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 5973286937) (lf 14020102025498824769596)) (node (node (lf 32437673615371) (lf 16241279043) (lf 32437673615371) (lf 32437673615371)) (lf 33539064504349) (lf 6376087583) (lf 3457321)) (node (lf 106113677910161) (lf 4899528713) (lf 7047274537) (lf 3457383)) (node (lf 58827831894059) (lf 14027432081) (lf 62129722695761) (lf 133050571571216))) (node (node (node (lf 114909770817673) (lf 11677646894) (lf 114909770817673) (lf 114909770817673)) (lf 12550840499) (lf 122610245066907) (lf 778303)) (node (node (lf 121506840682651) (lf 128657491050586) (lf 121506840682651) (lf 121506840682651)) (lf 106115557138589) (lf 123710025212065) (lf 3506491)) (node (lf 319523) (lf 12175328511995280900106) (lf 61030076604459) (lf 3482023)) (node (lf 4094042157) (lf 63228026216531) (lf 64329148424243) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e63e982471105 0x24ee3e4824710f1 0x24f618f83250a79 0x24fe0bf81850a7d) (w 0xf0a4a0c36d0689 0x17aa4a1c3c706ce 0x173444449459276 0x174c4464947924e)) (q (w 0x1d624a3c9470b96 0x1ebc36047598f5e 0x252e2ab890a9293 0x2536487845d1005) (w 0x1e5a4a7c3df0785 0x25463af86390d4e 0x1e4a4a9c0cd05ad 0x1e543bd49558f2a))) (q (q (w 0x25662f589578f26 0x1b9a4adc5190a95 0x25243c746e78f5e 0x257e3ca874692bb) (w 0x258e27d89618f26 0x155c31b49658c76 0x25a64a4874292cf 0x25ae35687ad0d01)) (q (w 0x25b635287930c75 0x1d0c4b7c7af0f59 0x25ce27d89718d02 0x14f44bac7590f1d) (w 0x25de2e5855712ce 0x1d0c4bcc7af0ded 0x249c1eb87d892f7 0x25fe353875e92fb)))) (q (q (q (w 0x25bc3c749818a86 0x18e24c1c68112df 0xe1424449858f1e 0x25464a8853e930f) (w 0x25024c4c1cb0add 0x262e1e289418736 0x1eb44c6c7af0eed 0xf7c1f28344931f)) (q (w 0x2646354879887cb 0x8ea4c9c6ab0d95 0x182c2ca499583de 0x26663738776932f) (w 0x33416c499b844e 0x240424d8820933b 0x26863db8680933f 0x1b2c34086ab0f71))) (q (q (w 0x1bac3bf86c68d97 0x26961a383c49347 0x269e1eb814f09f5 0x22c24d4c31110f1) (w 0x173c49349ab889e 0x136447249ad8b92 0x137447b49af89ae 0x47a4d7c9af11ce)) (q (w 0x262c1e349b181c6 0x25162ab89449317 0x224d9c1df0451 0x1e7437849b58316) (w 0x63c13e86cd0de3 0xdac2a4856c936f 0x26e614b86348a93 0x1a1c31282e10cb9))))) (q (q (q (q (w 0x17dc1d285f29377 0x9142b185e6937b 0x18f44ab85e6937f 0x1a1c2d085571383) (w 0x268c08f49c38b9e 0x254e16e8952938b 0x271e103820b0cd5 0x27262738163026d)) (q (w 0x272e0b381691169 0x22cc45a84b71185 0x273e2d785f0939b 0x1424285841b1281) (w 0x2506271848f091a 0x22aa4e8c1b90a99 0x68a4e9c8c305e6 0xbf444949d5855e))) (q (q (w 0x1d124e9c9d3060e 0x13e44ebc7a30f4a 0x276e1f3850c93b3 0x224eec06f0269) (w 0x224efc8c710b2 0x1e824f0c87511c6 0xc1c42349e38d5a 0x1d343a549e5905e)) (q (w 0x27a61f8850c93cf 0x20da4f5c9e30d81 0x1ebc39949ed89ba 0x1be24f7c7430e67) (w 0x27ce36189f18f4a 0x213e44b884f0011 0x2176465885d0011 0x1e824fac84f01d2)))) (q (q (q (w 0x137447a49f78e66 0x214c00449f9920a 0x233c00449fb915e 0x1a84388486190c2) (w 0x27fe36a833113fb 0x12fc500c3e10689 0x280e284850d0986 0x1a02500c4b51401)) (q (w 0xf6c2854a058f66 0x11841a284c3140f 0x28262728a0308c6 0x282e26184bf0689) (w 0x19bc506c2110639 0xac44ea4a0f860a 0x12f41c0848e93ab 0x6e411a4a118c86))) (q (q (w 0x285625b89409427 0x277a375c6a70dd5 0x1e8250bc86109b2 0x1bc4414a198dce) (w 0x22d426c88b09437 0x21fc26c8882943b 0x28861ed8344943f 0x138447a4a239172)) (q (w 0x13844584a25908e 0x137447d4a27905e 0x218c0044a2991d6 0x1222515c34510c7) (w 0x18ea516c3290656 0x9d416049919322 0x14b42978668945f 0x28ce3ca872a9463)))))) (q (q (q (q (q (w 0x28de2218a358d8a 0x1e3c51cc7af0e4d 0x28f631d84431477 0x1ed251fc313105d) (w 0x1aac3764a418efe 0x290e4c8872e8ddb 0xc14522c24f0639 0x29260dc82a2948f)) (q (w 0x1d0a25ec4bd0689 0x1e943d14a4b9472 0x293e35486c8949b 0x1aa6354874b09f1) (w 0x21d4448824f0345 0x28c44a04a519246 0x294412a88909283 0x23ac42c81a294a3))) (q (q (w 0x294e384833090b3 0x2956296852f0cd5 0x21d649188750345 0x1a860c786a10da9) (w 0x1b5627084d91071 0x2262373c6e70e85 0x217252bc89d09b2 0x13b409c4a5981d6)) (q (w 0x165a52ec06f14b7 0x190c3424a5f8a32 0x298e272868494c3 0x1ca4532c7a50e69) (w 0x211a534c47114cf 0x1a3c41c4a6b8d0e 0x29be34788b494db 0xc72538c5690aa1)))) (q (q (q (w 0x29d61828a7384c6 0x29de41584e110fd 0xd5a53cc0710789 0x13844754a7b864e) (w 0xe741a248eb907a 0x29f628583bd0652 0x29f251bca370241 0xc4c43b4a7d87b6)) (q (w 0xc444164a7f9056 0x20d253fca7f062a 0x137c47249ed93da 0x21024f6c9ed09c2) (w 0x1542540c8430b92 0x20cc0044a838372 0x22cc1ff88c0950b 0x21e2543c6510c96))) (q (q (w 0x154a544c82f062a 0x8d2545c327065a 0xf9c12985f50416 0x212c43e8008951b) (w 0x239c26d8834951f 0x144442046d58daa 0x14444864a91908a 0x206406a88f69527)) (q (w 0x14a4297860e952b 0x6f60c381bc952f 0x17d42f9836f0ad9 0x173c2e5892c9533) (w 0x6bc12a82389537 0x20fc069881c953b 0x1d343db4a9f9146 0x1b2e36581209543))))) (q (q (q (q (w 0x2a8e346868f121d 0x2a96177827f05a9 0x2a9e1b683730bed 0x22323bec6a70ef9) (w 0x222a554c92d0ba2 0x2aa655485cd0b92 0x2432555c44f10fd 0x23da556c8830ba2)) (q (w 0x2abe40c89130946 0x2ac610382150b35 0x2ace29683a50b8d 0xfd619d833f07e9) (w 0x1e3c55ac7af0ec5 0x2ae64ab863c956f 0xd541e24abb8bca 0xb9c0ef82c2957b))) (q (q (w 0x285e0358a16957f 0x1d8a3c3c7950f0d 0x1e0a3b1c5e7131a 0x1ac4ef498d8f5e) (w 0x2b0e55a87a09583 0x1e0a562c98d0eed 0xa4c186478393c6 0x2b1e3c7863c93c7)) (q (w 0x1e4c32f86a50f4d 0x2b261e483c48d4b 0xf74565c52d0b89 0x2aea566c5f70be6) (w 0x19ec33b85a10aae 0xa3414982d6959f 0x2b4e526879095a3 0x1b3456ac79d0d25)))) (q (q (q (w 0x78456bc18f0006 0x187431d4ad983b2 0x20b403287c695b7 0x2b7e035886095bb) (w 0x1e12570c2dd05ad 0x26343c74ae38f4a 0x1b52573c60515cb 0x1b52574c4d91582)) (q (w 0x1d6a56fcae915be 0x211a3adc7850f4a 0x1a4c00147858c36 0xd9c53d46938d2a) (w 0x2ba605b80088d2b 0x1de24b6c96d0f4d 0x2bb63308aeb949a 0x181a577c0230789))) (q (q (w 0x1a541e14af18c36 0x8140fa4695878e 0x2bd611d823915e7 0x1c0257bc3e30689) (w 0x14a428e46ab8d56 0x25e43d0451d831a 0x2be603581368e03 0x18f257dc385078d)) (q (w 0x2bfe27e8afd92c2 0x165a580c5570c79 0x18643344b038b5e 0x2ae655c85ea960b) (w 0x12f2583c5af0cd1 0x18ca25dc4890976 0x97442144bd884a 0x2c2e30c866c9613))))))) (q (q (q (q (q (q (w 0x1dfc3b34b0d8926 0x81c1068236961f 0x2c4e0e382369623 0x19aa3b2c7a50ec9) (w 0x10342444b158c32 0x2c661f183c4962f 0xafa58dc5ef0b85 0x159c2f84b1d8d56)) (q (w 0x26664cc8228963f 0x19ba590c59f0be1 0xcac2484b238852 0x1e743914b258652) (w 0x2bfa593c7090e47 0x18ea57fc3d70aae 0x1e7438d4b298c32 0xcc41be87090e37))) (q (q (w 0x2cb60b181329657 0x1434500c4b31401 0xf9c2834b2f8a12 0x1ac0378a8e9663) (w 0x2cd62aa863c9667 0x198259bc2f50cd9 0x1ac4fd4b398b42 0x289c26a83c71677)) (q (w 0x2cfe0128008967b 0x2cf64578853167a 0x230a5a0c4d50d09 0xd442a54b438cde) (w 0x1ac0108138968b 0x2cf45a084870012 0x22c451384dd1166 0x2cf642988af09aa)))) (q (q (q (w 0x17a25a3c4830271 0x1e543ae4b498b42 0x22bc1f08a229697 0x2d3617388109447) (w 0xf0a5a7c4230689 0x73c2b64b5180de 0x2d025a9c5f10bea 0x2d564578387090e)) (q (w 0x2d565aa838101e1 0x2d5e45984dd1161 0x2d565aa8b59870a 0x142a5adc0e7144d) (w 0x22d45aec82f02ae 0x135c26f839d0736 0x22bc26a88b3070e 0x289a5accb5916b6))) (q (q (w 0x2d645aa8b5701d6 0x2d661f385f496ab 0x2d5426a8139144d 0x2d5459d8a2696ab) (w 0x2d6e13a82a296ab 0xca5afcae50c0d 0x1fc0ae83e103a2 0x1ac0138137077e)) (q (w 0x2cf426a8a2713f6 0xd12019ca1d16aa 0x2cec09c41d1883a 0x22bc1a98008877f) (w 0x14d42c14b6190a6 0x1ba43b385e7044e 0x1ab435186a70eee 0xb0c37b86f90dfa))))) (q (q (q (q (w 0x19ec33b82e70b42 0x27ea29ac1df0cfe 0x2d5426a83c3003e 0x24ec29a46a38066) (w 0x1a9e22a863a8a6b 0x1a1229ac53510f1 0x2bd429a46ad890a 0x224c59e88531176)) (q (w 0xd540044535917a 0x193446185350dd3 0x204435684890c86 0x4e406680eb01ce) (w 0x22fc45884dd1166 0x13541d883e907ce 0x1a8c5aa8853115e 0x2d5a29aca270066))) (q (q (w 0x14d41d183450966 0x22e445786a306ce 0x2ba2019ca1d0066 0xcc29ac853115e) (w 0xf845104033944e 0x124409683c68d47 0x17a2096c4d5064e 0x168412381df1332)) (q (w 0x236444b804d1666 0x193432883c711c6 0x1f3446e812d0c86 0xef41e483e907ce) (w 0x19ec33b84d5064e 0x2864330412d8cfe 0x19dc0ef85a10452 0x2832356c67f0cf6)))) (q (q (q (w 0xf1a37bcab3042a 0xf9c1de46f980de 0x2836327859490a7 0x232e46584dd118d) (w 0x286642e84dd13bd 0x287615181c90379 0x1fa63f987e90011 0x1c22510c2930639)) (q (w 0x289e198800315aa 0x26404a802d0052 0x2560a480bf0182 0x26633382990c69) (w 0xd120c8c1910011 0xa1415143f187e2 0x14341d185088ccf 0xce419f84651567))) (q (q (w 0x27fe4ff818e95ab 0x2ba6285836d0a11 0x226a57ac4250cd1 0x232a59ec89909ba) (w 0x4b6194832b025a 0x232e43f84dd1101 0x230a28dc5290a35 0xcfc2684b558d16)) (q (w 0xf5c27d44cf899e 0x1e063a6878089a3 0xa4c0f681c90345 0xa1416b82db0546) (w 0x1234214860e96af 0xe141de4b63881a 0x2d9e25b866c96cb 0x13da5b4c66d1121)))))) (q (q (q (q (q (w 0x2db608e8b6b92d2 0x2dbe27080a90239 0x185a5b8c2e70585 0x1b0a5b9c64b050a) (w 0x25bc31d4b758f4a 0x2dde30d896f8d02 0x1ec24b8c97109ed 0x1a042368b7994ca)) (q (w 0x2dee26b868b0932 0xb0a5bec02b0181 0x27ce0698b6f13e6 0x18222e2c3a70b89) (w 0x18da15ec587057a 0x152c30785550c32 0x2e0613485f296ff 0x2e0e2e485a10b01))) (q (q (w 0x13ea429c4e510a5 0x4725c2c4431496 0x1cd25c3c0e30626 0x11cc5c3873596ea) (w 0xfe45134b7581c6 0x11841a24b898802 0xfb41f84b8b88c6 0x17c410885c487e3)) (q (w 0x1dfc39c45c58bee 0x1d9e2c3846d0ece 0x4725c6c96909f5 0x18f25c7c31301a6) (w 0x258e2ab845d12c6 0x1f8a5c8c64b0d09 0x19a25c9c7bb027e 0x5c0184b958c7e)))) (q (q (q (w 0x11ca00bc087010a 0x2c4c11d40878932 0xf1400e8a789627 0x11c44f784f6972f) (w 0x180c3a6878893df 0x1c1438e4b998e76 0xdfe001837f0d3e 0x1d2a5cdc28510ed)) (q (w 0xa1430847818f02 0x15641e885e4973b 0x2e7e07381348ab3 0x18b40d185b30add) (w 0x2e8e16b88769743 0x22345d2c5af1121 0x13da5d3c68d0d0e 0x482395c72b12be))) (q (q (w 0x4724afc441146a 0x126c4b84a35971a 0x2ea62b4854c971b 0x117427b4bab8366) (w 0x2ebe0a0880c975b 0x2a863408aa10e5d 0x1a0424c8ba5128d 0x1d343a187b709ee)) (q (w 0x2e1c36086c90f5e 0x1b263d886808d83 0x1b023dbc4ab12e1 0x1b06415887714fe) (w 0x22445d2c2fd1019 0x2da45d8c4990936 0xbcc43c4b698932 0x162416a82db01de))))) (q (q (q (q (w 0x2dce3238b73050a 0x196a5d9c7910c75 0x18a4448849912da 0x12644b84bb58c32) (w 0x16dc4a38891176f 0x1fac15681a30b66 0x221c42586c10152 0x21e2360ca7f1056)) (q (w 0x5145dcc7eb0556 0x184c14086c11777 0x167c3238b73176a 0x1b06415888109aa) (w 0x1b025b4c49316d1 0x139443f88831556 0x1ec2360c4e909da 0x1a045b9c7a30f4a))) (q (q (w 0xcc25dec65b176b 0x2ebc27b47118e22 0x171c0da8ba8975f 0x942a64ba98346) (w 0x2ea40cb8ba10a96 0x1464307862d0c52 0x1b02316c33f0c8e 0x212c547862d174e)) (q (w 0x29043af462d910e 0x251c2ab853d0d02 0x5d450446c1911a 0x290653f86808ebf) (w 0x1982397c74d0e5d 0x1a125b9c68116e6 0x1aac3dc4ba18c8e 0x2efe34082c71753)))) (q (q (q (w 0x2a225e0c7010cc1 0x255c2f24bc382ba 0x22344a3855712ce 0xb9c40649579112) (w 0x2f1e1e485e4978b 0xef2316c62d1741 0x141a5e4c3c3003e 0xb9c1604bcb8792)) (q (w 0x17943c084f4979b 0x2f461f38bc8979f 0xd5e1de8bc906ad 0x212c5e9cbc90011) (w 0xaa443c4bd590fa 0x16e442582810346 0x221c43e862d068a 0x2a9415481a297af))) (q (q (w 0x13b43408a7f1512 0x1e943d888871096 0x18642c4865b0f46 0x2e845eb86130c2e) (w 0x167c32384d70932 0x251c44686890b72 0xd142da88910b62 0x1626443887d0c5a)) (q (w 0x21e22dcc87d06ad 0x1e9653f87a382c6 0x16e23d8c98312cd 0x18b41a283a5073e) (w 0x2efa2dcc88710fa 0xa1453f4bd781c6 0x220c27285b897b3 0x13a424445898b12)))))))) (q (q (q (q (q (q (q (w 0xe7c32385891102 0x21f43168345074e 0xa4431a4589910e 0x14642dcc60f0c2e) (w 0xd142da858917b7 0x191c43e88870c5a 0x3d4083880c8b13 0x3d609d82dd019a)) (q (w 0x16d63e281471055 0x1c22316c98f0d01 0x1c2619887510f3a 0x103a4c7c17510f1) (w 0x2e842c4887d09d2 0xc7443c4bdd867e 0x267453f4bdf8276 0x8545ef897113de))) (q (q (w 0x12642e382110416 0x1a4426a88870caa 0x1a44563499d911a 0xbd453f4be18aae) (w 0x1ebc3d686811512 0x2674448866d17c2 0x10744408aab09da 0x2f741a2840d083e)) (q (w 0x191c43e88870d22 0x1354444858907ee 0x26764a3888d1742 0x220a5eec5570a79) (w 0x2e844ce8be189ca 0x21e44ea87ea933b 0x2756443884b028a 0x1d1c5f1ca330881)))) (q (q (q (w 0x25c44f784f70232 0x2845ab411993aa 0x21dc3d787270882 0x13dc06680e30e86) (w 0x275424c8aab13de 0x13b4272882b1106 0x13541fb86471096 0x103444085b31742)) (q (w 0xd1443f85af1122 0x221c43e899d0b62 0xcc24cecba70b12 0x119c207470d8e1a) (w 0x22025abc58910fa 0x2bac32d4be589d2 0x2cfc2a64be78bca 0x2cfe0cb856f0a96))) (q (q (w 0x154a5f4c2810345 0x240da8beb86aa 0x2cfc20f861117d2 0x267428c858916ae) (w 0x212c443887d0c8e 0x152c4c48552836b 0xe7c1d28bd29313 0x2204274840d068a)) (q (w 0x162443e884b036a 0x741e241b5910e 0x110400a8002967f 0x1e343938699087e) (w 0x38406e87730f5e 0x13dc4f785d50e86 0x126455589d50232 0x13b4272882b1106))))) (q (q (q (q (w 0x220443f88cb1742 0x16c44488345081a 0x6d42eb85af0b66 0x21f4443884910f6) (w 0x14c42c483f70ae2 0xb1a08ccba7133a 0x162643b81b581c6 0xcc22d8c0e308e5)) (q (w 0x137c340470f8e1e 0x1dce287860e8e4f 0x259c29e899d8c32 0x1ebc3ca878f0eba) (w 0x155c34687ad0f66 0xcc44fe86da8ebb 0x27f60b18ab28f67 0x259c24986191729))) (q (q (w 0x1a343a1878f09ea 0x2d5e4b086369567 0x2e9e03089b50c25 0xf7c4b383c10c32) (w 0x1ebc1a387c50f1e 0x25c43d6875d028e 0xe0c346887d0e4e 0x184a5e9c6470932)) (q (w 0x2f4c53f82851372 0x221c32a84ed1056 0x2f4e26a88890c8e 0x18641e08ba70f89) (w 0x2acc4b383c907ae 0x1d743d783470f1e 0x191c346887d0f5a 0x184c164866a8ebb)))) (q (q (q (w 0x124c2658bae9567 0xbf45d88bae974f 0x1e543a38ba70cde 0x2acc30c86370f26) (w 0x20ac2cd875d1482 0x1a3432384ed0706 0x2f4c44884d50aae 0x251c44688891556)) (q (w 0x21f41a28ba117c2 0x2e845f28119110e 0x1d761ee8b5285fb 0x38c06a8ba510ed) (w 0xd1408c875c9483 0xbf617e888710fa 0x1f123aecb270661 0x2ace0a3887904da))) (q (q (w 0x1a0239dc74d0e75 0x251c3d84b279752 0x1b0444447b1911a 0x1ec63d888888d83) (w 0x1ebc0ba87771289 0x1a0422a87ad0fd6 0x251c44688890f62 0x2e960ba8bc2928b)) (q (w 0x197a5d3c0b7026d 0x1e9c27b808701ea 0x3d624c87470e6e 0x2e52593cb270581) (w 0x22444418629097e 0x2b1a5d4c6870d1e 0x155c39387ad0f5e 0x2ea4444888d128e)))))) (q (q (q (q (q (w 0x9d414285888e4f 0x13ec3a5874d0dfe 0x166c3e281d5028e 0x2d4c1e483ab07d6) (w 0x2f644418aab0e4e 0x13b427288811056 0x191c443861309d2 0xbf45d48ba109aa)) (q (w 0x1e408645898232 0xf043e2880d063a 0xf5c09d814105ba 0x197c1ba83470792) (w 0x3d44bb84f509ee 0x1e5428787470f4e 0x2a245ec87930c2e 0x222444687b112ce))) (q (q (w 0x1d2a393c4991056 0x2d4c1e484f51322 0x13b444084990e4e 0x13944418aab09d2) (w 0x18a421684291122 0x191c44385890c32 0xbf45d48ba109aa 0x2de423842fd8232)) (q (w 0x108c28645898d02 0xbcc16b47278a16 0x282c5ca474b81ca 0x1ebe37489888f5b) (w 0xb26164820703e1 0x1ebc4c8c4e51661 0x221c42584250852 0xd123d7c60f10fa)))) (q (q (q (w 0x221c3d78b318706 0xbf428c859510fa 0x18da5bcc1190c8e 0x1ba45bf4ba98aaa) (w 0x2aac07a87950f26 0x183c30c887d1096 0x22441c2888109ae 0x183c314842d0852)) (q (w 0x46428c859506ea 0x2de444182fd0c8e 0x165443e88871662 0x46432382fd0a32) (w 0xe7433785b88dd3 0x21f444387af068a 0xb2642586170592 0x1ba4164868f1105))) (q (q (w 0xbf428c8a5f0b2a 0x21e2164c1190c8e 0x298a17ecbd913fa 0xcb428e46e98c8e) (w 0x146e0c6851a8a3b 0x103a0c5c18b050d 0x14bc31942878656 0x147e0c6851e881f)) (q (w 0x7d20f8c18903e1 0x6240f941f58312 0x1046195841083e7 0x18c22a4c52b0a91) (w 0x14bc4dc46318a5e 0x18d629786348c67 0xe1a0fbc18903ed 0x14b42e143878652))))) (q (q (q (q (w 0x15be295856e8b87 0x17022e3c52d0b8d 0x14ac2b645c18a5a 0x1e4e2748a108adb) (w 0x12f23d7c4ed16a1 0x62457944bd8a5e 0x1be627686f89097 0x2624dcc64714bd)) (q (w 0x6040f340998852 0x259e346896683cf 0x189a2b2c5230ac9 0xc841be46278a4e) (w 0x9f60c1827c86fb 0x6aa13dc18304f5 0x14942d641ab82fe 0x102e191840a8b5b))) (q (q (w 0x1022203c323080d 0x6040f244098646 0x6b60bf81ac83cb 0xd321a7c31f069d) (w 0x61428a434d863e 0x144e0c285128a2b 0x2c6a28bc1850a2d 0x137c5c349fd8a5a)) (q (w 0x297e3218b669423 0x21a579c4e517a1 0x13a44c3408789ae 0x269e34889a6930f) (w 0x25da4dfc68d137d 0x139450149778d1a 0x134634884d09407 0x26da58dc64916c5)))) (q (q (q (w 0xc841bf49b78306 0xdfe4148a848643 0x2e12414c18115b1 0xc4c4f94a8589b2) (w 0x2b6626b8bb693e7 0x28d2598c3231711 0x1a445e744db89b6 0x27be26b89ee946b)) (q (w 0x29f20c9c1930011 0x1a3c4b14a7d8672 0x3d626b80f492c7 0x2bfa5a8c1431421) (w 0x1a740014aff8d22 0x1a7e34f80028d3b 0xa34bc6970005 0x1a6c00146998d32))) (q (q (w 0xfe357803e8007 0x63a34dc6cd031d 0x1b440c746af8d9e 0x63e369818e8d9b) (w 0x712367c6df0389 0x1b840e246d18dba 0xcc63858330838b 0x17521ccc71f0731)) (q (w 0x1dbc2ea46d38ee2 0x1b763dc86808bab 0x1aea340c7b50d01 0x1e5436846bb8f2a) (w 0x1b3e3bf86ce8da3 0xfa1ccc77f0731 0x1c1c35b403f8e9a 0x1af638386bc8d6f))))))) (q (q (q (q (q (q (w 0x71235fc7070d7d 0x1e743a841c58e0e 0x1b863ce87128dbf 0x1b8a36bc79d0dad) (w 0x1e742ea46e38f3a 0x1c1e3cf87528bab 0x1aba34bc79f0d2d 0x1e7c19846af8f3e)) (q (w 0x1a663c686988663 0xa385c78d0e19 0x1dd436640038eea 0x1ae63a086b88d9b) (w 0x1a72386c7410e2d 0x1d04387469d8e82 0x1ace38286b28e1f 0x1a7a36dc7050db5))) (q (q (w 0x61c004469f8e0a 0x6560ca8008830f 0x220c6c18d0011 0x219c00441898312) (w 0x1c4e43980088e0b 0x2238bc86f0011 0x21ac004471f9016 0x263e180088e83)) (q (w 0x68a002c0050345 0xc9428a41a390aa 0x144e19285128a2b 0x145228bc3250a2d) (w 0x148428945158a42 0x145e29085168a27 0x146a3a6c8d110c5 0x14a428f4751865a)))) (q (q (q (w 0x15260e585488a3f 0x63204cc52f0131 0x23440d1418d865a 0x1d4e1d289fc8347) (w 0x1c123b7c64d130d 0x2384389470591aa 0x1c5e46e87168e27 0x1d0238fc8130e3d)) (q (w 0x1f34004474191b2 0x1dc62e689be8013 0x2dd23bac311157d 0x4f44f9477f89be) (w 0x1e563458ad88f1b 0x3d23cec34114f9 0xd1c1de40f58d16 0x11545d287ea8f3f))) (q (q (w 0x1ee614287a48f6b 0x167c2d087ad1121 0x221c43e85570bca 0x1eb6374888b0b9e) (w 0x168457647c3911a 0x1f36374888b0f5a 0xf243e683e71119 0x14343dc8b268f9b)) (q (w 0x203406c82e70f9a 0x173c24984230982 0x1f3613a86e91116 0x4dc405c0b7151d) (w 0x204e5ec87a51666 0x203441580d916dd 0x21e43f5816f02c6 0x141c28584610276))))) (q (q (q (q (w 0x17da3d6c7ad0792 0x2b2c10881970ada 0xf9c431cb5310ab 0x1df452787ad111a) (w 0x1f3440986811342 0x21f444383450b9e 0x2244374888b1102 0x222443f88cb10ee)) (q (w 0x1f3606c8bcc8f5b 0x192c31f87ad0c29 0x1ba443e851b0c1e 0x183c31f88910d0e) (w 0x1eb6374887d0a36 0x2512409cb910f49 0x21fc46583e707d2 0xf2444886870a12))) (q (q (w 0x10a428488130a0e 0x1eb430c84250c52 0x1eb643e8887068a 0x1a043be83e70f85) (w 0x107c374888b0b9e 0x222443e8887068a 0x18fc34247c38792 0x21ae343889110cf)) (q (w 0x141c28488130f86 0x1eb4465841b083a 0x1eb643e8887068a 0x1eb43e1c6490d09) (w 0x21e415584648f5b 0x21f428d861505fa 0xbf63d6833f0dd2 0xbf2437c01d0545)))) (q (q (q (w 0xbf63d6833f050e 0x2dba439c0051369 0x55c3f5882b01c6 0x21e2468c13b02d2) (w 0xcfc14348d582de 0x281a4c3c7ad128b 0x1f3440684c511a2 0x26843648a4f13e2)) (q (w 0x21dc43f88cb0b9e 0x18fc32582751122 0x146c444860f0c2a 0x222c44087ad10fa) (w 0xcfc14382fd0dd2 0x1a1c44842fd8f5a 0x2514307863f11a3 0xbf4374887d0a36))) (q (q (w 0xf6c28342fd8f5a 0x221c2dc84c3128b 0x255431c49bf867e 0x155c4f9c65f0f4e) (w 0x1714406888d05ce 0x221c24984c50746 0x6642b689451122 0x18fc325863510ee)) (q (w 0x222443e851b137e 0x186437487ad067e 0x1ee63dc8a06928b 0x26fe22388cb0f61) (w 0x26fc4fec5bb16a5 0x16e426187b907b6 0x21f428d88870c2e 0x186437487ad067e)))))) (q (q (q (q (q (w 0x259a3dcc2fd128a 0x157c4ff494595a6 0x18fc31949bf8aba 0xbf43d6833f0f72) (w 0x1ee607782d685fb 0xb6c16b820703e5 0xbf64c382fc94fb 0x299432f895308e1)) (q (w 0x254e4b586c90f42 0x2d4a4c3c62d0bd1 0x224444685bb07da 0x1eb444386870d1a) (w 0x2afe34e86f487db 0x119217ec3ed05f9 0x57423243ed931e 0x2bb61c0835695b3))) (q (q (w 0x1eb417e887d07b6 0x1eb6346888c85fb 0x107e308841f0c2d 0x20aa17ec4e505f9) (w 0xe1c1de4b27823e 0x17dc1088aca96c7 0x2c3c3404b678be2 0x22345548b8316eb)) (q (w 0x8542e14b799116 0x24ec2f44b7f8cda 0x1a7a5c2c3c907d2 0x2e1e09080af015a) (w 0x36433089f708e5 0x1dfa5c4c2e70946 0x20ac3f584a30152 0x5bc0b18175101a)))) (q (q (q (w 0x6ec0c34baf8276 0x2dc0c64bb78546 0xc725dbc60d176e 0x2ac04a4bc38606) (w 0x15843f58b3108aa 0xfa42f287c50556 0x204c28688790792 0x1b24424887b110a)) (q (w 0x1af4399877d08e2 0x1eac3d087a9149a 0x223455485a10cc2 0xddc43f80d905ce) (w 0x19825e6c88b06f6 0x25e436487a10aea 0x185413a82c113e2 0x14345b388130a8a))) (q (q (w 0xdd45e683e710a6 0x107421484931116 0x203406c889105ce 0x2ebc43c4bcd8982) (w 0x168444683e70a1a 0x203443f8bcd1712 0x2f36448888b0982 0x3645b789eb0cc1)) (q (w 0x20ac3f582e70946 0x5bc0b18175101a 0x21e443f89eb8276 0x2644409888d0b42) (w 0x22444458bcd0a12 0x2f3e1aa8a8e979b 0x21f45db8bd19312 0x192c53f82fd110e))))) (q (q (q (q (w 0xb7424f8660976f 0x924350831d0e22 0x1f142b18561047a 0xfa45c285e50bd2) (w 0x21ec442850b0792 0x27ac43c42499092 0x29343bb89bb0492 0x16845db86c912d6)) (q (w 0x1ba4445888d1552 0x192c43b863f1122 0x2b1a124c6491102 0x2ede2aa8b8592d6) (w 0x21e45d7857513d5 0x142c5b38813176e 0x108c43f824907ce 0x1ba44458bcd088e))) (q (q (w 0x221c1a2841305fa 0x21dc31f889110fa 0x1a1432488810c96 0x92634286491196) (w 0x1dca5e6ca650d91 0x1394124477387ee 0xd1c28789888493 0xfbc0b6850a97a7)) (q (w 0x235428543ef898a 0x2fa6143860e97cb 0x98c5f6c005151d 0x221c18e82b1055e) (w 0x2fc61fb861297df 0x2dba5f9c0cd08e9 0x1fac4068bf581aa 0x2fde09d817502de)))) (q (q (q (w 0x2fe634180b315a9 0x4cc23384c501e1 0x1a0c409824917f2 0x281c531864b14fe) (w 0x298c34182491026 0x2aa42d08b729027 0x1852503c88b111a 0x264186828f050e)) (q (w 0x17d45f7854504c6 0x2b541de8a070b8a 0x119c19f82fd110e 0x124c40986830dd2) (w 0xb9c1d1839d074e 0x21dc12484c5101a 0x298c31f88910c96 0x27ac2bd878c85fb))) (q (q (w 0x58c41582e710fe 0x21fa4f5c1750fd6 0x21e417e89eb175e 0x222c12484c5101a) (w 0x21dc31f88910dd2 0xbf64098a630c96 0xfb2409c3db0491 0x142c2838249067e)) (q (w 0xbf453186831026 0x204e599882a85fb 0x27ae362845517c5 0x261a5b9c2f50cdd) (w 0xfdc22049878b42 0x160c01e837c975f 0x2fe6271868497c7 0xfdc2464bfb8c92))))))))) (q (q (q (q (q (q (q (q (w 0x22025fec441019a 0xf0a17ec2fd17f6 0x29dc1c08bfb9666 0xbf446583db09aa) (w 0x926272886b0492 0x196a17ec3e70a15 0x14442d086030f06 0x293c08e47838c36)) (q (w 0xb7418e486b9342 0x300615587ea97ff 0x11024fbc9f708e1 0x1154054847114ce) (w 0xffc43f4c0387fe 0x1e2439d8470980b 0xd1c0508444980f 0x143c41589890266))) (q (q (w 0x11c430180cd01aa 0x11c2604c88707fe 0x1fac06a8b6f0e6a 0x4ec0b181751056) (w 0x21dc17389f29817 0x2f9c2d0888b0c9e 0x186c44489470aae 0x27dc32f49f3911a)) (q (w 0x30224fbc2e701b2 0x1e8451c8733131a 0x193c44585a10cb6 0x1a0c1ff89f710ee) (w 0x27cc43f888d0c36 0x223c24983c90a0a 0x193c43b49f38492 0x186c3c189f71116)))) (q (q (q (w 0x1e0e4468889180a 0x28e44b587b5087d 0x262432d83470f42 0x222c28f8aa90b42) (w 0xffc4fb88770c9e 0x223c30d888710fa 0x1e0c43f888d0492 0x223c34189f30a1a)) (q (w 0x108c46584930492 0x12cc44084c1101a 0xd1425f889114c6 0x196a3c1c87d110e) (w 0x293423686030af2 0x1e44399898d0af3 0x27ce30d87b58f1e 0x18dc22a898f0fd5))) (q (q (w 0x14345b3855513e6 0x21dc327888b07ce 0x124c43f83ff13ee 0x2204260880d0846) (w 0x186c53186830966 0x12fc4488249111e 0x1e0c43e8887068a 0x221c1a284b31196)) (q (w 0x302c43c478390fa 0x1f342ff8470931f 0x16cc2fa47cd8cbe 0x2b8c13a860693e7) (w 0x300a4a9c6c912a6 0x2ccc09a4be781aa 0x302e2b189fe9813 0x1674606c20b0b8d))))) (q (q (q (q (w 0x2fdc4154c0f8b2a 0x2a44f54c1182c6 0x58c41583ff17ee 0x21fc4f5c1750fd6) (w 0x186c2d0895697ef 0x304e00e818692af 0x21e2352c6a50c75 0x50c4af4c1593d6)) (q (w 0x2f9a60bc4550152 0x58c406882b0946 0x2e943f5887902de 0x16b4387876c974b) (w 0x14ec301476d8402 0x255c4464be7887e 0x306602e813692af 0x14444b38ab71705))) (q (q (w 0x1344d24ab78c36 0x120c5ea49a58886 0x2a409e886a9837 0x307e1e4850a983b) (w 0x2a3a610c14316dd 0x1e8c53b4c23957a 0x2e943228890984b 0x305660a8ba58f4a)) (q (w 0x223c341850910fe 0x309e53187830492 0x1e840b78bc50cb9 0x2aa42d0896b10f2) (w 0x224430d8991111a 0x190c44588770f4a 0x309c440864d0ca2 0x92444787830a12)))) (q (q (q (w 0x27da5e2ca630d06 0x186c44849f78946 0x30a63c7863a984f 0x20ac0548a430881) (w 0x27fa615c61b07fe 0x6f22d4c5ab0b52 0x2624151806b0552 0x28428782751392)) (q (w 0x11043018607068e 0x30a451c898d087e 0x1fac223861b1856 0x2f1443f83ff08c2) (w 0x223c43e8887068a 0x1a0c28583e70492 0x4da2d5c78314c6 0x26242a683b10542))) (q (q (w 0x221c2aa85571112 0xd243884c2b911a 0xddc4c4869f1112 0xd1c05280ab06f6) (w 0x1ccc21f844108ea 0x21ec44288871472 0x2840994c2d9092 0x28e46168441019a)) (q (w 0x147c53f8c2b158e 0x224432086451116 0x1fac22384130b56 0x2f1443f83ff08c2) (w 0x223c43e8887068a 0x1a0c28583e70492 0x16ae43c878314c6 0x22241a3851f1311)))))) (q (q (q (q (q (w 0x22442ab843f0c82 0x28145bb8ac71466 0x223c443887d12d6 0x2f4c3014ac7911a) (w 0x30a451c898d087e 0x251c32088910c36 0x223c4438ac71552 0x223c1ff83e70b56)) (q (w 0x2f1443f84470492 0x1e0c53186830a16 0xf9c5e889568b57 0x190c445851f1122) (w 0x16ac44089578c9a 0x223c3c1850b0792 0x111c53186830492 0x16ae43e8887178a))) (q (q (w 0x1e945d286511101 0x1b0c526865c958f 0x30743c6811d0aee 0x20ac17380a901a6) (w 0x4ec0b78163101a 0x21dc448861b10f2 0x193432886431116 0x16ac5638c151102)) (q (w 0x2f14230887f0fd6 0x223c43e8887068a 0x232a2bbca630492 0x142c22383c912ae) (w 0x221c124888f0a12 0x298c341878310fa 0x15de2bb8c250aee 0x16ae13182f10639)))) (q (q (q (w 0xd3a316c62d0bc9 0x4723c1c69f0e32 0x2dfc3344957819a 0x2dfe1c28c0e958f) (w 0x1f325d2c5b30be5 0x11c23e6c4a301b2 0x19ba5e2c0d50946 0xa642074bd18532)) (q (w 0x2e665cc846c8533 0x2f4e08782ab1511 0xa6633482990cdd 0x21e25f6c88717d9) (w 0x30563378c0f860e 0x126c40684930b76 0x10263ae8408983b 0x182c5a983a3160d))) (q (q (w 0x2ec4337475d8a32 0x1a7c38c4bb18926 0x13242658344984b 0x2fb2265c66f0993) (w 0x132c4064c2b8562 0x221c43e80d51482 0x30b61fb846c8997 0xfdc2ca837508d9)) (q (w 0x2bd2617c2c90a32 0x30c614c8af58846 0x196a15ec2bd08e9 0x2fbc43c4c338b42) (w 0x197c10085ac986b 0x155459042018cb6 0x30de31b865b0b5b 0x30e643c83031019))))) (q (q (q (q (w 0xc1c61dc26d0639 0x52c43c87c5101a 0x2fb261ec13b029e 0xd9c2f84c3f855e) (w 0xdbc2f94c4186d6 0x9b42fb436f8bea 0x2f6e3238bda9887 0x1842622c5190b29)) (q (w 0x23c2054c478c56 0xb22205c43f0886 0x221c43e8345081a 0x1c2c39f84b09893) (w 0xe541c685808963 0x197c4eb84f6871b 0x2f6c19d82c8872b 0x186c619473f910e))) (q (q (w 0x82c19c85c697b7 0x1464622859d0232 0x154c1b5854c9867 0x313617a82d89897) (w 0x265e2d78997160d 0x273a627c6d70355 0x142a628c36d06e6 0xaec32f4c5387e2)) (q (w 0x2994526860708e2 0xaee50286c90f0e 0x30b262ac3470a95 0x191c619873f06ea) (w 0x315e05486ca985b 0x145262cc2dd0cbd 0x7b42e34c5b8dbe 0x186c1ff895298bb)))) (q (q (q (w 0x167462e8a0c92a7 0xbc40f682d8941b 0xce42b38b6698bb 0x29344aa8c3698bf) (w 0x31862898602986f 0x16542ce83a71819 0x79e37281e6981b 0x1982354c6a91341)) (q (w 0x12ac17384f913ae 0x275e02681348dcb 0x318e151828d0315 0x1222632c0b70376) (w 0x2f40904c678822 0xbec337407780ee 0x2a454240bd8b6e 0x1e1c3014a85828a))) (q (q (w 0x9fc16b4c69940a 0xc2c33742f785ee 0x9ba635c6410b6e 0xcfc2bb4c6d840a) (w 0x19145d84c6f8676 0xc241858bec9763 0x78c202869e8613 0x2ec43888877057a)) (q (w 0x21ec4428497092a 0x16042cf85871092 0xaf6327868483c7 0x124c24d8c6b1019) (w 0x31ce184867298e3 0x203263ac3c90be9 0x124c24d866d0612 0x1c26384851498ef))))))) (q (q (q (q (q (q (w 0x4323b4c9e70ed1 0xe8c1a24c79841e 0x196c1e48b2098f7 0x12643a187a109ea) (w 0x31f62de866a9643 0x1f323cfc3750f3d 0x54c09a47cd85ce 0x1e7c2364c7f80ca)) (q (w 0x320651c8733087e 0x2dfc606833f18cd 0x334099882a96ff 0x110423880a10222) (w 0x44609d872f0e76 0x4d2606c64d0d09 0x20343e280e700ca 0x5140a5814f1056))) (q (q (w 0xf45954c838276 0xef41b483569657 0x26840888970990b 0x321e32086848223) (w 0x2c9e0268b33164d 0x2222633c38118cd 0xffc0884c898b9e 0x1c64197834e9917)) (q (w 0xc86045869f0642 0x11b423880150076 0x1ccc197c441087e 0x1c6627a87431472) (w 0x2a3a646c20b03e1 0x14742ca4c8f80c2 0x324e2db866a9923 0xc8264acc871121)))) (q (q (q (w 0xec21f8441002a 0x325e15e88768643 0x32661eb814d09f1 0x326e08f80d1170d) (w 0x17a25bfc38516fd 0x541a74c9d8f02 0x325264fc441087e 0x13d42ee86370c36)) (q (w 0x322c64087430f1e 0x220c43f8aab07fe 0x176432d4c95911e 0xcba2ecc61b0c6e) (w 0xffc38c432f87fe 0x32541e4887f1556 0x220c424887b0a62 0x223444788810ae2))) (q (q (w 0x21fc5558c8a8e33 0x223c4418719128e 0xe3c10047199102 0x2e643c387a70cb6) (w 0x1dac38385130c06 0x186c15d85d50da6 0x193c32088771122 0x2ea459042018ae2)) (q (w 0x28144b589550bab 0x1d1461b87468ed7 0x17563c785d49643 0x175451c898d17cd) (w 0x22445ccc3ff0c36 0xffc2eb86410402 0x26343838c608403 0x186c5cc85d50da6))))) (q (q (q (q (w 0x3242369c3ff0bae 0x1a12383c3750a62 0x21fc5558c8b0402 0x223c44188810e32) (w 0x29344aa85d88403 0x1d0c3a2874712d6 0x303410045d989ea 0x1dbc60d848e8403)) (q (w 0xc1c4064719870a 0x1fac43b8bef01b2 0x186c4488c3d0c8a 0x11b4238857d0c06) (w 0x21e43948a6515c6 0xffc1de8347087e 0xe241984b998276 0x1c5431b83870c3a))) (q (q (w 0x542a5834f0aaa 0x10fc220834706b6 0xdd423687371466 0xffc640878f0a62) (w 0x2ea45cc86849753 0x32043a184f709ea 0xffc445887b110a 0x2e664408c8b1552)) (q (w 0x10fc1a38b350a95 0x1d0c3a38a3912aa 0xffc5cc83c909ea 0xb7461a4b999102) (w 0x320c52687eb0cbe 0x18dc27b87910276 0x2d9c30d85551642 0x2a3a5d4c6431122)))) (q (q (q (w 0x154c1e28be7803a 0x21f428f8c35979e 0x318630d863a986f 0x197a648c6431122) (w 0x32443424c958c36 0xf2427a874712aa 0x21fc5558b99186e 0x80443e851f1106)) (q (w 0x258427b4b99911e 0x1e3c580888c92c3 0x2c0644485cf12d6 0xef41c08ba90d09) (w 0x289a5d4c4f50792 0x16042c1838b007a 0x15542ae85f10b3e 0x14f41fd84030026))) (q (q (w 0xd1c2a1843f0886 0x22041e48b011752 0x21fc5558c8b09ea 0x1444424887b110a) (w 0x2684397896b0e86 0x1b243b28a051696 0x223c44588890b9e 0xcc619887149603)) (q (w 0x220c1008b991601 0x196c56986368403 0x186c2ec85db0bba 0x1c561ff8c808bb3) (w 0xffc197870708d9 0x1c1e3998a390ae2 0xb22580c119185d 0x1dcc2364b9986a2)))))) (q (q (q (q (q (w 0xe745a747739706 0x18f42b186a0969f 0x13d41e583d10e22 0xb8417287430f1e) (w 0x444503896b07f2 0x212443d888510fe 0x21dc4408aa9111a 0x2ea632586490c8e)) (q (w 0xcec32d861917d1 0x2f3c27a89890bb6 0x1ccc08887450f42 0x30b428c83f714ca) (w 0x21fc44688870e7e 0x20aa2edc89108ce 0xd1c0328443015e 0xdec1de83c30d3e))) (q (q (w 0x1f14388877306ea 0xf5c1e583d10c32 0x1d9427a865b0792 0x1d0c3d0872f0e76) (w 0x268436483f90802 0x2aa42d0811112d6 0x21ec44285db1116 0x21fc448888d1092)) (q (w 0x176e1c28c3287f3 0x1c6c28a8be316f1 0xf443118a530dbe 0x1d9427a865b0796) (w 0x25ac36487430f42 0x176c4458aa90b42 0x221429883f91102 0x2ea444685fb10f6)))) (q (q (q (w 0xfe644182011122 0x22242ab89471709 0x1c6e2ab8b848bb7 0xfe644683f90bb5) (w 0x15544ad83511601 0x80443383f88bb7 0x1cfe0508bae87f3 0x1b063d8899d0d81)) (q (w 0x28423b9cc4f0d35 0xe0c4a7495b9326 0x220c55583f8929f 0x26761cf85f087f3) (w 0x2bda5d4c61918b1 0x2bd41a24af787ba 0xf1257ac5af18a2 0x15d43724baf9666))) (q (q (w 0x9f25f1c473101a 0x15d437982c71376 0x13c23980030afe 0x2fa64d880e3015e) (w 0x2fbc14983031855 0xe7c42a4c2b90f2 0x2d4c28c8c3490ab 0x18f2617c119110e)) (q (w 0x44419085378a6e 0x2554238843f08da 0x1d1c4408a390e66 0xf7427a8c490e86) (w 0xb241fb8c2f0792 0x21fc424887b0ae2 0x2cd42f841119556 0x2f3e5e783bd073e))))) (q (q (q (q (w 0x25545e78b3516cd 0x204a5e7c4f70e8e 0xef41ba847301c6 0x255459a4c2f878a) (w 0xe7c39b85f1186b 0x1cde55583bd185e 0xe7c5fdcbfb1055 0x26f64de85f11566)) (q (w 0x2fb42df82630be9 0x15a42a28615051a 0x21e419f8633137a 0x220432588770e6e) (w 0x15d432d49bd8c92 0x1e444aa8a4d01ea 0x10a4216876b0c6e 0x85418e40f58c32))) (q (q (w 0x2fb413185f50ed7 0x3d430a8879051a 0x2d8c2aa85690a8a 0x4ec4de834516ce) (w 0x2aac443887d179e 0x220444881111116 0x1cdc5b140f58c92 0x38c5fd45459102)) (q (w 0x2994236847106ea 0x15141a3843f0e52 0x21dc44080f507ee 0x2aac43f864b0c92) (w 0x26745b340f58222 0x3d607a86848a8b 0xd5c39bc85516a5 0x444443887d01ea)))) (q (q (q (w 0x2fa404789ee81eb 0xf1a047c0e31422 0x20ac1ee8b33070e 0x21dc3248881011e) (w 0x25ac3a28a4d0c96 0x264c35587430e66 0x1f141e484f50e9e 0x44444580f507d6)) (q (w 0x17ec448887f1556 0x2f8a42ac87b1092 0x4dc09c8155019a 0xd1c1d884430142) (w 0x23c415887910aa 0x21fc2fd884910f6 0x1aac4c983eb0f8a 0x25ac3998a390e9e))) (q (q (w 0x2244088888b0e86 0xf2427a8745149a 0x192c43b8aab01ea 0x2e0242ac6491102) (w 0xbfc5658bed0ad2 0x21e44068bef0606 0x4ec0a7814d0fd6 0xfac3e283dd10aa)) (q (w 0x1d0c4b585cf1112 0x2aac07a83c909ea 0x3d634281111116 0x47c44080e3192d) (w 0xf141de804d070a 0x14642b38b448223 0x2d8c1b58b6690ab 0xf8c19c86490c8e)))))))) (q (q (q (q (q (q (q (w 0x11cc39a8122933b 0x2674342473581c6 0xfe4100888301ea 0x159c5f3855081eb) (w 0x80443380f487f3 0x8061a3844281eb 0x21e4406830717dd 0x30f43f5813b029a)) (q (w 0x28e4399832e937b 0x21da197c4f70e86 0x186c2ec89530576 0x223443f83ff1556) (w 0x13a444086831106 0xaee447889101ea 0x180a379c6f304f5 0x1ccc4c6846d0afa))) (q (q (w 0x186c3ca85d50da6 0xffc44888831556 0x21fc2748881111e 0x2f7a2eac2bb01ea) (w 0x2acc4ea81411872 0x20ac44182bb0baa 0x30b215dc0f509da 0x1d0c55489470e66)) (q (w 0x220455584f712e2 0x215458045d589d2 0x7ec34c81e68da7 0xb1c16080af0072) (w 0x26c40718a1108e6 0x184c13a828510ee 0xb241f18b210c32 0x212443d83f70802)))) (q (q (q (w 0x15c43a786ab1326 0x79e27b87430e66 0x22240f38537087d 0x1ccc51c89710da6) (w 0x13dc3a389550e86 0x7ee0718b9a83cf 0xa1416b8ba90c25 0x14de06680e310ee)) (q (w 0x16c142808f10ed 0x1a6430c86b50c26 0xdec2ba80af0cb6 0x14dc239811f023a) (w 0x212443d83f70802 0x1aac4c989710bf6 0x29343a187330e9e 0x2b8202dc4f70e8a))) (q (q (w 0x15d443b8661050a 0x27bc23680cd01c6 0x29340f3888b00b6 0x13dc3a187450e66) (w 0x220c2ea8aab12e2 0x13b4415887f0d06 0x3d427488811122 0x514600405b8576)) (q (w 0x79e1308c3e811f 0x5143f58bdf04ce 0xaee43c81470f8a 0x20ac4418bbb00b5) (w 0x25c202dc0f509da 0x111229bc32f0b96 0x2e1c34f81170022 0xf2c1bd80dd0e22))))) (q (q (q (q (w 0x1cec27c846d08e2 0x11243a18a4f0e5e 0x25c44b589a1089a 0x21ec442888b1552) (w 0x112644683ff1092 0x11242b88aab0a6d 0x21fc424887b111a 0x13dc38387428893)) (q (w 0x212443d85af1556 0x1822226c87f111e 0x11b416b857d04ea 0x38c399898d10ee) (w 0x27bc3a180cd1482 0x222c55584f712e2 0x223c1ff8449089a 0x13b4415887f0d06))) (q (q (w 0x11b2224c4e91102 0x183c1fb89ef0642 0x25c44a385cb0a32 0x1d0c3998a390ae2) (w 0xa14309432189ee 0x18642ed8636889b 0x21ec4b88321128e 0x1d0c399888d1092)) (q (w 0x21fc27b874712aa 0x1a0c27484491102 0x220c07a805b1556 0x2aa455589708643) (w 0x1332190c8830642 0x1864583866b0612 0x273c2aa856b0c6e 0x16bc19c833b07c6)))) (q (q (q (w 0x265c3ae81d08a6f 0xfdc23783750b2a 0x255429b82c90996 0x13dc3a187470e66) (w 0x13b4415888710fa 0x112419085af1102 0x1a0c274805b1106 0x7464418aab01ea)) (q (w 0x15fc14282c710ed 0x7ee13a81fb08e6 0x33452080e31745 0xfdc59486128643) (w 0x25540fd832108e2 0x1d0c3a386ab0e66 0x2aac27b89710e9e 0x220c22481d11116))) (q (q (w 0x2204276882b0d06 0x2eec02d80f509d2 0x220c07a84ed1056 0x160c2ac8b2a80b7) (w 0x1a045bc87650efa 0x21ec44285110d92 0x222c44685a11552 0x1341a38ac881eb)) (q (w 0x279c090844309f6 0x1e3c3cc89931472 0x746274863b0f36 0x186c0e880a91771) (w 0x220c02d84991102 0x2aac447887f1122 0xd541e341d19106 0xc86274868483f7)))))) (q (q (q (q (q (w 0x220c02d84991102 0xedc09c44499122 0x11be1fb80a10916 0x10fa265c4e9175d) (w 0x132c1a3844308de 0x1e644f384fb0792 0x186c6148a390c76 0x20ac43f84e901ce)) (q (w 0x124c255880d03a2 0x16c24c888f1102 0x3022237c8831122 0x11bc22887eb02a2) (w 0x20ac07384e910fe 0x203424c888103a2 0x220c02d88910956 0x159c59f855083a3))) (q (q (w 0x2a3c1a2835507c6 0x123c2468381081a 0x1924274888710fa 0x13a43e181d088df) (w 0x220c44884991102 0x71c2a841d180b6 0x14de0f885968997 0x19042d78c711762)) (q (w 0x152c1b989888ab3 0x15fe607866c8aeb 0xf442b08b5709f5 0x294c3708c9e8bab) (w 0x15fe30c857e8bb7 0x18f235ac72f0f11 0x255421f85db06ba 0x22143a187471472)))) (q (q (q (w 0x14c424a849710f6 0x2b8c2bf86028da7 0x176c36f87290a26 0x1b4c27d83d114a6) (w 0x124c43d8885111a 0x126c4068495092e 0x21fc1ff888300b6 0x19042b88881111e)) (q (w 0x3052370c53103a2 0x203424986e10b5e 0x2204441805b0936 0x1a7a370c1d10c82) (w 0x11d4415808b01c2 0xf041e2837509da 0x541a38711191e 0x10fc1e483d10f8a))) (q (q (w 0x1cec27d84d10882 0x25ac4d087430e5e 0x14742ac888d128e 0x212443d88850dc2) (w 0x16c24a849703a2 0x223c43f83ff1106 0xf442ed46e19102 0x26843a1872f09f6)) (q (w 0x22144468aa912d6 0x2fcc085470790f6 0x103c614829b0e66 0xe8418486730c32) (w 0x15a419f85bb06ea 0x22042a58b63077a 0xc223aec87d0a3e 0x1e262f886730ad2))))) (q (q (q (q (w 0x215602689b11025 0x16ec42a83870785 0x264c61486190f12 0xd1c21f87311472) (w 0x124c32288770eba 0x14c4383849b101a 0x1b8402d8497092a 0x21fc447888107fe)) (q (w 0xa623aec88303a2 0x30a23c4c33f0b76 0xd1c21f8a390afe 0x124c3ae878916c6) (w 0x14c4383849b101a 0x1b8402d8497092a 0x21fc447888107fe 0x31ca2bfc88303a2))) (q (q (w 0x154c2a581b30bda 0xd1c1ae86370c32 0x28e44aa843f0bb6 0xf2427d87430e8e) (w 0x17b6298887b110a 0x19bc31785bd17d9 0x159c1848c77068a 0x124c443887d0ad2)) (q (w 0x2fb22b3c49b101a 0x8441a28c770c5e 0x17c42a68351038e 0x1e242b3854b0bee) (w 0x1c1c2f6857f0d06 0x74424988870a62 0x126c4068495092e 0x21fc1ff888300b6)))) (q (q (q (w 0x1b8428f8881111e 0xdec34f41c790fa 0xd24046871103c6 0x110421f8609002a) (w 0x1cbc39d876515c6 0x173c28889a10d92 0x1b8444581c71112 0x744424887b110a)) (q (w 0x220c02d8495092e 0x2204447887f07fe 0x74200ac8831556 0x540e3c4e914c2) (w 0x78e0668b26802b 0xf121d2c3a50689 0x176c64783f71732 0x13441e483d10f8a))) (q (q (w 0x26843a1872f09f6 0x125c43d888512d6 0x15644468531092a 0x16c0e880150a32) (w 0x72c5f6457f9106 0xd4462582910a96 0x146416486170c1e 0x18f42ee84fa8523)) (q (w 0x28cc51c87470f1e 0x46458245dd8bb6 0xfdc2ee83590baa 0x223443f857f0522) (w 0x221429885190ab2 0x125424b849310f6 0x220c440805b18e2 0x4660e880150c7e))))))) (q (q (q (q (q (w 0x323c1e283470d81 0x18fc44684d10f8a 0x13ec1e481d1002a 0x15ac184457f9106) (w 0x15fc2d7866f0be2 0x5431f84930592 0x16c24d880d03a2 0x15fe44184fb0792)) (q (w 0xd1c1e281111025 0x21fc2bf83f7087e 0x293c39784fb0792 0x220c4b589a10e86) (w 0x15ac1f189ce8223 0x19bc30583090592 0x124c2ac85af160e 0xb2624d880d0c7e))) (q (q (w 0xb2408c89470221 0x16c0e880151102 0x177455041119106 0x1b4c27d83d10bb6) (w 0x2214298829107ee 0x125424b863f10f6 0x54164888d18e2 0x466441805b03a2)) (q (w 0x14f42a1855b0355 0x11ac08e843d015e 0xdd407084748357 0xd2c05683c10d3e) (w 0x6ac21f8441068e 0x323c36d86df0a2e 0xf443e2871114a6 0x2d2c27d84d10792)))) (q (q (q (w 0x293c397873b13ce 0x21ec44289a1140a 0x125c00a85fb1092 0x251c441805b092a) (w 0x21fc41581191112 0x22342b8811109da 0x74400a88810592 0xd12088c88300b6)) (q (w 0xcfc1c3411993fa 0x520d5c3570232 0x161a148c1d110ce 0x294c01b86df0a2a) (w 0x13ec05783d11662 0x279c3b2886b023e 0x1b24234846b149e 0x223455487071342))) (q (q (w 0x17ec424887b110a 0x16c24a8497002a 0x20ac43f888b1106 0x73463b403789da) (w 0x2fb41a884ca8a87 0x150c314862b068a 0x21f42f885f70b7a 0x132e31f8567110e)) (q (w 0x154431481b318ed 0x132c1f183af068a 0x18fc2b3888710fa 0x18fc2988037183a) (w 0x220c02d81d1002a 0xebe30c87b0806f 0xb745208a2f10ed 0x124c3368b690c22))))) (q (q (q (q (w 0x9a443c44cb8c7e 0x17c42fb85bd17da 0x18ac1d786370aaa 0x13ec1e484cb0c32) (w 0x1b244f3895513e2 0x146c2e789a1140a 0x13b441580371112 0x540e8887d0522)) (q (w 0x444445888300b6 0x2aac44140159102 0xcfc2e14015802a 0x1e4c60d8488806f) (w 0x52088c4e90702 0x6ec5384015838e 0xa3c5478bed06aa 0xf8c60d41c78c26))) (q (q (w 0x71c206834508de 0x2e5433685bd0b76 0x18fc274888710fa 0xd441fc83c4838f) (w 0x221c43e8111068a 0x74631484e90c7e 0xf5c26887810bd5 0x542788b76851f)) (q (w 0x22043268aa9111e 0x2244441805b0932 0x54278896e8523 0x20aa1d7c88300b6) (w 0x84c4ea804b18fe 0xd1404e8105020e 0x221c43e848b0702 0x13a464187eb0276)))) (q (q (w 0x13a42438bd4820b 0x180c2b9865c820f 0x2fbc5718a4d05ba 0xd1c21f88790e52) (w 0x4141fb8481077a 0x186c43f83af020e 0x13c409d849318be 0x193444584ab101a)) (w 0x5464187eb111e 0x224424c888109d2 0x416148888300b6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(10,67706265941869318218563616),(11,515043509127709532471063355532),(25,1572959),(27,1080994218402029740),(31,129660024460957366941220875),(45,67706265941869320231960622),(59,3189376806225323373304488776745499767196491790),(67,12765709902292852490266),(71,7121226892116450615327),(74,381132868086438622483239765877504878977034),(76,16443482301),(94,9335178530411257487533),(122,179610697597006392659595421230454539141882621171580974),(130,343046335293588842995968577170584031969326),(136,626473225859682128535940874286),(140,626470506145563411690359947458),(150,1013417129213616223),(195,13020487814),(196,13020520582),(197,133053390684339),(198,1859718),(199,14905419600110310195234),(200,13020504198),(201,13020536966),(202,13020602502),(209,107214464712872),(213,42041724006837904566056095988821065922),(214,1324114368224616454),(218,94904034426425421198606367),(222,1035923583082487942),(226,15975348768584749072392),(227,5132053817914179795517530615169070),(232,42041805158762564536550034748999057454),(241,708154296463525482889281388576),(242,10994520702001000833034),(243,58337201727526655268888622),(248,102266259734699),(249,128654538801323),(250,128655344107691),(251,128655344124075),(253,1040453573270421639),(256,12618469214426132832278),(292,1094498417932353582),(317,1378133375302656018),(318,1378164161628233746),(323,14631469267),(327,21269940117222110898404196886589472785),(328,41875773351270889393972305692656648238),(332,9335178534260622196948),(349,6936759451379355099167),(350,15772401851),(356,5132051341429416697247974533324846),(379,1126002723327811738),(382,1085491220154384544),(388,9334903777295393333294),(400,2048219),(407,11693295535792812055510775241630536066173310877728),(408,12064621030353373036610),(422,1468220762355195910),(423,1468229558448218118),(427,8486502187386436911298),(439,132506990485680),(446,1486237360156401674),(447,10604298270),(451,128657491853515),(454,13355938164155175641165),(458,2596457949339663019897467078934560),(460,128452353245149422426865676),(466,8744783628215627874498),(479,999904681064087702),(498,1026937277300359313),(502,68010084195123964866207790),(503,1013431975707648145),(504,8892357587952331268290),(506,1080987070167130256),(515,12470404365078758055954),(516,2312442308819152052944432278290450),(517,6937420966373282454330931436748870),(519,134706416484532),(520,16242082003),(527,1126033512673747122),(548,623997345928482614604672253998),(550,1126034063570387131),(600,2515266406971510306941989988876316),(605,5132068668660478366202474809327810),(606,134706416525492),(612,9335079443521531822237),(615,1135030266232520860),(616,106389641527148872540094481),(621,2596388616234354967852985130106902),(649,194620672491619),(650,194621209362531),(651,194621209395299),(654,16242229475),(655,133056612294850),(666,12886204567),(667,75566571647587284057178284),(674,9298244509318241714379),(676,15637995687),(684,5132046387855538784911604402839598),(690,13282160193960348811304),(691,344407298587495668007316044077549797204014),(694,128108541313192),(695,131957033337000),(698,8855477612254001307846),(699,8301953677456122576942),(700,4650209049288385189583074884517069763633700946),(708,316945898985499019732876509210),(724,20771479616325677961960456857401491490),(725,1085473625619144864),(726,132505110683753),(728,104575551798932479471476767),(730,6420178585563395637281),(732,76171551102258561727234258),(736,1135039063399416012),(737,1080994218401956012),(738,76171219020335037466517712),(739,1135039063399170220),(748,21270183518519475710919568082476924990),(749,465523227633263795387406823731204733861954),(787,13724936101522781667380),(790,316946806270231605805132152894),(792,138554908754100),(793,16913440980),(794,138554908508340),(819,133603213492374),(832,1909596618132013118),(841,14351864145614343323654),(842,1035949973643051142),(843,14499438098204019736582),(844,14647012050793696149510),(845,14315123789751604543522),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,1026944424327389378),(850,4722929496600915673148),(851,1693423836420825113),(852,316945899096188491924010156064),(853,3547451),(854,20771479611372406942638275606601916430),(855,14499591230488700059682),(857,3350797),(858,3039575),(859,3547409),(860,3318037),(861,3449113),(862,3547417),(863,3547421),(868,1873567821113049150),(869,316945898985363879305039495182),(870,14794739135668052885538),(871,15680200863405396246536),(872,15532626910815719833608),(874,15033679967),(875,3186983),(878,1945625415150977086),(879,3187043),(881,3186987),(882,2596457946921811380661609713369117),(883,2892079),(884,16309379297),(885,3481903),(886,3547439),(888,3186995),(889,1801471740275482642),(891,9298240007366338158752),(892,111063963394207),(896,3121467),(898,15436136550),(900,282281160255261593010564563010),(901,14647165200672710262850),(902,3318087),(903,14942313105852063088706),(904,15052993570294320398402),(905,16241442930),(906,8377184874553968388418888889204823),(907,16107225200),(908,619041052225937777969121837102),(909,38689795687281382117802046),(911,10470080540),(913,3187027),(915,1013431976244936864),(917,103670111835338168452448288),(919,3514711),(921,3383643),(922,1906774311216278323432960368492558),(923,623994626214575619725585899720),(925,3514715),(927,12618523288958145331287),(928,15704572010),(933,9224241334399142191261),(934,1876102),(936,15705358563),(937,1067481768574460076),(940,3383655),(941,3039591),(943,9335079445720152416409),(945,109714741005477705530802224),(946,3416427),(947,2231330005192241800838497230733354),(948,2974049),(949,1067459226371465376),(950,2271899778577775247328590166507581),(951,129207382008018),(952,1657386792527454249),(953,247603725590029680316829155334),(954,94905289007684416478355482),(958,3481969),(959,27808651491856696322809878),(961,252561531298705554139634548742),(962,1134993975368638494),(963,3449203),(966,26296350451642499535708185),(969,139102919434394),(970,37782990583552575351013408),(974,8302034748848565960864),(975,122059749941319),(977,1013405584475807790),(978,8301872598368305799214),(982,131953073332270),(983,114362766712991),(984,4868347809887468218862272378290222),(985,10884029409635961733186),(986,62642465759313500837753139731270164562),(987,2596457947526274290473322548559901),(988,75565907353110007013163164),(993,16309272795),(998,517286693199637728055689100903967705489437),(1012,10201645080),(1029,95668183162926),(1033,95667108560926),(1044,2170465435547780508135207559380998),(1061,128655344148651),(1063,12483346490),(1065,132506252296390),(1068,98967590600790),(1070,14630830170),(1072,15033483360),(1073,623994626214575619725585907912),(1075,16980533470),(1077,316945898985363879305039527958),(1079,97866602373255),(1081,8412589094907325808808),(1082,1135006073687965820),(1125,119858445148206),(1128,138550143098926),(1130,1013405584475791406),(1141,15369224287),(1180,8264925050529462878257),(1181,864786795631353905),(1182,1612349146718330947),(1183,1612349146718330915),(1184,626473226044154078919239401626),(1185,122059348320398),(1186,1715935237286715480),(1187,131956831797359),(1188,3383583),(1189,1035951067181686880),(1190,1080987066072694873),(1191,1058467971981254798),(1192,38689906367746374734987302),(1194,3449209),(1195,86443915016481287933517846),(1196,113945981374128907373641776),(1197,15975290227836303171606),(1198,3088671),(1199,1906764406487333368666467946643470),(1200,113945981302062516437450784),(1201,34155954870293304623497241),(1202,38689906309194081014251552),(1203,1693417239149863000),(1204,2892063),(1205,1860057022230937662),(1206,209465555976280),(1207,4722888960905868673086),(1208,316945899096188491924547026976),(1209,316945899096188489724986900512),(1210,3088743),(1211,4280153588489935061062),(1212,3383611),(1213,2892091),(1214,8855473062466563088465),(1215,3481959),(1216,15680227915243555700774),(1217,1697927435645599806),(1218,226507986206824),(1219,2596457948433448329080305776836656),(1221,68916963049800270660255886),(1222,3383667),(1223,306283044203453645761228944655478855942173),(1224,132506252443864),(1225,3547423),(1226,1058448728514674830),(1228,111527465422395325798498318),(1229,111527465422395325798498342),(1230,9298289550262921838793),(1231,8855419025868775497821),(1232,1927611016641495102),(1233,2482463),(1234,846818089928457641362693734415),(1235,106389641527148872540037137),(1236,105564793724987),(1237,12885696601),(1238,131956831281259),(1239,15034171487),(1240,708130115585585138057680773134),(1241,747749033136291575730931097614),(1242,13020586118),(1243,34458075442046894512341010),(1244,1094504467595583658),(1245,1711436585125765173),(1246,76473450204948487867736081),(1247,2129908054257763068531062230843426),(1248,38689795687284131567960112),(1249,4612194984016065790000),(1250,91579599102934788543299598),(1251,1139548161054187691),(1252,1013416029701980302),(1253,88521223381088),(1254,995401079087431770),(1255,1139543212648366288),(1256,127558852821167),(1257,103914385932346),(1259,999887088878043151),(1260,115154907121677145612091424),(1261,1085491220154351776),(1262,999895335282401434),(1263,1097814),(1264,16912531580),(1265,1135011022429847708),(1266,851267201528725534),(1267,3514721),(1268,8892344075504450085024),(1269,37388452317356060876537745230847787054),(1270,14631026783),(1271,316941969902793790644325449754),(1272,3416379),(1273,1085496716772638893),(1274,707150362641645626),(1275,316950433268988321034756644893),(1276,138553095848031),(1277,1572998),(1279,2028448957264014187371642338213922),(1280,8412728729038447321282),(1281,9335079445721628819616),(1282,1891582219622531134),(1283,39881586388236554587642826637753942062),(1284,9335079445720152146073),(1285,9335079445721964413122),(1286,623997346519053198424100389051),(1287,9335178522163108225184),(1288,10551947470165694996502),(1289,127005405601962),(1290,626473226154857061359633563802),(1291,123155973791839),(1292,14630830175),(1293,1008893737302753326),(1294,1035925782508257414),(1295,123156980031534),(1296,106115020226720),(1297,123709286916288),(1298,138549069316191),(1299,2028448957264014187361744988487686),(1300,15369715807),(1301,954875284611940486),(1302,1126021967399051459),(1304,139105000005852),(1305,3449175),(1306,2292184664666116030829683582632016),(1307,1906764406486890646808698917404686),(1308,3383639),(1309,3088727),(1310,38689906295679983530065942),(1311,105563719983163),(1313,188574835048536),(1314,869298093920985248),(1315,1139516820342284448),(1316,127005539819670),(1317,2892119),(1318,3416445),(1319,3514655),(1320,9298028306845622304814),(1321,14315123807345938333762),(1322,139105000005820),(1323,123157785337914),(1324,842260551895662682),(1325,87421510402190),(1326,96217939001494),(1327,1139544861244612796),(1328,16980361435),(1329,2048225),(1330,3416411),(1331,2842967),(1332,12654889823513367691290),(1333,138549069357086),(1334,123155906568222),(1335,15033958529),(1337,1085473625686253728),(1338,1139543209829310624),(1339,95668115595310),(1340,67103057725954976705020038),(1341,126457260597382),(1342,9224425981983864504474),(1343,102266259619903),(1344,1080992564033478686),(1345,127558852591791),(1346,316941969755201819257287729177),(1347,1130509072136331347),(1348,105564794503231),(1349,15503745190),(1350,1085491216999882918),(1351,11678040110),(1352,8929278060856559296542),(1353,8634085096041432768608),(1354,8265123215508995563547),(1355,137455262802130),(1356,8892393619499202773160),(1357,131957099716711),(1358,106114617516174),(1359,8486340030308973068315),(1361,16107962497),(1362,1126006022265544874),(1363,132505715417264),(1364,131957100232815),(1365,95664021905454),(1366,1053965469784858720),(1367,9298167939323382202461),(1368,1126029113016426669),(1370,3383659),(1371,37783175123059703584325706),(1372,38689795687281931470897200),(1373,38689795687284131567960144),(1374,1040453573673074823),(1375,11326598117525976858630),(1376,10671480918),(1377,3121515),(1378,3039601),(1379,76473782561672416254984396),(1381,1135037413930401964),(1382,9298244509318241452204),(1383,37783101309059611421769808),(1384,137451504312474),(1385,3121529),(1386,1013431975707672728),(1387,2028404384168011861222355525255174),(1388,8302012230850093260959),(1389,1693423836353724501),(1390,837748149664858128),(1391,15033557087),(1393,3416435),(1394,3088755),(1395,1697920838911410226),(1396,1013431976714641568),(1397,3121521),(1398,69521425968612585948905666),(1399,999913476620140679),(1400,1666400589322010674),(1401,132506252296327),(1402,626473226634517448221701800130),(1403,1085492868750647490),(1404,999887088878010503),(1405,1058467972921213070),(1406,194072393089112),(1407,34155954870292205648740369),(1409,9335178533710799323306),(1411,9335178535360469491932),(1412,7121240445803803050014),(1413,1139548159443697781),(1414,1139548157295632477),(1415,3481963),(1416,103915594293390),(1417,96218677321870),(1418,1139548160517439605),(1419,75566829843454224515113162),(1420,1085489569477476494),(1421,8966135555399117086874),(1422,15975159623998677336106),(1423,1085497268072218825),(1425,9335178535909889581244),(1426,1126021967331745946),(1428,206724628742232),(1430,8302034738400118128790),(1431,68917073752786560553074848),(1432,2028466291749516060052333485178886),(1433,10671480878),(1434,206723823435864),(1435,9335178535359059861691),(1436,114852675792884724251983932),(1437,12886204559),(1438,119859250454586),(1439,999913479774462087),(1440,2048095),(1441,9224435007326000742524),(1443,67103463612887336456732814),(1444,911162559152462536124947628080),(1445,3449191),(1446,864776898751209531),(1447,8412710712439840768194),(1448,86441553675596823252877329),(1449,8892393619499203035336),(1450,138551351058529),(1452,132506990682288),(1453,11141300275),(1454,68010268698597898235125790),(1455,1697920838911279154),(1456,13490512064),(1457,8634076145474074149062),(1458,1058467972921295046),(1459,9298244509318241714380),(1460,619043771017552593064309776430),(1461,86745150360733360006561824),(1462,21269615559050744104900861743958540310),(1463,86441406115155582617075737),(1464,94905288805022432911138842),(1465,9335178530961013350587),(1466,1634877040862412862),(1467,38690238431660997574590526),(1468,39881586388236554587660842136580374574),(1469,37782990583552574948458558),(1470,84628054184646193696653329),(1471,623997346592862697666354331867),(1472,1085497268139204777),(1473,13356005721448725102666),(1474,4722861936009569566782),(1476,316950432973840415854866948125),(1477,8412728726838417309849),(1478,2596420805395976121342289617616925),(1479,86441664356061815668711446),(1480,16309272763),(1481,5756068777307792465944),(1483,67103057725954977309114512),(1486,1126034063570518203),(1487,8191340745017036873870),(1488,16309379294),(1490,1085496718383251629),(1491,999887088877944967),(1493,132506655146153),(1494,106390194929471084095078425),(1497,228707009462360),(1498,1715941834155081790),(1499,8596759259580402958398),(1502,316950433269060387975448985662),(1503,316945898985363894149721702426),(1504,11622025295916046188604),(1505,869291496716894365),(1506,104576695506072249255059485),(1507,111228886720091576758796392),(1508,122059750981767),(1509,1013431976714764369),(1510,1562819446824484926),(1512,9335178535909889638581),(1513,95667779788831),(1515,2596420804489170945546542561706015),(1516,1094473127419953215),(1517,114852675792885824166387804),(1518,13208377724013984366662),(1520,122607224225838),(1522,68010268698597897027166254),(1525,127008760971399),(1526,810743601982406702),(1528,1126034063570124883),(1530,708129208743646459652649230361),(1531,4564020058271003524967986478170158),(1532,16779059419),(1534,56829567971917942927128676333732978710),(1535,106114684551229),(1537,284754622187009191971888775193),(1538,783689563188650030),(1539,13687907491641102581786),(1540,999887088878043182),(1541,18777475341083718233678146044734832674),(1542,15772401883),(1543,1139514621251788846),(1544,5801326277999147150845700701929518),(1545,13020487823),(1547,232759024547773378174956740622),(1548,8191075032088662122631),(1550,5132068672588859887927400547967022),(1551,1013431976714305617),(1552,86441406115155032525709329),(1553,8523395675531976491054),(1554,12064467880474358923270),(1555,1135002771461660718),(1557,8892114357834633912366),(1560,9335178534260622196953),(1561,5111786263590962674189179416854574),(1562,231462835060824),(1565,1085473625686147217),(1568,132506990485703),(1569,1085495067505336465),(1570,9224466541322371391690),(1571,9335178534809706602674),(1573,127008761258150),(1574,9335178507319298572442),(1576,1139543212648243401),(1577,596756016009306079611418329248),(1578,127558852821063),(1579,2596420804489023371579108203110414),(1581,213862662848611),(1582,9224430488882630729882),(1583,9298244509318174605513),(1584,1693423837025034328),(1585,133053390569622),(1586,1089998115900219527),(1587,75566792949966077096001741),(1588,316947713149072761414828572734),(1589,1139539913106366621),(1590,7084346957107501006992),(1591,1013427025824710702),(1594,132506990280785),(1596,66497856851808571939332244),(1597,8412710709691464351938),(1598,9335178535360469106861),(1601,67103463446195868543492121),(1602,8486502192334641905858),(1603,16980467934),(1604,1035923579256791086),(1606,130304611565739),(1607,95667243573294),(1609,9335178535360066453677),(1610,14020102025498757660732),(1612,871548477452536443168008413201),(1613,556749474090266561228193417926154849067022),(1614,106692426456441132593840176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c41580e71811 0xa4408283eb0f8a 0x12ac40680150276 0x224424c888109d2) (w 0x30aa082c88300b6 0x41444480f50276 0x203425484a50c9a 0x5464187eb0956)) (q (w 0x16c24c888109d2 0x1124448888f1106 0x2204324832081eb 0x3d4441805b0932) (w 0x2ccc2da40f59122 0xffc2204105991e 0xdd46028474820f 0x79c3f542918786))) (q (q (w 0xc1c0a2831d039a 0x79e03288791056 0x220c00a81051845 0x20ac60782ba875f) (w 0xe1c0fd42bb89da 0x190415d8105151e 0x844339410587be 0xabc158840f17da)) (q (w 0x1fac43c8307063a 0x4143e283f5029e 0xaec1d784930276 0x16c440849b101a) (w 0x416441801501ea 0x126c40682bb0d09 0x5407a805b03f7 0x41644081051106)))) (q (q (q (w 0x10fa0f3c13b03cd 0xd1c43f83af87fe 0x155c2f543df878a 0xc1c18e823d07eb) (w 0x251c4b5877710f2 0x13cc09d81051112 0x126c40680f5002a 0x2234441805b1102)) (q (w 0x3d431f81fa820b 0x414441805b002a 0xa6c08641059102 0x9ac1848bed0ce6) (w 0x16ec1d085f504ca 0x19040f383c3070e 0x79e1f582bb0276 0x14742e785591115))) (q (q (w 0x28cc5028c231112 0xfac44784f107be 0x126c40681050576 0x5402d80f51102) (w 0x22020fdcc8f1106 0x159c0d5426b983a 0x2d8c43c8c4306d6 0x79c0fd82c904d6)) (q (w 0x4144de87c507d6 0x220424d880d0576 0x54249888710fa 0x5607a888300b6) (w 0x3d400a86430641 0xffc5c8888e802b 0x21dc3618a6508da 0x54272877f0242))))) (q (q (q (q (w 0x16e43f882b0152 0x15d4447861b0f61 0xef422386470b1a 0x5463786a309ca) (w 0x310c342887d110e 0xdcc1b48b6310f2 0xfbc28585770972 0x31bc35184e50a1a)) (q (w 0x5b4448887d110e 0xffc4af40f5802a 0x13945f241058152 0x221c00a8c6f0d46) (w 0x2ccc02d416d90fa 0x2e2c3f588810926 0xdd41e2804d0972 0x15dc2868369077a))) (q (q (w 0x1a8c272816d098a 0x21f4443801518de 0x6ac0a188128357 0x2e2c1b487eb078a) (w 0x31bc35184e50a1a 0x3d43e2887d110e 0x540b684c50aee 0xdd41a3885281eb)) (q (w 0x5446a80f482db 0x29945e2881281eb 0x21fc1ff83af0e52 0x1e741ce83470786) (w 0x1434285844709a6 0x5463786a309ca 0x2244440887d110e 0x263a0d5c0f5101a)))) (q (q (q (w 0x79e00a887f07fe 0x203444888810946 0x1a120d5c1ab01ea 0xda40fdc3bd08f2) (w 0x1a8c27284b50aee 0x21f4443801518de 0xce41f6426b8356 0x152a14dc01518de)) (q (w 0xda41de83850a3e 0x1ec414d857706e6 0x1394135850b0c36 0x221c00a8c6f0d46) (w 0x6ac22385fb10fa 0x2d945b3426b9122 0x13942bb837306d2 0x21f44438c6f0d46))) (q (q (w 0x5740b980708537 0x142c5e483c308ca 0xa6c19c84b50702 0x31bc35184e504d6) (w 0x6ac43e8887002a 0xa6e3268b7e84d7 0x19441e181e305b1 0x160c43b837503aa)) (q (w 0x144416e82e716f2 0xa6c4458a070b42 0x1b7436489930eca 0x2034444851d128e) (w 0x124c09d85fb01ea 0x1a8c2868507111a 0x139443e888718de 0x22440d5826b002a)))))) (q (q (q (q (q (w 0x78c1a881fa83c7 0x9ac28384b50aee 0x21f44438c6f0d46 0x78e00a81ab09ca) (w 0x17dc03d87a300e1 0x2f241de83c306d6 0x31bc35184e5070a 0x18da0fdc87d110e)) (q (w 0x255429e86030862 0x14445028b4b0f0e 0x171444485550b9e 0x186c0fd888b18be) (w 0x12d42bb81e310fe 0x6ac135850d0a0e 0x5463786a309ca 0x6ae448887d110e))) (q (q (w 0x1341ba87a300b5 0x4ec3f583c5077a 0x141c285846306d2 0x139444084d30946) (w 0x21f44438c6f0d46 0xce407a880d1122 0x540d5888f0492 0x20ac054812080b7)) (q (w 0x16a07ac13b02c6 0x13940d5888f0f86 0x1394643405b802a 0x78e00a805b0357) (w 0x31bc35184e50521 0x7ee43e8887002a 0x16c5058ad90a15 0x21f44438c6f0d46)))) (q (q (q (w 0x7ea135c01509ca 0x20ac06a811f009a 0x4ec46a880d04d6 0x1a8c2728a0b0a16) (w 0x16c43e888718de 0x1cec36e8993002a 0xda45b141fb9342 0x2aa40fd833904d7)) (q (w 0x31bc35184e503c6 0x220443e8887002a 0x103c33941e3911e 0x5cc137819d041a) (w 0x73c43f846513d6 0x16ec28585f50be2 0x1a8c27285771416 0x16c43e888718de))) (q (q (w 0x2d8a0b9c88f002a 0x7ee19c836918a2 0x1a8c27281e302e6 0x21f4443801518de) (w 0x22020b9c88100b6 0x223c249850d03ce 0x5cc28384c7101a 0x21f44438c6f0d46)) (q (w 0x5ce02d801509ca 0x5cc02d863f14c5 0x103c52f4173802a 0xa642e1819d042a) (w 0x1c646338643096e 0x16c0b98643096e 0x21f44438c6f0d46 0x1b2a0f1c01509ca))))) (q (q (q (q (w 0x2e5c054854f1912 0x222c28f813b1056 0x1fac43f83730e32 0xf1403d804d1716) (w 0x4442bb8aa706d2 0x142c28381e30c86 0x1a8c02d8173096e 0x139443e888718de)) (q (w 0x12dc28587a3002a 0x31bc351805b02e6 0x54272887d110e 0x264c07a887880f7) (w 0x1fac43f850b0dba 0x141c03d824908c6 0x31bc3518173096e 0x16c272887d110e))) (q (q (w 0x7440e340f5802a 0x222c55485cf1112 0x3d20e3c6430e32 0x9241b483c5009a) (w 0x12dc03d81c70a0e 0x31bc351805b02e6 0x54272887d110e 0x16e35582c2802b)) (q (w 0x5203dc68f0029 0x2e5c2a940f591a2 0x9245fb888e82e7 0x22341f3850b1102) (w 0x220c00a88790d1a 0xf9c0fd8a0b00f6 0x221c43e868d111a 0x3d403d8883002a)))) (q (q (q (w 0x11cc3cf8442838f 0x1b0c3628a651466 0x21fc22a8c110152 0x58c3f5882b01aa) (w 0x131c406887902ea 0x280c44085070926 0x21f407a8887038e 0x1eb207ac07b1106)) (q (w 0x220c00a80f507ce 0xbd4076407b80f6 0x109420d8a5f091a 0x142c0b78163068a) (w 0x12dc32183e70222 0x2a9a076c88710fa 0xf9c28580ed0636 0x224443c888d096e))) (q (q (w 0x1a3c343868d1106 0x2642076c07b002a 0x220c448888d096e 0x3b434786870d1a) (w 0x2f8203dc01500f6 0x5600a807b0d1e 0x29fa03dc3d70dc9 0x2f6444740ed89da)) (q (w 0xf5c64e84d081eb 0x12ac0a683948223 0x18141fe827a838f 0x1d5c37885130c06) (w 0x7462d486a10d36 0x269c5f682610f89 0x545e987eb054a 0x76c43b41e3839a))))))) (q (q (q (q (q (q (w 0x1a1428a864b0b06 0x294c38886df0d42 0x15841e586250c46 0x179c2f4863b0ac6) (w 0x1d1c55a877d12aa 0x21ec44287430e92 0x168433e86791092 0x2fb20edc88f1386)) (q (w 0x79e14983030552 0x92633c861b0d49 0x792137c065026d 0x176a0f2c58306f2) (w 0x13b443f8bd917e2 0x188c2d485e90796 0x158c2b086190c4a 0x255431e863b0aae))) (q (q (w 0x1d243a38a390efa 0x212443d88850e86 0x1a0c00a867d0cf2 0x19842f0863c8523) (w 0xbb425486608533 0x1a842d487030e22 0x189431181f90d9a 0x18ec5f685630ac2)) (q (w 0x255415282a90c7a 0xc4c3a28747149a 0x5543e2882b09a2 0x21ec44280f302d6) (w 0x4ec00a86791092 0x39c40581328577 0x189431185a88593 0x158c2b081d085db)))) (q (q (q (w 0x259c17582e905ce 0x197c5ed865b0c6e 0x1d0c4c686790c36 0x1d1c4aa8745149a) (w 0x19e42b1863c83a3 0x30cc0f2888a8613 0x934020839906ea 0x29fc27582c88083)) (q (w 0x12ac440880d05e6 0x36423841e58932 0x2e840ed888a849b 0x18ec30d888f0522) (w 0x5433c874712aa 0xa461528bec83b7 0x13d41eb87c504c2 0xc7411e81cd03b6))) (q (q (w 0xa62164c0150cf2 0x1d1c0ed8a4d12aa 0xa6600a86790e8a 0x1945f682130109) (w 0x20ac3e287eb0562 0x23c0a6814b0792 0x203414c84f709ea 0xb7418b829303ce)) (q (w 0x23e00a86790592 0x424107807904e1 0x20ac27580e7173e 0x8f40e681db03c6) (w 0x794440880d063a 0x23c24984990956 0x23e555888d002a 0x1bbc37185150081))))) (q (q (q (q (w 0x1a6c44487570e22 0x188c32586a10d5e 0x17842ab85610bc6 0x18ec43b888f0386) (w 0xb9c0e882e90c7a 0x203455a895503fe 0x1d0c3a4874703b6 0x221427b82990576)) (q (w 0x19f433c884910f6 0x4ec448888d002a 0x1064488883011e 0x10425582bb1019) (w 0x2244441808f111a 0x220c15587eb08ba 0x23e28c859c8083 0x16a20edc2e70cc1))) (q (q (w 0x2d220f1c5610ac6 0x2444db41e58b92 0x36c06f869e8533 0x374070869c8577) (w 0x1314260834481bb 0xde624d89ee8593 0xe56212841b0c1d 0xe661d783ff14d1)) (q (w 0xe8611c884b0475 0x31d21efc0a9146d 0x279c32d84fd0b3e 0xfb63c88799149a) (w 0xfbe23a8a67087d 0x2f0a1fcc3e90a15 0x25d42a043fd84c2 0x3643ba441b8c7a)))) (q (q (q (w 0x35426f811e884b 0x112632184ba8863 0xb9c3ba87011671 0x11be56285e488c7) (w 0x2a62240c75b0c05 0x180a243c19704a6 0x160a245c96715ca 0x2c3c2f3853f0436)) (q (w 0x19ec33b877d12fe 0x7940ef89988437 0x86e10d87a88977 0x131636a82191435) (w 0x26bc265c6510d09 0x31ea278c4d5113a 0x13ce248848f083a 0xad426a8c0d0741))) (q (q (w 0x131443084fd836e 0xe82262c9af09e2 0x2dc4ef44f1836e 0x13142a1c4d90a37) (w 0x1b5403784d50272 0x6240c3823a8a9f 0xc9c19486f88ab3 0x156427e8a568ab7)) (q (w 0x1bc2a780eb0ab6 0x136426b88e50daa 0x77c48644c5898a 0x21840358ba689fb) (w 0x22722a7c6d509aa 0x13f6328864d09fa 0x159e2ce8c8d0b29 0x2b7c36a84d5026d)))))) (q (q (q (q (q (w 0xf0c1b384f28ad7 0x146c36a4367878e 0x13ce2b5854f09b2 0x2f022a7c15f0065) (w 0x19dc21284a305ce 0x6a40d38ad68ad7 0x15fe28886028ae7 0x1f1a231c4ab08c5)) (q (w 0xcc41a645b5848e 0x1bb41134331863e 0x175601586ce8b8b 0x176e192852115ad) (w 0x10e34c86b10085 0x177630e861f13fd 0x17b600e801f0aa5 0x287a305c65105b1))) (q (q (w 0x303447744c5898a 0xb9c25586ad0c1f 0x13540198155102a 0x13644d784f30daa) (w 0x2982315c4c5048e 0x18ac47a862f89aa 0x18ae26c89af14ae 0x18ac075851b0271)) (q (w 0x13644d786d509aa 0x1f3a315c6d5142e 0x13cc36a862b0a9e 0x150c09c454f89b2) (w 0x150e2a7804d09aa 0x153e4d786d501d6 0xa8a2a1c5430da9 0x298447a462b834a)))) (q (q (q (w 0x136433b84d508c6 0x20542a180cd0c1e 0x295c4d784d502aa 0x13cc26284d90a9e) (w 0x26ba231c0330daa 0xb9c48984d514c2 0x1b5401981551032 0x19722a1c46309e6)) (q (w 0x186c31d854f95a6 0x1fe4473867708aa 0x183e27986d502b6 0x244448985a10066) (w 0x19343248643121a 0x118c4d785431682 0x104620e841088c7 0x135414f8a170271))) (q (q (w 0x150e4d786d501d6 0x150c16b83190065 0x194436a80eb09e6 0x118e4d7846314ae) (w 0x118c47884d9121d 0x150e1a98b1888c7 0xb9c01981551031 0x194452b84f30daa)) (q (w 0x26bc5a086431226 0x8f40d282268d33 0x167c2aa85f30a9a 0x186c22a865d0c6e) (w 0x1bec4aa86fd0dd6 0x19dc356c9790f42 0x244447384630cf6 0x233c28f86431226))))) (q (q (q (q (w 0x1a6415f86490c9a 0x13f433f865114ae 0x1fe44d78b41098a 0x1ac627986d502b6) (w 0x242c288861b0c09 0xafc37d87870d62 0x13f43288a570cfe 0x2444326890d098a)) (q (w 0x2d0432189130c92 0x2a6215fc699135e 0xaa418d860f0b3e 0x190c489890908c6) (w 0x192448884f30d32 0x176a358c9af1682 0x3dc30180c30056 0x25464a843b0156))) (q (q (w 0x1e4435e898d149a 0x16942d3879b0f1e 0x233409d860f0c76 0x1f4c486885f120e) (w 0xafc13b827902be 0xb0c06b84550c36 0x56c3fc86b10d5a 0x244c32688cf0a3e)) (q (w 0x239c32489110c86 0x13f433b867b08c6 0x295c34c867f098a 0x20644d78b410ca2) (w 0xcc36a84f302aa 0x11741f6863a812b 0x4ec18d80d78c36 0x186c22e86a481ef)))) (q (q (q (w 0xafe2aa85f684f3 0x23cc231867701ed 0x12ac0ad87f50c92 0x13cc0198155102a) (w 0x25426c88f50daa 0x2564d78b410c86 0xca07bc06b1579 0x58c01943ed9392)) (q (w 0x27b405b8a188877 0x4dc035885c88c7 0xd4450544c588c6 0x27b426a84c489b3) (w 0x25b45ed44c589ba 0x25421d84c489e7 0xdac53d44c593da 0x169e2d0865c89fb))) (q (q (w 0x176e34b86d90359 0x1672307c5110c09 0x1f2234bc597073e 0x1a6645a882f028e) (w 0x229c42180d31041 0x1ac625584f68d5b 0x3d2360cb1d0db9 0x2dca07ac315021e)) (q (w 0x1438946cd8c8a 0x93c00246cf923e 0x81c0fa46d384aa 0x1442746d5846a) (w 0x194416d46db9142 0x6240c382348dbf 0x27ba370c1a3000a 0x304c11a46e3889e)))))))) (q (q (q (q (q (q (q (w 0xffc4f746ef846e 0x1bee2768af88de3 0x1b8437ec1e90ddd 0xdfa380c833107a) (w 0x103a381c83d000a 0x19bc214c66b0852 0x1c6657386388e0f 0xa144228a910f0a)) (q (w 0x18e23adc67904ea 0x21123aec6790a9e 0x1d7430c87850c22 0x16843ad82d505ba) (w 0x1d6e2ab8841108e 0x7a43bac00513f5 0x1b40c9477f9172 0x1dd23c0c29d0476))) (q (q (w 0x1e0416a47759172 0x28fc449877f115e 0xa9c15687751512 0x2d415147818556) (w 0xb3c4fd8789836e 0x8ec03689fa8f3b 0x1dfc3ce82d3053a 0x1e0415382ad1512)) (q (w 0x1e061558a3f1126 0x1e7611a829d05a5 0x1e7e2d085570eb9 0x1e8e308841f0c65) (w 0x1e0410688af0ddd 0xab4449877f0eea 0xaac51f8a89054e 0x1eb603489fa8f03)))) (q (q (q (w 0x27da3d8ca99117d 0xa8a405c3ff0c36 0x1a40c448138166 0x212e12982350472) (w 0x139c458844f1169 0x181c2518c0690ab 0x39446088b31022 0x33433f866701d6)) (q (w 0x1e7c0a88b4c91a3 0x212c3d688bf026e 0x2356457831110f2 0x224c333860f1181) (w 0x18ec3c7898d11aa 0x183e05986791356 0x564408807b0f91 0x4dc2d0813b02a2))) (q (q (w 0x21e442587ad117e 0x230433388930622 0x19fc33c860f0c36 0x22c203dc0b3115e) (w 0x234446088b307fe 0xaac307c66701d6 0x22d2425c7810166 0x13b403d813702ba)) (q (w 0x1dd440982751676 0x1e0415382ad0166 0x4da03dc2ab1176 0x26ac4f748138f5a) (w 0x204445a84a301b2 0x204c09d815102ba 0x224c459831110f2 0x1a0c325864907ee))))) (q (q (q (q (w 0x2cc14e87a30c2a 0x186432a87810cf2 0x1d44155861b1182 0x1e02409c07b0ae2) (w 0x258431d48d189da 0x128c458844f11ab 0x5440ae8811116a 0xaac33f86790276)) (q (w 0x1bc0de49538f02 0x25b609b86fb12bf 0x25b24afc01d12bd 0x7243c080b312a6) (w 0x204e409807b11a2 0x27ec18881b710f1 0x2cc09c80eb1126 0x25d64d581c692db))) (q (q (w 0x25b400e87ad0379 0x1e0446888131166 0x1ee03d81c90556 0xaac409c1bb13f5) (w 0x26a444948d180f6 0x25e61aa802692db 0x3140648b3b13f6 0x234403d87810556)) (q (w 0xaac59d878080f7 0x2cc2768136818b 0x1ee3c0807b018a 0x296c15182751095) (w 0x224c33388c10c36 0xaac3c088790622 0x14fc2ab87b0818b 0x143c239873912fe)))) (q (q (q (w 0x19f4558859706ea 0x85410688b90cfe 0x22cc40884a31176 0x33440980eb01ca) (w 0x69414e82db05aa 0x7b43278781018a 0x224c15682a70eea 0x1ec45e88790622)) (q (w 0x744fd40c58556 0xa8c13a860e8193 0x21544a981328c1f 0xb7445984a30492) (w 0x183c16c82f91022 0x32433388c10c36 0x193c0f68781018a 0xa9c3ba807b117a))) (q (q (w 0x21e41888893055a 0x25d445a47398556 0x1ce4275813302ba 0x19fc33c805d0f92) (w 0xb6417c881105ba 0x199c460861b0c1e 0x7b43c080c50192 0x1dd403d88bd0c9e)) (q (w 0xc4444982ad054e 0xaac4fd82ab10f2 0x31628c855280bb 0x1dd2064c5190a99) (w 0x7ac0e6860f854e 0x1ce6155823b0472 0xaac3d8c1b713f5 0x1ec45e873900ba)))))) (q (q (q (q (q (w 0x27da03dc05d0556 0x1bc03d473987fe 0x1e04059878100ba 0x1ee14982d480bb) (w 0x16dc32084290179 0x56460c40bd85f6 0x1e0427686848853 0x19e41ff86e29097)) (q (w 0x22d424d88b10dc7 0x5440ae80cd1022 0x1e0409b81390276 0x1e04059806f0556) (w 0x22cc155831110f2 0x18fc32188931182 0x230c42586830c8a 0x103a02ec2ab00ba))) (q (q (w 0x107c143415d9646 0x8ec0f583a08f03 0x21562de84869097 0x1ea468c5b70b2d) (w 0x574318407b851a 0x126424d882482bb 0x19e4123811092a7 0x1faa4bac67f0cfa)) (q (w 0x203a4c4c80d0296 0xde24c7c7ed0296 0xf5c4b143798cf2 0x6dc14682a2932f) (w 0x266602e896d0566 0x22344d4c14f132d 0x1fac3e288891106 0x26be18186da9357)))) (q (q (q (w 0x26f644e849b101d 0x14524eac5af0be5 0x182a28ac6a10eae 0x35c447460b81d6) (w 0x19e43f588910082 0x241206bc05d0cfe 0x27ae4a988170956 0x27f63f0861b0fbd)) (q (w 0x281e33f867911a9 0x41a50bc45d0c36 0x81416c472b8e56 0xb4411d4a19863a) (w 0xe9c2e142d18d0a 0x287e30c8bf09437 0x28be19c833b09a5 0x2ba251bc9eb155d))) (q (q (w 0x286c3364a2f945e 0x111c24984f29437 0x186c33c850d0a16 0x124c223850889e7) (w 0x295e27182869483 0x296e22e814f0221 0x193c325851f0a99 0x6c010823894cf)) (q (w 0x1664323851c94d3 0x6743804a718b36 0x20fa380c211032e 0x17442e780150372) (w 0x143253dc67b0cfa 0x17342f54aa18792 0x82c10882349557 0x2ace2ab85e6955f))))) (q (q (q (q (w 0xcec19983f118bd 0x16bc5e88b06958b 0x2b4e1d184cc9593 0xdfa56bc3f10a0d) (w 0x139415e4ad9836e 0x1206240853c95bf 0x18b634485a10c59 0x2b860e983730add)) (q (w 0x20da573c1df0b05 0x52c3f24af98932 0xc1438188090562 0x195418e829313ca) (w 0xd541bf42b1905e 0x2c060dd837e93cb 0x27964f285190aa6 0x1a84388802d0185))) (q (q (w 0xac4ff4b058496 0xf0a58cc02d160f 0x1b41bf4b1d870a 0xe1427283c71643) (w 0x1a1c34789129647 0x2cae5aa88b4964f 0x260628889810d01 0x21fa5a2c4550fd9)) (q (w 0x2dc3f44b4988aa 0x2d562ad8558969b 0x1fa25abc9c9016e 0x1bc5ab4b7388aa) (w 0x2de622a883496af 0xc4c5ab8b7f8fca 0x93c152870296af 0x2dc0db8026970f)))) (q (q (q (w 0x11543fc4b9580d2 0x11743fa4b99889e 0x2d5c5cdcb9911ce 0x1eb429a813696af) (w 0x22c422888b509ce 0x2d5e5ab8a3f0fde 0x22c25cfc3e70bed 0x2a425d1c7ef08aa)) (q (w 0x14fc60686850c92 0x2d5c0b18b9a974f 0x2d5e1898b7f1746 0x1faa5d1c4511161) (w 0x1741888b571692 0xc0c17f870296af 0xce45c589e89753 0x9a4131870293d3))) (q (q (w 0x2ec64f28844975f 0x1ad43044bb9907e 0x1e7235ac3ff020e 0xaa415286e103d2) (w 0x2eee2ad81868f3b 0x260e4b385cb1305 0x2f0638880570d3d 0x147a4d9c5d11365)) (q (w 0x8443a9451f865a 0x4b609680948ea7 0x31725e7c6471889 0x13b407b4bd18c9e) (w 0x2d3e1948b4e81ef 0x16c25e9c6450d09 0x1a240f245b189be 0x2f562748c0c83cb))))))) (q (q (q (q (q (q (w 0x2ce25ecc6871929 0x13740834b398d12 0x2c60588428820f 0x2b22214c19f10a9) (w 0x137c5e248558c82 0x26c626f89b09593 0x7ea5e2c13d17e9 0x25402041fb86da)) (q (w 0xdb6341899c8083 0x16e205ec19d0179 0x137460145b9952e 0x10261918408933b) (w 0x2a1254bc64115e9 0x193c5064a8588a2 0x1a9633c86a4941b 0x1cd24c1c68d1305))) (q (q (w 0x1a1c5bb47358626 0x2bb619c8aec95eb 0x16a25bbc4e1182d 0x13741f745a98a4a) (w 0x446348811087df 0x71a0f1c52303c5 0x149417641c78d16 0x41626f810485db)) (q (w 0x15ca1b3c4e906cd 0x148c4df457382fe 0xf7e27083de937f 0x18b24d5c0951355) (w 0x173c4c0462d8b92 0x296e3478a5a9303 0x176225dc5d10975 0x135c19745d98cf6)))) (q (q (q (w 0x135e2748b64865f 0x3132439c1a310e5 0xc4c4d84b658c8a 0xebe26e83ae9363) (w 0x2f6a573c5d115cd 0x67c2434bdb8d1a 0x1cd626f8734890f 0x1b92576c4e915d9)) (q (w 0x13741cc46e58d16 0xa6e274829a8733 0x12ea13cc68704f1 0x19d42ec44bb8d12) (w 0x1c5626e87148bb3 0x2afa5efc20b0b85 0x2ac145827b0076 0x180c238846d0116))) (q (q (w 0x14441ff81070c12 0x11ec1c3403b8cfe 0x107c31a86108117 0x11ee0db8c62883f) (w 0x18d61d7861b1485 0xde2521c4a317b1 0x364378437987fe 0x1bc255fc49b0de3)) (q (w 0xd9a378cb570cf2 0x168c4ff4367870a 0x8543708bec97c3 0xaa42fb85f50a56) (w 0xc445f1c31d1442 0x279c27b4be58792 0x2fa63cc84ab17cf 0x2fb42de863d1122))))) (q (q (q (q (w 0x19fc33c82a9054a 0x220c4068b570622 0x17dc2aa81550276 0xc445f281630bea) (w 0x82c0fa4be58792 0x1ebc11b858b17df 0x17d45f28bf180de 0x8d25f2c3c9056a)) (q (w 0xa943704bef97de 0x2a725fac83d17e7 0x2c862d98bf51642 0x17d25fac2a917e5) (w 0xc4c15a8a7f1642 0x2fde19c8aca9643 0xc4c5908ad917dd 0xad45f28a7f0bea))) (q (q (w 0x2fc42fa4ad98792 0xad44b68a3f0792 0x1ec411c4ad995b2 0x126437147ad8f5a) (w 0x28fc3d6896c9643 0x82c54c47ad856a 0x6e454e8237033e 0x1b944484a9d8472)) (q (w 0xa425f2c59f0b7a 0x79c18e42918552 0xf9c5f141e782aa 0x30d42f94be382c6) (w 0x262427d8be50e8e 0x19fc33c805d0522 0x20343d68ad916ae 0x15ec1624be58622)))) (q (q (q (w 0x79c5f288828af7 0xc443d68be397c6 0x8e40db8b5497cb 0x14ac29685f296ab) (w 0x1bc5aa8be497e3 0x2d563d6831117c6 0x2f8e5aa831306fd 0x14045f2c4fb1071)) (q (w 0x18343cc868513ce 0x4ec2aa85ed0c7a 0xc742f985f5090e 0x8d415182070416) (w 0x19e45f181b708f6 0x2a7456c8b570cfe 0x29fc189883d17ea 0x11ee15a87ad16aa))) (q (q (w 0x1e6454689e717c9 0x17cc09d85550c7a 0x8d4103820b063a 0x19e45fa847b0542) (w 0x1eb456c8b570cfe 0xc4c15a8a7f107a 0x284c243447b96aa 0x2a62280c215040e)) (q (w 0x15b256cc1b9035e 0x126c3784b5597ee 0x220c447887f1102 0x61a378c311101a) (w 0x163c28f4be38346 0x1534625856e97cb 0x6242ad837e97ef 0x8d411c831300da)))))) (q (q (q (q (q (w 0x2cb62738b2c97f7 0x307a600c739106d 0x7ac4204c038926 0x19c42382370b42) (w 0x269c27d87bf0562 0x210c5ab867f0cf2 0x1a92158c31308f6 0x1efc251824b05da)) (q (w 0x20244238067106e 0xc145888ba70692 0xc7441a82dd1752 0x1794158883909ca) (w 0x1df441388310bd6 0x15043cc89e70f2e 0x19f40d2878f0eb2 0xa94381805d0fca))) (q (q (w 0x155c31e81af0f5a 0x6e441f847b1086 0xc4c5ab867917f6 0x11e45178b4e8563) (w 0xef42868ba9060a 0x1394342831d0a16 0x824042483d907a 0x269c3df8067046e)) (q (w 0xac41e4883d1072 0x17415287e50e06 0x279c0d787ad0cfe 0x1d642a083470f32) (w 0x2d5c33c863d0f1e 0x210c2ab867d034a 0x2fec0dc883f08f6 0x155c49542b18626)))) (q (q (q (w 0x19f433c841a907b 0x269e0db8bba8837 0x2fea158cbfb0562 0x126c3e849a7934e) (w 0xb9c30d81c6969f 0x302627587c2980f 0xddc1bd8b310499 0x20dc42084a31712)) (q (w 0xbb44228ba71742 0x19fc33e86790f0a 0x155c41d88271062 0x20da5c4c313108e) (w 0x1a9442084a31646 0x211c5c482e70f3e 0xd241a5834709ca 0x1e3c3ac87330836))) (q (q (w 0x155c5ab86790c7a 0x18fc54846a58626 0x6e441f86850356 0x92c2ea479f89ca) (w 0x1d6429f879f0d4a 0x202431e878f0f2e 0x5dc0b787e50f7e 0x2d5c33e867902ea)) (q (w 0x155c15881a50f5a 0x210c5fd81b9107e 0x1756189847b134e 0xf1424d84e9106d) (w 0x1efc0b580671012 0x13ec26884f70792 0x106c3cc834713ce 0xc4c33f86790c7a))))) (q (q (q (q (w 0x20e42ab813b16ae 0xac40d287ad0baa 0x210c5fd81b9107e 0x20d4189847b134e) (w 0x222a158c313134e 0x2a3a20dc88f1742 0x1eb207bc3c901ee 0xc4432a847b0082)) (q (w 0x3024447447b8562 0x28bc57484930492 0x17416e8ad50aee 0x139c0b1831d03ce) (w 0x2d5c33c865508f6 0xac415a8a7f0f5a 0xc14148447b8622 0x187438845d5863a))) (q (q (w 0x298431f86f08d4b 0x4ec53f81e70d0a 0xad43d685d50f4a 0x3b20f3c3110562) (w 0x79c15880ed856a 0xc44158847b1122 0x26e410281f083cf 0xa2c2bd888a83e3)) (q (w 0x223c3138ba105be 0x7f416242b18622 0x187c2ff86a105c6 0x1c44387878b0562) (w 0x9342398419071e 0x21ec44288490cfe 0x19aa0fec0d90622 0x7f44408643062e)))) (q (q (q (w 0x1d3c355880d01da 0x18642cf87430e66 0x255431d82ed1122 0x1d243be85e90e8e) (w 0x19f45ab867f09ea 0x212433c81e7047a 0x3b6188887910f6 0x222c30e861f17c1)) (q (w 0x18fc32081f9111e 0x3b4183866b0522 0x18ec30c82ed1122 0x212443c85630ac2) (w 0x2554188887b110a 0x1df42f4859f0e8e 0x2d5c33f84f50e92 0x19e40f3823d0cfa))) (q (q (w 0x7f6130829081db 0xac6188829110f1 0x43402e842d013d 0x220424d880d02aa) (w 0x124c33786730c86 0x83410782110082 0x3dc07682b1033a 0xad453f81e709de)) (q (w 0x3b62eb831110f2 0xae434d8c5b0b05 0x293433089bb17b6 0x7943bb8779156a) (w 0x8f433e86790b42 0xc44442884903ce 0xadc1ff8b5e8563 0x186c12488810c76))))))))) (q (q (q (q (q (q (q (q (w 0x2e84342888f0c9a 0x2ba4249887f16ae 0x19e402e8ad50aee 0x139c188887902c6) (w 0x2d8a15bc2b514fe 0x13cc1b4888f1812 0x222c15883c90a1a 0x2ba42498531056e)) (q (w 0x19e402e8ad50aee 0x139c188887902c6 0x219a158c2b514fe 0xade15a8a7f09ce) (w 0xd1c320851f0a95 0x223c20783990cd6 0x203444080d9056e 0xac444884c7096e))) (q (q (w 0x158c2bb8ae90926 0x84402e887f15aa 0x2d5c0ce81f9041a 0x58c273855503ce) (w 0x31bc15a8a7f10f2 0xc4433c80ed1106 0x3b618888790522 0x2234158c2630521)) (q (w 0xc440f3887901da 0x19e407b85ea81db 0x29fc0f3823d0cfa 0x3de0768311056a) (w 0xade5ab86790c79 0x3b407b877b12aa 0x79c1588311111a 0x79a076c31110f2)))) (q (q (q (w 0x3de18888790562 0x223a158c3491661 0x2d5c1888ba10e2a 0xdd459983c08573) (w 0x131c40680d908e6 0xae444585a11122 0x124c1e4850d06d2 0x1df457485eb0bce)) (q (w 0x1e3c3cb85770e66 0x26ac15b84e715aa 0xa44130887f0aae 0x19f433c805d0636) (w 0x29fc0f3823d0cfe 0x3b44448879056a 0xc4444080f7111a 0xc4402e89aa856f))) (q (q (w 0x21e40f381fd01da 0x106a15cc31101ee 0x224417382491386 0x124c25c84b7101a) (w 0x17456a857715d2 0xadc27582b902c6 0x2d5c33c80f7111a 0xad453f81e7047a)) (q (w 0xc44076888910f2 0x3de0db818681db 0x28fc15a80b71331 0x79c12b89fb056f) (w 0x2dc2ac42b981da 0xae615c87c8858b 0x156c18d82c5026d 0x1efc188c4ed00de))))) (q (q (q (q (w 0xc4c1eb82b904b6 0xe8215cc0ed03ce 0x27ec07881b7070a 0xb1409b8a5d02ae) (w 0x13b4037855b0f5e 0x79c15a8311116a 0xae615c83c901da 0x2e1a188c06d15dd)) (q (w 0x79c51f841984aa 0xae618982b901da 0xc4c0f3841901d9 0xb9c5ec4419947e) (w 0x165c34b85c68837 0x15ee2ab892888f7 0x9540d186d30ab1 0x1b4c38245c7849e))) (q (q (w 0x19f433c8ab88bab 0xae40f3823d16ae 0x22ec15285d48573 0x168408845d5922a) (w 0x17fe00389de8223 0x244447b810711cd 0x153429488728c4f 0x155c2ea81b90546)) (q (w 0x95412782b90aaa 0x1a5e15281e701da 0x155c15181b91175 0x73415982b9051a) (w 0x3b40f3869700ba 0xace20c8535051b 0x3b420c80b71775 0xbb43304697851a)))) (q (q (q (w 0x186c47a46d38cbe 0x2dc38246f191e6 0xae42ab8419051a 0x1e2e0c68bf68573) (w 0xacc12a86970572 0x175c20c828d016e 0x652146c0ed03ce 0x9641298775056e)) (q (w 0x79c076828d117e 0xace31f8c46832b 0x230a15bc8551185 0x1c0ca42b98932) (w 0xa942e3419593f6 0xa3412e891d00de 0x6560ca81e701da 0xa340ca8b09147d))) (q (q (w 0x3b618981e701da 0x1e140cac45d140d 0x20dc24c864b108a 0x211c076882d0ca2) (w 0xa364b0863c83cf 0x2fc418e850117e9 0x3b4427431384ba 0xfac1f381788833)) (q (w 0x2fd419981928a03 0x6bc12e8bf10ada 0x278234bc1b9036e 0x277c43087131642) (w 0x192c1f3850113ea 0xa7406685bd05aa 0x3b43ce805d17ea 0x17dc0db83130276)))))) (q (q (q (q (q (w 0x8d45f88ad90d2e 0xbbc370431384ba 0x6bc189869785e2 0xc4e12e8bf1046a) (w 0x2fc418981e917e9 0x6dc427431384ba 0x213a3cfc31301da 0x97411c80ed00da)) (q (w 0x2fb2189c79f0626 0xdfa3cfcbaf062a 0x7cc55247a5862a 0x1e9454741f3833a) (w 0x22445b48a168f4b 0x223c3f588811106 0x126450346318c62 0x20dc41c878508ba))) (q (q (w 0xc5442288470fca 0xa941898a7f0c62 0x18c42d787068c63 0xc4c53f864f054a) (w 0x1eb62d786cc8e0f 0x107c29482a90009 0x7b407f87a50f5a 0x1c1c14282d505ae)) (q (w 0x193c15282f302ce 0x3bc09d831314fe 0x98c134879e8e0f 0x1e92134c2a50626) (w 0x1c1c5e8479f800a 0x29fc15282a90f3e 0x1c1e1348bf10626 0x18a62fa862915a5)))) (q (q (q (w 0xaa43cf80ef17a1 0x2fc41898a7f054a 0x1c1e383816f04d2 0x1c1c2d582a90f3d) (w 0xa941898a7f17e2 0xc54381470784d2 0x16ac154879f8522 0x1e96152831314fe)) (q (w 0x1e7e15283130f3d 0xb5443f899d01e9 0x128c55385070d06 0x16fc44884d30aee) (w 0x3542fa820b0b7a 0x5bc637880d07e2 0x220443e819f0cf2 0x12645f343f1862a))) (q (q (w 0x16f431e88910f32 0x19e42fb85f50aaa 0x192c16a47ad8cfe 0x186c06b80f512c3) (w 0x82c2de88910932 0x255431e85550be6 0xf2427d89650e8e 0xfc4441845d0f5a)) (q (w 0xc6409d867f0cf2 0x17418a87eb1102 0x1e94134831314fe 0xa143d140d78f3e) (w 0x15541f38b6687e3 0x196c3d389550c72 0x19e432588450f0a 0x14042fb47ad908e))))) (q (q (q (q (w 0x1e9c4aa86390aaa 0xa1442287850cb6 0x211c25187ad05aa 0x167c10585bd0b7e) (w 0x19e40b7880916b2 0xc6402e826914fe 0x1c1c189879f0f4a 0x27ba134c0d7106e)) (q (w 0x184c16b83f7019a 0x186463e8631050a 0xc4c53f8679140e 0x19ba318c7a50276) (w 0x124c24c88470b7a 0x20e422e88370c62 0x19140f346318fca 0x1f9413488390c62))) (q (q (w 0x17418c879f01ae 0x1e9409d831314fe 0xc5444840d78552 0x57463e41e7908e) (w 0x194419042698b7a 0x35e1898a7f01ae 0x281a189c20b05a9 0x281a190c4930c32)) (q (w 0x21fa318c45d0956 0x20ac25180d5133a 0x1e7e5a4863a8e0f 0x1e9633c87a712aa) (w 0x18ec31c845f1815 0xd9458347ad8cf2 0x111c58280c30bce 0x1af43be86a30a0e)))) (q (q (q (w 0x3e43d6879b0f2e 0x124c25684af05d2 0x16843d2865b0cba 0x220427182bd1116) (w 0x35c446867d0e0e 0x2214424888703ce 0x19e4637887d10f6 0x203453f829103f2)) (q (w 0x30e0bb87c502de 0x192c3098a571721 0x30c07cc88f01ea 0x19e463786331056) (w 0xf240f240c394fe 0x2202256c4f306cb 0x3d43038bf9180a 0x81441582d504ea))) (q (q (w 0xa4453f82f1063a 0x223a07ac78f131a 0x193c325888b095a 0x1e5c3be80f50d06) (w 0xc7411e80d7111a 0x1e7c53f829105e2 0x30e0f386790186 0x203417981fd0639)) (q (w 0x4ec0a1813d0f8a 0x29fc02e87eb0186 0x128c4ce40c39056 0x2f6a0fec0d501eb) (w 0x3e2234c60308d2 0x31bc06186190c36 0x19e453f81e71056 0xc6c37e8bf48187))))))) (q (q (q (q (q (q (w 0xb5411785c681f3 0xc5c34b41e7863a 0xcb429480f903ce 0xa94142864b07e2) (w 0x14a45fa40f98552 0x247c30d892283cf 0x278430d86ce89e7 0x85a279c4f3000a)) (q (w 0x85e2e080498092 0x1706178824f0f39 0xac2f386d10ef5 0xae33e86790496) (w 0x1c3c22f83d51575 0x188c2d0802b031e 0x1f7c49788050c4a 0x24cc46f88710af6))) (q (q (w 0x186c293867d0cf2 0x139415e82170712 0x35c11a81a50372 0x5dc0b781f900ba) (w 0x93c17881e9063a 0xa9415480f909e6 0x1b44f0402b8186 0x93c0f482370056)) (q (w 0x3e415482a509e6 0x1944077402b8186 0xc740b784e50d0a 0x67c12782f10b82) (w 0x8c42e3424b8186 0x2542118c2a517ea 0x245448c85570a22 0x694118891d123e)))) (q (q (q (w 0x2e0a118c67d0cf2 0x2ad44c68a4d08d2 0x144431c878f0f22 0x23ec48a89190aae) (w 0x19e448e891f1246 0x21cc05c82a28713 0xaf41188389000a 0xac07c805d01ae)) (q (w 0x92c27282a9054a 0x140c6402b8186 0x19445fc40f98a52 0x6e45fb402b8056) (w 0x30c06b802b0463 0xa94154824b01f2 0x30e13f88728057 0x92e49a861b1265))) (q (q (w 0xe2664283270779 0x28321eac5570c71 0x11a61968329066a 0x33e06880cf0d3d) (w 0x170633f86791931 0x18ce59c8aeb03c9 0xb6c16c82f90185 0x1b4602f823a8d2f)) (q (w 0x1c0a37ec28512c1 0xc72383c2a50552 0x1914335477b840a 0x1e7e32785968f3b) (w 0x1e723d2c2a9105d 0x19e438c47ad82ba 0x20e422e828c8e33 0x1864336849309fe))))) (q (q (q (q (w 0x84418e813b0e32 0x1d6c5488bd30f5a 0x147c5fb883f0aae 0x1743f2867f0cf2) (w 0x1bf442280d71086 0xbc416a829d04ea 0x3b441682a50e06 0x20dc20286928eb7)) (q (w 0x202402280e9007e 0x1c4435986a105d2 0xe442a0835b14a6 0x91c10f821d0442) (w 0x1dc42f385e5082e 0x29343be86070cb6 0x1e5c3cc8759131a 0x18e4005878f0f22))) (q (q (w 0x211c3c2837f0eba 0x16742cf85b706ea 0x14c42ab851d0b2e 0x19e441d88271062) (w 0x7e4076882d0cfa 0x1c0441580cd108a 0x143c5fb8597107e 0x18ec3c7898d0c0a)) (q (w 0x1d6c05e878516fe 0xb5416c8275053a 0x35c421805d0cf2 0x1c0c17886fd108a) (w 0xfe076882d054a 0x5bc18e823d0959 0x128c24c88091072 0x1e5c526877d17b6)))) (q (q (q (w 0x11606b88430f22 0x1160228b790c75 0x21044238785106e 0x1a0c32786450ca2) (w 0x19e437e8845007e 0x1c0c178805d0fca 0xfe076882d054a 0x211441b861b0089)) (q (w 0x19143258651108e 0x3b441686790d06 0x116420805d0fca 0x20dc24f83770ecd) (w 0xb5c28783f708fe 0xa145ce86130e22 0x188c31288450d42 0x1a144e388470f0a))) (q (q (w 0x19f441d88271062 0x21040ea81f90cfe 0x1864076882d03da 0x18ec31e83090ac2) (w 0x2dfc06b88430cf2 0x20b417881ed008a 0x202210ec05d01da 0x2fda10fc8370946)) (q (w 0xfc4548883f1602 0x211c2d085830a1e 0x75406b88430cfa 0xbc40f680451082) (w 0x1e3c55a80ed105a 0xa94381803f043a 0x13fc27b88388443 0x4ec11086cd0926)))))) (q (q (q (q (q (w 0x1e644f38685063a 0x82c0228b7f043a 0x19e401f820503da 0x1c0c178805d0cfe) (w 0xfe076882d054a 0x11633f86791759 0xbc40f686fd0179 0x88622a8106843b)) (q (w 0xfe3d2803f105d 0x12b63228a1b0f39 0x19143d68037081d 0xf5c4b24037895a) (w 0x12b633f867908ba 0xde01b82110f59 0x2b3227fc2470f7d 0x2ed45ec454196aa))) (q (q (w 0x287c32f45e78d0e 0x172c41f46b388e2 0x135c19383568d9b 0x19721abc4e9070a) (w 0x1a2430d85570436 0x143f4421b8b42 0x143a047018ffa 0x140c4475b9232)) (q (w 0xaa407c841e8ebb 0x174c2e889248ecf 0x5407688768f4b 0x26c406988168f8b) (w 0x19045814871823e 0x221632282d490ef 0xbd43ce488785ea 0x25865f886e092a3)))) (q (q (q (w 0x13e2024c1f70091 0x1c7c4f3814d0936 0x2174086868f1342 0x3b4430804b0012) (w 0xcfc21680950ba2 0x2fb43ad86db000a 0xa5c25e840f0a12 0x97413183c90a5e)) (q (w 0x17c4339831b04da 0x19043418b810be6 0x7de31f86430c8a 0x25c24ccc68f0d51) (w 0x20144d3c68f08ba 0x269a4d5c0951222 0x1b6c43085d101da 0xa9438080050eb6))) (q (q (w 0x269e04a87c50556 0x1c7c430849b10b9 0x21824dcc2a5000a 0x1fe415789c7800a) (w 0xabe3e988190292 0x1438f814d0011 0x5340a587ba941b 0xabc1528a0c9437)) (q (w 0x432157c9b9134e 0x1a3c5ba404b8096 0x1c14288886115ce 0x61c2e880ed0a9a) (w 0x1d6c0d186db0d9e 0xabc0258295000a 0x1d4c28580950f8a 0x73418d826d04ba))))) (q (q (q (q (w 0xa562cf852d0a3e 0x1174157c68f12e5 0x1d6c38088610ba2 0xa94506c095000a) (w 0x26e40b3815501ae 0x2543e2813b134e 0x269e2968bf50552 0x26e606c80e31011)) (q (w 0x226250fc0d5101d 0x28fe3f6882d0152 0xc741e483e7134d 0x16f42dd82950bee) (w 0x1914320868303ee 0x17ca0fbc63f0c86 0x1f4a14ac3170cca 0x23da332c143028a))) (q (q (w 0x26c24ccc0951332 0x268e07682291346 0x268c02a87d71419 0x2ebc1f386651332) (w 0x9b411e84930c86 0x77c2e887010792 0x1b6c07686410eb6 0x1a524ccc2630c8a)) (q (w 0x22c05b82a10a9a 0xe8c0268135026e 0x1a5648489c68747 0xe8c27a86e70451) (w 0x13bc22e868f012a 0x1d6c2e883c90926 0xe8c1f386948747 0x1c040ef80ed1332)))) (q (q (q (w 0xa94148875b0db6 0x147c32286830556 0x8f45c0863f0c82 0x17cc131825d0636) (w 0xa540fb86630be2 0x2454002870483ef 0xe8e22a8104852b 0x1b72331c0551345)) (q (w 0x1a2434045c58b8a 0x57c18e46e781da 0x23460f688d09333 0x189a4d1c1ed0df9) (w 0xc5401f49a78e5e 0x24ee49d88be938f 0xc72506c5a115cd 0xa7411a4a5784b6))) (q (q (w 0xcdc2dc4a8f85aa 0xc72195c32d0656 0x13a458e45b984c2 0x2aee0dc8aae9573) (w 0x47a569c1a517ed 0x2bbe0718aeb80aa 0x198e2e881df0cc5 0x26fa580c4a50e1d)) (q (w 0x12943884b038952 0x12a45804b058952 0x186c31285149603 0x2c2658d8344960f) (w 0x89c114800f0359 0x1c261e88708801f 0x196a58ec2e50d41 0x1b5c0074b219602)))))))) (q (q (q (q (q (q (w 0x18455e46d78d36 0x2cc658785829647 0x2c124c3c5c9130d 0x37c3494b338d3e) (w 0x2d5606988149693 0x17242d08b310dcd 0x16e02d86dc9663 0x2b0e2c18ac30cb9)) (q (w 0x185a5abc025078d 0x307c0f247818f02 0x293453286b296b3 0x2d7e18188588d67) (w 0x278a576c3db15d9 0xbfc5af4b699622 0xf5c25586a896bf 0x2dd6344809511ce))) (q (q (w 0x13222b4c56913a9 0xdbe2de866f06de 0xeee11c83bb0aa5 0x23b24eac5cb11d9) (w 0x2e6c4b74b798b9e 0x109c0864b7f812a 0x19cc32087529703 0x2162336c50b0cda)) (q (w 0xe9c1a24753860a 0x23a1d3c5f5154e 0x36c5a4408f8c8e 0x98c4f94b498d36) (w 0x276e27289da93e7 0x1b020e3c2e7038d 0x1b0607685d103be 0x1d4a560cac11391)))) (q (q (q (w 0x187c30247538602 0x2e1e3aa818f0a26 0x2e2602c80570d39 0xfe25d3c5af0be9) (w 0x108c1d343f982ee 0x108e0ef86d6874f 0x166e10282110b35 0x19aa36bcb010ec1)) (q (w 0x2b6411a47618526 0x1d8614b8760975b 0x8d25dac5110c11 0xa041594bbb83ea) (w 0x10b420742b38a32 0x2d6c163410d821a 0x1340d28131019a 0x77c07689b3044e))) (q (q (w 0x161a098c6ed0d56 0x89e28886c90eca 0x2bba207c4930cd1 0x1a2c076849916d6) (w 0xd41018042885b 0x198405180a7072e 0x29345c780fb0586 0x1d144c986bf0d56)) (q (w 0x34c17380ed0e9e 0x2d7c2dc8858806b 0x10e45882a50552 0xaa442c87530b71) (w 0x209207dc8b1054a 0x2492101c8230c36 0x2daa1cbc9ad1536 0xcbc5dc46bf8932))))) (q (q (q (q (w 0x26b62e885d31082 0x1e5254dc32f1761 0x209c41b8499135a 0x14643c049ad9062) (w 0x1f6419787df050a 0x1e542e885d30fb6 0x1f2c34187d10932 0x2f5448047cb8f82)) (q (w 0x61c1514b5b9552 0x2ec606181a3000a 0x6dc5dcc06d0475 0x42a5f0c1e90326) (w 0x27ea085c6970412 0x42a34bcbe1000e 0x22ca085c2f90d06 0x334074811f0d7e))) (q (q (w 0x1a5c00a80550216 0x20bc4618775089e 0x2cac09d817b1172 0xab4063805d09da) (w 0xc3a063c7c9054e 0x1a0c16b82db040e 0x5ee2e889708217 0x2302187c20b05b1)) (q (w 0x1d1c4aa828518c2 0x22ca34bc4ab09ee 0x11341fb847f1592 0x18ec30c861b1182) (w 0x1d0c3a3873312aa 0x1a5c15384f70216 0x1a0c41788110956 0x42a23fc44f1656)))) (q (q (q (w 0x11fc461410b95a2 0x31c0b2815908ff 0x1112063c8b50276 0x2c120acc31f0646) (w 0x13dc191c4fb07a6 0x210c4f286cc87a7 0x174449846979502 0x1afe0f481ed002a)) (q (w 0x1b42366c3d71269 0xcbc42246d183de 0x1a5c2ec8844960b 0x3545b645d99086) (w 0x12ac0e885c096db 0x31e15580c68b83 0x113c274872b1165 0x13ac2674be19182))) (q (q (w 0x3fc16b4be782a2 0x42a5fcc6830202 0x1a0c5fc84cf08ee 0x540bd88bc8217) (w 0x1dd43bf844f03da 0x9fc59584930276 0x31c07f810105b2 0x406156805d0d06)) (q (w 0x2f9c080813b08fd 0x406063810b018e 0x42e0b384e9099d 0x42c45a80c70202) (w 0x126439540c7818e 0x42e3fb88050203 0x9460f48251046d 0x144a23fc5cd16b5)))))) (q (q (q (q (q (w 0x11b4304857d0a76 0x1ccc4c68755087e 0x27bc3a180dd1472 0xffc3ca80af09ee) (w 0x1fdc3f2810b0932 0x1f9c3f88807100a 0x42e0548be081bb 0x26b408584991165)) (q (w 0x2a2406e80151186 0x2e6c59584e909da 0x6bc11c40dd8276 0x2a4380410b84ae) (w 0x21d447d84990e56 0x42c38180c30d9e 0x13b40be806704a2 0x9fc595813b09d2))) (q (q (w 0x9d414280dd1736 0x40446040c7818e 0x68c3ae40dd9166 0x14bc296879c835f) (w 0x12c620b84b084af 0x11c2267c0cf0e21 0x2402289c73b0866 0x124c635453b8bea)) (q (w 0x1d3c36e84f71552 0xe2c02c8bc08afb 0x11cc2188405082a 0x29941b0899308e2) (w 0x1b2435486dd12e2 0x23fa1b0c0d50936 0x10162e8847f0b5e 0x174445f85af1179)))) (q (q (q (w 0x16bc42044158b9a 0x1d562e685d11086 0x235c434849b065d 0x2ec23aec92f103e) (w 0xc4a3bfc2ad054e 0x21aa189c68305f6 0x144e4b889a10a26 0x1102595c49b16d9)) (q (w 0x25c4435872f08d6 0x124c46a446b9342 0x1a0c3ce866f0c32 0x19bc23b82d696b7) (w 0xbec18744778d06 0x2c344b8430f8d06 0x1eb2586c68312de 0xb5c4398285061e))) (q (q (w 0x28c2187c68304ae 0x1a0c1a08343099a 0x65c17d830e899b 0x24d424c8900861f) (w 0x1f8424c87d096db 0x2be657c88469763 0x21aa5e0c0e30a25 0x113c4d64be181c6)) (q (w 0x26b627684e9108e 0x7c45f3c3ab0be9 0x18da0f8c5af179e 0x1db25fdc5270a46) (w 0xe4e32d865f0726 0x1a0c16a8313035d 0x1db61c584728627 0x125c36486a914ca))))) (q (q (q (q (w 0x1840dd8978980b 0xbda4bcc02f016a 0x11c08442f78d06 0x23fc227875c808f) (w 0x302e00280088ebb 0x11a132c2651749 0x1c841ec40478616 0x105c1ad84970e16)) (q (w 0x564220844309ee 0x2554519874317f6 0x284426d86c51292 0x2aaa0acc0e3089e) (w 0x13b441b435b83c6 0x268c3bf43d989d2 0x1c2e002871e882f 0x27fa390c0050e2d))) (q (q (w 0x1dfe436891b11b6 0x303e498849911fd 0xcb619683290acd 0x105e05e82fb082d) (w 0x23424e9c9d31021 0x301438848d18d06 0x16408a81170d3e 0x157c414411780ae)) (q (w 0x45c1a5863d045a 0x28405682a3034a 0x18741d781070692 0x182413a828b089e) (w 0x22dc28883ff18d2 0x25ac3c788ad10a2 0x1e1c51986810dd6 0x22ec43c85d3140a)))) (w 0x22f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(7,6126015642295127726076617956868136),(10,95663820357678),(11,515043509127709532471063355532),(21,76170628539852350328135726),(25,1572959),(26,32245807291462555348314668855016078309596625838096),(27,5132068672892382885182229240512689),(29,2268352339660451890939053325606752926706107787283620184089),(31,10603716638),(32,9298240000218438680622),(33,87971467501654),(34,12986944727637142274073),(35,76472675437228434505547921),(36,39216972464638635146480076288618102928),(37,544755279439118145865691332752),(45,316945898985363894700081496090),(46,1253439),(59,3189376806225323373304488776745499767196491790),(61,137451504312490),(67,12765709902292852490266),(69,1053963822531436699),(71,1094503917571096746),(74,1835103),(76,16443482301),(88,999886538719502471),(94,1139543762403811501),(97,1026923531391565992),(98,1094503917571063974),(99,41875225679155360831154507806382211159),(100,1094503917638443174),(103,123615100178952994481725446),(107,132504104452159),(110,329429556536893165923771982178801376559126),(118,516155),(122,309519769796358240940650086425),(123,13020553383),(124,124806650757288),(125,139098959519830),(128,21270183518514639380424786163018235926),(130,2332702436106670082195404007612430),(131,12618090910408166268950),(133,96218610016398),(134,606663767379337187894574162060),(136,20771479618803674140429980210865373201),(139,2564847063602122283526286502929031235902095391),(140,626470506145563411690359947458),(150,107213055254623),(152,8782679547254080463615536929308719),(172,1427400155325136682216149351429959544517869584),(174,9224475551820227772596),(182,132506251255879),(185,571996610649945139864629657744),(189,2596413377755740413564239850364960),(195,13020487814),(196,13020520582),(197,133053390684339),(198,1859718),(199,14905419600110310195234),(200,13020504198),(201,13020536966),(202,4280081524846233911321),(209,107214464712872),(213,16980467937),(214,1324114368224616454),(215,1026919682631098536),(218,94904034426425421198606367),(222,1035923583082487942),(226,15975348768584749072392),(227,309520072249205630017944657937),(232,480499473612556158816159750003381940535325),(237,114852675792881974466011165),(241,309519165997612314212440637474),(242,13577366650333239574576),(243,1022423230097776812),(248,626471111014333124270316011694),(249,9224425985283003424942),(250,128655344107691),(251,1139548710609158337),(253,9335137990867651600585),(254,37783175023969511833575449),(256,12618469214426132832278),(257,1135040157474267164),(267,41875550224947326936498484848213852304),(269,2535585960821596911726325303574575),(270,1139539911294541997),(271,8043492070648785379358),(272,12618090910408098652182),(275,2596433188725857558284994743877674),(280,1080990919329964200),(292,4612203982967976484924),(293,1135040163111411824),(294,104575551798932480008347677),(296,842269349196734606),(299,139103590383803),(306,1085496718383227025),(308,76473782552665763668721837),(309,70730351783728563499925705),(311,999887088878010513),(316,4612203985717023965209),(317,1378133375302656018),(318,1378164161628233746),(323,14631469267),(326,38689463587336312253513760),(327,21269940117222110898404196886589472785),(328,106114550431790),(330,1035926881885814886),(332,34458075442046894512341019),(333,9298249016216605442267),(343,33249039131139350811099168),(344,17115838912022541379696567684838801414),(345,1139544312159985845),(347,8892389110399601385596),(348,1135012665723953243),(349,123615100291544634567647238),(350,15772401851),(351,132505111232617),(354,873794545648853134),(356,8412728729037172129949),(360,8191196638075767971982),(374,309520375071023889232731373602),(379,1004405533388808346),(382,1085491220154384544),(388,1693415588204372009),(391,9335056906830354948250),(392,999913478230827143),(393,5132036482219493700179240542421160),(400,9039899944967549214752),(401,4549831159343055283606281160939914790751698961),(405,138555244306627),(406,1126029112546640046),(407,1427404240209083502869363181046295735086366752),(408,30226318708690562383929350),(422,1468220762355195910),(423,1468229558448218118),(427,1058472370967806152),(429,4103511361872977794856707521047320038836920354),(432,95791477073813484496870147071364256648323639124680733),(434,13577744959299411337264),(435,75566534722570091492491406),(438,1135045111116079305),(439,5132068672589708528276817084522653),(444,2332717292293872877564855278870554),(446,1486237360156401674),(447,10604298270),(451,128657491853515),(452,1035949974650224842),(454,13355938164155175641165),(457,4237315833064222388369022851401518292576829506),(458,1126033512673779925),(459,131957100691567),(460,34760011924706101771681818),(464,1053944579131490446),(465,284753715308046405637148712974),(466,8744783628215627874498),(467,72846193342493847952310448),(471,12618090910408166268998),(477,8523413698176957669542),(479,999904681064087702),(489,555399311443244053174594868276047936487441),(490,1693423836421038183),(492,14966013982),(495,217903743633626957657296543758),(498,1026937277300359313),(502,1013397337400262751),(503,27506309415048039130251290),(504,1135044561360142523),(506,111225898279995991663444016),(508,1013431976714576017),(510,869289846577012881),(514,76473302829196617355837487),(515,12470404365078758055954),(516,282280555275775397087943393298),(517,6937420966373282454330931436748870),(519,1139548161054703709),(520,16242155731),(522,1139541010738438191),(523,76473229087263469778182294),(524,12483346495),(525,14020088509200773636125),(527,9298285046662287491250),(529,27587070091264514492869738485341639623586255011874),(530,94905289007702009469853725),(532,1139543212312354989),(534,20771155060631098421093527886581981201),(536,86441553689108172293513230),(541,123705863954527),(548,626466576841461225469628711106),(550,1126034063570387131),(561,14630969439),(564,1135039063264878779),(565,174242850716089027674407324003749784182806),(567,112132592644706963880214608),(571,76473265958251212253388978),(573,76171551088751611135492266),(575,1080959575530356783),(576,287236849790274271574143680582),(579,1085497268004839597),(581,35063092028924588582436946),(598,35063018169868705044045841),(600,2515266406971510302438390361505820),(605,2535581007247054731934273276076046),(606,134706416525492),(610,14630510679),(612,9335079443521531822237),(613,14899962043),(614,9335083948771970334876),(615,16617053857906804222867422093791944710),(616,106389641527148872540094481),(619,129207314809030),(620,76473081513331774044299458),(621,2596388616234354967852985130106902),(632,1053944579131293831),(633,9298248983227028275317),(638,128108541304966),(639,5829819707764255350814),(640,8892271984371414827160),(649,174242850716089027976749459371849335169050),(650,282281160255261575416230772770),(651,194621209395299),(653,10671546454),(654,16242229475),(655,16242262243),(666,12886204567),(667,75566571647587284057178284),(669,8707845101870696497242),(672,623994626325274099663716581544),(673,1085489569477017735),(674,9298244509318241714379),(676,15637995687),(679,13909421561056567590972),(684,106664373108870),(685,13087662239),(690,13282160193960348811304),(691,9224430507025579327662),(692,9335137998015349260457),(693,309517654766505787482681237533),(694,128108541313192),(695,131957033337000),(697,2089335797133173826439968242941962),(698,8855477612254001307846),(699,8301953677456122576942),(700,4650209049288385189583074884517069763633700946),(701,1089997561312190569),(702,4817305368518308029489960313727578691512811552),(703,13651113095330943262802),(708,316945898985499019732876509210),(717,1126029113016328365),(723,114852675792886373922201660),(724,2535581007851665260734022372622370),(725,1085473625619144864),(726,132505110683753),(728,12765561280205473407007),(730,6862837375892594237487),(732,869298093786661009),(736,170160293405068542437554179787337528221713),(737,1080994218401956012),(738,316945898985363888102206423078),(739,8412584591307564245134),(746,126455716896870),(748,4868169531711842558955480957829150),(749,252559716766156402435941285894),(750,2373326680062230796825448426045474),(755,37783175109541757138223164),(758,127008760782983),(767,1597526),(773,986391685037899935),(775,105564660367513),(787,103372086810108639601950742),(788,42041805158762564721035490984786788508),(789,11946606631),(790,37783101309060161110409278),(791,16980336735),(792,37783211944466062944477209),(793,37783101309053563100954672),(794,38690238431650551811465286),(817,264946673646399610962649014289),(818,1008885483583037465),(819,133603213492374),(822,626471412655433664724085383328),(832,1909596618132013118),(841,14351864145614343323654),(842,1008905284121591904),(843,1094506661450473502),(844,1008911880251637793),(845,14315123789751604543522),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,1026944424327389378),(850,123314750656774361684967490),(851,1693423836420825113),(852,316945899096188491924010156064),(853,3547451),(854,8855274911783164182555),(855,14499591230488700059682),(856,871548477895258300936769241117),(857,567632531328059914709516934639378881806362),(858,284755831186615783449415794710),(859,3547409),(860,3318037),(861,3449113),(862,3547417),(863,623978303465242275680032112702),(864,38689574254271261716135983),(868,1873567821113049150),(869,316945898985363879305039495182),(870,9298239945236414078993),(871,1089970077414260850),(872,8670811983992216232071),(873,63140926257731936747019487634086232098),(874,8633927509092037157030),(875,109110167356652005697847362),(877,837768498281513018),(878,1945625415150977086),(879,986391134678106266),(880,8412526042313250930856),(881,284755528881373902945917337626),(882,309517654397566396361548759069),(883,15643401986588910796859),(884,16309379297),(885,3481903),(886,3547439),(887,106664440488106),(888,138554706403414),(889,1801471740275482642),(891,9298240007366338158752),(892,111063963394207),(893,87971601760391),(894,133603280773290),(896,810742502202212376),(897,810742502202261534),(898,15436136550),(899,106114416099358),(900,18943791104790258640237320400450191426),(901,8412526040113757782044),(902,3318087),(903,14942313105852063088706),(904,15052993570294320398402),(905,16241442930),(906,1022605575507076218189836386391),(907,16107225200),(908,4280162596238945411122),(909,38689795687281382117802046),(911,10470080540),(912,8855464075063215849584),(913,3187027),(915,1013431976244936864),(917,21269980649851854681295169527417667606),(919,3514711),(921,3383643),(922,27808651491856696255627278),(923,623994626214575619725585899720),(924,2596457949340327102683570799861789),(925,3514715),(927,12618523288958145331287),(928,15704572010),(933,9224241334399142191261),(934,1876102),(936,15705358563),(937,1139516821281767510),(938,9335119941277587988510),(940,3383655),(941,1053941280395296874),(942,40213893496129969604454058135862829088),(943,9335079445720152416409),(944,139105000063157),(945,109714741005477705530802224),(946,3416427),(947,76171551102239317186461868),(948,2974049),(949,1067459226371465376),(950,104575551798932479941386266),(951,129207382008018),(952,1657386792527454249),(953,247603725590029680316829155334),(954,105565197271208),(957,869298093786751136),(958,3481969),(959,594245071879327059109264850984),(960,1126033512673788082),(961,252561531298705554139634548742),(962,1134993975368638494),(963,3449203),(964,97868280176775),(965,1080990915437576326),(966,26296350451642499535708185),(969,139102919434394),(970,37782990583552575351013408),(974,1139544861982556347),(975,1062978719843836074),(977,1135044561360142514),(978,128658296397871),(982,76473782552663014889709748),(983,114362766712991),(984,12886335655),(985,10884029409635961733186),(986,62642465759313500837753139731270164562),(987,2596457947526274290473322548559901),(988,75565907353110007013163164),(993,16309272795),(994,102266259095598),(997,20372110106081238417630327502524691936865289502736),(998,517286693199637728055689100903967705489437),(1012,10201645080),(1029,316950433232094832887673085981),(1033,15503720615),(1044,2170465435547780508135207559380998),(1054,1135033558256984169),(1061,837765749569536142),(1063,12483346490),(1065,132506252296390),(1066,1139543212648267957),(1068,98967590600790),(1070,14630830170),(1072,15033483360),(1073,623994626214575619725585907912),(1075,16980533470),(1077,316945898985363879305039527958),(1079,97866602373255),(1080,5801308935653081399160779732934670),(1081,1026919683100868776),(1082,1135006073687965820),(1083,1139543212648317098),(1090,1139514072368562346),(1091,1139516821147631786),(1125,119858445148206),(1128,9335110971469245931693),(1130,38689906309194081282752544),(1141,15369224287),(1180,8264925050529462878257),(1181,1080969475363307569),(1182,1612349146718330947),(1183,1612349146718330915),(1184,626473226044154078919239401626),(1185,122059348320398),(1186,1715935237286715480),(1187,131956831797359),(1188,3383583),(1189,1035951067181686880),(1190,1080987066072694873),(1191,1058467971981254798),(1192,1139544861982597307),(1193,1134992874514653275),(1194,3449209),(1195,86443915016481287933517846),(1196,113945981374128907373641776),(1197,15975290227836303171606),(1198,3088671),(1199,1035920284480430223),(1200,8892141388229699272872),(1201,34155954870293304623497241),(1202,38689906309194081014251552),(1203,1693417239149863000),(1204,2892063),(1205,1860057022230937662),(1206,105565599940671),(1207,4722888960905868673086),(1208,316945899096188491924547026976),(1209,316945899096188489724986900512),(1210,279807093454690238819551412241),(1211,4280153588489935061062),(1212,127003861852295),(1213,2892091),(1214,8855473062466563088465),(1215,3481959),(1216,316947410622438425180156444710),(1217,4280153588489666625598),(1218,226507986206824),(1219,316950433158366405036788400176),(1220,6420169582762187407393),(1221,68916963049800270660255886),(1222,3383667),(1223,6862891440531216744481),(1224,132506252443864),(1225,3547423),(1226,1058448728514674830),(1227,34155954870293301402214417),(1228,869298093987979409),(1229,111527465422395325798498342),(1230,34760011924705548257411097),(1231,8855419025868775497821),(1232,1927611016641495102),(1233,1094503914685292717),(1234,846818089928457641362693734415),(1235,129666223386726824151810070),(1236,4169428084752600211473),(1237,599230684468346141529497649184),(1238,5111719380066947514303001173164062),(1239,58337644503434217903071290),(1240,10551947470165694996494),(1241,91277847263391892245962766),(1242,13020586118),(1243,34458075442046894512341010),(1244,711654509138894875),(1245,1711436585125765173),(1246,8264979100320718872634),(1247,259998541189180248672323338274),(1248,38689795687284131567960112),(1249,4612194984016065790000),(1250,91579599102934788543299598),(1251,10603716655),(1252,1013416029701980302),(1253,88521223381088),(1254,995401079087431770),(1255,1139543212648366288),(1256,127558852821167),(1257,864795040625934364),(1258,126451421405270),(1259,999887088878043151),(1260,115154907121677145612091424),(1261,132506252411040),(1262,999895335282401434),(1263,1097814),(1264,16912531580),(1265,1135011022429847708),(1266,1094503917570736158),(1267,3514721),(1268,596756016009306069164849627289),(1269,1135026963334570077),(1270,14631026783),(1271,316941969902793790644325449754),(1272,3416379),(1273,1085496716772778157),(1274,707150362641645626),(1275,316950433268988321034756644893),(1276,138553095848031),(1277,1572998),(1278,1135040156668960784),(1279,2028448957264014187371642338213922),(1280,8412728729038447321282),(1281,9335079445721628819616),(1282,1891582219622531134),(1283,4280081524847911886880),(1284,9335079445720152146073),(1285,9335079445721964413122),(1286,109412398870107956040917039),(1287,9335178522163108225184),(1288,10551947470165694996502),(1289,127005405601962),(1290,626473226154857061359633563802),(1291,37783175050993860524376089),(1292,75564985015906321200054426),(1293,684626314707345437),(1294,1035925782508257414),(1295,6862891406993494630427),(1296,106115020226720),(1297,123709286916288),(1298,138549069316191),(1299,2028448957264014187361744988487686),(1300,15369715807),(1301,954875284611940486),(1302,1126021967399051459),(1303,76170628670473784838586524),(1304,139105000005852),(1305,3449175),(1306,2292184664666116030829683582632016),(1307,1135030266030686301),(1308,3383639),(1309,3088727),(1310,38689906295679983530065942),(1311,837756402310529047),(1312,1013431972687224921),(1313,14020088509200706535453),(1314,869298093920985248),(1315,1139516820342284448),(1316,127005539819670),(1317,2892119),(1318,3416445),(1319,3514655),(1320,9298028306845622304814),(1321,14315123807345938333762),(1322,139105000005820),(1323,869298093920878737),(1324,842260551895662682),(1325,279807698323468965194892517393),(1326,96217939001494),(1327,1139544861244612796),(1328,16980361435),(1329,2048225),(1330,3416411),(1331,9261310487122358526118),(1332,96768768532615),(1333,138549069357086),(1334,123155906568222),(1335,15033958529),(1336,1062978720112394410),(1337,1085473625686253728),(1338,1139543209829310624),(1339,95668115595310),(1340,67103057725954976705020038),(1341,752188006639427614),(1342,9224425981983864504474),(1343,102266259619903),(1344,1080992564033478686),(1345,127558852591791),(1346,38689205287875585987829785),(1347,1130509072136331347),(1348,105564794503231),(1349,15503745190),(1350,1085491216999882918),(1351,9224218816400871252138),(1352,8929278060856559296542),(1353,8634085096041432768608),(1354,8265123215508995563547),(1355,76473450479740094625972418),(1356,8892393619499202773160),(1357,1440718677569341988038833467921977875469973059338487726110),(1358,8892199935024855097486),(1359,8486340030308973068315),(1360,1013431976445870161),(1361,16107962497),(1362,1126006022265544874),(1363,132505715417264),(1364,131957100232815),(1365,111225898279992691584794671),(1366,1053965469784858720),(1367,130303873360038),(1368,1126029113016426669),(1369,111225898279995991999176752),(1370,3383659),(1371,37783175123059703584325706),(1372,129207314808974),(1373,130307631472813),(1374,1040453573673074823),(1375,2596433184796258281169247512297501),(1376,1013416029701980246),(1377,2596457949340142698302025318760490),(1378,76171219020334487710736585),(1379,76473782561672416254984396),(1380,12765709898993713274909),(1381,1135037413930401964),(1382,9298244509318241452204),(1383,37783101309059611421769808),(1384,137451504312474),(1385,1080990919329906727),(1386,1013431975707672728),(1387,596756016009306079611686912194),(1388,8892393618396201476263),(1389,1693423836353724501),(1390,837748149664858128),(1391,15772426427),(1392,16108036313),(1393,3416435),(1394,3088755),(1395,13355929156955920621615),(1396,1013431976714641568),(1397,708130114515606412944642097169),(1398,1035951624051859650),(1399,5801001906877113450976767297970193),(1400,1666400589322010674),(1401,132506252296327),(1402,4612203992863983992894),(1403,1085492868750647490),(1404,9298140884736309698590),(1405,1058467972921213070),(1406,194072393089112),(1407,34155954870292205648740369),(1408,122408351372412926619615298),(1409,20771317342192661914903227531021090850),(1410,181100332627908827222585553665100974324986697983721502),(1411,309520374665155002056405483554),(1412,4929190102657770195420293478498458),(1413,1139548159443697781),(1414,42041358809543723259338687076972871712),(1415,3481963),(1416,103915594293390),(1417,96218677321870),(1418,1139548160517439605),(1419,75566829843454224515113162),(1420,16617053857904990317674203731435069449),(1421,8966135555399117086874),(1422,1012672734756927588787456114722),(1423,1085497268072218825),(1424,67299874919211186969567708760530026562),(1425,1040453573673099399),(1426,1126021967331745946),(1427,16913268865),(1428,206724628742232),(1429,21269615559050441873445958086664888342),(1430,1013416029702013078),(1431,68917073752786560553074848),(1432,37783101309056862575353898),(1433,20771215915288153484462596383238602758),(1434,206723823435864),(1435,9335178535359059861691),(1436,14020088508102268911676),(1437,12886204559),(1438,119859250454586),(1439,999913479774462087),(1440,2048095),(1441,9224435007326000742524),(1442,837753099548024890),(1443,67103463612887336456732814),(1444,16616688732437931716369072554770653190),(1445,3449191),(1446,87421376192536),(1447,8043428987816261165072),(1448,86441553675596823252877329),(1449,8892393619499203035336),(1450,702608824829468699),(1451,999910179158999175),(1452,7464483874264993413785311918252080),(1453,42041622567542510209263237661188620320),(1454,68010268698597898235125790),(1455,869298643206905942),(1456,13490512064),(1457,8634076145474074149062),(1458,1139516821147566234),(1459,9298244509318241714380),(1460,9298010295745513750670),(1461,86745150360733360006561824),(1462,9298239996914467348573),(1463,86441406115155582617075737),(1464,94905288805022432911138842),(1465,83571877027927),(1466,4543569270384008595186054317973521),(1467,26297162121886493921386510),(1468,126451287154774),(1469,37782990583552574948458558),(1470,84628054184646193696653329),(1471,8264825962541769146430),(1472,66498926925102680015872140),(1473,13356005721448725102666),(1474,4722861936009569566782),(1475,67133518563449852033142546417290903586),(1476,122406174417886809864421391),(1477,8412728726838417309849),(1478,2596420805395976121342289617616925),(1479,86441664356061815668711446),(1480,16309272763),(1481,5756068777307792465944),(1482,891808944158212231),(1483,67103057725954977309114512),(1484,123155503587415),(1485,15033630809),(1486,1126034063570518203),(1487,132506722246832),(1488,16309379294),(1489,105559626555417),(1490,1085496718383251629),(1491,1139543212648169648),(1492,7121294485151041167390),(1493,132506655146153),(1494,8892393618396201476266),(1495,8892199937224012447774),(1496,9298140877039728304144),(1497,228707009462360),(1498,13651108587333000773682),(1499,8596759259580402958398),(1500,96218677297287),(1501,8633913992795529773222),(1502,316950433269060387975448985662),(1503,316945898985363894149721702426),(1504,174242850716089027976749459371851147116575),(1505,869291496716894365),(1506,86441553801714655652192281),(1507,111228886720091576758796392),(1508,122059750981767),(1509,1013431976714764369),(1510,1562819446824484926),(1511,1094504467595583690),(1512,1058452027854921882),(1513,16980361403),(1514,1925339),(1515,2596420804489170945546542561706015),(1516,1711436585595797564),(1517,14020088509202183315548),(1518,13208377724013984366662),(1519,1080994218401956011),(1520,2596420804489170945546541353656342),(1521,810742502202335366),(1522,138004951490731),(1523,1085497267535306928),(1524,933445479859527314681725452317),(1525,127008760971399),(1526,810743601982406702),(1527,8744810635517526139046),(1528,16175112368),(1529,8412584589108406747304),(1530,1026926829725147308),(1531,1080990919329906854),(1532,8228243255208392794269),(1533,206716776783960),(1534,56829567971917942927128676333732978710),(1535,106114684551229),(1536,296752478804433041568879610551312314515485),(1537,1013431972687224913),(1539,309519770017750726360650981393),(1540,16309248159),(1541,8412526040113757683728),(1542,15772401883),(1543,9298212975316300472413),(1548,8191075032088662122631),(1552,86441406115155032525709329),(1554,12064467880474358923270),(1555,1135002771461660718),(1560,9335178534260622196953),(1562,231462835060824),(1565,1085473625686147217),(1568,132506990485703),(1577,596756016009306079611418329248),(1578,127558852821063),(1579,2596420804489023371579108203110414),(1585,133053390569622),(1586,1089998115900219527),(1588,316947713149072761414828572734),(1589,1139539913106366621),(1590,7084346957107501006992),(1596,66497856851808571939332244),(1598,9335178535360469106861),(1603,16980467934),(1609,9335178535360066453677),(1613,556749474090266561228193417926154849067022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1444981df17ad 0x23043c0834b84ea 0x22cc544882f022e 0x1d4427484ed1162) (w 0x174c45a8683117a 0x22fa08bc8791176 0x13b4544426584ca 0x11d41ba856697af)) (q (w 0xffc34182b501c6 0x1dd420b88c2980b 0x41c05082ad15ea 0x301444982a7089e) (w 0x28143648a3314ca 0x174c45c88c10a3a 0x13a44598bd710f2 0x22ec45884ed105e))) (q (q (w 0x11041588442882f 0x1c442ae863c8563 0x2b44b8869f092a 0x16402b82b1022a) (w 0x28cc4b5878f089e 0x1db208ac5d3140a 0x125c4b884f50226 0x1b243a18a65022a)) (q (w 0x22dc22785d312d6 0x2f5c43c88ad10a2 0x44e45d88b11166 0x1dd42aa855704c9) (w 0x1a6415682a70c7a 0x25ac3c7882f1362 0x113c2e989a1149e 0x83454c4115916a)))) (q (q (q (w 0x155c4d188bf042a 0xa9c156863d0eea 0x1e3c22781151126 0x21e42e988b912d6) (w 0x44c45d88b11166 0x13a4276882f082e 0x44e45a811717ae 0x6d208ac1411021)) (q (w 0x29bc089411783be 0x6d624d88108227 0x18442aa829d0a99 0x25bc3c786190c7a) (w 0x17ca132c68312d6 0x31541d742b1842a 0x11d220bc8c10a3e 0x1e0a070c0e106f6))) (q (q (w 0x2bc05680e106ba 0x184c1fb8441087e 0x18642aa84170696 0x28cc532896f0c7a) (w 0x25ac50286c90f1e 0x22cc544882f089e 0x174427484ed1162 0x22b44288683117a)) (q (w 0x44c2988879116a 0x103c238441794de 0x1b244b78a650c32 0x2f9c558440f8d06) (w 0x22fc134820d087f 0x224c071840f0b9a 0xa9c3ba80bd0b6e 0x20bc43c8683055a))))) (q (q (q (q (w 0x22c41ff844f09da 0x103e27488b31182 0xcbc34c897913f5 0x230420788c30932) (w 0x29bc29888ad10a2 0x13b427488b30ae2 0x105c02e88b1089e 0x992207c8b50226)) (q (w 0x23440f888bf0b9a 0x21e415982ad0eea 0x99628c88b1089e 0x2fdc1da85b3179d) (w 0x1e8c3ba829d0aa6 0x146413282ad054e 0x29bc20b805d081e 0x44e34188b50226))) (q (q (w 0x9a2132c205035d 0xbc40d742b3860a 0xed634182d705b6 0x25ba207c8730f01) (w 0xc0407c4417889e 0xc4c23b4495860a 0x13fc421431384ae 0x13ac341840e88ef)) (q (w 0x229c0ef892c881f 0x22ac4d88846892f 0x103e07c840e89ff 0x229a308c2470fc1) (w 0x35c02045b58b6a 0x1db60a08b8e8c27 0x105a3c1cb551131 0x1a0c3818211162a)))) (q (q (q (w 0x98c2d9843e91a3 0x173438b443f8d06 0x2ac60a38aee9347 0x13b41ec849b1011) (w 0x1d763ae88ee962b 0x144e5e08a1f0a25 0x13b441a89c71359 0x10b60a3842c935b)) (q (w 0x44a309c6130029 0x5143f741138556 0x1fdc5f087ec943f 0x20d45cd8a9a96ab) (w 0x2c541ec883f1082 0x17442e988271062 0x1144054846a9537 0x15a25ebc8b108d7))) (q (q (w 0x31ac42a8775039a 0x13241f18b1e8ad3 0x22ec45e88bf0ad2 0x174c2e885cd082a) (w 0x1144595881117ae 0x22e44578a1f0152 0x22cc41787ef1162 0x271c27782190226)) (q (w 0x1442e43e389d2 0xc1c4e38b0c882b 0x13bc10c81131736 0x15a61eb89728993) (w 0x5143dd82610e01 0x234441a4855828e 0xc740e682a510aa 0x44c18384c90276)))))) (q (q (q (q (q (w 0x13264e384ef0432 0x205c44d80d310d5 0x144a468cb5508d6 0x2a43f187f70936) (w 0x2e3447248d191a2 0x13bc5cd88d1102a 0x2d5417a8b0c96ab 0x86408984ef1736)) (q (w 0x13bc27484c9138e 0x2c542288970961b 0x44c58688350fca 0x13bc26489c70432) (w 0x5140a087e2961b 0x1f940a588088283 0x13245868b158282 0x132627782190226))) (q (q (w 0x1d6c00288770e2d 0xc041548495035e 0x13342e685d1060a 0x2a4595449589de) (w 0x11fc40188f11042 0x173427782190226 0x8740f88268961b 0x207440f870b16ab)) (q (w 0x7c40ae4b8d8d06 0x23f447f866b16b6 0x13a43418b2b080a 0x2e6c58685d10ba6) (w 0x7c627782190226 0x1c043ff8b551001 0x2d5447744058d06 0x1014054885911da)))) (q (q (q (w 0xa941548b8d03e2 0x1a0c5cd8495161a 0x13342e885d3138e 0x44c2648a9b09d2) (w 0x44c58a84ef0432 0x1c820f8c4ef0432 0x256c4534405923a 0x2a4202821d0afa)) (q (w 0x44c554847f1006 0x8762e684ef0432 0x3e42d78b5b0a6d 0x236223fc6830eb6) (w 0x16f41b78b5b065a 0x1a0c23f819f04c6 0x13bc0898b9b060e 0xcb410e88f0865b))) (q (q (w 0x44c5cd82a50552 0x17444e384ef0432 0x8760f884c90b9a 0x19bc4f284931609) (w 0x1d54413883f1082 0x87441b88351062 0x86408986831736 0x17442e984e909de)) (q (w 0x8760f883070992 0xaa442a8baf1085 0x87409d831d054a 0x13242e681f1060e) (w 0x13bc10c811307c6 0x8760b585b883e3 0x8ac2b1817f0bb5 0x1052196c2470bd6))))) (q (q (q (q (w 0x1adc03b43e391f6 0x18a433740779326 0x11fe1308998882b 0x95c06181af110d) (w 0x13263eb8c0a892b 0x286c3f1814f0f79 0x1c040a5870a8a6f 0x176e182847e8afb)) (q (w 0x2f3a0f8c4ed03e1 0x1efa047c08f0416 0x1f3a314c703043a 0x23d235bc9ad15de) (w 0x25243a184f70932 0x216410e88990d6e 0x1c0410e87ba8d6f 0x1c860718aef16de))) (q (q (w 0x303c49a89f310e9 0x17442e683c90932 0x1d0c4d084fb09ee 0x1d562338949149e) (w 0x23ee09080550f8d 0x1c8436d8a3f043a 0x44c35b89ad0eaa 0x201a35bc4ef0432)) (q (w 0x2e6c35b472188ba 0xa9427782190226 0x205457780348d6f 0x1fd447a8857118a) (w 0x86408989ad1132 0x264c23384ef146e 0x13bc51b84f70e9e 0x44c5cd495b88ce)))) (q (q (q (w 0x201a4f9c4ef0432 0x2dbc11287e316e2 0x203a50dc9b91362 0x144c50d87ed178a) (w 0x1d3c4c986ab135a 0x28dc4f984f712b6 0x86408984670d6e 0x8743e846b789de)) (q (w 0x189435049f387c6 0x1d0c31d8b7d07a6 0x1b144a489550d76 0x2a40fc80550242) (w 0x23e41f189f311ca 0x241442d87f71192 0x86408984e9135a 0xf4e35b82a509de))) (q (q (w 0x2392350c4ef1735 0x2a43b64a9b89d2 0x13a43fb889b102e 0x2a6c3a7899307b2) (w 0x1db627782190226 0x13dc54dc4e9146d 0x1adc35083d30eda 0xf4e27782190226)) (q (w 0x52c0a786291011 0x4ec18e88550fca 0x86408982a507a6 0x2dbc3dd43d389de) (w 0x482314c0e315de 0x28fc47d46b780aa 0x12ac41046298c52 0x13445b648fb926a))))))) (q (q (q (q (q (q (w 0x2c1627b84e91762 0x10121e9c2a907a5 0x17da5aac26104da 0x2c143628263186a) (w 0x2a410e80550242 0x1fdc1f189f311ca 0x13dc51b84fb0792 0x13bc10c81131736)) (q (w 0xb643aa895693e7 0x21d4054846b0d7e 0x27cc24c880711ea 0x13a44d68b9b09ee) (w 0x8640898683054a 0x1ada35fc3d309de 0x1543dd46b78152 0x20d24f9c11f16de))) (q (q (w 0x240a575c7cf15d6 0x13cc3534b0595ea 0x1c0407c885907e2 0x2a44004b5b8d06) (w 0x2f444d085d111de 0x2dc608f8121019a 0x2e6c3f087cb0f9d 0x17443ae47cb89de)) (q (w 0x26845c6c5d30ebb 0x1a0c16b8bd1050a 0x1543e5821d01de 0x13a44d68b5b16e2) (w 0x279c4c98955054a 0x44c35f874f0e8e 0xaa41e984ef0432 0x53c13087be81df)))) (q (q (q (w 0xaa442a87e50e06 0x3bc09d831d054a 0x3be27782190226 0x13da10ec5010be9) (w 0xf8c1818a370eda 0x1d5450843d389de 0x1c0436d80a90d7f 0x13bc5cd830316be)) (q (w 0x286c21f88a48edb 0x1d542e88b0d0d56 0x278c27b85130e9e 0xf4c3b6895312b6) (w 0x44c27489ad1736 0x9e21e9c4ef0432 0x3e41f886cf1536 0xbcc17888750e02))) (q (q (w 0x44c34182a507a6 0x3bc16e84ef0432 0xc0c0a2870084f3 0x9e458a82ff1752) (w 0x3bc27782190226 0x23d45e2882481df 0x53c3f24279900e 0x5143dd43d3828e)) (q (w 0x3ba21fc3d30f7e 0x2bd436740ef8552 0x200c0a588208a27 0x1c040a5881a8eab) (w 0x13b4077457d8afa 0x5540728a1881df 0x744481476d8d06 0x205c482885b1202))))) (q (q (q (q (w 0x1bc432f47cb9192 0x13b44e3465f91ea 0x2dac5b740ef81de 0x22cc45880e30932) (w 0x25b43f788c309d2 0x3bc4178a1f1126 0x13bc10c811303e2 0x7c407787ef1746)) (q (w 0x13b427782190226 0x204407482f6902f 0x215624c84ab1166 0x20444c9895705ed) (w 0x2a427b8b2b0e9e 0x13a445988b108a2 0x271c3f788c310aa 0x7c4077882f143e))) (q (q (w 0xbde27782190226 0xb6406382090211 0xbe407488b105ae 0x126425588b31022) (w 0x230c34184ef0926 0xb5c0668b6e818f 0x2044142899305f2 0x13dc59580dd0e9e)) (q (w 0x22c445984510152 0xbdc3ba80c709d2 0x1a0c4e3882f143e 0x86408987ef1186) (w 0x205c0f880ef09de 0x424215809e818f 0x13b4063409f8206 0x22fc28c8baa818f)))) (q (q (q (w 0x174c2e688bd1176 0x37424c846b02f6 0x114405484e91166 0x271c06387ef1186) (w 0x7c4077882f143e 0x22c427782190226 0x31e27681f101de 0x15c02c80db1665)) (q (w 0xbfc367405787a2 0x28cc5fe40598606 0x269206eca0510d6 0x3be50286cb1466) (w 0x1541ef834702e5 0x40e4e382190fb6 0x17445ea851f0f4a 0x5ce1c285668213))) (q (q (w 0x17440f8cc0d1081 0xbde05480ee8413 0x1f6a17ccbd51551 0x1744554842b87d6) (w 0xfdc3b789a1078a 0x11041a3804d00aa 0x8640548a850242 0x28e43a7899313ce)) (q (w 0x2f0a28cc4fb0e86 0x159e40f875b02d6 0x1744084826d17aa 0x4264e387c305ee) (w 0x42410c82f905ed 0x12ac24985190792 0x2bd2084c9c7054a 0x271c3e188450412)))))) (q (q (q (q (q (w 0xff438141098212 0xf4c0a287bf054a 0x2ec084813b162a 0x2bec21583c48213) (w 0x2bec55489708413 0x5ec22183470412 0x13dc3a18a390432 0x2a4090804d00aa)) (q (w 0x13dc3a78993138e 0x5ec0f842098212 0x7c608489c70412 0x25545de85df0c6d) (w 0x1dc458e4209940a 0x135c42085a11672 0x294c391840b068e 0x1e1431186250e22))) (q (q (w 0xf241e583d10412 0x2934519874309ea 0x1b24502896b0efa 0x30ec42185d90dce) (w 0x20c4413883b105a 0xf4c0a28ba90f7e 0x4240f8813b162a 0x42623380bb138e)) (q (w 0x7c62e88c0d1261 0x3be4b983c901dd 0x211c0a280a903e2 0xf8a084c9c70212) (w 0x1592104c30305fe 0x2df427d83630dae 0x255435d87430c6e 0x15409086c51292)))) (q (q (q (w 0x5ac61d42f7828a 0x240c30d82f71762 0x174c2e888ff1742 0x5144e385d701de) (w 0x23242778a370152 0x25ca17bc49911f2 0x173443586cb00ae 0x23e410482f71202)) (q (w 0x28dc44d885b1192 0x2a44e384ef0932 0x44202bc109028a 0x2ec46078901048e) (w 0x2412088c6550932 0xbde235897100ae 0x236c4368057065d 0x102e49a89331202))) (q (q (w 0x23fc452842d02b1 0x10ae2e885cd1262 0x4240a289c705ed 0x10aa17bc0c708a2) (w 0x31c08482f71742 0x2a42288145138e 0x1f42215c0c710ce 0xd1c1e283eb0c52)) (q (w 0x484221804d00aa 0x1d3c3a189931472 0x1540824519938e 0x10ac0a2840a8acb) (w 0x174c06384510212 0xbde17b85cd0ba2 0x15c45586bf1209 0xbdc28c84f7054a))))) (q (q (q (q (w 0x2ec4e380c70212 0x15e0548451028a 0x1a12159c19d0565 0x102e32182f7818e) (w 0x2294081807302b1 0x321c28f87a511fe 0x3bc27d85d10792 0x2ec06385d70a32)) (q (w 0x102c0548451028a 0x12c42204073938e 0x3cc519839107a2 0x25cc46488f91202) (w 0x11ac4688971140a 0x102c0398c871552 0x86421580570caa 0x51405d89c7018e))) (q (q (w 0x199a02bc0a908a2 0xf240dd8abd0036 0xb5c06684db031a 0x107c3a880f905e2) (w 0x5144e382bd03e6 0xa1432580a908a2 0x1ce10c80c700ae 0x56602b865105ed)) (q (w 0x234c4948499065d 0xcbe47e892b10ca 0x23fc4978c0f0e55 0x31c07785d1057a) (w 0x240408089328817 0x5642054101926a 0x11440a289c700e6 0x6ba039c0570152)))) (q (q (q (w 0xacc0618885054a 0x56617a82570c8a 0x31c02b8bd300e5 0x91c25d40578552) (w 0x10a039c05507ae 0x31c3e1404382d6 0x10ae27f89048817 0x12c615288730ecd)) (q (w 0x13dc5d881110d99 0x5ac1fe411189f6 0x1f3c01a881507fb 0x2e6c24c842d09ee) (w 0x215c462889910b2 0x2ec27788e511ea 0x102c02b8035828a 0x38c3e3440b854a))) (q (q (w 0x48408e80550fa2 0x102e154840a823b 0x102a25dc2a50ecd 0x21d2205c0c71722) (w 0x15436544ff8a26 0x171228cc7cf0a27 0x226447781df0ba2 0x1a1432680348bb3)) (q (w 0xd61528057018e 0x2e6c47985d115e9 0x13bc01a88f511de 0x2ec02b840b138e) (w 0x2e6c57a88f2806b 0x1bc44c1462991ea 0x2e6c32ac8f111da 0x24d457a89328d7f)))))))) (q (q (q (q (q (q (q (w 0x80c255883c8d9b 0x28144aa896f0c7a 0x22ac0ef89308407 0x13dc10186cc8daf) (w 0xd615480348407 0x102c02b89c70c51 0x23ba205c4ef0176 0x31c15e840b0ba2)) (q (w 0x259a01ac03500ae 0x102e4be87dd13fa 0x2e12314c0c710cd 0x7dc2aa88ef0ba2) (w 0x31c64389c70d0a 0x562391c057006a 0x2e6c39141598552 0x324a391c0bb09de))) (q (q (w 0x26a43e34767860a 0x215645188a7102f 0x2e1242dc6290069 0x23c42ec89730bc6) (w 0x271c1548bf7034a 0x216c28f8057028a 0x31c01a8c871552 0x13bc5cd82190e46)) (q (w 0x5743b345d98176 0x178e32083050b6e 0x20540d484a70661 0x177c021853f0a7a) (w 0xf5c1e58ae70f9e 0x14441e887651696 0x1b24502897312e2 0x23b4478889911de)))) (q (q (q (w 0x8644a388e911e6 0x10e0a280c7190e 0x10a0d4c9bd1135 0x13bc42d85d91736) (w 0xd402b80bb138e 0x31c5e940438e46 0xd601a804300af 0x10e61d82a91751)) (q (w 0x210441b85d10f29 0x211c4e38ba10f86 0xcc6063803508ba 0x11745ea8af911a9) (w 0x194c08488348797 0x211415487850796 0x1a1401a845d0662 0x10c3df4109818e))) (q (q (w 0x42409d8b1507a6 0x2c1a021c0350176 0x1dc459c865b05ca 0x2ad43be8a4d141a) (w 0x13dc3a187490e8a 0x1c2459841098b42 0x42425484a5055e 0x17ec4f2884103be)) (q (w 0x20ec4138831138e 0x14c442185cd108e 0x117457a88468213 0x42438d883e855f) (w 0x11744e382af108a 0x1c1a084c8430b9a 0x2c541e987bf07fa 0x20b405d80430212))))) (q (q (q (q (w 0x4263148043806a 0x2c541e983fd0f7d 0x16f42b18842855f 0xe443878673031e) (w 0x13ec4b883630926 0x279c41d88271062 0xc1415781f91342 0x25bc38186190c3e)) (q (w 0xa941548adb170a 0x424422896b0f1e 0x31c64388410ba2 0x117402180bb138e) (w 0x2e444224043806a 0xaf442085d115ea 0x10c0638847138e 0x10c5e9803508ba))) (q (q (w 0x8441384035818e 0x17142878ad28087 0x2baa084c1df1662 0x207a157c9c70f06) (w 0x229449787db180e 0x17a2172c5d103e2 0x9dc5c3433186b6 0x1d0c1c984f884ef)) (q (w 0x2bbc3618949149a 0xcb21adc499028e 0x173419840138026 0x200403987ba865b) (w 0x1ce3f688071006 0x155c1eb82471555 0xd8e01281bc8663 0x169a1c8c7c30fed)))) (q (q (q (w 0x24ac49489250c36 0x24c2044393924e 0x45c043847106ee 0x116c36189f114ca) (w 0x38c5778bc108ae 0xe442e88499085a 0x200418e87bb0276 0x31c5d0826307fa)) (q (w 0x201c3f287fb138e 0xa9438083030fda 0x17ec01a82ab0552 0x2e841fe80728723) (w 0x1c043f289c7018e 0xaac1c882a9054a 0x186c5bf4073806a 0x115c22d835a8723))) (q (q (w 0x200432687f7085a 0x13bc34283910ba2 0x1fc43fd89c7018e 0x175c01a861b0fca) (w 0x1c043f683fd0f76 0x1cc40282a9054a 0xd6e01a82ab100e 0x8ac06f80db0025)) (q (w 0x91c1eb86cb023e 0x2684527814700aa 0x9dc2d440138b9a 0x186c2f3865d1602) (w 0x1b24571896b0f42 0x63c2d48b2081b7 0x26ec2d080da81bf 0x155c2b180df05c2)))))) (q (q (q (q (q (w 0x116c3c787a10c72 0x173457a896b08ae 0x201430d835b1006 0x1f9c3fd89c700e6) (w 0xa9438081f90fe2 0xaac3f688070552 0x77c02d4073806a 0x2f6206dc2e70ba2)) (q (w 0x17d440283c913b2 0x37e13185b31742 0x17340a3cb9b12e1 0x36c40080df1006) (w 0x1f8c25582e701a6 0x1fb440380730282 0xaac15487010fca 0x271c06384ef054a))) (q (q (w 0x2ac43fb4073806a 0xacc1fe86430f76 0x293c15282a90e02 0x321c40085d11342) (w 0x31c3f287ed10ce 0x36e0398035138e 0x1ddc37683310025 0x1eec2e6896b0dba)) (q (w 0xa94154870107fa 0x1f943f680db1006 0xd44e382ab0fe2 0x17441b087f68027) (w 0x321c15988010c86 0xaa43808867100a 0x1cc4e380c7054a 0x5043f887e70ff6)))) (q (q (q (w 0xd400987e30fca 0x1cc0638c8681b7 0x9de321817281bf 0x47c13e8b890de9) (w 0x16c527808d05be 0x77c43589a1177e 0x271c2fd80df1002 0x34c0a087f10fce)) (q (w 0x1fb43f280130fc6 0xd406d88030b9a 0xd8453087f6811b 0x200c2e6808d100a) (w 0x1f940a087e301b6 0x31c3fd87e70fe2 0x4c0398035138e 0x1ce123828e8027))) (q (q (w 0x2012009c2ab0025 0x271c2778b910722 0x4c15e88010ba2 0xd601a8807018e) (w 0x192c1f88ba10ea1 0x6cc0e7854c811b 0x37e4e2822881b7 0x23ea0a0c81b0e15)) (q (w 0x25c44b9840b07ae 0x23d20d9c96b0f1e 0x1f3c478881516ea 0x9f627781b3089e) (w 0x2201ac2ab0069 0xcc61e483d71792 0x4c0638bd30069 0xd615587e48027))))) (q (q (q (q (w 0x51e2778a37028d 0x20821adc5a114b5 0x26da1b0c7bd07ae 0x19240a343cb8512) (w 0x31c5d08aa90d0a 0x15a449a43d18432 0x91c1ad43d38fc2 0x1fb43e388a5114e)) (q (w 0x1cc49a435b9156 0x12ac1b040738fc2 0x1ca1f8c97112e6 0x8644a38935107a) (w 0x10261f883d280e7 0x208412581c70fb9 0x10242e68935114e 0x10b60788134838f))) (q (q (w 0x260a22bc0b71831 0x12640bd445b8c36 0x191c324874110ba 0x27840c6829f0f46) (w 0x5ec5d08740831b 0x4cc073885d0932 0x11740a780ed031a 0x1fa4004884f13c2)) (q (w 0x4c06381550556 0x1a1430685ec831b 0x129e42a87ec894b 0x634254c0b70df5) (w 0xd6a0c6c01302aa 0xf421adc2191552 0x31c5d0835b01da 0xd6e155818d0a6e)))) (q (q (q (w 0x229449886e5103d 0x174420c814687a3 0x17cc1e4859f07a2 0x255431e85550bee) (w 0x14dc5cd84f70e8e 0x1a1432484ef146e 0x2e8418d818d0556 0x3c20a3c35b018e)) (q (w 0x1ac34281390c92 0x20844b1881c87a3 0x2dc1e844198fc6 0x63400980c7028e) (w 0x98c158831c828f 0x1d6c076817a8563 0x18f42aa82b10db6 0x2e6c27b874712aa))) (q (q (w 0x1a1432484ef146e 0xaa415280c71742 0x51c155818d0a6e 0x3b45db414786b6) (w 0x159c36d8acd0ba2 0x5ee13680f307fa 0x17d41e48afd09e9 0x28dc15882150aaa)) (q (w 0x13bc5cd817b13c6 0x1a14324826d1876 0xaac15280c71742 0x4c0a3815f0552) (w 0xcac0c984b082f7 0x115c324874d0552 0xdc4018418d82be 0x1e2a018c083010a))))))) (q (q (q (q (q (q (w 0x115c13780838542 0x31c009814702be 0x2e12042c2a902f6 0x1c5c2ab826f81da) (w 0x251c195c705109e 0x115c0428b9b02f6 0x13bc10c814702be 0x2161558013018e)) (q (w 0x213c4f080ed15e9 0xafc31e41478e26 0x25cc3c7817b8792 0x186c31842bf92d6) (w 0x1fb445588a9101e 0x1934172435b81da 0x15545d284f285cb 0x1d1c4aa863d0c76))) (q (q (w 0xb9451b865309ee 0x31c2778b9b057e 0xd6c18d82a9054a 0x21409d801302aa) (w 0xdc606386850556 0xdc42778b9b038d 0x4ec009815506b6 0x1d020e3c2ab010a)) (q (w 0x319432681470ba2 0xf461818a7286e3 0xd1c255c1870aa5 0xdc442c83e30c6a) (w 0x1b3c0d18c651736 0xa941e880f910ea 0xdc634282a90556 0x12c627f8263057d)))) (q (q (q (w 0x18ec2aa82b109e5 0x13dc3a389550c7a 0x2e6c25882e5146e 0xaa415280c709de) (w 0x21429b835b038e 0x1a141b882e58556 0x4c0e3808509de 0x268c0a344b1818e)) (q (w 0x31945cd84b10ad3 0x214155801309de 0x25bc2e982948963 0x1b6c27980ed08ba) (w 0xaac15283d10e02 0x21425881c70552 0x31c17286848963 0x12a42b442e58962))) (q (q (w 0x13bc0e38b9b05ca 0x71e04282ab0026 0xb961508a8b0325 0xd6e076898f06b5) (w 0x12c610980650061 0xaac277837113c6 0x31c22b80850552 0x9b4009815f1876)) (q (w 0x174c38245a7838e 0x169c5cd8457028e 0x57c04282ab09de 0x51e0638013038e) (w 0x57c22b8b9b0ad1 0x31c00981c7028e 0x216155808509de 0x1c4c28d872b10b9))))) (q (q (q (q (w 0x315422141478142 0x281c31e86f10aaa 0x1d1c4aa87431472 0x8841f141c789ee) (w 0x1c0427981948a37 0x1fa450b89e0832b 0xb3c09c45a78e26 0x169c0dd85ed0546)) (q (w 0x1d744b581c70142 0x4ec5cd84f70e86 0xaf428f853102b6 0x1a143288a371722) (w 0x5542778085018e 0xe7404541c78026 0x44e26a81128117 0x11321b6c63f06d9))) (q (q (w 0x86449d439d8c96 0x16a60598b4c889b 0xb02133c26716a9 0x3b416142c181da) (w 0xb1e07682c68587 0x26ca2ebc33d1589 0x13a457d45d981da 0x1b963258b9c8bd3)) (q (w 0x3821fcc4e507f1 0xc0c3b640e189be 0x178e0ce85e28e13 0x27a2385c0ed12d5) (w 0x1a3455947238666 0x1d3619a8aec8e57 0xc3a3aecac10129 0x2fc454c430f833a)))) (q (q (q (w 0xae4e3802a8ecf 0x18c2134c19d04d1 0x19143d646318296 0x6160c28b068edb) (w 0x12b23c1c0ed10e1 0xc5457744ad829e 0xb9605b82e48f17 0x25923d6c0ed177d)) (q (w 0x1a44147484f8d1e 0x4c62e88130851f 0x1f3202dc0ed00b5 0x191401b47cd81da) (w 0x86e288821a806f 0x326a1b7c19f06dd 0x50c03b485589c2 0x89e2e7822680ef))) (q (q (w 0xcb23e5c8f90f95 0x17441a5432d8d0e 0xee076803a8697 0x1c8a42dc5cb17b9) (w 0x172c3954723867a 0x61629381848e57 0x45a293c4df0f15 0x1a1c31a411781da)) (q (w 0x137626e86b48c6b 0xe9a35ac689130d 0xc2c1b743a797e2 0xd2e26f834a8617) (w 0x154c07282a10265 0x18d431883470282 0x13cc42c85d115ea 0x1c0443a86cf07c6)))))) (q (q (q (q (q (w 0x194415482a50eb6 0x16ac15e851f0d0a 0x4c2778b911736 0xaac04281c7018e) (w 0x194451b8146838f 0x2e6c0aa813b05ee 0x13bc06380851722 0xdbe00980b702b6)) (q (w 0x165c16a852d10e5 0x1ac2d344df954a 0x2d5c15146358272 0x49416785a7070e) (w 0x1d9c0ca85bf0c6a 0x25c415482a50636 0x193c32887a5146e 0x71c5cd836f05ee))) (q (q (w 0x13bc06380851722 0x4c0ad81550276 0x5042be86b0838f 0xa7c0c482d286df) (w 0xbcc09a81330036 0x1e644f3836f01ca 0x21d42798b9b0c76 0xaa415282ab0346)) (q (w 0x13bc06380131722 0x71e04281c70b56 0x4e231ac0b70311 0xf5c20546b180d6) (w 0x17ac2ab89248817 0x24b23c5c40b03ca 0x21b447889270076 0x1f543e081d090bb)))) (q (q (q (w 0x1e2c12384190fbe 0x1df410c8aa90816 0x1cc3a389550e92 0x24cc42e880280e7) (w 0x864554840900e6 0x1ccc51c84ef1736 0x2312039c743131a 0x74618f88df075e)) (q (w 0x200c478824b0d4d 0x2fdc0dd85a6863f 0x1f2c51c81d100e6 0x28dc08884090e86) (w 0x193c328851f1552 0x2e441548b9b05ee 0x4ec0aa815f02b6 0x4c06384ef0432))) (q (q (w 0x51a039c1c7010a 0x6c059c0b31736 0x13bc51b81350266 0x13bc05981328223) (w 0x1b8c5de40b388ae 0x278438985a10c36 0x29643a0871713be 0x51e22b80b3019a)) (q (w 0x1c4c2e686e307e1 0x296438b89df13c2 0xbde4ef844f019a 0x6c31a89b505b5) (w 0x3ac59281350266 0x113c371897085b7 0x1c5c4ef87130b9a 0x115c05980cd14b2))))) (q (q (q (q (w 0x44425482f68167 0x44629b84ef146e 0x27c18e820f04e1 0xa9415480e505e6) (w 0x194416d42f78556 0x86417b811085b7 0x1cc16d82ab038e 0x4460638013010a)) (q (w 0x51c38f814b0fd1 0x115c16d84ef146e 0x27c03c831c828f 0x51c07282f3026a) (w 0x31c10c8aa90222 0x1cc0e380850026 0x11fa03cc2ab054a 0x2cc2be814785e2))) (q (q (w 0xaa40e384ef146e 0x21416d82ab054a 0x4c06380730222 0x1d2c14f81328167) (w 0x1e432780b301ca 0x1cc0428013018e 0xbc43bd86fc80f3 0x1e432582850976)) (q (w 0x6ba039c08500e6 0xf5c5a740798416 0x25c44b9899f06c2 0x15e02b8072810b) (w 0x1b3c0a08abf0db5 0xea059c3e310b2 0x1d0c51c8733131a 0x1fb444d81a9008a)))) (q (q (q (w 0x225445188a9109a 0x2e6c07688a51132 0x158c2ee404589de 0x12b40fc85a30ac2) (w 0x1b6c1238975051e 0x213444f87c70fda 0x229445388951152 0x44610c8aa901da)) (q (w 0x7dc0d485550519 0x13bc36d82690c86 0x71e2de85f48353 0x212146ca611719) (w 0x2aa4088828f94c2 0x15c03980c70432 0x2e6c0af81550276 0xaa4277801302b6))) (q (q (w 0x9dc0424361854a 0x3e420280ed0b9a 0xa941b085e30db6 0x15c03982190552) (w 0x2e6c0af81550276 0x9de00984ef02b6 0x2cc20b86431615 0x124c1e481c710b2)) (q (w 0x6a4076897112e6 0xaa4152831b0632 0x2e6c13b8c87051a 0x13bc09d815502b6) (w 0x15c0398013018e 0x141eb80088167 0x6a65078a31080a 0x83c086c10d0ce5))))))))) (q (q (q (q (q (q (q (q (w 0xc1c18e82710086 0x124c0d48643010a 0x2aa4088897112e6 0x17f416340858432) (w 0x1aac3b28ae7019a 0x1b244b985df026a 0x2e140ef80650dba 0x1b3c3ad80ed082e)) (q (w 0x3ec2ed84050db6 0x2e6c10c8aa9010a 0x53c3f6406589de 0x2f2438b40858f8e) (w 0x22c27a83c90662 0x25ac3a1810d0926 0x83c04f808501da 0xc1c18e82710086))) (q (q (w 0xcaa07dcaa90a6e 0x176c0d1818717ee 0x2e6c03280fb08ae 0x2aa415482a50556) (w 0x31c27782190a3e 0x2cc02b80730026 0x19603980c7190e 0x2e142aa81f70d09)) (q (w 0xaa436d80fb81da 0x1941558b9b054a 0x13bc063807300ae 0xa9453a875b0ba2) (w 0x2cc0328c870552 0x1cc3148073018e 0x1961558b9a80af 0xd92059c5a11219)))) (q (q (q (w 0x1e843d487150efa 0x194447b8a3717b6 0x24e415e890d0d0a 0x15e2086c9130432) (w 0x2ecc088ca6515c6 0x243447b8a3707fe 0x186c47382bd0ca2 0x6a634289131222)) (q (w 0x244c10c8aad15e9 0x23da13bc0ed00ae 0x227413b864d0e72 0x55440c86850352) (w 0x244c488861b11ce 0x180a13bc05702c6 0x25541d786370a66 0x1e843d38a39131a))) (q (q (w 0x2e6413b428d87fe 0x15c0b188e702b6 0x36460488f684ef 0x22740ef82e700b6) (w 0x2e845c8890d155a 0x206410c891304ee 0x9de02b816302aa 0x77c2e281a50a99)) (q (w 0x252c643890d0a3e 0x22740768b850aaa 0x243c2e6893917a6 0x56c5cc815f0432) (w 0x1a52198c05702c6 0x9a40f983618552 0x2272134c2f50c8a 0x321c556826901f6))))) (q (q (q (q (w 0x56c5cc82190662 0x15c0b1827711ce 0xcc64a58b8481f7 0x3ee13b886701f5) (w 0x186c10c8aad12dd 0x9de02b89131222 0x5ac3fc85650fa5 0xffc4fb881902ce)) (q (w 0x1a1444e864d11ee 0x239c09d8277057a 0x15c48989110c36 0x3ec4e3883900ca) (w 0x272c40c406580ae 0x9de05480d30ff2 0x201a13dc2e904f5 0x27f430d805518ae))) (q (q (w 0x210a1b2c9c70f0a 0x271c40187dd0d6e 0x102602a8c5687e3 0x25ba20bc7bd0fc6) (w 0x201220cc9c706ca 0x106442287df0812 0x4144804409938e 0x210c49982f900aa)) (q (w 0x10242e688030fba 0x2bd2204c9c70432 0x23d447988f10b9a 0x2d12204c9c70812) (w 0x34c3fb82750dbe 0x10c430381d5019a 0x1e1c219822913e6 0x281436586eb1326)))) (q (q (q (w 0x15412386810dba 0x200c3dd861b0b9a 0x1f8c3f28805100e 0x2baa299c9c708aa) (w 0x264c05383cf099e 0x173436e851900ee 0x116422f8055048e 0x205441a87cf11e2)) (q (w 0x1fd442b88e9118a 0x1de4e384090a66 0xaf43268c011059 0x20243c288410d0a) (w 0x4144824409908e 0x186c02a880703e2 0xf9c08141f193fa 0x174428f87a51002))) (q (q (w 0x207407a87fe899f 0x3d654f88fd1256 0xd1c2a883e7172d 0x28cc31b84430aaa) (w 0x86408e86c512aa 0x27dc403411d938e 0x28fc3f187f707fe 0x193407a811d0152)) (q (w 0x174c34284cf057a 0x271c2e8840903e2 0x154a08ec41900ee 0x214c5cb81f18b1a) (w 0x24a449783e70d0a 0x264c36e85d30ba2 0x2a41ef8121068e 0x21143ef880500aa)))))) (q (q (q (q (q (w 0x1dc4e38219023a 0xb5c16e85e6823b 0x1c445a284af0ca2 0x9d43fb80cd01a6) (w 0x181c56489f310aa 0x10cc527873b0f0e 0x112c36589a1140a 0x1f9c3fd87f108a6)) (q (w 0x11543dd80550c36 0x106639c87f68813 0x1a1415e864d168a 0x186c20485d11002) (w 0x1f8c3f28805100e 0x4764e3811d08aa 0x197a204c9c715e9 0xb9c36184a3149a))) (q (q (w 0x193444c82af11ca 0x17444778685057a 0x114e47a8835102a 0x12bc303827b0cbd) (w 0x1c9438886f5080e 0x34406980cf0d3a 0x116422f8aeb0862 0x28c52787a10f0e)) (q (w 0x25ac5028409014e 0x15422986cb1342 0x205441a88f30f9e 0x215c47488c50de2) (w 0x271c08e87f511ea 0x5bc0bb8175019f 0x19607d813b00ca 0x34610c8ba11559)))) (q (q (q (w 0xe7404cc09905ad 0x37444e83f7050a 0x2a5406984410c92 0x2684435872f019a) (w 0x5ac3e9411d9032 0x2a4365811d00aa 0x271c09d8b9b0ff2 0x34407d883911ce)) (q (w 0x476155805700ca 0x19244168425106d 0x210213dca630c96 0x1b74355827b0dd2) (w 0x9ee4048847138e 0x192406e82850131 0xfdc3e887c7073a 0x293c090844100aa))) (q (q (w 0xb5a04cc9a10e5e 0x28fc142864b0632 0x15422a87ba81bb 0x34c06e81210132) (w 0x293c4f980cd01aa 0x9ec4e389a1082e 0x4740b7817702ea 0x26609d80fb00ca)) (q (w 0xaba06ec455100d 0x271c4d08a4f1722 0x3ec09d827b0132 0x4740bb816f00ca) (w 0xf7c0b687348133 0x115405480550946 0x23bc42088ff114a 0x207c3ed8931125a))))) (q (q (q (q (w 0x2e843e18b911002 0x4ec04c85d10b9a 0x5bc03280fb138e 0x19608e817502ee) (w 0x26617a8b2914bd 0x77c3d686010b0d 0x3341ba8099105a 0x190c25b848d0912)) (q (w 0x41c220883707ee 0x25ac3c780571072 0x1a0458789a10e5e 0x2664e388451082) (w 0x47611e821d08ed 0xebc63483490d49 0x1a7c38e837d07fe 0xe3c08e822900a2))) (q (q (w 0x2a441138ae70b3e 0x1efc41d8831104e 0x1cbc41a87e508aa 0x2c3c36e86ed1342) (w 0x77c4e388450d02 0x298c41c40519082 0x5b607d811d80ae 0x6941af82430389)) (q (w 0x1a7c388818f0aaa 0xb7c2a585530d3a 0xdec1bb849d05c6 0x93402d8347107e) (w 0xebc0ef805108ea 0x20dc41683ff1372 0x2ac0b686430c8a 0x1cbc39d8099014a)))) (q (q (q (w 0x147c42089a10dba 0x20c44138065138e 0x1efc0b788091076 0x5d43f2845502ee) (w 0x211441a80571072 0x178c383405181f6 0x14607d806500a2 0x2662e88c871081)) (q (w 0x264028863f0239 0x1fe2028c0fb00ca 0x4ec36580a90556 0x2d945ef876c8133) (w 0x1e4c17a826903e6 0x189c066889d0c86 0x20640548b6f01a6 0x5c40b58b9b0ff2))) (q (q (w 0x1cbc04c80550fa6 0x86447389a1149e 0x1e204cc13b00ae 0x1db412b8b650552) (w 0x27cc575411d85ea 0x47406689a1149e 0x4ec10c864503e6 0x14404c817502ee)) (q (w 0x47607d89c700ca 0x34c51f85130f8d 0x293c15789f3082e 0x5d408e816d9342) (w 0x4ec04c816f02ee 0x14403280fb138e 0x1b2c13b811e8133 0x4764d08a4f0276))))))) (q (q (q (q (q (q (w 0x2660328c870131 0x40a0b8cc871219 0x200447783e708aa 0x864554851f0f4a) (w 0x5dc0ba8c870ba2 0x15c04c85d102e2 0x14403280fb0276 0x14fa028c06510ce)) (q (w 0x19628885830446 0x2f2a04cc0a9171d 0x271c0b640fb8926 0x5b66438aa88207) (w 0x1d6455a806512d5 0x17342d0872b0eee 0x86417b810c80cb 0x1445cd8057121e))) (q (q (w 0x2444155805711ce 0xe44489410d80ae 0x243c2e6891102e3 0x15c086889d01da) (w 0x115c430410d8556 0x7ce1528694838b 0x5c210ec2a90b56 0x227448585d301da)) (q (w 0x15c4888057043a 0x29343e688f682e3 0x1e4432686ab0e66 0x2064556879b0f1e) (w 0x1a141b88af50d4e 0xaac5cd87f902e2 0x43410e889d01da 0x2444489861b038a)))) (q (q (q (w 0x14402b821911ce 0x207c52188fe821b 0x155c3c88065149a 0x2f620b8c61b12ce) (w 0x208448084a3051a 0x1c520b8c61b02e2 0x1e8431981c58792 0x249447e83930946)) (q (w 0x5c60b8881d124e 0x2004111c55700c9 0x11543ff880304d3 0x19640e2417182e2) (w 0x270c39585eb11fe 0x128c5ed41c58aae 0x71440e892511fa 0x1e443cb8a4d0efa))) (q (q (w 0x71630d863b0f1e 0x71422a82690ffd 0xffc25187b4838b 0x24b44108901063e) (w 0x251c30d8171038a 0xbdc18e823d0432 0x5c610c805105b6 0x1154251824915e9)) (q (w 0xbc4380814107c6 0xaf40b841c585ba 0xaa44a382db038a 0x86402882f7054a) (w 0x18f41e4895882e3 0x91c22a82698e4e 0x201c49a883d068a 0x251c49188e30fc2))))) (q (q (q (q (w 0x15ec13442778432 0x24cc1a28455048e 0x247c47088050fbe 0xbdc517827702e2) (w 0x2b5410c894705b6 0x23ba0b8c051021a 0x91c2ab806515be 0x23cc3e788ed11e2)) (q (w 0x196086817111ea 0x14340b8c72708c9 0xa841d889c884d3 0x15bc134854d0a96) (w 0x147c15482f7145e 0xaac16d8065057a 0x196028810d0432 0x9de38282230e81))) (q (q (w 0x2ba423283370321 0x88c47741918a12 0x9ee47a88ed11e2 0x179c146ca4115e9) (w 0x16d418e80ed05ba 0x12a413b42a1847a 0x1c2c3c7427780a2 0x9da157c8a7063e)) (q (w 0xaac4a382af0542 0x19410c8051021a 0x20f422a826e84ef 0x23d4137c8071156) (w 0x1944a382af04ee 0x10b213bc2190556 0x81416fc599075a 0x81c16f42e384e2)))) (q (q (q (w 0x1bdc171831d13c6 0xaa41558a2f04d2 0xca4254819285bf 0x9c402182050b32) (w 0x2bd443a4043863a 0x1b6c38080ed08aa 0xb7c021830316be 0x14408682ab04ee)) (q (w 0x8644a3851d00ca 0x2292021c2a50552 0x792111c8a30446 0x111c22a88011542) (w 0x3b4373896f0efa 0x9ec137861b0446 0x1842111c219128e 0x251c15782230542))) (q (q (w 0x2d1444c42238432 0x179c076824904df 0x10c14d82228493 0x194028810d0556) (w 0x15ec5c240438a3a 0x22a4499845501da 0x251c021880511e6 0x10e03282190556)) (q (w 0x31941558b730ad1 0x1f8a111cc6513be 0x9de22a8b450832 0x10e03282230085) (w 0x179a032c61b04ed 0x20542e680ed0946 0x23c444c88e516be 0x2162111c2dd11ea)))))) (q (q (q (q (q (w 0xbc41798875038a 0x8f42498b58838b 0x1d6c18e81110efa 0xaf40e287910f2e) (w 0x21642e686a707fe 0x1c0420284f307c6 0xaa415286cf10ea 0x10c0a3805105b6)) (q (w 0x128c4074111821a 0x235c19641479136 0x3b437386b50efa 0x28bc1f48268838b) (w 0x3b422a896e84ef 0x1b6c38084f310b2 0xa865b9832a84f7 0x11fc13385cd04f5))) (q (q (w 0x12c413d4267863a 0xa94133831708ae 0x10c15581110552 0x84c01842af80a2) (w 0x1734258840485bf 0xa941338317055e 0x115c15482ab0222 0x502021c0510086)) (q (w 0x33407284710946 0x1ccc11080a1165a 0x1a9c1ff878f1472 0x1c0427983e310b2) (w 0xb6c15286cf10ea 0x44615582a90b56 0xf9c28584930e29 0x216422a86a70f1e)))) (q (q (q (w 0x1b3c38084f307c6 0xaa418e82a504c6 0x14408680430556 0xabe1f3826884cf) (w 0x9244b780ed028d 0x5c2032c61b00ca 0x276c1f38171954e 0x43402182ab062e)) (q (w 0xbf2133c26700a2 0x2f543ad42e38972 0x9a217ec27b0ba2 0xcde28685f906e6) (w 0xcda124c28d0491 0xc74146c21507ce 0x99c15282fd04c6 0x10c15482ab0222))) (q (q (w 0x2682021c051021a 0x1fe42e680a9134e 0x239c41c890f1736 0x2bd441e410d938e) (w 0x30844034111970a 0x2112133caf50f0a 0x27f413388051842 0x27c066896f0de2)) (q (w 0x142c393844709a6 0x293c1528ad50a1a 0x9e448242679342 0x50c3ed4279908e) (w 0x9e435a88411002 0xf244e38077057a 0x240a189f285fb 0x271c4ef837f0fd2))))) (q (q (q (q (w 0x2e042844349819a 0x1c351835f8982 0x99c17e809f0692 0x864138819f041e) (w 0xc7411e82a50552 0x1e3c18f89a1149e 0x10c08689c712d6 0x88204fc05100ae)) (q (w 0x1c0442c82678152 0x98438183e30d9e 0x271c5028a33013e 0x10c15282a9063a) (w 0xaf4554409f80a2 0x1f440a187f685fb 0x2f144114349906e 0xdc640288f3108a))) (q (q (w 0x1f8c1bec1430f79 0xdc42f384a31012 0x293c13c80770692 0x50203bc9c71342) (w 0xf8c3808859178a 0xbcc17782a90e06 0x268404f8a4f05e2 0x10c4e3821905fa)) (q (w 0xf24196409f8556 0x14343f887e705fb 0x2d1422a844b05c2 0xd2657a8249088e) (w 0x24141c8c0a916a1 0x211c3f088071156 0x149a1c9c9c70692 0x1f3c44c88e50286)))) (q (q (q (w 0x240a1d6c7f5106a 0x21143ef88a90722 0x9841d68393100a 0xa9411e831f04f6) (w 0x27c028831d0552 0x1e3c3bb8057021a 0x271c4d08a4f12d6 0xaa413d43918086)) (q (w 0xeb617f83030727 0xb74021809f00ee 0x99c38040778722 0x9dc17f8ba90412) (w 0x9e2133ca051466 0x293c13383fd0492 0x271c11182dd1342 0x240c02c83708447))) (q (q (w 0xe4403b82a90446 0x271c02889a1149e 0x15c021810d013e 0xfe45a887dc80b3) (w 0x267439884931326 0x229c05480e30442 0x23c449988031202 0x43402c85cd1086)) (q (w 0xaac04f804300ae 0x1de5c987e480b3 0x27e423813d1049 0x436421813d1041) (w 0x2162111c4cb00b1 0x99e27f870108aa 0xaa418e82a504c2 0x244c5cd8af484ef)))))))) (q (q (q (q (q (w 0x101e4e380570723 0x143422c82e105f9 0x1fd442b88c51132 0x92457a8349088e) (w 0x50c1b286a685fb 0x211c47a87e1100e 0xc7411e831f05fa 0x271c4b5878f0eee)) (q (w 0x201c04f810285fb 0xe4c1248303108e 0x271c17e82dd054a 0x1440218223080e) (w 0x179c24983f88207 0x2e3a17ec2dd138e 0x2a417f8825013e 0x23d440388ab10ea))) (q (q (w 0x293c10682fd108e 0x26217ec9c71342 0x201c4558825013e 0x9241fe884711ea) (w 0xb7417e8a210726 0x271c4d08a4f04ee 0xaa40218223080e 0x2e3a04fc0510206)) (q (w 0x31e40254103827a 0x109c1d6831d04ee 0x12e42848ae908ca 0x2b5405481031046) (w 0x201447988451152 0x14402b809f1222 0x88c4d08a4f00b2 0xbe41558043138e)))) (q (q (q (w 0x244202cc21900b2 0xa94133409f8722 0x16415485ab0207 0x88e0288043138e) (w 0xaa418e82630205 0x20240a480ce8493 0x10c3f287bf1752 0x4f41be41498552)) (q (w 0x1de02180cf00ee 0xb8c10482210d9d 0x2d7c17f87010152 0x144154814900ee) (w 0x27c02c826d041a 0x9245028a3300ae 0x14402189c700b2 0x52603b8148819f))) (q (q (w 0xf4410a833707e6 0x9240678a210726 0x14402b809f0446 0x27e02c8043138e) (w 0x33e284846118a5 0x146a04fc2ab013d 0x1e3c2858a390972 0x1dc05486a707ce)) (q (w 0x1b3c42c84f30e02 0xa941318baf0d2a 0x10c02b831d1876 0x1de02c80510552) (w 0x1aac09182250585 0x189c07187311326 0x22740548bd511ee 0x2ab410e8b9b0ff2))))) (q (q (q (q (w 0x271c10c88e71072 0x9b40b8850c8413 0x1453c417187e6 0xf9c134833d06d2) (w 0x5c41e882ff13b6 0xb7410481710292 0x10c02b821900ee 0x27c02c80510552)) (q (w 0xa8446340438556 0xfc40a1884280b3 0x16203bc7dd1006 0x1f42854059800e) (w 0x93405084931392 0x142203ec3ff0442 0x27e32184b71862 0x3b45e2807d0e05))) (q (q (w 0x1e4061888680fb 0x95c3b680370b6e 0x158c2ab842280f3 0x2e14486861f0dd6) (w 0x7e42f18b7f0d02 0x1a545cd85cd01da 0x241c488890f113a 0x131c0a0414990be)) (q (w 0x1cec30c807d0cda 0x26844b78a4f0e5e 0x1b6c1f1845501da 0x9c436788590e02) (w 0xec249866c80fb 0x28e4399898d097a 0x155c31e878f1406 0x225c44a88a9063a)))) (w 0xb8c0ed109a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(7,6126015642295127726076617956868136),(9,7121154851568265969711),(10,95663820357678),(11,515043509127709532471063355532),(21,9298172429181195108415),(24,435805674616520401644369838214),(25,1572959),(26,106113475526680),(27,626470808745980205224059895985),(29,276898478962457506218146157910980581873304173252198425),(31,10603716638),(32,9298240000218438680622),(33,76171255859758542168506415),(34,40213893525859271037554731505116766240),(35,76472675437228434505547921),(36,39216972464638635146480076288618102928),(37,544755279439118145865691332752),(40,8191223651974400163887),(43,869265103337013295),(44,594280739286678314978015821918),(45,38689684934735703973380122),(46,1253439),(50,296757131670392610065949444594991507365948),(57,9298028278252951027759),(59,5801363405621413057337050853466159),(60,5132048865245557208181454484676776),(61,137451504312490),(62,6985382940080305443153005051625443311112125405716410997803042361744146526),(65,1080990915437453446),(66,6862873421734660751393),(67,12765709902292852490266),(69,128657693171867),(70,1135040712196997307),(71,1094503917571096749),(74,1835103),(76,708130115437997659825648148505),(79,76473487377730192740671648),(88,999886538719502471),(89,8634085101539662078048),(94,1139543762403811501),(97,1026923531391565992),(98,1094503917571063974),(99,1004373092158128175),(100,1094503917638443174),(103,596756016009306079610210091161),(104,8966126548192613629999),(107,132504104452159),(109,127008761061545),(110,1134990677303304279),(111,18278791642064410224852839465377546254),(112,12765628834200420605963),(118,516155),(119,302192011705031159391752002467915804958742),(122,343042845583210642551431846166190577344543),(123,13020553383),(124,124806650757288),(125,1013431976445321297),(128,2810223328227299740053708859338616850616680470),(129,5111766441436252303943279930228798),(130,2332702436106670082195404007612430),(131,12618090910408166268950),(132,21925100524724994814412334122304298229769206890543),(133,96218610016398),(134,8855148809891132743705),(136,5111736711228161709533485050036286),(137,123160269013145),(138,864776896871931935),(139,94904624852840169098043423),(140,626470506145563411690359947458),(142,304919754070996839788870485785892421361678),(150,107213055254623),(152,1072104436920664117441204715567),(160,810742502202245148),(163,8043618171438351753274),(164,189339183981954819214904659277949927431510268800532527),(172,1139543762806513851),(174,9224475551820227772596),(182,1139542662019661935),(184,6985382935143791771170679247461129624880504082012065065266100997276033049),(185,9224430507026720178350),(189,13873037007705393004625),(194,4612212995665527406632),(195,13020487814),(196,13020520582),(197,133053390684339),(198,76171292753260987601379473),(199,14905419600110310195234),(200,68010268698576455610859654),(201,13020536966),(202,41875590656059337852483454894097293344),(209,107214464712872),(212,41875590765013173583336408192075415640),(213,16980467937),(214,1324114368224616454),(215,1026919682631098536),(217,23021349504840033880500366784037779518942351966240),(218,864776896872423515),(222,1035923583082487942),(226,2609357348189120115067866893324674760177999906),(227,1139543210835968173),(232,1540364119575298115),(237,114852675792881974466011165),(241,309519165997612314212440637474),(242,13577366650333239574576),(243,1022423230097776812),(248,9261323997921844707494),(249,1008912430947172448),(250,128655344107691),(251,1139548710609158337),(253,9335137990867651600585),(254,37783175023969511833575449),(256,12618469214426132832278),(257,32155846244608091743679364750820498750573130530848),(267,41875550224947326936498484848213852304),(269,309519770608105091763265830959),(271,8043492070648785379358),(272,12618090910408098652182),(275,316947410622438425180424880170),(280,1080990919329964200),(293,1135040163111411824),(294,104575551798932480008347677),(296,842269349196734606),(299,139103590383803),(306,1026919682966642856),(308,8302034746649206849688),(309,70730351783728563499925705),(311,102264782659642),(316,708177872841365309530903117886),(317,41875590670917036323193287873936605278),(318,2810223328227543198303267429692111757683179552),(323,14631469267),(326,596755109204112261217703428248),(327,2821370975575609223824199333917718289416962080),(328,106114550431790),(330,1035926881885814886),(332,34458075442046894512341019),(333,9298249016216605442267),(336,4868347813515131202505184427884631),(343,8892344075503376007320),(344,1085495066498539680),(345,9335178534260957520045),(347,8892389110399601385596),(348,1135012665723953243),(349,123615100291544634567647238),(350,15772401851),(351,4888496508063565974293248551141408),(352,1414163272303001626),(353,1414163272302936090),(354,873794545648853134),(355,1414162721943142426),(356,8412728729037172129949),(360,8191196638075767971982),(365,999919526350160031),(367,3833811222276234688983786195107974),(370,127005204144279),(374,309520375071023889232731373602),(379,594269556427644935683395788944),(388,1693415588204372009),(389,76473782548136324712734877),(391,1139533313822007450),(392,999913478230827143),(393,626465065573366618506594238632),(399,113648325292791353456984176),(400,9039899944967549214752),(401,4549831159343055283606281160939914790751698961),(405,594280738954402721275273003096),(406,61147023387106425884862285478636150818),(407,343044839668672454262786964594773879087136),(408,4665508844667279735148556430540862),(421,4929100956766594775217460608360479),(422,1468220762355195910),(423,1468229558448218118),(427,1058472370967806152),(429,76171255697608616228692031),(431,68010268667061703579771020),(432,1008912431484076128),(433,1035937327380496551),(435,75566534722570091492491406),(438,138005018714313),(439,479147483743576963998574335312503084138584),(440,708174848313197974711991754814),(444,2332717292293872877564855278870554),(447,10604298270),(451,128657491853515),(452,1035949974650224842),(454,13355938164155175641165),(457,41875590688250010557083953244148711518),(458,1126033512673779925),(459,131957100691567),(460,34760011924706101771681818),(462,134156727763131),(464,1053944579131490446),(465,284753715308046405637148712974),(466,8744783628215627874498),(467,8892326058356624605360),(471,12618090910408166268998),(474,564568062649862405480688976026),(477,8523413698176957669542),(479,999904681064087702),(485,34458075482579291158675474),(488,1085473624679514269),(489,343044505617163451703925445552376453251104),(490,1693423836421038183),(492,14966013982),(495,217903743633626957657296543758),(497,981883686357368922),(498,1026937277300359313),(502,1013397337400262751),(503,27506309415048039130251290),(506,111225898279995991663444016),(508,123709823656081),(510,106114483200145),(514,1080962878159519856),(517,62478827568346689296877551723811110993),(519,73450656261288018413158559),(520,16242155731),(522,344407298668650068246203799282635330945180),(525,14020088509200773636125),(527,9298285046662287491250),(530,94905289007702009469853725),(532,1139543212312354989),(533,708177872841491411418101317646),(541,123705863954527),(543,711652313672720417),(548,626466576841461225469628711106),(550,1080969473349263407),(555,999887088877969543),(557,37783175123057503957090366),(561,14630969439),(564,1135039063264878779),(565,21269879237803836386031532947890495513),(567,112132592644706963880214608),(571,8855148803289835233310),(573,76171551088751611135492266),(576,287236849790274271574143680582),(579,1085497268004839597),(581,35063092028924588582436946),(586,76471679380617293550944424),(587,8855491099955487432747),(594,8966158073394569011335),(595,594280738954483794863786278970),(596,10738720903),(597,1040455772025667718),(598,4280153585189050851345),(605,9298285046660072882348),(606,134706416525492),(610,14630510679),(612,810742502202146832),(613,14899962043),(614,9335083948771970334876),(616,106389641527148872540094481),(619,129207314809030),(620,76473081513331774044299458),(621,2596388616234354967852985130106902),(622,34760233285634986286137366),(623,5071184301042811832934561494679720),(632,1053944579131293831),(633,9298248983227028275317),(638,128108541304966),(639,5111766437507243390172644294459454),(640,8892271984371414827160),(650,282281160255261575416230772770),(651,194621209395299),(654,16242229475),(655,16242262243),(666,12886204567),(667,702645114417979425),(669,8707845101870696497242),(672,623994626325274099663716581544),(673,1085489569477017735),(674,9298244509318241714379),(676,15637995687),(679,13909421561056567590972),(684,106664373108870),(685,13087662239),(691,579414275697974966949033885724),(693,309517654766505787482681237533),(694,128108541313192),(697,2089335797133173826439968242941962),(698,8855477612254001307846),(699,8301953677456122576942),(701,1089997561312190569),(703,13651113095330943262802),(708,316945898985499019732876509210),(717,1126029113016328365),(723,623994925420332077704488149024),(724,10671546392),(725,1085473625619144864),(726,132505110683753),(728,12765561280205473407007),(730,8855274904080005603375),(732,869298093786661009),(736,170160293405068542437554179787337528221713),(737,1080994218401956012),(738,316945898985363888102206423078),(739,8412584591307564245134),(746,126455716896870),(747,9298244509318174744777),(748,11142315338119512449038),(753,1139543762403860653),(756,129207314727054),(758,127008760782983),(767,1597526),(773,986391685037899935),(775,105564660367513),(777,76170591646357056083705902),(787,103372086810108639601950742),(789,11946606631),(790,37783101309060161110409278),(791,16980336735),(792,4612208489314704924697),(793,37783101309053563100954672),(810,623994928667391378592061112382),(815,114857251112344405953658940),(817,264946673646399610962649014289),(818,1008885483583037465),(819,133603213492374),(822,626471412655433664724085383328),(832,1909596618132013118),(841,14351864145614343323654),(842,1008905284121591904),(843,1094506661450473502),(844,1008911880251637793),(845,14315123789751604543522),(847,15089733908562725388294),(848,10201342041),(849,1026944424327389378),(851,1693423836420825113),(852,316945899096188491924010156064),(853,3547451),(854,8855274911783164182555),(855,14499591230488700059682),(856,999886538786652295),(857,567632531328059914709516934639378881806362),(858,37783101309054662612598832),(860,3318037),(861,3449113),(862,3547417),(863,5111766455643270758929301099954238),(864,38689574254271261716135983),(868,1873567821113049150),(869,316945898985363879305039495182),(870,623994928666859962632527085630),(871,1089970077414260850),(872,8670811983992216232071),(873,63140926257731936747019487634086232098),(874,8633927509092037157030),(875,9298212957725321977899),(877,837768498281513018),(878,1945625415150977086),(880,8412526042313250930856),(882,134156727894203),(883,15643401986588910796859),(885,3481903),(886,3547439),(887,106664440488106),(888,138554706403414),(889,1801471740275482642),(892,111063963394207),(893,87971601760391),(894,133603280773290),(896,810742502202212376),(897,810742502202261534),(898,15436136550),(900,8228117154418490859677),(902,3318087),(903,14942313105852063088706),(905,16241442930),(907,16107225200),(908,4280162596238945411122),(909,38689795687281382117802046),(912,1134990677303369817),(913,8892344075503443116185),(915,1013431976244936864),(917,1657386792527913008),(919,3514711),(921,3383643),(923,623994626214575619725585899720),(925,3514715),(927,12618523288958145331287),(928,15704572010),(934,126458938482893),(936,15705358563),(937,1139516821281767510),(938,8855139800492855271457),(940,3383655),(941,1053941280395296874),(942,869282149324021846),(943,9335079445720152416409),(944,139105000063157),(945,109714741005477705530802224),(946,3416427),(947,1085497268004847784),(948,2974049),(949,1067459226371465376),(950,9335142502161846853812),(951,129207382008018),(952,1657386792527454249),(953,247603725590029680316829155334),(954,105565197271208),(958,3481969),(959,594245071879327059109264850984),(960,1126033512673788082),(961,708167594684214036332414230542),(963,3449203),(964,97868280176775),(966,26296350451642499535708185),(970,37782990583552575351013408),(974,1139544861982556347),(975,1062978719843836074),(977,1135044561360142514),(982,38689684934735153613586458),(983,114362766712991),(984,12886335655),(985,10884029409635961733186),(987,2596457947526274290473322548559901),(988,75565907353110007013163164),(993,16309272795),(994,102266259095598),(1029,316950433232094832887673085981),(1033,15503720615),(1035,460557220113095673665364115481),(1044,2170465435547780508135207559380998),(1054,1135033558256984169),(1061,837765749569536142),(1063,4280081525947423653920),(1065,132506252296390),(1068,98967590600790),(1069,1612350795918622790),(1073,623994626214575619725585907912),(1075,16980533470),(1077,316945898985363879305039527958),(1079,97866602373255),(1081,1026919683100868776),(1082,1135006073687965820),(1083,1139543212648317098),(1125,119858445148206),(1130,38689906309194081282752544),(1141,15369224287),(1182,1612349146718330947),(1183,1612349146718330915),(1184,626473226044154078919239401626),(1185,122059348320398),(1186,1715935237286715480),(1188,3383583),(1189,1035951067181686880),(1190,1080987066072694873),(1191,1058467971981254798),(1192,1139544861982597307),(1194,3449209),(1198,3088671),(1199,1035920284480430223),(1200,8892141388229699272872),(1203,1693417239149863000),(1204,2892063),(1205,1860057022230937662),(1207,4722888960905868673086),(1208,316945899096188491924547026976),(1209,316945899096188489724986900512),(1211,4280153588489935061062),(1212,127003861852295),(1213,2892091),(1214,8855473062466563088465),(1215,3481959),(1216,316947410622438425180156444710),(1218,226507986206824),(1220,6420169582762187407393),(1221,68916963049800270660255886),(1222,3383667),(1224,132506252443864),(1225,3547423),(1226,1058448728514674830),(1227,34155954870293301402214417),(1228,869298093987979409),(1229,111527465422395325798498342),(1232,1927611016641495102),(1236,4169428084752600211473),(1237,599230684468346141529497649184),(1239,58337644503434217903071290),(1240,10551947470165694996494),(1242,13020586118),(1243,34458075442046894512341010),(1245,1711436585125765173),(1247,259998541189180248672323338274),(1248,38689795687284131567960112),(1249,4612194984016065790000),(1251,10603716655),(1252,1013416029701980302),(1254,995401079087431770),(1255,1139543212648366288),(1256,127558852821167),(1257,864795040625934364),(1258,126451421405270),(1259,999887088878043151),(1261,132506252411040),(1262,999895335282401434),(1263,1097814),(1264,16912531580),(1267,3514721),(1269,1135026963334570077),(1270,14631026783),(1271,316941969902793790644325449754),(1272,3416379),(1274,707150362641645626),(1276,138553095848031),(1277,1572998),(1278,1135040156668960784),(1279,2028448957264014187371642338213922),(1280,8412728729038447321282),(1281,9335079445721628819616),(1282,1891582219622531134),(1283,4280081524847911886880),(1284,9335079445720152146073),(1285,9335079445721964413122),(1286,109412398870107956040917039),(1288,10551947470165694996502),(1289,127005405601962),(1290,626473226154857061359633563802),(1294,1035925782508257414),(1295,864774697848676383),(1296,106115020226720),(1297,123709286916288),(1298,138549069316191),(1299,2028448957264014187361744988487686),(1300,15369715807),(1301,954875284611940486),(1302,1126021967399051459),(1303,76170628670473784838586524),(1305,3449175),(1306,2292184664666116030829683582632016),(1307,1135030266030686301),(1308,3383639),(1309,3088727),(1310,38689906295679983530065942),(1311,837756402310529047),(1314,869298093920985248),(1315,1139516820342284448),(1316,127005539819670),(1317,2892119),(1318,3416445),(1319,3514655),(1320,9298028306845622304814),(1322,139105000005820),(1323,869298093920878737),(1325,279807698323468965194892517393),(1326,96217939001494),(1327,1139544861244612796),(1328,16980361435),(1329,2048225),(1330,3416411),(1331,9261310487122358526118),(1332,96768768532615),(1333,138549069357086),(1334,123155906568222),(1335,15033958529),(1336,1062978720112394410),(1338,1139543209829310624),(1339,95668115595310),(1340,67103057725954976705020038),(1341,752188006639427614),(1342,9224425981983864504474),(1343,102266259619903),(1344,1080992564033478686),(1345,127558852591791),(1346,38689205287875585987829785),(1347,1130509072136331347),(1348,105564794503231),(1349,15503745190),(1350,1085491216999882918),(1351,9224218816400871252138),(1353,8634085096041432768608),(1355,76473450479740094625972418),(1358,8892199935024855097486),(1361,16107962497),(1363,132505715417264),(1364,131957100232815),(1366,1053965469784858720),(1367,130303873360038),(1370,3383659),(1371,37783175123059703584325706),(1372,129207314808974),(1373,130307631472813),(1374,1040453573673074823),(1377,2596457949340142698302025318760490),(1379,76473782561672416254984396),(1380,12765709898993713274909),(1381,1135037413930401964),(1382,9298244509318241452204),(1383,37783101309059611421769808),(1384,137451504312474),(1386,1013431975707672728),(1387,596756016009306079611686912194),(1388,8892393618396201476263),(1389,1693423836353724501),(1390,837748149664858128),(1392,16108036313),(1393,3416435),(1394,3088755),(1395,13355929156955920621615),(1396,1013431976714641568),(1400,1666400589322010674),(1401,132506252296327),(1402,4612203992863983992894),(1403,1085492868750647490),(1407,34155954870292205648740369),(1408,122408351372412926619615298),(1409,20771317342192661914903227531021090850),(1410,599228870083474516410683293758),(1412,4929190102657770195420293478498458),(1415,3481963),(1416,103915594293390),(1417,96218677321870),(1418,711654513232846881),(1419,75566829843454224515113162),(1420,16617053857904990317674203731435069449),(1421,8966135555399117086874),(1423,1085497268072218825),(1425,1040453573673099399),(1427,16913268865),(1431,68917073752786560553074848),(1432,37783101309056862575353898),(1434,206723823435864),(1435,9335178535359059861691),(1436,14020088508102268911676),(1437,12886204559),(1438,119859250454586),(1439,999913479774462087),(1440,2048095),(1441,9224435007326000742524),(1442,837753099548024890),(1443,67103463612887336456732814),(1444,16616688732437931716369072554770653190),(1445,3449191),(1449,8892393619499203035336),(1454,68010268698597898235125790),(1456,13490512064),(1457,8634076145474074149062),(1459,9298244509318241714380),(1460,9298010295745513750670),(1462,9298239996914467348573),(1463,86441406115155582617075737),(1467,26297162121886493921386510),(1468,126451287154774),(1469,37782990583552574948458558),(1470,84628054184646193696653329),(1471,8264825962541769146430),(1473,13356005721448725102666),(1474,4722861936009569566782),(1477,8412728726838417309849),(1479,86441664356061815668711446),(1480,16309272763),(1482,891808944158212231),(1485,15033630809),(1487,132506722246832),(1488,16309379294),(1491,1139543212648169648),(1494,8892393618396201476266),(1495,8892199937224012447774),(1496,9298140877039728304144),(1498,13651108587333000773682),(1500,96218677297287),(1501,8633913992795529773222),(1502,316950433269060387975448985662),(1505,869291496716894365),(1506,86441553801714655652192281),(1507,111228886720091576758796392),(1508,122059750981767),(1510,1562819446824484926),(1513,16980361403),(1514,1925339),(1517,14020088509202183315548),(1520,2596420804489170945546541353656342),(1521,810742502202335366),(1522,138004951490731),(1524,933445479859527314681725452317),(1525,127008760971399),(1526,810743601982406702),(1527,8744810635517526139046),(1528,16175112368),(1529,8412584589108406747304),(1530,1026926829725147308),(1531,1080990919329906854),(1532,8228243255208392794269),(1533,206716776783960),(1535,106114684551229),(1537,1013431972687224913),(1542,15772401883),(1543,9298212975316300472413),(1552,86441406115155032525709329),(1554,12064467880474358923270),(1555,1135002771461660718),(1560,9335178534260622196953),(1565,1085473625686147217),(1568,132506990485703),(1585,133053390569622),(1588,316947713149072761414828572734),(1590,7084346957107501006992),(1598,9335178535360469106861),(1603,16980467934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1428847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f42ba84d90cd9 0x226c0b888a31406 0x225c4538b45114a 0xaac07688990fda) (w 0x147c15282a900f2 0x152c4514171863a 0xebc2aa8557068e 0x229c5a2889b0c7a)) (q (w 0x12f433642099132 0x1a8c135421d8a12 0x12fc25b8a0b1406 0x16656a80590447) (w 0x17140ef88d90445 0x82402c8bf7034a 0x25ac3c7851f15aa 0x178c0b88a051466))) (q (q (w 0x12dc10c807d033e 0xaac11e8149043a 0xaa418e807900ae 0x1660218051054a) (w 0x178c02c88e10445 0x2b5410c807d033e 0x1e40a4821d096e 0xaa4155831d047a)) (q (w 0x14402182a500ae 0xf40c08a2680b3 0x294055805b0942 0x3640e8824d08ea) (w 0x28cc22a83ff0442 0x3b43648a65140a 0x27c64385c2807b 0x158430e803d07c6)))) (q (q (q (w 0x3b45c2896f0a46 0x1b6c0a08ad508aa 0x1a5436784050e02 0xbd418283070ea6) (w 0xaac0b6805905ba 0xa9402b82190552 0x2f3201ec0510086 0x1d6c076824d0ba2)) (q (w 0xffc24a8c870db6 0x12dc26383e30282 0x1a5418e821d0926 0xaa453a86cf00ae) (w 0x12dc4a04059854a 0x33406c83e30c86 0x1d6c2e881df00b6 0xc1c64386db0282))) (q (q (w 0x216402c82dd05ea 0x29d415486950346 0x10c1528057007a 0x81425d403d80a2) (w 0x10e142864b0dfa 0x2e1448681091295 0x2e6c44e80ed1742 0x16611e8913121e)) (q (w 0x3c1c583250f65 0x77c0f28a0d0b0a 0x1d6a007c0ed0b42 0x1584311800f1742) (w 0x2c3c29185630aae 0x2e144b7877d0dd6 0x1b6c22a80ed0dce 0x21d442c84050e02))))) (q (q (q (q (w 0x1e615582a5007a 0x63c5c183770e1d 0x2ce432d82e9030a 0x51c4078ab5149a) (w 0x104c1af87770ef2 0x227c1e486a303ca 0x16844268897112a 0x9ac134407d9136)) (q (w 0x2b5403e809f8a1a 0x15843e180ed114a 0x16844e189c10ac6 0x22645a288a7114a) (w 0x3b44558ba101da 0x15841e789fe80fb 0x1ad431286230ac6 0x1f1c45286a70c7a))) (q (q (w 0x225442688a7168a 0x22643f688ab113e 0x3a052c96b0f1e 0x158c2ab85610c46) (w 0x2e144b78bfb107a 0x1d944b5878f0eee 0x3e34086eb0d92 0x143440383c90d69)) (q (w 0x2ae007844708aa 0x2494084c4550e35 0x1caa055c0ab1002 0x23d447688ef0b42) (w 0x2ae4b587770156 0x1dc44dd85210a29 0x15420a4c5a1141a 0x11545c285550402)))) (q (q (q (w 0x28447a8a051466 0x1f8402a88470262 0x1ddc36e8149100e 0x1b243b2896b0f42) (w 0x1a0437585d90a62 0x77c2e2817f034a 0xcb41e7870e82db 0x188c2b18561031e)) (q (w 0x11543538b850c4a 0x21a446b8801122e 0x5b449888ef0fb6 0x25ac3c787770156) (w 0x14e41ae834e82e3 0x7040c784430e1a 0x2e1431280a100a6 0x1a9c09885d90b8a))) (q (q (w 0x1f74496849708aa 0x21b448d880300ee 0x2940b8893511e2 0x1e3c51986eb149e) (w 0x281434089a10dba 0x1f45d0805392d6 0x67c0fc8261041e 0x16411e85fb00f2)) (q (w 0x14418e82ab0086 0x10e02b803d0552 0x2aa202ccad5013d 0x86402180779742) (w 0x5244864043807a 0x185439f82a280fb 0x272402a8bae813f 0x27c439829f0fae)))))) (q (q (q (q (q (w 0x1bac0d285d9009a 0x1a042e286191466 0x17440ef896f140a 0x1b6c3ad845501da) (w 0x1c0434a80f910b2 0xa94155823d04c6 0x2e845c88c3b063a 0x14402b82a90086)) (q (w 0x1b0444e4043807a 0x1b0449640a5921a 0xf241344131914e 0x22ac0a38a2f0c66) (w 0x5fe18b804282e3 0xd6457484930da5 0x192c17884ba8303 0x1f0c0b841c1850a))) (q (q (w 0x229c02b889d05ba 0x1b6c18182ab114a 0x5fc0e08a210552 0x5c601e804300a2) (w 0x63452681471671 0x2e1431e8a7f0f22 0x2b7401841479156 0x86418a8a7f08ae)) (q (w 0x1c3a018c2ab0552 0x61459c818f071a 0x1e843b286250c46 0xc44b586c912de) (w 0x9140a385570ac2 0x84c0b885b5048e 0x22945a281f90606 0x225442688a70db6)))) (q (q (q (w 0x86444c88ab113e 0xaac1548a2105ba 0x10c028817f0382 0x5b40074031807a) (w 0x3b4029890d1736 0x24345cd89c2801f 0x14e07680ab1216 0x52203ec85f00f9)) (q (w 0x5a055c6c10306 0x7142b183c90302 0x11543128623170a 0x21a446b88010d4e) (w 0x1e3c3bb80ab11de 0x1b243b2896b0f42 0x14c298807d01da 0x1d944b587a10eee))) (q (q (w 0x211a00bc0ed0d92 0x1e34066804d026a 0x201c41282c30bb2 0x14e47a89310dae) (w 0x17ec02b8017001d 0xc0c029821303f2 0x1a0437582a900f2 0xc407686c913e2)) (q (w 0x5fc155803d0382 0x3e028804305ba 0x176406689d70d59 0x3c49684970586) (w 0xaa416e80790606 0x1a0437586c913e2 0x1440e0803101da 0x522007c03d0086))))) (q (q (q (q (w 0x1f043dd87db0212 0x25ac3d087770f9e 0x5e07686c90eca 0x26ec0488521136d) (w 0x1b040ef82c3141a 0x12bc0ed40538b42 0x15840f1870f00f3 0x18943118b85031e)) (q (w 0x159c40086a708aa 0x23bc43488d7122e 0x1e843c7801700a6 0x1b243b289f112d6) (w 0xa2c14c401781da 0x201c35386c10586 0x248447a89310dae 0x91c1228241002e))) (q (q (w 0xaa451082dd0bf6 0x27c44b5878f0556 0x1440e080ed0d92 0x26da00bc03d0086) (w 0x18940488b850386 0x1a9c16181f908aa 0x125c09884051006 0x5c49a88f11236)) (q (w 0x1b243c789f1001e 0x17ec01880ed12d6 0xaac1548a2105ba 0x10c028817f0382) (w 0x2e6c198400f807a 0x63c257870e802f 0xf45d0800e8063 0x3e01e821900ee)))) (q (q (q (w 0xaac18b828d0db5 0x10c02b889d054a 0x3c02882a91722 0x69404f4053807a) (w 0x77c13a86190b8a 0x24345cd80a516fe 0x3b45028a3311ce 0x1f6565876680ef)) (q (w 0x2b5403e82150ecd 0x144154803d1742 0x10c18b82ab001e 0x189414c805a80fb) (w 0x77c0fc8b850386 0x2e6c052807716fe 0x241c489890d0d2a 0x17ec02b875100fa))) (q (q (w 0xaa45c8804305ba 0x14c076803d1742 0x206202dc2ab054a 0x1a5447b83d1084a) (w 0x200203bc913121a 0xaba03ec8ef08aa 0x1a1432480770bae 0x15c36489f100b6)) (q (w 0x3c5d080510552 0xa9402980ed007a 0xa4c3ad40538556 0xf9c28583a7041a) (w 0x174406888d913b6 0x3c5d082a900a6 0xf402880570086 0xc741028494801f))))))) (q (q (q (q (q (q (w 0x10e15282f50dfa 0x14642c80050541 0x3a029c4b70a15 0x259a007c03d10ce) (w 0x1444561403d8a9e 0x23c447788ed0b42 0xe5c37888f511e6 0x116022889c80b7)) (q (w 0x85c16983351369 0x7a411b812500d2 0x1a540ca810280d3 0x116076804480ef) (w 0x1140d980170d99 0xc6c152807700d2 0x3c02082a90276 0x55451b815f072e))) (q (q (w 0x8da04fc15b1736 0x1b32052c1e900ce 0x29402289ab0222 0x28dc5cd83970276) (w 0x4ec51b817900ee 0x24a2052c2ab072e 0x92c57f892b0c36 0x1c02055ca0713fa)) (q (w 0x3462798405095a 0x18f441e861b0af5 0xf5c3a3884f12aa 0x2ac5d88b6d09a2) (w 0xffc288848a8157 0x243448588f70c36 0x244c4738911121e 0xf4c3ca8b048207)))) (q (q (q (w 0x5ac1cb81030156 0xa941558b9b014a 0xaa409d809f0636 0x6ba04fc00f0082) (w 0x182c052c0d10fae 0x5e413e835b00d2 0x292034c3970276 0x194407482d903d2)) (q (w 0x102a052c0ed094e 0x25ac4b986cd0f1e 0xe5c09d8069014a 0x17c2d340699736) (w 0xa9403b81e9046e 0x18c40a040778556 0x29627988750e02 0x7a411b805f0325))) (q (q (w 0x1dc2498a2d014a 0xaac152835b0ca2 0x25ac3a1820280bf 0x4ec034816b00be) (w 0x2e6c18d82a5072e 0x7a416a405f8556 0x1c6444e82750ca2 0x2bd44a5851101da)) (q (w 0x243c486890b0c36 0x17c34a89131222 0xaac5cd82a5072e 0x3c02082a9013e) (w 0x104154851f0462 0x7bc26f405f801e 0x172c19740698c9e 0x208420d88a680ef))))) (q (q (q (q (w 0x293403b8933126a 0x28dc13e84f70e8a 0x12642058900813f 0x25c41e989730f1e) (w 0x2a408040ab92d6 0x2ac03b88431006 0x2e6c09d809f02aa 0x116c48540ab8d7e)) (q (w 0x3464898911121e 0x40644c844f1139 0x23c204fc09f0ca9 0x9f404f844f13aa) (w 0x22744058818813f 0x244c473891111ee 0x11a4377409f813e 0x3b4253810383de))) (q (q (w 0x4c615e889c8213 0x4240b582bd06b5 0xaac18d80ed0262 0x15c414d80aa8213) (w 0x255418f40ab8a3a 0x13dc4b8874700ee 0xa6c03bcb9b146e 0x1afc06880ab02d6)) (q (w 0x14742b8813b0212 0xc6c08182ab1736 0x2ae007804100be 0x8d2084c9930f05) (w 0x1a145fb858f0636 0x17c05581318372 0x17e154800f0082 0x1bca055c02b0029)))) (q (q (q (w 0x4442bd40038006 0x11543ff4111970a 0xdc4481414191da 0x201a0a3c2790c36) (w 0x1bc422a88050c36 0x4440a085570c72 0x5264b5878f063e 0x5d40b183970056)) (q (w 0x37447a415b80be 0x1df45e383bc81bb 0x28f41ba8797068e 0x186c2ab8ab712ce) (w 0x228c51f8b450b42 0x226445588a9114e 0x5241cb80ed114a 0x58c0ba815b072e))) (q (q (w 0x93c081414980be 0x2ae055810380d2 0x28e4083829b1135 0x115430d89670f1e) (w 0x22a445388a3147e 0x14743f688991156 0x23b414d80f482b7 0x201a07ac929107e)) (q (w 0x5b63f188050836 0x147408885cb01e9 0x308207ac15b01da 0x1ab4421831f12ba) (w 0x5c647887dd1006 0x293c31c8c0d028d 0x155c4b589a10f1e 0x5c407a81410b96)))))) (q (q (q (q (q (w 0x524055815b01da 0x5bc154800f0a3a 0x17c0bb816302ea 0x7f426588808157) (w 0x20ac4478891101a 0x8c443f87eb0f8a 0x4c43e241478a3e 0x58c0558147057a)) (q (w 0x3c02f816f02ea 0x1704407405f8552 0x2254426889d0f8e 0x22ac45488a7113e) (w 0x2a407740ab81da 0xbc40f7847a81df 0xa6c04f41318c9e 0x25544b38294813f))) (q (q (w 0x168422a865d0f4e 0x13cc43a84050e02 0xbbc178875b10b2 0x186c01e414785ba) (w 0x229c45185a1168a 0x229444c88ab1152 0x144421b885a807b 0x1f8c3f28805171e)) (q (w 0x264410414988aa 0x17a0adc8031086 0x186c318405f8632 0xb4a0b8c88f1106) (w 0x8d411b829d024a 0x1d9c5f886e10416 0x496154825d054a 0x1fac40681710029)))) (q (q (q (w 0x49609281719122 0x2fc4370806704a1 0x184c0bc825d054a 0x17c154800f024a) (w 0xaac0aa812482ff 0x1fcc0828832824b 0x1bbc4fa89df11c2 0x6dc14e804d05a6)) (q (w 0x82c11a823702fe 0xa943b38bf10dc2 0x49430980d704ba 0x2e6c154813b056a) (w 0x496007805f0556 0x5fe076835b1139 0x6064898af51221 0x602033c06702f1))) (q (q (w 0x15542fb83c912e6 0x29ec4204179970a 0x1fc415d83228303 0x1fe43dd87fb0fce) (w 0x196c51f80a9015e 0x29344f38121023e 0x1e6c3c887991326 0x173c49440af8c76)) (q (w 0x186c0574185925e 0x24c42e7892a815f 0x6565bc88ee831b 0x6040c2818d015e) (w 0x35c033816b02f2 0x8d411b804d12be 0x1b842cf820b0b66 0x974152876717e2))))) (q (q (q (q (w 0xaa409d81250f8a 0x3c02f82ab1736 0x5c459a89d080cf 0x6a427b874712aa) (w 0x4960f486e0815f 0x4ec0aa8a37015d 0x8d45f88124815f 0x184c0dc825d054a)) (q (w 0xaf4328851f015e 0x3c1558b9b0552 0x2be02f80670d0a 0x17d4092c3b10aa5) (w 0x2fc4370820b17ca 0x97415282350472 0x1a1405787c50372 0x17c00782a900ce))) (q (q (w 0x2be2a0876680cf 0x17da033c31900cd 0xe1c28088530a92 0xaf456c86510b7e) (w 0x1b840f482350d0a 0x5d40b782a9054a 0x5c612e8bf102c6 0x2a9c429847915ad)) (q (w 0x218c2a483330676 0x5e65f885010bee 0x2d1422a82e70fc5 0x20541738898830b) (w 0x5e43294185830a 0x6e42df85b30d0a 0xa943708a8d15b2 0x2fc40ba816f0552)))) (q (q (q (w 0x35c00a817104ba 0x17c033800f02c6 0x13fc052869480bf 0x1a41528067872e) (w 0x1a612782550a3a 0x1a4052c131028d 0x1a65cd851d04aa 0xbc409882a900cd)) (q (w 0x2e6c0348a21063a 0x19e02082ab0a3a 0x147c53381d317ed 0xaf40dc8a8b0d0a) (w 0x10144e1875a80d3 0x17545cd8a510206 0xa940e6823d049e 0x19c179831d0556))) (q (q (w 0x10402f80690a3a 0x172c2024067801e 0x95415285d504f6 0x14dc04f4131849e) (w 0x15c428e80ab01a2 0x8c415280f8813f 0x4c2055c24f04aa 0x1b320a3c0ab0556)) (q (w 0x5c61cb81118222 0x3440318b1500ed 0x5fc35f8b9b013e 0x165c588864d0ae2) (w 0x81c10a851d02e2 0x81c5098b9b02fe 0x288418e830d0556 0x2ac0984077828e)))))))) (q (q (q (q (q (q (q (w 0x172c48a86e0813f 0xe4c202823101a3 0xc0c15582a903ce 0x1dc0a38a21063a) (w 0x17c007804100ce 0x28bc16d802a80cf 0x2b5400780150aee 0x270a03bc05f00ce)) (q (w 0x1c04202885908aa 0xa942ea875b14a2 0x93c12a823d0206 0x1dc12a80a50207) (w 0x28ba03bc00f0a3a 0x1dc03485770996 0x19c02f800f15aa 0x98417b40778556))) (q (q (w 0xa9400a8bed0056 0x1474081402b839a 0xbcc155802b00d2 0x19c02f800f00ee) (w 0x79c03480a48057 0xbc415582a90522 0x17c007802b063a 0xac04f87c48057)) (q (w 0x165a034c2ab001e 0x22a401e80650c9a 0x3b433e88991156 0x434082403d8a3a) (w 0x13403788431202 0xa6c49988f11006 0x4441cb85cb1622 0x11540b640658a3a)))) (q (q (q (w 0xc7a03bc65f168a 0x1e9c4b589550b96 0x142424980770f42 0x81c01e8065088e) (w 0x3d2032c2dd042a 0x2bd41cb8b1100de 0x24ac49489270282 0x854103803d00ca)) (q (w 0x101201ec2dd061a 0xaa4155839301a2 0x194181803c80cb 0x3c01587c500ce) (w 0x1a4155831d1442 0x2f9411a403d80be 0xf411881b90d0a 0xac3e280690552))) (q (q (w 0x28844b0402b801e 0xf6154829104ba 0x1f1410a82071759 0x67c13185ab063a) (w 0x3c02f802b007a 0x17e5d083968057 0x5ac31e8be9101d 0x227445184a70aae)) (q (w 0x19609d88ab114e 0x2072033c5cb0e35 0x25cc3db897d02d6 0x4ec2ab8017107a) (w 0x25c2034cb9b170a 0x189431181f91606 0x24d44938405121e 0x25bc034886d11b6))))) (q (q (q (q (w 0x3b45cd813b170a 0x1792032cb9b00ca 0x3044e185a100ea 0x2e8435e877d114a) (w 0x155c31e879b0f2e 0x1fb451f87c7168a 0x226445588a71146 0x3ec59c406981da)) (q (w 0x37422381850c5a 0x1d6033855700fa 0x1ffc40e8099107d 0x229a03bc8ed1146) (w 0x1d404cc8f102b6 0x26843d08a4f00ee 0x58c0bb806912d6 0xaac154806502de))) (q (q (w 0x4ec5c88ba1054a 0x203a032c02b00be 0x1a6455889d0f6e 0xa8c53482e50171) (w 0xaac15482310c1a 0x1a140dc823503ea 0x1f145d0831b00ca 0x196015800f1722)) (q (w 0x1f1c59c825b17fd 0x28d43a283d7149a 0x1f0c44d849909ee 0x27e5d088a50b42) (w 0xb7459c8c030bc9 0x1e5c18e8a4d0efa 0x270c31e823d0f22 0x22ac33e85570b42)))) (q (q (q (w 0x2e84452826f114e 0x26ba052c0ed1146 0xaa44cc880f1442 0x2140a5803f04b6) (w 0x29444e809f028a 0x1943e288a30aae 0x1fb445388ab0cfa 0xac5c880ed04de)) (q (w 0x81c36d403f801e 0x288418e82350552 0x3b401f80ab0372 0x3c0158b910f8a) (w 0x7e40c7403f80ca 0x24544b88b0100a2 0x158c2b0886511a6 0x18f403380170c4a))) (q (q (w 0x2fec15282a916fe 0x2e445cd896b0f1e 0x24aa042c03f0056 0x2e6c01f80850e36) (w 0x1e543e18900810b 0xac0428935121e 0xdba042cb9b007e 0x18c22b8a2105be)) (q (w 0x2c5412d82a91332 0x2f0c028409f8a6e 0x19c052c9150baa 0x27c5cd82a50552) (w 0x1d0c00787c5002e 0x24aa04fcb9b12d6 0x2e44032809f00ce 0x2145cd803f0056)))))) (q (q (q (q (q (w 0xff45108404813f 0x1d543ee825b0552 0x27c401890f029e 0xac5c887c5010a) (w 0xc2042c065001e 0xbb402881db03f2 0x234c48a88a3103a 0x1584312862310ca)) (q (w 0x18f431d80670ac6 0x1e3c5fd82a50552 0xac5c8896b0f42 0x1d40a04031807e) (w 0x25ac3d08ba10062 0x2140158b91007e 0xc403a892a8063 0x2e444b587a11742))) (q (q (w 0xc6042803f0056 0x1d615482a50149 0x1f428683c90c59 0x1d42ab8067088e) (w 0x2e1203ac00f0f8a 0x23d4403883d08aa 0x2e445d0803100ea 0x21401f80650056)) (q (w 0x26fc2d280788063 0x18f4312862303f2 0xa9415486a700a2 0x25ac3d0878f1042) (w 0x247446d886d007e 0x24b44538927126a 0x11540158b911742 0xfe01888f11006)))) (q (q (q (w 0x14403ac3031489 0x247401f82a50552 0x3c5c887c50062 0xc72018c0650056) (w 0xfe05581b90daa 0xfc02f82ab0061 0x2e443e28ba100ca 0x35a018c02b001e)) (q (w 0x76c40c405f80de 0x28dc03482bf1226 0x1964b587a11736 0x1a644c8a3f0881) (w 0x1e65c28555173d 0x6143c1821f0cc1 0x58c215807904de 0x26843d08a4f00ca))) (q (q (w 0x97409d805f12d6 0x82c11b876b009a 0xaa437087670b3e 0x17e12e8bf1054a) (w 0x2b3405781cb1775 0x239c08e883880cb 0xfdc1e4806912e6 0x18642aa86150bee)) (q (w 0x2e6c09d8b7f170a 0x35c14e8a051466 0x17c1e8815502de 0x8dc0268bef0ea2) (w 0x97403284870416 0x22942e788a280bf 0x20742e7881e80d3 0x1e0c037818080f3))))) (q (q (q (q (w 0x28dc0ed87ab1326 0x21603c818d009a 0x27e47e85cf11fd 0x76c0c081090f55) (w 0x1e404284a302c6 0x27c09d818d009a 0x242c24f89be80f3 0x13ec23888cd10be)) (q (w 0x17dc30a83c907ee 0x18ec2aa86190c46 0x25543a189bb0c7a 0x1b144a48a65149a) (w 0x2e6c4d880e30d86 0x1e40aa816f0302 0x4ec14e8069013e 0x17c10a818d063a))) (q (q (w 0x82c5f78237009a 0x1940fc84870b3e 0x2343e2825d0f86 0xc45d0800f0ea2) (w 0x1294151405f8056 0x9740dc823914d2 0x6e411a8a8b0312 0x17c5c887c504ba)) (q (w 0xaac0158031001e 0xc618186948057 0x26dc36c80010359 0x2b9a000c1830d5e) (w 0x6fc00085210a4a 0xb0c11681ff0512 0x1bac0ef85d9022e 0x1b0c36389f10eca)))) (q (q (q (w 0xaa000c0e30ba2 0x3c3e2405f97a6 0x205c44e400f80be 0x3b445388a30fda) (w 0xa3c00b890e80cb 0x1945cd81550056 0x4ec0b182ab02be 0x265c3eb406980be)) (q (w 0x101437082950d2a 0x1a203cc5e30e02 0x3c0158079072e 0x4ec15482ab054a) (w 0x219c18d815f02c6 0x3b403340698056 0x101414a845500f3 0x291c38088590db6))) (q (q (w 0xa9415582a900d2 0x1a6007805f0056 0x1940b58a610089 0x1dca022c2ab0276) (w 0x110c29f8097001a 0x1d645be80bf0182 0x1e3c0fc86bd1472 0xaa431e80510f36)) (q (w 0x28fc13787c7054a 0x5d40bb880f0fda 0x14442ab804502de 0x227c42688a3114a) (w 0x228444c88a9114e 0x86402f802b01da 0xe5c09d8069001e 0x1a540778700801b))))))) (q (q (q (q (q (q (w 0x1da022c70310b2 0x1f62028c09900ce 0x279c00b806709a2 0x1dfa00bcb9b1342) (w 0x2b6c30f8973079a 0x243c3ee855d0abe 0x2e1400b89271266 0x2e6c502895516fe)) (q (w 0x1140fc805102d6 0x2684527813b1736 0x13c612834c802f 0x117c42d80a70146) (w 0x297c2888b8f0f06 0x20d440a87cf0fea 0x18e40a4861911e6 0x9bc03e893d127e))) (q (q (w 0x26403b80510aae 0xc6400b816f02ee 0x2d2c15282ab0552 0x26845028a4f12aa) (w 0x17c0158397001a 0xac643813b00d2 0x1b6a006c02b10ce 0x291c15282a900f2)) (q (w 0x1161558700802f 0x216414a801708aa 0xa9452382a9080a 0x3c02f802b001a) (w 0x10a45f88bf4801b 0xac006800f04ba 0xdc1548042801b 0x5e15282f5063a)))) (q (q (q (w 0x131c183821d0639 0x10e18285b8806f 0x219c28f82a90461 0xac0068c87001e) (w 0x8e400f8192809f 0xa943708a8b0aa6 0x14ac007825d0372 0x219c0fb82a90a3e)) (q (w 0x34643804f0d0a 0x7a40d7400d8056 0xae50f882e801f 0x13e38b85cb0e09) (w 0x22ca028c115105d 0x173c45e405f836a 0xffc5da40659176 0xd041cf8b5280d3))) (q (q (w 0x1de5b183bd0672 0x1e619f83dd0231 0x22f203ec5b3090d 0xb12042c8c3190e) (w 0x25ec161408d8252 0x20fc2e788408133 0x12e0be804a814b 0xe8203cc079070d)) (q (w 0x19443268c630036 0x2ae0db86850f86 0x25405b806b07d9 0x25426a8b2e815f) (w 0x1ac4e488b08173 0x13144f6809508c6 0xf141ed838680d7 0xb3c1518025078e))))) (q (q (q (q (w 0x210427088ee81a3 0x28342d0876281bb 0x3be512867b0cee 0xf9c2a18a610e6d) (w 0x3d604a84d515e6 0x2d0207dc1bb17d5 0xb9c10d41038c92 0x374404862f144a)) (q (w 0x416422882d17aa 0xfe401b847701dd 0x41425c816f054a 0x20fc42285570a22) (w 0x37426a882d1086 0x3be057809517aa 0x18bc51282e700b5 0x22645ea8677102a))) (q (q (w 0xf245678a2480b7 0x2e42858037088e 0x16c25c816f054a 0x23b444c88f103be) (w 0x135407a80ef09c2 0x37453b88eb000e 0x2bc04a803317aa 0x40c28f80fb0206)) (q (w 0x40c631400797aa 0x2ac003801d0036 0x10d4240400789aa 0x132a019c67b085e) (w 0x3a003c00709aa 0x3e11c823b039a 0xdfa003c00700d5 0x1d74458405b89c2)))) (q (q (q (w 0x1ae26289ed08c6 0x16c4ef40ab8206 0x1df45e3405b800e 0x259c1ba87970712) (w 0x19dc26a8447156e 0x2be2ab85a10cf6 0x2e619383290779 0x19dc2d0846f0afd)) (q (w 0x12f452f40dd8cf6 0x190c618819d042a 0x186c05740ef896e 0x1c5c3a087050e26) (w 0x10e406e40af93c2 0x141c01989770792 0x2bc30d85570a22 0x277c3a087050e26))) (q (q (w 0x25426a89e10e2e 0x1474317829b000e 0xcc4a240af8156 0x168432d85570a22) (w 0x1d0438287130c36 0x19dc4f0871713be 0x1474317829b000e 0x1ac05784930156)) (q (w 0x1cdc29585448067 0x2ac1b985448157 0x11e44c88389070a 0x19345b384fd077a) (w 0x13543a6862f1682 0xcc04a83e7000e 0x135421d850a8067 0xce019806a8157)))))) (q (q (q (q (q (w 0x2be295852d0be1 0x2ae02d80ab0129 0xef419383511455 0x1c26a8a6308f2) (w 0x25425984b50066 0x792055c06b0156 0x37633d867f1336 0x1c0c38ae10a99)) (q (w 0x193428f803307ce 0x37207ac0950156 0x240d2824703be 0x1c5c43e88d9112e) (w 0x3d4545855b11c6 0xfa41f383c9000e 0x16c31780ab012a 0x2632686510066))) (q (q (w 0x1354004843b0a11 0x254531809500b6 0x4cc0968a2a8013 0x1414259868508fa) (w 0x16c00384d50012 0x25405583db07c2 0x1ae081800980d6 0x2e2c3ae81910105)) (q (w 0x22c451481630a12 0x25426a83e707b6 0x13142ff80ab000e 0x1e019805b00d6) (w 0x20542b5803f1195 0x27e435185a10982 0x239447888ef167a 0x14141f388b11452)))) (q (q (q (w 0x191c325863f000e 0x1ac26285ff1682 0x25401980ab0012 0x26613888e800f) (w 0x2fc06080971631 0x1a3434389348067 0x1fe43328838807f 0x2cc487405b887e)) (q (w 0x20e34688be80d7 0x8e2028c0511169 0x1a4445f409584be 0x2ae346892c812f) (w 0x1a52059c68d1201 0x1a3442140dd8d1e 0x4ec52b805a81eb 0x4160b58a568207))) (q (q (w 0x244a084c6871185 0xddc513406b80d6 0x45617a87b8821b 0x235208bc0070b11) (w 0x1c0904119800e 0x48600384fa823b 0x47a096c00709ed 0x1c08d411f800e)) (q (w 0x48e00381228237 0x11b2098c00708e5 0x1c27c4133800e 0x51e00384f48283) (w 0x11120a4c0070885 0x1c220415b800e 0x5b6003847482bf 0x25c20b8c0070d95))))) (q (q (q (q (w 0x1c2684179800e 0x5fe0038af482fb 0x25aa0c0c007171d 0x1c36e4183800e) (w 0x6360038a04830b 0x26820c8c0070d91 0x1c3404193800e 0x6b600387ac8353)) (q (w 0x520d9c00710d5 0x1c4b94015800e 0x6fe0038980836b 0x26a20e0c00718d1) (w 0x1c52d41c3800e 0x72e00386a8838b 0x1f120e8c0071779 0x1c59841d3800e))) (q (q (w 0x79600386c083b7 0x89a0f3c0070d65 0x1c2e241f5800e 0x7f6003846a83ef) (w 0x37a063c007018d 0x1c02b40df800e 0x1ce003807280af 0x442009c0070025)) (q (w 0x1c0334111800e 0x806003832a80cf 0x32101c0071709 0x1c5f0400d800e) (w 0x16cc2cd85f4800f 0x836069811e8413 0x1982107c9930309 0x77c0d641e383c6)))) (q (q (q (w 0x84e0b280ca835b 0x230210bc86f1439 0x27bc1bc83f7073a 0x1dd4228814b052e) (w 0xa8c02e81c90fde 0x19e40f682cb1162 0x204424d80cd0a6a 0x52e07588b301ca)) (q (w 0x230c46081e70e89 0x114417d8379025a 0x1ec0e487ef0eea 0xb5415182dd00ba) (w 0x1fba03dc49b0cf2 0x7261bc845100ba 0x193c03d82851182 0x39440880cd0a6a))) (q (q (w 0x1ee0a580eb1166 0x4ec0a684570f91 0x52c03d88b08297 0x1ee4fd80e51022) (w 0x21e40a6c1b71329 0x19e403d80c7025e 0xa5c007407b93f6 0x167c0458670825f)) (q (w 0x230c4e084e9078e 0x19f433c89c30aae 0x3b44498651117a 0xfdc51c815e8117) (w 0x147c31e839d0f1e 0x86e54185530aaa 0xa8c011808b1176 0x22c422a89fb0152))))))))) (q (q (q (q (q (q (q (q (w 0xa5c5688293117e 0x3c11e825f0186 0x22e412882390216 0x2a244ca882f0cf2) (w 0x224c328805d0fde 0x41c459408b81da 0x1e3c1398a390116 0x22fc2ab863d0472)) (q (w 0x1fbc0548a890cf2 0x432045c82f00ba 0x2b6c01680290112 0x30405f858701c2) (w 0x1af45878a650f1e 0x1cc439687291472 0x19e41ff810709ba 0xa60a180a90cfa))) (q (q (w 0x194456884e905a1 0x97c3e480291166 0x22c11d823903aa 0xa5c37288c10a22) (w 0x214445b8199033a 0x1d4445d88bd115a 0x3b44498a89132a 0x3c417805d0fde)) (q (w 0x2a2407688931172 0xa602e87ef08aa 0x62413f806d001d 0x1ec4544402d8546) (w 0xb45dc89b48113 0xa5c10d402d8546 0x8c0f7800f0052 0x28433c8bb90036)))) (q (q (q (w 0x3b44498a89005a 0x11444fd88b9115e 0x224458805d0fde 0x50c3f74029916a) (w 0xa62728028805b 0x2a2445780f70545 0x22e51d86a68113 0x2ee2060c0290d09)) (q (w 0xa7454480c1059a 0x224c04488af136a 0x186c045408981da 0x2304461815f0117) (w 0x19e43258645150e 0x22405080ed1126 0x17602e87ef08aa 0x1a12044c08b0441))) (q (q (w 0xa601488b100ba 0x13ac1df405d8a6a 0x224c02e802901d6 0xa2045c8b301da) (w 0x21e4063805d077e 0x722060c679116a 0x27ec07288110296 0x21e406380c1019a)) (q (w 0xa407688930cf2 0x722060c8b50116 0x39440886fb0276 0x3b444980cd13f6) (w 0x22d4045805d0052 0x17401480c114ba 0x1a1415e80d08183 0x4e44fd808b08ce))))) (q (q (q (q (w 0x3b4449805d09ce 0xa459d80c10052 0xa1440982168183 0x34607688930cce) (w 0x1d44531807b1169 0xa1433387811026 0x224c325808b08ce 0x304460802901da)) (q (w 0x34409c407b80ba 0x2304276807b14ba 0xa602e80290182 0x1a9a02ec0c71169) (w 0xa4458407b8c36 0x22e1ff81168053 0x30607180d513a5 0x1562063c4e514dd))) (q (q (w 0x25c45a40d1800a 0x66c0cf8774812f 0x6ac03b40f78342 0x2e45058c41163e) (w 0x12dc1f380af018e 0x42453780831322 0x16bc5b08b62821b 0x282c26184b7021a)) (q (w 0x31c05c81091322 0x20c53783e7015e 0x45e0e68272821b 0x42204bca23012d) (w 0x7ec09cc0c714c2 0x43408480c70106 0x29bc57989fa8297 0x22e445783448313)))) (q (q (q (w 0x6260c480828337 0x20a03cc0790105 0x4340848383152e 0x1e4041c1890652) (w 0x4e40a581091172 0x25a03cc1890652 0x20c1c3409787ce 0x62409c8343067e)) (q (w 0xedc2f684aa8107 0xca431f86410a3e 0x1e608480790312 0x6861ff80d907dd) (w 0xfbc40880e316b9 0xd1c45983ff0342 0x230444980791316 0xdd409c810d088e))) (q (q (w 0x18fc04181890652 0x31c08486451162 0x29ba03cc0f714de 0x66a04bc083012e) (w 0x298a063c1090986 0x20c04b80c700f2 0x318a03cc14b14de 0x15408f40838046)) (q (w 0x31e22881b4812f 0x3de30287870319 0x42622a80a902bd 0x412086c5c70471) (w 0xfac2fa410585e6 0x1c8c16480ce8273 0x52e24c812c819f 0x4c20afc6450cdd)))))) (q (q (q (q (q (w 0x1d843b641898936 0x5a4067419b8c8a 0x5a60c18984819f 0x9920d0c4ed1741) (w 0x4820d5c31d039a 0x292c08341c988a2 0x622083c4510242 0x186c0e840d981b2)) (q (w 0xba4175869a8313 0x85e0db871683a3 0x22d210dc5110381 0xacc551421d943e) (w 0x1d9a10fc079164e 0x64a111c1970b7a 0x2a3a112c6890b96 0x1a0c12781e905e2))) (q (q (w 0x89c15484c8844f 0x19041c34241854a 0x73c4e742458c86 0x94c4394247974e) (w 0x3de28880f68493 0xae015821d1071 0x41a125ca931215 0x130c1c3424d8792)) (q (w 0xa40c94251896e 0x2f5447b425380f2 0x5fc0548089155a 0x244448987f911ce) (w 0x2e6c4e380731072 0x52039cb270226 0x1cc020c04101ae 0xea044c227050a)))) (q (q (q (w 0x2cdc440887f0926 0x13a451c8733131a 0x18f438c878f0c32 0x222422e85110aae) (w 0x21ec3f5888d1116 0x544418849111e 0x20a201dc1130d06 0x1dc431c85830c3e)) (q (w 0x1e3c58780a70146 0x60c0d481b30eee 0x243c486824b1296 0x20e448389110ff2) (w 0xec4e38013119a 0x2aa4066813b17ee 0x87c2cf80170a3e 0xa740cd80bd061e))) (q (q (w 0x44c178819704ea 0x1a0c14282b3044e 0x1ec5728af08077 0x1fe447b88e707fe) (w 0x28e59389111226 0x15c4c480090231 0x1c245cd8a370146 0x9d4593808909d6)) (q (w 0x261138113050a 0x2f41878127002d 0x2401d86830566 0xaa44394009850a) (w 0x2413f82f504ae 0x24640f7879e802f 0x1e3c4c686050a22 0x117448a82910c76))))) (q (q (q (q (w 0x14ac296854d00ae 0x3e434a84f30e02 0xaac15488730d9e 0xa1413a8b27053a) (w 0x2600b800904fe 0x2fc200bc68f00ad 0x41440d403b84ba 0x70c03382410c62)) (q (w 0x274448a803b123a 0x117427989230522 0x1b944a8868f00ae 0x14ac29689090ffa) (w 0xaac294852f033e 0xb5201dc2a9054a 0x89c5f981af062e 0x22615482a50d06))) (q (q (w 0xa9434a80170521 0x17ec03940a38552 0xa941da81ab024e 0xbc434182d50552) (w 0x2401d80890146 0x160c3b2819080e7 0x1cc488841f0a1e 0x2ab44e381d500d6)) (q (w 0x6ac0938013121a 0x7b415482a5076a 0x28c34182f105aa 0x1ae004803b0112) (w 0xc4c0af8bf90229 0xed40d581270416 0xbc416a82a9054a 0xec04480a30d06)))) (q (q (q (w 0x2840d940738012 0x1a0c20f85470cce 0x244430d8168814f 0x17cc3b38555014e) (w 0x2ab4039891300d6 0x82c06680131072 0x271c09d81ed040a 0x1a0c16a81ab024e)) (q (w 0xed404480a305e2 0xaa400482a50076 0x4c0398b268027 0x1e74190815e8027) (w 0x220c3f5804108ba 0x4ec0938013002a 0xbc416a820b0356 0xec1da80890146))) (q (q (w 0x2415582a50552 0x1a3c08c40098d06 0x291c20740138c32 0x2e6c009813b0206) (w 0x124c152815d0556 0x2954154866b0cde 0xc5c37040138d06 0xec27484cc8077)) (q (w 0xc1418383010552 0x13c0e240138026 0x2fdc20284c90e02 0x97412d82ab030e) (w 0x1b840d180f9047a 0x167c29682a5000a 0x80201dc0130552 0x16dc1cb868f1736))))))) (q (q (q (q (q (q (w 0x2aec15581b70b7a 0x24009803b155e 0xee4b4812c8027 0x2c540318b6914ad) (w 0x10609d82ab0a6e 0x1140a284ed0e05 0x4ec15482a500ea 0x2162022c1d30082)) (q (w 0xa542e58179089e 0x3b424c84050462 0x1b6c43a803d01f2 0x74c15482a500ea) (w 0x2dbc42c403d808a 0x264c076870301c6 0x1c0422e812d0e9e 0x21d424c82ab09da))) (q (q (w 0x11415282a90db6 0x240e98013164e 0x18e0048100809f 0x10040c786b90135) (w 0x2df405f86230c4a 0x1fb451f86a70212 0xf41fe81670f8e 0x213444f81f901e6)) (q (w 0x255451c874f0d7a 0x4b43a188990e8e 0x43c02288ab0932 0xa740e881e6807b) (w 0x229c08686930612 0x35c02680110072 0x28fc5e281490236 0x67c0ce86830fda)))) (q (q (q (w 0x43c4268895113e 0x100445482ab01aa 0x354564813107fe 0x264c3a2803d101e) (w 0x1d1c4aa8a390e9e 0x4b43a187331132 0x13c455849900c6 0x74c0098b27008a)) (q (w 0x1d443d140118012 0x8dc0dc829d03d6 0x67c0ce8683021a 0x78c4534039849e) (w 0x4ac18e82b105ba 0x188c31285550072 0x1ec353863d1152 0x4441682ab0fda))) (q (q (w 0x1d1c52689551132 0x1264031812d0e8a 0x2c9c4558895109a 0x13c1278013008a) (w 0x2002008c00903a6 0x1e8424c880517b6 0x60c390845d129a 0xe456c83970222)) (q (w 0x6e410581eb0556 0x4c593810d046e 0xf6127819f033a 0x113c52789b11069) (w 0x18e07681790326 0xaac4d88b9b0075 0x167428e86970077 0x6e411983970772))))) (q (q (q (q (w 0x2a02035c04d0d06 0x1ac11a81eb0076 0xee026824f00c6 0x17d41048abb0149) (w 0x18e34183b30772 0x8242fa8abb0329 0x4b41ba83c9089e 0x29943a185b10282)) (q (w 0x18c4d886c31292 0xd2031c04d0d06 0x64c22e8a4f1362 0x2c9c01d806302f2) (w 0x134276824f0026 0x24d201ac0ed007a 0x1d0c0be812102f6 0x25245d8872112aa))) (q (q (w 0x10ac1fe81670d8a 0x2401a8499146e 0x13b41278013164e 0x3b401e804d08ce) (w 0x1d44f580348077 0x11402780110076 0x240e9801308ce 0xd6274889a8023)) (q (w 0x5e42e483b30a75 0x7ac18e88ff0276 0x43411a86a1040e 0x67455d81b90556) (w 0x19a01dc24f033e 0x1d9c15589010d42 0xf647e824f155e 0x1d440c487a31205)))) (q (q (q (w 0x2b6403e859f013e 0xa7435080671202 0x93c0cf86830556 0xf401d88fd120a) (w 0xaa444d80ed0076 0x4ec03a80408077 0x2c9c274803a807b 0x240201dc0090026)) (q (w 0x303c2fa850f03b6 0xecc1dd89051136 0x67c0868abb09d2 0x8d40f581d5033a) (w 0x2402020c1b9049e 0x64c112809f00fa 0x104274890511fa 0x4c0088b270076))) (q (q (w 0x11652782190012 0x22ac412820d108d 0x1fdc054811c809f 0xf427483d911ca) (w 0x2402280130556 0x44201ec2190022 0x82c0f58ad9072e 0x13408682370072)) (q (w 0x10415586a1007a 0x4c0088b270076 0x67c0ce82190012 0x4401a4013849e) (w 0x4c07682190012 0x172c5cd82028027 0x6e401ac90b1296 0x3b41278207046a)))))) (q (q (q (q (q (w 0x243c5518009113a 0xd201cc2ab0026 0x5c201ac89d01da 0x24342e488e70152) (w 0x13409581eb1072 0xd40dc810d046a 0x1fe401c831d0276 0x674551890f0556)) (q (w 0x2274076824f033e 0x2a7201ac0090026 0x105463e4039849e 0x87c182830b0b7a) (w 0x17d201dc683164e 0xd401c824f0766 0x10610789b0807b 0xc74486813b0b9e))) (q (q (w 0x2aec10a85b31216 0x2444e80ed007a 0xec47b8039009a 0x4c467803509d2) (w 0x13b441c4035849e 0x7ca009c013006a 0xf8a01ac0130552 0xaa410c801109d2)) (q (w 0x4601a8013054a 0x4e50880a911cd 0x15a01ac3fd1031 0xd201cc83914da) (w 0x2a4003805b027a 0x29fc27488f711ce 0x173408987f9113a 0xe4487836103a6)))) (q (q (q (w 0x240e98aa300ae 0x2062003c01109da 0x4f41548c3b0062 0x13b401c813b00b6) (w 0x1fe4003800903a6 0x28a018c0110226 0x23c31340358022 0x2e6c47383ab0152)) (q (w 0x2ab448585b30bea 0x98c01d81930ba6 0x1b145278a33006a 0x29fc27488f70026) (w 0x1c0e984ed0072 0x1fe4004889d119e 0x5c01880110226 0x1e008800903a6))) (q (q (w 0x1a008c01703a5 0x408f4013854a 0x1394003400181c6 0xa433c82a5001a) (w 0x5e2728008800f 0xc61e3839b0789 0x101201aca330319 0xaa415280430d1a)) (q (w 0x34551803f02ee 0x24c08488f08077 0x200c48d85fb136e 0xf648e88dd0ebe) (w 0xcc2c3838f0b05 0x11545bb83fb0c02 0x28401e893311e2 0xa2413a81a50546))))) (q (q (q (q (w 0x1bac16182c7045a 0x27c43b286bb1466 0x1b0c36286c70486 0x2084356820d01be) (w 0x43c055867502de 0x236c48d88a710da 0x50c02a8c87092e 0x2a8c46e875f1006)) (q (w 0x2852019c91d007e 0x2cc06680ef0c92 0xc7411e866301be 0x200c0a180331406) (w 0x7e4182875f00aa 0x101446e87dd092e 0x2a8c33a891d114e 0xa9400a8c870156))) (q (q (w 0xda019c68d007e 0x318a01bc16f054a 0x884478403d8142 0xf40c086c51466) (w 0x24cc09f875f1006 0x229c46e87dd042e 0xdc3468821123a 0xcc53088670166)) (q (w 0x162019c03f1546 0x219c25e866d0a06 0x28241528c8714c2 0x1014182831d1406) (w 0x58c152891d11ba 0x3d4346803f1546 0xec00680070066 0x15b45cf40338552)))) (q (q (q (w 0x198c000823d0a62 0x1f84498890500aa 0x2e8432486871156 0x29ac59385fb06da) (w 0x16cc15288748003 0xde1f3831b0bea 0x2b9c3008b7711e9 0xb1c11e85f50b3e)) (q (w 0xdc49886d70bb2 0x1b1c4f887650dd6 0x154069804f0d86 0x1f8449b8807104a) (w 0x29ac00086871156 0x5dc0ba816f02c6 0x2c9c1f386850276 0xa9434388748003))) (q (q (w 0x142c1d38263006f 0xf9c05c800113b6 0x340198007164e 0x2cfa000c007002a) (w 0x24da01dc1bd06c6 0x2c9c006403d8d0e 0x615480008087 0xf7a022c5ed00e1)) (q (w 0x1fe43e988e700aa 0x1141e383470d1e 0x147c00a8b9b070e 0x28c11181c707ba) (w 0x4ec155800d10ce 0x540aa803902d6 0x1a5201cca61190e 0xa9401c82630022)))))))) (q (q (q (q (q (w 0x29d405140118552 0xa9406e40118022 0x12201cc2a914ea 0xc140e3813907ba) (w 0x4405182630b7a 0xcc0008c87000e 0xf0c12286848023 0xfe40b18a788093)) (q (w 0x13e12883b70a16 0x142c1fc81290089 0xdac505856d0546 0x2f8c024804f10a6) (w 0x16f42dd8873000a 0x219c28f8b9f0bea 0xaa415283e7015e 0x1c9c0fd8464800b))) (q (q (w 0x1418d8a0300a6 0x161f380af0ebe 0x14c28581fb1415 0x1161f380af1406) (w 0x441f380b90009 0x60198001190e 0x1dc23c8aa71321 0x16cc42986850ada)) (q (w 0x2a342fa85490372 0xaa437083e7173e 0x4612e8bf1054a 0x6e428f81250471) (w 0x219c11185e3038e 0x343708011164e 0x9745f882a50552 0x601980010023)))) (q (q (q (w 0x4019c4e50025 0x4004800c8003 0x2f4c01f40099546 0x242728001001a) (w 0x40ac80428013 0x44004403f8012 0x68c2d780048023 0x432282b30eda)) (q (w 0xaa4152803f0012 0xe8a002c0110632 0x201c48288f500aa 0x298c32886870fc2) (w 0x29ac0ba81770276 0x1401e800d02c6 0x1c01f8011002a 0x112002c00d0002))) (q (q (w 0xdc15280390346 0x3400282a90b56 0x400b80090002 0x192c0198684800b) (w 0x1bea000c001000a 0x1f2434c814f0b52 0x1a445940058276 0x22f445d88b11182)) (q (w 0x360c687870013 0x22f445d80f71181 0x113c096401180f2 0x20bc09f87c8802f) (w 0x4c03c40339022 0xde27689dc8027 0x52a01cc0bb0439 0x4c02e403d8d16))))) (q (w 0xfe27686b08027 0x7f2021c1a301a1 0xa40084045828a 0x126014834a8023) (w 0x42027c64d02e5 0x1180ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(1,163425616528745694349412614150),(2,8265006115324231950369),(3,63),(4,111834567592453645356498994),(6,4908922549543368073582707093258290),(7,8412557569709665730702),(8,8929278100444950724658),(9,123160269160495),(10,11677450286),(11,12987084341976316436512),(20,1572927),(21,1008911880251703329),(22,864774693553692689),(24,122059549622414),(25,864778000343892001),(26,188574834999358),(27,96218006151322),(28,1008911871862104089),(29,8486502187384557600935),(30,12987070831177367224352),(31,87421510402183),(32,316945898874683429706256343054),(33,8412526041763293757582),(34,316945899096174978375140761625),(35,76472675437228434505547921),(36,601696894136547213771662549023),(37,304929558669131933395574768967812839014544),(39,1058470171944370350),(40,1008911880251736097),(47,981890282352812125),(50,128658297061487),(60,1572993),(65,1089980523714232455),(66,122058676600938),(67,12765709902292852490266),(69,316947410733069348378386087962),(70,873794545783136407),(74,1085463728604979342),(75,86440483710397902728937489),(76,1589803657770385434),(88,999886538719502471),(96,7084400972809868927003),(97,1026923531391565992),(98,1094503917571063974),(99,316945899096156960128340590617),(100,1094503917638443174),(103,72846193360510994301034649),(108,12765583798203610259485),(109,127008761061545),(112,12765628834200420605963),(125,15503999111),(131,2596433184796258276661797782233110),(133,96218610016398),(139,1080969475564863632),(143,10551816850933027127310),(144,12987084341976047943712),(145,10551816850382935736334),(150,12987084341976316444704),(151,9039931519648803373198),(153,1558296054712647754),(160,12987084341976316379168),(163,12987084341976316444752),(166,1058448728514478215),(173,1540278906820018198),(182,1558295504352788506),(184,38689684790605120855523342),(190,12987016787981636993041),(193,227057741971518),(194,237503102435390),(197,133053390684339),(198,230906032668734),(200,228707009413182),(201,235304079179838),(208,16309379231),(212,233105055924286),(214,38689684993281948769443866),(218,38689684948261897427730464),(223,38689869460746876463071270),(224,38689906390267671071047742),(228,106390194929467234999074841),(229,38689684948264096450986016),(242,4722848401019082522671),(248,9261323997921844707494),(250,38689869460746876731506730),(251,38689684790613918022451238),(265,65287787225962336526409864),(269,316947713149072766363234877502),(290,139105066909899),(291,1139543212648169641),(292,72846193157825370428661928),(294,4239340554573452568101635114606614),(297,28724166766),(306,1026919682966642856),(323,14631469267),(333,9298249016216605442267),(347,8892389110399601385596),(348,1135012665723953243),(350,15772401851),(352,1414163272303001626),(353,1414163272302936090),(355,1414162721943142426),(392,999913478230827143),(427,1058472370967806152),(435,75566534722570091492491406),(451,128657491853515),(458,1126033512673779925),(460,34760011924706101771681818),(462,134156727763131),(464,1053944579131490446),(466,8744783628215627874498),(471,12618090910408166268998),(485,34458075482579291158675474),(490,1693423836421038183),(498,1026937277300359313),(506,111225898279995991663444016),(520,16242155731),(548,626466576841461225469628711106),(550,1080969473349263407),(555,999887088877969543),(596,10738720903),(613,14899962043),(619,129207314809030),(621,2596388616234354967852985130106902),(632,1053944579131293831),(651,194621209395299),(654,16242229475),(655,16242262243),(697,2089335797133173826439968242941962),(726,132505110683753),(748,11142315338119512449038),(756,129207314727054),(775,105564660367513),(789,11946606631),(819,133603213492374),(844,1008911880251637793),(847,15089733908562725388294),(849,1026944424327389378),(853,3547451),(872,8670811983992216232071),(885,3481903),(886,3547439),(892,111063963394207),(893,87971601760391),(919,3514711),(921,3383643),(925,3514715),(934,126458938482893),(936,15705358563),(948,2974049),(951,129207382008018),(964,97868280176775),(983,114362766712991),(988,75565907353110007013163164),(1061,837765749569536142),(1075,16980533470),(1083,1139543212648317098),(1185,122059348320398),(1191,1058467971981254798),(1212,127003861852295),(1215,3481959),(1225,3547423),(1254,995401079087431770),(1255,1139543212648366288),(1277,1572998),(1280,8412728729038447321282),(1284,9335079445720152146073),(1316,127005539819670),(1319,3514655),(1326,96217939001494),(1329,2048225),(1336,1062978720112394410),(1342,9224425981983864504474),(1346,38689205287875585987829785),(1372,129207314808974),(1374,1040453573673074823),(1379,76473782561672416254984396),(1393,3416435),(1401,132506252296327),(1403,1085492868750647490),(1412,4929190102657770195420293478498458),(1415,3481963),(1417,96218677321870),(1419,75566829843454224515113162),(1421,8966135555399117086874),(1425,1040453573673099399),(1437,12886204559),(1441,9224435007326000742524),(1443,67103463612887336456732814),(1444,16616688732437931716369072554770653190),(1445,3449191),(1449,8892393619499203035336),(1469,37782990583552574948458558),(1480,16309272763),(1482,891808944158212231),(1487,132506722246832),(1488,16309379294),(1491,1139543212648169648),(1500,96218677297287),(1508,122059750981767),(1514,1925339),(1552,86441406115155032525709329),(1585,133053390569622),(1590,7084346957107501006992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1428847 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xf0a024c0790091 0x1fba029c943074a 0x1a0c3dc40578392 0x22ca02cc2830526) (w 0x964124405b8572 0x18e0a9845680bb 0x19e24784110921 0x8bc1e2836b16a5)) (q (w 0x2e9c2d7824718da 0x1a645c8877139e 0xe143518a01162d 0x2d1a035c64709ae) (w 0x1bc27683c30622 0x2974046803680e3 0x1bc2784037915e 0x502039c03701d6))) (q (q (w 0x22d417381d50132 0x124c50088c30476 0x250c22483c9004a 0xe1455c85e90ede) (w 0x22bc03c813b00e6 0x33403784ed1172 0x39c40880eb1126 0x17a41d04073806e)) (q (w 0x1bec010c0210046 0x1bc01b80eb00e6 0x23452e403793f6 0x103428e4073915e) (w 0x45c2f78af70b2a 0x8e41d0884b0102 0x1c41e38355004a 0x27ec01b8483090a)))) (q (q (q (w 0x13b445c88af01d6 0x27ea01bc07300de 0x4d409b80eb0042 0x8603784ed006e) (w 0x27ea01bc5d10359 0x22ea002c8b5000a 0x9ca038c8bf0b96 0x1bc5898a710422)) (q (w 0x1cc0f5811680e7 0x1bc27681370102 0x138c035406f8002 0x22fc1fa88ba80e7) (w 0x19341b3407580f2 0x1ee272801280ef 0x1ec03ec06d0029 0x199c44940818052))) (q (q (w 0x6144c9812301c6 0x2262e9802900f2 0x15540308b9f0899 0x134115853f047a) (w 0x23645d85d30052 0x22fc160828b07a9 0xcc46180cf05c2 0x22e403c80611412)) (q (w 0x2342b9813b115e 0x75c34f87570a2e 0x22b445b85fb03ba 0x1bb40c1878f10a2) (w 0x6345a581850d56 0x38c05487ef015a 0x22433388930082 0x13400d85710016))))) (q (q (q (q (w 0x174c4588b3b105e 0x7c06288bb002a 0x22d403c8029003a 0x69c0ff83ca811b) (w 0xb0c1168229058e 0x18434c408f8ba6 0x23c04684ef0127 0x199c44980e30082)) (q (w 0x1bb43558089015a 0x13400a85d3030a 0x22dc01480790bf6 0x22cc59d882f0036) (w 0x7c06288bb1162 0x1060368081003a 0x22ec01485d300f9 0x123c24981ca80fb))) (q (q (w 0x135c1e483850c8e 0x22bc274806b116a 0x1ae03c80291172 0x33408f8a4f04a5) (w 0x20bc014804d00d6 0x7c062807d1676 0x1ca014c041003a 0xa404988af1172)) (q (w 0x7e00f8b3b0082 0x16a014c0771165 0x482020c6490c7e 0xac2c384510ed2) (w 0xfa41ba81df116a 0x224c1d080150792 0x1c5c88b23078e 0x1842a9850f00f2)))) (q (q (q (w 0x31445e89790fde 0x16e00083550376 0x1644460824d0781 0x22f41aa8553018a) (w 0x2a402285c900e2 0x22fc15387ef0056 0x8e4085825f04ca 0x22cc00a81b71772)) (q (w 0x13a4009882f116a 0x1e400384ed09ca 0x4e03080011172 0x1dc45e85c90305) (w 0x48445980cd0e86 0xac228810709b6 0x1c05080b50fde 0x43c45788b900f2))) (q (q (w 0x31a015c001116a 0x1d201cc0790072 0x6942c0853f0bc2 0xbc45d80270a22) (w 0x2c3c01c87ef12f2 0x60c0d4877712fe 0x22d41ba8079000e 0x18400088bf0056)) (q (w 0x11c06182d680d7 0x17c0d8889302ca 0x33407180c10926 0xbc0b68133004e) (w 0x230c3f7873b048a 0xffc5bd80450326 0x1ac45e83851166 0xdd445c8079000e)))))) (q (q (q (q (q (w 0x230445f802b116a 0x318a013c0610002 0x5445e81bb0da2 0x9c2e685c900e2) (w 0xfac1f488bf0056 0xc41e383c50792 0x27ec0098061000e 0x52013c0011182)) (q (w 0x22ec03885d3012a 0x14f42d685808057 0x14440d4897f161e 0x84a018c00100f2) (w 0x3543f78811013a 0x56c0b684470152 0x64c397873b075e 0xd14022c8b307fe))) (q (q (w 0xc445e894f1572 0x1e41f58bc906ea 0x230445888af1172 0x4030802b1176) (w 0xdd40224031800e 0x1e40038bc91572 0x183a022c8c100c2 0xa6c2ca85b7055a)) (q (w 0xeba023c0010c9a 0x11c459844f006a 0xea445a8a850fde 0xd1402283c907d2) (w 0x22bc45c8079129e 0xac28e88c11162 0xc4003800100c2 0xd4c01280190046)))) (q (q (q (w 0x2200cc34706aa 0x318c15182750996 0xac00c819115c6 0x9c1aa80250046) (w 0x4c0308079000e 0x6600088b113f6 0x77c5e4837503e9 0x13c0da88bd0792)) (q (w 0x8407580151126 0x9e4608079000e 0x9c459805f0731 0x9445d851d0056) (w 0x184003834706aa 0x1fbc22880cd1182 0x6d2013c8b10162 0x22fc5ca80150b9a))) (q (q (w 0xf141e483eb00fe 0x1fbc45a8451004e 0x2c401f813b02c2 0x20bc05b84a900c6) (w 0x18403c80070032 0x445889fb0026 0x22cc3a68b088033 0x33401f882f0092)) (q (w 0xe843a88015006e 0x22e403c80070ae2 0x45c88893115e 0x22f2013c2a304ea) (w 0x8c01380319742 0xfa455e83c506a6 0x22c40098061116a 0x6c401d40278002))))) (q (q (q (q (w 0xfa455e8027036e 0x22c40098061116a 0x9d401b40278002 0x2dc01f82a3019a) (w 0x20bc0318810806b 0x2c409d8056808b 0x11e00080790952 0x10404e83950195)) (q (w 0x4840a3813b00a2 0x1fbc05a802f089e 0x20bc02d80390ea2 0x17240c18743008e) (w 0x4c03c80070ae2 0x22e41f283c909de 0x41f588bf115e 0x44fd80130062))) (q (q (w 0x1cec0438084805f 0x22cc41780e30326 0x1e42b883570342 0x2f241ba8b911126) (w 0x1c55e802b06a6 0x4c01783c5004a 0x27ec03088b1004e 0xda018c0190002)) (q (w 0xe8458d8015019a 0xc445e8751070e 0x224c03c8007067e 0x9d45e48abd1722) (w 0xf1401180250546 0x640138013005e 0x44fd80611162 0x12406c80448063)))) (q (q (q (w 0x22cc0c980150e76 0xe0c1c088bd0742 0xac1518031068a 0xdd41a980250046) (w 0xbc55e8bc9078a 0x645c88893004e 0x22e403c80070026 0x27ec03088b1115e)) (q (w 0x403d40138002 0x1422781b48033 0x1e400383e7116a 0x13c2013c3c90002) (w 0x1e401a402b80da 0xb40b8402f8002 0x403c80a1016a 0xdc1708b48805b))) (q (q (w 0x219c13a88c303ca 0xb411f8c630546 0x20bc02a85d90486 0x214445688b7005e) (w 0x6a437580190016 0x1c2e880791126 0x1132016c001117a 0x6c40fb803b004e)) (q (w 0x6401681a50376 0x1c10c85d103be 0x22f444987c900f2 0xac00a402d8002) (w 0x44fd8007005a 0xb605b803e8057 0x406680e3105e 0xc60438b42805f))))))) (q (q (q (q (q (q (w 0x22fc1e48a4900d1 0x5f409082751186 0x1aac3a182c7007a 0x1144018873d0e66) (w 0x55c07f87ef116a 0x4ec078815101fa 0x13b405b84a914ba 0xdd40ea87c900f2)) (q (w 0x2ee42c585930b22 0xe14459802f036e 0xc600089fb1126 0xab401ac2a704c9) (w 0x22e44c98c210fde 0x36c03840378002 0x185c140804300ba 0x5b41fb83ff1182))) (q (q (w 0x20bc01b873d030a 0x164c459802f0062 0x1c1ba83850b22 0x224c3e488b900f2) (w 0x2ee40f5806d0472 0xac00089fb036e 0x62c06480708063 0xd40cc81cf04b2)) (q (w 0x1bfc5278c210fde 0x22e40038275058e 0x1b411c88930f92 0x27ec0db8bb903aa) (w 0x126415b40358002 0x1400b80398926 0x9941398af3116a 0x73400088b900f2)))) (q (q (q (w 0x1f2400380370e9e 0x2ee40f5806d0472 0xac00089fb036e 0xe6446040178062) (w 0x9945d084510072 0x55c12c87ef116a 0xd54078806f02a2 0x1be43d78a5d068e)) (q (w 0x22e427680b70952 0x1b40db82391772 0xe600088b313f6 0x22cc01c8017105d) (w 0x5e018802b0002 0xdc0c280350545 0x842f4882f0046 0x1f2403c8007002e))) (q (q (w 0x1b40db82391772 0x5e015800113f6 0x22e4066802f0051 0x1b400b8001115e) (w 0xac000889313f6 0x8e00c8ba0802f 0xdd41e380250105 0x8c46083ff02da)) (q (w 0x22fc2e681930e76 0xbc00c8079000e 0x8e00088931166 0x5b41ba80271791) (w 0x22ec2e981930e76 0x1c00a801900f2 0x23041ff8893005e 0x7c41e340258002))))) (q (q (q (q (w 0x9e0dd83550d0a 0x8c0138ba10049 0x22cc00380150032 0x7c63140238002) (w 0x2f54011801b003a 0x44fd802b002e 0x5400c82bc802f 0x22c40098017000e)) (q (w 0x1b40a6401b8002 0x4c00b89fb0036 0x20ba00dc0011162 0x3a40758033012e) (w 0x273200ec7c9019a 0x6fc09685730c42 0x22dc0b8843d0866 0x1e40c18743115a))) (q (q (w 0x7e24984030ba2 0x7c00284b90065 0x119c0008007105e 0x1234016882f00aa) (w 0x7d41fb81d903c2 0x9d41ba86090022 0x194400e8a7d00ce 0x2b8c1298a4f0f92)) (q (w 0x14442e880790322 0x27ec28f80fb1176 0x5400c8b911182 0x22c40098017000e) (w 0x16000801b117a 0x2b1c334833f00a5 0x22d44618af30c8a 0x124c02f84a306ea)))) (q (q (q (w 0x394045816d1022 0x154417802d019a 0x22e403c8007009a 0xffc45e85d1115e) (w 0x2e4446088b11166 0x8aa008c0010032 0x22d4579844d0c56 0x22c0b6805f06ea)) (q (w 0x2dc01680cd01ca 0x22f42e88079000e 0x2e4446088b307fe 0x48a00ec0010032) (w 0x3840018091015a 0xa2c008801d105e 0x9d41ff81c10c32 0x144400280091166))) (q (q (w 0x1bb457180fb1176 0x6140c88a4f0e76 0x2e44460851f04a6 0x1c00a85d10032) (w 0x2c42888ad00f2 0x5c15a87c913f6 0x6c45e88b10026 0x191433440058002)) (q (w 0x22c24986571186 0xc2c180910b3e 0x7d40d4837b161e 0x17f407d88bb00ca) (w 0x1e400388c10a3e 0x2c4588851115a 0x445988bd056a 0x12a001c28b0c32)))))) (q (q (q (w 0x108402c8293067e 0x13b40078287083a 0x192c1ce878914c6 0x9d40018b910013) (w 0x75403680011172 0x18640db8bb903d2 0x2e4414280088007 0x2ee40f4806d0002)) (q (w 0x1940064009836e 0xc004851f01f6 0x22e403c80070c32 0x19410d40038002) (w 0x230428f80fb1176 0x445e8079000e 0x1b409780088017 0xc0054009836e))) (q (q (w 0x22cc00488c107fe 0xe00088b11172 0x30843f782a7001d 0xdd45278067019a) (w 0x22ec03281f50326 0x20bc460851f01f6 0x13a401086511722 0x6dc5dc81d50006)) (q (w 0x6c45e800500da 0x27ec00987c9002e 0x1e400388b91162 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h32 h59 h60 h61 h69 h73 h91 h92 h95 h103 h107 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3935,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1094 18),Z2077,Z2932⟩,⟨⟨Z399,Z4024,Z399,Z399⟩,(R u91 Z1265 91),Z2319,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨⟨Z713,Z4129,Z713,Z713⟩,Z1539,Z2470,Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1880 103),(R Z2721 u61 61),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1137,(R u98 Z2152 98),Z2972⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u92 (R u91 Z1375 91) 92),Z2338,Z3328⟩,⟨⟨Z749,Z4151,Z749,Z749⟩,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3691⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z2755,Z3873⟩⟩,⟨⟨⟨Z262,Z3976,Z262,Z262⟩,Z1186,(R Z2193 u59 59),(R u127 Z3152 127)⟩,⟨⟨(R Z590 u28 28),(R Z4076 u32 32),(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1470 u61 61),Z2368,Z3460⟩,⟨Z781,(R u98 Z1740 98),(R Z2619 u59 59),Z3756⟩,⟨(R u18 Z974 18),(R (R u103 Z2007 103) u119 119),Z2800,Z3898⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4000,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1222,Z2262,(R Z3201 u61 61)⟩,⟨⟨Z633,Z4098,Z633,Z633⟩,Z1507,(R u63 Z2401 63),Z3515⟩,⟨Z812,(R u34 Z1810 34),(R u60 Z2664 60),Z3799⟩,⟨Z1039,(R u103 Z2042 103),Z2872,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3940,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u82 Z1108 82),Z2088,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4028,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1293 18),Z2323,(R u63 Z3266 63)⟩,⟨⟨Z721,Z4134,Z721,Z721⟩,Z1545,(R Z2484 u128 128),Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,Z2733,Z3840⟩⟩,⟨⟨⟨Z146,Z3962,Z146,Z146⟩,Z1153,(R u98 Z2160 98),Z2997⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,(R u92 (R u91 Z1425 91) 92),Z2343,Z3337⟩,⟨⟨Z755,Z4155,Z755,Z755⟩,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨Z936,(R u103 Z1985 103),Z2767,Z3877⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3981,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1198,Z2224,(R u127 Z3162 127)⟩,⟨⟨(R u92 Z608 92),Z4083,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1478,Z2374,Z3465⟩,⟨Z788,Z1754,Z2630,Z3761⟩,⟨(R u92 (R u82 Z998 82) 92),Z2011,(R u63 Z2808 63),(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z343,Z4007,Z343,Z343⟩,Z1226,Z2281,(R Z3224 u128 128)⟩,⟨⟨Z654,(R Z4116 u107 107),Z654,Z654⟩,Z1519,(R u127 (R u103 Z2422 103) 127),Z3538⟩,⟨Z816,(R u98 Z1827 98),Z2680,Z3808⟩,⟨Z1051,(R u103 Z2046 103),Z2883,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3946 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),(R (R Z2114 u73 73) u107 107),(R Z2960 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4033,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),Z2328,(R u63 Z3272 63)⟩,⟨⟨Z725,Z4138,Z725,Z725⟩,(R u63 Z1568 63),Z2499,Z3641⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),Z2745,Z3859⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3967,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,Z2172,(R Z3013 u124 124)⟩,⟨⟨Z543,(R (R Z4068 u32 32) u107 107),Z543,Z543⟩,(R u92 Z1437 92),Z2354,Z3375⟩,⟨⟨(R Z771 u95 95),Z4161,(R Z771 u95 95),(R Z771 u95 95)⟩,(R u34 (R Z1729 u2 2) 34),Z2594,Z3724⟩,⟨(R u91 Z951 91),(R u103 Z1991 103),Z2782,Z3882⟩⟩,⟨⟨⟨Z303,(R Z3987 u32 32),Z303,Z303⟩,Z1211,Z2230,(R u127 Z3166 127)⟩,⟨⟨Z620,Z4090,Z620,Z620⟩,Z1493,Z2379,Z3493⟩,⟨Z804,(R u103 Z1778 103),(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2028,(R u63 Z2821 63),Z3908⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4011,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1231,(R Z2299 u61 61),Z3228⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z4120 u107 107),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1528,Z2448,Z3553⟩,⟨Z820,(R u98 Z1838 98),Z2700,Z3820⟩,⟨(R Z1070 u69 69),Z2054,(R (R Z2906 u119 119) u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R u34 Z2125 34),Z2965⟩,⟨⟨Z472,(R Z4054 u107 107),Z472,Z472⟩,(R u82 Z1332 82),Z2332,Z3321⟩,⟨⟨Z736,Z4144,Z736,Z736⟩,(R u92 Z1644 92),Z2525,Z3651⟩,⟨(R u82 Z907 82),Z1929,(R Z2749 u119 119),Z3863⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3972,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),Z2181,(R u60 (R (R Z3093 u28 28) u59 59) 60)⟩,⟨⟨(R (R Z560 u73 73) u107 107),(R Z4072 u32 32),(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,Z1449,Z2359,Z3418⟩,⟨(R Z776 u95 95),(R u98 Z1735 98),Z2604,Z3738⟩,⟨(R u91 Z961 91),(R u103 Z1999 103),Z2789,Z3886⟩⟩,⟨⟨⟨Z317,(R Z3996 u107 107),Z317,Z317⟩,Z1215,(R u60 Z2239 60),Z3197⟩,⟨⟨Z628,Z4094,Z628,Z628⟩,(R Z1497 u95 95),(R u63 Z2388 63),Z3500⟩,⟨Z808,Z1799,Z2653,Z3784⟩,⟨Z1027,(R Z2034 u39 39),Z2860,Z3912⟩⟩,⟨⟨⟨Z382,(R Z4019 u32 32),Z382,Z382⟩,Z1254,Z2310,(R u63 Z3236 63)⟩,⟨⟨Z690,Z4125,Z690,Z690⟩,Z1534,Z2459,Z3591⟩,⟨Z825,Z1862,Z2706,Z3827⟩,⟨Z1076,Z2065,(R Z2911 u128 128),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3936,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1095 18),Z2080,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,Z1268,Z2320,(R u127 Z3255 127)⟩,⟨⟨Z718,Z4130,Z718,Z718⟩,Z1540,Z2472,Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1881 103),(R Z2722 u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1140,(R u98 Z2154 98),(R u60 Z2977 60)⟩,⟨⟨Z513,Z4059,Z513,Z513⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2339,Z3331⟩,⟨⟨Z750,Z4152,Z750,Z750⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),Z2756,Z3874⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3977,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1188,(R Z2195 u59 59),(R u127 Z3153 127)⟩,⟨⟨(R Z591 u28 28),(R Z4078 u32 32),(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1471 u61 61),Z2369,Z3462⟩,⟨Z782,(R u98 Z1742 98),(R Z2620 u59 59),Z3758⟩,⟨(R u18 Z983 18),(R (R u103 Z2008 103) u119 119),Z2802,Z3899⟩⟩,⟨⟨⟨Z334,Z4004,Z334,Z334⟩,Z1223,Z2267,Z3211⟩,⟨⟨Z634,Z4102,Z634,Z634⟩,Z1508,(R u127 Z2411 127),Z3517⟩,⟨Z813,(R u34 Z1811 34),(R u60 Z2665 60),Z3801⟩,⟨Z1043,(R u103 Z2043 103),Z2878,Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u82 Z1109 82),Z2089,Z2946⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),Z2324,(R u63 Z3267 63)⟩,⟨⟨Z722,Z4135,Z722,Z722⟩,Z1546,(R Z2485 u128 128),Z3633⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),Z2736,Z3848⟩⟩,⟨⟨⟨Z158,Z3963,Z158,Z158⟩,Z1154,(R u98 Z2161 98),Z2998⟩,⟨⟨Z521,Z4064,Z521,Z521⟩,(R u92 (R u91 Z1426 91) 92),Z2345,Z3339⟩,⟨⟨Z759,Z4157,Z759,Z759⟩,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨(R Z938 u27 27),(R u103 Z1986 103),Z2768,Z3879⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3982,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1201,(R u60 Z2226 60),(R u127 Z3163 127)⟩,⟨⟨Z613,Z4084,Z613,Z613⟩,Z1490,Z2375,Z3467⟩,⟨Z790,Z1766,(R (R Z2641 u119 119) u123 123),Z3762⟩,⟨(R u82 Z1000 82),Z2025,(R u63 Z2811 63),Z3904⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4008,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1227,Z2283,(R Z3225 u128 128)⟩,⟨⟨Z660,(R Z4117 u107 107),Z660,Z660⟩,Z1520,(R u127 Z2424 127),Z3540⟩,⟨Z817,(R u98 Z1828 98),Z2692,Z3810⟩,⟨Z1053,(R u103 Z2047 103),Z2884,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3948,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1119 82),Z2117,(R Z2961 u123 123)⟩,⟨⟨(R u1 Z426 1),(R Z4050 u32 32),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 (R u82 Z1325 82) 92),Z2329,Z3317⟩,⟨⟨Z726,Z4140,Z726,Z726⟩,(R u63 Z1569 63),Z2511,Z3642⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),Z2746,Z3860⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3968,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1167,Z2174,(R Z3015 u124 124)⟩,⟨⟨(R u91 Z544 91),(R Z4069 u32 32),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R u92 Z1446 92) u124 124),Z2356,Z3380⟩,⟨⟨(R Z773 u95 95),Z4162,(R Z773 u95 95),(R Z773 u95 95)⟩,(R u98 Z1730 98),Z2597,Z3733⟩,⟨(R u91 Z952 91),(R u103 Z1993 103),Z2783,Z3883⟩⟩,⟨⟨⟨Z306,(R Z3988 u32 32),Z306,Z306⟩,Z1212,(R u60 Z2231 60),Z3175⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,(R Z1494 u95 95),Z2380,Z3495⟩,⟨Z805,(R u103 Z1779 103),(R (R Z2646 u119 119) u123 123),Z3767⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2029,(R u63 Z2824 63),Z3909⟩⟩,⟨⟨⟨Z353,Z4012,Z353,Z353⟩,Z1234,(R Z2300 u61 61),(R Z3229 u128 128)⟩,⟨⟨Z671,(R Z4121 u107 107),Z671,Z671⟩,Z1529,Z2450,Z3559⟩,⟨Z821,(R u98 Z1839 98),Z2701,Z3821⟩,⟨(R Z1072 u69 69),Z2057,(R (R Z2907 u119 119) u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,(R u98 Z2145 98),(R u60 Z2966 60)⟩,⟨⟨(R Z484 u2 2),Z4055,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1334 82),Z2333,Z3323⟩,⟨⟨Z746,Z4145,Z746,Z746⟩,(R u92 Z1649 92),Z2537,Z3661⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R Z2750 u119 119),Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3973,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),Z2183,(R u60 (R (R Z3094 u28 28) u59 59) 60)⟩,⟨⟨Z565,(R Z4073 u32 32),Z565,Z565⟩,Z1453,Z2361,Z3434⟩,⟨Z777,(R u98 Z1736 98),Z2606,Z3739⟩,⟨(R u91 Z963 91),(R u103 Z2002 103),Z2793,Z3895⟩⟩,⟨⟨⟨(R Z323 u39 39),Z3997,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1216,(R u60 Z2240 60),(R Z3198 u61 61)⟩,⟨⟨Z630,Z4095,Z630,Z630⟩,(R Z1499 u95 95),(R u63 Z2392 63),Z3506⟩,⟨Z809,(R u34 Z1800 34),Z2654,Z3786⟩,⟨Z1032,(R u103 Z2039 103),Z2862,Z3913⟩⟩,⟨⟨⟨Z387,Z4020,Z387,Z387⟩,(R Z1256 u27 27),Z2311,(R u63 Z3244 63)⟩,⟨⟨Z695,Z4126,Z695,Z695⟩,Z1535,Z2460,Z3593⟩,⟨Z827,Z1872,Z2710,Z3828⟩,⟨(R u18 Z1081 18),Z2067,Z2912,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),Z2083,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z403,Z4026,Z403,Z403⟩,(R u91 Z1274 91),Z2321,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z719,Z4132,Z719,Z719⟩,Z1541,Z2476,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1892 103),(R Z2724 u61 61),Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1145,(R u98 Z2157 98),(R u60 Z2978 60)⟩,⟨⟨Z516,Z4060,Z516,Z516⟩,(R u92 (R u91 Z1421 91) 92),Z2341,Z3333⟩,⟨⟨Z752,Z4153,Z752,Z752⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨Z917,(R u98 Z1943 98),Z2761,Z3875⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3978,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1189,(R Z2196 u59 59),(R u127 Z3154 127)⟩,⟨⟨(R u92 Z597 92),(R Z4081 u107 107),(R u92 Z597 92),(R u92 Z597 92)⟩,(R Z1472 u61 61),Z2370,Z3463⟩,⟨Z784,(R u98 (R Z1745 u66 66) 98),Z2623,Z3759⟩,⟨(R Z995 u28 28),(R (R u103 Z2009 103) u119 119),Z2804,Z3900⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4005,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1224,(R (R Z2273 u107 107) u124 124),Z3212⟩,⟨⟨Z647,(R Z4114 u107 107),Z647,Z647⟩,Z1509,(R u127 (R u103 Z2416 103) 127),Z3521⟩,⟨Z814,(R u34 Z1815 34),Z2670,Z3803⟩,⟨Z1044,(R u103 Z2044 103),Z2880,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1113 82),Z2096,Z2956⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 (R u82 Z1316 82) 92),Z2325,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z723,Z4136,Z723,Z723⟩,Z1551,(R Z2486 u128 128),Z3635⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),Z2743,Z3854⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z1155,(R u98 Z2163 98),Z3001⟩,⟨⟨Z525,(R Z4065 u32 32),Z525,Z525⟩,(R u92 (R u91 Z1428 91) 92),Z2348,Z3341⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨(R Z941 u27 27),(R u103 Z1988 103),Z2776,Z3880⟩⟩,⟨⟨⟨Z300,Z3985,Z300,Z300⟩,(R Z1203 u32 32),Z2228,(R u127 Z3164 127)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,Z1491,Z2377,Z3488⟩,⟨Z792,(R Z1768 u39 39),(R (R Z2642 u119 119) u123 123),Z3763⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2026,(R u63 Z2815 63),Z3905⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4009,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1228,(R Z2297 u61 61),(R Z3226 u128 128)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z4118 u107 107),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R Z1521 u32 32),(R u127 (R u103 Z2428 103) 127),Z3543⟩,⟨Z818,(R u98 Z1836 98),(R Z2697 u124 124),Z3816⟩,⟨Z1058,Z2051,Z2897,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3950 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u34 Z2119 34),(R Z2962 u123 123)⟩,⟨⟨Z460,Z4051,Z460,Z460⟩,(R u92 (R u82 Z1328 82) 92),Z2330,Z3318⟩,⟨⟨Z729,Z4142,Z729,Z729⟩,(R u63 Z1573 63),Z2512,Z3644⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),(R Z2747 u119 119),Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3970 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1177 u95 95) u119 119),Z2175,(R Z3017 u124 124)⟩,⟨⟨(R u91 Z546 91),(R Z4070 u32 32),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1447,Z2357,Z3385⟩,⟨⟨(R Z774 u95 95),Z4164,(R Z774 u95 95),(R Z774 u95 95)⟩,(R u98 Z1731 98),Z2598,Z3735⟩,⟨Z953,(R u103 Z1995 103),Z2787,Z3884⟩⟩,⟨⟨⟨Z308,Z3992,Z308,Z308⟩,Z1213,(R u60 Z2233 60),Z3177⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,(R Z1495 u95 95),Z2382,Z3496⟩,⟨Z806,(R u103 Z1791 103),Z2647,Z3773⟩,⟨Z1023,Z2030,(R Z2829 u39 39),Z3910⟩⟩,⟨⟨⟨Z372,Z4016,Z372,Z372⟩,Z1235,(R Z2302 u61 61),(R u63 Z3234 63)⟩,⟨⟨Z674,(R Z4123 u107 107),Z674,Z674⟩,Z1530,Z2456,Z3560⟩,⟨Z822,Z1852,Z2703,Z3823⟩,⟨(R Z1074 u69 69),Z2063,(R (R Z2909 u119 119) u128 128),(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1131,(R u98 Z2148 98),(R u60 Z2968 60)⟩,⟨⟨Z498,Z4056,Z498,Z498⟩,(R u92 (R u91 Z1369 91) 92),Z2336,Z3325⟩,⟨⟨Z747,Z4146,Z747,Z747⟩,(R (R Z1656 u95 95) u128 128),Z2538,Z3670⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R Z2752 u119 119),Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3974,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,Z2185,(R u60 (R (R Z3096 u28 28) u59 59) 60)⟩,⟨⟨Z574,(R Z4074 u32 32),Z574,Z574⟩,Z1464,Z2363,Z3439⟩,⟨Z778,(R u98 Z1737 98),(R Z2615 u59 59),Z3741⟩,⟨Z966,(R (R u103 Z2005 103) u119 119),Z2794,Z3896⟩⟩,⟨⟨⟨Z331,Z3998,Z331,Z331⟩,Z1217,(R u60 Z2242 60),(R Z3199 u61 61)⟩,⟨⟨Z631,Z4096,Z631,Z631⟩,Z1500,(R u63 Z2394 63),Z3510⟩,⟨Z810,(R u34 Z1802 34),(R u60 Z2655 60),Z3787⟩,⟨Z1037,(R u103 Z2040 103),Z2865,Z3914⟩⟩,⟨⟨⟨Z389,Z4021,Z389,Z389⟩,(R Z1259 u27 27),Z2312,(R u63 Z3245 63)⟩,⟨⟨Z700,Z4127,Z700,Z700⟩,Z1536,Z2461,Z3594⟩,⟨Z828,(R Z1874 u39 39),Z2712,Z3829⟩,⟨(R u18 Z1083 18),Z2074,Z2921,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1107 82),Z2086,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z405,Z4027,Z405,Z405⟩,(R Z1286 u73 73),Z2322,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z720,Z4133,Z720,Z720⟩,Z1542,(R Z2482 u128 128),Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u69 69),(R Z2726 u61 61),Z3837⟩⟩,⟨⟨⟨Z139,Z3961,Z139,Z139⟩,Z1151,(R u98 Z2158 98),Z2990⟩,⟨⟨Z517,Z4061,Z517,Z517⟩,(R u92 (R u91 Z1423 91) 92),Z2342,Z3335⟩,⟨⟨Z754,Z4154,Z754,Z754⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨Z924,(R u98 Z1948 98),Z2762,Z3876⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,Z1192,Z2223,(R u127 Z3161 127)⟩,⟨⟨(R u92 Z603 92),(R Z4082 u107 107),(R u92 Z603 92),(R u92 Z603 92)⟩,(R Z1473 u61 61),Z2371,Z3464⟩,⟨Z786,Z1746,Z2624,Z3760⟩,⟨(R u82 Z997 82),(R (R u103 Z2010 103) u119 119),Z2805,Z3902⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4006,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1225,Z2276,Z3222⟩,⟨⟨Z648,(R Z4115 u107 107),Z648,Z648⟩,Z1510,(R u127 Z2418 127),Z3536⟩,⟨Z815,(R u98 Z1826 98),Z2679,Z3806⟩,⟨Z1046,(R u103 Z2045 103),Z2881,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),(R (R Z2112 u73 73) u107 107),(R Z2959 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4031,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2326,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z724,Z4137,Z724,Z724⟩,Z1552,Z2488,Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z2744,Z3858⟩⟩,⟨⟨⟨Z172,(R Z3966 u32 32),Z172,Z172⟩,Z1158,Z2171,Z3010⟩,⟨⟨Z530,(R Z4066 u32 32),Z530,Z530⟩,(R u92 Z1432 92),Z2349,Z3368⟩,⟨⟨Z765,Z4159,Z765,Z765⟩,(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨(R u91 Z948 91),(R u103 Z1989 103),Z2781,Z3881⟩⟩,⟨⟨⟨Z302,Z3986,Z302,Z302⟩,Z1210,(R u60 Z2229 60),(R u127 Z3165 127)⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,Z1492,Z2378,Z3489⟩,⟨Z795,(R Z1769 u39 39),(R Z2643 u119 119),Z3764⟩,⟨(R u82 Z1009 82),Z2027,(R u63 Z2817 63),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4010,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1229,Z2298,(R Z3227 u128 128)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z4119 u107 107),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1527,Z2435,Z3546⟩,⟨Z819,(R u98 Z1837 98),(R Z2699 u124 124),Z3818⟩,⟨Z1064,Z2052,Z2901,(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1126,(R u34 Z2122 34),(R Z2964 u123 123)⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,(R u92 (R u82 Z1329 82) 92),Z2331,Z3319⟩,⟨⟨Z735,Z4143,Z735,Z735⟩,(R u92 Z1643 92),Z2513,Z3649⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),(R Z2748 u119 119),Z3862⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3971,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),Z2179,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u91 Z555 91),(R Z4071 u32 32),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1448,Z2358,Z3399⟩,⟨⟨(R Z775 u95 95),Z4166,(R Z775 u95 95),(R Z775 u95 95)⟩,(R u98 Z1732 98),Z2600,Z3737⟩,⟨(R u91 Z960 91),(R u103 Z1997 103),Z2788,Z3885⟩⟩,⟨⟨⟨Z314,(R Z3995 u107 107),Z314,Z314⟩,Z1214,(R u60 Z2235 60),Z3194⟩,⟨⟨Z626,Z4093,Z626,Z626⟩,(R Z1496 u95 95),(R u63 Z2385 63),Z3498⟩,⟨Z807,(R Z1796 u107 107),(R u60 Z2652 60),Z3774⟩,⟨Z1025,Z2031,Z2859,Z3911⟩⟩,⟨⟨⟨Z378,Z4018,Z378,Z378⟩,Z1242,Z2306,(R u63 Z3235 63)⟩,⟨⟨Z678,Z4124,Z678,Z678⟩,Z1532,Z2458,Z3589⟩,⟨Z823,Z1860,Z2704,Z3826⟩,⟨(R Z1075 u69 69),Z2064,(R (R Z2910 u119 119) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1134,(R u98 Z2151 98),(R u60 Z2969 60)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4057,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u92 (R u91 Z1370 91) 92),Z2337,Z3327⟩,⟨⟨Z748,Z4148,Z748,Z748⟩,(R u34 (R u1 Z1663 1) 34),Z2539,Z3675⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z2753,Z3868⟩⟩,⟨⟨⟨Z218,Z3975,Z218,Z218⟩,Z1185,(R Z2191 u59 59),(R u127 Z3151 127)⟩,⟨⟨(R Z588 u28 28),(R Z4075 u32 32),(R Z588 u28 28),(R Z588 u28 28)⟩,(R Z1469 u61 61),Z2367,Z3458⟩,⟨Z779,(R u98 Z1739 98),(R Z2616 u59 59),Z3745⟩,⟨(R u18 Z971 18),(R u103 Z2006 103),Z2795,Z3897⟩⟩,⟨⟨⟨Z332,Z3999,Z332,Z332⟩,Z1218,(R u60 Z2243 60),(R Z3200 u61 61)⟩,⟨⟨Z632,Z4097,Z632,Z632⟩,Z1506,(R u63 Z2398 63),Z3512⟩,⟨Z811,(R u34 Z1803 34),(R u60 Z2656 60),Z3789⟩,⟨Z1038,(R u103 Z2041 103),Z2871,Z3915⟩⟩,⟨⟨⟨Z397,(R Z4023 u107 107),Z397,Z397⟩,(R u91 Z1262 91),Z2315,(R u63 Z3246 63)⟩,⟨⟨Z701,Z4128,Z701,Z701⟩,Z1538,Z2465,Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1875 u39 39),Z2716,Z3830⟩,⟨(R u18 Z1087 18),Z2076,Z2922,Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
