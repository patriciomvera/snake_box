import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3342709) (lf 141838208024582) (lf 141838208024582)) (lf 4362346521) (lf 696393) (lf 132506789404873)) (node (node (lf 5301739535) (lf 1294366) (lf 5301739535) (lf 5301739535)) (lf 7315234829) (lf 15906513101) (lf 136905641320661)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 3825639475) (lf 1089990970954113170) (lf 3293443)) (node (lf 102814874558611) (lf 1531963) (lf 8389369941) (lf 3260741))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 12081004712) (lf 113812943986823) (lf 1639378441399271468)) (node (node (lf 927820697673220230) (lf 113262180548666) (lf 927820697673220230) (lf 927820697673220230)) (lf 166029477330958) (lf 114363102478534) (lf 13872528070710125199448)) (node (lf 118207768879239) (lf 16443154581) (lf 1098999269653364884) (lf 3408159)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 1135028616763637916) (lf 3162451))) (node (node (node (lf 900812294652502150) (lf 86871619387416) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825541159) (lf 14027399367) (lf 132506789224625)) (node (node (lf 7674638247921714299016) (lf 136352327729216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 132505178595529) (lf 14020102025498824900668)) (node (lf 48932092911641) (lf 828762948696850582) (lf 5973401625) (lf 3359023)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 12987084340327049003088) (lf 3342685))) (node (node (node (lf 13624500363) (lf 105563585773596) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 119860593524939) (lf 133605898215603)) (node (node (lf 12013723795) (lf 1785946) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 63228026183699) (lf 8658067569)) (node (lf 17044376608787) (lf 101717107974297) (lf 12765570287405265141786) (lf 3359035)) (node (lf 1318945) (lf 1581215) (lf 128108608643271) (lf 3342697)))) (node (node (node (node (lf 9799024774) (lf 3449251) (lf 9799024774) (lf 9799024774)) (lf 88521357598865) (lf 1745101) (lf 128108608430249)) (node (node (lf 2080497671) (lf 138549069316126) (lf 2080497671) (lf 2080497671)) (lf 12685025453) (lf 15906480269) (lf 139104933028053)) (node (lf 47832446984211) (lf 7852204085) (lf 7852433491) (lf 3482023)) (node (lf 120409073885339) (lf 32439015923739) (lf 8389369885) (lf 3211591))) (node (node (node (lf 11208417415) (lf 86871082516496) (lf 11208417415) (lf 11208417415)) (lf 56628540153895) (lf 118211393151111) (lf 131957301805228)) (node (node (lf 44532435656719) (lf 1523770) (lf 44532435656719) (lf 44532435656719)) (lf 7583703085) (lf 113813011087502) (lf 136905641238713)) (node (lf 118208171532423) (lf 31339772796951) (lf 12617996333166656897094) (lf 3522847)) (node (lf 86322065875085) (lf 68723570860085) (lf 778319) (lf 3359063))) (node (node (node (lf 5033287691) (lf 113259898847256) (lf 5033287691) (lf 5033287691)) (lf 7046897705) (lf 14027399305) (lf 132506722107568)) (node (node (lf 1204243) (lf 1687630) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 132505178546321) (lf 139104664527037)) (node (lf 84122774184073) (lf 35737953558569) (lf 8120901705) (lf 3244337)) (node (lf 18144022421519) (lf 139100906021021) (lf 1859683) (lf 3440993))) (node (node (node (lf 112709673787531) (lf 1277980) (lf 112709673787531) (lf 112709673787531)) (lf 102815948431499) (lf 5436448843) (lf 133605831098546)) (node (node (lf 14161436819) (lf 1884262) (lf 14161436819) (lf 14161436819)) (lf 11289920813158069854226) (lf 120410953392339) (lf 1056889)) (node (lf 50031738724379) (lf 136901614297257) (lf 120960977617098) (lf 3277117)) (node (lf 18144022437905) (lf 105565600006302) (lf 1044962122311188646) (lf 3285391)))) (node (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (lf 106113677861009) (lf 56630687899719) (lf 1080992019110232232)) (node (node (lf 87420906365067) (lf 117659958689846) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 44535523139599) (lf 1135043461982863540)) (node (lf 47832446984199) (lf 12685058227) (lf 7852499029) (lf 3211543)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 139103053766861) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 113259361976336) (lf 92918464454791) (lf 92918464454791)) (lf 10847144912192706764806) (lf 1035941177416278150) (lf 62129722499121)) (node (node (lf 114908697059469) (lf 138550948364346) (lf 114908697059469) (lf 114908697059469)) (lf 7583834161) (lf 7583965263) (lf 136905574121656)) (node (lf 7895918115861830975622) (lf 1396146674501730326) (lf 118211661586583) (lf 3260709)) (node (lf 103914386137229) (lf 35738221977629) (lf 6376087583) (lf 3539287))) (node (node (node (lf 9597722763) (lf 1245208) (lf 9597722763) (lf 9597722763)) (lf 15637749927) (lf 50033081294923) (lf 64329148424243)) (node (node (lf 5570224147) (lf 138552290541646) (lf 5570224147) (lf 5570224147)) (lf 1080969475564863656) (lf 1080978823360086160) (lf 139104597409980)) (node (lf 101715094446217) (lf 66524279136281) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 10551960966121102950414) (lf 139101174472877) (lf 1982691) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 5436448781) (lf 66528306159669)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 120410819158163) (lf 1056833)) (node (lf 50029859659787) (lf 136901614280857) (lf 990912328639266970) (lf 3440961)) (node (lf 2214846481) (lf 35738221944865) (lf 66528037642343) (lf 3506545)))) (node (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 160532187676712) (lf 12027664488512367419398) (lf 68727060930637)) (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 3288653839) (lf 12322848423588720590862) (lf 2039929)) (node (lf 118207768879251) (lf 12416622741) (lf 14295916693) (lf 3375389)) (node (lf 8043618172539944263818) (lf 12550824091) (lf 139103053652125) (lf 3539279))) (node (node (node (lf 110511187435657) (lf 131951059927056) (lf 110511187435657) (lf 110511187435657)) (lf 100066833784966) (lf 5973286983) (lf 13577380161132188794928)) (node (node (lf 97316510998665) (lf 126456722931776) (lf 97316510998665) (lf 97316510998665)) (lf 35737416572945) (lf 7583965201) (lf 68727329366109)) (node (lf 7896026205551422750854) (lf 12416639143) (lf 118211594469526) (lf 3309863)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 6241853521) (lf 3473755))) (node (node (node (lf 10403045515) (lf 138548666662936) (lf 10403045515) (lf 10403045515)) (lf 12416524425) (lf 120410416455883) (lf 1666395090623021106)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 63227757764691) (lf 1139544861982818492)) (node (lf 828746454143238280) (lf 66524816023593) (lf 51133398212635) (lf 3506487)) (node (lf 10805829775) (lf 7084401006900703232156) (lf 1612345848116297798) (lf 3457383))) (node (node (node (lf 1171471) (lf 113260301500446) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 14832738507) (lf 13724918087124272185396)) (node (node (lf 1237015) (lf 2064508) (lf 1237015) (lf 1237015)) (lf 1089971177462849682) (lf 133605361344659) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 6241869901) (lf 3547567)) (node (lf 2214830097) (lf 11806492703664571285536) (lf 66528037642281) (lf 3506547))))) (node (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (lf 4362346513) (lf 178126521466952) (lf 132506789404841)) (node (node (lf 2080497675) (lf 131951999451166) (lf 2080497675) (lf 2080497675)) (lf 11879686315) (lf 14027432077) (lf 136905641320629)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 4094074931) (lf 1744981) (lf 3326211)) (node (lf 120407060603027) (lf 33539064487979) (lf 6241820701) (lf 3293509))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 1368103) (lf 127008023060679) (lf 139104396091597)) (node (node (lf 927828394321764490) (lf 117660227125306) (lf 927828394321764490) (lf 927828394321764490)) (lf 166029074677774) (lf 936862535504150670) (lf 13872528070710125199416)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 1761367) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1135028616360984732) (lf 3277139))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (lf 3825606697) (lf 15638012103) (lf 132506990739664)) (node (node (lf 7674638256168252850316) (lf 138551351017536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 114912858284177) (lf 14020102025498824769596)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 66526426882073) (lf 3457327)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 12987084340327049003040) (lf 3318163))) (node (node (node (lf 7453250302387237781643) (lf 113260167282716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3959791659) (lf 113263389532298) (lf 134156727894226)) (node (node (lf 14161207443) (lf 131956025983066) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 12470404365078758055954) (lf 1056893)) (node (lf 17044376608779) (lf 136901614297269) (lf 121510733439179) (lf 3391803)) (node (lf 18144022470681) (lf 1532087) (lf 128108608643239) (lf 3244397)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 88521223381137) (lf 14228750536) (lf 136905372803273)) (node (node (lf 43432789794823) (lf 102266795671606) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 8707854109071898132620) (lf 139104933028021)) (node (lf 30238650327047) (lf 4094074901) (lf 6241853525) (lf 3514795)) (node (lf 120407194820755) (lf 1414163272303001642) (lf 105181121517887267174711324) (lf 3293511))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 3691307015) (lf 127007486173319) (lf 138554371571884)) (node (node (lf 44533509529617) (lf 131953878499386) (lf 44533509529617) (lf 44533509529617)) (lf 4362477609) (lf 1712209) (lf 16712106216)) (node (lf 118209782210711) (lf 31339772698647) (lf 12617996333166656897046) (lf 3178789)) (node (lf 103914386186389) (lf 33539064438813) (lf 778271) (lf 3408215))) (node (node (node (lf 2885902347) (lf 117657945423896) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 15638012041) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 131955220676686) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 1080978823360118984) (lf 139104664395965)) (node (lf 101715094462613) (lf 35737953558553) (lf 5973286937) (lf 3162419)) (node (lf 17044242358287) (lf 106115557138589) (lf 23757373539) (lf 3490145))) (node (node (node (lf 95118293049483) (lf 131951865233436) (lf 95118293049483) (lf 95118293049483)) (lf 12483657899) (lf 6241755211) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11289920815357093109778) (lf 133605092925651) (lf 8658034753)) (node (lf 32437673615379) (lf 136901614297241) (lf 990912328639266970) (lf 3350935)) (node (lf 35736342749209) (lf 1581121) (lf 127558852591782) (lf 3375473)))) (node (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 864779649745649816) (lf 56630687948871) (lf 1117020816129196200)) (node (node (lf 113809185431691) (lf 119858981978166) (lf 113809185431691) (lf 113809185431691)) (lf 8707709976289488486540) (lf 44535523106831) (lf 1117027414004367540)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 7852433429) (lf 3490073)) (node (lf 6862900449933387776138) (lf 12685107379) (lf 121510733389981) (lf 3359055))) (node (node (node (lf 92919001325703) (lf 119856431841296) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 1035945575462789254) (lf 62129454063665)) (node (node (lf 97316511015049) (lf 113262583201856) (lf 97316511015049) (lf 97316511015049)) (lf 7583703057) (lf 5436465169) (lf 16712007864)) (node (lf 7896026205551489900690) (lf 1396146124410372118) (lf 14430126278) (lf 3309861)) (node (lf 121506572181645) (lf 68723839311925) (lf 6376054863) (lf 3211609))) (node (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (lf 12416589993) (lf 50033081278475) (lf 1666395641519816786)) (node (node (lf 3422773267) (lf 119861129461846) (lf 3422773267) (lf 3422773267)) (lf 1080961228892078224) (lf 1080978823225868432) (lf 139104597278908)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 1794139) (lf 3408183)) (node (lf 10551960965571011592206) (lf 139101174472861) (lf 1892455) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 100066161770526) (lf 112710479126669) (lf 112710479126669)) (lf 3288703019) (lf 7315628109) (lf 68727329415253)) (node (node (lf 117108525703317) (lf 1966192) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 133605361377491) (lf 3162371)) (node (lf 50031738740763) (lf 106115288604825) (lf 120410617757850) (lf 3473729)) (node (lf 4362346527) (lf 35737953509409) (lf 62129454243881) (lf 3539313)))) (node (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 12027736546106405347334) (lf 68727060930605)) (node (node (lf 113810124955787) (lf 136351656640566) (lf 113810124955787) (lf 113810124955787)) (lf 2886000655) (lf 12322848423038629232654) (lf 66528306077785)) (node (lf 87421443301511) (lf 16443187381) (lf 16443482325) (lf 3391773)) (node (lf 8043618171440365453450) (lf 846779546229620890) (lf 1135028616763703500) (lf 3178833))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 126455112851590) (lf 5973352521) (lf 13577380161131920359472)) (node (node (lf 114910844559497) (lf 1572928) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446953) (lf 101553901283135817486237712) (lf 68727329235005)) (node (lf 1253401) (lf 12416639127) (lf 5973401685) (lf 3162411)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 6241853473) (lf 3490139))) (node (node (node (lf 11476787339) (lf 86871887822876) (lf 11476787339) (lf 11476787339)) (lf 15637881001) (lf 113813212455051) (lf 134706483716307)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 32439284441139) (lf 63228026216531) (lf 1056863)) (node (lf 828750302635278472) (lf 66524816023577) (lf 12765570287955625001034) (lf 3522871)) (node (lf 10671579287) (lf 9298023808194401697964) (lf 1612345848116297766) (lf 3539303))) (node (node (node (lf 17043571204107) (lf 117658348077086) (lf 17043571204107) (lf 17043571204107)) (lf 3288702989) (lf 15906480331) (lf 13724936101522781667380)) (node (node (lf 17044108140563) (lf 133057014022256) (lf 17044108140563) (lf 17044108140563)) (lf 1089973376486105234) (lf 981902380739747986) (lf 3227907)) (node (lf 87421711769747) (lf 7084382990303170461848) (lf 8389369947) (lf 3178821)) (node (lf 4362346525) (lf 11806492703664302850080) (lf 13282160193960348811304) (lf 3178869))))) (node (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 1679561) (lf 136904835915977)) (node (node (lf 43432789794827) (lf 133051511095326) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 15906611405) (lf 139104664576213)) (node (node (lf 30238650327059) (lf 138555109113976) (lf 30238650327059) (lf 30238650327059)) (lf 4094107701) (lf 5973385299) (lf 3350935)) (node (lf 102814874558603) (lf 33539064487963) (lf 8389369933) (lf 3342661))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 3691323431) (lf 118210990497927) (lf 139104396091565)) (node (node (lf 927828394321764486) (lf 119859250413626) (lf 927828394321764486) (lf 927828394321764486)) (lf 1450033) (lf 114363102478478) (lf 13872528070710125068344)) (node (lf 118208171532435) (lf 1499191) (lf 48934106587159) (lf 3473695)) (node (lf 88521223397525) (lf 68723839311931) (lf 778331) (lf 3293523))) (node (node (node (lf 1812062219) (lf 102264782405656) (lf 1812062219) (lf 1812062219)) (lf 3288670217) (lf 13490512009) (lf 132506990739632)) (node (node (lf 7674638256168252850312) (lf 119860592590926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 132505178595473) (lf 14020102025498287898684)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 8120901717) (lf 3506479)) (node (lf 1302559) (lf 103916399599773) (lf 12987084340327048937504) (lf 3375457))) (node (node (node (lf 86321394720907) (lf 119857237147676) (lf 86321394720907) (lf 86321394720907)) (lf 3959775243) (lf 119860459298954) (lf 134156727894194)) (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 63225610002451) (lf 12470512451469814947858) (lf 8658067521)) (node (lf 32437673631771) (lf 136902151184567) (lf 121510733439131) (lf 3506491)) (node (lf 35736342749213) (lf 1532063) (lf 127558852821190) (lf 3309933)))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (lf 106113677893785) (lf 1630279) (lf 136905372803241)) (node (node (lf 5301723143) (lf 105565330604086) (lf 5301723143) (lf 5301723143)) (lf 12684992653) (lf 1695823) (lf 139104664330421)) (node (lf 47830836371463) (lf 7852236853) (lf 7852466261) (lf 3547567)) (node (lf 120407194820747) (lf 1414163272303001626) (lf 139103053766869) (lf 3342663))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 6912663591) (lf 127008023044231) (lf 1974385)) (node (node (lf 79724190736521) (lf 133053390143546) (lf 79724190736521) (lf 79724190736521)) (lf 7583703081) (lf 5436465229) (lf 136905574121656)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 12617996333166656798742) (lf 3195173)) (node (lf 121506840682645) (lf 68723570860077) (lf 6376087639) (lf 3424599))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 12416524455) (lf 1044949476249747592) (lf 1990771)) (node (node (lf 1812127763) (lf 133054732320846) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 941365585509941392) (lf 139104127525053)) (node (lf 101715631349911) (lf 66524816023607) (lf 8120901657) (lf 3277107)) (node (lf 10551960966121102983190) (lf 139101174472885) (lf 23757471843) (lf 3514795))) (node (node (node (lf 112710479093899) (lf 133051376877596) (lf 112710479093899) (lf 112710479093899)) (lf 11544125578) (lf 6241787981) (lf 68727597867123)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 133602945179827) (lf 118211795902611) (lf 1056881)) (node (lf 50029859659795) (lf 106115288703129) (lf 120960977617050) (lf 3375425)) (node (lf 2214846489) (lf 35738222010417) (lf 127008761233574) (lf 3457393)))) (node (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 864779649745649808) (lf 47834057990151) (lf 1117024664621220008)) (node (node (lf 87420906365063) (lf 126456051843126) (lf 87420906365063) (lf 87420906365063)) (lf 3288686631) (lf 12322848423588720623686) (lf 1135041812513849524)) (node (lf 87421443301523) (lf 16443154611) (lf 14832804051) (lf 3244315)) (node (lf 8043492070650799079562) (lf 12685107371) (lf 139103053766813) (lf 3457359))) (node (node (node (lf 110511187370119) (lf 126453501706256) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 1646665) (lf 13577380161132188991568)) (node (node (lf 114908697059465) (lf 117660629778496) (lf 114908697059465) (lf 114908697059465)) (lf 35737416605713) (lf 7583965261) (lf 136905574121656)) (node (lf 7896026202252887867526) (lf 12416639155) (lf 14430126230) (lf 3326245)) (node (lf 121508719730837) (lf 35738221912093) (lf 6376054815) (lf 3359067))) (node (node (node (lf 11476770955) (lf 133051108442136) (lf 11476770955) (lf 11476770955)) (lf 11879653513) (lf 1486230763086635018) (lf 1666395641519816754)) (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 1080969475564863632) (lf 1728595) (lf 139104060407996)) (node (lf 720660063086346376) (lf 66524816023605) (lf 51133398278219) (lf 3424567)) (node (lf 88521357615255) (lf 139100905971869) (lf 57731273482279) (lf 3342691))) (node (node (node (lf 918828891648401546) (lf 102265185058846) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 7315496973) (lf 68727597867093)) (node (node (lf 954862087250813074) (lf 1982578) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 120410953375891) (lf 3187075)) (node (lf 50031738707987) (lf 136902151184553) (lf 1810525) (lf 3506497)) (node (lf 2214830105) (lf 11806492703664571351088) (lf 66527500755017) (lf 3391859)))) (node (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 118211393167559) (lf 68726792233005)) (node (node (lf 113810124955783) (lf 138550679928886) (lf 113810124955783) (lf 113810124955783)) (lf 166029477363750) (lf 114912858300615) (lf 66528305946681)) (node (lf 118208171548823) (lf 12685058197) (lf 14832803989) (lf 3490077)) (node (lf 8043618172539877081226) (lf 1548349) (lf 995415378645057692) (lf 3211601))) (node (node (node (lf 110512261243017) (lf 138548129792016) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 7047094345) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 131954281152576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 132505178595533) (lf 68726792364093)) (node (lf 31338296188951) (lf 12282388631) (lf 5973401673) (lf 3244331)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 6241787937) (lf 3539291))) (node (node (node (lf 13624270987) (lf 100066027552796) (lf 13624270987) (lf 13624270987)) (lf 15637749897) (lf 120410282221707) (lf 134706483716275)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 63225610018867) (lf 50033618214931) (lf 25636634718)) (node (lf 828750302635262088) (lf 94300641405253634983526424) (lf 12765570287955625000986) (lf 3211577)) (node (lf 10671546511) (lf 1581243) (lf 1612345848116068390) (lf 3211625))) (node (node (node (lf 2080514063) (lf 119857371365406) (lf 2080514063) (lf 2080514063)) (lf 7315267629) (lf 13758980237) (lf 13724936103172250435636)) (node (node (lf 17044108140551) (lf 136355548954736) (lf 17044108140551) (lf 17044108140551)) (lf 1089973376620322962) (lf 1089988771796639890) (lf 3260675)) (node (lf 87421711769739) (lf 9150449853405433594024) (lf 6241869853) (lf 3195205)) (node (lf 35736342700049) (lf 12953526449) (lf 13282196222757367775272) (lf 3277173))))) (node (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (lf 88521357631633) (lf 1745097) (lf 136904835915945)) (node (node (lf 5301723147) (lf 136350046027806) (lf 5301723147) (lf 5301723147)) (lf 15906218155) (lf 14832738445) (lf 139104664576181)) (node (lf 47830836371475) (lf 3825639445) (lf 6241820755) (lf 3449251)) (node (lf 120407060603019) (lf 33539064422427) (lf 6241755165) (lf 3162439))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 6912548903) (lf 127008023109831) (lf 132507057627309)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 4362477613) (lf 114363102445710) (lf 13872528070709319761976)) (node (lf 118209782145171) (lf 31339772796967) (lf 48934106488855) (lf 3490079)) (node (lf 121506840682651) (lf 33539064504349) (lf 778327) (lf 3342675))) (node (node (node (lf 2885804043) (lf 105563317338136) (lf 2885804043) (lf 2885804043)) (lf 7046832169) (lf 15638077641) (lf 132506990543024)) (node (node (lf 7674638256168252833928) (lf 126457662455886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 132505178579089) (lf 139104664527069)) (node (lf 88520954929301) (lf 66524279136309) (lf 5973385241) (lf 3522863)) (node (lf 18144022454287) (lf 139100906021037) (lf 12987084340326780502048) (lf 3408225))) (node (node (node (lf 95117487743115) (lf 126454307012636) (lf 95117487743115) (lf 95117487743115)) (lf 1342104577746755594) (lf 1679437) (lf 134156727763122)) (node (node (lf 14161240211) (lf 138553095848026) (lf 14161240211) (lf 14161240211)) (lf 63225878437907) (lf 12470512453668838203410) (lf 8658034801)) (node (lf 50029859676187) (lf 101717107875993) (lf 120410684874907) (lf 3522875)) (node (lf 2214846493) (lf 1499295) (lf 127558852821158) (lf 3342701)))) (node (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 106113677893777) (lf 47834058006599) (lf 132506789159081)) (node (node (lf 5301854223) (lf 113261912113206) (lf 5301854223) (lf 5301854223)) (lf 15906349229) (lf 44535523139655) (lf 1135043461982863572)) (node (lf 47832447049751) (lf 12416622771) (lf 5973385237) (lf 3383707)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 121510733455517) (lf 3293515))) (node (node (node (lf 84122371432583) (lf 105562780467216) (lf 84122371432583) (lf 84122371432583)) (lf 6912532487) (lf 963883583378350214) (lf 62129722695729)) (node (node (lf 97316511015053) (lf 136351925076026) (lf 97316511015053) (lf 97316511015053)) (lf 4362477585) (lf 5436465225) (lf 16712106168)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 12617996332616565440534) (lf 3227941)) (node (lf 121508719763613) (lf 68723570860061) (lf 6376087631) (lf 3490135))) (node (node (node (lf 5033517067) (lf 126454038577176) (lf 5033517067) (lf 5033517067)) (lf 11342766217) (lf 1663051) (lf 64329148555315)) (node (node (lf 3422740499) (lf 136353267253326) (lf 3422740499) (lf 3422740499)) (lf 864788446778294416) (lf 1080978823360118928) (lf 139104597410012)) (node (lf 101715094462601) (lf 66524279136297) (lf 66526426767385) (lf 3309875)) (node (lf 10551960966121102983182) (lf 106115557073053) (lf 1884387) (lf 3539297))) (node (node (node (lf 112711552835723) (lf 136349911810076) (lf 112711552835723) (lf 112711552835723)) (lf 12483649674) (lf 7315529805) (lf 66528306159701)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 133603213615283) (lf 133605361361107) (lf 8657969217)) (node (lf 32437673615371) (lf 136902151184565) (lf 120960977551514) (lf 3408193)) (node (lf 35736342749201) (lf 35738222010401) (lf 1908841) (lf 3482023)))) (node (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 368681) (lf 56630687883271) (lf 1941613)) (node (node (lf 113809185431687) (lf 1490998) (lf 113809185431687) (lf 113809185431687)) (lf 3288686607) (lf 12322848423588720623630) (lf 1135043461982617780)) (node (lf 100615582834835) (lf 12685090997) (lf 16443416787) (lf 3326235)) (node (lf 8043618172539944263826) (lf 12685107355) (lf 139103053717661) (lf 3490127))) (node (node (node (lf 92919001391241) (lf 1179664) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 5436416071) (lf 13577380161132188991536)) (node (node (lf 97317584773263) (lf 119859653066816) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446957) (lf 7583965257) (lf 2072701)) (node (lf 7896026205551489900678) (lf 101717107957911) (lf 14430027926) (lf 3211559)) (node (lf 121508719730829) (lf 68723839311917) (lf 6375989279) (lf 3391835))) (node (node (node (lf 13624254603) (lf 136349643374616) (lf 13624254603) (lf 13624254603)) (lf 15637815465) (lf 1486237360156401674) (lf 1666395641519685682)) (node (node (lf 5570453523) (lf 1753174) (lf 5570453523) (lf 5570453523)) (lf 1080969475564830864) (lf 50033618231379) (lf 1139544861982818492)) (node (lf 828750302635278484) (lf 35737953443865) (lf 51133398278171) (lf 3473719)) (node (lf 10805829783) (lf 139100905906333) (lf 57731273252903) (lf 3424615))) (node (node (node (lf 918828892453707914) (lf 105563719991326) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 14027432139) (lf 68727597867061)) (node (node (lf 954862087519248530) (lf 2031736) (lf 954862087519248530) (lf 954862087519248530)) (lf 837769598330101906) (lf 133605092909203) (lf 3195139)) (node (lf 50031738707979) (lf 136902151184537) (lf 6241869909) (lf 3522881)) (node (lf 35736342732817) (lf 11806492703664571351072) (lf 66527500754985) (lf 3424627)))) (node (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 1482925) (lf 127007486189767) (lf 1639371844329504812)) (node (node (lf 711647915559436422) (lf 105565599039546) (lf 711647915559436422) (lf 711647915559436422)) (lf 166029477363726) (lf 113813078204559) (lf 66527500640313)) (node (lf 100615582834823) (lf 16443220149) (lf 16443416725) (lf 3359007)) (node (lf 1286173) (lf 35738222026805) (lf 1135028616763703452) (lf 3342673))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670247) (lf 7047159881) (lf 132507057856689)) (node (node (lf 7674566190327676371080) (lf 133053792796736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494649641645356941328) (lf 114912858316945) (lf 14020102025498824900700)) (node (lf 48932092846103) (lf 12282290327) (lf 8120901719) (lf 3309867)) (node (lf 8117414157133615939724) (lf 139101174472891) (lf 5973352481) (lf 3244381))) (node (node (node (lf 13624369291) (lf 102265050841116) (lf 13624369291) (lf 13624369291)) (lf 8560118009301034123400) (lf 120410416439435) (lf 134706483585203)) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 63225878454323) (lf 63227757748243) (lf 8658067577)) (node (lf 1269787) (lf 94300641436780481642561560) (lf 12765570287955624935450) (lf 3277113)) (node (lf 720663361889681550) (lf 1581239) (lf 1612345298024710182) (lf 3309929))) (node (node (node (lf 43432789811215) (lf 126454441230366) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 14832771277) (lf 139104933028083)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 1089990970819895442) (lf 3285391)) (node (lf 120407194837147) (lf 9150418326558640242840) (lf 68725718605853) (lf 3227973)) (node (lf 2214797329) (lf 869298094524989600) (lf 136905372803303) (lf 3309941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e15982b1105d 0x242625484410949 0x1c7a485c07d053d 0x24363b6871f9032) (w 0x17c4487c54d109d 0x244e40c876c9223 0x245647e854d10a5 0x7cc48bc1730399)) (q (w 0x239444388af0b4a 0x1dde38687769233 0x1dd2487c90f11dd 0x246e39383fb0e16) (w 0x1dc448ec809100d 0x24861fd86a3123f 0x1f223a0c8190e81 0x171c403c8071012))) (q (q (w 0x16ac2e349238d4a 0x17c4350492583e6 0x24a638f87c4924f 0x205c36e492b83a2) (w 0x2064402470f8e1e 0x24be40c87c4925b 0x1f14498c819102d 0x171c49ac6dd1267)) (q (w 0x1d8640c8760926f 0x201249cc7090fb1 0x24b43a849319262 0x24ee2238614925b) (w 0x129a49ec2510c29 0x174004493f8046 0x205c40c87ea9283 0x12fc261840a9287)))) (q (q (q (w 0x251e22d840a928b 0x1ca24a4c05f0011 0x200c3f1494b8e1a 0x253620186210efe) (w 0xfea4a7c22d0539 0x208436e49518562 0x1b74386882292a7 0x1fbc39247298e52)) (q (w 0xe8c43549558e86 0x256620684a692af 0x256e25c81ff0b8d 0x73a4aec1210a6d) (w 0x25860f9895f82e6 0x171c4b1c69f0c75 0x1db43e287eb07f6 0x259e17a800892cb))) (q (q (w 0x25a6469842711bd 0xba4395880d0e95 0xd34196474b8432 0x25b61d283f492d7) (w 0x102a4b7c4410a6d 0x25c62208431097a 0x25ce0f680ff03a1 0x1b424bac30f05ed)) (q (w 0x1db2142c285050e 0x1cc410c47618ec2 0x19fc33349778dfe 0xfe448681d092f3) (w 0x1bfc3c0840292f7 0x25f61b682208f03 0x25fe40988150f8d 0x5524c0c37302b9))))) (q (q (q (q (w 0xd9c0a94983823a 0x261e3e687ca930b 0x262e2e289898eea 0x1e5a3cac7ef0f29) (w 0xf3411047978f9a 0x1c1e3838754931b 0x1dba3aac9290b89 0x223b7c813102a)) (q (w 0x26460c0898f830a 0x1ed63e288190f69 0x22da3b1c8150ec5 0x262c1fc49938de2) (w 0x265e0be8008932b 0x1c143c2499982f6 0x12824cdc7350806 0x13d4004499d884e))) (q (q (w 0x207640e86dc933f 0x15ba4bec37312f9 0x14ca4d0c59108b2 0x1c243a149a389e6) (w 0x269e04d8008934b 0x65e0cc8007032d 0x6660c5818d0011 0xcc23a8c8190ea1)) (q (w 0x1d443b649a9925a 0x26b616c838c9357 0xcc44d7c70b0eb1 0x20243d649b18e4e) (w 0x1ea24d9c7230f5b 0x1c1c39147a99032 0x1c9c4d78332936b 0x26e606f8138936f)))) (q (q (q (w 0x1b743a187ef103d 0x1d1a3f7c2a10e87 0x164420547478e1a 0x224429f889a9377) (w 0x26fe3d487c4937b 0x1c9a4e0c8151025 0x203c39647278e16 0x17123aec2190eba)) (q (w 0x1d32385c70b0f96 0x1bfe39882eb0dfe 0x1cd2398c77b0805 0x1e14382c2190e0a) (w 0x15b2183c403060e 0x19fc357473581c6 0x1be439682188e9b 0x1cb63ae835e8df3))) (q (q (w 0x14d24e1c98907f1 0x1d741ae49c589ea 0x1d7622f800886bb 0x1e4a4e3c67f0cc9) (w 0x20663e287939032 0x23024e4c8150f6d 0x1aaa4e5c6e50dbe 0x1e5439249cd8cfe)) (q (w 0x1bc437488c08e4b 0x128402e809e939f 0x117c2b449d1894e 0xe941d1887093a7) (w 0xfe4489881693ab 0x275e1dc89138dba 0x276645383a310cd 0x21b643683a31159)))))) (q (q (q (q (q (w 0x276e43483b911f1 0x7424eec5f10bb9 0x16ac440491b9236 0x278618980f693bf) (w 0x7424f1c5930375 0x19224aac2a112aa 0x13b429a49e592e2 0x92c128864893cf)) (q (w 0x1914223861293d3 0x59443349eb8c8e 0x20824f6c8a710fe 0x1ca40e848218f9a) (w 0x1bb437488fc93df 0x27ce38487ec93e3 0xdfa4fac42b094d 0xfea1bfc21b043e))) (q (q (w 0x20243fb49f7855e 0x27e623b84648fef 0x192432284810c55 0x19224fec25b13f7) (w 0x101424089ff8c26 0xdf2500c9eb0c56 0x235a501c21b043e 0x94c1674a058b4e)) (q (w 0x2826274840a940f 0x1fd43a9c8150ea5 0x283604e89a69417 0x20143534a0f93be) (w 0x284e2d488c89423 0x285609481250011 0xfda50bc4ab094d 0x1d841c64a198eda)))) (q (q (q (w 0x2034379476187ee 0x864000872b1437 0x1fd640a87f4943b 0x23dc50fc34d1175) (w 0x1bd437980009443 0x1bd622084328de7 0x195a511c02b094d 0x24b43534a258cda)) (q (w 0x1bd4252492d8662 0xd3442b46f58952 0x16a44664a278696 0x28ae2d4888e9453) (w 0x102a516c5a511c1 0x1c343b34a2f8982 0x1d5e38487568e1b 0x1dca3b3c34d07f5))) (q (q (w 0xe8c3b047098e12 0x1c243f647618db6 0x19ac1ce86d28e13 0x1d8617187608ee7) (w 0x26ea3f6c34d10ed 0x28c62b489bb8b1a 0x15b24d5c9ab065d 0xc7c3674a33831e)) (q (w 0x1d5c3ec4a358daa 0x1a4a3abc5df065a 0x1f6636a86cf063e 0x13f251bc2e30719) (w 0x13042534a398a2e 0x28f630086429477 0x1b5251fc2a50c91 0x16a44634a418a36))))) (q (q (q (q (w 0x1e8640687a09487 0x19b44684a458ef6 0xefe1df86d2948f 0x20e2524c6890da5) (w 0x2302525c2b1055e 0x107429b4a4d86a2 0x29462798572949f 0x12a23ebc8090fad)) (q (w 0x26a43514809884e 0x294e20e84a09353 0x184a52ac40508c5 0x184e321864704ae) (w 0x1eda52bc4290a71 0x145420547538ea6 0x1acc18d869494b3 0x150c3524a5b8d56))) (q (q (w 0x1b4c147862894bb 0x86c16a4a5f8d9e 0x296429a42d585ae 0x10742b7847f05af) (w 0x298e2f786b294c3 0x1842532c30f06f5 0x299e35586af04b6 0x1dea534c2570d65)) (q (w 0x286e20180011436 0x29ae16d82e11439 0x29b6365831f0d2d 0x29be03583cf0371) (w 0x862538c0230011 0x1bc4461499b9336 0x10242d04a738dc6 0x12e42e3459f8b3e)))) (q (q (q (w 0x29d602f84a88b43 0x14d253bc7cd0fe1 0x146c3314a7989e6 0x29f6277856d14f7) (w 0x29fe355825b0d5d 0x862540c07d1055 0xa044cd46ff8dfe 0xd541ac851308ea)) (q (w 0x6840d186c30d8a 0x1db438c881107ee 0x15cc23c856c8503 0x16d408081cc88eb) (w 0x1c6640a87208a27 0x24c636e89310d49 0x24d42e14a838cda 0x2a164e4881a926b))) (q (q (w 0x1b8c2bd86dd0ab6 0x1d4c1974a878b4a 0x1d4e26d82e30aba 0x2a2622884531435) (w 0x7941dc81670501 0x11042f542818dd6 0xa3c3674a8b888e 0x15a402f8462951b)) (q (w 0x26d40e84a8f8ada 0xee41fb4a91865e 0x197c3494a938dca 0x12143154a95862a) (w 0x2a661648644952f 0x2a6e01084450081 0x1eda54ec5ff0c91 0x135c50d47198e32))))))) (q (q (q (q (q (q (w 0x17bc32444dd89ba 0xd6c1fd86a7054a 0x190c1458a968f6f 0x24a42e34a9f8c92) (w 0x2a860b281cc9253 0x31c061801b0081 0x2a8e21385388037 0x2746253802513a1)) (q (w 0x2a9602f80590949 0x1e42553c259007d 0x422a87030ed6 0x1f2e53b87ca8f23) (w 0x1eba178c2f10cc9 0x26d419749af935e 0x24a649481cc94ef 0x2aa611a86030bcd))) (q (q (w 0x170a555c4af0b8d 0x92c11d4aad8a9a 0x1b7441087ae955f 0x206c36e48218a5a) (w 0x2ace2c489349563 0x206a55ac57b1269 0x204e36e8813102a 0x1e14201481b8d7e)) (q (w 0x2ade01781528f0b 0x1aaa3b7c76f0d89 0x24bc2e0463d8c7a 0x1f343d74817902e) (w 0x208608788208f5f 0xe44497c70d1045 0x1de43ad43918dba 0x1b7419788230eb7)))) (q (q (q (w 0x14cc01585348ef3 0x2aee10089349573 0x2af625280270941 0x14ca55fc75b0665) (w 0x10ca560cab90862 0x732561c4a1157a 0x250c36e4ac5821e 0x1f44406877a9287)) (q (w 0x17c42ec477b8806 0x179c12686b2958f 0x8d42f34ac98c0e 0x1dfc2014acb8c0e) (w 0x179c016842e8eff 0x10ac2f6442f8bca 0x179449e85ec959b 0x2b3e2ff86aa927b))) (q (q (w 0x1b3a568c025094d 0x9443084ad38cfe 0x2b5e33586c295ab 0x100a56cc1730abd) (w 0x16c436e47838f06 0x19a418a869695b7 0x9f44a64add8cc6 0x2b7e40386a0929b)) (q (w 0x100a40bc8170db9 0x1f343dd4a45948a 0x2b860c885728f77 0xcba497c92f0db9) (w 0x3cc2904ae3821e 0x2b962c686ce8a43 0x1712497c92f0719 0x24ce2bd8adb1266))))) (q (q (q (q (w 0x2a1636e8a850ab9 0x14ca56dc5ef0c89 0x17fc3214ae7884e 0x2bae03f81ce95d3) (w 0x1aba576c34b07f5 0x36c4f0436586ca 0x278628d8a6c81b7 0x2492493c6e7124d)) (q (w 0x16ac4b949258de2 0x279e08c89e692e7 0x256a48bc5b1122d 0x1bb42d0495b8dda) (w 0x25862d589608b43 0x24a2536c5a51569 0x1b944eb49298b56 0x24ce2d5893293af))) (q (q (w 0x24b2c6eb12c9 0x1c0c00047018e02 0x1bde37b80008e07 0x237dc6fb0001) (w 0x1cac10c40018dfa 0x1cae39782188dfb 0x100a10cc7330431 0x208c36e44038efa)) (q (w 0x1b7640f86dc8e5f 0x1c4a38dc8150e35 0x1f3438e47138f9a 0x1cce40687d08e3b) (w 0x1cea3bec80d0f0d 0x203c37b473b901a 0x100e40784028def 0x1caa37dc8030df5)))) (q (q (q (w 0x200c3bf472b9006 0x63f480008eff 0x1e3a3c3c7c30f15 0x1f0c3d2478b8f86) (w 0x1c063e187008f1f 0x1c5a3c1c7c30f05 0x1dac38147178ed6 0x1dae28b8a948e07)) (q (w 0x2b123d2c6e512d9 0x1b8c53647c38b6a 0x1f462da88208f9b 0x24ca3a9c5ad0ea5) (w 0x86c4ff47e98dc6 0x184c401c62b0516 0xcde19b8974901b 0x191a407c3a307ed))) (q (q (w 0x17dc4cd4815890a 0x1c3c3b645f78bea 0x2086380874e903f 0x2b0a411c45d0add) (w 0x59c3e1493388b2 0x27fe311861292db 0x19a2536c51514f5 0x73a53dc6650a2e)) (q (w 0x119254ac49b0e4a 0x129c2508ab580ba 0x1924145862a958b 0x41c3814aef8c86) (w 0x744579c10d15e3 0x2bde1db870495eb 0x2ac257cc681159d 0x1dbc1fc4afb9392)))))) (q (q (q (q (q (w 0x2bfe40f83fa95fb 0x17bc1fd891f0d4d 0x2c063238643054a 0x199a581c7030f4d) (w 0x17fc54f4b0589aa 0x185c1528afc960f 0x2bf62ff86430c92 0x1b543018289059d)) (q (w 0xb3e31186430c8e 0x2c26093812d0011 0x14ac0af84d50ad9 0x2c3621685389617) (w 0x2c3e4a987270399 0x1b0a588c77707ed 0xdd41104b139022 0x207c1fb4b1586de))) (q (q (w 0xc21984a6962f 0x2b0c2328b1980ba 0x2c7616c86569637 0x14aa58fc0f90a6d) (w 0x940044b218206 0x187c3c187e49647 0x17ea592c27f0fcb 0x88237cc6f90fba)) (q (w 0x18644cd4b278796 0x1e3420d4b298c36 0x1a2452f4b2b8e06 0x2cbe0af856e965b) (w 0x14d2598c6890d9d 0x19ac3574b3389aa 0xfec384863a966b 0x59c2bf855c8e13)))) (q (q (q (w 0x2ce60138538966f 0x205a522ca4509c9 0x9242fd48178962 0x2cf608e85349677) (w 0x2cfe2cb85990815 0x148634284eb0a41 0xb2c5a0c2c50441 0x2d1610083f69687)) (q (w 0x14dc29980e309fd 0x187e3f1861e968f 0x1f8e21186010bc9 0x190a5a4c5c90ca9) (w 0x19125a5c4430882 0x14da5a6c647088e 0xedc10c4b4f823a 0x1a9c184867a96a3))) (q (q (w 0x2d56275866296a7 0x2d5211ac2350bd5 0x2d4c3504b558d0a 0x2d5e091853696a7) (w 0x19925acc4230bd5 0x11ac24a4b5b8d0e 0xd6410c4b5d88da 0x14b406884e696bf)) (q (w 0x11ec2314b618a52 0x1a8459d86a496c7 0x2d9607180089677 0x1dfe3bf87bf0b15) (w 0x195432980d709c5 0x138e0968b0c81af 0x2532329c7e30815 0x17c431a863b08e6))))) (q (q (q (q (w 0x253620685368f7f 0x170a586c4230a65 0x17aa4bfc6c312fe 0x108c3008535067e) (w 0x2da602186f296cf 0x2dae2f684430bcd 0x286a5b6c3970da9 0x10b429b4b6f810a)) (q (w 0x2dce3aa81cc96e3 0x225bac76d07f5 0x3aa5bbc1210232 0x39c27e40eb81da) (w 0xe944894b798ade 0x2df6209852896f7 0xa025bfc69d0d85 0xaec1fa42818afe))) (q (q (w 0x19dc33a8b2906b2 0x18d22bfc6c50d86 0x11045a34b818c32 0x108c5a34b83880e) (w 0x3e45994b85880e 0x2e26227856e970f 0x1c07384630add 0x8825c5ca8f09fa)) (q (w 0x1dcc1fb4b8d878e 0x163c20547739262 0x19ac3564b8f8b26 0xfdc36183431723) (w 0x1f3c3e387771382 0x1f1e57e84ab0b8a 0x1f1a57ec12916e1 0xb9c32b47c78bfe)))) (q (q (q (w 0x1c2e38589529727 0x179c2f2802d0471 0x2e5e1a186ae972b 0x2b2435983391729) (w 0x41c29743398bce 0x182c2054b9989be 0x2dbe2568b6e9737 0x2dc25cec6050bc9)) (q (w 0x4044944b9f825a 0x2b3c28d8a5a9253 0x182c52d4ba18bfe 0x2de42b44ba3880e) (w 0x2e9618b822096f3 0xfda5d3c3770d65 0x60c2b64ba9874a 0x2eb61d283f89757))) (q (q (w 0xd0219cc5ff0671 0x1b4a5d7c34305b2 0x1b125d8c68b0786 0x17bc2ee4bb38c62) (w 0xd8c3574bb58d56 0x2ee61b486b2976f 0x8825ddc03702b5 0xf5c1104bbd8d16)) (q (w 0x12ac3244bbf87aa 0x2df626d8b7c9783 0x1f1a5dbc683176d 0x11ec2b44bc3874a) (w 0x3e429c4bc5890a 0x2f2623f840a978f 0x199a597c575165d 0x17325e5c68305de)))))))) (q (q (q (q (q (q (q (w 0x1c405e477b8ef6 0x1b441e4859c979b 0x1b425e7c67f15a6 0x188c5694bd18c4a) (w 0x109c2f24bd38816 0x2f5e22c8b7897ab 0x24fe214893f0a6d 0x225ecc5170815)) (q (w 0x2f7604b8bdb8126 0x2c825efc6890815 0x2cb42054b218a82 0x2f5e2048bd6965b) (w 0x2cc64dd8b310815 0x15ba4a0c941094d 0x5c20d4be1971e 0x2d1a5f1c52b0a52))) (q (q (w 0x12925f2c407083a 0x19b43614be780b6 0x201e40385c297d3 0x26325f5c4030f11) (w 0x101c2ce498d87a2 0xadc15d870497db 0x1946328832e97df 0x19e25f8c10f03a1)) (q (w 0x157233cc7830ffe 0x143433c4b339666 0x49c29a4679861a 0x1a043314bf389ee) (w 0x1afa5fbc4eb17eb 0x190a33cc6c50cf2 0x12f45174bf988f6 0x13043058aee945f)))) (q (q (q (w 0x13045294bfb8816 0x2ff627b853494a7 0x19225ffc4ef0cc5 0x2ad42534c0184a6) (w 0x2b1255ac427133a 0x11ec4014c03883a 0x301618882f69007 0x184a5fccbf915dd)) (q (w 0x2a9400448039006 0x302623c8a58980f 0x2b32605c7830ffd 0x13e45d54acd846e) (w 0x8dc21585ea9757 0x14dc0718ae6981b 0x2b7c2e34c0f884e 0x1fe63d787f895bf))) (q (q (w 0x304620486230fb1 0x1aca609c6250441 0x305e3038c1586f2 0x8e25cec41f1739) (w 0x27cc31a4c198496 0x3076240840a9837 0x307e30383690d59 0xfea610c4090c51)) (q (w 0x1db42e386a70c66 0x20743878987123a 0x1f2c31d4c2392a6 0x168625c85a10f97) (w 0x14aa612c421094d 0x5ec0ef4c2789b6 0x30ae26d85289853 0x13cc616c41d0a65))))) (q (q (q (q (w 0x30c634586ae985f 0xe3a619c6870da5 0x189458a4c358e1a 0xdd61ba86b2986f) (w 0x25fa61cc28b0da1 0x19d4594497f8b12 0x5a42ae46758cee 0x30f60148b649877)) (q (w 0x99a61fc4290a6d 0x22620c6fd0e76 0x162444e4c438122 0x143c1834c4590ba) (w 0x684121827b08e2 0x127c2b941a18346 0x226a0d1c4f50a72 0x15343e6427b86b6))) (q (q (w 0x15ec4c58bac860f 0x12a425f846488e3 0x10a42b384a8893f 0x1dbc5d6450f94ae) (w 0x262e2a2899a8edf 0x311e0b5816f0e05 0x31261aa83b307ed 0xecc1fb83090d85)) (q (w 0xa9c15586fc9897 0x5b40b88700989b 0xe7c1a983f6989f 0xa9c155821898a3) (w 0x30660128c1898a7 0x1e4262ac3110da5 0x1ed42ad47918092 0x302c5a947b58b86)))) (q (q (q (w 0x2c9e1e78b269817 0x2a6a62bc6f112a5 0x316605f80c304aa 0x3660df80d90385) (w 0x31c12e844b0035 0xbbc341866498b7 0x317e144864698bb 0x73a54bc6cd152d)) (q (w 0x102a630c1670b62 0x1640044c63883e 0x319e0fc885a98cb 0x129a634c09f0949) (w 0x31b62148c6b812e 0x14da637c9bb0ad9 0x19a2638c533187a 0x11dc2664c738b9e))) (q (q (w 0x15bc28a8bc898eb 0xc5417b4bc98ae6 0x31e6334866318ef 0x8824fcc9f9094d) (w 0x13cc3344c7b850e 0x198c18a866898fb 0x9d450e4c7f89e6 0x31fc17b86689903)) (q (w 0x94411c4c8389e6 0xfe2642c5e50bda 0x17420fbc3a303ee 0x9943804c8789ee) (w 0x1c341fa838f18a6 0x1f6c17082db0eee 0x8b436d85df0eae 0x277c5068a128db7)))))) (q (q (q (q (q (w 0x1f6e21385ec8eaf 0x283c506c12511ad 0x283e4ef8a130b4e 0x1d5c0c581a311ad) (w 0x277c50985a7145a 0x1b6c52141a3941e 0x14e42e4840d085a 0x1d8451484f31906)) (q (w 0x14e61d18a2b0016 0x212429b802102b5 0x7ec29c83430696 0x143c51588a110c6) (w 0xf941f385a90012 0x77c0c6817f02be 0x68c1f088bb145a 0x14e62d388d713be))) (q (q (w 0x12a425284411791 0x2422f818d0db7 0x28b40d18a130252 0x14e629c89df140a) (w 0x77a3abc4230815 0x68c29c818b141a 0x68e2d38a2d13be 0x28b229cc4271909)) (q (w 0x28723b0c9df0332 0x1672113c22f044e 0x281636986d1090a 0x283617d83150d59) (w 0x28b2507c2e30cad 0x277c0ea87610a1e 0x298425441d58346 0x30fc004845f094a)))) (q (q (q (w 0x1bf2287c53509ea 0x2fac20c47618e76 0x28ae1f388969453 0xa72521c7f50cad) (w 0xb8c1964a618e8e 0x68c0eb850e97d7 0x2bb20eac9df03aa 0x754516450f8562)) (q (w 0x28b6213853683ab 0x14da527ca4f0815 0x7545094aed8886 0x284e33686a283ab) (w 0x102a644caed0815 0x25bc6014c8b9342 0xabc5d64c03880a 0x277c0ec81d4991b))) (q (q (w 0x68e2d388d70346 0x7560bf85950add 0x2b8427e85150add 0xc003813483b3) (w 0x2b8628a84fc93bf 0x31ba51dc4211475 0x129a647c40b09de 0x32462608aef0886)) (q (w 0x27d2649c4790949 0x11942544c95813a 0x32661478220992f 0x10ca64dc64d0ba1) (w 0x19fc1784c9d8886 0x327e305864285e3 0x3286040808f1051 0x328443c807d1061))))) (q (q (q (q (w 0x328e04789ee9943 0x20ba652c10f0a55 0x218a653c87703e2 0x32a6450887902ca) (w 0x22ac441816510d5 0x32b60878a909957 0x126a657c6ef11fd 0x32c646588eb0826)) (q (w 0x1ac2659c2b11165 0x23c43b46b1888e 0x1c0439f4cb59166 0x159428a84fe996f) (w 0x201e40386a49973 0x22d645c84131169 0x1a4a65dc51509f5 0x17442f44a419482))) (q (q (w 0x1a4652086908bd3 0x290625984b91195 0x32f62bd857d10e1 0x32fe437854d107d) (w 0x3306472854d1099 0x239a661c57d10bd 0x32f665e88650b12 0x2142523ca471199)) (q (w 0x19fc3684cc58a9a 0x114c22884dc998f 0x1b44242862888a7 0x19ac5824cc98da6) (w 0x14d455c812e960b 0x11fc4dd859c9997 0x1342666c51b167e 0x1912267c4cf080a)))) (q (q (q (w 0x12c42e244d184a6 0x33462f88636999f 0xb2c1104cd38562 0x335e01c815499ab) (w 0x333436a4cd98422 0x17fc3224ccd8da2 0x33762f0853299b7 0x1b4266fc05f0325)) (q (w 0x2aea670c68b0786 0x338e0d18abb8de2 0x102a672c2530c95 0x142184ce78992) (w 0x1b4a674c4ff168e 0x15ec43e4ceb87aa 0x33be400867a99db 0x14da678c05f0339))) (q (q (w 0xf5c36c4cf3867e 0x150442b4cf5967e 0x15344254cf78a7e 0x197c07482fa99f3) (w 0x33e446d465f862a 0x110c56048db99ee 0x15044284cf78a66 0x48c43d4cf991ae)) (q (w 0x38419e8c7690f7 0x29ec27585350cc6 0x32462028c9098ef 0x1aca67dc60d13f5) (w 0xf9c43a4cfd8886 0x80c4144cff87c6 0x1c3c4024d0183e6 0x3c40ae4d03924e))))))) (q (q (q (q (q (q (w 0x341e047888e9a0b 0x34263c280830e05 0x2652346c68d0815 0x32e24cac3a303f6) (w 0xf7c44b4cb981ce 0x329e6808ca69a17 0x2eb2572c68515c9 0x16c456c4bad8dca)) (q (w 0x34062608c9e95b3 0x32925f4c6df17d1 0x16b46134ca58b6a 0x2cde2d88b36984f) (w 0x257a575c5b715d5 0x16bc5be45b18b62 0x2df62da8b9892bf 0x2fc25ccc6df1891))) (q (q (w 0x16ac62b4bf18b6a 0x315e3768cce9893 0x2d12667c6e719a5 0x86c67d4b458de2) (w 0x33ee3738d0299a7 0x24ca541c6df1505 0x1bb440b4933880a 0x11c62d28470902f)) (q (w 0x2b7a625c6e51895 0x16d457a4adf8dd2 0x2c063758b0095eb 0x2923dbc6eb0f6d) (w 0x4da051c0a30006 0x1482052c133000a 0x169c59041338b2e 0x14862d68c2a826f)))) (q (q (q (w 0x32322d3c5a918ad 0x1bbc28745ad8dca 0x205e2d488168a1f 0x2dea238c6f108e1) (w 0x1b9c3df4b218dca 0x2dee3788bc28f7f 0x244a3e3c6f10f8d 0x79c4384bc38746)) (q (w 0x29ec34b86649857 0x2ce60118b3898af 0x323600180050325 0x15b2681c3570df9) (w 0x9fc4cd4d0d8aea 0x234420988f09a1f 0x344e21885369a23 0x185268ac1f510c1))) (q (q (w 0x241230ac5e716d6 0x208a5b5c8f10be2 0x28ea411cc8f1376 0x104426e4d17813a) (w 0xc7e18f86ac9a33 0x240647685f11201 0x346e47485f111ed 0x3476321848915dd)) (q (w 0x65268fc5170a69 0x112c020419581be 0x1de24480769a43 0x2f4243dc87b1081) (w 0x1a52691c6250d22 0x19b447d46958a2e 0x25dc3b44d2591fe 0x25de2f886a28ed3))))) (q (q (q (q (w 0x2ae2693c4f30cc5 0x5843814d2989e6 0x6242b7416382c6 0x2b5e56b86ae9a57) (w 0x1b42696cbef0f09 0x32e436946918d22 0x30843494d2f8ed6 0x1aca610ccc90d22)) (q (w 0x1fe432b4d31888e 0x34ce1e18b8c8ff3 0x2fa2686c4d51a19 0x1b0a409c6df1026) (w 0x2044582c55d160a 0x34d64a9870f0f76 0x24b2589c70f1625 0x24b61a885430206))) (q (q (w 0x2269bc2e3065d 0xdec3574c0f981e 0x2a3654686d29a73 0x34ee463822d111d) (w 0x1b2635686c90c89 0x191a69ec60d0d65 0x102c69fc623199a 0x1acc30586af0d12)) (q (w 0x1b4431f86ac9a83 0x35160b288649a87 0x35026a3c1cf0b62 0x17fc5ca4d439a86) (w 0x34f45de8d42972b 0x26346a0cd410586 0x35260b288689a87 0x351c3908763071a)))) (q (q (q (w 0x353633f86ac9a97 0x1b226a2c1731a89 0x35046a182c90c1a 0x1b2261bcc370d93) (w 0x296455c4b15962a 0x35063548bd094b3 0xf4416186c90c8a 0x212a364cc37162a)) (q (w 0x14d2425c10f01fe 0x1ba43854b1581f2 0x1ba42a68934986f 0x20926a1c1a3108a) (w 0x353e43481f903ea 0x70c0de805300e9 0x3546374893680eb 0x354e0b4817310b5))) (q (q (w 0x228a6aac16710bd 0x355e42288750202 0x212c42181011121 0x3fc427484b9102) (w 0x29843974891845a 0x226c11688ee94c3 0x356e26286489ab3 0x268a6aec4431345)) (q (w 0x117c67b4d5f8882 0x199c2f080e10012 0x146c5368d291346 0x29e45288d5d0816) (w 0x3586279856d08ea 0x24ae2d3808f1255 0x1b7254ac5b71529 0x23c24d4d638dc2)))))) (q (q (q (q (q (w 0x43c1984d658826 0xa740238c809acf 0xac41fc4d698542 0x35b617083329ad7) (w 0xdd26b7c1210011 0xd8c09743758c0e 0x35c6003800306e2 0x6f40dc80730b35)) (q (w 0x283e26d8a0e9ae7 0x241e52589071179 0x225c6bac22d11d1 0x94c1684d778542) (w 0x2fc12a82d084a7 0xd3457f4d798186 0x35ee209849895ff 0x35f6148828b0185))) (q (q (w 0x35fe0b9807d039d 0x2d126c0c5810f05 0xecc57b4d8386b6 0x2e0625a8b8095ef) (w 0x1c2a6c2c04704cd 0x16043c24bb39766 0x36141504d878b0a 0x15245554d85853a)) (q (w 0x36062c28d809557 0x1c126c4c1910011 0x6e26c5c34f068e 0x1e42534d8d80ca) (w 0x28ce27c8a329b1f 0x2ca26c8c09713e9 0x30f2594c5450a92 0x117c2524d9388be)))) (q (q (q (w 0x9f43f24d958126 0x365e0b786f28fcb 0x187a6ccc5ff0d59 0x30d4397461f8e56) (w 0x16ac0f98b16986b 0x366e0388220962f 0x36763348a7b09f5 0x2c164e089c91609)) (q (w 0x2dca6cfc10b0de5 0x1b8c2d581730af6 0x34b625a8d2c9b43 0x30ea6d1cb4d1375) (w 0x142433e4da58afa 0x19f633f86d28a13 0xcb26d3c6c70d55 0x365a6d4c34f044a))) (q (q (w 0x36ae37e8d9782d6 0x29aa6cfc1051b3d 0x98c132822b044a 0x36be2a485c09b5b) (w 0x36c637e87330b95 0x19626d9c689145d 0x20042e586550a12 0x142637e87050e66)) (q (w 0x2a2c51e4db5844a 0x172c33886549b6f 0x1c0232ac7d30432 0xa723e9c0890106) (w 0x3a417b4db984c6 0x36f634286d29b77 0x18e431b843d0bf9 0x33ba6dfc27904fe))))) (q (q (q (q (w 0x862677c7050a1a 0x5cc5824dc18fa6 0x36046294dc38af6 0x5cc4d68dc29b8b) (w 0x100c3d985509b87 0x1ece3408bfe8aa3 0x191c32486271735 0x2ffe2638ce69737)) (q (w 0xc5c3684b9b9736 0x2d346664ce78636 0x45c0044dc78c8e 0x2d6e1768b5a9b93) (w 0x1a8c353850d0cf5 0x180426486489b97 0x373e10581be9b9b 0x16c26e8c2b11641))) (q (q (w 0xd3442e4dd3811e 0xbae41082ea9bab 0x356a410cc5711e9 0x63c0044c578c06) (w 0x1bec38a81789baf 0x1e0c23786c48e2b 0x314a6ecc34518a6 0x1c5c3d34ddb8e02)) (q (w 0x1e9e06a84e702f2 0x225a175c0d305d5 0xae41fd4ddd821e 0x1f0a6f0c3491bbf) (w 0xeea53bc10f14ee 0x1f44bd43bb8ed2 0x25ee1dc88628ed3 0x336a6f1c08f1191)))) (q (q (q (w 0x2e6a6f2c28f0512 0x32d44f74b9b858a 0xabc3b44de790ee 0x1c0439f82668ed3) (w 0x290652088368e7f 0x37a6434858911f1 0x8826f5c44b007d 0x2246274ded8c1a)) (q (w 0x183416586489bdf 0x341c4394df1898a 0x289c13d88429a0f 0x289c526884684f7) (w 0x29360818850944f 0x244a6f9c08f03a1 0x19fc47a4df58562 0x1a2c1b886ae9bef))) (q (q (w 0x37ee0b187849bf3 0x37f63dd85250ab9 0x37fe33f8a7f0441 0x1fba4a1c9430c75) (w 0x22468447ef845a 0x3184270850508d2 0x10ec4a5855d0abe 0x1c2c39789351392)) (q (w 0x13860b3857d1562 0x44e08986f70e21 0x2c3a388cc4f18a5 0x342649a89531bfa) (w 0x2c3c3d785570a55 0x20aa2abc953126a 0xabc6fec83b069a 0x2f02700c3f907ee))))))))) (q (q (q (q (q (q (q (q (w 0x2d0c3244bc18bde 0x2d8e0308b629c07 0x1f2e25887cb0b4d 0x381641e857b1065) (w 0x222206dc51f01b5 0xee447f4ced99da 0x73c4404e0790d6 0x169c4c489509c13)) (q (w 0x161c2c187849313 0x161e1d887048b07 0x1bca705c5450e61 0x12442af855b01aa) (w 0x23e2706c08d010e 0x5cc6844e0f874a 0x38460b98b0e9a13 0x20da709c3a310d1))) (q (q (w 0xb644974e15855e 0x38661ea82209c2f 0x2d826bfcd7f106d 0x1f4c5af4e1b886e) (w 0x1c9c14b85b096bf 0xe944a98b21186a 0x365c6264e1d82e6 0x38862ff86b29c3f)) (q (w 0x224a711c10f11ad 0x2c92712c8d3021e 0x2c9635f86c308de 0x157a713c4390835) (w 0x1c2c4e48e2988d2 0x6fa715c5791562 0x6446eb4e2d80e2 0x38be57b8d869baf)))) (q (q (q (w 0x38c600180050339 0x1aba719c1731115 0xf5c7164e358d12 0x122c06c8cf09c5b) (w 0x163c07981ba99e3 0x38e607881529c6f 0x38ee07883d50379 0x2eea71ec6030c91)) (q (w 0xe8c413436786ce 0x38fe6cf8c4c9777 0x2bfa720c0f102ad 0x315a721c6eb0562) (w 0x41c5874c578596 0x391604487d3189e 0x3872723c2ff18a5 0x19405f4e1d8dca))) (q (q (w 0x392e1318a6a9c93 0x29aa6fac6ef1be9 0x33c40df4e4d854e 0x393e171892e99e3) (w 0x39460fd8203104d 0x1aba6d7c4af1b5d 0x23ca729c3710d06 0x14fc3534e558562)) (q (w 0x1c0272bc6f1069a 0x12c44794e59808e 0x37566ea886e9cb7 0x3976447834d119d) (w 0xde61bc86070d59 0x2f0a72fc1fb10c5 0x27ea5e1c6f103f6 0x2382730c645051e))))) (q (q (q (q (w 0x25d2731c8f90af6 0x3996331866501d2 0x399e0ba81770e01 0x286a2b8c4d50ae1) (w 0x34642964e6989b2 0x17d45a94d198a56 0x15dc3ff87851cd7 0x1f3449a8e450e06)) (q (w 0x20c68c81c9020e 0x1c3c402853f0112 0x38a268cc81d0f5a 0x15e449a85c1038e) (w 0x2ac43e289c91a32 0x21820e3c53f0e1e 0x15f44304d1983ce 0x23244af88e89c53))) (q (q (w 0x39b61e88d229c8b 0x23e447986c911ed 0x39c637486e31cdf 0x35fe4548d7f1101) (w 0x219404781e71a8d 0x39ce45288c510fa 0x229c4558977115d 0x15f43aa8c6092ef)) (q (w 0x39de0f888369ceb 0x209e0f381f1104d 0x39e610f83cd1991 0x20da737c6e91cdd) (w 0x20b273dc8f30566 0x16c44444e7d83e2 0x319c4144e7f9162 0x23c43a4827904e)))) (q (q (q (w 0x79c5504c679142 0x35fe6bf88e09d03 0x211a741c1f11b41 0x2102742c1f303da) (w 0x2102743c1f30402 0x212442688451ba6 0x150408085569d13 0x7b40f3883e8aaf)) (q (w 0x21040fa885a9d17 0x153446741f59d16 0x15344574e8b9092 0x21642a689049d1b) (w 0x3a3674688449d1f 0x3a46431858911a1 0x3a4e47f858910d5 0x3a5642c854111b9))) (q (q (w 0x171474584b11229 0x7fc4204e978b86 0x7b44124e9983e2 0x3d274cce991052) (w 0x3a6e0dc81bf0a3a 0x3a7610782c107fd 0x207458787ad1615 0x32a45874b0b8202)) (q (w 0x15d45854e9f9946 0x2c2e2a081ed126a 0x39b2605c5111815 0x12c449b4e6d843e) (w 0x3a8e23c80629d43 0xffa73fce7f11cd 0xf3c74e4ea5964e 0x3a347408cbe9d3b)))))) (q (q (q (q (q (w 0x267423d86469d4f 0x11fc2cd4ea9956a 0x3ab627b80089d57 0x1f441981731059) (w 0x15aa757c1d1039a 0x2a0c47d4eb1830e 0x12c47484eb391fe 0x267275ac5c30b8e)) (q (w 0x24ec5738b851b26 0x18542138bd5127a 0xa8c02581ce8c2b 0x254c39787270e8e) (w 0x291c498493d8106 0x3acc47e4a479946 0x3ace2e887da9b27 0x3322508c70f1421))) (q (q (w 0x17c45084c399872 0x330e66188a49d6f 0x14ca68fcd1f0d25 0x12dc6054eb9881a) (w 0x24d467d8805096a 0x302e2f8870f1aa2 0x24d2752c20d1d49 0xb411d4de99bd2)) (q (w 0x250e2f889429d77 0x219275ec2b30b41 0x24d275fcaa1122e 0x1c3c3e28eb51d26) (w 0xef410683fe9d27 0x214c2a088d89d6b 0x21142a088a29d83 0x20f475e88fe9d87)))) (q (q (q (w 0x33ea75ec8ff16d6 0x350c4574ec58cda 0x30c22480409a87 0x9746904ec7817a) (w 0x1de14880769a43 0x36926bdc5b31af5 0x16ac7404da58b4a 0x39b63648e6c9d03)) (q (w 0x25422d9c5b31ac9 0x1b845c049518dde 0x2aae2d48aaa9703 0x36ba668c6e719a1) (w 0x87c6914d658dd2 0x16d62da8cac9a47 0x248a3b4c1ef0ed1 0x1bc44ca49238dd2))) (q (q (w 0x16ae2d58b72932b 0x24aa2d0c6ed0b41 0x1bc458b492b8b52 0x85e10b8dbe962f) (w 0x328a4c4c6f11311 0x169473a45b78b6e 0x16be2d78e0c96e7 0x15fa651c5a51b85)) (q (w 0x1694270457f8dde 0x16963748aaa89c3 0x1f2a2d4c5a91ac9 0x1bac57f47cb8dda) (w 0x2bfe0f38b729557 0x13825b9c6e31945 0x1b946ec44e183ce 0x32b625984969947))))) (q (q (q (q (w 0x20b415985f10b41 0x168645588a7115e 0x21a26b2c52b11ad 0x5a44344daf9b4a) (w 0x2daa6e1c92f1b7f 0x23826ecca111506 0x14fc4514dc39b86 0x28446ec89009147)) (q (w 0x14fc46e4d939b26 0x376660588f091bb 0x662ed80191451 0x1852514c40d163d) (w 0x2f543ed8a2d04a2 0x1856279856884a3 0xebc58fc1650719 0x2c36586840a97ab))) (q (q (w 0x2362037c06f0915 0x22ba46cc8fd0a7e 0x14fc46b4e0d9146 0x229c76288ac9ceb) (w 0x284a764c8b11156 0x245440288550be2 0x1c3c2a6890f1d1e 0x49c4e2490f9b26)) (q (w 0x3a1474388769427 0x230c76288be9d0f 0x3b360ff882e9d97 0x22f2767c3e71d0d) (w 0x2142765c8b91d96 0x243e765890f06b6 0x2112768c3df11b6 0x20ba769c89f0402)))) (q (q (q (w 0x16845908d510972 0x22da2d0cebd120e 0x37643e688a51ba2 0x12ac62c84a29d7b) (w 0x61c1098d511d26 0x236c2d08ebd031a 0x17c02980590c9a 0x160433b85f68b43)) (q (w 0x28441538d5108da 0xd6c5908abb1262 0x23fc47588ab10a6 0x2c2c4244677917a) (w 0x15d42b7845f1102 0xf9c46d89351d42 0xf8c33b8ebd11ae 0x3b441ef88db0c9a))) (q (q (w 0x3b441f186770b42 0x31ca2d0c3df11b6 0x168400482f309f2 0xf7c32686771d7a) (w 0x3b3c46d8ed107c6 0x331448745a187be 0x25242b4490f87be 0x13cc5f989498ada)) (q (w 0x19dc49a8ebd0aea 0x1684487864d07be 0xf7c1f38e8707c6 0x2c845cc8bee8b43) (w 0x2e042bf87850b76 0x1c3c4f9876d1022 0x24444238d63074a 0x15247468e8f122a))))))) (q (q (q (q (q (q (w 0xf8c2d0854d0a8a 0x1946e745a187be 0x221476288888cef 0x314c489490f90fe) (w 0x24d46c38d8115ee 0xd6468786369223 0x254418284b50d3e 0x1e1248acdf512ca)) (q (w 0x17e430c881315ee 0x18ec31c890116d6 0x17e62dd85bf0562 0x86467d866f0f05) (w 0x240c25a84b70742 0x37446a88df511e2 0x7cc1f3890e8c33 0xf9c44146198c32))) (q (q (w 0x1a842fa891103e6 0x186447f88eb1a4a 0x3b2c6c9835906aa 0xf7c38788051d92) (w 0x88c5d7461987c6 0x277433686570d46 0x22e446188bf0be2 0x1fac3b68914917f)) (q (w 0xac42a485450e1e 0x1fac45f85f91203 0x2ac43fa870f100a 0x15242a2881d0fae) (w 0x2fa416f8dc48bf3 0xe9432b81f307f2 0x22ac69288fb1106 0xf9c2fc88bd11fe)))) (q (q (q (w 0x14dc29a840d09aa 0x14fc2a488d70246 0x1db440887f50c32 0x16841ef870f1562) (w 0xe9445645f987c6 0x186634e866d07ee 0x374435e8ccf114d 0x37d449a87eb1bb2)) (q (w 0xf7c45d864d0e1e 0x18ec25b86748d7b 0x1fac2f88cfb19a2 0xf9c43f46758e1e) (w 0x19d41f38888917f 0x7cc45f8eb706b2 0xf7c45d82b10d7a 0x2f8233ac3e30bf2))) (q (q (w 0x19d447946bd830e 0x8bc0ba86f28ceb 0x2e044ee855d0e62 0x254c4f989390f76) (w 0x17c46b180430af6 0x230c44f8009116e 0x250c45f48fb9172 0x240415885bf03e6)) (q (w 0x2fcc2a4854511f6 0x13cc29b840d09aa 0x14fc46b81230a6a 0x16841f185f90cea) (w 0x22ea2d0c8f307be 0x79c44045f987be 0x333c30b86d68ceb 0x22fe20e8c8a8daf))))) (q (q (q (q (w 0x1fac33585750dad 0xe743878cfb126a 0x21fc70888de8daf 0x1b5c6fa48fb914e) (w 0xd641aa8d0e8daf 0x25944a88ccf096a 0x1c3c6fa876d0fd6 0x15142a489018562)) (q (w 0x211a36bc8e90dae 0xf9c440490f9d9a 0x6f2585c1f3122b 0xe459f8e2d1c32) (w 0x19bc67d4b6b806e 0x12dc48085451816 0x22480c2b11286 0x250e29f88d717e6))) (q (q (w 0x54e076820b02a5 0x21da5b5c0ed16d5 0x1b5c45d4baf9a32 0x235a2d0c3df0b42) (w 0x168236bc53f0a6a 0x23cc1ef88bb1616 0x48c75388408b43 0x245c6604b0b81f2)) (q (w 0x3e409188411d1a 0x3e4587887a97df 0x2fce275866690f7 0x22da639c20b0371) (w 0x7cc42d4c8b9c52 0x2ebe5d78cd183f6 0x220467dc1f31175 0x22cc0f988789a1f)))) (q (q (q (w 0x34962ca856c9a33 0x358e45c81f310fd 0x17da6c9c1f31101 0x360c6288a110742) (w 0x373e387876d06b6 0x39626ecc039017d 0x23da70cc219001e 0x15ec5d945a18b42)) (q (w 0x1c3c4088b21074a 0xbcc27c86689767 0x254c3dd8b329c53 0x38b658780f91667) (w 0x344a40fc81f13ed 0x286a689c4ff080e 0x148408681070822 0x1845f34e59984e))) (q (q (w 0x3a4e731893497cf 0x1a841ac85f51221 0x24743368a831732 0x3a9e387876d103a) (w 0x221475ec1c70b61 0x257c72c88789d8b 0x231c6e9887e92bf 0x1034562895f114e)) (q (w 0x3b14456495f8a42 0xf9c608895f11da 0x15dc2bc84ab1cc6 0x14fc49a8d510aea) (w 0x1ebc393804311ae 0x23b62d083e312a6 0x257e44f8e1110ed 0x21ec42281731081)))))) (q (q (q (q (q (w 0x4ac091895f0f6e 0x1db440e891d01f2 0x354425585230e1e 0x113c25284309cb3) (w 0x135427f8561080e 0x16c403c85350a6e 0xf9c44088a902e6 0x1eec39380071cb2)) (q (w 0xf7c6a884ab12a6 0x4ac47d4e598b42 0x4ac5f748fb81f2 0x33b403e8e7e97df) (w 0x131461b8e050af6 0x73a406c80d0956 0x177414c822702da 0xfdc15383550d3e))) (q (q (w 0x10c45d88811226 0x20743eb89530e4e 0x14dc206870f0eda 0x2034369839d11d2) (w 0xf9c20384090862 0x14dc27f85170a2a 0x39642a68bef0dae 0xf7c4a9872711da)) (q (w 0x10c61f185a1000e 0x210234fcd130a69 0x2112476c8751b9e 0x257c4768e110f6e) (w 0x247407c812311f6 0x15dc387876d103a 0x354425589350af2 0x23ee1ac8dde91db)))) (q (q (q (w 0x10dc26e841711d1 0x105e46b852d0a56 0x257e44481c71cfd 0x1cc2689cebd1101) (w 0x41c37987fb1cd6 0x1c9c6898cff021a 0x207448e87cd12a6 0x14fc49a85790aee)) (q (w 0x15e420b88e907ce 0x14fc3d789351aa2 0x193402188d712a6 0x1fee4ff840a882f) (w 0x35fa689c7cd11f1 0x192431282210596 0x2d6c3fd8aed0c86 0x354447684ab1a26))) (q (q (w 0x254c39385cf0b42 0x5cc4404d1387be 0x2fa6e7c57b1666 0xe410585b100f2) (w 0x22044b887fb00ca 0x23e443488511afe 0x13544548da51b9e 0x15345f786d70a6e)) (q (w 0x1eec1f38c771a26 0x105c2e789530e4e 0x105e2d083e30862 0x1e0c34e8c5307f5) (w 0x2a1c3858469164a 0x20443b6857b1732 0x10c62a485450e1e 0x2332234c3e712bd))))) (q (q (q (q (w 0x233672288851ba6 0x1e429085b11109 0x233456286f5081a 0x21044f387fa910b) (w 0x221644288d6919b 0x1edc2d888cd17b9 0x129445d8079013e 0xfec45d495f9806)) (q (w 0xa9455783410686 0x13b43fd8aed0c92 0x257c34f853501d2 0x3044232888511da) (w 0x171c2ba84ab07ce 0x1db42d08e930b86 0x1c9c38788050f8a 0x22a41ef89530f5e))) (q (q (w 0x23e2442c3e3082e 0x2334004495f9b9e 0x1c2c59984ab02e6 0x2abe2768008919b) (w 0x23342ba8c110816 0x5641058a06919b 0x192406e886902aa 0x111427f8e890c4a)) (q (w 0x2e0c5f28b4b15da 0x257c4668537080e 0x1b5c26a8da507ce 0x14fc2a688d717de) (w 0x1c9c3dd88a9110a 0xf7c20b85a112a6 0x11a4478488587c6 0x24f40e38af488d3)))) (q (q (q (w 0x1c9c20985d710f2 0x2b143ee8b3b12a6 0x1a8420684030f0a 0x19ac2948405086a) (w 0x29ec33284d50ff6 0x11a400482f30cd2 0x168431688d707ce 0x12ac393864d0b9e)) (q (w 0x170c2bb85790b8e 0x254c3d787cd0f8a 0x105c442870f100a 0x3ab429a41c787c6) (w 0x16840e383e711da 0xf7c1f18885082e 0x71e44284171286 0x1284202847b0c25))) (q (q (w 0x12f43fd4417958a 0xd6c52e44698812 0x71e0e388e08baf 0x2e6440985491b89) (w 0x1db41d28ea71642 0x1e3c70d47dd8e1e 0x2e641558c531222 0x24dc49a8b210b02)) (q (w 0x1ebc387876d0a7e 0x1db43b948cd92a6 0x360436147738e1e 0x2e641fb8c530d3a) (w 0x20443b683a51642 0x368a476c5490e1e 0x101c40149118d9a 0x200e49b84ab09fa)))))))) (q (q (q (q (q (q (q (w 0x24c452386bb1111 0x1db449a835b1b06 0x1f7442a46bb8e1e 0x1aec4228859109e) (w 0x2bba35dc0f90246 0x13a41f386bb1912 0x1c22e845f1006 0x12ac2d081c71176)) (q (w 0x1aee1ef83e3126e 0x3712401cea711f1 0x229c4788bad1732 0x22b4466890290ab) (w 0x14a421b88551006 0x1db449b893511ae 0x267c38789530f5e 0x15b42b784d50d76))) (q (q (w 0x22ec2a989350aea 0x1aee0e383df07c6 0x186436183a51151 0x1f763ee88a88c33) (w 0x2152401c8ed1159 0x152430c88030fba 0x23e438788110eda 0xf8c45d86bb0c33)) (q (w 0x48c6b246bb87be 0x27a411d47dd81f2 0x22b618a8c549007 0xd0407488ed85f6) (w 0xd6c42887dd1006 0x15b43b984d50686 0x24d449b85750956 0x254c3d781c71176)))) (q (q (q (w 0xf7c1f185a10d76 0x1b5c2ca8b0a8fbb 0x14fc46b854d0ada 0x5641908d1e9207) (w 0xfec1ce83430da6 0x279422282a507f2 0x102c0918aed0a6e 0xd02190cc1110a2)) (q (w 0x1a761a1869d163a 0x250e3248aed1375 0xfe41fd869d10d9 0x12ac4018943054a) (w 0x15d42ca870b1616 0x240c26a84e90642 0x153446b83e70bf2 0x1c9c3fb87dd0a7e))) (q (q (w 0x1c3c4a9881d0eda 0x71c35d83e30b42 0x104c42a88b48643 0x2334450469d91ae) (w 0x1a743ae8d111166 0x1db43d78529086e 0x1c3c4a98935126e 0x1a7646b853f0aa6)) (q (w 0x1a7235dc8b51165 0x135427c84f307c6 0x19341ef856d0ade 0x2b7234ec1c70642) (w 0x4ac58585cf0b1e 0x1c9c46b84f30a6a 0x24d44a9853f0a9a 0x15d40e3832107c6))))) (q (q (q (q (w 0xa945d6469d8d3a 0x244c3078a3e8fbb 0x1b4c312839d0442 0x200c1a0876b0d9e) (w 0x208c35d87730686 0x3e4294856f08be 0x254c3d788d70a56 0x15b426a83df09e6)) (q (w 0x12ac00485cf16b6 0x13cc46b853f126e 0xc8434e856d09f2 0x240a3b5c5a1038e) (w 0x235c27985350256 0x254c49a87270a7e 0x1a741f1876b0aea 0x1282190c1c70642))) (q (q (w 0x2fbc46b469d945e 0x1dae29f854d0dae 0x102434f83e71019 0x13fc4708bef080e) (w 0x15343b588d701ce 0x254c3938e930a7e 0x203619085a107c6 0x25fa411c1871bd1)) (q (w 0x22ec434866d13aa 0x60c47a88f91152 0x208e6eb88230012 0x208c1ef86191175) (w 0xc841ef880d1bae 0x1d2e139874a8c33 0x2a3a406c88511c1 0x391c489482393a6)))) (q (q (q (w 0x18941ce83d90f06 0x1b3c36986bb086e 0x135451c85030a52 0x61c552856916f2) (w 0x15d446b800900be 0x11b425589530f5e 0x16841908935126e 0xf8c1ef8619101a)) (q (w 0xd0c40183408d77 0x37c07288bb0ee6 0x24d449b85750956 0x18642d083210d76) (w 0x16437a46bb87be 0xd6c3b9485580be 0x21b607c887b1bce 0xd0c1ce8d2f0681))) (q (q (w 0x22ec3b98913110b 0x2bb44018649054a 0x148c0af83df10da 0x301c54784e90816) (w 0x12ac5098c110332 0xc8449a89370aea 0x168430c880d0d76 0x244c44283fa8d77)) (q (w 0x2bb432482a51176 0x30444b8840b1006 0x14dc3b6856509d2 0x66443d870f0a6a) (w 0x1aec29f854d11ae 0x1684190815f07be 0x19a230cc619101a 0x15a235dc0e501ce)))))) (q (q (q (q (q (w 0x170c26a88038aea 0x1c7c3d687c50a52 0x220404781cf0e46 0x104c0af805f031a) (w 0x2447488551192 0x71c19088d70a7e 0x252c0e68880901b 0x48c66285c30f9e)) (q (w 0x15a42ba853501f2 0x13cc0cc800900be 0x71c35d815f101a 0x71e19086190b9e) (w 0xc8610182011049 0x71c1f383df1a1d 0x21840fc882e838f 0x71c47b41f99ca2))) (q (q (w 0x1aee26f8e688c33 0x1b4a406c4c51b29 0x30fa436ca8d07b2 0x1a145f9487b825a) (w 0x22d602e84a6910b 0x20b2466c4eb0a69 0x6440ec49039776 0x11742b441d9800e)) (q (w 0x257e28c81549287 0x303a481c90307ed 0x2a3a4b8c4a700ba 0x2f5445049439286) (w 0x2b9a4bfc87910c6 0x3fc428499f89d6 0x76622f81d893cb 0x11344f4801f0471)))) (q (q (q (w 0x2ad24f4c6010bd6 0x25aa51fc99d08f2 0x942f54a47845a 0x10242778a8e94bb) (w 0x2c2e04d81de94f7 0x291e44c8a4711d5 0x2258ec12517f9 0x268a592c5cf192a)) (q (w 0x29943324b338eae 0x334a532c6af14fe 0x2e542ff85e70496 0x179e1328e4a8497) (w 0x5540ad831901ed 0x2e0e4b7840a8633 0x11825ddca271119 0x36fc4704bd588f2))) (q (q (w 0x9c011853697cb 0x23846e988c897df 0x1b7c37088fc97e7 0x68c0b9855c8dbf) (w 0x1eec44088e1180f 0x1c646034c0f92a6 0x33046714c55922e 0x11c263bc8b7109a)) (q (w 0x11c645d88370966 0x2304423854d1421 0x24d2644c1a31776 0x20c44248e8b03fe) (w 0x7fc3854cc58346 0x68c41b88510966 0x23a404787ee83ff 0x334e0d18881112e))))) (q (q (q (q (w 0x882688c1f3116d 0x80c418425b84b6 0x80c45b4d139166 0x80c41b4d1f9066) (w 0x21f26b2c8bb1a5f 0x78c43b4d119a22 0x78e6688861108e 0x20fc42e83511421)) (q (w 0x21421a8c1a310de 0x34d2668c8bb0402 0x5a469ac1a31c2e 0x1d8c4d68b049b07) (w 0x310c6be49ad8e42 0x191c242862b14b2 0x2c860d18b20960b 0x365620284070b35))) (q (q (w 0x11c64708e1508e1 0x368e464859f040e 0x76c17b83111b19 0x146c29a86670012) (w 0x166c52c85150a3a 0x36542cf8b0508fe 0x2c82188c3e7163a 0x23242388311054a)) (q (w 0x3902238cda30702 0x1abc13d8221023a 0xfd436183430cd6 0xb14387876d1022) (w 0x34bc18882a50596 0x29cc2cf857507ce 0x11c40f083a50702 0x1a0c56743118346)))) (q (q (q (w 0xf8418888ba88e3 0x2bec603431191f2 0x1f763ee864694b3 0x15d444081731a69) (w 0x2c1618883a514e6 0x24d458b89c116fd 0xa8a5bfc1a31562 0x1d0e0d1822d0e86)) (q (w 0x2c1645d8b0511c1 0x27ea188c3111101 0x27ee2ff8af91736 0x68c259875515d5) (w 0x2b5e1a18ad68eab 0x3aaa40ac47f1029 0x38b2575cb0715f2 0x2c1e2ba81730346))) (q (q (w 0x279c28d89750ccd 0xf7c40a83ff0b36 0x135441b8851059a 0x34d44e4839d180e) (w 0x5cc1c085751562 0x7840f681f10346 0x1b8c5828311160e 0x18345dc431191c2)) (q (w 0xc4618888f8960b 0x2c1e69a83a51175 0x68c5208d2f0e15 0x23dc2d4857e9773) (w 0x232445d83a511e6 0x254c3bb89c1130e 0x68c36f872f1562 0x360a2bfc3110aea))))))) (q (q (q (q (q (q (w 0x301c44043af875e 0x34404781d29a6b 0x301c2a28451148a 0x205c2d4817315b2) (w 0xf8447988f71102 0x252c4e489871192 0x148c3978ab112a6 0x15d40d186df0c9a)) (q (w 0x1146470857f0622 0xcc22bfc4f705ed 0x77a114c34f0452 0x4745b886df9886) (w 0x23cc5d9820110a2 0x68c45d8b1d040e 0x22ec4348bb91102 0x2c1c1d7815f02e6))) (q (q (w 0x299a1d7c3110aea 0xe94361866b1b2a 0x27042ba84511176 0x68c18883af1562) (w 0x2c1e0708336875f 0x22f25d9c0a300c5 0xebc5dcc6e10dca 0x360e1f083af8622)) (q (w 0x32840b989ad0b61 0x68c0f0820f1102 0x1c843b18b72935b 0x220474c8dd316e7) (w 0x11fc2438c5a9b1b 0x145466e8a6c98b7 0xff46c68c5b0b36 0x337635786ab06ee)))) (q (q (q (w 0x26b466e866b1625 0x68c2ba88c90b3e 0x1aac2f08662935b 0x232472d8da09627) (w 0x301c26a853501f2 0x32842d887211392 0x33760f0820f1102 0x12c40f680ff1b41)) (q (w 0x22044798851112e 0x363635783771192 0x24ae0f680ff1255 0xa9441b81f10f95) (w 0x2e9c1ff8e9d0bde 0x225c495885106ee 0x232444088f30442 0x33741ef8d8d0d06))) (q (q (w 0xdd42ba89ad073a 0x11441d783110b3e 0xdbc2bf43759b06 0xd9435786630cca) (w 0xebe52c888086cb 0x68c1d7445189aa 0xdd46ca8ac109aa 0x23ca1bac5751b06)) (q (w 0xc4618883750dc2 0x23821bacb130a65 0x238a188c8f90622 0x21a21d7c8c50962) (w 0x31e22bfc1a31876 0x4ae58e85350256 0x68c55889c90afd 0x17ac67989e88aff))))) (q (q (q (q (w 0x3afa370c6010846 0x1354440853501f2 0x68c4a987270afe 0x26b6212895c9257) (w 0xd4252cc1a30e1d 0x9ec1fa83a3197e 0x21921a8c9cf1912 0x13542bf88b71786)) (q (w 0xa942f78351167a 0x11fc24288150c86 0x15d44e78a590eda 0x1de444643518346) (w 0x2172589c1a31776 0x9ec6e187790746 0x2cf416c80f91626 0x167428a88850a6a))) (q (q (w 0x68c4e783e706a2 0x2d3c2648cc486a3 0x15d459f84230dc2 0x23dc55688509627) (w 0x2ab60d18953130e 0x1b845a784c903fd 0x15d45898b3f0846 0x7fe1888351139e)) (q (w 0x2ab255dcabb1091 0x2ab64e78cd10aea 0x10940ef8c43106d 0x171459f815f0966) (w 0x254c4e489870aba 0x2c4e0d185751562 0x1774153839f0bed 0x2aac2a284ad07ee)))) (q (q (q (w 0x170c2e2834d045a 0x239445b88df1126 0x261c2ba840d1626 0x1f5c397877712a6) (w 0x17de0d189cf103a 0x2f0e0ef84251885 0x22ec0af8b3f1a5e 0x32260d185750aba)) (q (w 0x2ac44e485f711c2 0x81408e853707ce 0x4ac26a88c9155a 0xc441a881ff0b9e) (w 0x68c58e89cf0702 0x254c4c38e9683ff 0x15fa1a8c9cf0346 0x273c1a88b3d09aa))) (q (q (w 0x12c4158899486a3 0xd4445b886511c6 0x33421a8c1a31192 0x17de2bf84d5167a) (w 0x265645b81fb10c9 0xd464e783510bee 0x17de4628da510c5 0xd460ff857506a1)) (q (w 0x108c5a78e8b1575 0x68c2ba88b3167e 0x108c5a78cd09577 0x261c4798b3f0b4e) (w 0x273c0d1857512a6 0xc441a881ff1576 0x232c48088ce9577 0x2f0c5a749018346)))))) (q (q (q (q (q (w 0x344c1008849023a 0x15740af890103c2 0x231c59f8ab11392 0x273c35b85751166) (w 0x272464449018346 0x14dc0d18ab11626 0x24045568205023a 0x7fc58e89cf0622)) (q (w 0x173c09584d506a2 0x2fa095c3811576 0x2468f81b30122 0x1114212870b1306) (w 0x12c4102811d12de 0x238c63b8b3f169e 0x7fc1a8812b118a 0x273c1888575163a))) (q (q (w 0x2ebc495412b8346 0x8161d18a1883ff 0x23842ba89cf03fd 0x1b8459f41ff8256) (w 0x31e4070866886a3 0x24646f344258a6a 0x14d421280f90ed6 0xd442e78d3509aa)) (q (w 0x1c9c38589350956 0x15d455889531392 0x7fc09589cf0702 0x1092370c1a30622) (w 0x1dae26a85350246 0x13241a885cf1a6a 0xe042ba8e87167e 0x4ac65381ff0622)))) (q (q (q (w 0x68c4e786e115f6 0x173c212435191c2 0x135429a8b0d0246 0x27244c38e971a6a) (w 0x68c1c08ab112a6 0xc442cb85990aea 0x15d42288b0c8dc3 0x68c2cb8599139e)) (q (w 0x34d43b58e8688a3 0x68c1c08ab11392 0x15d437084510b9e 0x7fc09589cf0622) (w 0x12c461b41ff86a2 0x231447288e31a22 0x15d4095835103fe 0x344550412b8346))) (q (q (w 0x68c4318879148a 0x12446a3888083ff 0x38ac21d850503fe 0x34d42af85c50b86) (w 0x254c4e48727130e 0x7fe0d18d531562 0xd46076811902a9 0x1bf2228c40517d9)) (q (w 0xac41fa449186aa 0xc5c08e837a8ed7 0x22142f08a050a6e 0x1d341f38975138e) (w 0x2c7433f8a7f0d56 0xf9c4ba86649203 0x19fc58e89010b9e 0x2ecc00449018e9a))))) (q (q (q (q (w 0x84c1bd8b9f18b6 0x31544404919890e 0x264c6a285aa9257 0x31c520892b10fa) (w 0x14dc07c814f029a 0xdac4ba89c70bc2 0xf6414482851232 0x281423f8487062e)) (q (w 0x135427b85150b3a 0x2f5453f85ff06ea 0x15d433f86ab0e9a 0xc440958901032e) (w 0x352c44042858702 0x84c144801b1942 0x121c1ce836b07b2 0xb644ba830f08fe))) (q (q (w 0x199427b859d140a 0xa142e78ac116aa 0x240433f8a7f0e9a 0xe04188812b08a2) (w 0xe044808baf0346 0xcda00dc3110256 0x173c67b866509ee 0x6c59f860515da)) (q (w 0x19fc355874d0702 0x22f200dc3110256 0x243a095c6ed0de2 0x1ba439442858642) (w 0x68c1c088e51ce6 0xcdc32681fe866f 0xbdc1e683fe83ff 0x167444289e712ea)))) (q (q (q (w 0x209c0fa82cd102a 0x148c73781ff03c2 0xe0431686b70aea 0x6c18883e107be) (w 0x199c08c82f6866f 0xdc4c047298a6a 0x145407b8a05131a 0x209c0fa872909ee)) (q (w 0x15d429181ff03c2 0x27c41f083df0702 0xc4400d83371cf2 0x1ca658685ce83ff) (w 0x240620384050cc6 0x39bc487c1a3181d 0x1adc2ba862d07c2 0x6c59f890109aa))) (q (q (w 0x306a48cc1ff0622 0x35f42f787b91482 0x16454585eb0aba 0x6e4004823902be) (w 0xffc1bf814b12ba 0x135430b86e103c2 0x14dc66482910436 0xbdc33285cf0846)) (q (w 0x1b4459f890109ee 0xf4c61c83e111e6 0x39e40ff89f107be 0xe04188801b1232) (w 0x7fe47081a30aea 0x17da1bfc3e10035 0x21a22fbc1a315f6 0x254c39388811d02)))))))))) (q (q (q (q (q (w 0x14d407c89f10346 0x15fe4f8857e8ccb 0x238c43e81e70b4d 0x29643e2857f10ca) (w 0x27c433284d50bee 0xcde1bf83370aea 0x23da1bfc7290849 0x13541f0890f0dd2)) (q (w 0xe0400d857506fe 0xc4419b85990d0a 0x7fe00d83df03fe 0xcde17b89751a09) (w 0x178420585150a65 0x331c2e784850c0a 0x1aac53f8365131a 0xe0400d81ff0cfe))) (q (q (w 0x397c459401b8622 0xc464ab88bc83ff 0x244a1b2c27b07f5 0x1bac461437f8346) (w 0x23422bfc9cb120a 0x6c45445f792f6 0x1b8659b88688ccb 0x22da394c3dd0cc9)) (q (w 0x22023dcc8e70dca 0x22a2480c869166e 0x8b4415490f87ca 0x6c4874913906a) (w 0x10c42a28a44921f 0x1c9c0e7816d11ee 0x1c2c4a9843b095a 0x23c3268523126a)))) (q (q (q (w 0x18b446488810346 0x15d43328a7307ca 0x238457588f91176 0x22a41f28d0e8863) (w 0x38fa218c4310036 0x225c6698919809a 0x2204543855d0b6e 0x23e45608c4b09aa)) (q (w 0x1c3c4e489c10eda 0x232445d81a31562 0x10c46ca857514e6 0xf8c4878d0f121e) (w 0x42c38a470f8cca 0x24f42db81cf020a 0xf9443e8d11011e 0x67c11689530e4e))) (q (q (w 0x224a495c1a3114a 0x237c3dc892b07c6 0x10c438788c5114a 0x10c6394859f0036) (w 0x1c2a387c3dd1151 0x232445d8d931cb6 0x22a42bf857507ca 0x15fe0d1801b0862)) (q (w 0x1ee63348ab912cd 0x604495c26d0735 0x88460b8ccb000e 0x255e4c781b8927b) (w 0xdec0a6814b0232 0x166c243893d0436 0xdd4359851b0cba 0x14cc1f185e107ca))))) (q (q (q (q (w 0x22a45e585351572 0x24f62bf801b0b3e 0x25ee0d18e5b0931 0x14da4c0c08f1101) (w 0x1abc2f082211ae2 0xf9413486ab14fe 0x260e4c880090736 0x329c650894b1c11)) (q (w 0x69c2ae80bf0f7a 0x69e0d1857502be 0x29fc357821f06f5 0x740d3839b04da) (w 0x2bf45b88bef0242 0x121c4c183e30006 0x198432d859b08fe 0x24f426a84f70a2a))) (q (q (w 0x6c2cf857f1152 0x220448d88ba834f 0x3e406389071942 0x9642cd853508fe) (w 0x146c32d834304a6 0x29cc7438a7f0d66 0x181c1f28c170346 0x6bc0db801b1152)) (q (w 0x69c1e283c10442 0x6c218859f1152 0x3ab43dc41a78afe 0x25ec3ca86dc835f) (w 0x884134806300f2 0x2b242068991035e 0x31742438a73190a 0x6be0d188a91192)))) (q (q (w 0xc2168c710bd9 0x6be45483e3035e 0x68c2e289c31175 0x29b40d7859a836f) (w 0x167c00d857f034e 0x1ca4470843117aa 0x22ec72a8cd2834f 0x6c45488c907ca)) (q (w 0x230a0d3c431034e 0xf8c0d38bb9195e 0xf74218801b1152 0x2b0200dc01b1152) (w 0x224443f41a78a2a 0x8b444c41af845a 0x29fc69c426991d6 0x9b628a851b1796))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,59485062437019035034756677438475403335),(13,9298253509369731408078),(55,71334740861516989502693515),(58,544755279439118145865691332752),(59,130302598029450),(81,113260302041231),(82,963870386419859607),(107,916177787583101432530488442964),(108,8117414157133615882380),(109,134702188167317),(117,63475173277808086433841299),(137,25993897478173524536410118),(149,16107700353),(153,9335146994218279608473),(155,1540278906819895321),(169,55616380669045303061651592),(177,1841989291971141638),(202,8043492070650799120522),(203,981886983952629915),(204,120407194820742),(208,386576056749472643801173466243810168381466),(209,95),(211,8486497687635838484680),(215,8486213926214093299735),(219,58033162122360220241231904),(227,74961887142613322904313950),(234,1139531115805270173),(236,8929210537655454359691),(241,864778000343957537),(250,86871888822305),(251,96718788228419618215272465),(252,105563586428961),(255,927847086824210465),(258,124524082079556089770410013),(267,911232676960712175905661231149),(268,222104838832168),(275,3800263490556664102922),(276,11437526317883373985814),(282,1044962120432017577),(293,9298280541963484414134),(296,74962330121229603585056975),(297,1080969476101775532),(301,128105521250476),(308,1080990366620844071),(310,616567589962081218488046108824),(317,1116992773347090489),(320,1020100375767538236669171064861),(322,105563317993505),(359,626470506182420868841535438992),(362,131954281685136),(363,995413728840712342),(373,34456525915544701768908806),(376,9335174031210079281335),(387,563016479981961241),(392,8855301932278463569979),(396,64078972100324597892792456),(399,1121523863249158325),(400,83572547919905),(411,460568707343608968540253733000),(412,136905372786914),(424,7932820613957418115208),(430,36269877760486248263516184),(434,792356585258758943291015036960),(435,6752269527285920612497),(442,9187577560622601789650),(444,1121530463137374361),(447,576496490458251296),(456,4722789853673566847002),(471,1080983771161509969),(477,37478951172067865624117276),(479,1139544860908855483),(513,216059672625224),(523,74962293182698311858643142),(530,8966135551550222188726),(535,8560329705974331457736),(552,121510666248348),(553,27506272503543844001349638),(564,76473708761179823164465352),(568,1121529914053157045),(570,120410617782426),(584,14315218372491477352488),(591,65894168840374084862853258),(615,131955422773392),(616,1085497268139139241),(622,27506272503542194532073478),(624,576523980329181213),(625,1040449725516931207),(644,7504798598752878630140239046606888),(647,11806425149669825052697),(649,10551929440923711389721),(656,12618090910408166268998),(668,8523413693780991590534),(680,36271058496239748084465688),(683,38689094625429387980562457),(696,990912328102002771),(705,224306613780509),(707,15089729419808250069021),(720,74962256289190918019350622),(722,1585333594590093344),(723,1585329197416046624),(724,1585333595462557769),(725,38689020788883260604366870),(726,11806479192865621934097),(727,117580801518802893183508495),(728,10551947470165694996494),(729,12322888959833657655327),(730,26296202859679909463449614),(731,576504185160458262),(747,113643749955257344492838937),(755,2176963526717664985094),(756,1089998668676251814),(763,9298086840439994327101),(764,1499200),(777,9150670557827942711496),(778,1094495670428688586),(780,9150620989088540393566),(783,4132561606655254822952),(798,1121530463809020113),(808,93696068076206599713513494),(809,8892371099301170544844),(810,1000367381845531651190460612648),(815,134704335896755),(818,8966113035201688486074),(826,10603470877),(827,66497856761726133561598091),(828,63140926257734053179022696360545189960),(830,1139547611231649980),(838,1139545409590984885),(840,9335169527061367193780),(842,1135041812513841332),(846,1085484072322023622),(847,599232500292500697545736077446),(856,1121530461661241528),(861,34759827421229969580310534),(862,986399382491603083),(868,139104932995265),(875,115458788237401),(877,986402131404865678),(878,28455207006),(879,48362899542837422411882630),(880,12765849529274463830047),(889,213856219643910),(890,8486466158039661658246),(891,216055242899462),(892,33853797224871843798024232),(893,218254266155014),(894,213308745809960),(895,34456525915544702910005266),(896,222652312666118),(897,224851335921670),(898,224853617901608),(899,3449143),(900,316946806048744554688024018976),(901,576512435524599840),(902,3547451),(903,1581114),(904,27505460707176516705017862),(905,3514649),(906,27202970889757340920266758),(907,3350811),(908,2842911),(909,3416349),(910,3514653),(911,3383583),(914,2744607),(915,3514655),(917,218256548134952),(918,36270136028414079079350296),(919,28992077918),(920,213310893555784),(921,3187043),(922,990912324880752787),(925,3186987),(927,2140020494574620327942),(928,3383599),(929,576517380843585550),(931,3547439),(933,282266651374322594358569009170),(934,139104933011640),(936,3383607),(937,2332704912893443004169322554933270),(938,38689020784379660976996369),(939,1040449725651321031),(941,3547447),(942,986402131471908998),(944,164380478373928),(945,3416379),(947,96718788480624496352821280),(948,38689094508320954194771985),(949,11806492730053185994808),(951,2596457946921626782605488307961888),(953,5131994362031248947700329339093024),(955,3547457),(956,4722789852024635015190),(957,513464788983578696),(958,3187015),(959,37480131907821365445066780),(960,220457719136328),(961,222656742391880),(962,224306009833544),(963,3318087),(965,3318091),(967,3318099),(968,2878034390303264333830),(969,3383631),(970,3481935),(971,3514703),(976,3187027),(978,11806479192865622130736),(979,282277532887434866873424109578),(980,3383639),(982,3449175),(983,3514711),(985,1121529913046425813),(986,316941063208429079672444764192),(987,7626978365443625745080110658355225),(989,3514715),(991,7464233779847732961745848897241160),(993,10551929453568162258970),(995,5050916748228279681007576045551648),(997,4169432585602442068000),(998,68725584363552),(1000,4722762847470307696671),(1001,222653185146895),(1003,3449191),(1004,9335169527061367455956),(1005,1040455773166624934),(1006,792354471631075177580456271904),(1009,1085494518957662409),(1010,4132561611054912176177),(1012,562999986569347103),(1014,7084261359569871495198),(1015,4722830405312002261006),(1018,3416435),(1019,3449203),(1020,1544798451580682290),(1021,76473708761179823500034248),(1025,120410617757789),(1027,316949224343168706955740381216),(1028,1040449725315760270),(1030,1085487920612253835),(1031,96718788228419618752167965),(1033,4612231017210527318076),(1034,132505983885488),(1035,62128581705807),(1036,2892111),(1037,4722929496601989464156),(1038,28186771550),(1039,4722789856972504301585),(1040,9298276030114096889970),(1041,990912328639283339),(1043,86871888756769),(1061,963870386419859479),(1066,8486466158036507517062),(1078,76473561092630749182853276),(1085,118211393020039),(1090,1139544310817661106),(1096,8486186851288941322263),(1105,963872582959571002),(1110,139102986346675),(1114,936862535571259531),(1119,76472638732920062094139546),(1126,133605092925590),(1132,1117024663345430617),(1133,136353804386393),(1134,1135024762164027481),(1142,9335142493365619548306),(1149,96718788480624495413166097),(1152,12765858553518430576722),(1153,6490831634016568900885639239827472),(1155,131954281414705),(1156,113813011112078),(1157,1360113478563782673),(1158,2629919),(1159,8966113035201688486047),(1160,9335137990317962666160),(1161,1035927979517337616),(1162,1499166),(1163,10551947470165694996502),(1164,185710652966751841187747029015),(1166,3449209),(1167,3088705),(1168,316949224343213728106459562016),(1169,36574286111354382004453408),(1170,1585315452715278367),(1171,13872496542763753201752),(1172,316939249635182646605937590297),(1173,6936818042713188548746),(1174,38690090808156164995727385),(1175,4722789854223926706202),(1176,4722911482202540408888),(1177,8486488679886492393677),(1178,576512435524665376),(1179,576512435256164384),(1180,3481959),(1181,1117024664621293736),(1183,118211460325511),(1184,7674777891399758135430),(1185,990912328639299723),(1186,116562259992721),(1187,954876934080757899),(1188,990912328638808198),(1189,3547423),(1190,14429634631),(1191,1360143716006101034),(1192,1441214007528063008),(1193,28723642462),(1194,28411527819529241829228558),(1195,465521977957035217378201403526),(1196,114363101986887),(1197,12987016786332369494033),(1198,118210788794503),(1199,7859263322892843270280),(1200,10551947473466041819150),(1201,911162559004888571988586995760),(1202,1020099166546584232057572294688),(1203,1094477525801844870),(1204,8043712770668483002454),(1205,11437526296992653131814),(1206,86441553801710807428620317),(1207,118211527385238),(1208,69823399119559065517736070),(1209,1288059732078305294),(1210,837771247731761298),(1211,7626800101776549144912080545464376),(1212,1139547611231568050),(1213,1504334222239252494),(1214,106115288629401),(1215,777488611213829415970521333810),(1216,10603847695),(1218,55314591967526261657600136),(1219,3514721),(1220,4169378535259148582944),(1221,36573289906100810423828520),(1226,981890282352754721),(1227,716158662817759366),(1228,87421711769734),(1229,3099395317540793450536),(1230,1040449725382910154),(1231,1094501717474189519),(1232,1139531116141191322),(1233,133605361377478),(1234,3481903),(1235,932332543839166598),(1236,316949224343213723158590046230),(1237,1445686270402904086),(1238,118210990121095),(1239,2810167),(1240,1292563883072208918),(1241,2810143),(1242,2547999),(1243,1292563332980850710),(1244,7896026205551691227270),(1245,139103053766856),(1246,1117010367546597430),(1247,2892119),(1248,3416445),(1250,120410952876179),(1251,1139547611231699122),(1252,3416411),(1254,139104933011688),(1255,16644571265),(1256,7674777888648898789520),(1257,990912328639307915),(1258,1134992872366907451),(1259,4612109392529710120989),(1260,8486340029205837258813),(1261,138548934615101),(1262,13208413754460270542886),(1263,963870386017198219),(1264,136355885326525),(1265,66196252509633430609363084),(1266,83566574952471),(1267,118211795427475),(1268,8892371089404626256054),(1269,9150670557827942449320),(1270,8486340030308973068315),(1271,4722789838828884639758),(1273,3481969),(1274,1040445877024571527),(1275,11806492703664302718993),(1276,8043712772873949134986),(1277,76171514208777561468960913),(1278,9298244482376448442537),(1279,76473708761179823231574216),(1280,76171477306276163790143656),(1281,1116998273120780461),(1282,9335151499467107565724),(1283,864792845160382608),(1284,986406530055766216),(1285,3039543),(1286,75264561540079722029277330),(1287,111829918476942290041921591),(1288,4722911475605470642232),(1289,120410953146515),(1290,118208171532426),(1291,113812742193233),(1293,3099395317538511470598),(1294,1918659564040838266886),(1295,105561236906039),(1296,136352327213111),(1297,936862532081139847),(1298,13651153631026661179442),(1299,1116998270905163831),(1300,14428987415),(1301,1302582),(1302,127008023109782),(1303,132505379938511),(1304,1139531116342493384),(1305,1094495670428459155),(1306,139104060407989),(1307,11585073225236054728730),(1308,1103514963975757970),(1309,1085481323139809415),(1310,1085497268072218825),(1311,8523391177432659263695),(1312,131955220938833),(1313,1878064824006098994),(1315,767595368392434643754484768818),(1316,1139547609688088764),(1317,131951059542065),(1318,83568722632727),(1319,968390482010407062),(1320,1094495120404332698),(1321,1085485721589465289),(1322,113263322407050),(1323,968389382498336903),(1324,3383424),(1325,1135044011537268948),(1326,1044962120431689863),(1327,1139544862251253964),(1328,576512432571498534),(1329,16711614569),(1330,75264635376617603538010264),(1331,1121530463741853896),(1332,136901547139241),(1333,17833685210871661313736710),(1334,133605831188693),(1335,58337054090517623562469515),(1336,83022926962826),(1338,932353984919879819),(1339,26296202859679909463449626),(1340,133605361377430),(1341,1094495670428672206),(1342,1094498968963555482),(1343,16712106153),(1344,819734300642762767),(1345,4612231017210527285304),(1346,4722789871818260496410),(1347,68725584314442),(1348,27506161805062804009533446),(1349,127007620407462),(1350,139104597278893),(1351,990912328639299788),(1352,232749654376493142173167042574),(1353,11806479192865420607517),(1354,23879015370781403396653070),(1355,130306960498860),(1356,1085497268139204777),(1357,109412682498185),(1358,1121528813870252208),(1359,1135039612819579088),(1360,86441664356061815668711446),(1361,1040449725517127830),(1362,114363102093451),(1363,900821639964467334),(1364,1085494518957400233),(1365,4464535439940503601184),(1367,968391032034115718),(1368,27918336094),(1369,4722929484506018873373),(1370,8523377664984039940300),(1371,55616491349509745386070151),(1372,14430126215),(1374,114363102478471),(1375,1950088878576943126),(1376,1035946125889749192),(1377,8486466158589753508040),(1378,981899081869263046),(1379,13208413754460270772294),(1380,136904701657257),(1381,1121523315976364201),(1382,1040455772629557383),(1383,136905574195431),(1384,936862535235461255),(1385,1139547611231781084),(1386,1080992019110232231),(1387,114857139918467956908458041),(1388,12765561280205473407007),(1389,132506990280809),(1390,9298276039463033012434),(1391,36574286156393677350109216),(1392,1089992620221554834),(1393,11437373169657520209951),(1394,1139544312226996437),(1395,127008023134415),(1396,1121528814205984976),(1398,128107534688406),(1399,1135039612819472588),(1400,15089828482505968271366),(1401,1842020078430904330),(1402,123623216985036756824997898),(1403,1842040971433844776),(1404,1121529914053157077),(1406,127008022716551),(1407,4722776354418281652238),(1408,596758433233301074223644999712),(1409,186368428949510),(1410,136905372393641),(1411,102266997989527),(1412,118209782145162),(1413,7637672709877644050571),(1415,4722789838828884672534),(1416,15975456864322930016288),(1418,14430126103),(1419,35738154893343),(1420,69521130771167260804972683),(1421,69521278372141998269890760),(1423,11584825526706189361181),(1424,562985691509030944),(1425,91819019985034),(1426,8375758671996754477194),(1427,106115557032093),(1428,37783396483989686670753832),(1429,30830486416546749686562822),(1430,9335174029560409325768),(1431,120410079993883),(1432,9335174027361318961352),(1433,8966158071747718054092),(1434,16711614581),(1436,118211594018951),(1437,7627077366491404415415201427030088),(1438,118211594150041),(1439,139103053611165),(1440,1085466478122434705),(1441,132503232192657),(1442,1441187618913452057),(1443,1089990971021230278),(1444,1666456664482406450),(1445,132506990485703),(1446,132506990485680),(1447,118210788843673),(1448,14905532197248960987176),(1449,7627107077052457967525339046019156),(1450,1139544311555875029),(1451,118210789040281),(1452,1044962121573015718),(1453,1139544311555612853),(1454,12322848430735546228806),(1455,299601136654793800024525520911),(1456,6937420966373282454330931436748870),(1457,130305953980587),(1458,116008611299462),(1459,8892371093253520957623),(1460,213864339881990),(1461,626446022704158281875865084041),(1462,1139540462862295195),(1463,207998410262700922286758813702),(1465,86749393237969451354644511),(1466,15200693613226860347424),(1467,118207768879242),(1468,8929215044004330766538),(1469,5050916748228279681007576045543456),(1470,12618090908207934595091),(1471,316950433453446740277469642783),(1472,1657393389933232205),(1473,968390482144624790),(1474,1089998118048161993),(1475,14429085719),(1476,120960977158219),(1477,73148129640483477639512268),(1478,1139514622124392616),(1479,121510733349021),(1480,136904768422005),(1481,13651113095329265180691),(1482,9187564043226314096808),(1483,16712106041),(1484,11806479223652350337056),(1485,1121528812594897041),(1486,1121523315976560841),(1487,127008022913159),(1488,9298280542513911357661),(1489,1135044011537342665),(1490,103916265373864),(1491,136904768495769),(1492,96718788498638895130804256),(1493,1094495670428213395),(1494,11806479192865622065184),(1495,105563720744993),(1496,1139547609687875765),(1498,13208990287230585585702),(1499,136905506611381),(1501,9150449851754151936057),(1502,1139547611365474472),(1503,139100905865373),(1504,132502963167313),(1506,130306826453197),(1507,118211594469399),(1508,986403230916870298),(1510,53199119357155448965939336),(1511,626472924476854018960980017339),(1512,1139544862318100653),(1513,76473745663681218024734920),(1514,121510666289355),(1515,8929215044004330725581),(1516,134704336044232),(1517,932325396946477190),(1518,113809252556943),(1519,1139547611365736648),(1520,986399382491603098),(1521,6937391252185562137352696987500616),(1522,119857236893723),(1523,114363102224523),(1524,14020088512500852293692),(1525,11437499272096421175334),(1527,14429577351),(1528,10551929453568162258958),(1529,10552519508134287638559),(1530,1121529913046376658),(1531,1121529913046393045),(1532,1135039612819472587),(1533,9298280541962209190092),(1534,133605092409491),(1535,132505379938449),(1536,1085495067505270953),(1537,981902930159935638),(1538,851282596369686674),(1539,12765561280206010277919),(1540,121510196502728),(1541,2596455474971368998528150510698528),(1542,1044962121035997319),(1544,9335169527061703000269),(1545,1139543212782157992),(1546,136904768299161),(1548,100067437764751),(1550,130306356682952),(1551,1121530463137489065),(1552,76473708765688919074701484),(1553,316949224232488240312916312096),(1554,936862535436583047),(1555,12618090910408166268950),(1556,5903674262249538740366),(1557,1134992876326101023),(1558,118211594543305),(1559,1094495120404373705),(1560,139104932528309),(1561,1139544311153000629),(1562,4722789854223926640666),(1563,544987238133006368),(1564,1139544862250991793),(1565,104575551798932480008347677),(1566,116009685147786),(1567,118211392749703),(1568,2140056523923073073162),(1569,716152614832693382),(1570,1135007172125237302),(1571,1842004685268148230),(1572,28723126303),(1573,114859759342597481028821024),(1574,213309618290737),(1575,1824007878944710662),(1576,96718788228419618550841369),(1577,222105711312945),(1579,1085494517682217105),(1580,62871485144761566481203340),(1582,1121529913046163637),(1583,1085497266528559277),(1584,10551947455322220896270),(1585,1040448076048335047),(1586,85221950218374),(1587,927843788423381007),(1588,62871780481821228651331718),(1589,936862535235281031),(1590,968388282986668167),(1591,1139531116342476954),(1593,56825306493165181198278796),(1594,941365585442832528),(1597,130304208887976),(1598,1094498968963571890),(1599,1094498968963571893),(1600,18438037404183536125165574),(1601,73450582456316567458594962),(1602,1040455772025569414),(1603,124808999886995),(1605,981890282352779328),(1606,837756402579759239),(1607,9335146996416699236506),(1608,1135039611141693582),(1609,995409880751382670),(1610,1040445877024710791),(1611,8043712773423704948874),(1612,130304812941480),(1613,1859699),(1614,1049465171377447046),(1615,1121528814205796553),(1616,113260302041103),(1617,517249968773450285720801619280754649784369),(1618,12617969311018801094687),(1619,105563720646689),(1620,7600896314770914394139),(1621,8855274911783164182555),(1622,12322848423038628798478),(1624,6774919088359350094984720541106190),(1625,927847083938529329),(1626,927847086958313487),(1627,164378196393990),(1628,133055739748507),(1629,995415378779332754),(1630,138553096110173),(1631,1116978479696125980),(1632,1117012564556595289),(1633,981886983817895994),(1635,1139547611231781052),(1636,1139544862250991788),(1637,7933045807683017572498),(1638,1139540462124204220),(1639,13577348635934797389889),(1640,12886147105),(1642,1085466478122467473),(1643,7416311777694326096017),(1644,7416460396482029322385),(1645,1121528814205984944),(1647,7490215850328657715346),(1648,1139547610761617589),(1649,50583440990233),(1650,8892393620597372297385),(1651,139104060121269),(1652,599232500292500700848365093064),(1653,1139544860908757149),(1654,1135026963468754974),(1655,37481017459626041728663592),(1656,321263112565330333312722423503567937839244),(1658,9335151509361906786461),(1659,1049465171444646094),(1660,14362542169),(1661,12885172255),(1662,136902688170168),(1663,12281397278),(1664,1121528814205788361),(1665,14314966166513962549273),(1666,6789217058629136621704),(1667,927841589400092687),(1668,316941063208429079121145102367),(1669,1581110),(1670,120406858768467),(1671,12886196257),(1673,927847086018904097),(1674,864776894657339417),(1675,1085481323139948679),(1676,927847086958428193),(1677,136354877808745),(1678,1135039612819472525),(1680,128103306305670),(1681,9335169527061702738093),(1682,1139531116342124698),(1683,1099011914909573335),(1684,133605361377415),(1685,990912328102273181),(1686,34155253821948813988233265),(1687,9664208929),(1688,136903225057464),(1689,139100906021032),(1691,11437499272096421175318),(1693,1035941176207327271),(1694,136905372401833),(1695,9335137981520594567344),(1696,76473745654669618575777965),(1697,9150422813659686715424),(1698,981870484633411611),(1700,85765866643483),(1702,1139547611231748280),(1703,85772108693537),(1704,544987237864570912),(1705,711654509138894875),(1706,6862891406993494630427),(1707,7896044219949998620695),(1708,1117019163639873575),(1709,1085495067438088337),(1710,1094502817254269129),(1711,1094495120404390089),(1712,1094502817254269082),(1713,1035933478015516705),(1714,12886081569),(1715,11437373169657520111647),(1716,747734221765796387574675292166),(1717,11806492730053185994784),(1718,11437247068317056942099),(1719,968358042658816138),(1720,9187311814154826997899),(1721,5111707026057354508643886771110033),(1722,15435489319),(1723,1360213543517290510),(1724,594274090083926924079702065292),(1725,12322888959833724805134),(1727,86446239720618525129949216),(1728,222659493994568),(1730,11143175525098584375334),(1731,224308761436232),(1732,986391133134405766),(1733,1842038771873669164),(1735,114363102445583),(1736,1040445877024596103),(1737,10603733025),(1738,138553297944777),(1739,1751932692720738310),(1740,1121530463808970936),(1741,810740302440702093),(1742,8966135553199758000274),(1743,1751930493697449994),(1746,1558295504352665629),(1747,1139547610829095133),(1748,1396182408629731369),(1749,17833574498879822037737478),(1750,265742618007527463),(1751,1558331239084736571),(1752,459421591307386920),(1753,9335174032310597722319),(1754,61479310120983581738122350168600051751),(1755,1085497268072161446),(1756,1360119526280503334),(1757,950361788171845811),(1758,1139544311153205436),(1760,1918659564041710747663),(1763,1139543212715114672),(1764,824242854582894726),(1765,7627107077052457967525339045756980),(1766,1085494517279621265),(1768,4612194976866689835040),(1770,9150404801458388541468),(1772,62871558931738411075223692),(1773,2398310943702107897862),(1774,100061396852759),(1776,96718788228417418722279441),(1777,13824679951),(1778,1121528813870096557),(1781,1049431081818857606),(1782,1121528814004240556),(1783,1824007878944710671),(1784,1121528812259319953),(1785,10551960991959693385750),(1786,508958439301939232),(1787,139104933027954),(1788,139104932503705),(1789,25390246441282634067959814),(1790,9150404794861318774800),(1791,1139547611231322284),(1792,792356585258722914493996171296),(1793,1085495067505229969),(1794,1135026962529230864),(1795,9298239962829606625341),(1797,1747463181846544456),(1798,1117010367815032890),(1799,138542827675707),(1800,38689094625413994817773590),(1801,85766269542459),(1804,15717659162145441464860687),(1806,37782400260706323283574815),(1807,19647221518752542554808326),(1808,136905372786872),(1809,117651435413527),(1810,8043744286519219970071),(1811,12027736552154121953286),(1812,1094498968963309715),(1813,4722789871267564748826),(1815,4612104892779514535976),(1816,981886983952621703),(1817,6863008500583537827867),(1818,139104932765880),(1819,66196547657538609962229900),(1820,55617266144289887205113992),(1821,76472675473257231524511897),(1822,1085494517749383337),(1824,6789217058629136621718),(1825,4464621024277013389344),(1828,62870046285209169762017416),(1830,160950038792310310146978955270),(1831,38689869402176441069002778),(1833,136905506594969),(1834,16106659889),(1835,13872496536164938293303),(1837,16106790991),(1838,9150512902143969075257),(1840,1135039612819316912),(1841,16913219677),(1842,9003105606937009922230),(1843,1824007880823758854),(1846,1139543762806513837),(1848,12953067632),(1850,14362288217),(1851,9663946783),(1853,16107307057),(1854,837748699420696607),(1855,708177872841491411418101317646),(1856,1288061931101593622),(1857,37782289530698984711176209),(1858,105563317084191),(1859,105563720712225),(1862,1116994972370542650),(1863,1135043455740772441),(1864,1135020366264770638),(1866,1135024764043100249),(1867,7140022271288023457899419649409056),(1868,86871620321313),(1869,465519862336850895076083253388),(1870,869295894763380881),(1871,4178636939805184104236677517795350),(1872,4722875441310490812448),(1873,66800715464475091397607563),(1874,7121271971551621914777),(1876,72846304009446391815987376),(1879,708167595791243879977809338390),(1880,8117553796212875042955),(1881,1089998117846769830),(1882,7121285486749087408281),(1883,38690090848697360352739384),(1884,14430126151),(1885,126457193234599),(1887,708167594684214036332414230550),(1888,1080981568514555993),(1889,963872585039945786),(1891,435805674616520401644369838214),(1895,105565398433825),(1897,864793393237540897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf060d189b11be5 0x21404581050e05 0x152463081cd0f0a 0x220438f81670a8a) (w 0x2c0415283fb0eda 0x119c23f8485102a 0x2dba1e2c1a3069a 0x16a42e2810b020a)) (q (w 0x1c7c4c381cd18c2 0x68c0b3876d0eea 0x12ac0478afe885b 0x2f4411086030c92) (w 0x2d0c21683f7073a 0x22040b38755106e 0x140c28d888505de 0x15d41f283c50b3a))) (q (q (w 0x22ec47b8869069a 0x6c1f28baf139e 0x20ca1e2c8c90cca 0x171417f84b31686) (w 0x1ffc48e89871b96 0xfec3c187710eea 0xa942f785490a8a 0x121440a86431602)) (q (w 0x68c2ba846708fe 0x1d4458a832e885b 0xb64472834d0eda 0x24742fd8dca8863) (w 0x171449187c90a92 0x1f8440084ab0cf6 0x8f430187050c92 0xed41d88bd10442)))) (q (q (q (w 0xfec1fb82a5073a 0x146c44282ef0862 0x10b42ce85030a2a 0x219447288b7069a) (w 0xf945d788c9078a 0x1adc32685750c5a 0x174c4e786650036 0xec437e42ef8346)) (q (w 0xfec1fb82b70576 0x1f3c04287771b3e 0x12c42d385ab15fe 0x21a444088f302ce) (w 0x2ebc45d88f7069a 0xd344c443c5939e 0x2ebc47288b711c6 0xbbc48788c9078a))) (q (q (w 0x22ea177c8970aea 0x1fea216c86903f6 0x2d542ce847f08a2 0x10c600d82ef0b9e) (w 0x262a1e2c3e50789 0xfdc35383b10a92 0xadc15d8777123a 0x169c3e587cf0f92)) (q (w 0x237c47185f1069a 0xf1443288e5116e 0x1674233842d139e 0x232400d85cf16aa) (w 0x15d433282ef0862 0x260415042ef912e 0xd341fd876d0e82 0x14dc07c83c0878b))))) (q (q (q (q (w 0xa941578dcd1052 0x17ac111834d078a 0xf9447b84230c02 0x23ca218c8c9139e) (w 0x23dc2bfc34d1312 0x2cfc2ba88c90862 0x225c332801b05de 0x25bc57686488863)) (q (w 0xf141e082a501f2 0xd3444088e9045a 0x6c59f89cf07ca 0x10c417788c911ee) (w 0x15d42bf42ef8cca 0x225c17788c911ee 0xf060f9888685df 0xbbc33283e51b25))) (q (q (w 0x68c54242ef9176 0x19941ee82ee878b 0x353c52081b685df 0x3532095c9070256) (w 0x6de110860d19ca 0x94c12c80c70255 0x4ae10986071a9a 0x4ac2e78393138d)) (q (w 0x121c48781b71a66 0x1b341e183c708fe 0x9b4502859d073a 0xbbc33f86650aea) (w 0x2e34502412b8036 0x19fc33281a7036f 0x84e228801b05de 0x84c1ba8515036d)))) (q (q (q (w 0x4ac3a68a7f06e2 0x6c177867f0cca 0x255a095c66507ba 0x2bb44d6814b029a) (w 0xa444e38a6505ea 0x182c3a68cc90b9e 0x19fc1e486ab0c0a 0x165c5e783dd167e)) (q (w 0x1994177812b0b32 0x6e33283e30036 0x6c56081a719d1 0x5360d188068257) (w 0x7420d3c1a30399 0x68c29441b78346 0x7460d185c6839b 0x73a109c1a30b85))) (q (q (w 0x68c0e941cf8346 0x9b60d1895a83a7 0x1572177c1a30abd 0x68c2ad43758346) (w 0x10c60d185c48727 0x14b2243c1a30b81 0x68c29745298346 0x14ae0d1852a8a5b)) (q (w 0x2592297c1a30ac1 0x68c24b455b8346 0x12660d18498892f 0x126a24ac1a30929) (w 0x68c4f7449b8346 0x157e0d189548abb 0x2a422b0c1a313ad 0x68c49a457f8346)))))) (q (q (q (q (q (w 0x167e0d18a828b33 0x1de22d4c1a31541 0x68c49845ab8346 0x170e0d1872e8b83) (w 0x2ac22e2c1a31039 0x68c4a945c78346 0x19960d186dc8c0f 0x2d821c8c1a30721)) (q (w 0x68c587467b8346 0x1b760d18b5c8d4f 0x1f1a394c1a316f5 0x68c5f1472f8346) (w 0x1d560d18cb08e83 0x30ea3bcc1a3126d 0x68c56f47b98346 0x1c2e0d1870a8f7b))) (q (q (w 0x204a3e3c1a31035 0x68c49747cb8346 0x20060d18aaa8fff 0x30da403c1a31aa1) (w 0x68c6e848138346 0x20760d18a609037 0x1fba487c1a31a11 0x68c71547ef8346)) (q (w 0x248e0d18c349237 0x3a5a3b4c1a30ed1 0x68c70e492f8346 0x155e0d185569263) (w 0x37d249ac1a31c85 0x68c72749378346 0x254e0d18c0a927b 0x3ada4aac1a31afd)))) (q (q (q (w 0x68c65649578346 0x25960d18ebe92b7 0x28424c1c1a31d5d 0x68c74f49898346) (w 0x263e0d18ab2931b 0x207a0e3c1a3038d 0x68c2d0481f8346 0x26460d18ea08b43)) (q (w 0x38424c9c1a31845 0x68c6f949ad8346 0x1dce0d187729363 0x18623dac1a30f69) (w 0x1ebc29441a38346 0x270e19a89748c33 0x2552238c4710441 0x26cc29649cb8e4e))) (q (q (w 0x21fc2da88949367 0x1c66548d591aa 0x129c252843308ca 0x69c48b8d54939f) (w 0x27be03e81b693af 0x6ea4f8ca290931 0x17445644a1180ca 0x291618d837a9433)) (q (w 0x7dc486c90d039d 0x24c25341f782ca 0x10c4239863894c3 0x299625a87c50fd6) (w 0x1acc357860b17b1 0x2a0e047849894e7 0x197a037c62700dd 0x189e357834107c6))))) (q (q (q (q (w 0x197e25685790861 0x73a542caed0c21 0x1c0984a9182ca 0x35450d4aa18006) (w 0x9046404aab8a0e 0xa7c066804b002a 0x1d1c0db81cf0542 0x2a8a556c3051296)) (q (w 0x189462f4ab189ea 0x2aee3448ace9567 0x2a7240cc8190861 0x1882564cae90516) (w 0x2ab41fc4621975a 0x69a556c77707f6 0x32e07d81430196 0x1acc2218ad50c4d))) (q (q (w 0x110e1b585370a6a 0x8641a2839f07e9 0x8ac13182650e02 0x1d1c150829f044a) (w 0x261c2434ad58eee 0x2b7e374853f0c0e 0x74c575c94b0b85 0x2c0622982ee95f7)) (q (w 0x171a586c0931c91 0x5f40dd4b0f9382 0x252c0db4b1380ca 0x4c5554b158f62) (w 0x242e159890a963b 0x211a59bc7a90a55 0x12a20f4c82f03d2 0x1bc445d4b5d93f2)))) (q (q (q (w 0xb8c0b28a7696c3 0x2dc63d7852096df 0x1b4a5bdc4db0a5d 0x1c642974b8d862e) (w 0x1e644a581ce8e33 0x30402b8076975b 0x18346004077894a 0x188c3058b1a9767)) (q (w 0x2c6e3238a9d0c92 0x2c6c31f86a90da1 0x34043058da68d53 0x2ecc3594bb99376) (w 0x9fc13b838e9787 0x2eee13d8bba9797 0x2cb25e7c2e30665 0x77a5ecc4070812))) (q (q (w 0x33dc35540a18142 0x2eb424b4be3959e 0x2fb63058648975b 0x31bc227815f1529) (w 0xf5c36a4a958ad2 0x183460a4c018c4a 0x18344e68a189817 0x28bc56482209433)) (q (w 0x2aec50c868b1192 0x29645ba4abb959e 0x18945d98bbc96eb 0x2ece32186b30d56) (w 0x2ef65d9860d1825 0x2cf2607cded1765 0x1abc36c837b0a2a 0x116c1f3840b0d12))))))) (q (q (q (q (q (q (w 0x1b6604d84a51632 0x2684303839b1395 0x102c6538aa51397 0xbe46a086af0d12) (w 0xa0c66382c516c2 0x303c55986d90c8e 0x2ecc305860d177a 0xf8c17d89ca9827)) (q (w 0x1a242058ca7154a 0x73a4e5ccc716c2 0x35043574c1580fa 0xa0c1628c131396) (w 0x2acc00486d90c8e 0x182c3068bbd181e 0x11e463446d99766 0x1b54344840b07ce))) (q (q (w 0x272e003860b0da2 0x1b543448c930815 0x26946bb80790da2 0xa943058b610cca) (w 0x2ecc16286d91396 0x2ef43238c0f1566 0x272e23c8abc8db3 0x1b4436a86890816)) (q (w 0x305e11688969827 0x1b645d9860b1825 0x1b665de8c0f1566 0xf946b881951255) (w 0x281428a8b1b0a6a 0x33845dc8b3f0c7e 0x87c5d9860b1762 0x1a2c3578317061e)))) (q (q (q (w 0x81445d41958db2 0x6dc38f88a910d2 0x22040f189cf00f2 0x27dc48141e396c2) (w 0x29643b688bb0642 0x3e40f181dd00ee 0x2cfc28a8b1b0a6a 0xd0c5b086d31772)) (q (w 0x1a2c3578363062e 0x182c311840b0c7e 0x1b646fc8d21032a 0x26ec36940779766) (w 0x24fc03b8ce6832b 0x1abc18b81950d52 0x2ecc30586d90d16 0x261c21840779576))) (q (q (w 0x2d8445d83f70eea 0x1314255839d194e 0x38d451741e380ee 0x78e03b81e30686) (w 0x88426086251999 0x28bc59f8a48840b 0x78c102463f8982 0x1a2453f41e380ee)) (q (w 0x78e03b81e3145e 0x1aba102c9d71149 0x1b6634586a9862e 0x3382102c9650409) (w 0x252c34582050c7a 0x240e25584310f9e 0x240c07c85351095 0x1abc28a837106c6))))) (q (q (q (q (w 0x1b6431f81950da6 0x78c3458881145e 0x131465384c116c2 0x189436741e380ee) (w 0xc5c53f85750442 0x15d46d986d30d5e 0x1b6631e86ce8c7f 0x78e03b863f03c5)) (q (w 0x134630684d10d69 0x1b2c26886a90441 0x7e438544d18d9a 0x13145b084d107ae) (w 0x18f466644d18956 0x134626884c11b66 0x18fc2688db30db1 0x18f60018c9689a3))) (q (q (w 0x1de46484d100ed 0x1792268c5750861 0x199231fc42f0882 0x397445946a993e6) (w 0x2dd44f989628d6b 0x7ac28946cd8cca 0x240e3d7852c8db3 0x191a495ca430b8d)) (q (w 0x2c442e14963898a 0xcc08f898492cb 0x261601181548067 0xbc06380c50352) (w 0x1cc26380c6939f 0x281607681ba93af 0xc5c18f4a438012 0x29262f086aa863f)))) (q (q (q (w 0xb4610e821f05a1 0x29163558a450d65 0x1294253845918c5 0x16345ec4abb928a) (w 0x2c4625c84308b1b 0x332258dc3030dfd 0x1be2345c21f0d16 0x17bc49046f9848e)) (q (w 0x24863238643054a 0x129a5d8c2af06fd 0x39c27d4bb38132 0x5e25dcc5150aca) (w 0x2c3c362417981a6 0x2a2c27c8b22961f 0x2512591cbc90ae6 0x39404f86670a36))) (q (q (w 0x2c8c2b280090316 0x199a04fc4a10952 0x102c646851b0732 0x2740128a8b171e) (w 0x12a45918565013e 0x220204fc4a108fe 0x62e3a2872717e2 0x3a623a2ce7b0541)) (q (w 0x1d140c581e102b6 0x2a2c1118239049a 0x235c09c84c10892 0x16444b8a511792) (w 0xc003809b0126 0x12a403c84a1013e 0x14140248a1a813f 0x246c3dc8ad901a2)))))) (q (q (q (q (q (w 0x1c9c0e7800f0f76 0x10ec0b286a70c0e 0x1e120c5c70b0b32 0x1eda260c53b0a7a) (w 0x1be23dbc76d100a 0x162438547b984f2 0x18643034a1b8dc6 0x287256cc4130c33)) (q (w 0x91400682790616 0x5141fd80cb0286 0xe94587400d836e 0xad415c84908197) (w 0x7320a1c3f907ee 0x8bc2ef414589ba 0x337c2b6422f8b9a 0x79440742458ad2))) (q (q (w 0x3600683f6856b 0x21f215ccb610b8d 0xc2e29085291c4a 0x1376457834d113d) (w 0x2c3e47181731155 0x170a54bc28f152d 0x18944f54abf957e 0xb8c1c849eb8436)) (q (w 0x2ef6158829c9647 0x26be29489af1a6d 0xfe25e4c39f0431 0x37c39a490d921a) (w 0x2f6607f89ac8e6b 0x335a607c03502b1 0x47c6e44c138416 0x1826304844c9837)))) (q (q (q (w 0x126a611c1810371 0x1f42af4c35811e 0x30de1a583308abf 0x2cba4f7c1ef13dd) (w 0x8440634b2f889e 0x43c4d98bf09877 0x316e1bf887698ab 0xb523fcc7f90a55)) (q (w 0x2092145c28b193e 0x343429542d58a82 0x31862e287ad0b32 0x181a631c2b11175) (w 0x145c27f4c6996c2 0x22f470383f898e3 0x31e665988ca98ef 0x30d2640cc710d5d))) (q (q (w 0x2842392c9b10e4a 0x7845d78ca7030a 0x15744838c5a9913 0x3b1a62dc0790126) (w 0x2222646c00300ce 0x324e45888711522 0x243a575caeb0b61 0x1a0c6cc4c978af6)) (q (w 0xc42a436386c6 0x12a423b84a690ab 0x8ec75d8ad0995b 0x303e1b58c0e95a3) (w 0x249a5ebc59117ad 0x1a240ca49278a7e 0x14fc1094195880e 0x101c2748c6e995f))))) (q (q (q (q (w 0x32ce04b8a3a9963 0x26ea662c52b11ad 0x13bc3334cc98c0a 0x7bc45d4cd38d0a) (w 0x220266bc3df106e 0xdcc1ff4cdd87c2 0x19fc3314cdf858e 0x3396364807699c3)) (q (w 0x304266fc21119bd 0x1b945d44c118b22 0x339e3778d6a9753 0x2c42589c2071625) (w 0x1ba40e34b118dda 0x250e4e98942838f 0x23ea4e9c6ed14c9 0x86c64648fb8dd6))) (q (q (w 0x2b0e58c8ac294cb 0x7da0a6c6e90299 0x82c4e741f783ca 0x155e0f68556939f) (w 0x1c224c7c6e3131d 0x188c36a46ef8dde 0xc2e291830a8e13 0x31da58cc4070995)) (q (w 0x1bc44c94c7796c2 0x188613b86209327 0x24825bfc6f116fd 0x1bac3b949218dd6) (w 0x1dce5b08c5a8dd7 0xfe262dc3ed1945 0x1db4646c3eb16c2 0x71a651c1b70e3e)))) (q (q (q (w 0x1b9c4ab41c78d32 0x32e37280ca8dcf 0x2c62372c6ed1321 0x47c60749578812) (w 0x110e09184429323 0x1dca270c6e909c1 0xabc48647738136 0x2da437e490d80fa)) (q (w 0x53629f814c9633 0x69407b4b6991ee 0x1fb63f68872834b 0x15b2607c2a70df1) (w 0x12921cbc3970d96 0x14ca60ec909183a 0x1d2415f4ce98cb6 0xf3461942bf8e56))) (q (q (w 0x118623b84608e57 0x150474a857b1099 0x1d2629181d10862 0x25861d28b7312c1) (w 0x6740cb80530385 0x21141ad88ae832f 0x23140b988a096e7 0x5cc4544c3390f2)) (q (w 0x22ea67bc8e119e7 0x22f24eac8a913aa 0x23fc47188ab12c2 0x13dc17a866892c3) (w 0x342602c819c9a03 0x231441881f10fd1 0x12cc38547e990f2 0xc04175483183e2)))))))) (q (q (q (q (q (q (q (w 0x3436199833105d7 0x326633e8c9915a5 0x34460f081bf175d 0x221a1e0c3c11181) (w 0x13744454d1f8fda 0x22f41a688fc89bb 0x15f40c54d339132 0x2ffc22084cc8317)) (q (w 0x34d632286490c46 0x73a69cc6e511f9 0xa3c5694d418e4e 0xd345d44d478cfa) (w 0x25864b088829a97 0x23226a7c11902a5 0x15ec4684d518932 0x1a1e3438cea9aab))) (q (q (w 0x23120cbc1970379 0x104c0e64ceb9aaa 0x35ae15788329aab 0x2b862b78ae10ae5) (w 0x1af23b7c3a50edd 0x82c54d46bd88be 0x21fa54dc0c30182 0x22ca6b8c895021e)) (q (w 0x56a6bec8bd0962 0x47c1b58035034a 0x8240aa41a59322 0x292c1bf4209805e) (w 0x7442578d869aff 0x9f437e4d838426 0xfdc12186c51896 0x10ec0d04d8d87f2)))) (q (q (q (w 0x28bc45a8a528343 0x1c2420548b5883a 0x34a446b4709967e 0x3b46114d998a7e) (w 0x225c3b388f69847 0x331c47a47679176 0x24861a68920998f 0x22940b38d5310bd)) (q (w 0x19fc53f4d459a8a 0x218c1d188b28cff 0x318e63188f29aa7 0x38f23dbc5430f6d) (w 0xd2c45b4da18592 0x38cc4494da3909a 0x23942eb884c9b4f 0x175e5b088d3116e))) (q (q (w 0x79644181e510d5 0x24c2426c2b10c71 0x25c44ce48d383e6 0x642ec4971927e) (w 0xc6e18d8b8c8033 0x84a2eccd39119d 0xfe41fb84310342 0x1c7c38d876d0f8a)) (q (w 0x160a1fcc3a30e42 0x1c6e21889250a7a 0x2e360b483a31245 0x2e8a69cc2031075) (w 0x36e437e4ba38c9a 0x36ce1a28349189a 0x36e613280870e85 0x2a726b6c1091ad9))))) (q (q (q (q (w 0x2fb2240ccdb0902 0x2e925f6c40b145e 0x2e9633e874d0cfe 0x215c4608a271689) (w 0x2d162cb8dbc90af 0x1f1a6dece650d5d 0x338c68a46e38dc6 0x20fc0fd88468f8f)) (q (w 0x1f1c1008c8a99c7 0xbc41ec47c799c6 0xbc65ad8d470cfa 0x126a1ecc53f0ef1) (w 0x13cc59c4ce38f2e 0x2e966a38ba49b7f 0x36b63ff8dad1245 0x77a6e1c25d1bd5))) (q (q (w 0x6fa6e2c0950236 0x1c03280f5063a 0x1aa6354863a81eb 0x2bc26e4c07d1559) (w 0xabc6e44af18106 0x23c41dc88669b93 0x373e1528b749b97 0x374641c807d1105)) (q (w 0x1aba6e9ca4b16e9 0x56c0ac820b01b6 0x37e43a682fa9baf 0x2c8447c4ddf800a) (w 0x37a66e485c29bcf 0x329c6f38875105a 0x2d8432382a51686 0x292c6f388a89687)))) (q (q (q (w 0x56c68880db0416 0x86c12e83db02b2 0x11f47188b430c22 0x101422c847b08ee) (w 0x379c35488aa81b7 0x12fc5178ca71496 0x2b3406d8abd0956 0x1acc35785ef0cba)) (q (w 0x17e41ef8b6105da 0x47c1a08ddf07ce 0x36e20483e306d6 0x36c17d83150d5d) (w 0xdac08f8341000a 0x234c41440db87c6 0x12e473f8833105a 0x2d8463486a90e4e))) (q (q (w 0x1e40f08a4b12c2 0x129c0ad8dd70ada 0x111c225860b034a 0xbec340840b0842) (w 0x1abc31385ef062a 0x17e41ef80db0d66 0xd046ef83e7000a 0x36e1f1836b023e)) (q (w 0x56a0d2c47f1395 0x168c2258991035a 0x146c1b5811f0816 0x36c0d286b30d5e) (w 0x47c1f183411bbe 0x147c20540db86d6 0x32b40ac8d310d5e 0x941b5811f15a2)))))) (q (q (q (q (q (w 0x7c0168233046e 0x365c36c401f81b6 0x31441f38c4d1106 0x1ddc15888531156) (w 0x31a42e18b750e4e 0x36e00583df16c2 0x1034294810119fd 0x20b404b8159894e)) (q (w 0x3b0c3bc826d0956 0x235c5b088ab108a 0x31a44c387af003e 0x144a0d6c3e307be) (w 0x2bc455642339b2e 0x274c42087850d4e 0x14ec29e8ec10a82 0xd02136ca590b86))) (q (q (w 0x19f401682ed91da 0x16642558575094e 0x141ef8b610ef2 0x210462384c0805b) (w 0x3b042a0826d13a6 0x288c016426d94b2 0xf7c5b087790956 0x8c01282ec805b)) (q (w 0x16642ba802d0cfa 0x2d841ce83ed04da 0x142fc800b07be 0xf9c00f83e311ae) (w 0x31446d58512804b 0x220c15582a7005b 0x1ddc49b837f10a6 0x365c681426d8b86)))) (q (q (q (w 0x9444488590a26 0x9b41d08305074a 0x2c0d680db07ce 0x1c9c00f88d70bf2) (w 0xf8c1ef8b6118d2 0x941a180da804b 0xf8c00f88d70bf2 0x22ac0168882804b)) (q (w 0x17fc606402d90a6 0x21641198c4c81b7 0x6b65d4839f1112 0x21d42ae80830019) (w 0x1ddc4228ec31aae 0x78c0d6400d8b86 0xaac153802d001a 0xd0c4b28b7512a2))) (q (q (w 0x7c46b85f90016 0x1ddc63487270e26 0x12341ef8b610b86 0x1ebc0ac400d87c6) (w 0x2d843bc8c490956 0x12ac4fa402d87be 0x6dc03c802c82b3 0x21147618d5710ea)) (q (w 0x7c1f188d70bf2 0x6b606d88f2805b 0x102c27786810ccd 0x10ac011833d195a) (w 0x214a119cc0d0c0a 0x1aba136c8831252 0x13bc3408667066a 0x181465682ed8816))))) (q (q (q (q (w 0x9b218ac42b181a 0xd041a186ef1d82 0x57c330801f1d0e 0x2af42b785690956) (w 0x235c17681a508b2 0x25c6df89070bf2 0xf7c5b08233062a 0x17bc06d8605159a)) (q (w 0x174460683e7046e 0x261c3a441a5959a 0x2d84158863b0fe2 0x235c2fc8c0d0bde) (w 0x2e7c00f83df1d0e 0x2c3c1364233834a 0x3a1c11988831d82 0xf7c5b083e70e9a))) (q (q (w 0x2e7c00f83e311ae 0x3b3a06dc0db034a 0xd0c377423387be 0x8cc60685ef01b6) (w 0x36e2fc82b1003e 0x1abc011865d0681 0x9b6566823713ea 0x25520acc15901b5)) (q (w 0x1db438f8159012e 0x3254136834312a2 0x17e41f180db0956 0x6b40d2801f0466) (w 0x78a06dcacd0ba2 0x6961ef8159891a 0x281c1a0874d1419 0x32cc14589d10046)))) (q (q (q (w 0x2fb4210860b1476 0xf7c0028bfb0816 0x6b606d893307c6 0xb20f1c0231445) (w 0x1c9c3bb862b0fba 0xbec30385c3043e 0x17e41ef8b6111f2 0x7c11983e3000a)) (q (w 0x1ecc0d280db1266 0x6b40f185cf0682 0x6945fc860d15a2 0x8cc00680db157a) (w 0x26b2016c3e7003e 0x239c44488590202 0x7c119800c8203 0x155c452400d87ce))) (q (q (w 0xf7c5b0884510ea 0x1bf46cb87fe834b 0xd04676830905b2 0x185c56880cb0d82) (w 0xa9c32486470c1a 0x259440882a50556 0x4041d28a5906fe 0x340f18159034a)) (q (w 0x7c119802d07ce 0x2c1f185f911ae 0x21ec06d83df16c2 0x20941d28bb0801b) (w 0x235c76185411d2a 0xf7c5b0848d00ee 0x7c1198779098a 0x12ac43d83e30bf2))))))) (q (q (q (q (q (q (w 0x361ef8b61001a 0x36006887b0049 0x36006801f0465 0x7e1ef83e7194d) (w 0x552012c3611c71 0x1c405f894501e6 0xb41b38220805b 0xbc1f38baf004a)) (q (w 0xf7c0f0801f012e 0x28bc20b401f823e 0xb60968a56804b 0x2d8200fc01f0465) (w 0x116c34e40779ce2 0x32e2998a730a2e 0x18a06dc3df175d 0x2a9422d806917ce))) (q (q (w 0xac45ba40698126 0xac436688068203 0x30144f08666823f 0x5f404881de825b) (w 0x110467487e2834b 0x2b3c4e68aef0816 0x6b62ff848115f2 0x1f6c29c8029187d)) (q (w 0x9b6656840a8467 0x28ba145ca3f0035 0xa2e00d828b133e 0x692176c60d1785) (w 0x109c13642fb840e 0x14ca136cae709d6 0x2ca43de43159492 0x36aa19ac62f0c62)))) (q (q (q (w 0x3fc4d8433d98a2 0xd9e2ca8d2a86c3 0x111e1e386250da9 0xd5e155835716e9) (w 0x5b435380d10a5d 0x1e12225c6070f76 0x206424b44818a06 0x15cc2b6844f0aea)) (q (w 0x1f142688568897f 0x73c5d6871f089e 0x68225fc4bf02be 0x2d8c36a41a18e3a) (w 0x144e2588a1a89a3 0x125213ec27d0c3d 0x149c24c45558aaa 0x155e2ba86ea8a4f))) (q (q (w 0x149e37284b10a4d 0x10ec2a2830d1335 0xfdc4c486a304f2 0x29643b685c5123a) (w 0x25941c285aa8b47 0x17461f58b610d4e 0x150e1ad85430dd5 0x2182306c40513fd)) (q (w 0x101c45a461182d2 0x18ae21389708c4f 0x211c5b08bbb12c9 0xe9456b8ba88c5f) (w 0x197658386b28c63 0x14f42df84530929 0x1e5c2098ad90a5a 0xdd2366c6070f5e))))) (q (q (q (q (w 0x126236cc5bb0a4a 0xe4c544808d082a 0x14f42df853b0b76 0x15dc2bc8730882b) (w 0x14b406686d88ddf 0x1b662098d55082a 0x14946bd808d0d99 0x1ebc3dd86d90b7e)) (q (w 0x121a2dfc6070f2e 0x8bc22945558aaa 0x1cc439985af0936 0x155425784ad0b7a) (w 0x19943dd89871272 0x104c26b84db18d2 0x3d607a8b12845f 0x5dc56a83f11245))) (q (q (w 0x121a0bbc08704ca 0x1bcc3778393091e 0x14ac0e68017081e 0x1e5c3d787bb082a) (w 0x296430381770f8a 0xf120bbc6f10b86 0x103e378817702ea 0x2514205841d1765)) (q (w 0x2fac14a838a882b 0x163c599449b85c6 0x31f447a44d78b26 0x214c08188988aab) (w 0x1b3637481d08b5f 0x23d2074c0e90ad9 0x1bb403b46d98e9a 0x1ba62028d3e80ef)))) (q (q (q (w 0x1bb64d184170035 0x23d2378ca6b0715 0xf3434546698cd2 0xe9c16f838c879b) (w 0x1c4e4bc88f4874f 0x24ea38ec01b15a5 0x1d262f284a70c82 0x23d23a6cd410c0d)) (q (w 0x7941bf47b397fa 0x1dc45588bd0622 0x11c656484708fbb 0x1d3603b808f0e99) (w 0x234446289311141 0x1dc3b547f18e9a 0x20663e188968ed7 0x7ae41481eb1049))) (q (q (w 0x7ac0fe81ef1081 0x7be68d88f283d7 0x7f622f8b8f1d61 0x2c8c171829b157d) (w 0x3904424482580ee 0xe2a414c0f901fe 0xa6c3f086fd042e 0x311c6cb8241045a)) (q (w 0x20a44128d370666 0x220404780891196 0xb8c1b7869905fe 0x319c52c87eb1a0e) (w 0x170c38685c50e0e 0xa6e03b83df07ba 0xb8c4bf8c3111a1 0x1c344c08d0718ce)))))) (q (q (q (q (q (w 0xf7c1b783dd0b86 0x222214dc0770536 0x220c42d83cd0a26 0xdbe10781e110f2) (w 0x151c2a589d31bf5 0x1dc4c78a590d4e 0x144c1e688d08a27 0x232c431884901fe)) (q (w 0x8441b7808f0112 0x341c14d81e1041e 0xa941ef82cd07c2 0xf84650420f91ea) (w 0x13cc47a420f841e 0xdbe34188f48537 0x23d21e6c66311e9 0x193434744f38cce))) (q (q (w 0x151e32686928a27 0x23d22a5c96711e9 0x196c47a46618cc2 0xfee03b83fa8cb7) (w 0xbe21fac07707e9 0x193427f42f98c9a 0x74603b81d089ff 0x23d2109c0770425)) (q (w 0x1dc35246638d0a 0x1a0e03b86a08ccf 0x23d2342c0770d45 0x13bc47a44eb89d6) (w 0x13f632684fc89df 0x23d2280c64d0a01 0x13dc47a44f989f2 0x18e603b863889ef)))) (q (q (q (w 0x1afa31ac0770c69 0x1dc362468f80ee 0x18de03b86368d27 0x10c2350c0770d81) (w 0x1dc243443180ee 0x1a8e03b86c2890f 0x23d217ec64d05f9 0xbd447a46818d02)) (q (w 0xbce17988f485eb 0x18ea1fbc07707ed 0x1dc2ae463b80ee 0x1a9652888f48abb) (w 0x296a35fc64d1471 0x1dc2cc46c18c9a 0x1b0e53e88f48b33 0x16aa362cadd11e9))) (q (q (w 0x1dc3e845ab80ee 0x1f6632687d88fa3 0x23d2414c64d168d 0x2d5447a484995f2) (w 0x22d603b8a5890f3 0x2cea2e0c0770b81 0x4cc47a48d380ee 0x170e03b85c28267)) (q (w 0x171a2e2c0770b89 0x1dc30345c780ee 0x199603b86648c0f 0xe42476c07716a5) (w 0x29b447a439180ee 0x258657288f49253 0x23d2353c0770d4d 0x19345d0496797ee))))) (q (q (q (q (w 0x25fe3268b8492f3 0x23d233cc0770cf1 0x19345c549819346 0x266e3268b789323) (w 0x23d24cfcbb711e9 0x2eac47a49a3985e 0x274664188f49397 0x1de24facc7f11e9)) (q (w 0x317447a477980ee 0x283664788f493ff 0x23d2511c64d1971 0x34a447a49c7938e) (w 0x292669388f49473 0x348a385c0770e15 0x1dc4964a518c9a 0x1a463268690925b))) (q (q (w 0x23d252cc64d1841 0x1dc3ff4a5b9a9a 0x29ae6b088f48fff 0x23d2536cd5f11e9) (w 0x357447a4a7994f2 0xdfe03b837e94fb 0x23d233ec67d11e9 0x367447a4a8996b6)) (q (w 0x85e03b8216957b 0x2072519ca3311e9 0x1dc487481d80ee 0x27de03b89f6921f) (w 0x16da3f7c0770fdd 0x1dc48d45b780ee 0x248e03b89229237 0x1da255fc0771bc1)))) (q (q (q (w 0x1dc497476980ee 0x25de03b8976925f 0x24f2568c07715fd 0x1dc4a9493d80ee) (w 0x946326825092a7 0x2622569c64d1cd9 0x1dc4c6498980ee 0x207e03b881e931b)) (q (w 0x23d22d0c0770b41 0x221447a4ad79c52 0x26b603b89ac910b 0x1a7a56ec64d1821) (w 0x1dc3da469f8c9a 0x68e03b81a28f6b 0x23d20ecc64d03b1 0x1dc3a1401b8036))) (q (q (w 0xd9603b83648e87 0x23d2212c42511e9 0x185447a4a7b94f6 0x2b9659988f48c2b) (w 0x197a1e2c0770789 0x1dc556465f80ee 0x17a632685e8955b 0x2b52577c07716e9)) (q (w 0x338447a4ad580ee 0x27364e688f495e3 0x1a5257ccbd311e9 0x1dc15a46958c9a) (w 0x7de03b81f6856b 0x2f6257fc0771645 0x1dc4074b0780ee 0x2c8e03b8e00901f))))))))) (q (q (q (q (q (q (q (q (w 0x2b620a1c0770285 0x1dc4d44ad980ee 0x27e04f88f49353 0x32ba0c5c0770315) (w 0x1dc6304b2980ee 0x2bee03b8afa9667 0x325a30cc0770c31 0xd8c47a4b3b80ee)) (q (w 0x27ee4fd88f486c7 0x2f5a5a1c64d1901 0x1dc4954b478c9a 0x2d4e66988f49257) (w 0x24325aac64d1d65 0x1934638490d80ee 0x2d865fa88f496b7 0x23d2570c64d15c1))) (q (q (w 0x37fc47a4b639a8e 0x1cae39588f496eb 0x23d2343c68711e9 0x1dc6bf4b799932) (w 0x2e2e03b8b8c970b 0x1dba4b2c07712c9 0x1dc575476f80ee 0x19fe33f88f495d7)) (q (w 0x23d25c6c0771b05 0x1dc38d4ba19b32 0x2eae68088f48e37 0x36321fcc07707f1) (w 0x1dc3b34bad80ee 0x2ec603b8db88ecf 0x373a145c28b11e9 0x2d1447a4bb780ee)))) (q (q (q (w 0xd5e03b8356968b 0x36b25e1c0771bd1 0x4b447a4bd380ee 0x40603b8100825b) (w 0x20c25ebc0771ba5 0x1dc08f483180ee 0x1aa603b86a8823f 0x23d2136c26d11e9)) (q (w 0x233447a4ba5974a 0x2f6603b8dc8919b 0xcf2426c0771099 0x6b447a433d80ee) (w 0x2f9e6de88f4835b 0x12fa178c2f111e9 0x1dc22544bf80ee 0x168e03b85a28897))) (q (q (w 0x18c21ecc07707b1 0x1dc2df463180ee 0x1de03b822e8b7f 0x23d2117c4d711e9) (w 0x1c7447a44d78dda 0x11c623888f48ddb 0x83a38ece5311e9 0x37f4417420f8c9a)) (q (w 0x17f413b894e8c9b 0x10fc3c187df0432 0x2694426863b08e6 0x22aa239c2b113e6) (w 0x32843a243118622 0x213640088f68bfb 0x27f21b2c3651175 0x19b434248f58436))))) (q (q (q (q (w 0x27f635988f693e7 0x1b5436986230d19 0x2fb629f88e48d1b 0x6fa077c0ef0381) (w 0x285a0cec0d9033a 0x12dc6964a1780f2 0x2fde17185aa97eb 0x170233ac67510d1)) (q (w 0x17125fec4f30cd6 0x2dea606cc270f5a 0x5c40e78c118092 0x166421b86ef0de6) (w 0x3034083810d100e 0x201e30387bb0e4e 0x290a610c7c503a1 0x14740ab49999332))) (q (q (w 0x2fc5ff82529487 0xa241ed4c2f817a 0x31464a585c29863 0x1dbe15286170edd) (w 0x1c2a62ec57b0e15 0x2afc2c346b98d72 0x230441d84c1191a 0x16643b6853f10de)) (q (w 0x23da2c3c1f9116a 0x2cfc0fc88bb1242 0x28bc16282c3147a 0x2784331866b1b8e) (w 0xa2448849219bee 0x18944f0cb63198e 0x29f4536864298c3 0x1ad4259864c94fb)))) (q (q (q (w 0x17bc29f814d0f7a 0x287c0a64c718c86 0x7e4368866b11ee 0x189416282c30512) (w 0x235c5a685950aea 0x26ec53e89bb0c4a 0x12ac56f414d8c4a 0x23dc73a87bc94fb)) (q (w 0x31d42f781f90c2a 0x19142558a2f17fe 0xa243358b4d1566 0x1b546008a8d07a2) (w 0x27843128961029a 0x12ac64f414d8c4a 0x189464f47bd8e16 0xa9404087ee92c3))) (q (q (w 0x15d43de89ba8103 0xb1432547bd8c4a 0x7e43de49e18992 0x18944dd860b13c2) (w 0x1ef60a68ad30b2a 0x15c25a6c4ab0e15 0xb8c49e865702be 0x19ac55984771152)) (q (w 0x182c59885c50fee 0x111c31286d5073a 0x19143de8a8d029a 0x18943de86d50512) (w 0xd3424d83f488ef 0x1c343ad877711ee 0x2a3433586848ae3 0x202c47b8911069a)))))) (q (q (q (q (q (w 0x19142f7839d0ae2 0x11dc52882890c4a 0x53456988bb029a 0x11dc52883c71152) (w 0x228c2e0414d829a 0x11de2d582e3115e 0x22a45078a0b1a6d 0x235c0ab80f911c2)) (q (w 0x86c192821f06fa 0x201461385d68ae3 0x34dc3ac87510f5e 0x15c476988db149a) (w 0x11422b8c8d703c2 0x5342b845d787ae 0x175c3ec457195a6 0x175e203862514a2))) (q (q (w 0xb143234751829a 0x102c67a81f9098e 0x2b4c312821f0a8e 0x23040fd886e898f) (w 0x1494171892a8f7b 0x1ef42e084771146 0x1d44263851f19ea 0x2b4c46b86250ae2)) (q (w 0x2a342ba8ade88ef 0x1ef416286470956 0x235c3128cf503f2 0x175c23b866b15a6) (w 0xf5c5284477829a 0x87c1e38690898f 0x11de31284770ae3 0x199a2ebcd391181)))) (q (q (q (w 0x1d462e2891d0a7e 0x235a3ecc0790fdd 0x1894368866b0ea2 0x18946e382c30bae) (w 0x18941618dc68ea3 0xb143128dc69017 0x1f1a3a8c7511147 0x13cc0708a4311b6)) (q (w 0x198c3678515025a 0xdf40fc8c5f17fe 0x1d441e383d707a2 0x86c10f832508ee) (w 0x11de0f0814d0c4a 0x1d46428854d0f8d 0x7840ab85191679 0x1ef43a88bff023a))) (q (q (w 0x18940fc8baf18be 0x87c1e8837d07ae 0xdf60a683250436 0x2bb45a581dd094d) (w 0x28bc3098ca70c86 0x6c1458663058a 0x294436a86d11b8e 0xdf440587518c4a)) (q (w 0x2af223bc14d08ee 0x2cfc6db8a510b9e 0x5f403582f7037e 0x87e312821f07ca) (w 0x8e410f88a303f1 0x5343a8821b0012 0x87e19281e11016 0xa4c0388a1f0f79))))) (q (q (q (q (w 0x1c31282c504de 0x9be405847707ca 0x9bc0fc80ed02ad 0x202c23b8a270686) (w 0x12cc56f426f83c2 0x15d459f8d171a26 0x19340fc85d71802 0x202c0a6875111ae)) (q (w 0x66a149c477064a 0x2540178bcd07ca 0xc14982c51b8a 0x289c0a6826f043e) (w 0x66e23b81e11016 0x2f406180391999 0x1894162809100ce 0x2a40558d7680cf))) (q (q (w 0x36dc2e18adf0e8e 0x1ac0df8575167e 0x19340fc85d702fa 0x454004823900ce) (w 0x189410d819b0236 0x5343a888d7144e 0xc940f0880b08ee 0x11dc67d8d1e80cf)) (q (w 0x19e03383251016 0xd3462f8c8b14f9 0xf5c0a686250f7a 0xdf446b847707a2) (w 0x7ec42f406780ce 0x16fc03b40a9913e 0x7ec433840f00ef 0x22e403b8da48157)))) (q (q (q (w 0x1de4ca80ab10c2 0x2d8c376857511ae 0x171c4e486650f2a 0x2f9449e40ab83fe) (w 0x7e44b180a90156 0xe74364814d0c4a 0xf1c14483d71bca 0x4ac46b40ab80ce)) (q (w 0x7fc2ba845100ee 0x2ebc1f280a90daa 0x171c4e486650f2a 0x7e4162896319b6) (w 0x53403386c90156 0x182c4f040778c4a 0x2ac59f8c008157 0x19c03b8d2f0c4a))) (q (q (w 0x19e03386c91176 0x2cfa03bc21b1729 0x1c2a095cc0112c2 0x326c03b419b8aea) (w 0x4ac255819a83ff 0x131c095cc0100ce 0x9be03e87ee843f 0x235c00d841d09ad)) (q (w 0x1c243858b290956 0x15d445a87c5168a 0xf5c312821f0daa 0x23dc095814d00ce) (w 0x2d3451e412b8256 0x1b542ba8b450e12 0x19c09583d70c4a 0xf44405412b843e))))))) (q (q (q (q (q (q (w 0x22841d18964843f 0x20da149c8b310c6 0x18946e38b9b0102 0xf1c368868919ca) (w 0x227a040c6251152 0x13741ce837d92ca 0xf463128a510ae2 0xc941e8808111d1)) (q (w 0x2382040c21f00ce 0x1c341d18a3702d2 0x22ec0a680810b86 0x2060958869043e) (w 0x29443358b4900ed 0x22da03bc6250da2 0x1a141a681698c22 0x23dc0cd8a8d0cd6))) (q (q (w 0x28dc32284ab0bde 0xe746f282891566 0x189419282e300ee 0x1c34040812b00ce) (w 0x17143fb891d0b86 0x10c203bc21f029a 0x1a1433586cf0aea 0x1dc43ba891d130e)) (q (w 0x22bc26e889f07ee 0xfda0cdc6450bde 0x66a1e8c685123e 0xa2455984ab00ee) (w 0x7fc5288571073a 0x19c31283250102 0xd341e84077843e 0x15d45a686468103)))) (q (q (q (w 0x22ea0cdc62516c6 0x87c03388f70102 0x7fe31286450bde 0x336c6fb85cf17cd) (w 0x1dc312832503fe 0x31c447b41ff8702 0x87c16280671242 0x184c14588d70aea)) (q (w 0x1dc2288cc708fe 0x534368851b0b3a 0x18940ff82890daa 0x2020ffc3250256) (w 0x1b54457828915b6 0xf460338625088e 0x190c2f7808111ed 0x1b4428d859d08fe))) (q (q (w 0x53431288a9078e 0x7fc1e8812b00ce 0x66a0ffc21f1176 0x7fc66383d18512) (w 0x7fe03b80670c4a 0x1dd4223c9870861 0x137432383f70956 0xf1c312889f07a2)) (q (w 0x395c0b443d18512 0x23dc386891d071a 0xf4421887cf0f92 0x12ac033821f0aea) (w 0x17bc28a84f305b2 0x27ac14588d70c8a 0x4ac323847f0b3a 0x18943678bd10512))))) (q (q (q (q (w 0x1dc0ff866b029a 0xd0c36c4169864a 0x11de3e2843087a3 0x2f44144819b02d1) (w 0x1dc03381ff0cd6 0x331c10f8a2082d3 0x1dc3128169073a 0xa2c5b488d68337)) (q (w 0x161c46b41ff8aea 0x66c0ff84690036 0x11fc32382a5058a 0x146c228859d08ce) (w 0x1b4466385750cd6 0x1dc0b4839d0daa 0x534033812b043e 0x1a4a033c2710c4a))) (q (q (w 0xbc0ae40778c3a 0x9740ae412b92fa 0x5a629f86e6829b 0x66e00187571909) (w 0x5cc0ffc82515f5 0xa2e0f68850843f 0x16ac60682e31149 0xf84606887c88a3)) (q (w 0xf7c44b81030282 0x5042a084508283 0xf7c1ee88970206 0xa2c2ca88d710a2) (w 0x3164299414199a2 0x131e1458cdc88a3 0x6960d280f90b55 0x135e50a84ff0a69)))) (q (q (q (w 0x2b542b8c3f10935 0x1e42e1875b0e1a 0x135c064817b03be 0xd2c17181a5142a) (w 0xf947698a2b03c2 0x3a1c42888bb0642 0x165c2ca8141098e 0x21441008d148283)) (q (w 0x22041f08141034b 0x79c43241418516 0x89415682a08403 0xa2e0e48d9f0dfa) (w 0x27442aa80e114f1 0x1df426d874081c3 0xe8428442ad8dde 0x135e4df86cc8643))) (q (q (w 0xfd22c3c34d07ed 0xcc22dfc5c30eee 0x21622ebc8931b46 0x99a308c89d186e) (w 0x2fd4385461d84ee 0x9be159826e8c8b 0x1a72344cbdb194d 0x128a376c627128e)) (q (w 0x12a2251c093128a 0x15723a0c0e317ba 0x1d041ef80f9194e 0x21823a0c0791102) (w 0x12a23a8c8b715a2 0x5cc38c47418e82 0x20cc41689830e33 0x1dc603e855c8eaf)))))) (q (q (q (q (q (w 0x7ac0f4477d906e 0x2d54545826c83d3 0xf7c0f4877c83d7 0x7a607c88810246) (w 0x22dc44f8719122d 0x22ac080889e8e33 0x2d0c0f581a28efb 0x129c4a284eb067e)) (q (w 0x24c19d887b01c6 0x243a0845f03d2 0x14aa0f4c0e310f6 0x235c2e287ad11b6) (w 0x135407c8131001a 0xcee60d81e901c6 0x326c54584ef0815 0x8c2f681e3195a))) (q (q (w 0x117c34484a8867f 0x6ea2f6c00307be 0x1a24653806514ea 0xf7c5d781e10006) (w 0x15c02f81ba8d13 0x13ec28c86888e83 0x23822f6c5ed1976 0x351439089c90a5e)) (q (w 0x1da438c4689840a 0x704105839d0eae 0x15c02f86890e82 0xf7c26a80f9089e) (w 0x32ec4408aa10bda 0xcec1f184fb0a32 0x23e2344c0e303d2 0x1da42d6839d168a)))) (q (q (q (w 0x20dc38f876d1176 0x12a238cc3df1306 0x1c6445447578126 0x351435347198eae) (w 0x14041f186890e32 0xcec2f680f909f6 0x1a26071888103d2 0x12a438cc0790ab9)) (q (w 0x38c44085ed01f2 0xcec344845f03d2 0xcee481860683d3 0x1b6c29680791629) (w 0x235c22f840d09aa 0x2c3465345658aca 0x36c35e8441088a 0x15961ef856503c2))) (q (q (w 0x61c5d789b3034d 0x13542b2856f02be 0x235c22f840d07be 0x7a4298888101f2) (w 0x17b61058a108acb 0x57c2f683e30409 0x1ec44a58cfb034e 0x135446b83df0a5a)) (q (w 0x13ec28c8cbb081a 0x335c4d989828d13 0x1a2426a83e311ae 0x103444080f90aca) (w 0x14c4071802b0262 0x7a4015800903d2 0x27bc440413181c6 0x1c9c07c88bb106e))))) (q (q (q (q (w 0xddc53941e98c0e 0x101c26980a503d2 0x8c65681e309fa 0x4c407181390056) (w 0x7a42628a6683d3 0x78c27e86bf080e 0x7a609880e30272 0x20dc474826f11e5)) (q (w 0x25145178881112e 0x4e40f181e909de 0x24120f4c13101c6 0x135c29544d391ba) (w 0x3e426bc8f70a7e 0x78c25588d709aa 0x7a409880e30272 0x1a2673b88808acb))) (q (q (w 0x14fc1e045658aca 0xd0c69b8e0d07ba 0x26f446b81e102ba 0x1ebc3ad852b09ae) (w 0x146427786070b86 0x3e40f48565128a 0x7405288d709aa 0x38c09c81e30956)) (q (w 0xac014833f0262 0x7609880e30272 0x23a411682b30abd 0x2964798897106e) (w 0x4e4011802b0c79 0x7427d84090262 0x14fc3da401d81c6 0xace702843083d3)))) (q (q (q (w 0x29c21e0c20d0375 0x159625484d781c6 0x20da31ec01d0a62 0x7c40db426f84de) (w 0x1dc23abc8391ba2 0x15723b8c83503e2 0x9bc44b47b19502 0x1c9c44087570ee2)) (q (w 0xc25185390c0e 0x4c407c869d0c7a 0xa6c64d84e90a62 0x3a643d8463d803a) (w 0x1dc43ab812104de 0x1c9c07180f90012 0x117c61e87db0c0e 0xa6c0988c9b0c7a))) (q (q (w 0x78c00447b1803a 0x13a407187b1145e 0x1ec600e863d08be 0x1ec44a284d7094d) (w 0x18f422f84e90a62 0xe6a26bc881003a 0x17b4102463d873a 0x14425442059306)) (q (w 0x330a3d8c1bb0e82 0x8040e98375104a 0x78444b87b11a8a 0x20944544205840a) (w 0x8140af81d3112e 0x4bc30387270f76 0x220426a80f90006 0x20a428a851901c6)))))))) (q (q (q (q (q (q (q (w 0x4c400e84d70a62 0x2401184a883a7 0x14c4414840908ca 0x135c07181d3003a) (w 0x1024232856483a7 0x135c00e85311052 0xdd60c287b0840b 0xdd410086e11855)) (q (w 0x1eec0f08c89077e 0x316c2b042018c0e 0x239c432843b1526 0x1c2c2cc8893116e) (w 0x20443b68cbd0726 0xdd630387bb116a 0xe742628b23105d 0x297c3698ac519ca))) (q (q (w 0x1db422783dd06ea 0x12342ae807d116a 0xdd62ae80790952 0x1f41ba85ed106d) (w 0x804353855d02be 0x74c1028003025e 0x102428185190a2a 0x135407c882916b6)) (q (w 0x135c298813101c6 0x34320e9c881003a 0x2a0403e80891226 0xaca100c3810086) (w 0x15c0e083c900fa 0x8044b888090956 0x15743e2875b00f2 0x61445a85c30d4e)))) (q (q (q (w 0x135c07c81850bda 0x4bc00e85311102 0x74c07181310006 0x15743ad8200840b) (w 0x2982100c5c30d4e 0x93411c4375928a 0x9b40f5844902ba 0x18f21dfc9710006)) (q (w 0x14e45258ca30cc2 0xefc03c805b0ea2 0x13ac3768003042a 0x16e1ee89710956) (w 0x80402d805914e9 0x135c07c820506ea 0x14c40e984eb1102 0x4c4001812f003a))) (q (q (w 0x24ec2f5405b81c6 0x8044b8871d0472 0xc07b8375043a 0xe6a07bc4eb0dda) (w 0x1560c281bf00aa 0x88c2af8b85105d 0x1dcc0f54205920e 0xf7402a839d040a)) (q (w 0xc4b885390cc2 0x1bb405284eb0dda 0x2514586405589d6 0x51c0a480f700aa) (w 0x220429880f900b6 0x4bc00e81d309d6 0x15607181310006 0x1941058dd91811))))) (q (q (q (q (w 0x16e4a280930946 0xe6a07bc62b0149 0x20240cd80610cc2 0x11fc2cd83c90402) (w 0x61427586ed01ee 0x16e275805b0e32 0x167422d847f0941 0x135c07c805500b6)) (q (w 0x14c40e984eb1102 0x4c4001812f003a 0x363c2ae405581c6 0x31444c1405b81f2) (w 0x3e402a805b128a 0x74c275888109ae 0x39da02ac01d0a62 0x74c2758881128a))) (q (q (w 0x1d5a02dc055003a 0x181c393877104de 0x15c6ec840a80c3 0x18404984a308b6) (w 0x220407c805b0c56 0x14c40e984eb0dda 0x38c001812f003a 0x4c402a889703c2)) (q (w 0x240118b5c80ab 0x7402a84d70a62 0x347c080401d81c6 0x7202ac88310ee) (w 0x1ea4610405b87ce 0x74459b87c480c3 0x12ac262828505aa 0x158c65d40f789aa)))) (q (q (q (w 0x14ac25580608263 0x235c09a88db03c6 0x16c07184d501f2 0x15f40e08cbe80c3) (w 0x744218839d1982 0x22d43b687c507ee 0x13a4232805f00ae 0x28bc25e85190a2a)) (q (w 0x4a407189410956 0x51e00e80610a62 0xc5c0e08cbd0e15 0x11941bd805f00ae) (w 0x14542748a7314fe 0x28bc25e85190a2e 0x14c467289410956 0x74071848d0252))) (q (q (w 0x3da0a3c14700b6 0x235c09a81e3103e 0x16c07180f9028e 0xac6568a7281ef) (w 0x740718135013a 0x32c004414780b6 0x51c09485310d5e 0x38c07b83431776)) (q (w 0x32e45d805b003a 0x3de00e812916c9 0x51e0718b430db1 0x2a1c0a386111185) (w 0xcc42eb83431776 0x22e20e0c4d501f2 0x8b4134884f0a1e 0x51c44e41c18382)))))) (q (q (q (q (q (w 0x40454383431776 0x70444688931132 0x1db42e2870709aa 0xd920a3c05b116a) (w 0x22d4126876d0d62 0x9b420a8239120e 0x14e464d865b09d6 0x16c0a3862b03d6)) (q (w 0x7407b809b0252 0x113c07b845f08b6 0xcfc4fc40f78196 0xac00e809d0052) (w 0x38c02d813513be 0xd2c577402981ee 0x241c44b88511176 0x299a0a3c4ef128a))) (q (q (w 0x51c27e86bf080e 0x7404e84a700c2 0xa407181350056 0x3dc4ef84650196) (w 0x116427d402980b6 0x3dc014802b8812 0xa600e83e101c6 0x21a447b857d03d1)) (q (w 0x2d34562406191c2 0x2f9c65e85cf0bc2 0x1d040308ba50d56 0x146428b83e503ae) (w 0x135428084fb08ca 0x4c402d88d7089e 0x74014811d0056 0xa408d875d01c6)))) (q (q (q (w 0x1b6a014c01d01c6 0x18600e81db03ba 0x1034298852d11ad 0x269a04ec4d501f2) (w 0xcea065c4a90046 0x235c20684d501f2 0x38c06540f78a62 0xa600e802901ee)) (q (w 0x214430387af026d 0x2d94094811b11ae 0x16c44b801d09aa 0x302428c87408197) (w 0xa140d284c3082a 0x12a42538cad07c2 0x78402d89df0a62 0x74065809b0052))) (q (q (w 0x1eec1c9899480b7 0x131452f8607197a 0x113c3a083e103f2 0x3de04d81e10952) (w 0x145c07b840d0675 0x13ec65d84090a32 0x32c07184d501f2 0x7402d811d11ae)) (q (w 0x117c03040f78052 0x27246d7899480c3 0xf841f287ab0152 0x12942538741013a) (w 0x13ec65d80f70a32 0x26c02d811d00c2 0x7407184d50196 0x9a200ec02903c2))))) (q (q (q (q (w 0x15ca014c9130972 0x14ca02dc45f030e 0x5cc57d4061803a 0xf7447088a91102) (w 0x173c212409d80f2 0x27602d809c8153 0x229c41a8e8311e1 0x177a065c87f11be)) (q (w 0x32c2e287d7182e 0xf7c21281330b92 0xb8c73e40cb87ba 0x260c44b822d0666) (w 0x1c1c30387270ee2 0x8b45e740f78b8a 0x3dc43f887310ea 0x32c07bc5c50e0e))) (q (q (w 0x12942558a2f098a 0x16c1ef83dd013a 0x229a04ec40d15ce 0x21fc44a88df043e) (w 0x22ac4ee88ae8197 0xccc2f782e3174e 0x32c44b822d0bba 0xf7c2e287d70e0e)) (q (w 0x2b9c20680f907ba 0x4e4097801d00b6 0x13ca02dc3df0006 0x5240788697066e) (w 0x4c60df81b90a3a 0x27402d83dd0151 0x18400e8ae701f2 0xf7c0018139025e)))) (q (q (q (w 0x109402d8532813b 0x7457385cf07ba 0x16e1ef80030272 0x25f4110814d1531) (w 0xf041e583cf152e 0x189c20580f30372 0x17c22d805700b6 0x4e4097820d013a)) (q (w 0x21d202dc3df0006 0x17e650893d15f6 0x181c61987970931 0x14cc2068ca100be) (w 0xdc520889700bf 0x25f411084ff02ba 0xf2c1de83cf0036 0x278c0dc83c1073a))) (q (q (w 0x8341ef840900da 0x14c42f480f6813b 0x3e402f80f907be 0x12643f488f880bf) (w 0x103465086070f2e 0x225c02f84eb0a66 0x3e409c809d0816 0xf7c001812f00b6)) (q (w 0x13a45c7882280bf 0xe741e98a4100be 0x9542058eb507fe 0xf401b825d049e) (w 0x4e402d809d041a 0xc097814f01f2 0x144c191403d87be 0x17e4c082fd0b2a))))))) (q (q (q (q (q (w 0xb4a04ec4ff0035 0x2c9c0dc806b00ca 0x8340a7803d1d4a 0xf61ef8003025e) (w 0xf40ae8a6f12f9 0xf7c001812f041a 0x32c3f78896807b 0x1d1c2e140a992fe)) (q (w 0x32e64d819b1aee 0x2744099cae50b9d 0x11e45ea83dd0196 0x28c0df8ca100c6) (w 0xf7c03582831d3a 0x4d610683ff054a 0x349402b8ba70261 0xf7c14d86a507ba))) (q (q (w 0x11740654137841a 0x6cc2b740cb87be 0x5361358062828f 0x4dc1ee80cb028e) (w 0x88412b82a501e6 0x8340a583ff01e2 0x1b475181be8197 0x4dc054840a826f)) (q (w 0x1d1c14f826107ba 0x83407c83df0b86 0x126469d82a08153 0x181c2e187970e8e) (w 0x102c226840d0846 0x6fc03684cf1482 0x328406580a90036 0x88466f82570146)))) (q (q (q (w 0x4e41ff82a5026a 0x5240a5805b041a 0x4bc01e80f301e2 0x242a054c3df0006) (w 0x220441b8269052a 0x1d1c65085fd1aee 0x1822065c3df0b86 0x133c59380cb0846)) (q (w 0x4d622e814c8197 0x1e5c47c84970fd1 0x9ac031844f0c0e 0x4d45208ca10146) (w 0xf4c05180cb0816 0x3cc0d883bd079e 0x4bc09c805b0292 0x2a41ef803d0006))) (q (q (w 0x9cc1c486fe8197 0xa8c150834701a6 0x22a209bc3310666 0x18ec14a82a90de2) (w 0x88c115825f0bde 0x2bec58788f7026e 0x1fac3a3870d1102 0x171445a85c30e0e)) (q (w 0xef444b839d047a 0x1e5c6a8413787be 0x4dc4148607081a 0x398c35141378956) (w 0x19ac45a881111f2 0x1742b781370d5e 0xb1c05e8c3b00f2 0x2c9c0da81b10196))))) (q (q (q (q (w 0x3cc054839d07a6 0x3e401e814b0292 0x4bc10681390086 0xf602d83df0006) (w 0x3284054cafb1101 0x25f40ae80370197 0x8341e78b270356 0x337c065413782be)) (q (w 0xb8c43a414782be 0x65c00d8afb0b56 0x53607c83430296 0x3e402d815f0195) (w 0x341411040cb807a 0x8341ff8e9d0176 0x53c1fe80bc8177 0x144c10780a88337))) (q (q (w 0x6c17e83230a36 0x3c401c8197167e 0x3a7405d8221017e 0x834065819b07fe) (w 0x51c029805902be 0xf40c38185026e 0xc09c812f00b6 0x398201ec0f907be)) (q (w 0xdcc16483ff07a6 0x14640ae4053841a 0x4d2054c40b1582 0x173c41080f7030e) (w 0x2a403689d70146 0x14c301860f04ba 0xbdc1ff83d31a7a 0x86c1b982c907ba)))) (q (q (w 0x14e10683df043a 0x1b60018dc31a09 0xfe001803f1a09 0x1114299805f0139) (w 0x1014203807502ba 0x3c403686b3007e 0xf7416682c30442 0x2c9c10683df1d4a)) (w 0x7f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,136903090692231),(12,7261360160768925175141195976376392),(13,995415378846400626),(14,14161666199),(15,113811735502881),(18,74962293182698312127078598),(20,8855473083360102457383),(21,7896156836882275721362),(22,968389382498607239),(25,6752269527285920596103),(30,72542670331745265291247755),(31,40047354601175009425899925650535497867),(41,328067928892825672683131432492853202346006),(42,74962256118053584033284126),(45,62569032319924574599921803),(48,118211393142935),(51,139104395567159),(52,936862535705043083),(55,72845898136035275971076235),(59,14020088496555383291949),(64,36574286156377732552253472),(78,66801195282514881545879698),(79,571995099381985655736910659698),(80,510079659085119510680716787846),(82,72544035498885956042481686),(85,9187564045973415370897),(107,916177787583101432530488442964),(108,8117414157133615882380),(109,100615918420001),(112,8338914727845095194738),(116,990912326558498963),(117,63475173277808086433841299),(119,66497856869814173953056908),(122,4462655047742924050855373231497355),(128,62126769504288),(137,25993897478173524536410118),(143,544997682688040992),(149,58337017197027276717432967),(150,614085060385566118166249226354),(152,188591442872195216207427061292494920106301537737867378),(153,8375808215994259308658),(160,1139532211961094177),(161,117277610963797497126060049),(162,6936809416135599331503817682403334),(166,1336497012554222574166574051906717684266977214144989839374),(169,55616380669045303061651592),(172,9335174030109292626078),(177,1841989291971141638),(180,544997684231725112),(187,1845914700285031845176991568633874),(188,85232590958001442349342730),(197,409860003831472157),(202,1139547609620979900),(203,4462669911486872350414054800654482),(204,120407194820742),(206,4462669911486872350414054800588938),(208,71281717476027459592656562891572617242),(209,136354878382214),(210,105563586494497),(211,1288047087694594070),(214,9187564043225575850098),(215,8486213926214093299735),(219,1288047087694561294),(227,126456119214201),(230,1540279456911474758),(231,1288047087694594062),(232,193519952724000),(234,1139531115805270173),(236,8080637788417044865139),(242,8855148809891133005857),(247,136355549855849),(250,86871888822305),(251,19647221500728248306376718),(252,105563586428961),(254,8080619774019407945867),(255,4243016879569862082582),(260,5866753748655930482823),(265,193520221224992),(267,111234457600773039487164461),(268,222104838832168),(275,3800263490556664102922),(276,11437526317883373985814),(279,8523391177982414659698),(281,1040455773166624950),(282,1044962120432017577),(290,66499000698567076326113426),(293,9298280541963484414134),(296,74962256293718162583183475),(297,1080969476101775532),(301,128105521250476),(308,1080990366620844071),(317,1116992773347090489),(318,4132561606655254863912),(320,1020100375767538236669171064861),(322,105563317993505),(325,6125567491376331643235541662752778),(329,62266764097633004798017568),(333,120410953375858),(342,6936868841488946826899891111444552),(345,106394770266964405961097232),(346,11806208973589243486237),(348,3408064),(351,33852284366665173325643792),(359,626470506182420868841535438992),(360,131954281717937),(363,995413728840712342),(373,34456525938062699905761286),(374,136905372598441),(375,1558296054712582170),(376,626472923849592648565219623026),(377,100617327632498),(378,102816350888050),(380,819754100241612915),(381,716158662482206859),(387,563016479981961241),(389,846816880043695580120248672326),(392,8855301948774091194429),(394,9187577554025263587538),(396,64078972100324597892792456),(397,139102986379445),(399,136904768463029),(400,503638508511097501599067267999990800597032),(410,2535600817008984088925786398326816),(412,136905372786914),(413,47834259308566),(414,53170438334111096570304130470648160262),(424,7932820613957418115208),(427,35736879628313),(430,36269877760486248263516184),(432,10551893424771143295001),(433,9187564043223428407410),(435,1139531115805499549),(439,136905640812658),(444,1121530463137374361),(446,7084387426824400338976),(447,35738154827808),(456,32438948806682),(459,9335156003616356540603),(467,11585073224685896048666),(471,1080983771161509969),(477,37478951172067865624117276),(482,50583642456090),(486,134155586912370),(488,139104931954745),(492,66526292607008),(506,1441187618913452080),(508,86743822051025619362488346),(509,1441187618644951072),(513,216059672625224),(519,1866207014920265816679560325292065),(522,7933054828629254725777),(523,74962293182698311858643142),(530,8338896710697806643314),(534,12886179873),(535,8560329705974331457736),(536,193520221159456),(545,9187559539076192723097),(547,235851418828832),(549,409868250168680467),(552,532377693172809480414463901836),(553,27506272503543844001349638),(560,119860794867915),(564,76473708761179823164465352),(568,9187564043225106022514),(569,578499964477674730587475128130671147909160),(570,120410617782426),(571,226505569992736),(576,224314666877000),(579,193520221225040),(584,14315218372491477352488),(586,1504246261309063238),(587,1504246261309063182),(588,1504246261309030414),(589,777520040665260331767880409137),(591,65894168840374084862853258),(607,66196436616743308373516302),(608,224306345467980),(611,12953255969),(616,9335043406478376927403),(617,1135043459901522009),(622,9150449853955188408377),(624,544998782937587741),(625,1040449725516931207),(631,120410819158130),(633,134154512908402),(635,118211661160562),(636,120410684416114),(644,7504798598752878630140239046606888),(656,12618090910408166268998),(659,100949475293838794884833294),(660,1540279456911376406),(661,1540279456911474710),(662,1540278906820018198),(663,1558295504352788506),(668,8523413693780991590534),(673,76472675203001115532853273),(675,1117027411990839411),(677,842271545871089778),(680,36271058496239748084465688),(682,1017933926738837618),(683,76469022621574281231269920),(685,124523824041323385426673696),(686,17594266599438),(696,6369444173129997105283213407166497),(703,16926990841650492131688462),(705,224306613780509),(707,11806461178467179749408),(710,1139547611030315221),(716,6174736416),(719,563016481593032760),(720,1117024664419754118),(721,2454429078053575525455006456414240),(722,1585333594590093344),(723,1585329197416046624),(724,10551803340134145040406),(725,30790016974870),(726,11806479192865621934097),(727,8855256894083166822423),(728,10551947470165694996494),(729,12322888959833657655327),(730,26296202859679909463449614),(731,43432857034774),(735,35738154893360),(736,66528238829624),(737,432),(738,420),(739,416),(744,19647221536770239666315286),(748,9150666037728257966112),(755,2176963526717664985094),(758,66496713050082214595928203),(763,9298086840439994327101),(764,1499200),(771,428),(774,9335169526511208890573),(777,9150670557827942711496),(778,990912328974811250),(780,48384350666774),(782,1342132616232787978),(783,4132561606655254822952),(784,7383589410300383460056998363881504),(791,74960485185570012391538712),(792,940931153109499728499986358304),(794,1657386792527921232),(795,1657386792527921200),(796,1657386792527724592),(797,1657386792259289136),(799,8560329705974331482318),(802,34155548983360943060033568),(806,9150449851753615007760),(808,93696068076206599713513494),(809,8892371099301170544844),(810,1000367381845531651190460612648),(813,134705409843314),(814,1121523863047790743),(815,1585317101915709472),(817,139104664330354),(818,424),(819,1693419988130136120),(820,124258908258418),(826,10604478497),(827,66497856761726133561598091),(828,7707625170669437038695704552898632),(829,846853145309220565352855535686),(830,1139547609687883890),(831,139104932405362),(832,136905641074802),(833,1693419988130267224),(834,1693419988130267192),(835,1139531664151781490),(836,10604380193),(837,1139547611030061237),(838,9335137989766931775669),(839,1711436585663037532),(840,9335169523759611019379),(841,1711436585126035516),(842,1135041810433212531),(846,1085484072322023622),(847,569518312461471699435135221875),(848,1711436585663037500),(849,1711436585662906428),(850,986406529451376754),(851,17594266632214),(852,62129386946608),(858,9150512907648506642489),(860,563014282167058464),(861,34759827421229969580310534),(862,986402131270672523),(864,1135044010866016371),(865,1017933926604423282),(866,9298276030116244635762),(868,139104932995265),(870,1585333595194130464),(875,115458788237401),(876,139104932528242),(877,986402131404865678),(878,1504253408134668358),(879,48362899542837422411882630),(881,68727262249052),(882,62128313196576),(883,544997684231733304),(884,1139543210634739888),(885,76472675203001665288863776),(886,8892299034010014236811),(887,213311497658440),(889,213856219643910),(890,8486466158039661658246),(891,216055242899462),(892,33853797224871843798065196),(893,218254266155014),(894,213308745809960),(896,222652312666118),(897,224851335921670),(898,224853617901608),(899,3449143),(900,9335137985368885264541),(901,6174670880),(902,3547451),(903,1581114),(904,27505460707176516705017862),(905,1139547609016713330),(906,27202970889757340920266758),(907,3350811),(909,1010265460739090184216986771485),(911,3383583),(914,2914918868503589281814),(915,3514655),(916,616566985867709920896671506464),(917,1139531664957284466),(918,36270136028414079079350296),(919,616566985867709920896671514656),(920,213310893555784),(921,3187043),(922,120960977133715),(925,3186987),(927,2140020494574620327942),(929,56628540162062),(930,1360219038525210638),(931,3547439),(932,614088083290492036487918715022),(933,282266651374322594358569009170),(934,43432857034778),(937,2332704912893443004169322554933270),(938,827016490278240978391219650574),(941,3547447),(944,164380478373928),(945,3416379),(947,11807033205447031390240),(948,292766963208470545),(949,1441214007528095800),(951,71635385522569407101362208),(955,3547457),(956,5906235424),(957,513464788983578696),(958,8855301948767514066976),(959,37480131907821365445066780),(960,220457719136328),(961,222656742391880),(962,224306009833544),(963,3318087),(965,3318091),(967,3318099),(968,2878034390303264333830),(969,3383631),(970,3481935),(971,3514703),(976,3187027),(978,11806479192865622130736),(979,282277532887434866873424109578),(982,3449175),(983,3514711),(985,118207567519858),(987,1020135437826175645975857856537),(988,33853797224871844402069553),(989,3514715),(991,7464233779847732961745848897241160),(993,10551929453568162258970),(997,563016481593065532),(998,68725584363552),(1000,396364600662482975),(1001,222653185146895),(1003,3449191),(1004,78621994049584),(1006,72542633564358457529598000),(1009,1085494518957662409),(1010,4132561611054912176177),(1014,7084369466306188484638),(1015,56628540211214),(1016,623987673857896919474481913882),(1018,3416435),(1019,3449203),(1020,35063091916325800731099158),(1021,76473708761179823500034248),(1023,32989308665882),(1024,544971292731113504),(1025,120410617757789),(1027,299616249482079733130228662303),(1028,1040449725315760270),(1029,1139543209829433517),(1030,1085487920612253835),(1031,11806208973589243494429),(1033,66526628151328),(1034,132505983885488),(1035,62128581705807),(1036,10552357313124948500506),(1037,563012080190840864),(1038,3221569574),(1039,35737886261265),(1042,4243016879569526505487),(1043,86871888756769),(1048,50582836731921),(1060,1121528813870293106),(1061,963870386419859479),(1062,1116928445407166496),(1066,1035945575932190859),(1067,96723216019005593306497079),(1078,76473561092630749182853276),(1084,1139534964968824946),(1085,118211393020039),(1090,1139528917520367730),(1096,8486186851288941322263),(1110,139102986346675),(1114,413),(1119,76472638732920062094139546),(1126,118211795402866),(1129,931039717331005828323848421448),(1130,4665484102188652763256395961466894),(1132,1117024663345430617),(1133,136353804386393),(1142,931043344219167655751412547668),(1146,1135039609665093801),(1149,11806461178465904492561),(1152,12765858553518430576722),(1155,131954281414705),(1156,113813011112078),(1158,2398346963154150572049),(1159,3394610784961363705887),(1162,1499166),(1164,185710652966751841187747029015),(1165,50032946708506),(1166,3449209),(1169,32989308600346),(1170,1585315452715278367),(1171,13872496542763753201751),(1172,124259646742642),(1173,63779392602162),(1174,4464580488031405129753),(1175,106394622792125097779626016),(1176,4612095881731566207007),(1177,8486488679886492393677),(1178,544997681681326112),(1179,62126769537056),(1180,3481959),(1181,1117024664621293736),(1182,517946946456313882),(1183,118211460325511),(1185,120960977617035),(1186,116562259992721),(1188,990912328638808198),(1189,3547423),(1190,14429634631),(1191,1360143716006101034),(1192,1441214007528063008),(1193,37481165033591828967522336),(1194,10552519497145816055840),(1195,131955691233486),(1196,114363101986887),(1197,1504245711217238030),(1198,118210788794503),(1199,7859263322892843270280),(1202,35738154893344),(1203,1121520566459342962),(1204,8043712770668483002454),(1205,11437526296992653131814),(1206,86441553801710807428620317),(1207,118211527385238),(1209,1288059732078305294),(1210,837771247731761298),(1211,931005871798895159290219675704),(1212,9298280541963484373107),(1213,1504334222239252494),(1214,106115288629401),(1216,120410953269362),(1218,5903647235703502340231),(1219,3514721),(1220,66527433523256),(1221,36573289906100810423828520),(1222,62266542610603327629811734),(1223,68725382578205),(1224,66499000716595771708375155),(1225,4464621020978478514208),(1227,716158662817759366),(1228,544741980185123670825773383814),(1229,8117553798412569755763),(1230,1040449725382910154),(1231,136901480063090),(1232,1139531116141191322),(1233,986406529787306098),(1234,3481903),(1236,36574286156372784414244886),(1237,1445686270402904086),(1238,409860003831472150),(1239,284752808613717738307371589654),(1240,1288072926284996630),(1242,2547999),(1243,1292563332980850710),(1244,7896026205551691227270),(1245,139103053766856),(1246,1117010367546597430),(1248,3416445),(1249,102266997989522),(1250,120410952876179),(1251,1139547610090455154),(1252,3416411),(1253,990912325082046578),(1254,139104932921458),(1255,62870636581025026764054663),(1257,1855545174051389472),(1258,1135012671697158205),(1260,8486340029205837258813),(1261,138548934615101),(1262,13208413754460270542886),(1266,83566574952471),(1267,118211795427475),(1268,8892371089404626256054),(1270,8486340030308973068315),(1271,1288065229636419601),(1272,12323393359143632035854),(1273,13872514559911175979064),(1274,1017933926738862194),(1275,1441187618644819985),(1277,76171514199764860964839538),(1278,15570763896),(1279,1121520564580032626),(1280,76171477306276163790143656),(1281,1116998273120780461),(1282,66496823744058005826723980),(1283,864792845160382608),(1284,986406530055766216),(1286,9335038901779036323954),(1289,120410953146515),(1290,118208171532426),(1291,113812741693455),(1292,1139547611097522345),(1293,68724845707293),(1294,1918659564040838266886),(1295,105561236906039),(1296,136352327213111),(1297,121510196109427),(1298,13651153631026661179442),(1299,1116998270905163831),(1300,14428987415),(1301,1302582),(1302,127008023109782),(1303,132505379938511),(1304,1139531116342493384),(1305,990912327095312498),(1306,139104060407989),(1307,11585073225236054728730),(1308,120410952753266),(1309,1085481323139809415),(1311,8523391177432659263695),(1312,131955220938833),(1313,8154420248466060157078),(1314,9187523489386238115992),(1315,767595368392434643754484768818),(1316,1099002568590942322),(1319,968390482010407062),(1321,1085485721589465289),(1322,113263322407050),(1323,968389382498336903),(1324,76473708756653131980701811),(1325,1139547610493157490),(1326,1044962120431689863),(1327,1139544862251253964),(1328,936862535235281035),(1329,16711614569),(1330,53199119357152700186869899),(1332,136901547139241),(1333,1049459124130234482),(1334,986406529921523826),(1339,26296202859679909463449626),(1340,120410952876146),(1341,990912328840626290),(1345,1504246261309030431),(1346,8855486620552029077654),(1348,1139534962821079154),(1351,990912328639299788),(1352,10551803340134145040398),(1354,42041298039091981039655947453574930446),(1355,15906611389),(1357,515043206896254627164032450700),(1358,1121528813870252208),(1359,1135039612819579088),(1361,1040449725517127830),(1362,114363102093451),(1363,900821639964467334),(1364,1085494518957400233),(1365,28110587807869520008265734),(1366,15975173128198677585934),(1367,968391032034115718),(1368,8523382168583599734931),(1370,8523377664984039940300),(1371,55616491349509745386070151),(1372,14430126215),(1373,8523382166934332252302),(1374,8338910223695174844530),(1375,11806208971389213605905),(1376,1035946125889749192),(1377,8486466158589753491595),(1378,981899081869263046),(1379,13208413754460270772294),(1380,1121528813870252205),(1381,1121523315976364201),(1382,1040455772629557383),(1383,136905574195431),(1386,130868618315755808209649678),(1387,1017933924591100018),(1388,463919145969901590),(1390,9335169526510470668403),(1391,66526628208720),(1392,8080637785666051260531),(1393,11437373169657520209951),(1394,8523382168583935721586),(1395,127008023134415),(1396,1121528814205984976),(1397,409860003831472142),(1398,128107534688406),(1399,35737886392352),(1400,1139547610090717298),(1401,1842020078430904330),(1402,123623216985036756824997898),(1403,1842040971433844776),(1404,76473745654662473360932978),(1405,17044175241230),(1406,127008022716551),(1407,517946396431958042),(1408,7017941531336978980200174183464966),(1409,186368428949510),(1410,136905372393641),(1411,3357573164031870754841),(1412,118209782145162),(1413,7637672709877644050571),(1416,1585329197415661585),(1417,8117283551094550700171),(1419,35738154893343),(1420,5128429063863818928134),(1421,34456636623030742931537938),(1422,230281935322067132098109628426),(1423,11584825526706189361181),(1424,562985691509030944),(1426,8375758671996754477194),(1427,106115557032093),(1428,1585333595462623264),(1429,30830486416546749686562822),(1430,9335174029560409325768),(1431,120402764980251),(1433,8080367507011749019670),(1434,16711614581),(1436,118211594018951),(1437,4612095893826194112543),(1438,118211594150041),(1439,139103053611165),(1440,1085466478122434705),(1442,1139527816330846322),(1443,9335038907277064642675),(1446,14026506272),(1447,118210788843673),(1448,14905532197248960987176),(1449,1139531116543623282),(1451,118210789040281),(1452,1044962121573015718),(1455,299601136654793800024525520911),(1456,1121520566325100658),(1457,1139547609687761010),(1459,8892371093253520957623),(1461,626446022704158281875865084041),(1462,1139540462862295195),(1463,284752505349182113926925770781),(1464,15827824379233628250182),(1465,9150422813657874776121),(1466,1139547607003398258),(1467,118207768879242),(1468,9335174018562608398450),(1469,12765664862997775466522),(1470,12618090908207934595091),(1471,37783396389389903293841439),(1472,1657393389933232205),(1473,968390482144624790),(1475,14429085719),(1476,120960977158219),(1477,409863304178384925),(1478,15054128499941211496480),(1479,121510733349021),(1480,136904768422005),(1481,13651113095329265180691),(1482,9187564043226314096808),(1483,16712106041),(1484,11806479223652350337056),(1485,1121528812594897041),(1486,1121523315976560841),(1487,127008022913159),(1488,986362543550120025),(1489,1135044011469906035),(1490,139104932823154),(1491,136904768495769),(1492,11806479192865622130720),(1493,1017931725836279922),(1494,960756330244797690802749276192),(1495,105563720744993),(1496,463914196288331787),(1497,936862535235395729),(1498,13208990287230585585702),(1499,97311141593120),(1500,121510397894811),(1501,1116998272919207993),(1502,1360149214235279398),(1503,139100905865373),(1504,132502963167313),(1505,35736275640337),(1506,130306826453197),(1507,118211594469399),(1508,14905261979072161218600),(1509,1414190210337841178),(1510,53199119357155448965939336),(1513,270248416926556186),(1514,121510666289355),(1515,1080943079768653856),(1516,1950094374927065105),(1518,113809252556943),(1519,1139547611365736648),(1520,986399382491603098),(1521,9187577559522016379086),(1524,14020088512500852293692),(1525,11437499272096421175334),(1526,1117012560395837527),(1527,14429577351),(1528,10551929453568162258958),(1529,10552519508134287638559),(1531,517946396499173398),(1532,1135039612819472587),(1533,9298280541962209190092),(1534,7748434218219788238904),(1535,132505379938449),(1536,1139543211641249949),(1537,981902930159935638),(1538,851282596369686674),(1539,12765561280206010277919),(1541,136905372278937),(1542,517963990832963606),(1543,33853797224871844670505009),(1544,104576326557677773400432651),(1545,7416298266895443984529),(1546,1288047087694594065),(1548,100067437764751),(1550,1067469673812541582),(1551,1121530463137489065),(1553,56826413324833400894414988),(1554,936862535436583047),(1556,5903674262249538740366),(1558,118211594543305),(1559,4300346260868405273695998455152776),(1560,9298023808194401697969),(1561,8043708259925788049435),(1562,1504245711217672223),(1564,1139544862250991793),(1567,118211392749703),(1568,2140056523923073073162),(1569,716152614832693382),(1570,1135007172125237302),(1571,1842004685268148230),(1572,28723126303),(1573,114859759342597481028821024),(1574,213309618290737),(1575,1824007878944710662),(1576,287),(1577,222105711312945),(1578,26297162157928485549760526),(1579,1085494517682217105),(1581,63140865328790318081152541415906402353),(1582,68725584298016),(1584,9335174030110097776754),(1585,16107700273),(1586,85221950218374),(1587,927843788423381007),(1588,3506368),(1589,936862535235281031),(1590,968388282986668167),(1591,1139531116342476954),(1593,56825306493165181198278796),(1595,792357796324581029851909455904),(1596,1080977173152120881),(1597,130304208887976),(1603,124808999886995),(1606,1441187618913386528),(1608,1135039611141693582),(1609,708177871660773688811612012558),(1613,1859699),(1614,1049465171377447046),(1615,1121528814205796553),(1616,113260302041103),(1618,12617969311018801094687),(1619,105563720646689),(1620,7600896314770914394139),(1621,8855274911783164182555),(1624,1139531116678127770),(1625,1085481323139833991),(1626,927847086958313487),(1627,164378196393990),(1629,995415378779332754),(1630,138553096110173),(1634,1540348726211133462),(1635,1139547610761625714),(1636,9335174025712856965339),(1637,7933045807683017572498),(1638,1139540462124204220),(1639,13577348635934797389889),(1640,12886147105),(1642,1085466478122467473),(1644,7416460396482029322385),(1645,1121528814205984944),(1646,1581086),(1647,869298093518168209),(1649,1932087675817869326),(1650,139104932995150),(1651,1441214007528095776),(1653,1135026966689980494),(1655,37481017459626041728663592),(1656,321263112565330333312722423503567937839244),(1657,102260688543771),(1659,119859249930267),(1660,14362542169),(1661,12885172255),(1662,136902688170168),(1666,6789217058629136621704),(1668,8043618172539877081231),(1669,1581110),(1670,6287829244992428595538186706436102),(1671,12886196257),(1673,927847086018904097),(1676,927847086958428193),(1678,1135039612819472525),(1680,128103306305670),(1682,1139531116342124698),(1687,9664208929),(1688,136903225057464),(1689,9150666030035837517881),(1690,76473450466220498912600240),(1691,11437499272096421175318),(1693,1035941176207327271),(1697,9150422813659686715424),(1700,85765866643483),(1701,96718677800160054364004384),(1703,64986551913254707258335368),(1705,7600923335263932358715),(1706,12618036865563303231567),(1707,7896044219949998620695),(1708,1117019163639873575),(1709,1085495067438088337),(1713,1035933478015516705),(1714,12886081569),(1715,11437373169657520111647),(1716,747734221765796387574675292166),(1717,981863889644298289),(1718,11437373171306787553299),(1719,968358042658816138),(1720,8486322015906839584791),(1721,5111707026057354508643886771110033),(1722,15435489319),(1723,1360213543517290510),(1724,594274090083926924079702065292),(1726,1080977173152145472),(1728,222659493994568),(1730,11143175525098584375334),(1731,224308761436232),(1732,986391133134405766),(1733,1842038771873669164),(1736,1040445877024596103),(1737,10603733025),(1738,138553297944777),(1739,1751932692720738310),(1741,810740302440702093),(1743,1751930493697449994),(1744,1085494517749522601),(1747,8043618185727237677083),(1748,1396182408629731369),(1751,1558331239084736571),(1752,459421591307386920),(1753,117276946628805965713432614),(1754,61479310120983581738122350168600051751),(1757,950361788171845811),(1760,1918659564041710747663),(1761,128102769434758),(1762,5903674260600472608903),(1765,9298194926832661831741),(1766,1085494517279621265),(1770,9150404801458388541468),(1773,2398310943702107897862),(1774,100061396852759),(1777,13824679951),(1783,1824007878944710671),(1784,1121528812259319953),(1787,139104933027954),(1793,1085495067505229969),(1797,1747463181846544456),(1798,1117010367815032890),(1799,138542827675707),(1801,85766269542459),(1804,15717659162145441464860687),(1807,19647221518752542554808326),(1808,136905372786872),(1809,117651435413527),(1810,8043744286519219970071),(1811,12027736552154121953286),(1815,4612104892779514535976),(1819,66196547657538609962229900),(1820,55617266144289887205113992),(1821,76472675473257231524511897),(1822,1085494517749383337),(1830,160950038792310310146978955270),(1834,16106659889),(1837,16106790991),(1841,16913219677),(1843,1824007880823758854),(1851,9663946783),(1856,1288061931101593622),(1858,105563317084191),(1859,105563720712225),(1862,1116994972370542650),(1863,1135043455740772441),(1864,1135020366264770638),(1869,465519862336850895076083253388),(1870,869295894763380881),(1876,72846304009446391815987376),(1884,14430126151),(1891,435805674616520401644369838214),(1897,864793393237540897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4650814d112d 0x6e40af8059030e 0x25f416183dd00d6 0x2c9c01f814b029e) (w 0x83402d803d00a6 0xf7c0018139025e 0xfe6b7803d81f2 0x14e20485930139)) (q (w 0x139a02dc8f51401 0xcec28280d51606 0x114045841315b2 0x155202fc55d0d4e) (w 0x444294406b8b9e 0xf141778453091e 0x1eec3d785bd095e 0x342c45d406d8c0e))) (q (q (w 0x1f3c4a58bd917e2 0x15bc46b85751622 0x1d60f885730536 0x28b2051c32b15dd) (w 0x6f2054cae7003a 0x171205dcb8f0306 0x9d462040cb8fae 0x3de1d18b1e81ab)) (q (w 0x73a097c6a311f1 0x2e5a09ac08502e2 0x4de49585ab0cd6 0x10c20a3cbff0c8d) (w 0xaac382414d895a 0x1314636414f854e 0xe941f28e8c8337 0x1ddc1f088571182)))) (q (q (q (w 0x241444d85c30b32 0x166c28a85348357 0x7062a68598836b 0x14aa0e9ca090a69) (w 0x11417541d79556 0x1f0c5f883331ace 0x19120edc94b0eb6 0x1f4446b41dd87e2)) (q (w 0x2ac20f1c40d084e 0x352c45541e9824e 0x23fc45e889911fa 0x339c699896483d7) (w 0x4020f8c8b50eda 0x2ab2100c8cb0d6a 0x11ca102c5c3011e 0x176425885a70a16))) (q (q (w 0xc1444b89350692 0x181c4c386650202 0xfac107c20103e2 0x23404386f2842b) (w 0x1d340258d9e810f 0x2341f28882811b 0x21c15183831156 0x20040678303189a)) (q (w 0x23f46998331065a 0x80410a889904d2 0x19944d285c50e0e 0x22aa046c3eb03e2) (w 0xc4210ac38307ca 0x23642ab421b87ca 0x238c0048c3f05de 0x77c0f5817f02f6))))) (q (q (q (q (w 0x11410d820707ca 0x3c37980430092 0x23ac04c82150e86 0x1db42e389c917ae) (w 0xcc407c80cf116a 0xc0c62682691a66 0x7c42e28707148e 0x23f444c880107d6)) (q (w 0xa8c02581ce8093 0x12402a8d9f0fa6 0x33c1818c4d18a6 0x26943938a470662) (w 0x181c0f888010e0e 0x226413485c50cca 0x1261f58d3311fa 0x7ae07c8a2d11ad))) (q (q (w 0x1c9c44c855d17e2 0xc0c37e42158c0e 0x20c198832d1b3e 0xa9c15582150532) (w 0x17140f888010e0e 0xfac69988fd1132 0x81c61440498092 0x22414c81da842b)) (q (w 0x43c2ae85c315de 0x6dc6f781a68437 0x5b40098b2a843f 0x1a9c19d853d008a) (w 0x8e626d8c0d0aba 0x8f62ba8ba51cc5 0x1b32065c0cb0bb5 0x15040e8424d8a7e)))) (q (q (q (w 0x4d46cf86ee849f 0x1de42cc8727095e 0x26d40d342578c0e 0x2bb45ac425d865e) (w 0x2a0c3cb8c6884bf 0x22f4188896484db 0xb0e14b8a9084df 0x181c3ee89230e4e)) (q (w 0xc4443588ab1106 0x2a42164c8bd03ca 0xb7c13982431c32 0x248c13787dd0e4e) (w 0x220c30386a70ffe 0x794188886b1156 0x39403541e5917a 0x21ac0f3888284df))) (q (q (w 0xb563f085fa85a7 0x15c20f2ccab03c9 0x77c03c8ad507e6 0x1e5c4bd42df83c2) (w 0x146c59f869685d7 0xc8e08c853485fb 0x9a42e1875b0661 0x1c01e43379132)) (q (w 0x36e0e280da807b 0xbc204ec09d1975 0x79c0c542f187be 0xcfe0e2898c8317) (w 0x314a1b2c0890e05 0x251455243759896 0x220c188890d1072 0xc460af83df117a)))))) (q (q (q (q (q (w 0x4fc124827f06b9 0x40449b853f060a 0x73435486391176 0x103425589070a5a) (w 0x117c25484a51576 0x16446b84d5064a 0x17143d688b50fd6 0x61c1ef8baf0622)) (q (w 0xa6c1f183e709de 0x129209fc29b10aa 0x117c02c813f145e 0xabc0fb413f89de) (w 0x22044548869106e 0x107c35e827f9176 0x20341f383e307be 0x1e42b984ef0d3a))) (q (q (w 0x2a42157c45f0db6 0xc4644f886118a2 0xa7e6468387053d 0x1c9c3bb8747039e) (w 0x2a7a1aecc690b86 0xabc64e827f0b2a 0x28bc34e86db00f2 0xf8c1ef8003101a)) (q (w 0x15cc27786a507ce 0x1b6a13fc45f0ade 0x1d441b42af88be 0x1e404988f31102) (w 0x117c13f86db08be 0x117c484407587ce 0x1d9213fc07500b2 0x57c454838d088e)))) (q (q (q (w 0x28c44ea8575175e 0x13cc16c84ab07be 0x129423f840b0a36 0x91413f845f00b2) (w 0xf9c1f18007030e 0x22ea03ac075027e 0x4fe4408837121a 0x33e447b836b1c41)) (q (w 0x1dd44c381d10a7e 0x34bc25588d70b5a 0xf7c45d84a51012 0x2a8c27486ec84ff) (w 0x1da407c8ae1084e 0x9fc02c809b1102 0x1c47c88bb074a 0x117c03a880d07be))) (q (q (w 0x76440688371152 0x2b820ecc0750152 0x117c003852310aa 0xdfc45d427f80ea) (w 0x27540e98815054a 0x6dc07c86bd0ade 0x181c3938881194e 0xf7c03c80590136)) (q (w 0x9fc46b8a53101a 0x1c2a0e9c45f03b2 0x7f40fc84e91006 0x12942558a2f09d2) (w 0x235c529880d07be 0x74c22f81d904fe 0x24dc44141d387c6 0x6341ef81d990ee))))) (q (q (q (q (w 0x243449b883884ff 0x9fe45d827f02be 0x57c0e989370591 0x17e41ef89d5031a) (w 0xb261ef818d175e 0x76206dc0db1229 0x24dc18841d993aa 0x7dc41c431187be)) (q (w 0xc4445e88ab10d6 0x24c04d890703b2 0x275406d81d300f2 0x59449140db87be) (w 0xb2406d82ae83a7 0x76661681fc81b7 0x10740fbc96f0941 0x117c0ec801d0d7a))) (q (q (w 0x1d422f800715c2 0x24c3a241d9830e 0x76406d41fd80f2 0x22fc0fb40db87c6) (w 0x15bc658801d1376 0x117c0038ae10ae6 0x26ea0ecc0db00ea 0x9fa0fbca23185a)) (q (w 0x28bc4a28ccd073a 0x2ebc5528909183a 0x117c0fb856909d2 0x36c1f3807507be) (w 0x7de0ec8059030e 0x297c4068baf027d 0xf9c1ef86d3073a 0x145c5a3818702be)))) (q (q (q (w 0x7dc06d85691336 0x1d60ec845f00ea 0x16403a89091375 0x1d606d845f03b2) (w 0x55a06dc5cf01c1 0x76628c895f154e 0x22ec4548d4b11ed 0x1ddc0fbc8f9112e)) (q (w 0x26c049868884ff 0x377405242c9855e 0x15d45a684a0814b 0xc46164845f0ade) (w 0x24c385802903f9 0x170c3a382c9055e 0xa9440a402980ea 0xa42e187471aee))) (q (q (w 0x2a4188841d0816 0x1e403a856f0aea 0x15cc274845f055e 0x315444b402988be) (w 0x29434e81fd881a 0xb24157809300f2 0x145426a802911ae 0x1d422f85730ade)) (q (w 0x24c0fe809e8127 0x235c16482af00f2 0xa40038ae100ea 0x117c2b9856f09aa) (w 0xa6157809b1102 0x2222049c71f08ed 0x20da04dc85b1436 0x1c9c04d809f982a))))))) (q (q (q (q (q (q (w 0x28bc2748a310c0e 0x242425286f50956 0x117c001880d104e 0x63402c818702be) (w 0x1c9c04f409b8052 0x38442a409f8c0e 0xa40af809e814b 0x7f66ee86a6813f)) (q (w 0xa40c885cf0149 0x1d444b40a580ea 0x36a454289fc855f 0xe7445d8d6919be) (w 0xe8c1d382970686 0x2bfc5f582e3127a 0x22a44348851045a 0xabc08280ff11d2))) (q (q (w 0x73c0078ddd11ae 0x1d1c3ad870d01f2 0x181c2e186a70e4e 0x61c0af809f014a) (w 0x1d401481910136 0xabe1728332813f 0xa2a0ffc1ff1151 0x22a443482a9074e)) (q (w 0x1c340ff81c91aee 0xb4c05285c30e8e 0x26c440809f112e 0x61c0af80750086) (w 0x26e014818d0322 0x2bec41281e710bd 0x43c0c3819102be 0x26c40488d7112e)))) (q (q (q (w 0x1d4014805908be 0x290c4ba84f2813f 0x2aec27789430a36 0x61c003882703ea) (w 0x16440489b90322 0x784001818d00ea 0x29604d802908be 0x634052809f1101)) (q (w 0x634440409f8052 0x43c35340a58052 0x27c0af81fc831b 0x26c40488d7014a) (w 0x1d4014805908be 0x14f429d877e8053 0x1e5438589250dba 0x1d645a87c50cca))) (q (q (w 0x1ee204dc4930a51 0x2c5c57784af061a 0x7cc1ec85c11312 0x29614d856c813f) (w 0x27720e4cbab01c1 0x2e6c41e41e7929a 0x10dc2368aaa83eb 0x93c2cc80450026)) (q (w 0x1f140f689730f86 0x40c2958727116a 0x199a081c6070f5e 0x1bf20f6c34d0ca2) (w 0xdfc57783b706b2 0x7f645a876d1732 0x7fe1c5804b0719 0x93e3ff83290d4d))))) (q (q (q (q (w 0xa2e1d68bcb0d25 0x1e7403d80850975 0x15e437784030de6 0x39dc66e42a98aee) (w 0xb4e20f89e88593 0x552188c1150429 0x12fa194c11501da 0x24c2d843938962)) (q (w 0x338c30340938af6 0x6841bf43bd8826 0x31242cc870b162e 0xf5459f868c8343) (w 0x125c235870a877f 0xf063038797095a 0xac455687f30c75 0x22dc0b9889e87e3))) (q (q (w 0x10e437986ee87ef 0x156424a84970026 0x95a1fec13502da 0x1c9c09a8d9f1c16) (w 0x3fc2db41358c0e 0x2fac09e833284af 0x179c491413d85c6 0x100e2e1870d071a)) (q (w 0x56a223c03d0011 0xdc1b98d4f007e 0x2e0a224c1e1098e 0x52c05e80c500e6) (w 0xffc0cb80f302a2 0x114e5f78008889b 0x2c9a235cd9b037d 0x112411044738892)))) (q (q (q (w 0x78423983ff06da 0x114c5e64477898e 0x31a229c009005e 0x6e45c7815112de) (w 0x114c01e8187037e 0xffc263847700e2 0x2ea0c3c1e108e6 0x61c08c80ed19b2)) (q (w 0x2ee0f084c708e6 0x1c463980e70a69 0x39e08c80ed0442 0x1cc6b98d091535) (w 0x2742058b3f128a 0x14d429b8c130a2a 0x25140634187832e 0x11aa0cbc1b3013a))) (q (q (w 0x14d40cb844d1a12 0x39c0c380f302a2 0x39c01f83ff06da 0x78426383ff06da) (w 0x112459380bb0892 0x48455b403f87ba 0x3c408c81568177 0x2401e815681cf)) (q (w 0xdb407880bb01ce 0x11240f084c70442 0x14d201fc03f0582 0x19d205dc31912be) (w 0x3e4198403f807e 0x111a073c22d03ce 0xfc34441878232 0x65e6b2803f87c2)))))) (q (q (q (q (q (w 0xbda013c02712b9 0x20d20d9c9c31c72 0x35a20f3c8b90406 0x23cc2f98303019e) (w 0x8b42ee832d0662 0x1f5c45d85bf11d2 0x170c2e287470eb6 0x2f45018b9b054a)) (q (w 0x10340d48343185e 0x8240ad80bb12be 0x1401f8b3d0a6e 0x65c01781df0016) (w 0x4a401383e7112e 0x3342013cafd03c2 0x9e01380bb807e 0x343a0cbc5cf0d89))) (q (q (w 0x9e01381a9807e 0x4944e242038012 0xc0e0d482030413 0x29045018a0700b5) (w 0x108c222849902b6 0x2d3c3608797081a 0x7545f08aed0c0e 0x1e402e84e91a26)) (q (w 0x29e40ef853505f6 0xa401f811d07ce 0x2cd4513405b83c2 0xb8c5fb892b0686) (w 0x11d426580be8633 0x388426a8d210c0a 0x289c1a183190d66 0x4f411688b917ee)))) (q (q (q (w 0x2fdc2e1834b0eb6 0xbec07c80650122 0xa40f08851050a 0x163c2c98132827b) (w 0x225c09e80a501c2 0xc0c02d8ed307ce 0x16e0d48027007e 0x6940fc811d0dbd)) (q (w 0x824013803f00b6 0x6a40cc81a903c2 0xfc216405b804e 0x1c343ad82de8267) (w 0x6664a284a4827b 0x18c135828314c9 0xbec0488065023a 0x2abc29a406382fa))) (q (q (w 0x2ea0d2ca15004e 0x4cc0d282fb023a 0xbec10a8008834b 0x10520fcc099004e) (w 0x7e450a894500d2 0x30c12a804080d3 0x5f407a4041817e 0x365423f804081eb)) (q (w 0x3d400d81410b36 0x47450a809100ca 0x2812020c02703c2 0x1cc4cc41f982f6) (w 0x95601382fb03c2 0x4f645d813d0b85 0x24064817b1152 0xfc05d82550036))))) (q (q (q (q (w 0xbec1f38897004e 0x16c0d280690082 0x7e476940bb8266 0x13da12ac1e10012) (w 0x3240bd8535027a 0x241f38897007e 0xd4209ec2fb004e 0x3b4c12a8215015a)) (q (w 0xfc0f0813d0012 0x1a402082fb004e 0x4f6099805b034a 0x80c0bd8b6b06a1) (w 0x4f400d859b0282 0x1a402082fb0176 0x694099805b03c2 0x1a60be8b0a8083))) (q (q (w 0x79c5518c870a71 0xfc01383250fde 0x19246e183288177 0x2ec1528907145e) (w 0x5ec0ef89e700f2 0x1a41f388970012 0xa1408e802703c2 0x5ec05040bb807e)) (q (w 0x9c004802703c2 0x28601f8285023a 0x2cfc0da80531679 0x1c34f85370846) (w 0x9c05d801b0142 0x14e01f8285023a 0x14dc20682eb0c0d 0x344c14783db0c46)))) (q (q (q (w 0x6ec0df831d00f2 0xa1408e81df00a2 0x5f402d8053007e 0x4cc0f080410142) (w 0x4f64a684988177 0x1e468986070f2e 0x17405d848b0956 0x7840be81df00a2)) (q (w 0x28401f8285023a 0x10402d813300a6 0xa94324890680bb 0x2bb421181e70fde) (w 0x1742058b4f12de 0x1e402881bb01e6 0x5f41f381df112e 0xa1408e81e10142))) (q (q (w 0x4cc0208053007e 0x764205405180b6 0x7845a78535083a 0x241a02ec11d004e) (w 0x1292050c2a50c8e 0x26740f380a10fb2 0x7e423e84890906 0xf9c44b805d0012)) (q (w 0x474029805100d2 0x7840998041050a 0x9e02d8027007e 0x10649e83ef17ed) (w 0x343a028c2410e59 0xe6a013c03f004e 0xf940d4403f85f2 0x8429b4027804e)))))))) (q (q (q (q (q (q (q (w 0x9c1fd82a5179a 0x14e0948095040e 0x88402988b50ed9 0x1d0c04386fc80a7) (w 0xe841c182ab11a2 0xb6c4b28aef074a 0x2ffc046405b85c2 0xe74152867d018a)) (q (w 0xc42e9896515de 0x16c343888500a6 0x2fac196801b05b2 0x77c0bf83e7004e) (w 0x8b404a82070252 0xc63ad85c28037 0x25342ee401b8036 0x17143eb822d0bde))) (q (q (w 0xfb4359876680a7 0xf8401380530806 0xd241a1815f0016 0x30fc00d88b50eda) (w 0x81c09481df07ce 0xf9c44b8009012a 0x23a200dc3e11176 0x22a4004801b15fa)) (q (w 0x12140dd401b87ca 0x1924576840b00e6 0x318c029cbff028e 0x170c3a38d77054a) (w 0xf9c29a84ed01ba 0x85403c817b040e 0x35f409e405b824a 0x17630387971166)))) (q (q (q (w 0x6f46b9825f167d 0x24dc150839d0446 0x170c3a3805d0562 0x8241f0802711e6) (w 0x26403c817b040e 0x3742768125042a 0x6ac0e0862e80bb 0xe7418b89791a9e)) (q (w 0x6e41108575167e 0xb2c162825f0376 0x14c0598c19015e 0x13dc27680dd00ba) (w 0x5ec10383e7004e 0x6c02d8125042a 0x6c092853507c2 0x1acc12c8a448037))) (q (q (w 0x190452240539a42 0x14c05e80bf0596 0x15d45fb8d4280b7 0x4745dd80f9004e) (w 0x6c17d83e107ce 0x3d202ec3e51456 0x1a61038b130a32 0x145402e829b0139)) (q (w 0x474003801d00d2 0x18a02ec01b05f6 0x6c5c7820717aa 0x118403140a187ca) (w 0x132426280a10ada 0xf94103805d08a2 0x474032817d0122 0x81c02d801b05f6))))) (q (q (q (q (w 0x24400183e107ce 0x6c17d811d00ca 0xb441448e9a80b7 0x27202ec0c31af2) (w 0x7403489570b2a 0x18e2031c2fb000e 0x185c19b88b50fd6 0x147c4ab86cf0152)) (q (w 0x110459f8b1301ea 0xa9461880630a66 0x24402e84ab01f2 0x1c0be8e9b07ce) (w 0x19410382fb023a 0x7c45fb888c80bb 0x2cfc07a88850efa 0x3b1c05e83db0076))) (q (q (w 0x3a6c1ce805d14ca 0x3e4001802705ee 0x1c048817d00ca 0xbec08e8bbb040e) (w 0xb44763403b87ce 0x94c534405d843a 0x2f46188289177e 0x17474d803b00a6)) (q (w 0x5f4032811d00b6 0xc003809105f6 0xf9c1f283e10036 0x245444b401b840e) (w 0x7fc1c782e302de 0x356c479403b84ca 0x170a029c2a50562 0x176158805b955a)))) (q (q (q (w 0x9c0f0895f09f5 0x23dc5108bfc80c7 0x1b42438e630e26 0x261c46488e1112e) (w 0x343c46b83e70c0e 0x2c042074069804e 0x1eec034853d0b76 0xf9c44b88c90c0e)) (q (w 0x235c45d83e51152 0x1a64708d0f004e 0x2c94036c42b093d 0xc55e85cf00d2) (w 0xf940d980950016 0x5fc031815f07ce 0x21a40f080271b8a 0x22ec697802f03f6))) (q (q (w 0x18e6688d0f0236 0x1b6001806d1b21 0x24f43ad83ef17d5 0x276474822d0b86) (w 0x2324020810902ed 0x18c26d809d00da 0x37140af817f11c2 0x22a41f38897012a)) (q (w 0x34bc0fd886907ca 0x9c46b8cd11176 0x5da031cd0f03c2 0x235c26d804102ea) (w 0xc9c1c54041804e 0x21c37e8db304c6 0xd241a283ef15aa 0xfd2036c74707e6)))))) (q (q (q (q (q (w 0xe14112822b1c9a 0x5d403685ab0662 0x22d43b685c70ec6 0x1a2043c5c30eb6) (w 0x16ac19882d90456 0x1d8c0bb806d09aa 0x1042e1875b0b8e 0xf9445488e11192)) (q (w 0x235c68783e7112e 0xcba020c8bb004e 0x35b41708bd307de 0x170c3ad80870082) (w 0x22a41f388971192 0xbec07c804307ca 0x22ec69781fb10d2 0x238401388d71a1e))) (q (q (w 0xbdc1898c728083 0x251405f4069980a 0x4ba036c0f30292 0xe742ba866b0d96) (w 0x2fdc09b8a20810f 0x21c27984db05c6 0x270403685ed18e6 0x2384020801d0b8e)) (q (w 0x3e404888a9112e 0x5f4032806905f6 0xf9c1f280630012 0x343c0f0802711ae) (w 0x22ec69781fb10d2 0xb44618404199a2 0xe405f80bd17fe 0x23da034c595171e)))) (q (q (q (w 0x102c05f853f1a62 0x11740a4814b0a56 0x15b42b785ed09aa 0x38dc17d80f90122) (w 0x181c3d7817d00ca 0x21a403180090082 0x334445d8d2f03f6 0x9c68781e111ae)) (q (w 0x34c456f88f680db 0x31cc05f814b0956 0x15d45c780690072 0xbec0208e3700da) (w 0x240be80650122 0x7ec43483e500c6 0x235c66888bb1a5e 0xe668781e1004e))) (q (q (w 0x3b463980ad0651 0xc5c12d404182f6 0x2b405881530c92 0x2d43234063851a) (w 0x18c0fc8155152e 0xa9415888f30082 0xc4403c85c315aa 0xe4064811501da)) (q (w 0xf9c1f288971152 0x334469781fb10d2 0xe60f088bb1a1e 0x4e2020c0ed02b9) (w 0x1040ad80231886 0xdc01383df017a 0xf2c1108373058e 0x8e0f08039079e))))) (q (q (q (q (w 0xdc01181b102b9 0xf2c1e7822106e6 0x2322011c03903c2 0x2e46824037894e) (w 0x1c4110836d07fe 0xe40118cdf03c2 0x55c4cb81388083 0x31cc74e83df0256)) (q (w 0x78474e822101e2 0xe40118cdf004e 0x273c63240638082 0x34dc27940658186) (w 0x22044548975021e 0xd0c44b817d030a 0xbc4c28bcc80d3 0x199c33580690012))) (q (q (w 0x1f3c3e4875b123a 0x2ee403284ab090e 0x78463981c30aea 0x14fc1a1804107be) (w 0x9c46b837711ee 0x18c1b682210582 0x19601c802319be 0x1642068a5d0011)) (q (w 0x15d43cb81bf0932 0x5a440b860711d2 0x2ffc46488f31276 0x31c03c84ab128a) (w 0x1940798151179a 0x23dc110853f0582 0x18c1a1837706da 0x337c01388d703c2)))) (q (q (q (w 0x16602080390046 0x1d4c2798c1305f9 0x225c1a1837706da 0x57c5dc857507be) (w 0x2384087815718e6 0x60c07280df1102 0x36463988a902f6 0x10402c80ed1846)) (q (w 0x9c46b81e10046 0x131c01c83df112e 0x8e01c82c90072 0xe401183e10ce9) (w 0xe603382208047 0x361c30d8d8b0d09 0x15243df86350d72 0x23a401188f703de))) (q (q (w 0x12fa020c50b11e6 0x23c04988e10536 0x12c41ee88a90046 0x2a471088c911e6) (w 0x1b6447c83e11102 0x7246c4405986ee 0x18e51c8a6b01c2 0x15442828c070e1d)) (q (w 0x1b8c21d846f0f76 0x8c3e68c5d0c0e 0x8f41f088810276 0x1642e7806311c2) (w 0x148c1ef86d911f2 0x1abc3358ba70d32 0x2e1c1e2405986ee 0xf443440638d4e))))))) (q (q (q (q (q (q (w 0x3e408c85a90012 0x135429a803d9572 0xf7445482e31256 0x19ac02c86070e4e) (w 0x225c01183770d5e 0x1661f0888107be 0x19629a8ab9030d 0x1b4c166859512a9)) (q (w 0x19ac1e983ff1872 0x1354512892b11f2 0x170c4a5820d00ca 0x22a417185c70fea) (w 0x1bf2034c3df112e 0x11c1d58d9f1b52 0x59457f893d074e 0x1b61718e811522))) (q (q (w 0x23cc6d480e71b61 0x19c413883d71016 0x24ac32c822111f2 0xd0c1b9836d144a) (w 0x21a4032806909aa 0x8c45482e300da 0xf8444083df112e 0x170c386875b1296)) (q (w 0x171c3fa805911ee 0x1a61ee85c50fae 0x21a407081890149 0x16644c785751cc6) (w 0x1132036c8f90046 0x21a403c857507a6 0x13dc0c58aeb180e 0x238410882cd09aa)))) (q (q (q (w 0x22a40708955084a 0xf8444083df0046 0x1c9c3dd83dd00d2 0x18a043c5cf0c0e) (w 0x3844708e6302e6 0x8c04383dd1152 0x1a41f0888107be 0x48452b40878b9e)) (q (w 0x12c402085a68123 0x1cc439985cd0032 0x1b45c085490a8a 0x148c44b802311f2) (w 0x7bc47985cf11ee 0x22d440287eb0f8a 0x6647485c50fae 0x254c03185b90081))) (q (q (w 0x643f588050d6e 0x3844708173116a 0x21c47983dd1152 0x225c01185cf11d2) (w 0x23dc1f0888107be 0x4d200cc06900b2 0x22d43e289ad0cbe 0x19408c81928083)) (q (w 0xa6c53c80a51286 0x169c2ba804111c2 0x8c2a480a91192 0xf8444083df112e) (w 0x64034805911ee 0x19645a87c51152 0x19437280a91191 0x882032c0190046))))) (q (q (q (q (w 0xf7c44b80670e56 0x1a9c2f08bc6810f 0x29430a815f17f2 0x21c0368e630536) (w 0x166425585751b42 0x22041ef80230ef2 0x1b600c806907c2 0x238414d803d14f1)) (q (w 0x152405488c90082 0x1c9c03288f300da 0xf7c44b80230c0e 0x16447b83e11102) (w 0xf74454801900d2 0xf744d688a88033 0x6446b810f0046 0xf8444083df112e))) (q (q (w 0x8c353403d91c2 0x220400c88d7021e 0x1661ef889707c2 0x12242a386c90c51) (w 0x1b5436980f30522 0xf4c71d81bd037e 0x57c0b28869041a 0x22a41f0888100b2)) (q (w 0x2ca41d5805080cb 0x1f1451b83a70666 0x1c8c38f87630e0e 0x5947408b6f0e42) (w 0x1942ba859510d2 0x43c09d83eb0046 0xf84440801911ae 0x225c45482e3007a)))) (q (q (q (w 0xea4028406587be 0x28dc14583331652 0x1d8c4e087070f8a 0x29dc39087230e3e) (w 0x146171810f0f86 0x1d7c1d680770f01 0x1a8a034c35f0e5a 0x1a603483050612)) (q (w 0x84c120853b0a7a 0x1f1469b83331652 0x1c8c38f89c10e0e 0x1fe2036c2e30e42) (w 0x1de26c86730a76 0x235c011853d0b31 0x22d440840878032 0x90401883328127))) (q (q (w 0x4ec049808700d2 0x19447c807707d6 0x235c08788a905c6 0x225c1f088810032) (w 0x44380403187be 0xeb43ad82190666 0xd3c1a38be90f9e 0x2fc404980311652)) (q (w 0x1440b5816f00da 0x19447c83eb0276 0x235c08788a905c6 0x225c1f088810032) (w 0xb8c2d5802307be 0xf7c44b810f1152 0x6446b83e11102 0x13040448c468023)))))) (q (q (q (q (q (w 0xf84440801911ae 0x74421b8b1c8063 0x43c4d78ca500a3 0x1ebc53b85b5008a) (w 0xb8c5718759130e 0x8c2da8a770062 0xf7c44b88a905c6 0x6446b83e11102)) (q (w 0x19447c80110b0a 0x8c01887c280d3 0xf8444083df112e 0x3144018c01911ae) (w 0x23e400885851152 0x12ac01b406d80ca 0x14a40e8840d0926 0x1c8c38f87ad0f8a))) (q (q (w 0x14a201bc0790046 0x1ebc4c38ca500a2 0xdc3e1816f0c0e 0x235c087802300da) (w 0x22a41f088810032 0x442c283df112e 0x74201bc06511f2 0x361c2608529086e)) (q (w 0x8ac44b40518b0a 0xea4382406d87be 0x1b46238a37075a 0x1f14199824100a2) (w 0x1c7c3b187070f5a 0xdc5f887210e46 0x19447c801100d2 0x43c01188a905c6)))) (q (q (q (w 0xf7c44b801911ae 0x461ee83e11102 0x10d46c38c470d4d 0xac004840b0016) (w 0x15b42b788c908be 0x6f407980ed0b6e 0x6446b810f0046 0xf8444083df112e)) (q (w 0x21a41ee88a9041a 0xde01e85750b12 0x24205803502b5 0x13bc00e845f0056) (w 0x272c2b6856f1192 0x235c08780230b6e 0xdcc2c488690aea 0xdc1e783cb0442))) (q (q (w 0xf8444083df112e 0x1624434820d0032 0x1a9a00ec03d0022 0x43c011801d02be) (w 0xf7c44b801911ae 0x2cca00ec3e11102 0x8c02c802b82be 0x22041ef8897021e)) (q (w 0x23dc29f803d07c2 0x23e400883d30cfa 0x6446b8575003a 0x21a40b28058803b) (w 0x22041ee88a9003a 0x11bc018401d87c2 0x157438586e30e4e 0x43c01188a90c0e))))) (q (q (q (q (w 0xf8444083df112e 0x1abc33588f9003a 0x235c29f88f706ee 0x1f0a018c3dd0032) (w 0x84c3e7894b0056 0x6446b810f0046 0xf8444083df112e 0xc200ec01d007a)) (q (w 0x14fc47b83770db2 0x74008801911ae 0x1de45e089888023 0x7608187d08033) (w 0xf744548b0719b9 0x225c00888510046 0xcca018c3df11c2 0x38444082e301fe))) (q (q (w 0x1d6c1ee83e11152 0x23a411680310b86 0xf7c44b80a90b9e 0x3372018c01110a2) (w 0x235c4288897003a 0x440188cf907be 0x1c9c1b08cdc803b 0xf7c44b80230c0e)) (q (w 0x74464801110a2 0x19b436988f88023 0x172a00ec5750cd6 0xeec06b8beb0baa) (w 0x1e0c3ea85830af2 0xc610c87050f1e 0xb741978b870cad 0x1a141238e2f0062)))) (q (q (q (w 0x1fd445a8805003a 0x15242e1875b0b8e 0x235c00888bb0a8a 0x7613c839d0a7e) (w 0x17bc319864911e5 0xc625582a50d0a 0x1b4c31187e305ad 0x3e42ed86d111d2)) (q (w 0x326c4b583310c9e 0x17143eb85c30eb6 0x14fc46b80111176 0x19b447c869b0cd6) (w 0x8b405488e8806b 0x8fc2d184ad1192 0x19c40ee88f3006a 0x7438580310d36))) (q (q (w 0x1d9c46b8965073a 0x4429f85451176 0x22d4402876d064a 0x5b4353401d8d32) (w 0x2e9466489cc8063 0xde2ab8598806b 0x26a01ec6870441 0x1de4303855d0f5e)) (q (w 0x1eb40f6852a80b3 0x2dc2032c91d0e0e 0x75a034cc49100e 0x10dc009804508da) (w 0x1a9c2ae85990f5e 0x1b63bc86070c32 0x1fc203bc4ef16c1 0x10dc15640879866))))))))) (q (q (q (q (q (q (q (q (w 0x16643bc87af0a42 0xa9454e40938c0e 0x21245cd40958956 0x73c02683bc8137) (w 0x12bc6aa86bb010a 0x252c3d687950dba 0x19942cc8779021a 0x104c56c85c30b8a)) (q (w 0x2dec3c881ce813b 0x181c3dd87271236 0x246c57984c08143 0x22ea049c0930472) (w 0x17bc34140ad80ba 0x24c6088aea815f 0x181c3dd888b1b4e 0x2c408782388163))) (q (q (w 0x14fc4a940b191ae 0x22544a9889a8167 0x2e64b6886e816b 0x3aa05dc27f0b85) (w 0x13e417981170306 0x169c59488ce817b 0x31e5cc8c4c817f 0x19bc1cf80810461)) (q (w 0x1e1462687370bf6 0x1c0c37986f70fc2 0x30d200ac2ab002a 0x1e2c3808457002e) (w 0x5415183890caa 0x16940208896802b 0x106303898711ee 0x1d32040c3bf0441)))) (q (q (q (w 0x23840e28d0f19e6 0xedc2a786f881af 0x2594577859f0d0a 0x22d4402884516e6) (w 0x1d3206cc8af0cda 0xe9451b40dd82e6 0x37e460889b120a 0x55c01780e30271)) (q (w 0x35c464402f82ba 0x1cc05b819c81c7 0x3aa451f874914c2 0x2de2628427156a) (w 0x2dc46b8e0d00d1 0x2f0c42f882d177e 0x71444f88af09c2 0x1a664d80e31552))) (q (q (w 0x20c516809311ad 0x174c4d68aeb01f2 0x1a405bc1730127 0x2c2034c0e301ae) (w 0x1a446485d30152 0x21c459406981ae 0x235a043c0d7038a 0x2dc45440b18152)) (q (w 0x1a6034808701ae 0x50c47d83a11791 0x23e2043c6f30e02 0x22a405bc8bb1262) (w 0x3963e9874e81af 0xb4a073c6030469 0x3ae2cb8b3f145e 0x3b646b8575121d))))) (q (q (q (q (w 0xb3c3238a351681 0x39e0738ac50c46 0xe8c5c5829706fd 0x3c64548aeb10d2) (w 0x2d1407ac39d027d 0x88462b82cf0816 0x107c07883bf1802 0x2a40b980ed01ce)) (q (w 0x1a407181c51152 0x3b407a86d281cf 0x39c2628a2f0cc6 0x71445480a902e6) (w 0x1a645d806901c6 0x1a4071c1c507d1 0x3462034c8e101ae 0x33ec03440d7838a))) (q (q (w 0x39e22a844a80d3 0x23ca076c4b1023d 0x72c02e40f180d2 0x156a07ac74d0b6e) (w 0x24a081c2bd0972 0x2c2049c173091a 0x37445740b18a7e 0x1e5c1fe40dd919e)) (q (w 0x181c372870b1296 0x426258874d0b86 0x8643c580e70fa5 0x20c1aa83590742) (w 0x2bac48d8101126e 0x37408488a11866 0x47c47240dd838a 0x1a407880dd075e)))) (q (q (q (w 0x235c0838a1c81bb 0xd641d080f9145a 0x22404189ad06aa 0x40449b82b106ba) (w 0x1a447988a911ee 0x33ec45d88e101ba 0x20c4597895a80d3 0x2284416874d00fe)) (q (w 0x5203fc6070f2e 0x181c3cb816f02d6 0xaac2e187470aba 0x16941e0874d054e) (w 0x12b42c28430802b 0x27542c487ca81bb 0x2342073c8b110be 0x5645a87c5002a))) (q (q (w 0x1f2c35085850c3d 0x541d2866d1732 0x1ddc14f82ab054e 0x22d440885c30e8e) (w 0x365c0638b20802b 0x54047808911a2 0x383200ac5c30eee 0x1fd400a40c79426)) (q (w 0x2e4a00ac74d0572 0x1e1435380d10cde 0x1bf43828d970de6 0x22404183a10fea) (w 0xd541ac84b5096e 0x47c02e89370572 0x365c24840d18202 0x43415582a7013e)))))) (q (q (q (q (q (w 0x23c02c874d06ba 0x374260409f8a7e 0x1a9c04587c5188e 0x1662ae8059116a) (w 0x27e29f86e5013d 0x1e846c084370cf5 0x1ebc2c08c4d18a6 0x31245908b7f06aa)) (q (w 0x14fc1d283d9162e 0x196087806481e3 0xd741bf808f1aa5 0x180431f8649054a) (w 0x42664d89bb0fc6 0x1f2c468808f1925 0x714303872711ee 0x22a408489d5022b))) (q (q (w 0x204a084c57500d2 0x228445788ab0962 0x1d342d38caa8237 0x354c0d0411d838a) (w 0x1f1408e88631952 0x42408d81c5116a 0x1f2c44e41098aea 0x37540b28a3701be)) (q (w 0x37e2e189650e1a 0x22d43e28b2911ed 0x46e64d87e311ae 0x4762118b57125d) (w 0x235c59480bf11f9 0x2ec45a87c5023a 0x4242ca8b8f0236 0x714687857500d2)))) (q (q (q (w 0x58c240840a817f 0x30d415280171b9a 0x23c22783c1155a 0x1fc2d2856f067e) (w 0x2b743cb898702be 0x170c0738c490e9a 0x1a445088af10be 0xa9c58c407f817e)) (q (w 0xdfc11b80090556 0x3e4083810d0682 0xbfc18d88ad073a 0x235c43686d3067e) (w 0x1a427484f10a2e 0x42432989908213 0x326c0348add151e 0x174c00a8e908213))) (q (q (w 0x4244ea811511ee 0x2fc034855300fe 0x1f8c4c8407f8c5a 0x30040408109880e) (w 0x22040cc9b15ba 0x20b41ce8b9f0cee 0x166441887cb018e 0x456457874d02be)) (q (w 0x135402181791449 0x31c36b8b9f0012 0x360438b87df11a6 0x174c09181151b0e) (w 0x1d34336819f0aa6 0x17143fb88b5100a 0x2bc2174043915e 0x169406c80431c1a))))) (q (q (q (q (w 0x1ddc4c388051732 0x170c624866d116a 0x174c45088af1162 0x326c55480810c5a) (w 0x23242e980148087 0x204316855311ee 0x2fc64d8aa900fe 0x13045c6401580d2)) (q (w 0x1fc00a80428103 0x42200ac069017e 0x326c0348015080a 0xb8c07b4015817e) (w 0x10e457889b10de 0x1fe56e8a09151d 0x39c06f85871889 0x10c45a876d13aa))) (q (q (w 0x1fa057c5c30e1a 0x2a4203fcc9b0fc6 0x1ad426e8dd50926 0xf6429f86eb039a) (w 0x2a3c26a807f11ae 0x1a402180af15ba 0x181c3d78727017e 0x10e00a85c30e1a)) (q (w 0x2fc034807f03ed 0x1fe00a88b50eda 0x38f4266820b005d 0xd0c13d8221054a) (w 0x1b4c1ce896506fe 0x101c28c8517077e 0x2b746008a8f1322 0x1db4021807f03ee)))) (q (q (q (w 0x1a40e28015116a 0x3b44554015817e 0x39541ae402f9142 0x3444654043811e) (w 0x5447b802f0086 0x2e3200ac1c51a1e 0x3742d287850a8a 0x5600a88ba805f)) (q (w 0xdfc55683b51b81 0x1fe086855c8087 0x1f4c6b487390461 0x7a400440af8112) (w 0xdfa05fcacd0052 0x1bca057c35d015e 0x313401d87d300fe 0x32405783ed18a6))) (q (q (w 0x1c343a385d30012 0x326c56683250b86 0xa4375835506b2 0x10f43f2403b8aea) (w 0x2c842c086830d42 0x201447c83a50cda 0xec23688b51022 0x18b429f83d91652)) (q (w 0x23dc45488b50f8a 0x326c00a80bf11ae 0x19444b403b80d2 0x171405488d70a7e) (w 0xee00a88f70076 0x1dfc20684d90399 0x274c25584b7094e 0x1f141ec8b290a7e))))))) (q (q (q (q (q (q (w 0x1e430387af116a 0x22a440d835d0746 0x23cc158893711ee 0x94446b80690aa6) (w 0x343c64d80150076 0x2a5200ac8bb038a 0x2d9c4dd808f1d72 0x2c24551403b8536)) (q (w 0xad2032c0290536 0x1db40b283a3049e 0x29e446b407f916a 0x8bc4e58948817f) (w 0x20fa063c29b09c6 0x5941ad8a790246 0xec4ea874d12ca 0x22a447b801500d2))) (q (q (w 0x5403480c71192 0x23242e9809e8077 0x23dc454803b11ae 0x23c72d84be8077) (w 0x34614d88c9018f 0x34446b809f1191 0x23dc00a80690ba6 0x714687803b1152)) (q (w 0x108c53689e88077 0x36607c8a78813f 0x14a01dc03b01c5 0x45c05783410bc6) (w 0x240648ad705e6 0x21445e188371b22 0x1d1c19280290ba6 0xac35340538b86)))) (q (q (q (w 0xd641aa80528057 0x14e2a186eb0686 0x15d402980f111f1 0x154c1ec85990956) (w 0x19446b88a90a7e 0x5447b803b00d2 0xd641aa80ae80a7 0x1d1c47989930562)) (q (w 0x2f400440658b86 0x14c7438baf003e 0xec0148015038a 0xaa00ac0e300d2) (w 0xae087801f8a7e 0x5445d403b91ae 0x73c70f829e802b 0xce019822080a7))) (q (q (w 0x2fa034c81b11f1 0x2382057c0f9021e 0x1c9c5f940bd9b5e 0x74a05fc8a90c0e) (w 0x35243a640df8746 0x68a071c8a91192 0x57c2b784630006 0x38c2ca88c90e9a)) (q (w 0x225c00a80bf15ba 0xc9402088e081c7 0x532020c8a91192 0x86438287830b06) (w 0x1fc43440e78762 0xe74510896481db 0x135432b866b0da6 0x3c62e287f7151e))))) (q (q (q (q (w 0xb8c078859501d9 0x38c0208add1152 0x10a41ec88d68083 0x119425284a90956) (w 0x38e0018a3b08d2 0x25c2d88d6b06b9 0x31a439380e300f2 0x10400a88f7038e)) (q (w 0x62071c8971152 0x3b61528019803a 0x38c47b834d1002 0x82c079803281c7) (w 0x214426a8245077e 0x14fc3db8625039a 0x235c4dd8613081a 0x25c65984a70ff6))) (q (q (w 0x2f0c41b84c50336 0x71444b81c7000a 0xce30387af116a 0xda04bc87b038d) (w 0x54019834d003a 0xce02080e311ee 0x169c2d285450f7d 0x264a020c4b10dca)) (q (w 0x23cc44b834d003a 0xb9c1c8401d91ee 0x1f9c6cb86f30c42 0x23a466787050dfa) (w 0xd744e983590106 0xac4080839f0742 0x22a447b88f3126e 0x1fac3b685a10016)))) (q (q (q (w 0xcc00e8015116a 0xce13e86a0803b 0xca071c01d11f1 0x20442c2835506b2) (w 0x22d45908b7f12ca 0x23dc336862d074a 0x23ca019c8a901c6 0x19b45cc86a1066a)) (q (w 0x2c845d4824311ee 0x1db440888f9074a 0x744548033116a 0x1c9c16180de803b) (w 0x7445d40338c0e 0x22842068c6a803b 0x113c46b85b3039a 0x15b42b780a509aa))) (q (q (w 0x2f0c2ba84ab105a 0x71c5d082130ef2 0x1e5c45a87c5114e 0x383206fc6070f5e) (w 0x137401b85cf01c2 0x54457801d01be 0x28bc25340df9162 0x72c26a8cc481c7)) (q (w 0x15d4029856d014a 0x2e8401b821306aa 0x1db40af81c70016 0x1ebc39388b50f8a) (w 0x3c62e187470c0e 0xe1405281cb11a9 0xd342c385950ba2 0x57c0e2889513da)))))) (q (q (q (q (q (w 0x12ea079c8b50eda 0x7341d084110286 0x13543cd86fd1aaa 0xd541ac856d1b2e) (w 0xdc2ba846d021a 0x14fc1ec8b291666 0x3c407980db11ae 0x22d43e2876d02be)) (q (w 0x5431686070f5e 0x163c0cb40f1803a 0x3de14d80a501e7 0x7342088bc30975) (w 0x2bd426a879f1aaa 0x15d423681cb0ada 0x134c1ec8b291666 0x1f140af80f711ae))) (q (q (w 0x181c3d78727116a 0x3c443888f10c5a 0x37c47b816f02ca 0x5400e8cf702be) (w 0x169c4d1886281e3 0x3494637857510d6 0x22d43e2829b014a 0x17041aa805281ef)) (q (w 0x73421b877f0a22 0x72c086856d09aa 0x2ca4599857508da 0x3dc46b853f07b2) (w 0x1f143b681650aa6 0x181c3d78727116a 0x37c47b85c30e8e 0x3c400e8cf702be)))) (q (q (q (w 0x4b402b813081ef 0x4642d080090416 0xa6c0528a790d4a 0x134c7478ba1107a) (w 0x23fc47889530206 0xef40e5805e80af 0x3dc02b88708213 0x59447b88b501e2)) (q (w 0x7400a8cf701be 0x17d4377405782be 0x1ff4272852511da 0x437985070f46) (w 0x113c22582ef0a5e 0x20c41684c5094a 0x20140e28c1518ce 0x3c03c87bb116a))) (q (q (w 0x1a9c3038727039e 0x1044574001914e 0x1fac3e288a1114e 0x229400088ab116a) (w 0x1064578097115e 0x104059c0b311ad 0x229400088ab114e 0xc346774041915e)) (q (w 0x1b9c4bb82bb056e 0x222c26e880106fa 0x201400088ab0082 0x22bc02b801d116a) (w 0x64528015114e 0x28bc012841d0ff5 0x2322012c5cf10f2 0x327470140418e9a))))) (q (q (q (q (w 0x183425284650006 0x2a2441b84c5082e 0x73c60a80790b9e 0x10401286070e4e) (w 0x102c5768d348007 0xa941ce86e90a6e 0x22d43b688010b0e 0x173c43c889701e3)) (q (w 0x51207bc6a701f2 0x2144de891b0b4a 0x1f0c6b8888f0826 0x71407b88d71c4a) (w 0x3c3d788b50f8a 0x1a9c3038727039e 0x3de00a801d0006 0xaa203dc07b010d))) (q (q (w 0x2ca41268ac3086a 0x1314252860d08ca 0x1f0c083807b1056 0x3dc01288d71c4a) (w 0x1c9c0e78079001e 0x181c353876d0f8a 0x543168003116a 0x15c0204003803a)) (q (w 0x1ee40c88d68083 0x14fc032895311e5 0xc9404b88d7020e 0x23dc00180410d4e) (w 0x15c00a801d0002 0xe7c1d08b5e80cb 0x33c2043c9370202 0x11ec23e84790416)))) (q (q (q (w 0x664433884f073a 0x1fc07f8587128a 0x1db40e28895106a 0x15243bd407f916a) (w 0x1fc56389530a8a 0x14dc205840d08ce 0x1e42e287d71806 0x23cc45a810301f2)) (q (w 0xc00e85cf10f2 0x1a9c020800111ee 0x1943038727039e 0x2262020c057002a) (w 0x235c3e1853f016a 0x23dc001801d0082 0x181c39380570002 0x647c801500ca))) (q (q (w 0x243318c250ff5 0x159c56b8003879a 0xa426284a50b9e 0x71460a8c67105a) (w 0x319a020c1cf00f2 0xb40044065838a 0x2cc014829b04de 0x73c02088ab00ca)) (q (w 0x229c06f86070e4e 0x15c00a88af1162 0x162a016c01d0002 0x12ec62980430802) (w 0xdc236835506b2 0x71c5d083d91652 0x1f4c381879f0f82 0x20c53c88d7020e)))))))) (q (q (q (q (w 0x233c0e78c15001e 0x1d343e2872701f2 0x22d430385c30d4e 0x22020c62d0aa6) (w 0xc27787fb0842 0x1e441b84c5094e 0x181c39381cf182a 0x10401485cf15ae)) (q (w 0x10e06c86a68083 0x41c47b808711e5 0x1c9c0e7804311ae 0x23e402086070d4e) (w 0x15c00e8015005a 0x36c03d402d8002 0xb402b86070e4e 0x600a801d0002))) (q (q (w 0xd540e3800b1bb5 0x5ac4728b2112ca 0x2e1d2817302de 0xc0417480e5039d) (w 0x1a9c3ff8727019e 0xe94005860712ca 0xc9400080151152 0x15ec031400b803a)) (q (w 0x1adc00580ba805b 0xee45d6400b8002 0x15bc37987150aea 0x113c02680cd021a) (w 0x1db42a9810900be 0x1060af88b51022 0x1f4c3798c5303f9 0x22d43b68b990106)))) (q (q (w 0x136079886e8087 0x134428835b12c9 0xa6c53c80a50246 0x4c021404d82be) (w 0x14a009c55d0676 0x135400981cb021a 0x57c2e786c30d8a 0x22d43b688d702d6)) (q (w 0x170c3a386070e4e 0x1344b288f706aa 0x541d286b702ca 0x4454800b003a) (w 0x27 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74960485203569018073776159),(1,2821381867769768285201828621824797949308256370),(5,74961444461316533595144223),(6,136903090692231),(8,193),(9,614076294787903108438389153819),(10,1117019714067316767),(12,72844274430694134127190048),(13,118208171581585),(14,9150449853950691901471),(15,8080218887670598983702),(17,33),(18,626472622171585117411285262450),(19,1761313),(20,14698537099),(21,8080218887672142495775),(22,7932662951678455308314),(23,15054128499943426088992),(24,409845160357314579),(25,2398342468900439187485),(26,1139547610426335346),(27,9334597485234819104800),(28,1139543208956854327),(29,8080637741129185624095),(30,9335043387784330190962),(31,465521978768795551508016021619),(32,298108124922625970065864949709856122855451),(33,309521582225609273071271796742),(36,614090802672497257325397278751),(40,1010265470147132339188943552534),(41,53175245827218287413376574920107081734),(42,74962256118053584033284126),(44,37782141952242795474575382),(45,292760366205886478),(46,508942494168506382),(47,282281462117727569246406565910),(48,118211393142935),(49,7932514332890752081946),(51,139104395567159),(52,1134969232866893856),(53,1035948325248319602),(54,396364598112149526),(55,72845898136035275971076235),(58,20604859566956272947296476459203551260),(59,1121520566727778418),(64,123323420671517854823710752),(70,74962256289203565623779360),(72,968389382498361479),(73,69823103552755339480006687),(74,1121528813869211697),(77,9187564043222757023858),(78,34760417739564374206709791),(79,72846304013949990973390962),(80,2332702435804106450789881029476358),(81,2398324453952643661847),(82,990912328974418034),(84,15503909071),(85,9187564045973415370897),(86,864753253009842190),(87,986350994248163351),(88,127007485534297),(91,9298023754309807898655),(92,5801383212056397883288890477117471),(94,1558365328307273787),(95,981897980946939935),(99,8855423559153001693215),(101,57181517660198),(104,72543629819169212498968607),(106,2250764014361141116938),(107,927847081589350431),(108,120410952581143),(109,8486488680434771607666),(110,1585335793613381664),(112,8338914727845095194738),(113,1085484072321990798),(115,58487735732559294418277742332101263389),(116,990912326558498963),(117,76473450461721847154524317),(118,72842245261791992652111904),(119,66497856869814173953056908),(120,42041723959790742095042327959065518112),(122,508950192964501535),(128,62126769504288),(137,25993897478173524536410118),(167,224854490382385),(172,9335174030109292626078),(198,391843406298734618),(202,1139547609620979900),(204,954876934013198478),(205,1085485721588998279),(211,1288047087694594070),(214,9187564043225575850098),(215,8486213926214093299735),(219,1288047087694561294),(228,8338914727844826472562),(231,1288047087694594062),(234,1139531115805270173),(237,71946777681972486200700469567958466566),(241,8523328116583991533599),(242,594269254159224484082668666898),(245,127007485247511),(247,136355549855849),(248,74962256118053577792389152),(250,76171514199754415402876944),(251,96723363845181756778397728),(255,1414163272303001611),(256,614090802635648843658031538208),(258,355820107911659551),(263,614090802635648843660380348448),(267,111234457600773039487164461),(268,222104838832168),(269,282276625491981290012196208671),(271,14943150779228091572246),(275,3800263490556664102922),(276,11437526317883373985814),(279,8523391177982414659698),(281,1040455773166624950),(293,9298280541963484414134),(299,355814609279770649),(302,16926990841650492131721238),(308,1080990366620844071),(310,864735114222419999),(320,1020100375767538236669171064861),(329,62266764097633004798017568),(333,120410953375858),(343,11437499269896189689875),(345,106394770266964405961097232),(346,11806208973589243486237),(348,3408064),(351,33852284366665173325643792),(362,15053047625036465766440),(374,136905372598441),(375,1558296054712582170),(376,76473745587108477003858034),(377,100617327632498),(378,102816350888050),(381,716158662482206859),(387,563016479981961241),(389,846816880043695580120248672326),(394,9187577554025263587538),(399,136904768463029),(400,503638508511097501599067267999990800597032),(401,118211594100883),(411,8855473083357954768918),(412,136905372786914),(413,47834259308566),(414,53170438334111096570304130470648160262),(427,35736879628313),(430,58030837683970551069270030),(433,9187564043223428407410),(434,1841989291232845834),(435,1139531115805499549),(439,136905640812658),(442,1000370411501929859599521161248),(444,1121530463137374361),(447,35738154827808),(457,66196436765362096076742670),(459,9335156003616356540603),(478,463918595677175822),(480,43435876941838),(488,139104931954745),(504,34155991687204312237465614),(507,8043645209524696244251),(508,86743822051025619362488346),(509,1441187618644951072),(530,8338896710697806643314),(536,193520221159456),(545,9187559539076192723097),(568,9187564043225106022514),(589,777520040665260331767880409137),(607,66196436616743308373516302),(608,224306345467980),(616,9335043406478376927403),(622,9150449853955188408377),(633,134154512908402),(635,118211661160562),(636,120410684416114),(644,7504798598752878630140239046606888),(659,100949475293838794884833294),(677,842271545871089778),(680,36271058496239748084465688),(682,1017933926738837618),(686,17594266599438),(703,16926990841650492131688462),(707,11806461178467179749408),(710,1139547611030315221),(716,6174736416),(722,1585333594590093344),(725,30790016974870),(727,8855256894083166822423),(731,43432857034774),(737,432),(738,420),(763,9298086840439994327101),(771,428),(782,1342132616232787978),(792,940931153109499728499986358304),(795,1657386792527921200),(806,9150449851753615007760),(813,134705409843314),(814,1121523863047790743),(818,424),(819,1693419988130136120),(820,124258908258418),(828,7707625170669437038695704552898632),(831,139104932405362),(832,136905641074802),(834,1693419988130267192),(837,1139547611030061237),(839,1711436585663037532),(840,9335169523759611019379),(842,1135041810433212531),(849,1711436585662906428),(851,17594266632214),(852,62129386946608),(858,9150512907648506642489),(876,139104932528242),(889,213856219643910),(891,216055242899462),(893,218254266155014),(894,213308745809960),(896,222652312666118),(897,224851335921670),(898,224853617901608),(899,3449143),(900,9335137985368885264541),(902,3547451),(904,27505460707176516705017862),(905,1139547609016713330),(906,27202970889757340920266758),(909,1010265460739090184216986771485),(914,2914918868503589281814),(915,3514655),(916,616566985867709920896671506464),(919,616566985867709920896671514656),(922,120960977133715),(925,3186987),(927,2140020494574620327942),(929,56628540162062),(931,3547439),(933,282266651374322594358569009170),(934,43432857034778),(938,827016490278240978391219650574),(941,3547447),(944,164380478373928),(945,3416379),(947,11807033205447031390240),(949,1441214007528095800),(951,71635385522569407101362208),(955,3547457),(956,5906235424),(961,222656742391880),(963,3318087),(969,3383631),(970,3481935),(971,3514703),(978,11806479192865622130736),(979,282277532887434866873424109578),(983,3514711),(985,118207567519858),(989,3514715),(993,10551929453568162258970),(998,68725584363552),(1001,222653185146895),(1003,3449191),(1014,7084369466306188484638),(1015,56628540211214),(1019,3449203),(1023,32989308665882),(1024,544971292731113504),(1031,11806208973589243494429),(1034,132505983885488),(1037,563012080190840864),(1038,3221569574),(1039,35737886261265),(1061,963870386419859479),(1062,1116928445407166496),(1084,1139534964968824946),(1096,8486186851288941322263),(1114,413),(1126,118211795402866),(1133,136353804386393),(1152,12765858553518430576722),(1162,1499166),(1164,185710652966751841187747029015),(1169,32989308600346),(1171,13872496542763753201751),(1172,124259646742642),(1173,63779392602162),(1174,4464580488031405129753),(1177,8486488679886492393677),(1178,544997681681326112),(1179,62126769537056),(1180,3481959),(1183,118211460325511),(1185,120960977617035),(1186,116562259992721),(1188,990912328638808198),(1189,3547423),(1191,1360143716006101034),(1192,1441214007528063008),(1196,114363101986887),(1202,35738154893344),(1203,1121520566459342962),(1204,8043712770668483002454),(1205,11437526296992653131814),(1212,9298280541963484373107),(1216,120410953269362),(1219,3514721),(1220,66527433523256),(1221,36573289906100810423828520),(1231,136901480063090),(1232,1139531116141191322),(1234,3481903),(1236,36574286156372784414244886),(1237,1445686270402904086),(1240,1288072926284996630),(1243,1292563332980850710),(1245,139103053766856),(1246,1117010367546597430),(1248,3416445),(1251,1139547610090455154),(1252,3416411),(1254,139104932921458),(1257,1855545174051389472),(1260,8486340029205837258813),(1261,138548934615101),(1266,83566574952471),(1270,8486340030308973068315),(1271,1288065229636419601),(1272,12323393359143632035854),(1273,13872514559911175979064),(1274,1017933926738862194),(1275,1441187618644819985),(1277,76171514199764860964839538),(1279,1121520564580032626),(1286,9335038901779036323954),(1291,113812741693455),(1292,1139547611097522345),(1295,105561236906039),(1296,136352327213111),(1300,14428987415),(1302,127008023109782),(1303,132505379938511),(1305,990912327095312498),(1308,120410952753266),(1316,1099002568590942322),(1319,968390482010407062),(1322,113263322407050),(1323,968389382498336903),(1324,76473708756653131980701811),(1325,1139547610493157490),(1329,16711614569),(1333,1049459124130234482),(1340,120410952876146),(1341,990912328840626290),(1345,1504246261309030431),(1362,114363102093451),(1366,15975173128198677585934),(1372,14430126215),(1373,8523382166934332252302),(1375,11806208971389213605905),(1376,1035946125889749192),(1380,1121528813870252205),(1381,1121523315976364201),(1383,136905574195431),(1394,8523382168583935721586),(1396,1121528814205984976),(1399,35737886392352),(1400,1139547610090717298),(1402,123623216985036756824997898),(1403,1842040971433844776),(1404,76473745654662473360932978),(1407,517946396431958042),(1410,136905372393641),(1421,34456636623030742931537938),(1424,562985691509030944),(1429,30830486416546749686562822),(1430,9335174029560409325768),(1433,8080367507011749019670),(1436,118211594018951),(1437,4612095893826194112543),(1443,9335038907277064642675),(1448,14905532197248960987176),(1449,1139531116543623282),(1457,1139547609687761010),(1462,1139540462862295195),(1466,1139547607003398258),(1467,118207768879242),(1468,9335174018562608398450),(1470,12618090908207934595091),(1476,120960977158219),(1479,121510733349021),(1480,136904768422005),(1482,9187564043226314096808),(1484,11806479223652350337056),(1485,1121528812594897041),(1486,1121523315976560841),(1489,1135044011469906035),(1492,11806479192865622130720),(1493,1017931725836279922),(1496,463914196288331787),(1497,936862535235395729),(1498,13208990287230585585702),(1499,97311141593120),(1501,1116998272919207993),(1502,1360149214235279398),(1505,35736275640337),(1506,130306826453197),(1516,1950094374927065105),(1518,113809252556943),(1519,1139547611365736648),(1521,9187577559522016379086),(1525,11437499272096421175334),(1526,1117012560395837527),(1528,10551929453568162258958),(1532,1135039612819472587),(1533,9298280541962209190092),(1535,132505379938449),(1541,136905372278937),(1543,33853797224871844670505009),(1546,1288047087694594065),(1551,1121530463137489065),(1562,1504245711217672223),(1571,1842004685268148230),(1573,114859759342597481028821024),(1574,213309618290737),(1575,1824007878944710662),(1577,222105711312945),(1579,1085494517682217105),(1581,63140865328790318081152541415906402353),(1582,68725584298016),(1584,9335174030110097776754),(1588,3506368),(1591,1139531116342476954),(1595,792357796324581029851909455904),(1596,1080977173152120881),(1597,130304208887976),(1606,1441187618913386528),(1608,1135039611141693582),(1613,1859699),(1614,1049465171377447046),(1615,1121528814205796553),(1616,113260302041103),(1618,12617969311018801094687),(1619,105563720646689),(1621,8855274911783164182555),(1626,927847086958313487),(1627,164378196393990),(1630,138553096110173),(1635,1139547610761625714),(1637,7933045807683017572498),(1642,1085466478122467473),(1645,1121528814205984944),(1650,139104932995150),(1651,1441214007528095776),(1653,1135026966689980494),(1662,136902688170168),(1670,6287829244992428595538186706436102),(1671,12886196257),(1678,1135039612819472525),(1680,128103306305670),(1689,9150666030035837517881),(1691,11437499272096421175318),(1693,1035941176207327271),(1701,96718677800160054364004384),(1707,7896044219949998620695),(1708,1117019163639873575),(1709,1085495067438088337),(1713,1035933478015516705),(1715,11437373169657520111647),(1716,747734221765796387574675292166),(1718,11437373171306787553299),(1722,15435489319),(1726,1080977173152145472),(1730,11143175525098584375334),(1736,1040445877024596103),(1737,10603733025),(1743,1751930493697449994),(1753,117276946628805965713432614),(1754,61479310120983581738122350168600051751),(1757,950361788171845811),(1765,9298194926832661831741),(1773,2398310943702107897862),(1777,13824679951),(1784,1121528812259319953),(1787,139104933027954),(1799,138542827675707),(1801,85766269542459),(1808,136905372786872),(1809,117651435413527),(1811,12027736552154121953286),(1815,4612104892779514535976),(1834,16106659889),(1843,1824007880823758854),(1858,105563317084191),(1859,105563720712225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d8c1c682d900d5 0x1c8406c81a6809b 0x1d2a026c3a5009a 0x248c12181070602) (w 0x2c844b286a70ffe 0xe94009804d11ae 0x7400a83251152 0x36a009c00b0002)) (q (w 0x4c00e800b002a 0x34c1148b1a8017 0x25942d58707076e 0x2c46b810f0b8a) (w 0x229c457801d0002 0x4c26e888b002a 0x2c0c688d6802b 0x2e009888b002a))) (q (q (w 0x1db447b8d4b112d 0x4009800b116a 0x2e1fc81ce8003 0x22ec0f980011175) (w 0x464d83388003 0x5617684708027 0x761b783710d59 0xfea026c343176d)) (q (w 0x88202bc3490576 0x882032cb05133e 0x49c3d9406b9736 0x252c4f881b680f7) (w 0x1fe3e287930f9e 0x882043c02d11a1 0xd8c6fb8c61183e 0x196c25584be812f)))) (q (q (q (w 0x388200acacf002a 0x2c43540b38686 0x7142ba85951956 0x2ee04783f0816b) (w 0x2ea066c01311e5 0x2ee2f780cd0962 0x1e64541840d0bc9 0x23cc25882b1155a)) (q (w 0x4c05d8c9b011e 0x43462380808027 0x16647f805901ba 0xce2009c0131191) (w 0x23ca00ac08f002a 0x400a808f00ba 0x4e46480bf0026 0x71443389ed0015))) (q (q (w 0x1db415a88688017 0x182c3598343116a 0x5600085951376 0xe744ec81950e11) (w 0x5c19e81128177 0x15bc00bc44f186a 0x5bc0b582ab054e 0xd743b6879702be)) (q (w 0x22d4303874d0b6e 0x22a41928523002a 0x13042cc4015811e 0x23a2069c575019b) (w 0x34c2b7844f077a 0x1c9c0af816f15ea 0x235c303874d0782 0x56454808f002a))))) (q (q (q (q (w 0x5a06cc4e91581 0x15bc0b5816f064a 0xa9415582a7102a 0xd743b6879702be) (w 0x22d4303874d0b6e 0x2e8c06c840b011e 0x5445480010a46 0x23c200bc0bf0026)) (q (w 0x130404e40d98102 0x37e5c483bc813b 0x36606680d90aea 0xf040af816f15ea) (w 0x1f14393808f0e9a 0x5c46b88b50c0e 0x4c05f88a9002a 0x15d42ca800a802b))) (q (q (w 0x214c07e833c8017 0xd7415882ab054e 0x110c047874d0b6e 0x22a400088b50eda) (w 0x157200bc013002a 0x39630387970a4e 0x73c0868c470139 0x181c39383c10aba)) (q (w 0x67c256807481e7 0x2df40e281e5013a 0x3de30387af0826 0x3dc258871b00e9) (w 0x1d620988b50f8a 0x1c0c03a80dd0139 0x2df4079808b010a 0x1ebc45a87c50826)))) (q (q (q (w 0x3d447540758c0e 0x22a400b88d700ea 0x4c05f8553002a 0x2d42b740159192) (w 0x1d540af8059089e 0x22d43e280e5039e 0x5e30387970e4e 0x16653c8a6b0cb9)) (q (w 0x185c03280ab1581 0x28e44a440658d1e 0x1c844e080650aea 0x22c402c815f039e) (w 0x292457886690cd6 0x22ac259882d0b9e 0xa6c03d8393097e 0xdac36c88b080b3))) (q (q (w 0x17c3a68d570082 0x714453805911ae 0x2f8a020c08f0aa6 0x260202cc29b1bee) (w 0x113c07c8725081a 0x17e14d857314f2 0x19a416c8e0f0719 0x31c14d80590b9e)) (q (w 0x57c0e787210ec6 0x104047829b00be 0x2de41b48a5a80b3 0xbc457c83d50c16) (w 0x2c36985cf14f6 0x1dbc324400b9bee 0x15d45c7860b193e 0x2c06980de80bf)))))) (q (q (q (q (q (w 0x311c06c80170782 0xf043e2815f021a 0x235c45a874d0b6e 0x4047804100b2) (w 0x232405f80150026 0x4e1e881008017 0x78c2ae8a170ef1 0x5e34086ae802b)) (q (w 0x10646f802d11e1 0x11411680891a19 0x12c139873e80b3 0x42c0e587430fde) (w 0x184527404b820a 0x6da030c40b083a 0x252c3ad81a700b2 0x19628d84f280b3))) (q (q (w 0x2bc203ac4f50645 0x24b203dc9c71b76 0x9c46b40858be2 0x3140108c9c804f) (w 0x18145ef86ae8043 0x27646680608117 0xccc6b681111ad1 0x2d61c180ab845a)) (q (w 0x1fbc4a7804701a9 0x2ac28440bf914e 0xc1405f82e30742 0xac449b80570202) (w 0x1d6c3a388b50eda 0x2ae2e287f70b86 0x9d413380cf196d 0xcb41988047001e)))) (q (q (q (w 0x8b43f7894f17d6 0x2fac1cf8db4817f 0x2fc45382e30742 0x1daa062c2b10ed6) (w 0x1bca05fc2b1017e 0x1fbc6b68333001e 0x98c28486fd045a 0xd241a281ff0716)) (q (w 0x9c15880c507de 0x17bc5c840c785c6 0x103426a85dd1256 0xccc07c85370a6a) (w 0x17143eb85c30eb6 0x8b4069c8d7019f 0x206c1a188f10156 0x35617186990202))) (q (q (w 0x35b408881ff0de5 0x18c206ccdb30666 0x22d4408876d0af6 0xc141a480b481bf) (w 0x1d1c1bf8aef129e 0x20205ac5c30eb6 0x3746b681110e06 0x1c3424d87a48103)) (q (w 0x3961d287770eb6 0xcca079cc5b0861 0x323207ac1110456 0x1db43e2881101e6) (w 0x22e04586b281e7 0xc8207bc2b10c6d 0x40449b8057068a 0x40e00888ba81fb))))) (q (q (q (q (w 0x42600880011101 0x2ac116834301a5 0x1db447988e9018a 0x1fdc171875b116a) (w 0x1d1c2e288a91176 0x23dc34c80110b86 0x4445d88f3126a 0xd3405f40ab8d6e)) (q (w 0x1db447988e9018e 0x1c343ad8747116a 0x40c2e287f70b86 0x2ae05588a90d6e) (w 0x4447980d503ed 0x40c45a876d064a 0x9a062c8a90156 0x3941d2822d01b2))) (q (q (w 0xb8c47c88e9018a 0x1c3408180ab1152 0x2ae2e187470eb6 0x1d9a062cb471659) (w 0xc94063c8f30562 0x23ca069c8b50eda 0xb8c45a876d01fa 0x34c34c85c50fee)) (q (w 0x4408186b70ba6 0x23ca055c8a90156 0x2ac08180d380d2 0x35a2055c0231152) (w 0x31c08140d5820a 0x4419288b50eda 0x4c47940d98046 0x2ac07ec0111176)))) (q (q (q (w 0x22a2055c02301b2 0x2ae08180ab01a6 0x2aa034c0691151 0x845d940ab8046) (w 0xda010cd5b098a 0x43646b80d98a7e 0x62073c0e710bd 0x200415280ab069a)) (q (w 0x38401240198206 0xc9401b853f11ae 0x173c081834d0156 0x8604c80208227) (w 0x434084801b106d 0x266081834d103e 0xa4c26a80bd01cd 0x173c08980db084a))) (q (q (w 0x31a44c387bb12ca 0x151440082ab054e 0x36446b80370a92 0x40c1a680110132) (w 0x39a00cc019064a 0x6405882931c26 0x26401b85450a92 0x25944c382a70556)) (q (w 0xd340088c691002 0xf200cc8f70206 0x6201bc0eb18ae 0xc3c36c40198046) (w 0x2e5201ec9c700f6 0x254577407b9432 0x8452a40958ef2 0x81c17d80bb03aa))))))) (q (q (q (q (q (q (w 0x399c44088df0036 0xa646298aff00a6 0x219c1cf82a5052a 0x8b411580f9106a) (w 0x207c407896515de 0x22d43b68beb1a6e 0x170c3ad894b0e8e 0x6445480ab1176)) (q (w 0xfb40ff401b8022 0x4446b680b50de6 0xccc6d980cf11ae 0x1c343ad8747045a) (w 0x861a182e30b86 0x4445d801b11d2 0x173c01e80191152 0x273200dc019064a))) (q (q (w 0x6c2ff807b1936 0x8c00c80ab064a 0xc9400881f68033 0x6e00c88b50eda) (w 0x23e4474802101c9 0x170c00d88a91176 0x1bca010c0190022 0x8b46d981ff1ada)) (q (w 0x23e447480e5074a 0x22a417188bb01ea 0x1d6c3868021004e 0x6400885c30e8e) (w 0xf600c88f88043 0x2fea029c0df11c1 0x33204cca2f1266 0x3745d8808100a2)))) (q (q (q (w 0x23a44648705045a 0x1ebc2e1875b0f8a 0x2c8415582a70c0e 0x22d43b68ba9068a) (w 0x38403b88d70132 0x6c05585cf064a 0x22a400c803d0042 0x6c01e80530206)) (q (w 0x8601181031152 0x6a01ecaf705a9 0x2afc717401b8046 0x20b430b868f0a7a) (w 0x27ec66d866b11ae 0x2bbc1528acf035a 0x84055809512ca 0x20443b681030036))) (q (q (w 0x2cc00c88b1116a 0x64055824b1936 0x14600d83250042 0x27dc15289fb1079) (w 0x92c64d8ba915de 0x14405988b50eda 0x8400c80ab0206 0x66011801b064a)) (q (w 0x28bc278849d0ad5 0x862c4872e8037 0x235a00cc019112d 0x22dc1fb802d1676) (w 0x8e008889f1186 0x62028c9bb0189 0x60088001122a 0x102a040c3e70031))))) (q (q (q (q (w 0x664253845919fa 0x1e403e8837128a 0x44080835d0686 0x42c688f30562) (w 0x1a444081031152 0x1062034c8f30206 0x1aa447080a1086e 0x20742f983870bba)) (q (w 0x17143eb82270432 0x2243e986f70f12 0x110c42840958106 0x1a9c08380fb11ae) (w 0x23a2050c00102d6 0xd7418283a1012a 0x4415889370202 0x6405088f3091a))) (q (q (w 0x220403481031152 0x34c07e800080d3 0x1a408180959152 0x2a402888f880d3) (w 0x326c5ce88f31036 0x24c47040a18002 0x40c04a88a90142 0x343a034c88100d2)) (q (w 0x1a603480938022 0x256000801102b2 0x60c39a80e90681 0x37c4434823b00be) (w 0x20dc0198343098a 0x245e18b211752 0x3400888bb11f2 0x1db401480690032)))) (q (q (q (w 0x2544548001116a 0x22a402988f88067 0x404a80330046 0x88418f80ee8047) (w 0x60c00d8ac91a3a 0x23e4394858910d2 0x244bc88a91176 0xa464d8acb0bca)) (q (w 0x8c0ac85ff001a 0x44000801900d2 0x22a405b88e08037 0x440ac801b0067) (w 0x2ba200dc0690002 0x1a045fd8a2f178a 0x25c17984f909e6 0x3600680290012))) (q (q (w 0x3400881590065 0x4011801b0032 0x2fe4252400180d2 0x24c0008880801b) (w 0x22ea000c01907ce 0x6400080110016 0x4468780811102 0x2e1c080018102)) (q (w 0x23e40f78a2113e5 0x22d4402889711ee 0x6e1e180008033 0x2011c54b0001) (w 0x63c00040338322 0x17e0c4800080a7 0x2034c1810001 0x2c13340818792)))))) (q (q (q (q (q (w 0x25e1f18000812b 0x2050c3e50001 0xe5400040ab8732 0x2d617a80008163) (w 0x205bc3c70001 0x27fc00040bb96da 0x3160058d84817b 0x1c52066ca330001)) (q (w 0x2c3d340cf8016 0x36e1cb800081a7 0x187206ecbab0001 0xd9c00040df8016) (w 0x39600581da81c3 0x2073c00b0435 0x2c0254001807e 0x12e0058b1a807f))) (q (q (w 0x1342005c00b00b1 0x16604080e10b2a 0x22040c105112d 0x38614d81c91572) (w 0x38434b89291285 0x3864fa8a490536 0x362074cc8d1175 0x36646788b30d6a)) (q (w 0x1c9c0e7800f0d4d 0xcc004400f8c0e 0x43c19d403380a6 0xc2c5f689bd09b6) (w 0x14e30387af11ae 0x1c1c19681af0b55 0x12404640eb8b8a 0x34cc6b34049917a)))) (q (q (q (w 0x2962077c88304d2 0x2c60588691050e 0x2c400cc0110031 0x157401f81ce8163) (w 0x86412480f681eb 0x296434882710c2e 0x22404180c90e02 0xe74182805d0002)) (q (w 0x1fac45d81f10202 0x4402a8049116a 0x193c49340498162 0x8b42f883330196) (w 0x21dc45c88c1021e 0x171438388b5100a 0x221c3f680be80ab 0x1c1c02a81f310fe))) (q (q (w 0x19942e2876d134a 0x3bc44b8027116a 0x9c44b85c50e0e 0x6600c80110092) (w 0x12613a87610189 0x2694130894f11d1 0x85a02ac2b10cca 0x35a43ef8219045a)) (q (w 0x15400080c90e02 0x1db400c869900ae 0x24dc0808305073a 0x170c55680830112) (w 0x1fac1588665134a 0x220444b8103116a 0x9dc3b080de8033 0x6600c88f280ab))))) (q (q (q (q (w 0xcb2058c73b0129 0x6205fc2dd068a 0x1f4a00cc0111a1e 0x23dc629896b05ca) (w 0x19944d28743129e 0x3162e28707017e 0x32e303872701e9 0x31406582971099)) (q (w 0x225c6ba88e9018b 0x37e00888bb1102 0x20dc1108df11191 0x3be065808f00fa) (w 0x95c07acc0b109d 0x2f6441a8df1118e 0x170c03380ef0442 0x37c45d8881112e))) (q (q (w 0xcc206fc0190022 0x2fc4008c4d1b3e 0x17143838cb50d6a 0xf2077c083011e) (w 0x161c3428667087e 0xf61a6876d100a 0x22404080431175 0x13144ac40f78196)) (q (w 0x287c07b833081f7 0x8b42e2870711f2 0xaac01e40f791ee 0x23c445c866d1002) (w 0x18b400880f711de 0x6444b8881116a 0x10345da40fd81be 0x235c29a85370d2a)))) (q (q (q (w 0x41e11680f9021e 0x42625584c50565 0x199449c8a630bb9 0x157407f80f4821b) (w 0x231c6f8883481eb 0x432088c08f00fa 0xcc41a1883701f6 0x1c1c3328939020e)) (q (w 0x1f403c822d0b8a 0x32c04788c901f7 0x6fc5c788de820f 0x314c1058071189e) (w 0x20d41ce83b31b96 0x22ec5e1896515de 0x1a54357834306ee 0x235c4278ba30a6a))) (q (q (w 0x88407c810b01fe 0x3d42ae8bf1039e 0x41c47886070e4e 0x10cc03a846480e3) (w 0x30400280071a42 0xa3c63d82910002 0x129c00686470812 0x13141628b9b094a)) (q (w 0x231c41a82211922 0x1e4047807d0222 0x37c440810700e2 0x1644b801901fa) (w 0xfcc1218273057d 0x329c05387ef0e86 0xe2003c62d0022 0x35c51080fb1be2)))))))) (q (q (q (q (q (q (q (w 0x1c0478011194e 0x8b4198833305ba 0x1c1c0138897021e 0x446b140078b8a) (w 0x22040028019000e 0x20c05886fc800b 0xd245de80cb04ea 0x1db445d893712a2)) (q (w 0x8b433289a5116a 0x66116881c800f 0x3a2013c105055d 0x1cf404a801104ea) (w 0x8b401380890df6 0x1fbc4408039808e 0x1c1c45a876d0032 0x22ea023c8e90b8a))) (q (q (w 0x32c04480831bb6 0x171438382ff004e 0x444408027845a 0x225c4748005008e) (w 0x19b401e40058126 0xd141958d68807b 0x339c158804780ae 0x1c647588b912a2)) (q (w 0x15c5de804919cd 0xcc02040498562 0x231c03888350336 0x19944d288b50eda) (w 0x1c9c60a800f0e9a 0x1d60af86a70c0e 0x41c01380390031 0x1c1c45a876d01ee)))) (q (q (q (w 0x235c0088075039e 0x20430387270f86 0x142e2815f0d4e 0x22ec05f80068033) (w 0x1d4116801911e6 0x1f0c04088d70022 0x1c9c002815f0d4e 0x22042e287070c0e)) (q (w 0x15f40348866800f 0x113c4b4800905de 0x12942538aa50066 0x4403884c50336) (w 0x660af88c7106a 0x8b445d8ce50189 0x22ec05f8048804f 0x8b4008802711e6))) (q (q (w 0x235c04080790032 0x30543a6800f039e 0x1db40af87c30d4e 0x1d6c4a58747116a) (w 0x220430387bb0b86 0x1644b8005000e 0x31e44a88047126d 0x235c51688b31196)) (q (w 0x1a9c3e180f9020a 0x22d43b6808f0112 0x1e2e187471296 0x3e3ef82170431) (w 0x2314000805910c5 0x1f4c10f80c902c2 0xd141ce868b001e 0x254449a893700ae))))) (q (q (q (q (w 0x23c45988cb0402 0x252c45a87eb0eda 0x60e5815f0b86 0x238400ccc4f001d) (w 0x15c5ce8051068a 0x31c4a88935126e 0x405488f31176 0x326c00285d3000e)) (q (w 0x22d43f5876d0112 0x1a9c3e181ea8003 0x2002013c5c31296 0x22cc46780ef0532) (w 0xa641984033811e 0x72c3b38a210073 0x403d8033004e 0x22d42e1876d0eb6))) (q (q (w 0x60088c9b000a 0x9e00880ad11e5 0x23da023c0a30541 0x1db43b38a2101da) (w 0x4464d807b116a 0x22040028001004e 0x389c6524001912e 0x1e1c3e984df16fa)) (q (w 0xd143d787eb001e 0x24dc30388b50692 0x9e49a80890202 0x15740818e55008d) (w 0x1266f185c30e8e 0x11c155803d11ed 0x1d1c2ae88b50ba6 0x18b447c81030b86)))) (q (q (q (w 0xca01ecc9b0496 0x124125803d0022 0x220464d8001000a 0x2a4711855c8067) (w 0x123401388ba807b 0xf405488d711e6 0x9e00280330ba6 0x2fb421c80311655)) (q (w 0xf646b806d00a6 0x3642013c011004d 0x11e41d8009098a 0x235c087801f11ed) (w 0x326c1258c9b0466 0x43c246803c8093 0x124044808311ae 0x9c12585d30aba))) (q (q (w 0x8cc46b810f0002 0x220400280331936 0x8145cc814e8003 0x225a002c5c30eee) (w 0x28a413640018002 0x1c42013c4b10b6e 0x25c00040339732 0x6e00d868a8003)) (q (w 0x3201ec0890085 0x59c438400d8212 0x364c000404391ce 0x16da000c0a10206) (w 0x3a1444b88c913ca 0xcda024c0971102 0x122028c1010b5e 0x8b404240498142)))))) (q (q (q (q (q (w 0x223445e88b91182 0x1465dd8051108e 0x170a029c0a90091 0x22e407f80598016) (w 0x25c43b8847111a 0x23cc00980698002 0x22ea009c00100a6 0x23cc0098bbb0202)) (q (w 0x2ce40114013812e 0xa414d85550006 0x3745178159004a 0x4c02985cf10f2) (w 0xdea001c0490002 0x6c04b86d90cfe 0x5444640138002 0x2262029c09710ee))) (q (q (w 0x404441406d8202 0x236c029806d01ce 0x4c5dd884b11ae 0x402480970006) (w 0x14c009805080a7 0x56404b800311ae 0x2ac5a940138092 0x146000840b141a)) (q (w 0x14431180bb1341 0x407340519376 0x220404b8053912e 0x4c5dd88d71176) (w 0xe74380970006 0x21441a5810111e5 0x4e45d8097112e 0x235c036c34b01cd)))) (q (q (q (w 0x225c42880010152 0x12445d8881012e 0xa6c06e8cca80e3 0x1dc04c8001012e) (w 0x12400080130b9e 0x1a2009c0710006 0xd2c080406980e2 0x1de02c884e80eb)) (q (w 0x35a203dc00100ea 0x20c1a983b7044e 0x24dc01887470112 0x170c2ae83570202) (w 0x210c44a8893113a 0xb203dc2b100f6 0xd246b4403f807e 0x225c1828891020a))) (q (q (w 0x24dc02d87470112 0x25c03d85c30202 0x1d4439407b8562 0x1a4479807b1082) (w 0x4c0388003012e 0x44403588348027 0x42ae800b13de 0x279403ac5c31296)) (q (w 0x42e780bd12ce 0x2f44b3806a80f7 0x20ac6f885cf0002 0x4c04b807b1786) (w 0x2204024807100d2 0x1b400080768027 0x212c440800111ae 0x1a40098897012e))))) (q (q (q (q (w 0x235a009c09700e2 0xc1c44e404980a6 0xcc442188931136 0x1d6c577855d0532) (w 0x3aa029c0970b86 0x225c00081050096 0x259415382ab00a6 0xc2e780e115de)) (q (w 0x4c03888bb1776 0x2eec0248001012e 0x220404b80131176 0xe05088811d0a) (w 0x170c2db800b118d 0x402c40138002 0xa029c8e90093 0x43c02440038022))) (q (q (w 0xd9202cc88d1172 0x157425a84c102e2 0x31743e686a70062 0x22f446188b7021e) (w 0x1e0c0074069911a 0x1fac4e9853d0a76 0x22d400a8349068a 0x174c1588101126e)) (q (w 0x2d44079406b821e 0xd1429e853b0fa6 0x542ae80310692 0x43c00088b501ce) (w 0xfc02440318af6 0x22dc461805911ae 0x25aa01fc88d1172 0xba025c22d0096)))) (q (q (q (w 0x22746348005130e 0x1f32002c89b111e 0x23bc46f88f10a7e 0x3562017c10f0092) (w 0x13dc191406d869a 0xd2038c0010006 0x8bc05240358002 0x34203bc05f0002)) (q (w 0xfea03dc0010152 0x1ac2fb40819356 0x39414c837f18ee 0x170c2ae876d0112) (w 0x235c08785b7116a 0xd434c800100f6 0x405980e680f7 0x21a44ed8020810b))) (q (q (w 0x8603d803511f2 0xdfc57b800f11fd 0x106c14c878d0f0e 0x1fac044833b01ca) (w 0xd241a2804501a6 0x170c2ae853d0a76 0x2ccc07386a7116a 0x154c34c80010b6e)) (q (w 0xd402f819f0ba6 0x1dc46b8001015e 0x1dc46b80850042 0x2bc029400f8042) (w 0x3e45d800f0002 0x744fd809b19a9 0x8600180010bfe 0x16aa007c00f112d))))))) (q (q (q (q (q (q (w 0x1c4c46b82d9021e 0x102c4948515062a 0x22c4e683430c0a 0x2d8c05b8cc7090a) (w 0x6c6fb83790442 0x10c200dc0010006 0x35f465a88b300fe 0x1a446b40358152)) (q (w 0x22dc461857b006a 0x9c4644035801e 0x2342022c0a911e6 0x43c2db88ff00d6) (w 0x86410f88e080a7 0xa641bf8053076e 0xd14393808901ca 0x31a42e1855d0692))) (q (q (w 0x11446b810f01ce 0xd400d86990002 0x88200dc00f0036 0x746fb806706f2) (w 0x7600180010bfe 0x40d6804d0d65 0x3465040358bfe 0x15743e2807900fa)) (q (w 0x235c0878021116a 0x17fc00e88bb006a 0x122006c00f0036 0x224474822d01aa) (w 0x16c1a48345134a 0xac408089370cca 0x6e00688bb11e6 0x405e806716e9)))) (q (q (q (w 0x23e448088e0803b 0x4c07c853509aa 0x239c02180628043 0x372c05185dc806b) (w 0x191c35185ef054a 0x154430b850d0c86 0x3e429b840d0cf2 0x84030807508ce)) (q (w 0x10c42cc84ab0876 0x148c05e86990276 0x1f5c45a87c512ce 0x7400180350b8a) (w 0x7465e80010b9e 0x13c3a140218b9e 0x1d3461a88df019e 0xd6675857b011e))) (q (q (w 0x1d3410289191869 0x312c46486650f2a 0x14dc20688f9006a 0x4c07c81050216) (w 0x19943ca88b50eda 0x8845e181f4806b 0x2422d806e8087 0x152022c5750442)) (q (w 0x28c14e83490106 0x191c1528aef155a 0x312c21d86790c2e 0x10c02284310b32) (w 0x28bc49f807508ce 0x2f434c803500c2 0xc6058071003a 0x1db42e1800112ce))))) (q (q (q (q (w 0x19944d288b50f8a 0x2704010819f0b9e 0x7401f82b91392 0x3c00685cf0036) (w 0xd0c00b8074801f 0x235c087805901ce 0x173c05e801b001e 0x220444b8001001a)) (q (w 0x2a401388b2801b 0x3e46088bd0076 0x5e47980a9041d 0x16dc699806b0401) (w 0x235c08780e7003e 0x3e0078001002e 0xd140448019000d 0x40402e805711ca))) (q (q (w 0x1db40f885d3126a 0x22ec47988b50fd6 0x1e0068897001e 0xa6c055809f18dd) (w 0x164436a400f8002 0x13cc06d8ae50c46 0x414d800f16a6 0x101c20f80e2801f)) (q (w 0x157403c80d900a2 0x3c46b810f0b6e 0x2002007c007001a 0x157446786b50072) (w 0x5e2e287070b6e 0x233400cc0f111ed 0x22ec00b800101f2 0x6e0548007001a)))) (q (q (q (w 0x193447280370171 0x31a40738727069a 0x5c03e80670002 0x6c46b810f0aba) (w 0x1c00688bb001e 0x2bc00b400f912e 0x2a400680011176 0x7600b88ba8037)) (q (w 0x2d427c80650199 0x441d80471576 0x1f400e802b0052 0x235c087855d00f2) (w 0x225c003800d0036 0x303c4c589888037 0xf042d288f91732 0xd3445a87c50eda))) (q (q (w 0x8640082ab054e 0x33ac4688c4f06e9 0x1db40e78021118a 0x86400810b116a) (w 0x23c0e580871189 0x22ec00b88f70042 0xae463489c10e4e 0x1c31685d3001a)) (q (w 0x1e054800f0036 0x43c00a803117d9 0x43c00e88f91176 0x6c006800711ae) (w 0x26c2003c897001e 0x4057800f936e 0x295c004401585b2 0x54459802916ee)))))) (q (q (q (q (w 0xa6c00188b9045a 0x1b42bf40098002 0x192a007c08f001e 0x17bc5ff80a50d8e) (w 0x26a4650815f054a 0x233c2bf825d0102 0x21e400786b51a76 0x155416c8a490cd6)) (q (w 0x405785cf0002 0x3742aa8009011a 0x1c00685cf0002 0xa404880228013) (w 0x414d85550012 0x2600385cf0006 0x43c00f804911dd 0x34003800911ae))) (q (q (w 0xd344774009912e 0x22ec02480e7001f 0x235c44b8001021e 0x173c000800901c2) (w 0x62004c00d000e 0x23407c800110f2 0x31a009c5cf0026 0x1db40008013004a)) (q (w 0x2c0074013916a 0x4c46b810f01ce 0x1c00088bb0b86 0x2e44b8009001a) (w 0x23c2007c0390ab9 0x1db446f80410066 0x40254013916a 0x41408580130e0e)))) (q (q (w 0x161c15382ab001e 0x235c47b834d1002 0x22d43b688bb005e 0x2400585c50e0e) (w 0x272003c00d000e 0xa9407c80c300e6 0x82c01e8aad0aba 0x2f74016885d02da)) (q (w 0x152425580710502 0x1f3462e882b137a 0x227444980051786 0x170c003888d1136) (w 0x4004800b116a 0x25c440800d0006 0x880a11a1e 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h23 h53 h55 h59 h61 h95 h108 h112 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3849,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u48 Z796 48),(R u34 Z1720 34),Z2679⟩,⟨⟨(R u23 Z310 23),(R (R Z3976 u53 53) u117 117),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u18 Z1095 18),(R u98 Z1943 98),Z2994⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,(R u18 Z1290 18),(R Z2116 u97 97),Z3325⟩,⟨Z650,Z1447,(R u48 Z2341 48),Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R Z349 u87 87),Z4053,(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2005 u111 111) u119 119),(R Z3092 u59 59)⟩,⟨Z547,(R u82 Z1334 82),(R Z2166 u108 108),Z3462⟩,⟨Z694,Z1502,(R Z2379 u112 112),Z3697⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3919,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z972 18),(R u98 Z1826 98),Z2904⟩,⟨⟨Z402,Z4077,Z402,Z402⟩,Z1222,Z2043,(R Z3199 u61 61)⟩,⟨Z584,(R Z1391 u123 123),(R u48 Z2230 48),Z3536⟩,⟨Z722,Z1532,(R u48 Z2456 48),Z3749⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3946,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,(R (R Z1899 u97 97) u117 117),Z2958⟩,⟨⟨(R u65 Z446 65),(R (R Z4128 u53 53) u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,Z2083,(R u63 Z3266 63)⟩,⟨Z619,Z1423,(R Z2302 u61 61),Z3589⟩,⟨Z777,(R u127 (R u95 Z1589 95) 127),Z2623,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3861,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z808,(R u98 Z1739 98),Z2683⟩,⟨⟨(R u23 Z317 23),Z3980,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1113 82),(R u98 Z1950 98),Z3003⟩,⟨Z528,(R u18 Z1303 18),(R u34 Z2125 34),Z3335⟩,⟨Z654,Z1464,(R u48 Z2345 48),Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3897,(R u65 Z128 65),(R u65 Z128 65)⟩,Z926,Z1790,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z362,(R (R Z4060 u53 53) u117 117),Z362,Z362⟩,(R u23 Z1186 23),(R (R Z2010 u111 111) u119 119),Z3112⟩,⟨Z556,Z1344,(R Z2191 u59 59),Z3467⟩,⟨Z702,Z1507,(R u63 (R u48 Z2390 48) 63),Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3928,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z985 18),(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,(R (R Z4109 u53 53) u117 117),Z406,Z406⟩,Z1226,Z2056,Z3221⟩,⟨Z593,Z1399,(R u48 Z2240 48),Z3547⟩,⟨Z729,Z1536,Z2488,Z3760⟩⟩,⟨⟨⟨Z277,(R (R Z3956 u53 53) u117 117),Z277,Z277⟩,Z1057,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),(R (R Z4153 u53 53) u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1259 u17 17),Z2091,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z628,Z1429,(R (R Z2323 u111 111) u125 125),Z3602⟩,⟨Z782,(R u95 (R Z1600 u87 87) 95),(R Z2644 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,Z820,Z1754,(R Z2696 u114 114)⟩,⟨⟨Z328,Z4039,Z328,Z328⟩,(R u82 Z1121 82),Z1962,(R Z3013 u114 114)⟩,⟨Z532,(R u82 Z1319 82),(R u34 Z2134 34),Z3424⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2363,Z3670⟩⟩,⟨⟨⟨Z173,Z3906,Z173,Z173⟩,(R Z941 u17 17),(R Z1795 u97 97),Z2875⟩,⟨⟨Z383,Z4064,Z383,Z383⟩,(R u23 Z1191 23),(R u48 Z2019 48),(R (R Z3121 u108 108) u123 123)⟩,⟨Z560,(R (R Z1366 u31 31) u59 59),Z2211,Z3493⟩,⟨Z714,Z1512,(R u63 Z2398 63),Z3724⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3935 u53 53) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1000 82),Z1854,Z2922⟩,⟨⟨(R u1 Z421 1),Z4113,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1230 u87 87),(R Z2062 u112 112),(R (R Z3225 u125 125) u128 128)⟩,⟨Z605,Z1404,Z2247,Z3572⟩,⟨(R Z749 u31 31),Z1541,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3765⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,Z1076,(R u34 Z1918 34),Z2969⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1274,Z2097,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z633,Z1436,(R Z2327 u125 125),Z3616⟩,⟨(R u48 Z786 48),Z1620,Z2652,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),Z2767⟩,⟨⟨Z335,Z4046,Z335,Z335⟩,(R u23 Z1135 23),(R Z1983 u55 55),Z3071⟩,⟨Z542,(R u82 Z1328 82),(R u98 Z2152 98),Z3451⟩,⟨Z668,(R u95 Z1485 95),Z2375,Z3688⟩⟩,⟨⟨⟨Z185,Z3914,Z185,Z185⟩,(R (R Z964 u81 81) u87 87),(R u34 Z1801 34),(R Z2883 u55 55)⟩,⟨⟨Z391,Z4073,Z391,Z391⟩,Z1199,(R u48 Z2031 48),Z3194⟩,⟨Z564,(R u95 Z1372 95),(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z718,Z1516,(R u48 Z2446 48),Z3738⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3939,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1010 82),Z1880,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2067,(R Z3229 u128 128)⟩,⟨(R Z615 u108 108),Z1412,Z2285,Z3578⟩,⟨(R u95 Z758 95),Z1547,(R (R Z2615 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z300,Z3969,Z300,Z300⟩,(R u18 Z1087 18),(R u98 Z1936 98),(R Z2989 u50 50)⟩,⟨⟨Z512,(R (R Z4161 u53 53) u117 117),Z512,Z512⟩,(R Z1285 u81 81),Z2109,Z3320⟩,⟨Z643,Z1440,(R u48 Z2331 48),Z3620⟩,⟨(R u48 Z792 48),(R Z1630 u31 31),Z2665,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u48 Z797 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2680⟩,⟨⟨(R u23 Z314 23),Z3977,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1103 82),(R u98 Z1944 98),Z2995⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R u18 Z1293 18),Z2117,Z3327⟩,⟨Z651,Z1452,(R u48 Z2342 48),Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,Z917,Z1780,Z2793⟩,⟨⟨(R Z350 u87 87),Z4054,(R Z350 u87 87),(R Z350 u87 87)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2006 u111 111),(R Z3093 u59 59)⟩,⟨Z548,Z1337,Z2170,Z3463⟩,⟨Z695,Z1503,(R Z2381 u112 112),Z3703⟩⟩,⟨⟨⟨Z194,Z3923,Z194,Z194⟩,(R u18 Z981 18),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,Z1223,Z2044,(R Z3200 u61 61)⟩,⟨Z588,Z1394,Z2233,Z3540⟩,⟨Z723,Z1533,(R u48 Z2458 48),Z3756⟩⟩,⟨⟨⟨Z244,Z3949,Z244,Z244⟩,(R u23 Z1025 23),(R (R Z1901 u97 97) u117 117),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,(R Z2086 u33 33),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z620,Z1424,Z2307,Z3591⟩,⟨Z778,(R u127 (R u95 Z1592 95) 127),Z2624,Z3813⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z814,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690⟩,⟨⟨Z318,Z4034,Z318,Z318⟩,(R u82 Z1115 82),Z1955,Z3004⟩,⟨Z529,(R u18 Z1305 18),(R u34 Z2128 34),Z3337⟩,⟨Z657,(R (R Z1469 u31 31) u61 61),Z2354,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z934 23),Z1791,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z373,Z4061,Z373,Z373⟩,(R u23 Z1187 23),Z2011,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z557,Z1349,(R Z2193 u59 59),Z3488⟩,⟨Z703,Z1508,(R u63 (R u48 Z2392 48) 63),Z3718⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3929,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),(R u98 Z1841 98),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4110,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,(R Z2058 u112 112),Z3222⟩,⟨Z594,Z1400,(R u48 Z2241 48),Z3553⟩,⟨Z735,Z1538,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3762⟩⟩,⟨⟨⟨Z281,Z3957,Z281,Z281⟩,(R (R (R Z1071 u81 81) u87 87) u117 117),(R u34 Z1910 34),Z2965⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,(R Z1260 u17 17),Z2093,(R u63 Z3271 63)⟩,⟨Z630,Z1430,(R Z2324 u111 111),Z3613⟩,⟨Z783,Z1606,(R (R Z2645 u119 119) u123 123),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z826 u112 112),Z1763,(R Z2697 u114 114)⟩,⟨⟨Z330,Z4040,Z330,Z330⟩,Z1126,Z1965,(R Z3015 u114 114)⟩,⟨Z536,(R u82 Z1322 82),(R u34 Z2137 34),Z3437⟩,⟨Z665,(R u95 Z1474 95),Z2364,Z3680⟩⟩,⟨⟨⟨Z175,Z3908,Z175,Z175⟩,Z951,(R Z1796 u97 97),Z2878⟩,⟨⟨Z385,Z4067,Z385,Z385⟩,(R u23 Z1192 23),(R u48 Z2020 48),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z561,(R (R Z1367 u31 31) u59 59),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3495⟩,⟨Z715,Z1513,(R u63 Z2399 63),Z3726⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3936,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1007 82),Z1867,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1231 u87 87),(R Z2063 u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨Z612,Z1406,Z2276,Z3574⟩,⟨(R Z750 u31 31),Z1542,Z2594,Z3773⟩⟩,⟨⟨⟨Z288,Z3964,Z288,Z288⟩,(R u18 Z1077 18),(R u34 Z1922 34),Z2971⟩,⟨⟨Z498,(R (R Z4158 u53 53) u117 117),Z498,Z498⟩,Z1277,Z2102,Z3317⟩,⟨Z634,Z1437,(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R u48 Z787 48),Z1623,Z2654,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),(R Z1769 u33 33),Z2768⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,(R u23 Z1141 23),(R Z1984 u55 55),Z3085⟩,⟨Z543,(R u82 Z1329 82),(R u98 Z2160 98),Z3452⟩,⟨Z669,(R Z1498 u125 125),(R Z2376 u112 112),Z3689⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,(R (R Z966 u81 81) u87 87),(R u34 Z1810 34),(R Z2884 u55 55)⟩,⟨⟨Z398,(R (R Z4074 u53 53) u117 117),Z398,Z398⟩,Z1200,Z2034,Z3196⟩,⟨Z565,(R u95 Z1373 95),(R u48 Z2224 48),Z3517⟩,⟨Z719,Z1525,(R u48 Z2448 48),Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3940,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1011 82),Z1882,Z2946⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1236,Z2076,(R u63 Z3235 63)⟩,⟨(R Z616 u108 108),Z1413,(R Z2297 u61 61),Z3579⟩,⟨(R u95 Z762 95),Z1548,(R (R Z2616 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨Z302,Z3970,Z302,Z302⟩,(R u18 Z1088 18),(R u98 Z1937 98),(R Z2990 u50 50)⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,(R Z1286 u81 81),(R Z2112 u97 97),Z3321⟩,⟨Z645,Z1441,(R u48 Z2332 48),Z3632⟩,⟨(R u48 Z793 48),(R Z1631 u31 31),(R Z2670 u50 50),Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,Z804,(R u98 Z1735 98),Z2681⟩,⟨⟨Z315,Z3978,Z315,Z315⟩,(R u82 Z1107 82),(R u98 Z1948 98),Z2997⟩,⟨⟨Z524,Z4167,Z524,Z524⟩,(R u18 Z1299 18),(R u34 Z2119 34),Z3328⟩,⟨Z652,Z1453,(R u48 Z2343 48),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z922 23),Z1781,Z2794⟩,⟨⟨(R Z351 u87 87),Z4055,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1182,(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59)⟩,⟨Z551,Z1341,Z2174,Z3464⟩,⟨Z698,Z1504,(R u63 (R u48 Z2385 48) 63),Z3704⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3924,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z982 18),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z404,Z4104,Z404,Z404⟩,Z1224,Z2047,(R Z3201 u61 61)⟩,⟨Z590,Z1395,(R u48 Z2235 48),Z3542⟩,⟨Z724,Z1534,(R u48 Z2459 48),Z3758⟩⟩,⟨⟨⟨Z275,Z3951,Z275,Z275⟩,(R u23 Z1037 23),(R (R Z1903 u97 97) u117 117),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1251,(R Z2088 u33 33),(R u63 Z3268 63)⟩,⟨Z621,Z1427,Z2309,Z3595⟩,⟨Z780,(R u127 (R u95 Z1595 95) 127),(R (R Z2641 u119 119) u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,Z815,Z1746,Z2691⟩,⟨⟨(R u23 Z319 23),Z4035,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u82 Z1119 82),Z1958,Z3010⟩,⟨Z530,(R u18 Z1306 18),(R u34 Z2131 34),Z3339⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),Z2361,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z935 23),Z1792,Z2859⟩,⟨⟨Z380,Z4062,Z380,Z380⟩,(R u23 Z1189 23),(R u48 Z2013 48),(R (R Z3119 u123 123) u128 128)⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),(R Z2195 u59 59),Z3489⟩,⟨Z710,Z1509,(R u63 Z2394 63),Z3719⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z998 82),(R Z1850 u108 108),Z2912⟩,⟨⟨(R u1 Z417 1),Z4111,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1228,(R Z2059 u112 112),Z3223⟩,⟨Z597,Z1401,(R u48 Z2242 48),Z3559⟩,⟨(R Z747 u31 31),Z1539,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3763⟩⟩,⟨⟨⟨Z282,Z3958,Z282,Z282⟩,(R (R (R Z1072 u81 81) u87 87) u117 117),(R u34 Z1916 34),Z2966⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1265,Z2094,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z631,Z1432,(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨(R u48 Z784 48),Z1617,(R (R Z2646 u119 119) u123 123),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u112 112),Z1764,(R Z2699 u114 114)⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,(R u23 Z1130 23),(R Z1979 u55 55),(R Z3016 u114 114)⟩,⟨Z539,(R u82 Z1323 82),(R u98 Z2148 98),Z3445⟩,⟨Z666,(R u95 Z1475 95),Z2365,Z3684⟩⟩,⟨⟨⟨Z176,Z3912,Z176,Z176⟩,Z952,Z1799,(R Z2880 u55 55)⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,Z1196,(R u48 Z2025 48),(R (R Z3123 u108 108) u128 128)⟩,⟨Z562,(R u95 Z1368 95),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3496⟩,⟨Z716,Z1514,(R u63 Z2401 63),Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3937,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1008 82),(R (R Z1875 u33 33) u53 53),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4118,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1232 u87 87),Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z613 u108 108),Z1407,Z2281,Z3575⟩,⟨Z751,Z1545,Z2598,Z3774⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3965,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),(R u34 Z1924 34),Z2977⟩,⟨⟨(R Z509 u66 66),(R (R Z4159 u53 53) u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,Z2103,Z3318⟩,⟨Z637,Z1438,Z2329,Z3618⟩,⟨(R u48 Z790 48),(R Z1628 u31 31),Z2655,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),Z1777,Z2773⟩,⟨⟨Z344,Z4049,Z344,Z344⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z1985,Z3087⟩,⟨Z545,(R u82 Z1331 82),(R u98 Z2161 98),Z3456⟩,⟨Z670,Z1500,(R Z2377 u112 112),Z3690⟩⟩,⟨⟨⟨Z187,Z3917,Z187,Z187⟩,Z970,(R u34 Z1811 34),Z2897⟩,⟨⟨Z400,Z4075,Z400,Z400⟩,Z1202,Z2040,Z3197⟩,⟨Z571,(R u95 Z1379 95),(R u48 Z2228 48),Z3521⟩,⟨Z720,Z1529,(R u48 Z2450 48),Z3741⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3944,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1012 82),Z1887,Z2947⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1239,Z2077,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z617 u108 108),Z1418,(R Z2299 u61 61),Z3582⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u23 Z308 23),Z3971,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u18 Z1089 18),(R u98 Z1938 98),(R Z2991 u50 50)⟩,⟨⟨Z517,Z4163,Z517,Z517⟩,(R Z1287 u81 81),(R Z2114 u97 97),Z3323⟩,⟨Z646,Z1442,(R u48 Z2333 48),Z3633⟩,⟨Z794,(R u95 Z1637 95),(R Z2671 u50 50),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,Z805,(R u98 Z1736 98),Z2682⟩,⟨⟨(R u23 Z316 23),Z3979,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1109 82),(R u98 Z1949 98),Z2998⟩,⟨Z525,(R u18 Z1302 18),(R u34 Z2122 34),Z3333⟩,⟨Z653,Z1455,(R u48 Z2344 48),Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z924 23),Z1789,Z2795⟩,⟨⟨Z353,Z4059,Z353,Z353⟩,(R u23 Z1184 23),(R (R Z2009 u111 111) u119 119),(R Z3096 u59 59)⟩,⟨Z554,Z1343,Z2179,Z3465⟩,⟨Z701,Z1506,(R u63 (R u48 Z2388 48) 63),Z3706⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3925,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z983 18),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,Z1225,Z2053,Z3220⟩,⟨Z592,Z1398,(R u48 Z2236 48),Z3543⟩,⟨Z726,Z1535,(R u48 Z2460 48),Z3759⟩⟩,⟨⟨⟨Z276,Z3955,Z276,Z276⟩,(R (R Z1048 u17 17) u53 53),Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1254,(R Z2089 u33 33),(R u63 Z3269 63)⟩,⟨Z622,Z1428,Z2320,Z3596⟩,⟨(R u48 Z781 48),(R u127 (R u95 Z1598 95) 127),(R (R Z2642 u119 119) u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,Z817,Z1751,Z2692⟩,⟨⟨(R u23 Z320 23),Z4038,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u82 Z1120 82),Z1959,(R Z3012 u114 114)⟩,⟨Z531,(R u82 Z1316 82),(R u34 Z2132 34),Z3341⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2362,Z3668⟩⟩,⟨⟨⟨Z172,Z3903,Z172,Z172⟩,(R u23 Z936 23),(R Z1794 u97 97),Z2872⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,(R u23 Z1190 23),(R u48 Z2016 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),(R Z2196 u59 59),Z3491⟩,⟨Z713,Z1510,(R u63 Z2396 63),Z3722⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3934,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z999 82),Z1852,Z2921⟩,⟨⟨(R u1 Z420 1),Z4112,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1229 u87 87),(R Z2061 u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨Z599,Z1403,Z2243,Z3560⟩,⟨(R Z748 u31 31),Z1540,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3764⟩⟩,⟨⟨⟨Z283,Z3959,Z283,Z283⟩,(R (R (R Z1075 u81 81) u87 87) u117 117),(R u34 Z1917 34),Z2968⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,Z1268,Z2096,(R u63 Z3273 63)⟩,⟨Z632,Z1433,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z785,Z1618,Z2647,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z890 18),Z1766,Z2753⟩,⟨⟨Z333,(R (R Z4045 u53 53) u117 117),Z333,Z333⟩,(R u23 Z1132 23),(R Z1982 u55 55),(R Z3017 u114 114)⟩,⟨Z541,(R u82 Z1325 82),(R u98 Z2151 98),Z3449⟩,⟨Z667,(R u95 Z1476 95),Z2374,Z3686⟩⟩,⟨⟨⟨Z184,(R (R Z3913 u53 53) u117 117),Z184,Z184⟩,Z963,(R u34 Z1800 34),(R Z2881 u55 55)⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,Z1197,(R u48 Z2028 48),Z3177⟩,⟨Z563,Z1370,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3500⟩,⟨Z717,Z1515,(R u63 Z2402 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3938,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1009 82),(R (R Z1877 u33 33) u53 53),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z426 1),(R (R Z4119 u53 53) u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1233 u87 87),Z2065,(R Z3228 u125 125)⟩,⟨(R Z614 u108 108),Z1411,Z2283,Z3577⟩,⟨(R u95 Z756 95),Z1546,Z2604,Z3787⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3966,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u98 Z1932 98),Z2978⟩,⟨⟨(R Z510 u66 66),(R (R Z4160 u53 53) u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1282 u81 81),Z2106,Z3319⟩,⟨Z638,Z1439,(R u48 Z2330 48),Z3619⟩,⟨Z791,(R Z1629 u31 31),Z2656,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z910 82),Z1778,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R Z347 u87 87),Z4050,(R Z347 u87 87),(R Z347 u87 87)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z1997,Z3091⟩,⟨Z546,(R u82 Z1332 82),(R u98 Z2163 98),Z3460⟩,⟨Z671,Z1501,(R Z2378 u112 112),Z3696⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z971 18),(R u34 Z1813 34),Z2898⟩,⟨⟨Z401,Z4076,Z401,Z401⟩,Z1208,Z2041,(R Z3198 u61 61)⟩,⟨Z575,(R u95 Z1384 95),(R u48 Z2229 48),Z3524⟩,⟨Z721,Z1530,(R u48 Z2453 48),Z3745⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3945,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1021,Z1893,Z2948⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1242,Z2080,(R u63 Z3265 63)⟩,⟨Z618,Z1420,(R Z2300 u61 61),Z3585⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨Z309,Z3975,Z309,Z309⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z2992⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,Z1288,(R Z2115 u97 97),Z3324⟩,⟨Z648,Z1444,Z2339,Z3635⟩,⟨(R u48 Z795 48),(R Z1658 u128 128),Z2678,Z3848⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
