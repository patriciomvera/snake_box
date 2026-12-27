import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (lf 155655) (lf 630857) (lf 130307900154029) (lf 123155772080156)) (node (lf 972865490711117960) (lf 53331750363153) (lf 9298262528114529304756) (lf 12482953274)) (node (lf 123708011454617) (lf 1558296054712647754) (lf 3326259) (lf 138553498501216)) (node (lf 106114751783085) (lf 827491) (lf 3342709) (lf 106114751783085))) (node (node (lf 40133852274697) (lf 13490512007) (lf 7584194641) (lf 119857371365406)) (node (lf 85837127663781805736280076) (lf 63228026200147) (lf 16846315739) (lf 15436611686)) (node (lf 1417385) (lf 53332555817037) (lf 3162443) (lf 138553901154406)) (node (lf 8855301943827363070096) (lf 127558852821158) (lf 3383707) (lf 8855301943827363070096))) (node (node (lf 11745222791) (lf 12175328511995280900106) (lf 1666395090623021106) (lf 1597603)) (node (lf 122606218043535) (lf 14832836821) (lf 139104597410012) (lf 16107044931)) (node (lf 7046897705) (lf 123709890928797) (lf 3539291) (lf 7046897705)) (node (lf 1458342) (lf 9150634525732254580904) (lf 126453501706256) (lf 1458342))) (node (node (lf 117108525703317) (lf 13758980237) (lf 112434528969722038816768052) (lf 102266258800686)) (node (lf 88521357631633) (lf 66526963769429) (lf 3326229) (lf 16912449622)) (node (lf 7315365933) (lf 1585320401323098192) (lf 3342697) (lf 7315365933)) (node (lf 68723570860077) (lf 129207851638955) (lf 119856968712216) (lf 68723570860077)))) (node (node (node (lf 13020446854) (lf 1745091) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 50031738724379) (lf 16174948557) (lf 1693419988130136120) (lf 128655343566906)) (node (lf 8265006124671624741008) (lf 1558295504352788506) (lf 3522875) (lf 15705350250)) (node (lf 97318524493969) (lf 1876195) (lf 3424633) (lf 97318524493969))) (node (node (lf 5033517067) (lf 5436416071) (lf 132507057856689) (lf 126454441230366)) (node (lf 990879889489084556) (lf 133605361361107) (lf 16846119099) (lf 16644571256)) (node (lf 1876141) (lf 68725987057749) (lf 3211601) (lf 138554169589866)) (node (lf 12550840499) (lf 1908841) (lf 9663963152) (lf 12550840499))) (node (node (lf 82209907429036952849072136) (lf 15772377291) (lf 138005018599603) (lf 15033720928)) (node (lf 999886538786652302) (lf 16443416725) (lf 3195139) (lf 16644595832)) (node (lf 1400875) (lf 139103053717661) (lf 3408225) (lf 1400875)) (node (lf 66524279021593) (lf 7315742795) (lf 136349106503696) (lf 66524279021593))) (node (node (lf 47830836371475) (lf 14966989003) (lf 136905641320661) (lf 11677646894)) (node (lf 106113677910169) (lf 66526963769369) (lf 3522845) (lf 126458467762266)) (node (lf 15906250925) (lf 123710025179297) (lf 3162479) (lf 15906250925)) (node (lf 1581232) (lf 1062978719843958954) (lf 126454038577176) (lf 1581232)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 925799) (lf 10603487262)) (node (lf 120407194837147) (lf 15101206673) (lf 16712106216) (lf 138550948364346)) (node (lf 811043) (lf 120410684874907) (lf 3195205) (lf 16643981413)) (node (lf 132503030849681) (lf 1892455) (lf 3187075) (lf 132503030849681))) (node (node (lf 17043571204103) (lf 14027399367) (lf 132506990739632) (lf 136350046027806)) (node (lf 1288047087694594070) (lf 5973385299) (lf 1711436585663037500) (lf 14630469699)) (node (lf 96218610196615) (lf 123709890978005) (lf 3408215) (lf 136355683172466)) (node (lf 1482805) (lf 136905372803303) (lf 12886081552) (lf 1482805))) (node (node (lf 114910844690577) (lf 7315497035) (lf 1126034063570387122) (lf 15704342563)) (node (lf 53328528793629) (lf 1540279456911376406) (lf 3326211) (lf 15033172054)) (node (lf 129204361732267) (lf 9298167940976811278492) (lf 3514795) (lf 129204361732267)) (node (lf 1414162721943142426) (lf 7181459531) (lf 10200834072) (lf 1414162721943142426))) (node (node (lf 10671546503) (lf 114362766901390) (lf 134706483601589) (lf 15369355310)) (node (lf 88521223381137) (lf 136904298930377) (lf 3490079) (lf 136354072559706)) (node (lf 97318524510375) (lf 1013431976714698912) (lf 3457393) (lf 97318524510375)) (node (lf 581699) (lf 68727060930667) (lf 136349643374616) (lf 581699)))) (node (node (node (lf 13356032135) (lf 1630279) (lf 843823) (lf 12886196254)) (node (lf 119859250954395) (lf 132506252353737) (lf 16980599019) (lf 14631305306)) (node (lf 1859747) (lf 9224371956933029609626) (lf 3342661) (lf 128658296356966)) (node (lf 132504104607913) (lf 6913024071) (lf 3416479) (lf 132504104607913))) (node (node (lf 10671497359) (lf 15638077641) (lf 64329148424243) (lf 1572899)) (node (lf 88521357615255) (lf 7852433429) (lf 1139548161054703836) (lf 15435874371)) (node (lf 11745419399) (lf 139103053766869) (lf 3359067) (lf 11745419399)) (node (lf 16443154611) (lf 136904835915945) (lf 119856431841296) (lf 16443154611))) (node (node (lf 5570224147) (lf 7315496973) (lf 68727597867123) (lf 16241680498)) (node (lf 53328528777241) (lf 53332287348809) (lf 3547567) (lf 15704342614)) (node (lf 1053937981860438178) (lf 1827035) (lf 3228003) (lf 1053937981860438178)) (node (lf 137451504287914) (lf 138004616011979) (lf 12886147096) (lf 137451504287914))) (node (node (lf 84628054252200188107210760) (lf 1712209) (lf 139104664330421) (lf 133052584837166)) (node (lf 123705863938193) (lf 1008925627771322520) (lf 3326245) (lf 128657893703776)) (node (lf 96768768688270) (lf 106993846205060452603936802) (lf 3506547) (lf 96768768688270)) (node (lf 1630403) (lf 132507057873101) (lf 102265050841116) (lf 1630403))))) (node (node (node (node (lf 9518817198302440800262) (lf 11953940565911115726914) (lf 139104396091597) (lf 15369207836)) (node (lf 1269787) (lf 62128917192721) (lf 9298276040562678857908) (lf 119859250413626)) (node (lf 123708011454609) (lf 12765561280206010400794) (lf 3359035) (lf 15435874405)) (node (lf 97318524526737) (lf 860261) (lf 3252619) (lf 97318524526737))) (node (node (lf 1006739467) (lf 15503777927) (lf 7584161873) (lf 123155906297886)) (node (lf 121506840682651) (lf 63228026216531) (lf 16846315707) (lf 15705047146)) (node (lf 1482921) (lf 68725987057755) (lf 3195211) (lf 131957099724906)) (node (lf 1466419) (lf 1044962122311188646) (lf 83572547584016) (lf 1466419))) (node (node (lf 11745353871) (lf 14698520779) (lf 138005152948403) (lf 704547)) (node (lf 999887088878043286) (lf 16443449557) (lf 2056415) (lf 16107724912)) (node (lf 11879653543) (lf 139103322218701) (lf 3244381) (lf 11879653543)) (node (lf 1458326) (lf 9150666052578913616040) (lf 128652524994576) (lf 1458326))) (node (node (lf 116560313385109) (lf 14832771277) (lf 112434676543674628493180980) (lf 12886327342)) (node (lf 106113677910173) (lf 53332287332377) (lf 3424537) (lf 123159932829786)) (node (lf 11879686315) (lf 1585320401323098144) (lf 3178861) (lf 11879686315)) (node (lf 68723570860061) (lf 138004481532075) (lf 123155503644696) (lf 68723570860061)))) (node (node (node (lf 1543626759) (lf 1679561) (lf 9298226494919463764140) (lf 133051376877596)) (node (lf 50029859659795) (lf 15101206729) (lf 1693419987324829752) (lf 131953878499386)) (node (lf 1335331) (lf 122610379350227) (lf 3350935) (lf 16107044965)) (node (lf 132503030849705) (lf 1908965) (lf 3449251) (lf 132503030849705))) (node (node (lf 112161729937549) (lf 7047028807) (lf 132507057660081) (lf 128653464518686)) (node (lf 990878240020267148) (lf 119860996235458) (lf 9298289549712696230074) (lf 16913006716)) (node (lf 1876149) (lf 68725987057741) (lf 3244369) (lf 133057014022256)) (node (lf 16308936883) (lf 66528037642343) (lf 10939924496) (lf 16308936883))) (node (node (lf 114908697059465) (lf 1053962173263995074) (lf 133605898215603) (lf 1876131)) (node (lf 1318945) (lf 1540279456911474758) (lf 3227907) (lf 16912449603)) (node (lf 58827831894059) (lf 139103053652125) (lf 3440993) (lf 58827831894059)) (node (lf 33539064487963) (lf 7315742763) (lf 138548129792016) (lf 33539064487963))) (node (node (lf 47830836371463) (lf 14027382927) (lf 136905641320629) (lf 119858445107246)) (node (lf 123705863954585) (lf 136904298930389) (lf 3359007) (lf 128657491050586)) (node (lf 1433647) (lf 123709622460577) (lf 3211631) (lf 1433647)) (node (lf 1581216) (lf 1126029664986939562) (lf 128653061865496) (lf 1581216)))) (node (node (node (lf 13355835527) (lf 1876173) (lf 925743) (lf 10940039198)) (node (lf 120409073885339) (lf 16174948497) (lf 16712106200) (lf 1572931)) (node (lf 1368227) (lf 138003407855771) (lf 3227973) (lf 16644874360)) (node (lf 106114751766673) (lf 7047274595) (lf 3219847) (lf 106114751766673))) (node (node (lf 25840603766799) (lf 14564270279) (lf 132506990543024) (lf 138549069316126)) (node (lf 1288047087694594062) (lf 6241820755) (lf 1711436585662906428) (lf 14631329882)) (node (lf 11342766215) (lf 123709890977997) (lf 3424599) (lf 138554706460786)) (node (lf 7852171315) (lf 132506789404873) (lf 9664225296) (lf 7852171315))) (node (node (lf 1543675923) (lf 6241787981) (lf 1099011914909499570) (lf 15704809578)) (node (lf 18144022437905) (lf 1540278906820018198) (lf 3350935) (lf 827478)) (node (lf 129205167038635) (lf 9298154428528259072156) (lf 3539297) (lf 129205167038635)) (node (lf 102816351084699) (lf 7181262891) (lf 10939990040) (lf 102816351084699))) (node (node (lf 86871620378758) (lf 122059750981774) (lf 139104933028053) (lf 126455514972206)) (node (lf 106113677893785) (lf 123709622395033) (lf 3522847) (lf 138553095848026)) (node (lf 97318524510351) (lf 1013431976446263456) (lf 3359091) (lf 97318524510351)) (node (lf 614467) (lf 68727060930637) (lf 138548666662936) (lf 614467)))) (node (node (node (lf 7305658333200028598407) (lf 56630687899719) (lf 1648379043383132206) (lf 10603749406)) (node (lf 1286173) (lf 8855446076609772716176) (lf 16980599003) (lf 15033958496)) (node (lf 10773348927599370633250) (lf 9224371956382669815962) (lf 3162439) (lf 131956831289446)) (node (lf 132504104607889) (lf 128108608643271) (lf 3441021) (lf 132504104607889))) (node (node (lf 11745239183) (lf 15638143177) (lf 1666395641519816786) (lf 1573027)) (node (lf 122606352326811) (lf 14564368595) (lf 139105000128748) (lf 15436636262)) (node (lf 15503581351) (lf 139103053766861) (lf 3391835) (lf 15503581351)) (node (lf 16443154581) (lf 136905372803273) (lf 123154966773776) (lf 16443154581))) (node (node (lf 5570453523) (lf 14027432139) (lf 68727329415253) (lf 16643981347)) (node (lf 53328528777233) (lf 66526963769431) (lf 3383707) (lf 16107044950)) (node (lf 1053944578930204834) (lf 14967070879) (lf 3309923) (lf 1053944578930204834)) (node (lf 137451504287898) (lf 130307900137643) (lf 10201096216) (lf 137451504287898))) (node (node (lf 119307817394327) (lf 62128917192781) (lf 9298276040563618513108) (lf 136351119769646)) (node (lf 123708011454621) (lf 1117012018828214424) (lf 3244331) (lf 131956428636256)) (node (lf 96768768655502) (lf 133606435250403) (lf 3539315) (lf 96768768655502)) (node (lf 1663171) (lf 132507057873069) (lf 12886179868) (lf 1663171))))) (node (node (node (node (lf 1335431) (lf 1646787) (lf 139104396091565) (lf 126454307012636)) (node (lf 32437673631771) (lf 12396716465226405969936) (lf 2039929) (lf 123157785346106)) (node (lf 8264866511433774596240) (lf 1558296054712647706) (lf 3391803) (lf 15436914790)) (node (lf 132503030849709) (lf 893029) (lf 3375481) (lf 132503030849709))) (node (node (lf 5033287691) (lf 1035937878814244998) (lf 13577312604388730732592) (lf 10604027934)) (node (lf 720662262378037388) (lf 50033618214931) (lf 16846250203) (lf 16107700336)) (node (lf 1876137) (lf 53332555816989) (lf 3244363) (lf 133056611369066)) (node (lf 11289668610479358230546) (lf 127558852591782) (lf 85771570872336) (lf 11289668610479358230546))) (node (node (lf 783713206245908614) (lf 15772262603) (lf 134706483716307) (lf 1335382)) (node (lf 999887088878043278) (lf 16443482325) (lf 2048222) (lf 16241942642)) (node (lf 15637749927) (lf 123709890863261) (lf 3318163) (lf 15637749927)) (node (lf 1360022) (lf 1925227) (lf 131951059927056) (lf 1360022))) (node (node (lf 1237015) (lf 15906513101) (lf 112434676557187076642734132) (lf 11677491246)) (node (lf 123705863954589) (lf 66526963769417) (lf 3391773) (lf 14630559834)) (node (lf 11611234445) (lf 1585320401323032608) (lf 3244397) (lf 11611234445)) (node (lf 68723570810909) (lf 1126029664987136202) (lf 10201374744) (lf 68723570810909)))) (node (node (node (lf 4764917767) (lf 1745097) (lf 9298240007367613317292) (lf 136349911810076)) (node (lf 50029859659787) (lf 16174948553) (lf 136905641238745) (lf 133053390143546)) (node (lf 352291) (lf 122610379350171) (lf 3547567) (lf 16108003440)) (node (lf 106114751783057) (lf 1941733) (lf 3506553) (lf 106114751783057))) (node (node (lf 1171471) (lf 5973352521) (lf 132506789224625) (lf 131951999451166)) (node (lf 1302559) (lf 133055135768770) (lf 2072701) (lf 704579)) (node (lf 1026919682631073954) (lf 68725987057693) (lf 3162451) (lf 136355548954736)) (node (lf 16308986035) (lf 66528037642313) (lf 95667175669776) (lf 16308986035))) (node (node (lf 97317584773263) (lf 1679437) (lf 1126034063570518226) (lf 15435874339)) (node (lf 18144022470681) (lf 12617969311018801217558) (lf 3260675) (lf 16913031292)) (node (lf 90068884478223274941366282) (lf 8265136760400524181660) (lf 3473761) (lf 90068884478223274941366282)) (node (lf 1414163272303001626) (lf 59930565173323) (lf 85772107743256) (lf 1414163272303001626))) (node (node (lf 10671562903) (lf 13624729743) (lf 139104664576213) (lf 123156980039726)) (node (lf 106113677910161) (lf 123709622493337) (lf 3408159) (lf 131956025983066)) (node (lf 3288719403) (lf 1013431976714764496) (lf 3244399) (lf 3288719403)) (node (lf 12953452704) (lf 1126029114627145898) (lf 131951596797976) (lf 12953452704)))) (node (node (node (lf 11208417415) (lf 1876181) (lf 876647) (lf 95668115193886)) (node (lf 120409073901723) (lf 132506252353741) (lf 16712007896) (lf 1597632)) (node (lf 1400995) (lf 9224371956933029675210) (lf 3260741) (lf 16912449637)) (node (lf 132504104607917) (lf 57731273482311) (lf 3375485) (lf 132504104607917))) (node (node (lf 9961448974183116652550) (lf 15638012103) (lf 132506722107568) (lf 11677319203)) (node (lf 1288047087694561294) (lf 5704933397) (lf 1711436585126035516) (lf 15033983072)) (node (lf 15503532199) (lf 139103322218715) (lf 3490135) (lf 138555109113976)) (node (lf 7852204085) (lf 132506789404841) (lf 13087408144) (lf 7852204085))) (node (node (lf 3422724115) (lf 7315529805) (lf 1126033512673722546) (lf 16107044899)) (node (lf 53328528793625) (lf 1777753) (lf 3482023) (lf 1876054)) (node (lf 129205167055019) (lf 15101321435) (lf 3162467) (lf 129205167055019)) (node (lf 138001260109979) (lf 138004616012003) (lf 95667712540696) (lf 138001260109979))) (node (node (lf 1253401) (lf 122059750949006) (lf 139104933028021) (lf 128654538260526)) (node (lf 123705863938201) (lf 136904298930329) (lf 3178789) (lf 15369764960)) (node (lf 97318524477583) (lf 1859683) (lf 3391859) (lf 97318524477583)) (node (lf 680003) (lf 110016382146554406048989228) (lf 86871887822876) (lf 680003)))) (node (node (node (lf 13745036271623) (lf 12027736542807803314182) (lf 1974385) (lf 13087522846)) (node (lf 33537319477275) (lf 1728595) (lf 16980598971) (lf 1572965)) (node (lf 1417379) (lf 1810525) (lf 3211591) (lf 133056342933606)) (node (lf 7084346957107568115856) (lf 128108608413863) (lf 3506557) (lf 7084346957107568115856))) (node (node (lf 96217938911367) (lf 1663051) (lf 1666395641519816754) (lf 1597475)) (node (lf 88521357582479) (lf 14832804051) (lf 139105000128732) (lf 15704342595)) (node (lf 15503515783) (lf 139103053766813) (lf 3440987) (lf 15503515783)) (node (lf 134152566751380) (lf 136905372803241) (lf 9664503824) (lf 134152566751380))) (node (node (lf 1220629) (lf 14832738507) (lf 68727329415221) (lf 16644333688)) (node (lf 53328528744465) (lf 53332287348761) (lf 3244303) (lf 16241279062)) (node (lf 4094009387) (lf 1826975) (lf 3211625) (lf 4094009387)) (node (lf 137451504222362) (lf 138004481728715) (lf 13087473688) (lf 137451504222362))) (node (node (lf 119307817394325) (lf 53331750395921) (lf 9298276040563618513076) (lf 138550143057966)) (node (lf 106113677861009) (lf 1794139) (lf 3277107) (lf 133055940280416)) (node (lf 96218677297294) (lf 8929260084949279064226) (lf 3277173) (lf 96218677297294)) (node (lf 1728707) (lf 139104127639757) (lf 10469687324) (lf 1728707))))) (node (node (node (node (lf 1597575) (lf 1679555) (lf 132507057627309) (lf 128653330300956)) (node (lf 50029859676187) (lf 15101206733) (lf 1693419988130267224) (lf 126456320278586)) (node (lf 8265006124671624773776) (lf 1558296054712582170) (lf 3506491) (lf 15704342629)) (node (lf 106114751783081) (lf 958565) (lf 3408249) (lf 106114751783081))) (node (node (lf 5033385995) (lf 1646665) (lf 132507057856721) (lf 15369224222)) (node (lf 990879889489084564) (lf 102158438002440724053245970) (lf 16846250171) (lf 16241918066)) (node (lf 1482925) (lf 68725718605853) (lf 3342667) (lf 136355146301546)) (node (lf 11289920812058490978322) (lf 127008761233574) (lf 86871082516496) (lf 11289920812058490978322))) (node (node (lf 1187857) (lf 129207314784459) (lf 134706483716275) (lf 14631067738)) (node (lf 999887088878010510) (lf 14832803989) (lf 3162371) (lf 16643981379)) (node (lf 15637815465) (lf 139103322218653) (lf 3375457) (lf 15637815465)) (node (lf 11946737814) (lf 7315742819) (lf 133050571571216) (lf 11946737814))) (node (node (lf 47830836387863) (lf 15906611405) (lf 139104933028083) (lf 13087653934)) (node (lf 88521357598865) (lf 53332287234073) (lf 3490077) (lf 15369715802)) (node (lf 15906218155) (lf 1585320401054597152) (lf 3309933) (lf 15906218155)) (node (lf 68723570745373) (lf 1126029664987136170) (lf 15369175064) (lf 68723570745373)))) (node (node (node (lf 10134610055) (lf 1876169) (lf 925803) (lf 138548935098396)) (node (lf 50031738740763) (lf 16175079633) (lf 136905574121688) (lf 136351925076026)) (node (lf 417827) (lf 138003542139083) (lf 3178821) (lf 16242221170)) (node (lf 132504104607919) (lf 2007269) (lf 3539321) (lf 132504104607919))) (node (node (lf 17043571204107) (lf 7047094345) (lf 132506990739664) (lf 133051511095326)) (node (lf 18144022454295) (lf 1744981) (lf 1711436585663037532) (lf 1597526)) (node (lf 11745435815) (lf 105181121517887267174711324) (lf 3359063) (lf 138554572243056)) (node (lf 1089973376486105250) (lf 108807456308923179341512744) (lf 102264245534736) (lf 1089973376486105250))) (node (node (lf 114909770817673) (lf 5436448843) (lf 1126034063570518194) (lf 15436374118)) (node (lf 18144022470673) (lf 1540279456911474710) (lf 3293443) (lf 14630469718)) (node (lf 102816082665643) (lf 9298167940976811344028) (lf 3490145) (lf 102816082665643)) (node (lf 1414163272302936090) (lf 59930564976683) (lf 86871619387416) (lf 1414163272302936090))) (node (node (lf 10268893319) (lf 122059750981830) (lf 139104664576181) (lf 11677769774)) (node (lf 123708011454623) (lf 136903762026649) (lf 3440927) (lf 133055537627226)) (node (lf 3154468879) (lf 1013431976714764448) (lf 3285391) (lf 3154468879)) (node (lf 1597507) (lf 1941613) (lf 133051108442136) (lf 1597507)))) (node (node (node (lf 13355901063) (lf 1026937276964864194) (lf 876591) (lf 102265185058846)) (node (lf 119857371906203) (lf 123709085556881) (lf 16980599027) (lf 1572950)) (node (lf 1466531) (lf 8191345281055680184474) (lf 3293509) (lf 16913309820)) (node (lf 106114751733905) (lf 7047274567) (lf 3391869) (lf 106114751733905))) (node (node (lf 9731956871) (lf 14564335817) (lf 1990771) (lf 11678277678)) (node (lf 1288046537603203086) (lf 7852466261) (lf 139104664527069) (lf 1876163)) (node (lf 127004935774343) (lf 123709890977949) (lf 3539287) (lf 127004935774343)) (node (lf 7852236853) (lf 136904835915977) (lf 9664380944) (lf 7852236853))) (node (node (lf 1812127763) (lf 5436448781) (lf 2007157) (lf 16107462768)) (node (lf 53328528793617) (lf 53332287348821) (lf 3514795) (lf 15435874390)) (node (lf 837765199746654370) (lf 1843423) (lf 3195235) (lf 837765199746654370)) (node (lf 102816283967642) (lf 130307900334251) (lf 102264782405656) (lf 102816283967642))) (node (node (lf 84628054144109948558278664) (lf 122059348295822) (lf 136905641074869) (lf 131953073193006)) (node (lf 106113677893777) (lf 136903761928345) (lf 3227941) (lf 126458870415456)) (node (lf 96768768688294) (lf 63229100089443) (lf 3424627) (lf 96768768688294)) (node (lf 811075) (lf 139104396091627) (lf 95667980976156) (lf 811075)))) (node (node (node (lf 22541666230281) (lf 15503794375) (lf 7584194665) (lf 10603905054)) (node (lf 85837127663781805736280084) (lf 50033618231379) (lf 16846315755) (lf 1876160)) (node (lf 1482915) (lf 53332555817045) (lf 3342663) (lf 136354877866086)) (node (lf 8855234388183685070992) (lf 127558852821190) (lf 3539325) (lf 8855234388183685070992))) (node (node (lf 10671480967) (lf 58829979607051) (lf 1666395641519685682) (lf 1335363)) (node (lf 122606352326807) (lf 16443416787) (lf 139105000063196) (lf 15705071722)) (node (lf 8486285992611741450374) (lf 139103322218709) (lf 3490139) (lf 8486285992611741450374)) (node (lf 12013854871) (lf 8855486620552901755048) (lf 15369109520) (lf 12013854871))) (node (node (lf 10182981059645553156114) (lf 15906480331) (lf 68727597867061) (lf 16912769148)) (node (lf 88521357631641) (lf 66526426882073) (lf 3522833) (lf 16643981398)) (node (lf 3020251149) (lf 1843297) (lf 3309929) (lf 3020251149)) (node (lf 68723570860085) (lf 138004481728683) (lf 10201251864) (lf 68723570860085))) (node (node (lf 972865490711134356) (lf 62128917192777) (lf 9150688575524852891828) (lf 12886425658)) (node (lf 123705863905425) (lf 51133398278219) (lf 3309875) (lf 136354475212896)) (node (lf 1450033) (lf 8929278099347788546210) (lf 3309941) (lf 1450033)) (node (lf 1859779) (lf 139104127639725) (lf 119857237147676) (lf 1859779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ca39bc237042d 0x19ca39cc2770462 0x19da39dc71b0826 0x1cee39d84110832) (w 0x17b239ec5a109d5 0x1cfe39686fb05d2 0x16223a0c08303b5 0xdec1cf47438b16)) (q (w 0x1d1e2c5854a8e8b 0xeac24347498b12 0x1d3639e85468e97 0x151c281c5a10a05) (w 0x1c6c14185c08e9f 0x1d4e12483148ea3 0x1cda3aac1450785 0x13ca3abc27504b6))) (q (q (w 0x5540be475989b2 0x1d760d681c28eb7 0x1d7e03781390389 0x70a3b0c44507c9) (w 0x7fc1f2476380ca 0x105438d476583f6 0x23c059471b881e 0x1d5e3ab82768ecf)) (q (w 0x12c23b4c1170011 0x1a6a22fc45f03be 0x10ba07ac0f301ea 0xec4218476b87ee) (w 0x1dbe09d83a08edb 0x1dc62cb85990a91 0x223b9c0430189 0x16523bac6af0c8a)))) (q (q (q (w 0x15442a744db89b6 0x1de626d84ea8eef 0x14e23bdc74d06c9 0x1df62a385398b42) (w 0x13b4282c5990a09 0x1acc32380088eff 0x1e0629c85948c8f 0x18ee34a863b0011)) (q (w 0x192632486b50011 0x1e0e199828b042d 0xd0e1a1833f042d 0x126c19d82430631) (w 0x1e1e14382168f0b 0x192e10b864b0011 0x12e23c4c1a30399 0x14ca3c5c38d071e))) (q (q (w 0x1e3e277878d8b16 0x1684297479185a2 0x1e5609d81c68f27 0x151a19dc33b042d) (w 0x16642cb47978f26 0x135e26b84f08f33 0x4b2278c1450259 0x80a322c6d50c8a)) (q (w 0xe3c25d479b8a1e 0x197c096479d871a 0x10641d7465f8e2e 0x134c27c479f8826) (w 0x119c24944d38236 0x7a40b181d889f3 0xe3c23584f08f43 0x13c60898493092a))))) (q (q (q (q (w 0x1e8e021835d0191 0x13123d2c18f03d1 0xd5c26247a78936 0x1eae2cc853a8f53) (w 0x1ebe18287ad8a62 0x1ec639083b10e5d 0x1ece33e818f0e5d 0x1ed636d83b10dad)) (q (w 0x9d23dbc10103d5 0x7e411247b9808a 0x7ec12e82168f77 0x2d23dec37104de) (w 0x185433487918f22 0x1aec20886c28f7f 0x1f0e14387bc8f83 0x1f16316840f0c55))) (q (q (w 0x5f23e3c13b0749 0x187400447c98276 0x7e40ff83a68f97 0x18dc33380088f9b) (w 0x180404386e28f9f 0xe241c7844c8fa3 0x4fe089813e8fa7 0x1f5620a84110e45)) (q (w 0x1f5e0dc8443035d 0x1f66097818702f5 0x1a1c31480850c09 0x1f760d481d88fb7) (w 0x1f7e1c5838f0921 0x1f8611b823b0869 0x9dc11b825b0535 0x13542b847e384ea)))) (q (q (q (w 0x1c8c20b867689ab 0x104c20786748ae3 0xb6c33d45718ae2 0x105c37c47e58cd2) (w 0x1b8a3f4c66d0fcf 0x1fae3008701064e 0x1fb610682110535 0x1fbe0f1814b039d)) (q (w 0x15ca2bbc58b0aed 0x136c2b947f18b42 0x15ce13c827489b7 0xa243f9c38d0815) (w 0x161a3fac4350862 0x164426347f78f32 0x1fee22c86308ff3 0x18ca2bac5990ae9))) (q (q (w 0x8c43dd47fb8ff6 0x1ffe00b82748ffb 0x9ca400c13902f9 0x56a3fec2770ffa) (w 0x6640f4415b82c6 0x201614682169007 0xdf226cc4d90a11 0x31a1bec1190712)) (q (w 0xcb42574509807e 0x20261248276900f 0x12e2405c3f707cd 0xb141a6480d88ae) (w 0x20461fb84b8901f 0xc5419cc3390675 0x204e22b84bc8677 0x50c0bc4815863a)))))) (q (q (q (q (q (w 0x20661d9842e902f 0x12fa40dc3ef085d 0x1644296481d858a 0x1644290452d8a1e) (w 0x1e0e1988782903f 0x1f3a410c28f06d9 0x22411c03f0086 0x68c0e148258032)) (q (w 0x20a625f86aa904f 0x85a415c3110191 0x10c139482d8582 0x10cc0a383c0905f) (w 0xbc410b4831885e 0x20d615e82169067 0x1e1a41bc2230011 0x10c13b428b8516))) (q (q (w 0x20e6147826e8f0f 0x2241dc4a707c9 0x143a2e9c5dd0ba6 0x1fe610180030ff2) (w 0xdba14cc299042d 0x12e241ec37304c6 0x2242fe483f8586 0x8441a848418d9e)) (q (w 0xa0c1b3434f869e 0x210e124826e86a3 0x12f2422c2dd06c5 0x1d341b14847866a) (w 0x2c2425c0b11093 0x6b422a484d80ce 0x1664276484f8946 0x7c0e4807890a3)))) (q (q (q (w 0x21343bf81ce803f 0x99c2054079810a 0xea422b84868817 0x20e23bfc39f089a) (w 0xec421a483986ae 0xb443cb836690a7 0x215e04780b090ab 0x14ea42cc0f303d5)) (q (w 0xc1c42b853b90a2 0x103c1424851811e 0x14a400182410062 0x16442c984c70a42) (w 0x94101850f0a22 0xbb410b4031849e 0xbac41944c785e6 0xa5614a82988a1f))) (q (q (w 0x10d421781690815 0x102e3a683668533 0x1312290c0850161 0x125c25c45298946) (w 0x216e19183069067 0x1ee240bc81702f9 0xd8a42ec2750022 0x15e23bec3050efa)) (q (w 0x14fe29f843b0aa2 0x904268850b0a4d 0x6b433045278006 0x4b41fd83c290bf) (w 0x1982430c47108d2 0xfdc33e486383b6 0x14cc3a3836290cb 0xb3c3c780b48a67))))) (q (q (q (q (w 0x102e20580b08e8f 0x4d43c7c3b50741 0x21a60cb81ec90cf 0xd8c19188650e75) (w 0x215c27585a10a8e 0x6b4275c6150cc2 0x19ac30a806701aa 0x19b42ea835906ba)) (q (w 0x124c16a850f05de 0x19c423484510cd2 0x2196108849f0cce 0x213c0d683d703b1) (w 0x19403f484f893e 0x32c06a82d10baa 0x14c42438363072e 0x165c2cc85870a92))) (q (q (w 0xb2433e8323095e 0xe5e22b82c308da 0x1cea2cbc1330389 0x1942cb812d07f6) (w 0x13ae338863709d6 0x32c435c1eb0cc5 0x11440d584eb10db 0xfbc24f884f072e)) (q (w 0x1f9430a866b0ce6 0xd741ab86690cda 0x80a1cbc67b06b2 0x21941cb44eb8a32) (w 0x4dc3c743978f9e 0xe8228cc12d081a 0x484430839f0032 0x1134238846d0a32)))) (q (q (q (w 0xe5c108849f06f6 0xe5e33886370f9e 0x14d228cc427091d 0x127c26245358aa2) (w 0x9ba1cbc3970f1f 0x732009c2730026 0xa3c009484f83c6 0x219609a83a090c3)) (q (w 0x89613780130449 0x18dc437c0130011 0xfe439d48718cce 0x19c43338397042e) (w 0x21d6077866290e7 0x7040e18015027d 0x21e6075861490ef 0x120c432c3b910c9))) (q (q (w 0x113422a81b9025a 0xff4200887306f6 0x19c431b8397042e 0x17da1cbc49f0cce) (w 0x32c041809d014e 0x29e0808662813b 0x19821fec8790ba9 0xd5c33648738eba)) (q (w 0x21ee0cd81ec90f3 0x35c43ec6630b5a 0x1e34167487f8196 0xafc15d84929103) (w 0x199c39d83f9042e 0x1d72441c3970ce2 0x14bc167875d80ca 0x23c2a386610b42))))))) (q (q (q (q (q (q (w 0x220c3f2877d06c6 0x1854336887f0646 0x1e3c14e835d06ae 0xfdc33e82a90cd6) (w 0x1cec1fc82170cd2 0x220e1cb86710cce 0x4b2442c3b90929 0xafc23582170802)) (q (w 0xaac15d88850926 0x199c338863705fa 0x113a443c883072e 0x4b4444c46b0356) (w 0xaa410b840110ca 0x127c33386710c6e 0x1006441837b072e 0x100620088870cd5))) (q (q (w 0xaaa289c5130405 0x21961cb866705fa 0xe82443c3590cd5 0x4841e1839f104a) (w 0x222e0d5812c904b 0x2409b8223074d 0x209415f844f1116 0xdec200839710ca)) (q (w 0x19c4333849f1106 0x1d541d341378c6e 0x9944374401873e 0xd64154821704be) (w 0x199c31b81370cd6 0x123a09bc671072e 0x3400142658762 0x14bc26582cb059e)))) (q (q (q (w 0x22c2b685a10b06 0x1df420d8547011a 0xc8c3f2887f06c6 0xd741ab86150cda) (w 0x19ac33482650f1e 0x85c15482bb057e 0x10741fb83f90cfa 0x19c431a8665026e)) (q (w 0xe5c14e83c50cce 0x20ca09bc8830722 0x23c0e8439788ce 0x198a2b6c6610a5f) (w 0x3442ea85f710b2 0xccc18a45a181aa 0x5141df4247848e 0x11ac0d584508eab))) (q (q (w 0x20ce22b84ae904b 0x219625784570921 0x21be168879706c1 0x80a441c4670975) (w 0x6e424145178a2e 0x121a241c44d08aa 0xa2441847498e92 0x58c412812c9117)) (q (w 0xfac2178433077a 0x1cec24f82450512 0x19c409b8667042e 0x85c09b888b0c6e) (w 0x222e39d86710cce 0x16b2296c52d0405 0x223606b86630336 0x6b427988570cc1))))) (q (q (q (q (w 0x3541b185530a1a 0xb5417785d500ce 0xc8c1ae86150926 0x127c445846908a2) (w 0x1e3c43c86690f1e 0xe5c160849289e7 0x11a409b84f30cfa 0x13ce3c788871116)) (q (w 0xd8c42d809d0965 0xc8c2a5853d0b36 0x68c0d6856c813b 0xd9c2a785510a0e) (w 0xfac2d6814901ae 0x20c413c82690526 0x185433687e50e76 0xd641ae83570cd6))) (q (q (w 0x1e3c24f867108a2 0xf922b6c13709e6 0x50c0e04879847a 0x10c40b1812d110f) (w 0x15442c684870752 0xfac1f2854f088e 0x20c413c826906c2 0xd6433583230e76)) (q (w 0x19f41ab866d0fca 0x15b422b847108da 0x1e3c24f86710c6e 0x4dc44584f30cf6) (w 0xdc4160837288e3 0x11a441b840089e7 0xd5c410454f889a 0xb0c162854f0adb)))) (q (q (q (w 0x113433386710c6e 0x208612282168a9f 0xf9433386710a9e 0x4dc24f847106f6) (w 0x222e1d484868a9f 0x162c2c488370efd 0x199c31b87e5013a 0x19ac33d844d08ae)) (q (w 0xb14234867d0492 0x8f4226846d0592 0x127c09b837b07ca 0x20842a7866d08e2) (w 0xdec1f286670ce2 0x27609b849f08e2 0x702238c3b1085d 0x1ea22a7c1c3002a))) (q (q (w 0x7fc1be4589893e 0x6be08b81ae86fb 0xaaa23dc38f08f5 0xe3c23f42ab83fa) (w 0x12061c7848088ff 0x55a1bfc11906fd 0x4540ac4157822a 0xab60fe82ac82b3)) (q (w 0x92a23ec38f08f9 0xe34204424b83f6 0xefe1c583be8813 0x10321e1c38b0785) (w 0xe2c1e0440d871a 0x18de1ac87848783 0x20ba08bc1170fad 0x4540ad477f86ba)))))) (q (q (q (q (q (w 0x1e161ae878682b7 0xeba086c10d0299 0xe1c231414d8706 0x9060f98240875f) (w 0x1182231c38708c9 0x43c0d34461870e 0x43e08781a4834f 0xa9a0d2c38507e9)) (q (w 0x7c410e42a783ea 0x4460888378843b 0x211a1bcc3830f3d 0xd5c43043858936) (w 0x1196037859687eb 0x149a2cbc3590ea5 0x184c3e5452783e6 0x47608e80088c27))) (q (q (w 0x1f0a3a9c3570f79 0x125c25e47878416 0x133e26780028f3f 0xa268c4d10005) (w 0x132c00144c98992 0xe26680028997 0x46a266c4f50235 0x1444101411b89ee)) (q (w 0x80e28a820289eb 0x106a27bc56b0835 0x1664272441b8ad2 0x138e2c584e289cb) (w 0x137a273c55109cd 0x143427444df8a1a 0x14362c8855489d3 0x106a288c5910a35)))) (q (q (q (w 0x164c2ab441b8b22 0x146e2c985228a2b 0x13d2264c5930991 0x160c2ac44f58b26) (w 0x132e2c184ca8a47 0x144a08dc5830235 0x15bc00145138b06 0x80e2b782028007)) (q (w 0x145a267c545099d 0x142c27045178a8a 0x1406285850089c3 0x22268c50b09a1) (w 0x47c00441138226 0x46608c8008823f 0x22085c10b0011 0x18fc0044115822a))) (q (q (w 0x151632780088a17 0x222a8c6590011 0x197400445558cae 0x156632980088aaf) (w 0x4b2004c5ab0011 0x19040964005800a 0xe040fb8110825b 0x7de1c4837e8223)) (q (w 0x42a08cc1ff0231 0x7bc285410b8c7a 0x4b635b812c83df 0x15121bfc4a50b2d) (w 0x1b142a843818d76 0x151636185548a17 0x15622a8c6c90aad 0x16d400445558d7e))))) (q (q (q (q (w 0x1e606680788013 0x2722abc2130f0d 0x86413745598556 0x88c09e83a68ad3) (w 0x4841e084348ad7 0x19d21e0c7f302d2 0x19cc2c4856f882a 0x162e044884e8b07)) (q (w 0x13122c8c4970989 0x440e345938942 0x166600287688b2f 0x198a2d5c08f1099) (w 0x105433945b581f6 0x18fe04b81da8c7b 0xbea320c53b0165 0x90c112464f814e))) (q (q (w 0x113c15f84548ca7 0x195e125826e857f 0x10bc21a81690fe5 0x197603484d08cb3) (w 0x22425a8781060d 0x214235dc1e3064e 0x18542ea832700ce 0x3ec07781010bee)) (q (w 0xf2425a46c58196 0x68c0e685030b2a 0x20e432c839b08a6 0x19d411e8571051e) (w 0x78c15e82c5063a 0xd042fb80890cfa 0x1e1e362866288a7 0xfc433b828f06e6)))) (q (q (q (w 0x17dc33484530d76 0x114e33e86750682 0x21343bcc7790969 0x17540f183270112) (w 0x3bc08085f70c2a 0x19a43dec0cb01f6 0x15b433b83f10cc6 0x19f433a845306de)) (q (w 0x1f0e11187ce88a7 0x1ef23e5c5890ae1 0xdc433186c50792 0xb0433487cb051e) (w 0x160c2c4867508a6 0x19f43338671042e 0x19ac2518661092e 0x114e1ab84c50942))) (q (q (w 0x1c43e5c13d0389 0xa5c07c83708faf 0x16d41b84297868a 0x208600287ce8fe7) (w 0xc22417c29d08a1 0x21c42648378106 0x3ec2ea85f7108f 0x1e2427c0cb0202)) (q (w 0x78c33487bd079e 0x4042ea80ef0c2a 0x1ef436286688f7b 0xd142fb866303d6) (w 0x19f42c4867508a6 0x1ea42518661092e 0xa1e14384528d8b 0xdb422982110c9d)))))))) (q (q (q (q (q (q (q (w 0x1ea4261828706e2 0x1e1c33446c58d8a 0x2cc1e787788f0f 0xf3e0f180cd00f2) (w 0x185214cc3b10531 0xb41e787799046 0x1aec3dec08904e6 0x17dc14c867707e2)) (q (w 0x9741a285d50cd2 0x20f41b882f5063a 0x1aee33e86750ce2 0x1d643de80b307f9) (w 0x78c1f884b50b3e 0xa642fb86770112 0x19f4338831d068a 0xb433486bb0196))) (q (q (w 0xa6611e867504e6 0xf3c2fb82970089 0x13bc3c682cd05fe 0x185404780670166) (w 0x175401686690196 0xdb416a82f510ea 0x9bc00982190532 0x19f433a823d04e6)) (q (w 0xa1c35d87870d76 0x128c33e86610d8a 0x16243d484c3092e 0x2202143c4530b06) (w 0x1f3a14cc4ef05be 0x4f403942cd827a 0x9ca17fc1c30382 0xd5426243cf8486)))) (q (q (q (w 0xa1e143866b0942 0xfc621d84db095d 0xb3a1fec7810609 0xb7c03383050f5a) (w 0xa8c33444538546 0x160e29d830489b7 0x18542ea8087109a 0x162606580ef0202)) (q (w 0x78c04483fd0965 0x1984253857087fb 0x116415183fd0d77 0x19a414386790cf6) (w 0x19ac1a085f7063a 0xcfc33e87a90662 0x1b163338671042e 0xc0421d83cd095d))) (q (q (w 0x14e43f883cd8f32 0x161e22c85850b0e 0x121c16f80a70ba9 0xdcc32c83a90b0e) (w 0x19842538675051e 0xc7433482a307fa 0x19ac1a085f70582 0x11643d484c30662)) (q (w 0x19f414386790cf6 0x199c3388217067e 0x162433140a78d8a 0xcfe3dd82748663) (w 0xb041628493014d 0x29e3338671042e 0x12cc2c584390609 0x9dc10c82d28683))))) (q (q (q (q (w 0x161e41180c48873 0xfb42c4c1670819 0x19c14c46c587ca 0x3bc30a82a3109e) (w 0x1d8a14cc1010baa 0x1e0621f82cf0346 0x10ea3c3c2990cc5 0x34c3a347ad88ae)) (q (w 0x159a3dec2df00ce 0x58441ec1a50a2e 0xb2c1cc843a909f 0x21c6188887090c3) (w 0x19a2440c0d31099 0x19ec261836f0f0e 0x1ea405382870cf2 0x12942b68570911f))) (q (q (w 0x29c44788918cd6 0xc9c1fe488f8f52 0x13b43cc84b087fb 0x21403c80b10796) (w 0x17dc30a81e300ce 0x198c06580fb01de 0x19d4330867d08b2 0x19ac25284a90936)) (q (w 0x19a42ea886b0f0e 0x19c410b888f05da 0xa1c33c867b0cce 0x10b40f640798f52) (w 0xf2e239849285db 0x1b12258c0830161 0x136c1fe46c58492 0x3ec2fb849308ae)))) (q (q (q (w 0x2241a044db85d6 0x136c3314341864e 0xf2c33e44db8d76 0xa1c33c856d09b6) (w 0x29c3d484c306de 0x199c338821705d6 0x29c3d4889100f2 0x19c410b807905d6)) (q (w 0xc9c18240798cce 0x14fc18040a7810e 0x136e338882086df 0xc7429fc403097d) (w 0x1aee20184ba8adb 0x2042153c52d054d 0xdec222883104c6 0x1e1e18e84be8a5b))) (q (q (w 0x85a410c1410299 0x12fc1a5c3490696 0x19c433380870bee 0xf9411e830090d7) (w 0x223e04e837b053a 0x69241fc2c1107d 0x224625784b302c2 0x206a0d2c5650349)) (q (w 0x159624384af0752 0x21f606580dd10f9 0xf92449c19b0869 0x6d41d7489586f6) (w 0x7120dac4870916 0x19c30a43af826a 0x7ac42c80e30baa 0x85c154809c8917)))))) (q (q (q (q (q (w 0x122244bc6710cce 0x198a410c4871042 0x1574410448b8916 0x150c197482189ea) (w 0x1dc41b1432f8a26 0x224244cc4b30a87 0x136a2b3c5170ace 0x8d41d0489b8372)) (q (w 0x1d84408489d874e 0x1dec058476187ee 0x8dc11d876a913f 0x84415682469143) (w 0x8641cf424786aa 0x228e1cf867286ab 0xfb441d81530819 0x229e0a981dc914b))) (q (q (w 0x22a610583b30cb1 0x15963cc87430ac9 0x702455c1110875 0x99c2c448ad835a) (w 0x4322c4c3e507da 0xd6c262410d89f6 0xd943b884b489f7 0x124a3b8c32d03c6)) (q (w 0xfdc43c48af85aa 0x22c61fc83e490f3 0xd82459c3b7073d 0x85a45ac32905ae) (w 0x120245bc2f705de 0x19424881c30372 0x22ee1d884949173 0x1cde16082630e6d)))) (q (q (q (w 0x10ba45ec3bb0929 0x120424948bf87f2 0xab615683149183 0x12fa461c4750921) (w 0x19c42a48c587fe 0x8e424a48c781aa 0x91e25282469193 0x2312465c1a903b5)) (q (w 0x4443d648cd8932 0x11d444284da8f5b 0x23461de8494919f 0x672469c47509b5) (w 0x84403c48d582c6 0x12743c348d7841a 0x17e02f80768f0f 0x233203bc4a70989))) (q (q (w 0xa5445f48d9863a 0x223413c8432852b 0x124a446c36306c2 0x8dc45448bf88d6) (w 0x237618e84bc91b7 0x76a46fc263042d 0x9e440d48e1835a 0x151c2ca8361095e)) (q (w 0x6b443b481b8646 0x15a611e856891c7 0x3121a0c1e30681 0x18542fb803901c2) (w 0x386041808f0112 0x12bc28e845b09e9 0x1044210827b043a 0x223433b48e58452))))) (q (q (q (q (w 0xf6401c861511ca 0x864006826f04ea 0x165416582cf06c2 0x1eac29c878d0a92) (w 0x19bc07083050a7a 0x129c33082a30cca 0xb2c2b483008073 0xd8a070c7930a72)) (q (w 0xa8c070854710da 0x15a616a866907b3 0xe6422081cb021d 0x12bc25a821d08ba) (w 0x804128851f09fe 0x9c29384d1099e 0xc04182800d00ae 0x1fc43cc82cb059e))) (q (q (w 0x151c2a487930a72 0x15a4446c27906c2 0x18d433286690546 0x15a61e2867905aa) (w 0x1b142c482110559 0x9bc1d8839b0b13 0x1b162528249044a 0x1cdc1bf82bb0559)) (q (w 0x19ac12484a50d8a 0x19f433886670ad2 0x51c1df45698476 0x30e06186148d8b) (w 0x10542b883b10ce5 0x19b42b488e58cea 0x239e1fc82168ad3 0x19dc17b82ef085e)))) (q (q (q (w 0x199c06e82830baa 0xe426242f78ce2 0xd8c1b082f70b5a 0xa8c16a80e10a8e) (w 0x199433482a3111a 0xf1433c82d50c6a 0xbde25284c48073 0xe601c888d8cd6)) (q (w 0x19cc474c7c3073d 0xe433a81f7082a 0x19f433686670ad2 0x9bc11982248073) (w 0x2be05780c28ad3 0x2394061c4990989 0x175420188b691d7 0x30c2b8887d085e))) (q (q (w 0x199c070854706c6 0x21f647582d50ce2 0xb0c1c888110e75 0x9341008217043a) (w 0x20461e284990a4e 0x19d40fb84151145 0x15c268851f1022 0xc1410c800d004e)) (q (w 0x14e416582cf0602 0x1cdc1b085470f26 0x23ac43e8279046e 0x19c433386690546) (w 0x19e433686350cca 0xab2408c03905aa 0x1e9c33542ad8486 0x87201cc0391022))))))) (q (q (q (q (q (q (w 0x1344293851f0402 0x34013805780ae 0xb3c1658301060a 0x151c3c9853909a3) (w 0x59c0ab451f86c2 0x136c23b84929023 0x207c120487d832a 0x194057481f8f36)) (q (w 0x20c137821905a6 0x115c24940af8196 0x19f4475c4af1147 0x23be1be83e491db) (w 0x23c61de83b1027d 0x10ec22081b308c5 0x23ce239821688c7 0x23d640f825111d5))) (q (q (w 0xc1416c82d7004e 0x14e407087990602 0x199433785470a92 0x228c21d48f78546) (w 0x19dc1f988ea91f3 0x20cc24748fb8762 0x145c47d84f707e6 0x23e4088855b0a2a)) (q (w 0x14f429c85770b2a 0x22d41c886650cde 0x12521f9c36105b2 0x207c298879911f6) (w 0xc1411e8027015e 0xd8416c83f30602 0x199433788b506ca 0xfc2057c8f70546)))) (q (q (q (w 0x108413f851308b6 0x146c29184f70222 0x93c01382410a4a 0x19943378301060a) (w 0xfc621088ea8483 0x13dc13285150f59 0xfc422dc3910cee 0x14f429c85770b2a)) (q (w 0xf1415180af0482 0x44423140af8722 0x80c28b857d0ab6 0x906061867c8407) (w 0x3402b40af815e 0x15e01382cb059e 0x15c16c82d711e9 0x1e641808305004e))) (q (q (w 0x151c2a487930a72 0x19b431a86650cde 0x118e33e83910546 0x204032804b0871) (w 0xa6c24982c900fe 0x1e4c3f8845b083a 0x94410b88ed0b2a 0x8f4013881f049a)) (q (w 0xb7418083050baa 0xd841f980cb05b2 0x232423188b506ca 0x19bc33886670cfa) (w 0x19e4151866d0cca 0x19e405780c304f2 0xf1433680390cd2 0x19bc45185668097))))) (q (q (q (q (w 0x954475407f8cca 0x1fe1e2836500fe 0x10cc1de887d0cc5 0x228c25783ef085e) (w 0xc0410b85390b2a 0x22f4112823d048a 0xa8c33886670cfa 0x30c334873b0cf2)) (q (w 0x20ec0e586608103 0x115c1288519096a 0x86c21d8441103e 0xf14332866f0732) (w 0xa341448217055e 0x9c11e86670ce2 0xb2c16c88f4815f 0xc041828027015e))) (q (q (w 0x1e4c29c87f10f32 0x199433785470a92 0x85c15783c50546 0x199c338828d0512) (w 0x198c1768494815f 0x126443c41cb8196 0x2bc29c867d0602 0x9e40e583650a8e)) (q (w 0x19cc1be873b0102 0x19a433c82a30096 0x1252025c66d0072 0xe4025808191ca) (w 0xe601c8081111a 0x872025c2490b11 0x2be16782cb001a 0x108c24384590481)))) (q (q (q (w 0x3842a3858506c2 0x19b433487e50546 0x38633c80390cf6 0x1164243841f095d) (w 0x86e15184d08397 0x19a43f282a30a3d 0x19941c880e104f2 0xf1401c866d0c6a)) (q (w 0x1cec33b86790cd6 0x12bc128889081c3 0x10ec1b785770b36 0x13dc2b185150222) (w 0x126433e84590836 0x222c40d4241878a 0x15242b2854a84a3 0x9462c282508537))) (q (q (w 0x9443c987f110c1 0x19f4157c2a308b2 0xa8c20e84990482 0x1fc428a88aa8483) (w 0x1164157825109ee 0x23ba157c2a3083a 0x1312164c23d0722 0x38433487e50482)) (q (w 0xe433d866d0cd6 0x1d0c0e540e18cf2 0xd842a4854b0f32 0x38617b80e08397) (w 0xc62120c2451161 0xbb6124837f10e2 0x11021b7c3d90cd5 0xc0403283d1104e)))))) (q (q (q (q (q (w 0x1e4c29c87f1059e 0xdbc13c83610a8e 0xdbe33a866b0546 0x9d41ecc0110f9d) (w 0x7dc1f9c7c3074e 0x122c437441b8cce 0x78c1cf85f70432 0x116424384b30752)) (q (w 0x12a424d86610cfa 0x10e622c84b2883f 0x1e643a1841f0989 0x9e41b085490a96) (w 0x19a43f2836f0836 0x7dc01c867b0cda 0xe633c80e10cce 0x38401c863d0ce9))) (q (q (w 0x386106834c8073 0x108c25787f7090d 0x72e22c81cb0842 0xc021b7c23d11dd) (w 0xf14151821b0592 0x223a164c5390f26 0x1e3c01c441b826e 0x108607b81ea883f)) (q (w 0x134628b857f08c1 0x20b220fc41f0ae1 0x127c2b844f784ba 0x215c42f84508a2b) (w 0x1d1410f841a8a33 0xb341d3441b8752 0x1312166c37b0f86 0xadc26845158a2a)))) (q (q (q (w 0x6de25a84af036e 0x70c15bc07b03d5 0x1244234844305f2 0x127c46d83b10cc6) (w 0x134624f856e8887 0x131420f84430071 0x131426886728887 0x146e144880489a3)) (q (w 0x110e01c844309a1 0x85c14683bb0cb1 0x147e45d863c89a3 0x110c3c785238cea) (w 0x110e33d841f0072 0xfdc450883f042d 0xe42c884428a4b 0x158e41182748887))) (q (q (w 0xc1c2fb83c90ee1 0x74422f81a68acb 0xc1e983c909fa 0x23c035802f060e) (w 0x97c1e0445f8ece 0x20c41bd83f28783 0x1121f9c1370ce2 0x9dc22588230b2e)) (q (w 0x864032823d07ca 0x14e416582cf0602 0x225c2a3866b0f26 0x9e4149828906c2) (w 0x27409b829d07e6 0x12143f28669093e 0x112e07181ea87e7 0x185404485f70cc6))))) (q (q (q (q (w 0xb411e8767060e 0x19843e1827504de 0x14e4250866b0946 0xd8c2a985470eb2) (w 0x15f606581ea8acf 0x12143f2886d0acd 0xf044184567898a 0x19c43338567044a)) (q (w 0x1df2112c3f3090a 0x23c42b845f00b2 0x208c125827680b3 0x19ac02c86150512) (w 0x1e6425186610942 0x13642a385390a92 0x9e41b085530eb2 0x19d411282930b5a))) (q (q (w 0x19a424287e507e6 0x199431a84370cfa 0x38c04185648783 0xb4403280c70192) (w 0x198c1e0821904d6 0x18d433280590c2a 0xa4c2d68669086e 0x1e4c2a984d90eb2)) (q (w 0xfcc33a85470a72 0xd842a487990cfa 0x12143f2822504f2 0x128433584a30cc2) (w 0x1962112c4c510da 0x128424f8657046a 0x2da135c28d0416 0x2de04783070a76)))) (q (q (q (w 0x19b4112826b0989 0x896221841f0072 0xd861d983d90749 0xe601c85910449) (w 0x151c3c985390435 0xfc41b2421b86c6 0x1eac29c85490b2a 0x59c44d42258602)) (q (w 0xe741f683e50382 0x20ea1cdc4c30736 0x12bc330837507de 0x1fc43cc87670876) (w 0x154c2a385490eb2 0x9c32083048783 0xf041b2827b103e 0x115c1cd8271005a))) (q (q (w 0x19bc4428493092a 0xb5c16c835d0c2a 0xb543f28225047a 0x18d41e283910436) (w 0x19ac33482a30cca 0x23440f402786b2 0x1f942318364844b 0x9c10d827905aa)) (q (w 0x18d4332873b0822 0x19f41ac866b0cda 0x19dc01c86690cf2 0x19b42d08571078a) (w 0x9e01c835d0c2a 0xc22084fd021d 0x12bc006839908ba 0x1e6416582cf07de))))))))) (q (q (q (q (q (q (q (q (w 0x15243c987f10592 0x22c046808f0a8e 0xa8c3be83630436 0xfbc4754003878a) (w 0x1e64180823d07ca 0x362a385490a72 0x1a4046824f0a4d 0x2d4059830100d6)) (q (w 0x1fa1cdc73d0a72 0xc203fc41d0b2a 0xe6c18083050116 0x341b2807f0a72) (w 0xb5c33788bb06fa 0x130c00182d505b2 0xa8c1e286650c6a 0x19ac33e86790cd2))) (q (q (w 0x19b41ae861506b2 0xb2a001c0270072 0x23943c9867306aa 0xa8c1b18547082a) (w 0xb5428f400d8cea 0xc33a81f7001a 0x19ac33c866d0cce 0x9c01c866906b2)) (q (w 0xc041e8843a8007 0x94415785390fe2 0xc33d87e508b2 0x19e4151867d0cda) (w 0xe433483590cd6 0x19b4013887f004e 0xe01c835d0c2a 0x362b882cd0e75)))) (q (q (q (w 0x9e21783ef10c9 0x1e6404e828d0776 0x19443940318a92 0x1fe3be82cf011e) (w 0x151c3c98031053a 0x892018c67d06c6 0x8961808305049e 0x11a42228241042d)) (q (w 0x12541dd809d0926 0x19c4333803105aa 0x23c47086608063 0xabe3be82518106) (w 0xbe403384690a31 0x9a166c6690baa 0x199c17784d10512 0xb32013c67d0ce2))) (q (q (w 0x236c01382f90576 0x15243cc85530eb2 0x105433988e506c6 0xc00680310cea) (w 0xd7430a83590cd6 0x19b401c84c30cd2 0x19d420a86731176 0x19ac001800d0062)) (q (w 0x19a41ae861506b2 0x9e33680390986 0xc401382d50a45 0xd7430a86690986) (w 0xc00683590cd6 0x432013c66d0072 0x1ac012815d0996 0x215c18381d1039a))))) (q (q (q (q (w 0x6b43308767011e 0xa6c22b84510346 0xa74152809d051a 0x13643ac86350cca) (w 0x151c29c83c50aa6 0x151c3c9807f06c6 0x23c42f402586c6 0x6b402c86608063)) (q (w 0x115c26e8451006a 0xf2403584af0996 0xc1c05980b1047e 0x199414e82a504a2) (w 0x13643ac84370c6a 0x1e642a385390aa6 0x19d415783630a92 0x9c33d87e5004a))) (q (q (w 0x19a4261866d001a 0x19ac33e835d0c2a 0x1684001803906b2 0xe41ae86150cda) (w 0x36208821a8007 0x85c46783b7091d 0x9340ee83cb02a6 0x20c04782030cc2)) (q (w 0x1fc4182873b0822 0x19bc33886670a72 0x121433b84ad0cca 0x10441014025878a) (w 0x9ec112853d0aee 0xb5c012854706ca 0xf1400682d505b2 0x12b431a86650cde)))) (q (q (q (w 0x9624286770546 0xf1401287e50019 0x18d433286770ae2 0xb242a3400d8cd2) (w 0x116c1b7402586c6 0x19e429c87f10602 0x23cc2494027878a 0xeec1be8241006b)) (q (w 0xd9413c876b0762 0x19c433380270a8e 0xb543f283f7083a 0x18d433283f7004a) (w 0x9633486790546 0x76c1e881a30881 0x14e43f886610602 0x1df42a38083011e))) (q (q (w 0x145c2bf402786c6 0xb5428f87e480b3 0x340128675004e 0x19a426186790546) (w 0xd64335835d0c2a 0x1df402b8300801b 0x10441bd844d053a 0x14e43c983c50e76)) (q (w 0x119c012c3630a8e 0x9e33b86350cca 0x1cec22b841b090d 0x19dc31a8665004a) (w 0x152c3a185470a72 0x19a4013867b06c6 0x130c1ac800d0cd6 0x9e27c87e4804b)))))) (q (q (q (q (q (w 0x34012805785aa 0x15c433680390006 0x228441f8558804b 0x1fe1fb84670926) (w 0xea424384570975 0x4361fb828d0ed6 0xf943b0852d1069 0x21ac14e8303047a)) (q (w 0x1fc33d810d013a 0x151c2a585390e86 0x1854338866706c6 0x941fb866b06ba) (w 0xd64001866d001a 0x3402b80390986 0x15e33680390006 0x1fe033885710bd))) (q (q (w 0x19c03f882f059d 0x123c35d88b70baa 0x151c47287590f26 0x19c433383630aa6) (w 0x1fe23388af08ce 0xf4c0d681d10cc1 0xc60d18031060e 0x436041808f10c5)) (q (w 0xc408687630161 0x151c3ac84d90a72 0x1fc3f283630aa6 0x3401280570cea) (w 0x185433484c30cda 0xe41ac866b06ba 0x15c2001c86d0006 0xc191866b094a)))) (q (q (q (w 0xf3c32c400d8cda 0x21543df8279005a 0xbbc24a402586b2 0x9403388b90baa) (w 0x2394339839f0432 0x7dc33a80ad082a 0x8642b940318cce 0x2d41688367005a)) (q (w 0x16343ac87930eee 0x9201cc58f0b0a 0x208424383a90456 0xd64332866f0072) (w 0x1054245841d015a 0xca4018867b08b2 0x19d419685f70656 0xc8c33584a5001a))) (q (q (w 0x19a433e866d0006 0x2043f2400d8cf2 0x19ac252800d05aa 0x19b4001867d0646) (w 0x961ac84c4801b 0xd9c243822f1041 0x19aa018c5470b0a 0x19b40018323004a)) (q (w 0x23a2006c00d0cfa 0x15c433381f70762 0xc191866b094a 0x322012c66d0cfa) (w 0xa74032831704da 0x1e041cf82d10073 0x121c41083a90456 0xe441ac86650cde))))) (q (q (q (q (w 0x1fe1ac856280af 0x86416880390595 0x1ddc1b3827900fe 0x1e4c3f880570b1a) (w 0x9433d84590062 0x7dc332866f0722 0x2442b8841d0cce 0x3430a866906b2)) (q (w 0x129418e832d0bee 0xca419586790cd6 0x19b433e80030646 0x19ac25286750c7a) (w 0x19b433e80030646 0x175406f8586804b 0xd64334802505ba 0x19ac00686150122))) (q (q (w 0x19f419685f70646 0x19ac27d866d0006 0xc191800d0c2a 0xd642c9866d0cfa) (w 0x19b433e83230cd6 0x50c1d2400d8006 0xe60ab83e6804b 0x12641fb88d90f0e)) (q (w 0xe7c11d840080af 0x2063a4836680ff 0x2ba086c27f075a 0x15e20aec79b0a22) (w 0x80c0ae82258a6a 0x8fe22b843e8407 0x1940e181a311ba 0x151c3c987f1059e)))) (q (q (q (w 0x1214101827f06ce 0xc8425686650cde 0x12641e282a3063e 0x205408642038722) (w 0x19bc2a3879302ba 0xe4418f83210cca 0x15d4409843a849b 0x57428685310222)) (q (w 0x9341b3827f0f36 0x19bc33b82030cf6 0xc7c190831d0cca 0x19a4151866d0006) (w 0x12641e2866b0cf2 0x12fa101c391001a 0xc74101824d87ee 0x80e00684990006))) (q (q (w 0xdf4128c0570e75 0x80e001800d0406 0x50c0b488c309b5 0xd9c13c8435085e) (w 0x864165878d0a96 0x9b61d8839f0742 0x6ec29c88370155 0x130422b847f0062)) (q (w 0x844201823d04c2 0x1994337865704de 0x19ec20e83910cd6 0xb43b387788377) (w 0x984125827284c3 0xc422b84c10806 0xb2c29b87930eb2 0x127433081bb0432))))))) (q (q (q (q (q (q (w 0x17dc18e86650cde 0x9b433d841d064a 0xc8418f83910ae2 0x199c10181f70006) (w 0x19a433c866b0546 0xc20ddc66d001a 0x86416587931026 0x19bc0dd853f0cae)) (q (w 0x19ec20e831d0cca 0xc7c1c8857104da 0x80c0fb80030642 0x19e433582a30cce) (w 0xc6336800d0cd2 0x115c1cf84270981 0x57410c822b090e 0x152c3c987430596))) (q (q (w 0x19bc13c83670a8e 0x9b433d83910cca 0x11e420284da8377 0xecc46e8217097e) (w 0xc743388667076a 0x237423c84da84c3 0x87c0a18169042e 0xe7c21a842f0742)) (q (w 0xc4261853f04c2 0xc7433885710376 0xc18f8321001a 0x19e433482a30cda) (w 0x199c10181f70cd6 0xc610186750c7a 0x126446c88d311b9 0x12541d885708377)))) (q (q (q (w 0x6ee00188850376 0x15bc00182510019 0x1f940dd867306fa 0x34336803105aa) (w 0x6ee10f88b28063 0x80e1ac87a70019 0x51426d40318062 0x87c44e81b9073e)) (q (w 0xdec04e8455089a 0xe5c0dd8136813b 0x108c1b3425186f6 0x15fc2a58585036a) (w 0x57428b878d0f26 0x43409b880c82bb 0x94433d815d044e 0x19dc334809d053a))) (q (q (w 0x19bc1c8837b00ae 0x10dc256831d0cca 0xc46c831f0642 0xc424b866d0cd6) (w 0xc741264057801a 0x1cea086c497013b 0x34018810d00ae 0x87c01240578006)) (q (w 0x11b4237821709b6 0x10bc21a840511ba 0x125c13086710cce 0x85c23688dc804b) (w 0x19c43338025051a 0x125c2b8856d092e 0x18f4001800d0062 0x32001c0570cea))))) (q (q (q (q (w 0xb543368031004e 0x84420440038006 0x18dc4388314801b 0xa012c3590486) (w 0xd8413a40038406 0x199c0128217043e 0x11b41ac84970ce2 0xe4368002804f)) (q (w 0xb2a018c2a3059d 0x14a433c40578546 0x13b43d583010546 0xd5c42880b50cc2) (w 0x19a430a80670006 0xf7403f873a821b 0x235c145835704de 0x131433386710006))) (q (q (w 0x8cc32b86631126 0x1e428783370476 0xd5c1b9829706e2 0x199c33888d70516) (w 0x1d1a03fc00301f2 0x1efa07cc0670546 0x19a413780670432 0x19c4333850f0486)) (q (w 0x4de30a82d506ae 0x235c14583570fe5 0x57633386710006 0x19ac18e88230219) (w 0xb419b84c70baa 0x8cc137823d04ea 0x5741a2807906e6 0xc46b828b06ae)))) (q (q (q (w 0x1de2101c6670ce2 0x175413a820301a6 0xd5c1b984c70466 0x199c33888d70516) (w 0xd1403c807f0b5a 0x20e203fc00302ba 0x1fa0aec23d0432 0x1de203fc0030b6a)) (q (w 0x15c29887ab014e 0x86413986690546 0xb541a9855704ba 0xa2c1ab837306e2) (w 0x199c338800311ae 0x1fc2fb867d0cd6 0x19a415183308407 0x19ac19382118006))) (q (q (w 0x80c03f85f70cfa 0x9bc18784c48407 0xccc03c8233044f 0xc46b828b06ae) (w 0x94610186670ce2 0x9cc0168875026d 0x143c17a82430baa 0xc46b828b06ae)) (q (w 0x98606586670ce2 0xc46b820b0c9d 0x9240fb839e84db 0x1e411d823304de) (w 0xdc4130873b04da 0x235c145835704a2 0x10dc33386710006 0x210c32c42518406)))))) (q (q (q (q (q (w 0xd5c03c823b0466 0x199c33888d70516 0x50c077819c84c3 0xe8409b8407009a) (w 0xec42ea842f086a 0xccc1b880cb05ea 0xd5c1218273005a 0x3ac07f8044826f)) (q (w 0x9cc0fb813705f6 0x194c12383710026 0x98410583330486 0x235c145835704a2) (w 0x10dc33386710006 0x129402540eb8406 0x1cec10f82268097 0x3ac1b6833300f2))) (q (q (w 0x199c33888d70516 0x4de001820306ae 0x10d402688750089 0x4c1378273046a) (w 0x235c14583570492 0x18f2113c6670ce2 0x4dc11386751152 0xdcc1b6833300f2)) (q (w 0xa2c1ab820301d6 0x199c338800311ae 0x8f443a810c81d7 0x175413a826f005a) (w 0xdc417982330196 0x19ac1a9832706da 0x19c446b828b06ae 0x1fc2fb867d0cce)))) (q (q (q (w 0x3ac33c82870416 0x19c05a407f8006 0x19e42c9807e821b 0x1fe001835701d6) (w 0x1fc075c3570185 0x130209bc5710006 0xd0c201842f091a 0x235c14582f10a1e)) (q (w 0xc03f86670ce2 0x49c23f84c08407 0xbec14c80ff033a 0x10cc21781470cd2) (w 0x1e41a1840306e2 0x19c446b828b06ae 0x19ec001807f0cce 0x195a07fc6790406))) (q (q (w 0x3fc10582331142 0x235c1458357026e 0x1fc33386710006 0x84433540ff8cd6) (w 0x17dc33c831d06e6 0xa2c07f836d068e 0xd5c333867111ae 0x1ea207fc07f0006)) (q (w 0xc07f807f092e 0x49c23f838481ff 0xcd428784bf0812 0xbb41b682ad0936) (w 0x1fc07f849b066a 0x199c33888d70516 0x18f209bc00306ae 0x19d40fb885d0746))))) (q (q (q (q (w 0x9d4026823b05da 0x9403c87e10466 0xdc41b681370936 0xa2c03f80ff066a) (w 0xd5c333867111ae 0xcd41b888750006 0x235c145807f01fe 0xc1ab86670ce2)) (q (w 0x19cc013879e804b 0xbb433a8571082a 0x3fc19a80250936 0x19c446b828b00fe) (w 0xe00183570cce 0x124a012c42903d1 0x1cdc247402788ea 0x11cc24840798972))) (q (q (w 0xa24146803480ff 0x3fe42e83a6806b 0x7a209bc3b1073d 0xb0c240419d828e) (w 0x702108c4910407 0x36c44c4227835e 0x540394243865a 0x113a123c1c10386)) (q (w 0xaec155425186f6 0x9b6044830484c3 0xfb213dc0150225 0x78c25a427f86f6) (w 0x22c04684ce850f 0xa2604981dc8117 0xa2e02b82a30f5d 0x56e0bd815b02f9)))) (q (q (q (w 0x143a14bc0670f21 0xd8a14ac2eb052a 0x96c1254299863a 0x16602c81b48497) (w 0x2ca0dac29106e1 0x36c2fa425b810e 0xa9624d833a8537 0x1312156c00f0ed1)) (q (w 0xaf446f42af8952 0x9d215dc31b0632 0x4e40ad424b8496 0xb3609d81c48593) (w 0x5f2176c0710ee9 0xf92179c1150226 0xaea17dc3ed1022 0x8c613b82730462))) (q (q (w 0x4fc09181af0385 0x1f7c38942bb838a 0xc3e2ba843e8607 0x71218ac19503d1) (w 0x124218bc2bb0022 0xb0c17c431988ce 0xcc60a181e88637 0x1eea199c7e111cd)) (q (w 0x8cc3dd4335846a 0xf9c12f83ec866f 0x186406b85b084bf 0x214304433b8d36) (w 0xf9a1a2c68b0c5a 0x127425f434787f6 0x1c3c002850a86a7 0x61c0c0800486ab)))))))) (q (q (q (q (q (q (q (w 0x61c0c0859886c3 0x454089817686db 0x1df20bbc12d000a 0xd74284436f8546) (w 0x189c002861286e3 0x12ec162847e872f 0x1a7c002863a8737 0xeb603781c68747)) (q (w 0xed6151845907f9 0xff21e0c37b074d 0xe6c46243cb8546 0xaaa1cdc3ff0932) (w 0x207423f42bd857a 0xaae15f82aa879f 0x183a15fc3cf08f9 0x1bca1e7c323064a))) (q (q (w 0xf4e1e785ff065a 0xf662e584590b8d 0x10221f8c5330061 0x115c417426784ce) (w 0xf4e1e987ea87e7 0x12ec133c2670979 0x3c00a817a87ff 0x10060e281c10ed2)) (q (w 0x98c1a183390699 0xdf2131c2c50696 0xce61f583e9093e 0x1244249823b0ea9) (w 0x8343aa84948687 0xfa61a184810586 0xa3425d8263097d 0x98e20286270c3a)))) (q (q (q (w 0xe5a203c4291185 0x186220dc8d1004e 0x1234260842903d2 0x12ec2618568883f) (w 0x85c201825d0c3a 0x123420f87370582 0x189c30e83bb0762 0x66430c425d8836)) (q (w 0x85a211c435083f 0x107c218840300fe 0x108c11b86270c3a 0x230c12e841b072e) (w 0xec4314407f84ba 0x106e09d840084bb 0x184a20fc3230c41 0x4f430944238446))) (q (q (w 0x108e211837b074e 0x702213c24904e5 0x10ee3b484358226 0x110e34782df0bad) (w 0xf0a222c0710ba5 0x4e400d444d8472 0xc0a00dc03d00e2 0x178a01ec6f505b6)) (q (w 0x1bfa227c2db05be 0x116e22785f105ba 0x117636882e90bbd 0x7b222fc45b0dbe) (w 0x10b40bc4463830e 0x702236c239077e 0x4e403944798372 0x6040f4447d8382))))) (q (q (q (q (w 0x123616e86968917 0x1aa225cc0e903d5 0x61c0f444c785b6 0x6640ca83968997) (w 0x1346211862e899f 0xb0c19944dd8c52 0xcce24a87f50922 0xa8c01882250881)) (q (w 0x51c0a2817a844b 0xcd4236827489f7 0x11b61de87f4866b 0x117a27ec4971105) (w 0x123a284c2d5092a 0xe3c10a838b05f2 0x115c0de420f841e 0x734259805d0346))) (q (q (w 0x13942828799013e 0x7fc0fb405d83c6 0x7de24f8894837b 0x21a2287c4a7114d) (w 0x113c22e451981fa 0x11760fd84f6889f 0xbda27bc49d0989 0x1264126451f86b2)) (q (w 0x3360668846849b 0xe6a135c4c304d5 0x1f4c241439b824e 0xa9e0fa82a68907) (w 0x231a291c4990a49 0x7cc40f452585ba 0x14b625388a48a4f 0x11b21a1c7df0685)))) (q (q (q (w 0xd64118446d8242 0x14ce09685988463 0x12a29ac49d03b9 0x205c19a404b86b2) (w 0x14de0b38408866b 0x10c2118c2490461 0x71229fc38b071a 0x4ec1a14557801e)) (q (w 0x158e09681128ab3 0xf0a2b2c5590389 0x18822b3c3a1113a 0x116412145698796) (w 0xec4248456d83c6 0x3b607681ea8adf 0x1ffa2bcc07105e5 0x6e40e1457f8082))) (q (q (w 0x78c21c45878922 0xf9c12f840c8b13 0x4b41b082f284bf 0x15421b0c181030e) (w 0x1b42206c713000a 0x163637e86e30062 0x163e36e84590dc1 0x1ca2cbc24d0d55)) (q (w 0x5643ee459980f6 0x128c0ec4159824e 0x114e19384528947 0xe942cdc01700e5) (w 0x238c0a188ac8b43 0x1c3c22c87168b5b 0x1408c45b58e26 0x6a429945d58712)))))) (q (q (q (q (q (w 0x7ec103852c8bbf 0x6413a452d83fe 0x64c0cb85de8bef 0x128e0d684a28c27) (w 0x70a31ac0170389 0x18de0d688ad002a 0x5409985df0385 0x190624e84ba8c7b)) (q (w 0x19022cdc59b074d 0x128c1cd42bf857e 0xb7c018439b82a6 0x127413386408947) (w 0xafc006847e84cf 0x1022006c267093a 0x442ab426787da 0x8e411b84948023))) (q (q (w 0x8861108270846f 0x120211cc2f500e5 0x12521f6c1ad0352 0x5a41f3419d833a) (w 0x4ec0e0440984be 0x71409a85de8aaf 0xfcc259464f8386 0x84424a43f3860a)) (q (w 0x221232bc3bd0ca7 0x18a2108c3b90422 0x142e946598822 0x142aa45d38bce) (w 0x1408a46618e12 0x1244216826e8ccb 0x4b420384bb0986 0x89a203c1f903f6)))) (q (q (q (w 0x105c38c466b823e 0x2142ff466f8832 0x19aa338c0b30ece 0x130c27e801311e2) (w 0x12441dd845d085a 0x65420384850606 0x130425d84931006 0x101e3d2864103d2)) (q (w 0x7a420384290921 0x10a624c880a880f 0x140ca812d0869 0x101c1c784750a66) (w 0x101e0f481951006 0x10d629980050869 0x130609684850606 0x168a335c0050c91))) (q (q (w 0x17d206dc0db01b2 0x17e2339c089011e 0x19c3404675810e 0x16ea33bc5d70c2e) (w 0x19aa069c0d301aa 0x141c0466b8dea 0x105c39346798e0a 0x70413d81c28cf7)) (q (w 0x19f635a81b904f7 0x11ee23d851b0ed5 0x69c23085010b01 0x115c45741a78366) (w 0x123a0d9c4b306c6 0x120a230c38f0716 0x7f60ff81fd0412 0x5ea213c359084d))))) (q (q (q (q (w 0xcc05941318262 0x145a247c08f0907 0xca427545018652 0xcac28045178656) (w 0x140603781c48657 0xc8c1b24581827a 0xbd617a84928d77 0x17f208dc11b0349)) (q (w 0x9141f541a5810a 0xa441b9470987f2 0x1294367437386ae 0xaae15584548e6f) (w 0xfce3cc87ab07e5 0x1fe235dc2830d75 0xae4029800b045a 0xd9425982570046))) (q (q (w 0x27c05980b106c6 0x135c3bb85950142 0x734283850309ce 0x8e0f18085065a) (w 0x14e0478323113d 0x12f2116c4110dad 0x1d9a12bc49708ce 0x127c13f42b98eb2)) (q (w 0x127c1ae84c484ff 0x44224bc4170db2 0x146a24fc4cd0a1a 0x11c403c84cd88e6) (w 0x104c36d87b507ee 0x126436b86af0daa 0xd2c1d9847a89cf 0x126425f84bb0692)))) (q (q (q (w 0x105c36d86d907ee 0xd2635786d50826 0xece20b84e70db1 0x6d223dc3f70865) (w 0x23c1f941b58206 0x23c3c484e78646 0x58c0b483ea8a07 0xcae195855e87d7)) (q (w 0xd0e1a181b907d1 0x11bc228830b0579 0x8ec36242bd8356 0xeca185c4f90632) (w 0x4bc11343b38832 0xc8c424848e88a3 0xcce199843089f3 0x10c61d8818f10ed))) (q (q (w 0x143638d87d50e31 0x10fa2afc35d020d 0x86c26e46af8546 0x137620b84190c56) (w 0x1b1600381390801 0x77238cc75f0c75 0x86c268471b82c6 0x188419184dc89a3)) (q (w 0x2d226ec61b0c22 0x86c3ac86a70eba 0xd8c20b84190aa6 0x1a4c31c86990646) (w 0x1aac01983590c32 0x1a4e38c80030c32 0x32c2af80df098e 0x147c376455f8b62))))))) (q (q (q (q (q (w 0x1040be47198ae2 0x7740b280aa8e8b 0x130c0ed40ab8986 0x70c0e981788e8f) (w 0x2c40598065005a 0x19425847498106 0x5041c9849e8eab 0x121c0f381e5078e)) (q (w 0x10e44038489087a 0x68c0d686a708b2 0x151c3f886390d3a 0x152c3a185490f32) (w 0x1d1a0a0c32d06c6 0x1d640a081c30eaa 0xcb416d83630aa6 0x50635486ab0bf6))) (q (q (w 0x39c07880cb0c32 0xd6437141e58abe 0xe4e1f986fc83cf 0x6ca0f2c1e50d35) (w 0x1cf42a384ed0f32 0x7c40fa82d28367 0xcc1ac85b883e3 0xd9c140851683eb)) (q (w 0xf2441e42d386c6 0x18b42118658878f 0x6142ef43c98f8a 0x1d24166812f0686) (w 0xcc0328003038a 0x20c3ef80b30162 0x2ac2ef443d835a 0x1ec03e81c5028a)))) (q (q (q (w 0x1f63ef84930922 0x2ae23280ab0009 0x125422b82d50485 0x15dc11f449f8922) (w 0xc1416a853d0926 0x8fe04382a30efa 0x145e04185830879 0xfb403080ab0c75)) (q (w 0x1a9c151851700fa 0x1a7c06581ad0352 0x70c037863a80c3 0x1aac191806080fb) (w 0xd6434c406180fa 0x41c30c80610157 0x1861ae85b103ca 0x6b4353823f0155))) (q (q (w 0x39c30c80cb0346 0x1aac07885fb065a 0x79403080ab80fa 0x1bdc2b786fa80c3) (w 0x10fc20c841308ae 0x68c0d686fd0546 0x18434d40e78af6 0x79610d862e80c3)) (q (w 0x6dc1f98161078d 0x9f442d82a30e62 0x172404380a70d76 0xb6416b87110c1a) (w 0x7c41b2836305b6 0x1eac3cc878d0a8e 0x130c27684ef0e7a 0xc541de85de82c3))))) (q (q (q (q (w 0x1bb416cc495036f 0xd941b1828305aa 0x177c2328646878f 0x1fd221fc7df0a1e) (w 0x1ba4245818f0762 0x103c20a80030dda 0x10f421f86eb082e 0x16e41e385530eb2)) (q (w 0x8fc39543c78fbe 0x8fc2e3443f8c12 0xb6421f44658b4a 0x1f7c1b186bb05aa) (w 0xa16cc1ad0346 0x7a41b6850f8826 0x6dc1f6843f0412 0x68c3ef84950926))) (q (q (w 0x7a20dbc1a9035a 0x5142ef843f8e36 0x1ec10181c50922 0x154c3ac843d036e) (w 0x6a41e3846505b2 0x130c06581a3035a 0x6de3ef80fd01e6 0x3a407984c30c7d)) (q (w 0x183c11f86f28407 0x68c0d681b70e66 0x3cc06583d30406 0x8fe261843e836f) (w 0x6de0308359036d 0x2c4005802f0cb9 0x29c2a087590166 0x1bc427580870546)))) (w 0x1c4432d860d0e62 0xa0416d82d70d8e 0x2e1b2836304fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(2,1026919682631073927),(4,9664774160),(5,3925268755262944067928418071073600239890063377),(6,626472622208523650349191823532),(8,1171591),(9,122059750981767),(13,891808944158212231),(15,693282995252667918627511648273),(17,20771215915279992755492794126762762269),(18,132507057856705),(19,139104932790453),(24,12618090910408166268950),(26,76473745654666871675953346),(28,75566571647587284057178284),(30,125909114495063),(37,9298249016216605442267),(41,309514329630138465305336471574),(43,12618090910408166268998),(44,511805285337479959051515661745160391819330),(46,1032496701269445093266871787546),(47,381162111102365693441758055586132855504904),(48,5111721884663552672899814422421591),(59,15772401851),(60,5132068675008150652491811234914498),(62,12886360217),(63,9335174030106943537182),(64,36574286156395326617550880),(69,122407096840658888262115334),(78,1139548160853368925),(83,12765709898993713274909),(85,41875732739395452122834037299546431575),(87,103375185313602399407587400),(91,27808651491856696255627278),(97,16980467934),(102,10551947485558790660121),(105,1008885483583037465),(109,684626314707345437),(112,8265136760399987286172),(115,8762617510623831529422029440344111),(117,16980467937),(118,12953313425),(122,88521223381088),(124,284753715345052483775252078606),(127,571996610649945139864629657744),(133,1097763),(134,10551929440923711381518),(135,1378133375302656018),(136,194620672491619),(137,13020487814),(138,13020520582),(139,138005152481459),(140,1859718),(141,2271899778577775211286597128749090),(142,13020536966),(143,13020602502),(150,107214464712872),(152,792729753027199111),(155,1121528813870399686),(159,1035923583082487942),(160,41875712456985848471141064563939868703),(166,13282160193960348811304),(171,102266259734699),(172,1126028562253914286),(173,1053944579131490446),(174,132506251255879),(176,214781552358106224012033503943902133794704266904199190),(187,8412526042313250930856),(206,136903694753961),(210,702608824829468699),(211,4427745561524495081490),(215,133053390684339),(217,86749614598901636551639072),(218,1013431976714576017),(219,343046002621486715650941076104594017935391),(221,136904701657289),(222,16242262243),(229,37783396492999085485949016),(242,22106974167797263756104620630177633116648414380062),(243,123160268374106),(247,1097795),(248,188022327369750),(250,8227896424701978992655),(251,1094504467595583690),(254,1135044561695826115),(257,67405658093229258220773529),(263,136904567423128),(264,9298280542513239851177),(269,156547503123621811077211596800598703620128),(270,1468229558448218118),(272,936859786657513607),(274,34760233285634986286137366),(275,133053390684326),(278,15435964502),(280,75566534722570091492491406),(283,16711819465),(284,9187491977931131117702),(287,1004408832326475930),(288,1126032413766205645),(289,37783211944479808718872593),(291,11946672280),(293,8634076145473738555534),(294,139104396075228),(296,9224471048770289459378),(299,139104933011676),(301,10551947455322220896270),(302,9187564044321261666334),(303,76171551088751611135492266),(304,14631510227),(305,76473782548144570848493598),(306,1121530463808970968),(307,619042563936641631817901113514),(309,1135045111116079305),(310,12765561280206010277917),(317,1589426),(319,1094503917571096746),(323,14020088505352482938909),(324,1126020315916615837),(325,34760011924706101771681818),(330,616566986015765833424005963970),(331,26599578080260235488075790),(332,1585388571379564576),(333,5829873742162616893457),(338,626466576841461225469628711106),(339,282280555275775397087943393298),(341,1126033512673788082),(342,106664641618063),(343,14899962043),(347,119309964877975),(348,15975290227836303171598),(349,8929260061855977750662),(350,9335178534809505603765),(351,76473782579687914410041524),(356,1053944579131293831),(358,15503581334),(361,8276094665860160089353457924046865),(374,10671546454),(377,106664373108870),(378,136905574064281),(379,15772401883),(381,9224430507025579327662),(383,127005539680408),(385,1876088),(389,9335174031211019157681),(391,1878064824006098994),(394,16174817453),(395,8929260061855977750671),(396,139104933011688),(397,1103505068572344472),(405,109110167356652005697847362),(407,2515266406971510306941989988876316),(408,12953395367),(409,623997044324478273214184030380),(410,70428415494721391773728902),(411,126458401448070),(412,1062978720112394410),(413,1008911880251637793),(415,8486502187386302218374),(416,940939013525403965817992208413),(417,623997044361407791260415451303),(418,8855274911783164182555),(419,9224457533572756381866),(420,76473708765683969191231535),(421,9335079443521531822237),(423,1135030266232520860),(424,12987016787981636993041),(425,139104060407995),(426,1089970077414260850),(432,8412584591307564245134),(438,68915929924028158407221423),(439,284755528881373903497283764250),(440,87971601760391),(441,123709554950289),(444,1621353595046060072),(446,16242229475),(447,129207382008018),(448,15436136550),(450,139104597319899),(457,567632530942694131333035012510986870947866),(459,810742502202261534),(461,1139547060938694829),(465,105565197271208),(470,97867676196999),(471,15503532182),(473,139104931725359),(474,37783396492986990186684445),(479,1080992019110232232),(480,1094503917571063974),(481,1117024664621220008),(484,133606770196510),(485,37783212025546253091168285),(486,69293514628534381390676508779802746962),(487,1134992874514653275),(489,1135030266030686301),(492,9298248963432396005392),(500,623997044361407791260415459495),(501,1126029113016328365),(502,1135041810500378803),(504,284755528881373903497283764246),(505,8458383848191200402402953375744026),(506,132506252296327),(510,4612208486017445355549),(511,9335178535360402374828),(512,106664440488102),(515,139104932995265),(516,76171551088751611135533226),(517,29319698112917294823981078),(518,1116991675178483832),(525,127006613569711),(527,8043492053604476100638),(528,12953297041),(529,1094503917570736158),(531,129207314808974),(532,1139543212648317098),(536,75264524651099022125572264),(538,1026927379749372072),(540,14020088512500852293692),(541,1589382),(545,9150422813659485626426),(546,87421376192536),(549,12953313437),(550,1117024664621293736),(551,123155503849561),(552,1089973376486072489),(553,2535600816705940878192147867844633),(557,1117015863091470423),(558,1026942225639629000),(559,136354475475033),(560,16711983320),(561,106114617516192),(566,9298280541963685331113),(568,1121528814205984976),(572,16443154598),(573,1139543212648169648),(574,801736951543824535),(575,1117027414004367540),(576,1135041812513849524),(577,10551749296938616569873),(581,12953444525),(582,105559626555417),(583,86441553675605619815735313),(587,133601333788719),(591,75264192123264151119437841),(593,103367622207080622914215958),(600,1288114707726852118),(604,12953313433),(608,136901278662824),(611,1116998267214438487),(612,14499438098204019736582),(613,12953444521),(614,76473745672688417816322242),(615,8892199937224012447774),(616,175868979195446371386267198659730858113542438531629086),(617,15089887040847405711394),(618,3481969),(619,3514655),(620,3547451),(621,810743601982406702),(622,4421956520430989260259429384978462),(623,3547409),(624,3350805),(625,3449113),(626,3416349),(627,69291080484382313696507512052232183839),(628,3547421),(632,1121529912374952103),(633,1013431976244936864),(634,14499591248083033849922),(635,16980361403),(636,2535541388330389455694742132350993),(637,128104850071694),(638,139104933011692),(640,11141324935),(641,69292378575947752997978706248991203359),(642,3416379),(644,127558382452825),(645,16241442930),(646,16108044518),(647,1425521),(648,3187015),(649,14647165200672710262850),(650,133606770720942),(652,106114214731921),(653,1085492868750647490),(655,1925339),(656,10551803340134145040406),(657,76473450479740094625972418),(658,3579060207452397232153),(659,32040223946946570214768650),(660,16309272763),(662,1135039063264878779),(663,11584965138294637936671),(665,1026919683100868776),(666,139100771664026),(667,1080994218401956011),(668,3383643),(669,2842911),(671,16175112368),(673,1715924790516842528),(674,16107225200),(679,1458311),(680,16644096120),(682,15704572010),(683,15503605935),(684,1121530463741403303),(689,810742502202335366),(690,1121530463741403286),(691,9150666051479267508390),(692,4421956520431690358131421092233245),(693,15503999111),(694,309521584070576445756839010321),(695,136905574195431),(696,16108044462),(697,122059079401553),(698,3416435),(700,873794545648853134),(702,1581089),(703,999913478230827143),(704,15503401095),(707,136904768397462),(708,114852565094406981989916701),(709,11585118278274758623261),(710,103372086810108639601950742),(711,1135040155125456982),(712,16980533470),(713,16309272795),(715,1085496717578076284),(716,977369640429871238),(717,8523413666839668129943),(720,8560329672985224085655),(725,86441553801713006451875865),(726,1094501165839032494),(730,1135043461781430389),(745,810742502202212376),(746,124806650757288),(751,1026923531391565992),(763,999913477693882503),(777,8412584595155989176465),(794,13356023943),(795,16308985991),(797,1572998),(798,1026923530921762951),(799,9224353924389826445468),(800,139104597409979),(802,98967590600790),(803,14630830170),(804,15033483360),(805,954875284611940486),(807,1040456870798917782),(809,1135044011537268916),(811,9298280542513910939817),(815,1135006073687965820),(816,1053941280395296874),(818,8412589094906856038568),(821,1008905284121591904),(823,15705358383),(824,86446239585456102966550542),(825,711654509138894875),(826,6862891406993494630427),(827,837756402310529047),(828,1035926881885814886),(829,136355146301487),(830,134705208270944),(841,343041681981374156935067266895667920109585),(855,13651113095329869389874),(861,106390084321065885076029457),(866,11812593799),(900,1126032413766033578),(908,131953073193050),(923,138004480606294),(924,122059348320398),(925,16108011694),(926,3383583),(927,9150666047626010296409),(928,137451504287771),(929,3449209),(930,96218677297287),(933,13872496542763753201752),(934,2892063),(935,2892091),(936,8855473062466563088465),(937,68917073707744515891708064),(939,68916963049800270660255886),(940,3547423),(941,1058448728514674830),(943,11745304711),(945,1458199),(946,137454793089219),(948,13020586118),(949,1139543212648366288),(950,1121528814205984944),(951,127558852821167),(953,999895335282401434),(954,1097814),(955,3514721),(957,1292586425543950368),(958,29319845736440270149648410),(959,114362766712991),(961,8412728729038447321282),(962,111063963394207),(965,139105000005852),(966,3449175),(967,16309379294),(969,3383639),(970,127005539819670),(971,2892119),(972,3416445),(973,14315123807345938333762),(974,16980590821),(976,1126006022265520301),(977,96217939001494),(978,16174817455),(979,16980361435),(980,2048225),(981,3416411),(984,9298280537558256320614),(985,9298028305192797995054),(986,1121524407836917846),(987,15101075609),(988,67103057725954976705020038),(990,36573216146123571549315086),(992,16108011715),(995,127558852591791),(996,127005338452110),(997,15503376519),(998,15503745190),(1000,8265123215508995563547),(1003,15503450247),(1004,106114617516174),(1005,8486340030308973068315),(1006,137451504312490),(1007,2040037),(1009,72543814318141199938093198),(1011,128657893621807),(1012,128657894260832),(1014,1080987070167130256),(1015,94905289007684416478355482),(1016,3383667),(1021,9298275992726473170974),(1022,1035949973643051142),(1024,96218677100679),(1025,16174817449),(1028,1058467972921213070),(1031,9039913523944877555868),(1035,96218677321870),(1036,1085497268072218825),(1042,1126036812349456565),(1044,1126029663980224636),(1045,67103463612887336456732814),(1048,74962293209726508034818248),(1052,132506252296390),(1054,2271899778577775247328590166507564),(1056,981870486445580315),(1058,12986944727638752886809),(1060,1292586425544015904),(1061,29319845722898681519357974),(1062,10551929440923711389721),(1063,2271899778577775247328590166507581),(1064,27808651491856696322809878),(1065,1121528813870252208),(1067,10551947470165694996502),(1068,12953297049),(1069,12765709902292852490266),(1070,67103057725954977309114512),(1075,132506655146153),(1083,126455783997608),(1085,132504104468625),(1088,10551929440373620023313),(1090,136904701575337),(1091,11946827945),(1092,1126036812349587637),(1110,16308986022),(1111,16712106073),(1115,9187505488733100589209),(1117,136905372786904),(1119,136905506881717),(1120,9298280542512233480372),(1121,139104932921525),(1125,137451504312474),(1126,139103993299117),(1130,7084346957107501006992),(1132,139103992914013),(1133,9298244509318174679241),(1137,1094501165839007912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122c3ec836102ed 0xbe01680330006 0x71411f83310bbd 0x2d405980650106) (w 0x2c2a98759005e 0xdba0bbc1ad0352 0x171c16d82d7810e 0xb662e485a50b72)) (q (w 0x1c3c29c82a3014d 0x5dc2a386e70c06 0x6b41e982d90016 0xb5c379400b86b2) (w 0xd64399860f07a6 0x6b4005873505b6 0x21c0b080b08017 0x58616d860d0de2))) (q (q (w 0x154c3ac87410161 0x194261816106c6 0x58600583d30386 0xb6c0bbc0871095) (w 0x58430787350de6 0x70c032835907a6 0x3cc06581b70016 0x18b20b0c06101fa)) (q (w 0x133c30a81b78826 0x189c30e81a906da 0x764037811485af 0x18740f482d70386) (w 0x18407484c302c2 0x1f7c26585de82c3 0x1d6407343318916 0x1bd401781e704b6)))) (q (q (q (w 0x39e198866d0352 0x96c151830f09d9 0x39c37f845903ce 0x6a40d186f5005e) (w 0x188c0d686fd0e02 0x70c0378648805f 0x58430085bb005e 0x18407980fd01d2)) (q (w 0xfc434c402f8196 0x1aa435382db06b2 0x39e1ac86f080c3 0xd3a0b0c36305b6) (w 0xfb2187c0df06b6 0x105c3514331858a 0x53c0a9800306b7 0x1ec0e281450bbe))) (q (q (w 0x121418184930922 0xbc05181dd0662 0x1a4c2d843318986 0x3c4017830f0196) (w 0x41a078c331098e 0x3c4017830f0156 0x3c406581408157 0xc3c30c807d0156)) (q (w 0xd641a7407d805e 0xbc03e80ab81e6 0xbe01780ab0d36 0xbe203ec2dd0bb1) (w 0x124c24882c10476 0xef41dc873a8157 0x41e19183f081e3 0x5e20a0c5e10bde))))) (q (q (q (q (w 0x1da20bcc14f0306 0x124416182f9040a 0x62427d8131092a 0x4c60bc87df0a66) (w 0xd1a0c1c4130e31 0xbc03e420582a6 0xf441cc811080fb 0x156c16583010882)) (q (w 0x22c3c985390fe2 0x1ac1b1877d0a8e 0x173c0a083230546 0x176c2f985ef0bc2) (w 0x6a409841118ba2 0x1a9c03381068263 0x6b400184dd0d32 0x4c20a0c35d06b2))) (q (q (w 0x50435541318076 0xd7408481110262 0x68c01780cb06b2 0x18203ec07d035a) (w 0xc8c34c406180ce 0xc35584dd00c2 0x117c1ac835d0222 0x4bc0bd40618196)) (q (w 0x19c2e941118312 0x197c373832307e2 0x4441cb85df06aa 0xd74084803b02f2) (w 0x117c0d480cb06b2 0x68c0d6807d00c2 0x41c353403b805e 0x4b433240618d32)))) (q (q (q (w 0xe3c1c6864080fb 0x106412e862c8263 0x23642b841418826 0xfc20bcc55306c6) (w 0x17142e182db013a 0x27626185c90b8e 0x105c35283f70d45 0xfdc31541898826)) (q (w 0x97620984170c5a 0x1af432883250435 0x5da160c7250c0e 0xd343c54177864a) (w 0x84e2618213042a 0x85639783230dd9 0xb2e2e583230b71 0xcba180c41f0c65))) (q (q (w 0x3c424a430f8dca 0x11c4131807e81e3 0x106412e862d0c52 0xb6c26e407f8826) (w 0xd741ac86310c66 0x68c3b1852084c7 0x1e641a0432f8366 0x4d411343318a72)) (q (w 0xd3e18e821a868f 0xd561c38383090d 0x6b431b81190555 0x954427436f8986) (w 0xe7a12ac4af0966 0x21da1c1c1ff03f2 0x130c46543878bbe 0x1bac16d82c08733)))))) (q (q (q (q (q (w 0x1400442c18e4e 0xe7e0dc85328013 0xc84289852b0509 0xb441b182b30452) (w 0x151c1aa81f1059e 0x13bc39e87430f1a 0x23c16d88570816 0x7642a781148453)) (q (w 0x130c15542858986 0xc861f684928557 0xd561ac835d0c41 0x130c15f81b90c81) (w 0xf461fc8470878f 0xfe639483230dd5 0xbee0ff81fb05f5 0xec41fb80790ed5))) (q (q (w 0x106435040798986 0x52c297441f8cc6 0x107c2c0863a8297 0x1e4266876a887b) (w 0x146c1e840798762 0xec424a82ef116e 0x1f60b1807c85df 0x1ca439184070e4d)) (q (w 0xc943bd825a87a3 0x34406b85a4887f 0xffe09383fe88cb 0x12f221ac12d0869) (w 0x67a15ec46f057a 0x21ea263c123024e 0xa6c2d344cd81fa 0x50c0e2429b88ca)))) (q (q (q (w 0x13ee07e81ea89d7 0x1482289c1eb0879 0xe7c25d451781a2 0x14ae26183f70426) (w 0x1c220d2c1a50d01 0x65442c834d02ae 0xb141c7851b08f6 0xd641fb84bf0976)) (q (w 0x203a0abc4c305f6 0xfac25f84bb048a 0x7a407e819f02d2 0xb161ac84c303d6) (w 0x1b6c1418033087d 0x16dc2fe861f0d9e 0x32c07e802f069b 0xd5419285f481fb))) (q (q (w 0x130c15e432586ba 0x55c295863e857b 0x7a40ca835d0986 0x1b620abc35910b2) (w 0x105c0ab82c18582 0x65421a82bd0832 0x101c26680030536 0x216410981e906ba)) (q (w 0x15c21f5c43d06b2 0x10f442c83eb058a 0xd361a68668858b 0xfae21e88030589) (w 0x712295c74d0ce1 0x51c0a1849500f6 0x1cb2297c1e903d6 0x5dc16a82db01e2))))) (q (q (q (q (w 0x18b430483af00ca 0xa6c209873b0306 0x10f442c82c50a32 0xd34001835d07d6) (w 0xb1428c829b07d6 0x10f442c835d06b2 0x10f40ab87e881e3 0x104c37d415781e2)) (q (w 0x3c43368157058b 0x19b440182c482af 0x3c60ab80f1087a 0x187a0abc02f03d5) (w 0x18a2131c35d04c6 0x127c1d8834d8832 0x55c30b81e304c6 0x187c26685a70afa))) (q (q (w 0x21642fa80f10c66 0x10f21d7c35d087a 0xd740db43eb8afa 0x78c0d943af875e) (w 0x1b842db8681091e 0xbec177449f8bfa 0x130c2e085c305f7 0x181417d86068a7b)) (q (w 0x1c0c12a42fb8986 0x124c1d887b108ae 0x7cc14f82d5092a 0x151c183830506c6) (w 0x13b439e87ab0f32 0x21c21f825b0502 0x105c29e803305f6 0xa6c20e849f0832)))) (q (q (q (w 0x7ce3ef835d099a 0x7d40f181b30ce1 0x7cc34185ff0de6 0xd74266829b06b2) (w 0xc542ef82028367 0x21643ef81b303d6 0x68c15541b386b2 0x17042e1802306f6)) (q (w 0x16f42d482d90b5e 0x7ce2d285cb0b66 0x17e430682db09f1 0x78c28142038c1e) (w 0xb6c39887350d1e 0x151c18283630546 0x13b439e85050f56 0xcc101808704b6))) (q (q (w 0x105c20c84c303e6 0x1e642c7825483e7 0x13b417082e509ce 0x123c27c843f0346) (w 0x1b7c019802303c6 0x1ab436985b70d02 0x7cc2fe86e10c86 0x582101c4c3082e)) (q (w 0x1a0c36781f50a56 0x9520b0c29b0406 0xac41b7858f082e 0x1e642a3830506c6) (w 0x13b439e82810f56 0x17f404380b3087e 0x1b7c36986ad0dc2 0x16dc101c6cf0066))))))) (q (q (q (q (q (q (w 0xa6c0d9816102ae 0xf4c1d7841d099a 0x3c421e835d10b2 0x78c197415786b2) (w 0x1b04304868b0046 0x6ce39786550e16 0xf4c1d783eb0826 0xd64078843d10b2)) (q (w 0x3f40f542ab82ae 0xd7442c82ab01fb 0x55c21e835901e2 0x216427d81f28557) (w 0x104c36d41f38306 0xebc2be81f30563 0x3c421e885907a6 0x3f4155815706b2))) (q (q (w 0x10f41ac885902ae 0x13e207ec35d01e2 0x14bc131415781ae 0x7ce1ae85190536) (w 0x704005841302c1 0xa6c1e981e90286 0xd7429781f30a32 0x80c0b0400b86b2)) (q (w 0x16dc019843f0506 0x14bc00585fd0d9e 0x21641e9829b03e6 0x10f41ac80fd0a32) (w 0x69a005c35d01e2 0xd042598055056a 0x1e6404f858b014e 0x13b427285050f56)))) (q (q (q (w 0x78c01980cf04b6 0xd040d1839280ab 0x14143d587990b16 0x123a04fc1e30986) (w 0x1bec26685bb019e 0x27e04f84ed0826 0x27c342802f0a25 0x18043e883d30da2)) (q (w 0xd64371870110b2 0x3c4001800b0c46 0x12f2005c43d06ba 0x130c23a802f8156) (w 0x33e06a85d8813f 0x2ae23380ab04ad 0x17742f480790bd5 0x187c22f84d080f3))) (q (q (w 0x1fc1aa86290c56 0x130c308861b064a 0x17b203fc4170832 0x130c25f407980f2) (w 0xd2c146881881e3 0x62435086a501e2 0x5dc2fd84190826 0x1a54067806705ba)) (q (w 0x18642ec86970d3e 0xd7c0b5800b0d32 0xacc18740f186b2 0xd9c1b1828104a6) (w 0x1ef405a873d0a8e 0x1ac403381f50b72 0x586002864681fb 0x4d41dc8319044d))))) (q (q (q (q (w 0x414309863e8313 0x69e26181e903d6 0x7ce06a80d10b99 0x7cc2e780d90be9) (w 0x1824033817681b3 0x2c0c185ed0db6 0x7ce209835f02d6 0x7ac0f4819b0209)) (q (w 0x1fc22f81f30407 0x95e1af816b0016 0xecc03c82dd03e5 0x2c03f8257080e) (w 0x104c20b841902d6 0x3641af83590426 0x1fe1af816b0016 0x51c39d85a10389))) (q (q (w 0x1a2a109c1990286 0xe6c0bc80330572 0x15c40c1819f0b8a 0xa620bcc41302d6) (w 0x1c9439e824d0a8e 0x27401980f9016a 0x3f4378409d80ce 0x117c15e809c81fb)) (q (w 0x2761af816b0016 0x17541c681310071 0x95e26184350cc2 0x117c256809d01f9) (w 0x2761af816b0016 0x17ac2f7834f0499 0x2742e885db0bc2 0xd7c0b5800b08be)))) (q (q (q (w 0xd2436b409d857a 0x65412b82bd013a 0x7a407b821302f2 0x104c20b841903d6) (w 0x5ac005845f0136 0x1fe03f835906be 0x95c395834f1199 0x195436082dd0426)) (q (w 0xf4404f80ab0306 0xecc107807903d2 0xd7c0b58485080e 0x104c20b8419095a) (w 0x108c18e81e480f3 0x1844314862b097e 0x188430f861b04ba 0x130c03c845f00fe))) (q (q (w 0xd641af816b0016 0x3c42be84170832 0x1fe373816080f3 0x7ac0f480bf09d5) (w 0x1a0442081cc813b 0x262df8008813f 0x36c2e680dd0b49 0x1e61ae80788157)) (q (w 0x36e13f816703ed 0x98c078c48f0b6d 0xd8c19186e081fb 0x1a0407e873d0a8e) (w 0x2d401985ae81fb 0x17cc174873482c3 0x5ac005845e82cf 0xd7c22f417986be)))))) (q (q (q (q (q (w 0x7361ac86ce8307 0x1a0c2ff80670a2d 0x1d641aa83590bc2 0x5ac00581cd0aa6) (w 0x21342d141cd86be 0x2d20f2c08f091e 0x19dc0b041f78066 0x15741bc416183ca)) (q (w 0x13d42518059003e 0x1c5439a828100ce 0xc8c16585f30d96 0xd9c1b18253063e) (w 0x1d0c271878d0a8e 0x98c0b084ef0e7a 0xd7c0b5800b01fa 0x5ac005845f05fa))) (q (q (w 0x3c430f405986be 0xb7426e40f18d02 0x3c40b086330b9e 0x5ac00585530eb2) (w 0x10c2078c2fd06be 0x12543ef8195073e 0xb5436d80fd8926 0x1b842db81570d76)) (q (w 0x21da0f2c6810c3e 0x83e44481ab06f6 0xfe439981950cbe 0xd4420b80f90e5e) (w 0xc0416585f30066 0xbf40b583630646 0x17cc35d85a2849b 0xb5416e80fd0bda)))) (q (q (q (w 0x16407881e5049a 0xd7c0b5800b0986 0x1b3c0fa810c80b3 0x1d641ac83550bc2) (w 0xd7c0b5800b0aa6 0x400e805e81e3 0x106410e82d08003 0x10d428881b10002)) (q (w 0x6543cd84e30f1a 0x94c140832909de 0xd8c05a86ed09c2 0x19c1a882d306ce) (w 0x16e436781f505ba 0x1b9c2f086b10dca 0x3c41ac83550de6 0x2c04d80f700b2))) (q (q (w 0x7ac065835f02d6 0x2114367400183d2 0x2c1ac85e107a6 0x760e6835f02d6) (w 0x7ec10b82450ae1 0x21dc1ce83b704e2 0x10d40dc84770382 0x5e423084950926)) (q (w 0xf3c0b5836305aa 0x7cc0d9873e80b3 0xd7c0b5800b0826 0x19cc02e405f879e) (w 0x18cc30b85f5072e 0xf3c02c854900be 0x64c0268051003a 0x32c0008203020a))))) (q (q (q (q (w 0x5ac00581eb03d2 0xd4410a400186be 0x761b183590596 0x402cc21303d1) (w 0x61af816b0016 0x65402fc5df0509 0x69c16e80f7003a 0x1b9c35985e10d9e)) (q (w 0x26e0f481eb06be 0x17e38b86cd00bd 0xd8c16a80fd08bd 0xd7c0ca805f0646) (w 0xb74370405f83d2 0x2c40a040f18be6 0x3c442d85410eb2 0x7141388065047a))) (q (q (w 0x1da409e80110446 0x83410487ed077e 0x6b404184930902 0x8fc16a850908be) (w 0x131c0cf801d0f42 0x26c0f484c300be 0x5ac005800106b2 0xf436a401d86be)) (q (w 0x3dc1e781a706c6 0x7ac1ac809b003a 0x41af816b0016 0x3dc0fa80b4803b) (w 0x178436781a700ce 0x5ac00583550dce 0x91a01ec35903d6 0x19c0fb405f8352)))) (q (q (q (w 0x10d426785d30b7e 0x168a04dc1950c8a 0x3f6059884d0066 0x4362db84830c3d) (w 0x20c08680fd05ad 0x26c0cf87a1047e 0x5ac00584c300be 0x33436a405f86be)) (q (w 0x69c31385e70c06 0xd6401e805f01ee 0x5ac00581eb03d2 0xb0201ec75906be) (w 0x26e20c805f882e 0x400e803d0aa5 0xd7c0b5800b00b2 0x3dc0f640018afa))) (q (q (w 0x51c4568652803b 0x70a01ec1230286 0x1660d6863700e6 0x33606b80dd0b9d) (w 0x3342d380d50b45 0x61ae800081fb 0x1b8436f858f0965 0xc8c424884c8283)) (q (w 0xd6434c8697011e 0x33c33f85d90d56 0x2c03c80010c32 0x1764246835f02d6) (w 0x5ac00580790002 0x8dc40c417986be 0xb0c25782f907de 0xec42b7849508ae)))))))) (q (q (q (q (q (q (q (w 0x5e61ae81788327 0x1a642fd80930731 0xe620d3c323065a 0xd8c2a987590962) (w 0x69c34b82dd00ce 0x186406785d90d56 0x5ac00580790002 0x59405441a786be)) (q (w 0x1a5c0ed81dd0076 0xcb434c85fb0126 0x130c1af831d0646 0x20c426403b8d56) (w 0x154c0d6875903b6 0xb74033836300c2 0xe8c01d83590d2e 0x130c30c80cf034e))) (q (q (w 0x5ac00585d90d56 0x5e403c800106be 0x2a416380628077 0xd7401d4063814a) (w 0xc8c42488568077 0x1a941bd88668127 0x106420986a30d42 0x19c1ac8061082e)) (q (w 0xec2ec86ab05ba 0x1e40008619019e 0x1a5c1af816b0016 0x61ae80790002) (w 0x14ca01dc2ff10ed 0x86407f40618606 0x5ac2e18033052e 0x29607b887a80f3)))) (q (q (q (w 0x147c0de80790cdd 0x181a054c0a5082e 0x2a6054841705ee 0x3fe20b82f70c55) (w 0x164c19682790152 0x59628f85708153 0x92402580130231 0x9e42c980a90ae2)) (q (w 0xa4c2e1401382d6 0x9d420b85710153 0xb4019829d06fe 0x149405a82cf0432) (w 0x154c3ac816b00ce 0x5e61b385470f26 0x5e420b851f0c55 0x4e2be831d0026))) (q (q (w 0x2a640480a904e9 0x86405488090ae1 0x1e4c0b5841705a2 0xb401983630a8e) (w 0x154c3ac8067016a 0x15f407f801306c6 0x105c17b87288027 0x2172009c0130153)) (q (w 0x70428d82f9043e 0x194c24a81b908ee 0x3fe2b783b1014a 0xd9c117832b0299) (w 0x138c2a38487003e 0x2d4277873d0e86 0xb2a00fc0d50066 0x1bc422c801f014a))))) (q (q (q (q (w 0x1bac3c786ef01fe 0x107420c84170dd2 0xf4c033807502d6 0x1ac435986e706be) (w 0x1bb200fc3230dca 0x4c191801f0826 0x3fe00087a6803f 0x64a0a6c1ad0075)) (q (w 0x15c41fc87290a86 0x5e61af816b082e 0x16443c780130cde 0xb7406a80750002) (w 0x194c0dc803a8327 0x86a01dc56f0762 0x1bb43608655003e 0xec0d3c72f0e56))) (q (q (w 0xe440bc83c50826 0x64c06a807502d6 0x5e600082dd0026 0x1ba438e801f07e1) (w 0x4c03380d50e42 0x5e420c800105ba 0x12642b841798326 0x6ce2038193898a)) (q (w 0x5e6000816b02f2 0x1c9c34481570451 0x105c20987290dd6 0x4009878f039b) (w 0x5e403382dd01aa 0x16e20edc0010b22 0x86413a829302c2 0x2d4168802d0066)))) (q (q (q (w 0x154c2a387590f26 0x58601980f8805b 0x29439986f30b96 0xb41b183d3003e) (w 0x19c06a807506be 0x416e801303b6 0x76c06a81a6803f 0x106400082dd0026)) (q (w 0x7e00f8413082e 0x8a20d3c0010989 0x1c9c3448079008e 0x30c0de866f0dd6) (w 0xb41b3841704f2 0x35403a8001083a 0xb607f806705ba 0x5e40ed801f0326))) (q (q (w 0x53400fc00102d6 0xaba023c16b00ea 0x86a07fc01f0002 0x193435c871d0646) (w 0xfc20a6c6e90e42 0x1dc375872507f2 0x1caa0bcc001082e 0x41e39786ed020e)) (q (w 0x35402380ff02f1 0x13dc00f806705ba 0x71200fc001003e 0x11e09a837b0b36) (w 0x1cea07fc0010b25 0x1d40b58571008e 0x11b40e64047803e 0x3fc02381990f1e)))))) (q (q (q (q (q (w 0x19c16e80d50002 0x200c00f4047803e 0x48c1a3837c839b 0x734025857083b7) (w 0x7c02381db02d6 0x106420b814c839b 0x104c08341e590ce 0x11c0ed81cd03ca)) (q (w 0x7c03382dd01aa 0x11e0008590803f 0x101c01641cd803e 0x7c0c9801f039a) (w 0x16200fc00102d6 0x5e2016c01f00ea 0x354000802d055e 0x13dc00f806705ba))) (q (q (w 0x191200fc001003e 0x65c082402d862a 0x65c00e81eb03d2 0xb8c17382a6803b) (w 0x52c182836300b6 0x93c28287ab0a8e 0x214402984ed0e7a 0x23c19180d510ae)) (q (w 0x1ddc35d85b680b7 0x17f428386db0842 0x6ac011814b005a 0x16c03281c30346) (w 0x1b4c340878f0db2 0x1b3c37086430d5a 0x7c21b80d50002 0x16c36c402d81fe)))) (q (q (q (w 0x1b3c37086d30d02 0x3fc21b801f00ca 0x16ba02dc0010f1e 0x2c401985b9011e) (w 0x4cc3ba40ff816a 0xb400f805b038a 0x9ba016c07500b2 0x8f41b18509073a)) (q (w 0x9e439e88510a8e 0x1b3c02988570646 0x12941af86e10d02 0x35403a8001098a) (w 0x5ac43b81c1003e 0x4ce20b86d880b7 0x16e032801f00b6 0x16dc0ab87370989))) (q (q (w 0x1a0401185fd01ee 0x1b8432186ad0da6 0x124c16a80010297 0x6bc0dc81eb0266) (w 0x7c06a805b0346 0x24c367405b805a 0x1b84340845f0a3e 0x7c06a807506be)) (q (w 0x4ca02dc05b00ca 0x16e02d8093803e 0x52a0bcc16b0ae1 0x6e40f5849305aa) (w 0x70c0d781c30346 0x7362c38652832f 0x65e00081970265 0x7ac1af845f0295))))) (q (q (q (q (w 0x35400f802d032e 0x16c0e181a300ea 0x16e00f81330002 0x1c4439a80230c19) (w 0x35634786c70cb6 0xaea0a5c22d0db5 0x65e0e283170bee 0x16a0edc123068d)) (q (w 0x5ac0ed873b1006 0x24a016c05b005a 0xb6016800100ee 0x16e3ef8315070d) (w 0x2302049c0770ae1 0x194c1df820d0476 0x195a0edc8770352 0xf40f441e58246))) (q (q (w 0x4b40028112807b 0x406181328227 0x64a00fc01f005a 0x50c2ef402d82d6) (w 0x4c40f481c3038a 0x7ce00084f68327 0xbe40cc826b0075 0x125418a83330586)) (q (w 0x7d626283b10ade 0x41af816b069a 0x7c30e862700ea 0x18aa0fbc01f036e) (w 0x7c3c78203882e 0x8041bc42138002 0x724269811b0ac2 0x121c24481e103be)))) (q (q (q (w 0x1e643a184b3095e 0xc041b185490a96 0x189430883c50a3e 0x187a08dc2e90c66) (w 0x1fec08d84ab0026 0xba430b82130c5e 0x107400f81f70c62 0x169a009c001098a)) (q (w 0x4c06c80cd014a 0x7c0db801f00ea 0x1d606182028027 0x4e00f80010026) (w 0x400980770405 0x79402d4013803e 0x16e0ab85e0803f 0x170a066c85908c9))) (q (q (w 0x1ca43758157099a 0x15c42c985eb0d12 0x40b5878f082e 0x5a40cf40d98026) (w 0x1c2c01186088237 0x1cbc34586c10caa 0x175c02d85f28393 0x7ac0cd807b0b46)) (q (w 0xec424a81cd03d2 0x77e20985ec80b7 0x69408641e18026 0x68c20981c8821b) (w 0x1d6407f80650386 0x3cc1e983630aa6 0x78427d835f03d6 0x1294009805b0393))))))) (q (q (q (q (q (q (w 0x15f406c8001098a 0x173426c833080b7 0x2942a985470a92 0x55c2be85a306c6) (w 0x17cc2f785e10646 0x21c34140a58bae 0xcc05986710bf2 0x154c3ac810d05b2)) (q (w 0xd7c42c83d306c6 0x131425280a500b6 0x33400980d90002 0x36400980a5099a) (w 0x16e00084c5094a 0x129402d857d0391 0x17aa02dc001098a 0xadc0e64087882e))) (q (q (w 0x181a052c3b1092a 0x1c9439385c30ada 0x2ce20b80a90d12 0x21c26680a510b2) (w 0x4c00084c50956 0x1732066c05b01b2 0x3340bc40d98842 0xb6c33d405b80b6)) (q (w 0x22ec000878f0266 0xd92066c05b05aa 0x1cf43cc854704aa 0xc8c06b848f09da) (w 0x1bc4042805481af 0x1cd434785c90c1a 0x1a042c780d68267 0x1b8436786ad0da6)))) (q (q (q (w 0xb8417282db0b6e 0x21641e9813301af 0xf142528183099a 0x4262841d06be) (w 0x33402d82d51176 0x3340098086819b 0x13b428287ee8307 0x17f437081a50d02)) (q (w 0x19ec16d810d0db2 0x60c26688590536 0x16c16a88bb019a 0x60e000878e819b) (w 0x7a20d2c0cd03c1 0x1fb442e41c9898e 0x7241138481073a 0x124c24a818302d6))) (q (q (w 0x3341af800105aa 0x7860d284fb00b6 0xf4c09982db0561 0x7de42c835f094a) (w 0x1312100c4130e59 0x3340d2800103ee 0x69427d81e100b6 0x16c066817880b7)) (q (w 0x4c20c85e880b7 0x65e2168196819b 0x6e4249849100f6 0x7a40f5819500c2) (w 0x12143c781e510ee 0x1f7c1f48226834b 0x6940c181c903c3 0x16c000816b019a))))) (q (q (q (q (w 0x68c01180d88307 0x17cc2be801d10ee 0x17942e885db0bae 0x5ac0c184fb06be) (w 0x1ba200ec05b0026 0x1a1c39085c102ae 0xf4c09980d70832 0x13143c784a510b2)) (q (w 0xf14000835f083a 0x1cec02d801d019a 0x33200ec05b02d6 0x34406a402380b6) (w 0x13ec01140cd8c1a 0x7602d866f003a 0x7400988590b9d 0x7421182028047))) (q (q (w 0x35605281b680b7 0x9f40e780290a4d 0x216c1fe82a105ca 0x188412183650ce6) (w 0x133428f85a70536 0x14e43bb862b0c5a 0x167420b841309b2 0x1fec21c859f0b2a)) (q (w 0xcb40f180d50c62 0x16c31780230bea 0x18cc31280130b9e 0x741a6801d0c2e) (w 0x40618086803b 0x72011c01d0026 0x21640114029808e 0x7400080c28047)))) (q (q (q (w 0x30c20b83d0808f 0x16e2568001083a 0x35629088570bfd 0x7402d80010059) (w 0x131424d805e805b 0xe4401684850046 0xa4000801d0186 0x74023866e803b)) (q (w 0x1dc043401d8afa 0x4e009801d0002 0x8e00f803d03b5 0x14a403b80a50cf5) (w 0x4049801c8053 0x74009802902d6 0x12542a840298002 0x70c0a281ed00f6))) (q (q (w 0x22b431b88e30b5a 0x4c014816b035a 0x5ac011402d803a 0x106438f4023803a) (w 0x8e014802d0046 0x14a40d384a900bd 0x74000885900ee 0xe440098023090a)) (q (w 0x4d40a383a08027 0x69c253866e8047 0x1022009c013003a 0x4a014c1e902a6) (w 0x4e00e81f30afa 0x11a417c401d8896 0x1e3c45d856f11b6 0x841408048805b)))))) (q (q (q (q (q (w 0x96441e816f02da 0x12d414f81cf02be 0x78c13680890142 0x13a426c85390f32) (w 0x181c2e186eb09be 0x1a2439486bd0e0e 0x154c2a385490bd6 0xf4c1b18417092e)) (q (w 0x128420e801d0156 0x4c3c7845f098a 0x19bc1af8001005a 0x4da010c0010f1e) (w 0x8dc119881907aa 0x22ec2b782c305f2 0x1b841a086ce805b 0xf634086dd0bfa))) (q (q (w 0x142c08581ef0435 0xf425283c50c8e 0x152426c85390f32 0x117c1b185530a8e) (w 0x12941e987d70722 0x4c00084c5005a 0x8422580ab06be 0x236c18d402d8026)) (q (w 0x2ca023c8bb0ade 0x4c255844b08be 0x4262802d008e 0x532016c35f0042) (w 0x154c26c803d0832 0x15243cc85470a72 0x1261af83d306c6 0x45c055849305aa)))) (q (q (q (w 0x5ac0f288770896 0xf1401680210026 0x16e00084c5094a 0x2ac1af845f0091) (w 0x1314252805b0896 0xb401080130002 0x86016866f078a 0xb62f682dd0db5)) (q (w 0x5ac01080010a29 0x175c16e86808093 0x173416e85fc80b7 0x1cac10d86ec80bf) (w 0x21e20986c10caa 0x136429c8799007a 0xd8c2a985470a92 0x178201ec35f07a6))) (q (q (w 0x68c2c5809f05ba 0xd942b980bd0386 0x167c2ce84d90eee 0x16c05581e30966) (w 0x724113839d00be 0x3c4284849308ae 0x4c000803d05aa 0x1240f583910156)) (q (w 0xd7c1e9816b0042 0x21c158403d803a 0x12941e9803d08be 0x41af8391098a) (w 0x7405580490042 0x840b5873b078a 0x4c076802102f2 0xdc200ec0130972))))) (q (q (q (q (w 0xd04378402180e2 0x1a3c39a860d0e62 0x7c03b8046807b 0xbb41f88646808f) (w 0x117c03880650a16 0x38c1e980e9008e 0x14a406584c50952 0x5ac1af8001003a)) (q (w 0x68c35740498026 0x1c3c37386d50b6a 0xc54024864f0386 0x117c1b185470fe2) (w 0x5ac29480e9008e 0x131425483d30196 0x38c1af801d0002 0x1b422240478026))) (q (q (w 0x17e1ac880880b7 0x842036c3570369 0xef421840878246 0x27e20381e48113) (w 0xd0a050c49d057d 0x48c0c440a58fbe 0x2ce06881768157 0x14ca023c04703d5)) (q (w 0x1f741f381d9071a 0x440cc813e81a3 0x70c0ea80c903d2 0x11c02481a7038a) (w 0x4c0b58001003a 0xfc064404783d6 0x129c0238178807f 0x26a00ec01d034e)))) (q (q (q (w 0x38c06581a70936 0x4061801d0026 0x15c2023c1eb003a 0x5ac00e8047080e) (w 0x164400e80010186 0xb12023c01d0002 0x1bda024c04701de 0x11c077809b8832)) (q (w 0x1eac2ba83cc8193 0x19418a864e81af 0xa8c06b85310b1a 0x12a437c86e307a6) (w 0x116436886f500ee 0x35e26287010dfa 0x1b8a06cc0470fcd 0x36425280ed8796))) (q (q (w 0x32426280d70d0a 0x116436880e30c02 0x11c07787010dfa 0x1b44074845b0dfe) (w 0x126024804701de 0x124064c78f0fd1 0x12602380ef02d6 0x1fa206bc8030cd5)) (q (w 0x3bc024816b0186 0x5842dd4049808e 0x180407980f70bc6 0x129437182a307fa) (w 0x36403b84c50d0a 0x1bf422c86d10196 0x1a12074c0470e02 0x131403b84a501da))))))))) (q (q (q (q (q (q (q (q (w 0x117c07a86010fd2 0x1bfc22c816b01d2 0x1b4431187010dfa 0x1bb2074c0470092) (w 0x1cac0b2803301f2 0x104c2f685c50c5a 0x77a076c2b102d6 0x80407682b105be)) (q (w 0x12942b4861681db 0x1fec31584c500ee 0x1bca078c6330bea 0xcc2f980a901f2) (w 0x1e2054c3d908b2 0x6f433785eb051e 0x114c2f440f5882e 0x1f6c37487210c0a))) (q (q (w 0xe94147885c8217 0x121c16883a90432 0x3fc27787430f1a 0xff42f940ff82d6) (w 0x19dc2e685e10546 0x129408580ff00ce 0x106426280f500ee 0x3b420b80f10152)) (q (w 0x3c61ee83a68153 0xa3c262883910ba 0x106420b871d0e4a 0x17bc01982970432) (w 0x5ac054862f0b8e 0xf2c2f040a981da 0x131403b84a50886 0x17cc22c84170bd6)))) (q (q (q (w 0x2a416f85cd0bde 0xc9c3cc81408153 0x43436781e309da 0x131403b84a50d02) (w 0x187c2fe84170db2 0xf2054c0a90dc2 0x1eac3cc8077094a 0x13b439384c50a0a)) (q (w 0xcc03380b5082e 0x18c42e485f10dbe 0x3ec08181010152 0xf602480cb01d2) (w 0x11c054c16b0191 0x57405b40b5807a 0x19c0198327052e 0x18ac375868905be))) (q (q (w 0x170c39487230db2 0x14a439385eb0c0e 0x105c209878f0b26 0x3ec01e80490196) (w 0xf605a81010206 0x1be203ac04900ea 0xb7c03c40b58186 0x1c9c2f586d9051e)) (q (w 0x5ac2b881bd0cde 0x40c08080c3082e 0x32c0238417016a 0x164403a803d0092) (w 0x2243b6403d807a 0x68c1f786f70df6 0x162c14384190826 0x115c26c85950922))))) (q (q (q (q (w 0x9b41fe85410a72 0x129437183d30546 0x1c040718601098a 0x11c03b86850dfa) (w 0x1bec17781f48093 0x12420c84130dee 0x11c35a87df02d6 0x11c368803d01b2)) (q (w 0x12420382c48093 0x1482024c047007a 0x2a4024407580ce 0xc9c02a4049808e) (w 0x1f6c34386e900ab 0x18a4390801f094a 0x1cec33785c10c0a 0x7e20c848502d6))) (q (q (w 0x1b6407a82d51175 0x1edc0b585710c56 0xa5445d4079882e 0x1f7c30e862d0762) (w 0x182402a86ec8113 0xd1439785c50d16 0x1dc25280890076 0x131400f808700f2)) (q (w 0x1214065816b0826 0xf43db810301f6 0x5ac0d9804901de 0x21402a401f807a) (w 0x181c2e186890dd6 0x1e3c2c987290c56 0x40c07d8485082e 0x1edc077801f00b2)))) (q (q (q (w 0x7c2c8803d0092 0xd04376401f83d6 0x48c0a386528077 0x1260f886ac807b) (w 0x1ca02ac1870005 0x1540f440598022 0x4ec2b34055803e 0x1540de850d00f3)) (q (w 0x342042c01f0006 0x532043c4a702aa 0x162434540898822 0x224395872f0c12) (w 0xf4c1b185490f32 0x17b403381068153 0x2a407180890c5a 0x2260a5845f0196))) (q (q (w 0x2d637d84110ded 0xb6c34240898112 0x2a40a540b78d02 0x2a416d814a8153) (w 0x1a141da86008153 0x1c0436886fd0dc6 0x32c04488590152 0x2261be83c50096)) (q (w 0x2a639684110e3d 0x7a40c080870112 0x7c001805506fa 0x4408c4089810a) (w 0x13142b383df0f92 0xc04280890276 0x67a042c055003e 0x21a014c4a70052)))))) (q (q (q (q (q (w 0xa60f480290916 0x1e4c018804b0d05 0xb7c22c874b0b0a 0x1a3434586870cee) (w 0x1a3c2eb86810d22 0x12c085408786fa 0x104438e86290dae 0x12c01d408986fa)) (q (w 0x13b428287ab0f32 0xd1431686091102 0x1cbc36d85c50bda 0x21c1be80890e56) (w 0xdf428680290152 0x3bc08080fb00aa 0xa014c0850206 0xb3201dc1bd00f2))) (q (q (w 0x1e41ef87c900b2 0xa401d8003098a 0x7c042810101de 0x1e94001402980aa) (w 0xa600f80290077 0x7aa01dc01f0075 0x1e3c28640298052 0x11240e0404b8052)) (q (w 0x12c26280790276 0x7c0148003030e 0xb6c370402983d2 0xec014404b8e02) (w 0x15614182ca8053 0x21da02cc12308a1 0x7c0014085910e 0x21e2088686803f)))) (q (q (q (w 0xb6c33540898d16 0x1432054c645081a 0x1bea064c0290186 0x34639686db05b6) (w 0x32205bc0b70d1d 0x16403c40c98076 0x7c2c884f7037a 0xec01480c90186)) (q (w 0x7040b881d8803f 0x33c30c40298bbe 0x151420883808077 0x1a8420a86a28187) (w 0xe0420a85548193 0x38e05e857881b3 0x73a074c1b90979 0xe3421740ed8e9e))) (q (q (w 0x23c18240f58716 0x40642b853b01ff 0x3f42f180d30c45 0x3f60c8817a81a7) (w 0x2002070c20b01c1 0x6ac0304107801e 0x43600c86348217 0x215c33a411984ea)) (q (w 0x18f403941338162 0x1f7c2ef81c30382 0x124a09ac315013e 0xf840de413788f2) (w 0x9920a0c271074e 0x5a4429414588e6 0x125400f414b88e2 0x5cc0b88140829b))))) (q (q (q (q (w 0x54e09c875a8283 0x9da0aac10700e5 0x434d41578496 0x57e00282f282bb) (w 0x4ac09281290745 0x74201ac695006a 0xec41c141258346 0x1afc24c876482c3)) (q (w 0x100c0dd864a82cb 0x52c23885d5000a 0x22141c784750a36 0x9940a283b10706) (w 0xef420283a2828b 0xef41d1414b892a 0x614042416d892a 0xd7404b416f8866))) (q (q (w 0x12fc262830d0696 0x5bc0d7849d03ba 0x10cc0b6816309fa 0x12541dd80f50296) (w 0xd434a8145004e 0x3540998682806b 0x35603881c4812f 0x3d616f8067059d)) (q (w 0x7a2099c36102f5 0x122c26184cb0052 0xd8a095c12b0053 0x1e5c01841458646) (w 0x1172018c2dd06ce 0x52e13982750466 0x43c05783950881 0x22c26484ff0a3a)))) (q (q (q (w 0x1a4035808f011a 0x15c11582a3059e 0x1a609c854480af 0x3c2a2406b838a) (w 0xdb4352406b80d6 0x1c340bd81c10352 0x1a6034806b0d86 0x412035c0cf0d35)) (q (w 0x22e25b833d070a 0xefa01ac5230069 0x78424881230476 0x11ec0a3876a811b) (w 0x33e17a8072815f 0x122c087c6130089 0x6740b1c53303d2 0x5b63ef800f0352))) (q (q (w 0x1f7c00781a902c5 0x1f7c08781e882c7 0x1664231410f801e 0x3c0b68163021e) (w 0x83411d8320801f 0x6a40d68653077e 0x58e0c28532821f 0x36420a83f702c9)) (q (w 0x18ea0b2c3810f82 0x22bc112400f801e 0xabc24e864707da 0x142c03281a3098a) (w 0xddc3b48209035a 0x1da40df87cd0702 0xbb406081ad0a16 0x5b403b855482db))))))) (q (q (q (q (q (q (w 0x199a007c00f0182 0xe0406c84190eb6 0x3c3b481bf0f9a 0x7ec0fc8276801f) (w 0x3661ab82f88183 0x18c1a9835901c1 0xbc401585370212 0x194c16180d90416)) (q (w 0x51c0c584950922 0x1f40e9814f0222 0x1d6c3628133020e 0x1c40df81a9035a) (w 0x1f7c007806f0022 0xcc20985c48057 0x414051835280c7 0x8fc0f481eb0236))) (q (q (w 0x184c0f640d9880e 0xec035862281c3 0x32c06980e10077 0x90401a872080d7) (w 0x1c39d8419026a 0xac3ef84c300de 0x1c433781ad06fa 0x81400240e1801e)) (q (w 0x7a40ae4005877a 0x194c002810f028e 0x6a433780e1095a 0xdf43ef83570986) (w 0xac00181ad001e 0x1b4411286e2800b 0x6b40d180010dfa 0xb14209802c8003)))) (q (q (q (w 0x1bc00180650002 0xe941ba83b106b2 0xac1ab8005074e 0x60078017037e) (w 0x9e40184005855e 0x4403b81568057 0x3c0028001002e 0x9d41b587e28003)) (q (w 0x71432780a4800b 0x6a40d685330cae 0x2ec11f400f8002 0x4f400e8648805b) (w 0xc540ed81c50006 0x122c09081ad0002 0x18c07c86e281c3 0x1bf42f186d10512))) (q (q (w 0x184c00e81050c46 0x7ac035800300fa 0x6a4261831503d2 0x2c22f81290242) (w 0x18e07081ad0916 0x5a430980d90141 0x4840d481ad03d2 0x1ae245800b0252)) (q (w 0x8fc0f580bb00c5 0x1ac01681ea80c7 0xe9439d402d80c6 0x11fc1048769002e) (w 0xf5c011873a80c7 0x18c25e80a30a6a 0x408283c7001a 0x64c0a181470c26))))) (q (q (q (q (w 0x200c00581eb03d2 0x4c429984cb013a 0xb40d481ad0986 0x3400e82c4801b) (w 0xeac0548080803b 0x2403c82830e0a 0xe2438985b50dea 0xa40c6818700d2)) (q (w 0x6a40d6801d0006 0x7ac065800d005a 0x11c26d400983d2 0x24401818f0cd6) (w 0x2601681a903d2 0x242428303001d 0x10d2004c02d001a 0x14b2006c12b025e))) (q (q (w 0x4fc0ac811f02c2 0xc0c00684c3086a 0x2fc039401d890a 0x70c2a781eb0053) (w 0x130c3d0800d0016 0x9ea006c0090382 0x26004800d0d6e 0x1432006c18f0a7d)) (q (w 0x1e940b8837d07ce 0x7a40dc81c10aae 0xb626184bb08de 0x132c016848b0869) (w 0x1ba2016c4c30f3a 0x18a432686d700ae 0x104421281d10e3a 0x1fc426a80490112)))) (q (q (q (w 0x153413c84d90f26 0x159c11085530a8e 0xf6c1eb834b06c6 0x414045845f0292) (w 0xe3403781070022 0x32c0d884cb07de 0x1940f4818d02fe 0x68c0f581c5017e)) (q (w 0x1e940dc83ff0356 0x3a418e8009005a 0x12621d84c30382 0x1b6c04583f10dd9) (w 0x1cac21d806f01a2 0x7a40c680cb0092 0x7ac0e280bf00ca 0xc7401687a50356))) (q (q (w 0x12626181c101d2 0x12400387cd02c9 0x7ec10382668093 0x5c421d84c303fe) (w 0x7a43d280490272 0xb4265838d086a 0x16ac378402d8916 0x1d641ae83590c62)) (q (w 0x1b7c22f83630aa6 0x7ac06580f30be2 0x2434780e70646 0x9ea024c02d0e6a) (w 0x12436480cd0346 0x18c2024c009005a 0x1002024c04906ba 0x61c097805903fa)))))) (q (q (q (q (q (w 0x104433c40578986 0xe2c006870d0ede 0x3602b85d5086a 0x68c0d5858b0c15) (w 0x18bc0f183f280b3 0x70c03280b10bea 0xa8c3ac84d900b2 0xd8c3be85530a92)) (q (w 0x19cc261877505b6 0x1ccc0d581c280b3 0x1df405982a300ca 0x12c319860f0dc2) (w 0x1d7c25c867300b2 0x12e016804910b2 0x16603a835d0c65 0x183c22585ab0c65))) (q (q (w 0xd8c2a9875900b2 0x1662f981670dc2 0xb343d281390185 0x1d6442b8065038a) (w 0x187c031c3630aa6 0x1a60258049089e 0x17f41b1805d0a91 0x1a4225844f1082)) (q (w 0x17602582fd0092 0xf2431681cb0c5d 0xb6c031835d0f4a 0x34025805900ba) (w 0xc01680490afa 0x19c370404b8012 0x1ecc04780550816 0x7a42f981670c66)))) (q (q (q (w 0x7ac42c844b01ee 0xbf4025832307a6 0x12e001802d0afa 0x1a340d58557010d) (w 0x1a2c34080f50546 0x3442c87a50bae 0xc8c1b185470f26 0x1242be804b0d22)) (q (w 0x1260048003005a 0x6ac0e18065012d 0xa8c34040558012 0x17e405380550d1a) (w 0x1d6400682fd0092 0xd8c2a385390aa6 0x15f402586910646 0x360048003005a))) (q (q (w 0x12c006835d0c2d 0x2402580b70012 0x79a006c0030916 0x1d7c324404990ae) (w 0x153c0a481248097 0xa202ac1390e8a 0x1b8c04780550096 0x19402484ed0a0a)) (q (w 0x1a1406580bf0c46 0x2d2014c3590012 0x7ac01482cd0f4a 0x5c412f850c8053) (w 0x15940f4837d005a 0xb343d281b90356 0x122c26181c50386 0xd6437640498052))))) (q (q (q (q (w 0xd64374404b8822 0x5ac006804b00ab 0x17e2025c18f0052 0x175c29c8859014e) (w 0xa0c35d80310a8e 0x16bc30b86810546 0x1a2c34686910d06 0xa8c191810080b3)) (q (w 0x1bb4316872b0db6 0x16602c84110f66 0x1644128261117d 0xa40b580090986) (w 0x6340c780bf00ca 0x12c1ac80cb0092 0x11d403d802e80b3 0x152013c4c3004e))) (q (q (w 0x1c843a8862900a6 0x12c01380590d0e 0xa4004818f031a 0x32c02480bf00ca) (w 0x1d7c08f402783d2 0xbe013813b0f9a 0x12e1e1844d0441 0xedc17c87ed0281)) (q (w 0xe9c1f0804b0926 0x4400b815b0f8e 0x48c004807302aa 0x155c0d581b9031e) (w 0x63402480bf005e 0x9c09d87cd0836 0x122c260402783d6 0xd6403f402f804e)))) (q (q (q (w 0x24016800d00ae 0x9c014848b02d6 0x34265802e801b 0x4c01180b4801b) (w 0x2740e08491088e 0x50c0a3803d0332 0x10d4006800303d2 0x89a009c4850606)) (q (w 0x7a405581430616 0x2421a8013080e 0x1b42009c4850606 0xa013c85700ce) (w 0xc540068029858a 0x3400180470026 0x3402380028027 0xbe0238622805b))) (q (q (w 0xa600180470051 0x21ec069403d801a 0x2c01e835d0196 0x35c01e4049801a) (w 0x19c06d858c8097 0x10cc22f86d104d2 0x10643f486f707f6 0x13bc3c6804b032a)) (q (w 0xbc1ac86e3004e 0xf4001801306ba 0x2c2f180090d0a 0xc0238049001a) (w 0x343f44013801a 0x9e0068003008e 0xbe09184c3041d 0x12441be80250071)))))))) (q (q (q (q (q (w 0x49c261802f0ade 0x117c07c86d0804b 0x66c06585bb0066 0x178c00181e903d6) (w 0x188c37e800d0016 0xb433e80250dc6 0x9c004800d0026 0x6ac12888768017)) (q (w 0x130c016867d0016 0x9c0098123001a 0x1b0a005c35906ba 0xcd40a6401382c2) (w 0x5409d81750b32 0x1ea400684c4804b 0x122c09785de801b 0x22013c1c50386))) (q (q (w 0x122c030402d86ae 0x70c2b2812f0372 0xbe00f8485038a 0x7ec0a683370ead) (w 0x7c3ef87fd066a 0x5c40ba81e108ee 0x7c00a813b0ab2 0x1400b81148067)) (q (w 0x1f34156800582fa 0x7ac09b81b9011a 0x7c01981c1044e 0x10c0394033831a) (w 0x1f341d38005002e 0x230c03d823b077e 0x7c11381eb026e 0x160068499037a)))) (q (q (q (w 0x15640ba847506c1 0x7c3ef8033000a 0xd82002c187031a 0x7042ac817508d6) (w 0x61c0c080050216 0x1f7c242802f03d2 0x5408e4005803e 0x540a185630182)) (q (w 0x12941e586ec801b 0x1cac345872f0f6a 0xbe20985710c12 0xdca006c00d03d1) (w 0x40c148806d0296 0x340e484130df6 0xc023801f0fbe 0xce0778238801b))) (q (q (w 0x540f580bd0089 0x7a402681ea8073 0xb12006c00d0072 0xe602381eb0206) (w 0x1c00880170ead 0x45c24980cf05d6 0x131c28a8226800f 0xc006803903d2)) (q (w 0x7c3ef8006801b 0x124c22b802e800f 0x7ac3dc80fb06d6 0x4f41c887a90006) (w 0x1e3c05281cd073a 0x7142b880eb0386 0x1d4a017c01f001a 0xe6081829109e6))))) (q (q (q (q (w 0xe40f580ef005d 0x2940e683b7073a 0x1f7c2b880eb0f1e 0x7c00681c3038a) (w 0x140018047058a 0x35405e833e800b 0x34003809a801b 0xeec0f581e9085a)) (q (w 0x71408b856f0922 0x131400f80470382 0x15bc0cb4007800a 0x6fc0d581b90b0e) (w 0x54009843a801b 0x107400681c3010a 0x654089400d83d2 0x7c00687df03d2))) (q (q (w 0x200c0028003000e 0x1600287a5000a 0x1e00283570015 0x1400383570079) (w 0x1400484f6800b 0x75c05c8024800f 0x3c0e081e902e2 0x7ac014848b004e)) (q (w 0x24003801f0fbe 0x423e4007800a 0x7ac3db802701de 0xd5c002801f0fbe) (w 0x1c1ab8093000e 0x40e24007800a 0xda400440018382 0x40f584f10a52)))) (q (q (q (w 0x260028007062a 0x236c019807b0635 0x1e9404288bb0ade 0x27c00e81e900ee) (w 0x3c31e81c30012 0x7ac2038001062a 0x7c00380050fbe 0xdc2000c005005a)) (q (w 0x16c419d80dd00b6 0x431d40058196 0xb6c1b140078c6e 0x2e1ae87728013) (w 0x57a006c35d007d 0x101c01a400f825a 0x760c581628027 0x9d400982351061))) (q (q (w 0x2bc46a81730482 0x1dac23d83f70932 0x4e34f86950852 0xd74139857f1055) (w 0x38c005401f8086 0xb22005c6950f46 0x9600580950086 0x78c0a480ed06c9)) (q (w 0x1e0c355817d0d36 0xa9413c8019063a 0x109c02f837f0e72 0x1a5406580250492) (w 0x20c021835d0d3e 0x2442fd80950cfe 0x258016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193),(1,1425454),(2,8265006115324231950369),(3,1990843),(4,12987052816778924843040),(5,105564861620378),(6,87421510402183),(7,8412526041763293757582),(8,1171591),(9,5132046387855686593120101897601168),(13,891808944158212231),(14,8892357563211104788655),(15,8080624278167113425031),(16,10738720903),(17,127008761061545),(18,66196437121199251855237255),(21,517493696617681101193253953558),(24,284755528844462396549617623062),(29,1008911880251703329),(47,129207314727054),(59,15772401851),(62,1026919682966642856),(100,15705358528),(113,873794545783136407),(120,9261323997921844707494),(126,1085463728604979342),(127,12765561280206010277919),(134,1630343),(140,122059750490247),(162,12987070831177367224352),(169,1058448728514478215),(173,1053944579131490446),(174,123160269160495),(222,16242262243),(280,75566534722570091492491406),(325,34760011924706101771681818),(356,1053944579131293831),(412,1062978720112394410),(424,12987016787981636993041),(429,15705047087),(440,87971601760391),(446,16242229475),(470,97867676196999),(480,1094503917571063974),(506,132506252296327),(517,29319698112917294823981078),(527,15436611758),(541,1589382),(619,3514655),(620,3547451),(629,11879653526),(640,11141324935),(647,1425521),(653,1085492868750647490),(668,3383643),(683,15503605935),(693,15503999111),(715,1085496717578076284),(797,1572998),(930,96218677297287),(940,3547423),(943,11745304711),(959,114362766712991),(962,111063963394207),(967,16309379294),(970,127005539819670),(977,96217939001494),(997,15503376519),(1035,96218677321870),(1044,1126029663980224636),(1069,12765709902292852490266),(1088,10551929440373620023313),(1119,136905506881717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x5400b805f02b5 0x2540128371002b 0x2e31d80430016 0x9634a80e30f45) (w 0x9e35084110d49 0x146c1f282a906f9 0x5ec0ad80270856 0x7c13b82230032)) (q (w 0x18ec00583110626 0xd7434f8695012a 0x18ea005c0250086 0x3140638095002a) (w 0x2e021835d0016 0x1634d80050c75 0x68200ac75f0875 0x10c40b833902d2))) (q (q (w 0x54427581a0803f 0xd740638051003e 0x8c200fc0010086 0xd5c0ae4025894a) (w 0xb601286988053 0xf84353802b04e1 0x1a8c11183a70782 0xec033840f004e)) (q (w 0x64435280150bb2 0xc09c874502f6 0x57430c869b0d32 0x1a541ae835706b2) (w 0x1a8a00ac0370002 0x1a640418025081e 0xec16e80310816 0x1a7c032806f0bb2)))) (q (q (q (w 0x434d80ad0d2a 0x943e58026804b 0x9e414982910d4a 0x18ec00a803704ea) (w 0xa012c0010d4e 0x1a84013841901fa 0x18ec08680248057 0xaa012c0010d2e)) (q (w 0x6601b82230032 0x13c352801b0a1d 0x8400c82750526 0x5401b80250c32) (w 0x6600086970c76 0x176200dc78f0d45 0x103c35240258a02 0x5400d80010526))) (q (q (w 0x5408c80010c76 0x431d80370d2e 0x401440158032 0x6e02082c88033) (w 0xa014c00106b5 0x431d80290036 0x1864038800c8037 0x360008083011e)) (q (w 0x4a014c85b1051 0x1aac35282790f2a 0x5141a883670346 0x14e426c854703a2) (w 0x1a6c16e80290a82 0x37c07280a30bb2 0x843d180cb0132 0x5242d8835d00e2))))) (q (q (q (q (w 0xf6c1f183e1047a 0x1a6400681390e8a 0x431d867f0492 0x17640d183ac8027) (w 0x1d6426c888103a2 0x9a014c1490002 0x6ac007801d0046 0xa7415186a708aa)) (q (w 0x186401485410612 0xf8c34c800d0026 0x1a7c11e824907c2 0x1040bd867f0b62) (w 0x18ec09c874502a2 0x92007c01b0002 0x74428384d71102 0x52433f85b10346))) (q (q (w 0x431d81390e8a 0xc7419185968027 0xb5445f86a6803b 0x241b182a30d52) (w 0x1a6c002801d01fe 0x1a7c03e81a107ea 0x155c01340058002 0x154c00980050316)) (q (w 0x5ec33f85b10052 0x4e43a281510082 0x3c00d80010c76 0x7414586a6800b) (w 0x176434d878f05ba 0x26400f80df01ca 0x1dfc3d182190446 0xd7403880210f0a)))) (q (q (q (w 0x18ec020813902f6 0x12004c0010d32 0x2430c80290a82 0x1d1433f85b10d32) (w 0x6c000863b0272 0x4c0e34005801e 0x2c02f8619002e 0x18ec0208139000a)) (q (w 0xb2002c01b0002 0x1a5434f8083001a 0x18ec02080050002 0x1600d80010cfe) (w 0x9da004c001083d 0x4f411184c501e2 0x4400180190012 0x431d801b000a))) (q (q (w 0xc00c8076800b 0x434b8015000a 0xc02081528007 0x1a5c00a80050c76) (w 0x15ac06440038002 0xc0038001037a 0x1a5c31d8015000a 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h55 h61 h69 h73 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u34 Z1719 34),Z2789,Z3952⟩,⟨(R Z617 u92 92),Z2029,Z3016,(R Z4054 u107 107)⟩,⟨Z822,(R (R Z2297 u47 47) u61 61),Z3561,Z4140⟩,⟨Z1210,(R u34 (R u18 Z2551 18) 34),Z3849,Z1210⟩⟩,⟨⟨Z159,(R u103 Z1779 103),(R u55 Z2862 55),Z3971⟩,⟨Z695,Z2070,(R u127 Z3162 127),(R Z4073 u32 32)⟩,⟨(R u82 Z906 82),Z2331,Z3661,Z4157⟩,⟨Z1234,(R (R Z2642 u119 119) u123 123),Z3881,Z1234⟩⟩,⟨⟨(R u103 Z345 103),(R Z1875 u39 39),(R (R Z2938 u59 59) u61 61),Z3992⟩,⟨Z768,(R u98 Z2154 98),(R (R Z3229 u94 94) u128 128),Z4095⟩,⟨(R u18 Z985 18),Z2368,Z3741,(R u18 Z985 18)⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2697,Z3912,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z498,(R u98 Z1938 98),Z2989,Z4018⟩,⟨Z805,Z2235,Z3420,(R Z4123 u107 107)⟩,⟨(R u18 Z1094 18),(R (R Z2456 u47 47) u64 64),Z3800,(R u18 Z1094 18)⟩,⟨Z1509,Z2745,Z3930,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u98 Z1732 98),Z2802,Z3957⟩,⟨Z628,(R u103 Z2040 103),(R (R Z3094 u59 59) u64 64),Z4060⟩,⟨Z828,(R (R Z2302 u47 47) u61 61),Z3596,Z4144⟩,⟨Z1214,(R u98 (R u82 Z2577 82) 98),Z3860,Z1214⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1800 34),Z2898,Z3975⟩,⟨(R Z721 u94 94),Z2096,(R u127 Z3166 127),(R Z4077 u32 32)⟩,⟨(R u82 Z912 82),Z2341,Z3690,Z4161⟩,⟨(R u91 Z1262 91),Z2647,Z3898,(R u91 Z1262 91)⟩⟩,⟨⟨Z378,(R u103 Z1892 103),Z2956,Z4000⟩,⟨(R Z776 u95 95),(R u98 Z2163 98),Z3319,Z4100⟩,⟨Z1023,Z2374,Z3759,Z1023⟩,⟨Z1414,(R u55 Z2703 55),Z3916,Z1414⟩⟩,⟨⟨Z525,(R u103 Z1986 103),Z2994,(R Z4023 u107 107)⟩,⟨Z809,Z2242,Z3458,Z4127⟩,⟨(R u82 Z1115 82),Z2468,Z3818,(R u82 Z1115 82)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z2749 u119 119),Z3934,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),(R u63 (R u55 Z2811 55) 63),Z3961⟩,⟨Z648,(R u103 Z2046 103),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),Z2320,Z3633,Z4149⟩,⟨Z1218,Z2594,Z3866,Z1218⟩⟩,⟨⟨Z305,(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64),Z4083⟩,⟨Z949,Z2356,Z3718,Z4165⟩,⟨Z1288,Z2678,(R Z3903 u32 32),Z1288⟩⟩,⟨⟨Z399,(R u34 Z1911 34),(R Z2961 u123 123),Z4007⟩,⟨Z781,(R (R Z2195 u47 47) u59 59),Z3327,(R Z4115 u107 107)⟩,⟨Z1053,Z2379,Z3763,Z1053⟩,⟨(R (R Z1473 u31 31) u61 61),(R u55 Z2712 55),Z3920,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u91 Z555 91),(R (R u103 Z2007 103) u119 119),Z3001,Z4027⟩,⟨Z814,Z2266,Z3465,Z4131⟩,⟨Z1156,(R Z2485 u128 128),Z3829,Z1156⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2755,Z3938,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1746,(R u63 (R u55 Z2824 55) 63),(R Z3966 u32 32)⟩,⟨(R (R Z669 u69 69) u73 73),Z2054,(R u127 Z3152 127),(R Z4069 u32 32)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2326,Z3641,Z4153⟩,⟨Z1226,(R u55 Z2606 55),Z3875,Z1226⟩⟩,⟨⟨(R u103 Z335 103),(R u98 Z1837 98),Z2922,(R Z3987 u32 32)⟩,⟨Z751,(R u34 Z2137 34),(R Z3224 u128 128),Z4091⟩,⟨(R u91 Z960 91),Z2361,Z3733,(R u91 Z960 91)⟩,⟨(R u82 Z1323 82),Z2682,Z3908,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1924 34),Z2966,Z4012⟩,⟨Z790,Z2228,Z3339,(R Z4119 u107 107)⟩,⟨(R Z1072 u69 69),(R u127 (R u103 Z2422 103) 127),Z3769,(R Z1072 u69 69)⟩,⟨(R (R Z1495 u94 94) u95 95),Z2734,(R Z3925 u32 32),(R (R Z1495 u94 94) u95 95)⟩⟩,⟨⟨Z590,Z2011,Z3010,Z4031⟩,⟨Z818,(R Z2271 u107 107),Z3496,Z4136⟩,⟨(R (R Z1179 u95 95) u119 119),Z2511,Z3840,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2782,Z3945,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R Z1729 u2 2) 34),Z2793,Z3954⟩,⟨Z618,Z2031,Z3017,Z4055⟩,⟨Z823,(R Z2298 u47 47),Z3589,Z4141⟩,⟨Z1211,(R u34 (R u18 Z2557 18) 34),Z3854,Z1211⟩⟩,⟨⟨(R u1 Z195 1),(R u103 Z1791 103),(R u55 Z2865 55),Z3972⟩,⟨Z701,Z2076,(R u127 Z3163 127),(R Z4074 u32 32)⟩,⟨(R u82 Z907 82),Z2332,Z3663,Z4158⟩,⟨Z1235,(R Z2643 u119 119),Z3895,Z1235⟩⟩,⟨⟨(R u103 Z346 103),(R u103 Z1880 103),Z2945,(R Z3995 u107 107)⟩,⟨(R Z773 u95 95),(R u98 Z2157 98),(R u127 Z3255 127),Z4096⟩,⟨(R u82 Z997 82),Z2369,Z3745,(R u82 Z997 82)⟩,⟨(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2699,Z3913,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1942 98),Z2990,(R Z4019 u32 32)⟩,⟨Z806,Z2236,Z3434,Z4124⟩,⟨(R u82 Z1103 82),(R (R Z2458 u47 47) u64 64),Z3810,(R u82 Z1103 82)⟩,⟨Z1510,Z2746,Z3931,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1735 98),Z2804,Z3958⟩,⟨Z631,(R u103 Z2042 103),(R (R Z3096 u59 59) u64 64),Z4061⟩,⟨Z830,Z2303,Z3613,Z4145⟩,⟨Z1215,(R u98 (R u82 Z2583 82) 98),Z3861,Z1215⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1802 34),Z2901,Z3976⟩,⟨(R Z722 u94 94),(R (R Z2112 u73 73) u107 107),Z3175,(R Z4078 u32 32)⟩,⟨(R u82 Z914 82),Z2343,Z3691,Z4162⟩,⟨(R u91 Z1265 91),Z2652,Z3899,(R u91 Z1265 91)⟩⟩,⟨⟨Z386,(R Z1903 u69 69),Z2958,Z4004⟩,⟨Z777,(R (R Z2191 u47 47) u59 59),Z3321,Z4101⟩,⟨Z1038,Z2375,Z3760,Z1038⟩,⟨Z1453,(R u55 Z2704 55),Z3917,Z1453⟩⟩,⟨⟨Z530,(R u103 Z1991 103),Z2995,Z4024⟩,⟨Z810,Z2261,Z3460,Z4128⟩,⟨Z1129,Z2479,Z3820,Z1129⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2750 u119 119),Z3935,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1740 98),(R u63 (R u55 Z2815 55) 63),Z3962⟩,⟨Z654,(R u103 Z2047 103),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4065 u32 32)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2321,Z3635,Z4150⟩,⟨Z1222,(R u55 Z2595 55),Z3868,Z1222⟩⟩,⟨⟨Z308,(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),Z3980⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z2122 34),(R (R Z3200 u61 61) u64 64),Z4084⟩,⟨(R u91 Z951 91),Z2357,Z3719,Z4166⟩,⟨(R u18 Z1297 18),Z2679,Z3904,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z408 1),(R u34 Z1916 34),(R Z2962 u123 123),Z4008⟩,⟨Z782,(R (R Z2196 u47 47) u59 59),Z3328,(R Z4116 u107 107)⟩,⟨Z1058,Z2380,Z3764,Z1058⟩,⟨Z1490,(R u55 Z2716 55),Z3921,Z1490⟩⟩,⟨⟨(R (R Z560 u73 73) u107 107),(R (R u103 Z2008 103) u119 119),Z3003,Z4028⟩,⟨Z815,Z2267,Z3467,Z4132⟩,⟨Z1158,(R Z2486 u128 128),Z3833,Z1158⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2767,Z3939,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨Z139,Z1754,(R u55 (R Z2829 u39 39) 55),Z3967⟩,⟨Z671,Z2063,(R u127 Z3153 127),(R Z4070 u32 32)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2328,Z3642,Z4154⟩,⟨Z1228,Z2623,Z3876,Z1228⟩⟩,⟨⟨(R u103 Z336 103),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),(R Z3988 u32 32)⟩,⟨Z754,(R u98 Z2145 98),(R (R Z3225 u94 94) u128 128),Z4092⟩,⟨(R u91 Z961 91),Z2363,Z3735,(R u91 Z961 91)⟩,⟨(R u82 Z1334 82),Z2690,Z3909,(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1932 98),Z2971,Z4013⟩,⟨Z792,Z2229,Z3341,(R Z4120 u107 107)⟩,⟨(R Z1074 u69 69),(R u127 Z2424 127),Z3773,(R Z1074 u69 69)⟩,⟨(R (R Z1496 u94 94) u95 95),Z2736,Z3926,(R (R Z1496 u94 94) u95 95)⟩⟩,⟨⟨Z598,Z2025,Z3012,Z4032⟩,⟨Z819,(R Z2273 u107 107),Z3521,Z4137⟩,⟨(R (R Z1180 u95 95) u119 119),Z2525,Z3841,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2783,(R Z3946 u32 32),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1730 98),Z2794,Z3955⟩,⟨Z621,(R Z2034 u39 39),Z3071,Z4056⟩,⟨Z825,(R (R Z2299 u47 47) u61 61),Z3591,Z4142⟩,⟨Z1212,(R u34 (R u18 Z2560 18) 34),Z3858,Z1212⟩⟩,⟨⟨(R u1 Z207 1),(R Z1796 u107 107),(R Z2885 u64 64),Z3973⟩,⟨(R Z718 u94 94),Z2077,(R u127 Z3164 127),(R Z4075 u32 32)⟩,⟨(R u82 Z909 82),Z2333,Z3665,Z4159⟩,⟨(R Z1256 u27 27),(R (R Z2645 u119 119) u123 123),Z3896,(R Z1256 u27 27)⟩⟩,⟨⟨(R Z347 u69 69),(R u103 Z1881 103),Z2946,(R Z3996 u107 107)⟩,⟨(R Z774 u95 95),(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4098⟩,⟨(R u82 Z1000 82),Z2370,Z3756,(R u82 Z1000 82)⟩,⟨(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2700,Z3914,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1943 98),Z2991,Z4020⟩,⟨Z807,Z2240,Z3452,Z4125⟩,⟨(R u82 Z1108 82),(R (R Z2459 u47 47) u64 64),Z3813,(R u82 Z1108 82)⟩,⟨Z1519,(R Z2747 u119 119),Z3932,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1736 98),Z2805,Z3959⟩,⟨Z633,(R u103 Z2043 103),Z3111,Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),Z2306,Z3620,Z4146⟩,⟨Z1216,(R u98 (R u82 Z2586 82) 98),Z3863,Z1216⟩⟩,⟨⟨Z300,(R u34 Z1810 34),Z2904,Z3977⟩,⟨Z724,(R (R Z2114 u73 73) u107 107),Z3177,(R Z4081 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2345,Z3697,Z4163⟩,⟨(R u91 Z1274 91),Z2664,Z3900,(R u91 Z1274 91)⟩⟩,⟨⟨Z387,Z1905,(R Z2959 u123 123),Z4005⟩,⟨Z778,(R Z2192 u47 47),Z3323,Z4102⟩,⟨Z1046,Z2377,Z3761,Z1046⟩,⟨(R (R Z1470 u31 31) u61 61),Z2706,Z3918,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u91 Z544 91),(R u103 Z1997 103),Z2997,Z4025⟩,⟨Z811,Z2262,Z3462,Z4129⟩,⟨(R u55 Z1133 55),(R Z2482 u128 128),Z3821,(R u55 Z1133 55)⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2752 u119 119),Z3936,(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1742 98),(R u63 (R u55 Z2817 55) 63),Z3963⟩,⟨Z660,Z2051,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4066 u32 32)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2323,Z3637,Z4151⟩,⟨Z1223,Z2597,Z3873,Z1223⟩⟩,⟨⟨(R Z323 u39 39),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z2126 34),(R (R Z3201 u61 61) u64 64),Z4086⟩,⟨(R u91 Z952 91),Z2358,Z3722,Z4167⟩,⟨(R u18 Z1303 18),Z2680,Z3905,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1917 34),(R Z2964 u123 123),Z4009⟩,⟨Z784,Z2223,Z3335,(R Z4117 u107 107)⟩,⟨Z1064,(R u127 Z2411 127),Z3765,Z1064⟩,⟨Z1492,Z2731,Z3922,Z1492⟩⟩,⟨⟨Z565,(R (R u103 Z2009 103) u119 119),Z3004,Z4029⟩,⟨Z816,Z2268,Z3488,Z4134⟩,⟨Z1161,Z2488,Z3835,Z1161⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2776,Z3940,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨Z146,(R Z1769 u39 39),Z2859,Z3968⟩,⟨Z674,Z2064,(R u127 Z3154 127),(R Z4071 u32 32)⟩,⟨(R u82 Z902 82),Z2329,Z3644,Z4155⟩,⟨Z1229,Z2630,Z3878,Z1229⟩⟩,⟨⟨Z343,Z1852,(R (R Z2934 u59 59) u61 61),Z3990⟩,⟨Z755,(R u98 Z2148 98),(R (R Z3226 u94 94) u128 128),Z4093⟩,⟨(R u91 Z963 91),Z2365,Z3737,(R u91 Z963 91)⟩,⟨(R (R Z1337 u92 92) u94 94),Z2691,Z3910,(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨Z459,(R u98 Z1936 98),Z2972,Z4014⟩,⟨Z795,Z2230,Z3385,(R Z4121 u107 107)⟩,⟨(R u18 Z1081 18),(R u127 (R u103 Z2428 103) 127),Z3794,(R u18 Z1081 18)⟩,⟨(R (R Z1497 u94 94) u95 95),Z2743,Z3927,(R (R Z1497 u94 94) u95 95)⟩⟩,⟨⟨Z604,Z2026,Z3013,Z4033⟩,⟨Z820,Z2276,Z3559,Z4138⟩,⟨(R (R Z1181 u95 95) u119 119),Z2538,Z3847,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2787,(R Z3950 u107 107),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1731 98),Z2795,Z3956⟩,⟨Z622,(R u103 Z2039 103),(R (R Z3092 u59 59) u64 64),Z4059⟩,⟨Z827,(R (R Z2300 u47 47) u61 61),Z3595,Z4143⟩,⟨Z1213,(R u34 (R u18 Z2561 18) 34),Z3859,Z1213⟩⟩,⟨⟨(R u1 Z212 1),Z1799,Z2897,Z3974⟩,⟨(R Z720 u94 94),Z2088,(R u127 Z3165 127),(R Z4076 u32 32)⟩,⟨(R u82 Z910 82),Z2339,Z3670,Z4160⟩,⟨(R Z1259 u27 27),(R (R Z2646 u119 119) u123 123),Z3897,(R Z1259 u27 27)⟩⟩,⟨⟨Z353,Z1886,Z2947,Z3998⟩,⟨(R Z775 u95 95),(R u98 Z2161 98),Z3317,Z4099⟩,⟨(R u82 Z1009 82),Z2371,Z3758,(R u82 Z1009 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u55 Z2701 55),Z3915,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u98 Z1948 98),Z2992,Z4021⟩,⟨Z808,Z2241,Z3456,Z4126⟩,⟨(R u82 Z1109 82),(R (R Z2460 u47 47) u64 64),Z3816,(R u82 Z1109 82)⟩,⟨Z1520,(R Z2748 u119 119),Z3933,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1737 98),(R u63 (R u55 Z2808 55) 63),Z3960⟩,⟨Z634,(R u103 Z2045 103),(R (R Z3118 u123 123) u128 128),Z4063⟩,⟨(R u18 (R u1 Z838 1) 18),Z2310,Z3632,Z4148⟩,⟨Z1217,(R u98 (R u82 Z2587 82) 98),Z3864,Z1217⟩⟩,⟨⟨Z302,(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨Z725,Z2117,(R (R Z3198 u61 61) u64 64),(R Z4082 u107 107)⟩,⟨(R u91 Z948 91),Z2354,Z3716,Z4164⟩,⟨(R Z1286 u73 73),Z2670,Z3902,(R Z1286 u73 73)⟩⟩,⟨⟨Z397,(R u34 Z1906 34),(R Z2960 u123 123),Z4006⟩,⟨Z779,(R (R Z2193 u47 47) u59 59),Z3325,(R Z4114 u107 107)⟩,⟨Z1051,Z2378,Z3762,Z1051⟩,⟨(R (R Z1471 u31 31) u61 61),Z2710,Z3919,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u91 Z546 91),(R (R u103 Z2005 103) u119 119),Z2998,Z4026⟩,⟨Z813,Z2265,Z3463,Z4130⟩,⟨(R u55 Z1145 55),(R Z2484 u128 128),Z3823,(R u55 Z1145 55)⟩,⟨Z1659,Z2753,Z3937,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R Z1745 u66 66) 98),(R u63 (R u55 Z2821 55) 63),Z3965⟩,⟨(R (R Z666 u69 69) u73 73),Z2052,(R u127 Z3151 127),(R (R Z4068 u32 32) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2324,Z3639,Z4152⟩,⟨Z1225,(R u55 Z2600 55),Z3874,Z1225⟩⟩,⟨⟨(R u103 Z333 103),(R u98 Z1836 98),Z2912,Z3982⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z2131 34),Z3220,Z4090⟩,⟨Z953,Z2359,Z3724,Z953⟩,⟨(R u18 Z1306 18),Z2681,(R Z3907 u107 107),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1918 34),Z2965,Z4010⟩,⟨Z786,Z2224,Z3337,(R Z4118 u107 107)⟩,⟨(R Z1070 u69 69),(R u127 (R u103 Z2416 103) 127),Z3767,(R Z1070 u69 69)⟩,⟨(R (R Z1494 u94 94) u95 95),Z2733,Z3924,(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨Z587,(R (R u103 Z2010 103) u119 119),Z3007,Z4030⟩,⟨Z817,Z2269,Z3491,Z4135⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,Z3837,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2781,Z3943,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨Z158,(R u103 Z1778 103),(R u55 Z2860 55),(R Z3970 u107 107)⟩,⟨Z694,Z2065,(R u127 Z3161 127),(R Z4072 u32 32)⟩,⟨(R u82 Z903 82),Z2330,Z3651,Z4156⟩,⟨Z1231,(R (R Z2641 u119 119) u123 123),Z3879,Z1231⟩⟩,⟨⟨(R u103 Z344 103),Z1872,(R (R Z2935 u59 59) u61 61),Z3991⟩,⟨Z757,(R u98 Z2151 98),(R (R Z3227 u94 94) u128 128),Z4094⟩,⟨Z966,Z2367,Z3739,Z966⟩,⟨(R u91 Z1381 91),Z2696,Z3911,(R u91 Z1381 91)⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1937 98),Z2978,Z4016⟩,⟨Z804,Z2233,Z3399,(R Z4122 u107 107)⟩,⟨(R u18 Z1082 18),Z2435,Z3799,(R u18 Z1082 18)⟩,⟨Z1507,Z2744,(R Z3929 u107 107),Z1507⟩⟩,⟨⟨(R Z614 u92 92),Z2028,Z3015,(R Z4050 u32 32)⟩,⟨Z821,Z2281,Z3560,Z4139⟩,⟨Z1182,Z2539,Z3848,Z1182⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2788,Z3951,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
