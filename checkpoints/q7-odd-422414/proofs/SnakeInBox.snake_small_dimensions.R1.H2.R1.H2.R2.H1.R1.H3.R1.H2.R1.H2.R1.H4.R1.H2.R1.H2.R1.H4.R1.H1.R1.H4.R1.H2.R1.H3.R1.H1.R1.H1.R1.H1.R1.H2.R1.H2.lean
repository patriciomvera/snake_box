import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2444068 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136352327729216) (lf 155655) (lf 155655)) (lf 1026919682631073954) (lf 62128917192721) (lf 1139544861982818492)) (node (node (lf 113811198828687) (lf 133057014022256) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783081) (lf 119311441764505) (lf 3359067)) (node (lf 7896026202252887867526) (lf 136902151184537) (lf 958565) (lf 11678187544)) (node (lf 87971601760398) (lf 1876181) (lf 132506990739632) (lf 15704342563))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 8855446076609772716176) (lf 3440927)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 6241869899) (lf 3506535)) (node (lf 7969822190145161576584) (lf 1548349) (lf 15503777959) (lf 11678220316)) (node (lf 35736342732817) (lf 14564335817) (lf 68727597867093) (lf 15033811040))) (node (node (node (lf 10403029131) (lf 15033172058) (lf 10403029131) (lf 10403029131)) (lf 129205167055019) (lf 14832804051) (lf 3359031)) (node (lf 14161207443) (lf 12416622741) (lf 139103322218709) (lf 3424633)) (node (lf 102815008776331) (lf 139101174472885) (lf 1925227) (lf 100066161770526)) (node (lf 123708011454623) (lf 1679437) (lf 1892535) (lf 12214640694))) (node (node (node (lf 43432789794823) (lf 15704342629) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510351) (lf 1540279456911376406) (lf 3342661)) (node (lf 30238650343447) (lf 1515577) (lf 123709890896033) (lf 105562780467216)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 139104127639725) (lf 1425443)) (node (lf 1368227) (lf 114912858300559) (lf 1024091) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 737347) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 132505178595529) (lf 3285391)) (node (node (lf 97316511015053) (lf 138554706460786) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607919) (lf 119311441666201) (lf 3375457)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 2007269) (lf 10201096216)) (node (lf 18144022470673) (lf 98530627489893313900199942) (lf 7852679251) (lf 16241680498))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 15637749927) (lf 63228026216531) (lf 3178789)) (node (lf 1812111379) (lf 133603213598867) (lf 6107521051) (lf 3285391)) (node (lf 17044376608779) (lf 35738221912093) (lf 62129454243913) (lf 10469531676)) (node (lf 53328528744465) (lf 14564270217) (lf 139104664576181) (lf 15704899690))) (node (node (node (lf 11476885643) (lf 15704342618) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 14564368533) (lf 3277117)) (node (lf 15944596496403) (lf 1499191) (lf 139103322218653) (lf 3539321)) (node (lf 1286173) (lf 139100905971869) (lf 130307900137643) (lf 113260301500446)) (node (lf 106113677893777) (lf 14832738507) (lf 66528306077753) (lf 131953610063926))) (node (node (node (lf 87420906365063) (lf 16643981413) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688294) (lf 66526963769431) (lf 3359055)) (node (lf 30238650327059) (lf 35737953558553) (lf 123709823778976) (lf 9664413712)) (node (lf 10551681742394114621454) (lf 106115221553312) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 434217) (lf 113813011087502) (lf 942139) (lf 136351925076026)))) (node (node (node (node (lf 89070240874630) (lf 16107044931) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 132506252353741) (lf 3449251)) (node (lf 97317584773263) (lf 106114751733905) (lf 136904298930377) (lf 3514795)) (node (lf 101715094462601) (lf 103916399648939) (lf 1612345848116297766) (lf 123155503644696)) (node (lf 35736342749209) (lf 1035945575462789254) (lf 16443662515) (lf 16912769148))) (node (node (node (lf 92918464454791) (lf 14362124374) (lf 92918464454791) (lf 92918464454791)) (lf 12416524425) (lf 117661972979858) (lf 3326245)) (node (lf 5570224147) (lf 7852171315) (lf 53332555817037) (lf 3482023)) (node (lf 50029859659787) (lf 106115557187741) (lf 132506789404841) (lf 15369207836)) (node (lf 88521357631633) (lf 50033081294923) (lf 2040051) (lf 16912859260))) (node (node (node (lf 95118293082253) (lf 16912449626) (lf 95118293082253) (lf 95118293082253)) (lf 11879686315) (lf 9003002018649834406036) (lf 3473729)) (node (lf 99516339626131) (lf 1396146674501730326) (lf 1135028616360984732) (lf 3383707)) (node (lf 121506572230805) (lf 1581121) (lf 129758144315562) (lf 10604027934)) (node (lf 123705863905425) (lf 14027432077) (lf 1693419988130136120) (lf 105565599039546))) (node (node (node (lf 113810124972175) (lf 128658296356966) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 66526963769429) (lf 3539279)) (node (lf 100615582834835) (lf 106115288719541) (lf 106994141370980030466244642) (lf 128652524994576)) (node (lf 1288046537603203086) (lf 811075) (lf 1657386792527921232) (lf 1335363)) (node (lf 1417379) (lf 53331750412361) (lf 2072701) (lf 117660629778496)))) (node (node (node (node (lf 2617434119) (lf 117661569302606) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 132506252353681) (lf 3424537)) (node (lf 97317584773257) (lf 8855301943827497320592) (lf 8265118743802991411352) (lf 3342691)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 128108608643239) (lf 136349643374616)) (node (lf 53330676293663) (lf 7047159881) (lf 16309313715) (lf 1425475))) (node (node (node (lf 900812294115631238) (lf 131955757547606) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 7852466261) (lf 3162419)) (node (lf 10403094675) (lf 12685058227) (lf 68725718605853) (lf 3309941)) (node (lf 102815008792731) (lf 103916399599773) (lf 9150666052579048063176) (lf 136349911810076)) (node (lf 106113677910169) (lf 129206509478091) (lf 1990887) (lf 113261912113206))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 48934106488855) (lf 3178821)) (node (lf 954862087519248530) (lf 100617327796375) (lf 1585320401323098144) (lf 10939924496)) (node (lf 121508719730837) (lf 1441187618644951072) (lf 139104396091627) (lf 131951999451166)) (node (lf 8264866511433774596240) (lf 1504246261309063238) (lf 136905641238713) (lf 12482986042))) (node (node (node (lf 113811198697611) (lf 131957099724906) (lf 113811198697611) (lf 113811198697611)) (lf 62126769446929) (lf 66526963769369) (lf 3473751)) (node (lf 100615985488019) (lf 106115288703129) (lf 1089999767986790562) (lf 138548129792016)) (node (lf 720663361889681550) (lf 1745097) (lf 132507057856689) (lf 737315)) (node (lf 1876137) (lf 62127843434513) (lf 139104597410012) (lf 126456722931776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138551351017536) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 123709085573325) (lf 1139544861982818492)) (node (node (lf 6420178585566483398790) (lf 136355548954736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524493969) (lf 123709622509769) (lf 3391835)) (node (lf 7896026205551422750854) (lf 9150449853405433594024) (lf 1876195) (lf 100065759117336)) (node (lf 87421510402190) (lf 125358554317000) (lf 132506990543024) (lf 15704809578))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 11879653543) (lf 1728595) (lf 3473695)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 6241869851) (lf 3539303)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 53328528777233) (lf 15638077641) (lf 112434676543674628493180980) (lf 1425509))) (node (node (node (lf 10403045515) (lf 827482) (lf 10403045515) (lf 10403045515)) (lf 129204361715851) (lf 16443416787) (lf 3424567)) (node (lf 12013756563) (lf 16443187381) (lf 123709890928797) (lf 3449251)) (node (lf 711654513434574986) (lf 106115557073053) (lf 7315742819) (lf 102265185058846)) (node (lf 88521223381137) (lf 6241787981) (lf 1761463) (lf 15369420854))) (node (node (node (lf 87420906365067) (lf 15705350250) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 1540278906820018198) (lf 3162439)) (node (lf 47830836387863) (lf 35737953558581) (lf 123709622460577) (lf 9664225296)) (node (lf 8117414157133615939724) (lf 106115490054320) (lf 139104396091597) (lf 1425571)) (node (lf 1400995) (lf 114363102478534) (lf 1024059) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 132506252353743) (lf 3293443)) (node (node (lf 114908697059469) (lf 138555109113976) (lf 114908697059469) (lf 114908697059469)) (lf 132503030849681) (lf 136904298930389) (lf 3440993)) (node (lf 84122774184073) (lf 4094124083) (lf 1892455) (lf 113259898847256)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 7852679219) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 12416589993) (lf 50033618214931) (lf 3195173)) (node (lf 3422724115) (lf 6863008549520194945170) (lf 12765561280206010400794) (lf 3375473)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 66527500755017) (lf 117658213859356)) (node (lf 53330676293657) (lf 15638012041) (lf 139104933028021) (lf 16107552880))) (node (node (node (lf 13624369291) (lf 16107044954) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 16443482325) (lf 3350935)) (node (lf 46731190542357) (lf 31339772698647) (lf 139103053717661) (lf 3187075)) (node (lf 103914654638235) (lf 139100905906333) (lf 129207851638955) (lf 117658348077086)) (node (lf 123705863938193) (lf 15906480331) (lf 66527500640313) (lf 133053121708086))) (node (node (node (lf 96216999387271) (lf 16644874360) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 53332287348761) (lf 3440975)) (node (lf 30238650327047) (lf 66524816023607) (lf 123709555343520) (lf 123154966773776)) (node (lf 1288047087694594070) (lf 581699) (lf 9298226494919463764140) (lf 12483584058)) (node (lf 434221) (lf 1712209) (lf 876635) (lf 138550948364346)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 127005338427527) (lf 123709085556881) (lf 3482023)) (node (lf 114909770817679) (lf 132504104607913) (lf 123709622395033) (lf 3539297)) (node (lf 88520954912905) (lf 103916399648923) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 53328528793625) (lf 1646665) (lf 134706483716307) (lf 12215238710))) (node (node (node (lf 92919001391241) (lf 15369683030) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 1744981) (lf 3211559)) (node (lf 3422773267) (lf 4094107701) (lf 68725987057755) (lf 3506545)) (node (lf 50031738740763) (lf 139101174472891) (lf 136905372803273) (lf 126454307012636)) (node (lf 106113677910173) (lf 58829979639883) (lf 2040039) (lf 102266795671606))) (node (node (node (lf 112710479126669) (lf 15369764960) (lf 112710479126669) (lf 112710479126669)) (lf 12684992683) (lf 1761367) (lf 3506497)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 1843297) (lf 83572547584016)) (node (lf 103914386186381) (lf 1441187618913452080) (lf 129207784521898) (lf 15369224222)) (node (lf 123708011454617) (lf 15906611405) (lf 1693419987324829752) (lf 12482797626))) (node (node (node (lf 113811198713999) (lf 133056342933606) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 53332287332377) (lf 3342675)) (node (lf 87421443301511) (lf 106115288719529) (lf 133606435250403) (lf 131951059927056)) (node (lf 88521357615247) (lf 696397) (lf 1657386792527921200) (lf 13825761358)) (node (lf 1482915) (lf 62127843434569) (lf 68727329366077) (lf 12885639232)))) (node (node (node (node (lf 4765048839) (lf 13825163342) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 8855446076609906966728) (lf 3522841)) (node (lf 114910844690577) (lf 8855301943827363070096) (lf 9150562459341049888920) (lf 3359079)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 128108608413863) (lf 138548666662936)) (node (lf 18143888220177) (lf 14027399367) (lf 16309182643) (lf 13825851470))) (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 6241820693) (lf 3277107)) (node (lf 12013707411) (lf 12148170901) (lf 53332555767837) (lf 3342709)) (node (lf 102814874558611) (lf 139100906021037) (lf 8855486620552901755048) (lf 138548935098396)) (node (lf 123705863954585) (lf 129206509461643) (lf 1990871) (lf 117659958689846))) (node (node (node (lf 17043571204107) (lf 133055940280416) (lf 17043571204107) (lf 17043571204107)) (lf 12684992653) (lf 47834326425623) (lf 3195205)) (node (lf 1237015) (lf 12282388647) (lf 1585320401323032608) (lf 11678122000)) (node (lf 121508719730829) (lf 11806208974138999439392) (lf 132507057873101) (lf 133051511095326)) (node (lf 319523) (lf 1504246261309063182) (lf 1121530463204868280) (lf 123157785346106))) (node (node (node (lf 96217938911367) (lf 133056611369066) (lf 96217938911367) (lf 96217938911367)) (lf 106114751783085) (lf 103972048106303450790821912) (lf 3490135)) (node (lf 118208171532435) (lf 136902151184565) (lf 827491) (lf 85772107743256)) (node (lf 720663361889681550) (lf 1876169) (lf 132507057660081) (lf 1335386)) (node (lf 1482925) (lf 62128917192781) (lf 139104597409980) (lf 128655746220096))))) (node (node (node (node (node (lf 1138823) (lf 13825065027) (lf 1138823) (lf 1138823)) (lf 10846928731713944436742) (lf 132505178595533) (lf 3162371)) (node (node (lf 7600770206283894702214) (lf 138554572243056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849705) (lf 136904298930391) (lf 3539291)) (node (lf 1253401) (lf 9150449853405433594008) (lf 1908965) (lf 102264782405656)) (node (lf 1318945) (lf 1630279) (lf 132506722107568) (lf 16107462768))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 12416524455) (lf 50033618231379) (lf 3490079)) (node (lf 7674638256168252850312) (lf 102816619585683) (lf 6107586635) (lf 3244397)) (node (lf 1269787) (lf 68723839311931) (lf 1908841) (lf 102265050841116)) (node (lf 53330676293661) (lf 14027399305) (lf 139104933028083) (lf 1876142))) (node (node (node (lf 11476787339) (lf 1876058) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 14832836821) (lf 3506487)) (node (lf 14161240211) (lf 12685058197) (lf 139103322218701) (lf 3473785)) (node (lf 837755303000948874) (lf 139101174472877) (lf 130307900334283) (lf 105563719991326)) (node (lf 106113677893785) (lf 7315628109) (lf 1117025763931635894) (lf 126456051843126))) (node (node (node (lf 96216999387275) (lf 16241279077) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 1777753) (lf 3293511)) (node (lf 47830433718279) (lf 66524279136309) (lf 123709823844560) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 106115490054304) (lf 139104396091565) (lf 12214255651)) (node (lf 1466531) (lf 114363102478478) (lf 942187) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 15435874371) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 123709085573265) (lf 3326211)) (node (lf 97316511015049) (lf 106114751766673) (lf 123709622493337) (lf 3473761)) (node (lf 101715094462613) (lf 4094124059) (lf 57731273252903) (lf 117657945423896)) (node (lf 53328528793629) (lf 113812943986823) (lf 16443662563) (lf 16644333688))) (node (node (node (lf 13356032135) (lf 14362034262) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 102158438020455122562727954) (lf 3260709)) (node (lf 5570207763) (lf 8929043885775664726162) (lf 1810525) (lf 3441009)) (node (lf 50029859676187) (lf 106115557187765) (lf 136905372803303) (lf 10469720092)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 9298276040563618513076) (lf 16241770610))) (node (node (node (lf 13624500363) (lf 16241279066) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 14832803989) (lf 3375425)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 139103053652125) (lf 3219847)) (node (lf 121506840682651) (lf 9298010295745849426076) (lf 129758144512202) (lf 10603937822)) (node (lf 123708011454621) (lf 14832771277) (lf 1693419988130267224) (lf 136351656640566))) (node (node (node (lf 113809185431687) (lf 16912449637) (lf 113809185431687) (lf 113809185431687)) (lf 96768768655502) (lf 66526426882121) (lf 3457359)) (node (lf 47832447049751) (lf 66524279136281) (lf 1013430876934635680) (lf 15369109520)) (node (lf 1288047087694594062) (lf 614467) (lf 9298240007367613317292) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 876603) (lf 12885450816)))) (node (node (node (node (lf 1543626759) (lf 16643981379) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 132506252353737) (lf 3514795)) (node (lf 97316510998665) (lf 132504104607889) (lf 136904298930329) (lf 3162467)) (node (lf 101715631349909) (lf 103916399583387) (lf 1612345298024710182) (lf 128653061865496)) (node (lf 35736342749201) (lf 5973352521) (lf 134706483716275) (lf 12483674170))) (node (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 5973385299) (lf 3309863)) (node (lf 5570453523) (lf 7852204085) (lf 53332555816989) (lf 3539313)) (node (lf 87421711769747) (lf 103916399665309) (lf 136905372803241) (lf 128653330300956)) (node (lf 123705863954589) (lf 50033081278475) (lf 2040023) (lf 105565330604086))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 48934106587207) (lf 3522881)) (node (lf 117110136316053) (lf 101717107957927) (lf 53332555800609) (lf 85771570872336)) (node (lf 121506572230797) (lf 1441187618913452064) (lf 1941613) (lf 126454441230366)) (node (lf 123708011454609) (lf 14832738445) (lf 16712114361) (lf 113262180548666))) (node (node (node (lf 96217938911371) (lf 136354877866086) (lf 96217938911371) (lf 96217938911371)) (lf 35737416572945) (lf 66526963769417) (lf 3359063)) (node (lf 100615985504407) (lf 106115288719513) (lf 1053968771944571042) (lf 133050571571216)) (node (lf 88521357582479) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 14362001443)) (node (lf 1417385) (lf 62128917192783) (lf 139104664527037) (lf 123158187999296)))) (node (node (node (node (lf 9597689991) (lf 123159127523406) (lf 9597689991) (lf 9597689991)) (lf 3288670247) (lf 8265082710607389065360) (lf 3359007)) (node (lf 6493974569610265067656) (lf 1466419) (lf 6241869907) (lf 3424615)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 15504007367) (lf 86871887822876)) (node (lf 35736342732825) (lf 14564270279) (lf 1099011914909499570) (lf 14362722390))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 7852433429) (lf 3309875)) (node (lf 10403111059) (lf 16443154611) (lf 53332555702301) (lf 3252619)) (node (lf 102814874558603) (lf 139100906021021) (lf 9150634525732254580904) (lf 10940039198)) (node (lf 106113677910161) (lf 113263389532298) (lf 1990839) (lf 12214550582))) (node (node (node (lf 43432789811215) (lf 136354475212896) (lf 43432789811215) (lf 43432789811215)) (lf 15906349229) (lf 1540279456911474758) (lf 3227973)) (node (lf 17044108140563) (lf 12282388631) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 106115557105825) (lf 132507057873069) (lf 136350046027806)) (node (lf 417827) (lf 1504246261309030414) (lf 1024115) (lf 12483076154))) (node (node (node (lf 113810124955783) (lf 136355146301546) (lf 113810124955783) (lf 113810124955783)) (lf 97318524526737) (lf 123709622509781) (lf 3539287)) (node (lf 100615985488007) (lf 106115288604825) (lf 860261) (lf 86871619387416)) (node (lf 87971601793174) (lf 1745101) (lf 132506789224625) (lf 15033720928)) (node (lf 1876141) (lf 62128917192777) (lf 139104597278908) (lf 131954281152576))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 10847144904496058220550) (lf 123709085573321) (lf 3187075)) (node (node (lf 1187857) (lf 136355683172466) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 136903762043081) (lf 3318163)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 1941733) (lf 105563317338136)) (node (lf 18144022470681) (lf 56630687948871) (lf 1990771) (lf 16241279011))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 11342766217) (lf 47834460741651) (lf 3522847)) (node (lf 7674638256168252833928) (lf 133603213631667) (lf 6107586587) (lf 3342701)) (node (lf 17044376608787) (lf 35738221977629) (lf 66528037642343) (lf 105563585773596)) (node (lf 35736342700049) (lf 15638143177) (lf 139104664576213) (lf 15436464230))) (node (node (node (lf 13624270987) (lf 15435874394) (lf 13624270987) (lf 13624270987)) (lf 6862972516324592599178) (lf 16443449557) (lf 3522871)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 123709890863261) (lf 3506553)) (node (lf 837756402512576650) (lf 139101174472861) (lf 130307900334251) (lf 10603749406)) (node (lf 123705863938201) (lf 14027432139) (lf 2039929) (lf 128655075131446))) (node (node (node (lf 113809185431691) (lf 16242221170) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 66526426882133) (lf 3342667)) (node (lf 47832447000599) (lf 35737953558569) (lf 123709823844512) (lf 117657408552976)) (node (lf 1302559) (lf 106115489988768) (lf 139104127393965) (lf 12215148598)) (node (lf 1859747) (lf 114363102445710) (lf 942171) (lf 133053390143546)))) (node (node (node (node (lf 1335443) (lf 15704342595) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 132505178595473) (lf 3350935)) (node (lf 114908697059465) (lf 132504104607917) (lf 136903762026649) (lf 3490145)) (node (lf 119307280507029) (lf 3959840795) (lf 1612345848116297798) (lf 10201284632)) (node (lf 18144022437905) (lf 127007486173319) (lf 16443662547) (lf 16912449571))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 133604958691475) (lf 3309861)) (node (lf 3422740499) (lf 4094074931) (lf 53332555817045) (lf 3457393)) (node (lf 50031738724379) (lf 106115557187757) (lf 132506789404873) (lf 123155772080156)) (node (lf 88521357631641) (lf 1663051) (lf 9150688575524852891828) (lf 16644423800))) (node (node (node (lf 86321394720907) (lf 16643981402) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 16443416725) (lf 3440961)) (node (lf 117108257235091) (lf 1396146674501828630) (lf 1008927826794610844) (lf 3416479)) (node (lf 103914386186389) (lf 9298023808193998979228) (lf 129758144512170) (lf 123155906297886)) (node (lf 106113677861009) (lf 15906513101) (lf 1693419988130267192) (lf 138550679928886))) (node (node (node (lf 96217938927759) (lf 16913309820) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 66526426882073) (lf 3490127)) (node (lf 87421443301523) (lf 66524816023577) (lf 1859683) (lf 126453501706256)) (node (lf 1288047087694561294) (lf 680003) (lf 1974385) (lf 12886237248)) (node (lf 1384611) (lf 62127843434573) (lf 745531) (lf 113262583201856)))) (node (node (node (node (lf 2617368583) (lf 16912449603) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 123709085524113) (lf 3547567)) (node (lf 114910844559501) (lf 8855234388183685070992) (lf 136903761928345) (lf 3309923)) (node (lf 119309428007061) (lf 102816351084699) (lf 15638257891) (lf 133051108442136)) (node (lf 53328528793617) (lf 7047094345) (lf 16309313747) (lf 12886327360))) (node (node (node (lf 110512261243017) (lf 128657222615126) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 7852433491) (lf 3326247)) (node (lf 10134659219) (lf 12416622771) (lf 51133398229021) (lf 3178869)) (node (lf 87421711769739) (lf 139100906021045) (lf 132506789159081) (lf 133051376877596)) (node (lf 88521357598865) (lf 99740291233316286277107722) (lf 2039991) (lf 12214362166))) (node (node (node (lf 918828892453707914) (lf 128657893703776) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 48934106587159) (lf 3547567)) (node (lf 954862087250813074) (lf 101717107957911) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 103914386137229) (lf 1441187618913386528) (lf 110016824868412175078228012) (lf 128653464518686)) (node (lf 7084274890716363292816) (lf 1695823) (lf 136905641238745) (lf 117660227125306))) (node (node (node (lf 113810124955787) (lf 138553901154406) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446953) (lf 53332287234073) (lf 3424599)) (node (lf 118208171548823) (lf 101717107875993) (lf 1089997568963535010) (lf 136349106503696)) (node (lf 87421577519247) (lf 1679561) (lf 1657386792259289136) (lf 14362632278)) (node (lf 1482921) (lf 53331750412305) (lf 139104127525053) (lf 15369502784)))) (node (node (node (node (lf 10134560903) (lf 15369617486) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 8855378520966094717072) (lf 3408159)) (node (lf 7674566190327676371080) (lf 92487031319405306755432466) (lf 51133398278171) (lf 3457383)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 15504007335) (lf 10940022812)) (node (lf 53328528777241) (lf 15638012103) (lf 2007157) (lf 1425498))) (node (node (node (lf 9597722763) (lf 138552827412566) (lf 9597722763) (lf 9597722763)) (lf 102816082649227) (lf 14564368595) (lf 3326259)) (node (lf 12013723795) (lf 12685090997) (lf 68725987057693) (lf 3375481)) (node (lf 102815008776339) (lf 106115557138589) (lf 9150666052578913616040) (lf 11678236702)) (node (lf 123705863954577) (lf 128656552321162) (lf 1892567) (lf 123157516910646))) (node (node (node (lf 43432789794827) (lf 138553498501216) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 1540279456911474710) (lf 3293509)) (node (lf 17044108140551) (lf 828762948696850582) (lf 123709890961617) (lf 102264245534736)) (node (lf 8117288054694580748428) (lf 106115288670369) (lf 139104127639757) (lf 138549069316126)) (node (lf 811043) (lf 1504245711217672206) (lf 1024107) (lf 15369453626))) (node (node (node (lf 113811198697607) (lf 138554169589866) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849709) (lf 136903762043093) (lf 3211609)) (node (lf 118208171532423) (lf 136902151184553) (lf 893029) (lf 10939990040)) (node (lf 87971601793166) (lf 1876173) (lf 132506990739664) (lf 15435874339)) (node (lf 1876149) (lf 53331750363153) (lf 139104060407996) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5a27fc4ff0aad 0xf62446c6db04f2 0xe841c1488f87ea 0xfa41cd83e49123) (w 0x225644685769127 0x193444bc6d10d35 0x226e368861c9133 0x227e0b5889d8c9a)) (q (w 0x228642a852710b9 0x5aa451c89d06ad 0x185c32a48a58266 0xd6430a86528cab) (w 0x49418d48a78c4a 0x22ae36186c09153 0x1b0c35648ad8c9e 0x1f6a458c6c1115f))) (q (q (w 0x12241c148b38266 0x22d644d86be8913 0x22de36086c30d15 0x22ee2e888b989ba) (w 0x1a2245ec5270b99 0x1b4435f48bf9136 0x230e44b86be9183 0x7b432f86870c5d)) (q (w 0x184c34f48c586ea 0x231e46086408d3f 0x1aaa464c3c71121 0x129c22e48cb8da2) (w 0x187630e867502da 0x1a9230bc6170c4d 0xdd42ab865d0d7a 0x1976120826e8aaf)))) (q (q (q (w 0x1d0a352c3230e59 0x60235ec73f0482 0x17b43ec48cd81e6 0x4cc0b648cf8bd6) (w 0x2256293889491a3 0x234e0cc81950dd5 0x1c3425a81af0e55 0x136c2348479105a)) (q (w 0x15da46ac18509ba 0x1aac1ac84dd0b96 0x422e5c64d0d12 0x60246bc1e50552) (w 0x1b2c31c48d9837e 0x236e17582cc8c73 0x23762b888cb0d35 0x237e2e988b10ae5))) (q (q (w 0x238613580470aa1 0x238e0c980e102dd 0x17ea472c2b70555 0x602473c25304aa) (w 0x15642bf48e98382 0x23b6296858091d7 0xd5c477c89d02dd 0x200c19887ea91e3)) (q (w 0x23d617c820091e7 0x1f4247bc49309d5 0x23ce4798347067a 0x5fa47cc40b09d5) (w 0x1ddc00848fb8102 0x1e4c04087b891fb 0x2406348868e91ff 0x1ac433649038ca6))))) (q (q (q (q (w 0x241e1498368920b 0x19ba484c41509d5 0x1844321466f8d22 0x190e45f84da8c23) (w 0x1b44340416982d2 0xd1c0b246818d12 0x17843f5490b8992 0x1dec008490d8fb2)) (q (w 0x1f6409d813d0ef7 0x24463c88010921f 0x423b7c76f0021 0x1dac00849138efa) (w 0x242e0e6890a8ed7 0x131426084070705 0x13a248ac4e709d6 0x12341c184c50806))) (q (q (w 0xe0a48bc9150926 0xd9a48cc4c50982 0xd142ff891b84b2 0x23d617e88f4923b) (w 0x206a240c4810911 0xe0a244c79f0102 0x1b44320491f8806 0x248645685d08c83)) (q (w 0xb44491c6410c99 0x249e30a8644924b 0x17e2494c62505a2 0x19da495c5070a12) (w 0x24be310892d8d86 0x1b4433a493188c2 0x118449ac6bf1267 0x24e63088620926f)))) (q (q (q (w 0x249e312892705a5 0xd9a3b3c7670021 0x24f61a2893b84f6 0x1fc43dd82eb1079) (w 0x1eec23487cc927f 0x24cc34449418f7e 0x189630a86249287 0x1efc3fa82eb10b9)) (q (w 0x185434784da928b 0xcb414082008c2b 0x1f5c41987770f3a 0x1dc0bf494784ae) (w 0x21bc3c888f49293 0x8024a5c32f0666 0x204135494d84f6 0xa7c304863a929f))) (q (q (w 0x1ddc10046098c5a 0x19641ba47779066 0x78c0f2831892a3 0x141c28485fa92a7) (w 0x254e4a988f512ab 0x1e4643787910401 0x21be17c82fd12a6 0x18c24abc34506cd)) (q (w 0x5fa307c1ed0c1e 0x3bc0be463180ea 0x25324adc13f12b3 0xccc18d494d8502) (w 0xc6c024831892bb 0x2586481835692bf 0x258e0a0813f0ef5 0x60a4b2c24104d1)))))) (q (q (q (q (q (w 0x424b3c14100ea 0x15424b4c141027e 0x2040c1496b8482 0x25be144836292db) (w 0x1a244b8c6d10cd1 0x1a0e367868292e7 0x1b3e1ee89050c45 0x25d63ad84290e99)) (q (w 0x1e84100894d12ad 0x1df63be885310be 0x100c1f283c909d1 0xa3c1b3494d8102) (w 0x11340ac80d892af 0x1b3c0b74159858a 0x5ba367c73f0f36 0x17bc42449779262))) (q (q (w 0x1e723f1c8cf0fc6 0x562467c73f12ee 0x53c06c4159816e 0x84413749798172) (w 0x25f6453816e92f7 0x3624bfc7630021 0x260605c844d02a2 0x3623b9c7730021)) (q (w 0x8fc13549838576 0x8560f08214930b 0x160c2c083a30a79 0xcb41508318930f) (w 0xe841d385849313 0xe841e384209317 0x1aba4c6c3e707d2 0x154427c498f8c26)))) (q (q (q (w 0x11a43d749918096 0x12e442049938f3a 0x15b225cc72f10be 0x10824cac507079e) (w 0xd9a4cbc37906fa 0x175418283070456 0x22c42e943058586 0xe3c1f345d58ae2)) (q (w 0x7d40fd83069163 0x266e1e383be9333 0xd324cec3e707d2 0x141c2b5499f857e) (w 0x16fc2dd88728ad7 0x20d42dc883a9343 0xafc18d49a19342 0x1b2c30249a3856e))) (q (q (w 0x7b40018629134b 0x26a629285ce934f 0x26ae2d885b51075 0x221c4d6c5bb1079) (w 0x16f441d49ab9356 0x16ec3e549af8f76 0xa4d7c9af0b86 0xe42302c6070c0a)) (q (w 0xac1f346078736 0xb4446385d29363 0xfa430383e4918f 0x7840f1826e8c0f) (w 0xba417587189367 0x1e4c1758796936b 0x26e62048382936f 0x13da4ddc2ed0ba1))))) (q (q (q (q (w 0x6024dec1e70a06 0x12c2a949bf80fa 0x15542a749c18092 0x160c1d1841c9387) (w 0x11c2a949c58b02 0x15642a749c7808a 0x232e46586689393 0x17e2309c6130ca1)) (q (w 0x90413549cb8b3e 0x184e30986ae939b 0x273e2cf83210bf9 0x17e24e8c5490bfd) (w 0xbac3a249d38ab2 0x16dc2da87ba93ab 0x124022817e93af 0x16cc2d884f693b3))) (q (q (w 0x16f42e084f693b7 0xd5449182ce93bb 0x272e2aa89ca93bf 0x2786129825704d5) (w 0x85a4f1c22304d5 0x9ac13782230052 0x444d9876293cb 0x27a613587ac93cf)) (q (w 0x17f42ce82b90555 0xbcc1b149eb8b7a 0x27be148809c93db 0x15a24f8c40907cd) (w 0x3bc00849f38af6 0x15542ff49f581e6 0x27e622585fe93ef 0x13924fdc1c102f9)))) (q (q (q (w 0x2044bf49fd8816 0x1f446649ff80fa 0x280619985fc919b 0x1aaa501c88d0f55) (w 0xbb44004a059266 0x2826361869c940f 0xf92505c4450705 0x23043344a0d8102)) (q (w 0x7ec14d48c18ba2 0x160c117853c941f 0x111c1c14a118afe 0x11f424183829427) (w 0x285e0da84e8942b 0xe0a50cc4910705 0x11bc2e84a1b8882 0x287e2cf85ce943b))) (q (q (w 0x247a510c24304dd 0x97448d4407880e 0x2041f4491b932a 0x265620583e2923f) (w 0xb3a37fc6ff0021 0xafc1b34a238c22 0x269432c4a2586d2 0xd924d2c3750006)) (q (w 0x289e47282ab0572 0x28a6199833109a1 0xc1a0f7c1ef0021 0xc1e1b383650456) (w 0x5fa515c4150705 0xf342734a2d80c6 0xdf424d8a2f89d6 0x2f44744a3186ee))))))) (q (q (q (q (q (q (w 0xa9c18f4a3382fe 0x13a41d084e6946b 0x28e622385f8946f 0x28ee03181bf02fd) (w 0x136227ac50309e9 0x100426e496192c2 0x28fe34886b2947b 0x1e72520c5bd0f25)) (q (w 0x1e4c0738a438b76 0x1e7c2f387ad0b7a 0x36c0be81bb0e02 0xbac2d887ae948b) (w 0x1e5c39081a113be 0xc84199833d0f26 0xc7436d829d054e 0x1eb41228a3b063e))) (q (q (w 0x1ec42f587a90bce 0x256a522ca450bc2 0x248c1ac4a478376 0x1ebc4db82cf1247) (w 0x1ec2524c7930f2e 0x18240f64a4b8bfa 0x162e158858b0c13 0x117a526c5eb1095)) (q (w 0x1362527c16b125e 0x38c0b54a51917e 0x75420984e894a7 0x16ec2df84f694ab) (w 0xec41da89a489ef 0xb3c49c816e94af 0x2486490835494b3 0x139427381cb083d)))) (q (q (q (w 0x160252dc37d06f2 0x25cc26b4a5d8526 0x11844a184dc94bf 0x298e0e2836494c3) (w 0x299621584251349 0x299e249848d0705 0x174c13885250b09 0x2862534c2ef06b2)) (q (w 0x1044515448b8916 0xaf416383189433 0x22fe45f84dc9457 0x149c23c88b90ba5) (w 0x278e4f1826e9173 0x29ae025804307c9 0x602536c2310071 0x28fc3474a6f836e))) (q (q (w 0x6b451e8895147f 0x29c63cb86db0802 0x29ce29483fd0ae1 0x1e5253ac5e10f3d) (w 0x17843d84a778bde 0x5e253dc5a714f3 0xf6253ec063036e 0x1e524b9c4dd12e6)) (q (w 0xa741674a7f8636 0x24e649c82ce9503 0x15643d84a8382d6 0x1eaa543c5e1150b) (w 0x129c22f4a85950a 0x189c33a816b1513 0x1a4c34486570da2 0x2a3618f87949517))))) (q (q (q (q (w 0x5aa45fc8bf02d5 0x2a3e07689319262 0x143c2f085271509 0x130453c4a858d42) (w 0xfc61f884dc9523 0x143a549c29106d1 0x108254ac69709e2 0xd1c1b24a97950e)) (q (w 0x2a6e53a87b09533 0x9541234a9d8b4e 0xcf43904a9f91ae 0x12cc25a87b11543) (w 0x12b42598a4b1547 0x2a961988a629497 0xdd206ac0d5023d 0xbbc3cb46618cc2))) (q (q (w 0x143c46185d2954f 0x230e3d387ab0a4e 0x143a554c1d3122d 0x11454f48dd91ba) (w 0x29da54fc5990aa6 0x2aae0418043063e 0x5c422f849f09ad 0x1ac431186790d1a)) (q (w 0x1eac29385710d5e 0x1cfc0768aab081e 0xfac02c87a70aaa 0x127c0388a96893f) (w 0x1e4c54f859d0a8e 0x134c4c98a7b0b7a 0xfa43ce837d0ec6 0x16c43d7839107c6)))) (q (q (q (w 0x1c84479831c893f 0x4b40ca85e10f2a 0x10c0b8816f0266 0x16439f808301da) (w 0x154a041c7930db6 0x169c2c6856d04aa 0x123408e48f386fa 0x26dc38081c1019e)) (q (w 0x2a5e3c982e105da 0x6ec08e8a6d0235 0x11942378701019e 0x174a067ca970ba6) (w 0x1c042378a6d85da 0x1dc00880cf13ea 0x23cc2ce85470106 0x188c2de8a9f0f26))) (q (q (w 0x15c435786b10d8a 0x265420687ab0a4e 0x16c43d7849f0f42 0xe441f483e307d6) (w 0x1e943b185bb0f3a 0x20e3cf87a70aaa 0x33e29383f50ba9 0x127e29383f511b9)) (q (w 0x2a142eac6910cf5 0x168a479c0ed08c2 0x15b435b88bd0be2 0x1ac412a86cb0d8a) (w 0x13c435785530d2a 0x127c2b882e509de 0x1eac29383f5019e 0x1e943d187610f32)))))) (q (q (q (q (q (w 0x10cc1be85550a82 0x264c2de8793150e 0x1ebc3ce83870b0e 0x26560e884ea85cb) (w 0x15c41f583f90db6 0x143c34d86d10d56 0x91a4fac4650a4e 0xae418882ab0016)) (q (w 0x9542b689190bfa 0x246a542c59d0aa6 0x13ac1b284e70bee 0x26dc38081c1091a) (w 0x230c39f82e105da 0x1d8c54284ef11e6 0x1e4c3d3837d0f4a 0xe1c53d8a871237))) (q (q (w 0x16c417287a10f5e 0x20c3cd85bb0f3a 0x29ee2de87a70f3e 0x1cfc02e80ed0d9d) (w 0x7440dd83eb0db6 0x1e6c27384e5030a 0x2a1427789f4952f 0x15543d287630f56)) (q (w 0x23d41b449f586fa 0x1c045488a9691eb 0x1e4c53d846508de 0x1ebc17287a10b7a) (w 0x16ec3ce83870b62 0x1e9c3cf80830f36 0xb9619987948107 0x1e6c19989b7019d)))) (q (q (q (w 0x235c4e083bb063a 0x15643d585ef0f2a 0x15543d08a750f62 0x1ebc2de85490f4e) (w 0x2a742ce879f0b62 0x191a067c0830a8a 0x62c4ef46478cae 0x26dc390873f01da)) (q (w 0xc4c19e8a450f2e 0x17bc3ca88d70666 0x1ec448c85fd0642 0x1e4c3d280cf0bc2) (w 0x16c43d7879d0b7a 0x167414e85bb0f3e 0x33e0418545153a 0x74410082990469))) (q (q (w 0xae4089811503a6 0x17f422884e70a72 0x1ec448c85590ac2 0x11bc3d087010bc2) (w 0x167406784651326 0x15143d2879f153a 0x1d8c2de82190106 0x16c43d785bb0f3a)) (q (w 0x33e54b87008107 0x11944c9846f0f42 0xf9401383e28227 0xfa41c288dc822b) (w 0x4541f5842100da 0xe1c24f42198a4e 0x1e843d582190f36 0x8d608a879a8433))))) (q (q (q (q (w 0xa662b88a3f09ad 0xa641f583f50469 0x154c12a82471496 0x1eac10c852709de) (w 0x143d385550ec6 0x1e741be8a870f42 0x1e7c0418a9d0f5e 0x16ec2d887a11326)) (q (w 0x1cfc0de81808433 0x13c446188f3136e 0x1a1c1c2802b0d2e 0xdd4036865f07ce) (w 0xff420083fb0db6 0x1e8c3b0879907d6 0x1eac3c987a70a82 0x292c4f587b0846b))) (q (q (w 0x11463b184ad0966 0x1eac11a85270531 0xda211ac7a70aaa 0xa4c2c2849f8466) (w 0x114454382348a73 0x264c10c8545077a 0x10cc1be85870f42 0x1e742de8007000a)) (q (w 0x20c54e85b10f5e 0x5c210cc5bb0f3e 0x188c33c84519512 0x1cfc35780ed0d62) (w 0xfac02c807d0ae2 0xe1c3cd811507d2 0x1eac48d8527070a 0x16f43c987a70aaa)))) (q (q (q (w 0x2a742d887af0f3a 0x8642dd879f0106 0x2a3234bc79f150e 0x1cfc0b881250266) (w 0x11641f4805900fa 0x188c34d850f070a 0x1abc35586b10da2 0x149c08a83eb0ae2)) (q (w 0x1e6c1c389f488b3 0x13bc2cc854708b2 0x1e943b187ab150a 0x16f43d3837d0aaa) (w 0x8643cf8083153a 0x1e7434b846f0e02 0x11662d887af0b76 0x116234bc1d306c9))) (q (q (w 0x28222cc79f150e 0x280c1f5806d0062 0x1ab41a9857104e2 0x174c36086c30c9e) (w 0xcf43cb89b700ae 0x8042fe83210666 0x29d43d885611232 0x15543d287630546)) (q (w 0x17f2018c7ab000a 0x7ec15c856d1232 0x1eac29380310556 0x1c3d387a50ec6) (w 0x1ebc2de837d150e 0x2332018c79f0b62 0x280c52442ab8376 0x23ce0c281d303a2)))))))) (q (q (q (q (q (q (q (w 0x1e94479891714f1 0xaac39f80ed150e 0xa74018846f0e02 0x11642a283bd0b3a) (w 0x141be879f0432 0x16ec3ce85bd0f26 0x20c54e85b10f5e 0x119423780ce8063)) (q (w 0xc62dc80308107 0x33e36d80710e7d 0x8661f181150721 0xc41c1855f14f1) (w 0x1172018c79f0f4a 0xfd41c38571140a 0xaac11a879a8557 0x15543d387ab0a4e))) (q (q (w 0x23ce076816a88b3 0xdd434a86cb0cb1 0x143c1f985a109e2 0x1afc3508571117a) (w 0x19ec36886910d56 0xe1c293845d0cea 0x197c34386b887e7 0xad42d0c3750b46)) (q (w 0x15c42e685d307f6 0x149c35586bf14e6 0x19ee293850e8cb3 0xfbc33b88af0ae1) (w 0x149c1c383f308ba 0x1c0414a88f487df 0x65c0c987970db6 0x1e943b181850332)))) (q (q (q (w 0x19de2ac8a9a87e7 0x1e6c1c3811307dd 0xf4c1e782190f62 0x1d843cc83cb0abe) (w 0x1e9c2aa85410f46 0x44e3d587af0f3a 0xeec25984590021 0x9542b085530f62)) (q (w 0x25a453e43ef8ec6 0xccc11a8a710022 0x1c0439f87951496 0x36c07380ed0bde) (w 0x1964368867508be 0xfbc2b685f10bfa 0x1e644c982ab0f36 0x15543d287a30ec6))) (q (q (w 0x1eac293879d0f26 0x1c0211ac7a70f5e 0x1e4c4db82ed03a6 0xd640e8888c87df) (w 0x11bc38081d30f2e 0x194436283ef0ba6 0xfac2b886af0d62 0x1e8427384e5030a)) (q (w 0x10fc220879f046a 0x44c1c18433085e 0x161c3d287ab0a4e 0x165c2c784230aaa) (w 0x1e4c2dc87a70062 0x1ebc2dd879d0b7a 0x862018c6770b62 0x44e1c184070772))))) (q (q (q (q (w 0x182c29486871529 0x10ac00a800314ca 0xf7422e8461076a 0x1a843348675111e) (w 0x1a3c34486910da2 0x8d61fa838709ae 0xed623080e30e01 0x10be230894309ad)) (q (w 0x223a219c65f06e9 0x1a2433584d70942 0x1a6c34e86d10d86 0x9342ab445987ea) (w 0x155e45b85cc8a53 0x17ec256859f09ae 0x26dc1aa46598bfe 0x6640d680ce8cbf))) (q (q (w 0x4b45508794819f 0x109452b46778266 0x117429580190856 0x19d4287851507b2) (w 0x1a4436886a10cd2 0x135c217868f0d12 0x188c0b64019870e 0xf74295c66d0d62)) (q (w 0xa5436d466980ba 0x19b60cc81970f2e 0x1e5a34dc0ed059d 0x1341de465f8cbe) (w 0xd5234ec54f0a9a 0x17e2357c5d3115a 0x1b162d386b18982 0x22be3cf86b114f1)))) (q (q (q (w 0x12b425985f90f61 0x1d843cc801911eb 0x3b43c9491b8f46 0x27ae48d879e92d3) (w 0xfcc33681f5130d 0xc445743f38f4a 0x13a422284ea8cdb 0x27d6277891a915f)) (q (w 0x91a172c2e5136d 0x167402688e70622 0x28162fd854f0a9a 0x1e5c4db81a50d5d) (w 0x29141998a76948b 0x17e426583210e42 0x149c2f087b10bf6 0x16f43d380310f56))) (q (q (w 0x19b43d089930f5e 0x1a72522c5bb0b62 0xfa24fac79b13ea 0x1643ca831f0a96) (w 0x5bc4528385024a 0x3b41f98461117e 0x9c429285809493 0x26dc0d683590ba6)) (q (w 0xbb43804a4b8f2e 0x8cc1b485d30372 0x80452e82930a4a 0x29241a283410e7e) (w 0x1b1c31386751496 0x1a4432b86d10ca6 0x135c34786930d12 0x17e450284ad0b32)))))) (q (q (q (q (q (w 0x1b6c2f087b10bf6 0x28441f589f5081e 0xc43d28763148a 0x1e742de87930f4e) (w 0x1e844c9837d0f5e 0x1e7c2dd85b10cda 0x20c2628a788c4f 0x19b63d3879b070e)) (q (w 0x2a6c33ac9190bf1 0x1a463d280310d1f 0x8641e685f914f1 0x23d411a879b0772) (w 0x15043d187610f32 0x1e9c3d583c10f3a 0x13bc4f542198f3e 0x10141e3879b0a9a))) (q (q (w 0x264c10c8a1107d6 0x189c1c186910f42 0x1e9c01885870f4a 0x16c43d785bb0f3a) (w 0x189e1c383d88433 0x1b6c368805d0c39 0x6ec0e886bf0e7e 0x19b40c2849b117a)) (q (w 0x1e7c27484e5070e 0x44c1e483c70f36 0x1e943d58a9d0706 0x1e742de87930f4e) (w 0x15342cf85b10f5e 0xc42dd82190b1a 0x20c46083d88c3b 0x1e6c273838707de)))) (q (q (q (w 0x286420584470896 0x1e9430e8a1107d6 0x1e742de87930f4e 0xebc2cf85b10f5e) (w 0x16ec10c858d0a9a 0xe1c44740838062 0x19b654e83828c3b 0x19ac30e879b0772)) (q (w 0x1e9445e86c10d86 0x19b2348c3af0b3e 0x1a443d58a11078e 0x153404187a11326) (w 0xc43d282190b1a 0x16c43d7879d0f4e 0x15fa041c5b90b76 0x24d422e42198a5a))) (q (q (w 0x19b602e816c8a5b 0x13d205dc0bb1305 0x14242d744f583ce 0x13e60f384f88b5f) (w 0x91a156c1e50559 0x78c124424783c6 0x85e0f082168493 0x15a22d6c5090b59)) (q (w 0x141429d45698a0e 0x14fe282853e8a77 0x14f22b6c5070ad9 0x794472453d8a0a) (w 0x1b061a88a028d23 0x276a368c07713fd 0x79c4ee476383ce 0x13de0f384f69183))))) (q (q (q (q (w 0xeda2d1c5010b45 0x77414f43b786da 0x8160ed8204853f 0x81a216c36f0859) (w 0xdac1c5420783b6 0xe261b583888717 0x27ca278c1df09e1 0x252c43748e58a0e)) (q (w 0x23d64d989e490df 0x296a4a5c1e5144d 0x14042c549838986 0x26460f389908b17) (w 0xa00cc4690031 0x1834001460b8c16 0x183631481ec8007 0x7b2314c62b03d9))) (q (q (w 0x18bc0f6462b8c5a 0xdd632d837483db 0x186a30cc6c30c31 0x1b2c34a461b8cae) (w 0x18be36586628c5b 0xdd2314c6cd0c51 0x1aa431543758d9a 0x195e34386648c57)) (q (w 0x10ca305c6870c15 0x192c31b44338d0e 0x18fe325863e8c6f 0x42001c64b0005) (w 0x7cc00841e183c2 0x79e0f3801083e7 0x420f1c1e30021 0x7c400841e583ca)))) (q (q (q (w 0x192e3b8801083e3 0x4232dc73d0021 0x1e1400846638f12 0x1a1e38f80108ccb) (w 0x4234ac78d0021 0x1b6400846a98f06 0x2600482008023 0x802006c00d0401)) (q (w 0xdc4278400f801e 0x140c27c420189f6 0x13e61e788e489e3 0x162a27dc33312a5) (w 0x1244c8458b83ba 0x11b423384328d87 0x14b629688bc8d97 0xc43d2858f0d1d))) (q (q (w 0xb40f0468f8106 0x189e1d986268d9b 0x79216bc2d70d21 0xd5236cc00d0012) (w 0x17ac3cf471f8646 0x1a3e347873d8f52 0x9223b8c5631421 0x184c2ba47838092)) (q (w 0x182c31e478586ae 0x1e2632382ce8c7b 0x1cfc3c6c12d11e5 0x11c1df48e58e42) (w 0x15a24a9c3e707c6 0x1ac635885fd04ba 0x57a4c8c1390635 0xfe09b817f007e))))))) (q (q (q (q (q (q (w 0x15d24d9c34306cd 0xb1406b49db931e 0x5f40af8163016e 0x104c0e584e881af) (w 0x11412449dd898e 0xd6445685d293cb 0x15fc1388525115b 0x244bf49eb8b06)) (q (w 0xa3c4f9c00d001e 0xd941b382fd05f2 0x14ac1ed49f58f4a 0x27fe00381448a57) (w 0x280e02e83f90a55 0x1ea2502c12d14a5 0xccc2ff4a278bd6 0x1eb42f3879e948b))) (q (q (w 0x27ca525c68f1493 0x295e3d282fb05fe 0xcc40b1809706cd 0x296e19e85fc812f) (w 0x299613882e106c5 0x782538c5550ae1 0x156434e4a73804a 0xd544e785d094eb)) (q (w 0x24cc32a86bf14f3 0x1a40c04a7b8cfa 0x2a1e0c78a52950b 0x15da544c22f093d) (w 0xb842e4836904e2 0x173435586bf0ba6 0xcbc1b345c98d7e 0x15742c04a8d851e)))) (q (q (q (w 0xd6430985769523 0x2a5616385fe8c27 0x57a163c2c70b5d 0x17fa087c17d021e) (w 0xd92163c5f9058e 0x1e5c380834705ea 0x153254bc1990326 0xfac48d4a9d8792)) (q (w 0x13cc2c987a71422 0xc43d787a509de 0x1e944f9491b8106 0x284254fc25713e7) (w 0x2a8c2ff4aa1879a 0x16a44f94aab895a 0x28442bf89d30a62 0x153c1e383c9047a))) (q (q (w 0xc43d2869d0a9a 0x14944db85d2955b 0x13341c14aaf852a 0x111451c44cd8996) (w 0x25fa558c2c71473 0xa541b34ab3826a 0x1e5c36d8721068e 0x6140d581a9033e)) (q (w 0x63454b8720956b 0xe6c2bf4a97830a 0xe8c2c0439b873e 0x13cc2a64ab78b06) (w 0x174c15a85a29573 0x540014abb8b9a 0x561ee83d9007a 0x117423080b10859))))) (q (q (q (q (w 0x10b400a8672957b 0x2c622e84610162 0x27ca55fc1c906cd 0xeda560c3410522) (w 0xf61ee83d9007a 0x15c42bb83c50a51 0x240c26c43b78a4e 0x54333452986aa)) (q (w 0xaf42d74015807a 0x199e07689de807b 0x153a561c3330639 0x14dc54f4ac58b1a) (w 0x23ac2ff8ab70b52 0xfd43d5855913a6 0x643d34a9f87d6 0x2a7c34e85b909de))) (q (q (w 0x1e643d185591556 0xddc3cf83d70ec2 0x135c45b8aba953f 0x17842f3849d084a) (w 0x180455184d6958f 0x24b42cf85550d16 0x2b1c22e852d0556 0x143c100862d0d6e)) (q (w 0x1e9c1c3852708b2 0x2a7c3d583f50b72 0x1eb42f787950106 0x1ea42f087b10bce) (w 0x2ab2155c79f0bd6 0x1ebc1eb8a9f1236 0x17bc3ca89930f3a 0x17843d885e70f5a)))) (q (q (q (w 0x11663cf85eb0f52 0x1a2c1ec84a109ad 0x117433c892d120a 0x179c2dc87ac8a5b) (w 0xe1c3d346b78f3e 0x1eac1fa852d0d6e 0x1ebc155842308b2 0xaae3cf89930f3a)) (q (w 0x156434e858d0bf5 0xec430e445987ae 0x25c42dc87a7046a 0x1eac1fa84d70d12) (w 0xde4267833d08b2 0x1e643d1808306ee 0x264c3ce84d30ec2 0x179c3d685ef0f2a))) (q (q (w 0x17ac3d485e10f62 0x8d615584ad0f3e 0x13cc55c83c90d39 0x1b6c35f8aae88b3) (w 0xfdc49988eb0b06 0xe1c296845d07d6 0x15642de84590f4e 0x1ec42f387ad07ae)) (q (w 0x1e7c2f587a90bc2 0x13ce2dc87a688b3 0xfd429686b7870e 0x8d421184590f56) (w 0x1eb44c9879d0f5e 0x8d6155879f0bce 0xc7c18e82b90559 0x13fc1b98aba8557)))))) (q (q (q (q (q (w 0xad430786a70d76 0x22f42e9824d043e 0x1a2c4c788ab0aee 0x149c26b82990d1a) (w 0x936321816a843f 0xad61d083a711d5 0xa9c3c982ed059d 0xbb445c4459853a)) (q (w 0x1ae44558aba89ff 0x12bc1db84330d5a 0x14b6293821f0962 0x1e7c2f385bb0f59) (w 0x4f418e4235846a 0x13a245ec2450d4f 0x124c1da491b9432 0x87430743b588ca))) (q (q (w 0x1e9c1c38460953f 0x16f43c985b901ce 0x2ab62a3859c9547 0xd9409081590245) (w 0x8f611e831c82b3 0x2abe48d847d09cd 0x26f255cc2b51211 0x2ae4513452f8a5e)) (q (w 0x1e84524868f0f3e 0x26da563ca9b046a 0x1ad432a83590b7a 0x1e5c44a888d0342) (w 0x287c2fd4ac98db6 0xa5c35685611156 0x9c4170822b0aee 0x2b24514836706ca)))) (q (q (q (w 0x105c2dc87a70a4e 0x1c841bc837707d6 0x1eac3478a370992 0x39c07282048d5b) (w 0x1184289863704ee 0x24cc44b869906b2 0x1b2435f82010caa 0x67417785d31186)) (q (w 0x3963d587a70a4e 0x24cc23080e71481 0xd9417085d30d7e 0xe1c07287971452) (w 0x1c042dc87a70a4e 0x119424184930f3a 0x1e543d486ad09d6 0x161c3d785ef0bd6))) (q (q (w 0x1324390837906ee 0x29243478a370f3e 0x1eac54d82350f42 0x2dc06c4205958e) (w 0x39205bc1210246 0xcec4f940e588de 0x274c2ff85370b52 0x1e543d4855911d6)) (q (w 0x2a6c3cf85ef0bd6 0x1e84524868f082a 0x273c1aa4121846a 0x1c0407287968a27) (w 0x6d40dd81c10e42 0x1aac0e9889481cb 0xf7407189710e02 0x39439f805d0d9e))))) (q (q (q (q (w 0x15042dc87a7070e 0x6142c387af07ae 0xfac09087ab040a 0x292434784170db6) (w 0x19a2072c2350f42 0x1b6c09683f90d6e 0x1e840e381d10e42 0x8140c28a49046a)) (q (w 0x1ea407284e487af 0x8d43d0879f0bd6 0x15d2072ca491486 0x22ac4c785d11396) (w 0xbbc1ac864f0ca2 0x1b6c3cb888d07f2 0x18de0c281bf0382 0x1b6c2e981d5154d))) (q (q (w 0x233c499805d0d7e 0x6142938387076a 0x119431b873f01c6 0x2a6c10281210f56) (w 0x1c04241879d0f5e 0x292434780e50926 0x292427982350f42 0x4862ac89ea81cb)) (q (w 0xd6432689331545 0x292423781210d82 0x17ac3d484e1030a 0x6fc54d80e50f3e) (w 0x1ebc0e0879705de 0x1e8410281bb0e02 0xed65248a43046a 0x193413883ef06b1)))) (q (q (q (w 0x156444d85830b7a 0x1e5c36d87ab0cda 0x1ebc0e981d107ae 0x81427081851492) (w 0x1cfc09685eb0f52 0x1e7c2648721076a 0x2a6c11a87a101ca 0x24b435b846087af)) (q (w 0x11bc0718a530c42 0x29243d783d70e02 0x1cfc0968205030a 0x1e7c2648721076a) (w 0x2a6c11a87a101ca 0x160a072ca491486 0x156c2a64205852a 0x121c23f8382846b))) (q (q (w 0x125c2478382876b 0x11141e6889087af 0x121e2ad857e88ff 0x123e2b0833b0bfd) (w 0x125e2d583370bf9 0xc6418e80c30559 0x16ae1a585fe89e7 0xde452546378ac2)) (q (w 0x1ab650c88ea8d33 0x1ade1a4834b13e5 0x1c82192c32512c1 0x1b0625684b50c6e) (w 0x5aa243ca19090d 0x14404e46cf81c2 0x22462b285fa8f53 0x39607285b11491))))))))) (q (q (q (q (q (q (q (q (w 0x225603881b102fd 0x25fa467c07102fd 0x17ea4bfc06d00ce 0x6e447249cb8ac2) (w 0x15d2472c9f514c6 0x157c16349cf947e 0xee411a4a298706 0x22de45b84d8846b)) (q (w 0x2b02521c34113e5 0x292e1b48365051a 0x133a521c3451485 0x73c5254a5386f2) (w 0x9cc13b860e9497 0x2a9e19983189547 0x2b0639f812502d9 0x26da563c0ed02dd))) (q (q (w 0xd92525c2e11496 0xf245054ac98392 0x1cfc54b89689417 0x25a60c280db0302) (w 0xe2254bc3bb07c9 0x1c0200dc5110036 0xe260d486d101de 0x26e2565c3b907c5)) (q (w 0x28e41c14405880a 0x5fa4dcc559056a 0x2292566c3e90096 0x4d439048a581da) (w 0x29762988a5c959f 0x48a568c2a9063d 0x1c04472835d058a 0x27cc2e982e105da)))) (q (q (q (w 0xa3c29283a70756 0xe9e55b857f0526 0x1cfc36d838902f9 0x61455b83f3052a) (w 0x2b3a1c4c0cf0f2e 0x1cfc36d86d10346 0x2adc1f98389052a 0x286a1c4c0cf0f2e)) (q (w 0x165c2fc854d0792 0x1e9404180310b1e 0xbb452587008063 0x3b422843ab8f26) (w 0x164038879f0e7e 0x11461c2846087e7 0x13641f983e712d2 0x1b1c30b89331202))) (q (q (w 0xeac2e986c90d7e 0x1e6c1f584010db6 0x1e742de879301ca 0x1eac29385bb1326) (w 0x16c43d785b90f4e 0x17b417285d28b2f 0x155434586591156 0x165c14c821f09ae)) (q (w 0x1d843d187ab0a4e 0x16e43d385bd0b0e 0x16c43d785bb1326 0xe9c4db421f8be2) (w 0x1a2c30b88ab0ba6 0x149426c879f0d26 0x10241f3857f0712 0x16e42ac80310736))))) (q (q (q (q (w 0x264c3ce85bd0f26 0xa662d887af0b76 0xc742c888e70491 0xccc32f42e58636) (w 0xa6439e43898642 0x87e072879b043e 0x1e5c390834713e9 0x1c040c281ad0346)) (q (w 0x87c54d4299956a 0x1ae210fc7a11492 0x4cc53f439b8866 0x13721d3c1250cee) (w 0x23401c44d788d2 0x1ec4259879e8b2f 0xe9a32cc21f0f42 0x238c3ca8793054a))) (q (q (w 0x5821d3c16d11a2 0x1c0433b80cd0386 0x1c439f83a702da 0xeec12340cd80b2) (w 0x1b04555854d0a9e 0x155c26e43a78ab2 0x1c456080cc8aaf 0x143a066c05912fe)) (q (w 0x1024475401b8036 0x164c35b80830a6e 0xe9c2ac89d30bfe 0x20e25a8721095a) (w 0x185c1c280cd07cd 0x2aec1d586c91186 0x18b435c86db0402 0x254421983eb0802)))) (q (q (q (w 0x1ebc1c985270a5a 0x16e42d880310f4e 0x150404187ab0b7a 0x1e6c3b087990f46) (w 0x161c2f884ad01ca 0x12bc25886591492 0x87c3cf84b50e42 0xc63cf8a270f42)) (q (w 0xc42dd85b11325 0x15da018ca490f42 0x20e2008a3d147e 0x27ca066c38d07cd) (w 0x27d419f85390686 0xd9c17e8296874f 0x1e5c48e834714c6 0x1b6c0d481ad0e02))) (q (q (w 0x14b64b4845e8867 0x28c04f822d0d6d 0x28e535804f02c6 0x14b22c9c5270aed) (w 0x185c499849d07e6 0xeac2e986c90d7e 0x1e4c3ce87af0a4e 0x13542de85bb0b62)) (q (w 0x1e8410f80310cb2 0x16e43d380e50f36 0x12b452484330f56 0x1c8432c8031030a) (w 0x1e8410f879f096a 0x22544668ab28757 0x33c0cc80a30e7e 0x1c040c283a70f2e)))))) (q (q (q (q (q (w 0x1c841d5840f156a 0x12b432c879f096a 0xc4072879b043e 0xeac14c86db0f42) (w 0xc632c87a10062 0x5f2051c8d70635 0xcfc0ae40cf81f2 0xa6648c8a28843f)) (q (w 0x254a1d3c39d12a5 0xeae1bb839d056a 0x12443d782ed1481 0xfce34784930e02) (w 0xe2419e819b0e41 0x1b4409f86db0636 0x129c0b8873f00e2 0x1e4c073845908be))) (q (q (w 0x24cc2f787950b7a 0x1afc32a86170c8e 0x149c1f985d30d92 0xf9c02c85b90f4e) (w 0x3943cd8699080e 0x1eac54d879f0f4a 0x1e743d7839d08ca 0x124c38084910906)) (q (w 0x5c60188a490d1e 0x9140a180c51559 0x167c18c831b0bf6 0xb3c2e78389053a) (w 0x226c30888ab0c9a 0x1cfc3c680ed0c42 0xe263c987210f3e 0x1e5c446846f1159)))) (q (q (q (w 0x6ec0e081bf0e02 0x16e43d385270712 0x16f42d887af07de 0x16ec3ce85ef0f2a) (w 0x6143d58a490f3e 0x5c427284c909d6 0x1e6c3d28699080e 0x289c54d803101ca)) (q (w 0x26e41d341718f3e 0xe2453b43a786ee 0x11bc09043898f3e 0x6ec0e087010f2e) (w 0x6142de83ef0712 0x149427284c909d6 0x101c1d385bb0f3a 0x1a6435685330f5e))) (q (q (w 0x29240b8868f0f4a 0x2a6c01880e50f36 0xd92018c79f144e 0x124448c40e59486) (w 0x2962090c4eb09d2 0x16a42fe417181c2 0xe9e2d485fa8713 0x15fa1f7c4030915)) (q (w 0xfce2b185f90bae 0x28f2219c2590bf5 0x60222cc401139e 0x1bc3c944d580e2) (w 0x14ce122831c8a5b 0x12d43e7833d0e45 0x17ac3e345d78966 0xc9625983248cb3))))) (q (q (q (q (w 0x1d9a296c52d02fd 0xbbc3e6465f826a 0x1a2e120831e8cef 0x9b2347c04903c5) (w 0x4dc32f4699850e 0x1ade11f87928cbf 0x14a235cc245063d 0x12aa294c47905de)) (q (w 0xe0a340c4db0d02 0xc7a360c4c70986 0x1d9a36dc31d0572 0x1c063e1800f001a) (w 0x9a2390c3f70db9 0x24380473d8512 0x1d8619e85fe8e03 0x9aa3cac06b04d9))) (q (q (w 0x90418e479b8516 0x1e8e4de85528f3f 0xfa23d2c27f04d5 0x85c13747a780f2) (w 0x1ebe12187ab93c6 0x9ba3d8c2b90bf9 0x38c4bb488d805a 0x4e40da817e912b)) (q (w 0x230e04083e6915b 0x234627a859d0b89 0x1d9a472c2a30631 0xef2473c141027e) (w 0x254e2a9854f0796 0x25a62aa83af12d5 0x1c021cdc39b1575 0x103427447018f86)))) (q (q (q (w 0x264e17e836892ef 0xbe41b249b78522 0x26ca50dc33f13eb 0xaa418d49b3851a) (w 0x1ef42f087ce944f 0x28fe19f83649453 0x11e423589d70f99 0x2906039826c93af)) (q (w 0x592521c521042d 0x17fa0b1c1630172 0x8a410b4a4984b2 0x29ae0de83689497) (w 0x1c0253bc20d04d1 0xc6253fc32f065a 0x284254dc31d0186 0x1bc3904aab87a6))) (q (q (w 0x152390c79311fe 0x96e0af816104b6 0x23fe17c82fd0e01 0x16ba556c12d02d9) (w 0x1c72221c58f0886 0xaf4156458f8346 0x2fc01181e49567 0x7d413f8986956b)) (q (w 0x249649283589577 0xf9a560c0bf03c9 0xaaa4cdc91f1336 0x7841374acf847e) (w 0xba44924ad383c6 0x1de03b8acc924b 0x133a566c0fb02f9 0x2b562fe85fb07a6))))))) (q (q (q (q (q (q (w 0x40256bc3cd0841 0x27c256cc0050016 0x3cc3bd438d871a 0x159c2ff49f181de) (w 0xfbe1f781208acf 0x2b6e2a783cb0aa5 0x15da334c3f90cd1 0x9040184add87f2)) (q (w 0x2b862f087f295bf 0x1b82571c0ed08bd 0x2b963fa8745032e 0x2b9e3ed85e310bd) (w 0x1ffa574c0ed14b1 0x198a575c6f5050e 0x2bb6433800d0012 0x2bbe140827b0011))) (q (q (w 0x2bc6140827b15d9 0x2bce140827b0db1 0x3400481e304d1 0x2bd6006800903c2) (w 0x1f7c00680090ed5 0x2be603d818095ef 0x10c5394afb81e6 0x2bda539c26b04d2)) (q (w 0x8fc0f14af7801e 0xc7257fc31d15fb 0x2a6c5394b018282 0x2bd60078af49607) (w 0x8dc581cb030639 0x24006865a960b 0x2c1e3a9800f0ea6 0x2c262fd844b0b5d)))) (q (q (q (w 0x24585c00f0edd 0x2c363fb8237047e 0x1fdc004800d1615 0x2c3e03d876e9617) (w 0x16042c283cf0ad5 0x2c4603d89e08ad7 0x2c4e077813f0305 0x7ce03a807b03e5)) (q (w 0x1742587c075161d 0x20410a4b15916e 0x1dba10ac181137e 0xc0a58bc13f0282) (w 0xb5611282b705aa 0x2c663fc83870fe1 0x254a58dc5b90b76 0xafc18c4b1d9182))) (q (q (w 0x8ac1128268963f 0x1584584848e9643 0x6dc5424b098676 0x2c9619d84f29647) (w 0x16ba593c4410861 0x15842a749f993f2 0x278418e4b298472 0xadc58f4b2b846e)) (q (w 0x16b64fc85ac963f 0x27e61fb84011049 0x2cb625984b50e75 0x1f6c0a0813f1225) (w 0x2cc60dd8180965f 0x1c3a599c07b04d9 0x161259ac84f08f2 0x100445c4b379432))))) (q (q (q (q (w 0x12d43924b398352 0x15642c04b3b8fb6 0x1ec1128216967b 0x2b3259fc26b04d2) (w 0xf440b24acd826a 0x42263c4c709d2 0x2d0603d806f00ea 0xc6a5a1c07b0305)) (q (w 0x21425a2c9a3055a 0x12fe596872d097e 0x5040bf80450639 0x5fc55a831a965b) (w 0x2d1e2d285fa956b 0x15a255acb2d1569 0x17ec1208b4987a6 0xb0c58f8b4b8bfa))) (q (q (w 0x2d3e19b8318969b 0x1525a8c0b90231 0xf560ae816107aa 0x154a5a9c24112a5) (w 0x1b445694b558482 0x2d5e2dc88d08da3 0x2d662dc84f10a45 0xcbc1968b2115e9)) (q (w 0xddc1bc84d096b7 0x12e625f84b896bb 0x13d25afc2ff06d1 0x2a6c2ce82410b72) (w 0x17f25b0ca27018a 0x15aa5a4c5fb1692 0xd925b1c2690482 0x2c9a5a6c32d169a)))) (q (q (q (w 0x9b25b2c59d0b76 0x82c3ca4b678426 0x8fc0f18b070f2b 0x1940f04b69846e) (w 0x2da4135826900d6 0x82c035826696d3 0x105c1c142678506 0xa413644138826)) (q (w 0x9fc5834b6b8046 0x24642674b6d850a 0x2dbe22584cd079a 0x1d325b8c3f509b5) (w 0x15ca5b9c75f0bc2 0x16544de4b758a4e 0x46e01a811a96ef 0x1d325bcc33306c5))) (q (q (w 0x274a5bdc75b0bce 0x17fa54ac559152a 0x1d325b7c5fb16de 0x17ac3ab4b7d8bde) (w 0x2db439f4b7f8e9a 0x2db617f8b788e7f 0x17ea5c0c5e90eb5 0x2df43a14b838ab2)) (q (w 0x2e161a485fc96fb 0xf925c3c4ad0bfd 0x1d7a5c4c40d00e6 0x1c125c5c7430bc6) (w 0x1c0a5c6c7e908de 0x14fa5c7c7cd08de 0x11bc38843a38746 0x11ac42e453f88d2)))))) (q (q (q (q (q (w 0x1c325c8c53f0e32 0x20f45c9c82f08f2 0x1141344b959722 0x13042b48602808b) (w 0x8444c3460386fa 0x7d4129825d04d2 0x238612188e0972f 0x2422022c04504d9)) (q (w 0x1d6a484c37714ce 0x8a41364b998b72 0xefc4494b9b845e 0x61c3674b9d86ee) (w 0x2e7e18086968d9f 0xc6c18e823f1581 0x1b5c0d6874e9743 0x90451548d391a6))) (q (q (w 0x2e962af85fe9747 0x2e9e3e483f50f71 0x2ea614682910e01 0x1d9a5d5ca1509d5) (w 0x1d8a5d6c0ef01e6 0x140c46047638a06 0x13de28184f69183 0x25fa27cc25909f1)) (q (w 0xbd447f497f80e6 0x234e4698ae491ff 0x26da50dc1c51435 0xb452149b7839e) (w 0x14fe29f8b929487 0x1b62572c0f51759 0x3cc59146d9801e 0x1e9611c87a49647)))) (q (q (q (w 0x2812361c5030d85 0xe841d54a05830e 0x2c260fd8b088757 0x2d825a6c1fb1699) (w 0x7f455d4b618552 0x2b3e0058ace9577 0x14a204bc1c9012d 0x2044cd45298356)) (q (w 0x147c2cc89bc9337 0xf62c8803c9727 0x2bda1dfc04b077d 0x4d41ea4af78fbe) (w 0x346005833f01a2 0x292a1eac00513fd 0xef228dc02d0a36 0x141c2c049ff878e))) (q (q (w 0xe1c43b4bad8a0a 0x2e741c84baf9056 0x1c9a5d9c99b1763 0x1245394bb5833e) (w 0x2ee609b817e976f 0x91a5ddc0f502f9 0x1362a7854d009a 0x28fa54cc1b31531)) (q (w 0x3f45694a3f8366 0x1bc46c40f981f2 0x1fc03c865a81fb 0x153c56d856c91b3) (w 0x21cc29388868adb 0x2efe0078ad2977b 0x9ec1408aef001a 0x3400786949783))))) (q (q (q (q (w 0x181a5e1c86b0012 0x2c0a5e2c0050776 0x2f40a14bc78482 0x2f2e11c82689793) (w 0x2bd25e6c0430109 0xc6a5e7c32f065a 0x156452247838f06 0x27b614989ec97a3)) (q (w 0x153a5e9c2550631 0x3c0f34bd58482 0x2f5e2818009001a 0x7825ecc2a10db1) (w 0xfe44134bdb801e 0x18ac3244bdd8dea 0xc7402581428c93 0x2e3c3dd4bdf9536))) (q (q (w 0x2f8e07189ae97c3 0x273a5f2c5270b9d 0x84c4de49cf8802 0x4a4093800297cf) (w 0x2fae4bd89bc97d3 0x196a5f6c06b04dd 0x16b42fd4bef8086 0x2fbe0118bee97e3)) (q (w 0x153a5f9c9c70cb9 0x16125fac56d04b2 0x17743ad4bf78816 0x2fee1408a7697f3) (w 0x2c25fec3870e91 0x8b40ac40b1870e 0x2ffe0e9836909ce 0xda25fdc24117f5)))) (q (q (q (w 0x231a600c2fd03a6 0x231e176846f01ce 0x300e58f8b2117ad 0x1aa2602c3370635) (w 0x218c007800d0012 0x302611b8a9a980f 0x302e007800903c5 0x3c00680090ee5)) (q (w 0x82c1344773903e 0x4ae095872c903f 0x27ca606c96f0061 0xd140f081e30e7a) (w 0xa240724c0f8682 0x24072cbad06ba 0x304660683450682 0x126403b81030231))) (q (q (w 0xd7426f841d0072 0x3642ed857f052a 0x141c5d6892b0722 0x14241bf83810a0a) (w 0xd1c607800d06f6 0xd042db85b50b66 0x1de6088c0d068a 0xd1403b80e5001d)) (q (w 0x176a03bcc0d0682 0x29cc01840e587ae 0x4ae099812a8703 0x14d459e83330fc5) (w 0x1de60680770526 0x7840f1873d14ad 0x1594006800f0012 0x1dc17f82fb0a0e)))))))) (q (q (q (q (q (q (q (w 0xe4619985fa83c3 0xa2424ccbad15e9 0x1dc17f82fb13e6 0x16042ec88908a6b) (w 0x14d41a2828f00ee 0x384386407783c2 0x2448941e181da 0x4229ac00d001e)) (q (w 0x1b4a2ecc6870346 0x152448c1a3033e 0x1060b281610082 0x4be09781330e39) (w 0x78438180e30f75 0x63c0c986ea83c3 0x27ce00680109257 0x2bb229ac8530a69))) (q (q (w 0x3b43d94853801e 0x295e2dd85bd0fae 0xd9a576c0ed05a1 0x8c0be4c0d837a) (w 0xba40c88354981f 0x18fe31f86ba9823 0x23e1d2808f0071 0x1e6a1d2c28706cd)) (q (w 0xa341b34c1380de 0x305e1c383dc982b 0x33247bc1bb11ed 0x81203ec40700fa) (w 0x17bc41642058ab2 0x231610d88c49833 0x9b260dc9e30061 0x7040bf4c1d8416)))) (q (q (q (w 0x2bec09b88fc983f 0x2ad655a817c9843 0x179c4164c238272 0x309e143879c984b) (w 0xfc2551caa30d75 0x1bc45643f188ea 0x30ae09d88fc9853 0x30b609c81b51569)) (q (w 0x15ca617c13b0635 0x25622b9c5cf0be6 0x1b445845f3826a 0x2566037817e80db) (w 0x2612121c24304d5 0x84c47e498580ca 0x30ce03c826a9863 0x1dda61ac1371459))) (q (q (w 0x154261bc28504fe 0x30ee2ad8c398772 0x104a61ec40d09d5 0x299c27584e70986) (w 0x1b9c3958c3f93ba 0x6640ca818b105e 0x6443868833030a 0x270e27789c29883)) (q (w 0x1caa621c27915b9 0x69c0d0870d0be6 0x1ec03a86e711fa 0x5e2622c18500de) (w 0xb4a623c0ef026a 0x30843954c498406 0x2f40d381a10e1a 0x31140c2818102fe))))) (q (q (q (q (w 0xd0c17e87769843 0x71450d836706d2 0x312e02c826c988b 0x313644d868916e1) (w 0x286c140827b0eed 0xbec51f4c45988a 0x313e2d8893e947f 0x1812628c20311b5)) (q (w 0x100c53340eb81d6 0x2afe1438abe8c0b 0xa0413d82b70eed 0x25ba629c36706ca) (w 0x2e1a62ac2b9056e 0x24042ba84db0aaa 0x2e1e3288653131e 0xf9a60ccc190fad))) (q (q (w 0x17ac4164a439486 0x31660128a4a98af 0x316e44d830f02d5 0x5ac310830b1445) (w 0x317622481649447 0x139c274848d0825 0x224c56b83e498bf 0x1a5e17c869695af)) (q (w 0x29c2630c3f51171 0x167c27285f907d6 0xf4c1c14a7188ca 0x26a24c5c5831316) (w 0x3a407549a99156 0x3ae17d836481d3 0x17f2631c2010a29 0x15642c14c658b4e)))) (q (q (q (w 0x6fc20c84e898cf 0x31ae0f0874a98d3 0x262a636c1d512ed 0x3145b2498b888a) (w 0x24642734b658b3a 0x31c62ee883a98df 0xdd61ba867f08f5 0x11ee12882590aa1)) (q (w 0x173c2e984390b45 0x14de29b83828873 0x317a33fc4171231 0x30843ce4c5f83a2) (w 0x6843954c218e96 0x31d62ef888a98e7 0x177c4244c7790fa 0xbac1aa4c798bc2))) (q (q (w 0x2b86570880298f7 0xa7a63ec5dd1099 0x1784427463d8c7a 0x12cc4274c7f9116) (w 0x177c43e4c819116 0x1a9e11f86a69907 0x31da642cb2b0061 0x8dc0184c878482)) (q (w 0x322e2ee88869913 0x2102646c07f04d9 0xdbc2314c8f8bc2 0x9b40184c9186d6) (w 0x9c402c82031927 0x774059863c992b 0x2d9e03f8b668c7b 0xd6264bc2690061)))))) (q (q (q (q (q (w 0x23ca64cc2e704ea 0xcaa49cc0ed1272 0x1274527432b8c92 0x19262f38888893b) (w 0xc2527c07913c5 0x178463e4c9b8f56 0x177c2ee887a98fb 0x2fb61208bec993b)) (q (w 0x23b264fc9cd0061 0x1e52476c25d04ae 0x2b7c18f47958506 0x328e03f826e9943) (w 0xc7c134829d1891 0x318e3168c62994b 0x27e437283f50de5 0x31f4324885093f3))) (q (q (w 0x323e647885e8c93 0x329e44485e510fd 0x277a645cc8b1115 0x9aa654c2e901ce) (w 0x32b611b8cab84fa 0x19de4da86770e05 0x26d64da8a070e0d 0x114c0f080e70df9)) (q (w 0x302e0068c0a940f 0x294261cc55f1871 0x50a528c78d096a 0x21ea657c00f001a) (w 0x198a43dc5e70bd6 0x32c62f3887b117a 0x32ce19d83370a69 0x2f4a65ac2b10c79)))) (q (q (q (w 0x17ac42b4bd38676 0x1e0e3c18318996f 0x8f2429c86710a5 0x17ac411423d8676) (w 0xbac36e48239036 0x276c3114cb98dee 0x32ee2f2888093b7 0xc7a65ec0430285)) (q (w 0x203a65fcc0b195e 0x162a660c8090bd6 0x178c4284cc3816a 0x140427e85cc998b) (w 0x20b407687bc89fb 0xc645e98c0a8b9b 0x1364251849c97a7 0x1794426449d9516))) (q (q (w 0x30aa424c87b1092 0xfac04f487b827a 0x1400381429517 0x331e019809c9857) (w 0x33260068bd91809 0x27ca65fc6d9197d 0x1b624f9c009001e 0x4cc3d94ccb857a)) (q (w 0x33162f78cc4999b 0x30ba667c5ef109d 0x4ec4894c2f854a 0x6b436a4cd1827a) (w 0x3c432d4cd3834a 0x25c449980b099ab 0x21442f5887e8163 0x11a42e9487f98f2))))) (q (q (q (q (w 0x293443c4c7985d6 0x335e32c87bc949b 0x212a66cc3870a29 0x2c1a442c8850bc2) (w 0x2dc266dc339066a 0x20a266ec3571206 0x2f0a66fc7b905d6 0x1a1a670c70105d6)) (q (w 0x338e0068009001e 0xd261a5834915ed 0x15aa1a5c13714f9 0xb4a2b5c58104ba) (w 0x1c9a53ec319053a 0x12d43934ce5831a 0x33a609e876e99cf 0x8bc675c2511815))) (q (q (w 0x20ec2f2883699db 0xd141a08bd699df 0x2ab2679c29319e3 0x1b52321c4b50c86) (w 0x2d2267ac18d032e 0x213a67bc1fb0682 0x211a67cc87d0bd6 0x1d7a67dc8710bd6)) (q (w 0x27d267ec7570bbe 0x7ec14b49f58682 0x163c36b429783ee 0x3314486458f99ea) (w 0x17a42f18888921b 0x1fac2ee87e6998b 0x17843744cc5998a 0x33fe2f0884699eb)))) (q (q (q (w 0x1cba37cccf50df1 0x6345284cf58312 0x30561978c1494a3 0x1f9e2f385ef0fcd) (w 0x34060cc81930e0d 0x1f9c3ec85e91099 0x6640d586fc9a07 0x1c3c2f787049a0b)) (q (w 0x1c3c2f387169a0f 0x1ef42f787b29a13 0x38c235849c9a17 0x34004877a893b) (w 0x63437d4d0d801e 0x67c38e4d0f8326 0x3432687cd0f0dfa 0x11e43f44d0d908a))) (q (q (w 0x30361468c0c9a23 0x1b9a689cc0b154d 0x27ca68ac70d0352 0x6a436a46ed8dda) (w 0x3032448c8910df6 0x344438249f3868a 0x65c0d486fc981b 0x1b5c0c986d29a23)) (q (w 0xbcc4834d119a22 0x17762ee8852920f 0x1b944128b391041 0xd82372c70b1052) (w 0x214a68bc1c9051a 0xd1c5644d19867e 0x1362ac804c9593 0x345a64ecc9d194d))))))) (q (q (q (q (q (q (w 0x7244d94ca78686 0x17762ee87909a2f 0x1e463f485e31115 0x2f6e006800917b5) (w 0x272a219c4331691 0x17bc40d49cb868a 0x16b44e54d1b8faa 0x1f622d6c3450ac2)) (q (w 0x7240b049cb9676 0x2cee1488ce282c3 0x2cea671c73119c5 0xd941b4832d065e) (w 0x2522552caa50e62 0x27641234949826e 0x255e1a18956848f 0x23a1dfc3c9077d))) (q (q (w 0x20446c408f803a 0x5de0bb8bee91b3 0xd224ecc2c9140d 0x6bc6234349867a) (w 0x16b60fd85ac940f 0x121a59dc1b11869 0x7ec068448786fe 0x2fbe17e8bfe81a3)) (q (w 0x1ac24c3cbad130d 0x70c61f46b18982 0x30d665887e697ff 0x2a925e9c50717a5) (w 0xde403e4aa5839e 0xe6e27e839a80fb 0x28ca0bbc0bd02ed 0x6cc06844fd8382)))) (q (q (q (w 0x24261bd890881a3 0x262a358c5a70d61 0x634321498b975a 0xc6428386d88c87) (w 0xc7a519c9890a9e 0x2dd44254c3f83ca 0x1ba425a86d4988f 0x347612a8c0a9963)) (q (w 0x2a82689c6d91a25 0x17ec22584cf06ee 0x9220ffc1ff0bfe 0x2ff43aa4aa184a2) (w 0x1f841c387d497fb 0x1b7c2f786e89a3f 0x13ac457849a9a43 0x3496518841f1a47))) (q (q (w 0x139a693cb8d0fad 0x1c3a62ec4c318ba 0x34a63a686e9031e 0x34ae197832d1785) (w 0x34b6197832d10a5 0x246a697c33f06c1 0x305a698c4e7091a 0x32444034c1787f2)) (q (w 0x34ce14080309923 0x3312667cccf0fd1 0xc410482690482 0x34de10489649a6b) (w 0x34d66998d351939 0x1f6a519c2411465 0x33123ebc7d708d2 0x26f41b1827b1466))))) (q (q (q (q (w 0xd7c5e38cc49a73 0x32740188d351a72 0x9042b6435f8b82 0x32746628d35865e) (w 0xd7c01885c1137a 0x2bd42ae8c9c86bf 0xa241788987175a 0xd7c4f6803112de)) (q (w 0x34dc64e49ed8b82 0xd7c0188bad179e 0xd7e66289ed06ba 0xa041b282f10bb9) (w 0x34d464e42f184f6 0x1772178c9bd05e2 0xd9c1b4832f05e6 0x170401882f1144a))) (q (q (w 0x33d43a742f186be 0x3312179c58f0dd6 0x289424c42f185e2 0x126648380310512) (w 0xa3c1b38b970061 0xd7c178849903fa 0x217c234883e83fb 0x7f62de81fc851f)) (q (w 0x1cba178c3431275 0x61c39b435f830e 0x311c42744998e2e 0x28cc1408d368bbb) (w 0x26f442483330b5a 0x7f62de81fd0062 0x16b63f085ef108d 0x7f62de81fd1a05)))) (q (q (q (w 0x1d0a001c05b0005 0x1f5c3f4405b9702 0x24ee1408368920f 0xe06f80dd0005) (w 0x17fa06ec5c103f9 0xd1c274836709f2 0x65c51e40df8992 0x27b6148836083fb)) (q (w 0x90a470c55511c1 0x34143a2424380ca 0x6a43704a339a02 0x2e5e09f80ce9703) (w 0x2c3e58781ad1681 0x2c5c5a0c1ab0dfd 0x614587817f0282 0x6145198b971466))) (q (q (w 0x1f440d58704972f 0x311e2de8648979f 0x61407a8b0f0301 0x34060c2895b19eb) (w 0x2f12537c06f14dd 0xcec6644bc580ce 0x30bc3b74d35863a 0x2e5a617c33d0d4e)) (q (w 0x17ac3f94d399a02 0x34d411d8cc89a77 0x1c9c09d8ce88477 0x2c5e58b8745031a) (w 0x78a664c33d1845 0x33a618e831b054a 0x34d641385e71035 0x1a1a66ac0f519a9)))))) (q (q (q (q (q (w 0x21e2343c13f0272 0x19c54b4d3d8bca 0x1f8c1f584011a42 0x2a5e5c0870680cf) (w 0x2e060c28bbb145a 0x2eee3b585ef0ef5 0x5f269fcb7d019e 0x1bfe37f865b19aa)) (q (w 0x1c9c07a819f0e0d 0x10c0c281370302 0x3396672874499ab 0x350609b80f50df5) (w 0x350e5be80430302 0x35163e885ef0fe5 0x153c10485070475 0x212411dc23f17e6))) (q (q (w 0x8fc18f82a7137a 0x17a42de87fe9a8f 0x19c68d4d498fa2 0x9c4470406787ea) (w 0x1a344c785770ae2 0x16b4293806709ba 0x16f402d40678fc6 0x11a42e18c1891c3)) (q (w 0xc46238d4700ce 0x16f43d1884880cf 0x19c3d1c0490096 0x904152831e80cf) (w 0x352e2de86629a8f 0xc7a6a6c77b0bce 0x352a6a7c1e503c6 0x1dae6a7876b0bd2)))) (q (q (q (w 0x351c6a5c5bd1091 0x35462de8d029a9f 0x19c018876b1a9e 0x339e67387f28ed7) (w 0x3c1048b2105bd 0x153c19b833b0a0e 0x26f442482411536 0x82605e80c30b7a)) (q (w 0x19c3b58d4d1aa2 0x1c72033c031188e 0x1dae67281a50332 0x30bc35381990dfd) (w 0x3404082876b067a 0x1d22617c185172e 0x1d52672c7ef0332 0x1bfa6a6c7f90332))) (q (q (w 0xcf467446ff8356 0x340409e876a9a9f 0x66432d4b97972e 0x34063b58b170276) (w 0x2d063b78cf51681 0x238267acd391aa1 0x2c6178d490332 0x34fc0cc8d4891c3)) (q (w 0x1dac0c288e11a9e 0x30be0cc8d4491c3 0x5240c28b971a86 0x2e5c6808d50972f) (w 0x28cc3b5810511c2 0x311c06e806719ea 0x17bc42540678062 0x8ec69e48e18fca))))) (q (q (q (q (w 0xc7c15389bd1102 0x16f4440423b847e 0x8ec153c7e50bd2 0x21e42de8cba8477) (w 0x8ec15386651a8e 0x8ee0338031188e 0xa9c3d182090cc9 0x19c0188c470476)) (q (w 0x179c2de888680cf 0x1a52033c067109e 0x1e6a104c13f0282 0x90461f423b80ca) (w 0x1dc41c142a79a8e 0x19962f089108bd3 0xb7a2aec55d1575 0x3c417b8b3d0452))) (q (q (w 0x14a44b08d0904e2 0x1cdc42984b505bf 0x353c1528321066e 0x9140f1846919d2) (w 0x1ffc58489c9135e 0x26f43f386491092 0x3742de85e70592 0xb7c32442f780ce)) (q (w 0xb7e68182a51092 0x31c17780f11a11 0x167c221844f1242 0xb7c25689d3058e) (w 0xcdc4168d0d08d2 0x33a42e182a50642 0x2c242ac82450ef6 0x340c32488491392)))) (q (q (q (w 0x132063c7f3137a 0x31a078c9c904a6 0x19c06e82f70b7a 0x91615e87b0818f) (w 0x20fa16fcb190fdd 0x178c68f42f798e2 0x1645564443975e 0x179c41d444f9136)) (q (w 0x27244e081e28a53 0xc540ff8bf08b87 0x4ec4de85591392 0x134c42489bd0b86) (w 0x31e32480c700ce 0x340a0ffc5e70ffd 0x10c30340c7818e 0x16f406345c38096))) (q (q (w 0xf861f083bc818f 0x1b4a303c5e31055 0x28b43b8c1ad0356 0x3d60c28b8101ea) (w 0x1dba0ffc1ff0fe5 0x33c0be80f50dfe 0x2c2a067c18502ce 0x69434340f58332)) (q (w 0x3502343cb170282 0x33540c081a50356 0x340237fc1850086 0x2df23b7c76b027a) (w 0x8fc3f147a3985e 0x234c145823b0486 0x3272121c4d301ba 0xa9e3b582a71a9e)))))))))) (q (q (q (q (q (w 0x90c15380dd0f45 0x19c0638031019e 0x1b82033c5bd01ba 0x33e66987270346) (w 0x2f409a818100de 0x90e0c286ff1682 0x1e8a153c0730f35 0x19c12186ff8ede)) (q (w 0x19e01880c701ba 0x2dd2063c1b50301 0x73406f424393ee 0xddc2af867481bf) (w 0x1afc2b983528f63 0x1a8c44b86550d56 0x15ce48c84e486a7 0x141628285070afd))) (q (q (w 0xa623f3cadf0a9d 0x276463544838906 0x24465ef855290f3 0x2a124ecc5f717bd) (w 0x4d406b49f781fe 0x28b656c818281af 0xda2519cac102f9 0x7042734a85844a)) (q (w 0x2b6611f87aa9577 0x273251dc1411475 0x1ed258bc24117ea 0x62c36a49b5936a) (w 0x24ac3a746d5832a 0xc2495cd110e22 0x339440e4b198512 0x215c0cc87fa9683)))) (q (q (q (w 0x2e5e0cc87f29703 0x1d325d7c1ad0de1 0x2e043ab4b97972e 0x3ae19f80ea9703) (w 0x1cb2617c28b0dc1 0x62c3964c3f833a 0x61c3a24c478e9a 0x1bea635c7270e0e)) (q (w 0x3fc5604c718322 0x3044070889e993b 0x2ebe5d788569823 0x1dc438881a70dd5) (w 0x32ee1498b5e8ee3 0x2aaa66acb971081 0x127c2c043cd879a 0x2aae20b84ea893f))) (q (q (w 0x31c216bc0bf05ad 0xa045af4c718316 0x206c1fa884a99cb 0x33a617e893a9037) (w 0x1d3a4cac4171329 0x1dac3fa872f0316 0x24a6494816a8ed7 0x294a67ac559156d)) (q (w 0xfd43ac4a5386ee 0xa2c0184d018e92 0x347e14280309a23 0x34e63f981a50e59) (w 0x1fd269ec5ef1081 0x2aaa3b8c771152e 0x19ec3aa4a9783aa 0x1e2662d87889557))))) (q (q (q (q (w 0x218a62dc6930d12 0x19dc1ac4d3f8bd6 0x1bf40ce871c9a83 0x200a635cc6b18e2) (w 0x1b6239dc73b0316 0x28a638c2a3046e 0x31c418d40a38d4e 0x78c5394c71863a)) (q (w 0x30726a1c13d0276 0x4ec0f34d49850a 0x4ec0f183189a9f 0x28e35380a311ae) (w 0x2c0a6a7c13d1a9d 0x35461aa82710642 0xf4e1e983c912d5 0x4340ae4d538062))) (q (q (w 0x34fe69f88449aab 0x355e20b81bf09d5 0x1fea2a1c54316e9 0x1b5a6acc735034a) (w 0xd6238ec71d0342 0x6643ae4d519aa2 0x6643a04d5b90ba 0x32dc4204d5d8f7e)) (q (w 0x1b96372881c996f 0x357e38a85eb0e1d 0x25bc1448b0509f5 0xa0436c44fb8666) (w 0x9045538b030546 0xc24b7c33312aa 0x1b5438e4d619806 0x794011826e8dab)))) (w 0x122a38ec2a505b2 0x3f387e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1012654900665982928595003252751),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,454634856302932895936409607748017654521874),(12,1349335297463611990350640413746811213680492578),(13,886463599420017561080559157320),(24,174),(30,136355885252787),(31,8117288055794293702795),(32,544755279439118145865691332752),(34,96768768655499),(38,76473450479738993033724076),(45,133053390503966),(51,9150620989088540336225),(54,1040445877024596103),(59,139104932995265),(62,8412728721340657557639),(65,34155991763778151360233489),(71,114910240563337),(75,66498631687124958158471313),(81,8965964399368870273158),(88,562165413741641321675455296180960576946210),(91,534854176828936409132123234440),(93,116560246309013),(99,1013397337870090382),(102,936862535436583047),(103,864776900026572833),(104,7121258451406152687760),(106,65289853400927223210492040),(107,544757696257681158551547043980),(110,16644579511),(111,1139539363686260893),(114,75264635327079107953885337),(116,117570471175457090184601610),(117,1121502422235349149),(120,76473450479738993235148974),(122,58035080944080237218766879),(124,6752296548333794738314),(126,1013406134097330321),(135,544759207414955676838149693580),(137,581901340111485295569820836040),(138,114363102478471),(141,65289410570967669760229521),(144,9335174022963675136160),(149,85765866643483),(151,711654509138894875),(172,66801121396443998319747208),(176,66498041368780108440174737),(177,8117414157133615882380),(180,240188175866838093827227697166),(184,16926990841650492131713038),(187,85222285762590),(240,963870386016215063),(241,94018043199622),(242,98416089710726),(243,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,815247750492995727),(254,12987016787981636984849),(255,16241918016),(256,194621209395299),(258,9335137998013805895825),(259,1324114368224616454),(260,9150427321111833264248),(266,69520872336584250657857686),(267,1035927981128999046),(268,1121528814205984976),(271,58337349238422802915295372),(282,1085496717980852429),(285,1085463728873414795),(286,1139539910891774106),(289,911200341589544643311241584688),(290,139102986346675),(291,6862972516324592582815),(292,1053937981860438154),(294,29319845686869884500394006),(301,544755278406032920444406988938),(307,788223404620783751),(327,9298167937122211668057),(331,1080963428250927248),(332,626472622208501129055070486728),(335,11289920815357093109778),(339,1085481321395208337),(341,8929066404872709161106),(342,1089971177462849682),(346,1139543212648243401),(355,9335169527061367455956),(362,1116998273120755879),(363,102266997989527),(367,8486466157489234174016),(370,626471110755867013863351468170),(376,869290946961080477),(377,1008893188419747873),(379,138554707198038),(386,9039751374564666638488),(387,74960522106096258303393944),(402,309514329630174497402702397472),(405,2515266397298923014271456770277404),(420,1139514620849135674),(421,5866771764703841624203),(425,888878731603387024313852297264),(431,8264843959342521901081),(442,2434136767347830231678982132613144),(448,96768433021074),(452,1139544311153000629),(453,12027736546106405347334),(454,1085481323139809415),(456,1139544861982597307),(461,62476231120297846563851675032787419202),(465,1117024664621293736),(466,869298093920878737),(467,1139544312226742453),(469,1139543211440201929),(474,1121521666105204940),(475,4103505916690493054526937070523963172245274690),(479,128657693171867),(486,74962293182703810289180872),(489,1058467422225785007),(490,102265051635847),(491,1121521666105114777),(496,941364485930737802),(503,76473745596118427319787680),(504,12987052816778052313120),(505,626472924403031017717950521552),(514,1085492868750647503),(515,1026944424327389391),(521,1026944424327389329),(534,12470512453668838203410),(535,29319845722928921377816598),(537,9335151511563211866289),(540,931043344219167655751412285492),(545,9298194954326089850951),(551,15237654669660730417181),(552,1540340479873966102),(556,34156139337730741036646417),(573,129206173704365),(575,125359158403281),(576,1026940026482163865),(577,5132063721132041249219137762943188),(579,8892389116998885998797),(580,87420771713102),(581,1121521666642092236),(583,1139539913106481325),(587,1139547609687875765),(588,8928926776787827171359),(590,3579078225696647274521),(591,8892393599154747941024),(604,138553498763357),(607,138548934877277),(611,8301958174457740894356),(614,1139536064882999453),(618,932333094467453073),(619,12987052816778589241376),(632,16242262243),(633,8929070911221921120426),(634,15705358563),(635,1859799),(636,130307833077937),(637,9335137974922652278937),(638,1013416029701955726),(639,299615645461932312131952443417),(642,16175112400),(649,96723400612527874823880736),(653,128106460790951),(660,133055269003350),(661,24181431311140196295327758),(662,6715335506192166428726),(663,1090003616613032137),(665,1058449279075696779),(666,1008905284121591904),(667,8892380107599735521449),(668,1085481872358973600),(669,1080992019110232232),(670,1117020816129196200),(671,1008923974476701785),(673,111225640025577310462435376),(683,36574286156395326617550880),(686,9150670557278186627245),(691,1139531665762648237),(692,1080994218401956012),(693,9298244509318241558704),(694,9298240006267967209642),(697,9335079445721628934344),(709,4316799350066922192914),(711,711654512695975969),(713,13577348635934461657136),(715,7379494858986439647366),(720,2515308503280075497729613917339700),(721,13724936101522781667380),(725,1139540462862180509),(726,15436562534),(727,1117027414004367540),(737,8486466158036507517062),(740,1020120928945452853645913292880),(741,1020099166546597742856454406176),(742,963870381855465495),(746,3514711),(747,57128644878783260614418486),(748,47153494062834282639663137),(750,111230326070529735120338992),(756,626472622171585122908642083016),(761,720663362091032723),(769,626471413208890032881357258924),(770,8412728726838752960665),(771,138552290164795),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,14315123789751604543522),(775,15089887040847405711394),(776,3449143),(777,34155991687204313848217632),(778,1932097572630560800),(779,3547423),(780,3449113),(781,3547417),(782,100949475365906288218857546),(786,3514655),(787,100949254004974105169363023),(788,14499591230488700059682),(789,14794739135668052885538),(790,3187043),(791,3187015),(792,788217906391629963),(795,1139539913106366621),(796,3186995),(798,282270278373146871828672757766),(799,3055923),(800,3383607),(801,3579078221848289452046),(803,3547447),(804,2064626),(805,80273610948675),(810,3547457),(811,3318087),(812,128655075008566),(813,711649014735487006),(814,1058448728514674830),(815,6715331001493094449206),(816,15052993570294320398402),(817,1089951383434608754),(818,1134987379708313691),(819,215421214094086426220741001247),(820,34155069304946488477171729),(822,10551893412126692425745),(823,3514703),(826,9335151509363786260680),(827,1116992773347090489),(829,13208413754460270772294),(831,9335079445721964486801),(832,240188176272891670371462545434),(833,3416411),(835,58035339139943329654644769),(837,1058448728716075162),(839,94018647244934),(840,837771247731761298),(842,1116972981198831736),(843,1013416031648391321),(844,869290946491195534),(845,11437373169657520209951),(846,1062978719843991756),(847,3481959),(850,702611024255623227),(851,846779546028187787),(852,1053922586415644778),(854,76473450479742294387597524),(855,36573843362462369485094944),(856,76473524289237686672859340),(859,842273197353164854),(860,1058448728715903115),(862,1058439931279917086),(864,1026944424931295389),(865,1090000867430719627),(866,1139544312227045589),(869,122408203798455938494070850),(870,109412615340170),(871,10551785325185745502233),(872,7637740263871517638790),(874,711654512695713825),(876,1026919683100868776),(877,102816485294234),(882,5030631862445970944682165109637176),(886,810742502202146832),(892,16912613392),(895,7084261378266736893985),(896,819754099772031030),(910,56524034381555443589898378),(911,11806208973589243494429),(912,6715330993792620306486),(925,9298023790048297885727),(926,1085473624813813926),(927,1085466478122352670),(944,1139540462862295197),(945,2040035),(947,819735405792378934),(949,1008911880251736097),(951,58035339135439730027274273),(952,1008911879848984609),(953,927840490828922958),(955,963869287847886934),(957,80273610948698),(958,67706967152371988312326240),(961,8633923006042299809964),(962,34156139261156903793066016),(964,1072180897788982561040507330582),(966,86441553801710807428620317),(968,138555109621880),(970,96218610016391),(973,1085463728873414798),(975,1058449279075868826),(977,864793393640513569),(978,1085496714558021774),(979,932356186829086859),(980,53199119357155448965939336),(981,8486322025257252274310),(983,71032878224384719387189382),(984,9335151508814030446797),(1003,8265105217604838694970),(1009,1917114),(1011,129758144512187),(1037,1080977166776877137),(1039,792729753094529159),(1041,15705161806),(1060,1982698),(1065,1089970077414260850),(1079,7121285487298574753916),(1084,7896026205551489114135),(1085,7896048723000072126550),(1087,2064618),(1090,16913399920),(1094,896312544523829383),(1095,12322934001327489499206),(1096,702645114417979425),(1097,113813011112078),(1098,26599578080260235488075790),(1099,3383655),(1100,2941249),(1101,3383583),(1102,2629919),(1103,1445673074652561430),(1104,9150621011627119288416),(1105,1292568831210160160),(1106,86441553801713007995387935),(1107,1292568830941724704),(1108,103366643826715),(1109,3449209),(1110,1013412731167154318),(1111,123709354016928),(1112,1040445877024571527),(1113,8264979067335235330075),(1114,3088671),(1115,1697910392007360544),(1116,299615645461932312132019552281),(1117,36574286124865180886564896),(1118,1058449279075721355),(1119,29319698112917294823981078),(1120,1859767),(1121,936862535235526815),(1122,3427974836415235819003942357270562),(1123,4464580488031405129753),(1124,1026940026280878283),(1125,3023183),(1126,932333094467477639),(1127,932333094467485841),(1128,614092012594657280801826586802),(1129,1008911880251637793),(1130,106393368057717874364260432),(1131,1094477525801844870),(1132,932341339932188702),(1133,11437526296992653131814),(1134,34156139369264188121284678),(1135,36574175493949131160223792),(1136,16107651184),(1137,10551974489564368805902),(1138,1094478076094881962),(1139,6899902026121131114550),(1140,1013416029701980302),(1141,1139543212648366288),(1142,1121528813870096557),(1143,1445673074652528654),(1144,19647258394216945615552526),(1145,10551929453568162258970),(1146,8486322025257252348046),(1147,1013424278857834649),(1148,1085491219751624864),(1149,932341340871843994),(1150,963850593868234838),(1151,869296444452053046),(1152,3514721),(1153,2892097),(1154,3481935),(1155,9150593984536695742522),(1156,1085491218744606873),(1157,9335065917326600863884),(1158,2064570),(1159,707150362641645626),(1160,71032730677460326423969948),(1161,1008886590141939808),(1162,9335079445721628926112),(1163,9335079445721024561305),(1164,1139536065151606984),(1165,8892357587952868163744),(1166,1139531664957218976),(1167,932356186829086879),(1168,36574286084320138514333728),(1169,1400655221998616608),(1170,19647073926779507122053142),(1171,1292563332980850710),(1172,16926990787607296603275286),(1173,1008893188151312417),(1174,3449175),(1175,2810143),(1176,26599578080260235488083990),(1177,3383639),(1178,3088727),(1179,1697905443869343766),(1180,26296202859679909463449626),(1181,869295894897696928),(1182,1139516820342284448),(1183,9150548936445525671993),(1184,9150593984536427307062),(1185,2892119),(1186,9150593972441799458873),(1187,7896075762191498395706),(1188,932333094467510411),(1189,7121280982050149761170),(1190,8301967191003851128991),(1191,932341891634380959),(1192,14315123807345938333762),(1193,1058470171071824010),(1194,16980418748),(1195,1085473624679514269),(1196,788217906391629969),(1197,842261101920067731),(1198,1139516821147631770),(1199,103366643826827),(1200,29319845722916825407553568),(1201,842260551895662682),(1202,1058448728581857446),(1203,842269348257251467),(1204,1058448728514207819),(1205,1062978718233223343),(1206,932341340804694166),(1207,76473524266697145997189292),(1208,3383631),(1209,29319698112943136233275424),(1210,1089957977081405470),(1211,1013430876330262673),(1212,954867036932235413),(1213,1040432130981970062),(1214,19647110820264355939139598),(1215,113809252556943),(1216,121508115734677),(1217,8855450584058294812829),(1218,842269899086766219),(1219,9150670557827942449320),(1220,869297544702107818),(1221,1085489020795486384),(1222,72543814295617704243101838),(1223,3481969),(1224,846779546229530781),(1225,869291496448458905),(1226,1013428676904296593),(1227,1080987070167130256),(1228,1116994424628682904),(1229,8634008580482332352650),(1230,1053956125546889354),(1231,9298010295746184970396),(1232,7651246166),(1233,102816753819802),(1234,2028448957264014187361744988487686),(1235,2028404384168011861222355525255174),(1236,1896143544348737592),(1237,8053997654),(1238,136355750281302),(1239,7651115062),(1240,936862532081139847),(1241,869289846577012881),(1242,9150449851754151936057),(1243,106114214731921),(1244,9335137998015148269772),(1245,13872496542762075086873),(1246,16242229475),(1247,932333094467453063),(1248,129207784136843),(1249,129204025663587),(1250,72846488503903778604712080),(1251,129207784038539),(1252,1139543212648317098),(1253,1008908581582118970),(1254,1058448728581857422),(1255,13023910282176974159889),(1256,9335110968169368879275),(1257,1139544862318485724),(1258,7084261359569871495198),(1259,819708464468508697),(1260,626469296887589799997283221660),(1261,1292595222710714416),(1262,123708816728209),(1263,19647258430258388293386262),(1264,103915594293390),(1265,96218677321870),(1266,1053937981860438159),(1267,80273879416966),(1268,1089967878256574578),(1269,596758433233301074223644999712),(1270,7121289990348245041297),(1271,58336906516558436010918024),(1272,716156463526002778),(1273,1139516820207952017),(1274,1139516820744831129),(1275,968361891486376071),(1276,1080977169931051089),(1277,1013416029702013078),(1278,1085491220020134095),(1279,114912791191690),(1280,1139544860908855483),(1281,34155069322960886986653713),(1282,10551947485558790660121),(1283,716158662683549838),(1284,3449191),(1285,1026942225639629000),(1286,936862535503962271),(1287,8855301946026721869968),(1288,74962293209726508034818248),(1289,1103507267595632840),(1290,1026944424662982860),(1291,1013430876397363357),(1292,1085492869623087313),(1293,106115020071065),(1294,13872496542762007986201),(1295,1693488158186733624),(1296,1058442130840731787),(1297,151046518514938761147261861910),(1298,106115020226720),(1299,1094478076094660755),(1300,16912924726),(1301,134702725243050),(1302,64684246680382504472526987),(1303,123709555318944),(1304,9150598488137598763160),(1305,6604655041749909061766),(1306,1094477526070542490),(1307,123709823721632),(1308,139104060383445),(1309,1013412731167056011),(1310,12987016787981636993041),(1311,1121502422235340957),(1312,932341891634348177),(1313,7674777879852872949902),(1314,1139540462862344379),(1315,1013412731167121555),(1316,1139531664621707437),(1317,1049465169229701254),(1318,16108044400),(1319,932341341543014539),(1320,29319808829440772280672285),(1321,123160135016604),(1322,1013430876196315281),(1323,1094476967924981783),(1324,16926990841650492131688462),(1325,1139544860908806301),(1326,1085497268072095913),(1327,1508759207657799760),(1328,29319698144468883111936022),(1329,869298094524833945),(1330,106115489013809),(1331,1026944424662892697),(1332,7626978365443625745080110658355225),(1333,869295894964723857),(1334,13872496536165005320217),(1335,788217356233130129),(1336,911200341774156197037389709401),(1337,792729753094414482),(1338,9335137998015013961932),(1339,1040428282691272873),(1340,7626978369070845925781767211909152),(1341,849303339624973870246088081440),(1342,93698687838172068329078806),(1343,7121294495598012334134),(1344,1396214294534086678),(1345,16926990841650492131721238),(1346,869291496448516256),(1347,10551929440373620023313),(1348,128106058031264),(1349,5903611203607747166289),(1350,1085473625619144864),(1351,26599578080272879938953242),(1352,1085496718383251629),(1353,869295894494970001),(1354,1139543212648267957),(1355,1013428676904624273),(1356,1139516820946149533),(1357,103366643761299),(1358,1062978719844114637),(1359,123616354638624696635285538),(1360,1053939631262097546),(1361,112736502093620529255030818),(1362,7121285486747543805980),(1363,1139516821147631786),(1364,9335079445721024831641),(1365,886434587192676242981432901662),(1366,10551947455322220896270),(1367,8892357587952868188320),(1368,9335169527061367455961),(1369,1103514961828012178),(1370,846779545021571226),(1371,132506990485680),(1372,9335137998014946812064),(1373,1013430876934512799),(1374,846853145309220565352855535686),(1375,869298093920854161),(1376,98416425255046),(1377,1139516821147566234),(1378,1103515515208163498),(1379,10551929453568162258958),(1380,1139516820946133137),(1381,1058460275534569670),(1382,968361891486474387),(1383,8929066404873044705419),(1384,1094477525197996179),(1385,788210208669253766),(1386,9335151502765642449052),(1387,72543814313632103021019278),(1388,69520134529876093897367686),(1389,129207784546474),(1390,13577312602188029493265),(1391,15772115115),(1392,16913006656),(1393,12617969311018801094687),(1394,716156463526002742),(1395,138553499009120),(1396,26296202859679909463449614),(1397,8929021365024385925136),(1398,11437373169657520111647),(1399,8412584591307564245127),(1400,73147133340642768407642226),(1401,68915892971992665942253714),(1402,8412526042313250930856),(1403,837768498281513018),(1404,788217906391597191),(1405,788217906391621767),(1406,842269349062525062),(1407,6936818041062713081990),(1408,846779545692659851),(1409,846779546095444138),(1410,846779546095444141),(1411,810742502202261534),(1412,9335169527061300076717),(1413,864790096045736000),(1414,58035339234529919429312576),(1415,58034896418080613427060769),(1416,851276548451590279),(1417,842260551761551502),(1418,36574286124867380446691360),(1419,76171182131347188388061326),(1420,16174817457),(1421,1094480267869478976),(1422,8670996648620509708426),(1423,102816753819818),(1424,101716571013289),(1425,87421443252359),(1426,76473487157030168680571050),(1427,121510397894802),(1428,1139539913509036205),(1429,842269349196808334),(1430,846779545021571211),(1431,8264857502583775559738),(1432,1013397337601654926),(1433,792729752826011783),(1434,1116976276981891161),(1435,8892375604000980631728),(1436,36574175471427282584936465),(1437,87421711687819),(1438,1139543212648366256),(1439,69520060742900351029821599),(1440,8265069192108837552161),(1441,788217356300238983),(1442,73146948904731627220058258),(1443,1139547611231781052),(1444,9335151511563211866284),(1445,626471413208682846405227020459),(1446,76473413397078220452782240),(1447,1139513522210095274),(1448,55616491358518594042486920),(1449,8670987641421523443850),(1450,1058470170803527855),(1451,614092012926716688527107997874),(1452,1053969871657287846),(1453,564558995558641345920847175850),(1454,138553297805468),(1455,1121502421899878560),(1456,9003105586046356021395),(1457,623994626140594960057253593254),(1458,9003105606939358675099),(1459,1040445325188653191),(1460,463043982848657011876903919646),(1461,96768768532615),(1462,9335174003719671251113),(1463,9335115476167445512380),(1464,12987016787981905813536),(1465,16912728094),(1466,13577348635934797389872),(1467,134705611301043),(1468,1139516821147680944),(1469,16241639454),(1470,12483543070),(1471,15704768542),(1472,8634085138376321482785),(1473,1139544862318485692),(1474,1139544860908757149),(1475,794833976715789493584905240608),(1476,1013423729169260689),(1477,138550948642846),(1478,9150422813659485626426),(1479,9150404799260976144438),(1480,1117015863091470423),(1481,15235178663),(1482,1117015867252736089),(1483,864777996384026657),(1484,127004197142558),(1485,128104850071694),(1486,1053956125748215946),(1487,1121520015226929305),(1488,6936818041062713122950),(1489,1103511113872875695),(1490,1139539913106628796),(1491,8855364996965891448886),(1492,7121262966551994310710),(1493,8412728725739174199456),(1494,16175112368),(1495,8634085111984552419361),(1496,579425459516324627911827079302),(1497,4746653364357731243776642494054534),(1498,7084252339176946802713),(1499,792729752087707787),(1500,720663362090942603),(1501,102264380407942),(1502,9150675058121249792105),(1503,564555066033151200969620537478),(1504,8412584591307564245134),(1505,1116991675178483832),(1506,8671005660219421368459),(1507,1058449279075877039),(1508,711654513434615946),(1509,1058442681200779430),(1510,7600770212331275804806),(1511,7084387477404552478753),(1512,9335137998014611202235),(1513,76473302694095779991535784),(1514,1062978719843836079),(1515,124806650757288),(1516,8412557571359201657000),(1517,1026919682631073959),(1518,8929151952371149840465),(1519,7490224873471770607772),(1520,9150548930945954291766),(1521,513440046414766103),(1522,13872496542763753201720),(1523,1089995916138832007),(1524,123615100178952994481725446),(1525,8929246549407895470222),(1526,8670811983992216232071),(1527,1013428676367556761),(1528,9335169527061367193780),(1529,8670987630975357599883),(1530,9298240006267967250602),(1531,1085495068646301872),(1532,133051511185438),(1533,8671010152272834715817),(1534,8486430102296889712670),(1535,1026944420635943057),(1536,1013416030842986649),(1537,8375664084311025746090),(1538,1139513522210095258),(1539,1053941280395296874),(1540,846779546028318867),(1541,1026919682631098536),(1542,9150422813660022513722),(1543,720663361889624199),(1544,19647258425742143007178777),(1545,1085463728873529489),(1546,869297544030847121),(1547,100949475365900790123339790),(1548,14362820694),(1549,11409891470),(1550,792729753027199111),(1551,1013416029702013070),(1552,7895593808851984695313),(1553,846779545021571229),(1554,14362239062),(1555,963876435008823382),(1556,8301877102517555536017),(1557,86871888846983),(1558,1013413282802032797),(1559,8892195431974982647824),(1560,69823362077430136337154134),(1561,932341891634380939),(1562,8929070894726830407771),(1563,8892294512816187367510),(1564,1139539912234213546),(1565,1085496716705767594),(1566,1013428677307007121),(1567,702611024255393817),(1568,963817603619627039),(1569,13577312602188029632529),(1570,7896075754493575372886),(1571,711654509071835169),(1572,1396207697397170198),(1573,96768768655375),(1574,10588940058399664103456),(1575,8966081495708430155833),(1576,11437733493362508881970),(1577,64684652639370260715405398),(1578,1085473625216540847),(1579,14362173526),(1580,1049465169229701263),(1581,106689880549023540245159958),(1582,8301994203254759858316),(1583,1026944424863801489),(1584,299615645461932311582263738393),(1585,117581244339748101828427814),(1586,1139544311153205436),(1587,1139543212648169648),(1588,1085491220019667089),(1589,864778000343957537),(1590,1013430876330533009),(1591,9335079445721628868768),(1592,73450656103665879947215002),(1593,7895909072372920229905),(1594,138555109081195),(1595,138555110015096),(1596,113643491624268673533354039),(1597,11806461178467179749408),(1598,1982589),(1599,16913465464),(1600,1135043453593067613),(1601,136355146342520),(1602,102815948292238),(1603,9298276008673284546680),(1604,12550774955),(1605,138555110080632),(1606,932341891634348167),(1607,16913268832),(1608,188030850195478),(1609,11812520078),(1610,3288653839),(1611,11812552870),(1612,11806208971389213605905),(1613,1035927981263011974),(1614,968372336846889098),(1615,129205167063182),(1616,129205167079578),(1617,932341341542989959),(1618,767579348133044891700750114838),(1619,869295894763380881),(1620,26296534923593984359268377),(1621,788225053955334286),(1622,842269349196734606),(1623,68915413320611903885770907),(1624,702640713217318928),(1625,9335061411529963667552),(1626,289712426013869455805281026054),(1627,15705309280),(1628,9150404794861318774800),(1629,1121528811319795872),(1630,711654513434574991),(1631,68915671611059932532818076),(1632,1916995),(1633,4316911943906366947368),(1634,16913416378),(1635,53198971783200660266270860),(1636,1139513520800653469),(1637,1103507265045233832),(1638,6863008500583537827867),(1639,16644522104),(1640,8264983604474263158880),(1641,702640713217089569),(1642,1008911880251195425),(1643,15704965174),(1644,13208332681419566997542),(1645,6973711525362110013470),(1646,279803768724178326555963293728),(1647,9150512902143969075257),(1648,74960116241692341310070841),(1649,810742502202245148),(1650,1121502421832769696),(1651,864776896872423488),(1652,869290946692645017),(1653,1026919682966642856),(1654,1049464069583937707),(1655,133056612188246),(1656,1139535513248047272),(1657,9335137993614752719025),(1658,1139543212648112304),(1659,9335151511563211907253),(1660,16644915320),(1661,15705358438),(1662,138554169868318),(1663,15436062822),(1664,8855364983771751915550),(1665,1982650),(1666,711652310518341665),(1667,12483493912),(1668,16241590296),(1669,12483739702),(1670,98967590600794),(1671,711654513232846881),(1672,16174686353),(1673,76472970675220451356410024),(1674,7895891089862395871265),(1675,106114483200145),(1676,73147133381172415805235314),(1677,13825949774),(1678,1067478468093370536),(1679,16174686377),(1680,12483428368),(1681,74961702814824861019668632),(1682,5030631860934444735308793803636880),(1683,9150548933144977547322),(1684,711652313672663073),(1685,9150454359204419666040),(1686,8929093430319905046642),(1687,7121271974300937879709),(1688,8892357587952867737753),(1689,12953460905),(1690,16242032718),(1691,8670811988390934077609),(1692,864776896872398881),(1693,12885778496),(1694,15033172027),(1695,1917157),(1696,96723215973969593341706272),(1697,6899875013319594303622),(1698,12886425664),(1699,8670811988390866796691),(1700,1085463728806281351),(1701,1917111),(1702,8486367051903113371681),(1703,1022419930287661190),(1704,96720965439677298989531168),(1705,129207449002171),(1706,465521373494125413362618785932),(1707,1013428676904345745),(1708,8633941003393546592289),(1709,9150593953745940783137),(1710,8264961087019841667105),(1711,15704719384),(1712,1022419932166848682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444068,get4 s2444068 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444068 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a6b1c2890f59 0x3ae65d895701d6 0x7860f088790e81 0xc243cc5031431) (w 0x24bc2314cbb84fe 0x1ee45748748925f 0x2ba43e24d659032 0x1c0a6b3c8350eaa)) (q (w 0x85a6b4c6fd15d2 0x2bd26b5c26b004a 0x9aa17fc2ff05f6 0x5ba62cc26918b2) (w 0x9044884d6d80ba 0x35be53780309223 0x11ce23984770cc1 0x60407f80fb0cc5))) (q (q (w 0x1eb223bc1b31772 0x1ec3d64d7195d6 0x35d64c584ea9ae7 0x1aac26d83c50ae9) (w 0x136a1e2c3fb0d12 0x5921f6c3ed0962 0x9e437a4d77899a 0x35ee5c383589af3)) (q (w 0x2a621d80a91349 0x5f210cc2191379 0x198a21dc1390362 0xd2c591817d026a) (w 0x1a403186628697 0x6b41a586f4934b 0x6ac38b81a50e6e 0xd2e0c281990eb6)))) (q (q (q (w 0x3bc0798b3b0cc5 0x1c5c39b86f50696 0x6ac0d281ad0eb6 0x1d43d6434b8332) (w 0x198a6bec1851772 0x214a6bfc0f301de 0xd0c19f815313de 0x27be14387ac82a7)) (q (w 0x26940bf81391a05 0x1c5c0d486f5030a 0x1eb26c0cd7d1afe 0x360405e817f00de) (w 0x35fc38b81a90dea 0x27a26bec1851afa 0x18c0bf804913de 0x68c38b86f51afe))) (q (q (w 0x6146be8737033e 0xda2031c34b0ffe 0x1ffc575809d0222 0xa4442941118dea) (w 0x434069809d194e 0x4443d6410b8216 0x1bd438b804f0086 0x43617c8852809f)) (q (w 0x11fc14682910246 0x42c04f809d02ca 0x2a940a3411190ce 0x144148885305f2) (w 0xbf408641478e6e 0x1440a38361021b 0x8c00f81530222 0x1ffc05e804f0cc6))))) (q (q (q (q (w 0x7e39b86f50e2e 0x144027c10d06d1 0x331a088c73713de 0xd0c19f88530522) (w 0x1cdc088810b02ba 0x214c069821e8217 0x13e02780890522 0x1441a18d55194d)) (q (w 0x1cdc00f810b009e 0x65c0c687170dea 0x614031875b0326 0x214a00fc34b0ffe) (w 0x26cc08680d31526 0x5740198d18809f 0x26cc086804f0232 0x18e4f68852809f))) (q (q (w 0x22608680d302ae 0xcc04a8d2f10a5 0x43402780890232 0x63437a87371366) (w 0x6140be875b032e 0x13e00f834b0ffe 0x4640198a1b10a5 0x34c0314089821a)) (q (w 0x345c0868089029e 0x65c0c686f50e6e 0x7c1a587ff030a 0x35cc3314063809e) (w 0x2260c08043026a 0x68c37a8a6f0f59 0x18c3ad80890e6e 0x13e00f8185009e)))) (q (q (q (w 0x5f409a89a50301 0x67c3ad86f50e6e 0x13c38b81930352 0x1eb200fc185003e) (w 0x2a5c360404f874a 0x55404f406389ce 0x42e0c2804e8113 0xcfc0a9823110a5)) (q (w 0x3312085c1850216 0x25c2248161068e 0x61403184e90826 0x25e00f885b10ce) (w 0x1b041d489ef0149 0x2664085809709be 0x614031848b01ba 0x219c00f885b13ba))) (q (q (w 0x42e4c584e8812f 0x27bc053815b009d 0x285469184e90752 0x27740c280630916) (w 0x13e433801f10b6 0x242c62e83311989 0x13c209808b0892 0x216c4338063012e)) (q (w 0x1922027c185003e 0x1eb2027c04f1592 0x132432440638502 0x7c42d84e90117) (w 0xcfc5e04097830a 0x1124080804116d6 0x13f44748bb901f2 0x11fc0408403080e)))))) (q (q (q (q (q (w 0x339442940a785e2 0x349207cc2f1147e 0x198a053c3a1014e 0x1d403d83d101ae) (w 0x29c23b8a1508fa 0x7c42d818501f2 0x13c37a818f0eb6 0x25c23f856f0e2e)) (q (w 0xc204bc7ad10ce 0xa4c1b482251666 0xcfc09a88530cc6 0x112401f804104b6) (w 0x219c557891b1462 0x25c44080eb12ae 0x63c3ad801f10b6 0x61438b804f0dea))) (q (q (w 0x106149898a807f 0x1044298d631449 0x22044ab803f09be 0x7c42d8185012e) (w 0x7c045885a807f 0x216c0c2803f09ce 0xccc681403f803e 0x130427384470bfa)) (q (w 0x216c0c288670826 0x1cdc0cd86f5003e 0x27a020c03f0e2e 0x2cb409f8057134a) (w 0xea46818333156a 0x13ac2748919098a 0x31f444489f30082 0x7c42d818510ce)))) (q (q (q (w 0x66c37a84990eb6 0xfe38b803f0e6e 0x1063318afb0f59 0x7d469683451989) (w 0xd9c13d87ac809f 0x25e0c2804f809e 0x1eb204fc1410d71 0x19241a080a795e2)) (q (w 0x25c086836506d2 0x35e0c2803f01de 0x13ac5f7808f02b1 0x742cb408f89ce) (w 0x3ae42982c50232 0x7dc11689790231 0x23c249848d01d6 0xd9406b88e902fa))) (q (q (w 0x61404b810d06d2 0x23e01f801f10b6 0x18e0c2806306d1 0xcfc39b81891ae1) (w 0xd9412b806310a6 0x1d6c1a8818506d2 0x13c0864063811e 0xfe01f818500c6)) (q (w 0x124c0d089950de9 0x219c26489190e6e 0xfc3ff801f10b6 0x2c5db404f8c92) (w 0x216c4338c5e80c7 0x43a047c04f003e 0x1cdc0ca875b07a2 0x299c04786f50342))))) (q (q (q (q (w 0x13c0c284e710ce 0xfc3ff801f10b6 0x7c42d818509d2 0x4d4020404f809e) (w 0x1d6c39b804f026e 0x23c37a81950342 0x10601f87ff030a 0x13e2738d570d81)) (q (w 0x1c5c0ce808b0e6d 0x216c01f87ff0082 0xcf4681408b803e 0x111c32485fd011f) (w 0x22c2748413012f 0x1d6c37a8737009e 0x1c5c0c881a7033a 0x216c01f87ff0082))) (q (q (w 0x7e4338185003e 0x209c1cd806d1779 0xfac1fa83fd07f6 0x1a2451e84dd0dea) (w 0x204c310889b1156 0x1eb201fc887003e 0x4e4020c31d0482 0x1b612089e2809f)) (q (w 0xcf4324408b8062 0x13e6818849009e 0x12aa06bc9d10639 0xfc3418425095e) (w 0x4ec0b686630c3e 0x1641eb80d7024a 0x26e41f387171102 0x213442483bd093a)))) (q (q (q (w 0x23241d78465003e 0x1d6c681833d0be2 0x25c1c1839d009e 0xcf44248ba510ce) (w 0x192442d883b1a06 0x29a41f98886807f 0x19341ed8bdd1102 0x188c44d88ab120a)) (q (w 0x209c02e8d6d0c42 0x38c37a846510ce 0x3ae1dc884881af 0x22ac32685131439) (w 0x3e617786211136 0x2a1c22f84a71099 0x221c17780f914f6 0x38c06b80eb0916))) (q (q (w 0x71c37a87ff0e2e 0x192427481cb039a 0x119400f883b007e 0x23241d7804f0eb6) (w 0x2ac201fc09710ce 0x219c50a84850796 0x1641f383bc81af 0xe74464801f02de)) (q (w 0x38e43383cb0706 0x226c455864d14f1 0x3844d740eb8c42 0x7c17780eb01c6) (w 0x114c027875b08ca 0x120438b8097110e 0xfc4338ab10796 0x4c01d80a881c7))))))) (q (q (q (q (q (q (w 0x238c0b581070212 0x1b241e186170c36 0x3842e888bb162a 0x17f43e5859f05da) (w 0x38c3ff834701ba 0xe0c24083930e2e 0x219c4438ab10796 0x7c3c3881310ca)) (q (w 0x13c3ad809708ca 0x4e01f80d710b6 0xed41e5808f0bfd 0x192401f88670026) (w 0x16cc01e85fc8027 0x2d4c12089bd0632 0xe0c1d081150062 0x198c5d2884910ce))) (q (q (w 0xcf442480410276 0x340c04b80130c92 0x192419e85328027 0x4c4248d03027a) (w 0x219c24284828027 0x18fc14f403d88fa 0x299c276403f8b46 0x6e40be404183a2)) (q (w 0x23e1e383e0809f 0x25e23485bf1075 0x2d3a054c46509b1 0x35e433885317b2) (w 0x2d4c4b382dd013d 0x83c32e409f9182 0x328c03c81e481c7 0x79416d8ca281d7)))) (q (q (q (w 0x24d450e4109854a 0x44612087aa821f 0x8fc4f18b2b0019 0x51e2dc87f8822b) (w 0x17a20a9c4e107cd 0xdf420884870a62 0x14dc356415786ee 0x56e617879682b3)) (q (w 0xc20b0c2bf0bf9 0x20401841659186 0xa361e483bc843f 0xa960068009177d) (w 0x316401842db8f4a 0xd0e590803085bb 0x9a21a2cb1f09e5 0x25b4018434b9ad6))) (q (q (w 0xe6e13780308727 0xe862ce88c116ad 0x13a21d4c6771369 0x139a1dac1bf0826) (w 0x31ba1e1c4c90396 0xc21e4c1bf1aae 0x6d427343cb8cba 0x23d401843d78992)) (q (w 0xff64b5803087e7 0xc2201c5650b55 0x17bc3ed441193c2 0x11de65984259082) (w 0x10244a7857b16dd 0x12062ac8b6e88fb 0x1a72241c0051339 0x2c12242c54d078e))))) (q (q (q (q (w 0x644492448784fe 0x644608449981c2 0x13b667f887689bf 0x354227ec2830061) (w 0x12c14645138482 0x11ec247823d0a67 0x14de66f87ee847b 0x159a2bdc2391955)) (q (w 0x4b436745678676 0x2fb41518be68b2f 0x14a6294882c8b57 0x23f460c813f15a2) (w 0xda230fc07500f6 0x9041448b0316b6 0x19de2de8c4e8c7f 0x20ba341c5130061))) (q (q (w 0x2a443bb469d89b6 0x30dc1348a770a32 0x31cc3f845198482 0x1c3235cc32d066a) (w 0x66c3f8882f0d2e 0x292367c1a10346 0x23f23cbc06b005e 0x1d2c5238b231476)) (q (w 0x309c51247a5905e 0x25643ce47ff830a 0xcc439581870e96 0xda417e870d06ce) (w 0x30543ff87770522 0x272413c1851832 0x4fc02b88fd00d2 0x1d2c51888270282)))) (q (q (q (w 0x1c340cf8187105e 0xcc417e82310e56 0xa445af836706d2 0x306460a87ff0eee) (w 0x1e94386409d830a 0x30640ce81a50316 0x1e72118c09d0fe2 0x8c43958c191852)) (q (w 0x1ffe2f0883e8f4b 0x1fc43d28c410e95 0xcd408a47a5813a 0x281c07988fd1742) (w 0xc409c806f02f2 0x6ac0cc870d0e96 0x8c439587a5105e 0x20cc04e8c190fe2))) (q (q (w 0x3114018409d830a 0x1fc40d1872b02f3 0x20bc68a86e7035a 0x4e460c4231813a) (w 0x1e960c280f302fa 0x1d2c0ca81790fe1 0x5e604e86e70f4a 0x6243a58afb0f39)) (q (w 0x1b9c0c281790e56 0x303c4564179813a 0x63c3a58c190272 0x66c39581850462) (w 0x27437381790e1a 0x1e962db80dc82f3 0x1d2c413c1390639 0x33ac0cd818f0e56)))))) (q (q (q (q (q (w 0x20cc18082fb0e1a 0x8ac60c809d0dce 0xbee0c2836706ca 0x6144ad8b0111f9) (w 0xc7243bcc1902f2 0x1d2c0c4872b10f6 0x20cc1838ceb10ee 0x30640bc809d0dce)) (q (w 0xd9c1b2822b0f4a 0x40217dc2fb030a 0x21ec3a5817d01a2 0x1b3c386872b031e) (w 0x6141b282fb05f2 0x30640bc809d0dce 0x251c60040d18f4a 0x1cac3bb819b0e1a))) (q (q (w 0x34419886b9065e 0x2743738c190612 0x1b0469840d18462 0x65461041799212) (w 0x27437380d10fe2 0x34625984d8813b 0x36c0118a8b0499 0x936453816c8463)) (q (w 0x36217ccc57106d 0x279451640d9889a 0x9ec58142fb8492 0x1dda226c237065e) (w 0x23ba35cc32d065e 0x8dc6568d5100b2 0x31606284308d9f 0x96612e8259178d)))) (q (q (q (w 0x245a12ec7ff1059 0x100426d44318376 0x21de24989948fff 0x182243dcc5f1232) (w 0x1b2432a8355055e 0x9dc139858b0b9e 0x263c2a1851084e7 0xd643268651112e)) (q (w 0x16c441e852704e6 0x2743ba8831015e 0x287c5a442779076 0x9dc41b45438a4e) (w 0x270c5ba4277906a 0x225c4c782730a22 0x26ac32686510a4e 0x2bc13b82411aa2))) (q (q (w 0xc2441a82cd05a2 0x2be4188775013a 0x35444d582370a85 0x144c1aa83210ade) (w 0x144c41b85df107e 0x2bc320864d0d7e 0x1372057c835013a 0x19dc057427387ea)) (q (w 0x1e743dd883b0b72 0x2be61287f11832 0x1d2a13bc2131945 0x1640b9882d155a) (w 0x9ac1b4872b0c2e 0x14444a383310d46 0x300c293868b0632 0x15b44d5859909de))))) (q (q (q (q (w 0x161c2dc896f106a 0x9042b78309013a 0x2bc3ce82f9089a 0x2fec4de45439832) (w 0x90419986b90ada 0x150c17b458b889a 0x5cc618826e8b9f 0x147c32e45df8282)) (q (w 0x177c65e8bdf0aa6 0x314c3cf814d1536 0x230a2efc2410632 0x9bc529802d0842) (w 0x2f7c14681c102e6 0x26f44e0855311fa 0x9140a683d30bbe 0x13cc62982870b9e))) (q (q (w 0x1e7c18c8a9b1606 0xbe412085430b16 0x30643ce856f015e 0xbdc2aa8390815f) (w 0x20644c783f90aea 0x23f40b68ca30c46 0x49402182a30e96 0x2a6c3738a2b03e6)) (q (w 0xa1c3bb879f0632 0x1641388281128e 0x90432e844d04d2 0x30643ce8309013a) (w 0x150e17c80af0406 0x1d2a2c5c5b10a51 0x1a2c092816d0c3e 0x90432e8059013a)))) (q (q (q (w 0x173c2cc85288b9f 0x193444d80af0406 0x20dc2c5893f0a26 0x1e742a187f118ae) (w 0x1d2a2e7cc19013a 0x16e429445df80f6 0x153c2aa8b75106a 0x144c328898f0b9e)) (q (w 0x9c42c5883d127e 0x315c41b824104d2 0x2bc10185430fe2 0x2be04e8c190f3a) (w 0x14a619b8a2b0bf5 0x33bc2a1c2411391 0x162e05788391832 0xbda0bcc1c702f1))) (q (q (w 0x1564294458b8b16 0x26f428c824105ee 0x20e460c858b09e2 0x26a432742f7815e) (w 0x162e17b879c8a33 0x185c47e88e30bbd 0x13742cf869316c2 0x2744178b951176)) (q (w 0x173e02c870d107a 0x173c59b84e118c9 0x9b4022858507d6 0xb841b380771066) (w 0xd8c112823305fa 0x1ddc3ce83330526 0x20e460c858b0f76 0x121c3ce4045815e)))))))) (q (q (q (q (q (q (q (w 0x2bc41c8c190666 0xe845b08b26890f 0x280402485590492 0x16a45538c050722) (w 0xccc24380450546 0x162c057883900ee 0x156417c40459832 0x90417c42498bf6)) (q (w 0x9242d48c371606 0x2bc41c8c190b16 0x20e44e982f88493 0x19d434e42f9815e) (w 0x17dc2c18ab707d6 0x194c48082f9095a 0x2742d8893f06aa 0x1143f8858b1066))) (q (q (w 0x306419b8c370642 0xd5217cc0af1072 0x20f449f85810a32 0xbe42cf85a50bea) (w 0x9241908337186e 0x2bc41c809d1832 0x1e7402287f10b16 0x2be22080c4808b)) (q (w 0x212022c04504b9 0x9ac0318a73027e 0x3162f287ca80c7 0x136a124c67b0ff1) (w 0x16e4324425d87d6 0x25f44ba845e85f3 0x299c49983a903c2 0xd5c1d6864d08ca)))) (q (q (q (w 0x230c4b28271045a 0x147c27b80450a06 0x2f5c1f380590a2e 0xcf426783211612) (w 0x2b2c1bc8763058e 0x14a4279833303fe 0x23041f1854b0a8a 0x13c428e82f91a06)) (q (w 0x34221d6c0310b72 0x7c48b85e7187e 0x133c0ff83ad030a 0x14a42798333067a) (w 0x140c17c8d03058e 0x152c56587631182 0x13c428e83e30a8a 0x29a217cc3790b72))) (q (q (w 0x168a1d6c64d0d7e 0x10dc2c48abd0bc2 0x110635d867308ba 0x197434580291581) (w 0xd941158cea890f 0x13e45b544f186ce 0xf9c1f4854905ca 0x24cc23083870f72)) (q (w 0x280425684d90d12 0x16e42c887c50bf6 0x1f0c15184f1030a 0x11ac0158ac301b6) (w 0x2b040118c1f0f7e 0xccc18d8c9d008a 0x10ca172cae50e06 0xbee0fd82fb18aa))))) (q (q (q (q (w 0xbec2438559052d 0xab45598b790bf6 0x2b0c1728c9d168a 0x1adc199831b017e) (w 0x6e40de81751586 0x2b3c3b340bf9452 0x3ee2dd80ff01f6 0x8fc56785b911e9)) (q (w 0x2042dc8bb281ff 0x1f1c07d80c502eb 0x25b404080ff090e 0x121c66b40c591ce) (w 0x342c040896d01f7 0x2e6c1d142ad800a 0xb962d985230afa 0x144cd82411a15))) (q (q (w 0xbee01580291946 0x156444984211419 0x1f3c2ff855f0a92 0x1ed438189d7064a) (w 0x6c40a581af0f7e 0x5140da814d0366 0xab400380050f7a 0x328c17d8181030a)) (q (w 0x19743d9826d04e2 0x28045fa414b8102 0x265c5158b93099e 0x29fc1448aef0632) (w 0x6f40a28241139a 0x143e181b30382 0x2b520d7c20b000e 0x1f2c23e8591132e)))) (q (q (q (w 0xc842f387cf0632 0x1a4c32a83570bc2 0x1f0c3df84b509b6 0x1ed43de83eb030a) (w 0x9041f483b9035e 0x9c415681390e46 0xb446189cd0136 0x20417d81810296)) (q (w 0x2c5c2cc8318864b 0x7ec24789e109e6 0xc94270840b0536 0x82c12089cd0136) (w 0x230c1f483b9035e 0xbec0c0814b005a 0x335c6858081055a 0x1eac290826e8297))) (q (q (w 0x31468541af8102 0x167c08740c58296 0x2f841d488d108c2 0x43e02287030f9a) (w 0x239c0c184870cb1 0x52e00587bd1a16 0x342c47380ff12cd 0x3ea07fc14b0ece)) (q (w 0x3fc0c18d0b000a 0x51432e8cd681f7 0xa407d8007000a 0xf5407f414b81fe) (w 0x273432c40fb81f6 0x145444c835a855b 0x11418c83870642 0x1d8c27b8b930752)))))) (q (q (q (q (q (w 0x97c32c8b5309de 0x84c3e282ad04e2 0x61400287b90406 0x196212fc7bd0f6a) (w 0x3ec3de825f0cba 0x52c0c088e91662 0x342a07dc0c501fe 0x1ec03a8767027e)) (q (w 0x17bc3de40ff81f6 0x1f2c1208ad08297 0x97e2f585e70f8e 0x52c3d982ad8f7a) (w 0x1d403d876701fe 0x1ec56040fb81f6 0x22b4345863102fa 0x57a07fc1b50272))) (q (q (w 0x52e12d84e907a2 0x30b407f833d10fd 0x1ef207dc0fb1a16 0x197c0be40ff8bce) (w 0x96e52f862682bf 0x36c05f80c1021d 0x1c840bf8b130306 0x1f1c3de85d704b6)) (q (w 0x2b441548a270482 0x16c44a087bf027e 0x1f141c380fb0b76 0x3143dc87cb0b72) (w 0x15a05fc0ff135e 0x14f4050843b06ee 0x1d9c10580210052 0xa2c11f826d0b0a)))) (q (q (q (w 0x1b743e48cad1826 0xfac39083f707ea 0x3ec3df80c50f72 0x3fc3e585b10b72) (w 0x13bc5a94057817e 0xecc25a87c70032 0x61409c89730e46 0x1edc3e081810306)) (q (w 0x25043e687bf0eca 0xe1c07d85bb0b62 0x1ee43e585b90f8a 0x15c07f89af018a) (w 0x2fc3b3807b0f7a 0x61461187228033 0x10bc53084b50bae 0x36c4b380188143))) (q (q (w 0x25043df87bd0142 0xe1c07d85bb0b62 0x1ee43e585b90f8a 0x15c07f89af018a) (w 0x109c00a40199a16 0x24cc058845d06e6 0x1a242f785ed12e2 0x35da00ac38709ba)) (q (w 0x25aa02bc035012a 0xe7450540958ab2 0xd52050c3e507ce 0x10c38e40bf913e) (w 0x1fca062c2d904de 0xbac3e840fb988e 0x62c39c40ff8fd2 0x7c563410f9002))))) (q (q (q (q (w 0x1f9212dc7cb0eb6 0x261a099c84b0266 0xc216cc1f50aca 0xa1453b42fb8696) (w 0x28945a68296864b 0xe442a38aa6852f 0x16e42c6859909ea 0x21cc5de801a86b7)) (q (w 0x18b42348201012e 0x204c23889510c5e 0xfd41fd839510ca 0x10d4216401b910e) (w 0x214a04bc46108c6 0xd9c1b2822b0586 0xcf435387ac8403 0x70c08d422b9a06))) (q (q (w 0xdce4c1841a8237 0xe46633822f11d5 0x6cc54c89a309e1 0x6ce09c833d063a) (w 0xe5642985e71a19 0x1304356852f1391 0x25f21d1c8671232 0x1eb21d9c2e901c2)) (q (w 0x263c2ba8bdd1186 0x1bd413c83590ca2 0x1554502875b076a 0x4c16380f90e6e) (w 0xde400f884d10ce 0x220401e883b073a 0xbbc3248849056a 0x124444384931a12)))) (q (q (q (w 0x324065803e81f3 0x39c16781070562 0x1d6c461809f0f96 0x22ac30c8a050ba2) (w 0x1934327889b0c82 0x132439b87ad0a26 0x342441d82ef01f2 0x124c1ce803d110e)) (q (w 0x212463e84650922 0x19244268d030612 0x10f401f403d803e 0x41c22f82b1015a) (w 0x149c4d080e7059e 0x174429286ad1102 0x21243248c7d0ba6 0x27e4338d030612))) (q (q (w 0xfac5e385f709c9 0x2ef45ba857104e2 0x150c2a788810aaa 0xbdc4d085bf09ee) (w 0x7c2e3809f08de 0x19244248d030482 0x20412d409f8f96 0x19745f98059077a)) (q (w 0x39c2a982d10406 0x27c44389ab0ec6 0x24cc4558619131e 0x193c328889b0c82) (w 0x1f2c17485130c9a 0x9041bc8377003e 0x237a04fc8491a06 0x155469b8bbd04e2))))))) (q (q (q (q (q (q (w 0x11bc17780d71102 0x221c58485430a9e 0x17042db88c1135e 0x340c120809f0592) (w 0x139204fc6491092 0x154c2a781c713b2 0x2b648b8431080e 0x1eb42a788c1159d)) (q (w 0x340c2a883bd0096 0x6ec05b40c99092 0x19b40fb80370eb6 0x1e7c5e381250536) (w 0x299c1bc88491a06 0xc437a837710ce 0x195430b835905c2 0x15842fb85750d6a))) (q (q (w 0x21240ff80c90aaa 0x34d42648377003e 0x192443b888117ba 0x2e7c06e84f28193) (w 0x192468183330d2e 0x2b417c89bc8197 0x340c20387ad0482 0x219c53383791092)) (q (w 0x15d2056c64906ee 0x2f7450180dd92d2 0x4b44248d0304f2 0x21345568623131e) (w 0x3e637a8d3500ba 0x150c4de851711d5 0x13240e384e884b7 0x2b45338572856b)))) (q (q (q (w 0xad439b80f91872 0x219c43d80cb03fe 0x96c4408241003e 0x2b668186491092) (w 0xbbc3e585b7110d 0x147c0218a208197 0x7044888143137a 0xa1c5798297039a)) (q (w 0x2a9c5e38a9b0512 0x90443383331586 0x26f428e87a684b7 0x24440a18bdf01f2) (w 0x2a6c3cf801f16f6 0x1cdc68188490482 0x2e4c594829a81f3 0x9040b9865d13c6))) (q (q (w 0x82c651841e852f 0x342404f84e50abe 0x4c3b08c350536 0x3e42648637038e) (w 0x7fc4268881052e 0xc643cf864904b6 0x21241208a9b178e 0x17fa009cd030f5a)) (q (w 0x26f214bc5590746 0x244488865d0a3e 0xa5c00981bf0396 0x340c3d68241178e) (w 0x1f2a009c6491092 0x2dec69b812d09be 0x21ec0df82831a12 0x96c0ff884d10ce))))) (q (q (q (q (w 0x1cdc19088490f5a 0xcdc19d8853067a 0xa5e68186490026 0x2b6c2a989c707c1) (w 0x9044e68a77137a 0x1974227864c858f 0xb1c138822306ae 0x21345bd81d7015a)) (q (w 0x1eb412d81ff003e 0xcf439b83211092 0x4c19b833b10a6 0x2b614b8d030c92) (w 0x13dc14e8ca91075 0x2c744a9868b04be 0x1ec040817303de 0x6ec4f18d0900ea))) (q (q (w 0xcdc19d8853015a 0x213443380130642 0x96c0ff8241003e 0x340c32488490f5a) (w 0x4fc519868a8027 0x2b603a807b03de 0x2f8a065c2e90195 0x2b45bd816f01c2)) (q (w 0x7c4248d0300b2 0x2b444e8512815b 0x2124036801f0196 0x125414c40ad9a06) (w 0xc62065c867091a 0xe54070c337048a 0x139c0658d09015a 0x7fc120848f146e)))) (q (q (q (w 0x192442487ad04b6 0xf2056c0131a06 0x1eb412d81ff08fe 0x2b448c8d031092) (w 0x32201ec8670c92 0x245438b84171af2 0x220401e809f09d6 0x4c05689190746)) (q (w 0x1eb4120825b03fe 0x192443388491a06 0x17d42ed801a8027 0x153c44084d90152) (w 0x26f459e8a090d12 0x29dc11486211136 0x12d43218aad1642 0xcf419d8737197e))) (q (q (w 0x15043248bc704d2 0x4c42d884d10ce 0x59c68188490482 0x1fc4de8952807b) (w 0x2a6c27986630b82 0x190c39b833d0456 0xa0c44086f50802 0x1924429806d050a)) (q (w 0x904009885b109a 0x292204fcd031092 0x192401e809f0676 0x4c42d81991a06) (w 0x27e175824c807b 0x221c3e5812504e2 0x125c06b831d178e 0xf40fb81fb066e)))))) (q (q (q (q (q (w 0x340c42482410c92 0xf6009885b0332 0xa74175892311b5 0x35c18c88870f96) (w 0x19240fd8337092e 0x1b4009885b0332 0x80c120826b04e2 0x212401e80590cba)) (q (w 0x2fac59240a99a06 0x1b405482a51652 0x219c324803d00b2 0xf668188490482) (w 0x220413884b519b9 0xcf41928a770e6e 0x6b454d89bd0642 0x1bd40f78d3516a6))) (q (q (w 0x1bc03a807b0102 0x216c426864900da 0x340c42482410026 0x340c24783948153) (w 0x2a407088490c92 0x340c120803d0eb6 0x209a01ec8490c92 0x15d444040ad867a)) (q (w 0x212432485550ab2 0xf601e80308193 0x5b40b5800308e5 0x7245bd8d090dea) (w 0x12d439b81b3038a 0x136c26e84a30962 0x1e1c06486b31202 0x213443388651026)))) (q (q (q (w 0x614522801310b6 0x123c1998a010402 0x1924424803d03fe 0x165c4d740039a06) (w 0x1cdc5bd8d09093a 0x1bd40e481bd039e 0x216c42680030802 0x6145e888810026)) (q (w 0x123c1998a010402 0x1924424803d03fe 0x16d400d40039a06 0x12d424e84d91076) (w 0x73c39b8b7b1a12 0x100437a81c9037a 0x28244c786890aea 0xc31086231136))) (q (q (w 0x4c42d884d0a82 0x2f444408a450aaa 0xccc5008201030a 0x212401e81ff091e) (w 0x1bd2001cd030c92 0x12d420087370392 0x221c23c8b151176 0xb0c684885316da)) (q (w 0x9c41b182e1021a 0x167c10081850006 0x2f44500848f1102 0x340c01e81ff0666) (w 0x216c42688490c92 0x29dc4de40038026 0xcec2fb88530a9e 0xc41208bc7066e))))) (q (q (q (q (w 0x19246818271007b 0x322065c0031092 0x216c26d868d131e 0x32c00184ad0026) (w 0x240400d84d88193 0x6e3268653112e 0x2124324803d1a05 0x10046b8403d8006)) (q (w 0x14a42ac80c91102 0x4c42d884909e6 0x7fc3248333007a 0x262405340e19a06) (w 0xccc01e8a9b01c2 0x2b7c3248d0303fe 0x1852053c8491a06 0x46200dc6530036))) (q (q (w 0x8b414180f9029a 0x35c06289810152 0xbbc3e587170542 0x6c1ac82e105d6) (w 0x12b4009885b0a82 0x29c01e80cb0006 0x1e7c3248b09110e 0x212401882410632)) (q (w 0x14a45f840a99a06 0x192405488810ab2 0x340c42480310482 0x6c14288808153) (w 0xc8419b835710a6 0x19246818b090152 0x4c42d88490a82 0xf40658003095a)))) (q (q (q (w 0x290a00dc031014e 0xa0c054c65d01ae 0x34d437a8073195a 0xf43248b710ffe) (w 0x340c42480310482 0x194c48084db07d6 0x216c05380cb06ae 0x35e00184ad0026)) (q (w 0x22042a185590431 0x240426d83eb01ae 0x192468183570ca6 0x12b4009885b1092) (w 0xc405380cb0006 0x14a41ca401b8036 0x19242ac828504fe 0x29e68188490482))) (q (q (w 0x26f414682770cc5 0x9042a7896b0d86 0xa0c4bf80a88197 0x10041fa86f51a6a) (w 0x32c2b080c907d6 0x1e7c54d80a71102 0xc4120801b0642 0x216c42486491a06)) (q (w 0x7c01e80030026 0x1d34056872c8007 0x2562009c1950342 0x210200dcb2312c6) (w 0x1ba400d8b9710f6 0x211432483510026 0x212412080030bce 0xd12009c1851a06))))))))) (q (q (q (q (q (q (q (q (w 0x7fc199836505ea 0x90432481850026 0x1ffa009cd031092 0x12b42aa8841139e) (w 0x1ba412285290d2e 0x212c138828715e6 0x2a9c27d8bc71536 0x6e12088450666)) (q (w 0xcac2258149099d 0x155412782210bf6 0x1a344c785750aee 0xc2425683d30ffe) (w 0x7e159840109a6 0x1b402181091639 0x123c2fe829b1566 0x35ec1ab801f007b))) (q (q (w 0x211463e8401170e 0x6c0ff87791086 0xc643cf86490026 0x212c13882411536) (w 0x340c4248bc7014e 0x7e04380030bce 0xc643cf803d178d 0x16ba01ec2411536)) (q (w 0xc645158ab30b6e 0x47a054c2411536 0x2c8411684f3018a 0x17ec2b0829b03ee) (w 0x130453380bb0152 0x210401e84c9098a 0x6c4228087003e 0xc643cf86490026)))) (q (q (q (w 0x21245e380a70482 0x7e68180030bce 0x246453380350245 0x8c45bd403d83a2) (w 0x70c48781550232 0x19245298035015a 0x12b40928d030612 0x21e00185e71082)) (q (w 0x1974054cb931221 0x13340918091036e 0xf40438383088a 0x4c3cf8b1f0576) (w 0xe5412283d3108a 0x7c374828304fa 0x192400185e7178e 0x340c42482410632))) (q (q (w 0x85c2df81028123 0xbc32e811d12c6 0x1114048808d0132 0xf4c01e80870706) (w 0x2f641228b1f0576 0x1ba4141827d072a 0x1e7c18c8a9b003e 0x4c1208845178e)) (q (w 0x192442480030bce 0x26f45a9401f9a06 0x1cc0328a77007b 0x21e03682410506) (w 0x17344c785b50bb9 0x2dec1ab88f10ca2 0x212c2aa894f04f2 0x2cf42a789c716a6))))) (q (q (q (q (w 0x29dc11489bd108e 0x7fc12082691a6e 0x16419080130036 0xe5404386e900da) (w 0x192400f83370676 0xc2f38d031092 0x17d407285dc811b 0x211c56d854f0aaa)) (q (w 0x2461208845137a 0x23c42e085bf0b99 0x1b402c808116f6 0xd5c328898f0122) (w 0x4c00d81ff0642 0x23413880a7045e 0xcdc19d83951642 0xc2f3801f0482))) (q (q (w 0x24668186491092 0x2661fc80dd07b5 0x25c44c780911a6a 0xd5c425864d0ca2) (w 0x1ba40468271014e 0xe540368059010e 0x7c19083370676 0x179c009801b03fe)) (q (w 0x340c32488490006 0xcdc19d83948027 0x212a00dc6491a06 0x21c59e86e904f2) (w 0xccc00d822903fe 0x19241388bc704d2 0x212412080030bce 0x2041de401f9a06)))) (q (q (q (w 0x2b6c2a989c70e9a 0x80c3de89bd0932 0x179c1348d3714ee 0x4c68482410006) (w 0x340c424806d003e 0x19344b88098811b 0x1ef2048c651131e 0x5b41d981251a8e)) (q (w 0x1e403f8b7b0ef6 0x16400f8d350912 0x21c37481a700da 0xc2f38d031092) (w 0x24444d80131a12 0x1b402c801f0c9a 0x340c42480870dd2 0x179c04682851096))) (q (q (w 0x16dc279408d8006 0xd6419082ef109e 0x1ba40d3808d06ae 0xc2f381f7010e) (w 0x342468188490482 0x2f62043c01f0026 0x34a41d987bd047a 0x1ec5f6807f16f6)) (q (w 0x16413180430ef6 0x4c68488450c92 0xc2f38bc7003e 0x6c54d83190f3e) (w 0x340c4248241010e 0x8444de8b28811b 0x6741ac409197b2 0x1904056864d0e5a)))))) (q (q (q (q (q (w 0xba424c82cd0e9a 0x197410180910f7a 0x6c18c829d011a 0x179c4228649010e) (w 0x340c42482410006 0x6e00f80131a12 0x116422285db1669 0x210456a8a530a76)) (q (w 0xccc4b181c10426 0x2a40a681851096 0x2c7c14386e90502 0x2b0c122814d1456) (w 0x14a42aa8289169a 0x2a9c4228a9b15e6 0x21e1208333178e 0x9bc02181f30285))) (q (q (w 0x2d34122814d010e 0x2f1c54d828915e6 0x7fc1998ac3154e 0x904009801f0036) (w 0x211442486491a06 0x23a001c0030bce 0xcf44c84013808e 0x7e0a680888037)) (q (w 0x2b1a001c0030061 0x1b62043c0ed125e 0xfbc48a408984fe 0x23e2628566811b) (w 0x2461f384e31319 0x302a04cc3f907b9 0xda2053c2251346 0x2ee0ea80a9850e)))) (q (q (q (w 0x29dc291854716b1 0x31652e820d0a62 0x5d2064c0e708c1 0x602065c00b000e) (w 0x35e04088fb017a 0x33620380cd0225 0x376024897b0b85 0x2b0c122814d17bd)) (q (w 0xf9a070c333154e 0x2462072c3e9078e 0x141448a84e90756 0x1cc1f340f98816) (w 0x42630387d48207 0x1362086c1fb1649 0xa2c2c2411388d2 0x9e44ed866c823b))) (q (q (w 0x55603580308247 0x2fa0bac07f0061 0x6ce3a687f301f6 0xd820dbc5071a39) (w 0x1b820e1c29105fa 0x1b5439387450312 0x34e42f58d588393 0x2e5c2f58b8083a3)) (q (w 0x1f8c26981d10036 0x58c3ca86a883a3 0x14c4af8bd30f06 0x1bc42098041011e) (w 0x6542d485a70e2a 0x17fc3ab85fd0322 0x212419e801b0992 0x10643187e3030a))))) (q (q (q (q (w 0x68438a887b0de1 0x1fec0208735033a 0x1060e88cb710c6 0x6846af887b0dd1) (w 0x1fcc422872d033a 0x1e0c141879680a7 0x34746af86e90826 0x16a42d3890f04aa)) (q (w 0xc6c18c8191032a 0x13242ff874d0bfa 0x1fcc029833d0036 0x32dc02085eb108a) (w 0xc240c2884903a2 0xa245a640418fc6 0xc6c0248aa109e2 0xccc553836712aa))) (q (q (w 0x21fc3f181850082 0x14e0e781c28083 0x285a047c37d0d61 0xdfc3d841638992) (w 0x73e12c8bd48387 0x2dba0e8c5051421 0xddc1e641ef92aa 0x5660fc815883e7)) (q (w 0x3720abc37f02ad 0x64c24e40dd8086 0x4560a0811483f7 0x48a0ffc37906e5) (w 0x171c033412387f2 0x1f61bd807c80cf 0x3720f9c37f03e5 0x1d408a40dd800a)))) (q (q (q (w 0x7fe1be81fe822b 0x5b2091c1950245 0x330c2e842019146 0x5c65a420d88be) (w 0xec576869b0ba2 0x86603f8c1c8423 0x51a110c0f31685 0xa142e987fd0a4e)) (q (w 0x1afc1aa8b0d1002 0x117c33e89330caa 0x8a669d87fa828f 0x108c1d0859f1242) (w 0x33e4237826d028e 0x10408080291abe 0xea41908c0508a6 0x352c424831f0b62))) (q (q (w 0x36c43f831b0666 0x2c6c49b41018306 0x33e423785d11242 0x167c06588231abe) (w 0x36c08080c10742 0xc8422980410306 0x352c42485b10752 0x30643f831b0666)) (q (w 0x108c22f80e70559 0x114c6a588490742 0x24cc0f18cf908de 0xd54490864d0b3e) (w 0x357c67c846f0452 0xc7c11f83210082 0xc6c1998d4b0752 0x16c4060807b10fe))))))) (q (q (q (q (q (q (w 0x2ac01f40c19092 0x41c16782b1087a 0x11bc07382ed1376 0x1afc33e86470c36) (w 0x16e4438403f9266 0x16e442340ab9092 0x208c1c380ab0bd6 0xfc23083851336)) (q (w 0x161c2d88cf908de 0xc2443f85f10082 0x335c07388490282 0x17ac35440ab9a96) (w 0x3040558d5e8197 0x16144fc40ab8062 0x31e446a852507d6 0x193c32988ab1202))) (q (q (w 0x98465b82eb06aa 0x25b419081bb0452 0xc6c0be804f0306 0x352c66b84530082) (w 0x29bc42485b119f2 0x32c4b1404f8156 0x2bc2fe40c1827e 0x2c542cf80af8742)) (q (w 0x21242f58735096a 0x335c175887f0082 0x2122080ccf91a96 0x2312057c87f015e) (w 0xc9c25d84bd07fe 0x2c5445d8c0b0652 0x2bc2cf85a91242 0x2024421872d0dd2)))) (q (q (q (w 0xbac08088450ef2 0x6e465b822908d2 0x30403d8afb1662 0x104537804f062a) (w 0x335c055801b08a6 0x8fc2d88cf91a96 0x6e424887f046e 0x3bc4f880f30195)) (q (w 0x6e055823f0036 0x278c60385eb1a19 0x30419d833700f6 0x21fc18f83190282) (w 0x117a00dc0310036 0x33a4018404f94f6 0x6e00d87e28157 0x1e0c2d4828919ed))) (q (q (w 0x25541b3825109e2 0x21243f18333154e 0xd6c5b240af90fe 0x406199831b1402) (w 0x2ff2083c4691629 0x1b24230861711e6 0x357c2378a1d007e 0x21242c38cd719f2)) (q (w 0x126a0a3c45303c2 0x101c2b484e506ee 0x290405181d9166e 0x89411981470432) (w 0xa045bc82e110de 0x291412a81b70f06 0x6c2f880411a96 0x25545538309015e))))) (q (q (q (q (w 0x167c199831b024a 0x16e42d385a50b52 0x212443f84530202 0x11bc01f8450828f) (w 0x335c67c8d5f07c6 0x161c52081d909c2 0x114c0f085f11092 0x53461580848307)) (q (w 0x33e458a8cb683b3 0x60c0ec81d51722 0xb84437822504da 0x1e0c605828116f2) (w 0x6c2f880411a96 0x2a9c02489550612 0x4042d285a90b3e 0x2bc0a684ad1092))) (q (q (w 0xccc18d8147077e 0x21fc5538c8910fe 0xcdc5eb40af8fc6 0x16c442441478676) (w 0x99c5e1418399f2 0x8ae4ea874083b3 0x81a117c9030225 0x118c31a8207870e)) (q (w 0x24cc30581e915da 0x774059863d0c82 0xc841aa89df0c9a 0xec03081250636) (w 0x3b41848ac711e6 0x776286838a8167 0x7760ee80b508c5 0x18f20f4c8b511e5)))) (q (q (q (w 0x1a6c193803b002e 0xd5456388f315da 0xee32a86170c8e 0x10e414f800103b9) (w 0x183432b86bb0c72 0xabc19481ed0c1e 0x1a6c1aa8359043a 0x226c308864d15da)) (q (w 0x77617580ed0c42 0xca4118c21d0419 0x7741aa835908da 0x226c33e86c90c9a) (w 0x1e3401d89391252 0x8f607682eb025a 0xabc125821d0655 0x226c326835506b2))) (q (q (w 0x3b449c892911e6 0x1cd4122c33d1152 0x21242c3823d0497 0xc2443f85f10082) (w 0x352c66b82eb0fc6 0x2dfc0c180af0452 0x203c43087810036 0x104125423d8bd6)) (q (w 0x1f8c184887f0be2 0x60c057822905d6 0x352c66b801b16fe 0x92e2f588610f02) (w 0x12dc1d8842b0955 0x83431d86cb053e 0xca410e862b03da 0x19341aa8359064e)))))) (q (q (q (q (q (w 0x226c33e86850d92 0x1e3401d89391252 0x203c11e824b025a 0x161c2f5878110c2) (w 0x1f8c18480411092 0x60c057822905d6 0x335c00d8b7f01da 0x81c23141ed9a96)) (q (w 0x18cc14f8001016a 0x87431586290c76 0xca444d864d06b2 0x24e449488f3064e) (w 0x210c3bc80ed0366 0x202401d867d0292 0x3254576400185d6 0x193444d8641158e))) (q (q (w 0x1de4304832706aa 0x161c18482eb1086 0xc9c4d342079092 0x81c52c89df00c2) (w 0x20243bc80ed05d6 0x301465f42079086 0x9d437480310d9e 0x1f8c43f80410436)) (q (w 0x60c057822905d6 0x335c00d8b7f01da 0x86e0f688451a96 0x18f444d8061158d) (w 0xca41aa89df0c9a 0x7ae09480ed03d6 0x8440598455012d 0x2fa444d86410ce6)))) (q (q (q (w 0x25f41ac80610c9a 0xec364867d01da 0x186093830905d6 0x7ac030821b040d) (w 0x409281270252 0x10442485870292 0x335c17587e30612 0x60c05782291a96)) (q (w 0x20243bc801b16fe 0x914396400183da 0x17c4020800100c3 0xbac3f1830910fe) (w 0x2dfc0c180af0452 0x1de46a58cd70036 0x182000c1ed1086 0xc2443f85f10082))) (q (q (w 0x2bc11482eb0fc6 0x335c00d8b7f0306 0x7b442187791a96 0x23c5ce838280c3) (w 0x198465b82850782 0x11a4236826d17d2 0x844101801708ce 0xd54326864115da)) (q (w 0x2cac1908d0d047e 0xc418d8c05063e 0x1de4422887f00b2 0x1b2400088231086) (w 0x7b440480610076 0x352c66b818305d6 0x6c5bf80af0452 0x161c02087e30612))))) (q (q (q (q (w 0x83200bc1251092 0x193423683550652 0x2ba444d81dd0436 0x49400b8ac712fa) (w 0x1de4076887f0be2 0x19f40a480011086 0x2024030803b0d92 0x335c0c182eb03da)) (q (w 0x2dfc05782291a96 0x1043f183090036 0xd6200bc8490b0e 0x774326846d0462) (w 0x24a447983291136 0x1b2400b81b31272 0x1840a4803b0cfa 0x1de440488430002))) (q (q (w 0xbac5bf80ed03da 0xc240c18cd70452 0x352c00d80af0fc6 0x17c402088490b0e) (w 0x9c4625400190fe 0x1cd42f5872c802f 0x42dd80448037 0x139a000c8491a96)) (q (w 0xd041c4403b839a 0xccc4aa8d128083 0x23e2f8890c80c3 0x1c4204bcbcf0fb5) (w 0x1b2057cd0f06be 0x9aa059cb53138e 0x33b42bf412797ea 0x2b6c2ad84850b06)))) (q (q (q (w 0x2ce05980308253 0x28a0a4c1c505e1 0x8e41a540a3867a 0x1c00580848307) (w 0x7766ad88008367 0x1eca0f5c22b0eb9 0xbac44140ff81fe 0x29d20f6c7c90ffa)) (q (w 0xbbc45c42078252 0x8461768b38841b 0x217a10dc44d0061 0x16a45c2421d8bc2) (w 0x22614280888463 0xa11cc38708b9 0x36c4ef423d8b76 0x3ae075826e848b))) (q (q (w 0x92e4958a1b05e5 0x6de2a681b70aa5 0x93632e813f0d99 0xc2127c2030735) (w 0xdc05b42559652 0x2de1058030806f 0x1baa12cc5b10005 0x33c39787f50342)) (q (w 0x1c6c2f18704819f 0x97e1fa87e484b7 0x9860c28ce911a5 0x341c0d58d3d012d) (w 0x2dd441442759a8a 0xa162ba83f51042 0x9ce13989430471 0x17fa148c259199d)))))))) (q (q (q (q (q (w 0xa5e26683830ac6 0x2c1a130c2611255 0x31aa14cc27d0506 0x2dfa14fc333067a) (w 0xab614f82a1978e 0x2d42159c29916e6 0x2da40018ad102ee 0x6144e686bd1642)) (q (w 0xcc5be83090532 0x41548b688067 0x2df414c80331092 0xa82019cb7d0566) (w 0xa7c5b94177867a 0xce0fb8032853f 0x2122156c2ad19f9 0x415682990546))) (q (q (w 0xace1518002855b 0x1af45e382990632 0xa7e14f8309055a 0xd9c196832f160d) (w 0x2dca156c28719d2 0x282a163cb070676 0x2e2461e8c5f10ee 0xba619b8b72859b)) (q (w 0x2fe2150c2a1058e 0x33f435e83190546 0x21ea163c3090ebe 0xba414c82c70ea6) (w 0xab43b582a10532 0xa860198185053e 0xc6432d85ab17e9 0x22f454d828b0532)))) (q (q (q (w 0x33f418486bd178e 0xab601982a119b6 0x196c08c802917d9 0xc2435e8a9b163e) (w 0x1a9c3a9805716fe 0x15e0bb80d319b6 0x196c035802f0f51 0x15c14c8b071812)) (q (w 0xa8466d82ad0d4e 0xbe0c2829f0066 0xce209841903fd 0x13241e18a371425) (w 0x2854206803280af 0x1a5a019c9dd1756 0xdc48c40d38682 0x7dc0fc82fd14ce))) (q (q (w 0xde26284c10992 0x1ff43fc85931001 0x7e65a3800282ef 0x1f64096812f0e49) (w 0x17bc57b412b8256 0x4be2c38002825b 0xc1a0ffc46f0759 0x56214fc7a5068e)) (q (w 0x1b720acc5590d8a 0x1ba2150c7b5032a 0x1ef2156c7f3032a 0x30ac15542c7999a) (w 0x129404342ab800e 0x2ff455542e987be 0x2177c7590eba 0x16f400142f5862e))))) (q (q (q (w 0x1d7423786fc85ef 0x586161816085f3 0xb0e42482a30001 0x1c1a18ac4cb18c9) (w 0xc6e37d8711034a 0x120a192c19d0e5d 0x20413787ab005a 0x2bec077868e8657)) (q (w 0xcbe53789591826 0xc21adc06f0061 0x235c345435f80f6 0x156454e8a7486c3) (w 0xdde19688e486e7 0x1ff437981950eb1 0xa86150874086f3 0x5ea1bdc3bb0f4d))) (w 0xbdc06901e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(1,242),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,14027415695),(10,1271282688770091462077457424766480533688680471),(11,96218407903247),(12,100067303481398),(13,15704752156),(15,66800826086393288456257672),(23,6899870500373311791134),(24,174),(25,8412728725735952588945),(27,76472860120860096462061721),(29,1013430876934512797),(30,73148683092340885102649482),(31,6957173539756478022558477596229657),(32,1139544311153041589),(34,14362787926),(38,76473450479738993033724076),(39,42041297796418856933272514776873041942),(41,869298093518168209),(43,626471714997582534824546246801),(45,133053390503966),(48,9334921798841533825192),(49,510087819961685794521800114310),(51,1035928528602734689),(54,1058448728514699406),(59,139104932995265),(62,1013423729102020743),(65,34155991763778151360233489),(67,26297162157928485549760526),(68,8892357563211104788655),(69,129205167005838),(70,9335174022963675127968),(71,1523837),(72,72543555996159725750321294),(74,9335137998013403193519),(75,8265006138415116664865),(76,12322933991431280402446),(78,14362001441),(79,299601136580988802734108131342),(80,8412710712440176369806),(81,9335146978822566682758),(83,68915671633577930871070874),(84,869295894897623185),(85,106114214789273),(86,1139513521471742109),(87,8264852999535111446559),(88,562165413741641321675455296180960576946210),(89,1058470171071963305),(91,11342766215),(93,1013416031379906705),(95,19647258430245742634549270),(96,8633918487047965851782),(98,72846303919362302492926121),(99,1013397337870090382),(100,12617969311017995788313),(101,1053922586415644763),(102,4766935778193287541307972288364679),(103,1008911880117420065),(104,12987070831177367224352),(105,1139534413736353945),(106,65289853400927223210492040),(107,932341340871843987),(108,995394484165582994),(110,7896138809287613046923),(111,1139539363686260893),(112,626459019985033346628990541982),(113,8670811988390866698375),(114,113813212414094),(116,117570471175457090184601610),(117,7637758287067730985106),(120,76473450479738993235148974),(122,58035080944080237218766879),(124,1139543211977072800),(125,864778000343449633),(126,1013406134097330321),(127,9150449853955188408377),(128,9335151513209727836338),(129,936862535235526801),(131,36574286124867380379582496),(132,138552291049550),(133,8892344072755133939872),(134,9335142475223409205418),(135,9150449837458353037343),(136,71032878246906568029356166),(137,12987052816778924843040),(138,8412557569709665673355),(141,65289410557456870878118033),(142,1085495067505189009),(144,9335174022963675136160),(145,34156139256653302219358225),(147,76171182131347187582713998),(148,72846451628441024945823924),(149,837756402578743323),(150,837768498281513051),(151,115),(153,1080966172666748955),(163,1139535512979595432),(164,869290946961055897),(165,557139514502165181710097055882),(169,8302030242499689455758),(170,9731956871),(171,76473708761182573151494313),(172,76473524293741836055969961),(173,1085473075191349264),(175,55012028466727876987764790),(176,139102986379445),(177,1139534414742806685),(178,114363102445727),(180,240188175866838093827227697166),(184,16926990841650492131713038),(186,13892706439),(187,911198831170329078187952701488),(188,1085492869622636697),(189,5903674260600472608903),(193,71032878224385271357874344),(215,62569253788949747051257990),(217,927828394523099279),(219,1058470170803470504),(225,1139544861915750605),(228,864778000343892001),(231,1058470169796796589),(232,9150670557827942711496),(236,614072667604566413065298436216),(238,9150593972440189042721),(240,963870386419859479),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,13909236874983300653082),(245,9150449851754554531870),(246,9150666030035837517881),(247,1139540462124204220),(248,95117554827398),(249,1117025214175879373),(252,139104932954300),(253,436899197472727065),(254,12987016787981636984849),(255,1020135437826175645975857856537),(256,19647258394216945615585294),(258,9335137998013805895825),(259,76473450479740095229968564),(260,9150427321111833264248),(262,299615645461932312132623532057),(264,36574175471427282517827601),(266,69520872336584250657857686),(267,1035927981128999046),(268,932341891634372743),(269,12953542829),(270,138553498271835),(271,13892837519),(272,788217356300263559),(276,15705047104),(277,7084369466306188484638),(279,11843354684208932642848),(280,1139544311152943261),(282,1085496717980852429),(284,12618036865563303231567),(285,1085463728873414795),(286,215),(289,911200341589544643311241584688),(290,45639348037428601246072864),(291,6862972516324592582815),(292,886434588447054839993682411584),(293,8265010639266368323617),(294,581891969423525057927769604234),(295,11409670183),(298,139103993348269),(300,249),(301,138550948593688),(302,1585381974309830688),(303,8855274878243026100282),(304,8264929567876005888033),(307,788223404620783751),(313,279805582297415733729571758112),(314,1008911882130751521),(315,1040445325121503367),(322,911198830801286066893874798640),(326,121509860958346),(327,9298167937122211668057),(328,1523832),(331,76473450448206100000374941),(332,6641625099887354978334),(335,76473708544979550105477272),(336,7084369466307731963937),(338,8412526041763293757582),(339,1085481321395208337),(341,73146911988717233716297863),(342,864770299332403231),(345,12550840499),(346,1139534414742790297),(353,15705006261),(355,837769589873172507),(358,68917073685208373128274065),(362,1116998273120755879),(363,102266997989527),(364,9335169526511208628397),(365,72846451628415734097707150),(366,1049465169229775018),(367,8486466157489234174016),(370,571996610170284746407102693518),(372,6774550139003859338272456862588942),(375,7261716728910819167369514036420638),(376,869290946961080477),(377,1008893188419747873),(378,128655411208347),(379,183),(380,9150296712869919252510),(381,1035927981665894568),(383,75264044855604722401665196),(386,9039751374564666638488),(387,74960522106096258303393944),(394,1139544310683238557),(397,8265006121922442043416),(402,8264843959344669401113),(405,70730646882074903283318943),(407,8892118861434395500689),(417,12416532649),(418,8929070911222122463402),(420,1139514620849135674),(421,8486322025807343861928),(425,888878731603387024313852297264),(429,10671497359),(431,10671480967),(432,73450914353572713774268550),(441,9335137998015014084814),(442,2434136767347830231678982132613144),(443,1094480824873951402),(444,8855301933380123099169),(445,1058459725174530187),(448,96768433021074),(454,1085481323139809415),(456,1139543212648169641),(457,113810125045910),(464,74962403921718345767469234),(466,869298093920878737),(467,1139544312226742453),(468,1116998272919207993),(474,8412728728488221335697),(475,4103505916690493054526937070523963172245274690),(482,15200626076826045120544),(484,9335079445721628532881),(485,129205166981262),(490,102265051635847),(491,1139534415279677597),(502,12986944727088460570656),(504,12987052816778052313120),(505,1035927981263085710),(510,129758144315579),(513,1139543211641249949),(514,1085492868750647503),(515,1026944424327389391),(520,12684992654),(521,1026944424327389329),(530,15033909344),(535,29319845722928921377816598),(536,9335079445721024553113),(537,9335151511563211866289),(540,931043344219167655751412285492),(544,123323051700608133906350132),(545,9298194954326089850951),(550,106115422871725),(571,1139533863711998048),(573,129206173704365),(575,125359158403281),(576,76473450479740094089068732),(578,1062978719844016334),(581,1121521666642092236),(583,1139539913106481325),(588,2398324453952576544793),(591,8892393599154747941024),(604,138553498763357),(607,138548934877277),(611,8301958174457740894356),(614,1139536064882999453),(618,932333094467453073),(619,12987052816778589241376),(630,16913317990),(633,8929070911221921120426),(635,1859799),(638,11879653521),(639,299615645461932312131952443417),(649,96722736381154319414001696),(653,128106460790951),(660,1139540460647653546),(661,24181431311140196295327758),(662,6715335506192166428726),(665,121509860958363),(666,1008905284121591904),(667,9150512907648506642489),(668,1085481872358973600),(671,1008923974476701785),(683,36574286156395326617550880),(686,9150670557278186627245),(693,9298244509318241558704),(694,9298240006267967209642),(701,1058442131310518414),(711,711654512695975969),(720,2515308503280075497729613917339700),(726,15436562534),(740,1020120928945452853645913292880),(741,1020099166546597742856454406176),(742,963870381855465495),(746,3514711),(748,47153494062834282639663137),(756,626472622171585122908642083016),(761,720663362091032723),(769,626471413208890032881357258924),(770,8412728726838752960665),(772,2312442300355490579888528234397714),(774,14315123789751604543522),(776,3449143),(777,34155991687204313848217632),(779,3547423),(782,100949475365906288218857546),(786,3514655),(792,788217906391629963),(799,72846451628422881728651424),(800,3383607),(803,3547447),(805,80273610948675),(810,3547457),(813,711649014735487006),(814,1058448728514674830),(815,6715331001493094449206),(818,1134987379708313691),(819,215421214094086426220741001247),(820,34155069304946488477171729),(823,3514703),(829,13208413754460270772294),(831,9335079445721964486801),(832,240188176272891670371462545434),(833,11806974655895244832800),(835,58035339139943329654644769),(840,837771247731761298),(842,1116972981198831736),(844,869290946491195534),(845,11437373169657520209951),(847,3481959),(850,702611024255623227),(851,846779546028187787),(855,36573843362462369485094944),(864,1026944424931295389),(866,1139544312227045589),(872,7637740263871517638790),(876,1026919683100868776),(877,102816485294234),(882,5030631862445970944682165109637176),(886,810742502202146832),(892,16912613392),(895,7084261378266736893985),(896,819754099772031030),(911,11806208973589243494429),(925,9298023790048297885727),(926,1085473624813813926),(927,1085466478122352670),(945,2040035),(949,1008911880251736097),(951,58035339135439730027274273),(952,1008911879848984609),(953,927840490828922958),(958,67706967152371988312326240),(962,34156139261156903793066016),(964,1072180897788982561040507330582),(968,138555109621880),(970,96218610016391),(973,1085463728873414798),(975,1058449279075868826),(977,864793393640513569),(978,1581239),(981,8486322025257252274310),(983,71032878224384719387189382),(1003,8265105217604838694970),(1009,1917114),(1011,129758144512187),(1023,12987016787981905428497),(1037,1080977166776877137),(1039,792729753094529159),(1041,15705161806),(1060,1982698),(1079,7121285487298574753916),(1084,1085492319867273425),(1085,1139536065151049873),(1087,2064618),(1090,16913399920),(1094,896312544523829383),(1095,12322934001327489499206),(1096,702645114417979425),(1098,26599578080260235488075790),(1099,3383655),(1101,3383583),(1102,2629919),(1104,9150621011627119288416),(1106,86441553801713007995387935),(1109,3449209),(1111,123709354016928),(1112,1040445877024571527),(1113,8264979067335235330075),(1115,1697910392007360544),(1119,29319698112917294823981078),(1121,936862535235526815),(1123,4464580488031405129753),(1125,3023183),(1126,932333094467477639),(1127,932333094467485841),(1129,1008911880251637793),(1130,106393368057717874364260432),(1131,1094477525801844870),(1132,932341339932188702),(1133,11437526296992653131814),(1134,34156139369264188121284678),(1136,16107651184),(1140,1013416029701980302),(1141,1139543212648366288),(1142,1121528813870096557),(1144,19647258394216945615552526),(1145,10551929453568162258970),(1147,1013424278857834649),(1148,1085491219751624864),(1149,932341340871843994),(1151,869296444452053046),(1152,3514721),(1154,3481935),(1155,9150593984536695742522),(1158,2064570),(1159,707150362641645626),(1161,1008886590141939808),(1163,9335079445721024561305),(1164,1139536065151606984),(1166,1139531664957218976),(1167,932356186829086879),(1170,19647073926779507122053142),(1171,1292563332980850710),(1172,16926990787607296603275286),(1173,1008893188151312417),(1174,3449175),(1176,26599578080260235488083990),(1177,3383639),(1178,3088727),(1180,26296202859679909463449626),(1181,869295894897696928),(1182,1139516820342284448),(1186,9150593972441799458873),(1188,932333094467510411),(1189,7121280982050149761170),(1190,8301967191003851128991),(1191,932341891634380959),(1192,14315123807345938333762),(1194,16980418748),(1196,788217906391629969),(1198,1139516821147631770),(1200,29319845722916825407553568),(1201,842260551895662682),(1203,842269348257251467),(1204,1058448728514207819),(1205,1062978718233223343),(1208,3383631),(1209,29319698112943136233275424),(1211,1013430876330262673),(1218,842269899086766219),(1223,3481969),(1225,869291496448458905),(1227,1080987070167130256),(1229,8634008580482332352650),(1230,1053956125546889354),(1231,9298010295746184970396),(1237,8053997654),(1238,136355750281302),(1240,936862532081139847),(1243,106114214731921),(1246,16242229475),(1247,932333094467453063),(1248,129207784136843),(1250,72846488503903778604712080),(1251,129207784038539),(1252,1139543212648317098),(1253,1008908581582118970),(1254,1058448728581857422),(1257,1139544862318485724),(1262,123708816728209),(1263,19647258430258388293386262),(1264,103915594293390),(1265,96218677321870),(1267,80273879416966),(1269,596758433233301074223644999712),(1272,716156463526002778),(1273,1139516820207952017),(1274,1139516820744831129),(1275,968361891486376071),(1277,1013416029702013078),(1278,1085491220020134095),(1279,114912791191690),(1280,1139544860908855483),(1281,34155069322960886986653713),(1284,3449191),(1287,8855301946026721869968),(1290,1026944424662982860),(1292,1085492869623087313),(1293,106115020071065),(1296,1058442130840731787),(1297,151046518514938761147261861910),(1298,106115020226720),(1299,1094478076094660755),(1300,16912924726),(1303,123709555318944),(1306,1094477526070542490),(1307,123709823721632),(1308,139104060383445),(1310,12987016787981636993041),(1317,1049465169229701254),(1318,16108044400),(1319,932341341543014539),(1320,29319808829440772280672285),(1322,1013430876196315281),(1323,1094476967924981783),(1325,1139544860908806301),(1328,29319698144468883111936022),(1329,869298094524833945),(1330,106115489013809),(1331,1026944424662892697),(1333,869295894964723857),(1334,13872496536165005320217),(1336,911200341774156197037389709401),(1337,792729753094414482),(1339,1040428282691272873),(1341,849303339624973870246088081440),(1342,93698687838172068329078806),(1344,1396214294534086678),(1345,16926990841650492131721238),(1346,869291496448516256),(1348,128106058031264),(1350,1085473625619144864),(1351,26599578080272879938953242),(1354,1139543212648267957),(1356,1139516820946149533),(1357,103366643761299),(1359,123616354638624696635285538),(1361,112736502093620529255030818),(1364,9335079445721024831641),(1369,1103514961828012178),(1372,9335137998014946812064),(1373,1013430876934512799),(1375,869298093920854161),(1376,98416425255046),(1377,1139516821147566234),(1378,1103515515208163498),(1379,10551929453568162258958),(1382,968361891486474387),(1384,1094477525197996179),(1385,788210208669253766),(1386,9335151502765642449052),(1387,72543814313632103021019278),(1388,69520134529876093897367686),(1390,13577312602188029493265),(1391,15772115115),(1392,16913006656),(1393,12617969311018801094687),(1394,716156463526002742),(1395,138553499009120),(1396,26296202859679909463449614),(1398,11437373169657520111647),(1399,8412584591307564245127),(1401,68915892971992665942253714),(1402,8412526042313250930856),(1403,837768498281513018),(1404,788217906391597191),(1405,788217906391621767),(1406,842269349062525062),(1407,6936818041062713081990),(1409,846779546095444138),(1411,810742502202261534),(1413,864790096045736000),(1415,58034896418080613427060769),(1416,851276548451590279),(1420,16174817457),(1423,102816753819818),(1425,87421443252359),(1428,1139539913509036205),(1429,842269349196808334),(1431,8264857502583775559738),(1432,1013397337601654926),(1437,87421711687819),(1438,1139543212648366256),(1439,69520060742900351029821599),(1440,8265069192108837552161),(1444,9335151511563211866284),(1445,626471413208682846405227020459),(1446,76473413397078220452782240),(1449,8670987641421523443850),(1450,1058470170803527855),(1454,138553297805468),(1457,623994626140594960057253593254),(1458,9003105606939358675099),(1459,1040445325188653191),(1461,96768768532615),(1464,12987016787981905813536),(1465,16912728094),(1467,134705611301043),(1470,12483543070),(1471,15704768542),(1472,8634085138376321482785),(1473,1139544862318485692),(1477,138550948642846),(1478,9150422813659485626426),(1479,9150404799260976144438),(1481,15235178663),(1482,1117015867252736089),(1484,127004197142558),(1485,128104850071694),(1489,1103511113872875695),(1491,8855364996965891448886),(1492,7121262966551994310710),(1494,16175112368),(1495,8634085111984552419361),(1496,579425459516324627911827079302),(1498,7084252339176946802713),(1501,102264380407942),(1504,8412584591307564245134),(1505,1116991675178483832),(1506,8671005660219421368459),(1507,1058449279075877039),(1508,711654513434615946),(1509,1058442681200779430),(1510,7600770212331275804806),(1514,1062978719843836079),(1515,124806650757288),(1517,1026919682631073959),(1522,13872496542763753201720),(1527,1013428676367556761),(1531,1085495068646301872),(1533,8671010152272834715817),(1534,8486430102296889712670),(1535,1026944420635943057),(1538,1139513522210095258),(1541,1026919682631098536),(1542,9150422813660022513722),(1547,100949475365900790123339790),(1548,14362820694),(1549,11409891470),(1557,86871888846983),(1561,932341891634380939),(1564,1139539912234213546),(1565,1085496716705767594),(1569,13577312602188029632529),(1572,1396207697397170198),(1574,10588940058399664103456),(1576,11437733493362508881970),(1580,8597218666330316988586),(1581,106689880549023540245159958),(1582,8301994203254759858316),(1584,299615645461932311582263738393),(1585,117581244339748101828427814),(1587,1139543212648169648),(1588,1085491220019667089),(1589,864778000343957537),(1590,1013430876330533009),(1592,73450656103665879947215002),(1594,138555109081195),(1595,138555110015096),(1596,113643491624268673533354039),(1597,11806461178467179749408),(1599,16913465464),(1600,1135043453593067613),(1601,136355146342520),(1602,102815948292238),(1603,9298276008673284546680),(1604,12550774955),(1605,138555110080632),(1606,932341891634348167),(1607,16913268832),(1608,188030850195478),(1609,11812520078),(1611,11812552870),(1612,11806208971389213605905),(1613,1035927981263011974),(1615,129205167063182),(1616,129205167079578),(1617,932341341542989959),(1618,767579348133044891700750114838),(1620,26296534923593984359268377),(1623,68915413320611903885770907),(1624,702640713217318928),(1627,15705309280),(1628,9150404794861318774800),(1629,16174686381),(1631,68915671611059932532818076),(1632,1916995),(1636,1139513520800653469),(1637,1103507265045233832),(1640,8264983604474263158880),(1641,702640713217089569),(1642,1008911880251195425),(1643,15704965174),(1644,13208332681419566997542),(1648,74960116241692341310070841),(1649,810742502202245148),(1651,864776896872423488),(1652,869290946692645017),(1656,1139535513248047272),(1657,9335137993614752719025),(1658,1139543212648112304),(1660,16644915320),(1661,15705358438),(1664,8855364983771751915550),(1666,711652310518341665),(1667,12483493912),(1669,12483739702),(1670,98967590600794),(1671,711654513232846881),(1672,16174686353),(1675,106114483200145),(1677,13825949774),(1679,16174686377),(1680,12483428368),(1683,9150548933144977547322),(1685,9150454359204419666040),(1689,12953460905),(1691,8670811988390934077609),(1695,1917157),(1696,96723215973969593341706272),(1697,6899875013319594303622),(1698,12886425664),(1700,1085463728806281351),(1701,1917111),(1702,8486367051903113371681),(1703,1022419930287661190),(1704,96720965439677298989531168),(1705,129207449002171),(1710,8264961087019841667105),(1711,15704719384),(1712,1022419932166848682),(1714,4340945741489597362302450498011150),(1715,4665484102188652763256395961466894),(1716,3691789782859409328379071029248014),(1718,10551893412126692392977),(1719,87421443293329),(1722,8892344074954157195424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444068 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e018807f01c5 0x1d3210cc2190061 0x323401842ad855a 0x38e0718d4a86fb) (w 0xdfe38c81910eb9 0x1c6a1c4c0231361 0x2b621c5c70f0bc2 0x1cc21cac00500f2)) (q (w 0x62e3fb87530316 0x283a1cdc0730061 0xe54018439d83ee 0xeae13c86128747) (w 0x85a1d6c5ef0e59 0x19e010822700ce 0x73e12081cf0ad9 0xec6274860509cd))) (q (q (w 0x85a1d9c2f115ed 0x1bc0de826d150a 0xeee00387a5050e 0x2f0409383771379) (w 0x49e12089cd0512 0x31621dfc8cb15b9 0x2bd21e0c25311da 0xda45128a8d0466)) (q (w 0x1e434a4233975a 0xce0e580328787 0x15c62e80510c05 0x132427489dd0826) (w 0x139c52a848a80a3 0x42e08588f8878f 0x11821e6cd7509d1 0xb921e8c38708d2)))) (q (q (q (w 0x9dc45883e90a96 0x1fc5b3838f0426 0x13cc0708b4c85cb 0x3863d2824116aa) (w 0x8e01480230cb9 0x13aa064c46f0191 0x33d424040a18142 0xf4e1208848871f)) (q (w 0xf9a1eec1c519d1 0x319a1f0c26d0a36 0xcb414d438f871e 0x1612196c25703ee) (w 0xccc07043e187c2 0x15e462c43e38382 0x2661df809887cb 0xc21dfc4c909cd))) (q (q (w 0x4d40f140238046 0x12c44a84137826e 0x33241c541e3895e 0x1c44682818504ea) (w 0x257218dc3510636 0xfbe0b9807b11ae 0xccc5e382f51605 0xccc2c88b4885eb)) (q (w 0x22541c38d6687f7 0x5c45c783fb018a 0xa746b4895505fe 0xd9c0c285bb008a) (w 0x1e94199836305c2 0x11842dc8bfc818b 0x11bc16786450baa 0x35a4062875d0e82))))) (q (q (q (q (w 0x235c64680271aca 0xbd44ae8c71053a 0x614170805904ca 0x2c0c11f8bc706ce) (w 0x255422682ff008a 0x1e940f0833306c6 0x16a408040278b76 0x29c112831700c2)) (q (w 0x9a053c33312aa 0x8fc053826d07de 0xd9c1b1844d1606 0x1743dc40278666) (w 0x17441440a78dba 0x21bc01340c58dee 0xccc1b185f1089a 0xddc2d48b4a804f))) (q (q (w 0xa24140827b00c2 0xf9a013c333004e 0x5cc56a8997049a 0xf8c5aa80e1051a) (w 0xccc3cf814d1382 0x2e4c51040e19402 0x90418c879f0086 0x5cc15541018666)) (q (w 0x4040f282130cba 0xc6454d80e1137a 0x2d243cf8241029a 0x9c19987a51402) (w 0xa040308b4d050e 0x2e8c00040e18512 0xa0403080e1057a 0x1e941e9834480c3)))) (q (q (q (w 0xccc013806106c6 0x18411b810c80c3 0x9e01887a5004e 0x1362030c1bd09a9) (w 0x2aca070ca3d1962 0xa080c0c30b22 0x1424665410d8b72 0x1a4406189fa829b)) (q (w 0x42a0b8c7a505ae 0x19fc1e3410b8816 0xa090c1d50242 0x2b142fc41738b1a) (w 0x84e02e8c1683ab 0x8ce1b382330ad5 0x2a6c14e8c4901d5 0x1f345fd8d2b0632))) (q (q (w 0x9c4458c830f4a 0x9c64386210c22 0x217416686f6847f 0x61c0c681890e32) (w 0x99639c886b030a 0x9a44418a4b1679 0x3b4478827104f2 0x1cc40086f71356)) (q (w 0x1eac190833300b2 0xbdc54d888b0f9a 0x1c00085e10bce 0x1d7413280c3109e) (w 0xaae285813b027e 0xaae155810d10e9 0x10a405a83290c11 0x118c1ab82e705c6)))))) (q (q (q (q (q (w 0x24b4326880105a6 0x188444d823f0c22 0xe1407688f31252 0x9bc1f487cd0406) (w 0x20f4132884f0e72 0x4f403c804b01ba 0x82434a85bf0eba 0x4943c5886904ee)) (q (w 0x2d653982710612 0x29f206ec2f70729 0x188444586110692 0x3b447981430bc2) (w 0x278c184812502ce 0x80c07187cd109e 0x328c03f823d107a 0x37605a80dd0d2a))) (q (q (w 0x217448084b904b9 0x6ec329833707ce 0x2bec1ab8ce1005a 0x95c104813904de) (w 0x29cc3ae88d904e2 0xc8409282ab02d6 0x38e69583a91002 0x164040816f0eb9)) (q (w 0xb44071831e847f 0xae4326889b0c82 0x9c41018bc306ae 0xc84135826f13c2) (w 0x38e3e68d2b1002 0x23c430882711949 0x1a543ae86210556 0x1e4040807f047e)))) (q (q (q (w 0xc843e680e300b2 0x1e617b8d2b1002 0x36408f40e3863a 0x2445bb8d410c02) (w 0x2ca42b0880105aa 0x222c5e18af305b6 0x193400185e10546 0x26c14e82d30c82)) (q (w 0x4e44df8319109e 0x3744ce83e70eba 0xbdc3e6807910d6 0x29cc131820304e2) (w 0x8401480050556 0x1eac13b80e3005a 0x29cc17b8263016a 0x9ba03cc0e30556))) (q (q (w 0xaac03c8ca30786 0x2b44001407981c6 0x1a5405ac2ab0123 0x3664f18a4f00fe) (w 0x2784619807f03e1 0x1b6c18e8bc304ae 0x37203fc0b501b2 0x95c5e1833504ca)) (q (w 0x38e05a8a7301b2 0x1bda06ec0b501b9 0xdfc0c78801050e 0xa401081190e32) (w 0x61413286a70d2a 0x2f0c15b82bb01ba 0x3ac0b38a7301b2 0x2d403f80e30632))))) (q (q (q (q (w 0x1bdc0ca80dc81c7 0x38c226827d1002 0x37605a807f14e6 0xca464c8c630c19) (w 0x258432a8897064e 0x116c22b86930d12 0x12d434084db0852 0x2cc40dc885d1002)) (q (w 0x1bdc03c80e70e32 0xebc1f5809b030a 0x20f44df87cd0a82 0xf9c427820310ea) (w 0x83c39c899d07d2 0x9dc11e8029005a 0x8240a0813904de 0x9c406e875d11b2))) (q (q (w 0x21a403f812514e6 0xa605a80d90f16 0x1e142aa896b19f1 0x2004441819507f2) (w 0x9c457980890dee 0x9bc1348065008e 0xc7c56880291052 0x4543ae831d0642)) (q (w 0x35b2023c86b0db6 0x3b44d64065924e 0xa74414819500ca 0x1b6c08a875d063e) (w 0x1bdc10187cd10d6 0x1410b8223130a 0x1e60148047146a 0x62403280ed1355)))) (q (q (q (w 0x1e440083310e72 0x85c11189850dee 0x4543ae80470406 0x161c014882910d6) (w 0x28d43e6831d0db6 0x11e002831f053a 0x196577881f1a55 0x2f0c4e6833b18ed)) (q (w 0x1b6c134820b004a 0x12a44274079863a 0x1bdc0b683f907b6 0x99c44d8971018a) (w 0xd5c4418bc30c9a 0x1e4138808904ae 0xc84014882910d6 0x1b6c18e831f0eba))) (q (q (w 0xce40ec86f680f3 0x200403c810f032a 0x1943ae831d0db6 0x19618e86db10d6) (w 0x1ec58889e31785 0xc7402388d700ca 0x11e001831f0db6 0x9f4141814d0865)) (q (w 0x150463a83191606 0xacc5e140658ade 0x2f1c18c827d0506 0xba2032c06510fa) (w 0x188c41e8905070e 0x213c3e6816d0b76 0x34dc02c8875137a 0x51c141806d14ee))))))) (q (q (q (q (q (q (w 0xa4414806518fe 0x1d7408781250482 0x51c4ff839080cb 0x17844454079812a) (w 0x2f1c427807900ff 0xa403288830516 0xccc03f40658482 0x1941438bc7109e)) (q (w 0x904086804680cb 0x1fe5c18c8a80f3 0x1fc1ce80271915 0x9042dc84f3178e) (w 0x26e2dc85c11566 0x2245d182a300fd 0x1e41898bc710d6 0x280c4b4812280ff))) (q (q (w 0xa8c5798801032a 0x21ac03f8883007a 0x2f1c0618829024a 0x1bdc3ae80790626) (w 0x1ac04d82410052 0xc4c061869500f6 0x80201ec0790086 0x2bbc03fc801032a)) (q (w 0x6cc5398271065a 0x21ac02c875d010a 0x1e402181250052 0x90401e83190642) (w 0x1ec104409b8dee 0x1960328b52816b 0x26c03586950276 0x2d412080290086)))) (q (q (q (w 0x350c032409b80f2 0xa4021806b0516 0x26c03c80b50482 0x9c4144807e80cb) (w 0x19437b81b314e6 0x49401480590136 0x90401e83190642 0x33e403c80b50eba)) (q (w 0x446b8848807b 0x3ea003c00b000e 0x1dac43d873b0bc2 0x2e0c581c918d6) (w 0x62c005887b16e5 0x2e3b58c6b0392 0xa62032c31b0e0d 0x1ae13e828301ea))) (q (q (w 0x1e636b81910da5 0x1e40d381950df9 0x1fe2de804480f3 0x2f2a04dc2490ff9) (w 0x167400140b584fe 0x31646b80028187 0xa06cc5950005 0x169c00140dd8b32)) (q (w 0x3d62cd800281c7 0xa07dc5870b89 0x1b14001410f8552 0x48e5b28002822b) (w 0xa0a6ca270005 0x161c02d418b94ae 0x69e638800280b7 0xa0ecc3a10005))))) (q (q (q (q (w 0x56400140a38146 0x106020800282b3 0xa0f8c2310005 0xddc0014201862a) (w 0x82e1b080028413 0xa107c3a70005 0x1fc00141d583aa 0x1fe65c86e08007)) (q (w 0x85e68582eb0521 0x8ca09ac135019d 0x20420e42238512 0x5360a68afe8463) (w 0x1600280750f5d 0x8ce4208469109d 0x57a11fc3f512e5 0x57e59d8b2315ca))) (q (q (w 0x926380893d0605 0x1e4a12ec87b0db9 0x1c8c131c347157e 0x6a40cf87b50dba) (w 0x9c68542658356 0x1324391819d0f6a 0x99638182650f7e 0x29ac1b283411751)) (q (w 0x1e4a133c9f311fe 0xdc0698701127a 0x99c36e81a30f7e 0x1efa01bc265030a) (w 0x6940d0825d84ba 0x62412e42698f86 0x1d0212ec7c3031a 0x9a43da825d006e)))) (q (q (q (w 0x9243c9403784ca 0x2a6450d830105fa 0x65c0d687410f6a 0x13243df8265030a) (w 0x14b2124c0370e46 0x54408d426b8cbe 0x1334135817b01e6 0x1a400f40f38f86)) (q (w 0x3cc23f826b02f6 0x7e3e184cd006a 0xd1c1b28d1711fd 0x1b7400f8d5d0f6a) (w 0xdc39184c90492 0x1ed200fc18504ca 0x1f0c43d8d5d04c6 0x1d0201ac18502be))) (q (q (w 0x9a412e87b504ce 0xd60c280350e46 0x23740b884ef0185 0x2ea41c3852706d2) (w 0x155408680410f8a 0x10fc08a8045004e 0x1f341f58a15088e 0x29541da87b90f92)) (q (w 0x31a409084e90792 0x1ed43a087bf18da 0x1c8c0ce8187033e 0x1c0c00f81850f86) (w 0x33246854037806a 0x1a601b81850083 0x27741a380570bf9 0x64c0c887bf0f6a)))))) (q (q (q (q (q (w 0x1c0c01b80690e82 0x7c0c287c3006a 0x299c08b84c6806b 0x1c0c3df84e706ca) (w 0xa840c78197068e 0x7c0c287c30e82 0x61402080350dba 0x1c046748792806f)) (q (w 0x1efc3da80d3123a 0x66c0d181a10e06 0xd436e80370e46 0x7e5148185003e) (w 0x1e4a01ac2bf0605 0x157c53340198032 0xec06f83070bfe 0xde26481cd068e))) (q (q (w 0xcf415a83cf0bfd 0x10608682d88077 0x351421281ad1a41 0x10665d804080af) (w 0xc2034c19d1abd 0x95c2b285810782 0x1040fc80410592 0xbac08340418aca)) (q (w 0x8f465b8229008a 0x29443a140c38592 0x1c943ec87db0fae 0xd2a06fc2c9008a) (w 0xe3a079c1f5046e 0x33cc02641178512 0x234a08dcb3d1706 0xe9401841218496)))) (q (q (q (w 0x244c0cb801082a3 0x57e17286d08023 0x1fd20b8c1ab0649 0x1960328171176a) (w 0x34320b8cd0f0e9d 0x10dc11c412d825a 0x5ee49983f50162 0x244a0cecb9b0549)) (q (w 0x1d603a807b161e 0x140c2f787e70fbd 0x67e69f88450a0e 0x3f20d1c22f18f5) (w 0x67c43d40fd81b6 0x7e646c8030839b 0x117c117c9350ba5 0x8e60cc87fc846f))) (q (q (w 0x196a124c28f1115 0x1a243ff40118022 0x97648f80308497 0x2bd2019c19f0065) (w 0x4a2131c19f0292 0xe0a094c235033e 0x67c48b4235833e 0x99e0cf891884cb)) (q (w 0x2862134c19f080d 0x67c533426b833e 0x3e0cf800e84df 0x22006c19f0019) (w 0x67c36c4009833e 0xa0e0cf8aa884ef 0x1012147c19f15dd 0x67c57a4299833e))))) (q (q (q (q (w 0xa8e0cf8bfe8543 0x32ba154c19f197d 0x67c60542ab833e 0xade0cf85e8856b) (w 0x1b020d3c19f034d 0x67c15242b9833e 0xaee0cf83c8854b 0x10c20bcc19f02f1)) (q (w 0x67c31f42bd833e 0xb360cf8bda857f 0x332046c19f0119 0x67c14b40cd833e) (w 0x2260cf8088852f 0x282103c19f040d 0x67c1d840a1833e 0x1460cf805085ab))) (q (q (w 0xe3a093c19f024d 0x67c01b42d7833e 0x45e0cf8116806f 0x88a0cec19f0339) (w 0x67e14483670666 0x88e40380ed1921 0x202216cc5ef1011 0x1f4a16dc8170bc2)) (q (w 0xc8416b42e18bc6 0xbac1ac8c7b04e2 0xb6616c87d285c7 0x103c20582890ee1) (w 0x192c466838916d6 0x2040c280d70302 0x11bc530880a85cf 0xe2438483eb0816)))) (q (q (q (w 0x60432580db119a 0xb9c040836b01ae 0xa241ac87ec85d3 0xfac292858504e2) (w 0x1a2435f84dd0ba6 0x117433e89330caa 0xbd61b7836b08d2 0x1fb4064893303fd)) (q (w 0x6ec20581c10e12 0xb9c17482f51016 0xdac0028259102a 0x20220ffc10d0592) (w 0x16432e87d3114a 0xb9e1b7836b010e 0x42a174c65d05b1 0x65c3f6880b0512))) (q (q (w 0xba403986e3032a 0x2bb410182e7030a 0x324433e86170c8e 0x201c0ff874701da) (w 0x149408e86e28217 0xf64287805d07d6 0x19e4482869f07be 0xdb41b580ed1922)) (q (w 0x434406880706e2 0x1f4c2f1881680bb 0xfac292865d11d6 0x476287820300b2) (w 0x1a7c16883df07b2 0x19f433c8647120a 0xdc41b6836b1922 0x14520ffc10d101a)))))))) (q (q (q (q (q (q (q (w 0x1a7c1ef83d9023a 0xdb41b58679120a 0x96440a411d86e2 0x2cc4405846905a3) (w 0x149447582da85cf 0xf7c3358a090a1e 0xdc41b682e700b2 0xdac1b7811d08ba)) (q (w 0x205c5b182e085b7 0x5e440542e1967a 0xd640d081ad0e52 0xa2414587ed0dc6) (w 0x149405a82e104e2 0x282428a850f0406 0xf64338866b0caa 0x39c38482db07d6))) (q (q (w 0x1743a381ff01b6 0xdac403810b100a 0x434406837106da 0x201a02ec799047a) (w 0x1d1c1308087047a 0x253c02c807317ee 0xdac4e68c590696 0x90408682c906de)) (q (w 0x1fb417582d0810f 0x1e6404380b58512 0x2d42c2408780ba 0x1d8c40a40b580ba) (w 0xa245ea87ed05d6 0x4341648c5907ca 0x8f4648410b8482 0x19ac50485150596)))) (q (q (q (w 0x42c05a83eb07b2 0xdc41b6836b023a 0x1e64086880d00ba 0x330416c8087100a) (w 0x203433d881480bb 0xdc41b5810d04b2 0x9642938814810f 0x225c1f586ab0aee)) (q (w 0x80c01685151186 0x273432e87ab04e2 0x1f4c2f5880f0482 0xdc41b588090bde) (w 0x174408880d0592 0x21a05ac7990102 0x1d1c11186790d3e 0x174408823d016a))) (q (q (w 0x324407e8746810f 0xfe437187990446 0x175444783d91016 0x20441b6836b0cde) (w 0x8f4043880500ba 0x192c09f820a80bb 0x88c3a3800500f6 0x1641ef866b125a)) (q (w 0x1e64164836d0cba 0x8f416c8087100a 0x17435085150406 0x3304406836b06e2) (w 0xbdc3db405d821a 0x5c0b7405d80ba 0x5e32a861706b2 0x1fd2043c3f90755))))) (q (q (q (q (w 0x107a05ac85f004e 0x99401d84e902f2 0xee2648a37039a 0x5b207ec2690909) (w 0x243a02fc05f0262 0x4f409d83090cca 0x4760e780308217 0xa92088c1110061)) (q (w 0x9040368b2b0db6 0x4c612982b480db 0x1d120c1c1f50305 0x1e438386e1031e) (w 0x9cc252823e80f3 0x6b623480448343 0x17425884af0b41 0x7d61b98a94839f))) (q (q (w 0x76c0ef8cd90efd 0x77e0fa820683b7 0x23cc02c812500d9 0x31465041f5958e) (w 0xb5424982b883ff 0x139c2618268840f 0x81e0e3820709d6 0x60a105c06d0061)) (q (w 0x9c470422384f6 0xe5c0e7423f910a 0x174c26c80d10562 0x226c45586890ba2) (w 0x5ac45f8a830c42 0x73e02e83b681a3 0x3a2120c05d12a1 0x17405840e980ba)))) (q (q (q (w 0x94e02e83748163 0x78a00ac05d0029 0x1740bd41e380ba 0x5ee57e803080bb) (w 0xc20a6c14d0061 0x59c05740a38146 0x4ae0b3812a815f 0x1dba057c0af02e1)) (q (w 0x1e944a541718d0e 0x98e1ee826284c3 0xc2036c24d00d9 0x151456b424d8f2a) (w 0x57409181e700f6 0x1c2a091c94900aa 0x264a0aec82905da 0x33a437642738526))) (q (q (w 0x2b4a145ca1b05e2 0x1d62158c03100de 0x35c0af42398472 0x6de5eb81b682bf) (w 0x17c1f880e903c5 0x1e3c43686251202 0x11c412041e38966 0x2a640b0829e8483)) (q (w 0x2a6054803082c3 0x14d214fc331178d 0x26dc6718b07031a 0x240068010831b) (w 0x3607b8d6e8013 0x1092008cd4d10a9 0x1d401840f78f46 0xa9e153803080eb)))))) (q (q (q (q (q (w 0xc211dc23b0061 0xbc018406b80d6 0x2b3459d82b0805f 0x21fa158c1b113ee) (w 0x2bf2165c7e3004e 0x2b401881a70f2a 0x43c09c887f067a 0x2ebc0d287350fc6)) (q (w 0x416587fb1702 0x73c5b840ad89a6 0x73e49d8030834b 0x167c3238a8103b1) (w 0x41e26c81070d26 0x29ea0d3c1a70061 0xfac4f541d9895a 0x5600a8a6085a3))) (q (q (w 0xb5636487890d7d 0xc216cc1f50061 0x22740fa42db9aa2 0x8a20fac0310a26) (w 0x1e9411142298596 0x2102170c0310447 0x9fc07942e79166 0x26007800881e7)) (q (w 0x33a409082f30292 0x37c3f4400f830a 0xbac06840df8f66 0x9f40c140d181da) (w 0xd5413c807e8293 0x44c414407f86ae 0x654401427d96e2 0x2bda13fc6f90bc2)))) (q (q (q (w 0x1f3a174c40303e2 0x21b4124885f01a2 0x13244bb40d19116 0x44c13e88828493) (w 0x81c4bb807884fb 0x9bc08f42f1830a 0x71e0e383be823f 0x174a028c1cb00a1)) (q (w 0x22ac4c78be514e2 0x149c1aa864f0ca2 0x55e0ab815885eb 0x195417182f70f65) (w 0x8f460c81130d26 0x566148890d0fc6 0x1f6c264815705d1 0x56648687e302b2))) (q (q (w 0x24cc17b8ae30f65 0x306448381130d12 0x129c14884d3047a 0x90a174c7d90946) (w 0xbd43288321131e 0x9e417b80ff06b2 0x16b414880330dbe 0xce48684c9021a)) (q (w 0x13c23281c71719 0xbdc3d980ff01da 0x1f6c26480331832 0x129c0ac813305d2) (w 0x4ac48687d90946 0x85c4ef40338522 0x8f417b82c70b9a 0xcc2f7830f061a))))) (q (q (q (q (w 0x13e482861c8067 0x193444d818b02d5 0x692099c7b305c6 0x11c423a898f1202) (w 0x31ec35786510ca6 0xeaa0acc3f50a4e 0x2a8c1ac418b8802 0x22ac32682af0872)) (q (w 0x3b4310889b017e 0x8f460c88f31272 0x3fc09987e50a4e 0x1f843f182f70f66) (w 0x1f743b487e90fd6 0x4ce019812f021a 0x1564475839f03a1 0x71e11e85cc834b))) (q (q (w 0x2fa121c2d50ba5 0x342c10b81c71446 0xcc09985ef05ee 0x3da019cd45011e) (w 0x1faa047c03302ce 0x3de36f8705039a 0x4ce69082a31a0d 0x6540b3800b011e)) (q (w 0xc2019c0330322 0xcc6a2408f8f36 0x1f520c8c2590067 0x94416b419584be) (w 0x13607889c9009a 0x3c636981c50515 0xa1c13d81210011 0x260c283690502)))) (q (q (q (w 0x1cc636840d0141 0x33a450d83b28143 0x63c0c487050e4a 0x2b442b4121830a) (w 0xfa444687aa815b 0x7166748772831f 0x7f40418a6518b5 0x30642e686e90466)) (q (w 0x149c1a3823d157e 0x2384486812b0522 0x96408687a50b5a 0x1e9417382c70bde) (w 0x10040818d208107 0x22fc1c283eb1036 0x30642e68233151e 0x9643d288e1047a))) (q (q (w 0x17bc04187bd1082 0xbca041c0310f4a 0xbf405740f181e2 0x2451283470542) (w 0x261438185074a 0x65c0c980f110a2 0x40e086822302ce 0x2b9c004800f1255)) (q (w 0x4340b382230206 0x20c2f785e30062 0x1cc1f0400f8596 0xd1c08b4083881e) (w 0xb2c486812b0207 0x1e942e641c7801e 0xfac26b41fd847a 0x243414885590b06))))))) (q (q (q (q (q (q (w 0x7f40b5889b0d12 0xa2411e8c19038e 0xc400782cb0bde 0xd34131871a838f) (w 0x3c41b38a250012 0x4340b382890aba 0x3c16585e304b2 0x71c0c98197030a)) (q (w 0x3062004c031084a 0x1ecc076800f847a 0xbf457b40f18f4a 0xd1c3828a631436) (w 0x8f460c80df03f6 0x1e940b387d9121a 0x88c00482590fb6 0x2601882cb021a))) (q (q (w 0x14c68b8a1b0259 0x7a2029c90d068e 0xbb411b85d3094e 0x243414187051a4e) (w 0x1ecc11e8c190fb2 0x9643f485270f4a 0x4343f280f10fc2 0x8bc06440df8012)) (q (w 0x349c0b3c2ed01e3 0x65e60c87e90e0a 0x33a448680d30259 0x30641c3819703a6) (w 0x1f840048223047a 0x9643d287b3021a 0x37c3ea8031038f 0x1f9412c87e90a4e)))) (q (q (q (w 0x90a06fc10d0fc2 0x11bc00741d385da 0x241418d0703a6 0x24343d28d0b03fa) (w 0xa4429380df0bde 0x3e470810d0b5a 0x1e9426481f1006d 0x34840e68d06806f)) (q (w 0x4ac498866908de 0x8f460c8387006e 0x2434148800f1a36 0x17bc0fe85ad11c2) (w 0x2408680df04b2 0x106414a83cc801f 0x4b41ae820e81bf 0x1040ab80f918ce))) (q (q (w 0x102c685890d0ab2 0x96400780090f4a 0x33c4107812c81f3 0x156402081df02ae) (w 0x1e9407c8d0b121a 0x3e12c800f0012 0x71a07cc1210dbd 0x1f843ea87e90a4e)) (q (w 0x1cb2090c259021a 0x48468385ef030e 0x3c0c280a1039a 0x2412c890d006e) (w 0x3e40c483ac8143 0xdc00780a11a42 0xc40048259121a 0x21e407e40a191c2))))) (q (q (q (q (w 0x3e655c811503a2 0x28448680fd8ab2 0x3c0c28009021a 0xa92004c7e304b2) (w 0x15ec0548a25044a 0x3e039828704da 0x83c16080e50245 0xd1c081830502c2)) (q (w 0x2dac147802b1532 0x984569814515f6 0x35c11180050302 0x4343d288fb0102) (w 0x286018807384b2 0x35e06b80050da1 0x51446380531a0d 0x2f1412380bd049e))) (q (q (w 0x3c0308071119e 0x8f460c829113e6 0x245be87e3021a 0x4342d685270142) (w 0xa440048b7d0fc6 0x186207820480a7 0x2e0c08d8a8919e1 0x184039804d02e6)) (q (w 0x2df402988e10082 0x14e48680090fc6 0xb9402481af06f5 0x12601888fb02be) (w 0x14e3d280531a15 0xc2030c06f0d31 0x1cf4018406f800a 0xa2459f836880e3)))) (q (q (q (w 0x4c41b340738f4a 0x2861448073144a 0x245be40bd8062 0x40e674877c81cb) (w 0x18208dc9f50389 0x57446386e50406 0x149c111811b0e16 0xc441288291042)) (q (w 0x426084823d1832 0x155c0d0877900b9 0x306423483870b92 0x16b41fa8527047a) (w 0x4bc072810911c2 0x1e8202ec29100a6 0x59a081c9f50206 0xe1c08187110a7e))) (q (q (w 0x22842f1823d1832 0x2b9c42a881d10ba 0x14c02e87db10b2 0x127a02ec10d04b2) (w 0x5cc5c18cf10526 0x2982081c55903be 0x14e412d83eb01ce 0x110c23480bd04e6)) (q (w 0x96408680e50f22 0x174081823d1832 0x1740818ae700a6 0x342a029c7e300a6) (w 0x14e029805d8f4a 0x14c00481b916f9 0x1fa410887e0817b 0x341a081c7050dbe)))))) (q (q (q (q (q (w 0x17bc42785ad09fe 0x14c0de823f0206 0x2f605e80e5021a 0x2f411f84011a41) (w 0x96402980e5037a 0x16c5cc40bd884a 0x674094823080b7 0xd046338cf5167a)) (q (w 0x13602681170512 0x40e1488a6d1a0d 0x4263828a6d0fd1 0x2cf401880810339) (w 0x7cc1ae8341138a 0x1340b989d31706 0x2f402080770ab2 0x243402980e5037a))) (q (q (w 0x23ea026c2cb021a 0xc4029c0d707aa 0x7043d2803700ef 0xef40db408181ca) (w 0xc43d2893d000a 0x34c0e08a2f17de 0x13a40b98484817b 0x9bc13381c30abe)) (q (w 0x2040e080bd0926 0x34e02680bd81ca 0x149c49986bf0205 0xa441c3846f0192) (w 0x306411f8d1b1a0e 0x20406985ad0207 0x9643f1804d047a 0x45e0048b8a81a7)))) (q (q (q (w 0x15411a833f18b9 0x1f44df8b6b051e 0x88c002894d00a6 0x7043d2800f01ae) (w 0x34c486400f8062 0x102c58c8c6680a7 0x2c1c678820e80ab 0x2402a81df02ae)) (q (w 0x3e2020c5590082 0x1062ac80410382 0x15602680530fc6 0x11240a5407d822e) (w 0xae403d8abb026e 0x9ac112899f04da 0xf341b48367082a 0x1cc0508223000a))) (q (q (w 0x70406f87a50512 0x13403e80058062 0x9643f1805500a6 0x156004805a80a7) (w 0x1260e087a50091 0xc202dc02b0301 0x2bec01840739336 0x1f65a9803080f7)) (q (w 0xc2050cca30061 0x259c01840d38c62 0x3e64ac803081bf 0xc208bc2a50061) (w 0x18c018411b857e 0x4865e3803080c7 0xc204ac0950061 0x2ec01841239a92))))) (q (q (q (q (w 0x4a611080308177 0xc2075c0eb0061 0x1b401840898112 0x4ae1dd803080db) (w 0xc2098c32b0061 0x49c0184137865e 0x11e0238030824f 0xc201ec03d0061)) (q (w 0x3cc01840298052 0x52e0cf803081e7 0xc200bc0170061 0x2be401841578306) (w 0x57e14f803082bb 0xc2041c0830061 0x35c018406180c2 0x5860c7803081af))) (q (q (w 0x272018c1490061 0xd1c0a2409d847a 0x52607c812b02a2 0x341c05589f50259) (w 0x5242128d210352 0x6143d2806f05c2 0x45a026c0e5009a 0x2a40a28225067e)) (q (w 0x4ac030835b02a2 0x1e9403782e101f2 0x136026890c80c3 0x614448807b0bb1) (w 0x43402687e28153 0x434029404d80ba 0x23402a808081f3 0x2e2c07c8185009a)))) (q (q (q (w 0x3c02640098012 0x2402680490012 0x2f402640098fc6 0x1ccc0cd8712801f) (w 0x18400781030dde 0x39401b81c10012 0x24340268053047a 0x2402080048013)) (q (w 0x96408680e5009a 0x2df2002c05d0fc6 0x422004c0050066 0x344e58c0d116e) (w 0x292006c7db0562 0xfac64981b100ce 0x136426b82711396 0x1b1c32a890106b2))) (q (q (w 0x1143eb8c790d92 0x1f6c0c586df001a 0x1416480ff0fa2 0x87c3f087e90a4e) (w 0x1ec06b400d8012 0x140068185012e 0x363f280090592 0x602007c0051a89)) (q (w 0x191c0d882cf01b6 0xc2c69086c90e5a 0x1abc0c58c790646 0x11a42f782eb0a4e) (w 0x8f402285ad1096 0xb24007800d0bde 0x362128009043e 0x61406b807b04e9))))))))) (q (q (q (q (q (q (q (q (w 0x241648005001a 0x3bc4f3400d8522 0x1b7c1ad8d6f1646 0x149c106818b0e0a) (w 0x3482019c7e1032a 0x341c0c589f11ade 0x346c2d68c610a4e 0x3c17580330bde)) (q (w 0x2400682c900de 0x1c445ca80f08067 0xcc2124037905e 0x1d44f3403391c2) (w 0x3bc6b780568083 0x6ac18d807b0082 0x4d2024c185000a 0x244c077817d1ade))) (q (q (w 0x22841c3803700f6 0x12442a8859103a 0x8f404e800f05d6 0x340028033030a) (w 0xa4400482c900de 0xce0d28164801b 0x3c25681a30849 0x7bc071832113a6)) (q (w 0x156401982990812 0x24006823d008a 0x56c63340338592 0x11a400a83eb07ee) (w 0x1fe43fa87ef05be 0x5600287d10eda 0x109423482d109ad 0xbac17186531202)))) (q (q (q (w 0x1142ac8033002a 0xb24097800d047a 0x334c2f98040802b 0x6ac18d813700f6) (w 0x540078425030a 0x24006806f000a 0x3648682910592 0x97200ac5f3019d)) (q (w 0xac1f98a390a92 0xf5c0b180c704d2 0xce0da80d7043e 0x13a445781f309a1) (w 0x9e409940378816 0x149c53d80c90c26 0x16b410b8045070e 0x8f468d88e11a8a))) (q (q (w 0x1324019846507d6 0xb2400283d702c6 0x324237822e8083 0x174c11e8d268093) (w 0x9e41ac864f1156 0x1f843f286df0a4e 0x149c23786ae809b 0x17bc35288e11a0e)) (q (w 0x13411e80450b5a 0xb2415e8077037e 0xbac00680090082 0x21c07b404d801e) (w 0x1141c38197020a 0x1f943ea8527047a 0xbac2f882c90fc2 0xaec6218d2080a7))))) (q (q (q (q (w 0x1abc3288465131e 0x1cb429383230e3e 0xbac0208d1b11c2 0x3c02680530bde) (w 0x1062d68009001a 0x11bc026c23d0089 0xadc4f588f71a0e 0x351410b811504d6)) (q (w 0xb2400280410ab2 0x122020c009001a 0x1044864049870e 0xce01980768083) (w 0x3bc04c80590301 0x1ec6908bbb04f2 0xe1c0248d07039a 0x346c2d682eb0a4e))) (q (q (w 0x1bc04e800f11c2 0x2402081850066 0x61407e82c9001a 0xa44486800d0082) (w 0x6ec03d400d84b2 0xce6888082801f 0x112006c10d0019 0x72c124404184fa)) (q (w 0x1d400a877080a7 0x1f8a00ac35b030a 0x34441e6400d801a 0x5e40e440558832) (w 0x1765d8899c80af 0x31aa030c1910e81 0x614132807900a6 0x242db806080a7)))) (q (q (q (w 0x62002c00d000a 0x1617b8005001a 0x9c00240098612 0x7b40fa8838801b) (w 0xd443e4823d0eb2 0xacc0024027800a 0x19e19b800480c3 0x1203ac3350009)) (q (w 0x314002407795be 0x20e0a080048103 0x12043c3170009 0x4f4002408d8626) (w 0x26609c8004812f 0x12052c13f0009 0x4ec00240bd8662 0x31e18c8004818b))) (q (q (w 0x12067c31d0009 0xc7c00240db867a 0x396644800481c7 0x12077c10f0009) (w 0xcec00240f18622 0x3e619c800481ef 0x1207ec9630009 0xff400240ff891e)) (q (w 0x24604880048207 0x12082ca9b0009 0x2459741099586 0x1f603e8004821f) (w 0x1208ac3cb0009 0x2c7c002412b990a 0x4ce6028004825b 0x1209acd610009)))))) (q (q (q (q (q (w 0x37c002413799a2 0x4e66a7800481bf 0x1209dc2db0009 0x354c002413d834e) (w 0x5061548004827f 0x120a2cca10009 0x46c00241498a52 0x18e03180048237)) (q (w 0x12090c1210009 0x22c0024095812a 0x54634180048117 0x120adc21b0009) (w 0x327c0024147828e 0x26004803e82c7 0x1201fc0c10009 0x2cc002402f805e))) (q (q (w 0x30616180048167 0x12036c06d0009 0x824002416794b6 0x60e0ff800482f3) (w 0x120c3c3a30009 0x49c002411d823a 0x8e0118004824f 0x12003c0070009)) (q (w 0x1b6c0024047808e 0xf601e80048313 0x12014c0290009 0x5c4002418f9992) (w 0x28e051800482e3 0x120bdc17b0009 0x53400240f381e6 0x52e0a58004829b)))) (q (q (q (w 0x1205ac0b50009 0x42c002403b8076 0x44608880048217 0x120c8c20b0009) (w 0x57c002419585b2 0x160fa800482bf 0x4ac0cbcc1b022d 0x66e68f82188257)) (q (w 0xd5c3da88f30e89 0x27a0cec6550c2e 0x1cfc585870100b2 0x347c58c8271032e) (w 0x67e016899c813f 0x1b220d0c17506fa 0x2dc0768c79002e 0xad417580030a4e))) (q (q (w 0x2dfc11e8cfb02f6 0x3045268cd70452 0x33e403b80e5000e 0x93409e401780ee) (w 0x1dac46980a301b6 0x5c65b41a5801a 0xb3200bc1a500ee 0x79407580f7016e)) (q (w 0x2440c480cf01c6 0x335205bc187002e 0x37405941a58bd6 0xbac3338002834f) (w 0x335c1148b7f047a 0x9e01387fc8007 0x2dc0d3c1a70005 0x38c14e8321008e))))) (q (q (q (q (w 0x36c0a081090ed6 0x5c06780f70312 0x5c03b887e802f 0x7940ba812a816f) (w 0x246048818901c6 0x21fc084c0dd0239 0x5e05b80e3002e 0x2be2c7818d015d)) (q (w 0x1dc043c0870001 0x5d40cf40b7802e 0x31c082808101d6 0x226c25f824a8257) (w 0xe6c0b681390df2 0x22145b9805902ea 0x34165811d024e 0x37412a418d824a))) (q (q (w 0x36c063806104ee 0x164088808b1856 0x6b20cfc12502da 0x65c1cd80e1047a) (w 0x31c06d806701ee 0xfac2e5817681c3 0x5d4016827107ce 0x3bc04080eb0702)) (q (w 0x226c4c7868901c2 0xb601481870c46 0x384077c061032d 0x1b5c480839b0062) (w 0x149c0a8818b0ca6 0x67c3aa81eb0e8a 0x28a2016c029005a 0xc8457086af05d6)))) (q (q (q (w 0x37402280c708d2 0x474276823d0a4e 0x2dc0148027005a 0x2016c017031a) (w 0x5c016812b011a 0x31a016c0b7030e 0x36c1cd803101de 0x236006876b11a6)) (q (w 0x5d41cd813905e5 0x56c05e80ae81c3 0x1ac0d040af82f2 0x1dac46986ff00ea) (w 0x2b82035c12b015e 0x3840cc80af824e 0x1ac046811d16e6 0x5c0c380b7005a))) (q (q (w 0x1ae4e0807c805b 0x132046cc8116e1 0x2dc43f740b7832a 0xc8406d8c7b19ce) (w 0x12c09f83bc817b 0xa142aa81030c02 0x484063827101b2 0x263c3268689017a)) (q (w 0x1dc05b86231136 0x31a025c00d00d6 0xc40a3870100c2 0x1dc02c80a70116) (w 0x5b42508c4c814f 0x1ef43dc80a70a56 0x1ac092804b174e 0xc8413881208097))))))) (q (q (q (q (q (q (w 0x1d1429381590c26 0x1d243aa8d0103d6 0x150402587410ea2 0x12e00680270be2) (w 0x3b41cc84af04a5 0xb4c28884db09ba 0x18445048689053a 0x226c24c80c7078a)) (q (w 0x80c0a382710c42 0x22c0b180b707ea 0x2004414884f022a 0x1d7401e88750f9a) (w 0x34013804b10d2 0x12e03584ef00ee 0x8f425f86890081 0x34cc0b6815f1136))) (q (q (w 0xb840938bd700b2 0x1ac03b812502f2 0xbac344808c8083 0x23cc002889b0a6e) (w 0x104570823d008a 0x12c4428b731452 0x1060168017024a 0xa7417589390089)) (q (w 0x8a466b8b7f047a 0x104025ccf90002 0x13a020c017024a 0xf4421786790942) (w 0xfd41c3802f01da 0x8e45a088d308d2 0x2740ee801119aa 0xe2c0558bd68023)))) (q (q (q (w 0x1ac170819302f2 0x341658b7300ee 0x1040c2801f0022 0x112008c017005a) (w 0x8f44a287f5000a 0x13dc08e401f801a 0x87400f87be805b 0x14d200fc841196e)) (q (w 0xc404580c700c2 0x36c0aa8cb700ee 0x343b588d3026e 0x1d3c420801f043a) (w 0x4612c80170022 0x5e5e480230271 0x5bc09280590321 0x4c1c8401f82d6))) (q (q (w 0x2540a48bd7032e 0x4e03b89c90ab2 0x12fc2e683eb02d1 0x57c11e858500b2) (w 0x1dc58c812705ba 0xbac002804c805f 0x1ef401780058fe6 0x24409280f30026)) (q (w 0x5a2017c077030e 0x12fc02283eb01da 0x57c11e858500b2 0x1dc58c812705ba) (w 0x8f406880448083 0x17843e780411006 0x4bc048802f024a 0x440798013030e))))) (q (q (q (q (w 0x4c5b980770052 0x323c12c801101e6 0xbe00880f30026 0x61408d82a711a5) (w 0xbe03b8011005e 0x3740ea85330289 0x1dc4e48559012a 0x37403181448083)) (q (w 0x161401280b30126 0x49c08d82dd05f6 0x10403b8b1900e2 0x3a412084d8804b) (w 0x17c1f883ed03c6 0x194c44d8901003e 0x200c17581510c9a 0x2144436882b1116))) (q (q (w 0x213a026c7cf0f1e 0x1342f087bd000a 0xbc012804116e6 0x9640208c8f0022) (w 0x60a002c011005e 0x23c03e81550272 0x143b588d30476 0x4403b802f004a)) (q (w 0x5d41c68296800b 0xbe06d80a30402 0xbc040819b0281 0x3cc0c380010182) (w 0x3142017c011000a 0x193414e80eb0c82 0xbac09d80c7020a 0x14017887e809b)))) (q (q (q (w 0xf440ec8106805f 0x3d4076846905d6 0x335c4118cfb19f2 0x8f402280010452) (w 0x21fc002802f16fe 0x9640028cb7000a 0x2b40a581a4805f 0x44002802f030a)) (q (w 0x8f407d400585ee 0x1cc02d805c8023 0xbe11e821f030e 0x1bc0c1835f0321) (w 0x16e1758150809f 0x340bb80f30025 0x87c036816507d6 0x263c02d80af00de))) (q (q (w 0x2354349868d0caa 0xe041388019047a 0x854014804f014a 0x326c0118c1b0142) (w 0x1b40b283eb00ee 0x16e002806f043e 0x17c423b804d0169 0x306c02d8841043a)) (q (w 0x1400c821f0052 0xa34300404d80ee 0x3645eb856108f6 0x16e0a380c700c2) (w 0x1a4c17586550275 0x1dc63f811315c2 0x16c25c8127191e 0x1ac0f3835f0116)))))) (q (q (q (q (q (w 0x2640528381009a 0x6403b806f009e 0x136002823d008a 0x17401580870725) (w 0x87c0c380730262 0x17e0268005047a 0x37a004c0090191 0x5340408321048a)) (q (w 0x2a7a031c29d0252 0xd6446d844103b6 0x19543238933112e 0x1a2419483270a02) (w 0x44c0d180c30d26 0x8a41758001053a 0x1c62348cfb070e 0x1de4058868911a9))) (q (q (w 0x32c425a84bb07ee 0x6c591807b00e2 0x18c04c8083007e 0xe1c23480091abe) (w 0x208c67d8cf905d6 0x114000822919ae 0x13402f8011047a 0x32dc002800d0be2)) (q (w 0x26026887f009a 0x5fc03d8171021d 0x340c7801500ca 0x13c43f4011830a) (w 0x5600280090022 0xbe017802301ad 0x60443f80230221 0x20c05280a906b6)))) (q (q (q (w 0x440c280150132 0x60200ac0050012 0x323a017c21f005e 0x140048011002a) (w 0xac02e400585ee 0x61c1c9819100e6 0x12004c23d043e 0xb745fb400584b2)) (q (w 0x5603081328023 0x19042cf86bf17c9 0x3c4175869b1692 0x293466b8045053a) (w 0x33e4000822919f6 0x39403b823d16fe 0x48a015c07710fe 0x5ec14e8ae900b2))) (q (q (w 0x41148cd705d6 0x11403b8cf9000e 0x5415a8b7f047a 0x21fc01580e500ee) (w 0x271c048400780ee 0x3dc13b80dd0166 0x64406780e30312 0x5600380e30212)) (q (w 0xa015c1870121 0x38c14e8047002a 0xe00380cf0642 0xc04481a705f5) (w 0x33c14e83210056 0x1c023818901c6 0x1640b681f88007 0x89c64b4007832e))))) (q (q (q (q (w 0x11bc2e94015845a 0x5408f87070752 0x2e403f87f90a4e 0x50c5e483430736) (w 0x36c07b82ab032e 0x61c001832100ce 0x1dc61c800d0052 0x22ac002823d008a)) (q (w 0x11e44d864d0c42 0x50c08084c902cd 0x1aba026c105018e 0x1d1408f852705f2) (w 0x5405c87550456 0x1c5e4819f0686 0x36c07b80470556 0x114026832100ce))) (q (q (w 0x3411e8c39004e 0x61c0018125000a 0x352003c0770052 0x45c01a83b904de) (w 0x10440f08021019a 0x306c0b08115024e 0x5b402c802d0222 0x1dc0928005003e)) (q (w 0xc003811d002e 0x34cc1554015830e 0xe741a7401782f2 0xe6c12b810b002e) (w 0x80c08a8c970142 0x13b444285270a22 0xc00a86211412 0x47427780770052)))) (q (q (q (w 0x3740634015800e 0x1c08e8077002a 0xe2003c00716e6 0x9bc08f89fd16ba) (w 0x30ac01b8bc903ae 0x4b40638075058a 0x2c6404f8d1f00c2 0x4c61d80330022)) (q (w 0x1dc014800701e6 0x61c0018125000a 0xc092804a800f 0x24a43da4007800e) (w 0x460f083a9017e 0x4e01884fd04ed 0xd5c40082df0135 0x56022819d0d46))) (q (q (w 0x1d143af852706a5 0x1d543ae82ef0456 0x1d5417a8744802f 0x325c2fb82030022) (w 0x73427e81030752 0xf40218085077a 0x36c0a38c2b0116 0x5cc06381c30642)) (q (w 0x3411e802701ba 0x1ac03b8125000a 0xe02008c0070006 0x2f5c05d8d330366) (w 0x49c1708179026a 0xd3a00fc077000a 0xe0417d80c503ee 0xa603b81570242)))))))) (q (q (q (q (q (w 0x24e437c82130a6d 0x31c14e80610026 0x193427680150642 0x654311889b120a) (w 0x9c4013804500ee 0x7c0148a2916e6 0x1ac2778011047a 0x460038003024a)) (q (w 0x5600e80210229 0x1d46158bcd0221 0x31c6888d1f17ae 0x10401280dd0052) (w 0x1dc00880f300d6 0x49402580070006 0x271c03e40038006 0x6440a2802b01ba))) (q (q (w 0x34029400780ee 0xdc1038078801b 0x340c280330236 0x2f5a008c0050006) (w 0xb840bc8135039e 0x130c178401d80ee 0x2c09c8175019a 0x34008811d003a)) (q (w 0xc11e8185000a 0x13f403c400d800e 0x61402d803b0023 0x4200fc00b00ee) (w 0x3e409a8bd70232 0x460c28075029e 0x2741bc827f002d 0x224156806b09de)))) (q (q (q (w 0x4406380610026 0x541c08271003e 0x4e406280970046 0x34035801d0016) (w 0x6140028077000e 0x15c03c40078006 0x1e2006c18500aa 0x61401d80db00a2)) (q (w 0xb2c005800d10fe 0x9640038003000a 0x4745c980c68007 0x102c14d80ff0822) (w 0x22c0b1816502a6 0x87c03b806d022a 0x4c2003c1bf0382 0xbc0048007010e))) (q (q (w 0x1e0018005030e 0xe2c073892515c1 0x23a4598820300b6 0x8c13881150116) (w 0x2940f3838106be 0x1bc00c804f00fa 0x8f4022800500ee 0x357a004c0070006)) (q (w 0xbac29380630092 0x33ec4118a4d19ae 0x11467c80010452 0x1c0048003047a) (w 0x361af81228017 0x357a008c14d027a 0xa741758ca900c6 0xc8467c80010452))))) (q (q (q (w 0x11400580190022 0x2e0048003047a 0x6ec03d80cb01f9 0xc0528083000a) (w 0x1240078d5e8023 0x293466b82eb0a4e 0x8a467d8823007e 0x8f4022800519f2)) (q (w 0x2c0418009000e 0x3413b40058006 0x3cc000803f0182 0x240058083000a) (w 0x51400040058006 0x5f40bf835f1582 0x140c2800301a6 0x79c011815c8003))) (q (q (w 0x294008800780fa 0x614000802f0106 0x6a004c003000a 0x1c004822900d2) (w 0x26404180a5005e 0xc00281850002 0x8682f704b2 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h23 h59 h61 h95 h97 h109 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2444068 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R Z916 u66 66) 82),Z2031,(R Z3228 u125 125)⟩,⟨⟨Z346,Z4162,Z346,Z346⟩,Z1213,Z2253,Z3733⟩,⟨Z562,Z1439,(R u34 (R u18 Z2561 18) 34),(R Z3922 u23 23)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z2063,Z3463⟩,⟨Z402,Z1262,(R u61 Z2284 61),Z3791⟩,⟨Z616,Z1500,(R u123 Z2640 123),(R Z3943 u23 23)⟩,⟨Z791,(R u98 Z1836 98),Z2977,(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4124 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1064,(R u98 Z2148 98),Z3572⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),Z2367,Z3860⟩,⟨Z658,Z1539,Z2700,Z3964⟩,⟨Z813,Z1905,(R u127 (R u123 Z3062 123) 127),Z4042⟩⟩,⟨⟨⟨Z318,Z4143,Z318,Z318⟩,Z1158,(R (R Z2195 u47 47) u59 59),Z3641⟩,⟨Z518,Z1394,Z2476,Z3903⟩,⟨Z720,(R Z1653 u95 95),Z2788,(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,(R u63 (R u61 Z3127 61) 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4083 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z2043,Z3324⟩,⟨⟨Z382,Z4166,Z382,Z382⟩,Z1217,Z2258,Z3758⟩,⟨Z590,Z1447,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z779,Z1768,(R u61 Z2918 61),Z4012⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1000 82),Z2076,Z3488⟩,⟨(R u1 Z411 1),Z1280,(R u61 Z2296 61),Z3823⟩,⟨Z620,Z1514,Z2653,Z3947⟩,⟨Z795,(R u98 Z1840 98),Z2998,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4128 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,(R u98 Z2158 98),Z3602⟩,⟨Z460,Z1341,Z2371,Z3864⟩,⟨Z671,Z1545,Z2736,Z3969⟩,⟨Z817,(R u98 Z1936 98),Z3086,Z4046⟩⟩,⟨⟨⟨Z331,Z4149,Z331,Z331⟩,(R (R Z1177 u95 95) u119 119),Z2229,Z3680⟩,⟨Z524,Z1400,(R (R Z2485 u111 111) u128 128),(R Z3908 u109 109)⟩,⟨(R Z746 u47 47),(R (R Z1657 u95 95) u128 128),Z2802,Z3985⟩,⟨(R u18 Z891 18),(R (R Z2010 u111 111) u119 119),(R u63 (R u61 Z3137 61) 63),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4095,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,Z2051,Z3333⟩,⟨Z387,Z1225,Z2266,Z3763⟩,⟨Z599,Z1478,(R (R Z2616 u55 55) u59 59),Z3931⟩,⟨Z783,(R Z1796 u97 97),(R u123 Z2942 123),Z4016⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,(R u82 Z1010 82),(R (R Z2112 u97 97) u109 109),Z3496⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2331,Z3830⟩,⟨Z633,Z1529,Z2680,Z3954⟩,⟨Z805,Z1854,(R u127 (R u123 Z3045 123) 127),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z287,(R Z4132 u109 109),Z287,Z287⟩,(R u82 Z1103 82),Z2166,Z3617⟩,⟨Z491,(R (R Z1366 u31 31) u59 59),(R Z2380 u109 109),Z3881⟩,⟨Z704,Z1606,(R (R Z2750 u119 119) u125 125),Z3973⟩,⟨Z821,(R u98 Z1944 98),(R (R Z3094 u59 59) u64 64),Z4050⟩⟩,⟨⟨⟨Z335,Z4153,Z335,Z335⟩,Z1182,Z2235,Z3688⟩,⟨Z541,Z1421,Z2513,Z3913⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3991⟩,⟨(R u82 Z902 82),Z2016,Z3177,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,Z2057,Z3434⟩,⟨Z396,Z1232,Z2271,Z3774⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),Z2624,Z3938⟩,⟨Z787,(R u34 Z1813 34),(R u123 Z2953 123),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4120,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,(R u34 Z2131 34),Z3553⟩,⟨(R u65 Z437 65),(R u82 Z1319 82),Z2339,Z3848⟩,⟨Z647,Z1534,Z2694,Z3959⟩,⟨Z809,Z1881,(R u127 (R u123 Z3055 123) 127),Z4038⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,(R u82 Z1115 82),Z2179,Z3632⟩,⟨(R Z510 u66 66),Z1381,(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨Z716,(R (R Z1631 u31 31) u64 64),Z2781,Z3977⟩,⟨Z825,(R (R Z1979 u47 47) u55 55),Z3112,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z342,Z4158,Z342,Z342⟩,Z1202,Z2242,Z3721⟩,⟨Z550,Z1432,(R Z2539 u97 97),Z3917⟩,⟨(R Z771 u95 95),(R u98 Z1736 98),Z2898,(R Z3997 u109 109)⟩,⟨(R u82 Z909 82),Z2021,(R (R Z3224 u125 125) u128 128),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4078,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,Z2039,(R Z3229 u128 128)⟩,⟨⟨Z347,Z4163,Z347,Z347⟩,Z1214,Z2254,Z3735⟩,⟨Z564,Z1442,(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2909 u119 119) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z997 82),Z2064,Z3464⟩,⟨Z403,Z1268,(R u61 Z2286 61),Z3792⟩,⟨Z617,Z1503,(R Z2643 u119 119),Z3944⟩,⟨Z792,(R u98 Z1837 98),Z2990,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4125 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1065,(R u98 Z2151 98),Z3575⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2368,Z3861⟩,⟨(R Z666 u109 109),Z1540,(R u61 Z2705 61),Z3965⟩,⟨Z814,(R u34 Z1916 34),(R u127 (R u123 Z3063 123) 127),Z4043⟩⟩,⟨⟨⟨Z328,Z4144,Z328,Z328⟩,Z1161,(R (R Z2196 u47 47) u59 59),Z3642⟩,⟨Z519,Z1395,Z2479,Z3904⟩,⟨Z721,(R (R Z1654 u95 95) u128 128),Z2793,(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u61 Z3128 61) 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4085,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,Z2045,Z3325⟩,⟨⟨Z383,Z4167,Z383,Z383⟩,Z1218,Z2261,Z3760⟩,⟨Z593,(R u61 Z1454 61),Z2594,Z3928⟩,⟨Z780,Z1769,(R u61 Z2919 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1007 82),Z2077,Z3489⟩,⟨(R u1 Z414 1),Z1282,(R Z2298 u47 47),Z3826⟩,⟨Z621,Z1525,Z2655,Z3950⟩,⟨Z796,(R u98 Z1841 98),Z3004,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4129 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u98 Z2160 98),Z3613⟩,⟨Z472,Z1349,Z2374,Z3866⟩,⟨Z700,Z1546,Z2745,Z3970⟩,⟨Z818,(R u98 Z1937 98),Z3091,Z4047⟩⟩,⟨⟨⟨Z332,Z4150,Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),Z2230,Z3683⟩,⟨Z529,Z1401,(R (R Z2486 u111 111) u128 128),Z3909⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2804,Z3986⟩,⟨(R u18 Z894 18),Z2011,(R u63 (R u61 Z3138 61) 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,Z962,Z2052,Z3335⟩,⟨Z388,Z1226,Z2267,Z3764⟩,⟨Z602,Z1479,(R (R Z2619 u55 55) u59 59),Z3934⟩,⟨Z784,Z1799,Z2946,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z184,Z4117,Z184,Z184⟩,(R u82 Z1011 82),Z2117,Z3500⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),Z2332,Z3831⟩,⟨Z634,Z1530,Z2690,Z3955⟩,⟨Z806,Z1866,(R u127 (R u123 Z3049 123) 127),Z4034⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,(R u82 Z1107 82),Z2170,Z3618⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),Z2435,Z3895⟩,⟨Z705,(R (R Z1628 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3974⟩,⟨Z822,(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),Z4051⟩⟩,⟨⟨⟨Z336,Z4155,Z336,Z336⟩,Z1197,Z2236,Z3706⟩,⟨Z543,Z1425,Z2525,Z3914⟩,⟨Z752,(R u34 Z1723 34),(R (R Z2881 u55 55) u64 64),Z3994⟩,⟨(R u82 Z903 82),Z2017,Z3195,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4104 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z2058,Z3439⟩,⟨Z399,Z1234,Z2273,Z3784⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),Z2630,Z3939⟩,⟨Z788,(R u98 Z1826 98),(R u123 Z2954 123),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R u34 Z2135 34),Z3559⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),Z2342,Z3849⟩,⟨Z650,Z1535,Z2696,Z3960⟩,⟨Z810,Z1894,(R u127 (R u123 Z3056 123) 127),Z4039⟩⟩,⟨⟨⟨Z302,Z4138,Z302,Z302⟩,(R u82 Z1119 82),Z2185,Z3633⟩,⟨Z512,(R u123 Z1382 123),(R (R Z2459 u47 47) u64 64),(R Z3900 u23 23)⟩,⟨Z717,(R Z1632 u64 64),Z2782,Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1982 u47 47) u55 55),(R Z3123 u128 128),Z4056⟩⟩,⟨⟨⟨Z343,Z4159,Z343,Z343⟩,Z1210,Z2247,Z3722⟩,⟨Z551,Z1433,(R u34 (R u18 Z2551 18) 34),Z3918⟩,⟨(R Z772 u111 111),(R u98 Z1737 98),Z2901,(R Z3998 u109 109)⟩,⟨(R u82 Z910 82),Z2025,(R (R Z3225 u125 125) u128 128),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z938 u23 23),Z2040,Z3317⟩,⟨⟨Z348,Z4164,Z348,Z348⟩,Z1215,Z2255,Z3741⟩,⟨Z565,Z1443,(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨Z777,Z1746,(R (R Z2910 u119 119) u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z998 82),Z2065,Z3465⟩,⟨Z404,Z1273,(R u61 Z2293 61),Z3813⟩,⟨Z618,Z1504,Z2647,Z3945⟩,⟨Z793,(R u98 Z1838 98),Z2992,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4126 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,(R u98 Z2154 98),Z3578⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2369,Z3862⟩,⟨(R Z669 u109 109),Z1541,Z2732,Z3966⟩,⟨Z815,(R u34 Z1922 34),(R u123 Z3068 123),Z4044⟩⟩,⟨⟨⟨Z329,Z4147,Z329,Z329⟩,Z1167,Z2223,Z3649⟩,⟨Z521,Z1398,(R (R Z2482 u111 111) u128 128),Z3906⟩,⟨Z723,(R (R Z1655 u95 95) u128 128),Z2794,Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2008 u111 111) u119 119),(R u63 (R u61 Z3135 61) 63),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4091,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,Z2046,Z3327⟩,⟨Z385,Z1222,Z2262,Z3761⟩,⟨Z594,(R u61 Z1457 61),Z2604,Z3929⟩,⟨Z781,Z1779,(R u123 Z2940 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4114 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),Z2089,Z3493⟩,⟨(R u1 Z415 1),Z1285,Z2329,Z3828⟩,⟨Z622,Z1527,Z2678,(R Z3951 u109 109)⟩,⟨Z797,Z1850,Z3013,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4130 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3614⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),Z2375,Z3868⟩,⟨Z701,Z1551,(R (R Z2747 u119 119) u125 125),(R Z3971 u109 109)⟩,⟨Z819,(R u98 Z1942 98),(R (R Z3092 u59 59) u64 64),Z4048⟩⟩,⟨⟨⟨Z333,Z4151,Z333,Z333⟩,(R (R Z1180 u95 95) u119 119),Z2231,Z3684⟩,⟨Z531,Z1404,(R Z2487 u128 128),Z3911⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2805,Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,(R u63 (R u61 Z3139 61) 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4099,(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,Z2054,Z3337⟩,⟨Z391,Z1228,Z2268,Z3765⟩,⟨Z603,Z1481,(R (R Z2620 u55 55) u59 59),Z3935⟩,⟨Z785,(R u34 Z1810 34),Z2947,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,Z1021,(R u34 Z2119 34),Z3505⟩,⟨(R u1 Z426 1),(R u18 Z1303 18),Z2333,Z3832⟩,⟨Z645,Z1532,Z2691,Z3956⟩,⟨Z807,Z1867,(R u127 (R u123 Z3050 123) 127),Z4035⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),Z2172,Z3619⟩,⟨Z501,Z1369,Z2448,Z3896⟩,⟨Z706,(R (R Z1629 u31 31) u64 64),Z2753,Z3975⟩,⟨Z823,(R u98 Z1949 98),(R u123 Z3101 123),Z4053⟩⟩,⟨⟨⟨Z340,Z4156,Z340,Z340⟩,Z1199,Z2240,Z3716⟩,⟨Z544,Z1426,(R Z2537 u97 97),Z3915⟩,⟨Z755,(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z3995⟩,⟨(R u82 Z906 82),Z2019,Z3221,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4105,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z971 18),Z2059,Z3460⟩,⟨Z400,Z1235,(R u61 Z2282 61),Z3787⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),(R u123 Z2634 123),Z3940⟩,⟨Z789,(R u98 Z1827 98),(R Z2963 u125 125),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u34 Z2137 34),Z3560⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2344,Z3854⟩,⟨Z652,Z1536,Z2697,Z3962⟩,⟨Z811,(R (R Z1900 u97 97) u109 109),(R u127 (R u123 Z3057 123) 127),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z309,Z4139,Z309,Z309⟩,(R u82 Z1120 82),(R (R Z2191 u47 47) u59 59),Z3635⟩,⟨Z513,(R u123 Z1383 123),(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z718,Z1646,Z2783,Z3979⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4057⟩⟩,⟨⟨⟨Z344,Z4160,Z344,Z344⟩,Z1211,Z2250,Z3724⟩,⟨Z555,Z1437,(R u34 (R u18 Z2557 18) 34),Z3919⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1739 98),Z2904,Z4000⟩,⟨(R u82 Z912 82),Z2028,(R (R Z3226 u125 125) u128 128),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z940 u23 23),Z2042,Z3318⟩,⟨⟨Z353,Z4165,Z353,Z353⟩,Z1216,Z2257,Z3756⟩,⟨Z588,Z1444,(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨Z778,Z1763,Z2912,Z4011⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z999 82),Z2068,Z3467⟩,⟨Z405,Z1274,(R u61 Z2295 61),Z3817⟩,⟨Z619,Z1512,Z2652,Z3946⟩,⟨Z794,(R u98 Z1839 98),Z2997,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4127 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1070,(R u98 Z2157 98),Z3579⟩,⟨Z455,(R u82 Z1332 82),Z2370,Z3863⟩,⟨(R Z670 u109 109),Z1542,Z2733,Z3967⟩,⟨Z816,(R u98 Z1932 98),Z3071,Z4045⟩⟩,⟨⟨⟨Z330,Z4148,Z330,Z330⟩,(R Z1176 u95 95),Z2226,Z3670⟩,⟨Z522,Z1399,(R (R Z2484 u111 111) u128 128),Z3907⟩,⟨Z724,(R (R Z1656 u95 95) u128 128),Z2799,Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2009 u111 111) u119 119),(R u63 (R u61 Z3136 61) 63),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z2047,Z3328⟩,⟨Z386,Z1223,Z2265,Z3762⟩,⟨Z595,(R u61 Z1466 61),(R (R Z2615 u55 55) u59 59),(R Z3930 u109 109)⟩,⟨Z782,Z1791,(R u123 Z2941 123),Z4015⟩⟩,⟨⟨⟨Z172,Z4115,Z172,Z172⟩,(R u82 Z1009 82),Z2100,Z3495⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2330,Z3829⟩,⟨Z628,Z1528,Z2679,Z3952⟩,⟨Z804,Z1852,Z3015,(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z275,(R Z4131 u109 109),Z275,Z275⟩,(R u18 Z1094 18),(R u98 Z2163 98),Z3616⟩,⟨Z489,(R (R Z1364 u31 31) u59 59),(R Z2377 u109 109),Z3875⟩,⟨Z703,Z1552,(R (R Z2748 u119 119) u125 125),Z3972⟩,⟨Z820,(R u98 Z1943 98),(R (R Z3093 u59 59) u64 64),Z4049⟩⟩,⟨⟨⟨Z334,Z4152,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),Z2233,Z3686⟩,⟨Z539,Z1413,Z2488,Z3912⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2859,Z3988⟩,⟨(R u82 Z901 82),Z2014,(R u63 (R u61 Z3140 61) 63),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4101,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,Z2055,Z3339⟩,⟨Z395,Z1231,Z2269,Z3773⟩,⟨Z607,Z1490,(R u123 Z2622 123),Z3937⟩,⟨Z786,(R u34 Z1811 34),(R u123 Z2952 123),(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,Z1051,(R u34 Z2125 34),Z3506⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),Z2338,Z3842⟩,⟨Z646,Z1533,Z2692,Z3958⟩,⟨Z808,Z1877,(R u127 (R u123 Z3051 123) 127),Z4036⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4136,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),Z2174,Z3620⟩,⟨(R Z509 u66 66),Z1370,(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨Z714,(R (R Z1630 u31 31) u64 64),Z2778,Z3976⟩,⟨Z824,Z1958,Z3111,Z4054⟩⟩,⟨⟨⟨Z341,Z4157,Z341,Z341⟩,Z1200,Z2241,Z3719⟩,⟨Z545,Z1428,(R Z2538 u97 97),Z3916⟩,⟨Z761,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z3996⟩,⟨(R u82 Z907 82),Z2020,Z3223,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z2060,Z3462⟩,⟨Z401,Z1260,Z2283,Z3789⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z3942⟩,⟨Z790,(R u98 Z1828 98),Z2965,(R (R Z4024 u23 23) u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4123,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1063,(R u98 Z2145 98),Z3561⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),Z2345,Z3858⟩,⟨Z656,Z1538,Z2699,(R Z3963 u23 23)⟩,⟨Z812,(R (R Z1903 u97 97) u109 109),(R u127 (R u123 Z3061 123) 127),Z4041⟩⟩,⟨⟨⟨Z315,Z4140,Z315,Z315⟩,Z1156,(R (R Z2193 u47 47) u59 59),Z3639⟩,⟨Z517,(R Z1388 u95 95),Z2472,Z3902⟩,⟨Z719,Z1649,Z2787,Z3980⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3126 61) 63),Z4058⟩⟩,⟨⟨⟨Z345,Z4161,Z345,Z345⟩,Z1212,Z2252,Z3726⟩,⟨Z556,Z1438,(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1740 98),(R (R Z2906 u119 119) u128 128),Z4005⟩,⟨(R u82 Z914 82),Z2029,(R (R Z3227 u125 125) u128 128),Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
