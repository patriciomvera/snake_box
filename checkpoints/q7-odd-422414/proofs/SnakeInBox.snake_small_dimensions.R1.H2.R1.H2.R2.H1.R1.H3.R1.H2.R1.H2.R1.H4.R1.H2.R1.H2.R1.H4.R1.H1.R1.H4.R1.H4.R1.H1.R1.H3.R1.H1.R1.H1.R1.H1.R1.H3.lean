import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1314556 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055940280416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16174669993) (lf 1794139) (lf 3326211)) (node (lf 113810124955783) (lf 47834058006599) (lf 8265145767599913156766) (lf 3457383)) (node (lf 32437673615371) (lf 1504246261309063238) (lf 59930564976683) (lf 95667980976156)) (node (lf 1482915) (lf 8929188018558074372242) (lf 134156727894226) (lf 138550143057966))) (node (node (node (lf 10134560903) (lf 131957099724906) (lf 10134560903) (lf 10134560903)) (lf 12550824083) (lf 122610245001371) (lf 3178789)) (node (lf 12013723795) (lf 8486466154191170060422) (lf 8634112179769926238370) (lf 3424633)) (node (lf 6862900449933387776138) (lf 53331750412365) (lf 1062978719843958954) (lf 102265185058846)) (node (lf 11745419399) (lf 48934106488855) (lf 139104933028053) (lf 14630469699))) (node (node (lf 2885902347) (lf 66524279119897) (lf 53332555702301) (lf 3342661)) (node (lf 47830433718279) (lf 58829979639883) (lf 131407277777123) (lf 13087408144)) (node (lf 10671579287) (lf 132505178595529) (lf 8855504637150434525356) (lf 11678277678)) (node (lf 129204361732267) (lf 972895731106496662) (lf 16712106200) (lf 123159127523406))) (node (node (lf 918828891648401546) (lf 1663171) (lf 9298167940976811344076) (lf 3490135)) (node (lf 14429642887) (lf 1679437) (lf 66527500755017) (lf 95667712540696)) (node (lf 1286289) (lf 63227757764691) (lf 202317723697256) (lf 16644333688)) (node (lf 1941677) (lf 136904298930391) (lf 8389501021) (lf 136353804124246)))) (node (node (node (node (lf 1597575) (lf 15704342629) (lf 1597575) (lf 1597575)) (lf 1974445) (lf 6107586635) (lf 3514795)) (node (lf 7600842271574581174410) (lf 98531217821732469624815622) (lf 1585320401323098192) (lf 3285391)) (node (lf 102814874558611) (lf 131405666967755) (lf 131407546245323) (lf 119857237147676)) (node (lf 1482925) (lf 7852433491) (lf 2007157) (lf 119859250413626))) (node (node (node (lf 13355835527) (lf 133057014022256) (lf 13355835527) (lf 13355835527)) (lf 8929061900174174208146) (lf 999920078253867162) (lf 3309863)) (node (lf 14161436819) (lf 7047028745) (lf 860261) (lf 3219847)) (node (lf 8043618171440365453450) (lf 62128917192783) (lf 68727060930637) (lf 117658348077086)) (node (lf 8486285992611741450374) (lf 1540278906820018198) (lf 9298276040563618513076) (lf 1876163))) (node (node (lf 13624254603) (lf 3959775259) (lf 123709890977997) (lf 3342667)) (node (lf 10268893331) (lf 129206509478091) (lf 131407277777063) (lf 123154966773776)) (node (lf 14966579351) (lf 123709085556881) (lf 16175194343) (lf 14362632278)) (node (lf 102816082649227) (lf 53332287348821) (lf 1024115) (lf 128656685744206))) (node (node (lf 25840603766799) (lf 11953940565911115726914) (lf 9298154428528259072156) (lf 3318163)) (node (lf 48929945346057) (lf 7315496973) (lf 132506789404841) (lf 113259898847256)) (node (lf 1843353) (lf 63227757748243) (lf 16175194349) (lf 13087653934)) (node (lf 166029410222094) (lf 136903762043033) (lf 16980541676) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 16242221170) (lf 1335443) (lf 1335443)) (lf 16174620817) (lf 122610379350227) (lf 3244315)) (node (lf 1225023080250851336) (lf 118210990497927) (lf 15101321437) (lf 3482023)) (node (lf 120409073885339) (lf 131405532684431) (lf 130307900137643) (lf 128653330300956)) (node (lf 1368103) (lf 16443416787) (lf 68727597867061) (lf 128655343566906))) (node (node (node (lf 7305658333200028598407) (lf 138554706460786) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16443154611) (lf 1810525) (lf 3506479)) (node (lf 86321931657363) (lf 13490512009) (lf 1908965) (lf 83572547584016)) (node (lf 14832345243) (lf 62127843418129) (lf 139104396091627) (lf 15369224222)) (node (lf 1384615) (lf 119311441649815) (lf 2039929) (lf 16107724912))) (node (node (lf 11476885643) (lf 12550815898) (lf 139103053766813) (lf 3457359)) (node (lf 118207768879239) (lf 129207314800843) (lf 1071984270166999238) (lf 131951059927056)) (node (lf 10671595673) (lf 132506252353681) (lf 16040943823) (lf 1876131)) (node (lf 6862972516324592599178) (lf 66526426882073) (lf 942187) (lf 138552290541646))) (node (node (lf 43432789794823) (lf 1679561) (lf 15101321423) (lf 3473761)) (node (lf 14563877013) (lf 15906480331) (lf 136905372803273) (lf 15369175064)) (node (lf 811043) (lf 133605361361107) (lf 1990771) (lf 123156980039726)) (node (lf 16040452267) (lf 123709622395033) (lf 1958111) (lf 133055537627226)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 12550840499) (lf 121510733439131) (lf 3440927)) (node (lf 5570256915) (lf 127007486173319) (lf 1013431976714764496) (lf 3178869)) (node (lf 120407194820747) (lf 8781650092566125297806) (lf 129207851638955) (lf 138548935098396)) (node (lf 11745435815) (lf 14564368533) (lf 136905641320629) (lf 138550948364346))) (node (node (lf 756688309946753158) (lf 1458342) (lf 53332555816989) (lf 3178821)) (node (lf 17044108140563) (lf 15638012041) (lf 57731273252903) (lf 10939924496)) (node (lf 1288046537603203086) (lf 62128917192721) (lf 139104127639725) (lf 133051511095326)) (node (lf 1400875) (lf 122609976533143) (lf 1693419987324829752) (lf 16644595832))) (node (node (lf 15944059559947) (lf 614467) (lf 123709890863261) (lf 3342675)) (node (lf 14429642899) (lf 8634058124478226456770) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 15100797073) (lf 8855446076609906933904) (lf 16040714415) (lf 16107462768)) (node (lf 3020251149) (lf 123709622509781) (lf 876603) (lf 126458199326806))) (node (node (lf 96217938911371) (lf 1876173) (lf 14967070879) (lf 3162467)) (node (lf 17044376608779) (lf 14832738445) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 1859747) (lf 120410953375891) (lf 134706483716307) (lf 128654538260526)) (node (lf 1433773) (lf 9150593986187843240088) (lf 3195139) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 1433745) (lf 6241869907) (lf 3350935)) (node (lf 113811198828687) (lf 56630687948871) (lf 1843297) (lf 3506535)) (node (lf 50031738740763) (lf 1504246261309063182) (lf 7181459531) (lf 102265050841116)) (node (lf 1417385) (lf 8929206032956583854226) (lf 134156727894194) (lf 13087752250))) (node (node (node (lf 13355786375) (lf 133056611369066) (lf 13355786375) (lf 13355786375)) (lf 16308986035) (lf 120410684874907) (lf 3309861)) (node (lf 14161207443) (lf 1646665) (lf 8929260084949279064226) (lf 3449251)) (node (lf 8043492070650799079562) (lf 62127843434573) (lf 1071985919098699946) (lf 10603749406)) (node (lf 15503581351) (lf 1540279456911474758) (lf 139104933028021) (lf 14631329882))) (node (node (lf 5033517067) (lf 66524279021593) (lf 68725987057693) (lf 3211591)) (node (lf 47830836371475) (lf 50033081278475) (lf 128108608643271) (lf 113259361976336)) (node (lf 10671579279) (lf 132506252353743) (lf 9298226494919463764140) (lf 12483584058)) (node (lf 102815948431499) (lf 999917878962077846) (lf 136905574121688) (lf 13825253454))) (node (node (lf 918828892453732493) (lf 1728707) (lf 8265136760400524181660) (lf 3539287)) (node (lf 7895918115861830975622) (lf 6241755211) (lf 66528037642281) (lf 102264782405656)) (node (lf 1843357) (lf 47834460741651) (lf 1657386792527921232) (lf 16912769148)) (node (lf 1433647) (lf 123709622509721) (lf 68727329366109) (lf 138552827412566)))) (node (node (node (node (lf 1204363) (lf 15705350250) (lf 1204363) (lf 1204363)) (lf 16174653585) (lf 6107586587) (lf 3547567)) (node (lf 7600842271574581174406) (lf 118211393167559) (lf 193520556802136) (lf 3375473)) (node (lf 120407060603027) (lf 122609439695047) (lf 131407546245291) (lf 123155772080156)) (node (lf 1876141) (lf 6241853525) (lf 68727597867123) (lf 123157785346106))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 999920078253801626) (lf 3326247)) (node (lf 7748434236364146507923) (lf 14027399367) (lf 893029) (lf 3309947)) (node (lf 1286173) (lf 53331750412305) (lf 68727060930605) (lf 119857371365406)) (node (lf 1384489) (lf 119311441748167) (lf 9150688575524852891828) (lf 15435874371))) (node (node (lf 10403045515) (lf 102816351084699) (lf 139103322218715) (lf 3391821)) (node (lf 118207768879251) (lf 129207314784459) (lf 131407143526599) (lf 15369109520)) (node (lf 87421577519247) (lf 132505178579089) (lf 16175194319) (lf 14630469667)) (node (lf 129205167055019) (lf 53332287348809) (lf 1024107) (lf 131955220676686))) (node (node (lf 43432789811215) (lf 1646787) (lf 9298167940976408625308) (lf 3375457)) (node (lf 48932092846089) (lf 100344827939109294114947084) (lf 136904835915977) (lf 117657945423896)) (node (lf 1843345) (lf 102158438020455122562727954) (lf 132507192074449) (lf 113261375242286)) (node (lf 1360112928808026126) (lf 136904298930389) (lf 16980541660) (lf 126458467762266)))) (node (node (node (node (lf 1597587) (lf 16644874360) (lf 1597587) (lf 1597587)) (lf 1974417) (lf 122610379350219) (lf 3277083)) (node (lf 14026940559) (lf 127007083520135) (lf 15101321433) (lf 3506545)) (node (lf 102815008776339) (lf 8781650092566125297862) (lf 131407411962059) (lf 131951865233436)) (node (lf 56628003266567) (lf 14295916693) (lf 112434676543674628493180980) (lf 131953878499386))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 16443154581) (lf 53332555817045) (lf 3522863)) (node (lf 954862087250813074) (lf 14564335817) (lf 1941733) (lf 85771570872336)) (node (lf 14832345237) (lf 62128917192777) (lf 132507057873101) (lf 126454441230366)) (node (lf 11342766217) (lf 122609976631495) (lf 1693419988130267224) (lf 16241279043))) (node (node (lf 13624369291) (lf 12550750362) (lf 139103322218709) (lf 3490127)) (node (lf 14429659287) (lf 120410416439435) (lf 1071984270166999206) (lf 133050571571216)) (node (lf 1302685) (lf 8265082710607389065360) (lf 16040943791) (lf 15435874339)) (node (lf 8633913991695816810658) (lf 66526963769429) (lf 942171) (lf 119861129461846))) (node (node (lf 43433863667727) (lf 1745097) (lf 15101321375) (lf 3490145)) (node (lf 972861642219094152) (lf 14832771277) (lf 136905372803241) (lf 126454038577176)) (node (lf 1368227) (lf 120410819158163) (lf 7852679267) (lf 11677769774)) (node (lf 16040452263) (lf 136904298930329) (lf 1949918) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 12148170899) (lf 121510733373595) (lf 3473695)) (node (lf 10134659219) (lf 127008023044231) (lf 1859683) (lf 3309941)) (node (lf 120409073901723) (lf 8781650092566125265038) (lf 1071986469458690250) (lf 10603487262)) (node (lf 11342766215) (lf 16443482325) (lf 139104664576213) (lf 13825065027))) (node (node (lf 1138699) (lf 1458326) (lf 68725718605853) (lf 3227973)) (node (lf 47830433718291) (lf 8560262142083443769480) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 157232243359766) (lf 123709085573325) (lf 130307900154029) (lf 136350046027806)) (node (lf 32438747504683) (lf 999917878962176198) (lf 136905641238745) (lf 16913031292))) (node (node (lf 24740957921293) (lf 680003) (lf 139103322218653) (lf 3359063)) (node (lf 10671546503) (lf 8043708269824413548682) (lf 1908841) (lf 86871619387416)) (node (lf 1843359) (lf 8855446076609772716176) (lf 8855513644349823500462) (lf 16241279011)) (node (lf 7315234829) (lf 136903762043093) (lf 745531) (lf 128657222615126))) (node (node (lf 113810124955787) (lf 1876181) (lf 14967038159) (lf 3309923)) (node (lf 32437673631771) (lf 15906480269) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 133605092909203) (lf 134706483716275) (lf 131953073193006)) (node (lf 16174669997) (lf 9150562459341049888920) (lf 3227907) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 1974447) (lf 6241869899) (lf 3449251)) (node (lf 6420178585566483398790) (lf 47834057990151) (lf 53332555800657) (lf 3178861)) (node (lf 85232590957988797898440714) (lf 1504246261309030414) (lf 7181262891) (lf 113260167282716)) (node (lf 1482921) (lf 1744981) (lf 134156727763122) (lf 113262180548666))) (node (node (node (lf 10134610055) (lf 136355146301546) (lf 10134610055) (lf 10134610055)) (lf 16308920467) (lf 999920078253867210) (lf 3326245)) (node (lf 12013756563) (lf 5436416071) (lf 8929278099347788546210) (lf 3473785)) (node (lf 8043618172539944263826) (lf 53331750412361) (lf 1941613) (lf 13087522846)) (node (lf 127005338427527) (lf 1540279456911474710) (lf 139104664330421) (lf 15033172035))) (node (node (lf 9597722763) (lf 1531963) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 47830836371463) (lf 99740291233316286277107722) (lf 128108608643239) (lf 117657408552976)) (node (lf 14966579355) (lf 132505178595473) (lf 9298240007367613317292) (lf 1597603)) (node (lf 129205167038635) (lf 999917328870719638) (lf 16712007896) (lf 15369617486))) (node (node (lf 1171471) (lf 1859779) (lf 9298167940976811344028) (lf 3359067)) (node (lf 1253401) (lf 5167996941) (lf 136905372803303) (lf 10201096216)) (node (lf 1253521) (lf 63228026216531) (lf 202317723697232) (lf 102266258800686)) (node (lf 1360112928808026126) (lf 136903762043081) (lf 139104664527069) (lf 123159932829786)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 1384593) (lf 6107521051) (lf 3293453)) (node (lf 1187857) (lf 127007486189767) (lf 193520556802128) (lf 3441009)) (node (lf 102814874558603) (lf 131405532717255) (lf 130307900334283) (lf 15369207836)) (node (lf 1876149) (lf 14564368595) (lf 66528306159669) (lf 15369453626))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 7852204085) (lf 990912328639266970) (lf 3359023)) (node (lf 15944596496403) (lf 14564270279) (lf 958565) (lf 3416479)) (node (lf 10478164998020038606868) (lf 62127843434513) (lf 62129722466349) (lf 123155906297886)) (node (lf 2751782921) (lf 119311441748119) (lf 9298262528114529304756) (lf 15704342595))) (node (node (lf 11476787339) (lf 102816283967642) (lf 139103053766869) (lf 3359055)) (node (lf 118208171548823) (lf 120410282221707) (lf 131407143526567) (lf 126453501706256)) (node (lf 122606218043535) (lf 132506252353737) (lf 16175194287) (lf 14631067738)) (node (lf 129204361715851) (lf 66526963769431) (lf 1024091) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 1679555) (lf 15101321435) (lf 3408225)) (node (lf 10268893333) (lf 14027432139) (lf 136904835915945) (lf 119856968712216)) (node (lf 1008893188419813520) (lf 120410953392339) (lf 16175177961) (lf 117659421818926)) (node (lf 11745452199) (lf 136903762026649) (lf 16980476124) (lf 128657491050586)))) (node (node (node (node (lf 873787397950750854) (lf 16913309820) (lf 873787397950750854) (lf 873787397950750854)) (lf 1080959579624636560) (lf 122610379350171) (lf 3522845)) (node (lf 1812127763) (lf 127008023109831) (lf 15101305049) (lf 3539313)) (node (lf 120407194820755) (lf 8191291231262545068174) (lf 131407411962027) (lf 133051376877596)) (node (lf 10846892702916925472774) (lf 14832836821) (lf 139104933028083) (lf 133053390143546))) (node (node (lf 92919001325703) (lf 134152566751380) (lf 53332555817037) (lf 3350935)) (node (lf 954862087519248530) (lf 15638077641) (lf 2007269) (lf 86871082516496)) (node (lf 990878240020267148) (lf 53331750363153) (lf 132507057873069) (lf 128653464518686)) (node (lf 15637749927) (lf 122609976631447) (lf 1693419988130267192) (lf 16241942642))) (node (node (lf 13624500363) (lf 102816283967642) (lf 123709890928797) (lf 3539279)) (node (lf 10671546515) (lf 129206509461643) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 1302681) (lf 8855378520966094717072) (lf 16040911055) (lf 15704342563)) (node (lf 8633859947400709554314) (lf 66526963769417) (lf 942139) (lf 123159664394326))) (node (node (lf 113809185431691) (lf 1876169) (lf 14967070935) (lf 3514795)) (node (lf 1269787) (lf 15906513101) (lf 136904835670185) (lf 128653061865496)) (node (lf 1400995) (lf 133604958691475) (lf 7852679251) (lf 15369355310)) (node (lf 131403384971431) (lf 136903761928345) (lf 3162371) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 16308936883) (lf 122610245066955) (lf 3490079)) (node (lf 12013707411) (lf 7896134315035445444742) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 120409073868947) (lf 8781650092016033906830) (lf 1071986469458690218) (lf 10940039198)) (node (lf 15503532199) (lf 16443416725) (lf 139104664576181) (lf 13826023502))) (node (node (lf 1812062219) (lf 1360022) (lf 68725987057749) (lf 3260741)) (node (lf 17044108140551) (lf 1663051) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 157232243359758) (lf 132505178595533) (lf 139104396091565) (lf 138549069316126)) (node (lf 58827831894059) (lf 8191327264458147414166) (lf 136905574121688) (lf 117661569302606))) (node (node (lf 42334217805837) (lf 811075) (lf 139103053717661) (lf 3424599)) (node (lf 118208171532423) (lf 8634004080183119200394) (lf 66528037642343) (lf 10200834072)) (node (lf 10537345169) (lf 1728595) (lf 1974385) (lf 16241680498)) (node (lf 1417387) (lf 119311441764505) (lf 13946297028757492023354) (lf 131955757547606))) (node (node (lf 113811198697611) (lf 1026937276964864194) (lf 14967038111) (lf 3359079)) (node (lf 50029859676187) (lf 1695823) (lf 1925227) (lf 138548666662936)) (node (lf 1384611) (lf 133605361344659) (lf 134706483585203) (lf 133052584837166)) (node (lf 1433769) (lf 9150593986187843141784) (lf 3260675) (lf 128657893703776))))) (node (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 1417361) (lf 6241869851) (lf 3482023)) (node (lf 7600842263877932630150) (lf 56630151012359) (lf 1585320401323098192) (lf 3244397)) (node (lf 102815008792731) (lf 1504245711217672206) (lf 131407546245347) (lf 117658213859356)) (node (lf 1876137) (lf 6241820755) (lf 133605831098546) (lf 117660227125306))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 133603213598867) (lf 8191345281055680184474) (lf 3162407)) (node (lf 14161240211) (lf 7047028807) (lf 827491) (lf 3187075)) (node (lf 8043618172539944263818) (lf 62127843434569) (lf 68727060930667) (lf 113260301500446)) (node (lf 15503515783) (lf 1540279456911376406) (lf 9298276040563618513108) (lf 15033983072))) (node (node (lf 11476770955) (lf 4094124075) (lf 123709890978005) (lf 3293515)) (node (lf 87421443301523) (lf 120410416455883) (lf 131407277777095) (lf 119856431841296)) (node (lf 10671546511) (lf 132506252353741) (lf 16175194347) (lf 13825761358)) (node (lf 129204227498123) (lf 1777753) (lf 136905574121688) (lf 126457662455886))) (node (node (lf 43431850270727) (lf 696397) (lf 9298167940976811278492) (lf 3244381)) (node (lf 31337759301641) (lf 6241787981) (lf 132506789404873) (lf 13087473688)) (node (lf 15100747921) (lf 50033618214931) (lf 202317723664464) (lf 11677491246)) (node (lf 166029410254862) (lf 119311441666201) (lf 139104597410012) (lf 14630559834)))) (node (node (node (node (lf 1597579) (lf 16241279077) (lf 1597579) (lf 1597579)) (lf 1974441) (lf 12765561280206010400794) (lf 3522833)) (node (lf 1225023080250851340) (lf 127008023060679) (lf 193520556769360) (lf 3457393)) (node (lf 120407060603019) (lf 122609439694991) (lf 130307900334251) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 14832804051) (lf 68727597867093) (lf 126456320278586))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 12148170901) (lf 999919527894007962) (lf 3457327)) (node (lf 29139004497941) (lf 15638012103) (lf 1876195) (lf 3383707)) (node (lf 10478164998020038606860) (lf 62128917192781) (lf 110016824868412175078228012) (lf 10604027934)) (node (lf 7046766631) (lf 122610110881943) (lf 9298276040562678857908) (lf 15705071722))) (node (node (lf 13624270987) (lf 12550815914) (lf 139103053766861) (lf 3440975)) (node (lf 10268893319) (lf 129206375243915) (lf 131407143297191) (lf 128652524994576)) (node (lf 999886538786652302) (lf 123709085524113) (lf 16040943847) (lf 15033720928)) (node (lf 129205167022219) (lf 53332287348761) (lf 1024059) (lf 136353267253326))) (node (node (lf 43432789794827) (lf 1745091) (lf 15101321431) (lf 3440993)) (node (lf 14563877015) (lf 14832738507) (lf 128108608430249) (lf 123155503644696)) (node (lf 319523) (lf 133605092925651) (lf 1085498367919587536) (lf 119858445107246)) (node (lf 11745452175) (lf 136904298930377) (lf 139104597410012) (lf 131956025983066)))) (node (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 121510733439179) (lf 3359007)) (node (lf 5570224147) (lf 118211393151111) (lf 15101305041) (lf 3359091)) (node (lf 102815008776331) (lf 8781587041621250719886) (lf 131407411765419) (lf 136349911810076)) (node (lf 10847144904496058220550) (lf 16443449557) (lf 136905641320661) (lf 136351925076026))) (node (node (lf 110511187370119) (lf 12013854871) (lf 68725987057755) (lf 3547567)) (node (lf 1237015) (lf 15638143177) (lf 1892455) (lf 9663963152)) (node (lf 1302559) (lf 62127843385361) (lf 139104127639757) (lf 131951999451166)) (node (lf 1908905) (lf 118211661586583) (lf 1693419988130136120) (lf 16643981379))) (node (node (lf 7453250302387237781643) (lf 581699) (lf 139103322218701) (lf 3277139)) (node (lf 118208171532435) (lf 129207314768011) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 1302673) (lf 8855446076609906966672) (lf 16040911023) (lf 15704809578)) (node (lf 8633913990596238000266) (lf 66526963769369) (lf 876635) (lf 15369683030))) (node (node (lf 113809185431687) (lf 1745101) (lf 14967070927) (lf 3539297)) (node (lf 17044376608787) (lf 15906611405) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 1466531) (lf 133605361377491) (lf 13651113095330339110962) (lf 126455514972206)) (node (lf 1071952929991475342) (lf 8265118743802991411352) (lf 3187075) (lf 15033213024)))) (node (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 133603213615283) (lf 122610245066907) (lf 3522847)) (node (lf 10403111059) (lf 8486430125394151096454) (lf 133606435250403) (lf 3375481)) (node (lf 120409073868939) (lf 1712209) (lf 1071986469458493610) (lf 95668115193886)) (node (lf 127004935774343) (lf 1761367) (lf 134706483601589) (lf 14362894422))) (node (node (lf 5033287691) (lf 11946737814) (lf 53332555767837) (lf 3293509)) (node (lf 47830836387863) (lf 50033081294923) (lf 1612345298024710182) (lf 9664225296)) (node (lf 157232243326990) (lf 123709085573321) (lf 139104127393965) (lf 11677319203)) (node (lf 102816082665643) (lf 999917878962176150) (lf 16712106216) (lf 119860592590926))) (node (node (lf 9887797121271134789642) (lf 1630403) (lf 139103053652125) (lf 3473751)) (node (lf 14429708439) (lf 8634058123378647646346) (lf 62129454243913) (lf 10939990040)) (node (lf 1286297) (lf 50033618231379) (lf 1657386792527921232) (lf 16643981347)) (node (lf 15906218155) (lf 123709622509769) (lf 2072701) (lf 133055269191766))) (node (node (lf 96217938911367) (lf 1630279) (lf 14966972575) (lf 3424615)) (node (lf 32437673615379) (lf 43435743043599) (lf 7315742819) (lf 86871887822876)) (node (lf 1417379) (lf 8043744303020015894674) (lf 133605898215603) (lf 136351119769646)) (node (lf 11745435793) (lf 9150593986187708924056) (lf 3293443) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba41ac3770775 0xca4180452f8956 0x20e6159827c906f 0x19f241dc06903cd) (w 0x1abc30b483d8d5e 0x1fec26e8802907f 0x1ffc1eb86f69083 0x13404248439056)) (q (w 0x211e35186a0908b 0x212635086a30d19 0x1342425c2b307fd 0xf9c13e484d893e) (w 0x18b6357862c909f 0x1a84428c6a30cdd 0x215626e85b290a7 0x4fc42bc83f0cd5))) (q (q (w 0x216e357869e90b3 0x215425d883d0d3d 0x181c340485d89ba 0x2186168842490bf) (w 0x1a2a431c1b509f5 0x19ac24748658d5e 0x187e305861e90cf 0x94a434c1cb03ed)) (q (w 0x88c11d486b8372 0x33c0d0823c90db 0x21c62bc851a90df 0x94a439c62d0d15) (w 0x88c127487581ea 0x1fbc21c871290ef 0x18bc348861a90f3 0x21f613f831c90f7)))) (q (q (q (w 0xf0a43fc339091d 0x17643c4488181a2 0x40c09e48838bae 0x1c840de81e6910b) (w 0x89c00a48878e3e 0x37c0a7488982ee 0xaac15983c29117 0x223e432867c911b)) (q (w 0x17a2448c87b0279 0x14c42b7489383be 0x225e0d184d2912b 0x1e7e3cf87490029) (w 0x194244cc6750ce5 0x19d4329489b8d22 0x123244ec6310ca7 0x43c00a489f90ae))) (q (q (w 0x1abc33248a18216 0x1e242e687988ccb 0x1d0c45087889147 0x1d3400a48a18f06) (w 0x424086874d8f46 0x52450c8a10222 0x52452c7630f76 0x523a7c74f0f4e)) (q (w 0x19023a1c7830e86 0x180e31282690c06 0x189622b845304f9 0x521eec3dd109d) (w 0x10ac21482d706fa 0x18ba427c46d0896 0x2c092462f8c0e 0xcec13e4125824e))))) (q (q (q (q (w 0x1d463a88014824f 0x229e08a81190029 0x22a613082630849 0x22ae25984b50bcd) (w 0x1864456c6a30cb9 0x196a458c3a7115f 0x22d634f88b38d5e 0x219430b48b7874e)) (q (w 0x159c30586949173 0x182e30586329177 0xc141d388ad0c9d 0x22fe227827c917b) (w 0x1872460c8b30cd5 0x6d40c746098c12 0x1e040fc818e8c3b 0x4e2461c8150ec6))) (q (q (w 0x7f43c048c59162 0x1d240c748c39186 0x18e413447498fae 0x12cc25a85e8918f) (w 0x20543b1818e9193 0x232e05184288ec7 0x93a466c5950b81 0x166430e48cf83ba)) (q (w 0x5cc2e085c5096a 0x944028824e8c3b 0x234e316866a91a3 0x8fa46ac11b029d) (w 0x1d3246bc17302ee 0x236608d81170226 0x236e08b8079029d 0x237612f82630789)))) (q (q (q (w 0x17ca46fc1cb0a3d 0x16542c148e18ab2 0x23962b386f691c7 0x17ca473c49f0a39) (w 0x1abc32648e988e2 0xc14476c66b11d7 0x23c644d861a91df 0x1dac09f88f3860a)) (q (w 0x22c409f48f58e3e 0x1e442ed87ec91ef 0x23dc3b648f99106 0x1a8c32748fb8e3e) (w 0x1ca445e872691fb 0x23fe1698424917b 0x24060d1855709ad 0x1c82481c1a303ed))) (q (q (w 0x17242e787390446 0x99426c49058e7a 0xc143de490784be 0x181c32e8651074e) (w 0x4fc30c861b0c0a 0x1da400a4605917a 0x235c00a48bd8e82 0x1d1c00a48d791ba)) (q (w 0x8bc05a47478f3a 0x12bc25a85809213 0x7a443d813e9217 0x6a60b981a8921b) (w 0x16fa487c219049d 0x8ea488c4b1096a 0x1a3a489c0c90442 0x24562b386078c0e)))))) (q (q (q (q (q (w 0x3c029851f0949 0x1db41e6877e922f 0x201421d87e49233 0xa6418d443b8e16) (w 0x2476088816c9237 0x150a34bc6af0d2d 0x1a9c2fa491f8966 0x5ec00086211243)) (q (w 0x17dc2fa80009247 0x17de0d081f68beb 0x9f20ebc1dd03ad 0x12bc25143418682) (w 0x14c29144a382f2 0xb4418e492580a2 0x24a619c8566924f 0x118a432c8650c99))) (q (q (w 0x14c42f3492b8736 0x22fe22688be925b 0xef2497c3970b55 0x24c600983dd0196) (w 0x22fa499c2310bd5 0xe441c049358516 0x24e629285ec926f 0x79a49dc4e70add)) (q (w 0xe6c2f6487390e6 0x984131842e927b 0x19163538644927f 0x22f24a0c3430931) (w 0x1a2a040c0810106 0xddc21740839166 0x2516351867e9287 0x251e2aa82950639)))) (q (q (q (w 0xf124a4c44904f9 0x9f24a5c02b005e 0xbc18a494d872a 0x216c326494f804e) (w 0x2546163827c90b7 0x13e62b781b709f1 0x9f24a9c39704f9 0xf121ecc3d907be)) (q (w 0xaac13e4955852e 0x255e24c83c305da 0x25224acc3ef04f9 0x136c2e24949888e) (w 0x25760e681f692b7 0x49a4afc2d7085d 0x21cc2b24127867e 0x18ce45d863290e7))) (q (q (w 0x5245dc0a50475 0x159a36fc6e70dbe 0x248431c46e78d1a 0x1282490c2690002) (w 0x524b0c5570aa6 0xd3413e417d82fa 0x2596111823e92c7 0x9524b3c1910471)) (q (w 0x180c0bd49698446 0x25ae15a85c48c07 0xa72250c4af0941 0x9dc233496d855a) (w 0x176c3b7446588ca 0x45c08c876508cf 0x25c633a869292df 0x25ce22782cb0855))))) (q (q (q (q (w 0x1602440c3dd1101 0xdc421489758736 0x1de44af876e92ef 0x1e024afc5d10ba6) (w 0x173c3bc876f109e 0x1d043b485d90bb6 0x25e60e78968909f 0x175c3bc85d30efa)) (q (w 0x1544168831292f7 0x25fe1e7848a92fb 0x1e024c0c44b0bd5 0xddc3f749838bd6) (w 0x26162ea85db1052 0xe92473c54f11cd 0x122a4c3c13b115e 0x10c44c4c13b10ae))) (q (q (w 0x11d44a1842501ea 0xbbc214498b86ee 0x2fc09d498d885e 0x26461118586931f) (w 0x24824c9c21b0475 0x16024cac2bf0586 0x14c16e4997893e 0x16aa4ccc429084a)) (q (w 0x150a4cdc2310afa 0x16242d9454385ee 0x13442c0899d89b6 0x26864768486933f) (w 0xe9c4d1c8c1091d 0x269e081813a934b 0x26a61b3835f1241 0x258a4acc3eb12b1)))) (q (q (q (w 0x7842a14963868e 0x8c412745438ade 0x26b642b848e9357 0x1ac19589af827a) (w 0x26ce07d813a9363 0x263c05f83cf1161 0x11ec14a83c4936b 0x14c0258318936f)) (q (w 0x26ee11187649373 0x19ca4dec5370a35 0x88c2c149bf92e2 0x137c199855e9383) (w 0x1df41bb876e9387 0x16ba4e2c5c90b9a 0x63c2e289c78a72 0x16042c38231033a))) (q (q (w 0x9cc157837f09a6 0x17c428e829d12da 0x14d427d49c9893e 0x167c2cb818f1397) (w 0x63c2e089ca939b 0x16042c1838d043a 0x272e0da827d139a 0x21b44e7c5db0ec9)) (q (w 0x1da41bf83b513a3 0x271c0c749d38ede 0x274c2c085870462 0x6d44e5827309d6) (w 0x1dd43a084d109b2 0x271e24f85f10ed2 0x1e024e5c86d0ec9 0x27562cd89d38b9a))))))) (q (q (q (q (q (q (w 0xecc147858104fa 0xb3c3b789c71392 0x148c28e82d505ae 0x17c43b487750e82) (w 0xc024e3c00b093e 0x1e024e4c48f11da 0x214424549d7886e 0x25c42af48518cba)) (q (w 0x123c3bd867309ba 0x1d418b831f068a 0x11c43b887770be2 0xe94457813e868b) (w 0x27664d6813a92e3 0x276e2cb83db0b81 0x1dec26e83290abd 0x1a2c2e687810a62))) (q (q (w 0x185e29286170d5e 0x1dba458c8b10275 0x4ec05b847513a2 0x185c38f87650206) (w 0x11bc3b8847d12f2 0x11ec3b584750ede 0x27764ed877f0eee 0x6744efc4e909a5)) (q (w 0x166c0c7854513c3 0x271c2c081c70b3e 0x9dc3ba8741093e 0x88c4e749e38be2) (w 0xe5c4f3c58513cb 0x11d43b780b70782 0x27a430b813a93d3 0x11d43b7847d0e3e)))) (q (q (q (w 0x11ec3b5846f0ee2 0x1dfc14f89dd01ea 0x1ddc3b4847b13b6 0x11dc233461793c6) (w 0x26a2233c9790eca 0xe8c21a83250182 0x197c245848f074e 0x1a0435786910cd6)) (q (w 0x16fc26d84bb0cfa 0xa0c3b9873f0ece 0x1b84216876f13bb 0x25641f683950ee2) (w 0x160424d85c1078e 0xec13b87750b2e 0x119c3b5876d0eee 0x27a64f186170ed2))) (q (q (w 0x12744ca84e10975 0x42ff86690cf6 0x2ee14180c10176 0x1a0c05d81550dc1) (w 0x123c4e486730cea 0x1d9c0ab86bb0656 0xa0c01d87730e7e 0x14c44eb848a8177)) (q (w 0xca4357877b0cd6 0x2ec1d389a50cb6 0xa0c27e84010902 0x2ee241876d0ed6) (w 0x1134060c5cf0f01 0x2ec4ebc76f085a 0x1dfc3b283851232 0x2ec42787708177))))) (q (q (q (q (w 0x6a205dc7650ae2 0x127425d484f8362 0x27a405d49eb8cf6 0x1ddc30b897908ce) (w 0x2fc4ec40bb93c6 0xf1c1f686e108cf 0x1c7c07a85970b82 0xd6c29889d293d3)) (q (w 0x1dbc13b8525068a 0x1dfc48c847108ee 0xc5c3b8831f13d2 0x1db42f8847f08e2) (w 0x26d438f43458096 0x1b844ee876f114e 0xf1c4ac83ed0ee2 0x1dd43a085970b82))) (q (q (w 0x3d401d82770ed2 0xd6e4f187770506 0x12fc25d81af0329 0xe8c33086750d06) (w 0x18d4314865906d6 0x42ff86010cd2 0x1cfc3b380c50186 0x1c7c24084011162)) (q (w 0x1dac14180f50076 0x120c48c896f0eda 0x1dbc43b89ce832b 0x15c40ca877108da) (w 0x144291849b070a 0xd6c4f187770be2 0x148c24d83450ed6 0x1db415080bb00a2)))) (q (q (q (w 0x278c2f887690c2e 0x65609a87008177 0x14343b789d50b01 0x275a05dc0bb05ae) (w 0x173c3b241af8bb6 0x1dbc216811d068b 0x27c11d435b8b9a 0xe6c1ad87808c2f)) (q (w 0x5411285850b36 0xd6e3a087690176 0x1d04314c2250029 0xd6c3b4850d0b0e) (w 0x10dc4c140bb8176 0x11dc4f2876e86b7 0x16fc2b6877a9163 0x277416189c90652))) (q (q (w 0x1dac3b8876d0506 0x1c7c07a89b492df 0x25bc3b78479085a 0xa0c3b885810936) (w 0x1b84458876d0ed6 0xf1c4ac83ed072a 0x165c4ed85850b82 0x1ddc13b87690eea)) (q (w 0x88c287824e92df 0x66c11e49d79322 0x1dbc4eb89ce93b7 0xd6e218835a93bb) (w 0x27724f1c47713b9 0x190413449e588ea 0x8e24f4c3210c83 0x57435d49ed8056)))))) (q (q (q (q (q (w 0x4844da89b10dc2 0x1400181af01ea 0x275c23c87650e3e 0x1dac3b6828313ba) (w 0x6be07a813a82bb 0x16120aec91902b9 0x1dbc4e7822313aa 0x27940ae877108da)) (q (w 0x1ddc05d896f13c6 0x173c4c8876482bb 0x25be2c0859b0f02 0x277a0aec15d0a1a) (w 0x275e0c78545033e 0x2734268802f09a5 0x167c2cd89d70306 0x57413b849f0b02))) (q (q (w 0x1dd43a085f10176 0x5762a885f28177 0xefc4e6c0d30dc1 0x17ca4eec3c707ae) (w 0x278e2c089df8a0e 0x223e2af888f0975 0x19824f2c4dd0652 0x73c44449ef8cea)) (q (w 0x12640ac835493e3 0x59c1aa49f38a8e 0x4ea0b3c5470932 0x14242f949f590ae) (w 0x2154424855e93ef 0x27e63bb877b09ba 0x25ba4fdc0e1077d 0x277c2c3496f8af6)))) (q (q (q (w 0x2ec4f180bb12de 0x25be141876a8177 0x277e18c80290625 0x255414b80250639) (w 0x1dec19489f893c7 0xe9c348865e93f3 0x157c4df848693fb 0x280612581d093ff)) (q (w 0xeea501c19d09a5 0xa82502c9fb053e 0x4f2150c31313be 0x40c4ec431390ae) (w 0xf1c05b80df0e3e 0x281e3b283bb078a 0x274a504c02d0479 0x283613e8a0b8a6e))) (q (q (w 0x283e3ba87690176 0x284602689f103a1 0x1262509c3e10b81 0x1da45064a1587c2) (w 0xac0d44a0d8eea 0x61450bc2390476 0xf1c4fe86809433 0x64430e80b7097e)) (q (w 0x28024fec2390476 0x161c2918a0180a2 0x287611183449437 0x27f250fc4db111d) (w 0x126c4f2877f143a 0x1dc43b582831436 0x11d423684770eda 0x1dbc212842d0be2))))) (q (q (q (q (w 0xbc42928741141e 0x1e043bd853b05ee 0x9f429987770a6e 0x283e3ba87690176) (w 0x280a50dc32913fd 0x63c2d78a2189da 0x153c2c085870462 0x14dc29d8a0f093e)) (q (w 0x1dd43a080bb04fa 0xe442e040bb8ed2 0x282c13e838d141f 0x288e05d87690eea) (w 0xa0c2af80830745 0x19c424740838652 0x28962af868f0d22 0x1dac2a882a1063e))) (q (q (w 0xdbc3b689190106 0x1dfc26e8a0b04fa 0x1da43ba877b1446 0x1ddc05d835d0a4a) (w 0x151c2f94a278ee2 0x27de4fb8a271453 0x268e19489a30745 0x19ec2e2849d143d)) (q (w 0xf24134863f0cd2 0x268c1e38a1f8796 0x15443b583290506 0x15c43b9873f0ece) (w 0x2ec1ae852509fa 0x3ca513c77b0eee 0xd408880b5019e 0x63c028801503a2)))) (q (q (q (w 0x1d042bc85990a46 0xf1c17b842b06fa 0xa0c4d183cf0dc2 0x14ec51382a10ed6) (w 0x14cc3bd82f105c2 0x1da41b8827d05ea 0x1db41ae87770eea 0x2ec4fb876f06ee)) (q (w 0x136c1e385c30ee2 0x19a433d849d111e 0xf2c1e482690c7e 0x13f43b3835d1346) (w 0xa0c3b9873f0ae2 0x289c150876b0652 0x1dc417882f505c2 0xdc413e85330ef6))) (q (q (w 0xddc3b687750ed2 0x1ddc05d89f70ede 0x154415040358a4a 0x1374041876b016b) (w 0x1dec01a877f1232 0x9f4178853305ea 0x1dbc1bb83710eda 0x1da43ba877113ee)) (q (w 0x1ddc05d835d0a4a 0xbdc17a8498806b 0xf842e1c27d0543 0x46c38f49f786de) (w 0x3d42e7898f0eca 0x18642e6876f0856 0xe8c370865d0d46 0x1e0424c83c707e6)))))))) (q (q (q (q (q (q (q (w 0xd7429b82f705ea 0x283a32ec5090eda 0x1972507c27d12b2 0x17cc3b6855112de) (w 0x2ec01a89f7141e 0x19763bb87750ed2 0x1e024b7c15b0e3d 0x5a41fd49c5938a)) (q (w 0x9dc05d8499138a 0x27de17a82f70a6e 0x9a433c86a70c71 0x19744fb80348c73) (w 0x27de0b583548cbb 0x17cc2a88a278932 0x197413e838d071e 0xd405d87690eea))) (q (q (w 0x15f411d40359452 0x9f429b89c48cbb 0x2ec3b4877506de 0x28ae2e6876e938b) (w 0x1e0401a8a2d88ee 0x287c48c4a2f8a6e 0xca414189a3078e 0x1d9c1708a2f0ed6)) (q (w 0x13f42b887730e7e 0x1ddc05d835d0a4a 0x287e4e2876d0ef6 0x164c31f86690d35) (w 0x16e4197822d04d2 0x1a7c4e1855f0b66 0x2742517c4dd0d16 0x1abc32d83a5016e)))) (q (q (q (w 0x1dfc48c85cd145e 0xe341c8876f0b82 0x287c13e838506e2 0x1dcc3b389c50eda) (w 0x14942b887690eea 0x1dec3bb80bb06ba 0x274626e84ba938b 0x1dc42368a0b0edd)) (q (w 0x151201ac035138a 0x260c3ba85df03c2 0xd413e8391071e 0xd605d87690eea) (w 0xe924c1c38d0b81 0x259c25f49c5915a 0x1e041b88a2a92cf 0x282e299827d0a62))) (q (q (w 0x2ec3ba8769006a 0x287e2a785f2806b 0x13b42e24a2f806a 0x9f429d818e9463) (w 0x1704519c3910b32 0x8742c14a359462 0x9f251cc599146f 0x260e29b85951306)) (q (w 0x10aa51ac3c71469 0xbdc29d85231402 0x127c1b8827d05e2 0x18ec1344a018a9e) (w 0x160c11781948c77 0x27fc519818f0886 0x9fc26884db09da 0x127c1ae85251346))))) (q (q (q (q (w 0x260c3c080350a9e 0x1d043ba87690176 0x14ec17d8a350652 0x1db413e87710ed6) (w 0xdc4208846d08ee 0x288c3b7841f06ee 0x1da43ba8741145e 0x6563bd80350176)) (q (w 0x280a4c1c21d031d 0xa72501c54f093e 0x134c017801505aa 0x77c27d852309a2) (w 0xa72511c54f0306 0x28ce26884d3005e 0xa6426c4a3589b6 0x28ee16a8015033e))) (q (q (w 0xc64357831f10cd 0xa641d18a110cb6 0x280c0da84d904fe 0x28ec2a7849f0a46) (w 0x280e2a7849f1306 0x9fc348865f0745 0x6d42af84d90d1e 0xca451984db09f6)) (q (w 0x160c5118a030ed6 0xdbc1c8876d1232 0x1dd43a08a0d06ea 0x2ec1ae85250ed2) (w 0x1dec01a854f093e 0x218c26c468f832a 0x27c44e7486389a2 0x1da418582990a46)))) (q (q (q (w 0x157a4e7c54f093e 0x1dac519832909b6 0x28341c88583139e 0xe8c32d86af0d16) (w 0x1a3c1d9876d1232 0x2ec1ae85250ed2 0x654431827f0ef6 0x1dd401a849f0a9e)) (q (w 0x16cc4ef8a348d1f 0x160c0288589002a 0xdf41bb8a010856 0xbc429182f505ee) (w 0x127c2a7837104fa 0x11dc4d1876a939f 0x196c357869f139e 0xddc3b689190746))) (q (q (w 0x1da43a0868f0ede 0x1dfc3bd80bb06ba 0x153c0ca886304fe 0x1a3e3ba8035093e) (w 0xecc1b783ab0b85 0x268e05d87690eea 0xa7427d81b51411 0x268c51784711466)) (q (w 0x153c0ca88630ed2 0x1dc43ba8035093e 0x13942de40358d1e 0x1dd45058034832b) (w 0x16f201ac0bb0ed2 0x5a437040bb8722 0x268e0178a088d1f 0x252c4e7c0e10479)))))) (q (q (q (q (q (w 0x16141118a069403 0xa7c2e687810b2a 0x1dec3b583290ed2 0x179a501ca010aa2) (w 0xaf428f4a078b2a 0x280c2f94a098372 0x1c7c05b898a9407 0x1d0414f88a7078a)) (q (w 0x229e3b48a05078e 0x1c7c4c580b712c9 0x173c4a587650236 0x1da450283c7114e) (w 0x109445f878102ba 0x280c3b7898d0596 0x229e3ba876904fa 0xf84501c15d1409))) (q (q (w 0x229e3b488a70ee2 0x279a505c02f0781 0x1dbc2e687810b2a 0x1092453c8a708ea) (w 0x1dbc4f3c2cb0892 0x137c33489ea941b 0x6400089a90bfe 0xe8c1d382c306ce)) (q (w 0x193432d8837060a 0x19ac33a86af0d06 0xca414184870ce6 0x137e0da84f68587) (w 0x33c11d45ff8b8a 0x5438f89b50dc2 0x47c08e82230236 0x1db43a085cf0eca)))) (q (q (q (w 0x1da413e898d01ea 0x2d43b582830eea 0x1dbc165842505e6 0x1dd43b4827d0b9a) (w 0x26a63bb88a70eda 0x27ae2cc821d0b09 0x1dc4506c5cd1419 0x1dd43b4827d1352)) (q (w 0x1dc4161876a9353 0x115c1e380b50ede 0x10c417782f3117e 0x1e042ca8a070b82) (w 0x1dcc39f87671352 0xb843bb84fd0ae2 0x1db43ba876904fa 0x26a601a877b114e))) (q (q (w 0x121a508c0bf0dc1 0x27f2460c3a71182 0xa0c1a28223038a 0x146c28f876b0936) (w 0x17343b782cb08ee 0x1db43ba876904fa 0x17c43bb8035114e 0x16542f448a79352)) (q (w 0xd445387811353 0xf1406983fe914f 0x18fc13449fd8776 0x19d434985669447) (w 0x13742438a2f8ce6 0x109251dc329146b 0x10c421b876f0596 0x1dac50283c71476))))) (q (q (q (q (w 0x9f43bb877102ba 0x1dfc3bd87750ed2 0x126c2c04a3d914e 0x8c42d74a3f8b12) (w 0x28f2520c5810b0e 0x1dd43b4827d141a 0x1dac48c8a3a941b 0xbcc22480b50ee2)) (q (w 0x1dbc16584250862 0x9f43bb8a0d0b9a 0x1dfc3bd87750ed2 0x101441b40b5914e) (w 0x1a8c335864f090e 0xca433e867f0d5e 0x1a8435186e6941b 0x126c2c085890b66))) (q (q (w 0x1dec194877709ba 0x121c21885e6947b 0x19f42c486af0cd6 0x1ddc26e84bb10ba) (w 0x27f2521c77b0652 0xf1c51e8a4304fe 0x1dc40ae876b140a 0x229c3bf8769006a)) (q (w 0x17b24fec0b50f02 0xd44fe8a458c4a 0x2d43c087750ed2 0xa0c51e8a4293fb) (w 0xd448c815d0ed6 0x1e043b6877f0eee 0x291e1e8868e947b 0x27f451e8a450ee1)))) (q (q (q (w 0x1da401a80b50f02 0x8ea05ac8a70eea 0x1a2c2b349fd81a6 0x214c2d94a3d89ba) (w 0x10c42c484871493 0x1374525c5ed0bd2 0x1ddc1948a4d8f02 0x73c28f4a4f8ef6)) (q (w 0x3440658015059e 0x127425d827f0782 0x9a431f86690cf6 0xf5c1ea83d30dc2) (w 0x176c3b28a4f078e 0x1dcc3a0873f0ece 0x19f426e85710ed2 0x1dec1948a3d0d5e))) (q (q (w 0x173427e877705c2 0x11d43b8876b0ede 0x17c43bf846f08f6 0x18fe218848a859f) (w 0x1a84351866f0bda 0x13742f485890b66 0x1ddc48c85cd0f02 0x1a86167877f0ef6)) (q (w 0x1dc42e68a450f01 0x9f445380b50d42 0x1a8601a87750ed2 0x12ec33e86af1479) (w 0x1dac24d82830652 0xb2c23b87710a36 0x1db4350876f08da 0x137405a85f1059e))))))) (q (q (q (q (q (q (w 0xd43bd88a70efe 0x1dd43b4827d0eee 0xb3e1f08a04816b 0xf5c1df80cb0dc1) (w 0x28a405a46a1878e 0x7744f5818e8d47 0x274a453c56f09e6 0x1232522c0351352)) (q (w 0x1ac1818a4f91da 0x16642e04a518656 0x64405b823c94a7 0x295e10986ba94ab) (w 0x1e0252cc4050605 0x29762e68a5b8bda 0x741b3835f1329 0x12fc18083a309c2))) (q (q (w 0x1a0c326865b0976 0x19cc33586750d5e 0x7614184871182 0x291427c82f314b9) (w 0x1dd43b4827d006a 0x229a1b3c0b50a8e 0x4f225fc7750e82 0x138632886910c36)) (q (w 0x3d4328c06b060a 0xbcc1a5842d0d76 0x1c7c14184bf063e 0x11dc23c876d0ed6) (w 0xb2c28f85f308ea 0x23bc24744bf8a8e 0xf3414186bb00d6 0x1dac38f831f0696)))) (q (q (q (w 0x11e427c876d0ee2 0x1a8c23a846d08ee 0xd9c3b784bf0efe 0x1dd413e80b50a8e) (w 0x2d63bb80350ed2 0x10921a5c9590b81 0x47c2174367872a 0x196e2268a06897f)) (q (w 0x1702339c9a1106d 0x1e0450386a3872a 0x2d42cb80350b9a 0x23be05f89a4914f) (w 0x1dbc32d8a1d0f01 0xd42cb8585114e 0x275405a465b816a 0x26562a384f8914f))) (q (q (w 0x216e41b885b10a9 0x151c27c831f1391 0x2464141885b0ef6 0xb443b58a050eda) (w 0x229c3b78425057a 0x1dfc01a87690eea 0xe5c2c487770cb6 0x280a453c0b50736)) (q (w 0x22dc2d949a18ed2 0xa0c26e83d1017e 0x1dac3bd86e10e3e 0x15442a3816713e6) (w 0x1dc44d0876d0be6 0x196c3bf8277114e 0xe6c1cb85890eee 0x10945154167816a))))) (q (q (q (q (w 0x17cc1ca85810a26 0xd41ca85e70f02 0x290a453c167016a 0x179c22987711232) (w 0x126c3bf85cd0f02 0x1db414185470b02 0x22de3bb85510ed6 0x1dc448c8329090d)) (q (w 0x1dbc2128431088e 0x19f4357866b116e 0x1db426e82830976 0x144c3b58a050ef6) (w 0xd43b485510a8e 0x196c3bf80b50eee 0x229c0b385810936 0x15416d41678be6))) (q (q (w 0x1dea33ec51d0a36 0x2732453c77713a2 0x178c42e48b787ae 0x178e1418a3b13ca) (w 0x229c41b88fd0cfd 0x114c2f3467f8ef6 0x114e236876f13a6 0x1dec2f18a430f01)) (q (w 0x1ddc14185810936 0x10dc2f3878091fb 0x1cfc3b3801d0862 0x82c4c149a18ee6) (w 0x23f427c83530422 0x1dac22987711232 0x1dfc13b87750e82 0x22c42c2876d0be2)))) (q (q (q (w 0x2d432d81670b0a 0x291c42e4453806a 0x1ddc3b582830ef6 0x22c6104818e90bb) (w 0x19f424d885d041e 0x1dd43a0846d08e2 0x21762f8877f0ed2 0x216c24d82bd0a35)) (q (w 0x27222f1c2830bc6 0x63a47ec51b057a 0x13e41a982110416 0x1d043b585e30ef6) (w 0x24642f887770eea 0x166c3c0885d0ee2 0x1db422985890b3e 0x2d413b877f02ce))) (q (q (w 0x1e04516865b006a 0x2d40b384530b36 0x17342f487808417 0x82c23a876f13aa) (w 0x2d601a80b502ce 0x1dac14183290ce5 0x10a415e82d10862 0x18942f34167885e)) (q (w 0x84614188368417 0x27ec0c184fb1465 0x294125801503a2 0x15416d846d0852) (w 0x178e14c862888a7 0xe6c2cb886308a6 0x161c2c08277072e 0x11b42f9445380aa)))))) (q (q (q (q (q (w 0x1543b482db0cb7 0x217623889408ce7 0xe5c1cd84530ce6 0x1da43ba874104ee) (w 0x16ec51944538b02 0x63a339ca150932 0x260e276894183ba 0x2904339846f1466)) (q (w 0xbbc16482ed0bda 0x1da43ba845304fa 0x153c28d85810462 0x2d4473849f0b0e) (w 0x16ca229c741006a 0x1da4519891909b6 0x28400a46738efe 0x19cc23a83bf13f6))) (q (q (w 0x20dc32686af0d3e 0x1da43a0876b05b6 0x218c13f877b057a 0x1d0443185e30eea) (w 0x178e02a87690eea 0x11d451984e91281 0x1da43ba82db0be6 0x178c3a080550462)) (q (w 0x1dc413b83970b2e 0x19362c385810b12 0xc2c26884e91161 0x165c2f1864d0be6) (w 0x1dd43a08277072e 0x161c118858911ce 0xd424f851b0b02 0x114c3b880b50a9e)))) (q (q (q (w 0x1dd43a089828617 0xbc31444538462 0x290422984d109a6 0x161c02a85810bda) (w 0x9f4177874111ce 0x146c3ba87690616 0x2d42a78035093e 0xe341c78a26816b)) (q (w 0x2d42a885f104ee 0x64425e430b8a8e 0x12f6515878088a7 0xd405a85790416) (w 0xe8a2f1c7750ed2 0x1a04348865f148e 0xddc3b68283114e 0x1dac3bb835d0bc6))) (q (q (w 0x151c05a849b0aa2 0x12ec26d85be8bc7 0xe8c33086750d06 0x284c1e3876d0506) (w 0x15e42f1877f0b82 0x1ddc05a835d0936 0x8ea2f1c5510ed6 0xdfc314c0a30152)) (q (w 0xc2e05a87690616 0x274a326c8b50745 0x1da41b7827d08ae 0x5ac35d46618eea) (w 0x1984185467380d6 0x4f2185c0b50ede 0x82c4e9466180d6 0x1a0613f83048ceb))))) (q (q (q (q (w 0xd41858a5d0edd 0x82c06087648617 0x1da43ba857d0496 0x1a0e4f6823a8183) (w 0x10ac02880150182 0x9f416584490a42 0x1d04185837106fa 0x2d401a87690eea)) (q (w 0x19d2060c5e30be2 0x1da43ba827d0722 0xc2e3b780b5006a 0x2422251c2650945) (w 0x5e4250409d813a 0x8a60bb82288943 0xdfa2d3c4b50b4d 0x12d42d5437f84c6))) (q (q (w 0x16b625a85ac8b57 0xa72252c1790949 0x98c1c1429d84be 0x7460ba81d08707) (w 0x7520e9c17503a5 0x98416d41d582ea 0xe06131838085b7 0x16a214fc25f053d)) (q (w 0x12d42d745a9896a 0xb7e13082de8b5f 0xb722a0c4b30a81 0x98416c42dd84c2) (w 0x13de25884f685b3 0x151227dc4b109f5 0x11d44a145458966 0x1ee03d80808bc7)))) (q (q (q (w 0x24ba040c263126d 0x5d40eb4675896a 0x1a460bc896083af 0x266a357c25f12d9) (w 0x11bc50a4741896a 0x164e25685929163 0xb12144c2570511 0x96c1b5425984b2)) (q (w 0x5be0b78196858b 0x23fa0b8c1710939 0x11ec4aa419788ee 0x127606789da86d7) (w 0x25ea430c47710c1 0x5e448b48b5822e 0x242600389d691ff 0x200ec3cd0039))) (q (q (w 0x17e400046018c02 0x17ee2fd80008bf3 0x5ea000c5fd0001 0x188c0bd45fd8c42) (w 0x9a631e826882f7 0x1772175c64b05d5 0x1ab417545dd8d56 0x183e31b860e85d7)) (q (w 0x19e230ac6370c29 0x1a9c31346218d4e 0x17e635485f88c47 0x18ea2fdc69d0bf5) (w 0x1a2400046278d3a 0x9a634482688003 0x191a306c6690c19 0x19a451146378cd2))))))))) (q (q (q (q (q (q (q (q (w 0x18ae31a862a8c77 0x52300c6350c01 0x60400a417382e6 0x5e60bc80148303) (w 0x520bac1750029 0x5fc00a417782ee 0x18d638e801482ff 0x5231ec75d0029)) (q (w 0x1d8400a46478eb2 0x19a63ab80148c97 0x63a00ac6b90029 0x340c74007800e) (w 0x46008818e801b 0x5c20c7c745031d 0x1d420b8c4a704ba 0x994250425d8f52))) (q (q (w 0x129625784a4894f 0x1d0233cc4af0d21 0x9940bc46898722 0x63e3d4818e82f3) (w 0x18f231ac7250c69 0x1ec4323463d8f6a 0x192e3dc864a8c8f 0x52334c7af0cd1)) (q (w 0x14447f40158d82 0x1a7625989088d23 0x2d413e83710615 0x17ca185c7750ed2) (w 0x193442a46a78182 0x176c12887648c9b 0xdfc05480a70ede 0x11bc05a830b04ee)))) (q (q (q (w 0x6a411f430b8d4e 0x30432d830a8d4f 0xc2e0d384d88183 0xdfa32dca1f0181) (w 0x11b416d82770c52 0x15432d846f08e2 0x127c473854f0a36 0x30601a80b50182)) (q (w 0x1de432dc5d70edd 0x1de2355c0c10d53 0x1ae606086ad8bae 0x1264360c3090be5) (w 0x16042128999072e 0x9f43558371088e 0x3043b484a10eea 0x1d0605485828e3b))) (q (q (w 0x1d16006800702ed 0x156a3a0c74106fd 0x7523a8c3470676 0x944127818900a2) (w 0x94402881228eaf 0x1d7605382508eb3 0x29023a8c7510be5 0x1e023b0c7750bda)) (q (w 0xbc43b085950b96 0x1da42508581084a 0x1d8622482770ef2 0x8ea3d4c2cd0855) (w 0x1d4424c83fb01de 0xddc22482770446 0x1aac060871d0ec2 0x1c762ec87648d57))))) (q (q (q (q (w 0x1aae06087790d56 0x1d943c085951381 0x1de435585d90b96 0x1aae06087690942) (w 0x161a3a8c38f12e9 0x196a3b0c5830722 0x1de435587b988da 0x15542f946ab8182)) (q (w 0x17ca484c76b11ff 0x24be3bd89178a92 0x1aa249bc13d0e3d 0x266432d46a9888e) (w 0x9f4354877905fa 0x250606087690eea 0x247e2b781e1123d 0x250635589411211))) (q (q (w 0x1aac2f9854913ed 0x1aa44a0838d0932 0x3043b4877504fa 0x1802354c6ab11fe) (w 0x31609f80c50186 0x6524a0c27f10c5 0x1ee435441958b2e 0x1592354c0c10ef2)) (q (w 0x28c1bf47b98c0e 0x25562c489c09287 0x3400880071179 0x1386270830292c3) (w 0x263a4b6c06b065a 0x1b84380897581fa 0x17024bdc16902c6 0x35411d49838926)))) (q (q (q (w 0x13942a1499b844a 0x18641e889c48a87 0x33c09c86e1138b 0x1ac0d38965016e) (w 0x46c08f871f117a 0x69c45e49cd81ea 0x88c08f823913a3 0x1de44e6871c93ab)) (q (w 0x1ae43b786ab0182 0xddc1be876d0d76 0x1094215876b06ba 0x11b41a482ed0676) (w 0x1aa435c876f0892 0x25b4497433b8efe 0x3d415e82c70ed6 0xfec1bb898d084a))) (q (q (w 0x56c0b486bb0e3e 0x126413b86ab02d6 0x22f21a4c46d0892 0x22f21fdc0d901c2) (w 0x15242b746ab8536 0x1ae41a4876e8e3b 0x1de219dc33b0d52 0xd7421443498b96)) (q (w 0x24be4c783a501ea 0x1e024e6c22304a1 0x2fc4c349d78692 0x27b62ca85ea93b7) (w 0x1dbc224833b13ae 0x30635480c10d72 0xc1219dc29b0789 0x17ca033c067050e)))))) (q (q (q (q (q (w 0x287c3bc42878a96 0x1ae62e9876e8d53 0x1da43ba827d088e 0xc02223c0c10efa) (w 0x1df24ebc55f10ca 0x4e24f9c0c10ba6 0x35445e48af915e 0x149428d49f781b6)) (q (w 0x284e1c885ea9407 0x151250ac13b0e3d 0x288e2918a1d83be 0x218c3bb4a2d8a36) (w 0x291607e87009487 0xd944bd80bf1389 0x5a4370815b0e3e 0x2716292855e92f7))) (q (q (w 0x25c61e880bf12e1 0x2316141806b1189 0xefc4fd809f1179 0x1094214805314bb) (w 0x9f4530c36d14bf 0x111c23687690eea 0x111c2368a2694c7 0x29962e88778944f)) (q (w 0xb445324a6790c2 0x187c4c780f50856 0x29a605f83a50cc6 0x29ae16885510639) (w 0x5a43708a6912dd 0x291c5138a6706ba 0x1df42238a630eda 0x290a4b7c46d0182)))) (q (q (q (w 0x289e3ba827f0506 0x108c4dc89df1179 0x1dbc4b7877e9487 0x245c3bb496f93e6) (w 0x1c7c1e880bf118a 0x3d40b4815b0dc2 0x1aec42e876b0852 0x11b4223849906a2)) (q (w 0x1c7c0358970948f 0x298e0b4815b0dc2 0x1dac5238a6786ba 0x12641a886bb10ba) (w 0x1db21a8c46d088e 0x9f44b7835114c2 0x1dfc22387690eea 0xd464f9876f08da))) (q (q (w 0xe5c2e489810f01 0x9f44f9876f06a2 0x3043be87690eea 0x24c406888bc86a3) (w 0x14ac294860290bb 0x17cc2a383548a57 0x11c40ae46038932 0x25be2d085c09263)) (q (w 0xd544cc856b0175 0x17cc1f584990c06 0x283c21240bb88da 0x1ae43be43098612) (w 0x17aa301c0c10ad7 0x5ac05d49f38b42 0x1dd413e8351088e 0x126205dc6030ed2))))) (q (q (q (q (w 0x9f41f5846d0612 0x180c23680bb0be6 0xd443b48775088e 0xc261688a2c8177) (w 0x1ddc27c831f1341 0x1dd424d849f0af2 0x151c05a80350efe 0x111e3ba896086a3)) (q (w 0x15e427c82f31259 0x17b2301c547093e 0x153c51349618862 0xe8c1418777093e) (w 0x218a4d0c0b506ba 0x127c2a781cf0d56 0xdec01a877511ce 0x167422346ab816a))) (q (q (w 0x13e42b7892d09d2 0x147417682ef038a 0x1dd43b4867d0a36 0x2482176c547006a) (w 0xcac52b407180e2 0x117422f827c89d3 0x1c0427cc5ed08bb 0x218e3ba876901fa)) (q (w 0x159a507c19d0479 0x28c1c14a2d89c6 0x19f2523c3c30776 0xaac2b74a5784e2) (w 0x153c4264a69855e 0x29b624f8a40909b 0xa141d38019060d 0x29c624f851a94df)))) (q (q (q (w 0x250441b4a738a9e 0x146c33e82bd04e2 0x250617e854f093e 0x8b62dc822d0b25) (w 0x164e2cd836f0b01 0xf0a116c22d0b65 0x16742c14a7581a6 0xc0253cc21d14ef)) (q (w 0x180253dc2e705c6 0xc14180803f0032 0xe9c04b82c494fb 0x29f432c4a7f8746) (w 0xe8c1d38097058a 0xd4273884c812f 0x196629885ec858b 0x195c05a82a304d1))) (q (q (w 0x1dcc1d18a7f06ba 0x2d2134c77d0ece 0x1dd43b4827d06e2 0x29fe14988bc8caf) (w 0x1112085c10b1179 0x2972222c6270cce 0x10a416b82cb07ba 0x11d43ba8769084a)) (q (w 0x14cc165851a8ccf 0x2a0623a85f294bb 0xc14180803f04b1 0x22562a388949507) (w 0x285219dc0e10675 0x159a50ac0b7019a 0x19643bd4a8589ba 0x10c43bf8a85150f))))))) (q (q (q (q (q (q (w 0x9fc1e14a898f02 0x11d41bb8a5e9517 0x2a36165865694bf 0x213416284e714e2) (w 0xd7442883a2951f 0x43c2354a9184fe 0x28a42504a938bc6 0x29b413980b4952b)) (q (w 0xadc1dd4a6d8eea 0x2a5e05a828f109a 0x2a4a4b4c05512d1 0x2d416b827104e6) (w 0x21741de4a9386ee 0x199c14788be90bb 0x11d43ba87690776 0x4f403786008ccf))) (q (q (w 0x30c140861f0c82 0x123c4ec89c90cee 0x22f421f8441002e 0x46c08e87010e3e) (w 0xaf416b80f50222 0x1dcc21884250852 0x274254cc73f0ece 0x47c4af49d19226)) (q (w 0x135a4afc5d50eca 0x2a6e2d984db13a2 0x2a7608f82d70855 0x1df454fc5d10d51) (w 0x2a8e51487789543 0x15d442a4aa58ba2 0x22cc42383a3154f 0x229a554c66b0cde)))) (q (q (q (w 0x193432f857310be 0x121c54c835d0746 0x2a943bd83291552 0x1dfc55087770506) (w 0x17543b289190eda 0x15ce3be85d10ef2 0x17a41288231088d 0x147c26b81b1038a)) (q (w 0x104c20a84e714d2 0x1da429885ed117e 0x1d942e487810eea 0x1df42e887790baa) (w 0x17aa54cc5730be2 0x17243c08aa18b12 0x47c16b842c9557 0x1d945558a9a955b))) (q (q (w 0x17443bc8aad0baa 0x1922557c5d50eca 0xda45418ab194fa 0x9fc1d183a714f6) (w 0x23ac4598847155e 0x10c4247866b0cde 0x1744200873f0ece 0x274411e4ab38652)) (q (w 0x2abc13f88c1016e 0x1de42ea8765155a 0x121c33788470ba2 0x136c28784d093a3) (w 0x2abe292855f04a6 0x1e0454d85890bd1 0x17543b281cf0b92 0x2abc28f85d10ef2))))) (q (q (q (q (w 0x1de42ea87650efe 0x3ca55ac77d0ba2 0x2dc11d8ab7813a 0x9fc15682b11182) (w 0x11442098415156a 0x211c4e8844d117e 0x121c338866f0c0e 0x1dfc3ba87691566)) (q (w 0x17243c089190eda 0xca42b985f10efa 0xbaa158ca990ef6 0x17f4220805d0a5a) (w 0x231c3098241020a 0x17d40008a2d0b6e 0xf42ba836906c2 0x211c09f83a505fe))) (q (q (w 0x19bc30f88b30c0e 0x19dc33586710cda 0x27642478281050a 0xca42ea80bf134a) (w 0x126c10b85768003 0x2a6c0e7852304aa 0x211c1d1827f1556 0x19ac33788b30d2e)) (q (w 0x104420e841f091e 0x437082b106ba 0x1dcc54c877b0652 0x1db43bf873f0ece) (w 0x17543b284011232 0x17c43be85d10ef2 0x62b984790e3e 0x146c02ec4130bd9)))) (q (q (q (w 0xca43bd8531042f 0x23f2120c4a30be2 0x2aa424742b18a62 0xa0c12082b10ef6) (w 0x17c400087770946 0x24643b6877f0ae6 0x17443bc85c90f02 0xaf418140018efa)) (q (w 0xd40e78a7e8483 0x153c24f8a710a46 0xb5c53f86568563 0xdf43b282b10596) (w 0x19643c08a6d0b9e 0x1512158c54f151e 0x148c01a81df04e2 0xbae2a7849f14e2))) (q (q (w 0xc2e45e82930615 0xc2a296c4db1099 0xc2e2a7849f044a 0x271c16b80510859) (w 0x2d42c3830b0006 0x9fc2964573893e 0x22cc30383a30abe 0x123c296c66b0ce2)) (q (w 0xd7420e8a710a4a 0xca42a78a1f0ae6 0x24643b682b10ef6 0xb1417542b18002) (w 0x29b420b8a9114e2 0x10c42a789190eda 0x136415784d2858b 0x29c416b830a8ae7)))))) (q (q (q (q (q (w 0x22fc2c385810bca 0x127c2a787690eea 0x136c50d877a8617 0x29c44268a8f0a4a) (w 0xb1418584171522 0x1db42a782b10862 0x2592158c0011232 0xbc42f642c5834e)) (q (w 0x27522dbc2dd0aef 0xbf42db842d023a 0x17643b285cb0f02 0x17d600082b10ef2) (w 0x17d408f89690859 0xac43bc85d90eca 0x2dc16245f58002 0x3d408d871f130e))) (q (q (w 0x1e0445e85b70856 0x1de42ec87650b96 0x10aa162c37d06ba 0x1db4162811f12d2) (w 0x1de42ec87651232 0x42fa82b105fa 0x17ac2be8250858b 0xb1420f89cc8bfb)) (q (w 0x17643b280010bea 0x8e2162c2b10ef2 0x17cc1118991099a 0x17643b280010beb) (w 0xb72309c2b10ef2 0x88c2c2466d80aa 0x184c20a89cc8d2f 0xb142ec87650002)))) (q (q (q (w 0x2732309c2b10ef2 0x1d9416286130832 0x415887790bb2 0x17ac2c4885a8563) (w 0xaf42f985470ef6 0x184e21282c58eee 0x96242dc329150d 0x25c324806f04ce)) (q (w 0x22cc53e80f5027a 0x30c216861f11d6 0x269415e86770cd6 0x216c20089c9091e) (w 0x184c23c871f11fb 0x173c2ec87810ef2 0x15c439f87670eca 0x16ba309c7770506))) (q (q (w 0x26ac05a82c504e6 0x26442c284a10a32 0x10943bf87690446 0xac430987770506) (w 0x1dfc3b689190002 0x146650c85ae858b 0x13f405a827311fa 0x88c4c885850942)) (q (w 0x15c439f87670ed2 0xac430987770506 0x1dfc3b689190002 0xb1616284790e3e) (w 0x25c1d1838910a9 0x19bc47588b3108e 0xa0c19484870cd6 0x184e08882508713))))) (q (q (q (q (w 0x88c138827308d6 0x173c3bc8765016a 0x2a8a47ec7810b96 0x2a544c849d18bb2) (w 0x27463b489d10eca 0x83c223859d0bd1 0x17643bc85310412 0xe244e8877a93ab)) (q (w 0xac43bb82c50862 0x246420080010ae2 0x1d9c39f877f0eda 0x23f624188fc93a3) (w 0x23f44ea89cd0ec9 0xe243bd89d1082a 0x1cfc3b382c50862 0x15c420089190efe))) (q (q (w 0x1db415887770002 0x2746221848a858b 0x250cc1110e02 0x173c3b28a19139a) (w 0xe8c456866f0f02 0x1ddc14182c506ba 0x286e48c876d0562 0x10ac15e885b0601)) (q (w 0x21c44964a2d8506 0x2a0a438c5470a62 0x5c453d867b0c6e 0x1dec45383290712) (w 0x1de4516842310e2 0x15c4200873f0ece 0xe8c32f885f1136 0xe263bb828306ba)))) (q (q (q (w 0xbf421589690b6d 0x248603789208b6f 0x4f453d843f064a 0x6bc061848b091e) (w 0x22f4380871f002e 0x3d408f81110236 0x13f42ec87650b6e 0x1cfc3b387730712)) (q (w 0x226c331861f06fa 0xe8c456866f0cbe 0x5e3bb828306ba 0x137424d8a030abd) (w 0x21c43bd88a70652 0x17f43b243898eee 0x107c1c487790bb2 0x286c00b85f1083a))) (q (q (w 0x181c42f80010efe 0xb141ae83a30cbe 0xac43bb82831232 0x172c55140018eda) (w 0x19bc31f8000802f 0xb141ae83a3115a 0x1db415887770506 0x743bb40019232)) (q (w 0x19f450f849b003b 0x151c298896110b6 0x1cfc3b387730ed2 0xac6138876f05fa) (w 0xd7c24388530459 0xb162e685d30806 0x20c2c485250bdd 0x188434c82c50c9a)))))))) (q (q (q (q (q (q (w 0x137450684bb02e2 0xca450f87770506 0x1df405a82b10ef6 0x1de42e687810ba6) (w 0xbb2041c76f0bae 0xbf415882c586a2 0x1d9448c876d0efe 0x1e042e9877d0bb6)) (q (w 0x1dbc2eb87790b9a 0x101424342b18002 0x22b444d866f0602 0x1aa21a8c3a30cbe) (w 0xd7e000876f0bae 0xd441af82830eed 0xd74158877b0652 0x24643b6877f0106))) (q (q (w 0x72041c0010ede 0x19f44b0849b093e 0x1cfc3b387730ed2 0x762f8876f05fa) (w 0x67c45e89f1138d 0x15cc10f8227088e 0x17c43b4849f0b0e 0x28fc447419f816a)) (q (w 0x1ddc4fc828309ba 0x14c429c877b033e 0x9c442d801d0a4a 0x295c176401d816a) (w 0x1da4298892d0af2 0x2a453b8010833f 0x9cc33e837f0a72 0x213451384ef04e2)))) (q (q (q (w 0x9fc1418777093e 0x67c3bd832906a2 0x20c2f8801d06ba 0x1dfc17e87750ed2) (w 0x176c3b289190eda 0x17343c085d30efa 0x43b785d70ef2 0x25042f28580803b)) (q (w 0xafc1084083893e 0x23ac04187770586 0x1dec19484870cd6 0x1dcc3ba87691452) (w 0x24643b6873f0ece 0x17343c085d30efa 0x43b785d70ef2 0x19f2041c01d0862))) (q (q (w 0xac624f8a7105de 0xb0e3b785d71545 0x153c15885250a59 0x121c1a882830eee) (w 0xd74161877b0652 0x1db417e87690106 0x1de42e9877d1232 0x10c4000876f0bae)) (q (w 0x15ec2f44083803a 0x118c33e810704a2 0xb14161c27104e6 0x120c17e87690a62) (w 0xa4c26842c58ede 0x13744f8850f0eee 0x27fc129825109b6 0xb0c2318525020e))))) (q (q (q (q (w 0x22cc4d0827104e6 0x1dec19484870cd6 0x20c2f88481058a 0x1e043bc801d0862) (w 0x17342eb87650efa 0x43b785db0ba6 0xbf43b4876d1232 0xf12000c4830efe)) (q (w 0x27244ec827f016e 0x3d408d82bd0e3e 0x7623a8429084a 0x17b42928aa113f1) (w 0x11d432c8a9f0efe 0x17243c085d10ef2 0x1232041c0010efa 0x23ac338868b1512))) (q (q (w 0xef413f83011136 0xaf43bb88bd01a2 0x10a42128667023a 0x2a7432c877b0652) (w 0xf0a083c78108ea 0xa441e142c38536 0x1da429b827d058b 0xf1c2e487810eea)) (q (w 0x17543b28a9d117a 0x1df42e8877908ea 0xdb445e80d10bda 0xf5c370810706f2) (w 0x1de454e8083078e 0x17542e887810eca 0x11d43bf877d0b92 0x276438f40838002)))) (q (q (q (w 0x1dec45e832901ba 0xf1444a80b7013e 0x2d415682b3056e 0x173c2ec87810ef2) (w 0x2862083c0f5078e 0x4ec3c0883f0cd6 0xf143bd80b7112a 0xab415982b70652)) (q (w 0x297c1e380b5003a 0x10a408d871f01ea 0x296a00ec47506ee 0x1de44cc85cb05e2) (w 0x14c0838765003a 0xddc52f8429084a 0x11d417e87690106 0x29a41dd401d8002))) (q (q (w 0x173c4ea87808107 0x4ea083c5d50efa 0x1c7c07d835f913e 0xefc37080b7019a) (w 0xca451a83c707ae 0x1ddc38081070ef6 0x1de41bb830b08a2 0x173c2ec877d0f02)) (q (w 0x41e21884750baa 0xc2e15982b71129 0x423a8aa50ef9 0xef62928a4a8713) (w 0x2a7c3bb84dd0abe 0x1dec19485c90f02 0x107e24386710c0e 0x2172296c77b0652)))))) (q (q (q (q (q (w 0x293c41b45b78eea 0x22f408e842f057a 0x1b842db827f0522 0x257c29683c707ae) (w 0x14b63bd832908ea 0xca43be8431083d 0x220445e441f8ef6 0x157c2928521039e)) (q (w 0x287c3bb84a309ba 0x19c430387750ed2 0x14822dbc431091a 0x128c0e784dd138a) (w 0xa4414788bd0eee 0x123433886070b6e 0x105c20f83d70dc2 0x1dec194852d06f2))) (q (q (w 0x1de445f844f0712 0x1df42e485d10f02 0x10c423a87750ed2 0x400e81070eca) (w 0xddc47e43898efe 0x14c41858082882f 0x1c7425040838a8e 0x88c2c285870bca)) (q (w 0x1da41dd82b3056e 0x154129441f8106 0x161c444811f0bc6 0x20c148828f0942) (w 0x22fc20f847506ee 0x11d43ba8769082e 0x17d43bb441f86ee 0x88c2c2858910aa)))) (q (q (q (w 0xf1c243866f108e 0x14b619484310776 0x16de3bd8a3b0eed 0x19fc4eb84ff0ef1) (w 0x47c2f182bd05ae 0x13742db86a1117a 0x9fc148828f0eee 0xca420b88bf0a5a)) (q (w 0xe241bb841f0ef6 0x7421881070eca 0x1dfc3ba876908ea 0x211c116401d8002) (w 0x2a1431d868d0d36 0x137451a84350866 0x5c415f8638820f 0xca426e89e513ae))) (q (q (w 0xca44ee81068713 0xa8c04187770ef6 0x1d9c3b980b5152e 0x1df43bc87810ede) (w 0x67e2a3819e882f 0x107e19485cd1499 0x10ce45389450dcd 0x5c406983c304fe)) (q (w 0xf5c31d86e10cf6 0x107c1e383d507a6 0x9f43bb82e109ba 0x1dd43b486ab006a) (w 0xca41b787670ee6 0x420b819f0ef6 0x1e042eb87790efe 0x1d942e9877d0b9a))))) (q (q (q (q (w 0xbf400e876f0bb6 0x167410f8582883f 0x19f42778539088e 0x127c2a7828f109a) (w 0x29d210fc2710ed2 0x13be1eb86e1078e 0x15f4290805304a9 0x14942f381cf0af2)) (q (w 0x9fc1488389117a 0x1ddc08383d309de 0xca420f82a3043e 0x105c1bd819f0ef6) (w 0x1dfc17e87670ee6 0x1df42ed87650002 0x1de42e687810ba6 0x67e00e876f0bae))) (q (q (w 0x105e3c080350bd9 0x1940b884530061 0x101431d83030cf6 0x23ac2eb85d3086a) (w 0x1dcc01b848d107a 0x93a018c2a30ece 0x73c246835b0afa 0x1a4c44c8031117a)) (q (w 0x1d94292855f0d16 0x1de42e9877d0bb6 0x19f201bc3290bae 0xdec01b85e70af2) (w 0x9c42f887690782 0x175c3bc821f0eee 0x174c3be85cd0f02 0xbf43b785db0eca)))) (q (q (q (w 0x19f42bd823a806f 0x9fc1c485250bce 0xf5c37088b7006e 0x137408383c707a6) (w 0x9c4151821f0eee 0x19643bd8329082e 0x1dcc3b4819f0be2 0x1d943bf82fd0ece)) (q (w 0x1de42e687810bb6 0x1dbc2e9877d0bae 0x9f201bc001003a 0x2d4176836f0c06) (w 0x41e29887750ed2 0x67e33e85790bd1 0x14c408382710106 0x2852176c7690a8e))) (q (w 0x1c7c51e80fd107e 0x1c041e186e1019a 0x28d422f83c707ae 0x1aac1b7877704fa) (w 0x1dfc3ba8769016a 0x10c43be87790f02 0xcd8ef6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150548926544216711214),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1085489567664939054),(14,9150571444542353563694),(24,20741702037863276939358977855165873018009957420561659784192046),(26,8966185102140568354862),(27,9150575948141980934190),(46,1139540463063883979),(51,12322888955985366491143),(56,136126905264829674339568550660943521112074),(61,932332543839166510),(64,1103514963975757970),(65,76473450479736795956920521),(75,3813882065134267505692918882532686877061300258),(78,116560246309013),(90,8966176081197418266670),(93,1013422079767593006),(96,1094498417932353582),(98,1012721393541574235948121702410),(102,12455241204866717383301980257816271288004542786374877267492910),(131,2821381868102298412939036575451430462816632878),(133,66195108797988961149567022),(146,981886983952629915),(147,8412728724089973891266),(174,15772401871),(179,2620639767961050133964522730013912725388451886),(183,1324114368224616454),(184,194621209395299),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(202,9187573055923462799573),(203,990912328639307915),(207,42041764581562445830645806811278049474),(212,1035923583082487942),(215,157240564899862),(232,837765199746654346),(233,1053944579064430763),(234,1053937981860438154),(235,128655344099466),(261,76473561164708137047490754),(264,100949475365906288218857546),(267,76473339803783100890865883),(271,344406135391299942895257147976034729443374),(276,1089973376486105234),(278,931043344219167655751412547668),(288,1504313881341321230),(300,12175328519691929477130),(302,125903880405126),(308,465545327549641548490088692914034854903854),(323,16175055055),(324,12027736550504451858438),(334,963883583378350214),(335,1035941177416278150),(336,1067476821644869837),(344,4929214864481350121460823431430338),(353,8523395679932774531207),(354,8191327264457543041159),(359,5050889511737605886570319717138626),(364,1053962173398221003),(365,981897982156300426),(366,1053955576194228362),(367,1053962173263995018),(373,623995230898868875571689275438),(374,2821381868102298412940245611992045229429866542),(388,623994324130717185557332091084),(389,1139543212648243401),(393,194065882890254),(413,1040453574143393927),(416,72846193301957053192437954),(418,102266259349550),(420,128654538416174),(421,9187577552375861838018),(424,240187873930778821369963077702),(431,3579082725447916797974),(435,8191340776356742578378),(437,968389382498336903),(447,981902380739747986),(448,1089988771796639890),(449,1089990970819895442),(478,76469022693640673509965904),(492,8412728726839155589314),(494,8412692696941886718105),(509,968369587530842158),(537,39881505258596023918099986774680453166),(541,9298167939323382202461),(546,2515266406971510306941989988876316),(547,810743601982406702),(558,9335079443521531822237),(562,1135030266232520860),(563,29319698144468880494641177),(590,11342651527),(592,128658297348290),(593,16242229475),(594,133056612294850),(595,15705358563),(606,138553096257582),(607,8191340772507713495179),(623,8855486620552901755047),(624,2951834876848101343246),(628,8892114323194916757550),(635,1080992019110232232),(636,9335115476166841483421),(637,1117024664621220008),(652,76171477324290564715593902),(661,20771479616325677961960456857401491490),(663,13429788191944845393964),(672,1080994218401956012),(673,5111783787106347402141422310891728),(674,1135039063399170220),(693,133055538118702),(697,1071983720075436198),(699,139102986543307),(713,1139544311555875029),(723,1135043461982863572),(724,1135043461982863540),(725,1117027414004367540),(726,1135041812513849524),(727,1135043461982617780),(731,4868347809887209878875748013039662),(737,586852495695023035213202129090),(750,14905527720590388707386),(753,1094495120404332698),(763,1071952929991278727),(764,14499438098204019736582),(765,14647012050793696149510),(767,75264487744119319828168871),(768,15089733908562725388294),(770,529900602323420399103912361998),(771,3481969),(772,3514655),(773,3547439),(774,3318029),(775,3547409),(777,120409074057373),(778,3547421),(779,11946647699),(782,1121529912374952103),(783,3547423),(785,3186983),(786,9335079445721964413122),(787,14647165200672710262850),(788,1728659),(789,3350823),(790,3383599),(791,3481903),(793,166583595761744),(794,711649014735487006),(795,3318091),(796,13097638698481107927106),(797,14942313105852063088706),(798,1089951383434608754),(800,15052993570294320398402),(802,3187019),(803,1080944184179867760),(805,1116972981198831736),(806,299616552525258930575983132742),(808,2951834874649078087697),(809,3514703),(811,73450914497703847856029742),(812,139104396075228),(813,119858445246510),(814,134706483585174),(816,1288072926217846801),(818,3383643),(820,1053922586415644778),(822,1053955576194228395),(825,8301818502938257252367),(826,1117027414004408500),(828,131406874820783),(830,589330793994185921993159311554),(832,1504311682318065678),(833,1458311),(836,136355885244595),(839,123706735443992),(840,73148793799839022436278411),(843,134156727763131),(846,5111756551216299013700069774164103),(848,4503227309702589206435851192180782),(849,136905574031573),(851,8486304010308852826246),(853,41210997089148331188180075403757862958),(854,128654538137646),(855,977398780709625990),(860,119858445312046),(864,122059818131659),(879,684627416971264024),(928,73753441132045579415355603),(929,837749804301860922),(930,68915929865480813025755282),(931,927821796849270862),(932,963869287847886934),(934,981864992377716826),(935,1008886590141939808),(936,133605831188693),(939,1053945129290055854),(940,65893357053015609914392722),(942,116011027546259),(944,133605831123122),(945,1135006073687965820),(975,963850593868234838),(980,8191345281055344246923),(988,233653805088848),(1050,8966117539351138853062),(1051,12322934001327489499206),(1052,8412692695292954902722),(1053,1360112928807968785),(1054,3383655),(1055,3383583),(1056,9150621011627119288416),(1057,9150666047626010296409),(1058,6420237140058287759494),(1059,3449209),(1060,3088753),(1061,9150593986187708997784),(1062,1094503917638443206),(1063,126455515504774),(1064,188572754477144),(1066,13872496542763753201752),(1067,2892063),(1068,194065882857486),(1071,3481959),(1072,1058466873409683663),(1073,626468993881240988070113959963),(1074,3023183),(1075,226505905602640),(1076,8781708627814261244046),(1077,12550619179),(1078,16308986006),(1079,11745304711),(1081,4169450593401734250510),(1082,12550750235),(1083,16308986026),(1084,8855419025868775497821),(1085,2482463),(1086,8781650092016033448007),(1087,1585329197751664657),(1088,564567761230140812156959137927),(1089,14631256171),(1090,1288079525166702606),(1091,91280762353413126405472270),(1092,8965991420966902775942),(1093,999917325447807118),(1094,999917328803635350),(1096,166578092195854),(1097,139104596893867),(1098,1139543212648366288),(1099,1071984270166999215),(1100,3514721),(1101,3481935),(1102,2744623),(1103,157786428899408),(1104,707150362641645626),(1105,138553096355898),(1106,1134987379708313724),(1107,886437612163795121346842247214),(1108,122060556427459),(1109,16980418780),(1110,3449175),(1111,1544751716363321358),(1112,1121520017039089872),(1113,3383639),(1114,6899865997323038056494),(1116,3023135),(1117,10403102867),(1118,783706608773414958),(1119,9335079443522806939842),(1120,29319845722928921377816598),(1121,138550545711150),(1122,255042247670909128711262617617),(1123,14315123807345938333762),(1124,2072805),(1125,8191345281051921670291),(1126,139104933011672),(1127,12550815917),(1128,12550815883),(1129,2892079),(1130,8191340759860443791502),(1131,8191322725120096682118),(1132,842260551895662682),(1133,8191196638075298168971),(1134,122060220686486),(1135,8781713157803979792559),(1136,14899863727),(1137,1139547611231699122),(1138,13577884585730662596632),(1139,1094504467595583658),(1140,15973753039),(1141,3383631),(1142,2892111),(1143,29319698144468883111927833),(1144,2744607),(1145,1292577078822617102),(1146,510083890288261363375941009422),(1147,3247018808625449844750),(1148,15705260218),(1149,529890930916863476571345960974),(1151,15503966415),(1152,127558852591791),(1153,1071983716652630158),(1154,138550478880798),(1155,130857387450534),(1156,1040453571390849070),(1157,16309330130),(1158,211690075287896078),(1159,12550840490),(1160,2040037),(1161,12550611091),(1162,233653805056080),(1163,16175128798),(1164,9150548926544216793134),(1165,71939609662745970086101127),(1166,67707926414583520707149968),(1167,76171219038350535755956428),(1168,136126905264829674339568550660943521112070),(1169,2028404384168011861222355525255174),(1170,1071985919098314891),(1171,71939757236704607076925582),(1172,1657386792259428369),(1173,9039913523944877555868),(1175,56830298138663674387236916283501125654),(1176,15772426447),(1177,139102986346675),(1178,626466576804567740071324213442),(1179,10552321323361531805710),(1180,16980344941),(1181,8892402629997193986249),(1182,139104664518869),(1183,122060489121946),(1185,981902380739747991),(1186,3449191),(1187,8523395679382482272398),(1188,8412728729038447247554),(1189,999917328870465671),(1190,8412710712439907877058),(1191,8191291231262544814215),(1192,68916852346815081822617794),(1193,9039931536143424225474),(1194,133605830910069),(1195,37887561971742800336353366333617356950),(1196,9187505493132019597506),(1197,16711876713),(1198,8781708621216587301003),(1199,67103463608367792568295470),(1201,8892357587952331268290),(1202,133603213492374),(1203,1612386530046525510),(1204,1094486322431869067),(1205,136903694885065),(1206,4169319985712931749905),(1207,139104932790485),(1208,4464503924087350042638),(1209,9335110969269954388122),(1210,10551947485558790660121),(1211,8966135555399117086874),(1212,1094503914617913483),(1213,68008497365259324939231278),(1214,8670969634171249090758),(1215,1585320401323089945),(1216,139104597319899),(1217,136905574064351),(1218,1080982122229792827),(1219,3247018815222519644182),(1220,3579082729845963309078),(1221,601705055714328446700345352214),(1222,999919527894032538),(1223,1288077324264357913),(1224,133605831098555),(1225,12147933331),(1226,614091105974102072920221810888),(1227,1099011915513651410),(1228,579423041886100376785130193090),(1229,16308756627),(1230,1693488165703065688),(1231,7626787721771730454979234960973912),(1233,1630343),(1234,3579064714900986707990),(1235,1288079525166702614),(1236,139104933011692),(1237,134702725243050),(1238,157786428866640),(1239,3579064711049407315982),(1240,3579064710499651502097),(1241,1288061931101593622),(1242,3579060201952221806617),(1243,1040449725517127830),(1244,8781650092566124912779),(1245,1094473127419133998),(1246,9335124487216131842250),(1247,3023201),(1248,134156727894203),(1249,13577312604388663763017),(1253,1094470377029451822),(1254,16308986010),(1255,14429765767),(1256,1585335794821431325),(1257,138550142787630),(1260,3579064711049407315990),(1261,3247018815222519644185),(1263,8781650092566125297799),(1264,1085498367583994025),(1265,71939277589828545434697863),(1267,8670983146620136865997),(1268,1010189298781407367250928271426),(1269,136905506832565),(1270,139104933011676),(1271,3514711),(1272,73450914385104509913620614),(1273,139104932823253),(1274,194065882890262),(1275,783713756471443502),(1277,999917878962176135),(1278,14429864089),(1279,34156139369260889183813712),(1280,122060220809351),(1282,569519521424225367597751271618),(1283,1139547611231781084),(1284,1071986469457453099),(1285,7969961829222340280455),(1287,15503532182),(1288,6420151532626127347735),(1289,139102986608851),(1291,126455783997608),(1294,1135039063399170219),(1295,15772475614),(1296,1121527164602957993),(1297,623994324130726197704858894538),(1298,4169450606599229603920),(1300,16175161566),(1301,119858445393966),(1303,194071386456144),(1304,136904701575337),(1305,589329584920792352575284904130),(1306,36574175471427285001371728),(1307,134156727894197),(1308,136905506963637),(1310,1855549574514270288),(1312,76171477315282266889027794),(1313,39549036111814773608481483881861759022),(1314,6420169549223660085275),(1315,73148203422957272563351750),(1316,1589837196700745816),(1320,3579082724901046706193),(1321,136905506881717),(1322,319511),(1324,12322843926036474355726),(1326,8892402629447102718157),(1327,73450361095388234645880878),(1328,549711876443434446675911229486),(1329,557125610416078284164277059601),(1330,128654538334254),(1331,557136794935417716433465229329),(1333,8670969634171181908110),(1334,623996742166823858300951838766),(1335,103375480398456633684475911),(1336,8966189606292300816586),(1337,1094504467595583690),(1339,1139544311555596466),(1340,139104530219189),(1344,15973703895),(1345,827043686533867342118183862342),(1346,1657391190909968464),(1349,999917878961684551),(1350,73450914497703298100215854),(1353,41875611074658063816857377124459307054),(1358,8670969634721742938251),(1363,113643491673817066601381971),(1366,8670960626972128403595),(1367,61149315606446410787596211579605885008),(1368,6775144348107096136484854834585618),(1371,65289816484907333759189128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314556,get4 s1314556 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314556 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c1adc10d04a5 0xdec44088bd0713 0xf1c1eb83bb0dc2 0x87c2318777146a) (w 0x1da4066827104e6 0x10c43b7877f0eea 0x1e043bc82ed0ef6 0x10ca066c4830efa)) (q (w 0xb8431d867b02e2 0x9f426e83d507a6 0x1aac1b787770b6e 0x1dcc3ba8769016a) (w 0x176c3b2877f0ece 0x174c3be85d70ef2 0x1a821eac77b0652 0x16dc1c488bd06f6))) (q (q (w 0x9cc10f829108c6 0x33413f83d504e2 0xbf4176877b0652 0x176c3b284830efe) (w 0x175c3bc85cd0f02 0x743b785d30efa 0x33601b84310002 0x199409e82ff081d)) (q (w 0x1ddc1948a3d107e 0x218c1ae82b10ef6 0x2d401a810707aa 0x1d943bf82fd0ed2) (w 0x1e042e9877d0bb6 0x1dbc2eb87790b9a 0x17c401b8431003a 0x4066847d0e3e)))) (q (q (q (w 0x7141078446820f 0x17a416d859d0a3e 0xbb613885310712 0x32e06880cb1179) (w 0x222408480b10155 0x32c1e08291117a 0x28d41e383d70dc2 0x1da4176877b0652)) (q (w 0x1ddc2f884310efe 0x42e9877d043e 0x17343c0838905fa 0x9cc241827108c6) (w 0x1de40668037020e 0x1dbc2ed87650bae 0x226401840ab803a 0xf5c34586930dc2))) (q (q (w 0x137451a855f07a6 0x1494298877b0652 0xecc1da88bd033e 0x1ddc1c480ab06f6) (w 0x9c4139821f08c6 0x10c406685f1020e 0x1df43c08779006e 0x174c2e685d70eca)) (q (w 0x400e876f0bb6 0x1dfc17e87690906 0x10ac05383808003 0x112416589e7003b) (w 0xdfa018c46d04ee 0xe8a01bc2db0016 0x2a43ae40ab86ba 0x32e0e285448163))))) (q (q (q (q (w 0x17343b7846d002d 0x5e00087710f02 0x32e29180cb0a35 0x157a066c1c504a5) (w 0x1dda068c3230a52 0x23d41ae828314da 0x2fc035832d14c6 0x5ac38f86e10d76)) (q (w 0x5c3bd815b02d2 0x17242e5877d0ef2 0x1dc43bf82fd0eda 0x2ea00bc7810002) (w 0x41e24c834d068e 0xa4613982ab148d 0x9c42a484e7123d 0x9fc14788a685db))) (q (q (w 0xddc52083bb0936 0xbfe139877f0eea 0xd1e3c085c90ef9 0x3041ef8a5f1455) (w 0x251451482fe869b 0x2dc250813f0c32 0x29041dd83bf051e 0x1ac1a6846906ee)) (q (w 0x56c0b5871f0d76 0x9c413983df02c6 0x5c23783470182 0x1dc43ba87690f02) (w 0x112c35c40178002 0x17b429b8a6485ff 0x1dc405d877d002e 0xb7421543478002)))) (q (q (q (w 0xe0400580a7069b 0x144421243b59332 0x298c2d5835d1356 0x1d940b586bb1302) (w 0x1da42f683b50baa 0x43b8801705fa 0x9cc138877f0efa 0x1dba1e0c76d068e)) (q (w 0x1dc43b683c112f6 0xf063bf877d0002 0x26042d581850429 0x17b42e887790a72) (w 0xd3c08382730efa 0x5c1e083df0932 0xa440008771068e 0xd1c1e083df0932))) (q (q (w 0x128a148c0010ee2 0x151c44a867d09ce 0xbfc14843478a62 0x1df40008771002e) (w 0xfc450883a48523 0x11b435c42ff878e 0x43b8877d0522 0xf0611182388523)) (q (w 0x16042c1822706fd 0x89e158849f0bca 0x1dbc2eb86590ef1 0x43b8801708da) (w 0x10ac336825487a7 0xf52202c11b07ab 0x101438f89db01ea 0x1d944cc835d0446)))))) (q (q (q (q (q (w 0x1de42eb85d90ede 0xfc4185876d0dc2 0xf4c08383c707be 0x9c400b82fd0ed2) (w 0x43b882910182 0xf4e5338998820f 0x1ac47a80bf0d1d 0x1ddc141815b0e3e)) (q (w 0xad418f82fd109a 0x3041a786bb0556 0xf5600087710522 0x12641a786bb07a6) (w 0x1dfc17e876908da 0x1dc414880c104e2 0x5a43b843d38002 0x211c4cf44058002))) (q (q (w 0x263c3bb8619093e 0xd74205827f0506 0x1de414883a5074e 0x2fc3bf83d10bae) (w 0x58c522813a881f 0x2fc20786630c3e 0x11cc38f84050dc2 0x1de41ea84990be2)) (q (w 0x1dc41e9876f0bae 0x37445e43d38002 0xf562ed8765116a 0x186c30389390abd) (w 0xf5438f806b027e 0xdec426877709ba 0x1aec1dd80b70ef2 0xd3c155888d0bae)))) (q (q (q (w 0x12643b7831f056a 0xf4c3b6846f14be 0x43b880c10efe 0x41c3bd80170522) (w 0xa0c33988fa820f 0xf1c0ad871f017e 0xfc437083df0eda 0x1dc414880c1020e)) (q (w 0x25a416e434f8002 0xd744ed80f50856 0xf1c13887691332 0x1b841ef876d0926) (w 0x1d9432d80c107e2 0x1ddc42687790bb2 0xadc0ad871f069e 0x30417e8107055a))) (q (q (w 0x41e00087710522 0xd3e000815b0ee1 0xa0c3bb854f044d 0x263c30c88ad074e) (w 0x101437083d1017e 0x1dfc17e8769073e 0x1de414880c104e6 0x3f42ed87650bae)) (q (w 0x116c380834f0e3e 0x1dc4083844b0ede 0x67a113c0170002 0x1da429880830a8e) (w 0x245430d408384e2 0x1aec330819f865a 0x20c3bd84dd02d6 0x89c3b6821f0eee))))) (q (q (q (q (w 0x1d941a7871f01fa 0x1dbc2eb85db0ef2 0x116c248844b0e02 0x5c14880c1020e) (w 0xbf43bf80010ee2 0x5e221848c8003 0x151c38f84790be5 0x148c17b8a1c8107)) (q (w 0x191446341078a36 0xb8c113ca83043f 0xca410883cb0506 0x13c444a42918716) (w 0xd3e18f83290ef6 0xb121c5c5490a85 0xe0413e80df07ca 0x179c05485a1117a))) (q (q (w 0x17cc28b850904aa 0x10a421587750ed2 0x11e408d8973153a 0x2ac0b343d38002) (w 0x35c45e40ab8506 0x11e44af89fb077e 0xf0c032868081af 0x73c12943d5829e)) (q (w 0xde41ea80dd117a 0x17443bc847901ae 0x35e2ea87650236 0x1b840a780c70701) (w 0xaf41e78065085e 0xa0c10880ab060a 0x22cc47584790eda 0x2ac1f280d68157)))) (q (q (q (w 0x46c2f985470ef6 0x17543b28a1f0eee 0x22fc1a7844d08f2 0x17243c087690eea) (w 0x23ac3be85d10ef2 0x2ac335848c8157 0xf4c21888bf069e 0x17443c087650ef2)) (q (w 0x1da438f85c90baa 0x1dbc3be80010eea 0x30c1d440ab8ee2 0xc8449040c386d2) (w 0xc041838361064a 0xa0c53780c30746 0xf941ed827c818f 0xb0e07082c281af))) (q (q (w 0x121a1b4c4e50b89 0x28ca1e9c43d0792 0x9f21eac4d1055a 0x10161fa83f187da) (w 0x10b437080f508cd 0x103e1e3838d07da 0xc1c1e4806f00e1 0xc9414180c3018e)) (q (w 0xbcc41c406f8642 0x14cc2b74071872a 0x31e27585c48187 0x1092190c5ad0b81) (w 0x14e42f6401d803a 0x107e4ad8566882f 0x4fa219c53704f9 0xc02074c09101d2))))))) (q (q (q (q (q (q (w 0xa0c4f7865300de 0xc062d185be80df 0x17aa21ac2cb1379 0x28c4223443d8b46) (w 0x22fa229c417087a 0x1dd43b48453018e 0x1a4c20f44538002 0x1cfc3b3877300de)) (q (w 0x17c421a406f8652 0xaf427a801d04fa 0x1da44b7806f0b8a 0x1db43bc877d0eea) (w 0x1ddc25186590ef6 0x105c21e844708a6 0x1e0400087710ef2 0x114e29b85ec80df))) (q (q (w 0x114c13e84f50b89 0x111c037847514c2 0x1dd43b48417087a 0x1e042e887790002) (w 0x1dea037c77d0b92 0x426d84f10ace 0x123433886070b8a 0x1bc21888bf069e)) (q (w 0x1dc43b787750ed2 0x1e042e887790156 0x1be000877d0b92 0x1b8405f887513b1) (w 0x143c207827d07ea 0x1dd43b485370a1a 0xf5419485ed078e 0x153c32c84ed0ef6)))) (q (q (q (w 0x105c22382fd0ed2 0x103e3b68001087a 0x1b841fa845307e1 0x19643bd832911de) (w 0x1db420787770506 0xf1c00087750ed2 0x103e2a784a287e3 0x1da41f8845301ad)) (q (w 0x147a1f8c0010eea 0x2abc2238413038a 0x135c180819d143e 0xa0c0d787770a9e) (w 0x2fc477861f0c0e 0x1b843b686770ce2 0xadc1f284870ef6 0xd3c18582ad07ea))) (q (q (w 0xf1c1f88431117e 0x1e043b2877900de 0x2ac2e485d50ba2 0x43ba87690ee2) (w 0x287a037c76f0efa 0x180432440ab88da 0x114c4b580ba835f 0x1e043bc844b0932)) (q (w 0x43be85c90ba2 0xc2e3b7806f08da 0x1dd44ac803114c9 0xc2c1f0876f0ed2) (w 0x1be3be806f0002 0x2ea185c21904a1 0x170205dc27304ee 0x22543bd434f8b46))))) (q (q (q (q (w 0x30a1f8c31f0652 0x174c03740c392c6 0xeac05a406f8efa 0x127c2a782ad07aa) (w 0xeea1d5c769109a 0xddc23a80b5055e 0x13ac54682ea87ab 0x10f61be858685d7)) (q (w 0x13ac01a82b1140d 0x281a233c7690a9e 0x1da401a84ef917e 0xacc17644ff8eea) (w 0x14b62ad85f285db 0x10922a1c5250bd1 0x281a2b7c2f705e2 0x14944ff45b7889e))) (q (q (w 0x22fc3bd8a070652 0x1da426d82b709ca 0x17be2df83c70eea 0xddc23a856f01ad) (w 0x17f644c848e8beb 0xd22300c2f304f9 0x41bb83e5016a 0x180e03785cd0ede)) (q (w 0x18dc3bd83291505 0x5c428d867b0a8e 0x226c42f84bb0936 0x1ddc14183a30cbe) (w 0xd7417082cb14e6 0x13f405a80350cae 0xadc1a4876f0ae2 0x17341e3877109b6)))) (q (q (q (w 0xd6301876d00de 0x1c7c23c811b02cd 0x2d41fa86e111de 0x270c10f4167878e) (w 0xf4c17185e11506 0x181c3378211090e 0xe8c32f88ad1136 0x173c3b2816706ba)) (q (w 0x1dc43b387730652 0x13f42e6876f078e 0xd41d587770506 0x1db417e806f0002) (w 0x2fc04141678c06 0xd7405a83f50dc2 0x20e1e383a3074e 0x19bc27483c7091d))) (q (q (w 0x59c3bd8083115a 0xbf41d587770506 0x17343b787710002 0xd4301876d00de) (w 0x20e1e98096806b 0xd63c080350691 0x1da406b85370bd1 0xd400085950eea)) (q (w 0x217c25d416780de 0xe8c2c1865f0936 0xe341bf82830152 0x119c05a877706ba) (w 0xf1c17e84db056e 0x1a5a10fc76d0b2a 0x176c1a8876506ba 0xfc43bb8283078e)))))) (q (q (q (q (q (w 0x1dc417e821f0756 0x1bc01a80010b2a 0x59e20081670eda 0x1dbc27f82b70b7d) (w 0xd4000859502ce 0x87e356816780de 0xb8606b85f50b6d 0xd42ca85ef0ee1)) (q (w 0x87c3b7800100de 0x87c21885ea843f 0x403780350b2a 0x160c2ec89ba843f) (w 0x1de410f82e38942 0x1da401a859502ce 0x2ac201ac00100de 0x9a454183a306c6))) (q (q (w 0x19ac29488eb1166 0x1d9c24388c113fe 0x59e19487790e7e 0x12ec068863902e1) (w 0x193c47589450d16 0x87e44c848c82e3 0x5c411380d10d26 0xa0c0b383cb0792)) (q (w 0x157419482eb0eee 0x1e042b887670ee6 0x1dbc1ea876d09b6 0x15e42e040d18ef2) (w 0x151c32b80b514ba 0x20a0b3c76f09e2 0x23ac45988990522 0xa0c2af868b0d26)))) (q (q (q (w 0xca406887770bc2 0x1db40b3877b05d6 0x1d9c3b984db07aa 0x1de43b785710e7e) (w 0x962041c7810b96 0x641338363035e 0xc1404b83a3007e 0x19ac47588b3106e)) (q (w 0x6619484871182 0xd44e980830b89 0xfe03780010ee2 0xfa041c53d0bd1) (w 0x40378035119a 0xfe3a08580806b 0x13d4068c223142d 0x403780c109d6))) (q (q (w 0x1e042e78765006a 0x3041f785c482cf 0x59c000806f006a 0xd406083ef119a) (w 0x1daa000c00100de 0x7201ac00102ba 0x1be184810704ee 0x24da0b3c1b709ed)) (q (w 0x29920b8c06500f6 0xb1c00e41af8aa2 0x1df401a8a64844f 0x99e164827c84b3) (w 0x22f2134c1df03a1 0x6a203ac07700ea 0x17a203bc4f309ca 0x448442918a72))))) (q (q (q (q (w 0xe6c1c8886085d7 0xd464f9827c8613 0x31609e80f90189 0x1592037c2d100dd) (w 0xa2c52340f9937e 0x13418c436384e6 0xeae2a882d50a46 0x218421580a71485)) (q (w 0x21f21e9c2d10aa2 0x3d405383a302e2 0x1544430842b06ba 0x9cc231417185a2) (w 0xfc61ba827c87ab 0x16fc233c4db0ac1 0x1e0401a83488937 0xe94205813a8977))) (q (q (w 0x1de417582e289d3 0x1dfc25d8595006a 0x1c7a171c2590ed2 0xfec06f82d31316) (w 0xfee05b80010ed6 0x9cc549810b08d5 0x21844f1842f04e2 0xddc2a882d1016a)) (q (w 0x42e2a886ac816b 0x176442a89550ec9 0x122c278c66f108e 0x17cc2a887790942) (w 0x1da417182eb0eee 0x9643b880010ed6 0x3641df42e38ef6 0x165c2c042eb86f6)))) (q (q (q (w 0x2d451544ff86de 0x964000876b0eda 0x233425d40b58f02 0x1dfc17183c704b2) (w 0x12ec1e680b48977 0x1e041a4877105c6 0x20d449a8a5e816b 0x1de432d87750ed2)) (q (w 0x16c448c80b5006a 0x1dac17183c70976 0xd612c87710002 0xd400082870ed5) (w 0x2d619e8340806b 0x12f212cc0b71395 0x43b5803508ee 0xcf631d869a85c7))) (q (q (w 0x43b584770ad5 0x12ee05b886c8683 0x12ec09d44bd874a 0x1d9423f871f0816) (w 0x1dac23b876f0bb6 0x176c3b284bd0002 0x19dc335861f1166 0xd043b7876d0916)) (q (w 0x43b5847b08ee 0xf1c46689188817 0x1dac23d840b097b 0xd417183410002) (w 0xf3424740358ee2 0x187c459817085c7 0x1dc424786770cd6 0xd421883d3063e)))))))) (q (q (q (q (q (q (q (w 0x5c6000876b08ee 0xd221a0c4770be5 0x11dc3c0842b05a2 0xd12205c0010ed6) (w 0x1dbc380840b0222 0x1dc43c084370886 0xe0a1a2c0350862 0x27c4db440b871a)) (q (w 0x29242474529814e 0x1dac1a0856a8af3 0x6bc3b5456b8002 0x6be2b5877d0002) (w 0x101c2ed8259130d 0x11fc3b6871f0806 0x6bc3b785f308f6 0x966000876b006a))) (q (q (w 0x233448c847b0be5 0x9641a281af078e 0x966000876b0ee2 0x9622b5c2770a81) (w 0x1dbc000876b0216 0xc6c18f89d884b3 0x22f406e80250e3e 0xa544db8529016e)) (q (w 0xf1206ec0f50aaa 0x164c1ff828b07f6 0xb1c1ee80dd0942 0x10940cb842910c2) (w 0x297c1bb83c705c2 0x10c43b887750ed2 0x11dc1a281af006a 0x376000876b04b2)))) (q (q (q (w 0x1dac2aa834104b1 0xd043b5428b8002 0x21fa163c2590002 0x27321a0c339145e) (w 0x1d413f83150846 0x26441ae837d0c9a 0x123c43f831f0d76 0x1dfc2ec84f10eca)) (q (w 0x1dec2f585890b2a 0xb1c3bc84a10a96 0xa2c3bb84bd02e2 0x96423b80dd0eda) (w 0x1dac3b48345035e 0xd421887710002 0x1d61b283a4806b 0x43b588e90069))) (q (q (w 0x5c6444825081bb 0xd2212cc0bf027d 0x1dac3c080dd0aa2 0x42c06e428b8002) (w 0x42e3b780010ed6 0x1c7c05b807b11a9 0xd741be82ff074a 0x1a7c3b288b31322)) (q (w 0x17ac2c488550bb2 0x152c3bb84a10ef6 0x1dfc3b680dd0aaa 0x6bc06083ef07be) (w 0x12641e983c70ef2 0x49c145810b0896 0x1dac01a80bb08e2 0x63ba87690002))))) (q (q (q (q (w 0x170201ac2830ca1 0x8a411d407b8736 0x30605483808177 0x17ca06ec1e10bd1) (w 0xe5c2d6410b8992 0x21fa145c5bf035f 0x5ca163c33901f2 0xf0a051c02b0146)) (q (w 0xab445f42ff87c6 0xd260288174868b 0x9f21e9c49f0a45 0x94a1eec45908aa) (w 0xe342c043e38222 0x128624f83fb872e 0x7da25ec38d06fd 0x29c21241d783ae))) (q (q (w 0x2fc47b44f18856 0xfac06189588a53 0xfae1c689428187 0x148c28e82f105b5) (w 0x178647683028b6f 0xfe61fc827307f9 0x288a116c33d0459 0x93a19eca71093e)) (q (w 0x122a1fec253014a 0x3f409e45ef8cd6 0x1e2c11188008beb 0x10a2301c5cf0b92) (w 0x6440f44621917e 0x18e629285648c6f 0x18fe1dd80a30785 0x19160dc860b03cd)))) (q (q (q (w 0x10a2319c63303d1 0xf0a324c27d072a 0x2840bb440b8816 0x10ac1c786008c9b) (w 0xa7a155c2ab085e 0x18061e283bf055a 0x161a32bc3770b0d 0x196e1bb85810462)) (q (w 0x8f2324c98d0c91 0x5cc0fb46658346 0x13743f9466782ea 0x19ce0ae87fc8cdb) (w 0x146a33dc5551235 0x1362134c52304d2 0xaac18c467f852a 0x61405d42ab863a))) (q (q (w 0x1a0611e81a9063b 0x17a4347c2f708c5 0x244440946998bd6 0x1a8611885e88d37) (w 0x1aa615b82af0785 0x9a21b3c51306cd 0xbdc29046ab8a8e 0x1712356c2cb0856)) (q (w 0x1aa613e80d70d52 0xa6013802909b1 0xf141df828f0c91 0xffc1df464991ba) (w 0x1b9e32286768d73 0x193238ec5950b7d 0x3543cf474181b6 0xb426c475d81b6)))))) (q (q (q (q (q (w 0xe041c7842a8ecb 0x1d740a74769897e 0x1e060f085408eeb 0x1d0411c48378bd2) (w 0xe3c1c04741847a 0x9f41b886209073 0x1134509862090a7 0x17b2226c93f04e6)) (q (w 0x16c49146218a7e 0xbc4291405980b2 0xcb4328405b8a3a 0x1b403986b490b7) (w 0x1c9c03486c290bb 0xa0c182485d90ba 0x218e196856690bf 0x123a438c3291449))) (q (q (w 0x10aa43ec3290bc2 0x220623682cb0892 0x1e1439380fb0e09 0x1cdc07d8712911f) (w 0x14d428e48a78f26 0xa0c18345358a8e 0x2572183c7cb1032 0x80c36948b58aa6)) (q (w 0x34003863c916f 0x7e400348c19022 0x7e446048c783fa 0x7e43a248d583fa) (w 0x1c3a148ef83fa 0x23d6008878d001a 0xe0a47bc11704a5 0x18d247dc419071e)))) (q (q (q (w 0x443988007001a 0xe6c2d548fd8e62 0x246e2f689098bd2 0x1fe03c807f0301) (w 0x105a490c5730539 0x1362484c5391212 0x23b4247492384fe 0x24d649e85aa925b)) (q (w 0x75417b854d0a81 0x24de44985eb0bd2 0x77c2a0854d03a9 0x24dc13b839b0bda) (w 0x7dc0e081d6926f 0x24f629c851c8383 0x1f2a2d4c9350b51 0x1c6249ac32b0672))) (q (q (w 0x1b624a0c4370872 0x1bb24a2c71707ae 0x17ca4aac7f307ae 0x10e4381495b8aae) (w 0xbc205495d8f16 0x263416e440b9296 0xcac247494b885e 0x25862a985b692bf)) (q (w 0x135a4b4c11b04a5 0x21c0a7496b8a9e 0xe0c35c49738c9a 0x94a35cc27104ee) (w 0x110c3fa497b8386 0x17b24c5c9410e12 0x1524253499f83be 0x214403a49a18a8e))))) (q (q (q (q (w 0x26de17b854090a3 0x21a24b0c1cb12c1 0x9cc23448698aa6 0x262c21d49bb84e2) (w 0x17a44db85ea8877 0x26de1eb82c69317 0x118a4dec1df11f9 0x11741798625117e)) (q (w 0xadc26f49bf8736 0x17fa4e1c5bf0b82 0x270c2d6839704e6 0xb5c087842a8bff) (w 0xd5c1388358821f 0x26ac028825086af 0xca424643598462 0x271e26e8560938b))) (q (q (w 0x1caa4e4c57b0945 0xbfa4e5c7390ba6 0x152449d42ff88de 0x17a44df85ec9277) (w 0x274e2eb8734937f 0x17a24eac0530241 0x11bc16749d78a62 0x27760888428859f)) (q (w 0xe0c5238005053d 0x12f606b84bc93c7 0x23f24f2c4370e55 0x16042cc89ef833a) (w 0x288447e49f9893e 0x127c2a7859913ff 0xeae23b83aa9407 0x280c2c1821d13fd)))) (q (q (q (w 0xfc2501c49f0a9e 0x71c53886350592 0x1cc43928a0303be 0xfc614682990a9e) (w 0xb5413e83750c69 0x1c941f8852300b6 0xa6424f854f0e62 0x13b426943f1851a)) (q (w 0x14ec4fcc9f911fa 0x166413e82c914e6 0x1c941f885810b2e 0xa3424f854f0e62) (w 0x14ee2e6872a87e3 0xeac1bf4a0386fa 0x1cf45208a030c6a 0xb2453982f50a6e))) (q (q (w 0xeae24f873104ee 0x148c4f885db0e41 0xdd4395863505aa 0x1d842a7872506e2) (w 0x278447e4375893e 0x29cc291833d03be 0x1cf24f8c49f0a9e 0x89431a4a038b9a)) (q (w 0x166c4f882d5140f 0x1d841ba85810b3e 0xa341f883ab04fa 0x1cc439282950532) (w 0x11d4324428d893e 0x8944d18634852b 0x141bf437580aa 0xdec31a43ab853a))))))) (q (q (q (q (q (q (w 0xb2c1d543f18536 0xdf431a464984fa 0x192413882930cfa 0xdd42c3876107e2) (w 0x1cc4392851100aa 0xdd6146849f0a9e 0xdc1be82d70c69 0x8c429c89ee806f)) (q (w 0xdc2c085871482 0x9cc14782930ae6 0x16c28e828d0e62 0x19f624f854f06ea) (w 0x29405082950539 0x14d427d4295800a 0xa6c34e8a330306 0x167c2cd82950c6a))) (q (q (w 0xa3416b83710b02 0x19f413e87610a3a 0x1cc42a7837500b6 0x280a14ac49f0e4a) (w 0xb6c001829d0b26 0x19f413e82950e56 0x1cc4392837500b6 0xa56146849f0a9e)) (q (w 0x164c2c0859f13e1 0xa6e24f827706de 0x23f21bac21d0475 0x29041db8375141e) (w 0xa7414d827d0a6e 0xa3439887250006 0xa542918a7303be 0x29021dbc49f0a9e)))) (q (q (q (w 0x1c941f8829b0866 0xa54539849f0e62 0xeac29b8a408537 0x1a721d5c49f04fa) (w 0x148c53981df043a 0x127c3b082770a9e 0xc9c191822c8867 0x22cc303869f0abe)) (q (w 0x1b6c1e883a30cbe 0x16041ae839301e6 0x177c298859b0e6e 0xeac1c284a10866) (w 0xa7426d8023005a 0xedc14d87291466 0x1cbc39187310e4a 0x9fc24f854f0ae2))) (q (q (w 0x149439d828d0e4e 0x1a72011c29514e6 0xdc42c0859f0b36 0x6dc27d432384ee) (w 0xa74191827d14ba 0xa3439887251466 0xa542918a7303be 0xc8e011849f0a9e)) (q (w 0xc8c2f180510535 0x153c14a85230046 0x173c39e4023893e 0x8742c1859d0537) (w 0x73c39081b111fa 0xa542918a7303be 0x127c2a780230ae6 0x2942f2842c8647))))) (q (q (q (q (w 0xdf42c085871482 0x77c2ce89ee864f 0x127c2a7852314e6 0x2a4051823a870b) (w 0xc9c01f83851482 0xa4c2b983230c6a 0x29cc0118273051e 0x153c3988725052a)) (q (w 0x28c447e4023893e 0xdc539852303be 0x153c13882ad0526 0x16642cb828d093e) (w 0x13b44de42958046 0x1924519805b14e6 0x1c941f8829504fa 0xa3424f854f0e62))) (q (q (w 0xa5601185990b2e 0x153c53981df13f1 0x14ea191c023093e 0x9f402d83230596) (w 0x165c2a787310e4a 0xc8e24f80230b32 0x161c1918293140d 0xa5639e849f052a)) (q (w 0xb6a191c49f146d 0x9a4324841d04ee 0x16042a781c1143e 0xc8c47e8223093e) (w 0xa40178a3309da 0xfc405486350526 0x1c9414a85810b06 0xa3424f854f0e62)))) (q (q (q (w 0x224c47340298046 0x87451088fd0a72 0x127c2a785950b06 0xecc275829c8383) (w 0x160425e8a1f0b7a 0x2c00187310e4a 0x153c29182d700b6 0x8c0e08029038e)) (q (w 0x31a134c28d093e 0x9a42cb827d055a 0x288447e81c700b6 0xa43988725043a) (w 0x127c2a780230382 0x9f41478036818f 0x1cc4392852300b6 0xa4001828d0a9e))) (q (q (w 0x1d842c380230382 0x27fa01bc49f018e 0x160c2cc8037038e 0x8c0e08029018e) (w 0x9f2011c49f0a9e 0xcf2014c53309ce 0x167401484fb04e2 0x8742c187610b32)) (q (w 0x1540e38a7311fa 0x13640da87310e4a 0x8c426849f0a9e 0x1364051865c806f) (w 0xdc24f854f0046 0x69c31a40c78e4a 0x160a134c0a90383 0x136401b8269018e)))))) (q (q (q (q (q (w 0x31e011849f0a9e 0x70626c82250381 0xdc0e080c70b0d 0xde011849f0a9e) (w 0x6d429c8a7911f9 0x1474011884d09b2 0x31e2a7849f006e 0x31c02d81e10a89)) (q (w 0x153c24f80370a3a 0x706501872a818f 0xa447e821d0ec1 0x1cc439280c70a6a) (w 0x8c42684d9036a 0x153c24f80370a3a 0xa616883188047 0xc5a01bc29b0e41))) (q (q (w 0x8e2063c3150be2 0x155427b426982e6 0x24643b8428d8a96 0x1e5c1e886e28527) (w 0xa6e2a685f2852b 0xa763fc83cd0d35 0xc561e683d10ddd 0xc5437d83cf1005)) (q (w 0x1f541eb86ea862b 0xc660548228862f 0x218a191c2310afa 0x9dc1aa43278c0e) (w 0xc5c3f0433d84e6 0xf3c3de4317862a 0x8c411c43858dd2 0xeae46b879e8727)))) (q (q (q (w 0x17ca1d9c5571205 0xabc50243b783e6 0xf3c37a43f18776 0xf3c400441d8ffa) (w 0x28411444338df2 0x17ca250c23d0472 0xce400b44bd8aa6 0x5940af86b50dfe)) (q (w 0x18617d8060802f 0x79c1818a090e69 0x1c9c42e832b110e 0x23f217dc71f0d6a) (w 0xeaa273c20f0412 0x37c44581170226 0xeec15785c48a77 0xf1c2e28316855f))) (q (q (w 0x12c41fb85bc8abf 0x165e13a84b504f6 0x167e21884290875 0x123a324c9390ac9) (w 0x994252465d8652 0x197e1328678894b 0xfaa051c2630145 0x29c47d43eb875a)) (q (w 0x137e25884de814f 0x297233cc4751069 0x154c46f467d8a8e 0x1a7e06f875c8d3b) (w 0x251a3aec47d1115 0x443a2483588f6 0x221e23b815c8e8b 0x1a4233fc5550cfd))))) (q (q (q (q (w 0x11ec1b14691895e 0x1dd63ae877486c7 0xaba445c1891211 0x22a44cc42af87ca) (w 0x237e4858a409127 0x1132061c5470185 0x24444e1444d84f6 0x12ae255852a91cf)) (q (w 0x1ba1a3c26b068d 0x11dc155406f8aa2 0xed645483b48557 0x22a295c8dd12ad) (w 0xb6a044c0890006 0x22e28d851d00aa 0x25f247dc46d13cd 0x63c3a2490388ee))) (q (q (w 0xd8e1f283628e8b 0x14ea229c44f08a5 0x153c158453b88fa 0xd1e13883468563) (w 0x5a037c47700dd 0x11bc295401782aa 0x24260ef85408a57 0xa0c195806d0609)) (q (w 0x14c20d82de9233 0x23d63c688f4928f 0x160e3b085af0b05 0x48600180050241) (w 0x16be3e8832b0dad 0x255e359832b0e09 0x22a4bec0d51325 0x268e13c89998966)))) (q (q (q (w 0x140d449bd895e 0xa0c40f49c38452 0x9411e49e78fa2 0x27c60d188e693df) (w 0x344fcc18f02e5 0x27c64f8823c93ff 0x134e269857309f5 0x281e396816b0d69)) (q (w 0x20ca504c329065a 0x1ea2506c81f09ba 0x1ea60078853117e 0x9dc1c783550931) (w 0x11c4470485384e6 0x146c02a81d091c3 0x12942684a0f8a3a 0x284e27285be9423))) (q (q (w 0x2856364832d0f81 0x8ea50cc21b0471 0x1cea50dc5bf0462 0x287626d84dd0b7e) (w 0x1512510c21d0471 0x20ba02dc51d00b6 0x199a511c81b09ba 0x63c463800d0022)) (q (w 0x192a333c1f903fa 0x204c003800d0022 0x248649084d8944b 0x18a45dc0d51175) (w 0xbe602b842705f2 0x1e7c34f847d11b9 0x11b421544278012 0x1e7e10787448d3f))))))))) (q (q (q (q (q (q (q (q (w 0x289e10489110432 0x1a9a515c09f04a1 0x17b2353c005013e 0x185c0914a2d8896) (w 0x160c0ce84a69467 0x28de11183c1146b 0x20e29e85a90105 0x135251dc45907b1)) (q (w 0xcdc2554a3d89b6 0x3440d883c0866f 0x20442c588148957 0x440bc4a3f9026) (w 0x29062578007001a 0x5ca521c2190e89 0x29160c7800d0022 0x291e369832d0f99))) (q (q (w 0x48a524c1ed121d 0x292e1fe825300a6 0x32a526c33901f1 0x32e132826104da) (w 0x4b405680af00b1 0xddc2c040ad825e 0x4b61bb89fa815f 0x12fa097ca430ead)) (q (w 0x86447744bf85ae 0x147c2078520949f 0x81c1068a42881f 0x296e04f825494af) (w 0x8ea30bc61704a1 0x297611183c10056 0x66c52fca430475 0xadc2e04a618056)))) (q (q (q (w 0x29c2f54a6389ee 0xab44a64a658d12 0x25361df83c511ba 0x299e0e288771115) (w 0x16aa534c3d100e9 0x15ae4c5891b0ad6 0x292a536c56f0a81 0x16843514a6f8836)) (q (w 0x14fc0db8a428d47 0x29c629185408a7f 0x1712013c02713dd 0x38a159c2b50566) (w 0x29d61f089ef87e6 0x29ee11182190b59 0x246a53ec5530a45 0x8ea53fc56b03c2))) (q (q (w 0x68c11c4a8381b2 0x8f40ce8a42950f 0x6744904a898476 0x3bc1d780e29243) (w 0x6dc0d885c5047a 0x1ce2546c2511486 0xa2c2e24a8f8b92 0x25a548c4f30517)) (q (w 0x8c39a40978506 0x2a4e2e485cb0e72 0x752474c55511d1 0x2a560ef85570a16) (w 0x1bc400680110dbd 0x19a254bc6f1000e 0x202c008800d000e 0x2a6e0cc823c9533))))) (q (q (q (q (w 0x2a7e008800702e9 0x2a8623a847b0f7d 0x4400680070e8d 0x17643c24aa38f8a) (w 0x1222554c7c9154b 0x122603682c10bc2 0x1d0411e80cf02d9 0x2aae07d87088bc3)) (q (w 0x16fa557c13d110a 0x9a2558c5e90ada 0x340038209031e 0x12d42d187450022) (w 0x2ac6104820f1562 0x34559c00704d1 0x2ad63a2818f0022 0x343a280111565))) (q (q (w 0x2ace0c785b10d36 0x1af43c284390911 0x1e44381878b0f12 0x1f0416087e48913) (w 0x2aae0818aaa9573 0x1e4255dc06d0f99 0x1d3a55ec5d50ba2 0x2afe0068011000e)) (q (w 0x1b8c39080bf0f0d 0x79c43d88849583 0x2b1600680149587 0x79a55fc7f9157d) (w 0x4446048d391a6 0x79c44e8302958f 0x2b0e0348ac2913b 0x120c3c2832b0911)))) (q (q (q (w 0x253421444898d7a 0x263623a8377131a 0x2b264e2807310b1 0x21da49ec1c51279) (w 0x28ac0b94acb838a 0x8e411d802b06b2 0x1cc4864acd8462 0x2b462ed87e4959f)) (q (w 0x2b563e08ad388ee 0x1dc40a4872d159e 0x8ec05b82390322 0x1e9c566878b0462) (w 0x169c05a889495af 0x12d425885bc8b4f 0x98c13788de8b7b 0x70c43b4ad984ca))) (q (q (w 0x197c28a81d495b7 0x154423b802895bb 0x2b7e034813c8053 0x6f45614ae18206) (w 0x2b9616b852295c7 0x9f24bbc97704f9 0x3d418945738ae6 0x10dc2464ae7891a)) (q (w 0x2bae221870695d3 0x1702576c0730279 0x3d415543f387e6 0x2bc607d870695df) (w 0x14ce29982c90a3d 0x1d862c3876106fd 0x11b413b8449044d 0x112619c8ae8844f)))))) (q (q (q (q (q (w 0x1f6a574c4110b09 0x17543ef4af38bb2 0x2bde276871c95eb 0x17aa57cc545081d) (w 0x130c0634afb917e 0x15ca261c1d1009a 0x15ce2a7849f0b36 0x25ae4b584a509a9)) (q (w 0x147a57ec87b03cd 0x8f257fc1dd03c2 0x8c42ff4b018c6e 0xe3c4a14b0391ce) (w 0x16742c2823b0822 0xadc0b34411843a 0x298a2c2c8cd0e3a 0x15ca4a1c3010b46))) (q (q (w 0x1cc44245738a6e 0x10f6112843c94c7 0x4fa582c1990941 0x142400e4a5594aa) (w 0x81450b4b078b42 0x17343f64b0989ca 0x17243f84b0b8b96 0x219e1958866961b)) (q (w 0x123a030c0610269 0x7241ad485990b2 0x2c4613f84d6961f 0x12341e6832b0f9d) (w 0x18440824b138916 0x21ec0f541058bf6 0x94a2fdc1b9027e 0x17343f2461183be)))) (q (q (q (w 0x96c1d4487b823e 0x11dc363425784ae 0x10b212dc06910ba 0xf1c2f74b158702) (w 0x100e20189868bdf 0x66458181fb1485 0x2dc000823d0cca 0x244409e813b00d2)) (q (w 0x2c320fdc22301ea 0x172441149878b9a 0x11e43844b0d8b96 0x2c5e4a084430dfe) (w 0xa041e583251349 0x122c1e686d48503 0x255c17143259626 0x16bc17149578e2e))) (q (q (w 0xc944ab84431066 0x1b0c19486d085c7 0x13cc5214325926a 0x77412949358412) (w 0x324d2ca4312af 0x174c418435986b2 0x206a589c9870fea 0x217c4ab80b71512)) (q (w 0x23ac0fd8b19827e 0x123433b866b0c3e 0x1b4c195806b0886 0x24442e487cd0e2a) (w 0x2c6e1118b1308ee 0x255c05b8a89103d 0x23ac0fd813f10be 0x244433b866b0c3e))))) (q (q (q (q (w 0x69c58141fb80d6 0x32c55688a50bc2 0x17142e089350102 0x209c0fd848f078e) (w 0x1f442d788310ba2 0x2c4c23b8b1b0dae 0x5940af839f0446 0x18f20fdc9111226)) (q (w 0xd6458dc8a50b92 0x17142e0861d036a 0x8e446780ef019e 0x244c48881fb0476) (w 0x1a4333800083f7 0x3d458c435980ca 0x19ac4d8861f11d6 0xf34195806b0cee))) (q (q (w 0x1f34369881105c6 0x2c4c2e48477105e 0x2a244f34b198446 0x4fc1828957016e) (w 0x26c430f88eb01ea 0x1f442d786770cd6 0xf34589847705c6 0x205436b883306b2)) (q (w 0xd6611182191632 0x25e424580f513e9 0x1fcc3a687ed079a 0x10ec58985cb0b9a) (w 0x27d61ac823b016e 0x7f452481c913f1 0x217407a800104aa 0x19dc30f813f0276)))) (q (q (q (w 0x2dc467823905c6 0x3f44c449f98476 0x20cc3fa83cd1313 0x11dc21d89f50e32) (w 0x8ec05b80cf13f2 0x5940af81fb06b2 0xd220fdc91302aa 0x8ec128824f019e)) (q (w 0x5540fd8725120a 0xf3441541fb9226 0x27e6301880493eb 0x8ec06788d10e9d) (w 0x7ee0fd89f91226 0x5460a8847908c9 0x29ea58cc13104a1 0x2a2426f4b1d8736))) (q (q (w 0x3bc1fa8935047a 0xfd62e085bf1222 0x2c741fa83591209 0x10544ab816502a2) (w 0x9440fd815f08ca 0x7ec0af8465082a 0x10544fc825082a3 0x7ec0a8815f08ca)) (q (w 0x7ee15b83f682a3 0xd662e085bf072a 0x20821fac00f03a9 0x2c4249ac7c910fa) (w 0x71429a4b118322 0xf400d81048a6b 0x4fc1d283a70132 0x19ac30f88b3131e))))))) (q (q (q (q (q (q (w 0x4fa00dc0bf0cee 0x2a7a01ec0bf00e6 0x26a204cc18f001a 0x48a0c7c9ed0d1e) (w 0x208a54fc011001a 0x99a58fc5d30bae 0x1ce2133c51b04c2 0x14c44124b218ba6)) (q (w 0x174c4174b239056 0x2b3656685e8964b 0x1f324c4c4391311 0x752593c7c90ba2) (w 0x2b1a594c24f11a2 0x26428e4ac79022 0x1f22595c5f11482 0x1232596c7bf0bae))) (q (q (w 0x94c21881b911a6 0x14440ea48d38bda 0x1a24308842d00aa 0x4442f582510bda) (w 0x147a216c3e308a2 0x22aa288c5f105ae 0x184613c827b08c6 0x2c8a344c5d11015)) (q (w 0x15aa597c82f0ba2 0x2712598c253039e 0x1fba517c329145e 0x1b1a599c82d086e) (w 0x27259ac6d7086e 0x279439e409d873a 0x1c4c07e87ee873b 0x11163f3844493cb)))) (q (q (q (w 0x95252cc65514b1 0x123212ac099153e 0x3d44e64a9f8862 0x11fc23b81c0966f) (w 0x2ce647589188383 0x194c18280c513d1 0x2b3c31883a10c12 0xf241e5807303d2)) (q (w 0xe862e787f4818b 0x16ca1e4c19d0941 0x5e21e5c4ad0952 0x88c52e876111a2) (w 0x99412f84d0895b 0xf1c242841e89a3 0x100a242c695083f 0xfb40c74403880e))) (q (q (w 0x22cc274418f919a 0x101e33b866b0c3e 0x100e20384030915 0x88c52e81790ec1) (w 0x1fb42e887f0880f 0x290c50b44e9963e 0xc002812293d3 0x2cee2e987de963f)) (q (w 0x174c31e4b3d8fa6 0x942203c4070e9a 0x1d1412a4b3f9486 0x47c08e874684ab) (w 0x9441c488888e8f 0x1c0088ac49683 0x2d0e1188744958b 0xe82134c17704d1))))) (q (q (q (q (w 0x21343e343a18bb6 0x19dc52c848c968b 0x2d1e10e89fc94b3 0x93c468868302e9) (w 0x17c424f89209693 0x2d3653d85c09697 0x2d3e23b847f0e55 0x2d3c39384790f7d)) (q (w 0x2d4e2e8873896a3 0xc0a2dbc5f10b6d 0x4c31e45058a0a 0x246440e4b558012) (w 0x2d66350891a96af 0x25a5adc1a702fd 0x208204bc8eb1166 0x209a5aec82d0b96))) (q (q (w 0x2c2e58587f50bae 0x2640068a410b6d 0x17b25afc47908fe 0x27244734b6188a2) (w 0x25c1c383a296c7 0x642b3868b1166 0xa0c1e6832909ba 0x3c13086aa8033)) (q (w 0xbbc2f6409784ca 0x17c404585f10a36 0x24f62f8893c8d57 0x99e13e853704cd) (w 0x16fa5b2c4f504f9 0x6444914b678b32 0x2da62bd85be9247 0x85e35585f1042d)))) (q (q (q (w 0x1aae47a85d91531 0x2625b5c4630bd9 0x217c3994b6d83ba 0x17644114b6f8e4e) (w 0x94a55ecabd0f2a 0x10c420a848b0dce 0x23243cf856a8dcf 0x1f7c2e887da8ad7)) (q (w 0x2dc62e888268f3f 0x25b25b9c0fb0279 0x2dde1608b7581fa 0x2de63a280110ec1) (w 0x1e4439a8ae10d9d 0x1c440398b7295c3 0x2dee3c887c90e6a 0x1efc3958073155d))) (q (q (w 0x24643674b7d8f12 0x246435e4b7f902e 0x2dfc2ec8b818f1e 0x10e444f85f496ff) (w 0x1e5c2ec88248873 0xf345c2c8cd1707 0x17643904b87878e 0x6244c54b898e6a)) (q (w 0x8243a28b289717 0x14140f34b8d841e 0x19dc335860b11d6 0x4f45b787288a0b) (w 0x19dc335861f11d6 0x2e3e3a2876096df 0x2de623c847d16f1 0x1e5c5c8c5cf1065)))))) (q (q (q (q (q (w 0x2e5627284a69727 0x2df25cbc5cf0f21 0x172c3cc4b998bea 0xd4c48f4b9b8bb2) (w 0x9d613a82790962 0x1cf21a9ca4116f1 0x1d12258c7350b96 0x3ec4d8491f8c22)) (q (w 0x1b3c3ed8711079a 0x1e443e488250e6a 0x2de423a87ec96f3 0x1b3c388832b0872) (w 0x27f25cec7c90e6a 0x17aa55bc0d3156e 0x602208c59d0822 0x9bc1ca838f1416))) (q (q (w 0x18c16c846300ae 0x8c42f585e905ee 0x27f4092823d0436 0x27f448f847501a6) (w 0x1044355426f88ea 0x83c0e9826f157a 0x554044815f0412 0x107c4e2426f82ca)) (q (w 0x20fc4d886070cd6 0x2dec5ce80fb0c36 0x208439a86cf0e22 0xb6642e87910f92) (w 0x2e1c282c505091d 0x2af42ec87850f0e 0x2174137832505b2 0x57c000815502ca)))) (q (q (q (w 0x9bc23a88f884df 0x6140c4821484df 0x247e54f85ec85b3 0x2e6c3c885cf104d) (w 0x9d2137c26f1417 0x1cc39042758be2 0x6c411e4a9f8f0a 0x2e3410c8b28970f)) (q (w 0x2e764648b8d8412 0x5945ce82751719 0x25ec546427584de 0x2324067864d023e) (w 0x25ee4898b4902aa 0x7a406285fd0c61 0x1f6c4bd823d0322 0x88c3f68a7f08ea))) (q (q (w 0x1cd43888b490872 0x1eb440487550f5e 0xc940af89130f92 0x3160b2815510ba) (w 0x2d244bd822314fd 0x17445aa45fd9226 0x994131800f1322 0x55406984810bfa)) (q (w 0x271439b40c5818a 0x17b409e84310e4e 0x784304889901ea 0x7a4521863112ae) (w 0x8ec11e81910362 0x55416c885d018a 0x9bc00088c902ca 0x110c56440c584ea))))) (q (q (q (q (w 0x1f743f187070f7a 0x1ca43aac0b701a6 0x2c5c39e47ad81a6 0x226407a848d027a) (w 0x85431889570c12 0x8f40c881b103d2 0xc9442e81510f5a 0x9d4062815502ca)) (q (w 0x42f8826f02be 0x1cb407d8660818b 0x9be0af81550e16 0x824107812f157d) (w 0x1ff43fc85d90f16 0x9d62ec878a825f 0x25ee06288098ffa 0x17b2546c9f90471))) (q (q (w 0x255c5aac1e1082a 0x17f411e81b1157e 0x1f9423a87d502a2 0x59436482d916ee) (w 0x57c0aa870b0e5a 0x1ff409787ff12f6 0x17c406287a70f82 0x4be2ea8738818b)) (q (w 0x10e22fec3a11145 0x2e64381497b8652 0x176c3954b8d955e 0x192443c4b998e42) (w 0x181c335848d0862 0x1d8a5cfc61b107e 0x20c25d0c8f50b9e 0x1e525d1c5d50b9e)))) (q (q (q (w 0x2e965d187990b92 0x1c6439e80fb12d9 0x173c3e8882d0dae 0x17a4177892a974f) (w 0x2eae2e686c69753 0x29042f889a304a9 0x268e5d586d684ab 0x234c0dc852510e5)) (q (w 0x4f407a89e504a6 0x1b9c49c4873973e 0x1ad439483cd058e 0x1b9e23a87370e76) (w 0x2012469ca930e79 0x2eb63c58bab8b9e 0x1c0a469c90d11a5 0x173c3e84baf8b9e))) (q (q (w 0xc0c47680169763 0xc94393873d0e6e 0x3240b9401782ca 0x23b611d82390d06) (w 0x2ece11e85e10c99 0x2ed635e80fb0d65 0x14c43088b430bd1 0x2ea42f64bb78412)) (q (w 0x2edc10a81e115fe 0x17c424089fd0bfa 0x5940af80c502aa 0xc7c10f86309753) (w 0x6e449d819103ca 0x8c428f84a30472 0x104c45f8ad70b3a 0x17a42578a410862)))))))) (q (q (q (q (q (q (q (w 0x17c429882170bda 0x79610480970002 0x285c05b819111a5 0x2ea40f2823b0472) (w 0x554000816510ba 0x2e8c3c34217818a 0x15b410e85c505c6 0x6e429185111482)) (q (w 0x82423a85f103ce 0x20fc317866b05ae 0x2174482813f0c36 0x2dc0778bad02ca) (w 0x87e0b2823d1766 0x170420284a30cf9 0x2bc43c345239426 0x8c410e85228adb))) (q (q (w 0x15b2291c9110e8a 0x182444c813d05c6 0x19f431881e88cfb 0x148c5d6885d120a) (w 0x79410b821f0322 0x21740af80970412 0x4062815502ca 0x1f2a0f2cba908ea)) (q (w 0x123c181867d083e 0x21741928017091a 0x5e44c865302ca 0x1f043c5826f0d91) (w 0x18b4304868b002e 0x17b40c881e90c62 0x98420988ed1766 0x78457f8511057a)))) (q (q (q (w 0x11d40f2821503ba 0x57c0b2885d1752 0x3142f8800102aa 0x7145258afe802f) (w 0x12044fe821904aa 0x2b3c31a41e58be2 0x2dc0c88747117a 0x8e4341825111a2)) (q (w 0x23240a842178476 0x8642f88a430e92 0x3342108afe843f 0x7945408217043e) (w 0x5c489815f02aa 0x123200bc0c50be2 0x22645be8aaf12ba 0x2e640f486310c12))) (q (q (w 0x1e2a0f2c85d064a 0xb5c0be421f95a2 0xf341a0425584c2 0x1cdc35a87290e76) (w 0x1ccc00c873a84df 0x1c6c39187370e52 0x246440c44218e4e 0x15943e586d10fba)) (q (w 0x79c0dc851f0a4a 0x186c303862f1136 0x17c41928421027e 0xd2288c85d09fa) (w 0x1c2c3fd8a1501f6 0x1cb43ff86c90faa 0x100428887c10f16 0x2d2c24082550b8a))))) (q (q (q (q (w 0x34c06480ef0ae2 0x6c411e84a1016e 0x40af820f036e 0x59424e8185018a) (w 0x2e1a01ac01702aa 0x17243ef40c581a6 0x123c4fa87dc8a23 0x20fc303866b0aca)) (q (w 0x2174373813f0c36 0xa4c1634523864a 0x120429186bb0ef6 0x1d3c08f8b308527) (w 0x12045ac85250526 0x43d687d48527 0x3bc2e2829302a2 0x85c1e0823d016e))) (q (q (w 0x120410781b70362 0xd4489815f018a 0x60c24e816502aa 0x5e2f88017030a) (w 0x14ca01acae10fd9 0x118c25182c90986 0x283c595815f0b3a 0x12d405a88950412)) (q (w 0x14c42f685e90736 0x2d604b84770be2 0x17b42f482c91255 0x59410a81e115fe) (w 0x262a062c4770be2 0x2d3a149c1890b3a 0x10e2164c47f13a6 0x1f7424ec33900d2)))) (q (q (q (w 0x1b1438387290fa6 0x11fc5908b4e8987 0x96c19c88728a47 0x12b2299c7ef0d8e) (w 0x11ec5cc85231226 0x23e231ac47f08ee 0x2d600b8477016a 0x290c06788d1080d)) (q (w 0x11ec05a891314be 0x11dc0af86110412 0x63c27440b5802e 0x16a443b88f8831f) (w 0xb640af85e9031e 0x8540f080c503ba 0x11dc0af8165016a 0x130c3b640b5802e))) (q (q (w 0x1f4c2ed8786818b 0x101e10780b4831f 0x130e43f8857155d 0x6c42e280ef0479) (w 0x12743c945a9836e 0x12762ed86bd0e06 0x1b1c12d83cd0985 0x12743c487ef0fe6)) (q (w 0x100a24ec47f08ee 0x8f459280b7079a 0x244c25681b10a66 0x11ec31a85a9093a) (w 0x11fc0af816508ee 0x400b8407016a 0x11ec0b28407018a 0x57c00b847f08ee)))))) (q (q (q (q (q (w 0x3162ed878a816b 0x176c40083c10f15 0x18bc0f481910ba6 0x1b2403485f50c36) (w 0x11dc39687e502ca 0x2d43b8815f0e16 0x54205ac01708fe 0x11dc2fe41518be2)) (q (w 0x1f4c2e687e2880f 0x2d423d85fd02a2 0x1e1a00bc01708ee 0x17aa05ac7e30b9e) (w 0x12762d1815186b2 0x130e2e985db0f29 0x14ce37685db0dc5 0x130c3c485d50fe1))) (q (q (w 0x1b8c53186da8987 0x27b22d4c6e90dda 0x1be231ac59506b2 0x100a329c6ed0ba6) (w 0x21fa373c0bf079e 0x1b1c3f7813f10ae 0x2cf41e786e704b6 0x2cf2391c47b08ee)) (q (w 0x18d423b8723017e 0x120c0f1801708f6 0x2ac431a81610ca6 0x11dc24181e3002e) (w 0x83c3a4472388f6 0x17b42f5853d0b3a 0x122c43f84310fba 0x4f459b87868e8f)))) (q (q (q (w 0x1d1c33b861f110a 0x1d1e0b086c500d2 0x1db60088a41171d 0xcd417383870889) (w 0x20fc335848f0916 0x96c3638971027e 0x1d32173c7a1017e 0xcd6008800d000e)) (q (w 0x1b9c3f9816105cd 0x1d1c3e942e78256 0x177c17387d31676 0x120c0f18017062e) (w 0x100c25d853285cf 0x5c37586ed062e 0xb9c329848303c6 0x120c0f180170e46))) (q (q (w 0x148a173c47b08ee 0x100e241847b0c6a 0x137439980230591 0x1cec23d873704de) (w 0xb2420884e68593 0xb9c201847b02c2 0x148c24181e3002e 0x176c3f542c985ce)) (q (w 0x1c7425042e78f1e 0x2ad2201c19d09da 0x5b41068207093a 0x1fcc4c48716888b) (w 0x1fbc26e82e68a47 0x8b426d8895109a 0x175424583870882 0xa9418f84c311f2))))) (q (q (q (q (w 0x276c423866b04fe 0x186441f89b513b2 0x1c243c489b301f6 0x148c37387a10fce) (w 0x14ca152c5df0a66 0xc5c0c782a5017e 0x2344519418f8906 0xa960b68a5704a2)) (q (w 0x11142418611031e 0x184423d81e3002e 0x63e24184770592 0x5c0c782a51731) (w 0x11dc164861103c6 0x84c0b6418f8906 0xe1e4648ab48593 0xf4291c3291359))) (q (q (w 0x1c262ec86e28dd7 0x2d12391c5d90f25 0x10fc11684db09ba 0x211c33587cd12fe) (w 0xccc19785d504fe 0x27644da8619107e 0x1f3c44787c91366 0x1e143e1879b0e0a)) (q (w 0x26ba116c0bf0dd6 0x1b8c039832901f6 0xcbe36c86f70dd2 0x2a92199c56d15d9) (w 0x8ec0c880b7159e 0x2ad411887570472 0x78c27e898b096a 0x1e6e2ea88288e8f)))) (q (q (q (w 0x1f0e197822d0f26 0x295c11d8a2b042d 0x1f9e57a8786842f 0x63420882170f86) (w 0x81c1068747070e 0x5c18b82c902da 0x120c24085df03c6 0x14a414188188e8f)) (q (w 0x221603986eb10e7 0xca444acb6f091d 0x165c22248d380e6 0x120c0f180170e8e) (w 0x1f2c552822c888b 0x1ba41eb87ce8b2f 0xca421c89548e8f 0x2514421874700e6))) (q (q (w 0x1f3405b83748873 0x1c1455085d31312 0xca443c848a86eb 0x2e3441f8b9f0cd6) (w 0xdd623a837500e6 0xdd2476c07312f5 0x81c1068ab50872 0x5c16482a502da)) (q (w 0x111423a861103c6 0xf6c34743758906 0x168c2e085eb0bd2 0x5b4103820d156a) (w 0xdd41edc4750c22 0x120c0f18017088a 0x10e65a9873486eb 0x1674222c12f0e41))))))) (q (q (q (q (w 0x159429285e9159a 0xf5c24786710c0e 0x1c9424180170db6 0x1cec1ed849c8d1f) (w 0x81c10688fd0d1e 0xb2439b816d1412 0x10821edc483002e 0x17642ea87390046)) (q (w 0x1c9a210c7211712 0xdd60f1837507b6 0x1e5a19ac7e90669 0x16a453183db87ae) (w 0x17b224ec9550e8e 0x1a3e4ab85a98262 0x232455a892b83c2 0x187c52a81e89277))) (q (q (w 0xc9448f49458c16 0x2576104891f83c2 0xcac36a83d70d61 0x25ee245848d0e8e) (w 0x19642ce8b9d1579 0xe1c4bd84310bd6 0x78c00b82151562 0x58433b895d0906)) (q (w 0x17b431c8842870f 0x12341e384310b8a 0x83c0db8325091e 0x251433b8695070e) (w 0x78c00b816110ba 0xbea1c3c3750906 0x19dc335860b11d6 0x2ad449d81e112ba)))) (q (q (q (w 0x18e60b087310be2 0xf5c49dc4dd0681 0x171426b873b0e66 0x8f42f883af0772) (w 0x114449c82c692bb 0x6dc4ae84810abe 0x139c39b86390362 0x1ad424180170db6)) (q (w 0x18340bd463982c2 0x7640d682e500be 0x24404783030086 0x183c47581e903ce) (w 0x123c33b866b0c16 0xb64558873b07ae 0x1ad419586390456 0xdd4095816110ba))) (w 0x120c0f180170db6 0xe1c393872f0e36 0x87 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,123160269013145),(12,164715609380848911001848376570704241901602),(13,58654010948777485028253633556108247065),(14,73148203431966121018425546),(17,1094503917570736158),(19,1171591),(20,1058466322915647630),(24,8929282601297611768013),(26,708172432675303145588157923375),(27,138550948642846),(30,10551929466763308425241),(31,9003105606939157643476),(33,9335056917274238394415),(44,16616688715103144019930474951534026758),(45,76171182144862937689718954),(46,1139540463063883979),(48,586850075887736166076705276042),(51,12322888955985366491143),(55,623994928667413969166757707983),(56,1026942225639678146),(58,12618090910408166268950),(59,9187564044322335940742),(61,136904030486741),(63,7158151948349799022735),(64,1103514963975757970),(65,9335169527061702672557),(68,927837191354318991),(69,71939794188743398680805580),(75,1085496715900305582),(76,1026919682631098536),(78,134702188167317),(81,116009685147786),(83,133055739748507),(85,129208120254683),(86,3166841946425577600608726120151796729356886022),(87,1099011914909573335),(88,14161502355),(90,138552827920470),(93,1089973376485867666),(96,1089988771796639923),(97,616566986015765833424005963970),(98,123157785346139),(99,936862535504150670),(101,9298240007917838819515),(102,129205167038618),(104,1094501165839007912),(107,9187505488733838868674),(110,16980541613),(116,708183912710852062160776994830),(124,194071386488912),(130,1825580289944514897476308764278790),(131,76171182144862937690120394),(133,128108608602279),(135,8670969634721742692491),(144,837756402579759239),(146,981886983952629915),(147,8412728724089973891266),(150,8966117539351138852999),(151,133051510644766),(168,9335174031759701098648),(174,15772401871),(179,131957033582792),(183,1324114368224616454),(184,8965991420965225054342),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,9335056917823994208303),(202,9187573055923462799573),(203,990912328639307915),(207,1292595222442270737),(212,1035923583082487942),(215,1135041812513890484),(224,138553432072222),(232,837765199746654346),(233,1053944579064430763),(234,1053937981860438154),(235,71939720181062681064751242),(242,326708295050058283682411144674206611267622),(253,8597191663976556691608),(261,76473561164708137047490754),(264,100949475365906288218857546),(267,68916852319782486995615889),(271,123159933567072),(275,8929237562002467578061),(276,1089973376486105234),(278,185594450809493752158606159436135947493156092003999769),(288,1504313881341321230),(298,8670956114573656211590),(299,188022327369750),(300,1288077324264349710),(301,67403444263210696227151887),(302,125903880405126),(307,5132038960215377093856660039467202),(308,106662426919046),(311,614090802930643605561077932062),(314,123157785436256),(320,436896997912944662),(323,16175055055),(324,12027736550504451858438),(325,1135044011537268916),(326,1076488417939357864),(328,139104597401773),(329,1139544312495554741),(330,9150422813659485626426),(333,16175055023),(334,125909114495063),(335,1035941177416278150),(336,1067476821644869837),(338,68917036841266418545819800),(341,589328375552165305186285469838),(343,1121518367436062921),(344,601710194387062244390360170690),(345,16711819465),(353,1040453574210543751),(354,8191327264457543041159),(355,508966138031046673),(356,1085490666103079064),(359,616563661100750440629039333570),(364,131953543463056),(365,981897982156300426),(366,1053955576194228362),(367,1053962173263995018),(368,626472924476817990714052501698),(369,871585959134056323021737304151),(371,126458468450406),(373,1094496769738989715),(374,9298244509318174679241),(380,302207133701984164160302314837997052346507),(381,454667425391012523395453537296594802319390),(383,1013428126947156118),(384,139104932921525),(387,827016490278240978391219650574),(388,1103511116020621519),(389,12550840474),(393,194065882890254),(394,1117015863091470423),(395,1117015867252736089),(396,1089987120784113843),(398,1089973375747670162),(400,9298280542512233480372),(401,134704335896755),(402,1080977169931051089),(403,1914091971019399185),(407,39881018510486676760595073695687630872),(409,708166386865478304149270814751),(410,981883686357368922),(411,20771479616320842147974504603294384145),(413,1040453574143393927),(414,1080981022584717456),(416,508963939007791121),(418,76472970801338835592077506),(419,626470808782878213465190285513),(420,873792346357121158),(421,9187577552375861838018),(422,579423041886100374585972310154),(423,139104932790453),(424,76473745596115677668245698),(425,73450656261288018413158559),(427,1080987069898670224),(428,9187577550176570228888),(429,102815746990219),(431,3579082725447916797974),(433,9187568539678377894089),(435,591806371546135859858295660754),(436,136905372786904),(437,968389382498336903),(447,981902380739747986),(448,1089988771796639890),(449,1089990970819895442),(450,7896134288640320413774),(452,129205166907531),(453,623997044324487282064988283088),(457,16443154598),(462,9298140884736309698590),(464,16913219643),(469,8191029988944757440598),(473,127005338452110),(474,4908922547125590342974219367334092),(475,14899601575),(478,76469022693640673509965904),(480,16308986022),(484,1089998115900391593),(485,206716307021912),(489,8966189605742276329642),(490,8265136760399987286172),(492,8412728726839155589314),(493,9150422783422915624985),(494,8412728729037172129949),(497,120409073991837),(501,119861331779735),(504,576949579732942313738684973250),(505,136905574064281),(506,1053949526866755755),(508,1117015867454570648),(509,133605831155925),(510,12550750355),(513,9335174024610325102761),(514,9187505488733100589209),(515,138553432072378),(517,599230082440861446846909923463),(519,1090000867967975594),(520,1139544311354540213),(523,139103993299117),(526,8634085116382599127127),(527,13577925096686362533977),(528,5030631857609603493368297700409374),(531,878289348310679638),(534,9335169514413695025309),(537,8929233021562488823895),(538,9335124487216131956941),(540,133056611729438),(541,1135030266030686301),(542,133605831172243),(546,133053390503966),(547,810743601982406702),(548,12987070839973862924305),(550,1139532766214004890),(553,139103993290957),(558,9335079443521531822237),(562,1135030266232520860),(563,202325776801900),(578,15939108338121185140825),(580,38884340952089902338810253204984905775),(589,1657461568445489260),(590,389324238247498315707290765822595233603615),(592,133053390684326),(593,16242229475),(594,16242262243),(595,15705358563),(597,133606099345582),(598,1094494570581287058),(600,138554169868318),(605,16308985879),(606,15772401839),(607,8670969634171383144587),(609,16242131130),(616,130857454854339),(617,74962256325246109491724454),(623,1080992019110232231),(624,2951834876848101343246),(627,132503232036894),(628,16242262234),(631,626472924476854024459007885506),(632,999920078253801619),(635,1080992019110232232),(636,9335115476166841483421),(637,1117024664621220008),(639,1121529913046393045),(642,32342344739402383052103694),(648,133055269281878),(652,76171477324290564715593902),(657,1292595221972582479),(660,3247018808625449869326),(661,564568668109027016408521334934),(662,8855491124152126521518),(663,13429788191944845393964),(665,119859250921496),(666,1085496717980688557),(669,7932942212246130442326),(671,76473302896780304889372851),(672,1080994218401956012),(673,16980541549),(674,1135039063399170220),(687,1044958273214808153),(693,76473708765685620002939052),(694,7896044218846057586715),(695,1067475172176052429),(697,5132056293794110810345937164583078),(699,139102986543307),(700,4464634540575601393744),(705,9298276039463032750258),(706,1139547611231813862),(713,1139544311555875029),(715,185597556723518644270664782075176821094938169007398937),(719,76170591776981236353024093),(723,41211037658921112185042395519801483458),(724,139104059891867),(725,1117027414004367540),(726,1135041812513849524),(727,9298086833846011830353),(731,71032730835103358228185226),(734,16711983320),(737,586852495695023035213202129090),(750,14905527720590388707386),(752,67707003982803142804848775),(753,1094495120404332698),(759,226513958740060),(762,1288079523287638030),(763,1071952929991278727),(764,14499438098204019736582),(765,6308998163283954548750),(766,16913219770),(767,623997044361407791260415459495),(768,69521425950599287017750662),(769,123157315821664),(770,529900602323420399103912361998),(771,3481969),(772,3514655),(773,3547439),(775,3547409),(776,1139536614840287388),(777,120409074057373),(778,3547421),(779,12550815891),(782,1121529912374952103),(783,3547423),(784,139102986543277),(785,3186983),(786,9335079445721964413122),(787,14647165200672710262850),(788,1728659),(789,3350823),(790,3383599),(791,3481903),(793,4169432579003224735758),(794,9335174031209945284760),(795,166037463359502),(797,14942313105852063088706),(798,1089951383434608754),(799,67103352950434546278785162),(800,15052993570294320398402),(802,238055743414286),(803,1080944184179867760),(804,1657463765858132048),(805,1116972981198831736),(806,873796744135131270),(808,2951834874649078087697),(809,133055537938456),(811,1094498968963571890),(812,139104396075228),(813,1094498968963571893),(814,1585329197751664719),(815,16040878255),(816,1288072926217846801),(818,15503581334),(819,1071982067720773774),(820,1053922586415644778),(822,9150566907408158613594),(825,1008928376214077536),(826,1117027414004408500),(828,1094495120471548102),(829,8523395675534191083655),(830,583966417348765110462118305761423893192718),(831,1040455773166624934),(832,73148498426724169733521542),(833,1458311),(836,15705350259),(839,1139540460647587997),(840,8929296118144344219787),(843,134156727763131),(844,9335151502766045298844),(845,1876088),(846,1062978718233223343),(847,1013430877135913114),(848,139104060088499),(849,139104932831445),(851,8486304010308852867219),(852,616563056527160169971572031638),(853,1053944579467083944),(854,71032730830600308289519770),(855,977398780709625990),(860,41210976767120716790848391944898527378),(864,122059818131659),(879,684627416971264024),(883,436899197472727065),(885,279803768576640410459014684697),(900,102264782807064),(910,139104933011688),(913,131953878499435),(928,106663769268362),(929,837749804301860922),(930,1026919683100868776),(931,9150512885652569923662),(932,963869287847886934),(934,981864992377716826),(935,1008886590141939808),(936,133605831188693),(938,41875550155608176335297096966333653023),(939,1053945129290055854),(940,65893357053015609914392722),(942,118208171557006),(944,8966135553199758000274),(945,1135006073687965820),(946,8781690634855624401031),(948,4908892835657731691631724427624587),(950,73450656238788712510881960),(954,8191070525739718754390),(960,131957302051020),(973,133057014005819),(975,133056612188246),(980,626471110534659224960098320523),(982,41875550155608780908896405609985523759),(988,233653805088848),(993,1520416684362655385601986194064708585662839286641709146143),(1011,133055269781590),(1028,128657894359136),(1050,1040449725315760270),(1051,1139544862251368652),(1052,1089992620221554834),(1053,1360112928807968785),(1054,3383655),(1055,3383583),(1056,9150621011627119288416),(1057,9150666047626010296409),(1058,6420237140058287759494),(1059,3449209),(1060,3088753),(1061,9150593986187708997784),(1062,1094503917638443206),(1063,126455515504774),(1064,34760196396652087829258262),(1065,594279229125663118201359810704),(1066,13872496542763753201752),(1067,2892063),(1068,3579064711049407283214),(1069,4169319983513908494353),(1070,927828394320977935),(1071,12322888959833724805134),(1072,1058466873409683663),(1073,1657386792259280913),(1074,3023183),(1075,1855536378696818705),(1076,1058448728514674830),(1077,12550619179),(1078,16308986006),(1079,11745304711),(1080,4169450606599229603919),(1081,4868347791147642144696984049754126),(1082,12550750235),(1083,16308986026),(1084,8855419025868775497821),(1085,8264983603373677715552),(1086,4169401058206027431950),(1087,1585329197751664657),(1088,1058469622188712090),(1089,14631256171),(1090,4868347786614170321142125718396953),(1091,15772377295),(1092,8965991420966902775942),(1093,1139547061408850093),(1094,999917328803635350),(1095,7600896314770914394139),(1096,166578092195854),(1097,70730351792736862400528588),(1098,4665484109442207658443767072112654),(1099,1071984270166999215),(1100,3514721),(1101,3481935),(1102,2951834876849175216142),(1103,157786428899408),(1104,707150362641645626),(1105,138553096355898),(1106,1134987379708313724),(1107,8855274911783164182555),(1108,122060556427459),(1109,16980418780),(1110,3449175),(1111,1544751716363321358),(1112,1121520017039089872),(1113,3383639),(1114,1058442130840731787),(1115,133052651946000),(1116,3023135),(1117,10671579283),(1118,783706608773414958),(1119,9335079443522806939842),(1120,8929034874177625145458),(1121,138550545711150),(1122,255042247670909128711262617617),(1123,125356406595719),(1124,2072805),(1125,8191345281051921670291),(1126,139104933011672),(1127,12550815917),(1128,12550815883),(1129,313095338594718234446296571999866052665370),(1130,1089970077615407218),(1131,8191322725120096682118),(1132,842260551895662682),(1133,8191196638075298168971),(1134,122060220686486),(1135,9298276039463033012434),(1136,15101190319),(1137,1139547611231699122),(1138,13577884585730662596632),(1139,1121530463741853863),(1140,15503990991),(1141,3383631),(1142,34155733482334573792845853),(1143,8412589094907325833362),(1144,2744607),(1145,1292577078822617102),(1146,837768498281513018),(1147,102815747006603),(1148,15705260218),(1149,1058469622188753101),(1150,810742502202261534),(1151,15503966415),(1152,127558852591791),(1153,1058466322915647686),(1154,138550478880798),(1155,130857387450534),(1156,1080994218401956011),(1157,16309330130),(1158,211690075287896078),(1159,12550840490),(1160,2040037),(1161,12550611091),(1162,233653805056080),(1163,16175128798),(1164,100949106403997718168330257),(1165,1139547061408858292),(1166,67707926414583520707149968),(1167,106394807259565836284854369),(1168,71939609680763667063578758),(1169,1071983720074371111),(1170,1071985919098314891),(1171,71939757236704607076925582),(1172,1657386792259428369),(1173,139100771688605),(1174,184174707933264),(1175,56830298138663674387236916283501125654),(1176,15772426447),(1177,139102986346675),(1178,594281948617965981019356610574),(1179,9335128990265130705034),(1181,4464621029226963468305),(1182,9335110971469245931693),(1183,122060489121946),(1184,1134992874514653275),(1185,9335174029561080225960),(1186,238047421784078),(1187,1053963822531436699),(1188,8412728729038447247554),(1189,70730351788228314701971594),(1190,68916963067816319242567830),(1191,8191291231262544814215),(1192,68916852346815081822617794),(1193,9039931536143424225474),(1194,9150566928848098377817),(1195,12550774938),(1196,9187505493132019597506),(1197,15503966383),(1198,38552135387468567780622557680979091473),(1199,1585320401054588945),(1200,71032730812578761746538634),(1201,8892357587952331268290),(1202,133603213492374),(1203,1612386530046525510),(1204,120409073991839),(1205,1089998668676251814),(1206,4169319985712931749905),(1207,139104932790485),(1208,4464503924087350042638),(1209,36890255539784608810526375036708798598),(1210,10551947485558790660121),(1211,4929190102657770195420293478498458),(1212,1094503914617913483),(1213,106394622638973023098249308),(1214,12148007059),(1215,1585320401323089945),(1216,139104597319899),(1217,136905574064351),(1218,1080982122229792827),(1219,16242131069),(1220,3579078226246335963158),(1221,1139544862251368620),(1222,8966144560948835467414),(1223,1288077324264357913),(1224,133605831098555),(1225,12147933331),(1226,614091105974102072920221810888),(1227,1099011915513651410),(1228,71939757268233653497479372),(1229,16308756627),(1230,1693488165703065688),(1231,139102986281131),(1232,16175194339),(1233,138553096011792),(1234,1026923531391533210),(1235,1288079525166702614),(1236,139104933011692),(1237,134702725243050),(1240,3579064710499651502097),(1241,1288061931101593622),(1242,3579060201952221806617),(1243,4464621031975742021649),(1244,8781650092566124912779),(1245,1135028616763613340),(1246,1071985919300157646),(1247,9335115476167445512386),(1248,134156727894203),(1249,599232499111751435999570624679),(1250,1585329197751697487),(1251,1657391190910009447),(1252,134705611301043),(1253,133055537987614),(1254,16308986010),(1255,14429765767),(1256,1585335794821431325),(1258,7490215850328657715346),(1259,139104597450987),(1260,3579064711049407315990),(1261,3247018815222519644185),(1262,8191345281055680061597),(1263,8781650092566125297799),(1264,1085498367583994025),(1265,40213812376413816909377341111314006216),(1266,8855419025868774957083),(1267,9298194954321929101383),(1268,8486529197437449765032),(1269,136905506832565),(1270,139104933011676),(1271,616562149648323484972597002374),(1272,1121530463741403286),(1273,139104932823253),(1275,783713756471443502),(1276,138553498951776),(1277,999917878962176135),(1278,14429864089),(1279,68915413320611904489668742),(1280,122060220809351),(1281,138549069045790),(1282,569519521424225367597751271618),(1283,86867861291024),(1284,711630868967972894),(1285,16913350842),(1286,9298276032309361516649),(1287,71939794188743396533059756),(1288,8929296117045168758982),(1289,136905574195431),(1290,8265069165717538734161),(1291,126455783997608),(1292,12148064403),(1293,136904768397462),(1294,9002722738840839970846),(1295,15772475614),(1296,16308936870),(1297,9150675058121249792105),(1298,1116991675178483832),(1299,136905372426419),(1300,16175161566),(1301,102816283811987),(1302,139104060448987),(1303,508963939007823951),(1304,136904701575337),(1306,623996742166819326661630435495),(1307,76171477315285562806403241),(1308,136905506963637),(1309,68917073748281861346967709),(1310,1040455772025438313),(1311,1135043461781430389),(1312,124806650757288),(1313,1026923531391565992),(1314,8412526040113757872262),(1315,8929151952371149840465),(1316,102816485335207),(1317,8043694749677467713692),(1318,1589832798117306385),(1319,8412589098755616530578),(1320,3579082724901046706193),(1321,136905506881717),(1323,125356876390545),(1324,15938423778882055954446),(1325,842270998262898835),(1326,16308985991),(1327,1026923530921771158),(1328,1026923530921762951),(1329,10551947481162623344671),(1330,9335169527059689398427),(1331,1139547060938694829),(1332,103367622207080622914215958),(1333,8670969634171181908110),(1334,72544293987533062103777452),(1335,66800641754068787391594651),(1336,594283158688024219005331275946),(1337,1094504467595583690),(1338,75263934283211826116313222),(1339,1139544311555596466),(1340,139104530219189),(1341,1135041810500378803),(1342,1058470170803429546),(1343,9335169527061636006068),(1345,14429864083),(1346,1657391190909968464),(1347,15503605935),(1348,1040456870798917782),(1349,999917878961684551),(1350,138553498845280),(1351,133051511185438),(1352,9298280542513910939817),(1353,127004197232670),(1354,1076490618572988554),(1355,810742502202212376),(1356,1053941280395296874),(1357,11745435798),(1358,8670969634721742938251),(1359,7600896314764337471503),(1360,122609975640142),(1361,927840490828922958),(1363,113643491673817066601381971),(1364,128656686399566),(1365,981870484633411611),(1366,8670960626972128403595),(1368,16980582641),(1369,136901278662824),(1370,125356406571176),(1371,7969961830321113735304),(1372,8265123242997524987979),(1373,8929151935873978343439),(1374,16242262202),(1375,1008905284121591904),(1376,7896044219949998620695),(1377,3357573159634495332369),(1378,8412526040113757683728),(1379,1089970077414260850),(1380,34155733486838173420216342),(1381,133606434889901),(1383,355810211635912726),(1384,123159932829755),(1385,1008928925969809467),(1386,1008928918520578107),(1387,9039913525041905909856),(1388,138555110088899),(1389,133603213549707),(1390,1076485117055426698),(1391,1288055334031802385),(1393,3948013091778682150929),(1394,8781708649257690808459),(1395,5718927562596719779854),(1396,9003105605290091569330),(1397,7895909093815544946774),(1399,589328375552165305186285371419),(1401,128657222451259),(1403,1139547611231740073),(1404,623994928667413957070988607658),(1405,9335151504965135564994),(1406,157783073046542),(1407,130857655943341),(1408,166036322508814),(1409,623997044361407791260415451303),(1410,1089973376486072489),(1411,344407132515148118647215148768832901570774),(1412,1121528814004224168),(1413,16913350874),(1414,16242262141),(1415,102816082534539),(1416,1071984270165729319),(1417,16913416410),(1418,599229478014840648822615654546),(1419,76170554586208780323364894),(1420,121508585685149),(1421,1135040156803350662),(1422,1135041811104358579),(1423,981871590655615111),(1425,9335169524304802873450),(1427,133056612122702),(1428,1053945129088696492),(1430,128657491869774),(1431,9335169527061433745520),(1433,9298239996914467348573),(1434,9298140877039728304144),(1436,124825391341386644368777233),(1438,133055538446422),(1439,1026923530921771162),(1440,73450914385104508437086342),(1441,1103507265045233832),(1443,133605092663449),(1444,106665178710162),(1445,601709892007997355497274810502),(1446,9298280528218313679027),(1447,122609438769182),(1448,122601586933790),(1450,1139533315969491099),(1451,6774938895396805753530597645869073),(1453,8523269555500486901898),(1454,138554573144176),(1455,71032804622058760063746207),(1456,139104060399773),(1457,9187559539076997996711),(1458,75264229480686291741327529),(1459,136905507012789),(1460,1121529913449144499),(1461,76473265962754263735697564),(1462,125356406562984),(1463,874055188866240607194041237518),(1464,138554169589875),(1465,1288061931101593614),(1466,34155512067359743896952849),(1467,34156102417216046910119953),(1468,41210814483080249907650583517463396449),(1469,708172432232581287819933990959),(1470,708167596529302829303235035183),(1471,6774904233078140944775310712889391),(1472,6774894316258092907795318414196783),(1473,136355146842232),(1474,9335147004663841636472),(1475,1384598),(1476,128655343992862),(1477,1139544862251368629),(1480,138555109081147),(1481,138555109621880),(1482,1121528814071783651),(1483,128655343722602),(1484,119859250970654),(1485,16912957547),(1488,1135009372759752872),(1490,16913416378),(1491,623994322949778749180672032827),(1493,138553498271803),(1494,138553499009120),(1495,102265051389980),(1496,138552290164795),(1498,6862891436128740794384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314556 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e30f860f01d1 0x2c02021c18f0085 0x3a633b860b0292 0x4454c85d11181) (w 0x1b3a0bdcb5f06a6 0x176c2eb86bd14ce 0x174c369418f8d8e 0x1b4363818f0c6a)) (q (w 0x18440bd80e9040e 0x120c0f1801702a6 0x123a074c47d08f2 0x120c18b8209064a) (w 0x5ec558891e82f7 0x5ee23f847d040e 0x122c21888ab1569 0x5ec54b8749079e))) (q (q (w 0x120c0f1801701d2 0x299c3c240e988fa 0x1f320bdc5db165a 0x5ec31a818f8ba6) (w 0x5c0748aa316a2 0x11e409b848303c6 0x130a074c47f08fa 0x10440a4823b0432)) (q (w 0x3a623e847901d2 0x3a409bc149170d 0x5ee3658ac481d3 0x11f423c899b0959) (w 0x10e0748042835b 0x3a61e981df14e5 0x766551847b0e91 0x8ae37e83d71065)))) (q (q (q (w 0x1b8a172c4010bf9 0x2a843de435387b6 0x1bf401e873c86eb 0xc5c23a8954870f) (w 0xccc39443d38906 0xcce1ba8b7d08ea 0x10ec23a8aeb0fc5 0x11ec3e943db8906)) (q (w 0x1b8a199c33308ee 0xe1c2e78721007a 0x263a1c3c6770c3e 0x1c5a208c6e9111e) (w 0x110c3e8447f8886 0x1a409f44ad8e0a 0x122c21b85ae8c1b 0x2d0c5844639891e))) (q (q (w 0x17042e289110412 0x20b44a284848e37 0xc942468437073a 0x217431c83c70e36) (w 0x11d4395439d8802 0x1ba2242c9450e52 0x12141c38b5104b2 0xe1e33b861f10ba)) (q (w 0x1bb43e9825b04b1 0xe1c23b847b0382 0x187c24181e3002e 0x11d436241c18cee) (w 0x9661ba832b0d8e 0xcac1c3c5cf0d79 0x23062e787848e5f 0x123c2d781610e5e))))) (q (q (q (q (w 0x120c0f1801707a6 0x11d43f7491f82c2 0x107c1e3871b0fba 0x96434a848f091a) (w 0x288220fc85d090a 0x175448687cd0322 0x1cbc3748785017e 0xc942d78209156a)) (q (w 0x78c00b8911091e 0xc9447245af8906 0xf3c2af871b09b6 0x251434a85af078e) (w 0xe7c24181e3002e 0x1c9c1e7895e8abf 0x107c2af86db0d6a 0x78c00b885d123e))) (q (q (w 0x58417281c10906 0x110c38941c1880e 0xcbc25686eb105a 0x175437c455f8916) (w 0x294c397c6e30b5f 0x5c2af83c7079e 0x2712472c48303c6 0x1cf43938737162e)) (q (w 0xf3c4728a96923f 0x5c1cf855f062e 0x1e4a2afc48303c6 0x2714472c82d0b9e) (w 0x247c2af83db06ea 0x10ec4bf87d286eb 0xdd423b847b0dda 0xdd624181e3002e)))) (q (q (q (w 0x187c4a280730821 0x157e2e7872087b7 0x78c00b83db006d 0x187c19984070906) (w 0x81c17283750cee 0x5c0e082c902da 0xf4a0e0c48303c6 0x5c1e385c505ca)) (q (w 0x2cca172c48303c6 0xc9423b8b3510fe 0xb1a199c48f0916 0x1ad439b82fb0a4a) (w 0x17c40f1885d128a 0x19ac47584070c16 0x6dc17283330cee 0x7060e0820d041e))) (q (q (w 0x2ad4551832b0d95 0xe7c24081110616 0xf4a12cc48304b2 0x96424783c70e36) (w 0xe7c24042598412 0x255c1e98111083e 0x5b412c82150666 0x96624181e3002e)) (q (w 0x12b410b83291019 0x120c247848b0876 0xa92172c21302c2 0xf4c2de8217842e) (w 0x9640b082e5078e 0x70424181e3002e 0x25ec21b822a84b3 0x5c31c839d05cb)))))) (q (q (q (q (q (w 0x203217dc48303c6 0x250415287c5138a 0x100417d81610426 0x120c0f1801704b2) (w 0x4245a442598382 0xcd417dca430616 0xf3c0b083330412 0x1e8c37687d3054a)) (q (w 0x1d8a1bac4830fd2 0xbee40a87bb05f6 0x122c1e3871b062d 0x120c10482fb086e) (w 0x1bf41e787e285f7 0xbec19985cd073b 0x11dc23d837502da 0x78c00b81c104b2))) (q (q (w 0xa743eb42fb8906 0x5844a082a50916 0x11dc23d837505f6 0x120c0f1801704b2) (w 0x11fc41942598382 0xb961728638853b 0x1cc40888957167d 0x12141cf89450902)) (q (w 0x78c00b885d02da 0x58400b821685f7 0x1f140398944842f 0x85e0f182170e62) (w 0x139a199c645121d 0x273c0bb4375928a 0x88408687250322 0x233c4ab894503d2)))) (q (q (q (w 0x12041998375042a 0x21740b682fb0802 0x182c0f18017042e 0x58412d813e842f) (w 0x1bb43e982a5017e 0x78c00b8b4f0fd2 0x38a12dc47b08ee 0x864084823b0d06)) (q (w 0x2fc30642fb8616 0x139c54b86cb0667 0x76610481d9156a 0x4f44c780690d61) (w 0x1b1456f872886eb 0xf6c1ba890487b7 0x854467895701ea 0x5c0b682fb03b2))) (q (q (w 0x1f5a0ecc48303c6 0x1cc4378870d12ea 0x96c0ec8161054a 0x85c17e847708f6) (w 0x187c24181e3002e 0x44409e872a83b3 0x76433b421781ea 0x21aa0ecc1c104b2)) (q (w 0x182c30f81e7042e 0x5c1e9848f0cee 0x1cda10bc48303c6 0x251436d86b512ba) (w 0x100417284810cee 0x5c42e8325042e 0x2c4a10bc48303c6 0xf04145821708ee))))) (q (q (q (q (w 0x83c0d881b702da 0x5c0ec8185041a 0x7060e0848303c6 0x7aa0ecc5c91021) (w 0xf0414541eb8492 0x85e0c281b1036e 0x12343a383291085 0x17f212cc4830916)) (q (w 0x2c4c0d681c108f2 0x1b1a0d6c1c108f2 0x7060f487bf00da 0x96e36a8b570fc1) (w 0x38a021c0430359 0x285c11c823b034e 0xe1c0b08bae835b 0x123c22188c10656))) (q (q (w 0x4fc0b0885c854b 0x3943938411017e 0xb9401e855e85cb 0xa94172c6770c3e) (w 0xbee34d8744854b 0x221c1bacb9b172d 0x2fc49742a5854a 0x19ac45986770c3e)) (q (w 0xb942454387891e 0x29ac1ba42e5854a 0x19ac45983a704fe 0x2fc09f80650916) (w 0xa9424586770c3e 0x279a152c55f05ca 0x1bac294882d122e 0x2292172c7d100e6)))) (q (q (q (w 0x13c421589df0096 0x209c16885510052 0xa61c3831f1736 0x154407a80650555) (w 0x209c4c7813f05a2 0x122c33b8b9b0c3e 0x2fc17280290862 0xa9440a87bb0e7a)) (q (w 0xa9637587ee8053 0xaae42e832510b1 0xf3c3e686eb1051 0x233415b828c870f) (w 0xfda203c5f30e3a 0x1c7446683fb09ea 0x133451c80108823 0xf0406888cf035a))) (q (q (w 0x462f989110446 0x8ec071809f1399 0x17f20d6c22314ba 0x107e1e780430052) (w 0x10ee3c286eb0f25 0x18d423dc3870baa 0x394241841f1562 0x2c2a23fc3cf073e)) (q (w 0x10c203815d0052 0x2af2014c47f079e 0xa4203c4c3110e 0x1c8c410402988fe) (w 0xaac0b085970dd6 0x2fc1e78a1f122e 0x1aaa23fc0430bbe 0x14a2242ca290412))))))) (q (q (q (q (q (q (w 0x1cc43944ad8506 0x58427e8597045a 0x87424282ab0ab6 0xf3c0f1847f142e) (w 0x17cc2ef8029017e 0x2212116c41f0086 0x2d840b644e7879e 0x1aac2afc20703c2)) (q (w 0x29e447c80e50906 0x8b40ae8555094e 0x8b6021841f0be6 0x283a041c1890105) (w 0x128c306c5470a62 0x1f0a31cc9170106 0x13f431c82ab02c2 0x39402181e3157a))) (q (q (w 0x8b401480bf079e 0x8b4203841f0bbe 0x8b648b80d08053 0x78c0218a1f01a1) (w 0x1f243758b5c883f 0xf3c17285cb083e 0x19160f18043045a 0x69c33d802512c9)) (q (w 0x4744ec8179063e 0x290456d825101ea 0x5743ab8583094e 0x88c05f83cf0c8a) (w 0x3941cf80290022 0x2c2a322c1e30086 0x107e0148645083e 0x172c1c38a291045)))) (q (q (q (w 0xf3c02182e50b92 0x19ee03984ac8c8b 0x1b2e5868b711061 0x10c32286f182ba) (w 0x10c44cf441f883e 0x19ac4c8848b15ba 0x263c4ed883f06ba 0x21dc12880f500a2)) (q (w 0x1c361e782230be6 0x290c12881110591 0x1c6e4648ab10106 0x287c391ca57142d) (w 0x1f0e02188c903c6 0x1f0c59386eb1041 0xf3c1c382ab0ba2 0x10c386871b017e))) (q (q (w 0x120c0728029083e 0x285c52b8214870f 0x27a2375c8c90abe 0x39438dc8c90abe) (w 0x78c1c388ff0906 0xe1e0218029083e 0x1d5c32c81310591 0x290c12782510132)) (q (w 0xb264648ab10106 0xf3c37382a50f7d 0xa940ae84e8854b 0x107c38683870592) (w 0x10c24181e30052 0x28a41ba402981ca 0xdd602183cf05ca 0xb941ba85cf0875))))) (q (q (q (q (w 0x10ba172c3cf0086 0x38c3148375813e 0xe1e11c823b0336 0x10ac217857f020d) (w 0x9fc18f8902820f 0x41c07a89b513b2 0x3941688551070e 0xa1c05f83cf073e)) (q (w 0xa402182e51416 0x83c01441078bfa 0x6141e484a285cb 0xb940378abc883f) (w 0x41c20f839f0c8a 0x38a083c5fd0052 0x8ec2c3819b06fa 0x176440b42e58472))) (q (q (w 0x1cc29482830f1e 0xdf651485491552 0x179c2c0850d0849 0x276c2ca835d06b2) (w 0x153c273888f0b2e 0xf3c1cf80e50906 0x2bdc23f443b8bbe 0xaac0b0843b0ab6)) (q (w 0x2fc1e781e306fa 0x10c08385f30052 0x114453685ec8877 0x262c106832302da) (w 0x129c172847f8306 0x10ec0ae85550a96 0xa41cf80e50906 0x10ee08380430be6)))) (q (q (q (w 0xa961e7837d0549 0xa941bec15d11f1 0xa9602185f30876 0x78c55e860d08f5) (w 0xa9420f8407079e 0x41e0148183020e 0x41c1cf80e50359 0xa640138926854b)) (q (w 0x2a2411c80a101c6 0x154403784a3033a 0xa1c36581870306 0x1914589839f01ca) (w 0x41c0148043054a 0x94422680c080df 0x306088845113ba 0x1e843f7801b10fd))) (q (q (w 0x1b9c06086c70e96 0x834107816d0256 0x41c122806f0e1a 0x120c1cf83cf0052) (w 0x1d1200dc0e50086 0x2d405784b50412 0x245c2538a17043a 0x81c0b640299452)) (q (w 0x10bc037c4250262 0x28040bf41078906 0x1d14083826105ae 0x1802083c3771216) (w 0x44611e83c5005e 0x10c409d885704b1 0x161a0bfc42501ea 0x2da214cc239099a)))))) (q (q (q (q (q (w 0x131c33c42a58982 0x133c1e244078b8a 0xec426a441f847a 0x2bc20385bb046e) (w 0xa961bb8299054a 0x11aa0bfc17f085d 0xf1c1558161072a 0x132c4bb44078906)) (q (w 0x224c2038679051e 0x19340bf82cd00a6 0x2dc1528ad90532 0xddc19d890b083e) (w 0x78c2f9855b016a 0x1cc447428f8086 0x2d2166c13f0276 0x285c10e8225020e))) (q (q (w 0x6c014828f143e 0xa60f1804301ca 0x41e1728513070d 0x3d42188b6f0919) (w 0x2d2147c42f084a 0x17bc33c42e58036 0xabc09d829f107e 0x10940bf80f50862)) (q (w 0x38406c82550bc6 0xddc50f8111016e 0x4fc106885c853f 0x10c412c86770c3e) (w 0x2b6432680530852 0xa6405b82a502fe 0x17cc2ad833b083e 0x10c14f837703c6)))) (q (q (q (w 0x394014820f05ca 0xddc03785e28053 0xb96130895080df 0x1d1415784ff00de) (w 0x196c1bb890b0cae 0x19e4186842480df 0xc361bb83fb0ea2 0x129c186806f11bd)) (q (w 0x5741bb85f311fe 0x8340b6406f8906 0x178c09884248677 0xabc19d82e506ee) (w 0x23fc253830d11be 0xddc48585f3110e 0x120c01480b500de 0xa600d80e50086))) (q (q (w 0x17042df83e509ed 0x71c0f0852080df 0xcd42ed88f4838f 0xa601485fc85cb) (w 0xfac186c4c90b89 0xeea19dc23b0472 0x1efa1c3c5c5098e 0xc8c2df44078bb6)) (q (w 0x8ec11e8111036a 0x61451a82388877 0x11ee50f84aa88d7 0x285c152833b0531) (w 0x462f982230022 0x1ef43ee83170cb9 0x5e441f80e10cd6 0x94407a809f0276))))) (q (q (q (q (w 0x8b42c18a4115b6 0x1d5c24180b70022 0x129a116c22308f6 0x23fc253433b899a) (w 0x21b4008822d0b06 0x46111847b0eae 0x8b606c80e102f1 0x26440d6837707d5)) (q (w 0x28dc11d84a70b8a 0x4411c819d036a 0xa4111847b0eae 0x6c072804303c6) (w 0x1d0c2e788a48023 0x287c514806e8053 0x131e021891680df 0x28a2273ca1b0515))) (q (q (w 0x143655e84ff8086 0x7a40398bb1153d 0x165e039887c8a43 0x18a411e802f0d01) (w 0x178e1e383bf0786 0x2e921e4c1850791 0x8244f445ef8022 0x1d8a32dc9110c8b)) (q (w 0x82432ecac70b92 0x1c360f18a170432 0x1c323b1ca290d95 0x131e00885ef098e) (w 0x1ef4039832910b1 0x8643ab470d8fba 0x1d5c264828a8eaf 0x8f43e1ca1f0be6)))) (q (q (q (w 0x8e446789fe8faf 0x76440a482794ae 0x7643ab882683b3 0x1c3407080d903c6) (w 0x131c00d80b70556 0x4402185ef143e 0x19dc30581e890af 0x216642e8325091e)) (q (w 0x216452b8b0d1029 0x215c11d823d0322 0x442f78043143e 0x215e02188ff098e) (w 0x21ae4888a570471 0x78c50b81d914ad 0x442f780b70556 0x21620ecc4c710ae))) (q (q (w 0x8640c8865d040e 0x440f18a17047a 0x76426388570bde 0x9cc15b832083b3) (w 0x285c10c828b09ee 0x76402186f08643 0x61454841d98022 0x21ce021876290af)) (q (w 0x10c43eca1f0d95 0x20b42e48828910b 0x1ab412a8af8914b 0x156c38680e11626) (w 0x2dc0f184a30306 0x98c0be81cf023e 0x1b2c12a85f302fe 0x1c3407080d91626)))))))) (q (q (q (q (q (q (q (w 0x21cc4428043016e 0x17bc0ec8b87042e 0x1bc400880e50036 0xaaa0bec0110086) (w 0xc9c36241d9841a 0xe1c30d83850fba 0x16b442e8391027e 0x17cc3e1875710d6)) (q (w 0x10c50f85c103c6 0x2dc1e385c509b6 0xe1602181e30fae 0x228444d82410855) (w 0x10dc14e861b12aa 0x914564813f0862 0xa7619480730456 0x255401d83790755))) (q (q (w 0x9642218437020a 0x23ac30f866b027a 0xf0c13f83050caa 0x2dc05c80bd077e) (w 0xb0c0398329053a 0x1edc3af882b0e8e 0x120c1c2822b062e 0x91400880e50086)) (q (w 0x5f41eb83c70bde 0x10c47f84c70036 0x2e62e4882e8077 0xec190822b8456) (w 0x4407281e3098e 0xee0be83d70bde 0xf5c01d82170455 0x39400885ef02fa)))) (q (q (q (w 0xee57987868023 0x17cc4d08a790909 0x1d1411d417d8086 0x17cc4d08a790412) (w 0x9661bb81108457 0x2c7a0bec20f02f9 0x14f42f681310832 0x18a4028817503aa)) (q (w 0x2644127825104c6 0x17cc4d0817d0446 0x5f60218a2903c6 0x2af214ec9330451) (w 0x5f428643859452 0x83c16443878022 0x78c0be83870593 0x5f600880e50906))) (q (q (w 0xfaa1c3ca291705 0x18d411e8581054a 0x1c7446684c90982 0x14c32642a58b2a) (w 0xa640bfc17f0852 0x38405b88a906ee 0x1efc4c487048757 0xeac20cc8790652)) (q (w 0x19ac245848f0862 0xaac0b082cd107e 0xa9447f80b70e1a 0xeae24180430be6) (w 0x107a21bc55f0e91 0x8742f9843706ee 0x10de11e819d0476 0x1ef43e982c10b2d))))) (q (q (q (q (w 0x20da221c7dd0fb6 0x164c19183ff04e2 0x10dc22183c3083e 0x8ec11e84cf099a) (w 0x17cc24182a50756 0xeae02188ff143e 0x1cc54f81030f7d 0xffa21bc13f0276)) (q (w 0xf1415684cb0b26 0x3941d54485877e 0xeae008817d0036 0xddc454817f142d) (w 0x156c05b829f13da 0x10640bfc0e10be6 0x19ac245848f0862 0xaac0b082cd107e))) (q (q (w 0x2dc02181e30e1a 0x157c23f8744853f 0x5741bb86571216 0x37606e898a88ff) (w 0x165446683eb0b01 0xec23f88f8898f 0xa7c0ae84a714f2 0x39414fc0430906)) (q (w 0xeac008817d0036 0x9640d8874888ff 0x8f402184830abe 0x234a267c23b043a) (w 0x1e1c3de87d30206 0x101c3c2450d8fba 0x1fcc4768716880f 0x1e4a29ec7cf1056)))) (q (q (q (w 0x6c41724597930a 0x143408883230522 0x3940f1855b099e 0x10c2f9817d0036) (w 0x87411e83ab0022 0xffa172c47f0476 0xab61df83c5055a 0x2bc1bb85930b2a)) (q (w 0x239a057c4a70076 0xb7c4a744cf8b2a 0x18fc1ff884b04e2 0xdf216fc003052e) (w 0x120c172815d015e 0x44021801b01ca 0x2e0a057c47f0756 0x287c2f98483054a))) (q (q (w 0xb961eb80e50086 0x187c0bf8a5912a9 0xca4564813f0862 0x210c18b874700e6) (w 0x10c24181e3119a 0x285a1bec0b7078e 0x2e121d5c2390362 0xdf41ffc15d078e)) (q (w 0x23cc24e437d8086 0x1cc194837704fe 0xc5c3a381110786 0xf1c24188cd1086) (w 0xdf402183ff08ff 0x39405783d705ca 0x2af2057c17d0022 0x10c172c5f30a9e)))))) (q (q (q (q (q (w 0x123a1ffc0af06fb 0x20fc335848b0832 0x1066155843702c2 0x285c03782310451) (w 0x6d41d685c480df 0x61412a84a1084a 0x19ac245843100de 0x10640b082cd107e)) (q (w 0x2dc07080d90556 0x1ba12ac04303c6 0x95421d81110c52 0x78c296804303c6) (w 0xa741d5406f8086 0x20fc335848b0862 0x3641558161059a 0x288a12ac1e3016e))) (q (q (w 0x7a42b08a9f0baa 0x19c42cb860b0c0e 0x17a424585250cee 0x18a4191829d0862) (w 0x8ec11e81110322 0x1be037804304aa 0x1411442558fce 0x12840da81a9142e)) (q (w 0xa762e285c10b46 0xa741a985d5105d 0x78c12a83c707ae 0x5f4008801b01ca) (w 0x5ca12ac3ff015e 0x2af20cbc1971152 0x2bc12a804302ba 0x5cc05882ac815f)))) (q (q (q (w 0x25943de879d034e 0x4ec09e80b700e6 0x10c424586770c3e 0x2a5449b85ed1352) (w 0x10c2f98483143e 0x88c128805101ea 0x29740ba413b90ee 0x14544c882630c52)) (q (w 0x88c12880510ab6 0xb0c325425590ee 0xf1c1eb831705d6 0x95454a813b1352) (w 0x17cc072848303c6 0x88c12880510086 0x7740ea413b90ee 0x14409d815d0587))) (q (q (w 0x78c111887704a2 0x2bc0be801b0086 0x157c544413b8022 0x120c3868443016e) (w 0xffe0218a1f1192 0x364155820d104d 0x287c3ab80b701c2 0xe0a20cc1e30086)) (q (w 0x8ec20f855f0442 0x16841ff84191512 0x287c464848301ba 0x1d5c53f80430be6) (w 0xffe0f18043143e 0x1066521892b02d9 0x1714264823910d6 0xf1c53f88c91462))))) (q (q (q (q (w 0x287c2f9875707fe 0xffe021848303c6 0x8f452b819110b1 0x83439144378476) (w 0x10dc05b82ab0887 0xffc21bc8c903c6 0x105c09880cc893b 0x285c52b8a4302da)) (q (w 0x143646485c5036e 0x10c42e98a9d12a9 0x38406c8ac90c96 0x165e2418317016e) (w 0x8ec11e81b11485 0x222c2cb85ef9192 0x14343a38843105e 0xf1c1eb85f30ab6))) (q (q (w 0x120c0f183ff093a 0x5f400d80e50086 0xffe09d8011015e 0x232450b88270831) (w 0x11741fa82528833 0x13a21fac8c90262 0xf941d683f513ba 0x8340db816d0b8a)) (q (w 0x38406c84190306 0x5743ab88ff0906 0x5b41b184f8875b 0x17bc52b855f03c2) (w 0x1e7c1d6823b11ba 0x29fc0ae88c90906 0x78c021815d0eae 0x6c072817d0276)))) (q (q (q (w 0x4600883ff015e 0xa942f9401b806e 0x10c50f8b88815f 0x2e620bec0110277) (w 0x1cc4438852509de 0xb8420843f58e4a 0x1c9c0ae84a7098e 0xadc11e84f707ea)) (q (w 0x23342678a1d078e 0x1cc424185950e3a 0x1ccc55887370e4a 0x394021817d025e) (w 0x4be00d80110e42 0x21c2170ca291711 0x5743938329077a 0x1cdc26e83d71712))) (q (q (w 0x1ccc021801b05c2 0x44097873b02fa 0x8ec04f83488037 0x88c52e8251049e) (w 0x2a3c39e412f8e4a 0x4400d817d825e 0xef642b865a8693 0x287c1fac5d10e69)) (q (w 0x4bc39c804307ff 0x5b220cc0110036 0x143410680d70182 0x1cac39a871b08a6) (w 0x1c9439885d30ba2 0x114e241812f0e72 0x13741a084430d69 0x1cc402184530e76))))))) (q (q (q (q (q (q (w 0xd2409782c90e6e 0x78c24180e50036 0x114e00884190e66 0xf5c39d850d07e9) (w 0x1ce420c8453078e 0x39424181e3025e 0x461a4801b0022 0x1bf200dc1dd10ed)) (q (w 0x44072c6e30b9e 0x1a4189887e8693 0x1e4438886cf01f6 0xb41d886ae8627) (w 0xf5e50f8a0a8763 0x78410a44198086 0xf6e2b683da88a7 0x1482064c0c91325))) (q (q (w 0x2dc305823d0322 0xc9424782ab0cee 0x19ac2cf848c893b 0xb340e3883f00a6) (w 0x3cc05b80cf0c9a 0x272404e826b0572 0x285c3a284f70646 0x170419289110906)) (q (w 0xf1c2e2815f14a6 0x10c514815d093a 0x6dc20c834903c6 0x57424e83c70b8a) (w 0x128204ec0431452 0xb64079c9110bfe 0x10c0f18a29013a 0x594072409d8832)))) (q (q (q (w 0x24a204ec011013a 0x2a434040e589ba 0xf0c1df823d005e 0x6a20e3c0d313fa) (w 0x57c1a44297852e 0x10c0ae849c8573 0x1a4c072449d89fe 0x4b433e86c50fb2)) (q (w 0x8f40c881a903ca 0x23945c983cd0f5a 0x1064021848303c6 0x2e4a263c85d078e) (w 0x6c411e8755079a 0xd24021815d098e 0x127415c84ff013a 0xae601781a8813b))) (q (q (w 0x8f41b781b3156d 0x2e920d9c0d3077e 0x270c250409d813a 0x5941a4449d942e) (w 0x207a04eca0b013a 0xda1a4c78f0b9e 0x176437a409d813a 0x13be3718a29098f)) (q (w 0x13e60b0883b0d61 0x13be008804309dd 0x8e428483230849 0x8542f585ed0362) (w 0x17642af84510dea 0x120c0f185f30a66 0x58427786e30086 0x13fe008809d02be))))) (q (q (q (q (w 0xa7c253839f0821 0xcbc27b823d02ba 0x2bc1e382b711ce 0x120c38e88cd0b2a) (w 0x4436d809d0086 0x5fa057c4ef09fe 0x2dc3768ac90862 0xcbc18b847f0bb6)) (q (w 0x78c50f815d0dd2 0x1b8c04e80430906 0x13bc37b84ff0db6 0x1b8c26380af0022) (w 0x4437185af0022 0x5fe0698258815f 0x27b212cc3c70365 0xfc131829f917e))) (q (q (w 0x13041f683e90b02 0x23342ca858509d6 0x2ac41c3403f8e3a 0x1f841e38678865f) (w 0xc1442f848f04fe 0x186c41f889b0cd6 0x14f40398329027a 0x287c0ae881d0f9e)) (q (w 0x1c5c07d8b831056 0x1a6c197803f0f2e 0x10c2f980af09fe 0x5fc5bc432f813a) (w 0x5fe2d885d911f2 0x2dfc1c3c3cd1259 0x15b4069898c87d3 0x9644d843ed81ea)))) (q (q (q (w 0x1e241f483ed0f0e 0x1e1447a832b0bae 0x5fc3c687910d7a 0x15244d0854b14f2) (w 0x13fc0b282091452 0x27402185f3015e 0xddc34c417f865e 0x27f420f836f0646)) (q (w 0x9662f9848301a6 0x2dec3e483cd0a45 0xfb62ec803b1042 0x1e1c19483cd0a09) (w 0x1e4c3c88785153e 0x287c47f825907da 0x27402180af09fe 0x225212cc17f065e))) (q (q (w 0x223c0b2832510ba 0xaae0b282aa87db 0x19dc5b7860b03d5 0x59419241eb891e) (w 0x2dc11e819103d6 0x13fc1f680730556 0x7ae12c817f015e 0x4f430d86071509)) (q (w 0x1ef43ec832900e6 0x7ac1e6856d0fba 0x9640bf832f09fe 0x7920f5c04302ba) (w 0x4440c8837702ca 0x79624180d3047a 0x1e1c194838710bd 0x1e4c3c28a9f0f1e)))))) (q (q (q (q (q (w 0x10c0ae81e503d6 0x5fc19780af09fe 0x59418941eb84b2 0x13fc1e685d91042) (w 0x7ac0bf832f015e 0x1af2155c1eb0076 0x13741e6834102ca 0xaac3c9878f0f0e)) (q (w 0x9640bf832f015e 0xefc1a281968557 0x202c1bb836b078a 0xc4e46e85d911f2) (w 0x8f40d982970785 0xdac0cb41b381a6 0x1e444418377117e 0x6cc1f383130f1a))) (q (q (w 0x23744fe823d044a 0x7ac2ad82ab01a6 0x2bc27f81e304b2 0x5fc04e80430be6) (w 0x65e31c8abc82ff 0x6ce02181e31562 0x217a0f5c17f06f9 0x1f3403982598652)) (q (w 0x96214bc8291036 0x1e4c3c78785153e 0x7a212cc2970baa 0x8f40c8816510ba) (w 0x182c30f82cd016e 0x195412c87e6852f 0x5fc0d981eb052e 0x96604e84ff015e)))) (q (q (q (w 0x9640e383c700dd 0x6cc02181e302ba 0x2740f580af02fe 0x1bc0bf8abc80df) (w 0x2ac401f85f280df 0x4ee037813a807f 0x176c0ae81e50841 0x10c01f82e11712)) (q (w 0x1cc405784ff013a 0x1114037813b0e42 0x172437c406f80de 0xa6400680a2813b) (w 0x1a6c2f988cf0eae 0x674111823b143e 0x1bc43e800d8782 0x12aa051c1e30086))) (q (q (w 0x1bc05180af83c6 0xef410b83208277 0x20ca0bfc06f03c6 0x4ec0bf80b98172) (w 0x11ac54b40a38146 0x11ec1118757119e 0x1bc02181e3013a 0x28c00886fd0b62)) (q (w 0x1d5c2668582813b 0x287c11183c10be6 0x28c2d886cb0277 0x10c0378a1f03c6) (w 0x6ce2e8866882ff 0x1b2c54e8839097d 0x5fc05741c79626 0x18bc31b40af80de))))) (q (q (q (q (w 0x4f4134861b0bc2 0x3d442e826100a6 0x33452b81e1081e 0x57432e818b038a) (w 0x864489815f0906 0x2bc0bf81e3142e 0x1b2c021806f013a 0x2bc3b1417f815e)) (q (w 0xf340ec41e58086 0x5745c380b70f5a 0x5fc0af80a30086 0x2bc36581e5013a) (w 0x28e44881e6813b 0xb8c3e88b390cd5 0x262057c81f0dae 0x12ac2668a77119e))) (q (q (w 0x17cc11183c110ee 0x114c347417f9192 0x5b40bf82c9042a 0x287c2e886f483b3) (w 0x79600886f90086 0x10dc1d680c10ca5 0x78c2e285ef078e 0x44037809d0086)) (q (w 0x10404a81048183 0x4f409f85d30326 0x182c30f81e909f2 0x30437d80e50d2a) (w 0x1bdc37c81e50de6 0x6c40db820f0782 0x4ac03481d90306 0x1b74372816d0d62)))) (q (q (q (w 0x44021848303c6 0x106037809d048a 0x17b4129843115cd 0x114c192885d03ba) (w 0x78c48b88ff042a 0x256037809d0086 0x191a060c8c90c89 0x33c1af80150672)) (q (w 0xacc4df4105816e 0x8f40d4894f0012 0x156c274811f020a 0x3d42f98a6f081e) (w 0x246c11082530862 0x114c46781dd0bda 0x25406082d9042a 0x232402181e302fe))) (q (q (w 0x1bc04e804102be 0x29fc0778a30812b 0x6144648a1f1512 0x6c41e0820f0306) (w 0x186c3dc8878820b 0x29941af813d051e 0x94c192885d01ea 0x1494285850902ba)) (q (w 0x3bc2e2891b14fe 0x17bc11c80b701a6 0x60c0c2815f0be6 0x4140d883c1036e) (w 0x25410780430082 0x1ba2020c09d00de 0x1a9c0398123110e 0x73c07a8a1f0146))))))))) (q (q (q (q (q (q (q (q (w 0x93c12887570372 0x81c1068a57152e 0x78c020816102ca 0x1bc46480110086) (w 0x5f40374041813a 0x83c06040958082 0x1ce2060c917013b 0x10c037812f07fe)) (q (w 0x103c1fa41058082 0x7742f6825314de 0xb6439c88fd08a6 0x171407785ee8257) (w 0x9bc06985ee82fb 0x6dc0be873b09ba 0x414399812b0306 0x2540af80c10e6e))) (q (q (w 0x10436d812f02ca 0x10c0f1801100de 0x9c09487748023 0x8f41bb81a90006) (w 0x266c1cf80df0222 0x10c5148a0a8083 0x2560a9801080df 0x4163c38b810f09)) (q (w 0x1f8c40f89190fa1 0x106408285cf0dae 0xc94247866b11d6 0x4a6037804302ba) (w 0x4ae06f843b0081 0x173c37183cf0f0d 0x5740958129073a 0x10c0088419012a)))) (q (q (q (w 0x173c057412983c6 0x102057c105016a 0x4ae06f8041970e 0x123c338889b015d) (w 0xc94094812b062e 0x44021848302ba 0x2540f1806f0832 0xb64145406f9416)) (q (w 0x55c0378ba4812b 0x69c3a0406f8022 0x55403740af84d2 0xd9c1fd406f8022) (w 0x4a61bb812d055a 0x1b4a096c9170955 0xbbc4a3412f9576 0x64e2a489e082ff))) (q (q (w 0x109a074c54f01d1 0x11dc49341d9801e 0x7ae1cf853a83cb 0x28aa10bc557112d) (w 0x13cc58442598142 0xa3e558885684df 0x214a0e3c00b038d 0x12d42b94297871a)) (q (w 0xaae25a85a68533 0x17fa164ca6f04a5 0x244458142e19222 0x76600981d885c7) (w 0x2e920f2c55103c9 0x61420141c7838e 0x1bc09687628627 0x1f3a197c1e30086))))) (q (q (q (q (w 0xcac181425b84b6 0x93c2598744868b 0x9421afc90f0a3a 0xd9e111823b0282) (w 0x36c06a81c71635 0x44037804306ce 0x9c0e3808686d7 0x55c0ae836b029e)) (q (w 0x78c008804306ce 0x1bc1b386cb00de 0x9dc1a640878022 0x53e4a58381071e) (w 0xd9c043811b1625 0x7aa043c01100de 0x37c0a1811b0816 0xbdc21586b88287))) (q (q (w 0x1b2c066840f0a8a 0x13402781550906 0xe7c0ec802702e6 0x8ec11081430eba) (w 0xb820e3c0df047a 0x8f410c81c70f86 0x10c0f180df0476 0x21c197806f0022)) (q (w 0x1bc04380df10da 0x26dc323406f8022 0x21e36f80150c96 0x15ac48d850b0be5) (w 0x94c12881dd0432 0x93a0e3c06f0086 0x246c0f081d50ad6 0x271c3f741eb8eae)))) (q (q (q (w 0xd3653385ee865f 0x71c0a0811703d6 0x71e037801103c6 0x154484842f16d5) (w 0x9ac1388741039e 0x171404085a107ee 0x8840d881b70b7e 0x94c12889570132)) (q (w 0x2ac40aa81531192 0x103c4a7855a83d7 0xbbc1798177015e 0x17b4351846304da) (w 0x8f411d81e103ba 0x46c08b81130bde 0x17cc16c81eb0282 0x120c0f181c71562))) (q (q (w 0x55c0a9806f0086 0xb6453f41c78022 0x9ae0e38abc83d7 0x1e3c3cb893b0d79) (w 0x39440d42f38f26 0x181c3698829105e 0x122c1b5c6710baa 0xc941b5848e86fb)) (q (w 0xdf4218842b05a2 0x18e450f82f30986 0xdae037804303c6 0xc5c0ab81c704d6) (w 0xdf6241801102aa 0x130c08a831d0429 0x5040ab81c703c6 0x9ac445801106fa)))))) (q (q (q (q (q (w 0x71c037819700de 0x219a08ac1e30086 0x65e082878511d6 0x1b4c40d89190f99) (w 0x23ac08287e70baa 0xc941e3848f0cd6 0x9ac50f815d053a 0x4402181e302ae)) (q (w 0x1bc08a8ab1038e 0x1d8428a833a820b 0x50408d8113047e 0x456111887704a2) (w 0x1b3c410893b102d 0x55c17985d91706 0x41402185f3022a 0x120c0088155062e))) (q (q (w 0x1e140368344838f 0x1b449a426b8d7a 0x9ac2ec86cf0f92 0x9a41ae82f9057a) (w 0x23e401d893f074a 0x123c33588eb1166 0x2dc0a3814101b6 0x67447f823d064a)) (q (w 0x78c0c181d3038e 0x17cc08a815702a6 0x120c0aa83170086 0x51e08280111336) (w 0xe40e9c27f0575 0x4643d484db060a 0x2bc1a0806d0006 0x1af43c984890f0a)))) (q (q (q (w 0xd5c4cd878d0f06 0x123c33588eb0906 0x74c3d44039864a 0x136c18280330232) (w 0xd040368091015e 0x1b3c41087af0f92 0x23e435585d90316 0x19ac30788eb0072)) (q (w 0xc941ab848f0cee 0x266c0a381c711fe 0x17cc08a815702a6 0xfe403781050086) (w 0x120c0088155062e 0xe60cb86bc8067 0x1b3c3e4832b07d1 0xe42ec8b830076))) (q (q (w 0x4540ab8917050e 0xc5c08280430be6 0xe6241801102aa 0x78c01c82d90065) (w 0x1b0a019c01102ae 0x1afc35b86cd0032 0x2b200cc6c50da2 0x10c414282470492)) (q (w 0x1b42f6830503ce 0x1d4c38787c70a4a 0x138c16386f30f56 0x185430580e50682) (w 0x181c33588eb0cee 0x1f2a01cc48f0ce2 0x23ac01c88191232 0x1f6201cc48f0cd6))))) (q (q (q (q (w 0x6401c87dd01ca 0x181c423825b0796 0x19c433785db11d6 0xbcc192848f0cd6) (w 0x13f450f815d1452 0x15c424183170066 0x4540aa815702a6 0x1bc08280430be6)) (q (w 0x120c0aa86350022 0x6603781050022 0x235c0d382df0ab5 0x14449b811b0226) (w 0x88c4b2887704a2 0x76406f85f303d6 0xce0aa8157073e 0x440378019157a))) (q (q (w 0xe60f184830086 0x23e2056c5db12a9 0x2be2c982ad06ee 0xcc0aa80df094e) (w 0xe40f184830022 0xce03780190086 0xddc11d857d0d31 0xcc2f9848506de)) (q (w 0x440aa815301be 0x6402180390906 0x22ec05d403380de 0x55c16c834d06d6) (w 0xcc0f1801101be 0xd342f1806f0032 0x37c0198043143e 0x78c03780190022)))) (q (q (q (w 0xddc2ed81c08073 0x182c11e81110322 0x2ee192848f0cee 0x3961bb81290c01) (w 0xd4a05dc0bb05e5 0xe407280bb015a 0x57450f85f3069a 0x1bc02184830066)) (q (w 0x5540ab801901be 0x8ac04140338022 0xe646485ef0306 0x20e11d83190221) (w 0x20c11d85690d41 0x2bc01c85f3050e 0x28a40aa8483094e 0x4406f80330072))) (q (q (w 0x245c021806f0032 0x255a019c0430066 0x17bc11080398286 0x20e06f823d0476) (w 0x25cc1e283110be5 0x2c05280a90eba 0x7640418229000a 0xb6406f823b073e)) (q (w 0x133a054c1571562 0x8f405485f3054a 0x78c0aa80331562 0x37c03780430906) (w 0x1ff200cc0110032 0x19cc3e040338a4e 0x181c4e388630a4e 0x21043fd85b30d4a))))))) (q (q (q (q (q (q (w 0x172c3fe40a99006 0x1b240548a1f015b 0x55c40188050b16 0x5543ea83151002) (w 0x643ff815b0032 0x90c19b40a982b6 0x15842b385910b1e 0x1e2a057c5b30b72)) (q (w 0x2a41b380bb8b9e 0x2a600c815b100a 0x39640285c91001 0x2022082c01902b6) (w 0x2a40828a29025a 0x2a600c815b03c6 0x142c2f7814104a5 0xb6448d81eb03c2))) (q (q (w 0x1e2a082c5f302ae 0x78c08281138baa 0x41600c815b1002 0x28a408cc5d10ff9) (w 0x56c05481051002 0x219442f40a98032 0x21040368567020b 0x287c3e08a150ff6)) (q (w 0x1b242ec87fd02ba 0x28a42ec87fc8237 0x4543c5811b0ffe 0x55c3ea80a90be6) (w 0x392054c01902b6 0x217429441158032 0x287c39e86fd13ce 0x46e36585c91262)))) (q (q (q (w 0x181c50f8a23015d 0x186430d8b0d108e 0x20a403480bf027e 0x20c4369875b0df2) (w 0x2be08d87390f66 0x2bc08dc5110fc5 0x172437e40af8172 0x46c094c3d10df2)) (q (w 0x240a057c0b9015e 0x9fc4f3812d8686 0x1b5c37e80690a52 0x1b2c2e489170e7a) (w 0x1f320a0c0af1626 0x245c40d8283025a 0x14a413f8b130d96 0x1ce436986f900d2))) (q (q (w 0x46c09480af0282 0x4540b581690172 0x184c3c540af8152 0x17342e786030fca) (w 0x173c0d6878a8237 0x6405780a9100a 0x2dc0c8890c8253 0x1a4301823b0472)) (q (w 0x201409481650d92 0x4a605480190e5a 0x17cc3958107142d 0x173425889051526) (w 0x129a083c1e30e7a 0x1d5c11185830276 0xa0c3c2412d9416 0x279c2e781ad0f1e))))) (q (q (q (q (w 0x4fc30c88ad074e 0x4b42a7893110ba 0x2b02096c5f303c6 0x2fc37e85cf035a) (w 0x20cc1e886fc8283 0x4b40d682950b9e 0x5ac0b481070282 0x41e05480af0252)) (q (w 0x1f8c2e781ad0f0d 0x5a405780a9020e 0x260439540af8252 0x2a421c41078b12) (w 0x246c29289c68253 0x1cec0f182d90e6e 0x174c0838854825b 0x1cdc096868d108e))) (q (q (w 0x1cec50f87331452 0x1ce400c872d02d6 0x1b6c1e880af0252 0x1cec00c872d02d2) (w 0x752083c0a90e52 0x21dc1288051119e 0x2e240f181298446 0x218a096c0a9020e)) (q (w 0x217426e8a09020a 0x24c439987370e4e 0x41c09680231452 0x1cb439d816b0d6a) (w 0x41605480190e52 0x2002083c75714fd 0x4b600c81198232 0x94c12881df0ad5)))) (q (q (q (w 0x1b0444941439236 0x2041508499084a 0x112c08e89810cea 0x13a43ab81431236) (w 0x2af4057812d03c6 0x4f40dc88748287 0x1a54305861f03ce 0x246c42085250ac2)) (q (w 0x1a406082d90ffe 0x2bc00c81e30d92 0x240c04981e48183 0x24e13f82830f82) (w 0x15441688aef131d 0x1cc33187c10c3e 0x24c29483a700ca 0x1bbc05f85d30fca))) (q (q (w 0x1fec0608165062e 0x1fe40a18105143e 0x6440087d50f4e 0x24e00c88010226) (w 0x1b543668aa70da1 0x6e40f340c18da6 0x20a42ba85b28227 0x19020a3c5611056)) (q (w 0xd842b2862b0662 0x12e440d881902de 0x7c0a384a9054e 0x211c29483a50182) (w 0x22b412b861b0c0e 0x30605f813f0c32 0x1fcc18f844b0931 0x20bc59785d30aca)))))) (q (q (q (q (q (w 0x7a406083c707a2 0x44c1278a430356 0x4fc30d86070c5e 0x246c29288c9017e) (w 0xcf2060c1e305b2 0x19d42d584990612 0x1b1a089c44b1302 0x30403486d30ba6)) (q (w 0xb640898b3d0ca6 0x4140f18a1f1452 0x5ac05781431116 0x1af2060c09302d2) (w 0xe920a3c6d30baa 0x1e5c3c9878f154e 0x1f320aac5d5052a 0x25c4431835d10c2))) (q (q (w 0x55441788291446 0x186c42388ad0c0e 0x130c05f813f0c32 0x112c0a3872f00d2) (w 0x18e450f87e70986 0x24c0b581690182 0x41405781e30286 0x1ff450f87fa8127)) (q (w 0x1ff409482748183 0x50e00c809303c6 0x1f5418b85290ddd 0x1c2c07d8650828f) (w 0x5940af86c9142a 0x1cc141878b028e 0x3043ff87c104aa 0x13f45148a1f02ba)))) (q (q (q (w 0x640f187d50286 0x50e04985f3020a 0x1bd200dc01b03a9 0x8944ea41478e12) (w 0x5562c38429084a 0x276c4b880691769 0x27c11f419787a2 0x129c2668179014a)) (q (w 0x10940aa812100a6 0x51c0cb835d0852 0xec47c8b830896 0xee2f981e30252) (w 0x29635e85db0d8d 0x1e4c3c2840916e9 0x218a0a3c7030f12 0x1fbc3f587bf0cda))) (q (q (w 0x51e05281470bb6 0x112c212851302a9 0x1f3a0a3c35d028e 0x65c1d4881d0506) (w 0x186c4568607028e 0x51e05f82cd0c32 0x1ba407d828310b5 0x1ac437986e30dee)) (q (w 0xc9a0a3c1470db2 0x1f643de861b09ba 0x1f8436283db0fba 0x287c4988255028e) (w 0x5ac0b4803b1452 0x24c2f9814302c6 0x2bc05481e3020a 0x24e2e488048077))))) (q (q (q (q (w 0xf1c31383610745 0x136c29785c50d0e 0x159415481db05d2 0x1a2c048808f10c6) (w 0x193c475860f115a 0x1b4141885f0caa 0x57406087c1142a 0x1e94364812d09fa)) (q (w 0x177c40087d50fee 0xec08a8ab10ffe 0x83437540a98032 0x1f943c587fd0a9e) (w 0x174c2ea85d10be6 0x2ac4054815702ca 0xec0f18801022a 0xd9c0d640a98032))) (q (q (w 0x8ec467861d01de 0x201405d82230782 0x2be00c803b0152 0x2a4057803f0c69) (w 0x126201fc03b1222 0x25641a58355163a 0x2c4c3658031110e 0x8f411080e30012)) (q (w 0xc840da84f50472 0x24440f183bd012a 0x56c01d816902d6 0xc643e8ba5007e) (w 0x28b204ac0c306d1 0x15942e9872b0a4a 0x282442f88eb0d16 0x10e4498872710ba)))) (q (q (q (w 0x56c0b587370e72 0x2a60ad87290e66 0x8842f7800301c5 0x94c128895703aa) (w 0x89c3c085ec815f 0x78c2ad84e90896 0x38c58f82528187 0x8f40f382210372)) (q (w 0x186c0c8862f0472 0x194c05f813f121a 0x260458385ec820b 0x41459e412d8896) (w 0x30c498885d025a 0x5a40b581630be6 0xc455880a902b6 0x1272054c03b007e))) (q (q (w 0x2a4061c4a10362 0x5ac01d8ab105b2 0x2a60f18031007e 0xed4040856f0bd9) (w 0x6e427483fd0896 0x21742d084390146 0x2bc47480dd01ea 0x56c0b4816b03c6)) (q (w 0x2a450f8ab1007e 0x287c55e80310076 0xcb43c240318152 0xc1c5d385670d7a) (w 0x15f426d842f057a 0x22044ac834b0b8a 0x89407180090242 0x24340c88239047a)))))))) (q (q (q (q (q (w 0x17f451481631222 0x186c44d8607035a 0x21740b48141027e 0x56c0b5803b02ba) (w 0x282c01b80b5007e 0x5a40ad8031035a 0xc40d683d7007e 0x2a601f816902b6)) (q (w 0x2a4466849513d9 0xc601f803b0062 0x17d201dc5d30fc9 0x1b4c3f8871500d2) (w 0x6dc145403f8e72 0xcb442f40a9830a 0x2d609d84aa815f 0x4164e3884910a9))) (q (q (w 0x8e2090c0fd115d 0x134a096c24f03da 0xd7a0a0c1a30aae 0x1e2a0a1c5530396) (w 0x1b2a0a3c787079a 0x5960188001097a 0x20cbc4bd0001 0xc400041ad8536)) (q (w 0x160c52483c0836b 0x17cc11180010cbe 0x71e25e8a0a8383 0x74e40283cd0fc5) (w 0x7040eac1c70001 0x285a0b2c1650062 0x17cc111854d08d6 0xe43a241c19452)))) (q (q (q (w 0x8f411d81b10442 0x56c06f82d90ff2 0x39c2dc403982ae 0x17c423813f0122) (w 0x1a54346861f0c1e 0x1f3402fc32d10c6 0x1be439c86d31446 0x1b5c02f87d081cf)) (q (w 0x172437e8a0d0e7a 0x217445280b901ce 0x57401c80e502d6 0xe600c81650d96) (w 0x2442da80eb0b65 0x1a54346860f108e 0x202fc32d10c6 0x17a01cc0b50072))) (q (q (w 0x3dc02c409189ba 0x23ac09c808f00ce 0x1a2c2c6861f0c1e 0xcb42b3805f0d2a) (w 0x243c2c1405980d6 0x17cc11183c103ea 0xe425e84a70d96 0x27f411186ca8073)) (q (w 0x202fc1650072 0x6a401782ff022a 0x12f4069823d0362 0xe44fe822300be) (w 0xe6505802f82ca 0x1b4202fc2d90185 0x19e39b88a70cc2 0xb32047c02f1749))))) (q (q (q (w 0x1a54088861f016e 0x1af42fe886306ee 0x1c843c2879302d6 0x137400080190f16) (w 0x4ac2e787930f1e 0x59404784bd02ba 0x1b5a047c039005e 0x3ec0b5813d033e)) (q (w 0x6439e8073100a 0x574000812b0fa2 0x1e6438c8ba5097a 0x594047882d141a) (w 0x19a047c039005e 0x2c12033c15b02d6 0x58c08d40b5830a 0x83450a40b98032))) (q (w 0x2e400040c3957e 0x2e601c84bd011e 0x2e400c81631009 0xe404784bd0002) (w 0x21f4017c02f1726 0x17cc2ab813a8073 0xbe017803907ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(3,1026919682631073927),(6,8966158073395106136184),(8,10603995183),(10,657604719695413264),(11,123160269013145),(12,794671),(13,8966171564951662321802),(14,73148203431966121018425546),(17,1094503917570736158),(19,1171591),(20,1135009370477772934),(23,138555110064350),(24,14899920943),(25,8634085101539662078048),(26,708172432675303145588157923375),(27,138550948642846),(29,123159932985440),(30,10551929466763308425241),(31,708174850526816272957429399599),(32,40379965875886024330060099264372244630),(33,14966071343),(44,741813905318511343622041370168321227526577526661913427985),(45,76171182144862937689718954),(46,1139540463063883979),(47,8929305122042312769680),(48,586850075887736166076705276042),(51,86447051553013547785912399),(55,16912228399),(56,1026942225639678146),(58,12618090910408166268950),(59,9187564044322335940742),(61,136904030486741),(63,7158151948349799022735),(64,1103514963975757970),(65,9335142494467077398687),(67,5030631838869039490890523363606625),(68,927837191354318991),(69,71939794188743398680805580),(72,299616552525258925624019525646),(73,138553498427488),(74,616566986015765835073474797762),(75,1085496715900305582),(76,1026919682631098536),(78,1139543212312453294),(81,211692274311184398),(82,119859250855952),(83,133055739748507),(84,138555177189545),(85,129208120254683),(86,128657893859424),(87,100949475365900790123339790),(88,14161502355),(90,133053390643369),(93,123157785583712),(96,1008928369436049504),(97,67707446767720100629577809),(98,123157785346139),(99,936862535504150670),(100,12147957907),(101,9298240007917838819515),(102,129205167038618),(104,1094501165839007912),(107,9187505488733838868674),(110,139104597442794),(114,138554707279968),(115,337600321797907737355071058478148331905038),(116,1094503917571096749),(121,76171514204273412018749620),(124,194071386488912),(130,4464634545524142039128),(131,76473708765688922161766574),(133,128108608602279),(135,8670969634721742692491),(136,8486502191235264528534),(137,42041866003515193329132114621479944336),(140,133056612270176),(144,12654876279175219691534),(146,981886983952629915),(147,8412728724089973891266),(148,133606367781038),(150,12550815919),(151,8929151952371149299727),(155,14966661279),(160,9150666051479267565736),(161,8670987630975357649064),(163,8265105217604838694970),(167,4908922547125553426963671872061578),(168,9335174031759701098648),(170,4929185149688613447311567464153244),(174,15772401871),(179,131957033582792),(183,1324114368224616454),(184,8965991420965225054342),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,810742502202146832),(190,9335174025160147959961),(191,128657693171867),(192,873797843311214726),(199,133054732132430),(201,132506655146153),(202,9187573055923462799573),(203,15772401710),(212,1035923583082487942),(214,16175054894),(215,1135041812513890484),(217,1053922586415644787),(218,14899921070),(224,76171477315289413983125691),(227,138553364791471),(232,837765199746654346),(233,9298167937122211668057),(234,138553364791342),(235,71939720181062681064751242),(253,8597191663976556691608),(261,76473561164708137047490754),(264,100949475365906288218857546),(267,127558852821167),(271,123159933567072),(278,124808999395466),(288,1504313881341321230),(298,73451099055230871552876718),(300,12550594707),(302,125903880405126),(307,5132038960215377093856660039467202),(308,106662426919046),(311,136905372803250),(314,123157785436256),(320,436896997912944662),(323,16175055055),(324,12027736550504451858438),(325,1135044011537268916),(326,1076488417939357864),(327,136905439977641),(328,139104597401773),(329,1139544312495554741),(331,72543851211627149206864016),(332,626471715551038917278556504230),(333,16175055023),(335,76473745663674071131947202),(336,1067476821644869837),(341,5030644245473768577275681973067970),(343,1121518367436062921),(344,601710194387062244390360170690),(345,16711819465),(348,1035937327380496551),(353,128654538793098),(354,8191327264457543041159),(355,508966138031046673),(356,8154375214119725023388),(359,616563661100750440629039333570),(364,131953543463056),(365,981897982156300426),(366,1053955576194228362),(368,76171514204273412018700455),(369,76171514204273412018692263),(370,133056410927290),(371,126458468450406),(373,1094496769738989715),(374,9298244509318174679241),(381,810746350761476216),(384,139104932921525),(389,12550840474),(390,1121527714358689959),(393,1139547610426065065),(395,1117015867252736089),(400,623997044361407791257663946920),(401,134704335896755),(402,1080977169931051089),(407,111230030823552511126593626),(409,10551929449170048589841),(410,981883686357368922),(419,626470808782878213465190285513),(420,138553901662310),(423,139104932790453),(424,76473745596115677668245698),(425,9150422813660022513722),(428,9187577550176570228888),(429,102815746990219),(433,9187568539678377894089),(436,136905372786904),(442,8191340772507713200275),(447,981902380739747986),(448,1089988771796639890),(449,1089990970819895442),(450,133057082015930),(452,129205166907531),(453,623997044324487282064988283088),(457,16443154598),(464,16913219643),(469,15436497070),(472,119310837670039),(473,127005338452110),(474,4908922547125590342974219367334092),(475,14899601575),(484,133056410632361),(489,9150589446846235230297),(490,8265136760399987286172),(492,8412728726839155589314),(494,8412728729037172129949),(497,120409073991837),(501,119861331779735),(504,576949579732942313738684973250),(505,136905574064281),(510,12550750355),(514,9187505488733100589209),(515,119860593377358),(519,1090000867967975594),(523,139103993299117),(526,8634085116382599127127),(534,9335169514413695025309),(537,8929233021562488823895),(538,9335124487216131956941),(540,133056611729438),(542,133605831172243),(545,1035953271171563665),(546,133053390503966),(547,810743601982406702),(548,12987070839973862924305),(550,1139532766214004890),(553,1080994214375129232),(558,9335079443521531822237),(562,1135030266232520860),(563,202325776801900),(589,1657461568445489260),(590,8929260061856380600488),(592,133053390684326),(593,16242229475),(594,16242262243),(595,15705358563),(597,133606099345582),(598,31133086873890274500878350),(605,16308985879),(606,15772401839),(609,16242131130),(615,9335174031211019157671),(616,130857454854339),(623,1080992019110232231),(624,2951834876848101343246),(627,1135044011537268886),(628,16242262234),(632,999920078253801619),(635,1080992019110232232),(637,1117024664621220008),(652,76171477324290564715593902),(660,3247018808625449869326),(661,564568668109027016408521334934),(662,8855491124152126521518),(663,13429788191944845393964),(665,119859250921496),(666,1085496717980688557),(671,76473302896780304889372851),(672,1080994218401956012),(673,16980541549),(674,1135039063399170220),(687,9335061428021698478232),(699,139102986543307),(700,4464634540575601393744),(705,9298276039463032750258),(706,1139547611231813862),(713,1139544311555875029),(724,139104059891867),(726,1135041812513849524),(731,71032730835103358228185226),(734,16711983320),(737,586852495695023035213202129090),(750,14905527720590388707386),(759,139100771680406),(762,1288079523287638030),(763,1071952929991278727),(764,14499438098204019736582),(765,6308998163283954548750),(766,16913219770),(769,123157315821664),(770,529900602323420399103912361998),(771,3481969),(772,3514655),(774,76473450479738993033724076),(776,1139536614840287388),(779,12550815891),(782,1121529912374952103),(783,3547423),(784,139102986543277),(785,3186983),(786,9335079445721964413122),(788,1728659),(790,3383599),(791,3481903),(793,4169432579003224735758),(797,14942313105852063088706),(798,1089951383434608754),(803,1080944184179867760),(804,1657463765858132048),(808,2951834874649078087697),(812,139104396075228),(813,9187564042673940971688),(816,1288072926217846801),(818,15503581334),(819,1071982067720773774),(825,1008928376214077536),(829,31133086873890275574669337),(831,1040455773166624934),(833,1458311),(836,15705350259),(840,8929296118144344219787),(843,134156727763131),(844,9335151502766045298844),(845,1876088),(846,1062978718233223343),(847,1013430877135913114),(849,139104932831445),(852,616563056527160169971572031638),(853,1053944579467083944),(855,977398780709625990),(869,16913416426),(883,436899197472727065),(910,139104933011688),(929,837749804301860922),(930,1026919683100868776),(932,963869287847886934),(934,981864992377716826),(935,1008886590141939808),(936,133605831188693),(939,128655411290286),(940,65893357053015609914392722),(942,118208171557006),(945,138554707419358),(946,8781690634855624401031),(948,4908892835657731691631724427624587),(950,73450656238788712510881960),(960,131957302051020),(973,133057014005819),(975,133056612188246),(1028,128657894359136),(1050,1040449725315760270),(1053,1360112928807968785),(1054,3383655),(1056,9150621011627119288416),(1058,6420237140058287759494),(1059,3449209),(1062,1094503917638443206),(1063,126455515504774),(1064,34760196396652087829258262),(1066,13872496542763753201752),(1070,927828394320977935),(1071,12322888959833724805134),(1073,1657386792259280913),(1074,3023183),(1076,1058448728514674830),(1078,16308986006),(1079,11745304711),(1083,16308986026),(1085,8264983603373677715552),(1086,138554707337438),(1087,1585329197751664657),(1092,8965991420966902775942),(1093,1139547061408850093),(1094,999917328803635350),(1100,3514721),(1101,3481935),(1102,2951834876849175216142),(1103,157786428899408),(1105,138553096355898),(1109,16980418780),(1110,3449175),(1112,1121520017039089872),(1113,3383639),(1114,1058442130840731787),(1115,133052651946000),(1116,3023135),(1118,783706608773414958),(1119,9335079443522806939842),(1121,138550545711150),(1122,255042247670909128711262617617),(1123,125356406595719),(1124,2072805),(1125,8191345281051921670291),(1126,139104933011672),(1127,12550815917),(1128,12550815883),(1130,1089970077615407218),(1132,842260551895662682),(1133,8191196638075298168971),(1136,15101190319),(1137,1139547611231699122),(1138,138554572750960),(1139,1121530463741853863),(1140,15503990991),(1141,3383631),(1143,8412589094907325833362),(1144,2744607),(1147,102815747006603),(1148,15705260218),(1149,1058469622188753101),(1151,15503966415),(1152,127558852591791),(1155,130857387450534),(1156,1080994218401956011),(1158,211690075287896078),(1159,12550840490),(1160,2040037),(1161,12550611091),(1162,233653805056080),(1163,16175128798),(1165,1139547061408858292),(1166,67707926414583520707149968),(1168,71939609680763667063578758),(1169,1071983720074371111),(1170,1071985919098314891),(1176,15772426447),(1177,139102986346675),(1181,4464621029226963468305),(1182,9335110971469245931693),(1183,122060489121946),(1185,9335174029561080225960),(1188,8412728729038447247554),(1189,70730351788228314701971594),(1190,68916963067816319242567830),(1193,9039931536143424225474),(1194,9150566928848098377817),(1195,12550774938),(1196,9187505493132019597506),(1197,15503966383),(1200,71032730812578761746538634),(1201,8892357587952331268290),(1203,1612386530046525510),(1204,120409073991839),(1205,1089998668676251814),(1206,4169319985712931749905),(1207,139104932790485),(1208,4464503924087350042638),(1210,10551947485558790660121),(1212,1094503914617913483),(1214,12148007059),(1215,1585320401323089945),(1216,139104597319899),(1217,136905574064351),(1219,16242131069),(1221,1139544862251368620),(1224,133605831098555),(1226,614091105974102072920221810888),(1227,1099011915513651410),(1228,71939757268233653497479372),(1230,1693488165703065688),(1233,138553096011792),(1234,1026923531391533210),(1235,1288079525166702614),(1236,139104933011692),(1237,134702725243050),(1240,3579064710499651502097),(1241,1288061931101593622),(1244,8781650092566124912779),(1245,1135028616763613340),(1246,1071985919300157646),(1247,9335115476167445512386),(1248,134156727894203),(1250,1585329197751697487),(1251,1657391190910009447),(1253,133055537987614),(1254,16308986010),(1256,1585335794821431325),(1259,139104597450987),(1261,3247018815222519644185),(1265,40213812376413816909377341111314006216),(1266,8855419025868774957083),(1269,136905506832565),(1271,616562149648323484972597002374),(1272,1121530463741403286),(1273,139104932823253),(1275,783713756471443502),(1276,138553498951776),(1277,999917878962176135),(1278,14429864089),(1281,138549069045790),(1282,569519521424225367597751271618),(1283,86867861291024),(1284,711630868967972894),(1285,16913350842),(1288,8929296117045168758982),(1289,136905574195431),(1290,8265069165717538734161),(1291,126455783997608),(1292,12148064403),(1295,15772475614),(1298,1116991675178483832),(1299,136905372426419),(1300,16175161566),(1301,102816283811987),(1303,508963939007823951),(1304,136904701575337),(1309,68917073748281861346967709),(1310,1040455772025438313),(1311,1135043461781430389),(1312,124806650757288),(1313,1026923531391565992),(1314,8412526040113757872262),(1315,8929151952371149840465),(1316,102816485335207),(1317,8043694749677467713692),(1318,1589832798117306385),(1319,8412589098755616530578),(1320,3579082724901046706193),(1321,136905506881717),(1323,125356876390545),(1325,842270998262898835),(1326,16308985991),(1327,1026923530921771158),(1328,1026923530921762951),(1329,10551947481162623344671),(1332,103367622207080622914215958),(1336,594283158688024219005331275946),(1338,75263934283211826116313222),(1340,139104530219189),(1341,1135041810500378803),(1342,1058470170803429546),(1343,9335169527061636006068),(1345,14429864083),(1346,1657391190909968464),(1347,15503605935),(1348,1040456870798917782),(1349,999917878961684551),(1350,138553498845280),(1352,9298280542513910939817),(1356,1053941280395296874),(1357,11745435798),(1358,8670969634721742938251),(1361,927840490828922958),(1364,128656686399566),(1365,981870484633411611),(1366,8670960626972128403595),(1368,16980582641),(1369,136901278662824),(1370,125356406571176),(1372,8265123242997524987979),(1374,16242262202),(1375,1008905284121591904),(1376,7896044219949998620695),(1377,3357573159634495332369),(1379,1089970077414260850),(1381,133606434889901),(1383,355810211635912726),(1384,123159932829755),(1385,1008928925969809467),(1386,1008928918520578107),(1387,9039913525041905909856),(1388,138555110088899),(1389,133603213549707),(1393,3948013091778682150929),(1394,8781708649257690808459),(1396,9003105605290091569330),(1405,9335151504965135564994),(1406,157783073046542),(1407,130857655943341),(1411,344407132515148118647215148768832901570774),(1413,16913350874),(1414,16242262141),(1415,102816082534539),(1416,1071984270165729319),(1417,16913416410),(1418,599229478014840648822615654546),(1420,121508585685149),(1422,1135041811104358579),(1423,981871590655615111),(1425,9335169524304802873450),(1427,133056612122702),(1428,1053945129088696492),(1430,128657491869774),(1439,1026923530921771162),(1440,73450914385104508437086342),(1443,133605092663449),(1444,106665178710162),(1445,601709892007997355497274810502),(1446,9298280528218313679027),(1450,1139533315969491099),(1453,8523269555500486901898),(1457,9187559539076997996711),(1458,75264229480686291741327529),(1459,136905507012789),(1462,125356406562984),(1465,1288061931101593614),(1467,34156102417216046910119953),(1477,1139544862251368629),(1480,138555109081147),(1482,1121528814071783651),(1488,1135009372759752872),(1490,16913416378),(1493,138553498271803),(1494,138553499009120),(1496,138552290164795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314556 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba01cc0190e59 0x704505408f8ec6 0x245c017808f1452 0x21c3a7402f805e) (w 0x1fca043c16d0712 0x39c414408f865e 0x1faa05cc85d105e 0x181c05c85d3011e)) (q (w 0x21744e5813f0c36 0x1aec26e8058811f 0x1b843b5871f0e02 0x1cfc3b387770efa) (w 0x23c3bd877f0ee6 0x85408981630356 0xb6448d8525010e 0x34c07080d90886))) (q (q (w 0x232404185ef016e 0x17cc08385511116 0x6a02cc02f036a 0x954128805102ba) (w 0x1642f9822310ee 0x243a00dc02f013a 0x50a02cca7f03e2 0x17ca041c88b03fa)) (q (w 0x6c251808300b2 0x7d411c4059805e 0x1642f9822310ee 0x2af400dc01b040a) (w 0x1e2c2ea880080b3 0x6402f816b0107 0x55202fc01b0002 0x129c47c80878896)))) (q (q (q (w 0xbc00c805f1012 0xeac2be801b0002 0x374404816302b6 0x17c00d80010032) (w 0xddc043408f805e 0x37c0a98040810f 0x186c06189148083 0x2dc069813f0abe)) (q (w 0x176c3f283770222 0x1f04396884100e6 0xc400c878b0ffe 0x98c0708268813b) (w 0x18c2c0823d00ae 0x142c28385090362 0x17a410a812508ae 0x15e14889810bd6))) (q (q (w 0x1e5c3c980910f09 0x1fbc04887be80c7 0xb9c03185db0fe6 0x21c42e8533014a) (w 0x22402b85890af6 0x2740b1816902d6 0xeac10e82250082 0x23c0ae802f0be6)) (q (w 0x17c00d80010062 0x15e04388f88083 0x1e5c3c9893b0f1d 0x18e0fe86aa80bf) (w 0x1d2451283cd157d 0x10425e80588113 0x1f741e687fe80b3 0x1494082408f9056))))) (q (q (q (q (w 0x29a2048c5890bda 0x51c3cb409d8242 0x12f40fc80628173 0x12f4253802f14f2) (w 0x10600d804100b2 0x19a02cc1f90e89 0x28a4404406382c6 0x6c00080190082)) (q (w 0x58c02b838480cf 0xc451484a702b6 0x6c0008041005e 0x6e020829b00ce) (w 0x6c0178a1f020d 0x10600d8a1f0252 0x400c82750181 0x15e00d84b70082))) (q (q (w 0x19e02082e50035 0x109407a82bd12d9 0x1e241bb844b0852 0x1c0c35e878516ee) (w 0x3063c987910e42 0x1cac1bb844b0849 0x282444e82bd0582 0x5ac42e87370e4e)) (q (w 0x2aac05140c382b6 0x14c11683c481cf 0x21c21484250996 0x30a043c3770896) (w 0x21740b181bd01ce 0x1a12061c15b02d6 0x14bc271816f0c46 0x218c2b281e9003e)))) (q (q (q (w 0x18bc32881bb057e 0xcb4561896d0c0e 0x1cd436781030c36 0xd441088250f92) (w 0x30404380c30fda 0x19c2f988e910ba 0x5ac02080010062 0x12dc2ef815b02c6)) (q (w 0x15c017801b143e 0x6c48b801b12b6 0x7e1108a828037 0x293a018ca430259) (w 0xd4c02f40358442 0x89454140418d7a 0x129c185858280af 0x9a202fc22312f2))) (q (q (w 0x70c59f406795b2 0x8840ba408784a6 0x1efa060c25304a2 0x2042061c7cd0ba6) (w 0x176c3a640e78d12 0x73457240eb8e86 0x206c14187cc81ef 0x1da203ac075074e)) (q (w 0x304081c0550016 0x1da2083c93f12d2 0x40c129411185ae 0x442060c93f0182) (w 0x17c03341038016 0x1bd42e886f880bf 0x206c2e8881680cf 0x44e3a884608223)))))) (q (q (q (q (q (w 0x41c4b4804d0eb9 0x41e19f8498809b 0x82a048c0910bd5 0x137a08ac2710a6e) (w 0x58c2e282391376 0x48611082508237 0x496005811f0ed1 0x4a6131825f0775)) (q (w 0x4ae13b82f10039 0x492096c2b306a9 0xf84094412585a6 0x6541b782ce8273) (w 0x1d44234413b87c2 0x50e158849f05ee 0x11820a3c4af1331 0x44a0aac27104e6))) (q (q (w 0x44e158849f05ee 0x5960c684af0b05 0x1ffa0b7c0190f81 0x440cb40338066) (w 0x1f94531872c8023 0x8f45b1823a832b 0x67e12288f8832f 0x127c17b859308c5)) (q (w 0x9c41ea41ab8562 0x6ee07082c4836b 0x1f920dec59d1481 0x640e0c7fd0bae) (w 0x83c10481bc83b3 0x22e298808b0bd2 0x11bc10281d90001 0x76600c87e4837b)))) (q (q (q (w 0x6ac29889bf1329 0x6d41d08611037a 0x16411d41bd88de 0x1660698b471536) (w 0x1fac0edc4dd145d 0x1efc3f987e50fde 0x6f40cf81ab0bb6 0x6c23783a10862)) (q (w 0x22e22f808a837b 0x6c2f883a1033e 0x7f40a0419f837a 0x76c14441df893e) (w 0x3fc05e85f90c86 0x198409f83050202 0x187c47586c700d6 0xa8c33b866b02c2))) (q (q (w 0x1bb422e8329090e 0x1f943f7872b07a6 0x1d2c3f487bf0fe6 0x57c0cf85db0f42) (w 0x6c237847d037a 0x2f61d08431073e 0x117207fc3a1119a 0xe5434c41019192)) (q (w 0x2f41d0859507c2 0x2f41f2810101fe 0x3aa05ec3a101fe 0x2f4004800f0026) (w 0x88c28c4013848a 0x11bc01740bd9382 0x13cc32d402f88ca 0xa6c45180eb8b8a))))) (q (q (q (q (w 0x4c09d89630716 0xf842de846f1376 0x1af207fc02f08ca 0x1c0c3c9872116ee) (w 0x16c400687850f22 0x1fd42e587ec801b 0x5ac237895b001a 0x4062be811a801b)) (q (w 0x56c00685c1059e 0xf844dd801301fe 0x28a4006c465005e 0x170207fc46508de) (w 0x50c16780ff0202 0x119401783e1001a 0x2c3c0b8400d9376 0x3fe0848178805f))) (q (q (w 0x22240848175049d 0xbe587802f0203 0x40207fc10d01fd 0x15fc4b04101821a) (w 0xbc587824f13f6 0x11640a383d90396 0x2c2c2a9800d08de 0xbdc177869c805f)) (q (w 0xe3c1cd86968213 0xbc08484610237 0x17a017c5fd1616 0xf7417581bb01fe) (w 0x287c0b280bd1476 0x3423784550446 0x17e01785fd1616 0x2f61c783951409)))) (q (q (q (w 0x3fe13c827b08c1 0x146434b837b1691 0x17c08982230236 0xbe58585fd005e) (w 0x1ea006c1630019 0x17e07f846101ae 0x147c0cb81cd0459 0x17c17b82ef0a36)) (q (w 0x1bc0008553040a 0x88c5a4405f8f16 0x34089805700be 0x365858013005e) (w 0x1d12017c759049d 0x14443b405783fa 0xca4542405f939a 0x6ac3c782050f26))) (q (q (w 0x122c33886070f0a 0x10c000805906a6 0x11bc3c5878d0f2e 0x1e242eb87910036) (w 0x1ee2188013001a 0x22c0ef81610081 0x10c000805900f6 0x6c2f8846f0f16)) (q (w 0x1e343c485d70f22 0xba020c00d0026 0x11f458c8223003e 0x7e02082230036) (w 0x1a5c46683eb0475 0x26a2017c5950446 0x1e342e080d705ee 0x3400f8595005e))))))) (q (q (q (q (q (q (w 0x26443c1400d8026 0x4c006826504c6 0x281405e89e2801b 0x2a6c52f400d801a) (w 0x7e01285f68027 0xbea006c9490019 0x1cc294402f843a 0x166478813e8083)) (q (w 0x8e4530825901c5 0xa3c4888a430476 0x16442f407b8412 0x1f3440d8a4700d6) (w 0x1ce436987df1052 0x2f6035813e8117 0x2dc05e40ff8c3e 0x46e1c985c08227))) (q (q (w 0x64430f81130479 0x1cc43186330d2a 0x28c435784d48227 0x129426c413b89da) (w 0x51e4fe816c8287 0x57e0348afd027d 0x596001800b01c5 0xad40b8c5c50035)) (q (w 0x67e00c8800832f 0xe6411780f10165 0x94c1288047026a 0x20ba078c10d0016) (w 0x20041e383cd069e 0xa0c1d9881a8357 0x22cc09f83a700ca 0x6f633b866b0c3e)))) (q (q (q (w 0x76e4e883e30e29 0x1be421980bf037a 0x261a0efc1cb1002 0x177c5d281cb03b6) (w 0xe6c55641db961a 0x26ac040863d0b5a 0x20bc2e0886f1226 0x1f7c0e583c7079a)) (q (w 0x128c07b41e588ea 0x21bc48986650c7a 0x76c0de80b70be2 0x1f7c39c81df03ca) (w 0x11d423c81cb0f9a 0x261c5868ba508ee 0x94a0edc4830bbe 0x21bc489863d023e))) (q (q (w 0x10fc31d41df8396 0x6f4140897f0882 0x77c37c8433017e 0x17743ef87390e2a) (w 0x100423a847907c6 0x76c24187b3101e 0x6f60e584fd048a 0x76e4088a43049d)) (q (w 0x424348841505b5 0x105c49e80cd0d3a 0x76a084c5f10a72 0xeca0efc1cb03fa) (w 0x42434e84a3061e 0x77c0e58539127a 0x24840ff808a8213 0x76c05b801f0402))))) (q (q (q (q (w 0x12942f888110026 0x13a423c847508ee 0x2d5412940138212 0x4e08484e90026) (w 0x7b411c81fd1485 0x4e00981bf1022 0x11b43e681bd1001 0x4c58986cb08ee)) (q (w 0x14e402e8afe8027 0x26c445b405d8be2 0x22e228871501f6 0x1a4c44c887f116d) (w 0x20a429283290aca 0x6ac04586590bda 0x200405a805d158e 0x11b43e687df0e72))) (q (q (w 0x2e9423b847508f2 0x4c3ca8abd0986 0x1df4236819e8027 0x10c3be405d8026) (w 0x2c4403a408b8026 0x1cc05f8529159e 0x181c23385c480eb 0xf41e8861b105e)) (q (w 0x119c03a40fb878e 0x186445685f101f6 0x1df401e861b0c0e 0x5a437c87cd0026) (w 0x11cc39c84710fe2 0x22c400846f0fbe 0x17427485311052 0xb24207403d8a4a)))) (q (q (q (w 0x1d623c810280bb 0x296a045c8f1015d 0x7c07140fb8442 0x884125814e803f) (w 0x68411081728207 0xc0a084c23d0476 0x67409d414f90ca 0x31c2a8817e8277)) (q (w 0x2d02063c4970636 0x135c3fd41018202 0x5ce2f8827f0506 0x4f20bfc2ef05b5) (w 0x26e409141ab8c3e 0x152426841bd87fa 0x112c1da41db89ca 0x2dc07f865483bf))) (q (q (w 0x1ac15e852b0606 0x189424b834681ff 0x45c04341e58896 0x127c08287c683cf) (w 0x41634b89910b12 0x7ae23881690dd1 0x162424f88550f8d 0x211c3e686971322)) (q (w 0x18641ae8365165a 0x1efc07e897513b6 0x7c620387cf07a2 0x1494002837f0209) (w 0x17ac2f681010b36 0x174c3e887cd08b6 0x1efc3ce8b2d0b9a 0x11c423787cf08da)))))) (q (q (q (q (q (w 0xf4420381f10e0a 0x1ef423687cb03d6 0x11bc3e784730e4e 0x17c4333400588e2) (w 0x233408a89588203 0x1734082c7d10b2a 0x1efc3e2879d165a 0x63c002846d08e2)) (q (w 0x16238846d0f7e 0x45623684710185 0x7840c7c4910bd9 0x7e40fe803083d7) (w 0x2f20f8c18d0063 0x5a435986d9017e 0x185c5a441f582d6 0xb0452841ff9486))) (q (q (w 0x82e00b83f68403 0x1232113c169002d 0x168409342298672 0x262093c4990bd6) (w 0x6fc4c5823103fa 0x6242d1898a8133 0x8ae4d585e8837f 0x125c31284950575)) (q (w 0x8fe00285f2845b 0x11bc45883e10019 0x20340fc8a5e801b 0x7b41fe42438332) (w 0x90e121823c848b 0x93c40687b111dd 0x90c07d824f0432 0x203401a82388487)))) (q (q (q (w 0x91432342478f62 0x90c0e482470342 0x36407086468487 0x11444c0816c81b3) (w 0x7f40bd42458bca 0x13da123c1f103f2 0x73453e4249856e 0x1ed40f241cd85aa)) (q (w 0x53c2b241e59022 0x17144e3882e829f 0x126450f82b51036 0xa5c13e801d07be) (w 0x14c429b86071052 0x26cc207861b0a4a 0x10943ca871500a2 0xb5c54e810f0d3e))) (q (q (w 0x112c3da88110c7a 0x232a087c0b70e72 0x43e225810f013e 0x126418f80590605) (w 0x25c441740598e72 0x1be405f805907de 0xde40b4827d0fbe 0x2044214835d06e6)) (q (w 0xaf439c806b0f6a 0x20a202cc44b09e2 0x16407a896d1452 0x112c27882bd0596) (w 0x2a2a12ac7cd0e72 0x9f400e830507be 0x20a414b889b148e 0x198429885370c36))))) (q (q (q (q (w 0x109407a8051081e 0x95431e82d70d3e 0x112c3da8811021e 0x1b4c3e6873900d6) (w 0x146070888c803b 0x9f40b58499003a 0x112c3da836d07b2 0x47c55e410f9022)) (q (w 0x126408780510c7a 0x1ed41b683d904fa 0x10aa028c8110896 0xc7c369805101fe) (w 0x20441ec849902d6 0x1ce422587cd0f6a 0xa842f6405186da 0xf8400d40ff8896))) (q (q (w 0x13c402840ff81fe 0x43e07f844b084a 0x108c16e89fb0039 0x3fc1ec816b00a6) (w 0x7608787b51022 0x74214805900a1 0x1f3407f816b0da6 0x287c274401d8896)) (q (w 0x1660b5819e80a3 0x3fe3be815b033d 0x2c08e80b11295 0x2c616182528017) (w 0x181c2b181a71479 0x194430d850104fe 0x3d44b686610146 0x1294411863d0162)))) (q (q (q (w 0x2a22087c77d00e6 0x6e40e1815f016e 0x291c087811f04a6 0x1f343be88110da6) (w 0x3fc39c800b00b2 0x1df42a7855505ca 0x2ac4414895b0be6 0x5ac369405180a2)) (q (w 0x16620781b91076 0x14940b58a470ac9 0x18bc30384e900b2 0x1662e9861b057a) (w 0x1cc09781590e71 0x17ac29b8952821f 0xfbc00d41598bda 0x2044274849902b2))) (q (q (w 0x13820accb130f6a 0x272c01f80fd00b2 0x1fc40b58a4702b6 0x20a4061810f0e2a) (w 0x1662748b1303ca 0x28c0dc81bd04a5 0x130c3f8871501fa 0x58c4e584e90aa2)) (q (w 0x1b4c0ad89cb00d2 0x1640ac40a382d6 0x187c09e873902a6 0x15940a78695081a) (w 0x28c0618a47025e 0x20a43f8852502d6 0x162051c4e91452 0x28c2f6845b02ba)))))))) (q (q (q (q (q (q (q (w 0x65a02ccb1309d2 0x20442f689bf00e2 0x1c602c8b130f6a 0x15940b188b9007d) (w 0x1c4292816b02b6 0x28a44148059063e 0x12f43be403f89d2 0x124401fc4e9007e)) (q (w 0xfc01e85ec80b3 0x17ba01ecb1300b2 0x64000403f816e 0x243c46a877c80b3) (w 0xf440083fd0032 0x72c02c40718986 0x200427484c300e2 0x2934114403d807a))) (q (q (w 0x5a421885250fca 0x23bc36389330456 0x8141fe87ef0406 0x72c3d187e9049e) (w 0xf42e98b130986 0x171c4aa407189d2 0x6d427b82c7072a 0x56c0d287e50d32)) (q (w 0x28e09887ef11b2 0x28c0b684910be5 0x26ac10186c703fa 0x81412989330262) (w 0xff4477822b0a4a 0x1e8c2a9824f0fd2 0x1fc09140a38396 0x4c405181f70096)))) (q (q (q (w 0x93c1fe88ef1266 0x154c0e5807104a6 0x1fa42748b130986 0x1c601e85d30f46) (w 0xf42e9815b03b1 0x23da03fc0710002 0x3e424640a3839e 0x1b1c01f815e81f3)) (q (w 0x71400c87e502d6 0xf42e984e90372 0x1fc4e580710002 0x26e201fcb130986) (w 0xcb406180050aa2 0x14c43f78565063e 0x292c091840f0a4a 0x1fc01e85d309d2))) (q (q (w 0x2c4c01f83fd04a6 0x6ac34a40c38986 0xfc12980f50186 0x1fc4e580690986) (w 0x1f940b180710002 0x1b1c03880010032 0x93c52b803d0ba6 0x174c3f484c3007e)) (q (w 0x1a4486403d807a 0x1c62a88266807f 0x1fe1f083f301c5 0x216042804b04a5) (w 0x1d140fc81dd14ae 0x30e48880250432 0x21652b88450109 0x4037c06f13f1))))) (q (q (q (q (w 0x94488808481eb 0x2d32012c0c303fa 0xa2c27b8273056e 0x92042c2190446) (w 0x24fc01e407980f2 0x5dc111814d0296 0x82a061c0250442 0x38a07ec3af13de)) (q (w 0x4be237810f82d2 0x5c07184750079 0x4041108223025e 0x30c110825d0432) (w 0x5a409c80e2825f 0x4c400c874e8263 0x4bc1108177117a 0x4bc0fc8056825f))) (q (q (w 0x15e110825d0432 0x4be3a780191179 0x5dc00c815b0f4d 0x15e02b89f70442) (w 0x18f411b88690365 0x30c02b82230442 0x9c10c810080af 0x1bba061c91100ae)) (q (w 0x1fec39687d5095a 0x5bc00080190203 0x423b820d10ba 0x5b2098c3c7007a) (w 0x2ac44ab84530b52 0x52e0038a570273 0xadc4b5828b0262 0x38406d82370446)))) (q (q (q (w 0x33c0618911005a 0x52a098c21900ae 0x17042e28a7b09ea 0x30c48880db0262) (w 0x86402b80cf04e6 0x13d40f580068263 0x25642e085c514f6 0x86413882730262)) (q (w 0x4c648880570012 0x52e111846d0079 0x1f7c3be84330cf5 0x53640d87390df2) (w 0x54e0588a571239 0x40413e83c712dd 0x1cb44028073086a 0xbf424085f10086))) (q (q (w 0x19c20e867a82b3 0x56421c81110f3e 0x53400085c90ba2 0x52c09880c30012) (w 0x128c06d80cf1222 0x536111805701c2 0x56601e8477164d 0x1f020afc14d0446)) (q (w 0x5340a584770086 0x1c435189f2829b 0x5de48887f500e3 0x1204251891100e1) (w 0x1f8c37386fc80e3 0x5dc03888050e7a 0x128c06781310012 0x534240822302be)))))) (q (q (q (q (q (w 0x52c02b80e101b6 0x13cc29a800680e3 0x5de0db8084829b 0x1c42ef828b029a) (w 0x128c488821902be 0x30c000822300ae 0x22fc22e812280e3 0xf2066c417019a)) (q (w 0x10c072414d8446 0x12945208001019a 0x1c426c896b09da 0x244406181310296) (w 0x86411082230be2 0xb406d8009046e 0x14242f3404380ae 0x1c6214842b0102))) (q (q (w 0xe041298517085d 0x103a038c0710d46 0x30e1ac85e50836 0x30c2f68b070bd5) (w 0x88c0a980710496 0x200404985f30442 0x88c0f180190ff2 0x15c07080cf01b6)) (q (w 0xd400040718086 0x1c402b80091222 0x6401d880080e3 0x1c400082230077) (w 0x15c004891111de 0x8b2038c2210432 0x142c5b685ed036e 0x24e2f982530162)))) (q (q (q (w 0xbc40f085090a81 0x212058c5ed084a 0x36c03d80a910fa 0x88c02b80cf01c2) (w 0x20405840c38086 0x17cc06189810896 0x1c403d80430442 0x33c070822301b6)) (q (w 0x255c003407b80ae 0x1ec09180930152 0x88411188ef02c6 0x8406d80090432) (w 0x24440218057005a 0x115c310400780e2 0x35c20280e28013 0x1c08b89a48043))) (q (q (w 0x884477852c8087 0x4ec513800f0432 0x129400380030086 0x10c09b80df0446) (w 0x49408b80751222 0x53411180df08f2 0x3c01a4043800e 0xe0a01ac0071222)) (q (w 0xd400040578722 0x1e41d98176806b 0x289c10c82230516 0x2ca038c0070392) (w 0x11742f98135002e 0x171451884f50ab6 0x117c07840759222 0x168403a802100f3))))) (q (q (q (q (w 0x94c0c180471316 0xc1c4810d010e 0x103a023c911001e 0x16ec4b5855b039e) (w 0x113c17782f70d32 0x25ac2ad407584ee 0x17ac2f685bb0a6e 0x9dc07e85f300ea)) (q (w 0xc01083b104e2 0x244429f4075801e 0x11c03a87810b8a 0x244401a81e30432) (w 0x8dc0038a270086 0x1d1203dc2230442 0x1ec20b853716ca 0x16842e2800f0bda))) (q (q (w 0x86402380750b82 0x10c488803503c6 0x88411b8007144e 0x73c02e407b8446) (w 0x20842eb87ee80bb 0x20451781c08103 0x136c129811f02de 0x179402e84310b8a)) (q (w 0x8dc48880750b82 0xd40f1804700f6 0x10c1108219144e 0x21a03dc223000e) (w 0x171403d824b036e 0x884111804700ea 0x244400382370432 0x289c01a804303c6)))) (q (q (q (w 0x1d611186cb008f 0x13b42a78aff0e89 0x94c02981771222 0x11c1458075039e) (w 0x289c00382190446 0x14e0d7807e808f 0x295c071812d1161 0x2c744888a2702d2)) (q (w 0x14c2e08a7b04ee 0x1c0018043008e 0x14e11182210432 0x242417a88b1021d) (w 0x289c0218003039e 0x1c02380530bda 0xabc2e140758442 0x5a407183e108de))) (q (q (w 0x1d4129811f00ae 0x88c2f585ed0b42 0x1c00780030442 0x14c02389110086) (w 0x1d140f585f280af 0x13ac27a805d0ab6 0xfbc2e085c50bca 0x14c02b845b0c4a)) (q (w 0x3c10c8223008e 0x24440218a27000e 0x129201ac03503c6 0x11e33f883505aa) (w 0x11c071822711fd 0x88c14581b7010a 0x23bc01a8a270006 0x3c4888043004a))))))) (q (q (q (q (q (q (w 0x88410c8237000e 0x171414685f2804b 0x17b40778227036a 0xd6c229811f02da) (w 0x11e488808716da 0x5f4010807902d9 0x11c0c181b70b8a 0x86488800f0006)) (q (w 0x38c312844b06c5 0x11c453a8169024e 0x23bc0128a570042 0xc10c82210446) (w 0x10c5138007001e 0x8f4003c911006a 0x8f454482e2801f 0x86411187451522))) (q (q (w 0x5144ab4021800e 0x295c09c891a804b 0x60c10c822303c2 0xd60fc80170316) (w 0xd2021c1f901e9 0xf2012c043004a 0x295c003816d085a 0x7f409b80170bde)) (q (w 0x86411188c90e8a 0x10e0378035804a 0x11d444c84490fd1 0x15e42b380890d26) (w 0x50419c880709ba 0x204c51f87f902f6 0x80c0fe8243095e 0x10c00088c30062)))) (q (q (q (w 0xd401282190446 0x2afc00c84468087 0x864021820f040a 0x17245634043804a) (w 0x16c434d8020808f 0x9601280350086 0xd60f881991569 0x9640c081db0195)) (q (w 0x6a44878757039e 0x1a6c01a85f1156a 0x96409740438b62 0x94341823b11a2) (w 0x9411c88cf006a 0x12bc4e0804680a7 0x20540c388cf031a 0x14c25a84b30bd2))) (q (q (w 0x147455e4025804a 0x8e454381ed0946 0x17a42f8859d0462 0x11c0fc8ab4808f) (w 0x11e01288c903fa 0x80c06782450079 0x11c10e823d0292 0x3e2029c2391266)) (q (w 0x22d403e8057864a 0x80c292805304d2 0x8141188b8b1432 0x8e44998431008e) (w 0xc9444f813e80a7 0x19645a807d00ca 0x1f7412288510fdd 0x9a406c80cf011e))))) (q (q (q (q (w 0x14c414873700ca 0x52405b8a190406 0x8c45c5821d047a 0x24cc2188047040a) (w 0x17543da40538472 0x8e410e80530f06 0x9b45384053804a 0x1962f8826504c2)) (q (w 0x26c11a85e500c1 0x32411d816d013e 0x186134821b12fa 0x14dc037c2931579) (w 0x12cc0fe8ab5040a 0x51a03ac047004a 0x7342408049026a 0x128c07b8a7d124a))) (q (q (w 0x17c42f5859d0466 0x5b2024c23b0292 0x179411a813301da 0x12611d81490092) (w 0x128c21881cd00ad 0x1504024821d1266 0x19403081a300ea 0x14c0d0820503da)) (q (w 0x14940fe8ab50406 0x1e6a02bc0470966 0x1e4c0378049043a 0x7b4032806100ae) (w 0x80c02981a10346 0x7f42598ab5040a 0x11e0fc8025008e 0x12601287971722)))) (q (q (q (w 0x167410e8ae90bd5 0x20c0fc81fd157e 0x176c3f285cf100a 0x1f02029c0250f16) (w 0x269c05e87e508ee 0x874252814080af 0x68c543811b116a 0x27c40238ba480c3)) (q (w 0x8ec1028231043a 0x1b5a032c053004a 0x1be0e9882d1276 0x1e4c35e80b91275) (w 0x11d41a4806f0b9e 0x9402380490bfa 0x126101820500a6 0x11d41b880ef03f5))) (q (q (w 0x17f44f58a5316ce 0x542037c025174a 0xd3c2d183af01de 0x126032804900de) (w 0x2c52037c4750bf9 0x147c2a2827705ee 0x1f402784a50902 0x12c023814103de)) (q (w 0x3bc0c0811b00c2 0x14c0fc886f01a6 0x28640328149030a 0x68c2f88907040a) (w 0x13e0248a87043a 0x136428785e91749 0x7c013802d03ae 0x286401280e302ca)))))) (q (q (q (q (q (w 0x13c543821d0462 0x68c2f880650292 0x11409a401f8092 0x13ec030804b02aa) (w 0x240408d8181008e 0x11d41dc83af01c2 0x8bc027816d003e 0x2a1c50c82050406)) (q (w 0x52402481a3120e 0x61402985f100ca 0x7c0fc8ab2803f 0x11c0fe8ba0808b) (w 0x7c02981f9004a 0x7c0fe8044803f 0x74402d8a0a803f 0x8f42df81650af6))) (q (q (w 0x2a410781370472 0x942f881b1036e 0x1a6c55a801f002e 0x116012806f0b62) (w 0x11e0d885850941 0x6410f40498626 0x11455880488097 0x16c434d8025156a)) (q (w 0x2bfc44d8240808b 0x1b2450a80570c36 0x1cc3ff878b0be2 0x9400084770f82) (w 0x1cb423a87d5017e 0x7c00b86ef08f2 0x17643fe8ad1040e 0x82402280250f16)))) (q (q (q (w 0x7c0008019008a 0x12600c8808808b 0x7c00084790095 0x104c074404b804a) (w 0x20143fe85390bda 0x40404185cf0bb2 0x1f043c58481062e 0x13c23a8ad0809f)) (q (w 0x5c3e080730f16 0x14e3c58ad30002 0xe4029820d157d 0x402280190096) (w 0x5ca02bc025003e 0x40429484db033a 0x285418b87d50226 0x1f9423b84750f82))) (q (q (w 0x15c36480690bb6 0x1bbc3ff8053157e 0xe400b80190f16 0x7c00080450096) (w 0x127c0c94053804a 0x13c55f40578792 0x14c2ec87fd00ae 0x12c01c80730f16)) (q (w 0x5c0128001008a 0x11d423b87c1003e 0x11d400b83170202 0xe423b87c100e6) (w 0x7c00080450096 0x64012878b15a2 0x2432025c01f0002 0xaac01c804f90ba))))) (q (q (q (q (w 0x64426280b70292 0x169425182390476 0x275c109859d0462 0x6240008ab10c1a) (w 0x9400f80970096 0x400c8ad68073 0x2eaa029c04b003e 0x1e2c2ec87fd0072)) (q (w 0x7c01280010032 0x15e2cc8a128073 0x1564470801f0be5 0x7e40cc8a4280b7) (w 0x31a030c23d0476 0x213c15c85ed004e 0x60c47f82530642 0x16c25e8aa8804f))) (q (q (w 0xac2aa884e80cb 0x1a6486872c8057 0x19ca015c02b0be5 0x5ac037c78b0bb2) (w 0x165406e40758032 0x12840ae8a0b00f3 0xac03a801b05b2 0x2b0401f402b8002)) (q (w 0x1c1a01fc6bd0e42 0x1bfc35986d90666 0x2af447f84ce80eb 0x6c505802b047a) (w 0x400c806f1262 0x173c08287cc8057 0x1e742ec87c90baa 0x1f0400d89110f0a)))) (q (q (q (w 0x194000802b0032 0x56c02787268057 0x56c53a404f8f82 0x7e40df8aa280cb) (w 0x8e415b84de80df 0x1ee10e8a5316ce 0x18c43048b7300e9 0xa1c015407583d2)) (q (w 0xac558801a80fb 0xae03e87851762 0x196203ec5cd0fa1 0x1f403fc0390922) (w 0x43618ae30f92 0x1e143df82050426 0x11cc238846d0e4e 0xb6203ec02b0072))) (q (q (w 0x2b543c5408182c2 0x1400f80010032 0xeaa015c02b00fa 0x8640128757143e) (w 0x6c0fe806e80fb 0xac01284bd00b6 0x1544255811880b7 0x17cc00c87c111fe)) (q (w 0x16c000802b004a 0x12ac054808480b7 0x574056406f8756 0x400c8805004a) (w 0x16c00080190f82 0xd411c40838056 0x20c0fc8021010b 0x9402d801b1222))))))))) (q (q (q (q (q (q (q (w 0x1c042405b8056 0x18648881f900c2 0x16c002802b0036 0x16c002801a8107) (w 0x21e11f805a810b 0x139a007c00f0471 0x1ef2044c2e30992 0x1ba405f80a7129a)) (q (w 0x17b4013804f0e4e 0x240f081dd12ae 0x120c00380890bde 0x24440418001000a) (w 0x16c0ad816b02d2 0x21400780870322 0x57459440098056 0x233c11d80b7009e))) (q (q (w 0x400284830012 0x64402d816b0106 0x160158085001e 0x8ec30e8a2b00c9) (w 0x141118a5d119e 0xac02d8085001e 0x1f442e587c8800b 0x14558854b0a8e)) (q (w 0x17cc24980248013 0x824007861d0012 0x1d5a004c02b000a 0x29140218a29040a) (w 0x298411d8009051e 0x2ac400782090042 0x6c002802b1222 0x1f143ce81fe8013)))) (q (q (q (w 0x9e015802508e2 0x2401581150049 0x83c10480268013 0xa6c1d54027800a) (w 0x241118027122e 0x2642004c02b000a 0x9640ba817904c6 0x964436402790ee)) (q (w 0x10e2f886a88057 0x17c422785770855 0x10e0038042809f 0x2202dc5f10035) (w 0xc081806585fa 0x13c02d80430182 0x1b2c073893f089a 0x94c4e6825109d2))) (q (q (w 0x4242ad40438be2 0x47c003800905fa 0x17c4028804309d2 0x41c0ef40078d96) (w 0x9f4236844b12b2 0xa6c00385f2809f 0x200402c8abd0026 0x13a436580e7009e)) (q (w 0x13ac10b8058800f 0x13c400827d094a 0x14627486cb01ce 0x20f4108850312cd) (w 0x20a44e2866b11d6 0x44459382831046 0x60c50b40598f3e 0x17cc02c854d1652))))) (q (q (q (q (w 0x20041da8431157a 0x13a436580e7009e 0x285a003c051000e 0x194003405189ea) (w 0x39c0278abd004a 0x102003c4e90d96 0xa0c21c80670866 0x13a40ac8479002e)) (q (w 0x2ac436540418002 0x4e009801b009f 0x2b3a02cc46d0071 0x2fc08885291246) (w 0x10cc033804100e6 0x11b400b879f0872 0x12940ac847508f2 0x4c2f9800109d2))) (q (q (w 0x10608f863c8027 0x4e009804f00b5 0x9c43da80070035 0x35c00d400784e6) (w 0x1ed407380070376 0x3c00d400784e2 0x4aa027cabd0342 0xbf440080ff003a)) (q (w 0x4c00280190bda 0x13a40738007117e 0x13c00087b50d96 0x141a8801a800b) (w 0x1b2c2748007117e 0x482002c7b501ce 0x7631e8007823a 0x72020c11d0081)))) (q (q (q (w 0x762748abd000a 0x154215844b033d 0x1043658253003a 0x762748abd000a) (w 0x4129809904a1 0x13a40028041003a 0x4c55e80e70d96 0x11b40128abc800b)) (q (w 0x1627480050027 0x76141806b0c09 0x156c54c811f16b5 0x7cc0d88043000e) (w 0xbf455885f3037e 0x13a4004801b001e 0x17443d78abd0d96 0x162748013000a))) (q (q (w 0x297411d805f004d 0x99414f4007800a 0x1c744718911056e 0x23e45058005119a) (w 0xa4c0254013800e 0x4c002801b08da 0x4e00388f91416 0x1c47c80590035)) (q (w 0x2e5447140278026 0x1400980270e3a 0xfc2003c0071416 0xda407540138252) (w 0x1062758050804f 0x132021c0bf0139 0xe2402e404d822e 0x13623c804c809f)))))) (q (q (q (q (q (w 0x2c7a027c0a3009d 0x175c39540518896 0x645d640558e6a 0xe400d40598002) (w 0xb41dc80e280b7 0x64426b8a19047a 0x15840f484db1082 0x2dcc30d86070c5e)) (q (w 0x55c2928a0700e6 0x17c416c85e9011a 0x2043858009002e 0x1e2c0258ad70ffe) (w 0x9400f80010032 0x643c58bab0036 0x6c012801f0002 0x11b400d401780b6))) (q (q (w 0x1fc501402d802e 0x5c0ad802d0e56 0x5c0ad802d00aa 0x8c02a404b8036) (w 0xb40488733007a 0x1ca41e884910e6e 0x1cec025801b08de 0x5c0ad81690db6)) (q (w 0x56c016872b1406 0x7d43834023802e 0x72025c46f02c6 0x1bb436387eb017e) (w 0x12a00ec2fd0fa6 0x17ec000404b8bea 0x2dc0c8803501f6 0x1a0c11d823901c6)))) (q (q (q (w 0x26f4565822300d6 0xf458585fd1346 0x5a4016800905fa 0x17c4011816b02b6) (w 0xd600b801b08de 0x1f74298818f1451 0x13f459185ec80ab 0x16c196864880b7)) (q (w 0x1fcc2fa861b0c0e 0xb400487170daa 0x1244011816b02c6 0x16e00d8035002e) (w 0x6c01a818f002d 0xb9c057878680bb 0xc41d54065814a 0xb42ed80650446))) (q (q (w 0x1244455846f02d6 0x12c30d889b006a 0x2400b80230036 0x127c3b2823c8063) (w 0x1db4018819d1696 0x17c4016800905fa 0x5c24888ab08de 0xd402e85390036)) (q (w 0xa62018c02d007a 0xd7400e8997033a 0xf444b8832d007a 0x1f4c37686c7066a) (w 0x17429c80310f46 0x5ac0ad8169005a 0x6c23780350046 0x76004805b002e))))) (q (q (q (q (w 0x5940f684a30b6d 0x8ec11c8a870b3a 0x7416c89330bd6 0xb400482fd0aba) (w 0xd40b5815b02d2 0x5c00d849108de 0x1f740218828803b 0x1fc3f786f70e26)) (q (w 0x8c0b18169005a 0x5c00d846f006a 0x2132018c01d00b6 0x9fc40c8997133a) (w 0x14a4462835d108e 0xf4405f89710c32 0x279437b86d10096 0x5ac0b181690fde))) (q (q (w 0x74018805500fe 0x8c016800900b6 0x6c01a801708de 0x1c11188f88037) (w 0x6c002802d0036 0x1aec12380a4800f 0x24003806b00e6 0x5c0b5802d0046)) (q (w 0x5e0c28047000f 0x1a00dc313000d 0x6c00b401d9566 0x7e4085849c802f) (w 0x23340db84a1003a 0x11bc1f085c5069e 0x2242f9401b800e 0x279411d886d08da)))) (q (q (q (w 0x4fc09e800f016e 0x1b44035800700c6 0x56c39b800902d6 0x128422989a88047) (w 0x6240c181f9040e 0x50a016c007001e 0x250c10e83b10aae 0x2417e8185069e)) (q (w 0xc6003823d0472 0x173c47d87bb12b1 0x16fc19185fd1416 0x6c411c81b7006b) (w 0xf600385b10d36 0xf427b8035142d 0xfbc2d8869b03c6 0xd624981d5000e))) (q (q (w 0x1c2e282b502cd 0x1b5c1968112807b 0x240e385cf0002 0x136c0b5815b006e) (w 0xd601a80070b8a 0xd601a846d0bf9 0xc8c00681c70081 0x5c400985c1007a)) (q (w 0x16c434d846f07c2 0x3600482fd000e 0x2b043c3808b0179 0x1e3c390806b001a) (w 0x2401a87830d7a 0x23940b5815b02d2 0x17f40558a0a801b 0x2b6c145400d801a))))))) (q (q (q (q (q (q (w 0x1d5c00a84c9003a 0x1b1c236800b0be6 0x2417e86cf0bae 0x3c0d181a7033a) (w 0x11b44d1400b800e 0x340b5800b143e 0x29ec467801c8017 0x16fc2e2839705b2)) (q (w 0x1c00781a3033a 0x1a2c43180228027 0x7a4318862d0c12 0x136c005819102c6) (w 0x68c000885d0026 0x5ac003800d001e 0x2e00482fd02b6 0x34003806100dd))) (q (q (w 0x7e424e400b8016 0x161400b8943003a 0x1442f6400d800e 0x7e40f08253109e) (w 0x56c2d1801d16da 0x3400788e70362 0x2c0b185b10d36 0xc342f94013800e)) (q (w 0x114c2f68491092a 0x3c0d881a302d6 0x56009800b000e 0x1d422989a90889) (w 0x56c0b5803f10ba 0x1c0b1816905fa 0x4005801b002e 0x6e0c88009002a)))) (q (q (q (w 0x6c016816b0429 0x6e0058015002e 0x168c0188983143d 0x6c0fc81a3003a) (w 0x2c0038015002e 0xc400e400b8026 0x7e40d1801f097a 0x4e00680170016)) (q (w 0x186c30385430935 0x13ac0ab8afb032a 0x1a6c2d1830105b2 0x2400680070b62) (w 0x643c587a70ffe 0x4e00580130002 0x11450f80790009 0x2c003800d0026))) (q (q (w 0x47c43b803a800b 0x7cc03e8b6d04a6 0x1a6c00580250be6 0x1c00781b10b62) (w 0x8043b7400d800a 0x1dc435d87790e3e 0x240f3811f001a 0x17b450f8431040e)) (q (w 0x2db4129801d03c2 0x942f981f300fa 0x6c42d8869b0016 0x4bc0028007001e) (w 0x1f45b683fd034e 0x2c01285f303e6 0x3c0d885b10d36 0x5fa006c005000e))))) (q (q (q (q (w 0x156c207804f0836 0x21dc0f085ed001a 0x1f45b6801d04a6 0x940d885f303e6) (w 0x2417e8005001e 0x2c00385b10d36 0xb8406880ba800b 0x6440281890306)) (q (w 0x1c00580050002 0x285c01782e2801b 0x4e00280070b62 0xb843a7802b0189) (w 0x3400981850336 0x140008019000e 0x144c1ba400d8016 0x10f42f9823b094e))) (q (q (w 0xb843a782250c52 0x1402981850336 0x4e005800711ce 0x1f940098603142d) (w 0x400c8805001a 0x8e2006c00b000a 0x64402800d0c06 0x36002800b0002)) (q (w 0x2c00080191519 0x2c07a4013800a 0x2b3c3964015800a 0x8ec05b80d5002f) (w 0x6440d3874f002a 0x400c800d0026 0x16fa006c00b0012 0x2d4118811b0492)))) (q (q (q (w 0x7c4ad800501e6 0x3c11c800d0016 0x1a6c4634015800e 0x256c00a807b0b62) (w 0x1c006800b003e 0x3c11e80a10052 0x5600280070472 0x34005801f076d)) (q (w 0x142fe400d802a 0x1400c81d4802b 0x2c5d6801508f2 0x445d64015800a) (w 0x2e94505807b008a 0x54002800b000e 0xb8425d80688023 0x416c801910ba))) (q (q (w 0x14005800905fa 0x1c008800f0322 0x664524801c802b 0x44007801503f2) (w 0x1c41264015800e 0x1c00288db0392 0x3408b800b004a 0x17cc4bc855a8037)) (q (w 0x45c00d82d905c2 0x440078025002a 0x2c003800905fa 0x25e2008c00d000a) (w 0xb842f9855b10f6 0x6a400c8185100a 0x1400482fd0002 0x94007800d0006)))))) (q (q (q (q (w 0x4410180070016 0x1641018010802b 0x46002800b002a 0x2c009801f12b5) (w 0x68c02c40138022 0x2c00280110026 0x17cc044823a802b 0x6440048acf016e)) (q (w 0x140d18001004a 0x44009805f0016 0x6e00a800d000e 0x285455c806d029d) (w 0xbf40ab804d0d92 0xcc3ff80030012 0x9450f87fd100a 0x140d180010032))) (q (q (w 0x44009805f0016 0x1cb2001c015001a 0x400c80030036 0x2c00880130346) (w 0x2ac417683aa8007 0x5a002c0070006 0xe5c00283f701be 0x9c03b80ef0b7e)) (q (w 0x28a4530800903c6 0x2dc00781910072 0x2ac410480210476 0x1c2d8869b0006) (w 0x2e0308006800b 0x2c00080190009 0x1651480028003 0xe400280010091)))) (q (q (w 0xec450840018006 0x9bc2a4836900ae 0x2417e823b0756 0x824107801d000e) (w 0x83c01740058006 0xc00385b10412 0xe400081ac8013 0x76c04a40018006)) (q (w 0x1a6c1d5826f000a 0x81400080070b62 0x289c5d240018006 0x2400180071562) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h61 h91 h92 h94 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s1314556 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4138,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 Z1215 88),Z2276,Z3327⟩,⟨Z344,Z1751,Z2430,Z3789⟩,⟨Z632,(R (R Z1979 u47 47) u55 55),Z2710,Z3943⟩,⟨(R u82 Z903 82),Z2114,(R (R Z2959 u123 123) u125 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4158,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1273 91),Z2317,Z3488⟩,⟨(R u65 Z446 65),Z1796,Z2537,Z3860⟩,⟨Z665,Z2013,(R Z2751 u125 125),Z3965⟩,⟨(R u91 Z960 91),Z2179,Z3003,Z4083⟩⟩,⟨⟨(R u1 Z211 1),Z1410,Z2344,Z3641⟩,⟨Z521,Z1866,Z2621,Z3905⟩,⟨(R u80 Z751 80),Z2043,Z2802,Z3982⟩,⟨Z1053,(R Z2220 u123 123),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4105⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R u65 Z1692 65) 98),Z2376,Z3722⟩,⟨(R u91 Z558 91),Z1905,Z2655,Z3922⟩,⟨(R u96 (R u80 Z817 80) 96),Z2067,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4014⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2255,(R u61 Z3185 61),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 (R u88 Z1223 88) 96),(R u61 Z2293 61),Z3337⟩,⟨Z350,Z1770,(R (R Z2457 u16 16) u47 47),Z3823⟩,⟨Z650,Z1987,Z2729,Z3951⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z2965,Z4055⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1286,(R Z2325 u125 125),Z3505⟩,⟨(R u65 Z452 65),(R u34 Z1815 34),(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z669,Z2019,Z2767,Z3970⟩,⟨Z966,(R (R Z2196 u47 47) u59 59),Z3013,Z4090⟩⟩,⟨⟨(R u65 Z227 65),(R u61 Z1467 61),Z2357,Z3670⟩,⟨(R u91 Z541 91),Z1881,Z2627,Z3909⟩,⟨(R u80 Z757 80),Z2052,(R u127 Z2837 127),Z3996⟩,⟨Z1063,Z2224,(R u63 (R u61 Z3125 61) 63),Z4109⟩⟩,⟨⟨Z308,(R u34 (R Z1729 u2 2) 34),Z2380,Z3756⟩,⟨Z574,(R u34 Z1924 34),Z2680,Z3928⟩,⟨(R u96 (R u80 Z822 80) 96),Z2080,(R u88 Z2889 88),Z4021⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2259,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1227 88),Z2303,Z3445⟩,⟨(R (R Z378 u16 16) u24 24),Z1781,(R u80 Z2465 80),Z3830⟩,⟨Z654,Z2003,Z2736,Z3956⟩,⟨Z917,(R u98 Z2151 98),Z2978,Z4060⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,(R u82 Z1323 82),Z2329,Z3542⟩,⟨Z486,(R u98 Z1829 98),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨(R u80 Z701 80),Z2027,Z2781,Z3974⟩,⟨(R u88 (R u82 Z997 82) 88),Z2205,Z3071,Z4096⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2365,Z3684⟩,⟨Z547,Z1892,(R Z2641 u123 123),Z3914⟩,⟨(R u80 Z804 80),Z2057,(R u127 Z2846 127),Z4004⟩,⟨Z1070,Z2233,(R u63 (R u61 Z3135 61) 63),Z4113⟩⟩,⟨⟨Z318,(R u98 Z1735 98),(R u127 Z2416 127),Z3761⟩,⟨(R u80 Z604 80),(R u98 Z1937 98),Z2690,Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),Z2096,Z2912,Z4025⟩,⟨(R u88 Z1159 88),Z2267,(R u127 Z3260 127),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1262 91),Z2309,Z3463⟩,⟨(R u1 Z424 1),Z1791,(R Z2482 u128 128),Z3842⟩,⟨Z659,Z2008,Z2745,Z3960⟩,⟨(R u91 Z948 91),(R u98 Z2158 98),Z2995,Z4064⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2333,Z3632⟩,⟨Z513,(R u98 Z1841 98),Z2604,Z3899⟩,⟨(R (R Z746 u16 16) u47 47),Z2031,Z2788,Z3978⟩,⟨Z1023,Z2214,(R (R Z3096 u59 59) u64 64),Z4100⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1666 1) 34),Z2370,Z3706⟩,⟨(R u91 Z554 91),Z1899,(R Z2646 u123 123),Z3918⟩,⟨(R u80 Z812 80),Z2062,(R u127 Z2852 127),Z4010⟩,⟨(R u18 Z1082 18),Z2250,(R u63 (R u61 Z3139 61) 63),Z4118⟩⟩,⟨⟨Z340,(R u98 Z1740 98),(R u127 Z2424 127),Z3765⟩,⟨Z620,(R u98 Z1949 98),Z2697,Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),Z2103,Z2946,Z4029⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2272,Z3319,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u88 Z1216 88) 96),(R u61 Z2282 61),Z3328⟩,⟨Z346,Z1763,Z2435,Z3791⟩,⟨Z634,(R (R Z1982 u47 47) u55 55),(R u61 Z2717 61),Z3945⟩,⟨(R u82 Z906 82),Z2115,(R (R Z2960 u123 123) u125 125),Z4052⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1274 91),Z2320,Z3495⟩,⟨(R u65 Z447 65),Z1799,Z2538,Z3861⟩,⟨Z666,Z2014,(R Z2752 u125 125),Z3967⟩,⟨(R u91 Z961 91),(R (R Z2191 u47 47) u59 59),Z3004,Z4084⟩⟩,⟨⟨(R u1 Z213 1),Z1414,Z2345,Z3644⟩,⟨Z525,Z1867,Z2623,Z3906⟩,⟨(R u80 Z752 80),Z2045,Z2804,Z3986⟩,⟨Z1057,(R Z2221 u123 123),(R (R Z3121 u92 92) u123 123),Z4106⟩⟩,⟨⟨(R Z299 u66 66),(R u98 (R u65 Z1694 65) 98),Z2377,Z3724⟩,⟨Z560,(R u34 Z1910 34),Z2665,Z3924⟩,⟨(R u96 (R u80 Z819 80) 96),Z2068,(R (R Z2882 u24 24) u55 55),Z4016⟩,⟨Z1129,Z2256,Z3194,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4144,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1224 88),(R u61 Z2295 61),Z3339⟩,⟨Z351,Z1777,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3826⟩,⟨Z651,Z1995,Z2730,Z3952⟩,⟨(R u82 Z912 82),(R u34 Z2128 34),Z2966,Z4056⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R Z2326 u125 125),Z3506⟩,⟨Z455,(R u98 Z1826 98),(R u34 (R u18 Z2560 18) 34),Z3871⟩,⟨Z671,Z2020,Z2768,Z3971⟩,⟨Z970,Z2198,Z3015,Z4091⟩⟩,⟨⟨(R u65 Z231 65),Z1490,Z2358,Z3672⟩,⟨Z542,Z1886,Z2632,Z3911⟩,⟨Z761,Z2053,(R u127 Z2840 127),Z3997⟩,⟨Z1064,Z2228,(R u63 (R u61 Z3126 61) 63),Z4110⟩⟩,⟨⟨Z309,(R u98 Z1730 98),Z2381,Z3758⟩,⟨Z585,Z1929,Z2681,Z3929⟩,⟨(R u96 (R u80 Z823 80) 96),Z2089,Z2891,Z4022⟩,⟨(R (R Z1155 u31 31) u55 55),Z2261,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 (R u88 Z1228 88) 96),Z2304,Z3446⟩,⟨(R u80 Z388 80),Z1782,(R u80 Z2468 80),Z3831⟩,⟨Z656,Z2005,Z2738,Z3957⟩,⟨Z936,(R u98 Z2152 98),Z2990,Z4061⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R u82 Z1334 82),Z2330,Z3543⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨(R u80 Z710 80),Z2028,Z2782,Z3975⟩,⟨(R u82 Z999 82),Z2207,(R (R Z3092 u59 59) u64 64),Z4097⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2367,Z3686⟩,⟨(R u91 Z548 91),Z1893,(R Z2642 u123 123),Z3915⟩,⟨(R u96 (R u80 Z806 80) 96),Z2059,(R u127 Z2847 127),Z4005⟩,⟨Z1071,Z2235,(R u63 (R u61 Z3136 61) 63),Z4114⟩⟩,⟨⟨Z320,(R u98 Z1736 98),(R u127 Z2418 127),Z3762⟩,⟨(R Z615 u92 92),(R u98 Z1942 98),Z2691,Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),Z2097,(R u61 Z2917 61),Z4026⟩,⟨(R u88 Z1162 88),Z2268,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1264 91),Z2311,Z3464⟩,⟨(R u65 Z434 65),Z1792,Z2488,Z3848⟩,⟨Z660,Z2009,(R Z2747 u125 125),Z3961⟩,⟨(R u91 Z951 91),(R u98 Z2160 98),Z2997,Z4079⟩⟩,⟨⟨Z194,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2339,Z3635⟩,⟨Z516,Z1850,(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2039,Z2789,Z3979⟩,⟨Z1025,(R Z2217 u123 123),Z3111,Z4102⟩⟩,⟨⟨Z261,(R u34 (R u1 Z1668 1) 34),Z2371,Z3716⟩,⟨(R u91 Z555 91),Z1900,Z2647,Z3919⟩,⟨(R u96 (R u80 Z813 80) 96),Z2063,Z2855,Z4011⟩,⟨(R u18 Z1095 18),Z2252,(R u63 (R u61 Z3140 61) 63),Z4119⟩⟩,⟨⟨Z341,(R u98 Z1742 98),(R u127 Z2425 127),Z3773⟩,⟨Z621,(R u98 Z1950 98),Z2699,Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),Z2106,Z2947,Z4030⟩,⟨(R u88 Z1212 88),Z2273,Z3321,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u88 Z1217 88) 96),(R u61 Z2284 61),Z3333⟩,⟨Z347,Z1764,Z2446,Z3810⟩,⟨Z643,(R (R Z1983 u47 47) u55 55),(R u61 Z2720 61),Z3949⟩,⟨(R u82 Z907 82),Z2117,(R (R Z2961 u123 123) u125 125),Z4053⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1277 91),(R Z2323 u125 125),Z3496⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),Z2539,Z3862⟩,⟨Z667,Z2016,Z2753,Z3968⟩,⟨Z962,(R (R Z2193 u47 47) u59 59),Z3010,Z4085⟩⟩,⟨⟨(R u65 Z221 65),Z1447,Z2354,Z3661⟩,⟨Z530,Z1877,Z2624,Z3907⟩,⟨(R u80 Z754 80),Z2047,Z2805,Z3992⟩,⟨Z1058,(R Z2222 u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4107⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1695 65) 98),Z2378,Z3733⟩,⟨Z565,(R u34 Z1912 34),Z2678,Z3926⟩,⟨(R u96 (R u80 Z820 80) 96),Z2076,(R (R (R Z2883 u24 24) u55 55) u64 64),Z4018⟩,⟨(R (R Z1150 u24 24) u31 31),Z2257,Z3220,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 (R u88 Z1225 88) 96),(R u61 Z2296 61),Z3378⟩,⟨Z353,Z1778,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3828⟩,⟨Z652,Z1996,Z2732,Z3954⟩,⟨(R u82 Z914 82),(R u98 Z2145 98),Z2969,Z4058⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1303 18),(R Z2327 u125 125),Z3536⟩,⟨Z460,(R u98 Z1827 98),(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨(R Z694 u16 16),Z2021,Z2769,Z3972⟩,⟨(R u18 Z973 18),Z2200,Z3016,Z4093⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1494 u94 94) u95 95),Z2361,Z3680⟩,⟨Z545,Z1887,Z2633,Z3912⟩,⟨Z768,Z2054,(R u127 Z2841 127),Z3998⟩,⟨Z1065,Z2229,(R u63 (R u61 Z3127 61) 63),Z4111⟩⟩,⟨⟨Z310,(R u98 Z1731 98),(R u127 Z2411 127),Z3759⟩,⟨(R u80 Z592 80),(R u98 Z1932 98),Z2682,Z3930⟩,⟨(R u80 Z825 80),Z2091,(R u88 Z2898 88),Z4023⟩,⟨(R u88 Z1156 88),Z2265,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4152,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u88 Z1231 88),Z2306,Z3458⟩,⟨(R u1 Z417 1),Z1789,(R u80 Z2474 80),Z3832⟩,⟨Z657,Z2006,Z2739,Z3958⟩,⟨(R Z938 u27 27),(R u98 Z2154 98),Z2992,Z4062⟩⟩,⟨⟨Z175,(R (R Z1337 u92 92) u94 94),Z2331,Z3613⟩,⟨(R Z510 u66 66),(R u98 Z1837 98),(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨(R Z722 u94 94),Z2029,Z2783,Z3976⟩,⟨(R u82 Z1000 82),Z2209,(R (R Z3093 u59 59) u64 64),Z4098⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),Z2368,Z3688⟩,⟨(R u91 Z550 91),Z1894,(R Z2644 u123 123),Z3916⟩,⟨(R u96 (R u80 Z809 80) 96),Z2060,(R u127 Z2849 127),Z4007⟩,⟨Z1072,Z2240,(R u63 (R u61 Z3137 61) 63),Z4115⟩⟩,⟨⟨Z330,(R u98 Z1737 98),(R u127 Z2420 127),Z3763⟩,⟨Z618,(R u98 Z1943 98),Z2693,Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),Z2100,(R u61 Z2918 61),Z4027⟩,⟨Z1168,Z2269,Z3317,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4156,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z1265 91),Z2313,Z3465⟩,⟨(R u65 Z440 65),Z1794,Z2513,Z3854⟩,⟨Z663,Z2010,(R Z2748 u125 125),Z3962⟩,⟨(R u91 Z952 91),(R u98 Z2163 98),Z2998,Z4080⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2341,Z3637⟩,⟨Z517,Z1852,(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2040,Z2794,Z3980⟩,⟨Z1038,Z2218,(R (R Z3118 u123 123) u128 128),Z4103⟩⟩,⟨⟨Z267,(R u34 (R u1 Z1669 1) 34),Z2374,Z3719⟩,⟨Z556,Z1901,Z2652,Z3920⟩,⟨(R u80 Z814 80),Z2064,Z2859,Z4012⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2253,(R u61 Z3149 61),Z4120⟩⟩,⟨⟨Z342,(R u98 (R Z1745 u66 66) 98),(R u127 Z2427 127),Z3784⟩,⟨Z622,Z1958,Z2700,Z3939⟩,⟨(R u82 Z901 82),Z2109,Z2948,Z4031⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2274,Z3323,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 (R u88 Z1222 88) 96),(R u61 Z2286 61),Z3335⟩,⟨Z349,Z1765,(R (R Z2456 u47 47) u64 64),Z3813⟩,⟨Z647,(R (R Z1984 u47 47) u55 55),Z2727,Z3950⟩,⟨(R u82 Z909 82),(R u34 Z2122 34),(R (R Z2964 u123 123) u125 125),Z4054⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1280,Z2324,Z3498⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨Z668,Z2017,Z2755,Z3969⟩,⟨(R u91 Z963 91),(R (R Z2195 u47 47) u59 59),Z3012,Z4086⟩⟩,⟨⟨(R u65 Z226 65),(R u61 Z1456 61),Z2356,Z3668⟩,⟨Z539,Z1880,Z2626,Z3908⟩,⟨(R u80 Z755 80),Z2051,(R u127 Z2834 127),Z3994⟩,⟨Z1059,Z2223,(R (R Z3123 u92 92) u128 128),Z4108⟩⟩,⟨⟨Z307,(R u34 Z1723 34),Z2379,Z3745⟩,⟨Z573,(R u34 Z1916 34),Z2679,Z3927⟩,⟨(R u80 Z821 80),Z2077,(R (R (R Z2884 u24 24) u55 55) u64 64),Z4020⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2258,(R (R Z3224 u125 125) u128 128),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4147,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 (R u88 Z1226 88) 96),(R Z2298 u47 47),Z3399⟩,⟨(R (R Z377 u16 16) u24 24),Z1780,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3829⟩,⟨Z653,Z1999,Z2733,Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2148 98),Z2977,Z4059⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1322 82),(R Z2328 u125 125),Z3540⟩,⟨Z471,(R u98 Z1828 98),(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨(R Z695 u16 16),Z2025,Z2778,Z3973⟩,⟨(R u18 Z974 18),Z2203,Z3017,Z4094⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2363,Z3683⟩,⟨(R u91 Z546 91),Z1888,Z2639,Z3913⟩,⟨(R Z776 u95 95),Z2055,(R u127 Z2843 127),Z4000⟩,⟨Z1069,Z2230,(R u63 (R u61 Z3128 61) 63),Z4112⟩⟩,⟨⟨Z315,(R u98 Z1732 98),(R u127 Z2414 127),Z3760⟩,⟨(R u80 Z598 80),(R u98 Z1936 98),Z2683,Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,(R Z2906 u128 128),Z4024⟩,⟨(R u88 Z1158 88),Z2266,(R (R Z3228 u94 94) u125 125),Z4129⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,Z1235,Z2307,Z3460⟩,⟨(R u1 Z421 1),Z1790,(R u80 Z2476 80),Z3833⟩,⟨Z658,Z2007,Z2742,Z3959⟩,⟨(R Z941 u27 27),(R u98 Z2157 98),Z2994,Z4063⟩⟩,⟨⟨Z176,(R u91 Z1381 91),Z2332,Z3620⟩,⟨Z512,(R u98 Z1839 98),Z2594,Z3898⟩,⟨Z724,Z2030,Z2787,Z3977⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2211,(R (R Z3094 u59 59) u64 64),Z4099⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1663 1) 34),Z2369,Z3703⟩,⟨Z551,Z1898,(R Z2645 u123 123),Z3917⟩,⟨(R u96 (R u80 Z811 80) 96),Z2061,(R u127 Z2850 127),Z4008⟩,⟨Z1074,Z2242,(R u63 (R u61 Z3138 61) 63),Z4117⟩⟩,⟨⟨Z333,(R u98 Z1739 98),(R u127 Z2422 127),Z3764⟩,⟨Z619,(R u98 Z1948 98),Z2696,Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),Z2102,(R Z2936 u59 59),Z4028⟩,⟨(R Z1181 u95 95),Z2271,Z3318,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1268,Z2315,Z3467⟩,⟨(R u65 Z443 65),Z1795,Z2525,Z3858⟩,⟨Z664,Z2011,(R Z2750 u125 125),Z3963⟩,⟨Z953,Z2170,Z3001,Z4082⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2342,Z3639⟩,⟨Z519,Z1854,(R (R Z2620 u55 55) u59 59),Z3904⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2042,Z2799,Z3981⟩,⟨Z1051,(R Z2219 u123 123),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4104⟩⟩,⟨⟨(R Z272 u2 2),(R u98 (R u65 Z1689 65) 98),Z2375,Z3721⟩,⟨(R u91 Z557 91),Z1903,Z2653,Z3921⟩,⟨(R u96 (R u80 Z815 80) 96),Z2065,(R (R Z2880 u55 55) u64 64),Z4013⟩,⟨(R u82 Z1109 82),Z2254,Z3177,Z4121⟩⟩,⟨⟨Z343,Z1746,(R u127 Z2428 127),Z3787⟩,⟨Z630,Z1971,(R u61 Z2705 61),Z3940⟩,⟨(R u82 Z902 82),Z2112,Z2958,Z4032⟩,⟨(R u88 Z1214 88),Z2275,Z3325,Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
