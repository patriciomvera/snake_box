import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 827491) (lf 102264782405656)) (node (lf 114909770817679) (lf 1414163272303001626) (lf 134706483716307) (lf 16644333688)) (node (lf 7969822186296669536392) (lf 5973352521) (lf 3260675) (lf 15704342606)) (node (lf 434211) (lf 14832804051) (lf 3342675) (lf 434211))) (node (node (lf 11208351879) (lf 8929061900174174208146) (lf 127558852821190) (lf 10469531676)) (node (lf 12013707411) (lf 8389107765) (lf 139104664576181) (lf 16912859260)) (node (lf 50031738707987) (lf 58829979607051) (lf 3522845) (lf 16241279072)) (node (lf 100616656707719) (lf 1777753) (lf 3195235) (lf 100616656707719))) (node (node (lf 2885902347) (lf 1499191) (lf 1925227) (lf 1597470)) (node (lf 954862087519248530) (lf 499745) (lf 2039929) (lf 12482887738)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 3359035) (lf 138553901154406)) (node (lf 1044936279962468488) (lf 1558296054712647706) (lf 3506545) (lf 1044936279962468488))) (node (node (lf 112710479093899) (lf 3825639449) (lf 8389501005) (lf 12483584058)) (node (lf 31337759301653) (lf 1745097) (lf 68726792364093) (lf 1597541)) (node (lf 6509830175) (lf 14027423944) (lf 3227973) (lf 6509830175)) (node (lf 8633859947400709554314) (lf 138553297895628) (lf 1179678) (lf 8633859947400709554314)))) (node (node (node (lf 1597575) (lf 102816619602099) (lf 1876195) (lf 10201333784)) (node (lf 936836693155233928) (lf 846779546229620890) (lf 134156727894226) (lf 12483674170)) (node (lf 17044376608787) (lf 15638012103) (lf 3482023) (lf 786522)) (node (lf 1482915) (lf 14564368533) (lf 3473755) (lf 1482915))) (node (node (lf 13356032135) (lf 4094074901) (lf 1908841) (lf 10469769244)) (node (lf 12013756563) (lf 139100906021045) (lf 136905641074869) (lf 12214452278)) (node (lf 85772310036618) (lf 128656485138570) (lf 3473695) (lf 15436914790)) (node (lf 127005338427527) (lf 53332287234073) (lf 3342697) (lf 127005338427527))) (node (node (lf 11476770955) (lf 11437233557518980268054) (lf 1630362445917274154) (lf 827422)) (node (lf 30238650343447) (lf 680003) (lf 8120901689) (lf 15369453626)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3522875) (lf 136355683172466)) (node (lf 1342130965958639626) (lf 53332555817045) (lf 3309943) (lf 1342130965958639626))) (node (node (lf 112711552868493) (lf 101717107875993) (lf 130307900154029) (lf 737315)) (node (lf 84628054252200188107210772) (lf 1026937276964864194) (lf 1711436585126035516) (lf 15704342595)) (node (lf 6509830169) (lf 63228026200147) (lf 3211591) (lf 6509830169)) (node (lf 11611234445) (lf 53332555800657) (lf 1179726) (lf 11611234445)))) (node (node (node (lf 1335443) (lf 133603213615283) (lf 1892455) (lf 133051108442136)) (node (lf 1812111379) (lf 102816283967642) (lf 2007157) (lf 1425498)) (node (lf 50029725442067) (lf 15638143177) (lf 3326217) (lf 15704342618)) (node (lf 1482925) (lf 14564352199) (lf 3318163) (lf 1482925))) (node (node (lf 110511187370119) (lf 16443154611) (lf 13282196222757368004680) (lf 136349911810076)) (node (lf 1220629) (lf 139100905971869) (lf 9298276040562678857908) (lf 15369420854)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3227941) (lf 16242221170)) (node (lf 8486285992611741450374) (lf 14564368537) (lf 3506539) (lf 8486285992611741450374))) (node (node (lf 13624270987) (lf 101167352135846) (lf 129758144512202) (lf 16241279006)) (node (lf 10268893331) (lf 1728707) (lf 136905641107641) (lf 136351925076026)) (node (lf 1288047087694594062) (lf 1504246261309030414) (lf 3408193) (lf 1288047087694594062)) (node (lf 102815948431499) (lf 68725718605909) (lf 3375485) (lf 102815948431499))) (node (node (lf 1171471) (lf 136901614182553) (lf 1135037413527748780) (lf 1335397)) (node (lf 101715631349911) (lf 15503794375) (lf 139104127525053) (lf 16643981379)) (node (lf 10805772432) (lf 16309182611) (lf 3359055) (lf 10805772432)) (node (lf 15906218125) (lf 1585320401323032608) (lf 16241524850) (lf 15906218125)))) (node (node (node (lf 4764852231) (lf 133602945163411) (lf 128108608643271) (lf 10940022812)) (node (lf 5570256915) (lf 8389107771) (lf 139104933028083) (lf 15436464230)) (node (lf 50029859659795) (lf 50033081294923) (lf 3522841) (lf 827488)) (node (lf 1368103) (lf 1728711) (lf 3490145) (lf 1368103))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 136904835670185) (lf 1425438)) (node (lf 86321931657363) (lf 1135011022429913244) (lf 942183) (lf 136351656640566)) (node (lf 103914654638229) (lf 14832738507) (lf 3309867) (lf 16913309820)) (node (lf 15637749927) (lf 1117012018828214424) (lf 3375473) (lf 15637749927))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 129207784521898) (lf 1425571)) (node (lf 12282159251) (lf 1646787) (lf 136905573990584) (lf 737347)) (node (lf 2214846493) (lf 5436465229) (lf 3522881) (lf 2214846493)) (node (lf 129205167055019) (lf 68725987057693) (lf 3506557) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 1116994424628641944) (lf 7852679251) (lf 15704809578)) (node (lf 119309428007061) (lf 5436416071) (lf 139104060407996) (lf 786510)) (node (lf 1368227) (lf 7852433491) (lf 3539279) (lf 1368227)) (node (lf 11745444006) (lf 133606435250403) (lf 10200793112) (lf 11745444006))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 860261) (lf 13087473688)) (node (lf 720655664502898824) (lf 1414163272302936090) (lf 134706483716275) (lf 16912449571)) (node (lf 7969822190145161576584) (lf 99135754527527676485877768) (lf 3293443) (lf 16241279054)) (node (lf 160535408967714) (lf 16443416787) (lf 3211609) (lf 160535408967714))) (node (node (lf 13355835527) (lf 1482805) (lf 127558852821158) (lf 13087506460)) (node (lf 10403111059) (lf 8389107741) (lf 134706483601589) (lf 102266795671606)) (node (lf 50031738707979) (lf 99740291233316286277107722) (lf 3359007) (lf 16643981408)) (node (lf 127005875314855) (lf 66526963769429) (lf 3309923) (lf 127005875314855))) (node (node (lf 5033385995) (lf 3825655859) (lf 59930564976683) (lf 639006)) (node (lf 1237015) (lf 175925887434784) (lf 8121131097) (lf 12482986042)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 3391803) (lf 133056611369066)) (node (lf 1400875) (lf 1558296054712582170) (lf 3539313) (lf 1400875))) (node (node (lf 112711552835723) (lf 8120639513) (lf 13429788191944845590604) (lf 1597603)) (node (lf 48932092846103) (lf 1745101) (lf 1711436585663037532) (lf 1876163)) (node (lf 2214830105) (lf 14027423888) (lf 3293509) (lf 2214830105)) (node (lf 8633913990596238000266) (lf 121510263619740) (lf 1425552) (lf 8633913990596238000266)))) (node (node (node (lf 1204363) (lf 100617462112403) (lf 1908965) (lf 15369175064)) (node (lf 936836693155217544) (lf 103366643826858) (lf 134156727894194) (lf 1425475)) (node (lf 17044376608779) (lf 14564335817) (lf 3514795) (lf 827482)) (node (lf 1417385) (lf 16443482325) (lf 3490139) (lf 1417385))) (node (node (lf 145140366778374) (lf 12416622771) (lf 8121032807) (lf 126454307012636)) (node (lf 14161240211) (lf 103916399599773) (lf 9298276040563618513076) (lf 12214550582)) (node (lf 102265051635858) (lf 1679437) (lf 3490079) (lf 15704342629)) (node (lf 127005875298439) (lf 66526963769369) (lf 3359083) (lf 127005875298439))) (node (node (lf 13624254603) (lf 101717107957927) (lf 1630361895557480490) (lf 1875998)) (node (lf 30238247673863) (lf 811075) (lf 66528306077785) (lf 126456320278586)) (node (lf 18144022454287) (lf 8707854109071898132620) (lf 3326269) (lf 138554706460786)) (node (lf 102816082665643) (lf 53332555817037) (lf 3449251) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 136901614297257) (lf 139104127393965) (lf 1335386)) (node (lf 84628054252200188107210760) (lf 1630279) (lf 14020088509751603462204) (lf 15705071722)) (node (lf 88521223381137) (lf 63228026183699) (lf 3342663) (lf 88521223381137)) (node (lf 15906218155) (lf 53332555800609) (lf 1179738) (lf 15906218155)))) (node (node (node (lf 1597587) (lf 133602810945683) (lf 7047274595) (lf 136349643374616)) (node (lf 3422740499) (lf 1548349) (lf 68727597867123) (lf 1425504)) (node (lf 50029725442059) (lf 15638012041) (lf 3424531) (lf 16241279066)) (node (lf 1876141) (lf 14564352151) (lf 3375457) (lf 1876141))) (node (node (lf 92919001391241) (lf 12685090997) (lf 136904835915977) (lf 138548935098396)) (node (lf 29138736029715) (lf 139100905906333) (lf 991347) (lf 126456051843126)) (node (lf 85837127663781805736280076) (lf 5436448781) (lf 3309861) (lf 16643981413)) (node (lf 8486322021408760414342) (lf 16711885001) (lf 3539307) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 101167352135830) (lf 129758144512170) (lf 16643981342)) (node (lf 100615582834823) (lf 1859779) (lf 136904835801273) (lf 138550948364346)) (node (lf 1288047087694561294) (lf 1504245711217672206) (lf 3440961) (lf 1288047087694561294)) (node (lf 129205167038635) (lf 68725718605853) (lf 3391869) (lf 129205167038635))) (node (node (lf 43432789794827) (lf 833265998702641304) (lf 202317388120144) (lf 15435874339)) (node (lf 101715631349909) (lf 15503777927) (lf 139104597410012) (lf 16644595832)) (node (lf 352291) (lf 1089987672217763986) (lf 3408207) (lf 352291)) (node (lf 1062952877763674252) (lf 1585320401054597152) (lf 16644178040) (lf 1062952877763674252)))) (node (node (node (lf 9597689991) (lf 133603213598867) (lf 128108608643239) (lf 11678220316)) (node (lf 5570453523) (lf 68723570860085) (lf 136905641320661) (lf 15704899690)) (node (lf 32437673615371) (lf 58829174317131) (lf 3375389) (lf 1876064)) (node (lf 100617059377319) (lf 1728663) (lf 3514795) (lf 100617059377319))) (node (node (lf 1138699) (lf 16443220149) (lf 1117020816129425576) (lf 12214255646)) (node (lf 99516339658901) (lf 1135011022429847708) (lf 942135) (lf 138550679928886)) (node (lf 121506572181645) (lf 15906480331) (lf 3162419) (lf 128658296356966)) (node (lf 12416524425) (lf 51133398212635) (lf 3408241) (lf 12416524425))) (node (node (lf 86321394720907) (lf 3825655861) (lf 1941613) (lf 12214255651)) (node (lf 12282159239) (lf 1679555) (lf 1121530463204868280) (lf 1597530)) (node (lf 53328528793629) (lf 53331750412361) (lf 3547567) (lf 53328528793629)) (node (lf 129204361715851) (lf 105181121517887267174711324) (lf 3539325) (lf 129204361715851))) (node (node (lf 79174434898054) (lf 1116994424494424216) (lf 7718330451) (lf 16241279011)) (node (lf 6789122479188201341064) (lf 5973286983) (lf 3162371) (lf 827470)) (node (lf 1400995) (lf 6241853525) (lf 3162451) (lf 1400995)) (node (lf 96218677297294) (lf 8634112179769926238370) (lf 10939990040) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 63225475784723) (lf 893029) (lf 10201186328)) (node (lf 936828446616682632) (lf 1414162721943142426) (lf 134706483585203) (lf 16912769148)) (node (lf 7969822190145161560200) (lf 14027399367) (lf 3326211) (lf 16643981390)) (node (lf 1384611) (lf 14832836821) (lf 3359067) (lf 1384611))) (node (node (lf 11208417415) (lf 3825639475) (lf 127558852591782) (lf 10469621788)) (node (lf 12013723795) (lf 11658900734477227950108) (lf 139104933028053) (lf 12214362166)) (node (lf 102814874558611) (lf 129206375243915) (lf 3408159) (lf 16912449632)) (node (lf 100617059360903) (lf 53332287332377) (lf 3342691) (lf 100617059360903))) (node (node (lf 9597722763) (lf 3825655831) (lf 1630362445917470794) (lf 737310)) (node (lf 17044108140563) (lf 581699) (lf 8121131065) (lf 12483035194)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 3473723) (lf 136355146301546)) (node (lf 58827831861259) (lf 1558295504352788506) (lf 3342709) (lf 58827831861259))) (node (node (lf 95118293082253) (lf 101717107974297) (lf 139104127639757) (lf 639011)) (node (lf 31337759285257) (lf 1876173) (lf 1711436585663037500) (lf 15435874371)) (node (lf 53328528777241) (lf 14027391120) (lf 3342661) (lf 53328528777241)) (node (lf 8633913991695749628042) (lf 138553297895580) (lf 12214992950) (lf 8633913991695749628042)))) (node (node (node (lf 1335435) (lf 133602945179827) (lf 1941733) (lf 126454038577176)) (node (lf 1204243) (lf 103366643826842) (lf 134156727763122) (lf 1597614)) (node (lf 32437673631771) (lf 15638077641) (lf 3547567) (lf 1876058)) (node (lf 1482921) (lf 16443416725) (lf 3539291) (lf 1482921))) (node (node (lf 84122371432583) (lf 12685058227) (lf 7047274569) (lf 128653330300956)) (node (lf 14161436819) (lf 139100906021037) (lf 9150688575524852891828) (lf 12214599734)) (node (lf 102265051635850) (lf 6241755211) (lf 3522847) (lf 15705350250)) (node (lf 6715398561535624495238) (lf 12691900403601361141784) (lf 3391851) (lf 6715398561535624495238))) (node (node (lf 10403045515) (lf 101717107957911) (lf 130307900334283) (lf 15435874334)) (node (lf 10256632912558071889926) (lf 1630403) (lf 136905641238745) (lf 128655343566906)) (node (lf 17044242358287) (lf 1504246261309063238) (lf 3350935) (lf 138555109113976)) (node (lf 96218878664843) (lf 68725987057755) (lf 3187075) (lf 96218878664843))) (node (node (lf 918828891648401546) (lf 136901614297241) (lf 1135037413930598572) (lf 786467)) (node (lf 84122774184073) (lf 56630151028807) (lf 139104664527069) (lf 16241279043)) (node (lf 10805805208) (lf 12470512450370236071954) (lf 3375433) (lf 10805805208)) (node (lf 12684992653) (lf 1585320401323098192) (lf 1179744) (lf 12684992653)))) (node (node (node (lf 873787397950750854) (lf 102816619585683) (lf 7047274567) (lf 138548666662936)) (node (lf 5570224147) (lf 4094124085) (lf 68727597867061) (lf 1425509)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 3277079) (lf 16643981402)) (node (lf 1876149) (lf 1777863) (lf 3408225) (lf 1876149))) (node (node (lf 110511187435657) (lf 12416622741) (lf 136904835915945) (lf 286750)) (node (lf 29139004497941) (lf 851282596235411612) (lf 991335) (lf 128655075131446)) (node (lf 88521223397525) (lf 7315628109) (lf 3326245) (lf 16644874360)) (node (lf 12416524455) (lf 14564270233) (lf 3244397) (lf 12416524455))) (node (node (lf 13624369291) (lf 101167352037526) (lf 129758144315562) (lf 16912449566)) (node (lf 10268893319) (lf 696393) (lf 136905574121688) (lf 639043)) (node (lf 1318945) (lf 1712209) (lf 3473729) (lf 1318945)) (node (lf 129204227498123) (lf 68725987057749) (lf 3416479) (lf 129204227498123))) (node (node (lf 43432789794823) (lf 1116994424628740264) (lf 1990771) (lf 15436374118)) (node (lf 119307817394325) (lf 1035937878814244998) (lf 139104597409980) (lf 16913031292)) (node (lf 417827) (lf 1744981) (lf 3457359) (lf 417827)) (node (lf 96218744414351) (lf 1859683) (lf 16912613500) (lf 96218744414351)))) (node (node (node (lf 11208302727) (lf 6863008549520194945170) (lf 128108608413863) (lf 100066027552796)) (node (lf 82814444134824463330082835) (lf 68723570860061) (lf 136905641320629) (lf 16241770610)) (node (lf 50029859659787) (lf 58829979639883) (lf 3391773) (lf 15435874400)) (node (lf 96218610196615) (lf 1630359) (lf 3539297) (lf 96218610196615))) (node (node (lf 1006739467) (lf 16443154581) (lf 1049465172316979368) (lf 12482723870)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 843831) (lf 12482797626)) (node (lf 121508719730837) (lf 13758980237) (lf 3277107) (lf 133056342933606)) (node (lf 15637881001) (lf 50033349713947) (lf 3457393) (lf 15637881001))) (node (node (lf 95117487743115) (lf 3825655833) (lf 8389501035) (lf 12215148598)) (node (lf 819738705199775878) (lf 1745091) (lf 136904768684216) (lf 786499)) (node (lf 2214846489) (lf 5436465225) (lf 3178821) (lf 2214846489)) (node (lf 129205167022219) (lf 139103053717661) (lf 3383707) (lf 129205167022219))) (node (node (lf 95667109314694) (lf 1531963) (lf 7718199347) (lf 16241680498)) (node (lf 7969714099905612644488) (lf 7047028807) (lf 3187075) (lf 1876046)) (node (lf 1466531) (lf 7852433429) (lf 3277139) (lf 1466531)) (node (lf 11745443982) (lf 8929260084949279064226) (lf 11678187544) (lf 11745443982))))) (node (node (node (node (lf 1335431) (lf 92487031301390908245950482) (lf 958565) (lf 10201284632)) (node (lf 936836693155233932) (lf 103916399648939) (lf 133605898215603) (lf 12215238710)) (node (lf 1269787) (lf 14564270279) (lf 3350935) (lf 16912449614)) (node (lf 1417379) (lf 16443449557) (lf 3391835) (lf 1417379))) (node (node (lf 13355901063) (lf 7852204085) (lf 127008761233574) (lf 10469720092)) (node (lf 14161207443) (lf 103916399665309) (lf 139104933028021) (lf 13087719478)) (node (lf 102814874558603) (lf 112163810721930) (lf 3440927) (lf 15435874405)) (node (lf 127005875364007) (lf 66526963769417) (lf 3211625) (lf 127005875364007))) (node (node (lf 10403029131) (lf 3691405335) (lf 1630362445917470762) (lf 786462)) (node (lf 17044108140551) (lf 614467) (lf 8121032793) (lf 12483076154)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 3506491) (lf 138554169589866)) (node (lf 1342104577679573002) (lf 1810525) (lf 3252619) (lf 1342104577679573002))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 139104127639725) (lf 1335374)) (node (lf 84626873552489231146975240) (lf 1876181) (lf 1711436585662906428) (lf 15436636262)) (node (lf 6509830173) (lf 1728595) (lf 3162439) (lf 6509830173)) (node (lf 12684992683) (lf 138553297830044) (lf 12483428410) (lf 12684992683)))) (node (node (node (lf 1597579) (lf 102816485367955) (lf 2007269) (lf 128653061865496)) (node (lf 1543675923) (lf 103366643761306) (lf 133605831098546) (lf 1425486)) (node (lf 50029859676187) (lf 14027399305) (lf 3383707) (lf 15435874394)) (node (lf 1876137) (lf 1777875) (lf 3244381) (lf 1876137))) (node (node (lf 92919001325703) (lf 12148170901) (lf 8121032777) (lf 133051376877596)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 9298262528114529304756) (lf 12214640694)) (node (lf 102264984453258) (lf 7315497035) (lf 3178789) (lf 16241279077)) (node (lf 8486322024707362447522) (lf 16711885013) (lf 3457387) (lf 8486322024707362447522))) (node (node (lf 11476787339) (lf 100617327796375) (lf 130307900334251) (lf 15704342558)) (node (lf 100615582834835) (lf 1663171) (lf 136905641238713) (lf 133053390143546)) (node (lf 1288047087694594070) (lf 1504246261309063182) (lf 3375425) (lf 1288047087694594070)) (node (lf 129204361732267) (lf 53332555816989) (lf 3219847) (lf 129204361732267))) (node (node (lf 918828892453707914) (lf 136901614280857) (lf 1067481769849749676) (lf 1335392)) (node (lf 101715094462613) (lf 12027736542807803314182) (lf 139104664395965) (lf 16241942642)) (node (lf 10805805200) (lf 16309199059) (lf 3342667) (lf 10805805200)) (node (lf 15906349229) (lf 1585320401323098144) (lf 15436218470) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 133603213631667) (lf 6913024071) (lf 10469228572)) (node (lf 3422773267) (lf 4094124061) (lf 112434528969722038816768052) (lf 1876142)) (node (lf 32437673615379) (lf 1663051) (lf 3424537) (lf 16912449626)) (node (lf 1026919682631073954) (lf 1777815) (lf 3473761) (lf 1026919682631073954))) (node (node (lf 900812294115631238) (lf 16443187381) (lf 128108608430249) (lf 1335326)) (node (lf 46731190542357) (lf 1135011022429913260) (lf 991287) (lf 133053121708086)) (node (lf 121508719730843) (lf 14027432139) (lf 3244331) (lf 16912449637)) (node (lf 11342766217) (lf 16711884953) (lf 3285391) (lf 11342766217))) (node (node (lf 13624500363) (lf 100617260679318) (lf 1062978719843958954) (lf 1425443)) (node (lf 12282175639) (lf 11953940565911115726914) (lf 136905574121656) (lf 1597518)) (node (lf 18144022470681) (lf 53331750412365) (lf 3506497) (lf 18144022470681)) (node (lf 102816082649227) (lf 68725987057741) (lf 3473789) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 1116994424628740248) (lf 7852679267) (lf 15704342563)) (node (lf 101715094446217) (lf 1646665) (lf 139104597278908) (lf 737358)) (node (lf 811043) (lf 5973385299) (lf 3490127) (lf 811043)) (node (lf 96218677297294) (lf 106994141352965631956762658) (lf 85772107743256) (lf 96218677297294)))) (node (node (node (lf 10134610055) (lf 8929043885775664726162) (lf 127008828350631) (lf 102265050841116)) (node (lf 10403094675) (lf 4094074909) (lf 139104664576213) (lf 16644423800)) (node (lf 50031738740763) (lf 50033081278475) (lf 3490077) (lf 15704342624)) (node (lf 127005338443943) (lf 118761350283414) (lf 3162467) (lf 127005338443943))) (node (node (lf 1812062219) (lf 9002857885867424759956) (lf 1117020815994978472) (lf 548894)) (node (lf 954862087250813074) (lf 499769) (lf 1684412238985478198) (lf 13087752250)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 3522871) (lf 136354877866086)) (node (lf 15637749897) (lf 1558296054712647754) (lf 3482023) (lf 15637749897))) (node (node (lf 95118293049483) (lf 8120639543) (lf 7315742797) (lf 12482723875)) (node (lf 1253401) (lf 1679561) (lf 2072701) (lf 1597536)) (node (lf 53328528793625) (lf 6510223439) (lf 3195205) (lf 53328528793625)) (node (lf 6862972516324592599178) (lf 139103053652125) (lf 10201727000) (lf 6862972516324592599178))) (node (node (lf 88520417992841) (lf 1414163272303001642) (lf 63228563054643) (lf 16643981347)) (node (lf 7969822190145161576596) (lf 4899528713) (lf 3195139) (lf 15435874382)) (node (lf 1859747) (lf 14564368595) (lf 3293523) (lf 1859747)) (node (lf 11745411214) (lf 8929278099347788546210) (lf 100065759117336) (lf 11745411214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba23a7c35f0699 0x12f435c47518616 0x148e2ee85228ea7 0x1d5e0a787558a9e) (w 0x153a3acc3ab0c19 0x47c0a7475b8bba 0x1d7e051828c8ebb 0x1d8638e84b50e45)) (q (w 0x177a2acc50d0ab1 0x1d6438e47638756 0x1d8c2f947598e7e 0x1d961fc84208ec7) (w 0xfca3b3c3b505d1 0x148c2c9476982c2 0x1d4e25a87528ed7 0x1d4c39f84b70d65))) (q (q (w 0x1db62ee85408ea7 0x12d434f476f8b26 0x94a3b9c6990ee3 0x12d434c4775836a) (w 0x1de625a871c8eef 0x1dee16782d308a1 0x10fa3bec25904a5 0x12dc35a477f8372)) (q (w 0x1e0e2ee85b88f03 0x17ba3c2c34b05d1 0x14b23c3c5f3096a 0x171c2da452d8a1a) (w 0x118e16b84630ac2 0x34e06981a504a9 0x1b422dac2170515 0x5423c4c6cb096a)))) (q (q (q (w 0x1e360b0878b823e 0x523c7c1610bd9 0x1c3a3c8c17d0436 0x12cc25a871307f2) (w 0x14bc2e6853a8f27 0x12c229dc183040e 0x7401c4795846e 0x7f402884548f2f)) (q (w 0x57c06481528f33 0x1e76115821c8f37 0x1e7e0f381eb09e9 0x9fc3d0c76d0a9d) (w 0x1e8e0b082990586 0x13723d2c1a70845 0x126424647a7876e 0x174c2ea85948f53))) (q (q (w 0x17423d6c3f10f57 0x166c2cc47af8a1e 0xfc43d9c5570f63 0x15d62df85748f6b) (w 0xfc22bbc59b0aed 0x17542a847b78ed6 0x17742c247b98ba6 0x151a3dec5930f77)) (q (w 0x17542a147bf8a16 0x162a3e0c5250a87 0x19ac00a47bf8f7e 0x1eec2e8466b8db6) (w 0x1a1437a80148f87 0x19bc36f80148deb 0x1afc33080148cdf 0xb5c28385648cc3))))) (q (q (q (q (w 0xec43b347c58a6a 0x1f1e0d381f88ecf 0x4ae096800b0255 0x13ca096c2030501) (w 0x1aa23e4c40d081e 0x523e5c705096e 0x7f232ec6a70cba 0x69c12b47cd839a)) (q (w 0x1f462ea85d28f9f 0x1362285c50b0a55 0x6e40cb452b876e 0x1ab412f87228fa7) (w 0x1f5e2ae82d68fab 0x1f66206840f09e9 0x1a1639c8685032d 0x1f6e31d84b70ca5))) (q (q (w 0x141e0c185070a69 0x1f4a29ac49909b1 0x136426e840f093a 0x103c24547d382f2) (w 0xa2a3efc4090fbb 0x7e23f0c28d00a6 0x76422a47e383b2 0x1ab425b87228fcb)) (q (w 0x1fa624c848a8fcf 0x114a3d7c7af0ae1 0x69c0ff47eb87f2 0x1fbe2ee85708fdb) (w 0x1fce1a887f18b26 0x123a3fac5d50b0d 0x126426a47f787f2 0x1fee2ba85288ff3)))) (q (q (q (w 0x18ca3fec1a70849 0x18aa3ffc299052e 0x1b3a400c6cb052e 0x1a82401c62f052e) (w 0x109a402c61b0546 0x52403c2cd05a6 0x52404c6590d1a 0x302333c6d70cce)) (q (w 0x43c384480b845e 0x103c244480d8c52 0x75c0fe480f8812 0xf7c15981469023) (w 0x6c60bc81b09027 0x2056205840f09ad 0x1c22284c5090b79 0x205e314872507a6))) (q (q (w 0x20660f381ef08a9 0x206e206834108e1 0x9da40ec5dd0b55 0x16aa13bc279031a) (w 0x85414642798eb6 0x208622e84e8903f 0xa32411c7b90585 0x7f2412c22b0466)) (q (w 0x1e8414048278396 0x173427d48298586 0x60c000852f1057 0xe261c480c0905b) (w 0x13ee27e84fb0001 0x13f628785ab088d 0x16ea2d5c5ab0891 0x143c2d5482f8fa2)))))) (q (q (q (q (q (w 0x97412f86128b57 0x1e863d082829063 0x1a1a0d7c179035d 0x1174271425f84be) (w 0x20d622e84449067 0xff2286c50d0a91 0x17421fec17f0812 0x15422c45498eda)) (q (w 0xa8c273483780a6 0x13c02884589073 0x15c63c185709077 0x7fa3c1c1c30401) (w 0x7640fe483d8052 0x15ec2e6852e907f 0x16fc2d7457b8306 0x151622585451083))) (q (q (w 0x210e27c823b09e5 0x16b2422c1e703f9 0x116c27c45ad8baa 0xe2c27c48478526) (w 0x212e3ba81b09093 0x9ea426c38505d1 0xe04174484f8316 0x137411b84ae90a3)) (q (w 0x124426a485389aa 0x6f421e48558852 0x5242bc4d509b2 0x13a22fdc6030bf6) (w 0x1572287c50f0ba2 0x20ae16b80011056 0x2166277823b0961 0x95a0c2c1850029)))) (q (q (q (w 0x85c148485b842e 0x1f163e2818290bb 0xf9a1fdc40907f5 0x17021f2c3e505c6) (w 0x6d40cb43e78b36 0x94c12b823303a6 0x217e10b828d0522 0x1352430c38b0911)) (q (w 0x1362431c4390766 0x52432c4d5037a 0xfba433c0d901b6 0x123a434c14f0ed6) (w 0x82c129486b842e 0x21be2ea852490db 0x21c618c831f1055 0xc1618683050849))) (q (q (w 0xa0a439c3f90911 0x7bc0cb47c18f82 0x136443284f30466 0x21de15182c290eb) (w 0x143e1df850f0b09 0xd7c1a787f107d9 0x21be437858690f3 0x21ee08f83c30eba)) (q (w 0x21f618e810f0785 0x16bc2dfc5bf0b11 0x16be18e844b077e 0x67c00a81cd032d) (w 0x8ec145487f8352 0x1dac1f948818462 0x2216086814e9107 0x22c043801b0071))))) (q (q (q (q (w 0x22261e683c2910f 0xf04445c7bd07dd 0xf9e1f38598911b 0x122a299c5330305) (w 0x119c2584599842e 0x224624d843e911f 0xdfc12584d9087d 0xba444884890916)) (q (w 0x16fc1e248938372 0x1a24239811f0b7a 0x18e4349885f06be 0x1a5c32c83670736) (w 0x223c0cb45bd8d22 0x16f4244848f0462 0x6b444982e10866 0x108421384290372))) (q (q (w 0xfe434686970cb2 0x55416145bd88b6 0xa3c0a0829304be 0x43c344861b10be) (w 0x15442c28889023e 0x174c2e885d50bba 0x1a7c35083cd09c6 0x126c24f838d0716)) (q (w 0x122434982e90922 0xe64178839d0c72 0x116c34786910b7a 0xc5c192804b00aa) (w 0x1a5c32c845908a6 0xd3212fc3f90d1a 0xe7a2dec3f30fe2 0x12f434345bf875e)))) (q (q (q (w 0x220c0a7485f8d32 0x126c1d78856911f 0x22561af84729127 0x224a44bc1670c35) (w 0x2172449c49b10e6 0x224c3b9489983ba 0x127c23847738d2e 0xfe412f848903aa)) (q (w 0xfca12fc2e30d2e 0x97c3b9489b86b6 0x22761af83f284bf 0x224a44fc49b0ee1) (w 0x16541f748938d2e 0x224c25b869e9143 0x1e440f581de9127 0xe7a451c48f08b2))) (q (q (w 0x1232452c86705ea 0x224c3438219113e 0x5445183f90d32 0x224e32c868d04be) (w 0x5410c84b70d0d 0x123c24d869f0cb2 0x224c346844d0912 0xabc30d425f84be)) (q (w 0xf341e786a1089b 0x227e13482549127 0xfc2451c1610c71 0x159416b48a786be) (w 0x108401484228acb 0x127c238818b1122 0x1dcc17183f90912 0x13a212fc69704be))))))) (q (q (q (q (q (q (w 0xa640b482c30f72 0x1ee60ee87908ee7 0x224610e800b03bd 0x21da454c76f07e1) (w 0x14fa455c59d0ab2 0x22ac1f7453f8ab6 0x22b614e82809157 0x22be23983e707d9)) (q (w 0x1d3c458c57108e5 0xe8426e48b386be 0xd7c23983ed0852 0x21c2f148b58d1e) (w 0x22d245bc07102aa 0x174c2ea85950b76 0x124425884e304d6 0x19640cb86a10912))) (q (q (w 0x10a445748b58d2e 0x215c13584d70742 0x120c347835f0ee2 0x217c1068197116a) (w 0x1a64234845b0cb2 0xba423286a1079a 0x217e34b868d04be 0x65c0dd808b0bc5)) (q (w 0x10ac34f849d09ba 0x11cc0aa83a10852 0x1a3c1af83f107da 0x174c2ea85950b76) (w 0x217c246849109c6 0xd0422d8659079a 0x1a8434c834908d2 0x1a3412f82e908ca)))) (q (q (q (w 0x16ee34886930d2e 0x22422e9c35f115d 0x108c01481a30f72 0x65c25884350842) (w 0x122424784590462 0x119423485bb07f2 0x196412f82e90676 0xfc212fc68d0d2e)) (q (w 0x228c1f845bb8f7a 0x22461b782e890bf 0xb5c2cf85cd0ab9 0x94c13581968abb) (w 0x215c2348485093a 0xdbc1cd838f05d2 0x12d425e869f0d0e 0x97c34686970cb2))) (q (q (w 0x29c129459f8d32 0x108c0da84dc9147 0x11a40cb48b5886a 0x22e61c1849d05d2) (w 0x22ee1fc88b509b2 0x108434784290ba5 0x97c22d83cd0732 0x108a2e9c59f07f2)) (q (w 0x22fe21a88bd8346 0xdfc1c0887509ed 0x21d6232849905d2 0x8ac0cb84691121) (w 0x22d445d88b90916 0x1a8434985d30742 0x1a5c32c869110ea 0x167c1fc825f0d1a))))) (q (q (q (q (w 0x15862b082d68ba7 0x20be239882f09c5 0x109a43ac4c70986 0x11ca3bfc4210efe) (w 0xe6412f48918852 0x167c1fc85d30efe 0x47c344425f8d2e 0x174e24c84f28b3f)) (q (w 0x22e624684d104a5 0x1ee4344811f0509 0xbd41cf88b90406 0x1a1c34886390d1a) (w 0x22ee0e18699097a 0x216c45c8029073d 0xa6414148c1842e 0x22ec4608689023e))) (q (q (w 0x12f434386910c72 0x95245dc1c30d32 0x17f417a802904da 0xfc41d0815f073e) (w 0x15042ee859307da 0x1a1c31c868d1176 0x1a4c1e68699097a 0x1f4c12845418d22)) (q (w 0x1274241819704d6 0xe5c433885703aa 0x196422884550a82 0xd7c12f868d0d2e) (w 0x12f434386930d1e 0x86445c45418d32 0x229643388a5002a 0x1d3c1d082eb073d)))) (q (q (q (w 0x17542c9857307da 0xf0c2c285870bba 0x22944608689023e 0x150418b832510ce) (w 0x18e43468659079a 0x1a4c347835f0d22 0x150634c84bd0d0e 0xfb40e1876f04fd)) (q (w 0x85c1d084550d12 0xf1c19c82930406 0x174c27a848d10ae 0x1a1c2a086a10932) (w 0x1a6412f8697097a 0x1506349868f06be 0xba22c3c16107e1 0x150634b868d0a82))) (q (q (w 0x12322eec1b90879 0x9523b7c49d041a 0x47c1e148678bba 0x158e2b182d6914b) (w 0x122424782310961 0x1a642a087709173 0x43c22686888a83 0x1fcc1f9444d823e)) (q (w 0x162e2cd858a9177 0x126c1d7869710ad 0x1d6c2c245418a82 0x114402b83268b0b) (w 0x15043b8475b88a6 0x13cc35045418d32 0xe7a3b8c3c7079a 0x77a460c2eb0186)))))) (q (q (q (q (q (w 0xc9a461c28703ce 0x1fac17180570d1a 0x150412f83f908a2 0x9fc2a484e6918b) (w 0x65c0e986890532 0x70c34b8659086a 0x152611882030922 0x5445a82190359)) (q (w 0x10842118029072a 0x1a8445c83cd0a92 0x15c461848909f2 0x1a4c32c87eb091e) (w 0x231417486910672 0xfe422886970d1a 0x9422a0c54104be 0xff22a4c253004a))) (q (q (w 0x6dc3cb43fd85a6 0x1e5e050880a8cb3 0x8821fdc17f07f5 0x5e40d6422182fa) (w 0x12b620784ac835b 0xffa257c40f095d 0x5f410f43ff82fe 0xdce1688372843f)) (q (w 0x78a0efc17b03bd 0x5ec0f041e382f6 0xc9e167832683c3 0xbd20d9c1790365) (w 0x103c25542f5859a 0x8760be821c8957 0x12c23cac40f0f29 0x5ec0f244b1881e)))) (q (q (q (w 0x11be206846e83cb 0x10ea194c2cf0651 0x102c21e443b8816 0x10fe205843e887b) (w 0x11b2238c40d08e1 0x5f43ce446d881a 0x202e1c588588f3b 0xbba0e4c1730391)) (q (w 0xb1c19142ef858a 0x10c620184308647 0x81a24bc407092d 0xb241b6420782ea) (w 0x71e0b981c686db 0x204a1fbc17707ed 0x5d429d481380d6 0x14ee0bd887e82eb))) (q (q (w 0x242cc2c710e1 0x141400045038a06 0x13fe27f80008a0b 0x272000c5010001) (w 0x14bc0c1409d8a26 0x60e29881828a03 0xc0a16bc55f05ad 0x172425f43038ada)) (q (w 0x144e2ea851c897f 0x27228bc5cb0a2d 0x166c28f409d8b96 0x14662ad85188a3b) (w 0x159a28fc55b0a41 0x173c2d045218b9a 0x13fe2e784fe8a5f 0x60a16bc5cf05ad))))) (q (q (q (q (w 0x171c2b041838b8e 0x62db80008a63 0x140a2adc5910afd 0x16442b145038b22) (w 0x14462a685108abf 0x14122a5c54d0a95 0x5e400a45058a9a 0x6260c4801482f3)) (q (w 0x520bfc17f0029 0x5f400a417b82f6 0x61e0c3801482fb 0x522a6c6710029) (w 0x19d400a45618c6e 0x159e33e80148ac7 0x522b6c6190029 0x19e400a457f8d02))) (q (q (w 0x1e0038196802b 0x65a006c00d032d 0x198c0cb40118022 0x100416583f6832f) (w 0x100616983fa87ef 0x202a1ffc40907fd 0xb4c0bf4591881e 0x1536370854c82ff)) (q (w 0x15820cbc6e3032d 0x1b9c2b145618c82 0x159e37785668ac7 0x15fa2b6c6230ad9) (w 0x1bac00a457f8de6 0x166e3fa8572802b 0x1e722d0c1151159 0x1c0be45b7849a)))) (q (q (q (w 0xa5c16145c7801a 0x172e08a861a8b93 0xaf22e6c05303c1 0x79c0f045cf83ce) (w 0x13aa0f0c291051a 0x1f4414183c30886 0x2182221c5430fea 0xe0c24744eb8702)) (q (w 0x1fec0a845d58916 0x11ba31bc3530c33 0x19c627b866383de 0xf0a33ac86f0789) (w 0xf4c08a84e90f86 0xf4c43e4679853a 0x20741fa84448cfb 0x1b8e258848c8d03))) (q (q (w 0x2172405c29309d1 0x14142c048618386 0x44003880890e3 0xd9c246487f801a) (w 0x9ea461c203115b 0x231642d82530346 0x1df2463c07102a1 0x16b4222477d8406)) (q (w 0x36406d88089193 0x233617988089197 0xd32467c36b10b1 0x117418e84e30f5e) (w 0x2346259869e8f5f 0x143a464c8c90ae5 0x1a1a287c45d063a 0x15c41a648d38976)))))))) (q (q (q (q (q (q (q (w 0x116c228457188e6 0x235e15784f691ab 0x116446cc1eb08e1 0x237622d847291b7) (w 0x840bc48df89e6 0x238e22e847291c3 0x1294338c67109e5 0x239e25c869891cb)) (q (w 0x13622d0c50d0b41 0xf02474c2590922 0x198a475c10f07a6 0xf1c3b884f704be) (w 0x1a3434b82e9093e 0xdb400c88708cc7 0xf0c1a781c50132 0x112c1a68689077e))) (q (q (w 0x1a6c1fa8217063a 0xdbc2a08489091a 0x1eec40e84b70d0e 0x198c1f685930fde) (w 0x1a341748375093e 0x1a7c32b868b0d2e 0x223a0e2c35f0d3a 0x11341af85bd1182)) (q (w 0x116c27984f90902 0x1dfc40e83f5088a 0x16f41f982eb0b26 0xd7c34b863902c2) (w 0x1a7c3bb83c7063a 0xb541b643758d22 0x14142b5858105de 0xf0c00c803f0132)))) (q (q (q (w 0x1eec16ac74f077e 0xfb443c85930fde 0x1a2c18e83750b03 0x1a441af869d0cae) (w 0xdd634f87770822 0x11443bf83251199 0x97c2a083f906e2 0x1a5c3bb83750d36)) (q (w 0x1a440e2869d0d3e 0x77c22941c58d1e 0x186c24088930566 0xf1c1e7877109f2) (w 0x21c634b887e86eb 0xdd4240832508a1 0xc741df43758ee2 0x7160e286a090ff))) (q (q (w 0x1d3c449c01905dd 0xfb2460c35f069e 0x23440e248cd8f62 0x14142b541c58d26) (w 0xdac01f88ed8032 0xf0c3a7834f1182 0xba2477c35f077e 0x13e4478c3dd07be)) (q (w 0x43c226861b11e7 0x18e4226c6970d1a 0xd9c1df48f58786 0x16e417587bb073e) (w 0x1a1c239857101ae 0x1a6c18e84b7098e 0xeac2fe845b04be 0xc5c1df48f786be))))) (q (q (q (q (w 0x15041fc836708a2 0x1a6c18e88f491f3 0x165442f48fb91f2 0x1a6447d88fd8fea) (w 0x1a441af88f7096a 0x234434e869f0d1e 0x22c446048f78d42 0x1a6c18e84b5098e)) (q (w 0x23fe1d3845b04be 0x1a7433183750a81 0xb0c2ac857886eb 0xc7425a84c91182) (w 0x13e414983750d36 0xfac1e3869d11fe 0xf2c16b856907d2 0xe9c1d1868b0d2a))) (q (q (w 0x1a4c0e288d111ee 0x1a84348868f0d3e 0x15ac04c8504838b 0x106020801906eb) (w 0x23043a783bf0786 0x10bc18e844910f2 0x116c12f88af0d36 0xfa61af86570d16)) (q (w 0x1fbc25a869911f6 0x1a742c9881d0f76 0xe841af83ed0966 0xfae350869f0d26) (w 0x168c46083f71191 0x157e16b855f0ad2 0x207422283f50efd 0x11cc45985b905d6)))) (q (q (q (w 0x12d434c855f085e 0x116c12f869b063a 0x1a7c34586950d2e 0x16f2217c69d06be) (w 0x68c44f48c1863a 0x21c425b868701ae 0x13e425082b30eee 0xb8c1dc842f0ee2)) (q (w 0x186c468869d0cc6 0xf1c1e583c9079e 0x1a3c34f869307d6 0x1eec47a43eb8d42) (w 0x198e1f6842f8b26 0x71634883eb0389 0x1dfa1f5c1690585 0x1a641fc87778732))) (q (q (w 0x12cc34e8541096a 0x227e34f86970d36 0x217a464c2f10841 0x131c23985c10f62) (w 0x1d6a2e0c35f08b6 0xefc18e869b07f2 0x5841f885930f76 0xbc41cf83670c72)) (q (w 0x1a1c06b81c505be 0x170425a84b70d32 0x234434e83a10d1a 0xd7c34f83ab0bfa) (w 0x23de16f875a8b83 0x117434d83f9113e 0x12d443a869908b6 0x1a7434f868d0b82)))))) (q (q (q (q (q (w 0x168a2e0c35f11a2 0x2641fb836d0ab6 0x207444483bf088a 0x26627185d10f76) (w 0x156e1a788930699 0xefc1e1874f0082 0x1a6c18e844910f2 0xbdc17884290eca)) (q (w 0x1a2c22d83e9115e 0x10634c835f0cae 0x1a341fc88f711f1 0xc7416a887887d3) (w 0x207402083e90d36 0x164c34c87ef0f76 0x1a2c1af83ed096a 0x234434e869f0cae))) (q (q (w 0xfe445c40418b82 0xfa61fc845085ab 0x168e24f836f0911 0x1fbc3b285b91121) (w 0x1a742af855b0d36 0xb5c2b4835f0d32 0x122a2afc68b0d2a 0x224610685c18942)) (q (w 0x1d94233843710e2 0x157c18e869b07f2 0x1a6434e82f705e2 0xf2c46881c508b6) (w 0x1041e686a10792 0x1a7c25b8687096a 0x68c21b84248abf 0xbc415982b110e2)))) (q (q (q (w 0x712449c4f90d32 0x1a1c2af8893079a 0x1a8430d84b5096e 0x1041e383cd079e) (w 0xcb41a640418d3e 0xac443841c58662 0x14c42c783da8663 0x118e19a846287b7)) (q (w 0x14c619a832d0889 0x139c2afc7ab07dd 0xb0c3d983ee8b1f 0x10602086908d3f) (w 0x11c2449c7970201 0x116412f81eb05be 0x108a44fc3f907d2 0x16f2468c4270612))) (q (q (w 0xce43ad45bd86be 0x87a47bc3f907d2 0x23ee148828f045a 0x122a47fc7b7029d) (w 0x13d2480c4a10422 0x49c14749038902 0x1d6a483c1dd120b 0x74c23849039206)) (q (w 0xa3a484c45908a2 0x85c3f0490b83a6 0x1060208692921b 0x20b2487c21704a1) (w 0xa7c06280c700e6 0x14b4161814f02a2 0xd1446c49118ab2 0x72246cc45108b2))))) (q (q (q (q (w 0x6b20c1c1830a6e 0x14de21184210052 0x95c12a822b0441 0x24561d084d89227) (w 0x245e1d983af05d1 0x1d42464c4331191 0x214a3a8c385067e 0x23a416149198866)) (q (w 0x13e248dc29909ce 0xba248ec4671032 0xa64161491f88ca 0x10a426688de9243) (w 0x129c13384d691bf 0x129c15484f69247 0xa3c054821e924b 0x10a4210421f8516))) (q (q (w 0x235618b88d4924f 0x95a40fc81f1011 0x11ca494c0d9042a 0x165c28484e310aa) (w 0x16fa42ac5950fa2 0x53c1e080c306ce 0xa4c48388088b7f 0xe7c27380db01b2)) (q (w 0x12ec343836708f2 0x24ae13384d89013 0xaac48544a98952 0x186c08f88710d12) (w 0x10642df8107021e 0x74c0f945bf886a 0x20142f1868900ca 0x139c43882930532)))) (q (q (q (w 0x135426e849104d6 0x18e435084a90b7e 0x12a448c82e88953 0x10434b868d0eb6) (w 0x202434444a98d22 0x43c08f82eb0c36 0xf341df83c30e9e 0x1f442c987bb0fde)) (q (w 0xd9c1cf45bf8b2a 0x20160a783c10186 0x202615382090519 0x186c34481d310e2) (w 0x2014083810f023e 0xc5c22a84510832 0xb8c42984350b7e 0x1f4442a845b0952))) (q (q (w 0x164c2ca852d0f76 0xf3434b83f10b3a 0x1041af84bb0d0e 0x1a7435086910c72) (w 0x16fe11d84ae8953 0x1a4c31c81610951 0x13e2254c69d11ce 0xcc2429c4670566)) (q (w 0x234a198c4f710ca 0x21c421a84dd04d6 0x186c4298331094e 0x21c2198c3c7079e) (w 0x10a426e892304d6 0x234e22d846708e6 0x242e21a826b09b9 0x11341ef89110c35))))))) (q (q (q (q (q (q (w 0x1a5434b868d05d2 0xa4c27c86570d16 0x2012488c5590586 0xbdc17888ef077a) (w 0x96448849198822 0x33426a84dd094a 0x422885150832 0xf0c0398075062e)) (q (w 0x11340a78151100a 0x195c345836b1232 0x1eec3f7859d0a5a 0x165c28488d30b26) (w 0xcc431c816107e2 0x1a7425d86870d22 0x104254869306be 0x14560e98870819b))) (q (q (w 0x10cc34484551246 0xefc226811f062e 0x234c48580cd0782 0x164c2cb87bb0a12) (w 0x1a1c31c816107e2 0x1a441af83310976 0x12a402086930d3a 0x21c2066c69d11ce)) (q (w 0x207441a43318872 0x20bc2dc84770873 0x10a41af845d08e6 0xf3434d831d0d3a) (w 0x21541f844a98d22 0x16b423b8444900b 0xbac3d7874f0ae6 0xd7c22e86990842)))) (q (q (q (w 0x1a841e684a90972 0xc7434683ff0d3a 0x1a4c34880cd0d36 0xac4159887088ef) (w 0xa3c2cf863891a7 0x11ec0e183c5020e 0x1eec40e84450892 0xc7422d84730b72)) (q (w 0x13e41af869d0d36 0xf1c1e7861b11a6 0x12e434c84350852 0x1eec477447b8d3a) (w 0x22bc2dc82fb0fde 0xd7c18e88b308e6 0x116c47e88f48b3f 0x10cc1af847b0b3e))) (q (q (w 0x1a2c21484b90d32 0x1a6c18e869d0cae 0x11dc3498691019a 0x11ac27c447b8082) (w 0x21c446482e90b3f 0x1294253890b11a6 0x12ec26a86990d0e 0xf1c1e7861b0972)) (q (w 0xffc348869d0d2e 0x11dc349868d019a 0xfc2459c47b0082 0x11ac0b4835f085e) (w 0x9b417488710bfa 0x12ec34388c91216 0x135426e84a5094e 0x1a341ff869d0d2e))))) (q (q (q (q (w 0x1a44066869b063a 0x11ec02084770d26 0x33634e88e71166 0x3aa1b4c369119d) (w 0x18e40a5814d057e 0x23bc23c82ff09ce 0x21e444483bf069a 0x167428c86570d16)) (q (w 0x1f442c987bb0fde 0xf341af83ed0b2a 0xbfe20d825481d7 0x3ac18b839708a2) (w 0x12a41af88af08b6 0x10441d0842909a6 0x12ec3438691079a 0x10434e83b70bfa))) (q (q (w 0x241c40f40eb819a 0x186c34484e70526 0x43c08f810708f2 0x22241df83ff0356) (w 0xe5421084250c72 0x1a7425d86870d1a 0x16543e885930f76 0x10be1d083cd07da)) (q (w 0x139c142829b0305 0x1a5423c847d077a 0xa6e18f831d0cae 0x94c0d1820910e1) (w 0x7740e988cb04aa 0xa3c22d880a863f 0x99c43843bd88aa 0x115418fc1d3063e)))) (q (q (q (w 0xa6c271868908b6 0xc5c25d868708f2 0xef214dc31d0d36 0x41c08f8689063e) (w 0xc7c14d83c0863f 0xe5421286390346 0x10bc18b831d0d36 0x165428687bb0fa2)) (q (w 0xd7c1f6859d0b26 0xf3425d868701d6 0x3341d0869d0d22 0x234c27b40eb8082) (w 0xa6e1e383cf0c36 0x237c1e383450cc5 0xd7c1f985970a12 0x1a3434b89170742))) (q (q (w 0x214c30d431f8766 0xf0a1dec3c7079e 0xef41f7842f8f7a 0x68c2328871089a) (w 0x248c210842507fe 0xe5431c8161063e 0x3ac35083a10d22 0x245c25d86870d26)) (q (w 0x1a741d9868d0d2e 0xbfa18fc0cd0082 0x1f404242ff89a6 0x24740ea81e90ea2) (w 0x19640d181ab10e2 0x178c17f8923084a 0x114422a8395072e 0xc5c18e869b08ca)))))) (q (q (q (q (q (w 0x245c1d983b7063e 0x1a5c34684bb0d0e 0x1a8406686910d3a 0x1f6020869301d6) (w 0x239a066c3950841 0xfb203ec69d00fa 0x23e43fa835f0b2a 0xe4c43340eb84be)) (q (w 0x3ac34c84bd0d0e 0xc1c1c8854081d7 0xe3c2a042ff8eca 0xc7e03e80410766) (w 0x16541a788b707e1 0x1fd419e83370aea 0xd7c18b875b0b12 0x10cc44f825f11f2))) (q (q (w 0x1a841e6868d07f2 0x1dbc0ea83308723 0xcc61cd88cb0a82 0x11362a08309073d) (w 0x47c13385150d11 0x12041e0825310ca 0xcc42268367090e 0x226446543318c72)) (q (w 0x41c08f844d0d12 0x11361df83c306ce 0x11343fa85950b0d 0x24aa226c35f0c72) (w 0x23f41984477893a 0x113418b845108aa 0x215442f433186be 0xf34198845b06be)))) (q (q (q (w 0x1a6425e86870d42 0x10403e831f0722 0x113641184e68723 0x11ee10b81d30515) (w 0x113414982990d12 0x9b443885fd02d2 0x14da254c25904d6 0x12f434c83f9116a)) (q (w 0x124424e84a90d0e 0xf341c884d509ba 0x1a8418f807d0082 0x3aa18fc6930d22) (w 0xc442a0825f0ee2 0x3ae1d0869709a6 0xf7c34485cb1119 0x1dc41b382ad02d2))) (q (q (w 0x17f443885d309ea 0x248c13584650a82 0x1a1c48b83b3076e 0xbfc26b8699097a) (w 0x1a5c34683a101d6 0xef419840eb8932 0x135423b887108ce 0x126434980eb10ca)) (q (w 0x97c47b85d285ff 0x1a1a12fc68d0866 0x97c34c84bd05fe 0x126434980eb09aa) (w 0x10403e831f0d22 0x1a2c1af858081d7 0x1174457425f8cae 0x11d412f42ff86be))))) (q (q (q (q (w 0x10e42c9431f80fa 0xd7c17f83ed0826 0xe8434d831d063e 0x3ac34986a1079a) (w 0x97c21a829a85ff 0xe3c244425f8d32 0x1a3420883fb0663 0xb0c3d983f28723)) (q (w 0x13dc149835f02d2 0x135c18f8259078e 0xedc2fe839104be 0xe8434d831d08ea) (w 0x97e03e80410932 0xbfa18fc1ef09ed 0x97e075869304be 0xd3c1e1814b0c71))) (q (q (w 0xfc42dc87ef0f76 0xd7c22e885508e6 0x1040a5c3cd063a 0xefa17fc4290d36) (w 0x174404c87bb06ee 0x2154271841507da 0xd7c22e814b0f5e 0x135424883cd063a)) (q (w 0x1a6c020807d08ea 0x13d204cc6a105fe 0xb0c239829308b6 0x16742cb85590a12) (w 0x9b42fe816907e2 0x237447a414b84b2 0x164c2cb87bb0a12 0x234c44b42ff86be)))) (q (q (q (w 0x16e434084ea8723 0x116c1a2847305d2 0xfc41c884f709ea 0x12f434c843305fe) (w 0x1a341af814b0d0e 0x219426c831d0d2e 0x1f424c84d50852 0xa6c04c869b0082)) (q (w 0x97c04c849910ca 0x3ac349804100fa 0x1f6064814e8083 0xa3204cc55d07ed) (w 0x10434840eb842e 0x52e1af88e28083 0x97e24e82110919 0xa3a14dc2a10a0d))) (q (q (w 0x20a17fc1d31032 0xabc1f1439180ca 0xef624c85d309ea 0x77a209c7b50585) (w 0x2394174443983d6 0x134e188877e8953 0x5d228ac2e107c5 0xce44264541844a)) (q (w 0x1606296875c8abb 0x161e1b7849b0911 0x172e10b884b10b5 0x12322f1c21b0521) (w 0xce442845fd8426 0x106020868e8c37 0x122a32bc43309a9 0xf9c1f946638406))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1b9468188e6 0x134e26984208d13 0x1a3621a827109b9 0xa0a347c7910519) (w 0x129c26c46938f7e 0x1a5e064887a8d2b 0x12ba34cc5770b61 0x111a34dc4d7070e)) (q (w 0x4541e046a18386 0x1dc61fc877e8eb7 0x29e01280a702f1 0x7640ff81a907f5) (w 0x1aec157861c87f7 0x1aa23d7c3cd079e 0xf6445547b386be 0x202e13186b88f7f))) (q (q (w 0x1a7a40fc3f908b1 0x1412411c3ab04c6 0x139a425c1170236 0x89e15082c3044e) (w 0x213608c811d0a05 0x98614a82610585 0x1ac4008800d0cb9 0xfd44934851800e)) (q (w 0xe1c1bf848890bf 0x219e03c81fe86ff 0x13da438c1d9051d 0x940ff4889845a) (w 0xfbc3de83be912f 0x114c19d83269133 0x1fc41a7489f88b2 0x214635888508fe3)))) (q (q (q (w 0x522455c21b0519 0x221a04fc145013e 0x221e04581bf0626 0x22be1f483f911b5) (w 0x22ce108849d0915 0x7e2265c4cb09c5 0x2a414548b7833e 0x7b403648cb851e)) (q (w 0x542036c1410286 0xedc30448cf821e 0x5f23eac25d0faa 0x8c410e48d3814a) (w 0x23ea46dc48f0912 0x76c0fe48dd83ae 0x238e0d3825491bf 0x108421381b90359))) (q (q (w 0x1f563ea86ac91cb 0x1142473c2f111c9 0xba221cc4590872 0xd141f148ef85e2) (w 0x16fa47ac4f709ea 0x7bc23845bf89de 0x84011842691f3 0x23f624c859891f7)) (q (w 0x8b422b82870439 0x119427984f50672 0x115c168891688af 0x12642458489015a) (w 0x10341de821c920f 0x115c1bf8907032a 0x12642458489015a 0x119c15684f488af))))) (q (q (q (q (w 0x1e74115840b0b8e 0x115c26c886509aa 0x122c24482d1015a 0x62c23844578932) (w 0x114c19d8458920f 0x242e1af85e88677 0x1a02488c1d90081 0x1fc41f9468186be)) (q (w 0xf641f747f186be 0x23ec0d481fe9233 0xa3c02a832691f7 0xcec22c845303de) (w 0x8ac2e3879d03a6 0x1354205886509b2 0x122416880ad0662 0xd7c1a743318916))) (q (q (w 0x114c47c828e924f 0x140c29c48f98676 0x1c2b341c7838e 0x1982495c731001a) (w 0x24b6364800d000e 0x7e22cdc59b069d 0x34003817b02f2 0x134470492f832e)) (q (w 0x24b2470c1fd03f2 0x232c470492d8022 0x24be008892e9263 0x72c498c931051d) (w 0x1904325892f1267 0x1c0068560926b 0x24de32580110c96 0x1e5624585d50f29)))) (q (q (q (w 0x24e614881e70519 0x6d4115824b04e9 0x24f6119828a9277 0x87a49fc1b503f1) (w 0x21242564941855a 0x13d41a2846e895b 0x7ac237484989ee 0xc7e18f84f288df)) (q (w 0x73c4a1c46708a5 0x24f6115893c928b 0x12aa4a3c1b503ed 0xf3c31944ab895a) (w 0xeac2fb44ad879a 0xeac30349498c62 0x8ac12b494b8e2a 0x1b141e7861e929b))) (q (q (w 0x141c2d283f6929f 0x254618e834c8b4b 0x95a4a9c31d069d 0x164c4534955834a) (w 0xf044acc7bb12af 0x189c1ec871692b7 0x126427a44ad895a 0x2241a1806e92bb)) (q (w 0xe2407d43438106 0x6d40ff43898206 0x25860ec889e92bf 0x22b24b1c1d908b1) (w 0x12b440b48ad8922 0x22ac055848c895b 0x259622e864e902f 0x7da0cec19d10cd)))))) (q (q (q (q (q (w 0xc341b0496780f2 0x7c44b49698682 0x9444b5c8d3112f 0xcfc1f1496d84aa) (w 0x24d24b7c38b11e2 0x25c60f7818b0322 0x135c26c83110bb9 0xb842ee84dc92e7)) (q (w 0x25d64b984af070e 0xd8e1b182df06c9 0x8ec44080530519 0x7ac0fc43658462) (w 0x7fc02781e292ef 0x6d40c5893f12f3 0x25f624183fc92f7 0x13e24bfc5210a01))) (q (q (w 0xf0a4b7c4f512de 0xac427b4981863a 0x2616188843e9307 0x1d924c3c3cd0c89) (w 0x10e2183c311060e 0x68c0cf821d0016 0x123c24e87b9126e 0x10e61fc86410912)) (q (w 0x18e24c4c4350845 0x263622c898b83b6 0x7c40f781470c2d 0x195422d84710cf2) (w 0x263e10c87da8cf3 0x264649b81cf0c71 0x15c4c782f30ac1 0xbcc1b88560931f)))) (q (q (q (w 0x15c4c7848f1327 0x85c29b498f87f2 0x10fc33c863d12e2 0x17542758453126e) (w 0x1904325833b05d2 0x128c1c6890707f2 0x1541b785a30912 0xbc41748645064e)) (q (w 0xc5c4c784530676 0x19e61fc864b0c82 0xfe417185a3115d 0xfe433c898c920f) (w 0x241c48f88b8931b 0xfe432586411326 0x19e64c6867907d2 0x19e2483c0850bc1))) (q (q (w 0xa421c467985e2 0x7ac49b84350846 0x10e633c83f907d2 0xa40cf87b903bd) (w 0x190449b84350846 0x158248fc67907f2 0x108c29b80290432 0x185c2d085788a6f)) (q (w 0x28432381470e9e 0x190c17585610152 0x95410e45a18406 0x133c2d08005004e) (w 0x73c31e8537083a 0x247c0c581e703a6 0xc5c19c833d0c8a 0x1904174833b0872))))) (q (q (q (q (w 0x19e424e849b0c96 0x264c17883f9091e 0x264c24440278caa 0x1faa013c3f9004e) (w 0x22fc49b84670f3e 0x126422b848b041a 0x7f431c443987f2 0x10e401381d51076)) (q (w 0x22fc49b83f90cf2 0x14de1fc8679041a 0x168622c805511f1 0x190424e821d0f72) (w 0x9c005800307f2 0xcc429b86790872 0x14de33c83f90a6e 0x192c320833b11dd))) (q (q (w 0x262c1fc85370baa 0x9e33c8439004e 0x128421f82df115d 0x24dc106848b093a) (w 0x15c0ed81d511ca 0xfe421381b90006 0x15820eac0270eca 0x122c0ef80ad0352)) (q (w 0x14de24e88b30912 0x8442b081a903bd 0x19e6244848b015a 0x22e405382530fb5) (w 0x128c11882370942 0x19040c885370cf2 0x9c1fc84270c96 0x109c0dc899103aa)))) (q (q (q (w 0x29e013876507f2 0x158441d804b120d 0xc3418986390352 0x109c0dc8439087e) (w 0x29c22c80270eca 0x25c410e404b87f2 0x75631c8191034e 0x10fc17084b10916)) (q (w 0x9c3b284270372 0x12c19d84710322 0x10e61fc80a708a6 0x10cc17481d50ba9) (w 0x192c32084710872 0x114c01384270eca 0x12c1fc80a70676 0xb8424d87708097))) (q (q (w 0x22e421982e883ab 0x122449b846703aa 0x192c32080ad0426 0x9c3b284270372) (w 0xfe4053833b08a6 0x119c258404b8096 0x128423841d5926e 0xba421981d50322)) (q (w 0xcec025848b0baa 0x109c0dc80a708a6 0x19041fc80270eca 0x64415d40278c96) (w 0x1eb4273404b8572 0x12140568220814f 0xc743a341d58462 0xaee11882508573))))))) (q (q (q (q (q (q (w 0x882027c04f03f1 0x10e612a8251014a 0x116601780d50205 0x7fa29bc1db0f31) (w 0x9c328404f809e 0x6e40ff46398c9a 0x1f60ab807c8cf3 0xa3414781d711a5)) (q (w 0x1dc63c785e082af 0x8fa3c7c0bb0209 0x139c05882030922 0x150c3e881310502) (w 0xffa058c29d0a26 0xe2c2df423f85a6 0x144e20585dc87ff 0x186a2aec2cf0ab9))) (q (q (w 0x442e345bf85a2 0x177606d89548b8f 0x71a30dc80f1171 0x20544b941c782e6) (w 0x114c02b83268f33 0x65c2e347ad88a2 0x205e10d88168b8f 0x208a457c00b11b9)) (q (w 0x241fd482382d2 0x22e6168890287f7 0x122a469c6c91259 0x113246ec5d50962) (w 0x1ec41f748ef8546 0x13c0f581e29207 0x10343d6490783f2 0x1024496c2e5123f)))) (q (q (q (w 0x9540d3879892ab 0x23061af88c092e3 0x10fe21188d1087d 0x77a4b9c05103f9) (w 0x15e229845100ae 0x11c24c5c1a502f1 0x15fa4c6c4530676 0x1cd4003800d0022)) (q (w 0x264618e844a931f 0x94a051c0a30251 0x85c3ca499381ae 0x265e0f5828a932b) (w 0x7de0fb824b0515 0x1c006801102fd 0x8242e349998812 0x267600881789337))) (q (q (w 0x116c22e87e50d69 0x26860ec8930933f 0xb4c16782db1211 0x268e06385049213) (w 0xa4414782ab1335 0xa260928288934b 0x85c487802504a5 0x26a6149828a934f)) (q (w 0x10924d5c8a70c8d 0x22524d6c40105e6 0x7c12a49af8a12 0xc2c26e49b18042) (w 0x134422430b861a 0x7fa4d9c28b0522 0x94a4d8c1a51362 0x69c12849b581b2))))) (q (q (q (q (w 0x9540d1899a936f 0x22b427349b984a6 0x9c32748ad8782 0x24f449f89989377) (w 0x99c1358998927b 0x26fe13984d8937b 0x182c00680110bf5 0x522fdc60b000e)) (q (w 0x1cb4008800d000e 0x9a40cd82549383 0x27160e588ca9387 0x271e008800702f5) (w 0x199a4e4c99911b9 0x1bf4008800d000e 0x273608686269397 0x135a4e7c1510f16))) (q (q (w 0xc7438449d18932 0x47c4e649d38df2 0x21ee18e887a939b 0x1cf24eac1c303f1) (w 0x1c33749d7897a 0x185a4ecc00d0022 0x187a4edc115023e 0x254c35449dd821e)) (q (w 0x1c6c4ec49df8d6a 0x44003856293b3 0x24aa4f0c729001a 0x74c4a1492b8022) (w 0x9740ae82c29287 0x27961a4847093c7 0x279e06880d502f5 0x8ec1b2875f02f1)))) (q (q (q (w 0x8dc1288253004a 0x21bc475475f8462 0xfbc248891493d3 0x102c26a49eb89ce) (w 0x2c10e49ed881e 0xb4416e861a93df 0x9c44e549f185a6 0x85c24649f384de)) (q (w 0x213e0c8884e93eb 0x25da4fbc6930785 0x15641f549f9834e 0x98e13183ea93f7) (w 0x15924fec1c30891 0x198a4ffc3d707aa 0xe9c44d46638922 0x226e23a8438874f))) (q (q (w 0x124e24984950b49 0x26ca24ac4cb07d9 0x234417444cb83ae 0x280641d88de9367) (w 0x280e282856b05dd 0x235644a88d5124d 0x11342ec84c91205 0x130c34f44c989ce)) (q (w 0x1e8a261c4c9098a 0xc4421e44c58406 0x67c4c4443d89b2 0x1a7e01a82e88993) (w 0x1e8e2ab87b1114d 0x22b63e887f51159 0x13ea481c07103fd 0xc04415498980ea)))))) (q (q (q (q (q (w 0xf41be808f002e 0xfbc1f884e70666 0x4cc0988151029e 0x147428587b10ba2) (w 0xf6414085470eda 0x23fa01ec29d021a 0x21f2047c11f079a 0x1c40fe413390de)) (q (w 0xcce24c84f68603 0xdf616182430501 0x26ca28ec0ad0439 0x22b2415c3f9093e) (w 0x47c09683cd023e 0xb5c2c183ac9367 0x9fc04b8540875b 0xd6c1a640978506))) (q (q (w 0x15bc2b2832305da 0xd6e061875c8647 0x238c128804f12d5 0x8c44ba4541834e) (w 0x8cc27a456f8f32 0x13c4b64583846e 0xccc18888f092d7 0x10f24b6c53513a2)) (q (w 0x22f221ec923094e 0x119441548bd837a 0x8b411982509057 0x25d60e781f89247) (w 0x28163a683cd0e29 0x95a482c1d71209 0x44003800d02f2 0xa42503c99b032e)))) (q (q (q (w 0x7f22e7c28d0b9e 0x72c0204a0980ee 0x28361af87069417 0x164c29287d113d5) (w 0x7fc02049eb8a46 0x28460fe8040941f 0x139a509c3cd0bd5 0xfe419d4a15879a)) (q (w 0x28661518624942f 0x259a50dca0b0515 0x43c434496783b2 0x287621a842490d3) (w 0x17fa50fc16b0bd9 0x7fa405c8311016 0x344e348318336 0x9bc26c49c7832e))) (q (q (w 0x21944cc4a21894e 0x4a2511c4990fd2 0x32512c011001a 0x281a513c7e1055a) (w 0x265a514c26904ca 0x1d7c27a4997855a 0x28a4129475f8552 0x21a61e788689453)) (q (w 0x24aa515c80f0e61 0x271c229492b8e62 0x5e41284a2d9332 0x28c6003800d145f) (w 0xb9417383e30f91 0x28ce1f388a68f93 0x225251ac31d0c6d 0x17d21f3c8a707ce))))) (q (q (q (q (w 0xe343cb4a139426 0x261e4c38654946f 0x28e62e389c70521 0xf6a51dc2f5073d) (w 0x4cc46743db8e16 0x271c51282908267 0x28fe29688ce947b 0x18c2511c5c71445)) (q (w 0x1082520c61d096e 0xa3a521c2d3059a 0x1940a241d183a2 0xc0028128948b) (w 0x28f62e38a3c948f 0x4ba0e8c2ab03a1 0x167a524c003000a 0x10e22cfc2b307be))) (q (q (w 0x292e26e85350372 0x28ba518c5c71461 0x12cc3814a2f82fa 0x28a610b8a28949b) (w 0x148c2a1854f06f9 0xacc4ae437d8a4a 0x8344c94a4f88ce 0xb1c31b4a5184ca)) (q (w 0x15240bd4a53858a 0x11522a4c28b0fc2 0x167c0e98467064e 0x6f40da842294ab) (w 0x28a623d8a2894af 0x18e252cc4290295 0xf0231cc4bd0976 0x1d021b4c3c306d2)))) (q (q (q (w 0x4c2b14a5b879a 0x11743804a5d801e 0x298612d850694bf 0xac615982b111a5) (w 0x298e32984b50c99 0x1c42532c1670c49 0x502533c747079a 0x15a534c2b703da)) (q (w 0x1e72535c45303ce 0x1e76244848b015a 0x29b6244851d0915 0x29be145848309e9) (w 0xcea538c1ef08a5 0xf3c43e47b98f72 0x47419083c494e7 0x29de3e184e294eb))) (q (q (w 0x3400884bb0acd 0x18ea53cc851000e 0x29f63288a7b8976 0x29fe25d84b90d65) (w 0x275e53f89d70d6d 0x29cc0ad8a3f0b19 0xf3c3db88ce947f 0x1c5425b86aa8f6f)) (q (w 0xe6c1c780fe9503 0x1b4c3c586549507 0x27262e389c8950b 0x2a1e35d84b70e99) (w 0x28c60cb80111461 0x224e06b88931325 0x18ea544c15b1109 0x12dc36846398c72)))))))) (q (q (q (q (q (q (q (w 0x24b44e34a8b8d46 0x2122496c999113e 0x4a2546c1910942 0x17e2547c28d0fc2) (w 0x1832548c16102d2 0x22d2549c5ff097a 0x1c33540cd819a 0x10e254ac011001a)) (q (w 0x10e60d1843513a2 0x57e0af815b0bed 0x57c2fc81650c2d 0x18141d5870482bf) (w 0x2a563868a94952f 0xfba54cc3ab0da1 0x99c34a47638ec6 0x207c0f583e89537))) (q (q (w 0x18541d5874c903f 0x2a6654c8600953b 0xfc454fc35f152d 0xfe43664aa187de) (w 0x1c1c52f84e89547 0x2a9e5098762954b 0x1c5a542ca850e2d 0x179a554c6d3023e)) (q (w 0xb8c1dc4aab823e 0x36406d817e955b 0x12cc25a873c955f 0x2ace25c87489563) (w 0x1ccc3a6803d0c61 0xf636886f10cfe 0x2ac65588ab30e7d 0x1c12559c40b0841)))) (q (q (q (w 0x12e43814a4d949a 0x1c4ce4ab58dfe 0x12220cbc00d032e 0x267624c85350726) (w 0x1b0a55bc4990f31 0x43c361494f929e 0x21b255dc61f1573 0x56c01e40cf819e)) (q (w 0x1d74313486d8c62 0x12d43944abd910a 0x1c3c25a87148e53 0x2b0625a8744957f) (w 0x20c043830f0071 0xc3e0f889e48073 0xac20e8c12703a1 0x10d406642b1855e))) (q (q (w 0x27960e88a54819b 0x118a0bbc1770925 0x103c4154463880a 0x20ae1358a4a8927) (w 0x10e21edc6d907b5 0x20542b7443984d6 0x5de20381768adf 0x10e2415c18d1055)) (q (w 0x56c4344439831a 0x1efe0b387be90d3 0x271a0adc15b0f6d 0x117438f47b783d6) (w 0x295616884889497 0x5f2561c19b0fc5 0x69c21f4ac5842a 0x7644848930958f))))) (q (q (q (q (w 0x69c40385409213 0x2b2e25a87409593 0xa0a566c9490c51 0xf43914acf8386) (w 0x2b460e781fc807b 0x1eec14088c30eb5 0x1c43c5475b8eda 0x2b560278aae95a7)) (q (w 0x186a1adc52d06b5 0x25e40fc4ad789d6 0x229c3de898092f3 0x26d256cc115079e) (w 0x8644da4adb842a 0x237e03b88de936b 0xe256ec17b1319 0x28ba56fc1fd03d2))) (q (q (w 0x2b864f8817f132a 0x157e1e6855f1429 0x2b8e12b80ad1225 0x243a572c35f12a1) (w 0x134512819b128e 0x16d414882a9055a 0x5ea4a3c21703ae 0x2896147828d042a)) (q (w 0x2b9e05c816b01f5 0x185a574c16b027d 0x190a575c16702c2 0x5843264aed82c2) (w 0x2bc60b0856095df 0x208a579caeb024a 0x1d6c2a74af5852e 0x14c02681fc95ef)))) (q (q (q (w 0x2bee0b780fc95f3 0x228a57ec2990985 0x8c444448a3815a 0x12d457e87409113) (w 0x296c3874afd8f12 0x123a57ec4b515fa 0x190a055c0a90156 0x2bca57fc64f1302)) (q (w 0xf82579caeb024e 0x5843254b0189d6 0x150c14c89b28c97 0xb0c3be82809607) (w 0x269a3bec5570a8e 0xa8c30f4b05932a 0x2c2605f8146960f 0x864585c371091d))) (q (q (w 0x224e1368892961b 0x134a587c30905e9 0xb343bf44d39566 0x3243074ab385b2) (w 0x16ae0e185aa9623 0x13960e189a909c9 0x23624d4c7d11065 0x16fe275861b0b7e)) (q (w 0x2b760bf818715b9 0x6540c782731029 0xb4400988da9627 0x260438b4b1585a6) (w 0xa0a58bc7470e0e 0x20843884b198eda 0x1fd458b83c11637 0x101c2bd4b1d8fa2)))))) (q (q (q (q (q (w 0x139c1bc836d044e 0x19aa04dc09b0af7 0x158400a866710f6 0xf0258fc0c301b6) (w 0x12d437f4b21823e 0x12d43874b238e0a 0x2c9e14c8820964b 0x18244e986970c8d)) (q (w 0x1be234bc6ad0e3e 0x58438f4aed95da 0x2cae0ae86089653 0x894122809302e9) (w 0x1434161875d0502 0x2a942ed85590a5a 0x1bec37b811f0532 0x1f0c41040938c86))) (q (q (w 0x191c14c88a502eb 0x896384871f13a6 0x1bee061858b0ef9 0x193a596c1610c89) (w 0x5d44c04b2f9652 0x2cc60ae85f682eb 0xc7408a829d13ed 0x27de0b4860e853b)) (q (w 0xfbc2ca87d1164d 0x2cce14c8b1a964f 0xd7c466c8cd0bb1 0x2bb40494b359666) (w 0x2542bd40938e0e 0x19dc3ae8b210532 0x1eec3e88b270c9e 0x164c2ca85590a5a)))) (q (q (q (w 0x20822bdc3ef0b3a 0x2cbc14c835f119a 0x1d122bdcb350af6 0x3243ab47818f02) (w 0x102448f475793c6 0x4b609688ac919b 0x247e16f82e107c1 0x18ea593c4bd0e81)) (q (w 0x5ea597c64d097a 0x2c0259bc0790432 0x2c0647b83f9068a 0x153c2a8876d0259) (w 0x21ec37d8980825b 0x1bee08f871f0fce 0x1a4e08f86931641 0x28ea56bc3f515ad))) (q (q (w 0x1aaa59cc005014a 0x12dc2f94b3b897a 0x198c2734b3d8bca 0x11d404946638502) (w 0x11741af8874967f 0x229a43ac64f0ca6 0x2d0658181610b2a 0x2cfc112857b10ea)) (q (w 0x52a43ac3c708ea 0x2cd42eb8509098e 0x1bdc59987150e22 0x131e1e388750e12) (w 0x12d438e8aef15f9 0x2d04329487584fa 0x2c0443a87230e0a 0x10243ac4c7078e))))) (q (q (q (q (w 0x16fc4688afd834e 0x1e4c54084b50e1e 0x131c43a87150e1a 0x2c7404d8280898f) (w 0x229c2ce85950a1a 0x58409688a70f56 0x11d433b864f023e 0x52c175885e8137)) (q (w 0x20742848951088a 0xd7c2e885d70fde 0x16fe18e882108ba 0xa6411280930136) (w 0x24e23a83c71602 0x175e37f84bd0d51 0x1bfe39d84bd0d69 0x26022dbc0a50b6d))) (q (q (w 0x21a3d5c45d14ee 0x18140b580ff0276 0x30c07185e906aa 0xfbc1f8825900e2) (w 0x1654490878d0eba 0x47c581812d0a4a 0x1be43218aed0532 0x105c577413b878e)) (q (w 0x20744538951088a 0xd7c2e888550fde 0x26c18e882108ba 0x9b44c9409b844a) (w 0x191c4538a910bd3 0x120c141811f0c72 0x1ec422a88d90386 0x17641a283390a1a)))) (q (q (q (w 0xe2c27383e10bb6 0xf9409d809b0922 0x26e1e384c70126 0x26c09dc9ed10ad) (w 0xa6448f8093098e 0x26e2a189b28127 0xd1c44348578a4a 0x1064244485f867e)) (q (w 0x12f42f2487589aa 0x1ec459688a6910f 0x1c245808b330bb2 0x26ce04986f7078e) (w 0x29a53bc1c308a9 0xd7c09d8b2d0922 0xa644d9891f0e12 0x24c37b84c7078e))) (q (q (w 0x5842dd88a48127 0x1d1c2ddc31d014f 0x1c94580865506be 0x24c38b8707078e) (w 0x2bbe2ee80409367 0x1041b385dd1475 0x2364590813b0906 0x1d1c3dd874d0d76)) (q (w 0x164c25a84bd0186 0xfc447f8317063a 0xd7c08f8161014e 0x1d0448f87250caa) (w 0x1c1c38b83c71366 0x1f4459940938126 0x26ce0ac8b3091b3 0x892394c7290e69))))))) (q (q (q (q (q (q (w 0x9741f542258af6 0x2c0c450457b8ab2 0xfaa450c64315da 0x228437b4b3184b2) (w 0x21fc32748a18df2 0x89611288a090ff 0x25e13f8243012d 0x1564286892114ee)) (q (w 0xfbc2c7859d080e 0xe8419c83450532 0x1bda203ca91078e 0xf1c11248a186be) (w 0x89604983a108ea 0x25c253bc31d1069 0x964020825312fa 0x1d5c09686ad1242))) (q (q (w 0x191c14c815d023e 0xf1c20387090c12 0x131c1db839708ea 0x157411284511602) (w 0xd1448f838f101e 0x4b6049838507c2 0x2292112cb3b0e1d 0x1954203c1611116)) (q (w 0x1c5c3838747063a 0x2c0456544c78e4a 0xe841e3874d098e 0x1952263c12d0126) (w 0x1eec38b8b17023e 0x18540b483ef0b26 0x222e1e383a1076e 0x10441881cf1459)))) (q (q (q (w 0x11543b78a8500e2 0x1d0425e86bb071e 0x1674296888b1602 0xedc30a816907de) (w 0xe8413e83c7098e 0x1ce448f855d0e4a 0xe141f08345025a 0x12d431840938126)) (q (w 0x1df4096c801052e 0x131e061875304fa 0x2b0439d458b8b16 0x26042c5887a8e73) (w 0x20064fb871e8b17 0x29043c08ad90fcd 0x25f625b86129117 0x18a432382970df5))) (q (q (w 0x1d1457a860e8df7 0x164c3dd89810c5a 0x56432349f79542 0x21fa0accaeb0c52) (w 0x1bec37c487f9642 0x28b657b82c28df7 0x2b1c12b82590906 0x35c4e181a711c6)) (q (w 0xa5c41186050082 0x276c38286250f96 0x120c3cf81f8950b 0x69c563899904ae) (w 0x10452880d71386 0x2a1444589f71583 0x276c04983c70df6 0x1ce42c58b228df7))))) (q (q (q (q (w 0xf1c4ed86fb14c6 0x16741ad839e8b17 0x47c44683ef06ce 0xd6c5608a9686b7) (w 0x2c8c3e588f105e2 0xf1c37c86fd0c86 0x95c24384268df7 0x104178839f034e)) (q (w 0x12d443d871d0186 0x1f9c38f864711e2 0x21ee1e3871b0e46 0x102c40783990841) (w 0x25fc2ad488d8812 0x17e42ac87ef04c2 0x229c560859d0b26 0x193c3ed831d06be))) (q (q (w 0x25fe20886490c6a 0x1e044fbc35f0b75 0x19dc3958858950b 0x229403a8377012a) (w 0x23fc3c58b211302 0x164c1af852d0f76 0x2a145608aa10b3a 0xbc44bf811f06b6)) (q (w 0xf1c44688f105ee 0x29a04ac6fb10f6 0x27dc39c435b86be 0x1bec43d809514c6) (w 0x25604983c70b16 0xdde05c80d101f9 0x57438e8ac10c11 0x1c8c3f38647096a)))) (q (q (q (w 0x2b0454287da8cef 0x21660b08a628e57 0x2bb433b8a910e56 0x25604983c7012a) (w 0x181c5408ac11649 0x1c5431382971046 0x1ff402046778e12 0x1504546827a8e57)) (q (w 0x181c41182930082 0xbc439584371582 0x23c454084b50e1e 0x1c3438a87090cee) (w 0x25604983c7012a 0xf8a096c27d0259 0x23dc1fc83450b46 0x25fe049877910f7))) (q (q (w 0x6e44ec88910fcd 0xbc423388d10eca 0x1de404988f707f2 0x1c6c391897f11e2) (w 0x14523bcc0950126 0xd7c321451585be 0x23fc3d884c69123 0x298c4e6835f114e)) (q (w 0x24c1e3887b1646 0x2c8444a86f6898f 0x164c2cb87bb0a12 0x171c11781011542) (w 0x10a418983670736 0x21cc24581b91276 0x119c27688d10eca 0xfe401382f108b6)))))) (q (q (q (q (q (w 0xf7417483c711ee 0x1de426383df119a 0x23fa4bfc093012a 0x27de08f80c306be) (w 0x13d40e784a11331 0x2662542c7ad08aa 0x13b4244848d041a 0x20c4542ca8508ce)) (q (w 0xa4c020807106ce 0x1eec3be878d1642 0x164c3d883170a5a 0xd7c45380a70b3a) (w 0x1d4c531811f13ee 0x131c1ef83c70df6 0x25fc04980950ef2 0x2bc237dc97f157e))) (q (q (w 0x1e3c536497f80ee 0xfe456084ed0f3a 0x2a4401a885911ee 0xf7446682e90ef2) (w 0x5543b8815907be 0x24c13e80950df6 0x1bee56c864e812b 0x9b43bcc4bd0d59)) (q (w 0x1c74323815d0c12 0x276c14b8a2c8f1f 0x21660ac87090c52 0x16de1cd85b70f51) (w 0x1e7c4fbc1f90081 0x23d411982b5145b 0x106c20c839f0702 0x21d41cf4a978f3a)))) (q (q (q (w 0x217c485841290eb 0xe041f188f50526 0x2a5c136816d10ea 0x126426a83c710b2) (w 0x9f429a85b704b2 0x126428a813b02b2 0x8ac51685c68827 0x1004245879d0496)) (q (w 0x9f420988f10866 0x135429a886513da 0x104e04980950932 0x126428a887b0275) (w 0x1c456889d88f3b 0x1ab43c584770082 0x2c842c684bd0a5a 0x2166384871d0c8e))) (q (q (w 0x18e459089590bad 0xa4c22d88b890bf 0x156428482c3112a 0x1bdc453859d0b2e) (w 0x964432885910be 0x126426a84290a6a 0x2a443c7485986ce 0x288c510847710b2)) (q (w 0x10cc184839f149e 0x104c3ce83df11e2 0x27b426a88650b6e 0xf1c04a84990a6a) (w 0xa0204ac09304fa 0x23b42ad441393b6 0x25440918121124e 0x193c57f84b5063a))))) (q (q (q (w 0x21fc16486530c6a 0x1ec43be42c986be 0x12d4395871c8f1f 0x112a3cec7230fce) (w 0x14bc27f83f702e6 0x642b481230242 0x1d3c2ad8981058a 0x164c3f787bb103a)) (q (w 0xc741af887907da 0x1d4c3c087cb0822 0x48e3958b228243 0x1c3c02087fd1501) (w 0x131c3b043f7896a 0x564049858b10f6 0x131e04983c70cee 0x1ce227fc3110f39))) (q (w 0x47c4c080410ffa 0x11d409081230592 0x1eec3f7831105ee 0xe8454883ef0b26) (w 0x23c41ef876709fe 0xe541c7880f098e 0x4861e38093012a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(19,133606435250206),(28,50780788066544879878111366),(30,623996740063539188493866762271),(32,174),(37,138551150198940),(39,11745411211),(43,8707921672960638042284),(54,544755278406032920444406988938),(62,10551785325185745502233),(71,309514329630138465305336471574),(73,1135040711592788027),(74,1094496219983003707),(75,94904883147790148037976106),(76,282281160255261593010564563010),(77,1032515439619671655611281924127),(78,127242468005662085500534803),(79,8117414157133615882380),(81,85772310077578),(83,29319845736435871566487583),(85,133605830647955),(88,69289822828910869351608530264234631194),(102,136904701657257),(103,828762948898070675),(105,828762948495417479),(117,1094478076094898330),(144,74962366987690653533298747),(149,12483526811),(150,1117019161894559803),(153,264946977058585738679398146062),(157,1121530463070650568),(165,13577366647034503503951),(171,58639839069350577686372486),(172,1277985),(173,3579078221848289452046),(175,85772108308513),(186,37782879880570134352855066),(187,563016481727365219),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(193,3911160132179350274058),(194,873791246241448070),(195,873793445264703622),(196,873797843311214726),(203,1026919682631073959),(206,96218610016391),(214,819750800968704134),(215,1035927981531660455),(216,1035923583082487942),(217,1035927981128999046),(226,1504253408134668358),(227,2435231450148756340742),(228,163834346430474),(232,102815948316811),(234,134704335896755),(239,837765199746654346),(240,8633918497494601515146),(241,1053944578930204810),(242,1053944579064422538),(251,56826413437437686706421902),(259,11289920813158069854226),(270,837769598330101906),(271,8929070911221921120426),(272,1089973376486105234),(274,15436529754),(275,14020966716625668972576),(287,16242262243),(303,1121529911972421813),(304,1441184319908610073),(305,1441218407722090521),(315,136351858475160),(316,2974017),(324,6936818042713054355603),(333,1842040973782655010),(334,309517351981630540618521722909),(344,1139514620849135674),(348,9298212923638247186507),(349,1103483076057931942),(362,623996742166823858302160109778),(363,14499591248083033849922),(375,1468229558448218118),(378,126457260597382),(383,1058456975657246874),(384,11745443855),(385,124523196739434889154707464),(386,127007620407462),(387,1094503917571219657),(389,136903225057464),(391,16913375373),(399,139104597278893),(401,4549806655356813774617112663118893514687528970),(403,13691871370),(404,15705137290),(408,9187577560622870315190),(409,1139547611231649980),(413,129207784546474),(417,51989713904173907562283144),(429,29319845736435321810673695),(433,1712272),(434,134702725243019),(436,57491443542417847953778846112267059206),(438,1522279351851835410),(441,133055135768722),(442,98832748210268439733944326),(443,7969714102104837218440),(446,10588701346726209126426),(447,133605831155925),(452,455616342022563348727372857480),(456,6383294111765278867592),(467,12987052816778052313120),(470,297135835857880420980431011864),(478,76473745663678468708729019),(493,37480131907821365445066780),(498,16913244316),(499,3984965147614998290464),(500,1094504467595583690),(501,1441205211099496473),(507,1117020264225251418),(509,8375664078813198925959),(510,16242229475),(511,134706416558269),(512,15705358563),(515,29319845736440269612998687),(521,11585257889863274291250),(535,1589821252104175642),(536,1621361843598311496),(540,9335174024610325127337),(541,136355080093864),(542,76473745605103084304244904),(543,1117019716348870822),(545,8458074324795364698291946002014234),(550,4612208486565724749856),(555,9335174031210683580598),(556,7969822195093433688199),(561,37480722275694266527842370),(566,138554371817644),(567,130307833036971),(568,138554371571884),(571,1121529912375042229),(573,8966176069101918019757),(585,626471715551038917278556504230),(586,7708187196958688130282974519984208),(587,13724918087124272185396),(596,626472924144776597936163848386),(597,9150688575525389566132),(598,16912711773),(599,1135041812513849524),(600,1135043461982617780),(607,1819520227806593078),(609,4612231007314788188192),(610,54104042550654686162403359),(611,9150679556778443898939),(612,1121523315976298665),(613,842270998598623371),(617,1117019716349272262),(626,114854852747382799903588395),(629,133605831188693),(637,14351864145614343323654),(638,1860046026913366058),(639,1117012018090000480),(640,213311967100962),(641,14942159955973048975366),(642,15089733908562725388294),(643,224856839192610),(644,3481969),(645,3514655),(646,3547451),(647,37782879880570134554337340),(648,3350793),(649,128108541313191),(650,14832705692),(651,3449113),(652,3547417),(654,950361788171845811),(655,3547421),(656,3187015),(657,3383583),(661,136905573728409),(662,3547423),(664,1630361895557636173),(665,222108060123170),(666,1139547611231617208),(667,129758144094347),(669,571997214079711165617330774162),(671,3547447),(672,1040438178900009135),(673,3416379),(674,1418692713071067178),(676,58639839069355527435075730),(677,3350845),(678,80273610948709),(684,3547457),(685,100957333674368742474727496),(686,1026942225639629000),(687,37783211944481459865616416),(688,80273610948638),(689,1035908187906162790),(690,15052993570294320398402),(691,1089951383434608754),(694,702641815480746012),(695,76171514204267911373545639),(696,3984965138268276998214),(698,3481935),(699,3514703),(701,1950111968992354329),(703,1116972981198831736),(704,15975290227836303171606),(705,139104060121269),(706,2842945),(707,136905506963669),(711,37783211944482009621430304),(712,136355885326525),(716,1099011914909311159),(717,1562793056464879630),(719,139101979648157),(720,9298217483319410770059),(721,139104530219221),(722,4206317070949995151394),(725,1860080661596823626),(726,3416427),(727,32342381650910976496230442),(730,1094478076094898346),(731,9335174031207394910359),(733,264948488252807814700314615839),(734,3579064710502537543712),(735,571966081029748775686446374972),(736,1139544311555596466),(739,1026919683100868776),(740,1441184320109936669),(741,73450729886136376067539078),(742,1053937981860438171),(743,9298001285247925452954),(745,1139547611231781084),(746,133605831123122),(747,15436529742),(750,100617260753031),(753,1094477525197996179),(756,136901480038553),(765,810742502202212376),(766,1099011913835520147),(780,1508723469435748366),(781,9298276039463033012434),(795,23879015370781403396653070),(796,15772074014),(805,15368724513),(811,1121530463137759433),(812,109962371203209),(814,819735405792378934),(816,837749804301860922),(817,7708093149182888012823166202634266),(819,80273610948686),(821,80273610948698),(823,80273610948704),(824,1139544861848600780),(826,1292583126337929242),(828,128104850071694),(830,104576695564619044209549341),(832,3984965147614729855008),(834,1135006073687965820),(836,133055471313042),(838,1121523315305160857),(839,73449401725068866288173190),(841,27808651527886044909617183),(842,1139547609419415733),(843,579410950118593028835812794400),(844,2974031),(845,76171514204269013099806900),(847,68916594056362102688456841),(848,1630397080600928354),(881,76171477315273469722001586),(890,1134987379708313724),(893,579385258194346861633718173725),(895,128658296979562),(916,16644882661),(917,127558852591799),(924,136355147202666),(935,1504255607157899334),(936,1026942225639678146),(937,16644882614),(938,2629919),(939,2213857004418918203417),(940,1117019161626460249),(941,8377239354492949303023205873852442),(942,10551947470165694996502),(943,9335115457474271305909),(944,16644882528),(945,106394622395774242019573792),(946,1094503917638443206),(947,1026940025743884441),(948,1585320401054597151),(949,2892063),(950,3383611),(951,1121529911972389045),(952,1179681),(953,37782916796576828322414617),(954,824256599686439062),(955,9150625517433354084552),(956,12214657120),(957,15839617219),(958,129361814882669232803545114),(959,9150625517433353994438),(960,136355146809450),(961,96218408665131),(962,4787213233618450788608549353701516),(963,16644882576),(964,136354878406714),(965,10551947470165694996494),(966,10551974509357457203214),(967,106694455764894935777804314),(968,8965991420966902775942),(969,129207850967130),(970,9298276039463032791218),(971,116560246309013),(972,1121530463070388391),(973,10551974489564368805902),(975,139104596893867),(976,1445688469694529562),(977,1445708812874539040),(978,1044962122311065775),(979,136904768422041),(980,1139547611231568050),(981,37783211989518006096617498),(982,129758144512204),(983,57128644878783260614418486),(984,3514721),(985,100062068351030),(986,1445708812874547232),(987,1067478468093370536),(988,601709891823448838970495361158),(989,3383643),(990,2892123),(991,563003285641297949),(992,1292566082363932698),(993,3121499),(994,30226244885683271100694562),(995,127005875364010),(996,16980418716),(997,16644489294),(998,96218878427275),(999,1040432131183337622),(1000,3416445),(1001,9187573042176412975271),(1002,119309226213433),(1003,14315123807345938333762),(1004,16980418748),(1005,16644489246),(1006,133606032556210),(1007,16309330098),(1008,103366643826827),(1009,129205167055014),(1010,1062978718233223343),(1011,16644489312),(1012,1139547611231699122),(1013,1094504467595583658),(1014,127005875363982),(1015,3383631),(1016,3579064710502537232398),(1017,1589814654229069838),(1018,3416411),(1019,1094503917571162290),(1020,1139547611231748312),(1021,2744607),(1022,1044962120432017583),(1023,138548934582331),(1024,128653061865505),(1025,1089973374874959933),(1026,616559426170551027394830532640),(1027,15503745190),(1028,842273747780214938),(1029,136351656902713),(1030,85768349671451),(1031,16309330130),(1032,102816082411659),(1033,9334975834338937225364),(1034,16711983288),(1035,1099011912359174291),(1036,129206173802669),(1037,138554371612844),(1038,3383659),(1039,1094503917571096749),(1040,1711436585058926652),(1041,544988887400284185),(1042,102816753819802),(1043,102816082665614),(1044,2213875032012842336282),(1045,9335174016363987919017),(1046,30225580694789332557447174),(1047,4612208495364770857040),(1048,100617059377294),(1049,1711436585663029340),(1050,1630371791766306890),(1051,129207784136843),(1052,1711436585662906397),(1053,129207784038539),(1054,109413152178311),(1055,129205167054990),(1056,3481963),(1057,139104060407989),(1058,103915594293390),(1059,139102985756733),(1060,1139544861848338604),(1061,123615100291544634567647238),(1062,122407096840658888262115334),(1063,136351858401432),(1064,819754099772031030),(1065,1139539913106366621),(1066,106696891032385978261798992),(1067,710651029405472784137509625887),(1069,1094477526070509718),(1070,1094477526070542490),(1072,1094477526070411307),(1073,136905573867689),(1074,136905573990569),(1075,96218408689799),(1076,3579078226246335963158),(1077,1094498968359362743),(1078,623996740063539188497021026335),(1079,2842911),(1080,1058449279075868826),(1081,1099011915513651410),(1083,1441220603993653277),(1085,76473524266718038999974044),(1086,104576031414278396255133725),(1088,134702725243050),(1089,1292586425275514912),(1090,10551803340134145040406),(1091,12214992999),(1092,139102986346675),(1093,614088988361313526561913659424),(1094,16309346533),(1095,29319698112917294823981078),(1096,6510223390),(1097,75263602219314245438480520),(1098,1657384043480358991),(1099,11745288327),(1100,29319845736440270149992480),(1101,6863017558368784269427),(1102,1585320401054588960),(1103,129207784259722),(1104,6510297169),(1105,116010826260627),(1106,12765561280205473407007),(1107,1585320401323024416),(1108,1418687215110324256),(1109,1094478076094660755),(1110,1032515441575152628765896966170),(1111,8929066404873044705419),(1112,184175446261840),(1113,1121529913046163637),(1114,1121523315976634537),(1115,127005338452137),(1117,29319698112943135964528654),(1118,1040455771153162409),(1119,1121523315976364201),(1120,32342344752917579980914720),(1121,134156726722611),(1122,5030639290387072949238621306814614),(1123,1288108110657085466),(1124,136904701657289),(1125,103366643761299),(1126,15772459212),(1127,10551947455322220896270),(1128,127008761258150),(1129,837768498281513018),(1130,911224822890965289202233237518),(1131,1139544860908806301),(1132,15385638468512222232635),(1133,8966135548799832473746),(1134,9298276039463032750258),(1135,129204361502859),(1136,873794546387083410),(1137,1040432681274695830),(1138,8523413684433464967302),(1139,8523413686082732408966),(1140,136903694131257),(1141,12765709898993713274909),(1143,4612208486565456117789),(1144,9335079443521531822237),(1145,76473265980758765432438941),(1146,1139544860371943580),(1147,8966180598543021744322),(1148,9298217483319410770074),(1149,127008761045127),(1150,9335174031210079281335),(1151,29319845686869884500394006),(1152,1139544311555645621),(1153,11745411087),(1154,846779546028187787),(1155,1067481767030939814),(1156,1135036311331627183),(1157,9664471121),(1158,1094478076094898315),(1159,1094477526137757862),(1160,15772115115),(1161,8929061901822569136274),(1162,136905573728345),(1163,1121521666105114818),(1164,12987070831177165439005),(1165,940931153109909574209830871072),(1166,1139539913106604205),(1167,16913244361),(1168,1441220604195176480),(1169,103916131229862),(1170,1139547609687875765),(1171,1504255607157899278),(1172,102816619479187),(1173,1089970077414260850),(1174,1058444880022667402),(1175,1026919682832433320),(1176,873801694353678506),(1177,873801694353678509),(1178,6936818043812901617694),(1179,98967590600734),(1180,102816283992218),(1181,136351858450599),(1182,8375664084311025746090),(1183,101716571013289),(1184,76473487157030168680571050),(1185,1139539913509134509),(1186,1139539913509036205),(1187,626471110534501579180253347979),(1188,9150287705671201398812),(1189,1116976276981891161),(1190,833266548525547670),(1191,102265051127866),(1192,12322906976431257542726),(1193,12322906976431257542670),(1194,1925349),(1195,1855536378965254176),(1196,1562802403186171936),(1197,29319845736436971413438490),(1198,1139547611231781052),(1199,101716571005070),(1200,1058470169796796554),(1201,1058470170803527855),(1202,128651249950750),(1203,8670811983992216232071),(1204,15906709713),(1205,873799495061987494),(1206,626472924476817976968210743453),(1207,76473265980763713637466300),(1208,9187577528183787217046),(1209,111612175663243),(1210,129204361732262),(1211,130303873360038),(1212,1053944579131539622),(1213,1053944579802652841),(1214,136349642842136),(1215,52895891710510119625957409),(1216,12765628834750780792858),(1217,1139544860908757149),(1218,136355079987368),(1219,138544975421470),(1220,963141229284086599958348816394),(1221,7158160955549590634634),(1222,1135036313881641130),(1223,1116991675178483832),(1224,13355924648408021327914),(1225,101167352135833),(1226,76171477315281164759933111),(1227,1139541010403442861),(1228,124806650757288),(1229,8412557571359201657000),(1230,9335174031210079256727),(1231,61057653792573688533327926),(1232,1058452577677959343),(1233,1012654900665982928595003260938),(1234,68915671624569631903293594),(1235,1094477526137757831),(1236,1878069771875737692),(1237,1585317651671154718),(1238,1053969871388590215),(1239,1914089222240477263),(1240,101167352111239),(1241,85772107784223),(1242,133603012305043),(1243,1040432681274720431),(1244,69823878640316744065187990),(1245,133606165790750),(1246,1121521114201645228),(1247,75264635254996223537774744),(1248,1053941280395296874),(1249,824254950418882710),(1250,846779546028318867),(1251,1026919682631098536),(1252,76171477315282263801692328),(1253,98967590600782),(1254,85765866643483),(1255,10552240204141474078734),(1256,1139547611231748280),(1257,7181434955),(1258,11745411115),(1259,16242229430),(1260,98967590600800),(1261,85768014356507),(1262,6862891406993494630427),(1263,100953939833753197487767566),(1264,1035926881885814886),(1265,1441184869798633497),(1266,1139539910891774109),(1267,873792346222944394),(1268,10588994098295986184221),(1269,710652844971044110869247524896),(1270,16711983320),(1271,837769598330101899),(1272,138555110088899),(1273,1121498023584800846),(1274,1099011913835569335),(1275,1392806),(1276,1067480117562171565),(1277,1950111968992362521),(1278,1630397080600928330),(1279,123315045737123898500644930),(1280,129207784300683),(1281,252561531298705554139634548742),(1282,1135043453593067613),(1283,68915671624575129729958038),(1284,96218677125259),(1285,12550774955),(1286,138546787393617),(1287,1360014),(1288,1392782),(1289,138548129570909),(1290,14020088509750865256508),(1291,1094503917571121322),(1292,85770296213565),(1293,103366643826861),(1294,1121523314097201318),(1295,88521223381088),(1296,1139547609419391129),(1297,626472924476817989062301679784),(1298,58639839069354975732777094),(1299,76472970648195005167239307),(1300,601709891897159250223108923542),(1301,15369650290),(1303,7158165463545855164550),(1304,8412544060560386654376),(1305,1661881594988322848),(1306,264946674384368444856428871694),(1307,134702188167317),(1308,8412557569709464420506),(1309,8486475166888049688710),(1310,8412557569709464420508),(1311,32342344752912628957028366),(1312,136351656935452),(1313,15571148995),(1314,66497856833787026402918545),(1315,10470252679),(1316,12483518599),(1317,128651249950816),(1318,16644980814),(1319,9335174031210683146397),(1320,133602945179801),(1321,2914887322415409610766),(1322,134156727894211),(1323,127008761127081),(1324,13577853045690065494095),(1325,9298194897145512566875),(1326,126456924520550),(1327,128651249950798),(1328,1842027227001577506),(1329,16644882462),(1330,85768417165345),(1331,1135035756072149085),(1332,5111711970866114490478215791067284),(1333,8707921672960839467182),(1334,9003105606937009897652),(1335,76473524271219437389439146),(1336,1058470169930997930),(1337,104576031436796394391986205),(1338,12765628834200420605963),(1339,13356005718149586182223),(1340,8929251052458102587560),(1341,12214755358),(1342,16241836062),(1343,15436529779),(1344,16644489306),(1345,950360687183601812),(1346,344406135391275181676213954750111183921320),(1347,138555109589116),(1348,10551974491763392094230),(1349,136351925583930),(1350,1139544312092524725),(1351,846779546229506194),(1352,10201341985),(1353,126456052252696),(1354,98967590600794),(1355,2821376423584265408744178364979396657401790614),(1356,9150422813660022513722),(1357,1139547609419407541),(1358,9298275989428407902297),(1359,1116976276981882961),(1360,12987624804168506245152),(1361,8966158076143817539642),(1362,14020660531774391697468),(1363,106394770402076797124223008),(1364,1135009369000501275),(1365,837748701635272731),(1366,1117012018358452376),(1367,124806851911818),(1368,16644980966),(1369,1117019716483563715),(1370,16242229326),(1371,9335174031210347692199),(1372,837701418608730139),(1373,837755296490446875),(1374,10552240204141474078742),(1375,16644882522),(1376,9335169527610787422361),(1377,1058448729051619497),(1378,7158178974346951868550),(1379,9150625516330956480680),(1380,127005942538415),(1381,138553901154425),(1382,1116978479696125980),(1383,1414224295265525786),(1384,129204361732238),(1385,10552181674940316254239),(1386,1022417732472455319),(1387,9298276039462697451619),(1389,102816686727315),(1390,9298217465724473000070),(1391,433331305990408097205903802502),(1392,623996742166607659126263726214),(1393,8929174493463661822102),(1394,12322906979730530623558),(1395,55616380669045303061651592),(1396,56825306493165181198278796),(1397,10469777441),(1399,12282380423),(1400,657601420891791393),(1401,842258351462817825),(1404,11745321099),(1405,65287750332474189107298440),(1406,15503646887),(1407,12766200791903456444442),(1408,9298253517067185266882),(1409,126039482375448200147853343),(1410,76171477315281164759916679),(1411,837755300986986554),(1412,4462655056206179551408873255616652),(1413,133605830836371),(1414,133605830877331),(1415,128108541304966),(1416,8633760831917237985303),(1417,136904567079064),(1418,133603750527158),(1419,12766281934764289785882),(1420,1860019635412615194),(1421,14020579407057715413052),(1422,126039814907731136920125466),(1423,579411252313379649615890440224),(1424,12765561280206010277919),(1425,16644882510),(1426,15436030042),(1427,138553901154359),(1428,128649974259743),(1429,83569326432287),(1430,6510297121),(1431,15436529694),(1432,1441253592094179353),(1433,14020579407057715413051),(1435,4929105909737559610537468450955402),(1436,8486475166888049926291),(1437,12214657114),(1438,16644489360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10441882931509 0x47c18b80710efa 0x298c3a984070f1a 0x1ec42968121060e) (w 0x13fc54883ef0b3a 0xe5c1ca83a1078e 0x131c1ef876711e2 0x2541c7880f0126)) (q (w 0x4841fb87148243 0x203c26388f10622 0x254049838f072a 0x80c1c7848c8243) (w 0x26042c6850d0502 0x1be438f8629022a 0xd7c53241238932 0xf02164c3ef07da))) (q (q (w 0x14344ed84131186 0xc1e2c987bb0b3a 0x48c1d083118592 0x12641c288f50526) (w 0xf1c04980950242 0x10044ce89708247 0x97435580410a82 0x16742ac83eb04b2)) (q (w 0xa4c1d083c707de 0x24c24c838511ea 0xedc303862702ca 0x25409081230e12) (w 0xefc4fd858c8247 0xd9c12c831d0526 0x2054396860b0fb2 0x1c6c38686fd101e)))) (q (q (q (w 0x24c1e3812311e2 0x25409083b3076e 0xbb421683028247 0x141c072856506ba) (w 0x4c405a80b70586 0x58c3ad854f0a36 0x1824314871d022a 0x1c6436e866d0df2)) (q (w 0xa4c1db84990742 0xa4c24c83a10622 0x1aac49182b4816b 0x96412e8819156e) (w 0xb242ce855907d6 0x181c14983a104fa 0xce405a8709076e 0xe1447a83e30656))) (q (q (w 0x24c091887b0932 0x2d604a8121078e 0x2d41ef88cd11e1 0x25409083b30246) (w 0xb741f040938126 0xe84203409585b6 0x245788b1f073e 0x4c00782cd05a2)) (q (w 0x1bac18e86df0c82 0x13b422886d70db6 0xb3c58a8489012a 0x9f404982d305a2) (w 0x58c30b4093878e 0x1c1a05ac9b30bf2 0x21f432a40b79432 0x39638386330e8e))))) (q (q (q (q (w 0x190a08acb270d75 0x193a090c62511d6 0x48418e862d11d6 0x233c3214121877e) (w 0x297c27141238c4a 0x8440e585c682c7 0xbb6482868e8593 0xa32181c01b03fd)) (q (w 0x24f2164c28f0592 0x2654570884f03ae 0x95c48780d901ae 0xc4610b81a70bba) (w 0x12321f6c1a910cd 0x13c143817b06e2 0x7821fbc19f116e 0x36c42d41e18f22))) (q (q (w 0x4940bd44138356 0x10b62da80eb00a6 0x138a263c7790e39 0x21042e88a7702ee) (w 0xc741df85890f76 0x12540a5417788ba 0x20743d885b90ba2 0x12561af845d0b62)) (q (w 0x1b1424a8ad714ed 0x1b4c368817706ce 0x10441e386c10d9a 0x1256092817e82ef) (w 0x272227fc90505da 0xa9c155859107ee 0x2cf444683ed09fe 0x186a0bbc1770622)))) (q (q (q (w 0x22340bb84eb0eee 0x1e0418e87f082ef 0x247c0bb804087ef 0x216a0bbc09307ca) (w 0x27d40d1851b8736 0x1ec416088a68a5f 0x169441a42c18b62 0xc742df82a10582)) (q (w 0x1b3436386d30d8a 0xa86208865f0d82 0x15a6296890302a5 0x10d410081cb1331) (w 0x6a41cf8425003e 0x2bc0bf401f85e6 0x120c49f839d03ae 0x10d443284dd084a))) (q (q (w 0x4f41558999033e 0x97c00f84ff026e 0x1c0452f8446803f 0x2004453413d8e0e) (w 0x164c09e85af0e3e 0x16243dd826f1082 0x70c0e583c11332 0xfd4146828b020e)) (q (w 0xa9c15589988403 0x120443284d90402 0xf1c00f8367090e 0x8060e581f2803f) (w 0x6a44d684351332 0x67c50e444789fe 0x2664155844689ff 0xd141a3825f09fe)))))) (q (q (q (q (q (w 0x7c48b838f072a 0xf1c23a82a10812 0x4940bd828a803f 0xbb648282ed0f22) (w 0x4dc15584c91471 0xf8417288fb05da 0xa8400f84eb1166 0x5dc0498475078e)) (q (w 0x49c24a401f87ca 0x7e00f804082ef 0x942150ca4b0e49 0xd1e10b89bd0346) (w 0x2a020e8c1d10019 0xc4636186910622 0x10a444a8b2d1465 0xbb417981a9084a))) (q (q (w 0x7e41fa86a0888f 0x17440cf84c9103a 0xa9c1558b1b152a 0x1c4422e84470526) (w 0x1b0c18887090d22 0xf1c00f86f70e2e 0x1d4a00fc3e50126 0x10043c482ed160a)) (q (w 0xc4604983e5003e 0x1644223c5990ea5 0xc4402044958802 0x24c00f8789092a) (w 0x125625e86a28623 0x20743a7841714ed 0x58445385930fde 0x1b3418e83c70c7a)))) (q (q (q (w 0x1b2c36286d30d82 0x16960eb817a8b17 0x41c2e885ab051d 0x117418e87ab09c6) (w 0x24fc3e981f88b57 0x112424781c30b8e 0x1744287881d06ce 0x16ac27182930556)) (q (w 0x1004459831d08ba 0x174609d84910dfe 0x1f54323815d0899 0x182c548855e8c17) (w 0x2a4c24885ab0526 0xedc1c786ff0912 0x247c08a85d10742 0x13ac1f085d705ca))) (q (q (w 0xc44049858b0802 0xc461e383e5003e 0x102275c9a90b29 0x169414843118622) (w 0x85c2ee842d026e 0xc445868041026f 0x100404983e50b16 0x2c3409b4291803e)) (q (w 0x1b0c38783e51676 0x7c20080930522 0x1e2200fc2910d22 0x4de049801f1602) (w 0xb0c148c2931261 0xd1419c87e48623 0xe2c4fa875287cb 0x2c041f283e10702))))) (q (q (q (q (w 0x4de0208137003e 0xb9617282e707c1 0xb9e1c0838b13e9 0x10224ac4950d95) (w 0x21944df458b87ca 0xe061c0838b04be 0xf8448b838b0275 0x162c172c2e5123e)) (q (w 0x2c0409b8093092a 0x694517438b803e 0x26f455789b504aa 0x115402081cf03b6) (w 0xb941a2833908a2 0xe2c00f8b01026e 0x4de4ac8a72803f 0x12f436542e58c7a))) (q (q (w 0x1674149857a8717 0xedc1f788f50c02 0x59c1e383a1070a 0x2a5a2bdc6c50c3e) (w 0x15ec29a84d50b6e 0x195a2bdc4990d46 0x15ec1ef88f1122e 0x7c54584990716)) (q (w 0xe2e04986a30d92 0x1c522bdc04f0f21 0x4dc3ed45a5896e 0x16943f387811482) (w 0x4de1e381590f96 0x1eec2d2c87d0c75 0x1ad40b388a70b26 0x1aac354861d0d5a)))) (q (q (q (w 0x7a09bc3c7026e 0x4dc3a985ab90f6 0x1c8c0b08652826f 0x1ab40b0863a8ba3) (w 0x18ce2e884b70c17 0x1c0e5897714dd 0x23ec4d68437151a 0xabc3ec82ed0352)) (q (w 0x1f6447887530082 0x7c1c58137055e 0x2a445958646886f 0x10415789a08caf) (w 0x7c09b838b086e 0xce41a28450826f 0x160a21bc5a307c6 0xe022c1c901089e))) (q (q (w 0x13fc0204381870a 0xe3c1ca84890802 0xaa41568a3d10ca 0x1f2424c838111ea) (w 0x19de15689328703 0x28840208865147a 0xe2c3e48381076e 0xe0600f81370932)) (q (w 0x2194347c38f0f51 0xce422a8a3d050e 0xf8c27882a9055a 0x4ea278c49911ea) (w 0x102428a84f1070a 0xe2c1c085ab08ae 0xe0600f81370932 0xabc23789310081))))))) (q (q (q (q (q (q (w 0x113c49e804088df 0x25b4237845708ce 0xef415787d907be 0x4dc1c083df07ba) (w 0x1b3209bc01f0716 0x187c0b386c105ca 0x24c36183c70d8a 0x1cc03a83748703)) (q (w 0x249c2ad8981077e 0x164c25a87ef0f76 0x18f40b0835f114e 0xc7436886bd0cbe) (w 0x23c417b86c50d9a 0x1b2436186c10702 0xdd600f8093078e 0xe0618e859b077d))) (q (q (w 0x216c1ce8aaf0efd 0x14ba1c5c1a7128e 0x85c3f08a2709de 0xf7610b88c4877b) (w 0x7841ee80d90251 0x2b041c5875f077a 0xd1428a87c90826 0x4a20f0c2e707c6)) (q (w 0x16642c880eb121a 0x7c0f08401161a 0x10b20f0c13706ea 0x85c0f082af15de) (w 0x78609b801f06ea 0x78400f887b0f11 0x10a434043758126 0x2b043b2845b1532)))) (q (q (q (w 0x4dc00f82f111ee 0x1e2404986c50d82 0x18f40b0837511e2 0x7c04986c90d8a) (w 0xab423d437583c2 0x216c0d085ca8717 0x1d7c0ee8a3d155e 0xd1419c83e508aa)) (q (w 0x1f2421b887b07c6 0x7c09b838b05ce 0x6842c1827a85cf 0x36c4d3885b1452) (w 0xabc466842d0b6a 0x7841ba82e707be 0xe7a0f0c137003e 0xb9436042e78772))) (q (q (w 0xd9c038838085cb 0x7c41cf808506be 0xc24189830d12ba 0x135415885b71446) (w 0x245c431853508ee 0xb9430f83df11e2 0x1b1431e81610bce 0x126409b83c70d9a)) (q (w 0x1b0c364801f03c2 0x234a158c0930d82 0x23c448b886308ee 0x1b2424c83df149e) (w 0x20643b782b485cb 0xe142ae838f11ea 0xb9428a887b0276 0x4dc04986c90562))))) (q (q (q (q (w 0xac600f81e10932 0xaa415683471331 0x23f4209817f121a 0xad624c89f506e2) (w 0x26f429a839304a5 0x27d415a84010716 0xac424c88fd042e 0x7e00f813703c2)) (q (w 0x4c43584b70cb9 0xb4c1688009001e 0x25424484990de6 0x7c16982d10d7e) (w 0x12ec3a4401f8126 0x12cc35c4093896e 0x4de04986b7012b 0x95c2ee80d902f5))) (q (q (w 0xf601e865283c3 0x95c12c82031051 0x2952158c1a711c6 0x126c43242b585a6) (w 0x1b34099861e85cb 0x6ca099c6c30d82 0x1ec0ff43098042 0x277219cc1b3009e)) (q (w 0x1021a3c14f0eba 0xf3c38941fb83f6 0x42c084898886eb 0x96c0a781530a02) (w 0x8044014109848a 0x1a408482c30526 0x129425382e914f2 0x11cc22d88390e96)))) (q (q (q (w 0x156429685090fa2 0x229c2ce85970b2a 0x18bc390835f06ea 0x1cc42f8816b14fa) (w 0x19ec376872f0dde 0x124434681550e06 0x1374219842909b2 0x9044eb8093076e)) (q (w 0x91c12288288213 0x200c086837d110a 0x17c2085c6cf0c5e 0x1bbc188420182d6) (w 0x1c8425688a6848f 0x155c3d881cb1282 0x1c0c08581cb048e 0x9044eb868d14f2))) (q (q (w 0x19443988093076e 0x42412c826f0402 0x42634e809302aa 0x14ac11e838d095d) (w 0x1b3a100c3b701fe 0x24843a182931212 0x21542ac845d0586 0x9641af88a70b3a)) (q (w 0x10438983cd0402 0x42404983b70e06 0x49c0ab410989be 0xa8c14c862f0d9e) (w 0x1d0a093c6ef0526 0x1f442f8882111be 0x10409388a70b2a 0x35406885670e06)))))) (q (q (q (q (q (w 0xf3438941098212 0x4263908109024f 0x1154367831706b5 0x1c4c28a81cf13ca) (w 0x9bc2768a790082 0x8fc26e84d514fa 0x1c0c39888c90866 0x1c8412089d70d1a)) (q (w 0x24c1db81090e96 0x72c4a04157878e 0x29f453c810b0403 0x1a3439880411442) (w 0x4243a5824113ae 0x55c4788093076e 0x1bbc39881090e96 0xacc156810a82af))) (q (q (w 0x13e4279823b14f2 0x55c085c2410e62 0x1d2c12089d70d1a 0x91e04983b70212) (w 0x91c23584670951 0x288453c81570dde 0x275c084874b0d1a 0x1cc404983b70482)) (q (w 0x8fc233810a848f 0x29e40ab82471192 0x4243a5868d1442 0x24c1db824113ae) (w 0x1c82084c6510e62 0x9040848a7d02c2 0xac05980e68213 0x159428885070a0a)))) (q (q (q (w 0x1cc03a83a50752 0x145c3d8879b0ed2 0x153c2a985570a46 0xd7c0ae825d0192) (w 0xe941d485648217 0x8a4048882c82af 0x1e6c074807300ea 0xfcc2ce852d0a32)) (q (w 0x22d2074c0c9111e 0x87c53c81d9047e 0x1d2c367862f0b3e 0xa6c1118295053e) (w 0x3a41d081570a0e 0x1cc408589e30526 0x24c33d86ed0e5e 0x424308815d04ba))) (q (q (w 0xd7c12089d70082 0x8a619587030e42 0x72c11f84c914f1 0xa54367821f03b2) (w 0x278c28382930446 0x275c33d810b02ae 0x184439087310082 0x90404987030212)) (q (w 0x1b3a085c72f0dda 0x12943a589091242 0x219411f82f105d2 0x184412e88b509fe) (w 0x245c12089d70212 0x91e37780930e62 0xa6c4ff84611009 0x156c197889484b7))))) (q (q (q (q (w 0x164c2cb87ef0a12 0x22c42ad429b86be 0xa6c453832d066a 0xd7c2b585a90862) (w 0x29e410086ce8537 0x91c12d874b052a 0xd7c02089e30526 0x57414d85070446)) (q (w 0x1bbc39889170cf6 0x1c0c08486110e42 0x90425e8093096e 0x39a049c72f0dda) (w 0x1d4282802b0122 0x145c3cd814f00e6 0x24c2a785530a46 0xea4085829b0a22))) (q (q (w 0x8a40ae80c90cf6 0x424308825d0e42 0x1bb425e84b70e06 0x16742ac89e28057) (w 0xd7c01583f301d2 0x1c0c33d86ed0e5e 0x424308815d04ba 0xae1208a7d0e42)) (q (w 0x2482048c23704e5 0x39e3c580938eaa 0xb0c12c85410081 0x99c15d84d881d3) (w 0x22f4561823e8213 0x238c12b884f1336 0xf2c1f8410b834e 0x3642b3420186ae)))) (q (q (q (w 0x90603b85f08453 0x7160e284170a61 0xfc40e2850702ad 0x148c2d685750b26) (w 0x7161af85250a52 0x16e41a684151129 0x11242d8881d0aee 0x212c2b2845f0636)) (q (w 0x7140a9814f00ea 0x1c0c1d283a906be 0x1c8433d86ed0e5e 0x71611181c30e7a) (w 0x1d2c123c4a71091 0x81c13f82930532 0x54c03a80010a7a 0x167408b852d0a1a))) (q (q (w 0x1c0c1af8769111e 0x1d0c4958223038a 0x75c0ed81cd0d9e 0x13c0cd81fd0386) (w 0x90401d867b0dda 0x2a4406d80d90ace 0x194406b86110e42 0x1bbc01586b70a82)) (q (w 0xcdc1b041c58186 0x8841188798840f 0x15040e2825304aa 0x2c01586b70dde) (w 0x249a111c2411022 0xc743c6825b8ff6 0x1c0c44f87130e86 0xff4390807103ea)))))))) (q (q (q (q (q (q (q (w 0x88c0bc8adb0d9e 0x15040e28255034a 0xa56377802b0d6e 0x13e438983c70b75) (w 0x1c84381835f0ade 0xac35b825304aa 0x1edc0e787430d9e 0x24ac14a81fd108a)) (q (w 0x88c0bc8adb0416 0x9540d2819b0e62 0x1bbc2a081c504a6 0x716328802b0d6e) (w 0xd42105c0db0451 0x19441af878b0ff6 0x1c417587030e26 0x1cc448b81ff073e))) (q (q (w 0x9b430881690dde 0x92c57186cf0e42 0xac35b81c5049a 0xa0408686508447) (w 0x200c1f5854f0eda 0x28411188130c5e 0x1c8410182210152 0x9ac133892b04b2)) (q (w 0x1adc0e2826d0c22 0x95a110c6cf0056 0x88e01586b70416 0xc5c18e84510e85) (w 0x19441e3835f014e 0x1c8427c87030e26 0x1adc0d383fd0d9e 0x96c3c542298056)))) (q (q (q (w 0x1c0c3898651063a 0x119c0fe874300e2 0x18440b482290f6e 0x24ac367872104da) (w 0x1adc0e2826b04ce 0x88411187310056 0x276c4c087428443 0x227c1ba87030e26)) (q (w 0x79c36781a707fa 0x99c49582b30c5e 0xfac2a787bb04d6 0x9b430882210526) (w 0x71412c802b0d6e 0x8840f381f90e42 0x71413582671256 0x17c2110c02b0d6e))) (q (q (w 0x159c0fb822380f2 0x8840e582ad138a 0x71413582671256 0x7f20fbc02b0d6e) (w 0x99c49581cd0482 0xac35b81c504d6 0x5420fbc1f70443 0x3142824229821a)) (q (w 0x27fc02185048483 0xd7c021c3f1069e 0x19ec376872f0752 0x714136861102d2) (w 0x1d2c390802b0d6e 0x49c1f7429583ee 0x5440a980c7052a 0x1c840b487030ca2))))) (q (q (q (q (w 0x153c3f7852300e2 0x159c04685570f62 0x18440fb874b0446 0xac35b81c504da) (w 0x854144408d8442 0x49c1118566824f 0x18bc36782930396 0x23443b89210586)) (q (w 0x9ac133892b04b2 0x714136861102d2 0x1d2c390802b0d6e 0x2360fe822103ee) (w 0xa0c328811f0e25 0xa64490854f0eda 0x2340e181cb0d9e 0x24ac12c81f70e96))) (q (q (w 0x18440b4826b04ce 0xac35b81c504da 0x1f1c558408d8e42 0x49e01586b7011a) (w 0x5a60a388f10e95 0x2a446888030532 0x244c11f827f0142 0x73c0f481e70d9e)) (q (w 0x70c37787310396 0x69c12b8203024e 0xac35b808d1562 0xfcc1af8702838b) (w 0x24ac13486110756 0x155c3b687b1038a 0x8ac3a487210a9e 0x2ac40d3825504ae)))) (q (q (q (w 0x71601586b7011a 0xbc449088f30e95 0x1ff43678803089e 0x22f40de810b047e) (w 0x49c377873104d2 0x9640e282c30526 0x23455881a704aa 0x5a2085c02b0d6e)) (q (w 0x248405080a911a2 0x1b3c4898803047e 0x24ac0e581cf03d2 0x71416182930216) (w 0x96409386ef0e62 0x69c12a82570456 0xac35b808d1562 0x42c0b086508217))) (q (q (w 0x13c105410b8e42 0x23455881a70216 0xae34e802b0d6e 0x23607e87510115) (w 0x22ea085c34108a9 0xcdc193412786be 0x71603d884482d3 0x16ba0fbc077104d)) (q (w 0x69c213420b87ea 0x88e0388a0e8443 0x129c26c823309ed 0xa260f6808a84d3) (w 0x8cc43281e7138d 0x18641a7429589b2 0x47c33a878a8537 0x1b142e48628853f)))))) (q (q (q (q (q (w 0x2af41a386c28577 0x18244068756865b 0xcdc3d6432f8d5a 0x5743ab433588a2) (w 0x9ac0cd896a82bb 0xd1e157828a8683 0x4f21abc3d31159 0x297c2d985db09ca)) (q (w 0x20dc44f413d8e0e 0x15b21adc91111f2 0x2400786eb10fa 0x8ec116848c86eb) (w 0xe160e78a7086fb 0x22203ec10f00f9 0xfba044c079005a 0x253c099438b879a))) (q (q (w 0x191c37d86448727 0xef630b86430c7a 0x53a1eec88b1501 0x24426e43e3820e) (w 0x250c484409189aa 0xc240fc43e583de 0x104e0e5830983fa 0xa2a123c191048d)) (q (w 0xf1220bc28d0b9a 0xfe444f4437863a 0x118634d84dc88bf 0x185c31388a50c3d) (w 0xaec14b87a088df 0x1f213ec62904fa 0x12e401542bb93d2 0xc6018810088f7)))) (q (q (q (w 0x1fe080807f01fd 0x4fa0b4c05102d1 0x249c383449b824a 0x1a0432344a78e4a) (w 0x1396127804e895f 0x93c23d880714b9 0x26c410a817d042e 0xcd210ac041049a)) (q (w 0xcdc085447b9036 0x85627282148217 0x10219bc38306e5 0xe742134215842a) (w 0x1a2419b84d886e7 0xe0e4c38646866f 0x17b2272c64b0e35 0xc3410344ed9216))) (q (q (w 0x5540418770840f 0x7760ee85a089df 0x176001805d0071 0x49a278c1d908a5) (w 0xfc2280c681082a 0x14462738505941a 0x1c7c28ac31d0535 0x1c441380408a2f)) (q (w 0x6d441289c68a33 0x14c63e780408a5f 0x11ca29acac90081 0x25e217cc2f905fa) (w 0x95229ec92f0336 0x6940204215842a 0x14bc4cc87dc8a83 0x6d410b885d03ce))))) (q (q (q (q (w 0xd5c32a452f8466 0x148c0a886450c2e 0xd5e161854f0aa2 0x94c12b852f01d5) (w 0x6444a040eb842e 0x85610a82508a5f 0x852128c19b0081 0x1eda0d0c1a104d6)) (q (w 0x15040bc4553881a 0x157624c84888ab7 0xa72067c265019d 0xf94278429d87a6) (w 0x1760c5805c87a7 0x224a1f2c7d912dd 0x5cc0c144f1876e 0x2b60568b3882e7))) (q (q (w 0x2b7a0c1c01306e9 0x1a5c38443758316 0xa564f682948acf 0x16fa21ec2670879) (w 0xfb42fa4583879a 0xab415489988b23 0x16860b781048b37 0xfee020807107f5)) (q (w 0x13da12dc25b02a5 0x5ac041459b8b36 0x19c3b380fc8107 0xe8c18d83da8b53) (w 0x11fc4c8431b874e 0x2b4402043a3878a 0x7c27943a780e2 0xf6e207840d0e62)))) (q (q (q (w 0x103649689550019 0x1b223fc9cd1571 0x3640c345ab82e2 0x4cc31e40d981b6) (w 0x1894566889c8267 0xa4c14b83330c52 0x123c56484008b63 0xb0c101839b04b2)) (q (w 0x7c2d882810efa 0x3a420045b182b2 0x2a943318b330306 0x16c425687ff162e) (w 0x1fd43e8854f0b26 0x1494291850b0a86 0xef41c989cd139e 0x27420c1c04102b2))) (q (q (w 0xa4c44a84291662 0x16c62e9833308b6 0x165c284859d0ab2 0x41c43087da8b6b) (w 0x2bfc1de831d0892 0x10ac32680271376 0x185c1e78643095e 0x20743dd86450c8e)) (q (w 0xa4c131442b8ca6 0x116c215426389f2 0x16d432983ab04c6 0x26ac2ce85930ab2) (w 0x191c30b83cf0c86 0xa8c26142638c8a 0x18f2215c3cf0ca6 0x1364183838f13ea))))))) (q (q (q (q (q (q (w 0x1efc2af82590922 0x191432383cf0716 0x20e2183c6170546 0x15643e8887711d2) (w 0x12be453859d0b2a 0xf3c32183070742 0x7c13186550856 0x1914323861702be)) (q (w 0xf3c25743078bf2 0x98c32a842b0c86 0x191c30b815f003e 0x12be1d085f90c8a) (w 0x40cc80cb0491 0x964101857d084a 0x135c246836d072a 0x20e4248837909aa))) (q (q (w 0x484088811306ce 0x14243e8898114b2 0x193c326853f0f76 0x16742c985970b2a) (w 0x12bc1c58639097a 0x195421583070c76 0x185c0af83cf04c6 0x190c2fc86450c8e)) (q (w 0x7c23a863f0c6a 0x21a458886b48003 0xa8c58d40cb90fa 0x4c2088c5950fa2) (w 0xa8c3df80e181c2 0x21f408788690c1e 0x1eec2ce851f0222 0x44d983ef0b26)))) (q (q (q (w 0x7bc1be89c08223 0xccc020883106ce 0x39403883c10ba6 0x14b4467887d021e) (w 0x44e2c987bb0b3a 0x44c38b85b10c0d 0x156400089b3003e 0x44e2cb85090b3a)) (q (w 0x1aac199829313c5 0x44c06587170c0e 0x16742ac801f0222 0x26cc1f785930f76) (w 0x1d40e340cb8002 0xfd430e89910f36 0x4741b3848913ea 0x11bc45288990232))) (q (q (w 0x17dc313831d1302 0x14b406586210c5a 0x164c40e87bb0b3a 0x32e00089b307de) (w 0x122425f84110801 0x31419083670a06 0x21a41e183c1002e 0x1894091807d021e)) (q (w 0x1b5437b86650c0a 0x130423a80cb0e02 0x164c3dd859d0a5a 0x5e00089b307de) (w 0x7f203ec83b107d 0x28040be40cb9076 0xfe41b8848b11f6 0x2582088c2b510e6))))) (q (q (q (q (w 0x76c4c6407d80fa 0xb544f883710312 0x25540c884a30942 0x2372089c3f911f6) (w 0xf4c4a2845f13de 0xfe42068ac7039e 0xf0443781508247 0xa6442b878c8263)) (q (w 0x6660ee896082bf 0x28420eec4710f59 0x11c40f5889f1076 0x92617187ad0b46) (w 0x2d2131c023073d 0x1aaa05ac1550286 0x1d4a16ac6070192 0xc7420343078b0e))) (q (q (w 0x2c943ac8741079a 0x110c2ca4321896a 0xf3408f82991542 0x1e2419087150e9a) (w 0x2a445318b230e72 0xbd4011883c8643 0xc8402080d7073e 0xb8418382170ec2)) (q (w 0x12442ea858706fe 0x168c124836f0912 0x69c027817c860f 0x175416e8b0d0643) (w 0xdb6183804111f6 0x1ec03f81bd04e9 0x2c1a13ac42303fe 0x10ae54384c30ffe)))) (q (q (q (w 0x5ac256803d807a 0x40407f803702aa 0x29413a819f1276 0x23ec1b688db0016) (w 0x80c1bf82e10082 0x12241c685870baa 0x9d618385a306de 0x1fbc3e58ae50f01)) (q (w 0xe365408aa10b26 0xe3454083cd150d 0x236c052839f05d6 0xdbc2c385d506fe) (w 0x9d454885a30492 0x19545548b1684eb 0x4ac023814886ff 0x29a40a14047825e))) (q (q (w 0x10447d83208887 0x175416e8275161a 0xdb43f34275860e 0x1f9a13ac58704ea) (w 0x175413a82170b0e 0x1e042c187ca8643 0x75c10b8a870522 0xb7447d8a810f22)) (q (w 0x85c18382490b0e 0xc842d185d504ea 0x185426186128493 0x208c226874c84eb) (w 0x10213ac80b04ea 0x48407242498492 0x2a0455085930f76 0x67c08881d1095a)))))) (q (q (q (q (q (w 0xd9c1cc842711ca 0x27c430d84b10f22 0x85c548888d0492 0x7f4463893481cb) (w 0xb242ce81070a5a 0x171c0e582ad1542 0x201c2bd41219522 0x4860908291833e)) (q (w 0xbc417487b90719 0x48447282eb059a 0x85c548888d0492 0x1f4473412181ca) (w 0x223412487b905d2 0x134c1cf407d842e 0x19c4174848505e2 0x17fa164c88d003e))) (q (q (w 0x1aaa16ec613096e 0x12dc35486b51182 0xabc17643078756 0x1c541e786310643) (w 0xbac16e8041060e 0x223416482df0efe 0x1f410d821701ba 0x4840728a910492)) (q (w 0xb4416682e680fb 0x374124807d05b2 0xe7a03ec21b042e 0x290c15a80e5899a) (w 0x1222090c2d1059a 0x121426c40e581ca 0x108413980e5071e 0x86c10b80dd019a)))) (q (q (q (w 0xb9e027804085b3 0xb641ca8091083a 0x1f406681210f22 0x1f610d821701ba) (w 0x7dc06ec03715f5 0x1e441ce81d1146e 0x23240208a430842 0x223406685c7076e)) (q (w 0x28dc01b85a08243 0x171c02081d103ee 0xd7c1e6882e85b3 0x19ac33386f508ba) (w 0x10a426782d9002a 0x12242ae84910242 0xf4c1db88c90436 0x10444680cd0b8e))) (q (q (w 0x1e5c06e412180fa 0xe6c3c881d103ee 0xedc2e3812105a2 0x223412480cd1192) (w 0x186a06ec07d0082 0x5bc49d8a830cee 0x74402781f70f2e 0x171c0208249001e)) (q (w 0x48455987908243 0xa4406e807d111a 0x7dc2f6407d8082 0x1040eb88b70b8e) (w 0x86c03e866f111a 0x1f447d804080fb 0x1f6c3f4865480fb 0xf142c4850914b2))))) (q (q (q (q (w 0x191432389bb063a 0x146425340dd8c86 0xf142c485750296 0x24e40838429063a) (w 0x4840a587168243 0x2ca44ad41218852 0x41c090871114ce 0x1f0c0b141219272)) (q (w 0x1bdc38383cd0782 0x58428c815082c7 0x58c09085c30a5a 0x37424584910fd2) (w 0xe642108939020e 0x13e2090c48f06ce 0x117a148c2ad132e 0xa2a156c83703a6))) (q (q (w 0x1624155884113fa 0xc743d583c5095a 0x1be43928a4b0e3e 0x94c09042d98e12) (w 0x12c426782ad05b2 0x65c49c81070522 0x124421084270372 0x122c1b3839b0732)) (q (w 0x92400f807d091e 0x734470407d911a 0x486524812f11ca 0x190c37b811f0d81) (w 0x2aa4509882e855b 0x26ec1c1838085b3 0x242c15682d90c8a 0x5444d7852885b3)))) (q (q (q (w 0x1dc416c80dd02c6 0x1dc1b1834b08b6 0x23944b9805900e2 0x65c214800300c6) (w 0x61c21384210372 0x12441b388fb0a76 0x133c12981210fd2 0x2324174839b0916)) (q (w 0x10840dc81970492 0xdc41cc8427111a 0x7c03e848f05a2 0x73c02040598082) (w 0xba402c8063942e 0x6e40cb82491192 0xe64213888d0842 0x26202cc48f05a2))) (q (q (w 0x21042398a7706ba 0xf141e885890a12 0x292c38f89d30f56 0x1b14392811f00c6) (w 0x1c6436e87090df2 0xba419580590c8e 0x92423a88c90fd2 0xd9c168807d0822)) (q (w 0x65c214848b0922 0x109c44684210372 0x10da02cc48f0732 0x14ec0fe4063823e) (w 0x2661c080710082 0x112403a8119038d 0x249c53a8063078a 0xb143f787bb103a))))))))) (q (q (q (q (q (q (q (q (w 0x116c44a85710b72 0xf3c52082b309f2 0x1f2c18e835f0132 0x1f9c3ed8a810f02) (w 0x65c214836705a2 0x108421381b90a62 0x13e2031c39b0732 0x18c091846714d6)) (q (w 0x6e40cb805911ba 0xdc41cc8421084e 0x1f4446801f091e 0x18e1e6882280b3) (w 0x87404ccafd084d 0x1f402c839906e2 0x93c55982c881bb 0x22342358467087e))) (q (q (w 0x1f1c02041198316 0x126408c84f903ce 0xe7412a4119803e 0x4862118427099e) (w 0x48e1ca841d09b9 0x48c072c0e50841 0x1224090824f0496 0x68c1b982548243)) (q (w 0x12c408c85c714ae 0x16444682490242 0x10208cc0dd0912 0x273a090c1e3116e) (w 0x1fc20b1c9cd0f82 0x2a020e3c6c11532 0x9fc2a3850b0f16 0x8740e386c4843b)))) (q (q (q (w 0x1c403d808b02aa 0x19e418b833d0386 0x15c19a83e90fd6 0x9c0df84f90526) (w 0x6fc08081210926 0x126458a82030b8e 0x62c21f40278846 0x23441748499004e)) (q (w 0x6f421f4027962a 0x108c2138395004e 0x144468249003e 0x236c05280a10016) (w 0x126402c807d0232 0x482013c0dd0912 0x62c0cf81df08be 0xb0c3aa89ce80af))) (q (q (w 0xef41c9807f1016 0x21140ac807100f6 0x13e41ca82931276 0xb7c409846b0efe) (w 0x171c0d689450592 0x7c24c802700ae 0x2c54244888d0492 0x284055800b000a)) (q (w 0x37408c88db014a 0x159a013c05900fa 0x1b3202bc27f1152 0x1b1436186d30b06) (w 0x1eaa02bc0570d82 0x1b4c366861f021e 0x20a2045c6c10d86 0xef404589cd0ffe))))) (q (q (q (q (w 0x712090c4ad02b2 0x1ac221814702d6 0x6b400f82730242 0x73c22f412184b2) (w 0x6b40918121038b 0x15c3ff81328243 0x79c0a080b5095a 0x7e41aa80810386)) (q (w 0x1ec034807f0696 0x7c4bb81ff00e2 0x10202bc0410652 0x108c2678057038a) (w 0xba407283950242 0x186c06688c90b8e 0x2ac05080a5004e 0x2c5446d80050016))) (q (q (w 0x37424484910232 0x223403e80590406 0x142446a40278492 0x229c2c985970fde) (w 0x19c18787ac80af 0x54c1dd82d480b3 0x22542e1852d02a2 0x1f618b845108b6)) (q (w 0xa6c16a83cd1551 0x131c1af807d04b6 0x15c263407d8706 0xc2203ec5d700fa) (w 0x1f2040c40d039e 0x30203ec1990cae 0x15a052ca371616 0x5ac50f85d71426)))) (q (q (q (w 0x4040818155014a 0x9c124807d13ce 0x1c40cc8b150662 0x6fc33c898d009e) (w 0x104040818b0372 0x9c21484cd099e 0x221c2f740578662 0xd2419e8450819b)) (q (w 0x1c404280cc81bb 0xcec0e7847b01ba 0x3964aa84dd122e 0x7fa08cc95f0101) (w 0x1e9c07283b30cb2 0x396038811909ba 0x49c3cd84150d65 0x167431c8a930a5a))) (q (q (w 0x175c263835f07e6 0x1e9c1d0807d0cae 0x2b4247412189ba 0x10543f940ad86e2) (w 0x51c25685ef07e2 0x2b7405f812f00f2 0x77416f80dd015a 0xadc2eb84c706be)) (q (w 0x464138807d0cae 0x26340ed812109a2 0x2c5407280810316 0x9c124801f0332) (w 0x15e02b80410662 0x15c258835b14d9 0x141439240578492 0x148c3e8859309c6)))))) (q (q (q (q (q (w 0x2aec0a8407d8a4a 0x9ac55f40ad939e 0x36c23f82550786 0x10340bd846f0336) (w 0x11440e781db062e 0x1fd422d84530ef6 0x3760cc852500fa 0x1c44188ad10819)) (q (w 0x9c00080dd015a 0x1040cc8057161a 0x39641b812e81bb 0xada06ec4ad01b9) (w 0x1640a34119870a 0x37202cc44302e2 0x7c05f8059016a 0x46458680e50492))) (q (q (w 0x37602b80410332 0x73c065c0cb113d 0x35c090c9c3081a 0x15e02b804101ba) (w 0x1040cc812114d9 0x2b43b5876281bb 0x219403880790ec2 0x76c206817b1062)) (q (w 0x12b400080cb039e 0x39408c8059016a 0xad4013819914da 0x37405f838f003e) (w 0x12241b882490736 0x15e02080570922 0x1661b8821b091d 0x10205ac7ff02c5)))) (q (q (q (w 0x62c48780cb8a7a 0x32a06ec057031e 0x63c0c5826b132a 0x46628d886a81cb) (w 0xe6c247824d01b9 0x39412a40dd84a2 0x37602b825101ba 0x13c0ff8023030d)) (q (w 0x13441cf82cd0082 0x203c244861b0b8e 0x95c06e8b0d0492 0x16ac0c1402384aa) (w 0x61c097807100f2 0x10400f804f03fe 0x27b416f80bf0b8e 0x9c124813b04da))) (q (q (w 0x95406e8b0d00ae 0x8c0ea838f05a2 0x1e12072c2570232 0xd8c0c98121862a) (w 0x1e40f181e90036 0x7e4483832902fa 0x10ec020804f03fe 0xb441c7839901ca)) (q (w 0x9c124801f0046 0x46406e8b0d00ae 0x134097401b84ae 0x4bc02981fb0047) (w 0x4bc036404d828e 0x19402f806b02e2 0x1340f389f680a7 0x2fc08c801f00a6))))) (q (q (q (q (w 0x37440785c7161a 0x35c124839b091e 0x240c0c1404d8036 0x6c06b804d0082) (w 0x123a00dc0570232 0x5e2026c24f0736 0xb4402081a50f9a 0x2c343ef848f032e)) (q (w 0x60c038801b01ba 0x1ca42e3405f80ae 0x69451787cd00d7 0xe3c0ea84d90082) (w 0x92c0c1807105a2 0x5414e866080db 0x15b437a866b0cce 0x6940fe81c3039a))) (q (q (w 0x1b440785c70082 0x9c0c1807100be 0x6c06e8b0d00ae 0xc4c2428a3a802b) (w 0x13c42f483b70f4e 0x9c12484b104da 0x6c02081a5009a 0x272c3ff850e80bf)) (q (w 0x270434288d3152a 0x3fc0b78a09039a 0x5e41258367071e 0x17c15a848b0912) (w 0x30400a8041034a 0x2c3402b8249095a 0x5600d804d01ba 0xa7a02fc1cd00d5)))) (q (q (q (w 0x1c5c3698747063a 0x298a035c7070caa 0x2c8c3c4831d053e 0x57c366406d8bd6) (w 0x1b4060c64f0e22 0x1c403b877100d6 0x14ac3b0805f03fa 0x12240bc824b06ce)) (q (w 0x15c01382b50916 0x1040d280dd161a 0x2c3c1cf405f8036 0x17a41db87a7090a) (w 0x69402f84b104da 0x13401382490082 0x8c422405f8036 0x4ba036c1490886))) (q (q (w 0x21140fe8147039a 0x15840af866081cb 0x1dc33786f50cd6 0x14c072411980e2) (w 0x27b41c7880e8247 0x5c408c8122824f 0x10402981a500da 0x7c093819700a7)) (q (w 0x2fc00a801b01ba 0x1b6586824900be 0x2a544c7829900c5 0x14c34285fb11a6) (w 0x17c05f806d0ec2 0x9c124801f002a 0x5600d80dd161a 0x6c2029c1d10ab5))))))) (q (q (q (q (q (q (w 0x14c0948a470996 0x3ac20782d1032e 0x542cc821710d6 0x2c3406e801b009a) (w 0x21144994015804e 0xfc458e85948037 0x22c4e6827d0ffe 0xd8c04184ad077a)) (q (w 0x7a4277812106aa 0x62c18481c303d6 0x9640c580910326 0x2c72029c01f09ba) (w 0x22c2ca89cd0ffe 0x242c256800107e2 0x7c05f84c701ca 0xc240f4808509de))) (q (q (w 0xe3c0298513061a 0x12c400288db06ce 0xca400d8a6d0922 0x6bc00480290006) (w 0x74010824900ae 0x62c01380150366 0x14240a5837e80bf 0x1bfc2c985970f76)) (q (w 0x284c031c3f10bae 0x40c0528a1f1216 0x13bc042805f0062 0x133c214830903d2) (w 0xe3c0298513061a 0x12c400288db06ce 0x9400d8a6d0922 0x8401480030652)))) (q (q (q (w 0x6bc0d98009003a 0x9c02b80150316 0xf3411240038492 0x131c03181150037) (w 0x10a400a8057004e 0xa60558022804b 0xa82018c0510651 0x1f43e885930a22)) (q (w 0x2b2028c5250a46 0x22c3ff80510446 0x15c0ac84ad077a 0x5453684910006) (w 0x14005807a80a7 0x5c422180bf00bf 0x51c050848e80c7 0x7e408c81e706e2))) (q (q (w 0xa400f806500f2 0x944858a1e80db 0x5140a380f30f4e 0x18c0fc81e703d2) (w 0x7fc014806d0ee2 0x29b42588003003e 0xe0298249002a 0x9605f80a11615)) (q (w 0x1c5a001c0030081 0x104c02040538572 0x54013818b0006 0x158c25e865c8007) (w 0x18e0ff804f00f2 0x1b642884bd13c1 0x5402c80630081 0x5401380cd004e))))) (q (q (q (q (w 0x45400d883280c7 0xe841f985950fa2 0x1e643e9835f0922 0x6d43a985d70dfe) (w 0x584597401b80da 0x9c03184c70036 0x6e001801500ae 0x6e40da87a70cad)) (q (w 0x116408c4063832e 0x9c41db81ff06ee 0x1dc40ac80410066 0x18e03181550cae) (w 0x8941e684eb114d 0x18c08a85d70dfe 0x103c25884c700da 0xc00d8a6d0922))) (q (q (w 0x9c1248057002a 0x5608f8abe8007 0x95a00dc27b1461 0x65c2e3801b01ae) (w 0xc1ed80ca8037 0x270a02bc18b08ea 0x20aa031c04101ae 0x7bc2e3406d871e)) (q (w 0x1f63f483330ba6 0x2b44e6850b0ef9 0x7e4038804d0726 0x56402083bd03fa) (w 0x20e14982b303ce 0x227200ac0150ef9 0x1c5449388a70636 0x8a438487110dee)))) (q (q (q (w 0x142c2bb87b10f16 0x5140ac4085802a 0x1e24042808b82aa 0x2844038802914c6) (w 0x13e42a98a10810b 0x7c03e801b0106 0x11d400183db00ae 0x940a381828123)) (q (w 0x20c27c81f10492 0x15c00f807d0036 0x1c423a800307b6 0x28d439c40258052) (w 0xbac2f5811f1646 0x5ac4c98485073e 0x51c0a280f501e6 0x4b400f808b14c6))) (q (q (w 0x1c40148789004a 0x154c0f8808509ee 0x1f400d808309f2 0x137c23a83db00ae) (w 0x24400f80270006 0x1344838040804b 0x6c04184f9004a 0xf6c00f805700fa)) (q (w 0x1d4a00dc4750006 0x29b424c8025804e 0x20c200dc0030036 0x136020802980e2) (w 0x1674418852d15a5 0xd7c3ac83f30082 0x2c8c5318b25096a 0x15e3b08a910f12)))))) (q (q (q (q (q (w 0x1f12026c04d0a01 0x153c2c982610402 0xa43c540838a46 0x1341d280410106) (w 0x1c5430982e905ee 0x1b4439f86f10e66 0x1bcc33f86530e0a 0x18c3b08a9100ae)) (q (w 0x1eb422d8467081a 0x121413188308053 0x18c2ee80db0772 0x79c192840d030a) (w 0x13e4279845114d6 0xb7c16d833b08ca 0x7c0128b0d0052 0xf6c00d80270492))) (q (q (w 0x1f2014c00308ea 0xa42ae845700da 0xc1ed801f0036 0xe3c432401b88ea) (w 0x7c24c855d00fa 0xa623a800307b6 0xa400d8027088d 0x15e1af829a809b)) (q (w 0x191c38485170df1 0x96014802480db 0x1214012877510b5 0x9600d839b009a) (w 0xa400d886b0ea5 0x28f2012c025004e 0xa62e389c7068e 0xa440e582170611)))) (q (q (q (w 0x6c01280410052 0x11d4013800307b6 0xb4c4994003803e 0x6e02080031332) (w 0xc742c182c11069 0x2a1c3e58781079a 0x10bc1f840259502 0x5a013c31d1426)) (q (w 0xcbc0128017922a 0x12b41fa82730002 0xa6001840102b2 0x1d9c26a80250bd9) (w 0x5fc0fb83630696 0x7e401880210836 0xb4c0148041108a 0x85c10d840907ea))) (q (q (w 0x7bc0f682870526 0xaac00f84830b36 0xc20089990036 0x8604080408037) (w 0xc10b801b07f2 0x134412980208037 0x123417a84b1073e 0x28c1b882df05c6)) (q (w 0x291c02a817f064e 0xfe414582ab1032 0x24e400f829103a6 0x8600189990036) (w 0x1441db81510001 0x123420f8491073e 0x21141b881f900e2 0xa2c0bf80a30526))))) (q (q (q (q (w 0x41c02081cb0996 0xa4425680210802 0x6c49c8a47003e 0x286a014c0031332) (w 0x266400d80290556 0x1e441340298006 0x24e457987710082 0xe7c1c384b0809b)) (q (w 0x7e41b8841f091a 0xa2c15581290146 0xa4400181cb0996 0xa40208939003e) (w 0x10044cc801b009a 0x5d2014c0030042 0xa2c14982ab095a 0x24e408380410396))) (q (q (w 0xa4439286f90e12 0x2664014871f003e 0x6e010801b0006 0x1b8a010c3dd0725) (w 0x202014c38f0762 0x7bc2e9404d87f2 0x843e540518666 0x5640388021877a)) (q (w 0x8202ac2b3108a 0xd8c18a80ed028e 0x5fc47080770116 0x6a41cf807101a2) (w 0xba40fe841b083e 0x25dc240849f0ece 0x13dc235855303e2 0x1024169805509f2)))) (q (q (q (w 0x144200801b0082 0x8600f80031332 0x1c5c55480270e8d 0x1f658186c080ab) (w 0x1b32013caab004d 0x1f401380819606 0x17ac1e683f10b2a 0x9c02a8706804f)) (q (w 0x17842f6890b004f 0x1594530892080ab 0x5d42d983d10ab2 0xa84222835d06b2) (w 0xc7433686dd0e32 0x21639282990e3e 0x7f40e185450505 0x47c042806d00e2))) (q (q (w 0x1b1438f831d0532 0x1c2437c87250d5a 0x41c0b58a4480db 0x19f44c0831d08de) (w 0x16543dd807d0102 0x2061e683f10b26 0x2161f888d90b29 0x27c0a28af902fd)) (q (w 0x1b0a048c16b00ca 0x1eec1bf8081010a 0x2482040c3f10b26 0x15442928885048a) (w 0x1aa4360807d0c4a 0x2044508a0d06be 0xef4256805500da 0xfd402a83ed0122)))))))) (q (q (q (q (q (w 0xfb404840558802 0x15602a877102b2 0x1f2c3c0831d0889 0x7c02a40819502) (w 0x6c02080210802 0x1f9a02ac0031332 0x23842214085804a 0xe7c06880f101de)) (q (w 0xedc3d384d50902 0x6c00182d3003e 0x106c20f80850082 0x1540f3804b03f2) (w 0x26641fa84010042 0x134020801b0006 0x1dca010c0030082 0xe0c31e85f904ba))) (q (q (w 0x2594323863b0caa 0x14c02b404b8caa 0x24a02ac7071552 0xb54303815304ba) (w 0x1f202bc6ab0d86 0x164c2ca881d14ee 0x229c0af86c08123 0x30402b83cd0122)) (q (w 0xfd4025806d00aa 0xc02680210036 0x24e14c815c80af 0x1aa415686c10c0a) (w 0x1c4422e84fc8143 0x3241f5808f0a9e 0x181a047c29904ba 0x1ad2051c60f0b06)))) (q (q (q (w 0x28c04786ab0b06 0x229a047c35f0532 0x1b0c36683cd0122 0x23e050808f0123) (w 0x264406485810b65 0x1aec36987470c2a 0x23c051c7070e2e 0x7f40e1804b00da)) (q (w 0x841fa805700e2 0xc02684010036 0x13601086570082 0x15e00f80510ea5) (w 0x13e42d6845b0101 0x5743ae82930a4a 0x1b4435c811f0192 0x154c180406d9502))) (q (q (w 0x290415984f90fe2 0x12dc3518407079e 0x1e0418e806d0756 0x15c1fc82dd1502) (w 0x10432b87cb07ea 0xc4cc80510fb6 0x7c00d8021009a 0x7c02680510fce)) (q (w 0x1c72010c0031332 0x213c39184b50a6a 0x14d4200404d80a2 0x7c028884f00af) (w 0x18ac1e78406811f 0xfe448e8853062e 0x213c1d584b500ae 0x29600f804d00a2))))) (q (w 0xf3c2038a9f014d 0x247442983170c62 0x14442780a500ae 0x1e22026c01f009a) (w 0x144427804d0a6a 0x14d4592404d803e 0x144427804d0e2a 0x4d803e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133601133002782),(1,16309305524),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,8681485398142387301810862171619359),(11,5050924179499314647700338320875612),(13,133603213607080),(15,1990877),(16,133602878062760),(17,102264984453263),(18,76171477274751516556410977),(19,5111768929708336926471212996231199),(20,76171477315276216487788697),(21,1982578),(24,15705137295),(28,50780788066544879878111366),(30,5111781294601472424989018548486176),(32,174),(33,2158003661430264906565246617357488003359393888857611157510),(35,66497856892333821424468114),(37,9298212957729215152158),(38,5132051337196368588251730932916249),(39,11745411211),(40,1139547611231649965),(41,1135035757279961163),(42,623992508823026409458087747598),(44,133605830910099),(46,6383294109016499798155),(47,9866182799),(49,12282306713),(53,76170960549685839991668750),(54,344406966138487654510537334673350938845209),(62,1032515441870300536694029008927),(63,65288783350142316842197135),(64,13356559730728378400866),(65,3200293065054648152359603724444944125869162521),(66,9298276034515565985890),(68,7674633752569162375303),(69,990895282450432033),(70,37887480772761607317813633261193232520),(71,76473524262212237799039128),(72,40380046916365551292355493582529101855),(73,4611951761044053114905),(74,136351656599606),(75,94904883147790148037976106),(76,127008761233591),(77,1032515439619671655611281924127),(78,127242468005662085500534803),(79,8117414157133615882380),(80,6863008534123407589407),(81,41875428411640810834671752585941352479),(86,10552375365456609140750),(88,69289822828910869351608530264234631194),(90,76168082285608105293373454),(91,138548934721597),(101,8634103149477974409388),(102,15436529808),(103,100617461899411),(105,828762948495417479),(108,873798944634888330),(112,5760432126540293277546574053056535),(115,37782289436121743336136718),(116,11806956645352944926752),(132,1121515066753458342),(133,129206643695786),(136,1099011915513651375),(137,74962440815207044082999471),(138,138553901629564),(140,623995228906350252900345831558),(149,12483526811),(152,27808651527870649867649038),(155,16644980918),(158,1069656364903122776641558560846),(171,123314123386405014953541657),(172,1277985),(173,3579078221848289452046),(174,270246216292581401),(175,73446855664506345344983054),(180,14027415695),(185,477436539572674570),(187,1022419930287661190),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(194,873791246241448070),(196,873797843311214726),(203,1026919682631073959),(206,96218610016391),(208,1121499123834757255),(217,1035927981128999046),(228,163834346430474),(232,8412557569709195894923),(239,837765199746654346),(240,58639654561377445085495434),(241,1053944578930204810),(242,1053944579064422538),(256,12986944727088460570656),(259,15638077643),(261,68610488280743178509344810),(266,102816686727334),(271,8929070911221921120426),(272,1040455772025577647),(274,15436529754),(275,14020966716625668972576),(287,16242262243),(288,1012654900665982928595003195398),(291,1139547610627408053),(303,1121529911972421813),(304,1441184319908610073),(308,1139547609688113333),(314,5111781293391439620585981705945120),(315,136351858475160),(316,2974017),(324,7674696810111240904840),(330,1121530462130905259),(344,571983612963129055019895357466),(346,16376553667),(349,37782289539703984942719001),(362,819738701105192983),(363,14499591248083033849922),(370,1121529912375287977),(371,1360011),(374,73449401725068867697614982),(375,1468229558448218118),(380,202317387866183),(383,1058456975657246874),(385,96218408624263),(386,127007620407462),(388,1035927981598785704),(389,136903225057464),(392,96721223748140282277199904),(399,139104597278893),(400,76473524082046261934661766),(401,4549806655356813774617112663118893514687528970),(406,10552375365456609140758),(407,55011880861216548774477855),(411,1121529362283692178),(412,8486322025257118072966),(416,1121502972125503657),(417,51989713904173907562283144),(427,5111768912782268268897070068482062),(434,134702725243019),(436,57491443542417847953778846112267059206),(441,127008760971415),(442,52896887902249042893193350),(443,7969714102104837218440),(446,133604757184693),(449,16912195614),(452,455616342022563348727372857480),(453,12987070831177367224352),(456,6383294111765278867592),(457,70729023338844656528252942),(465,60154584807748857885839356254906302490),(467,15772000271),(470,297135835857880420980431011864),(478,1053944577855324190),(494,74962034712074404292419616),(497,1288114707726852118),(498,9335115465721481019580),(499,3984965147614998290464),(502,127005338247303),(507,5030616992653703693799448115413006),(509,1022419931227021327),(510,16242229475),(511,134706416558269),(512,15705358563),(518,129204697268392),(523,8633923006042299809964),(533,5111781294601472425002213023907872),(534,73449401725068868234485894),(536,1621361843598311496),(540,9335174024610325127337),(542,9335174024060367970472),(556,7969822195093433688199),(560,9298280542513306992820),(561,37480722275694266527842370),(566,138554371817644),(571,1121529912375042229),(586,126456320933946),(587,13724918087124272185396),(589,56826413324833400558870668),(596,626472924144776597936163848386),(597,9150688575525389566132),(598,16912711773),(600,1135043461982617780),(610,54104042550654686162403359),(611,15436529760),(612,1121523315976298665),(626,1876001),(630,1179729),(631,78074721927201),(637,14351864145614343323654),(639,1121523314097250473),(641,14942159955973048975366),(643,224856839192610),(644,3481969),(645,3514655),(646,3547451),(650,264946674421302465400494309390),(654,950361788171845811),(655,3547421),(656,3187015),(657,3383583),(661,136905573728409),(662,3547423),(663,9335142475223409205418),(665,222108060123170),(666,15503655095),(667,129758144094347),(672,12282290311),(673,3416379),(676,58639839069355527435075730),(677,3350845),(678,80273610948709),(684,3547457),(687,37783211944481459865616416),(689,1035908187906162790),(692,15975668589028874379286),(695,76171514204267911373545639),(698,3481935),(699,3514703),(703,1116972981198831736),(705,69820078250701754777329724),(706,2842945),(709,129207449002171),(711,37783211944482009621430304),(712,1135034111435530364),(716,1099011914909311159),(719,139101979648157),(722,856709517258293228830286331933),(724,37886933063521479356941617020387041416),(726,3416427),(727,32342381650910976496230442),(734,3579064710502537543712),(736,1139544311555596466),(739,1026919683100868776),(743,9298001285247925452954),(744,16643981345),(745,1139547611231781084),(747,15436529742),(750,100617260753031),(753,1094477525197996179),(756,136901480038553),(765,810742502202212376),(766,1099011913835520147),(773,12214255649),(793,16644489249),(795,23879015370781403396653070),(796,15772074014),(811,1245217),(812,109962371203209),(814,819735405792378934),(828,128104850071694),(830,104576695564619044209549341),(834,1135006073687965820),(838,1121523315305160857),(839,1139547611231625394),(841,27808651527886044909617183),(842,1139547609419415733),(844,2974031),(847,68916594056362102688456841),(916,16644882661),(917,127558852591799),(935,1504255607157899334),(937,16644882614),(942,10551947470165694996502),(944,16644882528),(947,1026940025743884441),(948,1585320401054597151),(951,1121529911972389045),(952,1179681),(953,37782916796576828322414617),(958,129361814882669232803545114),(960,136355146809450),(961,96218408665131),(963,16644882576),(964,136354878406714),(965,10551947470165694996494),(967,106694455764894935777804314),(969,129207850967130),(970,9298276039463032791218),(972,1121530463070388391),(975,139104596893867),(977,1445708812874539040),(978,1044962122311065775),(979,136904768422041),(983,57128644878783260614418486),(984,3514721),(985,100062068351030),(986,1445708812874547232),(989,3383643),(990,2892123),(993,3121499),(995,127005875364010),(997,16644489294),(999,1040432131183337622),(1000,3416445),(1001,9187573042176412975271),(1003,14315123807345938333762),(1005,16644489246),(1007,16309330098),(1008,103366643826827),(1009,129205167055014),(1011,16644489312),(1014,127005875363982),(1015,3383631),(1016,3579064710502537232398),(1018,3416411),(1019,1094503917571162290),(1020,1139547611231748312),(1022,1044962120432017583),(1023,138548934582331),(1028,842273747780214938),(1029,136351656902713),(1035,1099011912359174291),(1038,3383659),(1039,1094503917571096749),(1040,1711436585058926652),(1041,544988887400284185),(1043,102816082665614),(1048,100617059377294),(1051,129207784136843),(1055,129205167054990),(1057,139104060407989),(1058,103915594293390),(1059,139102985756733),(1062,122407096840658888262115334),(1063,136351858401432),(1064,819754099772031030),(1065,1139539913106366621),(1069,1094477526070509718),(1074,136905573990569),(1078,623996740063539188497021026335),(1080,1058449279075868826),(1081,1099011915513651410),(1083,1441220603993653277),(1088,134702725243050),(1089,1292586425275514912),(1092,139102986346675),(1095,29319698112917294823981078),(1096,6510223390),(1098,1657384043480358991),(1099,11745288327),(1100,29319845736440270149992480),(1101,6863017558368784269427),(1102,1585320401054588960),(1104,6510297169),(1105,116010826260627),(1107,1585320401323024416),(1109,1094478076094660755),(1111,8929066404873044705419),(1113,1121529913046163637),(1114,1121523315976634537),(1115,127005338452137),(1119,1121523315976364201),(1124,136904701657289),(1125,103366643761299),(1131,1139544860908806301),(1135,129204361502859),(1137,1040432681274695830),(1138,8523413684433464967302),(1141,12765709898993713274909),(1143,4612208486565456117789),(1144,9335079443521531822237),(1149,127008761045127),(1151,29319845686869884500394006),(1153,11745411087),(1154,846779546028187787),(1156,1135036311331627183),(1157,9664471121),(1163,1121521666105114818),(1164,12987070831177165439005),(1165,940931153109909574209830871072),(1166,1139539913106604205),(1168,1441220604195176480),(1170,1139547609687875765),(1172,102816619479187),(1175,1026919682832433320),(1177,873801694353678509),(1178,6936818043812901617694),(1179,98967590600734),(1183,101716571013289),(1188,9150287705671201398812),(1189,1116976276981891161),(1190,833266548525547670),(1191,102265051127866),(1192,12322906976431257542726),(1193,12322906976431257542670),(1194,1925349),(1195,1855536378965254176),(1196,1562802403186171936),(1200,1058470169796796554),(1201,1058470170803527855),(1203,8670811983992216232071),(1204,15906709713),(1205,873799495061987494),(1208,9187577528183787217046),(1210,129204361732262),(1213,1053944579802652841),(1214,136349642842136),(1215,52895891710510119625957409),(1216,12765628834750780792858),(1217,1139544860908757149),(1218,136355079987368),(1219,138544975421470),(1221,7158160955549590634634),(1224,13355924648408021327914),(1225,101167352135833),(1228,124806650757288),(1229,8412557571359201657000),(1231,61057653792573688533327926),(1232,1058452577677959343),(1233,1012654900665982928595003260938),(1234,68915671624569631903293594),(1238,1053969871388590215),(1239,1914089222240477263),(1241,85772107784223),(1242,133603012305043),(1243,1040432681274720431),(1244,69823878640316744065187990),(1245,133606165790750),(1246,1121521114201645228),(1250,846779546028318867),(1251,1026919682631098536),(1253,98967590600782),(1254,85765866643483),(1256,1139547611231748280),(1257,7181434955),(1258,11745411115),(1260,98967590600800),(1263,100953939833753197487767566),(1264,1035926881885814886),(1265,1441184869798633497),(1266,1139539910891774109),(1267,873792346222944394),(1269,710652844971044110869247524896),(1270,16711983320),(1272,138555110088899),(1273,1121498023584800846),(1276,1067480117562171565),(1281,252561531298705554139634548742),(1282,1135043453593067613),(1283,68915671624575129729958038),(1285,12550774955),(1288,1392782),(1290,14020088509750865256508),(1296,1139547609419391129),(1298,58639839069354975732777094),(1301,15369650290),(1303,7158165463545855164550),(1309,8486475166888049688710),(1311,32342344752912628957028366),(1312,136351656935452),(1313,15571148995),(1318,16644980814),(1320,133602945179801),(1321,2914887322415409610766),(1323,127008761127081),(1324,13577853045690065494095),(1325,9298194897145512566875),(1327,128651249950798),(1329,16644882462),(1331,1135035756072149085),(1337,104576031436796394391986205),(1339,13356005718149586182223),(1340,8929251052458102587560),(1341,12214755358),(1343,15436529779),(1344,16644489306),(1345,950360687183601812),(1347,138555109589116),(1348,10551974491763392094230),(1349,136351925583930),(1351,846779546229506194),(1352,10201341985),(1354,98967590600794),(1356,9150422813660022513722),(1357,1139547609419407541),(1358,9298275989428407902297),(1360,12987624804168506245152),(1361,8966158076143817539642),(1363,106394770402076797124223008),(1364,1135009369000501275),(1366,1117012018358452376),(1367,124806851911818),(1368,16644980966),(1370,16242229326),(1373,837755296490446875),(1375,16644882522),(1378,7158178974346951868550),(1380,127005942538415),(1381,138553901154425),(1382,1116978479696125980),(1383,1414224295265525786),(1384,129204361732238),(1386,1022417732472455319),(1389,102816686727315),(1393,8929174493463661822102),(1395,55616380669045303061651592),(1396,56825306493165181198278796),(1397,10469777441),(1400,657601420891791393),(1401,842258351462817825),(1404,11745321099),(1409,126039482375448200147853343),(1412,4462655056206179551408873255616652),(1415,128108541304966),(1417,136904567079064),(1418,133603750527158),(1420,1860019635412615194),(1424,12765561280206010277919),(1435,4929105909737559610537468450955402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c026853514c5 0x1832026c01f00a2 0x184c04784b507f2 0x13600f8051009a) (w 0x180430a83a702bd 0x20a028c6090c0e 0x164c44e83a9074a 0x57c34187370a46)) (q (w 0xe9c3c5811f14a6 0x2abc01d817280af 0xa643be82830077 0x98402b87190e4a) (w 0x148c28585430a9e 0x11041d3878b0a4a 0x195c026840100a2 0x38c0a74057823e))) (q (q (w 0x14942ca83ef0586 0x1f41e682990aa2 0x47c02b86f90e0e 0x195c026840100a2) (w 0x31c426853280af 0x20e1d3815280fb 0x1f4047c3a702a1 0x14b43e882270106)) (q (w 0x229c2ce85950ab2 0x1af436386d3079a 0x15c36286c10cbe 0x195c026840100a2) (w 0xa0c130803a80af 0x142c2a1854f0efa 0x110404785250a46 0xee14c870b0802)))) (q (q (q (w 0x141c1eb83d50645 0x2484130825913d6 0x14a429185750a9e 0x31c0a9407d8532) (w 0x20e29983a70a06 0x228444e83a90085 0x1bdc38586d90cd2 0x153c2ab87ef0f62)) (q (w 0x54c063808304c2 0x45c08d807d074e 0x1e4c38787150076 0x1c2c37b87170d86) (w 0x15c38486690db2 0x13420080510882 0xde444c403b8cae 0x171422a8497062e))) (q (q (w 0xe8404b85070386 0x964248845b09b2 0x248411384e709d2 0x16542ac850d0fa2) (w 0x192431a83f10b3a 0x18f432a82990c8a 0xa6441188910ca6 0x19541c1863d0bf2)) (q (w 0x11d4200803b0c8e 0x160a01dc04d0cae 0x195431e89bb0532 0x10e32186450c8e) (w 0x14603887ed0081 0x70c0f082590989 0x69c02781f912d6 0x24436040578082))))) (q (q (q (q (w 0xfe41fa82d300ae 0x7fc038805480af 0xfe402b8041034e 0x2b5202ac0430cae) (w 0xa6402082b1034e 0x1c2439286c5023e 0x13401d804300aa 0x2d41c9403b8cae)) (q (w 0xe7c2f080f9028e 0x79c17980790116 0x7e40be81c303d2 0x1c401184f3009e) (w 0x7fc24184870432 0x27e40d387cf11c6 0x104169801f07f2 0xb8451d404d81ae))) (q (q (w 0x12342f484b10052 0x13406b83710432 0x266400d80210076 0x1e2c55f40298006) (w 0x35c2f480150a16 0x1e2c1a886f680ab 0xbac28585771216 0x14ac1cf80150ec2)) (q (w 0x15424184870496 0x46429b84690ece 0x694038802902fe 0x102416981f903fa) (w 0x13420081cf01ae 0x2664010803b0082 0x25c200ac01b0006 0x1042f4826d0906)))) (q (q (q (w 0xa6400a405581ae 0x17443a686d1002b 0x6c01d80550ca6 0x15e00180211332) (w 0x13402a80150f11 0x844cc801b0076 0x1dc42f08acb0006 0x6c010803b009a)) (q (w 0x5602b80031332 0x5446f898b03f1 0x10040e782d30432 0x266401d8041009a) (w 0x15600d80030042 0xa40bf88df0029 0x100402080550bba 0x6c010803b009a))) (q (q (w 0xa2200ac0031332 0x1ec05780f701e6 0x211429b816902f2 0x13e412985dd04ae) (w 0x119c24184810256 0x5418f891d10a6 0x10406b804d0802 0x266400d80210076)) (q (w 0x5600182d3003e 0x2abc12b8b3703f1 0xc169819b1062 0x220c0a8401b802a) (w 0x113c2e987528043 0x6c1fc801f03f2 0x2b9a014c8df0006 0x27443a9403b81a2)))))) (q (q (q (q (q (w 0xfe401481b9036a 0x5446f801b0006 0x175c45384c68053 0x242405685230b26) (w 0x13625682bd02b2 0x1560ec81770bc5 0x125408a815f0449 0x62c0268055098e)) (q (w 0x6740c2801b07f2 0x5446f800305a6 0xa642af404d8052 0x124408a8225092a) (w 0x1561d087530f32 0x131c02a87d30ea5 0x6d40c5803b0cae 0x1d4a02ac015036e))) (q (q (w 0x1541a1816d0f4e 0x20fc0ff81b5036e 0x62c02680710cf2 0x6740c2801b07f2) (w 0x5446f800305a6 0x5ac1bb40298052 0x1563b38376809b 0x18e202bc3af05c9)) (q (w 0x6e46f801b0052 0x6c00183f90199 0x1f616983408053 0x1f400183f90f0d) (w 0x6c00180150052 0x216c065401b8082 0x10040d1818b0812 0xa600a80030036)))) (q (q (q (w 0x68c01482e7155d 0xc00d8401002a 0x13fc1ca84dc8053 0x1b4012407d886a) (w 0x1b64be87e7096e 0xeac18e89030fe1 0x1ab435586b50bfe 0x67c32b806d0d72)) (q (w 0x25ec03e87cb0fb6 0x541fa801f0082 0xa4001801b0802 0x1e041af851480db) (w 0x2a2c540811f0fce 0x20e3ed87cb1206 0x13c45b803b02f5 0x56401dc3ed0066))) (q (q (w 0x67c03e80830ee2 0xb4c036804112f6 0xc00d8401002a 0xec32b406d8052) (w 0xee0cf877102b2 0x1f2c3f383f71501 0x10641cf83a10107 0xcc0bd81c106e2)) (q (w 0x279c01d802907da 0x1c4169804f116e 0x100400a819f03fe 0xe22047c0030036) (w 0x4e4146409182de 0xe7c0808135090e 0x24404183a108b2 0x1ec02f82f3005e))))) (q (q (q (q (w 0x7fc4f38071011e 0x1b4014804f116e 0x6c200803b033e 0xbe00182d3002a) (w 0xa4c197815b1295 0x23e0008a8f159a 0x20c04788d70109 0x225c1cf84870902)) (q (w 0x1c403d805f05e6 0x7c276804f03fe 0x67c036802907ea 0x5400d84010076) (w 0x17e017800305a6 0xfd416983210109 0x28fc540408f8802 0x1f9c3e587811482))) (q (q (w 0x1c404780010123 0x67c03683ed03fe 0xc00a801b0802 0x20a017c029005e) (w 0x17c0ff83a100e2 0xa4169803b005e 0x6c2008015033e 0x2443ed402f8006)) (q (w 0xe540bf807b009a 0x13c21289ad00e2 0x6f40dd827703fe 0x540cf8029005e) (w 0xa6001801b0802 0xd5c2918957016d 0x12b42e7810702a2 0x10d43fc82590002)))) (q (q (q (w 0x7fc03882710cae 0x120c036819f00fa 0x100427f839510ca 0xc01480150036) (w 0x1fbc1a8813c805f 0xd54161854f0ab2 0xbb403382930696 0xbac1fa801f005e)) (q (w 0xb4c17882e904b2 0x1c4138865700ae 0x62c3fc846d0062 0xe5443284830922) (w 0x7fc027807b09fe 0x26b4036840900fa 0x540cf8029086a 0xbe001801b0802))) (q (q (w 0x274c4c8869906a5 0xbc38486f90e3e 0x24fc0ff81c300e2 0xa427f807d05d6) (w 0x100400a83f5033e 0x1c1a001c0030036 0xc0204015879a 0x26ec2c186548007)) (q (w 0x6e32186450c8e 0xbb40a4802d0b51 0x1040ca801f054e 0xa60b580030176) (w 0x1f3c11b839b0919 0x104001820d136e 0x1f9c25a871d005f 0x1a3c13440318e46))))))) (q (q (q (q (q (q (w 0xee001801f1112 0x19c29683e3028d 0xba453b85ed0b66 0x1c741fc84330e3e) (w 0x32415d8629097a 0x9bc35686090cae 0x136423b8233046a 0xd9c1c7836f09aa)) (q (w 0x654245848d07ea 0x127437c86470dbe 0xec392801f0006 0x1822026c7090062) (w 0x1ab4295811f0126 0x844106822b0d8a 0x127401d8725009a 0xc32387090062))) (q (q (w 0x13640b8a8e8063 0x123411982391505 0xc00f888909ee 0x1d4c1fc808480af) (w 0xe6c080405f87ea 0xe5c082406d871e 0xe6c081407b81f6 0x8f4117848d071e)) (q (w 0x2a3a03dc00300f6 0x1f61b88a830472 0x1407f83b5006d 0xd944408a8f13ce) (w 0x8ec11e8231031a 0x8dc119804c806f 0x84403e404d8422 0xda03ec003009a)))) (q (q (q (w 0x1f412f848d13e2 0xc108804d00f6 0x2904151858e806f 0xfe4012404d950e) (w 0xe8407f88970672 0x2a0c24783f5009a 0x124424e8231047a 0x5640188003031a)) (q (w 0x1f60b784ad0082 0x63419c81110049 0xc0a012c0310006 0x9c1de401d803a) (w 0x7419c811109da 0xc0c6807b00fa 0xdc02081590062 0x74012402782de))) (q (q (w 0xfd41c7839b01fa 0x8d41378795091a 0xc01382370456 0x15a00ec16f0082) (w 0xc0b7801d0942 0x164c40e8080803b 0x16bc366402587e2 0x9445086930d82)) (q (w 0x253c1ee87ca804b 0x70c0ed83bd004a 0x1fc01681fd0312 0xe3c1cd837100da) (w 0x8cc11c83f506ce 0x123422d82930552 0x210c27b803b0b82 0xc4001801f1112))))) (q (q (q (q (w 0xad400e804102b2 0x1040888752804b 0xc1b885fc804f 0x15e012805e806f) (w 0x122c10182110079 0x564018800300ae 0x14aa012c025095a 0xc012803d84de)) (q (w 0x21b412188ee804b 0x2a1c21586b90c62 0x107c0ff40578fb6 0x344200839f00fe) (w 0x15c547837100b2 0x8f411b8231003a 0x12b402683a10476 0x12842488041093a))) (q (q (w 0xc40ac8003004a 0xb40d981fe80af 0xc244f3810100fe 0xe8402b811311be) (w 0x12844f884ad009a 0x124424e8237047a 0x634020801d004a 0x760ac80310006)) (q (w 0x13454e82a31291 0x1244013402584ea 0x740ac8031004a 0x161433e4025895a) (w 0x2a1c520878110ee 0x5640128a810f96 0x9600e880b0002 0xfe416182790101)))) (q (q (q (w 0xa4c40583f50ea6 0x210c27b85c108b6 0x7c01284a11112 0x9600e81590006) (w 0x2b416a814d0781 0x153c29187bb065a 0x96411982c3151e 0x12341b3838f09b2)) (q (w 0xdc00e800102b2 0xec2568003093a 0x26c24a4027804a 0x21cc2ca8115044a) (w 0x5c1d0838f07de 0x9c108822b09b2 0x7400081590062 0xec2568003093a))) (q (q (w 0xa8c3694017804a 0x2a3a00ec7ff0c3e 0x5c149801d0422 0x9424e80370076) (w 0x12844c140178006 0x6240d481f8803b 0x84c108819103c6 0x51a012c231056a)) (q (w 0x7f2011c0450046 0x8c57c81470092 0x8b41178211004a 0x7c00b81110426) (w 0x8e02080030462 0xe2c24a8b030b29 0x1d4c26c83a1022a 0x740188023044a)))))) (q (q (q (q (q (w 0x844118801f002e 0x50a011c0030456 0x5540114025808e 0x8bc1168213004a) (w 0x7c00b80030422 0x14ac31c804a8047 0x84411580230fb6 0xc00b801d0462)) (q (w 0x6c3264023803e 0x18ec31e8299097a 0x18e4327401b8caa 0x97c1fa83670b5e) (w 0xa2c0e187db1166 0x19141c1801b054e 0x5437b401b8c86 0xd9c3fb8780802b))) (q (q (w 0x9e3a983c11302 0x23ec1b3820b0f01 0xe84020839f03b2 0x164c0a7838b0186) (w 0x9c2c687bb0a5a 0x1d4c54382f3079a 0x27c40c487cb1502 0xc400f801d0036)) (q (w 0xa3409281070fc2 0xc153828b0386 0x4c201bc023002e 0x228447f403b87f6) (w 0xd9c459803b05aa 0x164420b403b84be 0x26ba022c11507f2 0x53c0ae852909c2)))) (q (q (q (w 0xf3435582d50c0e 0x64401d8015008a 0x22cc14681070516 0x135421484d904de) (w 0x97c0bb838f093a 0xa9c14680371166 0x7c00e80230036 0xde0018031002e)) (q (w 0x96424e852b0c0d 0xa644908a8113c6 0x6c35587170d86 0x5c00f801d0046) (w 0x2a8a01dc0370006 0x2c841df8495063a 0x27cc26c404592b2 0x11438387cb0142))) (q (q (w 0x122c2468367071e 0x74011801b0322 0xc0188017003e 0x1f0c50a4045806e) (w 0x2a2c08f8299004e 0x124424e87cb150e 0x74011801b008a 0xc0188017003e)) (q (w 0x1e8c01d4027806e 0x9e01880270dee 0xe3c5338a5909a9 0x122c246850907f2) (w 0x89401d849d0aaa 0x5401187171502 0xc00b801d004e 0x28a01dc031003e))))) (q (q (q (q (w 0x9bc20d80410f06 0x1ac26c84d500e2 0xfd41fc8367071e 0x2a1c24e848b091a) (w 0x9c01d83cd022a 0x74018801b006e 0x8c00f8003002e 0xc24e803c8037)) (q (w 0x19c34f807a804f 0x12340a484a3046e 0x554011819506fa 0x9c4f880bb0ee2) (w 0x5c00e801b0cae 0x92011c01f0006 0xdc454180290466 0x9c4f880230736))) (q (q (w 0x5543b886570176 0x7c00b801d0036 0x150421640178006 0x94c119825705a2) (w 0xc00b820d0736 0x177446f81888037 0x10041b882d10082 0xe6c12982370916)) (q (w 0x7600b8003041a 0x100425a8a5b0f25 0x5c017801c8047 0xa60218a62804f) (w 0x6c012802702e1 0x8cc11a837114a2 0x5c106839b04a6 0x5a00dc01f0006)))) (q (q (q (w 0x27343c74027805e 0x743c48aa70ffe 0x6c0008a8f004e 0x94c11b823309ee) (w 0xe3c1cd837108ee 0x195c1068031003e 0x600b800314a2 0x942ce852d0659)) (q (w 0x6e32b8171154e 0x2a6454e810f0161 0x164c1f789491296 0x12b419685250a46) (w 0x148c2c98aa0803b 0xbc0114025829e 0x51c0838025140a 0xa400d801d00b6))) (q (q (w 0x94c2a480c3155e 0x8f425089f1136a 0x12343b7848f046e 0x294432b800106fa) (w 0xc0188017041a 0x34c5174001803e 0x2842001c265019e 0xb41c8401780e2)) (q (w 0x8d407e401b80f2 0x273455d401d8206 0x8e0d18214803f 0x2ac2012c1bd0849) (w 0xdac50140278002 0x26041df8019007e 0x1fbc3dd8953069a 0x40154019863a)))))))) (q (q (q (q (q (q (q (w 0x1f3a017c4bb0053 0x9040ab40318456 0xee0d48966806f 0x1f5a01ec4b30c25) (w 0x258a01fc3c90796 0xaa021c2d3059e 0x1f1c0134045891e 0x11c0008136808f)) (q (w 0x15fa023c1d90003 0x4da024c07900ee 0x160c3a6404b9252 0x12c45583210526) (w 0x1bcc000802703ea 0x28fc318812500f2 0x1c438a86530e0a 0x17cc02480470e8a))) (q (q (w 0x73c3e340018e46 0xaa024c041008f 0x11d411f404b8422 0x15e23a83fc809b) (w 0xffa02cc475115d 0x11d4255405f88ea 0x1b62cc802a80d7 0x29e203dc4750add)) (q (w 0x207c015407d88ea 0x20623a8ab080ff 0x2932041c4751569 0x11d4571408588ea) (w 0x24623a8136811f 0x87a049cb150055 0x1fe4015409788ea 0x28623a84608137)))) (q (q (q (w 0xaa051c475066d 0x11d4297402b8fbe 0x29e18e83a2814b 0x1fbc00c82fd12a1) (w 0xfc422e859307ce 0x1aa435586b50d76 0x12ec352865b0d5a 0xe8426d40198972)) (q (w 0x27c09781448157 0x2b60c6843c813f 0x164c3dd85a50d69 0x162c35483a107de) (w 0x17fc35681650d56 0x1a9c1e383b7122e 0x25604a861d0d62 0x13fc42881cb0149))) (q (q (w 0x1aaa052c925072a 0x164c23c87bb11d6 0xa8c1ec89190b1e 0xe8453f80a50d76) (w 0xedc4d980950c3a 0x10404886ad0c76 0x18741e786aa812b 0x4340708a88815f)) (q (w 0x14b428f82c30c76 0x2bc1f7859d0ab2 0x59c04883b70bfe 0x1a8c30e82970742) (w 0x2ab204ac6ad012a 0xedc04840af85be 0xc5c4cf80408163 0x157c27484791132))))) (q (q (q (q (w 0x16543e883cd0526 0x2bc436f40b58716 0x152004c009001e 0x245c04840558026) (w 0x5da05bc6b10d4e 0xee4b088710076 0x1ad40268a590841 0x165c48285090076)) (q (w 0x182c1c58a7f016a 0x29fa01dc6ab0d52 0xec35d83df014a 0x1ab404a83a1072a) (w 0xee2f28687016e 0xec05b80b1015d 0xbe442382808077 0x14341e285bd08fa))) (q (q (w 0x14242c987bb0b3a 0x2b3a04ac89d0b2e 0x119427c84550526 0x25418b831d0d6a) (w 0xf1c1e6803f0d76 0x143435186a50d5e 0x256305889d0b3a 0x260423e81c90509)) (q (w 0x140c29c80951642 0x31428687bb09f6 0x2274447859d0b26 0x1aa403a807306be) (w 0x47c30586a50cb6 0xec35183b70bfe 0xe8435680b70c76 0x2543d98020812b)))) (q (q (q (w 0x1ab430583a1023e 0x1aac01d86a30c76 0x764026403b8122 0x196204aca57116e) (w 0xe41a1806f05be 0xe61f681ff06ea 0x28aa021c0431341 0xae0ca802b0a3a)) (q (w 0x28ac205838f0135 0xac02087a50e52 0x2c4a037c40b0812 0x278204dc9ed076e) (w 0x12ec35887a50972 0x64c0c78409032a 0x10403780a58816 0xfbc12c80aa80df))) (q (q (w 0x17642ac87b11242 0xf3427288210bb6 0x102c20787290e1a 0x1bc34282990e36) (w 0x1b240c98195031e 0xaa037c9550e5a 0x1024052806f0f4a 0x1cd2015c0410816)) (q (w 0x1b435884b70136 0x103c2048041014a 0x1b6174802b8056 0x42037c02b0ecd) (w 0xac00640118056 0x1e0158006801b 0x12a204dc02b122d 0xac47840a58056)))))) (q (q (q (q (q (w 0x2be01585c68157 0x266a058c02b125d 0xac4d240b58056 0x2fe01589b8816f) (w 0x271a060c02b140d 0xac03e40c98056 0x32e01581d080fb 0x65a046c02b0119)) (q (w 0xac02a40cd8056 0x1563a786d48057 0x33e01484b90dc9 0x15cc2d689d50895) (w 0xb1c16286d50e9e 0x1a940d386dd0596 0x36e067868b005e 0xb1c162857900a9))) (q (q (w 0x69c48140558dba 0xbc352868b019e 0x9ac4ba80ae81bb 0x30c3e788e30456) (w 0x12cc37880dd02a6 0x1b7431f81610052 0x1a2c01786a5034e 0x14b406d86e9019e)) (q (w 0x4740a8402f80aa 0x3144d1405580e6 0x9ac05040cf805e 0x4c00440db886a) (w 0x258441b805881bb 0x209c41880c880b3 0x3860388041002e 0xf7c15780611611)))) (q (q (q (w 0x1374050809b075e 0x85456d85630372 0x1b9c031826b0342 0x282c05b40619012) (w 0x18ac404806113c2 0x1c3c08f810f0d96 0x41c0408a7f0c9a 0xaac0e9809680c3)) (q (w 0xf343da89208103 0x26e0178502812f 0xb5a050c02f0fad 0xbc27d40b7805e) (w 0x3ae017846281cb 0xeb2076c02f02ad 0xbc01f40ef805e 0xbe0178036807f))) (q (q (w 0x3b201bc1910101 0x2063b483f10796 0x15a2078c26d1591 0x238c02040f3834e) (w 0x14c554863681eb 0x1e603c897e80a7 0x3fa07bc4bb0c15 0x182c1db80d704da)) (q (w 0x55425984bb0ba2 0x2bac54880bd0052 0x22402d8af081f3 0x2bac5488155010e) (w 0x5ea044c77100f2 0x26435340938126 0x5ec166817f0976 0x79403f81de81f7))))) (q (q (q (q (w 0x5fc07d80930442 0x1fe0bd82cf059a 0x5fc0bd82cd0131 0x72c0dc80cc8127) (w 0xb344728a43084e 0x26402580448133 0x5ec03f84bb05a2 0x116049865d02fe)) (q (w 0x1142b184b90051 0x182c06e81e0808b 0x177400980448097 0x2324052404583c2) (w 0x133c211407f809a 0x24dc0e7879f009a 0x69c564826b04ce 0x12cc32686530f8e))) (q (q (w 0xa402084b914f6 0x99c49a863c8127 0x2b241a082930532 0x1564326865301d2) (w 0x1042ce84b90966 0x190c3208029114e 0x24c32a8647130e 0x24c53d80288127)) (q (w 0x16420d87e28127 0xc601888e280b3 0x11204cc1a706e6 0x69c0e581d7016a) (w 0x1e7c3e340a58f8e 0x1b040278ac4816b 0x1c1c00a8a5f0ee6 0x9b42678605016a)))) (q (q (q (w 0x272c47187cf04b2 0x13243d2809906e6 0x1be436b804d11f6 0x12ec35481a7010a) (w 0x103200ac0290106 0x69c264809912ea 0x3364de8ac88133 0x1aa400a8099008e)) (q (w 0xa404184bb010a 0xa40668056802b 0x95402780d8808f 0x20e0e5831080af) (w 0x42200ac0150081 0x952042c89b072e 0x167c03f4099929a 0x8a03fc02910a6))) (q (q (w 0xda2011c43904d6 0x82066c15100ea 0x8c06d405180a2 0xd7c087805081b3) (w 0x74c4a9862c81b7 0x82406c80c901c2 0x41c00f828d051e 0x188c07480510526)) (q (w 0x16742ac835f0c62 0x7e44e85930fde 0x32c0d582931449 0x22fc21380e91012) (w 0x1343a286eb0d9a 0x2fc0d180248197 0x9640482ff0182 0x114422a81cf008d))))))) (q (q (q (q (q (q (w 0xbbc17c845b0082 0x197c36880cf0ad6 0xc5c17580cb004a 0xd444a980c3018e) (w 0x12cc25c81530fe2 0x1fbc2ac835f0052 0x1542cb85090b26 0x5444e859d0a5a)) (q (w 0x96049811f020e 0x940a680f30081 0x16741af809300a2 0x292012c015113a) (w 0x7a023c04101b2 0x24c25980db004a 0xa1200fc0150052 0x1b2c39d81c3014e))) (q (q (w 0x21144998ad1002e 0x10403886e713c2 0x26403d8252804b 0x20c40128267015a) (w 0x53c03880c30082 0x7c01380610042 0x14b428687bb103a 0x22741af859d0b26)) (q (w 0xa425c80150126 0x152c0c082a4803f 0xf341e580ed005e 0x14840504021818e) (w 0xd441a782ef0632 0x841f885930fde 0x54c06380e30586 0x156429680550f16)))) (q (q (q (w 0xd7c0ad83a9074a 0x10c407588948043 0xfc405b83cd0b4e 0x16742e189530402) (w 0xea41d280210af2 0x1ef41b4402186be 0x274293402587e2 0x53c1b582050166)) (q (w 0x3b401780e50a0e 0x18401283cb007e 0x1040ff81a70ce6 0x84038807300ea) (w 0xea425984b906be 0x154067814e8043 0x24c010801e804b 0x1a8a00fc029002a))) (q (q (w 0x137c49080190086 0x8616182930976 0x268404a824700f9 0x1a9c0488a7f1266) (w 0x31404d402f8976 0x1e2c3ae853300ea 0x1aec01786a304c2 0xb0c02082930042)) (q (w 0x15425d865b04b2 0x247400b89de805f 0x1a541f2885103ce 0x8200bc30b0d4e) (w 0x5c35d84e7057e 0x25a41b0833f0082 0xc2c2488435040e 0x1f4401784d909ba))))) (q (q (q (q (w 0x16542ac852d0fde 0x29fc1f8859d0b26 0xd7c25d803b0122 0x153c08f8b18802f) (w 0xa4c3d782c30d46 0x119408583e50386 0x9640da830506c2 0x10d445a84dd009a)) (q (w 0x1874134807f00fa 0xf1c1e683cf0d76 0x1a9c00a8093002e 0x7c53f80910076) (w 0x20200bc0290976 0x47c29187b1004a 0xb0c351854f0aae 0x119427c82930f5e))) (q (q (w 0x129421282f100da 0x22d443281b5009a 0xf1c1348273086a 0xd7c353865b0126) (w 0x7c53f80910076 0x5406f80290976 0x14b4017402184b2 0xd7c1f8859d0ab2)) (q (w 0xf3401086ba804b 0x7c00a8093004a 0x1a8a010c0290976 0x1f44020891b00b2) (w 0x642ce85950ab2 0x29fc35d83cd07e2 0xd7c25d803b0122 0x17940348086804b)))) (q (q (q (w 0x18740b6815b00e2 0x1294428806d0b3e 0x10cc21a80250d2a 0x5c01084d909ba) (w 0x37c00a809306be 0xec353809114fe 0x5e01484bb003e 0x1e2c30e80370d45)) (q (w 0x167429683a702b6 0xf341af88a70032 0x15a00cc4bb0d76 0x69c3d280b5099e) (w 0x1240268041003f 0x12cc38a86db0043 0x5c35584b90e1e 0x3d2017c0290976))) (q (q (w 0x2a541338a9b072e 0x12ec3558023005e 0x5c38a84b90e1e 0x1b0a011c0290966) (w 0x13c0e18045098a 0x9640d387c7014a 0x62c02081a700ae 0x12e438786db0126)) (q (w 0x1c5c01484bb0d56 0x2a52011c0170046 0x212017c26704d6 0xa40d388e3042a) (w 0xbc01fc041006f 0x1aac38787150046 0x12cc25d84b9002e 0x1c2a640178052)))))) (q (q (q (q (q (w 0x3606c8011001a 0x12cc3998267007d 0x5c35784b90e4e 0x82011c0290976) (w 0x1ccc011800d0dc2 0x1abc25c87270966 0x3601480170976 0x3439b83cd07cd)) (q (w 0x5c20184050e16 0x3c4020400d802a 0xbc4219872a802f 0x17ec301807f0156) (w 0x3401f826b04ce 0x17401c4021802e 0x56c03880410bbe 0xd7c010816d0bee))) (q (q (w 0x17ec30380150126 0x3401f826b04ce 0x15640414021802e 0x25c2ce80410c02) (w 0xf34301835f114e 0x9ac2fd80210c2a 0x181c01f825904ce 0x860068015002e)) (q (w 0x28a011c4b90c19 0xedc587839f1146 0x35c13680d30f4e 0xa401080230082) (w 0x8e0138021801a 0x73c03584f500a5 0x1c43e382930532 0x47c17581ff0562)))) (q (q (q (w 0x24c04786d1073e 0x2bc4fc81a7002a 0x35c01880630f9e 0xa425987150082) (w 0xbc00081fe805f 0xa401181a70966 0x1ff2000c0410042 0x41ca8027130a)) (q (w 0x6010804100c6 0x84000803d0051 0x12ec2ff4001801a 0x214442986b48043) (w 0x187417d8a2112a2 0xf341e780ef0d76 0xfcc10083c706f6 0x148c2ba859307e2))) (q (q (w 0x2142011c6af0a52 0x1aec30e8a2100fe 0x1a9c1e383cd079e 0xec53f868d0d56) (w 0x9e01480910976 0x29cc0388ad10d69 0x2794351402f82b6 0x2324066804d023e)) (q (w 0x187403f80ab05ee 0x1045108851005e 0x8c35386af0cb6 0x1aac01d8a7f0d1a) (w 0x1fd425d84b30122 0x8401383f10b2a 0xa40498015001a 0x6435540238002))))) (q (q (q (q (w 0x9426e40198976 0x8c00c807d04de 0x244355803b0d1a 0x401084bb14fe) (w 0xa40498015001a 0x7a000c01506be 0x276439281cf009a 0x964133807101ce)) (q (w 0xdc3e3834103fe 0x12cc38e8723034e 0x12ec35686df0972 0x401480930e12) (w 0x3602080010d8a 0x3200ac0a50081 0x1c742598723008e 0x6600080290972))) (q (q (w 0x1c7400c818d0029 0x400680290972 0x3425d86ac801b 0x1c8a000c0010052) (w 0x12cc38e86ad002e 0x432b84b90976 0x2bcc146400d8052 0xaa002c005041e)) (q (w 0xcc05c849b00ce 0x1406481590ee2 0x40aa88cb138a 0x1a002c041001a) (w 0x1dc4578819d0036 0x1e020815502b2 0x74037806709dd 0x2bc400480d5005a)))) (q (q (q (w 0x1c3b8807902b2 0x104006800102aa 0x24140ac4005800a 0x160208001000a) (w 0x2600081610019 0x104320800314f5 0xaa001c0290012 0x19403380b10066)) (q (w 0x1c3b8815902aa 0x400680410006 0x2ac07c83e08013 0x2e4068808d006a) (w 0x14004809f0ee2 0xc003801302aa 0x56000800d02b2 0x21c0fa84bb0095))) (q (q (w 0x541a2833f03e6 0x23405480330022 0x2e40048ae9013e 0xc003801301a2) (w 0x1dc40ac81550052 0x4002800d0082 0xd405e806c8007 0x13bc09f808b067e)) (q (w 0x16c03b8af90112 0x1dc4001800f0016 0x34000815502b2 0x12cc2e840038082) (w 0x17c0fe8295000b 0x1dc403b80290006 0x12004c0410002 0xa40048005876e))))))))) (q (q (q (w 0x2ec06440098002 0x13bc0fe81410066 0x16c03b815515f2 0x1dc42281590ee2) (w 0xc02080010ee2 0x14ac31940098012 0xc116823b1326 0x1407f40038002)) (q (w 0xc00380d10172 0x340ac800902aa 0xa2001c0010052 0x9b407b40058966) (w 0xa400180050ba2 0x86570002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h95 h107 h111 h119 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z388,(R (R Z1470 u31 31) u61 61),Z2946,Z4014⟩,⟨Z615,(R u34 Z1810 34),Z3323,(R Z4109 u103 103)⟩,⟨(R u18 Z887 18),(R u98 Z2148 98),Z3706,(R u18 Z887 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1286,(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨(R u65 Z440 65),(R u32 Z1513 32),Z2998,(R Z4033 u23 23)⟩,⟨Z637,Z1872,Z3458,(R Z4138 u112 112)⟩,⟨Z951,Z2223,Z3767,Z951⟩⟩,⟨⟨(R u1 Z211 1),Z1341,Z2700,(R Z3968 u79 79)⟩,⟨(R Z510 u66 66),(R u32 (R u24 Z1620 24) 32),Z3071,(R Z4053 u103 103)⟩,⟨Z719,(R u98 Z1943 98),Z3589,Z4157⟩,⟨(R Z1021 u88 88),(R (R Z2299 u47 47) u61 61),Z3831,(R Z1021 u88 88)⟩⟩,⟨⟨Z282,(R u32 Z1406 32),(R u56 Z2767 56),Z3986⟩,⟨Z568,(R u98 Z1736 98),Z3197,Z4089⟩,⟨(R u32 Z787 32),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3635,(R u32 Z787 32)⟩,⟨Z1072,(R (R Z2376 u109 109) u112 112),(R (R Z3897 u8 8) u79 79),Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1262,(R u98 (R u82 Z2577 82) 98),(R Z3931 u112 112)⟩,⟨(R Z404 u88 88),(R Z1494 u95 95),(R (R Z2959 u123 123) u125 125),(R Z4018 u23 23)⟩,⟨Z619,(R u98 Z1828 98),Z3335,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z903 82),(R u98 Z2158 98),Z3738,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1305 18),Z2647,(R Z3952 u112 112)⟩,⟨(R u65 Z449 65),Z1533,Z3007,(R Z4038 u103 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1904 u103 103) u109 109),Z3464,Z4142⟩,⟨Z962,Z2241,Z3800,Z962⟩⟩,⟨⟨(R u65 Z226 65),(R Z1362 u31 31),(R (R Z2724 u55 55) u61 61),(R Z3973 u79 79)⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R u59 Z3081 59),Z4058⟩,⟨Z723,(R u98 Z1950 98),Z3596,Z4165⟩,⟨(R (R Z1046 u22 22) u23 23),Z2330,Z3856,(R (R Z1046 u22 22) u23 23)⟩⟩,⟨⟨Z289,Z1428,Z2789,(R Z3997 u109 109)⟩,⟨Z588,(R u98 (R Z1745 u66 66) 98),(R (R Z3201 u61 61) u64 64),Z4093⟩,⟨(R u32 Z796 32),Z2070,Z3644,(R u32 Z796 32)⟩,⟨(R u82 Z1108 82),Z2446,(R (R Z3906 u8 8) u103 103),(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1268,Z2594,Z3937⟩,⟨(R u1 Z411 1),(R (R Z1499 u95 95) u125 125),Z2965,(R (R Z4024 u23 23) u109 109)⟩,⟨Z625,(R u98 Z1839 98),Z3359,(R Z4128 u109 109)⟩,⟨(R u82 Z910 82),(R u107 Z2198 107),Z3756,(R u82 Z910 82)⟩⟩,⟨⟨Z176,(R u82 Z1323 82),(R Z2671 u20 20),Z3959⟩,⟨Z459,Z1545,Z3017,Z4043⟩,⟨Z694,(R u34 Z1916 34),Z3491,Z4148⟩,⟨Z966,(R u107 Z2253 107),Z3808,Z966⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3978 u79 79)⟩,⟨(R u107 Z542 107),(R u98 (R u65 Z1694 65) 98),Z3113,Z4063⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1983 u47 47) u55 55),Z3615,(R (R Z748 u31 31) u47 47)⟩,⟨Z1057,Z2335,Z3873,Z1057⟩⟩,⟨⟨Z300,Z1440,(R Z2805 u120 120),Z4003⟩,⟨Z597,(R u107 Z1780 107),Z3223,Z4099⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u107 Z2106 107),Z3680,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1121 82),(R (R Z2459 u47 47) u64 64),(R Z3915 u8 8),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1277,Z2623,Z3942⟩,⟨(R u1 Z424 1),(R u32 Z1504 32),Z2992,(R Z4028 u23 23)⟩,⟨Z631,Z1854,Z3439,(R Z4133 u112 112)⟩,⟨Z917,(R u111 (R u107 Z2207 107) 111),Z3762,Z917⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),Z2693,(R (R Z3963 u23 23) u79 79)⟩,⟨Z486,(R Z1549 u96 96),(R u63 (R u59 Z3029 59) 63),Z4048⟩,⟨Z709,(R u98 Z1936 98),Z3524,Z4152⟩,⟨(R u82 Z1000 82),(R Z2275 u112 112),Z3826,(R u82 Z1000 82)⟩⟩,⟨⟨Z244,Z1394,(R (R Z2752 u119 119) u125 125),(R Z3982 u23 23)⟩,⟨(R u107 Z554 107),(R u98 Z1730 98),(R (R Z3120 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨(R u32 Z780 32),(R u56 Z2014 56),Z3619,(R u32 Z780 32)⟩,⟨Z1064,Z2345,Z3878,Z1064⟩⟩,⟨⟨Z332,(R Z1445 u96 96),(R u59 Z2915 59),Z4008⟩,⟨Z607,(R u34 Z1800 34),(R (R Z3227 u125 125) u128 128),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2125 34),Z3688,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2525,(R Z3919 u79 79),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨(R Z400 u88 88),(R (R Z1471 u31 31) u61 61),Z2947,Z4015⟩,⟨Z616,Z1824,Z3325,(R Z4111 u103 103)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z2151 98),Z3726,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R (R Z2642 u119 119) u123 123),Z3948⟩,⟨(R u65 Z443 65),(R u32 Z1516 32),Z3001,Z4034⟩,⟨Z638,Z1877,Z3460,(R Z4139 u112 112)⟩,⟨Z952,Z2235,Z3773,Z952⟩⟩,⟨⟨(R u1 Z212 1),(R u59 Z1345 59),Z2710,(R (R Z3969 u79 79) u103 103)⟩,⟨Z512,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u59 Z3074 59),(R Z4055 u109 109)⟩,⟨Z720,(R u98 Z1944 98),Z3591,Z4159⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),Z3832,Z1023⟩⟩,⟨⟨Z283,(R u32 Z1413 32),(R Z2778 u22 22),Z3992⟩,⟨Z575,(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),Z4090⟩,⟨(R u32 Z789 32),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3639,(R u32 Z789 32)⟩,⟨Z1074,(R (R Z2377 u109 109) u112 112),(R (R Z3900 u8 8) u23 23),Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1264,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨(R Z405 u88 88),(R (R Z1495 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R Z4020 u23 23)⟩,⟨Z620,(R u98 Z1836 98),Z3337,(R Z4125 u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3739,(R u82 Z906 82)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u20 20),(R u82 Z1316 82),(R u56 Z2652 56),Z3955⟩,⟨(R u65 Z450 65),Z1534,Z3013,(R Z4040 u109 109)⟩,⟨(R (R Z667 u79 79) u109 109),Z1905,Z3465,Z4143⟩,⟨Z963,Z2242,Z3801,Z963⟩⟩,⟨⟨(R u65 Z227 65),Z1369,(R (R Z2726 u55 55) u61 61),(R Z3974 u79 79)⟩,⟨Z520,(R u34 (R u1 Z1669 1) 34),Z3085,Z4059⟩,⟨Z726,Z1955,Z3604,Z4166⟩,⟨Z1051,Z2331,Z3861,Z1051⟩⟩,⟨⟨Z293,Z1429,Z2799,(R Z3998 u109 109)⟩,⟨Z590,Z1746,(R Z3202 u61 61),Z4094⟩,⟨Z814,Z2083,Z3651,Z814⟩,⟨(R u82 Z1109 82),Z2448,(R (R Z3908 u8 8) u109 109),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1271,(R u59 Z2596 59),Z3938⟩,⟨(R u1 Z420 1),Z1500,Z2966,(R (R Z4025 u23 23) u112 112)⟩,⟨Z627,(R u98 Z1841 98),Z3405,(R Z4130 u109 109)⟩,⟨(R u82 Z912 82),(R u107 Z2200 107),Z3758,(R u82 Z912 82)⟩⟩,⟨⟨Z184,(R u82 Z1325 82),Z2681,Z3960⟩,⟨Z462,Z1546,(R u63 (R u59 Z3019 59) 63),Z4044⟩,⟨Z695,(R u34 Z1918 34),Z3495,Z4149⟩,⟨Z967,(R u107 Z2257 107),Z3809,Z967⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),(R Z3979 u79 79)⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),Z3117,Z4064⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1984 u47 47) u55 55),Z3616,(R (R Z749 u31 31) u47 47)⟩,⟨Z1058,Z2339,Z3874,Z1058⟩⟩,⟨⟨Z315,(R Z1441 u96 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4005⟩,⟨Z603,(R u107 Z1792 107),(R (R Z3224 u125 125) u128 128),Z4100⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2115 u109 109),Z3682,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1126 u88 88),(R (R Z2460 u47 47) u64 64),(R Z3916 u8 8),(R Z1126 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1280,Z2624,(R Z3943 u23 23)⟩,⟨(R u1 Z426 1),Z1507,Z2994,(R Z4029 u23 23)⟩,⟨Z632,Z1855,Z3451,(R Z4134 u112 112)⟩,⟨Z948,(R u111 (R u107 Z2209 107) 111),Z3763,Z948⟩⟩,⟨⟨Z194,(R u82 Z1332 82),(R Z2695 u120 120),(R Z3964 u79 79)⟩,⟨Z497,(R Z1550 u96 96),(R u63 (R u59 Z3031 59) 63),Z4049⟩,⟨Z715,(R u98 Z1937 98),Z3553,Z4153⟩,⟨(R u82 Z1010 82),Z2285,Z3827,(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R u32 Z1395 32),Z2753,Z3983⟩,⟨(R u107 Z558 107),(R u98 Z1731 98),(R Z3121 u123 123),(R Z4084 u109 109)⟩,⟨Z781,Z2016,Z3620,Z781⟩,⟨Z1065,Z2354,Z3879,Z1065⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z1446 u96 96),(R u59 Z2926 59),Z4011⟩,⟨Z612,(R u34 Z1801 34),Z3317,(R Z4106 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2128 34),Z3697,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1178 u88 88) u119 119),Z2537,Z3921,(R (R Z1178 u88 88) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1245,(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103)⟩,⟨(R Z402 u88 88),(R (R Z1473 u31 31) u61 61),Z2948,Z4016⟩,⟨Z617,(R u98 Z1826 98),Z3327,(R Z4112 u103 103)⟩,⟨(R u82 Z901 82),(R u98 Z2154 98),Z3733,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨(R u65 Z446 65),(R Z1525 u22 22),Z3003,Z4036⟩,⟨Z650,Z1888,Z3462,(R Z4140 u112 112)⟩,⟨Z960,Z2236,Z3774,Z960⟩⟩,⟨⟨(R u65 Z221 65),(R u59 Z1351 59),(R (R Z2721 u55 55) u61 61),(R (R Z3971 u79 79) u109 109)⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),(R u59 Z3075 59),(R Z4056 u112 112)⟩,⟨Z721,(R u98 Z1948 98),Z3594,Z4160⟩,⟨Z1043,(R (R Z2302 u47 47) u61 61),Z3849,Z1043⟩⟩,⟨⟨Z287,Z1423,Z2787,(R Z3993 u103 103)⟩,⟨Z579,(R u98 Z1740 98),(R (R Z3199 u61 61) u64 64),Z4091⟩,⟨Z790,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3641,Z790⟩,⟨Z1075,(R (R Z2378 u109 109) u112 112),(R Z3901 u8 8),Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1265,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z406,(R (R Z1496 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4021 u23 23)⟩,⟨Z621,(R u98 Z1837 98),Z3339,(R Z4126 u109 109)⟩,⟨(R u82 Z907 82),(R u98 Z2163 98),Z3741,(R u82 Z907 82)⟩⟩,⟨⟨Z172,(R u82 Z1319 82),(R u56 Z2653 56),Z3956⟩,⟨(R u65 Z452 65),Z1535,Z3015,(R Z4041 u112 112)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1910 34),Z3467,Z4144⟩,⟨Z964,(R Z2247 u43 43),Z3803,Z964⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2732,(R Z3975 u79 79)⟩,⟨(R Z536 u43 43),(R u98 (R u65 Z1689 65) 98),Z3111,Z4060⟩,⟨Z735,(R (R Z1979 u47 47) u55 55),Z3613,Z4167⟩,⟨Z1052,Z2332,Z3866,Z1052⟩⟩,⟨⟨(R Z296 u66 66),Z1430,(R Z2801 u120 120),(R Z3999 u112 112)⟩,⟨Z593,Z1752,Z3220,Z4097⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R Z2088 u43 43),Z3652,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1119 82),(R (R Z2456 u47 47) u64 64),(R (R Z3909 u8 8) u112 112),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1273,(R u59 Z2602 59),Z3939⟩,⟨(R u1 Z421 1),(R u32 Z1501 32),Z2978,(R Z4026 u23 23)⟩,⟨Z628,Z1850,Z3427,(R Z4131 u109 109)⟩,⟨(R u82 Z914 82),(R u111 (R u107 Z2201 107) 111),Z3759,(R u82 Z914 82)⟩⟩,⟨⟨Z185,(R u82 Z1328 82),Z2682,(R Z3961 u79 79)⟩,⟨Z471,(R Z1547 u96 96),(R u63 (R u59 Z3023 59) 63),Z4045⟩,⟨Z698,(R u34 Z1922 34),Z3496,Z4150⟩,⟨(R u82 Z998 82),(R u107 Z2258 107),Z3813,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R Z3980 u79 79)⟩,⟨(R u107 Z547 107),(R u34 Z1720 34),(R (R Z3118 u123 123) u128 128),(R Z4079 u103 103)⟩,⟨Z777,Z2011,Z3617,Z777⟩,⟨Z1059,Z2341,Z3875,Z1059⟩⟩,⟨⟨Z318,(R Z1442 u96 96),Z2912,Z4006⟩,⟨Z604,(R Z1795 u103 103),(R (R Z3225 u125 125) u128 128),Z4102⟩,⟨(R u18 (R u1 Z838 1) 18),Z2117,Z3684,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1167,Z2488,(R Z3917 u8 8),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1282,Z2630,Z3944⟩,⟨Z429,Z1510,Z2995,(R Z4031 u23 23)⟩,⟨Z633,Z1866,Z3452,(R Z4135 u112 112)⟩,⟨Z949,(R u111 (R u107 Z2214 107) 111),Z3764,Z949⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1334 82),(R Z2696 u120 120),(R Z3965 u79 79)⟩,⟨Z498,(R Z1552 u96 96),(R u63 (R u59 Z3036 59) 63),Z4051⟩,⟨Z716,(R u98 Z1938 98),Z3559,Z4155⟩,⟨(R u82 Z1011 82),Z2294,Z3829,(R u82 Z1011 82)⟩⟩,⟨⟨Z276,(R u32 Z1400 32),(R u56 Z2755 56),Z3984⟩,⟨(R Z559 u79 79),(R u98 Z1732 98),(R (R Z3122 u123 123) u128 128),(R Z4085 u112 112)⟩,⟨(R u32 Z783 32),(R u56 Z2017 56),Z3632,(R u32 Z783 32)⟩,⟨Z1069,Z2374,Z3881,Z1069⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1447,(R u59 Z2928 59),Z4012⟩,⟨Z613,(R u34 Z1802 34),Z3318,(R Z4107 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2137 34),Z3703,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2538,(R Z3922 u23 23),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1259,(R u34 (R u18 Z2561 18) 34),(R Z3930 u109 109)⟩,⟨(R Z403 u88 88),Z1478,Z2958,(R Z4017 u23 23)⟩,⟨Z618,(R u98 Z1827 98),Z3328,(R Z4113 u103 103)⟩,⟨(R u82 Z902 82),(R u98 Z2157 98),Z3735,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R (R Z2646 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨(R u65 Z447 65),Z1532,Z3004,Z4037⟩,⟨Z652,(R (R Z1900 u103 103) u109 109),Z3463,Z4141⟩,⟨Z961,Z2240,Z3794,Z961⟩⟩,⟨⟨(R u65 Z225 65),(R u59 Z1357 59),(R (R Z2722 u55 55) u61 61),(R (R Z3972 u79 79) u112 112)⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),(R u59 Z3079 59),Z4057⟩,⟨Z722,(R u98 Z1949 98),Z3595,Z4161⟩,⟨(R (R Z1044 u22 22) u23 23),Z2329,Z3854,(R (R Z1044 u22 22) u23 23)⟩⟩,⟨⟨Z288,Z1424,Z2788,(R Z3994 u103 103)⟩,⟨Z586,(R u98 Z1742 98),(R (R Z3200 u61 61) u64 64),Z4092⟩,⟨(R u32 Z793 32),Z2064,Z3642,(R u32 Z793 32)⟩,⟨(R u82 Z1107 82),(R (R Z2379 u109 109) u112 112),(R Z3902 u8 8),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1267,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨(R u1 Z408 1),(R (R Z1497 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R (R Z4022 u23 23) u103 103)⟩,⟨Z622,(R u98 Z1838 98),Z3341,(R Z4127 u109 109)⟩,⟨(R u82 Z909 82),(R u111 (R u107 Z2197 107) 111),Z3745,(R u82 Z909 82)⟩⟩,⟨⟨Z175,(R u82 Z1322 82),(R u56 Z2664 56),Z3958⟩,⟨Z455,Z1536,Z3016,Z4042⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1911 34),Z3488,Z4147⟩,⟨Z965,(R u107 Z2252 107),Z3806,Z965⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2733,(R Z3976 u79 79)⟩,⟨Z541,(R u98 (R u65 Z1692 65) 98),Z3112,Z4062⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1982 u47 47) u55 55),Z3614,(R (R Z747 u31 31) u47 47)⟩,⟨Z1053,Z2333,Z3868,Z1053⟩⟩,⟨⟨(R Z298 u66 66),Z1436,(R Z2802 u120 120),(R Z4000 u112 112)⟩,⟨Z594,(R Z1770 u43 43),Z3222,Z4098⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u107 Z2093 107),Z3670,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1120 82),(R (R Z2458 u47 47) u64 64),(R Z3912 u8 8),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1274,(R u59 Z2608 59),(R Z3940 u79 79)⟩,⟨(R u1 Z423 1),(R u32 Z1503 32),Z2989,(R Z4027 u23 23)⟩,⟨Z630,Z1852,Z3434,(R Z4132 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u111 (R u107 Z2203 107) 111),Z3761,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1329 82),Z2683,(R Z3962 u79 79)⟩,⟨Z472,(R Z1548 u96 96),(R u63 (R u59 Z3025 59) 63),Z4047⟩,⟨Z707,(R u98 Z1932 98),Z3521,Z4151⟩,⟨(R u82 Z999 82),(R u107 Z2259 107),Z3823,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R Z2751 u125 125),(R Z3981 u23 23)⟩,⟨(R u107 Z548 107),(R u34 (R Z1729 u2 2) 34),(R (R Z3119 u123 123) u128 128),(R Z4080 u103 103)⟩,⟨Z778,Z2013,Z3618,Z778⟩,⟨Z1063,Z2343,Z3877,Z1063⟩⟩,⟨⟨Z329,(R Z1443 u96 96),(R u59 Z2914 59),Z4007⟩,⟨Z605,Z1799,(R (R Z3226 u125 125) u128 128),(R (R Z4104 u103 103) u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3686,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2512,Z3918,(R (R Z1176 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1285,Z2636,Z3945⟩,⟨(R u65 Z437 65),(R u32 Z1512 32),Z2997,(R Z4032 u23 23)⟩,⟨Z634,Z1867,Z3456,(R Z4136 u112 112)⟩,⟨Z950,(R (R u107 Z2220 107) u123 123),Z3765,Z950⟩⟩,⟨⟨(R u1 Z205 1),Z1337,(R Z2699 u120 120),(R Z3967 u79 79)⟩,⟨(R Z509 u66 66),(R u32 (R u24 Z1617 24) 32),(R u59 (R Z3042 u43 43) 59),Z4052⟩,⟨Z718,(R u98 Z1942 98),Z3579,Z4156⟩,⟨(R u82 Z1012 82),(R (R Z2297 u47 47) u61 61),Z3830,(R u82 Z1012 82)⟩⟩,⟨⟨Z281,(R u32 Z1401 32),(R u56 Z2756 56),Z3985⟩,⟨Z565,(R u98 Z1735 98),Z3177,(R Z4086 u112 112)⟩,⟨Z784,(R u56 Z2019 56),Z3633,Z784⟩,⟨Z1070,Z2375,(R Z3895 u8 8),Z1070⟩⟩,⟨⟨Z384,(R (R Z1469 u31 31) u61 61),Z2932,Z4013⟩,⟨Z614,(R u34 Z1803 34),Z3319,(R Z4108 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2145 98),Z3704,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2539,Z3923,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
