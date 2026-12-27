import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15435874405) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96768768655502) (lf 16443482325) (lf 3211591)) (node (lf 1812111379) (lf 66524816023607) (lf 121510263619740) (lf 3539321)) (node (lf 119857371906203) (lf 1630279) (lf 68726792233005) (lf 10469998620)) (node (lf 1482925) (lf 5436465223) (lf 3547567) (lf 119859250413626))) (node (node (node (lf 900812294652559497) (lf 15704490090) (lf 900812294652559497) (lf 900812294652559497)) (lf 63225878470707) (lf 972895731106496662) (lf 3359067)) (node (lf 30238650343447) (lf 32439015923739) (lf 860261) (lf 102264245534736)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 1712305) (lf 10604183582)) (node (lf 15503646887) (lf 53331750412361) (lf 3359007) (lf 15435874368))) (node (node (lf 112710479126669) (lf 4094107701) (lf 119311441764505) (lf 3309923)) (node (lf 1253401) (lf 35738222026781) (lf 128108608643271) (lf 11678187544)) (node (lf 53328528793629) (lf 50033081294923) (lf 68727597867123) (lf 12483674170)) (node (lf 58827831877675) (lf 63228026216531) (lf 3326251) (lf 13825212494))) (node (node (lf 13892968591) (lf 31339772796951) (lf 53332555817045) (lf 3309935)) (node (lf 17044376608779) (lf 1441187618644951072) (lf 1925227) (lf 10469269532)) (node (lf 88521357631633) (lf 6241787981) (lf 68726792364093) (lf 12214362166)) (node (lf 3288702989) (lf 6241820755) (lf 3522875) (lf 14362312790)))) (node (node (node (node (lf 1237135) (lf 16241279077) (lf 1237135) (lf 1237135)) (lf 35737416572945) (lf 48934106587159) (lf 3391821)) (node (lf 3422740499) (lf 66524816023605) (lf 1585320401323098192) (lf 3391869)) (node (lf 33537319477275) (lf 12027736546106405347394) (lf 876647) (lf 102265185058846)) (node (lf 1368103) (lf 5302181903) (lf 3457297) (lf 126456320278586))) (node (node (lf 2885804043) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3539291)) (node (lf 47830836371475) (lf 11584825526706189451290) (lf 1908965) (lf 117657408552976)) (node (lf 1288047087694594062) (lf 7047094345) (lf 1666395641519816786) (lf 12482723875)) (node (lf 3825606697) (lf 14027448525) (lf 3490079) (lf 1015872))) (node (node (lf 17043571204107) (lf 7852171285) (lf 119311240331416) (lf 3228009)) (node (lf 48932092846101) (lf 68723570860061) (lf 127558852821190) (lf 10201096216)) (node (lf 35736342749201) (lf 120410416455883) (lf 68727597867061) (lf 14362722390)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 3277107) (lf 128656685744206))) (node (node (lf 82209907429036952849072140) (lf 1396146124410372118) (lf 68725718605909) (lf 3391859)) (node (lf 32437673615379) (lf 680003) (lf 59930565173323) (lf 10469507100)) (node (lf 88521290481808) (lf 6241755149) (lf 1711436585126035516) (lf 12214599734)) (node (lf 11879686315) (lf 7852466261) (lf 3440961) (lf 126458467762266)))) (node (node (node (node (lf 1630359) (lf 1015909) (lf 1630359) (lf 1630359)) (lf 97318524493969) (lf 1540279456911376406) (lf 3277139)) (node (lf 5570453523) (lf 66524279021593) (lf 1859683) (lf 3539325)) (node (lf 88521223397525) (lf 127008023060679) (lf 1941737) (lf 117658348077086)) (node (lf 11745435815) (lf 113813078204559) (lf 3375385) (lf 12483264570))) (node (node (lf 5033517067) (lf 133603213631667) (lf 53332287348761) (lf 3408225)) (node (lf 118208171548823) (lf 102816351084699) (lf 7047274595) (lf 15369109520)) (node (lf 88521357615247) (lf 7047028745) (lf 134706483716307) (lf 14630469667)) (node (lf 11879653543) (lf 14027448465) (lf 3227941) (lf 786499))) (node (node (lf 10671497359) (lf 16443154611) (lf 1558296054712582170) (lf 3178861)) (node (lf 119307817394313) (lf 103916399665309) (lf 127008761233574) (lf 10201333784)) (node (lf 35736342732817) (lf 119860593524939) (lf 134705476960436) (lf 1876142)) (node (lf 1053944579064430763) (lf 133605092925651) (lf 3408183) (lf 119861129461846))) (node (node (lf 97317584773257) (lf 828762948696850582) (lf 68725987057741) (lf 3309941)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 130307900137643) (lf 119857237147676)) (node (lf 417827) (lf 15906480331) (lf 3227907) (lf 128655075131446)) (node (lf 15906250925) (lf 7852433429) (lf 3547567) (lf 14630748250)))) (node (node (node (node (lf 40133852274697) (lf 15436021862) (lf 40133852274697) (lf 40133852274697)) (lf 11879653521) (lf 119311441649815) (lf 3408215)) (node (lf 99516339658901) (lf 101716906541208) (lf 128658297356515) (lf 86871082516496)) (node (lf 121508719763613) (lf 14430101703) (lf 15906513073) (lf 15369224222)) (node (lf 15503532199) (lf 114363102445710) (lf 3244315) (lf 14630469696))) (node (node (lf 42333143965709) (lf 1482805) (lf 66526426865689) (lf 3514795)) (node (lf 12282224791) (lf 102816283967642) (lf 57731273252903) (lf 9664659472)) (node (lf 87421510402190) (lf 14564335817) (lf 134156727894194) (lf 16241279011)) (node (lf 15637815465) (lf 1728595) (lf 3162407) (lf 983107))) (node (node (lf 113810124972175) (lf 12685058197) (lf 120960977617050) (lf 3162479)) (node (lf 7969822186296669536392) (lf 35738222010401) (lf 13282128667113555558440) (lf 133051108442136)) (node (lf 53328528744465) (lf 1679437) (lf 1693419988130136120) (lf 1425528)) (node (lf 3288703019) (lf 133055269994707) (lf 3359035) (lf 126458199326806))) (node (node (lf 7674638247921714299016) (lf 35737953558581) (lf 121510733389981) (lf 3408249)) (node (lf 120407194837147) (lf 1745101) (lf 129758144315562) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 3326211) (lf 12482773050)) (node (lf 792729753094504590) (lf 14295916693) (lf 3260741) (lf 15704342624))))) (node (node (node (node (node (lf 1171593) (lf 15436914790) (lf 1171593) (lf 1171593)) (lf 96218677297294) (lf 16443416725) (lf 3342663)) (node (lf 3422724115) (lf 66524279136297) (lf 53332555800657) (lf 3187075)) (node (lf 119859250954395) (lf 47834058006599) (lf 13429720636300764741676) (lf 10603487262)) (node (lf 1876141) (lf 5436465167) (lf 3383707) (lf 12483035194))) (node (node (node (lf 1006739467) (lf 16241328242) (lf 1006739467) (lf 1006739467)) (lf 63225610002451) (lf 118761685827734) (lf 3391835)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 893029) (lf 9664200720)) (node (lf 1302559) (lf 7047028807) (lf 129757943038128) (lf 10604216350)) (node (lf 1384489) (lf 53331750412305) (lf 3408159) (lf 15704342592))) (node (node (lf 94568470151309) (lf 3825639445) (lf 119311441666201) (lf 3342691)) (node (lf 31338296188951) (lf 68723839311931) (lf 128108608643239) (lf 100065759117336)) (node (lf 18144022437905) (lf 50032947060747) (lf 66528306159701) (lf 1425472)) (node (lf 58827831861259) (lf 50033618214931) (lf 3211569) (lf 13825253454))) (node (node (lf 113811198828687) (lf 1396146674501828646) (lf 53332555817037) (lf 3342703)) (node (lf 32437673631771) (lf 11806208974138999439392) (lf 7315742819) (lf 11678220316)) (node (lf 88521357598865) (lf 7315529805) (lf 1711436585663037532) (lf 113261912113206)) (node (lf 7315267629) (lf 7852433491) (lf 3350935) (lf 14630518874)))) (node (node (node (node (lf 1368207) (lf 16242221170) (lf 1368207) (lf 1368207)) (lf 1369121227708629008) (lf 48934106488855) (lf 3457357)) (node (lf 5570224147) (lf 35737953443865) (lf 1585320401323098144) (lf 3416479)) (node (lf 51131384569877) (lf 118211393167559) (lf 876623) (lf 10603724830)) (node (lf 56628540153895) (lf 12322785372643846045710) (lf 3522833) (lf 128655343566906))) (node (node (lf 5033287691) (lf 102816619602099) (lf 66526426882133) (lf 3244381)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 1941733) (lf 119856431841296)) (node (lf 1288047087694561294) (lf 5436416009) (lf 1666395641519816754) (lf 524323)) (node (lf 7046832169) (lf 114912858316945) (lf 3522847) (lf 13825065027))) (node (node (lf 43432789811215) (lf 12416622771) (lf 1794139) (lf 3309929)) (node (lf 84628054144109948558278664) (lf 68723839311925) (lf 127558852821158) (lf 113259898847256)) (node (lf 53328528793617) (lf 129206509478091) (lf 112434528969722038816768052) (lf 14631157850)) (node (lf 129205167038635) (lf 102158438002440724053245970) (lf 3309875) (lf 133054732320846))) (node (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 68725718605901) (lf 3424627)) (node (lf 50029859659795) (lf 811075) (lf 59930564976683) (lf 10469531676)) (node (lf 88521156264080) (lf 100344827939109294114947084) (lf 3162371) (lf 12214640694)) (node (lf 12684992683) (lf 5973385237) (lf 3473729) (lf 128657491050586)))) (node (node (node (node (lf 1630375) (lf 1876092) (lf 1630375) (lf 1630375)) (lf 11879702697) (lf 1540278906820018198) (lf 3293523)) (node (lf 1220629) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 103914654638235) (lf 14430052551) (lf 15906709681) (lf 119857371365406)) (node (lf 127005338443943) (lf 114363102478534) (lf 3424537) (lf 548928))) (node (node (lf 15944059559947) (lf 102266796671155) (lf 66526426882121) (lf 3440993)) (node (lf 12282175639) (lf 103366643826858) (lf 57731273482279) (lf 126453501706256)) (node (lf 87971601793174) (lf 14027399367) (lf 134706483716275) (lf 786467)) (node (lf 12416524455) (lf 14027432081) (lf 3260709) (lf 15435874371))) (node (node (lf 11745239183) (lf 12685090997) (lf 1558295504352788506) (lf 3244397)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 1908841) (lf 15369175064)) (node (lf 53328528777233) (lf 128656686547147) (lf 66528305946681) (lf 15436464230)) (node (lf 128654538801323) (lf 133605361361107) (lf 3424567) (lf 14362083414))) (node (node (lf 114910844690577) (lf 101167352037526) (lf 68725987057693) (lf 3342709)) (node (lf 50031738707987) (lf 1679561) (lf 129207851638955) (lf 10469769244)) (node (lf 811043) (lf 13758980237) (lf 3260675) (lf 133053121708086)) (node (lf 97318524510375) (lf 14564368595) (lf 3178821) (lf 827488)))) (node (node (node (node (lf 10268844169) (lf 15436054630) (lf 10268844169) (lf 10268844169)) (lf 1466419) (lf 118761685926086) (lf 3424599)) (node (lf 117108525703317) (lf 1531963) (lf 133056343867619) (lf 9663963152)) (node (lf 8117288054694580748428) (lf 15503843527) (lf 1908945) (lf 126454441230366)) (node (lf 12282355879) (lf 113813011087502) (lf 3391773) (lf 786496))) (node (node (lf 42334217707533) (lf 3825639475) (lf 66526963769417) (lf 3539297)) (node (lf 14429708439) (lf 1548349) (lf 6913024071) (lf 9664692240)) (node (lf 1318945) (lf 15638143177) (lf 134156727763122) (lf 983075)) (node (lf 15637881001) (lf 50033618231379) (lf 3309863) (lf 1015875))) (node (node (lf 113811198713999) (lf 16443220149) (lf 120960977551514) (lf 3211631)) (node (lf 7969822190145161576584) (lf 1441187618913452080) (lf 15638257865) (lf 10201530392)) (node (lf 53330676293657) (lf 5436448843) (lf 1693419987324829752) (lf 1425532)) (node (lf 4094009387) (lf 133055538430163) (lf 3391803) (lf 128657222615126))) (node (node (lf 7674638256168252850316) (lf 66524279136309) (lf 121510666338508) (lf 3424633)) (node (lf 120409073885339) (lf 1876173) (lf 129207784521898) (lf 128653330300956)) (node (lf 1417385) (lf 8707854109071898132620) (lf 3350935) (lf 12482797626)) (node (lf 96768768688294) (lf 14832836821) (lf 3293509) (lf 16241279072))))) (node (node (node (node (node (lf 1368201) (lf 15704342629) (lf 1368201) (lf 1368201)) (lf 1450033) (lf 9003002018649834406036) (lf 3162443)) (node (lf 5570207763) (lf 66524279136281) (lf 53332555735073) (lf 3219847)) (node (lf 119859250970779) (lf 56630687899719) (lf 15906726093) (lf 11678236702)) (node (lf 1876149) (lf 5302214727) (lf 3178765) (lf 12483076154))) (node (node (node (lf 2885787659) (lf 16241361010) (lf 2885787659) (lf 2885787659)) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3440987)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 958565) (lf 9664225296)) (node (lf 17044242358287) (lf 4899528713) (lf 1990771) (lf 1425443)) (node (lf 3288670247) (lf 53331750395921) (lf 3440927) (lf 16241279040))) (node (node (lf 112161729937549) (lf 7852204085) (lf 119311374647496) (lf 3178857)) (node (lf 48929945346057) (lf 68723570860085) (lf 128108608413863) (lf 102264782405656)) (node (lf 35736342749209) (lf 50033081278475) (lf 66528306159669) (lf 1425475)) (node (lf 10994736873683535806474) (lf 63227757748243) (lf 3162419) (lf 15369617486))) (node (node (lf 1187857) (lf 1396146674501828630) (lf 68725987057755) (lf 3482023)) (node (lf 50029859676187) (lf 581699) (lf 7315742795) (lf 100066027552796)) (node (lf 88521223381137) (lf 5436448781) (lf 1711436585663037500) (lf 117659958689846)) (node (lf 4094009357) (lf 5704933397) (lf 3375425) (lf 14630559834)))) (node (node (node (node (lf 1630351) (lf 983141) (lf 1630351) (lf 1630351)) (lf 97318524526737) (lf 1540279456911474758) (lf 3539279)) (node (lf 3422773267) (lf 66524816023593) (lf 1585320401323032608) (lf 3441021)) (node (lf 85837127663781805736280084) (lf 127007486189767) (lf 843855) (lf 10603749406)) (node (lf 1324114368224616482) (lf 114912858300615) (lf 3178773) (lf 133053390143546))) (node (node (lf 2885902347) (lf 133602945179827) (lf 53332287348809) (lf 3318163)) (node (lf 10671562903) (lf 103916399648939) (lf 2007269) (lf 9664462864)) (node (lf 1288046537603203086) (lf 7047159881) (lf 1666395641519685682) (lf 13825064995)) (node (lf 3825541129) (lf 14027448521) (lf 3178789) (lf 14362001475))) (node (node (lf 43432789794827) (lf 12685058227) (lf 1558296054712647754) (lf 3342697)) (node (lf 84628054252200188107210772) (lf 68723839311917) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 53330676293663) (lf 129207314784459) (lf 112434676543674628493180980) (lf 1425504)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 3326259) (lf 13825409102))) (node (node (lf 82209907429036952849055752) (lf 101167352135846) (lf 68725718605853) (lf 3506547)) (node (lf 32437673615371) (lf 630857) (lf 13355929156955920744490) (lf 113260167282716)) (node (lf 319523) (lf 14027432139) (lf 3187075) (lf 15369420854)) (node (lf 15906218155) (lf 7852499029) (lf 3506497) (lf 133055537627226)))) (node (node (node (node (lf 891803995751956616) (lf 128658296356966) (lf 891803995751956616) (lf 891803995751956616)) (lf 11879702673) (lf 119311441748167) (lf 3342675)) (node (lf 10182981059645284720658) (lf 101717107875993) (lf 106994141370980030466244642) (lf 83572547584016)) (node (lf 121506840682651) (lf 15503794375) (lf 1941713) (lf 10603986974)) (node (lf 12282306727) (lf 936862535504150670) (lf 3490073) (lf 13825065024))) (node (node (lf 42332338626571) (lf 133053122248883) (lf 66526426882073) (lf 3473761)) (node (lf 14429659287) (lf 103366643826842) (lf 7047274567) (lf 128652524994576)) (node (lf 87971601793166) (lf 14564270279) (lf 133605898215603) (lf 15435874339)) (node (lf 15637749927) (lf 14027399313) (lf 3309861) (lf 15704342595))) (node (node (lf 13892722831) (lf 12416622741) (lf 120410684874907) (lf 3309933)) (node (lf 7969714099905612644488) (lf 103915929829532) (lf 66527500755017) (lf 126454038577176)) (node (lf 53330676293661) (lf 128657491853515) (lf 1693419988130267224) (lf 15704899690)) (node (lf 128655344107691) (lf 133605361377491) (lf 3506487) (lf 14362124374))) (node (node (lf 6493974569610265067656) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 129758144512202) (lf 10469810204)) (node (lf 368675) (lf 14832771277) (lf 3285391) (lf 12214796342)) (node (lf 97318524510351) (lf 14832804051) (lf 3195205) (lf 1876064)))) (node (node (node (node (lf 11342651529) (lf 133056611369066) (lf 11342651529) (lf 11342651529)) (lf 32439284441139) (lf 972895731106496662) (lf 3490135)) (node (lf 1237015) (lf 33539064487963) (lf 133056612303075) (lf 11678122000)) (node (lf 8117414157133615939732) (lf 15503909063) (lf 1908913) (lf 128653464518686)) (node (lf 127005875364007) (lf 1712209) (lf 3490077) (lf 827456))) (node (node (lf 9887797121271134789642) (lf 4094074931) (lf 66526963769369) (lf 3162467)) (node (lf 118209782210711) (lf 35738222026805) (lf 6913024039) (lf 85772107743256)) (node (lf 18144022470681) (lf 8560262142083443769480) (lf 133605831098546) (lf 1015843)) (node (lf 8560118009301034123400) (lf 63227757764691) (lf 3244331) (lf 117661569302606))) (node (node (lf 11745353871) (lf 9002857885867424759956) (lf 120410617757850) (lf 3244399)) (node (lf 7969822190145161560200) (lf 1441187618913452064) (lf 15638257833) (lf 10201563160)) (node (lf 53330676293649) (lf 6241755211) (lf 68727329366109) (lf 102266795671606)) (node (lf 3020251149) (lf 1744981) (lf 3440955) (lf 133055269191766))) (node (node (lf 7674638256168252850312) (lf 35737953558569) (lf 121510666338460) (lf 3449251)) (node (lf 120409073901723) (lf 1876181) (lf 1941613) (lf 133051376877596)) (node (lf 1482921) (lf 1695823) (lf 3449251) (lf 113262180548666)) (node (lf 792729753094504590) (lf 16443449557) (lf 3342661) (lf 983136))))) (node (node (node (node (node (lf 1630345) (lf 15705350250) (lf 1630345) (lf 1630345)) (lf 35737416605713) (lf 1761367) (lf 3342667)) (node (lf 1812127763) (lf 35737953542169) (lf 53332287299617) (lf 3375485)) (node (lf 1286173) (lf 56630687948871) (lf 15906726061) (lf 100066161770526)) (node (lf 125356406571176) (lf 5302214671) (lf 3244303) (lf 15369453626))) (node (node (node (lf 1812062219) (lf 1015928) (lf 1812062219) (lf 1812062219)) (lf 92487031301390908245950482) (lf 1777753) (lf 3490139)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 1876195) (lf 113259361976336)) (node (lf 1288047087694594070) (lf 5973352521) (lf 64329148424243) (lf 12214255651)) (node (lf 7046766631) (lf 53331750363153) (lf 3473695) (lf 983104))) (node (node (lf 1171471) (lf 7852236853) (lf 119311374549144) (lf 3211625)) (node (lf 48932092846103) (lf 68723570860077) (lf 127008828350631) (lf 10201071640)) (node (lf 53328528793625) (lf 99740291179273090748661770) (lf 68727597867093) (lf 13825851470)) (node (lf 102816082665643) (lf 63228026183699) (lf 3195187) (lf 126457662455886))) (node (node (lf 44533509398543) (lf 1396146674501730326) (lf 53332555816989) (lf 3359091)) (node (lf 50031738724379) (lf 614467) (lf 7315742763) (lf 102265050841116)) (node (lf 88521290514576) (lf 7315628109) (lf 1711436585662906428) (lf 119858981978166)) (node (lf 7315365933) (lf 6241853525) (lf 3408193) (lf 15369715802)))) (node (node (node (node (lf 1368215) (lf 1876088) (lf 1368215) (lf 1368215)) (lf 11879702701) (lf 1540279456911474710) (lf 3162451)) (node (lf 5570256915) (lf 66524816023577) (lf 1585320401054597152) (lf 3506557)) (node (lf 85837127663781805736280076) (lf 13893181639) (lf 201217742258254) (lf 113260301500446)) (node (lf 100617059377319) (lf 114912858300559) (lf 3277077) (lf 12483231802))) (node (node (lf 5033385995) (lf 133603213615283) (lf 66526963769431) (lf 3375457)) (node (lf 100615985504407) (lf 103916399583387) (lf 1892455) (lf 9664503824)) (node (lf 88521357615255) (lf 5973286921) (lf 1666395090623021106) (lf 14362001443)) (node (lf 7046897705) (lf 114912858284177) (lf 3195173) (lf 14630469699))) (node (node (lf 1216014781417381898) (lf 12148170901) (lf 1558296054712647706) (lf 3359083)) (node (lf 84628054252200188107210760) (lf 68723839311901) (lf 127558852591782) (lf 119856968712216)) (node (lf 53328528777241) (lf 129207314800843) (lf 134706483601589) (lf 1425509)) (node (lf 102266259734699) (lf 120410953392339) (lf 3359031) (lf 13825441870))) (node (node (lf 114910844559501) (lf 101167352135830) (lf 68725987057749) (lf 3539315)) (node (lf 50029859659787) (lf 696397) (lf 130307900334283) (lf 117658213859356)) (node (lf 352291) (lf 14832738507) (lf 3195139) (lf 126456051843126)) (node (lf 12685025453) (lf 6241820693) (lf 3522881) (lf 14630715482)))) (node (node (node (node (lf 22541666230281) (lf 133056342933606) (lf 22541666230281) (lf 22541666230281)) (lf 11879686289) (lf 119311441748119) (lf 3359063)) (node (lf 10182981059645553156114) (lf 101717040857256) (lf 133606435250403) (lf 85771570872336)) (node (lf 121506572230805) (lf 127008023109831) (lf 1941681) (lf 10604027934)) (node (lf 127005875314855) (lf 114363102478478) (lf 3522841) (lf 14362001472))) (node (node (lf 24740957921293) (lf 133053390684339) (lf 66526963769429) (lf 3490145)) (node (lf 118209782161559) (lf 103366643761306) (lf 7047274535) (lf 133050571571216)) (node (lf 87971601760398) (lf 15638012103) (lf 134156727894226) (lf 15704342563)) (node (lf 12416589993) (lf 941365585509941392) (lf 3326245) (lf 16241279043))) (node (node (lf 96217938927759) (lf 16443187381) (lf 120960977617098) (lf 3342701)) (node (lf 7969822190145161576596) (lf 35738222010417) (lf 66527500754985) (lf 128653061865496)) (node (lf 35736342700049) (lf 128657491869899) (lf 1693419988130267192) (lf 16241770610)) (node (lf 1417261) (lf 119861130461395) (lf 3522871) (lf 15369683030))) (node (node (lf 7674566190327676371080) (lf 1515577) (lf 121510733455517) (lf 3375481)) (node (lf 102815008792731) (lf 1876169) (lf 129758144512170) (lf 15369207836)) (node (lf 368681) (lf 14027432077) (lf 3293443) (lf 12214829110)) (node (lf 97318524477583) (lf 16443416787) (lf 3227973) (lf 15435874400)))) (node (node (node (node (lf 92919001391241) (lf 15704457322) (lf 92919001391241) (lf 92919001391241)) (lf 32439284424723) (lf 118761685926038) (lf 3539287)) (node (lf 17044108140563) (lf 33539064422427) (lf 827491) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 1646665) (lf 15638077617) (lf 133051511095326)) (node (lf 15503581351) (lf 53331750412365) (lf 3522845) (lf 1876032))) (node (node (lf 95118293082253) (lf 7852171315) (lf 66526426767385) (lf 3228003)) (node (lf 14429905047) (lf 35738222026797) (lf 6912794663) (lf 86871619387416)) (node (lf 35736342749213) (lf 1663051) (lf 2007157) (lf 12215238710)) (node (lf 1400875) (lf 63228026200147) (lf 3309867) (lf 119860592590926))) (node (node (lf 13892837519) (lf 1499191) (lf 1810525) (lf 3285391)) (node (lf 1269787) (lf 1441187618913386528) (lf 1049465172316979368) (lf 86871887822876)) (node (lf 88521357631641) (lf 7315497035) (lf 68727329235005) (lf 12214337590)) (node (lf 7315234859) (lf 5973385299) (lf 3506491) (lf 14362280022))) (node (node (lf 1543675923) (lf 35737953558553) (lf 121510666272924) (lf 3506553)) (node (lf 102265185861787) (lf 125358554317000) (lf 68726792478765) (lf 10469965852)) (node (lf 1876137) (lf 5436465227) (lf 3514795) (lf 117660227125306)) (node (lf 96768768688270) (lf 14564368533) (lf 3162439) (lf 1015904))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa414c3d50835 0xccc1cb43398672 0x2d4211482b8736 0x168634985a0905b) (w 0x20c6093882f8bca 0x1792419c43d0da9 0x3c409348358d26 0x17be2c085ee906f)) (q (w 0x20cc3fb483985c2 0x15fc2f648339032 0x19ea41dc5a905c2 0x20fe2f4883d8cfa) (w 0x1322420c0f10f05 0x242114843892e 0xbfa423c399108b 0x19f431948498886))) (q (q (w 0x123c426c67b1097 0x123a428c559109f 0x16843174853829a 0x215e349867690ab) (w 0x176242cc6930c5d 0x216e31785d98d26 0x18b42da485d854e 0x217e17881790bf6)) (q (w 0x173a430c00b0731 0xd3c22b485790ae 0x219613b826e90c7 0xce2433c3d508ad) (w 0x21ae1cc886986da 0xeae1d583af05fd 0x16aa1d7c011026d 0x21b609485ab8b02)))) (q (q (q (w 0x6fc27b486f81e2 0x21ce0e6820290e3 0x66c13948758336 0x21d243cc0b310ef) (w 0x8c4159487580c2 0x21f60e6873e90f7 0x20da43fc3010735 0x73438448818156)) (q (w 0x27413748838e0a 0x221e0568136910b 0x534444c0f10251 0x21ae435839a9117) (w 0x22360a681490d59 0x1b34233815f0ddd 0x1234217843d0fa2 0x133a447c13b091e))) (q (q (w 0x1a0c2e24891833e 0x5e411385ad0b8b 0x225605e81389127 0x14da44bc28104c5) (w 0x22661e8841f07fa 0x137e19b84c509bd 0x154244dc2c305b5 0x284095489d84ae)) (q (w 0x17642f2489f828e 0xb0c16e82a31143 0xfcc43448a3829a 0x18ac33a85f690d3) (w 0x132a23ac47505e2 0x20bc095462b833a 0x1a2c31848a585be 0x18c09a48a78d12))))) (q (q (q (q (w 0x22ae2c186869153 0x18da456c29501a5 0x22c62f688af8c72 0x15f42e948b3891a) (w 0x22d642a848c8ba7 0x22de344868b0bcd 0x1a4c31048b985be 0x177a45ec62f1177)) (q (w 0x1a2c2ed48bf8afe 0x189a460c5a30bb7 0x22ec34348bf917e 0x231645982de9187) (w 0x5e42c7865f0b65 0xc5c1c948c7812a 0x212622088489193 0x232e3e080630e99))) (q (q (w 0x99a466c6930b9d 0x20fc2ac48cf90ae 0x234e46685e491a3 0x86c15248d584ce) (w 0x23662bf85d491af 0x186a46dc5a904ce 0x237e2d288dd8cfa 0x1a4c30b48e18822)) (q (w 0x1692472c67711c7 0xa043ef48e78ba6 0x9d2474c7970eca 0x10bc3ba48eb833a) (w 0x18ba476c7690eca 0x1a2c34448ef91c6 0x16a62bf85a891e3 0x23ce3cd82810ff9)))) (q (q (q (w 0x18dc24648f58ed2 0x18c0ff457f8afe 0x8a42ba85c891ef 0x1f5c0c345758b66) (w 0x23ee2f982f091f3 0x16da47ec813030d 0x10422bdc1790af6 0x12b429c45b78c2e)) (q (w 0xb7a480c4a711ff 0x73427c49039162 0x241e0318138920b 0x188a484c49709ed) (w 0x243630c890b8d16 0x133a487c4970a79 0x133a488c19309ba 0x6741014913833a))) (q (q (w 0x1c6c286870e922b 0x1c3c285871c922f 0xb0c16087009233 0x1bf4160878c9237) (w 0x1b8c167875a923b 0x1bec1678820923f 0x248e41d812a9243 0x24963de850d0fb1)) (q (w 0x249e25384ad0a6d 0x24a63a4842f0eb1 0x1bcc3ff846d0fc5 0x24b626d833c9257) (w 0x1a4c327492f875a 0x24c618d83988c9f 0x1774335c67d0cd5 0x24d61b683549267)))))) (q (q (q (q (q (w 0x179449bc6930ccd 0x24ee0af81329273 0x60414b493d8162 0xdbc1a9493f82f6) (w 0xb724a0c45908ba 0xb3c4a1c567116e 0x19a434585d0928b 0x199e4558666928f)) (q (w 0x1a3219ec1bb0679 0x15f633d85670afa 0xad2455c39d0731 0xa924a4c24b04a6) (w 0x253616e894b9142 0x16b44a7c6830ad5 0x15624a8c1790002 0x10f42ac49538a86))) (q (q (w 0x255e2a0872092ab 0x1e8a334c68b0cd1 0x1c8a4acc81f0502 0x15ac000495792ae) (w 0x441cc456b8ada 0x256e2a0852c8adb 0x215e13388570ab5 0x12024aec1e903a9)) (q (w 0xa0436d448187ea 0x2284153495f84fe 0x1d0a4b1c2dd12c3 0x73a4b2c73f0502) (w 0xbfa4b3c0fb00c2 0x16042f04969875a 0x178614289548b03 0x1a1a24dc4a70935)))) (q (q (q (w 0x17c09b49558bb2 0x25b61a7839a92d7 0x80a4b7c84d0ab5 0x8024b8c189037e) (w 0x7340ff49738026 0x25de140870a92eb 0x25e60f581ef03fd 0xa924bdc1b103fd)) (q (w 0xeb41cc497d8442 0x183e341860e92ff 0x1a0c30249818be6 0x260e2a087ce8c0b) (w 0x99a4c2c4d30999 0xa143d349878312 0x17c00781389313 0x263618584229317))) (q (q (w 0x11724c7c4550271 0xc5c1cd499187aa 0x265616486e89327 0x1092467c8cf0aad) (w 0xbfa4cbc00f0026 0x18c1cb499987f6 0x267618583929337 0x107a4cfc0130735)) (q (w 0xdbc22c49a1866a 0x26961a482fe9347 0x1092434c8690845 0xfd417f49a78632) (w 0x26ae21a85589353 0x15a24d6c0630735 0x17ca2c1c5830d0e 0x17ce1788001129e))))) (q (q (q (q (w 0x87610e821f12a1 0xae210fc23104e9 0x39c377494f8462 0x129c24c49af8fa2) (w 0x240e481848a8933 0x11f623e82f908fd 0x20b24d8c3d5083d 0x100429b49b39092)) (q (w 0x26de1e98459136b 0x10924dcc34f0725 0x15d40bc49a19342 0x268e4d1845c8aeb) (w 0x14f24ddc0a3024d 0x131c24d49bd8462 0x270634585a2937f 0x52415288c10251))) (q (q (w 0xa4406749c38586 0xd142f94017802e 0x230415342918682 0x994473812a8683) (w 0x271e16782dc938b 0xad2468c8d105b9 0x160c31049c981fa 0x14fc2aa4583889a)) (q (w 0x272e264853709a6 0x273620888ef091d 0x20dc4e0c9c10c45 0x15624e7c0f108a2) (w 0x123a16cc48b05b2 0x274e09489d190aa 0x49a4eac04b0746 0xf3c1a849d781c6)))) (q (q (q (w 0xc5c21249d985fe 0x2776232845093b7 0x122a4bdc97b0405 0x278622789df917a) (w 0x189c29486390cd9 0xe4c006839693c7 0x15e42f1860693cb 0x1d024f3c001068e)) (q (w 0x1641cc49e98462 0x27b60b1813693d7 0x14e24f7c0ad00b2 0x3e409a49f18462) (w 0x153c283818693e7 0x27de10d853a93eb 0x27da46cc8d90c39 0xaec15b49f78a7e))) (q (q (w 0x239c13249f98e82 0x186c425848a93f7 0x175425f82689097 0x27f605586370c72) (w 0x27fe20788df0255 0x49a4e8c9d1024d 0x132a470c0ab11c2 0x280e0cb8a0189ba)) (q (w 0x1b02502c3a1091d 0x18c42454a07828e 0x27f434985b69413 0xa5413945b78c5e) (w 0x16dc24549fd832a 0x17f417845b78156 0x4ec06b86c08bfb 0x122c20882770186))))))) (q (q (q (q (q (q (w 0x19e431886190ab2 0x11942b186890d16 0x14fc1fe84030eb6 0x282e232875a8187) (w 0x6645004a0d8916 0x4c2654199830e 0x27d2507c4c91403 0x14dc2a7819902f6)) (q (w 0x2dc36049f5892e 0x122c42c85ce9423 0x22dc2b445cf84ca 0x284e453856290b3) (w 0x273250ac50d0ea5 0x4ca50bc0a502b6 0x18e430e4a198276 0x286e04e84108c3b))) (q (q (w 0x158a50ec50d0e8d 0x24a43a64a1f8d0e 0x18ec2f789c69443 0x175e2f885d69447) (w 0x289620d8011083d 0x289e180839d0725 0xc64514c0090735 0xb0c3a14a2b934e)) (q (w 0x1d1c28a89e4945b 0x30a517c7530a1a 0x18642aa84b51436 0x158c344868b0cf2) (w 0x1d6c3ac853f08ca 0x1d2451087530e9a 0x13bc29b83fd144a 0x30e27e874b145e)))) (q (q (q (w 0x18dc31c868f0ad1 0x28bc1a78a1c8d13 0x225a061c7530186 0x104250dc55b096e) (w 0x212c2084a21896a 0x1d444fa80c2945f 0x1a7402c87048187 0x123442a812893eb)) (q (w 0x4c00882729463 0x28d628282fe9467 0x1542061c7510186 0x28de29b853d04a2) (w 0x5343824a39892e 0x42408e86e29477 0x42609d82bb01be 0x18945068569089e))) (q (q (w 0x1a4c33e862f0d0e 0xc1c20686170c36 0x24a428a89e50e8e 0xf441fc83f50e92) (w 0x14143ad82ff08ca 0x30c1dc84fd0ea2 0x1c121fcc74d0ea6 0x15402f869d0296)) (q (w 0xc1c3a38a0d8732 0x1454245840d0602 0x1a2c31786191252 0x113431086230d26) (w 0xf443a4875b08ca 0xfe419f837105fe 0x1d4c06183b90ea2 0x2ac09343f98e9a))))) (q (q (q (q (w 0x1d2c1e98a348c47 0xfe6061875107f2 0x15342fd862d0ce1 0x6dc1394a3585e2) (w 0x18cc46e840e947b 0x29060088274947f 0xbc2521c1cf09f5 0xc6c26445f78bee)) (q (w 0x291e18d84d0948b 0x1342524c4d3141d 0x293618d8a4b90c2 0xd445214a4f892e) (w 0x283c26e8187045e 0x14545274a43892e 0xf4c1fb85391486 0x1d44283850505fe))) (q (q (w 0x30e1fc84970186 0xfe61ce833f13c9 0x18bc3128489089a 0x185c30d86930cfa) (w 0x1a4e50387048c2f 0x281e3a1815d0d39 0x1142521c53f0acd 0x17ec1784a4f81e2)) (q (w 0x294642685548bf7 0x27d60a6815d13e9 0xbfc1a583a913c9 0x14409b4a538ea2) (w 0x1a7452bc0bb14ab 0x4ec0a6815d0e0a 0x296e50e875294b3 0x294e3a98a531439)))) (q (q (q (w 0x189a4c0c98105e1 0x20d431046278c72 0x20d605582648c43 0x156a022c045023d) (w 0x1cfc4b282650816 0x4cc0048134823f 0x5342db440b81ee 0x13cc1ce89e48b6f)) (q (w 0x46436082b7142e 0x1c1407b840b02be 0x1d4c118873f0b6e 0x285e3a3821b0e92) (w 0x3c4245885b0549 0x216c2444a5d829a 0x27940df839d0546 0x2b44b54a5f89f2))) (q (q (w 0x2940ad8a2e94c3 0x29860af8a60945f 0x1cfc5178a638d82 0x4dc08a813894cb) (w 0x2994533c0b900be 0x1d041618a5d0e0a 0x1d24225847f142e 0x1d3423287470436)) (q (w 0x1d041618a5c942f 0x86c2db873f0462 0x288c24545b788ca 0x1a7437181531447) (w 0x28bc36089ef0136 0x1d0c3a4873f12ca 0x4e40888102945f 0x8c405c805f026e)))))) (q (q (q (q (q (w 0xbe450b8405145e 0x1c14232844b14a6 0x1d3449487430b6e 0x1d6429b8a150e8e) (w 0x4463a987490a76 0x298c052815b0b9d 0x299c3a1873f12ca 0x1d1c10d874908fe)) (q (w 0x39c3a0447f8e9a 0x167c08f810d0462 0x18e42f8867f0baa 0x122c25a86370c76) (w 0x86c371891f02aa 0x25ba08fc74308ca 0xa3c0ad848b096a 0x24c08f809b0d82))) (q (q (w 0x1c14088847f080a 0x119449487430b6e 0x294c17c8a150e9a 0x1d2422587530eb2) (w 0x13d2088c75b0a76 0x4242b3411f86a2 0x1894346848b13ba 0x40a084c4650c66)) (q (w 0x2e406b813902be 0x26f438286c100be 0x1d0c4b285b7051e 0x19f433d855904ee) (w 0x14cc27a833f0212 0x122223fc53f0896 0x1194319810907f2 0x9bc04e8a2087f3)))) (q (q (q (w 0x15542ac827712ca 0xfe433e861b0cf6 0x1d344948a1d08fe 0x14fc20184010eb6) (w 0x1d6452980c30222 0x286a088c7490ea6 0xfe63a1873f12ca 0x37c23fc05f0271)) (q (w 0x1d0416182a50a67 0x177c1fc8231015e 0x18dc31c867f0baa 0x27bc34e815d0916) (w 0x11943a185b70e0a 0x28543a3874d088e 0x109c3a487530eb2 0xff429d875b0436))) (q (q (w 0x27a2088ca530222 0x175416e83f90586 0x18dc31c85ed0cfe 0x1d0c147815b0916) (w 0x289421388490d82 0xbe43a8853b0436 0x11943a9875914a6 0x28421fcc1110e9a)) (q (w 0x111e3a18965051e 0x294c1fc83fd1449 0xb72088c75b0222 0x16de2ad83f9907e) (w 0x247c1588a5f0e81 0x117c23b84f908ba 0x14343a38863069e 0x86c3a689290e86))))) (q (q (q (q (w 0x1d4c52980c30a76 0x28722e7c1110e96 0x294c2e7840110c6 0x173e088874b0ea6) (w 0x218c30dc3fb1449 0x4443a585cf14b6 0x134c2aa411194a6 0x173e3ac8a0f1252)) (q (w 0x19f42ee8a2d0551 0x1d0451285cf0cf6 0x6fc4db80df0562 0xff429e821b0a7e) (w 0xbe41a885370eb6 0xc6c4e542a98e9a 0x24a4084867d0cf6 0x4263ac85370a7e))) (q (q (w 0x42431bc3170835 0x1d6c154834f0e96 0x24241fe84030802 0x125c27a833f0a6e) (w 0x4263a681110186 0x28da154c9550acd 0x44424b87510212 0x44614788d08213)) (q (w 0x137a201c04b0251 0x12b444e44df8952 0x154625685508cf7 0x13620e2c16f0389) (w 0x12942a644d98942 0xd1e17383468a9b 0x8a22a5c4a50a95 0x5c4113422982e2)))) (q (q (q (w 0x8960b88224844f 0xf32281c4a30a05 0xba41e443cd85d2 0xf2e17483ca8793) (w 0xc220c6c16d0319 0x5cc249430985ca 0x5ce0b984948927 0x27f224ac30d125d)) (q (w 0x5c4449483f8166 0x227617389e69127 0x2148c2e70521 0x15e400045778aee) (w 0x15be2b780008af3 0x22b8c5710001 0x16b40bc40018ae6 0x16b62d781788ae7))) (q (q (w 0x5e22d7c5b102f1 0x16d40bc45b18b66 0x16ce2fa82f082f3 0xdaa178c5f905e1) (w 0x18241b545b58c16 0x17d632e850e86d7 0x143a2fcc65b0a1d 0x198c28746098cc2)) (q (w 0x143e32c850e8c17 0xdaa2cdc68b0b35 0x19f42c9436b8d16 0x162633285888b27) (w 0x16522dac6650b69 0x18e42ce45958c72 0x162e2f8858a8b3b 0x167a2cbc5f10b2d)))))))) (q (q (q (q (q (q (q (w 0x1a0c31e459f8be2 0x17fe34185fe8be3 0x143a2dcc6830b71 0x1a142e3450f8d06) (w 0x15be342856e8b8f 0x16ca2d6c6850b59 0x19d431f45b38d0a 0x18f633a86488c73)) (q (w 0x16ba2b8c6750ae1 0x19d42fb45af8cea 0x632f80008bef 0xbc22d8c65f0b61) (w 0x18b430942f18cbe 0x15de31685768c27 0x17022fdc62d0bf5 0x178c2e645c18bc6))) (q (q (w 0x15e62f185788b9b 0x5ca249c2eb0925 0x127c249417385d6 0x5ce24f81728927) (w 0x137a24ec4a70939 0x52c4ea44df836a 0x66625581988bc7 0x10ae219842b0bf5)) (q (w 0xe4a138c2710e7d 0xc741eb462d8602 0x192616082dc8c7f 0x217a32cc28f05c1) (w 0x172a32dc4d509ae 0xd244f245cb8aee 0x197e28487528cbb 0x14f2330c3f51369)))) (q (q (q (w 0x1c121fbc53907ee 0xd541c946638252 0x19d64e084528ccb 0x19f609580a90af1) (w 0x1142341c2cd0af5 0x133a342c5691186 0x1244524468b90c2 0x24be0d082729187)) (q (w 0x133a4dac3b90a75 0x21924dbc4d30312 0x3ec3a048658436 0xb7437189bd8586) (w 0x14fc29b49c1938e 0x275618e8424938f 0x113429484e90ac5 0x19e445d893711e2))) (q (q (w 0x4d2274c5410cee 0x22e42b349e780be 0x27a6052840e9173 0x1562442c21b1109) (w 0x150423682cf0afa 0x28c0a189fe8afb 0x230c2aa49ef886a 0x17ec32a48c38a52)) (q (w 0x28460f389fd8a06 0x285e2d6864709b1 0x103425dc4bb0a51 0x28761a7845a9437) (w 0x26ea510c45513c9 0xd7c44e4a2d8286 0x29264788564945f 0x107a529c0df08b5))))) (q (q (q (q (w 0x19ac3124a5b8772 0x278e4f1844c94bb 0x240a52fc00d0849 0x26041e54a6382aa) (w 0x299624c85368797 0x18c420683810911 0x299e312890b11ba 0xe1424488ef0819)) (q (w 0x299e533844d06fe 0x299a534c1af09b1 0x2c420f4a6b8782 0x29be1c3812894db) (w 0xee427a833f0899 0xb72538c109092e 0x23c42b14a7382b6 0x159c0f3850294eb))) (q (q (w 0x194c2814a778ac6 0xc4426d84c894f3 0x150416c856694f7 0x277216cc7430eb6) (w 0x3bc2bc4a6f94de 0x29dc34885ab0252 0xee41e38a6d0e0a 0x194c320849313c6)) (q (w 0xe7c2fb85fb0bfa 0x1d3c243837f0706 0x109c28587250e8a 0xee451244878a1a) (w 0x109c15a821b0a5a 0x3dc537870494fb 0xb0c3a08a7d01be 0x23c42b382bb123e)))) (q (q (q (w 0x18c42d588bb126e 0x121c246863b0c5e 0x1d0c3ad8a590a82 0x10ec21b843d0d82) (w 0x29da243c7591252 0x193432b84d905da 0x79c0d782410af6 0x158c2b385550ab2)) (q (w 0x18c431988f1107a 0x124c2954a6f8912 0x15ec13786430436 0x6bc13b8965088e) (w 0x15542ac81e70596 0x23c441e85630ace 0x18bc3188633126e 0x1d6c2a08a590916))) (q (q (w 0x121c53587490e86 0x1c943a7850d0a16 0x29ea243ca0b0eb2 0x29f60618a6b892e) (w 0x134253fc29304dd 0x29f450a4a818342 0x2a0e28587550eae 0x1d4c416c31d1059)) (q (w 0x109c21e86c10a1a 0x2a1e5358a14950b 0x2a263ac8a851251 0x1d0a545c50b0ea9) (w 0x1403b4a5994b2 0x4ec268869d0016 0x1224245831d0746 0x242c1b9836d0c62)))))) (q (q (q (q (q (w 0x1d4c24b8a7109ea 0x4241e882ff0a1a 0x1d5c5448a830ea2 0x121c3ab8a87090e) (w 0x28e450a4a839516 0x1d5c3a880c305ea 0x1d2453383b9090e 0x2a1e5458a891506)) (q (w 0x47c28684970ea5 0x112c1be810905e6 0x2a2c53383b90eae 0x121c5418749150e) (w 0x296424544879512 0x2a0e24b84f494cf 0x133a243ca0b090d 0x22c1e64a0b8622))) (q (q (w 0x210a045c40d0822 0x1d6a543c0c309b6 0xc545434a8988de 0x2a3628587550186) (w 0xe041d089810115 0xbfc1e981089303 0xc544214a8f8ea2 0x2a0c1a68a8f09b6)) (q (w 0x2a362858755151a 0x1562548c0f908b1 0x1c12534c55514d2 0x37c07c868110da) (w 0xee4323845914d2 0xe84242840d0b66 0x1d143a783810706 0x274497448588be)))) (q (q (q (w 0x191c534486d8822 0x21b418186478b66 0x1d3c2ac827712ca 0x4d2436c7530e8a) (w 0x2a4e07c892f80a2 0x4ec0ae87050d3a 0x19fc457848f10a6 0x1d243a1848510da)) (q (w 0x1d5c2a084711252 0x1d6c23986e30eb2 0x14343a9874b151a 0x2a443824485890e) (w 0xe8446188530772 0x18cc33b87430c8e 0x186446e88e30cd2 0x11c42a086e3090a))) (q (q (w 0x2a343ab875b08e6 0x117c3ac87450e9e 0x1d2c28687531252 0x1cfa242ca89090e) (w 0x14b410d826104de 0xf22436c277013a 0x230e29585290122 0x15043238677126e)) (q (w 0x422544c8fb0c1e 0x124a546c3d514d6 0x2a262fd8a890c82 0x2a46282834d09e9) (w 0x19fc4578a59091d 0xc744cb84ce952b 0x1a741d98522952f 0x1c140e785e303d2))))) (q (q (q (q (w 0x116c06f80f901f6 0xbfc282834d09f2 0x15542698a97079e 0x2a2418f83a1152a) (w 0x11cc23885410dc6 0x117c3a2874f0ea2 0x1d545468757080e 0x1d2c28687530a16)) (q (w 0x121c3ac875b08de 0xdcc03b431f890a 0x2ec05a86929513 0x2a5605f89d48d27) (w 0x2a5e17f83111365 0x1d6418f8a850909 0x12161ea8a24863f 0x194c33c88f114ed))) (q (q (w 0x17de2a085f70c8e 0x29dc534863d0ca5 0x238c47886770c7b 0x17dc1de840d0c32) (w 0x14341c083a1073e 0x29a21dec5410a16 0x29ba2fbca7705da 0x142c2868541077a)) (q (w 0x1c943a2874f0eb6 0xef618f87490eb2 0x143432388e51301 0x1932472c39f0742) (w 0x79c12081af0af6 0x159c2aa855914d2 0x238c47886770ac6 0x28e41dc840d0c32)))) (q (q (q (w 0xe0428688e507ba 0x2a4c382464d8742 0x1d0c0aa814d0dc6 0x2374319848b0276) (w 0x1a7432685471302 0x1d3c3a8839f0746 0x1d243ac87250e8a 0xc7c28587550eb6)) (q (w 0x14343a983bd0eae 0x1d4a326c4870e96 0xd3454745cf8b9e 0x210c54384db1506) (w 0x173c1dc89c691cb 0x18cc471883d081a 0x1d2432684890c5e 0x1d544728301092e))) (q (q (w 0x1d5c28687530a16 0x121c3a5831f077a 0x23c441e863c877b 0x299c2a086310c66) (w 0x230a2e7c3a1073e 0x194c2498a7705de 0x15cc2d786130be2 0x79c0d7824102f2)) (q (w 0x159c2b185550ab2 0x18cc49b88f1107a 0x173c244862f0c62 0x101c392874f0a82) (w 0x142c3aa8a8d0eae 0x1d6c3a5850d0ea6 0x121c1de831f0eb2 0x906453848a835f))))))) (q (q (q (q (q (q (w 0x22c424542ef8ace 0xbd408443bd85ba 0x28922e7c7511472 0x199c4614613884e) (w 0x1954307849314ee 0x18f62fd88fb0c82 0xf3c31e8359152d 0x1d3c3a884e10c26)) (q (w 0x10dc217843b0e8a 0x150421e86c10e96 0x28543ab8a8b095e 0x24a4213831f090a) (w 0x1d640d784870e96 0x68426741af8eb6 0x6f218fc55509a6 0x28fc24541bd803e))) (q (q (w 0x184e1608a62890f 0x47a31ec25b0aa1 0x47e24b8a8306de 0x8d2326c31d0845) (w 0x8d615c82b7049a 0x99232ac8b5024d 0x1d32333c73f050a 0x37c46b41af835e)) (q (w 0x1032472c4590a76 0xaec2b349818772 0x28561a9845a938f 0xbfa51fc23104d9) (w 0x712533c47908ee 0x1932537c5af0b7a 0x5844974a778176 0x9cc1258236925f)))) (q (q (q (w 0x2e40d0823784ea 0xb7c4de891e950b 0x2a1e28284f4937b 0xce61fd83750671) (w 0xb7a545c2c305b9 0x7c06d4a8d8586 0x2a4e1618902803f 0x72e11881cb0565)) (q (w 0x49a54bc15b1525 0xdd417f4a998142 0x294e22f8a529537 0x1d254ec2310569) (w 0xf5c29b4a9f807e 0x5cc2f885729543 0x113419f862c8be3 0x18b647188bb081a))) (q (q (w 0x1322551c34f13c9 0x1a4c09b4aa5862e 0x564382869d00b2 0x218a02cc13b028e) (w 0x17c331469387e6 0xbb41844663808e 0x21c2bc889d0c06 0x1134227802f05db)) (q (w 0x73a44ec40f081a 0x16b42e14aa783da 0xc64423420b8416 0x113419f8a288b5b) (w 0x170e20d84230772 0x22ec2e1838d09e9 0x6bc3a3848d0c5e 0x13f453a45c3873a))))) (q (q (q (q (w 0xe7424685c30c62 0x23ec30283468b87 0x1034176840e908f 0x10c44f442ed805e) (w 0x28a60d0826c93d3 0xe6a53ac9f51261 0x26f43ad4aa98636 0x2aae533845a937b)) (q (w 0x11341dc80090849 0x122c31788bb155b 0xd2c42486c100b2 0xc5c4648399067e) (w 0x109c0d787470ea2 0x2ac6184840c955f 0x17da44ec3c11139 0x15042e145f78a82))) (q (q (w 0x238c49b8a1a8b87 0x1a4e1fd86929437 0x6bc3a38aaf0b59 0x108c05a86c0955f) (w 0x17da559c427087a 0x19143288637084e 0x20f4294850f0772 0x18cc248893711e2)) (q (w 0x1234552862f0c62 0x12bc557839d0a36 0x296427081af0e8e 0x9ba287c75b0a82) (w 0x111c4b2852b0436 0x15542ac84b104ee 0x18bc3198937107a 0xd2c54344478916)))) (q (q (q (w 0x109c2e185ac8bef 0x143c3a9849b088e 0x1d2c52c875b0a82 0x1d5c3a681af0e8e) (w 0x1a4c31b44478eb2 0xea41d682ff079e 0x111c1a787511192 0x2a8a287c1af0e8e)) (q (w 0x126c2e1c4f50a2a 0x1d1c223834f0a1e 0x29d43a14447835e 0x19dc34382d88a1f) (w 0xf0431682d98c5e 0x116a322c1af0e8e 0x19461a788631442 0xbba453c8a70acd))) (q (q (w 0x15043a189f5123e 0xc343288a670eb6 0x1d2c1a78393072e 0x1d1c3ab87510c8a) (w 0x21fa322c749035e 0xee406f840d0cc6 0x21fe1a7886308b6 0x89252cc1a112c9)) (q (w 0xb0c1658281078a 0x1564294852b0b8e 0x150424885f90ace 0x14543ad874309ea) (w 0x20f444e874b069e 0x238c45d893711e2 0x122431786310c66 0x1d142578645073a)))))) (q (q (q (q (q (w 0x1d1c27087570e4a 0xb62112c749035e 0xf043ad85411436 0xd3c2e143c58ea6) (w 0x89424d83c50e96 0x1d1c22387491252 0x1d643ab874d035e 0xf1618b8860844b)) (q (w 0x247c223c5410acd 0x170e3a88a670eb6 0x2a9428d83171495 0x103c43685588b8f) (w 0x238c49b854109d2 0x1d541e082d90eb6 0x13a6426848a85b3 0xe6426989f50aaa))) (q (q (w 0x1d0c2a0831b0992 0x19160d787470eb6 0x159c2ac82d71379 0x15041c6815d08b6) (w 0x1d0c264869d0b86 0x146c1d883ad0eb6 0x18cc2f788f1107a 0xe74244863b0c62)) (q (w 0x24a416c874b0c8a 0x6bc3a385c70e92 0x89424e87590e9a 0x8943aa865f0eae) (w 0xb662938264844b 0x224a2e1c0ab0255 0xcfc1cb45c78476 0x21b618581088c8b)))) (q (q (q (w 0x1d0a48fc0550731 0x19c42a549bd9476 0xdbc4cc46718bf6 0xf541a78a2a9437) (w 0x225c4db855a9457 0x86c118873f12ca 0xc7c4b249b78e86 0xc7e29d853f0ab2)) (q (w 0x158c12383e90ce1 0x21b420d42478ad2 0x19c618783988837 0xd2c08484150725) (w 0x259629f89c690db 0xe4a4e3c3f30211 0xea44b44a3b8696 0xbfc1d485ac92d3))) (q (q (w 0x106e20d83d10ea2 0x122a4cec3ad1339 0xc04317839913ea 0x1d2430b840d0c5a) (w 0x20e431d46178e86 0x292e1aa88c89073 0x1a74318814b0915 0x17c02a890b0e0a)) (q (w 0x1d2c4ed83b9089a 0x21ac19f8349016a 0x109c3a883171192 0x11243aa865f05f2) (w 0x1d3417982f910da 0x21b60d78747044a 0x29f45358a710e95 0x244ed4a6b9456))))) (q (q (q (q (w 0xe645358a4b07aa 0xf440844a6b862e 0x2ab2538c75105fe 0xcd44358393067e) (w 0x28ac3a58a7105ea 0x14243aa4a2b8ea2 0x29ac3a98a2b14eb 0x164245862f1176)) (q (w 0x1d4443688490d82 0x6bc3a382250e9a 0x2fc3334059884e 0x126410d89db013a) (w 0xff42eb85370a76 0x29c431d86c107a2 0xeb4244884905fe 0x1d4402c839d0752))) (q (q (w 0x6bc3a382250e9a 0x111202cc4270eb2 0x1992333c2f305f2 0x6bc3a3844b0636) (w 0x37c33189308ccb 0x173c332874b08b2 0x6bc3a383fb07e6 0x133c005886a8b9f)) (q (w 0x173c22284db066a 0x6bc3a382250ea2 0x18ec2d580590cce 0x173e213874d0916) (w 0x1d0c54689f905bd 0x13bc2798523040a 0x42417a833b146e 0x18b422883b901be)))) (q (q (q (w 0x1d1c3a8834f0e96 0x22ec213875b035e 0x1d4c4f28a75067e 0x18ec31785ef0b9e) (w 0x1d1c112874d0916 0x1643a48427035e 0x1996287874c8b9f 0x2832436c9c70889)) (q (w 0xfcc53249c7866a 0x271c222886d07fa 0x6bc3a385cf0cca 0x173e02c82250e9a) (w 0xb0c2b484e70545 0x1d0418d89b68ccb 0x6bc3a387430cca 0x14dc24c853b0436))) (q (q (w 0x175c2c088f1107a 0x18cc1fe83f30eaa 0x1114436863b0c62 0x173c1ce83ad0912) (w 0x8943a6842700b2 0x1d6c3ac81af0e8e 0x16b41e8896880b3 0x16b22e7c7510c6e)) (q (w 0x1d4c53a841b075a 0x106e0d787470b9e 0x27941a786170e95 0x173e08483b91252) (w 0x9dc055800b04e1 0x14d402f855b0e0a 0xbb427a839b096a 0x1134180809d067e))))))))) (q (q (q (q (q (q (q (q (w 0x20f4227840d081e 0x18cc3a588e31176 0xea42448a8f0c5e 0x30c1dc85cf073a) (w 0x1c943a284e10212 0x24a43a481af0e8e 0x26dc33287408187 0x1d543a1831f0436)) (q (w 0x18ec2c085d70eb6 0x18cc41e863111e2 0x6bc3a3831b0916 0xf4c4d289e48213) (w 0x4241dc862d0e96 0x1d1c3a8848b0c5e 0x6bc3a3850f035e 0x197c06189290e92))) (q (q (w 0x159a084c0c30eaa 0x1d04161866513ee 0x14fc52c855884e3 0x1d4c13889b70a76) (w 0xe6a138c7430a12 0x1d2c226833f0016 0x133c13883b907a6 0x14243a981af0e8e)) (q (w 0xea417f851b0636 0x175c3a881af0e8e 0x23c445d863b0b02 0x1d4c319883d0c62) (w 0xe74244862f0a12 0x1d6c06187550212 0x253c39f40c39252 0x4ac44480ab0e82)))) (q (q (q (w 0x42402f87048213 0xee406f8a3709e6 0xd3c3a5862d08a2 0xe641c98047067e) (w 0x22ec0d787470ea2 0x1d1c1d682f5061e 0x14267405f835e 0x1d4c26d830d092a)) (q (w 0x16ac02f87550a12 0x1d24245863b0c5e 0x1d1c20d80c31252 0x27d4338405f835e) (w 0x30c1d6805f0e86 0x8943a680590836 0x1663ac81af0e8e 0x227202fc36f1351))) (q (q (w 0x122c31788e31176 0xad44b2853a8187 0x89610d852e8213 0x213a138c42f091d) (w 0x2aca176c555073a 0xc04455431f862e 0x16ac471887e8837 0x1d34247863b0c5e)) (q (w 0x16422f8651073a 0x24a4244c1af0e8e 0xeb417f83cf0e92 0x1d4432888630752) (w 0x164232874b08be 0x12560d787470e9a 0x1d641e2854105d9 0xc5c55284d109a6))))) (q (q (q (q (w 0x1d543ad874d0cbe 0xbb60d787470e92 0xbb432f831f0eb1 0x6bc3a3874d0e92) (w 0xca432342ed8eaa 0x18bc33b848f0aaa 0x15542698a44863f 0x123c1ce8a4c878b)) (q (w 0x1d1c1e2867f115e 0x1d643a68541035e 0x1d5c3ad8495093a 0x1d6c24a87550cbe) (w 0x127417684071252 0x1d6c3ab874d092a 0x116c1a78a7485db 0x117c23986e301f2))) (q (q (w 0x1d3402c84650e96 0x27421e2c1af0e8e 0x269c004809d1156 0x37c07c87050632) (w 0x12141ea842708b2 0x1d1c23986e308be 0x11943a582ed035e 0x12563a680590eb6)) (q (w 0x133a2e7c1a1148d 0x1a2a30bc1a10636 0xbfc18d83ad09b6 0x116c22c834907a6) (w 0x157c472462d8ea2 0x176c3ac831f0a7e 0x288433185a30b42 0x12bc3a2874f0732)))) (q (q (q (w 0xc6c07d874101be 0xbb423784710c5a 0x11943a584730dc6 0x16422f874d0eb6) (w 0x89a31bc1af0e8e 0x27042e482a50476 0x1243a180010586 0x17bc2d585810252)) (q (w 0x1a7431d80ab0152 0xe741d8848f13a2 0x3e43a087050c6e 0x1d1431680df01f6) (w 0x12543a485250e4a 0x1b8c0d7874705da 0x1d6c232874b08e6 0x8ee02c845f0e9a))) (q (q (w 0x8ec3a9848914e9 0x11943a584950e92 0x24a402c874d0eb6 0xf6a02cc74d092a) (w 0x2944247423b87e6 0x12262ff8ab085db 0x16224ac00f0845 0x6bc3a3874d0a1e)) (q (w 0x1d4c1e289bc8a1f 0xf163a680590a1e 0x1d1c1e283b1140d 0x1d343ad8059035e) (w 0x6be1e0840e80b3 0x23421e2c3c10819 0xc041e2450f8a82 0x22fc15345ff8726)))))) (q (q (q (q (q (w 0x18de10d826c8c5b 0xbba323c0a11389 0x1262328c47302a6 0x197e0e68201033e) (w 0x4ec09f81350e0d 0x11cc2a088b88cc7 0x198c16787690eea 0x199623987768cc7)) (q (w 0x22bc3b183a3091a 0x240a338c7690bda 0xe741cc831911da 0x19c43bb8473091a) (w 0x22bc0b187690d3e 0x122a338c2df0bda 0xe741cc831911da 0x1da43bb8473091a))) (q (q (w 0x1a762f688af0d17 0x1c9610282010e7d 0x584332c6650dc9 0x1d723a0c3a30d3e) (w 0x1dda3a3c2bb056e 0xaec481874b88ca 0x142c3b1474f856e 0x119454947518ee2)) (q (w 0x1d5641c848e8ea7 0x214463475b851e 0x78406483eb0486 0x43c086844f0352) (w 0x167c45d82dd05be 0xb0431d862f0bde 0x1b0c02888868193 0x5340ad869f0e0e)))) (q (q (q (w 0x1d1a028c13b02ba 0x1d9a0f0c2df151a 0x90e22f846508b6 0x288a1f5c05d0e7d) (w 0x14ec3b9474788e6 0xb3c2398902909f 0x21fe147877490db 0x2a32443c1cd0571)) (q (w 0x80244ec4651166 0x81439f88ab801e 0x22fe10a82009173 0x1a7c00783eb0e7e) (w 0x24a61cc8762918f 0x1c924b2c4670ed1 0x6fc0ff472587d6 0x160439f89a5854e))) (q (q (w 0x1d74160820501be 0x4dc3af81610dca 0x26a634f83eb118e 0x123c4dbc43d0ee9) (w 0x1d0434e8762937b 0x10f4147848b05ba 0x58c36189bd0eea 0x1d74160813b0ed2)) (q (w 0x4dc3af81610dca 0x18ec34f83eb118e 0x21aa4d4c0fd1352 0x269c18c842307e6) (w 0x197c158853c9383 0xee439f877303fe 0x10f414789e10afa 0x4ec06f87770eea))))) (q (q (q (q (w 0x8140b186c30ebe 0x1b943b389650ed2 0x231c09b81610206 0x15f64d4869f07d6) (w 0x1da40b189b70d85 0x1a7c1f588c7026e 0x17bc32c87749353 0x25944d4848b0c76)) (q (w 0x58437281630d86 0x1a7c3b4875f0afa 0xfac46381370276 0x1d044db86128cb3) (w 0x22bc4de869d0ec6 0x1d7416082df0bda 0x1b0c32c876701fa 0x15f40b086e502c6))) (q (q (w 0x4ec34f87690ebe 0x15f61f588c7026e 0x12341d1868b0ec5 0x1a2e286876e8cb3) (w 0x2704326869d8ec6 0x109c47683eb0eda 0x8fc44948c7825e 0x159c15282070412)) (q (w 0xf043bb82c3152e 0x1d7436189e10786 0x37c3b580f702be 0x23c431d85810afa) (w 0x2596463848b0c62 0x9242b5858d0129 0x27841e183bb0ca2 0x167c0878033021a)))) (q (q (q (w 0x1ddc167848b0c76 0x2594372816b0182 0x37c39387610eca 0xce463857d00ca) (w 0x27843b783b913a9 0xcc4e087630a1a 0x37c1f5876d118e 0x1962019c74b025e)) (q (w 0x1ddc23982a710b6 0x81439f81ff037e 0x1b940b582c10ce2 0x1d9c07e80f90eba) (w 0x19406f83eb0066 0x184c3ae40338afa 0x22e44f980fd0dca 0x5e204ac3eb026e))) (q (q (w 0xa1c1458097006e 0x163403680cf0196 0xa442bb856b0032 0xe6c3b183a3068a) (w 0x11441e183bb067e 0x22ec04a876713c2 0x18ec317858b0b2e 0x1dac39387610916)) (q (w 0x15f445c809d01be 0x2ec3b284310022 0xcc09b80ad0d86 0xde3a5801987d6) (w 0xdc3b389f30cc9 0x1d7c1f580330032 0x216454640198ed2 0xde0ab875e8067))))))) (q (q (q (q (q (q (w 0x4dc01b80ad0d85 0xfac2be80190276 0x14fc2a0884e8033 0xd4280836a806f) (w 0x16c41e6846b0686 0x163c307856b05e2 0x2142a080970b1a 0x1564192824907ca)) (q (w 0x5c06780cd081e 0x18cc2cb88e3107a 0x273431d862f0c62 0x24a200bc431091e) (w 0xa3c00b839d0746 0x5ac08387770eea 0x1dac393876100ca 0x1d7c09a813b013a))) (q (q (w 0x1b0c05d87650022 0xfac00c8139015a 0xb3c14782e2802f 0x18ec3bb87750bde) (w 0xe643b187410916 0x443af813b073a 0x1c9405686c30862 0x4e400780bb0eca)) (q (w 0x5c34f81610dca 0xd61f58019026a 0xee4084822f030d 0x80420781c70422) (w 0x1cfc3b9875d0406 0x1db43318473151a 0x3c392875f013a 0x5c34f81610dca)))) (q (q (q (w 0x18bc471863b0bde 0xd4247863111e2 0x4ec05686c30862 0x4e405d8765026a) (w 0x1da43bb83eb0032 0x661a78766802f 0xd621e828f0779 0x1b607480ed0af1)) (q (w 0x21614482cb05b9 0xb2c16e82450acd 0xb0c4b08a8c812b 0x119400c82428197) (w 0x17bc43e81e08033 0x123444e863b0eba 0x16b4476410980a2 0x21f43a741e1884e))) (q (q (w 0x78448182c30eba 0x1d9c00c8109073a 0x254200cc051069e 0xb742b481a903c6) (w 0x1c9c3b082b70576 0x18c447880950ed6 0x21f4084c63b0bde 0x3ac07780df0032)) (q (w 0xcfc4ee80f10eba 0xd3c3b3862f1176 0x1ddc3af80170e0e 0x78627982028033) (w 0x184a108c19f09a2 0x93415c424388ce 0x14641cc4245856e 0x1dbc448873e850f))))) (q (q (q (q (w 0xa2e19d83350a1a 0x1cfa148c5410a51 0xd0e435832580c2 0x1d8c19a82f50eda) (w 0xc941cc428b8516 0x1dc42858763064b 0xdae0308398868b 0x11641ddc0df054d)) (q (w 0xff41f98536877b 0x125c54882ff0787 0x734084874e87cb 0x1d7406f80eb01de) (w 0x5c38388890252 0x122c31d85ab0e7e 0x1d7c028877708ca 0x7343ae41098ed2))) (q (q (w 0x11c1c381ff149e 0x122c31788bb0212 0x1ddc00b870708ca 0x8543af876900a2) (w 0x11c424543eb8e7e 0x4a42d0862f063e 0x37c2a08211008e 0xf9422b84590ee6)) (q (w 0x1d843b683eb0ece 0xd1414584270ed6 0xfec1ee80170e0e 0x1cfc286876f07e6) (w 0x1da402887770eea 0xc7e19287630ebe 0x37c22c81090ecd 0xc7c34f804b0bc6)))) (q (q (q (w 0xfcc19287630ed2 0x1c1c1a2842707f6 0x12c084431f802e 0x113419f83930ec6) (w 0x112405a84250772 0xa2c18f8345088a 0x1194245862f1176 0x109c00b87070296)) (q (w 0x1dcc2488290864b 0xc943b383e51522 0xe8c247862f126e 0x5c38384270296) (w 0xee43ba850d0ede 0x1ddc22480b5084a 0xbfc51d8763088a 0xc7c14583450eda))) (q (q (w 0xf960298200864b 0x148c3b38a910986 0xc9434f821507d6 0x1cfc286876f084e) (w 0xbfc51d87630a0a 0xd143b6828b063e 0x146c448431f8ed2 0xc7c39f850d0ede)) (q (w 0xd1607885e2864b 0x7fa2bec7670e0e 0x73415b458b842a 0x184e24b83c28b63) (w 0x241431d886f0eb9 0x1a7c0a58515091e 0x11c3b4839d00b6 0x1456383839b0e7e)))))) (q (q (q (q (q (w 0x52c232801910a5 0xec434f87770ebe 0x109c3b48515073a 0x1c1c1928763063e) (w 0x1a4c1a14515802e 0xc9619287630eda 0xc9619285150ecd 0x134c3ba85410aa9)) (q (w 0x1dbc3b9849d0992 0x8021a1c7710a12 0x7fa261c4c30a3e 0x130c4484515841e) (w 0xd0c1e180610987 0xbfc284876f0e7e 0x1ddc3b6828b0752 0xe742478633107a))) (q (q (w 0x1da41d8869f0296 0x1dc42858763063e 0x26b21a1c427064a 0x112c1a1870706aa) (w 0x142c3b183a90e7e 0xd0e18f83250ee2 0x272c22b838f0985 0x127428d84c8871f)) (q (w 0x18cc41e873f071e 0x5c383814b091e 0x1da421383b10d3e 0xd0c3b38775073a) (w 0x1d8c1d482ff07e6 0x14243b7828b0a16 0xc7c19c83250ee2 0xfcc1eb431f8eda)))) (q (q (q (w 0xd0e0098202864b 0x4c4f285210401 0x1442458019001a 0x1cfc3bb84650ebe) (w 0x1dba00cc31f084e 0xc6422240518636 0xa2c00c87670d26 0x159200cc769063e)) (q (w 0x2574101438f89ce 0x150445344c38402 0x1dc428480508ca3 0x1c1a00cc31f0032) (w 0xadc06f80f70bc6 0xb3c3ae86e5039a 0x17bc16f8a8d0576 0xe8c0ae848f0c76))) (q (q (w 0x81410a875f0d3e 0x1d9c232856280a3 0x37c318845911e2 0x19661d185e3091e) (w 0x1d9c22b84ef141d 0x150432c869f07d6 0x1c1c3af8773029a 0x148c00b84fd0c26)) (q (w 0x1dc4213877700a2 0x1cfc286876f0a16 0xfec3ba80190ec6 0x1db414582ff07e6) (w 0xc7c006897287d7 0xa2c1db873f042a 0x132a145c3eb0032 0x5c38343eb8326))))) (q (q (q (q (w 0x1966161850e89df 0x144262800d0401 0xc7c21387770516 0x14343b7850b0ee2) (w 0xa2e00c87630e7e 0x8043b380470211 0x148c26284c11522 0x141439f850d0ede)) (q (w 0x1dda084c50b0ee2 0x1dc439f810900a2 0x115c2be40518a16 0x241434f875d002e) (w 0x14419c836d0766 0xa2c2828667082a 0x1dc418f84270eda 0x643b1873f0a16))) (q (q (w 0x18c1cc40198ed2 0x122c45e844c80a3 0x114c486840c8213 0x13dc1b883508517) (w 0x1db40c3431f89f6 0x283c19d82fe8673 0x108a260c4970c26 0x7ea2bec137001a)) (q (w 0x1541ca46638326 0x134c29143958632 0xc6448f4665840a 0xbfc1fd84588ccf) (w 0x107c19a86719346 0x258416f4725884a 0x1d0612682d48e7f 0x2a6a3a5c8d505c1)))) (q (q (q (w 0x1d3e22e845b07ea 0x94411943338666 0xe62427c53d0a6e 0x21f64d68859926a) (w 0x26b4434c8690731 0x14f2453c319134e 0x22e61ea853704a2 0xf5445c82330a79)) (q (w 0x23560ce8272918f 0x229e03180bb114d 0xb7a3a5c27f0e95 0x108a48fc2c102a2) (w 0x24a618c89a707e6 0x24d627d8aa709e9 0xe5a4a8c31709a1 0x14b2199c39b0666))) (q (q (w 0x88429649339266 0xcfc27e84f88a5b 0x2586110826292bb 0x129c2548aa51005) (w 0x264c43489da92cb 0x10544354869862e 0xc5c267441587e6 0xcec19b842292e7)) (q (w 0x179446682629327 0x2c00684d09347 0x107c18886709353 0x442684671884a) (w 0x19161ce8644936f 0x1ab24dec0b904e5 0xc3c4bf49c782c6 0x80c158827492ff)))))))) (q (q (q (q (q (q (q (w 0x13dc1b884fa9397 0x27d6055840e93e7 0x1a8a4fbc2cf0de5 0x27e63cd870b0296) (w 0x13da503c4730915 0x2ac4e24a0d8a0e 0x288e2bb85be9443 0x4da515c80b030d)) (q (w 0x29360568a4580ba 0x29460ff800b03f5 0x1c640c34a59838e 0x29ae3cf818694cb) (w 0x29c629c83f70cf5 0x29d6107805d0401 0x1342274c4e90ab1 0x125c2654a7d892e))) (q (q (w 0x2a3e12982b2950f 0x2a4e0db81b303f5 0x4e254bc16314a9 0x25e415b4a9b80ba) (w 0x92c5474aa7838e 0x11942338700951f 0x2abe0cd8202955b 0x2ac637f843d0d79)) (q (w 0x2ace3f7843d0d9d 0x9d255ac0bb1535 0x11944f04ab78336 0x1bc423987f09573) (w 0xe8c35c4aad955a 0x260e4c187ca9577 0xaca425c84b035d 0x73418f4abd849e)))) (q (q (q (w 0x2afe0078136863f 0x73427d4ac190e6 0x26d629f89b49587 0x24aa562c4a9141d) (w 0x67c100492b955a 0xb6a564c9a9158f 0x2445549a39346 0x2b2e0e48a0c9157)) (q (w 0x7fa1dbc2f9076d 0xed417f4acd808e 0x2b3e07d8458876b 0x1c4a568c1c90e09) (w 0x6ec1394ad388ca 0xbe431f8a3695ab 0x125c18d871906a2 0x2b545688a6495af))) (q (q (w 0xf4c29b854f0466 0x283c56b834d05fe 0x1c6418a80130022 0xa6c4414a65892e) (w 0xd341eb488394ca 0xfdc18e831505fe 0x125c38c88830a7a 0x153c50681989107)) (q (w 0xbfc27b83d30a6e 0x1c6444189f3062a 0x220c4f98351092e 0x28da441c31b092e) (w 0x73a506c49707ae 0x664289822f0402 0x26a427d8a8303da 0x1314506849707ee))))) (q (q (q (q (w 0x125c38c831d141e 0x153c0cc44c59106 0xbfa0ccc3d30a6e 0x7b438c81991522) (w 0x125c44184fb1506 0x1c120ccc315098a 0x66424b84d1033e 0x13161a783968333)) (q (w 0x144e21784350da1 0x144c36d84310ff9 0x1f4c21e86cc8e0b 0x283621e86be9107) (w 0x283e38288830fbd 0x299636c84310ff5 0x7e60df804703f1 0x802541c1990e3d))) (q (q (w 0x2a620dac1b9036a 0x1164495413d827a 0x17043034a9988be 0x1a640ae87148c0f) (w 0x26406e488d911a 0xffc04c844895a3 0xb040aa88c487ff 0xc9620b8324918b)) (q (w 0x220a20bc88d13f1 0x2b454b45138a26 0x14560e485149107 0x28da4fcc0bf156d) (w 0xba41e54a37924e 0x211e17388468797 0x196a436c15510d9 0x56c01a465b8942)))) (q (q (q (w 0x21f6031887c806b 0x13a064c0e70191 0x297a027c5710b0e 0x66c11b45878012) (w 0x2b5622f8458956f 0x280642184971401 0x1aea56bc34f0665 0x1bb256cc7cf0746)) (q (w 0x9ca56dc6970746 0xcfc1454add8012 0x26f2145c3970602 0x1842b649bd8336) (w 0x2b86407818695bf 0x2b8e3ee85410fc1 0x2942572c51909e9 0x241004ae7839a))) (q (q (w 0x2bae0e481fa95d3 0x137e10084df0731 0x204a576c23114e1 0x2bbe407880b0a82) (w 0x129c0c34af1830e 0x2bd6115818695e7 0x2bde37e846d0fd9 0x2aa257cc5410ee9)) (q (w 0x4c1cc4aa980c2 0x2bf61ea853695f7 0xae415b82d315e9 0x2c06029820295ff) (w 0x8c451f800f04dd 0x109419a8998947f 0xaec1594335883e 0xc044c249998436)))))) (q (q (q (q (q (w 0x2b760058adc930b 0x2b52136c19d04d9 0x65c57a4ad58772 0x159a581c26f04e6) (w 0x1c724dac44f136a 0x215a582c71f0332 0x215e1428435014a 0x992583c0bd11a9)) (q (w 0x2a4c5794b098442 0x24cc1554a93951e 0x116c22b80df0772 0x6b60d6885e9267) (w 0x61a42fc807030d 0x38c3784b0b8f8a 0x2c3e33585a4961b 0x7ea586c0f11619))) (q (q (w 0x1a52588c189037e 0x1b7a0a7c153029e 0x1b9a589c0e701e2 0x1fd40c34b1581ca) (w 0x2c664018186962f 0x20a2392c3d50e49 0x121219bc3370676 0x11644c883371436)) (q (w 0x2ac133433787aa 0x161c4cb88729053 0xec42914a1b87aa 0x9fc0a282dc9637) (w 0x2c7e28b84f6963b 0x14841fb84f303fd 0x1841cc839b12d2 0xa9401681c49643)))) (q (q (q (w 0xf042964b238546 0x152c2e686728a5b 0x14ea2a5c23f044e 0x18b422845cd8462) (w 0x2c9e0c88200964b 0x2c6a594c15f1499 0x7fc1cb84df09e2 0x249426fc3b100b6)) (q (w 0x1e5c25782090d52 0x18c09b44f1840a 0x15042a485f09637 0xb0c573877e8be3) (w 0x1232595c7970fc2 0x5e445785fb074a 0x250c2b382890d1e 0x2cb60ae843b086e))) (q (q (w 0x5e42b288b70109 0x2cb423885fb13fa 0x1aa40ae82070be2 0x1f543d6892509be) (w 0x2cac3cb87e10e5e 0x10ec21b87db040a 0x17c2596c7df0fa6 0x2cbe2b3856903c6)) (q (w 0x1d2425784f11659 0x11bc2fd4b2d8fb6 0x23c40bc8b2f1663 0x19e414483a5074e) (w 0x17c42aa88d105da 0x137c354815d040e 0x1f543d689250962 0x1f4c3ef84af0e5e))))) (q (q (q (q (w 0x81459587970fc2 0x13c63ed874909e2 0x13c2597c28f14e5 0x268c3b244f1965a) (w 0x2b8c29c821b045a 0x20f425e85570a7e 0xa340c382db0bd2 0x12443eb81a309ae)) (q (w 0x14042b449a38fbe 0x5cc32085fb08e2 0x10ec21b85410be2 0x17c61a787d082e7) (w 0x159c27e846509ea 0x179c47881730aca 0x137c354815d05be 0x1f7c39787d50f5a))) (q (q (w 0x2cac3cb87e10fa6 0x268c49284910fb6 0x13c43cb84af1656 0x5ce3ed84911596) (w 0x11945278b290e21 0x22ec26287d1135e 0x2a3406585e5124a 0x13d43bf815d067e)) (q (w 0x6fc0fa81cd0d52 0x2c7c10a85170a42 0x12bc2488a0f02e6 0x1e5c3f087d30fb6) (w 0x259c262417389e2 0x123c27d845b073a 0x17b43e888af069e 0x240c16f845f08ca)))) (q (q (q (w 0x2b2c26f86a902ba 0x1f4c3cb886d0dde 0x1cbe4928b2b0fc2 0x1d4c3e8834f1249) (w 0x1aa427a877f02ba 0x2c7c10a8517039a 0x12bc24881730e5e 0x1e5c3f087d30fb6)) (q (w 0xb2c341417389e2 0x5ce0b9874889e3 0x734341cb1f14a1 0x259e161877f0e5f) (w 0x4ec0a68a4d0e21 0x1d22366c15b0d9a 0x102c37749a38e5e 0x4ec0a681550e22))) (q (q (w 0x26be44d877f05c2 0x17c20b9c50902e5 0x11bc2fe45f193ba 0x2bb451f4b2d88e2) (w 0x281621d8a049667 0x17ea598c4711661 0x15a42b383630a8e 0x1b345028b31091a)) (q (w 0x1f543d687490bea 0x22bc3ef82c30fa6 0x19042f385ed11e2 0x17d60b984930c72) (w 0x1dfc24889a30fb5 0x268c3bf45f58bea 0x6744db88d49347 0x1b3416e827711d2))))))) (q (q (q (q (q (w 0x1f6424887490fa6 0x268c0b985f50586 0x291a2fac7db0922 0x1ef43a489a3833e) (w 0x5cc3ec84910a16 0x9b447441738bea 0x17d636682dd04ee 0xfaa4dbc8ab11a9)) (q (w 0x5cc3f043eb89ba 0x23c1e541738f2e 0x1bbc07d8a1c948f 0x117c23284730fa2) (w 0x2cd60df82aa943b 0x13cc15b80df0be1 0x27413a45f1867e 0xb8413b8a3e966f))) (q (q (w 0x2ce63cb82e111d2 0xf9259dc5b90319 0x18410043e5833e 0x2cb259fc19f167b) (w 0x28141784b418af2 0xf2443186110f7a 0x1194238846f0fa2 0x159c1dc809108be)) (q (w 0x1f7457185290a56 0x1f4c0b987d50f5a 0xbfa5a1c7df0fc2 0x2a444d48211062a) (w 0x14fc2b384650fa2 0xa8c10d83f70a72 0x1f5c48484f5037e 0x1f843cb82c30fa6)))) (q (q (q (w 0x14440cf84ca8423 0xf2c22642118422 0x3cc1b184370876 0x32c44e875308ca) (w 0xcfc1a781bf0fa2 0x1f5427e84f509ee 0x179445d87df0fa6 0x3ce3cb87e1151a)) (q (w 0xf4c030897f05fd 0x14fc23285370fa2 0x17dc07985650ad2 0xb0c3eb8211124a) (w 0x179c47885e50bb2 0x1f4c36687e1151a 0x2292079c5250f2e 0xa8c388821b166e))) (q (q (w 0x8040df804700c6 0x17942ec82c303f6 0x1f4c36687e1151a 0x2b7c13a43cb8f2e) (w 0x83c29088f9045a 0x24940cd83cb0426 0x22bc5a180f3092e 0x24dc2f388f10bda)) (q (w 0x1f841618a8d0bca 0xf2e3cb87d30d9a 0x148403081e113c9 0x4c59041e1967a) (w 0x7840c488970436 0x1f7c3eb83cb0eca 0x3cc24b8925119a 0x23c42f688af1686))))) (q (q (q (q (w 0x2a342f289370bce 0x1f4c36687e10586 0x25a44f240f38f2e 0x291c22641e187a6) (w 0xcfc1a787d113ba 0x1f5427e836309f2 0x24121e5c7e10fa6 0xaec59585f10a2e)) (q (w 0x10dc21d83cb0ad2 0x249450e848b091a 0x1f4c36687df0fc2 0x23c445781cd0f2e) (w 0x17942f385ed1176 0x1f4c36684971672 0x1494079877f0f2e 0x3cc3bf81cd0d06))) (q (q (w 0x21cc00684ce8797 0x225c4cc8b428be3 0x233449b88f1115e 0x26bc2f285e70bda) (w 0x6240ce876511d2 0x1e5c3e986cd0fbe 0xf2c079877f039a 0x14742f846838fc2)) (q (w 0x73424d868303f6 0x17c61e580f30efe 0x13f4341ca490bcd 0x17c44b384f705be) (w 0x1dfc0e683cb15c6 0x1f843e986cd01e6 0x2d0a079c7df0f2e 0x17b449b88f1115e)))) (q (w 0x1d221e5c5e50bce 0x14243ec40f381e6 0x1d9607985f18fb6 0x67c44ec0610985) (w 0x131c290839892cf 0x259a263c20303fe 0x1d243de876501e6 0x266607987db0a16)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(11,12215115830),(12,14564114486),(15,65288783422205408773849233),(25,309517654212968340240143351840),(26,4464548965583463874585),(27,63475320946320323218677814),(34,544755279439118144216222564496),(39,23576488605835282576695306),(40,936862535235526815),(44,174),(47,1026942225236975816),(54,15089733922307694649371),(66,11806479223652350337056),(69,846853145309220565352855535686),(74,114859759342597481028821024),(97,1282437145588709876344517400990511179273355296),(100,58654213782778251633642296189116481565),(101,37781330205425513064038426),(121,129206978265136),(132,29319845736440270149992480),(136,36574286084320138514137113),(143,73450951463264434129682638),(158,10551785325185745502233),(167,684626314707345437),(185,14362107990),(188,14905419600110310195234),(198,161635054714919),(204,1094503917570736158),(214,16617053857906804222971016431100248073),(215,12618090910408166268950),(218,128104850071694),(222,70124486732194071539032209),(226,1342130966025822218),(229,8966176069101918019757),(240,8966144560948567466186),(252,792729752825061391),(261,30225064172449968842620944),(264,63144699078108942595454821094296043579),(270,2028404386284037923462673126932490),(271,1094477526070509718),(274,1666430276136091730),(275,11289920813158069854226),(276,11289920815357093109778),(282,1089973926376063130),(283,1089973376687325334),(285,133055538471123),(288,1715924790516842528),(289,29319808829428677921341469),(290,102816485294234),(291,517249969341432039186687935647780430217282),(310,1040432681274720431),(312,12987052816778589241376),(323,1067466924429287566),(325,4219253764885110406635521900691482),(328,13651153631026661310546),(340,1418702609883824188),(364,93696068076206599713513494),(374,36574286156395326617550880),(375,37783211944482009621430304),(376,14794739153262386675778),(388,1468229558850879559),(399,8670987648019868377263),(402,119861331779735),(409,8412701699742960402574),(410,8412710711340798935190),(411,8966167083895043580058),(412,819754099772031030),(414,65289669010057027776749704),(416,1292566082363932698),(417,109413152407694),(418,29319808829436374502596625),(419,12175328513094859710474),(437,114363102445743),(455,14020088509751536091179),(458,968388282987135121),(469,1026937277300465809),(471,109412145684622),(474,1026937277300441233),(475,959381633421082768),(477,1414215499172503594),(478,94908794393544593559216170),(481,133605831155925),(482,12618090910408166268998),(484,12470404365078758055954),(485,97025226306669232641245216),(486,12470512453668838203410),(498,127005405601937),(501,127008761045161),(507,133605831123122),(508,1697892797673570336),(511,977391082450165909),(513,10551893412126692425745),(517,102815075917981),(522,8412692696942356586638),(523,10604380193),(525,113808983597127),(533,122408203798455938494070850),(547,14020088512500852293692),(570,2028478672963555933725056765018140),(574,14832844956),(575,113810125045910),(576,121510196510876),(578,133605361385687),(579,29319845722928921511723030),(580,963220717485135060304172531784),(585,194620672491619),(586,118761685827751),(588,15705358563),(589,16242229475),(590,16242262243),(605,13651113095330674655303),(608,8966176092744169758924),(609,1053944579131490446),(610,1058466322915647630),(611,8523418192980424867982),(620,1621353597059530792),(623,1058459723698135185),(628,36574286124867380446691360),(631,12214255646),(632,123617277192009961460531234),(641,1639370194860736556),(647,309521584070535900715876286496),(649,117657945710681),(650,129204361732238),(662,111829918476942290041921591),(665,113810125013019),(677,36272091640008663909163026),(678,13724936101522781667380),(680,16443408564),(693,1751936541212688394),(694,114363102060686),(695,1769950939722170378),(696,1787965338231652362),(697,14315123789751604543522),(698,2312442300355490579888528234397714),(699,1823994135250616330),(700,1842008533760098314),(701,15089887040847405711394),(702,972895727750733974),(703,1932097572630560800),(704,3547451),(705,37782916774058281973399612),(707,14430126223),(708,3481873),(709,96218677125262),(713,3449113),(714,3514649),(715,3547417),(717,3416349),(718,3514653),(719,3547421),(720,3383583),(724,3514655),(725,3547423),(726,118761685909711),(727,14647165183078376472610),(728,1058449279075868826),(729,14499591248083033849922),(730,128452353245149422426865676),(731,36573843362462369485094944),(732,3186983),(736,3350827),(737,10551929453568162258958),(738,3186995),(739,282280554205729115229634494482),(741,1382641371768307722),(742,1099011913835569335),(743,127008761307319),(745,3449143),(747,3547447),(748,3383611),(749,3416379),(752,13872496542762679066649),(753,3579064710499651502097),(759,3547457),(760,128658297241686),(761,247613398103517356855681761290),(762,6490943066150783559806292129751100),(763,129207784562893),(764,215511393419342),(765,14942313105852063088706),(766,15052993570294320398402),(767,846813858651681905616595124311),(770,3187019),(771,2711851),(772,222108463185998),(773,224307486441550),(775,3187027),(777,1094503917571219669),(779,127558852665527),(781,121510465020114),(782,3514711),(784,2842945),(785,10551929453568162258970),(787,3514715),(789,1044962122311065775),(790,1562782060006162458),(795,101167352037427),(796,3252579),(798,16443408573),(799,1040451374918820039),(802,113808983597131),(803,16926990841650492131713038),(804,11806208973589243494429),(806,127008090284182),(807,3383659),(808,13023964332520536506428),(810,29319845686869884500394006),(812,309521584070535900715809177632),(813,2454431560583041301546289728946210),(814,120410483581133),(815,8375664079363223412878),(816,133605831188693),(817,1040428282691272873),(818,129756331581489),(819,118211460325521),(820,3416435),(821,3449203),(824,69823878784448976383066262),(826,1292583126337929242),(829,16443408569),(830,8296213655892576140887563882840074),(833,1445724207648178236),(834,37782916774058281436413978),(836,1589839395187032124),(837,126456051654710),(841,1058466323519676623),(846,126457663111222),(870,7895994646814563770401),(898,10201276503),(914,8966144560948835467414),(919,129207784399023),(927,19647258443765338347929626),(928,103915862720668),(931,37782510927659966457446429),(933,19647073926779507122053142),(935,8412701700842472407194),(936,128656686366774),(937,309514329630174497402702397472),(938,29319698112935438443741216),(941,299610809205174961963494801433),(946,126458199195696),(1044,11437373169657520111647),(1045,113813011112078),(1046,127008090284185),(1047,2629919),(1048,1445673074652561430),(1049,126454038577241),(1050,11437373169657520209951),(1051,10551947470165694996502),(1052,1589806406348177440),(1053,1292568830941724704),(1054,3449209),(1055,12282306713),(1056,837722313356206107),(1057,1094503917638443206),(1058,118761685827727),(1059,262473514573395310948597170186),(1060,1026940026482163865),(1061,284755528881373903497283764246),(1062,3088737),(1063,1094498968359354550),(1064,36574286124865180886564896),(1065,12986944725439260139551),(1066,2892063),(1067,4464580488031405129753),(1068,8634058125027915120782),(1069,2892091),(1070,1589803657770385434),(1071,1053941280395296874),(1072,114363102445735),(1073,1058466873409683663),(1074,100615380738099),(1075,1094495670428688586),(1076,8523422700980246069390),(1077,8412692695292820635790),(1078,4612122915974116933661),(1079,15975290227836303171598),(1080,129758144512043),(1081,1058448728514674830),(1082,1058459724436398255),(1083,101167352111254),(1084,101167352111257),(1085,1094478076094898346),(1086,8634058125027579388063),(1087,819690870134980633),(1088,86441553801713007995387935),(1089,10671562897),(1090,101167351095319),(1091,1058448728716075162),(1092,10551947470165694996494),(1093,86441775180659589822799886),(1094,86871082803233),(1095,871575682010008341325995057232),(1096,127558852591791),(1097,282280554095039643588122443794),(1098,968374535870169230),(1099,11437526296992653131814),(1100,1094498968695120022),(1101,11806479192865622130736),(1102,1053956124741853350),(1103,10551974489564368805902),(1104,2629947),(1105,309514328670813196232205615135),(1106,19647258394216945615552526),(1107,1026938926433427615),(1108,932341340871843994),(1109,11812593815),(1110,55314591967526261657600136),(1111,3514721),(1112,2892097),(1113,1445708812874547232),(1114,1292586425543950368),(1115,3121473),(1116,1094498968963571893),(1117,3383643),(1118,2892123),(1119,96218408689806),(1120,2580767),(1121,916177787583101432530488442964),(1122,29319845686888028321480733),(1123,8966135553749580988598),(1124,1040449725382910154),(1125,87420771762254),(1126,3383607),(1127,36574286156372784414244886),(1128,36574286084320138514333728),(1129,2629943),(1130,1040432681274695830),(1131,1414228693312036890),(1132,2810167),(1133,1292563883072208918),(1134,3449175),(1135,2810143),(1136,26599578080272879938953242),(1137,3383639),(1138,777500098112323837167787278395),(1139,2547999),(1140,117659958689849),(1141,1040432131183337622),(1142,117659958714422),(1143,2892119),(1144,3416445),(1145,6442917943),(1146,12214599737),(1147,932341891634380959),(1148,963869287847886934),(1149,14315123807345938333762),(1150,98967590600828),(1151,133606032556210),(1152,16309330098),(1153,29319845722916825407553568),(1154,1062978718233223343),(1155,932341340804694166),(1156,1094504467595583658),(1157,3416411),(1158,2842967),(1159,1094503917571162290),(1160,127006881996969),(1161,1044962120432017583),(1162,1040432130981970062),(1163,126457662914590),(1164,128656686170142),(1165,85766269542459),(1166,8929061886975671803965),(1167,11806208973588706598929),(1168,1053928081825734717),(1169,19647110820264355939139598),(1170,126458200178774),(1171,16309330130),(1172,118211795869846),(1173,14631010397),(1174,8523368653936024666248),(1175,87421711761553),(1176,127007553347726),(1177,544759813427198308464242081834),(1178,1058470170803519662),(1179,3383667),(1180,3039553),(1181,716158662750707862),(1182,968361341596418201),(1183,12416630957),(1184,1053962723422486682),(1185,37783211921949166198521888),(1186,37783211921949165929889821),(1187,3039543),(1188,102816753819802),(1189,1445688469694595098),(1190,19647258443769736931311642),(1191,1094477526070542490),(1192,1040455773166624934),(1193,13872496542212319518776),(1194,3121467),(1195,86869271273502),(1196,128649974456375),(1197,13651153631026661179442),(1198,129204025663563),(1199,83567246254135),(1200,11437499272096421175334),(1201,19647258443769736394440730),(1202,125908511481958),(1203,1053969320290762927),(1204,125358554357967),(1205,113810192195734),(1206,1058466322848465038),(1207,1589837195895308344),(1208,96216797241383),(1209,1044962121573064870),(1210,1058448728581857422),(1211,711635265403674654),(1212,103915594293390),(1213,96218677321870),(1214,11585073225236054728730),(1215,13893181582),(1216,1540347076943732806),(1217,1089984367642452046),(1218,1040455769877454919),(1219,1396207697464320022),(1220,35188197744665),(1221,113810661957786),(1222,972895730905194646),(1223,8080624275417260540046),(1224,1094495120404332698),(1225,128107534688406),(1226,702630265642000443),(1227,14430126247),(1228,117660227125296),(1229,936862535503962271),(1230,118211393175753),(1231,113813010833550),(1232,118211594494102),(1233,127008761307311),(1234,94907170881870340119027738),(1235,118211594543254),(1236,15503999119),(1237,13872496542762007986201),(1238,932356186829086879),(1240,1094495120471548054),(1241,1026938926232289433),(1242,7708172377343631389729685710012442),(1243,1040432681274704047),(1244,1058466322915647686),(1245,10551929440923711389721),(1246,101167352111263),(1247,133056142303399),(1248,1026938926433222798),(1249,309504657042854804172140847118),(1250,16926990841650492131688462),(1251,725166961449500688),(1252,986391685037965471),(1253,56524034363536096271450254),(1254,29319698144468883111936022),(1255,27808651491856696322809878),(1256,29319698112917294823981078),(1257,29319698112917294823981070),(1258,127008023134358),(1259,10551803340134145040406),(1260,68916704768358342830153928),(1261,1040449725517127830),(1262,12765709902292852490266),(1263,1562802403186245664),(1264,29319845736440270149648410),(1265,35063091961364546388115530),(1266,13960339658),(1267,113810192195738),(1268,12618009843415447429145),(1269,936862535235395729),(1270,716156463458951310),(1271,36573216146123571549315086),(1272,1099011914909311159),(1273,129207784546474),(1274,12617969311018801094687),(1275,702630267789516861),(1276,118209782366383),(1277,1292563883072307222),(1278,269902968788159846498022473772),(1279,26599578134303431016497166),(1280,133606435258599),(1281,127008761110697),(1282,12987052816778052313120),(1283,12987070831177165439005),(1284,1873550777474809888),(1285,1044962121573015718),(1286,5829855740962542395422),(1287,14362542169),(1288,269902968788159846498022473789),(1289,1589839395724034140),(1290,8634067138824441004186),(1291,259998239548003133278107533346),(1292,87421510402081),(1293,8966176086146227331247),(1295,1855551773738893404),(1296,26296202859679909463449614),(1297,1346612574749343754),(1298,14497276114),(1299,113813010128967),(1300,127005942538418),(1301,1089970077414260850),(1302,10551929440373620023313),(1303,32947139645564276338475018),(1304,29319845686869884500393998),(1305,13356171447),(1306,2515308503280075497729613917339700),(1307,133605831114962),(1308,8966176092744169717970),(1309,1058460275534569670),(1310,824256049930616982),(1311,133603213639863),(1312,109413689344166),(1313,1711502556964552764),(1314,96218006151318),(1317,70730683825120790760251596),(1318,96218006151321),(1319,12765561280205473407007),(1320,11812593834),(1321,120410079993883),(1322,87971601760401),(1323,118208238706833),(1324,102816149790893),(1325,118761685434451),(1326,3039579),(1327,118211594076303),(1328,113810125070489),(1329,29319845722916825407553565),(1330,1089954680358510679),(1331,1026942225773822109),(1332,113652309244507546731610184),(1333,98967590600768),(1334,972895731106177177),(1335,262473513392650549699564290058),(1336,133605830893746),(1337,11806353092076122865689),(1338,96218878623903),(1339,127008090284191),(1340,1783485382936592428),(1341,127008761372873),(1342,1094503917571063974),(1343,824258249557745814),(1344,127008761233591),(1345,1058472916629209118),(1346,1089998115900416159),(1347,1094503917638443174),(1348,62871706699349633019265160),(1349,11806479192865622130720),(1350,11806479192865622065184),(1351,102816753819818),(1352,129207784661197),(1353,8375664084311025746090),(1354,127008023134391),(1355,87421443293329),(1356,115459191160925),(1357,96217939001494),(1358,1094478076094898330),(1359,53199119357155448965939336),(1360,9003105606939157643476),(1361,129207314809039),(1362,1044962122311327951),(1363,842269349196808334),(1364,127007486197935),(1365,8412701696994047139994),(1366,119857237205085),(1367,100617059385486),(1368,702645111263797276),(1369,981868288160776281),(1370,118209245339802),(1371,1089973376687399062),(1372,37782510941183411468107802),(1373,648584323549241423),(1374,846779546430947477),(1375,91819959640206),(1376,8670811983991813693582),(1377,1058470170803527855),(1378,15504023778),(1379,127005405601934),(1380,127008761053359),(1381,129207784300717),(1382,96768768688143),(1383,990912328639144093),(1384,65288783476248604570755208),(1385,8043492053604476100638),(1386,120406858768467),(1387,8670996655768945770638),(1388,927820696397815889),(1389,7600761199081552486428),(1390,12349530255),(1391,114363102257303),(1392,98967590600824),(1393,1089988765688963158),(1394,1058470171273412785),(1395,129205167063215),(1396,96768768655511),(1397,1058442681200779430),(1398,1094498966815842487),(1399,16242221173),(1400,1089970077414260853),(1401,124806650757288),(1402,8412557571359201657000),(1403,8929206002164486258781),(1404,819723859510845494),(1405,114363102191758),(1406,1099011914909573335),(1407,68915671624569631903293594),(1408,96218677297297),(1409,69823878640316744065187990),(1410,1040418382992457758),(1411,8523364137141049614495),(1412,11437499272096421175318),(1413,927840490828922958),(1414,981870484633411611),(1415,3039519),(1416,96768767647783),(1417,711654509138894875),(1418,6862891406993494630427),(1419,98967590600800),(1420,1035926881885814886),(1421,932341340871843990),(1422,11806208974138932191257),(1423,129207784317098),(1425,94911671576630870917136428),(1426,27808651491857247890653210),(1427,96768768680078),(1428,96217939026073),(1430,123315045737123898500644930),(1431,11806461196059701379097),(1432,122408351372412926619615298),(1433,133605830910135),(1434,1414224295198343194),(1437,213861857034279),(1438,113811266068646),(1439,127007485984943),(1440,2535548817784198423396313035063306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c4d7c51d099d 0x28760cf80610636 0x268c50e8061098d 0x1f6c28584c78f7a) (w 0x1d243b2899901e6 0x67413b863681e7 0xd8c1d389fc8c6f 0x159c2b4848d0a8e)) (q (w 0x17b445785e711e2 0xd3c0f088628ecb 0x1f5c22f84650fa2 0x8020f0c7e10fa6) (w 0x266603087d78336 0x7843b282dd11d2 0x1f6c26f86a9040e 0x8143ef87d50f5a))) (q (q (w 0x1f4c36687e10586 0x259c3ec41e18f2e 0x1dfc0f084e10a12 0x1764478821083c3) (w 0x84624b85e50bce 0xb742fa822d11d1 0x2b2c1f588f90422 0x249428587db092e)) (q (w 0x1dfc16181e10f7a 0x1e5c3e986cd0fc2 0x84656e87d683c3 0xf2a0f0c1e101e5) (w 0xf2e3f087970586 0x9dc47482050421 0x3cc3ed83cb05ba 0x1f4c36687e10586)))) (q (q (q (w 0xef43e843cb8f2e 0xee422f846509ce 0x23c429485670aca 0x17942f385d9126e) (w 0x1e5c16187d302e6 0x1f7c57187dd0fc2 0x9dc4db88e882e7 0x14243ec817305ba)) (q (w 0xb0c07982050796 0x1e5c3e986cd0fc2 0x5ce3a4877f03c2 0x3cc1028ae70fb5) (w 0x131c3ec40f382e6 0x5cc07985090a16 0x3b42b540f38e92 0x7862d78a7882e7))) (q (q (w 0xef6282834b09f1 0x13e21e4c3c90a5d 0xf5a1e5c505069a 0x11421fbc53d07ee) (w 0x26d2263c56909d6 0x80226fc8f11216 0x62444b44eb808e 0x1fc19385f28a0b)) (q (w 0x159c1b2802307e2 0x4a4093848b091a 0x22bc343810f021a 0x177c2ec859d0b52) (w 0xb240718473054a 0x3c423286548047 0x96400280d280ff 0x16e42b9436584a6))))) (q (q (q (q (w 0x16be56688888b3b 0x16e62f285d912f9 0xe5a2fac5db12f9 0x3a40b946a98696) (w 0x1b36053856a82e7 0x5e424985450a55 0x1b342b947498c82 0x119407884de8ecb)) (q (w 0x13e226fc0f111ae 0x7c427c47d38392 0xecc1da47d583d2 0xa8c04685c68767) (w 0xfc03d43b5854e 0x20dc44282a480f7 0xb7c2f285a10bb2 0xfa42a647db81e2))) (q (q (w 0x4722a6c5570ab6 0xa4c568411d8132 0x1bf42a08700910b 0x207428587ca91d3) (w 0x26d614086e492cf 0x1fba2e5c5cb0451 0x156250ec82708ca 0x19dc16e8a478abe)) (q (w 0x36253cc5e51493 0xe8c3e64acd800a 0x2b46245848d085e 0x3d62b8859901e9) (w 0x166617282e90825 0x624571c20100b1 0x172a590c205008e 0xb82046c171011a)))) (q (q (q (w 0x2cae13e85cb8412 0x27ee05589fb0c45 0x1bb259bc4650acd 0x125c4104b39859e) (w 0x2d0e286850b1036 0x66648c8199122d 0x1be25a2c8e313e9 0x7345804b4789a2)) (q (w 0x2d260c488729603 0xc0c21683a11399 0x2d2e03082028607 0x2b44245842f0d71) (w 0x1bfc56d827095a3 0x209c56c827095b7 0x2b465688adb08e6 0x123c23283a30f7d))) (q (q (w 0x11944254adb8916 0x257c43f86c2969b 0x257c4c486c690ff 0x2d3e28586d69313) (w 0x61a5a8c18f0401 0x202a5a9c2170432 0x237c2e14927924e 0x1aec23286aa96ab)) (q (w 0x2b4e56987228d57 0x15525abc50b0f69 0x1d9a5acc4a50942 0x28423e8c7d10156) (w 0x28462b1856706c6 0x2cb203dc21700f5 0x9440c3421789e2 0x2d6e078875c84a3)))))) (q (q (q (q (q (w 0x46e23b809b0235 0x2cb25aec09901a5 0xa5400f4b5f80da 0x5540ae8696803f) (w 0xa04217855a96c3 0x26d64da86fe96c7 0x2d963b182810f99 0xce619c828115c1)) (q (w 0x2d9e41084650fd5 0x61a5b4c1410dd1 0xfcc2224b6b83d2 0x1e44444872287e7) (w 0x2dbe0a089d696db 0x2dc60a681470d8d 0x2dce0a6815b0d7d 0x2dd6365843d0f99))) (q (q (w 0x1a525bbc43d0f1d 0x2dd41d186b9087a 0x1a5a5bcc48b091a 0x53e0a786bd02b2) (w 0x2dee36e843d104d 0x1bfa5bbcb770d89 0x11cc3e74b7d88e6 0x119456c4b7f8dda)) (q (w 0x2dea5c0c48f0916 0x209a5c1cb7908ca 0x2e0c5c04b7d96fa 0x24d61a789349707) (w 0x6be0d788df106d 0x2b6a1e1c3c3146d 0x2e0c35587f11566 0x2db43f846ab96f2)))) (q (q (q (w 0x1e4407887f095b7 0xdd61ba847a96db 0x2de63e583a30d6d 0x2bb25c2c3170845) (w 0x1e020e5c1cb0932 0x20dc3784b8781ca 0x6e42654b8993ae 0x2e452a4b8b832e)) (q (w 0xcde254833694ab 0x7824fec4a313f9 0x50401141e18946 0x5060b8821c8047) (w 0x1d1a0b8c4970a6d 0xbd41db421d82aa 0xfd417c8a14876f 0x61a17cc94107b2))) (q (q (w 0x2e44b541ed83da 0x1be407387e887b3 0x1dfc21787828e8f 0x2084284881a8eff) (w 0x20742848816942b 0x1fdc28687c0903b 0x2e3e28687ce971b 0x2e46025850d0d65)) (q (w 0x1f863ff842f0fc1 0x1e225c9c4650915 0x1bea5cac78b0a12 0x1faa5cbc6f90a12) (w 0x1fa25ccc7e90a12 0x2ac43794b9b88ca 0x2e7e07182a4973b 0x109c52d4ba18592))))) (q (q (q (q (w 0x2e8e28587c694b7 0x2c5a5c7cb8f1035 0x2e9647c8ae1085e 0x2e9e1dc845f10c5) (w 0x130a5d4c77f0f1d 0x71c0c34bab8312 0x2dc45b9870a975b 0x2ec60ac86a2975f)) (q (w 0x2ece3bc815b0d89 0x2cda4f6c05713d9 0x121a120c4650482 0x117422d83b908be) (w 0x2ec65d886c6890f 0x109c217841f01e5 0x2da65b4870a976b 0x114422783e3108d))) (q (q (w 0x5540a686de87c7 0x534387484796d2 0x53438d4b698f2a 0x16044d24bb78f42) (w 0x2ee6284871c934b 0x2eee3d085090f45 0x172a5dec1ff00b1 0x14343be45cb851a)) (q (w 0x14343654bbf8f12 0x19d633a88889783 0x2f0e109818f03f5 0x1a82177c54105dd) (w 0x8145464bc58746 0x2e8e5d18814978f 0x2e5a5e4c9690725 0xbba5e5ca15059e)))) (q (q (q (w 0x14343e44bcd8592 0x1c6a5d1cba30a12 0x56c34a4bb99772 0x198423d469582ba) (w 0x1ba40a986a28cc3 0x16c2c5415396c2 0x1c640a6879e979f 0x2f4e286881897a3)) (q (w 0x1f325eac509103d 0xb0c26f4bd397a6 0x21941524bd78bb6 0x21962f685df05ba) (w 0x26e61a7874f1371 0x2eb25ecc19b1139 0x2f6e1008203036e 0xf6e49483db134d))) (q (q (w 0x25f25eec3b912b5 0x22ac4944bdf81be 0x2f8e04e89d497c3 0x27b25f2c09d13b5) (w 0x2ec2be49ed8162 0x2fa605d847e97cf 0x21125f5c9890ebd 0x4fc34b4845801a)) (q (w 0x3c422746978292 0x2fbe02586ba97db 0x1b5c5f8c2c30069 0x2fce3fc87a3103e) (w 0x1f021bac3b706e9 0x5343d143b796d2 0x5343cc4b698ff2 0x1e645f886ce97eb))))))) (q (q (q (q (q (q (w 0x1ad25fbc7e30fde 0x2fd43894bf982ba 0x1c765b4871c97eb 0x2fee3d1815b0dad) (w 0x20c25fec5ef1515 0x11ea5ffcb1d0142 0x15f2600c2f305ea 0xd4365815f0162)) (q (w 0x1f043ca82c30f9a 0x1fe22bec47d08be 0x2ca423e4bf997f2 0x300c2858bf29807) (w 0x15f602c857d08be 0x1a5436881570d59 0x1a5628587a282af 0xdbc27a853513f1))) (q (q (w 0x107c1fa847b06f2 0x2e0c5c64bf3817a 0x17b41bc88af023e 0x21fc1fa8a8b08f6) (w 0x300c5fb8bf3144a 0x2f9a5c1c05908be 0x15f423e8b8302c2 0x2e0c09d8be69707)) (q (w 0x2f9e28687a09707 0xfd423d8379023e 0x15f45c18795144a 0x2e0e28587ce8afb) (w 0x11ec1bc8b4309e9 0x208451283f500be 0x1f3c4098c011706 0x1a543ca405f8afa)))) (q (q (q (w 0x1fac28587be8afb 0x2d0e2f38a8a8d2b 0x2e0e3e08b6517ae 0x1ad45eb85a30805) (w 0x2fce078850b0ff2 0x2d0a5facbf50fc5 0x1dc440f8bd70502 0x2d0e5c1850b0ff2)) (q (w 0x9dc0fd81bf12c5 0x2e8c5a189b7033a 0x258e07882c300b2 0x47c24b83790cc1) (w 0x160446b853a823f 0x11ec34883f50802 0x117c27e83790ad2 0xe8c45a84028803))) (q (q (w 0x19865f387948807 0x235e3df850d0fd1 0x18b6078862d17d9 0x2fcc2f38bd70f81) (w 0x258c1028215151a 0x142c5b4496380b2 0x6642be8963076e 0x6fc1b784f892c7)) (q (w 0xb0c316847b0802 0x289433083b907ea 0x6640788963023e 0x1fa202fc05f08be) (w 0x142c28687eb023e 0x208202fc05f0f7e 0x206a200c7cf0a16 0x1f3c200811f0a1a))))) (q (q (q (q (w 0x99a02fc05f0c5b 0x137a3f5c2830316 0x2d0e2d184df8bb6 0x258c5b4cb2900b1) (w 0xfec224811f08fa 0x47c34a805f1802 0x2e0e526805892c7 0xedc504cbd71411)) (q (w 0x1f043ca8b690e1e 0x9d449f4bd788be 0xc00581cf01a6 0x45c52f853500ba) (w 0x13d427c8133026e 0x112414d80b102be 0x2edc504400387f6 0x19842868b8d122e))) (q (q (w 0x109c22f8bd70006 0xfec224836f06f2 0x300423e8ba311ae 0x258c02f83fb08f6) (w 0x5344ef8a4e8007 0xe001862c80bf 0x1fe208bc3131365 0x4fc38a41cf97f6)) (q (w 0x18b6423879b0de6 0x211e3e0850b0ff1 0x15ca46dc8db024d 0x2ec43cd493f8512) (w 0x142c403496382ae 0x2ce43e749df8f8a 0x1df4285878a9413 0x30041fd844894bf)))) (q (q (q (w 0x112623e815f14ee 0x5a259cc22f1759 0x22ac3264169905a 0x11240b48215175b) (w 0xc74488818682d3 0xadc15a81c7045e 0x5a60b480588893 0x464001844914bd)) (q (w 0xfec23d82fb022a 0x45602c816908fa 0xad208cc00314bd 0x4aa0b4c2b71672) (w 0x175c13382e11642 0x18ec05085ef0b56 0x20b417dc6ab0d96 0x1d92224cb650ec6))) (q (q (w 0x2cac170812b040e 0x17bc2d588f1012a 0x1234077863b0c62 0xa041d1804b0806) (w 0x201440f86b50ee2 0x100e2858b570e6e 0x20f417086650ab5 0xde431d86330bde)) (q (w 0xbec21388491702 0x1f345b287630892 0x66442389df0806 0x464205845f0afa) (w 0xbee23e8375022a 0x10021bac23113f1 0xbee08c837505f6 0xf921bac50b10bd)))))) (q (q (q (q (q (w 0xbee17d8403842a 0x102c17d8403082d 0x1a5423e81150232 0x3dc49e411580b2) (w 0x45608a8ba28233 0x134217dc31d1121 0x2ad2205c31d033e 0x47c5df444981ee)) (q (w 0x2942001c003022a 0xdbc482411f840a 0xfd430d436f86f2 0xc08a836f08f6) (w 0x54434c400380b2 0x47c17041158dbe 0xdbe31c8652823f 0xde63fe814d0e41))) (q (q (w 0xfd63b4814d0e0d 0x45223dc2050e95 0x260c3e641158d2e 0x1f34285881e88fb) (w 0xa944aa84468c37 0xe1c1bf8a308c73 0x4a41c1848c8ca7 0x18a445d85ab0c5e)) (q (w 0x2532329c65308a2 0x235413a82770436 0x245574665833a 0x1ad60738b248d2f) (w 0x1e223b2c8df0825 0x113a42fc6f90592 0x2c52482c5a31216 0x4aa49ec127106e)))) (q (q (q (w 0xd24464494d8096 0x22244178a8a92ab 0x277e10683e49307 0x38c48f882f0251) (w 0xe7c231848c923f 0x2abe07181289463 0x17ca57fc0fb15fd 0x17ca1f0c3e1011e)) (q (w 0x6f21f7c3ef0102 0x65e0cb84dd052a 0x27c0668081024d 0x57444186b68103) (w 0x53438f815b0db2 0x1bc090409f8f4a 0x48607887ec80df 0x28aa04fc09f0ff5))) (q (q (w 0x7344bd41bd8526 0x16942e988288be7 0x22f645e8450962b 0xb8416e81a509e1) (w 0x2ce6232844c9657 0x113242cc8590735 0x13425abc6191216 0x1d9409644d1833a)) (q (w 0x2e061098058825b 0x1625d8c1fb00b1 0x14402c4bd7839a 0x2f9e031805880a3) (w 0x16228ac515030d 0x80c02c4bf3833a 0x2fee10a805897ef 0x300636380a50ebd))))) (q (q (q (q (w 0x300e0f381df054d 0x16243fc87f17d5 0x81c2bd4beb90e6 0x19d60788674980b) (w 0x24f65c4893d0f01 0x29625c4c0b9046d 0x5145ff4a59841e 0x301e0e6811e97ff)) (q (w 0x103a604cb650f29 0x712605c4350146 0xd74303c3470c0e 0x2fb422981db0062) (w 0x160431382ab054a 0x3c4297866f0cda 0xd760a289ba83b7 0x1172606cc0700b1))) (q (q (w 0x6c03e4c0f869e 0x2cc4564c1180a6 0x20ec094401d803a 0x8f611e85749077) (w 0x2d2a456c46708a1 0x6ac50b4c13833e 0x305610d8504942f 0x305e2b484e508a1)) (q (w 0x27d458485530a59 0x237431485d70156 0x18961e086250cd6 0x16260cc0b90271) (w 0x10b42fe4c1b9696 0x10c4247442d8852 0x22b607388ac983b 0xb741038209127d)))) (q (q (q (w 0xe9c47d493f85be 0x4fc3244c1f874a 0x308e4d489149843 0x2c92418c83105b9) (w 0xf045ab4b258586 0x11b437d4b57878a 0xa043bc48219042 0x4fc37f4c258f1e)) (q (w 0x27c2e14c278f4e 0x1e6a614c7730e3e 0xd9c0f04b7196e2 0x23c41c782a29857) (w 0x84c331438f8bb6 0x104446c8b088cc7 0x2a2a617c0a5185b 0xf32618cb0911a6))) (q (q (w 0xf36208841307be 0x10421efc34d1555 0x21a43ee4c338712 0x30de15e8178986b) (w 0x30d261cc2811045 0x30d6405809d0156 0x2a2261dc5bf0389 0xd3c4154a8986da)) (q (w 0x30f60318c289057 0x170a037c07300dd 0x1172039c0ab0eca 0x61a22ec45b0902) (w 0x2f0c0fd8481841e 0x5145b84c3f8456 0x2ebc368871516e3 0xb7c45b8b36975f)))))))) (q (q (q (q (q (q (q (w 0x31065698714916f 0x1fd24fbc9f70f35 0x73427b4bd197a2 0x6cc4a481869887) (w 0x311e4758058988b 0x312621880a50821 0xe625a6cb4d0f21 0x2cda625c39b06da)) (q (w 0xa945f6cbed0a4e 0x168c2ed890b11e2 0x3136232888901e2 0x68437682d30395) (w 0xa4c13a821d15e6 0x28fc59980b304ee 0x1f3c3ca8231107e 0x1f343e087bd085e))) (q (q (w 0x20fe18089808397 0x87c4c0c8ab00b1 0x313e51f8195036e 0x3ec1dc8ab90f7d) (w 0x95c4a485cd01be 0x1bb451f8c4f0532 0x1b2c0ad828f043a 0x1f043de842f0396)) (q (w 0x72e3e687cf0f2a 0x72c11889f900b1 0x2428d89308397 0x68418d821f099e) (w 0x4ec1ec84168533 0x4c008821e8f7b 0x31460cd8058989f 0x314410f800917d5)))) (q (q (q (w 0x72c14c8b330932 0x311457988fe8397 0x6cc118894f03d6 0x9bc13a8a9d04a6) (w 0xabc52841b38462 0xa66217848a83d7 0x23fe07e805d1831 0x2cc0ca829504d5)) (q (w 0x30660308058953b 0x2d120f6c4ab03d9 0x3045b84b458772 0x65e10c819696e3) (w 0x29ba08bc2f3022d 0x4fc48f421982de 0x247e2508a1685e7 0x2caa1f0c2e907c1))) (q (q (w 0x12941f14a1782da 0x45e17b811687c7 0x2c9a17bc62301e5 0x2b454d4a6f80c2) (w 0x24ee07c893a964f 0x13a2595c8f700b1 0x25dc3834c45885e 0x314e458829892ef)) (q (w 0x3156385871505ba 0x13aa62bcb211051 0xf544ea44eb840a 0x316614284e893ab) (w 0x2e1a62dc0e70de5 0x2fbc3914b87961a 0x2ece5d9878297df 0x222a4b7c96f1725))))) (q (q (q (q (w 0x1d9a445c2c31686 0x1dda5a1c6cf0142 0x1ffc41386dd0bc2 0x1b14147878e98bb) (w 0x1efc078877c98bf 0x15fc2ef4c618e1e 0x28f60d88a3c8aff 0x1c821bcc3790f4d)) (q (w 0x30943ae4c6392ee 0x15461fe8550984b 0x1f3a632c2811515 0xb3c3c84c6788ca) (w 0x1efa634c91b0dce 0x84c2404c6798ce 0xce16180328903 0x13ea635c1e703c1))) (q (q (w 0xd520f6c4f503da 0x10bc3d34c6d8896 0xe6c180841118df 0x123431788e318da) (w 0x4ec02c806308ca 0x99a636c797013a 0x21fc23b8acf1756 0x2e43af8b2702d6)) (q (w 0x175c471840f0772 0x31bc247863b0c5e 0x2fa43cb8c6d0f32 0x2744b483b10752) (w 0x18c1ce879f120e 0x11de09d84e100b2 0x2b3e261819f1775 0x18c1cb8adf131d)))) (q (q (q (w 0x1e8c23b87a8931f 0x2eae4c784778f36 0x3f422a899f0985 0x2b7a5d5c0631756) (w 0x241c4548c0f08ee 0x3f40318ace88ef 0x21742464acf88ee 0x80c3cd82c9037e)) (q (w 0xe74009845f0f52 0x2b3c262896d10c6 0x1de406f80630276 0x11dc07c86e901fa) (w 0x444b684c290bb 0x21744b58acf801e 0x11de031847701fa 0x241c008896d1755))) (q (q (w 0x126a42ec47700c6 0x14644b484f507a6 0xc6c00982010986 0x11dc22a898f0736) (w 0x2174031879f01fa 0x4dc07e8ace88ef 0x11de0318477026a 0xe6442ec5211155)) (q (w 0x4dc0088063026e 0x11943d4498f80c6 0x2eae0098872959f 0xaac16182211049) (w 0xe345724be9854e 0x2b9657b8824871b 0x1c6e3b780ab0e35 0x1bcc3cd81510d59)))))) (q (q (q (q (q (w 0x184415415182a6 0x123c1d08b2c82a7 0x76410c4af78916 0x31b615282a3005a) (w 0x31be35f828f0e41 0x3ca0e9c1d310f5 0x109c2178c71890a 0x11d61b3847498e7)) (q (w 0x31d610a83e51771 0x31d663a821515cd 0x16263bc19f0405 0x95406a4c799886) (w 0x2c4c373425581b6 0x396586878101ca 0x49a586c8df1815 0x130c02c4905920a))) (q (q (w 0x1e9c58e86da9627 0x1d7c0a4869e963b 0x2d6e5ad87669817 0x214a63dc28f0dd1) (w 0x169446e84110702 0x1ae263ec5a10c5e 0x1af263fc7fd02ba 0x110420f4c7b98f6)) (q (w 0x2624539441f87a2 0x1b1a4c4c6db0f4e 0x1af635e86d102aa 0x29ce3b489fb0e29) (w 0x32061a7851709f1 0x80c641c01310b1 0x2d243bc4c8580c6 0x20dc1338b49808e)))) (q (q (q (w 0x321e2d585d7113e 0x18ec644cb930f51 0x21fc3d3843d190e 0x1b1c3af80a116e2) (w 0x2c2401380f4990f 0x175c44f81270102 0x156434085ab0b2e 0x1e4c3d48541140e)) (q (w 0x2845b8843d0e56 0x99c5848b488103 0x2842d585d7113e 0x3d431d808081eb) (w 0x21fc3af87a7190e 0xcac1f740818d8e 0x206040805881eb 0x162154c2a9054d))) (q (q (w 0x30643304b4980ae 0x321e1ea858696e3 0x2c0068a7d16e1 0x302e60587068017) (w 0x14b2645cad70f31 0x224402c452d8a82 0x11c3eb875e991b 0x18ec2d589d30c46)) (q (w 0x1f5e3d3842f091e 0x23ec280803b0b69 0x15ac2bc8573165a 0x23c024827b060a) (w 0x170c41489cd0fd6 0x1d7c19f80ab13ea 0x624009819b0736 0x1e743d080610402))))) (q (q (q (q (w 0x18d43d4872b0f26 0x238c31d85d70b56 0x1e9c217848f0c5e 0x13fc276403b8fae) (w 0xe6c248833f0bf2 0x15ac2b785730992 0x9ec14183010f2a 0x27344a6808f0092)) (q (w 0x2ac4fa85c31052 0x6240ce81bf0ebe 0x1e4c3ce820103fe 0x175c2d587a90e56) (w 0x18bc32788e30c76 0x23e257842f091e 0x170c3af800d1225 0x18ec2d5808f008e))) (q (q (w 0x23e1ce842f091e 0x1e8428680610f29 0x170c0cd875e84f7 0x10bc247863b0b56) (w 0x9ee13d82010f4e 0x1e544b483dd0075 0x1f5c047827b0096 0xe743cf870b082e)) (q (w 0x1e9c3cd851b0a42 0x262c100403b8d46 0x277419f899e811f 0x11dc3cc808f01be) (w 0x123c31788bb0f52 0x1e6c1ce87a7085e 0x198403185210402 0x56452686c6811f)))) (q (q (q (w 0x566351879b0276 0x564047805d158d 0x198201dc5210076 0xec4290808f87ca) (w 0xbec330403b8076 0x56601d87970a36 0x5643cf8be112d1 0x164290803b0f2e)) (q (w 0x1541d883988077 0x4c45f805882b3 0x1620acc05502b2 0xf645d7427b88ee) (w 0x299c43143058276 0xbd456b83d301fe 0x14065ec805887cb 0x3c438580b908fd))) (q (q (w 0x27743d4456f81be 0x22ec3178c888b6b 0x1b1c3cd84310b6a 0x241c09d810302be) (w 0x15bc19f80b907b2 0x16d63bc834f0f32 0x2a74135829316d5 0xaac363821b0166)) (q (w 0x1e7c2d58581145a 0x8b42404635837e 0xf043d2853d0faf 0x18d431484530772) (w 0x1e642b785b50e16 0x1e7c19f834f09e6 0x18410087790d46 0x16d6280819b1696))))))) (q (q (q (q (q (q (w 0x84c5b5829304e5 0x16a451686c70166 0x1e7c10d82ab0bbe 0x18410087790d46) (w 0x262e0cd8b4b037e 0x1ef456782990f4d 0x1a8c31a863b0f36 0x2d2c03082010ef2)) (q (w 0xec4cd46358336 0xec31a870a8077 0x9d201dc5b50f32 0x25b438580111316) (w 0x1840cd803b08ee 0x15bc645403b8a02 0x18401d879f01be 0xee02c85010ef2))) (q (q (w 0xec23bc87500b1 0x2eea2b7c79702b2 0xdf40e5849d0b9e 0x1e5c0ac803b0ade) (w 0x1b5c28486d48077 0x2ee42f285a106ba 0x37c07d811505c2 0x9dc5ed89490526)) (q (w 0x1fda08ac201040a 0xd7636a88190eb6 0x207c36b875b0ff1 0x2234382835d0a12) (w 0x9ac0598adf073a 0x18410082050456 0x72c43a849d0b9e 0x61a1aec19b06fa)))) (q (q (q (w 0x2d2c0e3835d0426 0x4540cd80610402 0x173c030819b11fe 0xdf40e58875093a) (w 0x200c2848806822b 0x72c43a849d0b9e 0x454079435d86fa 0x45601d805906ba)) (q (w 0xd763fc85090fed 0x16d640d82cf0df1 0x103208ac1590229 0x11dc1aa4635885e) (w 0x2b745198c4b0736 0x11946224355822a 0x204c4078aef02ba 0x11de35887e70fea))) (q (q (w 0x2f6c42c822b1481 0x164030819b10ea 0x9dc1be81cb08ee 0x45401d80f306aa) (w 0x206413887f6822b 0x2cf402c41cb8fb2 0x9d40dd8af486ab 0x1c820ddc4a904e6)) (q (w 0x22fa0a2c6db028a 0x45402a80590336 0x2a2c4178836822b 0x15b6004856c88ef) (w 0x26cc1d58a890729 0x2f4400d80550632 0x2cc494813b14aa 0x1ac61498b5c872b))))) (q (q (q (q (w 0x26c06a83fb00dd 0xfc0f780770756 0xc3c222406f953e 0x7400f80150136) (w 0x1ac40378187032a 0xe541ec862d17a2 0x4ec3de80550036 0x266402c401d8166)) (q (w 0x15605f89a6803f 0xfda00ec01d0609 0x144c088406f8462 0x54444186bc8223) (w 0x16c20a8c62d02b6 0x1b7a0cac8870e82 0x116c55642318c46 0xf5454c430588be))) (q (q (w 0x544379430f955a 0xeae5538058872b 0x3ca1fdc50b0dd9 0xee42138445944a) (w 0xdfc22646b18532 0x28944f283b90dda 0x123421380f3073a 0x22ec457848b0532)) (q (w 0x54416e85e50bda 0x1af637886ff0de6 0x1bfc47483951285 0x109c63847418e02) (w 0x17b4457848b0532 0x1bfc379815105ba 0x132a35ec7410d7a 0x26a410087418a3a)))) (q (q (q (w 0x1bc4da475b833e 0x24ac1208c4518d2 0x1ba40a887010de2 0x1bfc379842f080e) (w 0xc8450b8b2c80df 0xee410d840d112e 0x1bac37a8a99056a 0x1bfc379842f0e02)) (q (w 0x37c07e82308f7b 0x16ac2eb88e30f7a 0x1a0433b82bb0bde 0x31142ac88d110a2) (w 0x54459986e5136a 0x1bfc379842f0dd2 0x3144139406f80de 0x31ec4da82318166))) (q (q (w 0x1bc63488d104ee 0x1bcc21786e902a2 0x8c463d406f8dfe 0x2d02118c6ff04ee) (w 0x123c0168321010e 0xa8c206840f0532 0x176447188af054a 0x1ef621785e50bda)) (q (w 0x2a2c118c2311369 0x1bd43738c690f7a 0x54438086eb0dc2 0x86c37f86e90de6) (w 0x14fc29b83b90a72 0xc045a347bd80de 0x10345b181890972 0x2334471883d112e)))))) (q (q (q (q (q (w 0x10bc37485e50bd2 0x247a3ecc6ff0de6 0x10345b184b90646 0x175c471883d112e) (w 0x122c31d862f0c66 0xb7417082cd0abe 0x2ccc37289b50fb2 0x14dc10d83b90f7a)) (q (w 0x1bc29f85490a72 0x1c0437f86e1085e 0x1be37486f302a2 0x424043802f0ad5) (w 0xf54378892b13c2 0x2742b98899146e 0x1bd444b8265034a 0x54437f86eb0dc2))) (q (q (w 0xb2c03780f30de6 0x26d43728701059a 0x12e63748c691666 0x22bc33b8a470915) (w 0x1bfc25c85d5119a 0x26d437981510e02 0x12e63748c691666 0x14de376850d0df1)) (q (w 0x211405a89c10c9a 0x157e37b8427173a 0x2e4a1e1c3c31449 0x54438084b91072) (w 0xf5437883b90de6 0x26d403780f30786 0x12e63748c691666 0x42425c802f0119)))) (q (q (q (w 0x246c165855f13c2 0x1bcc0a885250dd6 0x1bc449583b90dd2 0x1bc07983c307aa) (w 0xcfc35e44b98e02 0xb742f288bb089a 0x54449584b90772 0x3cc1e183d50de2)) (q (w 0x8c437986e900de 0x1434376406f8dd2 0xb8462b85c28463 0xf0e2f785ab0bae) (w 0x66c37144b98d02 0x1b8c44e86ec8abf 0x68437d821f0a16 0x2cf235ec06f092e))) (q (q (w 0x143437686e30902 0x1be437b8275045a 0x1bb22afc55f0d7a 0x248c1cc88911722) (w 0x22fc10285210a3a 0x31ec36f86e31156 0x2405980110172 0x5442af809d001e)) (q (w 0x157e37486f30dfe 0x1bea1cac3950dd1 0x13cc0df84ed89da 0x193c22b82b3067e) (w 0x117c49585610576 0x156427488d10cee 0x1bcc03784910dfe 0x1ba42af89b50e02))))) (q (q (q (q (w 0x11122b0c53b0a7e 0x31a2222c427085e 0x14fc22288d10ac2 0x26d437986ff0a76) (w 0x1bb2222c6e90abe 0x123c18083810736 0x238c457840d00ba 0x17942f686ef00b2)) (q (w 0x2a2c63983d508aa 0x1bfc37380ff0206 0x157c4da87010de6 0x27d222ac3b90dd2) (w 0x278235ec3c30c3e 0x1bb637986f11256 0xf5436f86bd0ddd 0x26d437286ed01fa))) (q (q (w 0xee406f86e90abe 0x1be418c82308d7b 0x3cc118c64d0846 0x1af4376c427085e) (w 0x1bcc37f844508aa 0x1bb437f4455872a 0x13cc27646ed8de6 0x122c2ae8305067e)) (q (w 0x17942f6864f115e 0x6fc15d82dd11a2 0x124437f82b9056a 0x26d438086f300de) (w 0xc22182c6e90abe 0x18042068381096a 0x11c418785b30dde 0x156c247848b0652)))) (q (q (q (w 0x151c471883d115e 0x23442f285e90bda 0xc143738c691516 0x1bac37a83b90dda) (w 0x26d438086f30dfe 0x11541ca86e90abe 0x1b8a182c395088a 0xf0c36f813900ba)) (q (w 0x1b9454c848b0c76 0xe54374855f136a 0x1bc1828535176a 0x2cea187c6ff0de6) (w 0xb340d58573096e 0xb7417088970ab6 0x15242f785d7107a 0x122c274863b0c66))) (q (q (w 0x31a44a58a8a8787 0xf0c49580fd0dce 0xc3c06f89fb0dbe 0x1b9438086e10dea) (w 0xe54374855f136a 0xc1429a8bb50436 0xc3e37f86f300de 0x10944d3831d0a6d)) (q (w 0xc1429a830f01e6 0x29e41e1406f80de 0x86c1328151119a 0x1bcc37f86e10dea) (w 0x157c4da86e50e02 0x546037809d0dd2 0x187c47185ef1491 0xad435e8560860b))))))))) (q (q (q (q (q (q (q (q (w 0x54437482bb18d2 0xf5420786ee861f 0x274380892b060a 0x14fc29d83b900de) (w 0x26d437f830f11a2 0x122c0a886e90abe 0xc3c16e85ed115e 0x1ba42af89b50de6)) (q (w 0x2ac405a80f282a3 0x1bc1ca8151085e 0x8c2037c6ff0de6 0x10bc55880f3016a) (w 0x256a0a8c4270dfe 0x30c42f28409126e 0x5460a886f28463 0x1740cd89cb0271))) (q (q (w 0x1b8c1e1c0b9061f 0x102405c8ab68813 0x2f72204c6e300de 0x3f449b84590436) (w 0x19dc22f892b1392 0x156427482bb18d2 0xe5438088e90a1e 0x1bfc03786fd0de6)) (q (w 0x1ba420489b502a2 0x12743ad8b96872b 0x31a434085ef180e 0x1c04474850f0ab2) (w 0x54437f806f0dfa 0x2cc55b406f8dd2 0x31ec43c89b482a3 0x1ba437f806f04ee)))) (q (q (q (w 0x1be1ca862d0dc6 0x28621cac8b11515 0x147c430440981be 0x111618b8aa512a2) (w 0x2a1222ac00f1381 0x13b62688011061e 0x9d451e824b16d5 0x25ba0f9c1f3137a)) (q (w 0x23dc30d44f3887a 0xb7c46982688abb 0x241c0c4813b013a 0x157e30d82031152) (w 0x20622b0c0630c35 0x157c2848775122a 0x1c84102881f0ac2 0x6fc39087a70aba))) (q (q (w 0xa7c15080df0eb2 0x5cc093429f8f1e 0x15762178a068543 0x2b022afca65091d) (w 0x1d5a2b0c75700ba 0x22fc0b546019652 0x1af616f87a48c9f 0x20742b6851f0999)) (q (w 0x3c008849d12ce 0x21ca266c7571156 0x1334004c00f0012 0xa1413344cd8eae) (w 0x1b8628687ca8dbf 0x1b8e3ab840b102d 0x1b963718c0f0dc1 0x1b82376cc390ee5))))) (q (q (q (q (w 0x1b941e782ff02a6 0x1b8c54887571016 0x4ac38f41538fba 0x86c475809d0172) (w 0x17942d085d90546 0x9dc02381bf05ba 0x6744db820103f6 0x2aba370c7570936)) (q (w 0x199a371cba11182 0x170432b46678762 0x139c2e0c1c50a06 0x15a40ee80250072) (w 0x11cc3fd4657821e 0x1af2372c6fd104a 0xe430346bd840a 0xa9c22881dd004a))) (q (q (w 0x166c2ed890b021e 0xe621e8822804b 0x300c0e280891445 0x1a12087c2a7054a) (w 0x1f2c1a787ed15ca 0x13f440b88250a1a 0x126c561833f1886 0x44c15d80df0eae)) (q (w 0x67c58081668c0f 0x44e30387570226 0x80c0cf849b0e5d 0x1d5c0e681130262) (w 0x18c094871e8227 0x1bb2098c757008e 0x205c16e8277136e 0xa9c2ec850d0bca)))) (q (q (q (w 0x1d5c06582c3040a 0x49a303c7cb0f4a 0x1bb2342c131186a 0x1bb63ab881d033a) (w 0x1bb6376801312d9 0xd6c0f184e503c1 0x119404a848d0ad2 0x25616e81a913ba)) (q (w 0x80404a86ed0fd9 0x1794343813105ba 0x17642d48627115e 0xb0c10282a70bbe) (w 0x1fec30387a50196 0x25641287570e72 0x6f2303c0a50fb9 0x9342d841bd852a))) (q (q (w 0x2352376c78d110e 0x2ac36c8773037a 0x1bbe3ab809d0146 0x208a37ac0950f19) (w 0x92c47546fb885e 0x1d6616188248e5f 0x1d5c6038a8b0f19 0x8443b947bd813e)) (q (w 0x1e943de82770502 0xa043de42118eae 0x204e10888228fb3 0x1d5c13e88770ee5) (w 0x80241cc4cd04ee 0x2b9c3ab486195f6 0x1d5c0238c3c90eb 0x223659f875690f3)))))) (q (q (q (q (q (w 0xdf43ab821516f1 0xc64030839a9123 0x26fc27d4899869e 0x247416f489d935a) (w 0x22b431485ef0f4a 0x227419f834f0fda 0x27c3ab80630406 0x22b6083829b040a)) (q (w 0x1e9446284731049 0x81445687cb1122 0x1bec3728a62915b 0x11143d287dd123a) (w 0x22b424e8967103a 0x1b9614d8205020e 0x11143d286070e95 0x80c48a81890ee6))) (q (q (w 0x12744b3881d00c6 0x1116102809f0eae 0x2094546862113b9 0xd3c3f687a5013e) (w 0x18c101889d067e 0x1b6422282050eae 0x6fc37286fd0c02 0x123a222c09f012a)) (q (w 0x2a342f688af0072 0x22443d28607904a 0x180436c84450f96 0x2540df86e50dfa) (w 0x16c2222c205013e 0x2b32300c2d101ee 0x5ac4368873084e 0x1584127882500ba)))) (q (q (q (w 0x2a3c3d284cd0566 0x1d5c30086fd039a 0x6540898a4482d7 0x854515860102d6) (w 0x8143ab8213041e 0xc6c42c4113899a 0x2074031890701fa 0x1d5c266811312ce)) (q (w 0x27c30386d88227 0x5ae3d28891040a 0x1e3422280df164d 0x1f720cac7570226) (w 0x2b7c55a839d0abe 0x9fc17085ed115e 0x1f2c05c87730f4a 0x4e40ca86d902d6))) (q (q (w 0x1e3422280df00ba 0x27c3ab82050226 0x5ae3ab88ab0227 0x6fc04f80df0129) (w 0x1d5c47b81cd0f1a 0x6540b58906832b 0x20720b5c1130eae 0x1d5c0b58195967e)) (q (w 0x22ac54d416b8226 0x2942222c1130eae 0x111406f8095037e 0x1116089809f0eae) (w 0x259c2228ae70f19 0x44e089875702d6 0x27320b5c2810439 0x6544b344458df6))))) (q (q (q (q (w 0xe0c22241958eae 0x1fb456b87cb0712 0x11c4ba878d01e2 0x202c05586231852) (w 0x44c38f809f0eae 0x1bd2222c773032a 0x13360ff8975037e 0x11143ee8bad0ead)) (q (w 0x158643a81948abf 0x3c437e83df0fd9 0x110c2b0878d01c6 0x4a444f86d91092) (w 0x44c38f809f1016 0x11143ee8773032a 0x17bc10843df8abe 0xe0c247863b104a))) (q (q (w 0x4843424211813e 0x48604f880b15ae 0x4843e582111045 0xf7c02389750f1a) (w 0x1c7c3ab855f084e 0x4863b981950226 0x654108c8131049 0x48609085a10bca)) (q (w 0x8462d085e50421 0x16840a986ef0255 0xb0c3f685e50dc2 0x25441280f10f7a) (w 0x1e94089871f013e 0x80402389b704ee 0x7343c681c9037e 0x654090819d03f6)))) (q (q (q (w 0x26643e541218eae 0x1d5c09088170a1a 0x1fb443c81528393 0xa042f289830b42) (w 0x44c38f809f0fb2 0x11c3c68773104a 0x3c404a41539046 0x7fc56b81bf0fda)) (q (w 0x1c7c04f87571016 0x14343e581950226 0x1e920ffc121102e 0x126c3c681ff02a6) (w 0x48440b850d0f96 0x8d2090c1c9032a 0x1d5c0e48121039a 0x8440984121832a))) (q (q (w 0x1f2c09080df013e 0x4c640e88170a1a 0x54e04f84cd0ead 0x48406f881d0262) (w 0xe044704131911a 0x11c1088128832b 0x37c098896702a6 0x44c38f809f0242)) (q (w 0x79419781ac8243 0x1ac24683e706d2 0x169c2c489d300d2 0x4c609485a10c5e) (w 0x85c0a9c8390f19 0x1edc39c8825151a 0x8143d282e11012 0x1adc1d3809f0d7a))))))) (q (q (q (q (q (q (w 0x6b60908757042a 0xb840e4c28d1045 0x484102809f0f4a 0x91c2a9856283cb) (w 0x31ac41288090f6e 0xe940d6848b03ca 0x1af41708131074e 0x168447885e50c5e)) (q (w 0x1edc39c81290b46 0x44c38f809f1012 0x1adc3d284e1040a 0x84c5158239042a) (w 0x4c60908757041e 0x126c27b8013050d 0x182c0e68873095e 0x209454684f10f1a))) (q (q (w 0x27c40487390d7a 0x1d5c3d284e1040a 0x21ca0d6c7cb0242 0x1e340f2c099159a) (w 0x1d5c16782c30dfa 0x7fe36c809d04ee 0x11cc086809301ad 0x44c04f86fd02ce)) (q (w 0x24e0908757042a 0x152a086c1e50ead 0x98404483e70aa6 0x43c15285690aca) (w 0x7fc049810d0f1a 0x1e9427087b70e72 0x12410782131456 0x166c2ec8277084e)))) (q (q (q (w 0x1b6404e85e711e2 0x17942d08127018e 0x85435b804b035a 0x4c402381210eae) (w 0x2094089871f013e 0xa92063c7a50392 0x16f42b880890eb2 0x1edc39c8095038a)) (q (w 0x27c2d081270bb2 0x2af2087c1130e3e 0x4340b380d706ca 0x44c3ab81cd10e6) (w 0x24c04c80d881af 0xafc1018825000a 0x1e3404a810f037e 0x84c51584e101ae))) (q (q (w 0x4c40248047041e 0x166c21382150d6e 0x1684093809d0bce 0x1e9406382e10bca) (w 0x27c09082050eae 0x1b62049c1130e3e 0x1232049c0930072 0x10dc60f8579165a)) (q (w 0x208c36680a70876 0xe436c81bd0ee6 0x22bc0938093104a 0xb842f285ed0b42) (w 0x20243db8739018e 0x83c3d28205013e 0x85435b81310092 0x44c38f81210eae))))) (q (q (q (q (w 0xe7426287ec8073 0x24e04f848f1726 0xb840d68a8d02a5 0x27c049863b0bde) (w 0x1f2c09087a5040a 0x11c0258039104a 0x1d5c10a86b70262 0xe609081130e3e)) (q (w 0x3c43f6834f0fa9 0x1d5c0f785b10f1a 0x37c09081130e3e 0x7d464040938072) (w 0x202c07887ed15ae 0xe4089871f01be 0x28ac37681210eae 0x37c09087570426))) (q (q (w 0x2d7a049c0930072 0x1ac247848d065e 0x17ac2f68589115e 0x1edc39c8825151a) (w 0xe4102809f1012 0x1adc02587a51122 0x1c7c0908757042a 0x1bb404987cb0226)) (q (w 0x37c109820f1456 0xe609087570072 0x207424e875b0ead 0x106c24740398072) (w 0x168446e862f0822 0xe43fd40938b4a 0x6e40d884ce8073 0xc41af85c0812b)))) (q (q (q (w 0x22ec019845103be 0x29aa04fca8d0bca 0x198c107826d151e 0x6740fd879f187e) (w 0x50c09540c7839a 0x104410a83890d46 0x1a0433b85ab11c6 0x1e543d384350ab6)) (q (w 0x1b1c3cb856f09a6 0x2cc4fc84cf0e16 0x9dc45580110172 0x674475826d013a) (w 0x22ac00889ae81af 0x1d0c063819d046e 0x29ac0f88908818f 0x8b456481b916d6))) (q (q (w 0x6743cf8a87092e 0x31e3a180c701ae 0x130c063849d1351 0x35e3a180c7033a) (w 0x2bd40dd8b8b1155 0x6743cf80d7038e 0x1d0c063849d0c56 0x35c00888ea81af)) (q (w 0x1d0c063849d09a2 0x31c24e8c2281af 0x1d0a06bc74301ae 0x31c2be40d980c2) (w 0x1f5c4db40d981b2 0xee44f7410d84da 0x27e42e6870b0f2e 0x1e9c36384c30172)))))) (q (q (q (q (q (w 0x8b412b829311d6 0x7a4086821314d6 0x1e7c06c89150402 0x35c0638743033a) (w 0x12c3ca40d98d46 0x2e4385803b021f 0x31c02384c3043e 0x67406c86a301ae)) (q (w 0xc5c087403b8e86 0x6e405e89130e16 0x6740238201147a 0x29ac11689f8821f) (w 0x8040f4803b021e 0x1a8c06c8047122a 0xee06b8743033a 0x36601d82150e85))) (q (q (w 0x364100805b0af9 0x1d0c0ce80c70076 0x31e07386e88077 0x14fc06cc3d511c9) (w 0x36606c8038821f 0x162087c10f0071 0x2a4426040098012 0x2c441514113892e)) (q (w 0x175c2c0812192c2 0x85445541318442 0x15e3608057026e 0x2c920a1ca7d0071) (w 0x118c47d415388ca 0x15c5b941ad88c2 0x15e09d81570da2 0x1b520d8c4c10909)))) (q (q (q (w 0x137c01c41b99782 0x1a7c0258762837b 0x1ae402587cc838b 0x79625682508393) (w 0x2f520f4c53d0071 0x2d2a0f8c819039a 0x18440781f108aa 0x25b4453810483e3)) (q (w 0x7fe18c8061101e 0x7fc108cbd51031 0x28743fe41f183e2 0xcfc485845103ff) (w 0x4c311839b0b46 0x4540308b4b0eea 0x25b43f780df080e 0x20640f887df17aa))) (q (q (w 0x304c5a5801300c2 0x91e030897a83e3 0xadc570806112f1 0x7c2128c247048a) (w 0x7bc57082d1184e 0x1e9a0f7ca51048e 0x3c00280d3028a 0x92c12781f10276)) (q (w 0x2d2c091824715c2 0x51612881ef0566 0x1e9c35c814903e1 0x9445288145041a) (w 0x119c45e848c828b 0xcfc1ce813b0ffa 0xe6c1cc87ef12d6 0x80c00780130dfe))))) (q (q (q (q (w 0x1c8403080f701fa 0x51612880df028a 0x170a0f7cbb50915 0x18bc2d588e31866) (w 0x305a0f8c0ab0c76 0x1b1a123c90b11e2 0x78c0f0425180ae 0x3c416182a484af)) (q (w 0xade1688af284c3 0xb3e51c854f02e1 0x2b0c4f980fb06a1 0x1204117849b0b6a) (w 0xaec57382b30b62 0x2052197c1cd1006 0x164285850d15ce 0xb7c0a486b286a3))) (q (q (w 0xcbc1a88205042a 0x143440a837d00b2 0x2e3a197c5ed0a16 0x8543598149151a) (w 0x2efc2868059040a 0xb0c5c7435186fa 0x88413c8c6c86cb 0xe0c4e643df8352)) (q (w 0x10c463e812b0712 0x83c57543898146 0x8ac2f783508837 0xa4c0e5826b0c76) (w 0x84c3598b190746 0x2054059841b042a 0xe2436a80590a16 0x14341be8925171a)))) (q (q (q (w 0x18ec2f7893e8457 0xe8c2f181cb02e6 0x14c5df86b306ca 0x8ac0fd8201039a) (w 0x1ecc39a8819085e 0x2e3402c89251002 0x142c286881506fa 0x22d44a6422b98a2)) (q (w 0x242401c43518746 0xe26506872086cb 0xe21eac3d50071 0x8bc01c422d845a) (w 0x10d629c8038845f 0xe2222c53b0071 0x149424e4455892e 0x125e29a803888cf))) (q (q (w 0xe224ec5310071 0xf4c01c43d187a2 0x13364c8803887a7 0xe224dc5250935) (w 0x28e401c421f843e 0x13c6421803889bf 0xe2298c8e50071 0x184c01c45359542)) (q (w 0x14ee46380388a73 0x8da29ec8b90071 0x130401c42378a4a 0x152e53880388983) (w 0xe22a7caed0071 0x121401c455f9402 0x158657e8038890b 0x2bc22b7ca3f0071)))))))) (q (q (q (q (q (q (q (w 0x27c401c45718a4a 0x169e43d80388b37 0xe22d8c5cd0071 0x286c01c45b5909e) (w 0x17064d880388b7b 0xe219bc3370071 0xfdc01c45cd8e4a 0x6660cc803887ef)) (q (w 0xf6a0b8c1710071 0xc01c43db8a4a 0x180643380388007 0x11f20b4c1690071) (w 0x14945c4447d8a4a 0x182e4a780388c0f 0xe217cc52505f1 0x2a1c01c4613921e))) (q (q (w 0x6ce0d980388c43 0x8ea11ac5250469 0x240401c423b8a4a 0x1a1662780388cc7) (w 0x2fa20e9c1d30071 0x31cc01c46b78a4a 0x1b0644580388d7b 0xe236cc9d50071)) (q (w 0x149455b400b8016 0x13b629284ec8dc3 0xe20a8c52502a1 0xf9401c441f883e) (w 0x1b96643803887cb 0xe206bc52501ad 0x44c01c410d821a 0x6c60d880388227)))) (q (q (q (w 0x21a201cc2cf0071 0x229c5c642cf80c6 0x2ec18745258fea 0x17bc1408c06861f) (w 0x18ec3cc87ef1732 0x37c292848b13c2 0x67c18780170276 0x17405d8137084e)) (q (w 0x2ad407e89970772 0x11244958013092a 0x21f2187cab501fa 0x147417d44498632) (w 0x80443984491746 0x17455a80fd061e 0x11261ea8940861f 0x1e545b2847d0aad))) (q (q (w 0xb2426382a6892b 0x82164c0e708da 0xcec04a80d100e2 0x4dc1008015099e) (w 0x1740cf831d14ee 0x2ec52240158176 0x269431d40218276 0x1c6481848b040a)) (q (w 0x2562f288cd1611 0x2c32068c15b00ad 0x159219dc9bb0782 0x11d62a0844708ea) (w 0xfd2263c14709dd 0xa5a1fac75f1106 0x5c605429784a6 0x131c3b443f587ea))))) (q (q (q (q (w 0x21821fac3f50d86 0x3112263c05b0762 0x13be3c78783184a 0x186a292cc7f0f4d) (w 0x1e62361c6810ab6 0x316c3f140c7818e 0x39e07387ee8ddb 0x1e541fcc3f90aad)) (q (w 0xfe2377cc090f9a 0x39c37f43f98502 0x98e0c6826281cf 0x1bd63b885090edd) (w 0x4a237dc0190909 0x183c026808b11be 0x17f447d806d0af2 0x11bc3bb46fd8152))) (q (q (w 0x281424783610dfa 0x1d84393876b0532 0x1bec079844b07ea 0x1554269855e8dfb) (w 0x10341dc81710a7e 0x18bc31988e3107a 0x3cc3ba88ed0dfa 0x1da43ae868b0df6)) (q (w 0xbfc1e985b48dfb 0x11542788a9109b6 0x1bf418083070ede 0xc1e37d80f30eda) (w 0x2cc457c864b14d1 0x13c63ba87610ed6 0x9a413382211849 0x486110812084d3)))) (q (q (q (w 0x29d237ec1cd08cd 0x119a38fc187033e 0x10bc30d472590e6 0x17463b4739908e) (w 0x1d5e1e089e88e87 0x2c2a3acc1cd0e85 0xb721bac21306ea 0x1bf44d147738502)) (q (w 0x2bcc56246fd9826 0x11b41fd478d830e 0x15f21fdc4011042 0xabc3a1446d8eb2) (w 0xfec17c86948f2f 0xb7c2f388f1088e 0x11b4443861b0802 0xb441268ac7040a))) (q (q (w 0x1e5c09a813b0576 0x444369424d8dfa 0x29ac2b88ae1030e 0x64c1ba820085f3) (w 0xb540af82f90be6 0x1e5c09a813b049a 0x132a126c6fd0576 0x17cc0c981b508ce)) (q (w 0x272434a41b58f1a 0x14ac294821b0782 0x1564196891e85f3 0x17bc33b82db092a) (w 0x138c17c866f126e 0x10042a0857d09fe 0x142c604872d0c36 0xfee39c855886eb)))))) (q (q (q (q (q (w 0x11b62b2868d107a 0x15042858c0906ea 0x186a1bac61b0802 0xfea236c40108da) (w 0x140a1fdc61b0a82 0xbe40f1849306de 0x19dc2f7893705b6 0x15041b383fb0d02)) (q (w 0x10cc48f42f98c36 0xb6c2ac855703c6 0x1a4434685ef107a 0x256423682f9088e) (w 0x15041ba87710e6e 0x12bc30d84010afa 0x3cc37e81b50472 0x155a0dac24d0eb2))) (q (q (w 0x238c41e8413130a 0x93617085e50bd2 0x1a52056c0ad10fd 0x9341dc83c11282) (w 0x4be233813b025e 0x936490850b1411 0x4d4056809d025d 0x150412680f70272)) (q (w 0x81430d84010afa 0x1d64079819f0402 0x2b602e86fd036a 0x2b40ce872509d9) (w 0x123a056c05900ba 0x26543d4412f8746 0x31e4403413998d2 0x9366298772836b)))) (q (q (q (w 0x12ac25385090369 0xbe64668960836b 0x6d418084c91005 0x129c2ea861d081a) (w 0x24ec369436f8952 0x20d404e80a50e32 0x87437b836f04ca 0x1fd45358339174a)) (q (w 0x249c1dc86630436 0x6140c1856111f2 0x12b42cd876d02fe 0x12e42ac436f894e) (w 0x200c37e87c486eb 0x310c40381b50a16 0xdbc1fdc4ab094e 0x60c0bf818511fa))) (q (q (w 0xfec02c436f80b2 0x1f140da896487f7 0x16462188070a16 0x129c1b783fb0a6a) (w 0x6d625582fd095a 0x1b4c38c815f1151 0xd406f80f10dee 0x1f9c23281530d6a)) (q (w 0x7b40df833f069e 0x143440387c509ee 0x1fd425584a70a12 0x6140bf8a6b0586) (w 0x23f40da87870306 0x203c0c2818302fe 0x8cc331415380b2 0x21c415141ed830a))))) (q (q (q (q (w 0x17441c785db100e 0x7b42b8822112c2 0x164315876d0672 0x54c40184cb0312) (w 0xb0c25584a9094e 0x23f453581b50f0e 0x54e0c2818302fe 0xf6a0bfc0bf0dc1)) (q (w 0x1f844134183817e 0x4e46348778830b 0x16442e856c8273 0x206040870a836b) (w 0x54c20c844110d5 0x156c2a0818483db 0x54c17f42fd8aae 0xce60a9884885ff))) (q (q (w 0x137a1b7c15313b1 0x54c0c343db82a6 0xfee0a98a66830f 0x229a209c1531381) (w 0x54c434441982a6 0x12560a9874e88db 0x19c2199c1530665 0x54c26044a782a6)) (q (w 0x10560a984148953 0x2bd2255c15312d1 0x54c19a44ad82a6 0x12e60a98b02866b) (w 0x2aaa260c1530b99 0x54c5e444c982a6 0x138e0a989b889bf 0x2d4a0b4c15302d1)))) (q (q (q (w 0x54c28a44ed82a6 0xece0a983b28a07 0x2daa28ac15315fd 0x54c61f452982a6) (w 0x12060a984808a6b 0x7ca2b0c15315ad 0x54c1f241f382a6 0x6c60a981b087cb)) (q (w 0x43201cc1530071 0x54c089410d82a6 0xb3e0a982ce8227 0x152a0a9c1530e3d) (w 0x29436f45718496 0x308441789d68b37 0x33a09fc13f0156 0x3d61b080cd01ea))) (q (q (w 0xa4617482eb0521 0x1eaa2e6c1b51709 0x148449846638a16 0x19c602c8061167e) (w 0xb0437546638cc6 0x4dc06f815f12fa 0x1c343648063120e 0x166404e80ab014a)) (q (w 0x19bc33685810c3a 0xba417582210a5e 0x1b4e14e88348d6b 0x534311829d05b9) (w 0xa763c988350f62 0x175c14e82810f71 0x166430f85ef0b56 0xfac0f2429d8156))))))) (q (q (q (q (q (w 0x11540b886131596 0x2a2c3bd417187aa 0x2ce43d741e5980e 0x22ec49b829102e2) (w 0x1eec14081e50bca 0xba417387930f72 0x5c63d886630f6a 0x1ee21f5c14d0f25)) (q (w 0x1dec3dd879318ca 0x17bc352821512ea 0x1cc30f80470096 0x5c43d680ab0b32) (w 0xba417287b107d6 0x1eb2039c6630f6a 0x5c63c985cd053a 0xa7622a85f70951))) (q (q (w 0xd3c1f5c69309bd 0x76c3d687af062e 0x5c414e82210d6a 0x198c3da82e905d6) (w 0x1ce3c980730f56 0x1ed40398ae70ef5 0x24e40f241718cc6 0x1eec1b282810522)) (q (w 0x1ed40e685170f72 0x85435281490cc6 0x1dea0a4c1710f26 0x6c2039c14900e6) (w 0xfaa0a4c4551522 0x5c61a785cd062e 0x10d2039c0730e89 0x134c29f8621182a)))) (q (q (q (w 0x175c33b8b630ab2 0x10bc206861f11c6 0x1e4c3dc87b10502 0x1ed422a82e905ca) (w 0x1d120d8c7ad0cc6 0x1cc38681b1061e 0x319420482a683b7 0x2c42f78581037e)) (q (w 0x13f4364862906ca 0x11942c18035089a 0x1ee43d887bb0586 0x1c3417482e70f26) (w 0x115429d87af00e6 0x1dec12f86630f6a 0x7920d8c1b103b6 0x10bc3d687450042))) (q (q (w 0x24dc2f786770ab2 0xa0414885410cde 0x1e4c3dc87b10f76 0x1ed4039870d0362) (w 0x46437540218cc6 0x5340aa877b0e1a 0x1b240f287ad12c2 0x1ed43a2842f096e)) (q (w 0x14242ac85570bc2 0x24dc2f785d70cee 0xa0414885410cde 0x1d1420c87aa80e7) (w 0xb9c59c41198a1a 0x12143d741b185d2 0x7942f288bb0362 0x1eec3d887930e8a))))) (q (q (q (w 0x109c08c870d029a 0xfea08cc7b10f26 0xf541a78863133a 0x1c344f686a483b7) (w 0x4240a6815d01a2 0x1eac0ed87af08ca 0x874375850d0e8a 0x1e4c17482e70232)) (q (w 0x1ed2068c7bb0f62 0x1ecc06881098a12 0x27409d8b1a8233 0x20a413381e50e1a) (w 0x143425b87450f56 0x19dc5b185090f6a 0x187c47185ef0bae 0x4643d6842f081a))) (w 0x1ec43dd828100e6 0xba417287930f72 0x10c0210f66 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(1,995415378846400626),(4,15772115095),(5,129202213765184),(10,127008022847647),(11,12215115830),(12,14564114486),(14,13893034017),(15,13893034160),(16,548919),(17,2535548817783202240660741470543901),(18,567608602161276519391595796357003050434577),(25,37782916774043986778521632),(26,4464548965583463874585),(27,63475320946320323218677814),(28,1058472920119418994),(29,15503646784),(34,544755279439118144216222564496),(39,23576488605835282576695306),(40,114363102445727),(42,118211594543287),(43,83567246057496),(44,174),(47,240188176272918688670088126495),(54,15089733922307694649371),(55,1277980),(56,29079742750146929419105613692732178458),(61,7674624745370176069774),(63,309514329630138465305336471574),(64,71031107228854606017339456),(66,11806479223652350337056),(69,846853145309220565352855535686),(70,34456821090472030252523530),(71,927838292006805568),(73,710640149700285549333606301718),(74,11843327641718031310870),(79,20771337597365770280435595472101703706),(86,8523359635189951357043),(97,1282437145588709876344517400990511179273355296),(99,981870484969185307),(100,58654213782778251633642296189116481565),(101,37781330205425513064038426),(104,8670938051242449461304),(107,127005874872384),(108,777500097263769103972054827067),(114,8043618172539943247899),(115,981870488727281691),(121,1753174),(122,25577393817150391245302906748612852972202871668746),(132,15704318019),(134,1040432681274695794),(135,777492843671939859775008243771),(136,529884280459922632698105167897),(137,1058472920723693682),(138,117661637238967),(139,14430052505),(141,66196547657538609962229900),(142,66497856869815823421882521),(143,11806704430571753766944),(144,6369444191570174390306302847287351),(150,26297162157915291007500302),(151,12986944725439192760337),(152,1072109273214080734491128037431),(156,12483526717),(158,10551785325185745502233),(159,26296534919090934823247901),(160,247607957310063223078939590666),(161,1058472919313989746),(162,932347938948333688),(164,1058472920723677298),(167,702645114417979425),(168,837770147750158451),(169,1040430481714512031),(171,83572547919905),(172,1695889),(180,6936818041063652671602),(181,37783396411920546150146077),(184,1058472920723677391),(185,14351864159359312584731),(188,14905419600110310195234),(191,968376186748395635),(193,981902930159788147),(194,14362312793),(195,12081004712),(198,161635054714919),(202,217903744039531901117022855194),(203,1040432130579177617),(204,113260301795358),(214,117269494288334069109948482),(215,284753715345052498618726211606),(216,1558314197057232963),(217,842273745968218226),(218,1695895),(220,126457662865432),(221,8597025012095827361942),(222,1032479775902164654429017956383),(226,7600878292668978028559),(228,927820696128839695),(229,12987543773460409483296),(231,128653061865505),(233,70729097265501268822294642),(237,8670956121173276205170),(240,32947139636544433371283490),(242,792352655991469147989219934240),(244,124258908258418),(245,851283145722814619),(246,8006855315719552426126),(247,106393220434204796455190560),(248,106690950599804599530684447),(249,6752305564330484818070),(252,792729752825061391),(255,14630715485),(261,30225064172449968842620944),(264,15705358456),(267,20771215915288153484462613428554760226),(268,32040223802813787805122570),(270,4612122915974116999197),(271,842273746773524594),(274,1666430276136091730),(275,11289920813158069854226),(276,11289920815357093109778),(277,69521130658506892114133023),(278,100617462112370),(279,102816485367922),(280,3579439765654531617179110517549393493321203744),(282,842273197286178931),(283,837770147146154099),(285,119861331779699),(286,2312442301262406305528384630046738),(288,37783211944481459865616416),(289,29319808829428677921341469),(290,102816485294234),(291,126035128862779262621941786),(294,299610809352780439751368302624),(296,10200817688),(298,7969808679346279465096),(299,32947139636544433706827810),(304,94905288935630121780789279),(305,93702598165047054264844328),(308,93698614028647538784256022),(310,1040432681274720431),(312,12987052816778589241376),(317,120410416078912),(323,1067466924429287566),(325,4219253764885110406635521900691482),(328,1666400589724934211),(331,103916265455784),(332,12987052816778924843040),(334,1058472920589394034),(335,8633913962000344662043),(336,963203791195364248659031220246),(340,37783211921946417352228890),(347,8375673092609590755485),(356,940939013525403961419945697309),(359,8523364149784896331926),(364,93696068076206599713513494),(374,36574286156395326617550880),(375,309521584070576447957808676896),(376,14794739153262386675778),(377,19647221500728248306376718),(379,10552501410720838311962),(380,15237528551280588808230),(381,127558852731055),(382,13872915380278011953208),(383,14228750536),(385,3579060206902842753046),(386,849264650346164774728439889952),(387,4766908530817115286564888622915607),(388,1468229558850879559),(391,118210050777247),(399,8670987648019868377263),(402,119861331779735),(407,15791448857819310727199),(409,986402131404865678),(410,995413729243398294),(411,1049459124130234482),(412,119311441690777),(413,299616249482075199291347124249),(414,65289669010057027776749704),(416,1292566082363932698),(417,109413152407694),(418,29319808829436374502596625),(419,12175328513094859710474),(424,29319845682366284872990737),(426,13892976806),(430,15705358432),(437,114363102445743),(439,7933050324479871901896),(442,2454458790730544387276827103854623),(444,10604183585),(452,711652310518538270),(454,8670987643072133259441),(455,126035128903319903525101618),(458,13023964301730452537376),(469,102815948292238),(471,109412145684622),(473,14228791441),(474,52174511276858908223245567086349860904),(475,113260301500449),(477,1414215499172503594),(478,129206509478058),(481,102816619552927),(482,12618090910408166268998),(484,7505328435577908255056601729613842),(485,129207314784426),(486,846853145309220564801958363154),(488,118211795902578),(489,120410819158130),(490,120410953375858),(492,113811735707807),(493,1058472920253874290),(495,52174531574135881825911143057186021425),(496,247616118444883924500303011850),(497,57491484122092335728539755907505143818),(498,581898015011997952938223976562),(503,2028471240184721324206693776793610),(505,119311374639304),(506,12214255649),(507,1017933376915914866),(508,36574286156377732552253472),(509,121510733349021),(511,977391082450165909),(512,15705161852),(513,15503581329),(517,127008761372847),(521,118211392749710),(522,977399330801049742),(523,10604380193),(524,118211392954527),(525,129204361732262),(527,968391028141899890),(533,122408203798455938494070850),(534,123314123386405015691821122),(538,134155586650226),(546,134154512908402),(547,14020088512500852293692),(548,8634062633025789968498),(554,129208120270962),(558,986400482137440410),(563,15705333875),(566,1040449725315334286),(570,4237311749011185027091816076414821594164592668),(571,309512515282083774287235506198),(573,53497365842395795596451862),(574,113257550340174),(575,113810125045910),(576,12081045679),(578,120411020517490),(579,542278793642921171429886263318),(580,963220717485135060304172531784),(585,194620672491619),(586,986403230916870298),(587,124808731189362),(588,15705358563),(589,15436898419),(590,134705409843314),(595,8523382168583801094294),(597,14228791503),(598,842273747646120104),(604,8523238036351483216022),(605,13651113095330674655303),(608,986406526230118514),(609,1053944579131490446),(610,1058466322915647630),(611,113811266068625),(612,986399382491603098),(614,986406529451376754),(616,1040455772025577647),(620,1621353597059530792),(623,116562125734086),(625,8670956116774760267930),(628,36574286124867380446691360),(629,96218407903247),(630,12081045649),(631,56221765749391227049426976),(632,62477407509958680832727770880264437814),(633,309521583664748077784295014425),(640,128656753508535),(641,1058444880223993998),(642,11437733493362508881970),(647,309521584070535900715876286496),(649,117657945710681),(650,8080516178031825715357),(658,9664659489),(660,98967926169768),(662,916113412467674390415538610231),(664,777500097263769101223275757627),(665,113810125013019),(666,6899906540717217235110),(667,126457662898204),(668,1058472920589443186),(669,8338914727845095194738),(670,1017933926738862194),(677,124257230536818),(678,931043344219167655751412285492),(679,1017916332539568242),(680,16443449524),(686,106390084357094681826557981),(687,129208187412594),(688,1058466322848104590),(693,1751936541212688394),(694,13960339607),(695,102816686727282),(696,124257230561394),(697,14315123789751604543522),(698,2312442300355490579888528234397714),(699,1823994135250616330),(700,1842008533760098314),(701,15089887040847405711394),(702,15705161792),(703,1418687215110324256),(704,3547451),(707,14430126223),(708,3481873),(709,96218677125262),(713,3449113),(714,3514649),(715,3547417),(717,11437526309087280939033),(718,10884029392041627942946),(719,3547421),(720,3383583),(723,846779546565165170),(724,3514655),(725,3547423),(726,118761685909711),(727,708154901664426648692720926751),(728,1098993770350174322),(729,14499591248083033849922),(730,1017928976990388338),(731,36573843362462369485094944),(732,11843327642267988451354),(734,8670956121171934175346),(736,986407080079573106),(737,10551929453568162258958),(738,3186995),(739,282280554205729115229634494482),(741,11806461178465904492561),(742,127008090284239),(743,127008761307319),(745,3449143),(747,3547447),(748,3383611),(749,3416379),(752,13872496542762679066649),(753,3579064710499651502097),(759,3547457),(760,128658297241686),(761,1058448728514699406),(762,15385102504420222361626),(764,215511393419342),(765,14942313105852063088706),(766,15052993570294320398402),(767,846813858651681905616595124311),(768,990912328974811250),(770,3187019),(771,837770147146227827),(772,222108463185998),(773,842273747041992818),(775,3187027),(779,127558852665527),(781,15705161848),(782,3514711),(785,10551929453568162258970),(786,859166961513258265664530341919),(787,3514715),(789,1044962122311065775),(790,10604478497),(794,12618117935304398225478),(795,1040432130981044275),(796,309521584070553912365539541018),(798,16443408573),(799,1040451374918820039),(802,113808983597131),(803,16926990841650492131713038),(804,11806208973589243494429),(806,127008090284182),(807,6457108111857642832014),(808,13023964332520536506428),(809,29319845736435318991872026),(810,29319845686869884500394006),(811,63144090313623758366330402801736433681),(812,309521584070535900715809177632),(813,2454431560583041301546289728946210),(814,120410483581133),(815,8375664079363223412878),(816,15436726336),(818,4685689757393953241241532473016346),(819,14430101649),(820,3416435),(821,3449203),(824,1892559),(826,27506087995559712257204238),(829,16443408569),(830,8296213655892576140887563882840074),(833,1445724207648178236),(834,109413957820530),(836,1589839395187032124),(837,126456051654710),(842,128657491869786),(843,100617059385495),(846,126457663111222),(852,1058460275534569614),(853,106393515834328600525152288),(856,106389936675052952448819232),(859,94904919883651758474739738),(862,986354846498824281),(864,309519467786282299260091490318),(865,15939040835254534996024),(870,117570471175457090184601610),(873,767549120744280908782603853851),(876,1040451924875460722),(880,837770147750133875),(881,37781108803955435071840270),(882,120410952818802),(886,981870487116668955),(887,62266394847470969388761120),(890,128658296979510),(893,986406528108871734),(898,10201276503),(909,8486322015906839584791),(910,128653464518689),(919,8523229028602338467990),(924,128656685604951),(927,19647258443765338347929626),(928,127008761061542),(929,127005338452127),(931,8486484144393913065499),(932,549957784193497929607120731413282958934050),(933,19647073926779507122053142),(936,128656686366774),(937,309514329630174497402702397472),(938,29319698112935438443741216),(939,103367400765086945107173401),(941,15503999151),(946,1292580927314640918),(953,11806461178467179749408),(959,963872582959571002),(1000,8043744286519219970071),(1001,1062978718233125037),(1005,3732416480631746550397719739105311),(1008,117656066662489),(1013,11437526317883373985814),(1044,11437373169657520111647),(1045,1058466322848489614),(1046,127008090284185),(1047,2629919),(1048,19647258430245742634549270),(1049,126454038577241),(1050,11437373169657520209951),(1051,10551947470165694996502),(1053,19647110820264355939172366),(1054,3449209),(1055,1540347084392824919),(1056,837722313356206107),(1058,14497276047),(1059,15705161824),(1061,284755528881373903497283764246),(1062,3088737),(1064,36574286124865180886564896),(1065,12986944725439260139551),(1066,2892063),(1067,4464580488031405129753),(1068,1053962173465280654),(1069,2892091),(1071,8486340029207381065789),(1074,1059731987518848873676346228762),(1078,4612122915974116933661),(1079,15975290227836303171598),(1083,101167352111254),(1086,8634058125027579388063),(1087,12215058489),(1088,86441553801713007995387935),(1089,10671562897),(1090,65288746582760457151651976),(1092,10551947470165694996494),(1095,871575682010008341325995057232),(1097,282280554095039643588122443794),(1098,968374535870169230),(1099,11437526296992653131814),(1100,1058466323385409711),(1101,11806479192865622130736),(1104,2629947),(1105,309514328670813196232205615135),(1106,19647258394216945615552526),(1108,932341340871843994),(1111,3514721),(1113,1445708812874547232),(1115,309520072249192106574746091552),(1117,3383643),(1119,96218408689806),(1120,2580767),(1121,916177787583101432530488442964),(1122,29319845686888028321480733),(1124,1040449725382910154),(1125,87420771762254),(1126,3383607),(1127,36574286156372784414244886),(1128,36574286084320138514333728),(1129,2629943),(1130,1040432681274695830),(1131,126458468614234),(1132,2810167),(1133,16926990787607296603275286),(1134,3449175),(1136,26599578080272879938953242),(1137,3383639),(1139,2547999),(1141,1040432131183337622),(1142,117659958714422),(1143,2892119),(1144,3416445),(1145,6442917943),(1146,12214599737),(1149,14315123807345938333762),(1150,98967590600828),(1153,29319845722916825407553568),(1154,27808651527870649867649046),(1155,932341340804694166),(1157,3416411),(1158,2842967),(1160,127006881996969),(1161,1044962120432017583),(1163,126457662914590),(1164,128656686170142),(1165,85766269542459),(1167,31738066224962816346259490),(1169,19647110820264355939139598),(1173,14631010397),(1174,8523368653936024666248),(1175,87421711761553),(1176,127007553347726),(1177,544759813427198308464242081834),(1178,8670987648569691291822),(1179,3383667),(1181,986375740105891990),(1182,86446239720617418101612566),(1183,7870367244415686452791706793541649),(1184,1053962723422486682),(1185,37783211921949166198521888),(1186,37783211921949165929889821),(1187,3039543),(1190,10551893412126692392977),(1192,1040455773166624934),(1193,13872496542212319518776),(1194,8523382168583667310797),(1195,86869271273502),(1197,13651153631026661179442),(1198,129204025663563),(1199,83567246254135),(1200,11437499272096421175334),(1201,10201727009),(1205,113810192195734),(1206,1058466322848465038),(1208,96216797241383),(1209,1044962121573064870),(1211,819742001720664094),(1213,96218677321870),(1214,11585073225236054728730),(1215,13893181582),(1216,1441943),(1217,309512515282083774287235506190),(1219,1396207697464320022),(1220,11806600820294681067575),(1222,972895730905194646),(1223,113811198836895),(1225,128107534688406),(1227,14430126247),(1228,113811735838895),(1229,936862535503962271),(1230,118211393175753),(1232,118211594494102),(1233,127008761307311),(1236,15503999119),(1237,13872496542762007986201),(1243,1040432681274704047),(1246,101167352111263),(1249,309504657042854804172140847118),(1250,16926990841650492131688462),(1251,725166961449500688),(1254,29319698144468883111936022),(1255,27808651491856696322809878),(1256,29319698112917294823981078),(1257,29319698112917294823981070),(1261,1040449725517127830),(1262,12765709902292852490266),(1263,127005338476689),(1264,29319845736440270149648410),(1265,35063091961364546388115530),(1267,113810192195738),(1269,936862535235395729),(1274,12617969311018801094687),(1275,85770296361021),(1276,118209782366383),(1277,26296202859679909463449626),(1278,32947139672586426409041964),(1279,26599578134303431016497166),(1281,127008761110697),(1282,12987052816778052313120),(1285,1044962121573015718),(1287,14362542169),(1288,63140865388218089759925032312006836290),(1289,1589839395724034140),(1290,15705358460),(1294,119854821285981),(1295,1855551773738893404),(1296,26296202859679909463449614),(1298,14497276114),(1299,113813010128967),(1300,127005942538418),(1303,32947139645564276338475018),(1304,12986944727088460570656),(1305,13356171447),(1306,2515308503280075497729613917339700),(1309,1058460275534569670),(1313,1711502556964552764),(1317,70730683825120790760251596),(1318,96218006151321),(1319,12765561280205473407007),(1320,11812593834),(1321,120410079993883),(1323,118208238706833),(1324,12550791341),(1325,118207567044691),(1326,3039579),(1327,128656686399546),(1328,113810125070489),(1334,972895731106177177),(1335,113811266068649),(1337,450657930411919904025178538010),(1341,127008761372873),(1343,824258249557745814),(1344,127008761233591),(1345,1058472916629209118),(1349,11806479192865622130720),(1350,11806479192865622065184),(1351,102816753819818),(1352,129207784661197),(1353,8375664084311025746090),(1354,127008023134391),(1355,87421443293329),(1359,53199119357155448965939336),(1361,129207314809039),(1362,1044962122311327951),(1363,842269349196808334),(1364,127007486197935),(1369,981868288160776281),(1370,118209245339802),(1372,37782510941183411468107802),(1373,648584323549241423),(1375,91819959640206),(1377,1058470170803527855),(1381,129207784300717),(1384,106393072887286448926679072),(1385,981871586695684126),(1386,120406858768467),(1388,927820696397815889),(1389,86446239720618523787264014),(1391,114363102257303),(1392,98967590600824),(1393,11812520078),(1396,96768768655511),(1403,8276094665860160089353458796740640),(1404,819723859510845494),(1410,1040418382992457758),(1411,8523364137141049614495),(1412,11437499272096421175318),(1415,3039519),(1416,96768767647783),(1417,128655344058510),(1418,10588822942266880737311),(1419,98967590600800),(1422,11806600820292197998623),(1423,129207784317098),(1424,3288653839),(1425,94911671576630870917136428),(1429,113811266027679),(1430,123315045737123898500644930),(1431,11806461196059701379097),(1432,122408351372412926619615298),(1434,1414224295198343194),(1435,14020088509750865256508),(1441,8043600154838469697559),(1442,15237960912789815353375),(1444,10671497359),(1445,113811198918822),(1446,3772812941808055165758188019777558),(1447,128653061644312),(1448,824255500577480846),(1450,12654858277971051143182),(1451,34760011924706101771714630),(1452,206716307021912),(1453,8043618185727237677083),(1456,702640713217089569),(1457,113643491624268673533354039),(1459,1053962166686457949),(1460,10671595673),(1462,981886981669904411),(1463,10551974491763392094230),(1464,15436210240),(1466,927825092632322126),(1467,837753100084912186),(1469,83571206004825),(1470,85769960824925),(1471,927827291655610446),(1472,1450153),(1473,10738720921),(1475,8043618171432042995739),(1478,15436726368),(1479,15436726396),(1481,12987070831177367224352),(1482,128658297012282),(1483,128658296766492),(1484,128658297274458),(1485,8486484127351483146333),(1487,11584825526706189361181),(1489,15705358542),(1491,1058466322847604819),(1492,117660227149882),(1493,1058455326389821582),(1494,1040450275608232111),(1495,10604445729),(1496,11812552870),(1497,102264782405665),(1498,945838393240854617),(1499,1035914782559707169),(1500,128658296782878),(1501,15705358400),(1502,11812552846),(1503,126457663143994),(1505,100617059385513),(1506,6862837367098044964922),(1507,11806713413031996907552),(1509,1053968767111405629),(1510,2535600816706162261670368614023197),(1511,113811198918801),(1513,15436726392),(1515,15772115115),(1516,1053956124741918895),(1519,11585253399457786454071),(1521,127008023134231),(1522,1040449725517127703),(1523,13892837519),(1525,129205166981262),(1526,517286689366230118061172669833153459150879),(1527,711647914283884559),(1528,37783396411922745173434393),(1529,15503646887),(1530,119857371365409),(1531,11409866894),(1532,1053921484755968033),(1533,1450129),(1534,15975443353523980795936),(1535,2398346975798534291481),(1536,819738700904136727),(1537,1414190210337841178),(1538,1012665177679242374300435759121),(1539,96722736381154319414001696),(1540,113261912113209),(1542,11806974655895244832800),(1544,7674638264415596781713),(1548,1695887),(1549,13892927654),(1550,12986944724889504055321),(1551,117269494288329120636485649),(1554,102266795671609),(1557,32947139713105627036581922),(1558,284752808613717738307371589654),(1559,284752808613717738307371589657),(1560,309519768837001462063827255318),(1563,1000285777286429109445917474850),(1565,1819512526527094794),(1568,119857371389982),(1570,36574286124867380379582496),(1571,127005875388566),(1572,12618009843414642122777),(1573,113813212414094),(1574,2535585955985303143781221217329166),(1576,1499303),(1578,391225625814816265119904038942),(1580,299616551934913580619228512281),(1582,1693453525650997364),(1583,837753097937174585),(1584,8043708259925788049435),(1585,100066161795102),(1586,96718677800160054364004384),(1587,981897974974750798),(1590,6368939089060312379133258705018920),(1591,711652308370792478),(1594,842269348190101534),(1596,129758144512187),(1598,710606902247952746125117874198),(1601,1053962173465026702),(1602,8634058125026035843231),(1606,15571148998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125427d80df1669 0xb9431a4073869e 0x184209411985d2 0xfae22a89a286cb) (w 0x1ee4364828f01a1 0x12141a687b30672 0x34630087930292 0xdcc35284ed00f1)) (q (w 0x14f42f1800706da 0x109c21287ab06a6 0x121405f80550932 0x843b086e5152a) (w 0x37c300870d0f62 0x15606883d508b2 0x87c19a847901fd 0x1d844cb80bf0982))) (q (q (w 0x15602a83d50042 0x1bac13b821d0f75 0x109407c84271466 0x15405e84c10b82) (w 0x843b0879307aa 0x3f40d940558f62 0x2d842ae86ea80f3 0x2cbc36488831276)) (q (w 0x2e403c877b0586 0x187c47185ef0c5e 0x1e4c3dc87bb0232 0x1eb401087610f62) (w 0x23bc14c407980aa 0x141c3e940d18232 0x1e4c18287ba8367 0x34608c80d1085e)))) (q (q (q (w 0x1ecc2868aa30f55 0x9dc08687b30212 0x214c1ce814d01a2 0x10bc08c88e30c5e) (w 0x1e438680550f5a 0x843b087930f62 0x80202ac7b90e8a 0x8b40c340798426)) (q (w 0x4345658a030a96 0x142c3da874508aa 0x4263d580210ec2 0x1ec40d8890d0231) (w 0x1ee402a87af0f76 0x4242e683358f5a 0x18fc0d081428213 0x843b0853907b6))) (q (q (w 0x12e20a1c10900aa 0x23ac0e881d304a6 0x742129c22d0302 0x19ec31e810d03a6) (w 0x94c192844507fa 0x1d820e8c181045a 0x16c20e9c02117b2 0x6740e9821f064a)) (q (w 0x154428580590f56 0x154010876103a2 0x4260a187b50212 0x1ec20a1ca930a9d) (w 0x226c2f288bb0362 0x81410781430ef6 0x67408681fb04ee 0x1ebc01087610f26))))) (q (q (q (q (w 0x4243a287bb00aa 0x1eac1b2874480ab 0x843b080bf0a1a 0x15619a80550f66) (w 0x265c009823b0845 0x15407c80f7046e 0x4260108761017a 0x1dea0d8c0630e89)) (q (w 0x18343dd827717fa 0x1d141c58b07061e 0x1eac28683a30f66 0x4ec0b086a50362) (w 0x42444a8133008e 0x1e4c17382e5017a 0x181a084c0210ec2 0x1d140ce841b015a))) (q (q (w 0x143428587b30f6a 0x746010876100aa 0x74e01083d90ec1 0x1ee402a82910f75) (w 0x10c420686190cd2 0x1eac0e9815f0d92 0x1eb417482e503a2 0x11b2084c7b10212)) (q (w 0x2e447541b18362 0x74601087610e8a 0x66c13582930c9d 0x2e403181370212) (w 0x1eac01087610e8a 0x84c5a841d38a1a 0x1d1403181d30a06 0x142428687b50f56)))) (q (q (q (w 0x1eca0e9c0210ec2 0x1ee20e8c1d303a2 0x6c208cc7ad0232 0x6c60108761017a) (w 0x74e3dd827703c9 0x142c3da874511aa 0x46405e81b10f56 0x2f601087610f26)) (q (w 0x20ac26280730ef5 0x37c22987af01fa 0x1d1405c8063120e 0x142428687b50f56) (w 0x189c05e87b30936 0x19b42f785810c3a 0x74410d852f0cde 0xb9c08486eb02aa))) (q (q (w 0x1d843c982e905d6 0x1ce3d880550042 0x1ee205ec2c1173d 0x1eec23289e30a82) (w 0x15417482eb05ce 0x2b0c37041098f62 0x126c08487af069e 0x1eac28487b500aa)) (q (w 0x1d843d987450a1a 0x14343d581b50042 0xdbc22c41098f66 0x8941364155869a) (w 0x34430c82770cd2 0x25443dc87ad0232 0x1384233850b0f56 0x53402a82e905d6)))))) (q (q (q (q (q (w 0x1ec43c980730e1a 0x1d840848745033a 0x9dc46a40d18042 0x109c26980bf0ab6) (w 0x6c60ce85cd12e6 0x27410a894d0d49 0x1c340a688d5136e 0x843b0879300e6)) (q (w 0x5340e981090f62 0x1ec43c980730e1a 0x34606887b50e8a 0x3443d581b10f71) (w 0x16ac30e86770232 0x19bc33689370bde 0xba4175821b0a5e 0x4243a287b100aa))) (q (q (w 0x4aa02ac0210ec2 0x17bc2d582e109d6 0x187c4fc811881a3 0x9b404e827701a2) (w 0x1c340a6805511d6 0x6743d8879300e6 0x4243a280210ec2 0x1560cf80588043)) (q (w 0xc34039c34b05fd 0x134077812881a3 0x1e60c980788213 0x5a208cc8551725) (w 0xa4c0c34193856e 0x15bc0a180588363 0x247a0a1c5a705a6 0x7462ad85590a8a)))) (q (q (q (w 0x3c1b784db099d 0x3e512831d0c9a 0x17cc5538245030d 0x45c17f41cd839a) (w 0x7961a784cc83a7 0x3c4112c341024d 0x11945098b928477 0x118c2308a3484a7)) (q (w 0x102c02c42918042 0x1e6215bc4550527 0x2f32172c79b1572 0x37c0e642e788e6) (w 0xba62e18623008e 0xbae13288e7024d 0xed218ec9931415 0x160416f82dd0352))) (q (q (w 0xa8460f43258bde 0x215414c43358042 0x2dbc46080bc8683 0xe0c5aa841086a7) (w 0x254324436d8702 0x11944598a8a812b 0x1dcc41785c286df 0xe2e12385a286e7)) (q (w 0x122c5c9823f0521 0xc8441e862f0ab2 0x27444fd85a50b42 0xed6055862311c2) (w 0x2e4c11f83290521 0x18bc2ac855b0916 0xbac2d285a1107a 0x10aa1ecc12713a2))))) (q (q (q (q (w 0x8400043fd8042 0x102601085768003 0x19f2205c0210af1 0x84178442b8042) (w 0x11e601085fa85e3 0x17f2242c02111f5 0x842d944958042 0x12e6010856a8953)) (q (w 0x1b2061c0210185 0x8432d406d8042 0x13ae01089fc899b 0x2cb2281c0211661) (w 0x8401145078042 0x14e601086cc8047 0x5ca0a0c0210281 0x8450841738042))) (q (q (w 0x236010808c8a7b 0x10b21f7c02107dd 0x8460f442d8042 0x13e010804e8a97) (w 0xa822a7c02115ed 0x8410b42a18042 0x6b601081ac842f 0x3d223ac02108e9)) (q (w 0xc3c02c40218042 0xc3e2f282dc81eb 0x175c2a8c21b04c9 0x15ae29f863b088a) (w 0x18bc066810b0915 0x4f42d285a10b26 0x53413f80a117fe 0x4f60838b868217)))) (q (q (q (w 0xd42072c12301c9 0x68411b414b8296 0x2ac3b286228343 0x15be239894286a3) (w 0x15de6318c550e41 0x12122bcc3d508b1 0x9944a982230972 0x160e02980588447)) (q (w 0x125e24c84971529 0x156202ec05d00b1 0x1d5216cc28105b2 0x5760328ad902ba) (w 0x164e0d481d90b8d 0x104a029c053117d 0xb41524599817e 0x16e416f402d8546))) (q (q (w 0x27423680f2854b 0x16c601482188b4f 0x15a22d9c09d06c9 0x122a2dcc2c71806) (w 0x238c457840f15aa 0xfba2e3c5e50bda 0x122c247832b08c6 0x165445780cf019a)) (q (w 0x99417580270baa 0x9e05081470c8e 0x122c24780ef0041 0x16542d488af024e) (w 0x2782010c0a1028e 0x8a407784630a4e 0x163c2e284b905e2 0x20c1f880970b1a))))))) (q (q (q (q (q (q (w 0x51c06780cd0662 0x88c0464083847e 0x123c07784630652 0x168431d81270916) (w 0x8fc04185910b2e 0x19fc2ea85e10ab6 0x51c05080270042 0x3044b14021887a)) (q (w 0x56c1be808e804f 0x9e0138215004e 0x4ec013898f0f29 0x1640608baf02b6) (w 0x20e0988058804f 0x16420b813b1499 0x2e0a047c02704a2 0x9c12880978276))) (q (q (w 0x30622a85b4804f 0x23c098c40300b1 0x1de40a68708828f 0x1c8c0a687a88447) (w 0x8fe0f183248453 0x134c2a08aa50801 0x233433b855b0ab2 0x12cc295425188ce)) (q (w 0xcc605082ea864b 0x319c5c7850d1735 0xcc6142833087df 0xaaa1f8c72f11a9) (w 0xcc2259c89712e2 0x22843b943318442 0x14e40d6452792fa 0x16a44578109140a)))) (q (q (q (w 0x426232873d1022 0x177c44b8b110555 0x316436241ad8baa 0x4aa2c6c78f16ee) (w 0x123424283830a72 0x163e2d488af1462 0x19fc170891f0aad 0x1de22c7c58f0bda)) (q (w 0x105a2c8c79901e2 0x6c12a420d841a 0x48402c4255816a 0x11b40f685cc8243) (w 0x836106805883db 0x11b62278a5d12b5 0x1d603e837700e9 0x2ec02e813b026d))) (q (q (w 0x2ec02e813686ef 0x1042c180768b2b 0x6c316813b0672 0x16d61bb8baf082e) (w 0xbfc0c383130679 0x1da020c041007e 0x36c04d8041108a 0x6c2da825501aa)) (q (w 0x2ebc3168417016a 0x1fda020c3770276 0x88c3c14077976e 0xc4e1bb84168447) (w 0xddc189801b175d 0x80c0db85288627 0xcf602c82038402 0x36c0db820d030d))))) (q (q (q (q (w 0x45c17f807504aa 0x2d406a809b108a 0x105c3168baf0626 0xeca03ac3770276) (w 0x105c5d780750882 0x1ffa020c04106ee 0x109c2e640758452 0x35628583b68137)) (q (w 0xbfa06dcbcf00b1 0x31d402c41178616 0x5860b08a56836f 0x83621184150849) (w 0x1c740e7888317f1 0x195c15341cf8f46 0x9562048c3a8453 0x120c1cc83011859))) (q (q (w 0xc841f04313873a 0x22bc4fa8411091e 0x1044190848e86ef 0xc862388507085a) (w 0x111220ac8af1839 0x15ac62244258aa2 0x175c13244838916 0x15461d2820a8a53)) (q (w 0x1e643f8886d0fc5 0x83c02c456b8de2 0x71e0e38058841f 0x14b22dac16900b1) (w 0x1e6a296c881161e 0x119427440818102 0xfbc5f88b8e8b8b 0xe0420a85d48bc3)))) (q (q (q (w 0x2e4a20acc2f1612 0x17845df4395872a 0x12d425f88568bc3 0x9241958290897f) (w 0x122c5c98b591356 0x18bc33b80cd019e 0x273430f88e30b2e 0x162066c0a51892)) (q (w 0x47c02c40cf85d2 0x301c41782e8823f 0x73402c424980b2 0x64c1698168839b) (w 0x64e603870882d3 0x150406184bb0789 0x24dc47184650782 0x123a148cb930c5e))) (q (q (w 0x31f40f8812b0706 0x237416c840e85a7 0x1e0216cc83d0ba6 0x26f402c42e9969a) (w 0x22c30784848657 0xba61748782878b 0xf7a25dc8410fc5 0xafc49f42d785ae)) (q (w 0x172c20484b902f2 0x3a4076863b0bde 0x1a7c1d185e3091e 0xf7e3b187270ed6) (w 0x2ea43be82d30ef1 0xdb413845978156 0x2ea4174436d83e2 0x17ce14a8ae085d3)))))) (q (q (q (q (q (w 0xa4412082c30e55 0x6ba2fbc42f0a82 0x14243b845fb8156 0x17f65dc871b0156) (w 0x23520c9cc650325 0x94c3c846018406 0x181e3c187811752 0x120e2418b450c5d)) (q (w 0x11941a0c3411101 0x184e14083b48c1b 0xc1423880ed06ed 0x319412688310bda) (w 0x1dd21bbc2810586 0x1d7c3ae88ed07be 0x1c844e186b887bf 0x1cb41bb46198f1e))) (q (q (w 0x297c05582d30f86 0x1ce42be861b0ea2 0x1a2414c42d38332 0x2ac18387628c3b) (w 0xdde2178376860f 0x19822cec59d04c5 0x2c542e1432f865e 0x6741f886008c43)) (q (w 0x18d622a875a8c03 0x1dd441382c312f9 0x274332463f8f4e 0x396072893d0c8f) (w 0x52c327c09d046d 0x1194201819d0d42 0x194a0a5c7830f22 0x8da201c7fd03fe)))) (q (q (q (w 0xd143f08657816e 0xdf43ff86bb0d56 0x9821a2c0f10806 0x168c2ed84770c6e) (w 0x27e43f04637906e 0xaac15f821b03a2 0x9dc0df82dd05c2 0x281410a89b703f6)) (q (w 0x18dc3ff873d068a 0x176c41e85e50c5e 0x20dc2d185a50b42 0x100c0ce80d7095e) (w 0x193c02c814b01e2 0x194a0a5c059033a 0x163a0fdc84716ce 0xb34077843b086e))) (q (q (w 0x250c32984e90596 0x30943c8854108ca 0x1ca43bc878f0eba 0xd1625787830f0a) (w 0xb844b081a50b39 0xaf408485ed0baa 0xa0429382eb057e 0x1cf440887770442)) (q (w 0x426078865308ca 0x1da42c7c2c30a4d 0x42607881090ffe 0x1ea4327c4650ca5) (w 0x100c084865b8f36 0x12bc0a5834501e2 0x26dc4ef81b08213 0x4b20a5c215032e))))) (q (q (q (q (w 0x18942298387070a 0x3c40a583f50156 0x2ebc11183790782 0x42402080f3082e) (w 0x18da084c0590246 0x4b607882c30c8e 0xec31a8a5f0802 0x165c07941b180b2)) (q (w 0x1d7415b83458f06 0x4240d8850b0f16 0x193c3bb438586fa 0x2841ec43878ed2) (w 0x114e4088b7b0dba 0x1ffc1ec82b70fc1 0xadc07943d99022 0x11dc1ec42b78156))) (q (q (w 0xf6614080f1056e 0x7ee285837d03f5 0xe1c0fd83d90cb5 0x6c41c280f10806) (w 0xf6a0d8c37d0212 0x3720fdc2f507ae 0x2642b883f30036 0x157c26e81870072)) (q (w 0x1c7422a8acb03f6 0x18b4020813b175e 0x48c08481b1082e 0x143a01cc0590a16) (w 0x1fbc3678ab3051e 0x11d408380e481bb 0x10fc21c85a111e2 0x2a2c46885e50bce)))) (q (q (q (w 0x54436780dd051e 0x1f943f885410586 0x11d2072c7ef0f02 0x23c409e806d0a0e) (w 0x179c293832d07ce 0xb0c1fc88d11286 0xa043f8854118ca 0x1f9439880e50ece)) (q (w 0x2fd2083c7ef0f02 0x41c31a41098246 0xe43cc86950212 0x16201cc37d00b2) (w 0x4264138107825a 0x1f343b18c650f9d 0x2dd209ec7950efa 0x23742ff41b18cae))) (q (q (w 0x274c2d2833f073a 0xf0407888890cea 0x8841408a7283f7 0xe6217ac8ed085e) (w 0xafc61b428b8516 0x12e4204893f0b96 0x1a7c31d80490bde 0xa2c1ce83b104e2)) (q (w 0x1c9c05481fb008e 0x17ec0d787690ed6 0xf04078812305ea 0x4b429387628093) (w 0x1f343e780590586 0x48c3ca877d18c2 0xce41ac81e085eb 0x13a41658c5f051a)))))))) (q (q (q (q (q (q (q (w 0x94c232824103ce 0x1ca42e684270f06 0x30a0f3c4e10f1e 0x1ca43c18ba908ca) (w 0x12bc27081e701e6 0x2d5a061c78f0a82 0xc04079846509ca 0x25443c18ba90c0e)) (q (w 0x1e2c02c819d09a2 0x1e442a080c308ce 0xe417a87790f1e 0x42608487a68187) (w 0x106c05f83f111f9 0xc5c0ce8911025a 0x1620f3c0d700b2 0x6bc023809d0c02))) (q (q (w 0x1ffa0d7c42f03f6 0x3cc0d7879b020e 0x11c0fd41af83ce 0x1ffc0c280f30402) (w 0x4b431589510a3a 0x119c02c80d7033a 0xbd40618109035e 0x17143c140c38072)) (q (w 0x4263c785cd084e 0x42407980ab05d1 0x1d7461287910a82 0x30c01c82f50f1e) (w 0x220402385a68213 0x177c2d48889106e 0x4b607887750c7e 0x110419c84ab1475)))) (q (q (q (w 0x1b1a0f3c6dd035f 0xcc40f3858f035e 0x6be2e683170032 0x1243af852d0f51) (w 0x94444b404981e6 0x21bc34041e78502 0x15040f68555008e 0x134c0f387a90d8e)) (q (w 0xcc44a88aa50312 0x109c00c84670442 0x4b402485cd035e 0xbd4061810901e2) (w 0x10bc47040c38072 0x42640f87710ff2 0x41e3ca81070f9d 0x1f241238c670f81))) (q (q (w 0x4f423b85e7056e 0xb0c08387631812 0x1e543be8c610f9e 0x41e06180390246) (w 0x1404096c4550b9d 0x2e4a0d7c0c3020e 0x148a0f3c7831752 0x134c25584df06e2)) (q (w 0x156c2208339040a 0x17bc41e86c505c2 0x87431d86330042 0x1ca43c284271726) (w 0x1e443ae8c250f06 0xdaa0fdc7790f1e 0x11dc3ff4201862e 0x21fc4ed809d13a2))))) (q (q (q (q (w 0xea4255833907a2 0x17342138201073a 0x2f9432a424181e2 0x80423283b9073a) (w 0x1734213879b05ca 0x7ec12087a901e2 0x41c06185cd062e 0x6ac2ba41fb835e)) (q (w 0xb34170883516c6 0x15242f785d7107a 0x18ec319824d01d6 0x79c23283b5188a) (w 0x1e1407987831752 0x3094100c78f0e52 0x30c3bc87910eba 0x184c3bb4241835e))) (q (q (w 0x94640881850ffe 0x9444c189dd11e9 0x168c4858a4f03fe 0xe4c023833f1112) (w 0x209a15bc0f10732 0xe2c440425184a2 0xb96078877503fe 0x11945c982470c61)) (q (w 0x91e07888ed0ed2 0xa04174c0ab08ed 0x94416182e5048e 0x3c415b83010212) (w 0x1e9c306879a8213 0x3cc084875f0f52 0x7ec1f58241035e 0x1dc2084c0c3020e)))) (q (q (q (w 0x1fc47a4247848e 0xb0c12380ab08ee 0x2742123c0f104a2 0x1e9c3cd80ab085e) (w 0x4241ce82470ebe 0x3cc12080f107d6 0x6bc08380c303f6 0x39402c40c380b2)) (q (w 0x3940968bd881cb 0x1e6401c80590f7e 0x26c3e840e58186 0x1fc41618c310a1e) (w 0xa043c080390f7e 0x1e643f780e50ece 0x7dc291409b8186 0x292c464839906e2))) (q (q (w 0x1642478973073a 0xa742ad87e309a6 0x41e2e68317084e 0x3cc3e883770fc5) (w 0x17b441e88af020e 0x26c3f88c650bd2 0x1fbc07287670502 0x1f943df87810f32)) (q (w 0x26e01c80c30e62 0x131a061c123076d 0x56406140e5842a 0x26c09184170072) (w 0x109c2e68ba88073 0x41e02389d28137 0x109c21785cd01e5 0x3461ee80d08213)))))) (q (q (q (q (q (w 0x41a096c15100b1 0x41e2e681ed084e 0x1620d7c57b0859 0x67411b41ed9346) (w 0xe7c238848c83ef 0x1ec08d83b283f7 0x141a01fc165007e 0x1abc0938a0500da)) (q (w 0x1684457848d0d36 0x17942f683830096 0x1ee1618a8d114a 0x2ba428e80111225) (w 0x46e02c819d03ee 0x30aa0fbc4931185 0x17942b28567010a 0x8de2d185a111e2))) (q (q (w 0x906491809d0c99 0x247c246884d0aad 0x214421d82cb042e 0x1364281864a842f) (w 0x85c1fc8943048f 0x10ec12082070412 0x15044288345084e 0x1ca43c284af0f22)) (q (w 0x12c612875d0f1e 0x1a843c1877d0746 0x77401e42178236 0xa8c03481fb0b0a) (w 0x17642c488af0a72 0x17942f585ed01da 0xb0c5468619114a 0x209c11083a305e6)))) (q (q (q (w 0x1cec3ba86b90392 0xda4246403d8246 0x1624457849500d2 0x17b421d843700da) (w 0x20ec170815d0bd6 0x204435d8ad90502 0x7da034c7770e7a 0x5d4308842b0c82)) (q (w 0x13ac178849508f2 0x2814076846f0946 0x4a4223856503f6 0x168449b88f1115e) (w 0x2a342f285e70bda 0x1a603482c30a82 0x2fbc2c7812500f5 0x48c01e8069038a))) (q (q (w 0x1a60748408807b 0xb0c30485d9005a 0x1f3c2f282210b1e 0x1cb43e6813d0ec6) (w 0xe422584af007a 0x16a429c82a0807b 0xb5c13c85df0ae6 0x228a03dc209040e)) (q (w 0x3b4074807b04aa 0x209c11082070c32 0x1cec3ba86b90392 0x98a03dc123101a) (w 0x5d62dd8749128e 0x3b42f184270c99 0x27405381750812 0x82451089c501e6))))) (q (q (q (q (w 0x1aec1108281040e 0x12bc3bb873d1022 0x23b4144850e8393 0x253404e864d07be) (w 0x1a7c1038209046e 0x46c27087270032 0x7762a082170586 0x5bc0ec850302e9)) (q (w 0x250c25081ab065a 0xa041fc88a30a1e 0xb0c2a081dd0442 0xf403d84af0392) (w 0x726270811b042e 0xa042c781251861 0x48c0e481c517de 0x46c10b803d00f6))) (q (q (w 0x3b4034412589c2 0x1d8c3e7858f0c12 0xf403d81250e5a 0x85c08d84e1095e) (w 0xcb44788474807b 0xfe4034c5e707ce 0x3194371850f1286 0x12c16185410442)) (q (w 0x1ab43ff876911ea 0xf43f987fd0f82 0x46c01c844b042e 0x190430781f6807b) (w 0x281421b8479090a 0x20f4457855903f6 0x17a42f68407126e 0x12bc17083450bca)))) (q (q (q (w 0x1df43c280390896 0x12e3c785410f06 0x129c1e783b31821 0x1ee06f813902ca) (w 0xfe421d81ab048d 0x4962a0850f1286 0x102c0e4c5070919 0x1ec094804d0706)) (q (w 0x29c0508a050d8a 0x233c2d28633013a 0x6ac0d28557107a 0x1e1403280590416) (w 0xb3416582050e52 0x12c1a281250f22 0x30943c187910a82 0x1e143be878f0eba))) (q (q (w 0x46c01c84e1095e 0x1024320404b807a 0x11641dc852f0926 0x13aa03dc4e108be) (w 0x12341f481df0742 0x1ec48185670066 0x23c445782a303f6 0x3b407485d9126e)) (q (w 0x17942f385ed01be 0x8842708a8d054a 0x1ec2b440338586 0x82c335868703c6) (w 0xb5c13c85dd0bb2 0xb0c11084e10352 0x1ee07480ed01be 0x1ec45181d904a9))))))) (q (q (q (q (q (q (w 0x88427080ed01d2 0x124c1e4407b8066 0x1234321861508de 0x1341c180a70816) (w 0x19ac09481270c46 0x177c2ee85a9115e 0x1384225807b0c7e 0x884413873b101a)) (q (w 0x7da03dc7cd0eea 0xbc421786410c22 0x281423784f10a06 0x20f4457844703f6) (w 0x17a42f6893711e2 0x15043b585e50bce 0xe0c03681c883bb 0x23b427882988393))) (q (q (w 0x4ac04e864d01e6 0x20f41538a050392 0x1a342d58581115e 0x7642b286910d1e) (w 0x2a2c0d4820b03c6 0x15040ee8085151a 0x1c9c00c87770586 0x138422584af0ed6)) (q (w 0x5560aa84c88353 0x37c41d81f90d6d 0x1c0418e83fb02aa 0x2f40c4809d01e6) (w 0x176444b8b09106a 0x88417085e5119a 0x117c08e40bd8502 0xe0c01f848d11fa)))) (q (q (q (w 0x55201fc165008e 0x274211831107f6 0x109c5bd803f138a 0x19dc50281d105fa) (w 0x25842ea88cd115e 0x82c0d181ab034a 0x12bc15d82bf057a 0x1cf4140822100ca)) (q (w 0x38c38080df1022 0x7642048174807f 0x176444b82a3034a 0xfc3b985e5119a) (w 0x138425780ed01d2 0x204439e82810442 0x1adc0268254807f 0x17442d485db0252))) (q (q (w 0x82c0d289610baa 0xbac15f82bd014e 0x204405e803f0a4e 0x85403284e10e7a) (w 0xfe140822100b2 0x1284026c40b0a0d 0x3b4074816f0876 0x228c28783f91286)) (q (w 0x29e16185410b1e 0x6a41108281007e 0xf4032804b00f6 0xfe25780390236) (w 0x256c21d847107c1 0x24dc287894301da 0x179411082c30b1e 0x1d8c604847d0f9e))))) (q (q (q (q (w 0xfc3e1872d027a 0x12c03284af00f6 0xf601c811b007a 0xfe44a180e300d1) (w 0x15042c78c650a1e 0x1ffc3b488f50586 0x12c01e87f30ffa 0xf601c844b0236)) (q (w 0xfe14781510d95 0x1f3421781b101e5 0x19631a80588097 0x134c176403d807a) (w 0x1504551839d0c2e 0xf6338803c80d3 0x10bc177824d0eed 0x2f605582d880f7))) (q (q (w 0x62433785d704d1 0x108c267852b013a 0x110c53d83110922 0x8c37483fb09b6) (w 0x1e7439587a90a82 0x8e3bc875f0442 0x24cc0df83cb03a5 0x115c1e787a90a82)) (q (w 0x8843d380390046 0x2742011c7790ebe 0x2ac24380df032a 0x20401180f3085e) (w 0xe409180d70ebe 0xf43ca879b0f4e 0x3e19c800e8047 0x3cc21780ab06d9)))) (q (q (q (w 0x35c3af8081001e 0xe40918023069a 0xf43ca879b0f4e 0x12140b988e0801f) (w 0x9c40fd846f0702 0xc1c18181f10532 0x3cc217803b0ebe 0xe400781490f52)) (q (w 0x1e9c3bc879d0e56 0x3e01e87950f36 0x3cc3d4842f00d1 0x3c3cd87a702e2) (w 0x41a011c03d0072 0x110c271839d01be 0xd3c2e683171192 0x274451388e080d3))) (q (q (w 0x10bc055848701be 0x1d7c040806901e6 0x1e6c3d381230046 0xe4007834f007a) (w 0x115455489348047 0xe4007834f0046 0x8e1e980c0801f 0x105c5d7814b00b1)) (q (w 0xff201ec00f0246 0x15640ec817506ce 0x6ac22382a30aca 0xbf416185411136) (w 0x23c42f2867700ea 0x20d42e888cd0bb6 0xf41fa88f50442 0x88c07984e1095e)))))) (q (q (q (q (q (w 0x1fcc399804106f2 0xf60078123029a 0x2a7a034c3b11545 0x65c4428b1709da) (w 0x20622a89a90036 0xbfc1d983151259 0x44c54880810046 0x4ec01c801b08aa)) (q (w 0x48c20b862d175e 0x6e01e800f029a 0x3c00d81470f35 0x11bc0f184ea801f) (w 0x111c2b281fb140a 0x17bc47888af151a 0xb0c34086790cfe 0x2dc079401b8a82))) (q (q (w 0xa3c21788d50dae 0x6c2ab855504ee 0x119c31584d30a16 0x86c1c7401b8a82) (w 0x155413b867904da 0x6c3e4804b0cb2 0x134c20082c30a82 0x186c233862b033a)) (q (w 0x13200dc05914be 0x1002011c8050e6e 0x1d441108281014e 0x186c4238a5f0036) (w 0x35438e401b801e 0x3c091801b007b 0x6ba00dc00f0afa 0x12342b4836309fe)))) (q (q (q (w 0x1ae2025c6910c76 0x1361028207098e 0x18bc190804b0915 0x16942d085ab11ba) (w 0x1342bd85730542 0x2ac40f873b101a 0x9e413e88270586 0xc4c138404b8eea)) (q (w 0x288431980470532 0x13611080ab017a 0x3c23381ed0035 0x196402687768037) (w 0xe744aa404d885e 0x119c0f640818672 0x2f6007861a814f 0x2f2060c00f0a01))) (q (q (w 0x1b6a06ac00f0a02 0x38c08589d10102 0x2c72040c5cd084e 0x122c221863b0bde) (w 0x35e213845f07f6 0x37c4e8839d0ad9 0xb0c06b8579020f 0x27404086ff104e)) (q (w 0x17341ea842713b6 0x2063ba80390f1e 0x9f40e081c30281 0xb041a9813f044a) (w 0x229206bc0ab01c6 0x62402386210096 0x136c1d684cf0732 0xb0c3ba80ab061a))))) (q (q (q (q (w 0x37c112404b904e 0xf4c0fe8459037e 0x24c426784ab0a3e 0xfec030819f0636) (w 0x209c16180590096 0x3cc05580d70dfe 0x207c3c7880d0102 0x2f401c8775001e)) (q (w 0x48c1bc87fd01aa 0x3c52f404b8036 0xe41ea8a948103 0x20fc29840bd8036) (w 0xa64269845f1226 0x176447188af0d86 0x17942f685ef0a7e 0x10041618a8b11a2))) (q (q (w 0x10bc02c810d04ee 0x20400d800f0072 0x211c02580bd01e6 0x3c091803d001e) (w 0x37c5f18830817b 0xa0420082c30892 0x100206ac6fb07aa 0x20406a80f305a6)) (q (w 0x6c00780390246 0x3c42380bd0096 0xf60078123007a 0x139c11f40818182) (w 0xa6430e89030c76 0x93c11940bd8586 0xbb401b853f080a 0xbfc1ce84d307a6)))) (q (q (q (w 0x25fc6258931099e 0x117c030831b033e 0x640798059017a 0x1dac3b888ed0eee) (w 0x41a00cc6fb0eba 0xde04e85cd084e 0xdc19b899712e5 0xa6201bc3d513b6)) (q (w 0x2f6055842f0906 0x18406f80930c45 0x18404940c188b2 0x24c2049c0ab0c46) (w 0x11641e980610956 0x117c217809301be 0xdc07980bd00b2 0xf400780190502))) (q (q (w 0xe400d804b0102 0x27429f84248033 0xf5421389db0ab2 0x10cc2ad40938b9a) (w 0xf340c68309034e 0x102430186150b76 0x20a407680e900da 0x24c07980ab0c46)) (q (w 0x168446688e3107a 0x1ffc63285e50bd2 0x1e0c399876911ea 0xdf422584af0032) (w 0x6c0258081007a 0x3943a640198072 0x640a68123082e 0xee01d8019807a))))))))) (q (q (q (q (q (q (q (q (w 0xf600c800f0af9 0xe400d879b006e 0x11c49840378032 0xee41e989ff0956) (w 0xe641d683fa8097 0x104402386e90602 0x16ac471812b16de 0x117c14c863b0c5e)) (q (w 0x2ac02580c1085e 0x16401b80f3085e 0x1e6c3d387790036 0xf400c803b0ebe) (w 0x56420b40198072 0x66091803d0032 0x20ec2d482050359 0x62c2d8401b9112))) (q (q (w 0x23342ec88970556 0x3c4140801a806f 0x23342ec84b28037 0xee06f85608073) (w 0x4f201ec89901e5 0x17bc079817f0d16 0xbbc3488281085e 0x150402c84471286)) (q (w 0x2efc5c782c317a6 0x10bc01f850e8097 0x2e340bf80f30456 0x2efc5c782c300b2) (w 0xcc1408124807f 0x143440087350ede 0x233444b40338586 0x1bbc2f28221096e)))) (q (q (q (w 0xcc09e87c70ec6 0xb0c02583ef007e 0x2e3c5e98b8d0a82 0x2662019c019177e) (w 0x206546803f840a 0x22ec4788bed04c1 0xb0c2f285e70bb2 0xc9c1ad83e2817b)) (q (w 0x2e4c2468b370056 0x189c4578687149e 0x20431f85df0bb2 0x28740788c4d017a) (w 0x209c161837d0fde 0x294c2b4402b8f1e 0x179c2ec88f1054e 0x37c17b40c18bca))) (q (q (w 0x15a422f845b1132 0x177c2ec85a90d0e 0x2a34040877505ae 0x13f40df80c11516) (w 0xac1a784f509f6 0x1e3c41382c300b2 0x138400c849b101a 0x3cc5d482908057)) (q (w 0x2745da40d58e52 0x155c1dc84b704ce 0x175c45d883d089a 0xd7c31d862f0c66) (w 0x158c29e84eb091a 0x1194274843b086e 0x135c2a884cc81af 0x22bc41e848d0aae))))) (q (q (q (q (w 0x10dc06b868f0d1a 0x123206bc46509d2 0x17b447888af0a7a 0x10ec06b82e10bce) (w 0x13a416582cd086e 0x5fc3ae8c251286 0x1ca43c2846501aa 0x3563c480590a82)) (q (w 0x35e55185191331 0x13bc1828ba7081d 0x1d740798ba90156 0x13d406b8899184a) (w 0x16406a8781069e 0x6424d87910a82 0xcc015837d09c2 0xea415d804481c7))) (q (q (w 0x1c0439f809908be 0x61c4f0828b0dba 0xf0419d8243037e 0x14c20d82050426) (w 0x18407981851696 0x5fc0cd81051332 0x1165b687f10246 0x174c00d8b21112d)) (q (w 0x13ec0df86b70bba 0x6942d8401b8442 0x160444488970d6e 0xaf411085ab0bae) (w 0x6a04cc527057e 0x2643148a4f067e 0x179200dc05909c2 0xa0441d82e1006e)))) (q (q (q (w 0x82433386ba806f 0x156c21d847902f2 0x1a042318461099a 0xafc01b80990036) (w 0x8841408527057a 0x16402280490eee 0x206c5b688110e7a 0x138400c849b0fe2)) (q (w 0x6e07180330056 0x3cc2fb812d01b9 0xb0c1be84e10306 0x2141468218806f) (w 0x250c3b5802903b2 0x22dc2c782a9017a 0x15040788465189a 0x12dc17c40458586))) (q (q (w 0xa0463283f90bca 0xb0c2a087e90ece 0x6400d8037008a 0x38c019802b09c2) (w 0xa04026803c8037 0x18744ce80f2806f 0x116c22e845f0992 0x1a442c082a701be)) (q (w 0x1ddc57c82c30aca 0x13f406b81bf006e 0x1641a784f509f6 0xac071801b1522) (w 0x6e01980190936 0x27c2d582050b5d 0x111c1548691037e 0xae02c82c30a82)))))) (q (q (q (q (q (w 0x9dc01f82c30fb5 0x1642c787690066 0x1ff43ff87e30976 0x13aa01bc01b0f06) (w 0x15942ab8c0309aa 0x17a42ec88f1107a 0xdc54585e50bce 0x12ec015846b08d2)) (q (w 0x1ff42a084e10fc6 0x1fdc3c187ff0586 0x23d2015c0190036 0x6fc0608a8b0102) (w 0xd3c27a84fb09fa 0x1ffc16180590056 0x126c019801b0f06 0x5fc02c401b8032))) (q (q (w 0x6400d8a148057 0x6400d82108067 0xf62808ba2806f 0x3a4196838f0045) (w 0x19644a185e701da 0xa04632858f07f2 0x150401e86f50442 0x2e5401982c3006e)) (q (w 0x6c1ae80190036 0x1a0c16e401b8032 0xce00d87a88047 0x158201bc46f0999) (w 0x198406f859116e2 0xfe00d80191776 0x27742b18029145d 0x189c34381290556)))) (q (q (q (w 0x19b449b85ab0b02 0x862014c4650cde 0x155c018c0310506 0x242c41e82ab13ba) (w 0x1162d185a50bb6 0x94c21383190839 0xaac01889dc8093 0x175c2c088bb12c2)) (q (w 0xb1c162863b0c5e 0xc623282210c72 0x122c1b1832709d5 0x2740248031091a) (w 0x12f42588045024e 0xf1c1df80290a56 0x11b416282c70772 0x5fc3af82210c72))) (q (q (w 0x1cac23285f701e6 0x19842a087790f3a 0x1e8402c850d0a12 0x117c2ec8a1e8053) (w 0x1d7c11089330556 0x13d40df84fd01ae 0xa43cc834f09f6 0x15043bc849b007e)) (q (w 0x2eec33087a70066 0x1e6c00c801b00b2 0x62c44b401b8036 0x21dc05986ca8053) (w 0x82018c277051e 0x1e143628b770216 0x1532010c78f0e52 0x80a019c57b0ce6))))) (q (q (q (q (w 0x66c4fc8273045a 0xd9402c403f817e 0x80a024c0bf008b 0x9d2026c8770336) (w 0x1360cd804d045a 0xfa04cc22d14fd 0xe7455140b38dca 0x6f43fe40bd84e2)) (q (w 0x30616188370b46 0x2a2c54680890b25 0x176c2f28261054e 0x3c416185a30b42) (w 0x4a402385988113 0x3c440680c10112 0x22612f878f0fde 0x35e3f5823d04c9))) (q (q (w 0x14e404680290ae5 0xa607780eb01ae 0x37625284a30ac9 0x1842908adf0099) (w 0xe742d6404d9332 0x22bc5c9848d084e 0xb3401440e388ca 0x17b42ea82dd010a)) (q (w 0x1e0c0718bbe8053 0x1e0401488af03ce 0x1343ae87290f0a 0x1e3c5df878900b2) (w 0x38e03085608053 0x2e545df80df0052 0x174c06b402980b2 0x24142d282cd0122)))) (q (q (q (w 0x246093883105d6 0x18bc2278a5b1725 0x11942d185a11216 0xe5c185807281af) (w 0x35c0948047041a 0x24404e841f0956 0x1ca43c2802108ca 0x1d7410087830f1e)) (q (w 0x1640268c250052 0x1e445df8b950f12 0x2f2010c0190036 0x2264079862310aa) (w 0xa401087810f06 0x1e44026875d184a 0x1e3c5df8b9500b2 0x21da010c01b0032))) (q (q (w 0x1a2c6044029817e 0x107c08b40738502 0x49c023809d041a 0x2465b6812315b6) (w 0x236c3f584b70065 0x16942d985d3107a 0x2e3c140873d1022 0xafc15e881b00b2)) (q (w 0xd2c1d483968067 0x48c56d8091008e 0x1684019830e8123 0x1ddc1408b6d0122) (w 0x2e3c50a8059009a 0xcc12880f28067 0x1fc45b687ff08a6 0x16402687770502))))))) (q (q (q (q (q (q (w 0x6c0108827171e 0x37c2e340338032 0x76c07f81e48123 0x188a072c123017f) (w 0x1ddc14087730da6 0x17bc2d585d7009a 0x3cc3ff80bd0c76 0x2e3c50a805901ca)) (q (w 0x6c00c88270066 0xa5436740338042 0x92c02381871306 0xfc4fc841b04ee) (w 0x4f2014c19b0052 0xb0c01481bd0bce 0x178400d8ba300b2 0x235c078865317a6))) (q (q (w 0xcc00c83ef0042 0x1d8c01883948053 0xa4079824d085e 0x2f4c16183ef0ca6) (w 0x235c078803300b2 0x645c680210032 0xfe35482fe8053 0x1234185841f073a)) (q (w 0x18c4023820d1312 0x1b043ba809d0bce 0xb0c04480c1037a 0x6c01480210066) (w 0x179c04040898fde 0x2063f782c3037a 0x7641ad81e10ad1 0x23c413e8279013e)))) (q (q (q (w 0x11dc11d8655139e 0x1dd444080ab0b46 0x16404480f30102 0x1fbc3fe81ff01e2) (w 0xcc161801b0e76 0x20627080290042 0x82a030c0610b31 0x154c03382a903b2)) (q (w 0x18c45468b93091a 0x119436081bd0bce 0x2d6c3b3876b0e4e 0xb0c14682810512) (w 0x141c19a848c80cf 0x1b42db843b086e 0x23342d08267096e 0x3742f688af0bca))) (q (q (w 0xb0c54585e711e2 0xce44c682fe80db 0x4ac036804e8113 0x3b454585e50b42) (w 0xdf402c85b301d2 0x6f43b387310fd2 0xb0c0338a8b0bce 0x8341de8116809f)) (q (w 0x2d0c02381bf083e 0x20c409482a7013a 0x16842ec81bd009e 0x19c54585e50bce) (w 0x12ac01f404f8586 0x83401fc41f0616 0x2ffc023809d0da2 0x1da447a898308ee))))) (q (q (q (q (w 0x18402787e30976 0xcc02c82c30102 0x6c01480190042 0x31940de85e6809f) (w 0x2e641ae803d0dea 0x6c00c804f0422 0x13e01080330586 0x187402f835f04ad)) (q (w 0x1d9c39384650ea6 0xb0c14682810512 0x1f441bb405f885e 0xe5439887e50ece) (w 0xba202fc42f00be 0x17c3f1876911ea 0x6c2708081009a 0xa4010803300b2))) (q (q (w 0x1bd2014c04f01e6 0xd74232803d049a 0x3cc01482111732 0xcc1618019009e) (w 0x1a5c43240298042 0x49c11285a9037e 0x63c0c3404f81be 0x17e1378273045a)) (q (w 0x1b6c02f80990be5 0x3cc027809d0146 0xd3c0d98123017e 0x11c094404f81c6) (w 0x48c0ed80fe80bf 0x15a42bd832080c3 0x13e454684fd03b2 0x23c446e85e50c5e)))) (q (q (q (w 0x168413e8279037e 0x20c411285a30b4a 0x18407980ab0c46 0x38c06f804f0eea) (w 0x2f4c3fe834f00b2 0xb0c406873b0422 0x9c4307854a809f 0x151c47188af0116)) (q (w 0x234425a85e50bda 0xc435385b71516 0x3cc11587c70f86 0x66c35e80530166) (w 0xc65c6844b0586 0x15e4222845f1485 0x20c413280df0436 0x43c468406187aa))) (q (q (w 0x268407f842707f6 0x18404e84c10b82 0xb0c09183d50df6 0x23c42f285d9119a) (w 0x20c2030ca8b0bce 0xc1c21780678122 0x1cc545806101e6 0x13c1618b8d0062)) (q (w 0x6c01080330052 0x11c2b040318032 0x49c06f848680c3 0x407682a680db) (w 0x89c44985c903b2 0x2a34636806d0152 0x18ec2f785ab0b02 0x1dac39388ed017a)))))) (q (q (q (q (q (w 0xa34140828911ea 0x61a784e10586 0x188c2e180df00c1 0x168445780bd0ed2) (w 0x454585e50bda 0xc4026889901e6 0x840198029009e 0x602c80190036)) (q (w 0x3cc21785fd00cd 0x1bd429d8c650502 0x424c835d007a 0xb0c00c8123009e) (w 0x6c01480210066 0x273a010c7a90003 0xa6232807f0c8a 0x284106803f0d8d))) (q (q (w 0xa60058029013a 0x1d7c014834101e5 0x11943308059009a 0x843cd87990ef2) (w 0x6c00080190f4e 0x8600c80011776 0x1314255800b07c9 0x6c330800b0246)) (q (w 0x2eec01080190002 0x3042000c0190002 0x2e02c82150762 0x48c5d78417171a) (w 0x40a6813b0032 0x11444ae85688037 0xa62c580588043 0x85445f800500f9)))) (q (q (q (w 0x105c1d8805900b6 0x409d801b0cc2 0xe6a000c1230032 0x6d404440058686) (w 0x6e0c4859a8033 0x130a018c59b0d9d 0xce02c8063157e 0x1d1c15381bf0041)) (q (w 0x863f4878910be 0xb9a00ac01500b1 0x319c14c403d885e 0x1734419403f8f9a) (w 0x266c02c404f884e 0x186142841480b7 0x2582031c39d0afd 0x209c142855b096e))) (q (q (w 0x18ec2eb86dd1036 0x1fc2033c633107a 0x182036c6dd0eae 0x1b7441387cf014a) (w 0x13e0278a0e80c3 0x15044b083250aad 0x40c45440738442 0x64402c407d80b2)) (q (w 0x2060fa805880ff 0x162044c97b00b1 0x197c02c40919222 0x27e20c80588133) (w 0x162051c87d00b1 0xc7c02c40a994a2 0x2ce2de80588157 0x16205fca9300b1))))) (q (q (q (q (w 0x2eb402c40c19786 0x39617d805881c7 0x162074c1eb00b1 0x29bc02c40eb8a6a) (w 0x3be4c7805881db 0x162078c48100b1 0x321402c40ff9756 0x4160f980588207)) (q (w 0x162083c3c300b1 0x2ad402c410b8eb6 0x43e0a28058821b 0x162089c89900b1) (w 0xb3c02c407180e2 0x47652c8058822f 0x162091c15300b1 0x1e402c41258e86))) (q (q (w 0x4b60b4805880f3 0x16209ec19300b1 0x2ba402c405380a6 0x160028058827f) (w 0x162026c04d00b1 0x10407940398072 0x4ec5c1814e8083 0x20c340855880b3)) (q (w 0x44c05e80f28107 0x1c8454585ed115e 0x4385870918c6 0x44c03484168227) (w 0x1c42034c0010e2a 0x15dc1ce84270b5a 0x1c4c631836f072a 0x44e38587150586)))) (q (q (q (w 0x44c09d800b082d 0x1a462080350d7e 0x1c8c16187210e2a 0x245c000870b0e12) (w 0xd52005c00104be 0x27429940358026 0x44e584803900d3 0x4ec0ad8b8300ad)) (q (w 0x50645780bc80af 0x9200cc41f0031 0x1a8c37480c70272 0x1b1c04e8a9714c2) (w 0x156c25b859b04ce 0x9ec3cc837d0ef2 0x4e411486a2828b 0x29840b186e9018e))) (q (q (w 0x23c441e814510fe 0x18cc2cf85d70b02 0x10bc14c863b0c62 0x1e64232809f01e6) (w 0x138412f80ef04f6 0x1ea43cd87a10016 0x1332063c6610ef2 0x150c247855b074a)) (q (w 0x58462e8b7b0d76 0xaf4317867714c2 0x149c01c8139057e 0x97c05d847f01be) (w 0x88439e8be70502 0x1a429340398f22 0xa04380891b012a 0x3074189829880d3)))))))) (q (q (q (q (q (w 0x298436e8067014a 0xe4079818500d2 0x206c3c88be70502 0x17b40a0892a8073) (w 0x1c0448d8649049a 0x3e42b040678502 0x12fc066409597ce 0x298436e80950fe2)) (q (w 0x27c079818500ce 0xa043c8881b0072 0xd201cc00b018e 0x1e04262896d071a) (w 0xdf4270849b01aa 0x12d4066403597ce 0x254362878109e6 0x1dfc10e86e714c2))) (q (q (w 0x1e2401a809f01e6 0xe400580c70502 0x298425b8030806b 0x2f41ca892b0fd2) (w 0x3cc217824d16c6 0x233441e88af013e 0xb0c2f285e90bda 0x2c01c803518ca)) (q (w 0x2e3c018c0c70502 0x10ec39a83e0806b 0x1cc016895b08e2 0x884025858f0cb2) (w 0x24dc2ec88cd0502 0x3742f4883d0bca 0xb0c63285e711e2 0x2dfc05d81ee8073)))) (q (q (q (w 0x19e1ea810d01f2 0x13ac60180df0219 0x15a41b184370876 0x1efc633836f1726) (w 0x19e16184e100ce 0x3e437c86bd0439 0x5843594073821a 0xfbc24680210746)) (q (w 0x86033850d00e6 0x22c25a83810f8d 0x11bc19484850c1e 0x9c45b1839508e2) (w 0x84079842f0532 0x20f445780dd0072 0x176447188bb11e2 0x17942f385e90bda))) (q (q (w 0xa0401a8c650586 0x2c0638031177e 0xfb447183c48043 0x1dcc12688d10bca) (w 0x6fc1dd40318502 0xd61a78561000a 0x1bb403e8025138d 0x138453086f31256)) (q (w 0x16da01cc7e30f06 0x1b44289859b096e 0x27c07980350072 0x17645c6850d1196) (w 0xb0c2f285e7119a 0x1e0c3fb87ff18ca 0x2c06382810042 0x4ec07786608043))))) (q (q (q (q (w 0x2c02b80210016 0x4c4f540398042 0x2d243e08ae30762 0x25c0ab850d17f6) (w 0x8401c87f70f36 0x27c5e940138016 0x86009800b01e6 0x298427580e70b71)) (q (w 0xc9c214870506c6 0x7fc1b78b930ad2 0x22bc5f380350fde 0x17b45e985d911e2) (w 0x138416e85e50bce 0xe641382c30ffa 0xd626280630069 0xe945468c050859))) (q (q (w 0x324012848d0bce 0x1ae401a87ef01ce 0x1bfc5be8b8302c6 0x2f4c2868be714c2) (w 0x203439d87fd09c2 0x9641382c31032 0x2df4038803501cd 0x945e98be714c2)) (q (w 0xe44af827d04f2 0x1ff400580570042 0x1e9c413878f0586 0x127c295400b8026) (w 0x2f7c23f4013894a 0x30c42f2809d0bb2 0x2eca010c2c31516 0x1b72012c13b1706)))) (q (q (w 0x29429440358032 0x1b436e861f04fe 0x3004218884a8073 0x15e3748a610d8e) (w 0x18e16e88d31069 0x1652033c27b0e15 0x228416d406d82be 0x2b8c0df82050546)) (w 0x7197ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,995415378846400626),(2,113813010858126),(4,15772115095),(5,129208052826167),(7,129208119935007),(9,203417369485362),(10,15503909023),(11,12215115830),(12,7933032308978427805810),(13,11437733493363985276953),(14,13893034017),(15,13893034160),(16,4198852490671563435545028974796832),(17,37783211994006760236449824),(18,102265252167713),(19,10671104033),(20,11409694862),(21,118209983733875),(22,1414163272303001611),(24,90553363750259384712343385261445972170757882067214368),(25,1053956124741730463),(26,64987400675149629572923416),(27,20771641865699894035115444214281109538),(28,4421941664848950504111524700151858),(29,1058466322848006171),(30,309521584070576445207083221021),(31,106393515834298360130027552),(32,704545),(34,14430101654),(36,14430101687),(37,569514684613691842565683814432),(38,13893034098),(39,113809654857817),(40,114363102445727),(41,1360017),(42,1892519),(43,281784042972629037093279707874684395847708),(44,716158112323346465),(45,114363102478495),(46,1302671),(47,1288108110657085466),(48,34230704124765228720330415447747256352),(49,215421214094086426220741001247),(50,15772475506),(51,120410415300638),(52,34396999680336452249060130103597916192),(54,118208171581593),(55,1277980),(56,50175660682091009350762546),(58,10604216353),(59,126454441230369),(60,15503532174),(61,3691698164114307475834812584394784),(63,1384615),(64,11879669903),(65,3570003706795292972952197595070519),(66,11806479223652350337056),(68,11409891470),(70,4206118886174890352650),(71,9664471073),(72,15503769769),(73,62480003920862672815812206777862651959),(74,1058466322848145565),(75,10671562785),(76,1022419931562860686),(77,1040445325859037242),(79,14430101663),(81,1053962173465280671),(83,128658364293235),(84,1441962),(85,1058470171877425339),(86,8523359635189951357043),(89,1058466323385245810),(95,1022419932166848682),(96,12282314921),(97,113254932422687),(101,37781330205425513064038426),(103,86446866914381592246091807),(104,8671010159970490048597),(107,710642567847198789508945674266),(108,777500097263769103972054827067),(109,13892927633),(110,208915598712892),(113,127008090284208),(114,15571149015),(116,103916399624347),(117,842273747646103718),(118,13892976809),(120,1474737),(121,1753174),(122,14429937823),(127,129205972459662),(129,1053962173465051295),(130,824256050064777366),(131,12550856863),(132,1040445321497026649),(133,1892578),(134,14429708442),(135,113812004225144),(136,529884280459922632698105167897),(137,4605525868028555288095044640933761313489215538),(138,117661637238967),(139,1040449725315408022),(140,10588994101595125514272),(141,127006076756083),(142,1532077),(143,1441245343609454624),(144,777520042916010807289908232247),(145,127005673980063),(146,15503540383),(150,8375664074963968802930),(151,12986944725439192760337),(152,1892497),(156,12483526717),(158,53173886588880328869149864648606220318),(159,11812520087),(161,842273747042017394),(172,1695889),(174,510068776465049429567603081233),(176,118208171581585),(181,37783396411920546150146077),(195,12081004712),(204,113260301795358),(208,1040433780786118771),(218,1695895),(219,102814941585438),(220,126457662865432),(221,8597025012095827361942),(226,7600878292668978028559),(227,12550774955),(229,12987543773460409483296),(230,129205166882958),(231,15704342561),(244,124258908258418),(263,1450157),(264,15705358456),(270,4612122915974116999197),(271,842273746773524594),(273,102265185058849),(278,100617462112370),(279,102816485367922),(280,3579439765654531617179110517549393493321203744),(282,842273197286178931),(290,102816485294234),(292,581888338956221946707763789855),(294,299610809352780439751368302624),(296,35560540592837951690526592687690473498),(297,37783211994024354503131168),(305,93702598165047054264844328),(312,12987052816778589241376),(323,1067466924429287566),(328,170161290366645055612344402610657182367776),(329,15503999191),(331,103916265455784),(332,12987052816778924843040),(335,8633913962000344662043),(356,940939013525403961419945697309),(363,6368961373795884011951493940174897),(371,309521584070576445756839034909),(383,14228750536),(386,849264650346164774728439889952),(393,281777395940179522902717084389051325669398),(405,12349530271),(407,15791448868271919063071),(409,986402131404865678),(414,101716906524814),(419,12175328513094859710474),(424,26297162157928485549760538),(426,13892976806),(430,15705358432),(439,309514329630138468605683499040),(441,299607786041985620508739362830),(442,2454458790730544387276827103854623),(452,711652310518538270),(458,309514329630174497402702463008),(469,102815948292238),(471,109412145684622),(478,129206509478058),(488,118211795902578),(489,120410819158130),(496,247616118444883924500303011850),(506,12214255649),(507,1017933376915914866),(509,121510733349021),(511,977391082450165909),(512,15705161852),(516,222653386473482),(517,224852409729034),(521,118211392749710),(523,10604380193),(538,134155586650226),(546,134154512908402),(547,14020088512500852293692),(548,8634062633025789968498),(563,15705333875),(573,53497365842395795596451862),(575,113810125045910),(578,1747451636638908488),(580,963220717485135060304172531784),(587,8634098661821265633394),(588,15705358563),(589,15436898419),(590,134705409843314),(596,1769969634775760968),(597,14228791503),(598,842273747646120104),(614,299613227610234533879222730786),(640,128656753508535),(642,11437733493362508881970),(650,8080516178031825715357),(658,9664659489),(659,299616248522722925113529073690),(664,777500097263769101223275757627),(667,126457662898204),(669,8338914727845095194738),(679,1010265462141132823407404638240),(686,106390084357094681826557981),(693,981870486714253360),(695,309520072249075010235386822685),(702,15705161792),(704,3547451),(705,1187983),(707,14430126223),(708,3481873),(710,460559638075388343017011601440),(711,309521584070432314625576140826),(717,11437526309087280939033),(718,51509653890049997393332488773183012898),(720,3383583),(724,3514655),(725,3547423),(730,846779545558401138),(737,10551929453568162258958),(747,3547447),(748,3383611),(759,3547457),(760,128658297241686),(762,15385102504420222361626),(764,215511393419342),(770,3187019),(773,842273747041992818),(781,15705161848),(785,10551929453568162258970),(798,16443408573),(799,11585374999400195514394),(808,13023964332520536506428),(812,309521584070535900715809177632),(814,120410483581133),(816,15436726336),(824,1892559),(834,109413957820530),(842,128657491869786),(846,126457663111222),(853,106393515834328600525152288),(856,106389936675052952448819232),(865,15939040835254534996024),(876,1040451924875460722),(882,120410952818802),(890,128658296979510),(924,128656685604951),(928,127008761061542),(933,19647073926779507122053142),(936,128656686366774),(953,11806461178467179749408),(1046,127008090284185),(1054,3449209),(1058,14497276047),(1059,15705161824),(1064,36574286124865180886564896),(1067,4464580488031405129753),(1068,1053962173465280654),(1069,2892091),(1078,4612122915974116933661),(1087,12215058489),(1089,10671562897),(1095,871575682010008341325995057232),(1111,3514721),(1117,3383643),(1122,29319845686888028321480733),(1126,3383607),(1128,36574286084320138514333728),(1131,126458468614234),(1132,2810167),(1144,3416445),(1145,6442917943),(1146,12214599737),(1163,126457662914590),(1164,128656686170142),(1167,31738066224962816346259490),(1173,14631010397),(1175,87421711761553),(1179,3383667),(1181,986375740105891990),(1184,1053962723422486682),(1185,37783211921949166198521888),(1186,37783211921949165929889821),(1195,86869271273502),(1197,13651153631026661179442),(1199,83567246254135),(1200,11437499272096421175334),(1201,10201727009),(1205,113810192195734),(1211,819742001720664094),(1214,11585073225236054728730),(1215,13893181582),(1216,1441943),(1219,1396207697464320022),(1262,12765709902292852490266),(1267,113810192195738),(1275,85770296361021),(1290,15705358460),(1300,127005942538418),(1327,128656686399546),(1328,113810125070489),(1334,972895731106177177),(1344,127008761233591),(1345,1058472916629209118),(1349,11806479192865622130720),(1351,102816753819818),(1361,129207314809039),(1373,648584323549241423),(1384,106393072887286448926679072),(1385,981871586695684126),(1388,927820696397815889),(1410,1040418382992457758),(1412,11437499272096421175318),(1417,128655344058510),(1423,129207784317098),(1425,94911671576630870917136428),(1429,113811266027679),(1441,8043600154838469697559),(1444,10671497359),(1447,128653061644312),(1457,113643491624268673533354039),(1459,1053962166686457949),(1460,10671595673),(1466,927825092632322126),(1467,837753100084912186),(1469,83571206004825),(1470,85769960824925),(1472,1450153),(1478,15436726368),(1479,15436726396),(1481,12987070831177367224352),(1482,128658297012282),(1483,128658296766492),(1484,128658297274458),(1489,15705358542),(1492,117660227149882),(1496,11812552870),(1499,1035914782559707169),(1500,128658296782878),(1501,15705358400),(1502,11812552846),(1503,126457663143994),(1506,6862837367098044964922),(1507,11806713413031996907552),(1509,1053968767111405629),(1513,15436726392),(1515,15772115115),(1523,13892837519),(1525,129205166981262),(1529,15503646887),(1531,11409866894),(1533,1450129),(1536,819738700904136727),(1542,11806974655895244832800),(1548,1695887),(1549,13892927654),(1554,102266795671609),(1560,309519768837001462063827255318),(1570,36574286124867380379582496),(1571,127005875388566),(1572,12618009843414642122777),(1576,1499303),(1585,100066161795102),(1586,96718677800160054364004384),(1591,711652308370792478),(1596,129758144512187),(1601,1053962173465026702),(1606,15571148998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1964213882d0711 0x97c39089770e46 0x1c8a039c7150e16 0x3ca03ec42f0cb2) (w 0x1c844bb807d00e6 0x1ce38a870b04be 0x1c8c4ab82c30105 0x10420b842f17f6)) (q (w 0x1c844bb871500e6 0x2c8a020c70b04be 0x16ec2df826302ee 0x10438440738812) (w 0x1df2007c00b001e 0xe741d187811546 0x2ddc2c6885108ca 0x1e0c0b086a116d2))) (q (q (w 0x10612f8c250f1e 0x3e43be892f1789 0x11941ce87811546 0x3cc5d48c4510a2) (w 0x30943c787830082 0x15bc373404184be 0x1e442a080410272 0x1e0c3c78779184a)) (q (w 0x2da4600404184be 0x156434085d71612 0x1ea40798541085e 0x21fa03ec25f002a) (w 0x1e9c12f807d16d2 0x1ea401e80f280fb 0x1e6c03e86e9002a 0x3c020800b0f4e)))) (q (q (q (w 0x20e07c810c80fb 0x81c10485d70b39 0x1cf4355815d0c76 0x22e5bd86bb1022) (w 0x214205dc0bb022d 0x2ec56c808b0a8a 0x22e14084af16f6 0x842f688af0d55)) (q (w 0x884041808b18ca 0x256a041c06d0502 0x24dc1b3802d07c2 0x8c4a1843f0bb2) (w 0xb0c2c786590bca 0x1fcc3ff8c650a82 0x1b404186d10e66 0x1b6140822102c2))) (q (q (w 0x2da403080950071 0xa04110842f0cb2 0x319411886588073 0x1b407980390ffe) (w 0x1ca01cc2810442 0x2c24016816d010e 0x179446685d912c2 0xe409c87730a4e)) (q (w 0x2c25784e10502 0x1f400780410442 0x1ac06286da8073 0x11c1d1815f0a9e) (w 0x1c435c81330816 0x8145fd80df010e 0x484016863f0312 0x17642c488af12c2))))) (q (q (q (q (w 0x17ac2f6809d119a 0x2a2c61887cd0bca 0x1cec110825f0042 0x18641382c3101a) (w 0x1860308b6912bd 0x4842468bfb1575 0x17b446685d9115e 0x8454587cd0bca)) (q (w 0x123442d82d680d7 0x344254406d918a 0x1f342fc805b00a2 0xe741d283a3074e) (w 0x257c44186b900da 0xb044138b7d00d6 0x20343fe80610dfe 0x1384020807d0072))) (q (q (w 0xe6007800b095e 0x258a013c0270f35 0x2c01c80970262 0x194005400f801e) (w 0x2364133400b801e 0x960128222801f 0x4dc04e89871625 0xe609d800b00ba)) (q (w 0x29a020c0551625 0x11ec5de405b8016 0x2c58981d50312 0x884466811280c3) (w 0x3122035cbe70502 0x1e0c36280a5001e 0x2ee41408020801f 0x2eec50a80010422)))) (q (q (q (w 0x860058ba3172a 0x23c5db88830da9 0xd745dd850902b6 0x860058021039e) (w 0xa044af88830a49 0x135401840398072 0x2d8c2178471096a 0x112c29d80f3049a)) (q (w 0x20f41ae80210932 0x179c47880dd0bd2 0x2ee4019813b18ca 0x84412f8ba30002) (w 0x28545dd8b950586 0x27c079406d8016 0x20540368b670532 0x31942f688af06ba))) (q (q (w 0x45dc80330276 0x2e545dd8a151746 0x142036c00b0422 0x11c419480310602) (w 0x9345b1842f073a 0x112c29d80f30396 0x20f41ae80210932 0x3742f688af0bd2)) (q (w 0x4ec63285e711e2 0x2e8c0008bb90066 0x2e54161821104be 0x14240058a151776) (w 0x57c5cb402180da 0x2e645c982c9009e 0x22bc03685090042 0x17b42ec88bb11e2)))))) (q (q (q (q (q (w 0xd7463285e50bce 0x8445dc80330276 0x2e545dd8a150002 0x15a010c00b1746) (w 0xb9c3cc80f308ca 0x1e6c0848067002a 0x15f43d487a70e16 0x84005825f0ef2)) (q (w 0x16c52f40578002 0xc4a02dc00b0042 0x9c414c86dd014a 0x1ac0798a610c5e) (w 0xa4c0348be70502 0x1ffc20088270e46 0xa4c010406988ce 0xf82035c00b08ce))) (q (q (w 0x256c01183670866 0xa7c2a084470cb2 0xa8c016801302da 0x24dc478896112fa) (w 0x17942f388cd0bb2 0x884000800b1516 0x29c30d40138586 0x1ac07980130502)) (q (w 0x4010800b00d2 0x1c2a009c05b00ae 0xcc03a4027804e 0xb6005813b0802) (w 0xce20b81591231 0x4d42e880df0be9 0xb0c019803900ba 0x4ec0128027005a)))) (q (q (q (w 0x4e000800b0026 0x2984363801b1625 0x22ec47882c90dd2 0x18bc31885d70b02) (w 0x1e640798b930c76 0x4240338be7002a 0x1ea43d3870b0f36 0x2c3bc87a30afa)) (q (w 0x297a00ac0010042 0x247a00dc00b013e 0x233419185e5010a 0x166c00788570e96) (w 0x2c4c030818903ae 0x1b1400d80f3014a 0x2f9c10e86e714c2 0x30943c187090136))) (q (q (w 0x1ca452f87910f1e 0x84257800b04be 0x82007c0150002 0x2c200801b8ce2) (w 0xc0460c8398804b 0xe741b083290062 0x24c247848b01e6 0x20f445787130ab6)) (q (w 0x17a42f68395119a 0x246454581090bca 0x318c39087170e2a 0x4010800b04be) (w 0x3c01282c30026 0xdfc1a34027802a 0x113c226802f09ca 0x29b424283b90c0a))))) (q (q (q (q (w 0x109c21b843b06c6 0x11945c9836f0ad2 0x37405886d90d2a 0x2d3c5ba402d8586) (w 0x362017c61b087a 0x122c34a853f08be 0xb4017839511a2 0x176445d88f1115e)) (q (w 0x31942f285e70bda 0x27c423861b0502 0xe04244402d8586 0xee4194840d090a) (w 0x22bc361853104e2 0x1a54252853f0bb2 0x117c182846f08e2 0x23442f285ed0bde))) (q (q (w 0xa04632824d072a 0x6c423861b0e72 0xb0c013802d01e6 0x2c00a800f004a) (w 0x3e0108013095e 0x3c019805d0081 0x2e00080210016 0x400585010e0d)) (q (w 0x7c0828c1a801f 0x5a009c0b918a2 0x2e409b40158016 0x4383401b80ba) (w 0x8600580170016 0xa44065803b0e25 0x10bc10281bf0e46 0x3cc00f8c1917ee)))) (q (q (q (w 0x841be804918a2 0x1c24385872109c2 0x438a80010e06 0x1340108013001e) (w 0x741fa400f8042 0xcf2007c00b001e 0x1741958275045a 0x14a009cc510172)) (q (w 0x4005870718a2 0x7e5458722803b 0x96000800f122d 0x68454184970525) (w 0x2c38380b7188e 0x4fc5e38722804f 0x66431d81a10bde 0xe8c01380f304e2))) (q (q (w 0x1c2c38487210e2a 0x7434c800f0e1e 0x2c000870717e6 0x7c3844027804a) (w 0xe24097401f8e16 0x7c2f688af0e2a 0x1c3c385802718de 0x400e8699001e)) (q (w 0x7609884168003 0x2e32000c001004a 0x7e49586610096 0x2e345c7803d0a6d) (w 0x24ec0798bbf17a6 0x54057800f0056 0x945b4801e804b 0x1504088401f801e))))))) (q (q (q (q (q (q (w 0x2f4c5c781b90586 0xac0078661177e 0x3e000801f002a 0x3c000811b0029) (w 0x2c00d83f4801f 0x2e007813b0002 0x400580130041 0x12005c29b0003)) (q (w 0x45eb834f1832 0x4e11a8000801f 0x200ac22f0001 0x2f5c000401b85a2) (w 0x8607d8000803f 0x2012c0fd0001 0x3dc00040278562 0xb615980008057))) (q (q (w 0x2017c2b50001 0x71c00040318572 0xe615680008067 0x201dc2af0001) (w 0x264000403d843e 0x12e05580008083 0x2026cbeb0001 0x2a3c00040578756)) (q (w 0x186256800080b7 0x2033c0b30001 0x2c0464069817e 0x1ae2da80008017) (w 0x2036c60b0001 0x31e400040718a2a 0x1d6606800080e7 0x203ec0e90001)))) (q (q (q (w 0x1a14000408381d6 0x21e0db8000810b 0x2045c0ff0001 0x41c000408d8376) (w 0x24e08a8000811f 0x2004c0090001 0x43c0004095848a 0x26608e8000812f)) (q (w 0x204dc0f50001 0x4b4000409f815a 0x29e0a18000814b 0x2055c1cd0001) (w 0x92400040ad819e 0x61978000815f 0x15e02b8089030d 0x24a044c33f0009))) (q (q (w 0x194450a40498092 0xe7422f848d0422 0xc641e7839908b2 0x2c65c080ec8127) (w 0x28545dd847300f5 0x61c00d806f0422 0xbfc04980f30162 0x30644bf83330692)) (q (w 0xbc15d801f0132 0x1ee00f835d1746 0x150423982811289 0x84450a8b971776) (w 0x2ce010835d0dea 0xbfa03dc01f00f6 0x3064255897f0cba 0x2de0f483d31746))))) (q (q (q (q (w 0x1ee00f849900f6 0x24c22c83fb1795 0xccc1a482ff079e 0x10bc2a083748127) (w 0x1bd41088a150502 0x2eec04980f31772 0x9c60c801f12fe 0x7c1ae8ba300f6)) (q (w 0x1ac0588ba28127 0x1ec01380390126 0x145c054407b803e 0x1ce03d849b00e6) (w 0xb7c3af86230e15 0x1e6a049c5ef0b56 0x1da438a88f5015e 0x3cc049863b15a2))) (q (q (w 0x1f41028bfb00ce 0xc415d80df0042 0x1fc5d84031805a 0x5600a80f1030e) (w 0x26400780730062 0x2cc009400f80f6 0x2da018c00f00f6 0x3c01880150932)) (q (w 0xa2007c09900f6 0x7c00ac4170b06 0x73c28480768053 0x9aa007c00f0052) (w 0xb5402d800918a2 0x2a41078061005a 0xa600f80c100e2 0xa45d18049001d)))) (q (q (q (w 0x320c1aa400f801e 0x306402b40299832 0x2d40224031812a 0x35c02f8412808b) (w 0x2114045842280af 0x37c02380aa80b7 0xda02fc1270256 0x20f42b1855708e2)) (q (w 0x17a416682cb11e2 0xa0403a80230bce 0x1fa43f887990a82 0x2aa01bc7670e62) (w 0xee406f84210722 0x18619f844d08a2 0xa1a033c01f0025 0x4a405480470632))) (q (q (w 0x3cc2d0806701be 0xa0403a80af0bca 0x182038c01f0f52 0x16ac45d805f013a) (w 0x10bc348868701e6 0x11941298563084e 0x1c43bb40618a82 0x13ec27e803700c2)) (q (w 0x7c04b849b09ee 0x27400c8b42806f 0x179407985a100be 0x1e641408075015e) (w 0x18600f83bd0ece 0x17c04e80a10069 0xa0403a85e50b42 0x2402b40358f52)))))) (q (q (q (q (q (w 0x37c04b803500af 0x1ea201ac01f0062 0x16843178b9304a2 0xd4079842f015a) (w 0x18401880df077a 0x3c00f8097006e 0xc406f8056806b 0x11c0444057803e)) (q (w 0x16ac45d812913ba 0x3cc14c863b0c5e 0xd43bb846500ae 0xdc01880df00c2) (w 0xd600f8097001e 0x22bc22786b11725 0x4f42f285ed1176 0xc406f8c630e16))) (q (q (w 0x1c1c3898ad30e46 0x3c00f8097006a 0x11ac23484cc8063 0x23c441e85630aae) (w 0x179c2f482cd0596 0x23d43cd80750046 0x126c27b854109fa 0x1f8c3ff87330fee)) (q (w 0x1b42011c01f012e 0x17c04e80a10032 0x2bc2f280f30b42 0x8c47a879b00ea) (w 0x1c543b4801f077a 0x105a00cc00f0062 0x6600f801901b6 0x16a011c49b0095)))) (q (q (q (w 0x17c5c9809d084e 0x17942f685a1115e 0x2f4c330828100ea 0x401f403191ae) (w 0x2b42d085a90c5e 0x1a745c7803101e6 0x2e340078019122e 0x600f80150032)) (q (w 0x5636b8509009d 0xa4040831910b1 0x306c46685048033 0x47c01685e50436) (w 0x17c415d80190502 0x2eec1408c451286 0x2e6450a854108ca 0x11400a40198422))) (q (q (w 0x844217843d0be2 0xb841028028802b 0x2e645c9863b0bde 0x28545dd80150502) (w 0x1bd4000800f0422 0x105c000835d0002 0x60008ba302b2 0x126c02580158092)) (q (w 0x29c0804029801e 0x3c00f802900da 0x545d140018002 0x9403340018002) (w 0x560da847e801f 0xa65d18001004a 0x2caa007c001001e 0x126c00f8023163e))))) (q (q (q (q (w 0x8c00c80168047 0x8c1ae8001001e 0x8c5d18001001e 0x28a00cc001001e) (w 0x2e8c016cbe7075e 0x3c01180190276 0x174055400f8002 0x401280290033)) (q (w 0x24ac228856a8047 0x2f9c00f8005067e 0x10bc447862f1176 0x37c011809b01e6) (w 0x6405482050056 0x7c004896b012e 0x2f9c0458051073a 0x18a422840258002))) (q (q (w 0x27dc3cd82e30bde 0x1f8c47987ff1256 0x2f9c002833f004a 0xac06f80170046) (w 0x400c80a9040a 0x10bc4364005803e 0x2e3c3308bd30a6e 0x2a41028005171a)) (q (w 0x3cc00f80190056 0xfda002c0010136 0x4423f8499004e 0x1408180a30136) (w 0x2e8c000800f0046 0x279c5d14005800a 0x4002813b0032 0x5e004802c801f)))) (q (q (q (w 0x4dc00b80091745 0x3c01580591692 0x4002813b0046 0x2f9c00b81368013) (w 0x1409d8009171a 0x2e8a002c0010046 0x12402e8c51009a 0x10d2000c0050002)) (q (w 0x712002c0390c7a 0x2ec2004c1290c46 0x18bc2ae400f80aa 0x16843d486e90f36) (w 0x42a00bc5c306e6 0x6600f800108ce 0x142c06140138026 0x73c20b808702b2))) (q (q (w 0x9633880008047 0x2c2be887f00c5 0x1c1a880d301c2 0x147464683010022) (w 0x7c00b80470082 0x9640b3875100de 0x61c14b80a50472 0xbc15d89190066)) (q (w 0x15402980f3003e 0x1e40068090800f 0x2c003861a8017 0x11241dc83d3000a) (w 0x7c01280011282 0xbfa002c013005e 0x144428d804306f6 0x154072805309b6)))))))) (q (q (q (q (w 0x6c12d844507a2 0x61a003c0330002 0xc00380178016 0x4c01780330002) (w 0x211a001c01f06ae 0x15f43a8861b049a 0x6c00b40079256 0x1400180f3000e)) (q (w 0x7c000802f0576 0x1aa001c0250066 0x1600080390016 0x7c00280230005) (w 0x3c400740038026 0xe0008003012a 0x1b94072851d0081 0x1ce40b540058216))) (q (q (w 0x186c2be8401108e 0x1407980078ea2 0x7c001802100de 0x160008019004a) (w 0x1b0c2d581290331 0x161c24e825d04ee 0x10421383ff008e 0x134c26d851d01c6)) (q (w 0x42c00580e5030e 0x9c01d803301be 0x64012801f0006 0x1400181010002) (w 0x211c39c81188017 0x2600486950802 0x24582850b0e1d 0xc06f805500a6)))) (q (q (q (w 0x400c8025003e 0x7400580f3000a 0x147464640038002 0x1545fb800d000b) (w 0xe00180010152 0x132c54080110119 0x2fcc00f803308ce 0x1d02004c0010006)) (q (w 0x20c1078a2900d2 0xc5f980091762 0x144c040098002 0x2fcc004803d010a) (w 0x48a001c0010006 0x404f818102f6 0x5a002c0030136 0xc09280010066))) (q (q (w 0x5400340098002 0x5f4035801b00de 0x194004809b01e6 0x260018001000a) (w 0xac0378671000d 0x3cc00280650012 0x23c001809b0002 0x6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h67 h95 h97 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4141,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3644⟩,⟨(R u1 Z411 1),Z1401,(R (R Z2381 u112 112) u126 126),Z3864⟩,⟨(R (R Z666 u69 69) u73 73),Z1746,Z2773,(R Z3960 u126 126)⟩,⟨(R u82 Z910 82),(R u55 Z1964 55),Z3339,Z4055⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4161 u126 126),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1248,(R Z2220 u123 123),Z3733⟩,⟨Z518,Z1464,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z723,(R u34 Z1800 34),(R u128 (R u120 Z2905 120) 128),(R Z3979 u124 124)⟩,⟨(R u67 Z963 67),Z2016,Z3460,(R Z4073 u96 96)⟩⟩,⟨⟨Z288,(R u18 Z1299 18),Z2253,Z3773⟩,⟨Z565,Z1503,Z2623,(R Z3922 u23 23)⟩,⟨Z781,Z1854,Z2966,(R Z4018 u23 23)⟩,⟨Z1032,Z2076,Z3525,(R Z4105 u112 112)⟩⟩,⟨⟨(R u67 Z345 67),Z1344,Z2330,Z3824⟩,⟨Z620,(R (R Z1631 u31 31) u64 64),Z2700,Z3941⟩,⟨Z805,(R u34 Z1916 34),Z3197,Z4036⟩,⟨(R u18 Z1088 18),(R u34 Z2122 34),Z3596,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4147,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1199,Z2174,Z3672⟩,⟨(R u1 Z420 1),Z1407,(R (R Z2456 u47 47) u64 64),Z3874⟩,⟨Z674,(R Z1769 u3 3),(R u63 (R u55 Z2817 55) 63),Z3965⟩,⟨Z917,(R u55 Z1977 55),Z3395,Z4059⟩⟩,⟨⟨(R u1 Z206 1),Z1260,Z2224,Z3741⟩,⟨Z525,(R Z1472 u61 61),(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨(R u18 Z981 18),(R u120 Z2040 120),Z3465,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨Z302,(R u18 Z1308 18),(R (R Z2275 u112 112) u124 124),Z3795⟩,⟨Z581,Z1510,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z785,Z1880,Z2978,(R Z4023 u23 23)⟩,⟨Z1053,Z2086,Z3559,Z4109⟩⟩,⟨⟨Z377,(R (R Z1367 u31 31) u59 59),Z2335,Z3835⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),Z2706,(R Z3946 u96 96)⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1923 34),(R (R Z3201 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3616,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z4151 u126 126),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1214,(R (R Z2195 u47 47) u59 59),Z3703⟩,⟨(R u1 Z426 1),Z1414,Z2488,Z3879⟩,⟨Z698,Z1780,(R u128 (R u120 Z2896 120) 128),Z3970⟩,⟨(R u67 Z949 67),Z1997,Z3432,(R Z4064 u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2230,Z3759⟩,⟨Z545,Z1490,(R u55 Z2595 55),Z3911⟩,⟨Z752,(R u34 Z1815 34),Z2946,Z3997⟩,⟨(R u82 Z997 82),(R u120 Z2047 120),Z3491,(R Z4085 u112 112)⟩⟩,⟨⟨(R u67 Z331 67),(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3810⟩,⟨Z609,Z1532,(R (R Z2646 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z791,(R (R Z1900 u69 69) u97 97),(R (R Z3017 u124 124) u126 126),(R Z4027 u23 23)⟩,⟨(R Z1071 u81 81),Z2093,Z3574,Z4114⟩⟩,⟨⟨Z396,(R Z1391 u123 123),Z2343,Z3848⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),Z2736,Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3321,Z4045⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3620,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4156 u124 124),Z159,Z159⟩,(R u120 Z1227 120),Z2205,Z3718⟩,⟨Z497,(R (R Z1446 u96 96) u124 124),(R (R Z2537 u81 81) u97 97),Z3897⟩,⟨Z713,(R u67 Z1790 67),(R u120 Z2901 120),Z3974⟩,⟨(R u67 Z953 67),(R (R Z2009 u111 111) u119 119),Z3445,(R Z4069 u96 96)⟩⟩,⟨⟨Z262,Z1288,Z2239,Z3763⟩,⟨(R u67 Z555 67),(R (R Z1499 u95 95) u125 125),Z2604,(R Z3916 u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨(R u82 Z1009 82),Z2064,Z3498,(R Z4099 u124 124)⟩⟩,⟨⟨Z335,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3818⟩,⟨Z615,Z1618,(R Z2670 u56 56),Z3937⟩,⟨Z795,Z1905,(R (R Z3094 u59 59) u64 64),(R (R Z4032 u23 23) u124 124)⟩,⟨(R u18 Z1077 18),(R (R Z2114 u73 73) u97 97),Z3589,Z4118⟩⟩,⟨⟨Z402,Z1395,Z2364,Z3859⟩,⟨Z648,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3327,(R Z4050 u96 96)⟩,⟨(R Z1176 u95 95),(R u98 Z2152 98),Z3637,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4142,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3651⟩,⟨(R u1 Z414 1),Z1403,Z2446,Z3866⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,(R Z2776 u56 56),Z3961⟩,⟨(R u82 Z912 82),(R u55 Z1968 55),Z3341,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4165 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1251,(R (R Z2221 u111 111) u123 123),Z3735⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z724,(R u34 Z1802 34),(R u120 (R Z2908 u119 119) 120),(R Z3980 u126 126)⟩,⟨Z970,Z2020,Z3462,(R Z4074 u96 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u18 Z1302 18),Z2258,Z3774⟩,⟨Z571,Z1504,Z2624,Z3923⟩,⟨Z782,Z1861,Z2968,(R (R Z4019 u23 23) u96 96)⟩,⟨Z1043,Z2077,Z3546,Z4106⟩⟩,⟨⟨Z346,(R (R Z1363 u31 31) u59 59),Z2331,Z3825⟩,⟨Z621,(R Z1632 u64 64),(R u55 Z2701 55),(R Z3943 u23 23)⟩,⟨Z808,(R u34 Z1917 34),(R (R Z3198 u61 61) u64 64),Z4038⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3613,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4148,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1205 u23 23) u56 56),Z2179,Z3675⟩,⟨(R u1 Z421 1),Z1411,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z690,Z1777,(R u63 (R u55 Z2820 55) 63),(R Z3966 u96 96)⟩,⟨Z926,(R Z1980 u47 47),Z3399,Z4060⟩⟩,⟨⟨(R u1 Z207 1),Z1262,Z2226,Z3745⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1812 34),(R (R Z2934 u59 59) u61 61),(R Z3987 u96 96)⟩,⟨(R u18 Z983 18),Z2041,Z3467,Z4079⟩⟩,⟨⟨Z309,(R u82 Z1316 82),Z2276,Z3799⟩,⟨Z587,Z1513,(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z786,Z1881,Z2989,(R Z4024 u23 23)⟩,⟨Z1058,Z2088,Z3560,Z4111⟩⟩,⟨⟨Z378,(R Z1388 u95 95),Z2337,Z3837⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),Z2710,Z3947⟩,⟨(R (R Z829 u96 96) u112 112),Z1929,Z3317,Z4042⟩,⟨(R u82 Z1107 82),(R u34 Z2132 34),Z3617,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4152 u126 126),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u120 Z1215 120),(R (R Z2196 u47 47) u59 59),Z3704⟩,⟨Z459,Z1423,Z2511,Z3881⟩,⟨Z700,(R u67 Z1781 67),(R u120 Z2898 120),Z3971⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z3434,(R Z4065 u96 96)⟩⟩,⟨⟨Z249,(R (R Z1282 u73 73) u81 81),Z2231,Z3760⟩,⟨(R u67 Z546 67),(R (R Z1495 u95 95) u125 125),Z2598,Z3912⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1826 98),Z2947,(R Z3999 u112 112)⟩,⟨(R u82 Z998 82),(R u120 Z2053 120),Z3493,Z4091⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3813⟩,⟨Z612,Z1534,Z2647,Z3933⟩,⟨Z792,(R (R Z1901 u69 69) u97 97),Z3087,(R Z4028 u23 23)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2096,Z3575,(R Z4115 u112 112)⟩⟩,⟨⟨Z399,(R (R Z1392 u95 95) u123 123),Z2345,Z3849⟩,⟨Z637,(R u98 Z1735 98),Z2745,(R Z3952 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),Z3323,Z4047⟩,⟨Z1156,(R u98 Z2145 98),Z3632,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z4157 u126 126),(R u67 Z172 67),(R u67 Z172 67)⟩,Z1235,(R (R Z2217 u111 111) u123 123),Z3719⟩,⟨Z498,Z1447,(R (R Z2538 u81 81) u97 97),Z3898⟩,⟨Z719,(R u67 Z1791 67),(R u128 (R u120 Z2902 120) 128),Z3975⟩,⟨(R u67 Z960 67),(R (R Z2010 u111 111) u119 119),Z3452,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z263,(R u18 Z1290 18),Z2240,Z3764⟩,⟨(R u67 Z556 67),Z1500,(R u55 Z2606 55),(R Z3917 u126 126)⟩,⟨Z777,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),(R Z4013 u124 124)⟩,⟨(R u82 Z1011 82),Z2065,Z3505,(R Z4101 u126 126)⟩⟩,⟨⟨Z336,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3820⟩,⟨Z616,(R (R Z1628 u31 31) u64 64),(R u120 Z2679 120),(R Z3938 u124 124)⟩,⟨Z796,(R u34 Z1906 34),(R (R Z3096 u59 59) u64 64),(R (R Z4033 u23 23) u126 126)⟩,⟨(R u18 Z1081 18),(R (R Z2115 u73 73) u97 97),Z3591,Z4119⟩⟩,⟨⟨Z403,Z1398,(R (R Z2376 u112 112) u126 126),Z3860⟩,⟨Z654,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u82 Z906 82),Z1955,Z3328,Z4051⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3639,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4143,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1182,Z2166,Z3661⟩,⟨(R u1 Z415 1),Z1404,Z2450,Z3868⟩,⟨(R (R Z670 u69 69) u73 73),Z1754,(R u120 Z2782 120),(R Z3963 u23 23)⟩,⟨(R u82 Z914 82),(R u55 Z1970 55),Z3372,Z4057⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4166 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1256,(R (R Z2222 u111 111) u123 123),Z3737⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z735,(R u34 Z1803 34),Z2912,(R Z3981 u23 23)⟩,⟨(R u18 Z971 18),Z2026,Z3463,(R Z4076 u96 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1303 18),(R (R Z2270 u112 112) u124 124),Z3793⟩,⟨Z574,Z1507,Z2630,Z3924⟩,⟨Z783,Z1867,Z2969,(R Z4020 u23 23)⟩,⟨(R Z1046 u23 23),Z2080,Z3553,Z4107⟩⟩,⟨⟨Z353,(R (R Z1364 u31 31) u59 59),Z2332,Z3830⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R u55 Z2703 55),Z3944⟩,⟨Z814,(R u34 Z1918 34),(R (R Z3199 u61 61) u64 64),Z4039⟩,⟨(R u18 Z1093 18),(R u34 Z2126 34),Z3614,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4149 u124 124),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1211,(R (R Z2191 u47 47) u59 59),Z3688⟩,⟨(R u1 Z423 1),Z1412,(R (R Z2459 u47 47) u64 64),Z3876⟩,⟨Z694,Z1778,(R u63 (R u55 Z2823 55) 63),Z3967⟩,⟨(R (R Z940 u3 3) u23 23),Z1985,Z3412,Z4062⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2228,Z3756⟩,⟨(R u67 Z543 67),Z1478,(R u98 (R u82 Z2587 82) 98),(R Z3909 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),Z3993⟩,⟨(R u18 Z984 18),(R u120 Z2043 120),Z3488,Z4081⟩⟩,⟨⟨Z315,(R u82 Z1319 82),(R (R Z2297 u47 47) u61 61),Z3800⟩,⟨Z588,Z1515,(R Z2643 u119 119),Z3929⟩,⟨Z787,Z1886,Z2990,(R (R Z4025 u23 23) u112 112)⟩,⟨Z1064,Z2089,Z3561,(R Z4112 u124 124)⟩⟩,⟨⟨Z379,(R (R Z1389 u95 95) u123 123),Z2339,Z3840⟩,⟨Z632,(R u34 Z1719 34),(R Z2725 u61 61),Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3318,Z4043⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3618,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4153,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u120 Z1218 120),Z2198,Z3706⟩,⟨(R Z483 u2 2),Z1428,Z2513,Z3895⟩,⟨Z701,(R u67 Z1782 67),(R u128 (R u120 Z2899 120) 128),(R Z3972 u112 112)⟩,⟨(R u67 Z951 67),(R Z2006 u111 111),Z3437,(R Z4067 u96 96)⟩⟩,⟨⟨Z251,(R (R Z1285 u73 73) u81 81),Z2233,Z3761⟩,⟨(R u67 Z547 67),(R (R Z1496 u95 95) u125 125),(R u55 Z2600 55),Z3913⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1827 98),Z2958,Z4005⟩,⟨(R u82 Z1000 82),(R u120 Z2056 120),Z3495,Z4093⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1328 82),Z2320,Z3816⟩,⟨Z613,(R (R Z1552 u96 96) u126 126),Z2655,Z3934⟩,⟨Z793,(R (R Z1903 u69 69) u97 97),(R (R Z3092 u59 59) u64 64),(R Z4029 u23 23)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2102,Z3578,Z4116⟩⟩,⟨⟨Z400,(R (R Z1393 u95 95) u123 123),Z2351,Z3854⟩,⟨Z643,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨(R u18 Z886 18),(R u98 Z1942 98),Z3324,(R Z4048 u124 124)⟩,⟨Z1158,(R u98 Z2148 98),Z3633,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4159,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1236,(R Z2218 u111 111),Z3722⟩,⟨Z512,Z1453,(R (R Z2539 u81 81) u97 97),(R Z3900 u23 23)⟩,⟨Z720,(R u67 Z1792 67),(R u128 (R u120 Z2903 120) 128),Z3976⟩,⟨Z961,Z2011,Z3456,(R Z4071 u96 96)⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1293 18),Z2242,Z3765⟩,⟨Z557,Z1501,(R u55 Z2607 55),Z3918⟩,⟨Z778,Z1850,(R (R Z2964 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨Z1021,Z2067,Z3521,Z4103⟩⟩,⟨⟨(R u67 Z343 67),Z1337,(R (R Z2328 u111 111) u125 125),Z3821⟩,⟨Z617,(R (R Z1629 u31 31) u64 64),(R u120 Z2680 120),(R Z3939 u126 126)⟩,⟨Z797,(R u34 Z1910 34),Z3194,Z4034⟩,⟨(R u18 Z1082 18),Z2117,Z3593,Z4121⟩⟩,⟨⟨Z404,Z1399,(R (R Z2378 u112 112) u126 126),Z3861⟩,⟨Z660,(R u98 Z1742 98),Z2753,Z3958⟩,⟨(R u82 Z907 82),Z1958,Z3333,Z4053⟩,⟨(R Z1178 u119 119),(R u98 Z2157 98),Z3641,(R (R Z4139 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4144,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1196,Z2170,Z3670⟩,⟨(R u1 Z417 1),Z1406,Z2453,Z3873⟩,⟨Z671,Z1763,(R u120 Z2783 120),Z3964⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u55 Z1974 55),Z3385,Z4058⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4167 u124 124) u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1259,Z2223,Z3739⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1810 34),Z2922,Z3983⟩,⟨(R u18 Z974 18),Z2029,Z3464,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R (R Z2274 u112 112) u124 124),Z3794⟩,⟨Z575,Z1509,Z2636,(R Z3925 u96 96)⟩,⟨Z784,Z1875,Z2977,(R Z4022 u23 23)⟩,⟨Z1051,Z2083,Z3555,Z4108⟩⟩,⟨⟨Z363,(R (R Z1366 u31 31) u59 59),Z2333,Z3833⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R u55 Z2704 55),Z3945⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1922 34),(R (R Z3200 u61 61) u64 64),Z4040⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3615,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4150 u124 124),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u120 Z1212 120),(R (R Z2193 u47 47) u59 59),Z3697⟩,⟨(R u1 Z424 1),Z1413,(R (R Z2460 u47 47) u64 64),Z3878⟩,⟨Z695,(R u67 Z1779 67),(R (R u55 (R Z2829 u23 23) 55) u56 56),Z3969⟩,⟨Z948,Z1988,Z3417,(R Z4063 u124 124)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2229,Z3758⟩,⟨Z544,Z1481,Z2594,Z3910⟩,⟨Z751,(R u34 Z1814 34),(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨(R u18 Z985 18),Z2044,Z3489,Z4083⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3801⟩,⟨Z590,Z1516,(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z790,Z1892,Z3001,(R Z4026 u23 23)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2091,Z3572,(R Z4113 u126 126)⟩⟩,⟨⟨Z395,(R (R Z1390 u95 95) u123 123),Z2341,Z3841⟩,⟨Z633,(R u34 Z1723 34),Z2732,Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z3319,Z4044⟩,⟨(R u82 Z1113 82),(R u34 Z2135 34),Z3619,(R Z4131 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4155,Z158,Z158⟩,(R u120 Z1224 120),Z2200,Z3716⟩,⟨(R Z484 u2 2),(R (R Z1442 u96 96) u124 124),Z2525,Z3896⟩,⟨Z704,Z1789,(R u128 (R u120 Z2900 120) 128),Z3973⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z3439,(R Z4068 u96 96)⟩⟩,⟨⟨Z261,(R (R Z1286 u73 73) u81 81),Z2235,Z3762⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R u55 Z2601 55),Z3915⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4007⟩,⟨(R u82 Z1007 82),(R Z2059 u112 112),Z3496,Z4097⟩⟩,⟨⟨Z334,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨Z614,Z1617,Z2656,Z3935⟩,⟨Z794,(R (R Z1904 u69 69) u97 97),(R (R Z3093 u59 59) u64 64),(R Z4031 u23 23)⟩,⟨Z1076,(R (R Z2112 u73 73) u97 97),Z3579,Z4117⟩⟩,⟨⟨Z401,Z1394,Z2362,Z3858⟩,⟨Z647,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u18 Z890 18),(R u98 Z1944 98),Z3325,(R Z4049 u126 126)⟩,⟨Z1161,(R u98 Z2151 98),Z3635,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4160 u124 124),Z184,Z184⟩,Z1247,(R (R Z2219 u111 111) u123 123),Z3724⟩,⟨Z513,Z1455,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z722,Z1799,(R u120 Z2904 120),Z3978⟩,⟨(R u67 Z962 67),Z2013,Z3458,(R Z4072 u96 96)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),Z2243,Z3769⟩,⟨(R u67 Z558 67),Z1502,(R u55 Z2613 55),Z3919⟩,⟨Z780,Z1852,Z2965,(R Z4017 u23 23)⟩,⟨Z1023,Z2070,Z3524,Z4104⟩⟩,⟨⟨(R u67 Z344 67),Z1341,Z2329,Z3823⟩,⟨Z618,(R (R Z1630 u31 31) u64 64),(R Z2697 u124 124),Z3940⟩,⟨Z804,(R u34 Z1911 34),Z3196,(R Z4035 u96 96)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3595,(R Z4122 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z1400,(R (R Z2379 u112 112) u126 126),Z3863⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2762,(R Z3959 u124 124)⟩,⟨(R u82 Z909 82),(R u55 Z1961 55),Z3337,Z4054⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3642,(R (R Z4140 u112 112) u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
