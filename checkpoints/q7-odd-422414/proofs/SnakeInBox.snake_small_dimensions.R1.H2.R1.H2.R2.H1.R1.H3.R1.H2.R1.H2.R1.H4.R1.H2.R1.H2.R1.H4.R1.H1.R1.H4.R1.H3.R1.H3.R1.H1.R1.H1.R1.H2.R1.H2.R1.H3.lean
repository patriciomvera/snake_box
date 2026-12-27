import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1486052 : Store4 := (node (node (node (node (node (lf 1204359) (lf 138554908754132) (lf 1204359) (lf 1204359)) (node (lf 6509813777) (lf 100066027552796) (lf 6509813777) (lf 6509813777)) (lf 16711622839) (lf 136904298930329)) (node (node (lf 85771571798154) (lf 139104060407996) (lf 85771571798154) (lf 85771571798154)) (node (lf 12282290311) (lf 123155906297886) (lf 12282290311) (lf 12282290311)) (lf 138551351550108) (lf 1761439)) (node (node (lf 12013756563) (lf 3375473) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 119858445107246) (lf 3154468903) (lf 3154468903)) (lf 12953551024) (lf 127558852591782)) (node (node (lf 87421711769747) (lf 83572547584016) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 138554371817676))) (node (node (node (lf 1597587) (lf 1693419988130136120) (lf 1597587) (lf 1597587)) (node (lf 4362313745) (lf 119857237147676) (lf 4362313745) (lf 4362313745)) (lf 103916399648939) (lf 68725718605853)) (node (node (lf 96216999387271) (lf 3195173) (lf 96216999387271) (lf 96216999387271)) (node (lf 127005875298439) (lf 131951999451166) (lf 127005875298439) (lf 127005875298439)) (lf 532511) (lf 1585320401323098192)) (node (node (lf 87421443301511) (lf 3424627) (lf 87421443301511) (lf 87421443301511)) (node (lf 96768768688270) (lf 136351119769646) (lf 96768768688270) (lf 96768768688270)) (lf 11953940565911115726914) (lf 16712016103)) (node (node (lf 102815008776331) (lf 105562780467216) (lf 102815008776331) (lf 102815008776331)) (node (lf 1499191) (lf 15034138720) (lf 1499191) (lf 1499191)) (lf 62128917192783) (lf 1657386792527724592))) (node (node (node (lf 10134610055) (lf 136905573990584) (lf 10134610055) (lf 10134610055)) (node (lf 6509764625) (lf 95668115193886) (lf 6509764625) (lf 6509764625)) (lf 103366643826858) (lf 9298154428528259072156)) (node (node (lf 96217938911367) (lf 3359055) (lf 96217938911367) (lf 96217938911367)) (node (lf 1515697) (lf 11677319203) (lf 1515697) (lf 1515697)) (lf 450607) (lf 128658297348290)) (node (node (lf 118209782145171) (lf 3424633) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446929) (lf 13087719478) (lf 62126769446929) (lf 62126769446929)) (lf 1630279) (lf 129207784521898)) (node (node (lf 2080612377) (lf 86871619387416) (lf 2080612377) (lf 2080612377)) (node (lf 100617260679318) (lf 131956428636256) (lf 100617260679318) (lf 100617260679318)) (lf 133605092909203) (lf 134156727894194))) (node (node (node (lf 10403045515) (lf 1711436585662906428) (lf 10403045515) (lf 10403045515)) (node (lf 1315106070263595042) (lf 13087522846) (lf 1315106070263595042) (lf 1315106070263595042)) (lf 1548349) (lf 1843359)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 11677491246) (lf 1400875) (lf 1400875)) (lf 4362543153) (lf 1612345848116297798)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 106114751783057) (lf 105565599039546) (lf 106114751783057) (lf 106114751783057)) (lf 1663051) (lf 68727060930637)) (node (node (lf 2080579601) (lf 14362542104) (lf 2080579601) (lf 2080579601)) (lf 12953526455) (lf 14564368533) (lf 68727597867123)))) (node (node (node (node (lf 1597575) (lf 138555110105300) (lf 1597575) (lf 1597575)) (node (lf 6510092319) (lf 105563585773596) (lf 6510092319) (lf 6510092319)) (lf 12953526425) (lf 1558296054712582170)) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 15503646887) (lf 10604027934) (lf 15503646887) (lf 15503646887)) (lf 532539) (lf 1695903)) (node (node (lf 116558702747794) (lf 3408241) (lf 116558702747794) (lf 116558702747794)) (node (lf 97318524510351) (lf 123156980039726) (lf 97318524510351) (lf 97318524510351)) (lf 12953518256) (lf 1908841)) (node (node (lf 102815008792731) (lf 86871082516496) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816619585683) (lf 1753283) (lf 102816619585683) (lf 102816619585683)) (lf 1504246261309063182) (lf 138554573168844))) (node (node (node (lf 106662426919046) (lf 1693419987324829752) (lf 106662426919046) (lf 106662426919046)) (node (lf 6509797393) (lf 123155772080156) (lf 6509797393) (lf 6509797393)) (lf 103916399648923) (lf 68725987057693)) (node (node (lf 96217938927759) (lf 3326245) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450151) (lf 133051511095326) (lf 1450151) (lf 1450151)) (lf 483383) (lf 123709823844560)) (node (node (lf 100615985504407) (lf 3473779) (lf 100615985504407) (lf 100615985504407)) (node (lf 96768768655502) (lf 138550143057966) (lf 96768768655502) (lf 96768768655502)) (lf 1679561) (lf 1630362445917470762)) (node (node (lf 120409073868939) (lf 13087408144) (lf 120409073868939) (lf 120409073868939)) (node (lf 101167352135846) (lf 123159932829786) (lf 101167352135846) (lf 101167352135846)) (lf 62127843434513) (lf 132506990739632))) (node (node (node (lf 11208351879) (lf 136904768684216) (lf 11208351879) (lf 11208351879)) (node (lf 6510092313) (lf 100066161770526) (lf 6510092313) (lf 6510092313)) (lf 103366643826842) (lf 1843419)) (node (node (lf 113811198697607) (lf 3359067) (lf 113811198697607) (lf 113811198697607)) (node (lf 1450121) (lf 100067235512366) (lf 1450121) (lf 1450121)) (lf 450591) (lf 133056343859394)) (node (node (lf 118209782145159) (lf 3449251) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953460911) (lf 14362787894) (lf 12953460911) (lf 12953460911)) (lf 127008023109831) (lf 1941613)) (node (node (lf 2080612369) (lf 95667712540696) (lf 2080612369) (lf 2080612369)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (lf 133605361344659) (lf 134156727763122))) (node (node (node (lf 13624270987) (lf 1711436585126035516) (lf 13624270987) (lf 13624270987)) (node (lf 10846928735012479320070) (lf 113260301500446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 106115557187741) (lf 1794263)) (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649227) (lf 13087653934) (lf 102816082649227) (lf 102816082649227)) (lf 106115490054320) (lf 1612345848116297766)) (node (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607919) (lf 14362820666) (lf 132504104607919) (lf 132504104607919)) (lf 58829979639883) (lf 68727060930605)) (node (node (lf 4362330137) (lf 123155503644696) (lf 4362330137) (lf 4362330137)) (lf 106115288719513) (lf 16443482325) (lf 68727597867093)))) (node (node (node (node (lf 1204363) (lf 1693419988130267224) (lf 1204363) (lf 1204363)) (node (lf 1946361873) (lf 13087506460) (lf 1946361873) (lf 1946361873)) (lf 16711688377) (lf 68725987057755)) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 100617059360903) (lf 126454441230366) (lf 100617059360903) (lf 100617059360903)) (lf 532535) (lf 1008926177661403294)) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (node (lf 792729753094504590) (lf 11677769774) (lf 792729753094504590) (lf 792729753094504590)) (lf 1630403) (lf 66528037642343)) (node (node (lf 102814874558603) (lf 95667175669776) (lf 102814874558603) (lf 102814874558603)) (node (lf 133603213631667) (lf 15033983072) (lf 133603213631667) (lf 133603213631667)) (lf 1504246261309030414) (lf 1974385))) (node (node (node (lf 4765048839) (lf 136905641238745) (lf 4765048839) (lf 4765048839)) (node (lf 6510092317) (lf 138548935098396) (lf 6510092317) (lf 6510092317)) (lf 103916399583387) (lf 9298167940976811344028)) (node (node (lf 96217938911371) (lf 3211559) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515687) (lf 136350046027806) (lf 1515687) (lf 1515687)) (lf 483375) (lf 1859683)) (node (node (lf 100615582834823) (lf 3375481) (lf 100615582834823) (lf 100615582834823)) (node (lf 96218677297294) (lf 102266795671606) (lf 96218677297294) (lf 96218677297294)) (lf 1745097) (lf 129758144512170)) (node (node (lf 990878240020267148) (lf 14362476560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101167352135830) (lf 138553095848026) (lf 101167352135830) (lf 101167352135830)) (lf 62128917192721) (lf 132506722107568))) (node (node (node (lf 11208417415) (lf 1711436585663037532) (lf 11208417415) (lf 11208417415)) (node (lf 6510092305) (lf 102265185058846) (lf 6510092305) (lf 6510092305)) (lf 103366643761306) (lf 1843415)) (node (node (lf 113811198828687) (lf 3440993) (lf 113811198828687) (lf 113811198828687)) (node (lf 1908913) (lf 102266258800686) (lf 1908913) (lf 1908913)) (lf 385055) (lf 133056612294850)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702673) (lf 123157516910646) (lf 11879702673) (lf 11879702673)) (lf 7896134315035445444742) (lf 68727060930667)) (node (node (lf 4362330141) (lf 100065759117336) (lf 4362330141) (lf 4362330141)) (lf 66524279136281) (lf 16443416787) (lf 133605831098546))) (node (node (node (lf 11476885643) (lf 139104597409980) (lf 11476885643) (lf 11476885643)) (node (lf 12282355879) (lf 14362591262) (lf 12282355879) (lf 12282355879)) (lf 139101174472891) (lf 1794207)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 113261375242286) (lf 129205167055019) (lf 129205167055019)) (lf 106115490054320) (lf 127558852821190)) (node (node (lf 972878684850667656) (lf 3473789) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953460881) (lf 13087801408) (lf 12953460881) (lf 12953460881)) (lf 15906480331) (lf 138554573168874)) (node (node (lf 6509813785) (lf 86871887822876) (lf 6509813785) (lf 6509813785)) (lf 136902151184567) (lf 66526963769369) (lf 68727597867061)))) (node (node (node (node (lf 1597579) (lf 1693419988130267192) (lf 1597579) (lf 1597579)) (node (lf 6509797401) (lf 14362574876) (lf 6509797401) (lf 6509797401)) (lf 1531963) (lf 53332555816989)) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 127005875364007) (lf 128653464518686) (lf 127005875364007) (lf 127005875364007)) (lf 532527) (lf 1843297)) (node (node (lf 100615582834835) (lf 3359091) (lf 100615582834835) (lf 100615582834835)) (node (lf 96768768688294) (lf 131953073193006) (lf 96768768688294) (lf 96768768688294)) (lf 1859779) (lf 66528037642313)) (node (node (lf 102815008776339) (lf 100065222246416) (lf 102815008776339) (lf 102815008776339)) (node (lf 133603213598867) (lf 123159127523406) (lf 133603213598867) (lf 133603213598867)) (lf 13893165199) (lf 1657386792527921200))) (node (node (node (lf 11208302727) (lf 136905574121656) (lf 11208302727) (lf 11208302727)) (node (lf 4362280977) (lf 10603487262) (lf 4362280977) (lf 4362280977)) (lf 102816351084699) (lf 9298167940976811278492)) (node (node (lf 113811198697611) (lf 3342661) (lf 113811198697611) (lf 113811198697611)) (node (lf 1908903) (lf 138549069316126) (lf 1908903) (lf 1908903)) (lf 483359) (lf 63229100089443)) (node (node (lf 118209782161559) (lf 3408249) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (lf 1745101) (lf 129758144315562)) (node (node (lf 87421510402190) (lf 123154966773776) (lf 87421510402190) (lf 87421510402190)) (node (lf 101167352037526) (lf 128657893703776) (lf 101167352037526) (lf 101167352037526)) (lf 123709085524113) (lf 1666395641519816754))) (node (node (node (lf 13355901063) (lf 1711436585663037500) (lf 13355901063) (lf 13355901063)) (node (lf 319523) (lf 105563719991326) (lf 319523) (lf 319523)) (lf 102816283967642) (lf 1843407)) (node (node (lf 7600770206283894702214) (lf 3473761) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1908921) (lf 105564793733166) (lf 1908921) (lf 1908921)) (lf 1581121) (lf 1892455)) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174686383) (lf 131953610063926) (lf 16174686383) (lf 16174686383)) (lf 14564270279) (lf 62129722712109)) (node (node (lf 6509813789) (lf 105563317338136) (lf 6509813789) (lf 6509813789)) (lf 66524816023605) (lf 16443449557) (lf 2007157))) (node (node (node (lf 13624369291) (lf 139104597278908) (lf 13624369291) (lf 13624369291)) (node (lf 11745419399) (lf 119857371365406) (lf 11745419399) (lf 11745419399)) (lf 139100906021021) (lf 1761487)) (node (node (lf 12013723795) (lf 3441003) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 14362722350) (lf 1433647) (lf 1433647)) (lf 12953551032) (lf 127558852821158)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 16174817457) (lf 14362869824) (lf 16174817457) (lf 16174817457)) (lf 15906513101) (lf 131957302051020)) (node (node (lf 4362330129) (lf 95667980976156) (lf 4362330129) (lf 4362330129)) (lf 12416639129) (lf 136904298930391) (lf 136355885498580)))))
set_option maxRecDepth 65536 in
private def p1486052 : Prog := (q (q (q (q (q (q (q (q (w 0xaca128c25304a1 0x81217ac127024a 0x89411d42f7838a 0xbe605e80cc8477) (w 0xbee02680a501dd 0xbf61678133052d 0xbfe041807f04dd 0x2a073c0e70015)) (q (w 0xb400542e385c6 0x95a180c2b305a2 0x37c0a14227844e 0xc1609582948607) (w 0x2a119c25f0465 0xb94005430785ba 0x524111822e85cb 0xd416141498456))) (q (q (w 0x4bc14b403585ce 0xb4400542238246 0x8be12d82588457 0xafa12cc0d30565) (w 0x494149425b81a6 0xb9e09882b685a3 0xc26170812505a9 0x8c2113c2270461)) (q (w 0x2d4109423184be 0xa4409782b48617 0x4d40968294861b 0x29c0e0430d861a) (w 0xc4605380cc861f 0xc4e14b81270521 0xc4c0948135056d 0xaee15d800a856f)))) (q (q (q (w 0xc4e15581af054d 0x11e02380e301d9 0x6d2112c2250489 0x916003801f039e) (w 0xa2c179818905d5 0xc5605881408517 0x92211ec25f0479 0x97c123424984a6)) (q (w 0x7ac0af81e0848f 0x91c120415f83da 0x7ae117824e83c3 0x9320f6c1f90559) (w 0x16a127c1ef048e 0x7b415740b38166 0x90e117824283db 0x9ba129c08704f9))) (q (q (w 0x32212fc2a100f2 0x24413643178156 0x86e0ea821a8633 0x26218dc0f9027d) (w 0x55c0aa41498292 0x6340a7818e82af 0x63e04a8264831b 0x332132c1a105a5)) (q (w 0x68415f4317862e 0xc7e0cf82be863b 0x9fa190c0dd0285 0x3fc077407780ee) (w 0x46c09f43238142 0xc9e09982b2864b 0x3ba194c1030285 0x4041094017802e))))) (q (q (q (q (w 0x68409982908203 0xadc08e830c8657 0x72405181be865b 0xcbe05a81428147) (w 0x44a193c3270521 0x3aa198c0630236 0x842199c0ed002a 0x51c0d9421181fa)) (q (w 0x10e01d80428367 0x55a0aac14502a9 0x25c04d4145828a 0x26e0268322812f) (w 0x26612a82290131 0x2a0abc2990015 0x9ac0054229850a 0x91600e824484ab))) (q (q (w 0x5d60f8817503e9 0x7d60f48243042d 0x8e2121c0fb04e5 0x40c09f422f845e) (w 0x9ae009800a8473 0x5260ed81d90291 0x9ca0ecc1d50429 0x7e40ec41db8206)) (q (w 0x85608e811483b3 0x4f2142c0e501d5 0x38c078432381fa 0x4060e48100866b) (w 0x8620a9c1530379 0xc7c15e41bd83f2 0x7e60a781de8393 0x83c10cc1770401)))) (q (q (q (w 0x4ac07c82b2863f 0x72215ac11b056a 0x7ec0a481e902d2 0x82c10481c703fa) (w 0x8dc11a822504a2 0x52615882b9058a 0x4cc03e82430565 0x68c0b482bc838f)) (q (w 0x46c0ce830c82d3 0x6140c582c104fe 0xc3408d80768393 0xb0c18e813f0522) (w 0x5240b481a880ef 0x41416481c70522 0x3ce0798141019e 0xad413f808703b5))) (q (q (w 0x72418a40f381e6 0xaca079c2c701e6 0x5f413980fb0656 0x3cc08282c9057e) (w 0x1de16182cb00ee 0x32a079c09504cd 0x6cc0e841498052 0x1a4033822a82d3)) (q (w 0x71e06e83288353 0x10608a80410221 0x85a0e4c0a701dd 0x5740e841db83d6) (w 0xb9c167415d839a 0x4c414941eb85ea 0x50c0904135826a 0x204134406d80da)))))) (q (q (q (q (q (w 0x7320fdc2e1052e 0xa4a0aec15d03c6 0x6413541e3860a 0xb320fec0c9018e) (w 0xc9a097c133025e 0x4bc0f14135826a 0x45402081fc83c7 0xbf409482d08413)) (q (w 0x8d604a82a08417 0x88410e817b03fd 0x886127820682f7 0x7540e281db040d) (w 0x7c40ba820283b7 0x40c07f820a82eb 0x80e018830683e3 0x40c103c1a105bd))) (q (q (w 0xb4101423783e2 0x2c405680c68407 0x32c01580f28487 0x7c417a80b1015a) (w 0x3ce07f8237024a 0x3fc079819905a9 0x3ce11b812503e2 0x3fe0c281870519)) (q (w 0x3240c2c10d0281 0xac0168254830f 0x29407842378062 0x80c092830081e3) (w 0x8a2101c0bf0062 0x62c176424f810a 0xafa07fc0ff0512 0x4d40d082d30262)))) (q (q (q (w 0x4c406982de8263 0x50416f42518342 0x32c00a806f021a 0x9440d080310192) (w 0x50a086c1250262 0x9a6081825181a6 0x50a135c16103bd 0x434132425984b2)) (q (w 0x9d40f88258821b 0x82c09880bf04e7 0x7c4128427f821a 0x82c13f813304e2) (w 0x82a086c131021a 0x9c406981f10286 0x9ca0f8c20b0262 0x2fc10581f10266))) (q (q (w 0x22413341f18262 0x3cc12c82cf0056 0x8aa12cc131017e 0x1bc02280c90176) (w 0x96612c81a90262 0xee08b803b0165 0x2fc0618301008a 0x2ce0d480f30262)) (q (w 0x8ac05d80ab0199 0x964059806f008a 0x4c414081a904ea 0xc5a059c1f1021a) (w 0x6a609880cd8176 0xc1a12cc08b05c9 0x99e09881a904a2 0x9ce033804500dd))))) (q (q (q (q (w 0x962133c0f304ce 0x8a401682370332 0xea12cc131005a 0x50c16f403b8186) (w 0x19c0d080450076 0x4c4079826704b2 0x99e0d0827884b3 0x5ac10d822702c5)) (q (w 0x49412c82668437 0x2ce08681f10166 0x34c03680ad0195 0x44c08e8021031a) (w 0x6640ce8039007e 0x86002806700de 0x46c09880d30281 0x9d409282770073))) (q (q (w 0x494169406d8166 0x11401d814305be 0x18c03680f30342 0x4ea01dc1310166) (w 0xec10180d30236 0x1b407980b30262 0xec192820a8077 0xee03680f30166)) (q (w 0x2c128812505b9 0x1bc0d480490456 0xec0f8806304e6 0x4c4059806d01e6) (w 0xc2404982de8077 0xec0d0819900db 0x50406181148167 0xe601c80b2821b)))) (q (q (q (w 0xc4016824f046d 0xb601c803b0262 0x15c00a825b0195 0x2fc016806f0342) (w 0xb601d80590262 0x21c14081250505 0xb4018c1990612 0xb7a016c0390076)) (q (w 0x15e0d08265024a 0x7f202cc13101a6 0x15c0168059030a 0x95202cc1310006) (w 0xec09880d9010a 0x16401c822900ae 0x8da059c02d00d2 0x8a40598187010a))) (q (q (w 0xb4034805700b2 0xb601d81310072 0x32c01cc0ad0285 0x36401040598262) (w 0xc4098802d00b2 0xcc403640218076 0x1bc0cc803f0042 0xb40d080670076)) (q (w 0x52c0a681908043 0x85406181408063 0x19c0864059823a 0x2ce07f828a80db) (w 0x9bc179815b0435 0x8c01a82ef05e2 0xd605b819902be 0xc6401a819905d5))))))) (q (q (q (q (q (q (w 0xac0d0803b017e 0x674036811900b2 0x50c0168067017a 0x4c401080c300ae) (w 0xd40cc80b2806b 0x46c0338059033a 0x4c4016802100da 0xe4063402180ae)) (q (w 0x96c01080570262 0x15c0d08131017e 0xb5c09982a88043 0x840a0820a805b) (w 0xa04038803a806b 0x82c01a811b0266 0x4140a140398042 0x4073817480af))) (q (q (w 0xa9202cc0050012 0x57c01681db037e 0x90c05e82a7036a 0x3d415782ab03da) (w 0x2dc0568293055a 0x6fc0d681ca80cf 0x85c1528257047a 0x6aa036c1d503b6)) (q (w 0x5140d2816f0062 0x5c40b9803702aa 0x40e081f302ce 0x6c402c4031800a) (w 0xb403681f70062 0x2e405e82a702be 0xabc08d82430196 0x2b414982ad01ea)))) (q (q (q (w 0xe403380e7016e 0x464105811d00ae 0x4c401d8021006a 0x50c00480050002) (w 0xa72000c0210416 0x87a004c2a1032a 0x2016c21d04d6 0x84105813101a6)) (q (w 0x4c406980388003 0xa6a018c0210416 0x5b40b582a1032e 0x34c098403583d2) (w 0x52201bc0210416 0xa6405d800b013e 0xa4013800a8073 0xe614c80390192))) (q (q (w 0x46c13e808504c6 0x401880370282 0x4c401d80210416 0x8606a80388003) (w 0x4f201bc0af041d 0x2241314039823a 0x9c404982968077 0x19e048827080b3)) (q (w 0x78a036c1970541 0x216095810704ca 0x50a044c0fd0425 0x2ce069809f81f2) (w 0xc3205bc22f0375 0x8d413140b9863a 0x51c0da40c385fe 0xc6018812e8193))))) (q (q (q (q (w 0x3c2061c0c303f5 0x7140dc40d980a6 0x88c091820681cf 0x3c404f808481e3) (w 0xa840c9829e810b 0x3f6028829c81eb 0x25a07fc1070171 0x4b407f4097845a)) (q (w 0xcc017815681ff 0x21406980fe805f 0x27c000403381e2 0x216019829501b6) (w 0x36c0a180f90061 0x27c09a4031810a 0x85a018c0df0062 0x2160ea81af016e))) (q (q (w 0x79a05bc09d018d 0x6bc0e281ef03c2 0x37e00081e281b7 0x98c0468321052d) (w 0x9c4079808b8116 0xbec0ab40f18542 0xc9414a40ff808e 0x82082c0f30066)) (q (w 0x41415b80c3000a 0x9f41388033052a 0x3fc06f400581e2 0x9c40798033052a) (w 0xc9415b4005800a 0x3cc078827d000a 0x16019829504e2 0xcc14a811b0281)))) (q (q (q (w 0x3741314021856e 0xa8412980210122 0x442002c2b7000a 0x5c0e0402181ca) (w 0x81415281c30152 0x35c15b401785ee 0x640ab40918062 0x38418981ee8187)) (q (w 0x7fc05180eb054a 0x53c0b0821f03ee 0xa1415580c903be 0x5a2051c033052a) (w 0x58c0a88159061e 0x2f417c802302ca 0x90411882470146 0x2d4067816b03d2))) (q (q (w 0x82c058809d050a 0x35c1548033052a 0xba011c1d3056e 0xa5405e82f90082) (w 0x5b403640f18066 0x28c125822503d2 0x33c011829b01e2 0xaa410580b1013a)) (q (w 0x8e0e982b701ae 0x64077801102ad 0x2f417c81150082 0xcc14a802303ba) (w 0x35c058820b013a 0x3f419a4019856e 0x8e01982950416 0x32c014808f04c5)))))) (q (q (q (q (q (w 0x2ec14b8157014a 0x9c415b8033052a 0xada014c20b01e6 0xa2036c20b013a) (w 0xa52011c06d0046 0x22014c0330002 0x442004c27102fa 0x7bc10b80e10232)) (q (w 0x8fc11e824904ae 0xa72047c1af0396 0x8c06340a381b2 0x3e415b80b1015a) (w 0x5ec0fc81fe8047 0x8c000402d805a 0x55a000c033052a 0x22a001c003000e))) (q (q (w 0xada003c27d0002 0x2d401c802383fa 0xc0008033052a 0x10408a80010426) (w 0xa7201cc033052a 0xe400382a102fe 0xe6029829c800f 0x4050805381de)) (q (w 0x44077408b8052 0x22c0ab40138026 0x1c020811500ca 0xea003c033052a) (w 0x60402a4041804e 0x35401d408b82fe 0x55c01dc041018a 0x47c13e811d052e)))) (q (q (q (w 0x27407580ef007e 0x40198295065a 0xa201fc0070052 0x27401f800100a6) (w 0x1e0148007065a 0xcc14a8285063d 0xfe00380290002 0x15407680e50431)) (q (w 0x83c002817f0302 0xa40008033052a 0x3941004041800e 0xfc04e804080ab) (w 0x154199403f8052 0xa5401f820f02ee 0x1c01480010066 0xadc05a8056807f))) (q (q (w 0x10405a80c48083 0xa40008013006e 0x31a01bc03f041a 0x2d4063404181ae) (w 0x22c0024055807e 0xa400080ef00aa 0x1601f80af006e 0x4002830b018d)) (q (w 0x23a01bc029013a 0xa9c0ea80850182 0xaac0d9811902ba 0x2d415282850646) (w 0xcc14a8101015e 0xa4400382af0002 0x8440fb80310552 0xdc15b80890386))))) (q (q (q (q (w 0x55a002c0050052 0x3f407640078072 0xa5400280e3006f 0x1601480010066) (w 0x408b803d01d9 0xcc14a802901c6 0x4600880c28073 0xadc01fc0ab0285)) (q (w 0x274000802901d6 0x4014805581d6 0x314013826280af 0x9f2042c0cf01a2) (w 0xa5410a82970076 0x1c014809d0066 0x27400080ef0072 0x15c085811f0052))) (q (q (w 0x482003c033052a 0xa9a01dc00104a2 0x7d40e981d5039e 0x6c013826302d6) (w 0xe4017829b010a 0x6c00981568037 0x401d811b052e 0x1c0f682af0232)) (q (w 0xaa400280e50556 0xa5401480570082 0x36a00dc0390066 0xa9406782a703aa) (w 0x6c18880c505f2 0x38415680410552 0xaac00381ed055e 0xa54014805701ca)))) (q (q (q (w 0xa404e80050066 0xadc000803e800f 0x62c0c480f48037 0x7bc1238257037a) (w 0xc4156815d035a 0xaac0f682af056e 0x6fa013c27d000a 0xa9400082b7065e)) (q (w 0x95c12381ef0626 0xa9c06481d5042e 0x7b4154801b004e 0xcb4018811b055e) (w 0x3941558007056e 0xcc14a805701c2 0x1e08c80050052 0xcc14a80d70411))) (q (q (w 0xc415b80070006 0x714154801b8072 0x442013c005055a 0xbe0198295000e) (w 0xee0038001027d 0x641314057852e 0xc0e681fd01aa 0xcc14a81150072)) (q (w 0x25a00cc2b7000e 0x39c0eb800d0132 0x3dc11d80db0376 0x7bc110824b0272) (w 0x49c00c82a70626 0xbc0708057026e 0x6cc013801b0552 0x3a4151828f036e)))))))) (q (q (q (q (q (q (w 0x841558005055a 0xcc14a8029000e 0xc4400881c8801b 0x4601c80290002) (w 0xa9400080a900a5 0xaba00dc029001a 0x9e0e981d502f6 0xadc00380010279)) (q (w 0xa740a9829a805f 0x60c0f3815b0386 0x95c12e8233044a 0xb4157818903b2) (w 0xa7c013802f019e 0x55c032806b04fa 0x45402f80110036 0xaac01c8005055a))) (q (q (w 0x324153800d054a 0xa5401480070042 0x102013c1e50066 0xa401882b7014e) (w 0x6c00f81568083 0x9c08a803903a2 0xcc14a80410552 0x6e00682a5000e)) (q (w 0x40268009002d 0xd413140098052 0x74c01780cf01ba 0x45400882b7048a) (w 0x6b40f7824b044a 0xa401082ab0036 0x104154811101c2 0xa54003800d054a)))) (q (q (q (w 0x2407740178066 0x93400b81570152 0x6c0d681ef048e 0x104154811101c2) (w 0xab4000800d054a 0x841558039000a 0xcc14a8029000e 0x6cc00c802c8013)) (q (w 0x79401d82b70022 0xaac00481ed022a 0xa400380050042 0x8a002c033052a) (w 0x1415480310122 0xe40018007022a 0x55a001c033052a 0x3ac0768015007a))) (q (q (w 0xcc14a801d021e 0x1600180290002 0xa5401480e30225 0x14a002c0050066) (w 0x40028157014a 0xa5415b80bb0052 0xa2002c0030066 0x1408482b70146)) (q (w 0x1e01982950006 0x424003803702ad 0x2ec0148001000a 0xcc14a8003056e) (w 0x4fc0848054800b 0x40148003000a 0x9ea000c033052a 0xba2001c2a100f6))))) (q (q (q (q (w 0x1e15080058342 0xa72000c1290001 0xb6a004c26d0102 0x184037400d8066) (w 0x66414e4011808a 0xaec0938306802b 0x16c0bc8042802f 0xccc077800f00ba)) (q (w 0x18c03482bb009a 0x940c7400f808e 0x3c0378013002e 0x3cc0f5804b008e) (w 0x4a409380b90522 0xada003c129000e 0x8e2003c007040e 0x2ac077400f8236))) (q (q (w 0x3ec02580138286 0x6940278012802f 0x1c098801701f6 0x71c00482e88027) (w 0x4c400b80130336 0x68c0044013800e 0x4c00381c7033e 0x1e009819f05d2)) (q (w 0x26041807d04ed 0x19a009c31904f1 0x1f413040178102 0xc8400bc01704c6) (w 0x69c05f800701f2 0x6e07c83028033 0x68407c83210025 0x69c05f80070032)))) (q (q (q (w 0x7606e809e8033 0x16200fc11d0635 0x14419a40098012 0x5c12f827a8043) (w 0x2400182e0802f 0x8e13480068007 0x3ba00ec01d002d 0x22012c09d0486)) (q (w 0x82c15b8025009e 0x2c04d8008804b 0x1b401080250176 0xadc01982d905ba) (w 0x2617082df0416 0x81c004819505bd 0x5417440018002 0x2e04680750013))) (q (q (w 0x9e404380710011 0x50c08d82870206 0x860cc80068013 0x502005c00b05bd) (w 0x2600680dd0012 0x664000400b8016 0x33417140258012 0xac03780110092)) (q (w 0x9e414e802100c6 0x9417480930106 0x3416f800b050e 0x8c16f40098012) (w 0x9b417480950026 0x3c006400b8012 0x66414e807f05be 0x36005800904da)))))) (q (q (w 0x3414380730029 0x36005800904da 0x3413c80790029 0x26005800904da) (w 0xe00b83210005 0x2da005c01905d1 0x14001400d81a6 0x3400380770032)) (q (w 0x7c09f81090036 0xfc075400381f2 0x2a001c0f90006 0xc05980b90342) (w 0xe0598007003a 0x22002c1a10011 0x406f8003032a 0xa)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1486052 : (runProg 5 (evenMask 217) (s1486052,get4 s1486052 0) p1486052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h16 h31 h43 h84 h86 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1486052 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3016 u90 90) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z786 16),Z3944,(R u16 Z786 16),(R u16 Z786 16)⟩,(R u84 Z1429 84),Z2268⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z3227 u125 125) u128 128),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u84 Z951 84),Z3972,(R u84 Z951 84),(R u84 Z951 84)⟩,(R (R Z1552 u86 86) u90 90),(R u127 (R u111 Z2427 111) 127)⟩,⟨⟨(R u65 Z449 65),Z3826,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u31 Z1140 31),Z4024,(R u31 Z1140 31),(R u31 Z1140 31)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z645,Z3895,Z645,Z645⟩,⟨Z1235,Z4070,Z1235,Z1235⟩,(R u98 Z1948 98),(R (R Z2804 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3094 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z791 16),Z3951,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1478,Z2339⟩,⟨⟨Z332,Z3489,Z332,Z332⟩,⟨Z963,Z3977,Z963,Z963⟩,(R u63 (R u31 Z1563 31) 63),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z543,Z3837,Z543,Z543⟩,⟨(R (R Z1179 u95 95) u119 119),Z4032,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u34 (R Z1729 u2 2) 34),(R u84 Z2682 84)⟩,⟨⟨Z658,Z3903,Z658,Z658⟩,⟨Z1341,(R Z4115 u43 43),Z1341,Z1341⟩,Z2019,(R (R Z2883 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3120 u123 123) u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u16 Z795 16),Z3963,(R u16 Z795 16),(R u16 Z795 16)⟩,(R (R Z1495 u95 95) u125 125),Z2380⟩,⟨⟨Z343,Z3680,Z343,Z343⟩,⟨(R u84 (R u82 Z1007 82) 84),Z3981,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,(R u63 (R u31 Z1571 31) 63),(R (R Z2537 u81 81) u114 114)⟩,⟨⟨Z554,Z3860,Z554,Z554⟩,⟨Z1202,Z4037,Z1202,Z1202⟩,Z1746,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u16 Z778 16),Z3919,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1393 u95 95) u123 123),Z4137,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2106,(R (R Z2960 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3200 u61 61) u64 64),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z3968,(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,Z1500,(R u127 (R u111 Z2418 111) 127)⟩,⟨⟨(R u65 Z434 65),Z3786,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1023,Z4020,Z1023,Z1023⟩,(R u31 Z1611 31),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨Z1216,Z4050,Z1216,Z1216⟩,Z1852,Z2767⟩,⟨⟨(R u16 Z782 16),(R Z3929 u43 43),(R u16 Z782 16),(R u16 Z782 16)⟩,(R u84 Z1425 84),(R u98 Z2158 98),Z2966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3017 u90 90) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z787 16),Z3946,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u84 Z1437 84),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z300,Z3328,Z300,Z300⟩,⟨(R u84 Z952 84),Z3973,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u63 (R u31 Z1557 31) 63),(R u127 (R u111 Z2428 111) 127)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3827,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1158,Z4025,Z1158,Z1158⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2647⟩,⟨⟨Z647,Z3897,Z647,Z647⟩,⟨Z1273,(R Z4082 u43 43),Z1273,Z1273⟩,(R (R Z1982 u47 47) u55 55),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z3096 u59 59) u64 64),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u16 Z792 16),Z3952,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1479,Z2345⟩,⟨⟨Z334,Z3496,Z334,Z334⟩,⟨(R u84 (R u82 Z997 82) 84),Z3978,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,(R u63 (R u31 Z1566 31) 63),(R (R Z2487 u80 80) u128 128)⟩,⟨⟨Z544,Z3839,Z544,Z544⟩,⟨(R (R Z1180 u95 95) u119 119),Z4033,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z664,Z3905,Z664,Z664⟩,⟨(R (R Z1389 u95 95) u123 123),Z4124,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z2021,(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3122 u123 123) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u16 Z796 16),Z3964,(R u16 Z796 16),(R u16 Z796 16)⟩,(R (R Z1496 u95 95) u125 125),(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨Z345,Z3733,Z345,Z345⟩,⟨(R u84 (R u82 Z1008 82) 84),Z4017,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,(R u63 (R u31 Z1572 31) 63),(R (R Z2538 u81 81) u114 114)⟩,⟨⟨Z558,Z3861,Z558,Z558⟩,⟨(R u84 Z1213 84),(R Z4039 u43 43),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1789,Z2753⟩,⟨⟨(R u16 Z779 16),Z3922,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1394,Z4140,Z1394,Z1394⟩,Z2109,(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3201 u61 61) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z938 u20 20),Z3969,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1529,(R u127 (R u111 Z2420 111) 127)⟩,⟨⟨(R u65 Z440 65),Z3789,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1063,Z4021,Z1063,Z1063⟩,(R (R Z1653 u80 80) u95 95),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R Z612 u80 80),Z3875,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1217,(R Z4054 u43 43),Z1217,Z1217⟩,Z1866,Z2768⟩,⟨⟨(R u16 Z783 16),Z3931,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1426,(R u98 Z2160 98),Z2977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3092 u59 59) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z788 16),Z3948,(R u16 Z788 16),(R u16 Z788 16)⟩,(R u84 Z1438 84),Z2332⟩,⟨⟨Z328,Z3335,Z328,Z328⟩,⟨Z960,Z3975,Z960,Z960⟩,(R u63 (R u31 Z1560 31) 63),(R u111 Z2430 111)⟩,⟨⟨Z539,Z3829,Z539,Z539⟩,⟨(R Z1176 u95 95),Z4026,(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u98 (R u65 Z1689 65) 98),Z2652⟩,⟨⟨Z652,Z3900,Z652,Z652⟩,⟨Z1274,Z4086,Z1274,Z1274⟩,(R (R Z1983 u47 47) u55 55),Z2859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3111,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u16 Z793 16),Z3960,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1481,Z2378⟩,⟨⟨Z340,Z3500,Z340,Z340⟩,⟨(R u84 (R u82 Z998 82) 84),Z3979,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R u63 (R u31 Z1568 31) 63),Z2488⟩,⟨⟨Z546,Z3858,Z546,Z546⟩,⟨(R (R Z1181 u95 95) u119 119),Z4034,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z719 u80 80),(R Z3907 u43 43),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1390 u95 95) u123 123),Z4132,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2031,(R (R Z2910 u119 119) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3198 u61 61) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z797 16),Z3965,(R u16 Z797 16),(R u16 Z797 16)⟩,(R (R Z1497 u95 95) u125 125),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨Z346,Z3760,Z346,Z346⟩,⟨(R u84 (R u82 Z1009 82) 84),Z4018,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,(R u63 (R u31 Z1573 31) 63),(R (R Z2539 u81 81) u114 114)⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨(R u84 Z1214 84),Z4041,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z1794,Z2755⟩,⟨⟨(R u16 Z780 16),Z3923,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1404,(R u98 Z2151 98),(R (R Z2964 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3225 u125 125) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z948 84),(R Z3970 u43 43),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1530,(R u127 (R u111 Z2424 111) 127)⟩,⟨⟨(R u65 Z443 65),Z3801,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1064,Z4022,Z1064,Z1064⟩,(R (R Z1654 u95 95) u128 128),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R Z616 u80 80),Z3877,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u84 Z1225 84),Z4066,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u98 Z1937 98),(R (R Z2801 u86 86) u114 114)⟩,⟨⟨(R u16 Z784 16),Z3940,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1427,Z2242,Z2978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3093 u59 59) u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z790 16),(R Z3950 u43 43),(R u16 Z790 16),(R u16 Z790 16)⟩,Z1447,Z2333⟩,⟨⟨Z329,Z3341,Z329,Z329⟩,⟨Z961,Z3976,Z961,Z961⟩,(R u63 (R u31 Z1562 31) 63),Z2435⟩,⟨⟨Z541,Z3833,Z541,Z541⟩,⟨(R (R Z1177 u95 95) u119 119),Z4030,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u98 (R u65 Z1695 65) 98),Z2664⟩,⟨⟨Z656,Z3901,Z656,Z656⟩,⟨Z1280,Z4105,Z1280,Z1280⟩,(R u111 Z2002 111),(R (R Z2881 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3119 u123 123) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u16 Z794 16),Z3961,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1490,Z2379⟩,⟨⟨Z342,Z3641,Z342,Z342⟩,⟨(R u84 (R u82 Z1000 82) 84),Z3980,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,(R u63 (R u31 Z1569 31) 63),Z2499⟩,⟨⟨Z548,Z3859,Z548,Z548⟩,⟨Z1182,Z4035,Z1182,Z1182⟩,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R (R Z771 u80 80) u95 95),Z3909,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R (R Z1392 u95 95) u123 123),Z4136,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2055,(R (R Z2934 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3199 u61 61) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z3966,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R (R Z1499 u95 95) u125 125),(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z348,Z3761,Z348,Z348⟩,⟨(R u84 (R u82 Z1011 82) 84),Z4019,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,Z1606,Z2594⟩,⟨⟨Z562,Z3873,Z562,Z562⟩,⟨(R u84 Z1215 84),Z4046,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u98 Z1827 98),Z2757⟩,⟨⟨(R u16 Z781 16),Z3925,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1407,(R u98 Z2157 98),Z2965⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3226 u125 125) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z949 84),Z3971,(R u84 Z949 84),(R u84 Z949 84)⟩,Z1536,(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨(R u65 Z446 65),Z3805,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1129,(R Z4023 u43 43),Z1129,Z1129⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,⟨(R u84 Z1226 84),(R Z4068 u43 43),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u98 Z1943 98),(R (R Z2802 u86 86) u114 114)⟩,⟨⟨(R u16 Z785 16),Z3943,(R u16 Z785 16),(R u16 Z785 16)⟩,(R u84 Z1428 84),Z2255,(R (R Z3015 u90 90) u114 114)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1486052 ok1486052)
