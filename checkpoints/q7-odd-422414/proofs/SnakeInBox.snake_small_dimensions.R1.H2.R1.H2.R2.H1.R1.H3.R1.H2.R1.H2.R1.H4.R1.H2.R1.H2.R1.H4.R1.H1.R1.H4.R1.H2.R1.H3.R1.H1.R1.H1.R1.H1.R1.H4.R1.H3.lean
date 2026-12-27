import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362722390) (lf 155655) (lf 155655)) (lf 319523) (lf 15906513101) (lf 7852679251)) (node (node (lf 87420906365063) (lf 128656685744206) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 7852466261) (lf 3522841)) (node (lf 100615582834823) (lf 66524279136281) (lf 12765561280206010400794) (lf 3539303)) (node (lf 121506572230797) (lf 1876169) (lf 15638257891) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 1876137) (lf 53331750412365) (lf 16712114419)) (node (node (lf 7674566190327676371080) (lf 128657491050586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 1540279456911376406) (lf 3326259)) (node (lf 84628054252200188107210772) (lf 106115288604825) (lf 15101305051) (lf 3252619)) (node (lf 720663361889681550) (lf 127008023044231) (lf 128108608430249) (lf 133051376877596))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427527) (lf 132506252353741) (lf 136905574121688)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3293509)) (node (lf 32437673631771) (lf 12953542829) (lf 53332555800609) (lf 11678122000)) (node (lf 18143888220177) (lf 15638143177) (lf 15772246187) (lf 131951999451166))) (node (node (node (lf 24740957921293) (lf 136352327729216) (lf 24740957921293) (lf 24740957921293)) (lf 8560118009301034123400) (lf 102158438020455122562727954) (lf 3162371)) (node (lf 47830836387863) (lf 1396146674501730326) (lf 123709622493337) (lf 3539287)) (node (lf 102815008776331) (lf 1581121) (lf 1089997568963535010) (lf 86871619387416)) (node (lf 106113677910161) (lf 129207314768011) (lf 1925327) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 1876142) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 113810124972175) (lf 119861129461846) (lf 113810124972175) (lf 113810124972175)) (lf 792729753094504590) (lf 14832804051) (lf 3473695)) (node (lf 118208171532435) (lf 106115288719541) (lf 120960977617098) (lf 3309933)) (node (lf 14832345229) (lf 125358554317000) (lf 15504007335) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 128655075131446) (lf 13355901063) (lf 13355901063)) (lf 1026919682631073954) (lf 62127843434513) (lf 16443662517)) (node (node (lf 7674638256168252833928) (lf 15033213024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 118761685926086) (lf 3522871)) (node (lf 119307817394327) (lf 7084382990303170461848) (lf 14832853197) (lf 3473785)) (node (lf 87421510402190) (lf 5436416071) (lf 136904835670185) (lf 11678236702))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 1384489) (lf 123709085524113) (lf 942187)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622771) (lf 53332287234073) (lf 3359055)) (node (lf 50031738740763) (lf 1532085) (lf 1585320401054597152) (lf 9664225296)) (node (lf 53328528777233) (lf 1663051) (lf 16175177963) (lf 1425571))) (node (node (node (lf 774704907479523466) (lf 15033172035) (lf 774704907479523466) (lf 774704907479523466)) (lf 129205167055019) (lf 120410819158163) (lf 3260675)) (node (lf 47830836371475) (lf 100617327796375) (lf 136904298930329) (lf 3440993)) (node (lf 120409073868939) (lf 1441187618644951072) (lf 893029) (lf 102264782405656)) (node (lf 106113677893785) (lf 1053962173263995018) (lf 1695919) (lf 15704809578)))) (node (node (node (node (lf 89070240874630) (lf 16241770610) (lf 89070240874630) (lf 89070240874630)) (lf 434217) (lf 1504246261309063238) (lf 134156727763122)) (node (node (lf 113810124955783) (lf 128657222615126) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446929) (lf 14564368533) (lf 3260709)) (node (lf 118209782210711) (lf 106115288719513) (lf 1810525) (lf 3441009)) (node (lf 10551681742394114621454) (lf 47834057990151) (lf 66528037642343) (lf 113260167282716))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 10847144904496058220550) (lf 53331750363153) (lf 2039929)) (node (node (lf 3422773267) (lf 131956428636256) (lf 3422773267) (lf 3422773267)) (lf 102816619602099) (lf 118211594469526) (lf 3440961)) (node (lf 7969714099905612644488) (lf 9150449853405299277976) (lf 123709890928797) (lf 3219847)) (node (lf 35736342749213) (lf 7047159881) (lf 7315742819) (lf 10603749406))) (node (node (node (lf 11476787339) (lf 119859653066816) (lf 11476787339) (lf 11476787339)) (lf 12416524455) (lf 8855378520966094717072) (lf 876603)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 1515701) (lf 119311441764505) (lf 3539279)) (node (lf 120407194837147) (lf 12953493661) (lf 123709823844512) (lf 123154966773776)) (node (lf 53330676293657) (lf 50033081278475) (lf 16175177933) (lf 12483584058))) (node (node (node (lf 43431850270731) (lf 16107044931) (lf 43431850270731) (lf 43431850270731)) (lf 8633913990596238000266) (lf 133605361344659) (lf 3350935)) (node (lf 47832447049751) (lf 101167352037526) (lf 9150562459341049888920) (lf 3539297)) (node (lf 1286173) (lf 581699) (lf 1941733) (lf 117657945423896)) (node (lf 123708011454621) (lf 7315497035) (lf 1657386792527921200) (lf 16241680498)))) (node (node (node (node (lf 4764852231) (lf 12214362166) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 14027448523) (lf 66528306159701)) (node (node (lf 114908697059469) (lf 123159932829786) (lf 114908697059469) (lf 114908697059469)) (lf 106114751783081) (lf 48934106587207) (lf 3309863)) (node (lf 7896026202252887867526) (lf 136901614297241) (lf 53332555767837) (lf 3539313)) (node (lf 1288046537603203086) (lf 118210990497927) (lf 108807456308923179341512744) (lf 15369207836))) (node (node (node (lf 110511187370119) (lf 119859250413626) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 123709085573321) (lf 1693419988130136120)) (node (node (lf 12013707411) (lf 15704342629) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 53332287348809) (lf 3547567)) (node (lf 7969822190145161560200) (lf 12550824091) (lf 14832803997) (lf 83572547584016)) (node (lf 53328528793625) (lf 13490512009) (lf 15906726091) (lf 123155906297886))) (node (node (node (lf 13624500363) (lf 126456722931776) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 47834460741651) (lf 2007277)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 2007221) (lf 136903762043081) (lf 3359063)) (node (lf 120407060603019) (lf 1581213) (lf 1859683) (lf 131951059927056)) (node (lf 123705863954589) (lf 129207314784459) (lf 1974503) (lf 13825761358))) (node (node (node (lf 43432789794823) (lf 119860592590926) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 5973385299) (lf 3547567)) (node (lf 118207768879251) (lf 66524279136309) (lf 6241869899) (lf 3359079)) (node (lf 10805813403) (lf 696397) (lf 1612345848116297798) (lf 126454038577176)) (node (lf 123708011454609) (lf 14832738507) (lf 132507057856721) (lf 12483674170))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631157850) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 14027432077) (lf 7852679219)) (node (node (lf 96216999387271) (lf 131955220676686) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 7852499029) (lf 3391773)) (node (lf 118207768879239) (lf 66524816023605) (lf 121510733439179) (lf 3342697)) (node (lf 14832378013) (lf 1745101) (lf 128108608643239) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 12214640694) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 53331750412361) (lf 136905641320661)) (node (node (lf 7674638247921714299016) (lf 131956025983066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 1540278906820018198) (lf 3359031)) (node (lf 84628054252200188107210760) (lf 136902151184553) (lf 123709890977949) (lf 3375481)) (node (lf 87971601793174) (lf 963883583378350214) (lf 136905372803273) (lf 136349911810076))) (node (node (node (lf 900812294115631238) (lf 128655343566906) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875298439) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3342661)) (node (lf 50029859676187) (lf 12953542813) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 35736342732825) (lf 14564270217) (lf 1062978719843958954) (lf 133051511095326))) (node (node (node (lf 86321394720907) (lf 13825065027) (lf 86321394720907) (lf 86321394720907)) (lf 102816082665643) (lf 120410953392339) (lf 3187075)) (node (lf 47830433718279) (lf 1396146124410372118) (lf 136903762026649) (lf 3539291)) (node (lf 120407194820747) (lf 35737953509409) (lf 1089999767986790562) (lf 10939990040)) (node (lf 123705863954577) (lf 1053962173398221003) (lf 1925295) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 15436464230) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 1695823) (lf 133605898215603)) (node (node (lf 96217938911371) (lf 123159664394326) (lf 96217938911371) (lf 96217938911371)) (lf 1450033) (lf 16443416787) (lf 3490079)) (node (lf 118209782145171) (lf 101717107974297) (lf 120960977617050) (lf 3342701)) (node (lf 8117288054694580748428) (lf 1630279) (lf 127008828350631) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 62128917192781) (lf 16712114389)) (node (node (lf 1204243) (lf 15369764960) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 972895731106496662) (lf 3350935)) (node (lf 119309428007063) (lf 9150449853405433594024) (lf 121510733389981) (lf 3506553)) (node (lf 1318945) (lf 7047028807) (lf 9150666052579048063176) (lf 100066161770526))) (node (node (node (lf 5033287691) (lf 12885450816) (lf 5033287691) (lf 5033287691)) (lf 3825606697) (lf 132505178546321) (lf 942171)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 1482931) (lf 66526963769369) (lf 3440975)) (node (lf 87421711769747) (lf 12550774941) (lf 12986944727638820388896) (lf 113259361976336)) (node (lf 53330676293661) (lf 50033081294923) (lf 132507057873101) (lf 12214255651))) (node (node (node (lf 918828891648401546) (lf 1876035) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167022219) (lf 133605361377491) (lf 3285391)) (node (lf 47832446984211) (lf 828762948696850582) (lf 136903761928345) (lf 3473761)) (node (lf 6862900449933387776138) (lf 12953526449) (lf 958565) (lf 105563317338136)) (node (lf 123705863938201) (lf 1053962173398212746) (lf 1080992568866095278) (lf 16107044899)))) (node (node (node (node (lf 1105927) (lf 16644423800) (lf 1105927) (lf 1105927)) (lf 434221) (lf 1504246261309063182) (lf 1099011914909499570)) (node (node (lf 113811198828687) (lf 131955757547606) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783085) (lf 16443482325) (lf 3326245)) (node (lf 118209782145159) (lf 136902151184567) (lf 53332555817045) (lf 3457393)) (node (lf 1288047087694594070) (lf 56630151012359) (lf 62129454243913) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 12482797626) (lf 92918464454791) (lf 92918464454791)) (lf 100617059377319) (lf 62128917192721) (lf 66527500640313)) (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 133602945179827) (lf 1777753) (lf 3473729)) (node (lf 7969822190145161576596) (lf 1531963) (lf 15101305037) (lf 3244411)) (node (lf 53328528793629) (lf 14027399367) (lf 7315742795) (lf 113260301500446))) (node (node (node (lf 13624270987) (lf 123158187999296) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 1728595) (lf 745531)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 123709622509769) (lf 3162451)) (node (lf 102814874558611) (lf 1581237) (lf 123709823778976) (lf 15369109520)) (node (lf 53330676293649) (lf 99740291233316286277107722) (lf 15906480301) (lf 12885426211))) (node (node (node (lf 17043571204103) (lf 16241279043) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 981902380739747986) (lf 3449251)) (node (lf 47832446984199) (lf 100617260679318) (lf 9150593986187708924056) (lf 3162467)) (node (lf 10477894764999764770828) (lf 614467) (lf 2007269) (lf 119856968712216)) (node (lf 106113677861009) (lf 6241787981) (lf 1657386792527724592) (lf 16643981347)))) (node (node (node (node (lf 4765048839) (lf 113261912113206) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 14027448519) (lf 66528306159669)) (node (node (lf 97316511015049) (lf 14630559834) (lf 97316511015049) (lf 97316511015049)) (lf 97318524493969) (lf 48934106488855) (lf 3326247)) (node (lf 7896026205551422750854) (lf 106115288703129) (lf 53332555702301) (lf 3178869)) (node (lf 88521357615255) (lf 127007083520135) (lf 136905372803303) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774343) (lf 114912858284177) (lf 1693419987324829752)) (node (node (lf 14161191059) (lf 15705350250) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 66526963769431) (lf 3178821)) (node (lf 1269787) (lf 12550758555) (lf 14832738461) (lf 85771570872336)) (node (lf 35736342749201) (lf 14564335817) (lf 130307900334283) (lf 15369224222))) (node (node (node (lf 7453250302387237781643) (lf 128655746220096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 63228026216531) (lf 2007261)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 119311441666201) (lf 3424599)) (node (lf 120409073885339) (lf 1482909) (lf 106994141370980030466244642) (lf 133050571571216)) (node (lf 88521357598865) (lf 120410282221707) (lf 1974479) (lf 14362632278))) (node (node (node (lf 87420906365067) (lf 123159127523406) (lf 87420906365067) (lf 87420906365067)) (lf 1417357) (lf 6241820755) (lf 3178761)) (node (lf 87421443301511) (lf 35737953558553) (lf 6241869851) (lf 3424615)) (node (lf 121506840682651) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 128653061865496)) (node (lf 7084274890716363292816) (lf 15906480331) (lf 132507057660081) (lf 12886327360))))) (node (node (node (node (node (lf 1138823) (lf 15033811040) (lf 1138823) (lf 1138823)) (lf 811043) (lf 15906611405) (lf 7718199347)) (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 96218744414351) (lf 7852433429) (lf 3359007)) (node (lf 118209782161559) (lf 66524816023593) (lf 121510733439131) (lf 3178861)) (node (lf 121506572181645) (lf 1876173) (lf 15638257831) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 15369420854) (lf 13355835527) (lf 13355835527)) (lf 1876141) (lf 62128917192783) (lf 136905641320629)) (node (node (lf 7674638256168252850316) (lf 133055537627226) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 119311441748167) (lf 3424567)) (node (lf 119307280507029) (lf 136902151184537) (lf 14832853205) (lf 3424633)) (node (lf 87971601793166) (lf 1035941177416278150) (lf 136905372803241) (lf 10603487262))) (node (node (node (lf 900812294652502150) (lf 131953878499386) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486285992611741450374) (lf 132505178579089) (lf 136905573990584)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 53332287332377) (lf 3293515)) (node (lf 32437673615379) (lf 1581243) (lf 1585320401323098144) (lf 102264245534736)) (node (lf 53328528777241) (lf 15638012041) (lf 1941613) (lf 136350046027806))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 133605092925651) (lf 3195139)) (node (lf 47832447000599) (lf 101717107957927) (lf 136904298930377) (lf 3318163)) (node (lf 120409073901723) (lf 175926222979104) (lf 827491) (lf 11678187544)) (node (lf 123708011454623) (lf 981897982156300426) (lf 1892559) (lf 15436374118)))) (node (node (node (node (lf 1335435) (lf 15704899690) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 44535523139655) (lf 134156727894226)) (node (node (lf 113810124955787) (lf 15369683030) (lf 113810124955787) (lf 113810124955787)) (lf 62126769446957) (lf 14832836821) (lf 3522847)) (node (lf 100615985488007) (lf 136901614297269) (lf 120960977551514) (lf 3285391)) (node (lf 1302559) (lf 47834058006599) (lf 1044962122311188646) (lf 105563585773596))) (node (node (node (lf 7305658333200028598407) (lf 133053121708086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540137479) (lf 53331750395921) (lf 16712114357)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (lf 63225610002451) (lf 118761685926038) (lf 3375425)) (node (lf 119309428072601) (lf 9150449853405433594008) (lf 14832853149) (lf 3539321)) (node (lf 18144022470681) (lf 4899528713) (lf 8855486620552901755048) (lf 102265185058846))) (node (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 132506252353681) (lf 942139)) (node (node (lf 29139004497941) (lf 133056342933606) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 123709622509781) (lf 3457359)) (node (lf 87421711769739) (lf 1532077) (lf 123709890961617) (lf 117657408552976)) (node (lf 35736342700049) (lf 58829174317131) (lf 15906726093) (lf 12215148598))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 6862972516324592599178) (lf 120410953375891) (lf 3293443)) (node (lf 30238650327047) (lf 101167352135846) (lf 9150593986187843240136) (lf 3490145)) (node (lf 8043492070650799079562) (lf 12953526433) (lf 1876195) (lf 10201096216)) (node (lf 106113677893777) (lf 1679437) (lf 1974385) (lf 16107462768)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370633250) (lf 1504246261309030414) (lf 133605831098546)) (node (node (lf 7600842263877932630150) (lf 133055269191766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 97318524526737) (lf 14832803989) (lf 3162407)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 53332555817037) (lf 3482023)) (node (lf 1288047087694594062) (lf 118211393167559) (lf 62129454243881) (lf 119857237147676))) (node (node (node (lf 110510650499207) (lf 113262180548666) (lf 110510650499207) (lf 110510650499207)) (lf 96218610196615) (lf 123709085573325) (lf 1693419988130267224)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 53332287348821) (lf 3506497)) (node (lf 7969822186296669536392) (lf 3959840795) (lf 123709890863261) (lf 3416479)) (node (lf 18144022437905) (lf 14564270279) (lf 7181459531) (lf 117658348077086))) (node (node (node (lf 11476885643) (lf 12885729344) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 50033618231379) (lf 1702423338423107642)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 136904298930391) (lf 3277139)) (node (lf 120407060603027) (lf 12953428125) (lf 123709555343520) (lf 126453501706256)) (node (lf 88521357631641) (lf 120410416455883) (lf 8855504637150434525356) (lf 12886237248))) (node (node (node (lf 43432789811215) (lf 16643981379) (lf 43432789811215) (lf 43432789811215)) (lf 1417387) (lf 1089988771796639890) (lf 3482023)) (node (lf 87421443301523) (lf 1515577) (lf 1794139) (lf 3309923)) (node (lf 10478164982626875818004) (lf 680003) (lf 1892455) (lf 123155503644696)) (node (lf 123705863905425) (lf 7315628109) (lf 1657386792259289136) (lf 16644333688)))) (node (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 936862535504150670) (lf 66528305913909)) (node (node (lf 114908697059465) (lf 15369715802) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849705) (lf 1540279456911474758) (lf 3277107)) (node (lf 1253401) (lf 136902151184565) (lf 123709890978005) (lf 3309941)) (node (lf 88521357582479) (lf 127008023109831) (lf 136904835915977) (lf 128653330300956))) (node (node (node (lf 110511187435657) (lf 12483076154) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360903) (lf 132506252353743) (lf 136905641238745)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 53332287348761) (lf 3227973)) (node (lf 17044376608787) (lf 102816283967642) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 53328528793617) (lf 15638077641) (lf 15772442827) (lf 126454441230366))) (node (node (node (lf 15944059559947) (lf 131954281152576) (lf 15944059559947) (lf 15944059559947)) (lf 15637881001) (lf 50033618214931) (lf 1941725)) (node (lf 47830433718291) (lf 1396146674501828646) (lf 136903762043033) (lf 3473751)) (node (lf 102815008776339) (lf 1417373) (lf 133606435250403) (lf 136349106503696)) (node (lf 106113677910169) (lf 129207314800843) (lf 1974447) (lf 14630469667))) (node (node (node (lf 96216999387275) (lf 15369617486) (lf 96216999387275) (lf 96216999387275)) (lf 1941677) (lf 7852433491) (lf 3326229)) (node (lf 100615985504407) (lf 66524816023607) (lf 6107586587) (lf 3457383)) (node (lf 10537361557) (lf 1679561) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 8265006124671624773784) (lf 13758980237) (lf 1990771) (lf 1425475))))) (node (node (node (node (node (lf 1204359) (lf 1425509) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 14832738445) (lf 134706483716307)) (node (node (lf 96217938927759) (lf 136353267253326) (lf 96217938927759) (lf 96217938927759)) (lf 11745452175) (lf 14564368595) (lf 3440927)) (node (lf 100615985488019) (lf 66524816023577) (lf 120410684874907) (lf 3244397)) (node (lf 14832345237) (lf 1876181) (lf 15504007367) (lf 11678220316))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 1876149) (lf 53331750412305) (lf 16443662549)) (node (node (lf 7674638256168252850312) (lf 136354072559706) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 119311441748119) (lf 3506487)) (node (lf 101715631349911) (lf 136901614182553) (lf 121510733455517) (lf 3449251)) (node (lf 87971601760398) (lf 1646665) (lf 132506789159081) (lf 10940039198))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 8486322021408760414342) (lf 132506252353737) (lf 136904768684216)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 66526963769417) (lf 3342667)) (node (lf 32437673615371) (lf 12550840477) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 13429720636300764741676) (lf 1425443))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649227) (lf 133605361361107) (lf 3227907)) (node (lf 30238650327059) (lf 101717107957911) (lf 123709622395033) (lf 3375457)) (node (lf 120409073868947) (lf 175926222913568) (lf 860261) (lf 100065759117336)) (node (lf 88521223381137) (lf 1053955576194228362) (lf 1892527) (lf 15704342563)))) (node (node (node (node (lf 1335443) (lf 16107552880) (lf 1335443) (lf 1335443)) (lf 434211) (lf 44535523106831) (lf 134156727894194)) (node (node (lf 96217938911367) (lf 126458199326806) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 16443449557) (lf 3178789)) (node (lf 118208171532423) (lf 106115288719529) (lf 120410617757850) (lf 3375473)) (node (lf 17044242358287) (lf 56630687948871) (lf 1908841) (lf 10469531676))) (node (node (node (lf 9740205152083120300038) (lf 136351656640566) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10846928731713944436742) (lf 62128917192777) (lf 9150688575524852891828)) (node (node (lf 5570224147) (lf 128657893703776) (lf 5570224147) (lf 5570224147)) (lf 92487031319405306755432466) (lf 118761685827734) (lf 3408193)) (node (lf 6789122479188201341064) (lf 9150449853405433495704) (lf 15101305045) (lf 3187075)) (node (lf 18144022470673) (lf 7047094345) (lf 1925227) (lf 105563719991326))) (node (node (node (lf 10403045515) (lf 117660629778496) (lf 10403045515) (lf 10403045515)) (lf 11879653543) (lf 8855446076609906966728) (lf 876635)) (node (node (lf 10182981059645284720658) (lf 136354877866086) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443154611) (lf 136903762043093) (lf 3490127)) (node (lf 102815008792731) (lf 1532061) (lf 123709823844560) (lf 119856431841296)) (node (lf 53328528744465) (lf 58829979639883) (lf 15906726061) (lf 12482723875))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 8633859947400709554314) (lf 133605092909203) (lf 3326211)) (node (lf 47830836371463) (lf 101167352135830) (lf 8265118743802991411352) (lf 3514795)) (node (lf 8043618171440365453450) (lf 106115221553312) (lf 1908965) (lf 113259898847256)) (node (lf 123705863938193) (lf 6241755211) (lf 1657386792527921232) (lf 16241279011)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 1384611) (lf 1504245711217672206) (lf 2007157)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 1761367) (lf 3211559)) (node (lf 7895918115861830975622) (lf 136901614297257) (lf 53332555816989) (lf 3506545)) (node (lf 1288047087694561294) (lf 127008023060679) (lf 66528037642281) (lf 123155772080156))) (node (node (node (lf 92919001325703) (lf 117660227125306) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 114912858316945) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 15436914790) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 66526426882133) (lf 3522881)) (node (lf 7969822190145161576584) (lf 12550824107) (lf 15101304989) (lf 3383707)) (node (lf 35736342749209) (lf 15638012103) (lf 15906726115) (lf 119857371365406))) (node (node (node (lf 13624369291) (lf 15369502784) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 63227757764691) (lf 16443613405)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482901) (lf 123709622509721) (lf 3342675)) (node (lf 102814874558603) (lf 1581229) (lf 1013430876934635680) (lf 128652524994576)) (node (lf 88521357631633) (lf 129206509478091) (lf 1974507) (lf 1335363))) (node (node (node (lf 43432789794827) (lf 117661569302606) (lf 43432789794827) (lf 43432789794827)) (lf 1450157) (lf 1089990970819895442) (lf 3514795)) (node (lf 100615582834835) (lf 35737953558581) (lf 6241869907) (lf 3342691)) (node (lf 10478164982626875817996) (lf 811075) (lf 57731273252903) (lf 15369175064)) (node (lf 123708011454617) (lf 14027432139) (lf 16175177937) (lf 12215238710)))) (node (node (node (node (lf 10134560903) (lf 119858981978166) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 1712209) (lf 13724904574675183108148)) (node (node (lf 6493974569610265067656) (lf 126458467762266) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 1540279456911474710) (lf 3309875)) (node (lf 84626873552489231146975240) (lf 136901614280857) (lf 123709890977997) (lf 3342709)) (node (lf 720663361889681550) (lf 118211393151111) (lf 136904835915945) (lf 131951865233436))) (node (node (node (lf 110512261177481) (lf 15369453626) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 123709085573265) (lf 136904835801273)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 66526426882121) (lf 3260741)) (node (lf 17044376608779) (lf 12953542837) (lf 1843297) (lf 10939924496)) (node (lf 53330676293663) (lf 14027399305) (lf 15772442795) (lf 128653464518686))) (node (node (node (lf 24740957888523) (lf 133053792796736) (lf 24740957888523) (lf 24740957888523)) (lf 15637749897) (lf 63227757748243) (lf 16376496348)) (node (lf 30238650343447) (lf 1396146674501828630) (lf 136904298930389) (lf 3490135)) (node (lf 120407194820755) (lf 864793395117523100) (lf 1053968771944571042) (lf 85772107743256)) (node (lf 123705863954585) (lf 120410416439435) (lf 1925351) (lf 14631067738))) (node (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 11879702699) (lf 6241853525) (lf 3424537)) (node (lf 118208171548823) (lf 66524279136297) (lf 6107521051) (lf 3506535)) (node (lf 121506572230805) (lf 1745097) (lf 1612345298024710182) (lf 133051108442136)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 7852679267) (lf 13825851470))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171a46ec46b0951 0xa443fd45698ad2 0x109420848df8e82 0xdc41bb857891c3) (w 0x804102857a91c7 0x239e1dd838891cb 0x17d2474c2910eb9 0x1cdc37c48eb91be)) (q (w 0x1a1639b868491db 0x23c60c988ef8d5a 0x23ce45685911169 0x1df247ac7370d59) (w 0x23de46c88b10996 0x1bf431b86750e51 0x1ade33c86b68e53 0x1a2c1b486770d69))) (q (q (w 0x23ee393872491f3 0x23fe31b88fd8d62 0x240639287270e21 0x1a3431c86790e59) (w 0x241626d83889207 0x1ba2483c6850e45 0x242e39289098e4e 0x243e31c890d8a92)) (q (w 0x18d2488c1bf0a91 0x1a1437349138b22 0x245e39b8722922b 0x246633987250c71) (w 0x1c8a48dc7370dcd 0x244c2bc891d91da 0x19d437e491f8b22 0x248612882ee8dfb)))) (q (q (q (w 0x15ea491c3dd0a11 0xfdc47347298e52 0x249e39b870e924b 0x10de21b843b0711) (w 0x1a3221dc90b0c71 0x1c8438346798cf2 0x1a361bd85c70d7a 0x69a35ec2b905dd)) (q (w 0x40c257470781f6 0x193c32888389253 0x24b60a481949257 0x1d42475c59111d5) (w 0x1e4a497c1bf0376 0x22243b8851703aa 0x15242a384bb0996 0xaf400849318356))) (q (q (w 0x78c0d349338416 0x24de08881a8926b 0x24e61d983bb095d 0x24ee2f789270df1) (w 0x24f60dc80df032d 0x69a49fc2c9057d 0x1484429494183ca 0x121c492494390a2)) (q (w 0x143428585510aa6 0x251e26e8646928b 0x65a4a4c6210c21 0x252e1b388ef91de) (w 0x20c24a6c4e70aa9 0x69a4a7c359069e 0x3fc0d1495181fe 0x25563d4880112a7))))) (q (q (q (q (w 0x424abc0930349 0xc5409749598fb6 0x257637786ec92b7 0x25862a3895f8d6a) (w 0x15524b1c7150d99 0x1bbc3674965888e 0x1a9633986a48d9f 0x424b3c9150a8d)) (q (w 0x1f4441c815502b2 0x1f7e3ef801092d3 0x25a40ad815302ae 0x1f563ea801092d3) (w 0x423f1c7e30021 0x52c0a687d18fa2 0x14bc21c838892d7 0x25b62a885550a66))) (q (q (w 0xe2429984350aa5 0x25be4b684e709c2 0x25c6299852f0711 0x25ce29483d50a19) (w 0x42482c4d11209 0x143428583e108e2 0x14844a249758a42 0x21342f487fa92ef)) (q (w 0x25ee21a838892f3 0x18e24bec7370d45 0x25f4356497f91fa 0x19de33b86a69303) (w 0x197a345c68b05c2 0x2494353c5710ae6 0x260e29085530a12 0x1a1c4c2c7270db5)))) (q (q (q (w 0x1b624c4c4a1130f 0x2636391898b8e6e 0x424c7c6a50d0d 0x261436547cd8f9a) (w 0x264e20a84a11323 0x213c40e82fd112d 0x265e11f82f2932b 0x20ba4ccc5290711)) (q (w 0x266e410881d0976 0x19124cec98b0dcd 0x23d436c499f89ba 0x214c17e88b491eb) (w 0xa6411449a19042 0x22343ed8801067e 0x8a24d1c277106e 0x19ac34e49a58526))) (q (q (w 0x8a2335c691055e 0xdea348c88d0fb6 0x19c434947db8d76 0x22c0d24671842a) (w 0x269e07a81a28d27 0x188432249a982ba 0x269614c89a49357 0x15b44d6c5730c1d)) (q (w 0x26c60b281a8935f 0x26ce103820b05e5 0x5940b0815d0fbd 0x58404581a8936b) (w 0x26e604981a8936f 0x68a4ddc6210c1d 0x1cdc36449bd82be 0x19024e0c6e7137f)))))) (q (q (q (q (q (w 0x258c34449c38c42 0x1b724e3c415138b 0x82c17649c98dfa 0x61c06c49cb840e) (w 0x65a0c3c2d7092a 0x27363d487ff138e 0x269414082cb05d9 0x26240cb42819396)) (q (w 0x210c32988a0934b 0x269440049cb9256 0x2d40c349cf8f52 0x274e39386ca93a3) (w 0x264e3da89930f65 0x275605b817d01b1 0x15f24ebc3df0a11 0x23e40cb49d98b22))) (q (q (w 0x128420a887691f3 0x19cc33a86db0d9a 0x264c0cb86870d12 0x1b363e480108ce7) (w 0x424c9c9b30021 0xb3406c47d98fb2 0x15b42b9860c859b 0x276e10382449367)) (q (w 0x21043de81410f35 0x15bc2b986428f37 0x3dc15b82ee93bb 0x278633a871293bf) (w 0x278e40084bb1025 0xcb6197821f0659 0xf9a197c1d50345 0x2796285850f07f2)))) (q (q (q (w 0x118c1c449e78126 0x152e485854a93d3 0x424f5c25d078d 0x9ba4f6c10f0212) (w 0x27c619e89ef84ea 0x1a3c4f9c72f0cc1 0x18e24fac2150006 0x124406c49f78996)) (q (w 0x27ee1e1804293f3 0x198633186610005 0x1e02331c15f0fc5 0x1fea4fec2fb05fa) (w 0x28063fb89ff85fa 0x143a501c1650a15 0xc0431c4a0580b2 0x27de18089f6940f))) (q (q (w 0x15822a5c4cb0a96 0x69a2b0c20d0ada 0x164431d4a098122 0x249e49386c89417) (w 0x197a33ac6750d65 0x19d43894a0d8c2e 0x283e2e4865e8ceb 0x2662508c2fd0f5d)) (q (w 0x284e28489998a4a 0xb7a50ac0c10345 0x12aa50bc3651302 0x283250cc90501f2) (w 0x59c2854a1b8b8a 0x287e1ca8998943b 0x18ba510c2d90cbd 0x11d2511c65f05b2))))) (q (q (q (q (w 0x17ec2ea4a258916 0x1b4e39786d28bf7 0x7940d14a278d76 0x10f621e854e9453) (w 0x28ae04880930d99 0x1c3a516c8df101d 0xc044304a2f9316 0x12b41da83a49463)) (q (w 0xe542574a338962 0x11ac2874a3589a6 0x28e639386fa946f 0xe22490c92113b5) (w 0x147c2844a3b8a3e 0x28fe2468388947b 0x6a248bc9170d91 0x10642a74a4182be))) (q (q (w 0x133426983888833 0x29160ec85529487 0x142a523c4e50711 0x147451d4a4987f2) (w 0x292e26086389477 0x16b2526c2c90651 0x293e320864504ba 0x25ea528c3e10a1d)) (q (w 0x9444ed497b8872 0x295649082f294a7 0x12a23b1c7630021 0xdba20dc5550836) (w 0x1c442fa4a5785a2 0xc4f986ba94b3 0xb2c15f49f386f6 0x179c2f1855e94b7)))) (q (q (q (w 0x85e10b801094bb 0x69252fc4470711 0xae41794a6180f6 0x15541ff855094c7) (w 0xdf41c184f114cb 0x154c492855094cf 0x29ae15c833c94d3 0x29b62a983bb0aa1)) (q (w 0x1d92537c48f0cbd 0x1902538c7f705f6 0x78c0d24a738b52 0x17a44f84a7580f6) (w 0x15b42af49f18bc2 0x88401f83888abf 0xe8e1da83a2807f 0x197a53bc4330a91))) (q (q (w 0x1fdc17985b90c12 0x142c235880101ca 0x204440685210a1a 0x29e606d864d0ca2) (w 0xe0c32f85b907cd 0xbcc15c8475144a 0x19241ec880c94f7 0x11ac25788111486)) (q (w 0x29ee4048a7b14fb 0x200253fc6ef0e2d 0x29ec3fb80e514fa 0x143428580db1012) (w 0x8a253dca790ff2 0xbcc168826504a2 0x29f615c833d05de 0x29ea540c46b0959))))))) (q (q (q (q (q (q (w 0x1b3451580250046 0x1d94290850d00a6 0x36c0d481a303be 0xcf41ee89ee94f7) (w 0x29ec00380c7012a 0x1484286850b00a6 0x68c0f187c90352 0x8c53c409581b6)) (q (w 0x204440689750352 0x2543fc864d0ca2 0x68c0ef87650f92 0x1354257409581b6) (w 0x1054475838b1026 0x1cdc38a86c90e26 0x10a41b486ad0d66 0x1ffc405880f145a))) (q (q (w 0x20042f085df0bae 0x1bc3fb8a7101ca 0x204440681a914fa 0x194c325864f0ff2) (w 0x1d943fd80951006 0x78c0ef81e50e82 0x1f2440481a30356 0xf64286409581b6)) (q (w 0x241449447138a52 0x142c249860c8e2b 0x2944401449388ce 0x24a6324864b101a) (w 0xbf440984e91355 0x71c50b82f514e2 0xd3c3fb87fb0f0e 0x1d0415582b9068a)))) (q (q (q (w 0x20441358a75067a 0x254327880d0c96 0x25d60ef89a8812b 0x19124f7c4bd0a89) (w 0x12b2528c64104ba 0xda253cc4b1076a 0x204c50082df1302 0x85253dc7f70ff6)) (q (w 0x19ae16286030cd6 0x29f60c98987093d 0xfec13e85bb0ba9 0x15122ddc65f0c1a) (w 0x14440c98a83922a 0x11ac51b85090276 0x2926524850e950b 0x2a1e061833902d5))) (q (q (w 0x1852544c0e10325 0x110c2a94a8b8572 0x27c41f54a8d83f2 0xfae19e80590b82) (w 0x142c284805707cd 0xb7c4c7819693e3 0xb3c304862e951f 0x25fe4bf83649523)) (q (w 0x153c2a881ef08a1 0x150a549c38306fe 0x26742a44a959382 0x27ca54cc4a1152f) (w 0xe2254dc45d08aa 0x291a54ec4e709c2 0x110452f4a4789be 0x2a7e02c83e694bf))))) (q (q (q (q (w 0x64a550c9150a91 0x243431d4aa38282 0x2622486c5910996 0x2a9654480e1097a) (w 0xf961c4846307c9 0x2a9e39c81af0ebd 0x2a4052801d0089 0x2aa60ed81a6808b)) (q (w 0x183a53fca7f0dd9 0x5440d24aab8572 0x1ec0ed819e955b 0x15244e08410955f) (w 0x19de33b86de9563 0x263c16f4ab385be 0x1b6c4848544931f 0x127c4c381969213))) (q (q (w 0x2a865508192956b 0x64a55bc4250bdd 0x2ae607889899312 0x7143d4814d0f0d) (w 0x18c02d4abb8372 0x2af61358a6a80b7 0x1e1a55fc2a306dd 0x156c2bc4ac18366)) (q (w 0x6e43b24ac38dea 0x2b1e1a78786958b 0xbd44bf4ac98a2e 0x2b3618a82f09597) (w 0x28c3a04237846e 0x1b0e361837a959f 0x4ec0ad8ac10325 0x2b4618387fa9583)))) (q (q (q (w 0x18ea569c1050ec9 0x203c2c88579123a 0x246c3514ad59016 0x6a2351c2df0a8a) (w 0x6fc3514ad7811a 0x1a8e3fb87fb1402 0x190249dc93b0af1 0x16dc30645f98bf2)) (q (w 0x3940e88a988b6f 0x1644212893a95b3 0x1b7e37786de95b7 0x11422dbc6270b6d) (w 0x175c2a8854f03c6 0x15440fa845095bb 0x155256fc5d70a9e 0x3c44e64ae183ea))) (q (q (w 0x107c3a087a900ea 0x153c0d581f503be 0x17ba571c7ff0aa2 0x203c2c889131202) (w 0x6ac0d249019016 0x1aa635c86a895cb 0x1d92573c0530349 0xa42564ae395c6)) (q (w 0x17843ff4ae98952 0x203c212890095d7 0x17bc53f85429203 0xce01980a295db) (w 0x154a53dca2d14f5 0x17bc0c9841f0356 0x1cdc393870f0d0e 0x2b8a36dc6d90db6)))))) (q (q (q (q (q (w 0x12a2571c4b30982 0x1ea2577cae9074a 0x191a578c7410112 0x17341c44af3862e) (w 0x153a2dbc8090b6e 0x12cc2a74af589aa 0x121c2458a4e95ef 0x16dc40485cd0712)) (q (w 0x17bc517849c95f3 0x278c5758425071e 0x17341c484651002 0x203c57c88130b22) (w 0x16dc22985c51012 0x28be2eb88051016 0x153a57dc0f10325 0x153a57ec4050802))) (q (q (w 0x291c24584890bf2 0x202457c85cb0712 0x1aea2e5ca2f0b6e 0x17e61bd86f30e5e) (w 0x3840a186db0939 0x1d943c3838f0982 0x2b7c54987ff0f52 0x203c2c885e115ba)) (q (w 0x200c40088090712 0x119c23284870912 0x171440485cd0712 0x204c51785b708a6) (w 0x16de2eb880b0b96 0x187c36086e50e39 0x16442bc45cb86f6 0x1b6e4c2849e8d77)))) (q (q (q (w 0x177c2db4a2f8dd2 0xc040fb87648b6f 0x183256ec7f71402 0x1ad41b24adf8c42) (w 0x1fec538836495f3 0xb2c3e482bf068a 0x2c0632987f895ff 0x1bbc35a8aff0572)) (q (w 0x150c3c386ed038a 0x197c30885110a76 0x20241c485b70c42 0x12cc40787ff084a) (w 0x178457784dd0eca 0x2a840a487f895ff 0x2f43d4833d0372 0x12c406d80bf0212))) (q (q (w 0x1d9457f8007074a 0x2bbc21284b309ba 0x203c2f085bf0ffe 0x188432f414995be) (w 0x2b1656287a895ff 0x1f2400889ed01f2 0x2c161ec8a129607 0x20241c481491006)) (q (w 0x13542f08aee8293 0x2820a4c149100a 0xf6451e4b078062 0x164c3728ac2947b) (w 0x540018a9b0cda 0x127425083d108ba 0x1b2436c88e1082a 0x1b9c37787370dfe))))) (q (q (q (q (w 0x10941c785430dda 0x117612985ac87a3 0x200c40283d10ffd 0x266429984b30bc2) (w 0x188457f8a4f0a22 0x17f440387c70ffa 0xe241f6880b0b5e 0x203c0a488011012)) (q (w 0x3843b241498b6e 0x150a2c9c4a107a3 0x13ca364c4a1133a 0x1bb625484b1020a) (w 0x2382360c6c106f5 0x1b9c365854309f2 0x1be437d87370e4e 0x9cc52c46ef884a))) (q (q (w 0x1c942e3872714b3 0x1cbc31a89010e0a 0x156c30686f30c2e 0x201c3e387fd0ab2) (w 0x202c2c885af0bfa 0x197a2e3c80f084a 0x1cdc37385430a22 0x15e448f86f90c2e)) (q (w 0x203c212880b0b22 0x244c2888a0c8e0b 0x240637387230a86 0x2b2439386e90a85) (w 0x283630b86350e4a 0x2b2415583450d45 0x194c3fc8a0d0c22 0x1bb406d80ff0f52)))) (q (q (q (w 0x171c382838b0962 0x2bbc21284b309e6 0x16dc40285e10ffe 0x1644404838907da) (w 0x202c40781491026 0xc1c0e183648d47 0xd3c1a287870ff6 0x1c9c35886530ff2)) (q (w 0x135c31a87650e4a 0x185c2f08aef0966 0x16dc35189710cbe 0x52440985911012) (w 0x1c12351c80b101e 0x17843ff838f0b8e 0xfb440585b713c6 0x29a22e3c8011026))) (q (q (w 0x28042e183650356 0x185454586b1066e 0x247c39285590e4e 0x1fec2c888090c6a) (w 0x23ac33a83668ddb 0x110c0d5872591be 0x12cc2a78551083e 0x1fe41a287fb0dda)) (q (w 0x197c1c786170ca6 0x20142f089710ffe 0x200c35188010b8e 0xe2440585b7160a) (w 0x203c0a488131012 0x171e139868c8293 0x17bc2fa84c70986 0x201c3fe870f1202)))))))) (q (q (q (q (q (q (q (w 0x242c31a468d8b22 0x1bb650083648d47 0x24060df81d315e1 0x132c25680f90ec9) (w 0x204008491f8966 0x5344f681a70296 0x25543d487870e82 0x6ac0df81cb03a6)) (q (w 0x151a4f6c4970f92 0x2a6e2098a0d9382 0x289e2308a2706f5 0x2bfa0a4c5d70291) (w 0x20242eb8a4f091a 0x188e0a486230b6e 0x2382561c1690a1d 0xd5c3fd4a95952a))) (q (q (w 0x2c1607882de95e3 0x522584c5d7101d 0x245c4894b0b8c4e 0x1bb43fd491791c2) (w 0x16dc246865e8ddb 0x1c12586cb0b0292 0x197c297880513c6 0x175c30685591026)) (q (w 0x17843ff8801071e 0x16dc2f08aef1016 0x2c3458586230292 0x202c35d880e8293) (w 0x28041838ad28c47 0x23f41b247058ff6 0x274c37d4ad38c76 0x1bee407862311c2)))) (q (q (q (w 0x189c4e9c52f0cbd 0x1be648d86f89617 0x155248dc2ed1401 0x2a52586c553091a) (w 0x14443ff838f084a 0x143c28583c907ba 0x2c3e05f81a2952b 0x2382588c9710cbd)) (q (w 0x177c0a44b13871e 0x68c02781a68293 0x2c5e0fb88ea962b 0x16dc40486071621) (w 0xfac5804b198292 0x122c3048473018a 0x20243e485c31622 0x200c58c81490b6e))) (q (q (w 0xbcc128824487d7 0x263424e424585de 0x2804571863b1603 0x9b412283450fee) (w 0x1644003800b0182 0x182413a881308e6 0x25c45888aff0916 0x1f24400838f07d6)) (q (w 0x52422985b71012 0x1ffc2eb880f1016 0xc1c4bf42458bc2 0x1194299838887d7) (w 0x2b8e4048149048a 0x2c4258dc0750329 0x105258ec8090c12 0x1c943fd4b1f8716))))) (q (q (q (q (w 0x1fe457f83451026 0x107c22181ab0ca6 0x203c405854f0aa2 0xfaa392c8030bae) (w 0xd3c3fd87870386 0x1d9432987f9068a 0x12cc26a84d71026 0x2c7430786170e4a)) (q (w 0x914232838915c6 0x5242db88091006 0x271c0ca42459632 0x9d4136472580ea) (w 0x1d0439287a902ca 0x154420f84430356 0x202c1c787c90a9e 0x1f2602a813b0a3e))) (q (q (w 0x1c8c48986211025 0x12cc24e86d90e6e 0x2c7430786170f92 0xf6428f85c30a1a) (w 0x119c4008389071e 0x16dc404824508d6 0x1ffc405814908a6 0x2c642eb880f0bc2)) (q (w 0x1b661898644848b 0x157a05cc0b90599 0x82c16142cd841a 0x157e2b9862e8587) (w 0xb022b1c20d0ac5 0x82413642c18416 0x9c6104827084db 0x91a137c20904dd)))) (q (q (q (w 0x82c15f4247840e 0x17562b885d4857f 0x16b22d5c56f0b55 0x82c49f45ad8ade) (w 0x1cde1b08a2c8c5f 0x2972046c08d1455 0x15cc54847c9841a 0x16662b38598927f)) (q (w 0xf4a30fc56b0c3d 0x80c15743d386e6 0x8be100822e855f 0x8c2230c37508c1) (w 0x8142ad42018402 0x8c62b885fa840b 0x296a11bc101046d 0x58404a455b8416))) (q (q (w 0x17ee2988a92812b 0x2b62335c56b0cd5 0x19b400149c7897a 0x19be33780028cdb) (w 0xa332c6650005 0x19a400146678cce 0x85634782148007 0x19521bdc6bf06f5)) (q (w 0x1cd434146558e66 0x19fe393867e8cd3 0x1bca340c6b90d01 0x1cbc34a46838e5e) (w 0x199639886648d1f 0xa333c7210ccd 0x1c341bd40038e1a 0x1a5637286c486f7)))))) (q (q (q (q (q (w 0x1b02336c6e50cd9 0x1aac33e46b98dca 0x1a6e355869a8cfb 0x19ba350c6ab0d41) (w 0x81c008466f8d56 0x86e10d8010840f 0x42106c20d0021 0x82c00842098412)) (q (w 0x86610c80108417 0x42355c7d70021 0x1f9400846bf8f4e 0x1b163f880108d83) (w 0x42372c7ed0021 0x1fd400846f38f0a 0x1c863f480108e1b 0x8a2008c73f0021))) (q (q (w 0x3411440098012 0x3e0078228801b 0x8162b283770409 0x1f22114c56d0ac5) (w 0x122c49f45638ada 0x8c620082308acb 0x19aa140c36b0501 0x6e4552436b8406)) (q (w 0x12fc25b86b88cd7 0x12fe5808912896f 0x200a122c5df0489 0x1cbe40687278c9e) (w 0x193c4064731848a 0x18ba39ac2450e67 0x123c20c473f85ce 0x1474306850913e2)))) (q (q (q (w 0x20241c4873108ce 0x183a20cc245059a 0x241054785818e 0x1e1423947a7801a) (w 0x10d42f547858c1a 0x9d413747c98882 0x153a3f2c33d0faf 0x1adc1b347e98f92)) (q (w 0x1fc633a85f28fdb 0x1d9234fc66d0d3d 0x7940ef87fb07d6 0x204c19c817902d6) (w 0x183430b86150186 0x153c25986210356 0x14241ed83f70aa6 0x147c1668a490c1a))) (q (q (w 0x1fd61ed850c87d7 0x1ea40788ab3093d 0x2b7425984f103be 0x1fdc3e485530a9e) (w 0xe0c12282ab0572 0x200422984190a3e 0x24fe409873108d6 0x28ae31c898d093d)) (q (w 0xbbc3fb8add01e2 0x4b40ef81290f52 0x154c2a784b309e2 0x24fc30786170f92) (w 0x114c28f8383059a 0x10641f5846b1002 0x1f264098731048a 0x1f2449fc6510ff1))))) (q (q (q (q (w 0x1fa23e4c245101a 0xd143fd47e98a3e 0x1aa416f82fb145b 0x1fdc072849f0dc2) (w 0x183c52dc2ab0572 0x1d9432887f90c42 0x1f243f484b309d2 0xfac229846b1002)) (q (w 0x1cc412282cd101a 0x50c57d43eb8832 0x183c24586148833 0x1f264e281948e63) (w 0x17943ff47e9882e 0x2a462ec880e94bb 0x1c9a397c51d0e5d 0x1cbc406840b13e2))) (q (q (w 0x297412288090712 0x119c393472f87d6 0x20241c4872f101a 0x9f42ea472f848a) (w 0x17ca4e9c9d31527 0x2a9620f843f11be 0x35a56cc0c108e5 0x68c0c580b505ae)) (q (w 0x110c0f7855281af 0x1441374ae38a6a 0x1fc63f883669603 0x3400780090d99) (w 0xaac22986109633 0x1f263e48412963b 0x6d4590c0750852 0xaec08382ee9647)))) (q (q (q (w 0x160e2c182ec964b 0x1d9434384c10db5 0x298c06d81010322 0x1e1c0d780750486) (w 0x5a40ad87a90d9a 0x24fa0c8c13b02ca 0x1b6e122880d068a 0x6c403a80f111f1)) (q (w 0x1ea43c387f71402 0x1fec0b2815b0322 0x203436d88df127e 0x1cd440183eb048a) (w 0x11ac23888010e82 0x143440787ff08a6 0xfdc22084350a12 0x1cd4401851f0886))) (q (q (w 0x2a420c8c8130e5e 0xf241ea87ff1646 0x11ac52485090276 0x1d043d4876509e2) (w 0xfac54681e503ee 0x147c2a785530706 0x104c2d985f28db7 0x1ab44df80750852)) (q (w 0x2802591c6b313c2 0x1ffc59183690d7a 0x1cdc32887f90bca 0x1ea43a085d9101e) (w 0x77c096812903ea 0xfac122880d09e2 0x154c0d588130706 0x1b6c3fd851f0a9e))))))) (q (q (q (q (q (q (w 0x1cbc39a88030322 0x42c08986cc87d7 0x2ca630b897e964f 0x142418383fb1622) (w 0xfac26b846b0eca 0x6ac25986db0ff6 0x147c40485530a9e 0x204c39787351006)) (q (w 0x5443d441918322 0xfae0e181b70f0e 0x127c09d84530a15 0x1f5e3eb8a6a8db7) (w 0x2bd423583f70a11 0x38453e4b2b8a3e 0x1ea40b2893e965b 0x6ac09d880d165a))) (q (q (w 0x114c25984e90eca 0x142428685530a9e 0x200457f83fb0802 0x200c28f81911656) (w 0x64639782450e6a 0x200a122c3a10961 0x204428e872f8c96 0x1cd640483890322)) (q (w 0x2cae0c8864b1021 0x2032597c38b0821 0x177c4064b318bae 0x28ae0728a2a9667) (w 0x202418e83231631 0x17bc4938410966b 0x2cde0c987a8924f 0x127a597cb2f0951)))) (q (q (q (w 0x17142f74b3981ca 0x28aa59ec65f1677 0x6d455a4a2b8602 0xd9259fc4c101c2) (w 0x2d0e3708b418d6e 0x69a5a2c5df1015 0x5942864b478102 0x2d2e324880c9693)) (q (w 0x27845524b4d9246 0x197c2e283670d66 0x237c2288b4d0916 0x1d940fb81f50ff6) (w 0x1cd440483890982 0x6ac40781911022 0x2ba405e86cc954b 0x142c02b8b4f895a))) (q (q (w 0x2d4e2318b518a12 0x2d5639a88090712 0x2cb434386011231 0x2d0c24f49199512) (w 0x4ec285845316af 0x1d9407083071232 0x7e40fa87a90ff6 0x644408845103c6)) (q (w 0x2d544008aa50356 0x2a9639a85510a9e 0x197c13e85e10ba9 0xe245528b4d0916) (w 0x64440887351012 0x2a9659588031026 0x1cd421e85d713e1 0x1ea403a8b3e969b))))) (q (q (q (q (w 0x2d560fb81e50eca 0x122c32f85c91695 0x20444048389169a 0x200c55287350322) (w 0x19343fc4aa59656 0x2d325acc345169b 0xfac48c87a902ca 0x1fea1f5c13b060e)) (q (w 0x12cc28583eb16b2 0x121c27088010eca 0x2cac4018aa5099a 0x204c39a88090712) (w 0x1b321f5c1911022 0x2c6250cca190206 0x191432f85cf05a2 0x2a96404862b14a2))) (q (q (w 0x18ac549ca930cbd 0x2d3609d850a9657 0x1cd41f584df1549 0x14321f5c8090712) (w 0x1cd61e484df8276 0x64440883eb1695 0x2d66315865e87d7 0x2d6e22983c90a11)) (q (w 0x2d761b486750be9 0x157a5afc38f0af1 0x4940c54b6185b2 0x2d8432f41258346) (w 0x2c664048b1896c3 0x27ca5b1c5d90599 0x9342cc4b6580f2 0x2d9e07f84ac8b33)))) (q (q (q (w 0x14e629c853b0711 0xd4c1b783211631 0xa2c3fd835716d3 0x16442a385f513da) (w 0x1adc36849ed884a 0x12345374b6b86ca 0x7443b24a6f96c2 0x2dbe0e8836496db)) (q (w 0x165c2fa824b0c6d 0x12a406084768b2f 0xd643c34b71895e 0x2dce0e881c50ff6) (w 0x2dd6190831b1631 0x105a5bbc0ff095d 0xe461c884a1002a 0x2de631d82c70c3d))) (q (q (w 0x2dee31384650c19 0x183a5bccb790c69 0xfbc2084b7d8c52 0x5433743ef87e6) (w 0x5620a84110096 0x1fec3a082a716d1 0x1d940d581cb0392 0x5436b42a796e6)) (q (w 0x127425080af08c2 0x18d42cc8638815f 0xd4c1518b188b33 0x1fec3a0835706de) (w 0x2da60d581cb0392 0xf841ec8905169d 0x2d3e40485090a16 0x283c5b0848f16a5)))))) (q (q (q (q (q (w 0x40c2584a0f8b92 0x12c1e94b7f8742 0x1d92025c4150822 0x7145b487fb16ea) (w 0x40c56243d38396 0x912562cb03021e 0x3fc59b42458226 0xfd42e34b0381b6)) (q (w 0x16442e3c5ef0bea 0x201c2d78b09166f 0x2d425bac8130ffa 0x175c1664b5188d6) (w 0x257c2a24b818bb2 0x28642554b8386ca 0x2d3c1cb89989433 0x1e1a5a7c8090952))) (q (q (w 0x56451b4b8587a6 0x65403b866e970f 0x3a41c686790d86 0x15245508ab10de2) (w 0x146428d81b30026 0x59c3c387a90d9a 0xf8409d815b02ca 0x1444284850b0792)) (q (w 0xe363e387fd100e 0x19343fc81691251 0x90e12182f29253 0x6ac3d481650345) (w 0x127c2a4891101b6 0x14325c4c6df12ba 0x2cca5c5c16907c2 0x2e364088b338c92)))) (q (q (q (w 0x244a5c7c6491661 0x262c47d849d0c02 0x188a5c8c6e70dd2 0x12fc36e85ff0dfa) (w 0x150c1c68453093a 0x2e3c40784251722 0x204c5c6880b071e 0x19343fc89e31002)) (q (w 0xe364088649101a 0x1ea25c6c0150d8d 0xbd448d4b9195f6 0x2c643fd823b12fe) (w 0x18a41a68345150e 0x1ea40d9865f0c2e 0x59c1fd86cd0f0e 0x27c40b4815b02ca))) (q (q (w 0x1fe4205850b0a12 0x278c409880d0ca2 0x1f9211dc5df071a 0x141c1fd865f0c12) (w 0xae4121491b87ce 0x29f406d80f10fee 0x5943c387a90366 0x246c286813b02b6)) (q (w 0x203432887f90d9a 0x29ea121c47108a6 0x7740ed85d90556 0xcf406d81190356) (w 0x2d0a53dc1a9034a 0xd143fd8a01037e 0x29ec3d480f1093e 0x1640298a6b0fee))))) (q (q (q (q (w 0x90c00281690a1a 0x1fe44f188011026 0x11c4229880d0ca2 0xe3411d85df0816) (w 0xbd421d85428477 0x203c30b82ed084a 0x2a2c2ec86110b12 0x2a0c57d42438572)) (q (w 0x4ec0b287a90366 0x80415782e28877 0x166431c859705f2 0x1a7434c846108fa) (w 0xc33686d70e06 0x128409e840f0cde 0x64c0cb849f0722 0x26fc4c589e111f6))) (q (q (w 0x1bac37486790d52 0x3c42a286f10dce 0x14c53d87a90366 0x164002800b008e) (w 0x10ec28783c907ce 0x1f1c3fe82430fee 0x278c40088130816 0xe342ba85fd09ea)) (q (w 0x14a428886510ff2 0x1e1c4048999074e 0x177c406823b0a5a 0x2e2417a8af88007) (w 0x16240e5842505da 0x176430787fb101e 0x1e1c15c865b068a 0x28bc2a2443b8a5a)))) (q (q (q (w 0x280439b83688aeb 0x6ac0ee81db0ff6 0x3c43b287a90346 0x262c24f80db01ca) (w 0x150c37886e70d6e 0x17643fb880f084a 0xc22985050876 0x19443fc823b0a22)) (q (w 0x200440985df101a 0x245a001c38d13c6 0x175c40785bb0c2e 0x202c11dc3c91012) (w 0x202c11d85088877 0xe3c3fc8651101a 0x10ec166423b9016 0x1fda21dc8131516))) (q (q (w 0x1ea40d9843b1572 0x4ec0ad81650f0e 0x202c1c7850b0a12 0x278c1c680030476) (w 0x244a11dc8131002 0x23ec057849d08fa 0x1b9c37489bf1316 0x10ee1c784250a86)) (q (w 0x2c2223ec6511661 0x165e3fe87c70876 0x1666166865b0c19 0x202c11d85110b2e) (w 0x13d41c685fd0006 0x8ee409880113c6 0xfbc37a86950095 0x188c212843b040a))))))))) (q (q (q (q (q (q (q (q (w 0x1ff440685d7101e 0x258c2fe84f50f8e 0x114c24e86dd0dfa 0xd922cbc80b071e) (w 0x1e1c3fd8a01054e 0x29ac1a6834f068a 0x2c4c407891b00b2 0x1adc205850d0792)) (q (w 0x16ee36e89630dc2 0x108c34ac07713e5 0x15240ca83ef0a32 0x2b040d980e90a8a) (w 0x1b343c387a90026 0x4ec0b4815b02ca 0x16bc32887f90b76 0x1f1c3fe88070b2e))) (q (q (w 0x258c370867908e2 0x12744c286e90dba 0x204c405838f08a6 0xc4f1823b071a) (w 0xd343fc43ef9002 0x14b43c3847d054e 0x144421d8545101e 0x12744c286e907de)) (q (w 0x202c1c7823b08a6 0x13d41c685fd0006 0x200440987c70ffa 0x242c5bc400393c6) (w 0x192c27b84550a86 0x1ba456485428477 0x1c6c11d849d130a 0x1bbc2bc82050d06)))) (q (q (q (w 0x177c405838f0b22 0x1fe42eb880f084a 0x193c406864b0ca6 0x13e42a1423b9006) (w 0x26144b186e90822 0x204a153c49d0dba 0xc4f188010476 0xe2c06d84b08007)) (q (w 0x1ea40d98ab11542 0x56c0b283c90f0e 0x8ee28585090276 0x25741a78b850a91) (w 0x17142e785ef0e2e 0x202c2c8842516c2 0x118c5998813101e 0x283c40784250476))) (q (q (w 0x1924406864d0ff2 0x151a1c6c0031022 0x26fc375870f16ea 0x12ac1c5841112c6) (w 0x1ea436681b30206 0x59c1e4880b0f0e 0x14245a7815b02ca 0x283c40784250a16)) (q (w 0xe8425743ef9716 0xcf416582c08877 0x165e1cc84ae88ab 0x12cc40485cd0712) (w 0x19343fc8b8b0d9a 0x2d844088649101a 0x11b423186cd0206 0x130c265876507de))))) (q (q (q (q (w 0x2e2c1c684b3098e 0x193432487f9101a 0xe3600188131022 0x10940878aa10f51) (w 0x2f4562880f0d9a 0xed425885d701b6 0x12cc328880d0292 0x109458443ef8276)) (q (w 0x2d44259823b0b77 0xce430a423b88d6 0x40c25883a1059a 0x27c41be838309e6) (w 0x1fe40b386cd0476 0x142c284805707de 0x102c1c6846b16a2 0x2de211dc0030a7e))) (q (q (w 0x1c2c38f856906f2 0x9cc12582c70ce2 0x23ec2fa89130c76 0x2bb437586e913c2) (w 0x64a163c5910a86 0x5040d9838d92ce 0x1d9406d80ff0f52 0xb1c25984cb095a)) (q (w 0x1e1c23e880f084a 0x11ac2ef852d1016 0x19343288811101a 0xfbe28887c7100e) (w 0x8ba23ecb8f1021 0x854347834513fe 0x15ec139824b0726 0x17d42f7863b0c46)))) (q (q (q (w 0x244c2c885ff0c36 0x1f1c4038b331016 0x278447d880f084a 0x1b9c37586e911da) (w 0x203c21283938a86 0x1a3e4048a188d07 0x1c3c2a381ab13d9 0x23844b189bf0dd6)) (q (w 0x1b340b3850f0792 0x202c347838b0732 0x12cc2658765169e 0x192440689290d06) (w 0xe4a341c80f084a 0x203c21288110a22 0x6ac0d989548727 0x9ac38a86cc8d1f))) (q (q (w 0x16442f785c50b86 0x20242ef880b0ac2 0x1a3c2a386eb13c2 0x170a34ec511092e) (w 0x158413585911676 0xe641cb86cd1016 0x151c37589e10d3a 0xe4c26587650d1e)) (q (w 0x1a0c23685030a0a 0x1e1c23e880f084a 0x20344cc85290a5a 0x125c40488110c92) (w 0x8ec1f787f90a22 0xb7a1c9c8130006 0xaac15c87f70602 0x11f45b1861488fb)))))) (q (q (q (q (q (w 0x2dcc2a286f10d52 0x12c426d80db0eca 0x1a0e2eb85110952 0x11ac2eb83970b31) (w 0x12a425986828b33 0x204c40489990b32 0x90c3fb459988d6 0x185c489854b1016)) (q (w 0x1aa447d847d0c22 0x1d9437886e9038a 0x12cc26d80db0a86 0x109428884a90962) (w 0x16cc2d886fa8487 0x1f1c40382c715da 0x203c4058591084a 0x249c2d8880c88fb))) (q (q (w 0x28dc1e483e10df6 0x11f448f86cd02d2 0xe641cb880b0b22 0x14b43c382430716) (w 0x166440784251332 0x1fe41c985fd08d6 0x202411d851107de 0x2de211dc0031026)) (q (w 0x1ae4388871d11f6 0xb1c28a8513166e 0xf2c2fc42438b22 0x164456d8927040a) (w 0x23fc1b24393884a 0x1e1c3fd8a010366 0x197c30b834f068a 0x1ea41c985c507df)))) (q (q (q (w 0x1d941c58b67020a 0x130c26584a9095a 0x164421282430966 0xe9c2eb880b101e) (w 0x1ff440381490bbe 0x204440688030f8e 0x201c56482c68a27 0x1fe4327864b0f8e)) (q (w 0x1ea228ac4250ca6 0x152e07f810507de 0x188c2b48a3914b1 0x12bc1c583930b33) (w 0x1bd438482050a96 0x130c26586b90eca 0x164428a84b3098e 0x16dc1c4880b07da))) (q (q (w 0x1ff440388090bbe 0x175c407842508ca 0x203440980030a26 0x1fe432588110c9e) (w 0x145611d88030ca6 0x150627d85411605 0x15042a383d3158d 0x1c6438b867912ba)) (q (w 0x1fe42e285cf0bde 0xfbc327880d0ca6 0x12bc07f81050f52 0x12cc40186530ff2) (w 0xcf21f7c4cb0eca 0x181c30485c300ae 0x1b342e2865f04d6 0xfbc1c583990726))))) (q (q (q (q (w 0x202c2c882430986 0x109428a83a70bbe 0x144c23785d7101e 0x204c3e387fd100e) (w 0x204432987f90006 0x200c327880d0c96 0x1a1458142438476 0x1ea434681430366)) (q (w 0x1e1c257876501fe 0xfb429d84b30996 0x11944058389058e 0x20240a485df0b6e) (w 0x203440987c7100e 0xb1e40785111022 0xdfc1f7c34f0a79 0x200c163851386fa))) (q (q (w 0xb1e29f880d0bae 0x1bd438482050b31 0x130c1f683930d72 0x11f41c48591098e) (w 0x5242ef84651016 0x204c3fe88071012 0x192c408864f101a 0xe2c289880f084a)) (q (w 0x175c4078425058e 0x203432987f90a7e 0x8ec401864b0c9e 0xe12185110006) (w 0x8ee28680c508e9 0xe0c28f83d9147a 0xb1e52f85528487 0xe4e25984e70b25)))) (q (q (q (w 0x127223ec38f0939 0x274409c451388a6 0x11041f54515826e 0x2dc2220c54f088e) (w 0x2d82223c37f0766 0x154c1f584010706 0x1484397454194da 0xc40285410a97)) (q (w 0x17345a545419022 0xfac1c1881116c2 0x1fc22c9c003100a 0x16660d587fb11be) (w 0x1a0e32687f9068a 0x153c407841f0892 0x17142a088110882 0xdfc001880516c2))) (q (q (w 0xf9c286468d8b26 0x11d400580c50d1f 0x1b6c48c469d93e2 0x10a42cc46db81c2) (w 0x1b6c3d481e30e82 0x6ac3fd83071686 0x1d941bf8b610b8a 0xc402859309ce)) (q (w 0x204c2a0868d0966 0x19343fc83451022 0x2d8434e85c9101e 0xdfc1be88110816) (w 0x204439788010b26 0x2d842e286828b33 0x107c1bf85411022 0x153c2248441101e))))))) (q (q (q (q (q (q (w 0x20142c9859909a6 0xc402854b0006 0xf4424f45419022 0x1cca1e8c4b309ce) (w 0x29b429088030bae 0xc40285410322 0x164e15c82ec8a97 0x15f417a8a010456)) (q (w 0x1c3c35b88ed06d2 0x23ac46f81c70e32 0x16662c887410ff6 0x20041b487051271) (w 0x71c38c838f0d6e 0x1fec47588df0b32 0x177c3a0880b068a 0x14dc3c3841f0892))) (q (q (w 0x1666407819114da 0xa3c07280e3045d 0xda4250857d0d36 0x1adc4c588ed0dee) (w 0x2b543968723040a 0x16440e183070c76 0x28b42e4c80f1016 0x1d942ef880b071e)) (q (w 0x12cc26984e71002 0x1fe440685990aaa 0x17f440986530c9e 0x148440185370f0e) (w 0x20142a0819114da 0x3622a5c54b0006 0x2d609b8139016a 0x2c622ccc4c10b91)))) (q (q (q (w 0x114c52d45c9869a 0x143454f833c8d07 0x1a3236dc1650d1b 0x1b6c3d48b2d0276) (w 0x1fe44f884530d06 0x203432786511006 0x139c2eb88010eca 0x102c22084b309a6)) (q (w 0x20142a0819106fa 0x1a362a581ab0006 0x1e1c3b285990ff5 0x16660ec81df03ca) (w 0x26fc3b2870f162d 0x1d44e6841501c2 0x202c1c785990f52 0x204c20585af0bbe))) (q (q (w 0x203c2a581ab0bfa 0x11243a0841f0d1a 0xc40285410322 0x1d9426086828b33) (w 0xdf44f881df0db6 0x2c8c1b346838322 0x1fec46f86830f52 0x194422987f916aa)) (q (w 0x1d042cc880d13e2 0x204c205854f0892 0x20142a0819106fa 0x203c2a581ab0006) (w 0x16642a746838d1a 0x1a0c401864f101a 0x1b322ccc003100a 0x194c3fc8095021e))))) (q (q (q (q (w 0x27841a288ea812b 0x1ea403a81970d12 0x11bc2ef880b012a 0x12a406d880d0ff2) (w 0x24e432786530e82 0x200c20f84490766 0x16644008b510a9e 0xc40281911026)) (q (w 0x203c2a581ab0a82 0x286c2f940958d1a 0x1acc47d89e10c72 0x10a418383690d62) (w 0x7943a087fb11be 0x2b422ccc1ab03c6 0x1c8c3a0863b03f2 0xe4c4e7898b00ea))) (q (q (w 0x3840d58591071e 0x203c25985990f52 0x2004409854b0d1a 0x254273876509a6) (w 0xc40285410322 0x2b745a187fa8727 0xf9c02c8a6b068a 0xf44596813b0a1a)) (q (w 0x6ac1be89f108a6 0x1d9426988010966 0x1fe4393819109ce 0x202c2ef880d0ca2) (w 0x1d942cc87a90726 0x203c04a84b309ce 0x644409840b0d1a 0x152c00188050a82)))) (q (q (q (w 0x27844758b44812b 0x1cdc21483690d66 0x20340d585d7101e 0x25429088030c9e) (w 0x1fec18381e30e82 0x77c3b2881303ca 0xe4e00188050a96 0x175c407842911d5)) (q (w 0x1d0458d868913c2 0x202c0d581f703ea 0x1ab41b245998bbe 0x64c346c6850d07) (w 0x1bbe18380df0db7 0x17bc38482730ad1 0xf2c20686b90bea 0x114c2ac85010c46))) (q (q (w 0x185c24086110c1e 0x1c6439686370c76 0xae45a086e30e02 0x201c18386ef0fee) (w 0x14440d583a70ffa 0x1e1c0a185990eca 0x16441c987a90a6e 0x202c2a585d7101e)) (q (w 0x644327880d0bbe 0x148440186530ff2 0x15040018805012a 0x194c3fc8a2d1026) (w 0x201404a85211006 0x149c1c440038006 0x43c25740958a56 0xf841f286cd0732)))))) (q (q (q (q (q (w 0x1ec0e7874084e7 0x25540d28ac50eca 0x6ac40087a90346 0x1c4c23682728727) (w 0x9ce404850b0a1a 0x3d440084bd0ec9 0x8403d86cd0212 0x197a1e5c1a3034a)) (q (w 0xb2416143e58ba2 0x2bc2206c2f305e2 0xf4e1e984818396 0x165a280c4251521) (w 0xb041c4811109b2 0x31c31586cd08ea 0x16e419e865f0596 0x142c28688090b82))) (q (q (w 0xc0b287131716 0xe3c2898a948a4f 0x12b408486cc8a27 0x2c7a295c92915d2) (w 0x15060d484af00de 0x1b34135865d0b85 0x140c2368541021e 0x594324880d0a56)) (q (w 0x11d2295c64d0ff2 0x143c3b281a901ea 0x10541e484bd00de 0x20041c78b130a26) (w 0x14aa289c98b137e 0x175c407851309b2 0x177c2b0880b02ca 0x16ec292864d0ff2)))) (q (q (q (w 0x192440688091332 0x1d02289c9bf1022 0x150c0d581c90796 0x1e1c28986e70a8e) (w 0x149c288852d0b76 0x19243fc880d02ca 0x204400187a90c9a 0x128a1e5c8051006)) (q (w 0x1a5222fc45f01d2 0x105c22b84230842 0xe4422f849d0822 0x133c1c44391871e) (w 0x154136445789b2 0x133e271838884db 0x2d3457d451389d6 0x2d92293c4530a4b))) (q (q (w 0xe4420b84b500ee 0x1084211838f08be 0x12341ff88e68723 0xf242818b2e8a57) (w 0x8ee11d85088a83 0x2c622a5c2d11631 0x1904323862d064e 0x12e43b285c70b1e)) (q (w 0x151c2a4847f097a 0x142a2b4c7fd100e 0xe44208459982aa 0xe461c786df0d9e) (w 0x17062c7863d1679 0x171e316830d0c85 0x15a2311c66d0d31 0xe444b187170dd6))))) (q (q (q (q (w 0x1f1c3fe88071626 0x271c3fb4391884a 0xc9c18b87fb0eca 0xf2411d4569966a) (w 0x204455283910d2b 0x28a1c8c801101a 0xe4440746df80da 0xd342ef880b0bae)) (q (w 0xe460018805101a 0x6cc0df894f0f0d 0xe463fc88050722 0x1c4c2e6833b0b85) (w 0x27c3a046e387b2 0xd92377c06f00ea 0x7f437781bf11de 0x1fdc06f834f00da))) (q (q (w 0x95412d87fb0eca 0xbd459a8327062e 0x1b8c1c485a90c8e 0x2c641c88b531716) (w 0x634404834d0692 0x20342ef85610006 0x204432687f90c92 0x17bc4074391900a)) (q (w 0x2c6237ac58f0b46 0x170c13285698ad2 0x1904323862d0cae 0x1b1c02583f10dea) (w 0xf2403b80790cde 0xe3c208841508be 0x177c40587c70ffa 0x2784373898b137e)))) (q (q (q (w 0x1e1c0d985470dd6 0x20244cc85bb0a5a 0x1444001880d1006 0x1d40368ace87e3) (w 0x65c132826b00de 0x17d406d85c30516 0x1bd440784af0b8a 0x168c1db83c5077a)) (q (w 0x24f222fc0030b1e 0x1d940fe87f70dde 0xc9c18b825504b6 0x9ac58c8b3500da) (w 0x18b432b85c304ca 0x150422f86410c8e 0x26fc4f083f11002 0x1bc437386eb0cf2))) (q (q (w 0x16ec3c381b30a8e 0x14444cc85290a5a 0x20242ef85610722 0xf2c0c688051006) (w 0x1924406864d0ff2 0x2a62132c0031022 0x133a135c1b901c2 0x9ac3b284eb0dc6)) (q (w 0xe3c2eb880f084a 0x20042ef880b0ac2 0x9ae25980031012 0xe4637185df0ac1) (w 0xc404826b08ae 0x19243fc880d04ca 0x204440283cb0c9a 0xdfc34a42659006)))))))) (q (q (q (q (q (q (w 0x90c1c783eb0822 0x66c139426b9002 0xab4038862284e7 0x1044209801b0402) (w 0x26fc17082df04d6 0xda407286ad12fa 0x1fec46f87f70eca 0xbd459a8317064e)) (q (w 0x15440d587c70ffa 0x92420f8441101e 0x1fe41a4834d1632 0x11243a088010c9a) (w 0x8ec1e480030a9e 0x203412183eb06fe 0x99440885210c92 0xfac1de86471006))) (q (q (w 0x153c324880d0486 0x200c00188110a42 0x1d447c401b84ca 0x2cd43d487fb11be) (w 0x1d0406d827305ea 0xef422489390c8e 0x203c00d839107d6 0x1544220854f0356)) (q (w 0x1fe44068521069a 0x2044205864d0c92 0x6e40182650006 0x291c26a82431695) (w 0x202440182650036 0xbca00dc8110006 0x90e0858071856e 0x1fea132c59f15e5)))) (q (q (q (w 0xe0c1f5426b96da 0xfe457a427386fe 0x3943fb42ad87ee 0xc5c19387650723) (w 0xd6c1ae8b188797 0x2044325801a87d7 0xfc61db84a88037 0x2bfa220c4710c29)) (q (w 0x20242db845f9332 0x150653f8546899f 0xfac58c84810f0d 0xfec284448185a2) (w 0x14a457f4405880a 0x10942e28aec8ac3 0x166c4cc880f15fe 0x12cc404858f0782))) (q (q (w 0x11ac20284568b6f 0x2da44ae8548880b 0x10942e087870e2e 0x166c2cf880f07d6) (w 0xe222e0c4b30c7e 0xfc44cc462387fe 0xfc64048b5108d6 0xd9417a86bd14e1)) (q (w 0x194c3fc83450ff6 0x7142a286f10d6e 0x129c288853b0f0e 0x5243b28aff1006) (w 0x136426e85cd099e 0x12cc402880908ae 0xe4229dc01b0006 0x184427587650572))))) (q (q (q (q (w 0x13dc36484530292 0x12cc32982a70ff2 0x177c2dd880b071e 0x6c0018621100a) (w 0x12a0a4c53b1002 0x5405786c706f2 0x1b9c06e89bf1316 0x15a206ec5430d92)) (q (w 0x144457f85cf05a2 0x177c405838f01ba 0xf042dd87650c86 0x52440184cf09d6) (w 0x1ff42d7853b1002 0x12cc40285fd0f8e 0x37600d80030c42 0x10142b041498e66))) (q (q (w 0xf2c2e442a788ae 0xb2415c87f705be 0x2c621c8c2f50556 0xe2457f83490ba6) (w 0x298a202c8091332 0x1d9407287f70b12 0x36c1e5840509d6 0x18442298487093e)) (q (w 0x1aa44c583910c1e 0x188425986f10dce 0x101640482a71002 0x1fe420285010a85) (w 0x20142db86430ca2 0xc00d86210966 0x52440180dd101a 0xb7c58e849e880b)))) (q (q (q (w 0xd94356897d1316 0x1d943fb81d1099f 0x1fec19383cb062e 0xbd41688b351632) (w 0x2bfc13e85c10c86 0x12cc40284050a22 0x200c15388010c42 0x2024001801b0292)) (q (w 0x1744470880e8797 0x26641c485b515fe 0x190c2c783c10af2 0x1bf432887f90722) (w 0x1b8436e86a912c6 0x183c2298487093a 0x202c166838f0c1a 0x200c15388010796))) (q (q (w 0x188406e880d0292 0xc00d88090966 0xc7c13540dd900a 0x8120a4cb19166a) (w 0x56c0d2426b8bf2 0x72c0df87870f52 0xfbc57f43918356 0x17bc0a485408797)) (q (w 0xdfc1e585c50b9e 0x1fe42ef8a4f06fa 0x200c3278653101a 0x191452888051012) (w 0x17b431086410b1e 0xd945788b188293 0x1bc435b848105a2 0xd921f7c2f50a86)))))) (q (q (q (q (q (w 0x1fec17a848112c2 0xfbc25e8765064a 0x10940a483f11002 0x19043228a51100a) (w 0xc00d80dd0c42 0xfbe16885c88293 0xfc61c485d115fd 0x183439384671332)) (q (w 0x168c2eb880d059a 0x20240a4880f0b36 0x6c06e86210c82 0x9f42a541498006) (w 0x19140a4851115fe 0x6c06e862114a2 0x15643c240dd8006 0x1fe20a4c38f0af2))) (q (q (w 0x1914329840587de 0x153c290880314a2 0x13943108641077a 0x374001801b0322) (w 0x2240eb81a48007 0x3760018aea8037 0x69a240c2590b59 0x1d0455d8089158a)) (q (w 0x6e40e787a90726 0x2d2a044c4970356 0xe4e00187ff0bc2 0x2042280c3d50475) (w 0x18ac52743938726 0x1fc366453b86fe 0x12f459c407f810a 0x152e59583888a83)))) (q (q (q (w 0x29722b0c3830a01 0x2d641c445698006 0x24041c845b79332 0x16ee04a850c8723) (w 0x14f22e0c90b0a89 0xa3c33845c986fe 0x3c40cb45cf851a 0x18ae1a28a008bf3)) (q (w 0x13f624f84fd0325 0xb34306846b0e4d 0x188400187ff0bca 0xe4c40980dd101a) (w 0x23604689b08c7f 0xae43fb80f10f52 0x127c40187f901b6 0x114c063864f0ca2))) (q (q (w 0x15a4166860d0c1e 0xc3ff86e71316 0x195e06e880d0c42 0x19443fc83911459) (w 0x151432788030723 0x203431f88010cae 0xc3ff881301ba 0x2a1231fc393100a)) (q (w 0x1d941ef87a90112 0x1ffc0828b270222 0x1cca044c0db0006 0x195e00187ff0bc2) (w 0x185c30782b90c55 0x1944489863b0ff2 0x18ae2c886e911f6 0xb3431583910a89))))) (q (q (q (q (w 0x195c40185e1101a 0x1ffc31f85691016 0x203c1c988050006 0x11bc08584ac8723) (w 0x203432884048c7f 0x18843228a5101ba 0xe4425983931026 0x237450f8b50880b)) (q (w 0x37440687271012 0x12cc202863113c6 0x201400187ff0722 0x11bc25643918726) (w 0xdf41c184ec880b 0x1af615e833c8d2b 0xc3ff85db0721 0x1b1e1a286ec8723))) (q (q (w 0x1522376c6b90e39 0x10a2f7c5ef14fe 0x11a4285409b8136 0x166623885988ddf) (w 0x2d82351c6a30a91 0x191a37ac3830ba2 0x1c062cf86fb864e 0x27da32bc6571005)) (q (w 0x1ea43fb8193120e 0x12c408780db0112 0x185c06183950d9a 0x2dec306861509e6) (w 0x24143b285e5059a 0x248c40983d50276 0xa9c28489d70a16 0x20245a8846b0966)))) (q (q (q (w 0xe4c1c88511100a 0x22600187ff0cae 0xd7a279ca7f0be9 0xc7c19283ef04fa) (w 0x2944322876507d6 0x278c25e862115fe 0x24fa18fc8010966 0x9f42ea89730672)) (q (w 0xc3ff865f0c1e 0x2e443fb43eb901a 0x142c545813b02ca 0x141c3eb86c687df) (w 0x1fc1c5841d07be 0xfbc2298471097e 0x107c3a086b70cf2 0x1fe42a48a770e5a))) (q (w 0x204c328862b1226 0x203c1f586170c42 0x37440682cd0bb6 0x20042b4880b063e) (w 0x1ffc1c986570112 0xe4428888050006 0xff 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425487),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,8296332496021207130562548075782162),(13,932332544577454225),(25,62870636635062723996123271),(31,954875282531164297),(34,515043509127709532471063355532),(37,827043686533867342118183862342),(45,61057026490673648194666635),(56,842273746773524627),(63,15033810976),(70,8080606252222658035858),(74,1026942225773822109),(77,7379494858986439647366),(87,3813882065134267505692918882532686877061300258),(90,534854176828936409132123234440),(92,116560246309013),(107,544757696257681158551681302668),(146,544759207414955676838149693580),(164,59487902321023029766053903818063274063),(195,14832279698),(200,133605763907758),(256,1324114368224616454),(258,194621209395299),(259,91819019944070),(260,94018043199622),(261,98416089710726),(262,124804368777350),(266,14315123789751604543522),(267,92918531571846),(268,95117554827398),(269,99515601338502),(276,16242262243),(279,1324087979945549830),(280,1067481768574460076),(283,100616656593031),(285,8929215044004330766538),(289,968376736504135827),(290,1040449725516931207),(291,1035927981128999046),(306,1121523315305275561),(309,282282369181081207639739269186),(310,837765199746654363),(311,1053937981860438154),(312,1053944578930204810),(313,15101239470),(320,1026926830194925743),(339,9187573048775831920855),(342,1121520016703463627),(343,11289920815357093109778),(351,837769598330101906),(352,1089971177462849682),(353,1089973376486105234),(355,8892357587952868163744),(358,15705358563),(406,1116998273120780440),(407,716158662750707862),(437,4316799350066922192914),(445,14794739153262386675778),(454,29319845686869884500394006),(457,1982638),(465,977398780709625990),(485,616567590515533094590562795707),(488,846818996955345678100475822111),(489,95664021446685),(498,134156593627341),(501,604188190270298284826105176238),(503,47524830034459826569914573468644073504),(504,75264598474123358255087816),(514,1094493471136465043),(518,8929061901822569136274),(524,86441553801710807428620317),(525,8302007728900404797600),(539,1026937277300465809),(541,1040450275608019079),(542,1085491220020134095),(544,1094498968963268755),(547,8929206035155875668169),(554,8929066404872709161106),(555,1121521666105204940),(558,8855486620552901755047),(559,9187573053174482428104),(560,12470512453668838203410),(574,12618036865563303231567),(576,1080992019110232241),(585,1094498968963555482),(603,122408203798455938494070850),(615,4949509608749678336012163389587478),(623,120960977551387),(633,1589832797848731696),(638,846837428425006340030243004438),(640,73148129640483477639520461),(649,1121521666105114777),(650,8154433759264942268552),(658,708168201471936029885886365727),(659,708168201471382084932696539167),(661,125359158403281),(668,125359158263965),(669,9187559539077065408725),(672,12618009843415447429145),(677,75264487762133718606119112),(685,102266796662930),(687,1117027414004367540),(688,8929215044004330725581),(689,1859759),(690,136355885244595),(698,29319845722928921511723030),(705,8597223194669492920498),(713,1094477526137757862),(715,972895730502123655),(716,1094495670428213395),(725,1117024664621465800),(726,1080992019110232232),(731,9187541523578440220872),(733,8412701696994047139994),(736,1697910392007360544),(739,136904768413877),(740,8265136760399987286172),(741,289712427268365160154757873716),(743,123616834470152191827386402),(746,1080994218401956012),(759,34156139369260888915312672),(764,10551929453568162258958),(765,8855450584058294812829),(783,1675403390463148084),(785,1026942225304133832),(791,837771247731761298),(799,1094493471136735379),(810,1783488131715776570),(811,1786030),(816,14351864145614343323654),(817,67707926288481080732336224),(818,14499438098204019736582),(819,14647012050793696149510),(820,3416349),(821,3579060201952221806617),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,4340945734233459909459250740641806),(826,3023169),(827,2810167),(828,3547423),(830,3350805),(831,3449113),(832,3547417),(833,226503757856800),(834,3383583),(837,1292563883072208918),(838,157784281120800),(839,70730278001249820706291850),(840,963869287847886934),(841,788217906391629963),(842,1117015867454570701),(845,3350823),(846,599233709292125307270466224332),(847,11326598117525976858630),(848,3350835),(849,36574286156395326617550880),(850,3449143),(851,1876188),(852,3547447),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,13208413754460270772294),(862,1094477525197996179),(863,711649014735487006),(864,1035908187906162790),(865,15052993570294320398402),(866,1089951383434608754),(868,29319845722928921377816598),(870,95667310641286),(871,3514703),(873,3187027),(876,1121530462130938039),(877,2398328948755641090070),(879,4219246330294658328979492876402824),(881,1058470171944526011),(882,1080944184179867760),(886,13761721485134651785282),(887,990912328840200339),(889,702641815480746012),(890,1117025764669882573),(892,2941281),(893,1121523865060974745),(894,3481959),(896,1121523315305160857),(899,720663361822507143),(902,1116972981198831736),(905,129207314784410),(906,8412683683694915035271),(912,1053922586415644778),(914,24181431293125797785845777),(916,36574286156398625823326246),(920,133605831123122),(922,120960976511003),(923,1080959577744744497),(927,837771247530205330),(945,684627416971264024),(962,9003105606939157643476),(973,8486340030308973068315),(979,8412526043962317013138),(996,24181431311140196295327758),(998,819735405792378934),(1000,837749804301860922),(1002,864771402066083904),(1004,927821796849270862),(1005,14315123807345938333762),(1007,981864992377716826),(1009,1008886590141939808),(1010,8633918497494601515146),(1012,23879015370781403396653070),(1014,238048629882912),(1016,4169450593402942259232),(1018,990912328303329419),(1134,1094495120471548102),(1136,12322934001327489499206),(1137,196819561537603),(1138,196819561537571),(1140,9150233644884560453681),(1142,3383655),(1144,1445673074652561430),(1145,9150621011627119288416),(1146,2810177),(1147,9150666047626010296409),(1148,19647110820264355939139598),(1149,3449209),(1150,3088705),(1152,7637735751472508313633),(1153,1292599621294161976),(1154,1026940026482163865),(1155,3088671),(1156,1544788004676763680),(1158,299615645461932312132019552281),(1159,36574286124865180886564896),(1160,12986944725439260139551),(1161,13872496542763753201752),(1162,2892063),(1166,3088743),(1168,69519986937908557633470598),(1170,1026940026280878283),(1171,34156139369251542462447686),(1173,14631256171),(1174,10551947470165694996494),(1175,1008885485730537503),(1176,871575682010008341325995057232),(1177,1094477525801844870),(1178,1013397337400287374),(1179,968374535870169230),(1181,34156139369264188121284678),(1184,1013416029701980302),(1185,995401077208334400),(1186,8412728728488691105946),(1187,1121523864993988761),(1188,136905506832562),(1189,2398292919958622093326),(1190,1013424278857842841),(1192,968361891486441614),(1193,968361891486449817),(1195,932341340871843994),(1196,963850593868234838),(1197,55314591967526261657600136),(1198,3514721),(1199,2892097),(1201,3481935),(1202,1085491219751575712),(1203,1292586425543950368),(1204,707150362641645626),(1205,6862904954082770862138),(1206,1026944424595808416),(1207,1026944423991443609),(1208,125359426871496),(1209,120410416455834),(1210,1013412731167121555),(1211,1026944424796749978),(1212,12885540928),(1213,1026944424327389391),(1214,3383607),(1215,4464634531777360625696),(1216,2629943),(1217,8302021240798932779168),(1218,3449175),(1219,2810143),(1220,26599578080260235488083990),(1221,3383639),(1222,3088727),(1223,1292563883072307222),(1224,2810191),(1225,824241204979908742),(1226,9150548936445525671993),(1227,1040432131183337622),(1228,125359158419656),(1229,9150593984536427307062),(1230,2892119),(1231,1121530462063755417),(1232,9150593972441799458873),(1233,963876435008340026),(1234,26599578080260235488051214),(1235,720663361889706131),(1236,842261101920067731),(1237,136905506881720),(1238,133606032556210),(1239,16309330098),(1240,986391133402873998),(1241,16309330130),(1242,842260551895662682),(1243,842269348257251467),(1244,932341340804694166),(1245,136905506963634),(1246,986376289995899027),(1247,3383631),(1248,2892111),(1249,136905507012824),(1250,2744607),(1251,29319661219450040407744537),(1252,2941271),(1253,15705260218),(1257,9003092100538791796940),(1258,116560313409685),(1259,990912328639307915),(1260,13208413754460270542886),(1261,1035923583082487942),(1262,16711983288),(1263,842274297670213779),(1264,3481969),(1266,8634062630277010899082),(1267,579422134822602597914417160330),(1268,8412701704141611303112),(1269,65289669010057027776749704),(1271,12986944727638752886809),(1272,8634067138824709456076),(1274,2028404384168011861222355525255174),(1275,13872496542762679066649),(1276,977380085656101010),(1277,977373487780929670),(1278,1116976274834137143),(1281,990912328639144095),(1282,986403778591932555),(1283,13872496542762075086873),(1284,932333094467453063),(1285,13872496541113814548536),(1286,1508759207657734176),(1288,7084261359569871495198),(1289,1026941125658230984),(1290,950347492976967827),(1291,2398328961401299927062),(1294,990912328639144083),(1296,15839494325),(1297,9150675061427435962580),(1298,1103514963975757970),(1299,2312442310028077872559061452996626),(1300,1013416029702013078),(1301,36574286084332234618626073),(1304,9150449786876590481433),(1305,8486470663288824971398),(1306,1013428127551529110),(1307,1094495120404332698),(1308,3449191),(1309,1026944424931451080),(1310,1058469622188753101),(1311,1026942225639637192),(1312,986375739636080782),(1313,1026944424662982860),(1314,1013430876397363357),(1315,1121521666642092236),(1316,120410617782426),(1317,13872496542762007986201),(1318,7084382990303103352984),(1319,75264635363109006095352008),(1320,136905573990569),(1321,1035929630799093894),(1322,8486326530506415587462),(1323,106115020226720),(1327,1085492869623087313),(1328,720663361889640587),(1329,1094477526070509718),(1330,123709555318944),(1331,9150598488137598763160),(1332,8412728728488221696160),(1333,1094477526070542490),(1334,123709823721632),(1335,1117025764334338265),(1337,1121530462131003561),(1338,1013397337668722827),(1339,12987016787981636993041),(1340,118211594494102),(1342,26599578134303431016529942),(1344,1094495120471548054),(1347,806231205188165770),(1348,10551929440923711389721),(1349,1094498968359362743),(1350,1013430876196315281),(1351,16926990841650492131688462),(1353,1099010266179010764),(1355,1544788004408262688),(1356,29319698144468883111936022),(1357,29319845686895725909377038),(1358,1026944424662892697),(1361,10551803340134145040406),(1363,5756068777307792465944),(1364,716156463458951310),(1365,1099011914909311159),(1366,986376289995956366),(1367,5866758253904959512715),(1368,29319698112943136233275424),(1369,1544765462205054998),(1370,26599578134303431016497166),(1371,13577312604388730871887),(1372,26599578080272879938953242),(1374,8966176068551893532811),(1375,869295894494970001),(1377,986403780672577675),(1381,6825840306605026451488),(1382,824251651682672790),(1385,4464580488581832179744),(1387,932332544376094859),(1388,981902380739747991),(1391,136905506963666),(1392,1013428677374058641),(1393,123708816728209),(1394,87421510336545),(1395,914318695958003851),(1396,118761685926023),(1399,8486475169637500305608),(1402,1121520017039089872),(1403,123709823778905),(1405,10551929453568162258970),(1406,130307229155533),(1407,136905507045596),(1408,1053937981860438159),(1410,11437373169657520209951),(1411,62870046267194771252543623),(1413,133606502310101),(1414,123709354016928),(1415,806232304901111955),(1416,1099008066753142984),(1417,100949475365906288218857546),(1418,87971601760395),(1421,10551893412126692425745),(1424,34155069322960886986653713),(1426,1094475876803010707),(1428,9039449580055466278944),(1430,26599578134303431016529945),(1435,500915750973232424705161973518060919259202),(1437,1657454962584387664),(1439,36573216146123571549315086),(1440,238048629948448),(1441,188570606698528),(1443,720663361621205127),(1444,990912328102273183),(1451,26599578134321574636158998),(1453,120960976576587),(1454,34155991687204313848217632),(1455,13208337187768711700559),(1456,1117025764334338260),(1459,972895731106177177),(1461,184172560187424),(1463,1441205211435040793),(1464,8929206035155875692742),(1467,972895730300870809),(1468,113652751966364216383438932),(1469,133605831139541),(1470,133605830860978),(1471,1040449725516685447),(1472,1974499),(1473,3579082729848245256224),(1475,8966104026352293486731),(1477,1058466873409495179),(1478,6775144348107096136484854834585618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea044c45b093d 0x3763a081d306b2 0x1c1a18fc90516ed 0x52c0a686cd1202) (w 0x6fc3b287a90036 0x6ac1ac87fb03a2 0x1e1c06e83d30f0e 0x1ffc402807f07a6)) (q (w 0x11bc254407f8006 0x41c0d140dd872a 0x1ea406d808c8723 0x114c23883d1093e) (w 0x1fe433c898b07de 0x244c328872d0e46 0xb3440783eb0c2e 0x20042f285db1016))) (q (q (w 0x64427284d31026 0x12cc0d5880d0726 0x14842a785530bc2 0x1fc139897b0cae) (w 0xe40480030ffe 0x25c203fc62d0c89 0x2362aa855309ca 0x291a0c8c0df151d)) (q (w 0x148421e4273886a 0xf4607e81a68727 0xf4e01380c1040d 0xfae2ff85b10409) (w 0x20a21f7c0870fed 0xfbc0d2445b8c9e 0x12fe0a587cc87df 0xcf2283c307105d)))) (q (q (q (w 0x26fc20a456984d2 0x12fe0a684be8c57 0x195e26583071705 0x1b1e0a281470cdd) (w 0x1b3629a85310711 0xcf2381c1650a1d 0x343e647058596 0x1c1e0048825001e)) (q (w 0x1832384ca9d03f5 0x1574385c48f090e 0x1c5e24384728e23 0x142238dc99d1221) (w 0x2692393c50d018a 0x7640d2472f81c2 0x2b623a0c14f0e67 0x27042094787890e))) (q (q (w 0x1bb63768b788f53 0x154a383c8250e0d 0xc841b747c7887e 0x15f23fcc2a30faf) (w 0x15f62c8863b123a 0x2a412f83c50089 0xad4312860e808b 0x200e0f0836e8c4b)) (q (w 0x1ae0c5827b00d5 0x201618d83210e0d 0x187a403c1430329 0x1e0a38ec2c50e3a) (w 0x21420e48098392 0x26642854085873e 0x202e16782c0873f 0x20361c4848d0a15))))) (q (q (q (q (w 0xcf2407c1091481 0x2fc10548df85d2 0x1434244862291cf 0x4244de46238a1e) (w 0x23be2368a3291d7 0x185247fc8fb0c6d 0xb3c30a490188d6 0x1852167c46b0c1a)) (q (w 0xb3e23582cf057e 0x2032485c26708a9 0x12c42568a49076a 0x245e0e38366901b) (w 0x1d8a331c1630cc5 0x69248cc7710212 0xe5c1c4491b82c6 0x247e19c860e923b))) (q (q (w 0x12ba491c9dd118d 0xb32494c3c1076e 0x18f432f45878b0e 0x266428683fb16c2) (w 0x8a42c689290712 0x10ee21d80250046 0x18f60af80c10351 0x24e60a8852d0a19)) (q (w 0x24f6086810712b1 0x2b0c23a84890a19 0x140058118927f 0x255630b8912929f) (w 0xbc4176810d11cd 0x2676166860e92c3 0x26961c48467073d 0x26f62aa853112f5)))) (q (q (q (w 0x273607a80fb0fbd 0x17602e806113e9 0xafa030c6211555 0xfe416585c3066e) (w 0x170a1fcc5cd0cbe 0x273e32f8503066e 0x16e432e83390a19 0x1e14321862f139e)) (q (w 0xfe41c484570782 0x1884307860d018e 0x135c19445b98e16 0x273c1a287850796) (w 0x8842b88923057e 0x18c438585b9044e 0x183c30680c707f2 0xd343d343cb8c42))) (q (q (w 0x190431782c90ade 0x31c1e5864514a2 0xb26310860f0c1a 0x1eb41e5c4290e49) (w 0x10521fcc8350e8a 0x10a42fa45b9871e 0x1c9613480028cbb 0x15222f7c4250bdd)) (q (w 0xa3d4c4250f52 0x3c424f49cf8bc6 0x1ebc0de874693a3 0x5043c849e390a6) (w 0x2c4a4f6c8350f66 0x1ef43d987af16d6 0x104a4f9c7b50f82 0xa7c42f49f5884a)))))) (q (q (q (q (q (w 0x2436249ff8eb6 0x22500c8c3001a 0x2802507c2990526 0x1e9a50cc2990526) (w 0x1f4250dc2990526 0x287e41f800d0012 0x69a516c1650679 0x269a517c0fb011e)) (q (w 0x179c1234a4182be 0x17a44f842478512 0x287e0078a1e94b3 0x1eec004800d0d7d) (w 0x1f5252dc7bb001e 0x215c004800d001e 0x29c62ee885c94bb 0x29ee11e810105e5))) (q (q (w 0x1f5253fc5e310b5 0x5740d44a83811e 0x23c10d4a8581ea 0x22c5414a8f8116) (w 0x69a548c7fb1507 0x18e254acb67025a 0x24c4ed45c18b82 0x1f524edc1a71412)) (q (w 0x1fea504c15d02c2 0xe3c42747fb8bce 0x76c5a34a9f90b2 0x2a9624484729543) (w 0x175255dc0390261 0x9f432f4ac18bba 0x2b1e04781a8958b 0x2b262c685df0451)))) (q (q (q (w 0x2b3e06382870679 0x2b4612a82510511 0x2b5621384331105 0x20ec0b0815d0fc5) (w 0x2b6e0ef81a695b3 0x5ba54ac0fd1529 0xb0c0ea8a9508d6 0x1c53d8a2f011e)) (q (w 0x158c3074a7b8616 0x2b762f48a32952b 0x2bae0e784331219 0x28ca56ec5e715b9) (w 0x22c0084aed88de 0x1e9a578c08f010e 0x2bce45d8757052a 0x203a57cc10f158d))) (q (q (w 0x2be4104846d13ce 0x203e134826702ca 0xbca4f3c2870351 0x31c19e4b03847a) (w 0x2c5e1fd8a429613 0x22258cc38f1035 0xe3c41340899212 0x18542f282cc9213)) (q (w 0x4dc4fc812e963b 0x4ba4fcc0fb006e 0x28544f24b1f84ae 0xc8c1b74a158016) (w 0x12b457481149647 0x2cae0418288964f 0xe22597c29b046a 0x1172598c4430892))))) (q (q (q (q (w 0x117632186450782 0x17c2599c4250a8d 0xf409845f18b22 0x12744c88410966b) (w 0x2ce602b816a9323 0xe2259eca5f0a9d 0x56c285444b8896 0x2dc400383a4968b)) (q (w 0x13045154b4b88ee 0x2d3618982ec9457 0x2d3e42484c10ed1 0x2d4641784c10ecd) (w 0x2d4e25d84c10ee9 0x2d4c3c084bd1169 0x222c265877096a7 0xa64187836e96ab))) (q (q (w 0xdfc1c1845096b3 0x2d4c5aa889696c7 0x22bc25e877a96a7 0xbb405f82c296ab) (w 0xd4452d42c385e2 0x2a744b24b6586aa 0xe3c54c496586fa 0x15bc277864096cf)) (q (w 0x2da61c08573070e 0x24bc39e81d30f71 0x20ac212881a925f 0xa84151870696d7) (w 0x2db629189448543 0x1f325b8ca430aa9 0x8c23e6c0f501f6 0x129c3c3423184f2)))) (q (q (q (w 0x1e1e088893c84f3 0x278a402c3111009 0x7cc3fc492f925e 0x1f3607e87cc8ff3) (w 0x1c723d3c00f0f4d 0x3ec550471d8c06 0x278e0898b02927b 0x14ea223c3bb088d)) (q (w 0x277422e453b870e 0x27e610f89f888bb 0x296250ac15f1429 0x8421d4a598bc6) (w 0x242e005890a8877 0x195a4fcc00713f1 0x1453d465783a2 0x20fe41f8a1e94f7))) (q (q (w 0x5ae002800702d5 0x287e3fb85e7104d 0x1fda550c5110a15 0x1641384b038bc6) (w 0x1b6652386d896e7 0xbc25bac5dd0ffd 0x52c1c84b778042 0xbc411f845c96f3)) (q (w 0x2e260e2878c970b 0x1fd25c7c14d0349 0x153a4d2c9a51332 0xdfc1c1848908a2) (w 0x2e4607e81a288a3 0x25864b0823d040d 0x2e4e3a8842910f5 0x235249ac0871269))))))) (q (q (q (q (q (q (w 0x1c325cac8c90b22 0x231c004800d001e 0x2e662f48886972f 0x8325cdc1630f09) (w 0x15b4004800d001e 0x2e7e15887a6973b 0x345d0c00f040d 0xb325d2c33f1747)) (q (w 0x2d4440e4ba78bce 0x2eae2c886369753 0x5d406580cd00b9 0x11ac306405d82ee) (w 0x5d62358ae88197 0x5de09f813d0cdd 0xbba5d6c15b0a19 0x2ebe15c8593004e))) (q (q (w 0x12b425883b5147d 0x2ece2f289f09763 0x191a5bbc02316ed 0xcf25dac3bd0776) (w 0x114c5504bb7817a 0x2ee61c787b29543 0x1452057c38f015d 0x7dc1b7855104ae)) (q (w 0xc840fb836e9777 0x2efe1918642977b 0x190c5df831d1739 0xc3418b8b9c863b) (w 0x125c0878918977f 0x3400487209233 0x8225e0c8bb001e 0x1f625e1c00f0012)))) (q (q (q (w 0x21f4007800d0012 0x19242a288b2978b 0x2f262ee8002978f 0x15425e5c6210c85) (w 0x19244214bcd92e2 0x37c3b84bcf8c9a 0x243f14bd181e2 0x425e9c00d001e)) (q (w 0x1ce25eac6f30392 0x20725ebc1c9038a 0x2f465e8876701c2 0x2f660da81b90ea1) (w 0x2f4a5edc00d0021 0x243604bd39156 0x1b0645b800d001e 0x203245bc00f1401))) (q (q (w 0xf0446e480d88d6 0xeec46e4a01876e 0x3c41704bdd8766 0x2f8601081a297bf) (w 0x2f8e17d81b706c9 0x10a350c6a10e3d 0x1902021c3bf013a 0x9b204ec5730ade)) (q (w 0x9b62e186e30bc6 0x12b22e1c2b90c21 0x16fc13746e3817e 0x77c4a645bf8ac6) (w 0x25361838b6e8e3f 0x2dbe517814d12b1 0x1d025f2c29f1001 0x52c4d34be7810e))))) (q (q (q (q (w 0x2fa606d8a62934f 0x28725f5c4b31221 0x21c0d24bed88e2 0x2fc60a68a6097df) (w 0x19122cdc59b0c85 0x178c4484bf389d2 0x2fde2ee889297eb 0x15542a885311661)) (q (w 0x2fe65718a9d0a63 0x6c4445874d0f26 0x22340d581bf0376 0x19725fdc1b70ee2) (w 0x269c3c9465d8522 0x25640e681c70ee2 0x21c047808b0e9a 0x1cc42394bfd8356))) (q (q (w 0x2dbc3c94bff8c2a 0x2f40e681c70ee2 0x2ff40d581a7034a 0xe0c28f850096df) (w 0x2ff611582888a03 0x2242600c4351539 0x300e41b85e30ca2 0x2a72602c5e910ed)) (q (w 0x13845984c078802 0x1f5a604c5510aa6 0x109448647d783ba 0x197c20f8b3a9817) (w 0x2cee25986170a9e 0x154c2aa8535148d 0x300e60188008a6b 0x154a606c0c7057d)))) (q (q (q (w 0x30460f18c0f889a 0x1f1a609cbd10f69 0x301c5374c1583f2 0x301e29085530aa2) (w 0x305e3068471057d 0x1202222c4450895 0x112e4d58bcb0782 0x18b42d683c10c89)) (q (w 0xacc5be44818b8e 0x224432888368567 0xb2c16882ec8c5b 0x110615d84409833) (w 0x200260dc2330585 0x291c2a84c1d8bce 0x30862248970983f 0x2002604c1f51811))) (q (q (w 0x1e4a5b7c7b516de 0xbf43c44c23838e 0x1a7e34f82ae984b 0x309e1b883750945) (w 0x1a7e10180b10d3d 0x263e078898f15f5 0x85227bc4f714f9 0x10943ac4c2985ee)) (q (w 0x191256acad50e96 0x39450b4c2b8cb6 0xf042774c2d85f6 0x30be3228643091a) (w 0x141e4fe85070ecd 0x27f64fe8a310ed5 0x125c5e880e50ec1 0x2f0e0068bc29463)))))) (q (q (q (q (q (w 0x5b6007800d02d9 0x30c6325864f11a5 0x30ce1a6834917a5 0x230a61ac2c50d3d) (w 0x193c4574c379366 0x220432488849873 0x22de46188b6910b 0x193c4404c3b8c92)) (q (w 0xbf43a14c3d90f2 0x192446b4c3f8eba 0x310e10382ec9883 0x2cca622c6491175) (w 0x228a279c42509e6 0x1b0a623c79f0286 0x21ba624c51b0a32 0xdaa625c8670c9e))) (q (q (w 0x8e41614c4d8166 0x15ac2b386348473 0x13de27d84f68acf 0x1b9c33c898b09f9) (w 0x13dc2a244fb8de2 0x8345ff44f789f6 0x228432488a489f7 0xd2400644fd9862)) (q (w 0x240078bda8ad7 0x310e1058c4297b7 0x1f0a627c0630141 0x74c39d4c518c92) (w 0x262c0574c538396 0x12ec31d4c55937e 0x193c4514c5785fa 0x2040cf4c5991a2)))) (q (q (q (w 0xd1c52d419f81f6 0x14ac0c54c5b8696 0x309661287a298bb 0x317e40d82fd110d) (w 0x318638382fd172d 0x34004800f0de5 0xd741ad883e98c7 0x2abe0a68aae98cb)) (q (w 0x34004800f0dc9 0x1e460e5879098cf 0x1f52634c1b30f19 0x19445e04c6b82ae) (w 0x19444694c6d907e 0x2242637cbcf108e 0x2c8244ac8950c92 0x22021e7c3cf0286))) (q (q (w 0x2e72638c8350ca2 0x201a639c35706a6 0x31b2403c51712ce 0x235263ac35706a6) (w 0x1eb263bc8490ca2 0x1cea63cc7bf0ca2 0x229a63dc1b3037a 0x227a63ec8d50c9e)) (q (w 0x32064648c7f8c9e 0x320e40a86511051 0x202663d88090e79 0x32163d686530f6d) (w 0x1cea643c1af0f2d 0x1d3a644c7450282 0x2172403c73b100e 0x211a645c77d03a2))))) (q (q (q (q (w 0x1daa423c64b0ca6 0x2292646c1bf0372 0x20e642388390c9a 0x211e0df81d10ec1) (w 0x22963b986530ed1 0x323e40f86531029 0x13de07084bd09ed 0x3c00680090fbd)) (q (w 0x6e40d9875e9923 0x1d840e287829927 0x22fc6334c939926 0x32561c788ca98cf) (w 0x325e3b784cb110d 0x3242628cc510f7d 0xc3403f4c91913a 0x32663a98bda80ff))) (q (q (w 0x2f5c3af81cf0e75 0x6000846097af 0x151c64b842511ed 0x1d8247bc53f0a8a) (w 0x1ce264bc1bd039e 0x325e64b873d0372 0x22da64dc9230f4d 0x1e9c4dd4c9d86a2)) (q (w 0x2b141a98c73193f 0x16a42774c738c42 0x32865e589ab0e16 0x328e46886511089) (w 0x2322652c02114c5 0x23da653c8410ca2 0x4ec2888193122a 0x12c247bc50f0a12)))) (q (q (q (w 0x1624166458b8b16 0x8e610f8238922b 0x2e82654c3fb0a19 0x18325d0c00d0012) (w 0x32ae31089ab04f2 0x21e641a865310f1 0x21fa22ec62108b9 0xd445ed4cad8b22)) (q (w 0x2f6e0de8c7b0ea6 0x2242631c79918c5 0x1ec48d4b5596aa 0x31ee0868b469237) (w 0x11ac0b189b31019 0x32c60af8390995f 0x2462021c01d0085 0xb6c518491981fe))) (q (q (w 0x31961a78c649463 0x2fc263ac34518e9 0xc845dd4bf183ae 0x114624384509777) (w 0xf3a5fcc1e717f1 0x159c37643cf835e 0x1760e0805c8ddb 0x25922aec55d0c19)) (q (w 0x189c4e949658702 0x9b62e6826c93a7 0x24fa659c4270825 0x41c1044cb580a6) (w 0xe0c3474cb7821a 0x1a3e4f284750912 0x32e63a785170e75 0x153a5dccbb90f79)))))))) (q (q (q (q (q (q (q (w 0x19343b44cbb8a42 0x32245964cbd8efe 0x19443b44c89967e 0xaec59c4cbf8ef6) (w 0xaee30a850b0a12 0x33063a286530e9d 0x13c2661c0e11545 0x20da586c555161a)) (q (w 0x6d439d4b4f969e 0x2a9e5538760998b 0x331e1a0833f172d 0x147c5988a9d0aa9) (w 0x331228ecc090a3a 0xb1a662caa7035a 0x2192163c55109c2 0x13043bd4c27984e))) (q (q (w 0x14842a94cc99122 0x333614c80029997 0x20ea667c2b70415 0xa41bc8370976) (w 0x321c3dc4cd18bce 0x11da404c8090ea2 0x87c60d445188a2 0x321e2f188129837)) (q (w 0x142211cc30f0471 0x6b43d04cd388d6 0xc3c60d4cd58efe 0x11ac29082ba9837) (w 0x2104329889e99af 0x1e0c0e0873c99b3 0x31ba553ccc5154e 0x331600185e3068a)))) (q (q (q (w 0xa2462184531409 0x66c0ce810d093e 0x8cc4c582f101b6 0x272c63686e70532) (w 0x6ac56a85490c5a 0x1944457419b83c2 0x66c502c83b033b 0xd140f281dd16a6)) (q (w 0xacc2f48b2506ae 0x331400185e3059a 0xe1c5cd89608337 0xa0c14081a50ae6) (w 0x2c94166819b06de 0x66e0018cc50bc6 0xd5c140c5e318d9 0xd140cd8309061e))) (q (q (w 0x12ec5e9419b8006 0x22da141c691172e 0x22ca184c83f0c9a 0x22c241fc83b0c9a) (w 0x2c9646c88930976 0x2e6e46d864d1091 0x336e1c784251531 0x22ba66ec83b106a)) (q (w 0x3374328888119b6 0xbc41198c6c99b7 0x38465f831106ae 0x31e46538cdb01b6) (w 0xb3415981ab0c5a 0x20dc4244cdd9946 0x194425d88ae906f 0x337441b8c770c5a))))) (q (q (q (q (w 0x14345b9828899bb 0xa64119813b00de 0x114c6368a7d1912 0x148407082bb06ae) (w 0x18b463c89cb197e 0xacc2f181ab18ee 0xb340fc81f703e2 0x33142f185e919ba)) (q (w 0x2dce1a280030336 0x2d3c63b86511991 0x33740fb8b73169f 0xd1466285e30bd2) (w 0xdba0cdc19b0006 0xd141404b738532 0xd4c001835716b2 0x78415d419b8336))) (q (q (w 0x151456a851103da 0x257450281ab0a92 0x164430b86350e56 0x272c653846b0196) (w 0x178c166834518ee 0xc66285e90336 0x7b640688a683c3 0x178c1a281e11945)) (q (w 0x2d6463641e18006 0x784140c35306ae 0x78600185e3068a 0xee450d82610f4d) (w 0xba41d283571402 0x23744d984ad05ce 0xacc235890102ea 0x178c4e542b38c7e)))) (q (q (q (w 0x33142f482b30577 0x66c2f182cd068a 0x7860f084b30006 0xd146628cd71395) (w 0xc0cd85e3059a 0xa040f081f103ca 0x2f2400185e3068a 0x6f453b419b99a2)) (q (w 0xa061f08a3683c3 0xace64688470f5d 0xe424d9c1cf0e8d 0x74c5784a1b82ba) (w 0x7443b14a839506 0x6940b08a0915e3 0x286c15981ab1506 0x1da250dc1ab0566))) (q (q (w 0x298a5acc83103a2 0x17aa490c2b91242 0x2952644c3e107be 0x69a52ac2b70216) (w 0x33160d580fd1506 0x3dc4ef8a5300e1 0x335e0ed89a894a7 0x264a4d4c9a91989)) (q (w 0x6ac4d44cdd820a 0x2aa60438aa89353 0x192466fc5e311a1 0x5642dd4ce191ae) (w 0x2ffc32d850c82b3 0xcf416680591556 0xd342b545bb957a 0x22628b80888ad7)))))) (q (q (q (q (q (w 0x286a671c08703fd 0x2b442c94ce59352 0x5a4027816d0466 0x99c19e8349069a) (w 0x192442d416d8572 0x214449f83e119cf 0x226427885f0112 0x31aa2ddc2b90b75)) (q (w 0x1ebc0d9878d02a6 0x2c2dd4a099412 0x31ae15c8bfe8b77 0x2252622cc451185) (w 0x33a6005893f07c2 0x33ae0ae814f0de5 0x143422985110ae9 0x26cc3b545758a1e))) (q (q (w 0x1f4432987de9367 0x12ec2568c0299db 0x7143b54cef8966 0x5340d3878d01fa) (w 0x1eba678c04f0356 0x1e1c4c94c6998d2 0x2243c6478782be 0x22600585bb069e)) (q (w 0x214442d83e10ae9 0x22441886530ca2 0x6a406d8937109e 0x30ec57940898116) (w 0x178c14480970536 0xd241a682e903fe 0x99c2dd833d069e 0x302c43c40978016)))) (q (q (q (w 0x336445285e1060e 0x336c6534af39396 0x2bcc2ba83e107be 0x2d4c04480971806) (w 0x24dc0d280db01fa 0x14fc0cd808b0352 0x178c67340898006 0x99c19e82b910be)) (q (w 0xbc40828738812f 0xa44144807d196a 0xd941b382f50516 0xcf415c800b129a) (w 0x1754511494d84ce 0x142c1ed84631447 0x12ec2888ce90a1a 0x1ad44ae85491666))) (q (q (w 0x17a44428425129a 0x311427e856b0466 0xd3415c80970bc6 0x25e0cd8267067a) (w 0x8ac17882f506c9 0x194453f494d93b2 0xf7c66d4a7f9062 0x2bce29f857507c2)) (q (w 0x17c261dc5e318f1 0x8bc146857b07d6 0xc0c10a86970dee 0x1984332866f060a) (w 0x23942b389130c76 0x23b44f088fb11c6 0x164437386eb0dd2 0xf841ef8c7087d7))))) (q (q (q (q (w 0x151421285110a1a 0x3a41f545678a92 0x159c0238af301de 0x23962f18cbe91c7) (w 0x31bc46187131209 0x12c42bd846b0bfe 0xbc41c5822b095e 0x300c4728105129a)) (q (w 0x18ec17a830711c6 0x1adc16d85911226 0x23ec37388ed0de2 0x329a2b3c5670dd2) (w 0x30ec2b3857b8bc6 0x31ba2b3ca7f0576 0x33bc23585ff8bc6 0x300c15d88e5020a))) (q (q (w 0x25c2b384bb0996 0x226001819b0112 0x13f204bc4650c21 0x5a40b685678bc6) (w 0x29fc471c16102ae 0x2aac618494d90ae 0x15b42b9889d0bc6 0x336a471c16911c6)) (q (w 0x31c2579c5e90bc6 0xfac618c549084a 0x2bcc63c80ef01d2 0x300c29f85e90bc6) (w 0x41447b40e985b6 0x31bc2358add01b6 0x15c2f485e318f2 0xc47182bb02c6)))) (q (q (q (w 0x12ec07440ef8112 0xaec0b180ef1806 0x238c023819b129a 0x238c2bd80030112) (w 0x1d8a044c0030112 0xadc19e40e999ba 0x31ac36240ef84d2 0xfae10687df0c96)) (q (w 0x1f7e10582090679 0x194447bc5e30e41 0x474198494d8fa2 0x3a462182170436) (w 0x2bce3ef894c81d3 0x15cc03882331785 0x31ae5458aab0182 0x336e42d864910bd))) (q (q (w 0x33763bd86490efd 0x30450e85110cae 0xbd456940f781ee 0x12ec15b80f705d6) (w 0x31145e1823319b6 0xd3463584fd112a 0x3bc19e8349059a 0x194c42840f7856e)) (q (w 0x110463742eb9062 0xaec2f18ce7859a 0x311207bc59101ee 0xd341198bc318d6) (w 0x1c419e8349059a 0x1c608582b701de 0x339c28783dd1465 0x42c03882bb08da))))))) (q (q (q (q (q (q (w 0x192463588cc8577 0xd2416688c9069a 0x15ec15b80ef067a 0x66c57982bb01ee) (w 0x29f207bc0890006 0x2a2c229820717d2 0x192447b42bb841a 0x59435f82bb0d8a)) (q (w 0x4ec4ac83eb0976 0x2a2a074c0e9129a 0x3140b385670ac6 0xbd42ac87288577) (w 0xbbc30a86170456 0x17fc1f5c61105e6 0x185c565457b8b22 0x1934466861105de))) (q (q (w 0x33bc2bd88591082 0x30c05e80c50576 0x66c04480f701d2 0x6fc3c140898006) (w 0xd3c074cc690396 0x1eca07bca1b1352 0x142a2bdc84d037e 0x6fc3de45ff8a5a)) (q (w 0x7443af472990b2 0x3314678814d0396 0x27ec09748f78016 0x6fc35f49a98266) (w 0x3a4504815313f7 0x27ee4fd87d49437 0xe461c886931299 0x25363ea8cc515e1)))) (q (q (q (w 0x20e466c859107d5 0x30c05e80c502be 0x33941c888f7129a 0x6fc61d43918356) (w 0xbaa07bc0f714fe 0xe4407b43eb837e 0x226001819b0112 0x99c19e82b919c1)) (q (w 0x21143288cde81ef 0x310207bc0f70723 0xcf416688d118d6 0xadc0778349069a) (w 0xc07b83910dca 0xaec37240f78112 0xc07b839111c6 0x22c49b40898112))) (q (q (w 0x21242dd88da81ef 0x235247bc6530c96 0x236c49f864907c2 0x23dc453800b0b76) (w 0x25366438c7691ef 0x3bc40948f791ee 0x229c63e86531092 0xd246354a7f8e1a)) (q (w 0xb3446a864911b6 0xcf413a881301de 0x22447b870d056e 0x2ccc4e08b129597) (w 0x14441e483dd110e 0x2e6c238850b0a1e 0x1c3453f8acb18ee 0x233c46c889711ee))))) (q (q (q (q (w 0x2af446d48f78112 0x31f4329864b1092 0x178446a4a7f914e 0xf7c51b88db0c92) (w 0x11ac32488da957b 0x2b2e5c5850b11aa 0x99c14482330ad5 0xa443ae881300fa)) (q (w 0x1bc435b83670516 0x221c56585111666 0x2af653f88c7157a 0x2af463b82811735) (w 0x1c452a428194fe 0x2e6c32981ec80e3 0x1c3408580711092 0x236446388f70502))) (q (q (w 0x1c60cd808910c2 0x7b60ae81610e19 0x294a140c8e31025 0x1e04140870d0576) (w 0x7b43e2889709ee 0x7b604488a700e2 0xa0438682bb14a9 0x7b6044807103da)) (q (w 0x7b40b381690e19 0x2244a680710112 0x2de45f8870c80e3 0x6fc3d1875d0f8a) (w 0x1c40d581cb03a6 0x1c60cd808910c2 0x24fa044c03b0145 0x1dfa0f6c00b07c2)))) (q (q (q (w 0x4d2044c75b0112 0x2132140c3b50772 0x192446442bb953e 0x2f2403843b9919a) (w 0x169c01f83c689ef 0x86410b8c6c807f 0x125c0b18786878f 0x30c06286148b4f)) (q (w 0x1c8432887d08f0f 0x74c0e887389027 0x5840e58cea919b 0x55c50d48e39412) (w 0xfac64248f781d2 0x28260e586f287d7 0x314c3c681c90e8d 0x294e21c854e9437))) (q (q (w 0x2c4252ac1b70edd 0x2b5a2e6c37d0b9a 0x99c19e4a7f82c6 0x25e3138096957b) (w 0x24fa565ca251525 0x142249fc00b02d2 0x57c3774ad787b6 0xe0c1fd823a8ddf)) (q (w 0xbcc07e833095e3 0x85c103820b1886 0x58c3fa421b8436 0x23be08588ee8feb) (w 0x2bce1ed81690a19 0x2b9e0b18ae70a19 0x27c250ec46d1439 0x10045374ad795ae)))))) (q (q (q (q (q (w 0x24fa5c5c4d51486 0xa445ae4b9b87be 0x28c65188c1297d3 0x304e21a89d312f5) (w 0x1ce2620c1271355 0x43c5a34c53838e 0x31a6407833c968f 0x27c2635c0ff1551)) (q (w 0x1cea642c38308ce 0x1012643c1c3039a 0x314c3af44058212 0x12ae1cc84aa98a7) (w 0x183a48ec91d11b9 0x29363228a51149a 0x20aa662c65d0ead 0x337e40d87430cba))) (q (q (w 0x1542672c4d70aa1 0x5843724ce983be 0x290c4b64ceb82ba 0x33c61d984a892db) (w 0x152a679c40115fd 0x58453a4cf58872 0x314e6438c5294eb 0x12ba67bc9fd102d)) (q (w 0x1cea67cc0250042 0x1efa39dc1bb0362 0x1ee267dc7b70c9e 0x2f6664b877517b2) (w 0x21ea5edcbdb17a5 0x6fc42d457b8af6 0x6fc4284c97915e 0x33fe0e9875699fb)))) (q (q (q (w 0x1efa67eccfd0f6d 0x6c43ca4d01992e 0x6b43d74d038f6e 0x1d7a682c78d0ed6) (w 0x7443bd4d07836e 0x37c4784d0990b6 0x33fc45748f197c6 0x1dd40e6875099ff)) (q (w 0x33f444c48cd919a 0x109c4b38b1a99fb 0x1cfe05f873e92cf 0x2c1a527c09d149d) (w 0x6c46834b0799f2 0x2dce1908b729a0f 0xc7e38f83b3063d 0x1c5238fc44915c1))) (q (q (w 0x342445747158732 0x1e540e5889895c3 0x6c43dc4d0990a2 0x3a607488530f2e) (w 0x64a685c3331395 0x273c685468b8d16 0x17261be85c89a17 0x34363d984250f81)) (q (w 0x1e522cbc1130b2d 0x2932687c8510396 0x234620860f05ce 0x16741de8929059a) (w 0x190404e89ab12e2 0x26cc42946418c42 0x134c4b84929919a 0x1e463c8884c9367))))) (q (q (q (q (w 0xda2526c64f1175 0x10946454c418a0e 0x1e462a285430f22 0x1e0a18ec59f0639) (w 0x341468387610386 0x34162148b5c9917 0x27a371c6e3164d 0x135c2aa4b2784b6)) (q (w 0x12242468aee9a0f 0x34460d888f0891b 0x2272689c9cf1395 0x193c42d4a4d949a) (w 0x15540f187569a2b 0x155268bc41f0852 0x2fa268cc44903c6 0x1d5c2c88d170386))) (q (q (w 0x1e7446488d10ef6 0x34161488d049a2f 0x228c3a78591038e 0x345c3278795113e) (w 0x346e68a88509a2f 0x27f468c8c7d1a2e 0x26cc4b88533063e 0x34143ab431f949a)) (q (w 0x1644688877b0e3e 0x232446881b10286 0xbf4327879d0f7e 0x23e20a1cc7d1a2a) (w 0x17c24fec0750522 0x23b44f086bb0b62 0x23e435686b3081e 0x164417e8c4116ba)))) (q (q (q (w 0xdac47f8686881f 0x64606f8191032e 0xd9408f867f0d61 0x19ec10a802f019a) (w 0xa3c0c880790cc2 0x4fc4fe840f051a 0x1dcc06f8d11027a 0x6c417e87dd1136)) (q (w 0x1d3a017c8a70b22 0x1644017871f1a0a 0x227c45182fd0362 0x228445388510f6e) (w 0x342c18f81430f2a 0x26cc61e8bc91896 0x33445268971074e 0x33622d881e805f))) (q (q (w 0x2d04378402f805e 0x23440a1cb33023f 0x31f417e8c390c9e 0x216a0c8c0e91a2a) (w 0x1d5a10ac79d0396 0x2434148877b18d6 0xbf421284f30006 0x216c46488d10b22)) (q (w 0x64461c864f11aa 0x226417e81428323 0x64445388511146 0x193c10a8c388287) (w 0x2f2461e81431a12 0x334288802f19a2 0x1e0c0e3873c805f 0xbe4e7802e8287))))))))) (q (q (q (q (q (q (q (q (w 0x1f120c8cc391131 0x1eaa18fc8b5037e 0x344a1d3c821037e 0x1dca017c02f069e) (w 0x1d0a207c77b0c9e 0xf2e3d5882b0796 0xbe6898345005d 0x6a222dc4d50c81)) (q (w 0x112a279c1a319c6 0xf3c3dc444b84aa 0x1e5c45788b10ea2 0x197468d43cf9132) (w 0x1bc4038967188e 0x2f2c22e858f0512 0xbd41b28d1a88bb 0x1bac35b89e108ba))) (q (q (w 0x2b543c88cfb0de2 0x30f422580e9079e 0x11412d8bca879f 0x7f422583cf0152) (w 0x137413c87a709e6 0xe141ff84070966 0x14f4527834d066e 0x2dec312860d123e)) (q (w 0x17742f382cd152a 0x17243108d130a22 0xbe001802f08b6 0xba022cb9d193d) (w 0xbe6898345139e 0xba13cc5630005 0x2aaa017cd13069e 0x272c01782790cb6)))) (q (q (q (w 0x1cec0a1402f939e 0x2bbc2468b4a8287 0x42c10443cf805e 0xf3a1ffc2f313c6) (w 0x1a9c1f843cf9476 0x2f4451887aa87e3 0x116e4c384a2880f 0x153a22ec38f0945)) (q (w 0x1d40cb448d9856 0x16c6554800289e7 0x17c603a82911295 0x131626284c90d85) (w 0x2042264c6b717c5 0x23c408464193fe 0x18ae31586ac8cf7 0x167c13283a30b19))) (q (q (w 0xe8e0fe809e84cb 0x99c0b488df0511 0x1e0e4e289f48cff 0x1b123c8c2910eb5) (w 0x2abc49e81a30296 0x20403d86c4900f 0x74c403875a9137 0x7443bf81cb0f42)) (q (w 0x201e0d581bf0f86 0x3d407d8bf10d89 0x1dfc3d0875b100e 0x7440e581d30f86) (w 0x22c4084807837e 0x1b1244fc1ab171e 0x20e2450c0fb01ea 0x228e0d2814f155a))))) (q (q (q (q (w 0x228a46fc29f1021 0x73c3ad81ab1136 0x228e44f88a10efe 0x2f40d280871021) (w 0x1dfc0e7875b1146 0x227e0d5889f1142 0x27c01d82471021 0x69402a804d11be)) (q (w 0x3f407d88a100f6 0x7140e4877f0eb6 0x217c0d5889f0f42 0xc6c45b404d900e) (w 0x91e1b780558642 0x4e60c5852b0271 0xd5412382a31939 0x6cc3bf875b0f42))) (q (q (w 0x1343e181b9037a 0x136403885f0356 0x1540698abf116d 0xec64e40d386aa) (w 0x154069818b825e 0x6cc3ad87a106aa 0x6ac0d187c3037a 0x34e026880710be)) (q (w 0xd540be80550315 0x6f40d9875b0f42 0x134403885f0356 0x19ec362418b81a6) (w 0x91e0d3804f0296 0x7243ad8aa91021 0x62c3e182470f42 0x34e02681ab01a6)))) (q (q (q (w 0x68c0a5889b034d 0x7143e1875b0f42 0x34c3bf81b9039e 0x282026c1ab009a) (w 0xa6440840d38302 0x62e29b85528303 0xdbc036889b164d 0x20e4151891b0dde)) (q (w 0x14bc1a983450612 0x6ac4618b310886 0x1d6c1ab804d1166 0x1f0c3bf87a10382) (w 0x20e2123c35919aa 0x91c2a98521068a 0x91e02688b30356 0xa663628a2f1021))) (q (q (w 0xdbc1a98a191021 0x91c07a835700aa 0x10c28a467b8356 0x10e2a885551776) (w 0xb5c097801d0135 0x2754097401d916e 0x138400e821f04ae 0x25040d1804309ce)) (q (w 0xd5c02a836f0cf6 0x91c02688b30356 0x6ac0c0836e803b 0x1e840d786408087) (w 0x9dc02188b706a2 0x1f0c1b081ab06de 0xd5c02a401d803a 0x1d6a00ec247003a)))))) (q (q (q (q (q (w 0x1e8427381c70e3e 0x22cc461853712e2 0x10e00e885f009a 0x13445988c31811) (w 0x100c09240558086 0x71c3d081bb0f86 0x230c54e80550eb6 0x22cc02181ab0aa2)) (q (w 0x154c00e885f009a 0x10c02688b30356 0x5340a582988087 0x71c3e187a10086) (w 0x6ac02a875b0376 0x1b32021c01d10be 0x1e8202ac5511a32 0x10c3bf81c30a6e))) (q (q (w 0x134459801d10be 0x20e40a885fe8137 0x154c5988487069e 0x1d6c3d080550136) (w 0x6dc0e681c30f86 0x7442f80430efe 0x230c0d5804d1166 0xf5c28084fc803b)) (q (w 0x136183868c8087 0x105202ac2fb06c9 0x26e21285491382 0x49630f86a1055d) (w 0x127a0a5c1dd0345 0x60639184531316 0x2eda123c4530b85 0x6d43b54257856e)))) (q (q (q (w 0x59c06089e48533 0x81a077c16701de 0xbc4177823d056e 0xb5e4c68a4a855f) (w 0x153a1ebc5e90d1d 0x1406243865f0bee 0x14562908acb15ad 0x127c123c617048d)) (q (w 0x187e18b82ee8bef 0x26aa320c9b913c9 0x2a233dccab054e 0xa350c27704f6) (w 0x271457d46ef8bd2 0x142c1e4813b0822 0x8fc00148078a12 0x217e20381929073))) (q (q (w 0x1a72283c50719ed 0x5e41af489b8a42 0x78c5988552913f 0x14dc0f785509143) (w 0x78c68c8bcc9147 0x14dc0ec855091bf 0xf2409d87c891ff 0x105a48fc509073e)) (q (w 0x26144b184a316b6 0x17e407886870d12 0xf2409d87e89283 0x214a3f4c509073e) (w 0x1924457496786ca 0x233442949879166 0x176c5ba49c197ae 0x27562888546938b))))) (q (q (q (q (w 0x189412e834d1789 0x221463889ab1386 0x178c3ff425d859a 0x179c3ff425d84ba) (w 0x6dc478425d84ba 0x23c662f884c8fff 0x27fe26080e1093d 0x213a50cc1b71511)) (q (w 0x28c619f83471846 0x24f45f88cd712b1 0x2a265fd87b4949f 0x25d449e8a7512b1) (w 0x1ed24bac88b0f6a 0x7440df8771149e 0x2f9452b4a4f9116 0x2fbc4004a758356))) (q (q (w 0xd0c3c981ad0f6a 0xa8c1b783210ee2 0x300c1a08a750d22 0x20404f4aaf8356) (w 0x5840ae806d12b2 0x222c3da8a67155e 0x1e4c3b881c5035a 0xdbc1a1832104b6)) (q (w 0x29d434882a31646 0x96e0d58c030682 0x72c0d889750ee1 0x96c4278c030386) (w 0x300c5f388008547 0x213c54482a30f26 0xa8c3c98a4f04b6 0x96e12d8c03109e)))) (q (q (q (w 0x7243c983431805 0x222c3a681d3109e 0x268c5de42a384b6 0x1e4c34881c10ee2) (w 0xccc1a18a310682 0xa8c12d874d1806 0x259436682c68547 0x213c0dd8b6e858f)) (q (w 0x96e12d874d0546 0xa8e01b810112b5 0x36204cc09918b9 0x144c4d54495892a) (w 0x1e4e0b289768e9b 0x265417d874d0ee1 0x1dc6427888d103a 0x14442908b331115))) (q (q (w 0x31c160481d84b6 0x25c4273871e911b 0x10942a4471f9812 0x256e1a28c0292b3) (w 0x256c427825b06c9 0x2bf455b888a92cb 0x207432f8a930b8a 0x185c2598c050bda)) (q (w 0x23ec4f086370c76 0x22244b286b10d66 0x307444785910c9e 0x96c08f88010b5e) (w 0x32a2447c95b109e 0x2bfc54989658672 0x47c40e49758c42 0x26ec2f4887712ea))))))) (q (q (q (q (q (q (w 0x17b412d888f112e 0xb343278889109e 0x20044ad8895183a 0x25d2447c5af1806) (w 0x26543b889bb0a52 0x2224166888f05ea 0x16bc44a864f183a 0x2fd44ad8c030bda)) (q (w 0x7ac16345ed9002 0x20042f68bf6858f 0x65c07681768bdb 0x3142394771832a) (w 0x205a239c4890a0a 0x1bc0ca450599be 0x12d425c86c29003 0x223e4d98a6e9113))) (q (q (w 0x256e4178a0b104d 0x25de236846b0581 0x20a441682690d79 0x68a4cac64f0c96) (w 0x2e3402549a3897e 0x315424e837908b2 0x194c32889bf1316 0x12e1c785490dce)) (q (w 0xde621684310fb5 0x10c62848b390a15 0x8cc1a4834d18cd 0x1f6e189819a88b3) (w 0x282e22c8a6319c1 0x28c6185831518cd 0x4343728ceb1579 0x27fa083ca0b020e)))) (q (q (q (w 0x114c30b889305ae 0x235c30a860f1202 0xbd42b1864918b2 0x1f042f188d111b2) (w 0x1df450582e7020e 0xc5c63341079462 0x41e1a68107061a 0x8fc1e982cd1515)) (q (w 0x9a613382690b26 0x1164083859319c1 0xb5e6818850820f 0xaa610c82170551) (w 0x116643081b10f45 0xa372cc8d10a5 0x196c28545698ad2 0x16b61e085ac9417))) (q (q (w 0x1284251847908c1 0xfd41d886c288f3 0x17cc2fa891108fe 0x1c7c45984250a8e) (w 0x1e4073875b0cde 0x6540c98b1b00ee 0x1dfc34289e112ba 0x1ffc35686b30d6a)) (q (w 0x230443987ef06ce 0x17521d8c01d1186 0x2a5c24f43f5869a 0x230e2968bac88ff) (w 0x113a0f3c1e71669 0x273c63745fb8bf6 0x30405d81349463 0x144c193894708ea))))) (q (q (q (q (w 0x16a41bf837d0082 0x293e08181348177 0x29b2537c37d0e29 0x159c0014a7583b2) (w 0x2a26055866e8acf 0x2a5e49e89b517dd 0x28fa557c59116b9 0x28fe09781330786)) (q (w 0x2ade30186051455 0xb82069c17b01a5 0x17e20bdc0df05f6 0x15e2170c0f108b6) (w 0x1054211842104d6 0x17c2135c9630dfa 0x2fcc08b44158376 0xa5c3d3442389aa))) (q (q (w 0x1ee40db86e4852f 0x261a159c2b30eea 0x3374442838f0cd6 0x314409d83b9112a) (w 0xae42f485e70d1e 0x178c0898101056e 0x159c667810d0006 0x7bc60f45f18572)) (q (w 0x14ea335c6cd15c6 0xfa2139c97b04e6 0x291a1f4c5210a66 0x10741f4854f0086) (w 0x10e4ee85eb04e6 0x2b242cf834d0011 0xce44f2856684e7 0x1232372c38308ea)))) (q (q (q (w 0x291c29d8389176a 0x9cc02185e90dca 0xba415882b70572 0x2774014811316ee) (w 0x273c66782e70be2 0x144c08b40439792 0xae42b3427388ae 0xa6c1a781fe891b)) (q (w 0x3224132856a8be3 0x1417482e713ba 0x5840f682291792 0xae40888b9b127e) (w 0x17c2114c043091a 0x19fc13b87a70a2a 0xf6c1a289dd0452 0x32d449f81a51736))) (q (q (w 0x3f40b0848d03da 0xac415b82b90222 0x7b65e4804305ce 0x266432d84a714e5) (w 0x14c2868ac30ad6 0x2bca114c04302d2 0x191c32182730cb6 0x19fc13b87a704b2)) (q (w 0x1415882b70452 0xb9c4ee81ed0086 0x1408b82b90ace 0xc15b81ed0086) (w 0xce4524848c822f 0x191c3218273144a 0x1415b82b904b2 0x27742b58117020a)))))) (q (q (q (q (q (w 0x7b60f6804305ce 0x7b41448cb50acd 0xba415b82b90672 0x10c1338117020a) (w 0x108c32240438006 0x2b545c988b0822f 0x8a667389ca83db 0x93e127844b0585)) (q (w 0xa12cc6531131 0xb445e1426584c6 0x265c001427384a2 0xba614f836e85cf) (w 0x12f4211c0e50941 0xd041198b9e891b 0x31c2253c2f105de 0x145600185e90bc6))) (q (q (w 0x2e922f8c2330005 0x10c1768233047a 0xc4c4ee8341094e 0xbc2253c5150336) (w 0x129c00145158086 0xac0148a62894f 0xae11e80028053 0x95a011c0231949)) (q (w 0x29543d9464584ea 0x19fe260897e8c8f 0x9d41398b9d1359 0xb4412882b914d6) (w 0x2184525876a84eb 0x1a1447d86ad06ca 0x16fc54546e58d0e 0x2c12b80c10c8a)))) (q (q (q (w 0xbbc13a82f29133 0x162449042758572 0xbcc13a87870ac6 0x226615c80071132) (w 0xc11e834d1745 0x9e4307857305aa 0xae417982ef04a2 0x2486133800285ab)) (q (w 0x26b653589878412 0x16ee53585bb0411 0x16ec0b0816509f5 0xae4086811119a2) (w 0x1f6227dc2d51132 0x5b400145bb8dde 0x9e430785730fb3 0x16ec15c84fb02ae))) (q (q (w 0x16ee44c89ad1132 0x221a123c24713fd 0x185c18b81b70cfe 0x2f143d9876f10ee) (w 0xc2f48a9512f2 0x40408982f505a2 0xd3427d85bb175e 0xb5616a82b9094e)) (q (w 0x70c3df8b910ef5 0x226a27dc1ab0362 0xe242908a4714a6 0x2e1465a8ad08b77) (w 0xd3432d868f173e 0x17a452c8339066e 0x10c62284fd0bba 0xc63782b708ea))))) (q (q (q (q (w 0x8241318008856f 0xbcc144831701de 0x15fc145822b05da 0x16cc2da893f0be6) (w 0x16e4589806f0792 0x1bac4df88ed13c2 0x17ac2128b330dce 0x13f44698c4511ae)) (q (w 0x22141c7801d18de 0x190a077c8950772 0xd3445b865b062e 0x3ba2e3cc6f0b8e) (w 0x171c2d183c100fe 0x22cc1c4869d0a22 0xadc27e8c450b76 0x1a7203fc6ef19a2))) (q (q (w 0x3be37a89f10916 0x2bea15bc16518d1 0x12ec459448b8d1a 0x168e2888521178e) (w 0x27c22e3c1690d89 0x17ce4cc86f513d2 0x190e131827f0dbd 0x2cbc1a68349116d)) (q (w 0x1b422483a28cff 0x9fc131837d0c86 0xd433f83451186 0x22141f380750eb6) (w 0xdf400284fd0bd2 0x1bc6378003031a 0x1ab45f18cda806b 0x337406f81970d0a)))) (q (q (q (w 0x311438a8035068a 0x17b4637837d003a 0x179c1dc403585b6 0x22cc212838c80db) (w 0x1a3c44d85110276 0x13f42f48a59110a 0x1400e8bc911ae 0x11d4078800306fa)) (q (w 0xdfc0038035092e 0x1a3c09d838c806b 0x1427e840b084a 0x16d435d438d800e) (w 0xe2c1cd8ab10772 0x8f40378039005a 0x38400181950efe 0x10941c6813b01b6))) (q (q (w 0x2f2446b88850d1e 0x12ec2888007000a 0x1bc433c85211166 0x22542d186e711da) (w 0xdfc1be807f11b6 0x234c00e8035105a 0x1a7203fc6ef09fa 0xdf427e807f0dde)) (q (w 0x2bac3ad407f86fe 0x179c01683b90106 0x44c5e488d7047a 0x22cc66d83070006) (w 0x290c1e188db0336 0x1c542cb8cdd08ae 0xd4416807f0732 0x17aa01ac37d188a)))))))) (q (q (q (q (q (q (q (w 0x244047868f0876 0x1c002810d0352 0x88c160407f82ca 0x1c00287e504de) (w 0x88c40783d68447 0x1f0c0b2807f08aa 0x311427e837f006a 0x1c0028bc918de)) (q (w 0xe7c512865e806b 0x311401a8999000e 0x122c628407f89fa 0xbf403f813b02ca) (w 0xfd446d834519b6 0x266400e8bc90a96 0x20b427e8c45006a 0x22da03fcc6f112a))) (q (q (w 0x88e1a6833b165e 0x3144590875b0692 0x1a3c50183c90276 0x158423a823b110a) (w 0x235c637807f0706 0x1c002801d1792 0x13f462280351332 0xa44044407f8006)) (q (w 0x5dc35b84c506ce 0x1ea44fa87c90da2 0x109446088730fde 0x1d4019875a871b) (w 0x22cc143827f071a 0x22dc1a782ad0f42 0x4c00e83490abe 0xfdc1e483ed0706)))) (q (q (q (w 0x1c22a826307fa 0xd146288cdb0cbe 0x25cc1fd880f110a 0x2f2446b850d08aa) (w 0x311401a8999000e 0x31bc001807f09fa 0xe361a48c6e8067 0x4ec11187910761)) (q (w 0xc4168bc911ae 0x13f4637816518a2 0xcc1c6888519b6 0xc63785e9068a) (w 0xe242318a588067 0x266403f80030066 0xce27e8c45006a 0xe0c4cc896516c1))) (q (q (w 0xd3445b407f93c6 0xabc158807f062e 0xd4002811313c6 0x31bc01984fd188a) (w 0x1d6c51082228067 0x5941e48c511642 0x1a3c578823b0276 0x2f2446b83830066)) (q (w 0x26640038005003a 0x31bc27e8c45006a 0x2b2a019c6ef110a 0x2f241c489f108c6) (w 0x311401a8999000e 0xc01986ef09fa 0x2a4c2b2833c8067 0x142c2868af300b2))))) (q (q (q (q (w 0x171a01ac1690a42 0x2bcc2a5405982ce 0x10c5c2407f9332 0xd9466882f500e2) (w 0x22cc59986f10d6e 0x235c28885210cb6 0x15945494223803a 0x14c56882f10086)) (q (w 0x88c56b8af30a1a 0x8cc2f48cdb110a 0x99c2b58345067a 0x1645e48c451216) (w 0x31bc00184fd0066 0x1b8426480888447 0x314407884a3082a 0xa1c13f838f0c7a))) (q (q (w 0x2f2446b85e70772 0xcf450e889508a6 0x22dc060861f105a 0x31c001834d0692) (w 0xfdc44286c50a16 0x143411183e707fa 0x13f4637803300b2 0x142c1a484690abe)) (q (w 0xcc02c82230d8a 0x2f8a044c4fd18de 0x22cc66e854111ea 0xe242dd8c510176) (w 0x20b404489731372 0x114c622855f0c3e 0x287444a80c108d2 0x31c1a68349116e)))) (q (q (q (w 0xc11186c50a16 0x31bc27e803300b2 0x2a4c578865e8113 0x31bc50e8bc90112) (w 0x13f401982230d8a 0x2ee1c783b88113 0x128c1e680151111 0x26fc4c58411093a)) (q (w 0x109459984530dce 0xee444289e5071e 0x21cc3f785e70bd2 0x2f2446b88d31182) (w 0xc6378059003a 0xcc11186c50156 0x13f429088b30a22 0x5666d8089112a))) (q (q (w 0x11b400ec5e913c9 0xc27e8059002a 0xcc11186c518de 0x151200acc6f068a) (w 0x1c045aa40338976 0x16e42a483b90966 0x1a2434289630dce 0x192445784970bf2)) (q (w 0x14541764059802a 0x2f0418b85f10113 0xd2400a8649069a 0x3bc28040ab98de) (w 0x148401a889b0a16 0x3be49f83db02d2 0x3bc4578cd109ed 0x5432480050156)))))) (q (q (q (q (q (w 0x3142077cc6f09fa 0x13f427d81b102ca 0xd3c3ce834519b6 0x88e63780150c92) (w 0x31bc27e8b9b01dd 0xdfc231839e81df 0x148432b88ae8477 0x331444242af8a22)) (q (w 0xee42f48b2f0b22 0x336c4f185e7066e 0xc05588d5068a 0x54324834d1782) (w 0x288a158cc6f0692 0x1c840b48af30476 0xd9435989e10562 0x336c6228307055e))) (q (q (w 0x88c05588d5068a 0xd345e082330486 0x17744688c6f0692 0x54324800309fa) (w 0x1dec0828acc8487 0x2f0400182330486 0xd2400a8649069a 0x277c10b410598de)) (q (w 0xc5408280ef046e 0x54324834d1782 0x2212077cc6f0692 0x5944dc85e70176) (w 0x127c4ff80db18a2 0x1804356898b093a 0x3324183897f06ca 0x41444a80ef19ba)))) (q (q (q (w 0xd1466d84fd0446 0x192405588d518de 0x33d2055c003002a 0x153c44089c50ac2) (w 0xe3c03640bb8a42 0x23542598b550176 0x181455b849f0946 0x13f444a8c2d01ca)) (q (w 0x1ab44c5811d188a 0x2ac41482fb06ca 0x19241a7879d0386 0x31bc1a28cdb002a) (w 0xab426288ae81df 0x242c28683e707da 0x1ffc116813b02ee 0x202c15b8c5102f6))) (q (q (w 0x12cc528865b143a 0x2f0443787e71172 0x1ab44be8349069a 0x2ac41482fb06ca) (w 0x19241a7879d0386 0xee41a28cdb002a 0x3bc63785e90bce 0xadc0fd410589fa)) (q (w 0x294429d880b1662 0x2bd426a8551143a 0x4144ac88af0a42 0x17742f488d1110a) (w 0xd345e08c450bce 0x1ad44ae811d0692 0x2ac41482fb06ca 0x19241a7879d0386))))) (q (q (q (q (w 0x31bc1a28cdb002a 0x2342082c4fd01de 0x12cc2c888af167a 0x25fc31b89f70402) (w 0x8ec33286030d2e 0x4fc09e8a17002e 0x1ffc06f81970276 0xb0415b8c5102f6)) (q (w 0x41446a82af143a 0x1f9c62284fd01de 0xd345e0824910de 0x1ab44be86850692) (w 0xbec1b286b111f6 0x1e740e180ab1052 0x336c00a8649069e 0x3be0018c6f068a))) (q (q (w 0x148445781cb1705 0xd1466d84fd0a22 0x1924637834f0f3a 0x32cc4574105802a) (w 0x1bc3ab81df110a 0x6a455481a31372 0x1ab450b89bf01b6 0x1dec4bf83650c06)) (q (w 0xf240b2800301de 0xbf408284fd1692 0x5432480ab1052 0x5ee637834519b6) (w 0x6ac0e58c07115d 0x197c57e8ac08447 0x5ca116c34d09ae 0x5dc33780cf00be)))) (q (q (q (w 0xebc624867d0ce2 0x8b445789110a8a 0x39c078863b0bda 0x19a447d895d01da) (w 0x1ac435a8c51142e 0x180c30d86190d5e 0x25fc1b2817b0c2e 0xbf408280030446)) (q (w 0x22e462284fd11aa 0xd1466d886f0fce 0x2f04124834f0f3a 0x20a46378349069a) (w 0x1924077877b0156 0x364527405f802a 0x196c03f8a1d0e42 0x177429d85a904be))) (q (q (w 0x13744a385e7133e 0xd345e08327069e 0x114c381407f8692 0x3c41e4849d18a2) (w 0x1b9c54c8ab11316 0x22141c78959084a 0x17741dc88d10bd2 0x72c05588290bce)) (q (w 0xd1466d834f0f3a 0x1dec02f807f112a 0x31bc00a864901de 0x33e00184fd188a) (w 0x102c1c780750ce5 0x1fc44a80bb01e2 0x77c20f8c510006 0x153c3ab83b90356))))))) (q (q (q (q (q (w 0x13a438f87010aa2 0x17c06788af0a42 0xd345e08c4509fa 0x2ac4148c6f0692) (w 0x5432480ef0ef6 0x2ee1c7894080bf 0x157c1bf85f316c5 0x2ec2f6822d00fe)) (q (w 0x31bc1a48c450816 0x3bc3bd80ab1052 0x12cc2a780150c92 0x2ee27e852100be) (w 0xa4446a82fd155d 0x10e446885d50b6e 0x2ec4408393086a 0x13f4290854f083e))) (q (q (w 0xd1466d834d188a 0x12cc055882918de 0x54324875700be 0x1b0c21685468177) (w 0x1a144ae87711892 0x130c1b286ad0d6a 0x162067c2fd098e 0xa4446889c5084e)) (q (w 0x1fc44a80f11296 0x2ec45780cf11aa 0x22e462284fd0eae 0xd1466d886f0fce) (w 0x1e741a4834d1782 0x2ac4148c6f069e 0x5432480ef0ef6 0x10ac44440bb80be)))) (q (q (q (w 0x22e42ee88d10b9e 0x2342067c86f0fce 0x16462489c50b9e 0xd9417b80cf0a8e) (w 0x252c34286ad0dce 0x225425c80f10bf2 0x22e462284fd00fe 0xd1466d886f0fce)) (q (w 0x1e741a4834d1782 0x2ac4148c6f069e 0x22bc02f80ef0ef6 0xfa02cc0150c92) (w 0x107c44088d1072a 0xfb4210842b0712 0x3124361823b0a8e 0x25740ca87710276))) (q (q (w 0x17b435686b50d0a 0x12ec26384c306ca 0x22bc02c88d505fa 0x1f9c45c8c4509fa) (w 0x1e741a28cdb10de 0x12cc0558829069e 0x19241a68bc100be 0x1c7c6378349002a)) (q (w 0x1924077877b188a 0x2ec036403f802a 0x17a4440403f807e 0x1b600a864900b3) (w 0xfb423a8a891111 0x152c21288070706 0x16942d488d11332 0x1fc44a838f0df6))))) (q (q (q (w 0x1f9c45c8c4509fa 0xd241a68bc110de 0x3bc3bd80ab1052 0x1e4637805f0966) (w 0x192401f806d00ee 0x2cdc599407f802a 0x177446840bb884a 0x1ad44f0895d0176)) (q (w 0x131c26183650d66 0xee403f88d505fa 0xd1466d886f1172 0x1b402f80ab1052) (w 0x179c63780150c92 0x1d5c03a805880bf 0xfc02f88af0e3e 0x1924077877b188a))) (q (q (w 0x3ec10b403f802a 0x279202cc1a9150a 0x23c0498721159e 0x31440b2890b00b2) (w 0xd345e084fd007e 0x3bc3bd80ab0692 0xfe63780150c92 0x22bc02cc71f0ead)) (q (w 0x17e3ce81cb038e 0x1dec02f803f0005 0xd141a78cdb01de 0x543248c6f188a) (w 0x23c08681a8802b 0x23ec525403f82ca 0x5f8d0e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12470512453668838203399),(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1982698),(13,932332544577454225),(14,8634062630274930524298),(17,1094477526070321287),(20,1094484123408851079),(21,12282290311),(23,1094496220117393614),(25,12987052816778924843040),(26,74962256307228411977752715),(31,8080516178032161185927),(33,1121499123834839191),(34,9187573048773214306472),(37,1271282688770091462077457424766480533688680471),(38,1292599617871151129),(42,1441187618577711129),(44,8634103170916437278736),(45,61057026490673648194666635),(46,386577386038278509654456906192164514570246),(47,10588976097641707798553),(48,1121529913046163639),(53,544755278406032920444406988938),(56,9150666050926625734753),(66,7933036814230610911367),(68,1121499123901980838),(70,1121521666642018464),(74,1026942225773822109),(75,133605092925618),(76,4624926718781908451817054773846159),(77,34155733468823776454246414),(78,16711983320),(87,3813882065134531181969828853543102339344777250),(90,534854176828936409132123234440),(92,116560246309013),(101,1099011914909573335),(102,128657491673142),(105,66800826086393288456257672),(107,544757696257681158551681302668),(110,8966090515553747280019),(116,1008911880251736097),(123,7932924206644854997131),(131,1080966727188471920),(139,616567892340979451651708567686),(143,194068164837408),(146,35365286459710967164330002),(156,37887237359087562859652910133361606792),(161,711654512695713825),(164,59487902321023029766053903818063274063),(165,869282149592932502),(172,8412701696994047139979),(181,837756402579759239),(182,601707774764319385980985639051),(186,1094495120471548039),(187,123615100178952994481725446),(192,1697973063901700118),(195,14832279698),(197,123709018079389),(200,128657894621280),(205,16644579511),(206,128657893621819),(207,5903674260600472608903),(240,12987016787981636984849),(243,65289410557456870878118033),(246,1080987069696835665),(256,1324114368224616454),(258,194621209395299),(259,91819019944070),(260,94018043199622),(261,98416089710726),(262,124804368777350),(266,8633941003393546592289),(267,92918531571846),(268,95117554827398),(269,74960485190077466081837190),(276,1053968769125638291),(279,1324087979945549830),(280,130307833077937),(284,8929264569304701395113),(290,1040449725516931207),(291,6937185779831998100118334708375577),(295,5050914272048220563494363479810217),(299,842273747041968275),(300,123159932829755),(301,14362001441),(302,136903694860366),(306,12550774955),(308,73449143452635238231269527),(309,4739063541061453935310469338783698231520411662),(310,71032730817081812624703643),(311,1053937981860438154),(312,1053944578930204810),(313,1026922431410167975),(314,1094477526070411414),(316,227),(320,7416487435122425118868),(321,74961665921321318558793817),(331,72846193157825370428661928),(332,7084234306634415071249),(336,7121262966551994310710),(337,6752269527285920596103),(339,9187573048775831920855),(340,72542633523834856305410182),(345,1008911880251703329),(349,8486466157489234174016),(351,837769598330101906),(353,8929061902373466046630),(355,1085492869622636697),(356,1121529913650462902),(358,15705358563),(359,73450582456316567458594962),(362,133603213631566),(363,8043645194137707954209),(368,26297162157928485549760526),(371,127005875388566),(372,869295894897623185),(373,119859653853248),(388,1089973376486047912),(398,75264635322574957832405161),(399,9150593953745940783137),(406,1116998273120780440),(407,716158662750707862),(437,4316799350066922192914),(444,117269494288329120636485649),(445,14794739153262386675778),(456,131953879015536),(463,1026941125658214554),(467,8264961087019841667105),(483,8633913994992606593158),(485,4868228962808583673061341435002906),(487,569521335145023207765188395208),(488,824246703410585742),(489,116009685147786),(498,134156593627341),(500,1053966022695542922),(501,8043645209531005018145),(503,6715335506192166428726),(504,9187573055922724569288),(508,4178636939804741314811721683304474),(511,64986515114354248252702858),(514,1094493471136538771),(515,963870386419859479),(518,8929061901822569136274),(519,128657491427352),(522,4169319980765129392145),(524,86441553801710807428620317),(525,8302007728900404797600),(529,12617969311017995788313),(536,66499000698567076326113426),(539,1026937277300465809),(542,1085491220020134095),(544,1094498968963309715),(546,1085492868750647441),(547,1089990971021205705),(549,9187573055373639557289),(552,599235522865317664702025842832),(556,9150449837458353037343),(557,1292580927314640918),(558,12618036865013211848726),(559,9187573053174482428104),(560,12470512453668838203410),(569,121510397894811),(572,846853145309220564801958363154),(574,12618036865563303231567),(575,29319698144469983294652438),(576,75264487744095128357609640),(581,26296534905579584641818650),(582,12618009843414642122777),(585,1094498968963555482),(586,995394484165582994),(595,12953509966),(597,7969961829224621981831),(603,122408203798455938494070850),(607,6715331001493094449206),(615,4949509608749678336012163389587478),(623,120960977551387),(633,10551893412126692392977),(635,1117019163707097185),(642,911196412064140109638250856502),(643,1116998272919207993),(649,1121521666105114777),(654,8412728727934975811729),(658,708168201471936029885886365727),(659,708168201471382084932696539167),(661,125359158403281),(664,8412728726285708402833),(666,9187505493131415257245),(668,125359158263965),(672,12618009843415447429145),(677,75264487762133718606119112),(685,102266796662930),(686,1099011915513651410),(687,1117027414004367540),(689,1859759),(690,136355885244595),(691,1982682),(692,129205167079578),(698,542278793642921171429886263318),(701,8265069192108837552161),(702,36574175471422335722389542),(705,8597223194669492920498),(707,15705333959),(709,8523418197380820164758),(713,1094477526137757862),(716,1094495670428213395),(717,1121530463808970936),(723,8080642278820653785222),(725,1117024664621465800),(726,1080992019110371496),(728,87421443293329),(735,124806113878154),(736,36574286124867380446691360),(737,1099011913835569335),(740,1008927827197239452),(741,289712427268365160154757873716),(742,1099007516997329101),(743,123616834470152191827386402),(746,1080994218401956012),(758,14362787926),(759,34156139369260888915304480),(760,12282306727),(763,846824436014648203379881992214),(764,10551929453568162258958),(765,594276508710496062912792690845),(767,120410617389210),(785,8412701700842472407194),(786,1121529913046163637),(789,1445699466153213966),(790,128657223270486),(791,837771247731761298),(798,986404327542382734),(799,1094493471136735379),(800,579422134822602597914417217674),(802,842273747243294867),(803,7600770210677578539041),(810,1783488131715776570),(814,13577312602188029632529),(816,14351864145614343323654),(817,8265127720761850642528),(819,14647012050793696149510),(820,3416349),(821,9187505493130878361745),(822,14942159955973048975366),(823,15089733908562725388294),(826,3023169),(827,2810167),(828,3547423),(829,75264598415575463251869847),(832,3547417),(833,226503757856800),(834,3383583),(837,16926990787607296603275286),(838,157784281120800),(839,599233709255209296722970951818),(840,963869287847886934),(841,788217906391629963),(842,1117015867454570701),(845,3350823),(847,282270278373146871828672757766),(848,936843840987472008),(849,36574286156395326617550880),(850,3449143),(851,1876188),(852,3547447),(853,80273610948675),(859,3547457),(860,14942313105852063088706),(861,13208413754460270772294),(862,1094477525197996179),(863,711649014735487006),(864,1035926881885814886),(865,15052993570294320398402),(867,123615100291544634567647238),(868,29319845722928921377816598),(870,1026944424931295389),(871,3514703),(873,3187027),(876,75264635309063060177035447),(877,2398328948755641090070),(881,65289927304997659861041304),(882,710652543034858720026270564384),(886,7626485626920758319577906935300162),(887,207),(889,702641815480746012),(892,2941281),(894,3481959),(898,102816485294234),(899,819754099772031030),(900,4624946528242012128239033869631632),(901,133605831155925),(902,1116972981198831736),(904,1094503917571219669),(905,129207314784410),(907,981904030141407378),(909,12654903332112488210463),(910,222109201236019),(911,125359426314385),(912,1053922586415644778),(914,15772115115),(915,120960977551507),(916,8486367051903113371681),(919,26599578080260235488075790),(920,133605831123122),(921,1013397337870123150),(922,120960976511003),(923,1080959577744744497),(925,702640711069343775),(927,102266997989527),(928,1013412731167154318),(934,9187573048774825017497),(945,684627416971264024),(961,10588940058398791647246),(962,9003105606939157643476),(963,133605830647955),(969,8412728727936787808415),(973,8486340030308973068315),(979,1026919683100868776),(980,34155733468823776722681870),(995,1013430876330262673),(996,24181431311140196295327758),(998,716156463526002742),(1000,837749804301860922),(1002,864771402066083904),(1003,869291496448450713),(1004,73450656099160080155639947),(1005,12953526455),(1007,842257802512646278),(1009,1008886590141939808),(1010,8633918497494601515146),(1012,37887460552264118936831550390198853646),(1014,238048629882912),(1016,4169450593402942259232),(1018,990912328303370379),(1020,106114214731921),(1021,15503720512),(1024,1288108110657085466),(1025,869295894964723857),(1026,869296444452053046),(1028,1008893188419747873),(1030,8966144560948835467414),(1033,1053944577185104006),(1038,106393626573373920718274639),(1051,9150593984536695742522),(1052,15503646887),(1055,133055940870240),(1059,711652310518341665),(1071,708166386717913395039578611738),(1084,119860593377358),(1094,1089987120515678387),(1095,74962330103213555741040855),(1100,133603213631635),(1103,7084387492802749276315),(1104,8412728728488221335697),(1105,123709554925713),(1106,119859250921496),(1126,1008889889078911009),(1134,1094495120471548102),(1135,1026944424595415185),(1136,12322934001327489499206),(1137,58035339139943329654644769),(1138,102266326679576),(1139,98416425255046),(1140,9150233644884560453681),(1141,986406526632845459),(1142,3383655),(1143,69521315270132644193656966),(1144,9150512907648506642489),(1145,9150621011627119288416),(1147,58035339135439730027274273),(1148,19647110820264355939139598),(1149,3449209),(1150,3088705),(1151,123709554942109),(1152,1094498968963571890),(1153,1292599621294161976),(1154,1026940026482163865),(1155,3088671),(1156,8486321976872633163830),(1157,8929066404873044705419),(1158,299615645461932312132019552281),(1159,36574286124865180886564896),(1161,13872496542763753201752),(1162,15705333927),(1163,1441187618107924497),(1164,968361341193633816),(1165,986376289995858059),(1166,601708682971479263127449272524),(1167,37887460552264118936836058937628549134),(1168,12550758539),(1169,15369437304),(1170,1026940026280878283),(1171,34156139369251542462447686),(1172,1008911879848984609),(1173,14631256171),(1174,10551947470165694996494),(1175,1008911880251637793),(1176,871575682010008341325995057232),(1177,1094477525801844870),(1178,1013406134097330321),(1179,968374535870169230),(1180,120410080534685),(1181,34156139369264188121284678),(1182,87421443252359),(1185,995401077208334400),(1186,8412728728488691105946),(1188,136905506832562),(1189,2398292919958622093326),(1190,16644522104),(1191,963870386017198219),(1192,968361891486441614),(1193,968361891486449817),(1194,13873054991866326212696),(1195,932341340871843994),(1196,12987016787981637378080),(1197,931005871429744064899861381174),(1198,3514721),(1199,2892097),(1200,6789226074074862731402),(1201,3481935),(1203,11806925119050203201568),(1204,707150362641645626),(1205,6862904954082770862138),(1206,8412728725739107090592),(1207,1026944423991443609),(1208,125359426871496),(1209,120410416455834),(1210,616567590663152084276494164147),(1211,8080642294215360282803),(1213,1026944424327389391),(1214,3383607),(1215,4464634531777360625696),(1216,2629943),(1217,8302021240798932779168),(1218,3449175),(1219,102815814008966),(1220,26599578080260235488083990),(1221,3383639),(1222,3088727),(1223,26296202859679909463449626),(1224,26599578134329822517215302),(1225,824241204979908742),(1226,56523997470041351245226038),(1227,1040432131183337622),(1228,125359158419656),(1229,9150593984536427307062),(1230,1099011915446534322),(1232,9150593972441799458873),(1233,55012028466727876987764790),(1234,8966144560947828834443),(1235,720663362091032723),(1236,455612715245090992391564951686),(1237,136905506881720),(1239,16309330098),(1240,986391133402873998),(1241,1026944424931434711),(1242,842260551895662682),(1243,842269348257251467),(1244,932341340804694166),(1245,136905506963634),(1246,68917073748281311054004381),(1247,3383631),(1248,8265006121922442952737),(1249,136905507012824),(1251,29319661219450040407744537),(1252,2941271),(1253,15705260218),(1254,8043496572600890507354),(1255,235),(1256,12617969311018801094687),(1257,8966198612391372693708),(1258,1585388571379499040),(1259,990912328639307915),(1260,13208413754460270542886),(1261,69520872336584250657857686),(1264,3481969),(1266,8634062630277010899082),(1267,788223953705582742),(1269,65289669010057027776749704),(1270,7600896314770914394139),(1271,12986944727638752886809),(1272,8634067138824709456076),(1273,326709291889925485768097604504792905023518),(1276,55616823422433217888854151),(1277,58034269170230913495998497),(1278,279798327561762279809043578897),(1280,1094502817254269129),(1281,990912328639144095),(1282,128657894359136),(1283,13872496542762075086873),(1284,47153494035810483368894497),(1285,134704872964250),(1286,1508759207657734176),(1287,8412584591307564245127),(1288,7084261359569871495198),(1289,1026941125658230984),(1290,8634062628074900676755),(1291,2398328961401299927062),(1292,10551929459065653248025),(1293,864776900026572833),(1294,990912328974688403),(1295,12214648886),(1296,15839494325),(1299,2312442310028077872559061452996626),(1300,1013416029702013078),(1301,4464634531228745654297),(1302,986391134678106271),(1303,788217906391621767),(1304,1982650),(1305,8486470663288824971398),(1306,1013428127551529110),(1307,1094495120404332698),(1308,3449191),(1309,1026944424931451080),(1310,1058469622188753101),(1311,564567458592767445992035500180),(1312,986376289995923603),(1313,1026944424662982860),(1314,1013430876397363357),(1315,1121521666642092236),(1316,120410617782426),(1317,13872496542762007986201),(1318,15705350362),(1320,136905573990569),(1323,106115020226720),(1325,810742502202261534),(1326,864790096045736000),(1327,1085492869623087313),(1328,720663361889640587),(1329,1094477526070509718),(1330,123709555318944),(1331,9150598488137598763160),(1332,8412728728488221696160),(1333,1094477526070542490),(1334,123709823721632),(1335,1026938926030594183),(1336,105564861235264),(1338,1013430875927601309),(1339,12987016787981636993041),(1340,118211594494102),(1341,4361178634399294756335854894129287),(1342,26599578134303431016529942),(1343,986402128519151755),(1344,1094495120471548054),(1345,58034896418080613427060769),(1347,806231205188165770),(1349,1094498968359362743),(1350,1013430876196315281),(1351,815247750492995727),(1352,864778549428609088),(1353,1099010266179010764),(1354,134156727500975),(1355,56523739148073074083111002),(1356,29319698144468883111936022),(1357,29319845686895725909377038),(1358,1026944424662892697),(1359,8486466149785069477952),(1360,120406858768467),(1361,10551803340134145040406),(1362,995415378779332754),(1363,711654513233231905),(1365,1099011914909311159),(1366,986376289995956366),(1368,29319698112943136233275424),(1369,1544765462205054998),(1370,26599578134303431016497166),(1372,26599578080272879938953242),(1373,65289410570967669760229511),(1374,842270998598467723),(1378,16376365229),(1379,788217356300238983),(1384,833262149740863630),(1385,4464580488581832179744),(1386,1080977169931051089),(1387,8634067138824709456011),(1388,8264857502583775559738),(1389,1013397337601654926),(1390,968389380350853254),(1391,136905506963666),(1392,8634085138375918829601),(1393,123708816728209),(1394,87421510336545),(1395,990912325283471499),(1396,118761685926023),(1398,73450730012249808406995078),(1399,8486475169637500305608),(1401,990912328303599755),(1403,123709823778905),(1404,968370137823658119),(1405,10551929453568162258970),(1406,130307229155533),(1407,136905507045596),(1408,1053937981860438159),(1409,15772074038),(1410,11437373169657520209951),(1411,534855084408654759800486330503),(1412,950362337122140307),(1413,133606502310101),(1414,74961702814824861019668632),(1415,806232304901111955),(1416,1099008066753142984),(1417,100949475365906288218857546),(1418,87971601760395),(1419,8744783635362990448843),(1420,7600878270131204579382),(1422,1094503366406037682),(1423,55617118610871343442477204),(1426,9150666047630171045977),(1428,9039449580055466278944),(1429,6494042137350181625991),(1430,26599578134303431016529945),(1431,788223404620783751),(1432,1026944424327389329),(1433,12987016787981905813536),(1437,111229477430235300407083097),(1438,8892357587952868196564),(1439,36573216146123571549315086),(1440,238048629948448),(1441,188570606698528),(1442,990912328639144093),(1443,968361891486376071),(1444,990912328102273183),(1446,1121502422369714342),(1447,9150639020532969963609),(1448,9150404799260976144438),(1449,1117015867252736089),(1451,26599578134321574636158998),(1452,7084387477404552478753),(1453,120960976576587),(1454,34155991687204313848217632),(1455,13208337187768711700559),(1457,1080981022584717456),(1458,869287097663725598),(1459,255044967790932805512935505942),(1460,1121522216330772632),(1461,8855364996965891448886),(1462,8412728727934975844506),(1464,8412728725739174199456),(1465,869290946692645017),(1467,101167351849095),(1468,824246703410618515),(1469,133605831139541),(1470,133605830860978),(1471,1040449725516685447),(1472,1974499),(1473,3579082729848245256224),(1475,8966104026352293486731),(1476,7084252339176946802713),(1477,73148424815413553627062481),(1480,824246703410593945),(1482,9150639029324163661929),(1483,1116991675178483832),(1484,136351186878542),(1488,1026919682631073959),(1491,15705333935),(1492,9150548930945954291766),(1493,13872496542763753201720),(1495,1094477526137757831),(1496,8412710711340798935190),(1497,8634116678970970357964),(1500,8486430102296889712670),(1503,1121521114201645228),(1504,1053941280395296874),(1505,1026919682631098536),(1508,241),(1509,136905507012792),(1511,15704998003),(1512,963870386016215063),(1513,1008905284121591904),(1514,47153494062834282639663137),(1515,702645114417979425),(1516,1008893188151312417),(1517,554655474912249347052474212383),(1518,1094495120404390089),(1519,11437373169657520111647),(1520,720663361889624199),(1521,1441187618577702937),(1524,34155991687204313848086545),(1525,12987485162342346924063),(1526,1094495670428459155),(1527,788217906391629969),(1528,87421711687819),(1529,1121530462734844057),(1532,1026944420635943057),(1534,792729753094307879),(1535,8966135553199758000274),(1536,8412728726838752960665),(1537,14362820694),(1540,1026944424863801489),(1541,299615645461932311582263738393),(1542,950361788171845811),(1543,1085491220019675281),(1544,1085491220019667089),(1545,73451099032711775179645135),(1546,1013430876330533009),(1547,604188189753721874775044161715),(1548,12282405030),(1549,8929093428670369226921),(1552,1026944424931369105),(1554,9150404801458388541468),(1555,188030850195478),(1556,960671696029278924051612762146),(1558,3210026233041166532633),(1559,75264635291046463315312792),(1560,871580517418251459363647193120),(1561,123157853044832),(1562,289712426013869455805281026054),(1563,15369650290),(1565,102266326728734),(1566,128657491869774),(1567,9150404794861318774800),(1568,96723215973969593341706272),(1569,828762946549137542),(1572,123314123386407213708361757),(1573,15705260099),(1574,4316911943906366947368),(1575,62870046285209169762017416),(1577,702645114417717281),(1578,562165413741641321675455296180960576946210),(1579,113643491624268673533354039),(1580,131957100593264),(1581,842265499899502622),(1583,9150512902143969075257),(1584,74960116241692341310070841),(1585,810742502202245148),(1586,11275575354),(1590,1053944579467083944),(1592,128656686399566),(1593,9187573048775898833064),(1594,15705055400),(1595,136355146842232),(1596,128655343992862),(1597,824246703410520199),(1598,136355147104376),(1599,126458467803238),(1600,128658297274470),(1601,128655344189494),(1602,8966171583096624423118),(1603,702640711069343769),(1605,864778000343957537),(1607,119859251167286),(1608,981883686357368922),(1609,711654513232846881),(1610,8855473044873370263623),(1611,8634085138372831223839),(1612,810742502202146832),(1613,6789212565475876470904),(1616,616567590146598210915469172888),(1617,131957100331120),(1619,128658297012326),(1622,8486430081957669707854),(1623,8966104026349407748235),(1624,986388934446801043),(1627,824252750724522122),(1628,8043483056850581823504),(1629,123709756735696),(1630,133053390454808),(1631,128655343943704),(1632,119859250855952),(1633,86441406101644783734988825),(1635,1116998823010697336),(1636,8634040080387332194393),(1637,123709756670112),(1638,12953460905),(1639,842273747645841542),(1640,231),(1641,1094495670428688586),(1644,126458468450406),(1650,1013430876867133593),(1652,1013430876934234265),(1654,981886983147176070),(1655,7748470262960195641433),(1656,972895731106586825),(1657,1121529912643690701),(1660,118761685377159),(1661,128657491476510),(1662,8265123235304366096417),(1663,8634085111984552419361),(1664,8634085138376321482785),(1666,34155991682700714220716049),(1667,1013428127618302105),(1670,8855364983771751915550),(1671,8043645193034236903457),(1673,1786042),(1677,128657491755072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294051803103f9 0x1fe041800280db 0x2aac052c8390599 0x2ae00a82d91832) (w 0x2ee4488cc9093d 0x164c119834d1781 0x33e00180ab002a 0x540b0815702d9)) (q (w 0x542b1878681cf 0xa2413b8bc081db 0x1c84011823d15a2 0xcec06780e701da) (w 0xc05588bb002a 0x170c22980ba819f 0x25fc35686171316 0x1dec0db8cc906ca))) (q (q (w 0x1efc1ff885b11aa 0x9cc1878317062a 0x9a45e08cb705ea 0x29ac06d826304ce) (w 0x5400180cf04ea 0x9ba055c0ab1176 0x83411f82570c8a 0x541e98a8b059a)) (q (w 0x164c17789210177 0x1f62067c015175e 0x26d44b48169113a 0xbbc05d80cf14d6) (w 0xccc00a8baf0b26 0x1b6a05dc0ab0c9e 0x33e3db885105ae 0x6c436d40e7868a)))) (q (q (q (w 0x1afc37983450faa 0x26d44b480e702d2 0x2182073c13b0666 0x213c18b86e5048e) (w 0x1ab41b28a5d0ed6 0x64c3438685130a 0x17dc31c40ed85ea 0x1ac4260898b11f6)) (q (w 0xc5c1b287c50d5a 0x1d8452d87b50f5e 0xd141a68c8b01da 0xd3c05d801505ea) (w 0x39c0898101021a 0x29ac16882570276 0xbd4055864f002a 0xcec073c0db0176))) (q (q (w 0x3be4f987b881db 0x1ea448780750eb9 0x25fc45a4105884a 0x2d4c077810510a6) (w 0xfdc278854f00da 0xf241f3837d07fa 0x185c32d850d020e 0x17a42ee82d51916)) (q (w 0x1cc45ff89bb0bce 0x158c1a2834f0c1e 0x43407687e504fe 0x1c01181130202) (w 0x2ec17a8015000a 0x2264104402381ce 0x39c00a802304ce 0x207444940238006))))) (q (q (q (q (w 0x1ad44c5895d093e 0xac103406d8d5a 0x298c13a816902ce 0x3242073c0150046) (w 0x193c07382d1069a 0x2ec53182510156 0x16b2011c0150046 0x2f2c5e482530b0a)) (q (w 0x66c1898b4d1356 0x5448a89ba8157 0x20c4328885a8177 0x18540c08a4a81cf) (w 0x20e417640ed8c2e 0x3b6076860e81df 0x2d3c18380ef059a 0x300c65f80bb18ee))) (q (q (w 0xbbc06d811101fa 0x5405580e705da 0x2945be41058046 0x5405582510662) (w 0x41e08e8631020a 0x3b40b3ccd10599 0x41c17981111806 0x41417a80150046)) (q (w 0x944168833081db 0x41400a80ab05e6 0x4445a780ec820f 0x8c08e810701b6) (w 0x67441b40ed8c62 0x77c2908550820f 0x300c25d810682db 0x2ba44c941078c62)))) (q (q (q (w 0x41c657846b0c7e 0x272c00a84b302da 0x162c166417381fa 0x18520bdc90108d6) (w 0x183a0c0c015122a 0x1c8c31c8617014a 0x5cc08282f51316 0x3b465f80fd05e6)) (q (w 0xb9a052c0150046 0x176c39b419381fa 0x76c35b823d06d2 0x276c39682070356) (w 0x185c638863914fe 0xb34653860f071e 0x11c4052849d0326 0x5ec601818108a6))) (q (q (w 0xc5407e82f302e6 0x2ac07380ed197e 0xbd401180151396 0x27bc4b340a5820a) (w 0x6ac5308c8681db 0x127c4c586e701da 0x83460184b300da 0x36c0868c711386)) (q (w 0x144423985210a5a 0x1604229847108d6 0x2b1417985e50bb2 0x31b465f82cd0c22) (w 0xc644dd86210176 0x29463b8317061a 0x2ac073810505ea 0x1b601189cb002a)))))) (q (q (q (q (q (w 0x29607081b716ad 0x185c310897f18ed 0x29422980ab8c22 0x1b463c81b7002a) (w 0x11ac05540bb8046 0x39c0db80bb1806 0x1b463c89cb002a 0x2ae17a8023197e)) (q (w 0xe741cb899915ad 0x23742b682cd041a 0x2404235863f02ea 0x41601189cb002a) (w 0xb34562859d1331 0x18845df89c3013a 0x12cc0828b4f1376 0x272c00a87db0156))) (q (q (w 0x160c16640ab8046 0x540b9cbcb1376 0xc1c05d40ab8156 0x31dc65f862d169e) (w 0x8c055819b01ce 0x2ee0b389008157 0x8c4e580150156 0x5418c81728157)) (q (w 0x119c30841738156 0x17fc074417b8c4e 0x6fc328883a8303 0x1d5a0c9c0e7192e) (w 0xb320cec7450ca2 0x25ec4f840ef81de 0x2a4c2a7860703fb 0x15b400a837d09ce)))) (q (q (q (w 0xfdc57b42078a42 0x181c39d8a1312fe 0x174c588835d0c2e 0x88e290856d0712) (w 0x88c2738b3d040d 0x15b400a85210e3e 0x25fc05e8cee840f 0x181c1ae839f0862)) (q (w 0xe242e9865f0c2e 0x41a111c56d1332 0x31b410384b3020a 0xc4407383150616) (w 0x540bd80ef05ea 0x31e4055817318ee 0x41601189cb00da 0x18b42ba80db05cd))) (q (q (w 0x2a4c23584730a06 0x176408286170c22 0x2814111837d059a 0x31b463c82070326) (w 0xc4407383150616 0x5ec07782f50156 0x272c036817318ee 0x2eca116c0150046)) (q (w 0x17042888a930c0e 0x64c111837d045a 0xc440738207140a 0x31e40b98c7705ea) (w 0x31b42ec810500da 0x3bc05583150616 0x8c4e5817b059a 0xe3c4ec40ef802a))))) (q (q (q (q (w 0x17a43918c7111da 0xbd411585910c6e 0xbbc1798ca3194e 0x5cc63b85dd132e) (w 0x2404316860f0c2e 0x8c00a89cb01de 0x65439a8416820b 0x1b8436e867912c6)) (q (w 0x17646514207893a 0xa111c6e712b2 0x8b606d8105820a 0x8de50285e509ed) (w 0x14844b781290a9d 0x8de08089cb046e 0x14842a781291995 0x127c4c582228477))) (q (q (w 0x8ec502810709ee 0x31dc4e5823718e2 0x11fa111c1010c5a 0x8de3168a05020e) (w 0x31c40ce84151945 0x8dc4bd8b3114be 0x8b40828223083e 0x1b463c819b01ce)) (q (w 0x5ec0b98c770156 0x15cc01189cb1202 0x3bc30a84530c1e 0x6ec07340ab802a) (w 0x416598819b033a 0x332a111c19b0325 0x2ac0d58223020a 0x5ec077860f0ae6)))) (q (q (q (w 0x272c0368c7902e6 0x662011c0150046 0x274407886e10cf2 0x114c0ce85ed00ea) (w 0x260c5988c7119a6 0x320c00a897b124a 0x251409d85510966 0x1b64e585210d4e)) (q (w 0x272c055c17b0029 0x4164fc821681df 0xbd417e80e718ea 0xe3c6688ca682e7) (w 0x18e4391898b093a 0x1fd40a8861702e6 0x100463c85ed1622 0x334c393845314ce))) (q (q (w 0x260c1c4806d18e2 0x31dc077897b124a 0x29b40118c83002a 0x1a9c4a285510966) (w 0x291a036c9cb0a42 0x1544353806d19e6 0x1b64e580150a42 0x2b142008b810ba9)) (q (w 0x544dd862115fe 0x31e43eb8c7482f7 0x73c0de80e7197e 0x2a4c222819d03a6) (w 0x196411884010d4e 0xc8405a4199940a 0x31d41ac8cbf039f 0x28140d581930372))))))) (q (q (q (q (q (q (w 0x8b622989f08447 0x32fc5eb8a2b086e 0x31d41ac81cf1396 0xe241df83bb0356) (w 0x127c06d85b0839f 0x10dc4c589f108a6 0x18e465f819d0e46 0x39c17e81d103a6)) (q (w 0x12ec1118c79039e 0xeec1df8bdd0bda 0x320c4e580150712 0x185c51086a7140a) (w 0x31d419541cf8cbe 0x36c09881330076 0x18e4391898b093e 0x24e40b180d902e6))) (q (q (w 0x320c5158cbf1396 0xec63a413398ee 0x4cc63c81930446 0x32fc50284bb0356) (w 0x4ce63b8c831456 0xd6419081630209 0x6f40738c7918ea 0x32fc099819d03a6)) (q (w 0x17b427684531456 0x334c28487270a1a 0x185c0e7837d07ee 0x540cc8a210cbe) (w 0x281464189cb0356 0x246c409410598ee 0x4120b9c93d0267 0x1b4011817b01de)))) (q (q (q (w 0x19443ce41058356 0x29040b9417b8f16 0x6740e28cbf1396 0x6ac0d98c790392) (w 0x5ec296810482e7 0x1b450289cb02e6 0x6c1f341058356 0xaa200dc06700c6)) (q (w 0xa6c152808100f6 0xec00d80a90142 0x24e41ae835b18da 0xd640c98c7902a2) (w 0x542cc853f0356 0x272c0b9817b0a5a 0x64e1ac80e68037 0x5ec00d819d03a6))) (q (q (w 0x7440c9401b82e6 0x5cc0bd801b197e 0x5cc6658a0482e7 0x4160d589cb020a) (w 0x2c0410489571429 0x68c0d280510042 0xd340748165067a 0x1d1a028c1ab068a)) (q (w 0x50c3c687af035e 0x1e4c6458c090287 0xd1402885210d4e 0x146082834f0356) (w 0x5ce687864f0429 0x1440828193869e 0x16602c877a8333 0x1620e7c34f0209))))) (q (q (q (q (w 0x73c3ce81c3038e 0x6640c888bb10b6 0x1c7c3a7405980a2 0x70c0e3840f039f) (w 0xd3c428889d0f2a 0x6640c880590c9e 0x4141a28051020a 0x16648d872080a3)) (q (w 0x330a082c38313a5 0x147c3fa4199835a 0x88e00388ee842b 0x2b5a118c3850b99) (w 0x76c54b423793ae 0x90e1ec826c847f 0x247a123c37f0bf5 0x18c427b42519332))) (q (q (w 0x95e1c08a6e84a7 0x120212fc1bb13f9 0xe0c1234263861a 0x9a62a68b8a848f) (w 0xb8c136c5770401 0x1a6c36a84610166 0x146c23d8c4906f6 0x18e2059c3ab0a8a)) (q (w 0x22137c49f189a 0x30d2139c3210636 0x2f7c5828639002e 0x1d417040178092) (w 0x3ec563429b871e 0xaa65d38614854b 0x16aa156ca950029 0x9fc1f3826106fa)))) (q (q (q (w 0x179c2ee8b490bd2 0xd342b9865b1786 0x8c19682ad04ce 0x9c1a2833d0692) (w 0x26ea00fc1a9003e 0x5400f80278b7e 0x7e19e8267069a 0x7c13fc56317fd)) (q (w 0x8c00a84970232 0x304154401f8352 0x7e00a81a9003e 0x127c0728995103d) (w 0x8c00a861108a6 0x262c1048c7d0982 0xd944bf86ad0c2e 0x103c63e84c11a36))) (q (q (w 0x141c19e826700a2 0x82208cc3450046 0x23c08c89e508e2 0x54013801f0126) (w 0x7e19e8267069a 0xb1424280ad0249 0xc04503812105be 0x1aa434084c101ca)) (q (w 0x9e4c587230dc2 0x9fa049c64f0e41 0x7c0b2811982ba 0x7e0018497002a) (w 0x21844a184bb0ae9 0x11c4320412589ea 0x99c152820901ea 0x540b2833d0006)))))) (q (q (q (q (q (w 0x24c4da4209803e 0xcec4f3427f82ba 0x273407d80928553 0x7c13382a901ea) (w 0x46419e401f8412 0x82424b801f002a 0x544197401f8006 0x24434a83e681eb)) (q (w 0x24e40d08137128a 0xd7c0a8852d03aa 0x141b089cb04aa 0x246110821d01f6) (w 0x46604782350511 0x87413880910006 0x15f46514091800a 0x31c465385dd071e))) (q (q (w 0xb42f4822b0482 0x41c09a84ed0502 0x23c07a8adb01b2 0x3ec00389cb092e) (w 0x244195800318ee 0xbf40778361092e 0x8c00f8c8318ee 0x281453b8ca28123)) (q (w 0x18e430b8b1107ca 0x1ac447d89cb1332 0x41a06cc6b512ba 0x3d64e584b302da) (w 0xc14885dd1945 0xe242e980d906d2 0xdc0ce8c6d044a 0x14404880390062)))) (q (q (q (w 0x8c64182fd01de 0x125c00f8c7701ea 0x2460ef8cca8073 0x543148a950005) (w 0x3be35c871c81b3 0x26ea01cc0d90071 0x3d600a80d982ce 0x2ca430840398072)) (q (w 0x2d0c24f845303ab 0xbec0728051002a 0x31dc0118c83197e 0xe400f80f5169e) (w 0x194441e4039892e 0xbf45ab40f59172 0x194441942098976 0x120c2e5424190de))) (q (q (w 0x15142a483a907e6 0x23ec4ae849d0c72 0x1ab435886b51316 0x542fe83650976) (w 0x832140c24101ea 0x1b0c2c6866f008e 0xea42c783f3194e 0x152411585770716)) (q (w 0xb7424e863b0a8a 0x25f44c588fb12ba 0x1ac435a861d058a 0x83c1b2897f0d5a) (w 0x82407580f30502 0x272c00a845308e2 0x12ec17e824101ea 0x14400a84bb03aa))))) (q (q (q (q (w 0x320c63b82fd0072 0xf1a023c023003e 0x142c11b862902be 0x272c29080150c22) (w 0x77c036809081d7 0x3945ab40919396 0x114c0488cbf169e 0xbf40238a0501d6)) (q (w 0x320c24b805118ee 0x11e01c801f0046 0x281465f8b430a81 0x2f2c272851305ea) (w 0x26941be859d1386 0x114c238820d02c6 0x18844d78611059a 0x5401c80471376))) (q (q (w 0x272c0118c8300a2 0x2b1418e4039803e 0x26ec3108c73059a 0x3ba023c6a7002a) (w 0x18ec16f8483075e 0x11c63b83011456 0x15142a4851107e6 0x262c35486e70e46)) (q (w 0x3d402885410dc2 0x39401c80e70482 0x12f4011801f1906 0xeb40568a268123) (w 0x48c09082df091a 0x1c8c34086a91316 0x18e41f9847b0e5a 0xc0430b890f0b82)))) (q (q (q (w 0x542fe8c770c22 0x3d44e584f500a2 0x8c64180e50482 0x2524056c453097a) (w 0x7c00a809108a6 0x26bc294874c8123 0x272c00a8325008e 0x114c06d849e81d7)) (q (w 0x196c0c38611147e 0x544d781dd1482 0x1b9c4c589cb0a52 0x31dc25d85110a8a) (w 0x39c0488cbf01d6 0x3be028801f0072 0x3bc079c32118e9 0xe40738091197e))) (q (q (w 0xc6c63640ef803e 0x2b9c10b41218642 0x4841ac8c7513f2 0x77452080ef06ae) (w 0x24465f803901ce 0xa048c01f1396 0x1b466540ef96e6 0x24450281e500db)) (q (w 0x7c4e5803901ce 0xe603689ca803f 0x9c19a86a91609 0x2b44e88b2d0dc2) (w 0x320c02880150bfa 0x18c400f8c790046 0x1b40798cbe80db 0x24617a8039140a)))))))) (q (q (q (q (q (q (q (w 0x242056c32318e9 0x28140568c770976 0x3ac61740918072 0x2b600a8621008e) (w 0x3ae1b78ccd18e9 0x3aa036c30100d9 0xdb4048c3450122 0xb8c136863481d7)) (q (w 0x19b434f86170d32 0x6417c82ff0c22 0x4f400b87cf08a6 0x2a8c4e884a1027e) (w 0x262c47d8afb0bf2 0x1b9c37486790d52 0x31dc25d85450de2 0x28140bd80eb015a))) (q (q (w 0x17f428885210a5a 0x272c24b8051002a 0x7c63c80f10482 0x6601183451906) (w 0x2ca056c5251395 0x1b4c31c824d0002 0x15142a4851906f2 0x1b9c31a89d10942)) (q (w 0x1a1447d86a5130a 0x6740bd80ad0d0e 0x542fe81f303d2 0x272c27a824101ea) (w 0x320a000c4bb01e2 0x31dc25d802300da 0x1b61a28019008e 0x1cc28c866106f1)))) (q (q (q (w 0x1b9c2fc85450a92 0x1b844c587cf0cf2 0x127c0a0813f027a 0x2039c0f114fa) (w 0x1cc22986110c2e 0x7cc0f4819d02f6 0x5425d806d197e 0x8c641809100a2)) (q (w 0x7c63c824101ea 0xd1400c804718ee 0x2b430b805e8003 0x31e402880150c22) (w 0x7dc65f8301003e 0x31dc0488001140a 0xd146418019008e 0x504013405f8046))) (q (q (w 0x17c2298a7d093e 0x7c465f8b4f02f6 0x31dc0008a0503ee 0x31e40788019008e) (w 0x8c04883451906 0x125c02880150bfa 0x13040524001803e 0x25ec12f8c708033)) (q (w 0x12cc59e854f1946 0x32fc0fa819d16ae 0x148401c86a70032 0x114c2338209140a) (w 0x3c44e58051002a 0x320c17e801f18f2 0x6600080e70046 0x14242a783f703f9))))) (q (q (q (q (w 0x272c25981070a42 0x6430886270ae6 0x185c4bf8015092e 0x5417e80190c22) (w 0x320c00080e700a2 0x25cc61840198046 0x166c3a68a051946 0x2f8c17a8cbf17e6)) (q (w 0x262c35b86e706ca 0x29f424f813b0dc2 0x5431080f11396 0xb4413e8c6c8073) (w 0x270c528859d08be 0x114c01c84b31356 0x18844d78611059a 0x39c00c8c771376))) (q (q (w 0x5464189cb18f2 0x400f80510046 0xe60b48abc8033 0xd94125828d1851) (w 0x2bec09e866106ce 0x1b8403b86b70cf2 0x233c1c784a305c2 0x114c2ee85e711b2)) (q (w 0x3c446287f310ea 0x1c34009834f0f46 0xc5cc84710072 0x1f14417886118fa) (w 0x7c0288023002a 0x2742023c0190002 0x9e44dd405f9686 0x65a023c015008e)))) (q (q (q (w 0x59c30a406d8f06 0x1852023c015008e 0x1eaa039c01504f2 0x3c409240779422) (w 0x257c0194091902e 0x1ee4056c365014b 0x3c422e40eb8f5e 0x25740198821115a)) (q (w 0x3ce35686b51316 0x3ac07983650121 0x8c66885110c62 0x11c000801f00a2) (w 0x148424b847308a6 0x982048c0730a06 0x183c2d080410b12 0xd241a6865b0e0e))) (q (q (w 0xe3c41383670516 0x1adc4c58817093a 0x15d437886e701e2 0x268403b84bb0066) (w 0x5404882f50a0e 0x400f80510046 0x114c02386310032 0x148424b84730a22)) (q (w 0x17a048c0730a06 0x209442b8c610506 0x89c11082250f76 0x14a429080910712) (w 0x7c24b80510046 0x114c02386310002 0x24600a807308ce 0xa6c34582490401)))))) (q (q (q (q (q (w 0x1d1c09d80090026 0xfdc3118a210faa 0x2bf459e80351812 0x214c34c834d0a9e) (w 0x130425d84b70ed6 0x212c07886310966 0x215c1c483ed10aa 0x1c8c00b85f881d7)) (q (w 0x1b844c586790d52 0x212c075849f14fa 0x3c419980150bfa 0x1a641c7820081d7) (w 0x19b41088bdf0946 0x2c434f897d1316 0xd9450b86ad0406 0x17e457d804900f2))) (q (q (w 0x1a34024c0f10666 0x1d460487488163 0x21ac3b6886905c2 0x130425d80b106e2) (w 0x1442fe80eb00be 0x114c02380190002 0x54039846708e2 0x137c1e540b18122)) (q (w 0x153c59e8c0907ee 0x125c259899b16a2 0x2d0c24e40eb904a 0x2562075c63101d6) (w 0xe3c50f40f3823e 0x205c1c480eb01eb 0x14401180b1104a 0x114c0238001003e)))) (q (q (q (w 0x24400a807308ce 0x3ae07a849c8163 0x1cc22980511686 0x47e0008023102e) (w 0x1d41b4849b0c55 0x107c415829104be 0x1c7c2a78b3d0e86 0x47c259899b16a2)) (q (w 0x125c0288023102e 0x119c02386310002 0xe04048801500e6 0xf9c26f411f8162) (w 0xc33c803915f6 0x6402884a30dc2 0x24403984530816 0x47c07880b106fa))) (q (q (w 0x2c9466888f28073 0x48625d8631092e 0x2a7c3aa825f1195 0x4842a7844919a2) (w 0xe3c25980f1092e 0x179c0248a9e8243 0x18dc39686790006 0x185c01c83710242)) (q (w 0x14400a85fd1526 0x11c00c8001092e 0xdf4048807308a6 0x22b201cc11f0162) (w 0x122090c38f0bb2 0x21a425186e10cf2 0xe459e88530242 0x6400080510bfa))))) (q (q (q (q (w 0x54039846708a6 0x3c405883810122 0x11c25d84b3023e 0x5c02f884a8073) (w 0x19e435487230bf2 0x274453e86e11316 0x17f408f80f10072 0xccc0008051002a)) (q (w 0x1cc22980470032 0x12746688bb88073 0x114c20586831316 0x33443de40b18f5e) (w 0x107c1488b5d0b22 0x1c7c2a787c10e7a 0x12ec3b087b9167a 0x1ebc05884b30982))) (q (q (w 0x7c02880390f76 0x1cc23380470002 0x1fb201cc091002a 0x141441587190522) (w 0x12cc4cd8633167a 0xbf4412840b092e 0x81a058c631187e 0x30fc058807501ea)) (q (w 0x3aa058c2fd0c62 0x20ac4ac86e71316 0x2c438f88211792 0x119c048801f00ee) (w 0x209400a805108a6 0x1cc00086310a0e 0x8c023803905fa 0x2094058871f1336)))) (q (q (q (w 0x114c24b805105fa 0x24400a807308ce 0xe403b86310a0e 0x8c00f8001008e) (w 0x256453880028123 0x12ec4e8898b0dce 0x2c642b871f10a6 0x1d1c14d8cd110b1)) (q (w 0x1dc04888170162 0x1cc22980390a0e 0x400f80510046 0x153a01cc0470c62) (w 0x2a72039c43d1826 0x9c09d876b12e6 0x3c442b89d114fa 0x1c244c140918966))) (q (q (w 0x1844284862707aa 0xd3c039809108a6 0x14400a85fd0a42 0x11c00c8333003e) (w 0x213442b8023102e 0x2ca048c0010072 0x1b9c31c863505fe 0x1a1c34288fb0d4a)) (q (w 0x1f5457d8ab90026 0x8dc30b878d0276 0x114c3088b450a16 0x212c27a80510bfa) (w 0x8c40b80f110aa 0x645f680470976 0x2172058c0150002 0x262c37381e10bb6))))))) (q (q (q (q (q (q (w 0x8c40b80b113a2 0x12ec3a38039109a 0x11c000809110a6 0x27442298b1c8167) (w 0xcc075c6e71316 0x214c25d80b30a22 0x11c02880150122 0xe44268023102e)) (q (w 0x12ec07540918002 0x5428889430066 0x205c27a804700a2 0x401c884d0046) (w 0x141c25989028167 0x4ec38f807315f6 0x184428588530c2e 0x14400a84530162))) (q (q (w 0x8c40b80470c62 0x401c884d10ae 0x1f92048c0b30122 0x14341ef80b18bd2) (w 0x3c40288a7d0276 0x640598023102e 0x2440008039109a 0x12ec03988528123)) (q (w 0x213405980910966 0x11c000801510ae 0x2c400c40918072 0x122a058c50d07be) (w 0x266c4d080b10276 0x125c028802300e6 0x12cc04886310002 0x2c600a80470976)))) (q (q (q (w 0xc5ae85e71959 0x297c3a588830522 0x153c38f8c85083e 0x2c443d876f18be) (w 0x12cc26084bb0d4e 0x18c40288023002a 0x2c60488039008e 0x3c45ab868d0a4d)) (q (w 0x144011881b18be 0x24401c80470c62 0x241c57d40b38162 0x142c30b813b0c72) (w 0x5402f84530c22 0x2c4048804700a2 0x3ae4aa860e80bf 0x1bb42e787ed0e59))) (q (q (w 0xfcc28c842f0d86 0x3aa07ac0330a92 0x164407a86e911f6 0x542fe82cd104e) (w 0xd3c612830300a2 0x1f2c40c86310032 0xbf4011882b1046 0x2440588cd1008e)) (q (w 0x542f2899c81eb 0x14407a897e823f 0x24408f86170162 0x2cc2ed80b3008e) (w 0x11c17e805e81eb 0x2a7442f405f8122 0x142428583d50276 0x107409d88008243))))) (q (q (q (q (w 0x2f4454e83d512e6 0x114c24e849f0716 0x125c5a1868d0242 0x47c32c84088243) (w 0xf54579834d00d2 0x484283871f153a 0x2084039897b069e 0x2cc07a86a700be)) (q (w 0x14401180150162 0x18c400c8001003e 0x17e04880ab008e 0xb3441380eb1055) (w 0x8c00a85e50bb6 0x208401986e911f6 0x144011881b1336 0xe40238631092e))) (q (q (w 0x1a602f85210a22 0x183a055c2fd0d19 0x542f282cd0cb6 0x2b443d40b180be) (w 0x148403482fd0162 0x144048805f0a22 0x1eca02fc039008e 0x7c01c805f0dde)) (q (w 0x17e05584188073 0x14402f834f0f39 0x346c01180cd0032 0xe467d80470002) (w 0x33a02fc64f003e 0x1a617e817101e2 0x1ab434284f3039d 0x12ec3b9819106ca)))) (q (q (q (w 0x3c41b5826f1496 0x2d0439686e1113a 0xbf450b833305fa 0x2f2462c409181e2) (w 0x468d828f0157 0x1e42fc40ad8072 0x285c356869f0d0a 0x4fc078821306ca)) (q (w 0x12424c84788163 0x1a144be86d7002e 0xda403c86ad02ee 0x1cb437080f111f2) (w 0x4f419982fd1682 0x5c0568090802f 0x17f4034813d0162 0x641998051002a))) (q (q (w 0x346c01180cd05fa 0x7c67d80470002 0xe402f88670fba 0x41a787948003) (w 0x601c805f0032 0xe400086ef1879 0x23244808c7e8003 0x42f68015059a)) (q (w 0x2f410640178046 0x24741cf8a1307b6 0x237425682cd072e 0x25c235890102ea) (w 0x8c00085ed135e 0x16440554019802a 0xd9435888fb0c6e 0x2dfc106401f80a2)))))) (q (q (q (q (q (w 0x24144cc8af3143a 0x240400c82cd09b6 0xbf464180cd08d6 0x42f689af0a0e) (w 0xd8431880150046 0x18442598b288073 0x17b4028846b0032 0xe400a80230002)) (q (w 0x5c01c801e8033 0x59c307861719a2 0x1e5200bc0150032 0x346a00cc79d0c9e) (w 0xe64e5801f868a 0x42f680bb002e 0x17b200bc0150046 0x5401180010176))) (q (q (w 0x406c8c7c8003 0x1432000c015002e 0x5e290888f162e 0x8e01182b91395) (w 0x87c0cd8313049d 0x167c5e58238808f 0xbb2024c19b0626 0x18c44918c9b1742)) (q (w 0x11a028c19b0626 0xa242f540478092 0x145bb823104e2 0x2fc31081170db2) (w 0x102c5a682f10586 0xc4c3188923094e 0xd4c028804903ca 0x98a02fc19b06ae)))) (q (q (q (w 0x19ec27740698bce 0x1c2c17881290782 0x8cc16689ab1796 0x178c02880491836) (w 0xc4c318892306ae 0x87c03440918336 0x17c402840698336 0xd4c1a2835700be)) (q (w 0x17e0cd831306de 0x11c131835700a1 0x17e02f83450336 0x1a61ab806900a1) (w 0xd141ab804900a1 0xa024c05f06a6 0xdbc1a983450122 0x126024819b0626))) (q (q (w 0xc024804700d1 0x1a4c0014047868a 0x11a028c14d0093 0xfdc1f140479792) (w 0x1a65ac883a80bf 0x2463b483071091 0xc0426580f3003d 0x31f462c8c3d019a)) (q (w 0xc7c43040ab881e 0x1de03b87c4815b 0x20ac42e82fd11b1 0x2ce183890c8163) (w 0x21843b58c0b10b9 0x2ee429884d10b2 0x3ca067c27d15fd 0x3e406440d985fa))))) (q (q (q (q (w 0x3ae14e82968193 0x1a9c59e83e51485 0x16442c68c8081e7 0xb7431d822b0b1e) (w 0x1a0c358897d11f6 0x141c63e81ab06ca 0x135425284d70aa6 0x346c57e84010966)) (q (w 0xaac1a28a930cbe 0x3d662c80cd0002 0x3341808683003d 0x272c2b380010572) (w 0x182407980f4822f 0x159c4e580010572 0x3cc594860c81e7 0x33ec0f28d1b02ce))) (q (q (w 0x45c4be82df01be 0x133425982ab0356 0x33426b840f0602 0x272c2b380010572) (w 0x37e4d984d518fa 0x346c1a78c8712fd 0x100432f83450c2e 0x290c06f85531662)) (q (w 0xc0426684b31366 0xae406684d7081e 0x31f44e585670002 0x1bbc01740df89aa) (w 0x36c50b40f58ace 0x31f425682fd022f 0xd1457f86091a36 0xae406682ab0cbe)))) (q (q (q (w 0x407a85510356 0x293406f85671396 0x2bbc2ec8104823f 0x153c25483b30712) (w 0x182c079407380e6 0x47c200807308ca 0x406f80f50a9e 0x2a4a039ca4d0ace)) (q (w 0x430480df9792 0xbf450b40f38ace 0xd3c68d8173023f 0xae406682ab068a) (w 0x4864e585670002 0x6441db89c318fa 0x12a425680db00e6 0x2dea091c56701e6))) (q (q (w 0x12a409183890b0e 0x3ce526856701e6 0x31f425680db0241 0x432f8aff0c12) (w 0x48e03981910ace 0xdc092cad10269 0x17a41d280ab004a 0x36c2578cd10006)) (q (w 0x19645288c7d0242 0x2e43d381230ba2 0xcdc1a7834d02e6 0x415c82b5068a) (w 0x64452689cb0ace 0x3cc1c1837d00e6 0x2ae0c989ca804b 0x103a012c0f50049))))))))) (q (q (q (q (q (q (q (q (w 0x36463e84dd00aa 0x272c00082b9019a 0x256437886b70ace 0x64461e80250966) (w 0x31644e5801f00e6 0xd14055401f8bba 0x1cc0c889cb003e 0x202200fc6ef0006)) (q (w 0xf7c0ac402586a2 0x58c0af87d480ab 0xb8c33b84a280e7 0x3ce64a888281b3) (w 0x3d641380f10f79 0x48640a864d1059 0x2d2091c9cf0029 0x15b406540418082))) (q (q (w 0xc941af40b59332 0x89c1128b691246 0x14842968999016a 0x48c68986210c62) (w 0x209c0728778816b 0x133a09ac47d093e 0xbac05480e5119a 0x60c0c488a5191e)) (q (w 0xc8c12a835f0a5a 0x48c3108045062e 0x1d42054c2d105ea 0x198c02e802d0102) (w 0x15e428785950276 0x25242ac85bd05ca 0x114c06d80e315be 0x21ec1c7847d0942)))) (q (q (q (w 0x177c2f087b9115a 0x21a43f088b10332 0x20ec50287971152 0x23b4334895d0a8a) (w 0x1abc35a86851316 0xed425981230d5a 0x136460183c309ca 0x109402584a0805b)) (q (w 0x216442682bb00bb 0x1b9c2ef85e11316 0x212c07388310fa6 0xd944b380ed10ba) (w 0xbd409185fd005a 0x136460184e50966 0x6ac35089c0805b 0x1dac5c1877481c7))) (q (q (w 0x14f419480e3005a 0x2a410e835d06ae 0x139426c83c31806 0x144425984eb0776) (w 0xe041bf837d1792 0xb616882f5016a 0x2812054c9cf197d 0x25744f780e5939e)) (q (w 0x172076c3650d6a 0x1b9c12e82bb1316 0x21644f784bd0bc2 0x250c07388310fa6) (w 0x2a4076885d1096 0x2f2428885fd01c6 0xf141de859d05ea 0x2944022835706ba))))) (q (q (q (q (w 0x13d41c082d10c42 0x2d45008c030a42 0x176091802d1386 0xaec59986f90af1) (w 0xb242f0855904ba 0x21744a180e710b2 0x48c4e1858f0a22 0x1bc13540a989ea)) (q (w 0x22f443888cb01e6 0x9740f684250146 0x305a051c5af0bc2 0x38e0918001059a) (w 0x15142a384b50145 0x28c5af88ac8147 0x1acc35a88ed12ba 0x17f405483650d5a))) (q (q (w 0x14844e1858f0a22 0x48c16485591806 0x1d42051c5e104ba 0x286c3cb8853038e) (w 0x28c0d586a10153 0x280402e831901c6 0x167417a8bc90a42 0xd744e183c5077a)) (q (w 0x1141ab827b04ee 0xb44310802d14a2 0x17609180b50702 0xbc43c81491805) (w 0x1ab447685e10246 0x336404681ab06ca 0x1744e585c905d6 0xef4022835d06ae)))) (q (q (q (w 0x270c528858f0b3a 0x188417a82d1005a 0x2d41c0837f0246 0x2f2c1e089aa805b) (w 0xb609180b5005a 0x17642e84251099 0x2112051c3e1170d 0x2dcc49740b5884a)) (q (w 0x83430a40ed8356 0x12b428588e7017a 0x334c2358ae907c2 0x5f41518c42817b) (w 0x31c41af805502f2 0x163c15f85ef008e 0x328c28687270036 0x28141fd84011796))) (q (q (w 0x13a4289832707e2 0x2bfc2e284eb09c6 0xb2c3d38a510966 0x1a9c4e580cf0002) (w 0x6e0918621005a 0x11c286889f1995 0x38c1fd84011942 0x16942cf854b059a)) (q (w 0xa9c57f8bcb0782 0x416587a714a2 0xb435389cb019e 0x6e00d81230c42) (w 0xc5c317859906bd 0xb2c3d3801b0646 0x48c06789cb0002 0x1a200dc02d0d4e)))))) (q (q (q (q (q (w 0xbac45281d104b2 0x6e4e7801a805b 0x12744e88b1901e9 0x15624e8bb9093e) (w 0x12cc25d81751805 0x3b60768bd881c7 0x3d61a2834f1915 0x1c7c5b9834f01d1)) (q (w 0x3d461d87bb0356 0x56c5b641499876 0x14d4224866a82b3 0xcfc1a08a5a82cf) (w 0x1eec38f417196e6 0x6ac07a817101d2 0x91a07ac14918b6 0x290c21f8b31089a))) (q (q (w 0x25c20a4cae316e2 0x8841908a9d0082 0x14cc2978537043e 0x5c659887388083) (w 0x4c20b9c5210acd 0x29420bac13705a6 0x6ec3a141778c42 0x5dc0224179902e)) (q (w 0x1f040d8879e82fb 0x61e323884c8307 0x5b20c4c00715d9 0xad40004193953a) (w 0xb440224199802a 0x1164d58177013a 0x1d7c3ba81cb0ed5 0x5de0e18796813b)))) (q (q (q (w 0x1120cdc6cd1489 0x6ec3e04045819e 0x1eaa067c85d0eb2 0xb1c14c417982f2) (w 0xb1a0e7c8570e8e 0x6dc0dd87390ea6 0x2f8455641cf839e 0x8c2b341d582a2)) (q (w 0x1e040db87c48047 0x8841128c6c83c3 0x7ce12c883a83e3 0x2ffc06280c104e9) (w 0x1e62060c2b91516 0x31642b87bb0362 0x1e520d8c91b0de5 0x30042a841f58ca6))) (q (q (w 0x196c06541fd8aa6 0x682100c46b0a16 0x52a0a6c14d00f6 0xa4442d414b81fe) (w 0x33c457741a18eae 0x5360eb814c8407 0x2fba103c1d916f1 0x77c5c8420983c6)) (q (w 0x5260f78148841b 0x291a107cbf90eb9 0x1282108c551151a 0x2a6a109c38f0976) (w 0x143c28583c90a22 0x1b9c4ea8508843b 0x6543e486850792 0x5210ec21d0276))))) (q (q (q (q (w 0x1304211421f8bc6 0x8ce0fb81fc8457 0x94a11cc31905dd 0x8f62f382f1047a) (w 0x1fea123c21f1021 0x178c3b24249808e 0x5c235839e8497 0x32fc19c84d309aa)) (q (w 0x1ddc1258001003e 0x92e2ee8764802f 0x17a401f802908a1 0x12b4257824b0ec6) (w 0x44449a89b7002e 0x18fc00a40298ece 0x5c3b385e30052 0x11ac2908a028053))) (q (q (w 0x5842f1890b003e 0x159c2908a1c8223 0x5c57c8763080a 0xa601482db0222) (w 0x594088c5e3003d 0x23943b28029049b 0x2f7451d40298eca 0x96629b8550849f)) (q (w 0x97631b83630be9 0x32fc45285210179 0xfa2130ccbd002e 0x7ec00280850bc2) (w 0x28d44b682d5022a 0xbc205843901ba 0x14dc4b8852102e6 0xa400b87770a66)))) (q (q (q (w 0x1194371408584c2 0x102c4bd82d5012e 0x153c13080290eee 0x5c206ec017010a) (w 0x1b8c06d809704be 0x92c3be8777095a 0x153c01487610ed6 0x11428380dd0ede)) (q (w 0x7ea06ec017010a 0x11940b8cb31069e 0xa4130877701ba 0x5c042854f0aa2) (w 0xae404b817081bb 0x984014877701ba 0x21400b85510a9e 0x32c01740178246))) (q (q (w 0x5a014c5e90ac6 0x93c0174085868a 0x2160428260812f 0xd8404e834f0059) (w 0x48e5f7876481bb 0x48a06ec4f501b9 0x27406e877302a2 0x6ac1b088cd108e)) (q (w 0x2404123409d8eea 0x2741ac876a81bb 0x2d1c47587628247 0x48c6498bd71236) (w 0x2292091c7750356 0x1d8c03d81a502c2 0x21c3b2407b968e 0x324c03d8109034e))))))) (q (q (q (q (q (q (w 0x1ee09187750356 0x48e3a180751035 0x5c63ae8075110d 0xafc06180c70a15) (w 0x272c00085210596 0x18bc0618a28818f 0x142a0b9c0470e7e 0x185412341fb8a42)) (q (w 0x23461082108497 0x90c389408d83f2 0x8460b1869283f3 0x31f406589771415) (w 0x492127c5630bc6 0x1e0403e803d0966 0x10944e3875d1532 0x21845cb88b5082a))) (q (q (w 0x26941a680350172 0x31f4249834f068a 0x225c08d80f1071e 0x221c463818d049e) (w 0xcf435e85e9119e 0x14535882f0e0a 0x177446c85e30ac6 0x16cc4df8b12806b)) (q (w 0xa441b387f10d5a 0x22d43ae8ad510c2 0x253c0ef81db03ba 0x23644678887112e) (w 0x2e41008c7c8173 0x158c2ee8a6b0bd2 0x26dc34985e311aa 0x331a01ac0350f8a)))) (q (q (q (w 0x6ec10740b996e6 0x2e44308459015a 0x2e63e281ab118e 0x6b443083430f45) (w 0x1f1405c878103c2 0xd601a81ab0d26 0x177404188e911b1 0x2e5a041c28b0512)) (q (w 0x225a05cc235069a 0x252c63e80f1101a 0x20c03780210bc6 0x1c1446380b90512) (w 0x229a010ca6b105e 0x225c209880d09fe 0x17e40ca842901b6 0x26fc0b8875d032e))) (q (q (w 0x2e5c3568b2f0d0a 0x3ac13b836711b2 0x221c46380210516 0xcf441787c50bd2) (w 0x2e5a010ca6b0e0a 0x6ec1a5875d165e 0x1c14430802108b2 0x331a010c3450f8a)) (q (w 0x20e4638a0f0232 0xa9406d8507142d 0x20bc430808f0352 0x84047808315ca) (w 0x1c1415580351266 0x8610f8a6b067a 0x1c00089330029 0x1af412340358016))))) (q (q (q (q (w 0x2e60c482468107 0x50c06281ab0a39 0x1c7c64540eb9916 0x3160748143018a) (w 0x1ce204ec09d0ed5 0x1d8208cc73d036e 0x46608c81cd0376 0x17b208dcb9511a1)) (q (w 0x16a060cc030182 0x11ac123405b80fa 0x496306824680fb 0x157a0b8c613048d) (w 0x24cc12341898bfa 0x76e3038246832f 0x91a0eec5fd08ed 0x119c12342018c42))) (q (q (w 0x87e2388246841f 0x91a11ac46f048d 0xae4123424f8c12 0x98615e824684bf) (w 0x91a131ca37048d 0x2c2c123426b95fe 0x416082824684db 0x91a137cb7b048d)) (q (w 0x17f42234271854e 0x9de3c2824684eb 0x91a13dc63f048d 0x1664123427d8e22) (w 0xa2616782468503 0x91a145c5fd0819 0x1894123406180c2 0xa3e2fe890a851b)))) (q (q (q (w 0x91a14bc9bb048d 0x2aac12340cb8196 0xa6e5e582468533 0x91a14ecbdd048d) (w 0x26ac12342a3901a 0xaa62ae8246854f 0x20fa156ccaf048d 0x110412342af8bfa)) (q (w 0xad62fe83088563 0x91a134c5fd04d1 0xbc12342b78f0e 0xae66428246805f) (w 0x91a15eccd3048d 0x17f434742c18896 0xb1656f82468587 0x91a163c9c3048d))) (q (q (w 0xb5412342c992ea 0xb462fe8566859f 0x91a00ac5fd0029 0x5f412342d3935e) (w 0x2f605e824682fb 0x28c2090c5fd0241 0x38c12342d58bfa 0x28e051824681c7)) (q (w 0x91a022c045048d 0x17f444642d79502 0xa6014824685bb 0x91a04bc097048d) (w 0x93457c40c18182 0xb862f18014848f 0x1f7a171c07d13c9 0x2b72172c247049a)))))) (q (q (q (q (q (w 0x4240d482871612 0x426126824705ca 0x1f4501865b0051 0x93408480f7051e) (w 0x109455840298222 0x1e740d987be81ef 0x21e04380028213 0x2fc449e87cd1345)) (q (w 0x6a64e780148223 0x20aa123c5e90fed 0x177c484424d8bae 0xb9e38f874285cb) (w 0x35e1c4840301ad 0x12444a7809900d5 0x68c06b8383099a 0x148c53a85530e66))) (q (q (w 0xb52035c1d902a2 0x175c2274099869e 0x27c41c480bd099a 0xaf414e807d07ee) (w 0x205c1ac878885db 0x323a177c1d1038a 0x1e240e18817068a 0xbbc41085210a6e)) (q (w 0xd4c15042ef8ece 0xbc61ab88051006 0x1041a983570e0d 0xbc43a181c91042) (w 0x2082020c2ef0356 0x72c0e382e785ce 0x6bc17342f3904a 0x1eaa0d7c8250366)))) (q (q (q (w 0xbcc40b81af0082 0xd6440b404185de 0x14dc41081d305cf 0xfba17bc0410f12) (w 0x5fc0f342f9897e 0x14e417c819f01f6 0x20406940fb904a 0x3ec29582f9033e)) (q (w 0x2064128539007a 0x204069c3a705cd 0x1e2429b82f70e86 0x1060d582ef0082) (w 0x444412871f01a5 0xbc43d540818356 0x1e2417981af102e 0x15640b840818102))) (q (q (w 0x16441b7893b02e6 0xd4c41382a1071e 0x17b41a285c50552 0x123c243826d020a) (w 0x20bc20f81a91486 0x2a34450881b1056 0x3044046855311be 0x205c3d58821182a)) (q (w 0x1e240e181ad038a 0x1d9c02081ab104a 0x1ac647408d8102 0x74441088a3069e) (w 0x1d9c4128359102e 0xb9a069c08d0102 0x23406987ab036e 0x5e2040c0810ece))))) (q (q (q (q (w 0x323a046c08106b2 0x13841a789251272 0x20843b3855311fe 0xd6440b81d3039a) (w 0x1040d58825011a 0x1fda020c0810e86 0xd4c1ab870716e6 0x7040e38767102e)) (q (w 0x2043a180410f12 0x114c09240418356 0x2360a88b6c8103 0x256a069c1ef0a61) (w 0x205c283836511fa 0x20ac082835904fa 0x2ea4020844d1662 0x5240f7816717f2))) (q (q (w 0x62c41280d30352 0x1cbc3d540d383de 0x17b417285ed0082 0xf6415e40fb8966) (w 0x6a441280fb1486 0x1f45a28c8281f7 0x8b2082c1a90a46 0x17b42788b3f06fa)) (q (w 0x1d9c07d82b9020a 0x6a4291881b105e 0x2c0c06640fb8f56 0x41403580fa820b) (w 0x91c0698743104a 0x1ac3a08c8e81f7 0x3ec03780750f56 0x206c0698743104a)))) (q (q (q (w 0x764046406b848e 0x1542046c825020a 0x148c01740fb937a 0xd740fc8c82820b) (w 0x207c32f825103b6 0x2a7420f86530802 0x29b42a8855300d6 0x206c40a8041104a)) (q (w 0x34c09180990a6e 0x6c04687ab048e 0x101c02684f28223 0x125c08881eb0ece) (w 0x1d0c40d882f0082 0x2343d5824701a6 0x44600d8359102e 0x1ab462082910499))) (q (q (w 0x24b432786851052 0x1ac2a782ed103e 0x48c3a188150082 0x2343d5824701a6) (w 0x26429b8359102e 0x4442f688250036 0x1ac0f58ce480d7 0xd3c29b81110bda)) (q (w 0x7cc0e98cc080d7 0x70c207408d85d6 0x1e2c0e5883a8133 0x6f400840d39062) (w 0x178401741118fc6 0x4960e881768247 0x2740928b8910a5 0x32640e48c62813b)))))))) (q (q (q (q (q (w 0x59e0fd8180824b 0x37415b80bf0545 0xce452440bf8512 0x37606e807d1486) (w 0x1f8a0b8c47b08f9 0x22e045808f1506 0xa3a0b9c29f0005 0x28243ea417782c2)) (q (w 0xde01b812e82f3 0x1f42097c2fd06c9 0x1a9a0bfc15f02c6 0xa400141818a42) (w 0x296052812e8317 0x15cc2b6864b04ed 0x1a9a0cfc89d070e 0x67c168801f0246))) (q (q (w 0x67e10480028247 0x26e2091c1810245 0x1eec43e800302ca 0xb7c582847d01b6) (w 0x1cb439186a91316 0x318414185910c76 0x1a440918a5d118e 0x20941108227044a)) (q (w 0x296c07885748303 0x4b43cc81a30396 0x319419c84b30a06 0xb1c13583290256) (w 0x15bc36081810536 0x48c4558a5d0ae2 0x41558651117e 0x293406586911176)))) (q (q (q (w 0x30dc2298221044a 0x15cc00a8299104a 0x89c4e781f10ada 0x30da091cbc919a2) (w 0xad411382d3181a 0x8940918047068a 0x1c7c091c221044e 0x4b64fd87e28257)) (q (w 0xaca0c0c98d0c75 0x6fc42e41ad8aaa 0x72638d849e835f 0x25ea088c1110d7d) (w 0x7dc11985550912 0x156c00041d18246 0xd54077800c83cf 0x45409181e906a2))) (q (q (w 0xba08ac047000a 0x48c0a441dd83ba 0x7a609183888293 0x25ba0f8c1231249) (w 0x48c4b841f78246 0x826091890483f3 0x290a110c12312f5 0x48c53442258246)) (q (w 0x3e091800e844f 0x22006c1230019 0x48c13840098246 0x8ce091852a845b) (w 0x1e9a04ac1230129 0x48c50942478246 0x9460918b30849b 0xa8a136c1231761))))) (q (q (q (q (w 0x48c60442718246 0x9f60918bf884ef 0x9a2141c1231785 0x48c4b642698246) (w 0xa4609186cc8513 0x4e214cc1230fd1 0x48c1e741398246 0xa7e0918b708537)) (q (w 0x2db2150c123086d 0x48c13942a38246 0x64e091819284e7 0x5620bec12302f9) (w 0x48c0cd41598246 0x7f609181fc8337 0x35a04bc123012d 0x48c07d40d78246))) (q (q (w 0x2fe09180be81f7 0x281206ec12301b9 0x3c46134123868a 0x1bbc43142a990ca) (w 0xae62ee87fc856b 0x21d2163c5e70ff9 0x5b443442d38036 0x12cc25d87b10eda)) (q (w 0xdc424e82a90456 0x1ff20b6c86506ea 0x27240b642a98bd2 0x6c0b6c8750d76) (w 0xae4438837706e2 0x148411280bc85bf 0x1b3c4708869147a 0x1aec16f86ff00fa)))) (q (q (q (w 0x6c329887510ce 0xdc4419864d0482 0x21c4436837706e6 0x2f615488630572) (w 0x8ea16fc5e30ff9 0x1f437182d70406 0xb3400f800101ba 0x1ff401482db05be)) (q (w 0x32a06ec7fd05c2 0xb7c166801f0402 0x28e435d887505c2 0x37443488e10d96) (w 0x1ff41bb837306e2 0x218c15c887110da 0x283206ec0bd0552 0x1e3c47084250396))) (q (w 0x1444290852d10d2 0x2101c37306e2 0x212c101816d0592 0x21bc3278867068a) (w 0xae4438837706e2 0xaa4431886d05be 0x1ff417080bd01ba 0x17b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,174),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1917043),(11,1013428126544494616),(12,128657491460124),(13,2039994),(14,8634062630274930524298),(15,15705260247),(16,74961887160650264221007992),(17,15705260215),(18,8265010639266368323617),(19,849263441162063704976221536281),(20,118210050777247),(21,12282290311),(22,8265123235306245652513),(23,995415378846400626),(25,12987052816778924843040),(26,15705006227),(27,55616823422429918951276679),(28,15705260096),(31,8080516178032161185927),(32,12214255649),(33,1121499123834839191),(34,136903963377778),(35,1581239),(36,87971601793163),(37,1271282688770091462077457424766480533688680471),(38,1292599617871151129),(40,87971601817739),(42,846820507706706249576388157522),(44,579422132977856125801994436714),(45,61057211016662830317445259),(46,8855365002463449587776),(47,1053962173599563979),(48,1121520564580049010),(52,8265006138415116664865),(53,123707273224246),(54,279803768244540444497489870862),(56,9150666050926625734753),(57,8080538682834816122944),(59,9150449851754554531870),(61,67707778701016043375304728),(62,120410953375858),(63,9731956871),(64,134155586125907),(65,842266599142613106),(66,123709487775768),(67,10671497359),(68,1121499123901980838),(69,67706930236360894014677025),(70,8265123235306245586977),(72,9150422813657874776121),(73,1053922586415644763),(74,121510733349021),(75,8302030246898474532978),(76,8634058094782082981917),(77,34155733468823776454246414),(78,1008911880117485601),(81,8670956121169920614514),(82,36573585126071831024295968),(84,1008911880117420065),(85,1053962172457820193),(86,9150593972440189042721),(87,3813882065134531181969828853543102339344777250),(88,9150666030035837517881),(89,299615645461932312132623532057),(90,8855274878243026100282),(92,8486470661086043594866),(93,41210936217157393979016444960349552672),(94,15435587639),(95,8338914727845095194738),(96,1017933376915390550),(98,105563720744993),(99,128657961468086),(100,64987511238522682488291475),(101,1099002568590942322),(102,128657491673142),(103,8855301933380123099169),(105,8265006138415385100321),(107,4462655062553777987662172801679512),(108,26297162157928486757777430),(111,134156123865292),(113,66195551420748845068066905),(114,15033909344),(115,128655746875456),(116,1008911880251736097),(117,8302021227051413110817),(118,8264929567876005888033),(119,106114214789273),(121,8855473096552094556231),(122,6899870500373311791134),(123,34155733468823776722993184),(125,1013428677307007133),(130,8302030246898272804978),(131,8634085150472828559449),(132,8633787881006215995425),(136,67705675727151245697269793),(138,7121154867514808877195),(139,5571209475026080645152),(140,711652313672458273),(141,9150666053128802877545),(143,4464404830053416042518),(144,102266796138550),(145,128657894416480),(146,54408008319310177917214753),(149,15100747921),(150,67706930159792552986853409),(151,1441218405574565920),(153,579422133937091328381411270790),(154,846820506821127387566534443087),(156,4239479217460481894408915371786376),(161,864778000343892001),(164,123709487816849),(165,968380033428308121),(166,716158662482206859),(172,1013430325232271517),(179,8080619765770252140577),(181,837756402579759239),(184,103366958025213128301256783),(185,12953460881),(186,7969808679346279465096),(187,6899902034917492613235),(188,58034195383254618657792033),(189,128655343976476),(190,1121515066552057970),(191,8080511661237051899962),(192,1544801199621603384),(193,8855148809891133005857),(195,7600923336368410181665),(196,1117027411990839411),(197,14429937823),(200,128657894621280),(201,1013430326373114009),(203,842271545871089778),(204,15705006261),(205,1013424278790725789),(206,128655343878160),(207,123705729695889),(208,8633940996796946661425),(212,115),(214,65289668969503738597408801),(215,8855301908088200896543),(216,542266100106548402828392579100),(228,240186967199498103152007438358),(231,72846082531392026856136735),(232,8302007726701180100761),(234,986376289995956359),(237,134705409843314),(238,66801195282514881545879698),(240,9150296712871999447073),(243,128655344189586),(244,14228750536),(246,1080987069696835665),(248,119311240405195),(249,123159933567072),(250,119857236893724),(251,123708950970521),(252,15101305032),(253,123709756686490),(254,1013430876330262681),(256,16712114290),(257,8154447231025725071425),(258,194621209395299),(259,1013410532143898771),(260,119311441690777),(261,98416089710726),(262,1013410532143874201),(263,120410819158130),(264,986384536400289931),(265,103367622153040725921095702),(266,1013430326440222859),(267,92918531571846),(268,95117554827398),(269,74960485190077466081837190),(270,542281209391555010140188172302),(271,120410684416114),(272,123709286916303),(273,8486488680436113793171),(274,123709622509772),(275,1013430876666159264),(276,1053968769125638291),(277,12618117929805699014681),(278,1121516718302879858),(279,1324087979945549830),(280,134156191015117),(281,14832836817),(282,118211661160562),(283,1053963273782313099),(284,1121496924475826326),(286,6789226074074258546785),(287,6899870500923605393498),(288,15704997955),(289,8670987648569556959387),(290,1040449725516931207),(291,98968060395688),(292,15503646784),(293,124258908258418),(294,120410617757896),(295,134704335839346),(296,123709286916241),(297,1035928528602734689),(299,118210990121095),(300,123709554950301),(301,14362001441),(302,7627097171416228316218063256559649),(303,102816619585650),(304,102816350888050),(305,986406529451376754),(306,12550774955),(308,1013429227600093299),(309,136905037152370),(310,995413729243398294),(311,124259244089458),(312,986406526230118514),(313,869296444452053127),(314,981902930294153331),(315,123709823328401),(316,227),(317,972895729294139506),(318,123705595469969),(319,8633918487047965851782),(320,990912325082046578),(321,98967590625448),(324,1013428127551553696),(325,6863013045421294633075),(326,1121520564580032626),(327,6899902034917157068915),(328,123709890822301),(331,136904365719666),(332,4462672394016559073049172209033230),(333,69521536658088626178605256),(334,986406529921523826),(335,1013428127618662560),(336,116562259992721),(337,1013430323420307610),(338,788217356300263559),(339,136903694680178),(342,8080642265625910141042),(343,123157785501792),(344,1017933924591100018),(345,1008911880251703329),(346,639043),(347,124255217016946),(348,1974339),(349,8486466157489234174016),(350,990912328974811250),(351,837769598330101906),(352,9187559539073642471538),(353,579422134970316159343226077299),(354,136904365981810),(355,1892419),(358,15705358563),(359,102816619053134),(360,1785971),(361,12483231811),(362,1523827),(363,986407080079573106),(366,950359589014364275),(367,1925187),(368,1433715),(369,70730241089747271422132338),(372,869295894897623185),(373,119859653853248),(456,131953879015536),(488,824246703410585742),(489,116009685147786),(501,8043645209531005018145),(508,4178636939804741314811721683304474),(519,128657491427352),(522,4169319980765129392145),(525,8302007728900404797600),(536,66499000698567076326113426),(557,1292580927314640918),(574,12618036865563303231567),(586,995394484165582994),(597,7969961829224621981831),(643,1116998272919207993),(672,12618009843415447429145),(685,102266796662930),(690,136355885244595),(692,129205167079578),(698,542278793642921171429886263318),(701,8265069192108837552161),(723,8080642278820653785222),(728,87421443293329),(758,14362787926),(759,34156139369260888915304480),(760,12282306727),(767,120410617389210),(798,986404327542382734),(810,1783488131715776570),(814,13577312602188029632529),(817,8265127720761850642528),(819,14647012050793696149510),(822,14942159955973048975366),(826,3023169),(834,3383583),(849,36574286156395326617550880),(853,80273610948675),(859,3547457),(861,13208413754460270772294),(867,123615100291544634567647238),(868,29319845722928921377816598),(871,3514703),(887,207),(889,702641815480746012),(894,3481959),(898,102816485294234),(902,1116972981198831736),(907,981904030141407378),(914,15772115115),(916,8486367051903113371681),(973,8486340030308973068315),(980,34155733468823776722681870),(995,1013430876330262673),(1002,864771402066083904),(1003,869291496448450713),(1009,1008886590141939808),(1020,106114214731921),(1028,1008893188419747873),(1106,119859250921496),(1136,12322934001327489499206),(1137,58035339139943329654644769),(1139,98416425255046),(1141,986406526632845459),(1142,3383655),(1144,9150512907648506642489),(1145,9150621011627119288416),(1147,58035339135439730027274273),(1149,3449209),(1161,13872496542763753201752),(1163,1441187618107924497),(1164,968361341193633816),(1165,986376289995858059),(1168,12550758539),(1171,34156139369251542462447686),(1172,1008911879848984609),(1173,14631256171),(1175,1008911880251637793),(1176,871575682010008341325995057232),(1178,1013406134097330321),(1179,968374535870169230),(1182,87421443252359),(1190,16644522104),(1191,963870386017198219),(1192,968361891486441614),(1193,968361891486449817),(1195,932341340871843994),(1196,12987016787981637378080),(1198,3514721),(1200,6789226074074862731402),(1201,3481935),(1205,6862904954082770862138),(1216,2629943),(1217,8302021240798932779168),(1218,3449175),(1219,102815814008966),(1220,26599578080260235488083990),(1221,3383639),(1223,26296202859679909463449626),(1224,26599578134329822517215302),(1229,9150593984536427307062),(1232,9150593972441799458873),(1235,720663362091032723),(1236,455612715245090992391564951686),(1240,986391133402873998),(1242,842260551895662682),(1243,842269348257251467),(1247,3383631),(1253,15705260218),(1255,235),(1264,3481969),(1266,8634062630277010899082),(1269,65289669010057027776749704),(1270,7600896314770914394139),(1282,128657894359136),(1290,8634062628074900676755),(1291,2398328961401299927062),(1292,10551929459065653248025),(1302,986391134678106271),(1303,788217906391621767),(1305,8486470663288824971398),(1308,3449191),(1312,986376289995923603),(1316,120410617782426),(1323,106115020226720),(1325,810742502202261534),(1330,123709555318944),(1334,123709823721632),(1338,1013430875927601309),(1340,118211594494102),(1341,4361178634399294756335854894129287),(1347,806231205188165770),(1351,815247750492995727),(1352,864778549428609088),(1353,1099010266179010764),(1356,29319698144468883111936022),(1360,120406858768467),(1362,995415378779332754),(1363,711654513233231905),(1368,29319698112943136233275424),(1369,1544765462205054998),(1370,26599578134303431016497166),(1373,65289410570967669760229511),(1385,4464580488581832179744),(1388,8264857502583775559738),(1392,8634085138375918829601),(1401,990912328303599755),(1405,10551929453568162258970),(1409,15772074038),(1410,11437373169657520209951),(1411,534855084408654759800486330503),(1414,74961702814824861019668632),(1415,806232304901111955),(1417,100949475365906288218857546),(1418,87971601760395),(1423,55617118610871343442477204),(1429,6494042137350181625991),(1431,788223404620783751),(1433,12987016787981905813536),(1437,111229477430235300407083097),(1443,968361891486376071),(1449,1117015867252736089),(1453,120960976576587),(1457,1080981022584717456),(1458,869287097663725598),(1459,255044967790932805512935505942),(1461,8855364996965891448886),(1465,869290946692645017),(1482,9150639029324163661929),(1493,13872496542763753201720),(1504,1053941280395296874),(1508,241),(1511,15704998003),(1513,1008905284121591904),(1514,47153494062834282639663137),(1515,702645114417979425),(1517,554655474912249347052474212383),(1524,34155991687204313848086545),(1525,12987485162342346924063),(1527,788217906391629969),(1534,792729753094307879),(1537,14362820694),(1542,950361788171845811),(1543,1085491220019675281),(1554,9150404801458388541468),(1555,188030850195478),(1558,3210026233041166532633),(1561,123157853044832),(1566,128657491869774),(1573,15705260099),(1575,62870046285209169762017416),(1577,702645114417717281),(1578,562165413741641321675455296180960576946210),(1579,113643491624268673533354039),(1580,131957100593264),(1585,810742502202245148),(1592,128656686399566),(1595,136355146842232),(1596,128655343992862),(1597,824246703410520199),(1598,136355147104376),(1600,128658297274470),(1601,128655344189494),(1605,864778000343957537),(1609,711654513232846881),(1617,131957100331120),(1619,128658297012326),(1624,986388934446801043),(1627,824252750724522122),(1628,8043483056850581823504),(1629,123709756735696),(1631,128655343943704),(1632,119859250855952),(1636,8634040080387332194393),(1637,123709756670112),(1639,842273747645841542),(1640,231),(1652,1013430876934234265),(1654,981886983147176070),(1660,118761685377159),(1661,128657491476510),(1662,8265123235304366096417),(1663,8634085111984552419361),(1664,8634085138376321482785),(1666,34155991682700714220716049),(1667,1013428127618302105),(1670,8855364983771751915550),(1673,1786042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1044434841f1975 0x3761b9837111c2 0x2f63fe85e70179 0x18ec09583070ed9) (w 0x104421484b30e92 0x1c8c2f4886301ba 0x164437f88ed0d9e 0xddc1b983710d76)) (q (w 0x177443880471096 0x90206ec0bd1032 0xb3405e881900c2 0x21b406e8875058e) (w 0x1863fe85e3058e 0x1db443a80db0471 0x261425e84bb184e 0x238421286cb1322))) (q (q (w 0x20641ba837306e2 0x97c1678865017a 0x18443480bd1032 0x264425d82d281bb) (w 0xdd41b98371084a 0x18443480dd056a 0x11206ec87110ca 0x11c425822d0406)) (q (w 0x21c406e80bd1032 0x1ec45f5827a82db 0x142c11b85a70d56 0x1094023884b0406) (w 0x21b412289bf0dce 0x28e40b688750d76 0x18443488e10d96 0xddc438837106e6)))) (q (q (q (w 0x37403e80bd1032 0x21d435d886d0bbe 0x23843658a3902da 0x21a41bb837306e2) (w 0xae415a887100c2 0x1ff2030c2df1896 0x2862030c06105c2 0xa54595404d809a)) (q (w 0x376128854e817b 0x1eba0b6c3dd04c5 0x4643b58747036a 0x82c02b824c8233) (w 0x29e425880c30742 0x7c000807d04e2 0x332c134855080af 0x15220dac1e50a42))) (q (q (w 0x97c65141e58976 0x9b2101c0150002 0x139c148422d81f2 0x75e0eb8bee8473) (w 0x7ac07d823903f9 0xa7c299855283fb 0x32611a80c88473 0x19b211ac0610ccd)) (q (w 0x184363423b80c2 0x2be03080ae8483 0x12a122c06118a9 0x2c08a404b80c2) (w 0x45647188f680c3 0x156a0eec1dd1549 0xa453d4269808e 0x86e023821a84db))))) (q (q (q (q (w 0x73e49781cf0285 0x9ee078845b15f5 0xa14fc07d0a15 0x4ac664408f811e) (w 0x185c04042a9820e 0x1df2040c91308fa 0x6fc0db88b104fa 0x21743e08183019e)) (q (w 0x127c5508544819f 0x1ab435a898b12ba 0xad60d58a568307 0x1eb20d7c1af0f81) (w 0x87215cc831037e 0xa4c497421d884a 0xc40ba4293852a 0xd6464942958206))) (q (q (w 0x194c1a2878a858f 0x23ac0d842c98f2a 0x6ac5eb82c9168e 0x6c61ac82c7038a) (w 0xa0e2c2e90005 0x1ec5eb41d783ae 0x1ee0d883590a7e 0xc0d8c5e30245)) (q (w 0x178c06342c780f6 0xb1c00180470052 0x8940fc8550858f 0x6ac11c84430892) (w 0x7e41ac8aa683f3 0xc03d81b1058e 0xa4413a810480f7 0x25c0e8841a820b)))) (q (q (q (w 0x25e26b85550aa2 0x7460d5807b0352 0x2f4a0fcccd10535 0xd5c6318a5b0366) (w 0xd640e8807b0642 0x6cc0d581c48367 0x42608488ae8367 0x5ce0b982b50365)) (q (w 0x22012c1d1004a 0xde0818273006e 0x3b60d580ed1351 0x1ec07c80610221) (w 0x1860e881731012 0xd541908bdb16c9 0x3b403d41b39012 0x6cc03081d102e6))) (q (q (w 0x940e8817300f6 0x1841aa803680c3 0x5cc404807b0356 0xde001802503a2) (w 0x18626d81031575 0x442076c2930005 0x941aa8009001a 0x1ec404803701a2)) (q (w 0x3ba012c1d102e6 0x96012807b0356 0x6c401bc3590249 0xd4c00181ab16e6) (w 0x1ec0d5809706ae 0x1f5c1908b1e812f 0x198a007c0b7001e 0xd640b78bd5036a)))))) (q (q (q (q (q (w 0xa41ab8a2f001e 0x13c07f80970006 0x941a9814b12a2 0x3fc2d881ab00f6) (w 0x27a007c07b004a 0x15a012c0a70806 0x28bc00140298bbe 0x23c0d581a6809f)) (q (w 0x23c0d34057821e 0x33040e682ea80f7 0x19c03f80a0812f 0x241cc89ea80ff) (w 0x196033806503d2 0x24ba033c1ab160d 0x3c0d580670aaa 0x3c0d581ad00ae))) (q (q (w 0x6ac0d6406780ae 0x182053c057001e 0x1862ab8291030a 0x4dc09880d500c9) (w 0x1844978031052a 0x6ac03380a70206 0x3a2030c057001e 0x3c0d580610aaa)) (q (w 0x1ca4456406180ae 0x19e15c883a80cb 0x3a4497803100fd 0x3c0d584d70412) (w 0x462030c06100ae 0xacc03fcc8b0292 0x15c0078061014f 0x135c148855080c3)))) (q (q (q (w 0x6ac08c892f0286 0x1841df8057001e 0xacc0a48c8a816f 0x15c00780b70062) (w 0x15c007807e8063 0xa440ee84aa816f 0x35411085510a46 0x40c0988061000e)) (q (w 0xc40d580b709ae 0x3bc24a855081df 0x40c26b81750262 0xc400381ab016e) (w 0x9540768008816f 0x7a40128295026e 0x4c406a8cf904ae 0x3a415980310206))) (q (q (w 0x2dc0d5800f125e 0x100432f400980ae 0x2410480610466 0x3c02b80b70566) (w 0xc61f581f2804b 0x9416c8189057a 0x13440f884dd0466 0x18405b82b30012)) (q (w 0x3a41a7800f00ae 0x260078057016e 0x59a012c05b0005 0x3c074846d02aa) (w 0x5c48c85b080af 0x1bcc0e381c30022 0x7ec0b1815100e6 0x6ac4758009001e))))) (q (q (q (q (w 0x24326817e8023 0x68a02dc01100fa 0x2437981c31232 0x314a030c1ab11d6) (w 0x6ac03089531236 0x70448d874680c3 0x1e343ea8953010a 0x23ac004800f00c2)) (q (w 0x35c0cd40618356 0x1844a9852314ea 0x6ac008846300b6 0x5440bc86628023) (w 0x186045800280b7 0x89407d81050aa1 0x22e49a800280e7 0x29a05bc1e110c1))) (q (q (w 0x6ac68340a7801e 0x3b607c80b881af 0x154c2a884430449 0x14cc144802e81df) (w 0x214168809701de 0x29c00781ab0022 0xb54296829e810b 0x214016809d02a2)) (q (w 0x16a016c00f014e 0x6ac4758271055a 0x34a02dc009001e 0x3b4676814d03ea) (w 0x7cc0e5808d0bc2 0xa402d801f05d6 0xb407f8009001e 0xbc674402985aa)))) (q (q (q (w 0x4426b82d103ee 0x4601681ab0052 0x3c0d582590189 0xa601684d70022) (w 0x15c68080a30259 0xa403380310ca2 0x3c00882d5018a 0x14c62740118012)) (q (w 0x254096803d053a 0xa7c1318a49045a 0x240d5815b00fa 0x3c49780e90566) (w 0x34406440298022 0x24096819702a6 0x3c07482b30022 0x240ab80248013))) (q (q (w 0x3c0748011125e 0x444908008804b 0xa8406a8138805b 0x28404f805f04aa) (w 0xd2c006402f8076 0xb40128053005e 0x55c03189cf068e 0x440d580290012)) (q (w 0x3c49780e90566 0x47403f40098352 0x5a006c00f0012 0x3c004800d01ae) (w 0x10fc22481f8804b 0x3400b84d7004a 0x5c13b800f0012 0x96004800f001a))))))) (q (q (q (q (q (q (w 0x1554532815900e5 0x5c012814309ae 0x6ac0088009001a 0xa3c0014009801e) (w 0x3e07a8002801b 0x26008818b0011 0x272c134815f161d 0x4600081ab068a)) (q (w 0xd541a887f91781 0x6f40dc87570ef6 0x14fc00887bf0212 0x29040ea81328023) (w 0x75402c40179396 0x1e7400b82610156 0x34045708cff0396 0x400a801110b6))) (q (q (w 0x272a008c1ab0a7e 0x12c54c4017868a 0xa62968796804b 0x82016c9610005) (w 0xbe386826702d2 0x221a01dc0f11605 0x73a019cb330066 0xf60d5818d181e)) (q (w 0x372029c2711805 0x1f1c08c40578966 0xa02cc1ab03fa 0x2cec31d405b97fa) (w 0x1acc47d89e11756 0x17e2c883650d62 0x7bc1288a6d1619 0x18e29b812b0292)))) (q (q (q (w 0x1ce0fd85ff0f2d 0x94a014c5210051 0x1e4036407f8226 0x195441a8845046a) (w 0xb342d7816d0bae 0x4fc09e807f017e 0x36c1e4883b0f16 0x9c413181fb0bfe)) (q (w 0x1f3c09d84f500fa 0x26c0c78a9880db 0x2a4a03cc4bb084a 0x93c32f808587f6) (w 0x148428689cf0002 0x211403c883b03f6 0x1bbc41a838f1792 0x1b460188410276))) (q (q (w 0x33440d48d131092 0x23603f827080db 0x27b43cf838f00f1 0x72203cc18d0f36) (w 0x2563d48425031e 0xd942bf8305045d 0x1b7410286b70dfa 0x11f437b86990dc2)) (q (w 0x232c07982410476 0x5140a380950fd6 0x8f4080876e812b 0x2b4c00182f5060e) (w 0x254441887f0b22 0x17fc28684530792 0x4c60180790a5a 0x4ec129808d01c6))))) (q (q (q (q (w 0x5ea009c2db0282 0x273c6534079939e 0x7ac1838cbe811b 0x178c502822700be) (w 0x1e404680030722 0xa4107850d0052 0x4ec4a6801300e6 0x2f2437781410ca2)) (q (w 0x1b468981a919a2 0x36c07880528027 0xa66128789142e 0x14b414085d703cd) (w 0x17e4b18b1280a7 0x128c09586dd116a 0x1e0420a838f0eba 0xf7461680f1110e))) (q (q (w 0x233c63b88d9105e 0x2dac0f240738792 0x262c35b86e7025e 0x1e625d80550dc2) (w 0x20a408d82fd15a5 0x1e625d807907ba 0xec08f806b1041 0x300c039807903ce)) (q (w 0x143414f828108a6 0xa429685ff00a6 0x19440a083350026 0x63409d8d1300da) (w 0x2fa2009c1a919a2 0x4ac3aa40298866 0x82a01dc8ad0ef2 0x20ea029c24b046e)))) (q (q (q (w 0x44c03f80530a42 0xa62029c2cd00fa 0x524218406b8716 0x87441d806d8a42) (w 0x1a244f0865d0e8a 0x20ea039c18d032a 0xe2c1e4806301ee 0x12c4259824d02d6)) (q (w 0x9c416b8a791466 0x178c166805304de 0x1cc03a80030e8a 0x88c5e488450b22) (w 0x2104424818d00fa 0x3da029c6ef106a 0x38c039c5ef0b66 0x13465f407984a6))) (q (q (w 0x210c03c883b0256 0x16441fc80030bc6 0x300c1c78bc9108a 0x2124420883500a6) (w 0x1aa026c6ef031a 0x151453c84b10a22 0x1f412980e300fe 0x244c290805680a7)) (q (w 0x9bc0298617140a 0x31c465382cd0196 0xaa404040538dde 0x19743ab80531806) (w 0x23ec4c289e10dce 0x65434386890d0a 0x1bbc6388ca7059a 0x38c21286a280a7)))))) (q (q (q (q (q (w 0x1b4502405780e2 0x1f4065861700ae 0x80c1148c77059a 0x12a02bc6ef18e2) (w 0x32fc0958a05084a 0xaa41c7898901c2 0x1d43ab80571806 0x31c408d87e700a6)) (q (w 0x273c63b8ca70406 0x334402686511792 0x344c0d486ef0026 0x2564465404b831a) (w 0x300a026c4bb0426 0x2fc15582fd131e 0xb3463b80011906 0x4c689804b139e))) (q (q (w 0x8f2009c1a919a2 0x273c073404b80fe 0xc2009c01300a7 0x2292018c013031a) (w 0x3140188cc104fa 0x4c0db81bb031a 0x6ac15180ea8063 0x197c30b825c80af)) (q (w 0x26fc2e288fb0e1e 0x1ae20889270d96 0x1b600981bf01c9 0x260c11881db0485) (w 0x9641ae8b6303d2 0x6746658a6d00ae 0xb5406285230356 0x14241e4806a80af)))) (q (q (q (w 0x61c1078591071e 0x18c067841f016e 0x96c0d58ccb0256 0x15c06285230012) (w 0xb540628523007a 0x634018806d0076 0x4c0dd81b7037e 0x1b4291805919a2)) (q (w 0xc4009818d018a 0x2d441a401380a6 0xee08580b88063 0x5a01ec01b0025) (w 0x444574057939e 0x87c061801c8023 0x41a982bf0016 0x11c2f18017002a))) (q (q (w 0x604115400b8006 0x11e4e780c6803b 0xb1202cc2110005 0x1dba031c297181a) (w 0xa035c541026a 0xa14001406d850e 0x1e6597800280eb 0xa03fc26d0005)) (q (w 0x26dc0014081951e 0x2565f78002811b 0xa04bc23f0005 0xfc001409b92ae) (w 0x27e1528002807f 0xa010c0210005 0x2f400140a182ee 0xbe01780028147))))) (q (q (q (q (w 0x96a001c04b0005 0x273c64140098012 0x240b880ae8097 0x262c4ae89590a86) (w 0x18ec391872b137e 0x2fa43a840a78b22 0x2d4c00e40ab83da 0x2a200ec88b0eea)) (q (w 0x13040c040a9934e 0x164468240af8456 0x210442288350e8a 0x2be1c780ae816b) (w 0x75a05bc1df009d 0x74c027874512d6 0x20ec418806901a6 0x2c12034c1ab0016))) (q (q (w 0x19a05cc3651302 0x24a2033c00b00d2 0x21c0d580610152 0xa5c165806280d3) (w 0x18e13c82d505b6 0x25740f286ef0061 0x2fc2f68c570e56 0xb5465382cd0b22)) (q (w 0x24ac63b88451062 0x6c16d89cf1086 0xc641d8cd10016 0x21e4e782db018d) (w 0x21c03340318062 0x41c56940318062 0xbf408d8011017e 0x39c63b86511396)))) (q (q (q (w 0xc44e782db059a 0x18c668800b05aa 0x14e00580528063 0xc65e480870061) (w 0x11638b8aa50089 0x273c63c800b0079 0x18e0188120807b 0x1c015810d0515)) (q (w 0xf40318cd100e2 0x3f42d8402b8036 0xae01582ae80c7 0xc17a807f0175) (w 0x2a4449b886100e2 0x1bbc124802b0076 0xf4018800b102e 0x6c43040038036))) (q (q (w 0x300c15d80250976 0x17412488590006 0x20c43e9884d102e 0xac37780310016) (w 0x96018804a8007 0x32fc01480630339 0x31dc21280b30b22 0x273c3778c71194e)) (q (w 0x14003802d05ea 0x94001803d00e2 0x328a001c01b19a2 0x3940018025939e) (w 0x4c4e78c788007 0xa602380028027 0x67c08681630435 0x854016402b8116)))))))) (q (q (q (q (q (q (w 0x2d417a80910326 0xac02986ef1092 0xa44e782cd0562 0xb6001803d0352) (w 0x68432e8675122d 0x674638817b172a 0xee377800b0ca2 0x76402c81d50435)) (q (w 0x14c01d802c808f 0xb3415880470056 0xf40d48029139e 0xe00d80250006) (w 0x86c012c10d00f5 0xa60ec820700a2 0x86a001c0031a25 0x78c658891b18f6))) (q (q (w 0xe66880028057 0x7ca009c00b0025 0x31ec03880950cc6 0x24a403483d0805b) (w 0xc02081ab0016 0x1040d5802d0062 0x2e00180130062 0x2c4e7802b1395)) (q (w 0xc400180410026 0x2c5415b821a8057 0x14c62980fd041a 0x273c1668bcf0052) (w 0xc402081ab004a 0xac00580030026 0xe5e4801b19a2 0xa005c0450589)))) (q (q (q (w 0xd3c00140138666 0x3416e89e48037 0x360018705067a 0xa012c7250005) (w 0x5a40014029832e 0xb60ad80028057 0xa018c1650005 0xce4001403b82c2)) (q (w 0x1160a78002807b 0xa023c15d0005 0x97c001404b867a 0x14e132800280a3) (w 0xa031c9210005 0xd340014067866e 0x1ee4da800280e3 0xa03fc0830005))) (q (q (w 0xd140014083851a 0x22e0098ad8810f 0xa048cc330005 0x23400140a995e6) (w 0x2ce2b48002811b 0xa04bc0970005 0x224001403f807e 0x10e02180028113)) (q (w 0xa009c013004d 0x3c001402784fe 0x2d60cc8002801f 0xa01ac0350005) (w 0x28b400140218042 0x2f608a80028177 0xa05fc9870005 0x28400140c38316))))) (q (q (q (q (w 0x31e66780028143 0xa064c9b10005 0x87c1254003805e 0x2017c0bf0052) (w 0xa5a05fc9cf00ce 0xf4171406780ce 0x33c32d8236819f 0x6a4166807d0196)) (q (w 0x1f64e780010dde 0xe3c5898b5b04f5 0xcc0268511119e 0x23c44c289630dce) (w 0x1a1c34486850162 0xce0788afb131e 0x266c2c8838f00e5 0x20bc413881b1052))) (q (q (w 0x29a026c5ed1056 0x1f1468680770976 0x1f043d287b30f7a 0x17415d8ab080e7) (w 0x15d408f83c9109a 0x3c409d80210976 0x13d402680730066 0xce2f680010556)) (q (w 0x22d442980f1023d 0xaac01988210f72 0x1432019c5ed0002 0x1444135805d810a) (w 0x1544c586e70a8a 0x804038817d0966 0x15616682c508a6 0x2ad406c806f00b5)))) (q (q (q (w 0xb04078838f0966 0x1ee4456887b02fa 0x15403880911042 0xcc1628453007a) (w 0xaac03e85ed010e 0x273c16680b50002 0xce37780bf0352 0x156043801b0189)) (q (w 0x14400040338066 0x273c0198051802a 0xc5c2f880888067 0x1be4e7805080b7) (w 0xb44019cbc90065 0x5e012801680e3 0x30425d80f116cd 0x30f400f8c81084a))) (q (q (w 0x31640668cfb18fa 0xb3437780710066 0x193c67e4073804a 0xcc00b80730022) (w 0xcc0128191004a 0xbf405c80c08023 0x33401c8cfb003e 0x8400bc9cf059a)) (q (w 0x21c074804b0556 0x1c400880330036 0x1c64e781908023 0xaac17e898f0bd9) (w 0xe40668cfb003e 0x273c039cc7d0002 0x46008813b0066 0x1b2436e84f900bd)))))) (q (q (q (q (q (w 0xe3c00780f10426 0x15ec49784bb084a 0x2b40328cfd035e 0x4402080570012) (w 0xcc03880330dde 0x7c01a800a8013 0x273c166800b85a2 0x2f240048033001f)) (q (w 0x464e780228013 0x222004c0090066 0x14c03a8283061a 0x1b431e401f80b6) (w 0x1bbc4f2800d0586 0x30c4e780a10062 0xce16880090047 0x12ec5a9809f0005))) (q (q (w 0x2aca020c0310186 0x324283806b01b6 0xa4229808f013e 0x273c06185ed13ca) (w 0x2a62029c2ab0062 0x60c0f6812f0576 0x253c00180db012e 0x1340298005011a)) (q (w 0x1bbc27a80871792 0x273c01a80410002 0x30c2f680330062 0x25c00e40038012) (w 0x2f2445888f30156 0x214c4d0887b071e 0x20844568123116a 0x30c2f686ef0006)))) (q (q (q (w 0xe00489cf09ea 0x1f8c10b8219006d 0x285404780610102 0x16404d8095034a) (w 0xc44e780030356 0x4c11540038012 0xa408b808c8027 0xe200ec2ab013e)) (q (w 0x1b9c4984035814a 0x146421387dd048a 0x13c01a8cb90a2e 0xec0138019127a) (w 0x4c207801d008a 0x31f417e838f0976 0xe40668c3d1902 0xcc06185ed0002))) (q (q (w 0x244e786ef0006 0xe4e780030322 0x69402780bd0115 0x21c00d8069013a) (w 0x1bc00480030356 0x4a409382a68007 0xa40468059129e 0xc0618001002a)) (q (w 0x91a009c9cf0012 0x7fc03380a300f2 0x69404f80870036 0x23c06489e507a6) (w 0x30c00382c30106 0x4c0008031000a 0xc37789cf059a 0x3c00140078012))))) (q (q (q (q (w 0x32dc0644007800e 0x31a007c063003e 0x3c05d8043011a 0x240018011007e) (w 0x273c0064003800e 0x1c0128014800f 0x18c01740078dde 0x2a42b280de8013)) (q (w 0x12c105852103f6 0xb34001800900fe 0x197a003c007139e 0x262908bc900ba) (w 0x279405f804b0aca 0x1bbc4e78007000a 0x1e16880058006 0xaac0108005002d))) (q (q (w 0x1600380bf0096 0x4015802d150d 0x273c0398005139e 0x1602a80050276) (w 0x804004803d052d 0xc0d48279139e 0x273c13c800b000a 0xb440118005800a)) (q (w 0x7ec1278008800f 0x1c4e780030002 0x103a004c0050062 0xbf42c8801d015e) (w 0x320461e8c59019a 0x17b463e80010072 0x2400380050186 0x1e5e486ef139e)))) (q (q (q (w 0x77c027809300f5 0x14023803b0006 0x2bc05b840e801b 0x316406682fd0b22) (w 0xe46408c3d004e 0x30c2f6800318fa 0xec4e786ef0012 0xe5e48005000e)) (q (w 0x23c47380b30001 0x1402481a3034a 0x32000c0030356 0x62003c001139e) (w 0x273c00380390132 0xc0008031008a 0x240054001800a 0x14400089cf059a))) (w 0xcd1139e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h59 h61 h94 h95 h97 h119 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4023 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R u61 Z2918 61)⟩,⟨⟨Z331,Z4109,Z331,Z331⟩,(R u119 Z1162 119),(R u34 Z2131 34),Z3439⟩,⟨Z546,Z1404,(R Z2298 u47 47),Z3792⟩,⟨Z706,(R u98 Z1737 98),(R u119 Z2621 119),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z909 82),Z2013,(R u126 Z2992 126)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,Z1222,(R (R Z2195 u47 47) u59 59),Z3561⟩,⟨Z588,Z1437,(R u126 Z2358 126),Z3854⟩,⟨(R Z772 u111 111),Z1792,Z2683,Z3958⟩⟩,⟨⟨⟨Z187,Z4059,Z187,Z187⟩,Z962,Z2051,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,Z2233,Z3639⟩,⟨Z621,(R u94 Z1528 94),Z2448,(R Z3900 u23 23)⟩,⟨Z788,(R u98 Z1839 98),(R u119 Z2742 119),Z3977⟩⟩,⟨⟨⟨Z261,Z4077,Z261,Z261⟩,Z1021,Z2089,Z3317⟩,⟨Z519,(R (R Z1366 u31 31) u59 59),Z2262,Z3724⟩,⟨Z658,Z1606,(R Z2538 u97 97),Z3919⟩,⟨Z811,Z1898,(R u127 (R u119 Z2846 119) 127),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4027 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),Z1955,Z2948⟩,⟨⟨Z335,Z4114,Z335,Z335⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3464⟩,⟨Z551,Z1421,(R (R Z2323 u111 111) u125 125),Z3816⟩,⟨(R u94 Z717 94),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2633 119),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R Z916 u66 66) 82),Z2021,(R u126 Z2998 126)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,Z1230,(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z598,Z1441,(R u126 Z2363 126),Z3862⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),Z2693,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,Z2055,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u82 Z1316 82),Z2241,Z3680⟩,⟨Z634,(R u126 (R u94 Z1533 94) 126),(R (R Z2460 u47 47) u64 64),Z3904⟩,⟨Z792,Z1852,(R u126 Z2781 126),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4085,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1064,Z2097,Z3323⟩,⟨Z525,Z1381,Z2268,Z3760⟩,⟨Z664,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨Z815,(R Z1903 u97 97),(R u127 (R u119 Z2852 119) 127),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4031 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z891 18),(R (R Z1979 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z344,Z4119,Z344,Z344⟩,Z1202,(R u98 Z2158 98),Z3493⟩,⟨Z557,Z1426,Z2329,Z3828⟩,⟨(R Z746 u47 47),Z1764,Z2652,Z3949⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R Z940 u23 23),Z2029,Z3071⟩,⟨⟨(R u1 Z423 1),Z4137,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨Z613,Z1446,Z2368,Z3868⟩,⟨Z780,(R u34 Z1813 34),(R u61 Z2705 61),Z3967⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4069,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z998 82),Z2060,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u94 (R u82 Z1325 82) 94),Z2253,Z3688⟩,⟨Z648,(R u94 Z1538 94),(R (R Z2484 u111 111) u128 128),Z3909⟩,⟨Z796,Z1867,(R u126 Z2793 126),Z3986⟩⟩,⟨⟨⟨Z304,Z4095,Z304,Z304⟩,Z1074,Z2109,Z3328⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),Z2273,Z3764⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨Z819,(R u34 Z1911 34),(R (R Z2881 u55 55) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4036,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z902 82),(R u119 Z1987 119),Z2968⟩,⟨⟨Z383,Z4124,Z383,Z383⟩,Z1213,Z2172,Z3505⟩,⟨Z562,Z1430,Z2342,Z3832⟩,⟨(R (R Z750 u31 31) u47 47),Z1781,Z2670,Z3954⟩⟩,⟨⟨⟨Z176,Z4055,Z176,Z176⟩,Z952,Z2042,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2228,Z3620⟩,⟨Z617,(R u94 Z1479 94),(R u126 Z2374 126),Z3895⟩,⟨Z784,(R u98 Z1829 98),(R u119 Z2729 119),Z3972⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4073,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),Z2068,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u94 (R u82 Z1332 82) 94),Z2257,Z3716⟩,⟨Z653,(R u126 (R u94 Z1542 94) 126),Z2488,Z3914⟩,⟨Z807,Z1886,(R u127 (R u119 Z2837 119) 127),Z3994⟩⟩,⟨⟨⟨Z318,Z4104,Z318,Z318⟩,(R u82 Z1115 82),(R u34 Z2119 34),Z3339⟩,⟨Z542,Z1398,(R u61 Z2284 61),Z3784⟩,⟨(R u94 Z700 94),(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3934⟩,⟨Z823,(R u98 Z1936 98),Z2897,(R Z4018 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4024 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R u61 Z2919 61)⟩,⟨⟨Z332,Z4110,Z332,Z332⟩,(R u119 Z1165 119),(R u34 Z2134 34),Z3452⟩,⟨Z547,Z1407,Z2307,Z3800⟩,⟨(R u94 Z713 94),(R u98 Z1739 98),Z2624,Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),Z2016,Z2994⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,Z1225,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨Z590,Z1438,Z2359,Z3858⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1794 u97 97),Z2690,Z3959⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4060,(R Z190 u66 66),(R Z190 u66 66)⟩,Z963,Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,Z2235,Z3641⟩,⟨Z622,(R u94 Z1529 94),(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨Z789,(R u98 Z1840 98),(R Z2751 u125 125),Z3978⟩⟩,⟨⟨⟨Z275,Z4079,Z275,Z275⟩,Z1051,Z2091,Z3318⟩,⟨Z521,(R (R Z1367 u31 31) u59 59),Z2265,Z3741⟩,⟨Z659,Z1623,(R Z2539 u97 97),Z3921⟩,⟨Z812,(R Z1899 u97 97),(R u127 (R u119 Z2847 119) 127),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4028 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),Z1958,Z2958⟩,⟨⟨Z340,Z4115,Z340,Z340⟩,Z1182,(R u98 Z2151 98),Z3465⟩,⟨Z554,Z1423,(R (R Z2325 u111 111) u125 125),Z3817⟩,⟨Z719,Z1746,Z2636,Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,Z2025,(R u126 Z3003 126)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,Z1235,(R Z2218 u111 111),Z3613⟩,⟨Z601,Z1442,Z2364,Z3863⟩,⟨Z777,(R u34 Z1802 34),Z2694,Z3964⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4065,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z981 18),Z2056,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,(R u94 (R u82 Z1319 82) 94),Z2242,Z3683⟩,⟨Z645,(R u94 Z1534 94),(R Z2461 u64 64),Z3906⟩,⟨Z793,Z1854,Z2782,Z3983⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4088,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1069,Z2102,Z3324⟩,⟨Z528,(R Z1388 u95 95),Z2269,Z3761⟩,⟨Z665,(R u94 Z1643 94),(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z816,(R Z1904 u97 97),(R u119 Z2855 119),Z4009⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4032 u23 23),Z88,Z88⟩,(R u18 Z894 18),(R (R Z1982 u47 47) u55 55),(R Z2963 u125 125)⟩,⟨⟨Z346,Z4120,Z346,Z346⟩,Z1210,(R u98 Z2160 98),Z3496⟩,⟨Z558,Z1427,Z2330,Z3829⟩,⟨(R (R Z747 u31 31) u47 47),Z1765,Z2653,Z3950⟩⟩,⟨⟨⟨Z173,Z4051,Z173,Z173⟩,Z948,Z2031,Z3091⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1265,Z2223,Z3617⟩,⟨Z614,Z1447,(R u126 Z2369 126),Z3869⟩,⟨Z781,(R u98 Z1826 98),(R u61 Z2708 61),Z3969⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),Z2064,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R u82 Z1328 82),Z2254,Z3697⟩,⟨Z650,(R u126 (R u94 Z1539 94) 126),(R (R Z2485 u111 111) u128 128),Z3911⟩,⟨Z797,Z1877,(R u126 Z2799 126),Z3987⟩⟩,⟨⟨⟨Z305,Z4097,Z305,Z305⟩,(R u18 Z1089 18),(R Z2112 u97 97),Z3333⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),Z2275,Z3765⟩,⟨(R Z692 u30 30),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨Z820,(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),(R u119 Z1990 119),Z2969⟩,⟨⟨Z385,Z4125,Z385,Z385⟩,Z1214,Z2179,Z3506⟩,⟨Z564,Z1432,Z2344,Z3842⟩,⟨Z751,Z1782,Z2678,Z3955⟩⟩,⟨⟨⟨Z184,Z4056,Z184,Z184⟩,Z953,Z2044,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,Z2229,Z3632⟩,⟨Z618,(R u94 Z1481 94),(R u126 Z2375 126),Z3896⟩,⟨Z785,(R u98 Z1836 98),Z2732,Z3974⟩⟩,⟨⟨⟨Z244,Z4074,Z244,Z244⟩,(R u82 Z1010 82),Z2076,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,Z1341,Z2258,Z3719⟩,⟨Z654,(R u126 (R u94 Z1545 94) 126),Z2513,Z3915⟩,⟨Z808,Z1887,(R u127 (R u119 Z2840 119) 127),Z3996⟩⟩,⟨⟨⟨Z328,Z4105,Z328,Z328⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2122 34),Z3351⟩,⟨Z543,Z1400,(R u61 Z2286 61),Z3787⟩,⟨Z701,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3935⟩,⟨Z824,(R u98 Z1937 98),Z2901,(R Z4019 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4025 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R u61 Z2931 61)⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,Z1167,(R u34 Z2137 34),Z3460⟩,⟨Z548,Z1412,Z2309,Z3810⟩,⟨Z715,(R u98 Z1740 98),(R u119 Z2627 119),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z912 82),Z2019,Z2995⟩,⟨⟨Z403,Z4130,Z403,Z403⟩,Z1227,Z2198,Z3575⟩,⟨Z595,Z1439,(R u126 Z2361 126),Z3860⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1795 u97 97),Z2691,Z3961⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4061,(R Z191 u66 66),(R Z191 u66 66)⟩,Z966,Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2236,Z3668⟩,⟨Z630,(R u126 (R u94 Z1530 94) 126),(R (R Z2458 u47 47) u64 64),Z3902⟩,⟨Z790,(R u98 Z1841 98),Z2753,Z3979⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,Z1058,Z2093,Z3319⟩,⟨Z522,Z1369,Z2266,Z3756⟩,⟨Z660,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),(R Z3922 u23 23)⟩,⟨Z813,(R Z1900 u97 97),(R u127 (R u119 Z2849 119) 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4029 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),Z1959,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z341,Z4117,Z341,Z341⟩,Z1197,(R u98 Z2154 98),Z3467⟩,⟨Z555,Z1424,(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z724,Z1751,(R Z2644 u123 123),Z3946⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,Z937,Z2026,(R u126 Z3004 126)⟩,⟨⟨(R u1 Z414 1),Z4135,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z610,Z1443,(R u126 Z2365 126),Z3864⟩,⟨Z778,(R u34 Z1803 34),Z2696,Z3965⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4067,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),Z2057,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,(R u82 Z1322 82),Z2250,Z3684⟩,⟨Z646,(R u126 (R u94 Z1535 94) 126),Z2472,Z3907⟩,⟨Z794,Z1855,(R u126 Z2787 126),Z3984⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1070,Z2103,Z3325⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),Z2270,Z3762⟩,⟨Z666,(R u94 Z1644 94),(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z817,Z1905,Z2859,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z349,Z4121,Z349,Z349⟩,Z1211,(R u98 Z2161 98),Z3498⟩,⟨Z559,Z1428,Z2331,Z3830⟩,⟨(R (R Z748 u31 31) u47 47),Z1777,Z2654,Z3951⟩⟩,⟨⟨⟨Z174,Z4053,Z174,Z174⟩,Z949,Z2039,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,Z2224,Z3618⟩,⟨Z615,(R u61 Z1466 61),Z2370,Z3875⟩,⟨Z782,(R u98 Z1827 98),(R u61 Z2717 61),Z3970⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4071,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),Z2065,(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,(R u82 Z1329 82),Z2255,Z3703⟩,⟨Z651,(R u94 Z1540 94),(R (R Z2486 u111 111) u128 128),Z3912⟩,⟨Z804,Z1880,Z2802,Z3988⟩⟩,⟨⟨⟨Z309,Z4099,Z309,Z309⟩,(R u94 (R u82 Z1107 82) 94),(R Z2114 u97 97),Z3335⟩,⟨Z539,Z1394,Z2276,Z3773⟩,⟨(R Z694 u30 30),(R u34 (R u1 Z1668 1) 34),Z2594,Z3931⟩,⟨Z821,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),(R Z2006 u111 111),Z2981⟩,⟨⟨Z386,Z4126,Z386,Z386⟩,Z1215,(R (R Z2191 u47 47) u59 59),Z3559⟩,⟨Z565,Z1433,Z2356,Z3848⟩,⟨Z755,Z1789,Z2681,Z3956⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,Z960,Z2045,Z3111⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2230,Z3635⟩,⟨Z619,(R (R Z1499 u95 95) u125 125),Z2377,Z3897⟩,⟨Z786,(R u98 Z1837 98),(R u119 Z2738 119),Z3975⟩⟩,⟨⟨⟨Z249,Z4075,Z249,Z249⟩,(R u82 Z1011 82),Z2077,(R u126 (R u94 Z3223 94) 126)⟩,⟨Z516,(R (R Z1363 u31 31) u59 59),Z2259,Z3721⟩,⟨Z656,(R u126 (R u94 Z1546 94) 126),Z2525,Z3916⟩,⟨Z809,Z1892,(R u127 (R u119 Z2841 119) 127),Z3997⟩⟩,⟨⟨⟨Z329,Z4107,Z329,Z329⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2125 34),Z3420⟩,⟨Z544,Z1401,(R u61 Z2295 61),Z3789⟩,⟨(R u94 Z703 94),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3936⟩,⟨Z826,(R u98 Z1938 98),Z2912,(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4026 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),Z2946⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,(R u119 Z1171 119),(R u98 Z2145 98),Z3463⟩,⟨Z550,Z1413,Z2320,Z3813⟩,⟨(R u94 Z716 94),(R u98 Z1742 98),(R u119 Z2632 119),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z914 82),Z2020,(R u126 Z2997 126)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,Z1228,Z2200,Z3578⟩,⟨Z597,Z1440,Z2362,Z3861⟩,⟨(R (R Z775 u95 95) u111 111),Z1799,Z2692,Z3962⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,Z967,Z2054,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2240,Z3670⟩,⟨Z632,(R u94 Z1532 94),(R (R Z2459 u47 47) u64 64),Z3903⟩,⟨Z791,Z1850,(R Z2778 u62 62),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1063,Z2096,Z3321⟩,⟨Z524,Z1370,Z2267,Z3758⟩,⟨Z663,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨Z814,(R Z1901 u97 97),(R u127 (R u119 Z2850 119) 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4030 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z887 18),Z1965,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z343,Z4118,Z343,Z343⟩,Z1200,(R u98 Z2157 98),Z3488⟩,⟨Z556,Z1425,(R (R Z2328 u111 111) u125 125),Z3826⟩,⟨Z735,Z1763,Z2647,Z3947⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4048,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z938 u23 23),Z2028,Z3015⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1260,(R (R Z2221 u111 111) u123 123),Z3615⟩,⟨Z612,Z1445,(R u126 Z2367 126),Z3866⟩,⟨Z779,(R u34 Z1811 34),Z2700,Z3966⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4068,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z997 82),Z2058,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R Z483 u2 2),Z4156,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1323 82),Z2252,Z3686⟩,⟨Z647,(R u126 (R u94 Z1536 94) 126),(R (R Z2482 u111 111) u128 128),Z3908⟩,⟨Z795,Z1866,(R u126 Z2788 126),Z3985⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,Z1072,Z2106,Z3327⟩,⟨Z530,(R (R Z1390 u95 95) u123 123),Z2271,Z3763⟩,⟨Z669,(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨Z818,(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z901 82),(R (R Z1984 u47 47) u55 55),Z2965⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1212,Z2170,Z3500⟩,⟨Z560,Z1429,Z2333,Z3831⟩,⟨(R (R Z749 u31 31) u47 47),Z1780,Z2665,Z3952⟩⟩,⟨⟨⟨Z175,Z4054,Z175,Z175⟩,Z951,Z2041,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,Z2226,Z3619⟩,⟨Z616,(R u94 Z1478 94),(R u126 Z2371 126),Z3881⟩,⟨Z783,(R u98 Z1828 98),(R u119 Z2727 119),Z3971⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4072,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),Z2067,(R u126 Z3220 126)⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u94 (R u82 Z1331 82) 94),Z2256,Z3706⟩,⟨Z652,(R u126 (R u94 Z1541 94) 126),(R Z2487 u128 128),Z3913⟩,⟨Z805,Z1881,(R u127 (R u119 Z2834 119) 127),Z3991⟩⟩,⟨⟨⟨Z315,Z4103,Z315,Z315⟩,(R u94 (R u82 Z1113 82) 94),(R Z2115 u97 97),Z3337⟩,⟨Z541,Z1395,(R u61 Z2282 61),Z3774⟩,⟨(R Z695 u30 30),(R u34 (R u1 Z1669 1) 34),Z2604,Z3933⟩,⟨Z822,(R u98 Z1932 98),(R u119 Z2888 119),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),Z2011,(R Z2990 u62 62)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,Z1216,(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨Z586,Z1436,Z2357,Z3849⟩,⟨(R Z771 u95 95),Z1790,Z2682,Z3957⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,Z961,Z2046,Z3117⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2231,Z3637⟩,⟨Z620,(R u94 Z1527 94),Z2435,Z3899⟩,⟨Z787,(R u98 Z1838 98),(R u119 Z2739 119),Z3976⟩⟩,⟨⟨⟨Z255,Z4076,Z255,Z255⟩,(R u82 Z1012 82),Z2080,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z518,(R (R Z1364 u31 31) u59 59),Z2261,Z3722⟩,⟨Z657,(R u94 Z1547 94),(R Z2537 u97 97),Z3918⟩,⟨Z810,Z1893,(R u127 (R u119 Z2843 119) 127),Z3998⟩⟩,⟨⟨⟨Z330,Z4108,Z330,Z330⟩,(R u119 Z1159 119),(R u34 Z2128 34),Z3434⟩,⟨Z545,Z1403,(R u61 Z2296 61),Z3791⟩,⟨Z704,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3937⟩,⟨Z829,(R u98 Z1942 98),(R u61 Z2917 61),(R Z4022 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
