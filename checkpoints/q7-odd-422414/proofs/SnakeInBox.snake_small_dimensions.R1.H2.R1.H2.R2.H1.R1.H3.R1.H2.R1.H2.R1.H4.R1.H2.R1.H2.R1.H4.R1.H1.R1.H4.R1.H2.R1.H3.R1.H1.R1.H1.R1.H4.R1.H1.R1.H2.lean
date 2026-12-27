import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15369715802) (lf 155659) (lf 155659)) (lf 792729753094504590) (lf 5973385299) (lf 3440927)) (node (lf 99516339658901) (lf 100617327796375) (lf 68725718605853) (lf 3457387)) (node (lf 51131384569877) (lf 139100905906333) (lf 132506789404873) (lf 100066027552796)) (node (lf 123705863938193) (lf 129207314784459) (lf 1135041811574325428) (lf 12214640694))) (node (node (node (lf 13490069641) (lf 15705350250) (lf 13490069641) (lf 13490069641)) (lf 132503030849709) (lf 5973401623) (lf 3211577)) (node (lf 12282175639) (lf 66524816023577) (lf 139103053652125) (lf 3449251)) (node (lf 8117414157133615939724) (lf 581699) (lf 1941613) (lf 11678236702)) (node (lf 127005338443943) (lf 14027432077) (lf 8121032761) (lf 128655343566906))) (node (node (node (lf 43432789794827) (lf 138554572243056) (lf 43432789794827) (lf 43432789794827)) (lf 102816619602099) (lf 66526426882073) (lf 3293509)) (node (lf 101715094446217) (lf 11584825526706189451290) (lf 15101272273) (lf 105562780467216)) (node (lf 35736342749213) (lf 127007486189767) (lf 1974385) (lf 1425443)) (node (lf 15637815465) (lf 53331750412365) (lf 2072801) (lf 13825065027))) (node (node (lf 114910844690577) (lf 12416622771) (lf 1558296054712582170) (lf 3539291)) (node (lf 32437673615379) (lf 68723570860061) (lf 1908965) (lf 102264782405656)) (node (lf 53330676293657) (lf 14564270279) (lf 134706483716275) (lf 15033811040)) (node (lf 4094042157) (lf 123709085524113) (lf 3514795) (lf 131955220676686)))) (node (node (node (node (lf 1368201) (lf 133055537627226) (lf 1368201) (lf 1368201)) (lf 96768768655502) (lf 14564368595) (lf 3178789)) (node (lf 1237015) (lf 828762948696850582) (lf 123709890978005) (lf 3285391)) (node (lf 86322065875085) (lf 35738222010417) (lf 1925227) (lf 113260167282716)) (node (lf 8265006124671490523280) (lf 128657491853515) (lf 991287) (lf 131953610063926))) (node (node (node (lf 110511187435657) (lf 983141) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 119311441748119) (lf 3522875)) (node (lf 14429708439) (lf 106115288719529) (lf 9298167940976811278492) (lf 3391869)) (node (lf 1288047087694594062) (lf 696393) (lf 110016824868412175078228012) (lf 10603749406)) (node (lf 12282355879) (lf 1695823) (lf 13872496542763149099064) (lf 12885450816))) (node (node (lf 96217938927759) (lf 102266796671155) (lf 123709622509781) (lf 3359055)) (node (lf 119309428072601) (lf 102816351084699) (lf 1859683) (lf 119856431841296)) (node (lf 53328528793625) (lf 15503794375) (lf 1657386792259289136) (lf 14630469667)) (node (lf 58827831861259) (lf 62127843434513) (lf 1843393) (lf 15435874371))) (node (node (lf 7674638256168252850316) (lf 12685090997) (lf 120410684874907) (lf 3440993)) (node (lf 50031738707987) (lf 68723570810909) (lf 128108608643271) (lf 117657945423896)) (node (lf 106113677910173) (lf 15638077641) (lf 134156727894194) (lf 15704899690)) (node (lf 11879686315) (lf 50033618231379) (lf 3178773) (lf 119861129461846)))) (node (node (node (node (lf 1630351) (lf 126458870415456) (lf 1630351) (lf 1630351)) (lf 62126769446957) (lf 14832836821) (lf 3326245)) (node (lf 47832447000599) (lf 35737953558581) (lf 121510733455517) (lf 3457393)) (node (lf 121508719730843) (lf 1441187618913386528) (lf 1630362445917274154) (lf 15369207836)) (node (lf 434221) (lf 5436448781) (lf 843863) (lf 105565599039546))) (node (node (node (lf 15944059559947) (lf 131956831289446) (lf 15944059559947) (lf 15944059559947)) (lf 132503030833297) (lf 972895731106496662) (lf 3440961)) (node (lf 31337759301653) (lf 106115288604825) (lf 53332555800657) (lf 3539325)) (node (lf 720663361889681550) (lf 1876169) (lf 132507057873069) (lf 123155906297886)) (node (lf 3825606697) (lf 1504245711217672206) (lf 1711436585662906428) (lf 123158187999296))) (node (node (lf 13892837519) (lf 3557187605) (lf 119311441666201) (lf 3539279)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 128658297356515) (lf 131951059927056)) (node (lf 18143888220177) (lf 15503909063) (lf 16175145169) (lf 983075)) (node (lf 129205167038635) (lf 114912858316945) (lf 3195139) (lf 16912449603))) (node (node (lf 1812111379) (lf 16443220149) (lf 120960977551514) (lf 3539297)) (node (lf 120407194837147) (lf 139100906021045) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 68727597867123) (lf 16912859260)) (node (lf 12685025453) (lf 120410953392339) (lf 3424537) (lf 126458199326806)))) (node (node (node (node (lf 891803995751956616) (lf 15033368672) (lf 891803995751956616) (lf 891803995751956616)) (lf 62125695639569) (lf 9003002018649834406036) (lf 3162419)) (node (lf 10256777044238889312274) (lf 35737953542169) (lf 123709890928797) (lf 3342709)) (node (lf 121508719730837) (lf 12953559217) (lf 129758144512202) (lf 133051376877596)) (node (lf 1482925) (lf 15906480331) (lf 8121131113) (lf 119859250413626))) (node (node (node (lf 94568470151309) (lf 15704457322) (lf 94568470151309) (lf 94568470151309)) (lf 8855301943827363070096) (lf 53332287348821) (lf 3547567)) (node (lf 101715094462613) (lf 33539064422427) (lf 1585320401323032608) (lf 86871082516496)) (node (lf 87421510402190) (lf 1630279) (lf 9298240007368016167116) (lf 131951999451166)) (node (lf 11879653543) (lf 114363102478478) (lf 16980549821) (lf 131954281152576))) (node (node (lf 82209907429036952849055752) (lf 7852204085) (lf 1008925627771322520) (lf 3359067)) (node (lf 1269787) (lf 35738222026781) (lf 860261) (lf 85772107743256)) (node (lf 53328528777233) (lf 5973352521) (lf 1085497268139327664) (lf 1425475)) (node (lf 128655344107691) (lf 132505178595473) (lf 3326211) (lf 13825253454))) (node (node (lf 5570256915) (lf 3825655831) (lf 53332555817037) (lf 3342691)) (node (lf 119857371906203) (lf 106115557138589) (lf 66528037642343) (lf 10201530392)) (node (lf 88521223381137) (lf 50033081278475) (lf 139104664576213) (lf 113261912113206)) (node (lf 15906349229) (lf 119861130461395) (lf 3490077) (lf 14362280022))))) (node (node (node (node (node (lf 1161964990027153418) (lf 126458467762266) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96768768688294) (lf 7852433491) (lf 3473695)) (node (lf 117108525703317) (lf 828762948696850582) (lf 68725987057749) (lf 3506539)) (node (lf 85837127663781805736280084) (lf 9298023808194401697964) (lf 132506789404841) (lf 102265050841116)) (node (lf 106113677861009) (lf 129207314800843) (lf 991347) (lf 15369420854))) (node (node (node (lf 11342651529) (lf 16107044965) (lf 11342651529) (lf 11342651529)) (lf 106114751783081) (lf 5839151127) (lf 3359035)) (node (lf 14429659287) (lf 94300641405253634983526424) (lf 9298167940976811344076) (lf 3187075)) (node (lf 8117414157133615890572) (lf 614467) (lf 68727060930667) (lf 100066161770526)) (node (lf 12282306727) (lf 15906611405) (lf 8120901689) (lf 131953878499386))) (node (node (node (lf 10671497359) (lf 16241328242) (lf 10671497359) (lf 10671497359)) (lf 133602945179827) (lf 66526963769429) (lf 3342661)) (node (lf 119307280490633) (lf 1414162721943142426) (lf 15101272225) (lf 9664225296)) (node (lf 53328528793629) (lf 13893181639) (lf 1657386792527921232) (lf 12214255651)) (node (lf 15637881001) (lf 53331750412361) (lf 2072769) (lf 14362001475))) (node (node (lf 6493974569610265067656) (lf 12685058227) (lf 1558295504352788506) (lf 3318163)) (node (lf 32437673615371) (lf 68723839311925) (lf 1941733) (lf 105563317338136)) (node (lf 53330676293649) (lf 15638012103) (lf 134706483585203) (lf 1425509)) (node (lf 3288702989) (lf 132505178546321) (lf 3547567) (lf 133054732320846)))) (node (node (node (node (lf 1630345) (lf 14630715482) (lf 1630345) (lf 1630345)) (lf 96218677297294) (lf 14832804051) (lf 3195173)) (node (lf 17044108140563) (lf 101167352037526) (lf 123709890977997) (lf 3375473)) (node (lf 103914386186389) (lf 35737953509409) (lf 59930564976683) (lf 117658213859356)) (node (lf 352291) (lf 128657491869899) (lf 942183) (lf 133053121708086))) (node (node (node (lf 1006739467) (lf 1876088) (lf 1006739467) (lf 1006739467)) (lf 132504104607919) (lf 118211661586583) (lf 3350935)) (node (lf 118209782210711) (lf 106115288719513) (lf 9298154428528259072156) (lf 3416479)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 113260301500446)) (node (lf 127005875364007) (lf 1504246261309063238) (lf 2072701) (lf 113262583201856))) (node (node (lf 113810124972175) (lf 133053390684339) (lf 119311441764505) (lf 3408207)) (node (lf 119309428007049) (lf 103366643826858) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 35736342749201) (lf 127008023109831) (lf 16175177961) (lf 15435874339)) (node (lf 10994736873683535806474) (lf 62128917192721) (lf 138554573062336) (lf 15704342595))) (node (node (lf 7674638256168252850312) (lf 12416622741) (lf 120960977617098) (lf 3473761)) (node (lf 50031738707979) (lf 106115557187765) (lf 127008828350631) (lf 119856968712216)) (node (lf 123705863954589) (lf 15638143177) (lf 134156727763122) (lf 16107552880)) (node (lf 12684992683) (lf 63228026200147) (lf 3211543) (lf 123159664394326)))) (node (node (node (node (lf 1368215) (lf 128657893703776) (lf 1368215) (lf 1368215)) (lf 62125695672337) (lf 16443449557) (lf 3244331)) (node (lf 30238650327059) (lf 35737953558553) (lf 139103053766861) (lf 3482023)) (node (lf 121508719763613) (lf 1441187618644951072) (lf 1630361895557480490) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 843831) (lf 12482797626))) (node (node (node (lf 24740957921293) (lf 133056342933606) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 118761685827734) (lf 3473729)) (node (lf 84628054144109948558278664) (lf 864792845495992488) (lf 53332555800609) (lf 3383707)) (node (lf 87971601793174) (lf 1745101) (lf 139104127639757) (lf 15369224222)) (node (lf 3288670217) (lf 114912858300615) (lf 1711436585126035516) (lf 15369502784))) (node (node (lf 13892968591) (lf 7852171315) (lf 123709622493337) (lf 3162451)) (node (lf 7969822186296669536392) (lf 1548349) (lf 133056343867619) (lf 133050571571216)) (node (lf 35736342732825) (lf 1646665) (lf 16175145137) (lf 12215238710)) (node (lf 129205167055019) (lf 123709085573321) (lf 3227907) (lf 117661569302606))) (node (node (lf 3422740499) (lf 9002857885867424759956) (lf 120410617757850) (lf 3162467)) (node (lf 120409073885339) (lf 103916399599773) (lf 127558852591782) (lf 128653061865496)) (node (lf 106113677910161) (lf 1663051) (lf 68727597867093) (lf 102266795671606)) (node (lf 11879686285) (lf 133605092925651) (lf 3522841) (lf 128657222615126)))) (node (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 1761367) (lf 3309875)) (node (lf 10671562903) (lf 66524816023605) (lf 123709890863261) (lf 3252619)) (node (lf 6936696433977169445004) (lf 12953526449) (lf 129758144512170) (lf 10469965852)) (node (lf 125356406571176) (lf 13758980237) (lf 8121131097) (lf 123157785346106))) (node (node (node (lf 1171471) (lf 138554169589866) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 53332287348809) (lf 3178821)) (node (lf 119307817394327) (lf 1414163272303001642) (lf 1585320401054597152) (lf 11678122000)) (node (lf 1318945) (lf 56630687948871) (lf 9298240007368016167084) (lf 133051511095326)) (node (lf 12416524455) (lf 114363102445710) (lf 16980484317) (lf 133053792796736))) (node (node (lf 114908697059465) (lf 4094074901) (lf 1794139) (lf 3391835)) (node (lf 32437673631771) (lf 68723839311931) (lf 893029) (lf 86871619387416)) (node (lf 53330676293661) (lf 5436416009) (lf 1990771) (lf 13825851470)) (node (lf 1417261) (lf 123709085556881) (lf 3350935) (lf 15369617486))) (node (node (lf 5570453523) (lf 3691405335) (lf 68725987057755) (lf 3342697)) (node (lf 119859250954395) (lf 106115557073053) (lf 66528037642313) (lf 138548666662936)) (node (lf 106113677893785) (lf 58829174300683) (lf 139104664576181) (lf 117659958689846)) (node (lf 15906218125) (lf 133055538430163) (lf 3522845) (lf 138552827412566))))) (node (node (node (node (node (lf 1171593) (lf 128657491050586) (lf 1171593) (lf 1171593)) (lf 792729753094504590) (lf 5973385237) (lf 3490079)) (node (lf 116560313385109) (lf 101167352135846) (lf 68725987057741) (lf 3539307)) (node (lf 85837127663781805736280076) (lf 9298023808193998979228) (lf 128108608430249) (lf 105563585773596)) (node (lf 123705863905425) (lf 119860593524939) (lf 991335) (lf 126456051843126))) (node (node (node (lf 13490135177) (lf 16108003440) (lf 13490135177) (lf 13490135177)) (lf 97318524493969) (lf 5839052823) (lf 3391803)) (node (lf 118209782161559) (lf 106115288719541) (lf 8265136760400524181660) (lf 3219847)) (node (lf 1302559) (lf 680003) (lf 68727060930637) (lf 102265185058846)) (node (lf 127005875314855) (lf 14832738445) (lf 66528306077785) (lf 12483231802))) (node (node (node (lf 11745239183) (lf 16912449656) (lf 11745239183) (lf 11745239183)) (lf 133603213615283) (lf 66526963769417) (lf 3211591)) (node (lf 119309428007061) (lf 103916399648939) (lf 15101206689) (lf 113259361976336)) (node (lf 18144022437905) (lf 127008023060679) (lf 1657386792527921200) (lf 12482723875)) (node (lf 1400875) (lf 62128917192783) (lf 1974497) (lf 14630469699))) (node (node (lf 7674566190327676371080) (lf 12148170901) (lf 121510733439131) (lf 3375457)) (node (lf 50029859659787) (lf 68723839311917) (lf 2007269) (lf 10201096216)) (node (lf 88521357631641) (lf 13490512009) (lf 133605898215603) (lf 1876142)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 3383707) (lf 13825409102)))) (node (node (node (node (lf 1237135) (lf 138553095848026) (lf 1237135) (lf 1237135)) (lf 1450033) (lf 16443416787) (lf 3227941)) (node (lf 30238650343447) (lf 100617260679318) (lf 123709890977949) (lf 3408241)) (node (lf 121506572230805) (lf 1441187618913452080) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 417827) (lf 6241755211) (lf 942167) (lf 12214796342))) (node (node (node (lf 1812062219) (lf 16913309820) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 118761685926086) (lf 3375425)) (node (lf 14429905047) (lf 101717107875993) (lf 9298167940976408625308) (lf 3473789)) (node (lf 88521357615255) (lf 1679561) (lf 139104396091627) (lf 117658348077086)) (node (lf 15503581351) (lf 1504246261309063182) (lf 1711436585663037532) (lf 117660629778496))) (node (node (lf 113811198713999) (lf 1482805) (lf 123709622509769) (lf 3457359)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 106994141352965631956762658) (lf 126453501706256)) (node (lf 53328528793617) (lf 14430101703) (lf 16175177937) (lf 15704342563)) (node (lf 102816082665643) (lf 123709085573325) (lf 3162371) (lf 16107044931))) (node (node (lf 7674638256168252833928) (lf 16443187381) (lf 990912328639266970) (lf 3490145)) (node (lf 85231410240267290920763402) (lf 106115557187741) (lf 127558852821190) (lf 123155503644696)) (node (lf 88521357598865) (lf 14564270217) (lf 133605831098546) (lf 16241770610)) (node (lf 11611234445) (lf 50033618214931) (lf 3277079) (lf 14362124374)))) (node (node (node (node (lf 1630359) (lf 131956428636256) (lf 1630359) (lf 1630359)) (lf 35737416572945) (lf 16443482325) (lf 3309867)) (node (lf 47830836371475) (lf 66524816023607) (lf 121510733389981) (lf 3506545)) (node (lf 103914386137229) (lf 11806208974138999439392) (lf 130307900137643) (lf 128653330300956)) (node (lf 1417385) (lf 14027432139) (lf 712759) (lf 113262180548666))) (node (node (node (lf 95118293082253) (lf 15436021862) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 118211594469526) (lf 3506497)) (node (lf 84628054252200188107210772) (lf 864792845361676440) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 87971601793166) (lf 1876173) (lf 139104127639725) (lf 126454441230366)) (node (lf 7046832169) (lf 114363102478534) (lf 16980549869) (lf 126456722931776))) (node (node (lf 113811198828687) (lf 4094107701) (lf 123709622395033) (lf 3277139)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 133056612303075) (lf 9664659472)) (node (lf 53328528777241) (lf 5973286983) (lf 132506789224625) (lf 12483674170)) (node (lf 102266259734699) (lf 132505178595529) (lf 3260675) (lf 119860592590926))) (node (node (lf 5570224147) (lf 1499191) (lf 1810525) (lf 3195235)) (node (lf 120409073901723) (lf 139100906021037) (lf 127008761233574) (lf 131951596797976)) (node (lf 123705863954577) (lf 50033081294923) (lf 68727597867061) (lf 105565330604086)) (node (lf 15906250925) (lf 133605361361107) (lf 3244315) (lf 131955757547606)))) (node (node (node (node (lf 10268844169) (lf 15435874405) (lf 10268844169) (lf 10268844169)) (lf 106114751783085) (lf 5973401683) (lf 3326259)) (node (lf 100615985504407) (lf 35737953443865) (lf 139103322218653) (lf 3342711)) (node (lf 8117288054694580748428) (lf 12953526433) (lf 129758144315562) (lf 138548935098396)) (node (lf 100617059377319) (lf 14832771277) (lf 8121131065) (lf 15369453626))) (node (node (node (lf 17043571204107) (lf 133057014022256) (lf 17043571204107) (lf 17043571204107)) (lf 63225878470707) (lf 66526963769431) (lf 3195205)) (node (lf 119309428007063) (lf 1414163272303001626) (lf 15101305049) (lf 100065222246416)) (node (lf 18144022470681) (lf 12027736550504451858498) (lf 8855504637150434525356) (lf 10604183582)) (node (lf 15637749927) (lf 113813011087502) (lf 1139544861982818492) (lf 12885884992))) (node (node (lf 114910844559503) (lf 7852171285) (lf 1558296054712647754) (lf 3473755)) (node (lf 50029859676187) (lf 68723570860085) (lf 958565) (lf 11678187544)) (node (lf 35736342700049) (lf 7047159881) (lf 64329148424243) (lf 14362722390)) (node (lf 3288703019) (lf 132505178579089) (lf 3449251) (lf 126457662455886))) (node (node (lf 15944596496403) (lf 101717107957927) (lf 53332555816989) (lf 3359083)) (node (lf 119859250970779) (lf 139101174472861) (lf 66528037642281) (lf 86871887822876)) (node (lf 123705863938201) (lf 120410416455883) (lf 134706483601589) (lf 119858981978166)) (node (lf 97318524510375) (lf 133055538446547) (lf 3359007) (lf 123159932829786))))) (node (node (node (node (node (lf 1237129) (lf 131956025983066) (lf 1237129) (lf 1237129)) (lf 96768768688270) (lf 7852433429) (lf 3522847)) (node (lf 116560313417877) (lf 101167352135830) (lf 68725987057693) (lf 3244397)) (node (lf 121506840682651) (lf 1581121) (lf 1080992018976014504) (lf 10469531676)) (node (lf 8265006124671624741008) (lf 128656686547147) (lf 991319) (lf 128655075131446))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 119311441748167) (lf 3506491)) (node (lf 12282224791) (lf 101717107974297) (lf 9298167940976811344028) (lf 3375485)) (node (lf 1288047087694594070) (lf 811075) (lf 68727060930605) (lf 105563719991326)) (node (lf 15503532199) (lf 8707854109071898132620) (lf 66527500640313) (lf 138550948364346))) (node (node (lf 13892722831) (lf 133603213631667) (lf 66526963769369) (lf 3342663)) (node (lf 119307817394313) (lf 103916399583387) (lf 1013430876934635680) (lf 117657408552976)) (node (lf 35736342749209) (lf 14430052551) (lf 1657386792527724592) (lf 14362001443)) (node (lf 58827831877675) (lf 53331750412305) (lf 1974465) (lf 15033172035))) (node (node (lf 7674638247921714299016) (lf 16443154611) (lf 121510733373595) (lf 3408225)) (node (lf 50031738740763) (lf 68723839311901) (lf 1892455) (lf 113259898847256)) (node (lf 88521357631633) (lf 14564335817) (lf 134156727894226) (lf 15436464230)) (node (lf 7315234829) (lf 1728595) (lf 3522833) (lf 138552290541646)))) (node (node (node (node (lf 1368207) (lf 15369764960) (lf 1368207) (lf 1368207)) (lf 35737416605713) (lf 14295916693) (lf 3309861)) (node (lf 47830836387863) (lf 1515577) (lf 139103053766869) (lf 3441009)) (node (lf 121506572230797) (lf 1441187618913452064) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 811043) (lf 6241787981) (lf 942135) (lf 138550679928886))) (node (node (node (lf 2885902347) (lf 128658296356966) (lf 2885902347) (lf 2885902347)) (lf 106114751766673) (lf 118761685926038) (lf 3408193)) (node (lf 1253401) (lf 106115288703129) (lf 1843297) (lf 3506557)) (node (lf 720663361889681550) (lf 1745097) (lf 132507057873101) (lf 119857371365406)) (node (lf 15503646887) (lf 1504246261309030414) (lf 1711436585663037500) (lf 119859653066816))) (node (node (lf 11745353871) (lf 3825639475) (lf 123709622509721) (lf 3490127)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 133606435250403) (lf 128652524994576)) (node (lf 53330676293663) (lf 15503843527) (lf 16175177905) (lf 16107044899)) (node (lf 129204361732267) (lf 132505178595533) (lf 3187075) (lf 983107))) (node (node (lf 1543675923) (lf 12685058197) (lf 120960977617050) (lf 3514795)) (node (lf 102815008792731) (lf 103916399665309) (lf 127558852821158) (lf 15369175064)) (node (lf 106113677910169) (lf 15638012041) (lf 2007157) (lf 1425528)) (node (lf 15906218155) (lf 102158438002440724053245970) (lf 3375385) (lf 15369683030)))) (node (node (node (node (lf 1630375) (lf 133055940280416) (lf 1630375) (lf 1630375)) (lf 62126769446953) (lf 14832803989) (lf 3326251)) (node (lf 47832447049751) (lf 66524279136281) (lf 139103053766813) (lf 3539313)) (node (lf 121506572181645) (lf 12953559225) (lf 129207851638955) (lf 131951865233436)) (node (lf 1482921) (lf 14832738507) (lf 13798705061769037660214) (lf 117660227125306))) (node (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 1777753) (lf 3522881)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 1585320401323098144) (lf 85771570872336)) (node (lf 87971601760398) (lf 125358554317000) (lf 130307900154029) (lf 128653464518686)) (node (lf 7046897705) (lf 936862535504150670) (lf 16980549853) (lf 128655746220096))) (node (node (lf 1187857) (lf 3825639445) (lf 1008925627905638600) (lf 3342675)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 827491) (lf 138548129792016)) (node (lf 35736342732817) (lf 7047028807) (lf 16174948529) (lf 12886327360)) (node (lf 128654538801323) (lf 114912858284177) (lf 3293443) (lf 123159127523406))) (node (node (lf 3422773267) (lf 3825655859) (lf 53332555817045) (lf 3309923)) (node (lf 102265185861787) (lf 139100906021021) (lf 1908841) (lf 133051108442136)) (node (lf 123708011454623) (lf 58829979639883) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 12684992653) (lf 133605361377491) (lf 3391773) (lf 133055269191766)))) (node (node (node (node (lf 11342585993) (lf 15436914790) (lf 11342585993) (lf 11342585993)) (lf 97318524526737) (lf 5973401671) (lf 3473717)) (node (lf 118208171548823) (lf 66524816023593) (lf 139103053717661) (lf 3424633)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 129207784521898) (lf 10603487262)) (node (lf 11745435815) (lf 15906513101) (lf 8121032793) (lf 126456320278586))) (node (node (node (lf 43432789811215) (lf 16107110512) (lf 43432789811215) (lf 43432789811215)) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3227973)) (node (lf 119307817394325) (lf 1414163272302936090) (lf 15101304993) (lf 102264245534736)) (node (lf 18144022470673) (lf 118211393167559) (lf 9298240007367613317292) (lf 138549069316126)) (node (lf 12416589993) (lf 1712209) (lf 2072817) (lf 138551351017536))) (node (node (lf 114910844559501) (lf 93091568025198314593337364) (lf 1558296054712647706) (lf 3490139)) (node (lf 50031738724379) (lf 68723570860077) (lf 1876195) (lf 100065759117336)) (node (lf 53328528744465) (lf 14027399367) (lf 134706483716307) (lf 14631157850)) (node (lf 7315234859) (lf 132506252353737) (lf 3482023) (lf 128656685744206))) (node (node (lf 10182981059645553156114) (lf 101717107957911) (lf 68725718605909) (lf 3391851)) (node (lf 1286173) (lf 139100905971869) (lf 108807751456828358694338600) (lf 11678220316)) (node (lf 106113677893777) (lf 129206509478091) (lf 1103514964915290292) (lf 123157516910646)) (node (lf 97318524510351) (lf 1744981) (lf 3408159) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a2423c3f70859 0x86c3ab452989b6 0xf141d548498d76 0x20fc40c87e51097) (w 0x20fc2c28830909b 0x21461b38336909f 0x214e1de83bb06fe 0x10ca42ac5910ff1)) (q (w 0xcdc19f88578146 0x164c3c6485986fe 0x21762c2876690b7 0x18b442fc6b30bf9) (w 0x2062431c12710c3 0x1bc2432c81109f2 0x21841884867888e 0x205422386f490d3))) (q (q (w 0x39c093486b907e 0x1cf43d2814f10db 0x1614378486f9016 0x21ce2c2881890e3) (w 0xf441dc48759022 0x18de2f1863690ef 0x219c40848798626 0x178431a4867906a)) (q (w 0xb3243dc6050626 0x17f4093886f01b2 0x86c189862d0bca 0x1be436a814f0526) (w 0x1614437c78d0e7a 0xeec43383d710e6 0x2b400680a909ea 0x216419b886b0026)))) (q (q (q (w 0x157c044851906fe 0x211c21684330ac6 0x16fc2728437069a 0x15e42dc85b50b82) (w 0x1b2c10d831290cf 0xeec39883d7028e 0x1e6a439c00d0152 0xd9c22c487d81ce)) (q (w 0x14641da855f085a 0x21fe2bc85b50b82 0xdfc19b82a110e5 0x133c276487389ca) (w 0x205427b88651103 0x10ca432c5bf0b82 0x22161dd8883801a 0x1d82443c36906d6))) (q (q (w 0x21cc219885300a6 0x177431885bf102a 0x15bc43285a90d3e 0x206443386ed0542) (w 0x21fc27285790b82 0x21ce051843490cb 0x2164444c451066d 0x21cc2af851906fe)) (q (w 0x21662bc85b509ca 0x1a7c2d484f90ecd 0xa8418986310bba 0x21ba318c6dd02c2) (w 0x1e3439e86f9011a 0xa3442788490c62 0x14c0238051001e 0x15bc27288530852))))) (q (q (q (q (w 0x21ce0a784ba8c63 0x1ae427c821b0a91 0x19a434788730e6a 0x13e415085a88cd3) (w 0x1e7a2d4c7350db6 0xb342c2880301ce 0x17942fe812701b2 0x16a40a788730cca)) (q (w 0x21bc33485dd0d3e 0xdc41df83d7109e 0x22400380ad0152 0x15bc2b186310866) (w 0x219c2dc85c30b7e 0x221c276838310ca 0x13942bc837f066e 0x214a2b1c85910fe))) (q (q (w 0x16a62168435001a 0x158e2bc84e50ac6 0x4ac2eec85f0cc9 0x161442d45fd90e6) (w 0x19a62c2883e8c63 0x18c441a85890f09 0x158c2af85a88c63 0x188a2b1c57909ca)) (q (w 0xf2c36645a98d66 0x198c30746239062 0xcac347c1930c82 0x1d9c2c2876e8d3f) (w 0x21662c2881090a7 0x1d722b1c34d0ac5 0x13b40de819b039e 0x216e272834109ea)))) (q (q (q (w 0x216c432c5850fe1 0xcdc28d87f90af6 0x1464272857906fe 0x11aa42dc5b50ac6) (w 0x133c43248678706 0x158e2b187f910b6 0x141a42dc28f050d 0x13b41da81a506d2)) (q (w 0x1614417834b09ea 0x219641c85bf09ca 0x1e1a437c1bd0a0d 0x20e443288738b12) (w 0x11aa432c5630fe6 0xe54428487f87ee 0x34446c3bb1117 0x20ba447c42d086a))) (q (q (w 0x223c1a588918b0a 0x1fcc41c857909ca 0x2242449c8650ac6 0xe541dd800f09ea) (w 0x2256359868a9123 0xfdc1a688910711 0x1fcc41c88651126 0x58c2fe48658ac6)) (q (w 0xf4404f86cf0e6e 0xefc1b3833708b2 0x223c1de83b50076 0x10b421a84370112) (w 0x2194268855f0696 0x13942b188130fe6 0xcda2b1c5790b82 0x20e22fec3d107ae)))))) (q (q (q (q (q (w 0x181a432c5630b0e 0x74c10546078bc6 0x22460e282ce911f 0xa2a449c5911069) (w 0x91c16548978352 0x73c2c3876e9133 0x13b427a81bd0336 0x14641bf83370682)) (q (w 0x15ec2bc84e5099e 0x161c41a43418b6a 0x1e921a0c5910682 0x224a44dc79f0b0a) (w 0x161c41f48938b0e 0x227e2c38818913b 0xd0428d84cf1125 0xd0643285b50ac6))) (q (q (w 0xd042b1c5870f79 0x16143da48658b86 0xcfc44384ed1127 0xdfc19b88650f5a) (w 0x15e42da84e50a32 0x170c1a087b70f7a 0x16d426788928b6b 0x170c1a087b70f7a)) (q (w 0x16142c387f08683 0x16d442a88348b6b 0x2196073812890ab 0x161c3ae4887829e) (w 0x1e32451c76f1143 0x1dea452c5870b2a 0x229e45287f90b12 0xa12446c88d0779)))) (q (q (q (w 0x22a60d284f30386 0x22ae0a7814b0d95 0xc4c25d85a70a91 0x169e31686650d16) (w 0x4da456c1ad09e5 0x133c40148af82ea 0x20262c185851012 0x182430cc6a30c31)) (q (w 0x4e2458c193047e 0x104c2b348b38156 0xc3245ac3f3085e 0x9b42c048b785b6) (w 0x15d416e85ae9173 0xd7c1b384329177 0x22fe1308248917b 0xaec460c5a90c59))) (q (q (w 0x230e0a782db061e 0x13ba462c4091115 0x218409548c78356 0x1aac33348c98622) (w 0xbdc16648cb8d52 0x233e04f8136919b 0x19b2468c2ad0199 0x235631a88d38cde)) (q (w 0x193a326c6930c99 0x177425c464f8cde 0x1aa4355862e91af 0x196246dc31111b3) (w 0x237e33288dd8d66 0x1892470c5e10c4d 0x238e2ff86258d56 0x1a9a470c8e10cbd))))) (q (q (q (q (w 0xd2c1da48e591ba 0x23a61be847091cf 0xcda444c44b1111 0x8ec15e48eb879a) (w 0x1fec2c3884491db 0x1f942c4877891df 0x1dec14a87f891e3 0x16543c748f38f5a)) (q (w 0x23de0d5828c91eb 0x1e3247cc493066d 0x23ee3bf877b087a 0x1812354c6ab0d51) (w 0x1a9430545e18bc2 0x1faa302c1930c42 0x17043c7460b913e 0x227e3f7819a8c43))) (q (q (w 0x66a47ec63b0655 0x161c3d2482d905a 0x161c39e48ff8f2e 0x113c45349018e5a) (w 0x1c8c2c4873c9207 0x64c2ed8610920b 0xcac12b868e8bb7 0x184646a831084af)) (q (w 0x1472347c1d30405 0x160c3dd490783a6 0x16243de49098f7a 0x162440c490b8eea) (w 0x16343dd490d8efe 0x133c28d490f8f5a 0x244e0d582089223 0x199448ac6b30c91)))) (q (q (q (w 0x196a48cc3af122f 0x1934301491b8d56 0x13ca48fc3af123b 0x21a490c1a10a06) (w 0x46613784170232 0x82a491c1ab09e5 0xb6438e49258356 0xb64389492785b6)) (q (w 0xb9c3b849298f3e 0x21ec095492b8dfe 0x20a430282a2925b 0x99613280868547) (w 0x181626f84e50acd 0x1e7c39a80db0e25 0xd9c1ca83e4925f 0x1a421f2c3bb077a))) (q (q (w 0x24ce2a489318bbe 0x24d63ae843d0edd 0x1c3c40d84810ff9 0x1ace359867c926f) (w 0xe2249cc34f0775 0x225433e493b872a 0x4ca33ec50f0a8a 0xaca49ec09f02ca)) (q (w 0xe1a49fc1950332 0x25062378473072e 0x1a9a4a1c8d9061d 0x70c1b849458d66) (w 0x25261df83ba928f 0x252e13082690599 0xc3c4a6c8c10579 0x254635185cc929f))))))) (q (q (q (q (q (q (w 0x254e0c980030c12 0x255607a80430d91 0x255e39f85710e79 0x17362e785cd0005) (w 0xeea2e7c6a90d19 0x7a40ec4959802a 0xa4c14a86f892b7 0x230646082be92bb)) (q (w 0x257e3a982950ead 0xcda4b0c0f508dd 0x178c314496387aa 0x134e26f84d28bc7) (w 0x4da314c5a90d4d 0xe0c1de496580a2 0x14b6296851a92cf 0x1524324c8950c91))) (q (q (w 0x177e2ef8632912b 0x1a424b4c1c50415 0x151c18985df8bbe 0x23e624788f88d23) (w 0x81a4b5c6930d01 0x81a4b6c1eb03e2 0x1aac33f496f8372 0x18ec35186528cff)) (q (w 0x25c629185b28ca7 0xeea14bc2970f79 0xfdc2394973801e 0x25de291854692eb) (w 0x11c24bcc34b0779 0x122c19b497b8916 0x25fe245846a92fb 0x10d24c0c2e10e09)))) (q (q (q (w 0x26160098983802e 0x10bc4c3c411066d 0x11ba45ec39d117a 0x66411c4989872e) (w 0x263622484329317 0xcda462c8c50865 0x10d24c7c449089a 0x130c0994991869a)) (q (w 0x26560ca82b49327 0x25f24cbc40b066d 0xf4c47549998912 0x15602a83bc91d7) (w 0x17962f286a70b65 0xcac00189510c75 0x2546123828c8c77 0x13424cdc24705a1))) (q (q (w 0x184425b44d189be 0x129c19984a88c23 0x12a61e584ba894f 0x10ba4cec66f0d29) (w 0x222442b499f87ee 0x268620a856690af 0x11ca4d1c5dd096d 0x91c2b649899312)) (q (w 0x269e35585fe934b 0x52c15e88e30251 0xde431d49a985b6 0xd7c279437586ea) (w 0x238c15f49ab86d2 0xe1e1c3846a935b 0x19624d7c2e7061d 0x196622e85e58bca))))) (q (q (q (q (w 0xf141d689170969 0x26ce291850c9363 0x21b432dc9a70cb5 0xcda4d3c0e708c2) (w 0x1182229c45508a6 0x197222ac37701ba 0x1174340c6810d26 0x26d61bb86938a26)) (q (w 0x4a44dbc5dd0975 0x26ee01f83c71373 0x1a24dec0db024d 0x10d24dfc06d000a) (w 0x11ec23049c18696 0x25be4b7820a9387 0x117c4e2c8df096d 0x27261238754938f))) (q (q (w 0x12c4e5c16d026d 0x26764ce866c939b 0x151243bc37d10ed 0x91c2b449cf842e) (w 0x273e27e89ce93a3 0x141a4e9c0f10269 0x27562be819b0a62 0x275e25d89170755)) (q (w 0x13ba4dbc9b7024d 0xf0c25d49d98a06 0x27760a486dc93b7 0xa2a4efc667096d) (w 0xcaa4f0c1a3055a 0x69c4ec46438c86 0x13ba0d3c19b0a7e 0x278e27689d9802e)))) (q (q (q (w 0x15e40d3819513aa 0xccc26785670afa 0x15f605286dc834f 0x1dc24eac8d90b65) (w 0x16443ae49e58b82 0x27a62ee812693cf 0x27ae2168015085d 0x26441a6800d0779)) (q (w 0x150c4ce84b493db 0x27c616481d493df 0x1d4a4f9c6490a85 0x1d940d349f58b12) (w 0x5414541a790a6 0x2b414349f7802e 0xa14009828693f3 0x15b4133858093f7))) (q (q (w 0x27fe26789fd8ace 0x69c19b853310a6 0x237c25c41a78eca 0x1aec0a687209403) (w 0x28160df828a9407 0x4da503c35109d9 0x1aec04f8a098086 0x5840b187210dba)) (q (w 0x147a505c13b029e 0x6942774a0d83aa 0x147c4f88470941f 0xcdc1cc83a30a6e) (w 0xcaa29bc4cf07ea 0x16642d6463f8c7e 0x12d4336866f0d5e 0x239c3ad83c513de)))))) (q (q (q (q (q (w 0x11ec22d876f07f2 0x141c503466d8ee2 0x281e2678a0693e3 0x281c0de835109e9) (w 0xe7c336893513e2 0x1d9419b83990a66 0x214c26781a70a42 0x141c4f1466d8ed6)) (q (w 0x199425a49f1832a 0x28461a784f4940f 0x19b4509c3f31145 0x21bc27a466d834e) (w 0x13dc2a1486f89da 0x1d7c1fb88a2942b 0x16ba336c1a70cda 0xfe40d34a178b3a))) (q (q (w 0x133c437835108b6 0x14fa50cc8530eca 0x286419989f10b82 0x1d94267866d0ec2) (w 0x141c4ec466d90a6 0x14cc2b48581032e 0x1d7c1fa83370a6e 0x69c3b2886f0cda)) (q (w 0x13d2299c853099e 0x14de267834f12e6 0x66c12283851419 0x19b626789e30a06) (w 0x15a4336854d0a6d 0x14bc19b83f5081a 0x69c3b285330a62 0x1c820d3c853099e)))) (q (q (q (w 0xdcc28e453393ba 0x740324537838a 0x19b61c0897e8a9b 0x11624bfc0e708c1) (w 0x27662168435014a 0x159a320c6410655 0x170c3ab49dd8992 0x27c62df877093c7)) (q (w 0x28361d689170971 0x194c1954a19807e 0x246648c84ba8ca7 0x1bfa32fc66f0cbd) (w 0x20c20c4a1b935e 0x287622489ea8833 0x15f250fc3850a31 0x15f63ab895f0542))) (q (q (w 0xb324afc3bf0a91 0x27ac4514a2185da 0xd2c2164a238826 0x159a513c8a3144b) (w 0x288e42984cf1446 0x1d9443783511145 0x28a42df89fc9453 0x214c26787651446)) (q (w 0x28a601f81289447 0x4a2515c0170519 0x15fa48fc03f123e 0x139445c457f89ca) (w 0x139627285809173 0x141a29ec4e30a79 0x138c29f450789c2 0x14e627185388a7f))))) (q (q (q (q (w 0x72a29dc4e30a75 0xc8419e41cb8316 0x13fe26c84fe867b 0x8fa2bbc4dd0aed) (w 0x136c295423f831a 0xfbe19283ee8a57 0x132a266c18f0999 0x2844f044cb831e)) (q (w 0x6360c688b08b03 0xdd2151c7510545 0x175c00143758646 0x17662ec80028baf) (w 0xa2e8c5d10005 0x175400145d38ba6 0x175630481928007 0x64a304c60d0325))) (q (q (w 0x187c12f41938c1e 0xcae31e832a84bf 0x17da2cbc69d0b2d 0x1a842f845f78d56) (w 0x17e633785f88be3 0x17ca2f3c6390bcd 0x18e42fd45f38c72 0x183635186728bf7)) (q (w 0x1742307c6a50ce9 0x1a9419545d18d4a 0x174e34d85d28657 0x18fa304c69b0c11) (w 0x1a24001461f8d36 0x175e33185d68007 0x185a31cc6630c81 0x18ac30e46178c56)))) (q (q (q (w 0x176631585d88c3b 0x132a266c3270999 0x135c26644cb864e 0x132e26b84ca899b) (w 0x26ea26ac4df09a9 0xd3c43744d7829a 0xcdc1fa83850b8a 0x18f61a883f88c57)) (q (w 0xccc1c085c510de 0x146451187650c56 0x18ae42981a7099e 0x18fe15e86290b5d) (w 0x1442320c2a10625 0x175c30d46638572 0x102c4d0466f847e 0x15a4206856c8ce7))) (q (q (w 0x19d648e8128881b 0xddc2d989451365 0x19cc3af892b0992 0x148c23a84890932) (w 0x60450d46898ee2 0x1b7426386bb028e 0x2941df83c90e42 0x193c3a983ab0156)) (q (w 0x1a1434185890c6e 0x1dc42e2876b1366 0x15f43ab87690b82 0x18fa34dc76f0b92) (w 0x1d5439080e705b6 0x16243a989a50156 0x10342b3823b0ade 0x10bc19c869b0992)))))))) (q (q (q (q (q (q (q (w 0x1d7c1bb88a3085a 0x1dc4291876f070e 0x17143b5875b0d12 0xcdc2e085c90eae) (w 0x18fe31587690eca 0x18fc344c4491145 0x18fe3b283371426 0x18fc5098689144d)) (q (w 0x18fe3b2833710a6 0x37c2d988e508c1 0x21ba344c2e10902 0x13ec34f469b8672) (w 0x120422a469d89fa 0x1a8e1f389dc8d43 0x143419c84c910dd 0x1a2c48a86b30756))) (q (q (w 0xefc1ed88490a8e 0x1acc264850c8d4b 0x16cc1f386a713fa 0x11d424d892b0cb2) (w 0x1aae2d583330eca 0x24ac24085e508a9 0x1a422f2c5ab0dfe 0x1aec42482a10792)) (q (w 0x1d5c0be81810dba 0x212418846918276 0x1c8435881750c6e 0x24ac2f284810b66) (w 0x131c09d86910dfe 0x1dbc29186a50d56 0x17242e287570ed6 0x18fc429876506ee)))) (q (q (q (w 0x17962d5862b0ed2 0xf341cb88e71145 0x1a961f389c08d23 0x26bc22f88a30afa) (w 0x1ac4353863711ba 0x24ac24080dd0b66 0x1dbc3ab85ab0dfe 0x13dc4b984f28d57)) (q (w 0x24c445185450696 0x212415083130c66 0x1aac0be81810dba 0x4ec3b787570e42) (w 0x12044ea83108d57 0x5ac42486ff1256 0x131c09d86ab02ea 0x1d5c3b585230d22))) (q (q (w 0x1d6c1e685c90b8a 0x1da431f88530bca 0x26ca1e6c5ab0c56 0x6bc14545e58992) (w 0x17964b585e48d23 0x26ba2e7c5cf0b5d 0x113c36e82a102a6 0x16cc35886371146)) (q (w 0x17243ab848105ce 0x239c3ad46ab8ede 0x2742458c37306ee 0x16bc26487530ade) (w 0x1acc35489b30b12 0x148c187862d0c5e 0x7bc0f683a6923b 0x91c16581d70716))))) (q (q (q (q (w 0x1da422d891d05a6 0x22c020866e923b 0x49c09482bd1176 0x18bc42f85a90d52) (w 0x39c16d830f0c5a 0x16243a9891d0eaa 0x156c3a08759028e 0x1dbc150876b0a46)) (q (w 0x19be1d487691162 0x118a48ec0a91325 0x13241f389b30d02 0xd44054886f086a) (w 0x1dac3b2891d01b2 0x1da442984c11162 0x36409046818c56 0xc3c094891d85a6))) (q (q (w 0x26cc34286370c0e 0xeec437803b0992 0x1d6c473834b0736 0x1a0439081470cde) (w 0x113c36e82a11162 0x1dbc35586ff1146 0x130426184bd0eae 0x18fc42987650b92)) (q (w 0x1da43b58523079a 0xf9c2b543cd8c56 0xf362e283cc8cdf 0xf2433ac6750759) (w 0xf344f24681807e 0x1aae11d885a879b 0x1d52429c67f0a19 0xc3c37f82db01e6)))) (q (q (q (w 0x3c4390485b935e 0x216c0a981470dfe 0x294217485b8542 0x1d4c42d86dd089e) (w 0x143434285890c6e 0x11ac4fe83730992 0x148c45183f71312 0x17143ab87710ed6)) (q (w 0x1d943b785c90b82 0x122c199862b0ed2 0xf3631f83cd0ebe 0xc3a315c3510869) (w 0x197c22f463f8c6e 0x24ae2c1876e90b7 0x214c32549458eda 0x148c1bb865890a7))) (q (q (w 0x268632d845e9327 0xc524ddc64d0761 0x16c24eec6b10c6e 0x15c424082e711b6) (w 0x7bc29f48db82ae 0x10ca4f2c51f13c3 0x5c44674a138112 0x149c292869e9437)) (q (w 0x289e26a886e8a4b 0x150a516c6a90b5d 0xf9c2174a2f8a46 0xc4c2ef85489463) (w 0x374240845e9467 0x28de0428122946b 0x18e251cc0110869 0xca41f74a3b88fe)))))) (q (q (q (q (q (w 0x17643238657067a 0x1174230802d00f2 0x77c2954a3d9096 0x66a0efc5130a1a) (w 0x56c308452b8eca 0x194e32983ee947f 0xf9c520c37708b9 0x291619e884a9487)) (q (w 0xcda523c09f085d 0x1172524c49f0942 0x133c1f3851906e6 0x27cc5224a4b9446) (w 0x1da41bb85850b3e 0x10f42228521034e 0x293631b865093e7 0x10662bc83f30831))) (q (q (w 0xbc32380790bb1 0x291422e84610c8f 0x1da427d83770a22 0x1d6429081a713de) (w 0x214a527c3c50e82 0x191433b8a45099a 0xcf2429c32b0c72 0x12c419583ab0c8a)) (q (w 0x5841874a45888a 0x1d5c42485a694a3 0x1bfc36e817b02f2 0x12e425d847d088e) (w 0xf9c2164a538276 0x212c22e8a558672 0xd1428084ec94af 0x27c623d89f094b3)))) (q (q (q (w 0x296e267834509d9 0x1da252ec32d143d 0x133c52c4a5f86ee 0x13d2531c1a714c3) (w 0x133c1a88a65835e 0xcf619e83aa94cf 0x294534c3510865 0x16142c487670ea6)) (q (w 0x10dc49a84470dba 0xcf2536c76f14d7 0x144422e84610c8e 0x13dc440876906ee) (w 0x293c4f78353068a 0xf143a087590a42 0x297452546478ece 0x26c2527c45b099e))) (q (q (w 0x293c3b48377147a 0x245446e86b30c8e 0x228c2c386650ece 0x1d641e284b50b0a) (w 0x1db43b783a90e82 0x1d5a323ca6d1256 0x282e2e389b19416 0xca419e4a3d896e)) (q (w 0x174432a864507de 0x117401680790006 0x245446e83ad08c2 0x1d52194c4b50cca) (w 0xb6c28982d31122 0x1d5c3b884c90b62 0x1aa42e385bf13fa 0x28f433286670d66))))) (q (q (q (q (w 0xf9c32983ff0806 0x118422e80d900f2 0xddc3ac87630eca 0x1db43a98a670ed2) (w 0x282c25b866511ba 0xddc19483c30782 0x1d9c3a98a670ed2 0x16142c488a30b0e)) (q (w 0x1d6453686470ed6 0x24ac3b6876f0e82 0x100e26785188653 0x29141b983770ed2) (w 0x11e43ac87630ece 0x10ca323c43d08ee 0x10dc4f98655868a 0x111419586450962))) (q (q (w 0x11dc23c87590ec6 0x247423147418ece 0x21241f3830f006e 0xcdc2e1842f0eae) (w 0x1b7420c84b30eca 0x11d423d8771088e 0x10dc23e86ff0eda 0x14a41bb86550ed6)) (q (w 0x294c2a1854903ca 0x18dc48d866b0d16 0x1944325864d122a 0x11ec3b587410c8e) (w 0x1a1c3b684b1086e 0x1d643b184450c3e 0x7963b3847708f2 0x2914325867f03bd)))) (q (q (q (w 0x1504533876906ee 0x13343a980a503ca 0x16242d1859f0ece 0x1b7434386770b0a) (w 0x10f4223861f0c72 0x1d643b18935088a 0x11e4495876d0ede 0x77e194847708f6)) (q (w 0xddc3b48a5b034d 0x13ec1958645067a 0x1d8c290854309ee 0x7963b3841b0eb2) (w 0xdcc196869b1095 0xea42678519143e 0x12c62e189b08833 0x79419e841914bd))) (q (q (w 0x116c3b787650ece 0x19143b583c50836 0x7963ac87630656 0x12ce46984b10975) (w 0x14a62bc83f30acd 0xca230fc0a50865 0x1a2c50a463993e2 0xcf43b489151102)) (q (w 0xf143b3876d10a6 0x1d643b1832b0c8a 0x90c2bd85688657 0x220429a85050a56) (w 0xcac1bb8769099e 0x1d9c3b68353068a 0x12cc34a432b8a42 0xddc42984fb0a86))))))) (q (q (q (q (q (q (w 0x148419581a70ed2 0x24ac3b687590ec6 0x11ec3b8847708f2 0x228c2c281df0652) (w 0x1dbc2c487530b0e 0x69e31c876b078a 0x19ac48a893103c9 0xd4c25884bb0cca)) (q (w 0xa2a0f2c76b078a 0x14ac147857d034a 0xb4c18082ff061e 0x157c4ec432b8eae) (w 0xcac2de85790967 0xddc4eb833910de 0x18dc48a84190ed2 0x12c425d86710cca))) (q (q (w 0xf140d381e50b86 0x1d9c3a986390ed6 0x77c2c285891146 0x11dc23e87710dfe) (w 0xca423a847908f6 0x1d9422d892b0eda 0x14620d3c4af0ede 0x1920efc52f0702)) (q (w 0x28c29941e58736 0x2b431543298152 0x1d4c3b683f70833 0x16142c485830ece) (w 0x69c3af88a30ede 0xe4c1c6850c834f 0xe4e1fb89ea871b 0x10b2297c5db0cf5)))) (q (q (q (w 0x232c25b4533868a 0x235425b457d8b62 0x18fc3384639861e 0xd2427a464785b6) (w 0x28fa343c1af0cf7 0xe5c50f469585b2 0x10d234dc4cf0806 0xd1c21947418112)) (q (w 0x214e46b81268ec7 0x22da448c0d911d9 0x118246ac217053e 0x85c186491d8cc6) (w 0x15d42b98525053e 0x10ca495c5b30b62 0x1d9c3a98345015a 0x11343b785850b12))) (q (q (w 0x24d64518945079a 0xa120d3c1a70ec2 0x268409349b1848e 0x124624883369343) (w 0xe8c4f04495892a 0x72a4f0c5190a3e 0x29a2304c6090c26 0x6bc27946138152)) (q (w 0x12e446585b293e3 0x92a465c48705c2 0x27ce146828b04c2 0x29a2505c28f0625) (w 0xe744284a3d815a 0x8344df48518822 0x291616d830e947f 0x352527c2db0621))))) (q (q (q (q (w 0xc042954a53804e 0x250c2d842ff85fe 0x91c0e882ca8a57 0x250e15c851283a3) (w 0x295e48a88dd14ad 0x2340934a5b8cca 0x297e050869094bb 0xcda533c1af0509)) (q (w 0x91c1664a6d873a 0x28be1e28a2e94df 0x27ea538c03500c5 0xd2c27649fb848e) (w 0x12c194813694e7 0x5240af87210d76 0x12c09a4a758276 0x1c8437f86bb01e2))) (q (q (w 0x4ec0a4815502be 0x5561a688848097 0x11741f3800d0869 0x29d425b866511ba) (w 0xdcc1bf88890dba 0x1d941a588e70776 0x55421b81a70eb6 0x16c2442c1a70eb6)) (q (w 0xda44374a778ae2 0x29ee1f3843494f3 0xed41b9845d0652 0x29f619784a48653) (w 0x29fe10882170bb5 0x1172540c24f0319 0x261a351c9b30d46 0xefc4584a83872e)))) (q (q (q (w 0x166448e89ef93de 0x1acc35485ad0b66 0x148c332866711ba 0x19742f2886e923b) (w 0x554458832908a2 0x12d453a83bf0dba 0x1d941a5891d096e 0xca63b581a70eb6)) (q (w 0x133c4408a791109 0x69c3ad834b0eca 0x16644f786a28bcb 0x1acc35485ad0ade) (w 0x148c332866711ba 0x1b7415589f88d47 0x91c35184b714ea 0x1d542e585890ea6))) (q (q (w 0x1dac2f287690652 0x1d844a2876f0ee2 0x27d2194c1a70eb6 0x1a8e4e085e5815a) (w 0xca43aac75f07ee 0x69c3ad876f128a 0xe0c4f643299146 0xca442e488587ee)) (q (w 0xdac0aa43298ede 0x133c440886f06d2 0x1a9248ec34b0eca 0x1a96458845d015a) (w 0x29d443689c90ad5 0x276436e87210af2 0xd9c04480a50156 0xd2c3b08a251382)))))) (q (q (q (q (q (w 0xc4c2d0895e9163 0x1d5c1de80471092 0x11742e184b106e6 0x24c435288b107ce) (w 0x19ac31b860711ba 0x25143b086710cca 0x1d4c0d3875b0696 0x12c425b46a58b12)) (q (w 0x1da43aa87610d4a 0xca43b7876b123a 0x228c0d3875b128a 0xeea194c76f10ba) (w 0x187a258c3d70686 0x16243b387530696 0x1a9622386dd0b0a 0x1dbc3b08a6b0651))) (q (q (w 0x1d561e789628653 0x1da6512855f14e5 0x239a43cc8790ce1 0x53425b495f8712) (w 0x246c39086bb0cce 0xf9c22e8051008e 0xdf4051875f1382 0xd2c473888d06e6)) (q (w 0x217419984370eca 0x1d84196833308b2 0x258e3b781a70eb6 0x298c5308a4b0ebd) (w 0x344e04885910a 0xeec442895f07ee 0xfcc51148858696 0x21724e4c765066e)))) (q (q (q (w 0x12dc33288dd110a 0x258c44486dd14ea 0xca44a287610eca 0x10dc3b781a70eb6) (w 0x159c35184d0910b 0xcdc4e483f30826 0x1d9444283cf07aa 0x69c3ad8329128a)) (q (w 0x25c43643d58ede 0x16cc29085588d47 0xf561ea88a28ab3 0x28940aa83f30ea9) (w 0x69c3ad885d0eca 0x258e1318248910b 0x25141ea88851141 0x265a194c76f0652))) (q (q (w 0x8ec2b443d5872e 0x22861a783bc910b 0x26da4cbc1c90a25 0x3404489499292) (w 0x3c4390834d1322 0xfdc21b846f01b2 0x121c37f84750726 0x1d7c4a281a70eb6)) (q (w 0x1d84194877108f6 0x27b60d78a109393 0x21224e4c9c91145 0x10241fd484987ae) (w 0x13b41b5886e93df 0xe7c1cc88e693f3 0x159445482ff0b7a 0xcb4199886f13b2))))) (q (q (q (q (w 0xbfe1a585bf0eca 0x148419b88490a8d 0xcac45885bd07e6 0x19ac31b86071262) (w 0x257c1df84bb0ce2 0x1bfc23a876505fe 0x1d84194875f08fa 0x24743b5876f0b86)) (q (w 0x16fc0d3875b128a 0x12cc43742ff9392 0xd9c1b487688657 0x15e4195832d12be) (w 0x24741a5876505fe 0x1d6c4e489450b7e 0xbfe3b789f5034e 0x1d6c17f84370d49))) (q (q (w 0x228c3b78761034e 0x26da17fc76f10ba 0x2524390432b877e 0x270404480a9001a) (w 0x10d2259c0d90696 0x14a422c833f0bca 0xdf444484b309a2 0x11ac23788670ede)) (q (w 0x1d941c983f7086e 0x251419484750ec2 0x69c3ad82ff1392 0x26742a442ff9146) (w 0x12ce1e584a9067f 0x11c43b84b1066d 0x1c82258c76507ea 0x280a2bcc14d13a6)))) (q (q (q (w 0x228a2f2c04700a2 0x21dc23583b310ae 0x12c36e87650962 0x53435d85e51272) (w 0x179409d89d30e42 0x121c37f894505fe 0x1dc423d875f08ea 0x69c3ad87610652)) (q (w 0xeec1a689e68963 0x1d6c3b082ff0bca 0x1a962588767034e 0x1d942c888570eb9) (w 0xcdc1fa846b0766 0x1d9435d83d107ae 0x251417f804b0dba 0x11ec3af81a70eb6))) (q (q (w 0xca423a87610ee2 0xece09d85788097 0x17941d9804b0d49 0x1d7c24386ff05fe) (w 0x1d84194877108f6 0x12c43b381a70eb6 0x1aec0b189e28097 0xece27c85488653)) (q (w 0x1b74390809b1399 0x170c3ab8161029e 0x1d6c3b082ff0096 0x12c17f8329034e) (w 0xafa025c9350ec2 0x8ec14241a791c2 0x121c0ac857c85ff 0xcfe19f84ba8653))))))))) (q (q (q (q (q (q (q (q (w 0xf5e1b581c10a0d 0x12c62ba85730a49 0x21a2bcc0df08bd 0x133c43745e5881e) (w 0x8240d684d08d4b 0x160c3c646bb83a6 0xece1d987848dff 0x1dea3adc34d0865)) (q (w 0xd3c1a687850b22 0x13cc3c247618776 0x24c42a484f709f2 0x1e3447d84bb0cd6) (w 0x1243a947658efe 0x1c04243878e8ecf 0x1af43c481670b7e 0x1c023b4c3c7078a))) (q (q (w 0x11ec23e878f05ee 0x229c1a586308ee3 0xa8443c84ba9093 0xe44202825690bb) (w 0x41408181b103c6 0x1d9c04d813683c7 0x58435e87230dbe 0x95e09d8163029e)) (q (w 0x1484291851d0f0d 0x219e2278432880b 0x107e1d7841f0975 0x1e32437c04f0ea5) (w 0xce448c48778542 0x228e2178435086e 0x24ca458c1d305a1 0x12ec3c2866b09f2)))) (q (q (q (w 0x27ac21a843706a2 0x6b449883b291c3 0x31c25d80190cd6 0x31e09d8437084e) (w 0x65c0df85e501a5 0x82c10481e90472 0x31c21980170016 0x4dc09d878911c2)) (q (w 0x62410d875310de 0x1e343c4877f0eea 0x4dc2df85c10b86 0x1e32063c05710de) (w 0x1e2c17085b10ae2 0x1df407a83f70ee6 0x34e06c83e708be 0x171c3c688e10f11))) (q (q (w 0x9cc0cd43b38276 0x734163856f044e 0x172c10582090592 0x2fc4c287730652) (w 0x62452782e70192 0x10dc3a983b30eea 0x237435480d3085e 0x19c433286670c6e)) (q (w 0x1e0c3bf84870972 0x15c43781370276 0x2fe063878f0e02 0x152427c83510f09) (w 0xa8418a86331262 0x1e2436f843305ce 0x5c426187750f1a 0x4ec05f85c90b8a))))) (q (q (q (q (w 0x1e3c380886f026e 0x162c3c540bf818e 0x121c4e3877d07ee 0x1e1421b84c30efe) (w 0x5c0d683e70866 0x8343a98209130a 0x1c04063878f017e 0x21bc09b813b01b2)) (q (w 0x8240d68630817f 0x2172063c20d0ea6 0x1b7c063878d088e 0x5a40b2877f0eea) (w 0x4dc09d80bf02d6 0x3c43be40bf90de 0x4c10440c78e02 0x626106875301a7))) (q (q (w 0x1de2139c0a9114d 0xc561b98377077a 0xca61de83d10711 0x11f424086210efd) (w 0xf4617085b28767 0x1d4c15f81c5040d 0xb6410680d90bc6 0x1dd40b387010ee6)) (q (w 0x21bc139813702e6 0x111c3c645e58d7a 0x1de2470c4bb10bb 0x111c25b87690ec2) (w 0x1b7c47083bf0f1a 0x4ec457877f02da 0x1af44378273026e 0x179607a85e50ce2)))) (q (q (q (w 0xd3421984091119 0xb242b648fb9322 0x1d4c3c582070d76 0x111c4e3858307ce) (w 0x1b7c09d80d90f1a 0x22bc3bf820d02da 0x3ec380877d0766 0x21bc139813702ce)) (q (w 0x1b7a2f2c5e50d7a 0x22bc3bf816d10ba 0x1af44378273026e 0x18dc320878c923b) (w 0xecc48e84b70ce2 0x59c380816d0dbe 0x1dfc0b987750bca 0x4dc09d86bd115e))) (q (q (w 0x1a52320c86f04e6 0x1d843bc876910ba 0x18d446988e1077e 0x3d43b982d90622) (w 0x5b436f86410efa 0x1dd42f281670e02 0x1af4457877f02e6 0x21bc13981370276)) (q (w 0x1de41e380be8bcb 0x21bc3c188a711f6 0x12a205fc12d0bca 0x1a543b9412d90f2) (w 0x6244e980f50e02 0x64a320c86f026e 0xa6414e807f0066 0x17a402c80b70166)))))) (q (q (q (q (q (w 0xdd42eb85cd0036 0xef43bc83c706f2 0x11841f683e906e6 0x2374320877d138e) (w 0x19c433285e70be6 0x1e043a18777096e 0x17940c4808901b2 0x2a43bd843f002a)) (q (w 0x2fc09b809b0dbe 0xa84096401b90de 0x1e3c2df878d0f12 0x10fc2f2818908f6) (w 0x26c36f80a90ef6 0x6c43780bf026e 0x1e2446984a88067 0x1e3c18885bf0c6a))) (q (q (w 0x1c043b9848705b2 0xcc3be89d301ea 0x1dec36f843f0036 0x4dc0c480a90136) (w 0x6e2f2886f017e 0xce243847b018d 0x16627d84fd0a49 0x5bc2eb807d0dbd)) (q (w 0x62410c81370326 0x101c12e80590a92 0x40c2d881e70062 0x1c0417088cb020a) (w 0x1ddc07a80f10ee6 0x36443787810e86 0x24c433885fb0f1a 0x12e433386a90cd6)))) (q (q (q (w 0xf2c2e1878f0066 0x6c3ba85c70f12 0x15740c640318bca 0x40c2d8807b04a2) (w 0xc5203ec2e10582 0x1dcc0e98787002e 0x82410381c500fa 0x83410982190ea6)) (q (w 0x178c2fd886f0f02 0x118433386a90ce2 0x364018877d08be 0xf2c25c866511ba) (w 0xcc2f285c70f12 0x6c3ba85c30f1e 0x1e2c1f5805880fb 0x1e142d8840305d2))) (q (q (w 0x148427d84f90962 0x1d0c3bb85470a92 0x13f44bb87870f02 0x24c43c6807d0a92) (w 0xdcc33386a90cd6 0xc43be845f08c2 0x12e433288dd01b2 0x17942e387890796)) (q (w 0x1dd42e1878f0066 0x543b240318036 0x4dc0c480a90026 0x21bc018870102d2) (w 0x171c3c483cb095e 0x6e00d87750bca 0xf2423484050a8d 0x23ec261877913d6))))) (q (q (q (q (w 0x21bc3c180a9026e 0x1e2410d85c10f1e 0x17243ba85e50b8a 0x24c415f81c5114e) (w 0x293c31686330b52 0x3c43b9870105b2 0x17043c780d901ea 0x17942e287890436)) (q (w 0x6c3bf85c90eea 0x1014164856a8063 0x16cc1b983e70ade 0x1aa4230845f0b62) (w 0x18b4317878b11ba 0x86c06c831111b6 0x3fc07d82e70766 0x1e242e0878f0f1a))) (q (q (w 0x17243ba85e50b8a 0xc43be801b0efe 0xafc4b487528063 0x293c16d862d0b52) (w 0x3bc09b87730026 0x21bc018870102d6 0x86c2e0878f01b2 0x1dd42f285c50f12)) (q (w 0x6e00d877f0b92 0x57c3ba85c90efd 0x26c36f403182ba 0x6c09d81370062) (w 0x4e200dc86f0bca 0x6e437801b04e6 0x18e2018c5df12ed 0x1762019c4470542)))) (q (q (q (w 0x16c202cc0e101c6 0x1f6171830f04b2 0x1fe16d88c1149d 0x6b427a85170415) (w 0x126c24c83368167 0xb3c13182d0817f 0x104c2048566818f 0x38e022820881c3)) (q (w 0xfe2078c4cf01c1 0x10444be412d8812 0x8244ad820a8313 0x84e116820883cf) (w 0x1c8a10cc1a109dd 0x237c22e42518036 0xe1212ec4b704b3 0x98e28f851b0732))) (q (q (w 0x66a139c9170759 0x8a43a942998f06 0xba600580648583 0xc5617d82f90531) (w 0xdd620184cf13c9 0x10ca1bcc5a50b59 0x80a1d9c1370022 0x3c10143e98342)) (q (w 0xac414c43eb840e 0x56437e43ed855e 0xd3402383b6880b 0x104e02383ba876f) (w 0x4c21944b1869a 0xcdc208846e8a4b 0x10d421783611312 0x17964f784328b4b))))))) (q (q (q (q (q (q (w 0x11cc238840b14d9 0x17a60ca81d88bcf 0x15b42b382670491 0x1a5649d83ba8c83) (w 0x15b23b0c8c50775 0x99c2b6476587ee 0x15b23b4c3f70ace 0x21761fb87690492)) (q (w 0xc610d8031149d 0x1e5a437c1ab0515 0x21e616982db059a 0x230616c81570621) (w 0xd344c884090865 0x236e1a584f4918b 0x1512470c345066d 0x29cc40f45cf8b9e))) (q (q (w 0x270248bc4df09c2 0x1d861a589790ec2 0x14fa48ec3730a25 0x4427a41f983f2) (w 0x29c1454933801e 0x82c164828c926b 0x146c1cc851e8593 0x147e1e485488733)) (q (w 0x9ce1e282730975 0x1b0249dc03700d9 0x25163d88727029a 0x12da4a4c38112f5) (w 0x14c428d495b890e 0x1b445589448a63 0x7e416749698276 0x66a0fcc3990a36)))) (q (q (q (w 0x8740cd497b904e 0x1e740cd497d8446 0x27260278136933b 0x7341f549cd8136) (w 0x2766399819b13a7 0x25c24f1c7330335 0xb9c0ab848113ba 0x27960e6819a93bb)) (q (w 0xa324f3c7b30335 0x22e24f7c1a90142 0x8224fac569081a 0x4da501c221009e) (w 0x13d2508ca470192 0xcec3d64a23899e 0x133c277433b8f6a 0x298613482ca9497))) (q (q (w 0x298e0df81bb0405 0xfe2535c16d1411 0x940674a6d8816 0x82c0e781e6804b) (w 0x29e6027813894eb 0x25b60e6896d059d 0x802530c26114c1 0x1f820ddc1bf0376)) (q (w 0x1c72100c3c70796 0x82a542c47b08fa 0x2745084a878352 0x202c22386ea9423) (w 0x2a2e130828c9513 0x176e2ed86790999 0xeb21d5c3770755 0x2a453c4a8d86ee))))) (q (q (q (q (w 0xce44dd865c94f3 0x6a414649bb88ba 0x2a460548136951f 0x2032549c47b138d) (w 0x2a16542870d090e 0x1ec2131c1d304c5 0x15bc3374a958b82 0xcb419784aa8cdf)) (q (w 0x24de5428936952f 0x24cc542c1ad0411 0x67e0cf80e29533 0x2a6e1ed83e1066d) (w 0x2762069c00d01a5 0x27660fa81950332 0x12e2298c1cf0a61 0x7645314a9d878a))) (q (q (w 0x8d44f14a9f832a 0xa40674aa18462 0x2a8e1bb872e8053 0xcda552c37708c1) (w 0x3cc23743e387c6 0x2aa60e78720954f 0x70c555c36b0a0d 0x2abe23d872e955b)) (q (w 0x2ac61b583611101 0x2402554caa913c5 0x6b40ea4ab386a2 0x241255ac569048a) (w 0x99c1368013050e 0x133c27a8199156a 0x13d40de8aa91566 0x99e5598881099e)))) (q (q (q (w 0x15ec2b482431209 0x13d40de853513c6 0x99c28d8ab31102 0x27641244535899e) (w 0x15a439081990356 0x6f4283832f09ca 0x664559888109ea 0x146c29a83990a7e)) (q (w 0x22042a584cf04ce 0x133c133851b1566 0xda61b4850684cf 0x13c05381a90031) (w 0x10f422086ec8a6b 0x1fac22386e88883 0x1c8622386da8af7 0x278a125c24b0509))) (q (q (w 0x1cea440c2fb05f2 0x160c39a89d984ce 0x6f41044aa98b0a 0x4f452e4ab38382) (w 0x13440d0819a94bb 0x340994ab589be 0x58c3984135826a 0x1de2455c8ab0d72)) (q (w 0xa6255bc789078a 0x62255cc22f0466 0x10a40964189889a 0xfb615583ec825b) (w 0x15ea455c8ab1289 0x26c53544418882 0x25160568a8e8af7 0x194a4fec60513f9)))))) (q (q (q (q (q (w 0x4944b44653864a 0x29ae0068a3892d3 0x2772019c1610065 0x7bc29e49dd8436) (w 0x1034272856883df 0x2a3e0d489f28a7b 0x12da55dc0fb0271 0xf1c36b4abd91a6)) (q (w 0xa940cd4abf8fce 0xddc3444ac18552 0x2b161ca83849587 0xa2a563c4e3143d) (w 0x1aa44b84ac9801a 0x143a566c6671597 0x19ec2834acf8a46 0xce44914ad189de))) (q (q (w 0x2740994ad389ee 0x13fe29784fe95ab 0x1f5a297c1a91269 0x22ba49ac6cb0792) (w 0xe6429f48af8092 0x20ac0cd4ad78a36 0x2b6e1bb846295b3 0x16c256ec3770a25)) (q (w 0xa1a51aca3511ca 0x91c4fa4adf814a 0x2b8e24d898e95c3 0x66a560c4df1581) (w 0x9040cd4ae589be 0x228602988a095cf 0x2a722b3c3f70acd 0x3cc2384acd959a)))) (q (q (q (w 0xb3c1798ae695d3 0x1141054aeb85a2 0x10d41b0898695db 0xd442794987885e) (w 0x3c5644aef89a2 0x2bc62e287309593 0x2bce56b81f50a35 0x2b9a57ac1ab0509)) (q (w 0x2bde143828b034a 0x19be22f866f0b61 0x2b9257cc0ab10dd 0x2bda531ca6114c6) (w 0x13bc27a81c3002a 0x2b9429e4af7834a 0x36c3864afb8552 0x2bfe094886515fb))) (q (q (w 0x2c063eb83770ff9 0x269a57ec0e715f9 0x71410149a786ee 0x25c04686e89607) (w 0x37c07386fc960b 0x1b7c047877a960f 0x2a343bc408f960a 0x5243654b098f0e)) (q (w 0x203c0cd4b0b828a 0x16961fb85a4961b 0xd8e1b1836b108d 0xd7e1af8367108d) (w 0x25d41b18a830725 0xc3a1b3c3f708de 0x2bca587c293028e 0x72a28dc51b0a9e))))) (q (q (q (q (w 0xbe15d82bd005e 0x47c08d80370945 0x15dc30e86988a9f 0x22da30ec253047e) (w 0x6fc11b49d593aa 0x1bc40a3873495e7 0xb2c13e82029623 0xb9c2408a3484fb)) (q (w 0x28d6123856a8903 0x11824cac1991329 0x7d40344b13834e 0x146c1f541fb83f6) (w 0x2734396451b83a6 0x584374813b029e 0x4d60778134962b 0x1c2a34cca7f0d31))) (q (q (w 0x53c0ad872d026a 0x2c661898b178276 0x215258dcb150eb9 0x120c3214b1d89ce) (w 0x15bc4424b1f890a 0x76c0e28ad6910b 0x1ba2017c02f0576 0x23cc150886f0142)) (q (w 0xc1c3f888b7051e 0xa120edc7f9163a 0xbc0d5823b13ea 0x1fcc3f884c90eba) (w 0x2c7426586790c2e 0x17142d5862d0b52 0x76c3ae402f8f2e 0x229c3cb82db005e)))) (q (q (q (w 0xbe3fc85830fee 0xbc0edcae113f5 0x1fe445385830fee 0x276a017c5ab0992) (w 0x90c44f44cb888a 0x13d400882088c2f 0x231c0d585530cf3 0x13243ae85cb114e)) (q (w 0xc1c2d58b1d0fe2 0x76c3fb402f805e 0x276e3fc88a70b06 0x1fc426481ab0cf1) (w 0x2b5e3ae8679963a 0xbe017820d114e 0x15c62b885750bb5 0x15d656885e90405))) (q (q (w 0xc3c1478af511e5 0x2bda2edc307162a 0x17a60d58ad1032a 0x862479c0d310dd) (w 0x7042ba42198a06 0x229c46381ab15a2 0x142458e87f10992 0x229a017c75d005e)) (q (w 0x1fc426487ef0bd2 0xbe3ae802f163a 0x132446385530cf1 0x229c3ae8b1d0fe2) (w 0x70c479402f805e 0x231c0d58ad10382 0x1fc42bac4c90a07 0x229c3ae85bf163a)))))))) (q (q (q (q (q (q (q (w 0x2b42017c02f0ff6 0x12d22f4c4ef1566 0x6ac3ae437986f2 0x2b440e08ad68cf3) (w 0x171c3f884c909de 0x2c7401787ad114e 0x229c58e87f10cf2 0x19e62818854805f)) (q (w 0x6b42774ad78a82 0x71c2b9869c95ef 0xe342d788bb0a8a 0x1acc35489310a1e) (w 0x2754316862f0c66 0xe3629182db116e 0x173a2b9cad7114d 0x1d722e7c5a10b3a))) (q (q (w 0x13436345738ae6 0x21e4079870a8d3b 0x160c3fc487985ce 0x133c42a48bb8fee) (w 0x2c563f98ad79176 0x15ca58ec28f13f5 0x2c7458c4b15962a 0x2c7602389389633)) (q (w 0x22dc2d7859d0ff1 0x1a5c34686370d52 0x2c8629182db12ee 0x234c2a4859f0975) (w 0x2c8e31986351262 0xc4c2d085a3067d 0x1fac3fc8b1b1646 0xcfe59087fb0b82)))) (q (q (q (w 0xb6c29185cf0719 0x1fb43e187f9071b 0x79a2e7c02f0e8e 0x1f4c590c1ab009a) (w 0x1d741e586c7078a 0x1fec2e087eb114e 0x14243cb833f0b9e 0x1aa450b830c867f)) (q (w 0x173e34b868d0c6e 0x16842d788d90619 0xb4c2e785450b32 0x7143fc88a71132) (w 0x135401785230a1e 0x2c8c58c45cf8a12 0x229c3f58b170ff2 0x23660e2891c8d1b))) (q (q (w 0x6ac026820b0772 0xf2c3e986c70eba 0x229c34683bf078a 0x173c3fd85c10fd6) (w 0x142426a84d1067e 0x1eb401786b3162a 0x28ec0c9433f8ae6 0xe3c17182e50fd2)) (q (w 0x91c2d685af10f2 0x1e5c2cc84fd09f6 0x148c4bb838d0a8a 0xbc3a387ed0f86) (w 0x1f4c58e86c68327 0x169c1df83c50796 0x1fec2e087eb1636 0x13443fc88a70326))))) (q (q (q (q (w 0x1a9c58a850909aa 0x1eb42b9833f0d16 0xb8e0d680e28327 0x229a19fc1c507d5) (w 0xb8c268438d8cf2 0x1b1c58a8509071a 0x64c106821b0eba 0x12e20c9c5410f5a)) (q (w 0x1a743e9438d88f6 0x1a2c4bb83c50796 0x8240e2850f0d66 0xe3e291802f0406) (w 0x88c10e86170509 0x2b5c3f9838f0636 0x160c0d585030fee 0x1fac2a088a710aa))) (q (q (w 0x1fe42e187fb0b92 0x2b4c1d7438f8326 0x14c3e983c5145e 0x1a0c359864f0d16) (w 0xec3f985230a1e 0x80c1048ad7038a 0xbc45381ab0a06 0x1fec2e487eb0a82)) (q (w 0xe3c10681930b86 0xcda0c9c75d10aa 0x77c49980b30692 0x15bc2d8847b0fd2) (w 0xaec11d840d0ad2 0x1fbc4888519038a 0x1eb416d85c50fd6 0x1fd42df87fb0b8e)))) (q (q (q (w 0x152c57b41df8326 0x77e0c987f503be 0x6b41a4c05303cd 0x6ac14782fe871f) (w 0x13ee0d4820885ff 0x1aa40ef44fd80a6 0x133c316862f0b52 0x13ee56484fa83bf)) (q (w 0x1506308859b0b61 0x77c44f82430bb5 0x17143f585310432 0x215445385c70f5a) (w 0x1e5c3fc85830fee 0x1fd42df8ad713b6 0x168c55e41df8326 0x8662d8852b0d5e))) (q (q (w 0x77e3f981df0eb9 0xe3e284838f10a9 0xec39680590251 0x1d1c3e181e7009e) (w 0x1eb42e287eb1636 0x21540d587970b8e 0x2c7c0c987f5114e 0x1f0c1c787d30996)) (q (w 0x171c3d68b1b0fda 0x17143f587f90a12 0x64c3fa85bf0ff6 0x18b442f81df0eba) (w 0x1aa42a0863511a6 0x1fe458d83110c5e 0x16fc3fd85c70f5a 0x64c3fa85c50fd6)))))) (q (q (q (q (q (w 0xb4446c8470871f 0x1c2c1c7824701e6 0x11d423d84870fd2 0x18bc35986a90a82) (w 0x1fec01783110c5a 0x1fac58d88a70b7e 0x1fdc2e387ad0b8a 0x64c3fa87f90b06)) (q (w 0x166c31c402f83be 0x230a10cc2190b3a 0x26544f7872d0476 0xa3c0e281d91406) (w 0x229c0d588f30406 0x8340ef850910aa 0x1fec2e387ad005e 0x1fd42e287eb0b7e))) (q (q (w 0xe3e3ae87970326 0x227c10480111241 0x7ac17781d7035a 0x91c07982cd05a2) (w 0x121c3f4870b071e 0xbc106821908f6 0x16fc3fd81df0a12 0x1fac58d8855114e)) (q (w 0x1fdc2e387ad0b8a 0x64c3fa87f90b06 0x49c22089a2805f 0x6bc4a880890142) (w 0x364077847b0e5a 0x91c43c82cd0fd2 0xb6c17387970e16 0x2c6c3fb802f05a6)))) (q (q (q (w 0x1fe445388550b06 0x171c3f587fb0f5a 0x64c3fa85c50b7e 0x64e10d851e805f) (w 0x75e2b6840d07f1 0x77e354891b0cdd 0xe321c7c03b0411 0xd6431d438d8796)) (q (w 0xe44015840700de 0x49c25b84b90b62 0x1a9c08281030252 0x16a42fc85e111a6) (w 0x36c24382bd0c4e 0x11ec429402b85c2 0x196c22a410581ce 0x11f42bc43919452))) (q (q (w 0xc3c13b82bc880f 0x103604985cc84ef 0x77a220c08f0e59 0xa1a243c47b01ce) (w 0x23b4243428793ea 0xddc4bf448781ce 0x7a40fa851c8a63 0x15b603d861c8a83)) (q (w 0x2a021eec3dd07c5 0x1de15f82bb00ee 0x1a215dc08910d9 0x70c5074069806a) (w 0x15ce2d0854487c7 0x173e2c3858d1085 0x176e422847b1015 0x12a2fcc0530411))))) (q (q (q (q (w 0x14c54246118412 0x12dc21189e88c2f 0x10844d04423938e 0x16c2211c423083a) (w 0x74c576461d88f6 0x18ee029820a8c73 0x80436283c50da1 0x16542c887848403)) (q (w 0x257443b86de8b23 0x257414b86e28cdf 0x23c04886da852f 0x8d40cd40918836) (w 0x11ec36442358462 0x2abc39f46798dae 0x108e07384228d1b 0x1a763ea80df0e11))) (q (q (w 0x1c6a0d2c1a50495 0x1512125c7010b12 0x8c403445459262 0x8c601a812080d3) (w 0x472357c0e70ee5 0x20406646c9806e 0x108e23d84228da3 0x294a3a3c5830fc5)) (q (w 0x17ac04c475d855a 0x189431682768f2f 0x2b7a13bc5ff10be 0x3b23f1c2a70486) (w 0x1e603c85d30bea 0x3b60ad81630d6d 0x20da2e7c5cf1175 0x91416645d388f6)))) (q (q (q (w 0x26c021812e8beb 0x1f7c29187e08fd7 0x1fbe04180d68fdb 0x16443f885930ef5) (w 0x1cf42c287348b23 0x1fc60ad87088ef7 0x1d3c41187cd0d3d 0xc0c0fb811c8d3f)) (q (w 0xc0e0a1870483ef 0x66a3a7c47d08a9 0x163c39147f383d2 0x162c3c247f78e76) (w 0x162456c47fb8b1e 0x208e15782b107da 0x21de40585890ef9 0x21e60a1814d0d6d))) (q (q (w 0x227e3d388650e7d 0x22ee3c785891089 0x101643c84050d71 0x1e9243cc1431379) (w 0x1f92461c7730b12 0x52437148d98b0e 0x58436d491d829e 0x162441f495d829e)) (q (w 0x111c3f249a18f12 0x39c3d249a38dce 0x20040cd49db9016 0x27be22387a493d3) (w 0xf1c36a84470d69 0x27d625b84b91346 0x280e37d84471089 0x2afa4f7c9ef0dc1))))))) (q (q (q (q (q (q (w 0x283e25d84b708f6 0x283c4fa847b1405 0x268c1e2886a9407 0x21ae25784b70972) (w 0x268e0a6815f0db5 0x268c35c81490d69 0x1f4e46c87d29347 0x1fa640585870fd1)) (q (w 0x1c2e38d85870e15 0x16ca44ec89d0fe9 0x21246cc7e70fda 0x46e08d8121082e) (w 0x5fe0bf822f063d 0x8be17d82f913d1 0xa2a20bc00d12a1 0x3844fe49839306))) (q (q (w 0xccc20a8386941f 0x227c40648b99172 0x5fe17d817e913f 0x28ee3d380e71019) (w 0x12ec25486690c45 0x294e4fc84328cd3 0x2bea542c33308b1 0x16144194aaf854a)) (q (w 0x161436a48338b06 0x199425d86690c46 0x162c421462390be 0x2114015871a8b17) (w 0x1e943e787511052 0x19a62c1883c8057 0x245e1a5891714a5 0x2b421b4c3690775)))) (q (q (q (w 0x139c48b4a538026 0x6960cb81a4922f 0x20d253dc33914f5 0x13b22c5c8330b16) (w 0x19a441f44ed89c2 0x20ce2c2881e8cd3 0x1f9241ac583107d 0xd2c21947478e8e)) (q (w 0x10d41b08458957b 0xd2c4464ad3885e 0x2bb61a28a1295af 0x7460e884d115c1) (w 0x10bc068840f04c9 0xaa068c0a515be 0x1c32015c71b0286 0xc7a132c9bd10da))) (q (q (w 0x1cb256fc2ed02f6 0x25c4403472d8b1a 0x14e41cf81fa95ef 0x29c50441fb8a76) (w 0x10c05581368a73 0x28262c288388a77 0x1c4a57dc56509e1 0x264445c4b158b0a)) (q (w 0xd9a2b3c3f70ace 0x9d4048436789c2 0x22e640f897c8123 0x15c226cc4d909fd) (w 0x5bc467418f831e 0x63e26e818e82df 0xeb227fc2db13a9 0x442f24571878e))))) (q (q (q (q (w 0x161c36a45e594d6 0x28e455d46c78d8e 0x2ac5648136919f 0x3de07b846e93ab) (w 0x2c3255dc0a712c9 0x4f44de4b1785f2 0x1c4c06f88029633 0x1a3e0ce868e9637)) (q (w 0x284a591c1ab15a1 0x263c4f54a138672 0x294a336c3f70cda 0x29cc46d8917037a) (w 0xb8406d82bc837b 0x2ab457d828c922f 0x29ac53481af06a2 0x275605589d5026e))) (q (q (w 0x28c2299c533066d 0x181c15d4a53886e 0x2bee33989fc8577 0x11f454e88df1549) (w 0x2a92593c0df164b 0x5342544b2981be 0xc5c0e88aae8953 0x162c2e1824713f6)) (q (w 0x23cc120897c83a3 0x9f2557c1ab050a 0xc6c18b8ac1039a 0x74428184df155e) (w 0x2b620e8c04b0b8e 0x87412188b90b0a 0x162c42a89450446 0x13ec025427d8096)))) (q (q (q (w 0x2b42e7427d84fa 0x21bc26f897d0486 0x6ac281828511e6 0x9f613e85c70096) (w 0x16143bd88651005 0x10cc1fb84370c46 0x34c4f9885514d6 0x13c4d180110076)) (q (w 0x6a410480451136 0x171c0e8804b0636 0x215227dc27d0556 0x134408d80fd0ace) (w 0x1cf40e781ed0056 0x13c11d84fb15b2 0x82410189f3051a 0x12c2e181a901a6))) (q (q (w 0xc7418d82a503a2 0x9f418b82a90556 0x46e2c3802e8057 0x34c14685650832) (w 0x80c56081cf09aa 0xac591831b0356 0x171c13e82a90096 0x80450a892283a3)) (q (w 0x1a2c02280530022 0x20e4291850f0d66 0x73c0e88845107e 0x80c2648ac1038a) (w 0xac0d58b230412 0xc6c02585c70b86 0x21d4015c27d0552 0x159420c41d18b92)))))) (q (q (q (q (w 0x135430580ad051a 0x6ac5918203039e 0xaa40158b0d03a2 0x12c13e82a50636) (w 0x1c9a015c5c70b92 0x1b020e8c91d12ba 0x58437041ed82be 0x1244e5427d8f22)) (q (w 0x7b60f686e2854b 0x10dc21e842f005d 0xaae18187268553 0x2641ff80af15a5) (w 0xc32b85ed07de 0x181c43680750bb2 0x12dc4e3867107ce 0x1522181c0e7095e))) (q (q (w 0x1bf218bc3130b42 0xaae155815b029e 0xc6e3d5814f0e55 0x1cd218ec49708dd) (w 0x16141ffc7b5029e 0x159e16c803289f7 0x12a2d0c16515a9 0x16144014623840e)) (q (w 0x22e616d82188e6b 0xaec338497d88f6 0x80a15dc4b70606 0x1eaa181c227033a) (w 0x22e441b433b8676 0x226c4e5c5850f6a 0x28542e98802942b 0x58435a45d38b0a)))) (w 0x19cc2514a1582c6 0x1c140ac86c0955f 0x53c3d940ed81da 0x1598e66))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(13,12215115830),(18,7969898751338826875028),(20,65289410570967669760229521),(21,1581239),(23,1753174),(24,309519165923712737481087778833),(25,4464548965583463874585),(37,174),(42,932356186829086879),(44,15089733922307694649371),(52,72845455256526777952116878),(59,52174511276858908223245567086349860904),(60,205517995937372218446829543434),(62,114859759342597481028821024),(63,37781330205425513064038426),(71,963870386016215063),(72,711652309847171095),(89,8671010157771131052174),(95,1026944424931295389),(99,102816485294234),(104,65289927187904618030137497),(105,11812593815),(112,133605831155925),(113,96768768655505),(118,864776900026572833),(120,1094503917571219669),(123,8117553796211801309340),(130,309514329630138465305336471574),(140,14832607381),(141,1753209),(150,119861331779735),(154,102815075917981),(170,118761685909711),(172,1031429878388105249),(183,968380033428299918),(191,869295894763380881),(196,8412728729038447386839),(198,282280554095039643588122443794),(199,37783396502000237560561704),(201,13577312602188029632529),(207,96768768680081),(210,8929264565456276480169),(211,1562782060006162458),(221,833262149740863630),(222,1080990919330291919),(229,1342130966025822218),(232,864778000075071521),(235,1094498968896454834),(237,1135040711928275127),(239,1032515441575152628765896966170),(241,212523165492200682788326650029407069528578917757329434),(242,62871706699349633019265160),(243,1053944579131490446),(246,7084234350619175419937),(247,1080994218401956011),(251,41875144472763757057525538908229812372),(252,76171182131347188388020378),(253,76171182140358783877128334),(256,1080977169931051089),(265,1085463728604979342),(268,37783396411922745173442592),(279,8043649714780571410522),(280,66497856833787026402918545),(282,1085492866602901649),(287,11289920813158069854226),(293,12215091228),(296,12214255646),(299,819708462857895969),(300,1589821252104241226),(302,29319845736440270149992480),(303,128150416794022560659816468),(305,8670987648019868377263),(306,86446239585456102966550550),(307,1094503917570736158),(313,34155733468823776722681870),(315,86742825904327642453377050),(318,7084387477404552478753),(323,9298253512116161364118),(331,105563317280823),(332,819754099772031030),(337,36269877760486248263516184),(338,788217356233130129),(340,945838393240854617),(341,864778000343506977),(349,160892514518263157080669472403054007745395630876647434),(352,869294795520090166),(356,56524034363536096271450254),(369,127005405601937),(372,7674741838959682371724),(383,1040432130981044275),(385,1085468127255675049),(394,7121294492848293650486),(395,911220587444230069240163860512),(397,7600923336364719194145),(398,1139531116342124698),(404,70730204169238078947467406),(405,63169953139549035506647062),(413,8486466157489234174016),(414,827042477460455760500823244872),(415,11812593707),(416,1139545412208287850),(420,1053956124741853350),(431,1094495120404390089),(433,1094502817254269129),(435,1094502817254269082),(436,8855486607906504507534),(442,76171292834334579537576138),(444,7708187196958688130282974519984208),(451,8634067138824709456076),(454,106390084321065885076029457),(455,96768768655375),(456,2170445636063934371261629612638225),(457,133605361385687),(460,129207784546474),(469,12322906976431257542726),(473,972895727750733974),(475,968388282987135121),(486,133605763907758),(488,14020088505352482938909),(490,1026942225236975816),(491,131957033476273),(494,1085492868750647441),(497,1040455771153162409),(498,72543814295617704243101838),(500,1040428282691272873),(501,11812593834),(502,869296444452053046),(503,12470512451469814947858),(511,8486367051903113371681),(513,1094504467595583690),(514,711654512695975969),(515,12765583798204147130397),(518,117570471175457090184601610),(521,114363102445713),(523,1094477526070509711),(524,127008023134391),(527,871610736541905742518072639502),(529,37782510941182860168790047),(544,7896026205551489368087),(553,1026944424662892697),(554,104576031414278396255133725),(576,37783211917454912755327005),(579,8458542304514273450104985848602655),(584,8412710713539419504797),(586,1026942225773822109),(595,1135030266232520860),(596,12987016787981636984849),(600,118211460325521),(601,34155991763778151360233489),(613,12987052816778052313120),(614,194621209362531),(616,15705358563),(617,16242229475),(618,16242262243),(619,3579064710499651502097),(620,297137347494716228791800496162),(626,138554908508340),(630,127008962789574),(637,8486367051904388440097),(638,113811735838895),(639,37782916774043986778587184),(641,1080990919330029743),(643,131957033337000),(653,1135036313881764015),(655,13577312602188029493265),(658,118761685827751),(660,1139544311555875029),(661,37783211921949166198521888),(662,1139543212648317098),(663,101167352111263),(664,104576031414278396255363103),(665,69823878770938177635631308),(666,891813343278653576),(667,129758143275051),(668,100616052662417),(669,968374535937319057),(670,1135040711928217778),(671,1135039063399170220),(672,129206173704365),(674,1914091971288039472),(678,7674566194725924225164),(679,41875225666782005104206695762565955729),(684,940907276197746886020248076348),(689,12885614656),(691,36573585126059735993524249),(694,36272091640008665855344691),(696,12322861933837510909966),(697,13577348635934797013040),(698,1080990916444282979),(699,13724918087124272185396),(700,12765561280206010277917),(701,10671562897),(702,37783211944482009621430304),(703,134706416484532),(704,12282306713),(709,1982694),(712,15436791990),(715,15053083658781287170102),(720,824246153520562329),(722,8966144560948835467414),(723,1020099166546597742856454406176),(724,3383611),(730,15436791929),(742,1751936541212688394),(743,1982678),(744,1769950939722170378),(745,623991301078104709255226204192),(746,14315123789751604543522),(747,1823994135250616330),(748,1842008533760098314),(749,1135026960918650973),(750,2892063),(751,3023169),(752,3514655),(753,3547451),(754,1089990971020722319),(755,8412701700842472407194),(756,8855477611151066710158),(760,3449113),(761,3547417),(762,1094478076094881946),(763,3416349),(764,113811266068646),(765,3547421),(766,1026937277300465809),(770,16309330130),(771,3547423),(772,262473513392650549699564290058),(773,15034138720),(774,3187043),(775,3219811),(776,11812520078),(777,127008090284191),(779,127007485984943),(780,3186995),(782,14020088509750865256508),(783,972895730301067417),(784,123707272953910),(785,11812552846),(786,3416379),(788,3121467),(789,127008023134358),(792,1884342),(795,3547457),(796,1058448728514674833),(797,113811198918822),(798,1040451374918820039),(799,1950094376806318112),(800,1094498968359354550),(801,15052993570294320398402),(803,13023964301730452537376),(804,3023183),(806,3481935),(807,3514703),(809,282280555275775397087943393298),(810,1040450275608436886),(812,37782916774058281973399612),(813,2842911),(815,3514715),(817,109411771653769707727052827),(820,16242311280),(822,8966176091094701007063),(823,100065759207481),(825,133605831188693),(826,24181431311140196295327758),(828,9298140877039728304144),(829,127008761258150),(830,34156139382775536758947882),(831,3416427),(832,34155069322960886986653713),(835,127008761258167),(836,4612172457219889520669),(838,9298140884736309698590),(839,8670811988390934077609),(840,127005942538390),(841,32342381650910976496189482),(842,8634058125027915120782),(844,112736502093620529255030818),(845,73450951463264434129682638),(846,8043708243427744768027),(847,594245071879327059109264850984),(848,104576695564619044209549341),(849,86441553801713007995387935),(850,73451099037217024275710150),(852,3416445),(853,100615380738099),(855,6863008500583537827867),(857,3383659),(861,8375664079363223412878),(867,14362476560),(868,66498483964537087903039633),(872,55617266144289887205113992),(895,12214755382),(901,14362574876),(912,5829855740962542395422),(918,117658348314654),(922,126458467917914),(928,118211594469399),(931,16242032718),(935,104576031436796394391986205),(938,1085492868750647503),(941,118761685901462),(942,65288746528717261354746001),(944,8523422700980246069390),(945,118761685852310),(946,1094498968963571890),(947,819742553087795254),(948,1094498968963571893),(952,57128644878783260614418486),(957,15436333086),(971,14462634693044667080722),(1001,14362984526),(1009,1094492919233421465),(1012,14631485530),(1013,720663361889706129),(1014,8855491110951476633678),(1015,65289853400915678606860424),(1016,7600761173241754034209),(1017,1026919682966642856),(1019,133053122068510),(1021,15436529779),(1028,1058470721632542810),(1041,106115288629401),(1046,1135006073687965820),(1049,15436914809),(1050,16107069552),(1059,1094495120471548102),(1060,13893165238),(1061,12322934001327489499206),(1062,100954161383896490955063366),(1063,16108011632),(1064,125359158403281),(1065,29319845686869884500394006),(1066,1884374),(1067,1026938926232289433),(1068,126458870571104),(1069,1932094823784398874),(1070,8966135553749580988598),(1071,3383583),(1072,2629919),(1073,1445673074652561430),(1074,10551947470165694996494),(1075,1013428126947156118),(1076,1292568831210160160),(1077,106394327491067840591265824),(1078,10551947470165694996502),(1079,1040432681274695830),(1080,126454038732824),(1081,128655075254378),(1082,15436873824),(1083,14631223386),(1084,10551974491763392094230),(1085,1292568830941724704),(1086,8264979067335235330075),(1087,1094495670428688586),(1088,7121294485151041167390),(1089,118761685827727),(1090,133605830336563),(1091,86441775180659589822799886),(1092,1026940026482163865),(1093,1026940026280878283),(1094,8412692695292820635790),(1095,1058448728514674830),(1096,1414228699687387195),(1097,126456723087424),(1098,1508768004556062768),(1099,101167352111254),(1100,1094478076094898346),(1101,15436562490),(1102,16107880560),(1103,708177872841491411418101317646),(1104,127007486197935),(1105,532377691032703401500782886926),(1106,1491031),(1107,1753270),(1108,1040440377856114857),(1109,1008911880251637793),(1110,127558852591791),(1111,1013406134097330321),(1112,1058448728716075162),(1113,968374535870169230),(1114,1094498968695120022),(1115,11806479192865622130736),(1116,37783396411922745173434400),(1117,16912924796),(1118,8412710711340798976150),(1119,102266998014131),(1120,11806208973588706598929),(1121,12483739706),(1122,118211795869846),(1123,1044962122311065775),(1124,19647258394216945615552526),(1125,37782916796570231252451357),(1126,1139513522008596634),(1127,65894390214807172129456278),(1128,55314591967526261657600136),(1129,3514721),(1130,96718677800186443045756969),(1131,1292586425543950368),(1132,940910601039015841510602686524),(1133,1040455773166624934),(1134,3383643),(1135,2892123),(1136,8523422700980582056135),(1137,2580767),(1138,3121499),(1139,1040449725382910154),(1140,990912328437964954),(1141,1026944424327389391),(1142,1414228693312036890),(1143,16913186940),(1144,13825917006),(1145,1040432681274704047),(1146,138550679928919),(1147,1040432131183337622),(1148,1139536064883155144),(1149,1026938926433222798),(1150,14315123807345938333762),(1151,14362820666),(1152,14362591262),(1153,123709622239385),(1154,12215107614),(1155,1062978718233223343),(1156,16241918016),(1157,12886392896),(1158,15033876576),(1159,133055269830720),(1160,1094504467595583658),(1161,1040432131049119886),(1162,3383631),(1163,11585118260681968443421),(1164,29319698112943135964528654),(1165,3416411),(1166,864774697848676383),(1167,24181431293125797785845777),(1168,1085494517078286505),(1169,1044962120432017583),(1170,1040432130981970062),(1171,1134992872366907451),(1172,8486340029205837258813),(1173,4237577169922119083631047376055497164277121058),(1174,19647110820264355939139598),(1175,8486340030308973068315),(1176,3481969),(1177,15503999119),(1178,8265069165717538734161),(1179,1135030266030686301),(1180,127007553347726),(1181,62871706577752443885592712),(1182,968361341596418201),(1183,105565532897453),(1184,1053962723422486682),(1185,109411734719749163661615131),(1186,118209782366383),(1187,65289669010057027776749704),(1188,1058469622188712090),(1189,102816753819802),(1190,1445688469694595098),(1191,19647258443769736931311642),(1192,1094477526070509718),(1193,247607957051759260403119570954),(1194,6899798441129872670736),(1195,1134993975368638494),(1196,114363102060686),(1197,12987070831177165439005),(1198,711652310518341665),(1199,70730683825120790760251596),(1200,990912328639144095),(1201,103916332564659),(1202,113810192195734),(1203,1058466322848465038),(1204,554660008826812758685718421535),(1205,3481963),(1206,842269349196808334),(1207,96218677321870),(1208,14020088508102268911676),(1209,114363102445735),(1210,1094495120404332698),(1211,13577366650333239574576),(1212,1040449725315760270),(1213,1089970077414260850),(1214,37783396411922195417620512),(1215,12765561280205473407007),(1216,7084252354570109820987),(1217,968389380955103382),(1218,14430126247),(1219,8412710711340798935190),(1220,120410617782426),(1221,8855301946026721869968),(1222,1013428127954157718),(1223,1026944424662982860),(1224,118211594543254),(1225,309519165923766794971811274812),(1226,105565532823704),(1227,13355924648406880313355),(1228,1026944424931451080),(1229,1094477526070542490),(1230,837768498281513018),(1231,1094495120471548054),(1232,16107618416),(1233,711652313672720417),(1234,1094498968359362743),(1235,264946977058585753522872246294),(1236,309504657042854804172140847118),(1237,127007620407462),(1238,1292566082363932698),(1239,11806479192865420607517),(1240,1094477526137757862),(1241,13356005721448725102666),(1242,32342381650910976496230442),(1243,29319698112917294823981078),(1244,29319698112917294823981070),(1245,60147454136610015368790030),(1246,10551803340134145040406),(1247,936845490254913676),(1248,1040449725517127830),(1249,12765709902292852490266),(1250,1562802403186245664),(1251,29319845736440270149648410),(1252,96218006151318),(1253,623991300118554212918572310560),(1254,96218006151321),(1255,13577348635934797078569),(1256,1099011914909311159),(1257,102816149790893),(1258,73451099019193826652979359),(1259,29319698112943136233275424),(1260,1058472916629209118),(1261,981886981401468955),(1262,309519165923762277076787503121),(1263,1873550777474809888),(1264,9298240006267967611082),(1265,810742502202261534),(1266,8412557569709665771688),(1267,864790096045736000),(1268,981883686357368922),(1269,14497276114),(1270,127008761307319),(1271,837753100084912186),(1272,127558852591799),(1273,1089973376687325334),(1274,106393072869272050417238048),(1275,13356171447),(1276,8855477612254001307846),(1277,133603213639863),(1278,1135040711928479954),(1279,76171292811814382176207058),(1280,1562802403186180128),(1281,871585957584286619850033029152),(1282,824256049930616982),(1283,1855536378965327952),(1284,15704342631),(1285,1441253589946597408),(1286,29319845686895725909377038),(1287,1135040711928520914),(1288,64987511270063823201181838),(1289,118761684787223),(1290,684626314707607585),(1291,14020088512500382269497),(1292,240188175867049786649616834577),(1293,1013428124329910414),(1294,123709488275666),(1295,8707921672962785788108),(1296,869297544366366874),(1297,1094503917571063974),(1298,1040450275608510671),(1299,73148867577809767354663110),(1300,10551893412126692425745),(1301,109413689344150),(1302,1878069771875745852),(1303,111225787599529900205940815),(1304,118761685434451),(1305,34155991687204313848217632),(1306,1099011913835569335),(1307,544757697290793403921059741836),(1308,118211594076303),(1309,9298140900131283918875),(1310,127008090284215),(1311,936836693155217457),(1312,12765628834750780817487),(1313,12766097217358431739983),(1314,11806479192865622130720),(1315,972895731106177177),(1316,1139536064882999453),(1317,1094503917638443174),(1318,2744641),(1319,11806479192865622065184),(1320,11806353092076122865689),(1321,118207567044691),(1322,118761684885575),(1323,8377170021389043374715695199281226),(1324,1085494518957662409),(1325,7160225445169943149278860122120266),(1326,10551785325185745502233),(1327,127005942538393),(1328,102816753819818),(1329,8375664084311025746090),(1330,127008761233591),(1331,127005942538418),(1332,127008090284182),(1333,14430126223),(1334,121510666354899),(1335,1094478076094898330),(1336,53199119357155448965939336),(1337,1044962122311327951),(1338,837765749569536142),(1339,14020088512500852293692),(1340,118209245339802),(1341,118207566995527),(1342,8265136760399987286172),(1343,123616834470152191827386402),(1344,282280554205729115229634494482),(1345,1026942225639629000),(1346,1008925627301560472),(1347,100617059385486),(1348,981868288160776281),(1349,833266548525547670),(1350,12322906976431257542670),(1351,1089973376687399062),(1352,118208238706830),(1353,37782510941183411468107802),(1354,139101106602048),(1355,1135028616763613340),(1356,127008761053359),(1357,1026944424327389329),(1358,12987016787981905813536),(1359,1053944579802652841),(1360,8892141388778314014750),(1361,8043492043707663343646),(1362,12765628834750780792858),(1363,990912328639144093),(1364,129203220455454),(1365,131957033476264),(1366,131957033476281),(1367,76171292771278136769462476),(1368,1094503917571219657),(1369,128104850071694),(1370,8634098642579275219111),(1371,8855364996965891448886),(1372,7121262966551994310710),(1373,113811735707807),(1374,1040450275608486038),(1375,9298086833846011830353),(1377,37782916841612276182507549),(1378,119860794867915),(1379,8671001163217602461900),(1380,12349530255),(1381,15385147569556775731260),(1382,309519165923789313519502458912),(1383,13356005721448725102634),(1384,1080990919329906854),(1387,69823878775441777262977166),(1388,98967590600824),(1389,12765628834200420999194),(1390,13355924648408021327914),(1391,7121285486749087408281),(1392,9298253512116429856951),(1393,8412728729038313152669),(1394,124806650757288),(1395,8412557571359201657000),(1396,990912328102273181),(1397,68915671624569631903293594),(1398,1040450275608436759),(1399,1053969871388991654),(1400,132501755133982),(1401,8855301948225745174700),(1402,1040432681274720431),(1403,940906973449409311594649436220),(1404,8523364137141049614495),(1405,1135040711928553682),(1406,981870484633411611),(1407,86446239585456102966550542),(1408,8265123242997524987979),(1409,96768768655403),(1410,963853886832238615),(1411,711654509138894875),(1412,827014676003959742973000204302),(1413,1008885483583037465),(1414,1008905284121591904),(1415,11806208974138932191257),(1416,8486213926217247629345),(1417,27808651491857247890653210),(1418,126454307168284),(1419,67706967192906584519057504),(1420,10551803339584254976022),(1421,8486484144393913065499),(1422,127007553347729),(1423,123315045737123898500644930),(1424,70730683775565250262589585),(1425,8855477611151603654824),(1426,279806791223248854756226211866),(1427,279806791223248854758038175773),(1428,104576031414278396255363101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0631282db090d 0x189c18786ab0579 0x91c45446ab8c6a 0xd260d4834895a7) (w 0x27e256ac40f019d 0x109c51344ed89da 0xfc61f888ea93f3 0x692513c3f31449)) (q (w 0xdf44c741a587c6 0x24604884409657 0x257a220c0891381 0x27824afc8e7072e) (w 0x278633989fd07aa 0x1dcc596c3c90061 0x1e3c3bc87870d7a 0x55c35a4b2f8f12))) (q (q (w 0x2cce04f82a49663 0x2cd619983f5070d 0x2cde0a9815d0d6d 0x25c2598cb310db1) (w 0x23844234b3985ce 0x1af40c987889677 0x2ce43d34b3d8ef2 0x2cfe38187a10f46)) (q (w 0xc325a0c825066d 0x9ac04345df8bbe 0x188a043c0cf01aa 0x2cdc5984623841a) (w 0x2cde14b87749663 0x20ec3f38aa51019 0x2bde57b88049687 0x2b0a441c0111105)))) (q (q (q (w 0x1cdc37e87390a46 0x1ada561c72f0e56 0x117a35bc14b0282 0x16143ee4b4581ce) (w 0x196c5a247dd8fca 0xa8427f4b4790da 0x1f943d586e70436 0x13fe3f687e10d8a)) (q (w 0x22ca3f6c2db0065 0x58c25c4b499106 0x1b6a5a5c81b0f7e 0x1cc4393873d0fda) (w 0x1bb45858730969b 0xc6c3eb49a39346 0x2c2e0a787ae8637 0x202c3d787ed0dd5))) (q (q (w 0x58c36247ed8ffa 0x632362c7d70f56 0x197c3554b4f80e6 0x2c2c3974b518112) (w 0x1a9c4b889a09617 0x4f43934b5391ba 0x1b6209ec7050dc6 0x13c0254b55828e)) (q (w 0x27c5acc13716af 0xb6c57b4b5b8276 0x21cc41c4b5d8f5e 0xddc3318aa490e7) (w 0x12aa331c6b311ba 0x1a6c26783a30ce6 0x2c3c046886296bf 0x2b1e26f8ac696c3))))) (q (q (q (q (w 0x128a0efc8ed03bd 0x2062476c32d065e 0x18d446985891406 0x280e00d866f148a) (w 0x27225b1c10714f1 0x2d8c4e68a030156 0x5944e649c9894e 0x1245484a03894e)) (q (w 0x129c4e481670093 0x12a4e4c04b0b8a 0x27243f68b639406 0x1b2a3f6c5c508ea) (w 0x272650a86ed02ba 0x280e09d8a030092 0x12a50ac5890edd 0x1fb62e287ed1406))) (q (q (w 0xadc4858a3d0ba5 0x1b8a501c7bd0f62 0x57e3d8815f16c6 0x57c360853b1215) (w 0x17143f68a030276 0x14642b28a2a82bf 0x102c25183a3072e 0x1fb6055842f0866)) (q (w 0x20da0afc5c702bd 0x2ac5184a038b26 0x199446e88bb08ba 0x206c55f86d71696) (w 0x280a515c7e706ee 0x59c29d878f0c26 0x1fb445d4a2b9456 0x129c23a8a2b1076)))) (q (q (q (w 0x171c0af880d0b8a 0x1f5c10c87e482bf 0x28ae32d8aa48fdb 0x2aba518cb0b0ff9) (w 0x2abe34d84cf0746 0x18b431785a903bd 0xf1c46b8a2883bf 0x1cc44be873c91af)) (q (w 0x269c5a88aa492fb 0x2afe0738813121a 0x9e432f86ab0f19 0x269c5528a450112) (w 0x86456088390c5e 0x25f407387ed157e 0x1a44f147ed85b6 0xe7432683b10076))) (q (q (w 0xce422e84a30cba 0x10cc3ae83e70816 0x241405287e3085e 0x129c39b8b4d06ee) (w 0x1fb418d88ab0276 0x28f4408406988ea 0x53c40c890d0b0a 0x1a623a87ed00d2)) (q (w 0x242c2c28a3d0f69 0x2d12034c0690f7a 0xb6c3bd80e7034e 0x1fb644987bc834f) (w 0xe5c28e81c5034e 0xf9c20584a30746 0x11d40348aaf13d6 0x202a034c5c502be)))))) (q (q (q (q (q (w 0x1ff43d78b0b1172 0x57c2e2847500d2 0x69e2648afa80d3 0x1a2449c5930ef9) (w 0x244c2e940698b8e 0x12c11688451176 0x1984303889f0076 0x235c36b82b71686)) (q (w 0x203407387bf029e 0x11d440d87e70e7e 0x20dc2c288448daf 0x171436b8aaf113f) (w 0x1a62e3806902be 0x57e3d582db11b1 0x27540b8817509fd 0x1cac3f285890ef2))) (q (q (w 0x20e459686d482e3 0x242c4d08b2f0b12 0x12fc4ea44ff856e 0x2a9227fc4ff0daf) (w 0x55c36788b996a6 0x14ca46cc2db01be 0x264c43945338c0a 0x126424d853307ce)) (q (w 0x268416d88d90496 0x13fc09d89d51216 0x13fe23a806902e2 0x10b424c849b11c1) (w 0x1a241f3824b0c0a 0x21cc1bb85231326 0x11d448589a105b6 0x13fc0ba89d491b3)))) (q (q (q (w 0x1a423a817111b2 0x264c1f3853289ff 0x1cdc24c849b05b6 0x13fc56187390e4e) (w 0x5c6034847502e2 0x63420a824d09c9 0x8ec03d83e70ad6 0xafc15e8b45038e)) (q (w 0x18dc2f188dd11aa 0xb6c2c486b10d4e 0x1f7c3d587e502be 0x156c23a87d90fc2) (w 0x28f446c415f81ce 0x57e034817102be 0xeca0b8c0fb1691 0x936055817102d6))) (q (q (w 0x139615e88850b61 0x1a9c27282db0fd9 0x2d1433088dd0bc6 0x934272c77b01ce) (w 0x19cc4fe83e70c62 0xadc23a815f09a2 0x2240d5828882bf 0x26f411d804b051e)) (q (w 0x1c3415e8141135e 0x2912144c2db15fa 0x29437581470542 0xa2405f83450866) (w 0x161440186d70e5e 0x18dc30385e310ee 0x1ebc5ae880b0d62 0x1a423a815f1002))))) (q (q (q (q (w 0x245419c83aa82bf 0x25c41f386a7085a 0x268443983c51326 0x41c1d94289921a) (w 0x21cc5a985308767 0x57c2e544ff920a 0x14c62e4815f80d2 0x136236bc02b11e1)) (q (w 0xd740da83790ea2 0x1a9c25a854312ee 0x148c33186650d16 0xb7416f83c509ce) (w 0x243431889a110e6 0x14c436b802b0512 0x6d60af806908ea 0x57c0da802b10ed))) (q (q (w 0xf9c1b9865882bf 0x12042ce8a44836b 0x198455486370282 0x1ed41f38579049a) (w 0x2d7c4f586310e26 0x57c2c282b708ea 0xdd429081b48513 0xb6c34d89ff036b)) (q (w 0x11d441287b91062 0x1a6c0da853285bb 0x2c4443641b588ea 0xf9c2178089014a) (w 0x1a9c30388dd08be 0x1f2440e892b0d62 0x77c3da80e70e96 0x9341a98aa901ce)))) (q (q (q (w 0x6d4318881f017e 0x126c16e82b708ea 0x57c2c282890932 0xa0429e42dd80d2) (w 0x14fc33d84330332 0x2fc34d84cf068a 0xb6c3d9890b0f6a 0x1614144849b05ba)) (q (w 0xa8a140c06902be 0x1f429381b10162 0x9945228103149e 0x17ec353814107a2) (w 0x198446e873d0c0e 0x9d40ef8579049a 0x27ac31880df07ce 0xadc23a8b5f0e36))) (q (q (w 0xb6c034883f02be 0x21b203ec2810f7a 0xaf40a386270bc2 0x224052823b0df2) (w 0x2c6073842f0ad6 0x293c43681b1169d 0xd1c4334103948a 0x40c0a386f9014a)) (q (w 0x181c2f182bd04a6 0x2c41f38b450cc2 0x2fc414855b0ade 0x39c0ef82751056) (w 0x1182058c47505b6 0x178c46e82bf0a6e 0x2c42d886b10d4e 0xb6c23a85210a4e))))))) (q (q (q (q (q (q (w 0x51c37c40b181ce 0x10bc04480a510da 0x181c46e845f07ce 0x2c42d986b10d4e) (w 0x18c4126873d01ce 0x1f424c849b036a 0xa0441f87bd05b6 0x57c03482b708ea)) (q (w 0xffc29d86cc80fb 0x1ed42e981630276 0xadc31885851022 0x2d2405583b28163) (w 0x53c3338a9c8207 0x18c4081873d1582 0x20643f2883f0f7a 0x1f42538aaf0162))) (q (q (w 0x1f60af806908ea 0xac31840b18b92 0x1f405881b5955e 0x6ac025407d82be) (w 0x200c34389e08163 0x200440488770b0a 0x1a40af807d1016 0x1f653c804a80d3)) (q (w 0x57e4b888e51549 0x17fc0efc625090d 0x20c42c98788849b 0x996441854c84a7) (w 0xa060348a3d1175 0xa260a78a0112fd 0x227a151c9450095 0x2d52034c0690502)))) (q (q (q (w 0x12f403442818282 0x86402186c485bb 0x1f5c0b2809f026e 0x86216fc7ab05b6) (w 0xb6c3eb82df0636 0xa3216fc7e50f56 0x24cc00783b38aca 0x273450a43d194d6)) (q (w 0x27c09b83d10036 0x2afc398448182ca 0x2432243c2db0432 0x8b4581425784ae) (w 0xddc0258b130356 0x149e398881301ce 0x2a8403680cb0d21 0x2943f18527029e))) (q (q (w 0x121c09d88ab04ae 0x95e2c485cb05b6 0x21bc11680cb12d1 0x1b04332804b096e) (w 0x2944bf84d711ba 0x1c9c3ba837701ce 0x162412b87b10f6e 0x277a12bc5cb086e)) (q (w 0x206439e8ac1029e 0x120412b84878f7a 0x129c23a82df086e 0x2abc25183a5073a) (w 0xb74476841108b2 0xf4443b425780d2 0xb7e0b2809f026e 0xb6c16f8b0b0431))))) (q (q (q (q (w 0x95c40587af0ffa 0x23b4253847508b2 0x95e16e80690822 0x139216fc16516b1) (w 0x202a16fc2df09a2 0x4b416f839d8e6a 0x116426889fd07ce 0x334146893e825b)) (q (w 0x13c002800f03aa 0x4dc0868a390aca 0x59428c851d0266 0x104422c82b7013e) (w 0x216427d89ca821b 0x10dc23a810d090e 0x4b41ce83970746 0x128c47684a708ea))) (q (q (w 0x95c16e80690822 0x4b65208736821b 0x2ac4598107026d 0x95e015890c83ab) (w 0xb7e22f83e714d5 0x12d41e285c71341 0x23c416f88dd0cca 0x4cc06c88770056)) (q (w 0x5ec015816f013e 0xb7e36b810c82df 0x281a1d2c5c70219 0x13fc29183c50cc6) (w 0xb7c1d289a110e6 0x104422c816f0056 0x129c086825711da 0x11d4034843705ba)))) (q (q (q (w 0x5be086802b10ee 0xb7e3ea83c5100d 0x43416e81b502dd 0x5be1bb89b2821b) (w 0x20da0dac8931005 0xf4445d43a58b0a 0x12060b2809f026e 0x121e0a789c512fd)) (q (w 0xddc24384810e7d 0x206c3df87e71076 0xe92240c89f101a 0x11644228481155e) (w 0x23b4253843708ea 0xb7408680690822 0x43401588ba80d3 0x2ac320406980d2))) (q (q (w 0x161438d410d885e 0x1aac49482d905bb 0x1caa240c631056e 0x120226bc7d5168e) (w 0x117c5a3865f0112 0x13ee504882e89cb 0x1a227fc34710ad 0x2ca443945198b82)) (q (w 0x149e46e88770496 0x2434485815b0495 0x10cc01d89ba8a63 0x13ec05581d506ee) (w 0x7561ce84750c62 0x243229bc5bf00d1 0x26841258873164e 0x6ac1d985028a87)))))) (q (q (q (q (q (w 0x1c1459387b88a9b 0x5c431845798f6e 0x16c615b861302e3 0x24341bb8a5b1539) (w 0x1be22d9c9a110e6 0x7543ee45d38b12 0x134408683e70b62 0x23c2086c2b70c26)) (q (w 0x2afa0eac7dd147a 0x1ec4387873105b2 0x20e42b386f28b63 0x199446e8aa50e2a) (w 0x168c187456790d6 0x2a7438b883f05b2 0x198446e86370cca 0x10bc1f3845f138e))) (q (q (w 0x16c42bc8567014a 0x1cc22a1cb070a86 0xaac3d8870f0282 0x159c2a181d48acf) (w 0x224355887683ab 0xf1454e885311a6 0x1cbc40382d915fa 0x1f543d7870d0ffa)) (q (w 0x11d429b856703aa 0x269a0eac10d0a32 0x204c3988a4915da 0x150e23a880f0fae) (w 0x1f6c26b8aed1491 0x2d1409644d788ea 0x29432a8b40825b 0x2374332886b153a)))) (q (q (q (w 0x150c26b85b3025a 0x128424f853307ce 0x20c2096c47500d2 0x21342c288111096) (w 0x1974219864d0672 0xddc4d38aa50112 0x1f743bd84fb01ce 0x1bb2096c475025a)) (q (w 0x29240a383450c3e 0x203c48687b10e62 0x24140a7890a893f 0x29241a28433014a) (w 0x127e24f815903a2 0x1dec3f6814f10e9 0x1a4096849f09af 0x14dc0ea810d0a32))) (q (q (w 0x161451e8802821b 0x436086880b10ee 0x197c36d80a50d55 0x241416c8aa50066) (w 0x1bf4393873d0e6e 0x16ec34d4033960e 0x10cc0448b46825b 0x99c299834507ce)) (q (w 0x99e42d848083ab 0x99c06f82dd1635 0x1fb4055842f07ce 0x1a423a812d0c62) (w 0x75419b4267821a 0x133c27183a30a52 0x75603484750d36 0x1fb427283e713d5))))) (q (q (q (q (w 0x99c58381d50ef6 0x21620eac10d08ea 0x127440c810d025a 0x12920eac1d500d2) (w 0x1a6c26783a30a52 0x75428c87fc84cf 0xb761968a7c83ab 0x43413382b702e1)) (q (w 0x12060ea84af00d2 0x2c1c3f684e50ef5 0x27ac1f38481073a 0x434034847504ce) (w 0x1a20eac1d5095e 0xa6c2ea4481825a 0x127e419882a8537 0x2924272c0ad0ec5))) (q (q (w 0x7542408631093e 0x21d20eac10d00d2 0x434034812d0b82 0xaac09681708903) (w 0xadc034810d03aa 0x40c31841718902 0x1a40868171025a 0x1fb40a7877a8207)) (q (w 0x754240812d0206 0x1ec2081c069021a 0x1dfa086c9c903da 0x170c08141718b26) (w 0x1fc43d5410380d2 0x12dc293866483ab 0xc320f6c53111e2 0xa3c1018637041a)))) (q (q (q (w 0x21bc0d58661038a 0x2944088aa51626 0x2c0406f82d90096 0x1c3c48684590b0a) (w 0x206440987d70f62 0x12f4208847505ba 0x234c35542ab8206 0x1c240ea82d9096e)) (q (w 0x233a0eac7ab0d3a 0x2842240c4fb1486 0x1204437854d07a2 0x80425a866511ba) (w 0xf460528437054a 0x2a94020874d0575 0xc9430388dd15fe 0x271c01986710cca))) (q (q (w 0xf442b38b07096e 0x9d415b855b0836 0x10dc0f680a503aa 0x14dc23a82ab0096) (w 0x12f420882dd08b2 0x73c0cd40338206 0x12c3f185810a3a 0x116401982670c62)) (q (w 0xe5c1d1833505ba 0x104403484bd094a 0x29444b40338206 0xc3c14782950efa) (w 0x12dc338804b0c6e 0x1ff4386815b05b2 0x1164019880b0f5e 0x10dc23a84bd05ba)))))))) (q (q (q (q (q (q (q (w 0x2042019c1030822 0x2064486858513e2 0x203c524836b06c2 0x1a4019849d0206) (w 0x13340c58512839f 0x3ac074860f0ba2 0xcf455283210c8a 0x245446e86b31096)) (q (w 0xddc1e284b50cca 0x21cc47889a109ce 0x27c43ee40e98c62 0x14d4243877a81d7) (w 0x248c27d87ed06ee 0xd8407480eb0096 0x11641a9836b06da 0x10dc2ad84750836))) (q (q (w 0x109c27640e98822 0x222426f8605093e 0x127429b810301d2 0x73c03480330942) (w 0x1dec29a804a81d3 0x19941f388dd168a 0xf1405684b5130e 0x2ac4318884f0fba)) (q (w 0x1164198836d06c2 0x3ae208843708ea 0x2224271869b093d 0x40c0e780e901d6) (w 0xcc250849d0a6e 0x248c43b40e980d2 0xd842c288030096 0x20044058a4906d6)))) (q (q (q (w 0x40c034803301d2 0x3a633783128067 0xce03485c30065 0x1c9435f80dd0721) (w 0x1a63ca87a10e06 0x5ba075c5c5094d 0xf9c35989fd0992 0xb9c59f89930d4e)) (q (w 0x1e9c38187910f46 0x92a081c7950f42 0x22ec43989a11672 0x19bc187862f0d52) (w 0x54c37e41cf9216 0x10c59841d58db6 0x242c021c0a9026e 0x4f414081d483db))) (q (q (w 0x92c17388ba827b 0x11d448581cf03ab 0x12f40758a3d039f 0x76c0e74267894e) (w 0x3ac081826709a2 0x7b20e7c4750066 0x1c140a886c10a76 0x73c09e80430dc6)) (q (w 0x286a021c4a7097e 0x129a0a8c44f1106 0x22e443941cf897e 0x92a0f6c8f11176) (w 0x75448281ed01ba 0xa1a0eac4751216 0x294146843309d6 0x54422781d5048e))))) (q (q (q (q (w 0x2b840684151894e 0x73c0a884d10c62 0xcc0818043089e 0x10e23a84a701d6) (w 0x10c068c40b1439 0xcc44d4043894e 0xf32081c04316be 0xe5c0818151920e)) (q (w 0x10c06884ab0746 0x23ca021ca97094e 0x21dc1068103851e 0x2a5c1e68311061e) (w 0x2bdc3588637094e 0x1ebc406870d05ce 0x255409941d588ea 0x1cbc3758a1b013e))) (q (q (w 0x54e0a0815302ae 0x73c0a981d50e69 0xcc3cc84a701d6 0x10c3d7870d1016) (w 0xe8c1cb815081d7 0x1e6407580d10956 0x129c54b80330086 0x1e3a021c4a70b92)) (q (w 0x104422c40d19406 0x59430980eb91da 0x27920a8c0430b8a 0xf1c50c4153848a) (w 0x61c0518a68839f 0x7560698a68830f 0x5442e28187045a 0xd44490819a82a3)))) (q (q (q (w 0xb3c16681cd048a 0x5460a8804a830f 0x44c01981871185 0x3244378335020e) (w 0x104425180eb0176 0x12c0a880430b8a 0x2a9401680788177 0x245446e83ad08ba)) (q (w 0xddc1e384b90cca 0x1e402486be80f3 0x1e4c3a280ff024a 0x8b40d580e28193) (w 0x3ae35f88c301c7 0x11d40648725039e 0x1e841bb85c50f36 0x1c9459986be8193))) (q (q (w 0x32413e814f02c6 0x2ec3ca87910f36 0x32601980430b8a 0x1ca438f80790d71) (w 0xddc43940798e6e 0x162435e4113839e 0x23c403c81130daa 0x54c1664079921a)) (q (w 0x11d403c4113859e 0x2ec064813501fe 0x1e601980430b8a 0x1e40a8c2471289) (w 0x8b417140798192 0x22aa03cc07902a7 0x32409a807902a6 0x1e602185c50176)))))) (q (q (q (q (q (w 0x1e6405dc15110ed 0x1e602580790066 0x2542064ca2b0251 0x18c209ac1af015a) (w 0xcc44d81db00f2 0x204203cc07909a2 0x171c03c415382e2 0x16b44e7818e80f3)) (q (w 0x24c44b586a702de 0x1174172865d11ba 0x5c629183771326 0x126424d8ae30a65) (w 0x1a9c1bc8a2e830f 0x1a0c35988d30d16 0x5ba0c7c3c50a46 0x61c3cd818f034e))) (q (q (w 0x1e8c3d2817107ce 0x1e543d087a70f22 0x61e27384750f3a 0x268432e896b02dd) (w 0x22ec439837708ba 0xf9c23a84c911e2 0x7b6292867a834f 0x99e25e80bf068a)) (q (w 0x1ecc41281711055 0x23c445d82671042 0x12f429983e7034e 0x1264273847502a2) (w 0x61c2e5804b0936 0x5c6019804300f2 0x2b920c3c3511159 0x6b427a41a785e6)))) (q (q (q (w 0x2ec3af426786a2 0x2ee01981710f32 0x99a0b8c5891055 0xddc0c789b30992) (w 0x1e9c3d187a50f36 0x9f623a87950f42 0x41c166856514d5 0x88c55981c3063e)) (q (w 0x6b413384f30a0e 0x172413e82ed06a2 0x1e42e488ed0096 0x9f602180bb0066) (w 0xcfa140c0a308b1 0x1324283850f0446 0x1d7c0d6826715de 0x172447687fd031e))) (q (q (w 0x2014403880b0a46 0x11d413e87d5101a 0x73a03cc0bb00f2 0x76c31840bb829a) (w 0xcc03c84d11136 0x63e1588ade80f3 0x226a0e7c1510095 0x88e0198079155e)) (q (w 0x2b8c05f84e51185 0x88c019879d0086 0x27ac2b282628447 0x27aa13ec1d30596) (w 0x4440fc82d10aca 0x1714563898f04fa 0x1e40e980430936 0xe8c1cb89068087))))) (q (q (q (q (w 0x102c20889ea8223 0x10c08884a303f3 0x10e025822300f2 0x1e620584151469) (w 0x10a088c1110095 0xcc46142238b82 0x4b6096804284fb 0x29ea143c5bf0085)) (q (w 0x275c12e82ab813e 0xf1421b841108b2 0x268429885b306ee 0x23c443b890d10e6) (w 0xa1c11182dd08ea 0xaee2c4880a84bb 0x241454e88df0e9d 0x243443989a10496))) (q (q (w 0x9742b388f10576 0x9761118475050e 0x199446e845504a1 0x56c2df8789153a) (w 0x1c043bf87870eea 0x11d412e877d0ef2 0x116212ec2230086 0x295c1d5845d0556)) (q (w 0x2a74332891511ba 0x1ae2143c377078a 0x1292155c6fd02ae 0x9f40fc81118222) (w 0x1cf20fcc22304ba 0x1c8a12ec819029e 0x8e215dc77f029e 0x7a4083810f00ca)))) (q (q (q (w 0x220c0ea81130416 0x26ac1b5850506de 0x292402581ad030e 0x16fc17b8171020f) (w 0x1e0c083410f8086 0x7e413e82f7021e 0x41e31880430b7e 0x12842dd8385120d)) (q (w 0x10c2e18106821f 0x7565518736820f 0x2a7444d80e30f45 0x115402588dd0cca) (w 0x1e543d0872500d2 0x1a63c8870302b6 0xa1c332841114ad 0x1a42df87a3153a))) (q (q (w 0x17043cd82dd02b6 0x41c02184750e06 0x1e643ca83770f22 0x1e7a034c0330f42) (w 0xdac1b0858513e2 0x1e940348a4909ca 0x41c02180330f3a 0x274409a84d080d3)) (q (w 0x41c02180690b6e 0x1a4096889a80d3 0x88c08840338066 0x41c019806900f2) (w 0x1e4087804a80f3 0xce02180690066 0xce01985c30085 0x210a021c6b70555))))))) (q (q (q (q (q (q (w 0x1e2a034c5890b1e 0x29da03cc0690dfe 0x253a083c2bd0c52 0x21bc146828f0476) (w 0x34543410f8356 0x23c04887228223 0x24601f812a811f 0x1792096c37d11cd)) (q (w 0x9e44a741f9801a 0x181c048422384f6 0xa1e50983ae84fb 0xaae43288611489) (w 0xa3c10688f30095 0x135216ec311061e 0x2b9c0df83e30d1e 0x6ac437828d132a))) (q (q (w 0x209c02580ad05cb 0x1e2c2e7802b0b16 0x113c53442ed80d2 0x162c034878b014a) (w 0x27ca176c2ed0b9e 0x1e2c2c5876d0356 0x173c17680ad00d2 0x194a176c0690f16)) (q (w 0x1d6a19ac401083a 0x7344f9433d815a 0x1e2c01587ba867f 0x36c094435380d2) (w 0xdb60798aea86d7 0x74437b82a11259 0x2be404480a50e76 0xc1c176881710de)))) (q (q (q (w 0xec42185cf06a6 0x6ac101820d124a 0xdbe034878b0b16 0x29439d81d11259) (w 0x1a43c580890156 0xd4c18382ed102e 0x167c46984ba86f3 0xf2c1898a330c6a)) (q (w 0x87c41e86d302c6 0x6fc130897b0442 0xdbc1478379051a 0x2494101803b041a) (w 0x173c1a982ed102e 0x1e2c2c581ab1086 0xb944f9416380d2 0xa2c1838827055a))) (q (q (w 0x1a43c5858b0356 0xcfc4bd42ad86a6 0xa341308163055a 0x1e2c2c581ab0516) (w 0x1e2c2e780ad00d2 0x1362034c76d00d2 0x1c40934163836e 0x1b2038c08b016a)) (q (w 0x48a0dbc0cf10a2 0x30c03642ad80be 0x181c09540c3823a 0xb961e28918823b) (w 0xef2176c47b08b9 0x6ac27a433f8d2a 0xdbe32d846286a7 0x12a1bcc1d30095))))) (q (q (q (q (w 0x82c025437d87d6 0xe8e3378b368723 0x19421e6c88f0095 0xdbc432427d84fa) (w 0x11d425c436f81ce 0xf8e0a38b6087a3 0x1b22200c21b0a8d 0x28446844158936)) (q (w 0x11ec25b40238046 0x2ee1bb80ba8837 0x12ea20ec87b0251 0x11f42304455878a) (w 0x12060d6863a88bb 0x1196205846507f1 0x4a2243cb3d0ee9 0x10ec321449d8076))) (q (q (w 0x4c44744398872 0x37c22e443b8ea6 0x78412d895288bb 0xc4c03880b50366) (w 0xf7c4cc4071816e 0xe8c047892c87bf 0x83c10a829a8943 0x2a0a14dc311061e)) (q (w 0xd861dc83bb06c2 0xee60d489510cd1 0x2272038c071061d 0x9fe1dc827f128a) (w 0x27ea251c863061d 0x16343fa427f84fe 0x9fc41e83b9015a 0x1ef40a0871a84ff)))) (q (q (q (w 0x129648e87b08773 0xfa2253c8b10095 0xb5453f44ab844e 0x7961ca81e4897f) (w 0x1152014c1790051 0xefc49c44d993de 0x18603082ac89c7 0x28a2156c20d0c21)) (q (w 0x66a272c21b10d2 0xc0c10184eb8442 0x51c25245058482 0x7460e886ed0e62) (w 0x129605682470b9d 0x1cc2287c27f0ed5 0x56440745198d1a 0x80449a881482b3))) (q (q (w 0x2ee23d80ba8403 0xeba0e6c1cd0095 0x91c0eb43af8792 0x1acc1b989b28a3b) (w 0x47601d811c8a4b 0xeea293c8f70095 0x1872294c3bd072a 0x1aa415e8b450aba)) (q (w 0x39c2ff86251236 0xa2a298c47b10ca 0x34c02544a5894a 0x73e0e787d28a67) (w 0x13cc00685511271 0x14d60d7834f12a2 0x14de00b801512a1 0xf3229dc1a90095)))))) (q (q (q (q (q (w 0x134429d8951001a 0x16fc0e7853503b6 0x13cc4d585068a6b 0x16e453745439152) (w 0x26942b48ae108d2 0x27ec123838909a2 0x3e417b85ca88d3 0x75c28b889905a2)) (q (w 0xef42a1846912ce 0x29c00683bb0a52 0x14dc1238013015a 0x91c29d828c83af) (w 0x69c07c41d783ae 0x91c14689650346 0x69c088804a834f 0x145c44c82d114c2))) (q (q (w 0x27ec29b824712ce 0x11a40d78542834f 0x14a41de84c5034e 0x2b8429b82470776) (w 0x69e4fd81d70b82 0x73a007c00f082d 0x14d4015800f034e 0x73e21e84b6834f)) (q (w 0xa120ebc5030095 0x1140254285894a 0x10f6029804a882f 0x11a611982b1063d) (w 0x1c14393813f0d81 0x60c23440438086 0x60e0c08414827f 0x235a20ac32d09fd)))) (q (q (q (w 0x62c3044469829a 0xcc619884148317 0xbc617a82f115c9 0x185c0e0805306d1) (w 0xe3a17ac34f115a 0xfdc3154369841a 0x184c1a884ec871f 0x129629188ca882b)) (q (w 0x221a21fc43f13ad 0x47a126c2db049a 0xa843d241f783ee 0x39c56d44c58dc2) (w 0x14d60dc8a0489ff 0x1ef22a1c37706dd 0xddc286425d84ba 0x153643b88f110e6))) (q (q (w 0x1cac39882730e71 0x1a3c0df89b084e7 0xc4c485419d833a 0x15322aec6710c6e) (w 0x153625c86650d66 0x249c38182e70f4d 0x47e07e811e8af3 0x822275c22709d5)) (q (w 0x172c27581a914d6 0x1714302856b0486 0x15862df802b0ac2 0x1c3c3d881570d95) (w 0xf143d540ed81da 0xf0c58f41578f72 0x15621e1c4b70976 0xfdc1b3846f08ea))))) (q (q (q (q (w 0x634000818a8ab3 0x1b6c150873c8003 0x6361ac81e28317 0x78e10f822513c5) (w 0xd6648089451209 0x1dea2c0c1c515b9 0x9143fb459385c6 0xd642c981e30482)) (q (w 0x24c42b9830c83c7 0x90635886ad0c6e 0x29c2186caa90e79 0x15ce0228359803a) (w 0xf4c42883d51449 0x1dec1a589790776 0x1dea1e9c43d0e66 0x122c244844d1676))) (q (q (w 0x1ccc1e980331332 0x9ac06743d39202 0x2c1c381426b81aa 0x37657e879901ba) (w 0x1be21eac1e70095 0x139221ec7bd161e 0x52c35e44e58296 0x1abc3be45938eea)) (q (w 0x151e2ef85468b5b 0x12da200c3c90801 0xc4418784b9031a 0x217c2fb862d0cca) (w 0x20620c6c2d90bfe 0x25d401945b18b82 0x1c6c0b386d48b67 0xfcc225842e8b6f)))) (q (q (q (w 0xd1455881ec8b77 0xa5c52841ed899e 0x1b8a14bc6f90f7a 0x56e36c86ed02b6) (w 0x17d22efc3f714d5 0x164c39142eb85d6 0x3c455883368b27 0x9be13781208bcb)) (q (w 0xac3d6802b0ac5 0x4ec55d81d08beb 0x39c23145f78056 0x102620480ce8bf7) (w 0x18161d481a70b9d 0xac09d8abb1155 0xa340e18ae68c13 0x21b2307c4e10516))) (q (q (w 0x256230eca4510c2 0x2b447d461f801a 0x17f40f283b68c53 0x74023834d10ae) (w 0x4ec015853902b2 0x1b421dbc0a1118a 0x104403042a7854e 0x1942fe8083019e)) (q (w 0x18ae538803503e2 0x64041834308ad 0x66c0d180230eba 0x159c0ac82a70c56) (w 0x11c00e83b71576 0x284015813b0c12 0x11e27e804a8047 0x12a050c40f0811))))))))) (q (q (q (q (q (q (q (q (w 0x8c2fb41598692 0x1ccc0a087108047 0x2c05041a38f66 0x219c1f083db066e) (w 0x4ec052842f0086 0x68c09e8567089e 0x160c03440a18056 0xd0e01583b9054f)) (q (w 0x26641a181550065 0x113c05084c70346 0xac2b3813b027a 0x68c1b280868347) (w 0x113c263842f0816 0x4ec05080a510ce 0x68e015813d0ace 0x56a1a1c5870771))) (q (q (w 0x159c0b080ed0af6 0x56e4b6804a81db 0x21ba0cbc1971315 0x160c38c4365814a) (w 0xee62a984ee876f 0xf6e0d689330412 0x27aa1f0c5870e35 0x76c1254409941e)) (q (w 0x16fc2e387050af2 0xfdc07689370432 0x1c141f0802f0812 0x1c3c2df871d0b8e) (w 0x2c52076c71b0b8a 0x92c076871b03ae 0x24cc0d685e881db 0x13bc0e18ad087c3)))) (q (q (q (w 0x10640d783b28387 0x16143858713015a 0x3b612580ed0e36 0x29121d9c937138d) (w 0xb2409c4409929a 0xeda164c04f0352 0x254a076c71b01da 0x1e321dbc073049e)) (q (w 0x1e0416d85cd0536 0x18c214dc7770e86 0xa6c04a802f0ec2 0x16a43bc862d012b) (w 0x26a415e803b007e 0x1e0416d81c9076e 0x2243bb87430f06 0x252107c20f042a))) (q (q (w 0x4a43bc803b007a 0x16a42f0862d1452 0xb6c10782bf0c4e 0x26201ec0890f06) (w 0x186c2f5823f0b1a 0xedc2eb85d1053a 0x16a415e8073049e 0x1fc31681c9038e)) (q (w 0x1e0416d803d0622 0xba01ec7770e86 0xec3c188a511f6 0x217c51481290ef2) (w 0xc3a03fc0890c5a 0xf616d807f007a 0x81203cc55b00f1 0x1df41fb81ad14d6))))) (q (q (q (q (w 0x16742d7850b08c6 0x1ec3c688a70c62 0x186403c8069047e 0x93c10682150baa) (w 0x293c18781c5038e 0x1aa431682bf057a 0x17fc42f86251236 0x1e043a1803d024e)) (q (w 0x49a01ec2db0096 0xb6c01e82770446 0x18c4054838e807b 0x1654017858f00d2) (w 0x1164309407b84ea 0x1a4267893280ff 0x25613a86310b1e 0x7b40b5816500fd))) (q (q (w 0x2a409b813901f6 0x25403d864107e6 0x163c0348631099e 0x1fe13a8595005e) (w 0x71e2ca80a9005d 0x16fc48683e70765 0x105421b84c3086a 0x364077861306a2)) (q (w 0x71c09b81390276 0xbc267809500fe 0x18c42c780690b2a 0x1fe13a807b10ee) (w 0x130c45d895b1219 0x9d407785bf0496 0x116204ac4370276 0x25407d816b02ca)))) (q (q (q (w 0xfcc23188dd0cca 0x105421a8a5907ce 0x1654017861306a2 0x21dc318858f00d2) (w 0x3be06c827500f6 0x5b43de82d9052d 0x12e41e386d502e6 0x198446e86370cca)) (q (w 0xddc09d847d08ba 0x21dc2c4807f1072 0x4da0b6c27500f6 0x1f941bb813901de) (w 0x18c42ca802f0ec2 0x162403f88391056 0x3be13a807b10ee 0x3ba0e4c5230d11))) (q (q (w 0x3be2ca802f0152 0x8162ca8a91005d 0x1ef41d1864713e9 0x1c6c0b4816502ce) (w 0x162413a87e502da 0x5a414b41678276 0x117428982b90e36 0x18dc46e86b308c2)) (q (w 0xefc25c86710cca 0x25e41dd809f06e6 0x20ac0b3834b0ec2 0x132403f883910ee) (w 0x81409d88bb01de 0xbc31885bf0bb6 0x162403d82750b2a 0x5a6054876082cf)))))) (q (q (q (q (q (w 0x165401786311056 0x2520b6c58904ea 0x2a9430988dd0cca 0x1f940e3813901b2) (w 0x176c0b387a502da 0x1fc41c807b10ee 0xbc31885bf0b12 0x25610282750b2a)) (q (w 0x9d404a85c51219 0x59e2e088ba812b 0xe8c12586d513ba 0x286c0b581750f7a) (w 0x21dc2ca802f02ee 0x1fc41c827500f6 0x5b62c48095107e 0x157435985810c45))) (q (q (w 0x16243f2886b0cca 0x11f40b482750746 0x20ac3188595005e 0x1fc41c807b10ee) (w 0x4ec04a80ef0992 0x9d42c4816d121a 0x12ec21b861282d3 0x16dc1e5821b0aba)) (q (w 0x165401783a302d2 0x4ec04a883f0c62 0x1ef413a816d121a 0x36459241698b12) (w 0x1d8409c824b0fca 0x1654017809f02ca 0x1ec43b882b0c62 0x25441f807f1072)))) (q (q (q (w 0x5b4486813b0b12 0x170c0b4409f84ea 0x14944bc4139813e 0xf2c1c6854d0cca) (w 0x21dc3188595005e 0x162441c852304ea 0x1b540b9816882ef 0x4e445d85db02ee)) (q (w 0x4ec0b6890d013e 0x132403f807b04ea 0x162404a883f01de 0x1ee2ca802f1522) (w 0x1ee03d804f0edd 0x99c025407f8b12 0x162403d873c812b 0x11d425b890c80f7))) (q (q (w 0x21dc4c4846f131e 0x18d406c80e711a6 0x16540178a4f007a 0x10dc2c4882b04ea) (w 0x16fc45d409f8296 0x1b543de809f01df 0x1cf413a822d0456 0x27e106807f0b12)) (q (w 0x21dc073803d01dd 0x1b543de83f70296 0x12c116822b013e 0x1cf413a8595005e) (w 0x1a4267883900fe 0x124204fc5890b1e 0x211c4c4846f068a 0x39c38d887707ee))))) (q (q (q (q (w 0x52c01e80d901b6 0x8b411586d50f7a 0x1fc39e8595005e 0x1a426788391056) (w 0x22ec04f85890b1e 0xf602582750b7e 0x29cc46d855512e5 0xb6c45d409f8696)) (q (w 0x1f9451485bf04ee 0x52c43b80e7013e 0x1b5456c87bd0ed2 0x8b411382210456) (w 0x1654017803d0096 0x1cf42c7806904ea 0x9da01ec07f0b12 0x9e4204409f85b6))) (q (q (w 0xb6c04f886d04f6 0x21dc07385c70f7a 0x22ec03f85890e7a 0x171c12e40ef84ea) (w 0x5a62c481398b8a 0x1fc0b485bf01dd 0x9d42ca802f10ba 0x5a615b858f00d2)) (q (w 0x5b659a85c508b1 0xf6448689a3136d 0x5b430f85c5077e 0x10dc1b180890146) (w 0xe4c4c284f3086a 0xfdc23780d906a2 0x1cf413a8595005e 0x163c03484cf0b12)))) (q (q (q (w 0x16fc12e80ee82db 0x5a40b685c70b8a 0x2a0a077c07f0b12 0xed40aa895f1562) (w 0x289a0b4c0330696 0xcc0b4875510a2 0x15ac448855882d3 0x199c2b785e30d52)) (q (w 0xb6c25b857d0ce2 0x16fc3de890d1176 0xf421b85c70b8a 0x3bc0b483f708ea) (w 0x165401785891056 0xf62c7806904ea 0x1ef406d818d10f1 0x26642e3824b121a))) (q (q (w 0x211c0448345092a 0x1fc39e803d133e 0x11d43a887cf1052 0x162441580ef02d2) (w 0x1a413a8595005e 0x36c429403d8b1e 0x125448680890496 0xefc1af83df117a)) (q (w 0x11d403f873d007a 0x20ac077816907ee 0x9d42ca802f0b12 0x1fc09c858f00d2) (w 0xf613a86310b12 0x1fca03fc08d10d9 0x14bc146853504c2 0x192428f40ef83fa))))))) (q (q (q (q (q (q (w 0x5a617b88988273 0xf9c405814b0a85 0x1cf436a87a50fca 0x3c0298a6b0bbe) (w 0x1ef401d804f008a 0x5b641c88430056 0x6a4056895103cd 0xb220b6c55b02da)) (q (w 0xc2403b4173814e 0x5de08b80d680ef 0x2832061c1790185 0x11cc237837308ea) (w 0x19941e8846a82f3 0x4a433a885f06e6 0x223a0c6c17901b2 0xdaa0e3c013001a))) (q (q (w 0x1da0fec91711c6 0x98447b4077852a 0x7040dc84f2840b 0x2a9c4a489f8841f) (w 0x298a10ac44d01e6 0x29844f3422383e2 0x1414255822115ea 0x6ac101802b0f66)) (q (w 0x2bd411182ca8457 0x2252111c1ab0406 0xf2427983ad09ee 0x87c1b986c10022) (w 0x1ecc0df8ae70a82 0x80c106888f0076 0x1ee40d5863b0f56 0xa1401581d30456)))) (q (q (q (w 0x44447b422b8356 0x243a088c1d30456 0x23dc00a89451446 0x243a115c1ab0056) (w 0x7d4488422d8056 0x2a640e087f313ce 0x1ecc52584cf0486 0x7d611581ab0056)) (q (w 0x8ae2748aad0861 0x4440d580ad13e5 0x1d5c0fa822d03ea 0xac48441118056) (w 0x4e609c83ae83eb 0x8b601580530ead 0x158413bc5870f59 0x9842758a990aca))) (q (q (w 0x7d43d9800d11ee 0x9ee01587bd0eae 0x2bd4479824309d5 0x1d5c3d9827b050b) (w 0x1eb213dc02b03ea 0x159411582978ac6 0x2a6400888f71246 0xac0fa875701a6)) (q (w 0x1ebc423829681a7 0x1a2c19c8915151a 0x13dc556851f0272 0x8ae36087b90792) (w 0x1ef42cf84a91529 0x199434589770f7e 0xce409c83af122a 0x1edc106822b1246))))) (q (q (q (q (w 0x7d402787270222 0x9ec3dc83c90eae 0xac360822d0f56 0x34e564827b01a6) (w 0x7040df89f71245 0x82449281e90472 0xac3ab81ab01a6 0x1ef44a282768223)) (q (w 0x44411389e70486 0x34c492820903d2 0xac0fa87570356 0xd2c01f87aa81a7) (w 0x70405589230e4e 0xec104802b0a6a 0x90c4a241118356 0x7a42fa811113ce))) (q (q (w 0x34c01d89250412 0xac3ab81ab0d82 0x2b447b40d383ea 0x8944f381f50486) (w 0x34c0158757043e 0xb8c01587bd04ee 0x34e015875701a6 0x21c2088c5c10df5)) (q (w 0x1bbc4c7837f11ce 0x1be20f4c6e70df2 0x17140de41f590e2 0x1b9c0fa855b09aa) (w 0x1b9c0d38158844b 0x69c2c486de834f 0x7a437c822500d2 0x112437786e711d6)))) (q (q (q (w 0x7a615386f8834f 0x7a4352842713fd 0x112422686ef0b56 0x44608885c503ea) (w 0x86c1208a170a8d 0xb720f4c5230792 0x1ac412086370616 0x1512112c59d0b5e)) (q (w 0x22dc2d786330b32 0x1b7c1128a3f0482 0xb6c37985230b12 0x1ad401b82258dc2) (w 0xb6c34486d903d2 0xddc29186f90dc2 0x4d436f41e98de6 0x1be42c1858900d2))) (q (q (w 0x69c377898f03d2 0x172437184c30982 0x170437d85c50dea 0xfdc10a41e98222) (w 0x177c1ea4215954e 0x85415383f7130a 0x12f437c86ef131e 0x7a437581110b8a)) (q (w 0x1b7c51a8224842b 0x16bc2c4856f0d6a 0x1acc34586a70802 0xe6c4fe84c90a1a) (w 0x1a443f83f706e6 0x85407682e70b06 0x1bd429181e90dd6 0x12f426186e30df6)))))) (q (q (q (q (q (w 0x17242e084c10b8a 0x1be422486ef131e 0x7d40d381110de6 0x1bc451e86de8223) (w 0x44437c85850b12 0x69e0e3804a8223 0x2420f4c3fb13d5 0x1a20fac03f050e)) (q (w 0x11e447e42159446 0x12436e422588ee 0x14e436f85950dd2 0x2724376813b12ba) (w 0x8ae01b82e88093 0x1a2116c76500d1 0xfc3bc41df83be 0xfc3f242398d7a))) (q (q (w 0x53440c42418daa 0x44213bc73d0daa 0xd8c4cc4111811a 0x444582427b8066) (w 0x14c31486308223 0xa1e24088551056 0x18c42c5815110a9 0x8040a58a3282a3)) (q (w 0x1b5427b8867107e 0xa3c53189950a0a 0x251402284f30e7a 0x24cc02780ad1592) (w 0x83400785cf0022 0x24940d580d30406 0xa1c0a8882b0056 0x70455588828403)))) (q (q (q (w 0x6b40c3820b0aa6 0x54410088a707d6 0x2062100c1d30383 0xac45342878b8a) (w 0x162c0ff8a98852f 0x7fe10084d50382 0xa762e7829b8bbe 0xa74153c00f1149)) (q (w 0x268214dc29b0ff2 0x15c41e4890d0b8a 0x2b74341864f151a 0x3c3fc82670992) (w 0x7fc0e282a702a2 0x202c1bb803b0382 0x1f9410088390536 0x54402286d482a3))) (q (q (w 0xe8c4d7415180a6 0x113c05084c68383 0x4ec480890507a6 0x2840a080ec8143) (w 0xba0ffc567027a 0x242a14dc9010686 0x2840ff829b0346 0x28da050c567027a)) (q (w 0x1ad20d1c1f303e2 0x1b6a0f9c6b9028e 0x5760f9815d0296 0xaf2018c0311071) (w 0xafa0f9c0e705b6 0xb6c29841ff85b6 0xa7648880688537 0x1a2153c7210e79))))) (q (q (q (q (w 0x90c03442b787ee 0x91612280688487 0x1a215cc56900d1 0x133c03442e98ad6) (w 0xc262ad857e85ef 0x1a2185c55b09a9 0x157c03443438aca 0xdfe2ad83fa86bf)) (q (w 0x1a21a0c34100d1 0xfd4034438d87e6 0xece2ad83fc871f 0x1a2123c24700d1) (w 0x156c48443b5916a 0xf464ba8068876f 0x1a21e9c55b09a5 0x254403443d993fa))) (q (q (w 0xfae4ff806887bf 0x1a21f9c67300d1 0x211c03443f58806 0xfee352806887ef) (w 0x1a2070c0e100d1 0x217403440f181e2 0x100e3b4806887fb 0x1a2204c55b13e5)) (q (w 0x2b84034437586ea 0x105629e8068881f 0x1a21c9c39300d1 0x2264034443193f6) (w 0x11764d8806888af 0x1a2230c99f00d1 0x1694034436786ce 0xd8e1b1806888d7)))) (q (q (q (w 0x162a239c55b0b9d 0x156c3a344818ab6 0x12a633680688923 0x1a20fcc55b03f1) (w 0x156c0d241db83b6 0xce0198068834b 0x1a209ac13500d1 0x21fc03444ab966a)) (q (w 0x44e0898068899f 0x1a2269cb3b00d1 0x3c03444d59336 0x13a629b8068801f) (w 0x1a227ecad300d1 0x674034450b8b66 0x9361268068833b 0x1a20b4c16900d1))) (q (q (w 0xbac03441ed83da 0x14362f2806885d7 0x2a3a0b6c16d00d1 0x16ec03445138ab6) (w 0x147628e80688a3f 0x1a2292c5df00d1 0x156c0f44285850a 0x9ee13d806883d3)) (q (w 0xb22034c0a100d1 0x16e415c40a18152 0x1ec00d42c985e2 0x2860508531824a) (w 0x13fa29bc2b71281 0x3f4090453d87ce 0x1260b080488a87 0x1dd20b0c3c513ad)))))))) (q (q (q (q (q (q (w 0xcb454245458b92 0x1536457804a8a8f 0x9422aac14904a1 0x4c20a6c77f029a) (w 0xa943a941318136 0x1dfc0a187228ab3 0x156e38085c90036 0x156c3ba814104a1)) (q (w 0x5dc26341418e02 0xb043ba417788a6 0x4ec066809b0576 0x4c415d87748583) (w 0xb0404081091572 0x194035803702ee 0x4c60a0813b0f06 0xc7c3ba87eb0575))) (q (q (w 0x50409d81150212 0xbc2c3878c82ef 0x1e0c0bb80d71112 0x17e02f83a10276) (w 0x17c22987ef1535 0x50409d87830742 0x2a6c26087ee80bf 0xb0617c8ab882ef)) (q (w 0x1dd42adc09b0575 0x33442880610582 0x50409d878301ae 0x1dd42bd82ba81af) (w 0x5dc06b80811572 0x1e0c098805f00c6 0x1e1202fc1410276 0x1143a940d78b0a)))) (q (q (q (w 0x6dc091405f80be 0xabc1588ab9062a 0x2f40a0813b0f06 0xf745794131818a) (w 0xa620dbc06300ca 0x1b409181bf04d2 0x1e0c54d849b127e 0xb0619981410276)) (q (w 0x6dc42881f100c1 0xa943b3806300ca 0x1e0c19982c10576 0x31405e81410276) (w 0x4da030c77500be 0x18422982bb0ece 0x17c05e813b0f06 0x156415d40618eea))) (q (q (w 0x1dd4030803708a6 0x17c05e81410f06 0xfb401a813080c3 0x18602f814100c2) (w 0x26c06781090fd5 0x26e0a080610276 0x45c05eca9b098d 0x28c45341098106)) (q (w 0x1e0c0a08109019e 0x1dd404d82bb0276 0x17c0a0803507da 0x34031409b80c2) (w 0x9a414c81bf0213 0x4ec24c893f0246 0x26c183855b0282 0x42205cc05f0172))))) (q (q (q (q (w 0x42609d82af1572 0x340328a9b0ab5 0x1e0c08487750172 0x2e604d805f0276) (w 0x19454d81370575 0x33c041809b0f06 0x504030813b0172 0xacc0df806c8213)) (q (w 0x4243b382bb1536 0x26c02f8783060e 0x2e4067808304d6 0x26e0a080610276) (w 0x17c1f685730ea5 0x9ac04d87751572 0x504030813b0172 0x17240a6405f803a))) (q (q (w 0x164a030c05f0d7a 0x17e02f80610036 0x6c39181470a89 0xba2030c05f0dbe) (w 0x15543bf409b8476 0x17e02f86df00c2 0x1863ba83a300e1 0x17c3ba83a31489)) (q (w 0x5541c688ea80e3 0x293407440b9885a 0xfec1e4821b1612 0x1de402f87830f12) (w 0x229c03c80328213 0x217c48a81f48263 0x39c474877c8283 0x1234019414d81b2)))) (q (q (q (w 0x229c42480b8836f 0x7d603c87831206 0x112456b814d0939 0x217c05c84bd131e) (w 0x18b431888a71092 0x17c3c181f500e2 0x172403c801b0e46 0x2e62e0878f0ee6)) (q (w 0x5bc11f81910395 0x16a435981f3057e 0x26405780710c5a 0x185430d85ed099a) (w 0x1d0c2eb80030cee 0x39c3ba82db0eee 0x240c28f80bc8007 0x2294001808b0dbe))) (q (q (w 0x1e242c28131114e 0x10404481810b8a 0x116c432886d0472 0x6c391805f0f06) (w 0x1de43c6877300f2 0x8ac4c740038172 0xe4c0c084350982 0x4a435e80890076)) (q (w 0x11bc06c8a29024e 0x17c3c1802f056e 0x1e4246801b0e46 0x1de4001877d114a) (w 0x16c31140038172 0x1af403b8177038a 0x131c3c4821b0422 0xbc0db844f0b8a)))))) (q (q (q (q (q (w 0xa3c14f817d114a 0x18b45228a4f00e2 0xc2ff885f0c4a 0x17c3c187810eea) (w 0x1dcc05c878d00f2 0x9f2001c6210b92 0xdcc15b83ad011e 0x42202dcae9154e)) (q (w 0xebc226877d0672 0x24540a0805b0f0a 0x28cc31681b709f2 0x17c1d180e90942) (w 0x86c3c6800300f2 0xfc1d485c90eea 0x1e241e4801b0e46 0xe4c562405b8b8a))) (q (q (w 0x14843c3878507ea 0x121c200897709f2 0x113c0a084c70d16 0x1e400d872300be) (w 0x15c3c685c10f1e 0xea42e487750436 0x5f42e287890792 0x4c202bc8a700b6)) (q (w 0x15e1d48057091a 0xbd202dc2f70a35 0x1d4c02b87790b8a 0x15e3c685850f0a) (w 0x1e1c0f6835107f5 0x1c63c487830a46 0x82c27b81c50cf9 0x6b41a888ad041a)))) (q (q (q (w 0x1e2413384c905c6 0x229c03880570d7a 0x171402d87870f1e 0x11403c80030b82) (w 0x1e1402b86bd0ea6 0x230a001c78d0b0a 0x134c06b403d807a 0x143431840578f06)) (q (w 0x1e0c247849300ae 0x8d403340578f1a 0xf141e387890d7a 0x17041ec405b8f06) (w 0x18c2033c0e1056e 0x11641b1807189e2 0x4c1fb806701c2 0x1de15b84350146))) (q (q (w 0x22e1f982b707b1 0x261c3038089024d 0x22c25b84930ce2 0xe4c21b80670efe) (w 0xadc02f80f50e46 0x22e23a878307fa 0xd9c4c2801500e1 0x1c615b878308d6)) (q (w 0x1c603880d90115 0x1dfc1cd805b13ad 0x19c44583370ef2 0xd34005843701c2) (w 0xce42928393068e 0x1c4267807706e6 0x16e3c1805f0806 0x1dd2033c4af08b1))))) (q (q (q (w 0x26cc3c485c70382 0x19fc316862100be 0x17c09385ff10be 0x22405180670efe) (w 0x1e1c2688351086a 0x132419683330702 0x364267837300b6 0x2a9c380839308de)) (q (w 0x19e15b89610e46 0xbdc1c3832b1271 0x1d4a038c46f01b2 0x22403884d1038e) (w 0x10dc292805b00be 0x1dfc15b89610e46 0xe4c3c18067131e 0xe1c447875280ef))) (q (q (w 0x149403380771322 0x18c2033c2b7130a 0x1de15b843506a2 0x544c282150c61) (w 0x1c2045c2b700ee 0x1dfc04584d10a8e 0x2a439180f70006 0x19c03b80890146)) (w 0x17c2928393086e 0x26a033c2b700b6 0xb842be82bd0ade 0x1c63c7805f0ee6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312457168329756901889176383086632),(1,123707273224246),(7,102816619290738),(13,12215115830),(17,123159195344929),(18,7969898751338826875028),(20,65289410557456870878118033),(21,1581239),(23,1753174),(24,4746393368536256137195623459061777),(25,995415378846400626),(30,132503634886711),(33,864778000343892001),(35,13893034160),(36,1008889885924794401),(37,174),(42,932356186829086879),(43,626468692424752065670701531190),(44,15089733922307694649371),(45,8338914727844826202166),(47,12214255649),(48,16071133827027068109254517423618987061639810494432115656146954),(51,8117553798960311582774),(52,864778000343646241),(56,3501560035691172007377231989654040342161498138),(60,1491059),(61,450590),(62,14429708442),(63,86441553675610017862246425),(67,65289816399338940839149704),(72,10551893412126692392977),(74,15503999191),(79,86745039536134485736423450),(80,118210050777247),(88,15503646887),(89,8671010157771131052174),(93,37782879903088132489469969),(95,1026944424931295389),(97,4462667441651053929332178511077516),(99,102816485294234),(100,264946977058585738679398121486),(104,138553901629564),(105,15503646784),(110,8043618172539943247899),(113,1085494516071653521),(117,8892371077308252373008),(118,1277980),(119,68915524023598193443070102),(120,1058472920589443186),(123,8117553796211801309340),(129,1040432131049119801),(130,309514329630138465305336471574),(131,309521584070553912365539541018),(134,1008911879848984609),(135,4685689757393953241241532473016346),(136,1013393482733314071),(137,68915708536074926610923634),(140,14832607381),(141,1753209),(142,1950137255880548374),(143,544759510679549847462653173908),(150,8523382168583667310797),(152,121510666289334),(154,1040449723973427314),(156,34155991682703462462791694),(158,864778000343957537),(159,869298093518168209),(160,1022603762376443580140264611857),(168,102816082419832),(169,126458871070816),(170,118761685909711),(171,8855365002463449587776),(172,128656753508535),(173,102815948292238),(174,711652313672458273),(175,309519165923766794971609792538),(176,34155733468823776722993184),(177,297137347494716231541116469282),(179,15100985468),(180,9334894775044075135090),(182,8634044601033013788786),(183,109412398870107956041179215),(184,1876023),(185,102816619552927),(188,542281211494560396289652293646),(191,869295894763380881),(193,8301958157414907936913),(195,127558852731055),(196,8412728729038447386839),(197,711652308370792478),(198,542281209391555010140188172302),(199,7121285482350571135129),(201,13577312602188029632529),(203,1080969475833340048),(206,8670811988390866919538),(207,96768768680081),(209,544757696995631995089851752600),(210,8523413677836462268531),(211,15772115095),(218,126458468417626),(221,833262149740863630),(222,1080990919330291919),(225,1080990919330046118),(227,129205167054999),(228,37783101309053012942479389),(230,12550774955),(231,12987052816778924843040),(232,1008911880251703329),(234,8634058098081557733406),(235,131956899332279),(237,1135031363462160498),(239,1032479775902164654429017956383),(241,842269348190101534),(242,7564079388915934544008),(243,1053944579131490446),(244,981903480452710515),(247,1080994218401956011),(249,94905288935630121780789279),(251,5111711971772808855189187672096916),(252,119861197004915),(253,76171182140358783877128334),(254,37781108803955435071840270),(255,11585118263981107396634),(256,129205167054968),(258,8523229028602338467990),(263,127006882013353),(265,1085463728604979342),(266,1058472919313989746),(268,37783396411922745173442592),(273,69823841746828046554751146),(274,117269494288334069109948482),(278,1017933926738837618),(279,8043649714780571410522),(280,66497856833787026402918545),(284,7600878292668978028559),(288,927820696128839695),(289,100617462112370),(290,102816485367922),(291,102816619585650),(293,12215091228),(294,309519467786282299260091490318),(296,12214255646),(297,131956831862896),(299,15033966688),(300,1589821252104241226),(302,1008911880251441185),(303,128150416794022560659816468),(305,8670987648019868377263),(306,65289927295978364233457804),(307,127008761372847),(309,7969808679346279465096),(311,66497598520821549844570252),(313,4868332964279510029748641118535694),(315,1008893187614244897),(317,70428341721281187605495922),(319,1080966727188471920),(320,8265118744352747225239),(322,72846304054465343981478002),(323,16174219360),(324,240188176272882659873069162527),(331,1753281),(333,2535585955985303166299219354181646),(334,1062978720179241074),(337,14429905074),(339,711652310518538270),(340,945838393240854617),(341,309512515282083774287235506190),(342,11141234737),(347,120410953375858),(348,134155586650226),(356,9334903784442890092658),(366,11806956639297712128032),(367,8855419053355559501905),(369,127005405601937),(370,34155733468823776454246414),(372,134154512908402),(373,869297544567668850),(374,12765709902292852555850),(376,1139535512979595432),(378,131956899176623),(379,129208120270962),(383,1040432130981044275),(385,1085468127255675049),(388,134704402956403),(389,15705333875),(390,15771877406),(395,911220587444230069240163860512),(397,8265069192108837552161),(398,1139531116342124698),(404,70730204169238078947467406),(408,14430052505),(410,34458075608697675058839570),(413,8486466157489234174016),(414,118761685901495),(415,1053962173465280654),(416,1139545409791606890),(417,124808731189362),(420,1053956124741918895),(425,1040455772025577647),(428,53199119357155449502834830),(431,134705409843314),(432,8412710712440176369806),(433,1049459124130619506),(434,8523364137141049614489),(436,96218407903247),(437,10551803340134145040398),(438,68916852234211894783967389),(439,27506087995559712257204238),(442,76171182131349938308202610),(444,15772115115),(446,1441962),(447,119860996235379),(451,8634067138824709456076),(454,118211795902578),(455,120410819158130),(456,11409866894),(457,120411020517490),(460,129207784546474),(462,15436824666),(465,105565331324985),(466,138553901154425),(469,12322906976431257542726),(473,119861130453107),(474,1017931727581134962),(475,12885844032),(476,1085494518957351078),(481,8276094665860160089353458796740640),(486,129205166981262),(488,986406529451376754),(489,15436898419),(490,128655344058510),(491,131957033476273),(492,1135031365140103282),(493,132506655146159),(494,1085492868750647441),(495,842273746773524594),(496,131956899332271),(497,2398346975798534291481),(498,72543814295617704243101838),(500,1040428282691272873),(501,76170997645893153972699250),(503,12470512451469814947858),(504,68917073739273562312286415),(507,986407080079966322),(510,8338914727845095194738),(511,8486367051903113371681),(512,13577312604387052888081),(514,711654512695975969),(515,12765583798204147130397),(516,837770147146154099),(518,117570471175457090184601610),(519,9298176929482153582706),(521,114363102445713),(522,1135031362992357490),(523,1187983),(524,127008023134391),(525,12987070831177367224352),(526,19647110820264355939172366),(527,871610736541905742518072639502),(529,37782510941182860168790047),(536,102816686727282),(540,123314123386405015691821122),(541,8670811987839500271670),(542,96721149803507756529279007),(543,240186664709775268365698596889),(544,1040449725517127703),(554,12987016787981637378080),(555,846779546565165170),(558,842274297670320242),(560,986407080079573106),(562,121510397894811),(564,3579082724898160984081),(565,8412701704137785655410),(569,1753203),(576,1884275),(584,13825368142),(586,1026942225773822109),(591,1884389),(593,19647258430245742634549270),(594,309519165923789306921090285597),(595,129205167079578),(596,8670996659068286460018),(597,8634067138824910782578),(600,118211460325521),(601,34155991763778151360233489),(607,1012669107979486760398422941730),(610,837753097937174585),(613,12987052816778052313120),(614,194621209362531),(615,990912328974811250),(616,15705358563),(617,571997215002210520882378014834),(618,842273747041992818),(619,1035951072483721249),(620,871566008315838952282819870752),(625,127007485706321),(626,34155069282443883503108113),(628,109413957820530),(629,1085492866602901679),(630,1080990919330308294),(637,15705358442),(638,8523287577596651708530),(639,104576031409769848825667615),(641,1080990919330029743),(642,596756014607177867081553363110),(643,131957033337000),(645,8154429267762761384050),(647,131953946189936),(649,837770147750133875),(652,9298167939323516395550),(654,8338910223695779127410),(655,968391028141899890),(658,120410952818802),(659,127005875388566),(660,113813212414094),(661,37783211921949166198521888),(662,1139543212648317098),(663,101167352111263),(664,1491103),(665,1441943),(666,100617193595030),(667,8634062633025789968498),(668,100616052662417),(669,1499303),(670,104579868404599722252656671),(671,1135039063399170220),(672,129206173704365),(673,544759510679549847462653173900),(678,123705729663121),(679,41875225666782005104206695762565955729),(689,12885614656),(691,1008911880251736097),(694,36272091640008665855344691),(698,1080990916444282979),(699,13724918087124272185396),(700,1135009371148263485),(712,15436791990),(715,15053083658781287170102),(720,824246153520562329),(723,1020099166546597742856454406176),(724,3383611),(726,8043618185727237677083),(728,16979525728),(730,15436791929),(742,1751936541212688394),(744,1769950939722170378),(745,10200997912),(748,1842008533760098314),(749,1135026960918650973),(750,2892063),(753,3547451),(755,8412701700842472407194),(760,3449113),(761,3547417),(764,113811266068646),(765,12765556771658043711519),(766,1026937277300465809),(770,117661637238967),(771,3547423),(773,15034138720),(774,3187043),(775,8597025012095827361942),(776,11812520078),(777,127008090284191),(779,127007485984943),(782,309512515282083774287235506198),(783,13960339607),(786,3416379),(792,1884342),(795,3547457),(796,1058448728514674833),(797,113811198918822),(798,1040451374918820039),(799,1950094376806318112),(801,15052993570294320398402),(806,3481935),(815,3514715),(826,24181431311140196295327758),(828,9298140877039728304144),(830,34156139382775536758947882),(831,3416427),(832,34155069322960886986653713),(841,32342381650910976496189482),(842,8634058125027915120782),(844,112736502093620529255030818),(847,594245071879327059109264850984),(848,104576695564619044209549341),(849,86441553801713007995387935),(853,1059731987518848873676346228762),(857,3383659),(861,8375664079363223412878),(867,14362476560),(918,117658348314654),(922,126458467917914),(928,118211594469399),(938,1085492868750647503),(944,8523422700980246069390),(952,57128644878783260614418486),(957,15436333086),(971,14462634693044667080722),(1001,14362984526),(1006,15436726350),(1012,14631485530),(1014,15436611648),(1017,1026919682966642856),(1021,15436529779),(1041,106115288629401),(1046,1135006073687965820),(1050,16107069552),(1060,13893165238),(1061,12322934001327489499206),(1063,16108011632),(1064,125359158403281),(1065,29319845686869884500394006),(1066,1884374),(1068,126458870571104),(1071,3383583),(1074,10551947470165694996494),(1075,1013428126947156118),(1078,10551947470165694996502),(1079,1040432681274695830),(1081,15704965226),(1083,14631223386),(1086,8264979067335235330075),(1088,7121294485151041167390),(1089,14497276047),(1092,1026940026482163865),(1094,8412692695292820635790),(1095,1058448728514674830),(1101,15436562490),(1102,16107880560),(1103,16913318012),(1104,127007486197935),(1105,532377691032703401500782886926),(1106,1491031),(1107,1753270),(1109,1008911880251637793),(1110,127558852591791),(1113,968374535870169230),(1115,11806479192865622130736),(1117,16912924796),(1119,102266998014131),(1120,11806208973588706598929),(1121,12483739706),(1123,1044962122311065775),(1124,19647258394216945615552526),(1126,1139513522008596634),(1129,3514721),(1133,1040455773166624934),(1134,3383643),(1141,1026944424327389391),(1143,16913186940),(1144,13825917006),(1146,138550679928919),(1147,1040432131183337622),(1148,1139536064883155144),(1149,1026938926433222798),(1150,14315123807345938333762),(1151,14362820666),(1152,14362591262),(1153,123709622239385),(1154,12215107614),(1157,12886392896),(1158,15033876576),(1164,29319698112943135964528654),(1165,3416411),(1167,24181431293125797785845777),(1168,1085494517078286505),(1170,1040432130981970062),(1175,8486340030308973068315),(1176,3481969),(1180,127007553347726),(1181,62871706577752443885592712),(1182,968361341596418201),(1185,109411734719749163661615131),(1186,118209782366383),(1187,65289669010057027776749704),(1189,102816753819802),(1195,1134993975368638494),(1201,103916332564659),(1203,1058466322848465038),(1207,96218677321870),(1208,14020088508102268911676),(1211,13577366650333239574576),(1216,7084252354570109820987),(1217,968389380955103382),(1218,14430126247),(1219,8412710711340798935190),(1222,1013428127954157718),(1223,1026944424662982860),(1226,105565532823704),(1227,13355924648406880313355),(1228,1026944424931451080),(1230,837768498281513018),(1232,16107618416),(1233,1008893188151312417),(1235,264946977058585753522872246294),(1237,127007620407462),(1238,1292566082363932698),(1241,13356005721448725102666),(1242,32342381650910976496230442),(1243,29319698112917294823981078),(1244,29319698112917294823981070),(1246,10551803340134145040406),(1247,936845490254913676),(1248,1040449725517127830),(1249,12765709902292852490266),(1257,102816149790893),(1260,1058472916629209118),(1261,981886981401468955),(1268,981883686357368922),(1269,14497276114),(1270,127008761307319),(1285,1441253589946597408),(1295,8707921672962785788108),(1296,869297544366366874),(1298,1040450275608510671),(1302,1878069771875745852),(1304,8265123235304366096417),(1305,34155991687204313848217632),(1308,118211594076303),(1309,9298140900131283918875),(1310,127008090284215),(1314,11806479192865622130720),(1315,972895731106177177),(1316,1139536064882999453),(1319,11806479192865622065184),(1321,118207567044691),(1322,118761684885575),(1326,10551785325185745502233),(1327,127005942538393),(1328,102816753819818),(1329,8375664084311025746090),(1330,127008761233591),(1331,127005942538418),(1332,127008090284182),(1334,121510666354899),(1336,53199119357155448965939336),(1338,837765749569536142),(1343,123616834470152191827386402),(1344,282280554205729115229634494482),(1345,1026942225639629000),(1348,981868288160776281),(1349,833266548525547670),(1353,37782510941183411468107802),(1357,1026944424327389329),(1358,12987016787981905813536),(1359,1053944579802652841),(1363,990912328639144093),(1364,129203220455454),(1365,131957033476264),(1369,128104850071694),(1370,8634098642579275219111),(1371,8855364996965891448886),(1374,1040450275608486038),(1381,15385147569556775731260),(1382,309519165923789313519502458912),(1383,13356005721448725102634),(1384,1080990919329906854),(1386,65289853522512868277403784),(1387,69823878775441777262977166),(1388,98967590600824),(1390,13355924648408021327914),(1391,7121285486749087408281),(1393,8412728729038313152669),(1394,124806650757288),(1395,8412557571359201657000),(1399,1053969871388991654),(1400,132501755133982),(1414,1008905284121591904),(1419,67706967192906584519057504),(1420,10551803339584254976022),(1422,127007553347729),(1423,123315045737123898500644930),(1424,70730683775565250262589585),(1425,8855477611151603654824),(1427,279806791223248854758038175773),(1429,68917073739274662092333259),(1432,702645114417717281),(1451,1302671),(1453,118208171548705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e43a9863909a1 0x17c19c82e506a2 0x214c3a087230ef2 0x1c407a8723130a) (w 0x2a0c380850b01b2 0x16c15b849511f2 0x19c42f183c508ea 0x19c0c4877f08aa)) (q (w 0x17c21b87790f06 0x15c4c28aee80e3 0x104402d80ff095a 0x1c419683630312) (w 0x15e3c182b700ce 0xec4d9843b0f0d 0x1e3c1e8817906e6 0x15c380849701e6))) (q (q (w 0x1acc1e2805b0992 0x6243bf84550cca 0x261c02f84370ef2 0x1e0c15b8067065a) (w 0xbdc3c3405780e2 0x13243c789b30c62 0x2c6412840778f12 0x16c03b84970e02)) (q (w 0x199435986710c0e 0x1de40c4877f08aa 0x114436f805f086e 0x1c419689870112) (w 0x1dcc3c182b700ce 0x1c8a02bc78900ae 0x142c06c88530152 0x261c044805706e6)))) (q (q (q (w 0x1e241e28071065a 0x1dfc23a82b700be 0x1de43c180670312 0xb42e3806080af) (w 0x22436f81270256 0x119c1cb846b1112 0x18dc3bb87430f02 0x12dc33885f30c0e)) (q (w 0x17c3c181890efe 0x1c8c0338475086e 0x1d4a016c0570036 0x14944c286bd0426) (w 0xb428580d908d2 0x1de402b801b0e46 0x1e0c0c4877f056e 0xd82016c06708ea))) (q (q (w 0x19c3c188510a4a 0x21ba016c393005a 0x176c40c40579416 0x1861e384ba80b7) (w 0x19e2bc89810f7d 0x291a038c0a10095 0x5c43c14077889e 0x138426f849f118e)) (q (w 0x2b4289408b8096 0x26612c84b8811f 0x215404dc4290679 0xecc10a81588143) (w 0xe3c19b40af8c0a 0x187c294830b1356 0x22c00684f512ce 0x26c05080af0173))))) (q (q (q (q (w 0x1e4204dc0150026 0x1642033c0670af2 0x5400980b90136 0x2be10a85908143) (w 0xef419983890026 0xecc1fc8015001a 0x262050c09b0142 0x187c1de83bf06e6)) (q (w 0x104a04cc00d002a 0x2841c6842b0bfa 0xd0415c40bd8116 0x38605180a081af) (w 0x18ea04cc47b0131 0x92406b40e98a2e 0x17e42e18509032e 0xe340aa875501d2))) (q (q (w 0x26406840d78116 0xf9c0a980d7036a 0x4c10a80bd1346 0x10a4215800d077a) (w 0x38402581c70142 0x26c3fd40998136 0x145c1c840998132 0xef4009809911b6)) (q (w 0x266050842b001a 0x259a05ec58f00bd 0x2842158099001a 0x4c46d87fa8133) (w 0x26415b830b0136 0x3419f40d18142 0x3862df873e81af 0x264068842b01ad)))) (q (q (q (w 0xfc41dd40998142 0x284215800d067e 0xe32068c08b0132 0x2cc04588eb0ff6) (w 0x3402583bb077a 0x284215809b01a2 0x165401740998132 0x2ce05480988143)) (q (w 0x26c2c880b90d29 0x5404c80510026 0xecc05740b98166 0x4c00a80b90706) (w 0x6a009c09b0166 0x12a057c02f0b2a 0x10ac057405580aa 0x4c02a809b0132))) (q (q (w 0x4143c740138132 0x17c3bf877d0ee6 0xdfc01940558e46 0x26e04583368133) (w 0x23e2057c08b1111 0x22c4c740b38116 0x346045888c8173 0x66a06bc08b07d5)) (q (w 0x22c42840e98116 0x416045849481eb 0x2922084c08b11f5 0x22c3b0414d8116) (w 0x5c604585e682a7 0x1d520bbc08b1535 0x22c57341798116 0x6460458ad682fb)))))) (q (q (q (q (q (w 0x2caa0cbc08b0951 0x22c089419b8116 0x6d604584d28227 0x2b8a0dbc08b1331) (w 0x22c05f41c18116 0x71e04583dc817f 0x1fca0e5c08b06d9 0x22c2fe41ed8116)) (q (w 0x8ae045850483eb 0x3ba11ac08b09d5 0x22c13d40ef8116 0x8fe04582848473) (w 0x2af2045c08b0311 0x24e2009ca250026 0x62602986170aae 0x92619283230bf5))) (q (q (w 0x966192832305d9 0x1f3a13dc0530211 0xadc20c427d8b12 0xa6613e8777050b) (w 0xa7e3e185870f9d 0x16143e742998532 0xa6614c82a58f92 0x1f1a159c5870f85)) (q (w 0x89c10442bb8b8a 0xb0623d8218844f 0xacc13e8a3d0eed 0x11ec15d42e18f9e) (w 0x18f40d7821485cb 0x9f43bb80f101ae 0x1a4a078c2e10532 0xc94193832305ca)))) (q (q (q (w 0x1f2c14c87c50fa2 0x103a078c1c501e2 0x96415d42e194c6 0x1e4c45b862d11ba) (w 0xa3c106822105c2 0x1ea40d5823f0406 0x1f1413e87770056 0x3c43ac87d10532)) (q (w 0x16143e440f18b7e 0x3c607882a484b3 0x1f1c1e28049087d 0xac3d483230642) (w 0x3c43e6827d0eee 0x2b43bb42bb8dca 0xace3e782b304fa 0x1ddc15981af07bd))) (q (q (w 0x9663e7825904fa 0x1f22159c2f70a05 0x1614052844f157a 0x53c0a387c70dca) (w 0x1ea4192832306de 0x1f1413e87770056 0x1f0412c87930532 0x1ca20a3c7cf053e)) (q (w 0x1f0401d814700a2 0x1f240568152828f 0xa7c3e781470b0a 0x51e13e87770f82) (w 0x24943e881c503fd 0x39c01587a90b82 0x212c3e386610bc6 0x19343ac80f10f9a))))) (q (q (q (q (w 0xa643e282490cba 0xc840a382590f26 0xa9413e87770646 0x86c31b88c083ff) (w 0x118c38386c30cc2 0x4dc06c816b02ea 0xc9419180ab1166 0x3c43e6802b0f52)) (q (w 0xa643e282590f26 0x7fc394827d0eee 0x59404e812e82eb 0x1c1c45987c30576) (w 0x246c231840701b2 0xc843e3884b0c96 0x9643c983250646 0x1f340a382990f8a))) (q (q (w 0x1ddc0ff872901e2 0x5d414f412f84fa 0x29c099412f825e 0x37c38380d902d6) (w 0x924394832508c6 0xec1d8864b1236 0xc8c1908147025e 0x9643c982990f8a)) (q (w 0xaea099c27d0eee 0x9f43bb87c30b42 0x1c1c124872901b2 0x4cc192846301be) (w 0xa643e282590f26 0xec1d8864b1236 0xc8c1908147025e 0x58422387ce82cb)))) (q (q (q (w 0x59449e86e50092 0x1ca438381330f8e 0x118c12480d901be 0xec1d8864b1236) (w 0x9643c98147025e 0xa643e280f10f9a 0x1ea419283230642 0x12613e87770056)) (q (w 0x12602485830f9d 0x181c18983690255 0x112406840df8c6e 0x12a068c34b0026) (w 0x4be10a80f1835a 0x14fc0ca801715a1 0xe6414e85c505ee 0x4ce2e082f7025e))) (q (q (w 0x1704097863d01ad 0xccc1a78a1e81af 0x4be09782f701ae 0x170419985c506e9) (w 0x35c099812f0a2a 0x104072812881af 0x4be0d0822681cb 0xbcc21882e10095)) (q (w 0x1e8a099c45702d2 0xab402b414784fe 0x19c401d80890c6e 0x34c22a89b9136e) (w 0x131a02bc3c50356 0xce40b0416582ee 0x49a0b4c4350552 0x5143934175935a))))))) (q (q (q (q (q (q (w 0x5160ae86e30d82 0x1eba0aec2f70129 0x10d20cac7b11526 0x29a41a884ed0686) (w 0x51e0a3876a835b 0x26820ffc651083d 0x17740e74135826a 0x89e2e08840839f)) (q (w 0x1762124c44f085d 0x12447e42598092 0x9fe024864284fb 0x174214cc0490b99) (w 0x12402c429d8092 0xa7e0248b1e80b3 0x10e2152c0490819 0x1241e142a98092))) (q (q (w 0x12602482248577 0x199405a8101096d 0x2974300885f0be2 0x53c149808d07c6) (w 0x143c09a82528203 0x37609280dc826b 0x29b201ec2750079 0x6640d140998132)) (q (w 0x68e0d784088333 0x11ba0d7c5c51155 0x740f24225856e 0x94e114804a83cb) (w 0xa4e26883430831 0x25141498267113d 0x57444f42679176 0x2514477426784ce)))) (q (q (q (w 0x2a02170c04b048e 0x84a0d8c1b103ba 0x77602581ab009a 0xe12172c0450425) (w 0x183c2a08507065a 0xf4c27985c50a6a 0x98c0e9800f0406 0x14c00680110352)) (q (w 0x98e0d180d683a7 0xbb600681d30a25 0xbce0a2886710a9 0x21426181f701d9) (w 0x10cc01981fd071a 0x1dec133843510ce 0x90c17988551136 0xbb414685c10476))) (q (q (w 0xac0e980fd04c6 0x34008803b0352 0x13e029804f008a 0x14940e9c21510a9) (w 0x102402780110352 0x802006c00d0352 0x36006800f0b06 0x82414581bf01d1)) (q (w 0xa2c0d48a751516 0x360d4800d111e 0x74c00680ad08e5 0x6a400680ad002a) (w 0x13e0568108801b 0x265a084c00d0095 0x21b40a341d386f6 0x7de0a485ef10be))))) (q (q (q (q (w 0x51e39c80e7028d 0x6cc23c84770d3d 0x199418984b703c2 0xd6c42f825b0c5a) (w 0x51c4db81270946 0x5240fb80b7016a 0xac3dc84470e72 0xd41808122816b)) (q (w 0x9541ae8162816f 0x1994188831308aa 0x81443741478c5a 0x21b414e87968367) (w 0x87445541e181ca 0x7413541f7843e 0x1ec02f41fd8146 0x52601581490403))) (q (q (w 0x52401585d300bd 0x9b413082e88293 0x85617a804a840b 0x1e920a4c14904ad) (w 0x17240a4421d8b06 0x87e2e482568293 0x5fe18f817f162d 0x1b41ca817103f1)) (q (w 0x1144057803700c6 0x77c33341f9804e 0x211440587a5096a 0x162440c873d0bb6) (w 0xefc1ca817103f2 0x30c21b8451015e 0x42c06a8119022a 0xb4c17e80a3019a)))) (q (q (q (w 0x4fc01382b1031e 0x17c0a485c90466 0x20b2013c13b0056 0xc7c09082af006a) (w 0xbe417d882c8187 0x42c07e80c28217 0x4ec0a480270b86 0x45601a85428187)) (q (w 0x8bc18f82af13d2 0x2c3417d81148233 0x46423d817f055e 0x4ec0a485c90186) (w 0x220a061c475004e 0x45601a8123018a 0x3a208cc31f1046 0x4641ac8149055e))) (q (q (w 0x4ec18f8475004e 0x163c1fe41198292 0x48617c82fb15ca 0xac02f80c30232) (w 0x48402f40c3804e 0x3a208cc0270056 0x46418f82af004e 0x452090c1490276)) (q (w 0x741988a71020a 0x46418f81490242 0x3f42a741158276 0x10bc014840b029a) (w 0x3d449d4029823e 0x47c01480af0196 0x2640fa806c8053 0x8c4572406d822e)))))) (q (q (q (q (q (w 0x1b42e1841501fa 0x314060842f06fe 0xabc45f80290106 0x28c014c02b063e) (w 0x9c09d81490b92 0x41c56c406d822a 0x2b9420a80e7047a 0x8bc4b1810b133a)) (q (w 0xbf417c82fb1102 0x30c08a806d05a6 0x1b6013802b00be 0xabc07489d30095) (w 0x9c0a4806d15be 0x2b54217402784a6 0x2cc07b406d810e 0x21e15b83f7068a))) (q (q (w 0x3b204cc02b0401 0x264013821f0286 0x17c2c48276804f 0x9e2e480270056) (w 0x9622880a30049 0x9a04cc1f70095 0x12a013c14916b6 0x19e436540c18406)) (q (w 0x1ac1d080628187 0x2d5c09d813680c7 0x65c1ea406b8152 0x1a455389850a4a) (w 0x2a615b806b004e 0x74445581e5015d 0x9c09d84cf0152 0x2a6292839300d6)))) (q (q (q (w 0x704082845103a1 0x9c03483930152 0xcc408240a980d6 0x1ac01381d10ace) (w 0xd1c05188668197 0x32c24681b7027a 0x192065c06b004e 0x2e407bc037082e)) (q (w 0x113c09e8107828a 0x9c09d80cb098e 0x9bc0c1410b80d6 0x102405e4115806e) (w 0x3a408a80f3000e 0x7c00489bf0332 0x4f40a280370216 0x131c22784490172))) (q (q (w 0x2a403580270276 0x3dc05740a98196 0x22ac00e85670276 0x9c03580a903a2) (w 0x3a41a38946817b 0xd601b80350136 0xd4032c88300c9 0x7f406780d50106)) (q (w 0x22ac051801d017a 0x4ec05481d10ace 0x992054c06b004e 0xcc405f40bd8276) (w 0x4ec05e88ab098e 0x19205ec06b004e 0x51426380bf0042 0x9c09d80bd03a2))))) (q (q (q (q (w 0x7a411c406580d6 0xd1c010837102aa 0x5142638499017e 0x1ac013813b03a2) (w 0x45c01240218152 0xd2012c4c7017e 0x7f406a80cf0106 0x28c01288ab003a)) (q (w 0x9c09d80650042 0x74036402180d6 0x8409e80430146 0x8603580270276) (w 0x3da012c3ff1021 0x2bc2b388ab003a 0x1ac013813b089e 0x2140c140358042))) (q (q (w 0x74408380208087 0x9c01a813d0276 0x7ec1d3406580d6 0x45407e888f0716) (w 0x26fc0cc823701d2 0x19400f8009000a 0x70401b85c50962 0x5142e084490172)) (q (w 0x8401a81d1027a 0x1ac013813b0152 0x51443388aa800b 0x1c005806b004e) (w 0x7444c681768013 0x2c0038009003a 0x1e002806b004e 0x12a004ca690901)))) (q (q (q (w 0x2b403c400b9566 0x11244f5838d0012 0x1ac013814502ee 0x6fc0f64009800a) (w 0x12c00ec2090416 0x219c4418017003f 0x113c051826b01aa 0x2600480070276)) (q (w 0x6fc00bc19f0095 0x6fc04c80e88043 0x26c03181fd01aa 0x33c04188830662) (w 0x159c0e880070146 0x2409d80271156 0x84074403580d6 0x31405b812304d2))) (q (q (w 0xe8407a85670276 0x112c0e385cb015e 0x74401a80051156 0x86013800900d6) (w 0x6200bc0171155 0x3a400b805d0372 0x22ac0e385cb0602 0x159c09d80cd0102)) (q (w 0x1614012401783a2 0x16f4184835f09da 0x840668081002e 0x159c003813b084e) (w 0xe7c12e80f50146 0x112c0e385cb015e 0x74401a80051156 0x16013800900d6)))))))) (q (q (q (q (q (q (q (w 0x1421a835109ad 0x1ac00481d10146 0x34c4854005804e 0x262c1825c800f) (w 0xd2200bc1e30095 0xd3c19440198c0a 0xac4394021963a 0x9e110804a804b)) (q (w 0x12a01ac1130095 0x2a7c15a403787c2 0x18e0ce804a80bb 0x1ff2032c52f0095) (w 0x694591406b90fa 0x20600e886e80db 0x20e23d81cf0d45 0x217c303866503fd))) (q (q (w 0x2161e38091007e 0x26621084251231 0x6cc04040a3878e 0x84c12040818356) (w 0xa6c42240a98076 0xea40d580a90b7e 0x206412e87a50096 0x160c1db80791016)) (q (w 0xec04040b7824a 0x1e8405d80ea817b 0x39c51d88ff02ba 0xec109406b80d6) (w 0x11a43d086bf0192 0x1e9c0d5847b02ba 0x2fe3cd88ff1186 0x2432062c2f707b5)))) (q (q (q (w 0x1e3445d82db0582 0x2a406440cb9216 0x3361d4883900b6 0x33e14782ab04cd) (w 0x22436780c3134d 0xec01f80810426 0x3342c3802f019e 0x6ac069823f018a)) (q (w 0x16fc03580bf0196 0x211201fc03d016e 0x12a035c7bd049a 0x161c12e403f807e) (w 0xfc002802f024a 0xaf403984a2807f 0x13340e980590532 0x132c13e829f0c1a))) (q (q (w 0x18d42d486b311a6 0xa3c402830f0c5a 0x1d24273823f018a 0x1e6416d880b0ffe) (w 0x12c40684850906 0x16fc40682db0432 0x1ebc405879910ee 0x2dc01f87fd1462)) (q (w 0x2b4087403f824a 0x43a05bc04b00b3 0x171401f40bf8112 0x187417f81f2807f) (w 0x2fc43685ff0c4a 0xba05fc0e705b6 0x12a061c09702ba 0x1e9442280cb817e))))) (q (q (q (q (w 0x1e42df8583076e 0x33e040804a819b 0x23c43d580cb0fcd 0x32e2df803f0f2a) (w 0x56406ac2f713d9 0x3d606680cb01d7 0x14e1a580530775 0x2244db861d1035)) (q (w 0x2bc1c683a31382 0x14c1df83cf02f2 0x17140738013086e 0xefc220885281ef) (w 0x654029847b07ce 0x39c00984370f62 0x230c07b85c50f7e 0x3d406585bf019a))) (q (q (w 0x3d4050877280a7 0x32e21188188143 0x1872066c4230efd 0x32c0668295012e) (w 0x20c3d8409791ea 0x25c3ba87bf0f7a 0x3d401785bf0b8a 0x14e02580530142)) (q (w 0xd22041c5831015 0x12c3ea808301aa 0x14c43b8053007e 0x4942e2831a80a7) (w 0x4940ee81ae8107 0x229c01f80530106 0x102201fc053000a 0x12c23981ab015a)))) (q (q (q (w 0xd5c0b1405380f2 0xb5c16a89310326 0x247c2728603083a 0x1b54432821b0792) (w 0x20e3a880e70482 0x26e204bc5c10fcd 0x1b541f283cb0076 0x11ca050c4371032)) (q (w 0x6cc02e40cb800a 0x2240ae804b10de 0x49437a82a1016a 0x268440a880700a6) (w 0x17601f883f113a 0x21bc47b82930385 0x57402581ab016b 0x268444e805d014a))) (q (q (w 0x89a02ec053007e 0x1744d0804b017e 0x17601f87a3100e 0x1364066c0df0ce1) (w 0xddc0b440d5898a 0x23dc3d081c30686 0x6ac3d2815d10de 0x22405280d481eb)) (q (w 0x23fc02581ab01ea 0x152206ac7950f36 0x165a07ac3c5028e 0xb5407a8a7f0552) (w 0x24c431682dd05ae 0x26dc301885f08f2 0x9d4273886d10a6 0x12a07ac3c501ce)))))) (q (q (q (q (q (w 0xddc33a80bd817a 0x2f404c40f781ce 0x3dc41c815d005e 0x20641e280f50112) (w 0x26641487510fca 0xbdc056829311ed 0x161c017804b0a06 0xeaa04cc0d50132)) (q (w 0x57441c84ff14aa 0x180c21b891b0c9a 0x243443689b70bfe 0x2f646180e7114e) (w 0x19941d5835508a9 0x13fc32e88dd0c9a 0x964024865707de 0x19d423b8041054a))) (q (q (w 0x24c41c83770512 0x1d443c680bd0186 0x24341e288a51052 0x10646180e711e2) (w 0x169c25184bf04fd 0x11dc23c85a3088a 0x21b442989b710be 0x1d419a404981ce)) (q (w 0x199427f84550996 0x1d62ff885f1236 0x212c16a864d04bd 0xce4039806f14fe) (w 0x10cc51981e104fe 0x166c2d18447088a 0x2242c484370b3e 0xa2423c84770092)))) (q (q (q (w 0x14f421a406f878a 0x584332833911ba 0x11e403a806f08aa 0x5743c383770512) (w 0x1e043a180490112 0x230c1e280410b12 0x243447888a7114a 0x33422a40418132)) (q (w 0x202c3758a890542 0x12405280b48093 0x228a024c2b30356 0x23dc01d81c30686) (w 0x124044808110de 0x21dc16f804b0356 0x1043ea87fd0fd2 0x126159804a8083))) (q (q (w 0x174029803f0081 0x2e408a80428083 0x604263844f0892 0x26ca021c0d901ba) (w 0x49c2ff867f0aea 0xefc1e486bf0086 0x1e9c06b87a106ee 0xd9426240438b82)) (q (w 0xec156406f851e 0x194434b83ad12ee 0x1e9c021806f01be 0xfc02e81ab0b82) (w 0x35c3d083770066 0x10e02580530082 0x2a7c1a182490569 0x21bc0d988f70386))))) (q (q (q (q (w 0x1d6025806f8356 0x23fc02180938112 0x14c02080d7007e 0x170413388ee8087) (w 0x10c0298041017e 0xb6c04b40438096 0x217c049886c812f 0x1f4c04b82dd0c5a)) (q (w 0x35c01f80430f2a 0x1ba021c0530082 0x1fa402580d7015a 0x14c020803f0086) (w 0x1e3404f81668087 0x61428f816480df 0x21b437c80891206 0x1e34041806f00fe))) (q (q (w 0x1fe07388a711e2 0x1c042e081c90f1d 0xddc03f85890006 0x21dc47881311186) (w 0x10406b804310e6 0x10602984e700ba 0xfc021c0530091 0x1740ac804080bb)) (q (w 0x224040876e80ff 0x13401040818076 0x1af41e589b88043 0x2841f285890076) (w 0x243421b88491342 0x86010804a809b 0x39c4538013009a 0xaac0b3404d90ee)))) (q (q (q (w 0x344481803b0746 0x4c27682f7009a 0x21dc45388c31092 0x1fc0208053007e) (w 0x1447f4007800e 0x15b42d74041800e 0x197c35381f309fe 0x1a1434186b30bc6)) (q (w 0x12c28184c902de 0xb6c291815f08fe 0x227441c85c1108a 0xbc3e985870c16) (w 0x39c13a814f000a 0x1fe0d581e6809b 0x14c02080490099 0x143f4803f000e))) (q (q (w 0x14453403f800e 0x1401f88a68083 0x2c84025403f800e 0x1740a580050d8e) (w 0x17a01fc007007e 0xbc01f804d8b2a 0xbc2b18007000a 0x1022003c007000a)) (q (w 0x121425c403f8356 0x40c187405d8782 0x217c464862d041a 0x904422809105b6) (w 0x12a041c7e50daa 0x314025406d80da 0x229a021c04300a6 0xbdc003804307fa))))))) (q (q (q (q (q (q (w 0x624025404380a6 0x24e450804a8123 0x11cc38d80db016d 0x8742df80670b06) (w 0x11cc1a28a6480cf 0x2cc2528844812f 0x206441c871b078a 0x160c2488835012e)) (q (w 0x10c1858067043a 0x25a033c079000e 0x19c08280790616 0x4940048043000e) (w 0x19e21584088013 0x181c0958089007d 0x11b41b983b10ca2 0x36419c80a900ce))) (q (q (w 0x12c02c83530356 0x11cc248884505b6 0x87418585bf0b06 0x1e400380430012) (w 0xdac04089bc8013 0xb6416e862d10be 0xc2c036403f8f4a 0x32c03c80090086)) (q (w 0x9fc22182ba8013 0xeda02cc05d0996 0xc2c4f640098012 0x2600480790086) (w 0x17605783bf0259 0x1b5412083c70319 0x38c02540678fca 0xbc15b80670103)))) (q (q (q (w 0x28c04140979032 0x1e9407186d50482 0x20642df804b0fca 0x24092825d012e) (w 0x11403f4083800e 0x108404286c7008b 0xdcc4a14085805e 0x18dc359847105ba)) (q (w 0x15c338866501b2 0x1324142808508aa 0x1c6c2e58503092e 0x20c41f804b007e) (w 0x97400480070fca 0x20e440c87a5024a 0x2b44e0403f8086 0x56401f4057856e))) (q (q (w 0xf43c6403f8086 0x9e431f4083807e 0x10dc22a89b70ce2 0xb6425288bb010e) (w 0x1e94092871b01b6 0x21645383c50f1a 0xd444f582810869 0xadc2558387065a)) (q (w 0x199c16d8aca810f 0x11d424b8a9d108a 0x1e944538085010e 0x20fc3f288391032) (w 0x97400480070106 0x20e01f8043024a 0x4044db805d0df1 0x176009843701b6))))) (q (q (q (q (w 0x114433886370879 0x10dc23a8105096e 0xadc220805c810b 0x138a02ec78d114e) (w 0xc7406c89b70a4a 0x27040448013086e 0x27c0934087856e 0xb6c042822501b2)) (q (w 0x27040448087108a 0x1e344538013056e 0xfc041805d0e36 0x49412e87a51032) (w 0x12a01fc0070012 0xa14003405d80fe 0x1fe01f811b0012 0xb2022c0450095))) (q (q (w 0x1fc45340838b12 0xfc00480070106 0x20c453400980fe 0x26dc1df861e807f) (w 0x224009843701b2 0x242c00480d280ff 0x20e2e280098012 0x216021830b00da)) (q (w 0x6d2043c5c10011 0x22e244848b0116 0x1004022c0450d8d 0xb7429186331262) (w 0x23bc2c382db1072 0xbc3e988ff113a 0x10c0418087050a 0x20e0698007010a)))) (q (q (q (w 0x20c002814b0089 0x1dba022c0d30086 0x15c01785870032 0x1c0218045010a) (w 0x1182021c0790033 0x49c04481111206 0x22c11280d900de 0x229c461803f005a)) (q (w 0x1c02180190012 0x133a003c0191216 0xb445340098336 0x4c04580088087) (w 0x6402080068013 0x66047804a800f 0x226a022c0070901 0x39c1ce4057800e))) (q (q (w 0x20e003805700df 0x1c6c24b822510a9 0x21606d80d9108a 0xadc41b831d125d) (w 0x21406c85b50b0a 0x1c092808300ae 0x10dc4dc4083808a 0x72042c03b1106)) (q (w 0x6a44a2828b0486 0x21e025801d815a 0x1f9441f83c5010a 0x12a047c5b10117) (w 0x23c04bc0ad04f6 0x211431888550b7e 0x23e0418045000e 0x20441e280850039)))))) (q (q (q (q (q (w 0x213c3ee804b0b82 0x23c2df80070b0a 0x1c42a80450106 0x16d200ec0070c62) (w 0x740478007012e 0x23c1d280070c62 0x22c40c401d800e 0x2160b6804a8107)) (q (w 0x2064035803b010d 0x1ae40585ab0b8a 0x93c10882170001 0x189431681f3149e) (w 0x21b40ba85ff10be 0x607382db0c3a 0x7403581090105 0xea43d2880b01ce))) (q (q (w 0x77c143406b808a 0x20e16d886d0bfe 0x291452780730361 0x189431681f3057e) (w 0x39c16d85ff10be 0x4a401d804e8117 0x20a4041804f8116 0x9d43d2880b01ce)) (q (w 0x20fc02780008107 0x142403587e50106 0x18c413a8829008a 0x743d2880b01ce) (w 0x60038855000e 0x13e16d82c110b1 0x1ae44d85c50e6a 0x1ac025800d0b95)))) (q (q (q (w 0x1c00e80010b56 0x17fa000c0070c62 0x1874436859d145a 0x14f41ec400d85b6) (w 0x22435583b50cbe 0x17144278523001a 0x161440182db0b56 0x340ac87dc801b)) (q (w 0x2142c28803009e 0x15c03784d109f6 0x114000801d000e 0x1c318800710aa) (w 0x137426d85ae8003 0x21542928086801b 0x18c40008045000e 0x294c20d4001800e))) (q (q (w 0x217c48d866508be 0x1fb200ec47b0bfe 0x2152000c0070002 0x60008005000e) (w 0x11ca003c00510a9 0x170c02d40458032 0x13e12b83c510a6 0x6840ec81eb0051)) (q (w 0x12c1148209040e 0x92c36a803b02f6 0xddc59386810cea 0x30c04688390df2) (w 0x276c1e2804f0112 0x229c46188771342 0x95c01e858911e2 0xa62e481250056))))) (q (q (q (q (w 0x13e23d85c31175 0x1dfc02a85c7156d 0x15609285c30056 0x71412c80730585) (w 0x178c332820700b2 0x198446e803b0452 0x270c06480e50d7a 0x1e3c23d801d0176)) (q (w 0x1e1c1bb804b0b86 0x2243c688a702ba 0x1df42e4877f00aa 0x1dcc3c085ad0ef2) (w 0xa601580290e86 0xa402ac02b00f1 0x19c11482e28053 0xac01f88a7056e))) (q (q (w 0x12c2e4802904ae 0x15402140578b1e 0xa6015802900ae 0xf9c1b783730125) (w 0x54c4e0877d0076 0xa40448297005a 0x10e015877300aa 0x10dc015804f096d)) (q (w 0x217c332821f0026 0x229c016877d10da 0x1dcc02a80290086 0x47433840438056) (w 0x11d420884b70322 0x4c21b807f044a 0x95c15b89c10112 0x15401482970012)))) (q (q (q (w 0x12bc01080a08013 0x162441f834b0026 0x276c10f81bd05ee 0xa5c0218589007a) (w 0x2601480550012 0x14017802b0099 0x2601586310012 0x24015825100f6)) (q (w 0x4e456804a8013 0x12a010c96f0095 0x1aec02540299242 0x10e1f4804a807b) (w 0x12a026c1bb0095 0x298c025404f956a 0x15e31d804a80ab 0x12a02cc6390095))) (q (q (w 0x61c025405b8606 0x1ae115804a80cf 0x12a037c2350095 0x5cc025407381de) (w 0x20e1ed804a80ff 0x12a042c2230095 0x4bc025408b82a2 0x12e172804a811b)) (q (w 0x2d5c03383d70c21 0x255a047c61301e2 0x204bc0090002 0x403d40998012) (w 0x43bd407b8012 0x1cc02b409f8012 0x6c053853b008e 0x6a023c07b013e))))))))) (q (q (q (q (q (q (q (w 0x297c0c5407380f6 0x418640a1851e 0x29c06740a38012 0x28c02880730153) (w 0x1b403c40af808e 0x1b602380af0616 0x2be024801b13b1 0x1b405781590e45)) (q (w 0x1ec0048001008e 0x14402e80730167 0x11c03680af0166 0x17603d80090002) (w 0x1b65ab80a7026d 0x8e03d802300bd 0x1c8a028c0510151 0x2a603d80090002))) (q (q (w 0x24a00dc07b0036 0x1462049c0470706 0x1cfc16d852b0b8a 0x1c9404b80930142) (w 0x16fc004800101a6 0x14400d804700ba 0x11ca028c0470036 0x2c4028830b11b6)) (q (w 0x6c07580470036 0x17140114047808e 0x1cb2011c04700ba 0x2a400480010032) (w 0x1dec21b8a3c8033 0x11e39e8587005e 0x18dc49882ad062d 0x9cc338866b0076)))) (q (q (q (w 0xa140ea804708aa 0x1dec29d80090e4e 0xf1439e8587005e 0x2a439587390e62) (w 0x26401180a30032 0x114023c0730033 0xad40ec804c808b 0x2d5c043404d932a)) (q (w 0x1765ab80ce80a3 0x1941468243003d 0x6429d80a716ae 0x17200cc045008e) (w 0x2ac02e4045814e 0x65c102804c808f 0x2ac03b89831472 0x1ec004802d056e))) (q (q (w 0x27c240801910aa 0x136039809e805b 0x1f2032c16b00d9 0x13442a806501f6) (w 0xb6016809f0032 0x13600c80a70a99 0x160c55480ad00e9 0x1ec39e89010e46)) (q (w 0xb400480010032 0xb4047847280db 0xf24018407580da 0x23fc36388ef0b0e) (w 0x174055802f0fa6 0x13403a80490b82 0x64011807301a6 0x227200cc06d005a))))) (q (q (q (q (w 0x1b400c8789008e 0x240200cc02d00f6 0x240008019000a 0x1e0038018800b) (w 0x17c002813b0a71 0x172016c07b0032 0x24086802f813a 0x1403d801900be)) (q (w 0x2cc2018c02d000e 0xc40698065005e 0x17c0028007005a 0x12a002c07b0032) (w 0x1403d87230a76 0x382003c0090002 0xa4c04a4019948a 0x29429381a313b2))) (q (q (w 0x1cf408d807b0e46 0xb604f80090002 0x2439380190e49 0xa9c0304019800a) (w 0x6431a88d315e2 0x1c9c002802d0316 0x1c35c80230e56 0x12003c0090002)) (q (w 0x1404f81af0102 0x1ec00480010e46 0x14c2404001800e 0x6c42a800100a2) (w 0x140228000800b 0x10dc0a040018036 0x4e4259868b0676 0x1b0401d820d0a92)))) (q (q (q (w 0x3043d581571156 0x14ec02b8059079a 0x1ef43d887b509f2 0x18c4015850f0e4e) (w 0x172a002c00106f2 0x115c03182470592 0x1418386310902 0x5a002c00106f2)) (q (w 0x1e00084050286 0x2004c2450001 0xde4000401785de 0x6e07980008033) (w 0x2011c2cb0001 0xb34000402d859e 0xc61688000805f 0x2022c2470001))) (q (q (w 0xb140004047839a 0x13616380008093 0x2028c3df0001 0x1dc4000403d807a) (w 0x15e1e6800080a7 0x202cc15b0001 0x2984000405d9296 0x1860be800080bf)) (q (w 0x2031c45d0001 0x76c000405580aa 0xd601a800080cb 0x2036c4d50001) (w 0x72c0004073894e 0x1de510800080eb 0x203dc2f10001 0x3c000406b80d6)))))) (q (q (q (q (q (w 0x1f62748000801f 0x2040c4fd0001 0x183c000408785d6 0x1fe03f8000811f) (w 0x2049c51d0001 0x2140004095834e 0x25e0638000810b 0x2045c08b0001)) (q (w 0x4cc000407180e2 0x27617080008133 0x204fc1350001 0x840744001919a) (w 0x1a010c09700b2 0x8b442a405981fe 0x18c42688481008a 0x1ec2964005800a))) (q (q (w 0x25429d828280f7 0x8c03d830500be 0x1d41be802700c2 0x8e015801900b6) (w 0x134424085bf00c9 0x1600286310046 0x1204036809901f1 0x8e31880050032)) (q (w 0x120402282a30125 0x18c4002802309a2 0x140388854800b 0x1de2011c5c1000b) (w 0x1e1c380878f0d42 0x12001c77d0006 0x192002c6310212 0x134431880230902)))) (q (q (q (w 0x160c0454005800a 0xae10a80048047 0x21dc47880531599 0x162401f89a11176) (w 0x13c02c86110116 0x10540768257004a 0x21c03b85c90632 0xbc16980730b86)) (q (w 0x21dc23e89b4804b 0x243443988f10a6e 0xae41f384c9114e 0x42dc80ed05d2) (w 0x9401780730b96 0x714023802b00f2 0x15dc3a886988003 0x16bc2c4829108fe))) (q (q (w 0xc44001800d12e2 0x18dc32f86a7061e 0x144434286830d66 0x14dc291887706ee) (w 0x268445d887311e2 0x42e088a71216 0xbc1698073120a 0x11c0158079004a)) (q (w 0x60188041038a 0x6b41a8820f0a65 0x12403c8035114e 0x302001c001000a) (w 0xb40f8800d81e2 0x83a012c0050006 0x3a401080430022 0x1e40008009004a))))) (q (q (q (q (w 0x12000c003000a 0xa2001c0010122 0x229a004c08d0022 0x1e400c80030a6e) (w 0xe41d3809a8043 0x12c280854b0aa2 0xba41c680f100ce 0x11c002801704e2)) (q (w 0x5c00480e8802f 0x11c00080050066 0x641c58079005e 0xe0018021114e) (w 0x1402480090069 0xe00080790006 0xc04b806f0019 0xaa000c0050002))) (q (q (w 0x2aaa001c0050122 0xe4c29280670016 0x2603c8005114e 0x1a2c01d82ad0a91) (w 0x2b741bb86b30cea 0x21cc4788877078a 0x132427b8905121a 0x27c078803700ce)) (q (w 0x6400081c501b2 0x1e400285c10006 0xf2001c8a70012 0x181c10681290076) (w 0x2b3c29186850cfa 0x13dc48288bb10e6 0x71401b80670992 0x406c809f0032)))) (q (q (q (w 0x229c0018079000a 0x19c2a9803c8007 0xc45380830a4a 0x4a2004c00500f2) (w 0x22ec43b890d003a 0xf4299803b120a 0x36404180670aa6 0xc2df85c50002)) (q (w 0x64538009000a 0x3b42e4800704ad 0x2001c01b00d2 0x154c00940018082) (w 0x261c88011000f 0x13cc1eb8883114d 0x3c41be83910022 0xdf2005c0050002))) (q (q (w 0x2c00280f10012 0x8c02b40018002 0x405881d70616 0x3c00f4009800a) (w 0x2e058806300ba 0x3b417384a31201 0x16f400d8003013a 0xcb419781ef07f2)) (q (w 0x814136850708ca 0x1f400f808109e6 0x2c06c804d001e 0x214044828f0546) (w 0xbdc022805100c6 0x2c406981d70012 0x23a001c0050002 0xc2c2778a65002a))))))) (q (q (w 0x40588019008e 0x1541dc4009800a 0x304035802714ce 0x400180b10012) (w 0x1c2994009800a 0xc004805100fa 0x600280010162 0x807f0a62)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h67 h69 h73 h95 h97 h124 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4126,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3463⟩,⟨Z497,Z1381,Z2339,Z3806⟩,⟨Z690,Z1546,Z2679,Z3944⟩,⟨Z818,Z1886,(R Z3017 u124 124),Z4042⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4144,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1212,(R u59 Z2180 59),Z3582⟩,⟨(R u67 Z546 67),Z1413,Z2375,Z3861⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),Z2753,(R Z3963 u23 23)⟩,⟨Z950,(R u98 Z1944 98),(R u59 Z3080 59),Z4060⟩⟩,⟨⟨⟨Z315,Z4164,Z315,Z315⟩,Z1262,Z2233,Z3639⟩,⟨Z605,(R Z1472 u61 61),(R u128 Z2478 128),Z3903⟩,⟨Z780,Z1778,Z2859,(R Z3981 u23 23)⟩,⟨(R u82 Z1009 82),Z2013,(R u128 (R u127 Z3293 127) 128),Z4079⟩⟩,⟨⟨Z399,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z630,Z1510,(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨Z796,(R u98 Z1827 98),Z2947,(R Z4025 u23 23)⟩,⟨(R u18 Z1087 18),Z2055,Z3337,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4130,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3488⟩,⟨Z512,(R Z1391 u123 123),Z2356,Z3823⟩,⟨Z702,Z1617,Z2700,Z3949⟩,⟨Z829,(R (R Z1903 u69 69) u97 97),(R u63 (R u59 Z3025 59) 63),Z4046⟩⟩,⟨⟨⟨Z185,(R Z4149 u124 124),Z185,Z185⟩,Z1216,Z2200,Z3596⟩,⟨(R u67 Z556 67),Z1425,Z2379,Z3874⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1720 34),Z2778,Z3967⟩,⟨(R u67 Z960 67),Z1958,(R Z3097 u64 64),Z4065⟩⟩,⟨⟨Z334,(R (R Z1282 u73 73) u81 81),Z2250,Z3680⟩,⟨Z610,Z1490,Z2488,Z3908⟩,⟨Z784,(R u67 Z1782 67),(R (R Z2884 u55 55) u64 64),Z3997⟩,⟨Z1043,Z2021,(R u128 (R u127 Z3300 127) 128),Z4091⟩⟩,⟨⟨Z403,(R u82 Z1325 82),Z2320,Z3760⟩,⟨Z637,Z1519,Z2623,Z3929⟩,⟨Z806,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),(R Z4029 u23 23)⟩,⟨(R u82 Z1103 82),Z2065,Z3412,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4135,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1197,(R u98 Z2154 98),Z3496⟩,⟨Z522,Z1395,Z2362,Z3829⟩,⟨Z707,(R (R Z1630 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3954⟩,⟨(R u18 Z894 18),(R u34 Z1918 34),(R u63 (R u59 Z3035 59) 63),Z4050⟩⟩,⟨⟨⟨Z249,Z4154,Z249,Z249⟩,Z1224,(R Z2220 u123 123),Z3616⟩,⟨Z568,Z1437,Z2446,Z3879⟩,⟨(R Z772 u111 111),(R u98 Z1737 98),Z2783,Z3972⟩,⟨(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),(R (R Z3200 u61 61) u64 64),Z4070⟩⟩,⟨⟨(R u67 Z344 67),(R u18 Z1296 18),Z2258,Z3688⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3914⟩,⟨Z788,(R u67 Z1792 67),(R u128 Z2902 128),(R Z4013 u124 124)⟩,⟨Z1058,Z2041,Z3319,Z4101⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z648,Z1533,(R Z2644 u123 123),Z3934⟩,⟨Z810,Z1850,Z2966,(R Z4033 u23 23)⟩,⟨(R u82 Z1113 82),Z2091,Z3434,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4139 u124 124),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1201,Z2166,Z3553⟩,⟨(R Z536 u3 3),Z1406,Z2368,Z3849⟩,⟨Z716,(R u128 Z1647 128),(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R u59 Z3073 59),Z4055⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4160 u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1234,Z2224,Z3620⟩,⟨Z594,Z1455,(R (R Z2459 u47 47) u64 64),Z3897⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2800,Z3977⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u128 Z3216 128),Z4075⟩⟩,⟨⟨Z379,(R u18 Z1303 18),(R Z2275 u124 124),Z3733⟩,⟨Z618,Z1503,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z792,(R u34 Z1810 34),(R Z2908 u119 119),(R Z4020 u23 23)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2047,Z3327,Z4106⟩⟩,⟨⟨(R u1 Z424 1),(R u59 Z1351 59),Z2331,Z3774⟩,⟨(R (R Z666 u69 69) u73 73),Z1538,Z2652,(R Z3938 u124 124)⟩,⟨Z814,Z1867,Z2997,Z4038⟩,⟨(R u82 Z1120 82),(R (R Z2112 u73 73) u97 97),Z3456,(R Z4122 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4127,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3464⟩,⟨Z498,(R Z1388 u95 95),Z2341,Z3808⟩,⟨Z694,Z1548,Z2680,Z3945⟩,⟨Z820,Z1892,(R u63 (R u59 Z3019 59) 63),Z4043⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4145,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1213,(R u59 Z2186 59),Z3589⟩,⟨(R u67 Z547 67),Z1418,Z2376,Z3866⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),Z2755,Z3964⟩,⟨(R u67 Z951 67),(R u98 Z1948 98),(R u59 Z3081 59),Z4061⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z4165 u124 124),(R u67 Z331 67),(R u67 Z331 67)⟩,Z1265,Z2235,Z3641⟩,⟨Z606,(R (R Z1473 u31 31) u61 61),(R u128 Z2480 128),Z3904⟩,⟨Z781,(R u67 Z1779 67),(R (R Z2880 u55 55) u64 64),Z3983⟩,⟨(R u82 Z1011 82),Z2016,(R u128 (R u127 Z3294 127) 128),Z4081⟩⟩,⟨⟨Z400,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨Z632,Z1513,(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨Z797,(R u98 Z1828 98),Z2948,(R Z4026 u23 23)⟩,⟨(R u18 Z1088 18),Z2056,Z3339,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4131 u124 124),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3489⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),Z2357,Z3826⟩,⟨Z703,Z1623,Z2710,Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1904 u69 69) u97 97),(R u63 (R u59 Z3029 59) 63),Z4047⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4150 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1217,Z2211,Z3613⟩,⟨Z557,Z1426,Z2380,Z3875⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2779,Z3969⟩,⟨Z961,(R (R Z1979 u47 47) u55 55),Z3177,Z4067⟩⟩,⟨⟨Z335,(R (R Z1286 u73 73) u81 81),Z2253,Z3682⟩,⟨Z611,(R (R Z1495 u95 95) u125 125),Z2511,Z3909⟩,⟨Z785,Z1789,(R u128 Z2896 128),Z4005⟩,⟨(R Z1046 u23 23),Z2031,(R u128 (R Z3316 u124 124) 128),Z4093⟩⟩,⟨⟨Z404,(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3761⟩,⟨Z638,Z1527,Z2636,Z3930⟩,⟨Z807,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),(R Z4030 u23 23)⟩,⟨(R u82 Z1107 82),Z2070,Z3424,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4136,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1198,(R u98 Z2157 98),Z3521⟩,⟨Z524,Z1400,Z2363,Z3830⟩,⟨Z713,(R (R Z1631 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 (R u59 Z3036 59) 63),Z4051⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,Z1225,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z587,(R Z1442 u124 124),Z2448,Z3881⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1739 98),Z2787,Z3974⟩,⟨(R u18 Z982 18),Z1985,(R (R Z3201 u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u67 Z345 67),(R u18 Z1297 18),Z2262,Z3697⟩,⟨Z615,Z1500,(R (R Z2538 u81 81) u97 97),Z3915⟩,⟨Z789,Z1799,(R u128 Z2903 128),(R Z4017 u23 23)⟩,⟨Z1064,Z2042,Z3321,Z4103⟩⟩,⟨⟨(R u1 Z420 1),Z1337,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z654,Z1534,(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨Z811,Z1852,Z2977,Z4034⟩,⟨(R u82 Z1114 82),Z2093,Z3439,Z4119⟩⟩⟩,⟨⟨⟨⟨Z159,Z4140,Z159,Z159⟩,Z1202,Z2170,Z3560⟩,⟨(R u67 Z543 67),Z1407,Z2370,Z3854⟩,⟨Z718,(R u128 Z1650 128),(R (R Z2748 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1938 98),(R u59 Z3074 59),Z4056⟩⟩,⟨⟨⟨Z300,Z4161,Z300,Z300⟩,Z1235,Z2228,Z3632⟩,⟨Z598,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),(R Z3900 u23 23)⟩,⟨Z777,Z1763,Z2801,Z3978⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u128 Z3217 128),Z4076⟩⟩,⟨⟨Z386,(R u18 Z1305 18),Z2276,Z3735⟩,⟨Z621,Z1504,(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨Z793,(R u34 Z1812 34),Z2912,(R Z4022 u23 23)⟩,⟨Z1076,Z2052,Z3328,Z4107⟩⟩,⟨⟨(R u1 Z426 1),(R u59 Z1357 59),Z2332,Z3800⟩,⟨(R (R Z669 u69 69) u73 73),Z1540,Z2664,Z3939⟩,⟨Z815,Z1868,Z2998,Z4039⟩,⟨(R u82 Z1121 82),(R (R Z2115 u73 73) u97 97),Z3458,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4128,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R Z1178 u119 119),(R u34 Z2132 34),Z3465⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1389 u95 95) u123 123),Z2343,Z3809⟩,⟨Z695,Z1552,Z2683,Z3946⟩,⟨Z821,(R (R Z1900 u69 69) u97 97),(R u63 (R u59 Z3023 59) 63),Z4044⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4146,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1214,(R u59 Z2190 59),Z3591⟩,⟨Z548,Z1421,Z2377,Z3868⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),Z2767,Z3965⟩,⟨Z952,(R u98 Z1949 98),Z3085,(R Z4063 u124 124)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4167 u124 124),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1268,Z2240,Z3644⟩,⟨Z607,Z1478,(R u128 Z2481 128),Z3906⟩,⟨Z782,Z1780,(R (R Z2881 u55 55) u64 64),Z3985⟩,⟨Z1023,Z2019,(R u128 (R u127 Z3298 127) 128),Z4083⟩⟩,⟨⟨Z401,(R u82 Z1322 82),Z2309,Z3758⟩,⟨Z633,Z1515,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z804,(R u98 Z1829 98),Z2958,(R Z4027 u23 23)⟩,⟨(R u18 Z1089 18),Z2063,Z3341,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4132,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1182,(R u98 Z2151 98),Z3491⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),Z2359,Z3827⟩,⟨Z704,(R (R Z1628 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u63 (R u59 Z3030 59) 63),(R Z4048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4152,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨(R u67 Z558 67),Z1428,Z2381,Z3877⟩,⟨Z751,(R u98 Z1735 98),Z2781,Z3970⟩,⟨(R u67 Z962 67),(R (R Z1982 u47 47) u55 55),(R (R Z3198 u61 61) u64 64),Z4068⟩⟩,⟨⟨Z336,Z1288,Z2254,Z3684⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),Z2512,Z3912⟩,⟨Z786,(R u67 Z1790 67),(R u128 Z2899 128),Z4007⟩,⟨Z1051,Z2039,Z3317,Z4095⟩⟩,⟨⟨Z405,(R u82 Z1329 82),(R Z2324 u111 111),Z3762⟩,⟨Z639,Z1529,(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨Z808,(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),(R Z4031 u23 23)⟩,⟨(R u82 Z1108 82),Z2077,Z3427,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4137,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1199,(R u98 Z2160 98),Z3524⟩,⟨Z525,Z1401,Z2364,Z3831⟩,⟨Z714,(R Z1632 u64 64),Z2736,Z3956⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R u63 (R u59 Z3037 59) 63),Z4053⟩⟩,⟨⟨⟨Z287,(R Z4156 u124 124),Z287,Z287⟩,Z1227,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z588,(R Z1446 u124 124),(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1740 98),Z2788,Z3975⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R u128 Z3214 128),Z4073⟩⟩,⟨⟨Z346,(R u18 Z1299 18),Z2267,Z3703⟩,⟨Z616,Z1501,(R (R Z2539 u81 81) u97 97),(R Z3916 u124 124)⟩,⟨Z790,(R u34 Z1801 34),Z2904,(R Z4018 u23 23)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2043,Z3323,Z4104⟩⟩,⟨⟨(R u1 Z421 1),Z1341,Z2329,Z3767⟩,⟨Z660,Z1535,(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨Z812,Z1854,Z2978,Z4035⟩,⟨(R u82 Z1115 82),Z2096,Z3445,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4141,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1210,(R u59 Z2173 59),Z3561⟩,⟨Z544,Z1411,Z2371,Z3857⟩,⟨Z719,(R u128 Z1651 128),(R (R Z2750 u119 119) u125 125),Z3960⟩,⟨Z948,(R u98 Z1942 98),(R u59 Z3075 59),Z4058⟩⟩,⟨⟨⟨Z302,Z4162,Z302,Z302⟩,Z1248,Z2229,Z3633⟩,⟨Z601,(R (R Z1470 u31 31) u61 61),(R u128 Z2473 128),Z3901⟩,⟨Z778,(R Z1770 u3 3),Z2802,(R Z3979 u124 124)⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R Z3228 u125 125),(R Z4077 u124 124)⟩⟩,⟨⟨Z389,(R u18 Z1308 18),(R (R Z2297 u47 47) u61 61),Z3738⟩,⟨Z622,Z1507,(R u34 (R u18 Z2561 18) 34),(R Z3922 u23 23)⟩,⟨Z794,(R u34 Z1813 34),Z2922,(R Z4023 u23 23)⟩,⟨(R u18 Z1077 18),Z2053,Z3333,Z4108⟩⟩,⟨⟨Z460,Z1369,Z2333,Z3801⟩,⟨(R (R Z670 u69 69) u73 73),Z1542,Z2665,Z3940⟩,⟨Z816,Z1880,Z3001,Z4040⟩,⟨Z1156,(R (R Z2116 u73 73) u97 97),Z3460,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4129,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3467⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1390 u95 95) u123 123),Z2345,Z3813⟩,⟨Z701,Z1606,(R Z2699 u124 124),Z3947⟩,⟨Z828,(R (R Z1901 u69 69) u97 97),(R u63 (R u59 Z3024 59) 63),Z4045⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1215,Z2198,Z3595⟩,⟨(R u67 Z555 67),Z1423,Z2378,Z3873⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2768,Z3966⟩,⟨(R u67 Z953 67),Z1955,Z3091,Z4064⟩⟩,⟨⟨(R u67 Z333 67),Z1274,Z2242,Z3651⟩,⟨Z609,Z1481,(R Z2483 u111 111),Z3907⟩,⟨Z783,(R u67 Z1781 67),(R (R Z2883 u55 55) u64 64),Z3995⟩,⟨Z1032,Z2020,(R u128 (R u127 Z3299 127) 128),Z4085⟩⟩,⟨⟨Z402,(R u82 Z1323 82),Z2311,Z3759⟩,⟨Z634,Z1516,Z2594,Z3928⟩,⟨Z805,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),(R Z4028 u23 23)⟩,⟨(R u18 Z1095 18),Z2064,Z3399,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4134,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1196,(R u98 Z2152 98),Z3495⟩,⟨Z519,Z1394,Z2361,Z3828⟩,⟨Z706,(R (R Z1629 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),(R u63 (R u59 Z3031 59) 63),Z4049⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4153,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1222,(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z565,Z1432,Z2435,Z3878⟩,⟨(R Z771 u95 95),(R u98 Z1736 98),Z2782,Z3971⟩,⟨(R u67 Z963 67),(R (R Z1983 u47 47) u55 55),(R (R Z3199 u61 61) u64 64),Z4069⟩⟩,⟨⟨(R u67 Z343 67),(R u18 Z1290 18),Z2256,Z3686⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),Z2525,Z3913⟩,⟨Z787,(R u67 Z1791 67),(R u128 Z2900 128),Z4009⟩,⟨Z1053,Z2040,Z3318,(R Z4099 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z647,Z1532,(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨Z809,(R u98 Z1841 98),Z2965,(R (R Z4032 u23 23) u124 124)⟩,⟨(R u82 Z1109 82),Z2088,Z3432,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4138,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1200,(R u98 Z2161 98),Z3525⟩,⟨Z531,Z1404,Z2365,Z3832⟩,⟨Z715,(R u128 Z1645 128),Z2745,Z3957⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R u59 Z3042 59),Z4054⟩⟩,⟨⟨⟨Z288,Z4157,Z288,Z288⟩,Z1230,Z2223,Z3619⟩,⟨Z590,Z1447,(R (R Z2458 u47 47) u64 64),Z3896⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3976⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),(R u128 Z3215 128),Z4074⟩⟩,⟨⟨Z353,(R u18 Z1302 18),(R Z2270 u124 124),Z3706⟩,⟨Z617,Z1502,(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨Z791,(R u34 Z1802 34),(R u128 Z2905 128),(R Z4019 u23 23)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2044,Z3325,Z4105⟩⟩,⟨⟨(R u1 Z423 1),(R u59 Z1345 59),Z2330,Z3773⟩,⟨(R (R Z665 u69 69) u73 73),Z1536,Z2647,Z3937⟩,⟨Z813,Z1866,Z2989,Z4036⟩,⟨(R u82 Z1119 82),Z2102,Z3452,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4142,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1211,(R u59 Z2178 59),Z3568⟩,⟨Z545,Z1412,Z2374,Z3860⟩,⟨Z720,(R Z1653 u95 95),(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨(R u67 Z949 67),(R u98 Z1943 98),(R u59 Z3079 59),Z4059⟩⟩,⟨⟨⟨Z309,(R Z4163 u124 124),Z309,Z309⟩,Z1259,Z2230,Z3635⟩,⟨Z604,(R (R Z1471 u31 31) u61 61),(R u128 Z2477 128),Z3902⟩,⟨Z779,Z1777,Z2805,Z3980⟩,⟨(R u82 Z1007 82),Z2011,(R u128 (R u127 Z3292 127) 128),Z4078⟩⟩,⟨⟨Z395,Z1311,(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z628,Z1509,(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨Z795,(R u98 Z1826 98),Z2946,(R Z4024 u23 23)⟩,⟨(R u18 Z1083 18),Z2054,Z3335,Z4109⟩⟩,⟨⟨(R Z484 u2 2),Z1370,Z2335,Z3803⟩,⟨Z671,Z1545,Z2671,(R Z3943 u23 23)⟩,⟨Z817,Z1881,(R Z3015 u124 124),Z4041⟩,⟨Z1158,Z2117,Z3462,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
