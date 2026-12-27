import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1305694 : Store4 := (node (node (node (node (node (lf 155655) (lf 1071953480082866342) (lf 67626206978131) (lf 3293443)) (node (lf 113810124972175) (lf 1432179320012783646) (lf 15101321435) (lf 3457359)) (node (lf 32437673615371) (lf 5436448781) (lf 62129454243881) (lf 3539327)) (node (lf 2214846481) (lf 63228026216531) (lf 111830139851395719213367346) (lf 133054732320846))) (node (node (lf 13355901063) (lf 16174686353) (lf 999919527894007962) (lf 3490077)) (node (lf 6493974569610265067656) (lf 118211393167559) (lf 106390194929471084095537184) (lf 3440993)) (node (lf 120407194820747) (lf 131405666967755) (lf 1071986469458690218) (lf 95667980976156)) (node (lf 19596214312) (lf 1089990970819895442) (lf 16913441010) (lf 1785946))) (node (node (lf 10403029131) (lf 1531963) (lf 123709890977997) (lf 3359023)) (node (lf 7748434236364146507923) (lf 14564335817) (lf 1859683) (lf 3285391)) (node (lf 103914654638235) (lf 44535523155985) (lf 16175177933) (lf 119857371365406)) (node (lf 12550791339) (lf 9003002018649834406036) (lf 8255135803) (lf 138554169589866))) (node (node (lf 918820095555379338) (lf 68723570860085) (lf 8265136760400524181660) (lf 3350935)) (node (lf 118208171532423) (lf 12175328519691929477130) (lf 13208400238713586335814) (lf 3252619)) (node (lf 88521357615255) (lf 132505178595473) (lf 13577380161132188991568) (lf 113262180548666)) (node (lf 1548429) (lf 999917878962176198) (lf 1007735) (lf 1548429)))) (node (node (node (lf 1204363) (lf 1450033) (lf 67626072694811) (lf 3482023)) (node (lf 96217938911367) (lf 12617908384) (lf 14967070935) (lf 3342675)) (node (lf 87421711769747) (lf 14832738507) (lf 15638249672) (lf 102264245534736)) (node (lf 6509830173) (lf 12470512451469814947858) (lf 134706483585203) (lf 123159664394326))) (node (node (lf 2751602697) (lf 1378164161628233746) (lf 53332555816989) (lf 3440927)) (node (lf 1204243) (lf 127008023109831) (lf 123710025212121) (lf 3539297)) (node (lf 6862900449933387776138) (lf 131405532717255) (lf 1071985919098699946) (lf 119857237147676)) (node (lf 1324114368224616454) (lf 7852433491) (lf 7986896983) (lf 131956428636256))) (node (node (lf 11476885643) (lf 94905178124558541550600218) (lf 121510733455517) (lf 3522863)) (node (lf 14228299922) (lf 14564270217) (lf 15705358563) (lf 3482023)) (node (lf 8117414157133615939732) (lf 62127843434513) (lf 16175194343) (lf 131951999451166)) (node (lf 15772115115) (lf 65426915254295) (lf 114852675792889672658288700) (lf 1982578))) (node (node (lf 43432789811215) (lf 1548475) (lf 9298167940976408625308) (lf 3227973)) (node (lf 5972877333) (lf 129207314800843) (lf 128108608413863) (lf 3219847)) (node (lf 122606352326799) (lf 132506252353737) (lf 13577380161131920359472) (lf 126456320278586)) (node (lf 1433647) (lf 999917328870719638) (lf 974911) (lf 1433647)))) (node (node (node (lf 4764852231) (lf 1369155862660448272) (lf 104576584825607806998102042) (lf 3244301)) (node (lf 7600770206283894702214) (lf 1745101) (lf 14967038111) (lf 3359067)) (node (lf 102814874558611) (lf 14027432077) (lf 13355992207901063921738) (lf 123154966773776)) (node (lf 10805829789) (lf 118211795902611) (lf 134156727763122) (lf 133055269191766))) (node (node (lf 1138699) (lf 133603213598867) (lf 51133398229021) (lf 3178789)) (node (lf 5570224147) (lf 1035941177416278150) (lf 123709890961617) (lf 3457383)) (node (lf 8043618171440365453450) (lf 8781650092566125297862) (lf 1639378441600868428) (lf 131951865233436)) (node (lf 15503515783) (lf 14564368595) (lf 8389615723) (lf 128658296356966))) (node (node (lf 1155085) (lf 102816351084699) (lf 139103322218709) (lf 3326259)) (node (lf 5838659603) (lf 50033081294923) (lf 65427989127267) (lf 3391859)) (node (lf 1302559) (lf 62128917192721) (lf 16040943823) (lf 102266258800686)) (node (lf 1053944579064422538) (lf 103367511432038939215151174) (lf 139104597410012) (lf 1053944579064422538))) (node (node (lf 43433863667727) (lf 139100906021021) (lf 6510338127) (lf 3211591)) (node (lf 1269787) (lf 1053962173398221003) (lf 131407143297191) (lf 3506557)) (node (lf 999887088878043286) (lf 8265082710607389065360) (lf 1085498367919390896) (lf 1523770)) (node (lf 11142112670088899674126) (lf 6510288969) (lf 1949918) (lf 11142112670088899674126)))) (node (node (node (lf 10134610055) (lf 16174686383) (lf 999920078253867210) (lf 3490073)) (node (lf 7600842271574514024582) (lf 56630687948871) (lf 53332555800657) (lf 3539291)) (node (lf 120409073885339) (lf 12322848423588720623686) (lf 131407546245347) (lf 133050571571216)) (node (lf 10805813393) (lf 133605092909203) (lf 68727329415221) (lf 126458467762266))) (node (node (lf 2885902347) (lf 1466535) (lf 68725987057741) (lf 3326245)) (node (lf 14161207443) (lf 14027399367) (lf 1013431976714764496) (lf 3457387)) (node (lf 51129237069837) (lf 8781650092566125265038) (lf 16980484331) (lf 95668115193886)) (node (lf 1400875) (lf 16443449557) (lf 8255332443) (lf 138553901154406))) (node (node (lf 10537279629) (lf 103366643761306) (lf 139103322218653) (lf 3506491)) (node (lf 10671546515) (lf 50033081278475) (lf 57731273252903) (lf 3277173)) (node (lf 86441664369572614550798358) (lf 123709085573321) (lf 16040714415) (lf 123156980039726)) (node (lf 1941675) (lf 119311441748167) (lf 1056891) (lf 1941675))) (node (node (lf 87420906365063) (lf 16980091037) (lf 6376087583) (lf 3342667)) (node (lf 50029859676187) (lf 1679437) (lf 1071984270166769830) (lf 3408255)) (node (lf 1318945) (lf 8855446076609772716176) (lf 65428794531923) (lf 123159127523406)) (node (lf 96218744414351) (lf 119311374647496) (lf 1729453183732678752) (lf 96218744414351))))) (node (node (node (node (lf 141838208024582) (lf 1071953480082866318) (lf 51133398278171) (lf 3326211)) (node (lf 113811198713999) (lf 1548465) (lf 15101321431) (lf 3490127)) (node (lf 50029859659787) (lf 7315628109) (lf 1621357445551554600) (lf 3309953)) (node (lf 6509830175) (lf 50033618214931) (lf 111830139851395719213236274) (lf 1687630))) (node (node (lf 13356032135) (lf 1466419) (lf 1810525) (lf 3522845)) (node (lf 7674638247921714299016) (lf 113812943986823) (lf 106390194929471084095471648) (lf 3473761)) (node (lf 120409073901723) (lf 114912858300559) (lf 8781713157805590528170) (lf 102265050841116)) (node (lf 1368103) (lf 1089990970954113170) (lf 16443654356) (lf 138553095848026))) (node (node (lf 10403045515) (lf 33539064422427) (lf 139103322218715) (lf 3408175)) (node (lf 1220629) (lf 15638077641) (lf 63229100089443) (lf 3375473)) (node (lf 121506840682651) (lf 44535523123217) (lf 16980484301) (lf 123155906297886)) (node (lf 11745452171) (lf 1761367) (lf 2072701) (lf 133057014022256))) (node (node (lf 1171471) (lf 68723570860061) (lf 9298167940976811344028) (lf 3547567)) (node (lf 14429708439) (lf 120410416455883) (lf 13208400238713586335782) (lf 3309943)) (node (lf 88521357615247) (lf 132506252353741) (lf 13577380161132188991536) (lf 117660227125306)) (node (lf 1941693) (lf 999917878962176150) (lf 1007711) (lf 1941693)))) (node (node (node (lf 9799024774) (lf 26941189333009) (lf 104576584825608357357961290) (lf 3514795)) (node (lf 113810124955783) (lf 178126521466952) (lf 14967070927) (lf 3359063)) (node (lf 87421711769739) (lf 15906480331) (lf 16108036296) (lf 113259361976336)) (node (lf 53328528777233) (lf 12470512453668838203410) (lf 133605898215603) (lf 126458199326806))) (node (node (lf 9664798854) (lf 12550824083) (lf 68725718605909) (lf 3473695)) (node (lf 1543675923) (lf 118211393151111) (lf 123710025212113) (lf 3342691)) (node (lf 8043492070650799079562) (lf 113813078204559) (lf 1941613) (lf 123155772080156)) (node (lf 11745419399) (lf 5704933397) (lf 7986798679) (lf 133055940280416))) (node (node (lf 13624369291) (lf 94905178115550791936065562) (lf 139103053766861) (lf 3244337)) (node (lf 14228357269) (lf 15638012041) (lf 16242229475) (lf 3506545)) (node (lf 8117414157133615939724) (lf 62128917192781) (lf 16175194319) (lf 133051511095326)) (node (lf 15771984011) (lf 65426781003847) (lf 114852675792889672121417788) (lf 138554706460786))) (node (node (lf 43433863553039) (lf 12685107357) (lf 1826911) (lf 3260741)) (node (lf 1261056276323024916) (lf 120410416439435) (lf 131407143526599) (lf 3375485)) (node (lf 87421577519247) (lf 123709085524113) (lf 132507192107185) (lf 128655343566906)) (node (lf 26941189349391) (lf 1777753) (lf 778303) (lf 26941189349391)))) (node (node (node (lf 9597689991) (lf 1450159) (lf 121510733439131) (lf 3457297)) (node (lf 7600842263877932630150) (lf 14228750536) (lf 14966972575) (lf 3391835)) (node (lf 120407060603027) (lf 15906611405) (lf 13355992207901063921706) (lf 126453501706256)) (node (lf 123705863954589) (lf 133605361361107) (lf 1099011914909499570) (lf 1753174))) (node (node (lf 1006739467) (lf 133053390676114) (lf 68725718605853) (lf 3195173)) (node (lf 5570453523) (lf 1035945575462789254) (lf 123709890961569) (lf 3211625)) (node (lf 8043618172539877081226) (lf 8191291231262545068174) (lf 139104396091627) (lf 133051376877596)) (node (lf 126455515504774) (lf 14832804051) (lf 8389615707) (lf 131956831289446))) (node (node (lf 1207006482650996746) (lf 846779546229620890) (lf 123709890928797) (lf 3359035)) (node (lf 2080563207) (lf 58829174317131) (lf 57731273482279) (lf 3424627)) (node (lf 17044242358287) (lf 123709085573325) (lf 16040943791) (lf 113261375242286)) (node (lf 1450155) (lf 103367511432038939215151126) (lf 139104597409980) (lf 1450155))) (node (node (lf 87420906365067) (lf 1548445) (lf 6510338079) (lf 3293511)) (node (lf 17044376608787) (lf 981897982156300426) (lf 1071984270166999238) (lf 3539325)) (node (lf 999887088878043278) (lf 8855378520966094717072) (lf 1085498367650955440) (lf 138550948364346)) (node (lf 11142112670088899641358) (lf 123709622509781) (lf 8658067569) (lf 11142112670088899641358)))) (node (node (node (lf 11208351879) (lf 1450129) (lf 8191345281055680184474) (lf 3522841)) (node (lf 1187857) (lf 47834057990151) (lf 70925010313297) (lf 3318163)) (node (lf 102815008776339) (lf 12322848423588720623630) (lf 131407411962059) (lf 1179664)) (node (lf 15100813469) (lf 133605361344659) (lf 1675403390463148084) (lf 128657491050586))) (node (node (lf 5033385995) (lf 1466519) (lf 53332555702301) (lf 3211559)) (node (lf 12013756563) (lf 14564270279) (lf 1013431976714764448) (lf 3506539)) (node (lf 85837127663781805736280084) (lf 8781650092016033906830) (lf 15906726093) (lf 102265185058846)) (node (lf 58827831894059) (lf 14564368533) (lf 8255332411) (lf 131957099724906))) (node (node (lf 112710479126669) (lf 102816283967642) (lf 139103053717661) (lf 3522875)) (node (lf 118208171532435) (lf 58829174300683) (lf 65427854876711) (lf 3309941)) (node (lf 86441664369572614550798350) (lf 114912858284177) (lf 8855513644349823500462) (lf 131953073193006)) (node (lf 1548465) (lf 119311441748119) (lf 1056887) (lf 1548465))) (node (node (lf 96216999387271) (lf 4228341807) (lf 6376054863) (lf 3359055)) (node (lf 50031738724379) (lf 5436448843) (lf 1071983720075411622) (lf 3441023)) (node (lf 2214846493) (lf 1728595) (lf 64329148424243) (lf 126457662455886)) (node (lf 131403384971431) (lf 123159866687688) (lf 3162371) (lf 131403384971431))))) (node (node (node (node (lf 1138823) (lf 1071953480082833550) (lf 67626206978075) (lf 3350935)) (node (lf 96217938911371) (lf 1548449) (lf 15101321423) (lf 3539279)) (node (lf 50031738740763) (lf 7315496973) (lf 132506789404873) (lf 85771570872336)) (node (lf 53328528793617) (lf 63227757748243) (lf 111830139851395168316571698) (lf 138552290541646))) (node (node (lf 7305658333200028598407) (lf 32439150206995) (lf 53332555817037) (lf 3359007)) (node (lf 7674638256168252850316) (lf 127008023060679) (lf 106390194929471083827036192) (lf 3490145)) (node (lf 120409073868947) (lf 131405666967751) (lf 1071986469458493610) (lf 113260167282716)) (node (lf 56628003282983) (lf 1744981) (lf 16913440980) (lf 126458870415456))) (node (node (lf 11476787339) (lf 94905178124558541550665770) (lf 123709890977949) (lf 3457327)) (node (lf 5704491029) (lf 14027399305) (lf 194621209395299) (lf 3408241)) (node (lf 121508719763613) (lf 62128917192783) (lf 1135039063399416012) (lf 126454441230366)) (node (lf 15772016811) (lf 65426915254355) (lf 114852675792889672658419804) (lf 1966192))) (node (node (lf 43431850270731) (lf 68723570810909) (lf 9298167940976811278492) (lf 3178821)) (node (lf 14429642887) (lf 129207314784459) (lf 13208400238163494748198) (lf 3449251)) (node (lf 122606352326811) (lf 123709085556881) (lf 13577312604388730732592) (lf 119859250413626)) (node (lf 1941645) (lf 972895731106496662) (lf 1007679) (lf 1941645)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 113811198697607) (lf 1679561) (lf 14967070879) (lf 3424599)) (node (lf 102815008792731) (lf 14832771277) (lf 1925227) (lf 117657408552976)) (node (lf 6509830161) (lf 120410953392339) (lf 134156727894226) (lf 128657222615126))) (node (node (lf 13422895238) (lf 16308986035) (lf 51133398294557) (lf 3490079)) (node (lf 3422724115) (lf 127007486173319) (lf 123710025212065) (lf 3359079)) (node (lf 8043618172539944263826) (lf 131405532717199) (lf 68727060930667) (lf 126454307012636)) (node (lf 15503581351) (lf 7852499029) (lf 1684411689229664342) (lf 1835104))) (node (node (lf 13624500363) (lf 94905178124557991190806554) (lf 121510733389981) (lf 3162419)) (node (lf 1237015) (lf 8560262142083443769480) (lf 16242262243) (lf 3539313)) (node (lf 8117414155484147122316) (lf 62127843418129) (lf 16175194287) (lf 1294366)) (node (lf 102816082649227) (lf 47834326425623) (lf 139104664527069) (lf 2064508))) (node (node (lf 25840603750407) (lf 16980091067) (lf 6510338139) (lf 3293509)) (node (lf 1261056276323024904) (lf 129206509461643) (lf 131407143526567) (lf 3391869)) (node (lf 122606218076311) (lf 132506252353681) (lf 1085498367919587536) (lf 131953878499386)) (node (lf 25841409253391) (lf 6510288983) (lf 14093889000144529768510) (lf 25841409253391)))) (node (node (node (lf 11208302727) (lf 16174686383) (lf 121510733373595) (lf 3522833)) (node (lf 7600842271574581174410) (lf 1630279) (lf 8265145767599913156766) (lf 3473755)) (node (lf 102814874558603) (lf 1695823) (lf 13355992207901063725098) (lf 128652524994576)) (node (lf 10805829777) (lf 133605361377491) (lf 133605831098546) (lf 138552827412566))) (node (node (lf 2885787659) (lf 4094074931) (lf 68725987057749) (lf 3227941)) (node (lf 10403111059) (lf 1646665) (lf 123709890896033) (lf 3359083)) (node (lf 1286173) (lf 8781587041621250719886) (lf 16175177963) (lf 1277980)) (node (lf 3288670247) (lf 16443416787) (lf 8389615675) (lf 133056342933606))) (node (node (lf 9731940491) (lf 103366643826858) (lf 139103322218701) (lf 3391803)) (node (lf 5838725143) (lf 58829979623499) (lf 65427989127239) (lf 3473779)) (node (lf 86440483642843358226989070) (lf 132505178595533) (lf 16040911055) (lf 117659421818926)) (node (lf 1548459) (lf 103367511432038939215052822) (lf 139104597278908) (lf 1548459))) (node (node (lf 96216999387275) (lf 2072765) (lf 6376087639) (lf 3342663)) (node (lf 17044376608779) (lf 1053955576194228362) (lf 1071984270166999206) (lf 3359103)) (node (lf 999887088878010510) (lf 8855446076609906966672) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 11142112669538808283150) (lf 123709622509769) (lf 8658067553) (lf 11142112669538808283150)))) (node (node (node (lf 13355835527) (lf 1974449) (lf 999920078253867162) (lf 3244315)) (node (lf 82209907429036952849072140) (lf 12027664488512367419398) (lf 106390194929471084095537232) (lf 3375457)) (node (lf 120407194820755) (lf 12322848423588720590862) (lf 131407411962027) (lf 138548129792016)) (node (lf 15100813457) (lf 981902380739747986) (lf 1675407238955171892) (lf 131956025983066))) (node (node (lf 5033517067) (lf 1368215) (lf 68725987057693) (lf 3244331)) (node (lf 14161240211) (lf 15638012103) (lf 1013431976714698912) (lf 3539307)) (node (lf 85837127663781805736280076) (lf 1712209) (lf 139104396091597) (lf 113260301500446)) (node (lf 58827026554891) (lf 16443482325) (lf 8255266907) (lf 133056611369066))) (node (node (lf 13758505101) (lf 1548349) (lf 139103053652125) (lf 3244349)) (node (lf 14429642899) (lf 58829979607051) (lf 56631493189671) (lf 3342709)) (node (lf 86441664369572614550765582) (lf 132506252353743) (lf 1974385) (lf 1425454)) (node (lf 1450125) (lf 119311441649815) (lf 1056863) (lf 1450125))) (node (node (lf 113809185431687) (lf 4228341791) (lf 6376054815) (lf 3408207)) (node (lf 32437673615379) (lf 6241755211) (lf 1908841) (lf 3473791)) (node (lf 18144022470673) (lf 50033618231379) (lf 65428660052019) (lf 128656685744206)) (node (lf 131403384938639) (lf 123159866671304) (lf 3187075) (lf 131403384938639))))) (node (node (node (node (lf 1204359) (lf 1071952929991475342) (lf 67626072694859) (lf 3416479)) (node (lf 113810124955787) (lf 1450145) (lf 15101321375) (lf 3162451)) (node (lf 85232590957988797898440714) (lf 14027432139) (lf 16108036326) (lf 86871082516496)) (node (lf 2214830097) (lf 12470404365078758055954) (lf 134706483716307) (lf 119861129461846))) (node (node (lf 1122313) (lf 1378133375302656018) (lf 68725987057755) (lf 3408159)) (node (lf 7674638256168252833928) (lf 118210990497927) (lf 106390194929469984315408416) (lf 3514795)) (node (lf 120409073868939) (lf 114912858267791) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 56628003266567) (lf 5973385299) (lf 7986896999) (lf 128657893703776))) (node (node (lf 13624270987) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3506479)) (node (lf 10470203538) (lf 15638143177) (lf 133606435250403) (lf 3457393)) (node (lf 6936696433977169445004) (lf 53331750412305) (lf 16175194347) (lf 128653464518686)) (node (lf 12550758539) (lf 48934106587159) (lf 114852675792889672658419772) (lf 138554572243056))) (node (node (lf 25840603766799) (lf 1423205656064065564) (lf 9298154428528259072156) (lf 3195205)) (node (lf 963857191810515078) (lf 129206375243915) (lf 128108608643239) (lf 3187075)) (node (lf 88521357582479) (lf 132505178579089) (lf 13577380161132188794928) (lf 123157785346106)) (node (lf 1062952877965000844) (lf 999917878962077846) (lf 974943) (lf 1062952877965000844)))) (node (node (node (lf 1543626759) (lf 62125695639569) (lf 104576584825608357357895706) (lf 3383707)) (node (lf 113811198828687) (lf 1745097) (lf 14967038159) (lf 3490135)) (node (lf 120407194837147) (lf 15906513101) (lf 59930564976683) (lf 119856431841296)) (node (lf 88521357631633) (lf 133605092925651) (lf 134156727894194) (lf 131955757547606))) (node (node (lf 13422952585) (lf 16308920467) (lf 68725718605901) (lf 3522847)) (node (lf 1812127763) (lf 127008023044231) (lf 123710025113761) (lf 3424615)) (node (lf 8043618172539944263818) (lf 131405532684431) (lf 68727060930637) (lf 128653330300956)) (node (lf 127005338427527) (lf 7852433429) (lf 8389615731) (lf 138553498501216))) (node (node (lf 7453250302387237781643) (lf 103916399648923) (lf 139103053766813) (lf 3309875)) (node (lf 2080563219) (lf 1663051) (lf 1892455) (lf 3359091)) (node (lf 8117414157133615890572) (lf 62128917192777) (lf 16040943847) (lf 138549069316126)) (node (lf 129205167022219) (lf 65426781003799) (lf 139104664395965) (lf 129205167022219))) (node (node (lf 43433863536647) (lf 16980091067) (lf 6510338135) (lf 3342661)) (node (lf 1261056276323008520) (lf 129207314768011) (lf 127008828350631) (lf 3416479)) (node (lf 720663361889681550) (lf 8855446076609906966728) (lf 1085498367919587504) (lf 133053390143546)) (node (lf 11142112670088899674150) (lf 6510288981) (lf 1958111) (lf 11142112670088899674150)))) (node (node (node (lf 13355786375) (lf 11879702673) (lf 120410684874907) (lf 3424537)) (node (lf 7600842271574581174406) (lf 47834058006599) (lf 1843297) (lf 3490139)) (node (lf 120407060603019) (lf 44535523139655) (lf 13355992207350703931434) (lf 131951059927056)) (node (lf 15100813471) (lf 120410953375891) (lf 2007157) (lf 123159932829786))) (node (node (lf 5033287691) (lf 7852171315) (lf 53332555767837) (lf 3309861)) (node (lf 12013723795) (lf 5973352521) (lf 123709622460577) (lf 3391851)) (node (lf 33537051025421) (lf 8781650092566125297806) (lf 139104127639757) (lf 138548935098396)) (node (lf 7046766631) (lf 14832836821) (lf 8255332459) (lf 1884262))) (node (node (lf 10537246859) (lf 103366643826842) (lf 123709890863261) (lf 3473723)) (node (lf 5838659591) (lf 58829979639883) (lf 65427989127207) (lf 3539315)) (node (lf 86441664234464075638292494) (lf 114912858316945) (lf 16040911023) (lf 119858445107246)) (node (lf 1400973) (lf 103367511432038389123694614) (lf 139104060407996) (lf 1400973))) (node (node (lf 113809185431691) (lf 16980091037) (lf 6376087631) (lf 3162443)) (node (lf 32437673631771) (lf 1053962173263995018) (lf 1044962122311188646) (lf 3383707)) (node (lf 999886538786652302) (lf 8855446076609906933904) (lf 1990771) (lf 119860592590926)) (node (lf 97318524477583) (lf 123159866687700) (lf 8657969249) (lf 97318524477583)))) (node (node (node (lf 11208417415) (lf 16174686353) (lf 999920078253801626) (lf 3391773)) (node (lf 114909770817679) (lf 12027736550504451858438) (lf 106389051217826615441096736) (lf 3408225)) (node (lf 102815008776331) (lf 12322848423038629232654) (lf 1071986469458690250) (lf 86871887822876)) (node (lf 1008894837821505680) (lf 1089988771796639890) (lf 139104664576213) (lf 133055537627226))) (node (node (lf 9597722763) (lf 11946737814) (lf 123709890978005) (lf 3309867)) (node (lf 14161436819) (lf 13490512009) (lf 1013431976446263456) (lf 3342701)) (node (lf 88521223397517) (lf 53331750412365) (lf 16980517101) (lf 117658348077086)) (node (lf 1342104577880973322) (lf 14832803989) (lf 8255266875) (lf 1917034))) (node (node (lf 13758603405) (lf 33539064504349) (lf 9298167940976811344076) (lf 3162431)) (node (lf 10671546503) (lf 12175256455500821782538) (lf 65427854647335) (lf 3162487)) (node (lf 86441664369572064459407374) (lf 123709085573265) (lf 62129722695761) (lf 138550143057966)) (node (lf 1941681) (lf 118211661586583) (lf 1056831) (lf 1941681))) (node (node (lf 96217938927759) (lf 4228243487) (lf 6375989279) (lf 3440975)) (node (lf 50029859659795) (lf 7315497035) (lf 62129454243913) (lf 3506559)) (node (lf 53328528793629) (lf 63227757764691) (lf 111830139851395719213367378) (lf 131955220676686)) (node (lf 792729753094504590) (lf 1794139) (lf 3227907) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4a3e7c39507c1 0xae419b47d18582 0x19c0f847d38676 0x1ab637b86ac8fab) (w 0x18a2312c6f70c49 0xff23ebc6af0dca 0x1bdc32047d98582 0x1f6e37286a08c83)) (q (w 0x5743eec6250d39 0x183c37a85ec8fbf 0x1f8e37b869c8fc3 0x17b434e86f70de9) (w 0x194a3f3c4a50fcb 0xd4438947e98dee 0x182435847eb8f66 0x1fb61ca84188d63))) (q (q (w 0xce43f7c3070fa1 0x1bd437b86c28fe3 0x1fd634e84a48fe7 0x1b0a3fbc60d0c5d) (w 0x8b412a47f98c82 0x1e7421487308ff7 0x1ffe37f85ec8ffb 0x18bc2f6860d0e01)) (q (w 0x1914364862a8c5f 0x200e14a83389003 0x20161a8818d0949 0x201e2de85bf0ec9) (w 0x2026236846f0f0d 0x202e3db85ab0f25 0x20243c484750f2d 0x2036082815a9013)))) (q (q (q (w 0x1d023f8c7f10675 0x1d0a407c46d08e6 0x203e407879708f2 0x2a408c1bb03e1) (w 0x1b9c32642318462 0x19360d082290c62 0x1422409c0e302ed 0xf9a274c2bd09d2)) (q (w 0xa4a40ac2b90582 0xd5615c82b106aa 0x205e2f884f107cd 0x174a40cc80102b5) (w 0x5d240dc1d503b2 0x15b240ec487032e 0xec43f7481f8a66 0x107c20e84bb097a))) (q (q (w 0x1bbc34f48218902 0x1a9c35248238dda 0x1a063648680904b 0x1a0a413c369097d) (w 0x20a632386838d4e 0x2a415c7dd0945 0x1a42089c113022e 0x1a4634e81178dee)) (q (w 0x20b63b285b30ee5 0x1952417c60b0cb1 0x20ce31388318dde 0x1d92417c82f0d2d) (w 0x45400541138226 0x1baa089c1130222 0x11d43ca4835822e 0x181433748378f46))))) (q (q (q (q (w 0xa4a41cc6390516 0x12fc22a845106b2 0xaa4198483b8976 0x1bee37d85ec8663) (w 0x20f622a84510525 0x175c41fc1df0511 0x107a421c2751083 0x1e1a422c44b05c6)) (q (w 0x1dda423c47708f6 0x1912424c00b010e 0x21c3bc46458c12 0x11ec3c4484b8016) (w 0x24096484d88e2 0xd4c149412d825e 0x1d3c23e8794825f 0x2146090800a909f))) (q (q (w 0x88c1234853823a 0x12f43f7841890ab 0x1a323f7c4810886 0x216631488578dca) (w 0x1bdc345485b87aa 0x192630686488d17 0xa2233fc8570cfd 0x217e13a885d8426)) (q (w 0x1a72430c44b0525 0x1bbc37648638d16 0x2196305862c8ddb 0x182e30586a50945) (w 0xa2a433c5af0b91 0x9d414448698cca 0x684302863890d7 0x18e640b823e8c0b)))) (q (q (q (w 0x21b612b804904a9 0x2a437c39707c5 0x5da438c11f0236 0x17c2439c08f0926) (w 0x208c25348758ab2 0x21e6263852090ef 0x5c243dc4850be1 0x474005487d823a)) (q (w 0x8640d6820490ff 0x220e23784a29103 0x1a7433dc6f70cf5 0x1a4a443c31d110b) (w 0xaa419c48898dde 0x2236340862a9117 0x17d43d6488f863a 0x224e2fb87ac9123))) (q (q (w 0xa2244ac3090979 0x226613a8897843a 0x226e39c847d0ea9 0x1e6a42dc85b02b9) (w 0x201e403876b0b82 0x1ce639c827d0ea1 0x1ce413f827b0e75 0x1d4617584188e73)) (q (w 0x1cea44ec1ad040d 0x16bc2da874b045a 0x11e43d0489f8e9e 0x11fc3c148a18e9a) (w 0x11f43c948a38e9a 0xb0c28448a58e9a 0x1e42453c5710ade 0x1bfa454c5ab0b4e)))))) (q (q (q (q (q (w 0x572316c62d0d4e 0x224c3e246ff8c5e 0xb0416385729127 0x1b1e30486c69157) (w 0x1cac3d784330f2d 0x7540f18524915b 0xa3c1488378915f 0x1ad637b86b486f3)) (q (w 0x922156c2ad0671 0x1b4a458c2630376 0x1bdc36746d38dca 0x1bde11582568d9f) (w 0xa4a459c2ab0049 0x2a45ac2cd071a 0x1e5a45bc0e101b6 0x17ea45cc77908ee))) (q (q (w 0x20438448bb8dce 0x212a45ec7610e76 0x1bbc36848bf8116 0x17f42fd80028da3) (w 0x17f615c82b28bf7 0x37c460c0d90015 0x1b1637686c49187 0xcec2fec5fd066d)) (q (w 0x231e3778642918b 0x23263b881bb0eb9 0x232e3d684710f05 0x22e423684710eed) (w 0x1836306865a9173 0x1baa32dc0cd02ed 0x22c0ba48cd8fd2 0x23460258528919f)))) (q (q (q (w 0x15bc2b882c306e1 0x1de4237877491a7 0x235e2cb85d091ab 0x2352223c44710c1) (w 0xee42d1484d909a 0x235627e82cc90c3 0x235e2bf852b11ad 0x1ae246cc0670e21)) (q (w 0x237632b88db8d92 0x237e0ea81db0405 0x1452470c5a30ba1 0x237412448e38376) (w 0x1bbc35b48dd8a2a 0x239e13685d491cb 0x175a474c3b5073d 0x1fe40f848eb8a56))) (q (q (w 0x1ade46386b691db 0x2122463c26d04b1 0xc54045884b08da 0xef42eb48499172) (w 0x1a1e37386869097 0x1b9c33b48ef8cca 0x21fe43f87a08cef 0x29a478c08b0015)) (q (w 0x14b42e548f38592 0x3041dd80ca91eb 0xa841f982928183 0xf9a065c3e907c6) (w 0x159a47bc3f50542 0x12cc1f148f98a5a 0x1abe37286ae91f7 0xa4a198c5550661))))) (q (q (q (q (w 0x8c1f448fd8882 0xedc14948ff803e 0x23c2ac83369203 0x6c0118332866f) (w 0x23ee47d841c9207 0xa4a482c5090ad9 0xfa2483c3f307ea 0x88c11f49098556)) (q (w 0x243648383e69217 0x144a487c3b30525 0x1ae42b181ef09a6 0x181c30486c30c86) (w 0x194c32a86570c1e 0x1774131852d0492 0x181e0dd85eb0bc6 0x1442304c43f11f9))) (q (q (w 0x134c2b1460f91ae 0x4be1ac812e8ca7 0xd7e1af80810665 0xcea32ac1e3107d) (w 0x8fa32bc559011e 0x244605d88d78366 0x1992489c0d902e2 0x199614580031176)) (q (w 0x22ee2ab85530991 0x12ea48ac5cf0b49 0x6ca48bc3e30766 0xfa411f84f103fa) (w 0x10c00580bd0176 0x38c40e819702e2 0xda4149491988d6 0x247607181709237)))) (q (q (q (w 0x8fa48fc07302e5 0x248e1ca89218466 0x24960cb81710246 0x8b40988273029d) (w 0x12f418880c9047e 0xe840cb8171000a 0xfa449289070762 0x741f380070036)) (q (w 0x2464070881d08d6 0x24a6116823e924f 0x241c49384570262 0xf9c1d889250742) (w 0x5c400d801d07d2 0x1400380e1103a 0x24660cb846b1232 0x249625f830d0975))) (q (q (w 0x249e146829107f2 0x211c3bb84750ee9 0x24ae04388f0908f 0xaec199492d908e) (w 0x210a1acc359097e 0x8343038837107a 0xd64159835f0e1a 0x12c08587630e4e)) (q (w 0x5cc078800b10e2 0x1e340cb846b125a 0x1e2c2ac87550aa2 0x211c2a5878f0aaa) (w 0xc8444a43599232 0xd621afc55105ee 0x2464496881d01be 0xd6423a87a086b3))))))) (q (q (q (q (q (q (w 0x181e003891286b3 0x211c2ac83590aaa 0xd6648c846b032e 0x4743aac0d902e1) (w 0xd640cb846b106f 0x225600c800a908f 0x962489c47b0f05 0x20e40d0492d84d2)) (q (w 0x244e48987929073 0xb0425d49199232 0xee42e8492f897a 0x211c49589189263) (w 0x24ce06f800a9233 0x24640b98121103a 0x65c2358359108e 0x1e1c07d872686b3))) (q (q (w 0x118c1488464908f 0x11961a884a488c7 0x5c248cc08702e9 0x1a9c3654935890e) (w 0x24d60cb89348d97 0x175249bc3bd0b19 0x153c43c49398886 0x56442c83d290f3)) (q (w 0x128249dc5e30bc2 0x24fe0ac893d8fba 0x250621083090839 0x250e23e80d502b1) (w 0x189a4a2c22d0b29 0x1f9425049478dde 0x252644486f88fcb 0x19924a5c5ed0816)))) (q (q (q (w 0x9224a6c2d105b2 0x253e07b89431066 0x107420c804b05e9 0x254e2c485a292a3) (w 0x25561ef83dd0781 0xd1418d88850939 0x16c4296851092af 0x5c15f802c92b3)) (q (w 0xf5443184a4802f 0x41413e8158857f 0x1a4e4a3869292b7 0x251e082840f12b6) (w 0xdf61c1837d0cc9 0x103a48dc3631235 0x25762de82d701f2 0x1ae635c86c90d29))) (q (q (w 0x257e16b85170816 0x15bc4b0c5410525 0x1f7425249639156 0x1a41a3815b12cb) (w 0x9f407b815892cf 0x294009802c92d3 0xaa41f4496b814e 0x1a44250496d891e)) (q (w 0x18b40ad496f881a 0x1b2c352462d8bda 0x1b2e116858e8d4b 0x25c627f834f0ac1) (w 0x1d6a4b9c10f02e5 0x1f6c250475b8ae6 0x25940ac468d8d1a 0x1be637c85ec8fb7))))) (q (q (q (q (w 0x1f924bac1d90a51 0x8bc0054977887a 0x25ee21387e492f3 0x17c2337c66f0515) (w 0x16cc4bd497d8aa2 0x1bd43f1849c92f7 0x1a3e353868e8deb 0x5623f1c60d0e01)) (q (w 0x3941f1497f8fba 0x260e19e84b89303 0xf824c2c263048d 0x128a4c3c9810562) (w 0x262e20689898d22 0x12e24c6c5470be1 0x17b24c7c313061e 0x215c1e947f38fe6))) (q (q (w 0x153c2f846a18d42 0x19a6334828a9323 0x149a4c9c50b09e5 0x41412642e785ce) (w 0x265e0cb84be932b 0x265c18681970975 0xb942208418932f 0x266e082840e9333)) (q (w 0x218e1ea88630939 0x1632336c66d0515 0x6dc281499d8b4a 0x17b20dbc4e109ca) (w 0x221425145038dea 0x9dc2eb46f58636 0x23be477828a933f 0x1a5a4d0c8870949)))) (q (q (q (w 0xedc20c46978d4e 0x269609384209347 0x15c23f1c7e30bd9 0x151c48249a7843a) (w 0x26ae06f81749353 0x148428f804d05e5 0x26be3f18246935b 0x25262f689490819)) (q (w 0xc624d8c4230939 0x12042f849b38532 0x26de05b800a936b 0x5d24dcc2a907c1) (w 0x26ee2f781710086 0xc724dec06902b5 0x9b42eb49bf852a 0x1a4447815a9383))) (q (q (w 0x211624588449387 0xcc219bc493066d 0x21244074331891e 0x195e2498656901f) (w 0x265a424c3bd1229 0x122c3a84915890e 0x242624789088ea3 0x256a47bc48311ed)) (q (w 0x124c48c495b88f2 0x20162fb88049233 0x119241dc4851075 0x16d445844658bee) (w 0xd7e2f7835e9163 0x251a4abc5f712ad 0x122447d49478b82 0xafe23782be91f7)))))) (q (q (q (q (q (w 0x259a4a7c27d129d 0x11b44bd496788fe 0x218e237886292f7 0x25ba3edc4730fb5) (w 0x11fc4e1496f88da 0x18063008002932f 0xa301c6030005 0x18c40d040038bfe)) (q (w 0x18c631981a08bff 0x682319c6350341 0x197c14041a18c6e 0x18d6333828a8503) (w 0x16b2145c66b0515 0x1b7c2d646378dc6 0x197e38085ec8b5b 0x17e22f6c6fd0bd9))) (q (q (w 0x1bbc30f45f98e06 0x185e37286168c3f 0x1862309c6c90c25 0x1a9c31046198d4e) (w 0x185633186148c43 0x188a30dc6630c35 0x1b9c14046238cc6 0x16b637385ac8503)) (q (w 0x18d2318c6e90c61 0x1b8400146358dd2 0x18ce37086328007 0xa2a331c6e10cd1) (w 0x1a6c339428b8d82 0x180634d86008ccf 0x1942334c69b0cd9 0x198430146518cc2)))) (q (q (q (w 0x19861da89528c07 0x255a335c27b1161 0x11e44a3466d88e2 0x32e24180ca8ce7) (w 0x259a34dc17b129d 0x17d44bd46a7830a 0xf5c0a9831e8d83 0x222442b86810822)) (q (w 0x1b2637c86fb0bda 0x2e436fc0bf11ad 0xabc1ce46e1800e 0x26ca371c0bf0016) (w 0x222433e46e585ae 0x1ba607d89848dcf 0x15c2377c3210be1 0x12409546fd8626))) (q (q (w 0x75412b470184ae 0x1c0e05e825b84b6 0x193a458c7f30acd 0x19fc18f49478c02) (w 0x24de1d989368cff 0x253e2c783b50b29 0xc7c4a9c88d02b5 0x259e2aa85f092af)) (q (w 0x15ca4bdc5490be1 0x10422b6c56d03be 0x20d420749858d26 0x98c21980fb0b96) (w 0x26ce1398288906b 0x25724e1c8890df1 0x3c448e49c58866 0x27262608594938f))))) (q (q (q (q (w 0x88c4e5c37b0b21 0x254e4a9831a939b 0x254a4e7c0070261 0x27224a9c0690692) (w 0x6044a949c986f6 0x22c629688b093a3 0x274e06e80e50015 0xf4c078837b0839)) (q (w 0x275e15783e893ab 0x27663ff886502b1 0x10324edc54b0be1 0x15ec20649dd8d26) (w 0x147a4efc5c90dd2 0x3341f349e192ea 0x279600d800a93c7 0x5d2316c0690c59))) (q (q (w 0xe344c349e780f2 0xf54031880293d3 0x27ae0c089429007 0x20e24dac5471369) (w 0x9a414449ed8a5e 0x15824f8c21d13df 0x12144be47f38fe6 0x1ba4466886693e7)) (q (w 0x10cc2dc857d0af2 0xba617489e08af3 0x15f621980fb13bd 0x219e07c84330819) (w 0xc7a4efc01d07d1 0x23bc1c449e180c6 0x23be16b840a8713 0xa7a4a5c2d71295)))) (q (q (q (w 0x12442f840118022 0x140e1a2850293eb 0x14424fbc2210ae1 0x117414949f98986) (w 0x181435f445b88b6 0x1afe1db89308c0b 0xff2498c29513c1 0x1afc47049e18d7e)) (q (w 0x27f629685c493f7 0x27fe14a837b07c1 0xf9c1f080b90741 0x152428284f29403) (w 0x8841444a03854a 0x15c4161856e940b 0xc6c0088318940f 0x282611085728023))) (q (q (w 0x1632505c4c70a3d 0x180a506c59f071e 0xc7418c8037001e 0x2c41c58689141f) (w 0x2a1c5c3d107aa 0x2cc1c340b98172 0x17c21c3c5810afe 0xdc17043d58912)) (q (w 0x207a170c31d0632 0x3944eb45818a8e 0x207e15d83fc8d13 0xbf618182fd0a21) (w 0x12824ebc2a507c1 0x1c82508c5c91046 0xb3c18d4a138312 0x13ec15e84f4942b)))))))) (q (q (q (q (q (q (q (w 0x28661168590942f 0x26b2350c6a10941 0x286e2638a0b0612 0xf9a50ec2af07cd) (w 0xa9c1494a1f854e 0x288e41581589443 0x160616082c70b01 0x12f208ac11504b1)) (q (w 0x3c442a4a259236 0x15d242ac41d0b22 0xa641e84a278a56 0x28ae06a86fe9453) (w 0x962381c0bf0e05 0x2802516c2690392 0x2802517c28f0572 0x15b2518c28f054a))) (q (q (w 0x2382282c5490a0a 0xbd420f453d8a7a 0x25441cf8009017a 0x23862dd87e08adb) (w 0x562519c88d0635 0x12342f849dd93ba 0x11342248292946b 0xb8433b88688893)) (q (w 0x113630587fe85c3 0x128c305c8230b95 0x183a33bc43d04c6 0x107420f837b059e) (w 0x37c0d889208c1f 0xf9c03189be9047 0x39450e4a3782ee 0xedc18687d09473)))) (q (q (q (w 0x243e48789868fa3 0x28ee29c88af0bad 0x132a51ec5391381 0x180c33c4a3f8a9e) (w 0x1bec369857e9483 0x290e115823e8da7 0x28a24cfc539133d 0x1652514c5a70702)) (q (w 0x156c2f8439b8736 0xc4c1858418948b 0x291e0ee814e8617 0x174a524c22d04ad) (w 0x54c2064a4b8a7e 0x15f6131857c949b 0x293e2aa82a909e5 0x15fc2c282370b39))) (q (q (w 0x294629c85d28b3b 0x2802529c6a50acd 0x19c2500c28f0542 0xa3c23046718c6a) (w 0xf4c204815894ab 0x295e27e84f88813 0x29663ff8697081d 0x296e1cc80dd07c5)) (q (w 0xf8a52ec1b31251 0x1afc1494a5f8732 0x5ca2c0c5330b02 0xa2235fc33b0096) (w 0x1a4c0af4a618322 0x158435284a494c7 0x299e1d883a094cb 0x29a605e80b512d9))))) (q (q (q (q (w 0x29ae27982c71325 0x175a29ec2910a79 0x123c2f84a6d8a7e 0x1194352856894df) (w 0xe041e94a7186a2 0x29d61c083d094e7 0x1d52118c23104ad 0x20bc1244a778212)) (q (w 0x29e608b840e905f 0x92253dc3130ba5 0x77c2e94a7d8c1a 0x182e30584a094ff) (w 0x294e1a88a5308c9 0x2e2540c0fb0819 0xcac210401f803e 0x127205cc39707d2))) (q (q (w 0x26fc1f3432b910e 0x12400548878cf6 0x14a626385289507 0x23d2542c2630b95) (w 0x4043014a878b62 0x17044cd40fd81fa 0x115c22982928203 0x23862d388e09337)) (q (w 0x25ba544c11904b1 0xec42c64a8b8852 0x2a3e1498a8d8772 0x23f2548c2150405) (w 0x74c10348fd876e 0x2f420c4207840a 0x35442d4a93883e 0x2a56047833890b7)))) (q (q (q (w 0x8615d80210565 0x28a254bc30705ed 0xc6a33fc2990cfe 0xa3c1fd4a99910a) (w 0x1b941c543f787ee 0xe2e345867b08f6 0xfee05382cb12d5 0x1b9650584c712e9)) (q (w 0x25d612c80bb04a9 0x29ca505c1db0ae1 0x3ec3354a9b8b52 0x3e423c815a953b) (w 0x2a8623585f0953f 0x98c33588cd150d 0xaac03e83329547 0xaac03e8338954b))) (q (q (w 0x2aa623589da954f 0x21de1a88877150d 0xf9a485c1a31215 0x2a555c3e1003e) (w 0x2dc44a4aad872e 0x2abe10a88a6816f 0x2ac63a684730f59 0x23b647c81bb11d9)) (q (w 0x2ace14983b70839 0x2ad606d811d02ed 0xf9a55bc1ab0049 0x2a5c19c4ab994ce) (w 0x2ec11f4a978cae 0x5cc07088509577 0x2ac42358ab502ea 0x21f255ec84d1172)))))) (q (q (q (q (q (w 0x224005887d81b6 0x2ac42358abd010a 0xac255fc84d1172 0xfa41f18ac18576) (w 0x59c00583971587 0x2ac423580850112 0x2afc42688b90aae 0x4844094ac58ab2)) (q (w 0x22e45628ab50016 0x2ac45508559109a 0xe542ca4ac788d6 0x2b2e14381fe9593) (w 0x2b145638abf0356 0xff255fcaa10ab2 0xfa41f183b9054e 0x8cc566c3950b1a))) (q (q (w 0x2ac4070846b047e 0x5dc0918abf03f6 0x2b1455a8ac701c2 0x156445d88b9109a) (w 0x2ad6558846b1542 0x2afe45c88531561 0x1afa559c9411565 0x29a440746bf810e)) (q (w 0x1afc45b817502e2 0xaa42aa8ab108d6 0x244245bc8091172 0x5d40b8880f0116) (w 0x2ad4558846b01c6 0x202645b88091172 0xaac48483b107cd 0x1d5445f8172916f)))) (q (q (q (w 0x22e6558831508d6 0x22e4429808b1355 0x22e64048ab108d6 0x2472156c5550559) (w 0x22fe558884d08d6 0x6c00e892307d1 0x48c08e8abf02d6 0x213455e88bf02d7)) (q (w 0x22e4558880908d6 0x145635b8514909b 0x5aa35bc0db02e1 0x1dd44048ab108d6) (w 0x5ae426847108de 0x5ac558846b02e1 0x11bc558877501c6 0x13ea0b5c84d08e2))) (q (q (w 0x24ac0b5484d8552 0x202423588371562 0x11ac0ba416b9562 0x5ca45cc16b1562) (w 0x11ac49988bf8242 0x22e40b588091562 0x22e6227814a82d7 0x2ac4235883702d5)) (q (w 0x38c0ba416b9012 0x24460d989209013 0x214c491c46d0f41 0x29ec2ea492b9562) (w 0x24ae49587ac9267 0x129e47c86a5094d 0x17542e9831308c1 0x11ac40a83fc8d4b))))) (q (q (q (q (w 0x242449184170666 0x24ac45b82ab07ce 0x5ac558816108d6 0x24ae10687089247) (w 0xa72491c9230f59 0x1b442c1429d8ce2 0x19c632481ee8b07 0x11ac55889231025)) (q (w 0x26ae52082de9247 0x290616382bd07cd 0x232a53dc51b1345 0x11ac52249239246) (w 0xc3088052957b 0x7640f2804e80a7 0xf8c00e8ac08c23 0x6c4904abf87d2))) (q (q (w 0x198440d4ac19222 0xf8c1528ab2958b 0x1b7c4074ab387d2 0xfa42aa808b156a) (w 0x59c23588cb065e 0xcbe0b58ab11246 0x17c419780b90015 0x11ac0b5816702c6)) (q (w 0x248c465808b010e 0xff41f140b99562 0x5ae1cf842082cf 0x2e605c846f0f25) (w 0x107a197c46b12f9 0x1b7e4d2839f0766 0x95a05cc0b90f59 0x150c2eb480f850a)))) (q (q (q (w 0x2e41ac85f09197 0x269615d82b29247 0x1afc024889d0565 0x1afe0b98559000a) (w 0x227603580710e0d 0x227439e80670e15 0x2ad614c831c9563 0x15a2563c3450e15)) (q (w 0xd145324acf8692 0x1c437f4a658bee 0xd1454c84a495a3 0x110420f4ad38bee) (w 0x1c9256ac48105ca 0x2b5e3b0873d01ee 0x1db43a480f70e61 0x2b6e21e84a095b3))) (q (q (w 0x2b762a385350a41 0x177c2148989081d 0x18fa56fc5eb0bca 0x80231fc1bf0c02) (w 0x15644a84ae183aa 0x10c4f24ae38bde 0x25ba4f2c2030402 0x124c4674ae58702)) (q (w 0x9644ba89e4919f 0xecc1d04ae78382 0xef42d14ae98826 0x2bb62eb8aeb8ba6) (w 0x8562a6821513c9 0x27962c7894f0b49 0x2b7a577c54d0401 0x3ec578c2d7068e))))))) (q (q (q (q (q (q (w 0x2bd604781b295e7 0x2bd257bc175119e 0xb5c37a4af58036 0x1bd62f585df068e) (w 0x9bc29c8aeb1479 0x212e42585a2947b 0x206c1de81d90bad 0x2abe2a68aae95d7)) (q (w 0x212c2d04af98a7e 0xd1c1a8877e9097 0x109c214873695f7 0x2bfe438876695fb) (w 0x2afa580c535114d 0x2240054b038d12 0x2c1e1ca8130960b 0x235a584c1d30511))) (q (q (w 0x2c05d81d11322 0x27d2585c49101c6 0x2c2c071823f03f6 0x80a0fdc00b0176) (w 0x6b41588559050e 0xf8c15d80bb047e 0x7ec00580bd07d2 0x7ee24880e302ea)) (q (w 0x177c2328ac70949 0x9ec57f49f58bd6 0x83452947598eb2 0x17c2563c5eb0bbe) (w 0x2c2e46b8aff89e2 0xfa405d823f03f6 0x38c248800b017a 0x2afc0d6809283f7)))) (q (q (q (w 0x2bd64b68af4961b 0xcf41a285730ed9 0x128434e867b063a 0x1c8c3b288bd0852) (w 0x22f603185eb0bbe 0xc7419e83450eb5 0x10a4250869d0cf6 0x9ec3ab87210ea6)) (q (w 0x18c2f585df117a 0x9ec0c487228e43 0xfac10d87211426 0x17405347218136) (w 0x176483821b06ca 0x1d623a9c27b0eb9 0x544274872100ba 0xa541f1811d0212))) (q (q (w 0x6b45868163002e 0x7ec57a8abf09e2 0x2f41f480bb047e 0x17607184910016) (w 0x2a2a0fdc8bb0b1d 0x235a274c5e50bbe 0xde41b882150552 0x85602480090522)) (q (w 0xac41bcc5590405 0x20541f388170366 0x1c841d883fc8e43 0x13a43d04721902a) (w 0x3c43d687578e6a 0x5e4090810b07d6 0x38c021837b02ea 0x9ec3b847598922))))) (q (q (q (q (w 0x38c40b88d68eb7 0xd143c148bd8922 0x103408b869d0946 0x10a42f585e50bbe) (w 0x1eb439a87a11427 0x80c19b854d0f8a 0xdec3908759117a 0x42c025804901e2)) (q (w 0x207411c81790242 0x1740218175050e 0x2b0a390c49101c6 0x38c24881ad066e) (w 0xff410a8b0b0eb3 0x1c841f183e90576 0x12c11c881d032a 0x38c02e804302ea))) (q (q (w 0x1d6c3ae42158922 0x5d410a8acb0e43 0x124402e80430092 0x2904284405d81c6) (w 0x177c1a389a0842b 0x10a43d0475b8bd6 0x1a7425181910e6a 0x177c1a38a370cf6)) (q (w 0xe5c0b881790bd6 0x1eb4071849107c6 0x3ec50948bd8f06 0x6442b987050e2e) (w 0x290445e87110e1e 0x7f40fb82b1145e 0xe5c05f823f035a 0xf8c1f38a5b06f6)))) (q (q (q (w 0x23c03f817102f2 0x38c40980850016 0x155c2f841f78922 0x1cd407d87a0917b) (w 0x5e40c887571427 0xe5c1bd83eb02e2 0x38c2488813157e 0x1244409808f117a)) (q (w 0x21400581f70f5a 0x1dc4248805d1026 0x124402e8171032e 0x142a02ec72101c6) (w 0x13dc27d8a410a92 0x1a24157823f0b16 0x38c24888230362 0x22ec56641f7800e))) (q (q (w 0x2240bb82050262 0x1d7400380050922 0x6440cb828704f6 0x1c07189210ee2) (w 0x115c0a7475780ba 0x156a51bc90703ba 0x74c0ef821d0a4e 0x28dc1fe828d05e6)) (q (w 0x3244d982830be2 0x162c1ca838f0262 0x22400e8b0307ce 0x1d5c467817502e2) (w 0x14248823f1242 0x38c02e81f7000e 0x7dc0d5872083ef 0xc440a7405d80ba)))))) (q (q (q (q (q (w 0x1ada0fbc457097a 0x2a188c4910236 0x202435bc089010a 0x1c8602e84910622) (w 0x1d5e47f80231571 0x6ac11f82511595 0x38c0bb811f0016 0x1c8402e84910d6e)) (q (w 0x7e41428252946f 0xf8a0fcc22b047e 0x250417a40c18182 0x7e40bb4acb8842) (w 0x1c8451b811b01b6 0xba0fcc05d0922 0x109c37a402f8592 0x1c8658281748deb))) (q (q (w 0x2a1c8c3910525 0x2c0a03cc07300f2 0x2c045801d1572 0x96251bc11f0246) (w 0x740054acd8246 0x23fc11f4b05808a 0x204c08f82510016 0x124407183e9160a)) (q (w 0x2bd40c78b0c960b 0x8ac52180c102ee 0x1c004811b0622 0x3060718491160a) (w 0x5da0c7c01d02ed 0x63a4dbc9b70126 0x59a0c7c49101c2 0x59e14682910742)))) (q (q (q (w 0x96257ac2d70f7d 0x174005811f038e 0x46c37b4b05850a 0x1bde142805d160a) (w 0x1322582c1f90eb9 0x9544f281b10a3a 0x2c2e11689290be2 0x1e8438d83471315)) (q (w 0x17ac2f285df0f06 0x2c3621e87a29317 0x262e39a898b0852 0x2c3657e8b0d0e51) (w 0x128c3c183470e35 0x63c078898a961f 0x5e41d083b107ce 0x3845858007032a))) (q (q (w 0xa1437b84910322 0xbd24c5c37b00ba 0xa34234841f145a 0xe340c783e707fa) (w 0x140cb898b0246 0x1740c886f701c2 0x2bc438d44698922 0x262e3c187350f7e)) (q (w 0x1f14563cac70e35 0x79c295898b15ba 0x59c07887a100c2 0xfac56682590996) (w 0x11a44c080c10d12 0x65c0ca828702f2 0x2c145858007000a 0xa1437b80e10322))))) (q (q (q (q (w 0xe82060c49100ba 0x22c45b88130246 0x124458580c11212 0x384003828500ba) (w 0x3060cb87ad0dee 0x21841fe83b70ba9 0x26041f489290576 0x7644e0446991fe)) (q (w 0xa3412a84611317 0xec41d083fd045a 0x19842ea4add800e 0x8c494823f15d2) (w 0x11a456e83e7031e 0x64407080070922 0x30437b8197050a 0x2b141f4446980ba))) (q (q (w 0x48c566818f04ae 0x1bdc07080c108d2 0x30602e8491050a 0xf9c1d889290741) (w 0x7400d812307d2 0x1244070817502e2 0x11412c44698622 0x2a37bc11f02e6)) (q (w 0x124413686f708d2 0x11a602e80c10622 0xfa41f38b0b14cd 0x5d400e84690622) (w 0x124407081710246 0x1322234c05d0182 0x8fa562c5470a92 0x5c400d8469049e)))) (q (q (q (w 0x30424880e102ea 0x47c48e40e180ba 0x30418880e10016 0x95a060c49100ba) (w 0x2a6a05bc173016e 0x74c12c40e18d1a 0x177c350424f8512 0x2da234c5eb0bd2)) (q (w 0xa643ad40b78dee 0x1a862cb89ca8d1b 0x2476146828f08cd 0x24ba456cb0d1159) (w 0xdac14949cb923a 0x111c2304add86ca 0xef422d830d107a 0xdd4146837695e3))) (q (q (w 0xdc6148837086eb 0x17bc0ec81df0401 0x2c161a284a286ef 0x1412138c2711511) (w 0x1182282c28f1236 0x2bc42eb4a89861a 0x15242844af18ba6 0x2542585c5710aea)) (q (w 0xb3c4574b0d8902 0x2c4e02581289623 0x12e2540c5c11501 0xb5c2074b159236) (w 0x17cc29687f2962f 0x2c66163850a8fe7 0x2aca58dc1bb0a25 0x16d42f64ab38912))))))))) (q (q (q (q (q (q (q (q (w 0x2c7e21185d6963b 0xcce19985ef0669 0x237a19ac54b0ae5 0x22443e645738106) (w 0x9ec07d8a589643 0x23c03f837294b3 0xb0e161850a9647 0xdca592c23d03fd)) (q (w 0x1245928219042e 0x20740b988c30d7e 0x1afe1f58925097e 0xdcc593c54d0be1) (w 0x12fc35f808f00fe 0x90402e83eb124a 0x70e0e18b248d7f 0x1afe13e86bf0e99))) (q (q (w 0x2ade04480df156d 0x474109886b1395 0x70a084c7550212 0x2c042881d0426) (w 0xb143a68ab70212 0xfac25f86bf0572 0x121c3a6410984fa 0x1eb2084c27d0212)) (q (w 0x1743c941c387da 0x90408481c30e9a 0x2aec3aa405d84fa 0x2fc119410981b2) (w 0x70c3c946bf8b12 0xd444c48a80956f 0x177c39a87ad0852 0xb5c3e049898bd6)))) (q (q (q (w 0x2c960fc87929577 0x1e22594c3ed0e9a 0x2ca43a181f90386 0x7e60cb874c8387) (w 0x17602e827d0386 0x261a0e1c27d0e99 0x17c215ec3e1057a 0x11410041fd83fa)) (q (w 0x2cae2a985f09653 0x17613d805d0eb9 0x2ac2594cb290409 0x204a1aec35d06da) (w 0xbdc3e94b2d90e2 0x1a444414b2f851a 0xce4167833d081e 0x124c2ac808f0cae))) (q (q (w 0xa6415f465788ea 0x208622288209107 0x22e2598c3450949 0xfd447e48b9821e) (w 0xd661ac80b89667 0x1f3a574c0bd15d1 0x124440947cf8912 0x26e624789b89027)) (q (w 0x25ca080c4790201 0x17cc47c4973891a 0x21f6248887c91f3 0x2a92553c48f154d) (w 0x122c4be4aa5891e 0x22de24788b6966b 0x2a6a543c5f3150d 0x15544264a9b88ea))))) (q (q (q (q (w 0x257623b895c909b 0x1ba2433c47910cd 0x11fc4de46e98b66 0x271623b89c4937b) (w 0x2032517c2c1145d 0x11dc514480d88f2 0x28062478a009453 0x299253ac5a914e9)) (q (w 0x17dc5824a6588e2 0x2c6e2df8b1a960b 0x20d249dc5e51275 0x1c41148358b6a) (w 0x2a8e2f98aa29047 0x2bca57bc49315ed 0x645814af38316 0x2b8e2a98ae29607))) (q (q (w 0x140a4afc47712bd 0x16f44a545038bee 0x254e23f89529297 0x19da2bcc5db0af1) (w 0x17dc52946778b6a 0xba62a882e894a7 0x21da54bc493152d 0x11f442d48778bee)) (q (w 0x129e2f984a690b7 0x15f252cc5c114b1 0x11fc364457d8b72 0x183e2db860e8d93) (w 0x25604a8005012d 0x25c204bc4811331 0x16cc43349718bee 0x203613e880c90cf)))) (q (q (q (w 0x2c124ccc47514e9 0x11c45694a7588e2 0x1b962a786e495a7 0x2cb2580c5471601) (w 0x11c42814b058922 0x140e23b894a88e3 0x27422bcc2630af1 0x153c50d494b88fe)) (q (w 0x19de2fa867693a3 0x2a5a33fc47b0cfd 0x16c43f94a1b811e 0x23b62f988ec8fe7) (w 0xc721c5c5ab0715 0x11bc14c834700d6 0x89c01d894688df 0x102c05780d7046e))) (q (q (w 0x2a6c2c2857f081a 0x17a42f284c30702 0x105417b40d78bd6 0x644ef45ab8096) (w 0x277e432815a928f 0x2a5e00280070251 0x196a54dc38109d1 0x177c3ad82bf00c6)) (q (w 0x3ec572465b8bd2 0x1d6e02e85e50bbe 0x273e0bb8005139d 0x1c72572c8250941) (w 0x1c92596c785068e 0x17c259bc705068e 0x7641004b3982d2 0x139435584c49677)))))) (q (q (q (q (q (w 0x1a2c3568a0f1452 0x1274431869d0cf6 0x13162f585e90bbe 0x1aae246885302ed) (w 0x1c4c3968af30f31 0x229a431c7b10f4a 0x8140d6820303b2 0x1e52507c7530a9a)) (q (w 0x2cf639387890cee 0x15bc50381ad0a11 0x15be0ea81e30402 0x1ee63c282990f71) (w 0x15bc59ccb390511 0x1d72507c753141e 0x70c13d8a0f0a9a 0x2cfe2a6856e941f))) (q (q (w 0x1d6a5a0c2990cb5 0x2bec38b475b8852 0x17ac2ef84a513ea 0x13d450b850a93eb) (w 0x2c044874c942f 0x285c0e284cd045e 0x804507827d047e 0x2d0e2ab82051652)) (q (w 0x6400580d90385 0x155c1028b291686 0x75459c81c29653 0x1c6a59cc201040a) (w 0x1a363c187930d1a 0x1740bc81970f5a 0x1e3a5a1c7b700c6 0x1740b080e31682)))) (q (q (q (w 0x1f125a0c34702f2 0x1240ff4b45941e 0x1c825a3c08502e6 0x17bc0848b471186) (w 0xa40d047219672 0x92c062825f01de 0x186c306838b0c02 0x1aa434e806501a2)) (q (w 0xd444fa868d057e 0x1efc3d687350532 0x17942ef87930e36 0x1e0c507805d0bd2) (w 0x7fc07881b90f6e 0x2c006808902ee 0x2ca412089210aee 0x2d142ac85530bde))) (q (q (w 0x6540c8819702f2 0x8fc11187210182 0x2d0c0bb40299672 0x17bc11f80290176) (w 0x2ca40ca8b390ab2 0xa646187210182 0x1962f485df1105 0x108c23440c5868a)) (q (w 0x218c210841f06f6 0x1743bd878b0f4a 0xd14032879281a3 0x33406887ad0f06) (w 0x12402681771026 0x654014808503fe 0x1c840bc81970322 0x17bc594805d168a))))) (q (q (q (q (w 0xa659c85590aa6 0xd243a1819d0e0d 0xa43a640d1868a 0x1adc0ba402984fa) (w 0x80c024816e81df 0x3bc2f7800b010a 0x5be0fe817481df 0x7f60e18029047a)) (q (w 0x70c0fe84870f59 0x218c588866c83fb 0x9cc031807f115a 0x1743bd88df04ea) (w 0x92e24b8029035a 0x1fc39a81890d19 0x92c46f827300c6 0x8f457b80c100ba))) (q (q (w 0x17bc0fe8029035a 0x92e14481c3091a 0x1cc438b8af30989 0x9d4139807f115a) (w 0x1e3c3ce829911be 0xa24125877f0f66 0x68c02e85ef091a 0x30407780a915ee)) (q (w 0x6ac0d681c3047a 0x7f424b8a0f0052 0x1dfc55a878e81df 0x3bc0b741fd8bd6) (w 0x3be0e18029047a 0x1eb438d807f1039 0x1f143c183450692 0x12f448084be82df)))) (q (q (q (w 0x2bdc0b7424b924e 0x3bc014823d035a 0x1eb2077ca0f0386 0x70e077816f832e) (w 0x1c6a1c5c4290e1d 0x6540e1861b86a2 0x71459741c381de 0x21cc060811d0566)) (q (w 0x134336c00b01b2 0x156454a83370406 0x1c5c57d8493011e 0x283c19e81c30f52) (w 0x65c01481ad0356 0x17f20e1c0ef032a 0x10a456f8657059e 0x30408e878f0f3a))) (q (q (w 0x23c2ac887301e2 0x3642f285df0926 0x1e3c14c84c4866f 0x2b7c1bd82cf0eb2) (w 0x2bcc07d84e90852 0x1ecc0d581a300ba 0x18c0fe44c5835a 0x123408e81770182)) (q (w 0xdd43bf84c50f3a 0x6ac05480d9066e 0x1cc401481ad0f66 0x19ec0ca87170322) (w 0x65c3d484a50d3a 0x5e42ef805d141e 0x2a60e185eb01de 0x12344298b4102ed))))))) (q (q (q (q (q (q (w 0xe0c3ac878e83fb 0x2b7c262837b059e 0x7f43ce80fb09d2 0x6ac02e83750efe) (w 0x1ea40d687b302f2 0x204c15941fd8e2e 0x134024833b0fa6 0x124c2ac8203009b)) (q (w 0x2a4005808503fa 0x6b40d58a0f0e62 0x6540c881970052 0x132054c1c301de) (w 0x80c336804d8926 0x6b4249808f0ab2 0x286a0fec0290356 0x5dc08e81fd038a))) (q (q (w 0x80c026800b01b2 0x6ac249808f0ab2 0x196a026c029035a 0x28a43d0887f091a) (w 0x1e0c38d87c90532 0x1a2c0ca80090f6e 0x6ac3d684a50d3a 0xa40d68197009a)) (q (w 0x3bc0bc85df00ba 0x13920fec1c30bd6 0x1e0c14c83d11392 0x1742f585e90f6e) (w 0x1a2c0fe822f0567 0x1eb4252869d0d5a 0x68c0d68197009a 0x5e42ef805d0052)))) (q (q (q (w 0x1e4c0e185eb01de 0x26243d041fd8182 0x1aac3d0433786f6 0x214032875b019a) (w 0x2c3c187ad0f92 0x6b40d5805d0f6e 0x70c0148179164a 0x7f40778197009a)) (q (w 0x1ab411c82b280cb 0x1eb4252869d0d16 0x68c02e85eb0bbe 0x65c0bc8029035a) (w 0x19402681c301de 0x2b0c1ca833680bb 0x1e4c38d849101c6 0x6440ca804d00ca))) (q (q (w 0x6b40778179032e 0x2a402e80290356 0xa607781910e6a 0xa441d983730971) (w 0xa43a6404d851e 0x121443a402984fa 0x9ec014875c80bb 0xa410987528053)) (q (w 0x1962968a528053 0x2b9a054c2d70a2d 0xed41f140ef850a 0x7f601487708387) (w 0x28ca13dcb3b0ae1 0xace0ab827d85ae 0x153410c856f0511 0xb2e165802c866f))))) (q (q (q (q (w 0x95219dc481083d 0x86457783838472 0x1e84514879287a3 0x1a2c3db87c90f06) (w 0x9a41e844c58d3a 0x1d321e8c1fd0382 0xf443ae84e984fe 0x8b40e4825487a3)) (q (w 0x15c42cf8a888adf 0x1c0c0e3812a8bfb 0x279232bc25704aa 0x1ae428b465b845a) (w 0x8b432b85908cdb 0x15fe1c0857e8caf 0x1a3629f884b1495 0x241a355c1d904a9))) (q (q (w 0xa1c077445788ae 0x1ab6134885c81df 0x196c45d80ef81de 0x33c16d863e8d6f) (w 0x236c0ab831b0a26 0x1b5c36a87f70d02 0xb6e01485eb0bca 0x35414c888f02ad)) (q (w 0x16141bd8abf0f26 0x14b4261834905b6 0x1efc3c180f10446 0x18c00c82550f6e) (w 0x155c2a98559125a 0x6ac10081ff0bde 0x17ac2f485e5001a 0xb6e0e082690426)))) (q (q (q (w 0x151431fc06103cd 0x7044ba800a8d73 0x1d4e0e0892c8e43 0x10c0ffc38303fd) (w 0x1f1416d871a8707 0x2443e483d10e9a 0x9a40e081ff0ab2 0x6ac39040918426)) (q (w 0x6740bc80910402 0x7043a983830512 0x1d7435b821304d2 0x10cc3d040918f9a) (w 0xe542c642db8e6a 0x1ade1ca89808707 0x3ce07a80f30c05 0x1b1654386c511f1))) (q (q (w 0x1c862928a3f0a4d 0x1d4e135811104a5 0x1d663308ae90ba9 0xf8c1f482bb1201) (w 0x7243fd8a3c8eb7 0x1040f347d384d2 0x21761a488f890a7 0x4aa431c4130739)) (q (w 0x77c576487388b2 0x220e106870690ff 0x1a8620686a10b91 0x1ffc3f086970dd6) (w 0xa6439e48c38b66 0x21ee2aa887a9203 0x1b1c3ff84d5159d 0x4143158865132e)))))) (q (q (q (q (q (w 0x1a41a4880d0b82 0x27260e089749313 0x27d6244848f0eed 0x1ac16b8a99093d) (w 0x286e07b8728941f 0x2042514c15b101a 0xa42df81bb0a2a 0x16fc0dd88dc8a2b)) (q (w 0x10a450748dd8052 0x1d9c3b287090ec2 0x283e05c876b0e46 0x28ce3bc82d70f2d) (w 0x286a51fc5bf0491 0xb5c3394a1b820a 0x294e13682548ce7 0x1daa31fc1d10c7d))) (q (q (w 0x1c7a544c5bb0b6e 0x1c8a54ac0fb020a 0x3543b14a9981f2 0x60c3884adf8e76) (w 0x20044064ae78302 0xc6a577c02903e2 0x2bba414c1f11052 0x19c432f4af380ce)) (q (w 0x1d841a38a0e8ce3 0x1c8c384818b092e 0xd861b083348317 0xe544a0875b0839) (w 0xb043e749418912 0x1c43ef42c18572 0x11fc4ab4a0f94ea 0xa42f98b1c92af)))) (q (q (q (w 0x2c460ca828895ef 0x16924d7c029135d 0x16c22f4b1d8772 0x1b7202dc149028e) (w 0x8dc114859b0ca2 0x11401f81e68453 0xa6416b87b0846f 0x2c6a2cdc31d0636)) (q (w 0x85c14446518a5a 0x2c960e387fa8dbb 0x86c1444b2984d2 0xccc1af8338965f) (w 0x121c097808b0546 0x17cc1a488b08547 0x1704417840e86bf 0x2ce60d68376905f))) (q (q (w 0x7bc59dc1a3142d 0x131c2a788790372 0x108c0a541ef8bd2 0x2d0e033815a9683) (w 0x10d43344b45820a 0x2de05b8170886b 0x144a21ac4390869 0x109c251443991b6)) (q (w 0x22c62d888b0968f 0x56a5a4c43d0e4d 0x42c48f4b4b80e2 0x7e175801e923f) (w 0x2bda5a6c0f70e4d 0x10e62da852d0872 0xe7253eca7d0cbd 0x1a821cec595129e))))) (q (q (q (q (w 0x57a350c6ed1112 0x2d3e01482491066 0x2d1e2f98351168d 0x2ac00782b70cc9) (w 0x17241808033075e 0x56c0ac84a10946 0x2094375813d0276 0x19643f4862110ca)) (q (w 0x98c07b843d048e 0x17d423985b50052 0x175c503845a8067 0x7740a340ab8a7e) (w 0x26f4349895c8603 0x18865038446875f 0x2a025a8c12f0971 0x1440f34b538852))) (q (q (w 0xeee1dd814e80a3 0x1e325aac3510acd 0x10a42264b578b7e 0xa4a5acc0290b82) (w 0x22ae2b888ab0626 0xd821fdc3fb0ae9 0x66438643618442 0x2d7610688f896b7)) (q (w 0x12ea455c3b71155 0xdec4af4b5f907a 0x74c0ef852496c3 0x2d96261843896c7) (w 0x2d9e2b88a0715e1 0x14c25b4c4230ba9 0x1c440645318c0a 0xe6e117839a8c0b)))) (q (q (q (w 0x238e2e082d711c5 0xa4213893d1689 0xd40294b6b8bea 0x172c06780d3060a) (w 0x1bb44b4813d0492 0x1a7c3fb86230c1a 0x98c2da80290d52 0x9d4597403581ee)) (q (w 0x16c42d9879a80a7 0xc162d7879e827b 0x1fd25b6c5a90f91 0x1f7c25247f5868e) (w 0x4560e681148fbf 0x41e001861d020d 0x7360ae880103e9 0x78c30ec1d904b1))) (q (q (w 0x1a862d986a09003 0x25bc25083cf12fd 0xf244ee43cf8bc2 0x24ea1e4c3cf078a) (w 0xd443e343cf8802 0xc162d983048803 0x24ee2d885af0f79 0x1f324b7c2f90525)) (q (w 0x2c3c4eec735087a 0x1c2c1a2871696df 0x16e43e54afb95f6 0x25fa182c3050f46) (w 0x3e449f497f81e2 0x2dc61a8844c927f 0x2a7c1c085830c4d 0x50c12b45838b52)))))))) (q (q (q (q (q (q (q (w 0xd1c3bb4145828a 0x2dce25084a5084e 0x2dd606a807102b9 0xf1e34b83c70819) (w 0x2dde2dc85bd0f79 0x1efa5bcc26f10d9 0x1aaa5bdc7c50a66 0xf1c4ec46ab84de)) (q (w 0xf221e3c7e50ffe 0x24fa1e3c3c70bc2 0x100c1e943c98852 0x1ffc3f289d90d1e) (w 0x1df42db878087a7 0x1876137861c8807 0x2bb2347c26f14d9 0x95c116861d8c3a))) (q (q (w 0x1e725bec26f127f 0x1c3a5bfc7c7084e 0x4aa5c0c71d084e 0x2e160518b838086) (w 0xd9e2b8836708c1 0x18862f786210bad 0x14fc34783bd06cd 0x87e10f85ef1496)) (q (w 0x29221b3c4230945 0x1fdc54f4b8781e2 0x4142e083c69713 0x2e36249874c9717) (w 0x26ba5c7c67b08dd 0x3ec39249af8446 0x16d43d14b918eee 0x2e561e58b529727)))) (q (q (q (w 0x2a7a07fc0ff0cc9 0x10141e74b9790ca 0x1fdc3458408879f 0x1282202c6a90d3a) (w 0x103a1e7c405079e 0x1be4226888905f6 0x16dc3cf4405884a 0x4aa204cb770f36)) (q (w 0x4ca5ccc005000e 0x232a5cdc005000e 0x2e4a5cec27908ba 0x109c5c54b938b82) (w 0x1efa5cfc7a10f9a 0x141584ba19192 0x2e9640085709747 0x2e9e24584930e81))) (q (q (w 0x2e9c39e848d0eed 0x1c9416b872e974f 0x2eae23787b69753 0x46c5d6c1b10015) (w 0x95c43684c9175f 0x2ec6116892913ca 0x13225b6cb6d0f25 0x21b408d839d175a)) (q (w 0x1234116892904ae 0x1f1c2d887ba90db 0x1e8c2de87c0975b 0x14b43bf413d827a) (w 0x16a43da4bb38efa 0x1e6a454c8a90f16 0x19925dac7c1084e 0x6ec4ca437f86fe))))) (q (q (q (q (w 0x2ede214895c932b 0x19b60dd866d0201 0x16f408182dd0821 0xb7623085d68207) (w 0x2a243b785bf0f79 0x1e442db878c9513 0x2eee13a868c9773 0x1a625dec5b70f81)) (q (w 0x2e265db817f1712 0x254a5dfc60d0499 0x2f0e16b8bc181f2 0x1dac3a38b450e29) (w 0x1cf45a2870a978b 0x1c40bf8a28978f 0x1d943bb87410e52 0x1ec423787149793))) (q (q (w 0x1da423787089797 0x10a44158a9e88df 0x1dc42df87be979b 0x1d1c2df873a979f) (w 0x1efc2de87a097a3 0x220e441874897a7 0x220a2c3c58707c9 0x19243fb81f302b6)) (q (w 0x1cd454e87a097ab 0x2a763b887bf0f9a 0x1cd43a680f70cd5 0x1daa5ebc7710f9a) (w 0x2a7c5e44bd98b6a 0x16fc2d8877297b7 0x1d84408877c97bb 0x1db40dd87ba97bf)))) (q (q (q (w 0x136427c87b097c3 0x159c2b4850f09fa 0xc6c18e829517c2 0x7cc5ef81f10346) (w 0x17b436186490d02 0x143e2f787e10cbe 0x1cea1b3c3670bad 0x1db25efc76100e2)) (q (w 0x834385492b9256 0x3dc4de477f8efe 0x20b65c9882c97c7 0x1c8a5c9c17f12d1) (w 0x2f965148bdb97b6 0x2f9e2dd85b50f95 0x2f9c3b985af0edd 0x1c2407b870497d3))) (q (q (w 0x1d8a56ccad9041a 0x2f143cd4b4d969a 0x2fb61348b2e97d7 0x2a665c58a99078d) (w 0x8a20c2c18516d5 0x15f42e480ad0756 0x1bb409d86e910ce 0x189c30f88311112)) (q (w 0x16cc033817d153e 0xfb41e740ad84c6 0xeae1f680d507a6 0x1f121e7c199165d) (w 0x1284402842314da 0x19c0ae87f70d52 0x9dc06a83cf0e36 0x17260cc805287a7)))))) (q (q (q (q (q (w 0x20142118a6d0f1d 0x2e1c3b1461f8942 0x1aa43fb880d02b6 0x172438680670c3e) (w 0x9dc5b683d30f0e 0x1e821e9c497156e 0x1e4c27485c98756 0x123c24584e907a6)) (q (w 0x60c3a643d38e9a 0xf2439a43d387a6 0x3543c943c98f42 0x13a424b8ab70792) (w 0x187e24583d3091e 0x1d32536c2690add 0x62438f461f8c3e 0xf4c30f8b6b8306))) (q (q (w 0x1dc4464869a87a7 0xd144b2461f8bc2 0x2d345a5469b96ea 0x1eca5a5c77512cb) (w 0x1c434d885b0532 0x2e2e34d87c4970f 0x18825f7c4e90f06 0x2fbc10e8bf18a7e)) (q (w 0x9d424b8ab7092a 0x87c0cf4bef8f26 0x2f343d0421f93e2 0x1f143c18071068a) (w 0x1224274821f0e6a 0x2f9210fc49717de 0x2dec4d34be589d2 0x29d419e87c50bde)))) (q (q (q (w 0x1e842148bb7179a 0x189c31288890d3a 0x1cd43c1807117ca 0x2fbc24484e9043e) (w 0x16f458b421f84ea 0x2dac10f874c934f 0x2adc5c58792843f 0x14fc3c18b8b892e)) (q (w 0x125c24a844f0bae 0x2bea5e6c27709d2 0x108c34788430332 0x189434e84a1094a) (w 0x3c43c1807102b6 0xf925f7c277127e 0x1754355823b0cc2 0xc7421182950bae))) (q (q (w 0x27c25f9c34514ea 0x2fcc3e2868f0286 0x18ac31286810d3a 0xfac3c1807102b6) (w 0x9dc49f80f117de 0x1c24302870e8d1f 0x1db4302879c97df 0x14fc10e88d297e7)) (q (w 0x9dc2f78b9d079e 0x2e76302877091a7 0x1efa5fac7a10f06 0xb3c16b84231476) (w 0x2bec3e2831b14ea 0x17bc24b83cf11a6 0x1a0434e878304ee 0x1c45fa862b0c4a))))) (q (q (q (q (w 0x122434787830f42 0x87e10f84e9179a 0x234c0ef8afb06cd 0x87a1b3c277092e) (w 0x1c1a10fc74d0306 0x5e40c682890436 0x87e1e9821e8d1f 0x143c2b48a571015)) (q (w 0xb3c5b1880717c2 0xc7418d87fb052a 0x77c57d85d31096 0x17bc24b83cf11a6) (w 0x1a8c363869d0cf6 0x6e40f981a304ee 0x1aa4324820903e2 0x143e1e7871a87a7))) (q (q (w 0xa241e9806b04ee 0x124424682770322 0x2e545ac4a3b8926 0x124439a87710f26) (w 0x295e33d831d022e 0x21b45cac87f0511 0x24fc3e9816d02ca 0x1a742488a5710db)) (q (w 0x175a52bc2751476 0x87434685fd8bfa 0x9d42f7853f1496 0x123452b87a0979b) (w 0x2fde10d8b1094af 0x125c52b8bcd15f5 0x2fdc51d8493091a 0x1ac38d4a3b84ea)))) (q (q (q (w 0x9d451d8bf714af 0x6441b382889477 0xd9e13a8bf70926 0x2adc5e68afb0949) (w 0x9d45fb8367092e 0x28ec2498491091a 0x7f21b3c4930f06 0xd9c13a849110da)) (q (w 0xf4e52b83d286cf 0x210a436c18d0e19 0xf4c4698afb1362 0x9dc1448497156e) (w 0x1244246821b02f2 0x5e413b82890926 0x43449f43d386ce 0x6341e7870a91a7))) (q (q (w 0xd9c249827707a6 0x6240c6870487a7 0x24fe13a8bf68e17 0xd9c1e989b18e16) (w 0xf3c0c6870887a7 0xa44d8827711a6 0x87e10f836707a6 0x1aa43fb8b9d0e99)) (q (w 0xd1c1e78b8086cf 0xd9c1ff84a50942 0x2e345a2870c87a7 0x1d82469cbc7091e) (w 0x123c3ca49b1891e 0x1a7425084270f0a 0x1dc41e788d30c4a 0x26c43b143d387a6))))))) (q (q (q (q (q (q (w 0x2e345cf877091a7 0x125c1e983c3092a 0xd9c58743d387fe 0x1e0c3e68427079e) (w 0x125c1e98ab7091e 0x1fdc302874c86cf 0x2f7c5ed43d38d52 0xf4c3c149b18e76)) (q (w 0x1aa43fb83ff1362 0x2d1401a4a3b8942 0x2e3446987950e4e 0x125c4568315091e) (w 0x28ec35487f707fe 0xffc24b88ad0942 0xf4c3fb89b091a7 0x1d321e9c3ff0d52))) (q (q (w 0x172c37987f717ea 0x28ee39a83ff04c6 0x14ac19e89f70f89 0x28ec58784a314ea) (w 0x123c3c185ef07a6 0x1f3424b8771156e 0xffc24b88ad105a 0x125454c8b8c87a7)) (q (w 0x22b41e988d30786 0x125c1ff882d06ce 0x1e84244879286cf 0x27d64fa877493ef) (w 0x1fdc51dcb750e99 0x2ac40ae4a578d52 0x295c5d380d5079e 0x143a5a2c6a90fee)))) (q (q (q (w 0x27dc5a284a5068e 0x1e82287c78306ce 0x143e1b3850f0916 0x2adc4fbc4890f41) (w 0x259439f4b45892e 0x25964fa8bc90912 0x22b42448b490f29 0x123c3c34b49892e)) (q (w 0x1aa43fb89650916 0x250a4b2cb490942 0x3545c94b4995ae 0x2d2424587650e52) (w 0x1aa43fb8a57174e 0x12824b2cb4512ca 0x143c4b28a5793ba 0x1a3a1b3c367168a))) (q (q (w 0xd9e1b3850f8306 0x129425084271659 0x1c3c244870c8d1f 0x1e125a4c9f5068e) (w 0x1fdc3028725006a 0x11945bf4b9d8d52 0x128457d848b1702 0x109c3e64b7f894a)) (q (w 0x2e925d3cb0f173f 0x125408c821d0bde 0x2dfc5a483c316de 0x2d26252833d092e) (w 0x12845a483cf13b9 0x2e125a4c367168a 0x7945cc89750596 0x28242b8880103b2))))) (q (q (q (q (w 0x128c3e2821b067a 0xf3c3c18afd14ea 0x17bc5a483ff174e 0x2e7c3d042cb86ce) (w 0x122c2478ab70942 0x1cfa165c4970596 0x1d0239fc70d1686 0x25d6078811902b6)) (q (w 0x2ee444f8b750805 0x8b44fb8b6d0ffe 0x25d444fc257145a 0xb2c35487f7104a) (w 0x26fc27d497586ce 0x17bc2b888a7067a 0xb5c26f87b0937f 0x2bec50b831b063a))) (q (q (w 0x7d43f08783137e 0x6e40e984cd16ee 0x20045168239045a 0x19ec2f7825704b2) (w 0x3c40ad874c937f 0x19244ba89bf13ef 0xb2c354869d0fee 0x9624bacab106ce)) (q (w 0x67c14481d313ee 0x1fdc24b8ab112ea 0xf3c1b382cb0d52 0x1c406a89f492eb) (w 0x3c43a6815b02b2 0x1aa43fb8825113e 0x1cd244fc3670596 0x1c43c149bf953e)))) (q (q (q (w 0x25d444f874d137e 0x227e16586a90fee 0x8b45bb8b6d0ffd 0x3c44bac257145a) (w 0x27f43c649bf82b6 0xd841e387950f1e 0x4f4264859709ce 0x15bc32d86571252)) (q (w 0x1ffa1b0c497115a 0x3341b08b6d060a 0xf3c4ba80f102b2 0x1e844df80670e36) (w 0x227c245848f171a 0x1a7c41287f70dda 0x143c1b382cb0d52 0x25945a28a568597))) (q (q (w 0x12541e188d286c3 0x1f921b3c3ff07a6 0x259425043c796da 0xf4e24b8273115a) (w 0x9cc4568a9911a5 0xd821e9cab707a6 0xd8624b827306ce 0x123c5c6882d07a5)) (q (w 0x9a424b83610916 0x9cc5b543618596 0x1f12165c2cb06c2 0xd9e3c18361868a) (w 0x60c38343d38946 0x12343d044e7831a 0x195e13988968a1f 0x1efa44fc2cb0322)))))) (q (q (q (q (q (w 0x21de38d87c510ee 0x129e3e284a70f7d 0x2bec10481df03de 0x9cc1e786490512) (w 0x2db440583d30d52 0x143c3e686c1084e 0x125c55b84930322 0x434127450f8922)) (q (w 0xb2c44f850e849f 0xf1e18283c68a1f 0x202c4f284c71539 0x1e843748734913f) (w 0x1dc43e6889f0446 0x1284354860d0fca 0x143c4568ab7078e 0x12344168491092e))) (q (q (w 0x21e454e489f8596 0x1ddc035870e91a7 0x259410681f292cb 0x285a4bac79d0e1e) (w 0x26fe26389e50472 0x15bc12d816d1761 0xf1c44f822d04d2 0x143c4568491156e)) (q (w 0x5b6165848d092e 0x1c6a1e3c1890e49 0x227e5fb850f831a 0x18343f088d316d9) (w 0xcf424e86a90d3a 0x7544568571114e 0x20b42f7827303c6 0x124424b8ab7091a)))) (q (q (q (w 0xd8424e48d3913e 0x21e454e8659104a 0x21e624b88ad1016 0x2db24fac1890e61) (w 0xf1c4fa847110f2 0x9cc0f181d5115a 0x2adc44f828311a6 0x12442468497105a)) (q (w 0x227e0b682cb0926 0x74c385810d04b1 0x9a40bc828917ee 0x5b4165889f11a7) (w 0x93a165c1fd02db 0x26643e4424f8322 0x13ec14a87a10f26 0x8e411688a7099a))) (q (q (w 0x59412b8801145a 0x12342f789f1043a 0x259418d489f8922 0x1e024ccc40f0eee) (w 0x1dd439287771536 0x133450b84c493ef 0x26641678b63098b 0x95412c823901e2)) (q (w 0x22b42f281d30ff6 0x1a7408b867b092e 0x2eac3c949fd95f6 0x1312504c7830e36) (w 0x95c5168239045a 0x227c4fe828902ca 0x22b4250869d0d16 0x12342f78bf7049e))))) (q (q (q (q (w 0x124424b8ab70926 0x9a4165816d09d2 0x9cc1e7424f8596 0x63439187090597) (w 0xa412788d30312 0x172a0b6c16d09d2 0x322127c7851766 0x52e0a3814b077e)) (q (w 0x2e2a0b6c21f02d9 0x13a43a6880b12f6 0x86c10e8afa843f 0x87e1e1821e877f) (w 0x1bec4ec885713a9 0x13165ee8bd8879f 0x200a1e7c0d5079d 0x200e37d86ff10ae))) (q (q (w 0x216c3e3897b0f71 0x60c3c280710d36 0x1f9c19e8802913f 0x234e34d879c9007) (w 0x87e0b6821f0f05 0x13a45588afb0fbd 0x1e74106806493ab 0x170c2138b81176a)) (q (w 0x1e0434d87c280cb 0x87a4fec3ed0306 0x1554405421f8306 0xf0c0b685f1043e) (w 0x1f9421183ce843f 0x1eec2df876c879f 0x60c1e74a998d36 0xa6442d43cf87da)))) (q (q (q (w 0x25ec54c878295fb 0xfb40c184e91322 0x26345e74a9982da 0xfb40c18b869687) (w 0xf3c54c8b430f06 0x2a660b6821f09d2 0x2b443ce898d100d 0xfb454c87770d36)) (q (w 0x13a40b683ab01aa 0xf3a54cc183043e 0x2a644be87a1179e 0x60c274816d0756) (w 0x2b1432d4a99843e 0x1a6c5d64b438be2 0xf3c2d88a6d0efa 0x2d0c1f68183113e))) (q (q (w 0x644944b4982da 0x2c19e81b1055a 0x95c07881250fb6 0x279426482691652) (w 0x60c2748b4912fa 0x8b410f80d507da 0x1dda156c16d1532 0x29b4360813d15a2)) (q (w 0x3541f68183113e 0x15542644b4982da 0x25f409e89e51006 0x5b411682ad1692) (w 0x3541f6818309d2 0xf3a156ca99043e 0x2bf2401c9fd0b5e 0x16bc3c087b500e2)))))))))) (q (q (q (q (w 0x227c401897b079e 0x1e061f6818302da 0x200e49d8bbd0f95 0x5b44ed489f879e) (w 0x1e044be889e9277 0xab410f84e902da 0x87c0c184e90b92 0x1284211898a855b)) (q (w 0x3c44a186250d3a 0x60c11687fb04ae 0x28f42e4c26d07da 0x100c34d87ba8f03) (w 0x27f41e785b70f02 0x17245dd83ed0306 0xab40b684e9043e 0xcb420c44039532))) (q (q (w 0x128401384230146 0xcf430b869d01da 0x250c3ed86290c4a 0x9540cf80f10eb2) (w 0x764144892d04e2 0x17c4576887f03ca 0x9b406a83ed0306 0xab42e48403092e)) (q (w 0x9c60b684e91532 0x60c1d588d30eed 0x262c463432d87da 0x27643f280f10846) (w 0x2eec196897d0812 0x2a6415685c904e2 0xfb40c184e902da 0x1f0210fc21f01aa)))) (q (q (q (w 0x1ec2138cbdd098a 0xf8a156c7690b7e 0xe0c1ca85a50772 0x13244f2823b1016) (w 0xf4a196c97b131a 0x3c421181590fba 0x13c41f443ed8832 0xfb61f684208807)) (q (w 0x5740ac807115ad 0xa3c1dc89868843 0x9cc5ad8288898b 0x23b459e8209041a) (w 0x26441a2878d0a5a 0x1dd4405878f00e2 0x13c624b87950ec6 0x146c2d283bd0831))) (q (w 0x10622e4c9e50b22 0xff42248a8d0a36 0xf8c5618a97054e 0x172411d894107d2) (w 0x17261ca85f11322 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(8,6775131975356348764950071230414920),(11,1630345),(15,8080624277619236724887),(16,1035947225669755031),(20,516155),(23,14563803273),(25,37782510797047329315872797),(26,58654781771952103278267403828260478992),(38,594279229125663118201359810704),(40,1062952877965000717),(41,16979853457),(45,41875225666782005104206695762565955729),(46,15101190319),(50,326709956584899491824011356127641943269408),(60,87420973490319),(72,9298172425880713289774),(74,927837191354318991),(75,1058469622188753101),(84,109412288162616967747461162),(85,9335137999661731020957),(86,1427417849509715507770142794122670834339495953),(91,8191201148272062488730),(92,1835103),(96,14429708351),(98,2292167330180429690711001501270038),(101,8302003222551797006486),(104,5940563222603443593246),(107,4126108869350813421877416341170379249353744442),(112,21269980649851854681295169527417667606),(119,15973441711),(121,1841989291971141638),(126,1842004685268148230),(127,225330477396380492665574211590),(128,12765561280205473407007),(129,104576031423285595711201291),(131,27202970889757340920266758),(132,999890387480076435),(137,707150362641645626),(138,846779546028187787),(139,3383643),(150,981886983952629915),(151,123709286916303),(158,138554170359931),(162,995398333932773533),(165,6936696433977169428620),(179,599230687051358743942025887890),(181,599230082477750456137203007634),(182,1004373092158128175),(183,10805829728),(194,2535541389237194631481143540834321),(197,38884340952089902338810253204984905775),(199,968383331963191431),(208,27112407080),(219,891425031500265368423651409990),(225,9039904513996642492566),(230,1906700021514556485133593624100878),(247,6125889411706154261399126264905775),(251,68010268631032906560807060),(252,15100813342),(253,1099011915781652655),(254,1523775),(255,6936818041613878378638),(259,130853629116558),(266,1049465171914449046),(271,47757292678161568786407455),(276,526983834202693650),(280,8965964399367460831366),(283,1062952877964779659),(293,8302034749948278931616),(295,63143441561285572801942744025963020348),(301,12550815898),(312,138554170097787),(317,8892402614600339939494),(318,86744375583969815250460686),(320,1751934893556088862),(325,220457719136328),(334,25995004526041467670028294),(337,4564081966759460568121346274443399),(342,1053968769125146726),(345,17780331215455261638169468966365478926),(350,70428415494743934782554318),(351,2596440612436383308479007469862934),(352,1094495120404390089),(353,16108036305),(357,1286289),(365,119857237434461),(366,626468994766882928522834706588),(368,55497418992198156086805039802011418694),(371,8707921672961913077899),(372,129207784661199),(382,13355992207350704087117),(384,6936772996820303560852),(386,138554707230843),(389,1067475172176052429),(392,968376734960574611),(405,2596388618048186536252679733690382),(406,9298253520365116153975),(407,15772278879),(408,1040449725382910154),(409,936862535504150670),(410,1085495067505451184),(411,16174669984),(413,1013430877135913114),(426,8892366588004559020166),(428,16040321119),(430,8892344068353730928655),(431,20771662180298961391694178605603356689),(432,131947905556559),(435,131955220553809),(440,8265100726655300206736),(442,1080987069898670224),(443,130307094601894),(444,932341891634380942),(446,27506272503542194532073478),(447,284752506234715910802440798214),(449,1099011914909573335),(451,61483650561591430563878382284814598228),(452,34457559077345613054541842),(453,8043428987816261165072),(456,968389932053233811),(461,133605831172243),(462,8966135553199758000274),(469,2596440612436604687426138247790623),(471,17780290650635751476184418908645834769),(477,66498926925102680015872140),(479,113261576724561),(483,927827291655487521),(484,36224627257979097173782120007114940438),(487,36890519047684141837327589177010143263),(488,16174530623),(489,871582330806719663732727447584),(490,15973703895),(502,21925000240802830508531975808373110663605699993622),(507,15034163414),(509,72846488431829688939323532),(512,9298239945236414078993),(513,72241841117653475872006294),(514,21270122678713468661125789921667448858),(516,133056612221051),(528,389317259151364486269027935060214692438038),(538,1824026575072108616),(540,309520677302469799986300674090),(547,139103053766856),(548,121510733349021),(550,2596450522303890217423131734687776),(555,1013431426757615773),(557,139103053611165),(561,1135030266232520860),(562,106389641527148872540094481),(564,240188176162233725026115518486),(567,6774894316258092907795318414196783),(568,302093037066712479041694851134),(595,4868357698597297405403004060172320),(610,74055192953587272416641230),(627,86871083065377),(628,10603716655),(632,188590712255216414636462493470978028894587287966580767),(641,316948317316753594907674402878),(642,132506655137993),(647,9664471073),(650,32644945066125572801159182),(660,8966189605742276329642),(664,4575296993366718709800),(670,1139543762806735053),(694,4908922547125590342974219367334092),(695,133606434898107),(697,1071970523452661905),(700,309520979607639614095909937181),(702,517286693199637728055689100903967705489437),(703,916112505662633731795905634391),(704,1139543212648243404),(705,166077071196059287253800149673942660128782),(707,74055672591451736891768982),(717,6774904233074746505169469876854798),(718,7545972485668694524207276902482002),(725,1053963822531436699),(726,1751965683640221782),(740,41875611074658063853750865274026279070),(758,15643415502336132104254),(764,1819525176280088672),(765,213856219643910),(766,344406467860582930799628387323256675631260),(767,26038665256),(768,222652312666118),(769,224851335921670),(770,86441553765684210439553055),(771,8486502168691920330899),(772,123709890977992),(773,21270183535849124587118027682066432032),(774,3547451),(775,503678055741797534969359088697315337003106),(776,1067464172697141387),(777,3481873),(778,3547409),(779,3449113),(780,3514649),(781,79172421296209),(782,1139543759249694874),(783,460566287278121721167358451741),(784,76473450484240945608360112),(785,3547421),(786,3383583),(790,21270122678712561413228127608214077457),(791,10589007626139714961470),(792,26374209576),(793,26642645032),(794,216059672625224),(795,1819519678050779222),(796,8523395679932774760598),(799,39216972464638635146480076287477153930),(800,3383599),(802,3481903),(804,3547439),(806,513438948245438482),(808,109412398870107956040917039),(809,911162558709718156508953706535),(810,1941664),(811,16174547101),(813,138554774405307),(815,15938563407515484930110),(816,16443400371),(817,218258695880776),(818,3099395317538511470598),(819,3318087),(820,222656742391880),(821,94905289007684416478355482),(822,2474718920435988054436622388027423),(823,224306009833544),(824,2596450522303779392819309930954790),(825,264946977058585753522872246294),(827,309517654397566396361548759069),(829,3383631),(831,284757342233196325944452268046),(832,3481935),(833,3514703),(835,3187027),(836,1040453574143393927),(837,3383639),(838,139104463233212),(839,58491143491831240866600528985042124832),(840,2892123),(841,2842911),(843,3514715),(848,69290938346567771454956415572857290778),(850,76473561110659443088392348),(851,316941969755165780562046828561),(853,139104127246514),(854,12550791328),(855,3449191),(856,3481959),(858,3383659),(859,8966117539351138852999),(860,41875550224947326936498483198006788234),(863,134704335896755),(864,37783285731457754703839264),(866,37783101309053563100954672),(867,3481969),(868,174244844984005877875518829769871998828575),(869,134156727894203),(871,3383667),(872,3416435),(873,2596450522304591288276824347000894),(878,103365838373009),(879,4908892835657731691631724427624587),(880,126457998590099),(881,69823509818040105039192202),(882,133606435250378),(883,2842959),(884,94905288935628472513347613),(886,3416445),(887,122059818131659),(890,2535566148944674663267414774521870),(891,8191201148272062488715),(892,15348267597156779278398),(893,15495841549746455691326),(894,8892402621749313249456),(895,2596450522303779392810512764026894),(896,539798683541831705747122258066),(897,14161502355),(901,85771571437601),(912,1090000867967975594),(924,102266259619903),(927,47524241676198501125843350148574609434),(936,990912328639307915),(937,842270998262947987),(938,999887088878043283),(939,599230082440861446846909923463),(940,9335142488417951441051),(941,8191349782456284315798),(959,8855364976073895190575),(988,9298194954321929101383),(999,1094495120471548102),(1000,14832836817),(1001,16980467899),(1002,91276186993368266130579473),(1003,2941215),(1004,123159866671313),(1006,2892063),(1007,21269615559049534883933341935430975502),(1008,15237587132714521968702),(1009,11622025294267449851966),(1010,2596450522303890217423132271558688),(1011,2596450522303890217420932711432224),(1012,3383611),(1013,8855473062466563088465),(1014,8966117539901095993546),(1015,76472860111866094232944800),(1016,71939277598836844201033870),(1017,309520677302469803284835729470),(1018,1020101281576472751698908282897),(1019,3547423),(1020,3023151),(1021,133603280773290),(1022,8855419025868775497821),(1023,15790989454925808517182),(1024,15906332826),(1025,138554707361915),(1026,12987016787982040104977),(1027,128657491705979),(1028,999917325514956942),(1029,15436791927),(1030,10551947470165694996494),(1031,102816283893914),(1032,91277847263391892245962766),(1033,118208171557006),(1034,999917328803635350),(1035,8523395679932774670486),(1036,91579599102934788543299598),(1037,16980541611),(1038,123705729663118),(1039,123159866671303),(1040,1013430323420307610),(1041,1089998115900219527),(1042,3514721),(1043,8892344075504450085024),(1044,1906744597028558015456429025345550),(1045,86745150360733360006496288),(1046,138553096355963),(1047,1906774311216278323433512003518490),(1048,3416379),(1049,2580767),(1050,316950432973840415854866948125),(1051,999919524538212499),(1052,378344154973241384),(1053,1139534415280070816),(1054,139103322218696),(1055,15906341024),(1056,139102986404000),(1057,16980344992),(1058,1139531116141191322),(1059,8043744272225300602907),(1060,16443482301),(1061,134706416681148),(1062,1040455773166624934),(1063,1135024764445753439),(1064,986375739971616902),(1065,8707709976289287037067),(1066,427435199235745395607921393442762208542779),(1067,3449175),(1068,2810143),(1069,292180448849430021604422967310),(1070,111225787599529898527817745),(1071,16979976352),(1072,16443654361),(1073,8154424767462272884882),(1074,3514655),(1075,12765709898993713274909),(1076,213310893555784),(1077,16979984544),(1078,963849491604750369),(1079,8191340775807120490643),(1080,102815008776326),(1081,626465670110198494160244326538),(1082,14899863727),(1083,4868357704340728088760818071994400),(1084,12656126863816150839307796451330885850863292016849645701029935),(1085,15503990991),(1086,986406526632845459),(1087,139104462799025),(1088,1085498367583576206),(1089,8855148803289835233310),(1090,2892111),(1091,8377184876975509628665567055044622),(1092,3416411),(1093,71939609662749818444439694),(1094,2744607),(1095,10588854480660022738958),(1096,15033442429),(1097,16107962497),(1098,83022926962826),(1099,16174776480),(1100,16980517024),(1101,963865988372881454),(1102,711647911263723535),(1104,14631026783),(1105,13825720415),(1106,14362591327),(1107,1085498367919571120),(1108,133056343752823),(1109,8892402621749917253808),(1110,1135030266030686301),(1111,130857655943357),(1112,2596457949944716284063034502529072),(1113,64987400504012844940984455),(1114,4706061311074321844431722932387976),(1115,968391031765778567),(1116,76472638611294281631244428),(1117,16040878255),(1118,15503966383),(1119,8191340745017036750987),(1120,87421308977286),(1121,330784038566516350808587468363358592794650),(1122,589328980125787104889837568134),(1123,139100771664026),(1124,102266259202091),(1125,139102986543292),(1126,3121467),(1127,932333094467453063),(1128,8781708649254402351243),(1130,7969930299079226622057),(1131,1035925782508257414),(1132,8264789916147932979215),(1133,3481963),(1134,32644945066126123295170586),(1135,130854568714382),(1136,124826313759663920238805051),(1137,109411771653779054783848495),(1138,3416427),(1139,139104597278907),(1140,1103514963975757970),(1141,139102986403949),(1142,2535581007247054731934273276076046),(1143,856691383371008017142481829967),(1144,932332543839166602),(1145,65591900464948588764602508),(1146,940873120095352196768440483900),(1147,1013428127551529110),(1148,13577366650333239574576),(1149,68010157995616555272192150),(1150,1013431426891849928),(1151,999917328870465671),(1152,7600770183740147687454),(1153,8191291231262544814215),(1154,8892402629997126877384),(1155,123709622509772),(1156,968389382498336903),(1157,10066747431),(1158,8302034750497766293654),(1159,569519521608697314683253260488),(1160,73148498426724169733521542),(1161,14362984543),(1162,123709555318943),(1163,68010268680587349425651862),(1164,932333094467453067),(1165,132506252378321),(1166,1135028616763613340),(1167,8191075032089131884683),(1168,1089973375546343570),(1169,14899470431),(1170,1013431976446238880),(1171,1013431976312021152),(1172,133603213492374),(1173,8855274904080005603375),(1174,12550750362),(1175,1013431976714641568),(1176,12323321336185217474634),(1177,139104597156028),(1178,123705729695894),(1179,133605831188693),(1180,1139544861244612796),(1181,8892262959026124079151),(1182,86745150360733360006561824),(1183,16979845265),(1184,1094495120403939478),(1185,10551929457416452956186),(1186,133605831098555),(1187,999917328870269063),(1188,2596450522303779527950940601040922),(1189,34155069322977379661070353),(1190,27506161805062804009533446),(1191,133605831123122),(1192,70730351792736862400528588),(1193,279798327893830694733579763729),(1194,73752592532275843088703636),(1195,195616893917576365164294520846),(1196,13356005721448725102666),(1197,10551947470165694996502),(1198,104576031414278396255133725),(1199,302089711967283698051882541098),(1200,132507057684680),(1201,8892402627797231239344),(1202,8043708236831480209423),(1203,15503966415),(1204,86441664356061815668711446),(1205,7674746351356409421964),(1206,1040449725517127830),(1207,14228717645),(1208,13577312604388663763017),(1209,986376289995956366),(1210,6125881977415719326687508350492710),(1211,21270183535852146901667062054234882077),(1212,133602676392070),(1213,16175128798),(1214,15772401871),(1215,106693422495026326609846294),(1216,999917878962176135),(1217,1013431976714764369),(1218,86744928986292026671185946),(1219,69521425955105635693084872),(1220,1427401517451525362806272257967024104611766289),(1222,16175161566),(1223,1067476821644869837),(1224,15772475614),(1225,8855509139100660203718),(1226,6368978705258333407274873697722399),(1227,198094285153421644000561152017),(1228,3858483572813645595353783130469797278591082522),(1229,123709890822301),(1230,1135040711928479954),(1231,139103993299101),(1232,2596388618048038926270742678208526),(1233,8191340776356742578378),(1234,1035947225669755014),(1235,104576031423286146071388186),(1236,8892393622248116322504),(1237,27203708975719459695181830),(1238,71939794188743398680805580),(1239,443221224191930836969710903322),(1240,3189303323845227978463814813855142347509456928),(1241,11812470941),(1242,132506923573467),(1243,4503205017412707021638867528794246),(1244,1040450275608510671),(1245,1076448282543308939),(1246,86441110967250403264249873),(1247,9298253519816434213095),(1248,139104060407995),(1249,12802616914984861155390),(1250,104576695564619044209549341),(1251,999917325514956827),(1252,103366643802259),(1253,76170628670473784838586524),(1254,134156726722611),(1255,549711270762782792877912211591),(1256,73450951463264434129682638),(1257,14429642890),(1258,2676369842749191530955164320352798599383605270),(1259,8523395679932775022793),(1260,2596450522303779392810512764059670),(1261,16175055055),(1262,138548934877277),(1263,129660762420795607546544142),(1264,1139540463130976456),(1265,999917878962077719),(1266,138554774405298),(1267,8191075032088662122631),(1268,569519521534910338388884832456),(1269,10551929457416385806353),(1270,37783101318056363772248104),(1271,12550799520),(1272,16174768288),(1273,15772426447),(1274,1080949679992872993),(1275,329429556983299305219412325814804339228698),(1276,109412288198651263398502474),(1277,1139543762471190745),(1279,999917878961135687),(1280,8929206035155875651785),(1281,1085494518957662409),(1282,132503768924305),(1283,1085498367919333552),(1284,100953792403979022101127215),(1285,1085498367919390909),(1286,1139544311555875029),(1287,18777313066954026511164838425565323286),(1288,21270183535851542438757256940415844384),(1289,119857236893723),(1290,12323339323644752551950),(1291,1080994767956623526),(1292,134156727763131),(1293,981870484633411611),(1294,8523395679932774531207),(1295,8191327264457543041159),(1296,968390481809039495),(1297,21269615559050743809752956564605714454),(1298,8892344075504718610592),(1299,1085495067505197165),(1300,5801308935653081399160779732934670),(1301,2596450522303779505416996189888526),(1302,15772115098),(1303,8929224050653896777929),(1304,73148535482366097423524041),(1305,8265123242997524987979),(1306,15973703839),(1307,4908892834447809554164738505719951),(1308,1040453574210543751),(1309,708149458509492037554547318816),(1310,139104463184059),(1311,94904624722236330264051738),(1312,1049460773398061206),(1313,102815478497427),(1314,8855491124152126521518),(1315,8117414166479666126996),(1316,133603280773274),(1317,139104597450940),(1318,7018015808646214971198820642381839),(1319,1044962122311327951),(1320,139104597401788),(1321,139100771729578),(1322,8265136760399987286172),(1323,871585955739504100249296371744),(1324,2596440611529836535731724501770269),(1325,1094496769738989715),(1326,8966153550553152667782),(1327,8966117537701803770003),(1328,103365905473693),(1329,104877783118695159373676558),(1330,34156139369260888915304480),(1331,1089990971155439762),(1332,1040449725315375251),(1333,8855509139100660342982),(1334,16309379259),(1335,15973671119),(1336,2596428235151942711924780267995153),(1337,846786654426053264943509856278),(1338,12987016787981905813536),(1339,999887088878067859),(1340,124826092304153396034224154),(1341,591806371546135859858295660754),(1342,2596450522303779392825907806027802),(1343,139104597016753),(1344,104575551798932480008347677),(1345,94018647244934),(1346,940873120095352194018654511133),(1347,14020088508102268911676),(1348,133056611958907),(1349,2596450515956808276490345509003290),(1350,133605831155925),(1351,1094498968829264072),(1352,1085498363825438862),(1353,999920078253801619),(1354,711654509138894875),(1355,837756402579759239),(1357,2332717292293872877564855278870554),(1358,94909975052723711884099631),(1359,86441553689108172293513230),(1360,1949791),(1361,309519165923766777377276010522),(1362,7933036814230610911367),(1363,8781618567368733237383),(1364,16174932063),(1365,8191327264457341853834),(1366,986406530055225478),(1367,132506990723247),(1368,927828394320977935),(1369,8523382168583801094294),(1370,100949106390486919353589774),(1371,15034138713),(1372,599230082440861471039386992786),(1373,9298212923638247186507),(1374,8855491124151052517471),(1375,69521425950599287017750671),(1376,73148498426724169733521551),(1377,69521425950599287017750662),(1378,16175194339),(1379,356560887453527249912991178784),(1380,1094498968963571890),(1381,70730351788228314701971594),(1382,986391685037899935),(1383,111225898279992691517685777),(1384,21270122678712561413228135854618435606),(1385,34155733468823776722681870),(1386,1058469622188712090),(1387,7600896314770914394139),(1388,4868238866329340970683740094455835),(1389,871548477895258300936769241117),(1390,123709286916241),(1391,963872585442344983),(1392,1071960626975596710),(1393,8818534579561804955823),(1394,129662016957052695708631072),(1395,123154966257695),(1396,133055739748507),(1397,139102516641963),(1398,139104463192252),(1399,225322920576877649162462814222),(1400,1139540462124204220),(1401,225322920576877649162462814225),(1402,128648968003659),(1403,15643401989337891192891),(1404,139104396034223),(1405,1080977169931051089),(1407,127008492806311),(1408,132506923614384),(1409,8191322758109472088199),(1410,968376734893326470),(1411,601703846640862854327546560650),(1412,12617867424),(1413,1085497266528649392),(1414,70730462473201304657838284),(1415,871572052649856674244758044704),(1416,103365905473681),(1417,7490215850328657715346),(1418,8892344075504718643412),(1419,856691383371008017142481805338),(1420,16108036313),(1421,13355929156955920621615),(1422,16913440985),(1423,139104060145757),(1424,16913268865),(1425,72543260834744847966658703),(1426,133603280773259),(1427,16175055023),(1428,16308985995),(1429,15772401839),(1430,9298086833846011830353),(1431,12617777297),(1432,871548477452536443167740387360),(1433,1013431426891849943),(1434,15772377295),(1435,7600761199081552486428),(1436,130307631866031),(1437,1080994767956623399),(1439,132503836164271),(1440,6936696433977169379421),(1441,1135040712935194811),(1442,122602056794201),(1443,871547570758171732196060299281),(1445,389318588785077787900134336736252750200863),(1446,7896044218846057586715),(1447,2474686722508953642401609564733454),(1448,8302034753247350784207),(1449,104575662488404121520398365),(1450,111225898279994891748900881),(1451,1053959968803962939),(1452,2596440612436604687422289755766813),(1454,111225787599529898594918417),(1455,9335065933273479315616),(1456,522447572763973357318227746858),(1458,2535593389066516912761321021726762),(1459,9335137999664952344752),(1460,139104597016669),(1461,86871888371745),(1462,16242098295),(1463,7140032164530623563781103084617760),(1464,21270122678718304475098231925842903057),(1465,58490453889899880895847191819340480529),(1466,708130115438087748311943741471),(1468,139100771729547),(1469,139104126632042),(1470,16980074650),(1472,9298140877039728304144),(1473,8043492070650799079567),(1476,264948488215860273458540945422),(1479,124825391341386644368777233),(1480,8043708243427744768027),(1481,86441775194167088290963478),(1482,139104462799008),(1483,129660651740331165289259022),(1484,981871590655615111),(1485,981886983952621703),(1486,32247190047926653376536919679098538629195280670736),(1488,128655344123947),(1489,1035941177416278155),(1491,7140032164530180769848697385869344),(1492,8634004053787322966044),(1494,1135039063197180016),(1495,8523238027004023627914),(1499,104576031436796394391986205),(1501,16980525297),(1503,130870721258093209138315290),(1504,2292137614178804031868677413642257),(1505,2292177231887023090322098805252113),(1506,389321911449349729848248505538186523828256),(1507,389317258583422336307220360116642202902560),(1508,389319253399075680964821144269428435173423),(1509,6774904233076591247136333270474799),(1511,15704998011),(1512,1053944577990287390),(1513,15705260155),(1514,589408939551916238715074419685468548579342),(1515,94909974836517942407815215),(1519,7600896314764337471503),(1520,8855491099955487432747),(1521,708125581043836901280765419537),(1522,3189303323845227978463814813855134099427287054),(1523,138554706452539),(1524,138554706968699),(1525,389321912098456166039944315645541749219360),(1526,12550668433),(1527,5801308944721869797232466093924368),(1528,9335137991417474285744),(1529,5801363423756554586020167551287327),(1530,86446239810705904330080287),(1531,12617769105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305694,get4 s1305694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac2d283b90f9d 0x1a6e1ca89e50b22 0xa942758a8d07f9 0x1e0611d83e907c6) (w 0xe542e4855b0d36 0x13a424b85f109e2 0x1692196c1e9065a 0xef44a844c5898a)) (q (w 0xcb2278c5a50522 0xcb610f818302da 0x1e4c1ca84c50705 0x5b44bd898d0992) (w 0x16d41a287e68f63 0x1d8c3ba878f156e 0x17223edc4970f2a 0x268c1fe45c9892e))) (q (q (w 0xf8c00582a50096 0x8ec344894107d2 0x16342c884c9045e 0x1f6c1ca85c909e2) (w 0x5b424b832d0f62 0xcb610f818309d2 0x19c1a8820d11d9 0x1f3c19484188b93)) (q (w 0x26741ca8a8d126e 0xe542f889670992 0x5b4196879312fa 0x26343c74329843e) (w 0x1a7458b8a750f1a 0x181431386251112 0x1d8c3ba8105084e 0xcb641687870f2a)))) (q (q (q (w 0x1fdc4d8895b1791 0x1ec645683d30d52 0x15c0f38287029d 0x125c3d847cf84e6) (w 0x3c451147b189d2 0x108c14383bf028e 0x9cc02b87cf03ce 0x235c00580cd0f62)) (q (w 0x2fca3e7c4e903d2 0x1fdc0f98bef041a 0x1e0c25286a90c92 0x1f6e2748ab115f6) (w 0x45c5f28a4d1791 0xf4c354869d0fee 0x13a424b88ad0f62 0x66402d47b1905a))) (q (q (w 0x8c1f383eb0fb6 0x2e6c072823f0346 0x147428c82730f9e 0x151c0b6849713ca) (w 0x2e9c3d0405b8192 0x189444fc69d0f9f 0x3c40cc8ab102b6 0x53e274814d029e)) (q (w 0x53c22f831305cd 0x9cc24b80570396 0x794179852685cf 0x221a0ebc1d700be) (w 0x2bec3c1869d07fa 0x6641e9828d1562 0x53c0a3842308be 0x9cc173813303ae))))) (q (q (q (q (w 0x1ec402d858b0476 0xdec1cc838f0192 0x17c44c88547092e 0xca40b6821f065a) (w 0x26843c1405b8306 0x2f22099cab115f6 0x1aa43fb89b1173a 0x28c02c88ad07a6)) (q (w 0xdbc099809b0436 0x5c1f583fd0522 0xfa41f18295054e 0x164411d8ac3157e) (w 0x151c4c8805b098a 0xca419684e9092e 0x5b42f88183043e 0x2cb45b9870e80b3))) (q (q (w 0x189434e84a50d1e 0xbc430880f102b6 0x9414685750016 0xbc1ec83fd0fb2) (w 0x532012c49707d6 0xac402b828d08be 0x17c0f3402f8016 0xa9c0e882930a82)) (q (w 0x56c078802f000a 0xf9c3e786a90fee 0x6645588095004a 0x125c0f482730512) (w 0x2a72012c21d09d2 0x60c5fa86271062 0x1aa43fb8bf4805f 0x15c0a7842307a6)))) (q (q (q (w 0x9cc11f80e50016 0x3242a489e509da 0x9cc143830080b7 0x7c418e877e828f) (w 0x79c27b81b9052a 0x117c14683130a16 0x9cc2748497029e 0x1aa43248afb1562)) (q (w 0x5363e7869d0cf6 0xa4c3718a4109ed 0x51a02bc05f00ae 0x2ac40a6815b01e2) (w 0xf4c35487f709d2 0x17e139814f0846 0x17c10d819912d5 0x53c22f830d051a))) (q (q (w 0x8e411d827300ae 0x1524064805b0b16 0xe3c1cc85f1092e 0x60c10f832d005e) (w 0x15e194805902da 0x8ec06482150049 0x156c26489e50472 0xe641c7802f00ae)) (q (w 0x87c19680590be2 0x7a40b683290306 0x16941dc83e0804b 0x1e044f2859109d6) (w 0x87c19685f1092e 0x940b683290306 0xa3c5468986805f 0x9401784c9133a)))))) (q (q (q (q (q (w 0x87c194832d00b2 0x164a012c16d0306 0x194200402f8772 0x15e25284a11702) (w 0x1f143df85c90e35 0x1cd202cc7710f9a 0x1f1202dc7711726 0x29ac1f3405f88ca)) (q (w 0x51e0b6896680cb 0x13244f2414d804a 0x25f411d814d029f 0x1c9a0a6c02502da) (w 0x128438680350596 0x1d8c55b8427030a 0x60c24b87870f2a 0xa9e49d802483af))) (q (q (w 0x7c43ce820d0e1d 0x18341268153020a 0x13a45f541538c92 0x1dc40dd815285cf) (w 0xc06274805882a7 0xb400b82c907cd 0xd5c54783e6802f 0x28a196c32506b6)) (q (w 0x2c00b807700aa 0x22cc16483fc802f 0xaac45b807d07ce 0x17c410d832d002e) (w 0xc040a7822f0472 0x75c15389670992 0x5b424b897d029a 0x960128329043e)))) (q (q (q (w 0x19c38781050e11 0x2cc202ac15d02b2 0x1a743ba878f156e 0x564005862501ca) (w 0x2ca412b80f1016a 0x125c0668b4304d2 0x13b4264407d845a 0x75e494865b029b)) (q (w 0x1f44f289670991 0x8b453685f103ae 0x60c274816d004a 0x5b44c84025843e) (w 0xa9e211893c80fb 0x16d43e485a70dfd 0x2ac43b887cd0f6e 0x2b42164c18309d2))) (q (q (w 0x1edc2da87c90b4e 0x60c3b887cd0f06 0x17c42a8854f0653 0xb2c1e4432d89d2) (w 0x940b6832c86af 0x2b443ba432d819a 0x13a4210435b96da 0xee65eb87be86df)) (q (w 0xee21ecc16d12f5 0x1bfa210c6271062 0x2d344ec44ed80ce 0x15c22e4cb6d0596) (w 0x87419e895512c2 0x33407584a50186 0x126418e468f8b42 0x13ec14a868f0f06))))) (q (q (q (q (w 0xca421185491406 0x185c340869d161e 0x574314862b0c4a 0x60c274835b1562) (w 0x133454480cd043e 0xca611e8025065a 0xd6e0ae80670e35 0xca60b689db0651)) (q (w 0x1c4165842102b9 0x10860c184e90f06 0x2a242e44499819a 0xca44ed84988b93) (w 0x1c6a194c32d02da 0x189434e805f80be 0x1a3e2d387c88933 0x1efc46485a716c9))) (q (q (w 0x1f343e287b70f92 0x108442686e38ee2 0x8f419483010b92 0x13a40f4832d099a) (w 0x334012821f0306 0x1d845e387768603 0x5b44c6432989d2 0x25ec4ed8ac2865b)) (q (w 0x248411f8007017e 0x1c6c35387828843 0x2c3c211841f01e2 0x19245d081f48b93) (w 0x28c55885c90d52 0xa342ba82f503ca 0x258c1fe87d90a96 0xf9c1f583b10742)))) (q (q (q (w 0x8c00d88ff043a 0x8540028007002a 0x10840d183d90366 0x125c0f4832d0f26) (w 0x9418084e902da 0x1cd200ac183043e 0xce3b887cd0066 0x1f343d081850e35)) (q (w 0x2cd401982cb0ee2 0x1e4c1f18ac307d6 0x1c05f82231322 0xc040b68921047e) (w 0x28e0c1821f004a 0xa7c2e585a70f95 0x19d429584230fc2 0x1c8420f8be70486))) (q (q (w 0xb3c09a81070c06 0xc6c56c81b90072 0x1bb40f981f501e2 0x1a7c3248bd50cf6) (w 0x129406786a90d3a 0x4cc3c18afb0592 0xffc0c184e91562 0x277401a87348073)) (q (w 0xd60c187710f9a 0x295a099c07115a5 0xe404d82cb006a 0xe841fe8b35056a) (w 0x23fc1f383eb0762 0x1c00680230f26 0x28c0d1807d0366 0xc040b6849703d2))))))) (q (q (q (q (q (q (w 0x540c1821f004a 0x8fc05f8ab2806b 0xd402c40399242 0xe202cc4e9002a) (w 0xe6490823f0176 0x1efa032c2a900c9 0x3dc4ee807d9546 0x1dc43e687c50e6a)) (q (w 0x5401a80590596 0x28c400f8330802b 0x29ac4c982c31372 0x7e50b82a9149e) (w 0x19d422482b5053d 0x3dc07e841f0e6a 0xc7406987a101e2 0x19ec0ae860502b6))) (q (q (w 0xb3c354869d0fee 0x1c41a28133094a 0x1dc43e287830306 0x24840118910806b) (w 0x16bc56840598dc2 0x1f343e487830b4e 0xb2c38d40a38f6e 0x1f941a389dd0267)) (q (w 0x1f243c185a70fce 0x200a09ac4e90f6e 0x60c09a4185931a 0x5b4012818507b2) (w 0x79634787b6826b 0x4d60b689db0269 0x1dd403883450fbd 0x25fc52b42438f1e)))) (q (q (q (w 0x8ec13482cb04ae 0x60c27480cd13aa 0x13da14fc015026a 0x2c1578a1d1632) (w 0x9641158239038e 0x56c07882c384ae 0x129435487f70593 0x13340b68ab115f6)) (q (w 0xc0613484e90f26 0x1fdc3c180710591 0xc041658a570d52 0x133414f879304d2) (w 0x54274816d1322 0x4d40c1821f004a 0xb260b38544853f 0xa7e0b68967053d))) (q (q (w 0x28b40e488d10015 0xcb60788a2c8603 0x1fdc2f8815b0ab6 0x1c41a284a50d52) (w 0x13a40b687830f8a 0x4d414f80150306 0xb2c52b442183d2 0x17c0f287ff104a)) (q (w 0x200c0f287ff104a 0xa7c210816d12fa 0x940c184e9026a 0xbec01d866480bf) (w 0xf9c14a831f063a 0x33406780d302b6 0x60c3c180a300e2 0x2adc1f883ef07d6))))) (q (q (q (q (w 0x1a0c4ed803b892e 0xf640f287ff10ca 0x94274816d030a 0x285420f40a380be) (w 0x18ac3d081130d02 0x574211842713ba 0x1c43e68241141e 0xc45564113868a)) (q (w 0x10f421381070f42 0x1fdc34e815b07a6 0xa5418e86850cf6 0x33c06983e307ce) (w 0x1c41a28113019a 0x2adc3e287831472 0x13a40b684970f9a 0xfac00a82410306))) (q (q (w 0x5b44b380a300be 0x159c1a5829c820f 0x144c0f681eb09ca 0x44e2d784c30a5a) (w 0x4d63df85510601 0x37437f806d0226 0x1b0c3e280cd01ca 0x1abc37c88e50fc2)) (q (w 0x44e18a85af0df6 0x88c2c284c30269 0xdec37082ab11ae 0xec08983e307ce) (w 0x1be443286830da2 0x1f240f285af0ffe 0x132c3e68ab70f6e 0x125c0f480a3020e)))) (q (q (q (w 0x940c184e902da 0xfc41f783eb002a 0x175a00ac21f00be 0x1c429f815d054e) (w 0x152c06682750f06 0x1d8a012c16d0be2 0x2054578403b96ae 0x17e29f821d0aea)) (q (w 0x28e13a8793042a 0x152410a827500bd 0x94051405f8be2 0x960b685f10a92) (w 0x1efc39a80f7147d 0x92083c7711742 0x104c5cc402589d2 0x9400a41138286))) (q (q (w 0x1e82012c183043e 0x165421184db16c2 0x175c56881cd1592 0x28c29f80cd0476) (w 0x1edc3c1807104ea 0x17c42a4854b158a 0x1efc24b8ab709d2 0x26345e781e91742)) (q (w 0x27fc2ce40a382da 0xa2c35986d9036e 0x145c28982ff0c6a 0x1bec47286d10d5e) (w 0x1edc0f284c30df2 0x2f3c05187c907b2 0x170c27481e91742 0x125c55b83eb0aba)))))) (q (q (q (q (q (w 0x28e0b6898d0f7e 0xdec0ad82d71309 0x1c40788bd30f42 0x1e0c12b8ac90b2a) (w 0x17c44ed822d158a 0x1efc051826d1776 0xfbc1f88ab7131a 0x13a40b68497004a)) (q (w 0x9600a821f0306 0x1c45ef81050eed 0x28e274815d02b2 0xaec2758a0d07f9) (w 0xd209ac3e307d2 0x87c27484cf12ce 0x15201ac16d004a 0x146c1f640558932))) (q (q (w 0x175a0dbc3951592 0x175a0e6c2750a32 0xb34149853704ea 0x16544a783db07be) (w 0x9c211833d039a 0x1a7407684a1094a 0x28c31486250c2e 0x7a42ad8243036e)) (q (w 0x141c066818309d2 0x2b241ab8054836f 0x6dc4be84c90f26 0x60c27480cd0476) (w 0x5b42f88025043e 0x29420dbc035002a 0x207c1f441eb84ea 0xbdc48141ed87c6)))) (q (q (q (w 0x2aac1fe87d9051a 0x267a121c0050556 0x250415d8a97088e 0xe5456183e307d2) (w 0x14e416582dc853f 0x2aac1fe828d04ea 0x68c00280230fb6 0xa7c24b823f11ae)) (q (w 0x7a40b685f10ab6 0xa9c35f81ea854f 0x7a42ad81b7071e 0x1e4c00a816d0be2) (w 0x60c10f8025006a 0xaec29c89e0854f 0x1e4c15383e307d2 0x87c24b81e90ab6))) (q (q (w 0x540b685f1004a 0x235a153c1b7006a 0x1aa215dc23f0486 0x15425082e702a6) (w 0x175416584230932 0x201c0c184e904ee 0x54c13a86a482a7 0xe5415d82230d7e)) (q (w 0x13243c98a0d03da 0xd40db82a712fa 0x9410f849703d2 0x420a9c01502da) (w 0x21a4333868105a6 0x5742d686370c56 0x25bc43440118dfe 0xf9c2fd838f054a))))) (q (q (q (q (w 0x33406780d3026a 0xd1400580110062 0x1e0c51c8a5b00e2 0x1f1455b8bcf0f7e) (w 0x125c267899112ce 0x5b42f885770306 0x461f883ef07d6 0x9d45078539163d)) (q (w 0x7a42ad87c50f06 0xc6066816d0be2 0x99c21286630cb9 0x28fc5a9840d046a) (w 0x189c4188889132a 0x1e841bd810512b6 0x2e843df8ac90b2a 0x8ec55b8771179e))) (q (q (w 0x334018897d0992 0x13a40b6849703d2 0x223c5fa40318b86 0xf9c0388345052a) (w 0x1f1455b8783053e 0x17c424b81e90ab6 0x1afc49941b787d6 0xa841ca82bb0526)) (q (w 0x9d41f383e3141a 0x6dc4be84c9156e 0xfbc1f880110062 0x125c0f4815307d6) (w 0x87c0c184e902da 0x2fd2008c025002a 0x1e0c03887a104fa 0x150c1da89508063)))) (q (q (q (w 0x54e2ea85d70b46 0x111c50782a513c5 0xd1401881530846 0x2adc3c182750f7e) (w 0x60c27484970f8a 0xd44b383eb1322 0x44012801502da 0x14e442581ea8063)) (q (w 0x5b4522803584ea 0x44012801503d2 0x10dc14e41b78062 0x138c2708727034e) (w 0x2c6c386855f0596 0x239435783510696 0x1f9c3f284c3069e 0x1d8c3c686f90df6))) (q (q (w 0x1e44454878b0f1e 0x2b9432c41eb9512 0x1bfc03680fc84cf 0xdec1f180cd13b2) (w 0x19a433786db0b3a 0x1b4458d851705fe 0x1efc37c84c311ca 0xf6c45a406d9742)) (q (w 0x9c422841d07be 0x3344ec80ed01e2 0x168a013c7ff0c32 0x1754076c8610386) (w 0x9e0f2802704ea 0xf2413b81990291 0x3ac02a80f10186 0x108c3ff861913b2)))))))) (q (q (q (q (q (q (q (w 0x2da202ac1830fca 0x15406680ed04ea 0x1f9419e8423004e 0x25f454481eb0fce) (w 0x79418a818302da 0x25f403640278a0e 0x1dc43db87c90b76 0xfac1f783f1156e)) (q (w 0xc40db81e5004e 0x5b424b81e90022 0x170c10f818309d2 0x7b2008c025002a) (w 0x1dd40d8800b0e06 0x56c06680711252 0x128435487f702b2 0x76457589c10846))) (q (q (w 0x124078816d092e 0x9b43fd822d04ae 0xc6536855a804f 0x2adc52d8a390015) (w 0x7a4018802707d6 0x5b42f88183092e 0x1fec11682570092 0x44c005402784da)) (q (w 0x1b8402ac9c10512 0x13244a281d903a6 0x124013897d0aaa 0x17c411687fb04ae) (w 0x87c274816d03d2 0x54008826d004a 0x3b43ad85d4804b 0x8ec3ac8793004f)))) (q (q (q (w 0x150c0ec8255118e 0x940b6826d15da 0x1d3410f80150022 0x56264865a8023) (w 0x2f402a40258ade 0x251412b81d303b2 0x9b41168b290ff6 0x19c42608b3a80ab)) (q (w 0x1cfa036c1bb0872 0x1d92061c4e9169a 0x3dc05640eb81f2 0x1dc438d87350f42) (w 0x1f8c1dc40ad8f9a 0x20c433540fd89d2 0x2dc438d41138c4e 0x29c20a4c7c513ba))) (q (q (w 0x256c3944159841a 0x29b426441b792d2 0x1a745b741c38cb6 0x20640f841eb8fc2) (w 0x9f65c7869c843f 0xa7638d8b550f89 0x99a14fc20d043d 0x125c4568a9d156e)) (q (w 0x1c74374870484cf 0xa9603589650e12 0xa9e596843d166d 0x1f8434e870b16dd) (w 0x1cc216ec9db05a7 0x1f9a17bc70506a2 0x1d8217dcafb0a1e 0x1f1a17fc76308de))))) (q (q (q (q (w 0xbda180c71d02b2 0x2d721a5c7e7087a 0x1c6c3e287bf0d8e 0xd3e25287cd0d46) (w 0x1dc21a5c34b0fc9 0x1c721abc34b0b6a 0xd2e1a587e70802 0x1cc45f43c997d2)) (q (w 0xfb606f89e687bf 0xf1a200c0791011 0x107e3f289f508e2 0x5b40c88a770015) (w 0x9cc0a544218022 0xfe0858173007e 0xd3a21bc19114ee 0xa241df821d0a1e))) (q (q (w 0x233c405899104e6 0x64421b842101be 0x125c55b801102da 0x21b45e5877c877f) (w 0xbfc12687cf0376 0x1f84340860d0d3a 0x10e641685ed0cbe 0x1d843b5818d0de9)) (q (w 0xa43b987090eca 0x233c4c6897b0872 0x18c0b8810f01e2 0x5d400d823f0446) (w 0x10dc21080df0322 0xbea21cc01102da 0x2adc1df843903fa 0x43c41688cf092e)))) (q (q (q (w 0x10dc21080df02e2 0xefe008816d0322 0x117c1398a470511 0xe3c1fe80c9051a) (w 0x125c1df83e7128e 0x740b8810f14ee 0x10840c880df02ea 0x43e0b68011086e)) (q (w 0x5b44c683d9029d 0x51c57d834e829f 0x43c385816d1322 0xd5a1a7c497156e) (w 0xd3c40587cd03fa 0x38c11d8ab7029e 0x43c3858011092e 0x1f0433b872e829f))) (q (q (w 0x13bc01743bf8ed6 0x8fa017c3e903da 0xf64210c1b312f2 0x108221bc14f03d2) (w 0x235a210c1e9069e 0xe6452d823f005e 0x10dc210800b045e 0x53c0b6849703d2)) (q (w 0x263413882dc8843 0x5dc02588c4886f 0x19ec17f80870a96 0x1c8c21e84a10d3a) (w 0x202c21b80290ee6 0x4424b8ab707b2 0x10840a7810f0e16 0x238c392443782da)))))) (q (q (q (q (q (w 0x1e1221cc7290e5e 0x2a143e087a311c6 0x1bb434e86b50872 0x276c262443d8d3e) (w 0x26342648383072a 0xd543ec83e6888f 0x10f41c7852b0aea 0x8543858ac30f9e)) (q (w 0x2efa1aac497115a 0x128c1df86a90376 0x229c19e80f10a56 0x21c2a583351026) (w 0x9c4143870b06aa 0x85400880c1131a 0x53c0f488d70446 0x10dc1ec8447115a))) (q (q (w 0x43c24b816d0842 0x4844a043358ee2 0x204c024885286ab 0x1f3c21e852b046e) (w 0x1dc40a38355115a 0x125c4c8834f04e2 0x43c385801102da 0x10840a78287050a)) (q (w 0xd5c3e64147866a 0x1c2c24b8ab71016 0x14ac542873486af 0xb3c3e681cb0a4e) (w 0x19ec37682a50636 0x1aa434e869f0c1a 0x1e0c56187cf0b16 0x88c385897d15f6)))) (q (q (q (w 0x20b43b8802906ae 0x1f120e5c497115a 0x1f63e6873500fa 0x2914043881301e2) (w 0xd5c1aa88ad0396 0x6cc11f87710052 0x53c2108335028e 0x440b6849703d2)) (q (w 0x162c27b4147821e 0xabc3448b19029f 0x8fc1ec834f1472 0x51c06f816d0362) (w 0x22145b741b38022 0x202c0f5802905fe 0x1f64513843c8397 0xfa41f5838f0316))) (q (q (w 0x4c43e7818f07ce 0x72c2238215115a 0x125c4c6827113b6 0x7ae00380050e16) (w 0x1adc0f68a7b1519 0x2d4c3d04215872a 0xfa408b837b0e6a 0x4c43e7818f0d3a)) (q (w 0x125c4be85f1042a 0x37c00380050e16 0x2424278418f8ee2 0x2912152c3950706) (w 0xa9409881770116 0xa41ab818f0992 0x37c0d981eb0ee2 0xa1c0a38005000e))))) (q (q (q (q (w 0x43c008816d03d2 0x63e1ec834e828f 0x10c0498a690015 0x1c58386888367) (w 0x5c40ba80430366 0x5b40f4818f01c6 0x63e0a3810f0022 0x1c2c0e5c9db0395)) (q (w 0x4c20f5c98d04e2 0x5c40ba82a58086 0x43c0f580e3088e 0x440a3818f0c0e) (w 0x251a0f5c1e902da 0x10c098800b072a 0xd5c071817102ea 0x181c0f587710052))) (q (q (w 0x7a40878147031e 0x2a087c01102da 0x6541f68a77123e 0xf7c41b800a828f) (w 0x7ae0ca818f87da 0xf1a19ac54f137d 0x20b4133841f10f2 0x7f424b8ab7115a)) (q (w 0x2042d282910a8a 0x1d5405e81750b22 0x74400580d9045e 0x7ac0ca83ed03d2) (w 0x5b4008810f028e 0xb20e8c3d9066a 0xb605080a5058a 0x1cc0b980410436)))) (q (q (q (w 0x6541f681d10083 0x2860b68011021e 0xe6452d802f0211 0x2840718401045e) (w 0x43c0ca816d092e 0x104005402f8022 0xfb401786070083 0x5b40f4810f032a)) (q (w 0x15f43d0402f8022 0x1dc43e687350f92 0x2adc5b683c88143 0x68c01c410f892e) (w 0x1ac354864903e6 0x1c6c3c18b0f041a 0x5b44b387c513ba 0x7f41ec810f01c6))) (q (q (w 0x4401781790322 0x45c37680a08073 0x1aa434e869f0c1a 0x74624b88ad0942) (w 0x2a041548117113d 0x1e841f183e706f6 0x7441f587350ee2 0x43c0718039115a)) (q (w 0x7f40b6849707b2 0xbc0bc80110322 0x2fa40b681ca8073 0x2fa40b682dc821f) (w 0x794008819103fa 0x7940a4802f0072 0x5e40c881fd0072 0xe60178be90022))))))) (q (q (q (q (q (q (w 0x38c0b881b302e9 0x29dc01f800a8293 0x1c2c0fe83c8807f 0x2adc5b683d9007e) (w 0x125c0f488230292 0xe4017801102da 0x74601c86568397 0x74438581cb021d)) (q (w 0x2b040ba410f805e 0xbea0e8c0e30c0e 0xd5c01f80df119e 0x2adc08787710052) (w 0xe40e581e503a2 0x440b6849703d2 0x2a01cc02f17d2 0xb4039810f8c0e))) (q (q (w 0x281411083d903c2 0xe40ca83ed03d2 0x107a0e5c16d0022 0x4740ba88ad0102) (w 0x6545f480d90eaa 0xe40e5814703fa 0x125c55b816d0022 0xfb4020802f16da)) (q (w 0x5b40088039032a 0x1e0c1b3832a8083 0xfa41f1829507d6 0x22b40e880bd14d2) (w 0x5c40ba887d00c6 0x51c02080e30802 0xbc01c81950396 0x440b6849703d2)))) (q (q (q (w 0xe60358782805f 0xc242d540418e36 0x36624486b68103 0x91a08ec54f0a51) (w 0xa412441478052 0x91e014824c8397 0xa02122c0290489 0xa437442498052)) (q (w 0x99e0148810849b 0x28fa140c46b1245 0x11ec55a42a98052 0xbee2368b52858b) (w 0x257a081c4790205 0xa42bc432b8b7a 0xd3e01488e0866b 0x10021aac46d168d))) (q (q (w 0x16d454243578922 0x246274809086cf 0x23b2026c3b10099 0xa451443bf8052) (w 0xf26014882e878f 0x26521efc47b16e9 0x170433644018b7a 0x10860be8bc2883f)) (q (w 0x288a21bcad91105 0x11d42cd443d88e6 0x11be0148a7c8893 0x192070c46d01c1) (w 0xa42be4065891e 0xa8e14782a288db 0x160a238c47f0c59 0x12440e844738b72))))) (q (q (q (q (w 0x11d6014885483a3 0x35a00fc48f003d 0x11dc4d340d78052 0xf7e13f83de88f3) (w 0x22c2200c0290801 0x14151447b8be6 0xd7e2d8835e8547 0x2622055c2790155)) (q (w 0xd1c18d427988ee 0x129415384a088ef 0x11fe02386de854f 0x28221b8c28f06e1) (w 0xa9c24cc69d0cf6 0x6440bc83d913b6 0x125c0b68ab7032a 0x30416e42a78022))) (q (q (w 0x6540c883d903ca 0xa9c0088b43030a 0xbc4f8802f02da 0x5c451b8174854f) (w 0x5840eb42dd8622 0xa142f8856f04ae 0xd4425343d9845a 0x35c3dd44c58e36)) (q (w 0x129a06bc78f0f66 0xc0438d87c5041a 0x2bec2ad84f709fa 0x22b4005808b003a) (w 0xc060f484cd092e 0x13dc1cf828f0a15 0x22c00e855b1596 0x5dc02283010016)))) (q (q (q (w 0x96411582390476 0x6540c8817904ae 0xf642668ab7050a 0x125c008802f054e) (w 0x5de0b685f103d2 0x1f34262820d0e35 0xc0406b87c28603 0x2adc5b688030696)) (q (w 0x1b3c08b868b092e 0x11e43df40d78d3a 0x45c06b896713ee 0x22b402b869d0f42) (w 0x200c1a580f10246 0x35e24b8ab716da 0x6540c8817902ee 0x4401782a707b2))) (q (q (w 0x25f4504417782da 0x22b4250869d0cf6 0x5dc4c88a2d0246 0x2adc0ca819102f2) (w 0x125c0b68011005e 0x1e4c53987ca82ef 0x1bdc345825d10ee 0x15c460869d0f42)) (q (w 0x5c400c80cd156e 0x125c4568b6d02e6 0x5c403988c080af 0xfb443883ed02e6) (w 0x3842e587ca8603 0x9743c987a10a56 0x11c37b86ed0e42 0x1284460869f039e)))))) (q (q (q (q (q (w 0x5c400c80cd156e 0x125c456830502e6 0x6423f800a81c3 0x48c0b981710eaa) (w 0x1c2c06b8056839f 0x52c0ee828880af 0x35e086826b14ee 0x5dc0e782a700ae)) (q (w 0xc040b68011005e 0x5dc017801102da 0x158446a829280af 0x724390852b0a76) (w 0x4c00e8999059e 0x5d457d83750f8a 0x19ec08b86c70782 0xe8c06380df119e))) (q (q (w 0x46c438869d0d46 0x118c07084a101e2 0xa9c06b870b115a 0x168424b8ab707ee) (w 0x440bb81cf060a 0x15e017805702da 0xba063c26917ed 0x5b40bb80570602)) (q (w 0x2c243fd40578022 0x5dc02b826901c3 0x1d5c5824057805e 0x5de07181630246) (w 0xb0c005808b0ab5 0x17c412b80450456 0x11640980e304b2 0x1ae2161c1e9099a)))) (q (q (q (w 0x5dc0b3823f04a2 0xb0c091811f0236 0x6540c880e3092e 0x28b20b3c285050e) (w 0x79416983050246 0x3040b3899112fa 0x440b68191032a 0x59e02b82a7005e)) (q (w 0xb720bbc01d1571 0x38c017816d02ce 0x95a0b3c01100ae 0x9a45948025175e) (w 0x38c0b3822d1252 0x96008802f00ae 0x1cc2017c26d10fd 0x1f0c3ce878f1536))) (q (q (w 0xd441c54057958e 0x1f943f387fd05ee 0x14fc51e840900ae 0x764566825901e2) (w 0x2bb455b8b6d0a56 0x125c0bc8191032a 0x15e012826d0022 0x9b402b802f0511)) (q (w 0x3ec5454057804a 0x9460fe87e482cf 0x1efc58d84c30f91 0x175c3b887eb0a56) (w 0x108c4728afb12ce 0x7f43f286f90fce 0x15c012816d1512 0x2adc0ca817916da))))) (q (q (q (q (w 0xd414284970022 0x19ec3fa42a7804a 0x1a32161c2ff0ec2 0xa9e01282a7050a) (w 0x7f43f284231085 0x2adc5b68a8905bb 0x9dc5ca42f7892e 0x9417b80530e16)) (q (w 0x9401a82a700ae 0xe7428e814c80af 0x584091811b047e 0x9b411687fb04ae) (w 0x1f14106829c82c3 0x1b1c2eb852b0e36 0xa412885ed0846 0x2adc4058bcf0ee2))) (q (q (w 0x83413342a7892e 0x10438d87c50f7e 0x2f3c3f342f78ee2 0x1aa432482f685ff) (w 0x259c57d84a50603 0x5e414282a706eb 0x5b42f88161032a 0x4455b802500ae)) (q (w 0xb0c38442a7892e 0x1ffc3418a088587 0xb0c5e780291016 0x6540bc897b13b6) (w 0x15c0b685f102c2 0x125c0088ab7004a 0x126425242a7854e 0x25f44c682c395f6)))) (q (q (q (w 0x125c55b82a71322 0x440b6819502f2 0x38613680e0854f 0xa9c070880b05b9) (w 0x3845e7802500ae 0xdd40128057054e 0x9402b82a701c2 0x8ec46742dd82da)) (q (w 0x42c1ce83758016 0x13242ad86070296 0x2bec180849c8717 0x22e4211838b12ce) (w 0x9dc14481dd1086 0x125c55b82dd0e16 0x15c15380e10be2 0x7a40b68011004a))) (q (q (w 0xb762b5828880af 0x94153889900ad 0x15e01282a700a6 0x267c21184990939) (w 0x25f457d82c30e16 0x15c4c68ab71322 0x14c24b816d004a 0x1d6a02bc025054e)) (q (w 0x1754189804515d2 0x38c0768aed099a 0x90c2ad404584da 0x48c08d800b0362) (w 0x1fec12b804915d6 0x17c4022822d1252 0x1752022c0e304da 0x944211811b850a))))))))) (q (q (q (q (q (q (q (q (w 0x38c076817903ca 0x9402b80451512 0x7a424b816d0022 0x2fc4b689b681db) (w 0x2fe11980090176 0x1924527803903e5 0x11940ac86a909fa 0x68c3e2871b041a)) (q (w 0x208c05f80c1047e 0x6540bc80e301da 0x9402b8045099a 0x7a424b816d0022) (w 0xbec34883d28073 0x18e2076c7a10852 0xf8c02c8823017e 0x38c01c83eb07ce))) (q (q (w 0x9402b8045032a 0x7a424b816d0022 0x162414286a48073 0x28340f683950576) (w 0x64407184c90ab6 0x17c40f484970022 0x9402b816d0072 0x10e423088ea80b3)) (q (w 0x25d41fe82fb051a 0x198411f81a3102e 0x45c35a82850d4a 0xa4354869d0c92) (w 0xe3c57d818b094a 0x4d44b3837b072a 0x6440bc80e300b2 0x125c0088045032a)))) (q (q (q (w 0x5b401c85f103d2 0x128a02cc02500ae 0x10a408b869d0c36 0xdec1ca87a105f6) (w 0x1cd43b887c507c6 0x11401c805907d6 0x940b6849703d2 0x6440bc805701c6)) (q (w 0xd401cc011032a 0x8545614059804a 0x273c56140bf872a 0x3b43b84159957e) (w 0x2fc0ac837b0e6a 0x26442f887d300b2 0x5b424b803912fa 0x5e402b80e3004a))) (q (q (w 0x51a01cc0110322 0x17c01c40598c1a 0x9402b801101c6 0x9b45ca403982da) (w 0x208c49f81b2817f 0x5c40ba80bf03a2 0x20fc2e940bf81c6 0x8fc098858904ee)) (q (w 0x2c4a3801b072a 0x38c0b881750086 0xe6409a86068037 0x2fc2f880e10036) (w 0x9402b803901c6 0x7a424b816d0022 0x1e5c519867e8073 0xe40b740578ef2))))) (q (q (q (q (w 0x3b601c87ac817f 0x4d638280671455 0x1f2403385af1455 0x1d3438d87cd0f26) (w 0x62e5b684e902b3 0x2db4076819d02b1 0x56605f84e902f2 0x169210ac9010e89)) (q (w 0x203a119c591087e 0x3dc1ad8adf045a 0x4d4432894301e2 0x6743a684e90ffe) (w 0x2fc0ac80ed0336 0x16c438a424382f2 0x3c410f820d0e3a 0x2ac43fd82570372))) (q (q (w 0x13245d6887b04d2 0x9c411689e5158a 0x16d43e6425189d2 0x9445368771054f) (w 0x6743a682430be2 0x5e405f815901da 0x17c453681d68487 0x1bfc43280cd0186)) (q (w 0x1c3403384e90ffe 0x1e34536876284a3 0x1e5412885b10b6a 0x2fc0bc874d0486) (w 0x3b40ce819b02b2 0x946106885c8487 0x25ec43d87c50f06 0x1efc0ae862b0d8e)))) (q (q (q (w 0x19c4c884e901aa 0x1e3c12887748587 0x26443c6897b10f6 0x1f3431586c704a3) (w 0x3340eb43019016 0xc04061815d0be2 0x1c6c4c880670586 0x90c405874d0f9a)) (q (w 0x564076819b033a 0x56605f84e902f2 0x28aa121c0bf0e99 0x1eac3d385b702f2) (w 0xc06136861c8587 0x250c07b80f10ece 0x19c38881990e56 0x16dc3ff88650586))) (q (q (w 0xe43c487ab0f4e 0x1bbc4a842c382f2 0x23a44c784b90832 0x110c092893910c2) (w 0xd6e180826d15da 0x1ffc43289430e7d 0xc04078835b0812 0x90c161819d02f2)) (q (w 0xd6e05f84e902b2 0x3dc56f84ed0e11 0x30c4a181350717 0xd6c54487ff10ca) (w 0x5e4161819b033a 0x90c0ac80bf09d2 0x250a161c159006a 0x1ffc09a88650716)))))) (q (q (q (q (q (w 0x53411f413589d2 0x110c09580b500aa 0x95c02481d91382 0x2d6136822d0ff6) (w 0x107420c822f1625 0x2f3c09a414d8b2a 0xec31780c286b7 0x17c427480b506b6)) (q (w 0x1c242e0870e86b7 0x1d842038bc08717 0xe7e39187650eda 0xe7c1d1c5c10f41) (w 0x146c0a6438b8716 0xdec1c584430832 0xa643c1438b89d2 0x215c1c583d70f6e))) (q (q (w 0x4d406a836f0c52 0x26444f980310f26 0x66c0ce835b131a 0x90c16185f101da) (w 0x56405f817903d2 0x219451d80c2826b 0x21ec17b87830c8e 0x6742f880b512f6)) (q (w 0x1d345b689910336 0x56409a880b0f5a 0x5e401c80bf09d2 0x30e06a8968817f) (w 0x6ec5f0820d0e29 0x189c41881cb026b 0xdd42ad415984ba 0x74c37b85f104aa)))) (q (q (q (w 0x7a405f86070512 0x1c8437b82f28487 0x74c0ef824312fa 0x249c0e782690512) (w 0x2072121c0bf01da 0x13d4279823d064e 0x142c12583730aaa 0x264426680d71396)) (q (w 0x3b449381cf0486 0xdcc12540d7817e 0x35c37141cf924e 0x4c40b9424383d2) (w 0x148c17683230c0e 0xbb62a881d30587 0xbb414481d50585 0x92c1b986550aa2))) (q (q (w 0xbca161c9271396 0x42c39085210aa2 0x77c0ee81d30296 0xb0c53b82730512) (w 0x2fc07689270486 0x52e0f484cb01ae 0x2252121c1e90dc5 0xbbc0b989350eaa)) (q (w 0x77c0e98721082a 0x5cc44a89348587 0x149c20a82ef0c0e 0xb0c14481d503c6) (w 0x90c17481cf125e 0x7a405f80ed0296 0x5aa0a5c4cb01ae 0x73c049828f008e))))) (q (q (q (q (w 0x24d411e8a170aaa 0x208c41b885102e6 0xfc4e5416b83d2 0x13340b58967039e) (w 0xa44a4403f9046 0x1e8416d87710702 0x90e01489c282d7 0x35c0a58991007d)) (q (w 0x31c01fc0ed017e 0x35e07d8736818f 0x1dc41c082431501 0x1f320a5c7a105b6) (w 0x2c3aa80f102d6 0xb2c0f0802d00e6 0xa0c5f483ed16da 0xfc0638bf70f26))) (q (q (w 0x7840164073817e 0x63c03987c8818f 0x225c01fc0bf007e 0x10c0494073817e) (w 0x1cd40a587cc8127 0x2fa45b686570297 0x1c843de416b8f26 0x11bc52c81bb059e)) (q (w 0x78c39980fb0866 0x1f2c3cf865703aa 0x2fa45b6816b0ede 0x97405f803f13e2) (w 0xec420d407380e6 0x10fc0b984bb008e 0x5ae005891b0242 0x12fc2ba82c70495)))) (q (q (q (w 0x20720b5c16b031f 0x5ac06f88231582 0x20dc10e828903c6 0x3b401f89f100e6) (w 0x1d4a01fc0bf03d2 0x6040c540738456 0x12ea0b5c71b0e9a 0x5aa0c5c4530776)) (q (w 0xa2410d816b807e 0x6043824243817e 0x90e13482428497 0x1cdc033817d153d) (w 0x13a43a7871d0f46 0xba60bd89688587 0xba4176c2cb0e69 0x1e4c3b8874d01aa))) (q (q (w 0x2db43ff886502d6 0xfc274824317d2 0x5ae0bd824a807f 0x24e40e80931269) (w 0x90e25d88610ba9 0x1144125c5a314fd 0xa243d682e98486 0x9d405f803f0072)) (q (w 0x74c3fd403f807e 0x1b62aa806c864f 0x1edc29686530ca1 0x1b0c0dd86710f9a) (w 0x1efc37c88e50fc2 0x1f34036804086b7 0x1efc2f6864504ce 0x9c43b887c506b6))))))) (q (q (q (q (q (q (w 0xd6e1a482c480db 0x1c6c3db80410f06 0xa9c2f686810f26 0x25f43b887c5054f) (w 0x86c0fe806d1322 0x2fc14483270412 0xd241df436f807e 0xdd63c1804106e7)) (q (w 0x1f343b887bf10f6 0x1f1438d880b1322 0xe43d6836f0436 0x2fc14483270412) (w 0xc9e05f8897007e 0x9a43b8436f8506 0xa4036438b864e 0x3f40f58a9c80db))) (q (q (w 0x9cc036839f84e2 0x9c401486f91062 0x1b619382690716 0x9a438d8273073d) (w 0xa437c8831041a 0x1f14193826904e2 0xbda036c38b00da 0x202c4b382510ff2)) (q (w 0x10cc55142518e36 0xe2e39387a1108e 0x1c40bd80f7043d 0x9443c181eb0e9a) (w 0x1c9c0dd838b12ce 0x1dc440585e90f1a 0xdd438d42518f9a 0xe7e07d8aa286eb)))) (q (q (q (w 0xeee39a87a105b6 0xeec0f5896706e9 0x1efc39a861f0e9a 0x1dc440581e904a2) (w 0x44c5a542518f9a 0x259c3a6817b01ee 0x1e34393838b03d6 0x1f343b8880b0bd2)) (q (w 0x187c0f5874c8227 0x44c3df87350776 0x1f14128820d0e36 0x1eb43b887cd04e6) (w 0x97401c81e900da 0x25aa036c32704d2 0x2532089c4bf11e6 0xb844f6824d044a))) (q (q (w 0x14bc28084ff00de 0x20c42b482c50632 0x1b1c3408567074a 0xa6419e8add0df2) (w 0x1e0c08985b515ee 0x1e4c3e687350f6e 0x1dc401482a70f5a 0x9a401c827303c2)) (q (w 0x143419380bf06de 0x1b44c8880b12fa 0xb41f6874c80df 0xcf418e806300e2) (w 0x78414c86810226 0x1edc3c1871b15ee 0x1dc43d687930f9a 0x9a401c806f041a))))) (q (q (q (q (w 0x25f419380bf06de 0x1f1403689911016 0x2a3449b84ba80db 0x78c0c7891b0992) (w 0x1b405f803f131a 0xe43d683270506 0xc6a036c06d12f6 0x8ec48c406f95ea)) (q (w 0x181c151839d0016 0x1dc20c7c4c90ab6 0x2fc036803f01c2 0x1c6c033874c83d7) (w 0x1efc1338293031e 0x110c40385ed0c8a 0x8240f4821b1086 0x1eb44938a7f0b3e))) (q (q (w 0xfc2f880e10512 0xa405f806d0072 0x104133418f83d6 0x1efc01485ed0c8a) (w 0x86c4218443100e 0x1eb40f5818f12ce 0xa2410480e10072 0x63e036803f017e)) (q (w 0x191c3d0868300dd 0xbdc38d84430692 0x86c42187830082 0x202c3d687c512ce) (w 0x38401c8289031e 0x9d405f803f00da 0x1041ad406f80da 0x1e0c3e287b70e36)))) (q (q (q (w 0x202c2f686810f26 0xa442184430746 0xa243d687710436 0x25f401880bf0072) (w 0xfc03789910be2 0x1b413a81e900da 0xfe05f806d1132 0x1eac3d380570f49)) (q (w 0x8ac00540578f12 0x2140b1808904a6 0x17fa036c1c103fe 0x21dc132820f0492) (w 0x1cd438d84c50696 0x2adc3d687cd0f8a 0x5440c88195115a 0x200c0bc8b6d007e))) (q (q (w 0x1b04213846880df 0x1d343d0838101aa 0x1f243d687930f9a 0x5e45b6806f156e) (w 0x2c03d819e80df 0x7fc12c81270232 0x2160e089c9159a 0x1f9c4ee81990c35)) (q (w 0x2143b880290fca 0xa1c55b87ad0f8a 0x1d740bc8b6d00de 0x1d745958803007e) (w 0x18c0ff406f807e 0xa1c04886ff0382 0x1d743c9874d01aa 0x65c0bc8b6d007e)))))) (q (q (q (q (q (w 0x276205fc80300de 0x1cd406a802901ee 0x63e3c987710e9a 0x5e45b68803017e) (w 0x1be03781970336 0xfc05fcb2b0eb9 0x30c398406f80de 0xa1403741eb8e92)) (q (w 0x1f344ee860a80df 0x2c9c3ae42258f5a 0x1be037822b807e 0xfc03786ad0eb9) (w 0x1efc4ee88f48493 0x1f1437587ad0f9a 0x154c29042518fc2 0x2db4265825104a7))) (q (q (w 0x7540f1825d17d2 0x155c100425183fa 0xa240ea8251035a 0x84c4d942518426) (w 0x1d74124825104cb 0x1d72128c06f007e 0xb8610982a7807e 0x2c8c1d88ae311bd)) (q (w 0x12ec25e892f07f2 0x5ec06142f7924e 0x2a1c21182f70e9a 0x1bac43282530f7e) (w 0xa40a587e10ffe 0x1f343e287710e6a 0x9cc0ea87c90f26 0x9445b684cb03c6)))) (q (q (q (w 0xfc124875d17d2 0x1bc170828904ba 0x52e01f875d117a 0x8741448b3f0eb9) (w 0x1be01f806f0296 0x17c43ae88bb0cb5 0x92659582708297 0x11944ee81990e35)) (q (w 0x1a743d687c50fca 0x2adc3b880290fc2 0x1db2128c80b02f2 0x1d320f5c78f03d6) (w 0x1e4c3b887350186 0x63a129c7ff10ca 0x924128819b032e 0x5e401f814b0eba))) (q (q (w 0x1d7445e806f1016 0x52c0fe418f807e 0xa22128c03f00de 0x84c0d6855715c2) (w 0xd1443a878285c3 0x92417bc7ad0fce 0x1bc01f814b0eba 0xc6655b880b04a2)) (q (w 0x1d2457d807f12e5 0x1e742f883cf0ab2 0x1f9c4bb86c10e62 0xc643e3878f0f52) (w 0xfc0a5875d0492 0x202c128818f00de 0xfb40634319956e 0x2dac10b8b1100fe))))) (q (q (q (q (w 0x2014099407f8e16 0xfc3ae87ad00fe 0x2adc40587e10d3a 0x52c3ae8249031e) (w 0xc64128806f007e 0x27d4165871680ff 0xc6403f87a9031a 0x11d41d883f880ff)) (q (w 0xb6c2cb84bb125e 0x98c1b385c70846 0x1dc43df87350a5a 0x1f84375818f1656) (w 0x94440586f91062 0xfc0a5875d0492 0x9943e6807f00de 0x1f140c7803f0eba))) (q (q (w 0xfc3ae818f05c2 0x1fe4c6801480df 0x1e0a037c22b00dd 0x5c41af811f11e2) (w 0x181c07180c102ea 0x12fc59987a0818f 0x219419e8a9f097a 0x1d343ff847b00ce)) (q (w 0x1c6c0c380c70122 0x1f143df8735165e 0xe43d682830f9a 0xa1c104880303ca) (w 0x28bc14940c780de 0x12fc25d8453088a 0x3240fb411f924a 0xfd40e9829300e6)))) (q (q (q (w 0x1eb4135811f07e6 0xa1c3ae8039018e 0x19e416f40c780de 0xd340de81a701e6) (w 0x7cc0ad8a9f12b2 0x1914432847b03e2 0x8341af806711ca 0x1c6c37c85ed0ffe)) (q (w 0x130c39a80910e9a 0x1efc0cd8197033a 0x1eb43e687c50f6e 0x200c0f281790f92) (w 0x1d7406389ef0072 0x1f242d787cc818f 0x2c091817681e7 0x1bdc05b8175157e))) (q (q (w 0x1c6a05bc0e30622 0x1d340ad811f8302 0x21945588a2d01e2 0x2cbc27481e50ffe) (w 0x25f41438283016e 0x12ea05bc06f018e 0x149c20a82e5120e 0xc140e981df145a)) (q (w 0x132c14387ad016e 0x2de01c806f018e 0x2afc091804d0741 0x207449a831100f2) (w 0x1bc07187ad032e 0x1d34196815a80f3 0x13a40f287ff10ca 0x5e40ce8ab101e6)))))))) (q (q (q (q (w 0x1e44f780390f5a 0x31c4be8039016e 0x83438940b78eba 0x70c05b40c78f66) (w 0xa1c142806c816f 0x434169807880db 0x5d40b88357011e 0x38c060806d0622)) (q (w 0x200c0f280b700de 0x1e607c82b280db 0x46411d82c903cd 0x1cc4968255027e) (w 0x1ce0e08289033e 0x1e0c1e9869112b9 0x20c16d87a10e6a 0x1cc04281ff0332))) (q (q (w 0x1efc0c182890382 0x84c3d687cd04d2 0x2dc037874d0122 0x34c001407380da) (w 0x18f40ad815d015e 0x5e401e81bf00c6 0xa244ac851303fe 0x9a4261852d0382)) (q (w 0x1edc3df82130e9a 0x23943e487cd0f8a 0x1cc32f86f90fee 0x7a4120880300da) (w 0x132432d81e5016e 0x1b8a001c0b71656 0x1ce201ec0030426 0x166441c406d8182)))) (q (q (q (w 0xd9c2e382fd075a 0x16641c3407384c6 0x10d443481a10d0e 0xd441f7844d05fa) (w 0x66c3d6846506aa 0xb2c144871b02f2 0x13fc039873504e6 0x1a74261852d0a02)) (q (w 0x2bdc46d834f0dd6 0x1ce01486f90da2 0x68c3c185590401 0x1fcc27184e1062e) (w 0x144c28881b900e6 0x14b426186b111b6 0x1efc371802915ee 0x1f343e287b70ee2))) (w 0xf0c0f2803d0f92 0xf6001827100de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,76171182108826991227568222),(8,711639116379045935),(10,1135040712465498299),(11,4503227309099343912357736836374662),(13,626471110313266752733565935762),(15,599235523344991565660571689111),(16,1035947225669755031),(18,1134977481351872559),(19,626470808081811862273364820118),(20,516155),(22,6493974569610265067654),(23,139104462790833),(24,73451099055230871552876718),(25,76169189527131929499140127),(26,16980525291),(28,70375254507567),(29,1053959973032124502),(30,623994928667409467766354215006),(31,999916773611126831),(32,113259361722383),(34,5132043911673155188508762081443999),(38,72543851211627149206864016),(40,1062952877965000717),(41,16979853457),(42,1139544311555645598),(43,40213893525861085607137012631424663566),(44,15975429839976319565850),(45,86445058993856280436924438),(46,15101190319),(47,1139543211775811734),(50,72544330867512609395564694),(54,118209983660095),(55,1135029166250393694),(60,17780331215455261638169468966566805518),(62,623994323982787374919075618842),(63,9298253520365653049531),(64,128657693171867),(66,67707926419103064662597793),(72,1135030813706141759),(73,68009678195595015816872070),(74,927837191354318991),(75,1058469622188753101),(80,517286693199944772550312542586134491545662),(81,47524322924691855586246767918727815190),(84,109412288162616967747461162),(85,1139543212849234077),(86,343040851092105577226138266532038865969183),(90,626471110940541641074899402908),(92,1835103),(95,15772401710),(97,86441664482177448709185565),(98,2292167330180429690711001501270038),(99,8855473062466562695215),(101,8302003222551797006486),(104,5940563222603443593246),(107,9297861642867312123931),(108,1094495120471548039),(112,139104529899680),(117,8043618117555973234715),(118,123153893015599),(119,15973441711),(126,41875428411633557427346044998319325231),(127,225330477396380492665574211590),(128,12765561280205473407007),(129,12765628834200420605963),(131,777497073694638775964554199071),(132,999890387480076435),(135,69521425765924211350651014),(137,68010268644537108373053580),(138,846779546028187787),(139,3383643),(141,139104597278881),(142,1094503917571096746),(143,9663946783),(150,981886983952629915),(151,123709286916303),(154,594281947880267333963476230187),(158,138554170359931),(162,995398333932773533),(163,11585104750433446281242),(164,571995401465717964924462956678),(166,4929185149688613447311567464153244),(167,73450803871286449283686566),(169,626470808524565250738350571708),(172,390684038811662748341845740336125382615066),(176,76473524284723089378648223),(179,2596450515956808276490347320967197),(181,85771570913311),(182,1004373092158128175),(183,10805829728),(194,1135040163179380859),(197,68010268667061703579771020),(208,27112407080),(217,69823398966408086924943494),(219,708167594684214036332414230550),(229,11585104750433446215706),(230,1139542113136697564),(231,594279229125654107153075798160),(232,73148498557335157607760031),(235,9298253519266409570454),(242,16242229367),(245,5801363422547628973613456795877408),(246,8265141262350884159638),(247,6125889411706154261399126264905775),(251,68010268631032906560807060),(252,15100813342),(253,1099011915781652655),(254,1523775),(255,6936818041613878378638),(259,130853629116558),(266,8486430102296889712670),(271,1906700021816972425492386522808334),(274,41875225513252050355403194913075462176),(276,526983834202693650),(280,8965964399367460831366),(281,76171292766772887740367026),(283,1062952877964779659),(289,76473487328188947437682848),(290,11585104750433446281258),(291,11585104749883086422042),(293,1139543760860315825),(294,11585118278274758623261),(295,63143441561285572801942744025963020348),(297,35560621806668984054936817358854406176),(301,12550815898),(306,11745362077),(307,11142315338119512449038),(312,138554170097787),(316,174243349298274473371797157549224933711889),(317,8892402614600339939494),(318,106691504047167206748184593),(320,1302623),(325,220457719136328),(334,111230030490289986991824944),(335,18777252140483451261224386172228345870),(337,68010121066094662964732039),(338,8043618171440365453455),(339,999916776698413150),(340,11585037196439035658266),(342,1053968769125146726),(349,318542515286686680622871724641275136557206),(350,70428415494743934782554318),(351,2596440612436383308479007469862934),(352,1094495120404390089),(353,708177872841365309530366246959),(354,12322888959833724805134),(357,1286289),(365,119857237434461),(366,1085498917742149792),(368,15503581344),(371,47524647472956074956047890093449797664),(372,76473487328188945290109088),(374,1187868),(379,304929890387782524844347549251956376059936),(381,12765583798204147130397),(383,38883691721843385440962929685275590688),(384,139104462790810),(386,138554707230843),(389,1067475172176052429),(392,968376734960574611),(404,47524322924691855586471973741706731552),(405,32342381650910976496230442),(407,15772278879),(408,1040449725382910154),(409,936862535504150670),(410,37783322706010695080042525),(411,16174669984),(413,1013430877135913114),(426,106390084321065885076029457),(427,968361891486384273),(428,16040321119),(429,100949475365900790123339790),(430,8892344068353730928655),(432,131947905556559),(435,114852675792881974466011165),(440,1008923428546789520),(441,2535581007247017824929279593553934),(443,130307094601894),(444,932341891634380942),(446,27506272503542194532073478),(447,284752506234715910802440798214),(449,1099011914909573335),(452,34457559077345613054541842),(456,968389932053233811),(461,133605831172243),(462,8966135553199758000274),(463,309519165923766794970267508765),(465,14630740027),(469,2596440612436604687426138247790623),(471,17780290650635751476184418908645834769),(476,94909975052706117819007023),(479,309519165923712734181814820878),(483,708167594684214036332414230542),(484,232760536037143348928926007322),(488,16174530623),(489,871582330806719663732727447584),(490,15973703895),(495,10551929466763308433439),(509,72846488431829688939323532),(512,94904624852840169098043423),(513,72241841117653475872006294),(514,21270122678713468661125789921667448858),(516,133056612221051),(527,264948790484262715057731133471),(528,279806791001833873330267201553),(539,594267439737468380210417491995),(542,2596388617443280787467614304813078),(547,76171292838835429782020311),(548,827014676888993628745944915982),(550,2596450522303890217423131734687776),(555,1013431426757615773),(557,139103053611165),(561,1135030266232520860),(562,106389641527148872540094481),(566,63145348290971402350547985950191345693),(568,2596450522303225990488301477511185),(569,19276138641317083673341247239772938254),(571,100948885029553636389298190),(572,12765628834750780792858),(627,86871083065377),(628,10603716655),(632,76171366594282128980721870),(641,316948317316753594907674402878),(642,132506655137993),(650,32644945066125572801159182),(664,4575296993366718709800),(670,1139543762806735053),(694,4908922547125590342974219367334092),(697,1071970523452661905),(703,916112505662633731795905634391),(704,1139543212648243404),(707,74055672591451736891768982),(718,7545972485668694524207276902482002),(758,15643415502336132104254),(764,1819525176280088672),(766,344406467860582930799628387323256675631260),(768,222652312666118),(770,86441553765684210439553055),(771,8486502168691920330899),(772,123709890977992),(774,3547451),(775,503678055741797534969359088697315337003106),(776,1067464172697141387),(777,3481873),(778,3547409),(784,76473450484240945608360112),(785,3547421),(786,3383583),(792,26374209576),(793,26642645032),(799,39216972464638635146480076287477153930),(800,3383599),(802,3481903),(804,3547439),(806,513438948245438482),(808,109412398870107956040917039),(811,16174547101),(815,15938563407515484930110),(816,16443400371),(818,3099395317538511470598),(820,222656742391880),(821,94905289007684416478355482),(824,2596450522303779392819309930954790),(825,264946977058585753522872246294),(827,309517654397566396361548759069),(829,3383631),(832,3481935),(833,3514703),(836,1040453574143393927),(838,139104463233212),(840,2892123),(841,2842911),(843,3514715),(845,76171292829828780081733810),(848,69290938346567771454956415572857290778),(850,76473561110659443088392348),(853,139104127246514),(855,3449191),(858,3383659),(866,37783101309053563100954672),(867,3481969),(868,174244844984005877875518829769871998828575),(869,134156727894203),(872,3416435),(873,2596450522304591288276824347000894),(878,103365838373009),(880,126457998590099),(882,133606435250378),(883,2842959),(886,3416445),(892,15348267597156779278398),(893,15495841549746455691326),(894,8892402621749313249456),(895,2596450522303779392810512764026894),(896,539798683541831705747122258066),(897,14161502355),(912,1090000867967975594),(924,102266259619903),(936,990912328639307915),(940,9335142488417951441051),(941,8191349782456284315798),(959,8855364976073895190575),(988,9298194954321929101383),(1000,14832836817),(1001,16980467899),(1002,91276186993368266130579473),(1003,2941215),(1006,2892063),(1008,15237587132714521968702),(1010,2596450522303890217423132271558688),(1011,2596450522303890217420932711432224),(1012,3383611),(1014,8966117539901095993546),(1015,76472860111866094232944800),(1016,71939277598836844201033870),(1019,3547423),(1021,133603280773290),(1023,15790989454925808517182),(1024,15906332826),(1027,128657491705979),(1029,15436791927),(1030,10551947470165694996494),(1033,118208171557006),(1034,999917328803635350),(1037,16980541611),(1038,123705729663118),(1040,1013430323420307610),(1041,1089998115900219527),(1042,3514721),(1043,8892344075504450085024),(1044,1906744597028558015456429025345550),(1045,86745150360733360006496288),(1046,138553096355963),(1048,3416379),(1049,2580767),(1050,316950432973840415854866948125),(1053,1139534415280070816),(1054,139103322218696),(1056,139102986404000),(1057,16980344992),(1060,16443482301),(1061,134706416681148),(1063,1135024764445753439),(1068,2810143),(1069,292180448849430021604422967310),(1071,16979976352),(1072,16443654361),(1073,8154424767462272884882),(1074,3514655),(1075,12765709898993713274909),(1077,16979984544),(1079,8191340775807120490643),(1081,626465670110198494160244326538),(1082,14899863727),(1085,15503990991),(1087,139104462799025),(1088,1085498367583576206),(1089,8855148803289835233310),(1090,2892111),(1092,3416411),(1093,71939609662749818444439694),(1094,2744607),(1096,15033442429),(1097,16107962497),(1099,16174776480),(1100,16980517024),(1101,963865988372881454),(1102,711647911263723535),(1104,14631026783),(1105,13825720415),(1106,14362591327),(1109,8892402621749917253808),(1110,1135030266030686301),(1111,130857655943357),(1118,15503966383),(1121,330784038566516350808587468363358592794650),(1123,139100771664026),(1125,139102986543292),(1126,3121467),(1127,932333094467453063),(1131,1035925782508257414),(1132,8264789916147932979215),(1133,3481963),(1134,32644945066126123295170586),(1135,130854568714382),(1137,109411771653779054783848495),(1138,3416427),(1139,139104597278907),(1143,856691383371008017142481829967),(1147,1013428127551529110),(1148,13577366650333239574576),(1149,68010157995616555272192150),(1150,1013431426891849928),(1153,8191291231262544814215),(1154,8892402629997126877384),(1155,123709622509772),(1156,968389382498336903),(1157,10066747431),(1158,8302034750497766293654),(1159,569519521608697314683253260488),(1160,73148498426724169733521542),(1161,14362984543),(1162,123709555318943),(1163,68010268680587349425651862),(1165,132506252378321),(1166,1135028616763613340),(1168,1089973375546343570),(1172,133603213492374),(1173,8855274904080005603375),(1174,12550750362),(1175,1013431976714641568),(1176,12323321336185217474634),(1179,133605831188693),(1180,1139544861244612796),(1183,16979845265),(1184,1094495120403939478),(1186,133605831098555),(1187,999917328870269063),(1189,34155069322977379661070353),(1191,133605831123122),(1192,70730351792736862400528588),(1193,279798327893830694733579763729),(1195,195616893917576365164294520846),(1196,13356005721448725102666),(1197,10551947470165694996502),(1203,15503966415),(1204,86441664356061815668711446),(1205,7674746351356409421964),(1208,13577312604388663763017),(1213,16175128798),(1214,15772401871),(1216,999917878962176135),(1217,1013431976714764369),(1219,69521425955105635693084872),(1222,16175161566),(1224,15772475614),(1227,198094285153421644000561152017),(1229,123709890822301),(1230,1135040711928479954),(1231,139103993299101),(1234,1035947225669755014),(1236,8892393622248116322504),(1237,27203708975719459695181830),(1238,71939794188743398680805580),(1239,443221224191930836969710903322),(1242,132506923573467),(1245,1076448282543308939),(1246,86441110967250403264249873),(1248,139104060407995),(1250,104576695564619044209549341),(1251,999917325514956827),(1252,103366643802259),(1253,76170628670473784838586524),(1254,134156726722611),(1256,73450951463264434129682638),(1257,14429642890),(1259,8523395679932775022793),(1260,2596450522303779392810512764059670),(1261,16175055055),(1262,138548934877277),(1263,129660762420795607546544142),(1266,138554774405298),(1268,569519521534910338388884832456),(1269,10551929457416385806353),(1272,16174768288),(1276,109412288198651263398502474),(1277,1139543762471190745),(1280,8929206035155875651785),(1281,1085494518957662409),(1282,132503768924305),(1283,1085498367919333552),(1285,1085498367919390909),(1286,1139544311555875029),(1288,21270183535851542438757256940415844384),(1289,119857236893723),(1291,1080994767956623526),(1292,134156727763131),(1293,981870484633411611),(1294,8523395679932774531207),(1295,8191327264457543041159),(1296,968390481809039495),(1298,8892344075504718610592),(1306,15973703839),(1308,1040453574210543751),(1313,102815478497427),(1316,133603280773274),(1317,139104597450940),(1321,139100771729578),(1322,8265136760399987286172),(1325,1094496769738989715),(1326,8966153550553152667782),(1327,8966117537701803770003),(1328,103365905473693),(1329,104877783118695159373676558),(1330,34156139369260888915304480),(1331,1089990971155439762),(1334,16309379259),(1335,15973671119),(1338,12987016787981905813536),(1339,999887088878067859),(1340,124826092304153396034224154),(1343,139104597016753),(1344,104575551798932480008347677),(1345,94018647244934),(1347,14020088508102268911676),(1348,133056611958907),(1352,1085498363825438862),(1353,999920078253801619),(1354,711654509138894875),(1355,837756402579759239),(1359,86441553689108172293513230),(1360,1949791),(1361,309519165923766777377276010522),(1362,7933036814230610911367),(1363,8781618567368733237383),(1364,16174932063),(1367,132506990723247),(1368,927828394320977935),(1371,15034138713),(1373,9298212923638247186507),(1374,8855491124151052517471),(1375,69521425950599287017750671),(1376,73148498426724169733521551),(1377,69521425950599287017750662),(1378,16175194339),(1380,1094498968963571890),(1381,70730351788228314701971594),(1383,111225898279992691517685777),(1386,1058469622188712090),(1387,7600896314770914394139),(1389,871548477895258300936769241117),(1390,123709286916241),(1391,963872585442344983),(1395,123154966257695),(1396,133055739748507),(1398,139104463192252),(1399,225322920576877649162462814222),(1400,1139540462124204220),(1401,225322920576877649162462814225),(1403,15643401989337891192891),(1404,139104396034223),(1405,1080977169931051089),(1407,127008492806311),(1408,132506923614384),(1409,8191322758109472088199),(1411,601703846640862854327546560650),(1412,12617867424),(1413,1085497266528649392),(1414,70730462473201304657838284),(1417,7490215850328657715346),(1418,8892344075504718643412),(1420,16108036313),(1422,16913440985),(1424,16913268865),(1426,133603280773259),(1427,16175055023),(1428,16308985995),(1429,15772401839),(1431,12617777297),(1434,15772377295),(1436,130307631866031),(1440,6936696433977169379421),(1442,122602056794201),(1446,7896044218846057586715),(1447,2474686722508953642401609564733454),(1448,8302034753247350784207),(1452,2596440612436604687422289755766813),(1455,9335065933273479315616),(1459,9335137999664952344752),(1461,86871888371745),(1462,16242098295),(1468,139100771729547),(1469,139104126632042),(1470,16980074650),(1473,8043492070650799079567),(1476,264948488215860273458540945422),(1480,8043708243427744768027),(1482,139104462799008),(1483,129660651740331165289259022),(1488,128655344123947),(1489,1035941177416278155),(1492,8634004053787322966044),(1499,104576031436796394391986205),(1501,16980525297),(1506,389321911449349729848248505538186523828256),(1511,15704998011),(1512,1053944577990287390),(1513,15705260155),(1515,94909974836517942407815215),(1521,708125581043836901280765419537),(1526,12550668433),(1528,9335137991417474285744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c2039c5970705 0xe0c1ea83950ab2 0x171c03982da811f 0x1ce39a826306ce) (w 0xd543ae808f0f41 0x66c0c887ad0022 0x1c6c3e6806f02f2 0x134c33840af8596)) (q (w 0x158c3ae8ba10ca2 0x2bc14482090426 0x1a74375807304e6 0x2bdc3f086c711b6) (w 0x1dc4014827100de 0x1f343e287bf0a5a 0xce01987ac816f 0x2a9c102823d002d))) (q (q (w 0x1c6c52d85590106 0xfac3ae83d3067a 0xe44ee867706a2 0x98c3e287ad044a) (w 0xa1c0bc87cd0e6a 0x1e0c0318378802f 0x72c4de815b0372 0x1d3438d80f7020e)) (q (w 0xa1c00b8197033a 0x14b4014827102f2 0x1cd413187c50f7e 0x2cba00bc7710f9a) (w 0xf4c38d85590ae6 0x62433b83510eba 0x1f143e6803913ba 0x134432840c18e6a)))) (q (q (q (w 0x82410985630eba 0x271c5eb40f38a5a 0x1cd43b887cd0cd6 0x11e402e8782821b) (w 0x23c16d87a101f6 0x3043d6810d0eba 0x183408b8825002e 0x1bcc37586f10fee)) (q (w 0x9c4037873500e6 0x1f143df852d0ee2 0xe0c3d040178f9a 0x2a1c2e384270b2e) (w 0xea433440738a5a 0x41416a85c5081a 0x1e844ac81a1084e 0x23c10784d104c2))) (q (q (w 0xa744b8856100e6 0x1ad436386ed0eba 0x1a7c01c8351022e 0x1eb43a6869d0d46) (w 0x1bc0cd8191015e 0x1f343e287bf0a5a 0x2072039c2cb0e36 0x18c033874d01c6)) (q (w 0x239436180f2811f 0x23c13386430c82 0x84c3ae80390f5a 0x1c6c03982890412) (w 0x2dc00b82730596 0x1f143db87710f7e 0x1324138803d0f9a 0x2a0200bc00300de))))) (q (q (q (q (w 0x1fa408b8147139a 0x272c16084be807b 0x241c4c3407387ea 0x932057c395012e) (w 0x7dc48640b78446 0x207404980c9003a 0x24e0cd80e314ee 0x6743a68be30e35)) (q (w 0x3060148179032e 0x3dc038817b02b5 0x1eb406081d10e9a 0x17c42a9875d0072) (w 0x1cd40508b350f06 0x18343fb801700de 0x22243f086eb0cbe 0x16d401481e50df2))) (q (q (w 0x3ce3e680030ee2 0x66c3d68039017d 0x1e840788820817f 0x19c0c0880d02b6) (w 0x74401c874d0f5a 0xb2c132871b0eba 0x197c3fb80f3017e 0xa400b806f03ca)) (q (w 0x1f3400187710b6a 0x265c26f81f2817f 0x8341a486450ffe 0x1c6c315886501ee) (w 0x674060874d1562 0x1e0c0148179032e 0x5c44dd81308183 0x436071860701e7)))) (q (q (q (w 0x189c41880b70d41 0x4343a6817b0c0a 0x2bc16d87a101f6 0x1cd413180c100e6) (w 0x1dc42da87b70f8a 0x25f43c185f10f9a 0x1d7401c87ad00de 0xc00b80bf1656)) (q (w 0x111449780ae816f 0x1d340c082790f42 0x8240ee818b0126 0x9cc16582890e36) (w 0xe43d680b70336 0x2cac4be875d0f06 0x1edc3b88029017e 0x1bc00180170f8a))) (q (q (w 0x155400f80648007 0x7e1068372802f 0x39406e8b290015 0x1964c885f103ae) (w 0x108c45682cf0fd9 0x3dc2968aa311ba 0x1d9c3a187a704c6 0x10cc1cf40938e56)) (q (w 0x1cec3a3871f0e82 0x163427583e8815f 0xe5434d84f10476 0x2c0c5338a1c816f) (w 0x5d41ab81230366 0x2fe071831102e2 0x42405e8aff07d1 0x38c0b8814906ae)))))) (q (q (q (q (q (w 0x241c48b410d9046 0x1d22099c36515ba 0x24c3d440af815e 0x2c1c4a340938f5e) (w 0x164a09fc043000e 0x8bc1f484ef163a 0x2c1cc810914b6 0x5c40ba8043027e)) (q (w 0x5641e3413f81c6 0x82449584370512 0x264405b83d48297 0x1d940bd8078816f) (w 0x1e6391876b0ec2 0x1bb4340831d049d 0x57a0acc6270c56 0xa5403c81591436))) (q (q (w 0xe3c25d83e10846 0xb40318add120e 0xd9409980cd01ca 0x9740f08113067a) (w 0x9c4057821b0512 0x1d7401c809300da 0x2c640a7823e805b 0x251c50e81b1055e)) (q (w 0x5c408581750016 0xa4a03cc0e314ee 0x4dc362409393ae 0x18544de809d0272) (w 0xd2447c86cd0fee 0x13a4558871b041a 0x65c0ce87350e9a 0x2be3c181790336)))) (q (q (q (w 0x26f4085c0f11259 0x60414487f703a6 0xd2447c82690d9a 0x1efc057871b041a) (w 0x1e0c3ae87c51322 0x2fc3a684e917da 0x13343df8017015e 0x2be3ae87c51322)) (q (w 0x23c10f89911741 0x1d3438d80f7041a 0x66c0cb819d0e6a 0x1dc401487c502f2) (w 0x1d7401c87ad015e 0x2fe03780030f9a 0x108c06681330979 0xbb407b8aa3169e))) (q (q (w 0x7c38d8b2f04ba 0x5c3a6878300e2 0x133408687bf1742 0x1f242d7875d0f8a) (w 0x2be3e680af0ee2 0x2ba086c8230291 0xc03780bf1322 0x2be3ae80390f5a)) (q (w 0xcf416783310f05 0x23c1df8515003e 0x4fa00fc52d041a 0x2dc016407980f2) (w 0x1c6c0ce807912ce 0x26443df8771003e 0xe43d687cd0f8a 0xc05780650eba))))) (q (q (q (q (w 0x7c38d82cb00de 0x264403287bf0ee2 0x1d7401c87ad015e 0x1f143e6800300de) (w 0x89a001c003117a 0x130c2c286d30b32 0x193c47d87bf06f6 0x3d43d08601131a)) (q (w 0x33c06980f101ee 0x1bfc0ad8a9f019a 0x1be404788650da2 0xf443a6871b0ffe) (w 0x66c0cb819d0e6a 0x1f34001806f02f2 0x3f200fc0390f5a 0x74432b8185131a))) (q (q (w 0x1d743e4801f13e2 0x1bc0c281e50f6e 0x222c558401f8006 0xb62a4806306ba) (w 0x7e001897b003d 0x12fc25e82211155 0xb62a4835d005a 0x1c8c3848067153d)) (q (w 0x24dc4ce40658eca 0x277a03cc395029a 0x1c6c07b8659011e 0x67439a83b90e9a) (w 0x1eb4014819b032e 0x1bc4c681790ee2 0xc03f875d0072 0x111c15240af803e)))) (q (q (q (w 0x38c0b881750c0e 0xdb40f18b0a816f 0x1cc0568a050442 0x1f343d6874d05b6) (w 0x132405b83d100f2 0x1d7401c806f131a 0xc057801f00fe 0x7e00180af0cae)) (q (w 0x193431d80010351 0x7d411a81b50c62 0x6ec13384010552 0x189c31588310c8a) (w 0x25ec00f4001820a 0xe0018b270006 0x294c11d8759004d 0xc04576854303b2))) (q (q (w 0x9e153801f84da 0x1140b0406f8006 0x13240708055032e 0x1bc2f8803112fa) (w 0x17c0b040318006 0x1b84005805501be 0x132412b85950092 0x17c411687fb01c2)) (q (w 0x9b40188bbb131a 0x58c0ff40318006 0x9b4576830103b2 0x11243d04045850e) (w 0x129434e867b0f26 0x21402b878315f6 0x5e455b800b00f6 0x15602180631392))))))) (q (q (q (q (q (q (w 0x4ac02bc44302a5 0x10c2ac80550336 0x7644e481ff0be2 0x1141438aed0602) (w 0x116018800304da 0x7fc11d8759157d 0x2bb418081d914a6 0x9b42f88559005e)) (q (w 0xbc0228b94805f 0xc018803504da 0xbc0e087fa805f 0xc136803115f2) (w 0x99c10d88d8805f 0x8243b387a70e86 0xa0c32f864905d2 0xc14381d10e72))) (q (q (w 0x7943ae803f0072 0x12e2018c02f1512 0xed422883e1064a 0x20f2022c8610b46) (w 0x24e42ea84b31402 0x1eb42f8855b008a 0x1d7401f80390006 0xc018886b050a)) (q (w 0x532018c003006a 0x23c10f40458886 0x2e8439a871b01ee 0x162435240558eba) (w 0x6440f683950576 0x132450680e3032e 0x1ce111840080df 0x152022c3950089)))) (q (q (q (w 0x1d743e2871b041a 0x6743a6877100f3 0x1b403787ad0336 0x1d7401f80390ab6) (w 0xc01885f1005e 0xe8c3b8406f82f2 0x1f14060873480f7 0x11203fc5e10336)) (q (w 0x1ffa042c443039a 0x1dc41e3886500f6 0x14203dcab10e9a 0x14e4309809d0372) (w 0x1e64315834915e6 0x1ecc3bd8713018e 0x1d343b8807f078e 0x674558808500f6))) (q (q (w 0x1b40b787ad0336 0xe4037897d050e 0x17c4017875d007e 0xa140bc80030062) (w 0x1be303801a80a3 0x4bc1fa883d0979 0x156c3d68a0d1076 0x1d7401f80390992)) (q (w 0xc02880310be2 0x1c7c0c3870680ff 0x86c03d408f82d6 0x1ee3ae803f010a) (w 0x23a04ec459133d 0x2b3c3c140ad8436 0x2be26b87c50e36 0xdec02789d30eb5))))) (q (q (q (q (w 0x1e644a98a81059e 0x1ecc3bd872d0e26 0x1b1c32281f3015e 0x18ac21184551112) (w 0x175c0ee81d30c4e 0x25455881df02b6 0x2cbc3a68a1b0412 0x4b4056807b0ee2)) (q (w 0xa243d6809d010a 0x1fc4be85f10072 0xc4028806f00da 0xc017875d007e) (w 0xbfa018c00304ea 0x17c42ac87ad15f6 0x65455b81fd1656 0xc40178179032e))) (q (q (w 0xc4001885f1016 0x14601781fc809f 0x1b63d684650e35 0x312037c80b04a5) (w 0x1da43b3876115be 0x1ee0bc80290ec6 0x5e4037819900d9 0x202c03d87ff104a)) (q (w 0xa641a282be80db 0x1fe3b3876100f7 0x16fc3be807b0f4d 0x2f4415680d500fe) (w 0x5e4405806d0076 0x21940cc81ea8077 0x16fc3f387ff15f6 0x1eec3b687a90052)))) (q (q (q (w 0x2adc0bc880b0076 0x1dc4014806e8077 0x156401d819b179e 0xbc0bc8b2b0be2) (w 0xc42f804f0062 0x5e417b403b8062 0xc402881e5009f 0x2cac0178a890f8a)) (q (w 0x7f402740518062 0xbc5e7802f0062 0x7b2027c0311656 0x1e82036c0cd072a) (w 0x1cd41bd839502ce 0x5e4071819103da 0x25a403687a080df 0x1e82036c179176e))) (q (q (w 0x203407880cd1282 0x1c6c03489bd02ba 0x1d3403687350332 0x1a743fb811700de) (w 0x1e0c1a284a50d52 0x7f42648a0d0f7e 0x5e402885f10ab2 0xc01d80311656)) (q (w 0xbc02787710bc2 0xc442f87c50f5a 0x113c307404f8006 0x10ec145405181e2) (w 0xfc42ce844d0db2 0x1cd41bd835107de 0x6540c883e30e36 0x1b440bc83eb01c6)))))) (q (q (q (q (q (w 0x242c272406d8df2 0xf9c1bd82950b0a 0x1443d0406f87c6 0x3344ad89d900b6) (w 0x1abc036874d00de 0x1bec43288e50da2 0x130c01487ff0df2 0x1f243df87710f5a)) (q (w 0x170c0f28a890f6e 0xc401d8b2b005e 0x5e402783eb0006 0x2b2411d83e280a3) (w 0x1a43a6405b872a 0xc6c0cc81910e36 0x1ffc5ac86830e6a 0x1e84014834505ae))) (q (q (w 0x1efc3b887ad0f06 0x201c2f8855902f2 0x1a4423c406d9656 0x1ee07d842914ea) (w 0x1c6c3a6810512a5 0x1ec39a81990322 0x1eb43c187a105ae 0x1b42f487710f7e)) (q (w 0x1442f8855900b6 0xec59584c9005e 0x5e402783eb0062 0xc01887c510be) (w 0x13940d18206809f 0x18c1f987f1052a 0x3342ac815b00de 0x1e0c43286d10d5e)))) (q (q (q (w 0x1ffc37c86fb13b2 0x130c01480f708e2 0x1dc43a687350e36 0x2a243db87c90f7e) (w 0xec595802f03ca 0x66c0cb81790062 0x1082028c04f033a 0x1c6c3d087830052)) (q (w 0x1efc3b8874d0e6a 0x1442f880450ab2 0xec59584c9005e 0x66c0cb80030062) (w 0xc442f804f033a 0x1d72018c7c50006 0x19439d403b81da 0x97c1818530809f))) (q (q (w 0x41c47184790416 0x1c6c3d0878300aa 0x222447287bf0e6a 0xf1c50d86271062) (w 0x152c55887710e9a 0xf445dd85f1008a 0x5e40cb819b033a 0x2634264855d0b86)) (q (w 0x1d740188003007e 0xc44c803b005e 0xbe0188b270062 0x1c401480010c09) (w 0xa24070887e8003 0x2d4013403184da 0xc01789910be2 0x9e01d819b032e))))) (q (q (q (q (w 0x108413a80570ec9 0x1cec39187090ec2 0x87a028c76d0ed6 0x1565588ad70efe) (w 0x15e39c80790e99 0x2644266801700a2 0x6740cd8179005e 0xec0cb87390006)) (q (w 0x16e013875d007e 0x106407882cf1295 0x1d941ca8443083a 0x1c8c38487610842) (w 0x1963b6876b0e76 0x1d041ca84430831 0x220c41482cf05ae 0x2ac43a4873d01a2))) (q (q (w 0x1c3a036c197033a 0xfa2037ca1b053e 0x1064275804b13a6 0xe542218045083a) (w 0x4037879c808b 0x5e40dd806d00aa 0x67455885770336 0x19402287bf032e)) (q (w 0xfc02d85f110f6 0x674013875d0e72 0x264426781970336 0x601d8003005e) (w 0x1d7401f893f0219 0x142013c02f0006 0xa24121821b08b2 0x9dc121404b84ea)))) (q (q (q (w 0x23c02b405188b2 0x1ce4025805100a6 0xec2668017004e 0x4018875d007e) (w 0x5e001802f1322 0x6c1cc84030211 0xc3c483402781c6 0x9dc25d84bd0bae)) (q (w 0x14c032404b88b2 0x12e43d89910096 0x1d041a482d71051 0x1d2439e87071106) (w 0x286c10f40519562 0x2ac40dd80510296 0x11404787bf100e 0x17c401387390096))) (q (q (w 0x4018875d007e 0xec017887b1322 0x210200bc003002e 0x5a013c45904ee) (w 0xec000802700a6 0x25ec01788bd0006 0x7041004001805e 0x37443740178472)) (q (w 0x7d426e831e805f 0xfe22787348077 0x11611786e10b29 0x1652025c535155d) (w 0xbca028c0bb017a 0x11e439e40558646 0x24dc22f40578e8e 0x1961c2837e80b7)))))))) (q (q (q (q (q (q (q (w 0x1b63a3847d0f19 0x1d8c3c78aa30e4d 0x12e2037c47d169a 0xa0445240798642) (w 0x2160cd802680ff 0x1fbc0a08281152d 0x1694565830b0bae 0xfcc1fa890711fa)) (q (w 0x3641c18909128a 0x1405c846b072a 0xcca04ac07f01ca 0x2e204ec2e31582) (w 0xd4c04e40ad920e 0x132404a8007015a 0x39415583e70172 0x81a04ec07f08d6))) (q (q (w 0x2740d5808d0ab2 0xf9c1c68a20811b 0x2e423589071302 0x23604688a2813b) (w 0x25403f846b003d 0x26aa00fc08d0992 0x5544ac81bd019e 0x19243fb88db03e2)) (q (w 0x130c2c286d70daa 0x1efc3e4874d041a 0x1c6c3db87cd0f8a 0x8fc04782230eba) (w 0x240c078811900c6 0xb8c19d8aa50666 0x2b417c844106a6 0x342f185e70bd6)))) (q (q (q (w 0x234264809507fe 0xdec05c8315003e 0x39415583e71212 0x11ac43a807f08d6) (w 0x105c199401f9146 0x233c1f38813096e 0x11ac15589090116 0x22e03f80e50172)) (q (w 0x22449081231025 0x2af407280070356 0x25403f801f0116 0x1504585401f8992) (w 0x28941b1828d050e 0x39404e82910882 0x7c05c846b00fe 0x13dc2a48b18803f))) (q (q (w 0xabc1ca84cd09f6 0x7c0d886891472 0x27200fc07f08d6 0x22605c8395012e) (w 0x66c064827303ed 0x2a5c14880b908d6 0x1c05c809d15aa 0x1e03f80e5003e)) (q (w 0xb940e4853b0e41 0x7c03f80e50112 0x1fc0728007013a 0x1e14088a10502) (w 0x2e402e804501ce 0x12e200fc2810992 0x10c0978333134a 0x11ac3a8833b0726))))) (q (q (q (q (w 0x912021c2eb0172 0x6ec1318367119a 0x1d2439d871f0a5a 0x110c222884f00de) (w 0x88c00580430846 0x226c52e804511ae 0x1c05c85e30bba 0x132403680b900ba)) (q (w 0xcbc4898281003e 0x8ec2ca401f9226 0x11043a84043872a 0x2e402180cb0016) (w 0x10e1ca839b000e 0x1654021823b1585 0x10e1ca800708d6 0xbbc20c84430465))) (q (q (w 0x241c0038a5b0016 0x2e402184c9012e 0x8ec00f846b072a 0x132404b890707c6) (w 0x11ac1ca80b90086 0x165200fc8a1003e 0x7a021c22f0732 0x174488401f8502)) (q (w 0x1be003800a80db 0x32a03fc3eb1305 0x2d42044c8f70722 0x11ac20c838d07b6) (w 0xb8c044408b8172 0x2a4c22080ac8113 0xe5c0178ac30112 0x2e4235806f01ba)))) (q (q (q (w 0xbe45088a5000e 0x22c19d812700d9 0x229400f80070172 0x7e01782eb0012) (w 0xae283802b0599 0x241c150833300ee 0x1c05c812f0526 0xbc17588a5005e)) (q (w 0x2e400f843f0882 0x24e2003c8a11146 0x110c4fd81e310c2 0x2aa41408006803f) (w 0x21ec55083591146 0x1e14088a30172 0xbe148839312a1 0x261a036c0db14bd))) (q (q (w 0x35c3d1406f8766 0x22618482f080ef 0x6600e801907cd 0x1c9439484790e5d) (w 0x20c444481cb04c6 0x1c50d81b70c4e 0x22e2f987c4803b 0x23600381050819)) (q (w 0x12fa04ac95b0d26 0x25e229891b0336 0x204c1f380190561 0xdc422f401981c6) (w 0x2b65908000813b 0x2be2738ae70e85 0x1c16b8a950791 0x3ec13183c8816b)))))) (q (q (q (q (q (w 0x2e616b80b7800e 0x209a05ec0070001 0x119a05fc99b0326 0x120c48a897b00de) (w 0x26bc461406f923a 0x119a060c0070052 0x27442638313126e 0x12fc1b6870e818b)) (q (w 0x120c05f806e818f 0x2d3c0bc802c80df 0xf8c4c380cd003a 0x196434b8a8106f6) (w 0x2c9c3ae866b0376 0x1c945c8877d04c6 0x20b43c287770e7a 0x7600384830482))) (q (q (w 0xf1a016c1bb0169 0x286c038866b1066 0x2dc39a40b5800e 0x2fe3df82d70376) (w 0x1d74211891d003a 0x3260378483164e 0x2d40bc817d018d 0x3243a0879b0e52)) (q (w 0x742418b270eba 0x2d6211806f123a 0x974104819d0511 0xb403882670586) (w 0x19243fb8b270eba 0x1d3c03b84790d32 0x7405a87c10f46 0x247403784830846)))) (q (q (q (w 0x25a00ec483131a 0x117a00ec01d0906 0x2b2016c28d051e 0x74248806f800e) (w 0x25e349847880ef 0x2744263831300b5 0xd1c41589bc80b7 0xc3437e40ad800e)) (q (w 0x9ec0cc809c816b 0x2760d68289016a 0x220203bc0770e99 0x1814406875d00c6) (w 0x1e9c23c86990fee 0x31e2a481050ef2 0x117c1b8809f0cad 0x6b405a827b040a))) (q (q (w 0x31c012875d0432 0x1c2a484630846 0x27c0bc8656813f 0x17bc000409f88c6) (w 0x117c1868313120a 0x27c063c4c9126e 0x7403b8007005a 0x26a203bc01d1122)) (q (w 0x1d7204fc30d0626 0x12e00380250096 0x7403b805b0f5a 0x27203bc01d1122) (w 0x118c012875d0432 0x118c13980070a92 0x1c01680c70f2e 0x27402d804a813b))))) (q (q (q (q (w 0x7403b87970bea 0x3ec060401d8f9a 0x120c000404b84c6 0x1c00e808b00b7) (w 0x276056871a80ef 0x1d7413281790332 0x1d3408287ad0022 0x118c3c180010922)) (q (w 0x22c014842300ee 0x763d08007003a 0x130430680730b1d 0xb5c23c841f0d32) (w 0x743e64073820a 0x22f405f875c803b 0x108c06287830f42 0x1cd405c87be80ef))) (q (q (w 0x22c59389a91742 0x1e843c18241017a 0x115c48380770626 0x7421184b107ea) (w 0x2e6477874680ef 0x1de03b88910179 0xff205fc52d11c5 0xedc03b84a9005a)) (q (w 0x12fa00ec7cd003a 0x2e8c1f3407786d6 0x6600c80e30262 0x2e6003808d0171) (w 0x3062998547140d 0x131c1898a0d08c1 0xa3452a40c793a2 0x33e0728a1e8193)))) (q (q (q (w 0x23202cc0590d51 0xd8421e408d8b82 0x3460828029019a 0x1d343c180730f7d) (w 0xe6400c80738f42 0x1d744bd84c90b1a 0x662118241164e 0x183417381bb048d)) (q (w 0x2a5420686990fee 0x34e0038241100e 0x286c1e38833048d 0x34c3cd87410376) (w 0x5e40cb819d1562 0xdec00c80c9104e 0x13242c7858d0446 0x108c593875d12f6))) (q (q (w 0x660038241100e 0x20f4069c8930001 0x1c00e801901af 0x36e0dd832a81b3) (w 0x17c406fc0e301e5 0x3b6120806d032e 0xa342c680930991 0x24c40154093851e)) (q (w 0xa2430884b5033a 0x1a040a3825d0ba6 0xb5c34c86950c1a 0x1c2118a950172) (w 0x130406d875c8057 0xaa079c58f03f6 0x6ec53f875d117a 0x2c0a3824704ba))))))) (q (q (q (q (q (q (w 0x1a6430680f30446 0xdec3d08a950172 0x17c43c187bf0126 0x3b40968a5b019e) (w 0x108c00c80d90192 0x9040448807003a 0x64416e85f08033 0x2c9c3ae807304ee)) (q (w 0x7413b85d30846 0x6422c80d30032 0x2d200cc007003a 0x1d12015c549043a) (w 0x6ec16b80db0076 0x1a045e2832902b6 0x1a6434a86490fee 0x201c0148a95081a))) (q (q (w 0xee0038ab10482 0x2bc4044c21d1615 0x7400c88490b9a 0xdec01d87a08127) (w 0x67410e8575057a 0x32448d882702f2 0x25ec02f80e30126 0x167c2118b270eba)) (q (w 0x35c00e80190b9a 0x37a01dc007003a 0x17c401d80c9032e 0x1c6a036c24100da) (w 0x33440a84bf033a 0x24e0148673137a 0x5e425f8add011d 0x40434c87f70126)))) (q (q (q (w 0x1e843a682d7152a 0xec06487830f7e 0x642cf842300da 0x9045d0403b803a) (w 0x24e10e857480db 0x280c1f082bd0572 0x2e40828a6281af 0xdec3d080070052)) (q (w 0x38c3a6807101ae 0x2c9c3ae805f019a 0x17c44498783158a 0xec22c845b0002) (w 0x108c40380190b9a 0x66003801d0482 0x1c6a01dc19d00ed 0xc7402fc7c50692))) (q (q (w 0x2ac40af862b0d02 0x38c14a874d152a 0xa41f183e1019a 0x6a03bc0070f06) (w 0x23c406401b832e 0x2ac404686990fee 0x1dc1bd801b0e9a 0x1e8422c883d0076)) (q (w 0x452d898d1126 0x108c00c8b2b0eba 0x66003801d0482 0x6e2cf802b08c1) (w 0xae0bc86dd015d 0x1de003889307a6 0x9ea046c21d0181 0x6b413a837715e2))))) (q (q (q (q (w 0x2d423089370992 0x120c06485ef0432 0x6c57889048173 0x1cc06485cd1092) (w 0x17bc21180b90eba 0x6e241801d0922 0x14cc4d4827515e1 0x32400e801b018e)) (q (w 0x6b4158401b8906 0xf9410982050046 0x6dc1e380cd00c6 0x45c206837b00ae) (w 0xf4c354869d0fee 0x201c2f7802b0f5a 0x12444498a950482 0x103a02bc0070906))) (q (q (w 0x1a7408b803d1752 0x173c3d68b6b07a6 0x201c064805704ba 0x12444498a950482) (w 0x1e8400384230906 0x1d740b687ac807b 0x120c449803d00af 0x8c103403d800e)) (q (w 0x18c1bd83e50562 0x1fdc08b83c7081a 0x1d3406886a90d3a 0x1eb45b583d30f06) (w 0x224c06485ef0846 0x120c00d803d018e 0x124454a85c1003a 0x224c02b80070032)))) (q (q (q (w 0x1c00c84830036 0x864055401b8f42 0x8840578aee8047 0x173422d8a070412) (w 0x1d34036807300e2 0x124424184230f06 0x6c2f780230eba 0x116a011c01d0032)) (q (w 0x8c3d0403d811a 0x8e00d801d007a 0x27201ec1990db9 0x1eb43c1874d020a) (w 0xa4211802b007a 0xae449801d04ee 0x224c00d849100ae 0x1c00c84830046))) (q (q (w 0xfd441e40198f42 0x8e18980888037 0x1f4400d80c908c2 0xf600e8019076e) (w 0x24a02bc0c907f9 0x1f44039c2c70a7e 0xedc01e845d0526 0x15a01ec01d0032)) (q (w 0x7400c801b076e 0x6400d87ac80af 0x125c0694089803a 0x41453c408d800e) (w 0x1e0c3a6869d05ae 0x12443ae80770f7e 0xf4449800102da 0x74211805704ee)))))) (q (q (q (q (q (w 0x1c04484970b82 0x5b4015875c807b 0x1604449808d0922 0x125c01e805708ba) (w 0x1c00c801d0112 0x169436540198f42 0xae07c83ae803b 0x120c04f8907121d)) (q (w 0x15e00c8770807b 0x120c02b897b0029 0x22c3e6401588c6 0x54001c00300ef) (w 0x5600384630906 0x54062803d0005 0x1c2318483123a 0x1c94433873c8007))) (q (q (w 0xf608a8230802b 0x226003809702b5 0x2360d880e51251 0x12404bc1110015) (w 0x2922024c7fb1492 0x15c13586570286 0x25c01e409d8006 0x1dc02d403d822a)) (q (w 0x142c27c405b800e 0x9ac01e82af035e 0x1d7201ec5570ee2 0x1c03b8767004a) (w 0x25c1358048812f 0x27402d802d007a 0x25c04680030032 0x6402d802d007a)))) (q (q (q (w 0x1dc2001c09d0006 0x132449b8019003a 0xef450c40038006 0xedc4c340198766) (w 0x29b402b401d8766 0xc3401140038006 0x17c400e855b08c2 0x294a00ec003107a)) (q (w 0x1624011c26d0e02 0x33c541402d8732 0x20f400d8a490ff6 0xf602186cb1092) (w 0x132427589d30b0d 0x7200dc03d0036 0x224c4bd8b270192 0x8b4529881b0036))) (q (q (w 0xc1368b250be2 0x600380570002 0x95c000814301c1 0xc02b826d045a) (w 0x13bc1fe83e48003 0x3740218a430992 0x1a940648023005a 0x661368019045a)) (q (w 0x124400c814501c1 0x8b400180010906 0x602b8a6d00ae 0x572001c0330e99) (w 0x1c2524019800e 0x7600384a08037 0x55a011c00702b5 0x1c0af402d800e))))) (q (q (q (q (w 0xf6003840e8067 0x102a021c0070819 0x1c2514049800e 0x16e003849e80af) (w 0x1042046c00707ad 0x1c18d4097800e 0x27e003831c813b 0x1bfa057c007063d)) (q (w 0x1c3f240b9800e 0x31600386f88183 0x17b2063c0070ffd 0x1c4ec40c9800e) (w 0x346003846c819b 0x1f9a069c0071069 0x1c54040d7800e 0x36e003844c81b3))) (q (q (w 0xf1a06ec0071051 0x1c35040df800e 0x38e003840481c3 0x87a072c0070755) (w 0x1c01c40ed800e 0x9600380248073 0x11da008c0070021 0x1c05040f3800e)) (q (w 0x30e00380c28143 0x28a07ac00715b5 0x1c50840a3800e 0x3f65cb80c6800f) (w 0x2da083c18107bd 0x150404940b78866 0x23642c808c8127 0x42627087d707bd)))) (q (q (q (w 0x1e143bb83810029 0x219c39640158eea 0xf0c00a87b90532 0x1a400c40158702) (w 0xb5c0dd80dc821b 0xe9c1e2838881bb 0xcfc21280568227 0x456446809e80af)) (q (w 0x2a4208bc0f70045 0x2407341198a9a 0x1a7400d4005800a 0x14fc50540e78c4a) (w 0x6c442809e8247 0xc1c02a412d868a 0x13a410687d480ab 0x1fdc016412f82a2))) (q (q (w 0x4c64448096805b 0x1a62099c6e70139 0x3e44e2817d005a 0x1544040402d80d2) (w 0x12d4040c3390666 0x2360468032826f 0x29e0ed81e1014d 0x4e62f784ab0245)) (q (w 0x167c260857f0f91 0x4e42e88597135a 0x1e4c24285db0bb2 0xd8c24087a10906) (w 0x48e2f781231236 0x177c03481150219 0x1f244fc87b6822b 0x15b209cc5d90f7e))))))))) (q (q (q (q (q (q (q (q (w 0x35408a413f8886 0x5064138b5e822b 0x50e04e888d1379 0x8a08ac2990229) (w 0x72a0a2c7f701e2 0x10cc02541479066 0x52624287828097 0x10a0a5c26f1195)) (q (w 0x95c2eb80f10846 0x25a0a6c26f0d56 0x96c078814d1576 0x236c05487be829b) (w 0x9540dc814d0d2a 0x1304116814904d2 0x175c2568030829b 0x2ba0a7c26f0d56))) (q (q (w 0x1fdc3418033079a 0x1d7c35e86bb00e2 0x9540dc81c10152 0xb5c12d80f104d2) (w 0x1d3c3ca87c10122 0x13040a484870906 0xce116814d029e 0x8b4240814f0f45)) (q (w 0xcc028839c8153 0x1204116825b0152 0x1aac57640338906 0x6745f640a984de) (w 0x121c3a784210e3a 0x1f1c3e087370122 0x52424381110152 0x121c04840af84b6)))) (q (q (q (w 0x44403b80c48223 0x16a41c080971112 0x1e543e087cb05ae 0x96c07881490906) (w 0x1aac43985d68223 0x2bc088826f16f2 0x96c01984870902 0x2bc05487a2815f)) (q (w 0x1e82054c0330902 0xb5c09c40af8902 0x219447280c70f7e 0x8e450b8b6d0c4e) (w 0x20040bc80f10046 0x17bc2eb88430a56 0x13a4038826f099a 0x12b424181490eba))) (q (q (w 0x5c3a684870062 0xc425685d703be 0x2a401984870bde 0x3fa00bc0af04de) (w 0x10bc21580970206 0x140c14d82971112 0xce16b86c9018a 0x5a054c19d00a5)) (q (w 0x217c25685d70a72 0x9b424383d10bca 0x7f4243809103fa 0x1d7c3e98016815f) (w 0xf4427485e5015e 0x24200bc1fd090e 0x121c0fe80170b86 0x16cc1c08032802f))))) (q (q (q (q (w 0x1c1406a810c8067 0xf2048c179033a 0x14443140af8852 0x224a028c2570b2a) (w 0x2c3207fc077010a 0x40e14986090762 0x7cc0fa81351255 0xe9c01b8664821b)) (q (w 0x38c06c81010162 0x2194011800f0d2e 0xadc07b80cd018e 0x1492007c0db0182) (w 0xd9c0e5852b0372 0x1a40a1403784c6 0x2be07d80ae8163 0x3f2060c3690c11))) (q (q (w 0x2040b940d98b72 0x84040c5ef097a 0x124c40e8197097e 0xf7404040218aaa) (w 0x65c25f881d0042 0x78405240218926 0xa8c043810e8103 0x21e2f785590aaa)) (q (w 0x36e20c8b130839 0x3ba071c0d50119 0x10cc39740fd8bde 0x2eec44941018f82) (w 0x1c0c565410f9642 0x3b2088c009024a 0x2ec5c1412580ce 0xc1401a84088177)))) (q (q (q (w 0x1560238054826b 0x52a09cc06708e5 0x17dc01c414388aa 0x2c8401287ac8297) (w 0x1eb2012c0fd0eba 0x3f4087875d0022 0x5940184011845a 0x46012801116fa)) (q (w 0xe44498b671641 0x74c0ec85ef0f5a 0x1d74008826904aa 0x29bc000401181fa) (w 0x39a012c5ef07aa 0x2e241a28023168a 0x20c39a878301ee 0x20e03180290596))) (q (q (w 0x35c53284d50259 0x41416b895281af 0xd4401480d7168a 0x1e4c40580e481af) (w 0x1e0c245848f0f42 0x1d34041871b01ae 0x2f3c101806302d2 0x224c3e287b70f7e)) (q (w 0x14fc59c853903b2 0x1dc401485ef0a56 0x217c0bc82130022 0x1e8406a895a8107) (w 0x35e249848b0e9a 0x1d3424a80c3007d 0x1efa01fc79301ae 0x1cd4101807b038a)))))) (q (q (q (q (q (w 0x28d453081690f42 0x1fdc06b8783007e 0x224c3e2801d0d52 0x84c00887710bde) (w 0x1e4c211885f02f2 0x174c4258025156e 0x9613a80830bae 0x2ac05a862108c1)) (q (w 0x174c2eb83bd004a 0x17bc10982750106 0x30c3ee80f4804b 0x5fc2448793168a) (w 0xfe3d0848d0e9a 0x35400d87dd0031 0x1c6c5a2834700d2 0x1cd413281790332))) (q (q (w 0x1d343c18793007e 0x1e84246848b0912 0x1f7400e401b8052 0x123c3c98ab701ae) (w 0x1d3408280ad0f06 0x5e40cc81910e36 0x6c213802904ca 0x1f3459080110ee2)) (q (w 0x15ec114401d804a 0x59c00380b30752 0x1e13184270b6a 0x44c070869f00ad) (w 0x109c05983350f92 0xfe11180fb04c6 0x1a6431180e90275 0x15e07d82fb012a)))) (q (q (q (w 0x123c3c1803f001d 0xc02b8ab707e2 0x16d40148b210e9a 0x1cd43e68263084e) (w 0x2ada001c0110ee2 0x162001c0030922 0x2c8400180f5000e 0x3ec3e682630b6a)) (q (w 0x62400887710e6a 0x1f3400d801d0e6a 0x9459080110ee2 0x1e06a80188007) (w 0x2fc2007c0030f59 0x17f4525401b84ea 0x43c13a80ab0a7e 0x2da00ec5ef1642))) (q (q (w 0x148428f81b9059e 0x9f402d40258bde 0x224c01c87ac807f 0x7202bc00f0eba) (w 0xe4590821d0036 0x3c3ae80570f5a 0x761a4809e8037 0x156402e800f0be1)) (q (w 0xe60a4801a801f 0x1a02bc5df017a 0x1c7c382872700ce 0x224c0548076800f) (w 0x4ba02dc0bd00b3 0x1cd202ec75d1742 0x21940c0811701fe 0x1c6c02e80670c8e))))) (q (q (q (q (w 0x25f43ae87c50ee2 0x21c010400f801e 0x210c2588443107a 0x224c0cb883b0be2) (w 0x1e0c007874d00ee 0x3e02d80bd00ae 0x3a010c117000d 0x8456f400f93b6)) (q (w 0x3dc09240198032 0xe400787828043 0x3c00880bc801f 0x156407740119126) (w 0x4aa02dc00f0f06 0x175c52480450886 0x1160e381d915da 0x1e4c033838101c5))) (q (q (w 0x4dc14a871b0f92 0x3c40cb874d0bb6 0x1f2409c879280bb 0x239c2cb871b0e6a) (w 0x1dc3d080bb00ba 0x65c3a6819b02f2 0x1e420c405d8446 0x32c02e8443003e)) (q (w 0x1fec463823b0eb2 0x66c0cb804514a6 0x13240a1826d0eba 0x1642f889670fa6) (w 0x1dc01880bd00ee 0x3c02b8783017a 0x3e02d80110292 0x3c01c89db0f05)))) (q (q (q (w 0x1442098000801f 0x9bc29f85d71492 0x46116894f128a 0x14f44a883b50ad9) (w 0x110c4838b14803f 0xe6225853c8063 0x45a022c5c1015d 0x9fc07640518052)) (q (w 0x16e0a880a280af 0x452014c02901b9 0x13a4027405d8302 0x1e0478006809f) (w 0x12a018c4830061 0x5410a404b8b66 0x1e2748006802b 0xca033c481027d))) (q (q (w 0xffc00a40338b52 0x1e62408b14802b 0x1c444e803b0e85 0x110c00f811a8077) (w 0xc200fc00f062a 0x7c0a04031871a 0x254401880670762 0xe400783150886)) (q (w 0x1d340c88734803f 0x1fdc4448605008a 0xc60bc86850cfa 0x6643a68a950111) (w 0x27438d849b032a 0xb5c0bc85df01e6 0x1040ca874c8073 0xc54018803900e2))))))) (q (q (q (q (q (q (w 0x6c593403185ae 0x6c29f806e8073 0x1e4c55b803e8083 0x18fc11b81211026) (w 0x108c225844f033e 0x25ec3db82750bae 0x1efc01887a102f2 0x1dc401c875d131a)) (q (w 0x1c6c1a380bd1132 0x6c03787ad001e 0x1bc44c82870082 0x192c10840318036) (w 0x7d411a81a50c66 0x20c432281cb048e 0x14402b86270c56 0x1d3439a80f700e2))) (q (q (w 0xc404d81950332 0x3c3b8898d00da 0x1edc2ef85d90aba 0x2f444c817912f6) (w 0xe43ae801b00de 0x1f4c26480108063 0x9b400783150d1a 0x6c037897b0062)) (q (w 0x2f4001875c8023 0x443e288930296 0x3dc0a340038f5a 0x12cc3a6803b00a2) (w 0x176424b8179032e 0xb1c14185748023 0x9740f18011097e 0x1dc001875d001e)))) (q (q (q (w 0x225c03b401b817a 0x9640a286bc8063 0x176429581d90a26 0x49c03040398bbe) (w 0x42201fc25903ce 0x2c06787930532 0x15d401f84fd038e 0xa4c22285db001e)) (q (w 0x5e40608441087e 0x1d3410e84b3033a 0x2f403b8031032e 0xfe00184430902) (w 0x354046834100c9 0x343c9829900ba 0x49c11d800b07c6 0x9540de80f115d2))) (q (q (w 0xfc0ec803904b2 0x12cc3a6803b0e36 0xc40bc8197033a 0x1b2c3e484c304d2) (w 0x3c18a81110b4a 0x177c3ae85db092e 0x13243db82b50f7e 0x110421f82930a0a)) (q (w 0x120405e844300ee 0x44018400b8006 0x1dc45d082630036 0x1cd414980c10016) (w 0x10fc007875d0f9a 0x110c03b8441088a 0x2c9c0018481017a 0x120405e844300ee))))) (q (q (q (q (w 0x110c03b898d0006 0x2e0018481017a 0xa6402e807f10b5 0x3603485df0bb6) (w 0x241c1fa85090125 0x1edc00687930972 0x65c3a6819d0e36 0x1dc4bd800b02f2)) (q (w 0x3c0018481017a 0xda425b89e88023 0x343c980111236 0x3c18a897b0f6e) (w 0x1d340bc80770016 0x1c6c24080bd032e 0x40a006c003033a 0x12ec0078315131a))) (q (q (w 0x345128291125e 0x120400580bd00ee 0x19844a8400d8006 0x7643e9814314a6) (w 0xc240800f062a 0x3400589c111ce 0x14e42a182f48023 0x2454982850bae)) (q (w 0xc240800f062a 0x1dc2004c00d0016 0x1e4a00dc73501ee 0x1d7445e87b70532) (w 0x1411f81a3021a 0x24e433085a3072a 0x3405e85df050a 0xc54240804d0022)))) (q (q (q (w 0x36c001819d001e 0x18ac3228069132e 0xb3c19d8129137a 0x5e402f871b0162) (w 0x2f400d800f0bbe 0x674008800b0902 0x54400480030336 0x24e41ca85a2800b)) (q (w 0x13400682750f26 0xc00783150902 0x144c887b70532 0x36c00d871b132e) (w 0x177c007805f0012 0x5440058481017a 0x674008819b02f2 0x26d400140058006))) (q (q (w 0x25441cd853c8013 0x2400f401b81b6 0xc240800d000a 0x246c03983f8803f) (w 0x7c017839500f2 0x25ec00484c90036 0xc540cd8011000a 0xc240800d001e)) (q (w 0x32002c1510016 0x1d32004c00b1086 0xc0048197000a 0x2614285d6800b) (w 0x1c9a005c1f90005 0x5c241819b0122 0x3600b8179153e 0x131c01b89450ee1)))))) (q (q (q (q (q (w 0xb3c3df8b6d1016 0x2714433803d06f6 0x1f3439a843301f2 0x20c444486ed018e) (w 0x1a4006862710ca 0x1400787a10e36 0x17bc005819d0336 0xc05e80170906)) (q (w 0x4f4536882c801b 0x36002800d026a 0x1e4c3d080d50059 0x1f3439a871b0f7e) (w 0x66c002800f0a6a 0x15c4241800b033a 0x17bc00184af0432 0x1efa008c00d00ee))) (q (q (w 0x1f3439a87a1138a 0x42c00c401b9112 0x14d400d86270046 0x1c410e857103b2) (w 0x120c25780110eba 0x5e4002800f0bde 0xc0ce819b032e 0x3403b85df0016)) (q (w 0xb6c01587be8023 0x1f3439a871b0f42 0x66c0bc8005001e 0x177c0058003033a) (w 0x26445804019801a 0x4403b821d0032 0x10b4334400d801a 0x1743c940118862)))) (q (q (q (w 0x1b942eb87b70002 0xb3c02f83150a72 0x1efc07c817912a6 0x3c2ef87c50842) (w 0x67438d80050f42 0xc0cd87350016 0x1efc01a8285001a 0x3400787c50842)) (q (w 0x66c39a819d0e36 0x177c00287a10006 0xd0c00840198016 0x3e416b80890162) (w 0x12b409185d68023 0x2dec3df85470be2 0x642ae85f90022 0x1e8454f86270da2))) (q (q (w 0x3c2ef87350e36 0x66c0bc8005092e 0x170c0058003033a 0x12b40044011801a) (w 0x4405e800d0006 0x4c2004c00d0a72 0x33431389570796 0x35407c8a9f05ae)) (q (w 0x2f4c3d087930f7e 0x120c00b80090e6a 0x140078011017a 0x2c001819b02f2) (w 0x24034871a8013 0xc0ce800b001e 0x8840408a048013 0x24001805906da))))) (q (q (q (q (w 0x75408c875c8017 0x226438d803100d6 0x18c0058009001e 0x1ac42f875c801b) (w 0x2c006871b00ee 0x2e0318009001e 0x3610988df0511 0x2c05e85ef00c6)) (q (w 0x1c43a640118012 0x121c00780110eba 0x2e001800b017a 0x28140f081e307f5) (w 0x24001836d0442 0x2c2c2f789ca8023 0x78c44c86570ae2 0xf200cc21d0512))) (q (q (w 0x2419b401b8266 0x6ec4c68100803f 0x6c342860d0396 0x20b4005800f013a) (w 0xcf410e828904ba 0x1d7400187a10032 0x27c43b88a13003e 0x1400486571132)) (q (w 0xb5c4c687be8057 0x3c00287a10056 0xb5c45787be8057 0x37c3a6402d859e) (w 0xbe34287f7009e 0xbc04e802d0f41 0x1d742f78487011e 0x6419e801f0056)))) (q (q (q (w 0x195c4f8821d0512 0x2c0028003001e 0x1efa008c0110012 0xb3c16b80198e42) (w 0x1c6200fc381012e 0x1e82015c74b13d6 0x1e4c0158135003e 0x314063888910ca)) (q (w 0x5c12c8b6d01e2 0x1dc05e8483090e 0x1fec0ef813515da 0x2fb41348b090512) (w 0x440028003001e 0x219c003401f8012 0x31c43287930702 0x2db40628889090e))) (q (q (w 0x20b4008808b0906 0x5c002801f0b86 0x3c45a040078006 0x62015c0970092) (w 0x77c0ee802b059e 0x1c13982891612 0x222400483810066 0x170c4168793018a)) (q (w 0x120c00b808b16da 0x14008801f0006 0x1d3400287a1001e 0x1c62003c003090e) (w 0x1e4c003874b020e 0x120c5b680c710ca 0x22c0018017090e 0x7c2e1882d0022)))))))) (q (q (q (q (q (w 0x7ba003c00f000a 0x2fc3df85670a56 0x1b1c3228349041a 0x1f1438d877111ca) (w 0x1e84313862b1016 0x22c18a805b0172 0x35408f85c3105a 0xae167811c8033)) (q (w 0x1e4a016c35b0f31 0x5c241800b0032 0x1400f80110006 0x121c3a68007001e) (w 0x2413240078006 0xbe00482e08033 0x1e1c387802d0f39 0x12c0be8708805b))) (q (q (w 0x1a04432802d153e 0x170c41680c9018e 0x1c141ad872c8063 0x1a0439380338e62) (w 0xbc40580c90062 0x120c005800f0e9a 0x20b4008808b090e 0x64002801f0b86)) (q (w 0xc00b80070eba 0x7400a87b4805f 0x36200ac31506b6 0x543a487c302fa) (w 0x1c240688718802b 0xb43c98033002a 0x20c444486ed0d02 0x170c41680c50192)))) (q (q (q (w 0x640178b6d05c2 0x1400780070eba 0x120c00f800b0012 0x22c0018017090e) (w 0x20c405040078022 0x5606286ed1112 0x202c2e1882d0116 0xbcc146896a803b)) (q (w 0x279426488af00aa 0x1d40d68239003a 0x7840ea800d0402 0xc5410b86dd0032) (w 0x5c24185ef001e 0x7c2e180110006 0x360048007000a 0x29400980470131))) (q (q (w 0xb3c04e833d014e 0x86c14481e1115e 0xb2c0034013862a 0x1a0400983b88033) (w 0x2c06280c91062 0xc00b84870bde 0x170c41680110116 0x1d740048007000a)) (q (w 0x64007801f001a 0x34c16786e4800f 0x1f426380250a56 0x1dc439a8a1b0866) (w 0x1d34003880b0f42 0x22c00184870906 0x1d7400285c30022 0x1e00c801f001a))))) (q (q (q (w 0x640038b6d0029 0x142e1808b105a 0x5c241801f0022 0x363e680078006) (w 0x9d4228824b0511 0xc004800d1086 0x660048052802b 0x6438d84210f7d)) (q (w 0x1d343d087c50e6a 0x121c00880050f9a 0x3c0038003002e 0x254c0dc802a803b) (w 0x1c6c106817d0042 0x1dc439a80191436 0x202c3e6874d0f8a 0x120c00f8011000a))) (w 0x1c0018017090e 0x8600e8015001e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(1,224),(2,219),(3,1826941),(4,161),(5,15),(6,2064607),(7,78),(8,241),(9,6774914138109169852569160379916302),(10,1982687),(11,15101321279),(12,2072721),(13,302085178237151676367408152590),(14,15705301148),(15,187),(16,122606016454703),(17,10551816850933027127310),(19,139103321718941),(20,264946674421302480245042307086),(26,16980525291),(33,12765696388745191374874),(43,14508844018487257410519054),(44,16107315329),(47,131951059673167),(59,16913399937),(66,16980385949),(94,1818752),(99,1927611017446998078),(117,8043618117555973234715),(142,1094503917571096746),(231,594279229125654107153075798160),(354,12322888959833724805134),(446,27506272503542194532073478),(802,3481903),(804,3547439),(833,3514703),(867,3481969),(1046,138553096355963),(1071,16979976352),(1092,3416411),(1193,279798327893830694733579763729),(1224,15772475614),(1227,198094285153421644000561152017),(1293,981870484633411611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1305694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x14ac2b284d90f6d 0x1914292811d03e6 0x18ac16781b90d8e 0x8c4a9899700ae) (w 0x3aa011c20d0692 0x8c3e240259436 0x44005817d004a 0x540018017003e)) (q (w 0x3c2f78005003a 0xc243874d0e6a 0x1a0c00940158e36 0x5c243800b018e) (w 0x3c2f781e90006 0x4e004801100b2 0x5400980191059 0x7c002801d0042))) (q (q (w 0x1d7442f800c8027 0x1f32006c0090026 0xc0068007010a 0x1dc0138002800f) (w 0x240088007017a 0x10c0d3837c801b 0x19f4324888903e6 0xad43c982c50d0a)) (q (w 0x6c0e782d905a2 0x1edc2eb84230002 0xa43df8991006a 0xa243ae81df0412) (w 0x1cd407d827510be 0x1dc02f800d0ee2 0x17642ef80590f42 0x4400f8007017a)))) (w 0xc00280090016 0xf062a 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h60 h91 h92 h96 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u86 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u90 90) u114 114)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have good : Claims4 f s1305694 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1177 u95 95),Z2282,Z3325⟩,⟨Z335,(R (R Z1574 u27 27) u32 32),(R u127 Z2411 127),Z3684⟩,⟨Z632,(R u34 Z1918 34),Z2654,Z3886⟩,⟨(R u12 Z782 12),Z2076,Z2934,Z4111⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1228 96),(R Z2328 u125 125),Z3456⟩,⟨Z400,Z1777,Z2458,Z3760⟩,⟨Z659,Z1987,(R Z2748 u125 125),Z3943⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R Z2115 u97 97),(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z1447,Z2357,Z3536⟩,⟨Z455,(R u98 Z1836 98),Z2488,Z3823⟩,⟨Z700,Z2015,(R u86 Z2795 86),Z3971⟩,⟨(R u86 Z1051 86),Z2166,(R u63 Z3140 63),Z4161⟩⟩,⟨⟨(R Z295 u66 66),Z1507,Z2377,Z3613⟩,⟨Z556,(R Z1877 u33 33),(R Z2615 u55 55),Z3854⟩,⟨Z751,Z2047,(R Z2880 u55 55),Z4053⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2217 u123 123),(R u63 Z3237 63),(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,Z2295,Z3335⟩,⟨Z343,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u127 Z2420 127),Z3706⟩,⟨Z645,(R u98 Z1936 98),(R (R (R Z2697 u84 84) u114 114) u124 124),Z3902⟩,⟨(R u12 Z790 12),(R Z2088 u33 33),Z2948,Z4115⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1259 u17 17) u27 27),Z2333,Z3463⟩,⟨Z406,Z1789,Z2462,Z3764⟩,⟨Z665,Z1996,(R Z2752 u125 125),Z3951⟩,⟨(R (R Z941 u17 17) u27 27),(R u34 Z2125 34),(R u63 Z3030 63),Z4137⟩⟩,⟨⟨(R u65 Z237 65),Z1471,Z2362,Z3543⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u98 Z1840 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z720,Z2021,(R u127 Z2837 127),Z3977⟩,⟨(R u86 Z1058 86),Z2180,Z3200,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z309,(R u96 (R u86 Z1528 86) 96),Z2381,Z3635⟩,⟨(R u12 Z569 12),Z1892,Z2630,Z3868⟩,⟨Z759,Z2054,(R Z2884 u55 55),Z4059⟩,⟨Z1129,(R Z2222 u123 123),(R u63 Z3243 63),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1208 u22 22) u32 32),Z2302,Z3375⟩,⟨Z348,(R u98 Z1739 98),(R u127 Z2427 127),Z3733⟩,⟨Z650,(R u98 Z1944 98),(R Z2721 u55 55),Z3909⟩,⟨(R u96 Z806 96),Z2094,(R (R Z2961 u123 123) u125 125),Z4121⟩⟩,⟨⟨Z194,Z1280,Z2338,Z3488⟩,⟨(R u1 Z421 1),(R Z1795 u97 97),Z2472,Z3789⟩,⟨Z669,Z2005,(R (R Z2779 u22 22) u50 50),Z3957⟩,⟨(R u91 Z963 91),(R u98 Z2145 98),(R u63 Z3126 63),Z4153⟩⟩,⟨⟨Z247,Z1490,Z2367,Z3561⟩,⟨(R u12 Z516 12),Z1854,Z2596,Z3835⟩,⟨Z724,Z2031,(R u127 Z2846 127),Z4018⟩,⟨(R Z1075 u81 81),Z2191,(R (R Z3224 u125 125) u128 128),(R Z1075 u81 81)⟩⟩,⟨⟨Z320,Z1536,(R u63 Z2390 63),Z3644⟩,⟨Z618,(R Z1899 u97 97),Z2639,Z3878⟩,⟨(R Z773 u95 95),Z2059,(R Z2909 u128 128),(R (R Z4063 u60 60) u124 124)⟩,⟨(R Z1153 u55 55),(R u12 Z2241 12),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1217 96),(R Z2323 u125 125),Z3437⟩,⟨Z352,Z1763,Z2446,Z3741⟩,⟨Z654,(R Z1979 u55 55),Z2727,Z3915⟩,⟨(R u96 Z817 96),Z2106,Z2972,Z4127⟩⟩,⟨⟨(R u1 Z211 1),(R u92 (R u91 Z1369 91) 92),Z2343,Z3496⟩,⟨(R u65 Z447 65),(R u98 Z1826 98),(R Z2482 u128 128),Z3806⟩,⟨Z680,Z2009,(R u86 Z2788 86),Z3963⟩,⟨Z1023,(R u98 Z2157 98),(R u63 Z3136 63),Z4157⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1497 u95 95) u125 125),Z2371,Z3595⟩,⟨(R u91 Z550 91),Z1867,Z2604,Z3847⟩,⟨Z747,Z2042,(R u127 Z2852 127),Z4025⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2198,(R u63 Z3232 63),(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z331,(R u86 Z1546 86),(R u63 Z2398 63),Z3670⟩,⟨Z622,Z1905,(R Z2645 u123 123),Z3882⟩,⟨Z777,Z2063,Z2915,Z4105⟩,⟨Z1167,(R (R Z2273 u76 76) u124 124),(R (R Z3290 u32 32) u60 60),Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1179 u95 95),Z2283,Z3327⟩,⟨Z336,(R u96 (R u92 Z1643 92) 96),(R u127 Z2414 127),Z3686⟩,⟨Z633,(R u34 Z1922 34),(R (R Z2673 u50 50) u60 60),Z3891⟩,⟨(R u12 Z784 12),Z2077,Z2935,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2329,Z3458⟩,⟨Z402,Z1779,Z2459,Z3761⟩,⟨Z660,Z1988,Z2749,Z3945⟩,⟨Z917,(R Z2116 u97 97),(R (R (R Z3015 u90 90) u114 114) u124 124),Z4132⟩⟩,⟨⟨(R u65 Z231 65),Z1455,Z2358,Z3538⟩,⟨Z459,(R u98 Z1837 98),Z2499,Z3826⟩,⟨Z701,Z2018,(R u86 Z2799 86),Z3972⟩,⟨(R u86 Z1052 86),Z2170,Z3177,Z4162⟩⟩,⟨⟨Z300,Z1510,Z2378,Z3620⟩,⟨(R u91 Z557 91),Z1880,(R Z2616 u55 55),Z3856⟩,⟨Z752,Z2051,(R Z2881 u55 55),Z4054⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2219 u123 123),(R u63 Z3239 63),(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1188,Z2297,Z3337⟩,⟨Z344,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2422 127),Z3716⟩,⟨Z646,(R u98 Z1937 98),(R (R (R Z2699 u84 84) u114 114) u124 124),Z3906⟩,⟨Z792,(R Z2089 u33 33),Z2958,Z4118⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R u91 Z1273 91),Z2335,Z3464⟩,⟨(R u1 Z408 1),Z1790,Z2463,Z3774⟩,⟨Z666,Z1997,Z2753,Z3952⟩,⟨(R u91 Z960 91),(R u34 Z2126 34),(R u63 Z3035 63),Z4138⟩⟩,⟨⟨(R u65 Z238 65),Z1472,Z2363,Z3547⟩,⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R u98 Z1841 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z721,Z2025,(R u127 Z2840 127),Z3978⟩,⟨(R u86 Z1059 86),Z2184,Z3201,Z4166⟩⟩,⟨⟨Z310,(R u96 Z1529 96),Z2382,Z3637⟩,⟨(R (R u12 Z588 12) u28 28),Z1893,Z2632,Z3873⟩,⟨Z761,Z2055,Z2889,Z4060⟩,⟨Z1132,Z2223,(R u63 Z3246 63),Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 (R u86 Z1210 86) 96),Z2309,Z3395⟩,⟨Z349,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2428 127),Z3735⟩,⟨Z651,(R u98 Z1948 98),(R Z2722 u55 55),Z3912⟩,⟨Z807,Z2096,(R Z2962 u123 123),(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1286 u81 81) u90 90),Z2339,Z3489⟩,⟨(R u1 Z426 1),(R Z1796 u97 97),Z2474,Z3794⟩,⟨Z670,Z2006,Z2781,Z3958⟩,⟨(R (R Z966 u81 81) u84 84),(R u98 Z2148 98),(R u63 Z3127 63),Z4154⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R Z1494 u95 95),Z2368,Z3589⟩,⟨(R u12 Z517 12),Z1855,Z2598,Z3837⟩,⟨Z735,Z2039,(R u127 Z2847 127),Z4022⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2193,(R (R Z3225 u125 125) u128 128),(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z328,(R u96 (R u86 Z1540 86) 96),(R u63 Z2392 63),Z3649⟩,⟨Z619,(R Z1900 u97 97),(R Z2641 u123 123),Z3879⟩,⟨(R Z774 u95 95),Z2060,(R Z2910 u128 128),Z4064⟩,⟨(R Z1154 u55 55),Z2250,(R u63 Z3266 63),(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u86 Z1222 86) 96),Z2324,Z3439⟩,⟨Z353,Z1764,Z2449,Z3756⟩,⟨Z656,(R Z1982 u55 55),Z2738,(R (R Z3916 u60 60) u124 124)⟩,⟨(R u96 Z819 96),Z2109,(R (R Z2989 u50 50) u60 60),Z4128⟩⟩,⟨⟨(R u1 Z212 1),(R u92 (R u91 Z1370 91) 92),Z2344,Z3500⟩,⟨(R u65 Z449 65),(R u98 Z1827 98),(R Z2484 u128 128),Z3808⟩,⟨Z694,Z2010,(R u86 Z2789 86),Z3965⟩,⟨Z1038,(R u98 Z2158 98),(R u63 Z3137 63),Z4158⟩⟩,⟨⟨Z288,(R (R Z1499 u95 95) u125 125),Z2374,Z3596⟩,⟨Z551,Z1868,Z2609,Z3848⟩,⟨Z748,Z2044,Z2855,Z4030⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2200,(R u63 Z3233 63),(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z332,(R u63 Z1568 63),(R u63 Z2399 63),Z3680⟩,⟨Z628,(R u34 Z1906 34),(R Z2646 u123 123),Z3883⟩,⟨(R u12 Z778 12),Z2064,Z2922,Z4108⟩,⟨Z1168,(R (R Z2274 u76 76) u124 124),Z3317,Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1180 u95 95),Z2286,Z3328⟩,⟨Z340,(R u96 (R u92 Z1644 92) 96),(R u127 Z2416 127),Z3688⟩,⟨Z634,(R u34 Z1924 34),Z2679,Z3896⟩,⟨Z786,Z2080,Z2938,Z4113⟩⟩,⟨⟨Z139,Z1241,Z2331,Z3460⟩,⟨Z403,Z1780,Z2460,Z3762⟩,⟨Z663,Z1990,(R Z2750 u125 125),Z3949⟩,⟨Z924,Z2117,(R (R (R Z3017 u90 90) u114 114) u124 124),Z4135⟩⟩,⟨⟨(R u65 Z232 65),Z1469,Z2359,Z3540⟩,⟨(R u12 Z472 12),(R u98 Z1838 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3827⟩,⟨Z713,Z2019,(R Z2800 u114 114),Z3975⟩,⟨(R u86 Z1053 86),Z2173,Z3198,(R (R Z4163 u60 60) u124 124)⟩⟩,⟨⟨Z304,Z1519,Z2379,Z3632⟩,⟨(R u91 Z558 91),Z1886,(R Z2620 u55 55),Z3861⟩,⟨Z754,Z2052,(R Z2882 u55 55),Z4055⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2220 u123 123),(R u63 Z3240 63),(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨Z88,Z1192,Z2299,Z3339⟩,⟨Z345,(R u98 Z1735 98),(R u127 Z2424 127),Z3719⟩,⟨Z647,(R u98 Z1942 98),Z2700,Z3907⟩,⟨(R u12 Z795 12),Z2091,(R (R Z2959 u123 123) u125 125),Z4119⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R u91 Z1274 91),Z2336,Z3465⟩,⟨(R u1 Z414 1),Z1791,Z2465,Z3784⟩,⟨Z667,Z2000,Z2755,Z3955⟩,⟨(R u91 Z961 91),(R u34 Z2134 34),(R (R Z3042 u27 27) u60 60),(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z1473,Z2364,Z3553⟩,⟨Z512,Z1850,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3832⟩,⟨Z722,Z2027,(R u127 Z2841 127),(R (R Z3979 u60 60) u124 124)⟩,⟨Z1063,Z2185,Z3220,(R (R Z4167 u60 60) u124 124)⟩⟩,⟨⟨Z317,(R u96 Z1530 96),(R u63 Z2385 63),Z3639⟩,⟨(R (R u12 Z590 12) u28 28),Z1894,Z2633,Z3874⟩,⟨Z763,Z2057,(R Z2906 u128 128),Z4061⟩,⟨Z1141,(R u12 Z2230 12),(R u63 (R Z3247 u55 55) 63),Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u86 Z1212 86),Z2311,Z3399⟩,⟨Z350,Z1746,Z2430,Z3738⟩,⟨Z652,Z1958,(R Z2724 u55 55),Z3913⟩,⟨(R u96 Z811 96),Z2102,(R (R Z2964 u123 123) u125 125),Z4123⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1293 18),Z2341,Z3491⟩,⟨(R u65 Z443 65),Z1799,Z2476,Z3801⟩,⟨Z671,Z2007,(R u86 Z2783 86),(R (R Z3959 u60 60) u124 124)⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),(R u63 Z3128 63),Z4155⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1495 u95 95) u125 125),Z2369,Z3591⟩,⟨(R u12 Z519 12),Z1860,Z2602,Z3839⟩,⟨Z745,Z2040,(R u127 Z2849 127),Z4023⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2195,(R (R Z3226 u125 125) u128 128),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z329,(R u96 (R u86 Z1541 86) 96),(R u63 Z2394 63),Z3651⟩,⟨Z620,(R Z1901 u97 97),(R Z2642 u123 123),Z3880⟩,⟨(R Z775 u95 95),Z2061,(R Z2911 u128 128),Z4103⟩,⟨(R Z1155 u55 55),Z2254,(R u63 Z3267 63),(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 (R u86 Z1223 86) 96),(R Z2325 u125 125),Z3445⟩,⟨Z377,(R Z1768 u33 33),Z2456,Z3758⟩,⟨Z657,(R Z1983 u55 55),Z2739,Z3917⟩,⟨(R u96 Z823 96),(R Z2112 u97 97),(R (R Z2991 u50 50) u60 60),Z4129⟩⟩,⟨⟨(R u1 Z213 1),(R u92 (R u91 Z1375 91) 92),Z2345,Z3521⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),(R Z2485 u128 128),Z3809⟩,⟨Z695,Z2011,Z2793,Z3969⟩,⟨Z1039,(R u98 Z2160 98),(R u63 Z3138 63),Z4159⟩⟩,⟨⟨(R u86 Z289 86),Z1500,Z2375,Z3601⟩,⟨(R u91 Z554 91),Z1872,Z2610,Z3849⟩,⟨Z749,Z2045,Z2859,(R (R Z4032 u60 60) u124 124)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2205,(R u63 Z3235 63),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z333,(R u63 Z1569 63),(R u63 Z2401 63),Z3682⟩,⟨Z630,(R u34 Z1910 34),Z2647,Z3884⟩,⟨Z779,Z2065,Z2928,Z4109⟩,⟨Z1174,(R (R Z2275 u76 76) u124 124),Z3318,Z1174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1181 u95 95),Z2293,Z3331⟩,⟨Z341,(R u96 (R u92 Z1649 92) 96),(R u127 Z2418 127),Z3697⟩,⟨Z643,(R u98 Z1932 98),(R (R (R Z2695 u84 84) u114 114) u124 124),Z3897⟩,⟨(R u12 Z788 12),(R Z2086 u33 33),Z2946,Z4114⟩⟩,⟨⟨Z141,(R (R Z1256 u17 17) u27 27),Z2332,Z3462⟩,⟨Z405,Z1781,Z2461,Z3763⟩,⟨Z664,Z1991,(R Z2751 u125 125),Z3950⟩,⟨Z936,(R u34 Z2119 34),(R u63 Z3029 63),Z4136⟩⟩,⟨⟨(R u65 Z233 65),Z1470,Z2361,Z3542⟩,⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R u98 Z1839 98),Z2525,Z3829⟩,⟨Z718,Z2020,(R u127 Z2834 127),Z3976⟩,⟨(R u86 Z1057 86),Z2174,Z3199,Z4164⟩⟩,⟨⟨Z308,(R (R Z1526 u22 22) u32 32),Z2380,Z3633⟩,⟨(R Z560 u76 76),Z1888,Z2624,Z3866⟩,⟨Z755,Z2053,(R Z2883 u55 55),Z4056⟩,⟨(R u86 Z1126 86),(R Z2221 u123 123),(R u63 Z3242 63),(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1201,Z2300,Z3341⟩,⟨Z346,(R u98 Z1736 98),(R u127 Z2425 127),Z3722⟩,⟨Z648,(R u98 Z1943 98),Z2710,Z3908⟩,⟨Z805,Z2093,(R (R Z2960 u123 123) u125 125),Z4120⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R u91 Z1277 91),Z2337,Z3467⟩,⟨(R u1 Z417 1),Z1792,Z2470,Z3787⟩,⟨Z668,Z2003,Z2767,Z3956⟩,⟨Z962,(R u34 Z2137 34),(R u63 Z3125 63),Z4140⟩⟩,⟨⟨Z244,Z1479,Z2365,Z3560⟩,⟨(R u12 Z513 12),Z1852,Z2594,Z3833⟩,⟨Z723,Z2028,(R u127 Z2843 127),Z3980⟩,⟨Z1069,Z2186,Z3222,Z1069⟩⟩,⟨⟨Z319,(R u86 Z1535 86),(R u63 Z2388 63),Z3641⟩,⟨(R (R u12 Z591 12) u28 28),Z1898,Z2636,Z3875⟩,⟨(R Z771 u95 95),Z2058,(R Z2907 u128 128),Z4062⟩,⟨(R Z1151 u55 55),(R u12 Z2236 12),(R u127 Z3260 127),(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1216 96),Z2320,Z3434⟩,⟨Z351,Z1751,Z2435,Z3739⟩,⟨Z653,Z1959,(R Z2726 u55 55),Z3914⟩,⟨(R u96 Z813 96),Z2103,Z2965,Z4124⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),Z2342,Z3495⟩,⟨(R u65 Z446 65),(R u34 Z1810 34),Z2479,Z3803⟩,⟨Z679,Z2008,Z2787,Z3960⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),(R u63 Z3135 63),(R (R Z4156 u60 60) u124 124)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1496 u95 95) u125 125),Z2370,Z3594⟩,⟨(R u12 Z521 12),Z1866,Z2603,Z3841⟩,⟨Z746,Z2041,(R u127 Z2850 127),Z4024⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2196,(R (R Z3227 u125 125) u128 128),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z330,(R u96 Z1542 96),(R u63 Z2396 63),Z3661⟩,⟨Z621,(R Z1903 u97 97),(R Z2644 u123 123),Z3881⟩,⟨(R Z776 u95 95),Z2062,Z2912,Z4104⟩,⟨Z1161,(R (R Z2272 u76 76) u124 124),(R u63 Z3272 63),Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u86 Z1224 86),(R Z2326 u125 125),Z3452⟩,⟨Z388,(R Z1770 u33 33),Z2457,Z3759⟩,⟨Z658,(R Z1984 u55 55),(R Z2747 u125 125),Z3940⟩,⟨(R Z825 u76 76),(R Z2114 u97 97),Z2997,Z4130⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2356,Z3524⟩,⟨(R u65 Z452 65),(R u98 Z1829 98),(R Z2486 u128 128),Z3817⟩,⟨Z699,Z2013,(R u86 Z2794 86),Z3970⟩,⟨(R (R Z1044 u17 17) u22 22),(R u98 Z2161 98),(R u63 Z3139 63),(R (R Z4160 u60 60) u124 124)⟩⟩,⟨⟨(R u86 Z293 86),Z1506,Z2376,Z3606⟩,⟨(R u91 Z555 91),(R Z1874 u33 33),Z2614,Z3850⟩,⟨Z750,Z2046,Z2871,Z4033⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2211,(R u63 Z3236 63),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z334,(R u63 Z1573 63),(R u63 Z2402 63),Z3683⟩,⟨Z631,(R u34 Z1911 34),Z2653,Z3885⟩,⟨Z781,Z2067,Z2933,Z4110⟩,⟨(R Z1176 u95 95),Z2276,Z3321,(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
