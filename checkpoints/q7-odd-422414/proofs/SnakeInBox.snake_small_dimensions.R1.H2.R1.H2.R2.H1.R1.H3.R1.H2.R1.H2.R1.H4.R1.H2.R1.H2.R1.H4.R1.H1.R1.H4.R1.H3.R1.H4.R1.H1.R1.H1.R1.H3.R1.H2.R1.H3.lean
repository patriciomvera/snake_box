import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 155655) (lf 16711491737) (lf 202317119488048) (lf 155655)) (node (lf 47832447049751) (lf 118210990497927) (lf 3522847) (lf 47832447049751)) (node (lf 8117414157133615890572) (lf 14295916693) (lf 3482023) (lf 8117414157133615890572)) (node (lf 11879686315) (lf 139103322218715) (lf 123157785346106) (lf 11879686315))) (node (node (lf 13356032135) (lf 103366643826842) (lf 136905641320629) (lf 13356032135)) (node (lf 7895918115861830975622) (lf 630859) (lf 3391803) (lf 7895918115861830975622)) (node (lf 53328528793629) (lf 118761685926038) (lf 1245208) (lf 53328528793629)) (node (lf 532529) (lf 9298167940976811344028) (lf 133055537627226) (lf 532529))) (node (node (lf 95118293049483) (lf 103916399665309) (lf 2039929) (lf 95118293049483)) (node (lf 50031738707979) (lf 15906480269) (lf 3359055) (lf 50031738707979)) (node (lf 123708011454621) (lf 123709622509721) (lf 105563317338136) (lf 123708011454621)) (node (lf 4094074931) (lf 23757471843) (lf 4094074931) (lf 4094074931))) (node (node (lf 10403111059) (lf 175926223011888) (lf 139104060407996) (lf 10403111059)) (node (lf 6862900449933387776138) (lf 12470512451469814947858) (lf 3514795) (lf 6862900449933387776138)) (node (lf 100066833784966) (lf 1558295504352788506) (lf 105563719991326) (lf 100066833784966)) (node (lf 12282290327) (lf 6644391979) (lf 12282290327) (lf 12282290327)))) (node (node (node (lf 1204363) (lf 1116998272785121432) (lf 133605898215603) (lf 1204363)) (node (lf 118208171548823) (lf 7047094345) (lf 3326245) (lf 118208171548823)) (node (lf 1288047087694594062) (lf 16443482325) (lf 3211639) (lf 1288047087694594062)) (node (lf 11879686285) (lf 139103053766861) (lf 117660629778496) (lf 11879686285))) (node (node (lf 1812062219) (lf 35738222026781) (lf 139104933028021) (lf 1812062219)) (node (lf 14563877013) (lf 14631403723) (lf 3350935) (lf 14563877013)) (node (lf 35736342732825) (lf 53332287348809) (lf 1523770) (lf 35736342732825)) (node (lf 12886352040) (lf 1843297) (lf 138553498501216) (lf 12886352040))) (node (node (lf 112161729912970) (lf 139100906021021) (lf 16712114393) (lf 112161729912970)) (node (lf 120407194837147) (lf 183623811121166) (lf 3539279) (lf 120407194837147)) (node (lf 1008911880453062808) (lf 136904298930389) (lf 136349643374616) (lf 1008911880453062808)) (node (lf 16443154611) (lf 1908935) (lf 16443154611) (lf 16443154611))) (node (node (lf 14161240211) (lf 12953559217) (lf 3195139) (lf 14161240211)) (node (lf 8043618171440365453450) (lf 133605361377491) (lf 3342691) (lf 8043618171440365453450)) (node (lf 7046832169) (lf 120960977617050) (lf 138549069316126) (lf 7046832169)) (node (lf 16711606453) (lf 199018181902378) (lf 16711606453) (lf 16711606453)))) (node (node (node (lf 2617434119) (lf 1414163272303001626) (lf 1099011914909499570) (lf 2617434119)) (node (lf 100615985488019) (lf 15638012103) (lf 3359023) (lf 100615985488019)) (node (lf 88521357615247) (lf 5973401623) (lf 3219847) (lf 88521357615247)) (node (lf 15906218125) (lf 123709890928797) (lf 136352327729216) (lf 15906218125))) (node (node (lf 11476770955) (lf 68723570860061) (lf 1135043461982617780) (lf 11476770955)) (node (lf 50029859676187) (lf 14027432139) (lf 3506497) (lf 50029859676187)) (node (lf 88521357631641) (lf 53332287332377) (lf 1835104) (lf 88521357631641)) (node (lf 133603213615283) (lf 1585320401054597152) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 9597698182) (lf 139101174472877) (lf 1711436585663037532) (lf 9597698182)) (node (lf 120409073885339) (lf 663629) (lf 3473755) (lf 120409073885339)) (node (lf 1417385) (lf 123709622395033) (lf 102265050841116) (lf 1417385)) (node (lf 12685058197) (lf 1630375) (lf 12685058197) (lf 12685058197))) (node (node (lf 954862087250813074) (lf 178126521466952) (lf 3482023) (lf 954862087250813074)) (node (lf 121508719730843) (lf 981902380739747986) (lf 3391851) (lf 121508719730843)) (node (lf 1908905) (lf 68725987057755) (lf 119858981978166) (lf 1908905)) (node (lf 12282306713) (lf 139104127393965) (lf 12282306713) (lf 12282306713)))) (node (node (node (lf 11208351879) (lf 103916399648923) (lf 68727329415253) (lf 11208351879)) (node (lf 118208171532423) (lf 14027399305) (lf 3522863) (lf 118208171532423)) (node (lf 87421510402190) (lf 119311441649815) (lf 3473789) (lf 87421510402190)) (node (lf 166029477330958) (lf 139103053717661) (lf 133055269191766) (lf 166029477330958))) (node (node (lf 11476885643) (lf 106115557187765) (lf 942167) (lf 11476885643)) (node (lf 32437673615371) (lf 15906513101) (lf 3293509) (lf 32437673615371)) (node (lf 123705863954585) (lf 136903762043093) (lf 85772107743256) (lf 123705863954585)) (node (lf 133603213598867) (lf 123709823778976) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 3422773267) (lf 7084401006900703232156) (lf 139104664395965) (lf 3422773267)) (node (lf 120407194820747) (lf 14027423944) (lf 3375457) (lf 120407194820747)) (node (lf 1368103) (lf 1794139) (lf 136349911810076) (lf 1368103)) (node (lf 3691405335) (lf 1621361843598065704) (lf 3691405335) (lf 3691405335))) (node (node (lf 17044108140551) (lf 14228750536) (lf 3359007) (lf 17044108140551)) (node (lf 8117288054694580748428) (lf 6241853525) (lf 3285391) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 68725987057741) (lf 138550679928886) (lf 102815948431499)) (node (lf 16711590041) (lf 7315529777) (lf 16711590041) (lf 16711590041))))) (node (node (node (node (lf 141838208024582) (lf 864791196094234776) (lf 1990771) (lf 141838208024582)) (node (lf 118207768879251) (lf 14430036103) (lf 3178789) (lf 118207768879251)) (node (lf 1302559) (lf 14832836821) (lf 3506545) (lf 1302559)) (node (lf 12684992683) (lf 123709890977949) (lf 133053390143546) (lf 12684992683))) (node (node (lf 7305658333200028598407) (lf 103366643761306) (lf 139104664576213) (lf 7305658333200028598407)) (node (lf 7896026202252887867526) (lf 745547) (lf 3473723) (lf 7896026202252887867526)) (node (lf 35736342749209) (lf 118761685827734) (lf 1277980) (lf 35736342749209)) (node (lf 4362477609) (lf 9298167940976811278492) (lf 136354072559706) (lf 4362477609))) (node (node (lf 112710479093899) (lf 139100906021045) (lf 8121131097) (lf 112710479093899)) (node (lf 87421711769747) (lf 8707854109071898132620) (lf 3408207) (lf 87421711769747)) (node (lf 123708011454617) (lf 136903762043081) (lf 117657945423896) (lf 123708011454617)) (node (lf 7852236853) (lf 1982691) (lf 7852236853) (lf 7852236853))) (node (node (lf 12013723795) (lf 175926223011872) (lf 1139544861982818492) (lf 12013723795)) (node (lf 8043492070650799079562) (lf 120410953392339) (lf 3539297) (lf 8043492070650799079562)) (node (lf 1384489) (lf 121510733439179) (lf 119857371365406) (lf 1384489)) (node (lf 100617260679318) (lf 199018853187658) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 9799024774) (lf 1531963) (lf 134156727894226) (lf 9799024774)) (node (lf 100615582834823) (lf 7047159881) (lf 3211559) (lf 100615582834823)) (node (lf 1288047087694561294) (lf 14832803989) (lf 3309943) (lf 1288047087694561294)) (node (lf 15906250925) (lf 121510733389981) (lf 119859653066816) (lf 15906250925))) (node (node (lf 5033385995) (lf 68723839311931) (lf 1135043461982863540) (lf 5033385995)) (node (lf 7969714099905612644488) (lf 13691871370) (lf 3375425) (lf 7969714099905612644488)) (node (lf 53328528777241) (lf 66526963769431) (lf 1572928) (lf 53328528777241)) (node (lf 1466419) (lf 1585320401323098192) (lf 136355683172466) (lf 1466419))) (node (node (lf 1171471) (lf 106115557138589) (lf 16712016089) (lf 1171471)) (node (lf 102814874558611) (lf 183623408467982) (lf 3277139) (lf 102814874558611)) (node (lf 368681) (lf 123709622493337) (lf 138548666662936) (lf 368681)) (node (lf 1548469) (lf 1859783) (lf 1548469) (lf 1548469))) (node (node (lf 14161436819) (lf 12953559201) (lf 3293443) (lf 14161436819)) (node (lf 1286173) (lf 120410953375891) (lf 3309929) (lf 1286173)) (node (lf 1384615) (lf 120960977551514) (lf 102266795671606) (lf 1384615)) (node (lf 12953510057) (lf 1941613) (lf 12953510057) (lf 12953510057)))) (node (node (node (lf 4764917767) (lf 1414163272302936090) (lf 133605831098546) (lf 4764917767)) (node (lf 118208171532435) (lf 13490512009) (lf 3408175) (lf 118208171532435)) (node (lf 87971601793174) (lf 5839151127) (lf 3375485) (lf 87971601793174)) (node (lf 8707709976289488486540) (lf 139103322218701) (lf 138551351017536) (lf 8707709976289488486540))) (node (node (lf 10403045515) (lf 68723839311925) (lf 991347) (lf 10403045515)) (node (lf 50031738724379) (lf 14832738507) (lf 3522881) (lf 50031738724379)) (node (lf 106113677910173) (lf 53332287234073) (lf 1982578) (lf 106113677910173)) (node (lf 102816619585683) (lf 123709890961569) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 10604372106) (lf 139101174472861) (lf 1711436585663037500) (lf 10604372106)) (node (lf 102815008776339) (lf 663625) (lf 3490139) (lf 102815008776339)) (node (lf 1482921) (lf 136904298930329) (lf 105563585773596) (lf 1482921)) (node (lf 16443220149) (lf 127558517047462) (lf 16443220149) (lf 16443220149))) (node (node (lf 954862087519248530) (lf 1679561) (lf 3514795) (lf 954862087519248530)) (node (lf 121508719763613) (lf 1089988771796639890) (lf 3457387) (lf 121508719763613)) (node (lf 1400875) (lf 53332555816989) (lf 123157516910646) (lf 1400875)) (node (lf 16711606441) (lf 16913375436) (lf 16711606441) (lf 16711606441)))) (node (node (node (lf 13355835527) (lf 102816351084699) (lf 68727597867061) (lf 13355835527)) (node (lf 118209782210711) (lf 15638143177) (lf 3162419) (lf 118209782210711)) (node (lf 1318945) (lf 118211661586583) (lf 3506557) (lf 1318945)) (node (lf 166029074677774) (lf 139103053652125) (lf 136353804124246) (lf 166029074677774))) (node (node (lf 13624369291) (lf 106115557187757) (lf 942135) (lf 13624369291)) (node (lf 50029859659787) (lf 14027432077) (lf 3211591) (lf 50029859659787)) (node (lf 123708011454623) (lf 119311441764505) (lf 86871619387416) (lf 123708011454623)) (node (lf 837769598330101906) (lf 123709555343520) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 5570256915) (lf 9298023808193998979228) (lf 139104597410012) (lf 5570256915)) (node (lf 120409073901723) (lf 15034097868) (lf 3408225) (lf 120409073901723)) (node (lf 1324087979945549830) (lf 1558296054712647754) (lf 138548935098396) (lf 1324087979945549830)) (node (lf 3691307031) (lf 16712016073) (lf 3691307031) (lf 3691307031))) (node (node (lf 30238650343447) (lf 1630279) (lf 3408159) (lf 30238650343447)) (node (lf 8117414157133615939732) (lf 14564368595) (lf 3375473) (lf 8117414157133615939732)) (node (lf 11544125578) (lf 68725987057693) (lf 105565599039546) (lf 11544125578)) (node (lf 12953395353) (lf 202317388120144) (lf 12953395353) (lf 12953395353))))) (node (node (node (node (lf 1138823) (lf 1116998272919437480) (lf 134706483716307) (lf 1138823)) (node (lf 87421443301511) (lf 1646665) (lf 3195173) (lf 87421443301511)) (node (lf 10551681742394114621454) (lf 16443449557) (lf 3539313) (lf 10551681742394114621454)) (node (lf 15906218155) (lf 139103053766869) (lf 136351925076026) (lf 15906218155))) (node (node (lf 109962438312073) (lf 102816283967642) (lf 139104664576181) (lf 109962438312073)) (node (lf 7896026205551422750854) (lf 614411) (lf 3506491) (lf 7896026205551422750854)) (node (lf 53328528793625) (lf 118211594469526) (lf 1294366) (lf 53328528793625)) (node (lf 11879678120) (lf 9298154428528259072156) (lf 138553095848026) (lf 11879678120))) (node (node (lf 112711552966797) (lf 103916399599773) (lf 8121032793) (lf 112711552966797)) (node (lf 87421711769739) (lf 183623811153990) (lf 3457359) (lf 87421711769739)) (node (lf 1008894837821505688) (lf 119311441666201) (lf 119856968712216) (lf 1008894837821505688)) (node (lf 1482931) (lf 1908963) (lf 1482931) (lf 1482931))) (node (node (lf 14161207443) (lf 1441187618913386528) (lf 3162371) (lf 14161207443)) (node (lf 8043618172539944263826) (lf 133605092925651) (lf 3195235) (lf 8043618172539944263826)) (node (lf 3288670247) (lf 121510733439131) (lf 123155906297886) (lf 3288670247)) (node (lf 12953510069) (lf 199018853187626) (lf 12953510069) (lf 12953510069)))) (node (node (node (lf 2617368583) (lf 33539064422427) (lf 134156727894194) (lf 2617368583)) (node (lf 118207768879239) (lf 14027399367) (lf 3309863) (lf 118207768879239)) (node (lf 1288046537603203086) (lf 1761367) (lf 3342711) (lf 1288046537603203086)) (node (lf 12684992653) (lf 139103053766813) (lf 123158187999296) (lf 12684992653))) (node (node (lf 9597722763) (lf 68723570860085) (lf 1117027414004367540) (lf 9597722763)) (node (lf 1269787) (lf 1679437) (lf 3408193) (lf 1269787)) (node (lf 53330676293661) (lf 53332287348761) (lf 1753174) (lf 53330676293661)) (node (lf 11289920813158069854226) (lf 1585320401323098144) (lf 138555109113976) (lf 11289920813158069854226))) (node (node (lf 2080497671) (lf 139101174472885) (lf 136905574121688) (lf 2080497671)) (node (lf 120407060603027) (lf 1712209) (lf 3359067) (lf 120407060603027)) (node (lf 434217) (lf 136903762026649) (lf 86871887822876) (lf 434217)) (node (lf 1482901) (lf 1859751) (lf 1482901) (lf 1482901))) (node (node (lf 99516339658901) (lf 12953460897) (lf 3326211) (lf 99516339658901)) (node (lf 121506840682651) (lf 133605092909203) (lf 3342697) (lf 121506840682651)) (node (lf 1450153) (lf 120410617757850) (lf 105565330604086) (lf 1450153)) (node (lf 12953510041) (lf 1024109) (lf 12953510041) (lf 12953510041)))) (node (node (node (lf 9597689991) (lf 1414162721943142426) (lf 2007157) (lf 9597689991)) (node (lf 118209782145171) (lf 14564335817) (lf 3457327) (lf 118209782145171)) (node (lf 87971601793166) (lf 5839052823) (lf 3391869) (lf 87971601793166)) (node (lf 166029477363750) (lf 123709890863261) (lf 119861129461846) (lf 166029477363750))) (node (node (lf 11476787339) (lf 68723839311917) (lf 991319) (lf 11476787339)) (node (lf 32437673615379) (lf 15906480331) (lf 3178821) (lf 32437673615379)) (node (lf 123705863954589) (lf 66526963769369) (lf 2031736) (lf 123705863954589)) (node (lf 133603213631667) (lf 123709823844560) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10604372102) (lf 139100905971869) (lf 1711436585662906428) (lf 10604372102)) (node (lf 120407194820755) (lf 794705) (lf 3539291) (lf 120407194820755)) (node (lf 1482925) (lf 136903761928345) (lf 119857237147676) (lf 1482925)) (node (lf 1499191) (lf 1908841) (lf 1499191) (lf 1499191))) (node (node (lf 1237015) (lf 1745097) (lf 3547567) (lf 1237015)) (node (lf 121508719730829) (lf 1089990970819895442) (lf 3506539) (lf 121508719730829)) (node (lf 483371) (lf 68725718605853) (lf 133053121708086) (lf 483371)) (node (lf 16711606425) (lf 16913375404) (lf 16711606425) (lf 16711606425)))) (node (node (node (lf 11208417415) (lf 846779546229620890) (lf 139104933028083) (lf 11208417415)) (node (lf 118209782145159) (lf 8560262142083443769480) (lf 3309875) (lf 118209782145159)) (node (lf 18144022470681) (lf 118761685926086) (lf 3539325) (lf 18144022470681)) (node (lf 1450033) (lf 9298167940976811344076) (lf 138552827412566) (lf 1450033))) (node (node (lf 13624500363) (lf 106115557187741) (lf 712759) (lf 13624500363)) (node (lf 50031738740763) (lf 15906611405) (lf 3293511) (lf 50031738740763)) (node (lf 106113677893785) (lf 123709622509769) (lf 100065759117336) (lf 106113677893785)) (node (lf 1089971177462849682) (lf 1013430876934635680) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 10134659219) (lf 1581121) (lf 139104597409980) (lf 10134659219)) (node (lf 120409073868947) (lf 15034097864) (lf 3473761) (lf 120409073868947)) (node (lf 12282306727) (lf 1558296054712647706) (lf 100066161770526) (lf 12282306727)) (node (lf 12282388647) (lf 16712016041) (lf 12282388647) (lf 12282388647))) (node (node (lf 47830836387863) (lf 1468220762355195910) (lf 3473695) (lf 47830836387863)) (node (lf 8117414157133615939724) (lf 14832804051) (lf 3408241) (lf 8117414157133615939724)) (node (lf 4094042157) (lf 123709890978005) (lf 117660227125306) (lf 4094042157)) (node (lf 16711688361) (lf 202317388120112) (lf 16711688361) (lf 16711688361))))) (node (node (node (node (lf 1204359) (lf 1116992775226982552) (lf 134706483585203) (lf 1204359)) (node (lf 100615985504407) (lf 7047028807) (lf 3309861) (lf 100615985504407)) (node (lf 1288047087694594070) (lf 14564368533) (lf 3162487) (lf 1288047087694594070)) (node (lf 12685025453) (lf 121510733455517) (lf 138550948364346) (lf 12685025453))) (node (node (lf 1138699) (lf 1548349) (lf 139104933028053) (lf 1138699)) (node (lf 1253401) (lf 120410282221707) (lf 3522875) (lf 1253401)) (node (lf 53330676293663) (lf 1777753) (lf 1490998) (lf 53330676293663)) (node (lf 12886352044) (lf 9298167940976408625308) (lf 136354475212896) (lf 12886352044))) (node (node (lf 112160656171146) (lf 139100906021037) (lf 66528306077785) (lf 112160656171146)) (node (lf 102815008792731) (lf 183623811153934) (lf 3490127) (lf 102815008792731)) (node (lf 1008911880453079192) (lf 136903762043033) (lf 123155503644696) (lf 1008911880453079192)) (node (lf 12685058227) (lf 15638225095) (lf 12685058227) (lf 12685058227))) (node (node (lf 12013756563) (lf 175926222913568) (lf 3187075) (lf 12013756563)) (node (lf 8043618172539944263818) (lf 133605361361107) (lf 3260771) (lf 8043618172539944263818)) (node (lf 7046766631) (lf 120960977617098) (lf 136350046027806) (lf 7046766631)) (node (lf 12282405017) (lf 199018852991018) (lf 12282405017) (lf 12282405017)))) (node (node (node (lf 4764852231) (lf 1414163272303001642) (lf 134156727763122) (lf 4764852231)) (node (lf 118209782161559) (lf 14564270279) (lf 3326247) (lf 118209782161559)) (node (lf 88521357615255) (lf 5973401671) (lf 3187075) (lf 88521357615255)) (node (lf 15906349229) (lf 139103322218709) (lf 133053792796736) (lf 15906349229))) (node (node (lf 10403029131) (lf 68723570860077) (lf 1135041812513849524) (lf 10403029131)) (node (lf 32437673631771) (lf 7315628109) (lf 3473729) (lf 32437673631771)) (node (lf 53330676293657) (lf 66526426882073) (lf 1785946) (lf 53330676293657)) (node (lf 102816619602099) (lf 1585320401323032608) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 253967) (lf 106115557073053) (lf 2072701) (lf 253967)) (node (lf 102814874558603) (lf 6510223437) (lf 3391835) (lf 102814874558603)) (node (lf 160532187676712) (lf 136904298930377) (lf 100066027552796) (lf 160532187676712)) (node (lf 2007221) (lf 15235342503) (lf 2007221) (lf 2007221))) (node (node (lf 117108525703317) (lf 106115489988768) (lf 3350935) (lf 117108525703317)) (node (lf 121506572230805) (lf 133605361344659) (lf 3359083) (lf 121506572230805)) (node (lf 1384585) (lf 1810525) (lf 117659958689846) (lf 1384585)) (node (lf 16711688375) (lf 893005) (lf 16711688375) (lf 16711688375)))) (node (node (node (lf 10134610055) (lf 103916399648939) (lf 68727597867123) (lf 10134610055)) (node (lf 100615985488007) (lf 15638077641) (lf 3506479) (lf 100615985488007)) (node (lf 87971601760398) (lf 119311441748119) (lf 3416479) (lf 87971601760398)) (node (lf 166029477363726) (lf 139103322218653) (lf 123159664394326) (lf 166029477363726))) (node (node (lf 13624270987) (lf 68723839311901) (lf 991287) (lf 13624270987)) (node (lf 50029859659795) (lf 14832771277) (lf 3195205) (lf 50029859659795)) (node (lf 106113677910169) (lf 123709622509781) (lf 2064508) (lf 106113677910169)) (node (lf 133602945163411) (lf 123709823844512) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1812127763) (lf 139100905906333) (lf 1711436585126035516) (lf 1812127763)) (node (lf 102815008776331) (lf 6510223433) (lf 3318163) (lf 102815008776331)) (node (lf 12081004712) (lf 9150593986187708924056) (lf 123155772080156) (lf 12081004712)) (node (lf 3691405351) (lf 8121032745) (lf 3691405351) (lf 3691405351))) (node (node (lf 17044108140563) (lf 1745101) (lf 3383707) (lf 17044108140563)) (node (lf 6936696433977169445004) (lf 5973385299) (lf 3539307) (lf 6936696433977169445004)) (node (lf 352267) (lf 68725987057749) (lf 136351656640566) (lf 352267)) (node (lf 16711688373) (lf 15906472108) (lf 16711688373) (lf 16711688373)))) (node (node (node (lf 13355901063) (lf 103366643826858) (lf 136905641320661) (lf 13355901063)) (node (lf 6715326495144419672198) (lf 1663051) (lf 3359035) (lf 6715326495144419672198)) (node (lf 35736342749213) (lf 972895731106496662) (lf 3383707) (lf 35736342749213)) (node (lf 401449) (lf 8265136760400524181660) (lf 123159932829786) (lf 401449))) (node (node (lf 7453250302387237781643) (lf 139101174472891) (lf 1684412238985347126) (lf 7453250302387237781643)) (node (lf 50031738707987) (lf 14832738445) (lf 3342663) (lf 50031738707987)) (node (lf 123705863938201) (lf 136904298930391) (lf 102264782405656) (lf 123705863938201)) (node (lf 1089973376486105234) (lf 1859683) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 10403094675) (lf 35738221944865) (lf 139104597278908) (lf 10403094675)) (node (lf 120409073868939) (lf 1728595) (lf 3490145) (lf 120409073868939)) (node (lf 12282290311) (lf 1558296054712582170) (lf 102265185058846) (lf 12282290311)) (node (lf 12282388631) (lf 136355079848104) (lf 12282388631) (lf 12282388631))) (node (node (lf 30238650327047) (lf 14430052551) (lf 3490079) (lf 30238650327047)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3457393) (lf 8117414155484147122316)) (node (lf 7315365933) (lf 123709890977997) (lf 119859250413626) (lf 7315365933)) (node (lf 16711688345) (lf 202317387923504) (lf 16711688345) (lf 16711688345))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb122d7c1a10a55 0xa5413c45b185aa 0x11e628f84788b67 0x16de08385b58956) (w 0x41a2dcc51f0955 0x11d425945bb817a 0x16f619a85208967 0x11fc13384730961)) (q (w 0x16f62de85348b7f 0x12422e0c34504f1 0x49c1d845c38a3e 0x18c00b800a8b8b) (w 0x172623c84d88b8f 0x147c24f45cb8216 0x17362dc8490893f 0x16ca2e7c0370015))) (q (q (w 0x147c27d45b38562 0x120623a84808ba3 0x99a2e9c5c309f5 0x140423e45d58342) (w 0x10d429a45d7892a 0x176e21a85a68bb3 0x4222eec08d0645 0x10f42bb45df817a)) (q (w 0x10dc2b745e1886a 0x65a2f0c5e10b36 0x49c29845e382ea 0x179e25582668bcb) (w 0x126a2f4c1b90015 0x53c0d684830a1e 0x126e04d81188907 0x10c22f5c22b04c1)))) (q (q (q (w 0xa5419145ed839e 0xf4419145ef851a 0x17ce2eb81088be3 0x11722fac1c50375) (w 0x12aa2fbc183030a 0xbec2d945f9893e 0xdac1b483b70772 0x17ee20e840e8b67)) (q (w 0x17f613285b50215 0x17fe28a851709b5 0x137a300c089022d 0x1816258860389c2) (w 0x14042624607875e 0x131e27084c6898b 0x9340ab4609892e 0x18362e483ae8c17))) (q (q (w 0x183e28a85170959 0x184606580cf0015 0x1364309c51f0999 0x129623984a48c2b) (w 0x11ec30bc5170941 0x129625284d28c33 0x99230dc6130a25 0xe3c13c461d8c0e)) (q (w 0x62c137461f8726 0x1702310c25108c2 0xba418e45c18676 0x125623884948c47) (w 0x662312c4af0332 0x392248c4770922 0x2a072c0e70012 0x189e06a80e781b2))))) (q (q (q (q (w 0x15b2314c1ab0421 0x1262315c589087a 0x10f42bc449988ea 0x18be1c482788c5b) (w 0x15cc2b7832b0aed 0x145628b85148adf 0x165a239c47308fd 0x12d4138447f8bb6)) (q (w 0x15f421a8584896b 0x157421b85668bb7 0x53c23784888abb 0x88401c821e88df) (w 0x18c601a82248913 0x18ce06b80d30015 0x18d62c884330b1d 0x18de2b684370b21))) (q (q (w 0x18e62b984370b4d 0x163e2c484390b1d 0x2a31dc41d0819 0x1894132463d8072) (w 0x190606a81128c7f 0x1364321c51f0981 0x133a323c2c90c8b 0x107422646498a2e)) (q (w 0x1936262847c8c97 0x193e11582290ab5 0x1ca2dfc5bf0215 0x194602f830b01de) (w 0x194e11c81af043d 0x167a32ac47109fd 0x195e2ab85a906ea 0x84a28fc51f09dd)))) (q (q (q (w 0x196e118865982ea 0x19760a88155040d 0x6f232fc62504cd 0x198610f822300ce) (w 0x44a331c5d109dd 0x199e04486658262 0x98a277c5b909dd 0x147c28946698c1e)) (q (w 0x19b617182788cd7 0x19be04c80930015 0x39e030809901cd 0x19c60e281cb0441) (w 0x5ea339c18102ad 0x19d611082250306 0x99233bc1750335 0xa33cc1970b9a))) (q (q (w 0x2a232c46708ca 0x13f2233c0970122 0x145c24944fd8a2a 0x522250c4a10cf7) (w 0x9040ab467d81e6 0x1a060ba85848cff 0x2a341c1c70379 0x11d42534685807a)) (q (w 0x129e24f851288eb 0x12ba260c5d10981 0x18ba238c4ff08e2 0xc1421644ff870a) (w 0x18be06e83688ba3 0x128c343c50109e5 0x11840e9845a8947 0x116c0e9842c8d13)))))) (q (q (q (q (q (w 0x5d41f3468b88c2 0xf9c25182128d1b 0x1a3e28b84f08947 0x1182348c1c70375) (w 0x174c0cb469387d6 0x13c633d84f08ba7 0x44a33dc30908c1 0x8fc22f46958276)) (q (w 0x1a661f684568d2f 0x9e234dc3ed07fd 0x8c42a9469d86fe 0x7401083248d3f) (w 0x1a8e18182788d43 0x1a9619b833d04f1 0x3a2353c1350771 0xd3c13c46a980d2))) (q (q (w 0x1ab60d581e28d57 0x10ba357c1510411 0x1a72217c44d039e 0x5440d346b186fa) (w 0x71410141a78352 0x117c0c783f68353 0x144c22b46b388b6 0x74c218447788ee)) (q (w 0x5b410341d388b2 0x93c080445984de 0x1ade0da81e28d6b 0x1ae61dd82b7076d) (w 0x88a35dc1b50449 0xa541db46bd8476 0xc1422d46bf8772 0xe8413b83a28d83)))) (q (q (q (w 0xe8e27085028743 0xc82361c16b02ad 0x17042ee46c585d2 0x1b1e184840a8bbb) (w 0x2a364c1710899 0xda2365c095013a 0x41a366c36d0566 0x6d420946cf80fa)) (q (w 0x145e28b847a8da3 0x116a369c33f0641 0xec15546d5831e 0x55a36bc36906ce) (w 0x8dc13146d9831e 0x724203842c8db7 0x1b7e16c83b48dbb 0x1332370c0db0441))) (q (q (w 0xeaa23bc35b08ee 0x1b8e16a82c70c8a 0x133a372c3ed07c5 0xd7c2dd84cf8a2e) (w 0xd2c13c4517817a 0xd24355434b86a2 0xa8c058835e86a3 0x13cc28084d08d57)) (q (w 0xa8c1f4835b09e7 0x17262e483b08a03 0x2bc08346e78212 0x1bae1b8835e8dd3) (w 0x1bb61ae86150759 0xff21d1c3a309bd 0x6d420644df8346 0xf5e1eb84de8ddf))))) (q (q (q (q (w 0x55a26fc0c90229 0xcd41d646f183fa 0x1bd60f581568de7 0xc82307c60f08ad) (w 0xffa00fc31d003e 0xcfc1da46f785aa 0x1bee0f981568df3 0x1bf61fd84fd08a1)) (q (w 0x85222dc41d08b5 0x2f41af46ff817a 0x12e625c82708e03 0x102c20981c90861) (w 0x1c1609d86b88e07 0x134a323c6470761 0x16e426644d389c2 0x138613b82d8899b))) (q (q (w 0x45a2dcc2fd0dbd 0xb2236fc1130066 0x9742d7470784f6 0x74e18481d284bb) (w 0xa235c46b0005 0x11a4001446d88da 0x11a6242814e8007 0x9c20a7c487029d)) (q (w 0x142421f4271896e 0x121e285843e890b 0x10fa25bc50d087d 0x139221fc50f0a0e) (w 0x144400144e58a22 0x11a628884688007 0x139a138c51104e1 0x135c25e44e789f2)))) (q (q (q (w 0x11ae26b846a897b 0x123a25cc4d70971 0x12a4236448f8952 0x12a617f86dc88db) (w 0xbc226bc2b907ed 0x13e6035800b0506 0x17d2283c6490985 0xe40bd450983be)) (q (w 0x2403486748a17 0x83610683e68a1b 0x1b1a287c47107fd 0xbfc209451185fa) (w 0x193408446c7881a 0x1c2611a846e8dbb 0x2cc22b861b06bd 0x2a385c23106ea))) (q (q (w 0xb407c470d82be 0x1aaa387c0c5022a 0x194178471186ea 0x1c561df84128e27) (w 0x3f402e81d100e1 0x5ea02ec11301f2 0x143c13241d1806a 0x1c5e16f840e8a1f)) (q (w 0x1c560d582df0e29 0xc9238cc23f08c1 0xa0c005471b8d96 0xd9a38ec0d5064a) (w 0xdfc37c82e90562 0x1c8617683248e3f 0x9ba391c2830649 0x11da392c19d044e))))))) (q (q (q (q (q (q (w 0x1bc2393c3ed0546 0x1d4191472983ee 0x1cb625c84ea8e57 0x55a300c1390c01) (w 0x1454229424b8496 0x1cc61f683fa8e5f 0x1aca399c1cb02ad 0x11c420046b3884e)) (q (w 0xdd41ae473584ce 0x7ac0d247378162 0x3f402f80708e73 0x6c192405f8202) (w 0x1cf6151835a8e77 0xeaa39fc00f04f9 0x22419047418c06 0xe641cd82788e87))) (q (q (w 0x1a2c18186c08e8b 0x1b0609782628d17 0xc723a3c3ed08a1 0x16c41ad827b05be) (w 0xc7403282f48e93 0x7c40ab474b8646 0x1d3e04483228e9b 0x1cfe163873f0589)) (q (w 0x1d4621182e50815 0x1c8a3a9c08f0645 0x11bc2764723813a 0x1d5e13f831c8eab) (w 0x1d6613186050759 0x78a3adc5110e05 0x14408c475d82be 0x894123817a8ebf)))) (q (q (q (w 0x1d8e11f82228ec3 0x88a3b2c2830645 0x41a341c2250d06 0x1ac286460d8c1a) (w 0x9d4146874a8a1b 0x9d413f874a8ecf 0x1a4155836a8ed3 0xaae36b82f30012)) (q (w 0x55a179c1cb0d85 0x193416346c3848e 0x1dae12186c28c9b 0xe1e1c5838704f1) (w 0xe2e27184b304c5 0xc8a3b6c0990ec9 0x1cb41ec476f8502 0xebc2ff84568ee3))) (q (q (w 0x6fa2ffc37b0462 0x57c3b9c1e3038a 0xd0c1914775812e 0x12c383477784fe) (w 0x9e23bcc1190646 0x1d923bdc3430672 0xd3413c477d813a 0xc24217434d86aa)) (q (w 0x1dfe115826286ab 0x992066c0cd06d1 0x7840b047818456 0xc8c1e9801d02d6) (w 0x586235848c803b 0x10ba0b5c27f0039 0x78a0f0c275052e 0x6bc0ab47838366))))) (q (q (q (q (w 0x1e1e30a835e8f0b 0x11523c4c4490819 0x184c3a4478b8cd2 0xad41b347498c86) (w 0xe2422d478d857a 0x92e127824a8f1f 0x1dea3c8c1890201 0x8823c9c2e90f1a)) (q (w 0xb543984795836a 0x10840d8840e8f2f 0x1dec3c9878e8f33 0x1ace35982788f1f) (w 0x182a3c9c0750215 0x9d41cf460b84a2 0xbb404a83208f37 0x1e7e17683208f3b))) (q (q (w 0xec23d0c13304dd 0x3323d1c3fb0746 0xbec17a40cd85de 0x1e9613b83f685df) (w 0x3e407d818d0091 0x3e62e0874e8093 0x84a07dc0910225 0x62c22e418d894a)) (q (w 0x1d3e059835c894b 0x1e023d3c0890a79 0x1e9a3d4c3710c0e 0xea42bb856f066a) (w 0x1e9e11b85788adf 0x65a22bc23108ad 0x91433f47ab8b9a 0x2d405c846c8cff)))) (q (q (q (w 0x1ebe11982628f5b 0x2de05b80bb08d5 0x2ee1ca839104f1 0x1e9c2a747b1876a) (w 0x102a3d3c3950726 0xeaa3d9c30505f6 0xbc23c3c0bd0f0e 0xc0c34e47b585f6)) (q (w 0x1ede08d826e8d3b 0xd6a389c2fb0e25 0xb1a3dcc3ad0c2a 0x6e411047bb8c8a) (w 0x6c4210840c8f7b 0x111e22384508843 0x1efe1118067043d 0x4223e0c0b30cb5))) (q (q (w 0x99429547c38162 0x196c25386988f8b 0x13fc1b444a78462 0xd561aa844c8f8f) (w 0x174e34d81750ba5 0x1f2613c830306d1 0xc8a3e5c1c704b5 0x7240dd47cd85de)) (q (w 0x55a3e7c4130816 0x24c32047d1830a 0x1f4e17484128c83 0xba420581c90825) (w 0x1f540dd84128fab 0x1b343e447d585d2 0x1f5e09785448f93 0x9e23ecc0930225)))))) (q (q (q (q (q (w 0xaf41cf47db84fe 0xc8a3eec45f08ba 0xfa148c29b0522 0x1f223efc1850322) (w 0x1f26192832104fe 0xc823f0c27f0645 0x193c29447e386ae 0x1d863b082208c9f)) (q (w 0x28e00280090145 0x11823f2c4670231 0x64c0ab47e787e2 0x1fae20e86ee8fd3) (w 0x1e8a3f6c04f0a49 0x1eec1d847a385aa 0x6842df47bb85aa 0x1fc611b85568fdf))) (q (q (w 0x16fa3f9c0c70225 0x18b42ce47f580f6 0x1fde16a82c68c5b 0x8923fcc04f0ac1) (w 0x141c16347fb81b6 0xd9417e82f48a0f 0x103436385ec8ffb 0x20060e5821e8fff)) (q (w 0x10b2401c2fd05e1 0x19c0f1467b8cf6 0x7160e28800900b 0x156a215c67b0855) (w 0x45a33dc37106e6 0xba407448018272 0x20260f28156900f 0x202e2ac83350a71)))) (q (q (q (w 0x20362d183350a89 0xf02407c643058d 0xb12237c46f09d2 0xa8c16342c58546) (w 0x204606187d889d3 0xe541dc82bb0201 0x1f6606987d89027 0x8635080210f99)) (q (w 0x1c8a15ac2b50d49 0x36c005801b0f9a 0x36c11146a181ae 0x20560fb81568f9b) (w 0x9cc13b82f50fc5 0x20260f588088fc7 0x19ec2aa837b0b49 0x205e181845e8cf7))) (q (q (w 0x35c08a80350445 0xedc35c83a49033 0x4542e382209037 0x20760b686728b8f) (w 0x171a40fc41d08b9 0xaf41fb45c79032 0x1c5e20a87169043 0x208e13982750749)) (q (w 0x117a32bc67b0cad 0x27a410c45d1042 0xb72412c321003e 0x88216dc2db04e6) (w 0xb541d742dd8072 0x38601d80e0904f 0xd7a414c0ed0289 0xa6c1ef482b8546))))) (q (q (q (q (w 0x6b20b8c44b02e2 0x123424e815b029a 0x84c006805908d6 0x127c0ca8197041e) (w 0x5d413084ab0b86 0x65c014821280b3 0x16425585c3093e 0xf92014c17504c2)) (q (w 0xf6c13c405982ea 0xcac1978546829b 0x152419685a6835b 0xcd42a141ad835a) (w 0x201407d429b8b2e 0x1ac0df432b8122 0x13820e4c1c9080e 0xa6c2cd432f84ea))) (q (q (w 0x4ec29241ad835a 0x112e319849a8537 0x149224ec1670ee1 0xe0c2d944e18bca) (w 0x16ce35283ba8a87 0x18722f2c2d50761 0x1a7230ec229025a 0x62c26b469d867a)) (q (w 0x1c4e18b871289af 0x14aa3b8c0690ff9 0xa543b344e189c2 0x1dd600387748ecf) (w 0x14e029800500a9 0x1e2a02ac0170e75 0x93c404473b846e 0x20160f486fa8ffb)))) (q (q (q (w 0xf9207dc0c301f5 0x115429b43e587da 0x20be0628114905b 0x16e2418c13b0a61) (w 0x44a2dcc27504ee 0x1d541ec4833810e 0xd8615183608eab 0xc8241ac2a307d1)) (q (w 0xa8c326483785fe 0x2a082c1050c9b 0x18411048398196 0x142e28582209077) (w 0x194e11c81550ca6 0xfa241ec1b50ffd 0xa8c40744f389e6 0x20fe1ca86a4901f))) (q (q (w 0x11e1f980470325 0x1a6a1f9c0d106d5 0x1e1227ec69909fa 0x21061128223048a) (w 0x210e12081af0439 0x872422c1b5043d 0x117210ec23d0196 0x1dc422f442b8856)) (q (w 0xa3c35148478952 0x64a351c321064a 0x1e94216402f805e 0x10aa3d2c8210856) (w 0x1152424c7a50316 0x5ea38bc35d0e2e 0x90c110484b830a 0x213e286840e909b)))))))) (q (q (q (q (q (q (q (w 0x155236ac6d508bd 0x4242ef8851815e 0x21560ba820e90a7 0x167a251c1750945) (w 0x2f442848578546 0x145e151851690a3 0x117242cc23f043d 0x4ac290485b847e)) (q (w 0x16ac21d857690bb 0x10cc21b857490bf 0x2f42a6457590be 0x10cc2d1485f8166) (w 0x2c42a845a18b42 0x218e092853090c3 0x18260cb8609058d 0x14cc432c4330a69))) (q (q (w 0x21a617487c890cf 0x21ae14682950c45 0x21b6413804f0b95 0x17b2437c04f0595) (w 0x5c0894871860a 0x21d60d0826490e7 0x1fa243bc16707b1 0x17aa3f4c035005a)) (q (w 0x5e4422460f8c1e 0x6d420748798476 0x21f6031832090f7 0xd7a357c1550d5d) (w 0x4ec08a418d831a 0x12e61bb84b886bf 0x44a119c2330e11 0xde425c45c78b8e)))) (q (q (q (w 0x105c20d846e8973 0x65c006815a882f 0xa2c1d8400d832a 0xeaa16bc2d707f6) (w 0xb5434d441b888e 0x111e13284af0caa 0x11b623684bf04f9 0x11be3c584430eb1)) (q (w 0xbc205cc0b908c9 0x1c5a363c4130d8e 0x1aaa384c5150c92 0xdcc3a74717899e) (w 0x1e2e18381008e9f 0x83a43fc41d08bd 0x128a0ebc19503ae 0x127c0eb420f8546))) (q (q (w 0x12ac2f541d78b86 0x2e20ebc22b03ae 0xd441dd40b5816a 0xeec1ca83508173) (w 0x1ac0dd44a38772 0xff414483d88bd7 0x5fe0be817f07fe 0x65a144c3c307a5)) (q (w 0x2f438445d78bae 0x18a605e862906e2 0x111e11581a1088d 0x177a2ccc4330b31) (w 0xa8c34645df809e 0x10d421c85aa8d1b 0x172e2e583b08b57 0x884112818304b5))))) (q (q (q (q (w 0x220e1b8852e9103 0x9e2442c43d0a4d 0x10e429942ad855a 0x1fbe02787ee910f) (w 0x1f4444c04f0215 0x14d421b85269117 0x142e285821e911b 0x1f1237bc1a10ded)) (q (w 0x209a3e2c4e30966 0x1fe21d1c6f70746 0xa8c375488f8342 0x220e44185369123) (w 0x225626c8893875e 0x175244bc1090a49 0x226e41388998c0a 0xeba44ec4370a69))) (q (q (w 0x10cc299489f86de 0x228e24087c29143 0xeb2452c8850a59 0x8a429148a79106) (w 0x17662ec852c9153 0x18a630b822b0c51 0x22ae2a784370ab1 0x22b6002800701c5)) (q (w 0x21322ccc5990b35 0x55a2cdc1570f0a 0x8dc2d6484d82f2 0x76c24848af8ab2) (w 0x124613385bf0956 0x15aa458c4370ae1 0x10f429648b3886e 0x1336266835a916b)))) (q (q (q (w 0x1c3245bc12d0a45 0x88424488b981a6 0x1662244c1b50d6e 0xf543cb45998b56) (w 0x22ee0d882208b57 0x1bfa45ec1210aa5 0xdcc35546ff82ea 0x5d42798700917f)) (q (w 0x230630d845089e7 0x149a461c0af0211 0x228c26a48c58876 0x228e02788bf0242) (w 0x1554027812110a5 0x178245fc57f0ac6 0x22c42d148c783fe 0x55412688209163))) (q (q (w 0x232e24088969193 0x16b42ac87c10b45 0x1f0c45f47c18b0a 0x233e2e98536919b) (w 0x10dc2d648d18a52 0x145441648d38af2 0x2356027855e905b 0x154246bc7c30a49)) (q (w 0x10dc2c248cd919a 0x2bc29148d98ad6 0x237624c819691b7 0x237646e84e30759) (w 0xffa46dc8db0a51 0x10f42b948df87d6 0x49c092854091c3 0x49c097853a91c7)))))) (q (q (q (q (q (w 0x14fc2ef853a91cb 0x221c29648e78a8a 0x23ae0f785d891d3 0x1522476c1250a41) (w 0x14b2477c43500fa 0xcd42c248f1886a 0x203447385df11e7 0x16f62de83ac91cf)) (q (w 0x229a42ec85d0a45 0xcd42d648a786b2 0x235446648f58a96 0x23cc29f48cd8abe) (w 0x23b6476852491ab 0x23ce2de837111e9 0x23d62a5832d0b39 0x1f0a453c8f3114d))) (q (q (w 0x56a3e1c55b009e 0xc2c03848f382ca 0x172a07bc0f701fa 0xc2e3f680fd85aa) (w 0x172e196807d024a 0xc9247bc0170d6d 0xc1431148f987a2 0x1ffc20783cb0bda)) (q (w 0x1ecc1ab48fb85d2 0xc94190827f0796 0xba447d87b383be 0x23f60f783a90a5a) (w 0x17b413b83090dad 0x172c05388fc91ff 0x11ec324882a91fb 0x2f41b885df1203)))) (q (q (q (w 0x16562ca859d0afa 0x13641d888a71019 0x1fb416a810908f2 0x16f2453c0ff015a) (w 0x1bcc3e049039106 0x11ec23c861709b2 0x1bb2379c3a90cae 0x239c46688bf017a)) (q (w 0x29c1d486570de6 0x239c18546f3824a 0xdbc41384e30902 0x2740058041114e) (w 0xf3412781e300ea 0x79403887ff0dea 0xf7c38383d28deb 0xea4453839d04e6))) (q (q (w 0x190c16a87ed049e 0xf4a1efc90309b2 0x9e427c87078522 0x55c1ef80450082) (w 0x1bd420481dd03be 0xbb405381e500e2 0x7bc16f86f305ca 0x23f409285cb0b2a)) (q (w 0x10c4182831c87bf 0x1ecc3ff840f0796 0x7bc05383a903ca 0x23f409285cb0b2a) (w 0xf3c19243df87be 0xc1618284108863 0x22521efc1eb07bd 0x16ec29744f988f2))))) (q (q (q (q (w 0x10407f44f989f2 0x6b42f24041849e 0x2c23c809d09b2 0x8840568061020e) (w 0x7bc0ab823b10f2 0x6d432983a900ea 0x7bc1e6883c81ff 0x7ac07f85958d6e)) (q (w 0x3fe09280a707be 0x3fe07f81ef10cd 0x1f221efc04f0f75 0x19c3b981e300d6) (w 0x161a379c77303c6 0xa1413e46f582ea 0xdac2ac84bf070e 0x168c05680af0f5a))) (q (q (w 0x177c08482c900f2 0x136424086430216 0xf7c1d8829f09c6 0x9f6092804f05aa) (w 0x16121c3c70d0ee5 0x13c07e427d84fa 0x6be0d7865281fb 0x494185c0750615)) (q (w 0x1d940b883d2897f 0x7740bc800b0506 0x194e11082230366 0x1eb607683651159) (w 0x12340cd88f3032d 0xa94271846b0932 0x13c16a83df0762 0x15f403b807902ea)))) (q (q (q (w 0xd5a152c12501fa 0xc9414783cb0ea2 0x2b4465446b8642 0x1fb41d8804109c6) (w 0x18841d482d5028a 0x190c274852e8083 0xeb426c82d50fda 0x2c0ab804106de)) (q (w 0xba40f581e302be 0xbb40f282e500e2 0x1061d481ef08d6 0xaf413c827f0e0d) (w 0x55c128845f08ba 0x1040ee84090392 0xc2c152846b05ca 0x7540f281ef03d6))) (q (q (w 0x172c09280a70752 0x1294410404181fe 0xc941478356828b 0xa8439f41dd8642) (w 0x11f425a84bd098a 0xa3e085843f090e 0xb9413f82ad0969 0x1e4235832308ca)) (q (w 0xa3c013807500ee 0x1e7402782d50016 0x7540f781ad0efa 0x100c09280a70752) (w 0xcd41998331064e 0x9e07f85cb0082 0x9341fb82fd08c5 0x6fc3f182f502aa))))))) (q (q (q (q (q (q (w 0x162020c06b0392 0xf7c2c1819b07c2 0x10cc02584990a3e 0xeb43ef84e309b2) (w 0xdbc3b8836307d6 0x55c128845f08ba 0x1dcc1c3842d02b2 0x1bca03bc2eb05c6)) (q (w 0x1de03b832507a2 0x10cc37680bd0b05 0x174422f836f0b42 0xb7c02081e30be2) (w 0x205a020c2510752 0x10419081dd0ba2 0x9f403b815704a2 0xa940f281ef03d6))) (q (q (w 0x49405383a903aa 0x12fc07f80270b96 0x203432688e68083 0xbfc36b4077809e) (w 0x117c230842d07e2 0x6fe13f872a80f3 0x1e41b784ff10da 0x6b430582d500ee)) (q (w 0x7940f781eb02ae 0xc9c09280a70752 0x9e01380ff0082 0x1062e888370859) (w 0x138c240804f0211 0x212c38c836f075a 0x6d41108039015a 0x2a03bc23f108a)))) (q (q (q (w 0x6b43ce80798efa 0x212c03b881f064e 0xe409280a70752 0x8fc42281b50442) (w 0x9bc3d6800a80ef 0x1dc01340a78e32 0x1a8c22f407781fe 0x211c2cc81c98082)) (q (w 0x61410f876303be 0x7bc3d2842b07e2 0x3fc01381af047e 0x29a013c52500ee) (w 0x8840c0818500d2 0x6d443c88450da2 0x62c0d24077847e 0x1544058857e814f))) (q (q (w 0x9f60f6852081ff 0xa3e37485bb0aa9 0xa86005887902ad 0x9f2152c5f3032d) (w 0xfb42ff4027804e 0x4cc07d800a84fb 0x1ff407b42ad804e 0x7940628115005a)) (q (w 0xc2e09980fb03da 0x55c127879104dd 0xd5c0388273073a 0x23ac191805505ca) (w 0x7bc0f681e50752 0x44c06480fb03d6 0x4cc04b81170036 0x93e013830b055a))))) (q (q (q (q (w 0xab6013809b11d5 0xc940ee83cf0609 0x6dc176879d03c6 0x7b41d488eb0016) (w 0x15520eec2ad03de 0x1a342d243058d1a 0x136428f830508ae 0x21a2185c4db0a2a)) (q (w 0xf343ff433181b2 0xe4017433383c6 0xfac0ab87e90936 0xcc432b89030616) (w 0x9c1d488eb0a52 0x21740f581ef03ca 0x9b413581ed049e 0xf4a017c1dd055a))) (q (q (w 0x1c8c0b881dd8812 0x78c475877d0506 0x9c017809702be 0xab60198050805f) (w 0xab400388070e45 0x26c08981170066 0xbc127802711d6 0x45a017c1ef10ce)) (q (w 0x26c127c113055a 0xd8e031883a8617 0x213a17dc2fb0b71 0x236c29243878372) (w 0x52e0a5817e87c3 0x7820bfc13309bd 0x8ac30741e1852a 0x44c350811687ef)))) (q (q (q (w 0x43c2ca442d8fb2 0x10fe0da826b0442 0x10fc22bc1ef0b31 0x9ba21fc027005e) (w 0x202411d88450302 0x10fe017843f08ae 0x44406d80210895 0x194c0e840218136)) (q (w 0x115e24d809b0446 0x11c0ab44658786 0x843f181e30436 0x119406d80d701a6) (w 0x4dc099809b0752 0x7bc13681e503d6 0x10fc017802704d6 0x10fc04d802f085a))) (q (q (w 0x22e41104021804e 0x1adc404823b10f2 0x10fc04d8021036a 0x14b2010c027005e) (w 0x6040bd402f8872 0x21141378819008f 0x1dc4351421b847e 0xf0c22f82bd08ae)) (q (w 0x79404d80410856 0x26c11f8489047e 0xc141cf869284db 0x14bc1ab874f04e6) (w 0x1f7425481e30be2 0x1364309851f04d6 0xb9416a85290762 0x26c23582df05d2)))))) (q (q (q (q (q (w 0x9b409b81330236 0x23ac43383a9004e 0x13642de442d8042 0x20343a783730c26) (w 0x235419082df05d2 0x219c21683271016 0x23ac04d802104da 0x9c09b81330236)) (q (w 0x62c39c426d83de 0x79411f842b04de 0x10b43ba82ac885b 0xab604d8113022e) (w 0x94c22e80a704dd 0xba40f180e9080e 0xcc00580550032 0x7ac04d8113022e))) (q (q (w 0x29c176846a814f 0x7b404d82ad0436 0x84475826d03de 0x14c4013c3a9004e) (w 0x1d8c0f587d08437 0x78a136c23f0856 0x38c0308077079a 0x5ec0c287190702)) (q (w 0x6d442282210072 0x6dc0704077847e 0xab6209836906ce 0x89c23d86170cb1) (w 0x10fe059855a885b 0xeda10ec1b30439 0xeea22bc3910f16 0x474291445d8696)))) (q (q (q (w 0x2cc25344658a42 0x2114339826e88d7 0x412243c1e5047e 0x9ec39541058162) (w 0x12360a085308913 0x3a608986df01d1 0x6bc04e80950541 0xd9a150c59503d6)) (q (w 0xdd438444a585d2 0x185c057865a894f 0xc1225ec85308f6 0x11ec34784bd07da) (w 0xdd4235430590a6 0x12fe2a68563097b 0xf2c192455f8abe 0x23fc0ef840b0afb))) (q (q (w 0xc142c1c2e911f6 0x46c29285290fda 0x219c15080271062 0x1522cac5370bb2) (w 0x16860198007100e 0xc941e788710821 0xbb4195879d036e 0x45c01985a10016)) (q (w 0x14a22d0c09b0226 0xc162af87ed060a 0xf84137842d10a5 0xc121f0c19d0a52) (w 0x160c29b855f08ca 0x219c15081ed0b42 0x86a182c5950bb2 0x1c8c005442d8282))))) (q (q (q (q (w 0x33c298845705ea 0x60410e80f701a2 0x7940f681a50312 0x10b4013826f03d6) (w 0xc142ec82a1047a 0x9c2468304843b 0x5c40ee81e2885b 0x1543b2815f0506)) (q (w 0x44c06281170016 0x9e20eec09b01f6 0x204c352848d8fc2 0x1ffc17681df00e2) (w 0x174a2cac5ed0816 0x103c38983bb059a 0x102419945b983be 0x16541e585b9064a))) (q (q (w 0x6940c484570bda 0x1fb40f681e504d2 0x6260f5858303ba 0x9ba134c75704f1) (w 0x14c4294824b0312 0x9e2ec802703d6 0x89c1f680bd041d 0x674294826f0a5e)) (q (w 0x7742928583004e 0x10b445085370bb2 0x9e29a8305043a 0x56a0c4c1dd0b41) (w 0x11a4241848b0002 0x5f40e081650003 0x178c37f82130336 0x11f430b849502ea)))) (q (q (q (w 0x7220e0c0bd08f6 0x1f4442c81df108e 0x1e94215815107e2 0x6be11f81af04da) (w 0x1bfa0e4c3810559 0xba40e441dd8356 0x83e23285248393 0x209c10ec6151055)) (q (w 0xab6059837304db 0x177a182c0b31055 0x121a0e0c04f0382 0x8fc137884903d6) (w 0x6bc2ec41e583ca 0x50409d802700ee 0xec38d40778436 0x7241b483670796))) (q (q (w 0x14ba01dc2e90702 0x100c08d829b0382 0x176443385290076 0x75409d814100ee) (w 0xcaa03bc21b004e 0x26c05382ed11f2 0xf8442882a4814f 0x83c3f681750a4a)) (q (w 0x29c29481ed0076 0x86c03b81e50bb2 0x118201dc02710ce 0x94c1dc826f09ae) (w 0x86c03b803b072e 0x23942b0403b804e 0x223c0cd407791c6 0x4bc29f40a7832a))))))))) (q (q (q (q (q (q (q (q (w 0x1ac3b941af8af6 0x91c2cd406b83c6 0x5e42cd41c98446 0x31c2e341c98392) (w 0x7ae44c83b083cb 0x7b60d084450e69 0x103a10dc8bd0ac1 0x2543c1429b85ca)) (q (w 0x4b4093854c8657 0xd842c5421b8436 0x84e340821286e7 0x11ba1f0c1311065) (w 0x154a1f8c3710456 0x104a215c59306f6 0x1482216c06700d2 0x22dc2954457825e))) (q (q (w 0x11a6258826288cb 0xdaa237c135022d 0x108c14d4483854e 0x6dc17684128537) (w 0x104e0d98760836f 0x2aa243c2a706cd 0xbac2e743018602 0x7860f082d88917)) (q (w 0x120a24ac0670935 0x37c1b540d981b2 0x68431242a7854e 0x1b2c39044838baa) (w 0x18ba26bc3c30016 0x121c36b458385d6 0xff60d083fc890f 0x112c0da80d70c61)))) (q (q (q (w 0x165606d85c68897 0xb9e13b82e70dad 0x1e7a2cdc1290a45 0x1cec29145b98126) (w 0xc7e140831e8b7b 0x188a2e5c2370d31 0x6a420645d38fb6 0xfb41f341a98d92)) (q (w 0x15442e5858687cf 0x17ce09c83b68be3 0xeda2ffc13b076d 0x734039460f8176) (w 0xd7429746158156 0x166e2cd85208c2f 0x2232312c82b0b49 0x10fc2d2462f8136))) (q (q (w 0xaa615982a8887f 0xace00d80170645 0x154c2c584bd0b25 0x193608f85228c63) (w 0x16ec26780bd06b9 0x194e1158698899f 0x14d232cc11b075d 0x16fc2c543f187e2)) (q (w 0x218c2b2465b8ac6 0x162a339c8ed0a8e 0x186c34c4693824e 0x215c2b2822b0e02) (w 0x11a2350c58d0b3e 0x1a4c2b1446989a6 0x1a4e392869889a7 0x18c2351c6131055))))) (q (q (q (q (w 0x217c0c646df8176 0x4742b046e98546 0x14e208ec5530a82 0x8c40c646ed8246) (w 0x1f5c2c546f38166 0x194e329858a8e03 0xb5428dc7410a35 0x146c34c47078ca6)) (q (w 0x1e1a28dc22b05aa 0xa8c28d856105aa 0x834415451b8e0e 0x83628f86130546) (w 0x148a349c6930d35 0x1c2615181750de6 0x2374c1750dd1 0x4340cd816503b6))) (q (q (w 0x153437f804f0bc6 0x8bc24c848108ea 0x1ba426a86f3045a 0x217c151882b02ea) (w 0x9d41ce40018806 0x1c541ad410d84e6 0xa8c0ba885507d2 0x59628f8613093e)) (q (w 0x14c20cdc2b300a1 0x115c29843e987e2 0x45c062819a87e3 0x46c1f880890226) (w 0x4c4062883288af 0xcd43be85410016 0x26c19082df0f72 0xa8c2c8858d0c6e)))) (q (q (q (w 0x11e42ef43358b16 0x11a441546e98956 0xefc3ad4469817a 0x62409a87088de7) (w 0x1bfe105836f111a 0x8ac39382df04d1 0x12fc2b08391072a 0x1a3225fc36f0dfe)) (q (w 0xfb441584d10d0e 0xdbc25f80bd0dff 0x62408d877e897f 0x47c36d47098416) (w 0x48c3bf47158aaa 0x9fc191808f0a8a 0x1c242b187150176 0x194c28e84b31162))) (q (q (w 0x12fe1b784bf0b16 0x190c384c27b0589 0x1a6416f8513063a 0x18e438ac2d50e4e) (w 0x62408d83e88e33 0x8ac1b787190416 0x110c22286fc87d3 0x159c1f682d50887)) (q (w 0x49c26d88268dfb 0x1a8428d86fd0c52 0xcd21f4c36f07d2 0x82c2dc81890236) (w 0x624221851a8313 0x164431b82d507da 0xe841b783e90b1a 0x195422287968313)))))) (q (q (q (q (q (w 0x194c2d187070a32 0xdbc25f81890b3e 0x1a6c0ce826e8313 0x11dc26882270caa) (w 0xeec16f82cd06b6 0xe441ca814104d2 0xfb4151870b1156 0x6760c4836f0076)) (q (w 0xa2c0b4841b0ea9 0x144c1d583fb0d36 0xfb410684d909f6 0x18e4116822f05aa) (w 0xdbc0ce803b0e32 0x6ea0c4c52f0312 0x534226419d85da 0x144a0a6c391072a))) (q (q (w 0x8ac34c833582ca 0xfa61b788230dbe 0xf6c13f84050039 0x5360a680bb04d2) (w 0xfa41fdc391072a 0xa2c3aa43e98312 0x11de0ba818c8887 0x1b9404d83bf0f9d)) (q (w 0x144c16f851f0642 0x82c15186990e4e 0x5a422144bf8b72 0x13ec34d83ab0f2e) (w 0xfb410682d509b2 0x8ac116822f0b1a 0x83622084bf02d3 0x5a410687150d41)))) (q (q (q (w 0x624220836f07d2 0x836031850882d3 0x8b61f688c11055 0x20aa029c053007d) (w 0x1132117c6990c36 0xfa61848511078a 0x1c141f4814d0749 0x1032221c18902d2)) (q (w 0x7bc22685f5078a 0xcd619a8454897f 0x314284c76d0015 0xcd411381ff01ee) (w 0xe7415f84bf082a 0x16e4105836f07d2 0x110c1d081f70266 0x1bfa0b4c18902d2))) (q (q (w 0xfec0b4836f10be 0xf1c20543358312 0x198c2d543e9889a 0xfee2b283ed0d1a) (w 0xefc23a81dd0819 0xa8c41584f309aa 0x11341fd81dd817a 0x8b605e822c87f7)) (q (w 0x110e092807b10d9 0xfec20a822d0a49 0x5a40c4833506de 0x10340fb819c82d3) (w 0xc720c4c1ef0816 0xbf4184819d87d2 0x14dc0b4852e845b 0x6841f683f682d3))))) (q (q (q (q (w 0x5a441f836f0c62 0xfde08f86ec866b 0x42d0846b1155 0xec45840018416) (w 0xcfc1b7800107f7 0x20fc19a81690766 0xec31c400182d2 0x11ae16a83aa866b)) (q (w 0x12fe309847589b2 0x136428f83ed0d19 0xc9c1b782d50756 0x5a4000852f0a62) (w 0x5a615186e48003 0x13ce2cf85df0ac9 0x1f3a000c0010a6d 0x14662dc83210136))) (q (q (w 0x187c13f862f0645 0x145c2ae451b8002 0x8a443a45a19162 0x13542a685610966) (w 0x16ae42f835d099e 0x16ac2c587ef0ac5 0x9fc16f832300ea 0x16822d5c20f04d2)) (q (w 0x9fc1918075011e 0x17bc047888c8b43 0x16ac2d0811b0776 0xe3c1c9836f0a36) (w 0xe3e00083970c3e 0x22aa140c2810bb9 0xc1630988b1060a 0x18e431b812d1155)))) (q (q (q (w 0x22ac15686388a37 0x2cc114818c8b43 0x6362ab885702ea 0x15640f5c1ed03d5) (w 0x7b60c682d50c3a 0x7b42c682ad0aa5 0x68430e41ed8b5e 0x162c2aa859f05aa)) (q (w 0x1db418541ed83da 0x7b408d851b0b57 0x13620f6c38f06de 0x18e415188270e92) (w 0xc8c13f87448bdf 0x186e1b785ef0136 0x2242b784370a91 0xeac2d8827b0646))) (q (q (w 0x1d2426884d9098a 0xb54151812f06b6 0x46c2d586370c72 0x9a416f836f0c36) (w 0x22c2097c39b0732 0x1d1413f83230136 0x40f6838f025e 0x15941148468825f)) (q (w 0x209a0f6c58d0aae 0x7b2234c61309b2 0x15920f6c85f04da 0x86c2c68557023e) (w 0x209a0f6c1ed0437 0x15542cf82290716 0xdbc10d81ed0b16 0x145a0f6c12f071e))))))) (q (q (q (q (q (q (w 0xdbc2b28745037e 0x6fc234873c837f 0xe6c1cc826905be 0x151a0dfc36f0002) (w 0x1d14091827f0ea6 0x9b631c858d0aca 0x23c2ae81270c6d 0x1dc3a2827f0646)) (q (w 0xe3c00081bf04da 0x1752093c1ed025e 0x134c44d41ed8966 0x4bc093858b0b3e) (w 0x1e6a093c36f071e 0x2743b7412f84e6 0xe2e1cb853084db 0x16321c7c3f10a55))) (q (q (w 0xe662cf818d831a 0x107422683db0c3d 0x26c1e4832288d3 0x72c044820289a7) (w 0xa6c1e387dd0646 0x113426985f50c76 0x134e2dc841d0d92 0x80c3be80530015)) (q (w 0xab42a64053857e 0x214430642ad899e 0x1d416a82ad0ac6 0x17d431d83c70646) (w 0x9642fb805303ea 0xbf41cf87dd0396 0x1b240ce82df05da 0x107422683990552)))) (q (q (q (w 0x11a426980e506de 0x86c1058001024e 0x49c234820b09a6 0xf6c3a240538002) (w 0x49c20e844d00a6 0x7742ae40538002 0xf2c28c40e59162 0x21742f74127863a)) (q (w 0xc8c04488b10c72 0x9340dd840d0796 0xdbc09382fd0fba 0x49e2dc803b0416) (w 0xc8420780830375 0xec1b780e48107 0x4029861f024e 0x14bc0ba850081cb))) (q (q (w 0xb7c093c40d077e 0xa3404d831d0376 0x16e409d83bb01d2 0x27a0eec8c90416) (w 0x7c207808300c6 0x6ec09340838642 0x82c04182df05da 0x4bc0ee803b1192)) (q (w 0x14c000836f01ca 0x1e843db81be8107 0x20c1cb8253028a 0xec458800100a6) (w 0x22422c408380a6 0x168445840e581d2 0x187c01d80e50236 0x20c21281d30416))))) (q (q (q (q (w 0x49e00080530b72 0x4ec074809b01c9 0x82c2dc8127025e 0x20c21281d300a6) (w 0x4842ae40e58002 0x22c431c85ef1156 0x41b7861f0076 0xb1a090c0e500a6)) (q (w 0x1a34027819707f2 0x1a1c2ae82a302ea 0x13542688499098a 0xb7c297885f06ba) (w 0x48401d827304d2 0x108c029836f01ca 0x2aa072c0010106 0x3e4089829301de))) (q (q (w 0xe6c09984590112 0x13c3fb40ef8e8a 0x131419a855d0546 0x3bc297873d09a2) (w 0x14c1b7826905be 0xe5c21281d30846 0x20c00080e50736 0x1572041c0530076)) (q (w 0x39631c88ab1146 0xf1c13c82fd0639 0x182c40f82bd07b6 0x107422686c90312) (w 0x410580530106 0x20e19e861e80a7 0x146c1d6830509b1 0x20c1b7818c81df)))) (q (q (q (w 0x1d6207cc00100a6 0x2cc29141218452 0xeb426c86131056 0x45c02586e2824f) (w 0xa8c04781270236 0x62610e83ac824f 0x3bc093821b10be 0xd5c193836f01f2)) (q (w 0x40418303025e 0x4b409040ef80a6 0x3bc2c5859f0aaa 0xc9c000836f0106) (w 0x41c580ef80a6 0x30405f800281f3 0x1cfc415800f0976 0x136432186130b62))) (q (q (w 0xa8c16a86e30756 0xc341ab8003850a 0x1704181832706de 0x3bc1cd839700a6) (w 0x226a007c0f90002 0x162c2cf85c10e02 0x3bc1cb839b001e 0x3e029800106de)) (q (w 0x3c02980830669 0x15f421640bf8002 0x224074811305da 0xec10580e5026e) (w 0xc0c09783570752 0x2fc1d4800f00a6 0x3c0018744801f 0x14c193836f061a)))))) (q (q (q (q (q (w 0xe29780bf0002 0x155c42b80b308ed 0x59426c400f867e 0x89c007832708d6) (w 0xcfc20e83030fba 0xdbc00080530006 0x138c25986c0801f 0xc9c1b7858b075a)) (q (w 0x107418187dd044e 0x15142aa812b0002 0xcfc007859f068e 0x1bc2007c0530006) (w 0x1f7400788c904a2 0x1074029833f0606 0x43a280010006 0x602980030686))) (q (q (w 0x99405886a30955 0x5a2001c8ab0a4a 0xb7c28f8703077e 0x8dc2f887270a26) (w 0x3e2c385510af6 0x145446985cb1155 0x14e31b8263095a 0x2ce3d38437115d)) (q (w 0x14e1b780530a56 0x145434c40bf8236 0x3060d08265095a 0x156c2b487170f85) (w 0x1584058822e81cb 0x39607280c10aa6 0x39411382dd1089 0x1df40da800b0896)))) (q (q (q (w 0x206c08d80bf0f3a 0xdbc000800f074a 0x26c3ae40bf8742 0x1abc0bd40e98616) (w 0x89c42282210072 0x14c0da80e901ca 0xdbc000800f074a 0x14e1d080bf0766)) (q (w 0x39629d81290a99 0x392077c59b0c6d 0x3a4072c11d07ee 0xecc02980ef036a) (w 0x400783a1017e 0x166c295405386de 0x44c1598632817f 0xd0409c80890c02))) (q (q (w 0x18dc059800281df 0x23c199400386de 0x3bc2d78003036a 0x40078053074a) (w 0x1572001c36f0742 0x2ce31b88ab023e 0x78c19183cf0ffd 0xc05981b5011e)) (q (w 0x3c029834101de 0xe1d0800106de 0xcdc007c3cb0639 0xe8400182fd0a22) (w 0x14e00085288007 0x22ca001c0030a5d 0xc0008585004e 0x9c150888c804f))))) (q (q (q (q (w 0x16f429540038006 0x9e08d819d082a 0x99425586130e79 0x2ce2d7852b046e) (w 0x154c15184cd0ba9 0x46c01382df0166 0x112c00540278a6e 0xdbc19f80268167)) (q (w 0x172a013c3a10006 0x162c077c2370cd2 0xdbc01385a50aaa 0xcfc11640278236) (w 0x476355852481f3 0x47426a848111ad 0x14bc291811b0fda 0xe9440d80270e0a))) (q (q (w 0xc19f836f01f2 0x21f441240038742 0x3e60468764804f 0x19d208ec9010211) (w 0x27435b411f8bd2 0xe441c409d82be 0x199a090c8450f2a 0x4cc0f24127818e)) (q (w 0xf5c20b4129847a 0x1a1c289816908a2 0x8d426886130caa 0xfb4151872706b6) (w 0xe5441f82688257 0x106c3cb412d8722 0x147c30184fb0a26 0x4de16a83ed09ea)))) (q (q (q (w 0x160409b86f302d1 0x161409582df025a 0x4ae1b785870af6 0xd6c268868702d1) (w 0xdbc1df88d30546 0x984295413785be 0x1fb40cb85c30956 0x89c11281730b5e)) (q (w 0x26c26b8121019e 0x10241918137013a 0x20fc05d812d04fe 0x65c2e68266825b) (w 0x16bc3f681730c6e 0x3cc07681350446 0xa5c00e41378236 0x9fc09681370776))) (q (q (w 0x48209bc83f0176 0x4dc04e86ef03a6 0x19e4295412d825a 0x5cc2d784e10fda) (w 0x3c407986bb01d2 0x6d404e8121044e 0xc095812d111a 0xcfc0a640e98002)) (q (w 0x1a6a095c391072a 0x180c27d882704be 0x4b616a84f50a3e 0x16a40b4866b0d31) (w 0x53608e8524826f 0x68416a812d09f9 0x161c2bd858102d2 0x5a427785d4825b)))))))) (q (q (q (q (q (q (q (w 0x20d20b2c5a90b1a 0x5941d684d90a3e 0x88c07b81730236 0xc9c1df800b019e) (w 0x63406587bc831b 0x6fe15182ca831b 0x1e64095836f0319 0x6363bd82bf068e)) (q (w 0x2b427087ed0299 0x5a42b4414d86de 0x1364240851f1112 0x46c0b283ad09c6) (w 0x1d404c814d01ee 0x6340038283064a 0xc9c1a3877b057e 0xefc0968799001e))) (q (q (w 0x400180e90256 0x1844110400f86de 0x13843f688ca829b 0xdbc056835d09aa) (w 0x6363b6822102cb 0xeb20eec3ed0b51 0xa8c1f181dd00ee 0x1344309868709b2)) (q (w 0x88405680c706ba 0x5340c68327068e 0x4b400782df0812 0xc074812b077e) (w 0x14da007c36f0002 0xefc09b814d8e2a 0x9c0048674831b 0xdbc0c64027904a)))) (q (q (q (w 0x79640784d8831b 0x45402582d50756 0x8940b988348437 0x8761d684d90a3e) (w 0xc94025827b037d 0x17a410b809f007e 0x1364321821d0372 0xa8c3dc403f875a)) (q (w 0x86c03b803f05be 0x21d42c9403f877e 0xd1c01f81368373 0x89c154818d064e) (w 0x201407980f501e2 0xefc096800f048a 0xdbc00080030256 0x17f4295403f81d2))) (q (q (w 0x16bc27087ed0a4a 0x154192811500ea 0x1414186750812 0x89c07880f3007e) (w 0xdbc1df812d001e 0xc074812b0002 0x6bc1a38748801f 0xfb434d83a309f6)) (q (w 0x160415181a105aa 0x48201fc5870af6 0x12cc13340f5813a 0xb5432c84e3025b) (w 0x46c2d7852b0a62 0x6a209bc0c70b8e 0x804412818d880e 0x88c2f4817902ae))))) (q (q (q (q (w 0x108430887bd0442 0xdbc095803f026e 0x5940c682208353 0x7c3b282df011a) (w 0x4ac01f81a90eda 0x4ac01f80f506de 0x115c060416586de 0xeba0c6c5a90b1a)) (q (w 0x1c542c941a98f8a 0x63416a81a907e2 0x3020c6c1270b5e 0x5342d4858d09c2) (w 0xfc0b28227031a 0x47a060c36f0256 0x13c3fa414d8c22 0x15cc2b285470342))) (q (q (w 0x1ec44441658b1a 0x56438483d2831b 0x126432182d5014e 0x5941d684e309b2) (w 0x5e408d815707ba 0x2411180f702e6 0xc9c210814d0c22 0x29e09b83470242)) (q (w 0x15942a3812302c9 0x1dc0c441378b1a 0xc9c05680c7026e 0x12c46e853082cb) (w 0x88c2d7811902e6 0x3dc0a3811b0132 0x29c003809d02ca 0x108415f812b06de)))) (q (q (q (w 0x124a053c347064e 0xf4c0ac8199105a 0x102c2d783dd082a 0x12c18c871302ae) (w 0x51e21081150226 0x12cc28a86990371 0x1dc1d684e309b6 0xd1c1938147026e)) (q (w 0x4dc0da8788826f 0x89c078824501e6 0xe7401f80c1014e 0x3a4095800f0a22) (w 0x14bc001800106de 0x88c338884c801f 0x9bc0b68611023e 0x19740d2403f847a))) (q (q (w 0xa0c0b683950bba 0x236411e826f007e 0x2362053c1410076 0x9a010c5810042) (w 0x7ec1ab402783f6 0x88420480270606 0x46c2f74027847a 0x144401f813d06ae)) (q (w 0x4a4308836f004e 0x5e40ab823d0242 0x8840d8814d0446 0x1482013c23d0c22) (w 0x9c010403f80f6 0x3c00080a7021a 0x23b42f740278006 0xdbc31c8765011a)))))) (q (q (q (q (q (w 0xc0c04683568183 0x11d200fc01f064a 0xd740608613064e 0xdbc04e8639015a) (w 0x434141801f05be 0x9bc09e8206803f 0x5ec0d881510302 0x8f400f82230442)) (q (w 0x4010809d000a 0xc05380210252 0xfec0138001001e 0x7941d7401f801e) (w 0x14c4010c2d50fda 0xc40d880f70236 0x53411187bd0442 0x9e0ff823d0c22))) (q (q (w 0x861b7811b0041 0x12043f68673112d 0x88a018c82b09aa 0x9bc01880ad008e) (w 0x9c00285310042 0x4a40ff823d06de 0x158a010c12b0a52 0x15142b884430252)) (q (w 0x167c11e81ff01ea 0x7c09580210afe 0xc000836f001e 0xbf4184887a8003) (w 0x1e6436482028007 0x2082007c2fd0612 0x11a200fc23f0cba 0xc0c0074021867e)))) (q (q (q (w 0x217416a81a8801f 0x89c013c5310b5e 0x14c1b7800f0fba 0x44468021083a) (w 0xbf436187dc801f 0xd1c36481f9033a 0x10740298021001e 0xa42007c001111a)) (q (w 0x4ec30f88ad013e 0x1f7417e819c8043 0x1d8c3df826f0042 0x7dc0ff87d1028a) (w 0xaf43bd844d0d92 0x14c007823f10b6 0x3e000888d083a 0x10743bd83db0899))) (q (q (w 0x223400787450736 0x9b431e400f8002 0x187c0418795108a 0x860db86ef03a6) (w 0x196c151850706b5 0xa7416687ed0b5e 0x2084121815702de 0x1d404786af01ca)) (q (w 0x2cc19182df080a 0x9fc13483c50f3a 0x8430f8083013a 0xc000836f0726) (w 0x2112010c053001e 0x9a018c7950072 0x90c123815703e2 0x2740058031044e))))) (q (q (q (q (w 0x14c010800106de 0xf2c26b4021801e 0x840038009036e 0xa043574021801e) (w 0x2114018827902f6 0x841cd82490242 0x3c00080530006 0xc01d800e8007)) (q (w 0xc412388048007 0x21ec176809d0016 0x3c0018053083a 0x193429240018002) (w 0x2ec41f87688007 0x860128022801f 0x8e312843f0b0d 0x2182012c43d0a79))) (q (q (w 0x1242013c1070b76 0xb2201cc04f0342 0xe043b340478912 0x3e1c1800e80a7) (w 0x29e417866f022d 0x2ce15181750c11 0xb22060c5b50efd 0x34442040e9809e)) (q (w 0x3ce2eb810a81e3 0x28600280090141 0x2aa07ac645075d 0x191a086c3b70ca2) (w 0x4d43f9412b85aa 0x4f606d836a826f 0x1860d980610449 0xbca0a3c4c1058d)))) (q (q (q (w 0x1adc35d87950306 0x5960e28660829b 0x2aa0b6c3810555 0xdbc415407380e6) (w 0x67636e82c682df 0x13141da82cd058d 0x42408e847d06de 0x35c0e4411d8546)) (q (w 0xa3c013857e834b 0x21741f8858c804f 0x1c04b87728353 0x6ce0d08734835f) (w 0x1720dbc313020d 0x73c10241b9865e 0xa5403941bf8892 0x13c3d5407384ea))) (q (q (w 0x209a0e2c1a10baa 0x207c0b241cf86e2 0x20820b2c1810316 0xbc20c0c1550852) (w 0x62e17e836500d2 0x9ba041c0830d15 0x3841b441d3903a 0x157c2b440e186ce)) (q (w 0x7e6471858c83cb 0x1bda0cac1a10329 0xb8c24641fb88e2 0x51e0a383fe8407) (w 0x1afa0fdc1fb10e9 0x19c40e94205826a 0x31c12482230266 0xe5c09f83b8842f))))))) (q (q (q (q (q (q (w 0x8763fb85a88437 0x7e2112c2d50a61 0x1dc2a385650246 0x7e60d0869a80ef) (w 0x8b61c982470fcd 0xbd2067c0cf1081 0x5e40c9422f85fe 0x8d63f8858c8327)) (q (w 0xb2211bc3630015 0x6dc39b423d861e 0x6de30984790162 0x2202126c4ab0a4a) (w 0x2b40da87950396 0x12ac23c86cf004e 0x154c2a6807d0baa 0x10f4072854f0a72))) (q (q (w 0x1f62278359110e 0x1d1a072c3750d31 0x38c034840f082a 0x15ec0da87950062) (w 0x144c07282270462 0x1b6c2b68561036e 0x10f40758375049a 0xf92072c359110e)) (q (w 0x1b1c1df884502e6 0x32c1ac81b5061a 0x7b427b88870f2a 0x7d403e40cb848a) (w 0x1f629580e50196 0x57c104808b0d6d 0x1f42ac82450242 0x55444380e5086a)))) (q (q (q (w 0x1f621e852702a2 0x282065c15d0e65 0x32c35b81cb0e9a 0x6d4285830d0cea) (w 0x16dc2b340a1910e 0x1adc402807504c6 0x89c05080ad0196 0x221c0da84350a16)) (q (w 0x14a4295807d110a 0x28620e814480fb 0xd8a065c01911ed 0x1642072c0610306) (w 0x3940bd40eb886a 0x10b2030c00900c2 0x1840f1814d079a 0x3742094061836a))) (q (q (w 0x1dec13640dd8012 0xba421840e584f2 0xf6c27f41218fa6 0xe001852a828b) (w 0x3620aec41d0815 0xc411b40d986fe 0x7b6002844a836f 0x104a104c2730501)) (q (w 0xa6403942318012 0x5960c3816480e7 0x150a0c3c3270bc9 0x3243324237827e) (w 0x117c15e881e849b 0xf741ed876b04f2 0x1c74434425f883a 0x2a130c2e90662))))) (q (q (q (q (w 0xad41b54269890e 0xeda041c3810106 0x19240b7427f8282 0x178c16684930772) (w 0xb407b40b38166 0xee0f7803a81ef 0xfa20b7c20d081d 0x1ec2b841ef883e)) (q (w 0x1ea4297420d8a8a 0xb54294852b0a6e 0xa1605e83608503 0x3fe42980ff0211) (w 0x1692140c2810a61 0x87610e828d8546 0x116a142c6490509 0x1592147c87f0db2))) (q (q (w 0x63c22d41c5838a 0x13c2b2429190fe 0xa562da85d48527 0x2a14bc2d50801) (w 0x1194298426d84da 0xa860688542853b 0x2aa154c81f0a65 0x107436441cd839a)) (q (w 0xab60f987328557 0x231215ac41d0bc1 0xec29342bf8076 0x8bc36988e88597) (w 0x87c0ef87bf0daa 0xb761238461030a 0x5b4359835104d9 0x8b421382dd01be)))) (q (q (q (w 0x61411187bf0daa 0x1b5a0b6c24708c2 0x61410f84a9045a 0x1b540b6824708c2) (w 0xb760d083fe84db 0x412171c16d0b31 0x159c2d18559009e 0x1b2c06785330866)) (q (w 0xb8c0208075021e 0xedc166811b04da 0x5540b685d1076a 0x61411186d502a2) (w 0x1da2020c24708c2 0x8b4474861f0d4a 0x2002020c0410702 0xe0435780e30116))) (q (q (w 0x118440f80cb072e 0x1e5403081850016 0x91c02088450062 0x48c29040318076) (w 0x18601d88848083 0x88411181b103a5 0x32e22288768117 0x33e43f82ab0e65)) (q (w 0x38e172833b0641 0x1a9a082c17503ad 0xa4406741238176 0x5b611c88ba819f) (w 0x616064887309bd 0x1a6a0d8c03b0a55 0x16d42dd41d78b5e 0x64423142218efe)))))) (q (q (q (q (q (w 0x5320c8c2570202 0x1b44363806900ca 0x18142f24065836a 0x1be411242398baa) (w 0xcfc2984257859a 0xaae2ea859284db 0xfac12985af028d 0x2174441845b10fe)) (q (w 0xc9c1a387bb0dc6 0x10ec299800104ae 0x14da0a3c43d0a5a 0xd640008147019e) (w 0x10f4296843b0a66 0x14cc13680ce828f 0x94e21e852d0876 0xedc08d813b0555))) (q (q (w 0x51c12985a9067e 0x95c16384c90966 0x10ec29983590002 0x75a0a3c43d0a5a) (w 0x14c419f83b70276 0x13ec21e852d04ae 0x14b412b82c70c86 0xf040b44253887a)) (q (w 0x16c17084cb09ce 0x1bac371835b05ee 0x1a3c0a3825306e2 0x95c16384c30c92) (w 0x14b41ac8001113a 0x16e21d8533087a 0xc820a3c33f0775 0x5be172841f02de)))) (q (q (q (w 0x57420682ed0d21 0x11242074253883a 0x14bc0ba883484db 0xeb4155c4d90a3e) (w 0x6ec13642e18cae 0x2274049831703ee 0x14b421d85330416 0x1032136c1d5087a)) (q (w 0x12c16442e38376 0x9ec0dd80670232 0x10f429683250822 0x82c21d853303aa) (w 0xb8e17682e28377 0xec426c86430375 0x82c136832705c6 0x14cc0ea843d0a5a))) (q (q (w 0x227419f82250876 0x2274224843d0a5a 0x1ad20ddc89d03ee 0xa441708133008a) (w 0xc9417680710e52 0x1dec00081f70796 0x9b40dd83bf04c2 0xcfc193843b0a66)) (q (w 0x14b444e8339068e 0x39c3664045887a 0xec2073c2e904c2 0xcfc19382250556) (w 0x22743bd80e7077e 0x10f4296843b0a66 0x9b63bf85368377 0x1f22129c25310fd))))) (q (q (q (q (w 0xba43ea80d50126 0x9b40eb859281ab 0x138c26e84b30caa 0x412982250762) (w 0x14cc02281bb01aa 0xcfc193820b0876 0x75421e852d113a 0x14b444e833f0a62)) (q (w 0x7bc18e4045887a 0x3ea06ac77b04f2 0x32433340fb826a 0xdbc07a82c68377) (w 0x3d61b68369053e 0xa7c26c889f06cd 0x2b4084819d08f2 0x50c22e40f581ea))) (q (q (w 0x3de07b8114833b 0x1ac20ebc469019d 0xb620f7c00110d6 0x14e15b81e100a6) (w 0x1a5a0f0c7d30a65 0xb220c5c18b080e 0x107432e420b8992 0x7a129c03b0bee)) (q (w 0xec1d982b503ae 0x59422c401f91d2 0x55411f803b04de 0xec43f865c82cb) (w 0x23a40b2801f047e 0xd2c14c810c803f 0x22b4052819d0c3e 0x74c1cb83810f7e)))) (q (q (q (w 0xec0a1808b0c42 0x8b44748155047e 0x214039401f803e 0x67406985e90c3e) (w 0x22c0e98165043e 0x4ec10b86211032 0x55411f822d003e 0xec463401f91d2)) (q (w 0xf2c1e6802080e7 0x444087812f0016 0x1efc0a887cd01ae 0x57441486bd01da) (w 0x554103887f0316 0x59400f86bd02a2 0x23a40398253043e 0x208200fc03b047e))) (w 0x23a400f823f083a 0xfc03b111a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,133605495619799),(1,105563720744993),(6,11143157508501051621416),(7,1089994819714605213),(14,1044959372861169862),(15,139102583791803),(17,104581381537565557044248668),(18,100065759387672),(19,86446239720617418101612566),(20,4206150415770865549360),(23,1753203),(24,1139534413333717165),(28,35737819152415),(29,1581239),(31,83566574952471),(32,83567246057503),(34,977368534273679392),(35,12323397936960361390094),(36,66498447071048940483936394),(41,9187568543527071310033),(42,118211594018951),(44,199018853187643),(45,716122373497479182),(46,544757696257681158551681302668),(47,544757697290793403921059741836),(48,1581143),(50,8966135553199758074039),(53,8929174493463661822102),(59,1008911880251703329),(60,972895729294131338),(62,58034269075629479643529248),(65,626472622208456088110457610394),(78,1094492919501873287),(80,1139547611231387825),(81,963870386017198219),(83,968361891486474382),(89,68007980721286483038912526),(90,1751932692720738310),(91,1824007878944710662),(92,1121520016233693344),(93,123709890822301),(95,105563586494497),(96,1292601816894627872),(101,1621353596187115559),(102,1094495670428213395),(103,1139547611231650008),(106,9187573041628402254024),(108,1013430326440222859),(110,1139531114798833811),(112,66499000698567076326113426),(113,1094492921246458006),(114,9187446939189165613191),(115,1094495120404357279),(116,183623811121183),(117,136352327458880),(119,563000535318528029),(120,8080516178031825715357),(121,1771076599854733115406),(122,66196436693305051794628622),(123,3813538712263556332951467646402699),(124,118761685459079),(125,1013410532143898771),(126,436897544514297878),(127,86446239720617418101612558),(130,562985691509088304),(134,557138306314228841378277933192),(142,68010046756607893960867854),(143,1094477524124123270),(144,8966104026350682955926),(145,1013424278790725789),(147,968376734893449369),(148,106115422740637),(149,436897547064442894),(150,238048629882912),(155,1013412731167154326),(158,990912328102273183),(162,1139547610560569563),(163,1121520016703488160),(165,1657522583018905645),(166,1094477526070411414),(167,222104838832168),(174,1139547611231699154),(176,162179173138438),(180,199019994038363),(181,1044959372861169865),(182,1094480824873951386),(183,9187573042178493685946),(184,1908953),(191,986394431937814670),(192,139104932561077),(194,986376289995956359),(195,193528609906720),(196,3579082731499056005146),(198,1288059732145463321),(200,76473561092620302077370516),(201,71333560175304735051579531),(202,166030618214438),(205,118761685377162),(210,9334894775043940933771),(211,1573041),(212,1008911880117485601),(214,1117015867252736089),(215,8929061901822569209991),(216,1499200),(217,57179973885984),(219,8965964399369407094918),(220,544756789563316447579800273036),(221,986406526565720217),(223,1103501218603778216),(224,4206267508811085643807),(226,8264852966543924215840),(228,9334894775043940892811),(230,7969808679346279465096),(231,1585335794821455904),(232,11544125583),(235,1139547611231690968),(238,138553498378336),(240,1017933926738837618),(242,9298140900133566644254),(245,544988886595018784),(246,8966085996559346163851),(247,1094498419341975761),(252,202318528774209),(253,486442090432528416),(257,8080646800015957262486),(258,1013430875927601309),(260,118210990121095),(261,237499880882190),(262,8043600154838469697559),(263,86871888822305),(265,94909827262544455567630362),(269,1139534414742790297),(270,12323560071504010903566),(272,37782289463144990367801366),(274,1835089),(279,1103514964244193426),(280,1139513522344116371),(281,1842040971433844776),(282,8265006121920630620221),(283,1013430323218956441),(284,53332220059680),(286,1504251209648308238),(293,106115557032093),(294,986375740105891990),(295,87971601760390),(299,136903963369553),(302,532529),(303,9335174031210549248187),(304,1094495120403980438),(308,990912328638808198),(310,1441290423586218016),(312,216059672625224),(318,4612122911575667638301),(319,1013430876934512797),(320,76170591758956944251289632),(322,1878051077895970847),(324,133056477839526),(326,138553095848011),(327,9335174031209676570792),(328,1139547611231649965),(329,123155906297871),(330,19260776480),(331,202317119627312),(333,1139544310817661106),(334,123158188490785),(336,1013430325232271517),(338,1771076599854733148174),(339,990912328303599755),(340,1139547610761625714),(342,136901882732716),(345,118761685377159),(351,1581171),(354,183624549400646),(357,1581110),(363,13578388964699202461728),(365,1835217),(366,202317387923521),(371,133605428519125),(375,1089990971155439762),(381,15101239507),(384,65289853522512868277403784),(389,968374535937319046),(399,7969961829224621981831),(405,968376736504135827),(407,1745105),(422,136903761952921),(424,136904298930380),(426,9298280542513307295960),(431,1013416029702013070),(441,12766128789284396204058),(451,134156727574675),(455,123158188458017),(464,1135030266232520860),(465,486442092244508704),(495,436897547332878367),(496,824246153520562329),(499,199019993841706),(505,990912328102273181),(510,202317388120129),(533,9298023790046486437952),(534,133605830647955),(535,9298280542513307254996),(545,436899745081057305),(547,563003284097818656),(557,1139547611231781084),(563,100615985488010),(566,3173164278885084381190),(567,1013397337870090382),(569,3514655),(572,3383583),(575,136354475982944),(576,3547423),(577,35736678301710),(578,1765477032278016054),(579,120960977617035),(581,8080642294216769265798),(583,3350823),(586,7932924208843878195342),(588,3547439),(589,968374535870169230),(590,4427691501835755520039),(591,3383611),(592,2580783),(593,1121520016233332893),(594,1094495670428688586),(595,1032515441575152628214060523546),(601,3547457),(602,213310893555784),(603,1837534626315943990),(604,1824026575072108616),(606,68725584125981),(607,190771777732696),(610,3481935),(611,3514703),(624,123158188507169),(626,3219811),(628,183624549400590),(632,2973999),(633,86446461225662594498912288),(636,623987669836029326546763505686),(639,139103053766856),(644,972895727683518602),(645,103366643826860),(646,14161502355),(647,3984857043629607616544),(650,3416445),(655,3383659),(673,1013430323420307610),(698,16644980918),(705,990912328974688403),(711,133055269830720),(714,986391685037818015),(716,16644980950),(727,1572913),(729,1013428127618662560),(735,2398292919958622093326),(736,119311441690777),(737,3383599),(738,12986944725439260139551),(740,1292586425275514912),(743,111610229284998),(745,8966104026902922166476),(746,21475368992),(748,2031830),(749,136353804664890),(751,1288079525166710815),(752,16644751542),(753,166030215610382),(754,193520556769312),(755,226503757791264),(757,950361788171845811),(758,138555110105300),(761,1013430876934234265),(763,139104596893867),(764,2629947),(765,1139547611231568050),(766,19647258394216945615552526),(767,1013430876934512799),(768,1013428124329910414),(769,3514721),(771,1445708812874547232),(775,1013428676837245085),(776,102814874558598),(777,3383643),(778,534854175943384603354314457224),(779,1558365324012306458),(780,2580767),(783,139103322218696),(785,1094495120471548102),(787,120407194820742),(789,117660630564928),(790,138552827887740),(792,9298140903431966556219),(793,102815008776326),(794,136355683762240),(795,136352328237120),(796,136354475720800),(797,1139547611231699122),(799,2398346971950713405454),(800,986406526632845459),(801,3383631),(803,3579064711052024610830),(804,3416411),(805,1139547611231748312),(807,1135009371148263485),(810,3481969),(811,1135030266030686301),(815,292760366608547854),(819,968361341596418201),(822,986406530055766216),(825,123155906756641),(826,102816283836554),(827,166030215528462),(828,2398346971950981840910),(829,1135026963334570077),(830,8265136746105329164440),(831,103916399558813),(832,136351925076011),(833,8929066404872709161106),(834,111611907031174),(836,139104060407989),(839,3416427),(841,114861530536310719229165648),(842,1013416029702013078),(844,208915598639164),(845,202318528774192),(846,1013431426891849943),(847,7084252354570109820987),(850,123709622509772),(852,8043730777923791315082),(854,100616455241779),(855,136352328163480),(856,123709890977992),(857,1139547609688015048),(859,1094477526070509718),(860,123709555318944),(861,1094477526070542490),(863,123709823721632),(866,1094495120471548054),(870,120410617782426),(873,1121520016703504534),(875,120960977617100),(880,986391685037965471),(883,29319698112917294823981070),(884,1445705512124678175),(890,138550948364331),(891,202317388062785),(892,1121520017039089872),(893,136901480054956),(902,100616522317962),(903,8117288055794293702795),(904,1558314196654088221),(911,9187573047126564462797),(913,118211594346631),(916,16711688364),(918,198467486580808),(919,1878069771875745852),(920,202318528970832),(922,468418346074112032),(927,12323893262000872570952),(929,972895731106177177),(930,139103053611165),(931,208915598835804),(933,8929206035155875692742),(938,4427691495237074911272),(943,716157013214707846),(947,1089990971021205705),(949,139100906021032),(950,118761685508231),(953,8929061901822569136274),(954,1089973376687267975),(955,136903627710614),(956,100953275899622720009322576),(957,136903762043084),(958,118761685704839),(959,1441220604597854240),(960,11806479192865622065184),(961,842273746773524627),(962,842273747646120104),(966,130306826453197),(967,9335174031209609765079),(969,1288112508703596558),(970,1094478076094898330),(971,202318528970849),(977,486445940870938656),(978,9335169527058145902764),(983,1441220604597805088),(984,1013428677374443677),(986,981904030141407378),(995,1139531116342476954),(997,9298023808193931870364),(998,986391685037899935),(1002,73450582456316567458594962),(1004,968376734960574611),(1010,824246153319137418),(1011,1139531665762648237),(1013,9335174031210079281335),(1014,1294351),(1019,183624952004622),(1020,105563719991311),(1021,986391134678106271),(1025,995415378779332754),(1026,16711606444),(1030,9150566928848098377817),(1032,968361891486474387),(1034,136902151078056),(1043,193520556802080),(1047,720663362090942603),(1049,824246703410593945),(1055,1013431426757615773),(1057,6899906541816393212058),(1058,1094478076094898346),(1067,123159932829771),(1070,85772108308513),(1074,2031731),(1076,1094495120403939478),(1079,183623408467999),(1082,175926223011872),(1083,1621361843598065703),(1087,1139547611231649980),(1088,76169411027718040785748122),(1089,138553095626845),(1092,157232310509590),(1093,1288077324331507737),(1094,2031798),(1096,1558314197057232922),(1097,12987642854850899345440),(1100,23689961504),(1101,53332488495136),(1102,2031671),(1106,1753270),(1108,85766269542459),(1110,981871590655615111),(1114,1753143),(1121,10551803340134145040398),(1122,1491059),(1124,139104597057717),(1127,1134951090522292238),(1128,1135009366047850510),(1135,202326044966960),(1136,123157516910679),(1143,1116976276310319127),(1144,1753209),(1146,9298122867041077305433),(1148,118211594215574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2322010c0a10a65 0x17ec2994073884a 0x22e000845a810b 0x1492030c0610a59) (w 0x8ac10840418082 0xba429940a1817a 0x3b62078532814b 0x14ca087c4030785)) (q (w 0x100c0de41118812 0x4ee20182f4825f 0x14ca0a8c41d0a65 0xbb4299416585ca) (w 0x67620385328317 0x163a0dac1b50a65 0x100c31a41bd8806 0x81e201842e83a7))) (q (q (w 0x14ca10bc45b0a65 0x1c7c299422d8d6e 0xaae201874a84a7 0x1dd215ac6230a65) (w 0x1e3c29942b78806 0xb8e201876685c3 0x14ca066c0cd0a65 0x100c3b942e58faa)) (q (w 0xbb63f5853285d3 0x14ca178c40306a9 0x211429942f38c76 0xbde20187a485eb) (w 0x14ca17fc8690a65 0x21fc2994303870e 0xc262018598860b 0x1aa14dc29b0a65)))) (q (q (q (w 0x7b4299406b8806 0xc4e216853283db 0x14ca18cc4030ae9 0x27429940018002) (w 0xb9e1738532813b 0x14ca198c4a50a65 0x47c29943338ba6 0x6be20181ae823f)) (q (w 0x14ca144c4030511 0x57429943358d76 0xcee325853282bb 0x14ca19ec7950a65) (w 0x129c299425f84be 0x20e20180828697 0x14ca0a6c14d0a65 0x100c34141b7836e))) (q (q (w 0xbbe20182ee86ab 0x14ca090c1210a65 0x100c117426184c2 0xa461488532845f) (w 0x14ca147c28f0a65 0x354299416d82da 0x33e067853281ab 0x14ca0b7c16f0a65)) (q (w 0x38c29943578d8a 0x39e073853281c7 0x3a032c0650a65 0x75c299400f8806) (w 0x7be0f7853283af 0x14ca029c40300a5 0x22c299407380e6 0xbee17d813a8117))))) (q (q (q (q (w 0xb121acc2df06e5 0x50c01f435b850e 0x9e415d805c8287 0xc1c051804886c3) (w 0x44c1b08277066e 0x3241c182050772 0xcb42e44049826a 0xac436b42059116)) (q (w 0x3b2158c331014a 0x3242a1406780ce 0x1cbc25640ed826a 0xcc61c18000860f) (w 0x92410d82b908c1 0xc4c03182fe8437 0x14b2031c2e503c2 0xa8c2d141e18ef6))) (q (q (w 0x193c34f85928493 0xb961a087428573 0x14aa189c36f104d 0x84c2ed43638082) (w 0xae4327857a8427 0xd9644985308573 0xd9e21b81ff0a69 0x21b9c1eb0aed)) (q (w 0x50435c413b8276 0xe161c286b286eb 0xee21c3c3cd0459 0xe5c35f821b05b2) (w 0xb661d386d68437 0x4c143802b08d9 0x3f409586e700ae 0x4e16a804f07be)))) (q (q (q (w 0x184437d809d0bb1 0xae17a8241048a 0x30c00480070ebd 0x8f41d8409d8122) (w 0xcb41d840c38992 0x8f61a084e081fb 0x9061b886070efd 0x200a015c02b0669)) (q (w 0x494102413b8276 0x3de00480f6824b 0xda2102c089005d 0xb5407a4287814a) (w 0xbd616a82c881eb 0xda62c580bd0af5 0xdb21c5c03b1119 0x3240bf81850b9e))) (q (q (w 0x5ba0bfc641014a 0x46c053416f8672 0x14bc151805a814f 0x29c025843b02fe) (w 0xec293811b10ba 0x16e29883a90ce6 0x172053c33f1139 0x219202ec337107e)) (q (w 0x46c1dd81ef00a6 0x149c053805b0bfe 0xcc202dc05b0076 0x83c01d85270876) (w 0xeda0c2c05b0ce6 0x16c3398185014e 0x16e01d85270236 0x29e30a83010641)))))) (q (q (q (q (q (w 0x61601d83670a4d 0x62c033405b80b6 0x4361a0810c80cf 0x14bc44184bf06b9) (w 0x154193853105be 0x46c08980ad0566 0x16c14e8099049a 0x83e1a382b280ab)) (q (w 0x6740b2813b0321 0x6bc15980a902ae 0x22340f881e30e46 0xa74126812700aa) (w 0x54003805b021a 0x264089820f0032 0xb0423140a98236 0x9543a281bf0202))) (q (q (w 0xa7402a806d03ce 0x7341a285c10682 0x16c08d80a902a6 0xc9200ac0150132) (w 0x45a02ac32305de 0x5608d8099002a 0x44c0f182190b29 0x154462815f056e)) (q (w 0xa0c04c80070236 0x44c06380be80db 0x5404c805b0236 0x14a4059852e8153) (w 0x45c1c7804b0b5e 0x5404c805b0236 0xc9405280ad0152 0x44c03680990506)))) (q (q (q (w 0x138200ac0990236 0x82405d406d80b6 0x16c08d84e1077a 0x5402d8363002a) (w 0x5402d83628153 0x16c05480028167 0x16c11e40a9802a 0x16c1b180a9002a)) (q (w 0xd0430740a9802a 0x46c1b184e10006 0x2a414c801500b6 0x2ec09d831e8153) (w 0x1c03783b70706 0x2cc1a0808d0156 0xd0405380a90236 0x1c08d80b3011a))) (q (q (w 0x16c00a84e10152 0x46c1a083b6802b 0x16c1b1806d0706 0x23602d800280df) (w 0x1be02d806f0005 0x1261c18049076d 0x124053c05b017d 0x46c08980890136)) (q (w 0xe3a024c0150c4e 0x1bc024805b0376 0x1bc024805b053a 0x1be02d829c8093) (w 0x54005811b1021 0x2a406281128153 0x16c1c780890236 0xb8c05d40ab80de))))) (q (q (q (q (w 0x2ce35283b70002 0x40629a84330001 0xef2086c05b0a55 0x46c35280b90202) (w 0x314021805c8173 0x20441de800b0682 0x10e00a811b072a 0x180408980330d51)) (q (w 0xce053808905ca 0x10c05c405d8236 0x199c0dc404380ba 0x4029810080bb) (w 0x314417802d00ba 0xcc021811b0152 0xce05580490236 0xeda021c1a10209))) (q (q (w 0x12408d843b0002 0x16c01983630682 0x130c142852480a7 0x9ec16f8529058a) (w 0x149c04783230642 0xd8c297834100a6 0xb34019804900b6 0x2a61a380ce80a7)) (q (w 0x16c019805309c1 0x4007800280a7 0x12402d811b077a 0x16c27080530066) (w 0xcc02d823d0066 0x1260c783f4801f 0x16c019800f06c5 0x23415080b2801f)))) (q (q (q (w 0x1041a083bb0d72 0x434036800f0236 0x51c198805c8067 0x454016889d0876) (w 0x26c2938089014e 0x46c00780d70226 0x1f6400a800b0066 0x5600780330236)) (q (w 0x1ba020c0b30b65 0x49c1c74053802a 0x3c019801500a6 0x24c190400f80b6) (w 0x9d4199401585d6 0x3da019c77b01aa 0x14e099824b018a 0xcea02dc0df0391))) (q (q (w 0x9ba02ec0cf028a 0x14da010c2510042 0xc54323406d8f02 0x3ac296406f8622) (w 0x29e4488580811b 0xc22055c00f005d 0x7540e040b3801e 0x37e25585d48173)) (q (w 0x14a4075c2950bbd 0x176207bc52b0a5e 0x3de07b8101801e 0x4361678379075d) (w 0x84a035c31b00d5 0x2bc11488c30c32 0x33413440af8b0a 0x49e02780f4819b))))))) (q (q (q (q (q (q (w 0x4ee052838d0199 0x23c4093c0a5024d 0x51629a886501ee 0x11fc03a80ad05fd) (w 0x5d40d080f3054a 0x14a40a281030526 0x40c270886501ee 0x1fe03f810a828b)) (q (w 0x9620a2c1450a55 0x1a2423083410d5e 0x1c8c3c683b50276 0xe0405282b10dae) (w 0x23bc05682368277 0x2bc07982a50ab2 0x10d402781a10d02 0x21940a2813b0a5a))) (q (q (w 0x1a7419940af81ee 0x19a079c37d06fe 0xa1c06680e10bda 0x29439180f305ce) (w 0x21940a280af0bb2 0x4040d8810301ee 0xc1c1314067911a 0x12c43018364815f)) (q (w 0x3861ea81b2819b 0x56403a806b0641 0x9743f684830b7e 0xbc15588c50206) (w 0x894070844d084e 0x22642e2406b80ce 0x1ac193853101c3 0x974140406b844a)))) (q (q (q (w 0xc9c070406b80d6 0x8ac374826281c3 0x3ce2c0859f0b52 0x167a07bc1a304cd) (w 0x33a075c58101d6 0x2222070c00101c2 0x179c027847900de 0xb540d080e10a5a)) (q (w 0x4054406f81d6 0xf0428f81688153 0x12141d784e509b2 0x40c2c3837100fa) (w 0x2e40ea80670882 0x9c4145873080fb 0x12d405a81068173 0x30c1948311009a))) (q (q (w 0x4341bb80b9090a 0x195430185c5075e 0x12bc25884b308f2 0x169411582630956) (w 0x3cc16a807d0afe 0x1ac037844103aa 0x52c131407d80ce 0x1ebc05b84eb029e)) (q (w 0x136026807e816b 0x3dc02680b5014d 0x12cc24086130caa 0xebc27184d909ba) (w 0x1362c3856b06e2 0x110402682410a6d 0x1ac297806f05aa 0x282026c07d00ce))))) (q (q (q (q (w 0x8840ec877f0bf2 0x16042cf85a90ae6 0x1ac037807d009a 0x11c085404d80ce) (w 0x136432184e30902 0x1ae1a1816a808f 0x132419084810f25 0xb5409582c9064e)) (q (w 0xf5416a81b280df 0x9ec193801c80fb 0x132427180e90bca 0x43c16a81a1025a) (w 0x17203ec02f00fa 0xd0c199407f85c2 0x30a050c27304ea 0xb540d0812d09c6))) (q (q (w 0x1f4093852d009e 0xe92026c531009a 0xedc35c804105fa 0x29e03a81430642) (w 0x9c0a083750081 0x9e19f81d7014e 0xc8c18e818b013d 0x14bc25e85368083)) (q (w 0x413f81d70a46 0xafc21e852d067e 0x1c442a8409f8716 0x192404f857f0b0e) (w 0x9c0eb827f08f6 0x10f4296833f0002 0xec29382bf0716 0x2941298032804f)))) (q (q (q (w 0xe2c01d88a50067 0xec293843b004e 0x14c411284f8804f 0xa44394409f804e) (w 0x131c17a84f2814f 0x13c33b849708e6 0x1d4191827b0206 0x2f41b88188816b)) (q (w 0xd1c10685470a96 0x76c01d80b5064e 0x29c013809f00f6 0x227445a85290002) (w 0x27e165843b0596 0x151a053c2030641 0xc941a3827b00de 0x1ec29680a506ae))) (q (q (w 0x13c01380750102 0x1be21d838b013e 0x16042d483ed00b1 0x18c03f83bf01ea) (w 0x11ec296868f014a 0x13c037810b087a 0xe2c04f803b004e 0x182013c2cb0876)) (q (w 0x22d2013c027001e 0x1862938059801e 0x1492031c27b0511 0x843944027804e) (w 0xb62010c43b113a 0x5bc0bf80a501ce 0x10ec44e8027116a 0x114284406f8042)))))) (q (q (q (q (q (w 0x14c21e852d0a52 0x14b440881f703fa 0x8a029c1ff087a 0x184c32a85150d26) (w 0x209c26c84dd09b6 0x9c029867b05aa 0x14c4010806f113a 0x572010c03b0a4e)) (q (w 0x782011c2f30bd6 0xa4415482bd087a 0xf1419d872904d6 0x8401d80730046) (w 0x14da029c43b113a 0x148c294822504fa 0x14c01080270266 0x42ff40218a62))) (q (q (w 0x3c2964053867e 0x149c02c802080df 0xcc45a40218076 0x8444e80738876) (w 0x10ec02988b48103 0x227401080270102 0x19c29240218596 0x8429540278042)) (q (w 0x18e0ac806280cf 0x602040c2750709 0x7541798023038e 0xc4c10b40238876) (w 0x7ec25883eb0c06 0xfac1d1409f90ea 0x89c18282a906de 0x84026409f813e)))) (q (q (q (w 0x1b9c03f8368816b 0x2d416a87f90c56 0x40c1e2833b064e 0x227401181d50042) (w 0x5d40e240238876 0x8408180230b1a 0x27c2b240238a52 0x17400040b58ac2)) (q (w 0x10f4022852d019e 0x14a40108023016a 0x8e02c889d0876 0xbe40ca872d0195) (w 0x209c1f785c30516 0xa5c37b85e70bca 0x1bd409684e30a0a 0x41403381a10046))) (q (q (w 0x2d603385290342 0x14a405a80430b51 0x8e02c80670046 0x79431880c101fd) (w 0x8409f87ed0a6e 0x419f83b703ae 0x227421d85290066 0x2d621e852d0046)) (q (w 0x162c1b487f90239 0x9b205bc0210ac2 0xfc44484790956 0xcc19f80b703ae) (w 0x2d444e843b0a52 0xfe21e852d0046 0x2dc01f80430ad1 0x14b4019833f03ae))))) (q (q (q (q (w 0x14a421d889d087a 0x41429b403f8046 0xedc09a85af0c62 0x14b40eb80330002) (w 0xfc21e889d008a 0x8c294843b0042 0xfe293802380b2 0x33a021c2770101)) (q (w 0x1492022c7b51006 0x1360338021009a 0x1660cc80630591 0x1e8a031c3db00d5) (w 0x12540f140138026 0x65c0ac804b05d2 0x179c2e18681032a 0x8421981d30342))) (q (q (w 0x1ae01f804d0136 0x13fc3e3848b06d5 0x12c11288d08103 0x1ddc313849b0102) (w 0x68402682b70136 0x1ae035803f00ce 0x26c17483d100a9 0xc8419382388103)) (q (w 0x1de205ac09b00d2 0x132427180b7830e 0x20416a80b5025a 0x82a040c1a10136) (w 0x1ac04040b5825a 0xbc026803f00ce 0x2062d7812c80d7 0x189a035c06b0a61)))) (q (q (q (w 0x2e605282ff0e46 0x340ca81670365 0x1a042f3848f0b86 0x68416a81eb096e) (w 0xc34035802300ce 0x2e604d80b8801b 0xfc05c809f0501 0x8400680670342)) (q (w 0xdca006c06b009a 0x342ec40b985aa 0x27c2238578817b 0x19c03580230ad6) (w 0xf8429f40c1817a 0xae407e857f0192 0xe8c0fd860306e2 0x161c0fc83ed0a06))) (q (q (w 0x30e04f82d50042 0x7d40fd83ed0a95 0x12c08c80c90572 0x84196830f016a) (w 0x13404f82d50342 0x14b403380bd0182 0x19c11c806b001a 0x32622388f4816b)) (q (w 0x179427184b300d9 0x27c0d080870192 0x2f4060804d0186 0x1ac006852d00ce) (w 0x6840108280801b 0x1ac03380bd013e 0x36298800d016a 0x842014c1a10051)))))))) (q (q (q (q (q (q (q (w 0x22a4014404d8d5a 0x4441e9406b8046 0x64391817103c6 0x11bc18582b30036) (w 0x3404d806b026a 0x19c43285290bb2 0x178a013c027007e 0x19c29480df0b86)) (q (w 0x1ae01085af0fda 0x26c00580d9014d 0xcfc3b68015007e 0x3401384390a5a) (w 0x1443f2401580d6 0x1b4c17d800900d2 0x1db400a803f0136 0x9c21c852d067e))) (q (q (w 0x14a200ac06b001a 0x8ac22a40298052 0x12b428a85290a6e 0xf6c22684150baa) (w 0x4d41db836f0176 0x1ac00a81d700ce 0xa2034c00d004e 0x19c03480298572)) (q (w 0x9c010802303ae 0xc12034c00d002a 0x1b630f8291055a 0x25c0af804d0a51) (w 0x89c255800b093e 0x3140f4805f0baa 0x48c15d8361015a 0xfc04e81350176)))) (q (q (q (w 0xd44033806d0052 0x1a41a4834f06a6 0x8c0108015007e 0x360358027001a) (w 0x7d41b140158202 0x3429380150042 0x7d41c740278046 0xa601185270042)) (q (w 0x1c3c0258397119d 0x85201fc11b105e 0x12c0d585e30942 0x44c08b81e3015a) (w 0xfc005809702be 0x7a403885af02ea 0x3ec25182cd065e 0xa40fa85290042))) (q (q (w 0x8c2938015004e 0x7d405f800d0236 0x342938021002a 0xb3437c400d8046) (w 0x86022815c802b 0x32011c2430019 0x36c006402781a2 0xfe06b800c8053)) (q (w 0x32026c0c70019 0x87c006405f81a6 0x1a6111800c80cf 0x32035c1b50019) (w 0x8ec006406d847e 0x2760bc800c80e3 0x3204fc2470019 0x18cc00640a7848a))))) (q (q (q (q (w 0x2ee116800c816b 0x3205ec50d0019 0x1f3400640c185da 0x3163c1800c8187) (w 0x32063c7850019 0xc0c00640c99086 0x33e3b5800c8197 0x32068c67f0019)) (q (w 0xa9c00640d38392 0x366440800c81af 0x3206dc1290019 0x47c00640df8cea) (w 0x39e1f9800c81c3 0x32075c32b0019 0x3c400640f3866a 0x3de09e800c81e3))) (q (q (w 0x3207dc2310019 0x142c00640fd834a 0x40619e800c81ff 0x32081c5830019) (w 0x534006410584be 0x42e0c9800c820f 0x32086c1b70019 0x1b84006411786aa)) (q (w 0x37606e800c823f 0x32018c0310019 0x194006412382da 0x7e00f800c80cb) (w 0x32093c1ed0019 0x4dc00641298ff6 0x4ce1c3800c8257 0x3209ac21b0019)))) (q (q (q (w 0x16c006402b8056 0x16e1f385ac801b 0x16a09bc02302ad 0x1c4034405b8492) (w 0x170c321805880e3 0x17540d984ab07aa 0x39c2a740598342 0x209c1bd829f06de)) (q (w 0x4ee27184c90fee 0x231202bc05702c1 0x56432f413d8362 0x1e209fc095018a) (w 0x162c19380dd001a 0x132427184e90bca 0x5c414440798076 0x2c0af82830efa))) (q (q (w 0x2b407d80d301bb 0x1e603c84810212 0x6f403c81f303a5 0xec3fc858d05aa) (w 0x16616a805880f3 0x13fc00587e701c9 0x6040ab800d0086 0xbf422f400d819e)) (q (w 0x10e18e82ab045e 0x2c0ef809d00cd 0x10c1778723064a 0x3442b886f04f6) (w 0x164067818102ae 0x43c03181f30992 0x4b402781a1027e 0x23e4075400d8342)))))) (q (q (q (q (q (w 0x1e2021c095017a 0x165a006c8c5001a 0x34027843900b2 0x169a006c8c500f2) (w 0x166027843300b2 0x364628079001a 0x40c073868501e1 0x73c1b7842b0b16)) (q (w 0xc9c3be8047104e 0x163416a83ed0026 0xc34027803b0b26 0x13b411980ae8027) (w 0x127443b81670832 0xff416982d10906 0x16a4096850505ba 0x4c0d0807d03ba))) (q (q (w 0xbc02781f30882 0x74a006c00d118a 0x2314006803b00b2 0x31c09b80fe801b) (w 0x35c33640138062 0x156a023c6b1090e 0x47416680b10f62 0x11c14685a5058e)) (q (w 0x13c005812d0992 0xf5417886f8808f 0xfb40fc83fd059a 0xcfc023812d0a0a) (w 0x18c09f877d0342 0x684027810f067e 0x10641198452808f 0x21dc0b3849d09da)))) (q (q (q (w 0x120c1fe82d305a2 0x167402cc3ed03f2 0x4b4282851d008e 0x13c09e81a10872) (w 0x340f980130882 0xec0e94047918a 0x422031c8c5008e 0x4423c815b00ae)) (q (w 0x18fc2fe84ab02ee 0xbdc11382650cf2 0xc4009815302c6 0x460d0804f03aa) (w 0x147400880590b59 0x13c09684330a0a 0x3446280630342 0x8c0c0400d808e))) (q (q (w 0x2ac00685248023 0x44c00b8050801b 0xa0c02a4013822a 0xa0c04c8054802f) (w 0x8e014805f016a 0x3f4296804301b9 0x10e400688c503e6 0x11e1bd80ee8087)) (q (w 0x45c097815502f5 0x24c08c405781be 0x14600680510016 0x8e21c80230a59) (w 0x55c05388df0215 0x14140fa81490192 0x2040d385af044a 0xc2c0058035005a))))) (q (q (q (q (w 0x14b40f9849b0362 0x120c0d840598872 0x3143f281590096 0x16602c80090122) (w 0xa240b8876d0a59 0x140af87e50036 0x10e4462800d00b2 0x6f444d859680b3)) (q (w 0x34233800b002e 0x13402f86570872 0x231402c803f0052 0x10e055800d0086) (w 0x18e0d880598632 0x138c2d382d5016d 0x26c04084330992 0x18c021800d0612))) (q (q (w 0x5cc061406380b2 0x126443a8197044e 0x17c00b40678966 0xc2404b80178052) (w 0x16401f805f0016 0x166021800d00c6 0x10e02c80430165 0x16608d8833071d)) (q (w 0x2600480930ebd 0x5a031c17b00d1 0xd408b40178132 0x1f604e872880f3) (w 0x7f403e80711029 0x10c01d80510632 0xec02b4051805e 0x14400380050086)))) (q (q (q (w 0x14600680b50087 0x14400680170085 0x28c0094017805e 0x10e03c80568027) (w 0xbc4103832f0df1 0x7cc4324051867e 0x26004800b01fa 0xcfc19183c900a1)) (q (w 0xbc00488650136 0x260068017118a 0xc64028c33f0565 0x5c00680990232) (w 0xba02bc02f0012 0x14604b811900a2 0x20c35787cb00c5 0x140cd805503c6))) (q (q (w 0x6400d812b000e 0x14418480970232 0x5c006800900ae 0x4e41028112800f) (w 0x1e003800d002e 0xd7c34a80930085 0xbc00b800d0076 0x1e0068023000e)) (q (w 0x42403a80ad020d 0x2602780071112 0x16342a082d50249 0xc9c15a858a801b) (w 0x3a41d884e904f6 0x1fe400bc00705aa 0x11e426c847d098a 0x15042b68561031a))))))) (q (q (q (q (q (q (w 0x64006852c8033 0x3603b85610b1a 0x1fa00cc0b90c71 0xe4293401b800e) (w 0x149400680770047 0x162c00a84e8801b 0x11f401984c50002 0x15b43fc8637031a)) (q (w 0x342908023000e 0x362928363114a 0x11f4262804f002d 0x56004847909b2) (w 0x4cc08283170899 0xa6c060808502a2 0x2200bc00700d6 0x14ac1b18023852a))) (q (q (w 0x41a006c525001a 0xbe003802908ce 0x201402285f70251 0x1ac0a880850196) (w 0x95c2874043800e 0x41f5845f044e 0x3c0a8801b0116 0x226a022c0070342)) (q (w 0x1c014828706de 0x3342ea4051801e 0x11402882d5001e 0x146006852b0a62) (w 0x2384012832d0471 0x14ac028852d071e 0x3dc151880c804b 0x9c425d873f053e)))) (q (q (q (w 0xdbc15782f90516 0x226c37b85e50e6a 0x190c0d0830d05aa 0x195425886030956) (w 0x18e400785d5095e 0x1784012852b001a 0x149c0398025804a 0x11445a4051911a)) (q (w 0x195434d8536808b 0x6842ea82cd095e 0x11400380010df2 0x116028852b004a) (w 0x22d2009c0130255 0x1340094045808a 0x11408d800f017e 0x22342938025001a))) (q (q (w 0x3dc33e81148027 0x47c0c1803d03a2 0x34014802f0252 0x96003801300d6) (w 0x1c3200bc0170085 0x37c05d802f80be 0x3401ec1270136 0x10e003801300d6)) (q (w 0x10c0d6823908fd 0x4c295800d002e 0x167c11a834a802f 0x195c256889b0aae) (w 0x684056804d04ce 0x1ac04d8045820e 0x112028c0070a6e 0x5c003853700d6))))) (q (q (q (q (w 0x342958013004a 0x15640285d8808b 0x119c01f80f30306 0x1440228097021a) (w 0x4c295800d002e 0x16200bc025000e 0x3400b81a9009a 0x1ac01e40178026)) (q (w 0x10c02a4025800e 0xc600b80130062 0x60c07681cb04b5 0x1c0358129023e) (w 0xfc05380d8807b 0x43423381cb100a 0x1ac1e680bb012e 0x9401e80650bb2))) (q (q (w 0x4c00680070062 0x6c000400d802e 0x2234009c007060a 0x3401d801f00da) (w 0x29407a8530802f 0xf6200dc007009e 0x12e41ff84eb033e 0x110c16a879705ae)) (q (w 0x11e426c847d0caa 0x14c41f6807b1112 0x110400b801b043a 0x222423e84c5009e) (w 0x1cc200dc8b500f6 0x37c088801d07aa 0xc740208005115a 0x3a4163827b051a)))) (q (q (q (w 0x437c827f059a 0x3401d833f0066 0x6c45a804f000e 0x222423e8655098a) (w 0x149c290807b002e 0x2274006803b0a4a 0x6006803b0a4e 0x28405286cd01a9)) (q (w 0x1b40094005800e 0x1601480048027 0x3840ab809d00e1 0x1c09181fd0eda) (w 0x1d541ad852e802f 0x1cc40e1817d033e 0x14dc34c87470d36 0x190c32a8515044a))) (q (q (w 0xeb426c84dd09b6 0x195c2208017064e 0x5e00980db000a 0xa0c19282df0c2d) (w 0x1364309800b0132 0x2b401f805f104e 0x36c0028657002e 0x445a85310026)) (q (w 0x14a005c89d001a 0x3445a8007000a 0xb2c000800b113a 0x3401d8061001a) (w 0x8041c4828e8003 0x1c008805d069a 0xe429540058002 0x2005c5250a4e)))))) (q (q (q (q (w 0x542c4400d83ea 0x342c68591086a 0x2ea009c00b0046 0x1ac000808f0242) (w 0x4c2924015800e 0x5e0f880008027 0x2a009c4e10025 0x8c046400b80c2)) (q (w 0xd6200dc00b001a 0x41c1908023015a 0x6c1a0808f002a 0x4004847b0c92) (w 0x26003800b0026 0x5601380d10201 0x68402d84f1032d 0x5cc00a808d086a))) (q (q (w 0xc09a802b002e 0x2408d800f00de 0x13c009800d0002 0xe29280070016) (w 0x4003808904c1 0xaf41a6833a8013 0x27c01082a9078a 0x32c0ab80a90522)) (q (w 0x140a880110402 0x18b2002c0070002 0x12c033843d0276 0x6842968029022a) (w 0x18b4023854e8017 0x2c098800d887a 0x14ac296800111c2 0x2600180050012)))) (q (q (q (w 0x2241a380f9049d 0x2e45280030002 0xd4161804900d1 0x38408c8037005a) (w 0x1ddc07180b504f2 0x1c044834701f2 0x3e00180050002 0x3c296800d11c1)) (q (w 0x4c41d0852b05b6 0xc00280010016 0x227400c40058012 0x16030852b000a) (w 0x4e41dd81ef1149 0xc00083530be6 0x164468005000e 0x2ec083803f005d))) (w 0x1c0018005010e 0x61400040038002 0x6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h59 h72 h92 h95 h111 h115 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u23 := (R (R (R Z3900 u8 8) u72 72) u87 87)
  have u39 := (R (R (R Z3906 u8 8) u72 72) u103 103)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u56 := (R (R (R Z3914 u8 8) u72 72) u120 120)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z1440 92),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u1 Z9 1)⟩,⟨Z531,Z1781,Z3467,Z531⟩,⟨Z723,(R u98 Z2152 98),Z3830,Z723⟩,⟨(R u82 Z1103 82),Z2358,Z4056,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u95 95) u125 125),Z2995,(R u65 Z130 65)⟩,⟨Z560,(R u53 (R u39 Z1855 39) 53),Z3591,Z560⟩,⟨Z781,(R (R Z2219 u111 111) u123 123),(R (R Z3895 u8 8) u72 72),Z781⟩,⟨(R u56 (R u23 Z1191 23) 56),Z2378,Z4130,(R u56 (R u23 Z1191 23) 56)⟩⟩,⟨⟨Z281,Z1532,Z3071,Z281⟩,⟨Z638,(R u98 Z1950 98),Z3680,Z638⟩,⟨Z819,Z2256,Z3925,Z819⟩,⟨(R u18 Z1293 18),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z3227 u125 125) u128 128),(R u65 Z443 65)⟩,⟨Z665,(R Z2088 u33 33),Z3763,Z665⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z2302 u47 47) u61 61),Z3966,(R (R Z964 u81 81) u87 87)⟩,⟨(R u92 Z1375 92),(R u53 Z2719 53),(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1446 92),Z2958,(R u65 Z28 65)⟩,⟨Z545,(R u34 Z1811 34),Z3496,Z545⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2160 98),Z3852,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1114 82),Z2363,Z4068,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1503,Z3004,(R u1 Z205 1)⟩,⟨(R u92 Z607 92),(R (R (R Z1899 u97 97) u103 103) u117 117),Z3613,(R u92 Z607 92)⟩,⟨Z789,Z2228,(R (R Z3902 u8 8) u72 72),Z789⟩,⟨(R (R (R Z1233 u72 72) u87 87) u120 120),Z2435,Z4140,(R (R (R Z1233 u72 72) u87 87) u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1536,(R u92 Z3113 92),(R (R Z296 u66 66) u72 72)⟩,⟨Z648,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3688,Z648⟩,⟨(R Z829 u72 72),Z2261,Z3938,(R Z829 u72 72)⟩,⟨(R u82 Z1323 82),(R u119 (R u115 Z2626 115) 119),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u92 Z1643 92),Z3319,(R u65 Z450 65)⟩,⟨Z669,Z2102,Z3774,Z669⟩,⟨(R u18 Z983 18),(R (R Z2325 u111 111) u125 125),Z3980,(R u18 Z983 18)⟩,⟨(R u92 Z1424 92),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1470 u31 31) u61 61),(R Z2962 u123 123),(R u1 Z102 1)⟩,⟨Z550,(R u98 Z1828 98),Z3536,Z550⟩,⟨Z752,(R u59 Z2180 59),Z3868,Z752⟩,⟨(R u82 Z1121 82),Z2368,Z4077,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1510,(R Z3017 u114 114),(R u65 Z226 65)⟩,⟨Z622,(R u98 Z1932 98),Z3618,Z622⟩,⟨Z804,Z2236,(R (R Z3909 u8 8) u72 72),Z804⟩,⟨Z1268,(R (R Z2460 u47 47) u64 64),Z1268,Z1268⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z1541,(R (R Z3198 u61 61) u64 64),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z654,(R u56 (R u39 Z2014 39) 56),Z3738,Z654⟩,⟨(R u82 Z906 82),Z2267,Z3945,(R u82 Z906 82)⟩,⟨(R u82 Z1331 82),(R u119 (R u115 Z2639 115) 119),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R Z509 u66 66),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,(R Z509 u66 66)⟩,⟨Z707,(R Z2112 u97 97),Z3803,Z707⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2332,Z4040,(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1428 92),Z2799,(R u92 Z1428 92),(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1479,Z2971,(R u65 Z126 65)⟩,⟨Z556,(R u98 Z1838 98),Z3543,Z556⟩,⟨(R (R Z776 u95 95) u111 111),Z2205,Z3877,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2374,Z4121,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1527,(R u63 (R u59 Z3030 59) 63),(R u65 Z237 65)⟩,⟨Z632,(R u98 Z1943 98),Z3639,Z632⟩,⟨Z810,Z2252,Z3918,Z810⟩,⟨Z1280,(R (R Z2485 u111 111) u128 128),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z423 1),Z1547,Z3222,(R u1 Z423 1)⟩,⟨Z659,(R (R (R Z2060 u72 72) u103 103) u120 120),Z3758,Z659⟩,⟨Z917,Z2276,Z3959,Z917⟩,⟨(R u59 Z1357 59),(R (R Z2671 u50 50) u51 51),(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩,⟨⟨Z517,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3460,Z517⟩,⟨Z719,(R u34 Z2128 34),Z3823,Z719⟩,⟨Z1057,Z2343,Z4049,Z1057⟩,⟨(R u92 Z1436 92),(R u56 Z2875 56),(R u92 Z1436 92),(R u92 Z1436 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u92 Z1441 92),Z2912,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z542,(R u115 Z1792 115),Z3488,Z542⟩,⟨Z724,(R u98 Z2154 98),Z3831,Z724⟩,⟨(R u82 Z1107 82),Z2359,Z4062,(R u82 Z1107 82)⟩⟩,⟨⟨Z139,(R (R Z1497 u95 95) u125 125),Z2997,Z139⟩,⟨Z562,(R u53 (R u39 Z1866 39) 53),Z3594,Z562⟩,⟨Z783,(R (R Z2221 u111 111) u123 123),(R (R Z3896 u8 8) u72 72),Z783⟩,⟨(R u56 Z1200 56),Z2379,Z4131,(R u56 Z1200 56)⟩⟩,⟨⟨Z282,Z1533,(R u59 Z3074 59),Z282⟩,⟨Z645,Z1955,Z3682,Z645⟩,⟨Z822,Z2257,Z3929,Z822⟩,⟨(R u18 Z1306 18),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z3229 u128 128),(R u65 Z446 65)⟩,⟨Z666,Z2091,Z3764,Z666⟩,⟨Z970,Z2307,Z3971,Z970⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1447,(R (R Z2959 u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z546,(R u34 Z1813 34),Z3500,Z546⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2161 98),Z3856,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1115 82),Z2364,Z4069,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1504,(R Z3013 u114 114),(R u1 Z212 1)⟩,⟨Z613,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3614,Z613⟩,⟨Z790,Z2229,(R (R Z3903 u8 8) u72 72),Z790⟩,⟨Z1235,(R (R Z2456 u47 47) u64 64),Z4165,Z1235⟩⟩,⟨⟨Z300,Z1538,(R u92 Z3117 92),Z300⟩,⟨Z650,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3703,Z650⟩,⟨(R u18 Z890 18),Z2262,Z3939,(R u18 Z890 18)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R u119 (R u115 Z2632 115) 119),(R u92 (R u82 Z1325 82) 92),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u65 Z452 65),(R u92 Z1644 92),Z3325,(R u65 Z452 65)⟩,⟨Z671,Z2103,Z3799,Z671⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2326 u111 111) u125 125),Z4034,(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 Z1425 92),Z2753,(R u92 Z1425 92),(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1471 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R u1 Z103 1)⟩,⟨Z551,(R u98 Z1829 98),Z3538,Z551⟩,⟨(R (R Z773 u95 95) u111 111),(R u59 Z2186 59),Z3873,(R (R Z773 u95 95) u111 111)⟩,⟨Z1126,Z2369,Z4078,Z1126⟩⟩,⟨⟨(R u65 Z231 65),Z1513,(R u63 (R u59 Z3019 59) 63),(R u65 Z231 65)⟩,⟨Z628,(R u98 Z1936 98),Z3619,Z628⟩,⟨Z806,Z2241,(R (R Z3915 u8 8) u72 72),Z806⟩,⟨Z1273,Z2474,Z1273,Z1273⟩⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z1542,(R (R Z3199 u61 61) u64 64),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z656,(R u56 (R u39 Z2017 39) 56),Z3739,Z656⟩,⟨(R u82 Z907 82),Z2268,Z3946,(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),(R (R u115 Z2644 115) u123 123),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1735 98),Z3337,(R Z510 u66 66)⟩,⟨Z713,(R Z2114 u97 97),Z3806,Z713⟩,⟨Z1023,Z2333,Z4041,Z1023⟩,⟨(R u92 Z1429 92),(R (R (R Z2800 u114 114) u117 117) u120 120),(R u92 Z1429 92),(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1490,Z2978,(R u65 Z127 65)⟩,⟨Z557,(R u98 Z1839 98),Z3553,Z557⟩,⟨Z777,Z2211,Z3878,Z777⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2375,Z4122,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1528,(R u63 (R u59 Z3031 59) 63),(R u65 Z238 65)⟩,⟨Z633,(R u98 Z1944 98),Z3644,Z633⟩,⟨Z813,Z2253,Z3919,Z813⟩,⟨(R Z1282 u81 81),(R (R Z2486 u111 111) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z424 1),Z1552,(R (R Z3224 u125 125) u128 128),(R u1 Z424 1)⟩,⟨Z660,(R (R (R Z2061 u72 72) u103 103) u120 120),Z3759,Z660⟩,⟨(R (R Z941 u17 17) u51 51),(R (R Z2297 u47 47) u61 61),Z3960,(R (R Z941 u17 17) u51 51)⟩,⟨(R u59 Z1361 59),(R u115 Z2681 115),(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩,⟨⟨Z518,Z1746,Z3462,Z518⟩,⟨Z720,(R u98 Z2145 98),Z3826,Z720⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2345,Z4050,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩,⟨(R u92 Z1437 92),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u92 Z1437 92),(R u92 Z1437 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 Z1442 92),Z2946,(R u65 Z24 65)⟩,⟨Z543,Z1799,Z3489,Z543⟩,⟨(R Z746 u47 47),(R u98 Z2157 98),Z3832,(R Z746 u47 47)⟩,⟨(R u82 Z1109 82),Z2361,Z4063,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z1499 u95 95) u125 125),Z2998,(R (R Z193 u66 66) u72 72)⟩,⟨Z564,(R u53 (R u39 Z1868 39) 53),Z3595,Z564⟩,⟨Z784,(R (R Z2222 u111 111) u123 123),(R (R Z3897 u8 8) u72 72),Z784⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),Z2380,Z4132,(R (R (R Z1231 u72 72) u87 87) u120 120)⟩⟩,⟨⟨Z293,Z1534,(R u59 Z3079 59),Z293⟩,⟨Z646,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3684,Z646⟩,⟨(R Z825 u72 72),Z2258,Z3930,(R Z825 u72 72)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u119 (R u115 Z2621 115) 119),(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1630 u31 31) u64 64),Z3317,(R u65 Z447 65)⟩,⟨Z667,Z2093,Z3767,Z667⟩,⟨(R u18 Z971 18),Z2309,Z3972,(R u18 Z971 18)⟩,⟨(R u92 Z1421 92),(R (R (R u53 Z2722 53) u55 55) u61 61),(R u92 Z1421 92),(R u92 Z1421 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1455,(R (R Z2960 u123 123) u125 125),(R u1 Z100 1)⟩,⟨Z547,(R u98 Z1826 98),Z3505,Z547⟩,⟨(R (R Z750 u31 31) u47 47),Z2170,Z3857,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1119 82),Z2365,Z4070,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1507,(R Z3015 u114 114),(R u65 Z221 65)⟩,⟨Z618,Z1905,Z3615,Z618⟩,⟨Z793,Z2230,(R (R Z3907 u8 8) u72 72),Z793⟩,⟨(R Z1259 u17 17),(R (R Z2458 u47 47) u64 64),Z4167,(R Z1259 u17 17)⟩⟩,⟨⟨(R u39 Z318 39),Z1539,(R (R Z3118 u123 123) u128 128),(R u39 Z318 39)⟩,⟨Z651,Z2011,Z3733,Z651⟩,⟨(R u18 Z891 18),Z2265,Z3940,(R u18 Z891 18)⟩,⟨(R u92 (R u82 Z1328 82) 92),(R u119 (R u115 Z2633 115) 119),(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩⟩,⟨⟨Z497,(R u92 Z1649 92),Z3327,Z497⟩,⟨Z701,Z2106,Z3800,Z701⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2328 u111 111) u125 125),Z4035,(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u92 Z1426 92),(R u56 (R u53 Z2755 53) 56),(R u92 Z1426 92),(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1473 u31 31) u61 61),Z2965,(R u65 Z115 65)⟩,⟨Z554,(R u98 Z1836 98),Z3540,Z554⟩,⟨(R (R Z774 u95 95) u111 111),(R u59 Z2190 59),Z3874,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2370,Z4114,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1515,(R u63 (R u59 Z3024 59) 63),(R u65 Z232 65)⟩,⟨Z630,(R u98 Z1937 98),Z3632,Z630⟩,⟨Z807,Z2242,(R (R Z3916 u8 8) u72 72),Z807⟩,⟨Z1274,(R (R Z2482 u111 111) u128 128),Z1274,Z1274⟩⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),Z1545,(R (R Z3200 u61 61) u64 64),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨Z657,(R u56 (R u39 Z2019 39) 56),Z3741,Z657⟩,⟨(R u82 Z910 82),Z2269,Z3951,(R u82 Z910 82)⟩,⟨Z1341,Z2647,Z1341,Z1341⟩⟩,⟨⟨Z512,(R u98 Z1736 98),Z3339,Z512⟩,⟨Z717,(R Z2115 u97 97),Z3808,Z717⟩,⟨(R u53 (R u23 Z1038 23) 53),Z2339,Z4047,(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u92 Z1430 92),(R (R (R Z2801 u114 114) u117 117) u120 120),(R u92 Z1430 92),(R u92 Z1430 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1494 u95 95),Z2992,(R u65 Z128 65)⟩,⟨Z558,Z1850,Z3560,Z558⟩,⟨Z778,(R (R Z2217 u111 111) u123 123),Z3879,Z778⟩,⟨Z1182,Z2376,Z4123,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1529,(R u63 (R u59 Z3037 59) 63),(R u65 Z239 65)⟩,⟨Z634,(R u98 Z1948 98),Z3649,Z634⟩,⟨Z815,Z2254,Z3923,Z815⟩,⟨(R Z1285 u81 81),(R Z2487 u128 128),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z434 65),Z1606,(R (R Z3225 u125 125) u128 128),(R u65 Z434 65)⟩,⟨Z663,(R (R (R Z2062 u72 72) u103 103) u120 120),Z3761,Z663⟩,⟨(R u115 Z952 115),(R (R Z2299 u47 47) u61 61),Z3964,(R u115 Z952 115)⟩,⟨(R u92 Z1369 92),(R u115 Z2682 115),(R u92 Z1369 92),(R u92 Z1369 92)⟩⟩,⟨⟨Z519,(R (R Z1770 u33 33) u51 51),Z3464,Z519⟩,⟨Z721,(R u98 Z2148 98),Z3827,Z721⟩,⟨(R u18 Z1087 18),Z2356,Z4054,(R u18 Z1087 18)⟩,⟨(R u92 Z1438 92),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z1444 92),Z2948,(R u65 Z25 65)⟩,⟨Z544,(R u34 Z1802 34),Z3495,Z544⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2158 98),Z3850,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2362,Z4064,(R u82 Z1113 82)⟩⟩,⟨⟨Z194,Z1500,Z3003,Z194⟩,⟨Z565,Z1887,Z3596,Z565⟩,⟨Z787,Z2223,(R (R Z3901 u8 8) u72 72),Z787⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z2381,Z4139,(R (R (R Z1232 u72 72) u87 87) u120 120)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1535,Z3085,(R (R Z295 u66 66) u72 72)⟩,⟨Z647,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3686,Z647⟩,⟨(R Z828 u72 72),Z2259,Z3931,(R Z828 u72 72)⟩,⟨(R u82 Z1319 82),(R u115 Z2623 115),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3318,(R u65 Z449 65)⟩,⟨Z668,Z2096,Z3771,Z668⟩,⟨(R u18 Z974 18),(R (R Z2323 u111 111) u125 125),Z3979,(R u18 Z974 18)⟩,⟨(R u92 Z1423 92),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u92 Z1423 92),(R u92 Z1423 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1469 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R u1 Z101 1)⟩,⟨Z548,(R u98 Z1827 98),Z3506,Z548⟩,⟨Z751,(R u59 Z2178 59),Z3866,Z751⟩,⟨(R u82 Z1120 82),Z2367,Z4076,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1509,(R Z3016 u114 114),(R u65 Z225 65)⟩,⟨Z621,(R u34 Z1922 34),Z3617,Z621⟩,⟨Z796,Z2233,(R (R Z3908 u8 8) u72 72),Z796⟩,⟨Z1262,(R (R Z2459 u47 47) u64 64),Z1262,Z1262⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),Z1540,Z3177,(R u39 (R u23 Z320 23) 39)⟩,⟨Z652,(R u39 Z2013 39),Z3735,Z652⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2266,Z3944,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R u115 Z2636 115),(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨Z498,(R (R Z1656 u95 95) u128 128),Z3328,Z498⟩,⟨Z704,Z2109,Z3801,Z704⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2329,Z4039,(R u92 (R u82 Z1010 82) 92)⟩,⟨(R u92 Z1427 92),(R u56 (R u53 Z2756 53) 56),(R u92 Z1427 92),(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1478,Z2966,(R u65 Z125 65)⟩,⟨Z555,(R u98 Z1837 98),Z3542,Z555⟩,⟨(R (R Z775 u95 95) u111 111),Z2200,Z3875,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2371,Z4115,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1516,(R u63 (R u59 Z3025 59) 63),(R u65 Z233 65)⟩,⟨Z631,(R u98 Z1942 98),Z3633,Z631⟩,⟨Z809,Z2250,(R (R Z3917 u8 8) u72 72),Z809⟩,⟨Z1277,(R (R Z2484 u111 111) u128 128),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z417 1),Z1546,(R (R Z3201 u61 61) u64 64),(R u1 Z417 1)⟩,⟨Z658,(R u56 Z2028 56),Z3756,Z658⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2275,Z3952,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u59 Z1356 59),(R u56 Z2665 56),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨Z513,(R u98 Z1739 98),Z3341,Z513⟩,⟨Z718,(R u34 Z2119 34),Z3809,Z718⟩,⟨(R u53 (R u23 Z1039 23) 53),Z2341,Z4048,(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u92 Z1433 92),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1495 u95 95) u125 125),Z2994,(R u65 Z129 65)⟩,⟨Z559,Z1852,Z3589,Z559⟩,⟨Z780,(R Z2218 u111 111),Z3881,Z780⟩,⟨(R u56 (R u23 Z1189 23) 56),Z2377,Z4124,(R u56 (R u23 Z1189 23) 56)⟩⟩,⟨⟨Z244,Z1530,(R u59 (R Z3042 u51 51) 59),Z244⟩,⟨Z637,(R u98 Z1949 98),Z3651,Z637⟩,⟨Z816,Z2255,Z3924,Z816⟩,⟨(R Z1286 u81 81),Z2488,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),Z1620,(R (R Z3226 u125 125) u128 128),(R u65 Z437 65)⟩,⟨Z664,Z2064,Z3762,Z664⟩,⟨(R u115 Z963 115),(R (R Z2300 u47 47) u61 61),Z3965,(R u115 Z963 115)⟩,⟨(R u92 Z1370 92),(R (R Z2699 u114 114) u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩⟩,⟨⟨Z529,(R u115 Z1780 115),Z3465,Z529⟩,⟨Z722,(R u98 Z2151 98),Z3829,Z722⟩,⟨(R u18 Z1094 18),Z2357,Z4055,(R u18 Z1094 18)⟩,⟨(R u92 Z1439 92),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
