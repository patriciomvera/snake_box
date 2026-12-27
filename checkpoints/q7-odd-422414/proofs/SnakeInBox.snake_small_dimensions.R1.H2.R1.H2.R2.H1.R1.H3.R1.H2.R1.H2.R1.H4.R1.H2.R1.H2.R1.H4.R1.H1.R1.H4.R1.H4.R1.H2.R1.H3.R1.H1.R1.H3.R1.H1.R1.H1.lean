import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2521582 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15637749927) (lf 129207314784459) (lf 8389566517)) (node (lf 25840603766799) (lf 26941189333009) (lf 132506252353741) (lf 3440943)) (node (lf 17044108140563) (lf 1515577) (lf 121510733439131) (lf 3277173)) (node (lf 990895282651873428) (lf 4362592303) (lf 196819561267238) (lf 131953073193006))) (node (node (lf 10134610055) (lf 10994736874783114616842) (lf 14027432139) (lf 139104597278908)) (node (lf 96217938927759) (lf 97318524493969) (lf 14295916691) (lf 3375425)) (node (lf 101715094462601) (lf 11584834534455804051482) (lf 53332555767837) (lf 83572547584016)) (node (lf 10671571086) (lf 106115490054320) (lf 15839617226) (lf 138551351017536))) (node (node (lf 900812294652502150) (lf 4094042157) (lf 114912858300615) (lf 3195139)) (node (lf 114908697059465) (lf 3557187603) (lf 16443449557) (lf 3244369)) (node (lf 50029859659787) (lf 68723839311931) (lf 123709890928797) (lf 102264782405656)) (node (lf 35736342732817) (lf 13490512007) (lf 139104127639725) (lf 131957099724906))) (node (node (lf 13624369291) (lf 25841409253391) (lf 62127843434513) (lf 3359007)) (node (lf 12013723795) (lf 12148170901) (lf 53332287332377) (lf 3342697)) (node (lf 120409073901723) (lf 139100906021045) (lf 1843297) (lf 128653330300956)) (node (lf 3154436103) (lf 14027399305) (lf 13577380161131920359472) (lf 3154436103)))) (node (node (node (lf 9799024774) (lf 12416524425) (lf 129206509461643) (lf 16443408564)) (node (lf 43432789794827) (lf 62125695688721) (lf 123709085524113) (lf 3408183)) (node (lf 2080563207) (lf 35737953542169) (lf 990912328639266970) (lf 3187075)) (node (lf 1302559) (lf 4228341791) (lf 7584161833) (lf 119859250413626))) (node (node (lf 13355901063) (lf 129204361732267) (lf 14832771277) (lf 1056863)) (node (lf 113810124955787) (lf 132503030849681) (lf 1744981) (lf 3178821)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 105180088500219139439820828) (lf 102264245534736)) (node (lf 18144022470673) (lf 12953518256) (lf 1941613) (lf 131955220676686))) (node (node (lf 5033287691) (lf 11879686315) (lf 114363102478534) (lf 3293443)) (node (lf 936845489248256140) (lf 3959840787) (lf 16443416725) (lf 3391835)) (node (lf 87421711769739) (lf 68723570860077) (lf 139103053717661) (lf 123155503644696)) (node (lf 53328528744465) (lf 5436416071) (lf 1135039063399416012) (lf 138554572243056))) (node (node (lf 24740957921293) (lf 11142112669538808283150) (lf 62128917192721) (lf 3522847)) (node (lf 14161436819) (lf 16443187381) (lf 14564368537) (lf 3178861)) (node (lf 8043492070650799079562) (lf 139101174472885) (lf 106390194929471084095471648) (lf 95668115193886)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 132506990739632) (lf 96218610196615)))) (node (node (node (lf 4764852231) (lf 32438747504683) (lf 1053962173263995018) (lf 68727329235005)) (node (lf 81605370651179753903570950) (lf 62126769446953) (lf 8855378520966094717072) (lf 3522871)) (node (lf 10671562903) (lf 101716906541208) (lf 1810525) (lf 3416479)) (node (lf 17044242358287) (lf 1581121) (lf 15638003880) (lf 1523770))) (node (node (lf 92918464454791) (lf 129204361715851) (lf 15906480269) (lf 8658067569)) (node (lf 113811198697607) (lf 132504104607913) (lf 6241853525) (lf 3342661)) (node (lf 17044376608787) (lf 103366643826858) (lf 139103322218715) (lf 123154966773776)) (node (lf 35736342749209) (lf 1745101) (lf 68726792478765) (lf 128657491050586))) (node (node (lf 9597722763) (lf 11879686285) (lf 113813011087502) (lf 3482023)) (node (lf 1812127763) (lf 1482805) (lf 1777863) (lf 3375457)) (node (lf 120407060603027) (lf 68723839311917) (lf 9298154428528259072156) (lf 138548666662936)) (node (lf 1417385) (lf 7047094345) (lf 1974385) (lf 1417385))) (node (node (lf 112710479093899) (lf 96768768688294) (lf 132505178595533) (lf 3260709)) (node (lf 86321931657363) (lf 3825623079) (lf 123709622493337) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 123709823844560) (lf 119857371365406)) (node (lf 3288670247) (lf 58829979623499) (lf 7852548147) (lf 3288670247)))) (node (node (node (lf 9597689991) (lf 58827831894059) (lf 6241787981) (lf 14020102025498287898684)) (node (lf 113809185431691) (lf 106114751783085) (lf 5704933395) (lf 3506491)) (node (lf 711652314142883974) (lf 33539064422427) (lf 53332555816989) (lf 3441023)) (node (lf 86441664369572064459407374) (lf 96718788228421268288241712) (lf 1630362445917470762) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 1053944578930204810) (lf 12322848423588720623686) (lf 8657969217)) (node (lf 7600842263877932630150) (lf 1466419) (lf 14832804051) (lf 3359055)) (node (lf 50031738724379) (lf 1548349) (lf 139103053766861) (lf 138548129792016)) (node (lf 53330676293663) (lf 5302181895) (lf 139104396091627) (lf 128657893703776))) (node (node (lf 10403045515) (lf 15906218125) (lf 53331750412361) (lf 3162383)) (node (lf 10403094675) (lf 7852204085) (lf 1728663) (lf 3424615)) (node (lf 102815008776339) (lf 106115557187757) (lf 6510338079) (lf 105563585773596)) (node (lf 1368103) (lf 15638012103) (lf 62129454063665) (lf 1368103))) (node (node (lf 918828892453707914) (lf 1450033) (lf 114912858284177) (lf 3244331)) (node (lf 117108525703317) (lf 1396149973103820838) (lf 12765570287955625001034) (lf 3482023)) (node (lf 121508719730837) (lf 9298010295745849426076) (lf 876643) (lf 1294366)) (node (lf 7046897705) (lf 58829979607051) (lf 203417436438578) (lf 7046897705))))) (node (node (node (node (lf 1138823) (lf 12416589993) (lf 120410282221707) (lf 1675407238955171892)) (node (lf 43432789811215) (lf 62125695688745) (lf 123709085556881) (lf 3457327)) (node (lf 17044108140551) (lf 4362543157) (lf 121510733373595) (lf 3342709)) (node (lf 990895282651873420) (lf 4362592287) (lf 196819158614054) (lf 1425454))) (node (node (lf 11208351879) (lf 10994736881380184383498) (lf 14832738507) (lf 139104060407996)) (node (lf 113810124972175) (lf 132503030849705) (lf 120410819158163) (lf 3473729)) (node (lf 828746454143238280) (lf 11584834534455803985946) (lf 68725987057741) (lf 85771570872336)) (node (lf 10671538318) (lf 106115490054320) (lf 15839617194) (lf 119860592590926))) (node (node (lf 900812294652559497) (lf 3288702989) (lf 114912858300559) (lf 3219847)) (node (lf 792713258540826760) (lf 3959840787) (lf 14564368533) (lf 3277139)) (node (lf 50031738740763) (lf 33539064504349) (lf 139103322218701) (lf 105563317338136)) (node (lf 53328528777233) (lf 13893165191) (lf 139104396091597) (lf 1917034))) (node (node (lf 13624500363) (lf 11142112670088899674150) (lf 62128917192781) (lf 3408159)) (node (lf 14161207443) (lf 16443154611) (lf 53332287234073) (lf 3391851)) (node (lf 120409073868947) (lf 139100906021037) (lf 53332555800657) (lf 131951865233436)) (node (lf 385063) (lf 15638143177) (lf 132507057856689) (lf 385063)))) (node (node (node (lf 1105927) (lf 15637881001) (lf 129207314768011) (lf 2072701)) (node (lf 25840603750407) (lf 35737416605713) (lf 132505178546321) (lf 3424567)) (node (lf 87421443301523) (lf 106115288703129) (lf 120960977617050) (lf 3219847)) (node (lf 18144022454295) (lf 516143) (lf 1621357445551554600) (lf 123157785346106))) (node (node (lf 13356032135) (lf 129205167038635) (lf 15906513101) (lf 1056831)) (node (lf 113811198697611) (lf 106114751766673) (lf 5973385299) (lf 3195205)) (node (lf 972878684850667656) (lf 103916399583387) (lf 105181121517887267174711324) (lf 105562780467216)) (node (lf 35736342749213) (lf 178126521466952) (lf 68727060930667) (lf 1687630))) (node (node (lf 2885902347) (lf 12684992683) (lf 936862535504150670) (lf 3326211)) (node (lf 936845489248256136) (lf 102816485367955) (lf 9003002018649834406036) (lf 3490139)) (node (lf 102815008792731) (lf 68723570860061) (lf 139103053652125) (lf 128653061865496)) (node (lf 53330676293657) (lf 5973286983) (lf 1080994218401956012) (lf 2064508))) (node (node (lf 86321394720907) (lf 97318524510375) (lf 101553901283135817486237712) (lf 3178789)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 15101272265) (lf 3244397)) (node (lf 8043618171440365453450) (lf 106115557073053) (lf 106390194929471083827036192) (lf 102265185058846)) (node (lf 11678318759) (lf 1663051) (lf 132506990543024) (lf 11678318759)))) (node (node (node (lf 2617434119) (lf 58827026571307) (lf 5436448843) (lf 14020102025498824900700)) (node (lf 81605370723237347941498886) (lf 62125695639569) (lf 8855446076609772716176) (lf 3391803)) (node (lf 10268893319) (lf 1531963) (lf 53332555817045) (lf 3359103)) (node (lf 86441664369572614550798358) (lf 35738222010417) (lf 1925227) (lf 138550948364346))) (node (node (lf 92919001325703) (lf 129205167022219) (lf 1695823) (lf 8658067553)) (node (lf 113811198828687) (lf 132504104607889) (lf 5973385237) (lf 3211591)) (node (lf 17044376608779) (lf 103366643826842) (lf 123709890977949) (lf 128652524994576)) (node (lf 53328528793625) (lf 14228750536) (lf 13429734148749316948012) (lf 131956025983066))) (node (node (lf 10403029131) (lf 15906250925) (lf 1712209) (lf 3514795)) (node (lf 5570224147) (lf 3825639475) (lf 14564253847) (lf 3490145)) (node (lf 102814874558603) (lf 68723839311901) (lf 9298167940976408625308) (lf 86871887822876)) (node (lf 1482921) (lf 7047159881) (lf 62129722695761) (lf 1482921))) (node (node (lf 95118293082253) (lf 96768768688270) (lf 114912858316945) (lf 3309861)) (node (lf 99516071190675) (lf 3825623063) (lf 123709622395033) (lf 3375473)) (node (lf 103914386186389) (lf 139100905906333) (lf 15101296856) (lf 123155906297886)) (node (lf 3825541159) (lf 58829979639883) (lf 7852417075) (lf 3825541159)))) (node (node (node (lf 10134560903) (lf 58827026554891) (lf 7315529805) (lf 139104127525053)) (node (lf 87420906365063) (lf 97318524526737) (lf 6107586579) (lf 3522875)) (node (lf 1253401) (lf 32439015923739) (lf 68725718605909) (lf 3473791)) (node (lf 87421510402190) (lf 96718788228421268288241696) (lf 1630362445917274154) (lf 128655746220096))) (node (node (lf 110512261177481) (lf 3288703019) (lf 12322848423588720623630) (lf 8657838145)) (node (lf 7600842271574514024582) (lf 3959857203) (lf 16443416787) (lf 3457359)) (node (lf 32437673615379) (lf 35738222026805) (lf 121510733389981) (lf 85772107743256)) (node (lf 18143888220177) (lf 1468216364308684806) (lf 132507057873101) (lf 131956428636256))) (node (node (lf 11476787339) (lf 1433647) (lf 62127843434569) (lf 3244303)) (node (lf 12013707411) (lf 7852236853) (lf 1630359) (lf 3457383)) (node (lf 120407194820755) (lf 106115557187741) (lf 6376087631) (lf 113260167282716)) (node (lf 3154452519) (lf 13490512009) (lf 13577380161132188991568) (lf 3154452519))) (node (node (lf 1171471) (lf 35737416622125) (lf 132506252353743) (lf 3309867)) (node (lf 954862087250813074) (lf 1396149973103820822) (lf 12765570287955625000986) (lf 3391859)) (node (lf 121508719730829) (lf 9298023808193998979228) (lf 7047012391) (lf 138549069316126)) (node (lf 11879653543) (lf 12175328513094859710474) (lf 203416228479026) (lf 11879653543))))) (node (node (node (node (lf 1204359) (lf 11879653513) (lf 129207314800843) (lf 139104664330421)) (node (lf 43433863553039) (lf 35737416622097) (lf 132505178579089) (lf 3522863)) (node (lf 2080579607) (lf 4362543145) (lf 120410684874907) (lf 3252619)) (node (lf 8117414155484147122316) (lf 516155) (lf 1908841) (lf 105565599039546))) (node (node (lf 13355835527) (lf 102816082665643) (lf 15906480331) (lf 1139544861982818492)) (node (lf 113811198713999) (lf 106114751783057) (lf 14698569875) (lf 3522881)) (node (lf 972861642219094152) (lf 11584834533905444192282) (lf 53332555702301) (lf 86871082516496)) (node (lf 87421510402190) (lf 12953551032) (lf 129758144315562) (lf 123159127523406))) (node (node (lf 1138699) (lf 7315267629) (lf 114912858267791) (lf 3227907)) (node (lf 936828446616682632) (lf 483379) (lf 16443482325) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 123709890863261) (lf 113259898847256)) (node (lf 53330676293661) (lf 113263121064070) (lf 139104396091565) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 11142112670088899674126) (lf 53331750395921) (lf 3440927)) (node (lf 12013756563) (lf 12685090997) (lf 1549287205720621080) (lf 3441003)) (node (lf 120409073868939) (lf 139100906021021) (lf 106390194929471084095537232) (lf 1277980)) (node (lf 3154436103) (lf 14564270217) (lf 132507057660081) (lf 3154436103)))) (node (node (node (lf 1543626759) (lf 15637749897) (lf 981897982156300426) (lf 68727329366109)) (node (lf 43432789794823) (lf 62126769446957) (lf 132506252353681) (lf 3473719)) (node (lf 10268893331) (lf 106115288604825) (lf 120960977551514) (lf 3375485)) (node (lf 18144022454287) (lf 516127) (lf 132506789159081) (lf 128655343566906))) (node (node (lf 7305658333200028598407) (lf 102816082649227) (lf 14027432077) (lf 778303)) (node (lf 96217938911367) (lf 132504104607917) (lf 6241820755) (lf 3227973)) (node (lf 972878684850651272) (lf 102816351084699) (lf 123709890978005) (lf 113259361976336)) (node (lf 53328528793629) (lf 1679561) (lf 62129722712141) (lf 138552290541646))) (node (node (lf 5033385995) (lf 15906218155) (lf 114363102478478) (lf 3350935)) (node (lf 936845489248239752) (lf 12483723443) (lf 14564352199) (lf 3342685)) (node (lf 120407194837147) (lf 35738221977629) (lf 9298167940976811344076) (lf 131951596797976)) (node (lf 53330676293649) (lf 7047028807) (lf 1135037413930401964) (lf 53330676293649))) (node (node (lf 112709673787531) (lf 97318524510351) (lf 101553901350691461164236816) (lf 3195173)) (node (lf 15944596496403) (lf 16443220149) (lf 15101272217) (lf 3309933)) (node (lf 8043618172539877081226) (lf 139101174472877) (lf 123709890961617) (lf 105563719991326)) (node (lf 11275657350) (lf 50033081294923) (lf 132506722107568) (lf 11275657350)))) (node (node (node (lf 4764917767) (lf 58827831877675) (lf 6241755211) (lf 14020102025498824900668)) (node (lf 87420906365067) (lf 62126769446929) (lf 1728595) (lf 3440955)) (node (lf 10671546515) (lf 33539064487979) (lf 53332555817037) (lf 3383707)) (node (lf 86441664369572614550798350) (lf 35738222010401) (lf 59930564976683) (lf 113262583201856))) (node (node (lf 110511187370119) (lf 837765199746654346) (lf 44535523139599) (lf 8658067521)) (node (lf 6420178585566483398790) (lf 8855234388183685070992) (lf 7852499029) (lf 3342663)) (node (lf 32437673631771) (lf 103366643761306) (lf 139103053766869) (lf 131951059927056)) (node (lf 35736342749201) (lf 1630279) (lf 13429788191944845393964) (lf 1785946))) (node (node (lf 11476770955) (lf 12684992653) (lf 53331750412365) (lf 3547567)) (node (lf 3422773267) (lf 4094107701) (lf 1777815) (lf 3514795)) (node (lf 120407060603019) (lf 95509714830349899516968988) (lf 6510338139) (lf 95667980976156)) (node (lf 1482925) (lf 14027399367) (lf 62129722695729) (lf 1482925))) (node (node (lf 112710479126669) (lf 96768768655502) (lf 123709085573321) (lf 3326245)) (node (lf 117108257235091) (lf 3825524759) (lf 1794139) (lf 3408241)) (node (lf 121506572230805) (lf 7084401006900703232156) (lf 15101296848) (lf 128653464518686)) (node (lf 3825606697) (lf 50033081278475) (lf 203417436569682) (lf 3825606697)))) (node (node (node (lf 11208302727) (lf 58827831861259) (lf 5436448781) (lf 139104597410012)) (node (lf 96216999387271) (lf 132503030849709) (lf 1522266157712302098) (lf 3178813)) (node (lf 48930482233367) (lf 94902964506261946789871642) (lf 68725718605853) (lf 3506559)) (node (lf 87421510402190) (lf 96718788228421268288176160) (lf 1630361895557480490) (lf 131954281152576))) (node (node (lf 110512261243017) (lf 4094009387) (lf 12322848423588720590862) (lf 3162371)) (node (lf 44533509398543) (lf 434227) (lf 14295916693) (lf 3490127)) (node (lf 50029859659795) (lf 35738222026797) (lf 139103053766813) (lf 86871619387416)) (node (lf 35736342732825) (lf 13893181639) (lf 132507057873069) (lf 1835104))) (node (node (lf 13624270987) (lf 26941189349391) (lf 62128917192783) (lf 3244315)) (node (lf 14161191059) (lf 12416622771) (lf 118761350283414) (lf 3211625)) (node (lf 102815008776331) (lf 139101174472891) (lf 6376087583) (lf 119857237147676)) (node (lf 3154452519) (lf 14564335817) (lf 13577380161132188991536) (lf 3154452519))) (node (node (lf 17043571204107) (lf 62125695688749) (lf 123709085573265) (lf 3359023)) (node (lf 954862087519248530) (lf 1396149973103722518) (lf 12765570287955624935450) (lf 3424627)) (node (lf 846763051944411276) (lf 4362592315) (lf 196819561496646) (lf 105564793733166)) (node (lf 12416524455) (lf 120410416455883) (lf 2007157) (lf 12416524455))))) (node (node (node (node (lf 1204363) (lf 15637815465) (lf 120410416439435) (lf 16913440948)) (node (lf 25840603750411) (lf 62126769446959) (lf 132506252353737) (lf 3211569)) (node (lf 2080563219) (lf 4362543129) (lf 120960977617098) (lf 3449251)) (node (lf 990895282651824268) (lf 4228341807) (lf 7584161865) (lf 113262180548666))) (node (node (lf 11208417415) (lf 96218878664843) (lf 13758980237) (lf 1139544861982818492)) (node (lf 96217938911371) (lf 132504104607919) (lf 119860996235410) (lf 3547567)) (node (lf 972878684850667668) (lf 103916399648939) (lf 68725987057693) (lf 95667175669776)) (node (lf 18144022470681) (lf 12953551024) (lf 15772237994) (lf 128656685744206))) (node (node (lf 2885804043) (lf 7315365933) (lf 113813078204559) (lf 3260675)) (node (lf 7674638247921714299016) (lf 417811) (lf 14832803989) (lf 3211609)) (node (lf 87421711769747) (lf 33539064438813) (lf 139103322218653) (lf 119856968712216)) (node (lf 35736342700049) (lf 1646665) (lf 139104127393965) (lf 1966192))) (node (node (lf 15944059559947) (lf 11142112670088899641358) (lf 62128917192777) (lf 3490079)) (node (lf 14161240211) (lf 12416622741) (lf 15101272277) (lf 3457387)) (node (lf 6862900449933387776138) (lf 106115557138589) (lf 106390194929471084095537184) (lf 138548935098396)) (node (lf 319495) (lf 15638012041) (lf 132506990739664) (lf 319495)))) (node (node (node (lf 2617368583) (lf 1400875) (lf 1053955576194228362) (lf 68727329366077)) (node (lf 43433863667727) (lf 35737416572945) (lf 8265082710607389065360) (lf 3506487)) (node (lf 87421443301511) (lf 105565532881064) (lf 120410617757850) (lf 3391869)) (node (lf 18144022421519) (lf 4228243487) (lf 16108036264) (lf 131953878499386))) (node (node (lf 84122371432583) (lf 129205167055019) (lf 15906611405) (lf 210015311609918)) (node (lf 113810124955783) (lf 106114751733905) (lf 7852433491) (lf 3293509)) (node (lf 1269787) (lf 846779546229620890) (lf 123709890977997) (lf 119856431841296)) (node (lf 18144022437905) (lf 1745097) (lf 62129722712109) (lf 123159932829786))) (node (node (lf 5033517067) (lf 12685025453) (lf 114363102445710) (lf 3449251)) (node (lf 1204243) (lf 12081062034) (lf 1777875) (lf 3318163)) (node (lf 102814874558611) (lf 68723839311925) (lf 8265136760400524181660) (lf 1245208)) (node (lf 160532187676712) (lf 5973352521) (lf 1135039063399170220) (lf 160532187676712))) (node (node (lf 95118293049483) (lf 792729753094504590) (lf 123709085573325) (lf 3227941)) (node (lf 29139004497941) (lf 16443154581) (lf 14564270233) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 123709823844560) (lf 113260301500446)) (node (lf 1384489) (lf 58829174317131) (lf 1085497268139327664) (lf 1384489)))) (node (node (node (lf 4765048839) (lf 32438747488267) (lf 7315497035) (lf 14020102025498824769596)) (node (lf 96216999387275) (lf 91882494582086001678942224) (lf 6107603027) (lf 3473723)) (node (lf 10671546503) (lf 33539064487963) (lf 68725987057755) (lf 3408255)) (node (lf 86441664369572614550765582) (lf 35737953509409) (lf 1630362445917470794) (lf 119859653066816))) (node (node (lf 92919001391241) (lf 1053937981860438154) (lf 43435743043599) (lf 8657969249)) (node (lf 7600770206283894702214) (lf 8855301943827363070096) (lf 14564368595) (lf 3244363)) (node (lf 50029859676187) (lf 102816283967642) (lf 121510733455517) (lf 1179664)) (node (lf 53328528793617) (lf 5302198343) (lf 13429788193594314162220) (lf 138553095848026))) (node (node (lf 13624254603) (lf 15906349229) (lf 62127843434573) (lf 3383707)) (node (lf 10134659219) (lf 3825639445) (lf 1728711) (lf 3408231)) (node (lf 120409073885339) (lf 106115557187765) (lf 6510338127) (lf 102265050841116)) (node (lf 12081004712) (lf 14564270279) (lf 62129722499121) (lf 12081004712))) (node (node (lf 918828891648401546) (lf 96218677297294) (lf 132505178595529) (lf 3162411)) (node (lf 99516339658901) (lf 3422871575) (lf 50033349713947) (lf 3457393)) (node (lf 121506572181645) (lf 9298023808194401697964) (lf 15101264080) (lf 131951999451166)) (node (lf 7046832169) (lf 58829174300683) (lf 203417436569650) (lf 7046832169)))) (node (node (node (lf 13355786375) (lf 10994520702001000833034) (lf 7315628109) (lf 139104597409980)) (node (lf 113809185431687) (lf 106114751783081) (lf 14698586323) (lf 3350935)) (node (lf 101715094462613) (lf 11584834534455804051498) (lf 68725987057749) (lf 3539327)) (node (lf 10671571094) (lf 96718788228421268019740704) (lf 130307900137643) (lf 1572928))) (node (node (lf 900812294115631238) (lf 7315234859) (lf 12322848423038629232654) (lf 3187075)) (node (lf 97316511015049) (lf 3959857203) (lf 14832836821) (lf 3539279)) (node (lf 32437673615371) (lf 35738222026781) (lf 139103322218709) (lf 95667712540696)) (node (lf 53328528777241) (lf 113812943986823) (lf 139104127639757) (lf 138553498501216))) (node (node (lf 11476885643) (lf 26941189316623) (lf 53331750412305) (lf 3490077)) (node (lf 10403111059) (lf 12685058227) (lf 1777753) (lf 3309929)) (node (lf 120407194820747) (lf 103916399665309) (lf 6375989279) (lf 123155772080156)) (node (lf 335911) (lf 15638077641) (lf 13577380161132188794928) (lf 335911))) (node (node (lf 17043571204103) (lf 35737416622121) (lf 132505178595473) (lf 3408175)) (node (lf 1237015) (lf 1396149972701069334) (lf 12765570287405265141786) (lf 3178869)) (node (lf 990878240020267148) (lf 532543) (lf 196819561496614) (lf 123156980039726)) (node (lf 11342766217) (lf 129206509478091) (lf 8389566549) (lf 11342766217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3639882890efd 0x1df614482950ef9 0x1df439382870e55 0x11742ab84388e4f) (w 0x1f3e1ee83b28efb 0x1f4622883d50899 0x1a84330c7150cc1 0x1a0638386808fa7)) (q (w 0xe723eac7150d41 0x50c0c947d38fa6 0x1e442aa81b90706 0x1a923ebc7b50ef2) (w 0x4bc19946a58caa 0x1f6e14a839e8fb3 0xeca3eec1430f15 0x1c5433e47df89de))) (q (q (w 0x195c389862e8cfb 0x1f8638a86d08caf 0x18bc36887150e25 0x1c923f2c56b0fc7) (w 0x19ca3f3c77708d2 0x1fa60e786af0d9e 0x194436d47eb8756 0x141a3f6c5830db7)) (q (w 0x10843e747ef880a 0x1bca3f9c44f0fe3 0xeca3fac7130e2a 0x19a2239c47308f2) (w 0x1c1437544798caa 0x16d61d585b50d5a 0x1bca3fbc1e304c5 0x1fe6131867d8cfa)))) (q (q (q (w 0x18ba3fdc287073d 0x195438f471d8e3a 0x682334c6690c5e 0x68a3fec1a301be) (w 0xe343b647ff821e 0x200e0a181949003 0x1cc23f9c7f308a1 0x1642402c1b9036a)) (q (w 0xd041cc480787b2 0x202e23883b29013 0x187a3ecc3390fb1 0x179a406c24b049a) (w 0x12dc3f8480f8b72 0x143428585730aea 0x20462dc85a08fe3 0x204e3d0835b0f25))) (q (q (w 0x15da40ac30b03ad 0xd943c2481789e6 0x15da409c81306de 0x1b1c272481988f6) (w 0x4440cf44e58c86 0x1b1e08881a28c87 0x49240dc0b30341 0x49240ec4ed0222)) (q (w 0xe7240fc11109de 0x1b54369482186fa 0x1aee37c86ba9047 0x15da412c2b10751) (w 0x1b5435e4827890e 0x193e327868a8d7b 0x22414c3850ed5 0x1a4a415c15102aa))))) (q (q (q (q (w 0x20b633186938e22 0x20be0a381490011 0xe941d4824f06f1 0x20ce23a83b29063) (w 0x15cc2bb85430a7e 0x20ce2978832906b 0x18ba41bc4ed0ae5 0x11bc2ba47198e32)) (q (w 0x13cc27883b30a86 0x14fc1d94839906a 0x94c1d3483b8a86 0x20fe1b68623107b) (w 0x1432420c30d1029 0x1f7a421c53907fa 0x194434147df89d2 0x211e23783b2908b))) (q (q (w 0x21260ad815f0011 0x199c17e86530d1d 0x1a0c37c871a9097 0x213613386838c5e) (w 0xe9a342c6550d09 0x21461b6884f8532 0x1c3a429c5390765 0x194c333470f8e22)) (q (w 0x194c36985688ccf 0x1b4e05481a08ca7 0x9ca42ac29903ad 0x1aa41d548578166) (w 0x216e1b683a690b3 0x19360e7864d0ce9 0xb5e1d582d70fd1 0x68233ac4070a19)))) (q (q (q (w 0x42c0cf47e9814e 0x215614f885490bb 0xd641d182490661 0x21861ae833290bf) (w 0x22431c0a90011 0x692432c15d02b2 0xa9c1d148678166 0x21ae349868890d3)) (q (w 0x67a436c2ff0642 0x1c5435c486f82b6 0x1c4436446b98da2 0x21c631a879e8e2b) (w 0x1e7a439c3bd089d 0x18cc3de48758c72 0x21e631b87bc90ef 0x21ee3cf863b0f79))) (q (q (w 0x1dfc0eb885510b5 0x1a04345485b8f7e 0x1a2e15683a68d03 0x1394355487d86da) (w 0x5e407e44e58756 0x2d243fc2eb098e 0x2d6227844900ba 0x15d422484230765)) (q (w 0x21fe06b887e9103 0x1d9a441c4070a0d 0x1c4a442c341067e 0x1f56317839d0faa) (w 0x15743da488786a6 0x157c3d548898ef2 0x5d407e488b8ef2 0x1dd20bac0d9098e)))))) (q (q (q (q (q (w 0x15e43dc488d8af2 0x17a41ef8590911f 0x19a40cb48918bd6 0x21e643c87c68cd3) (w 0x224e1ee83e30bd9 0x1eba328c6510ded 0x1bde3af87bf0a3a 0x124a44ac42b0b9d)) (q (w 0xc8a44bc3af0762 0xc4244cc34b0432 0xe7a44dc1d103aa 0x125426e489d850a) (w 0x394167489f876a 0x1bf2450c331066a 0x16c06148a38e0e 0x10ac2e648a580aa))) (q (q (w 0x82c453c5ed0bd2 0x22ae1e1844e9153 0x142c2878423081d 0xb2457c0b3115b) (w 0x4540cf48b18786 0x22d61e184509167 0x22de3de85590ef1 0xde21f4c20b07d1)) (q (w 0x45400448b985ca 0x2245ec1171177 0x68406f815f022e 0xb9419948bf8346) (w 0x45c43248c185ba 0x21ba461c1a30342 0x2316004886f822a 0x1ed445f80a9015e)))) (q (q (q (w 0x15542ab88b70f56 0x1a0417c48b78f7a 0x1a0413448bf84d2 0xcdc12582368d03) (w 0x1c2431e48c78666 0x73c000866b1193 0x2336109821b1197 0x22b2467c7110df5)) (q (w 0x86413448d1894a 0x235626180fc91a7 0xe94091812b06ae 0x23661f2803e91af) (w 0x246dc3eb0b2d 0x1b5a31ec63f0c7a 0xb1417f463f8d26 0x1bd638786f48daf))) (q (q (w 0x8e246ec029089d 0x1c4433f48df8492 0x9dc46f827491c3 0x238e183874e91bf) (w 0x7ac45883e10085 0x1e4410c87828087 0x22c61fe845083d7 0x173c472c4770765)) (q (w 0x135c24f842f0892 0x9a2473c50f0a1a 0x195434d48e983c6 0x1a6e08b81a28cab) (w 0x160a475c0ff033d 0x2bc0d148ed83c6 0x17c03085a691df 0x23ce202845091e3))))) (q (q (q (q (w 0x169c2d0824d11cd 0xf7c24748e7880a 0x169a247c5e90bd6 0x143a47ac05b00ba) (w 0x16e42d148f789b2 0x21ae43582f891f3 0x2247dc5b90c39 0x16c0d048fd815a)) (q (w 0x214a480c05f11ff 0x214e28385358a6a 0x240e0b184a50a1d 0x1822071c0e3033d) (w 0x43426e49058982 0x238437d49078fbe 0x23860b1850a8df7 0x220a484c1130011))) (q (q (w 0x114426b83bd0a6a 0xef429a490b880e 0x1b9a486c4510a0e 0xbb430e46e78df2) (w 0x93c13946f98c46 0x7ec139490f8496 0x7ec01381ec9223 0x18220fdc27304ee)) (q (w 0x135c486491385c6 0x17c13b490d88a2 0xbb4304491591be 0x109448bc6230c3a) (w 0x246e16283209233 0x1a24371c7110dc5 0x23de47b81a4923b 0x172a48fc477089d)))) (q (q (q (w 0x1c1c37249218bca 0x195418f46e58dfa 0x248e33e82648dfb 0x67a492c4c50c45) (w 0x14b44194927825e 0x24a62b985771067 0x1ffa495c47b0add 0x18a43ed47ff815e)) (q (w 0x9e42ef47db8c5a 0x1e041428734925b 0x18623c0c25b050e 0x16ac2ef492f8b56) (w 0x1b6638386d89263 0xeca383c0590899 0xd2c3ac49338a5e 0x24de25f83b2926b))) (q (q (w 0x112249cc52f0a0d 0x56c0d2493b877a 0x24fe0ea82b6927b 0x16424a0c4b90ae5) (w 0x250e2f385eb040e 0xeca4a2c4c10765 0xdd24a3c4e709d6 0x251c2bb4949849e)) (q (w 0x25364a3856e9297 0x1e6a499c52d1265 0x1b9c2cd494f8af2 0x211e23a88468b37) (w 0x20f644a82571079 0x22561d482e5074d 0x3124a8c6f30bbd 0x25406482af0082))))))) (q (q (q (q (q (q (w 0x446486a892a7 0xb0c46546a98756 0xdac0be42c38576 0x156c3da48c980de) (w 0xd6c2a849558f56 0x80c188495786ba 0xeca4acc3a7074a 0x2540d0495b890e)) (q (w 0x15dc214857292bb 0x258606f81a292bf 0x15ca4b1c3590669 0x188a4b2c57507ba) (w 0x130430e49678672 0xee01d83b28983 0x18824b4c5330a15 0x108c285496b8a62))) (q (q (w 0x1c44331496d8a1e 0x25be24185748e23 0x1c5a3f1c7e30acd 0x18bc27c89718e2a) (w 0xfb41fa86a889f3 0x141c030840e87db 0xd4c1cd43f58a16 0x10bc2e649738c6a)) (q (w 0x167418d85fa92eb 0x25e615885e892ef 0x64a4bdc5ab0b2d 0x1b224bec1430712) (w 0x50c27e897d0e22 0x13cc27883b28d93 0x256e240895a8e23 0x25fe1f9813709f9)))) (q (q (q (w 0x17b42f3825312e9 0xe2409a81929303 0x1c840d4873a9307 0x261e28b84fc930b) (w 0x1c1a488c91104ed 0x82401f470780c2 0x262e2df85a09313 0x28c227498d87fe)) (q (w 0x161c23385da931f 0x66e04a819a9323 0x1924c9c45d0bb5 0xdbc1d2499580d6) (w 0x1c5e38b862e932f 0xea2358c6b10755 0x1c3430a49998412 0x266e05481a48c2b))) (q (q (w 0x159638987e10ac9 0xc94389c6550e3d 0x1a9c34847e18c5e 0x18bc17d871f0d23) (w 0x113401284488d4f 0x267e1a58320933b 0xea24d0c3010751 0x1a4417f49a38416)) (q (w 0x10bc215856e934b 0x1fd63fa862e934f 0x24e2356c6ad0755 0x50c27e49398802) (w 0x1abe35783aa9353 0x1b2a2b2c5650c5d 0x1c4c31746cb8daa 0x1684031840c8e27))))) (q (q (q (q (w 0x1c4c19049ab8b46 0x26b619c83a28e27 0x25c6317897109f5 0x26be2ba84bf0aed) (w 0x68a4d8c35b0665 0x6524d9c19f00b2 0x15744be49b58106 0x261e2aa898692fb)) (q (w 0x21b2404c37d1011 0x18d4443486d870a 0x19263248000910f 0x2325c64b0001) (w 0x191400046418c82 0x632380008c8b 0x73a323c66b039d 0x19bc0e7466b8cda))) (q (q (w 0x19be33881ce8cdb 0xeaa0e7c673039d 0x1c7c31743ab8d56 0x18be38d862e8ce3) (w 0x196232fc6d50cbd 0x1c2433b46598e12 0x190638586408ce7 0xeaa335c70b0cd5)) (q (w 0x1c1432243ab8e16 0x19b6382866c8c8b 0x233bc7050d59 0x1bc433740018de2) (w 0x192636786488cdf 0x192a355c6cf0d5d 0x804403464b8d3e 0x1ab625d89128d3f)))) (q (q (q (w 0x2022357c42b1241 0xe1c44c46cf8c6a 0x1b262ae86c8870f 0x94c0e885910bd9) (w 0x1bc64a186d58b9a 0xe6a382c139133d 0x10bc2f54709867e 0x1c6e02f82368e17)) (q (w 0x1c7e00380e7118d 0x177a403c6570d41 0x17420848098fea 0x173244cc44f0892) (w 0x244e2f385ed04a6 0x248631082570b95 0xe9a4cfc3510c99 0xbac07d49b786d6))) (q (q (w 0x67c0bf818301ae 0x26ee2a2896e9373 0x5aa4dec2ad03ad 0x8543f549bf800a) (w 0x270e1ae86229383 0x20224d6c3011359 0x125428548098b56 0x108428349c5825e)) (q (w 0x1c743338192938f 0x9e419c83a69393 0xfb624d83ec9397 0xe924e6c6a50735) (w 0x201c1cd49cf8602 0x274e2d485ea93a3 0x13ea4eac2791341 0x1c1630b87050be6)))))) (q (q (q (q (q (w 0xe924ebc5f30c2d 0x16a449649d99082 0x276e12685ce925b 0x224eec5a10b4e) (w 0x1aac36f49df8046 0x16cc35586ec8dbf 0x26c0d14247848e 0x1c1c4ce80088b67)) (q (w 0x139c2b946ed8a0a 0x278619c83a48e0f 0x278e1568359074d 0x18723fac7f50bb5) (w 0x4bc28649219242 0x10144ee49e587d6 0x147409c870493bb 0x279e17686228e0b))) (q (q (w 0x16824f4c42f1285 0xfcc27c49eb8846 0x159622e856489f3 0x152e2a4854b0765) (w 0x13024f6c64d0ddd 0x27be48b84c1897e 0xe9a4f8c1cb0735 0xf542f349f38566)) (q (w 0xf7c2f449f587b2 0xacc2f643df8bd6 0x27e6212840e93ef 0x27ee2dd84010b41) (w 0xea24fec36703ad 0x10542cb49ff8566 0x19343704415883e 0x280e1ae83349403)))) (q (q (q (w 0xb3a502c1570665 0xcdc19a8a0785be 0xf741f1880e9413 0x282e350839e901f) (w 0x2082506c95b0ae9 0x1c7a410c341100e 0x21fc096471f81d2 0x283243fc3a50256)) (q (w 0x170c48b47078e0e 0x283e2dc89aa8b87 0x4ac09680d701f9 0x14ec29b83b281af) (w 0x169c21789da9423 0x19e411049db8b42 0x194c38e466d8cda 0x284e2dd85a08ca7))) (q (q (w 0x1f3e25f84290f9d 0xe6a50ac5bb0bcd 0xdbc3114a178682 0x1006200898a9433) (w 0x262e3238673043d 0x286e38c88a30be9 0xfb250ec5850b01 0x256c50a43ed892e)) (q (w 0x287e0828192942b 0x288621784250a0d 0x187a511c4290765 0xd2c3824a258b8a) (w 0x289e05181a08e0b 0x1a1a514c24d0469 0x2214bc2970cd6 0x170430f46878132))))) (q (q (q (q (w 0x28b6508850c9457 0x28be30082bd0bed 0x28c61d985bf122d 0x1892519c05b0899) (w 0xffc5094a358d5a 0x143407386ec9427 0x1aca376c4050fde 0xa4432643ab8756)) (q (w 0xd7419847ef851a 0x28e61f5844c946f 0x24da51dc3b50af9 0xaac4204a3d8846) (w 0x28fe1ae83a5074e 0x2392520c4250bcd 0x11dc49d48e588e2 0x203c26083b29487))) (q (q (w 0x1840d044c18b72 0x1b5621286d4948b 0x250a520ca411225 0xf442be46d58daa) (w 0x2fe05f803e948f 0x170a524c21d0b39 0xec42e545c38762 0x293608681249497)) (q (w 0x28c2527c4a709b9 0x203c44c4a319076 0x20ea528c3ad07ae 0x19541914a5389d6) (w 0xecc21785e694ab 0x2966129861e94af 0x68a52dc2790745 0xbac0934a5d8146)))) (q (q (q (w 0x298609c84fa94bf 0x90c20e84b305ad 0x90e0b8816f03ea 0x2216bc22f066d) (w 0x8cc19b441d80be 0x4ec09f864a8967 0xe6c16c861694c7 0x9fc3234a65869e)) (q (w 0x15041d94a6784f6 0xc241cd4a698a8a 0x9fc0e74a6b8676 0xb7c19b4a6d84f6) (w 0x14fc3114a6f866a 0x29ce0ab833494e3 0x9ca53ac09d04e9 0x8bc19a4a778552))) (q (q (w 0x29ee273884694f3 0x29f648881ed04ed 0x141a53fc2df0c41 0x682540c50d01ce) (w 0x12dc2854a838296 0x10842084a85897e 0x168c212840c950f 0x11f42ba4a898b4e)) (q (w 0x2a3618683a89517 0xc2c1d24a8f855e 0x26da549c3671523 0xd9c1d249b78556) (w 0xe0c31d871c952b 0x93c1298622952f 0x2a6e10081ec9533 0x2a7619a80e50661)))))))) (q (q (q (q (q (q (q (w 0x5fc0c0825500ed 0xe1e09c838680ef 0x2a7e09b855d0329 0x1d4a550c4bb0c11) (w 0x14d42854aa38386 0x2a9e2d48598954b 0x177a554c2e3059d 0x840044aab8b52)) (q (w 0xa744484aad81c2 0x290c4054aaf83a2 0x864491480b8892 0x25ec3df49239262) (w 0x24f608a893c9563 0x22559c2df06f5 0x12e45114ab581c2 0x8e2511c50f0a1a))) (q (q (w 0x237c53e81ed03a2 0x113a55bca7d00be 0x8f44654a87950e 0x2aee1168a089573) (w 0x9d455ec1fd03d9 0x11340318a7c957f 0x21ae43583209583 0xcd419b8357059d)) (q (w 0x2b1621785ce9587 0x28a62d38a290b41 0x114422683d51445 0x2b1e0af81a09447) (w 0x7760f281dd1195 0x1ca20f2c5790be9 0x16a42d24ac98512 0x19cc3234acb87d6)))) (q (q (q (w 0xeae1d583ba8ce7 0x11341de84290925 0x233c2fc4acd88a2 0x2b3e34282628bf3) (w 0x173a568c2c505f1 0x14f42864ad384ae 0x28e62298a3895ab 0x113a1dfc3bf123d)) (q (w 0xf6623b891307b2 0xe1415d8345063d 0x15dc2a08846868b 0x19c03488ca9227) (w 0x168c21285a680cf 0x214047872480d3 0x1dbc040872c923f 0x23c334491f923e))) (q (q (w 0x1db40db872a95af 0x4d43ad4ad98f32 0x1d8a56dc7870ede 0x2b763c78777026a) (w 0x10ea56fc5bd0b45 0x18dc4c94ae188ba 0x168c56983349327 0x1bf43384ad380d2)) (q (w 0x1db2571c3410dfb 0x19ea572c795011e 0x2ba610f8ae78c92 0x2bae2d485111385) (w 0x2bb608780ad0345 0x7b2577c15b10b9 0x2bc613982710046 0x1644ef4af3844a))))) (q (q (q (q (w 0x75a4efc27304e2 0x5740044af586b2 0x20a61c6882895ef 0x2be619a8a9d13bd) (w 0x129a400c37f1001 0x2257dc5010972 0x129426e4afd953a 0x42c0ac81a495ff)) (q (w 0x23f605388fc9603 0xcc2581c0e90a1d 0x7f41384b0585ca 0xd8c4504b078406) (w 0x249649286089613 0x492406c80d049a 0x17145574b0b806a 0x8a42e085a2961b))) (q (q (w 0x8944878334961f 0x2c4e1178a889623 0x181a582c2dd1609 0x11a43d44607924a) (w 0x14643b3492588be 0x21943c54b158a2e 0x2c662de8890962f 0x1cfe3aa81bf0e7d)) (q (w 0x1d5a3aac95b0bd9 0x17a258dc78b0a32 0x2b41394b1d8b72 0x2c7c55e8270963f) (w 0x2c7e1c28790957b 0x7ea21cc3f30871 0x51c45941fb80be 0x22ce0ac88b29643)))) (q (q (q (w 0x2c8e08b80ad0349 0x2425288af1279 0x8bc11681611646 0x22cc47e88c2915f) (w 0x2c8e45e81a291fb 0x22592c2cf066d 0x149c3db4b2780c6 0xcd2594cb150eba)) (q (w 0x2cae0ae81a100b6 0x1542596c38b0f05 0xcba597c57312be 0x2ab41994b3185ba) (w 0x10b403c4aad8342 0x2ab2599c0c30196 0xd5c57a4aad9656 0x4ac46a812295eb))) (q (q (w 0x1a6a019c10f0066 0x10bc2e548d5815a 0x188430f822f1657 0xcc259ac2e9160a) (w 0xd5c1d24b3786c2 0x2cee10281229673 0x75c1ab82cb065d 0x2cf61368299053e)) (q (w 0x2cb259fc8b30011 0x2c141d24b2d91fa 0x2d0e11785a69683 0x75a5a2c8d50011) (w 0x2d1e1ac8357160e 0x38e00380e31159 0x2d261d683af0aa1 0x1bda5a5c26d074d)))))) (q (q (q (q (q (w 0x2d244b246f79652 0xe3459687789693 0x187c5958620965b 0xe925a6c2e91657) (w 0x1de259ac357166a 0x7a453a4b4f871a 0x27404b800894eb 0x7a404e826e96a3)) (q (w 0x12241d9426f8542 0x9c13a4b538906 0x14d42a74b558042 0x13142a584291076) (w 0x2d5e0aa850c8a9f 0x11742b44b598816 0x9d402d823896b7 0x7f40e88b0716bb))) (q (q (w 0xe40924b5f8406 0x2d8e1b28a7296c3 0x23ea5b2c35d0745 0x188a4f3c5b913ce) (w 0x10ea2a7c61f0a9e 0x156c1f9871d0d7a 0x2da603d827296cf 0x187a5b5c95b0add)) (q (w 0xfcc27e4b6d8b72 0x122e24583b296df 0x1fd631885ab0fe9 0x11325b8c2190b31) (w 0x2942264b73880a 0x21dc3e54b7588fa 0x15e43f6862e90ef 0x2cc05084908fdb)))) (q (q (q (w 0xebc1d8849096ef 0x2dee1f987c496f3 0x2df629784030a11 0x189a5bfc05b04e1) (w 0x2e061d8853f0b96 0x27f25c1c3e1007d 0x2ac56049fd86d6 0x2dfe5bf82749583)) (q (w 0x2e161d68711104d 0x247a4dec2b11379 0xf625c3c47b091a 0x10443e843d9875a) (w 0x69c50f4b89875a 0x1c940e68772943f 0x15c03c4805900a 0x2e3629987f09717))) (q (q (w 0x251a5c7ca7b0ae9 0x2d4c15a4b918a5e 0x3dc0964b9392b6 0x2e5e30283b2972b) (w 0x2bea357c2530d5d 0x201456c4afb81ce 0x26a62ae89a8900b 0x24ba498c6311261)) (q (w 0x43c2d9492f8c62 0x25fe2ad897e95b3 0x200a4dac55f1369 0xf74528455d8aba) (w 0x200e1be8a6a87bb 0x2d6a528c559152d 0x18ec4f84a6b8c6e 0x2a5e0018ac093e3))))) (q (q (q (q (w 0x2c62560c1d51669 0x74c0194b1983a2 0x38e0ad80e28067 0x15920adc00312a5) (w 0x18d453245658c6e 0x20861be882092a7 0x26421bec37d15c5 0xe242ae49918c6e)) (q (w 0x15762ab8ae08713 0x2aea532c55714d5 0x140194a6b800e 0x155e2ab85648067) (w 0x283a27cc55b09f1 0x18d44104565875a 0xdf631a837c9043 0x1f52491c6311245))) (q (q (w 0x9342e54abb867e 0x191432d809295c3 0x18428184108127 0x1efc0d687668cb7) (w 0xc002816695c7 0x2cd601381a282cf 0x26fa5adc5790afd 0x101451149bf8006)) (q (w 0x1eb422f87389733 0x1c8c22f875a9737 0x18c1268238973b 0xeb42e64b9f8b3e) (w 0x1ec0ec82749743 0x2e865d085909747 0x6825d2c1bf0eb1 0x2ea60538ba78292)))) (q (q (q (w 0x15ba5d5c36903ad 0xebc1d884b90922 0x16840318234975b 0x11843d24baf8b46) (w 0x2840d14bb18e62 0x2c405580089767 0x168c03485ce976b 0x2ee61f9859c976f)) (q (w 0x4a25ddc3af0789 0x2ef607a80eb096e 0x2efe1c28b2d0ed5 0x113a218c43100f1) (w 0xcca34fc2750d3e 0x181c5124bc181be 0x15144a34a258b8a 0x1d9428e87b49787))) (q (q (w 0x2f1e11e898a978b 0x5a25e4c3fd128d 0x2f2e54e833500c2 0x2c0e0b18b030665) (w 0x19a5e6c22f15f1 0x5c40b780ed01de 0x4cc098864a80cf 0x3be0ab850c81db)) (q (w 0x4c649786f51261 0x1ac20b7c14f065d 0x7545a641718fde 0x1bd6303861e865f) (w 0x2f3e3568afb0c41 0x18225e8c4611261 0x292e59586f51496 0x2f4e5db82530b45))))))) (q (q (q (q (q (q (w 0x229a5eac2890e49 0xfac2874ba19742 0x2f660b189de97af 0xea42b9820510fd) (w 0x2f6e16282fa90ff 0x22da5eec3610665 0x4d43ae4bdf8aee 0x2f8e0ca838917c3)) (q (w 0x15e45b886e50bed 0x1bec13146e5858a 0xfcc3d746fb8bee 0x50c5f04be58f4a) (w 0x2dc448e82f897c3 0xb141c5857903c6 0x105c25786de923b 0x17dc1e681f70b16))) (q (q (w 0x15fc2c1859d0bf6 0x15e410c891d04c6 0x1a3437386db108a 0xb1417c8689119e) (w 0x9c2344c38b03c6 0x1c8236fc1d9041e 0x2b425f3c1c3037e 0x8e41394ad1870a)) (q (w 0x1d4a5f4c0030046 0x1d5a5f5c1390286 0x6cc3984bed826e 0x2b3c3384bef835e) (w 0x2fc623f85ec959f 0x2fce1c286310c5d 0x99c13180471571 0x2fde09a8a1e97eb)))) (q (q (q (w 0x75a389c3850e25 0x840cf4bf98406 0xe725fec1a117f7 0xb640e74bff850e) (w 0x4344844c0183e6 0xf84060803e9213 0x1e04393879c8183 0x1e060f182668e4f)) (q (w 0xe9a601c6390f8d 0x28453b4c05854a 0x301e15583a694ef 0x302631884611011) (w 0x6520f4c1e904e9 0x267a605c1430102 0x2ab40cf499f869e 0x303612b8af8955b))) (q (q (w 0x1ac2607c0470445 0x169a28fc5230a3e 0x303c13345238816 0x52c5564c0f84c6) (w 0x21760a3885c9823 0x16d2609c0a10341 0x2ac13945b5883e 0x305e2028a80982b)) (q (w 0x267260cc14912b9 0x101c2264c1b880a 0x4fc31e4c1d8132 0x30862cf844c983f) (w 0x19c2611c48d0bd5 0x6e44e84a5594aa 0x11f42bb45598ab2 0x15cc2a08b5293a3))))) (q (q (q (q (w 0x26ec3888c258aee 0x18642ca84fc984f 0x30ae15383a69853 0x1c42616c1090c79) (w 0xb744344c2f88de 0xf7c29a4c3185be 0x2a6e0118a9a9867 0x1c4261ac3850cad)) (q (w 0x211c2b74c378856 0x30ee28c8a609873 0x61a61ec4af0c05 0xe1448d4c3f8986) (w 0x15d42788b529237 0x2c745af4c418ae6 0x14643294b1d8416 0x11642c54c43870a))) (q (q (w 0x311e1da8a1c988b 0x15fc2c183cd0b15 0x224c21783b29893 0xacc5f84c4b8bd6) (w 0x9a40c882fe989b 0x307e09d8c1e989f 0x41c6164c518c8e 0x7840ed82c2985b)) (q (w 0x1bf2629c211042e 0x21aa37ec3850432 0x30f42fd486b870a 0x9e41334c3d8bee) (w 0x22c043864898ab 0x3166108826298af 0x15d262dc5b90bd5 0x12fc6254c5d891a)))) (q (q (q (w 0x15cc61b89ee9897 0x17b261bc5310aea 0x20ec2b94c5f88f6 0x23d402f8a2298c3) (w 0x12142454c638b4e 0x319610c831e8917 0x16da58ec2a31639 0x105c2db49ed93da)) (q (w 0x31a63708c4898cf 0x29b2635c2871041 0x16341d94c6d98ae 0x1f2c28b87b498df) (w 0x31ce11288a698e3 0xccc19b824b06f5 0x274e4e987c698eb 0x516322865d0289))) (q (q (w 0x1e0a32ec0b104e9 0x76412f8c7784ea 0xe7a12fc27900f6 0x2442147c305051e) (w 0x145c30b4c798156 0x31f6181864698f7 0x1c8a63fc0b104ed 0x117439a4c818102)) (q (w 0x19a2492c9250e5a 0x117c3d14c838106 0x321e471879e990b 0x1f52644c08f032d) (w 0x78c4264c8b850e 0x32361428736909b 0x167c4fc4c8f873a 0x102c2d249f980c6)))))) (q (q (q (q (q (w 0x1e54042872a9923 0x32561438ae49927 0x325e39c85170e5d 0x1ac264cc63d0dd1) (w 0x272264dc5250a42 0x9741c44c9d8286 0x1c744108a550cce 0x2a7a64fc1430682)) (q (w 0x106c1234ca18cce 0x13f2123c6130c2e 0x1c5c32987150826 0x1cc0c146138a2a) (w 0xc00281689947 0x329617181d682d3 0x5fa1b9c3731945 0x279a651c53701f2))) (q (q (w 0x7ac3e14ca78a22 0x32a619f872283d7 0x327a340c68105fd 0x322a64fc3830c6a) (w 0xb143894c8b8c72 0x32b601b81229957 0x32be0e281cd0e45 0xfb627e83ed09f5)) (q (w 0x32c625f84c70249 0x32ce3d385ab0f51 0x1d6a0cdc1490335 0x71455d4cb5838a) (w 0x9540bf4abb8c76 0x261c1aa425586ee 0xdde409875886ab 0x1d62409c1ad0eb1)))) (q (q (q (w 0x14644bf4cb78a32 0x32ee12b85e89973 0x81c124c24903ad 0x32f60f18b5a840f) (w 0x1cb262acc550751 0x1c8a605c76f1816 0x2eaa65fc1ad036e 0xda45954cc186da)) (q (w 0x2f543bb4cc383aa 0x1d941c387b497ab 0xe1e3c887c30f96 0x1dea662c1b70e51) (w 0x8643e04ae395c6 0xda45484cc78f1e 0x74c0ea82b49993 0x32fc55187249997))) (q (q (w 0x2b26564878e9547 0x301a65fc1a90ebd 0x6cc3a14ccd86b2 0x72c39e4ccf8372) (w 0x6b439d4cd18372 0x6fc3a94cd38366 0x1cda669ccd30e7a 0x33562b487ab08be)) (q (w 0x2f9c39d81c90e45 0x335e1b68c0697cf 0x1d9266cc0810e51 0x145c3e54cdb8a4e) (w 0x336c3e54cdd99aa 0x1eac22e87c699b7 0x72439e4cdf8ad2 0x6cc3904ce1836e))))) (q (q (q (q (w 0x1cba670cce10e4a 0x99a671c7a3010a 0x1ecc3978ce30512 0x32ce65987ac99c7) (w 0x1d6e3a281bf0eb5 0x33963a681bf0ec5 0x5f40c184c701f5 0x33a615583a099cf)) (q (w 0xe2c56b8adb1391 0x33ae2dc8bae95b7 0x1ed2676c45d0fc9 0xdac6744cdd99ba) (w 0x33be214854c99d3 0x20439781430e51 0x1422678c1970326 0x302c3d14cf382aa))) (q (q (w 0xe82605c38b0f0e 0x29645954cf586b6 0x28ae1b68a2a94b3 0x18242e384bb07e9) (w 0x28aa2e3c6210c46 0x17061b685c10c0e 0x75a303cb1b0f11 0x94c15a4a2b9526)) (q (w 0x33de4fe83a09637 0x1d7267cc4691261 0x1b4a67dc98312fa 0x240411a46d38292) (w 0x240604a8ac6846b 0x1d6a522c0951489 0x155e3f18ce50aae 0x1d6e1568cbb074d)))) (q (q (q (w 0x1a2a563c05902d5 0x108c32d468b86d6 0x96612c84308cb7 0x1c9a060c0190181) (w 0xe14190443184b6 0xc8e1c283228643 0xc72192c3850649 0xe1418f431d870a)) (q (w 0xcbe172832e863f 0x30ea21cc55b0871 0x7542e045558aaa 0x1c9e0708bc08b83) (w 0x21fa50fc38d143d 0xe345fb487f861a 0x1fee31c87fa9783 0xa3a44ec3811139))) (q (q (w 0x754512428f86fe 0x2eb625b8bac944b 0x2f8a491c3851245 0xe2c4264be3870a) (w 0x1f861c287e0909b 0x2b5a2acc63b0ab1 0xe1452a455f8abe 0x1a061c5868094ab)) (q (w 0x313a382c3850e09 0x6ec0334ad7871e 0x2f6e1c28bda80cf 0x31ea3fdc3810ff5) (w 0x156c5b74bf78c66 0x30ee1c28c6496df 0x1562404c6311011 0xe3c2af45598706))))))))) (q (q (q (q (q (q (q (q (w 0xfb62ad83ec8abf 0x2e5a2adc45f0875 0x14d629a86210b86 0x1cca5cbc5ab0f71) (w 0x313e10c8cc70512 0x15ca493c0ff124d 0x1c8a61fc541187e 0x6a454f4c65835e)) (q (w 0x1edc3b3808118f7 0x32ee1c5877b0e72 0x1d9a4c2c9850e79 0x1d8a672c77b034e) (w 0x29ca67ec777034e 0x69c4c14a7386b6 0x3406388857699ff 0x31964c281a718c9))) (q (q (w 0x340e2b984f11419 0x24162b989050c41 0x2eda491c4611245 0x14c42ba4d0584ae) (w 0x2e865d088909a0f 0x2a8c3988cbf0ee5 0x15dc5c1812c9547 0x213e1b5884e997f)) (q (w 0x1eea67eccfd0e99 0x5c1d547cd8f9a 0x69c3af40178afe 0x34260d787368757) (w 0x248a35ac6b50775 0x4d419049238512 0x1c92686c34b1a17 0x31944c287530376)))) (q (q (q (w 0x2d765ae8270930b 0x1ed2632c29f0751 0x76446f4d0f8a32 0x2fac5f087709a23) (w 0x151c1b789049a27 0x333c668876c920b 0x345e0e4872a9a2b 0x32561318c9504d1)) (q (w 0x1d063c281cb0e81 0x2a0620289db1501 0x34661de88430765 0x346e3c38c9d0f45) (w 0x28a268ecd170e85 0x204c3b64d1f880a 0x148e11885229027 0x1d4a65bccb70f2d))) (q (q (w 0x204e40981c50372 0x48a690c53d0a15 0x5c246cc12711b2 0x1c4c23384ab05a6) (w 0x15541cd87e30c26 0x146455d81391886 0x1b2c32b86a1067e 0x1d920b8c3850e3a)) (q (w 0x201c44e45558a7a 0x18c51948078702 0x23e41258a24913b 0x10944a14a3399d6) (w 0x2aee44c8449075a 0x29fa619c61b1865 0xf6c0944a7f85c6 0x149c3ac4c4387ae))))) (q (q (q (q (w 0x32143974ceb8f42 0x348e221840c990b 0x34960e681cb0e41 0x1e54693c5791771) (w 0x1d640e1872a9a53 0x11fc60e4d2b995e 0x34b602e844e983b 0xe6c3ed8ca90e51)) (q (w 0x75412b85c68fb7 0xfd424f89170b96 0x2dfa2e3c8b70a62 0x18a43ed4ca983b2) (w 0x129447047db8c5a 0xfd420585069a5f 0x251c21589ee9a63 0x24c269ac5731a67))) (q (q (w 0xfd2316c62d0ff2 0x269c2e347f9938e 0x2f6a2e3c8b7122e 0x28824e3c0ff0602) (w 0x27be4a389ef099e 0x24e22e3c95b0b8d 0x22da49cc947099e 0x13342244bc99792)) (q (w 0x15bc4458bc90a0e 0x251c45b44cd916e 0x222c266846f0ae6 0x251a266c889116e) (w 0x15d445b43ff87fe 0x34de4a388349793 0x22dc266852f1295 0x22dc419888a9a73)))) (q (q (q (w 0x15da266cd39099a 0x1334444488b89d6 0x1f1c0428922899b 0x1f0c39b87830f22) (w 0x2ab2444c7ab0f96 0x704390492382c2 0x16ce08b85b29a73 0x22da69dc4e71461)) (q (w 0x2e465e489551722 0x2f7a457c8af066d 0x2bec0cf4b919722 0x6f40e387229793) (w 0x34f62688aba97bf 0x15dc4d784d11101 0x1cea440cb91116e 0x45c26e4b919a72))) (q (q (w 0x137269cc4cd0786 0x248c2664d3f8782 0x220444588b69247 0x222e3f484cc9103) (w 0x207409382090181 0x15b426681110d8e 0x1372060c881116e 0x13726a0c1a3004a)) (q (w 0x22dc2b684cd1792 0x7ec445456d9102 0x22da445c4cd014e 0x22f42664d43906e) (w 0x351e23d87c69a8b 0x29ee4408a7b116d 0x15ca6a4c573116d 0x351c4404d4b94d2)))))) (q (q (q (q (q (w 0x2adc0d04d47916e 0x2bda6a6c4cd0166 0x2cc6a681a10ffa 0x21945564af7899a) (w 0x4c4316833903d6 0x1f0c39b87cb0512 0x34e457b878303c6 0x352428888470972)) (q (w 0x220423e845314f6 0x25546a388b7099a 0x22dc4aa846f1a6e 0x8b453e41319102) (w 0x121c49987068c5b 0x1fe257bc881116e 0x2bdc3e34d47899e 0x351c6a44af78262))) (q (q (w 0xe9c44d88b89a8f 0x1744564d4d8752 0x13340b088c30a1e 0x222c00448c38262) (w 0x45c26c88c31112 0x24cc5a983d50ada 0x2bdc2e888810a5a 0x4c426688b710de)) (q (w 0x222609888811a8e 0x1fe424f8d330b8d 0x220445b88890a62 0x20cc45b45c78262) (w 0x29ec6a447f99102 0x4c609885c70ff2 0x22dc296895b0f8d 0x45c59345c79102)))) (q (q (q (w 0x15b42d185a10ff3 0xf5409884cd10de 0x2aac44088b71266 0x1cdc35182950ca2) (w 0x2d4c2e38bdf0fb6 0x1d3c44084530c52 0x22dc296853311c6 0x1fe44ed45c792aa)) (q (w 0x1334437856d0b46 0x256c1ea883d0262 0x22dc29688811266 0x171e4aa85c70f3e) (w 0x4c445b89391a91 0x6822e3c5c712aa 0x1a8e478862991ea 0x281c19b82330011))) (q (q (w 0x68401081150262 0x13340b08923033e 0x6922e3c5c712aa 0x68a3edc117015e) (w 0x34e422184091176 0x15cc42384b913b6 0x22dc23d8131099a 0x220423789471102)) (q (w 0x171e2e38409916e 0x243fcc11711dd 0x1c1c26380c09113 0x30645b888112b6) (w 0x350c4af840d13b5 0x4c40d1819f00b2 0x133408888b709da 0x171a060c5c70182))))) (q (q (q (q (w 0x94004488b9a86 0x67c02c850109ba 0x13340888aef0346 0x171c44588b709da) (w 0x4ac17380fc8a03 0x140406045c7824a 0x10ac2d040c18812 0x22dc69a88808813)) (q (w 0x1a8c6a245018182 0x140441d83d50ada 0x30444084cd116e 0x2f7c5c840c18262) (w 0x133606086568263 0x1f143d68b6f0f6d 0x15b631887c68a03 0x195e0da81ab0e45))) (q (q (w 0x327433480830e5d 0x22060608d1b0182 0x13ee060814309f5 0x1dca445c0830e71) (w 0x22de670874917de 0x230e3dc81b90f35 0x1dd2491c385142d 0x272c49748c39186)) (q (w 0x1d0c0d3876c92ab 0x6c439d49cb8eb2 0x25564aa8930942f 0x153253dc82714d1) (w 0x1cc22a6c3ad075e 0x2aae6928749038e 0x3040f1868304d1 0x2bde00f83c48d07)))) (q (q (q (w 0x27a2385c4290e15 0x268c2f444298852 0x2c9e12582349347 0x1eea50bc1ab142d) (w 0x11743d94b91972e 0xc346324b978f46 0x2fbe1f9897a97bf 0x1cb2632c4890aed)) (q (w 0x33863ca876f036a 0x21d643a8c030f39 0x1e643af81ab0ee5 0x3c45264c039026) (w 0x346e2dc83de949b 0x1d763cb81c50eb9 0x34765558d1d0f31 0x1e52692cc05116d))) (q (q (w 0x238c1cf4cb5996a 0x21c643887ca9a67 0x285c39e81bd0ea5 0x6ac3d049cb9396) (w 0xe045ff4a178ece 0x34d62b687ca97ff 0x1d943bc8137143d 0x1a0a50fc0c10e9e)) (q (w 0xa8c0f44d39811e 0x35160a586429a87 0x30426a3c4ed0aed 0x11743e04c1186b6) (w 0x30421f843d07e6 0x2e465c887be9a93 0x2267ac30d19e9 0xce457c4d4f845a))))))) (q (q (q (q (q (q (w 0x9926a8c39b04f2 0x6d44da4d53923e 0x34e669c87769aab 0x212e060884b1911) (w 0x32263a981c10e49 0x1e926a8cd51073d 0x6e43bc4cb5996a 0x3044b84d578f7a)) (q (w 0x16e42a7894292e3 0x195e32b8c889ab3 0x65a0c9c0c10325 0x3042b541978182) (w 0x159e06085668ad7 0x6620cac0c10329 0x30427e41998182 0x15a6060856889fb))) (q (q (w 0x10ea27fc0c109fd 0x30421e443b8182 0x10fe060843e887b 0x221a334c0c10cd1) (w 0x3043f148878182 0x260e06089828fc7 0x19c2353c0c10d4d 0x30438c46718182)) (q (w 0x1c5e06087168e33 0x18ba38ec0c10e39 0x3043f0462f8182 0x272606089c88fc3) (w 0x30d2382c0c10e09 0x3044104c358182 0x1f9606087e49043 0x29821bec0c106f9)))) (q (q (q (w 0x3043fa4a618182 0x1fb606087ec8feb 0x194a50dc0c11435 0x3045f146538182) (w 0x1c4e060871297c7 0x30225e0c0c11781 0x3045f94c098182 0x30a60608c2897e7)) (q (w 0x202237ec0c10df9 0x30463548098182 0x1f5606087d498d7 0x2132567c0c1159d) (w 0x304309484d8182 0x29560608a548c27 0x3352641c0c11905 0x30466f4c898182))) (q (q (w 0x327e0608c9e99ab 0x32aa645c0c11915 0x3046054cab8182 0x156e060855a9817) (w 0x33c266fc0c119f5 0x30467f4cf18182 0x33760608cdc99f7 0x155a56dc0c115b5)) (q (w 0x30440345578182 0x33b60608cec900f 0x5c264ec0c11939 0x328438e40c18182) (w 0x3286365871c82e3 0x9ca340c1e30d01 0x2fb254dc2711536 0x65a4bec19312fa))))) (q (q (q (q (w 0x138c3584bed8106 0x312c2bb44e389c2 0x107c2ef4cff8e0e 0x118c36886f30ad2) (w 0x115428a856888c7 0x357609a81949ab7 0x2ae26afc1010c95 0x344025801303e6)) (q (w 0x65c0ca826704ca 0x4e16a84790d0a 0xe7235cc6b90ad1 0x4e352839f0026) (w 0x19c20bdc17b0199 0x35860cc8ab988f2 0x358e4dd89471849 0x35962b981750249))) (q (q (w 0x5742594d6789da 0x35a6276887e8967 0x1c5a6b5c42b0b49 0x13344a84d6d8e1e) (w 0x35be117891092a3 0x1f82645c3811915 0xf1426e4d718432 0x35d61a98bfe9ae7)) (q (w 0x1d0a691c4211a45 0x2a1c2284d77835e 0x35e657d84dc950f 0x16f62d185bd15a5) (w 0x35ee1c28b2d0f09 0xdde0a1813706ed 0x1f0a6bec2e50c41 0x32642db4d7f8af2)))) (q (q (q (w 0x3606211840c9933 0x1afe35f84790329 0x1134063805704b1 0x360e58288a084b3) (w 0x32626c2c6cb16dd 0x1bea64cc21d042a 0x1bee31581e3058a 0x170a6c3c94710f5)) (q (w 0x21c46c38d898a86 0x15ca6c3c87510f6 0x31946304d8b8a8e 0x31864138c609b1b) (w 0x2c9600380631649 0x363e29885651075 0x361c43a8c6110f5 0x1afc21d487190e2))) (q (q (w 0x1a245af87828d7f 0x282a43ac3010626 0x2040ca487b899a 0x20b641683229417) (w 0xbac00484a30995 0x337c4be87888947 0x25f62dc854e8997 0x337e2d084211355)) (q (w 0x361e2fb88a30e31 0x4b26c8c5110ad1 0x8bc6a840f581ea 0x364e14a839c9aa3) (w 0x2da6cac6510c5d 0xa542ef4d978046 0x17e62fc87169b33 0x17aa6cdc35b1809)))))) (q (q (q (q (q (w 0x2d1c1d44d9d88fe 0x2d1e11782a715f2 0x32a4e6c9cd0ce1 0x2bd26cfc09d005e) (w 0x166c3174da1951a 0x52c5fd8a828b37 0x2e145348d0297f7 0x369626380fc9b47)) (q (w 0x2be26d3c35b0669 0x2be611283590532 0x18526d4c6e70c5d 0x18562d58631099a) (w 0x15a2318c0e9059d 0x13cc6324dab88d2 0x31046d7c83b1b5b 0x20364068d829b63))) (q (q (w 0x1fb22b5c45d0ad5 0x2bac2ef4db3876a 0xe8a575c4691b56 0xb8c5254db5861a) (w 0x33e26dbc2251656 0x8bc47c4cf9852a 0x17a460688a69b73 0xbc61788c48981b)) (q (w 0x166a6ddc6bd0e39 0x424076459b87e6 0xcc2076c195032e 0x303238dc3330e36) (w 0xf742bb4c0d98e6 0x36f658e83a898e7 0x2b226b6cd6d0c31 0x313e1338269189e)))) (q (q (q (w 0x34c25580490d51 0x1b2c3098a611352 0x1c743338195001a 0x1f8c1e781351392) (w 0x8544654a618ca6 0x6541918047001a 0x1a4c38e86671392 0x103a6dfc3850e2e)) (q (w 0x22b4286849f1232 0x115c35849198a62 0x80c124445788b6 0x24aa124c3a7074a) (w 0x2ae40ca445b928e 0x370e08b88669b83 0x18ce31985270ca5 0x8e446f81d103d9))) (q (q (w 0x31846c4894683db 0x37162dc89168473 0x24ca6b6c3411ad9 0xf5c51e4487890e) (w 0x34ea1ebc44d089e 0x6ac3844d3b89d6 0xcbc525437f86fe 0x21c440087169b8f)) (q (w 0x16766d4859c9b93 0x36a63b081ab0f35 0x1e7c6e5c1ab0ec9 0x373e27689d09b9b) (w 0x37460eb83571521 0x374e3d981430f1d 0x25d2667cccf0f31 0x19c26eac2570c36))))) (q (q (q (q (w 0x83c1be49a5934a 0x7442e288909baf 0x376616287e09123 0x6526edc28704c5) (w 0xc0c182833d18a2 0x21ec3ea84790212 0xe4443886710cd2 0xc8419d86469bbb)) (q (w 0x31f26efc191185a 0x377c4e486a7183e 0x21c433886550586 0x2240468c7d8722) (w 0xe7c6ee833d060a 0x21c426686a1073a 0x14403c4ddd8722 0x318a065c0cb019a))) (q (q (w 0x7545844c63880a 0x3be29e80ee9613 0xe926efc2770f05 0x151c2ba4de19b06) (w 0x316c68d897c9bc7 0x37961ae8de092fb 0x379e1d282dd0491 0x48c09383e5126d)) (q (w 0x24de02e8d2287cb 0x348e27884f31461 0x26aa393c7270349 0x16e462d84851b3a) (w 0x312e3e78c4a890b 0x361a6f4c29d03ad 0x10c46a94d878af2 0x6c466748019002)))) (q (q (q (w 0x333e68a87490ee6 0x2e2a498c2871261 0xddc3cb4b8b884e 0x354e2108d6a86ef) (w 0x1c746b5c3811af5 0x12ec2534deb90e2 0x24945d887ba9bdb 0x1c8e1a98722924b)) (q (w 0x168a39fc73f0efd 0x2ae41c44def845e 0x2ae615283a88713 0x176e1e483cd0bb5) (w 0x35860c48b4f1ac1 0x258605989611035 0x153a58fcb2d163d 0x1abe3e8844d0d5e))) (q (q (w 0x196c4e1842515c1 0x215417183330d5e 0x2be41178b2b04ea 0x108422746af86ba) (w 0xf7441d49c388a2 0x11ec41a8d070aea 0x2be6052844e87bb 0x361e4388d870f35)) (q (w 0x22ba6f8c32b17b1 0x29fc16748af82c2 0x1d56637875494ff 0x2daa29cc5390b85) (w 0x172a2e1c531128e 0x22c2570cae11612 0x2a92458c0b10786 0x15ca637c3af093e)))))))) (q (q (q (q (q (q (q (w 0xa1c66349ef93de 0x37ce6908c02998f 0x28126dac2af1b69 0x6a43954a0586ca) (w 0x195e32b87590eda 0x2b7a50ac3b11429 0x18d44914adf8456 0x2ffe31c8bfe9247)) (q (w 0x36aa3fbc38b0fed 0xe146ae4dab8c6e 0x15ae31b856a9abb 0x35d2441c8831a61) (w 0x18dc23146398c72 0x1c261c2870888c7 0x33c2698c3811bb5 0xe1464e438f871e))) (q (q (w 0x10a61d68428993b 0x35b2592c0611649 0x2b842e44cf1870a 0x2b866b58c948b93) (w 0x35ca425c38d1095 0xbb42514c958222 0x3b61c680ec85db 0x361a1c0c381191d)) (q (w 0xd8c40644a39af6 0x4e1c18012901b 0x3021c1c22f1b6d 0xe1453040c1838a) (w 0xe44438839c94c3 0x35b657a8870991f 0x33c2341c38b0d05 0x18dc67646358c6a)))) (q (q (q (w 0x16f611785bc8c6f 0x34e2406c1d51019 0x18ec0604ced8716 0x18ee3e981948183) (w 0x67a3e9c0b103d1 0x2a4c1244cf1829a 0x217e44d885e9a73 0x1e422e1c49f0b85)) (q (w 0xfd244dc765026a 0x283424084b70982 0x243c1d34d079a0e 0x4e43b24d758532) (w 0x1446734d7b8f6a 0xe9c3048a5899cf 0x361e41f836d0a7e 0x1e2a445c88b0ef5))) (q (q (w 0xeac3a447418e82 0x173c4d543ab99a6 0x17ac10385e68b9f 0x81e03485bb19be) (w 0x6022ddc1050e8d 0x50c3c3425584aa 0x2f8a2f3c76f0f46 0x2bc23d1cbe1105a)) (q (w 0x1c05b42298452 0x2dec3db482d800a 0x6dc22f865296f7 0x355e6ab879e97c7) (w 0x24b6311892d0745 0x283a530c51914c1 0x18dc3e34207840e 0x3354411871c9b6f))))) (q (q (q (q (w 0x10ec2ae8bb09bb7 0x212e082884a9763 0x37d63bb808f0f51 0x37de3e58cc10c41) (w 0x3aa6fcc4ef007d 0xd4c3c94dfb821a 0x37a2442c8850eae 0x2a4c5514de98546)) (q (w 0xed42c04dfd916e 0x78c03d85d90896 0x37fe22986830fee 0x9c01488f311bd) (w 0x2cc6e1816111de 0x370c49e80089b87 0x370e0af893d8166 0x24f4700c4071445))) (q (q (w 0x377a49ec0b31b86 0x35a6e1c1d903c6 0x1f3c52b403d807a 0x7043984a57897e) (w 0x34ae695875f0f32 0x377e3ce845d0f29 0x68a701c45d0f1d 0x191a702c10f0032)) (q (w 0x7d430c8953048a 0x19b21cec39d0736 0xc8418f804b0476 0x90e1e782428cdb) (w 0xef44728d2d1485 0xa6c15081d692a7 0x14c469d85729a5b 0x381e0ab8b8c9a77)))) (q (q (q (w 0x36c1938b070245 0x2d4c4a54e0981c2 0x31046d68a3c9c17 0x2512706cb7513a2) (w 0x25162a38d8b12ca 0x2144707cbdf03ad 0x382a708cc0506d2 0x75a705c5430a7e)) (q (w 0x21445ef8e139992 0x151c70589850cae 0xda418583a09c2b 0x195c4c282b503ae) (w 0x1c4401e883a9c2f 0x14fc2a381d3061a 0x17046c3403d8a86 0xf470b8e1983aa))) (q (q (w 0x38542a389850cae 0x385e0018a869c2b 0x75470dc6090c3d 0x2a6429f824f04a6) (w 0x2a666508b6e84a7 0x492650c3f30875 0xe7a70ec12b05ce 0x1746c04e1f8356)) (q (w 0x4dc5f587569c43 0x32a5f0cbe10f12 0x295201dc2af0076 0x26b448d40cb8432) (w 0x193c331869317b6 0xdbc4ac46658cca 0x1d1c1838796935b 0x1e5c0da872e8e8f)))))) (q (q (q (q (q (w 0x1ddc0d5876297d7 0x36662308d989c47 0x15f2712c2870bbd 0x10c45e84017802e) (w 0x35f25e8c79d0e56 0x36dc3de4d7d85d2 0x36c43de4db78f56 0x7040e2874f0e6e)) (q (w 0x73439b4e27837a 0x146464241cd8f7a 0x32163f187e5173a 0xc145338c590c8d) (w 0x106c2cb4c598606 0x7cc2bf44138826 0x321c4f841f383f2 0x1d0a4f8c74f0f3e))) (q (q (w 0x1cee39d8749038a 0x1e32714c1bd0ebd 0xac70b4e2b8af2 0x385e059827714fa) (w 0x1302716c2190fed 0x29a42ba4e2f8a72 0x2bb4085841c9c63 0x10765d98c1314ee)) (q (w 0x24ca53bc67b0445 0x27ac5074e339b5a 0xee435449eb8b72 0x126c24b8bb90096) (w 0x2dbc21f84130792 0xfcc65084f90af2 0x1b2c31786e70d76 0x2e1449944138e3a)))) (q (q (q (w 0x314c52a44978e0e 0x6d43bb46a98e26 0x35da507c79d0e6a 0x1c82650c72b1b46) (w 0x32840d881b51b46 0x35de0a486429943 0x178251dc5851475 0x2040094d959b2a)) (q (w 0x12dc0924e35850a 0x1ee44478ab0896f 0xf8c40c4ab18f76 0x1dc21f1c58f0b22) (w 0x2043bb458f97d6 0x6c43bc4beb8e6a 0x38d43384e378e9e 0x237601088dc9c6b))) (q (q (w 0x18b225bc4bd096d 0x18d225ec0030156 0x18b641086530bae 0xb5e16b8ab314f1) (w 0x21ea559c6cb09f9 0x74c49f4e39850e 0x341668285a2927f 0x30be2ba8c2f0ae5)) (q (w 0xe9a579c1d115e5 0x82c0eb4da19b42 0x38ee1d4889513c6 0x2a643d24e3d981a) (w 0x17c41be4a998f72 0x2fcc37385ab0b32 0x17c61c283410c2a 0x248c389818b05f5))))) (q (q (q (q (w 0x1a4435283030576 0x38fe1a083850ce2 0x119c68681430a51 0x1b3435882c51236) (w 0xe1433886550fde 0x38fc31a84190682 0x17c41e889c088cf 0x20242ee83050832)) (q (w 0x1a945f986510d9e 0xd0430a84b50ce2 0xf462d58635070a 0x185425a85870d61) (w 0x16ac31a83850682 0x15e420a45298f22 0x18d45f986e70a52 0x14a63c885ab0fde))) (q (q (w 0x115c3bc88570f55 0x83c29487f508ce 0xa1c2f887ef0f06 0x17442b683d104f2) (w 0xe141a08615096a 0x1e443e185ab0c6a 0x1c4c493877887a3 0xc0c15d8e3f05f6)) (q (w 0x15b4338869107a2 0x1e441a083850ba2 0x76447582fe8577 0x1a4413c812f04e2) (w 0xbee3c883850ce2 0x27f41888aef1af5 0xea444a83a716be 0x8c05380090f22)))) (q (q (q (w 0x7ac107827104e6 0x33045a683a48047 0x1f1c0eb8c090f96 0x9e41538299053e) (w 0x206c3d587c3070a 0x7ac3c88023025e 0xf4660987368047 0x7ac3bc812f0046)) (q (w 0x1de409783d08047 0x42c3a743d183d6 0x243ea819f038e 0xe140d080ad014e) (w 0x21c43cf83d105f6 0x7ac10787790046 0x1e4418c831b025e 0x64c03f8c1e8047))) (q (q (w 0x252a17dc385032e 0x282218cc707090e 0x1cc5c043d180b6 0x26ec5a98945187e) (w 0x3142233c5470aea 0x2f4c5e644879006 0xe92294c22f1a0a 0xea22b6c2cf05ba)) (q (w 0x6a450545dd840a 0xb9e173817c8be3 0x273a31ac35b13e5 0x1aa435388578672) (w 0x1a14132826718a6 0x1aa417e48eb8ce2 0xe9c1d483390602 0x19c434888eb04f2))))))) (q (q (q (q (q (q (w 0x23ae0a686428d53 0x347a493c52f0631 0x1714311494598c6 0x1164358436386c6) (w 0x138c3f187e50a26 0x171638e88231ab6 0x4f44e480d309fd 0x10ea09ec71d0d96)) (q (w 0x142c1f585110d72 0x364428346b98a1e 0x1afc33083eb0da2 0x198635c812f032a) (w 0x29f2121c65f0485 0x1ae605382310006 0x23ea35fc45d0c65 0xf5c2bb49bb9866))) (q (q (w 0x270623a894a87af 0x17aa5a6c24b15e1 0x2d725c0c3df0a9e 0x18c5434bd383b2) (w 0x357c2714c3f88a2 0x185416c89cc98a3 0xada4cfc7ef133e 0xade12781d306ae)) (q (w 0x17b2629c20f0b4d 0x312c53d469f8d3e 0x178e2f18a9a9a3f 0x6820ccc1430331) (w 0x12642fd4ce799ce 0x1bac31e86770582 0x17542db89ed0dd2 0x124008824503ee)))) (q (q (q (w 0x2d6c1348acf079a 0x18bc36d86710d0a 0x167420b8717119e 0xfac2d342c18af2) (w 0x10e66dd84388933 0x1d0c4388c871399 0x1ba62bc8bee8b6f 0x1b7e56886df063d)) (q (w 0x1bae16286910caa 0x21621b8c3710a99 0x2228ac5130a2a 0x233e2d9854d9642) (w 0xd9455649ed9832 0x27b439d4bef8296 0x2aac3a48cd10722 0x37644e285f88e77))) (q (q (w 0x78c17f49c5858a 0x356e162869119a3 0x231648085b31189 0x2bae37986d115d5) (w 0x357e39b80830f55 0x1de439b81b70f79 0xe9c66589589b23 0x19a409a8cd89b77)) (q (w 0x32063348c811392 0xf7463085311a0d 0x336612d81ea87bb 0x341e10788711bca) (w 0x251c4ad89e90e0d 0x341c27584e71a6a 0x21c46b68de093d3 0x379415889a29bcb))))) (q (q (q (q (w 0x21c44f1895f0b9a 0x34d44f48d07041e 0x1f0c10c87911a0e 0xe9c5828bf89347) (w 0x278c43b835d074a 0x268c66c887910e2 0x4143a749a3841e 0x310c00f803e93d3)) (q (w 0x16625fcc4dd0252 0x187c2d48c438af2 0x18ac131867f0dc6 0xb740eb426384f2) (w 0x21c415882ad074a 0x2102683cd3519b3 0x21c41d2895904a6 0x341c66c8a5905c6))) (q (q (w 0x22fa66cccd910f2 0xe9c43848bf8c56 0xea66cccd91a0f 0x21c45a985750a86) (w 0x1e440d487a28077 0x1e8e3bc87370eca 0xb7c438835d0599 0x38fe66c8d351bcb)) (q (w 0x21c40eb83590599 0x1a02720ccd905be 0x317c3d5808f13d2 0x21c454683a90416) (w 0x1a040cf87788d03 0xb34167832901c2 0xb7c15c89a31c82 0x75a166ce3f19b2)))) (q (q (q (w 0x21c4166824f0562 0xb3671f8cd905be 0x3362340c5310a15 0xb3616688771bca) (w 0x193c3fb89d515a1 0xc7c34b8695108a 0x268c0f18871058a 0x35b24eac7910672)) (q (w 0x27541ac83a91152 0x1132454cd0710e2 0x26042ba49d588f6 0x1c1a66cc47b07c6) (w 0x1eac69387b5124e 0x1fdc33f86e319b2 0x268c43b82790562 0x22a63e188711152))) (q (q (w 0xc7a332c6650325 0x18fe1628b5b0c7e 0x1a5c2f486e7154d 0xce431f831f0b0a) (w 0x15e416288750746 0x1f0c43882b10ba2 0x21d61ae871a8bd3 0x7440f185e90f22)) (q (w 0x22a416689a304b6 0xd8c38d45e990e2 0x17f42d486e486c7 0x33043058df70c46) (w 0xd8c3c887c310e2 0x96c16685e91982 0x20521b1c8711152 0x17a643883a510fa)))))) (q (q (q (q (q (w 0x21c42f4887d1755 0x1b9666088708bd3 0x9e437d85fd04c5 0x15e434483010746) (w 0x1f0c2e889a303c6 0x98e43888a90dca 0x98c3c8885f0e35 0x1b94166825b0bd2)) (q (w 0x1c6a131c8a910e2 0x18fc3c845e990fa 0x153c5b281e30672 0x17ac1ef85850416) (w 0x18fe43882b112f2 0x1c6c180891d0f21 0x18fc2d48dd50746 0x21c415881d10f86))) (q (q (w 0xb34454836304c6 0x310a131c25b1346 0xacc39b43638dce 0x1a2617483a48c7f) (w 0x4e43da85310fe1 0x75a37dc879025e 0x1fc643886898d12 0x20564d1862b11d1)) (q (w 0xf5e23e83d71515 0x205403d808f0f56 0x211433385f10e6e 0x226c19286970d32) (w 0xb1443c89a30c56 0x17c613187650f22 0xc9434a864f19a1 0x6840d1812f01fe)))) (q (q (q (w 0xb144d1862b00f6 0xb340e888750f22 0x23a234ac87104b6 0x268c3158697108a) (w 0x1bec19246958d2a 0x1d942f887790d2a 0x21d43c882c51346 0x21c412d82cd03a2)) (q (w 0x21c40e9890504c6 0x361a166c26310f2 0x21c41d287f105d2 0x21c41d38a5910f2) (w 0x34d413182cd0dca 0x5ac0d0426384c6 0xafc19042cd8ffa 0x17944d542e98686))) (q (q (w 0x10a418c894b08f6 0x22541318d350e0e 0xda468345f190e2 0x31cc2b2469590e2) (w 0x29c4298883b12b6 0xda413185b913ce 0x252a2b2c5f110e2 0x7542a1853f1726)) (q (w 0x1fc62f8869504b6 0x15cc3fec96f128d 0x96c2b28ccb0fe2 0x308a2b2c5f10d2a) (w 0x33fa2f8c8710566 0x1fc61598695891a 0x1b940eb82530745 0x94e43885650622))))) (q (q (q (q (w 0x34d40eb82ad1631 0x98c438856504a6 0x78c4d0884a84a7 0x34d412988710562) (w 0x33fa188c74f0ef2 0x6bc18887ab08f6 0x1a5439b874f0ef2 0x34d412988710562)) (q (w 0x360459283788623 0x1c1c18c85a71a3e 0x120667f847b0902 0x1204004832b17f9) (w 0x347c1bc84b31166 0x7440e982b90e0e 0x94c69a82b104c6 0x10ea188c8710622))) (q (q (w 0x1a3410786bb0932 0x18ac18882f9117e 0x21422983a90602 0x1cdc67f847b0f56) (w 0x94c43882b10d2a 0xc460f182631a6a 0x341a1bccd1f0e0d 0x21c469a82b10622)) (q (w 0x26b4438431184a6 0x78c162886c8903 0xd743c886fb0672 0x12043b2887112b2) (w 0x1266188825303a6 0x1a5c180884518a9 0x1ec162891b10d6 0x3fc08287790346)))) (q (q (q (w 0xd743c886fb0932 0x21c431589590672 0xc44240876503c6 0x28ca240c25303a6) (w 0xac44be849986ba 0x12cc240874e8967 0x96c43882530622 0xf441b425384c6)) (q (w 0xf61298d3510e2 0xe841858e1903ad 0xc4669a86e510e2 0xc4412d8e190569) (w 0x34d46d88871007a 0x22540eb403d84a6 0x21c4680887f0bca 0xac454642b58e22))) (q (q (w 0x4b400d8cbe8623 0x21c40eb830b024e 0x1c441d985f1098e 0x2e1418882b51a06) (w 0x164450a875b10e2 0xf41888263170a 0x1ed200dc87104a6 0x1c54097850309fa)) (q (w 0x32945d7867f10c2 0x9e415682b10fee 0x188c4be8b6d0a22 0x83c2dc887104b6) (w 0x21e440883eb11f2 0x1264131801b10ee 0x21e4131825b10e2 0x21e200dc01b10ee)))))))))) (q (q (q (q (q (q (q (w 0x21c400d87831856 0xa7c56081d6807b 0x1e0c68382a70532 0xe92129c8710036) (w 0xa6414f81d7065e 0x6c3c18d07054e 0xa7c344426390e2 0x6c3c18d070532)) (q (w 0x314c19242ad90e2 0x198c1f58693058a 0x14440828cfb0d92 0x33243a781bb04c6) (w 0x1d9409c82a50e6e 0x94c3c886210a8e 0xf4156896b0f6a 0x341c14c829f03ae))) (q (q (w 0xad6438801b0f06 0x9b4059840d0b4d 0xad43bc86b9059a 0x25ac31085430a8e) (w 0x94c01e8263055a 0xf600d87831a0e 0xf4619853110f1 0x388405987a284a7)) (q (w 0xdbc19c801b0f06 0x1ec438803d06ba 0xec13a820f0b42 0xdb437281fd160e) (w 0x186c12983a906de 0x6c3c1853f007a 0x2c7443c403b90e2 0x1e0c1d4803b03ae)))) (q (q (q (w 0xd741b4836d0036 0x21e201dc871007a 0xdb40eb835d1b7a 0xf41b4801b0f06) (w 0xd746de425390e2 0xf41b4836d03ae 0x98e438801b0f06 0x2cc0508b791461)) (q (w 0x1a643338bc10ef2 0x2c1c13a820f0646 0x25942ba86fb03fa 0x1d943c8874f0752) (w 0xce41298a8d04c6 0xec0eb835d06de 0xda400d878306da 0x1b9201dc871007a))) (q (q (w 0x1e0c01d81fd853e 0xee438803d0036 0xf400d81fd0f05 0x1b9401e41fd90e2) (w 0x98e07f84dc84a7 0xf41ae8b5f0751 0x6c3c182530076 0x353201dc1fd10e2)) (q (w 0xa9c43b8a8d06f2 0x6c3c1803b1a6a 0x2d1c71e403d90e2 0xec69a8871054e) (w 0xf601e801b0f06 0x341a0fecd3d134d 0x34d415381d704ae 0x21c400d87830076))))) (q (q (q (q (w 0x22540eb8aaf007a 0xec69a8871054e 0x6e01e801b0f06 0x167201dc15f0fd1) (w 0x83c11787c30af2 0x2c422883eb163e 0x2d0201ec01b0786 0x24444ef885515ea)) (q (w 0x34ca129c0050162 0x373426e86a10fbe 0x55c28284cd0ef2 0xc58f8a8702c2) (w 0x2c41e184511386 0x1f1a12bc01b0f3e 0x37bc2d485e512a2 0x9c13c825304ae))) (q (q (w 0x2c7c01e8c7f13be 0x2c42278453000a 0x23ba013c01b0786 0xc479816d117a) (w 0xf61e180b1000a 0x183c2fe86250f95 0x1b9c2cb85f70b52 0xce438c862f1146)) (q (w 0xb142bc8cab0036 0x4bc58f87c30cb6 0xf0c058845107d6 0x9c01e801b0f22) (w 0x15f42c387c6804f 0x1e7c1da8859054e 0x387c5438275095e 0x1ec12f85f70bf6)))) (q (q (q (w 0x27240b882f705ea 0x228c36c85790f6a 0x1f0c26686a10e32 0x1cda01ec01b163e) (w 0x1d946e681a9180a 0x1fb40ec803c82db 0x30b403d8a87076a 0xfe40b689c902e2)) (q (w 0x1f0c2bc859d07e2 0x4bc107822f0656 0x1d944328779163e 0x240b187b5029e) (w 0x29f201ec01b097a 0x1c74333819500f6 0x1de40028b1f025e 0x1cda0b6c01b02b2))) (q (q (w 0x6a43a787bd1c1a 0x5c63b281a7035a 0x53c0ac877902da 0x12f4013800882db) (w 0x2cc0cb8778804f 0x1f52129cb1f00f6 0x9e458f8a9d0672 0x9c459e879f036a)) (q (w 0x31e4058800902da 0x29439b80b30ef2 0x1d3a12bc01b1222 0x1d3a156c1051c12) (w 0x199c12981af0246 0x36c15682ff0d1e 0x2a7419b82b9156a 0x2cc3bc8b07163e)))))) (q (q (q (q (q (w 0x7fc0ec80a50e6e 0x2444058800902da 0x2bc2129c25718f2 0x2a7453781d7049e) (w 0x220b6c25302da 0x93c4878c150162 0x94c537833503ae 0x5b4013425382da)) (q (w 0x2d9c3da402784a6 0x2bd20b6c01b0f86 0x14503425397be 0xab657e8257866a) (w 0x1f1c2098de916d1 0x228c2fb86e90c1a 0xfcc2cb82b90e32 0x6c31786e70af2))) (q (q (w 0x1ec5808c86856b 0x25fc20989cd0ef2 0x1e7c3b285111c4e 0x1f2c50183650c3a) (w 0xfcc2cb85a9056a 0x95c00482cb0f56 0x1c7436582ad0672 0x17dc2fe862f0dce)) (q (w 0x9c38c88a30af2 0x1ed215ac01b0572 0x3a43e182b5115a 0xad601382570012) (w 0x144430d86190f95 0x2c4c6f785a91a5e 0x9c266870d056a 0xab419c82570012)))) (q (q (q (w 0x186c69742578036 0x29ac5968256855b 0x19dc523843884af 0x87c57486790772) (w 0x1c6436c83f30b3a 0x95c19b421f8036 0x370215ac22f04af 0x6c618879f036a)) (q (w 0xca45e6812f1bd2 0x2b0449f4379856a 0xca411788a10a52 0xca45e6838d06f2) (w 0x27439b8779056a 0x1ec0728009015a 0x18ea194c2b500b2 0x21541bcc79f036a))) (q (q (w 0x20b44ef8279056e 0x4bc013807b0ef2 0xca41988339056a 0xade00d8737045e) (w 0x2c4a1f8c0ad10c9 0xadc04e800902c6 0xfc4117802700b2 0x2f6458942b7856a)) (q (w 0x8bc01380590552 0xde2240c2b7056a 0x20b44ef8279054e 0x1ec15b84810e6e) (w 0xcc419c812f004e 0xfc43bc822f0652 0xfc45a7801b056a 0x11844e942b7856a))))) (q (q (q (q (w 0x1ed40b6859b08a6 0x22b4194c01b0f86 0x83c3d5833301d2 0xc9c457832886f3) (w 0x1ec107826d06f2 0x2cc3d583f1165a 0x29c0568009056e 0xfc412b80a10e6e)) (q (w 0xca6546874e814f 0xadc003816311a1 0x6a4703876486f3 0xfc639b87791b22) (w 0x4bc19a8a910491 0x199c4f489b504a6 0x6c3d5871d1906 0xde45a8873707e2))) (q (q (w 0x94e59680a70ef2 0x199c2ad89e51369 0x18bc38e85110d76 0x120600d845f0ca6) (w 0x18f428883530739 0xfdc3e5850d028a 0x167448c800b07d6 0x15e4107822d0012)) (q (w 0x26d409780d104ae 0x1a8438686670f7a 0x133438e8c830902 0x2cb43e1807b0626) (w 0x13d415b87ab0ef2 0xde45a883f10e6e 0x6c129879f014e 0x1d946d189e8828b)))) (q (q (q (w 0x199c3e387bd18f6 0x1c74641846108be 0x94e00d87b502da 0x1e7c3a782a71b41) (w 0x11840da81af0f8e 0x2cb403d816d04a6 0xadc3d580a70ef2 0x38ec4fb4253828a)) (q (w 0xde61548cff1aae 0xe766d08d9b143d 0x16ac2cd820f04ad 0x38dc0a78db10f96) (w 0x1de41ce879f1b9a 0xd7c0b7414f8036 0xa940eb8dcd0596 0x1de4136829b0542))) (q (q (w 0x1ef20b7cb51014e 0xde43e3845d029e 0x5b438e84530cce 0x29c59687c300f6) (w 0xadc0a287b50f56 0x94c39b816f16a2 0x12ac3f1414f8036 0x18f428a885909f2)) (q (w 0x10fc0ca80150282 0x116422a86bb0cce 0x5b4317871d0cd2 0x29c3bc8b2d00f6) (w 0x1f0c0a287b507e6 0x2d4406787ab056e 0x6c0a782530e6e 0x6c20987aa82df))))))) (q (q (w 0x1f2c1b284668537 0x11b442c85d10a36 0x18f4360829b0832 0x540a087650c8a) (w 0x10fc0ca8a9f0792 0x1c7433486bb0cce 0x1ed41f9816d0c5e 0x33c39b87ab0f86)) (w 0x53c0b7801b0f7a 0x514129873716a2 0x1de459682b700f6 0x145814e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,1072094762045659914401258659854),(11,108202698219675590928728136),(13,129),(17,1053944570272006171),(19,113812004266154),(25,6789163014883785252999),(29,120408268595339),(30,7637794315864816967814),(33,4239536166933935209913535662506119),(51,5760432126539666074735619711574022),(52,15772262570),(59,66498447057536491931697290),(73,23575750664013640577925126),(83,102816082550927),(90,62871780463815627174445190),(95,7379494858986439647366),(96,4169401059854355226653),(101,4722848401019082498074),(107,65289816507438526236926088),(113,1053962723153666195),(118,15090724699382107840526),(119,1139531115805499549),(122,7969952807728494829704),(152,702645114417717281),(158,38688983868390008162607123),(162,113262248452239),(173,515043509754858294182025461899),(179,837756402579759239),(180,981871590655615111),(182,8634058055200604143630),(184,932341340602376223),(186,121508115734677),(189,66800826230520022209536136),(201,10551816850933027127318),(202,10551816850933027127310),(203,10551816850933027094542),(204,86441553689123015700430862),(205,716158662482206859),(230,123154966519841),(231,222104838832168),(238,1918673077040152985610),(242,203417436643410),(244,792729753027199111),(245,128655344123947),(246,70729023424475179238113414),(249,196819158507561),(253,788215157075591307),(254,596758736424455115552935502029),(259,9335137998014477090996),(271,1193223273930893716027461450349478071979098122),(276,1058442681200779432),(282,837765199746654367),(284,16980517089),(289,71281717476027459592656562891572617242),(291,63140926257732844179407098236942032968),(292,106115490021547),(298,623988277804297955955510034580),(299,102816082641050),(300,586846450401634976841080094856),(303,3288653839),(305,118761350283287),(311,788223404620783751),(327,11806492703663296086033),(331,33851841631294956146851856),(342,9335119974817928274067),(346,129205167055002),(347,129205167054991),(349,1053944575775612993),(352,2596455471344333096093503560433702),(353,2176945508470663233542),(358,8043618173089699971210),(363,623992811276126011666770133146),(371,6936809037162194616460),(372,1414162722144362522),(374,544759813944144032382082695302),(376,108816532138530439923392552),(381,117578587760862821385158673),(392,132504104542361),(396,132506252435660),(398,11584825526706189451290),(399,1414163272303001642),(400,1414163272303001626),(401,1414163272302936090),(402,1414162721943142426),(404,106114684624920),(407,1139542662825058485),(418,1414199006430928938),(426,471003302292031396619141248257605373231130),(433,233653469536298),(440,67708000341195045775777949),(441,9335043388333347782801),(443,65893541569970098078474267),(446,562985691509047338),(447,96718788228419618752159773),(448,96719378807960052785602592),(449,76473413374560222181712043),(451,94909975052723711884099631),(452,38688983814345163366719502),(455,708167595791243854139286085654),(469,8264852999535111446559),(479,1085481323139809415),(488,842257802512687243),(491,123708950847630),(492,9298244509316563935374),(494,139104395993307),(495,132506990485680),(497,128108205826216),(498,8154379716068944035988),(500,65289669010057027776749704),(502,104575478007445987801645062),(506,8634067138824709456076),(511,1058469622054510795),(512,139103993290957),(516,129206643695818),(522,1630361895557636173),(526,1085463728135282833),(532,16175046861),(536,1080969473349263407),(540,38689574240771459292643390),(541,1504246261309063182),(542,1504246261309030414),(555,1837530776011939919),(557,1085491220020060364),(561,15200626076826045120544),(569,116562259992721),(572,3547423),(578,9335137998014476845201),(579,435582698625236506348740110273687230554118),(581,132505379938449),(583,72846488503903778604712080),(587,132506252435609),(593,1053947873706115122),(603,959382729375531144),(606,113812004266123),(608,1139543212648243404),(613,708167595791297905581151739926),(614,27717009470),(625,1837521980254421017),(626,400866551425204248),(637,12765561280206010277919),(638,1558296054712582170),(639,1558295504352788506),(640,856730678146176996341057290266),(650,1747449987975569480),(655,1837537373954220104),(657,129207314538635),(660,1135039063264813231),(666,9335137989217175961781),(668,139104395944141),(677,139103053611165),(678,87421711630470),(679,1139540462124204220),(682,139103053766684),(683,4868288383326301830103629057163326),(684,436884902009831455),(685,12322861933837510909966),(686,12322934001327489499150),(687,4722722293080878473238),(691,12987084341976316444704),(692,12987084341976316379168),(693,12987016787981637378080),(694,106115490013330),(711,8043645194136902647841),(718,4722848421910810181674),(729,10671497351),(730,37480722275694266527842348),(731,7084234305536715391000),(733,981868287690530839),(734,9298217461878128746650),(736,139103993077933),(737,9335137992516986101964),(738,1010197761262176193751890001945),(739,65289816381322892860866696),(740,1080994218401956027),(743,76171182131342791616856236),(749,13577380161132188737607),(750,106115221495945),(753,1085497817961980074),(755,8043708259925788049435),(756,626470506292979725097529393326),(764,576524529481269298),(771,8265123232005697019962),(777,38689205305888334693007386),(778,4612208498113751007292),(788,129203287834763),(790,2596457948432968646164450791350304),(791,28455206974),(792,14161445043),(793,4612122911575868964893),(794,1085473625619013777),(795,4169401058206027333664),(796,96718677764131256539545629),(798,213856219643910),(799,132504104607760),(800,216055242899462),(801,10671571097),(802,218254266155014),(803,213308745809960),(804,222652312666118),(805,224851335921670),(806,224853617901608),(807,3449143),(808,3481969),(809,4722803382616404246560),(810,3547451),(811,864778000343892001),(812,3186959),(814,932341891634348167),(815,3514653),(816,36391876007570808331548622580705648654),(818,477898050187881824907014914070),(819,3514655),(820,4722645723640808783886),(821,216057524879400),(822,6368939076971017257972522568499240),(823,220455571390504),(824,28992077886),(825,164380478373928),(826,990912328437547147),(827,218258695880776),(830,3023151),(832,1139534415481421978),(833,70371898638350),(834,3547439),(835,932325396946477190),(837,132504104575133),(840,3547447),(841,3416379),(845,10671472775),(847,8892267506061763010702),(849,15771885707),(850,3547457),(851,576494840922390550),(852,477883543078046457602920071182),(853,222656742391880),(854,16443400371),(855,5132043903511762050329466895646862),(856,224306009833544),(858,1837511533753065478),(860,129204361617547),(861,3481935),(862,3514703),(863,37783101264010418793480221),(867,10671562894),(869,3514715),(871,11806479192865622130736),(873,113810125070475),(874,9298244509316631060680),(875,1396149973305049110),(876,3449191),(877,3481959),(879,777520042916281023267550462002),(881,3416427),(883,3481963),(884,13356005721448725045327),(885,15975673097578183352376),(886,1058466873409667279),(888,9298244509316631068872),(890,139104060145844),(891,1135030266030686301),(892,139104060407989),(894,4722848401019082522671),(898,940939013525417482114432458781),(899,16175079644),(900,96718788228419618752167965),(901,132505983885488),(903,3416445),(905,576493741612089370),(907,27918336062),(908,28186771518),(909,8633923006042299809964),(910,28723642430),(911,1053958323832209555),(913,5756032738067560767504),(915,6936818032266620067982),(925,1008889883777048600),(927,8264925057129149480993),(928,8265006138415116664865),(931,981890282084319289),(938,8892344070006086434985),(942,8043645193034236903457),(958,12322934001327489499206),(960,1360121175547961358),(998,8855446057364291846193),(999,14832836817),(1000,113813011112078),(1001,932341891634372743),(1002,4722659250934311682080),(1003,86446239720618521975595030),(1004,102816283074587),(1005,113810125045895),(1006,8264979067335235330075),(1007,14564294809),(1008,576493191252230170),(1009,4722803382616941117472),(1010,4722803380417380991008),(1011,8855148803293056737310),(1012,96217939001483),(1013,3099395317540793450536),(1014,576519580873637926),(1015,1842034374364004401),(1016,132506252222609),(1017,977397681265098894),(1018,4612194984016132833342),(1019,166029477404714),(1020,13892837511),(1021,11806425149669892284448),(1022,123709823852689),(1023,113810125037703),(1024,747788326878469900157426458666),(1025,96718788228419618550841369),(1026,1008911880251637793),(1027,4722659247634904252433),(1028,4612194984014522073136),(1029,1085484072322023622),(1030,139100771786925),(1031,1139543212648243401),(1032,139104396075210),(1033,864778000343506977),(1035,123709018415257),(1036,132506252411087),(1037,113811198828698),(1038,1013397337601638536),(1039,905310946544746632),(1040,562985691509030944),(1041,3514721),(1042,132504104665257),(1043,132506252411081),(1044,12483543103),(1045,120407060603014),(1046,927828394523099279),(1047,87421711769734),(1048,9298028310144627409052),(1049,1013431426891784399),(1050,139103322177743),(1052,139103322103961),(1053,139103322218696),(1054,1135039063399211201),(1055,139102986444973),(1056,106115288629401),(1057,1139531116141191322),(1058,3481903),(1059,123709286916303),(1060,120407194820742),(1062,70371965788174),(1063,106114617548957),(1064,139101174358189),(1065,1139531116342493384),(1066,106114953126063),(1067,12952510521),(1069,67706967152371985896177710),(1070,87421711753363),(1072,1139516821147631770),(1073,932332543839166598),(1074,102815008776326),(1075,932341340804694166),(1076,1085473625686343855),(1079,14698143891),(1081,114363102470286),(1082,76473192036149335736828076),(1085,4722659250934043246624),(1086,139104395731117),(1088,36225641522074530447049402923450884118),(1089,990912328639283339),(1090,1135009371148263485),(1091,4611978786491248934941),(1092,113810124980362),(1093,9297870661063897899023),(1094,128653464461342),(1095,128657893646432),(1096,139104395591853),(1097,132505715417264),(1098,12953493680),(1099,1080987070167130256),(1100,8634058125577939419334),(1102,114363102224523),(1103,118757322809415),(1104,103366643843242),(1105,3449203),(1106,792727552393306248),(1107,9298244509318241452204),(1109,114363101986951),(1110,8634062630277010899082),(1112,986402131606364295),(1113,12550660243),(1114,113813010628743),(1115,1008893188151312417),(1116,9298010295746184970396),(1117,87421308977286),(1118,10671546506),(1120,102816753819802),(1121,8634085138376321482785),(1122,14698143889),(1123,8633918497494601515146),(1124,7121222421509420777611),(1125,1918659564040838266886),(1126,32340684347767820887670790),(1127,87421711687818),(1128,8634062628074497925258),(1129,91277847263391892178780174),(1130,11745353863),(1131,477901379235328234814671306888),(1132,55616786497414924738887814),(1133,1630414672786972770),(1134,114363102060679),(1135,8633913992245169733770),(1136,990912328639144083),(1137,10201079865),(1138,132505379938511),(1139,1135036313412165786),(1141,120407194837145),(1142,196819158614063),(1143,113810125013127),(1144,15771852939),(1146,15771754635),(1147,986399379740115086),(1148,139104396075178),(1149,1139544862318485724),(1150,12550791327),(1151,94018915745931),(1152,120407194738827),(1153,120410080764051),(1154,1139534413736345757),(1155,945868085222645907),(1156,10268893322),(1157,1139531116140675211),(1158,1139531116141166734),(1160,96218677321870),(1161,1013431426690441373),(1162,8633913992245169840270),(1163,139104060408020),(1165,172627352576026),(1167,927828394320977935),(1168,9335151511563212128460),(1169,11806479192865622130720),(1170,1080987069696835665),(1172,123709756735695),(1173,1085491220020134095),(1174,7464553198301734487226637532143696),(1175,14020088508102268911676),(1176,111225787599529898595065903),(1177,123709890977992),(1178,7084252354570109820987),(1179,119860794843279),(1180,129207717552345),(1181,114363102478537),(1182,120410416210079),(1183,1080969475833340048),(1184,123709555384531),(1185,132506990543048),(1186,1058466322848366766),(1187,15101272268),(1188,7084401006900703273116),(1189,15101198540),(1190,123709823779020),(1191,128655746162752),(1193,1085484072322015371),(1194,940945658153299779342303985744),(1195,66801195268999683409158331),(1196,106115490021528),(1197,132506252378321),(1198,87421510361227),(1199,15101264077),(1200,113811198828691),(1201,869297544030929050),(1202,15101296841),(1203,139104060407869),(1204,1013430326775750810),(1206,120410617782426),(1208,4722780864068645797914),(1209,96718677547956825762299933),(1210,1135037413930541228),(1211,916185040805901156987932467227),(1213,13356005721448725102666),(1214,1139543212648005808),(1216,9298244509318241820880),(1217,10551803340134145040406),(1218,711654513233231905),(1219,12765709902292852490266),(1220,900821639964467334),(1221,17531343052985563827470346),(1222,139103993192653),(1223,936862535235395729),(1224,1657386792527863881),(1225,13577312604388730871887),(1226,61057026490673648194666635),(1227,139101174431901),(1228,106114684625033),(1229,932332544376094859),(1230,114363102478471),(1231,67959377742452257339666583041735983136),(1234,576494840519639062),(1235,130307229155533),(1236,12765561280205473407007),(1237,1062978719307120844),(1238,1139516820677697688),(1239,15101239504),(1240,869297544366366874),(1241,10671538315),(1242,86441110967250403264249873),(1243,106114483200145),(1244,66498742214450520209424524),(1245,76473561187229983072297136),(1246,132504104632497),(1247,981886983818403975),(1248,123708951331017),(1249,113813212414094),(1250,66499000329233417531514922),(1251,170436718682171),(1252,4722645723640808816662),(1253,864778000343957537),(1254,4722659250934311747616),(1255,12953550905),(1256,123709555335313),(1258,1085491219147604110),(1259,114852675792873177769017395),(1260,106115489955993),(1261,1135039063265091786),(1262,9298240006267497734348),(1264,12953518141),(1265,132504104689837),(1267,1139543212648267957),(1268,10200801303),(1269,9335137998014678515918),(1270,10671595665),(1271,139103322210523),(1272,11806780981871961948220),(1273,132504104698001),(1274,132506990485703),(1275,1085495067505336465),(1276,130305953980587),(1277,132506923524301),(1278,106115557032093),(1279,132504104665233),(1280,198465338834984),(1281,1139516821147566234),(1282,1139531114798792861),(1283,12685041810),(1284,102815746965650),(1285,86440483710397902728937489),(1286,132506252443860),(1287,8855301933380123099169),(1288,121510733349021),(1289,132506923425997),(1291,9298023790048297885727),(1292,1139540462862344349),(1293,576524530555174974),(1294,196828218310694),(1295,1288116365316784219),(1296,130306826453197),(1297,986402131404865678),(1298,139104395690157),(1299,113810125045905),(1300,1058456975590146186),(1301,869289297358069913),(1302,986399382491603098),(1303,203418040549429),(1305,1139543212647989422),(1306,9335115471769533120691),(1307,1139516821147631786),(1308,113808983597131),(1309,196828219367522),(1310,121510599155912),(1311,1139516821147426961),(1312,9298244509318241714379),(1313,132505044336841),(1314,111611101716619),(1316,13355924648406880313355),(1317,9335133493863080427692),(1318,972863841443668104),(1319,8043753310218397859986),(1320,235301998436383),(1321,139103322218713),(1322,576493741612023834),(1323,1085495068377948360),(1324,9335151511563211866289),(1325,106115490054193),(1326,113810125013137),(1327,7969844721339317035158),(1328,38689205305878437075083293),(1329,1842004685268148230),(1330,12987016787981905813536),(1331,1747432393037717551),(1332,123709890822301),(1333,102816082509963),(1334,1819489987075645487),(1335,102816485294234),(1337,986394433816969373),(1338,792729753027223687),(1339,14905446625006609326090),(1340,1058449279075868826),(1341,1085491220087242909),(1342,96218677100678),(1343,139102986330258),(1344,9298240006267497734291),(1345,102815008792718),(1346,120411087610010),(1347,8634058125027579117706),(1348,1058465773025312906),(1349,123709823770769),(1350,106114684625049),(1351,106114214731921),(1352,106115490029721),(1353,106115020071065),(1354,106115221594269),(1355,114363102257291),(1356,4746638506656493238599231621021722),(1357,128104917229738),(1358,103366643761299),(1360,16443400372),(1361,1008893188419747873),(1362,1139531116342476954),(1364,16443138194),(1365,1008889889078911009),(1366,103366643671194),(1368,109417084915129658387464266),(1369,1932094823784333338),(1370,98416425255046),(1371,8633913992244431536262),(1372,106115221545105),(1373,8892384605701536342214),(1374,833262699832230047),(1375,833262699832000646),(1377,869297543829471378),(1378,1135039063399309484),(1379,8043618171440365453455),(1380,8855274904080005603375),(1381,129204025663563),(1382,72543814313632103021019278),(1383,4722645732437975711782),(1384,170428262187046),(1385,9298240006265349947546),(1386,1139531115805253786),(1387,767614100101202774585883484187),(1388,87421443252359),(1389,4178636939805184104210838994542614),(1390,8855274911783164182555),(1391,132506923262125),(1392,747778050492341194612722188326),(1393,9298167906338033598497),(1394,7600923336362504347663),(1395,164378196393990),(1396,17531121683048928624328710),(1397,68460373710454268496262535241066086417),(1398,96217938993287),(1399,120407194804371),(1401,102816149790893),(1403,113263121064073),(1404,936862535235526801),(1405,14832787611),(1407,986407078938722451),(1409,986399381686542483),(1410,102816753819818),(1412,139100771688618),(1413,7969898747490334834823),(1414,139104395583661),(1415,139103992930477),(1416,842269349196808334),(1417,8670951612624504479882),(1418,1134992874514653275),(1419,8264857502583775559738),(1420,132506923172013),(1421,8855504605810728960144),(1423,63),(1424,10671595667),(1425,10671472778),(1427,851282595832750239),(1428,1135026963334570077),(1429,9335151511563211866284),(1430,1531967),(1431,9298172442927037055132),(1432,6936818046562083356826),(1433,53199082445646305766228104),(1434,91819892392071),(1435,1139513522210095274),(1436,106115422945461),(1437,6789199049178161004692),(1439,102815008637062),(1441,129206173786287),(1442,96217938935946),(1443,1085496715766096047),(1444,1135030815786868892),(1445,869298093920968847),(1446,851277098341736616),(1447,1294399),(1448,96217066512527),(1449,123709286916241),(1450,96768768532615),(1451,990912328102027403),(1452,1058466873409249419),(1453,196819762872358),(1454,8633913992795529773222),(1456,7969898747490334834833),(1457,1139531114798727325),(1458,1139516821147680944),(1461,1085491220020134100),(1463,12765628834750780792858),(1464,13355929156955920621615),(1465,1058466322915647630),(1466,1013423729169260689),(1467,72543260834744847966658703),(1468,1080981022584717456),(1469,9298212975317508284491),(1470,8302021236950171861131),(1471,96768768655499),(1472,1139543212715114672),(1473,941344690761965702),(1474,132506252288153),(1475,8892344068353730928655),(1476,8634058125027780444298),(1477,111611974221965),(1478,123709756252314),(1479,123709823852751),(1480,9298240005718076661856),(1482,7969822201690302128264),(1483,8855419053355559501905),(1484,1058466322848104590),(1485,9298086833846011830353),(1486,7600761199081552486428),(1487,130305752514731),(1488,9298244509314483323048),(1489,96768767614991),(1490,7084252339176946802713),(1491,87421711663243),(1492,96217939026059),(1494,8855450582408893153424),(1496,827011653689239581708784320526),(1497,96217938968721),(1498,113811198722191),(1499,1135039063264690346),(1500,13355924648408021327914),(1501,117111814414470),(1502,527418073891008798754985894024),(1503,10603716638),(1505,123709890961565),(1506,119857237434461),(1507,18438258805648117498970122),(1508,121510196142230),(1509,65893947393870761792094364),(1511,1139526716819398811),(1512,7464521003396424265348751385165871),(1513,8633913992795529773095),(1514,8855148803289835233310),(1515,120410617364555),(1516,8080516174183870578843),(1517,170428262187030),(1518,1139513522210095258),(1519,106114617516185),(1520,8043618172539943247899),(1521,38689205310393033831997457),(1522,8265123242997524987979),(1523,702645114417979425),(1524,70729023428980979902242951),(1525,8855148803294063091727),(1526,86441110967250403264217105),(1527,139100771573917),(1528,1085495067438088337),(1529,233104854622267),(1530,50179614501320403205255507223513284614),(1531,14020088509750865256508),(1532,534853572365972554773314044048),(1533,102815008792711),(1534,10671571079),(1535,11806425149670160719904),(1536,1819518574713471015),(1537,1008911880251736097),(1538,106115489980561),(1539,106115489964177),(1540,37783101309046415067316241),(1541,5801308950768048777645503533146144),(1542,76171219020335034714685615),(1543,6126025544605040431963892701560870),(1544,106115422740637),(1545,96217939001489),(1547,1058466873409659027),(1548,87421711687819),(1549,1058466322915647623),(1550,1085487920612253835),(1551,1751932692720738310),(1552,8744815151213861757070),(1554,123709554925713),(1555,123705595469969),(1556,63145347830456800377835441619514777626),(1558,213857092165642),(1559,123709823770777),(1561,9335137990317962666160),(1562,27717009467),(1563,139103322202265),(1564,1013430876934668495),(1565,11585037196439035723823),(1566,13726043990878331502642),(1567,8634058125027579355278),(1568,123709823328401),(1570,108807456308920429287432232),(1571,196828219367462),(1572,13283268083316703952934),(1573,132505983983792),(1574,1085495067438227601),(1575,6125881982250684735367682497757198),(1576,240187269024894923367306575878),(1579,1823983689688825871),(1580,960732746783191983022968004646),(1581,1139543212648169648),(1582,132506252443793),(1583,1085495068646301872),(1584,139104395993304),(1585,129207314800779),(1586,123709555286161),(1587,13429788193594314154028),(1588,15054155514392820908070),(1589,4612194960923368480800),(1590,19646963250823612227272719),(1591,139102919499930),(1592,138553095626845),(1594,76169411027718040785748122),(1595,96768164479022),(1597,86441553689107622403383310),(1598,10801235121238092166484008581652889606),(1600,3772914467097519889358494768554006),(1602,4422075372045669932871609907396640),(1603,12886147129),(1604,106393072833234457305251872),(1605,508942496047685664),(1606,79169199677487),(1607,11806208975238779502624),(1608,1062978719373934731),(1609,7600923328665922953231),(1610,65289742819552418518474886),(1611,9298140877039728304144),(1612,2515296122368783587787465577086982),(1613,1837521980522823709),(1614,4722776342873476685846),(1615,37782289463144991374442527),(1616,72846082531392026856136735),(1617,8080633257327412322444),(1619,1139543212647948381),(1620,96768768434215),(1621,70372771192858),(1622,6789163011584847675537),(1623,702640713217089569),(1624,995412625906122888),(1625,9298240005716868702286),(1626,8265069192108703334433),(1627,8043645193034236928064),(1628,104576031436796394391986205),(1629,708177872841365309530366246959),(1630,196819762872367),(1633,9335151511563211907253),(1634,6862837367096501084191),(1635,72544183090809514660061227),(1636,139101174407321),(1638,106115422855313),(1639,1008911880251703329),(1640,1396149972701143062),(1641,711654513232846881),(1642,106394327491054646451732512),(1643,139101174341777),(1645,138548934877277),(1646,871585958027251672001020698656),(1647,1062978719307145422),(1648,7600923336367873310753),(1649,6125881977415719326687508350492710),(1650,9297870667660967288857),(1651,465519862299957406928664150155),(1652,869295894763380881),(1653,9298023790046486437952),(1654,72541378924527372957245482),(1655,9298167940976811344081),(1656,120407194837142),(1657,8117553796212875042955),(1658,7121285482350571135129),(1659,869295894964797597),(1660,111225787599529899735916561),(1662,8855148809893817745441),(1663,132506252345520),(1664,123709018439833),(1665,132506252443801),(1666,1135039063264829610),(1668,79167052046361),(1669,11584825526706189361181),(1670,11585118260681968443421),(1671,119853277749277),(1672,8633913992243559088167),(1673,981871590654828571),(1674,864778000075071521),(1675,7084198295981418356761),(1676,9335038906177552965786),(1677,1139543212648112304),(1678,1008911879848984609),(1680,1139531116342124698),(1681,1139539913442271385),(1682,67706967188404633487999009),(1683,1630361895087759402),(1684,109415387598432267080826922),(1685,1008911880117420065),(1686,98967926202513),(1687,120960977428627),(1688,11142342363015744405542),(1689,96719673955865232272654368),(1691,139103322104012),(1692,869298093652418713),(1693,139103993340123),(1694,8892384605702140330191),(1695,972892981723054215),(1696,972892978904481927),(1697,1085463728806281351),(1698,102815008792729),(1699,15101198489),(1700,827016490425324027076103684110),(1701,123709555277981),(1702,9298028310144090341528),(1703,842269349062525062),(1704,6490952961510737668298525853024288),(1705,129206643695786),(1706,86441110980777694820778001),(1707,123158188507169),(1708,1139543212648104124),(1709,1950092727471693846),(1710,10551803340134145040398),(1711,113259361591311),(1712,576477796478664718),(1713,15100780689),(1714,68010047157495888950247560),(1715,8301845566324644954248),(1716,123708011520153),(1717,12885418031),(1719,1058448728514699406),(1720,4722848400468722704410),(1721,7969939309027394764934),(1722,106114617548942),(1723,87421711753355),(1724,995414278193504406),(1725,119857236893723),(1726,139102986379445),(1727,1917027),(1728,995415378242396298),(1729,103366643884202),(1730,15827788350986566361114),(1732,139104395993293),(1733,139103322177693),(1734,139103322177681),(1735,9335137998014946975950),(1736,123155906691105),(1737,792320314938127972792055103505),(1738,4722875446807511941168),(1739,7600810746377189580938),(1740,111225898279994890541080593),(1742,1085497266461343889),(1743,7674638264415126954119),(1745,132506251927705),(1746,995394484165582994),(1747,869297543829495962),(1748,8633941003393546067999),(1749,12987016787981905428497),(1750,123708548259985),(1751,1139534415615172753),(1752,139103321661585),(1753,896286701772062758),(1754,869298093518168209),(1755,8855446074952719515680),(1756,1139543212647997615),(1757,8855306453474438480016),(1759,21269818298956882983922769333749760018),(1760,4722645723640808816654),(1761,11409670183),(1762,1139543212648267988),(1763,9335133493863080468652),(1764,27918860446),(1765,85766269313055),(1767,123708950913169),(1768,869297543963803801),(1769,8855419042361449373723),(1771,770184260119650354),(1772,70372703944730),(1773,72543149811950203609530400),(1774,23878683293374124153634847),(1775,8855365002463449587776),(1776,106115490078890),(1777,139103322112157),(1779,106115490013355),(1780,132503232192687),(1781,28724166703),(1782,134704805863570),(1783,129758144192687),(1784,8080525187430506422427),(1785,626465367804920604102992543777),(1786,8855364983772758269967),(1788,8006643616849647968390),(1789,7748434236364347834515),(1790,8265010639266368323617),(1791,7261850416460390607644873627918378),(1792,986402128183541899),(1793,8855274878243026100282),(1794,87421443186823),(1797,139103322218641),(1799,869293695874465945),(1800,1139516820342120593),(1801,1139516820140916889),(1802,76473413541212098682552353),(1803,8634058125026035843231),(1805,1139540462325432500),(1806,972877035583225992),(1809,8855148809891133005857),(1810,111225898279994890608189487),(1812,8264843959344669401113),(1813,128655343509562),(1814,1360145915297792047),(1815,1139543212648259801),(1816,123709018407069),(1817,1013431426891325585),(1818,38688024583646733400268817),(1820,38689795484596856347287584),(1822,76171219020313594237943983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521582,get4 s2521582 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521582 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c17b8db31015 0x125425085ab0bf6 0x3cc5ee8dfb0f96 0x1c6445185790596) (w 0x5c4076414f8036 0x161c07886b10eca 0x125425787c701d6 0x16142fd85f70bde)) (q (w 0x11142c1857d05ee 0x2c4004807b076a 0x4143a780ff0156 0xce40da8d9281db) (w 0x1f2c43083330f3e 0x241a0b7c01b0b56 0x1f1c40584710942 0x9b4076844902de))) (q (q (w 0x1d3c01e80a50e6e 0x1c6445186d9020a 0x1c7433384cd0d42 0x166420b85a907d6) (w 0x15e42ce862f0dce 0x2ac0588009165a 0xadc3e180a70ef2 0x6c0a28027041e)) (q (w 0x33d40da879e81db 0x31ec27b8765032a 0x3a42fd850f0f6a 0x53c0eb80ed0572) (w 0x1b9c33383eb0b32 0x18bc38e859d1146 0x4142bc874f0e32 0x2cb43e1807b007a)))) (q (q (q (w 0x89410780a70ef2 0x29439b802704da 0x51405580b10012 0x1e7a01ec01b056e) (w 0x1de40da81af0652 0x6c3bc86690e6e 0xd7c1d3879e81db 0x75c3348171036a)) (q (w 0x9b439b803d01da 0x51401380a5044a 0x1ec59680a70ef2 0x1c344eb403d8036) (w 0x6c266871312e2 0x1db409a8caa814f 0x195c6d887a10696 0x6c3ac8c031396))) (q (q (w 0x6c0478dc081db 0x53e39d8742828b 0x3652076c0ed0f09 0x6c4390416f8036) (w 0x6d439e41718e4a 0x19b20b8c171038e 0x94e0fa82c50606 0x33ca04bc0971329)) (q (w 0x269214dc4071422 0xe2c6ec82c504c2 0x6c1cf42b78036 0xca600d839885ef) (w 0x177a1bcc01b0acd 0x6c30c43998036 0xe7e00d8568873b 0xe6a1e4c01b0c2d))))) (q (q (q (q (w 0x6c2f0439b8036 0x104e00d866887e3 0x1a9a20bc01b0fc5 0x6c26644198036) (w 0x119e00d8670887f 0x1c5a236c01b0e31 0x6c38e44718036 0x126600d862e8903)) (q (w 0x2722259c01b0fc1 0x6c38244cd8036 0x13e600d8c3489ef 0x1f92282c01b1005) (w 0x6c3f6451b8036 0x159e00d8a1a8acb 0x1c4a2b4c01b0ca5 0x6c61445918036))) (q (q (w 0x177e00d86fc8b37 0x2b3a2f0c01b0fa9 0x6c42645ef8036 0x91e00d82468be3) (w 0x184a2afc01b0abd 0x6c52a460d8036 0xa3e00d828e8c1f 0x3352309c01b1911)) (q (w 0x6c65546178036 0x189600d8cdc8c33 0x155a315c01b15b5 0x6c40345578036) (w 0x18ee00d8c9c8c5f 0x34ca329c01b0d05 0x6c440465b8036 0x19a600d8cec8cc7)))) (q (q (q (w 0x21ea009c01b0025 0x6c1bf466d8036 0x19c600d8dd886ff 0x1c2233cc01b1b7d) (w 0x6c1c0467f8036 0x167600d859c8703 0x2982341c01b1aa1 0x6c6b046898036)) (q (w 0x176e00d85da8d1b 0x32122fcc01b0bf1 0x6c6ed46958036 0x1a9e00d8dfe8d2f) (w 0x3662364c01b1399 0x6c6b846e58036 0xe2600d83888df7 0x38d237ec01b1259))) (q (q (w 0x6c06547058036 0x1c2600d8a988197 0x18b2388c01b1c71 0x6c5f1462d8036) (w 0x171600d85c48e27 0x121a38ac01b1c49 0x6c35444878036 0x198600d86608d53)) (q (w 0x267a09ec01b0279 0x6c16047178036 0x10e600d84388583 0x2baa38cc01b1389) (w 0x6c640471d8036 0x1cf67198c408037 0x1aac0e7823f0fed 0x1c541f8841f07a6)))))) (q (q (q (q (q (w 0x107e1438651108a 0xcf418e823b191d 0xc1418182f30c8e 0x313a18ec6550d4a) (w 0x72c68b4715923e 0x1e8e5d684a68eb7 0x1e5a3eacd0f0f79 0x32dc5b747e19a52)) (q (w 0x1f961538e3c8fc7 0x12023f6cbe51561 0x200e58f851d1b0a 0x1b22403c2491141) (w 0x156c3df4815860e 0x156e3d68b7b0e72 0x14741a5859b0645 0x117c2b441398272))) (q (q (w 0x238c336459b8f2a 0xd8e1b18498906f 0x1e32425cb1f0f4e 0x32f43c6484d8aca) (w 0x128e16284a290b3 0x5a42fc7011879 0x32f43cd40178ba6 0x21ae16284188ba7)) (q (w 0x26e2436c2c50df5 0x171a216c3b3085a 0xf8440f84dd01ba 0x362c41d853f07aa) (w 0xf9206ec1110f9e 0x3321f2c3b1098e 0x15ca40fc30f0406 0x15144e04871971e)))) (q (q (q (w 0x15ca438c87114d2 0x10ac31148779226 0x15a2215c3651bc6 0x8c18f45178a2e) (w 0x93e12788908047 0x289243cc12f0c31 0x7343cf424f849e 0x21ee03d85f0839b)) (q (w 0x1e2a43fc5430765 0x7163c28757038a 0x30f2440c0810be1 0x193438086e105e2) (w 0xbc618183050cde 0x32c2380c33f0c31 0x131e26381271312 0xce4182827f0651))) (q (q (w 0xaf41638331119a 0x233244dc20f0572 0x17ec18183050936 0xee43c8889b05f2) (w 0x78c5dc85830432 0x119c34886a50af2 0x1b9c23688a30db2 0xe2c3e183b98932)) (q (w 0x194428886fc8717 0x20122c1c4990ad2 0x78c17e46fd9bfa 0x383c692489b8d22) (w 0x1da460286fd109e 0x273c568476986de 0x2d3c233869103c6 0x83c3fb48a98ed6))))) (q (q (q (q (w 0xe9c1d282791b06 0x1da423386851152 0x1a323b4c36f169e 0x382c1d548a9856e) (w 0x226a1d5c189130a 0x4141d284670602 0xe341b78d250f06 0x6241d58547199e)) (q (w 0x27b43ad438d8e9e 0x151c667814f0f32 0x1d6e0f18ad08757 0xcba44dc5f10f05) (w 0xa9c5da826d1512 0x256413c807b1136 0x1a6e34d8008865f 0xe9c34d836f065d))) (q (q (w 0x265c29e8b2106de 0x1441738ce6865f 0x265c1978149174e 0xe343b4836f1642) (w 0x3fc20c42e78a8e 0xc1c16288cf0336 0x2aac5f78741070a 0xb9c667814f0756)) (q (w 0x72c714419b8a8e 0xb9c5d2879885cf 0x251c632414f829e 0x1d0c41d81bb0e56) (w 0x66c0a785430eb2 0x4c44a38d8c85cf 0x66c0a7854305ce 0xcbe0dd873685cf)))) (q (q (q (w 0x382c197819b0ec9 0x334c3b943ab8e9e 0xe9418084188d37 0x27cc2ab474186d2) (w 0x16443548339023a 0x4bc03d80a10e7e 0x67c0d18385058a 0x22cc08a875714ba)) (q (w 0x2664061411d837e 0xb143a081d7055e 0x14c07f8757070a 0x2540d081a302ba) (w 0x335c2d9811d0012 0xeac34d8511037e 0x476173838d0336 0xe1411a8a890e11))) (q (q (w 0x22cc0978b170142 0x2452e819f0346 0x1ebc2d98cd7117a 0xadc3544557918a) (w 0x9ca15bc3850e7e 0x2c5c07f82b7054a 0x6840d1812f00be 0x4742d98557012a)) (q (w 0x66c1d5869b0a22 0x4763a782e7071a 0x1cc43a481bb0ebd 0x66c1d5811d17ce) (w 0xe944068840823b 0x1ee20cdc78b06ba 0x75c42d85c110da 0xade305830d0616))))))) (q (q (q (q (q (q (w 0xda40eb81751675 0xadc1d283a906da 0x4440cf812f0336 0x8146fc419b823a) (w 0x5d409181271c0a 0xda45518111033e 0x34ac08e83a50752 0x1d5c0e1872882eb)) (q (w 0x1d840e18732856f 0x4bc15b82c50df6 0x170440687830c86 0xc3418581d710a2) (w 0x34ac551819b02ea 0x37440b4175823a 0x5d429f811d10fe 0x4745c28e1481bb))) (q (q (w 0x5d441d817501ba 0x3746d7811c81bb 0x76c1418266823b 0x5d60c78c2d0c8e) (w 0xd1c1a182171152 0x119c30c86710d0a 0x1e2c09a8e110efe 0x66e51f81ad0f76)) (q (w 0x119a141c2c519a1 0xb543ad42b79ab6 0x19c4108821702ea 0x1a4415b818b0c32) (w 0x1e0a15bc4670d0a 0x1d5c3b182b71c22 0x1d920cdca3f0336 0x37ca0e0c7370382)))) (q (q (q (w 0x36c16742b78d02 0xb9e199818105c2 0x1b7a1a1c5110c25 0xdc401f4347858a) (w 0x3dc5ca817d02fe 0xfe02a822703ae 0xca21b8cc710f79 0x1e82194c4670d4a)) (q (w 0x11c21c6c885126a 0xd8a1d5c92f0e1e 0xa541cc453f8b56 0x9e42f8455788d2) (w 0x1aa614488808d37 0xd1e1808339068d 0x201236fc4ed13d1 0x1c443c246878d0e))) (q (q (w 0x1840bf46fb8f1e 0x6e43ce405780ae 0xe34442878482ff 0x1cc464b839e871b) (w 0x2f540cc8ac88e1f 0x15e02b8c028333 0x1cfe0be811f0749 0x113a3a0c021150d)) (q (w 0x1e123a4c49f108e 0x12e4423475b8d92 0x38b23b4cc2f0aee 0x1cc43c587bb0512) (w 0x119c2b486850f72 0x1b5e36b884c8513 0x1b5a3bfc9b71455 0x1b5e236864f03c6))))) (q (q (q (q (w 0x4641ad8d390669 0x124a406c00302a6 0x8446e89c31712 0x1f2a249c0090052) (w 0x2fac1cc87c30b56 0x21041d482790be2 0x61a40bc36f06d6 0x47c420825119de)) (q (w 0x205c1d283a714b2 0x114c44b8a930c12 0x46436b83b5016a 0x3fc2498003101a) (w 0x96c58f843f0de6 0x61e3698008816b 0x2205ac0b5022e 0x1d02128c1171752))) (q (q (w 0xc7a249c0090052 0x2dfc0ec884d058a 0x60c01f8339053e 0x30fc5668841076a) (w 0x83c02a8063044e 0x203408c8a7d156e 0x94424980030156 0x119c32a80b50f06)) (q (w 0x7fc67b403f963e 0x1541528b7f0186 0x8c401f82271082 0x2ac438800314fa) (w 0x134c27487f2816b 0x2f7c4208cf68307 0x2d2113c68b054e 0x18c11387d10536)))) (q (q (q (w 0xc055818314fa 0x55428740b589b2 0x21044124183880e 0x1cfc01f836b03ae) (w 0x23d402c80510132 0x60c4388a9308a2 0x33143c5403f89b2 0xe3c0f182ff058a)) (q (w 0x11b432784810cce 0x89c141876a844f 0xfa113c46d0c9e 0xfe001811909b6) (w 0x89c128ca8f0efd 0x60c43880ff1b4e 0x2d43c1806300c2 0x136401f8b1f0232))) (q (q (w 0x4b201fc4d50006 0x4842ee40618bba 0x75a05ac0030232 0x27f40be806f152a) (w 0xc08c8121016a 0x4b4464884080df 0x1354001811900de 0x1e0c48f85f080df)) (q (w 0x9e414c8ce9016b 0x9e444d41218742 0x119c3428780825b 0x2d614f80b48307) (w 0x9e409081d71b6a 0x3dc08f803f0742 0x47e001811900de 0x1a145ac81e30e29)))))) (q (q (q (q (q (w 0x338a090c82908ce 0x4842f881e30332 0x120423386670d0a 0x20a43c1891f01fe) (w 0x46401f8bdf06b6 0x47c0bc89fd0006 0x47c4fe8a8f00de 0x182037c0030232)) (q (w 0xdac4fe81731082 0xe8413c80b480c3 0x1daa05ac30d1b6a 0xc043468419058a) (w 0x4bc1d2882901fe 0x1354037815300c2 0x276208fc0030232 0x47a090c2730532))) (q (q (w 0x1840908783123e 0x1bc02c805f007e 0x1dfc001811909aa 0x13540378061016a) (w 0xfe0018119007e 0x2102030c9fd0749 0xfc18880610d16 0x17ba01fc0030232)) (q (w 0x29a4506406183c6 0x1e0a037c3b1075a 0x4d430c40b583c6 0xe9c1ae87e48233) (w 0x20c5d8411f854e 0x383a090c7a50e62 0x1dd20bcc84f1526 0x2efc3bd88090a52)))) (q (q (q (w 0x1c720ccc76b0eee 0x1c940cc86fd087e 0xa643bb87e703ae 0x9e4153829f054a) (w 0x6663b9876b177e 0x2daa113c2f50cd9 0xa0e1d78531101e 0x124214dc33f1a15)) (q (w 0x20e421585751b46 0xa7e2a389651b62 0x50604481410329 0x19b2188c48b0bd5) (w 0x17ea1c7c295036a 0x306a1d6c57d113e 0x10264ee84050812 0x2432215c455073d))) (q (q (w 0x127c4294493880a 0x29bc0eb44d38766 0x13561178d6f1622 0x333c4e58d6302e1) (w 0xe161c2866489d3 0x1db2114c1d10451 0x5c43a1872b035e 0x1efc6b1873882e3)) (q (w 0x1dec67281b3035e 0x1a845ff87c6835f 0x99a2eecd6b087e 0x21142af808f044e) (w 0xa1c0c146098932 0x1e4454187648307 0x36c43e58c6b0c72 0x107a31cc391190e))))) (q (q (q (q (w 0x36dc22e8a650962 0x1cdc18286390f7a 0x1de40c1807b010a 0x1c4414382d50c12) (w 0x1a8424088230932 0xe443d585dd087e 0x5140258c2c8307 0x60e0c187c6883f)) (q (w 0x279a304c53113dd 0x8cc47c463993d6 0x1a2e4fc89168ccb 0x11640a08c2d0a29) (w 0x120428d84170cce 0xf2c21c46d7963e 0xf2e58f85630a2a 0x17b2103c639040d))) (q (q (w 0x82409345638546 0x82607884ed149a 0x6a43dd873d0e69 0x1d8c3bb8cfd035a) (w 0x234c63685ee8bdb 0x18e658f8499108a 0x1f0237ecb1f1029 0x13cc53447118af2)) (q (w 0x10fe58f843e89e7 0x137238ac0a30339 0x13b440e8c9507b6 0x105e58f841687b7) (w 0x30ba38ec20f0ce1 0x15d2279c87709e6 0x11aa2a1c94b0a86 0x30b4360814100fa)))) (q (q (q (w 0x2c7c28985150cee 0x99e58f826688d7 0x9a2132cb1f04c9 0x2c7c17b4269963e) (w 0x144e58f8c8e85ef 0x65a0c9cb1f0325 0x2c7c0ca4197963e 0xbf658f82fc832b)) (q (w 0xbe21cdcb1f0735 0x2c7c17f42f9963e 0x104e58f841285ff 0x25ca28acb1f110d) (w 0x2c7c20c4677963e 0x119e58f84668833 0x11c2236cb1f08d9 0x2c7c2404471963e))) (q (q (w 0x126658f84988903 0x26d2266cb1f0999 0x2c7c28d46c1963e 0x1c9658f87f48a37) (w 0x159a2b2cb1f0ac9 0x2c7c2b44567963e 0x1cfe58f8c0e8ad3 0x30223a0cb1f17e9)) (q (w 0x2c7c4044743963e 0x178658f85e08eff 0x18322f7cb1f0bdd 0x2c7c671460d963e) (w 0x18de58f86368f03 0x198a32dcb1f0cb5 0x2c7c2654663963e 0x1f9658f8bec8997)))))))) (q (q (q (q (q (q (q (w 0x313a336cb1f0cd9 0x2c7c63e47e7963e 0x1fd658f8ddc8fe7 0x167230acb1f0c29) (w 0x2c7c341459d963e 0x18ce58f86328d07 0x1a522fccb1f0bf1 0x2c7c6db4695963e)) (q (w 0x1a5e58f86969013 0xe22364cb1f0d91 0x2c7c62c4389963e 0x1c1658f8704901b) (w 0x18b2384cb1f0e11 0x2c7c389462d963e 0x203e58f8a0a8e27 0x27c22e2cb1f0b89))) (q (q (w 0x2c7c0b74815963e 0x198658f866082df 0x1afa09ecb1f0279 0x2c7c05346bf963e) (w 0x6e58f801a814f 0x512160cb1f0581 0x2c7c18e4145963e 0x87e58f821e863b)) (q (w 0x5b238bcb1f0e2d 0x2c7c2db416d963e 0x1c6658f87188b6f 0x355221ccb1f0871) (w 0x2c7c41b4817963e 0x18658f8060903b 0x166a1dccb1f0771 0x2c7c29f459b963e)))) (q (q (q (w 0x209658f886a8a7f 0x160a144cb1f0511 0x2c7c28b4583963e 0xeae58f83aa8a2f) (w 0x21321b1cb1f06c5 0x2c7c0ba4829963e 0xca658f832882eb 0x66a3adcb1f0eb5)) (q (w 0x2c7c37d419b963e 0x89e58f82268df7 0xe3a0a0cb1f0281 0x2c7c20f438f963e) (w 0x60e58f8182883f 0x78c233869105f9 0x1f663ec86c8906f 0xfa426c18917c1))) (q (q (w 0x2fa45ae403f800e 0x16f658785bc90b7 0x1a222f4c35d0bd1 0xd741c14689835a) (w 0x18ae0c4862a8707 0x339a331c3130cc5 0x4d4307486b800e 0x1ec04c87e690ff)) (q (w 0x221614a87369103 0x318c55b48878bc2 0x101c00184bd1446 0x78c44040ab8156) (w 0x1a142868a1112a6 0x2b0c651894508ce 0xc34388b71546 0x2640558783000e))))) (q (q (q (q (w 0x3804054805100b6 0x34044c24687880e 0x14be29988330a5e 0x14242ba849f108d) (w 0x26420386870a5e 0x24ea054ce010152 0x101c33a89331066 0x114c50482888a5f)) (q (w 0x264003880b0892 0x1444631849f00b6 0x2a429784070a1a 0x135c05587831c02) (w 0x1dea04cc4070a1e 0x2a63b987530c66 0x203c39981e30ac9 0x214c24086670152))) (q (q (w 0xed422988e5093e 0x275455187d1089a 0x4bc2038c1d08a2 0x2640af805902aa) (w 0xa26055878318c6 0x203c399886d0e51 0x101e3c184810cce 0x192c2c386b50ac9)) (q (w 0x21b43c7885903c6 0x343448587c48a5f 0x14bc3c68761058a 0x1b640ca800d020e) (w 0x11b426686670caa 0x114219848108ce 0x1e0c02c8155025e 0x59463182890156)))) (q (q (q (w 0x21b43b546338132 0xb1c17f46758eea 0x22c0f1852f0d0f 0x1a44454868d0f1a) (w 0x1ad623686d908ce 0x1d8413e82e902e9 0x63c29785f10f1a 0x1b6435a81070212)) (q (w 0x119c23686850caa 0xa2433a86330bda 0x1e0c022843318c6 0x5940aa812f0156) (w 0x22022c09902be 0x257a04cc045182e 0x2ae0d7875109da 0x1ce43d082510ea1))) (q (q (w 0x2b8c0db81b90366 0x2ae3bd80ab0f7e 0x13720bac25115c5 0x274425c8cb115ee) (w 0x5d463285730766 0x1efa0bac0ab0fbe 0x1e8450b81b9184a 0x1d443ef877b02ea)) (q (w 0x293a0bac0ab035e 0x15041f083d5149a 0x15cc680853314d2 0x6a40db87670f7e) (w 0x1d443ef81750e72 0x2ae3bd80ab035e 0x2ee42cb823f15d1 0x214132417587e6)))))) (q (q (q (q (q (w 0x1b6c24c418f850a 0x179466f41af96b6 0x14c44f341b788f6 0x9f61fb8a48847f) (w 0xa1618f804b0641 0x6c43dd8c270e99 0x1ddc7118a0f0372 0xbcc26641b18f3a)) (q (w 0x3dc0be42898b22 0x228c178417d9a5a 0x19b42bc833d0db6 0x20842f0849908da) (w 0x2cd400442e98f82 0x1ffc4b0800885e7 0x5fc3bb43f78da6 0x1e140dc876a82ff))) (q (q (w 0x1dec0dc87a08a5f 0x367c03580088373 0x2d444098d150192 0x20142458561100a) (w 0x117433045618ac2 0xb0616083628bcb 0x17b61528abf1571 0xc7c0d083391695)) (q (w 0x83c33882c5025e 0x8c61188c908c67 0xbe21e9c3d309c9 0xe8c138830103b2) (w 0x246c1928339041e 0x1986162868f0d32 0x15a42ac82430bc1 0x652121ca51082e)))) (q (q (q (w 0x89c12f82f50fb2 0xfb2113c4810cce 0xe6a12fc195011a 0xbd6301830905b6) (w 0xfb66a48b970879 0x15663cb81430f09 0x13340ca846b04bd 0x199c22a845908ba)) (q (w 0x387212fc4810d96 0x158222ac113005e 0x6cc3bc44598552 0xacc6a641b38e9e) (w 0x11ae6be89ac8567 0x6cc0e489ed0e6d 0x1e0a0d9c1bf0eca 0x215c20c41bf9572))) (q (q (w 0x1a320e4c2c50c32 0x6cc3a7441981fe 0x18622b0c7bd0367 0x294c3fe434b8696) (w 0x85c46546039b1a 0x7840ed87910422 0xb44342826504ce 0xabc15581d708ce)) (q (w 0x33c3018d4d04f2 0x20bc166816b00f6 0x33e2d985611092 0x16cc06788bb033d) (w 0x33c2d98b3e819f 0x25542d3878c819f 0x1e3c3c986f30e1a 0x15cc28881c9087e))))) (q (q (q (q (w 0x114c2468483128e 0x14c5a480ff02b6 0x68c097815d00be 0x3064480895d0c06) (w 0x15840678a45012a 0x1ca40dd875680a7 0x1640d180ff0392 0x14c3a7812f0292)) (q (w 0x14c197874e819f 0x139c5e189b882b7 0x169c0f187e68557 0x15cc2bb854112b6) (w 0x1d9423386850556 0x1ec2b0805302b6 0x68402e805100b6 0xac41f14051819e))) (q (q (w 0x1c1c67f84eb14ae 0x1a6a067c47b1032 0x6ec3b2415b80f6 0xcbe3a782cd8e6e) (w 0x85c16143e380a6 0x1954190860f0422 0x75c00581ef08ce 0xd9c1b580090f22)) (q (w 0x10b46dd812f0672 0x251c5e18e3100de 0x2c8412d84e709d6 0xf5445e84dc80df) (w 0x15045348533094e 0x2c8403785730aee 0x14c2b0805107c6 0x16c598886a80a3)))) (q (q (q (w 0x2fec43883a50172 0xf8c541814b06b6 0x144029825b0ac2 0x2ea45908b4480a3) (w 0x1443c182cd00a7 0x92c139406f8e9e 0x2846b186031172 0x1bc55c8c05054a)) (q (w 0x1584028878311fa 0x1de40d3876480a3 0x1be6b180510e9e 0x1de40378d090e9d) (w 0x1460d987bd00a2 0x22037c6410d65 0x1e8c26e8113007e 0x29a41ea83e1149a))) (q (q (w 0x14cc2bb88711b46 0x1cda01fc4ed0ae6 0xfc3b287790352 0x19541c341a780a2) (w 0x2d3445c41a988ce 0x1e0c55c8c05054a 0x33346e841a98352 0x2a3c41e89ab0352)) (q (w 0x12344e8895f0e7a 0x4740d4c4ed0aee 0x14427681a70ae6 0x47602881a7184e) (w 0x1420d3cc2d0d19 0x301c0eb41b384a2 0x142128c0511b6a 0xbfa161c1d7151e))))))) (q (q (q (q (q (q (w 0x4643c5436783b2 0x6b43b241198ebe 0x4643bc836b8366 0x6cc08e82c306b2) (w 0x4663bc82510672 0x14408c830b13fd 0x66e0cd805084a3 0x4d40cd834b15c5)) (q (w 0x9441b5875f0f16 0x2ce43bc811d0366 0x46602881190616 0x7843238c1f034d) (w 0x99c10b821103b6 0x66e233868504ca 0x2c2a0d3c30d13f9 0x36420d9c4ef0226))) (q (q (w 0x386a08cc11d0232 0x2cea08ec3a71636 0x3640eb8a8d061a 0x1643ff800883b7) (w 0xca0f0c6430d8e 0x2e442081d7132e 0x16408881db03c2 0x20fc019c6430d8e)) (q (w 0x21f42a4811c8173 0xcc06e81d106da 0x14408c8cc90172 0x2e60ed80088067) (w 0x444019885115da 0x332432186c700b2 0x2e2019c0510232 0x332401985b319ae)))) (q (q (q (w 0x190c36380590222 0x1e02019c0510232 0x5cc46c40b983c6 0x381405f40dd874a) (w 0xbac093812309de 0x4443638895074a 0x14418581d30232 0x2f7c06e8830817f)) (q (w 0x17c43c181bf11fa 0x1ec08883a904f2 0x226a06ec6430d8e 0x4761d382790532) (w 0x47419c86190f21 0x1ec00488b303ae 0x190c09786c700b2 0xcc05f80dd061a))) (q (q (w 0x1d9206ec0510232 0x47609787910696 0x156c21d83eb1451 0x1d9c35e8cf11a8a) (w 0x1efc22f81c30902 0x16403d87390f5a 0x2b447785b30066 0x1b1c06e80191ace)) (q (w 0x4643218111017e 0x2c9c124403380a2 0xea40d383a682e7 0x1e0c03d85f104f2) (w 0x201a0d3c6c7015a 0x26fc46b884106b2 0x140888643034e 0x4720d3c6c70032))))) (q (q (q (q (w 0x69c3218161029a 0x46405f80dd0066 0x12dc253403380a2 0x26c01981cc80a3) (w 0x67c00c8d67017f 0x13b405f40dd822e 0x6408b80dd1c3a 0x15ca05fc1170346)) (q (w 0x37608b84dd1792 0x13ac51e842f0b41 0xc5444119928e 0x83c6a98574823b) (w 0x464383843104ca 0x251c03d84670d0a 0x1e0a08cc0331a3a 0x1c1c21880ad10f6))) (q (q (w 0x2b43c184eb1266 0x26c68e802501ba 0x1cca0d3c033017e 0x71c396872f0772) (w 0x37408c81a70f3e 0x2bc68e87830e9e 0xcc04d80ad004a 0x6ec3ac409b817e)) (q (w 0x68a056c1310e56 0x1e0a04dc1170136 0xf041f440bf91be 0x1d403983b303ae) (w 0x115440f812a80e7 0x3760898033005e 0xcc06e85771009 0x15dc66740dd8136)))) (q (q (q (w 0x26c01980dd0233 0x26c019811881bb 0x29a40bb81b28233 0x3e403941778ae2) (w 0xbc22a812b024a 0x4640898177100a 0x1ce04d803301ba 0xcc03985771805)) (q (w 0x14bc3c540738136 0x1ec04e812c81bb 0xbc03a80c5019a 0x13b43ef8c03100a) (w 0x1ce039809b0066 0x1d64e58d6302e1 0x26c0198073199e 0x195c2768d4a80e7))) (q (q (w 0x26c0198171100a 0x272a039c07307c2 0x466667809d9ac6 0x26c0198073005e) (w 0x26c0198074805f 0x29a42538d3e80e7 0x1407c85730a66 0x1cc2768113024a)) (q (w 0x36942b9412d805e 0x13b470e8125025a 0xbc00280730226 0xbe019809b1aae) (w 0x1ce25281510a11 0xbc0398b570011 0x1e0a039c0331806 0x25c16c83970336)))))) (q (q (q (q (q (w 0x62c10783c9104a 0x16441be870d031a 0x1e641a082c509f2 0x201406e8c030ee6) (w 0x56c3c1409b8066 0x122c22c80c5019a 0x300c017800900d6 0xcc4028ccf0072)) (q (w 0x44e143879e819b 0x1ec5728dd700c9 0x300c03581130be2 0x5f2032c033100a) (w 0x83c452831f0672 0x5fc0328783012e 0x26c2338655019a 0x2403580dd058a))) (q (q (w 0x333c01c8c03005e 0x14dc2888033100a 0x55403980451422 0xcc601802f0012) (w 0x28443ef8b6080cb 0x19404bc10d01e2 0x300c66780730a76 0x2aa032c033100a)) (q (w 0x4342528151056e 0x1ce0198c03199e 0x2b5404dc1b90f7d 0x194039800902aa) (w 0x1960198c03005e 0x30c10184d90255 0x1f7c1d981d70072 0x220c07b80f906e6)))) (q (q (q (w 0x15c0aa805d0806 0x26c004853d00d6 0x300c667802f00e6 0x15e0328033100a) (w 0x122c13c877f0361 0xe406280c308a6 0x100c65188c30766 0x333c035840b00ba)) (q (w 0x17601988051806 0x952035c53b012d 0x37ec035818105be 0x17400480f1094a) (w 0x20146018ccf005e 0x15c415860b0066 0xbc0198c0300ca 0x176017800880af))) (q (q (w 0x15c02e81551719 0x272c39e865680cb 0x15c032806b8066 0x14cc0a8850a80cb) (w 0x15c03284a500d6 0x14b45a982cc80af 0x1963a785730aee 0x1944a38b7d0011)) (q (w 0x4444b4886f005e 0x1960178849033e 0x172035c02f1091 0x2404098405d90de) (w 0x1caa039c05d0c86 0x190c3a781bb1202 0xcc03987590012 0x38c2039c86f005e))))) (q (q (q (q (w 0x190c2998965085a 0x19424f806b00e6 0x17602e805680cb 0x17447589011a39) (w 0x17602b80650066 0x4440ce80950011 0xcc02e814f1a56 0x15c032886f005e)) (q (w 0x15e01780571092 0x1d74544838b0f3d 0x19c410787830066 0x2ecc0e28057025e) (w 0x34ac0518cb50222 0x186202ec033029e 0x1740d14065871a 0x176019814f0222))) (q (q (w 0x1743cc87010ebd 0x67c01981c5025e 0x176019814f0222 0x68a035c4730899) (w 0x34ac088805d012a 0x27b402ec033029e 0x3254250800880e7 0x3241028040812f)) (q (w 0xbc2a64041818a 0xcc68e8d770137 0x10c202ec05d00e6 0x1d3a039c2790bd6) (w 0x71c39b40ab815a 0x52403882aa815b 0x2c842b8800909da 0x2aa038c02f0a8a)))) (q (q (q (w 0x15dc061c03309da 0x314038894a818b 0x1d3c056879e80e3 0xcc04d81490c86) (w 0x137422283da8137 0x1640b580e701b2 0xcbc08886c7033e 0xbc038809b0186)) (q (w 0x2d4a02cc05d00ae 0xbc23e8489012e 0x1c6276857709da 0x2f0c3cf81bd0ec9) (w 0x1d3c2bb80330aea 0x12846b9407180e2 0xbc5a98009022a 0x120c4a3848908fa))) (q (q (w 0x1c602c805d00e2 0x2545d981fb1825 0x1d8c1438328812f 0x12343cf81bd060e) (w 0xcc60c838d0e9e 0x1e0c24189471b1a 0x17402c8071012e 0x25c4a08c94812f)) (q (w 0x120c2448b53128e 0x25e02c805d005e 0x13ac4a3806d0081 0x2540178d470aee) (w 0x10423e80968083 0x10602e805900e2 0x16602080330139 0x1daa02ecd130c31))))))))) (q (q (q (q (q (q (q (q (w 0xe3402e87570356 0x1646d88d6301da 0x16602080570066 0x2e0a02ec2bb0f95) (w 0xbc0868a4d0412 0x257c248406d89da 0x14426e407189da 0x13b403883d507c2)) (q (w 0x18641ca882480a3 0x1ca40a1805101fe 0x368c02b858f036a 0x1640b8865700da) (w 0x1043bc80330082 0xf5420c84dc80a3 0x2de44af8491094e 0x1db42ac872b0106))) (q (q (w 0x368c276805700a2 0x33840b8865700da 0x146019804100b2 0x14402bc0331aad) (w 0x1046ab40518082 0x13cc32b40598066 0x14402c847d02e2 0x2012028c0410066)) (q (w 0x16601981711a8e 0x1e0a038c0510aed 0x4bc3384095814a 0x1040388d56812f) (w 0x13b46ab40718066 0x464020803300e2 0x144020803300b2 0x14615487828083)))) (q (q (q (w 0x35e202cc27900c1 0x27442b98071878a 0xe4020802f1182 0x4340798e1d024e) (w 0x15c276802f0012 0x4341f28b528073 0x15cc2bb830f0012 0x15c276802f0066)) (q (w 0x32c45a940398072 0x15cc2bb8009021a 0x13b401c8037005e 0x1b42bb403980ae) (w 0x13b401c86570012 0x1d402b802f0066 0x1d201cc0570066 0x1b601980570236))) (q (q (w 0x1d3a03acd6300ad 0x26e02b806d1a8e 0x36a41f582330b4d 0x4dc365880309fa) (w 0x1e5449987970902 0x144404d847d0912 0x36c43ac87a10082 0x1d3c03a876d0072)) (q (w 0x3104019805700da 0x1d602b806d0e9e 0x1e6c400867d17a1 0x83c11682330f06) (w 0x32840038ce11412 0xa7c3d081530eda 0x1b43a780750cae 0xcc020803900ae))))) (q (q (q (q (w 0x13b403a865710ee 0x15c019806d0e9e 0x13b44e8865680db 0x15c01984e909e6) (w 0x372c3bc407580da 0x20043c1409b80da 0x28245358685041e 0x54c6d18d6308ce)) (q (w 0x10401984e90136 0x1b401c800700ae 0x10459f803380ea 0xf440d0402f805e) (w 0xcc459802f02ba 0x15e42ce402f8082 0xe618382fc8067 0x4e143801308cd))) (q (q (w 0x298a020c4950bf1 0x344417f4057811a 0x119c209869100f6 0x3c008856480db) (w 0x12c026859c8023 0x26e112878280eb 0x1d7a04ec3410df9 0x13543c140ad8a7a)) (q (w 0x31614c82288187 0x1eba066cb430f05 0xe4c12940d98fba 0x3b619c887881bb) (w 0x95a078c7e50e51 0x3ce004822d02ca 0x248a07bc29d15e5 0x10fc350882101ba)))) (q (q (q (w 0xc4207cc4710d26 0x2214289410d8552 0x9a466382668227 0x15a421a84fc8233) (w 0x1b5c61683ca824b 0x120433381410f86 0x199c0ca84cd024a 0x83c30741258902)) (q (w 0x1f2c1a0891a824f 0x261c3de412d8f3e 0xa4461686468263 0x18ec19e833b008e) (w 0x164425987f50712 0x5260a187c7058a 0xecc4dd84bb1549 0x53e29c897d1a36))) (q (q (w 0x1cdc0eb8ca70e25 0xbea0a8c7ab0f7a 0x2b9c1104153985a 0x22404687f282ab) (w 0x1fd4209828d0522 0x1d94162829a82b7 0xa241bf416b8f22 0x10fc3508135067e)) (q (w 0x5de084819682e3 0x15e20980570999 0x15c08481070c95 0x5f618d82fe80af) (w 0x1eac3e3808f0025 0x5fe0b887648027 0x1eba02ec05d0f8d 0xcfc43f41818e12)))))) (q (q (q (q (q (w 0x59c17683748317 0x25f4247848b0a06 0x38bc2dc8c5b029e 0xa8c154815082cf) (w 0x93c200818902ce 0x16841038a330462 0x17f438c41518b72 0x1e440a8853d11f6)) (q (w 0x54647c8207041e 0x59e233865502d5 0x120436581430249 0x1e443d587bd0f6a) (w 0x1aac64d842a824b 0x6361a681cf0c9a 0x12540cbcd7f0bf5 0x66e23688a307ea))) (q (q (w 0xb140cd853d02cd 0x54409285390f22 0xebc2208942824b 0x144424a8dc509ba) (w 0x64c4d484ff01fe 0xc9434c86670d96 0xfac47c820f0286 0x204450985b90982)) (q (w 0x10143c887b5058a 0x134a0a8c1251022 0x32620b3c3eb1486 0x342ce8597027a) (w 0xf4a0cdc63b0712 0x146c254857d18a2 0x114422988e5076a 0x66c1f583f9089a)))) (q (q (q (w 0x1ec00686d90dc6 0x15e42368dc90c1a 0x1f0c0a183890c76 0x182c2e881890f6a) (w 0x1ef43c88151024a 0x4d42aa850c8337 0x259c364419d825e 0x16a40b582f10a7a)) (q (w 0x59c2ce8597042a 0x1b6445186550dc6 0x15e423684671b92 0x174430581890f86) (w 0x5443c8819b0a72 0x5243d54125824a 0x1fec11041498f6a 0x192431e867b063a))) (q (q (w 0x18640838047067a 0x50c1c4800d0ce2 0x6243da87c70fae 0x199c21f86a108ce) (w 0x164c09287bd0902 0x2240ca41518f22 0xcec3238c2d183e 0xa3414881090d92)) (q (w 0x4c3fa815b01ba 0x199c3e387910f56 0x4e23386550902 0x10142d3819d0e39) (w 0x4942c987910026 0x5243c8401382a2 0xa3c3f94149824a 0x19c410a821d0126))))) (q (q (q (q (w 0xe24084810710da 0x1ed43e187d70286 0x199c21f86a10312 0x52421987910902) (w 0x1b32049c7bd0026 0x9f420a852b00ae 0x15e453284b102e2 0x1f0c3e387ab1012)) (q (w 0x182c3c8843f0da2 0x4c0c48dc90dc6 0x15e04984f5024a 0x125428383fd1241) (w 0x14f42fb85fb0bfa 0x1f0c0b58579058a 0x119c32a846d1146 0x49400980570f22))) (q (q (w 0x299a009c7bd0126 0xc0c1be855f083e 0x248c41082c501f2 0x1eac21f86a10f96) (w 0x15e2c980130f22 0x1ed46388143014d 0x96c07c40938f96 0x1f2c1a08093128a)) (q (w 0x4c3de85930f22 0x4c3e5405780ae 0x8542d885988127 0xafc0ee8638814f) (w 0x32c2ef813f0276 0x32e3e1878303d6 0x4fc3238153052d 0x32c12d812d0606)))) (q (q (q (w 0x195437181f5014e 0x372441086c90cce 0x1f0c240857908ce 0x1e4404983410ba2) (w 0x24e0c4801300ae 0x1c5c2d589910a3d 0x1bcc3e187c7125e 0x248c0fa843f0e1a)) (q (w 0x1a843e583411042 0x4c3c88093087e 0x1d92009c7bd00ae 0x83c260818b1b16) (w 0x167202bc8f91b12 0x30f418a859918ce 0xcf432686ef0e06 0x24e23688a30676))) (q (q (w 0x4bc0a186810f69 0x125416482bf0cf2 0x11b445185670bee 0x8541228598824b) (w 0x2c345e98c48825b 0x4b432680cb0dc2 0x178413c812505b2 0x15e42e881f30126)) (q (w 0x15c23686d90f86 0x6ba0a4c7910f96 0x19b404981f703e2 0x524049c5790d92) (w 0x15c3e18dc90dc6 0x1e4400981890ba2 0x114c4a640578f96 0x188c2d485bf0732))))))) (q (q (q (q (q (q (w 0xcfc1c987650a8e 0x3720a4c7910672 0x1e440a485e11916 0x119c32a843f0de6) (w 0x358c3b241498b26 0x5241c7867f0e6e 0x52621f86a10f22 0x167400680490c91)) (q (w 0xc5c18a84cd032a 0x73c3818c3d0592 0x199c19d833d0c9a 0x12623688a30902) (w 0x13ec1f5819d0f69 0x17cc25a867912ee 0x1d3c61e82f50592 0x1cdc3f78db10e06))) (q (q (w 0x1784092829505b2 0x1a843e581f30092 0x1b6424086cb087e 0x4962bc846d1146) (w 0x1b2433682910091 0x5243e18579024a 0x15c3e38dc90dc6 0x4c0c487910f96)) (q (w 0x192403e81948093 0xbec0818101090e 0x15e0e78647052e 0x14e429885c307e9) (w 0x34164815480fb 0xa6c12e823b008e 0x199c0c589831aba 0x40623386550902)))) (q (q (q (w 0x35644a4889106e9 0x15a081c283047e 0x50c64f83230476 0x119c32a84810cce) (w 0x248c41081f50682 0x49621f86a10a0a 0x1cdc382828b00ad 0x4943da853318ba)) (q (w 0x1d946d1874f0a0a 0x208449181f50202 0x10fc35085d10f22 0x4c02484810cce) (w 0xc2402b41018b26 0x368c0bf405783ea 0x32c12d80570e9e 0x199c35086e3025a))) (q (q (w 0x13e42bc8dc90d92 0x1f0c1a088210902 0x12400981890f22 0x3e2009c1010ba2) (w 0x1e4463580578b26 0x176c2be40cb8f8e 0x10542ff86b10b0e 0x15e41d586150e2e)) (q (w 0x7d406587c30b56 0x1b2432886db0dce 0x1f1c1a08bf31042 0x1e7c02480130f22) (w 0xde41e782468027 0x23942274049873e 0x1a04690875e8197 0x2b629880ac8203))))) (q (q (q (q (w 0x49623988730765 0x30e20a4cdb1190d 0x4343c141519076 0x1f1c2f287bc821b) (w 0x56e22986ec82a7 0x27520b3c3510bc1 0x5ae23d83d90daa 0x5c627e8acb0739)) (q (w 0x1ea2009c02f0025 0x5fe5cb8dd304be 0x1e1a0c5c29105ed 0xc140c5419b9c06) (w 0x23604681768317 0x14320bbc5110a11 0x4b4178419d93b6 0x1f12096c5790126))) (q (q (w 0x4b417440f981f2 0x2484510861c825b 0x17dc2fd85fd092a 0x18ac0978b8c834f) (w 0x92c5ae41ab899a 0x5e60bc884c835f 0x17e20d8c0a507ad 0x78c56b41b38bfa)) (q (w 0x193c10c82c510da 0x6d6233868508da 0x1f0a0dcc53d1431 0x5da0ddc783036a) (w 0x16244654177892a 0x17dc1d680d305b6 0x228c36c83210bf6 0x3fc233865508da)))) (q (q (q (w 0x17dc257849c837b 0x1b140dfc5790bf6 0x228c0e1c10914c6 0xb1409d814308da) (w 0x16bc10a8362838b 0x19242bc85f71802 0x104c5ed82ff001e 0x11b4451864f038a)) (q (w 0x1f1c162813b027e 0x1b0c0df400f8f86 0xb14338821d0002 0x623688a309ea) (w 0x6f426f8371082d 0x19c42bc823d043a 0x13340848619058a 0x5fa0dec7bd0f86))) (q (q (w 0x145c1f58453089a 0x6f43e487b3130e 0x41c084807b0002 0x1f0c00784cd032a) (w 0x120436586670f7a 0x109442785ca8003 0x3e29e81b90a1a 0x15a4532841b002d)) (q (w 0xf1c1f585110b2e 0x12bc552850f0a16 0x15e42fd85f7092a 0x1b6421f86d1058a) (w 0x11c4371846d1146 0x3c56e4017825e 0x1ed40978189002e 0x1bfc61e400f8286)))))) (q (q (q (q (q (w 0x8742fb8c2d05b6 0x186416286710af2 0x3c266846d1146 0x1ef43e180010c16) (w 0x6ca000c02f0376 0x1f2a007c621092a 0x1a5c28887190c22 0x1954162820f063e)) (q (w 0x10140628bb708ce 0x1ed4000812f033a 0x2a8431040178286 0xdbc29e8d211526) (w 0x4bc08287650e9e 0xda42c1417f826a 0x9d41528855124a 0x1ec18081d91732))) (q (q (w 0x5fc2098bdb05fe 0xb14097846d0c9e 0x5fe00080170f8e 0x2f6c0eb830d0b75) (w 0x160c28883011afa 0x301439784691b56 0x5fc6e9884d06de 0x10fc3688143018a)) (q (w 0x400b846d0c9e 0xc040ef8ad0802f 0xd241d08c1f0c8e 0xc7c152808d0672) (w 0x83c09087a5068a 0x6745db83eb080a 0xb143dd812f0f7e 0x4041b7800e8243)))) (q (q (q (w 0x3141628121015a 0x199c09a875f025e 0x11b432784810d7a 0x5c06c84670caa) (w 0x8f40aa400f8002 0x18643388107008e 0x5e3338195001a 0x96c2c98481099a)) (q (w 0xbfa007c00f0002 0x1040a940ad83c6 0x7d446582d90f56 0x194c2f88ad10422) (w 0x4fc09d819103c6 0x44a280ad0212 0x1e0c236864f058a 0x5143d54041801e))) (q (q (w 0x1e0c00089450082 0xdbc6824041801e 0xc042f882790742 0x2b5c5688191041e) (w 0x1e0c42681e305fe 0x119c342846d0c9e 0xfec1aa40d9858a 0x1f1c3da84630d12)) (q (w 0x2b4434e86b705aa 0x98412e863d0c8a 0x41c08480870422 0x13340ca86190ce2) (w 0xe4402080d9028a 0x10fc3c180010b26 0x193c24086cb0cce 0x63de800f08da))))) (q (q (q (q (w 0x3e0f1817d0ca5 0x70a000c02f0001 0x10609d8143058a 0x1040368ca905fd) (w 0xa9c236864f1146 0x10600087c3058a 0x1ec139820f0965 0x1043308667032a)) (q (w 0x10600082a7058a 0x1a7a080c1790b75 0x1e0a052c47f014a 0x1063e18041036a) (w 0x9c45cf83430a19 0x4861808ad103b2 0x83c1398d9704e1 0x4844348339063e))) (q (q (w 0x148c0a788e7091e 0x40416282a713f6 0x4bc02080010312 0x193c21f86d10286) (w 0x406233865508da 0x193c2098ba305fd 0xc044ff412188da 0xa9c60283390dd6)) (q (w 0xa9c16281210202 0x1982080c4670002 0x1042c98385002e 0x40400082a704b6) (w 0x12ac2568416802f 0x73c16c85f9093a 0x17c4568821103ea 0x192436281e30ca6)))) (q (q (q (w 0xb14084819114c6 0x193c09d813f0286 0x2b43c1404188da 0x1e0c236864f0082) (w 0x18fc1d14041858a 0x6541308ad10602 0x199c3278339101e 0x120423686710c32)) (q (w 0x5c02080010f06 0x63c8802f0f7a 0x424083806f0775 0x8ec3248a76802f) (w 0x64432985f10096 0x1572020c1070212 0x12e0448195009a 0x1363c180410289))) (q (q (w 0x2d24037c3c3098d 0x24a4597876909ba 0x13cc61781a909da 0x407f89e91072) (w 0x2e6443884ca8113 0x1334209812f00f6 0x120433380010112 0x2a441858a5e815b)) (q (w 0x3fc5ef80c503ae 0x13400089e909da 0xb940eb404d8b26 0xa9460280c514ea) (w 0x1e0c39485ed1572 0x104c2af87e500f6 0x199c0568787009a 0x269c4ee404d8902)))))))) (q (q (q (q (q (q (q (w 0x24e420285a1106a 0x1bc26e41018002 0x15cc3b48475108e 0x27a40d884ed0aee) (w 0x2132037c0ff0002 0x1bc266800110e2 0x203c39b41018202 0x27a406c84ed13a2)) (q (w 0x25143c1804d0002 0x133408084810cce 0x134080894501b2 0xf5457f85c68203) (w 0x257c5bc849107c2 0x1cf4276803f0aee 0x3fc000818913d2 0x31470985ce8243))) (q (q (w 0x27a4276895f17be 0x4d66d881a8818b 0x3640a28c0b184e 0x6244f480c50f06) (w 0x199c090804d0002 0xc7a062c1010902 0x76413b820f13c2 0xb145ed82ff0602)) (q (w 0x119c32a846d0c9e 0x1e0c06cc41300f6 0x213209dc0010356 0x4fe26686631ac6) (w 0x404062813b0002 0x27ec18c40c5809a 0x1e0a080c001018a 0x2c64420413b90d2)))) (q (q (q (w 0x15dc59781b707ca 0x27a46d18d0309da 0x81c000813f01fe 0x13406280ad0202) (w 0x4bc03b404d805e 0x1bc23784c3099a 0x15cc42380450362 0x1de00085330aea)) (q (w 0x4843f28d630e51 0x120433380770f0e 0x16bc46d40778002 0x7cc1da81cf08a2) (w 0x1fc3248e2b1052 0xc041698ab90e52 0x1ec46f81d905fa 0x133420980d50266))) (q (q (w 0x1a44022806f00da 0x1b8c23686d908ce 0x1fe026878d08e2 0xa942f68d7510b5) (w 0x1f94209872900f6 0x1d5c03f87870242 0x1204333878f00ee 0xb140364077809a)) (q (w 0x1dc022804d00de 0x1dc09080d880db 0x2036c02f00da 0x1ec1eb406f90e2) (w 0x22400084130036 0xbc036878300de 0x409081aa8037 0xbc00d806d0f06))))) (q (q (q (q (w 0x1b600080cf0037 0x400d85330e0d 0x1fe1538d4c80ef 0x1fc3c189e90c55) (w 0x1b400d849707ba 0xaca036c0770002 0x1dc036898507ba 0x40c4801b092e)) (q (w 0x213404484cc8037 0x1b6017806f0036 0x27a2037cd630001 0xfe0008189007e) (w 0x64c33180f10bcd 0x6c0c4806f007e 0xbc240866700da 0x133409a89e8807f))) (q (q (w 0x6c01f884d0002 0x15444288e1280df 0x15dc4af8bdf16f2 0x27a436f84070ae6) (w 0x1b40268001099a 0x1bc00d803f109a 0x1fc4000404d805e 0x7c26e406d809a)) (q (w 0x2cbc25c8cb1098e 0x27a42b9882718c2 0x213426680ff0dbe 0x400d804d007e) (w 0x1de4000c02f00da 0x7e28885688037 0x2cc4b082f31229 0x271c1d2403f9036)))) (q (q (q (w 0x30ec0978339033e 0x2222026c2c510da 0xc55b406d8d72 0x2cc4b0806d007e) (w 0x3b40cf40039036 0xbfc18080ff074a 0x78c036c2c515a2 0x1be3c884670d22)) (q (w 0x6c00180778f06 0x385c02f803e8007 0x21bc5a2405f9036 0x1e4403680b50a46) (w 0x1fe00d84670d22 0x67a044c5110d2d 0x2c8408a8607012e 0x2a2410780090d2e))) (q (q (w 0x8d2056c6b911aa 0x2a2205ac17303aa 0x2b405ac0b50d46 0x2b6001807f0036) (w 0x2a240cf820f012d 0x78c3c186b9117a 0x1e2c233869100da 0x1fc001801b015a)) (q (w 0xe9c1a38790812f 0x195434882a70752 0x25c00d80b508ce 0x2203fc00300fe) (w 0x27b458a409795da 0x2b631287b50c2e 0x2d63c1803b1689 0x19543488791009a)))))) (q (q (q (q (q (w 0x1fc3e1877908ce 0x1fc3bc80e30002 0xfc2062c0010006 0x1ec13c83ed0af6) (w 0x11740ec88df16ba 0x10fc37984810d7a 0x4bc0e440cf8f8e 0x33c4d987e901fe)) (q (w 0x1b43c188510f56 0x19543488791009a 0x43e1877908ce 0x31603f8003018a) (w 0x1a445a2804d0f05 0x21b2067c4670caa 0x3fc3c1807b001e 0x57c4d9803b0342))) (q (q (w 0x1a444378791019e 0x43e1877908ce 0x43bc80c5015a 0x1fc00184811046) (w 0x2af41d440038f7a 0x6bc1d3400f854e 0x1e0c0ec82a7001e 0x6c3c8804d00da)) (q (w 0x119c32a86910f86 0x25a001c00300fe 0x4e43b1400f8d72 0x29940cd8b970f92) (w 0x208c3658b290ad2 0x1c3423386550902 0x2b1c363403b887e 0x2cc249404d8c86)))) (q (q (q (w 0x56c37b407f928a 0x208c1bc851b0a22 0x2f5c2ce40978902 0x11b445185fb092a) (w 0x1f2c2938612815b 0x4440ed40c58eca 0x3324482804d0c86 0x1362e0801b186e)) (q (w 0x11aa067c98d1a6d 0x2a2206ac9970a8e 0x19c407f820f1366 0x34ec3c88d7b0392) (w 0x6c02680d5019e 0x17c03b404d8006 0x1eaa03bc01b0c12 0x18cc6e1807b02da))) (q (q (w 0x1954348879100da 0x150c229860908ce 0x1bc3c1801b00ee 0xe001804d0036) (w 0x1360f1806d0f21 0x1e443e584f70f69 0x1b2c00d80530eca 0x1c3423386550902)) (q (w 0x1343c14053887e 0x119c348801b00a6 0x21bc03780b48037 0x1e0a000c0010ef2) (w 0x400d404d854a 0x2f0c53d40018006 0xd42e340038e0e 0x8bc3c1401b821e))))) (q (q (q (q (w 0x1b6058878280a7 0x1e0a037c2710f05 0xa9c3c140778546 0x2d612d82368163) (w 0x1e0a067c22d0f05 0x96c05d40a18142 0x2ce05987828177 0x1e0a06ac26d0f05)) (q (w 0x9ac3c140d98542 0x10e12d804281c7 0x1c7a076c9110f05 0x2a5c3c140f184b6) (w 0x48653587828203 0x1e0a099caed0f05 0x2c4c3c1413584de 0x4fe5ba87828273))) (q (q (w 0x1e0a0a1c8670f05 0x2ecc3c1415396aa 0x56e0f4878282ab 0x1e0a0afcbd90f05) (w 0x96c519416d96ee 0x5e6291878282e7 0x1e0a0bec25b118d 0x29e43c1417f9536)) (q (w 0x64e2de87828323 0x1c6a0cdcb470f05 0x37bc3c1419d84b6 0x6ae6dc87828353) (w 0x1e0a0d7cc0d0f05 0xe0c3c141b18d06 0x6d66a187828367 0x1e0a0dbcdf10f05)))) (q (q (q (w 0x22c43c141b98d5e 0x6f63e987828377 0x1e0a0dfc93d0f05 0x29d43c141c39bd2) (w 0x71e70b8782838b 0x1e0a0e4c41d0f05 0x14a43c141cd897a 0x74616b8782839f)) (q (w 0x1e0a0edc65d0f05 0x96c6dd41dd9826 0x7a612d85e883c3 0x1e0a0f5c5e30f05) (w 0x95c3c141f1856a 0xf601e878283e7 0x1e0a013c0270f05 0x96c43a41f58d3e))) (q (q (w 0x80e6a7878283f7 0x1e0a07bc0f70f05 0x23f43c142058d72 0x47e08f87828413) (w 0x1e0a0ccc1990f05 0x96c3e642118ac6 0x7b60f68782842b 0x1e0a079c0f30f05)) (q (w 0x2943c1421787ee 0x3e0078782814b 0x1e0a10ccaf90f05 0x17c3c1403f807e) (w 0x17c022803e80bf 0x240456c8008807f 0xbc000405f95de 0x400987788003))))))) (q (q (w 0x76413c8c76843b 0x119c3488ad10cda 0x88410b88e28443 0x16a42ab42258166) (w 0x83c32c85a30122 0xbfc406800d008e 0x1fec0f185f10fee 0xb142198225050e)) (q (w 0x1a1427c86f30d42 0x1d9401784670d22 0x1ef43da87c70182 0x4c03f87910f3e) (w 0x3fc21d0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581242),(1,16175079581),(7,1058433333875327022),(8,7180771335),(9,12886425631),(11,2878016373706604077066),(13,534854177456031129846848569479),(15,121502545084448),(17,777497073694125312279914463259),(19,113812004225070),(23,33),(25,7181254698),(28,1396151621163098134),(29,41875550185333850068399038789860319264),(30,12550529070),(31,1053956124741722158),(32,3910970978245416280087),(33,4239536165119956175670735270895663),(34,14698537099),(36,63145469517484062153582065170546065440),(37,827030388608137522873677111307),(38,106114751537198),(40,132503030603822),(41,129205167022126),(43,8670532700334998274080),(44,11878653994),(46,1135039063197696065),(47,120407194804369),(48,3221610538),(50,9298023806543119999002),(51,5760432126539666074735619711574022),(52,15772262570),(53,954876934013198478),(54,113809051148334),(55,96768433111086),(56,66801121454999589233016966),(57,8707800057076181770287),(58,58830448975883),(59,132503030800430),(62,9335137997465191145678),(63,9335133494415252381882),(68,1080985420429008928),(70,1288072926284996615),(73,896306069275575965940537819168),(74,113809185431598),(75,623992812456807693926334660640),(76,1058466873409659014),(77,102815948431406),(78,562985691508899865),(80,87420906364974),(82,1085481321462112302),(83,13356005718149585920045),(84,76170591488721168286089246),(85,864776900563828769),(86,8080367517457847828522),(88,132504104607790),(89,113810124955694),(90,1053936882281431087),(92,91282754799957861403934767),(93,7600770205733803311151),(95,8633913987295756763182),(97,1058448727105191982),(98,106394770212927811797917728),(101,1085484072321990798),(102,129206173786158),(103,102815813951534),(106,97318255845422),(107,65289816507438526236926088),(108,97318121644078),(110,94904587842258431837085742),(113,97318256042030),(118,93469830922286),(119,1139531115805499549),(120,1053958323831988271),(121,986391132530327598),(122,7969952807728494829704),(123,132503701921838),(124,76170960189365432665620512),(128,114363101962286),(129,626470506330017345475790192796),(134,1085497266796634158),(137,11806564787647223922720),(140,747788327911460495553596801038),(142,1058465773025312903),(143,1085496166010282030),(144,102814673100846),(146,954876934147416206),(147,94012271190042),(150,503678057871495113421934055021635367821344),(152,12766155774049124958234),(153,87421443170350),(154,765704855117422638),(156,8670951612624504176686),(157,1085473625686343726),(158,409868250168680467),(159,1013423729169014830),(160,10551947481160811274251),(161,932332544376094766),(162,355810211233259546),(164,1139534413668950073),(167,9335137998014543954074),(168,9335065929974676054216),(169,96767157788718),(170,87421241925678),(173,792726452680319022),(175,8080516174183534911534),(179,562985690770808864),(180,981871590655615111),(181,9298244509317771944078),(182,72543260834744846892785710),(183,62129386946608),(184,7708172374925484602595248007774234),(185,1139543212647989295),(186,60149737269758787654810196241998233606),(187,986399379404070995),(188,129207314243630),(189,66800826230520022209536136),(190,8633918497493259206703),(191,128104917188654),(192,70730425570698803507068954),(193,1080977164629041184),(195,932332544577388678),(197,1441214007527940128),(198,479133691218048271657400916156215307010077),(199,11142189240628413808657),(200,1058449279075696686),(201,1058448728380358702),(202,1288047087694594062),(203,203425355284530),(204,67706967138855685026332702),(205,1085496715766095918),(206,8633923006042299793455),(211,916152102484763147375018262578),(212,129758144192558),(213,1139543212647997486),(215,76171219020335034714685486),(216,96722736381093845670412320),(217,76473413397078220318531630),(218,1085460428459401262),(219,8080525187430506258478),(220,5132043903511762050327267536650286),(221,986402131606036526),(222,932341891231440942),(223,120410416078894),(224,85771571175457),(225,132503232192558),(226,792726452881645614),(227,8634058125025700208686),(228,1085454931639541806),(230,113812003971118),(231,1135039063264813102),(232,623992811276126010016428933166),(237,932341891030114350),(238,87421510361134),(240,8855306453472962019375),(242,203417436643410),(244,76473450475217251531636783),(245,1085497817961938990),(246,70729023406444837541560366),(248,129205166882862),(249,102815746965550),(250,8892267506061762740270),(253,76473192036149335736811567),(254,596758736424455115552935502029),(257,842267148361449518),(258,129203287711790),(259,1139543212648251598),(260,12550660142),(264,1085495067505139758),(266,8855446040868395819055),(267,932332544577445934),(268,936862535235280942),(270,1523870),(271,145657137931017299319758459804868308779018),(272,5239168083348643233824),(275,56523849400629572921450519),(284,16980517089),(289,240188175313561872955598938138),(292,106115490021547),(295,16980517037),(300,586846450401634976841080094856),(305,118761350283287),(306,1360113478899417102),(307,1360113478899384334),(308,1360112928808026126),(318,13355924648407215857675),(322,1414163272303001611),(327,1441187617638187025),(342,9335119974817928274067),(352,4575274454475914690598),(371,990895284665163930),(376,916183832507333900055154729004),(380,170428060811302),(382,170428060712982),(383,170427658059798),(399,1414163272303001642),(433,7248633898),(435,170435509895190),(440,138553499271261),(443,65893541569970098078474267),(446,562985691509047338),(448,11806564761258609205280),(454,1135012671697158205),(460,1657386792527724592),(461,1441187618913452064),(462,1711436585126035516),(463,1585320401323032608),(479,1085481323139809415),(492,9298244509316563935374),(495,132506990485680),(511,1058469622054510795),(516,9298240006267497734279),(521,17594266599438),(522,1630361895557636173),(532,16175046861),(536,1080969473349263407),(540,481935193277063238),(541,1504246261309063182),(542,1504246261309030414),(543,413),(555,1837530776011939919),(557,1085491220020060364),(563,432),(566,420),(568,416),(569,116562259992721),(572,3547423),(576,428),(578,9335137998014476845201),(581,132505379938449),(585,1139539913039536270),(587,132506252435609),(588,424),(593,1053947873706115131),(614,17594266632214),(625,1837521980254421017),(626,400866551425204248),(636,3383355),(639,1558295504352788506),(640,856730678146176996341057290266),(642,11806208973589042167833),(650,562985690770702365),(651,563003285842821152),(653,53332220182560),(666,9335137989217175961781),(668,139104395944141),(671,68727060914218),(673,16980386000),(677,139103053611165),(679,1139540462124204220),(690,7181221926),(692,53332488618016),(693,12987016787981637378080),(694,106115490013330),(705,626455997486003321131781193760),(717,62266763696777452650233873),(718,58830449360938),(729,10671497351),(730,37480722275694266527842348),(731,864774695365640216),(738,15052980063343929983001),(740,1080994218401956027),(745,13208922704648939765807),(750,8855301882247194730528),(751,481918149437308975),(752,35738154827808),(759,26391433527334),(760,3221610510),(769,16980385937),(772,16980386011),(777,12987435648586110173216),(780,4027015194),(786,106394770266998495117058080),(788,129203287834763),(790,37783101264017565820608544),(791,292764765259038737),(792,14161445043),(794,1085473625619013777),(795,508960090113040416),(801,10671571097),(805,224851335921670),(806,224853617901608),(807,3449143),(809,3154460686),(810,3547451),(813,1441235448004739104),(815,3514653),(818,1139543212647997579),(819,3514655),(820,8855148785699662454826),(821,216057524879400),(822,35737886392352),(823,220455571390504),(824,3959767066),(825,164380478373928),(827,11806479192865420607517),(832,1139534415481421978),(834,3547439),(835,170426852622355),(837,9335043409777113260203),(840,3547447),(842,65894057930196371574030368),(843,1080977166776893472),(850,3547457),(851,886456349665575017098789642282),(852,62125561339921),(854,16443400371),(861,3481935),(862,3514703),(863,4612194978516896579613),(864,10551893412126692425745),(867,10671562894),(868,35738154893344),(869,3514715),(871,11806479192865622130736),(874,9298244509316631060680),(876,3449191),(877,3481959),(881,3416427),(882,13577312604387052888081),(883,3481963),(884,13356005721448725045327),(888,9298244509316631068872),(890,139104060145844),(891,1135030266030686301),(892,139104060407989),(893,72542633564303475236790304),(894,35738154696729),(896,35738087563290),(898,292759816450072593),(899,16175079644),(901,132505983885488),(903,871585958248666644077842006032),(904,131957099724899),(906,932332544376094865),(913,5756032738067560767504),(914,563012083009781840),(915,6936818032266620067982),(925,1008889883777048600),(926,123709756219537),(927,747805852612901954708832616486),(928,6125438744705404038538038238920710),(929,4612194984014454849553),(931,981890282084319289),(932,8302021237500062253198),(938,8892344070006086434985),(941,7084387426824400338976),(958,12322934001327489499206),(999,14832836817),(1002,123159932805149),(1005,113810125045895),(1008,109415830383387161211174954),(1009,57493532858407334707833202927762669594),(1013,3099395317540793450536),(1014,7342856270845887787157877800394848),(1019,166029477404714),(1020,13892837511),(1021,11806425149669892284448),(1025,4612167953620597448730),(1026,1008911880251637793),(1028,1080987069696376864),(1031,10551749296938616569873),(1032,139104396075210),(1034,1441257444076167228),(1035,10551893430268634284049),(1038,83567246180384),(1040,562985691509030944),(1041,3514721),(1046,927828394523099279),(1049,1013431426891784399),(1051,3758481430),(1052,139103322103961),(1053,139103322218696),(1056,106115288629401),(1057,1139531116141191322),(1058,3481903),(1061,1053955569750753322),(1068,13208922701350404833327),(1070,87421711753363),(1071,14759061659006066393138),(1072,1139516821147631770),(1073,932332543839166598),(1074,102815008776326),(1086,139104395731117),(1091,648580473110888480),(1093,9297870661063897899023),(1094,128653464461342),(1095,128657893646432),(1097,132505715417264),(1099,1080987070167130256),(1100,8634058125577939419334),(1102,114363102224523),(1104,103366643843242),(1105,3449203),(1107,9298244509318241452204),(1109,114363101986951),(1110,8634062630277010899082),(1113,12550660243),(1114,113813010628743),(1118,10671546506),(1120,102816753819802),(1125,1918659564040838266886),(1126,32340684347767820887670790),(1128,8634062628074497925258),(1136,990912328639144083),(1137,10201079865),(1138,132505379938511),(1142,196819158614063),(1144,15771852939),(1147,986399379740115086),(1148,139104396075178),(1151,94018915745931),(1153,120410080764051),(1155,945868085222645907),(1156,10268893322),(1163,139104060408020),(1167,927828394320977935),(1168,9335151511563212128460),(1170,1080987069696835665),(1173,1085491220020134095),(1175,14020088508102268911676),(1176,111225787599529898595065903),(1177,123709890977992),(1179,119860794843279),(1183,1080969475833340048),(1185,132506990543048),(1187,15101272268),(1191,128655746162752),(1195,66801195268999683409158331),(1197,132506252378321),(1199,15101264077),(1201,869297544030929050),(1206,120410617782426),(1210,1135037413930541228),(1213,13356005721448725102666),(1214,1139543212648005808),(1216,9298244509318241820880),(1219,12765709902292852490266),(1221,17531343052985563827470346),(1223,936862535235395729),(1225,13577312604388730871887),(1227,139101174431901),(1228,106114684625033),(1229,932332544376094859),(1230,114363102478471),(1239,15101239504),(1240,869297544366366874),(1246,132504104632497),(1249,113813212414094),(1261,1135039063265091786),(1265,132504104689837),(1268,10200801303),(1270,10671595665),(1274,132506990485703),(1275,1085495067505336465),(1276,130305953980587),(1280,198465338834984),(1281,1139516821147566234),(1282,1139531114798792861),(1283,12685041810),(1284,102815746965650),(1288,121510733349021),(1294,196828218310694),(1295,1288116365316784219),(1296,130306826453197),(1297,986402131404865678),(1299,113810125045905),(1302,986399382491603098),(1303,203418040549429),(1306,9335115471769533120691),(1307,1139516821147631786),(1308,113808983597131),(1309,196828219367522),(1311,1139516821147426961),(1312,9298244509318241714379),(1317,9335133493863080427692),(1325,106115490054193),(1326,113810125013137),(1330,12987016787981905813536),(1334,1819489987075645487),(1335,102816485294234),(1337,986394433816969373),(1343,139102986330258),(1344,9298240006267497734291),(1346,120411087610010),(1347,8634058125027579117706),(1348,1058465773025312906),(1349,123709823770769),(1352,106115490029721),(1358,103366643761299),(1361,1008893188419747873),(1364,16443138194),(1366,103366643671194),(1369,1932094823784333338),(1370,98416425255046),(1373,8892384605701536342214),(1377,869297543829471378),(1378,1135039063399309484),(1382,72543814313632103021019278),(1384,170428262187046),(1385,9298240006265349947546),(1388,87421443252359),(1391,132506923262125),(1392,747778050492341194612722188326),(1394,7600923336362504347663),(1405,14832787611),(1409,986399381686542483),(1410,102816753819818),(1412,139100771688618),(1424,10671595667),(1425,10671472778),(1429,9335151511563211866284),(1433,53199082445646305766228104),(1435,1139513522210095274),(1444,1135030815786868892),(1457,1139531114798727325),(1458,1139516821147680944),(1461,1085491220020134100),(1463,12765628834750780792858),(1464,13355929156955920621615),(1465,1058466322915647630),(1468,1080981022584717456),(1472,1139543212715114672),(1475,8892344068353730928655),(1476,8634058125027780444298),(1477,111611974221965),(1480,9298240005718076661856),(1484,1058466322848104590),(1485,9298086833846011830353),(1486,7600761199081552486428),(1488,9298244509314483323048),(1499,1135039063264690346),(1501,117111814414470),(1502,527418073891008798754985894024),(1506,119857237434461),(1507,18438258805648117498970122),(1509,65893947393870761792094364),(1511,1139526716819398811),(1517,170428262187030),(1518,1139513522210095258),(1528,1085495067438088337),(1531,14020088509750865256508),(1532,534853572365972554773314044048),(1534,10671571079),(1535,11806425149670160719904),(1537,1008911880251736097),(1544,106115422740637),(1552,8744815151213861757070),(1561,9335137990317962666160),(1564,1013430876934668495),(1567,8634058125027579355278),(1568,123709823328401),(1570,108807456308920429287432232),(1571,196828219367462),(1573,132505983983792),(1574,1085495067438227601),(1579,1823983689688825871),(1583,1085495068646301872),(1584,139104395993304),(1588,15054155514392820908070),(1589,4612194960923368480800),(1591,139102919499930),(1594,76169411027718040785748122),(1595,96768164479022),(1603,12886147129),(1605,508942496047685664),(1606,79169199677487),(1609,7600923328665922953231),(1611,9298140877039728304144),(1622,6789163011584847675537),(1623,702640713217089569),(1625,9298240005716868702286),(1628,104576031436796394391986205),(1629,708177872841365309530366246959),(1630,196819762872367),(1633,9335151511563211907253),(1645,138548934877277),(1653,9298023790046486437952),(1660,111225787599529899735916561),(1666,1135039063264829610),(1671,119853277749277),(1676,9335038906177552965786),(1680,1139531116342124698),(1681,1139539913442271385),(1683,1630361895087759402),(1687,120960977428627),(1688,11142342363015744405542),(1694,8892384605702140330191),(1696,972892978904481927),(1707,123158188507169),(1711,113259361591311),(1713,15100780689),(1714,68010047157495888950247560),(1716,123708011520153),(1723,87421711753355),(1724,995414278193504406),(1725,119857236893723),(1726,139102986379445),(1727,1917027),(1728,995415378242396298),(1729,103366643884202),(1732,139104395993293),(1735,9335137998014946975950),(1742,1085497266461343889),(1745,132506251927705),(1747,869297543829495962),(1749,12987016787981905428497),(1750,123708548259985),(1752,139103321661585),(1763,9335133493863080468652),(1767,123708950913169),(1775,8855365002463449587776),(1776,106115490078890),(1779,106115490013355),(1781,28724166703),(1782,134704805863570),(1786,8855364983772758269967),(1789,7748434236364347834515),(1806,972877035583225992),(1813,128655343509562),(1814,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521582 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88414a80a10e6d 0x161c2da40918cda 0x17840b78399067a 0x15a4258809101ba) (w 0x11742c981831012 0x1bcc3e387bd0f56 0xbc233865509f2 0x403f87910f3e)) (q (w 0x2c8a03fc60b043a 0x1fc0b982050166 0x3540d240a1843a 0x22f4338812f029e) (w 0x83c05082070f22 0x1fc0b988f9040a 0x2174004407f843a 0x7240998caf0143))) (q (q (w 0x1782060c1cb0e76 0x17c1b840dd8672 0x1f1c3de862d110e 0x205401787cb0682) (w 0x1f2c21f83410d42 0x43c8879f0f7a 0x30202fc07f043a 0x15c3e540c1840a)) (q (w 0x1e443de805f0182 0x43cf821d00fe 0x1604622843c80af 0x232c38a80150f56) (w 0x4bc068825d01fe 0x18641be82ff050a 0x9ec33586dd058a 0x20841c083050606)))) (q (q (q (w 0x10fc35083410d92 0x1af423386550d22 0xbc23686d90902 0x1ef43e5805703c6) (w 0x17c2e887910f3e 0x56000821d00fe 0x5b202bc12702e1 0x150c4af812b07c2)) (q (w 0x238c45e86c709da 0x8143e380910602 0x1e7c3c88015005e 0x17e00080130ef2) (w 0xbc0c188390cb5 0x1e7c00a805f050e 0x10fc35087c70002 0x554085800e80bf))) (q (q (w 0x1f1c04e81130b6e 0x1e7c1a0843f0d42 0x37c0a9800880ff 0xa5439b815503ba) (w 0x51c0e0409184f2 0x3c0858155033e 0x1fc04886cf11c6 0x1a843e3879f040a)) (q (w 0xbc635400f887e 0x1e4402f87cb001e 0x400987790f3e 0x35ec380400f8f8e) (w 0x5400187650206 0x4007879f0f22 0x2f1402b87b48007 0x1b2c6d184971af6))))) (q (q (q (q (w 0x120437e85b70e1a 0xbc3cf8341087e 0x1e4400a80030f96 0x262001c00f0002) (w 0x3e202840913b6 0x1e5a00ac5870fd5 0x15e3d08ddf0a2e 0x1caa02fc0510149)) (q (w 0x193203fcceb0b36 0x1414568833d03be 0x1a842e283070dfa 0x2462338691087e) (w 0x2666bb81330141 0x1e6204ec47f131d 0x136c0a1405780ae 0x83c61f8671025e))) (q (q (w 0xc05981bf038e 0x228c16281a68143 0x1a5c3de40a588da 0x1f0c2bc80a50a22) (w 0xc10e87910142 0xa3419d88ca814b 0x19b436481e701a6 0x119c3488ad117b6)) (q (w 0x30621f86a10316 0x1ed427283b70871 0x117413e80c1060e 0x10fc36887ab0ad6) (w 0x228c2fb85fb095e 0x1b8c20a82c508da 0x1a5c3e3857908e2 0x2492060c7c30f7a)))) (q (q (q (w 0x1b6409640d193da 0x11b445184710dc6 0x294060879e81a7 0x87400180010142) (w 0x53403240a18f22 0xd9a032c001025e 0x1140a180bf01fe 0x5da052c0030166)) (q (w 0x25ec53285fb07d6 0x1e743ca879b129e 0x10fc36887990f42 0x11c4371846d1146) (w 0x176001805c817f 0x119c34880a5017e 0x4162821d00ca 0x2fe3c880030142))) (q (q (w 0x2b340c2893f01f5 0x18c02a8c77112e 0x7b40ec81150202 0x77407f802905fe) (w 0xce41c68143042e 0x30fc338831f025e 0x405981c7041e 0xc23386550d22)) (q (w 0x2843c882c5043a 0x2643a84029817e 0x1eb43db803b0122 0x77202ac00301f2) (w 0x18b464b8619025e 0x1bcc02a8cf90682 0x15c07c821d087e 0x28400080bf0052)))))) (q (q (q (q (q (w 0x145a02ac7910006 0x1ea43d9803b01a2 0x3e410e80550f92 0x405f802900ae) (w 0x1fb43c880030142 0x2fc014805701f2 0x1b8c00087910142 0xa6017800308e2)) (q (w 0xd3c5e3403b8c12 0xc0c146898a80ab 0x13c02a875b0bc2 0xec3c9853f12f6) (w 0x1e343c2878f0316 0x10fc35080011c56 0x15e00184710dc6 0x1a4410e80650149))) (q (q (w 0xec02b82c508ce 0x1c9414980148123 0x17fc230874307de 0x1cac053897b0c02) (w 0x1e543cd894f0946 0x11c437187a10f3a 0x87403281dd00ba 0xc01d80010122)) (q (w 0x4009401580ae 0xec01f876a8077 0x374313403b8006 0x2dbc21d85110bae) (w 0x17f410f8075008e 0x17ec2fb84af0936 0x228c24086cb0d7a 0x16bc2d48d2708da)))) (q (q (q (w 0x1b8c1f985970b5a 0x12b422b405788e2 0x11c5b784ff0876 0xaf44c5864d00ea) (w 0xfcc2cb85af00ae 0x1af401d87871a4e 0x11c437184810d96 0x543c4878d1c56)) (q (w 0x10fc350878f0316 0xee00087850006 0x15439482950bc1 0xfac0278787027e) (w 0x1e4c29f897b0dd2 0x1e3c3c4818b0076 0x4715878d0f0a 0x11c4371843f0d42))) (q (q (w 0xa600a80290006 0xee001803f0439 0x217a01fc0030f85 0x10fc350818b0cde) (w 0xb1423688a30af2 0x1862023c33d0676 0xc23386550046 0xfc0238023858a)) (q (w 0x4014879f0c16 0x1f02023c21d0312 0x182c3cf804701a6 0xa601480030002) (w 0x1e543cb86e90f35 0xec02e87a10f3a 0x423886e3002a 0x5601780030052))))) (q (q (q (q (w 0x233433782c710bd 0x34c411e80110053 0x16245ff83030232 0x1e143c786fb03c6) (w 0x471588590f1a 0x119c342843f0d42 0xc23688a30db2 0x17545b8403b802a)) (q (w 0x1e6c4a785d31c5a 0xe4c56840478f3a 0xb142ef81e31c5a 0xec023803f807e) (w 0x119c34886850002 0x11c4371846d0db2 0xee30580150006 0x1a1400080470f09))) (q (q (w 0x1b8c23686d908ce 0x11e00a800308e2 0x1e1a01dc02f0075 0x10dc229807b0896) (w 0x24c408c83b507d6 0x1e4c0f188ed12f6 0x1bcc715878d0f1e 0x1b642338685087e)) (q (w 0xc23886e308da 0xfc01d8047002a 0x1a143488015008e 0x165421d401588ce) (w 0x63c372808508c2 0xfe000879e8077 0x1f0c2bc82f10125 0x182c2e88023067a)))) (q (q (q (w 0x1b6401f80010026 0x11b445184710dc6 0xbc00a80030f22 0x56500858a8007) (w 0x1e7c01183410f95 0xc00080130f22 0xed450e8a408003 0xe47280cb089a)) (q (w 0x4e37b85690f79 0x2011ca410899 0xab454e403f8626 0x14c0bc81a90012) (w 0x29fc51b40478002 0x1450485030f3e 0x14c2d381cf008e 0xf3427240478002))) (q (q (w 0x299408d85250a42 0x1d944c9877d0c6e 0x1f1c3d58c870f7a 0x1b4437986bb0362) (w 0xe4421f84990d42 0xfac2028c030002 0x73c2d385a916c6 0x11c1c880530352)) (q (w 0x101406640478002 0x1b0439a404f8002 0x66449285830f52 0x35402680e30372) (w 0x371c4308b65025e 0xd743de809b0366 0x136000803f005e 0x2a7402acaa91655))))))) (q (q (q (q (q (q (w 0xd740268b09146e 0xcc399404d8002 0x114c224821907d6 0x245c28885691b56) (w 0x210c63785c91a32 0xce000843f0da2 0x11442e48503122d 0x18141e1806d0376)) (q (w 0x58c5958a4b0012 0x4067809b0656 0x1f1c01987bc80af 0xce023820f00ae) (w 0x210c35685c90c4d 0xd94502853d1a42 0x1eaa02ec00102ae 0x16a448b851114ca))) (q (q (w 0x31bc21f86d106c6 0x16a4044891680cb 0x292c302820f06c6 0x1f1c032832b1656) (w 0x1f0c3de8001041e 0x34844fc8a3480cb 0xd940778a050a7a 0x19203ac00102ae)) (q (w 0x404d80470066 0x300c02e80748067 0x119c23c804d0066 0x9c0004033808e) (w 0x29fc59b81d680bb 0x3cc39b8511026a 0x4bc0b1881714ca 0x2c240f987ab0ef2)))) (q (q (q (w 0x11e421f86d10002 0x1e7c3de87c708ce 0x1740008b631806 0x119c23c804d0066) (w 0x14fc3e54033808e 0x1f0c3e3820f00cb 0x2160d6877880eb 0x1f0c044c0650f8d)) (q (w 0x24e5c883628123 0x299204cca730001 0x2143d587c719b6 0x1ef402e80990eca) (w 0xcc03a843f0da2 0x1d40134085808e 0x9e0008033008e 0x1f2c0ab86bf0ec9))) (q (q (w 0x7cc6ab87ab0f7a 0x9c3e3800100ea 0x9e0238033010a 0xcdc09086311159) (w 0x1dea019c00114de 0xb2c00040478a7e 0x2661ab8000810b 0x2050c3610001)) (q (w 0x8ac00040a586be 0x2ce1198000814f 0x2029c0530001 0x58c00040bf82ca) (w 0x32e0ab80008183 0x2066c1610001 0xcb400040d182ba 0x3760a5800081a7))))) (q (q (q (q (w 0x206fc1590001 0xcc400040ef86b6 0x3e619a800081e7 0x207dc3330001) (w 0xcdc000410186ca 0x42e01f82228207 0x204dc09b0001 0xd7400040cf819e)) (q (w 0x49e1ac80008233 0x2095c3270001 0x2194000412d8656 0x4d646080008267) (w 0x209fc9570001 0x3c4000414393c6 0x51e470800081e3 0x20a5ca9d0001))) (q (q (w 0x2b0c000414d95a6 0x486090800082ab 0x20abca030001 0x258c0004159955a) (w 0x4e609c800082bb 0x20b0c8b30001 0x2f2c0004163960a 0x5b6581800082cb)) (q (w 0x20b7c03f0e7d 0x28dc000417197ba 0x57e0af800082e7 0x20bbcc750001) (w 0x5f400041799822 0x6166c1800082fb 0x20c4c8a10001 0x64c000418f8322)))) (q (q (q (w 0x64e6d380008323 0x20ccc9b10001 0x674000419b8336 0x69e0d48000833b) (w 0x20d4c1ab0001 0x6cc00041ab835e 0x6c62e48000835f 0x20d9cd2f0001)) (q (w 0x1c9c00041b7836e 0x6fe50480008373 0x20e0cadf0001 0x18d400041c79612) (w 0x72e43080008393 0x20e6c1cd0001 0x74400041cf839e 0x7660f4800083a3))) (q (q (w 0x20eec1f10001 0x29bc00041df83e6 0xf601e800083cf 0x20f4c1fb0001) (w 0xb9c00041ed8406 0x3de07b800083e3 0x20f9ca3f0001 0x378400041fb8412)) (q (w 0x47e08f80008407 0x2102c9030001 0x199400040c38186 0x5d601f8174840f) (w 0x102000c2270001 0x3b40eb403f807e 0x3b606c81c48083 0x75c0d980771865)))))) (q (q (q (q (q (w 0x8420e2c0f70142 0x6cc50884770b1a 0x7b407b80a503ae 0x321c364879e8413) (w 0x5dc17584a51bf6 0x7b40e283390412 0x14c013811f01f6 0x142c229801e82ef)) (q (w 0x7e1e1849f089e 0xeca0dec0770379 0xefc51183fd003e 0x9c0bb801f80da) (w 0x1dc619850c82ef 0x28429c81d7081e 0x1b520e2c0cf00a6 0x163451683b30842))) (q (q (w 0x2940eb80770356 0x33c02988ad093e 0x29607b80fb038a 0x9e402885e100fd) (w 0x75c04c8ba100ff 0x3120d5c0530672 0x71405281ab01da 0x10fc36884a50012)) (q (w 0x3ec3de8177115a 0x14c067802701ee 0x137c13184cc814b 0x127c229851b0152) (w 0x6ec1e183b3089e 0x9c03683bf00da 0xefc0eb85350f7a 0x9c07b806d037a)))) (q (q (q (w 0x224c6bc8d7c8153 0xf04058813b02a6 0x16a4086872a81db 0x1db43ca85990d82) (w 0x14c107894f0f36 0x1cdc24580c8821b 0x1eac13c807b0106 0x11e43bc85e1032a)) (q (w 0xa3c39b408388ce 0x1d943098521031a 0x4a432d8b330482 0x212c3108d7d05de) (w 0x31dc2d48d79003a 0x83c5c081531126 0xf1c21f86d10d42 0x1b9c08680830782))) (q (q (w 0x3b423384790932 0x14e403c8535075e 0x14c09680a901ee 0x32c06780c10012) (w 0x387200ec027025e 0x2074484803509de 0x1dd201ac0cf04f2 0x12540ca85fd03ca)) (q (w 0x35e426e807b0c42 0xd40a98893003a 0xebc1e080ed021a 0x1b9c23384790a6a) (w 0x2a423688a30932 0x32c06780c10012 0x9c029812f025a 0x6541b18774803b))))) (q (q (q (q (w 0x1bd40da85a900f6 0x9c07b801d03ae 0x242338479041e 0x4bc09680cf0182) (w 0x6543bc401d80a6 0x1dc0ad803580f6 0x65203cc46708f2 0x20e02887791abe)) (q (w 0x3dc00e80791742 0x2a42338479004e 0x32c06780c10012 0x1ef4029812f025a) (w 0x11040fa401d814a 0x70c62584dd088e 0x2140b68147115a 0x9c0f68ab501d2))) (q (q (w 0x7409580d3019e 0x74069801f00a6 0x223c056401f804e 0x228c0cb40798f72) (w 0x7c456849508da 0x33c029820f00f2 0x7600e80d30572 0x2c42f0807f0f31)) (q (w 0xce406581b704f2 0x6a402780f30206 0x27dc0bd837a803f 0x14dc0cd81d080f3) (w 0x1bc0ff80790916 0x3a40e181d7028e 0x63c0df81e7105a 0x1b44062406f8186)))) (q (q (q (w 0x1b043984079887e 0x1e423c87730f4a 0x32c0af805108ce 0x7ac00f806f025e) (w 0x9c07b81a70352 0x84200fc04f003a 0x104287817f0886 0x40c07481c303ae)) (q (w 0x3dc0df803303ce 0x13e00e805c8083 0x13c03f80a103ad 0x32c07b83390f7a) (w 0x1040af80770162 0x13e013801d003e 0x2a424086670105 0x3040af804f0012))) (q (q (w 0x10409780cb017e 0xbc00f801d004e 0x11cc21380c6803b 0xdc5de806b024a) (w 0xc0464380951212 0x1f1c0eb839b0226 0x48407d81710672 0x7e04d84670d4a)) (q (w 0x4ac013c0851495 0x1e7c04d801f0083 0x7742338479009a 0xac543404f83da) (w 0x13a015c06d03b6 0x774090802b005e 0x9c0f6402b803a 0x3ec1e180278136)))))))) (q (q (q (q (q (q (q (w 0x1343cf85e10672 0x2a1c13c846708f2 0x740ee802b01aa 0x152c0f8404f8242) (w 0x2e240278c030202 0x134090802b01aa 0x740ee846708f2 0x32e43da402b80ba)) (q (w 0x1ef43bc87650f56 0x1f0c24086cb0202 0x13c01380fa809f 0x7401581210272) (w 0x9c0028054804f 0x4e402780fb0136 0x77c00e802b0242 0xae0e78074804f))) (q (q (w 0xce407c4027804e 0x9e01381de809f 0x2a1a028c1370485 0x1464028406b8786) (w 0x14619c81010eca 0x2a1c00083b50ac9 0x1de401e87c3099a 0x4bc00e804d0f3e)) (q (w 0x34c2338479039a 0x83c0488053004e 0x602e802f00a6 0x3ca026c8f10271) (w 0x5d2037c14b00aa 0x1334084804b020e 0x1de43d58d7f0f6a 0x11e409787c30f8e)))) (q (q (q (w 0x1b9c24086bd08ce 0x9c000804d0932 0x63de802f003a 0x9e02681210271) (w 0x212a025c13d02e9 0x14c02e404d9966 0x47c03cc01d004e 0x153c226407f8002)) (q (w 0x16741b183eb0b52 0x35fc3e18b8900a2 0x734107803d0f3e 0x743bc805d0f6a) (w 0x1463de807900fe 0x83c28b8a390b39 0x1743e58d7f0f86 0x1e402887b5007a))) (q (q (w 0x2012028c7bd003a 0x402f8051023e 0xd8c3e1400180f2 0x35fc02540518b52) (w 0x1f0c1f98141011a 0x1b9c23384790f56 0x400e87b50932 0x6017877900f2)) (q (w 0x15e40118a3b089d 0x60fd8000803b 0x24cc1de803d089d 0x7b400081b31066) (w 0x20cc285402383be 0x1b41e1844f0e92 0x7b2011c0010046 0x1d52025c05311a2))))) (q (q (q (q (w 0x1a042968ac501b2 0x12940d981d7016e 0x30c03481a70322 0x12c01981bf03ce) (w 0xce01180010242 0x12e298868b0a19 0x22b4000849f00ea 0x8c09081bf00a6)) (q (w 0xb202fc033000a 0xf7c1f380d501c6 0x2dac49989751302 0x133c26b805f12b6) (w 0x127c025809b09b2 0x6fc0908053115a 0x40118033000a 0x186c1ff856e8047))) (q (q (w 0x70c0bf8c5e805b 0x79c49b802d039e 0x30c0c785a7034e 0x842013c053004e) (w 0x75c23d813b0416 0x4640e58085035e 0x4ac075402d8136 0x6c449086230992)) (q (w 0x136c2688c390762 0x2e2461f883b09ae 0x7c1bb4033819e 0x65406a860b01f6) (w 0xcc03d802d0ef2 0x401384810cce 0x8c01380410046 0x20ea00fc0010136)))) (q (q (q (w 0x362422d8899077a 0xf0c61f402d88f6 0xb400f81ed00da 0x7e0008023004e) (w 0xe6a019c7e10f35 0xce401981130292 0x10fc35080fb0396 0x104025c4990dce)) (q (w 0x241a020c20f0f8e 0xebc2508c87078a 0xcc03b87550736 0x5c40e5833903ae) (w 0x10fc350820f01f6 0x1046c484990dce 0x4013809b03da 0x13745dd875480bf))) (q (q (w 0x3a455a81d70386 0x36244a3805f010a 0x401381ed0082 0x1f1a020c0cf0136) (w 0x281c02a404b8096 0xf40da404b8096 0x15604d817103ae 0x281c55480510c3d)) (q (w 0x104002804b00aa 0x40118027003e 0x1dd200fc09b041e 0x9c03a4041808e) (w 0x1edc29f87b0808f 0x400f80468097 0x26454840478046 0x17ac0fe85cc80a3)))))) (q (q (q (q (q (w 0x11c23d816b01aa 0x26c0008023004e 0x349c3e14047803e 0x83c02687c70096) (w 0x2e841008c768097 0xb741d14055914e 0x12a02fca07059e 0x12e01384990dce)) (q (w 0x1dd43b78d270ee1 0x145469387b680d3 0x1f0c6d187ab0eca 0xcc21f86a10cb6) (w 0x15203ac4990dce 0x47c03a8279007a 0x26c00f80470096 0x40118027041e))) (q (q (w 0x14c02b401f83be 0xf0c3a484dc8047 0x133407f89e909da 0xf60208776804f) (w 0x7b40368023004e 0x7c09780010182 0x542011c053041e 0x14c5438b8909a2)) (q (w 0x292c3028035019e 0x26c09780011656 0x1204333801f025a 0x8e015802300a6) (w 0x1bc2013c06d1155 0xef449580d50e16 0xb455d8d3d02d6 0x11ec01381ed0182)))) (q (q (q (w 0x7c02980010046 0x12546bf85f48047 0x188c2fe81b11442 0x11b445185311656) (w 0x1cd429f8732804f 0x27a439e802b9116 0x199c0ca84cd0d82 0x9c026803d0902)) (q (w 0x1ec0418054804f 0xb62408667032a 0x4013807d0ef2 0x4b404d820f025e) (w 0x9e0298023003e 0x2fe201ac0e71bd9 0x36c4177803503a6 0x13b45958dc71496))) (q (q (w 0x36b40b48070806b 0xf62768d631882 0xd402686c10056 0x3fc2408667032a) (w 0x1a409784cd13d2 0xb2015c4990dce 0x9c034802b0472 0x4b401184990dce)) (q (w 0x410780530136 0x8e02e801f025e 0x6544f4873d1abd 0x199c0978001099a) (w 0x1de400f80230902 0x27a401e8d5e804f 0x4266819501fe 0x1204333801f025e))))) (q (q (q (q (w 0xbc3bc80270046 0x1d6440187a08003 0x7e3cd87950f2e 0x1332000c1fb0001) (w 0x12043338195001a 0x8e03287c2801b 0x9e2b48d0f0ec9 0x247c015c1e304d1)) (q (w 0x379a016c499108a 0x31a01ac1cb0232 0xf6018809f055e 0x32ec3da8137130d) (w 0x26741f58b8b007a 0x1bdc0d6856908a6 0x199c3b287790f7a 0x1ed201ec4810d96))) (q (q (w 0x11e6b48041943e 0x75c2408667007a 0x29c00781990012 0xb3c01a80010166) (w 0x114c0238012801f 0x75c44e8045005e 0x199c077812702fa 0xb3c00780fb0902)) (q (w 0x35a007c0350002 0x104420803701ea 0x1ef40d6809709be 0x199c05381d70ef2) (w 0x4fa01bc0ef0902 0x2a2c4d789db0846 0x3bc3b2803708fa 0x139201bc2491502)))) (q (q (q (w 0xf3c08d85ff0836 0x1043da8bf7073a 0x1ef437b8013012e 0x199c0778cbb1546) (w 0xce421f870d0902 0x120433380ef008e 0x4c6f380fa8027 0x29c54081d7006e)) (q (w 0x2d412582488027 0x400780070026 0x1ec015400f806a 0xc424c88451666) (w 0x2cc1078001055e 0x240cc80a703ae 0x83c007802d0166 0x19a2009c2cf0002))) (q (q (w 0x4c011c04d0046 0x3c01a820f0002 0xae07782488027 0x1c05d89991665) (w 0x29c0eb82af000a 0x4c015820f005a 0x3c0118001001e 0x1601a820f0002)) (q (w 0x3e00281570299 0x1c343e1892f0f95 0x3c40a38511087e 0x4e00087c70672) (w 0x102011c30d1959 0x62400984810cce 0x8c00781570326 0x75c0df80db01c2))))))) (q (q (q (q (q (q (w 0x16002810302ba 0x143bc86a90e6d 0x34c2002c0010f8e 0x3e24c884503c6) (w 0x4e37a824d1495 0x43e3800f0f3d 0x8e1078005001f 0xae209803f0329)) (q (w 0x43cf804f0bb9 0x160178023000a 0x8f4011c67302dd 0xaf418182f8805b) (w 0x25f400380b48063 0x46443e89bd059e 0x1212003c1570396 0x1a8413c8381029e))) (q (q (w 0x1e7c000843f0bc2 0x1c2dc86f50672 0x201ac001000a 0xb042b2403783c6) (w 0x233201fc7c3007b 0xac083810904fe 0x120433384130be2 0x106236864f0062)) (q (w 0x178411e8d7f05e1 0xfc020825d0cda 0x228c24c86db0ba2 0x182c01b803f88da) (w 0x11fc22740378002 0x1e7c01b87788083 0x40028007006a 0x75c1068258800f)))) (q (q (q (w 0x7245f8847f1b3a 0xde04787aa806b 0x75c15880350e6d 0x1ec0408035806e) (w 0x7042c980010056 0x1de400284810cce 0x1204333802a806f 0x232c53681668057)) (q (w 0x11341f5813d18ae 0x7bc5cc847f0f6a 0x75c3d587370062 0x23c04380810f3e) (w 0x1f2c015807b0116 0x164c003800103c6 0x193c01b80050382 0x31a2003c77908da))) (q (q (w 0x4240fb821b0c96 0x104c2f88653020e 0x126436d81e30afe 0x1eac6268736806f) (w 0x161401b808f0102 0x78c6bf87c30afe 0x424c86db0ba2 0x23c02087aa808f)) (q (w 0xdc39b83b500f6 0x35fc3e1870511da 0x126436d85d10f3e 0xde3bc8001008e) (w 0x1c3a002c005000e 0x113c2298b8708fe 0x1e03d80011732 0x194c0fb82130029))))) (q (q (q (q (w 0xbc00240158be2 0x10604c83a4800b 0x12644228a5b0fed 0x1409a8040808f) (w 0x79c107800e8083 0x34c2007c041000a 0x322c3fd8305005a 0xb8c661402d850e)) (q (w 0x5a025c1d503d2 0x2114132404d879a 0x311c003404f8932 0x4572872b17e2) (w 0x8e1a88022800f 0x1e7c33685e1060a 0x1f2c24c884503c6 0x1a029c0010b26))) (q (q (w 0x1b6c240882303c6 0x14c13c80810932 0x14168800f0082 0x1e00085930056) (w 0x9ec46581070d0d 0x21c029800704fe 0x14168802b0116 0x193c0f180410b26)) (q (w 0x3082003c00108da 0x1de2020cd9d08fe 0x83c02c4007800e 0x1c05088f912fa) (w 0x1600780050002 0x3a003c67b02dd 0x160178005006e 0x18410781630749)))) (q (q (q (w 0x1c82007c0010132 0x20408287450082 0x194c3bc807b028a 0x61418582fd041e) (w 0x3c13c83a30602 0x40f1846d0c9e 0x3e04c8005025e 0x203c00781c10069)) (q (w 0x1204333819500f6 0x1de4002812f0002 0xd6185874e801f 0x7545db820f008d) (w 0x133408280350132 0x4002812f001e 0xc343a740358ef2 0x75c03082790746))) (q (q (w 0xde0c4820f014e 0x41401b812d1a09 0x4bc00784cd006a 0x3e3bc8001000a) (w 0x4c201ac0810e6d 0xfac3a787b51b9e 0xd423f8b73089a 0x164c015807b0f96)) (q (w 0x13340828deb0d96 0x40a287ab0002 0x1de40078005025e 0xd4414380068057) (w 0x1e7c2ee87c718ae 0x126442285930f96 0x199c0ca84cd020e 0x40f1812f1bd6)))))) (q (q (q (q (q (w 0xa1c0c58740800f 0x3c0038004806b 0x62c01140078056 0x78c0188bff050e) (w 0x1c3bd876d0eee 0x10fc350800f0b26 0x11b43278499108a 0x13a003c0010056)) (q (w 0x27d4227800f80f6 0x131413c83b311ca 0x25f428184231b02 0x83c09686230c3e) (w 0x23e42dc82071022 0x265c0b240238002 0xae08c81850b4e 0xde0308279074d))) (q (q (w 0x124c08c802b041e 0x1204333819500f6 0x40038005025e 0x177401880348057) (w 0xac0f1879f0f8e 0x211421f86a1001a 0x41c236864f0932 0x40038023099a)) (q (w 0x42a015c005025e 0x2b945708bff047a 0x1d1462b867b03e6 0xac0f18df50e5a) (w 0x41c4078195010e 0x199c3508845020a 0x120421f8499099a 0x4bc00081450046)))) (q (q (q (w 0x1e0038593000a 0x9e4107805f02e5 0x52a015c26704d2 0x78c329802b041e) (w 0x1c3bc402b8232 0x1bc423f8736800f 0x1b6c00183b107b2 0xe00081e30932)) (q (w 0x32f42b28587002d 0xd60f18733002f 0x1c44476804d0afd 0x1060f184990db6) (w 0x22451785891199 0x1f2c3e18579197a 0x126436d80030082 0x41c407800d028a))) (q (q (w 0x1ec266846d1146 0x12043338195010e 0x40028007025e 0x32f402685648007) (w 0x78c00187a7001b 0x13340a284990db6 0x12043338195010e 0x4002812f000e)) (q (w 0x228c51780148007 0x78c2b283cd08da 0x174424c86db197a 0xe0018778808f) (w 0x4640ec80e50ad9 0x83c01e874a809b 0x12c01a818903e6 0x1b6c08c804d0082))))) (q (q (q (q (w 0x21c082860b0932 0xfc3cd403583c6 0x1b6c00681e30c16 0x5a006c1e30932) (w 0xc4016401783c6 0x3402080170f36 0x65404381e3006a 0x4bc266880f028a)) (q (w 0x11e4342843f0d42 0x11b436c84670d22 0x7e4014400d8002 0x228c008825d0cda) (w 0x84c23686d9197a 0x1a440f18031007a 0xa1c00a401188ce 0x1a14018801104ce))) (q (q (w 0x32f41e684670d22 0x78c2b2846d0db2 0x4640e3806e8023 0x83c008876d009a) (w 0x1dd444681e3007a 0x14001860b001a 0x622001c0070002 0x13408c804b0026)) (q (w 0xe0178002800b 0x3e40dc820f001d 0xb3c0ea80b4800f 0x1e7a006c17d037e) (w 0x20da007c0010306 0x266c07f8111190e 0x1f1c14380068027 0x177419c80130012)))) (q (q (q (w 0x1e7c00780030002 0x1e001800f0fb6 0x1ef43b287d5073d 0x1cda007c4811046) (w 0x20743de8ad908d2 0x1e7c00787c7050e 0x1c06680dd0266 0x1e01780030002)) (q (w 0x3e0f180390e89 0x1d1c1838d270e95 0x1a4400781e305fa 0x3e23886e308ce) (w 0x1ca009c3531739 0xd4c28a839d0b52 0x1bdc2b48453173a 0x23da00ac43f0e1a))) (q (q (w 0x6fc004806300b6 0x18a400440178006 0x19dc3cf40298006 0x18944f687cb0eca) (w 0x1a942408823190e 0x444007402d88ce 0x16c01981a501fe 0x40df8009041e)) (q (w 0x11c437180290006 0x3e0018161002e 0x3c00bcbfd0005 0xc664685e0801f) (w 0xce15c81e305f1 0x28c04e84db0349 0x18bc39b40358006 0xd40888c870f3e))))))))) (q (q (q (q (q (q (w 0x3c00380010006 0x5f2007c003033e 0xd60008045156a 0x2b6401880131735) (w 0x1ef43cf839f005a 0x120441180230dee 0x4cc06680dd0002 0x4e0018007001e)) (q (w 0x1e543cb87e30f35 0x15e400840318f32 0xce4019819c8023 0x119c3488c870d92) (w 0x74c1708bf88067 0x6740c48185179e 0xe0434a833909be 0x1a9406e803315b2))) (q (q (w 0x2d408b80cd08ce 0x443dc403381a2 0x4cc305824f0066 0x37424086cb0062) (w 0xb2008c12f019a 0x14040c0801515b2 0xc409980110dee 0x33406e84810d96)) (q (w 0x1c0008013025e 0x3a008c003001e 0x1ef2009c0030266 0x208c01186f7073e) (w 0x113c240841108a6 0x2bc1e189c308a2 0x33406e80d10026 0x1c0088003001e)))) (q (q (q (w 0x3e02d81be800f 0x562003c02f000d 0x22008c0030232 0x1c001815511fe) (w 0x4e00b800302c2 0xda00ac0030266 0x344544820f025a 0x1c00980cd0002)) (q (w 0x184c0c040178006 0x16cc00b80050dee 0x1c00084811046 0x4c06680dd025e) (w 0xaa002c0150006 0x69403d84670d0a 0x5620282048027 0x5e0a6820f0ca5))) (q (q (w 0x138c02486010c99 0x1194270823b0502 0x1cdc3a786530be2 0x164c04b80270f96) (w 0x1c3424088230dee 0x5c2e887bd087e 0x297403d8013002a 0xa40bc8115034a)) (q (w 0x1f6c00386430002 0x1a009c003000a 0x2a1426e40118022 0x8144b68553088e) (w 0x240d280f10366 0x4022803502f2 0x1a9c39a40158fb6 0x9a42f78569017a))))) (q (q (q (q (w 0x18c10781e30126 0x5e400481bf0dee 0x11b436c84670d0a 0xc51380010f86) (w 0x4400a8007000a 0x1c00287db0026 0x218c00e40098006 0x11b436c856908a6)) (q (w 0x61c37b80090f7a 0x1f6c00880150f86 0xc00380050026 0x15a42ec8cbc8013) (w 0x1f1c0f18267042a 0x11b436c84670d0a 0xed447640178dee 0x15a42298abb0af2))) (q (q (w 0x763e1846d0db2 0x743df888f008d 0x1bdc0d2807b002e 0x289c0048b21022a) (w 0x4c3e18011002a 0x1400380030002 0x4609980028013 0x4640b9859f0de9)) (q (w 0x120455987b48027 0x74c16780130dee 0x22d422783eb0086 0x45c1e185b30d8e) (w 0x1c0008011015e 0x37c06e812f000a 0x1e0018009019a 0x1c09980af00d5)))) (q (q (q (w 0xc00480d1019a 0x3c0064005800a 0x160178004800f 0x1ce2004c1610051) (w 0x3631786c90e46 0x1f1a007cc870f3e 0x8400440118076 0x26001819f0342)) (q (w 0x6840008115000d 0x1e0048003033e 0x16cc004c0030266 0x324c2f840138006) (w 0x37405584310cda 0x4b42d24015990e 0x363c20686f90dea 0x400a8d890b72))) (q (q (w 0xc00380cd01a2 0x3a00bc0050026 0x4c00b80dd0156 0x3e00180070002) (w 0x93c0ce851114fd 0x1cb4397833916de 0x1e7c31786c90e66 0x321c6f586cb002a)) (q (w 0x3c06680df025e 0x37400980ab0002 0x7a00ac003000e 0x540558c87001a) (w 0x4bc000800f0026 0xc00380dd019a 0x2de400d8490801b 0x31844af85770012)))))) (q (q (q (q (w 0x37c06e8db11a46 0x14001800d000e 0x1d941a987ca801f 0x1a943cf80158702) (w 0x2456c802f08ce 0x1c06e8001001e 0x1cda007c003001a 0x1af43e187ab0022)) (q (w 0x1bcc23386851bd6 0x8e40024011887e 0x3c008879e802f 0x5c0028db10002) (w 0x1a9400a4011801a 0x4cc56c802f08ce 0x33406e812f003e 0x4006800f0022))) (q (q (w 0x782006c003000e 0x408c86030472 0x472007c005001a 0x4606681e1025a) (w 0x10a42a884bf1a81 0x334383811715f6 0x14001800701ba 0x400980090022)) (q (w 0xc003800d001e 0x147403387368023 0x75c0f780b90f96 0x1d9419c8099024e) (w 0x120432f800b03c2 0x250a005c4670d0a 0x1c1c4ba8d790f9e 0x68c012800b0286)))) (q (q (w 0x4cc3a785b3022e 0x40078b490022 0x1406680dd025e 0x60018007001a) (w 0x210409382490405 0x359427880fd0246 0x4cc08781a30032 0x14006800100a2)) (w 0xc00380df01ba 0xc3fc80088003 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h60 h61 h80 h95 h107 h123
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u27 := (R (R (R Z4048 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u51 := (R (R (R Z4156 u60 60) u115 115) u124 124)
  have u57 := (R (R (R Z4165 u60 60) u121 121) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521582 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1000 82),Z1886,(R u57 Z2972 57)⟩,⟨Z308,Z1188,Z2051,Z3539⟩,⟨Z513,Z1394,Z2309,Z3847⟩,⟨(R Z720 u80 80),(R u63 Z1562 63),(R (R (R u51 Z2619 51) u55 55) u59 59),Z4030⟩⟩,⟨⟨(R u65 Z125 65),(R Z1046 u17 17),(R u98 Z1932 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z334,Z1214,(R u107 Z2094 107),Z3614⟩,⟨Z599,(R Z1470 u61 61),Z2342,Z3895⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1653 u80 80) u95 95),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4078⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1087 18),Z1985,Z3319⟩,⟨Z386,(R u57 Z1245 57),(R u98 Z2157 98),Z3691⟩,⟨Z633,Z1504,Z2368,Z3924⟩,⟨Z791,(R u107 Z1781 107),Z2788,Z4158⟩⟩,⟨⟨(R u65 Z238 65),Z1141,Z2021,Z3460⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2236,Z3800⟩,⟨Z660,Z1533,Z2435,Z3956⟩,⟨(R u27 Z934 27),(R u98 Z1838 98),(R Z2884 u55 55),(R u27 Z934 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1010 82),Z1894,(R (R (R Z3015 u114 114) u121 121) u124 124)⟩,⟨Z315,Z1192,Z2055,Z3574⟩,⟨(R u27 Z529 27),Z1406,(R Z2324 u111 111),Z3866⟩,⟨Z724,(R u63 Z1569 63),(R u51 Z2654 51),Z4055⟩⟩,⟨⟨(R u65 Z129 65),Z1053,(R u98 Z1942 98),(R u63 Z3235 63)⟩,⟨Z341,Z1218,Z2117,Z3632⟩,⟨Z615,Z1479,Z2351,Z3902⟩,⟨Z779,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2753,Z4110⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨(R Z403 u80 80),(R u57 Z1254 57),(R u98 Z2163 98),Z3735⟩,⟨Z646,Z1509,Z2374,Z3931⟩,⟨Z795,(R u34 Z1800 34),(R Z2800 u114 114),Z4164⟩⟩,⟨⟨Z261,(R Z1155 u55 55),Z2031,Z3467⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R u107 Z2253 107),Z3810⟩,⟨Z666,Z1539,Z2459,Z3963⟩,⟨Z949,Z1850,(R (R Z2907 u119 119) u128 128),Z949⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1025,(R Z1903 u97 97),Z3196⟩,⟨Z322,Z1200,Z2060,Z3579⟩,⟨(R u107 Z545 107),(R (R Z1444 u91 91) u124 124),Z2329,Z3875⟩,⟨Z735,Z1606,(R (R (R Z2697 u114 114) u115 115) u124 124),(R (R Z4063 u60 60) u124 124)⟩⟩,⟨⟨Z173,Z1065,(R u98 Z1950 98),(R u63 Z3266 63)⟩,⟨Z345,Z1226,(R u34 Z2128 34),Z3641⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),Z2358,Z3909⟩,⟨Z783,(R u98 Z1739 98),Z2762,Z4128⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z3335⟩,⟨(R u1 Z417 1),Z1288,(R u123 (R u107 Z2204 107) 123),Z3758⟩,⟨Z651,Z1515,Z2380,Z3939⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2859,(R u82 Z906 82)⟩⟩,⟨⟨Z282,(R (R Z1177 u95 95) u119 119),Z2040,Z3493⟩,⟨Z486,(R u27 Z1343 27),Z2262,Z3823⟩,⟨Z695,Z1545,(R (R Z2483 u80 80) u111 111),Z3971⟩,⟨(R u18 Z971 18),Z1860,(R u57 Z2921 57),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1038,(R u34 Z1916 34),(R Z3201 u61 61)⟩,⟨Z330,Z1210,(R u57 Z2074 57),Z3595⟩,⟨(R Z559 u91 91),Z1455,Z2333,Z3883⟩,⟨Z750,Z1628,(R (R Z2722 u55 55) u61 61),Z4070⟩⟩,⟨⟨Z185,(R Z1074 u81 81),(R Z1979 u55 55),(R u63 Z3273 63)⟩,⟨Z349,Z1235,(R u98 Z2148 98),Z3680⟩,⟨Z628,Z1500,Z2363,Z3917⟩,⟨Z787,(R u51 Z1765 51),Z2781,Z4136⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1121 82),Z2016,Z3382⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),(R u123 (R u107 Z2212 107) 123),Z3787⟩,⟨Z656,Z1528,(R u63 Z2392 63),Z3946⟩,⟨Z917,(R u98 Z1828 98),Z2878,Z917⟩⟩,⟨⟨(R Z298 u66 66),Z1182,Z2044,Z3521⟩,⟨Z498,(R (R u27 Z1363 27) u59 59),(R Z2297 u61 61),Z3830⟩,⟨Z716,Z1551,(R u57 (R u51 Z2499 51) 57),(R (R Z3979 u60 60) u124 124)⟩,⟨(R u18 Z985 18),Z1872,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1007 82),Z1887,(R (R Z2991 u50 50) u60 60)⟩,⟨Z309,Z1189,Z2052,Z3540⟩,⟨Z517,(R u27 Z1395 27),Z2311,Z3849⟩,⟨(R Z721 u80 80),(R u63 Z1563 63),(R (R (R u51 Z2620 51) u55 55) u59 59),(R (R Z4032 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1048 u17 17),(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z335,Z1215,Z2097,Z3617⟩,⟨(R Z612 u80 80),(R Z1471 u61 61),Z2343,Z3896⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1654 u95 95) u128 128),(R (R (R Z2748 u113 113) u119 119) u125 125),Z4104⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1088 18),Z1988,Z3320⟩,⟨(R Z400 u80 80),(R u27 Z1247 27),(R u98 Z2158 98),Z3703⟩,⟨Z634,Z1506,Z2369,Z3925⟩,⟨Z792,(R u107 Z1790 107),Z2793,(R (R Z4160 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1151 u55 55),Z2025,Z3462⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2241,Z3803⟩,⟨Z663,Z1535,Z2446,Z3957⟩,⟨(R u51 (R u27 Z935 27) 51),(R u98 Z1839 98),Z2898,(R u51 (R u27 Z935 27) 51)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1011 82),Z1898,Z3177⟩,⟨Z317,Z1196,Z2056,Z3575⟩,⟨Z539,Z1432,(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨Z725,(R u63 (R u27 Z1571 27) 63),(R (R Z2673 u50 50) u60 60),Z4056⟩⟩,⟨⟨(R u65 Z130 65),Z1058,(R u98 Z1943 98),(R u63 Z3236 63)⟩,⟨Z342,Z1222,(R u34 Z2119 34),Z3633⟩,⟨(R Z616 u80 80),Z1481,Z2354,Z3903⟩,⟨Z780,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1107 82),(R Z2006 u111 111),Z3327⟩,⟨(R Z404 u80 80),Z1267,Z2166,Z3739⟩,⟨Z647,Z1510,Z2375,Z3935⟩,⟨Z796,(R u34 Z1801 34),(R Z2802 u114 114),(R (R Z4167 u60 60) u124 124)⟩⟩,⟨⟨Z275,Z1156,Z2034,Z3488⟩,⟨Z455,(R u82 Z1331 82),(R u107 Z2254 107),Z3813⟩,⟨Z669,Z1540,Z2460,Z3965⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z1852,(R (R Z2909 u119 119) u128 128),(R (R (R Z965 u81 81) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1027,(R u34 Z1906 34),(R Z3198 u61 61)⟩,⟨Z323,Z1201,Z2063,Z3591⟩,⟨(R u107 Z547 107),Z1447,Z2330,Z3880⟩,⟨Z747,Z1617,Z2700,Z4064⟩⟩,⟨⟨Z175,Z1069,Z1958,(R u63 Z3267 63)⟩,⟨Z346,Z1228,(R u34 Z2132 34),Z3644⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),Z2359,Z3913⟩,⟨Z784,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2776 u50 50),Z4129⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1115 82),Z2011,Z3337⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),(R u107 Z2205 107),Z3762⟩,⟨Z652,Z1516,Z2381,Z3940⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2871,(R u82 Z907 82)⟩⟩,⟨⟨Z287,(R (R Z1179 u95 95) u119 119),Z2041,Z3495⟩,⟨Z488,(R u27 Z1344 27),Z2267,Z3826⟩,⟨Z703,Z1546,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3972⟩,⟨(R u18 Z972 18),Z1866,(R u57 Z2922 57),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1039,(R u34 Z1917 34),Z3223⟩,⟨Z331,Z1211,(R u57 Z2083 57),Z3596⟩,⟨Z565,Z1464,Z2335,Z3884⟩,⟨(R (R Z771 u80 80) u95 95),Z1629,(R (R Z2724 u55 55) u61 61),Z4074⟩⟩,⟨⟨Z186,(R u18 Z1077 18),(R Z1982 u55 55),(R u63 Z3274 63)⟩,⟨Z352,(R u27 Z1236 27),(R u98 Z2151 98),Z3684⟩,⟨Z630,Z1501,Z2364,Z3918⟩,⟨Z788,(R (R Z1768 u33 33) u43 43),Z2782,Z4137⟩⟩,⟨⟨(R u65 Z232 65),Z1129,Z2017,Z3385⟩,⟨(R u65 Z440 65),(R u18 Z1306 18),(R u123 (R u107 Z2216 107) 123),Z3789⟩,⟨Z657,Z1529,(R u63 Z2396 63),Z3949⟩,⟨(R u27 Z922 27),(R u98 Z1829 98),(R Z2880 u55 55),(R u27 Z922 27)⟩⟩,⟨⟨Z300,Z1184,Z2045,Z3524⟩,⟨(R Z509 u66 66),(R (R u27 Z1364 27) u59 59),(R Z2299 u61 61),Z3835⟩,⟨Z717,Z1552,(R u51 Z2604 51),Z3980⟩,⟨(R u82 Z997 82),(R Z1875 u33 33),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1008 82),Z1892,Z3010⟩,⟨Z310,Z1190,Z2053,Z3543⟩,⟨(R u27 Z518 27),(R u27 Z1399 27),Z2320,Z3854⟩,⟨Z722,(R u63 (R u27 Z1566 27) 63),Z2647,Z4050⟩⟩,⟨⟨(R u65 Z127 65),Z1051,(R u98 Z1937 98),(R Z3228 u125 125)⟩,⟨Z336,Z1216,(R u107 Z2103 107),Z3619⟩,⟨(R Z613 u80 80),(R Z1473 u61 61),Z2344,Z3897⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z4105⟩⟩,⟨⟨Z194,(R u18 Z1089 18),Z1991,Z3321⟩,⟨(R Z401 u80 80),(R u57 (R u27 Z1248 27) 57),(R u98 Z2160 98),Z3706⟩,⟨Z643,Z1507,Z2370,Z3928⟩,⟨Z793,(R (R Z1795 u97 97) u115 115),Z2794,Z4161⟩⟩,⟨⟨Z244,(R Z1153 u55 55),Z2026,Z3463⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),(R (R Z2247 u43 43) u60 60),Z3805⟩,⟨Z664,Z1536,Z2456,(R (R Z3959 u60 60) u124 124)⟩,⟨(R u51 Z936 51),(R u98 Z1840 98),Z2901,(R u51 Z936 51)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1012 82),(R Z1900 u97 97),Z3194⟩,⟨Z318,Z1197,Z2057,Z3577⟩,⟨(R u107 Z542 107),Z1437,(R (R Z2326 u111 111) u125 125),Z3873⟩,⟨Z726,(R u63 (R u27 Z1572 27) 63),Z2692,Z4060⟩⟩,⟨⟨Z139,Z1063,(R u98 Z1944 98),(R u63 Z3246 63)⟩,⟨Z343,Z1223,(R u34 Z2122 34),Z3635⟩,⟨(R Z617 u80 80),Z1490,Z2356,Z3906⟩,⟨Z781,(R u98 Z1735 98),Z2756,Z4113⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z3328⟩,⟨(R Z405 u80 80),(R (R (R Z1283 u81 81) u91 91) u121 121),(R u107 Z2198 107),Z3749⟩,⟨Z648,Z1512,Z2376,Z3936⟩,⟨Z797,(R u34 Z1802 34),(R Z2804 u114 114),Z797⟩⟩,⟨⟨Z277,Z1158,Z2037,Z3489⟩,⟨Z460,(R u82 Z1332 82),(R u107 Z2256 107),Z3816⟩,⟨Z670,Z1541,Z2472,Z3966⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z1854,(R (R Z2910 u119 119) u128 128),(R (R (R Z967 u81 81) u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1032,(R u34 Z1910 34),(R Z3199 u61 61)⟩,⟨Z328,Z1202,Z2064,Z3593⟩,⟨(R u107 Z551 107),Z1452,Z2331,Z3881⟩,⟨Z748,Z1618,Z2710,Z4067⟩⟩,⟨⟨Z176,(R Z1070 u81 81),Z1962,(R u63 Z3268 63)⟩,⟨Z347,Z1231,(R u34 Z2134 34),Z3651⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2361,Z3914⟩,⟨Z785,Z1746,(R Z2778 u50 50),(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1119 82),Z2013,Z3339⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R u123 (R u107 Z2206 107) 123),Z3763⟩,⟨Z653,Z1526,(R u63 Z2385 63),Z3943⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2872,(R u82 Z910 82)⟩⟩,⟨⟨Z288,(R (R Z1180 u95 95) u119 119),Z2042,Z3496⟩,⟨Z489,(R u27 Z1349 27),Z2276,Z3827⟩,⟨Z704,Z1547,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3976⟩,⟨(R u18 Z981 18),Z1867,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1043,(R u34 Z1918 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z332,Z1212,(R (R Z2086 u33 33) u43 43),Z3598⟩,⟨Z572,Z1468,Z2339,Z3885⟩,⟨(R (R Z772 u80 80) u111 111),Z1630,(R (R Z2726 u55 55) u61 61),Z4075⟩⟩,⟨⟨Z187,(R u18 Z1081 18),(R Z1983 u55 55),Z3317⟩,⟨Z363,(R u57 (R u27 Z1239 27) 57),(R u98 Z2152 98),Z3686⟩,⟨Z631,Z1502,Z2365,Z3919⟩,⟨Z789,(R u107 Z1777 107),Z2783,(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z1132,Z2019,Z3445⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),(R (R u107 Z2218 107) u111 111),Z3794⟩,⟨Z658,Z1530,(R u63 Z2398 63),Z3951⟩,⟨(R u51 Z924 51),(R u98 Z1836 98),(R Z2881 u55 55),(R u51 Z924 51)⟩⟩,⟨⟨Z302,Z1186,Z2046,Z3536⟩,⟨(R Z510 u66 66),(R (R u27 Z1366 27) u59 59),(R Z2300 u61 61),Z3837⟩,⟨(R Z718 u80 80),(R u63 Z1557 63),(R (R (R u51 Z2615 51) u55 55) u59 59),Z4019⟩,⟨(R u82 Z998 82),Z1880,Z2965,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),Z1893,(R (R (R Z3013 u114 114) u121 121) u124 124)⟩,⟨Z314,Z1191,Z2054,Z3546⟩,⟨(R u27 Z524 27),(R u27 Z1400 27),(R (R Z2323 u111 111) u125 125),Z3861⟩,⟨(R Z723 u80 80),(R u63 Z1568 63),(R u51 Z2653 51),Z4053⟩⟩,⟨⟨(R u65 Z128 65),Z1052,(R u98 Z1938 98),(R Z3229 u128 128)⟩,⟨Z340,Z1217,(R (R Z2115 u97 97) u121 121),Z3620⟩,⟨(R Z614 u80 80),Z1478,Z2345,Z3900⟩,⟨Z778,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z2752 u113 113) u119 119) u125 125),Z4109⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1094 18),Z1997,Z3323⟩,⟨Z402,(R u57 (R u27 Z1251 27) 57),(R u98 Z2161 98),Z3726⟩,⟨Z645,Z1508,Z2371,Z3930⟩,⟨Z794,Z1799,Z2799,(R (R Z4163 u60 60) u124 124)⟩⟩,⟨⟨Z249,(R Z1154 u55 55),Z2028,Z3465⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),(R u107 Z2250 107),Z3806⟩,⟨Z665,Z1538,Z2458,Z3960⟩,⟨(R u51 (R u27 Z937 27) 51),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),(R u51 (R u27 Z937 27) 51)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1023,(R Z1901 u97 97),Z3195⟩,⟨Z320,Z1199,Z2059,Z3578⟩,⟨Z543,(R (R Z1442 u91 91) u124 124),(R (R Z2328 u111 111) u125 125),Z3874⟩,⟨Z729,(R u63 Z1573 63),(R (R (R Z2695 u114 114) u115 115) u124 124),Z4061⟩⟩,⟨⟨Z172,Z1064,(R u98 Z1948 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z344,Z1225,(R u34 Z2125 34),Z3639⟩,⟨Z618,(R Z1494 u95 95),Z2357,Z3908⟩,⟨Z782,(R u98 Z1736 98),Z2757,Z4124⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z3333⟩,⟨Z406,(R (R (R Z1285 u81 81) u91 91) u121 121),(R u123 (R u107 Z2199 107) 123),Z3756⟩,⟨Z650,Z1513,Z2377,(R (R Z3938 u60 60) u124 124)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),(R Z2805 u114 114),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z281,(R Z1176 u95 95),Z2039,Z3491⟩,⟨Z471,(R u82 Z1334 82),(R u107 Z2258 107),Z3817⟩,⟨Z694,Z1542,(R (R Z2482 u111 111) u128 128),Z3969⟩,⟨Z970,Z1855,(R Z2911 u128 128),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1037,(R u34 Z1911 34),(R Z3200 u61 61)⟩,⟨Z329,Z1205,(R u57 Z2070 57),Z3594⟩,⟨(R u107 Z556 107),Z1453,Z2332,Z3882⟩,⟨Z749,Z1623,(R (R Z2721 u55 55) u61 61),Z4069⟩⟩,⟨⟨Z184,(R Z1072 u81 81),Z1971,(R u63 Z3272 63)⟩,⟨Z348,Z1234,(R u98 Z2145 98),Z3665⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),Z2362,(R (R Z3916 u60 60) u124 124)⟩,⟨Z786,(R u51 Z1752 51),(R Z2779 u50 50),Z4132⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1120 82),Z2014,Z3341⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),(R u123 (R u107 Z2210 107) 123),Z3786⟩,⟨Z654,Z1527,(R u63 Z2390 63),Z3945⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),Z2875,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1181 u95 95) u119 119),Z2043,Z3517⟩,⟨Z497,(R u27 Z1355 27),Z2294,Z3829⟩,⟨Z715,Z1548,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3977⟩,⟨(R u18 Z983 18),Z1868,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1044 u17 17),(R u34 Z1922 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z333,Z1213,(R u107 Z2091 107),Z3613⟩,⟨Z594,(R Z1469 u61 61),Z2341,Z3886⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1631,Z2736,(R (R Z4077 u60 60) u124 124)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1083 18),(R Z1984 u55 55),Z3318⟩,⟨Z385,(R u57 Z1242 57),(R u98 Z2154 98),Z3688⟩,⟨Z632,Z1503,Z2367,Z3922⟩,⟨Z790,Z1779,Z2787,Z4140⟩⟩,⟨⟨(R u65 Z237 65),Z1135,Z2020,Z3456⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2223,Z3799⟩,⟨Z659,Z1532,(R u63 Z2402 63),Z3952⟩,⟨(R u51 (R u27 Z926 27) 51),(R u98 Z1837 98),(R Z2883 u55 55),(R u51 (R u27 Z926 27) 51)⟩⟩,⟨⟨Z305,Z1187,Z2047,Z3538⟩,⟨Z512,(R (R u27 Z1367 27) u59 59),(R Z2302 u61 61),Z3842⟩,⟨(R Z719 u80 80),(R u63 (R u27 Z1560 27) 63),(R (R (R u51 Z2616 51) u55 55) u59 59),Z4025⟩,⟨(R u82 Z999 82),Z1881,(R u57 Z2971 57),(R u82 Z999 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
